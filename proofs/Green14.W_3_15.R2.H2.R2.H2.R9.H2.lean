import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9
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




def initR : Nat := 0x100200000000000000000000000
def initB : Nat := 0x220240000000000000000000000000
def palCh0 : Nat := 0xa034b32b2da8a63aa43831a5a7a2616d35339c3ea9ab367780456fa39e40393c993f9a2f9d6ba1377d654495623d709f6c9841748176727f927b425c4d78484353869785943b63598c89645f6090969b8e5e675654518b6e837c4c4a93885857917a8d498f478a87556a844b4f5a5b50464e7e82
def palNc0 : Nat := 0xb123b338a22ba0af9e36333e6d3531a7a5ab809a3ca3a940393f6145779944a16f922f4298629d414837656c3d74729f86766b9094953b5c96818c4a4d7b608e7d54567063536e597f4c43515878648589975e9b7c888a50495a47934b575f6a468f8b7a55849183674e8d4f875b7e82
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 93 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h104
    · exact h93
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
-- Check adjacent subtrees in larger blocks to amortize propagation over
-- many colorings. Each lifted definition is verified independently.
def b0:PLift (Impossible (0x2000500200028000000000000000000,0x220240000000000000000000000000)):=⟨k 9 8 12 0x3cdd5a2725ba3e1acd551a64bd1af558c62ca68106be001b8ca1e8f189b8ccc6d57c30af55db95695e46beadcec2b74b92f27c1a7818b84d1e49afc1f5de41bca58e0c92e52448ce122367374db0a40306996dc251f0eebd5921a5862721a8ce192d52d7af18fba225650dc65b6e8012af07bab386d11aba1bd7b1a54c7ab3d609db34a266e8f9a6445171cb7169fa6c9c82dba2ebe1853⟩
def b1:PLift (Impossible (0x2000100210028000000000000000000,0x220640000000000000000000000000)):=⟨k 9 7 12 0xd9bd557c31935cc9593759f0937434ebfe153559edf3f93d9b34fa99edebf28ebed4e34b335e75f32f869edf267b6b9957499f8cab3dbe7d4893227892cc57f57c6797d9b94d63b0af3ad93386d7381a43429aceab6194d13d0526a4494a75b61e94a11e8bc9b4d19d13⟩
def b2:PLift (Impossible (0x2000100600028000000000000000000,0x220640010000000000000000000000)):=⟨k 9 7 15 0xd4cd01698d866b4c56e3319a943adb6429694a473ea70b3471d5cf9dcdca49154cb49ded8673415b8cd56ad3f1bd57b5c9eb0eb60a97f1dd763449e0c6ad052875e49d6675b92e96a1f24866915243429b93b1b4b619ad3a1a59f52433c74352b94d92ca0a675b2acc6c371262e4cb3a95c4875b6194db225785e9ea68f3db40f894cc69d32829b933db412b850eb6f9561f2181401ea55685319bb049d13⟩
def b3:PLift (Impossible (0x2000100280028000000000000000000,0x220640410000000000000000000000)):=⟨k 9 7 11 0x227434fcb09496991a6c14e9813f1ca2b4eb6560386e1c0012eb3e126ca6897ea24817961d6ed6e88687efc725ccd73ad08fb3358b31bb2d37582947db75bd125e9471cfa9b259269b99b943addedae000a78cabe1ba4062f1c9db62bc64b72849d13⟩
def b4:PLift (Impossible (0x2000100200028000000000000000000,0x220640490000000000000000000000)):=⟨k 9 8 15 0x12d61b1cba2a32d8699e44e26c3096d7315a14d864b7a846996e35cbab18755d2a1f634f86589067b8c15a24ea6b4c3b1a246144c9582d384cf0dd755daf2a2c32ba53a663844504519857ca2b4e9da519dd7737c8e42a8e7e38ae1e3be548013f6a8480209ee54beb7a11a245270f17693a66329a14c9284a5c92c7fd3d1d34a5d72cca6f5ec2af21b24b36068900293c0e422655cbb4ae2d098c3f19248ba158d3ae2b519b0e89b0d2dd8c2642acd4e50ab42cf6d0eaceb6e3⟩
def b5:PLift (Impossible (0xa000100a00020000000000000000000,0x220240000008000000000000000000)):=⟨k 9 8 13 0x16a3456393e690d1a70af159ead726297221717e3555532e16b8d7275c227035c84b4411342e2d3374f4c781a9442c48443a675fa47807884cbb206f948ed20cf17261674ecbf5b0b058cf9374f5430bb4a137191f626fd319e2f534ca13abcf355b5c767637c633a9acf86d13abb82ae6b55d3c65eb11a63c5b2293de84ea6e2c13fe5ce7bd8b551e29210ada4dc43ae4769909b70fe3d8b5192d7bed8943e5a4f8e4cad99e28dda8047c110dfd22019ad22dc2f8683⟩
def b6:PLift (Impossible (0x80002000100a00020000000000000000000,0x8220240000008000000000000000000)):=⟨k 9 8 15 0x9a8ca02946f254229ce680d3bdab49e28f1717023392a1eadcc2ec4cb04c69d0d86e5b7dbe5714c32830e74a4345193ee7289467422873680d30c9d6128e69a2556b0c78ca0cf164ef96e56e910cf102067948cc33979d28f940f3a650d39ce16549774d12b40cc5adde16adc55a627bc4fd394d01e452b7b74eab7e6191eec1465e0cd5cbe47846359a07a262bb25ae80e8b6f11acd19e486995a33a99666bb6ed168758eb13dcad9225a23adb6f34ab12fcb6f535da8c2dde5399cad921a18ba755a13⟩
def b7:PLift (Impossible (0x2000100a00820000000000000000000,0x80008220240000008000000000000000000)):=⟨k 9 6 10 0x8642d4224cad14665fe361ac78671780d5a6a8eec96d0f3d551319e24fb02f86af302b00f34b53658e3f36baf2b9e3b9b54e4ecbd572d58e775395ae1c0dc3ab1c6b9315b3ccc683⟩
def b8:PLift (Impossible (0x2000100a00020080000000000000000,0x80008220240000808000000000000000000)):=⟨k 9 7 12 0x25b243441afcd5418c0c65b6839e631267aa70a3462c4768361234df983b1480fab4c962096f1d8869dad529bdafb314fd39414a5eb426fce7275f88c7ccd76e278ef5da4fb911808ed3c24bb57a1dfe31f9a24fbd108924c0c70ae5c069dd32db0d52864ac0c694e46d6daa453848d37cc8b49938a6ad418423c4c976b205834ee9fad7018c0ebf118eeb⟩
def b9:PLift (Impossible (0x2000100a00020000000000000000000,0x80008220240000808080000000000000000)):=⟨k 9 8 15 0x1eb940cc29cf9c7f6435ca398cd36d9f39f1ad321b39c2e388d410d92d066368eab87dd71cf55a0ce560c31aad5ae4fd8e633c789ea2adc21fdaae339ae86a87e597acea9f0d618a81c9eaa3096a13da65b50923ada84d58e6e32db8c73461a8160ce1469593a1a2f714a171a08edb9f0df0e43e6193a41a4e1540d0abcacc3be4f3af3b69a642d26ab44c3334cb69d6f0bb1b37e26cb44833c78955b845b7998e627d7535aadc2b2d120bb4fc64bbc4b2c33b3cb6d086f35aadd437da0332bc78cd56a6db2e96e5033c6b4c86bed9174230592c86d0d56a8d07acd8b⟩
def b10:PLift (Impossible (0x2000002000100200820000000000000000000,0x220240800008000000000000000000)):=⟨k 9 7 12 0x18db4f111283d1ea512830a66b05c68e582897a780b6a04a78f1ee9cacf9c27c56759defec7a1f2192328a4a784c26bd128893e704e16c9726207acc6034d78ab9b299651d864574b619e3bae069910d2278f133f8ba5abc8600a5a15fc66405c2c57c3⟩
def b11:PLift (Impossible (0x2000100200820000000000000000000,0x2000000220240800008000000000000000000)):=⟨k 9 8 13 0x46a6d3a3092d56996ab7c6990a6532bacc914d93fc62d453788d4ece2b6e6135f84414d0b594d93c198cdcafe9ba78f75278cd018cd766034cf8a00a4925ac968500e7b64b86639720a16dbae396b75a24b066390afa2f6c73cad6996402d092c1aa2b01a14015c21be3da6c364892c1aa2b6532e198ab2ad381b2583319afc19afc6e70495a7cf2b62c66b06bccf862bae20f18ed0d6bbc315bb36e6c9615dcd5a8cb11b24e9618cd6108f3c9df8e18acd6bb9942fc8add9ad649eaaee0ce115415cd72c22bf18b05a78b50354528d51e6ecdb6a80a37308e9724f3d9ab3e98ae283c50473ca70b569553435ca704cd5cbaad6acd78808accf9e5663⟩
def b12:PLift (Impossible (0xa004100200020000000000000000000,0x220240800808000000000000000000)):=⟨k 9 7 13 0x2f35fd32f058d3428dcf700fa06923dca0200dd79acc62b793a14610eb94c8506199d28d3227c35abc511d24bb5a5e741d7c9d062ab20993083e2cb68b7c2e991a4135600de4b8df8818b22e14956b9821e2fb734a13bda7c4226784e3c503c84d3f36dac79805be4e4ea709022271305bcb5725a0deb⟩
def b13:PLift (Impossible (0xa000100240020000000000000000000,0x224240800808000000000000000000)):=⟨k 9 6 12 0x61a4340fe262cc3f195a8e8abb49f086636d2ecc86f1ee92ac86d391da81e4076db38f4a1576941dabf35af1432fcc26b101f55908678afcb1ae44190d93fcd62f8faaf0b⟩
def b14:PLift (Impossible (0xa000100200020000000000000000000,0x224240840808000000000000000000)):=⟨k 9 8 14 0xb93e5b158b9e1b2de0fcd720c3a6595611119aaca5e83c3e5002e36dde44196e6443e0e459a331da7c3a653788c75ccd2477075f5db32c40c58aa0919824b53a980acb103d1d3a570800b2ddb25a8c272e0e9b668a8e94b67001a81eb02d69da568d5c9699b6707a03fd2f48ced274f1223446ab2eb3e639b678946efce180c56a1eab0f062d0e632f59d7b4a33718b3054b8a85d22d1668b6d99a441d118878c9d721a8cdc6f5a28721a8cd1abf8be1c8f120c55bc598fc62b70f067125056e1f1364a198311994d21a8cc87e972e75c7203b4dde8cdc70b85f85abb3353a28db4863862d5855daa22de49ebecb9e6ac6a376a0841b16fcd0b⟩
def b15:PLift (Impossible (0x8002800100200020000000000000000000,0x8220240800808000000000000000000)):=⟨k 9 7 11 0xf356939418674619cbc18194a1573372f062d20fa9c2d7c397ad4570f52ebb565eb44bdda735ba41ba0c99c0d070213a5b4a8cb8b5ba4949ff3ce882b5a8ab866493224995b6c32243253dd36acaf954e0d1306643⟩
def b16:PLift (Impossible (0x800000002800100200020000000000000000000,0x8008220240800808000000000000000000)):=⟨k 9 7 12 0x40d8a72ed4c049ca8c43c96fd60017e80213da6e9961d15eb49a628325fa21c3329bbc53917d7654e3c8ca3382c528dc07aba0460b34c5bd45a1d15634f2b548094c5f94abf5c668628cc060a17d4f5553cb35d0c864b4450504cdc64b7ef74e5684c3759d489a4cf722ca04301833⟩
def b17:PLift (Impossible (0x2800100200020000000000000000000,0x800008008220240800808000000000000000000)):=⟨k 9 8 14 0x96c650b32ca5391e97466a5b49990de043555bdc78d4057e566bac2661ec8b55ab40ccad196ee46eb74482e305cf87bb4910b99bb04ca18b40ccad6769254a769cddf5322d12c72228b4c10d2a9a240451164cf93c372f5f2993de834c9d128c8669062395e8d69da793c1eae9acdd32c40f35684b85e28831bd9a72819d4c8b8616f128d1aa769eee834b99aa114645933b57ab52e655744abcf5b14dd23cc27745190d128dc468feb⟩
def b18:PLift (Impossible (0x8000002000180200020000000000000000000,0x8a20240800808000000000000000000)):=⟨k 9 7 12 0xc5416922556404692de3f56ab5ab5a74a7b7a9d51074a9169d2a0ea10daac80b325b4305b1ea47e3b4d024f860f48ced30911807e715acd8252a04b4e944f94b9da5476b75b042f92a5091e41ea4a4f72a4dcde0b00e8ce327358f82c02908c163d4709e2213d9e36ab0b40f5e56b361826f40b4dfd92405ae20f098b11ac38663⟩
def b19:PLift (Impossible (0x2000180280020000000000000000000,0x8000008a20240800808000000000000000000)):=⟨k 9 7 13 0x7a64fc106c17c963f87d28c2688002b4f9a50c64b4431f20142c228fe89688e1c0d423e31ff5c0c604ed7ea08c60c16b52b309f543d5e08358b31f575fa6e9fba885a4dc77b3c26f4ccc703683f1499484deb⟩
def b20:PLift (Impossible (0x2000180200020080000000000000000,0x8000008a20240880808000000000000000000)):=⟨k 9 7 11 0xaa078a9205562bca922ddf2685d49f69cae298b84d664929c391ac4f584dbad698374a421a022b28474276dd00a125c8e32648ca9321a74ca3e4964fd15ac7925d31190daa3150febf480c0f5742b7a949c640bb33046583d6db6eb3a70c925399b5c60e415b5de48c2e9e5663⟩
def b21:PLift (Impossible (0x2000180200020000000080000000000,0x8000008a20240880808080000000000000000)):=⟨k 9 7 13 0xf4c9fe90baed72ba769561ed826db609f574cc6a924f9307208da2613509635c83cd8230b764b547d3caf53693da39b91925ea89aa982ed82f474d0698bafc7893e857ad570b86913f201e268b5a62b488f58041d086bd2338ae1f292e552674b4cd5123342d8b⟩
def b22:PLift (Impossible (0x2000180200020000800000000000000,0x8000008a20240880808080000080000000000)):=⟨k 9 8 12 0x5666b92d27ddab964f5eb323f33dabc7ef3461a4fb51e2744ff8a6e92efd704935d3648f427dd6496d46eb275b3da85bd684c924fbf6cd75bda63975b6e73d663ecc2629c2653c38a3f325a7c94c164b548f5fab17d50d09e22472117c586ab44e7863f66aa647227d3484c8faf5fa27dcd146bb629dac9fe90988d85b41b9814988dc074c16b8b44a663aa703519209b5ce281f1a148cc698d9182a3825a6088e57e7c94665bbd53e496a81708824c96a009eacb3c1f5a200f90b5801322438331dd3⟩
def b23:PLift (Impossible (0x2000180200020000000000000000000,0x8000008a20240880808080800080000000000)):=⟨k 9 6 9 0xad2ddc3678e43a767db5d93c2afe6976b49d6cebb69a6b489fceb65da99b29d7e069d785b2a0e6990de53192d02aee4b4089f664d5518a442f89a618c068a8a08c027af12a7481745ad3⟩
def b24:PLift (Impossible (0x2004100280020000000000000000000,0x8a202c0800808000000000000000000)):=⟨k 9 7 11 0x356490b84d1083e5921055c4d5da8cc420d51820a930446d45591629a228d07c63e12a289247c7ac569929d1a2725f5bf39c81c2689384bd7119780f6b910b8f25201e9464b24c196db27ef70b93de893972191f32592e12a3ba64aab4bb6ab688e47ac26d1049e344a2c035663⟩
def b25:PLift (Impossible (0x2000101280020000000000000000000,0x8a242c0800808000000000000000000)):=⟨k 9 6 11 0x31a24461d2bb90d7bed807b492689dd01cf8fcc14670a74fc7cb0a74f103e07e78a334a2178a51ab9d31466d5037c23710d424e4b⟩
def b26:PLift (Impossible (0x2000100280020000000000000000000,0x8a242c1800808000000000000000000)):=⟨k 9 8 18 0x46d406437060aa5eb94248f894f8873aab5cab8613744a7470660d38a1128fabac166848fce66926b998e9496a8bad11a2d7ba2ae1c0d50639182b352995e134c13efd25c1a2570549c918d008cd69fa7d265e4d1200f927c92df9a13da70b6ebeb1f6a8bac18afa22eb2c7ad3e9f9ba403a62b9225a3c000a51e8f86592d6a090c9aa4bda684c96881a16d25a84eebcdaf48cb4a5322e46ece06f2b53c6134abe6dd665b57a4cf556ac4894e06f170b5d9593292f1f4cc035cc1e0c9699292d0bae49b944fadf9c33e55e357a917b97bcc64af799f8bf499e344a62b4cb004d126fcd6b⟩
def b27:PLift (Impossible (0x2008100200020080000000000000000,0x8a202c0880808000000000000000000)):=⟨k 9 7 11 0x41a8378feced2e50574d1245dd10d03997a56a2b4cbd65787bb4f034c5775c922acbd77573bfa63909a009f4e6e9f0d56e53d774b4e96c30ced56b066518c869142eddb9eada620356e643509c3314f002112d7d931547cdd08bcafeb⟩
def b28:PLift (Impossible (0x2008100200020000800000000000000,0x8a202c0880808080000000000000000)):=⟨k 9 6 9 0x30d9ced16b9a78bf193f56b9d70aed7acac15ae2b5dbf431037c0fef1c66e356bef3ae6b0cf0df0e43db5c126bccae17cee41203324cd2d683⟩
def b29:PLift (Impossible (0x2008100200020000000000000000000,0x8a202c0880808080800000000000000)):=⟨k 9 8 13 0xc4ad705ea690659f05782b72180aa4c2c18b5679a62b5a769b2eb452ba44cd792631120c5a6c5a0fe984d42316782e52d45674599a3a9a6c34e8ab0cc25ebe9a0f4769b9c8046955d10de1a32dde2e2a0cd6eb249df54febc4cdf65e0324fb40670b3ae7385758ce7365c3224f04f8eb27ea960b8833bad06c592d66c908c9878e676348366aa4656a564cb61e399d73a5a0cbae16d930f07788de3d53c5d193ed69eb3⟩
def b30:PLift (Impossible (0x82000100200020000000000000000000,0x8a282c0880808000000000000000000)):=⟨k 9 8 14 0x25aa442e62533485cc626a9f530ced2188490c34ead985aed5db85f5322d06c8864d6168f17ebe296ed06d64bb25219ad34cfd6992291eb32546f3911ce64b3da84cc40d764806453c5c8e4647a12037c2ea68370f16fd696946fc77648c96ce64b104b7894884e06c370645362f59aad062b21284fad76c37c419f0f088b09a621b8330b468309a7b64a49b04250acfd183587199d48dd984d304a8b6b9b092628ce46bb51698e4909ed304c8969918088ad9443092f164a8293eb310cd768022c4c869be4cff143848d792c951bd4d93b111493a023649d0c785c2da40f92c13a2300bc60ceab⟩
def b31:PLift (Impossible (0x2000100200020000000000000000000,0x88a282c0880808000000000000000000)):=⟨k 9 7 12 0x2b5d4b2fe29c9d314b910b92688e41e62b649e5e2b4480cfa9b8dc25ac4480cc16f9390568f315a0cc56af2b9e564cfd6a6c4d03af36acac9529ce4e991788adcad1265d56e993ccb8a7274d7682833467e9529cb5e3c92df688f2b09a6489a3ceb8e9067c4e906e74cc7a3⟩
def b32:PLift (Impossible (0x2000102200808000000000000000000,0x220240000020000000000000000000)):=⟨k 9 7 14 0x85ba39a67ba010b7424d290a14ca775b46977a25b81431dced3234b1efb719a4cc66d331cf2a338b1034eb6e8ca76334c3e6e869dcef8609f0282dd520029e3d491703f4b9f4ae47cd1f66069973c29beda6fb434d17596d0a0819bc5f0eb7709326903439f746133c37af1aeee4a26b09934876f5a64fd79a4cc9764b4c0970a69f68989ced56934d9b345a18f19c13⟩
def b33:PLift (Impossible (0x8002000102200800000000000000000000,0x220240000028000000000000000000)):=⟨k 9 8 14 0x42d7b92b38389a9de18e415ad7b52b9f2c33cb11c5f2a93558c80c447305b6703ca6808e60cc56e0e5aefc5a9136e5396290ac17049f2a1516e9c0f5ee68ec91e60c01c735ade6a71e6e33a59a47361b3425d4353982e33b9ddaf6e94a7ca660a5573b24d161384194dd4453871c1dd92400d7d1b4cd1a02da8387196057b72b6f0e3994ec720deb264de0f3614de28cc8c8331a230d726c38e794dd284c912392b9dedaa066cbbc721e6c026d77060f1827382795bed8242dbdde37a53e411c8eba936b94850f6e579e63209f6428cce28f483ec8d365b44fb40664e591a9cdeb8e703⟩
def b34:PLift (Impossible (0x2000102202800000000000000000000,0x8000220240000028000000000000000000)):=⟨k 9 7 12 0x6ae444b42943da51394e69dcd9a65f0c5a1a157a349b0c1ccd019dd64b6d28906396234cb950d56efe4388b1c8d38e6495eec01835ef315398e78a109226f861e5669e2c46ab5afbc89349be36a293e1d0d1af03⟩
def b35:PLift (Impossible (0x2000102200800000000000000000000,0x8000220240002028000000000000000000)):=⟨k 9 8 18 0x199ba42f16992ed6011656f35d813619e66389cc26ad6cb50a4819eae8228e6565b4445e85c70a0e6eb92b9dfd34cfd13bd0dfa43321a85240cf36c1089c918e795df385a57cd2193c92c22b427664370e3426570c8bc6117c325a14332dbc7ba8bc8680c86c96849ce96eb13da85c920e06f3648a6a160ccf25b66be8c194a9e0149a845a4434f8795b1629c11792d0a00c66dd49799767437cf437c21613586549ccf6a300f0c570c970cd957bb2c7219a149033ac8cd8e00e496b94fadb7d7411fad51ca4001069a2a068e594f4b6e538211708d78e795ad3⟩
def b36:PLift (Impossible (0x802000102200000800000000000000000,0x220240000820000000000000000000)):=⟨k 9 7 12 0xc6815e4c8c7fd32f1c8b080d60b6c634fb2019335399a9c9fa56802f381a35e5d97c6d4359aa28e6c375bc2a85cbc817d370e023999331de5d263e5b1c52ed41d40b6c605b2e06a253a1b249b8a8d34284cbb572583e7720de0e07209011278e8bc41f389341927c21649f383e7c1d968b8d170be106d5aa509a9a93⟩
def b37:PLift (Impossible (0x2800102200000800000000000000000,0x800220240000820000000000000000000)):=⟨k 9 7 13 0x1c0eb6ba0894bb52201badd7f48cf958f61ae574fb618b44580c591439b192dfae876a89b1f44592584d65eb5a3118e58872c4a9210cc062c948b1498fcae1245631a70e1e8464062015c924a8c65c42a4798a66babe861e56f9a3880479e6586b5ca589557843e57c80ea42f6b42663⟩
def b38:PLift (Impossible (0x2000102200000800000000000000000,0x800a20240000820000000000000000000)):=⟨k 9 8 13 0x79a0bb4c1619d6f4a70d69c45ca21a291d068e76f9de6b968360b29e916e309bfc09a84e2844fb5bbde717779add8d3baca6e03e4678f52373b9ea1321ec92785390f9598d56ad26718262c148bdac148f21f65e6c1316e34c9022bad06a66fbe11ca988a84c7f799cca13b9d98feb861bad2706b6f5da35a75522c868361bad4cd6087cad381942604fd60b425d924a77e35684fa498d6635dae7c10245b8e09aed42e0a45a284c2886b73b648f75a64906bd175e2a5c4233e86992a4e6f9590d135796d920d640c7c3⟩
def b39:PLift (Impossible (0x2800102200000000000000000000000,0x220240000820800000000000000000)):=⟨k 9 8 14 0xe35690b56963851a59d39dcdfa2287bb3ca49371ab46244a149371ae509129c46e9356a866911aa89786703508eb78f928dc73431a5a6b375f86442392763f9a69ca424e78c44a151389a23569b9344d117992db3fd216551219d164cc146e2093e219b5cf288c9ca9264344c0d127e2c976a37a16535e31599facc796c94e79d9365af2c639d1ac2651734dd6e8544bd91100639fadf6b1e083169c117a0d243814305d61a48f26643408c8fa0a2406ec5dedd1a24bbd12784304e85c8a40cc683⟩
def b40:PLift (Impossible (0x802000102200000000000000000000000,0xa20240000820800000000000000000)):=⟨k 9 8 14 0x857651ee3649b8da3dc72909a94c29290a6b309a14318ce14a76b249f4c14eb99e4873f79829b25a9385492595e5309b950a14c663374924a23905983278520b3dad4dd988da250c4e94492ca6a1fe02993341e2a5e4b290e6a4ce149924c866a4dc55d99afd344b8864fca8a766c5c28093142dda8eccc6aacb5c90e40c7f5c2d8eab21bc09fa39bae26e910653b24b9182a85319aed15a44cd58693421668921bb305a2b084e1135064cc6b⟩
def b41:PLift (Impossible (0x22000102200000000000000000000000,0x800a20240000820800000000000000000)):=⟨k 9 7 12 0x69872f1ab260aa4e144d49e6fd734d5645a1e6897350ca109319bb329b47cd7d31acc7aa47a2a38603468c64379aab507aa871af4113cdca22a2cd32672983dd9a13e552229d331ed7737e9941c8337621c80e58fe0f345841d98e6c109afa635dd659d4b1f0ac5b5a0ee6893caca6957ab6155c278309a420cfd3260d6e3⟩
def b42:PLift (Impossible (0x2000102200000000000000000000000,0x820a20240000820800000000000000000)):=⟨k 9 8 14 0x6cd92e4f8a68df548335bae164902235853851631c49d4848b440d734dacd509c68a15ee8869906490bb918daeea150e14d528480cf744385dbe69550a8371e53149005f10c764d06b090986028d6e5ed6e993c268d6870a66b1350900d6e32668b6e86f450a68a80870e5ee2afd00a62a82992da2f3c307cba21e534518b940848cde8435b8f1428aca21aa41506ca35853267c3⟩
def b43:PLift (Impossible (0x2000100a00800080000000000000000,0x220242000020000000000000000000)):=⟨k 9 8 14 0x72c13d4e56b2b8b86895a064d34708f268e472ee91682e5ea5eb45a27527a9a68c56dd70119ea4d3c756013225d496698037f3cdbee694344522306291004f89969f7014247e9f5b4372f5305c2d26f9c7adf9c2447ae25552ca683180923322065136e11208ef06936c87bd7197c50d120ccd370977e06adf0cf269c05a07d80664ccf282c913c5b9331ecdd9ae4ce62b44965ecdb18d3⟩
def b44:PLift (Impossible (0x2000100202800080000000000000000,0x220242800020000000000000000000)):=⟨k 9 8 13 0x4caade3cc6fc25e3ccf69225d49699412411a26dbe39525a2d319ac904669be190d7e420c31cada1a6519a968b4cfae300646418c1f9c3083311a64c3f28649f08cf074a9486e67b50a6f565356849aadca99a9cfc6a4cd6d38e57108c93e1499170d544bf89ca718663266f3736b14021b73b21d90d4e64370849600ce1bcd818eee7239e29a70de6c0f299a72819c7310216689ce098d3⟩
def b45:PLift (Impossible (0x2000100200800080080000000000000,0x220242802020000000000000000000)):=⟨k 9 8 13 0x27322fbdd069535583484bd4d3b7de24abf52185ca88b3daac1a314e6f9b96890479a3734c5e0047ca21480c3266990447a92e1cefc9c1c267a338b1a65b72f5a060ef5948764bb0b22f865b78e390388e3a91134c94d460d35282e2e73228673643d614db6bd680ae44ec2501250cc268d1122f0b0648bad56830e939c195ce456a5315a0c5276594dca8afd5369f302d70cd48576195f17897a7ced1e899ce6d23cdc9be72ff5adced2b5e103386ab729687b832830c181663⟩
def b46:PLift (Impossible (0x8002000100200800080000000000000000,0x220242802020000080000000000000)):=⟨k 9 8 15 0x1ed5cc330f0b9106438856a021c4c0cb62b572e441905cc338bfa795b2af7da6a7c8699c99866515aa4b2fa8ab6cb24d16997ca8f85340b1e64354b8f0a7ca5dae80fe2a18ad49a4cd87e315be356b0cf6f5e6952ed4d8392cb29b0cca9ef8c218ad34bd60d8e745cb0cacd2d4f8bae66981cae4cacf394437cda702d7c34b8e5cd3657c590d34fda4f8b7e540726059968b446a9719f020e99469b55a51fae52dae10f2273c64cca6e50d35c9908651e649a1e0e2b⟩
def b47:PLift (Impossible (0x2000002000100200800080000000000000000,0x8000220242802020000080000000000000)):=⟨k 9 7 12 0x152255c04f88a042598340a6558e426e8d1214d065b42bb968b44e8911ea4b157c99fc58d34488e3c29f0d12a7d0e53e6fb5c8fbf0fd3c7e0a15bb553e4134db27a6d3e78fd315993d6fcd1523f395a9c5f9cc8b6e08aeeb⟩
def b48:PLift (Impossible (0x2000100200800080000000000000000,0x2008000220242802020000080000000000000)):=⟨k 9 8 13 0x2db6992ed2fcd978b8ef414eb245b6d22bae960e1409a87d1d660ee5bf026c370640bacd4f3848269a322350a6897e69b7c49455d61fbcda57a0d3dd7d3be64b4867106a558345242d4ae72590d9a1add4d2074b7534c2cd6ea690cde6a73f1d2cd29689760ecc86a7325a21843329a43519816174b34ba81c56337e6b9068a4c2c5619b29ed41e70690332c53058009c4e4f3796df7a3816a34d96a31499c1a71c8bb54045f93c5853cad8b⟩
def b49:PLift (Impossible (0x2000100a00040080000000000000000,0x220242000820000000000000000000)):=⟨k 9 8 16 0x165680b92dc184d3175b2dd50cb6d0248ad2270903d2943653a5d78cc5982d0260a17b6eb558be696ad274ec87366912431d9b5d69599a40ecd26cb34b44cf974ee5c1f6c8baf298aef9556d92d013655a32d43bdb75e3311c8d11b832f4a729d31cd98d31b837aa055b554a63382ca68834d960c08bc451975d0e52eed90d3472918acdc865b2db8781a65809d0ba2ad66c33a5b354b487166eb8ca8c866bc267e324912e9e8ebb66188cc569132ba5a0ccac1f966903f0e69024a50cd2ab5b8b40588c5204a181f99a64b46353⟩
def b50:PLift (Impossible (0x2000100a01000080000000000000000,0x220242000860000000000000000000)):=⟨k 9 8 15 0x55be446e937cbc31a9e5195cdae69355d2791c992fcd22fe4d265362b8b6988d34fa09ae642dd694726558ad1da3bb6c936d16dd5b3caa5a44d138459b2db0ccbba0c4e693b9bb495a230f40737cc85bad38559575180a30bb7cbc444a0e4c194b539933f1a2d2ce933c78e56bcc9bbe721b95dc9a2d4ecb09a34d6e897ee3492427999285ccb3302689c18f395ad41195801984d7bc8980b688bad19be7c677a1893⟩
def b51:PLift (Impossible (0x2000100a02000080000000000000000,0x220242001860000000000000000000)):=⟨k 9 6 10 0x62a6d400cc9688da1139a81bb414a376a644551af03499833f1c640844ba93ee68f04769fa1635119a2b461fa1893e1a274769f14e72b9cf8d5449af3⟩
def b52:PLift (Impossible (0x2000100a00000080000000000000000,0x220242003860000000000000000000)):=⟨k 9 8 14 0x44dd9b444671340bc4da1a37581689f2860ba7aa2673c696e93a27164a4356b5b8f0474046d0467034ce34a1e9a1c7a332da8dc794155c988c6b15afdc9469927494345a8cec6aab93119d7358ad05a8dde07f11968f845c9cd788331af0bb4b97338d3946b58bce5ba72623c57bc0f92e56b97657e573c5d2093c3904735d977931b83e21ef5c81a3c5e7cae442e694a0f385b8cae665fa456e562b4e9dedf183331a678f7653a57329bb594df00ccc9e2d42efd12e906c1eeb398ad6ae94f8a8689b1a2ce08c9a925f4df388d1664be38b5512ee4f10c6a68cd15b9cb2382b4b10f7a00c3194d29b94ed275c6bd18ad72c52acbacd3948c2efc85211a8dc1975f0c4683⟩
def b53:PLift (Impossible (0x2000100220008080000000000000000,0x220242800820000000000000000000)):=⟨k 9 7 14 0x14d525092ec92d10ceca0e5cb19cd33da7441f0819aa2de185371b3442e8b5efb49ed167ecf14684ff9a316e5ed62b4968bed0f3e0a422cc813accd78eaa194d2265346b94d1044e8016e340f226d60cc65b7079c951bd0920a18b26ab246069c00f3a0b35503f0327ef466458a51bd0e2fb3a1e8b69d31759e202e188eeb⟩
def b54:PLift (Impossible (0x2000100220080080000000000000000,0x220242800828000000000000000000)):=⟨k 9 6 9 0x55108c9215abccad94b3a4e7394e4eb9ecd5ef5c724d09861d9a653f1a2d5a5209b754434dc2e0c8685045079b44dc98a74bb9288a4ccb⟩
def b55:PLift (Impossible (0x82000100220000080000000000000000,0x2202428008a8000000000000000000)):=⟨k 9 7 12 0x8d6226c35cd324dc1c2e0d2cdb93f9ae415b94c97c9e9249f2b91269a6c56f5655e3d4bcc5689d8f451e2c56a3325be78aeb92315a275a6f91a1d7b502d18224bfabc881aea48e0d36dedf39d310e4cc765b0d326592fd50b915092faceb⟩
def b56:PLift (Impossible (0x2000100220000080000000000000000,0x802202428008a8000000000000000000)):=⟨k 9 8 15 0x1350b9116d2262cf6c95f32da45231cfd63bdf2110c64ba47224d7278d78f94a2f28270ab05b8d1cabeaeb3e0f924054729a69f5209aa4c09c2a91ebc1458ad2555ae605aaf56758adc0346511a911989124bb2dc6997209a4b62b27eb89a78cc98b5cd664a8bd9ae43ac56c5002db25d96b4c26c5197891a6488a87334426e3eb8cd0ae79f8e1c68079d28b2daa4e45259663dac72e3472e33c9568b5cbbe76944f8327bdc6195e591d3b3554491655b93178b7fad284f17bdc6e52345af49b518238f91f0f523ce0f7d031853⟩
def b57:PLift (Impossible (0x2000120200000880000000000000000,0x220242820820000000000000000000)):=⟨k 9 5 8 0xc72a06e51d78b3cae2f26acb44957c86f8f8987884ddaf45d6394d3883⟩
def b58:PLift (Impossible (0x22000100200000880000000000000000,0x220262820820000000000000000000)):=⟨k 9 7 14 0x1db678c7913ed8242fc0c7af2509d32a9aaa24484cfd50645bf341a62a88348bbae12aa84dc7db75bf043931550992da045c8d72265ed9e20d086381f6d86eb4f9818e6eb21a63d1a653245a24c6433db47849871a60d363fa1499a90135cb01260f6b⟩
def b59:PLift (Impossible (0x20000000002000100200000880000000000000000,0x20220262820820000000000000000000)):=⟨k 9 8 18 0x9b1429521d656aa1483e291759323a05a644bbb9dfd315e5befcc16008a925ac26c33ac91efdd1685321959ae5e7b64af9c0cb766b0dcb6f1e4415c8656aa0442e81ca0643dea6a4976e362c53c78577e3e7008c94066409c978368723256a22586abd5d922656e501325000c9644f073344cadcbfabb244b0d79964974f0e8cb6b4e19084dae6b64c2199256b24ae48988d923a613488a4e068b7af81a14f2d81974b7e0b7c8598cb4f332ee5341e56638c9a63480a0a4ce9334306fdfd56908638522e2c14328864abc29a6392a103b192e519eb39c5251f66e518e07b36f323c7246515b5b8c1a4b9434e2c29a73⟩
def b60:PLift (Impossible (0x802000100200000880000000000000000,0x20000000020220262820820000000000000000000)):=⟨k 9 8 14 0x17bd42f7bdaa644673da608f821a3177bdaaf23858a6437f990dfee4414660d396dfb7444a4e48297ccb6d8e102f80669137db7c1a0eecc78bb21bfdedf74de084d1285d49a0dba92f46dbe09aa442743d492a93a045ae7c117a014d57cf6080812e41bec4043ba25c8b3c27331be6f7af9a8d98f2e122cd1265608b8490c69dceed61284e12a4c688348e6328ed70cac3af933dbe3226cbe22853633da63a19edbaeb768942e3422e5ba22be65b4284523e5a3c90d2c63931e53⟩
def b61:PLift (Impossible (0x800000002000100200000880000000000000000,0x20000000820220262820820000000000000000000)):=⟨k 9 8 15 0x66468144e424486e9c75766dce14b685321958cd71d66c0cd30434686109ed341a443421b4145cb03231c33152dbb5834029c8d5428aa45c138c66988521e56aae7ba309cee768b768297559c518435cf558bac28134562bb0ecdb9baa6d9ab2f1c902d8ad81ed32e198add5a8d029e7247099c8724684414f2b1ca383a0836eb718eec66b819a5b509dd7992dbc7d00a7597183ee151267e2ee8875bb⟩
def b62:PLift (Impossible (0x2000100200000880000000000000000,0x20800000820220262820820000000000000000000)):=⟨k 9 7 13 0x44e5721b5bb2da45c9227e75bd126510c2839bac26c57906691315ba0a093fa773b1dea508f21ee507756e7e7a052238f0a60b7aac88639bad69a2e7448783403f30a0a8d70a5d7234792200ba3c5bedc1ded42e45bf32da238b01110eeac7c9aa56daddecd3688e2f620d1245b25ebf90499443ada238f0a663⟩
def b63:PLift (Impossible (0x2000120200000080000000000000000,0x220242820820800000000000000000)):=⟨k 9 8 14 0x53576e549017c5390a231ce4b6801624d94cf25ae70a2d33ac86a971014a07b6bbe51d735e3a5e184b4499ed9ac1158014ba92fabb2de6853689faaa34dc799d2f0c25ac47c92daeac8799bdb341c813864327eda8d39238ccb1ad178e15f695693057f04392adaa81319aed26fe37184d10ab7c7c575b0f93c9466a410881113c0f48b434491709114853403d49742068a8911a92868c124c977b46b55be3dad54432801125dd683⟩
def b64:PLift (Impossible (0x22000100200000080800000000000000,0x220262820820800000000000000000)):=⟨k 9 7 12 0x16a53728c6f993b7169db91e6931da4ce9b5d9a13dac33eb8c33f4c9657e5a6deacaa2ed39465ab9e186fcd94102027426a06817a1d5ca606f8027431c1b0dc669807914ad70c872b31c237908e3f5527e683⟩
def b65:PLift (Impossible (0x802000100200000080800000000000000,0x20220262820820800000000000000000)):=⟨k 9 7 12 0x38d2dd4485dcb82e59686f46309aec42fc016cd04df2d134598c86897a8502743d204cb5cca5e6243aeae6b922b41805e361b8ec68003d802d723087cb338532b9281b3c0281b0b3ccbb7e425b4148e4fc683e52292a09b7c18d0f63⟩
def b66:PLift (Impossible (0x800002000100200000080800000000000000,0x820220262820820800000000000000000)):=⟨k 9 7 12 0x8503f178bab09b898e430f068e62ba2e13383239ad1f244cd116b93125158cd6f5a261f1d5cd42f97c5853c5e8898816cacabcc4875d5cd04d118813c10af5b0dc6897be4f9e79f3539cbe4a8b218ad2ec51896996fe98340fd5ac333d738488f525b2b93c82b678658bb7e341c0d600c4e19c93e08763⟩
def b67:PLift (Impossible (0x2000100200000080800000000000000,0x800820220262820820800000000000000000)):=⟨k 9 7 13 0xea8b5d9a1741b22181356b72d978948631ca13333cf3ec5118c87ebe7f53b15285d69d67cff18cd7c525498c614eb3c58a05e2817178eaf166b44b973e693aa8b49a0cf3b0df98394740246291388944a53ab5e70b7ce24ce8669965a4557397c6c371ae4cb02d72717916ee17e9c267ae70b258cd62bda43a7863f1c67019ec683⟩
def b68:PLift (Impossible (0x802000100200000080020000000000000,0x220262820820800800000000000000)):=⟨k 9 7 12 0x60d33ead766aba71a6333934dd7844d3e495831bb087690a619b2c1a34eadc6aa33682324826b3334d8cd31414b25a05f86537280a83aa33c1c2da24929341ca7e800d5894c574394e82c3501b27eb648d6a4e4aeb⟩
def b69:PLift (Impossible (0x22000100200000080020000000000000,0x800220262820820800800000000000000)):=⟨k 9 7 12 0xd91ce82182db27679985d1902ddccdf6211fba2ed6e116eb727697ee83d3b484dc0e6eb1c811d5dbe50f341a64cc66a6410634783cca6d7be80b2eb35daba22dd6e1c41d328c7cad4bbf46a4e56a13734078c1099463ba85bad1a968e519d0e134c211c7eb516a130cb0926fcdd487298a115d7c3⟩
def b70:PLift (Impossible (0x800002000100200000080020000000000000,0x820220262820820800800000000000000)):=⟨k 9 8 18 0x45a35d098c45b24eb7b33581136e3adc1bd08d6e60c3de222ef6cbe7f2102cf673932eb0cac8be2f5d1a0cb6ae4c68a6046eb608671a230401365a20cef5a383eda61683445b8c2681592e6ca6b41ba249d5a64539cd698c97ce18d86495e30cee39e24266902f8347637e60a9777c2792a312d16623c8d5eb4522f06b1d0597922c8ca160edb20118fabe2c2984d09be5c2bd49e24fd32435e3d48893b190d86a2871acf68de2ce11115ae5030ea92c269ae811c52f234c2888538b91b25858eeb⟩
def b71:PLift (Impossible (0x2000100200000080020000000000000,0x800820220262820820800800000000000000)):=⟨k 9 7 17 0x657e566eb201421ba3da9212d52ee473833293924eda24cf6af3eac969945654cdf2e6b95a8dd61419a2ccf6e0318a80e2a4acb44b9744ad1fbdd2978187d93041920c5e092738352baec799d0e48b48217ce0aed647df63b24998c299971e0d923b799bf4eeb1ae1428678d6504db1b45b87998d9399f60868d794a5cad45d1dd10d3a18f0683⟩
def b72:PLift (Impossible (0x22000100200000080000800000000000,0x220262820820800820000000000000)):=⟨k 9 7 13 0x356a1e6ab334e5d86d91ada639ed113592d21a0b2f4baac911f6a8f1a4544eb9ad36d9680968821a3c2dda9164bb60d870cf33042c5521889becb140b82da1e07ee9b6eb1cbf7bae043b18ad61e66e8b7f8c418932572665f98ccf6d055f264592d3a301666ac20b2cb07eee100e4c6d62395bc5913⟩
def b73:PLift (Impossible (0x2000100200000080000800000000000,0x20220262820820800820000000000000)):=⟨k 9 8 14 0x1b37185b6698674b90deac8705ab60906ea81a98ac113ff39b35a883d9a44d49260bb31a741aea43575a45e4f190444c94694b981a01309b75e2ec66dd08936a137241a45f4f068cdb5dc145068c590db212916d4212344c54962ebe7793522da86309b40c0d2c63bb19b8c7cb2c550ee859b26c4d3850a35325a340a10eb7659ccc906f400ceda8b83acb933a61e6456b0e669d6826b3da024b1484566a35d97a4d96c6d51f993a9af06ed0d7649b5069b78897294b448d60d870cd13379926d6192e520fb6866498d6434f6ed642c624c56a90556b80c86b0e3f140b32c54b729054eb92c55bb8af0f2bccd8c9fb9cda45b24c6beadeb⟩
def b74:PLift (Impossible (0x2000100200000080000000000000000,0x220262820820800820800000000000)):=⟨k 9 7 15 0x76d25d24c619d56f9f62c86ba8b30c526c992c53434531dd613685df334b87c92ba3190c920e03e2921311a83449c8d92ca24f2b7cd012eb5ead2cd33f62a6c909c337e679e08a24c66c9aee5599343f66491aa6619ea55f2d09b8c67a65da2e48d9cad2f0c12633e1b0dcd3343ac24cb7683⟩
def b75:PLift (Impossible (0x2000100300800040000000000000000,0x220242000020080000000000000000)):=⟨k 9 6 11 0x8944c33920d30d44ab7c5e4a2607c28ee25ef51684cf52b4c2cb3b444e72425ead066e56b533483e5dd2cdd12b89cf8b49b1cba0a2a5a673f1d0d1bd10ac97bd4d6039c4e74b569f8ecb⟩
def b76:PLift (Impossible (0x2000100300800000000000000000000,0x2202420000200c0000000000000000)):=⟨k 9 8 16 0x15913ad0131b2e7cceb22d32d93e0c8068b393eeb40219a2837a26b9f181713648811983e4099306492e6cbaa96c93c6239ce22347cf0c32d999a6f86ed00f86f24e1abcc16a0d842a2040329820585b25d695611ca7c9780580e194d9dbe423000b61769816ccfc64cd9274ca100306e283b0ab49b68b0c34d996a5aad5e308bd1220c8978b21a559cfc68a93619af2975847dd78ec64b6cb1a7595502cca1b8d70db3b2e51920d79d25868b046596435e9fb92f900318234e06a2579ed18193c4c87bfd4c9a242b11fae573e60d2af0a87e3c182da2204606990cb6566569ce60e164803f1a93⟩
def b77:PLift (Impossible (0x8000002000100300008000000000000000000,0x220242000820080000000000000000)):=⟨k 9 8 17 0x12c777a8184a7d0d1a64b4eb24f85271358a170b5662e283c640e17ebc526f8ae4d5344e399ed82312b0f695e61128381e2fd64b4c8969900e398e6edb689ae6d0cbc29d7ca61c2850cb44c274c1986673e35267b4e907255200d19f33bc8d7b63e7eb7a525a25a038ef6900875a70cf6da40208e7c206535c86432a8d5cbda2443d8b2066bb4ebb0cc60dae5389a74acdc774db259f164e15c48dd5db931b38ce899cd80f5f4ac3a6534830ad9ae8a1ae6758ad5279f2bad332dc4d8a52652cdd5b03fa02d66e50aa17eb3a6bce66864037239d2c0f84274a8d6b24cc7d6ebc7758e794d5441a9d233e2c2eeb⟩
def b78:PLift (Impossible (0x20002000100300008000000000000000000,0x8000000220242000820080000000000000000)):=⟨k 9 7 13 0x15946e5354964e142997d25199d059a6785d050531317d126b2b52364c0534bf50a5866a24ce988e73c77260338524b269893c66ab752119d325b134a4fc749bbd1bea85f7423bca37320a6eb44e5370ec33231f16599a8a46e65ed6b9edc39acceebdad665becd5bbdf311aed86e82369962702230e981464b7000a1f2805af4435b260c567431c73⟩
def b79:PLift (Impossible (0x82000100300008000000000000000000,0x8020000220242000820080000000000000000)):=⟨k 9 7 15 0x14af5ed98276c29f31a5cec56e00ca93f4d3346306815b175fd8a552b70d7a6689222d0ac152e8c25bc5e53e18ad61a55a274e246317599a13a3725e2f8785d2626e33f02ce2fadd68b207498a3213a340088ccb69d3d5d004ca1570c192db58a08c534301c73⟩
def b80:PLift (Impossible (0x2000000002000100300008000000000000000000,0x8020080220242000820080000000000000000)):=⟨k 9 7 11 0x857014850a413c555cf302cc66a338b0afb3793185159866c96880cf85d271160803f88c688a78b0a7c31da04e0f9a8daa8d0c0b3550a188261368232c9c0d56b204acb10b31a6f952c96c0d96cdec35066364cd192035ca6a304d56863e1c73⟩
def b81:PLift (Impossible (0x2000100300008000000000000000000,0x2008020080220242000820080000000000000000)):=⟨k 9 8 13 0x59bc1ceb37e8c6b3429a4d0aed7eb682815e3ec82041afc3d04aa3e53a1918e39d2ad380642b16e3342bc7c42916701aea01466c99be86b51cfb3a3804da0342dac596d72f56f0c2bb571d28540f56b2a54329ae7f01a71cc6f7fccf6d0da80aaa415dae333583b9053814d318b359b093bd0057b414e02359a67e16a14f8b7dae46aa32dbc33c8d22861462a00569f0f176734cf8aa32da6450e5baa03ae1ddee39bb3⟩
def b82:PLift (Impossible (0x2000100300080000800000000000000,0x220242000828080000000000000000)):=⟨k 9 7 12 0x1130deb94481b97d1744af332d84d0a86f4430de43372f3a2f33ada2a4039d63da20e982d13817734c34f196b9a33d2665d32e952f21815d72498653518e340f3a08d94e95ccf69a44763464b1270aa432e977cb768c91777cb5236d5a520339e6134d2f411a9359cade214e5674c02187cac0e867521777c867ba75cc10a2ae9965615740b1fdf0d06f8453bc4f935e7e3⟩
def b83:PLift (Impossible (0xa000100300080000000000000000000,0x220242000828080800000000000000)):=⟨k 9 6 13 0x4b4436d822258f82156e35984503b1a7c0bdeb2501859d70b715ebd5accee9168825a238a79fac93d6457594ff6af2e8ab4789d9a3c5e30be1ae4401cc94b⟩
def b84:PLift (Impossible (0x802000100300080000000000000000000,0x8220242000828080800000000000000)):=⟨k 9 7 12 0x16b80e69933e44d167292283c73c3019d11bd8d1c9901d2795833368804ccbe56db249e1500fc6a4c95191c5660525250d1369b4ab33a60a9392fb694e23fe696e60ecdc6c93a1ac309435d9bd27329aa7927c60f812402939e663⟩
def b85:PLift (Impossible (0x2000100300080000000000000000000,0x808220242000828080800000000000000)):=⟨k 9 8 14 0xc50bd58558b1c2afa7664370b95a63d6ebd531751cc53c0c5dff5c0df0fc317585e224bbd59ccd7afe9daab2d5447325a214975bf026a338ee4b3709438dd7942b7a565d76aa4465a89deb511cee9eb365a297e662e810568cbca1492419ad370c71cca688ca30a5feb14f280caf0e35db758df4c785c2e57fac23a527aef6e15d744af313d4d5e293461cd06615d74b037106724fa663e1c2d773da63c6acc8b258ee490aca91faf1ae616bb4ab0a38759a44f414b34e16b7a8cc01843519c970d1264892ac86f0e06af32f06433ebc25274930acf464be20829c01584d01e169598a703b786385afadeb6b⟩
def b86:PLift (Impossible (0x2000100302000000000000000000000,0x2202420008a8080000000000000000)):=⟨k 9 7 12 0x266c2e11d89de02d093a5a0c49b24e969d6d6bc7a9d0290124cbd68d2bcc8bb523d06e8f597596d76eaa8cc26534c50e546645dd40caba5521a1d31e492a52e0344488461d7a385a9c2a81d2f8d664bd2bf86d70eb85c2277862d3b049c2dd609e8573c64cc2b99a437b68de22fa829e1a32ad3215f6d2bc2b59bf3⟩
def b87:PLift (Impossible (0x2000100300200000000000000000000,0x2202420028a8080000000000000000)):=⟨k 9 7 11 0x16981f5895af599a266fcf531cd1862f3538cd0e4d136a2372e24a5ae5d69c568b6898cd03d13a71c25e2ceb457807e0b9ba5e8824d822c1c9d9615e0da2e23d0be07d472c6d109f675a2d8e5779acab⟩
def b88:PLift (Impossible (0x2000100300002000000000000000000,0x220242002aa8080000000000000000)):=⟨k 9 7 12 0x12dc4c86991625bbd56864fc8c84053c64a28a410885388cbbaf668822c3ee69105169e0dd6f00897264202995633489d9c0d03f2bcf472fead813371a27a9acd0444a02063980537298596b371c0d467579305a1338e665d7209113aea491924af9ac28ac9275fcf01ae64b45b1c32f6ba1a20eba315ad224184dfc7642b512c315a2b639f123315a239ac2b⟩
def b89:PLift (Impossible (0x2000100300000000000000000000000,0x220242002aaa080000000000000000)):=⟨k 9 8 16 0x5cd61ac7bdbe7ea27169e5b8f15631faacb6bbdbe763f516758f3593381a9c73d1206b93c7b36389c49b15acd720cd7190d72ae19029c5f6d21a34dc98339f8d868903d24e992816ab4ce202f21ae5aad3261455afc81ea748014c0b44f57d043759c2c0c299ce16b3013a6704763367b910cd3af9c667cce16d916874ce2733c852eb71f8fcbe4c70ab577f1ca75b2f2aec0dc19d6725d78e06c527361a4d13c57812735acdc0c7924672af3b2cab4401d1ce4dd78d9926cb0b9dc29e32af323379739956534ebe334af2678dc7b34eb15fe7eda57e57f535b0d86e6649fba73e563f9cabb2f0b⟩
def b90:PLift (Impossible (0x20002010100200008000000000000000000,0x220242100020080000000000000000)):=⟨k 9 8 14 0x3e4c86794dcafcb57d5399d6bd300f329a53479811f2d564e338361be4c3b34c3066598dd4976bb1b8575fe70aefda21dd2414caebd66536887cb1b43ccd7949999f6ab38575864c82b51f299f699394d2c2bae4990d302b6cb15b15c316986231db9539a26bd079b25aacbbd14e3b6eba208d172e6a276ab26c3c4e2588b865bbabcad513bcad30ccb0a7aac332c0cf1e70ac7ec980a32e15c8eb7aae4c4789f0e413b5753d364d977a1f3a1de68ac616959e436cf4e1d58d7220d0bf4faed7611f175cd6a9f26974232cb377f577943cd591d7e6197792ecb29362b1669361a33⟩
def b91:PLift (Impossible (0x82010100200008000000000000000000,0x20000220242100020080000000000000000)):=⟨k 9 7 14 0xcd76e552719a542cc52343ef81180583429a3d2d54c62f4a756e1a73b699e847398cd1afa339a58ed0232a394d0a6211985b1659e59ac96a1779b619615f29f0283358f9023862f32fc8572119f0d56f6828568ce398a58ff24ed023e50e527ca08cfeb⟩
def b92:PLift (Impossible (0x2010100200008000000800000000000,0x20080220242100020080000000000000000)):=⟨k 9 7 12 0x676f755a670c61431b44ea055bb338534b2daa419daf0b2ca033ab33553a1155cb29b678ad9acc8c7aa14c2b29a65943563d7332510e497e749ac94ce1590fad92fb5f6916d5d1c94cb811f2e58d30ce0ca6a0cf563b70450cb0cb0cc71cff2411823d20463991650193f59acc70c65e865db7d51198520a7c3⟩
def b93:PLift (Impossible (0x2010100200008000000000000000000,0x20080220242100020080000800000000000)):=⟨k 9 8 14 0x9972550afb314d1474676469c73e083480512d8daa3b629129979a1a71ce13e9c0c5040ad2e92acc97002d3a71ccc74933f0ff2150aa5c30a6ccf13a4acdbc858d6a0cf57474676469c73550aff28df86cb7b385e932a33861414fb28421d90ad94cb06e5614c7d274b5618c28190a0a19f86e9a3929971a6193231c736664bb1da3372b14857b663358bcc96d5244a0c29e16eb5e96dc42918dca10cc70c32642e30cbdd6b1667fae145729a5159d298d82eac72e68cb588c65b42bf0f4b7c992538331a658d78c993031baddeed7f550d191cc8b⟩
def b94:PLift (Impossible (0x2014100200000000000000000000000,0x220242100028080000000000000000)):=⟨k 9 8 16 0x63e7cd30a2a56daf5f4c1699793022c16f944dce2930c998e709a341f2b90aff3a0a20ad7264948f3c649c4d3e35f15e2b9e265e8987a5864aff3e94cf15be5a0c56a17a5f9a2c878354b44a6523c61a331a5fe5069ed263e04355ae453f9e1588c9586f1c8c9a2526386c1972502619166a5a51cc69c2a1cb6c816e61d6fb0c410b2d9791a6c5fadb711c32ad1b622621507c3267b9323d340ed2e1920b1a02d32d16cc9580b3d2ed468e34eba5d2d06164a826ff20ae26c2e9ea764f7274d0f334e886f5853⟩
def b95:PLift (Impossible (0x2010100220000000000000000000000,0x224242100028080000000000000000)):=⟨k 9 8 15 0xb5b4b1c99a4d3a921336bcc8507214bacab19aaa1430dc90d32340ab75ce59213179e965b478bdd368130c769934dbd4c28659dbf87e500534662cfd2f4b5118668919e0c546f836b4519b414f97cf648cd2d14620d0b549552dd78a57853c5c52af2cc6a17b5ccd89a559377012e61a69bf1af34b84bdfc2d3a325b40431f75c248f763d5d053419974a4b786aa8c2abac169d747068ca5f23a32f6b2521ba5ced2ac29c566b779ad2da4eb9da45aa6a9f53fa5a759da6b84b70089ae26d16c93264cdf9fd629c1e7406a7465c0df1a44135c4dda5726880cff085ea619634c8abf2e53e58951d08ecbc5a39a9978086f9cc846bcc2b⟩
def b96:PLift (Impossible (0x12010100200000000000000000000000,0x224242120028080000000000000000)):=⟨k 9 7 12 0x9b416e9ec3b58e72bd79c8459f2b1d79a7c8fc7ca3de8066418e3bd08d0bb57e46639b1e85a447631db6c351da15cabe1aa95eeb4ce85f5473f530ab9ce89296a3916720c053d2c66a1fd5ca67d2deb32c948f73498c7eaa532df99abf0948743fac76f73001352968887e283a2c74b32c2b⟩
def b97:PLift (Impossible (0x2010100200000100000000000000000,0x10224242120028080000000000000000)):=⟨k 9 8 14 0x18d8426aed4046ad5c09a9c9ba5d3dcd79fa576d81e6bb7b9bf7fcc670604523182dd3c698518629f3b0c6c7d690500bf2d76d8f0ea2b74b6af958664f8682d7a6e46bdd7c9abc3002e3284623bbd627c43da4f9630ac7243eb5da2af5c8da9d0d566f72ed4c0769aaa74b31ced2bd5855dd2e47e3b5152ad9617acc99cd2ec62bc212ad5855d5e30d2e2bb9a8056d14d10feb1da75953610156c083364e4c2b11aa432141e74aac91c34515ea50ba072bad4c73d495763f9a77a1eab8a97756315b635a9a0c569de826b0ca0b1e5857a9ba472a6856b90bd068fd375fd70c5f036c615a5a33⟩
def b98:PLift (Impossible (0x2000002010100200000000000000000000000,0x10224242120028180000000000000000)):=⟨k 9 8 12 0x16d424a746bb554431645ced1173dadcc5c1029dedfa059a92511334cc1066f0fe8ab7e6aa60af59a77c9166fd2e4a36bb5d9957ccc96993b00992cd643c51b9375612a14115855ed64b4c93bf9e0b35d958d726d056bb3476bd717885d91d64a77d12f682946ef6a73f194d10edecba2f52547564bcb1857036c40d42926cb44dc855dcae4bdd678cb5926537cfae133f1ba812f72da67f5302ae06d965902726eb24dd9928160d2ad7362b8850af7c10cb926e421af5e796626e99f5cc86c972642e8f68977e35cb2957fcee4dd5878b52b9d969cf4b⟩
def b99:PLift (Impossible (0x100000002010100200000000000000000000000,0x2000010224242120028180000000000000000)):=⟨k 9 8 13 0x15be1d78653d4f2a3087f5c2d454a1ec26919c7356628a310be5464562bf5d0dbab19564351b8843ec8969df35f90563374b52b932696e9ae66325a3411ca20c61442c66ed0cd2ad36b1fcad264f3a33d2e2ba521b3cd2deac62b4c98f976354f3e5d21fe5348ced36788c2b4e70c2d5c364d4d36e0720f76179466210b7499045a7aa6919e65f9a4c3b1ca4527c4662946fa933ed1f361c56f34aa17ee4cd123d0619b26a21fd68de4eba1cea6bf4e03a397320ad11d9615bb3⟩
def b100:PLift (Impossible (0x2010100200000000000000000000000,0x102000010224242120028180000000000000000)):=⟨k 9 8 12 0xcd467a51b8d0283cc96a9f6c325a51b990f9c578af943e39f0ca18d821a5d0cdb6655996435f9b56315a1b34c567bdd1566394a91377eff582f952d9735aa6446050eb25b630ae9504777e50d0ad668565359c26e96946f75e39da58f7e64cf923dcc84351990d62a190de0231a697098e3a99397f9565d7b5fe6d4ab33ed7cfa7c5619f20ac29d0d7e20057bc2bd652503f0d4c64cd55405f9b6e8c7a314c11f2d83b6d8ec2adb6e033c73566d63b6d8150bc3a4bd614d09a73⟩
def b101:PLift (Impossible (0x82000500200001000000000000000000,0x230242100020080000000000000000)):=⟨k 9 6 12 0x176c9546f0aad4ed55845dabd2b046bb50196b37143e5344ef0ad548ab2d4c4156c3a51aeac926aacf296b03e8abf2c97c23240ce1e383c5c9b0ddaf0c80acf4b⟩
def b102:PLift (Impossible (0x82400100200001000000000000000000,0x230642100020080000000000000000)):=⟨k 9 7 13 0x3520346b94e1424202b8c1849ea421ae39a6d4293e062a80146bfac5426a0d598aa8220a4815b1b4c66a731c851c60a148e7d0d700ab1cc5f61d769e875b63b791c005b00cdd7c0d7a5e2ed4d1e6d9696558a14f3a285a0eb335eb3e316081af0b⟩
def b103:PLift (Impossible (0x82000100200001000000000000000000,0x630642100020080000000000000000)):=⟨k 9 8 15 0x10350baf6a04d32d36aa9f0cb5da14c30e5cceb789ea5cf51d6f93e690f688c9448e49c88cd37437c84176d06b91025faac6497240d41a2a08ee55a475b2180ec699e889309a2149847b50f9cd2da9baf56c289a67e9940a21f0fd247f203527cb39e6e2341a35d16862018038e7890a1a45d2f39f8d369f056b504749e6f5c3da8a92c9810b9e3c19ed726274ff1a2d4c669dfd580ecb8da07fcbd3f2173c7311c288c1de5f8943e7159afde39d01443e1699c2fa2adc6e1f941bed70ac0d402af39aed7a80a4df2f425b6780922de28468a2c9cb708b0251c071cdab⟩
def b104:PLift (Impossible (0x8000002000500200001000000000000000000,0x80230242100020080000000000000000)):=⟨k 9 8 15 0x66536a0db3b594f1dbc28894193335cae37ae72807438537e38e1bcd29b87723519e8051068943933bdb60c8a6e57418d70334e880c9f226e81f99ae1dc84cdad14a1950338d7f5a2a34106ace18676d11a6dab3aca9a260c5596bb406cd11e5959920f9783f781632acf2f4cc85c6673874b67ca79ab48ac69156bcd3c783c469c9fad10cb2d22fa5b95e3b5ca0d64ce26d97840acf4b⟩
def b105:PLift (Impossible (0x8000002004100200001000000000000000000,0x80230642100020080000000000000000)):=⟨k 9 7 11 0x1c92bd0fc26108d0204ce744ff3aa75b610d138af134435a4c3c789a21abdab4a275f854455b56535c6e24cf4b1ee73ccd200e8559ed04e80ccca8994d61a0ef6926883596d0055a061b8f1e3994c6ba934b29a57c0e86f2547d7c276e534b7e763⟩
def b106:PLift (Impossible (0x8000002400100200001000000000000000000,0x80234642100020080000000000000000)):=⟨k 9 7 13 0x2348eebb559b5853b2bb6c1568c7319a84f69aeddbc2923b5bdc848f766173a59a59d0bc450d3a5be7a542d499a853818ed83bd0052e79621a769fa1ef02418c42ed7a51da602b0a8298d70349bab13697742d0f0980ac1acb3634b71aa9267a4430a033051a357bdd9a2c720653455666b1c8201e0156e3⟩
def b107:PLift (Impossible (0x8000002100100200001000000000000000000,0x80634642100020080000000000000000)):=⟨k 9 5 9 0x1c94390b1b658360492c80fab2cfd166b9b53155bccb4dac22b⟩
def b108:PLift (Impossible (0x8000002002100200001000000000000000000,0x80734642100020080000000000000000)):=⟨k 9 7 10 0x4260e8a4c7ad166985dac0d2e32ddccf1ccf384d7d0d027197be3803a1d0d025ab25eb8e00d6bd5c3e56cad5275470f5eaadedc711cc47e34a73aa07bdd99ae5374f88a2663509b059618d6970e1783⟩
def b109:PLift (Impossible (0x8000002000100200001000000000000000000,0x80736642100020080000000000000000)):=⟨k 9 8 13 0x72db396d8c5f2e963b40f82d985bab8d2c62899c2e53c2e1aaee7076cc4a1ec9a80714f5c25af34a130b860791bb9a1ce58f019a893dcbd783c488feb8caed1e5930217095a91906591abb66e9b4996b5a2b9db84b616b11c24c426d2d7d918c7964dd6a99d60d1592b583201e4af89a35b574ba43565aa469c7197e088cd0ecbcada144d06d91a266d1d603256a2d125eb07f92efd92d00c44571ccb2f5f1a3e36cc58d5e20a24c46d4fcf9e8f45b3ec3d624c18a9d590872ff9f1b0df167b53a5b0d5ba89301a93⟩
def b110:PLift (Impossible (0x2000a000100200001000000000000000000,0x8000080230242100020080000000000000000)):=⟨k 9 7 13 0x156d95963d1046e974994567cf66e90cbabca48c34e82f26517a9b5263916f90b4f4b44f2e019e36a7920c0b35b2417901f596a694dc69df8589f20ae26a70168bbcf91d6e31a89b79f1f920f2bc74a1486b9cbfc04d2e2162be06b41ae49b8d02a0c170b719d3⟩
def b111:PLift (Impossible (0x20002008100200001000000000000000000,0x8000088230242100020080000000000000000)):=⟨k 9 7 15 0x71a146b859afd3c4c4df005d5de587e58b45c3836a36cbe379db0b88335f144c739b27cea9f27e475c57b349be7cee881e00eb4689c55d32678a135af26f8596669a264b532341e8eb365893ad06d64926fb4063881b47bb321aad8be7243b2f0834b⟩
def b112:PLift (Impossible (0x20002000108200001000000000000000000,0x8000088238242100020080000000000000000)):=⟨k 9 6 10 0x1a99e59ead8350145239d38d58af071cf9448d4ea5278a81c367c7342c9d46669b67c764d56b8f2e32d9a19920b15a74d4c0b⟩
def b113:PLift (Impossible (0x20002000100280001000000000000000000,0x800008823824a100020080000000000000000)):=⟨k 9 6 12 0x7059cb91dd16c3a4050d49d0d11a6d7ae85f47092eb274a1816908351dd463fd92e8268b41a29ffd1595b502d269caac927a5b27c9d3e0a74f1076368b26663⟩
def b114:PLift (Impossible (0x20002000180200001000000000000000000,0x800008823824a180020080000000000000000)):=⟨k 9 6 10 0x5c8119d967989ea67b4166ba8d090cd306a0cc64cd8b5ca1613026f54d955549e2505118e078d917352157b4cb7d451d106b⟩
def b115:PLift (Impossible (0x20002000100200001000000000000000000,0x80000882382ca180020080000000000000000)):=⟨k 9 8 13 0x31102cf265be5ecca6f5226ce4e9de73993362ca6972323b5099d792e840ca6b2e24e9c9743478d12c14d41de44b65932faa4c9e6e1744ec0f335b104cceeb41485345bc124b818d7c96a49fa911baa93457572f84e6cf34d068de6d84103c40fc4d976136ea7c017393a68331e97e96a19e4bf235f9ac9331a62d14c68ba311aa50137ecf031a584da1a34db24620605d658fd034a248f28731e5615d2606e6021c99aad5a06697ca74b39706bacba689a2b5f82c7f96197287136c29334cd7d3c24ce73a5aa832883588f95d3810e6435ce56b4b51c73⟩
def b116:PLift (Impossible (0x1002000100200001000200000000000000,0x8020080230242100020080000000000000000)):=⟨k 9 6 12 0x15963f32c414d015ee4c8041624d862d18c5547195bc19a38e66923f2d8c0a2b4b4c81eacdb2c7aad71b5fd7b9f3fa62b5a3da04d36f8d5be1878f97d561d74b5601703⟩
def b117:PLift (Impossible (0x2000001002000100200001000000000000000000,0x8020080230242100020080200000000000000)):=⟨k 9 7 14 0x11688d51481c101530fc8278ac703f38cac78510788d61592857843c510d2eb2c78d6d696170ae02807ab3dcba549a5196b53f3e7356a78f97238c92f83e65ceb2d5de98100b81c3442e36409ad42ded51d1183564ad46a11f961c57637c7517762da01c73⟩
def b118:PLift (Impossible (0x1002000100200001000000800000000000,0x2008020080230242100020080200000000000000)):=⟨k 9 7 12 0x93d7b50ca1252e675b4689a27c8706b5d0db3d0d419012f0b1dccb6a7500fd3e9b2df263b8f31a2b30456eb07520afdefcc940581a8c98d1600b341ac78138e6d5f28d0d4682bd219aacd66ede35f5e2e33f334cd5a9c0c0b⟩
def b119:PLift (Impossible (0x1002000100200001000000000000000000,0x2008020080230242100020080200800000000000)):=⟨k 9 8 14 0x1b24208d9c2c66c25f9e971352681f9cf1d84da758570b14335c6d44159e646887d7492ac1a6269b82103d55bd925cdd4ce03d56ae130942604e39b6608335f9a5b670b2dae7f2509853432b16158cd20acfe995a883881d6633a7826af93e0cb8b006d9027aab5c73fcab1cf59ae7c4bf32da07c5056c5c264e14e7685ec5a3159af592055e207f9e41c6150374e001150c84d51c60c4cad6f981c731bdff32524929733ada344e338148d90629009973c7e9c1a24c1ad78371254fce1b11cdaba1b0286a73718515bac515e79dafaf161610056d90a40acdd60f0c0669605e13⟩
def b120:PLift (Impossible (0x6000100200001000200000000000000,0x8021080230242100020080000000000000000)):=⟨k 9 7 15 0x18d43e96242c659f2321a90ed09d0d40856348cab98aa1f4acbca49d66c956b500bca3a1a40894c79fe4b34316ac928c333d0dd4c7735d2c818d4679fa7dbc39183629a350697043c595831a9384a9ed87cd16a544cd20a2063ccfd6fcff207b5596ac5623⟩
def b121:PLift (Impossible (0x6000100200001000000800000000000,0x8021080230242100020080200000000000000)):=⟨k 9 7 11 0x332d5ed60bb55610df3c239e64c9e64870acc7351a2fd15ea36ac293acb8acf0f563988c554e2b6cd36903e621f9966c5572cc77823a688f11786a22b908a1567c662b6a3502d99ea74b28eb1424dd3651545df128ea802bc2663⟩
def b122:PLift (Impossible (0x6000100200001000000000000000000,0x8021080230242100020080200800000000000)):=⟨k 9 8 15 0xa1aa79cb1f002fe0e2d544731a7eb07d0592bf86a4db24239590bf46234c82a37e76ae779a3415ca6398d76cf50ab6ac2934cc70476bb9beec51cd46799a1323b9e62fb015baed6e2868d68a57a2fd6ac2198e86e168da26692ed21bf3a58390dae4b8ed6398d7a1aa3d58efc1c293acf1c2884e639b811eae87e7fcc977eb6cd1056a436a38a3a4ed665c71c1a74376b337cdd50093fcc728b2cc52537549b65a00aca6a57a22198e1323641031db1f9ae40f6afc85ff565c508f099ae9e674533d6446a4e196628b9f940a3352ad84732da61c70953db0442748c6fce86e92b1b25590cc6d2a93f4b2813e0ca07154a63ccc703c4a9d95c20218951aa48e04cc6ca673e00327b5b33⟩
def b123:PLift (Impossible (0x2000100200001000200000000000000,0x8021084230242100020080000000000000000)):=⟨k 9 7 11 0xa973aa6c3f36cf530aa49de536d40b41ae5078e9344c999aea78efcd942bd1d2b6415ae39ab086b34cf0b1cdf8a4dad124a432eea24d3684a4b18159696b340f8481cf89b5298165328f7423a6638552703⟩
def b124:PLift (Impossible (0x2000000002000100200001000000000000000000,0x8021084230242100020080200000000000000)):=⟨k 9 7 12 0x42bf386ac73c4f24c38e1443f3858e60c9efc3015b170933f02daa2398d76a7b5f88329a69f1a2915965816975bd822b392c5c736ba56c8235c739ce96ac21d0d4a650116408e9a91b39ddc9942b1a703⟩
def b125:PLift (Impossible (0x800000000002000100200001000000000000000000,0x2008021084230242100020080200000000000000)):=⟨k 9 7 14 0x885ecb4095889c2565d3650acc66afcf5639a2fcc4ab1f8634639fa4089bab02b62cb696d11c37e224e964058d8cc71cd2d972a33278844b5149a841b2e72c6a9825de968c73d184db6ff47c3143469ed72b74f85cee942afea1444735610c573b8901529a268b33e0d721a703⟩
def b126:PLift (Impossible (0x2000100200001000000000000000000,0x802008021084230242100020080200000000000000)):=⟨k 9 8 16 0x313d5dcefc0aa4bf2384cf52fdf069d057a3a1aa41a40f9307fa5636639ed6834ce34511dc6b3da7b689813cd43d496359b65e96bb559a4835447379a544ce196d8190fd32b7eb63f92344272b686ed7a4e5c642f8e7d68d17d36405a5cad21f0ef3206ba92065b74f0639b9f436db9f256fd6c5a242ffa8e68d1e4a500293fc907e7f92034f87834286b9920637bfe7e35c42c7323ebf30aa1a14b34280ad6e99976b8c5dde33a11064cd1162215bed4219c68a2398d7094481595831bf196cf45079ce1e970ba94252316842cb88e7b5c263ba1256aa447c321f6589097c31b2333a91068d381bb3⟩
def b127:PLift (Impossible (0x82000100200008004000000000000000,0x230242100021080000000000000000)):=⟨k 9 8 14 0x316c239cd010c5548644136682c5521ccd22f38ece0659f2fe268427692bd624fa64a6a2cc8a6841d9fd66aea83e9baa020eccd7eb8abb3fae66a1302160f68841f0cf6b2d0c728cef325c0f2998dea604306d8dd7c8241ae4fb4493862a4ffd124ce40dd48493eb2ac94d4478a80cbc9f80ac726b34c96dbbd78e769f2801f594662b4e9f93848b7c06bc39ce773a3d623c2d26a0adc7b7eb8729ba7386792b520c8760a641e1a331cc5347011deec9506af0addfd3b749bf5f4d54414eed5ab29d8d768046ea4ec8b72553f3339a0339b7cc46f5c73⟩
def b128:PLift (Impossible (0x82000100200000804000000000000000,0x230242100029080000000000000000)):=⟨k 9 8 17 0x12b62b8d3a698e9b3ad8e19759a04d09e0d4238cb69922822470c56d315589cd0697058e32da8491f5375906b0cdd769eb375a6d6ae30cd8d66fb5bba13a9d53a1b0a729b6b35b9a1166c8f46ebe4c2f3c3e976c73563737563d59f484d76a2ace46092b0923160f0e1566e322c72b9327796a19620c051cd91c3560530ca0f065142c9063e9c6d8c864b5f8841a2cdaa72b51845daf97b62b347db6405180a785be6b264059f286d26720214a592707c11992dc02c41b142201b27cbeb526e95249703⟩
def b129:PLift (Impossible (0x8200010020000000c000000000000000,0x230242100029880000000000000000)):=⟨k 9 7 11 0x62c0d92b2faac50db3ceac2ed56164eac473427b4e15d9c0d487d6ea8725b65c732cab3866eb1dd7690c19c2472acef3f4c51cd76ede4189eb7183f53340e64d4be2d5e28f805435db679d20ecd8de919e2d8704b50725c0f1473a2020f0b⟩
def b130:PLift (Impossible (0x82000100200000004000000000000000,0x230242100029888000000000000000)):=⟨k 9 8 15 0x2938d508b461ff4e1f6c731354c6fba381f40ce10530ae86cdeb3586840a4fa15a785ed675a4d0bf176f5a7ac7e58cf31cfaeafa3647d6b373e29c12ec0eac6d724f1ace575679fd56249aadfa8eeaca5a8ca1b37997f4ecec1d64341a8b1faced4c7d2b08be5fa7a566d6bb4869b42fe014f1559f562b924c399b940a5626d20f78afd63342b15566ece46134c6577be7691e43eb4559dcd3ac66502ba489e39c33b9a14ca09f7e9cbb5925eb59856acb9b1cd39e20783b79950d2cd46f81934669b55927fa1603f42cae709be48fa32ca68b10b527995250d32cf68b3a194d9480d1925c0d13015e06e8d769822e061683⟩
def b131:PLift (Impossible (0x1002000100600000004000000000000000,0x80230242100021080000000000000000)):=⟨k 9 8 13 0x9b5db892d969563cdf045031af1320886b46315c96d9a92068305a263ea8ca2de06b34a88b59a35b8f92d4ce12983e0002c299e6ce547932e9739a90866b44492ac149be0aecf0bc66826cd742c49a92145c0d724920deb7e6934691689be636d46a3ec9b5300e4c0e62980d568d196c5a4d9ef442a9aea49ae2020c6bb9ced83a7218a930456c1ac18656325def05146a4e7060451c73⟩
def b132:PLift (Impossible (0x1002100100200000004000000000000000,0x80230242500021080000000000000000)):=⟨k 9 6 11 0x232a78ad13c98093a8d48353026b930151cce6646ac68a43b4e0f25daf5d5b8c060b87a480ef2443dc01f0cb9ae1759afa8d468730332c0b⟩
def b133:PLift (Impossible (0x1002000100200000006000000000000000,0x80330242500021080000000000000000)):=⟨k 9 7 12 0xb6e07e23216098cdda19a83c9b8d3e782b36cf0b15a843c6622f923697049bb3067c0ad59594cd1f602b85d014419edea671c67b46b7afd2a47cca62b466d9c64224166d424f8c0b81c4db3f80513e09add7328cc43522b05eaa24161d4eb6b1a7a01c73⟩
def b134:PLift (Impossible (0x1002000100200000004004000000000000,0x80330242500021082000000000000000)):=⟨k 9 7 15 0xd9c541859ac0cf6e084e869056668f9e0c2c330ed63481c7d7134682b6516f8c0ccd3acb5381bb30cc56e4035339d6519e2d1f610016a47ac961b831c0d157d064c80f5240ed983140419526ace73442e524b6c331a419cc5c604c56f9353a8078c57cb70f35c73⟩
def b135:PLift (Impossible (0x1002000100200000004000000000000000,0x80330242500021082004000000000000)):=⟨k 9 8 15 0x4a242eea968a744116c6038611ac14058e94cb3adaa6951f20d6659ed1260c61d544cf6b57460025aa5f8c17089235a2f8e2b253573c77019f26b45453bdc949b6c850d34540acc0b5485eac35a2ea59ac3767a98ee15479d72b5741b08670d138f1a3c33d475bcd021267b55805e696681683d4b0e078a19f083c2cb6a9159147b55824d8752cd02c6b5ccd1281f348a67a2b0ecb675a3e4ea1e78e108ea6cc7701d64023352e1ce15e19c2c29920764a338e634d9200124c568ce1402402d59927aa6949db6c736ca4ab42aeaf12521d299f35d17898604d92655e586449f0da252c564b35b0e26f806093a9850d2ac26115925584bf765e59981635b6d6ce13b068eb65c19e54be56a41f0949ab1064fb⟩
def b136:PLift (Impossible (0x8000006000100200000004000000000000000,0x1080230242100021080000000000000000)):=⟨k 9 8 16 0xd769c4addafaf72048770c2068990e214041344fd6f92e297819570ed6172963cf37ced23cc0188e7334184cb3ad1d5f9b0ddad12dc0648762b08789a3dc7435e9594d966b731499e06e246120c941967aced6c27314058d774d94e91ca3cb3642e011d0c9964e804f5da739ca4b2a4c078362b39a2b549d0daed94746064e6b32d92b01af196063065672b38734191cc47b902e23737cf7864466599a2cf710f3cc144935645cc322b6595619dad49f332db4b4c9f9997a1b678336acb6830d606f90260cac1b9c66460c319ac1deb6b59a6771a53⟩
def b137:PLift (Impossible (0x20006000100200000004000000000000000,0x8001080230242100021080000000000000000)):=⟨k 9 7 12 0x8b1c4571ed29714d871436cb45da8ad19fad7652470cbecdf3e6584d73923d963cf324a0c21ce6df9a2a035e0437119b3b08e619623e30027e78971b588cd58f3521bf7daafea2ed0f38e6a3b5a5962de2d35418433a013b26ed3af147b48f1474e67641e68a424743711add6ed6ea343dd16c49350f90664332663⟩
def b138:PLift (Impossible (0x6000100200000004200000000000000,0x8021080230242100021080000000000000000)):=⟨k 9 7 13 0xf68873dcda4f5335266fcc182e4b1e6a4cd471cd66d53abba967528a4f24193331ea4a8c6a4a9f9ae6282b5ca932f4e20f46b942b0b9f1bae533553c100311ce14ab5610db267d1b5aadf23aff805b2e291bce528c781735d1f09139ad629d2c73d50664d49f4d02fe799293a6a10c99662a6879a6d8e30cc703⟩
def b139:PLift (Impossible (0x6000100200000004000800000000000,0x8021080230242100021080200000000000000)):=⟨k 9 7 15 0x6cc77fa0ccd72a70823b9a857436a9f5335350adc3f359d25e6b8df90c2d8e39933acaed2bd498d28698e07c91137a283a1b02c715b5e666bdaa8d541c73b5118d6ebc790eb67c523781aa548220ba1a54ac1a6ea3455c3e94643⟩
def b140:PLift (Impossible (0x2000000006000100200000004000000000000000,0x8021080230242100021080200800000000000)):=⟨k 9 6 11 0x1ab0f57055ab0d42b63e1615c6fc35611cc99c24cfc0b2c78e635acd85505590e102dc8d3852bd49a3207498ee35c0bd6566a5331a04cc78933993c4a8f6b⟩
def b141:PLift (Impossible (0x6000100200000004000000000000000,0x2008021080230242100021080200800000000000)):=⟨k 9 8 14 0xd9d50ad8fa4e8c96a246995ee02a068b9d00510e18af1f45b1f9c674f4ac38689060d2051c73851a3ca295fc3219e4af424d36b25a341109e48f3e06371e28d0d74c88d1257bacd31a3185749c2eaf4b8415a35dbb5c24cc83f399a34793c98c68aba48d0d72e699450618ec729dae948e4cda251ad471ced4943364a4d1857c0cf3b5f251bfa8d310e3b5d08ac58d74cc5e8cd42644615a65323455a66c7b499cbc1834a38e62bc79189a3c2b46fcff992ecf27cdcce68a2968362905f26d8992af6949bf3d672c43c91a315e188fd5c2642bda8e0d3b5c224e5056ab5380cf5b958547351cad754e056b491ac5a0abf551ec44a93468962d06492bd040eb36106d74b614490184331e13⟩
def b142:PLift (Impossible (0x2000100280000004000000000000000,0x1084230242100021080000000000000000)):=⟨k 9 7 14 0x2b2e432f2039f095c82b45980cac568f715b978d1933a667dca9fabe79a9960325cbed98ad3532cf9bf325161f32f5c9d30a70bdccbcb2673a6e41235019d6f5d7c37399b9c91e4da22e4f9d6547632bc571d64e99c2553c731ac16cb891a80cc464a85644b437c744a2c14ca3875ae649acd7617289b435a93⟩
def b143:PLift (Impossible (0x2000100200008004000000000000000,0x1084230242180021080000000000000000)):=⟨k 9 7 11 0x332e7253184d350a62b72f3a18ca69aa3322cab6ea6729b678564ba961b8c9448c2c9062329a8dd8e4b7ab721ac558127136c45197e4db27453d41f8db2cd76b25b1cd309a0c2c83046b36cf8a466eb9c32c9549f8cf69d72c8172e1d228958f614b4664aa764d9032c6598a61d676b11baed170c0801c73⟩
def b144:PLift (Impossible (0x2000100200080004000000000000000,0x1084230242180029080000000000000000)):=⟨k 9 7 18 0x143518efeafcd1f2606394887eeb931fb32669b64ad713bce151ae9dbebe2811b879be5e09bbf329bd4844fe44ccc6c5a2e706d8a4d4fcd13a18c8bf4aadca466e93a92d56c8c2ca11e8f26a0d22b1b0320132802e2a4e9c960c9432474cc7035cb531ee6b93269b7c82ff145ae5a86344a250b11a6d76f859432c29b6dc6c91ba17eab472679567493af6b⟩
def b145:PLift (Impossible (0x2000100200000004000000000000000,0x10842302421800a9080000000000000000)):=⟨k 9 8 16 0x31c5c62b50bc0570c0df193371ad9d67135c0105e9cc66ed05471c59e2b40b09ae4711c6af13e35a7495a133a2d36a31412f9fc814c42642f7632548c9602b847e099bf38e02fd78499b8f53f427cb48e38dacebdc897f08dc00804c7a912fe13275a83cc97d9e11ca9ba311e24dcc615b0d43e18678267434ebdaec68d9d4065864b449d5e4c0e81759bf3f1a75a89e2c1d6d724dd646b1688075d9065185df13cd9733446898ec63951c73c66a92ec86032cb4c9d6fceb6e16293344c5532c9d7d08c116ca8c81b8cf30c7167ad2c1e709c1d7b5cd3⟩
def b146:PLift (Impossible (0x82000100200800000200000000000000,0x230242100021084000000000000000)):=⟨k 9 7 13 0x540bccd0aea7095a58301483a48170ad70ab1b4e109b65812e58456fb783d58e93254902e18ae1b1d36d398ad90cd34f811aba48170cd868a94db2da90bb55649614ab64963066db4d5abbca9324c3307c2b7f33729ba9075dac66e8f9508c36f106f5c8c26fa581d249076404ab158512d22a125c2c703⟩
def b147:PLift (Impossible (0x82000100200000000200000000000000,0x230242100821084000000000000000)):=⟨k 9 8 13 0x43e5947e1e50fdae1ea7e6d1d6e35c6bd70239735f9d8cf3e58f5619eab2dc69d709fa7e12da1b5a177b6c734dc6aad8ef03cf6359a75c908693429e0a7b07d5ad476ff5c70498a8e473b4ecfeb3da05fc1f0e87b40b9f0e8ece073976e9c811cd0bb58e04d52097c50b81e53419e740518f79113591f71daf596305ca62f29d48dd9dcdc440530677376939dac573236da1c940d0615aed561d5a964ea39fd2022cb3350ddf6c7089b9aed426bb647a3352ccd43390e359a253f05415bb350ac72ace12dde470c29c2d6fc96f5212029df05620d8e643249d3e69363b409831cc5e00294b1cf0e86a1f4999949fa52e860b2594d012499fad49c0cab⟩
def b148:PLift (Impossible (0x1002000100200800000200000000000000,0x80230242100021084000000000000000)):=⟨k 9 7 12 0x4e40eb4e5fe69d6126c2132a271353bc05a12f0c61637cc1d68cf6a7510c66a9156faa172561f9be478016f8603239b566a67ad21a2e802b74c37b18174353b9289760b59240a47022b⟩
def b149:PLift (Impossible (0x1002000100a00000000200000000000000,0x80230242100821084000000000000000)):=⟨k 9 7 13 0x2492c028ce0f20cfc78cd289e277c33c4d225ec6499ac93e5e2b0f53e7a209106492ac7370f92ad3be6b84d224ec6494193ec15879e13af166b5c93019e76024b18ad34b80678d0665b249560d8e217e5440b63cca0d399a99ed46561a53⟩
def b150:PLift (Impossible (0x1002000100200000000200000000000000,0x80230242900821084000000000000000)):=⟨k 9 8 16 0x335c3cd43e8b6b406a4379a337420dc65319b397e6334c20cd5c64cc92c094484aea65b6a42d80ab5756b5a67588369398a81e26d8c19ea76936f9e8bc90928d443866c971c7371a636cf15b51cdd6b31ce69e347f95842ea21c24cea71e3e952353ce4cc26f81278a168381aa49bd649bcd239ce56a3b9a4c6833486619ed66ac3a9c6a924a12929128837103fade6b24ef60e320ace769a9090ecc55a9843359bf4bb4045265079c211cd6b31b598e70ab3ccfd6e3a1ba764ed6144e64b54924ca65c315b29d6873bf8f15198a93ce4d64b7391c41996f068b0c7d06408cb92862bb6d92d524de14ce2732503d29c0cab⟩
def b151:PLift (Impossible (0x2000100200800000200000000000000,0x1080230242100021084000000000000000)):=⟨k 9 7 12 0x227cf3261c37c87b4d375c3a09361a1405c0df20979a70d5a433b1ca556bf187697ee0cc43564b7ca486934ce4fe6b51d686643d58e19fe4498623311159e568f6d77019ed7e725a95dcc623d30c808cd0ba5b35e1824ae58e2acb⟩
def b152:PLift (Impossible (0x2000100a00000000200000000000000,0x1080230242100821084000000000000000)):=⟨k 9 7 11 0xb9ae364cb7910a8b5ced36519884192d116785da10831278a6d524c9d3338841b930cd11a50ff1ae418e049cd3e1a8cd69c5a6661606837055d666a0f437468dd32fcd32a34ced08ceb⟩
def b153:PLift (Impossible (0x2000100200000800200000000000000,0x1080230242900821084000000000000000)):=⟨k 9 7 13 0x3d5124cd26e8d3219403bf3529db16593a40b4827237eb7e7c9cbcca2801a98e39a265444c63f92008b71865729cd038dac73a0c88cb511a89063669586321e20be9327d79535d91cd1e1f22b46e0f119699794c708b8a316899bc73e3b2be699327d6a4f14e590a641d10640c703⟩
def b154:PLift (Impossible (0x2000100200000000200000000000000,0x1080230242900821884000000000000000)):=⟨k 9 8 13 0x1324715a4dc8e6379a2aecf7287b087c64cdf9aad5adae11216506532638dd5011dd64847708329e26715a4b7c643157e6e099f0c72895a0668ee6a0c5f10ab483266fcc93e4c368b41b59ab071fd6eba971927c5920db2811bed799c44b930a7be18f42d06a4f525354824d0e599210cc7038579a83298af9fcb1b3d978d9516c219e2f9f44831619334c98fa3ac2a0f29826462c70c49da5d83bb2935e127793371a3b98f308325ae4861d10c562b6b42e39e6639e7892c982b3⟩
def b155:PLift (Impossible (0x6000100200040000000800000000000,0x230242100021084200000000000000)):=⟨k 9 7 14 0x42a85db43dc9d3a4bf3464adcacd556d7138059d35526cbc666a6bf5864e86b5dbc1f963320ce56595a1d62adb64a68df94648399b35d9229d78cc8bcca274f31964e82b82d140fa3b2c33a4d9623349d10fc356ac6693af168e5c9ad14ced5d26cb8e749ae01f036cb95ad5b53⟩
def b156:PLift (Impossible (0x6000100200010000000800000000000,0x230242100061084200000000000000)):=⟨k 9 7 10 0x656a0a8e6395ccc98ac7392d48e18c56383ddf9b931cc1350822a9e39d0d7521bf30678935b1a424ebba05c78d4e86c11d7726a4c9279b3c5176cf9c93ef4350fae0137c8f3da68cff3851c2ab4c72c66ae087d74362be1a65d0272635a4d9a0d72478a1c985623⟩
def b157:PLift (Impossible (0x6000100200004000000800000000000,0x230242100071084200000000000000)):=⟨k 9 8 15 0xeb75a4aac794d21b94e065592a53753035c34529b7483fad56977f5335ea6b8d47441956d76f570c9d6cea699ae9633749d4e549947b4ab67b719a0ec59321aa0b90aa2b76ea3c2e3d7aa60a737354a0b194cf6c5170d547756387ab74343103822cdf61014ed26d84194cab8e6d9daa2cca3752500a9ae93633da636906aa8cd2e0b25720d77e6e668f3c32f52fe68134660c25de18d1e6d543219874c9126549b34fbe40b8edc4503feb8664a8537b50150d4823⟩
def b158:PLift (Impossible (0x6000100200000000000800000000000,0x230242100075084200000000000000)):=⟨k 9 8 14 0x629963adf91a02cf257ba9d4510a2c141b5355ae2a88d2e86837a02106d5e2ead3a1ad26e972b6ce69f4e516eb4482b99978a679295f241aae62a8dd487b446379d6e6b29b434cf100c6accbe558aba645db7499352b98ad2b56c349695724b1ea48f8c74cd33af699a90cbcd4e9a97a1e9cada233114b736b9a257ed3867734a86b25a20c3f4bb4ceb3ada166b146790d3e016521dc103a066893a2a9d6e2f149d0eb455320968864362939c672841d106858282d36cbbf8b9c23e0880f3f530a5ce9e290823e6ca9ca3a9086e778ac4735b93⟩
def b159:PLift (Impossible (0x86000100200000000000000000000000,0x230242100021084200800000000000)):=⟨k 9 7 12 0x49f0ab50849b4c33e1c9be4e90be3f2e15f865fe606957e755ad4f1f2e6a06ecdf18937c996a4e5204da791cd2edb47270c42a1b0ddab0660a243202e49b2da64905c2326f48a15f8d19926ce49f20ad56a92cff2f1ce4330cfc90b5c9971423⟩
def b160:PLift (Impossible (0x6000100200000800000000000000000,0x80230242100021084200800000000000)):=⟨k 9 8 16 0x62618d5da915cbcd64b6cb5542d13849cda7978b50cefcaee6481be7a1a559aba1a27cb5c8976a2e7c6a4d7397aadc2f1a33854e2cd1ae154656e216462355b85e7a1a559aba3a271345e346788975272b72fb5c2d39e582cd65f21c08ff992ee1469aafc303ce1757eb52649d2f3b550f1f2eac126d0f2a595a3355a9cacb8c339588f0982f901c172982d17342a37b8da2d09344f9e85354b4498e6d720715a24c56cd6ab70a8b29b955cccb62b44ba97c6bb9933da233da25d1335a33e6659aee6a53f126891aca745a5a2d586449148494c8b2da62131c50fc31a631e639da84ed2976c44c771a76be798cc99e4c0d6529329ee169fe7a1a559aba1d67572b11b33⟩
def b161:PLift (Impossible (0x6000100202000000000000000000000,0x80230242100021884200800000000000)):=⟨k 9 7 13 0x4541f4806ab4924d1390de7335d695c922710b49a24e399aad1395c95a37a010da9a7b34cf6ad9a75893272b824c6bca788938e6156d2dae093f11ccd34b619a736b24f81ac935c41933a5a64854b449d922c914b993cdda7e3249777c75cf4b81bb4f3ea53824c2b⟩
def b162:PLift (Impossible (0x6000100200000000000000000000000,0x80230242102021884200800000000000)):=⟨k 9 8 14 0x1e6a2ad0a7693569341dc6a25ca771cde68d2b381a25fcbc13361a9c264d014cac84781ac2b29b69b63f3a0a4d2c569916449f9f1a935ca90c869e364f7c10d119d045204971c7349b31c1a74342919e3432ca119693f3ea65ccd4d499bcd99a4cc87337172659ae7a5fe5131cdf25c32c6bd49d4d0682b357a1a351a8e68a802ba5b9424b2724906b4bfcbf70ac2fa996639a9219674b2c8563449b51aad3ad37ecd1bf4901978be5aad6a6d0eb2173368b4a9275d65c27381a9c41893454541b85caa519c56b93a7e3dad13a9be520c1165891170f45ca624861328bd4f8121276bf2c93e48d972939a2395a6287e3d2c0b⟩
def b163:PLift (Impossible (0x42000100200000000000000000000000,0x4230242100021084200000000000000)):=⟨k 9 7 12 0x1ea14f51ad2ce6c80afd559e2b3069ea35a5a28d70ad58f4c1de313d21b828d649f615651c6aa65d48082c50dcc10671cfb3337d9baa28930a656af1a5f5373249d353848dfd962b2536f5648144679373900d9019a16f5c2458dc067ac90b1174806a4e946f03c832359af20ae2919eadd1a7817c3⟩
def b164:PLift (Impossible (0x2400100200000000000000000000000,0x44230242100021084200000000000000)):=⟨k 9 7 14 0x5a63803e82a2bc06697ab74f8d2d0ab9865085449ed3c4957d19f72f7bd029d0d1a7e596ddc80023dff4630678fe70acbfc89324b53c62d4da685e25549d2127e5c97aaf35ef3260a04cb9eac41514323d34668b3425fcbd45837f57436c86ff1a5a93⟩
def b165:PLift (Impossible (0x2040100200000000000000000000000,0x44630242100021084200000000000000)):=⟨k 9 7 12 0x28909249b2de65db9c9974bb597e4b942c15a982c30cb49b242ee9564a358930260a24dc80de74b4a2422c9639d290c09ed355a84ab50f606b29aadca1d0d580afd5c02c33da0d1570926de419af4d15e6e5106f5e17e3c64190ed8ef01eac7f48a551dfc7900fab⟩
def b166:PLift (Impossible (0x2000500200000000000000000000000,0x44670242100021084200000000000000)):=⟨k 9 6 10 0x156b5f3b4080ce7365daf9e4f15be7a196419e96ab35d2d45a1f5788dfd58e9665b0dd3db300abf3ca45857ed3a5a3f574a04fcb⟩
def b167:PLift (Impossible (0x2000100200000000000000000000000,0x44670642100021084200000000000000)):=⟨k 9 8 13 0x14aa5f132b638a42afcbc48339ced10ba1b4b7c74b7cb126135e87b407e709aa4a6d84d55be30a87bcc1419e4ab7c9498136a6ab44807f57185bdcbb69b44bd364db1cde60709af4f69aad03f8c17139ce8f6b25a9009996ab8be0694bf903117c2150cc809bd097c8188b35628603eae5699794a53062ed32e2c03a93c4ab20471938435f5d975da2c3202779c3d59f51c019a8d61eac811cc4996f4e864a2425a278f2591e449d9300d492d5636811d7574b01a9324c976cdab⟩
def b168:PLift (Impossible (0x8800800102200000000000000000000000,0x2220240000000000000000000000000)):=⟨k 9 7 12 0x52b93ae5cfa69101272c5145cc06895f35e648809d23aed45cc298a4b82a75e6ba29cf72dba5170062932654e4690072bb134b6db2441b6ddadeb6daa92e689aae8422660130c9914b1a76bd2ef696662a24cc01c53056057ded41ddf788292be888680a9bd673⟩
def b169:PLift (Impossible (0x8040800102200000000000000000000000,0x802220240000000000000000000000000)):=⟨k 9 7 12 0x1f23c1666429c3ce2a48f7ae97f2c742e4926c564229b4dd2d040a98cd6bf4e495ac769d3e552c00334cd9dd2e422d8e6285bb75b83409e0dd1a930f02564966f64bc9d6d6f34cd68d4846ed00f2b05b2ec75bf068cdc3b5199a97696667009e64285bf01b73⟩
def b170:PLift (Impossible (0x4008000800102200000000000000000000000,0x842220240000000000000000000000000)):=⟨k 9 7 11 0x21862a4d690ca6b04e70cf2c523ce08e9a124ea5c92018a706eb59a93793ace6e94b99d3067c9020f232046a6c032c71a453078354a8ed5b7345aa7972d68b3c8b874d2be4bd0e76b4885bed5578292e510198a58759be4808263c847907e8f2b⟩
def b171:PLift (Impossible (0x18000800102200000000000000000000000,0x4000842220240000000000000000000000000)):=⟨k 9 7 13 0x1935a875c559b810c854c1b6d821971e00d36aaf73071901b73e57277136f535012863c5add69d294896006ea4461830671b6cb1728e0c6053478db5d343de755d326e4ec999d22a197d183550600f2bcc9036771b804cdac791368b9298480ed779b48a99f2d2b0f4654c72392a639a679ce468d32ce8d327174ad5e66c65c82d2b⟩
def b172:PLift (Impossible (0x8000800102200000000000000000000000,0x4010842220240000000000000000000000000)):=⟨k 9 8 14 0x2b1da96f4bf2a32b7e0ce6dafe32b4e36c1152c99aa64abce6f5890c072b69003ccc8334b99d329a0a05c78b59a4e964c1ba3cadd275d2b95cac1f90a1d30669b516b52572a04f29d274df23360b7da74f06935afd1d172a693a60934a5216e4caca6f12d60c8739b44e05bc087482d08b42680c0884052b5ab5a97ad1d3948034802bf6a8824fc4d496564309a032f7cd928ef961c9023cd6b15ac75bc0413add1a57d5cacae8e32c76a15c1ad6134975ae19a82c9ba7c2d32003047b95088c874c19c13⟩
def b173:PLift (Impossible (0x60800102200000000000000000000000,0x8002220240000000000000000000000000)):=⟨k 9 6 10 0x246a9e00082a33633b5900181387234829f6a030456a8958132a61349b8a5ce0cbe1b3201472e55c8e80422c93cc6a00a51b72b75a640211256236cbfad86a363cdc7a3⟩
def b174:PLift (Impossible (0x10020800102200000000000000000000000,0x8042220240000000000000000000000000)):=⟨k 9 7 14 0x2896a02773b2036a101a6eb689afcc9072656a9366d1001b52873972e24cc80e72d5b5029be7298f4270d10d2d968626aa0c616354dd36b46577dbccdd358e960559addea2f9354eb6ddeaa415d19109b4d876b2a7a9da0a70dd9b2d94a5359864c855d131e634c905aaede54f86842ed742d7134569676995774abb590d2b⟩
def b175:PLift (Impossible (0x80000020800102200000000000000000000000,0x18042220240000000000000000000000000)):=⟨k 9 6 11 0x10d832e53619943cca6c33287bdf3d4a134db94d48902725b4d4490d09435522e52f92674a45901a7a94041c053⟩
def b176:PLift (Impossible (0x20800102200000000000000000000000,0x80018042220240000000000000000000000000)):=⟨k 9 8 13 0xf94a5aca34c1e74e57465352f7053746576af497c92d60a136baa80d195ca4785c4bc28e37cd30b9b519a1c664b5ae09f569b64f29bb9b6de90a6f73dc8134ae1343dc9d12f865a5a874a124b5a672b9cdcad0948cd2e705cad02a7997ad13278534704c872ad507cab568ee952a96ad52c34bd6b11a5dfb5225a642e8072963ca9b922d2f828c991eb3a60ccd36a44e16809ee7a88f19ea1a62ae019d7d0c076af44529e1420b55bae13c368892f94b730268cdf294b4d4c5776e2a15d31e317b5b922d2f8c9777bc590414c6874d53477cc96d5a53⟩
def b177:PLift (Impossible (0x200800102202000000000000000000000,0x8022220240000000000000000000000000)):=⟨k 9 8 14 0x79b24c4998ffd56cd7d3d920c266e598d522aeec14e53dbd06b154d7af284ce144a52129e0c4a146d06f0b9cf4541e76cd2d39c2489693425b81a808e4e989326745e67a92455ae26d867e0a6c93266252aa79d34b81ca52820194b68952b4d393424b56529e0cea6c5bcdea6508b8492fd396b6b54e968318b221dddadad5322ca64cc168efd6b8a406d7ca6a35089ce69a5be512a5c24e9c0cab⟩
def b178:PLift (Impossible (0x2000800102202000000000000000000000,0x8222220240000000000000000000000000)):=⟨k 9 7 12 0x194b2688a879b9c18c91ef95aa49be96d2134673906079926516e94a725b2d72ebc1294ff305dc819fe49884da81a6648649494d126036982579ea744d32ae46a0d62c9bd2a1207a36a8b4ad93d9066f35d2bccabda4ced51743⟩
def b179:PLift (Impossible (0x20000800102202000000000000000000000,0xa222220240000000000000000000000000)):=⟨k 9 7 14 0x9ccc0db90ad6690195da8339ce510ddacc9be6e936ad6024b9ca244653407748cd468f0ebdd2564b4f343cbd53a7c10133431e789766da54b2da013d001d6409595ac05d4976fb14d52a6c134b74ea7ab3488ec8d98253be8c86ea4a7704daf526c91bb5d177cd574f71b24366aab44ccd3d7d96d799a2c13034260c179cdd372d4d17008b⟩
def b180:PLift (Impossible (0x800102202000000000000000000000,0x2a222220240000000000000000000000000)):=⟨k 9 8 16 0x2568036ca1d4d8fa9a59ea0641329d2b40d2232ade6d164591f68f9aeab509ab03a5084f6aa94249aa2fa68f532ad525483a512f468a7755b45f5154429f8d1c42168e0da8ab55a8dd7448b2ad699b3555249a25c5264ed7a03118a6e88472f4b078e4b441d32baa66b0fc29685836be513d0ba2108826dd72271832992c41120fb3a590d43f0296d6834884b81e66a827ecedec543ccd1f337cb7c23e19a4009d920ca19168985c7595ac193913db00233ecc969b4af53db3d5833469139743d1822c7a6892bae842281b33⟩
def b181:PLift (Impossible (0x1800102600000000000000000000000,0x8022220240002000000000000000000000)):=⟨k 9 7 14 0x5a7426d7cade03b48512bead56cbe01e6305c07a719b65c5983040e8ee8289582f58337caa4af9a20d1931934565a5ca85372cd2044a54a50b31a1cd4a7ac4719102dde9b204d299a96d7afa609d22ddaa40317f94a007a62703⟩
def b182:PLift (Impossible (0x1800102200000000000000000000000,0x8022220240402000000000000000000000)):=⟨k 9 8 15 0x5ca109c182b0015e98a9a6421a5966a54cdc99b942c680cd5299822196503de64e4d1703c1b6600edd38b01988fc6f9dae6a25a4ecf220a817d27965b6cfd48d019f8d19ee4468135acacb6d944db25aa2f952a060c75b2a04e2a36bd7b2252d62361cacac04a514163b68f11a354af754c33aceed078210b1dbb981f8c060a2182d6d4c76a25552b95ca3adf82e72b65a0dca2ca5604c46d710aca5259da684c16a1146053add92560be706643448ea06030528f3a002f76db437a609660134ca5e59018f35afab⟩
def b183:PLift (Impossible (0x200804102200000000000000000000000,0x8023220240002000000000000000000000)):=⟨k 9 6 11 0x1f9fccd2e77d966117e69995fdcfcf51870d1756d6b4e4691f51aa64cca680ebc46d7d981f13949d78287786474d17342452e72e780d8b⟩
def b184:PLift (Impossible (0x40804102200000000000000000000000,0x8223220240002000000000000000000000)):=⟨k 9 6 9 0xeb618ae19ac89a704a13df692a0b3ccbdfc3844be8d6b51bc08a28f245c0ab05dac5691301ca9526749876a95b5829444d4b⟩
def b185:PLift (Impossible (0x804102200000000000000000000000,0x8263220240002000000000000000000000)):=⟨k 9 8 14 0x1e4568920b14f5ea92edc4e4d780305ac2122fb2f4699cce424c76b900fabc1a5df72c403067f9261a406d63b60f2a317b90045d1649ea64cf3b58af04559274b7513a224f56d643e495f29a22e6c4c9a2227f9325130e1225d86d6a5ee48a46bd7b962e54c72ccfb26b74714d8a0743cc913868dc81332a5d0d320ddc946ed2960335219962e0ac59534c808a70311bb50700f5aab0b4ece69362ca0c5b2415c9d054a930d520ccb9ce548899e5e84952f6b82d2b84abe87a53d52e34331e94f0250e724461b9f3f56f953e8b8af8e8b15529ae0b15a74e5d7b26688609066db5e94b01a33⟩
def b186:PLift (Impossible (0x800112200000000000000000000000,0x8023224240002000000000000000000000)):=⟨k 9 7 11 0x7903ced5ab4c1ce99e548071983e0c29aad6a01cc69d31db8361f93af820634d36813c3084e081d0cc6902afcb0b2da78a54242912fe34b14f965b54f618cd1a5969cc14af4a5b586a5c334674a87e9666cbe1ba7ed30c280b66888e5c16a6934a986b588d60434b766a55c4df6ddec4e0623⟩
def b187:PLift (Impossible (0x400800102200000020000000000000000,0x8023224250002000000000000000000000)):=⟨k 9 7 13 0x5cd923029419307857c02922a08c0a7532e60942d2d659424868c0e798ab1ebdc7264f39148294c508926af3a1e289694d592332c9e48b66411956aa20abf6518212a04533ca5ef5dd6d92ca33114015069d695957157a394ac0e29dcd6cb97008607af6b⟩
def b188:PLift (Impossible (0x400800102200000000080000000000000,0x8023224250002000020000000000000000)):=⟨k 9 7 16 0xe446e4d22173ab6a35153ba7a849120ba5d3fb26cc820d2af04c5e0dbad92558368b22e86c90e795169106608d82de919bcda263fa94b6897864ee4a592bce7345b1655ce473f5fabc9b345e1934bbac69f2b10af5384c1f3ce734444c29d8df3f490b153d09c8cc821a3d757b596d223215f8b9089a8d7adad46bd5d623⟩
def b189:PLift (Impossible (0x400800102200000400000000000000000,0x8023224250002000020080000000000000)):=⟨k 9 7 14 0x7e512acf3b590d4eefb608198cd22718cd81e65195ca6fed218e0d4b69560ce0713fa62b3dcf244cf3a7a02da43bacf3b596ec52ab4865c9ee8dd6449cd123126b811956d9daef9bcd26156a4ab698ac33706a4c9a2a9560cc66c0d8b⟩
def b190:PLift (Impossible (0x400800102200000000000000000000000,0x8023224250002000420080000000000000)):=⟨k 9 8 17 0x1934894a1cd281758cd1a6d6fb5f69133298559e4898e4730229dd65b5c2d40dad54685791146c0bacf3b5f13fa65341ba94022e79ce3d0d2eb3c8d209eb6b2dd8a483268e8c2ac66f5ea444c96d0bae5214daef986d72701e0929097bdeaa579653cfab5c89353eca9356636b3b0595149988cd36aa5abeaa1ce6f7710aa9354331a7a9122c8710614cb3b4a54e6e206d6c5ee6ea66b904756d75fd2da4455aac1f80c85ced25422bae16c9349d5b5fd36da337148beaf3c2e7bb4450ce3d7e469dd78bb596ed469712689eeb951055ccd05bd599028236bbe62b74a982c72a454df2d9ead529c6ae87e349baad2ac69dcd4e62a7288cb73c0a649724cdeaf6b62d0b⟩
def b191:PLift (Impossible (0x100000800102200000000000000000000000,0x8423224250002000000000000000000000)):=⟨k 9 7 12 0x1a52febc08492acc018795e7474a6aed307e48533a74ac146b3340114bb9a66fb911577a1a5d669dac466945ac34bc08794bc2874c86c09cc0a1b56494c956490a30df6953436409a977351bb5a8dbac474ac1cedce4a560c466c4c76c0a3b5ed9a61134f6b7590d73c06e01352119d1936421ce5b4bb833467e3⟩
def b192:PLift (Impossible (0x800102200000000000000000000000,0x108423224250002000000000000000000000)):=⟨k 9 7 14 0xc6997fbb891e8d79e5a9e085af6a5a608e9e00a6f9e24a6e4e9ee70634d5796985594d525a61f24a6e07acb9a5739d3a9592658eb588cd3d7be56b06236bb5aa36077419a2727cf525382f976b3ca54e70e943a41614f26a9e6352b321d79c992060c699e418a429e2020a40895f57934c6c5324af385a579328b6ad16ca54b95026d4e7307e852c1d0d8b⟩
def b193:PLift (Impossible (0x280800100a00000000000000000000000,0x2220242000000000000000000000000)):=⟨k 9 5 7 0x951a453ad56eadb3c6b8ac1864252b31a4b8e86b9acd69d5cd5035b8ff2c563⟩
def b194:PLift (Impossible (0x800000280800100200000000000000000000000,0x2220242800000000000000000000000)):=⟨k 9 8 13 0x89d255af3a5e48f15d8f66294ade69354f7a3a83374ab314f371daa49ced7c64301c361bbfed828665348e5560d3e7b45943a98d60c75e397058a49cd29fedde2911e948272c67362b39a0cf1993b9a835599ad2194d11794269cf95182219aabd74a4a7808d486b1da21490f4406891ccbb095cd729a6ce943cc92b064e40f2515acec7bc70cd84ac6b94d6d6e74d818ebfde989590dcb⟩
def b195:PLift (Impossible (0x100280800100200000000000000000000000,0x800000002220242800000000000000000000000)):=⟨k 9 6 10 0xeaa56514d4d9256e735aab5e21e984da02009a8d35b61b9a3c71ad6691ef4547192a137483301ba78801712b⟩
def b196:PLift (Impossible (0x281800100200000000000000000000000,0x800100002220242800000000000000000000000)):=⟨k 9 6 10 0x9cf29770236d4200c6bda9492db2f146f80b9f65efecf0c1264c06fb5cbb3146e7c00990f338870876a271ae2bd57a3e4464ac0c9acd060801b8d18daf40364901bc55c604dab⟩
def b197:PLift (Impossible (0x280800110200000000000000000000000,0x800100003220242800000000000000000000000)):=⟨k 9 6 9 0x1173d13268a537c990ebacdc1f2d7023e668a770e11f6852f794d32729524a635f137cdab9647257a694e5ad4a5ca549e8e0463956603⟩
def b198:PLift (Impossible (0x280800100200000000000000000000000,0x800100003220252800000000000000000000000)):=⟨k 9 8 16 0x3b5b80c4a3af396e2508d17b2434676913900660f9529c236325a226b4a71196a348e6c222bc5439e90e4812fcb715ff951a84fa69cc3973ba9badcd85782f85e27741a55d99c0ab05b24c861c1512f6b89d29d0735ba8d661b36c917b5a4b4f94c82b4db55324262ae7a122895866c6af3ab71b131dbd7a50188c50a91b7b9c445a1359b6d2a702ac33c49cdf6f2dbbc4a84ca9b32b7bfcba70c87390cd96c5619990a528c9c5b9635aaa908b2ea063924ddad06b30a857a706b41a57b92734b49b696239654b4b334210ec603⟩
def b199:PLift (Impossible (0x2200800900200000000000000000000000,0x82220242000000000000000000000000)):=⟨k 9 5 8 0x94035f2a644a978b3012a639ae1698199501b160982e6a08729620b76491006e3⟩
def b200:PLift (Impossible (0x2200800100200000000000000000000000,0x82220a42000000000000000000000000)):=⟨k 9 8 14 0x198ab9ae028d5ead65dbb318b54bb7b190f3361c364b9c51ad70334ab9a356d9dbf48e6a11288604d79a8daa705123552c5ea547b5abfcc976197057865470a14013443063331dbf951e132cb9daa2826800a04da2c86ecf078b628bc6ea6c734e121466ffc2ac32009b8a5405371965d5094b5612f68bdadb6e97c59678f8a9ad4d8dc6911339a0c3a2c98d3af8b8ad4954d7f96ae15880e7409a64dde18601895839c825c4ae87ab0adce190a958132187345a8362b19ad5cd4242814758257fd18f2658e46a118b82bde28c598d5ee64b1ea5889c3190c4b⟩
def b201:PLift (Impossible (0x200800980200000000000000000000000,0x2082220242000000000000000000000000)):=⟨k 9 6 10 0xbcfd304480ed2145c96445005c968b784570725fd1735daa72e1114b4476d3391bdc4211530ab9cf51739c8892d17af9a22603⟩
def b202:PLift (Impossible (0x200800180300000000000000000000000,0x2082220a42000000000000000000000000)):=⟨k 9 6 11 0x52c1eb334235659750172e4652a46bd3308846190cb0f2b52e9539e569fbfaba4ea60ef5d8ce9daa2834a8a5ff3764e7a88b9cbd603⟩
def b203:PLift (Impossible (0x200800180200000000000000000000000,0x2082220a42100000000000000000000000)):=⟨k 9 8 15 0x466c28acb0d49948c7c9d3c9a75d185cc72a761234858cb8a58ad9cb8a973f6b0182c54d3530ea8cf7752c9697315bd4e78e559a900e868ab0a8cf12653562f86ab2eac7359a1c930c76a51738db036ce24e8bb2a78c813c9bcdcc9917b96039aa172c7f4f59d3b0ebd0451750eda1a344aa5ceac1845ee48fb4f580d799660f456b15291e6430cd9f287855c676b15a292d84a9901967da6074eb23b6033792db6c1e52cdc86ac1e65cc7347da486ac0600f0665d3ac8972629059a23f55101332d5205c7bf30522cd1992d1eec0c853958b12b54992688eacc1b8d7a23ab1487344b1d580f8b⟩
def b204:PLift (Impossible (0x200810100280000000000000000000000,0x20822202c2000000000000000000000000)):=⟨k 9 7 14 0x1b68bc2802ad52f5630dbd90221735e564a946ed41b4cb7219397cbb2766dcd72579d5112df2a1135c9a160d85e69cfb3bc6af293a6c9026c901ca5c98354a3325b822680d5204ccb64cd635be7035433dca1f6216c60ef208b2cbf29a466f9623001a9da6ce6058d5dade60f789a03eca960432d2b⟩
def b205:PLift (Impossible (0x200c00100280000000000000000000000,0x20822302c2000000000000000000000000)):=⟨k 9 7 12 0xecc6629d9ff236b3375500ff37c983205004d333948528803b3c1ce428bdf07647bfd28d26a4db2daf7b1bd729c5267574e010b9a280fa310accc0855d6613f5a8df20a9cec6259cd054ac195951b6dc0043055ed073⟩
def b206:PLift (Impossible (0x10200800100280000000000000000000000,0x20826302c2000000000000000000000000)):=⟨k 9 6 11 0x4af5160947ba280d99ea972c3d6082234635427680e8cada95d0f72a369ebcc950130e779aa3318fa648d6618da6655d97673430b9a8366e945a801570a2289a874d8c4b⟩
def b207:PLift (Impossible (0x200800100280000000000000000000000,0x120826302c2000000000000000000000000)):=⟨k 9 8 15 0x1687036b961370e21eb3212d9ad06cab1f042a210d9b4d4efe26a87cb41884c1a0d026fb64f2e3d6594bef20cdd6ef09e6c7a4e729c1ccc36f8d113c3935e664a9bfcb52a09813aa7caec91b934c153854271412f26c9729733676bb7506e2b4496435da7499bc46733e5364a4c0969cd568773678d56e979af7221e95ba9b21009b3371bfc666e5eb39a84062520d026f4bce5652dcd99997af736404c39b9603⟩
def b208:PLift (Impossible (0x200800100202000000000000000000000,0x20822202c2080000000000000000000000)):=⟨k 9 8 12 0x12d55f262096d968a4514f4893c8d356259114b94b946d3212d4e6a5a6d4660b2f732b9554ed244a592e5137148d7b4e5d168a29cafab4da65d96a0a4cb4ad29f17f912e3a1012c5a20c9cd46cb845ce4c7b27245b14e6a37392e6cccb29ca5b4a7311d1752ad4e25305ba912c19d5314a53ab53b434f5be5988af5ca6288b5e693710664dd56990d7a444cb399a2d17abe2dcb01ea48a00d4e69689d9e0ce68d6518d4af8b9cc01cf1157398045b54f8d39f9a51ae00135e60e5edc23d88f21952c08a115eb66679a22aa5a2267a554d524dcaa946be2644eb6cd15ea18f9c9164ca51ae46c0cf2798499d534e6259d3⟩
def b209:PLift (Impossible (0x200800100200000000000000000000000,0x20822202c2082000000000000000000000)):=⟨k 9 8 12 0x2d2bcac9138da3df280313378cc50a72bc2608de4cd27af8b45284b943346806d5c3b4444581b56781331a038ad06e672b800983857cabc6489609131ace9a2b1665ef449930a0052e36e5e2ce5b66f1a8c5a8d56a53e2c1244caea0488d28d3449829ed582274a408ac146377860395a529f2a94f8baa63922e4a1cc468722bdcb054b0da5e7491a2afa227494bc399d325a1342a5e071ab72ceb⟩
def b210:PLift (Impossible (0x20000800100202200000000000000000000,0x202220242000000000000000000000000)):=⟨k 9 8 17 0xdca3cdf972b5aff6813e5e0031becd75a0a5060a914dc55a2d64593334c3e288744ce2d4b6b34b83a71290d653548e8a69331a706cf36f034c95d3421821d33349d0d2a594d34dd32666a35b92260266a5a95aedfa81c703c70ebc5bd49f2b5e0e9a268fc590d5582deaaa59b3e263913a3033075d46a1089e88a94e77884e1d91e845fcd192a0454db01d53958620221b16f70d376896dd3420a48b0182d45094bb519f16e58327a28f7b1a0cd83656819fce7237dbec46d9008ce7234e1689fa344c23ad5f3a19a79549d022f472b7cb7c84d1a8de4ae99a6f947d1d4d4bd0903a9a97c91909fb7de868421b8dc55a70933dae0b⟩
def b211:PLift (Impossible (0x28000800100282000000000000000000000,0x202220242000200000000000000000000)):=⟨k 9 5 8 0x397380b60e0c1a3a7c4a371f0be8ac003b525125e6dd3e4e2b04116b⟩
def b212:PLift (Impossible (0x220000800100282000000000000000000000,0x8202220242000200000000000000000000)):=⟨k 9 7 11 0x251bf2b9a7c13305a9cd16ad1374e493e581a2594d1539c906774b64987e241a6ce06a1f65e249a4c9528e981799a6e84b627ca94f96aed5a50cc97cf927cb65caf5ed465817990dd4d6ece9ca5cf878e79c2d27ecf1d9f2933f1ac4ceb⟩
def b213:PLift (Impossible (0x20000800100282000000000000000000000,0x208202220242000200000000000000000000)):=⟨k 9 8 15 0xe35690b499987579b4ca2acf35a30d92637bc728b492131194d0ceb27da2d5aa390d327b5a254baf12f9244d57e02329b9464c4b05b279edc0247495da993b5d1431ae66af14bccd11a23de16af2862992637bc557cf94d68494e70b499b6d2649327df247bd735324f6bb1ac5e892412592f04b94a550520938d1219d8d77cd1227d70198e1c79c9e89fee0b479d8d8ac124eb6ad71c4b05b801988f96495c12061938c971c81022d6f334c2d4e2d0ea0ba6649921d1338cfd695dd3c9bb5c95a32d786474dde0901c960b549ba7923dda99a52b45b95e64c97803a1a13⟩
def b214:PLift (Impossible (0x20000800100202000002000000000000000,0x202220242080200000000000000000000)):=⟨k 9 8 14 0x5ed9ae2409d3933d490dd04fb12367a55fd06ef74c47477435ea7f237b74884aa134cd68dfc9955c4b21a35c0ca6c1ee8520c01a92b2b44b585d70721bd590d067258a6a8074553e2b61aa514b5c2da61cdaa719d19d33c91f46b365d6233cd17aa1cd8380c1054c3a6d36eb4aee990d00791e6a4b58bf28584b418240375a75e29487988c1681eabbad13a968cd303a19e6895403ad0204e175ba60e222b92edf60ad5d29116c8934e769cd00e8ceb2075aba92ff22936754a190d4a21b25d081a1321b8712a9a4ce16855dfa5b6693a487e012bae06434d9a8d174813679b6ef1d781a2d19c37826ce99bad4ac0b7f17131db073afca03aa663⟩
def b215:PLift (Impossible (0x20000800101202000000000000000000000,0x202220242080200002000000000000000)):=⟨k 9 7 14 0x54d35a6209e324621a60aea69b8129532232eba83083818ff4290093cd0a414cc5375c5304ea9eab8c8b3c85e248057b0269b1347f3488537af5e7a5ccd6080122fa4f1933a9b02efd08086e883ded7628c6760d8d52ce9137497594ec6bf1a834ac68d72426311cb⟩
def b216:PLift (Impossible (0x20000800100206000000000000000000000,0x202220243080200002000000000000000)):=⟨k 9 7 11 0x62c9016c90e9699b785b63589ed6e348f71bb5e89a7337c42d3acdbf162d9e38932272ae3c6932670c177250b79adda7a590dc1b7433b5275b97a9921d41371bd43a19ca3f9be2498893484ceb853b1adc6b17dbf1648bc05a3bb0562734c16dd3b71af4a19e064ebd2e4426703⟩
def b217:PLift (Impossible (0x20000800100202010000000000000000000,0x202220243084200002000000000000000)):=⟨k 9 8 14 0x9b518a59986e095adc026483588c26a91e6d6e466c1103b7325a84e113c92d6434e8536e847f94a695d8dc496dd25752d2653b1aee9a324a41cd6e42233610dd29160b5caa3369c733616a7829dc2758d704c52b4c77a1a449a29d34a454a5a6a68c851bf06a324cab0d16a6bb519caa3701b978a9b4d368a4b4d366a8dd0b79a3475a96936c89cc60c96913b1b875e70866091989703⟩
def b218:PLift (Impossible (0x20000800100202000000000000000000000,0x202220243084210002000000000000000)):=⟨k 9 8 17 0x34dca69ab594dba1adc10d29a35a5655aad774d1294e0e82356b826d35b2a5b64099d3146fbad36ad6a36c8d1b75e22e932239609bcd95f1f287c509e6693a352f3e1be0c8898941335c59a66b3471d4f6886a51d06bd278a35e30fc912da9c0f5345e18d3448eb9268d72f9a51a099476e770771a5c9b8909355b244192586969b5819093c6b1c86996d5a4c6b2560745e60b92826fc950e48b4a3695b0d8499ed6943355a744de690a83d2e0d5782ba12d790324a31838cbb66945ab497b0c16a90e9fe469a990d8252e232dabc9a53⟩
def b219:PLift (Impossible (0x20081800100200000000000000000000000,0x202220242002000000000000000000000)):=⟨k 9 7 9 0x637a81939f1f2e203b2ff2591ac9294d4325ad0659e3ee60f83844b8ac1044649b5c1f280fc6f905019960abc450678da986d06f982b13fa1aeac876341bf50dfa58a35ca37a531321cac0dab⟩
def b220:PLift (Impossible (0x20080800100200000000000000000000000,0x203220242002000000000000000000000)):=⟨k 9 8 15 0x72a977c91e0752562b4df6668d57188c96f0dd0cc23a070735ab118650352577ccf20c4bcd4e9635b935b81192b5389472a740ca07023be6158edb3d99a355c6db4a9bc6cc53e269378f39f325f313a669bea7c06da65d48468a77d3db6a706b4581f13467159a5c5adde373b9e4d6e3934539a15a10938db69a0031c3d36dad554de62b8ccb138644eeb4b8dc723a7b9526644ac38b69a77e91ab4ac5994d52ef94666ad564e9eacd419ee7a8c9aaa69d321a57f59cd021e629dab32a35bffb3fcd1418e7b32e9b6693f1b5c733a9b546e714df6ba5b99cdde70ef988f76c579c906e65cbc9710fe0d4e5a5603⟩
def b221:PLift (Impossible (0x20000800108280000000000000000000000,0x282220242002000000000000000000000)):=⟨k 9 7 11 0x97a74290183b45b24cde87319f92e3aaa78b8a35d8d5e2d372df24a1dd79816bdc877c0a5ae668cb0f0a34d4f8ba67caa7ae66b0ed4e2d56481c3ac51ac06ccf967833fa2925f744c9169da877fae0b⟩
def b222:PLift (Impossible (0x20001800100280000000000000000000000,0x28222024a002000000000000000000000)):=⟨k 9 7 11 0x9264f93c977c1a34d9b888d7022bd1aaa28172e60f3986d6bd2fca026e4098382f26b2729e9b2416b5695828775e1960a6dd112da9ad6e9ea35ad7a4d622167434bcd524cdc8f198859d1b3c49b9ad9e4541357c942ce839c64b98335abdcb2d7f518c409603⟩
def b223:PLift (Impossible (0x220000800100280000000000000000000000,0x28322024a002000000000000000000000)):=⟨k 9 8 15 0x1cb591629176f335db80b99d35dabb46776b809768b5399716b34c57d01319bc2325cd4bdce1dd689cc29233f461485cf73833a7ca200986d444bc14df39ad582dc05ceca578b5ac669ed2e7b9c26334b974d0889e1a974cf52741cfa34d043e09f584e169d132f9035542629e1b8c12091af2fcda2ccd263ce7caa7f122518ac586c3a604bcc1c681875cc6ccd13140b7896b45b97d0d12b4041074fadcb⟩
def b224:PLift (Impossible (0x20000800100280000000000000000000000,0x20028322024a002000000000000000000000)):=⟨k 9 8 14 0x1cad7aac579c8c8b14b3a012f3952a65ad6fb6f86902457cb7ce816a866b5f9b0d625f12b01ca4eb810c6bf304500d68c68a53f00e891afa5ac1fa1a52c13cb13a9afc0a7d63344978359d7594529f8034e66256ad016b131a319cd144fa3686147c98d999a7e92f14853951a1ee67f52a72ba1ce47814be537cd2e0cfcafafe689d19c7e63b5a8b4048ac466931d33a260e00793958d56de2553ebd1a8a3cf0695a28f7c3a933203f40c522689df3e4bd74acbc79d901c53a1c64a6fd7934ebc5739eefc94bf69f268b32656aa649af2558ad1314343cf0614cf275d6a72cde297c7ef140331973⟩
def b225:PLift (Impossible (0x220000800180200000000000000000000000,0x282220242082000000000000000000000)):=⟨k 9 7 11 0x5aad2a72fbe50f17ebdca951fb3c047f587b61b7cfadadd6c6416b57498b9ad68d25c26a592d10644b6fb1da6584d9985395ca3a68db2669a05cf46ddfff6e0ed4b7222ef214a1f46cc67bc5cd2ccbe6f96605703⟩
def b226:PLift (Impossible (0x20000800188200000000000000000000000,0x200282220242082000000000000000000000)):=⟨k 9 5 9 0x14f2d3762e75accd68d1d41364d90de8b1372cd69d40c15ae344b9c6ad20b453ae8b⟩
def b227:PLift (Impossible (0x20000800180200000000000000000000000,0x20028222024a082000000000000000000000)):=⟨k 9 8 13 0x14983a710e1ca49de9c403b7c745a2a0c5a2e78c90065f46cd52bb7ab5e7d9a20e6395218d82466c935a071e65517434c911b0368d62365b19a2c29d33a2719c1cb518f2443cdd20cd2b9cc007aba18a40f8119ce6d3ec94ef04ee689c064d798a82062916e3ca2c299735499eaa2110e40be715daf5e0b7490310aa214bcac524b8286d34e8d3746e4045211be626e5050d1734ac79f252b83076d05a82a2df2cc11b91a931a908ea068348bb88dc42962cc538bacd13be09b97d6c36da2714e288f59b6d1bf941ba920cb208cdfafab3ae09fada4e8ea86c13a73554a91a6cfe08c89cb49a4c35b29a7db428eb81913⟩
def b228:PLift (Impossible (0x20000802100200008000000000000000000,0x2822202c2082000000000000000000000)):=⟨k 9 6 13 0x5cd06271149b43314cf954940f2632e64a534b8759aac979a268fc59b04b028eb365c49912cd87931b0d3294067535594e7a807824b⟩
def b229:PLift (Impossible (0x20000802100200000000000000000000000,0x2822202c2082008000000000000000000)):=⟨k 9 8 13 0x2269126b891b099a5a909ba5d4d723677341aa133a9aa0d9b4d22277d2e126e8207f4ee77db44aebeaa1e07a047a8749a75824b764cc26991b349ba911a9ccb764bcad5258cef4be268809ca1ecb59966a9de65680c8bc54e68cb3aa85b01ca841c0cd6c846a73d2c2b8c8b0011f63488779113395a599a7a309aa0d9b264f10d348728f4b5a7f9b2a2fca47a5fcafce8173a4eb2013348d8a395060f7ca61ea4b2bdf4b2c9b392d899aa737200e69a833667394e5532660972eb82fcc8ba9a9c506cde6931125dd8282220e0663⟩
def b230:PLift (Impossible (0x22000800100200080000000000000000000,0x2822222c2082000000000000000000000)):=⟨k 9 5 10 0x1552a56e5e65f414c325b802b9739cbf089d664b11a137e9f12f81503⟩
def b231:PLift (Impossible (0x2000020000800100200080000000000000000000,0x22822222c2082000000000000000000000)):=⟨k 9 6 10 0x45d581a2c052cf235a33ce8dd1eaa96d5a2600d4e64f6ae6806493222fa3686234b863dc91029ce6ca4bc513b5013028d6b19b64947e1a42ba8f8b⟩
def b232:PLift (Impossible (0x20000800100200080000000000000000000,0x20000022822222c2082000000000000000000000)):=⟨k 9 8 14 0x74ee579a244b0e4a913c089e62b3cb5604f72198a800c2268c5f396ae4b019e539179656b6a52d14a4011b00677ca5dc884bba4cf7a230852269cce988de2cd2697e5046173615947e8e9ad293f089a2c08bea6ad725ba56f5da74d47abc5b960b4eb9e5393cc67a8a75a718669816469a2c189c7e11344e0a1016be8b9824eb4692fd15a7543a6ae56d945725e8f7244952ee8b25aa88d1c2a5b560c92f056b0119886e8850c273444680c6b1488cae2b74837c1f48c50a94a03232a5853a4a729295d2419ba54ec0883588f720dd39cb45c11418ce98cd06818866a9a3981ad76806e72b705031afc01a5795c5d33⟩
def b233:PLift (Impossible (0x20000800100200002000000000000000000,0x2822222c2082080000000000000000000)):=⟨k 9 8 13 0x4b7008dcac972be96b552eedb44e44f68c806098393186ed7b36c86b49a274a5904d0be0754c9578890e68995911372f32fde9225034a72d9705a2eb1c90116cb55b0e5701f9e8e2b64af723ee9323ecf3d50e64dc1687278a269ee581b3edbf4627d096d354f00d35cb2cc9f442cc9fa4d80968c6b6ac6688808a2429b3319a8932e948c61d260ea444e0b11a6c4bcf245d19c3dc69bf43444c46e58cd1bd15cb519d354a37a09429a24a17395360d30c88a9dada69725587b599667a1f9a25682ba8f8b⟩
def b234:PLift (Impossible (0x20000800100200000000000000000000000,0x2822222c2082082000000000000000000)):=⟨k 9 7 13 0x337b502d8ad12b4038b0cb509de6cd071f9f52ad09ab5d968f50cd10a492b2c6b456bf8a6a8b0513470a7e679971545bb0de6e90d09496d58cda1c5c2234598508d01cd69cf46f344b483215d17accf3748f3f315e530e931444ff26362b92c66b022666cfe2cd3a78704a2b04e94d1abea6892efb444ccd963369b910e9b4d63aa40113da9acc6c56b4e0b⟩
def b235:PLift (Impossible (0x200000080800100200000020000000000000000,0x20202220242000000000000000000000000)):=⟨k 9 8 13 0x1d3075dab5821537f1353b30629134f8726b45b658d68b27fd1e406d7a2ad0260715e33a5bf37485589051b36ae6d2546e4358260675be52af8794a321a62e36adf004e8c8ad920446788da946ae4b455ae5a5c6a4afeb4581d94ac0643c43347108b52b018246a6f0ae491c3894569ce5334008f4900f4c96817a001298652b4500023ac9974a4d054af54d00e06e3⟩
def b236:PLift (Impossible (0x200000080800100200002000000000000000000,0x20202220242000000020000000000000000)):=⟨k 9 7 12 0x794a1e4b762ae36b8998d1ac55ab06a505789fd395a047d0636065bb64e771ae4bcca11171a540c3ea511f4402dda6514a3d087b5c4d1ecd0c6b01dad09af4c3223456498900e808c1324a6190c80e06c5caaa9939a00476c901a4a68ae5cab8d218d28feb454e09d26a53cca8dca13af635d935c0c2b⟩
def b237:PLift (Impossible (0x200000080800100200000000200000000000000,0x20202220242000002020000000000000000)):=⟨k 9 7 12 0x36536f510d068d2dcd58aa06ac1bc4e52474a40be665e66840b9f8aed7134cd0117ce2b15ba46da4cdc11be529b64576b8996e7a787d2dfdf20603b9a4bd2571a02aeb257a0124e7b9021977cf0a6fdd1e80325424a64304d08bc121b881b160837a54a6a3ebfca77f0936020c2b⟩
def b238:PLift (Impossible (0x200000080800100200000000002000000000000,0x20202220242000002020200000000000000)):=⟨k 9 7 14 0x8ae1012dea2182d0e0ded58aa032c9691c96a5331a37df0472981c57f9062508391ac0c564bfd3150ee5bb0dbc4fb30128096a63580ca7b02480b34d3824794194f46f9210ee6900e6c58ab9e49aad7d94a800210c6b2ccd31541fd7c9b3fc677e23cc561b5c68a6419d8d81a0c2b⟩
def b239:PLift (Impossible (0x200000080800100200000000000000000000000,0x20202220242000002020202000000000000)):=⟨k 9 7 14 0xacd354e519392143f1825a978d413d01adb24b5a9d443eda3483fc8d22a0dab92d5455560679413415d24e7f4ee760949a5bbe268c0be62ae749b0362dd2c24fe56a001183431ae2b848a957340e3a668121a506b3cad0d20ccb0cd90d705222b5624811655ab9512c87f5ccdd2c5c0d65913f4939b8d1a800c4e20c2b⟩
def b240:PLift (Impossible (0x200000000802100200000000000000000000000,0x20282220242000000000000000000000000)):=⟨k 9 8 16 0x76741125290434d2a0a9b20ba9ad370905d4d51b6de1fd3b9dd8f489c42575c9809d2c124365bfdc4b464b246cf89827086c6da6ce1b4d82c268374a36f2b44b6668c122ef9be4126df461362ad982488062b841236416c5c2538e84fe4e1366266799105609362ab911609d1a2d348966c51b4d2272d0db4494675f2e17362ad1722e8b1ad324132ccc88b324f37c6646cd32446c34c90dbd00512c873cf544f3624d9210da6a7080d78cd170ba29162ba0d9d1663⟩
def b241:PLift (Impossible (0x200000000810100280000000000000000000000,0x20282222242000000000000000000000000)):=⟨k 9 6 11 0xbcaa5ce65c50d2a5cb2bd1a67a5f40968f95ad68b156ce121b468a9b580e326474ca6aa3f32c40331b672ba8e9caa27475498feb⟩
def b242:PLift (Impossible (0x200000000800900280000000000000000000000,0x20282232242000000000000000000000000)):=⟨k 9 5 7 0x11748873e8d76db0c1d3bcee4c7f4996afd525ad7aac42cdcfd660ca0b⟩
def b243:PLift (Impossible (0x200000000800100288000000000000000000000,0x20282232a42000000000000000000000000)):=⟨k 9 6 10 0x96c2db1b6c0df3f59d3954608acd0ed86347590ca7189aed3acafa246d4a4f35ac16288fb2b2a94e7998cd6fd705c2d82fa4622409c2da1c4d25bcddd283022d4f3ee64b599dc02502e603⟩
def b244:PLift (Impossible (0x200000000800100280000000000000000000000,0x20282232a42008000000000000000000000)):=⟨k 9 8 15 0x5ac64c607d530b59a7472a13407993a705b658f89a3589c97a4b6cb01caad5b3b56a8cb5533aa397d66358bc6d00c5ba5c7d705ba68f9a95de7194a600c6537ef9511db0c6f5e246a325ae16b3233dc622e0736dbb580d7981344ff226e136641faacdf47b966e03548d28da2a35a37b255bfb2037666982c26f92e4e406ccd79ba512b5f6d27c4c34e33ca40d76608d744cd267b57512d000a1fbf1c966360f0cad7b99201f53256a3ac2b4eb2ad6681d6b6b0e6635af8a74c568d1294a9718132e46d25caa2d6bb565ba331b4da0b85666039e743⟩
def b245:PLift (Impossible (0x200000000800980200000000000000000000000,0x20282222242080000000000000000000000)):=⟨k 9 5 9 0x11697192946a5004d691493a75125be4cb11ca6692ffac97ea0b⟩
def b246:PLift (Impossible (0x200000000800180200000000000000000000000,0x20282222a42080000000000000000000000)):=⟨k 9 8 14 0xccaa8706badbfde781cac81362d980e66a9432a60917c5220712fda026635f2235648d72e87c5f5dae370eef9e2fbee9ed2ab16a3b9bec54fd6d68b408eded7aa0971cda27141cd5384d8b82d1756898b0a620344c7df15589854f354a863ef9e3498c4d10ad534792e511a81ac39d255b831ca8ea04333d1830bd1485ce3202c85cd1ee6692b3252668bbf66696ba19cda0b5053de93fcf08cc227030cf016e05ef3a3bca52d6635d20cf6b148b88f33c48cc0663432f5c18942af940f942cb0db4f962cb9458eda6fd3703971d6d376601356623768b8e5d0c15a552e66b42a8111cb6640c8b⟩
def b247:PLift (Impossible (0x200000000800100200080000000000000000000,0x202822222c2080000000000000000000000)):=⟨k 9 8 14 0x9606558d721de4ae4a260345a29e229d7935335462e54b9aac960391b3df968bedbf475c082dab04442bf0111e560b972e54169cc13a7828184d101340635c56237022e04ca8226ccc1c3916990e6242344bd7268948b92ec2692fd1132edeac578cfb6fd0d1d7db4f2638501a6779a6605f3fa9e6395ee89227828b5ad3247a67fbeac09e7c93184f148b2272a7931a8c1c2a859a37e5033473933d533c8320b12e06ad653a7c0330e674e542f852f461d6adc96d972aa0c11681aa2f16a60b7c3138fcf8b⟩
def b248:PLift (Impossible (0x200000000800100200002000000000000000000,0x202822222c2080080000000000000000000)):=⟨k 9 7 13 0x32518644b83e5cac972be96bcce025adb44644ee691039a24409603d4e89ee995a018379a634998735e0395f4259b13235b563980bb6840aa61b5cb39b94b5004a0b0dac7f10d3004b4485635a38ad120a56c7c00dbb59b20f45fa22e1c36396d35a6b13e23102438158d68ce9824134363f68d94983f6f1a361133335a1497e541eb4c94a50feaa9b255869519a5f9e8f8b⟩
def b249:PLift (Impossible (0x200000000800100200000000000000000000000,0x202822222c2080082000000000000000000)):=⟨k 9 8 12 0x5246a569a6cbe2c1345490e689d71ae6b048de27b27e0260715e659365c5e64d8ede5689794089f039ae124dcd90a892d2e035669ca8115b4d81b414d35899678b2cb00e34d62e55b4de2d2c49ab41bcab5e5408afa9c162379681122bfcd1d53836af36e1c8935e6736e97c5ba66828f255a4c4c4b55ac913cce11d9c5b970b44b1e2e1e2a5d29e70b5dc0096d588d05b21a12e6bd1a73⟩
def b250:PLift (Impossible (0x2000800100200220000000000000000000,0x200020202220242000000000000000000000000)):=⟨k 9 6 9 0x536cf34e93573433759a26fb25a6f34a8e6e07615053da71925a801d3193ccb2509ba9a26d5d0ca689355ab32026592e28da24f892f0643⟩
def b251:PLift (Impossible (0x2000800100300200000000000000000000,0x200020202220242000020000000000000000000)):=⟨k 9 5 8 0x6b65a9b1d2ad3fb92ecb28353639e6bb404de5378907cb65d8767f93054567d613⟩
def b252:PLift (Impossible (0x2000810100200200000000000000000000,0x200020202220242100020000000000000000000)):=⟨k 9 6 12 0x14ac292a3b0d9daff38dd769d7a9dab1e6542dff9cad69a04e0cdda71cf329eab333fcc9764b546295e6a74c35014e19e6b3c59e58504cc16cf9ab1b5bb32546517fcbb187a9b1e13⟩
def b253:PLift (Impossible (0x2000800100200200000000000000000000,0x200020202230242100020000000000000000000)):=⟨k 9 8 14 0x255af31b64d49799248070a74db2d595b66c6d10cc9025d865d5ab7666ad7b8b0ea43c266971a0335a544c6ad79ea74fb56725c712e6d4f13a7200c87b901a339ba9d27100cd5097eaad60833d5caf1f6cb4a8c59782d5ad39135780ceeb7aac4a4dab59b09626e39e74309ac350105184d82fa3752a7c0d75934752662b27d834dea5799ad0a2659c564b1bde13a529fab1e6954131593f6bf9ee58a4b0992ecd77202c8878d938d1297c2509430a35609d33cd8d8614e6210f6899633574d910cc73cce69531eea638633603ac335b5316c4d5999cbc02ad8e48c15376783⟩
def b254:PLift (Impossible (0x20800100200200000000000000000000,0x200022202220242000000000000000000000000)):=⟨k 9 7 14 0x69b8af0886c3a712918aa7a9221481d68d9b96e9e25aaaf9b48832b48a74cd9b9675da8cd3188d5bc8baaf9b4d2008b72d061b5afe20db35e3116a0c4691f3c361d6234d963d19a4051c6faece2e168b9a528c58e4941b374a65c916b166951d1392da0e643⟩
def b255:PLift (Impossible (0x802900200200000000000000000000,0x200022222220242000000000000000000000000)):=⟨k 9 7 14 0xf9138b705c83cc095cad5108072e01286a4335cbd4d9d8110b947754ac8bc6c01c5939b65092c28136c257c384cacd0a9f289f733543759a4aef9a254b7d9168c6684db67caeaa5ca81311de686a379a544346e7470be6a29499a99a15301fd90a6663⟩
def b256:PLift (Impossible (0x8000000802100200200000000000000000000,0x200022222220a42000000000000000000000000)):=⟨k 9 7 13 0x28551a88c236e50b1465cd1a89165a80daa99de5465c9e6f3588ab7484ceb6a87676761bac704cd4a0f44f3b1ac3c1de5482bde56b750182b559d8282e50f8bfca256f42267ab61d9af364baade65c4d72656008988d2a3ab51371aa6663⟩
def b257:PLift (Impossible (0x802100200200000000000000000000,0x208022222220a42000000000000000000000000)):=⟨k 9 8 13 0x133011281460b0d260135e709806951b67478319ac455f41a6828f8b7553e88044fb3c14ee974a9c09af34cbae851e0de6a64abd22262360f4b87e22268cf2e479e231395cef94476a3fe64bb3c98d0a354c1333c98d4b5f95435e699802951e0f568e638bd49822784ed4c224abc0ecf0a0328ab74c96a28e8932b23a0022633604250805d4968b964a319a5451c3c18cd30ab8147c5bb38575bbc9cc5ca3f111346aba386aa610f078543853a5d19aeb345b2a14c1be747772e50c8654d548e1419b4387a9e3c8940c74cf5289322270bc5a4d422d40c1ee4084c814384fb3f9a351cf3⟩
def b258:PLift (Impossible (0x200000800180200200000000000000000000,0x200022222222242000000000000000000000000)):=⟨k 9 6 11 0x292c5948a8415259404cd38ad06f0a22d1b60130e6895bcb8b36550b63e4b29a8099285652974384c94992656ce556ba4990b05395d0f8b29a1410f9a1a342cea59b3⟩
def b259:PLift (Impossible (0x200000800100200200000000000000000000,0x2000222222222c2000000000000000000000000)):=⟨k 9 8 12 0x1e6ad0291691e4cdc69338fdad168d66c45a3f1e7445da5ae0713cda37b14019b40c71f0a74e99a0df26c9db438b85c3a2686e96a716ab6c312a84f80735aef2638f85e01ce14d9c2b16e6864b4029c5aae00e7c4d4b218e6ce45c38b7c6d69a2cf28e98a4948f6ce922c8da47cae86b5c5b96534b25c6ae6b1480f730b5c2e03a72ad644bce132a0492cc35e395ae86eb3580e844ce6d0e56e2d6d784d30430e70a743673b65687195acc717a3⟩
def b260:PLift (Impossible (0x800120200200000000000000000000,0x200222222222242000000000000000000000000)):=⟨k 9 5 7 0x315143bc4d60c445b8c728329ab477c2a0c7387e271c13⟩
def b261:PLift (Impossible (0x800180200200000000000000000000,0x200222222222262000000000000000000000000)):=⟨k 9 7 12 0x52f9b25229aa469bc1ead5e63376b8b45a5c0251e1daa3e052f0984d15da0a50d548e19dac162edfa75fc8185306aa14e2dd98a5f3a14b0629a3ed716f9b6fa2866407017991729254ae72652581e26b10646b4bc298ed0397372b52581286ab672e2966cf3233f09b6dc06648a874cd5428c24b19873⟩
def b262:PLift (Impossible (0x800100280200000000000000000000,0x2002222222222e2000000000000000000000000)):=⟨k 9 7 12 0x114e17148076653568c001498a67a279e0dc6e2e46be79c2dd192cf7762d70b40743ccd81bf9a7f29ce19953cd56cfb4ecf8bd5aaa629983470409f151329bc4036b0e779dc80e16d10c665da2196ab748ab729bb0e936a73b19b3⟩
def b263:PLift (Impossible (0x800100200200000000000000000000,0x2002222222222e2080000000000000000000000)):=⟨k 9 8 12 0xd36923423569a7126f161b56ba726b05bc40b69b9161c9cd379e7f99ee9cdabd18cd5ae3daa16a29166cd1b4d72cebe5c2114f0733c45c1a968bb423703b3cccf355d15422c06793045ce988d9ae550068b2c16b8dfc68169134645ad72348f14bb7daf8bec9d01d68e8ede55d8073a44d5acabe500741acd9d8c73b9d2f814be505b81ab9a018cd3045f01d31caf78489e05ac72fc34e550cc76429f1683⟩
def b264:PLift (Impossible (0x20000002000800100200000000200000000000000,0x200020202220242000200000000000000000000)):=⟨k 9 8 14 0x1342696ed564979aa996abb5a2568e8636ced61e1528d9f15679690e877cc964b29c0ada3e5f159cd7094c9caf8b04f11b0e999345a65c4699742233e592ce69b71570d404f892b9ccd3f369b75326c932e8709927a225f9ab11295d598c06d99553cab5297297e66971d5f170a6b48e0c42e148fe5b061a890616ecc20f06ab4b7f59da660c80c12d56f8602abcd92f431ed19019432c9d42b56e0d985364ad59dd53bc05aca3a739b2e4a62a9bcd3ad4808ab5d4c2d60c366590660c49ab75418735226f91e2852cbe87158245dd706ea6cdc624c1712a600bba403a4c6dcc4b04c191b3052f32e2e724a436ae2a1a53⟩
def b265:PLift (Impossible (0x20000000020800100200000000200000000000000,0x200022202220242000200000000000000000000)):=⟨k 9 6 15 0x2158fa4f13412ac7ba91662a9be76877d8f083281875daa29a6ad7c5a345a0411ac4143628d10a00021b38b46e3⟩
def b266:PLift (Impossible (0x20000000000800100200000000200000000000000,0x200022222220242000200000000000000000000)):=⟨k 9 8 15 0x3cb4d414cca6f12d14d81d24eba4ade0c80836668a00bc2874e586e3372b29b8207cab5c5709ca30094ef7cf78090a6d5d252f5ae2f46aba75531bcc5264e14b283070a258532198d0a750a22eb35cbefbc320522429913e29daa414366e319a158c049d3882939d241847ed40074f366d53345a5376b3640e260827481d53d1ab49a0902406090af476391ba389993658dd4e9c4159d7496a010a74dd42b4fc4aa2d7494e79489b0140cc10a337aa40d06aab462f8f9a3c0b618326944c980a72368e9414753180c8654d725789271321475820d97872546797550d922590e9245f894f4922c73c371ab3⟩
def b267:PLift (Impossible (0x20000000000800100208000020000000000000000,0x200020202220242000200000200000000000000)):=⟨k 9 7 10 0x196ae4f25ab8a4e60c904d51867eb19b008faa36668b6a9a4d86252120416758262168bbe4ab2a69989a63fae4853cdc66d3324990098df539cd28e96830af9ca864c97f4c998bacc6fa9ce0b21c8d83e80486d3484027ee8d47a922202a0cd1fd74ba921a64984139830528c81c1763⟩
def b268:PLift (Impossible (0x20000000000800900200000020000000000000000,0x200020202220242008200000200000000000000)):=⟨k 9 7 11 0xea97d023e722792a045a3dcb0550a3166352fa0fcb1aabaa5659b399301aad7065c22a95ad030c705b66c29ed911bf01829dc9920bd0e5346087f594d4a41e22164a9b2731509b9cc54ab6bc866ea2a6586747fb4cf92ce695a101834a3⟩
def b269:PLift (Impossible (0x20008000000800100200000020000000000000000,0x200020202220a42008200000200000000000000)):=⟨k 9 7 10 0x1b20b659cf32a33963453bd5739b26cac7993271ca8d59677b0e0ab7c5a29de0d0e2b1bcd89b6435e731480567138f49e642868ef044815633c805638f73077cad257a2723de8739b380f39af3⟩
def b270:PLift (Impossible (0x20000000000800100200000020000000000000000,0x208020202220a42008200000200000000000000)):=⟨k 9 8 14 0x115171b676bca45f1bac1a218ae734c91dd3639ce56735e743e4e714f592ce7392f6b3242c70a4f82f9a6b36869d487a4f53b43583486bcf062972fad0934980b48615a751b660b7531f17c900479a09a5c019cec0abae1339839de2a86bceb2995a9a21d80c91e0b3c8d673150cd9673b0eb05ff3c1ded9a23d8ce7e60b555a53e77ecd8dd60bfe7c58def33034416a66815b434a30c91ec18c33642a35965c614c576a9b2778523e578342a69b433487030660d1ad32e3ccc025f223b56560cc1a35d0f49c2805a19b05ba6296b394346156b4681881e50133cc138d79ca60f0ae2bb597ad0d50e76d05a5182ddf2968c7c5b33⟩
def b271:PLift (Impossible (0x20000000000800100208002000000000000000000,0x200020202220242000200020200000000000000)):=⟨k 9 7 12 0x566481ca4a10816315ea038cdd18d60f1056134dbd5028ea1435a395a14e1d24688bce689fae2b02c68b746706b23ee77e20ad462a5415519152a9fa866a821e8feb09b152b0cfae9669b48640b18cd29b030ae0b⟩
def b272:PLift (Impossible (0x20000000000800900200002000000000000000000,0x200020202220242008200020200000000000000)):=⟨k 9 6 10 0x256811f73669c3d14ab4220d22902ab181c15a712595394e718a54c80395b1c172b5c96407ae36449f2429a2ad6895a95a94d643eb⟩
def b273:PLift (Impossible (0x20008000000800100200002000000000000000000,0x200020202220a42008200020200000000000000)):=⟨k 9 7 10 0x6e73bb1e3c002963f983c00eb0ddd46b03d0f498adf0d43245eac96c3725b095acd1adc69325dc5b0d2dc358358b64e7729df4b1d65c712d056693a7d6c9ceee1925ce896006bcdb32bc59d15739d2798b5a285671155980cd3f5913⟩
def b274:PLift (Impossible (0x20000000000800100200002000000000000000000,0x208020202220a42008200020200000000000000)):=⟨k 9 8 14 0x2932b6c7aba2091483cdb1ed50f49d26c6d6654416e747a4f8b45b1e3669f5931269302b5e69981045993f68a829a2e773a2d28ed6068823ca71d235a8f32421be64865702dfa14519c1ae87a4d93078f734db1468b954344a95b0022687a4f8bcc85386844c1701d4668d64ad40ad46bced60866e8ec7a148192e531f995a7a9b1e6429002ba4cd0d6a3226ccf562fd00032420b09b07fd18d0a51a27c908ca2f20d56286bcc52745a5382145e0642b82f06335ce195ace8a74c8d613ebd4cdf0591319ac5a14f496282d33f5f164bb⟩
def b275:PLift (Impossible (0x20000000000800100208000000000020000000000,0x200020202220242000202020200000000000000)):=⟨k 9 7 12 0xe99a4ee635a94fd093646c931a01f117762932a5a4d3a7c4a3d4ea789d2e8febb1ba81c46b08af8933f5a2d15a37a7204567451a0cb224b3864080730558a4a8f931865068feb21a642ba8a0232f462b85af8ab292fc691fc24ba3b5c180b5e2219e5156ab500318133b19653815e73⟩
def b276:PLift (Impossible (0x20000000000800900200000000000020000000000,0x200020202220242008202020200000000000000)):=⟨k 9 7 15 0x14b56ba2a47390facc491ed739962abcf0695e479af2c968092313492272cb49ae3392461964835183292d2c561b2d2cf6e9f637a9c9374b71d2b5af75a7837a93823cec09994d5a5234d0ef8e52bc7b805a74cc99a61869898a58206a925f404356033dbe4618ca6b55d0aaa3ce655d8ebfa935cb14cafd62951b8c6b⟩
def b277:PLift (Impossible (0x20008000000800100200000000000020000000000,0x200020202220a42008202020200000000000000)):=⟨k 9 7 11 0xa9715511699fd22d66ea3851aa4a8feb47ca0711ab59d3885274a66851fd58cf6d9c6866a9e74e251b8d56f1ec3749a241bd911361b49061335e687b9a47dd6056ea4ce49baaa805a6893a00226abc5e9739016445e69e73⟩
def b278:PLift (Impossible (0x20000000000800100200000000000020000000000,0x208020202220a42008202020200000000000000)):=⟨k 9 8 15 0x20d502a81d3631ae4bae735e7434cfd0a548a314a920b226eaebc3d06a6ab42658c694619b282f06d9216fd5087ea382105f25416e52455e293d582c1932c62b47e245ba36ca2dd1a8d16a9e95684cd2227250592eff9a2c5e6ad5cd6e6c0d10f57398af9e1981a24fc78d2124ec6f36cbd5b08329ac30428a06ba5f16749be5d290b2e14afb083a50a1724940d669bc1f280b39e68eeb838ad14291b428a37582dab3a2ad800cdcd1c0e3590f5746ac0f39af34581a02862dfb746c9d02994d31c166b178cd5ae13a20051c6499a0a1d351a646695e5374b413451e732273b54b44260b463f280cdd034a331c5b33⟩
def b279:PLift (Impossible (0x20000000000800100208000000000000000000000,0x200020202220242000202020200020000000000)):=⟨k 9 7 10 0x3c5a2b3c48375218ad853dd501d3e245a8b15e8d466a415984d0a4bf28936524066c9d3853584053cc9a4409a8c6bfce50983785273ce749fced1b982c9054adb1a575992b0150335b00ce0b⟩
def b280:PLift (Impossible (0x20000000000800900200000000000000000000000,0x200020202220242008202020200020000000000)):=⟨k 9 6 9 0x2adf04dd5691c99674e7836c16486e249865ab38bb568e39a7c94e59c16f85a73983f41031e975fd725da2951b8c66957229db2541479cc6b⟩
def b281:PLift (Impossible (0x20008000000800100200000000000000000000000,0x200020202220a42008202020200020000000000)):=⟨k 9 6 10 0x3559b88daa6790a514c45bf7d53b1acd72c16cd7acad1d107a4348ba5c5e8dd516a8de6ab371d26c131d6699678986af3d2cb3c459ea5e635e73⟩
def b282:PLift (Impossible (0x20000000000800100200000000000000000000000,0x208020202220a42008202020200020000000000)):=⟨k 9 8 14 0xb52dc8583549931582a81d73b82435e74359ab7c51d10eb350e34e3d4d8cb3a7e73226791540142a62a8146ac7582f07a915abc0a41e6649f274b1ae2c57386ad5c2886cb9670799e608c3579956719560a8d357435e68a402855d162fd3a8ebfaa715d1c0ce6ea1505e0c53402855fe866d3751e8fcc16998231f16893a0853f06a9e00f351b8356113c27c93cbf3b7c2ba44c1a51acd31babae7375218aa0d2743454553a0f56c783d4d9c954eac41965441696d9538d644f546fd2b0638b25dea7068d73349843f1b61073367334e141ccd9a24d2083a1e9306cf999a691306a2be4b567429a434545d2c999cd79ea526ad6520d2698d2f52a71af8bd4d9e729cb2d2cf21450834cc00a281ac89b33⟩
def b283:PLift (Impossible (0x20800100200002000000000000000000,0x20200020202220242000200000000000000000000)):=⟨k 9 8 15 0x9a3df9375eeaa814e1b4d0a557e25d1537c8215e86135f81436774e58a785d2add39684f368cd71f11c8c6850de42eb519a4d2e5d6742928ac72bac8b44a374cc976ba0462a55f831373b909bad2bb5aa420aba3a347876fb04eb099c705298b727e68f7308d99e50ed747162ba712f926cc29cadd0b380a5cb427a939a1dc89c5754912f46091ac16b922dca1742424c8699e226b21a2d13c29a8e99ca970c80414880a153bc86d3629774fc1485372c86dbe0a68c46d0e276e99f622dba6537898b0a073a9a146245ab5a312e36ca5b9970a8e575a8ca6ad2aade9554e55694e2347aae57591783b⟩
def b284:PLift (Impossible (0x2000000002000800100200002000000000000000000,0x20200020222220242000200000000000000000000)):=⟨k 9 7 12 0x9a0026850f6d0d4273cc81dfb8f706864a14c5429b4a36e64b399492549da5185076ab00f435ae56e0da1e654614cad86cad0aec0240bdd5d70485362c578aebed050a9c6d7ef740a68d32eb65fd98cdc26a34add61242c1adb024f79c266b019c0a0a213⟩
def b285:PLift (Impossible (0x2000800100200002000000000000000000,0x2020200020222220242000200000000000000000000)):=⟨k 9 8 15 0x3b3b788d5e3b2e848d9b4797e091b033b58ceda6c0da2ddf134ca9e4b68d974b4c136fd61aae0e212518a8771292c564fbad89827472f2bb75e73c35a2590c99d92a25e6cf6ac72b499a35429cad51b588dba12818564a1524aa0384800ae523b54974951a7309a14dcf02a396128753546b5aac966546c9e55185355d5c190e33c008fcf2b11aa3598c4a009c642be6d51e0eea068b6735e605933c8f321af4c869b1cbcc9b0a9e6d0aee34386c1202ed3709f4d12baee9b179b7d6ef12805f05031b84d8b7251a5773b⟩
def b286:PLift (Impossible (0x2000000200000800100200002000000000000000000,0x20200022222220242000200000000000000000000)):=⟨k 9 7 12 0x666b3bdf3894e27d3c1b34478e499e8da5a639d49076663439caede2de4aeb4c896c4e97e94bf4d193368858c46dd0910d4a62344a6b21a259cc6b852f5245bedda96cdb26971a3119653837ed5d615ba4e869ce29229d3227494bf2b8b4ca960d11bc298825853⟩
def b287:PLift (Impossible (0x20000000000200000800100200002000000000000000000,0x2020200022222220242000200000000000000000000)):=⟨k 9 7 13 0x2af12294e23a0cdb0a5f1341b94a7a268f6c0a7167431a75e069b42f4a2214d6b666493ca10568b6825311bc414dc6881763d08f9c14279f2f11128613552241c28aa35b33848d0504bce6535780b40994db6ef98a3a08d6889d2528e7ce2d50dcb151a3cad254a8108b74d8f264ccb75aa5cebdab37de3908f06a2b96958b3ec91cc68d725b6d6cf10d7b48bcdc8b0aeeb⟩
def b288:PLift (Impossible (0x200000000200000800100200002000000000000000000,0x20002020200022222220242000200000000000000000000)):=⟨k 9 7 14 0xd2aaa7d4d2284c0bbd81371ced02e63428a5f13cdac5c4a491f74620a40e215305a69a0bc766c4f39a244e8ae2d998d0a73e72876ab594d81b330db43d8536d9cc3263912ce6391244ad0739ac32e5d36d9615a2f3792e2053d1e0d9da479a686bccd27462e698a3a2d30a0e6335cf9c3a2d11372e5515ad16b17ccad31a45b1b644e8a95857cced636dd366394968ae7a5e2ceeb⟩
def b289:PLift (Impossible (0x200000800100200002000000000000000000,0x20202020200022222220242000200000000000000000000)):=⟨k 9 8 13 0x2a9926828a7ad11fd6a1279090a0976fda8c84f65d08bce7535dbcf039534d35bb22dc78342a7ba2b10284b9dae039b1e1b6e99168ce686d0262ac41de877922dcb9da141a0cf1380ac5466e977660ca698d5ac28bccd3c591f7882825b134cfb02809b3b642b1a81d57516dd329b55fbbddbef631653ba49e58b5662b3b58b34b80ac39b338da5466393adde1511509b31ca4b39b645beebcafb3a4d6ef88e42ceeb⟩
def b290:PLift (Impossible (0x802100200002000000000000000000,0x20200222222220242000200000000000000000000)):=⟨k 9 7 13 0x2a91e147e2a852072b6010d83b13fe6890afc7ba4508fc0a40ee7709d6fd936e0a5ee18b2ac86912076b517408d4a92354781dbeed6d0527244d1d2a0684d32a4279b2e9824d8f5dca1223552240c29dff466eb18f81d4d21a4481ff322ca98a4d975c28d35cb554abac11014a00dd321b41cb052fa0fcc8b1cbf256853e1d33⟩
def b291:PLift (Impossible (0x2000020000000800100200002000000000000000000,0x20200222222222242000200000000000000000000)):=⟨k 9 7 12 0xb716b284e9992c16e02e3155af2a8609ece8c68c6b910d2b14884489e84d6d9a3a53c9a3c01855bee16b308bcedb9a030e72a0712c1467165344e0736774e556a6f554a72aa7d2ade237a22ab30190d56e1591609e21cd0cd201c92be009d1853⟩
def b292:PLift (Impossible (0x200000020000000800100200002000000000000000000,0x2020200222222222242000200000000000000000000)):=⟨k 9 7 14 0xd0b3ed4ab1709bfc29ba608dec4acca91227a014218a606ccd5445b1294f3a7104d4a01c0e26f9a38ed01bab0226d2960b4890371a2694ac8a801c7220f3439ac2a948053d182ecc2220d0d79d24a9831496d07345bb8cd76fa4db360abe044dd4b3b43581e48d9b96397cc032621f3470c9941c46c5965c958159e508448dc450018b295a9c2d4092eeb⟩
def b293:PLift (Impossible (0x20000000800100200002000000000000000000,0x202020200222222222242000200000000000000000000)):=⟨k 9 8 17 0x834d82922d06852ef6e731a45495bc0256692bc82528639022aad62355c06c34916a5c2d1281d53b56cad5bec540e84d15c2d1176a14cc68023c2903666aa94d9816fb94d1c04042609e2365d3e26aaaa1ccf3b485c28ccea6a125222c80e14cd9b96134f343325bfc146f2484d1bfcac84808191775aaa95d2a8f0d22dc09a046082b43cd4b6ca9e02e8c9c2d3490d025dd40edf60dd29136e0014385a1cdbc81b068291982b495a9f4b740eb36204864346b04d9bd371a1cba45366e5b6d12ba81a131da1dc48d9c4b555c180e33cb336db8422e69a19a4d9b97d9d1853454b6928c453dbfdeb086ad721ac4ec3115653402ab1ee3ba8191783b⟩
def b294:PLift (Impossible (0x800100200002000000000000000000,0x20220222222222242000200000000000000000000)):=⟨k 9 5 10 0x5500478a682108aeb148b1542f729a0004dd202e886ff322e06390bc698b4608dfc3⟩
def b295:PLift (Impossible (0x20000000000002000800100200000020000000000000000,0x20200020202220242000202000000000000000000)):=⟨k 9 8 15 0x3672838894a19ae344a538d27f96bf38a372f5c8335a21c26c6e279ba4b3691284719ae30e7434da9c0c865abd4d8d2bdc9850b58cd2bf2b9564d92f0c829b8f8b25b2509a1a50a9770a72ab5c4d53440c63373690f36c0d8947833cc54d06539d804aa18e9d53a78019eac0d688625ead0158064ea6b9e09be31695dd719011946f41489cdd5d54bdcb09bec2537e2560e739403560cef2616b8cd04a0a33255cb719b3⟩
def b296:PLift (Impossible (0x20000000000000000802100200000020000000000000000,0x20200022202220242000202000000000000000000)):=⟨k 9 7 15 0x1808966e637ca5350b9b943ca9a8d5804491c682855f73033c98cf234a3d270b0d84a2e40f730751cf3a18cd2aecc5574a56a32cb05bd28c7c5aaa9251a48e0b74b71a35852558b51ee54faacce078351ae4cc13a2c0a1a54aaf34f45a6435a8eeb6db77864c86f42032322c624ad4608375a4a319b3⟩
def b297:PLift (Impossible (0x20000000000000000800100200000020000000000000000,0x20200022202222242000202000000000000000000)):=⟨k 9 8 13 0x7cc1c8e19a38b08f80e394915d6792234d0cd20306394bf296b8b12b386402d0a56b0669e2cd225a0d45cb0264391bdc94ff3054af9c1e9b2d729d0a6a930686f9008ce49099a5d60645dd6f9c0aa14e2c536c80146660a961c52ace2d66af322c66ed100e66342836af0074792badc654da69e4f274d4b8a92945ad16ad397633cced023e605b3066c3a7ca1452e172b8b24cd051c96b2197744b8829d35dc48150cc3247b10c09a9cd098ab571194d050d6f916524b99d2d8b5fed12e6425d2f35853e51894e07d9b3cd3a85695dd6a3⟩
def b298:PLift (Impossible (0x200000000000000802100200000020000000000000000,0x20000020200020202220242000202000000000000000000)):=⟨k 9 8 16 0x51a0cb0ec6a91e01e4ab3c9530fc856c73cc56b5eb400d303af24ce9b1e4c14bb6d92ac09cad4485282d28e0116bcd16cffc89c26d97acdf2b4a744f9f98049a1ad1c110e12f92a6a343f30cb55929d89840c6fbaa35c2356349af0f394e2798cd807951eac16eccabc18a951675486eb3cc892bd523a2469c15743856f863f3e2d3254629572e546946ea97dcd719ed5e0d655b644f4000295c0eebecb334e4504aa136198d031d6692b519b3⟩
def b299:PLift (Impossible (0x200000000002000800100200000020000000000000000,0x20000020200020202222242000202000000000000000000)):=⟨k 9 7 14 0x5ba547e212363e701b282a85299d678ba9f2f11b1c75b66969956e3449d315d4f942be8806c71d266969b0d326c2bc16a1712219ed69a95992e9a2d12363f395a6df89cbb1ba5b20b48604eb2ac6a5ee634cba1e07c91c4b92dd335c4098af53a46cb1a2d8a81d4dd753359b169b6df6fa2046dc26f9ba6e443518aad3e45847426ea19423910d2ba9a6c7184d23e31c40eeb⟩
def b300:PLift (Impossible (0x200000000000020800100200000020000000000000000,0x20000020200022202222242000202000000000000000000)):=⟨k 9 6 12 0x9cb1e84221cd5314ab254694775d4de229e045a94dd6f90687c43344bba2a68b40012e98baa10c32b5f194b630481032b46cf8ae887a3149971e2cd026434a9a26deeb46e3⟩
def b301:PLift (Impossible (0x200000000000000800100200000020000000000000000,0x20000020200022222222242000202000000000000000000)):=⟨k 9 8 16 0xf971072234b8bae56c5fc5358ddf225c469a38504b8a99d1719acdc66ce6874ccab4c80a389713160f16d643748646b09ab5a2c0c66b45583aaa135a21dd70828d591a748c3c18ac002fa002f364b0e2e192da0e67b7e6f12f0c9d24050e4aeb71a2452b5ca865374002be520086fcc1aaa57162ae45575a648097632a73b62f6a69b35cad128bf19be676c03a67b4e89539b661452e76a2687c586428e4b590cb242686fddb805951f2ca92d9ad639e6332065921341495dd75995b6297c474048e5c92bbae73d564940c852512b049d3aae825a9db35aec6a3⟩
def b302:PLift (Impossible (0x802100200000020000000000000000,0x20200020200020202220242000202000000000000000000)):=⟨k 9 7 13 0x4280663aa85eeede1428ccf9363c899540a4f3a1f2514c6a392c50ad6518d44f38519aa3c270accf8b5553e0866b3719b84d478395b47ec82fce544f4146bce55fbc65478322df2a539b67414f04083784a13856b319b3d513f2b529e4b06877923e958b4aeeb⟩
def b303:PLift (Impossible (0x2000800100200000020000000000000000,0x20200020200020202222242000202000000000000000000)):=⟨k 9 7 15 0x86a5f2575e3284ea69928ff26c6bec8818da6a77b28a69b63709b57b92873a394d3677443be7e3539651409b1826e8b7f2b25b4da6996994bc18bcc126c3190f9409746c7189325b24f9a192e9e4c3628cc3e687125694d55295418fc4272b4c60304dd25e2ba2df212862a6c51b4d952198e6b45ad90e62574158ab89a0cd0c32ec9e38e2ce6af08e25b64d9853⟩
def b304:PLift (Impossible (0x20800100200000020000000000000000,0x20200020200022202222242000202000000000000000000)):=⟨k 9 6 12 0xb54fc7bb739a29a1f107305a20669533073746f962c4b349b323ea78f349b31563c574625d8e57438c53a0d234a3d54aeeb⟩
def b305:PLift (Impossible (0x800100200000020000000000000000,0x20200020200022222222242000202000000000000000000)):=⟨k 9 8 13 0x2a8534e4439bae56c5f34195a61913d39a2d0e39619018785e2e84e4af7e1172b74e25d8c1227b618db7fa2d5a72d17ce8669a3897118d5701a44b0a64355662a91799201cdc72344e8e8d49120dddc5bedb2d92ad5845dd654c12d372934b4dafa4a77e2c120b6807169c57a7a4cf74caf3acd0c176f26717a9d38966cb1fe6178acb1a14d1c96d9ad573cdb870e14d12cd824f97883888966c9ac36b30d8e5c2d660a7062939a23c025853218679b9cda6cb4499a4ac59a0ddef6c8ac93148ad5c968b15c415dd6a3⟩
def b306:PLift (Impossible (0x2000000000000802100200000000200000000000000,0x20200020202220242000202020000000000000000)):=⟨k 9 7 12 0xcdd49644b9a10d06e8379a336084b19a831fddd3750a7522266d9b39b32cc2a0c29a8dd4b225a07e6e35c0304b598cd3627349ae5dd7c6bc8513ecb49a0cca4190d1445bb1216aa2007ab15eae56aa15c98aa433618cab⟩
def b307:PLift (Impossible (0x2000000000020800100200000000200000000000000,0x20200020202222242000202020000000000000000)):=⟨k 9 6 10 0xe98a5a68d58bc12d5dd6b919ac3b24c9313255a80e7ab34dc73911adf52c5a028559850fc4182788d975d434d0a7e763⟩
def b308:PLift (Impossible (0x2000000000000800100200000000200000000000000,0x20200020222222242000202020000000000000000)):=⟨k 9 8 17 0x4ca6428e3210bc409fc81c28b4daba58acb31457a72eb19b2b5b9d278fa49d34af28869d019a0cc6f50311ea0634d4a653b9cfe76ab99a8930a4a273349a4499a529853f3b1ba989530eab7e8a3dd5f3ae6aa6129aaa57298c2990ca9d67bb90dc0a4ca6e06a652f344ad5266a1966016b64cb4cd1ec660943bd96911dc2046c66329ef3d4d9d0566eb69b61c624cd5c12dd694e144f23a2d30837014cd586c57158c66dd38c2b51caa895abcc56c25e65fe6cac6d62b97ad2518ff3b440d9f92659ca766b0a75d19946443ccb8c39df3449948d6231ecef8d7d2c5681c4adb18938482db1ba64b8a9532cc253553095e94c3d339a99a1984a423f35600d669015da7092a61d46f166cba7aa87d220bcf6b54c614e0b⟩
def b309:PLift (Impossible (0x20800100200000000200000000000000,0x2020200020202220242000202020000000000000000)):=⟨k 9 6 12 0x3a6a8c5b44bfc64250777eaa1f19a30da838f090a1b2e9466a53b586a4bf2af46e321a89e2d3315b53895a8382d322721a0cc86a531cdfeebfba147c97e763⟩
def b310:PLift (Impossible (0x2000800100200000000200000000000000,0x2020200020222220242000202020000000000000000)):=⟨k 9 7 12 0x2b39c09a27e910dc0add7b7c79667c308437470c3d96eeb2e146e7341c4c9769b240c9f2c9e14f38016990de0c3439eb1a6871466a53b44a831b25ed07721a53b21c0be663656f80b4c98005a94ca7f2b9465c002d4a654c864a2425a9494c03f324a5132636e994ed4763⟩
def b311:PLift (Impossible (0x800100200000000200000000000000,0x2020200022222220242000202020000000000000000)):=⟨k 9 8 15 0x3a6d5c640f2796621f19a33c9520bad33755fdfcdd78cc86f10f2c5b3321a66e89499b394a5a5e7e08749950ae27a1f9d8ca9d6f4af20ab03d3915ed2395115d3e6b765206cccd6a6a1f59c24290f0305a248087591581ccd56078c54099e50655953ce6791499345a14e769970ab19e4952b2b9ba052ed6b7280e54b45bccd6b049b029816a859384813ce639e0b7aad933525b15e55852d56d8c79140026e329bcc15ba1139f2809a0a49334828b594d81b33c502975e19364d37cf658c49a2db61d0c9be66824592a58f39a2648299ad8ce057a36db9cacf375a15f19e5077cc54af12d2e27f9326716991f744e529a59b2f690ec7f9b0db50615dd6a3⟩
def b312:PLift (Impossible (0x2000800100200000000000000000000000,0x20200020202220242000202020200000000000000)):=⟨k 9 7 13 0x34d5ae4c69abc09ab7a575f65864290bb134e72940a0a12ec222418ccc1698767748379a335064c12c16dd1b07742800a0a153d2eb2e1769b1c09395a6007f936184a6d375935cad3015873⟩
def b313:PLift (Impossible (0x20800100200000000000000000000000,0x20200022202220242000202020200000000000000)):=⟨k 9 7 12 0x59afc12e9472006900bde86ab729c21f54c0d734e2dd5c6a0c89a2cd0d9f8da26d29e4ab59d096f17d9a9a473654d1035ed28dc68026a5128f75245b74d4663461cee6ed29c552b554a2cf86a518d7aa8aa74ad06594134eeb⟩
def b314:PLift (Impossible (0x800100200000000000000000000000,0x20200022222220242000202020200000000000000)):=⟨k 9 8 14 0xda8a252b439cd61b78b95b15e9fc6e94d7fc9b169824129cdc86bb18a40e935f915aaa9fc58e43874d06aa1c362af56aa94dc70a144532da24c0771aa260b4493bad06ac6436cd1c422002adf68dfe72acd1c877cc8aebf1ae720d976104182539b0d0a9a693669394190666acc16a77d2d1ab43498c3982dbda2594daee1cc6b23a29b712213b4129452e2b31abdc8824b5a225e692874c3294e2ec7ca4755c0048aeb214c16c3074c66d031c5a0da6e00da09b1cd2d6eb94d34c674f8856a294ed9ba28735626d1bc4b8af468b8422fc41419aecd148b36326dbd0103798d5a61cdc62bb5a4937e9f10d569a6d8bef325bddcb29ba64f8a1275992324a635dd6a3⟩
def b315:PLift (Impossible (0xc002100220000000000000000000000,0x2a20240000000000000000000000000)):=⟨k 9 7 13 0x23020b151d6d8228d519df1314a7713f48993caa44f81055df3adb7c80088ba2a7a348b51b04d196ed469139dd97459f0fcd96c02ad89fe78f8bf370798210d485be3419aa4d829ef65896136ab4dbe42216d578cab91eaa1c4aeb12ac6b⟩
def b316:PLift (Impossible (0x88002100220000000000000000000000,0x6a20240000000000000000000000000)):=⟨k 9 6 13 0x895e2dcc66d360b7f4b1661cb22ecf0fd2196a11fa58b4c89e2b329249a2701f64c7c0a9de4ca28c49417eb708dca9af4ed90ad7953e0a3⟩
def b317:PLift (Impossible (0x8002100228000000000000000000000,0x86a20240000000000000000000000000)):=⟨k 9 6 12 0x52f4ea03ba64b89a658e9f35cbd91571356593aaaeaf66f5390a986359ad10e9d48b68bb0d0b1482dbcdb1c988e2ba505f20678bd5ae50b8fa501c2b588f2b⟩
def b318:PLift (Impossible (0x8002100220000000000000000000000,0x86a20240008000000000000000000000)):=⟨k 9 8 15 0x497a982d66b959abf0f9f064e519264b76c932604cdc6a0c58156fc3ad186d9b5608b10bdcbd752e9505570f8b74a970351bfff36ca6d6ae25e157a50a35e134495e5c92856a1f3e0ece12e5a9f322e97b6c830839e78b5ee92a7a6e9067031446a555d0d526afcccfc550e401ae4a2c1995c295fe75499603c47989d78a9674c89ba6af261d21212e6e96ab02cf827d8d6e5a2a31688c474a1664e5f654909bb354eaf9d8f444cd5355f6540d663d49d78d2c6abe19b3⟩
def b319:PLift (Impossible (0x8002900200000020000000000000000,0x2a20240020000000000000000000000)):=⟨k 9 7 13 0x21423225167e992cb3232db035284e593ec26a1192a6cbcf426ecc33e961f64181fa54b32c438ef2c4cc2249ae246a01414cb72d69a2d46243f96879e472a7c92c568801ad4c59a6df1a58d16032af92cc729516ea3bac76c9ce6a8ce6c0666a92ddaa5dbad0ab56a706b7278cd19167c796a5c3340368b2660884459bd1181a1663⟩
def b320:PLift (Impossible (0x808002100200000020000000000000000,0x2a20a40020000000000000000000000)):=⟨k 9 7 13 0x38d85c6fc41aedc06bf30cd92162c37182da2aa83c4164861930fa951796037c655e0f7385e95c3335491c59e4ecfd245ee694c0167caac72c7f2429e7432cbf19406975cf86e70a7ceabd255720b7f0ca75e3cb2ac89a29073c546a42831cb3⟩
def b321:PLift (Impossible (0x20000008002100200000020000000000000000,0x802a20a40020000000000000000000000)):=⟨k 9 7 15 0x10afc71846cb33fc953b1c393d513ad0b003842cea16fe712adc7e5c3936662af433e1108fc703cc16e91d92b679a16d93ae87aaedd08e1f845d2bf1c52b8a566669bfcb933a2260d29d7f91a70859a469c39333bafd52868afe4a13d5bac55c78a119487e783⟩
def b322:PLift (Impossible (0x8002100200000020000000000000000,0x20000802a20a40020000000000000000000000)):=⟨k 9 8 13 0xbcd0d51a2246f7834483089e17f5b7fa2d22396e199ae585161d068d3aae1e3f5707d9e2602db8146131bd88dc0ccc56c8fb911cfe57e645aa49f16dc055bf2ab49b85d6bc64fbdb058e5cb3f48816edb5cab7775e9608b2d92b715c67cc8b8a4c2542b573a0095ae0c196942cc1f56a76cf8bbcb9115e699c1333b20434eeb05b54ec31752cdc680d5a7754b432ecc86a731a2ac954f10cb60fa2dc7ab21f9e0d8b⟩
def b323:PLift (Impossible (0x2000008002100200800000000000000000000,0x2a20240020000020000000000000000)):=⟨k 9 8 17 0xd368f9600d9612ec6752d512fc47724c662d223511ae59540f16f0cd83bb41a4b739cb6525d5378955d4d12fb26cc5659b338639c3d576659c0f29a4d212b4273290b28f8043868cb7a3f1110f2459b1cb3ca70820d16af3122754fcea6b93f04b049b0680368b2aeb763961a4492aacd8c36a99539896035fbccd03f2815827312f1980d22365166a5ba889b9aeb3c619c116185bbb51ddad3aaa5b94fb2845ae25c139cb38274a804688dfe6ecd8690fe8b18ccc87b8caafb26cc06a4dc6625953⟩
def b324:PLift (Impossible (0x208002100200800000000000000000000,0x2000002a20240020000020000000000000000)):=⟨k 9 6 9 0xcb696e909f64afbaa5a572eeae765bb65acb786cb5cb1cd6fc1304f37683608435468972ee76b4cf3578ed04a96a169a4d7aea5759e729cb62d538b546ec42153952a704b84913928bac6b⟩
def b325:PLift (Impossible (0x8002100200800000000000000000000,0x2000202a20240020000020000000000000000)):=⟨k 9 8 14 0xa5d0c5c7b0d226cded78888b5d86b164584d73f82d72a366c3556ad72dc9cc4b01a9cfa02d1203d56d964169b0d2ca704b1af19aad43dd5735482f710b4c0fe95efe2189cf4e0b2db68ce62819e447159e4859425440109cd0bf4b9fa20816a8e4b2cb9e8eb3b9acab4e09a871b03d513d69749cc6b9672b5d9ac2628db9fcad7616ef93c18baad33045bfabcab89a9c76150d60bc31614305a935d99560c158157164415be0148940d72cc97b8cadf9a609f1f4415cf588a9d56b4e8b⟩
def b326:PLift (Impossible (0x8002100200002800000000000000000,0x2a20240020800020000000000000000)):=⟨k 9 7 11 0x836e9c157808b459c3c458a3447c5536e8abb4d72e0bb5bc953c3d96eef3e487c7c48b4b7f74d13e38bb9e3e5b4c869b0477cdd68b388680ddf838af244ca9d8d222e7c955c1309a00d9ad3b1b3ca5be7bb3aa09a01142cd9f27cbc113ace5096c9862bf03b44656b960210be2d14407798292f94f8210bbad8b⟩
def b327:PLift (Impossible (0x208002100200000800000000000000000,0x2a20240020802020000000000000000)):=⟨k 9 6 11 0x41bc1c81c3d96fc0680de1dd36d366b4c168bcd5934dbaf1c8d72ba4e6d3700375d12d35496e4e556c5dac0055a1b3918645ba24060e2da9e0834da2c6b⟩
def b328:PLift (Impossible (0x8002100200200800000000000000000,0x202a20240020802020000000000000000)):=⟨k 9 7 12 0x31e4b5713579b0d41c204f374b0d9be374c165755c2b3750db647040bd3299ba2709a26ab82759f9ad9727e36a71a85953e2f36c1e49002cfc913c591304aba8b9fad1b2b5d3681d07e39355b16e36795455c06c1391e235e0f66d1785b0bd4fb692efc7db7cf559b3⟩
def b329:PLift (Impossible (0x8002100200000800000000000000000,0x202a20240020a02020000000000000000)):=⟨k 9 8 14 0x8d81c09708d6281fcf9613c5911998ad6f58b12f1929a61e424846cf14205a1913002d47c4b4db6444f8eefc58b3868a16551db6df3070344d5e3b8468915311a255bb62c1608d9de64652b718acddfeb75e70f77ce51242918aa83195336024d974611315bbf57e030a9b174cc56b503831224a166c55002c8aca42819a90d1dda0d8054c1379baeb76c5ff39e7a34c226fb98e19b256a90830c5dab0d45ac5b3323e96e6212d86b6508c59b382653b⟩
def b330:PLift (Impossible (0x8002900200000000000000000000000,0x2a20240020800820000000000000000)):=⟨k 9 8 12 0x172c10a5bb0d1a6c3609c2dae59e2403ae64b5c9d71230c0210b12c26f8c7cb606555a2d42065c6604ae6a8809c19d8289065083284889312e09e3341badd3883609b66e94700699266a2683138e36cb42e598d64947abf18f963d5c9623d1dc8b5d9b8dd270c71a4cc6b1def5068985344607662442ceb254286750906f1fea4d3a2678d57c317e8fe2ddeb57933d5a4c1acc7ebade2696fd398c1af1f2fa4c619d56e3653e00db201ae459259661275a16cb57996593a51b2109558d6ece8b⟩
def b331:PLift (Impossible (0x8002100200000000800000000000000,0x2a20a40020800820000000000000000)):=⟨k 9 7 10 0x65a754487f57e66a75446b4555b2c9e79d0d52fddc42d54c8d0783e4b2df27e10e44fb28c5fb346b42d9abdfc6839678a39a2e169d62b0c95ab8b08a8baaf16f97e2c609216b0d26e310b12f668325b9d4f366b528b318c8d07c3⟩
def b332:PLift (Impossible (0x8002100200000000000000000000000,0x2a20a40020800820800000000000000)):=⟨k 9 7 14 0x18b484f04f61a0b23304921a735c917a20ac9f19cf259db640d3aac5598625bf6d9ccb382788b094872341a2d1e34908a1e2f35caf14cb85a748742cd46bc1a2a10d017c8eba2059e74301b44d93ad5274832260348428866f2140d72cdb2a93a4e4f21659a0e6690ca77ea62afe5dcd0e4f04462f65607cf1b6d31a14b341fa8d06bca703⟩
def b333:PLift (Impossible (0xc1002100200000000000000000000000,0xaa20240000000000000000000000000)):=⟨k 9 8 12 0x25541b76efc96634d6eef9c26a3c1bedd1be56b4a36d514f140adf6e16f4c14dbe9610b34cb3208effe32508698bd33bc8d34cbd229de70b62d15158bd333a459675bd5afe7c9066735681914dd3839629ef20b0b2a7cac73489339a9dfcbeafcf8ff2d5cad9e4ab5c55ad6e0167346ba1290072ad5966ee685e0a6ccf6a13569777b74c91268964934f57acc76a535033955be2803528ec360a67b56ae1eb4db5b9ef339aa4ce6c16e973f95a98b66256b4deb⟩
def b334:PLift (Impossible (0x81002100200000000000000000000000,0x4aa20240000000000000000000000000)):=⟨k 9 8 14 0x5a98d06797647cbe543f349e0ec6ed2cf35126bce5b6a6cc2a6e04f125dfde7e5817f9aca5335d202ccbb51a2102d976a5b78596a3a5c242067f97bdf9dabadb2f123564a3fcbd613f3c1992ad2bccb170b1a41aa64b4e170f4b02fc7abc742c16a3403d2b04165b4480fc481f83f2d94b2f5dd6a8df804c1f8d868a6b58be0f579d3d2d574a35e165965f1042cda78d561779f0359652bd2dab9c81c15e9d2f0d203da817c37c013fcf036257e592ef7b6702dad36f9f0026f97a67b7b2d5f04ac5996de189d2027f97bd2b82fab⟩
def b335:PLift (Impossible (0x8001002100200000000000000000000000,0x8aa20240000000000000000000000000)):=⟨k 9 8 14 0xd696d0af085787091db271a5170ed70baafb2178af0c6bded23952474a4dcb3a364e90afaae946b4561e162596d0bca9a9938d0126f45f0cb2fcc2c8998d02d03554f404e9ca98285779c4d57c305ad443a1ea8b7822cf510d88091a621539660963e1bca0c2876a9d3934160964cf538534f2401575d1f2163f3aaf522b9c8b2d4a335a149ce69aae42cf5385e31ad92ab95c04f12684e9426260b502113321bd6b93a03e31218da232ca6ea80f56f5f844932a2cd364f0c36664cf17a75e211eaf0031da74d0b8448492cf930deb90cac30b12c7681713ceca694aeac86f9f2c590c20402ec9f0ef2f4bc8133e3248e3b7c6037c88c699b3⟩
def b336:PLift (Impossible (0x2000100a100200000000000000000000000,0x808aa20240000000000000000000000000)):=⟨k 9 7 13 0x186b11733476e14c471ac4f67559244f6027354282e69890678e15a1d137f5be7b135c85755dd355bbd27dcae6470574f9284f734389b9767cf824170f4bc4f9c1274800fe5fcd123ed1e00df681372118b18bb9a144c8498835898555675349c93712f16cb5334f1e17a301b275a6287266035d982daad2d7224b24262643⟩
def b337:PLift (Impossible (0x20001002100200000000000000000000000,0x808aa28240000000000000000000000000)):=⟨k 9 8 16 0x810920019a839b04c202e7365c9d2e05b96f361355e5c132b54d197c60d9fe5d4d7282f4b06c8082be1f64168168bd58849a34c9d2d970b30c4405a8424138b20a684cc4b041bd9165801615e8cd30c5e092c80f7cadfd59d0c8966982d07265e270fb207ad39a78f1a3f96aa642cc1208104f62c13a3d49d053299252d372c466cd26e902b13352660b652cdd6689c24e5324d826625e6dbdba484dcb5225e8c150bb932448259b369bf9aade689712d7869060d3fca093ad2536362427cbc5d8946036cec514f8643⟩
def b338:PLift (Impossible (0x201002100200000000000000000000000,0x2808aa20240000000000000000000000000)):=⟨k 9 7 13 0x45ca63fd58a0957a2c812f4b04e9390258b21b8041bde40bd3fa4094088e5e4d44e0c88c58563b641f3cfcdd568248e591672302c76e9d06a0df1c8cc8035c8b142ac539179aa6ca17e8d55098138cbd0001076d0c585cd68d980d94cd04b31b57856e3592cb5e9a52ab64897a5f2d0abd922590fd40ff503cb98ab274889e3019cd5ae15799181304096b367c3⟩
def b339:PLift (Impossible (0x2001002100200000000000000000000000,0x2828aa20240000000000000000000000000)):=⟨k 9 7 11 0x1573853f3f3c395ae02b168b0b8755c242fc2d2a4e902e1604c4b04e9c29c12a53f3226a3709126415b2fe6880665c3a1aa74ff5218ae244bd1b8d62ec79530b838f55c70c481fa30af068374f12d3cb3⟩
def b340:PLift (Impossible (0x80001002100200000000000000000000000,0x2a28aa20240000000000000000000000000)):=⟨k 9 8 17 0x3240880ad578b0e174a424625ba587e7c7e56ba443c196749479fab12279d32262bf9260972cf1604913ce8e99b3c5b815367c531ce994d46564f16b5f946534db2fcb5c06cfc6096bf28e8642cda6894b0867cf168ed063f01205cb269e2d41bc0d9b8c4811f9f8c068538d264810972cf2c06cb18f12c5ba5964d9fac53864301e254ec0a82ca4d56a35b38580dd2cb215e0d46e1e0b582161e4ddc4133a1dbddd970787b2dd2ca92312c1700f2c7b84ccf129454c144b072df3826a3589440982659c2d4749727114cd9a25c91334c822e9e5412cd92cc46b9f11969b550cb35e696350856b912c0bc5a9803379bd99a69635aae3a2db6a109157e0150b280f1e16fce327c36efb6470c8743⟩
def b341:PLift (Impossible (0x1002100200000000000000000000000,0xaa28aa20240000000000000000000000000)):=⟨k 9 4 7 0x4240be1d6b96d9c244808031515d29a743⟩
def b342:PLift (Impossible (0x28000402100200000000000000000000000,0xba20240000000000000000000000000)):=⟨k 9 8 14 0x3913bd076a29b2a92358b11a73d4e14e5384df09069349be10d6ca159a44e6cee98e692248099ee4f88b586359a6cba57318ec5dc02139b372cd612e3cdb8b449067ce21af12db5c684366a36db6726eeacdd095582cd3c4f96a6a98684f36c6e375c2609350b0af72a073e4f0c3b035e2d4c2c4b50b776342b09c9e4dc2310f7a4c4cd36f92f74749a168381baa16a8102d12012536a164f9c250b627e972ea4248968594d7361a84908d9a4d125ee8112c79910b26643⟩
def b343:PLift (Impossible (0x8800402100200000000000000000000000,0x2000ba20240000000000000000000000000)):=⟨k 9 7 10 0xd9938d346d1eb9be616295248d068d3aafd2bdc6b9aaf791916b9a591d2d174a34c06f82bd061644e1be42a38cb02a437cdb6a8e8b86f85451858e47ba291e0be361964afaaf2e466cc06aa58211560b443405a22a60b44a321d2a1f8b0c6b5ca17708a42841cb3⟩
def b344:PLift (Impossible (0x8000402100200000000000000000000000,0x2080ba20240000000000000000000000000)):=⟨k 9 8 13 0x1f6ced829668b7b314adddcf08cc1a6f922960dee189aa628fb6b775b613e5171471a2d378cd17140084ef27c5aef27c4ae13238d71e5db73e48cd9c26dd94a9393ce9b8e4d853f9e4531da8b5996ccf69f391a3044427ae4898d30acd287cb7238d4af111c68ab352a421c9130ae5444108d1eec1096be4c8cd995347ca12ccc084401a17b1111ae8bc6a89d0b89ac4f084bcc17cb9da2782f2d4f8d866cf0b⟩
def b345:PLift (Impossible (0x200402100200000000000000000000000,0x800ba20240000000000000000000000000)):=⟨k 9 8 12 0x5a442265ac534aade91741646f45d1e960a024581a2ac4b84e91522b964301ab9ebd4b2f2ca1e4079a0dd5aa7a006f5b8ff2c269e6b82a6242db6bd1cdc264484a511ae31e74ac5d8ed335de6c27c719163b4068131dae3d2f2f2b5cb50415e235c723818e74165cb80350f9250097269b5cbb3c1ae573a46e1f1eba5f3c09d56399ab2d201b678308f8261d2f9644e97cf8211a77da23c98b29ee6db5de28378276972c8b12c2b⟩
def b346:PLift (Impossible (0x800402100200000000000000000000000,0x820ba20240000000000000000000000000)):=⟨k 9 8 15 0x6c82e5013357acd6599a913e52a14f9dabb9be4b9867ce44e93499ee83c50a8bcf3b9f2b972e66ae1c828f9d24899174a81c31f4ae1000c46bd0b390a35274ae1e6953811a8301b6d5495ee1060c1681322a5412ccd5ebcaf96f26ce58f435f2f3705a04de9cf69419abd213b19674bb90e948f786580e7cbc1d2f9e6ccb259c1a929272c0eb22615a562aea83707b45815c2178d58750a027559aa1f6116c387add50ee08b5e60a178016524aac79b5466ccd7546b3591ea8b3b7e95e0396623⟩
def b347:PLift (Impossible (0x402100200000000000000000000000,0x8a0ba20240000000000000000000000000)):=⟨k 9 8 13 0x1b349c0635d243d520e31536614034ac5542d2e7c6243738500d49fab121f63546b04b1e0560862ae5a291228973439a3c163966cfd459ab5422018a931895422b1b8df6c174e1cd0248ba6c7c204b575d96099168b5cb0ac47691223ed315c46bd2930488d8fb5eb9116158ed0261edc63c17c98057890180d63893c82f4acd9c17aa4357c6078252e2b97851f1972a0b39a034af1227eaf1721a6953f5b66cac4001214e246f5b4d0258048162cc47a3⟩
def b348:PLift (Impossible (0x8400a100200000000000000000000000,0xbe20240000000000000000000000000)):=⟨k 9 5 6 0x35af46b4d6e978e1665e2c52c7f98184f403⟩
def b349:PLift (Impossible (0x2000400a100200000000000000000000000,0x8be20240000000000000000000000000)):=⟨k 9 7 10 0x6a45dd25ccf98cd30c46e240b2e1f18057b9d1097732d325c42c79a64b9f9406582c120e9415b170b2b0b2e69d2c4aa3c2e719a07cd821649413419619970b9ed699379f0f4a93f1c8f124f8526cbe59912893c80ac879ee68603⟩
def b350:PLift (Impossible (0x400a100200000000000000000000000,0x2008be20240000000000000000000000000)):=⟨k 9 8 14 0x1096dac7ad29170cba566f7ca3f36dab3335a45d5413b1e261323bf0999b6d222cb173aaae09856cb5968f31c9adb1579141332603b1e8ad2dcbca25279e86db60bd91a83cf1a38f0c9b67d2043dc3343aa6a411d8f6829032a5cd409a9d6ee1651e65cc8b919e472cb48af9030add69f7b63a8119685ec4b05cec9031e749820ae970ec7a443982703019adb9fff246d4683db12a09d7f54f0114d8b15c2f892a827293e2925316cb6abe6db7dfc2e70391a8d564f032baac9c16064cd520701b4780d3aec720ab01a4b57914138cc82a7ab3dd8b6260360e194ae0bc5006a70b29c627230ac769642ba5b3fc8078a65a109617a3⟩
def b351:PLift (Impossible (0xa04002100200000000000000000000000,0xbe28240000000000000000000000000)):=⟨k 9 7 13 0xb57a3735785ad531e6736abedb781121399c8db3b022010f3027d379bbd0c8dc86c1126f8ab2a542057002c79e8c9587962de24564ac20bba58116ea43e66db496df38aa7c3542f1a22c3267a131e65ce3257d2d5056b90bcb9b17199cc27f26a10b5bccb665c2bf11bf4a4960aaa82b844e0b62888b7521b8c578723⟩
def b352:PLift (Impossible (0x204002100200000000000000000000000,0x80be28240000000000000000000000000)):=⟨k 9 8 14 0xfc89feb6012c5c10ab1ce5775267eb948560abf584c1e44f4dd529bab128f4be1ee4088ac72e28e49718b42d5244d454952176b6815eb4e1e391aa66ff065aa68e6432019b3c668d304c79583d694765b4dc56973958d3d32af9244121a60acbb1b9919588d6b4c39a02c95841fe4c7c274b87e96045a531cea9148c0959cbdf295c8d188c2b65950bf87122b1ca57100455ccc76a80201ca94eba22049cf96b71089455b1775c309576b45d2486bd6f90bcc8d988dc7aa047c6ce9c0e841e4172ac56a1fe2c0246b2bd8bd542e55a5a0dd0eae37ad734b23c7a94e31f20a90bf4a832e96d3a5d8f8643⟩
def b353:PLift (Impossible (0x1804002100200000000000000000000000,0x20be28240000000000000000000000000)):=⟨k 9 7 12 0x18b508f4cedf1e2cdc894e3962f04c2baad8ed259a1290fc8b9ae4bbe8f726482ea5ee48bcad947364cbbbe4a6d3781173dcad63cd947bfa5c0f31476e17040aec9c2440252c76a8e16b54d6bbe7b92bdb6d57adc5c41b6d2e0562ae391a5780db015c65abc10870c46cdee3be6cb7085de95036d0aea9a8f15c973b615fc0d357856e2df6cb4bba1c2adfa5c7191723⟩
def b354:PLift (Impossible (0x1004002100200000000000000000000000,0xa0be28240000000000000000000000000)):=⟨k 9 7 12 0x18b716a1351a7fa90c8bf244158e4838f54b8fb6463cdc99600d9b2d50cb54057f9e1dad2ef271e3a80f810c55c6f5b4dc539899135857888d609cd9681d96c8e599455da9b1c516a5d2e1388bc1214e24794eb17cd0f311a0d2af5e1d280b06ce94045581a12f13340358615817eb85fd4a9f0c4c9d4079504ec7a847ac87a3⟩
def b355:PLift (Impossible (0xc4002100200000000000000000000000,0x120be28240000000000000000000000000)):=⟨k 9 6 10 0x28d80f439d15bd7a612299cd8a1cdbe6a37daf58576b4d9a454817dd56ce64a73332d32cc0228b4c532204a82a715c351ae973f3cff3a5a66934d9a5591a2ae29d4d7ad8b⟩
def b356:PLift (Impossible (0x44002100200000000000000000000000,0x128be28240000000000000000000000000)):=⟨k 9 8 15 0x959109504585e096eec7ca856646cc72e365b27820513e4e4344c8fdb7414c135045856f991496214e4e1062dd48e45b8debf9b556145ed1a7a219b1d6d243364d3f5c2f8440d855c650b2b53a5eac455c574a6cb18974a85eb75cf6a113172a5c532212ea322d2c8c79a2d9fe4c344be52b659db65e16cb40a46a30ad5254a567f57bcd9aceb351bacc26cb1e60b6ce6cc212dd61ba2d96c371e8c76e8d027a3d205ebdcc9b27d07cce6816c5acff99ed75ac5867b9cedb1a6d9a521f3021e6eb37c53a81302a8db64aac010176582dd5ced92ae4724d128971b2f26cb0add506c3ace54d7acd93d6b384c09957c99083f53dbe702764220ad4703⟩
def b357:PLift (Impossible (0x4003100200000000000000000000000,0x124be28240000000000000000000000000)):=⟨k 9 7 12 0x1aa4417d290cc6a8b504e23cc8b422821bd6cb5e809c4b931b2c2b51e8c468907b9f172644411a69b026f93adc656bf485fe9da6910b1ab2e95c82415a2442f569bfa5c087c32fd235cd70985a17facf741a8f66e91f3223e7802a332157e381da4086422b4a57e7fb917037daf4647901a8eeb⟩
def b358:PLift (Impossible (0x4002100200000000000000000000000,0x124be29240000000000000000000000000)):=⟨k 9 7 13 0x525d2f4c85acb072e37512cd84ac02b2521a9709739b3558f420edd1ea91615c1663543ae538d5b195c321bd61961e429356135c2d5996b92bd8f44a1c16956e0b9ae749028cf915fa5821ca86b6cb2d419a811c3d7630cc541eb95cc57e96165fa4c98794d65cc4681341b05e094b0ae070bd39367cd40d452d021f1aa2bd580556369b84a032d50332eeb⟩
def b359:PLift (Impossible (0x8080102100200000000000000000000000,0xfe20240000000000000000000000000)):=⟨k 9 6 10 0x1a680d1a2a29e9b38a75bd06211b83b4d9a2d505634d1508935c6c7a27ce4f95331a1b362639d51ad16689c3666b4af4e557858258faad5724e0d63b4f8000805e46cdeb⟩
def b360:PLift (Impossible (0x80102100200000000000000000000000,0x800fe20240000000000000000000000000)):=⟨k 9 8 14 0x7481eb2d4c4bd7749f332df680df9c6d6a74813bc85191f3fc9e42989a445fe5ea2980d498ed32010f2a1eac67945aa372ed40adf2f46bed301c9c5679c2661d211e5435665a8d8a3df1b546a3489b91402603ecd31a6bf3f854ec7b6f999d6d3dae5b4d2a7f96677ccf38445b6daa290e6ef3518b3119add3cd89b616a0161582e909272f4daf253e60a246bc46d424b500986449e464058b37da443587850e5d3859533634dd2e180e860895524daa62ec5fa45bf658b49aa007a5baad69fc30c8de0c42f4d8c031fc0ab6516f3910033662b4f86401a804158d3⟩
def b361:PLift (Impossible (0x200102100200000000000000000000000,0x8fe20240000000000000000000000000)):=⟨k 9 8 14 0x18b44a09197ae13a4083a589645baba9332a0574c5664c2558507ab1e97095a4521436312f863949a5384b04f0e327c7a39e0b6a89843d4b9e25bd6631dad47c5c9f0435724898667626c91235301035ce5a81691e092f0608eac07c99a3d71139a1aa2301a17b950193e6a9d9b04221ac0be4b5e0534c332cd9b2cad5ef5865142e2a59faa950c940f3e2508367034dac7029583fc8431cd99a58e0b5801625864050c2b⟩
def b362:PLift (Impossible (0x800102100200000000000000000000000,0x28fe20240000000000000000000000000)):=⟨k 9 8 14 0xd4f807b2425ceb2020b724582d6cb4c01719f20511ba9d513abc58bda9f25a8c3028512ec216c5dee3308f047194acc586e56c9faf0eab026eac1cef933c299f612b7511a0e16d10b8056086834c394d100d6b911f91aeada9b98a5a32ec26d618a9802d799acf257aa89d64c8b992b0c0ac556f5a2b5f897a03c096a7ced247c49160331b25526592893e4b0d2b7c8b1e94557bcade02a36f94ae08466cfd295198cc8c0becb57e98c81719aaee1abb2719616a05b523260922cdab0269b6c84a3c4ad4ba1d2a9140a4af6268d1109a4035f24af13a166b347c1115cb3⟩
def b363:PLift (Impossible (0x10102100200000000000000000000000,0xa8fe20240000000000000000000000000)):=⟨k 9 6 11 0x136bc7894b0d905c3878570024a9f3af1201328288e09866ce93c38b24b2c53870b12cc76a07902c50d93608f54480904aeacc9f294c36a420598deb⟩
def b364:PLift (Impossible (0x40102100200000000000000000000000,0xa9fe20240000000000000000000000000)):=⟨k 9 8 12 0x10975fe714848225917091e0b1cf3670c5f7fd20c780c92e7dbf628c5d8dc60b45cd6c53ed42cc98b3e7a992130df9d658e4a7cc1628c8124415b1705b6494d9cab9e6df52c7d9e2a3235b8deb518e6a98ba2b10a9ea9971e040cd0c482b04684f7cd5785cae2628e5c10ed6e2500c76c574a0266ce5432d5144af46e25716e5a29091c8d1cb72420ee67358bb1235460304832c28aca130c09bd663⟩
def b365:PLift (Impossible (0x102100200000000000000000000000,0xadfe20240000000000000000000000000)):=⟨k 9 7 13 0x3904f131639d2e192d823f1c94d9ae7a9c697b6549c8d71196a51c322a18e6884a97c50978879b16c9322e6f940c7e928cf8fcdeb95a3b628f7a936cbf02894d9a574b6aa325e38174382c54891695ec595073270ad16b1ec4c73478e6474c823660936617e9b045c4d4d5f2fd28008d69318b21bd663⟩
def b366:PLift (Impossible (0x1810002100200000000000000000000000,0xff20240000000000000000000000000)):=⟨k 9 7 13 0x3b5c919eef648cbd3aaf51987198ca93a8c24c76b93268f730c33e7e99ae8b57d1465c9f8c147823f4d54f086658eda4c3c3a1a0e69b1f06951b84cf31c384b9816a35e8a04f1982642ab8e4870df2a37b9d46c724108b9e56f91155fc7bbe34599290448dd485d62d1615566cbe60b45852c7a31b53⟩
def b367:PLift (Impossible (0x810002100200000000000000000000000,0x100ff20240000000000000000000000000)):=⟨k 9 8 14 0x3e69244ee916599cd4293e14e587ae12f3027e964e1016d44dac33664b479af908a470e1644df38c221628d21b5259b293772213d663dc9d19ec2d40f3e5a8135e7e9eaacf530d96c850621f03cccb22774fcc7682d22656c96005daa240979910cbc5ad4c69b6dbbdf2f574436cb6e36cb1cb6d56f7dbf4af400b44639660ac0d9eab32ebaa6eb54fdc2db6761dcaadd6f718582db67aadebd495e37c5312598205de8568b3366db6eba8d8e64286e6ed961b079c1623b4927a979925a92cfd26575a93⟩
def b368:PLift (Impossible (0x90002100200000000000000000000000,0x80ff20240000000000000000000000000)):=⟨k 9 7 12 0x1ede3d4d13bd634554a3e2a8d00bd57ae7c1c82df32a753543d6230ad46dcd13813d67ce0147b428abf0be665c2f5f78043e5abd256347e6a81e1455db3610b88f588e2b251aec9324ae46df0abb948d51e248b118b3c4953546fa9b55bd7d92a0b1cb8d1f294a5be50b36663⟩
def b369:PLift (Impossible (0x1000a100200000000000000000000000,0x88ff20240000000000000000000000000)):=⟨k 9 6 11 0x14913a530b532f8f8ca511351bc2876a45da81285a91e2b74b26113878b750a12d46fb6889844a9ca10f8efb48f2054c46e1663⟩
def b370:PLift (Impossible (0x8010002100200000000000000000000000,0x88ff28240000000000000000000000000)):=⟨k 9 8 14 0x169bc8d0127c165b30bcdacc22f439225f170f550eca1953a72a98960d813c4fc574deb2668b42fb485610aee106e05088ed54b4e65b5898455c3e1c71e8baaf53858941b82db8407ead29c0cc2bb5c20abfdea588156bba4e1396a3785164596dbcdb30b1cd552e1e25d2cb32a69b6c9c9d49b419b278a7365d425b97a90a4e60abde5824a37ac6b0596fc5b3406d0c4b88ab7cd0e245acb2cf29be78a8157c385a04c405a4cc122fb4dbe4cb2c426556f590e54780487a8f9824fb83764a576adc61d07da7dc58dc611b6369f3e0dcba63cc0b649f7b5f4bd5bec2ad8d4f13e7eac5867347981739b55b201024f981012caccd2b1e396c902351294b2da4781078eac1d4799240b0a2a6093e62b7c210b3152a02509cb8a331eb119b3⟩
def b371:PLift (Impossible (0x10002100200000000000000000000000,0x888ff28240000000000000000000000000)):=⟨k 9 8 14 0x2ae293492a6458aea80d5205b5054cba3e2d527c395050bc008cd9d6458c901b2579432b3da8579cac267b509faa0dd5084b7513dcb21bab2897c42704a5742f2779641825a1292908b0ac544f14b7d491a518246faa1072d552909eed52521ed72cf6c132045b8c1328a9c85720825e0c8d2f521d0c97a949f0dd4299203163aba89e4780fb22cc46881e866cdeb6501a42791fab55dc8122c83dee354d5e443912d96c625590e13211ac0a8816ef72a0a982d3ecc8e957b912aac7a5f0fb3390222c1699301203cab8615b2b28563c1608dc8b1b8f46481e44e180cd98d3⟩
def b372:PLift (Impossible (0x80002100200000000000000000000000,0x1ff20240000000000000000000000000)):=⟨k 9 8 11 0x3ed621cd2a7a509b9eb133a81fe41285f9e2715804c8b3fcb1661eb05d2a8fb0a02585cada12b5492f95b85436a769b0612f857eea47cd865b4c4295a8de0a77270e1fa4fcccbfcc28d0abfcfe5ebfc8b7c2df9b564a0017bcc634eaf569262562ba07ce932a6cf49d385bd335ac7054536d55419e030b2500dcca9ca96d426ca5393e672b84dc4262ce6a518fa6cae128c06f588f8b⟩
def b373:PLift (Impossible (0xa100200000000000000000000000,0x9ff20240000000000000000000000000)):=⟨k 9 8 14 0x482d12c2fd36c7a0572a0b44b0b6db471291953e9bac603c6601353ea15e1096c5d6d90aa4454ce6c518b4caf30b31d274a15bba57e64654e0b05c2fecba5244f1e117ea15a3ace274bc6847350a15d9b130a99d1395abcb3a4dd325e82f3c485e258178c5190f0b2a404c566b43919ad005b26e4633e66b61ba5388bd33540374b91851a91f5463619edc3db83dcd4ab66baccd50a49d650987d37583c15a84e7b0f8bc4b862e9c35429260ac35e6590be93a515bad0127a6cdc42c4b62deb6560cc262a5ab35a75a90d6480bdcc081586b903d8556f58e5d40b82bd724c1586bcdd3340529651e7a375b7ff7008f964e1f3c5053a6c604e8703⟩
def b374:PLift (Impossible (0x2100200000000000000000000000,0x9ff28240000000000000000000000000)):=⟨k 9 8 13 0x14698f73f546f21d920a18b84b0a4fb32a98a48b71cae28d38d8f751ee2b5298b72cd9867cac9094e7cb0158e42f84498fb4916e306132cd9c162a391e007bdc609b31a7e98c9f7b4e1316e5cd21397e2d1af086855c24a8864a946cf12c463cd9eb593e62a34c5bd6e385c803d50b01b87e96258f65b232dc55e57ea7dca913858d625d2b156681f35ca128cc82bd1ca9f1e9c91db14db9baa15b0f8dc0ac06aa46b2da558542a189b1673528abd42b3615369aaa7cc56858fb273479b16db478e7ca6e28d92aa9cec86faa15a8361bd663⟩
def b375:PLift (Impossible (0x20080008110200000000000000000000000,0x2a22240000000000000000000000000)):=⟨k 9 7 12 0x214e09feb95e1b94f7d729cf206b3539a0c156ec7eb7da2124e172e7952c1691f58625c2d591f7eb4559acd63bb3aac87b7cabc92bc9e7a36afa660351322cfa73be15301ae99e68305126a927b5a58ed4c8fed8e8f9e8b0dc982d61a4d58221288f2ab4c14638d3885a6526af349a85e94904b6264b77bb0021f095c82097205a5543345cb892b1092b15aa71873⟩
def b376:PLift (Impossible (0x20080008100600000000000000000000000,0x2a22250000000000000000000000000)):=⟨k 9 7 14 0x215aed356b8cd7667582d42faf2a6cc28b5e49e24eabbc90186c259281e89a69943e06d966b6699ad3ad9324c878ab415626259ad81be189d59ad12f19acc8d6e5187558ac9feb2b91f740530b84c881a0ef6b12486b4c75399a4bb79b3dd064b394a92f193cc80baaf4b⟩
def b377:PLift (Impossible (0x20080008100210000000000000000000000,0x2a22250400000000000000000000000)):=⟨k 9 7 12 0x4749d55c03cae1e96a33eae55261fd64b4146fd5f2b0df6b1eddef295b8d918cdc2de69d20128188d0b3db8700037ef4660a1c79b8588fc6bb558f910eceaf25b34c4bb04271a75a04c80d427b5df30cd76a561cccb⟩
def b378:PLift (Impossible (0x20080008180200000000000000000000000,0x2a22250410000000000000000000000)):=⟨k 9 6 9 0x3dbe05b9814e0dbf9487e348317f5e3e789313a444b56756033dabcf2126277acdaad8665a2d45ac3323ee1b5860e13211986d20744b53980cf6b0c3804678d0b⟩
def b379:PLift (Impossible (0x20080008100280000000000000000000000,0x2a222d0410000000000000000000000)):=⟨k 9 8 13 0x19259f212757d62b43be95935704499edeaeb982bc0efa42900089624c172e880127a4f2f954acb3da51d4acf6ed376756c4e56525db14ca976f79caa90f9882eed961d16870ab0905046e4cb2290183d260a4d1189305092014afab42c16f5e24f9b44764318b94f426bb36227342e16a10d6953d2d9409aaf9427b4df269f8670bf49587349a8332f94f80138f993c03118fa8663350ffa64a120ca7a409f0d9c8c1067e3⟩
def b380:PLift (Impossible (0x20080008100200000000000000000000000,0x2a222d0490000000000000000000000)):=⟨k 9 7 15 0x18993cca522c660349b7261b4d67349ff42c3ade64d80381a14b2dc68705803e8caabc4997f135cfc624cb66675de407d296f9f669309a9200698fe97203c1a4dcaec4d20e1670b93ef2200625a329e63121213cc6e78b8ac5e1665b25bba378aea1f688c07534d955f5dad320b39482b7331f2b1792664eb59b55a26555a5c8e13380c532c1165e4c20ec90b4af8b⟩
def b381:PLift (Impossible (0x2000080008100220000000000000000000000,0x20002a22240000000000000000000000000)):=⟨k 9 7 14 0x141046f117a368d8143ae126cda19a55f2e97e3c5fc89653e5f39d193e5d21201b901699362d73c89647dd1002855dedc6696d5e672879da32799a58180fe6811a929d2b115029b8d111a0599772fcc001a5146b105341e6568b961e10939b4d5aeec3ae14f3f588df19568a0e6b⟩
def b382:PLift (Impossible (0x2000080008120200000000000000000000000,0x20002a22240020000000000000000000000)):=⟨k 9 7 14 0x644b4f0d5679eafacda04b0aaf32b4e4982f11e62b4e78c5ed5a5c2d5e10773488b225a32bf49d3e10643b958bccbc31eaf12c5ab8b4b81abcaa3ce936bd14a8ac020f1980d01b158e606b2ab438d86d5356c4ee6e881b419aaceb⟩
def b383:PLift (Impossible (0x2000080008100200800000000000000000000,0x20002a22260020000000000000000000000)):=⟨k 9 7 14 0x56dadbca84ee771b693212911e2b18301a87dac65cee16a1f1429278cca77b6f86472aa62784dd6291bbc2ab5b935605ca7cf18edc0e9123e74ccc6a6df1833e20f6ab769350632e7f336b7683648c4d8b75f195d8924daf4a573200be20e07cbca24d133ef344c9b2f1603da23be6d35a905bc6bd084948e5a38029953⟩
def b384:PLift (Impossible (0x2000080008900200000000000000000000000,0x20002a22260020800000000000000000000)):=⟨k 9 6 11 0x2e6f2718ecf121cf75a59d7364c392c27963aad86f8b3f0ee4c4972d1ab74a1760ab652161c8a44c91d0b34d31098c6ad89aac921001dea1375626331da2a3bb6268c77ac4daceb⟩
def b385:PLift (Impossible (0x2000880008100200000000000000000000000,0x20002a22a60020800000000000000000000)):=⟨k 9 7 12 0x51b57838deaa488349b24aa3a766fb60ae7e0ad55bbfa43ca4056ff46eb24e537c2a655bad569cc6992f854f76f91134888a624de883c50a49925e887c6794c120128899775adc01e8d552b992f854fc6c93c5b1b5b13⟩
def b386:PLift (Impossible (0x2000080008100200000000000000000000000,0x20802a22a60020800000000000000000000)):=⟨k 9 8 13 0x451887e0554af5c322931205526d7a37460a258029aad469cd4c0af6b779d7f6f9e9cab21ed83a94a502885e1685107d352b7814a6773bf4a1ee6c93c512a67a2b766a5bf4e10e9e153553db79127bcfd22c2a193ada849200d5583e4a9d65aac2139225351ae5a8d0a6c4d8b75621d11f649e3314affa20cd64955ca8042fbb699e308faec927ab48bba66bf5cc6d5395d04be6af04a4995189d6d2a3b321ccdb1334862ac5c4b41aedceb41b37c81f1f1156c59ad5226d76ec5d0bdafeb⟩
def b387:PLift (Impossible (0x200000080008100220000000000000000000000,0x2020002a22240000000000000000000000000)):=⟨k 9 5 8 0x63636a524bfcb178003ddad4074a3166a47c0dafacb201c9a9c2031838bf59a98e6b⟩
def b388:PLift (Impossible (0x2000000a0008100200000000000000000000000,0x2020002a22240020000000000000000000000)):=⟨k 9 7 11 0x3a92f7c6441c7512eab40679ca61b4ab41e24104d3052a0e090258557c95a0640419e73253b36027e982b53b3b1cf391ac501d509f8d365510a67137c39ea8803e75a0258f6b626e35c4f268e97263d56e349418a790c39c24d30341e3384d51b2ec1cd540c7de336cd53b1a68eee99b4d95aa1b2055684e124442020ceb⟩
def b389:PLift (Impossible (0x200000880008100200000000000000000000000,0x2020022a22240020000000000000000000000)):=⟨k 9 7 11 0x18d9a8be49069ae33e980eb3a89933e2294f9b98d92d19ee746be31980ec6cb14eb441974a496991ced68401b1304e3725a2107d376bcce2a0c8b148a6c97fbb7c4454dd5d7199d74d627a3be6e9b02b4499a967dc80351ba2f9a5146e813f8f23a9ad8b⟩
def b390:PLift (Impossible (0x200000080008100200000000000000000000000,0x2020822a22240020000000000000000000000)):=⟨k 9 8 16 0xc6c2bd3853e7a3648c04d31a63be69784f94f9ca7cd2d9255b658bd801bab503822f683690f4b45f332effa55a573fb04b447e44b426ae274ba57ce2bd1b55f6b4497aa196ac39f043737488a8fb050b5b80618ca9fa44254aad70cf4a5432f865a648f2ab56392d32ddd96b8a3586b5a5030c66cd26d87027f13435713ccea94eac1b31525c80d5c4f39ca1c49c3b31992f89242206c3ac39ba82539a4d2a20b13cd46d67c073c67a5b6449b23bb1586e9c71a3948939ca98294426c4d8b⟩
def b391:PLift (Impossible (0x80008100220000000000000000000000,0x202020002a22240000000000000000000000000)):=⟨k 9 8 13 0x110065240f135a03e248c98b353198d35bbdda6ad7625b335aac35ad55bb363d3800319acb35c4c948fda362d374b1316633788c45a497f93618d47e9108c3531a1462ccb94a51d214d19ac59b28cd6ae4b94b901fd94a357ca226bccb8cc654c3254722546350cba53a50013a7c4d7f4d8bd53bda90011ab5e05f4c14a0defc6cd103cd1bc75cd64598d41a0379b35c0c1029adafeb⟩
def b392:PLift (Impossible (0x80008100200002000000000000000000,0x202020002a22240020000000000000000000000)):=⟨k 9 7 11 0x2f3a205f7cce8162d319b018b59b63d819b20b6c81e4858addc6b11c6d8e06a3d5b244065c095bd72dc6c970da550106458ac051fad40e7a83cfb74045b8deaf558c0cd884ee768b4fb804ab5b6b52b026c7be67329e6472c55474cfeb⟩
def b393:PLift (Impossible (0x80008100200000020000000000000000,0x202020002a22240020002000000000000000000)):=⟨k 9 8 16 0x6953e03658859024b3cad50f96be5b9b2b540cc9ba483825a4a05b8209cc96d8d09de7c7300888b75ac8b0a7ad627398d32ab63b5b241452277a6daadcc81024869cec213fca145e2c4cc96b5fa409a0294249c68a1194940ff9b2f13538e5be9023732510b5fa5c7158cd73b16aba24b1515424a2d6494a5538cc74ccf2d355902fbe11cb6b1cb97b3754267b53bd8dbc896a0050a9ca9b7ec85026d6e86633528b59535640fe6e95a8be48c157c22b055a8d9d3351acd80843db4d908e201533c80d56fa46c81d927dfb394ca6cf1445982a773b59ad98be48c1533653382e13eb45649ed2108bf5a0497ad40519a5c21201531553b93156e51b042aa36e7aab5a12120484d50a9b8c558f1551a574cfeb⟩
def b394:PLift (Impossible (0x80008100200000000000000000000000,0x202020002a22240020002020000000000000000)):=⟨k 9 8 13 0x1e59ba8acc91533ce10d9599ade153e26a355b9b169924abf24d9d8e72ea84e015762f338c23e82bb3b1d2a0c8f3523d467b4c88f362de8406402a66a47950f2e009b17f5e6d361a436e97122b92fcb4d21a4b598ca9fa4416e5a7122f9200acf96830abb16034abba78903862feb04c5f246308c4698a34c9660abe97e98be55a9c1960159826cc5668a35caabecd5e4039a0faf19d33⟩
def b395:PLift (Impossible (0x20020008100280000000000000000000000,0x82a22240000000000000000000000000)):=⟨k 9 8 13 0x3d69df99c2f83bdda07e02eecaa2cbb82933177401e2dd009eaa97c4dc69df8a4ce72fb5c7ece72839cc9372f1438190e2002ea6b53872f143837f32200278a1c7392b73e2f56d6b764ad4dcdd3959ab5e0cd4ba67d995c277426e1343693efd9a27b27cc0a4a49f670883cdacbc3a672a47d4de1ed705f8d43c4b28cb68f459d68e26ecb7411b4849935e493ecdd09bb17d4c9371a4c3ae9982dcda45c2ab926d77b50723⟩
def b396:PLift (Impossible (0x20008008100280000000000000000000000,0xa2a22240000000000000000000000000)):=⟨k 9 6 9 0x9cb738ba8d7192c50b38b44f917fe69ba032c58a586d04e0ea6270e989e8c97d3958b23325c17b9920217eb2fd36276b0b4088ba6eca84d950854dd9b2c93240a79e9723⟩
def b397:PLift (Impossible (0x20004008100280000000000000000000000,0xaaa22240000000000000000000000000)):=⟨k 9 7 11 0xb99acbc95c64ae7027b943ccb8b74cd0332ff4a254665a9783d7cb1e835465ce275bdca064640884d9980f46b12d1540e1cd12396201b1319ea2569f118994f46295501dab16aa3c005cfc6f31d29cd021e65e0f99677b9700f25e2d5c325cf1d2e181723⟩
def b398:PLift (Impossible (0x20000108100280000000000000000000000,0xaea22240000000000000000000000000)):=⟨k 9 6 14 0x7cc9d98818f252e7ebb5929f306098bc521664f86588d1a6dd43c3e3539fcc41a9cdd28303b2492d581344f8044a82e4b⟩
def b399:PLift (Impossible (0x20001008100280000000000000000000000,0xaeb22240000000000000000000000000)):=⟨k 9 8 14 0x4b57321212409cab27850ed862d6db8138cb575326d9982e6c92e70302246058244febb48ad55abd1e2a71687358b305941a75b4e18096a066d344939f13dcd0b2add4d819cb6936c352f067b3e9bc4be2d109b333dadc2aeaf00941b90ce16a730db4019e8d53646dfb27de4955aaaf3d4c9342012e4603b5c268ba0775e095f7ec9ed28f99109ce72b46c4dc6c31389594b4ff285d96e1304b97a9d2e1c8e0b⟩
def b400:PLift (Impossible (0x20000008100280000000000000000000000,0xafb22240000000000000000000000000)):=⟨k 9 8 16 0x2562fca39ad4e12330f95244e8ed646d9027a80fd78297eba39e7dcdb3c588136cb300779919aaf038c43668c94486b5a9c336894dcca35ae3b591d1339a6c039577583ce2ccb6c58ade1499a8d438b9a4d9d7af0f59aadf135e5a42440496a0731e6b98bd89e32a49a260fb6227874324af04b02d540ea5c32fb566f4c826e66b4e838e399b049580d76e0ac4e47b5cac5e64b9cacc1647951a8225084b919f3⟩
def b401:PLift (Impossible (0x20020008180200000000000000000000000,0x82a22240080000000000000000000000)):=⟨k 9 8 12 0xb5308472ece0e840a0bcdbc0d5cba67b9e084723ad06f1759a4bf72f07411d76699d57ecf563305f2e1209eb69997394a1752f2681137fa5fe8db4de096fb11a0484e4614de692feef3cd19ce59ad2620c1db0d26e24c5f521cc1253f9e20dd6ad28934e99ea586bb04898c4d048d9264c38f81abce125fc243b0e73c71b270a675b161b497e086d6252f0772b80072f00274ced60b8ca9312118ba0daad048f6b⟩
def b402:PLift (Impossible (0x20008008180200000000000000000000000,0xa2a22240080000000000000000000000)):=⟨k 9 7 13 0x128b2b2ccf94f81b554c9e3f2cae5701f0cb25461f22b44e28cc59973258ae6f5b5983cc59134ea2af9e8f72d564cbc4689d28f865aa883e457196ad1a5cc882ce0b8701f1a90f844351f22bbdadc42c23e110cb52c97c2102f83ac76b774a62c7a2216c4f524a832ee443502f29c2416df74dca8ecf1588b942cd4cbc5f1e1723⟩
def b403:PLift (Impossible (0x20000108180200000000000000000000000,0xaaa22240080000000000000000000000)):=⟨k 9 6 10 0x1d220c2a5afea0dab4c93441c62603cc8907317ab12356e7720352918379be5050342dd2f92afd118e2384440e2b⟩
def b404:PLift (Impossible (0x20000008180200000000000000000000000,0xaab22240080000000000000000000000)):=⟨k 9 8 15 0x188a72b0cda893f2f003c5f18e5381f2ab35a77f166586d5e62f9e246007aaf5e0324b09ac46a97958a5d327cc9114b167136884bf500fb320c6c4df304016ba24059385a26757b5669f359ad47585f091f8c52873a3503cd6ed67caad73c58a50e44d78034b343089eaa42cd866588dd3800dac429e8718944c04130daa5eb64a260b407a4f324426073861b74e45cd76bca699906226b167ce2b11be74170063946405cb98873880759b8419c423581732b42552e00ec982c641940067588d6085089f88cb00a5ecd11298262c43211ca78bd1fa4c3b1088bb562e4783⟩
def b405:PLift (Impossible (0xa0000008110200000000000000000000000,0x82a222c0080000000000000000000000)):=⟨k 9 6 9 0x2269df8b5bbe4f0caed4e9048e1314439d4140f160e6be47595db304d5e813688f075ed2432b507bbd20725b29f1bbe2c333591e2ea50795853⟩
def b406:PLift (Impossible (0x22000008110200000000000000000000000,0x80082a222c0080000000000000000000000)):=⟨k 9 7 11 0x142edc5db3b7eb2b4262a091dd306a6ce63e694f511db08bc56bd1e1c3a41b5a29dd0696eb4b84a3ccf9e9426094e524eb4123948b0f85ccae549479e51f1b9853c51211bc5ef9210703⟩
def b407:PLift (Impossible (0x20000008110200000000000000000000000,0x82082a222c0080000000000000000000000)):=⟨k 9 8 13 0x7488039713688026890edf2a49b4400e198cd4e629b6080a6567349bb1fa5b4634440d168534769c6932068b4299d6f993d287903a908d36910429e14eab6660de4025794270da2129a6d4bdb92592f7d6d33fad1fad489d2b84fdf95a0c530dc06e576c5cf892d292a233afd3acaad262b6253111f96a725a7372c330326a8d2274cdac4f988d0688da61f2e9fa48bb5dafeb87cf6a7892d129b5aa8ff234d827a9fe7c72a226b0a753546e97e9e0c5a53d3e7da88da925c0447855f478f12d3c9944d949b9510994d12aad4c59c4dcc29a73a9aca7c22d8929a9bae440b16235cd5f2584ddae062058d1345a243fb6e0533acc69e7698af6ef3cc9f17844124ac463962dafaeffbb981ba6a3e8b3374a164cd94469614d0723⟩
def b408:PLift (Impossible (0x20000018100200000000000000000000000,0x82a222d0080000000000000000000000)):=⟨k 9 8 14 0x9654064b4d3f3463c290cfacc03b7b161c944749320a7cac7ed05106ccc06a0850a0029aae1506232513a5355b8941fd6e5aed0a0063400513988d3e7de6340684d94c88ffbd17a0b029b73a48b04004ae0bc533d9406140e0c2987f2de42829a136e68c15a98bc2745170edf24d6b9674fb573cd33171b7868d39c3b444c51374675e2655589e12057961b2a77ea7a905b26260b24d69ca92b5173626149621b00b3ac4699fe2ab0a66b6a6e1789a2d6bfa77245b285362d4a10d99d7d34fbda973aafeb849beb31b2d2cb32a3df61b12d31fe803ad527c2e30aaf0723⟩
def b409:PLift (Impossible (0x20000008100600000000000000000000000,0x82a322d0080000000000000000000000)):=⟨k 9 8 13 0x7355a4075da1410a5f2889ce1d36c96793c9d680460319ad3505508d4b6678b548129824a122319ad5c8859e911a9689d5e58f22d4853362d347e89499a414d0605c8fd69bb10101d484fa93bea907d78a02afd292dcb04826195bb25a6dc035f4d56252305ac16b9d20861266c4aac4a4b09b20abfb993e53424794d54078344d5e8112b4ce8068293335c2e4614f46082cb231182fa4cbca0a60b7c790ef26e244b44c2ab41f5fe4d6d566a6b6ab123ac1321bc6481579e507a52392e0b⟩
def b410:PLift (Impossible (0x20000008100210000000000000000000000,0x82a322d0480000000000000000000000)):=⟨k 9 7 12 0x3d61d18562870cb13a64964614d33b9301523c1a26af73e47d6b9ca10793bf0ecbb42366609da3632ed5561b5069c72f14a6065a149dbeab1211c8d570e0b85cc16546a023d180d3354c13217990172a17f832abf6b2209d06d4da66837d9b2cf249d5e6c41b2725b0cd2aafdaf3283fad94c84688f7244467b9220b32b0a7b9326094e0b⟩
def b411:PLift (Impossible (0x20000008100200002000000000000000000,0x82a322d0490000000000000000000000)):=⟨k 9 7 12 0x1a90a6a43baf2a8d9f7ae49bed26d03dbed049799266120c5049311b97eb76ae9192e40e4f25b2550188c26853d4f0d427ec927d7058cd118176ae429e03adae42bfd602e66b42acb3cb57f269bf5e005a2301c8c36f9fca1343f581ea6041679363152519db32511d260f89daeab07ea4dcd8ec0e06d0ac29b33⟩
def b412:PLift (Impossible (0x20000008100200000000000000000000000,0x82a322d0490002000000000000000000)):=⟨k 9 8 13 0xfcd17e68bc764ab57397c33c764095e7804d970b44f145c8f521de8bc026cb82d699e5ab8b257808e13bde125cf860d104b53f20a6890027928ca90905382c9365e4c026b0442fb2c4bd1a7309bf44bad44afbeb4fb6931c94912f85135db64d76a976a2597a509ed54bebb51292dcb250a19a89817ccc0512eec81b68a4f1014a264b9414a5b33b51293c40528bf2d930dbe544a5e8eab1da44045da60b9f2977b268971f214a2764667191213c97d3969b788c433702d3b268d1227c014fa52c129525f96a173064a4cd20a7a9fae4683⟩
def b413:PLift (Impossible (0x2002000008900200000000000000000000000,0x20082a22240000000000000000000000000)):=⟨k 9 7 11 0x2a6dcee10451ad7a8d9ae0623408f98cf493ebddb28e4067ca67f9b9fc136b8da979f07854d6b65b8fae7b7bb39b4cfb254c29f65c69dec4aac666b40f2e1f099ba6d6c52a9827cba784a66e9abdd4ab2a7536af61b5563dafeb⟩
def b414:PLift (Impossible (0x2000008900200002000000000000000000,0x2020082a22240000000000000000000000000)):=⟨k 9 7 13 0xa8b42b1cf07a400189c9249e664942fd29415e65483de9224e3bd04649e3d0d2807491ee190a4ac59ad68d04a03a53f481c320788607c0ac5814ce681e7c24e32a99cd72e54c9bb6d85ce09ce7db932299a628f9aa74cfeb⟩
def b415:PLift (Impossible (0x2000008900200000000000000000000000,0x2020082a22240000002000000000000000000)):=⟨k 9 8 15 0x13b40e145af3b56b0854b180dc24001a14c32b5c8b8c91553fac94d36304c739aa7d64acb3415ce4c6c356fb19a6a9f5e33a6669ebd8795969091a52b8b349a43b89633258679d5735c2dd25db55aedc66d5aad13a51bb927ef4ae044d5a2d7632cd9c48b7fd10e098a6cbc2e5c83c125202cc6b774a80c356b52b18e69b25405213ad32da67d6d5eaea6e766356a09d311d190d899a448d3c5aed6acc6ad4d6eb44ee3758255454c4faed9196165d152d6bb1cedfa21c53⟩
def b416:PLift (Impossible (0x2020018100200000000000000000000000,0x20082a22a40000000000000000000000000)):=⟨k 9 7 12 0x6a6eb8508a32a542a992d3e19007a4019219a1311ae5c4e043e1976a814221601601f2c422196dcd06fa407a40899dd325d6e9b4caabaa70973b205de48985311a7dc8b91b2488078f73e0091a443dc0196b5a0d8a1adaafdbca4fbfa8162903c01955774c10a6e3⟩
def b417:PLift (Impossible (0x2000018100200000000000000000000000,0x200a2a22a40000000000000000000000000)):=⟨k 9 8 14 0x237a8c9a9c2556d82eacc248fd708291e056ac3e70a97c679861b9c8dba48ca9d6d6eee166e948f87590ab0644a034a6197aeaa03f3fe48805c65cbaf146d0fabc7f297a1761ab65f52ae95b0e974815282c0aff321ebe131da1b42a6879953f50daf4c890b64697c332d6b2500e7754278a3dccf5aed988d16fea235882ccabd29582f21eb8b02b25a8416f84ef2c5c1255a52325102c0aca9853⟩
def b418:PLift (Impossible (0x2000008100300000000000000000000000,0x20082a32a40000000000000000000000000)):=⟨k 9 8 15 0x4addff255f8656954981dac091acd80e3759385ea364fe314e5735fa78384a51bc2462b66828c9038ac4eaac12f15a942304f0b581a3314e576a2515ccd025d7950250f67b48a540dc62b784aa9757c08cf022c0bfac9249f1d91e51bca996222b92ff3648112641b6c8480b40c9f163aac7699e046b60474bf49589305a1c12862bb2c449630aeb361019ebc89adcea1ef518469524c293f51482c50e8b24b904f94bb52b9ad6ba4aa72b8ca97d720269930d25a26c4d4946c8dc659844bbc9f34ba52aff4b5e8b8afd60e54d20e7d20f17a09f291935853⟩
def b419:PLift (Impossible (0x2003000008100200000000000000000000000,0x20082a32a40100000000000000000000000)):=⟨k 9 6 11 0xcdb54245505c668b128158e559d8f6a8482be6d21eed022e116a95e292a9b2d22aa6d7f5d2851009ba5ed42daa91a258532a6eb54214972dacc6e97c3⟩
def b420:PLift (Impossible (0x20000003000008100200000000000000000000000,0x2020082a32a40100000000000000000000000)):=⟨k 9 6 9 0x176a11b807b520dfbc28944aed4669d607aed21c644ff5b90a715fe42803487d6d5e56f34c7d2525207b5053067abf519b23a52b2a63369354f69e9fe484f3f242ab0e70d6b⟩
def b421:PLift (Impossible (0x3000008100200000000000000000000000,0x20002020082a32a40100000000000000000000000)):=⟨k 9 8 14 0xb509a3374b2a759566b94157873eb850ef0a3374b2a2a75930ace16c7f386eb69315385a83b5a13bc8f1b9c2a9e678e840a3e78553a67f5cf3056a1e2913292a4d5869924a050abced8bd59c8d427d74ce76852b073540a153b9db1331b6cb9fab276a505984f521c31a15ab387eb6ab9148d91bc3a67f59d73b458add14a0521728296bacb55524b2a633566b64a9c9784c36df7d1b4c318558e1d65a885841b47345954f324386895a2a66b610980db05472be64ed46b9612f983bfae8b⟩
def b422:PLift (Impossible (0x402000008100200000000000000000000000,0x21082a32a40100000000000000000000000)):=⟨k 9 8 14 0x3a7482a93a5c374953bcc2e35676a8ce76dad6e3891c3f5b3c0dd42a4a415311d25580759ba4d7c9694e95812d4adae14617364e570523ab192586ed6e7032a1b24ac0b2481ec293e942e0b1ab7dab9b3930eb74fd09945b10870b4b32461c3898491c5188e3fad669ed2a7eb7de737aa13e1a25afb5bc3567d67b6cf3b40b9db25fe4c9f9aac481524eb2c311eac5ed5d82535e6ea143983f001d24f3c2c623b62cdfc953fcf0e4bd1ac5c8e6b48e4cba7c088d69d40feb12c1275c2d4976364d68e3958afd3c0876b144195c76cc269911d952b6e0a72b0642f071fd70daa37018ac9694f140f21bb528544adb959e3dafd6e311873⟩
def b423:PLift (Impossible (0x2000008100208000000000000000000000,0x421082a32a40100000000000000000000000)):=⟨k 9 7 14 0x12acad4c5ce979b25a8c99ad6bd49c9e1347914522d60deedaf5907199d485e609f0c985351bc1ca4ffcd9f34159e6c62335ac99ee036c3133a81d6429da90febc58a311c908d6c1f800df681e159adb511a32c7e96241d592334b1f1496c8e285cf72c76a45f8be4623567cfeb22ed69362098af10f305cb76b4b13ce29490ee75b33⟩
def b424:PLift (Impossible (0x2000008100200000000000000000000000,0x421082a32a40108000000000000000000000)):=⟨k 9 8 14 0xc5e007b25c824f4a1e2a68cb25722f00b01a7534c35aed40e94e66d5e07d57b503cf84315aae6386d7f59266b15cb09c00b51a134c613e04335a6b6ab21b4e311b65b38cc57f9f53cdb2418992cdebb40b3ac32e0851614dd69700a93398f9c1e5408f854d53c3f503fd4ea4980d720a1230c460d6558d47cfd31790dae76802e6a96bd1a3f873b4eb02feb6583ab194a9fd2cd3e614e1107c8bc8384a62a047ccbd291207b737027b53e01d29e29edcbcc613a5a48f73e60454cb33c3aa2e1ad6a92a0533561b55a921d166a4229b12e7a75fd61cc8b⟩
def b425:PLift (Impossible (0x2000020018100200000000000000000000000,0x22082a22240000000000000000000000000)):=⟨k 9 8 15 0xedb878e758e3429c931cb1325ec930f623b099ea5886cc49c6e24982350991745dcd0a5dfcd6dcdea2b365a149b34eacd64deb768358b22e124df5984e12c40ae25b271b8cd267b341a4db1213366758a42bd2b1249fcf083344b71eada615315099b761a2409e055fd18b84b8daa7acc8a49632cb17a271a1976e246ca664f8ebc5a22668910949321e38784cb85a9a28c6a50cd3ddc885c166a9a2e834ab35b6301d6f62975e3314a154c881de21359b5b9d6c53de3967ceab⟩
def b426:PLift (Impossible (0x2000020008900200000000000000000000000,0x22082a32240000000000000000000000000)):=⟨k 9 6 9 0x39167864910b3c4d60f5ec2570e4901cd6b58250ac290e458b5b578a928dc1d2b576771b4cb9a84c33444cceb02d540eaaa593e26530a843⟩
def b427:PLift (Impossible (0x2000020008100300000000000000000000000,0x22082a32a40000000000000000000000000)):=⟨k 9 6 14 0x72f289355e5acdcd619e64e6021531f2abee9ed3119301ae5f285386684a8ac208afb367a2400580d9aacf80d72d6b⟩
def b428:PLift (Impossible (0x2000020008100208000000000000000000000,0x22082a32a40100000000000000000000000)):=⟨k 9 7 13 0x314f2c4e525d094c41633516e6ac788da97952dab05b6524858bd8e669d78a838ad5609a96224d832e026a06aac02988cf2141661983dd2a829e5b8f5325dc68cecea669518990cd7d3e4c8f951661344b83d590d6b⟩
def b429:PLift (Impossible (0x2000024008100200000000000000000000000,0x22082a32a40108000000000000000000000)):=⟨k 9 7 11 0x6b5710aa640c9491e037cbf13580d22b180c335780df1d90d6c4d116b5e6d9e5248b8dac7f29aa25a67922b182d19b3cd0605b2d0c990282385b84f1e2c7aadc66a6b6897984f5245e2b129b9517335444cdd9bad5643⟩
def b430:PLift (Impossible (0x2000020008100200000000000000000000000,0x22086a32a40108000000000000000000000)):=⟨k 9 8 13 0x3d3d96bee8a401b2d6e6f00f1b428f9e52d72ab7dd293016697040ef348de4391e4c80e3486d5ab3324386134590192c05901c62a97ad761d94d26ee76bb5c8d72e14cc06e934ab33e72a641e2975581374d8762a486eb4443f9a28a5372739ada221e138491ec013a62b22dd569d5035fc00b8a0693fc0879b5c6bccd3ac2a0a0cad344b5e0514b48331a007215d8c66b8e798a864d6d8c800c93949b5294b356af3225eb76570d59159248ff2786489086b5ae71eafb2c371d5743⟩
def b431:PLift (Impossible (0x80000020008100220000000000000000000000,0x2022082a22240000000000000000000000000)):=⟨k 9 5 7 0x48258baa3293722c281b40f3ac97a4bde2d784435a7425c2140e6e3⟩
def b432:PLift (Impossible (0x80000020008100200200000000000000000000,0x2022082a22240020000000000000000000000)):=⟨k 9 6 10 0x1add0b04c6ed34ef266d342840a9a06e60ea409d5ebc1491c398a489e57a9abfd3c7af281108b0e127a981b35af5357ea6084587006d9ce8d9a13⟩
def b433:PLift (Impossible (0x280000020008100200000000000000000000000,0x2022082a22240020200000000000000000000)):=⟨k 9 6 12 0x5cd260778cb05bcd6ab1c7558a932a857b9896cb49fadcacd4b1373dad3260b5a138b34e37abc89eadc52673941916cab7e2a13061b3⟩
def b434:PLift (Impossible (0x80000020008100200000000000000000000000,0x202022082a22240020200000000000000000000)):=⟨k 9 8 17 0x116b709b8ad63d93b30aabc06b9c9728861cc06d83667b558b7e506d21a205cc883b023438e315b0478a8736c896ea6cca7704e9385e17660b8dea10026bcdb2b49b719ede99246109335605013aac168374201f3514e16bd394c4dcd55794492cbdb80c70b4c0098731563c5428ecc3814259cdadd04c1c0455a0c760173b57bc21cc496b22c566ac5e40b74b774229629162d66cceb7c89111b0369b049869b712b1b4d45a1cd36e529e2590d12dc02e6434a975bdca31a12ab0481730e3a662ad36c7150a058ac37e2e148a14d9ad61b5f225b8e09b13⟩
def b435:PLift (Impossible (0x400020008180200000000000000000000000,0x82022082a22240000000000000000000000000)):=⟨k 9 8 15 0x75aaeeb439c5c4aa316a097b245a4d0990b55870368914ee158aa93ce09acd26094118fc1ed50a998627cb85f86df0b58957fb3d5b62e9d65498b35a4301b0edfacaac18ad5296d4acaa714c36e37849522983bb58a12ef976fd6553c2ea6e65f6d566301bedeb30c527955dd3dae198d65b59bb5128ac13d7b72c9b1799b5d66b362b953855754d92240ef1429c0962643a662a036e9c0dabea98ad37aa70d935b486c5a801a2505d440ceb⟩
def b436:PLift (Impossible (0x20008180200000000000000000000000,0x82422082a22240000000000000000000000000)):=⟨k 9 7 12 0x2329c19f196950ce194a28d5786091662345707412b5afd3e912e54f844fd3c5fa4092a86a36287ca103860cb9c66028e08d1d112f0711961683516953c26276aa0ebf4814af704b9491301b64118365e2e29a972963eb6f0e130384a58fe01cdb9bed32e2c2563d464a3df12233242629f0f8b0db4dd8f42450cba90af0f061b69b99784a8e16e11d0970e8603⟩
def b437:PLift (Impossible (0x20008100280000000000000000000000,0x82022082a222c0000000000000000000000000)):=⟨k 9 8 14 0x146980db14e1339aa3629f14f19b2dccc53c9d5b98992d8af992e5822cd254c52c5d16297ca9317a90eea3078808459d79940618b81533244c54454627aa60a8c55ba09b8d62e0e354675fa40681351aedc8b34f166c8a754d46986269b83972f4a8a6a027a9da0da6c62c36f0c07c40b4384795382d745e659409c4c5a8308b568a9b1335a3b89883520762c1373947a9e19d76bbe59bc281b44bcacd72b558252f6e0272b8ac098cd62e74edf0ecb4455ae734940e6a362955daa812c06cd1b352eb7be96e7c5cacac5301a49c01ccc6499a519cdc1c54386b5d33⟩
def b438:PLift (Impossible (0x20008100202000000000000000000000,0x82022082a222c0080000000000000000000000)):=⟨k 9 7 14 0x397151225c5e04f8906a8621ed8268368be5128a6b5a0d50fb6898b80a5dae0f5b0b58914c1aa5abe1eb4eb46835fc22b0266afb6af02639c1b2d51c18a87aac500d980df6d0b1ee0d5244e12545114366a58a6b742b734271754d168241e2ea6c5a2daafacc1c39a687b59cd4220d50035a366fb78213ebcf7a9b542ae6189bcd2a0ae39d755d33⟩
def b439:PLift (Impossible (0x20008100200000000000000000000000,0x82022082a222c0082000000000000000000000)):=⟨k 9 8 13 0x12e1e8111b3941a1c2dea40aa0266cc49160580d3601c069b00980d36296d58e682f2a8d9899a0e6b5bedabc06d0c06a10399a6488422e2b14a0d16779a07cc3d0845a0dd6e145180de18cdc3d8be2c3691713a78897f04c06c5706078ce956fd5b03064f311ab78052e2a2c468716f001b40b59a00f9414b8bc2f36cf0889214220e6758cd12aa24852a80b11a5c04b1e6009ba6a80be570c8ac1383947804e28a0062963ea814c3f8ba6683⟩
def b440:PLift (Impossible (0x2000008008900200000000000000000000000,0x220a2a22240000000000000000000000000)):=⟨k 9 6 10 0x3b7cf09163d3f3e73a52f152b8687c5ad620b7ce0304cb6ace6b17080792a6b45cf83ac0b⟩
def b441:PLift (Impossible (0x2000808008100200000000000000000000000,0x220a2a22a40000000000000000000000000)):=⟨k 9 7 12 0x32b2ad608873a6d02c156b0549684333655a10dcc152025a22c4b74ade8910d48ad1ca71ae44f70758cf7d20920c0ba18ed526bc722296af22f1b8d46b83a47c20c0bc1a317d28167360854c271913⟩
def b442:PLift (Impossible (0x22000008008100200000000000000000000000,0x228a2a22a40000000000000000000000000)):=⟨k 9 6 11 0xd966111d223787fdff2ccf8bc023406893304f63d66257c5b73068ce6f10b334c57152e93b1abfee8b628af659a0af4999ba53bad101012d18bcafd2625566b449c743⟩
def b443:PLift (Impossible (0x2000008008100200000000000000000000000,0x200228a2a22a40000000000000000000000000)):=⟨k 9 8 13 0x15b6af21ca8345b35ca2483e5fee4424e3c2d54495207e0c323b40b5a61945a75c55cec2b4516a5f40d680f068b52f500283d3d523c48599ab812c2ef277f1eb58a05c50562a8b6ab12d2e0982d6c8100c1d6489d6de2c4b13bf8f048171415e956452478938c09898a68e2444c5e2f0b62e9499a01394d3bc2d9208da2c4969aa8a5988d0f0357344bf9f1f1755a2d12260242b3ac132455d2c860904e336be681275e17c3⟩
def b444:PLift (Impossible (0x8008100200000000000000000000000,0x20220a2a22240000000000000000000000000)):=⟨k 9 8 13 0x2ac5ed5a75a61b7cd3b8cf2d514798a6a52cf2b5ba7469971b3345a4a179571fa90e6ccf1274e5e2ab3569d354130cb5617a304e248992e1fc5b2d3ac20e6e3a5252a62f4b46b1616237040d064bd3a6661386910d476bd45b4cc8f5b6b6b13be2de5c71a2d5540b5b86cc0d99b2d69ab462a2db385b2eaa1fc5b1372e95582a642c9282f441cf0995c464584304c56c4f56c17a5a6609c2ef9aa71be12702bd1953⟩
def b445:PLift (Impossible (0x200010008100200000000000000000000000,0x220aaa22240000000000000000000000000)):=⟨k 9 8 15 0x42dc6312cf8941fa52a476a1475a26d84c521d2b092d581365b572c2801a8930c809e7430ce9dc6cde75e6453c49045fa85fa3b1b0db00765b6431bad2291a0f06b3781ad8126eb9535f2892ce15913f583e2dae33a5bdcfd4e979b25499178abdfd7b99adb114c598964a61cf8941d2bb1584c621d6cb55923b00fb208c956654d18299e15f166b6098419c67734d6ed64c65ab5d888b42bd19d789fafa09863406d6e3f492c5393f0058a24d061cf971b9d01e6848499a3184e16780912ee4c4ca9c2e5039c3b503b969643⟩
def b446:PLift (Impossible (0x200000108100200000000000000000000000,0x220baa22240000000000000000000000000)):=⟨k 9 6 11 0x366c2f0d5c5812f16c206a5af57c5e650380e779b39b392f5b09b549ab95b3e2507c5e0df3678a7103⟩
def b447:PLift (Impossible (0x200001008100200000000000000000000000,0x220bab22240000000000000000000000000)):=⟨k 9 7 11 0x1cba794c9cd44b4703a4b92f7a1c6d93ca74787e0633ce9dabf4e859a7de47022b5594c0dc6790da872c971ab65b07e1a563b521e0c76e9c8564831604d6699deb8af0e86cb6411fd48f6336603⟩
def b448:PLift (Impossible (0x200000008100200000000000000000000000,0x220bbb22240000000000000000000000000)):=⟨k 9 8 15 0x2ab9ea166299761d42be2c54d9d0226256ba7156991d683104f96452344832a3f0993c0ca065933cc822da6c805a65030ce560c82763866ac8393b4b87961a7c0af46b901ae54bb1a061ac40ab075b4d3e7131503533cb1593849b209ee77845c8c0bf49805906594eb5a863d1bad226a2969b4cbe26450fa68331c996036af129523506e8c0e75c2a0ce6d252bb1ba997949f35caf0ca1264c066247c5b4d93e5765c590a5893449891359640bf84e62b10d6ed0199504c39b2dd4a12466cf4b800c8783⟩
def b449:PLift (Impossible (0x2000810008100200000000000000000000000,0x2220aaa22240000000000000000000000000)):=⟨k 9 7 11 0x729f3d244ee013072993945cf834d8a60b72feaf2764c46b4da2ea9a6d55f3750af948935c65e9800803f188d360ed92c59baaf1d6af0a01b35d0dd44935234061425aa5d66b0a22623753ee0599526eb4f8940114d9681d285cc8b⟩
def b450:PLift (Impossible (0x2000800008100200000000000000000000000,0x2220baa22240000000000000000000000000)):=⟨k 9 8 13 0xf9be190966b11b4788dbe78810882b7cc2686449ad36910880864e2b7caf049ab0c824e82b8ce1008dc13c88c98163916edc1c99313c0729d38e4322354b0abd566b75be639aa327e371e22317c466b9df34c8568cd63911b9f2da839a38f3c664c0b3da5cb2467c7092e024ef4005ee6c7e5b50078375a09e66642e4a44fa0d5fa5aa8e24648ae3347bcb52b8279b2f9ee44f3619302d72d465eab235040966c01c96e9457819a1ba81371c5253⟩
def b451:PLift (Impossible (0x800008100200000000000000000000000,0x22220aaa22240000000000000000000000000)):=⟨k 9 8 15 0x29471b3e0c06b439c38901f9528a5f28942df2ab41b8cdab1826f960eb5ad99e24425072f4c6c8440375a5cf136452f06ea947c6a2e00c0ea23bcb1735b635ac4b8c8979a5bc56cdf0a24c472444dc7497525dd2d9c2999d240f5a9e66b6ab6da2774e0d684b464b940b8a5a22629b3ad351b3d188d4384dacf13be556e28fa49d60e16295a34e8e29ab365af952b3d5314ad51f59aa7e719adf45579a4c20e09b2e16ccdd6768264b5ac0a40580d3609356f9661ad12e2bd1e2608cdd52a7e1d28b445d2c12282962755e2472c4c4b71953⟩
def b452:PLift (Impossible (0x2080000008100200000000000000000000000,0x2228aaa22240000000000000000000000000)):=⟨k 9 8 14 0x16b60f83971ca99136d0dab558499302e36a519232947ccc71729a0b903cf9858556fd58ab04f85ab528ec580c768b04af215825eb824599f2f37fb56623682a9f3e9bc7bd355c1c13048829a1f12a993072982eacc2666c582cc220a673633559be2e36a9f83042ab2d4e87c3c4b6dde6ab82afbe609e3c2b2a623e5d495716243b5b82c0af95b82cbfeb33125670f1edb55844e72844ac1d08271952deedc149f345af4c592adc7a0b2099b339b43015e1557ff296a82999d244bf4bd3ce0a43161b32a6cb5d3d4c0cb8b39b40862c6db4047c35add3148ad6a355786cc653677ce33404b8f88132db19b3019924b⟩
def b453:PLift (Impossible (0x20080001008100200000000000000000000000,0x22228aaa22240000000000000000000000000)):=⟨k 9 5 10 0x4a00db84abc3551e68897800b248771271b6daac4896d5baf1da84a2b⟩
def b454:PLift (Impossible (0x20080000008100200000000000000000000000,0x22228aba22240000000000000000000000000)):=⟨k 9 8 14 0x4e5c65524568bfe0e629be62f0cb56a4e936e9ce9b70a148b40951833c46212e2b4ac46b29022d99432ba4f14d02d36093578588ef34b15b0d0ef8595a284b3708cbc4e574b15f131cb0d0e77b5585555891b2f9aa628ac7da1cd52846cda6e166345a4423e782a1ce18a6bd58a55580d1215096c4c069244b62e03448ab2491c76a5296b436763b55212e287f904c29ac12854515a34de090d17630ad6b69a5559db2616dcca290d2e149e30db54c4c81ad63d0b45b35096adc00d62e4332df68775668d9ac2c06b13cadf69a4d9b4d8ae69a2cab1c8952d56c4ec783⟩
def b455:PLift (Impossible (0x80000008100200000000000000000000000,0x222228aaa22240000000000000000000000000)):=⟨k 9 8 15 0x8de2bc9f02f11a04e28274922013898b6db89027a342b8be1e24d988e12dc221b24b448311277d914a6b39a5c69b8554d1364d120dd4b02ce6d252ba4e17c5c2e11b3802498c436316d5e2d9cc417043bb1709b1c371e0f170e44c5c3873adedf791a6362291d096160b2a207963927488d02c599b344817c1d3447133304955e481b3b1f0d6bacf10e449c6aad5de6b22cca62ef86199d278e09c2ca1667c8a68b5c232d9a243305cce1932c3680dc6cb6286701c5c2806af07a3428c12877227137306b2b80c423a62a8704ef3c1b84a44c36e0e178b128a6b5ab3⟩
def b456:PLift (Impossible (0x2000000008100200000000000000000000000,0x2a28aaa22240000000000000000000000000)):=⟨k 9 8 13 0x5536710e6999f1a688da06cb26abc72a32d90a87c367e3c4851b1a6b734a1176a54adaca54cd990da6852b0fbca9930e192ba52b2a7c5ad6391cfe7c6d3407631c8e6ce039ac72d46ada6e9115500b95b549b4cc98541e60374a498652f11ba5c3aa30f8b1cb8d95720c1e56eca9a7f05536643c1f2d5fb46370bc134b45b57d80acd5c617e95677b5b375c9980ddadd6afd2c870c06f0e3f6f2054c476aaca39136fe522696eacb5ab71c72a55603679a7e538e43155bd8690e38166ce4b⟩
def b457:PLift (Impossible (0x8100200000000000000000000000,0x22a28aaa22240000000000000000000000000)):=⟨k 9 8 15 0x1f29469b25be6c983b60af1cd8b5be788d8a4654ad6f3da94a4d9a8de0f96d99a64bae67372b08d827b502f6bc580db1c0899b16b45a6cb666a69b1c25c7831e749adc6c49ae5e2507496da6cec789d4f0d89c6c335d5b63704019b670916a1c72e38a6690dba966644e3826acda6d1eb7b4d9e34da2d4b31aa7f12d20d14a6e29e0c35b57e900d52a22d0d9b0d36fc4da6b335aec6ab8128a7970d6870b96bf0dac902121b3a66b590f12a7a50c6a97d18b87036b12ab20b5c938d52c4abc5439e17a609e9a2f096f92366e5953⟩
def b458:PLift (Impossible (0x20008004100280000000000000000000000,0x2a2a240000000000000000000000000)):=⟨k 9 8 14 0x42da6e8b7c2a7b48b538878d5136d0e64fd45d1c9389ad3c549a74859ada2ec6f52887c5035fa54157d02b6b9d4ab5c825a42f6b0e6e3c54262fe3439aa46838b4d17d21cf284fb80698290ecd09a2faad393c0d46b5393c42d59ea1ccc70b72bc029ba5f89d9c2f5388e94292c39a0c921cadae349bede480a24a6680e99a8700f92918289e496b49ac40e1d1ad9e7ede16e13d1896a91dfed20acc8cd7699bc8e2d1b24cd41c4e42d78a806b47c3⟩
def b459:PLift (Impossible (0x8014100280000000000000000000000,0x20002a2a240000000000000000000000000)):=⟨k 9 7 12 0x28906694cb0e7d92a42a5adde978a8593789a5f0c12c5e79993ae54c8c26588754584c39f0518ada3e15d945e790aa342ce98b92d8d9ac56f57b9508587355a84c4d2ca9a64cbb2d1316894660464babe5db3016aa972f26c8c050feb⟩
def b460:PLift (Impossible (0x8004100288000000000000000000000,0x20002a3a240000000000000000000000000)):=⟨k 9 7 10 0x2c7b4cb5a51ad1988261b436cf34c8701827018986d3ad46ca1dca75303681eb4c4c36cf3655a62f034f93cea0733aca9d6d62faa07d075fd60a8216f0dd9f4ca25ce9098993f6d74655eac92a8165454fa0e723⟩
def b461:PLift (Impossible (0x8004100280000000000000000000000,0x20002a3a240008000000000000000000000)):=⟨k 9 8 13 0x2e6d8e1283254a7d581983a6bb717ef2af82035ba5e8f72a3cf0600cd6b8d62e24ce976a1680d6e96bb68b82e15041feb842daa99a8206037ebe05583c7d2e47ebeae982ed4ab6806ecf17af07cbf5d2ff345d56d92efa19781548d5305f67ef56702a01e93349ad03ad682a66983953848d6695f05cf3a1daf49752d2bf0f05b31b261063361b05e0f51a350e54d560f31cf36db05f5c9a087e0fa5a7c9b9c63e4fd3b36274aec418483dc6b84054db38146abf59d6ab80c2885da82e17eba2dd261ff1454722957398414b4abc1f2d6ef76c2b73c054c1500b7322afeb950feb91873⟩
def b462:PLift (Impossible (0x8014100204000000000000000000000,0x2a2a240080000000000000000000000)):=⟨k 9 7 13 0x1f91aef46b7484a476a35ca8f44a25b4e3b115f23a572d39a4dd282c36a139068a8ebe6b468a93982b93c60ae40ef445544dc66b43905c1385b102d6124c2e186d6261702a60f030e9e03cd1fd6699cf8f34f2069dabd76972f791e6d43482eab71a6b70be86bd50eec4c2fa71f0c4f0fa12d7264c1c9b411d796284a8ef305fd7532aceb⟩
def b463:PLift (Impossible (0x8014100200200000000000000000000,0x2a2a240084000000000000000000000)):=⟨k 9 7 11 0x31a56ae6a1a2527c6d53505fab9273a4e1277a543fc66b708b69573582d1371a257da4c705c9c3b9068e374c142fd65465a544bd6869b975588d320bfd46bfd15675e24a9c9fac83a2b7a9bd683⟩
def b464:PLift (Impossible (0x48014100200000000000000000000000,0x2a2a240084200000000000000000000)):=⟨k 9 7 14 0x312e7a4e131703ad26e26abadb8483a49d654e15cf4a0b04e9985a385c626679e120d3275fd66a1dc2b4a1588ab82ff92a9e74b54c4e92bb588ab3af150b0bc4b970580dc03c8ce06187212579d6cc01bc4d2f14af42f141769f0d97cf225ac5e9dea8e986850cd625c8e921b5c69346bb9a9caad97ab8adb8d9a64e20deb⟩
def b465:PLift (Impossible (0x8014100200000000000000000000000,0x42a2a240084200000000000000000000)):=⟨k 9 8 15 0x74d0398b5a5c1625609a182ede5c82edb4882bc242d22aecc5c165b60f90b5e1305a1c939ae4d3e344271cacab0e96f977932ceb954e30d82054e715c344c17cbc6d4696c873cc9915fe5b005a259d6e4d46035cbcd1924da5f1aede035de98964aafcbe573c9226b9d68c4d39c0b6bd4f18955caf01ae9364655b0e12aaa12ed46b8343eb1acd6c1fab4d68927391e970b7eae6a71eb4182500258993256841056d90a40f5faf0cd7ebc9b6a34fea08ab3ac0b⟩
def b466:PLift (Impossible (0x8004100600000000000000000000000,0x2a3a240080000000000000000000000)):=⟨k 9 8 15 0x312e7d1bb4af8123a582e95064b5795eb465b857991b8c56af01b8120c399ae891f92a7d766735362291c07a78f1502ed71e8548ed2ae461ccb6e9c76c0918b3a54105c26971cb25a6db2d2a690178b20af7a705d0e5544e407b95074e73e455f1b2c1d4116aa07873918ed0daacc0819a39592a04a5ce0bc1e3d7f268b0e7ae1f57d1e74cac368b501cdc61b5cfa06b0da7482a229ef9c3805b2c0d06f582d2a64950664ee3e98b3a5d3812d793bda4cc2d2c66ab41bf57aaf7721d016541cc4b⟩
def b467:PLift (Impossible (0x8004110208000000000000000000000,0x2a3a240480000000000000000000000)):=⟨k 9 7 12 0xe4589900b4e4a386a8d591ad793d535ba4c75123009cc466b0cf139ee7c9c0c16f900d4e30d599e598ac44ebd54e655e289d57c996dd3a4d91e335ef3439b4e9dca408d874a9dea907a4a8ebf2c0b⟩
def b468:PLift (Impossible (0x8004110200000000000000000000000,0x2a3a240488000000000000000000000)):=⟨k 9 8 13 0x2656ba29538d76f0c22a56557eb0741ca60ed935d1c108d143816db64411d6d580b78871e85e76b6ab5e813a640b34e856702ab7af1aa622d1701c6ab72d52c34ad469e5fe60b02d7304acf128348eb7807cbb593b94130c142c4669848148fd4b9c0e87b9f5e4957b5eb045ce06995c9735666ba535eb05a3cb02e974f2adde925ce0b51d281288cd27c1799d0d1feda10588f07f9938035f270c1e088d41578f260603446c772639f16911a1fd60b4b02c568b75a5e5820e9254e5d81d62b56be30e9041745913⟩
def b469:PLift (Impossible (0x8004100210000000000000000000000,0x2a3a250480000000000000000000000)):=⟨k 9 8 14 0xc52be946955b856e09d16baba583c96f938e8bf5352a6b788d134f816cb57ad7f5abc76c1655852269f95ea2a42d96ab371a022d669f20ff4f91d34493e58165340b4412cd71a00e6cba2f3059d349bd6d9c5eae12ac75804295a30ab95c54bce9ad00a2d168901d25e6402f92b4004644cf2a986325cd59a88105ca993c8e9ae40719e4d772e30fc80bacef30890788f066b64eb5e5f564e9c24a716b00232497002d06d3a6acc930348bc8c30528f9a4aeec0398835bca24fcb02d1aa44eb2ac4b⟩
def b470:PLift (Impossible (0x8404100200000000000000000000000,0x2a3a250490000000000000000000000)):=⟨k 9 8 13 0x237cb4f69905cd6b88dc6623689a670fcb0798a2fd29922780698906d5c8968e5305bd755ae692f5da7cf12d398e7c9e0382ce5a2121272a44f41dc4bab420da5781751131caa5ebf09cf2dc77905ab5d72940af2bdfabf25cd1644f182a2c2420e264aff2f06b91ad50efe4e311a15bd74bd41dc580b7cb12ceb39b194222e734497ee64f0382c18908df25c82973066035c517b9d2f944281bd683⟩
def b471:PLift (Impossible (0x8004500200002000000000000000000,0x2e3a250490000000000000000000000)):=⟨k 9 7 11 0x87ce0c81180df2f1a5a3fd7e90623f5f2c89c244f245141d17948cd7cf01e0fb32093d564e72c0485423a5f2c4b554aecb83e655febb2a31dae4b434c57ae4737e947ac5c81cab91873049104ec9f1873c8d6c8237c7e934c448607304a071e597339bc2409c38b5bd647da22dcedc36ad35db470e397b4a922f80ab81a45d78c046950730ae0b⟩
def b472:PLift (Impossible (0x8004500200080000000000000000000,0x2e3a250490002000000000000000000)):=⟨k 9 6 10 0x6dadb645a6334cd3279d142da2faf1f28c9e48b5e7a481a25c19e58384f0804df11183226735cbe00e7a90e097233cb2d34d93f26995a11f2b93c7ebe5871eb⟩
def b473:PLift (Impossible (0x8004500200000000000000000000000,0x2e3a250490082000000000000000000)):=⟨k 9 8 13 0x1b449eb47ae2d30cca97ab0da57aa468f46b438347ad1fe439235a7f9a20e0d63305ae422fd4a95eec3f271f8e95ce8ac7a2ead2a1ead5a2ab8c3986d0dba3a5a3fab4a0b468077719134cb87ae89d2e920f9e52cf791f26451692664797837a87a816c90d68d24e55f9625a730dba424b360bea99a8dfaa582e79acda3ea489b0dc1b0d12d89a8dfa51ae78320ba2d721cf49161b406b4bb7868d46b141634db6f054d9766e5cd66ad7e025a375a85dc2d20b7aeab⟩
def b474:PLift (Impossible (0x8004100200000000000000000000000,0x2e3a650490000000000000000000000)):=⟨k 9 7 12 0x2d380880af7e0bcd13b27cbcb43e5226c972117a529eb0dbe286aa44e89973ecbd28842e5599164d12f26882265b689e823150bc959d0f000f560430af3427af73d7b042a1b2456d16208a82cd7ac398ad1a0e28d7aeac89bad110d569c3c9d62586d223d097ad1c15eb122240cf3079560b48945a0d6b⟩
def b475:PLift (Impossible (0x28010100280000000000000000000000,0x2a2e240000000000000000000000000)):=⟨k 9 7 11 0x1635db82589f29975373ecc8ccbb876a354332571f8d40d44be4d58364f91d34617325ad46aa266b68ad43999f6a1dcea6b05bd59adeaf2ce6a0c0b71be4b60d71cd6e76fe404db3918293f46881d9f92d875b2597b20523da6ec7034c4cab⟩
def b476:PLift (Impossible (0x28010180200000000000000000000000,0x2a2e240080000000000000000000000)):=⟨k 9 7 13 0x31ebccb8b056a972914d963adfac67475b5cfb2db934cc8ee6c9eefa730f519b4ff1cbd26d46a564c461913a90a6d9e7913ab01e2e2b93a80ea352f9a3dd48e84665d28f7b269c4f293252f070b6b74e991eea31192db35cc6746a007b97a31438cd718e65034cbcbea52c0b⟩
def b477:PLift (Impossible (0x28010100200080000000000000000000,0x2a2e2c0080000000000000000000000)):=⟨k 9 7 11 0x6add5aa411d70814b3657ae132a2d36aa7c7cac305a0795356a97ac5a27a6e62386609c608d42855021d993259da9109683af575699d5343d69903e8844a2c6bd57211ac35992b04a60b7111d978aa74a297644655a2d7e052a2f0b⟩
def b478:PLift (Impossible (0x28010102200000000000000000000000,0x2a2e2c0080080000000000000000000)):=⟨k 9 6 11 0x61a6152ecd86b97084a3744621f5a2dd9aa6c9290ceab8503e16cb2cd011b1cc6cd65942d86bb13263a2c6b057659165b9c301521094b21ac4b⟩
def b479:PLift (Impossible (0x2028010100200000000000000000000000,0x2a2e2c2080080000000000000000000)):=⟨k 9 6 12 0x10922925be2bd5254158a7a84b84b97a90e392a5d988d11bb4d964f44eccab0a426835c8c52d62e442ac28495387010816ecdb9824a9ca8a19f2b5ee9c155a27595fd912c2b0b⟩
def b480:PLift (Impossible (0x28010100200000000000000000000000,0x2002a2e2c2080080000000000000000000)):=⟨k 9 8 13 0x3a7a9b42db65b10d90b7181de882b0dbc31b86d763d51635f66cf12ce68d7ada378d189de596a172a18e8b14d129bf7188b88913c2d5285e14489b968c648bb97c314d27f9406d314e0b2d88559ad2bc4b91d56835976b95e25232da57c3354bd0d6a965a26e62911450ced44ea54523548d74a27a2c2eab8585e03586dc2548d615e33d1a0de18d1e1592d006404cbb4ec815d9d4d8855b24d3732684bb4a8c2e8454bdea3082b41aa7d025a2ccabaa76b67685e0896a3256af0a5d24486a970b11e8ceb⟩
def b481:PLift (Impossible (0x20008010100280000000000000000000000,0x22a2e240000000000000000000000000)):=⟨k 9 7 13 0x10a64d5d421d20bd5ba508c28d8ac465b46f406ab41cc06a734b39a277a2931332eeb29ad5d5ca94f495bae55e8b482899965cc1458d4ea3532cd46b051619653250e72a2deef6276a1c6218d466b5c914630e0beab41cd01964a8481a9ed66b4d6df335a3cc369d7091ae74ba98b98c0b⟩
def b482:PLift (Impossible (0x220008010100200000000000000000000000,0x22a2e240080000000000000000000000)):=⟨k 9 7 14 0x1ad26617e1b52ab415e242faa75b46f4569c4f82298e5982870988a94b58554f46eed425276e4c478635ca880acc533258a3498e55682b66683d489ecbd27c968117705b263ceb6829920f53b5b33949d7021a68d9008c94b71d6d1bd022a0e672b814688d1e6615e246fc4a0e2b74ce63274a562cca6bd109ab018eeb⟩
def b483:PLift (Impossible (0x20008010100200200000000000000000000,0x200022a2e240080000000000000000000000)):=⟨k 9 7 17 0x128d6670988dda02058262dc6d5e35c4d268d6135a60a2b749833a08f54a1d302310f55b15b0fc753d0c806b1733c0b719a64685af636cf03dc6992601e9cf102323ac2b25f0b41ac4b16cba5da815a0c17053773ee659d53332c4506ccd1638ed2265c61a05a6ddae4663⟩
def b484:PLift (Impossible (0x20008010100200000002000000000000000,0x200022a2e240080200000000000000000000)):=⟨k 9 7 12 0x96b83a189cceb6525cc1f2b6d82e5b2361a566ad4cd7d52ff5c1b0ee8cb4a70bd50bd79737a7ca74a03cf5162377a423cee98ed1e796d38cc8326d940eb7036500f3618edbaccb52cd6b262430db6c14862d32819ba97af0ebfbec93b11ab3384f0f4f6734d959aad05d3bac47f94067ea6a886e9680c7f90ac0b⟩
def b485:PLift (Impossible (0x8000000020008010100200000000000000000000000,0x200022a2e240080200002000000000000000)):=⟨k 9 6 10 0x99a34d1990262426db74613acd5f2761ba3e19adc20e1d4cd3a3670990678b22aabbac06dd18cb3a199744a079d6159a7084e4ad44be18b58494d56ad615960483⟩
def b486:PLift (Impossible (0x20008010100200000000000000000000000,0x8000000200022a2e240080200002000000000000000)):=⟨k 9 8 15 0xda74e726029de1590debcef960d749b3c940b4192ed217ac9912b173a42c9746d304635b8c1746b129634bad1abe4fa386634c840120d102438569b52bf5017aa9e947a011931da9402dad92046a94ccbc9deb3749a996c2d7f32dea8c70871c61481c9c6780548f562f5989cd62ff5319a913682b3563d0bfca373a606a2964b769e9d97cb134b874db6c1204bf030e15abccb533532d29b65019ed9aad24063c50efa4ab506158168ab484c22d70545c51a55665b8fd659c36593b30c7d5c13⟩
def b487:PLift (Impossible (0x20000008010100a00000000000000000000000,0x20022a2e240000000000000000000000000)):=⟨k 9 7 13 0x4a44695196436cf40d4d18f5d738ae7aa68ba32d18d4519ab5129ca681ae97a6cabe3727f9fcd973480799af0e9505140d414444e96e926bb23af176bb92cf5e09605b670929ebf257295a533a66b55eb6b10eb0aebc502325bc127495e168cd38b44dcd2b0a0b84e959029d5d3c50ee3cf852d37a52268c2caf00b12e4623⟩
def b488:PLift (Impossible (0x20000008010100200000020000000000000000,0x20022a2e240800000000000000000000000)):=⟨k 9 8 15 0x392034b6d5fb4cb6d5eece478b719bbb2a939a64efc2f96af1cbb0eb209cbfdde6f3a3664126680b08784c768b13bb2e975499139a5e99563b40e5345990ef2a3baf46c9d6b08ec0e06dba6ccacf2d6e6f00eb56ca163d4ae4634ff3b579904342dcbe4bb75ae69bad3843486a73dad26e97fb60bc9e0846c9eeb07559a4c3e698653355ab54590cc78a4444138ad43d19816261884d4f152fc095f9317981180d02d866923d51d7562588d1ef4db48234e9f81da87de6cb467cae5193a4ac160d29b0e1844b338002d550f161825b4007d58ad2a3aebd87cd1a6072517197ae85996e3⟩
def b489:PLift (Impossible (0x20008008010100200000000000000000000000,0x20022a2e240800000020000000000000000)):=⟨k 9 7 12 0x119b2106e36d2225684702ab7d2e9256e299b4d64f938d661b2cb04a110ec06ad084f32af12be7bad72564b0f1d578c704039eadc6cf124e6434b91b0dabc9487d9abcd9a4d49b0caadd9a586d9e49d6bfaa6d32d1043cfd5abe4e0eab55a832ae8b⟩
def b490:PLift (Impossible (0x22000008010100200000000000000000000000,0x28022a2e240800000020000000000000000)):=⟨k 9 8 17 0x2b4eaca6a96f974459ae63b7cf61d43b6af9e517e371bd4a3e2bc5ebfca88c6aabd3fe0edbbcecd9949b6a196890d9e3d321b3c1ddba4e949f153ada764ecd0b2cad771a9cc16ca8886e318aa5f26065d5794dd3354b7c7644a33d21de3ea64a7598d10d433d92c368bf1d578bb5e64aae8cfe542c87ca75e731a41c90b71873b5b5dadc692d565b7a9e275956637a9c7858295ec95a154d52c580d3a6571a1304c9ebdd60ad4e5835b889c3366c9a533c86934cf02d53d44348604d4c56d7156e1273c7cb15a1597a586dd2ae627484e422b152ad242c4b⟩
def b491:PLift (Impossible (0x20000008010100200000000000000000000000,0x2028022a2e240800000020000000000000000)):=⟨k 9 8 13 0x133043de560a2b4cc10aa56f401a660ae9c8598243b9b34b1bc17a5361d6090d16634ff2b7d16b4db6c136d82e4f3332c769dee076dd640068ed51759a4863b5c7f4cd59975ab779d76fd82f92e35a603adad9124154e0876dd6c35cb34b8218b355a3cafc5e4fd3c2c574b8aee77d97105f56b804957568ea985828d0aa77932badb2941c3512c2f4675ecd12accf32bdb282a84b0b3669533be7cb4b6b9f750585f270b8955704b3391acc41b6d2da65a14539695f2509b6dc0840a83acaf95c087d1e1cc13bf1502162585b8d8b⟩
def b492:PLift (Impossible (0x208010100200000000000000000000000,0x20020022a2e240000000000000000000000000)):=⟨k 9 8 12 0xa54a736957ad50af62d464253e40702f07d939aab0a56c5c8fb23de36b724719abe54af3ad8b32f16b1e97a160995c1a5cae1715a53eca9c46b0dc910cb52c7bb134dc4d6ef55cbc764cb62e462ba7a6dc185c576cc86f9eca584393a0819ed41e6a9326a3529c960f96484a6412bb5b4ac0b8c4a5906ca8d19c24842518a58e4132c62d4603166cb5140fa2e896e92302f9636a5727ba4a60ddea3551e7893fa99685f92200dd315b97eb49bc96cf5adfd26b6073f5d2c87c3⟩
def b493:PLift (Impossible (0x102008010100200000000000000000000000,0x20020222a2e240000000000000000000000000)):=⟨k 9 7 12 0x1a89389522ed962655caa11c077c26cb4ea8a412d54a56641cc96f509e4b4038d89b166b7b374252314a3700e305b9ad12a574acd9e67194453886b134eea990ecd6b4b8cb57557a6958a1752336480f14af7082e8cbc2e33294a3a600523c32c2b⟩
def b494:PLift (Impossible (0x2008010100200000000000000000000000,0x20120222a2e240000000000000000000000000)):=⟨k 9 8 15 0x22290a424ae54072aa4658e64173123de73426732565cddbcb58b6e6a38cd6d63e936937390235cb06ef398b805d24c8c56d2252642417853236723b5adde9ba118b52f07aa5c0bcd9bdd13a6905e6c6e7593184e52052aa32e41314970a6c27431c315a16aa9171b865a574356408d8b4a609057192f66472a632afd56b4b6c81cca560b98ebfb74e3dbc8cd9b6716f9aa52f31e138532a6d2a2096bb6dcd53eddc6d9f6f2362c86b676902174be76a7500d52e7ba2ad1a8332f0bcc9107bc6d1c9b07999619b202da823745261ef5d9496a732a68664f1c271824c43ac68b21b8a65e16099188f1294643a615bd3⟩
def b495:PLift (Impossible (0xa00008010100200000000000000000000000,0x20022222a2e240000000000000000000000000)):=⟨k 9 6 8 0x216a1c853734d308413955a217549a6675e285e3577a4d72f0b45155ae341cc16881bc99cb3⟩
def b496:PLift (Impossible (0x800200008010100200000000000000000000000,0x20822222a2e240000000000000000000000000)):=⟨k 9 6 10 0x93641d3804a7216b8e593b4eb26693658e29275ed74a24cce262d53312cf672a77b3729eb37722af1687341bad5273d505354418253ba072f0b⟩
def b497:PLift (Impossible (0x200008010100200000000000000000000000,0x820822222a2e240000000000000000000000000)):=⟨k 9 8 13 0x4b8b4599885c512d1509c6c34c20c13009de40d6a734183d1a61b2258ae0d3723b6609938b32ae09d289273369de25a3f5f52ac112c6aebbcdb1cb04c9d26a1e244cadd8edc26e371b7437a0f0b0ce12d2b7b0493a73c4b71288875a2e1253710669f54afd44694ff6fa8f34be520330434eb0ba6f33cf2311bd345527483d9fa9568f9ccb0b6a5b38c99e6ad4c528cc598575342f39b6c7a18ce6db1e8675a6737d6d9ad1cbb1ed3076b310b03548f0aebf526e0ac249ceda660aa42585b8ef3848640b002138f95bb98e599b3⟩
def b498:PLift (Impossible (0x2800008010100280000000000000000000000,0x20222222a2e240000000000000000000000000)):=⟨k 9 5 7 0x33324adfd2a1ec9b2f29867a86fcc996841ce32d5d422cb4b⟩
def b499:PLift (Impossible (0x2800008010100200000000000000000000000,0x20222222a2e240080000000000000000000000)):=⟨k 9 8 15 0x10a57104369827b2f1375d5ea7168730ac201a4dc2b4b087f774c1243a78b5d868d091d60961b24260d72ccc6c365e3d5d5704f524a07ba529a97508d2d142b04d5137cccb7aa1ffad192204bd2d113f482b827134c68861a28168dd794ff2242725a2fb4c14beac2d39e2d4a7caa5325ead868773a02eb69a6a4e977311eb3c9be0410d4746c960648427c4cca70464e169ccd33467a3e3aac535bf420ee923a74e4c92326cbb98b0876e9da5969e493cd69e223a846d26ee62c3acabacf8a5da99b4cda19db270baaff22459aaf19c25863879568e1f75fe76b4e71b71be3ed4954935a7f9a6fb52cdcb⟩
def b500:PLift (Impossible (0x802000008010100200000000000000000000000,0x20a22222a2e240000000000000000000000000)):=⟨k 9 6 9 0x36d6dad4f4eb689f078b70ecc4a73b7074d10f4c068a294ebbbdc66ef4e872b39f554a72c86cadd3126a7a6e94a62cd95569371b716e0cc9e2d4274a24154cd4b⟩
def b501:PLift (Impossible (0x20002000008010100200000000000000000000000,0x820a22222a2e240000000000000000000000000)):=⟨k 9 8 15 0x11a04e46096a97b933d4fdca56c9a1e2648a511325dacb95592d1f76910074dbdca9e03325ca1e16f4e92e9322e63b4ab02a5619132692993460ed11e8cd6bd0af614af402c8863a52e3d2926444d2b5c81ef42200f06cbe47a39d08e5d970ca15a960a85c2a86e9eaadb44d1dad83a4dbb300b31a53ccb9c4992e712c2e15944bd2c53400698eff38126481e291a1e334d956d91db081663123675b6ef11506a12528cd26dcbb676b433d7ef00fdcd2a80b3⟩
def b502:PLift (Impossible (0x2000008010100200000000000000000000000,0x20820a22222a2e240000000000000000000000000)):=⟨k 9 8 13 0xec90d01984a52afe8918bad1bd704a653bba48775e0f76dd049485988ddafcdd7ca4c71b244b6cbd7b60f752126a2af16a32c6cbeaa27ae9404bd7c0dcb608fd9e1629a4fc6d4a6296e68a34334fca9d355524a30203274ee766370aebb0d14b8caba2c6efda0c890169ceb76f4d146e771b40f6552e94475bbb6753449eba5148598572b2ab932de2978304a5fbc03e32d4e592d27f78a5db3bde90dc2f143bba729e121321a4f99489dc267850bb5d6ed95aa3380c6023343f66f4fb2f41db873192d9cc3c52db9f6529eb5e992d3252c599b3⟩
def b503:PLift (Impossible (0x8010100200000000000000000000000,0x22222222a2e240000000000000000000000000)):=⟨k 9 5 6 0x13b40f0922f472b7188c62358916115a3d440c7c3⟩
def b504:PLift (Impossible (0x28008400100200000000000000000000000,0x2a3e240000000000000000000000000)):=⟨k 9 7 13 0x196d9196870c9b1621c2e6eb5417299c2506ddee2593ddaf5f54c9d5384950b9a3198271951d3371ea997d58259106d537a7ab641e61b6eb8f0b9cb3453b8ed2e5d3a9ad5814775e4da4fa205cdd2bb208d021e66341367b802cc9c67cf0e590b9c8cc6e2d06775c446417cf2e703fcc6499c929904d4333354269197a9a2203372a7bb6cbd51e9ea810f3cdba59b4a9032e643⟩
def b505:PLift (Impossible (0x20008400100a00000000000000000000000,0x8002a3e240000000000000000000000000)):=⟨k 9 7 13 0x124abe1c6a04dc56cc134e0172a3c70acf1419b6607b4d73e13ba0c4c80ee75dd38cb1ecbcb8ad064e769f8d669dee100732cb53ee789d20c539b803db29c52cd4e836e93c60cf1450e6e1599932cf8f2618b9ce90693c7c9ce746ccd7c8898728b860f3a2c87106b90e38f4624e908493b9cd90f4d174d5975e2ddc78f422623⟩
def b506:PLift (Impossible (0x20009400100200000000000000000000000,0x8002a3e240800000000000000000000000)):=⟨k 9 7 13 0x54b6d9ef5c0942b114862a37e135a789561b3486b92ecd9558b4c768f18699321a136db6783009462476e96acf96b772e36d7a643bae52b35e82cf868917bf97396a6e9d53ac39964069d64e2f301abdc4990c4b49a07831448d82819243843d49d3551683⟩
def b507:PLift (Impossible (0x20028400100200000000000000000000000,0x8003a3e240800000000000000000000000)):=⟨k 9 7 15 0xb3646acd42f8482f4485a7c996487666c1adcb7308434cb2d062b20b455c83396673418345de9bc1682189773406cb208ea8b2073547883354a82035c8d53e168391a274759b27cab36444d02cf212eb35cf0830e214134513f8567934bb9923364d478f50f804a086e3⟩
def b508:PLift (Impossible (0x120008400100200000000000000000000000,0x8023a3e240800000000000000000000000)):=⟨k 9 7 13 0x736c8991db058f36cb7713e2275e67370b5d665aac4ad196461d3361a247913e475496228c0d490663443ad8182ab35271b160996e8b4dc4f21e2348394d15975271a8fa6ba6932b0d62ae9a56d9d03ce3347dd11997314ab16b8916689068b8c89f4da9a95dd6a8d588af4cc98ed4adb2f490936e8ac62f969536e08eeb⟩
def b509:PLift (Impossible (0x20008400100200000000000000000000000,0x108023a3e240800000000000000000000000)):=⟨k 9 8 15 0x939a27bacc688526ac4396597107abe3c9c609208342e5c6b93581e10aa565ccb2cdd4e63689965011fc173458689131ac79ee66ac84f46e68736a7920dc229cdc9128b4da25031acd2343b5098ff759028907cb934bbc0f76f777a621c68dd7e391fa6a6c129b2500a417361e48c6c9add79339b058282b9365a04bcc87fb6937969588d50636933712b35700b50fe4fc2a40bcb04a09e0110cb98f365f38240f50d4fd54796d962e3cb9d2ae38990d538d64332669e6526ddbcc4ae36b2f3391eae18b3262346f818523d7420e12238c7988e2b⟩
def b510:PLift (Impossible (0x28400102200000000000000000000000,0x20002a3e240000000000000000000000000)):=⟨k 9 8 13 0x8ac504396282848d089410e26b4cf3442368f767578d21327ead1d80b4435c345071ac9a34767559072f1716f355b0f17cb421af550e41cdc64942d5f3a138c1438440662a840a24266359e64ec52994b73f4f7372d43b341ee6113af0abe0360ed4e1f2dc9ae4199ad127566b6a886258a45681566d93dcf039e125c7281b26afa240cb4435a138caa481734ae525c06663⟩
def b511:PLift (Impossible (0x8400102200000000000000000000000,0x20022a3e240000000000000000000000000)):=⟨k 9 8 13 0x2bfbcac4c6872dc16f2b8391a0d1a7eacceb6ed72b1330cc41b058d0b68f7ccc10b3301cf09de64ea1ce83d4c75fd423924d12d018d2e0982b975e092abc127c55273d51ac726053752382454e09eec31b4a36260a3460581cd8b04f844611612e5dd22b1ee330a341ac9a201a96add6caf431c8ef32001882cd9e6476a911213c5eed3139759924da44c5896e333a7911887bfe4882b24d09b45ccc66ac7c8d2027a2831ae138466410c70a3926096c4d476b5cf421116ffe839439a896c5b8dd4c904b62705aa50af7b24da72fd6ccda2d2dacc6934489350b1a26e6b649896891f8017c773059efacd2dd80b2594d07231c8df15b95125b1481a703⟩
def b512:PLift (Impossible (0x2000088400100200000000000000000000000,0x20002a3e242000000000000000000000000)):=⟨k 9 7 14 0x28d1a9ebe2ddd4f83748b34cf93d70516739c1ba44f6b5474a77f9d8884f4d2983d9e167352bcace6ee331e98ed4a0b30af72012b0f6b6ebb33dba11e9f2a9e09b9ba4599b3e54bce6c17d3443d701b25280b5abe5a947a395cef136df45b9dd3a4c2cd8bb5b05935eb98cc6d3632600580acc6a11827485796ac68e5953⟩
def b513:PLift (Impossible (0x88400100200000000000000000000000,0x2020002a3e242000000000000000000000000)):=⟨k 9 8 13 0x349578251aa3a49b1a6b290d2c556f9e654d469b1470983ef2a3152a6495e78d3f19ab3a66996c829f309ba3455ba10b305c0632a7792a24d2a193308482f9794a99a559a8d89a6796a1046f901c28f99cd32e696e08c5984dd195351a8416ea364b84ab72a4e05705a8dc228ceb7489d59590a3e78a84d96af15598b3d00ae7a70c60b994115c90ed7495331854178bc404b13056a12c063e51ad4785fa65254f132aace5254c0683598e45492d32734f845f27f69932a6158e436d6e0626dc2d36b73327497af0582c179256c58d3⟩
def b514:PLift (Impossible (0x8400900200000000000000000000000,0x20082a3e242000000000000000000000000)):=⟨k 9 8 17 0x2b5cf03e65694be531d9e8a5535f815abc6054d5d6da284a1fe30b549530db3cc6313eb05a2c2279028052301dc46f9316513a50e35629b2d52605680c59e391b8d5384cb45854f1344a9c251b96134ce14e9a4c0d4bc982a5e36a065a859c8d39ba5cf2af88d4900a3d9983796a797852e1f2739540c269720f935e9e031c8eab3c8009a7c800199d303681e03967939a4416eb90e1f341aa5c072feb65454a6b9ead2f0da2cf1e4a5d2b9e1dc53e301b64ab138b0c2b1281c8ceb3cfde5942cd303c61505e92ddd6a99c2cdf64c4c14bd6938b5d76956ec12844e640aceb94957da73d96ad7e275b44b11bb4640af540b0e639196668e90ff0934b2c73ac2bc2e0b⟩
def b515:PLift (Impossible (0x200000c400100200000000000000000000000,0x20082a3ea42000000000000000000000000)):=⟨k 9 7 12 0x16560dce152d72a7b72bb66be20e3b60b54f852cf2caf4cc739b4c809ca12964796509cb865860af30e62930c70602f3f1b53b9b2a6d3105ccd95b9c2c09cdb6436b50c694db6989cff25b9a8f76c1cb98f36db7359695744a039b2d7a15088c4a20b058af2c52a08b4ad720c139cc0dd72343094f73f7ef2b75adb0e9560be187b37c1738272358b52d96a9e600b39b046251993⟩
def b516:PLift (Impossible (0xc400100200000000000000000000000,0x2020082a3ea42000000000000000000000000)):=⟨k 9 8 14 0x32352ffac534caa7dec5b2d818a8f0c75b6a80b8cfbc094d6d2e695b6698632a63941a008729aa634cf305f1c2d76d33dcc50f148018219d28c11c972c8299cc132e193651e7f5ee6c86adccc9140078614729c5b9fdf152901eabd0798d30632dccb854f472b0356031216b94bd4688ad46a1701c674e1b74381a615dadba2520366e774c3cb8826a0c6cce72f5d48106edcd52835b9f7f3188c15350f49cd866cad69532242ccb77b5aa38acb31444daf45b415c25eb98d2bc4a5536aca5f846293639e670da6868b658bd79d676b6e63ce0b⟩
def b517:PLift (Impossible (0x2000000008400100300000000000000000000000,0x20086a3ea42000000000000000000000000)):=⟨k 9 6 9 0x196e9d484009c85f05ae4400f50ad1e2d1e17c17eb0470632a6a9c42f444b5c882acebf52bcc5568f938e07c9f2f1145983fcbc4978f900cc1f3⟩
def b518:PLift (Impossible (0x8400100300000000000000000000000,0x2000020086a3ea42000000000000000000000000)):=⟨k 9 8 13 0x5b4a8a0191a655b8f14859c0dda3014ed01996d00bcfc708324800245925153901d2d0db458569582d1da55e6578acc36d5516043ce0becc654a46546cb928e542f010588e3225f7824f8f451950698973fef2a0d2abecfdea0a8347196d2a2282d16e7c5211f5b977947ebd19d609fbe4af254a21115d29d08a20acc41784e06c5490f0d7149766a193ae79a646bc8aafc78bf7c6413aca98d2160b96d2a608f14beb91873b5adcf581a64ef56153f57a623ee6a90bc495217897520b54c1f2169f6608f323aaf268ed2a08e942a8b0da27af33af92034726937b993fd0f35da25a920cf2a72a481a38c8b⟩
def b519:PLift (Impossible (0x2000000008400100208000000000000000000000,0x20086a3ea42100000000000000000000000)):=⟨k 9 6 10 0x1571eb747f3e4e830e2041309a478256e7dd8a99d2601d7f9e48718be4857090a818d384855ed82310d6d5674e20723⟩
def b520:PLift (Impossible (0x8400100208000000000000000000000,0x2000020086a3ea42100000000000000000000000)):=⟨k 9 8 18 0x94e844f8a46473c36e8feb15c4e2699b8f126411f4e5e85192408792a2c51a1e83c61de744960c8cdeeeb6a5ef484a8f40f1798a478f45023afec17c2057d19382d36ea90cf21c6a412f3a4fd311931a61345bb52d683118c0785bb85180cda63b4697c93e730f179ce408c98204f49ccb4d9b29a16623918a86d3bf15799e608c42351c260417d9d105f58ed3e3701fa5e6bb589b8e0c98d384856afd7b962025ef0911c0e4645a64165a633eec4f480a36c871a8cb6010c6996438e7aa3aa5aa1ae740b69b9d31321e24e8820feb65ad410cb6b71a91621a90344d439b53eb91f73⟩
def b521:PLift (Impossible (0x8400100200000000000000000000000,0x20086a3ea42108000000000000000000000)):=⟨k 9 8 13 0x6290153a766034e946fd0d086b4d86d51061bc962fe8eb71a77c8cabf1ab42a029a90c34a80a6b479962be15146b3390b374675856bb7c6813925fa0f82c2a7993be8b0946a910a7ee4072371ce5695cfa9271ae5cea4f4b05857635c9395e7bb44685a0d1643b2f2c4e37eb1a84c8cab61b4a75857337433145e4015390e3d5fa82d591a0d668d697ad5f5b469f443766bb48e5b64696b4dd2e95a7eb17d56db558c5c6be868432af5740b20009034719e588f254e0b269718a0f2374a28f3fad06bcc8b⟩
def b522:PLift (Impossible (0x8040102200000000000000000000000,0x2e3e240000000000000000000000000)):=⟨k 9 8 13 0x1ab84e5d3de6c0da6c2670ed3a72ca970f80da4369da4c98643bf8a2c448c6bdce86cf882d06832171c235ce7c6a58b321a4343996dba367cb078d34be482745d410160964dd65cdeb92c128a85d697563556a5653c499a0d112debd4e4d6e29625791a78a9e2307a5e658943d29fa375235e8ee81395c52234464ce47c38ad96e9e0935ba0e643448fb8b1b9a5b17c93ee591666ce5207f70f8236912278c52d27364441ad4779221a64348989333607247c301aa40f05845afc900edd0996d76f57930832e86035b9699a3dcb683690c6b868ca9f00b9ce1c79d911c3d1cac301905926cbc0d0321803418ae9f5305fa41bf510100312feb⟩
def b523:PLift (Impossible (0x8040100280000000000000000000000,0x2e3e242000000000000000000000000)):=⟨k 9 8 13 0x1151038334a827120b6c853ed5000fd5c6dcd66c0e11780dcc8e4815db2047b902bc9f3326458a592242ddb2ed3f49930446dccf25903953a50e1538401a6992af59e1866ca0723faee6259aa5e356b0247eae38c91591e92147afd17382f54ca94b9c7812352f065b6f80ba47dc69159ada50e1d634019572dbc394c1fa0024d764f29688ca60a65e04073e1c8eeb⟩
def b524:PLift (Impossible (0x8040110200000000000000000000000,0x2e3e242080000000000000000000000)):=⟨k 9 8 15 0x7ae882853b9a68253dc6d9826cd9297a0b88335b5667e971ae7c39cb9de52ba95a88e048d52acd1d5609714b81f3d447ea64ef3c99023b1a698c9916d9948b20b6591e82e3d7096eda191b9d2a1e55d24da5c0af3b4ecb9af513b0fb98976984a1d46a7ca8d202928d511c8c526aa3fda23d1aa7689255d2e9679fac209a5c91a0f14aac86825c1783f52adb9223efe4cd64fa0598379d1de6462304e91552a0e0b226635c80806851bc14709c3e0b04abf091a2e1fc02b4869a6df28253e532711a87aeeb⟩
def b525:PLift (Impossible (0x8040500200000000000000000000000,0x2e3e252080000000000000000000000)):=⟨k 9 8 14 0x724ef1a4afde9491aedd3a6546f001c8db996d03a95528d3afe9ca56cb967a9878c89868a5c61cfca461b748cf952e7d7059b3c540e0b905a13215f264be4e8fad72b93ae88b345a4d036439c8debb535aa3781d6a38275a6ac5dab1197c992deb455c88727693add6f908e1c8c954801f12869dd7b9fcab2cbf29532697127530f292e96fa9931035e2cde244586158964a55a53e4cd6d2b5d068f15048e523400caeb0e7e933fcbb5fbdb6a032e03bad16a07663779188cf3f46505913⟩
def b526:PLift (Impossible (0x8040100200000000000000000000000,0x2e3e652080000000000000000000000)):=⟨k 9 8 13 0xe546eb9da212826c8a2417a2769f045d7ca35cb25d36ecb8508b372d73f216528f06fc50b4cc14978aac36090b3b2e76a537166890f059d13b261358fd4650c9e3565fa4db8ed7af56eb2556fc97a783f197385727dfa8126c1670c8e268f342d1938f2d22cc6b05f23561856ab68b9a636f69baf0196a5a8df56e61b7c75fbb7c327c0b342cd9b250bc84b1488517580e5654f85cd72a5d56223074a15e10839828960a7932fe8dbbd02fd6aa9faa5cccbc19e7ef12e5307ea1044e0bc44622246637d4a8230ad725494b4da7848c4665dd68b737365e76c8738236688968dd62b5bb89c8980e6b⟩
def b527:PLift (Impossible (0x18100100200000000000000000000000,0x2e7e240000000000000000000000000)):=⟨k 9 7 12 0x12bd78918351369244ed5cab0dd2435af39bc311c8d97a9a980f31ad94fbda6431047694ada68f33182d12e0b4f8e761a22a3cfabbc89c78d5a1649b4a5ec33e1aa9caae97b82d6188c06b1da9b5457e904a04ad96872098e05b502b8408f9693ef0a237489cd3775a27c23aadf49d6e6b41c93e7a6ebf4bd6d58730da87f491fe9bade886bcccb⟩
def b528:PLift (Impossible (0x10008100100200000000000000000000000,0x12e7e240000000000000000000000000)):=⟨k 9 8 14 0x5648ff503c398b2b2d4e103c36b5f4902e5843074b58606a664c36b97b23d049d42b6b805b287761d6484a659b531e6cbe5c23b6bbb1c36b1c79817d42b2c6a6bb611bc79d71d6a16d5d0c3691577421e31d76f560ac71e754d7ca434db2ce1ae524c0f302d95845695fa6e92696dfa82ba7aaace6c80ee75a002d948a8665eb2dbc1eaebc169c07cc87e9baaeeef0f9838af1320d43be91ebe49b3c4dd6eb687ea471db5da8417836accb⟩
def b529:PLift (Impossible (0x88100100200000000000000000000000,0x10012e7e240000000000000000000000000)):=⟨k 9 8 14 0x4da5c24b0ea6a5960ac34964122ad1a906589ff6d96257a6b9b265cc1de58e647cfaa6bdce1ed3c0c9eb4d9c0b311f258e8b84659f38acb6a2a37a5532425e8472384c9eb431085fabd5a74885d70c7d916e6413c57caa345bf05064b2725da756466a55547585996d5c2a6d2274e0eabb246515ccde769b27eb04b9606514f5d36cc992a6d82226192d36e14cb79b53d31dbc24f0a1da6598a1ca5eaf9cc0a31147cc0b⟩
def b530:PLift (Impossible (0x2008100100200000000000000000000000,0x10092e7e240000000000000000000000000)):=⟨k 9 8 16 0x227cdce0f94f9256792e02e6434da136cbe52e72cf96e084c210508faaf27cf73cb52b7a59041e4f99973582d4bd8e644bbdf4983e57a96691a864c0464a7ce2b09a1462586cac991164af5aa7e828c4534d32db9a5f8a24cc963d480a8a3064fd42b96a5f6432cc862870d0b5ac72e78384c52d32de9d64c8f98175932253ee20ab63b441a6c94fbe93a5b44c0bbbd176c508ccb070b5dd0a4a1c3e1865d0dab⟩
def b531:PLift (Impossible (0x8100100200000000000000000000000,0x12092e7e240000000000000000000000000)):=⟨k 9 8 14 0x292e4978d1105ac74adeb252ee347a303dd2b5447838ce0112ccb314eb62847599a618347abe575b2543d57a6d5b4d16f594222c382bd5b51f218606e960f5d64f9e0cb9b8db6a0712c94a51f1eac9d642be8c88bf487394a53a7aa4b8540f799643948d750a36840503492c7235ccb3c8d1462d3e715fd56da06c31b963b69264c72d4203dfcb0ed348b0193819a8f7c06469a67bd37ad3690f27a3618f143bd93c8dbda9840e1eb6dbb91e645a561b494a3749666e29b2299f4dfd261b436d36c7275b663861b6d71d584dae7774592a2cc860c9aba1c8c0b⟩
def b532:PLift (Impossible (0x9000900200000000000000000000000,0x2f7e240000000000000000000000000)):=⟨k 9 8 13 0x5b5eab68d3e972f59d72bf477b96c9616be30da278d2cb64d361e126cb1964e9449a9c2ad0abc69cd86d918fd58ca5b4b589d7154c8b4fcbf01c3ae47ab870db27e1bd2a993c869da7cf3aeebb4c9f085b64eb4cc4a9850cc72d53e7026a42b521439f56034db845a185ad9400d7d5c1dd72cd521c1221b40c79669ae517918fe407a578aa7c80b32c36972c95365e4f40c78f067c05f387006e3⟩
def b533:PLift (Impossible (0x8000900200000000000000000000000,0x3f7e240000000000000000000000000)):=⟨k 9 8 16 0x36d87ef0a3105da9ad31f85af8e9e24c13992514bbb32c98745e475c8e532763f95d6390e31fca4feb89d603cc8a528c69354294032e0bd50252bae6bc59ca6d2bd4bfc99f14e67405c8f14232f531c164b3991dd6d5b2f8839805b45e703e69aa869519321e5e9433e25191739c80eea158e07fac0c186505b2fd624ca0b52e9265f42371daae4c607a85db2ae32e7abf7ae7c48d4bf5506782c56992803007aa8a0de4775cb3⟩
def b534:PLift (Impossible (0x20008000100200000000000000000000000,0x2f7ea40000000000000000000000000)):=⟨k 9 7 12 0xdbcb5bbbd0878b048596e83cb0e1244f5da8331c0865cd069854a7387a7e2c2246a659121d7961c12f53a493689a9f907106496bd0e84300b439c30da2590e466be7ea6a152ee646e536f05aa01293826a9b244886f4fd53883436f0d00910c79e8ce6a8b6c1dcd6ebcaa8c12f4da9dade3c6da6cdcc878ef1ebfcd4afcbbace6a8da497304b734ae369a7c4864c556814243ce0b⟩
def b535:PLift (Impossible (0x88000100200000000000000000000000,0x20002f7ea40000000000000000000000000)):=⟨k 9 6 10 0x396b7753e884c8f5645b3954da6463c69acd51c2646f4e5305ab05c9b9db13e56a56533a513f93836a91f2541d7c950641a654d46a8a6e752bd35e9ce6b264d9cdbce47299cdbc1a7c3⟩
def b536:PLift (Impossible (0x8000102200000000000000000000000,0x20082f7ea40000000000000000000000000)):=⟨k 9 6 12 0xd94104c20779db81441696eb5a8f5cc3660b9af8ff283cb6490ff3196a41b5391b65042b8b26a34da34c5652258274b82e07cb478c3a9a8d606a0564e958ac84a82cd74663eb⟩
def b537:PLift (Impossible (0x8000100208000000000000000000000,0x20082f7ea42000000000000000000000000)):=⟨k 9 7 17 0x75a3c2e5265ee97993d4c6eb4ea45b3951e40cf3273a5ee647a7ebc3060255d7e4b252b5e72ac0c9b2d8646636e6b912e65e0e0057c8c727d07344b8320bc18ed63e2b82af056b5b3072a701e7235e6eb5e863a1dadb5c03cdb36c7a0af960cc98d38ca6d8386d2a6346ad33eb64d3320681cda9a4c54564675d5f73⟩
def b538:PLift (Impossible (0x8000100200000000000000000000000,0x20082f7ea42008000000000000000000000)):=⟨k 9 8 14 0x3d7b295c67868e3255e0b85e4f25af2a6a35cb4af96fdf00e996fde1b4a9c06acf2ccc6923350efa4d7957d1fafae82a70079f67432647ddfd693fdc6e256a36441079f0e3255db691c69b2de16b3ccd5c07391bd3a1ea86d43daa9c6843700335ba41c2afcb5b83cfac543834f478b528a97ebc4e618d4d07e50b486e3679a58a953881a07a16c50830e72339ba1442b7791d28551fa5e5eb0108a1b8c32e679712079c1783⟩
def b539:PLift (Impossible (0x20001400900200000000000000000000000,0xaa2a240000000000000000000000000)):=⟨k 9 7 11 0x1e6b51d7c9a65c84a59493025631190dc568e5b0d9a1de852cf554ba119f1569d8fab5c9d586f0e7d17bb49b92479e2c779bd5e1791d649b389605fa8f721b6076b9285a6a4f19a217d913f94d0eb7513f94d04bb2e96f8f3c16896275f57c36cbc5e1ac4ecbc2170b341212643⟩
def b540:PLift (Impossible (0x1400900200000000000000000000000,0x2000aa2a240000000000000000000000000)):=⟨k 9 8 14 0x20d6c89345664cb9f097cd979815e2a1317c5be78a158d39714f26ce673cb1cb16b9256ca17b872d19f0a98ab81ab12c51b2b9efb8012051e0939723bc990abc8b3c83670a29229313324faf56a362922cb20a4cf367b1ac7a3e59957bcbd147210b3cc17c22ca72462598d3284a41dacccf2793bd999e50b3ca932a70d9015e7abd1b033bc1eab28085a9247eb84a35e82c42c11229351dd72a6491e7b021a2c3e257ac0d9284f41d78be7b0c5a2c92756395f3c86999075658f3951395072c51591252bab5262b652a5db2cd7315b276f4585165144624d0b6ca275d835a744312feb⟩
def b541:PLift (Impossible (0x11000900200000000000000000000000,0xae2a240000000000000000000000000)):=⟨k 9 8 13 0x428d076bd7691db208e34c06435ebda52b00435eba500b1da778f5ed29582509efb531206980c87d58ed1ae2af5c0b4807a2511fab3ce82a5a91c69826d6f1c86f588c4996d13871eba364dd449a3674ad86934aa1a2e142921510df1d10ebabc58062e846498398051283c8d927789213d6c913febdcd36e5af4c40ed018d321e2b268842170c612cda9a8d4cf08a79344bb90091ca9df1b62bc6d91f0eeb8db27e38918e36f1c1de3d3648b31a72aa972d38f3648b74a3ad92624681a7f5925833056ef15426e475de5e85c2034df6bd7de41192c1a9c6d21dad11f0c16d90904e404b7ac0b⟩
def b542:PLift (Impossible (0x201000d00200000000000000000000000,0x1ae2a240000000000000000000000000)):=⟨k 9 8 13 0x236f1cc82c949deccc92f4f3c58e391b2ce36f9f8ef049aac1fab21e278e77ce6184396124c9c603b54262b331db6789076f96e3b4ae70998424b3b4c37f3ccba88604c1c9a3c9cd6b9698204bcce67a744c1254c7fd3116954c13d41c6cd1643d182c961651b7cb7a74146bd1e973bcc09c6d63d9e27f220d432709025576dac70bd2951be1894238de62ceeb85eb8ae0c5479810547b812b36d931c28b9dab90265c548b3de6c98dac316e94cb2f5c4951ad439b2449a9dad1097510c0719de28f3f96ef078d4c97a8862c32723⟩
def b543:PLift (Impossible (0x21000d00200000000000000000000000,0x21ae2a240000000000000000000000000)):=⟨k 9 6 8 0x3b2736c9a3eca1246f97ab4b96a923bd68fb2f5231e7ea4364256435eb849507804ceb5c903381791a36882b4783⟩
def b544:PLift (Impossible (0x20001000d00200000000000000000000000,0x23ae2a240000000000000000000000000)):=⟨k 9 7 11 0x63e7d92a449fade44397136442b921086ccc99b0d212079c8d5a69d86b976186c176a7948cb2276a795d739904dfd7468421f0d1216a5cc082bc74248c5443b70a5a39679f3c85d675a4d2c892c6f37c841d60b4f2204990c4b⟩
def b545:PLift (Impossible (0x1000d00200000000000000000000000,0x2023ae2a240000000000000000000000000)):=⟨k 9 8 12 0x2669264c5e0e59247949c1f0d1c536cf8008c30ef96397d90a12d19536ccb0862d01d2746a3cc9df8424b0b251b8475b8f17323cdcbd4e138d3ac68870c544b807275a2c2064c4b91bad211b4092375b1b652dce0252464cc175ba3218ced6181136f910de723c18ac57d4e959dc46db22d341a4391f0f125475ad435be590918966335be7d2db3fcb0b94e8662e40bc02a789658785e441469b71f2c848f07ab842a2ac9c6755cd3486b0a29e246fd24e1091f0e5204ecef12b6666509e7f530c291aa81059d9e19533aeeb⟩
def b546:PLift (Impossible (0x1000980200000000000000000000000,0x1ae2a640000000000000000000000000)):=⟨k 9 8 13 0x12d3e60108dd6494672c264e6e344662491c34db0e8cbaecb444ba32112232cbecfd18d531478934775e3b270f8baa09509e7c78384b6bd73ce0fc665973a521392ac4c8872331af42a6a1d6dd108aea21329198e723b68b513b5e9c04b90e9344641222897a20ae188c6982469e0f939c1b032fac09aa44b993e48f39f1c8e73e70e153c4c8484739a231a603⟩
def b547:PLift (Impossible (0x1000902200000000000000000000000,0x1ae2a6c0000000000000000000000000)):=⟨k 9 7 12 0x4b446025a8d36c1d964b528f28c4a1e780b9c2d1ee464b27cb6464e04a17381a94c3a32cbbac76a36cb3d53e3c1aadf3f9e448db77e1c6965a334688b6d29d765b0e14687341419d56c869893833b996d7a60b444afab0267934d80687b76bc3202164454da4bba160cfce235198291c16a4d1af1bd38021a98aa126900b263c71939d775a0d91bdea317069f5603⟩
def b548:PLift (Impossible (0x1000900200000000000000000000000,0x1ae2a6c2000000000000000000000000)):=⟨k 9 8 14 0x1131bd45ce97a8478d1466383b2cc6f52662854502302649322cf51e4a8c4133cd93f1d2c2d16abd5b53853ca8cc6a90889368a19d93d62301c6de1bd59772da65d5cc7ae8cc0209364fc68f5623446765fa8d0416dc1e37dbc2368d34674a240e1250b32d26c84aeac098ed42ef9eaf03b7841109e831824c40ec7b04c408e523a251be4b90cae5012e0a6582d3a42ead93659ed2672d42de69d7e37ac9494480b4b943ab4e64bd5ccf73404b99750132ced781aa44e6aa0cd1a6d0cfc634c0643⟩
def b549:PLift (Impossible (0x2008000400900200000000000000000000000,0xba2a240000000000000000000000000)):=⟨k 9 8 16 0xdda979e549f2fb7de252736799cccded6dad667034078a4db9331ad598d80a4cf285d46cd25c21ae5e736596afc464d2948ea55e5a1331b658b699965e9eba902d81a52c63b606d6196a4afe4b5dcd536444cf2942e7b9b5b835a8202c7996416d90d017d49c2a8025ee79476b939cddad22171283cc332c71cb64bc2ab1f2f8f950bf2c935b936ef3c261d36f95b33e193f4c0526a38c9577a74c660b7a67c1da056ced69900f94ce649a3cd2998d2cce6de998d9cca3c1c649bd9dc79715b810bc62b6aff2e06c3⟩
def b550:PLift (Impossible (0x8000400900220000000000000000000000,0x200000ba2a240000000000000000000000000)):=⟨k 9 7 15 0x1d335e21a2b20a5a21467c6a9420af114d8695350e3c509aa694f14d182a772a45336b3742c0196ad4775e28449b24db3a079b2aa5c78f91f1cbba7af76e052351ed426991e68b24e29d57299a0cf65696be959754c4e19be66d9685ccd129af242601588d021eea1878e0b⟩
def b551:PLift (Impossible (0xa000400900200000000000000000000000,0x200000ba2a240020000000000000000000000)):=⟨k 9 5 11 0x14d9058db6591482390f331bd5679a6a20291e01705d96c108a70c93af20052cd2b⟩
def b552:PLift (Impossible (0x28000400900200000000000000000000000,0x200200ba2a240020000000000000000000000)):=⟨k 9 7 13 0x435980055cb3db77a7347afd5f2c925b899637512f6425eaa17ab75bb4584dc46c3a271f65425076fd0463583c5d4689d998ed02badc92bec825088697ba50a4bbad0230db6896234549ad78b6efe8a55e5bba6c7c4dd6cbf24425ee952e153667d36dfe5dd226045cee39703⟩
def b553:PLift (Impossible (0x200008000400900200000000000000000000000,0x202200ba2a240020000000000000000000000)):=⟨k 9 7 13 0x52a4bab39014e1e599adb1e5d8b52c3aaa265528cd178371824c6826736bccc6b90f3e552622f207de52988f4b96c35ad76e0662a5c7a2ea586366886e495ee5d6df146d90b8a577bfdaa583b71d290dca955735452cf56c925819a221b899aeb58bd1213aad99aa4852cb3d5ac4a2aadcb81f6545139ea8338df5345d8e97b6d172cc6b⟩
def b554:PLift (Impossible (0x8000400900200000000000000000000000,0x20202200ba2a240020000000000000000000000)):=⟨k 9 8 13 0x8a538148b73e2d7e9c622c255ed7d90124e079b60e7cacead0b34272ae052b5ccdae79f60690a062952e2078c16f05f21e4b1c74cf2691180f12a171b658111ca07d942704d952fc3cb9c3a1546c15732dc838c1a139580eab591079e38749a85b0e8b2a6eae036a102b135a21d3794d31f26471b2a5f2971ad68e54c84335b8c72e09865c9d4876842980e55ceb6b90f3ecc1d86caf37ab4272cebfbb9e221396e4106cb720e5a0dd1d17f59ad75a2d3304c5200b86b6089ce59aa5169f0cbb1606022d6a1396635924144864fc8634c80279a36c11a0366413450e214b3a271aa48f9b6ef32dc2333966e206a3⟩
def b555:PLift (Impossible (0x60400900200000000000000000000000,0x800ba2a240000000000000000000000000)):=⟨k 9 6 11 0x246d574041609604450e5da5431ea99cce5bb3ec800aa48939013ec8b3b1ee8d440e1e2ea9326134c8960b673a0ad2b865bd81adf30714b960a5ec5f65eb99b4c51c37dff8a346e3⟩
def b556:PLift (Impossible (0x40400900200000000000000000000000,0x802ba2a240000000000000000000000000)):=⟨k 9 8 14 0x15fd1266e41d4a727082871d2484b057d8e322d16680b8dd4684b0aaa749048f02a146ef402166a901b8c121585824296bd188d020509268563565b650bcbb68a3c11a030ae2dcb65da51abe3c5a35ea8b10b51aa006fb5415e25634cd8752a78b8ba3b114c2b819cdbee937f92b8574d8bfda2c72ff6b11cd3200c46df75bdb82cca9de532eb74edf3d6ccc1656ab72a04e672ba18b8a63b4c80751b3dc59a8eeb956e1cd5a1e719622be1375c65884bb18243884c1bb8250a06096084b5ae5092b21a85e4c30b0aed2c4e51922116ddc46a88188d4af32a0898580e0b⟩
def b557:PLift (Impossible (0x40020400900200000000000000000000000,0x804ba2a240000000000000000000000000)):=⟨k 9 7 12 0x52a126909718912668ef0ca93129cdbe5ced561d743edbae6b9640dd65843744d6a3050e794a60b52e1ae1deeaf5e29102b21a77a94d605d28559d3275bcd9674582f94d03ab449eacd704ce886cb321a65c86cd714e8886bd643⟩
def b558:PLift (Impossible (0x40000400900200000000000000000000000,0x806ba2a240000000000000000000000000)):=⟨k 9 8 14 0x3124c461101295dc98fbca51468598d2bf1432644a15784cc68976331aa006398a3aa5352bc8f18e4402c2bd52e0d066f90a5354a9e0b99d8dd5c4576ca8c160b5c97179b5443484e58b3dc910abb6546eb0580dd691795e4ef1c8b2c714c92c1088877c1615c0dd42a0f3c8105f14d06f55240b9188d16e0751dd7497220eae4696385705ea8110bac169d51214646b04d8c56b1c493485e415c0dd52bd16e57b90dc82a24f55cbe904935b511206cd721d580deb⟩
def b559:PLift (Impossible (0x440900200000000000000000000000,0x4804ba2a240000000000000000000000000)):=⟨k 9 8 14 0x4654fbc816a3269129fd4d95180c7229b1ba8f301536ce3dc89eb1570c5d0bb3a0ef057185779e658e29baa8d95d76bc9b39bc52a12c264d71b9453cce66c6e08b512381e2790acf6d8d0a52033daa3baef207a88c81e494221c20790766dccf6895102f5619bcbb33bc7805c654723c5322928babd45b816a06bfda7df17b23cd084809e29004d8c59c0febafee2c44272f5709eadd7a912e4fd97a1216f791e7d6192bc4ac7aa858081bcdf3a100c2e0b⟩
def b560:PLift (Impossible (0x400900200000000000000000000000,0x4804ba6a240000000000000000000000000)):=⟨k 9 8 16 0x1e609cbe6b37c175bedecc8c1b181460e1f058a46beb326592047aa5cf84a35ab4fa7439f45a6459d5e4d320f14b04c9d722424f56e4b4d96e351fd6eaa0780bab6590722521244579050e4ecd38dce32a247ea478f16bd503a12e5087815e1705f27ea40ad1660993c14b1c1022f3244cc913c659dbc725cc49b50f3c5ae00e2cfa90a381da64680220d4e49e0859398172c12199375b0527f501bad902cd4775a93⟩
def b561:PLift (Impossible (0x20040900280000000000000000000000,0xbe2a240000000000000000000000000)):=⟨k 9 7 13 0xf9002c2497324a102dd6ecd32e3789e13d2c5eca61509f397d9ecc16004b06eba8bae465902f29021720b24872880b05baef25c01833ec80f481417eaa22975c0f73078100044b050fbad2b⟩
def b562:PLift (Impossible (0x20040902200000000000000000000000,0xbe2a240080000000000000000000000)):=⟨k 9 6 10 0x12b0c060d32418b4e723551f9c926d1061d6cab9c88e2eecf73c7b2418a006cb5468d09d2aa41ba6e4d4693109a0eb2ccd79293f5a8f8cef5423b31e6e58ad538300baaeb⟩
def b563:PLift (Impossible (0x20040900200000000000000000000000,0xbe2a242080000000000000000000000)):=⟨k 9 8 15 0x238d178ae7a104acbeac54ba1288167f55d78c1fd544072eadf30715aa3eabade6bcd26683bcab7cdd707ea82e6b5cf8b3cac16836ab0cc1f44a9aaf4393e4c82e212f254f99c94ae56eb3cc8c405b6d088345b802a6f9e6774b954b0d2ba4d9cd7bce6b9ec9612382166fb79bc22cc09faeadbad2bba675da6af73f4413ac8d06c9e0af20472ceb1e68a5ddc6aa42ba4ad391caad7d18d302c869d02d9ceaea96ce7574ecdb9de50baf8c8160bd7d25ca8b7502ca36a903cb344e5d2a8dd9c8c168836d1587cf978d96c00ba5b3a8f944ace740b05e811c33ec89556a700958ceb56eb1af8b⟩
def b564:PLift (Impossible (0x480040900200000000000000000000000,0x2be2a240000000000000000000000000)):=⟨k 9 7 12 0x6ed62eef8b2cbe62a64f165847e2426cce9b64e24a39adb5c98bf951b39b7cdd5bbdd311bd60b640cb5edd00b5523b96948123759ab5f1d978dae2d302c72c11e2d90439db897ae1f16a30dacb51bafe9643923625aa5172c98b21a8d03d4947162378e04b502373118d3⟩
def b565:PLift (Impossible (0x2000080040900200000000000000000000000,0x42be2a240000000000000000000000000)):=⟨k 9 7 12 0x13b516d567b7cfea1274b5ebc03daa39acf6b96f54be78726fc563cd07702f882b0c8976019c055ca408470e665d8deac65a7c6190e6d494b93d147571635e259c486b94a74b7c756758af5293b5b072cbd34a167c10f07636c98d0dac43add108605fc18d02f4b749d464ecb64900e789af890b⟩
def b566:PLift (Impossible (0x80040900200000000000000000000000,0x200042be2a240000000000000000000000000)):=⟨k 9 8 13 0x169c62b8d08769e2e16f5ec3c72480139aec7a55d462a4a7967aa946b4895440a992a7bb3819ad99a55b8e29a0d7bc0695108a6c5d8dd6eba11ef659a763aa13860291ca9c78514d16da40b159ac699ad41ae06a9998d7581bab11c714f0876b2ef312251268d4d634f99f25954ec4dd60ee229a2d027aef99960a5b4d3733622e2e54ba26aeabd08fc65b4cf0ee24c50ee23c30c0be563eaf8f14a8344a15280e74be5cd6190ef4a85f9716a3543d58c2b⟩
def b567:PLift (Impossible (0x200040900a00000000000000000000000,0xabe2a240000000000000000000000000)):=⟨k 9 5 9 0x86aa1a25a48f42640f35d2d119f8485888618a7cba51a42614be5cd6e3⟩
def b568:PLift (Impossible (0x600040900200000000000000000000000,0xabe2a240800000000000000000000000)):=⟨k 9 7 11 0xc46f6602781941609c78723d1c9aa64a1110ebe2c1255c0ef04f091e89531aa24705cd70984c8edf4a8324713b9ede789b1146c8d8909897258fe242647c32193f668554be3a51ad692cfd24a84ecd9334a3a8845549b057ac1589ee78edc126e3⟩
def b569:PLift (Impossible (0x200040900200000000000000000000000,0x4abe2a240800000000000000000000000)):=⟨k 9 8 11 0xc95ea9120ed80a26b719ed9bd69f0f5e220a963b8ff2c055c70a2db2f5f8c5998de29a3bdf2a52cf554a36d1016a9e2e470da4bb8114879ead148dc63586dd10522d3c5faf1414d699e0494ee84db81b78884e123804389b478d44d126a54b47f509052358f3548b354aa449ecc568ab36b97aea379c8dc665eab02a7caa528a590e968f7ccd6f5c5eac9e368f3163d38d0b⟩
def b570:PLift (Impossible (0x800040900200000000000000000000000,0x2abe2a240000000000000000000000000)):=⟨k 9 7 11 0x14b67328c8b2f305fa70f6c91da547a5448c09ba9f14b71be643e6cf05de642964324d930b38d62b00ae132d17c49e10ae1166656cff68d190b2d5e8a8e7e80ac460592f266bf4a871d8f52192f8b3e335eac821db304d9f55c6404603⟩
def b571:PLift (Impossible (0x40900200000000000000000000000,0xaabe2a240000000000000000000000000)):=⟨k 9 8 14 0xaa2d9a2085e364a14ac6b04a6d912e43b198db59390ccb3dab960037c62cc1207a70a8849e52e3b18ab8c232ed9925ce40929473d8d0847094bf12e7f051ca925c78520c88b9cb2e16e047eaa72049f00ced980c7307a2cb7053a71cd339a2414c3538678b028e956d8c0b4cc11d526c7c5e2657c61a347564521e6c34e80ba90b3c7af321489301b8d93640714b9c59cb311ae78f0bccb72eb78b1668b60879b2a80600f968041ae059a0db3cd4b1c0f352ea6b9f479258197802c191952e476cdeb⟩
def b572:PLift (Impossible (0x200100902200000000000000000000000,0xbe6a240000000000000000000000000)):=⟨k 9 6 10 0xf542e2bc3ba0c8734969ccd63f4bd2914101c4990d06e0a57d5a2d0e356210b45a1c6bc0848206b⟩
def b573:PLift (Impossible (0x200100900280000000000000000000000,0xbe6a242000000000000000000000000)):=⟨k 9 7 11 0x992505efd7e9591240f84a5e3ca1d780eb9b2b5227352fa022e80624d89c640e204bc648688e83572bd5a161b68a4f2b2a57c8f8b548700fe1b34559f14b99abcb1b47816736186032958664655865787cc076b05ee50b9ad4e217a123baccb⟩
def b574:PLift (Impossible (0x200100900200000000000000000000000,0xbe6a242080000000000000000000000)):=⟨k 9 8 14 0x52a935f0a2c2e000a02d68d2691acd2858267334950609040966b4abaa709e180c28ebbc81e56150b0603aa95852cd665f174a1c6206d0bceb85e19b509c059a7302f36a1387e508eb8b0e57f5887445b572305ea012a5799649f2ea33800a84a93865817098842b4201099735a2678552501003050bf532dab82d92230004401960beb079961b4582006d592b5f497a191f33dbe5830135ca682f15796c2ef3166c301a2dd8e1c32c97cb02eeb⟩
def b575:PLift (Impossible (0x80100900200000000000000000000000,0x20be6a240000000000000000000000000)):=⟨k 9 8 12 0x129f7c0c96a027e90260b48b703c978bdacc9be5e9391a9e611533da84e4b0c19e9a8dc8e1063d71da5c3e73902714c55af7ae0008f598ef2a407ce5af7a7295233c8c19edbcb5e0cc06081351de5eb95750f938ad16764dd68900bf5779301405c28b1af3e7eae97a63b78290167c32d16d27de824c2e9bc247ea1b5afc2d4603a1c3698a3e50b62c178f5a39af46adf6813318ed6615140b3842b157202b57d584cc24bd3d0c616f0a9e254603458184d799623⟩
def b576:PLift (Impossible (0x800100900200000000000000000000000,0x28be6a240000000000000000000000000)):=⟨k 9 7 16 0x6c2285756650b751273ca4803ac173d16d9c2d16c4b32a72a04ea27019944ddc90cc6f5aaa5182e01eca64d4407bba7018c58a58abadb388d6b8a60be71203719ad1a03cb351c67801e04521cb5747f495723f918c95a949b654723054be2d53d803a57ab6703990508e0b⟩
def b577:PLift (Impossible (0x20000100900200000000000000000000000,0xa8be6a240000000000000000000000000)):=⟨k 9 7 12 0xa8f2c68f3a6cd2088756f35d486d5d0c3242c62d9ae43ab027532d2b4573d851caa8d925e6cf6d8aad888e6375752065cacab3331aad91a35a559f1344c9b1b8db36721cb0072ad9126d96adb2c3026d9e659db3670199416237cba8109314485b9861a56ea0716366c103188d6b⟩
def b578:PLift (Impossible (0x100900200000000000000000000000,0x20a8be6a240000000000000000000000000)):=⟨k 9 8 12 0x34cf254042d126f48266923d16d9c2d96b355585bdb38352655bc8714c1727c89dc6a31573eac578786f94af8b75f3c8017134aaaa6bd2a1c644abc78c9f2a3695c5a0d249532180d16fa4b893586d5c205caf918f639c90d6b918e544327b3851950fd492c2c614ea40cb4ae1e3e57098f35fa816d5ea4331e2644e547ea67830c6ea84d7be449c2f57cb4a3b2386611974385a4fe975e2b60cbec9882e546e0934ac060b2449796531b0d2b5af141be135e40d284d440c709500385ce69e66f9e3f53500cd27356ab360ad5338a18ec614e9206588e0b⟩
def b579:PLift (Impossible (0x60010900200000000000000000000000,0xbf6a240000000000000000000000000)):=⟨k 9 7 9 0x34168887235c8058e66891d6e9f0e4614dbecef1920305326aecb0dd98ab94245dea0b866dcc56f8c7cb22038af5f574bd54b6332e538af5b0dc7ab688d68d1e9c769a2b182b0966a93ac6b⟩
def b580:PLift (Impossible (0x8040010900200000000000000000000000,0x2bf6a240000000000000000000000000)):=⟨k 9 7 13 0x15214f401734912b2c39aa34a2cb6bdf44c371bad7bc06c5301a34e583b6eb1adf2ccb23de541a547f836dba8a749e9a0382db9a8d7da7cdd681c2b86e9a8f82d9761bd6b588df2127dae7f4db2f74f5d130d2b⟩
def b581:PLift (Impossible (0x40010900200000000000000000000000,0x802bf6a240000000000000000000000000)):=⟨k 9 8 14 0x4ca658b4cb1f8b6df734e46b30868038ae862c5740f3e1ea46f6067d8d5ebc880371e6733636cd8427db51acba90d63cdd59364a3da02d51e113019cdc2054ac69c316e5ae508eb1b1856735c2d253af53073ba446d5744c2d28cb1db2af5a16b9221952f9ec2160a758566b7c39056f822684735c61757894a32c07058ad6a427bc96d285aac5725c22a755b0ac95efd05451ccec7ac1ef2a0ac5362e56a31501713c32a3d14603bae52f5aac189b24079996842b7c211656babc489e245ccb018d3⟩
def b582:PLift (Impossible (0x20010900200000000000000000000000,0x4bf6a240000000000000000000000000)):=⟨k 9 8 16 0xcbd4419355c207e09ad32428b8cbd6a4c9226a8f75e603d5ea52739032f54954b327081eb78f7b21909409bb8d385a026e974a8c557b96df2c0b3e619a221aa334b821e0f96c80439a5433da8d43cdb264d4b31fab90983c73de98ee93ab1fadd0de1c2dac33a9afb2f4e74248f2c172424c1a35016a374a960b27055adaf322183034e9c885e178d4d81951709f262bd603688127545e4fd4e9eb1aed2b5f5743⟩
def b583:PLift (Impossible (0x4010900200000000000000000000000,0x6bf6a240000000000000000000000000)):=⟨k 9 7 13 0x292a7524be0f94ca5873529f2dd6c664664f29db144a93d9273745c67d7c6046a7a78b586d9347057519b6f6b629dad82e46a394a569702786a52fd556d47f85b1464331fac23dfd7c6193218c0016a99219e4321a67cdf44644521c079facdf446462e526403518d3⟩
def b584:PLift (Impossible (0x10900200000000000000000000000,0x6ff6a240000000000000000000000000)):=⟨k 9 8 15 0x1daa40a8dd27dc02918f133b4b9c2471b60bb53aecf56422982843b5abe0a3e48518c4a801a974314e4d8779a95002ef207a91f36499794a9f29519971b686031a68b37d2d9bc39992f34bcad4e9876916e61ab7481ef4e1b0d4a325b1696a2160ad590e1428029695b2b1e73525c80f003ce33c0f83b6eb1db05c2807ae869b415abb52a6f316cef58299f4516c34ad9379deef405b240634d6b⟩
def b585:PLift (Impossible (0x80000900200000000000000000000000,0xbf7a240000000000000000000000000)):=⟨k 9 8 14 0xcafb549ca653e5ae5c4b1a819a0d0649e7314de9ae4c80c52fd48663f5f274c0f92a5833d48695e200cbc97365ca7c80ba4800678ca404d2172901346590c69a0d75a85c194cd46b77e9a84c192cdd66a29e119e1f0d4056084a909afeb7481029978126cb5cf72d40464e554935c8d26cdfeb630ae520a47b134a4cb691ccb7483301a8d36b0e6e85ab395024dd6ab31e2d465f24698902d41654a2ba8b185623⟩
def b586:PLift (Impossible (0x2400000900200000000000000000000000,0x8bf7a240000000000000000000000000)):=⟨k 9 6 9 0xb76994c7cb5e99922819e646128d499e4cbf48d76531ba5460cdd2eaf5fd4afb14db21c669b0178951a6d1efbc6a06743⟩
def b587:PLift (Impossible (0x2000000900200000000000000000000000,0x48bf7a240000000000000000000000000)):=⟨k 9 8 14 0xa418a0526702d55af02be62ae9ae65932e90feb5cf8f12bd76c830d5aa95e5c5060870b8d0bb514b8c4e8a93cca572ab522862955b22a5251232063b18a6035e65893c481ed440cf0fd62923b51975fdb7d84e1ea63b1d562991b5472ce65c98f36087e2e93c9825f99a1a92c62afb7694f2143f4a93fafd54faa4374f925296aa3c02cc7eaa2555528b9faa8cf843554a52e019735c29cd11d9f3b44f67e16ab63c4ad2cbd6c75474c303c16c4359f2e5965925daa8d1288969c2a928593650615409192a96e33dae75a4e5924d51caa97081799f4c53225095039ac2b⟩
def b588:PLift (Impossible (0x200000900200000000000000000000000,0x208bf7a240000000000000000000000000)):=⟨k 9 8 12 0x9c8832d591ce447d663564ff4b9a61f24e40c7ea63472cd76aa66809c847c01790c37c9f3259144f48ca67eb2197371864482a636cce7feb0a6cfde145ce142b478c2f0a2f121e5bce6b16a0569b7f685e608bf22064e460582aa7eb85cf3415b298cf20ca48e68b02e46499a8c9730221ad7ea57970f80b7d4c9c669b50c0b6cb290e40a996f4fd48e83644b3518a81e1b4ab507c348135306603⟩
def b589:PLift (Impossible (0x20000900200000000000000000000000,0x228bf7a240000000000000000000000000)):=⟨k 9 7 11 0x8c29e5294b14d316b016301a74d7c2817a334b530da381723a59a2d14febc4814314a5621f3a106a5296639667952a38a4c6794ae1628c4a5193268c46e3f5f522dd69119008a42314baad695d2e2d914584c49469950295aa6773a59aba7a2cc643⟩
def b590:PLift (Impossible (0x8000000900200000000000000000000000,0x22abf7a240000000000000000000000000)):=⟨k 9 8 13 0x231b568068b26b46521ca4188452db32cb041d5696465a4301cac17957a62346ea83784b34a70a59539cd975a58215b48f2c0275b48e8a0dde76c966a5d6db07340b9aadad5c0d6e3ada8c84e59e168d46d9acee8eb3ab5b2b9e59616f6ce8ec9b2b569cd36347798d17352cdc29714f196ee233e086d58cb7adb8d32d9a510da8ab4dbe56b5e83cc57c9a8d4258a5aa876334cd352a7181b8d875bd839f3948f23329f2764e76c537845bad96951353b5ac7ace801e649a1f8c9345e26886aac2ce592a962d2b9f8f2c0b4da07b5108daf49cc3cb66996ae07cd106aaddba65914d4723⟩
def b591:PLift (Impossible (0x900200000000000000000000000,0xa2abf7a240000000000000000000000000)):=⟨k 9 6 9 0x9472a5c0655dd4c9d681057a75a528a6091e58a3151503c55c77ce93e4e96a714db2458e4bb9f149824a8294723⟩
def b592:PLift (Impossible (0x80010128200000000000000000000000,0xaa2aa40000000000000000000000000)):=⟨k 9 6 11 0x554164bcf2c019f2119657874c16c2a803f970be788fc62b4079d0b9516e85ea94c5cc6c3⟩
def b593:PLift (Impossible (0x20080010108200000000000000000000000,0xaa2aa60000000000000000000000000)):=⟨k 9 7 10 0x851396d3005a916d0447ace523403fd4cba531dadcbe0ed01fed6648c4774c56f37902795038d34408c6e59ad650ae299415c823e678911b149580c14a166eb70e846351ca40a52d4cd6a5e34321832c15cb8122a131732c4643⟩
def b594:PLift (Impossible (0x80010108200000000000000000000000,0x2000aa2aa60000000000000000000000000)):=⟨k 9 8 13 0x3558f0c5eca20c70cc56b1ce9368100b2d1b242db98a51ba1ec1c62b499944101a64b48e85b948cd6c2c533a851a65b5ca46a3628636933310a47aa75f6469e130e66362f2db67a1157e5538d3d980c153a506ba1290b3eca81af53541d68523c2c76de402977b4008fd40b2dae442d649d29e96594a7a54b7db8505e2e11534518e5ea69d68a17232c883bf11077b9315a85a93ac5036a1003af0b06a30aef68df053cd50ee75d7f42a094617a3514077b74b0a2bb04b4099779aaf8cf815c534693e44b1a434cc6dd7d622435572d10ad97b223c2d1d2e47c3⟩
def b595:PLift (Impossible (0x80010120200000000000000000000000,0xaa2aa48000000000000000000000000)):=⟨k 9 8 13 0x3956b962b4205a64021678d46c74ba8c980fd38000d7c41eadabd3a7b0e46e9ea00c1eb31d2d5697e52bbd49d0b2daf5297a5185eabd73248e2b5ccd217508df2f180fd5e8c6737f324deffcf948c14e9028c482b11d640b96880261e2642d357d402860b14593115a4c1de5cbed348449a1db145cb4b9716685af0e986d1241a54b6cb5e16d7a31da5b8030cef059817d99a7a43dab01b6b271a1abd715fabd18ff285b0d2b⟩
def b596:PLift (Impossible (0x80010100200000000000000000000000,0xaa2aa68000000000000000000000000)):=⟨k 9 8 17 0x537d3430545726048cc76a90214a7e8e0f48a6cb399e92394c169358f53de8f5a8d45e1bd28f5785abd35203f5e29c4bd332ed54ea48cd768de65d7aedf3fc605eacd7dfabc119b0d964ff47ce862a8bc703c848e0940ef5084750f5a5629d017a2d56b02fe1e285e030b95c3b30487fa55ac21c391d258f82df6e171d4693533acc8287ac47086d0aaa214ccabfd280da99aa202a1cca9a8d5015fd45351b231550f598fd208b3b5aa4a0b33454432a64a3407c6d9388d154643862950fb58b90deb1a6e3⟩
def b597:PLift (Impossible (0xa0040102200000000000000000000000,0xaa3aa40000000000000000000000000)):=⟨k 9 6 10 0x1236d58b22648168ed48fd5d1a0cd48fd025a6d0e18da8da6d7663586db24a01756d78a546b5d81cd03276bbb1b9bcd12e5474190e6812b0da0cc1d2fb43e59fe26b94498d643⟩
def b598:PLift (Impossible (0x80040102200000000000000000000000,0x2aa3aa40000000000000000000000000)):=⟨k 9 8 16 0x16d8be4a13a7025ea4304b06a0d6eb14134048d188d03c5116098be449001acb20c1a03c510cab2da378a8d00c562b920e654c5380493315824072439b3c53e51291826cf15250582535abcd3c58c698ad5238122c90c6989a2c5f245b454aba96030e6c59ede4e0c686346bb16a34c6e0cc68d331a25c5663468252596d5088d752290915301e961b46fd212e272e9e35b4252586deadbc69173d4696033daa57f939747262cd5c38d0e0d7b5237af33a46a43a555ba5f8d93e34f5a7691ac5493a7f97f9da866934aa9690db996d50f49586dd2538d1e86b8ae95d81c23ed0a8771ae47c3⟩
def b599:PLift (Impossible (0x20080040180200000000000000000000000,0xaa3aa42000000000000000000000000)):=⟨k 9 5 8 0x84a2074ced48c2b5980d1ad189423169cf4682e1316f9829cff24c9c8c040f3234a3⟩
def b600:PLift (Impossible (0x280040180200000000000000000000000,0x2000aa3aa42000000000000000000000000)):=⟨k 9 5 7 0x320068d113130412bd3955e178903f0cd691fa0691f3f5b8edf3cabaac2b⟩
def b601:PLift (Impossible (0x200080040180200000000000000000000000,0x2020aa3aa42000000000000000000000000)):=⟨k 9 5 7 0x1ea53d3af14a9e28d70e16856fb4ea4073b5aa6d62a140f0b⟩
def b602:PLift (Impossible (0x2080040180200000000000000000000000,0x22020aa3aa42000000000000000000000000)):=⟨k 9 6 12 0x57529d90f61300a773c2ac26bad1291c97f61e6b245d515379a4fab6fb08bba5f1084912ea98b627eb84e0135098b0e70925aaf0b⟩
def b603:PLift (Impossible (0x2000080040180200000000000000000000000,0x22220aa3aa42000000000000000000000000)):=⟨k 9 7 14 0xedba216dfa11456d968447ac9f7d22111eeb8730db87422ad8b41a4741a470e65454d4680dc613e762d2eb87347f8eb445d3ca7c3a9a0a478d1566b7d845acc2b64d5e3f87255e16594276e0b94e4b866cf6084c4e1c3a11566b546bb33af1b2ea6135ab6f775582b1712e94e848b27555e1703⟩
def b604:PLift (Impossible (0x80040180200000000000000000000000,0x222220aa3aa42000000000000000000000000)):=⟨k 9 8 15 0x15d10b64be82ac38c7c8d2227eb17a02bcda094262f0bd1bcc00089c85924bdeedac2327fb40627cb21644ac26bd3a4ca4009ec8c4f4703a5ccd5073c249b5780dd6615f0d954b4b8e481a6ea8544bb7edf05284df294fdaf4f76f3008a591773b04d2405beef84a14008b62f4cdd4068561ca509ac787329d9edc084242a69fd20958d89c5375151a1534dbb04aa98983a5ea8ab15920e61475c8daada04af22d73a4c5aac4a0785953⟩
def b605:PLift (Impossible (0x80040108280000000000000000000000,0xaa3aac2000000000000000000000000)):=⟨k 9 6 11 0x52d05b27669cf51add67874a209d71589c534542d24f015d9c8e06fb64653860b2709a00191ed34af51ac399ad8a06de3a148feb⟩
def b606:PLift (Impossible (0x80040108200000000000000000000000,0xaa3aac2080000000000000000000000)):=⟨k 9 8 14 0x6c373bf146b41a5fb647d30fd7e9869093f9bd5e281e4ad7ebb2cb2e5d49890e1d674ed38589f4810407326d9a9a6ec6b1c36f810837261b443d41296937ce93449e0df6bd6b12bd8df0e4ed2c4d2e6b449d9685c560358b83859d625466b406f9c2b8a67344fe00ef5dada4290b0806bb30b86232249b55e391c132a5115888206a3eb9aed27b6468cd12982a91d41d887b7ebd2b2c154a0ff5a5d5bed62484e763⟩
def b607:PLift (Impossible (0x80040100200000000000000000000000,0xaa3aaca000000000000000000000000)):=⟨k 9 6 10 0x358bf17dbe4e6b3ab0391a2bf1727156146f98ab094f143cf6a0d73e2c60cc36dd74522b278e1c36455f27abd4aa0e68be33ac0b⟩
def b608:PLift (Impossible (0x280400120200000000000000000000000,0xaa7aa40000000000000000000000000)):=⟨k 9 7 12 0x272941b48fa52a22ab6a35e8c9c4c3224424bf098b8ad1d3c32c0a9c6d6978db285c8c36f8527ab70462a95e20cc07d902ea0c80213ac0220f4c368969107ae4b89ac7d2429cad7121305c32706117658282b06e6b40cf180d93a30495ad4d6e02b⟩
def b609:PLift (Impossible (0xc0400120200000000000000000000000,0x20aa7aa40000000000000000000000000)):=⟨k 9 7 12 0x3ca882349530528140931a43da0a9e74cc7303415208f2a362609e4aba892e13a202170c1056758265f403a0a9c102a3c2d320032eb5b884158081c6d2245526736f4e3695f1b6ab72900dcf0909782ce1122f10b4929c8ff3892dfad10fa4424bbda6ba4dcf49f9c2fc6e9f0870e6958d61c56e9d0194025e9025410d0b51a64844b49b9e280e90b0adeb⟩
def b610:PLift (Impossible (0x81400120200000000000000000000000,0x24aa7aa40000000000000000000000000)):=⟨k 9 7 13 0x14a142dfe9441529535daa2083883487b4c4d4686d23e928ff3b442799248fb4c4e99d2ed0b73c95394c17f4bb48f014675f2541970185cae4dabf4a06d397abdcde779be79916e64c1446f8c380391927f283c6c94bc0848f4167eacc726e25e6482c06e907339b94b9a85fd10deb⟩
def b611:PLift (Impossible (0x80400120200000000000000000000000,0x24ba7aa40000000000000000000000000)):=⟨k 9 8 14 0x5da024f85c90bf93f5bad82918b2f32701aed06e84625e7ebf9d3036a10969028377620e4645a938507de0072d9166d9019ae948d4986df0071cfd60cd47295e6d611ad77049040757cd324440c9e6486264556d5a26b3583c5841ebfac55c3dfab48a0ad243fac36c8c168b342eb6a6589ca60f1648c338582d21041c7ae2b1c90c5c281b24ab370882cfa69ae90b30e107ac07eb535eb0ee735ef91b42cf17eaf34d9ca4645c8d6656d22f6a0b0ad2b⟩
def b612:PLift (Impossible (0x80400108200000000000000000000000,0xaa7aa60000000000000000000000000)):=⟨k 9 8 15 0x3da2dda821129dfa8d7d67caa410343043851a396a026eab8c5540d723b359d66431468a451e130e7aacdcb27c4a293c1d9addea54f0764f9d665961298d3d2ca7ae4a0ce594a088aea69d0ad3a518b3d5d532695aa2301c96167b4698af4f958e65e49280b8529e2613bce6a9391c108d7aedceceb0a98d311856b9ee4e6bcd8001495f2693332927588d7315c58b962fa523e4e291694b98a615a93e4c852f893ae4b81e2d83f5104bcc7acb1476b4c1912b066b6cf0ca532ccdfe5030ca9e0756a4feb⟩
def b613:PLift (Impossible (0x80400102200000000000000000000000,0xaa7aa68000000000000000000000000)):=⟨k 9 8 14 0x12375b865287c1ae359085063840479ed9a74b0d0814a0926839a287b09a62635ea81c58608654e14a92026c166366bd40739b18d39ca070352a0c218731593d48d931b1362e55442b95539530c5ea837439166346b85921ca84ac87f5ca8335bb121cf6a57067adcd7631309a0118d6bb648ef9a0646b40edd175bbb2481cc36a0ca68b25f36a13626437ae54c0841ac505f2f2e1351eaa17d541bd67b6481548d4235054e52e4249c8e50995701ca652f5dc8062462c1b094d18572d4107ac69e97ca07352a414806428c18a6a4c7254fc8112ba1fe24715fb5b949807d97a502cc47abbb5b914c0ee4835eb4adf6b5171d6a9c062a25a4f5c9703⟩
def b614:PLift (Impossible (0x80400100200000000000000000000000,0xaa7aa6a000000000000000000000000)):=⟨k 9 8 15 0x265e81ba53162903a9a47ae60ac915e06591c9d605a569b41b814976906f69c2aa72cc6992bc383b4f9a02bd5a84c2699c2f1297bd0e681d10af470385082fc24c85f843fb1db2420abd636d6a1205527250391be64f3cc57bee00292b9ca51f690cc9bed2398feb1cce6807992cd6c5308a7f894e66b486632a6fb5068111de8958ed05a24f2027a10cc75b6e6fb3d18423c489fd6e1257037ad3323636b72c9a321f58e468ef2a6fb6440cf385a8d4211e00d3d6a304a88e0370b1c8edf2c40568a8857610deb1a6e3⟩
def b615:PLift (Impossible (0x84001100200000000000000000000000,0xae7aa40000000000000000000000000)):=⟨k 9 7 12 0x665580d579c1d2f232d73b590f33632ca1fc92167f25387590b01a4c11024dd50bc664e35cead962116b85c5a15f201b93e5a0be404c14b9ae407a4e36881260fd4853be5f680de8490311e39664a0991f31c80d26935b8b523c604b1a7c022537db20cb9179df6cb241f30240ec6caef3c4c809a8c17482439bccf188e6b⟩
def b616:PLift (Impossible (0x80001100200000000000000000000000,0xee7aa40000000000000000000000000)):=⟨k 9 8 12 0xb34f2acb2cf2e7126794162d20086659e483578cb76a03c1da9bad6c80c1802c738936a3508cd297882dbc7b5dac09d86aeac146a588b37b8c121c2082c02e5f4b6aebbba5db3629b779924581799a0e38c06d5ba8235baed6ac457188c49da46f3005e15e8f9ba88c536423fa4458d16aa6bdafebab7cf57d02f7c021b52a8df0c6bd5459bcdd28bbcef34db018845fcd8c09cb36a61956e65a53⟩
def b617:PLift (Impossible (0x80100102200000000000000000000000,0xae7ba40000000000000000000000000)):=⟨k 9 8 13 0x38193ca64f6b6500bddd4c9f93240e0cc69bed02ef902c53bc6a68b67a541a1072f2034b7db036ad76828136a013ed63f4807d5de5af023e7430db67f93e4bb6d3cf02c16f93532cde43885b56aa07828901384c001f5725a2a28731c957590ef84ef2022b86490e3106f35a4334c8dadc3d74a87e644901558e2892538a86be56a30f917ab8d89c0c1798f96a166596be4b7da3401c569623⟩
def b618:PLift (Impossible (0x80100180200000000000000000000000,0xae7ba42000000000000000000000000)):=⟨k 9 8 13 0x65a4fd5d146c5309e8a7749c27a4e639566c95efe40c2198df3d7b50051acd16ec703f768929703e42817d5c2d28706bc9b647a216d582b5ea37e9448e1d580e861b40b8012e4924ed3cb02f930a2cf030cd689e79b3f0bb1a1c8242df38186d5c970d97ea341df3c30cb1d59c9e12c5c36ab24705d248faa0d6d40519ad0aacdee35b24e0714e193d260b3cc5351859adf6e8b4ce151b5e13d623⟩
def b619:PLift (Impossible (0x80100108200000000000000000000000,0xae7bac2000000000000000000000000)):=⟨k 9 8 14 0xaacb898bc166b2ec6584da0d4f79d64152bcc9f4db02e6b69de6801e0b7ca4ad5594301ea983260f4984d94ef15ba97002c2699306aad4c0996d2c81e64ed7ca680fa19f3b57a1ae295542d5439c1e86990c1469639aeac0681f140340f167e58b5482c35301aca043e4561cd8709a46966c8f0894022d537ac181faf0e6b0cad59547e4940868ab4f7dac8cd234ff3bcec61b5059397fc99603456e9361c5623⟩
def b620:PLift (Impossible (0x80100100200000000000000000000000,0xae7baca000000000000000000000000)):=⟨k 9 8 14 0x3ab575502cc801a89cc32890d3c59c9a6ea6ca25e27a8830a62cb69d3285625ab43d44683d665b70bd41985d4ceb142b12551127470b419164acac3864bc4b5f354324b0c285ab8a4023aac928b0d0166069951de6c9620d364ab40e7e3718b49e639829155b576905b2393e8017a5ae40b01f0cf008346bbd20d9199e6324812069469382ed36ae4bf4aad6ae875900b46782b562321ab3⟩
def b621:PLift (Impossible (0x80000102200000000000000000000000,0xaf7ba40000000000000000000000000)):=⟨k 9 6 11 0x2646b68ab8250024bb6090196d0e609626c5967cbab54060972e077b5cbeb4da74d48735a25bd6797a9a43833cbd09795f4b⟩
def b622:PLift (Impossible (0x80000180200000000000000000000000,0xaf7ba42000000000000000000000000)):=⟨k 9 6 9 0x89abc062cdaee24d143ba8d8025d898978ed0cb8559f85d29978b4b4c2f2b9de4c986daef0c1278b14b51a755b0f120370fe1e255986d03d70495475e244b51a0378634fcb⟩
def b623:PLift (Impossible (0x80000100200000000000000000000000,0xaf7bac2000000000000000000000000)):=⟨k 9 8 15 0xc48d20bcc1ea868ebc06b84340da82561c2e14e6258531609064ef483d66c960246209e094015c0e16d3747789504ddf29c1eb0da071202dca7232ce570185e978d73490094a5e807970343bcad775e7d5d2dd25e090704990cd294a37ea79de608a9f4c4d76bb7861d6bb676a5166c56f9ad0392bc37ad934b6cbc2ef2b7a130869d56ace560ef43b4a905f48e5348dcfa7ace6fd48c06d9f85ab3c4dd601a35fcec7a4be03b8d6948f09f314ea36fb40bf578a1f0c932910bb70809f978324d900d62e1cf2cb3859d7791bcd3d7e179573d63e7cfa8df65eb8b28634f6b⟩
def b624:PLift (Impossible (0x20010100a00000000000000000000000,0x8aa2aa40000000000000000000000000)):=⟨k 9 8 15 0x2336453fad6cd8ba6a0530474f521455391b206be1ae500d511178c9f3b0eaa31272f56c5a709cb11addf0a0bf4ff07824a24645e27146bf4df3f5fe68a843ce76e1f1b646a312d1eab2c9c8b1ca0f13448772d968ac60b44a902919aab702a2866cb51f3ac8435e8d19da827d8e7d56eb544a84e3e154fd78e6b54e58d66344529d754b3696ab72e0936a9cb87c0291a6d5ab1917430dae7c11b36279a2c5301b61eb4ca1e0ac51663⟩
def b625:PLift (Impossible (0x20040100a00000000000000000000000,0x8aa3aa40000000000000000000000000)):=⟨k 9 7 12 0x14a9431a0cb18e40e8731aa08fccf0e4760135527010359b57be606e5eac9c12ade19ae55ba560340be01281e8e2b91bb972ec3ab93d68b44793bc788bc3418e4efb1913451230410f8b1d56c3506d7093873451ae6b4444ed4681cc36bd7a302d96a939b191f934684eac11a0588d067a3f575aa0260364e458940d66bd55e19f222624e59d3⟩
def b626:PLift (Impossible (0x20100100a00000000000000000000000,0x8aa7aa40000000000000000000000000)):=⟨k 9 7 15 0x56d4396d424091d6409cb1cc082f96c7cae3e4f24c7c983f072310b558134408e7b80e7081f43e489653595cbacee4e9815091b2c1645d26e16afd5be4756006b2f0e46e307d99007b2b8e86190293eadf241b9116255bbc5b00360f23f583a91871dac16cb234e9ad14d72e088b05a1c63b5216480b026036c01ecae3a189793e501abc22f9207b8a1892b3⟩
def b627:PLift (Impossible (0x20400100a00000000000000000000000,0x8ab7aa40000000000000000000000000)):=⟨k 9 8 16 0x32932103c69c0d60a5c275e2cf18eacfb262e834ea45aa6c201ad184d7511a904d4a02d33348159d56f5aa41804d92dda2da4195c41d100d63d108ed325ab39501ae798d02352d174ba2f8c49e53562894980d9af2a24c915558c69c354e7a295ebdcc090379a9788d1ce54bc2958822ceb22613469578d39e5b7146804d944bb737ad19a831c0177a31b0daa15a0dd072a759161cc72f5a006c1e4fb91e68c69a65f6f900d82e067922d2b4c91193b4d8a61e5c7a0530598f078973d191e260babc36b534e449b60675f241b91fa2058c4b⟩
def b628:PLift (Impossible (0x20000100a00000000000000000000000,0x8af7aa40000000000000000000000000)):=⟨k 9 6 11 0x49c51a68825e61c02f235ca0a33a37ac06b9ee0069d4170d8e87236041e737478395560e4ef910375019266ac2d6590608dcc11d4881b8cd325a93⟩
def b629:PLift (Impossible (0x20100108200000000000000000000000,0x8aa2aa40800000000000000000000000)):=⟨k 9 8 14 0xf9a147c10d2f5d6401d299acd59a04e83d14d0e6f98bce955aad52d391830a1cc1c1a942c17b58a604c1a18a56b8eaa63a676a80c1a78e80c5337ac06871ead3c39190ed6afb51a0aa976a03a1be548e8016b06f900a4b4837848debb1eed42e1bb54b818aac3805c92853421860d9453d5b0a1dff4d2a52209ca700821be4407146f5b8f96a5ea1e68708880f302502daaa24eca36da813f2c0b7ca14d7960ed40bda81c0965be66b4675939a25c88d75449c0c076a25cb28cc0988e535dd0f60b6af335be592456957359d384a120425419280871c0db025d89eb87d5cb3⟩
def b630:PLift (Impossible (0x20040108200000000000000000000000,0x8ab2aa40800000000000000000000000)):=⟨k 9 7 13 0x3646109fa9d6e1e07ab0007ea2751010eb446ab8ad86e841bc34556b368e1c41817c94045c3874c06e0b1da9a9cde187359bc286a954e8e0b064379a25d05911c0ba8151b0d2a3da8322f954857a0d1fa970e9a0b20dd3a4d814605d484d330817ea23ea04b9e1166beab221a8e1cb3⟩
def b631:PLift (Impossible (0x20400108200000000000000000000000,0x8ab6aa40800000000000000000000000)):=⟨k 9 8 13 0x12963cd7469982903dd92a4c1d3c290c698aab315401cc8b4455b355af079926cee252434c907122ab0e0d36ce119c54c165838c39a960b5598130c8662a0b45c64f2890679e4e8a2ec72912f34a94097d2a081f964314b071e0c186ab18b4626b056bc8e160b85b22112516832db804b807191394a9fd52a43078ba014b8d46c78257b809a94a1070305be188c06b55483c6055a2cd33da8322d10c99302908767952ae7cac365a220381e6d953cd3835228cc72b031a3ee8b9c1a8e540bea8550644a52d09cb3⟩
def b632:PLift (Impossible (0x20001108200000000000000000000000,0x8af6aa40800000000000000000000000)):=⟨k 9 5 9 0xe6bd5040a954893550389d0b96762489222041f37a64b8016a59d845c783⟩
def b633:PLift (Impossible (0x21000108200000000000000000000000,0x8af6ba40800000000000000000000000)):=⟨k 9 6 12 0x6481796eab00438c956b24d5ebc4caf03834d5849abd783cc0bee57204d537df47833ce81ee343cf9f8396669f51276a628ba1da9775ab582e45aa1079a37ac0b⟩
def b634:PLift (Impossible (0x20000108200000000000000000000000,0x8bf6ba40800000000000000000000000)):=⟨k 9 8 14 0x61b6a62174755a656bfad1557158227854b54c2bd533d01b64605da552aca1ad6835503f9408f5414bb4d6707eb4311aad13c0770daf5a8e1c3d081b8c172ea4228900347af315a211f144a2c49e347e2e4c5202808d0b94a51a4b80286211a094a5f57596591d2c5f44d1f297354d52d603689e14b61cb35cbdf54004807a6556aa58a5801180da27805be00b018a96b545c20b479e754695e7d5d8ed40f335328729db1289eb35a0117c903d74583b57062442b13c66345d574b035068d071ead82ec48a513d18c39c66b9404b8227320a402575c95a1a168a55ad0fab96643⟩
def b635:PLift (Impossible (0x1020010180200000000000000000000000,0x8aa2aa48800000000000000000000000)):=⟨k 9 8 14 0x83594a8f8e59887af56252140b73d95cf64b056755fb32db77996b3488ae34f66ca945e1921344cbebc4a70dd6a918c6bb5aa4212853ad742bc03fa99529a294ead66c964d36fc86358635bed62510b8c0f955b96a3469c0944526d464a8996d788a532a15754d14a62d7af5c2b7ddf1cb65a4fb2408c94be0a3051e70522ad120b6af9aeaed369aafcbaa680b0501ab362d120b40f053ad82d01b93ab35a379d211519643⟩
def b636:PLift (Impossible (0x8020010180200000000000000000000000,0x108aa2aa48800000000000000000000000)):=⟨k 9 7 12 0x1535a279ad0e72c72c522b97207ded26073ab35b65b961b48755fa5724009fed03dc90b90e6f33b262339bcc13e0c54cb9aca6a975e1b486ac327b9025a8f1c82329eab18f8301b3565d5e405a5301ac4355482f19b219013968aa3455664b5cada3cd410deb⟩
def b637:PLift (Impossible (0x220010180200000000000000000000000,0x908aa2aa48800000000000000000000000)):=⟨k 9 8 14 0x5a4c8ebadebbe179a965d3657231d96cbe9a55d5769321d790a435d2829d301a55d5815a4cb21b2b9eac2aabfd5c86b0c81fd5ac1a86c959d40555dd3a5abdd8f42443e1ae580832defa91ac2e8b2cd1205cb88952e327ceab72c56e0106535d8f446f9f5580f544ebceca813af1870a832debaa60bd43ded2c314d5fe5de402f301af799684d14e86ffaa65ff84bb059a0d1d4b3c522e5c2561813d60f5e1961897a3⟩
def b638:PLift (Impossible (0x20010180200000000000000000000000,0x928aa2aa48800000000000000000000000)):=⟨k 9 8 12 0x46549922781cc9c23c122004e10c897230da4cc66b0b0ca0d47abaae4e12ecd4fb3926abd10c79fa40989518975346a48414b72fd7b2c4a5f64f9bedbe3d6eb6e83c520daeb5ebde39252936a3aa7734822b1108a773485f3c5ae7cd4260bec9914bc51a0e093a9124980ee9c6d6e19149143374c33d494ec9a8f87095065f12e5ae4880315beecb487f37ad14abfd9619a8d150f350256921cd7a3⟩
def b639:PLift (Impossible (0x1020100180200000000000000000000000,0x8aa3aa48800000000000000000000000)):=⟨k 9 6 11 0x29c3997479e78166a1c150e216d5e2d2bd1f22075a10246b63e147ba90554b627aa400ea404f5f57d98274cd013e4a96c3⟩
def b640:PLift (Impossible (0x20020100180200000000000000000000000,0x108aa3aa48800000000000000000000000)):=⟨k 9 7 13 0x1d23dc0f83d6ef0d70855bc12a9e2e293342620aee494ee19a41792b362d2b35c56034acf9253b63dd5855384c51cb11c8d5abfcac2e3e6c013966364b53011ac1a75a2172cb34e7883c242316a364e002aa7010e9c0054dcc643⟩
def b641:PLift (Impossible (0x20100180200000000000000000000000,0x2108aa3aa48800000000000000000000000)):=⟨k 9 8 17 0x56171b94e1bc49c2b1375b0a74e16084669149d1b9a576a2c13b252b45b980c4b855b8f20803ad51b2b09210a2a9b962a140d17866015ca5faa24ce9e2f57aa27926acd6ad0e986259adebc48c216953011c325c2d8a7248313c231d56cb49fd5c6e5386f1270ac4c39813b54240523ed02eb523a6cd30e7ac118f8105ee54a698f8105c2410d2b840ba54252a47082c466965a1c2004d48560b31e0c522c3202a5d468b54e16a54510341a826bc132f96c5a5719f3f0725ab92fd609f2e5a2d9f868aa311cb3⟩
def b642:PLift (Impossible (0x20020400180200000000000000000000000,0x8ab3aa48800000000000000000000000)):=⟨k 9 7 12 0x42a90439e7b4439f9360863aad173cc0d6eacb7c869b2d4adf6d91c846cb4c78b6c1aeb32da35a8ea98a597a94863534c40238272b89178a11ab3651ee6772cf68a507848451b168a82daa2a996d50e5ee4f80561418c86cb7c880d775a2a3cdc847a3⟩
def b643:PLift (Impossible (0x24400180200000000000000000000000,0x2008ab3aa48800000000000000000000000)):=⟨k 9 4 6 0xa8d7d1b54471532695b2a9466060348663⟩
def b644:PLift (Impossible (0x20400180200000000000000000000000,0x2008eb3aa48800000000000000000000000)):=⟨k 9 8 14 0x6b5cfd51e292548ae67b4552b1a2e446032c87764f965b48664fb334f22155fedb6290f036d7772fd52aab2da2006990e00dacda66f9a23450e5e13227a3755cb849930632633e32d52f54462c06c8c7993acdc64ce9557ca8d0400e141ba9427ab327dce59a3542963e028be6995034d511b97aba379bad16070825fea2c1180fb2470e4b0c9b73858551c02da6045adba25e20c2303f660b629248a230498e597cc49c24a9212f84c811cac0c68cb4818eabf5965d78a32da6614b0c6099628d9573e2ef6b9cac69e2dbee490e67369359311b965b412ac12e052583379eed3afc2d934c80d23d918c49ce6cb52652561859a27d4d0e7a34acc9813⟩
def b645:PLift (Impossible (0x20001180200000000000000000000000,0x8af3aa48800000000000000000000000)):=⟨k 9 7 12 0x56a9e9423b845c92e453c32239661b5c8a7886e68b54bc12ea04468a1c52c16eb18946f586d82114304cb112266525c2e890826fe4d9669c5f39730120b37c8a4e64a9105c0c198f374cd9f64e564689ac4783⟩
def b646:PLift (Impossible (0x21000180200000000000000000000000,0x8af3ba48800000000000000000000000)):=⟨k 9 7 9 0x93c9c3d01256623705081f292439ae44b2188da208f1687083e7065379c2ad62d82d72c009d570f955eb9abe87081779b14a187301a1cf3cb6b0e59b969935610d578a1cc099e608c06dbe68f0624c0b⟩
def b647:PLift (Impossible (0x1020000180200000000000000000000000,0x8bf3ba48800000000000000000000000)):=⟨k 9 7 13 0x4436826abab73d5823d980d83d5b8a40e64115455fa81147ebc078a4e5b1688d76b592e5ae438a352b590a4290188ea9c2b5e25601c094e442e16a84bab01a65b2f9643d1b59f3c43962932703⟩
def b648:PLift (Impossible (0x20000180200000000000000000000000,0x108bf3ba48800000000000000000000000)):=⟨k 9 8 14 0xb903d41015158bdabb9896b965aefe41cd66f579e2580d02f3e736ac56bcc098a6a8e6a900cc80961359131487714cd382812cc36c16e66951a0959ee6a34140c860f92ade46c1702e46f021a87afd2644a526eeca4009866d6b0c0f2183d50204d57570259acd5c817ca1ca6e437acc72a07c0e5aa01b347ac4a0982bdcc8c3c6ca03407e58d394cd7708bfae8d320f3470402d6c51114b7ac3339f14802272ce5349a73790a401136e6cb35141932223052f0623⟩
def b649:PLift (Impossible (0x820000102200000000000000000000000,0x8aa2aac8800000000000000000000000)):=⟨k 9 8 13 0xd9aabe341b05d6774e0047891081ac73294ac122119a548c6839575be4c40976b5977245a56a9a1dad128d4698c860d1e0a163429008312a51204cd61982d6a52a2400f06a4d723452085c8d14821143fb3127ea435546c11418d06eb4b688acd95745ca8e458a4c415e404a6b44ab8e5420e1225eaa13018a8d7108b7b507b96a2acc6e59d36543a650998852aa2dd6e11b9dca0e5f2628c9c9683783ab964114e87ff0992aac86a81d4aef6e993e0b09ae58960a5010b1950ba5e649282cf6b5e7402f26134a68d321ea456d27c4854c68232aca6925a80495ba549d092054e2341a53⟩
def b650:PLift (Impossible (0x8020000102200000000000000000000000,0x88aa2aac8800000000000000000000000)):=⟨k 9 8 13 0x2b68f7a50cb688a9422da3ca947d362d969d00f44a9622f69565ee5d57397222e7257e5fa39cb10a9cbb28957559123978a44717a312f868370202eb50d5ed45c52d9626cd157a36592d48ca0c1cddfdc6f92aaa9ce5cb4251619a2722ace9d2a972d961911f66a80b65c0293a39329abccc820168745f1635864eb3244aabe256d27c2b506aa2454cb9a8d1eea21225d08690097a3cbe7275fe24247b8d148b9824aaab3a7ca047411037aa6b2b5cd71b9b25a8b5f1643⟩
def b651:PLift (Impossible (0x800020000102280000000000000000000000,0x888aa2aac8800000000000000000000000)):=⟨k 9 6 10 0x5b6888f51565c5ca5f400b04080dedfb4b74e466af92ae8804a12b89a04592ac6b4660b7c8c88a8ce82288f8b352be8822832a56f35524cf5255a8f2b⟩
def b652:PLift (Impossible (0x20000102280000000000000000000000,0x80888aa2aac8800000000000000000000000)):=⟨k 9 8 13 0x7a5f28cfd2c96a717bb519a5286f992f93e911ee4f854cbe86f992ef9de51bea51b9938cd93de0492ee98222865e08373a7a9d4dd306c8b83cd19b2c96a3050e0909255c3096b73a5924625019d2964af4669492918d3afe937cdbc426f34f533472ca6f165231420f73443e15140974b7afa5a1ce54e894e242d16af305a83053afc454cab049370e1a4ebb2a539ca332ac699174a201320d4a84819ca4af402495824a86b46719c0248df76ce611c0d1a9a7cd32c5c3e096812bcad92b9ea02d9395c97a3⟩
def b653:PLift (Impossible (0x20000102200000000000000000000000,0x888aa2aac8880000000000000000000000)):=⟨k 9 7 14 0x232d581193d49aadb5f3996066348cf887204a449d3ad3942c47959acd3c94e3406faa2315bd45341988caf544716591203751be9f6623ea466ab0494534b6973f664942f7297ad694dd580de53f34a57521157957a9baf7c1a3968b58f221a51f0c720b1788f2f2cd101bf523314a3276e500d1ac47c5e8c4b⟩
def b654:PLift (Impossible (0x20000100280000000000000000000000,0x8aa2aaca800000000000000000000000)):=⟨k 9 7 13 0x44d1a42f2008b0129198e4c253f523dcb4183a32a537ad150fa20183580ecf076a758ac41ac26d96555580d7a655a4a769454a22ce9af35503fa54b555ae49156a02652b104981259d335a593ee5c9181cf274e091994d4625312d93cabcd9264fcad20991b268ba82a026591f0c1327d188c168dfd7f022a182c9e530350b01bd58d68cdf6bd18f8b⟩
def b655:PLift (Impossible (0x20000100200000000000000000000000,0x8aa2aaca880000000000000000000000)):=⟨k 9 7 11 0x1ca8a911844f128ce2d169df05c16c8c8b54e15568929bc4048cdeb45af7a2d7a266c569e3c8b1cc17a2d3a06b31bed11aa247fc25f88dc0ecd06e1f14915594d7225b059166a74e780d91fad5fa31ae07599a5ae19810f1fc38681658233e3dcb0c82d608b3cc2119ad9e233e2f4619e282eab45a63d14d5ae2618594d9a5a91a0c4b⟩
def b656:PLift (Impossible (0x20200010180200000000000000000000000,0xaaa2aa40000000000000000000000000)):=⟨k 9 7 12 0x3952bb27439ba35229a0452b9dbe52b89e572a2b83c5862b32b02344e9f33149d0822904262a5c72e18a48be5460168c79e650f1ced682075b0da2f1589b8d62132c6a920ac11bd58d60345aae45a11b8b3e575ea65a0472660f389ac5e469335630c471982083a663⟩
def b657:PLift (Impossible (0x200010180200000000000000000000000,0x200aaa2aa40000000000000000000000000)):=⟨k 9 8 14 0x152e4641ee9972f4991488bcac582348f01a0d72aae154c2b0f06098a28f5949d372c06a1344c9eb74c8b307cc33e793e54518b66c9608dc59ab34594060c165315e5003e6a933e2ad992d1678580dc215c39d149899adabd59c6458030ad6a9313e4f11599160340612b109ba8ac8d120333233a6b4e5e6482b0c654e15a467acdfbc320651489e108d2ac062311a07327560991468d67ef6d8aa68b622b04937aa1ada91b960b3b4ab21c234594230b5a2b9f4be10feaf201a33567c3⟩
def b658:PLift (Impossible (0x200040180200000000000000000000000,0xaaa3aa40000000000000000000000000)):=⟨k 9 8 15 0x9bb952a2ef204cbe30af78a3473c31600f7394f91ca9699222e63cdf25c16699c522c56f50d6037ac3257fa68ac95985066940bcb3a09b65e16ca249ab2a5a2ef6850d7c32c9f70281de5bbacdaa634c3c6286a696681fab3ce3945585796b9f0c3a1ee47be52e68807b9166f5d563921673e301592c3354e0272019de11723b52282ed25524c346b348832432e783c5faf0a11d48c14e982d309a25c26a17c910c3626498396538f5d8ed45b90daf6a231ac4bbc8df79aa60917a9d04435c345ca4c9100c58f5cb3⟩
def b659:PLift (Impossible (0x20200400180200000000000000000000000,0xaaa7aa40000000000000000000000000)):=⟨k 9 7 13 0x2169262068323a91016c41e098f39a70d5e340d53d0736172f6389041e703f1ba8a54bb03265715e973e018e720354d8029a7805be742c799162362f0a6db4caa110d18c030db188c469f32ff4c57e92200d96d5fd9aa64500c6c35d98a4cec615e5c2a802b1a244c7658cf843⟩
def b660:PLift (Impossible (0x200400180200000000000000000000000,0x200aaa7aa40000000000000000000000000)):=⟨k 9 8 13 0x196cf1da947580bcb44f5749f3c49a8dc606ac61e670f7aeb370ad9e3e440a9a251f2aa12759b3394e5c0c16c00a52a70e5f1521598addc893a5b3897aaacdc2c872e0645af31c85e54c4490307abc47685e45881230dd4ab80d1240f106ab2bc2bf2c1c2c89c2d8600b34c16991852b1eabf196419498163dc9f1b817991868445c295405610f06f342690c42e446166b51b3989024f269119e43970312c73a92ab3985cc8c4ba22b7cba2e1509cb81cb3⟩
def b661:PLift (Impossible (0x200000180200000000000000000000000,0xaae7aa40000000000000000000000000)):=⟨k 9 8 16 0x2f205e175e195f002953859172346f53aa76b64d8c0b1498c37ad5409168b6b2ab57be830eab05e195c99035459047344700ab9674a4b63b480eae6b1696ab0a9a61913453ab512e05a2913b189618963b48b66f82283bd1580404d948b46b3406ab8903e530322e46b360b11b3514232cc1e4ab372b0262b675acb939b4ab086033c91f0420848d49e0cd6ab3cf67e1c49ca4432da812b782f92b701b45813cacb2246189f2c828d41a3cae30e1af3c512f4585635d954c3218354d8c2bcb0f1357f974384a9eae46481ded05ac099f0e1c2c4b3ccb302e4b⟩
def b662:PLift (Impossible (0x200000120280000000000000000000000,0xaaa2aac0000000000000000000000000)):=⟨k 9 7 15 0x4281c1ebc480d0ed409e07a2582018149c968b5725a8482009784582a4b4f584d1019f202c4be4a9125a80743f503c12d60d298adb3c16bde441c1e217ca0a25872527ce2b04eabde9580c36bde04da81259d3a5b3c16aa86b9b2954a2168a24c4ba5d1c90270c39e04664b6cf55be5f501c96d9e0f5635a23c0075d26d7119a160b4ebb545619c381357518f8b⟩
def b663:PLift (Impossible (0x200000120200000000000000000000000,0xaaa2aac0080000000000000000000000)):=⟨k 9 8 18 0x6660691e44b29b3419f4d94d11e74d682b0cb57170ed78fdadd3493a703aae16176b5a68b44b32252ae49bd869401ced7ab668259d36592c32aa15e90925365467f9876be2eabacb578f285076be2d39b96034884ffc98c469d763f48e6b1e75eab29b0cd1d702aac8b0adf245807274c7275e6becf031c5ed705d6615a9ada949995ae5419a2077c6eb4e491071e98fa5558560b71bc260b05b8dd681cc162f059ac46259d3052a72e169220e3258557a5fe4c619acf0ed8273a1662b0625f178872af1a01ba580d12e2f3cb0d4e0d09605c2206f8a4213f8b467a3⟩
def b664:PLift (Impossible (0x800200010100200000000000000000000000,0xaaa2aae0000000000000000000000000)):=⟨k 9 7 12 0x16963d8b499607caa8dd7ca69d54783850c8d72dc36b1181aaad162939e30c42b225d2ec68b60eb0db54e7ef001295f8535c8c464a0be535830da2321e2db1a50d9d6b4da7c2e709d272f521cd291a53⟩
def b665:PLift (Impossible (0x200010100200000000000000000000000,0x8000aaa2aae0000000000000000000000000)):=⟨k 9 8 14 0x28de2f8b64613fc9520840ab49b1b441d246c5f08d6e10712690b7dcd3e492f4883875d7f7f89cca6a525982994821e2da64882aacab65c39d043379489d2923c26c5d2b1f3b458cb83c279b609bd68fd24ba7a53b661734908c9d0f9b73f294e09bad53ac16f128f98adb394a55b328e980d052af16e978494d8b0dac784f32a36eaa3c49507129ca80919474ca9823cabe588ba56320cad44a6b4f5b96034862d25ae10db6e872626c5f6608948490c39a2e4ea94f4b044ea54a1c93a5301a1cae2274caa8db974a1c21953bda4c65ae5636572967a921bd663⟩
def b666:PLift (Impossible (0x200100100200000000000000000000000,0xaaa3aae0000000000000000000000000)):=⟨k 9 7 11 0xc53ae040ad10d94e6f03aed4861ce55cfc5b04006c9601c5e2d6a4f5bab0a49805b03b3c290ce98aad6692380f061b47bc90e473a4c3923ecdabd07086c99aec00d4a860a57b1e0a57c0d46b2bd701cb64d97cbb1f00eb4b903dd7ab1123e1cb3⟩
def b667:PLift (Impossible (0x200400100200000000000000000000000,0xaab3aae0000000000000000000000000)):=⟨k 9 7 12 0x3285e54ecc85c98c7985c66439e63d6164397037582311520116bce14e6e33f5d06089b9558e4eb201cf92db4cef3709bb139d289701154b578c2cbaac3686d9a609568f0d63d9744159d644d52b9b0678284e8c0b50e357967d1033c99c878351b2a55c41a9055dcbf52ae630dbd9d2c26f5ec1166b2ad8bfce5733955ed152adcb81cb3⟩
def b668:PLift (Impossible (0x200000100200000000000000000000000,0xaaf3aae0000000000000000000000000)):=⟨k 9 7 11 0x9358e0d1f0179872d68faacf340396ab43a7ac0b3cb25eb54f1eabb1a347a801c7816af5cb3ac81ecb05b2813c5e4c572cb0b58ed50030419af111633499c86a4f069b56f961a65be56b9e3e126439af0169e449c2c0f2f07092a409676ae589815cdd487f33c8f37afd5d42f7ad19a6ce42470e0226471dea03e4a9b974302e4b⟩
def b669:PLift (Impossible (0x800040120200000000000000000000000,0x2aaa2aa40000000000000000000000000)):=⟨k 9 7 12 0x1093e28938274705eb058304c1f25be68095b24893658b0f06e34c9244f918260b3522f6cf9227d092c0b2cb1c93d4ddd9385c284e779be107a4deb79a77a736913be882b79b77f24e91b9f24f9e120c8992629c11f48b1934b2fd507594262416259d351b04498a649b64948c4fc043⟩
def b670:PLift (Impossible (0x800400120200000000000000000000000,0x2aaa6aa40000000000000000000000000)):=⟨k 9 8 13 0xd97bfcf0440580983c596921c5341a5482ec89453f5bb523dcbd645a290402423418e351d26af70cddc9b6a8128a765ebb276973f15c33322db27df097989abdc096cdfb2f58b305d2da12626670f546b4444c482b82d9678740b629a2bd6434ae55436647891679b50e1505de482882c9a2c82918960b50fe7657a3324390b30748142b1282c16892110deb92c26d27db2a4db315c237855643215813aaeb2f79121dc2f3ace9701e048870448e345e4e84024cd7c37761d105644c16c90d213de6b4690849d64880335b0a17358509623⟩
def b671:PLift (Impossible (0x800000120200000000000000000000000,0x2aae6aa40000000000000000000000000)):=⟨k 9 8 13 0xf5d5d1c100d582e4c53a2864609aa93b668b0cd5511336c89313fa755be4b1e680f8a6a35f221cad76aa0071e934cc2bde43dca1ea9a8848dc65305a246710d9138289087435ac138b94652001aad7b90059acdd5016f8b291964eb71e394348a6590f06a4f7201ceb469cadb24293059ac8c9307b17e4e16c9b2602491897d9914391a41c8124247491282deb02e4b⟩
def b672:PLift (Impossible (0x800040100200000000000000000000000,0x2aaa2aa60000000000000000000000000)):=⟨k 9 8 15 0x84f8548214d9df2a485f250feaf201c315d64e9c949fbce56ac56cceb365441e6a411cad27c1584537365502cd48e994d5c80d4ad998d54cf18b2ca0a274902cc6b0eab7ac26c5f6ba493816db50ac9b2cd68ed528a0a804d4a8619b215232f5da7f6fa6c1537a22e1b27e921a970d83e31664158b7ac0984dee66d663d41386c4de048a11da74bd579f26b14d764c9fb67a14d10ff6a977731af4c59cd3e645c8e96cf2425ed3a4b4e90eb63b4792469b42cc9858db39f1d6c96c2cb24bd5178dd4787c1ff8a52855b9ac92c2ab44994852705e0f158164d69d128c38afd2c32bb4c83a1f288c10bb4a5743cc6e97b2ce8338b444a6c365f9b4421ccdb2df699042531276304c9278292c4b⟩
def b673:PLift (Impossible (0x20800100100200000000000000000000000,0x2aaa6aa60000000000000000000000000)):=⟨k 9 7 12 0xc94bc17c8b0e9d1084831c2050ed60b6ca8984831a3b4bca23a01b13c541844c15b794acc173a214dea6a51faf560dad72c342f552fd5da11f252f61c57734484e25e26d77d68c8c3f602d03f0750861b5b266bc1153854e610763⟩
def b674:PLift (Impossible (0x800100100200000000000000000000000,0x202aaa6aa60000000000000000000000000)):=⟨k 9 8 18 0x44d44bf500c158874c08938b65d5de60986050b5581394f97a8d0a008bb20865b0a43b203144595375aca6aa4c8bacb54d3011c8eb227dcc97594ae0bc18a52b00131d95798a6b999f72047c01c54285c30a5664116375523ed826118e48a9bed8242a4110c96c4eb2a4112585c17a99242ccdb194ee1b3c54f3d4d9d0a2a299d02e16a312f55929582589f245897b25a8e8c7c851a162983c93e5a5f291ef80a689625cb2bceac4763056be4b9670b15ca82b5861c15ab87c80b91b25a94be1a952ac3a48b00b6a02743⟩
def b675:PLift (Impossible (0x200800400100200000000000000000000000,0x2aab6aa60000000000000000000000000)):=⟨k 9 6 8 0x3da45dd44b05967a9ca615f305bda5445cb28b9da440491639b2e543e4b301e2d9d0a32d48483c23da54deb⟩
def b676:PLift (Impossible (0x20800400100200000000000000000000000,0x2002aab6aa60000000000000000000000000)):=⟨k 9 7 11 0x768b18f937084ff2f76de50b15b49fee7b3ddb04d73858f3f5a0a54c980a830678f910160a8b229e24bb910c644a4ce6a10299ef713335bd42658f6763729046e052120e116fe585ee5b854d2bc48b002e68906130f1ae581122b0ac53512ec623⟩
def b677:PLift (Impossible (0x800400100200000000000000000000000,0x2202aab6aa60000000000000000000000000)):=⟨k 9 8 15 0x89176688c60b33509899566d22f6eea1400ab85c21141304f9d240373c22260b5424bcb97bb489b803353e01c8998630448a4dd446258296eb0c461928893ccf509213960a036272cc17a32d660f35268ddc91695e0e299aed11fe9abe582405f03337205b47c22cc7d90014232cd71c84800112ce6b9e0259c97238566ee3598a44ac180d4bc099edd9be3c8c6952cc10579912582354f4ac10a52645953⟩
def b678:PLift (Impossible (0x800000100200000000000000000000000,0x2aaf6aa60000000000000000000000000)):=⟨k 9 8 15 0x11a04d5012cc15eb3382d0596624a4c332de1721d11324b314096f4231ccb0aba88a02bd743dcbd45232e443997a892f342a234a930cc7b9a8cf922c80a4b905a57197a190d3112934e68a11a6549b6c50811173949708f2123a1f2568b800b2616809192e60a030ca15912eeb365951af5e31154c720be3107582668141945d910c10562f1244c102591f3c484cdf3d965ce46a4f06499635e6589003973925cb2f062370512cbf2d0126af1689173c5ab5e570b7c12ee46b448dcc1d2f8527ee703418804b0b72c3f582b2f06035c82a874ac7f273e958fe464c04b302e4b⟩
def b679:PLift (Impossible (0x1000100200000000000000000000000,0xaaaa2aa40000000000000000000000000)):=⟨k 9 8 21 0x490da0598e0e5d95678903c1989567c0c2a55343224b1cb59a8378660d6cb289cbbbdd56b370aaf31beaacc9980d2a18dcbd6d99424abc986349be0c89c3ba66b566b32794335b4585d993cc1910938d128b720e78912d521c624b359b0a120c1e2c109050c88492cd161cf12c412e59f4fb214015b887489e94cd6e10264605cb099f2d2e2a558b4e96894824ac1e153818d061737259b0d164b6cb5a6a903f136592eeb360962fab609b2d96172c39b40c51764e196f0d0e89be5b9415bb95148eab62f9436f0c0f72c488f6b44b770eecb83a48025b39b725149e00ce8644c4896a9c22a58b2a4b3d1fa52849e1b2e540d126dcc3bacd24b118d01cf800d625178374877a2a19258b89643⟩
def b680:PLift (Impossible (0x100100200000000000000000000000,0xaaba2aa40000000000000000000000000)):=⟨k 9 7 12 0x5542fc0c5250bf003f2dde31d560b96a6ab87cbc2a8c774e556b05010b34c643f481157657af801d66f07a60278aed4c7cac7020ac8b7cb704b827ab4bd496bd782b57431c8e5eb64d0d198e612a24b0b185452574a87d7762b4660ad4c2870ad76521a931754a060ace1a20acc7837481012c5c07a904b132ab182d6a6115965cbd65861588d8b⟩
def b681:PLift (Impossible (0x40100200000000000000000000000,0xaabb2aa40000000000000000000000000)):=⟨k 9 7 14 0x18903c8cc910a4523ce731908aabcc910737aed245c25989022ca5b18a4cbe2dd566997e5354314d00daacc2b678b44a0be13d3c5a7cfd6e11f2096b409c884ed39719be68c89ebf5500c5012c865bb4892731c8204e5974f8623849337b0cad53e7b2b52a12715d289103032c54190952d0b1c95131eac783⟩
def b682:PLift (Impossible (0x10100200000000000000000000000,0xaabb6aa40000000000000000000000000)):=⟨k 9 7 16 0xa75548799286d5605393b6709c2077f5ac7911441159854255855acd12c2de9c6548498f59a45b73f5f3f2f8a0ab07ceb3b49a987c1eec7acdd19ab056e45bd7aba92a750aea8cb799aa4e6cb6598522e9ea6a979f0c3202d4cbb01427c5bc77a2a50c11063256095ad7081ea50ab301bc704b16a97a22c12c0792cd188c96d7f222a92a5a5783⟩
def b683:PLift (Impossible (0x100200000000000000000000000,0xaabb7aa40000000000000000000000000)):=⟨k 9 8 15 0x8a8d51a1cc8bd4f1ca92cc7389e1da98d41131c89deb4cab70acc913d3c5b85c31cc6dc254672d08f58a953a1b28f7a4d65aa8b840b85598290c1776ef0eb30d4ba1ee5802c5ed534f4c3243cc982265ac585296958a669531588cb339a1559be6c8460c44186005aef7202174ea9b262f6ab364bb15be038bcb230adc403169fa443971da232b0dbc1e84e39ca006159f8ec9a0da3d06ab363c469f15b91723b4a1f656036d164352783⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 77 (s 75 (s 106 b0.down (s 88 b1.down (s 94 b2.down (s 91 b3.down b4.down)))) (s 95 (s 123 b5.down (s 139 b6.down (s 83 b7.down (s 67 b8.down b9.down)))) (s 83 (s 145 b10.down b11.down) (s 123 (s 110 b12.down (s 90 b13.down b14.down)) (s 119 (s 135 b15.down (s 155 b16.down b17.down)) (s 103 (s 147 b18.down (s 91 b19.down (s 67 b20.down (s 43 b21.down (s 59 b22.down b23.down))))) (s 91 (s 110 b24.down (s 96 b25.down b26.down)) (s 111 (s 67 b27.down (s 59 b28.down b29.down)) (s 127 b30.down b31.down))))))))) (s 97 (s 83 (s 75 b32.down (s 135 b33.down (s 85 b34.down b35.down))) (s 71 (s 131 b36.down (s 119 b37.down b38.down)) (s 119 b39.down (s 131 b40.down (s 125 b41.down b42.down))))) (s 67 (s 83 (s 95 b43.down (s 85 b44.down (s 55 b45.down (s 135 b46.down (s 145 b47.down b48.down))))) (s 95 (s 78 b49.down (s 84 b50.down (s 85 b51.down b52.down))) (s 89 (s 75 b53.down (s 79 b54.down (s 127 b55.down b56.down))) (s 71 (s 101 b57.down (s 125 b58.down (s 161 b59.down (s 131 b60.down (s 155 b61.down b62.down))))) (s 101 b63.down (s 59 (s 125 b64.down (s 131 b65.down (s 143 b66.down b67.down))) (s 53 (s 131 b68.down (s 125 b69.down (s 143 b70.down b71.down))) (s 47 (s 125 b72.down b73.down) b74.down)))))))) (s 92 (s 83 (s 66 b75.down b76.down) (s 75 (s 147 b77.down (s 137 b78.down (s 127 b79.down (s 157 b80.down b81.down)))) (s 79 (s 59 b82.down (s 123 b83.down (s 131 b84.down b85.down))) (s 85 b86.down (s 81 b87.down (s 73 b88.down b89.down)))))) (s 112 (s 75 (s 137 b90.down (s 127 b91.down (s 47 b92.down b93.down))) (s 110 b94.down (s 89 b95.down (s 124 b96.down (s 68 b97.down (s 145 b98.down (s 152 b99.down b100.down))))))) (s 72 (s 127 (s 106 b101.down (s 118 b102.down b103.down)) (s 147 (s 106 b104.down (s 110 b105.down (s 118 b106.down (s 116 b107.down (s 109 b108.down b109.down))))) (s 137 (s 123 b110.down (s 111 b111.down (s 99 b112.down (s 91 b113.down (s 103 b114.down b115.down))))) (s 132 (s 57 b116.down (s 157 b117.down (s 47 b118.down b119.down))) (s 122 (s 57 b120.down (s 47 b121.down b122.down)) (s 57 b123.down (s 157 b124.down (s 167 b125.down b126.down)))))))) (s 62 (s 127 (s 75 b127.down (s 71 b128.down (s 63 b129.down b130.down))) (s 132 (s 94 b131.down (s 116 b132.down (s 61 b133.down (s 50 b134.down b135.down)))) (s 122 (s 147 b136.down (s 137 b137.down (s 57 b138.down (s 47 b139.down (s 157 b140.down b141.down))))) (s 91 b142.down (s 75 b143.down (s 79 b144.down b145.down)))))) (s 57 (s 127 (s 83 b146.down b147.down) (s 132 (s 83 b148.down (s 95 b149.down b150.down)) (s 83 b151.down (s 95 b152.down (s 71 b153.down b154.down))))) (s 122 (s 47 (s 78 b155.down (s 76 b156.down (s 74 b157.down b158.down))) (s 127 b159.down (s 71 b160.down (s 85 b161.down b162.down)))) (s 126 b163.down (s 118 b164.down (s 114 b165.down (s 106 b166.down b167.down))))))))))))) (s 119 (s 97 (s 135 (s 131 b168.down (s 126 b169.down (s 146 b170.down (s 136 b171.down b172.down)))) (s 125 (s 126 b173.down (s 136 b174.down (s 151 b175.down b176.down))) (s 85 (s 129 b177.down (s 133 b178.down (s 137 b179.down b180.down))) (s 120 (s 94 b181.down b182.down) (s 110 (s 129 b183.down (s 126 b184.down b185.down)) (s 100 b186.down (s 130 (s 65 b187.down (s 55 b188.down (s 70 b189.down b190.down))) (s 140 b191.down b192.down)))))))) (s 129 (s 127 (s 95 b193.down (s 155 b194.down (s 140 b195.down (s 120 b196.down (s 100 b197.down b198.down))))) (s 133 (s 107 b199.down b200.down) (s 103 (s 107 b201.down (s 92 b202.down b203.down)) (s 91 (s 112 b204.down (s 118 b205.down (s 136 b206.down b207.down))) (s 85 b208.down b209.down))))) (s 137 (s 85 (s 81 b210.down (s 91 (s 135 b211.down (s 141 b212.down b213.down)) (s 61 b214.down (s 96 b215.down (s 86 b216.down (s 76 b217.down b218.down)))))) (s 127 (s 120 b219.down b220.down) (s 91 (s 99 b221.down (s 120 b222.down (s 141 b223.down b224.down))) (s 103 (s 141 b225.down (s 99 b226.down b227.down)) (s 109 (s 75 b228.down b229.down) (s 79 (s 133 b230.down (s 157 b231.down b232.down)) (s 73 b233.down b234.down))))))) (s 153 (s 127 (s 65 b235.down (s 73 b236.down (s 57 b237.down (s 49 b238.down b239.down)))) (s 109 b240.down (s 91 (s 112 b241.down (s 107 b242.down (s 87 b243.down b244.down))) (s 103 (s 107 b245.down b246.down) (s 79 b247.down (s 73 b248.down b249.down)))))) (s 81 (s 133 (s 77 b250.down (s 92 b251.down (s 112 b252.down b253.down))) (s 125 b254.down (s 109 (s 107 b255.down (s 147 b256.down b257.down)) (s 141 (s 103 b258.down b259.down) (s 101 b260.down (s 103 b261.down (s 91 b262.down b263.down))))))) (s 161 (s 57 (s 133 b264.down (s 125 b265.down b266.down)) (s 65 (s 87 b267.down (s 107 b268.down (s 147 b269.down b270.down))) (s 73 (s 87 b271.down (s 107 b272.down (s 147 b273.down b274.down))) (s 41 (s 87 b275.down (s 107 b276.down (s 147 b277.down b278.down))) (s 87 b279.down (s 107 b280.down (s 147 b281.down b282.down))))))) (s 73 (s 125 b283.down (s 133 (s 169 b284.down b285.down) (s 141 (s 169 b286.down (s 185 b287.down (s 177 b288.down b289.down))) (s 109 b290.down (s 149 (s 169 b291.down (s 177 b292.down b293.down)) b294.down))))) (s 65 (s 185 (s 133 b295.down (s 109 b296.down b297.down)) (s 177 (s 109 b298.down (s 133 b299.down (s 125 b300.down b301.down))) (s 109 b302.down (s 133 b303.down (s 125 b304.down b305.down))))) (s 57 (s 169 (s 109 b306.down (s 125 b307.down b308.down)) (s 125 b309.down (s 133 b310.down b311.down))) (s 133 b312.down (s 125 b313.down b314.down))))))))))) (s 109 (s 123 (s 89 (s 122 b315.down (s 127 b316.down (s 87 b317.down b318.down))) (s 65 (s 107 b319.down (s 131 b320.down (s 149 b321.down b322.down))) (s 83 (s 145 b323.down (s 129 b324.down b325.down)) (s 71 (s 73 b326.down (s 129 b327.down (s 81 b328.down b329.down))) (s 107 b330.down (s 59 b331.down b332.down)))))) (s 120 (s 127 (s 126 b333.down b334.down) (s 135 b335.down (s 137 (s 111 b336.down b337.down) (s 129 b338.down (s 133 b339.down (s 139 b340.down b341.down)))))) (s 118 (s 135 (s 137 b342.down (s 131 b343.down b344.down)) (s 129 b345.down (s 131 b346.down b347.down))) (s 122 (s 111 (s 127 b348.down (s 137 b349.down b350.down)) (s 129 (s 131 b351.down b352.down) (s 132 (s 131 b353.down b354.down) (s 126 (s 127 b355.down b356.down) (s 108 b357.down b358.down))))) (s 116 (s 127 (s 135 b359.down b360.down) (s 129 b361.down (s 131 b362.down (s 124 b363.down (s 126 b364.down b365.down))))) (s 124 (s 131 (s 132 b366.down b367.down) (s 127 b368.down (s 111 b369.down (s 135 b370.down b371.down)))) (s 127 b372.down (s 111 b373.down b374.down)))))))) (s 111 (s 127 (s 137 (s 100 b375.down (s 94 b376.down (s 88 b377.down (s 103 b378.down (s 91 b379.down b380.down))))) (s 145 (s 89 b381.down (s 101 b382.down (s 83 b383.down (s 107 b384.down (s 131 b385.down b386.down))))) (s 153 (s 89 b387.down (s 125 b388.down (s 131 b389.down b390.down))) (s 89 b391.down (s 73 b392.down (s 65 b393.down b394.down)))))) (s 137 (s 91 (s 125 b395.down (s 123 b396.down (s 122 b397.down (s 116 b398.down (s 120 b399.down b400.down))))) (s 103 (s 125 b401.down (s 123 b402.down (s 116 b403.down b404.down))) (s 100 (s 139 b405.down (s 133 b406.down b407.down)) (s 112 b408.down (s 94 b409.down (s 88 b410.down (s 73 b411.down b412.down))))))) (s 133 (s 107 (s 145 b413.down (s 73 b414.down b415.down)) (s 112 (s 125 b416.down b417.down) (s 92 b418.down (s 132 (s 145 b419.down (s 161 b420.down b421.down)) (s 142 b422.down (s 87 b423.down b424.down)))))) (s 125 (s 145 (s 112 b425.down (s 107 b426.down (s 92 b427.down (s 87 b428.down (s 122 b429.down b430.down))))) (s 151 (s 89 b431.down (s 81 b432.down (s 153 b433.down b434.down))) (s 103 (s 142 b435.down b436.down) (s 91 b437.down (s 85 b438.down b439.down))))) (s 123 (s 145 (s 107 b440.down (s 131 b441.down (s 149 b442.down b443.down))) b444.down) (s 141 (s 124 b445.down (s 116 b446.down (s 120 b447.down b448.down))) (s 131 (s 145 (s 124 b449.down b450.down) b451.down) (s 139 (s 145 b452.down (s 149 (s 120 b453.down b454.down) b455.down)) (s 145 b456.down b457.down))))))))) (s 123 (s 110 (s 91 (s 137 b458.down (s 112 b459.down (s 87 b460.down b461.down))) (s 112 (s 86 b462.down (s 81 b463.down (s 126 b464.down b465.down))) (s 94 b466.down (s 100 (s 87 b467.down b468.down) (s 88 b469.down (s 118 b470.down (s 106 (s 73 b471.down (s 79 b472.down b473.down)) b474.down))))))) (s 112 (s 125 (s 91 b475.down (s 103 b476.down (s 79 b477.down (s 97 b478.down (s 133 b479.down b480.down))))) (s 137 (s 91 b481.down (s 141 b482.down (s 81 b483.down (s 61 b484.down (s 171 b485.down b486.down))))) (s 149 (s 95 b487.down (s 65 b488.down (s 135 b489.down (s 145 b490.down b491.down)))) (s 129 b492.down (s 133 (s 140 b493.down b494.down) (s 141 (s 143 b495.down (s 155 b496.down b497.down)) (s 145 (s 143 (s 91 b498.down b499.down) (s 155 b500.down (s 161 b501.down b502.down))) b503.down))))))) (s 118 (s 137 (s 135 b504.down (s 95 b505.down (s 120 b506.down (s 125 b507.down (s 140 b508.down b509.down))))) (s 97 (s 125 b510.down b511.down) (s 127 (s 145 b512.down b513.down) (s 107 b514.down (s 122 (s 145 b515.down b516.down) (s 92 (s 157 b517.down b518.down) (s 87 (s 157 b519.down b520.down) b521.down))))))) (s 114 (s 97 b522.down (s 91 b523.down (s 100 b524.down (s 106 b525.down b526.down)))) (s 116 (s 124 b527.down (s 136 b528.down (s 127 b529.down (s 133 b530.down b531.down)))) (s 107 (s 120 b532.down b533.down) (s 137 b534.down (s 127 b535.down (s 97 b536.down (s 87 b537.down b538.down)))))))))) (s 107 (s 120 (s 118 (s 137 b539.down b540.down) (s 124 b541.down (s 106 (s 129 b542.down (s 125 b543.down (s 137 b544.down b545.down))) (s 103 b546.down (s 97 b547.down b548.down))))) (s 118 (s 135 (s 145 b549.down (s 89 b550.down (s 133 b551.down (s 137 b552.down (s 153 b553.down b554.down))))) (s 126 (s 125 b555.down b556.down) (s 138 (s 125 b557.down b558.down) (s 114 b559.down b560.down)))) (s 114 (s 125 (s 91 b561.down (s 97 b562.down b563.down)) (s 127 (s 130 b564.down (s 145 b565.down b566.down)) (s 129 (s 95 b567.down (s 130 b568.down b569.down)) (s 131 b570.down b571.down)))) (s 116 (s 129 (s 97 b572.down (s 91 b573.down b574.down)) (s 127 b575.down (s 131 b576.down (s 137 b577.down b578.down)))) (s 112 (s 126 (s 125 b579.down (s 135 b580.down b581.down)) (s 125 b582.down (s 122 b583.down b584.down))) (s 127 b585.down (s 133 (s 130 b586.down b587.down) (s 129 b588.down (s 125 b589.down (s 135 b590.down b591.down)))))))))) (s 127 (s 112 (s 99 (s 101 b592.down (s 137 b593.down b594.down)) (s 101 b595.down b596.down)) (s 114 (s 97 (s 125 b597.down b598.down) (s 103 (s 137 b599.down (s 129 b600.down (s 141 b601.down (s 133 b602.down (s 145 b603.down b604.down))))) (s 99 (s 91 b605.down b606.down) b607.down))) (s 118 (s 101 (s 129 b608.down (s 126 b609.down (s 120 b610.down b611.down))) (s 99 b612.down (s 97 b613.down b614.down))) (s 108 (s 122 b615.down b616.down) (s 116 (s 97 b617.down (s 103 b618.down (s 99 b619.down b620.down))) (s 97 b621.down (s 103 b622.down b623.down))))))) (s 125 (s 95 (s 112 b624.down (s 114 b625.down (s 116 b626.down (s 118 b627.down b628.down)))) (s 99 (s 116 b629.down (s 114 b630.down (s 118 b631.down (s 108 b632.down (s 120 b633.down b634.down))))) (s 103 (s 112 (s 132 b635.down (s 135 b636.down (s 129 b637.down b638.down))) (s 116 (s 132 b639.down (s 137 b640.down b641.down)) (s 118 (s 137 b642.down (s 122 b643.down b644.down)) (s 108 b645.down (s 120 b646.down (s 132 b647.down b648.down)))))) (s 97 (s 131 b649.down (s 135 b650.down (s 91 (s 143 b651.down b652.down) b653.down))) (s 91 b654.down b655.down))))) (s 129 (s 103 (s 112 (s 137 b656.down b657.down) (s 114 b658.down (s 118 (s 137 b659.down b660.down) b661.down))) (s 101 (s 91 b662.down b663.down) (s 112 (s 143 b664.down b665.down) (s 116 b666.down (s 118 b667.down b668.down))))) (s 131 (s 101 (s 114 b669.down (s 118 b670.down b671.down)) (s 114 b672.down (s 116 (s 137 b673.down b674.down) (s 118 (s 141 b675.down (s 137 b676.down b677.down)) b678.down)))) (s 120 b679.down (s 116 b680.down (s 114 b681.down (s 112 b682.down b683.down))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H2 :=
  OMA.AP216.finish OMA.AP216.closed_root

