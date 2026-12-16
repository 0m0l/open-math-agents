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
theorem b0:Impossible (0xa000500200028000000000000000000,0x220240000000000000000000000000):=k 9 6 11 0xb6dd00255e0f75670da2357437af634a98f567ac13b66944cdd1f34c88a2e396e2d3f4d93905b745d7c3
theorem b1:Impossible (0x2000580200028000000000000000000,0x8220240000000000000000000000000):=k 9 5 8 0x35648696189c86a33864b54b5ebc63ee8895943
theorem b2:Impossible (0x2000500200028000000000000000000,0x82202c0000000000000000000000000):=k 9 7 10 0x3cdd5a2725ba3e1acd551a64bd1af558c62ca68106be001b8ca1e8f189b8ccc6d57c30af55db95695e46beadcec2b74b92f27c1a7818b84d1e49afc1f5de41bca58e0c92e52448ce122367374db0a40306996dc251f0eeb
theorem b3:Impossible (0x2000100210028010000000000000000,0x220640000000000000000000000000):=k 9 5 7 0x29a27a0a4d489294eb6c3d29423d179369a33
theorem b4:Impossible (0x2000100210068000000000000000000,0x220640000000010000000000000000):=k 9 5 10 0x1892cc57f57c6797d9b94d63b0af3ad93386d7381a43429aceab
theorem b5:Impossible (0x2000100210028000000000000000000,0x220640000040010000000000000000):=k 9 6 9 0x6cdeaabe18c9ae64ac9bacf849ba1a75ff0a9aacf6f9fc9ecd9a7d4cf6f5f9475f6a71a599af3af997c34f6f933db5ccaba4cfc6559edf3ea449913
theorem b6:Impossible (0x2000100600028010000000000000000,0x220640010000000000000000000000):=k 9 6 9 0x29b644af0bd3d4d1e7b681f12998d3a650537267b682570a1d6df2ac3e4302803d4aad0a63376093
theorem b7:Impossible (0x2000100600068000000000000000000,0x220640010000010000000000000000):=k 9 4 5 0xc6c371262e4cb3a95c4875b
theorem b8:Impossible (0x2000100600028800000000000000000,0x220640010040010000000000000000):=k 9 5 9 0x296a1f24866915243429b93b1b4b619ad3a1a59f52433c74352b94d92ca0a675b
theorem b9:Impossible (0x2000100600028000000000000000000,0x220640010040810000000000000000):=k 9 6 12 0x3533405a63619ad315b8cc66a50eb6d90a5a5291cfa9c2cd1c7573e773729245532d277b619cd056e3355ab4fc6f55ed727ac3ad82a5fc775d8d127831ab414a1d7927599d6e4b
theorem b10:Impossible (0x2000100280028010000000000000000,0x220640410000000000000000000000):=k 9 4 7 0x1c37480c5e393b6c578c96e5093
theorem b11:Impossible (0x2000100280028000000000000000000,0x220640410000010000000000000000):=k 9 7 10 0x227434fcb09496991a6c14e9813f1ca2b4eb6560386e1c0012eb3e126ca6897ea24817961d6ed6e88687efc725ccd73ad08fb3358b31bb2d37582947db75bd125e9471cfa9b259269b99b943addedae000a78cab
theorem b12:Impossible (0x2000180200028000000000000000000,0x220640490000000000000000000000):=k 9 6 12 0x537af615790d9259b034480149e0721132ae5da571684c61f8c9245d0ac69d715a8cd8744d8696ec61321566a72855a167b6875675b
theorem b13:Impossible (0x2000102200028000000000000000000,0x2206c0490000000000000000000000):=k 9 6 13 0x10f1df2a4009fb54240104f72a5f5bd08d12293878bb49d33194d0a6494252e4963fe9e8e9a52eb
theorem b14:Impossible (0x2000110200028000000000000000000,0x2206c2490000000000000000000000):=k 9 6 9 0x52a1f634f86589067b8c15a24ea6b4c3b1a246144c9582d384cf0dd755daf2a2c32ba53a663844504519857ca2b4e9da519dd7737c8e42a8e7e3
theorem b15:Impossible (0x2000100200028000000000000000000,0x2206d2490000000000000000000000):=k 9 5 8 0x25ac3639745465b0d33c89c4d8612dae62b429b0c96f508d32dc6b975630eab
theorem b16:Impossible (0xa000100a000a0000000000000000000,0x220240000008000000000000000000):=k 9 6 11 0x2ae9e32f588d31e2d9149ef4275371609ff2e73dec5aa8f1490856d26e21d723b4c84db87f1ec5a8c96bdf6c4a1f2d27c72656ccf146ed4023e0886fe9100cd6916e17c3
theorem b17:Impossible (0xa000100a10020000000000000000000,0x220240000088000000000000000000):=k 9 5 8 0x47d89bf4c678bd4d3284eaf3cd56d71d9d8df18cea6b3e1b44eaee0ab
theorem b18:Impossible (0xa000100a00020000000000000000000,0x220240010088000000000000000000):=k 9 7 11 0x2d468ac727cd21a34e15e2b3d5ae4c52e442e2fc6aaaa65c2d71ae4eb844e06b90968822685c5a66e9e98f03528858908874cebf48f00f10997640df291da419e2e4c2ce9d97eb6160b19f26e9ea861769426e3
theorem b19:Impossible (0x8000080002000100a00020000000000000000000,0x8220240000008000000000000000000):=k 9 6 10 0xb340f44c5764b5d01d16de2359a33c90d32b467532ccd76dda2d0eb1d627b95b244b4475b6de695625f96dea6bb5185bbca73395b24343174eab
theorem b20:Impossible (0x88002000100a00020000000000000000000,0x8000000008220240000008000000000000000000):=k 9 4 8 0xc8f760a32f066ae5f23c2
theorem b21:Impossible (0x80002008100a00020000000000000000000,0x8000008008220240000008000000000000000000):=k 9 5 8 0x112b40cc5adde16adc55a627bc4fd394d01e452b7b74eab
theorem b22:Impossible (0x8000000080002000100a00020000000000000000000,0x8000008008228240000008000000000000000000):=k 9 5 11 0x112ab5863c650678b277cb72b748867881033ca46619cbce947ca079d32869ce70b2a4b
theorem b23:Impossible (0x80002000100a00020000000000000000000,0x8008000008008228240000008000000000000000000):=k 9 6 10 0x1351940528de4a84539cd01a77b5693c51e2e2e04672543d5b985d8996098d3a1b0dcb6fb7cae29865061ce94868a327dce5128ce8450e6d01a6193ac251cd3
theorem b24:Impossible (0x2000100a00820000000000000000000,0x80008220240000008000000000000000000):=k 9 6 10 0x8642d4224cad14665fe361ac78671780d5a6a8eec96d0f3d551319e24fb02f86af302b00f34b53658e3f36baf2b9e3b9b54e4ecbd572d58e775395ae1c0dc3ab1c6b9315b3ccc683
theorem b25:Impossible (0x82000100a00020080000000000000000,0x80008220240000808000000000000000000):=k 9 5 9 0x91b5b6a914e1234df322d264e29ab506108f1325dac8160d3ba7eb5c06303afc463
theorem b26:Impossible (0x2100100a00020080000000000000000,0x80088220240000808000000000000000000):=k 9 3 4 0x16d86a943256063
theorem b27:Impossible (0x8000000000002000100a00020080000000000000000,0x80088320240000808000000000000000000):=k 9 5 9 0x2edc4f1debb49f7223011da784976af43bfc63f3449f7a211249818e15cb80d3
theorem b28:Impossible (0x2000100a00020080000000000000000,0x8000000080088320240000808000000000000000000):=k 9 6 9 0x96c90d106bf35506303196da0e798c499ea9c28d18b11da0d848d37e60ec5203ead3258825bc7621a76b54a6f6becc53f4e505297ad09bf39c9d7e231f33
theorem b29:Impossible (0x800000002000100a00020000008000000000000,0x80008220240000808080000000000000000):=k 9 6 13 0x58d9bf1365a2419e3c4aadc22dbccc7313eba9ad56e15968905da7e325de259619d9e5b684379ad56ea1bed01995e3c66ab536d974b72819e35a6435f6c8ba1182c9643686ab54683
theorem b30:Impossible (0x800000002000100a00020000000000000000000,0x80008220240000808080008000000000000):=k 9 7 11 0x70d618a81c9eaa3096a13da65b50923ada84d58e6e32db8c73461a8160ce1469593a1a2f714a171a08edb9f0df0e43e6193a41a4e1540d0abcacc3be4f3af3b69a642d26ab44c3334cb69d6f0b
theorem b31:Impossible (0x2000100a00020000000000000000000,0x800080008220240000808080000000000000000):=k 9 6 9 0x3d728198539f38fec86b947319a6db3e73e35a64367385c711a821b25a0cc6d1d570fbae39eab419cac186355ab5c9fb1cc678f13d455b843fb55c6735d0d50fcb2f59d53
theorem b32:Impossible (0x2800002000100200820000000000000000000,0x220240800008000000000000000000):=k 9 5 8 0x1034c886913c7899fc5d2d5e430052d0afe33202e162b
theorem b33:Impossible (0x2000002000100200820000000000000000000,0x800000220240800008000000000000000000):=k 9 7 11 0x636d3c444a0f47a944a0c299ac171a3960a25e9e02da8129e3c7ba72b3e709f159d677bfb1e87c8648ca2929e1309af44a224f9c1385b25c9881eb3180d35e2ae6ca6594761915d2d8678eeb
theorem b34:Impossible (0x8002004100200820000000000000000000,0x2000000220240800008000000000000000000):=k 9 6 11 0x422a82b9ae58457e3160b4f16a06a8a51aa3cdd9b6d50146e611d2e49e7b3567d315c5078a08e794e16ad2aa686b94e099ab9755ad59af1011599f3
theorem b35:Impossible (0x8002000100200820000000000000000000,0x2000000224240800008000000000000000000):=k 9 6 11 0x19ac1af33e18aeb883c63b435aef0c56ecdb9b258577356a32c46c93a5863358423cf277e3862b35aee650bf22b766b5927aabb833
theorem b36:Impossible (0x800000002000100200820000000000000000000,0x2008000220240800008000000000000000000):=k 9 6 9 0x16402d092c1aa2b01a14015c21be3da6c364892c1aa2b6532e198ab2ad381b2583319afc19afc6e70495a7cf2b
theorem b37:Impossible (0x2000100200820000000000000000000,0x802008000220240800008000000000000000000):=k 9 7 11 0x8d4da746125aad32d56f8d3214ca657599229b27f8c5a8a6f11a9d9c56dcc26bf08829a16b29b2783319b95fd374f1eea4f19a0319aecc0699f14014924b592d0a01cf6c970cc72e4142db75c72d6eb44960cc7215f45ed8e795ad3
theorem b38:Impossible (0x2000a004100200020000000000000000000,0x220240800808000000000000000000):=k 9 6 8 0x85255ae60878bedcd284ef69f10899e138f140f2134fcdb6b1e6016f9393a9c240889c4c16f2d5c9683
theorem b39:Impossible (0xa004100200020000000000000000000,0x20000220240800808000000000000000000):=k 9 7 12 0xbcd7f4cbc1634d0a373dc03e81a48f728080375e6b318ade4e851843ae53214186674a34c89f0d6af1447492ed6979d075f27418aac8264c20f8b2da2df0ba646904d5803792e37e2062c8b
theorem b40:Impossible (0xa000100240020000000000000000000,0x224240800808000000000000000000):=k 9 6 12 0x61a4340fe262cc3f195a8e8abb49f086636d2ecc86f1ee92ac86d391da81e4076db38f4a1576941dabf35af1432fcc26b101f55908678afcb1ae44190d93fcd62f8faaf0b
theorem b41:Impossible (0xa000100200120000000000000000000,0x224240840808000000000000000000):=k 9 6 10 0xadc3c19c49415b87c4d928660c46653486a3321fa5cb9d71c80ed377a3371c2e17e16aeccd4e8a36d218e18b561576a88b7927afb2e79ab1a8dda82106c5bf3
theorem b42:Impossible (0xa000100200020400000000000000000,0x224240840908000000000000000000):=k 9 7 11 0x266d9c1e80ff4bd233b49d3c488d11aacbacf98e6d9e251bbf3860315a87aac3c18b4398cbd675ed28cdc62cc152e2a1748b459a2db666910744621e3275c86a3371bd68a1c86a3346afe2f8723c483156f1663
theorem b43:Impossible (0xa000100200020000000000000000000,0x224240840908400000000000000000):=k 9 7 12 0x5c9f2d8ac5cf0d96f07e6b9061d32cab0888cd5652f41e1f280171b6ef220cb73221f0722cd198ed3e1d329bc463ae66923b83afaed9962062c55048cc125a9d4c0565881e8e9d2b8400596ed92d461397074db345474a5b3800d40f5816b4ed2b46ae4b
theorem b44:Impossible (0x8002800100200020000000000000000000,0x8220240800808000000000000000000):=k 9 7 11 0xf356939418674619cbc18194a1573372f062d20fa9c2d7c397ad4570f52ebb565eb44bdda735ba41ba0c99c0d070213a5b4a8cb8b5ba4949ff3ce882b5a8ab866493224995b6c32243253dd36acaf954e0d1306643
theorem b45:Impossible (0x800000002800101200020000000000000000000,0x8008220240800808000000000000000000):=k 9 4 6 0x96fdee9cad0986eb3a913499ee459408603
theorem b46:Impossible (0x800000002800180200020000000000000000000,0x8008220241800808000000000000000000):=k 9 5 9 0x152025317e52afd719a18a33018285f53d554f2cd7432192d11414133
theorem b47:Impossible (0x800000002800100200020000000000000000000,0x80082202c1800808000000000000000000):=k 9 6 10 0x40d8a72ed4c049ca8c43c96fd60017e80213da6e9961d15eb49a628325fa21c3329bbc53917d7654e3c8ca3382c528dc07aba0460b34c5bd45a1d15634f2b
theorem b48:Impossible (0x22800100200020000000000000000000,0x800008008220240800808000000000000000000):=k 9 6 10 0x169e4f07aba6b374cb103cd5a12e178a20c6f669ca0675322e185bc4a346a9da7bba0d2e66a84519164ced5ead4b9955d12af3d6c53748f309dd1464344a3711a3
theorem b49:Impossible (0x2800100200020000080000000000000,0x800008028220240800808000000000000000000):=k 9 6 12 0x91badd120b8c173e1eed2442e66ec132862d0332b59da49529da7377d4c8b44b1c88a2d30434aa689011445933e4f0dcbd7ca64f7a0d32744a3219a4188e57a3
theorem b50:Impossible (0x2800100200020000000000000000000,0x800008028220240800808000080000000000000):=k 9 6 8 0x25b1942ccb294e47a5d19a96d266437810d556f71e35015f959aeb09987b22d56ad0332b465bb
theorem b51:Impossible (0x8008002000180200020000000000000000000,0x8a20240800808000000000000000000):=k 9 5 8 0x59b0c137a05a6fec9202d710784c588d61c3
theorem b52:Impossible (0x8000002004180200020000000000000000000,0x8008a20240800808000000000000000000):=k 9 6 10 0x7254a123c83d4949ee549b9bc1601d19c64e6b1f0580521182c7a8e13c4427b3c6d561681eb
theorem b53:Impossible (0x8000002000180200020000000000000000000,0x8008a24240800808000000000000000000):=k 9 6 10 0x31505a489559011a4b78fd5aad6ad69d29edea75441d2a45a74a83a8436ab202cc96d0c16c7a91f8ed34093e183d233b4c244601f9c56b36094a812d3a513e52e76951dadd6c10b
theorem b54:Impossible (0x2000180280020000000000000000000,0x8000008a20240800808000000000000000000):=k 9 7 13 0x7a64fc106c17c963f87d28c2688002b4f9a50c64b4431f20142c228fe89688e1c0d423e31ff5c0c604ed7ea08c60c16b52b309f543d5e08358b31f575fa6e9fba885a4dc77b3c26f4ccc703683f1499484deb
theorem b55:Impossible (0x8002000180200020080000000000000000,0x8000008a20240880808000000000000000000):=k 9 5 9 0x7a40607aba15bd4a4e3205d998232c1eb6db759d3864929ccdae30720adaef246174f2b
theorem b56:Impossible (0x22000180200020080000000000000000,0x8008008a20240880808000000000000000000):=k 9 5 7 0x8c99232a4c869d328f92593f456b1e4974c46436a8c543
theorem b57:Impossible (0x2000180200020080000000000000000,0x8008028a20240880808000000000000000000):=k 9 6 9 0x2a81e2a481558af2a48b77c9a17527da72b8a62e1359924a70e46b13d6136eb5a60dd29086808aca11d09db7402849723
theorem b58:Impossible (0x800000002000180200020000000080000000000,0x8000008a20240880808080000000000000000):=k 9 7 12 0x2a493e4c1c82368984d4258d720f3608c2dd92d51f4f2bd4da4f68e6e46497aa26aa60bb60bd1d341a62ebf1e24fa15eb55c2e1a44fc80789a2d698ad223d60107421af48ce2b87ca4b95499d2d335448cd0b
theorem b59:Impossible (0x2000180200020000000080000000000,0x808000008a20240880808080000000000000000):=k 9 5 6 0x7a64ff485d76b95d3b4ab0f6c136db04faba663
theorem b60:Impossible (0x8000000000002000180200020000800000000000000,0x8000008a20240880808080000080000000000):=k 9 6 11 0x206a324136b9c503e3429198d31b23054704b4c111cafcf928ccb77aa7c92d502e1104992d4013d596783eb4401f216b002644870663
theorem b61:Impossible (0x80000000002000180200020000800000000000000,0x8000008000008a20240880808080000080000000000):=k 9 6 9 0xaa647227d3484c8faf5fa27dcd146bb629dac9fe90988d85b41b9814988dc074c16b8b44a663
theorem b62:Impossible (0x800000000000002000180200020000800000000000000,0x8080008000008a20240880808080000080000000000):=k 9 5 8 0xecc2629c2653c38a3f325a7c94c164b548f5fab17d50d09e22472117c586ab44e7863
theorem b63:Impossible (0x2000180200020000800000000000000,0x808080008000008a20240880808080000080000000000):=k 9 6 9 0x5666b92d27ddab964f5eb323f33dabc7ef3461a4fb51e2744ff8a6e92efd704935d3648f427dd6496d46eb275b3da85bd684c924fbf6cd75bda63975b6e73d663
theorem b64:Impossible (0x2000180200020000000000000000000,0x8000008a20240880808080800080000000000):=k 9 6 9 0xad2ddc3678e43a767db5d93c2afe6976b49d6cebb69a6b489fceb65da99b29d7e069d785b2a0e6990de53192d02aee4b4089f664d5518a442f89a618c068a8a08c027af12a7481745ad3
theorem b65:Impossible (0x8002004100280020000000000000000000,0x8a202c0800808000000000000000000):=k 9 6 10 0x4e40e13449c25eb88cbc07b5c885c792900f4a3259260cb6d93f7b85c9ef449cb90c8f992c970951dd32555a5db55b44723d61368824f1a251601ab
theorem b66:Impossible (0x2004100280020000000000000000000,0x8008a202c0800808000000000000000000):=k 9 6 9 0x356490b84d1083e5921055c4d5da8cc420d51820a930446d45591629a228d07c63e12a289247c7ac569929d1a2725f5bf3
theorem b67:Impossible (0x2000101280020000000000000000000,0x8a242c0800808000000000000000000):=k 9 6 11 0x31a24461d2bb90d7bed807b492689dd01cf8fcc14670a74fc7cb0a74f103e07e78a334a2178a51ab9d31466d5037c23710d424e4b
theorem b68:Impossible (0x12000100280020000000000000000000,0x8a242c1800808000000000000000000):=k 9 5 8 0x39578d5ea45ee5ef3192bde67e2fd2678d1298ad32c013449bf3
theorem b69:Impossible (0x2000100280020100000000000000000,0x18a242c1800808000000000000000000):=k 9 6 9 0x40de56a78c26957cdbaccb6af499eaad589129c0de2e16bb2b26525e3e99806b983c192d32525a175c937289f5bf3
theorem b70:Impossible (0x2000100280020000000800000000000,0x18a242c1800808100000000000000000):=k 9 6 9 0x85b75f58fb545d60c57d1175963d69f4fcdd201d315c912d1e000528f47c32c96b504864d525ed34264b440d0b692d42775e6d7a465a52991723
theorem b71:Impossible (0x2000100280020000040000000000000,0x18a242c1800808100000800000000000):=k 9 7 14 0x73aab5cab8613744a7470660d38a1128fabac166848fce66926b998e9496a8bad11a2d7ba2ae1c0d50639182b352995e134c13efd25c1a2570549c918d008cd69fa7d265e4d1200f927c92df9a13
theorem b72:Impossible (0x2000100280020000000000000000000,0x18a242c1800808100040800000000000):=k 9 4 8 0x11b50190dc182a97ae50923e253e2
theorem b73:Impossible (0x22008100200020080000000000000000,0x8a202c0880808000000000000000000):=k 9 5 8 0x21a450bb76e7ab69880d5b990d4270cc53c00844b5f64c551f37422f2b
theorem b74:Impossible (0x2008100200020080000000000000000,0x28a202c0880808000000000000000000):=k 9 6 10 0x106a0de3fb3b4b9415d344917744340e65e95a8ad32f595e1eed3c0d315dd7248ab2f5dd5cefe98e4268027d39ba7c355b94f5dd2d3a5b0c33b55ac199463
theorem b75:Impossible (0x2008100200020000800000000000000,0x8a202c0880808080000000000000000):=k 9 6 9 0x30d9ced16b9a78bf193f56b9d70aed7acac15ae2b5dbf431037c0fef1c66e356bef3ae6b0cf0df0e43db5c126bccae17cee41203324cd2d683
theorem b76:Impossible (0x2008100200020000088000000000000,0x8a202c0880808080800000000000000):=k 9 6 11 0x4b59b2423261e399d8d20d9aa9195a95932d878e675ce96832eb85b64c3c1de2378f54f17464fb
theorem b77:Impossible (0x2008100200020000008000000000000,0x8a202c0880808080880000000000000):=k 9 6 9 0x2d3739008d2aba21bc3465bbc5c5419add6493bea9fd7899becbc0649f680ce1675ce70aeb19ce6cb86449e09f1d64fd52c17106775a0d8b
theorem b78:Impossible (0x2008100200020000000000000000000,0x8a202c0880808080808000000000000):=k 9 6 12 0x6256b82f534832cf82bc15b90c05526160c5ab3cd315ad3b4d975a295d2266bc931889062d362d07f4c26a118b3c17296a2b3a2ccd1d4d361a745586612f5f4d07a3
theorem b79:Impossible (0x82000101200020080000000000000000,0x8a282c0880808000000000000000000):=k 9 4 5 0x216d207c9609d11805e3
theorem b80:Impossible (0x82000100200020080000000000000000,0x8a282c1880808000000000000000000):=k 9 7 10 0x134f6c94936084a159fa306b0e333a91bb309a609516d736124c519c8d76a2d31c9213da609912d32301115b2886125e2c950527d66219aed00458990d37c99fe287091af2592a37a9b2762229274046c93a18f0b
theorem b81:Impossible (0x820001002000a0000000000000000000,0x8a282c0880808080000000000000000):=k 9 7 12 0x12a379c88e73259ed4266206bb2403229e2e472323d0901be175341b878b7eb4b4a37e3bb2464b673258825bc4a44270361b83229b17acd568315909427d6bb61be20cf87844584d310dc1985a3
theorem b82:Impossible (0x82000100200020000000000000000000,0x8a282c0880888080000000000000000):=k 9 6 10 0x25aa442e62533485cc626a9f530ced2188490c34ead985aed5db85f5322d06c8864d6168f17ebe296ed06d64bb25219ad34cfd6992291eb3
theorem b83:Impossible (0x80002000100200020000000000000000000,0x88a282c0880808000000000000000000):=k 9 5 8 0x74c9e65c5393a6bb41419a33f4a94e5af1e496fb4479584d3244d1e75c74833e2748373a663
theorem b84:Impossible (0x2000100200020000000000000000000,0x80088a282c0880808000000000000000000):=k 9 6 11 0x15aea597f14e4e98a5c885c9344720f315b24f2f15a24067d4dc6e12d62240660b7c9c82b4798ad0662b5795cf2b267eb5362681d79b56564a94e7274c8bc456e568932eab
theorem b85:Impossible (0x20000000002000102200808000000000000000000,0x220240000020000000000000000000):=k 9 5 11 0x635ddc944d6132690edeb4c9faf349992ec969812e14d3ed13139daad269b3668b431e33
theorem b86:Impossible (0x20002000102200808000000000000000000,0x20000000000220240000020000000000000000000):=k 9 4 9 0x109326903439f746133c3
theorem b87:Impossible (0x20000000000002000102200808000000000000000000,0x20000020000220240000020000000000000000000):=k 9 5 8 0x3d2e7d2b91f347d981a65cf0a6fb69bed0d345d65b4282066f17c3
theorem b88:Impossible (0x2000102200808000000000000000000,0x20020000020000220240000020000000000000000000):=k 9 6 11 0x85ba39a67ba010b7424d290a14ca775b46977a25b81431dced3234b1efb719a4cc66d331cf2a338b1034eb6e8ca76334c3e6e869dcef8609f0282dd520029e3d491703
theorem b89:Impossible (0x8802000102200800000000000000000000,0x220240000028000000000000000000):=k 9 6 11 0x1f6c1216deef1bd29f208e475d49b5ca4287b72bcf31904fb214667147a41f6469b2da27da033272c8d4e6f5c73
theorem b90:Impossible (0x20000008002004102200800000000000000000000,0x800220240000028000000000000000000):=k 9 5 8 0x1d284c912392b9dedaa066cbbc721e6c026d77060f18273
theorem b91:Impossible (0x8002004102200800000000000000000000,0x20000000800220240000028000000000000000000):=k 9 7 10 0x79a9c79b8ce96691cd86cd09750d4e60b8cee776bdba529f29982955cec934584e1065375114e1c70776490035f46d334680b6a0e1c65815edcadbc38e653b1c837ac993783cd85378a332320cc688c35c9b0e39e53
theorem b92:Impossible (0x8002000102200800000000000000000000,0x800224240000028000000000000000000):=k 9 6 12 0x10b5ee4ace0e26a778639056b5ed4ae7cb0cf2c4717caa4d563203111cc16d9c0f29a023983315b8396bbf16a44db94e58a42b05c127ca8545ba703d7b9a3b2479830071cd6b
theorem b93:Impossible (0x2000102202800000000000000000000,0x8000220240000028000000000000000000):=k 9 7 12 0x6ae444b42943da51394e69dcd9a65f0c5a1a157a349b0c1ccd019dd64b6d28906396234cb950d56efe4388b1c8d38e6495eec01835ef315398e78a109226f861e5669e2c46ab5afbc89349be36a293e1d0d1af03
theorem b94:Impossible (0x2000102200800000080000000000000,0x8000220240002028000000000000000000):=k 9 7 11 0x53822f25a14018cdba92f32ece86f9e86f842c26b0ca9399ed4601e18ae192e19b2af7658e43342920675919b1c01c92d729f5b6fae823f5aa39480020d34540d1cb29e96dca70422e11af1cf2b
theorem b95:Impossible (0x800000002000102200800000000000000000000,0x8000220240002028000080000000000000):=k 9 6 16 0x10b4af9a4327925845684ecc86e1c684cae19178c22f864b428665b78f751790d0190d92d0939d2dd627b50b9241c0de6c914d42c199e4b6cd7d1832953c0293508b48869f0f2b
theorem b96:Impossible (0x2000102200800000000000000000000,0x800008000220240002028000080000000000000):=k 9 6 11 0x199ba42f16992ed6011656f35d813619e66389cc26ad6cb50a4819eae8228e6565b4445e85c70a0e6eb92b9dfd34cfd13bd0dfa43321a85240cf36c1089c918e795df3
theorem b97:Impossible (0x802001102200000800000000000000000,0x220240000820000000000000000000):=k 9 6 11 0x7cee41bc1c0e4120224f1d17883e71268324f842c93e707cf83b2d171a2e17c20dab54a1353
theorem b98:Impossible (0x802000102200000800000000000000000,0x221240000820000000000000000000):=k 9 7 11 0x18d02bc9918ffa65e3916101ac16d8c69f6403266a7335393f4ad005e70346bcbb2f8da86b35451cd86eb78550b97902fa6e1c047332663bcba4c7cb638a5da83a816d8c0b65c0d44a74364937151a68509976ae4b
theorem b99:Impossible (0x8002800102200000800000000000000000,0x800220240000820000000000000000000):=k 9 6 11 0x870f423203100ae49254632e21523cc5335d5f430f2b7cd1c4023cf32c35ae52c4aabc21f2be4075217b5a13
theorem b100:Impossible (0x2800102200000800000000000000000,0x8800220240000820000000000000000000):=k 9 6 12 0xe075b5d044a5da9100dd6ebfa467cac7b0d72ba7db0c5a22c062c8a1cd8c96fd743b544d8fa22c92c26b2f5ad188c72c43962549086603164a458a4c7e570922b18d3
theorem b101:Impossible (0x800002000102200000800000000000000000,0x800a20240000820000000000000000000):=k 9 6 9 0x176a170522d142614435b9db247bad324835e8baf152e2119f434c952737cac8689abcb6c906b2063
theorem b102:Impossible (0x20000000002000102200000800000000000000000,0x800800a20240000820000000000000000000):=k 9 6 9 0x2186eb49c1adbd768d69d548b21a0d86eb5335821f2b4e06509813f582d09764929df8d5a13e9263598d76b9f040916e3
theorem b103:Impossible (0x22000102200000800000000000000000,0x20000800800a20240000820000000000000000000):=k 9 6 9 0x55ab499c6098b0522f6b0523c87d979b04c5b8d32408aeb41a99bef8472a622a131fde673284ee7663
theorem b104:Impossible (0x2000102200000800000000000000000,0x20000800820a20240000820000000000000000000):=k 9 6 10 0x1e682ed3058675bd29c35a711728868a4741a39dbe779ae5a0d82ca7a45b8c26ff026a138a113ed6ef79c5dde6b7634eeb29b80f919e3d48dcee7a84c87b249e14e43e5663
theorem b105:Impossible (0x2800102200080000000000000000000,0x220240000820800000000000000000):=k 9 6 11 0xeb742a25ec888031cfd6fb58f0418b4e08bd06921c0a182eb0d24793321a04647d051203762ef6e8d125de893c2182742e4520663
theorem b106:Impossible (0x2800102200000008000000000000000,0x2202400008a0800000000000000000):=k 9 5 8 0x22606893f164bb51bd0b29af18accfd663cb64a73cec9b2d79631ce8d61328b
theorem b107:Impossible (0x2800102280000000000000000000000,0x2202400008a0808000000000000000):=k 9 4 7 0xa371049f10cdae794464e5493
theorem b108:Impossible (0x2800102200000000000000000000000,0x2202400808a0808000000000000000):=k 9 7 11 0x38d5a42d5a58e1469674e7737e88a1eecf2924dc6ad189128524dc6b94244a711ba4d5aa19a446aa25e19c0d423ade3e4a371cd0c6969acdd7e19108e49d8fe69a7290939e31128544e2688d5a6e4d13445e64b6cff485954486745933
theorem b109:Impossible (0x802000102200008000000000000000000,0xa20240000820800000000000000000):=k 9 6 8 0x86f027e8e6eb89ba44194ec92e460aa14c66bb4569133561a4d0859a2486ecc168ac213844d41933
theorem b110:Impossible (0x802000102200000080000000000000000,0xa20240000828800000000000000000):=k 9 5 9 0x1a937157666bf4d12e2193f2a29d9b170a024c50b76a3b331aab2d72439031fd70b63
theorem b111:Impossible (0x802000102280000000000000000000000,0xa20240000828880000000000000000):=k 9 4 7 0x18a9792ca439a9338526493
theorem b112:Impossible (0x802000102200000000000000000000000,0xa20240080828880000000000000000):=k 9 7 11 0x10aeca3dc6c9371b47b8e52135298525214d66134286319c294ed6493e9829d733c90e7ef305364b5270a924b2bca61372a14298cc66e924944720b3064f0a4167b5a9bb311b44a189d2892594d43fc05326683
theorem b113:Impossible (0x22000182200000000000000000000000,0x800a20240000820800000000000000000):=k 9 5 9 0x2cea58f8562dad0773449e56534abd5b0aae13c184d21067e99306b
theorem b114:Impossible (0xa2000102200000000000000000000000,0x800a202c0000820800000000000000000):=k 9 5 8 0x2e6fd32839066ec43901cb1fc1e68b083b31cd82135f4c6b
theorem b115:Impossible (0x22000102200000000000000000000000,0x880a202c0000820800000000000000000):=k 9 6 10 0x34c3978d593055270a26a4f37eb9a6ab22d0f344b9a86508498cdd994da3e6be98d663d523d151c301a346321bcd55a83d5438d7a089e6e5115166993394c1eecd09f2a9114e998f6b
theorem b116:Impossible (0x800002000102200000000000000000000000,0x820a20240000820800000000000000000):=k 9 6 9 0x45b7437a2853454043872f7157e805315414c96d179e183e5d10f29a28c5ca042466f421adc78a1456510d520a83651ac29933
theorem b117:Impossible (0x2000102200000000800000000000000,0x800820a20240000820800000000000000000):=k 9 5 11 0x149005f10c764d06b090986028d6e5ed6e993c268d6870a66b1350900d6e3
theorem b118:Impossible (0x2000102200000000000000000000000,0x800820a20240000820800800000000000000):=k 9 6 12 0x6cd92e4f8a68df548335bae164902235853851631c49d4848b440d734dacd509c68a15ee8869906490bb918daeea150e14d528480cf744385dbe69550a8371e53
theorem b119:Impossible (0x202000100a00800080000000000000000,0x220242000020000000000000000000):=k 9 4 5 0xd9bb35c99cc56892cbd9b63
theorem b120:Impossible (0x8002000100a00800080000000000000000,0x200220242000020000000000000000000):=k 9 6 10 0x42447ae25552ca683180923322065136e11208ef06936c87bd7197c50d120ccd370977e06adf0cf269c05a07d80664ccf282c913c5b93
theorem b121:Impossible (0x2000100a00800080000000000000000,0x8200220242000020000000000000000000):=k 9 7 12 0xe5827a9cad657170d12b40c9a68e11e4d1c8e5dd22d05cbd4bd68b44ea4f534d18adbae0233d49a78eac02644ba92cd3006fe79b7dcd28688a4460c522009f132d3ee02848fd3eb686e5ea60b85a4df38f5bf3
theorem b122:Impossible (0x202000100202800080000000000000000,0x220242800020000000000000000000):=k 9 6 9 0x1e6e6d6280436e7643b21a9cc86e1092c019c379b031ddce473c534e1bcd81e5334e50338e62042cd139c13
theorem b123:Impossible (0x2000100202800080800000000000000,0x200220242800020000000000000000000):=k 9 5 8 0xd6d38e57108c93e1499170d544bf89ca718663
theorem b124:Impossible (0x2000100202800080000000000000000,0x200220242800020000800000000000000):=k 9 7 11 0x132ab78f31bf0978f33da4897525a6504904689b6f8e54968b4c66b24119a6f86435f90830c72b68699466a5a2d33eb8c0191906307e70c20cc469930fca1927c233c1d2a521b99ed429bd594d5a126ab72a66a73f1a93
theorem b125:Impossible (0x8002000100200800080080000000000000,0x220242802020000000000000000000):=k 9 6 9 0xab418749ce0cae722b5298ad06293b2ca6e5457ea9b4f9816b866a42bb0caf8bc4bd3e768f44ce73691e6e4df397fad6e7695af0819c355b94b43dc1941860c0b
theorem b126:Impossible (0x82000100200800080080000000000000,0x8000220242802020000000000000000000):=k 9 5 10 0x1b6bd680ae44ec2501250cc268d1122f0b0648
theorem b127:Impossible (0xa000100200800080080000000000000,0x8080220242802020000000000000000000):=k 9 5 9 0x2dbc71c81c471d4889a64a6a3069a94171739914339b21eb
theorem b128:Impossible (0x2000100200800080080000000000000,0x8088220242802020000000000000000000):=k 9 7 10 0x139917dee834a9aac1a425ea69dbef1255fa90c2e54459ed560d18a737cdcb44823cd1b9a62f0023e510a40619334c8223d4970e77e4e0e133d19c58d32db97ad03077aca43b25d85917c3
theorem b129:Impossible (0x8002000110200800080000000000000000,0x220242802020000080000000000000):=k 9 5 9 0x22d11aa5c67c083a651a6d56947eb94b6b843c89cf193329b9434d72642194799268783
theorem b130:Impossible (0x8002000100240800080000000000000000,0x220252802020000080000000000000):=k 9 5 7 0xd30395c9959e72886f9b4e05af86971cb9a6caf8b21a69fb49f16fca80e4c0b
theorem b131:Impossible (0x8002000100200800081000000000000000,0x220252842020000080000000000000):=k 9 5 8 0x15be356b0cf6f5e6952ed4d8392cb29b0cca9ef8c218ad34bd60d8e745cb0cacd2d4f8b
theorem b132:Impossible (0x8002000100200800080000000000000000,0x220252842020001080000000000000):=k 9 6 12 0x1ed5cc330f0b9106438856a021c4c0cb62b572e441905cc338bfa795b2af7da6a7c8699c99866515aa4b2fa8ab6cb24d16997ca8f85340b1e64354b8f0a7ca5dae80fe2a18ad49a4cd87e3
theorem b133:Impossible (0x2000002000100200800080000000000000000,0x8000220242802020000080000000000000):=k 9 7 12 0x152255c04f88a042598340a6558e426e8d1214d065b42bb968b44e8911ea4b157c99fc58d34488e3c29f0d12a7d0e53e6fb5c8fbf0fd3c7e0a15bb553e4134db27a6d3e78fd315993d6fcd1523f395a9c5f9cc8b6e08aeeb
theorem b134:Impossible (0x800000002004100200800080000000000000000,0x2008000220242802020000080000000000000):=k 9 5 11 0x53058009c4e4f3796df7a3816a34d96a31499c1a71c8bb54045f93c5853
theorem b135:Impossible (0x800000002000100200800080000000000000000,0x2008000224242802020000080000000000000):=k 9 7 10 0x12d219c41a9560d1490b52b9c96436686b753481d2dd4d30b35ba9a43379a9cfc74b34a5a25d83b321a9cc9688610cca690d4660585d2cd2ea07158cdf9ae41a2930b15866ca7b5079c1a40ccb
theorem b136:Impossible (0x2000100200800080000000000000000,0x802008000220242802020000080000000000000):=k 9 6 12 0x16db4c97697e6cbc5c77a0a75922db6915d74b070a04d43e8eb30772df81361b83205d66a79c24134d1911a85344bf34dbe24a2aeb0fde6d2bd069eebe9df3
theorem b137:Impossible (0x2000104a00040080000000000000000,0x220242000820000000000000000000):=k 9 5 8 0xd207e1cd20494a19a556b71680b118a4094303f334c968c
theorem b138:Impossible (0x2000100a01040080000000000000000,0x220246000820000000000000000000):=k 9 4 8 0x49225d3d1d76cc31198ad226574b4199583
theorem b139:Impossible (0x2000100a00040480000000000000000,0x220246001820000000000000000000):=k 9 6 11 0x53441a6cb06045e228cbae8729776c869a3948c566e432d96dc3c0d32c04e85d156b3619d2d9aa5a438b375c65464335e133
theorem b140:Impossible (0x2002000100a00040080000000000000000,0x220246001820400000000000000000):=k 9 5 8 0x48d11b832f4a729d31cd98d31b837aa055b554a633
theorem b141:Impossible (0x2000100a00040080000000000000000,0x2000220246001820400000000000000000):=k 9 7 12 0x2cad01725b8309a62eb65baa196da04915a44e1207a5286ca74baf198b305a04c142f6dd6ab17cd2d5a4e9d90e6cd224863b36bad2b33481d9a4d96696899f2e9dcb83ed9175e5315df2aadb25a026cab465a877b6ebc6623
theorem b142:Impossible (0x2000100a01004080000000000000000,0x220242000860000000000000000000):=k 9 6 9 0x13469add12fdc692484f33250b9966604d13831e72b5a8232b003309af7913016d1175a337cf8cef43
theorem b143:Impossible (0x2000100a01010080000000000000000,0x220242000864000000000000000000):=k 9 3 4 0x26ef9c86e577268b53
theorem b144:Impossible (0x2000100a01001080000000000000000,0x220242000874000000000000000000):=k 9 3 4 0x116967499e3c72b
theorem b145:Impossible (0x2000100a01000480000000000000000,0x220242000875000000000000000000):=k 9 6 11 0xad1da3bb6c936d16dd5b3caa5a44d138459b2db0ccbba0c4e693b9bb495a230f40737cc85bad38559575180a30bb7cbc444a0e4c194b539933
theorem b146:Impossible (0x2000100a01000080000000000000000,0x220242000875400000000000000000):=k 9 6 9 0xab7c88dd26f9786353ca32b9b5cd26aba4f239325f9a45fc9a4ca6c5716d311a69f4135cc85bad28e4cab
theorem b147:Impossible (0x2000100a02000080000000000000000,0x220242001860000000000000000000):=k 9 6 10 0x62a6d400cc9688da1139a81bb414a376a644551af03499833f1c640844ba93ee68f04769fa1635119a2b461fa1893e1a274769f14e72b9cf8d5449af3
theorem b148:Impossible (0x42000100a00080080000000000000000,0x220242003860000000000000000000):=k 9 6 10 0x456e72c8e0ad2c43de8030c6534a6e53b49d71af462b5cb14ab2eb34e5230bbf214846a37065d7c3
theorem b149:Impossible (0x2000100a00080080000000000000000,0x40220242003860000000000000000000):=k 9 7 12 0x5e4c6e0f887bd72068f179f2b910b9a5283ce16e32b9997e915b958ad3a77b7c60ccc699e3dd94e95cca6ed6537c0333278b50bbf44ba41b07bace62b5aba53e2a1a26c68b382326a497d37ce2345992f8e2d544bb93c431a9a33
theorem b150:Impossible (0x2000100a00010080000000000000000,0x2202420038e0000000000000000000):=k 9 5 8 0x16972e671a728d6b179cb74e4c478af781f25cad72ecafcae78ba412787208e6b
theorem b151:Impossible (0x2000100a20000080000000000000000,0x2202420038f0000000000000000000):=k 9 4 8 0x2b416a37781fc465a3e1172735e20cc6b
theorem b152:Impossible (0x2000100a00000080000000000000000,0x2202420238f0000000000000000000):=k 9 7 10 0x89bb36888ce2681789b4346eb02d13e50c174f544ce78d2dd2744e2c9486ad6b71e08e808da08ce0699c6943d3438f4665b51b8f282ab93118d62b5fb928d324e92868b519d8d55726233ae6b
theorem b153:Impossible (0x82000100220008080000000000000000,0x220242800820000000000000000000):=k 9 6 11 0x16dc1e72546f42482862c9aac9181a7003ce82cd540fc0c9fbd199162946f438bece87a2da74c5d67880b8623
theorem b154:Impossible (0x2000100220008080000000000000000,0x80220242800820000000000000000000):=k 9 7 13 0xa6a9284976496886765072e58ce699ed3a20f840cd516f0c29b8d9a21745af7da4f68b3f678a3427fcd18b72f6b15a4b45f6879f0521166409d666bc7550ca691329a35ca688227400b71a079136b0663
theorem b155:Impossible (0x2000100220080080000000000000000,0x220242800828000000000000000000):=k 9 6 9 0x55108c9215abccad94b3a4e7394e4eb9ecd5ef5c724d09861d9a653f1a2d5a5209b754434dc2e0c8685045079b44dc98a74bb9288a4ccb
theorem b156:Impossible (0x82000100220002080000000000000000,0x2202428008a8000000000000000000):=k 9 4 6 0xc34c9964bf542e45424beb
theorem b157:Impossible (0x82000100220000080000000000000000,0x2202428008aa000000000000000000):=k 9 7 11 0x11ac44d86b9a649b8385c1a59b727f35c82b72992f93d2493e57224d34d8adeacabc7a9798ad13b1e8a3c58ad4664b7cf15d72462b44eb4df2343af6a05a304497f5791035d491c1a6dbdbe73a621c998ecb
theorem b158:Impossible (0xa000100220000080000000000000000,0x802202428008a8000000000000000000):=k 9 6 12 0xe5c68e5c6792ad16b977ced289f064f7b8c32bcb23a766aa8922cab7262f16ff5a509e2f7b8dca468b5e936a30471f23e1ea479c1efa063
theorem b159:Impossible (0x2000108220000080000000000000000,0x882202428008a8000000000000000000):=k 9 6 10 0x997209a4b62b27eb89a78cc98b5cd664a8bd9ae43ac56c5002db25d96b4c26c5197891a6488a87334426e3eb8cd0ae79f8e1c68079d28b2daa4e45259663
theorem b160:Impossible (0x2000100220000080000000000000000,0x8822024a8008a8000000000000000000):=k 9 7 13 0x9a85c88b6913167b64af996d22918e7eb1def90886325d239126b93c6bc7ca517941385582dc68e55f5759f07c9202a394d34fa904d52604e1548f5e0a2c5692aad7302d57ab3ac56e01a3288d488cc48925d96e3
theorem b161:Impossible (0x2000120200000880000000000000000,0x220242820820000000000000000000):=k 9 5 8 0xc72a06e51d78b3cae2f26acb44957c86f8f8987884ddaf45d6394d3883
theorem b162:Impossible (0x22000108200000880000000000000000,0x220262820820000000000000000000):=k 9 5 8 0xf6d1e1261c69834d8fe85266a404d72c04983
theorem b163:Impossible (0x22000100280000880000000000000000,0x22026a820820000000000000000000):=k 9 3 3 0x1329922d1263
theorem b164:Impossible (0x80022000100200000880000000000000000,0x22026a8a0820000000000000000000):=k 9 4 6 0x76d86eb4f9818e6eb21a63
theorem b165:Impossible (0x822000100200000880000000000000000,0x8000022026a8a0820000000000000000000):=k 9 5 8 0x1db75bf043931550992da045c8d72265ed9e20d0863
theorem b166:Impossible (0x22000100200000880000000000000000,0x8080022026a8a0820000000000000000000):=k 9 6 10 0xedb3c63c89f6c1217e063d79284e9954d551224267ea8322df9a0d315441a45dd70955426e3
theorem b167:Impossible (0x20000000002000100200000882000000000000000,0x20220262820820000000000000000000):=k 9 5 9 0x25ca33d6738a4a3ecdca31c0f66de6478e48ca2b6b71834972869c5853
theorem b168:Impossible (0x20000000002000100202000880000000000000000,0x20220262820820002000000000000000):=k 9 5 10 0x8c9a63480a0a4ce9334306fdfd56908638522e2c14328864abc29a6392a103
theorem b169:Impossible (0x20000008002000100200000880000000000000000,0x20220262822820002000000000000000):=k 9 6 8 0x10c8426d735b2610cc92b59257244c46c91d309a445270345bd7c0d0a796c0cba5bf05be42cc65a79997729a0f2b
theorem b170:Impossible (0x20000000002000100200000880080000000000000,0x8020220262822820002000000000000000):=k 9 5 8 0x12b5112c355eaec9132b728099280064b2278399a2656e5fd5d922586bccb24ba787465b
theorem b171:Impossible (0x20002000002000100200000880000000000000000,0x8020220262822820002080000000000000):=k 9 4 7 0x29e3c2bbf1f380464a033204e4bc1b43
theorem b172:Impossible (0x20000000002000100200000880000000000000000,0x2008020220262822820002080000000000000):=k 9 7 13 0x26c50a5487595aa8520f8a45d64c8e8169912eee77f4c5796fbf3058022a496b09b0ceb247bf745a14c86566b979ed92be7032dd9ac372dbc7910572195aa8110ba0728190f7a9a925db8d8b
theorem b173:Impossible (0x802000100200000880020000000000000,0x20000000020220262820820000000000000000000):=k 9 5 8 0x11285c6845cb74457ccb68508a47cb47921a58c7263
theorem b174:Impossible (0x20000000000802000100200000880000000000000000,0x20000000020220262820820000020000000000000):=k 9 5 9 0xb584a1384a931a20d2398ca3b5c32b0ebe4cf6f8c89b2f88a14d8cf698e867b6eb
theorem b175:Impossible (0x20000000000000802000100200000880000000000000000,0x20020000000020220262820820000020000000000000):=k 9 6 11 0x437fbdbee9bc109a250ba9341b7525e8db7c1354884e87a925527408b5cf822f4029aaf9ec101025c837d88087744b916784e6637cdef5f351b31e5c2459a24cac11709218d3
theorem b176:Impossible (0x802000100200000880000000000000000,0x20020020000000020220262820820000020000000000000):=k 9 6 10 0x17bd42f7bdaa644673da608f821a3177bdaaf23858a6437f990dfee4414660d396dfb7444a4e48297ccb6d8e102f80669137db7c1a0eecc78bb
theorem b177:Impossible (0x20000800000002000100200000880000000000000000,0x20000000820220262820820000000000000000000):=k 9 5 7 0x335c0cd2da84eebcc96de3e8053acb8c1f70a8933f177443
theorem b178:Impossible (0x800000002000100200000880000000020000000,0x20020000000820220262820820000000000000000000):=k 9 6 12 0x116ed052eab38a3086b9eab175850268ac5761d9b73754db3565e39205b15b03da65c3315bab51a053ce48e13390e48d08829e563947074106dd6e3
theorem b179:Impossible (0x20000000800000002000100200000880000000000000000,0x20020000000820220262820820000000000020000000):=k 9 6 12 0x159b0334c10d1a18427b4d06910d086d05172c0c8c70cc54b6ed60d00a723550a2a91704e319a62148795aab9ee8c273
theorem b180:Impossible (0x800000002000100200000880000000000000000,0x20020020000000820220262820820000000000020000000):=k 9 5 8 0xcc8d0289c84890dd38eaecdb9c296d0a6432b19ae3
theorem b181:Impossible (0x8002000100200000880000000000000000,0x20800000820220262820820000000000000000000):=k 9 5 8 0xe4d52b6d6ef669b44717b1068922d92f5fc824ca21d6d11c7853
theorem b182:Impossible (0x2000100200000880000000000000000,0x20800008820220262820820000000000000000000):=k 9 7 12 0x2272b90dadd96d22e4913f3ade8932886141cdd61362bc8334898add05049fd3b9d8ef5284790f7283bab73f3d02911c785305bd564431cdd6b4d173a243c1a01f9850546b852eb91a3c91005d1e2df6e0ef6a1722df996d11c58088877563
theorem b183:Impossible (0x2000120200080080000000000000000,0x220242820820800000000000000000):=k 9 6 13 0x1c9e4a335208440889e07a45a1a248b8488a429a01ea4ba103454488d49434609264bbda35aadf1ed6aa219400892eeb
theorem b184:Impossible (0x2000120200040080000000000000000,0x2202428208a0800000000000000000):=k 9 5 9 0x22f1c2bed2ad260afe087255b55026335da4dfc6e309a2156f8f8aeb
theorem b185:Impossible (0x2000120200000080000000000000000,0x2202428208e0800000000000000000):=k 9 7 10 0x14d5db952405f14e4288c7392da0058936533c96b9c28b4ceb21aa5c405281edaef9475cd78e978612d1267b66b04560052ea4beaecb79a14da27eaa8d371e674bc3096b11f24b6bab21e66f6cd07204e190c9fb6a34e48e332c6b
theorem b186:Impossible (0x22000100200000080800000000000000,0x220262820820800000000000000000):=k 9 7 12 0x16a53728c6f993b7169db91e6931da4ce9b5d9a13dac33eb8c33f4c9657e5a6deacaa2ed39465ab9e186fcd94102027426a06817a1d5ca606f8027431c1b0dc669807914ad70c872b31c237908e3f5527e683
theorem b187:Impossible (0x802000100202000080800000000000000,0x20220262820820800000000000000000):=k 9 4 6 0x729149504dbe0c687
theorem b188:Impossible (0x802000100200000080800000000000000,0x20220262822820800000000000000000):=k 9 7 11 0x38d2dd4485dcb82e59686f46309aec42fc016cd04df2d134598c86897a8502743d204cb5cca5e6243aeae6b922b41805e361b8ec68003d802d723087cb338532b9281b3c0281b0b3ccbb7e425b4148e4fc683
theorem b189:Impossible (0x800002000100202000080800000000000000,0x820220262820820800000000000000000):=k 9 4 6 0x206b006270ce49f043
theorem b190:Impossible (0x800002000100200080080800000000000000,0x820220262822820800000000000000000):=k 9 5 8 0xad2ec51896996fe98340fd5ac333d738488f525b2b93c82b678658bb7e3
theorem b191:Impossible (0x800002000100200000080800000000000000,0x8202202628228a0800000000000000000):=k 9 7 10 0x10a07e2f1756137131c861e0d1cc5745c267064735a3e4899a22d72624a2b19adeb44c3e3ab9a85f2f8b0a78bd113102d959579890ebab9a09a2310278215eb61b8d12f7c9f3cf3e6a7397c951643
theorem b192:Impossible (0x2000100200080080800000000000000,0x800820220262820820800000000000000000):=k 9 5 10 0x17265816b938bc8b770bf4e133d738592c66b15ed21d3c31f8e3380cf63
theorem b193:Impossible (0x2000180200000080800000000000000,0x8008202202628208a0800000000000000000):=k 9 5 11 0x394740246291388944a53ab5e70b7ce24ce8669965a4557397c6c3
theorem b194:Impossible (0x2000100200000080800000000000000,0x8008202202e28208a0800000000000000000):=k 9 6 10 0x1d516bb342e836443026ad6e5b2f1290c6394266679e7d8a23190fd7cfea762a50bad3acf9fe319af8a4a9318c29d678b140bc502e2f1d5e2cd68972e7cd27551693419e761bf3
theorem b195:Impossible (0x882000100200000080020000000000000,0x220262820820800800000000000000):=k 9 5 9 0x129fa0035625315d0e53a0b0d406c9fad9235a9392
theorem b196:Impossible (0x802000100200000080020000000000000,0x80220262820820800800000000000000):=k 9 6 11 0xc1a67d5aecd574e34c667269baf089a7c92b0637610ed214c336583469d5b8d5466d0464904d66669b19a6282964b40bf0ca6e50150754678385b449252683
theorem b197:Impossible (0x800022000100200000080020000000000000,0x800220262820820800800000000000000):=k 9 5 8 0x4728ce8709a6108e3f5a8b50986584937e6ea4394c508aeb
theorem b198:Impossible (0x10022000100200000080020000000000000,0x800800220262820820800800000000000000):=k 9 4 9 0x4ad426e680f1821328c7750b75a3
theorem b199:Impossible (0x22000100200000080020000000000000,0x810800220262820820800800000000000000):=k 9 7 10 0x36473a0860b6c9d9e66174640b77337d8847ee8bb5b845badc9da5fba0f4ed2137039bac72047576f943cd06993319a990418d1e0f329b5efa02cbacd76ae88b75b871074ca31f2b52efd1a93
theorem b200:Impossible (0x800082000100200000080020000000000000,0x820220262820820800800000000000000):=k 9 5 9 0x61a8a1c6b3da378b3844456b940c3aa4b09a6ba04714bc8d30a2214e2e46c96163
theorem b201:Impossible (0x800002000100280000080020000000000000,0x8a0220262820820800800000000000000):=k 9 4 6 0x9a137cb857a93c49fa6486bc7a9112763
theorem b202:Impossible (0x80000a000100200000080020000000000000,0x8a02202628a0820800800000000000000):=k 9 5 12 0x2a5ddf09e4a8c4b45988f2357ad148bc1ac74165e48b2328583b6c80463eaf8b
theorem b203:Impossible (0x800002008100200000080020000000000000,0x8a82202628a0820800800000000000000):=k 9 5 7 0x2681592e6ca6b41ba249d5a64539cd698c97ce18d86495e30cee39e24266902f834763
theorem b204:Impossible (0x800002000100200000080020000000000000,0x8a82282628a0820800800000000000000):=k 9 6 14 0x1168d74263116c93adeccd6044db8eb706f4235b9830f7888bbdb2f9fc840b3d9ce4cbac32b22f8bd746832dab931a29811bad8219c688c1004d968833bd68e0fb6985a0d116e3
theorem b205:Impossible (0x2000100200080080020000000000000,0x800820220262820820800800000000000000):=k 9 5 8 0x10a1433c6b2826d8da2dc3ccc6c9ccfb04346bca52e56a2e8ee8869d0c783
theorem b206:Impossible (0x2000100200008080020000000000000,0x8008202202628208a0800800000000000000):=k 9 5 10 0x199d0e48b48217ce0aed647df63b24998c299971e0d923b799bf4eeb
theorem b207:Impossible (0x2000100200000080020000000000000,0x8008202202628208a8800800000000000000):=k 9 7 15 0x32bf2b375900a10dd1ed49096a977239c19949c9276d1267b579f564b4ca2b2a66f9735cad46eb0a0cd1667b7018c5407152565a25cba2568fdee94bc0c3ec9820c9062f04939c1a95d763
theorem b208:Impossible (0x22000100300000080000800000000000,0x220262820820800820000000000000):=k 9 5 8 0x4ae4ccbf3199eda0abe4c8b25a74602ccd584165960fddc201c98dac472b78b
theorem b209:Impossible (0x22000100200000080000800000000000,0x220262920820800820000000000000):=k 9 7 12 0x356a1e6ab334e5d86d91ada639ed113592d21a0b2f4baac911f6a8f1a4544eb9ad36d9680968821a3c2dda9164bb60d870cf33042c5521889becb140b82da1e07ee9b6eb1cbf7bae043b18ad61e66e8b7f8c41893
theorem b210:Impossible (0x20002000100204000080000800000000000,0x20220262820820800820000000000000):=k 9 5 9 0x56a90556b80c86b0e3f140b32c54b729054eb92c55bb8af0f2bccd8c9fb9cda45b24c6b
theorem b211:Impossible (0x20002000100200000080000800000000000,0x20220262824820800820000000000000):=k 9 7 11 0x16733241bd0033b6a2e0eb2e4ce9879915ac399a75a09acf68092c521159a8d765e9365b1b547e64ea6bc1bb435d926d41a6de225ca52d12358361c3344cde649b5864b9483eda199263590d3dbb590b1893
theorem b212:Impossible (0x20000000000002000100200000080000800000000000,0x20020220262820820800820000000000000):=k 9 5 8 0x66e31f2cb1543ba166c9b134e1428d4c968d02843
theorem b213:Impossible (0x2000100200000080000800020000000,0x20000000020020220262820820800820000000000000):=k 9 6 11 0x336e8449b509b920d22fa783466daee0a283462c86d90948b6a1091a262a4b175f3bc9a916d43184da0606963
theorem b214:Impossible (0x2000100200000080000800000000000,0x20000000020020220262820820800820000020000000):=k 9 6 9 0x6cdc616d9a619d2e437ab21c16ad8241baa06a62b044ffce6cd6a20f66913524982ecc69d06ba90d5d691793c641113251a52e606804c26dd78bb
theorem b215:Impossible (0x2000100200080080000000000000000,0x220262820820800820800000000000):=k 9 5 7 0x33d32ed17246ce56978609319f0d86e699a1d61265bb
theorem b216:Impossible (0x2000180200000080000000000000000,0x2202628208a0800820800000000000):=k 9 5 7 0xf3c114498cd935dcab32687ecc92354cc33d4abe5a13
theorem b217:Impossible (0x2000100200000080000000000000000,0x2202e28208a0800820800000000000):=k 9 6 13 0x3b692e92630ceab7cfb16435d4598629364c9629a1a298eeb09b42ef99a5c3e495d18c86490701f1490988d41a24e46c96512795be680975af5696699fb1536484e19bf3
theorem b218:Impossible (0x2000100300800040000000000000000,0x220242000020080000000000000000):=k 9 6 11 0x8944c33920d30d44ab7c5e4a2607c28ee25ef51684cf52b4c2cb3b444e72425ead066e56b533483e5dd2cdd12b89cf8b49b1cba0a2a5a673f1d0d1bd10ac97bd4d6039c4e74b569f8ecb
theorem b219:Impossible (0x2001100300800000000000000000000,0x2202420000200c0000000000000000):=k 9 5 8 0x5b44408c0d32196caccad39cc1c2c9007e3
theorem b220:Impossible (0x6000100300800000000000000000000,0x2212420000200c0000000000000000):=k 9 6 9 0x1595502cca1b8d70db3b2e51920d79d25868b046596435e9fb92f900318234e06a2579ed18193c4c87bfd4c9a242b11fae573e60d2af0a87e3
theorem b221:Impossible (0x202000100300800000000000000000000,0x42212420000200c0000000000000000):=k 9 5 8 0x2ad5e308bd1220c8978b21a559cfc68a93619af2975847dd78ec64b6cb
theorem b222:Impossible (0x10002000100300800000000000000000000,0x2042212420000200c0000000000000000):=k 9 4 6 0xc93a650801837141d855a4db45861a6ccb
theorem b223:Impossible (0x2000100300800000800000000000000,0x102042212420000200c0000000000000000):=k 9 6 9 0x1c376807c379270d5e60b506c2151020194c102c2d92eb4ab08e53e4bc02c070ca6cedf2118005b0bb4c0b667e3
theorem b224:Impossible (0x2000100300800000000000000000000,0x102042212420000200c0800000000000000):=k 9 6 11 0x5644eb404c6cb9f33ac8b4cb64f83201a2ce4fbad008668a0de89ae7c605c4d92204660f90264c1924b9b2eaa5b24f188e73888d1f3c30cb66669b
theorem b225:Impossible (0x8000082000100300008000000000000000000,0x220242000820080000000000000000):=k 9 5 9 0x99a1900dc8e74b03e109d2a35ac9331f5baf1dd639e5355106a748cf8b0b
theorem b226:Impossible (0x8000002000100300009000000000000000000,0x80220242000820080000000000000000):=k 9 4 6 0x226c52932966ead81fd016b3728550bf59d3
theorem b227:Impossible (0x8000002000100300008000004000000000000,0x80220242000821080000000000000000):=k 9 6 8 0x1b259f164e15c48dd5db931b38ce899cd80f5f4ac3a6534830ad9ae8a1ae6758ad5279f2bad3
theorem b228:Impossible (0x8000008000002000100300008000000000000000000,0x80220242000821080004000000000000):=k 9 6 13 0x5e46bdb1f3f5bd292d12d01c77b48043ad3867b6d2010473e10329ae43219546ae5ed1221ec590335da75d866306d729c4d3a566e3
theorem b229:Impossible (0x8000002000100300008000000000000000000,0x8000000000080220242000821080004000000000000):=k 9 7 11 0x12c777a8184a7d0d1a64b4eb24f85271358a170b5662e283c640e17ebc526f8ae4d5344e399ed82312b0f695e61128381e2fd64b4c8969900e398e6edb689ae6d0cbc29d7ca61c2850cb44c274c1986673e35267b4e907255200d19f33
theorem b230:Impossible (0x20002800100300008000000000000000000,0x8000000220242000820080000000000000000):=k 9 6 12 0xb335148dccbdad73db873599dd7b5accb7d9ab77be6235db0dd046d32c4e04461d3028c96e00143e500b5e886b64c18ace863
theorem b231:Impossible (0x20002000100300008000000000000000000,0x8000000a20242000820080000000000000000):=k 9 7 11 0xaca3729aa4b270a14cbe928cce82cd33c2e82829898be893595a91b26029a5fa852c33512674c4739e3b93019c2925934c49e3355ba908ce992d89a527e3a4dde8df542fba11de51b9905375a2729b87619918f8b
theorem b232:Impossible (0x82800100300008000000000000000000,0x8020000220242000820080000000000000000):=k 9 5 8 0x2931464274680111996d3a7aba009942ae18325b6b14118a68603
theorem b233:Impossible (0x82000100300008000000000000000000,0x8020000a20242000820080000000000000000):=k 9 6 14 0xa57af6cc13b614f98d2e762b7006549fa699a318340ad8bafec52a95b86bd334491168560a974612de2f29f0c56b0d2ad13a712318baccd09d1b92f17c3c2e9313719f816717d6eb45903
theorem b234:Impossible (0x2000000002800100300008000000000000000000,0x8020080220242000820080000000000000000):=k 9 5 9 0x2ad6409596216634df2a592d81b2d9bd86a0cc6c99a32406b94d4609aad0c7c3
theorem b235:Impossible (0x2000000002000100300008000000000000000000,0x8020080a20242000820080000000000000000):=k 9 6 10 0x215c052142904f15573cc0b319a8ce2c2becde4c61456619b25a2033e1749c458200fe231a229e2c29f0c7681383e6a36aa34302cd5428620984da08cb2703
theorem b236:Impossible (0x2000100300008000000800000000000,0x2008020080220242000820080000000000000000):=k 9 6 10 0x1eda1b50155482bb5c666b07720a7029a63166b361277a00af6829c046b34cfc2d429f16fb5c8d5465b786791a450c28c5400ad3e1e2ece699f15465b4c8a1cb754075c3bbdc73
theorem b237:Impossible (0x200000000000002000100300008000000000000000000,0x2008020080220242000820080000800000000000):=k 9 6 11 0x29569c032158b719a15e3e2148b380d7500a3364cdf435a8e7d9d1c026d01a16d62cb6b97ab78615dab8e942a07ab5952a194d73f80d38e637b
theorem b238:Impossible (0x2000100300008000000000000000000,0x200002008020080220242000820080000800000000000):=k 9 5 8 0xb37839d66fd18d6685349a15dafd6d0502bc7d9040835f87a09547ca743231c73
theorem b239:Impossible (0x2000100300080400800000000000000,0x220242000828080000000000000000):=k 9 6 10 0x85521974bbe5bb4648bbbe5a91b6ad29019cf309a697a08d49ace56f10a72b3a6010c3e5607433a90bbbe433dd3ae60851574cb2b0aba058fef86837c229de27c9af3
theorem b240:Impossible (0x2000100300080000800000000000000,0x220242000828480000000000000000):=k 9 6 11 0x8986f5ca240dcbe8ba2579996c2685437a2186f219b979d1799d6d15201ceb1ed1074c1689c0bb9a61a78cb5cd19e9332e9974a9790c0aeb924c329a8c71a079d046ca74ae67b4d223b1a325893
theorem b241:Impossible (0xa000100300080000000000000000000,0x220242000828080800000000000000):=k 9 6 13 0x4b4436d822258f82156e35984503b1a7c0bdeb2501859d70b715ebd5accee9168825a238a79fac93d6457594ff6af2e8ab4789d9a3c5e30be1ae4401cc94b
theorem b242:Impossible (0x802000100300080000000000000000000,0x8220242000828080800000000000000):=k 9 7 12 0x16b80e69933e44d167292283c73c3019d11bd8d1c9901d2795833368804ccbe56db249e1500fc6a4c95191c5660525250d1369b4ab33a60a9392fb694e23fe696e60ecdc6c93a1ac309435d9bd27329aa7927c60f812402939e663
theorem b243:Impossible (0x2000108300080000000000000000000,0x808220242000828080800000000000000):=k 9 5 8 0x12f8820a700561340785a56629c0ede18e16beb7a
theorem b244:Impossible (0x80002000100300080000000000000000000,0x80822024a000828080800000000000000):=k 9 6 11 0x963b9242b2a47ebc6b985aed2ac28e1d66913d052cd385adea3300610d46725c34499224ab21bc381abccbc190cfaf0949d24c2b3
theorem b245:Impossible (0x8000002000100300080000000000000000000,0x8080822024a000828080800000000000000):=k 9 7 11 0x1968a5f998ba0415a32f285249066b4dc31c7329a2328c297fac53ca032bc38d76dd637d31e170b95feb08e949ebbdb8575d12bcc4f53578a4d18734198575d2c0dc419c93e998f870b5dcf698f1ab3
theorem b246:Impossible (0x2000100300080000000000000000000,0x808080822024a000828080800000000000000):=k 9 7 10 0xc50bd58558b1c2afa7664370b95a63d6ebd531751cc53c0c5dff5c0df0fc317585e224bbd59ccd7afe9daab2d5447325a214975bf026a338ee4b3709438dd7942b7a565d76aa4465a89deb511cee9eb3
theorem b247:Impossible (0x2008100302000000000000000000000,0x2202420008a8080000000000000000):=k 9 5 8 0x133486f6d1bc45f5053c34655a642beda57856b3
theorem b248:Impossible (0x2000100b02000000000000000000000,0x2282420008a8080000000000000000):=k 9 6 10 0x295486874c7924a94b80d112211875e8e16a70aa074be35992f4afe1b5c3ae17089de18b4ec1270b75827a15cf1933
theorem b249:Impossible (0x2000100302000000000000000000000,0x2282428008a8080000000000000000):=k 9 6 10 0x266c2e11d89de02d093a5a0c49b24e969d6d6bc7a9d0290124cbd68d2bcc8bb523d06e8f597596d76eaa8cc26534c50e546645dd40cab
theorem b250:Impossible (0x2000100300200000000000000000000,0x2202420028a8080000000000000000):=k 9 7 11 0x16981f5895af599a266fcf531cd1862f3538cd0e4d136a2372e24a5ae5d69c568b6898cd03d13a71c25e2ceb457807e0b9ba5e8824d822c1c9d9615e0da2e23d0be07d472c6d109f675a2d8e5779acab
theorem b251:Impossible (0x2000100b00002000000000000000000,0x220242002aa8080000000000000000):=k 9 5 8 0x286883ae8c56b48906137f1d90ad44b0c568ad8e7c48cc5688e6b
theorem b252:Impossible (0x2000108300002000000000000000000,0x220242802aa8080000000000000000):=k 9 5 8 0x1975c82444eba9246492be6b0a2b249d7f3c06b992d16c70cb
theorem b253:Impossible (0x2000100300002000000000000000000,0x22024a802aa8080000000000000000):=k 9 7 10 0x96e26434c8b12ddeab4327e4642029e3251452084429c465dd7b3441161f7348828b4f06eb78044b9321014cab19a44ece0681f95e7a397f56c099b8d13d4d668222501031cc029b94c2cb59b8e06a33abc982d099c73
theorem b254:Impossible (0x2000100320000000000000000000000,0x220242002aaa080000000000000000):=k 9 6 10 0x110074739375e36649b2c2e770a78cabcc8cde5ce65594d3af8cd2bc99e371ecd3ac57f9fb695f95fd4d6c361b99927ee9cf958fe72aecb
theorem b255:Impossible (0x2000100300010800000000000000000,0x220242022aaa080000000000000000):=k 9 3 6 0x2cdc0c7924672af3
theorem b256:Impossible (0x2000100310000800000000000000000,0x220242022aba080000000000000000):=k 9 5 9 0x7263855abbf8e53ad97957606e0ceb392ebc70362939b0d2689e2bc093
theorem b257:Impossible (0x2000100301000800000000000000000,0x220242032aba080000000000000000):=k 9 6 11 0x2240f493a64a05aad33880bc86b96ab4c985156bf207a9d2005302d13d5f410dd670b030a67385acc04e99c11d8cd9ee44334ebe7199f3385b645a1d3389ccf214badc7e3
theorem b258:Impossible (0x2000100300000800000000000000000,0x220242033aba080000000000000000):=k 9 5 9 0x40d4e39e89035c9e3d9b1c4e24d8ad66b9066b8c86b9570c814e2fb690d1a6e4c19cfc6c3
theorem b259:Impossible (0x2000100300000000000000000000000,0x220242022aaa880000000000000000):=k 9 5 9 0x5cd61ac7bdbe7ea27169e5b8f15631faacb6bbdbe763f516758f35933
theorem b260:Impossible (0x20002050100200008000000000000000000,0x220242100020080000000000000000):=k 9 6 11 0xbcd158c2d2b3c86d9e9c3ab1ae441a17e9f5daec23e2eb9ad53e4d2e8465966efeaef2879ab23afcc32ef25d96526c562cd26c3
theorem b261:Impossible (0x21002010100200008000000000000000000,0x260242100020080000000000000000):=k 9 5 9 0x1aac332c0cf1e70ac7ec980a32e15c8eb7aae4c4789f0e413b5753d364d977a1f3
theorem b262:Impossible (0x2000a010100200008000000000000000000,0x1000260242100020080000000000000000):=k 9 6 10 0x1db9539a26bd079b25aacbbd14e3b6eba208d172e6a276ab26c3c4e2588b865bbabcad513bcad30ccb
theorem b263:Impossible (0x20042010100200008000000000000000000,0x1008260242100020080000000000000000):=k 9 6 10 0xea4bb5d8dc2baff38577ed10ee920a6575eb329b443e58da1e66bca4cccfb559c2bac326415a8f94cfb4c9ca69615d724c869815b658ad8ae18b4c3
theorem b264:Impossible (0x20002010100200008000000000000000000,0x1048260242100020080000000000000000):=k 9 5 9 0xf93219e5372bf2d5f54e675af4c03cca694d1e6047cb55938ce0d86f930ecd30c199663
theorem b265:Impossible (0xa2010100200008000000000000000000,0x20000220242100020080000000000000000):=k 9 4 5 0x2963fc93b408f943949f28233
theorem b266:Impossible (0x82810100200008000000000000000000,0x20020220242100020080000000000000000):=k 9 3 3 0x55bda0a15a33
theorem b267:Impossible (0x82010100200008000000000000000000,0x20020a20242100020080000000000000000):=k 9 7 12 0x335db9549c66950b3148d0fbe0460160d0a68f4b55318bd29d5b869ceda67a11ce63346be8ce6963b408ca8e534298846616c5967966b25a85de6d865857ca7c0a0cd63e408e18bccbf215c8467c3
theorem b268:Impossible (0x800002010100200008000000800000000000,0x20080220242100020080000000000000000):=k 9 5 8 0x1f9208c11e90231cc8b280c9facd6638632f432edbea88cc29053
theorem b269:Impossible (0x2810100200008000000800000000000,0x820080220242100020080000000000000000):=k 9 5 8 0xc97dafb48b6ae8e4a65c08f972c6986706535067ab1db8228658658663
theorem b270:Impossible (0x2010100200008000000800000000000,0x820080a20242100020080000000000000000):=k 9 6 10 0x19dbdd5699c31850c6d13a8156ecce14d2cb6a90676bc2cb280ceaccd54e845572ca6d9e2b66b3231ea8530aca699650d58f5ccc9443925f9d26b253385643eb
theorem b271:Impossible (0x8000002010100200008000000000000000000,0x20080220242100020080000800000000000):=k 9 7 12 0x768cdcac5215ed98cd62f325b54912830a785bad7a5b710a4637284331c30c990b8c32f75ac599feb8515ca6945674a6360bab1cb9a32d623196d0afc3d2df26494e0cc699635e3264c0c6eb77bb5fd54346473
theorem b272:Impossible (0x2010100200008000000002000000000,0x8020080220242100020080000800000000000):=k 9 6 12 0x189d2566de42c6b5067aba3a33b234e39aa857f946fc365bd9c2f499519c30a0a7d94210ec856ca658372b0a63e93a5ab0c6140c85050cfc374d1c94cb8d30c9918e39b33
theorem b273:Impossible (0x2010100200008000000000000000000,0x8020080220242100020080000802000000000):=k 9 6 12 0x265c9542becc53451d19d91a71cf820d20144b636a8ed8a44a65e6869c7384fa70314102b4ba4ab325c00b4e9c7331d24cfc3fc8542a970c29b33
theorem b274:Impossible (0xa014100200000000000000000000000,0x220242100028080000000000000000):=k 9 7 15 0x854396d902dcc3adf61882165b2f234d8bf5b6e238655a36c44c42a0f864cf72647a681da5c324163405a65a2d992b0167a5da8d1c69d74ba5a0c2c9504dfe415c4d85d3d4ec9ee4e9a1e669d10deb
theorem b275:Impossible (0x202014100200000000000000000000000,0x8220242100028080000000000000000):=k 9 5 8 0x2561bc7232689498e1b065c940986459a969473
theorem b276:Impossible (0x42014100200000000000000000000000,0x208220242100028080000000000000000):=k 9 5 8 0x306a96894ca478c346634bfca0d3da4c7c086ab5c8a7f3c2b
theorem b277:Impossible (0x2014100200000000000000000000000,0x248220242100028080000000000000000):=k 9 6 11 0x31f3e6985152b6d7afa60b4cbc981160b7ca26e7149864cc7384d1a0f95c857f9d051056b9324a479e324e269f1af8af15cf132f44c3d2c3257f9f4a678adf2d062b50bd2fcd1643
theorem b278:Impossible (0x2010100a20000000000000000000000,0x224242100028080000000000000000):=k 9 6 11 0xa7079d01a9d197037c69104d7137695c9a2033fc217a98658d322afcb94f962547423b2f168e6a65e021be73211af3
theorem b279:Impossible (0x22010100220000000000000000000000,0x224242900028080000000000000000):=k 9 5 9 0xd6ef35a5b49d73b48b54d53ea7f4b4eb3b4d7096e01135c4da2d9264c99bf3
theorem b280:Impossible (0x2010110220000000000000000000000,0x20224242900028080000000000000000):=k 9 5 7 0x29496f0d5518557582d3ae8e0d194be47465ed64a4374b9da55853
theorem b281:Impossible (0x2010100260000000000000000000000,0x20224252900028080000000000000000):=k 9 6 8 0xa92aa5baf14af0a78b8a55e598d42f6b99b134ab26ee025cc34d37e35e697097bf85a7464b680863eeb8491eec7aba0a683
theorem b282:Impossible (0x2010100220000000000000000000000,0x20224252940028080000000000000000):=k 9 7 11 0xb5b4b1c99a4d3a921336bcc8507214bacab19aaa1430dc90d32340ab75ce59213179e965b478bdd368130c769934dbd4c28659dbf87e500534662cfd2f4b5118668919e0c546f836b4519b414f97cf648cd2d14620d0b
theorem b283:Impossible (0x12010100a00000000000000000000000,0x224242120028080000000000000000):=k 9 4 7 0x1dbdcc004d4a5a221f8a0e8b1d2ccb
theorem b284:Impossible (0x32010100200000000000000000000000,0x224242920028080000000000000000):=k 9 4 7 0x948f73498c7eaa532df99abf0948743
theorem b285:Impossible (0x12010100200000000000000000000000,0x20224242920028080000000000000000):=k 9 7 10 0x26d05ba7b0ed639caf5e721167cac75e69f23f1f28f7a01990638ef42342ed5f9198e6c7a16911d8c76db0d4768572af86aa57bad33a17d51cfd4c2ae73a24a5a8e459c83014f4b19a87f57299f4b7accb
theorem b286:Impossible (0x2050100200000100000000000000000,0x10224242120028080000000000000000):=k 9 6 11 0x54864283ce955923868a2bd4a1740e575a98e7a92aec7f34ef43d57152eeac62b6c6b53418ad3bd04d6194163cb0af53748e54d0ad7217a0d1fa6ebfae18be06d8c2b4b
theorem b287:Impossible (0x42010100200000100000000000000000,0x10264242120028080000000000000000):=k 9 6 10 0x1566f72ed4c0769aaa74b31ced2bd5855dd2e47e3b5152ad9617acc99cd2ec62bc212ad5855d5e30d2e2bb9a8056d14d10feb1da75953610156c083364e4c2b
theorem b288:Impossible (0x1002010100200000100000000000000000,0x50264242120028080000000000000000):=k 9 5 9 0x70d05af4dc8d7baf935786005c6508c4777ac4f887b49f2c6158e487d6bb455eb91b53
theorem b289:Impossible (0x2010100200000100000000000000000,0x1050264242120028080000000000000000):=k 9 6 11 0x636109abb5011ab57026a726e974f735e7e95db6079aedee6fdff319c181148c60b74f1a614618a7cec31b1f5a41402fcb5db63c3a8add2dabe561993
theorem b290:Impossible (0x2000002010100200800000000000000000000,0x10224242120028180000000000000000):=k 9 7 10 0x40db10350a49b2d137215772b92f759e32d64994df3eb84cfc6ea04bdcb699fd4c0ab81b6596409c9bac937664a05834ab5cd8ae2142bdf0432e49b9086bd79e5989ba67d7321b25c990ba3da25df8d72ca55ff3b937561e2d4ae765a73
theorem b291:Impossible (0x2000002010100a00000000000000000000000,0x10224242120828180000000000000000):=k 9 6 9 0x9699277f3c166bb2b1ae4da0ad7668ed7ae2f10bb23ac94efa25ed0528dded4e7e329a21dbd9745ea4a8eac97963
theorem b292:Impossible (0x2000002010100200000000000000000000000,0x10224242920828180000000000000000):=k 9 6 10 0xb6a1253a35daaa218b22e7688b9ed6e62e0814ef6fd02cd4928899a660833787f455bf3553057acd3be48b37e97251b5daeccabe664b4c9d804c966b21e28dc9bab0950a08ac2af6b
theorem b293:Impossible (0x100000002010100200000000000800000000000,0x2000010224242120028180000000000000000):=k 9 7 12 0x2185ab86c9a9a6dc0e41eec2f28cc4216e93208b4f54d233ccbf3498763948a4f88cc528df5267da3e6c38ade69542fdc99a247a0c3364d443fad1bc9d7439d4d7e9c07472e6415a23b2c2b
theorem b294:Impossible (0x100000002010100200000002000000000000000,0x2000010224242120028180000800000000000):=k 9 6 10 0x3374b52b932696e9ae66325a3411ca20c61442c66ed0cd2ad36b1fcad264f3a33d2e2ba521b3cd2deac62b4c98f976354f3e5d21fe5348ced36788c2b
theorem b295:Impossible (0x100000002010100200000000000000000000000,0x2000010224242120028182000800000000000):=k 9 6 9 0xadf0ebc329ea7951843fae16a2a50f61348ce39ab31451885f2a322b15fae86dd58cab21a8dc421f644b4ef9afc82b
theorem b296:Impossible (0x8000000002010100200000002000000000000000,0x102000010224242120028180000000000000000):=k 9 6 9 0x1435f88015ef0af594940fc3531933555017e6dba31e8c53047cb60edb63b0ab6db80cf1cd59b58edb60542f0e92f5853
theorem b297:Impossible (0x2010100200000002000000000000000,0x8102000010224242120028180000000000000000):=k 9 6 10 0x52a08eefca1a15acd0aca6b384dd2d28deebc73b4b1efcc99f247b99086a3321ac54321bc04634d2e131c753272ff2acbaf6bfcda95667daf9f4f8ac33e415853
theorem b298:Impossible (0x2010100200000000000000000000000,0x102000010224242120028182000000000000000):=k 9 6 11 0x33519e946e340a0f325aa7db0c96946e643e715e2be50f8e7c328636086974336d99566590d7e6d58c5686cd3159ef745598e52a44ddfbfd60be54b65cd6a99118143ac96d8c2b
theorem b299:Impossible (0x82000500200001000000000000000000,0x230242100020080000000000000000):=k 9 6 12 0x176c9546f0aad4ed55845dabd2b046bb50196b37143e5344ef0ad548ab2d4c4156c3a51aeac926aacf296b03e8abf2c97c23240ce1e383c5c9b0ddaf0c80acf4b
theorem b300:Impossible (0x82400100220001000000000000000000,0x230642100020080000000000000000):=k 9 5 7 0x18bb53479b65a59562853ce8a1683accd7acf8c58206b
theorem b301:Impossible (0x82400100200001000000000000000000,0x230642120020080000000000000000):=k 9 7 12 0x6a4068d729c28484057183093d48435c734da8527c0c550028d7f58a84d41ab315504414902b63698cd4e6390a38c14291cfa1ae0156398bec3aed3d0eb6c76f23800b6019baf81af4b
theorem b302:Impossible (0x82000100600001000000000000000000,0x630642100020080000000000000000):=k 9 6 9 0x6bf78e740510f85a670be8ab71b87e506fb5c2b03500abce6bb5ea02937cbd096d9e0248b78a11a28b272dc22c094701c73
theorem b303:Impossible (0x82000110200001000000000000000000,0x630642500020080000000000000000):=k 9 5 7 0x46d03fe5e9f90b9e3988e14460ef2fc4a1f3
theorem b304:Impossible (0x82000100200011000000000000000000,0x630652500020080000000000000000):=k 9 5 8 0x4da7c15ad411d279bd70f6a2a4b26042e78f067b5c989d3fc68b5319a77f5603
theorem b305:Impossible (0x82000100200001400000000000000000,0x630652500030080000000000000000):=k 9 5 10 0x4cfd3281443e1fa48fe406a4f9673cdc468346ba2d0c4030071cf1214348ba5e73
theorem b306:Impossible (0x82000100200001000000000000000000,0x630652500030480000000000000000):=k 9 7 11 0x206a175ed409a65a6d553e196bb429861cb99d6f13d4b9ea3adf27cd21ed1192891c939119a6e86f9082eda0d72204bf558c92e481a8345411dcab48eb64301d8d33d1126134429308f6a1f39a5b5375ead8513
theorem b307:Impossible (0x8000002000500200801000000000000000000,0x80230242100020080000000000000000):=k 9 6 10 0x3cbd33217199ce1d2d9f29e6ad22b1a455af34f1e0f11a727eb4432cb48be96e578ed7283593389b65e102b3
theorem b308:Impossible (0x8000002000500200001800000000000000000,0x80230242100820080000000000000000):=k 9 5 9 0x218676d11a6dab3aca9a260c5596bb406cd11e5959920f9783f78163
theorem b309:Impossible (0x8000002000500200001000000000000000000,0x80230242100820880000000000000000):=k 9 7 13 0x1994da836ced653c76f0a225064ccd72b8deb9ca01d0e14df8e386f34a6e1dc8d467a01441a250e4cef6d83229b95d0635c0cd3a20327c89ba07e66b87721336b45286540ce35fd68a8d041ab3
theorem b310:Impossible (0x8000002004100202001000000000000000000,0x80230642100020080000000000000000):=k 9 5 9 0x17b493441acb6802ad030dc78f1cca635d49a594d2be0743792a3ebe13b729a5bf3
theorem b311:Impossible (0x8000002004100200001000000000000000000,0x80230642102020080000000000000000):=k 9 6 10 0x724af43f0984234081339d13fcea9d6d84344e2bc4d10d6930f1e26886af6ad289d7e151156d594d71b8933d2c7b9cf334803a1567b413a03332a265358683
theorem b312:Impossible (0x8000002400180200001000000000000000000,0x80234642100020080000000000000000):=k 9 5 6 0x28d1abdeecd16390329a2ab3358e4100f00ab
theorem b313:Impossible (0x8000002400101200001000000000000000000,0x802346c2100020080000000000000000):=k 9 5 9 0x2069375626d2ee85a1e13015835966c696e35524cf488614
theorem b314:Impossible (0x8000002400100200001000000000000000000,0x802346c3100020080000000000000000):=k 9 7 11 0x11a4775daacdac29d95db60ab46398cd427b4d76ede1491dadee4247bb30b9d2cd2ce85e22869d2df3d2a16a4cd429c0c76c1de802973cb10d3b4fd0f78120c62176bd28ed301585414c6b
theorem b315:Impossible (0x8000002100100200001000000000000000000,0x80634642100020080000000000000000):=k 9 5 9 0x1c94390b1b658360492c80fab2cfd166b9b53155bccb4dac22b
theorem b316:Impossible (0x8000002002100200001000000000000000000,0x80734642100020080000000000000000):=k 9 7 10 0x4260e8a4c7ad166985dac0d2e32ddccf1ccf384d7d0d027197be3803a1d0d025ab25eb8e00d6bd5c3e56cad5275470f5eaadedc711cc47e34a73aa07bdd99ae5374f88a2663509b059618d6970e1783
theorem b317:Impossible (0x8000002001100200001000000000000000000,0x80736642100020080000000000000000):=k 9 6 10 0x165ebe347c6d98b1abc4144988da9f9f3d1e8b67d87ac4983153ab210e5ff3e361be2cf6a74b61ab7512603
theorem b318:Impossible (0x8000002800110200001000000000000000000,0x80737642100020080000000000000000):=k 9 4 6 0x4ad45a24bd60ff25dfb25a0188
theorem b319:Impossible (0x8000002800100200001000000000000000000,0x80737652100020080000000000000000):=k 9 7 10 0x8caed1e5930217095a91906591abb66e9b4996b5a2b9db84b616b11c24c426d2d7d918c7964dd6a99d60d1592b583201e4af89a35b574ba43565aa469c7197e088cd0ecbcada144d06d91a266d1d603
theorem b320:Impossible (0x8000002000100200001000000000000000000,0x80f37642100020080000000000000000):=k 9 6 9 0x72db396d8c5f2e963b40f82d985bab8d2c62899c2e53c2e1aaee7076cc4a1ec9a80714f5c25af34a130b860791bb9a1ce58f019a893dcbd783c488feb
theorem b321:Impossible (0x2000a400100200001000000000000000000,0x8000080230242100020080000000000000000):=k 9 5 7 0x18e94290d7397f809a5c42c57c0d6835c9371a054182e16e3
theorem b322:Impossible (0x2000a000100200001000000000000000000,0x8000080630242100020080000000000000000):=k 9 7 12 0x156d95963d1046e974994567cf66e90cbabca48c34e82f26517a9b5263916f90b4f4b44f2e019e36a7920c0b35b2417901f596a694dc69df8589f20ae26a70168bbcf91d6e31a89b79f1f920f2b
theorem b323:Impossible (0x20002008100200801000000000000000000,0x8000088230242100020080000000000000000):=k 9 3 6 0xab62f9c90ecbc20
theorem b324:Impossible (0x20002008100200001000000000000000000,0x8000088230242100820080000000000000000):=k 9 7 14 0xe3428d70b35fa78989be00babbcb0fcb168b8706d46d97c6f3b6171066be2898e7364f9d53e4fc8eb8af66937cf9dd103c01d68d138aba64cf1426b5e4df0b2ccd344c96a64683d1d66cb1275a0dac924df680c710368f76643
theorem b325:Impossible (0x20002000108200001000000000000000000,0x8000088238242100020080000000000000000):=k 9 6 10 0x1a99e59ead8350145239d38d58af071cf9448d4ea5278a81c367c7342c9d46669b67c764d56b8f2e32d9a19920b15a74d4c0b
theorem b326:Impossible (0x20002000100280001000000000000000000,0x800008823824a100020080000000000000000):=k 9 6 12 0x7059cb91dd16c3a4050d49d0d11a6d7ae85f47092eb274a1816908351dd463fd92e8268b41a29ffd1595b502d269caac927a5b27c9d3e0a74f1076368b26663
theorem b327:Impossible (0x20002000180200001000000000000000000,0x800008823824a180020080000000000000000):=k 9 6 10 0x5c8119d967989ea67b4166ba8d090cd306a0cc64cd8b5ca1613026f54d955549e2505118e078d917352157b4cb7d451d106b
theorem b328:Impossible (0x20002800100200001000000000000000000,0x80000882382ca180020080000000000000000):=k 9 6 10 0xa4c0dcc04393355ab40cd2f94e9672e0d75974d13456bf058ff2c32e50e26d8526699afa78499ce74b55065106b11f2ba7021cc86b9cad696a3
theorem b329:Impossible (0x20002000100a00001000000000000000000,0x8000088a382ca180020080000000000000000):=k 9 6 9 0xf4b50cf25f91afcd64998d3168a6345d188d52809bf67818d2c26d0d1a6d92310302eb2c7e81a5124794398f2b
theorem b330:Impossible (0x20002000100200801000000000000000000,0x8000088a382ca980020080000000000000000):=k 9 6 8 0x392d493f5223755268aeae5f09cd9e69a0d1bcdb08207881f89b2ec26dd4f802e7274d0663
theorem b331:Impossible (0x20002000100200001000000000000000000,0x8000088a382ca980820080000000000000000):=k 9 6 10 0x1888167932df2f66537a91367274ef39cc99b16534b9191da84cebc974206535971274e4ba1a3c68960a6a0ef225b2c997d5264f370ba2760799ad88266775a0a429a2de0925c0c6b
theorem b332:Impossible (0x1002000100200001000200000000000000,0x8020080230242100020080000000000000000):=k 9 6 12 0x15963f32c414d015ee4c8041624d862d18c5547195bc19a38e66923f2d8c0a2b4b4c81eacdb2c7aad71b5fd7b9f3fa62b5a3da04d36f8d5be1878f97d561d74b5601703
theorem b333:Impossible (0x2000001002800100200001000000000000000000,0x8020080230242100020080200000000000000):=k 9 5 8 0x86885c6c8135a85bdaa3a2306ac95a8d423f2c38aec6f8ea2eec5b403
theorem b334:Impossible (0x2000001002000100200001000000000000000000,0x8020080a30242100020080200000000000000):=k 9 7 13 0x22d11aa29038202a61f904f158e07e71958f0a20f11ac2b250af0878a21a5d658f1adad2c2e15c0500f567b974a934a32d6a7e7ce6ad4f1f2e471925f07ccb9d65abbd30201703
theorem b335:Impossible (0x1002000500200001000000800000000000,0x2008020080230242100020080200000000000000):=k 9 5 7 0x1ca34351a0af4866ab359bb78d7d78b8cfccd3356a703
theorem b336:Impossible (0x1002000100200001000000800000000000,0x2008020080230642100020080200000000000000):=k 9 6 11 0x127af6a19424a5cceb68d1344f90e0d6ba1b67a1a832025e163b996d4ea01fa7d365be4c771e63456608add60ea415fbdf99280b0351931a2c01668358f0271cdab
theorem b337:Impossible (0x800000001002000100200001000000000000000000,0x2008020080230242100020080200800000000000):=k 9 6 10 0x4a49252e675b4689c670291b20c520132e78fd383449835af06e24a9f9c36239b57436050d4e6e30a2b758a2bcf3b5f5e2c2c200adb2148159bac1e180cd2c0b
theorem b338:Impossible (0x200000000001002000100200001000000000008000000,0x802008020080230242100020080200800000000000):=k 9 6 10 0xfcab1cf59ae7c4bf32da07c5056c5c264e14e7685ec5a3159af592055e207f9e41c6150374e001150c84d51c60c4cad6f981c73
theorem b339:Impossible (0x200000000001002000100200001000000000000000000,0x802008020080230242100020080200800008000000):=k 9 6 11 0x36608335f9a5b670b2dae7f2509853432b16158cd20acfe995a883881d6633a7826af93e0cb8b006d9027aab5c73
theorem b340:Impossible (0x1002000100200001000000000000000000,0x200802008020080230242100020080200800000000000):=k 9 6 11 0x3648411b3858cd84bf3d2e26a4d03f39e3b09b4eb0ae162866b8da882b3cc8d10fae9255834c4d3704207aab7b24b9ba99c07aad5c261284c09c73
theorem b341:Impossible (0x46000100200001000200000000000000,0x8021080230242100020080000000000000000):=k 9 3 5 0x1f903daacb562b
theorem b342:Impossible (0x6008100200001000200000000000000,0x80210c0230242100020080000000000000000):=k 9 4 8 0x4254f6c3e68b52a2669051031e67eb
theorem b343:Impossible (0x6000100200001000200000000000000,0x80210c0238242100020080000000000000000):=k 9 7 13 0x18d43e96242c659f2321a90ed09d0d40856348cab98aa1f4acbca49d66c956b500bca3a1a40894c79fe4b34316ac928c333d0dd4c7735d2c818d4679fa7dbc39183629a350697043c595831a93
theorem b344:Impossible (0x6000100200001000000800000000000,0x8021080230242100020080200000000000000):=k 9 7 11 0x332d5ed60bb55610df3c239e64c9e64870acc7351a2fd15ea36ac293acb8acf0f563988c554e2b6cd36903e621f9966c5572cc77823a688f11786a22b908a1567c662b6a3502d99ea74b28eb1424dd3651545df128ea802bc2663
theorem b345:Impossible (0x2000000006000100200001000000000000000000,0x8021080230242100020080200800000000000):=k 9 7 12 0x35d3cce8a67ac88d49c32cc5173f281466a55b08e65b4c38e12a7b60884e918df9d0dd256364ab2198da5527e965027c1940e2a94c7998e078953b2b8404312a35491c0998d94ce7c0064f6b
theorem b346:Impossible (0x800000000006000100200001000000000000000000,0x2008021080230242100020080200800000000000):=k 9 6 11 0x7adb34415a90da8e28e93b59971c7069d0ddaccdf3754024ff31ca2cb31494dd526d96802b29a95e88866384c8d9040c76c7e6b903dabf217fd5971423
theorem b347:Impossible (0x6000100200001000000002000000000,0x802008021080230242100020080200800000000000):=k 9 7 12 0x5ab9de68d057298e635db3d42adab0a4d331c11daee6fbb1473519e6684c8ee798bec056ebb5b8a1a35a295e8bf5ab08663a1b85a36899a4bb486fce960e436b92e3b58e635e86a8f563bf070a4eb3c70a21398e6e047aba1f9ff3
theorem b348:Impossible (0x6000100200001000000000000000000,0x802008021080230242100020080200802000000000):=k 9 5 11 0x50d53ce58f8017f0716aa2398d3f583e82c95fc3526d9211cac85fa311a64151bf3
theorem b349:Impossible (0x2000100200001000200000000000000,0x8021084230242100020080000000000000000):=k 9 7 11 0xa973aa6c3f36cf530aa49de536d40b41ae5078e9344c999aea78efcd942bd1d2b6415ae39ab086b34cf0b1cdf8a4dad124a432eea24d3684a4b18159696b340f8481cf89b5298165328f7423a6638552703
theorem b350:Impossible (0x2000000002000100200001000000000000000000,0x8021084230242100020080200000000000000):=k 9 7 12 0x42bf386ac73c4f24c38e1443f3858e60c9efc3015b170933f02daa2398d76a7b5f88329a69f1a2915965816975bd822b392c5c736ba56c8235c739ce96ac21d0d4a650116408e9a91b39ddc9942b1a703
theorem b351:Impossible (0x800000000802000100200001000000000000000000,0x2008021084230242100020080200000000000000):=k 9 4 7 0x2b9dc480a94d134599f06b90d3
theorem b352:Impossible (0x800000000002000100280001000000000000000000,0x2008021884230242100020080200000000000000):=k 9 4 7 0x256e9f0b9dd2855fd42888e6ac
theorem b353:Impossible (0x800000000002000100200001000000000000000000,0x2008021884230242180020080200000000000000):=k 9 7 12 0x442f65a04ac44e12b2e9b285663357e7ab1cd17e62558fc31a31cfd2044dd5815b165b4b688e1bf11274b202c6c6638e696cb951993c4225a8a4d420d97396354c12ef4b4639e8c26db7fa3e18a1a34f6b
theorem b354:Impossible (0x2000100200001000000800000000000,0x802008021084230242100020080200000000000000):=k 9 7 15 0x3c6b8858e647d7e615434296685015add332ed718bbbc674220c99a22c442b7da84338d144731ae128902b2b0637e32d9e8a0f39c3d2e175284a462d0859711cf6b84c77424ad5488f8643ecb1212f863646675220d1a703
theorem b355:Impossible (0x200000000000002000100200001000000000000000000,0x802008021084230242100020080200800000000000):=k 9 7 9 0x3d32b7eb63f92344272b686ed7a4e5c642f8e7d68d17d36405a5cad21f0ef3206ba92065b74f0639b9f436db9f256fd6c5a242ffa8e68d1e4a500293fc907e7f92034f87834286b9920637b
theorem b356:Impossible (0x2000100200001000000000000000000,0x200802008021084230242100020080200800000000000):=k 9 6 12 0xc4f5773bf02a92fc8e133d4bf7c1a7415e8e86a906903e4c1fe958d98e7b5a0d338d144771acf69eda2604f350f5258d66d97a5aed566920d511cde695133865b60643
theorem b357:Impossible (0x82800100200008004000000000000000,0x230242100021080000000000000000):=k 9 6 10 0x24d415b8f6fd70e5374e70cf256a4190ec14c83c3466398a68e023bdd92a0d5e15bbfa76e937ebe9aa8829ddab5653b1aed008dd49d916e4aa7e6673406736f988deb
theorem b358:Impossible (0x82000100220008004000000000000000,0xa30242100021080000000000000000):=k 9 5 8 0x726b34c96dbbd78e769f2801f594662b4e9f93848b7c06bc39ce773a3d623
theorem b359:Impossible (0x82000100a00008004000000000000000,0xa30242120021080000000000000000):=k 9 4 5 0x94d4478a80cbc9f8
theorem b360:Impossible (0x82000100200008804000000000000000,0xa30242920021080000000000000000):=k 9 5 10 0x18dea604306d8dd7c8241ae4fb4493862a4ffd124ce40dd48493eb
theorem b361:Impossible (0x82000100200008004000000000000000,0xa30242920021880000000000000000):=k 9 7 10 0x62d84739a0218aa90c8826cd058aa4399a45e71d9c0cb3e5fc4d084ed257ac49f4c94d459914d083b3facd5d507d3754041d99afd715767f5ccd426042c1ed1083e19ed65a18e519de64b81e53
theorem b362:Impossible (0x882000100200000804000000000000000,0x230242100029080000000000000000):=k 9 5 9 0x1f3593202cf94369339010a52c9383e08cc96e01620d8a1100d93e5f5a9374a924b
theorem b363:Impossible (0x82000100220000804000000000000000,0x800230242100029080000000000000000):=k 9 5 8 0x25afc420d166d5395a8c22ed7cbdb159a3edb2028c053
theorem b364:Impossible (0x82000100280000804000000000000000,0x800230242120029080000000000000000):=k 9 4 10 0x3283c19450b2418fa71b63
theorem b365:Impossible (0x8a000100200000804000000000000000,0x8002302421a0029080000000000000000):=k 9 4 8 0xe57264ef2d432c4180a39b2386ac
theorem b366:Impossible (0x8000082000100200000804000000000000000,0x8082302421a0029080000000000000000):=k 9 5 9 0xebe4c2f3c3e976c73563737563d59f484d76a2ace46092b0923160f0e1566e3
theorem b367:Impossible (0x82000100200000804000000000000000,0x80008082302421a0029080000000000000000):=k 9 6 12 0x95b15c69d34c74d9d6c70cbacd02684f06a11c65b4c9141123862b698aac4e6834b82c7196d4248fa9bac835866ebb4f59bad36b571866c6b37daddd09d4ea9d0d85394db59adcd08b3647a3
theorem b368:Impossible (0x8200010022000000c000000000000000,0x230242100029880000000000000000):=k 9 3 4 0xc51ce88083
theorem b369:Impossible (0x8200010020000000c000000000000000,0x230242120029880000000000000000):=k 9 7 10 0x18b0364acbeab1436cf3ab0bb558593ab11cd09ed38576703521f5baa1c96d971ccb2ace19bac775da43067091cab3bcfd314735dbb790627adc60fd4cd0399352f8b578a3e0150d76d9e7483b3637a4678b61c12d41c9703
theorem b370:Impossible (0x82000100220080004000000000000000,0x230242100029888000000000000000):=k 9 4 6 0x22602bc0dd1aed3045c0
theorem b371:Impossible (0x882000100200080004000000000000000,0x230242120029888000000000000000):=k 9 6 11 0xc40f076f32a1a59a8df03268cd36ab24ff42c07e8595ce137c91f46594d16216a4f32a4a1a659ed1674329b2901a324b
theorem b372:Impossible (0x82000100200080004000000000000000,0x800230242120029888000000000000000):=k 9 7 12 0x835163f59da98fa56117cbf4f4acdad7690d3685fc029e2ab3eac57249873372814ac4da41ef15fac668562aacdd9c8c2698caef7ced23c87d68ab3b9a758cca0574913c73867734299413efd3976b24bd6b30ad5973639a73
theorem b373:Impossible (0x82000100200000004000000000000000,0x2302421000a9888000000000000000):=k 9 7 13 0x2938d508b461ff4e1f6c731354c6fba381f40ce10530ae86cdeb3586840a4fa15a785ed675a4d0bf176f5a7ac7e58cf31cfaeafa3647d6b373e29c12ec0eac6d724f1ace575679fd56249aadfa8eeaca5a8ca1b37997f4ecec1d643
theorem b374:Impossible (0x1002800100600000004000000000000000,0x80230242100021080000000000000000):=k 9 6 12 0x1268d22d137cc6da8d47d936a601c981cc5301aad1a32d8b49b3de885535d4935c40418d7739db074e43152608ad835830cac64bbde0a28d49ce0c08a3
theorem b375:Impossible (0x1002000100600000004000000000000000,0x80a30242100021080000000000000000):=k 9 7 11 0x4daedc496cb4ab1e6f822818d789904435a318ae4b6cd49034182d131f546516f0359a5445acd1adc7c96a67094c1f0001614cf3672a3c9974b9cd484335a2249560a4df0576785e3341366ba1624d490a2e06b924906f5bf3
theorem b376:Impossible (0x1002100100200000004000000000000000,0x80230242500021080000000000000000):=k 9 6 11 0x232a78ad13c98093a8d48353026b930151cce6646ac68a43b4e0f25daf5d5b8c060b87a480ef2443dc01f0cb9ae1759afa8d468730332c0b
theorem b377:Impossible (0x1002800100200000006000000000000000,0x80330242500021080000000000000000):=k 9 5 9 0x89b67f00a27c135bae6519886a4560bd54482c3a9d6d634f403
theorem b378:Impossible (0x1002000100200000006000000000000000,0x80b30242500021080000000000000000):=k 9 6 11 0x16dc0fc4642c1319bb4335079371a7cf0566d9e162b50878cc45f246d2e0937660cf815ab2b299a3ec0570ba028833dbd4ce38cf68d6f5fa548f994c568cdb38c84482cda849f181703
theorem b379:Impossible (0x1002000100200000004004000000000000,0x80330242500021082000000000000000):=k 9 7 15 0xd9c541859ac0cf6e084e869056668f9e0c2c330ed63481c7d7134682b6516f8c0ccd3acb5381bb30cc56e4035339d6519e2d1f610016a47ac961b831c0d157d064c80f5240ed983140419526ace73442e524b6c331a419cc5c604c56f9353a8078c57cb70f35c73
theorem b380:Impossible (0x1002000100200000004000008000000000,0x80330242500021082004000000000000):=k 9 6 10 0x65255a1575789290e94cf9ae8bc4c3026c932af2c3224f86d12962b259ad87137c03049d4c2869561308ac92ac25fbb2f2ccc0b1adb6b6709d83475b2e0cf2a5f2b520f84a4d5883
theorem b381:Impossible (0x4000000000001002000100200000004000000010000000,0x80330242500021082004008000000000):=k 9 6 10 0xb99a2503e6914cf4561d96ceb47c9d43cf1c211d4d98ee03ac80466a5c39c2bc3385853240ec94671cc69b24002498ad19c2804805ab324f54d293
theorem b382:Impossible (0x1002000100200000004000000010000000,0x4000000000000080330242500021082004008000000000):=k 9 6 12 0x5485eac35a2ea59ac3767a98ee15479d72b5741b08670d138f1a3c33d475bcd021267b55805e696681683d4b0e078a19f083c2cb6a9159147b55824d8752cd02c6b
theorem b383:Impossible (0x1002000100200000004000000000000000,0x80330242500021082004008010000000):=k 9 7 13 0x4a242eea968a744116c6038611ac14058e94cb3adaa6951f20d6659ed1260c61d544cf6b57460025aa5f8c17089235a2f8e2b253573c77019f26b45453bdc949b6c850d34540acc0b
theorem b384:Impossible (0x8000006100100200000004000000000000000,0x1080230242100021080000000000000000):=k 9 5 9 0x16d061ac0df204c19583738cc8c18633583bd6d6b34cee3
theorem b385:Impossible (0x8000006000100600000004000000000000000,0x1080330242100021080000000000000000):=k 9 4 5 0x2db4b4c9f9997a1b67833
theorem b386:Impossible (0x10008000006000100200000004000000000000000,0x1080330242500021080000000000000000):=k 9 6 8 0x256035e32c0c60cace5670e68323988f7205c46e6f9ef0c88ccb33459ee21e79828926ac8b986456cb2ac33b5a93
theorem b387:Impossible (0x8000006000100200000004004000000000000,0x10000001080330242500021080000000000000000):=k 9 6 11 0x194e91ca3cb3642e011d0c9964e804f5da739ca4b2a4c078362b39a2b549d0daed94746064e6b
theorem b388:Impossible (0x8000008000006000100200000004000000000000000,0x10000001080330242500021080004000000000000):=k 9 6 11 0x99a0c2659d68eafcd86ed6896e03243b15843c4d1ee3a1af4aca6cb35b98a4cf03712309064a0cb3d676b61398a02c6b
theorem b389:Impossible (0x8000006000100200000004000000000000000,0x8010000001080330242500021080004000000000000):=k 9 6 9 0x6bb4e256ed7d7b90243b8610344c8710a0209a27eb7c9714bc0cab876b0b94b1e79be7691e600c473
theorem b390:Impossible (0x28006000100200000004000000000000000,0x8001080230242100021080000000000000000):=k 9 6 11 0x5ad2cb16f169aa0c219d009d93769d78a3da478a3a733b20f3452123a1b88d6eb76b751a1ee8b6249a87c83321993
theorem b391:Impossible (0x20006000100200000004000000000000000,0x8009080230242100021080000000000000000):=k 9 7 10 0x8b1c4571ed29714d871436cb45da8ad19fad7652470cbecdf3e6584d73923d963cf324a0c21ce6df9a2a035e0437119b3b08e619623e30027e78971b588cd58f3521bf7daafea2ed0f38e6a3
theorem b392:Impossible (0x806000100200000004200000000000000,0x8021080230242100021080000000000000000):=k 9 6 12 0x156f91d7fc02d97148de729463c0b9ae8f8489cd6b14e9639ea83326a4fa6817f3cc949d350864cb315343cd36c718663
theorem b393:Impossible (0x6000100200000004200000000000000,0x8021880230242100021080000000000000000):=k 9 7 10 0x1ed10e7b9b49ea66a4cdf98305c963cd499a8e39acdaa757752cea5149e48326663d49518d4953f35cc5056b95265e9c41e8d72856173e375ca66aa782006239c2956ac21b64cfa36b
theorem b394:Impossible (0x6000100280000004000800000000000,0x8021080230242100021080200000000000000):=k 9 5 8 0x75e3c875b3e291bc0d52a41105d0d2a560d3751a2ae1f4a3
theorem b395:Impossible (0x6000100200000004000800000000000,0x8021080230242180021080200000000000000):=k 9 6 14 0x3663bfd0666b9538411dcd42ba1b54fa99a9a856e1f9ace92f35c6fc8616c71cc99d657695ea4c69434c703e4889bd141d0d81638adaf3335ed546aa0e39da88c6b
theorem b396:Impossible (0x2000000006000100200000004000000000000000,0x8021080230242100021080200800000000000):=k 9 6 11 0x1ab0f57055ab0d42b63e1615c6fc35611cc99c24cfc0b2c78e635acd85505590e102dc8d3852bd49a3207498ee35c0bd6566a5331a04cc78933993c4a8f6b
theorem b397:Impossible (0x800000008006000100200000004000000000000000,0x2008021080230242100021080200800000000000):=k 9 6 9 0x4ad754e056b491ac5a0abf551ec44a93468962d06492bd040eb36106d74b6144901843
theorem b398:Impossible (0x800000000006000100200000004000000000000000,0x2008029080230242100021080200800000000000):=k 9 6 10 0x1e4f9b99cd1452d06c520be4db13255ed2937e7ace5887923462bc311fab84c857b51c1a76b8449ca0ad56a7019eb72b0a8e6a3
theorem b399:Impossible (0x200000000000006000100200000004000002000000000,0x802008021080230242100021080200800000000000):=k 9 6 11 0xb5250cd92934615f033ced7c946fea34c438ed7422b1635d3317a33509911856994c8d15699b1ed2672f060d28e398af1e46268f0ad1bf3
theorem b400:Impossible (0x6000100200000004000002000000000,0x200802008021080230242100021080200800000000000):=k 9 7 9 0x21468f28a57f0c86792bd0934dac968d04427923cf818dc78a3435d32234495eeb34c68c615d270babd2e10568d76ed7093320fce668d1e4f2631a2ae923435cb9a65141863b1ca76ba52393368946b51c73
theorem b401:Impossible (0x6000100200000004000000000000000,0x802008021080230242100021080200802000000000):=k 9 6 9 0xd9d50ad8fa4e8c96a246995ee02a068b9d00510e18af1f45b1f9c674f4ac38689060d2051c73
theorem b402:Impossible (0x2001100280000004000000000000000,0x1084230242100021080000000000000000):=k 9 5 7 0x950ac89686f8e89458299470eb5cc9359aec2e513686b
theorem b403:Impossible (0x2000100280000004000000000000000,0x1084231242100021080000000000000000):=k 9 7 13 0x15972197901cf84ae415a2cc06562b47b8adcbc68c99d333ee54fd5f3cd4cb0192e5f6cc569a9967cdf9928b0f997ae4e985385ee65e59339d372091a80ceb7aebe1b9ccdce48f26d11727ceb2a3b195e2b8eb274ce12a9e398d60b65c48d406623
theorem b404:Impossible (0x2800100200008004000000000000000,0x1084230242180021080000000000000000):=k 9 5 9 0x1ed3ae5902e5c3a4512b1ec2968cc954ec9b20658cb314c3aced62375da2e181003
theorem b405:Impossible (0x2000100200008004000000000000000,0x1084a30242180021080000000000000000):=k 9 7 10 0xccb9c94c6134d4298adcbce86329a6a8cc8b2adba99ca6d9e1592ea586e3251230b24188ca6a376392deadc86b156049c4db11465f936c9d14f507e36cb35dac96c734c26830b20c11acdb3e2919bae70cb25527e3
theorem b406:Impossible (0x2000108200080004000000000000000,0x1084230242180029080000000000000000):=k 9 4 7 0xdb71b246e85faad1c99e559d24eb
theorem b407:Impossible (0xa000100200080004000000000000000,0x108423024a180029080000000000000000):=k 9 5 8 0x172d4c7b9ae4c9a6df20bfc516b96a18d128942c469b5dbe1650cb
theorem b408:Impossible (0x802000100200080004000000000000000,0x108c23024a180029080000000000000000):=k 9 5 8 0x1935069158d8190099401715274e4b064a1923a663
theorem b409:Impossible (0x2000100200080004000000000000000,0x188c23024a180029080000000000000000):=k 9 7 15 0x50d463bfabf347c9818e5221fbae4c7ecc99a6d92b5c4ef38546ba76faf8a046e1e6f97826efcca6f52113f913331b168b9c1b629353f344e86322fd2ab72919ba4ea4b55b230b2847a3
theorem b410:Impossible (0x200010020000000c000000000000000,0x10842302421800a9080000000000000000):=k 9 6 10 0x3ac8d62d100ebb20ca30bbe279b2e6688d131d8c72a38e78cd525d90c06596993adf9d6dc2c5266898aa6593afa11822d951903719e618e2cf5a583ce1383af6b
theorem b411:Impossible (0x2000100200000204000000000000000,0x10842302421800a9088000000000000000):=k 9 5 9 0x46cea032c325a24eaf260740bacdf9f8d3ad44f160eb6b
theorem b412:Impossible (0x2000100202000004000000000000000,0x10842302421800a9288000000000000000):=k 9 6 10 0x37225fc2370020131ea44bf84c9d6a0f325f678472a6e8c47893731856c350f8619e099d0d3af6b
theorem b413:Impossible (0x2000100200000004000000000000000,0x10842302421820a9288000000000000000):=k 9 7 13 0x31c5c62b50bc0570c0df193371ad9d67135c0105e9cc66ed05471c59e2b40b09ae4711c6af13e35a7495a133a2d36a31412f9fc814c42642f7632548c9602b847e099bf38e02fd78499b8f53f427cb48e38daceb
theorem b414:Impossible (0x882000100200800000200000000000000,0x230242100021084000000000000000):=k 9 5 10 0x137d2c0e92483b202558ac2896915092e163
theorem b415:Impossible (0x2000082000100200800000200000000000000,0x800230242100021084000000000000000):=k 9 5 8 0x1b69ab5779526498660f856fe66e537520ebb58cdd1f2a1186de20deb
theorem b416:Impossible (0x82000100200800000200000000000000,0x2000800230242100021084000000000000000):=k 9 6 11 0x2a05e668575384ad2c180a41d240b856b8558da7084db2c0972c22b7dbc1eac74992a48170c570d8e9b69cc56c8669a7c08d5d240b866c3454a6d96d485daab24b0a55b24b1833
theorem b417:Impossible (0x882000100200000800200000000000000,0x230242100821084000000000000000):=k 9 5 9 0x493a7cd26c7681306398bc00529639e1d0d43e9333293f4a5d0c164b29a024933f5a93
theorem b418:Impossible (0x82000100200000800200000000000000,0x800230242100821084000000000000000):=k 9 6 10 0x2ed561d5a964ea39fd2022cb3350ddf6c7089b9aed426bb647a3352ccd43390e359a253f05415bb350ac72ace12dde470c29c2d6fc96f5212029df05620d8e643
theorem b419:Impossible (0x82000100a00000000200000000000000,0x230242100821884000000000000000):=k 9 6 8 0xf3a028c7bc889ac8fb8ed7acb182e531794ea46ecee6e22029833b9bb49ced62b991b6d0e4a0683
theorem b420:Impossible (0x82000100200080000200000000000000,0x230242900821884000000000000000):=k 9 6 10 0x93429e0a7b07d5ad476ff5c70498a8e473b4ecfeb3da05fc1f0e87b40b9f0e8ece073976e9c811cd0bb58e04d52097c50b81e53
theorem b421:Impossible (0x82000100200000000200000000000000,0x2302429008a1884000000000000000):=k 9 6 9 0x21f2ca3f0f287ed70f53f368eb71ae35eb811cb9afcec679f2c7ab0cf5596e34eb84fd3f096d0dad0bbdb639a6e3556c7781e7b1acd3ae4843
theorem b422:Impossible (0x1002000100200800000200000000000000,0x80230242100021084000000000000000):=k 9 7 12 0x4e40eb4e5fe69d6126c2132a271353bc05a12f0c61637cc1d68cf6a7510c66a9156faa172561f9be478016f8603239b566a67ad21a2e802b74c37b18174353b9289760b59240a47022b
theorem b423:Impossible (0x1002100100a00000000200000000000000,0x80230242100821084000000000000000):=k 9 3 4 0x3533da8cac3
theorem b424:Impossible (0x1002000100a00000002200000000000000,0x80330242100821084000000000000000):=k 9 4 7 0x92558363885f95102d8f3283
theorem b425:Impossible (0x1002000100a00000000200000000000000,0x80330242100821086000000000000000):=k 9 7 11 0x2492c028ce0f20cfc78cd289e277c33c4d225ec6499ac93e5e2b0f53e7a209106492ac7370f92ad3be6b84d224ec6494193ec15879e13af166b5c93019e76024b18ad34b80678d0665b
theorem b426:Impossible (0x1002000100200000800200000000000000,0x80230242900821084000000000000000):=k 9 7 11 0x9da6a4243b3156a610cd66fd2ed01149941e7084735acc6d6639c2acf33f5b8e86e9d93b58513992d5249329970c56ca75a1cefe3c54662a4f393592dce4710665bc1a2c31f4190232e4a18aedb64b54937853389cc940f4a703
theorem b427:Impossible (0x1002000120200000000200000000000000,0x80230242900821884000000000000000):=k 9 3 5 0xf359277b07190
theorem b428:Impossible (0x1022000100200000000200000000000000,0x80230262900821884000000000000000):=k 9 5 8 0x2a49bd649bcd239ce56a3b9a4c6833486619ed66ac3a9c6a924a12929128837103
theorem b429:Impossible (0x1802000100200000000200000000000000,0xa0230262900821884000000000000000):=k 9 6 9 0x71a636cf15b51cdd6b31ce69e347f95842ea21c24cea71e3e952353ce4cc26f81278a1683
theorem b430:Impossible (0x1002000100200000000200000000000000,0x8a0230262900821884000000000000000):=k 9 6 12 0x335c3cd43e8b6b406a4379a337420dc65319b397e6334c20cd5c64cc92c094484aea65b6a42d80ab5756b5a67588369398a81e26d8c19ea76936f9e8bc90928d443866c971c73
theorem b431:Impossible (0x2000100200800000200000000000000,0x1080230242100021084000000000000000):=k 9 7 12 0x227cf3261c37c87b4d375c3a09361a1405c0df20979a70d5a433b1ca556bf187697ee0cc43564b7ca486934ce4fe6b51d686643d58e19fe4498623311159e568f6d77019ed7e725a95dcc623d30c808cd0ba5b35e1824ae58e2acb
theorem b432:Impossible (0x2000100a00000000200000000000000,0x1080230242100821084000000000000000):=k 9 7 11 0xb9ae364cb7910a8b5ced36519884192d116785da10831278a6d524c9d3338841b930cd11a50ff1ae418e049cd3e1a8cd69c5a6661606837055d666a0f437468dd32fcd32a34ced08ceb
theorem b433:Impossible (0x802000100200000800200000000000000,0x1080230242900821084000000000000000):=k 9 6 10 0x3105f4993ebca9aec8e68f0f915a370788cb4cbca63845c518b44cde39f1d95f34c993eb5278a72c85320e8832063
theorem b434:Impossible (0x2000100200000800200000000000000,0x1880230242900821084000000000000000):=k 9 6 12 0x7aa2499a4dd1a64328077e6a53b62cb274816904e46fd6fcf93979945003531c7344ca8898c7f240116e30cae539a071b58e74191196a235120c6cd2b0c643
theorem b435:Impossible (0x2000120200000000200000000000000,0x1080230242900821884000000000000000):=k 9 3 6 0xccc73cf125930
theorem b436:Impossible (0x2800100200000000200000000000000,0x1080230262900821884000000000000000):=k 9 6 10 0x215e6a0ca62be7f2c6cf65e36545b08678be7d120c5864cd3263e8eb0a83ca609918b1c312769760eeca4d7849de4cdc68ee63cc20c96b92187443158adad0b
theorem b437:Impossible (0x802000100200000000200000000000000,0x1080a30262900821884000000000000000):=k 9 5 7 0x75d4b8c93e2c906d9408df6bcce225c9853df0c7a1683527a929aa4126872cc908663
theorem b438:Impossible (0x2000100200000000200000000000000,0x1880a30262900821884000000000000000):=k 9 7 10 0x99238ad26e4731bcd15767b943d843e3266fcd56ad6d70890b28329931c6ea808eeb2423b84194f1338ad25be3218abf3704cf863944ad03347735062f8855a419337e649f261b45a0dacd5838feb
theorem b439:Impossible (0x6000104200040000000800000000000,0x230242100021084200000000000000):=k 9 3 5 0x2935c03e06d972b5ab
theorem b440:Impossible (0x6800100200040000000800000000000,0x230246100021084200000000000000):=k 9 5 8 0x349d10fc356ac6693af168e5c9ad14ced5d26cb
theorem b441:Impossible (0x6000100200040000000800000000000,0xa30246100021084200000000000000):=k 9 7 12 0x42a85db43dc9d3a4bf3464adcacd556d7138059d35526cbc666a6bf5864e86b5dbc1f963320ce56595a1d62adb64a68df94648399b35d9229d78cc8bcca274f31964e82b82d140fa3b2c33a4d9623
theorem b442:Impossible (0x46000100200010000000800000000000,0x230242100061084200000000000000):=k 9 5 9 0x1f9c28e155a63963357043eba1b15f0d32e813931ad26cd06b923c50e4c2b
theorem b443:Impossible (0x6000100200010000000800000000000,0x40230242100061084200000000000000):=k 9 6 9 0x195a82a398e5733262b1ce4b523863158e0f77e6e4c7304d4208aa78e7435d486fcc19e24d6c69093aee8171e353a1b0475dc9a93249e6cf145db3e724fbd0d43eb804df23cf69a33
theorem b444:Impossible (0x46000100200004000000800000000000,0x230242100071084200000000000000):=k 9 5 8 0xc3a648932a4d9a7df205c76e2281ff5c3325429bda80a86a4
theorem b445:Impossible (0x6000100280004000000800000000000,0x40230242100071084200000000000000):=k 9 5 8 0x25720d77e6e668f3c32f52fe68134660c25de18d1e6d543
theorem b446:Impossible (0x2006000100200004000000800000000000,0x40230242180071084200000000000000):=k 9 5 9 0x3676a8b328dd49402a6ba4d8cf698da41aaa334b
theorem b447:Impossible (0x6000100200004000000800000000000,0x2040230242180071084200000000000000):=k 9 7 12 0x75bad25563ca690dca7032ac9529ba981ae1a294dba41fd6ab4bbfa99af535c6a3a20cab6bb7ab864eb67534cd74b19ba4ea72a4ca3da55b3db8cd0762c990d505c85515bb751e171ebd530539b9aa5058ca67b628b86aa3bab1c3d5ba1a1881c1166fb080a76936c20ca655c73
theorem b448:Impossible (0x6000100200000040000800000000000,0x230242100075084200000000000000):=k 9 6 12 0xd628cf21a7c02ca43b820740cd1274553adc5e293a1d68aa6412d10c86c52738ce5083a20d0b0505a6d977f173847c1101e7ea614b9d3c521047cd9539475210dcef1588e6b
theorem b449:Impossible (0x6000100200100000000800000000000,0x2302421000750c4200000000000000):=k 9 6 12 0x5368699e2018d5997cab1574c8bb6e9326a57315a56ad8692d2ae4963d491f18e99a675ed33521979a9d352f43d395b44662296e6d7344afda70cee6950d64b44187e97699d675b
theorem b450:Impossible (0x6000100200000000000800000000000,0x2302421001750c4200000000000000):=k 9 6 10 0x629963adf91a02cf257ba9d4510a2c141b5355ae2a88d2e86837a02106d5e2ead3a1ad26e972b6ce69f4e516eb4482b99978a679295f241aae62a8dd487b446379d6e6b
theorem b451:Impossible (0xc6000100200000000000000000000000,0x230242100021084200800000000000):=k 9 5 8 0x936724f9056ab54967f978e7219867e485ae4cb8a
theorem b452:Impossible (0x86000100200000000000000000000000,0x40230242100021084200800000000000):=k 9 6 11 0x93e156a109369867c3937c9d217c7e5c2bf0cbfcc0d2afceab5a9e3e5cd40dd9be3126f932d49ca409b4f239a5db68e4e18854361bb560cc14486405c9365b4c920b8464de9142bf1a33
theorem b453:Impossible (0x2000000006000100200000800000000000000000,0x80230242100021084200800000000000):=k 9 6 10 0x5b4c42638a1f8634c63cc73b509da52ed8898ee34ed7cf319933c981aca52653dc2d3fcf434ab35743aceae5623
theorem b454:Impossible (0x8000006000100200000800000000000000000,0x2000000080230242100021084200800000000000):=k 9 7 13 0xbe40705ca60b45cd0a8dee368b424d13e7a14d52d12639b5c81c5689315b35aadc2a2ca6e557332d8ad12ea5f1aee64cf688cf689744cd68cf99966bb9a94fc49a246b29d16968b5619124521253
theorem b455:Impossible (0x800000000006000100200000800000000000000000,0x2008000080230242100021084200800000000000):=k 9 5 8 0x851a6abf0c0f385d5fad499274bced543c7cbab049b43ca96568cd56a72b2e30ce5623
theorem b456:Impossible (0x6000100200000800000000000000000,0x802008000080230242100021084200800000000000):=k 9 7 13 0x189863576a4572f3592db2d550b44e127369e5e2d433bf2bb99206f9e869566ae8689f2d7225da8b9f1a935ce5eab70bc68ce1538b346b855195b8859188d56e179e869566ae8e89c4d178d19e225d49cadcbed70b4e7960b3597c87023fe64bb
theorem b457:Impossible (0x6000100a02000000000000000000000,0x80230242100021884200800000000000):=k 9 3 4 0x206ed3cfa94e093
theorem b458:Impossible (0x6000100202000000000000000000000,0x80230242900021884200800000000000):=k 9 7 12 0x4541f4806ab4924d1390de7335d695c922710b49a24e399aad1395c95a37a010da9a7b34cf6ad9a75893272b824c6bca788938e6156d2dae093f11ccd34b619a736b24f81ac935c41933a5a64854b449d922c914b993cdda7e3249777c75cf4b
theorem b459:Impossible (0x6000500200000000000000000000000,0x80230242102021884200800000000000):=k 9 6 9 0x44ea6f9483045962445c3d1729892184ca2f53e04849dafcb24f92365ca4e688e5698a1f8f4b
theorem b460:Impossible (0x6000108200000000000000000000000,0x80230642102021884200800000000000):=k 9 6 9 0x2ad3ad37ecd1bf4901978be5aad6a6d0eb2173368b4a9275d65c27381a9c41893454541b85caa519c56b93a7e3
theorem b461:Impossible (0x200006000100200000000000000000000000,0x8023064a102021884200800000000000):=k 9 6 11 0xd4d499bcd99a4cc87337172659ae7a5fe5131cdf25c32c6bd49d4d0682b357a1a351a8e68a802ba5b9424b2724906b4bfcbf70ac2fa996639a9219674b2c8563449b
theorem b462:Impossible (0x6000100200000000000000000000000,0x20008023064a102021884200800000000000):=k 9 7 11 0x79a8ab429da4d5a4d0771a89729dc7379a34ace06897f2f04cd86a7099340532b211e06b0aca6da6d8fce82934b15a6459127e7c6a4d72a4321a78d93df043446741148125c71cd26cc7069d0d0a4678d0cb28465a4fcfa9973
theorem b463:Impossible (0x800042000100200000000000000000000000,0x4230242100021084200000000000000):=k 9 5 9 0x2122c6e033d648588ba4035274a3781e4191acd79057148cf56e8d3c0b
theorem b464:Impossible (0x20042000100200000000000000000000000,0x800004230242100021084200000000000000):=k 9 6 9 0x1d999becdd514498532b578d2fa9b9924e9a9c246fecb15929b7ab240a233c9b9c806c80cd0b
theorem b465:Impossible (0x42000100200000000000000000000000,0x820004230242100021084200000000000000):=k 9 6 10 0x7a853d46b4b39b202bf55678acc1a7a8d6968a35c2b563d30778c4f486e0a35927d8559471aa99752020b143730419c73
theorem b466:Impossible (0x2401100200000000000000000000000,0x44230242100021084200000000000000):=k 9 4 6 0x116684bf97a8b06feae86d90dfe34b
theorem b467:Impossible (0x2440100200000000000000000000000,0x44231242100021084200000000000000):=k 9 4 6 0x1aaf35ef3260a04cb9eac41514323d3
theorem b468:Impossible (0x2400100200000000000000000000000,0x44271242100021084200000000000000):=k 9 6 12 0x2d31c01f41515e0334bd5ba7c696855cc32842a24f69e24abe8cfb97bde814e868d3f2cb6ee40011effa31833c7f38565fe449925a9e316a6d342f12aa4e9093f2e4b
theorem b469:Impossible (0x2040100204000000000000000000000,0x44630242100021084200000000000000):=k 9 4 7 0x3190643b63bc07ab1fd2295477f1e403
theorem b470:Impossible (0x2040100200000000000000000000000,0x44630242104021084200000000000000):=k 9 7 11 0x28909249b2de65db9c9974bb597e4b942c15a982c30cb49b242ee9564a358930260a24dc80de74b4a2422c9639d290c09ed355a84ab50f606b29aadca1d0d580afd5c02c33da0d1570926de419af4d15e6e5106f5e17e3
theorem b471:Impossible (0x2000500200000000000000000000000,0x44670242100021084200000000000000):=k 9 6 10 0x156b5f3b4080ce7365daf9e4f15be7a196419e96ab35d2d45a1f5788dfd58e9665b0dd3db300abf3ca45857ed3a5a3f574a04fcb
theorem b472:Impossible (0x2000100600000000000000000000000,0x44670642100021084200000000000000):=k 9 6 12 0x95a65e5294c18bb4cb8b00ea4f12ac811c64e10d7d765d768b0c809de70f567d470066a3587ab204731265bd3a1928909689e3c9647912764c03524b558da0475d5d2c06a4c9325db3
theorem b473:Impossible (0x2000100204000000000000000000000,0x44670642500021084200000000000000):=k 9 5 11 0xab8be0694bf903117c2150cc809bd097c8188b35628603
theorem b474:Impossible (0x2000100200000000000000000000000,0x44670642504021084200000000000000):=k 9 7 10 0xa552f8995b1c52157e5e2419ce76885d0da5be3a5be589309af43da03f384d52536c26aadf18543de60a0cf255be4a4c09b5355a2403fab8c2dee5db4da25e9b26d8e6f30384d7a7b4d5681fc60b89ce747b592d4804ccb
theorem b475:Impossible (0x8800802102200000000000000000000000,0x2220240000000000000000000000000):=k 9 4 7 0xac0afbda83bbef105257d110d01537a
theorem b476:Impossible (0x200008800800102200000000000000000000000,0x2222240000000000000000000000000):=k 9 4 4 0x2d7a5ded2ccc54499803
theorem b477:Impossible (0x8800800102200000000000000000000000,0x200000002222240000000000000000000000000):=k 9 6 10 0x295c9d72e7d34880939628a2e60344af9af324404e91d76a2e614c525c153af35d14e7b96dd28b803149932a723480395d89a5b6d9220db6ed6f5b6d5497344d57421133009864c8a58d3
theorem b478:Impossible (0x100008040800102200000000000000000000000,0x802220240000000000000000000000000):=k 9 5 7 0xb65d8eb7e0d19b876a33352ed2ccce013cc850b7e03
theorem b479:Impossible (0x8040800102200000000000000000000000,0x100000802220240000000000000000000000000):=k 9 7 11 0x1f23c1666429c3ce2a48f7ae97f2c742e4926c564229b4dd2d040a98cd6bf4e495ac769d3e552c00334cd9dd2e422d8e6285bb75b83409e0dd1a930f02564966f64bc9d6d6f34cd68d4846ed00f2b
theorem b480:Impossible (0x4008000800102200000000000000000000000,0x842220240000000000000000000000000):=k 9 7 11 0x21862a4d690ca6b04e70cf2c523ce08e9a124ea5c92018a706eb59a93793ace6e94b99d3067c9020f232046a6c032c71a453078354a8ed5b7345aa7972d68b3c8b874d2be4bd0e76b4885bed5578292e510198a58759be4808263c847907e8f2b
theorem b481:Impossible (0x58000800102200000000000000000000000,0x4000842220240000000000000000000000000):=k 9 6 12 0x33240d9dc6e01336b1e44da2e4a61203b5de6d22a67cb4ac3d19531c8e4a98e699e7391a34cb3a34c9c5d2b5799b19720b
theorem b482:Impossible (0x18000800102200000000000000000000000,0x4040842220240000000000000000000000000):=k 9 7 11 0x1935a875c559b810c854c1b6d821971e00d36aaf73071901b73e57277136f535012863c5add69d294896006ea4461830671b6cb1728e0c6053478db5d343de755d326e4ec999d22a197d183550600f2b
theorem b483:Impossible (0x20000008000800102200000000000000000000000,0x4010842220240000000000000000000000000):=k 9 7 13 0x89c0b7810e905a11684d01811080a56b56b52f5a3a72900690057ed51049f89a92cac86134065ef9b251df2c3920479ad62b58eb7808275ba34afab9595d1c658ed42b835ac2692eb5c335059374f85a6400608f72a11190e9833
theorem b484:Impossible (0x1000008000800102200000000000000000000000,0x20004010842220240000000000000000000000000):=k 9 6 10 0x14d0502e3c5acd274b260dd1e56e93ae95cae560fc850e98334da8b5a92b9502794e93a6f919b05bed3a78349ad7e8e8b95349d3049a5290b72656537896b0643
theorem b485:Impossible (0x8000800102200000000000000000000000,0x21004010842220240000000000000000000000000):=k 9 6 9 0x2b1da96f4bf2a32b7e0ce6dafe32b4e36c1152c99aa64abce6f5890c072b69003ccc8334b99d3
theorem b486:Impossible (0x60800102200000000000000000000000,0x8002220240000000000000000000000000):=k 9 6 10 0x246a9e00082a33633b5900181387234829f6a030456a8958132a61349b8a5ce0cbe1b3201472e55c8e80422c93cc6a00a51b72b75a640211256236cbfad86a363cdc7a3
theorem b487:Impossible (0x50020800102200000000000000000000000,0x8042220240000000000000000000000000):=k 9 7 13 0xf9ca63d09c34434b65a189aa831858d5374dad195df6f3374d63a581566b77a8be4d53adb77aa9057464426d361daca9ea76829c3766cb65294d66193215744c798d32416abb7953e1a10bb5d0b5c4d15a59da655dd2aed643
theorem b488:Impossible (0x10020800102200000000000000000000000,0x48042220240000000000000000000000000):=k 9 6 10 0x512d404ee76406d42034dd6d135f9920e4cad526cda20036a50e72e5c499901ce5ab6a053
theorem b489:Impossible (0x80000020800102200000000000000000000000,0x18042220240000000000000000000000000):=k 9 6 11 0x10d832e53619943cca6c33287bdf3d4a134db94d48902725b4d4490d09435522e52f92674a45901a7a94041c053
theorem b490:Impossible (0x20900102200000000000000000000000,0x80018042220240000000000000000000000000):=k 9 7 12 0x1a6d489c2d013dcf511e33d434c55c033afa180ed5e88a53c28416ab75c2786d1125f296e604d19be52969a98aeedc542ba63c62f6b7245a5f192eef78b208298d0e9aa68ef992dab
theorem b491:Impossible (0x20800103200000000000000000000000,0x80018042320240000000000000000000000000):=k 9 6 8 0x956a83e55ab4774a954b56a961a5eb588d2efda912d321740394b1e54dc91697c1464c8f59d3
theorem b492:Impossible (0x20800102280000000000000000000000,0x80018042320241000000000000000000000000):=k 9 6 9 0x26d93ca6ee6db7a429bdcf7204d2b84d0f72744be19696a1d28492d699cae7372b4252334b9c172b40a9e65eb44c9e14d1c13
theorem b493:Impossible (0x20800102200000000000000000000000,0x80018042320241080000000000000000000000):=k 9 6 9 0x7ca52d651a60f3a72ba329a97b829ba32bb57a4be496b0509b5d54068cae523c2e25e1471be6985cda8cd0e3325ad704fab
theorem b494:Impossible (0x200800102202000800000000000000000,0x8022220240000000000000000000000000):=k 9 6 11 0x1294a080652da254ad34e4d092d594a7833a9b16f37a99422e124bf4e5adad53a5a0c62c887776b6b54c8b2993305a3bf5ae2901b5f29a8d422739a696f944a97093a703
theorem b495:Impossible (0x200800102202000000000000000000000,0x8022220240000000800000000000000000):=k 9 7 13 0xf364989331ffaad9afa7b24184cdcb31aa455dd829ca7b7a0d62a9af5e5099c2894a4253c189428da0de1739e8a83ced9a5a7384912d2684b7035011c9d31264ce8bccf5248ab5c4db0cfc14d9264cc4a554f3a69703
theorem b496:Impossible (0x3000800102202000000000000000000000,0x8222220240000000000000000000000000):=k 9 4 5 0xc9ec83379ae95e655ed2676a8b
theorem b497:Impossible (0x2000800102202000000000000000000000,0x9222220240000000000000000000000000):=k 9 7 11 0x652c9a22a1e6e7063247be56a926fa5b484d19ce4181e649945ba529c96cb5cbaf04a53fcc1772067f9262136a069992192525344980da6095e7a9d134cab91a8358b26f4a8481e8daa2d2b
theorem b498:Impossible (0x8020000800102202000000000000000000000,0xa222220240000000000000000000000000):=k 9 4 6 0x305e7374dcb5345c0
theorem b499:Impossible (0x8000020000800102202000000000000000000000,0x800a222220240000000000000000000000000):=k 9 5 7 0x1574f71b24366aab44ccd3d7d96d799a2c1303
theorem b500:Impossible (0x200000020000800102202000000000000000000000,0x800800a222220240000000000000000000000000):=k 9 5 8 0xa6a953609a5ba753d59a447646cc129df464375253b826d7a93648ddae8b
theorem b501:Impossible (0x20000800102202000000000000000000000,0x20800800a222220240000000000000000000000000):=k 9 6 11 0x9ccc0db90ad6690195da8339ce510ddacc9be6e936ad6024b9ca244653407748cd468f0ebdd2564b4f343cbd53a7c10133431e789766da54b2da013d001d6409595ac05d4976fb
theorem b502:Impossible (0x2000000000800102202000000000000000000000,0x2a222220240000000000000000000000000):=k 9 6 9 0xccd504fd9dbd8a8799a3e66f96f847c3348013b24194322d130b8eb2b58327227b600467d992d3695ea7b67ab0668d2272e87a30458f4d12575d084503
theorem b503:Impossible (0x800800102202000000000000000000000,0x200002a222220240000000000000000000000000):=k 9 5 11 0xe513d0ba2108826dd72271832992c41120fb3a590d43f0296d6834884b
theorem b504:Impossible (0x80010a202000000000000000000000,0x200002aa22220240000000000000000000000000):=k 9 4 10 0x1e392d1074caea99ac3f0a5a160
theorem b505:Impossible (0x800102202800000000000000000000,0x200002aa22220248000000000000000000000000):=k 9 4 6 0x155492689714993b5e80c4629ba211cb
theorem b506:Impossible (0x800102202000000000000000000000,0x200002aa22220248000800000000000000000000):=k 9 7 12 0x2568036ca1d4d8fa9a59ea0641329d2b40d2232ade6d164591f68f9aeab509ab03a5084f6aa94249aa2fa68f532ad525483a512f468a7755b45f5154429f8d1c42168e0da8ab55a8dd7448b2ad699b3
theorem b507:Impossible (0x1800102600000000000000000000000,0x8022220240002000000000000000000000):=k 9 7 14 0x5a7426d7cade03b48512bead56cbe01e6305c07a719b65c5983040e8ee8289582f58337caa4af9a20d1931934565a5ca85372cd2044a54a50b31a1cd4a7ac4719102dde9b204d299a96d7afa609d22ddaa40317f94a007a62703
theorem b508:Impossible (0x1800102204000000000000000000000,0x8022220240402000000000000000000000):=k 9 6 10 0x1da89554ae5728eb7e0b9cad9683728b29581311b5c42b29496769a1305a8451814eb7649582f9c1990d123a8180c14a3ce800bddb6d0de98259804d3297964063cd6b
theorem b509:Impossible (0x1800106200000000000000000000000,0x8022220240406000000000000000000000):=k 9 5 8 0x2565602528a0b1db4788d1aa57baa619d677683c10858eddcc0fc6030510c16b
theorem b510:Impossible (0x1800102200040000000000000000000,0x8022220244406000000000000000000000):=k 9 5 7 0xb6d944db25aa2f952a060c75b2a04e2a36bd7b2252d623
theorem b511:Impossible (0x1800102200000000000000000000000,0x8022220244406040000000000000000000):=k 9 7 12 0x1728427060ac0057a62a6990869659a95337266e50b1a03354a6608865940f79939345c0f06d9803b74e2c06623f1be76b9a89693b3c882a05f49e596db3f5234067e3467b911a04d6b2b
theorem b512:Impossible (0x200804102200000000000000000000000,0x8023220240002000000000000000000000):=k 9 6 11 0x1f9fccd2e77d966117e69995fdcfcf51870d1756d6b4e4691f51aa64cca680ebc46d7d981f13949d78287786474d17342452e72e780d8b
theorem b513:Impossible (0x40804102200000000000000000000000,0x8223220240002000000000000000000000):=k 9 6 9 0xeb618ae19ac89a704a13df692a0b3ccbdfc3844be8d6b51bc08a28f245c0ab05dac5691301ca9526749876a95b5829444d4b
theorem b514:Impossible (0x844102200000000000000000000000,0x8263220240002000000000000000000000):=k 9 6 10 0x10957d0f4a7aa5c68663d29e04a1ce488c373e7eadf2a7d1715f1d162aa535c162b4e9cbaf64cd10c120cdb6bd29603
theorem b515:Impossible (0x40000804102200000000000000000000000,0x8263260240002000000000000000000000):=k 9 6 9 0x33244e1a37204cca97434c8377251bb4a580cd486658b82b1654d320229c0c46ed41c03d6aac2d3b39a4d8b28316c9057274152a4c3548332e73952226797a1254bdae0b
theorem b516:Impossible (0x1800804102200000000000000000000000,0x48263260240002000000000000000000000):=k 9 4 7 0x1b92291af5ee58b9531cb33ec9add1c5362
theorem b517:Impossible (0x1000804102200000000000000000000000,0x48a63260240002000000000000000000000):=k 9 7 10 0xb584245f65e8d3399c8498ed7201f57834bbee588060cff24c3480dac76c1e5462f72008ba2c93d4c99e76b15e08ab24e96ea274449eadac87c92be53445cd89934444ff264a261c244bb0dad4b
theorem b518:Impossible (0x804102200000000000000000000000,0x49263260240002000000000000000000000):=k 9 4 6 0x1e4568920b14f5ea92edc4e4d7803
theorem b519:Impossible (0x40800112200000000000000000000000,0x8023224240002000000000000000000000):=k 9 5 8 0xa543f4b3365f0dd3f69861405b344472e0b5349a54c35ac46b021a5bb352ae26fb6ef62703
theorem b520:Impossible (0x800112200000000000000000000000,0x8063224240002000000000000000000000):=k 9 7 10 0x3c81e76ad5a60e74cf2a4038cc1f0614d56b500e634e98edc1b0fc9d7c1031a69b409e18427040e866348157e58596d3c52a1214897f1a58a7cb2daa7b0c668d2cb4e60a57a52dac352e19a33
theorem b521:Impossible (0x40080010a200000020000000000000000,0x8023224250002000000000000000000000):=k 9 5 8 0x364b28cc4500541a75a5655c55e8e52b038a7735b2e5c02181eb
theorem b522:Impossible (0x400800102200000020000000000000000,0x8023224258002000000000000000000000):=k 9 7 12 0x2e6c91814a0c983c2be014915046053a997304a1696b2ca124346073cc558f5ee393279c8a414a6284493579d0f144b4a6ac919964f245b3208cab551055fb28c109502299e52f7aeeb
theorem b523:Impossible (0x440800102200000000080000000000000,0x8023224250002000020000000000000000):=k 9 4 7 0xb691190afc5c844d46bd6d6a35eaeb
theorem b524:Impossible (0x40080010a200000000080000000000000,0x8063224250002000020000000000000000):=k 9 4 9 0x2c6f9fa4858a9e84e466410d1ebab
theorem b525:Impossible (0x408800102200000000080000000000000,0x8063224258002000020000000000000000):=k 9 4 5 0x1cac42bd4e1307cf39cd1113
theorem b526:Impossible (0x400800102200000000080000000000000,0x806b224258002000020000000000000000):=k 9 7 13 0x1c88dc9a442e756d46a2a774f509224174ba7f64d99041a55e098bc1b75b24ab06d1645d0d921cf2a2d220cc11b05bd23379b44c7f5296d12f0c9dc94b2579ce68b62cab9c8e7ebf5793668bc32697758d3
theorem b527:Impossible (0x800000400800102200000400000000000000000,0x8023224250002000020080000000000000):=k 9 5 8 0xf349855a92ada62b0cdc1a93268aa5583319b03
theorem b528:Impossible (0x400800102200000400000000000000000,0x800008023224250002000020080000000000000):=k 9 6 13 0xfca2559e76b21a9ddf6c103319a44e319b03cca32b94dfda431c1a96d2ac19c0e27f4c567b9e4899e74f405b487759e76b2dd8a55690cb93dd1bac8939a24624d70232adb3b5df3
theorem b529:Impossible (0x800000400800102200100000000000000000000,0x8023224250002000420080000000000000):=k 9 6 8 0x2b74a982c72a454df2d9ead529c6ae87e349baad2ac69dcd4e62a7288cb73c0a649724cdeaf6b
theorem b530:Impossible (0x400800102200100000000000000000000,0x800008023224250002000420080000000000000):=k 9 6 10 0x37375335c823ab6bafe96d222ad560fc0642e7692a115d70b649a4eadafe9b6d19b8a45f579e173dda228671ebf234eebc5dacb76a34b89344f75ca882ae6682deacc81411b5df3
theorem b531:Impossible (0x800000400800102200000000000000000000000,0x8023224250002100420080000000000000):=k 9 6 15 0x36b9380f049484bdef552bcb29e7d5ae449a9f6549ab31b59d82ca8a4cc4669b552d5f550e737bb885549aa198d3d48916438830a659da52a7371036b
theorem b532:Impossible (0x400800102200000000000000000000000,0x800008023224250002100420080000000000000):=k 9 7 12 0x3269129439a502eb19a34dadf6bed2266530ab3c9131c8e60453bacb6b85a81b5aa8d0af2228d81759e76be27f4ca6837528045cf39c7a1a5d6791a413d6d65bb149064d1d18558cdebd488992da175ca429b5df3
theorem b533:Impossible (0x100000800102200000400000000000000000,0x8423224250002000000000000000000000):=k 9 5 10 0x3b6051daf6cd3089a7b5bac86b9e037009a908ce8c9b210e72da5dc19a33
theorem b534:Impossible (0x100000800102200000020000000000000000,0x8423224250002000400000000000000000):=k 9 6 10 0x34a2d61a5e043ca5e143a643604e6050dab24a64ab2485186fb4a9a1b204d4bb9a8ddad46dd623a560e76e7252b06233
theorem b535:Impossible (0x100000800102200000000000000000000000,0x8423224250002000420000000000000000):=k 9 6 10 0xd297f5e0424956600c3caf3a3a53576983f24299d3a560a3599a008a5dcd337dc88abbd0d2eb34ed623
theorem b536:Impossible (0x800000000800102200000000000000000000000,0x108423224250002000000000000000000000):=k 9 7 9 0x2d6a8d81dd06689c9f3d494e0be5dacf29539c3a50e905853c9aa798d4acc875e726481831a67906290a788082902257d5e4d31b14c92bce1695e4ca2dab45b2952e5409b539cc1fa14b0743
theorem b537:Impossible (0x800102200000000000000000000000,0x800108423224250002000000000000000000000):=k 9 6 13 0xc6997fbb891e8d79e5a9e085af6a5a608e9e00a6f9e24a6e4e9ee70634d5796985594d525a61f24a6e07acb9a5739d3a9592658eb588cd3d7be56b06236b
theorem b538:Impossible (0x280800100a00000000000000000000000,0x2220242000000000000000000000000):=k 9 5 7 0x951a453ad56eadb3c6b8ac1864252b31a4b8e86b9acd69d5cd5035b8ff2c563
theorem b539:Impossible (0x880000280800100200000000000000000000000,0x2220242800000000000000000000000):=k 9 5 8 0x4a69b3a50f324ac193903c9456b3b1ef1c33612b1ae535b5b9d36063aff7a625643
theorem b540:Impossible (0x800000280800100210000000000000000000000,0x80000002220242800000000000000000000000):=k 9 6 8 0x173506ab335a4329a22f284d39f2a304433557ae9494f011a90d63b442921e880d123997612b
theorem b541:Impossible (0x800000280800100200000000000000000000000,0x80000002220242810000000000000000000000):=k 9 7 11 0x89d255af3a5e48f15d8f66294ade69354f7a3a83374ab314f371daa49ced7c64301c361bbfed828665348e5560d3e7b45943a98d60c75e397058a49cd29fedde2911e948272c67362b39a0cf1993
theorem b542:Impossible (0x100280800100200000000000000000000000,0x800000002220242800000000000000000000000):=k 9 6 10 0xeaa56514d4d9256e735aab5e21e984da02009a8d35b61b9a3c71ad6691ef4547192a137483301ba78801712b
theorem b543:Impossible (0x281800100200000000000000000000000,0x800100002220242800000000000000000000000):=k 9 6 10 0x9cf29770236d4200c6bda9492db2f146f80b9f65efecf0c1264c06fb5cbb3146e7c00990f338870876a271ae2bd57a3e4464ac0c9acd060801b8d18daf40364901bc55c604dab
theorem b544:Impossible (0x280800110200000000000000000000000,0x800100003220242800000000000000000000000):=k 9 6 9 0x1173d13268a537c990ebacdc1f2d7023e668a770e11f6852f794d32729524a635f137cdab9647257a694e5ad4a5ca549e8e0463956603
theorem b545:Impossible (0x680800100202000000000000000000000,0x800100003220252800000000000000000000000):=k 9 5 11 0xaaa422cba818e49376b41acc2a15e9c1ad0695ee49cd2d26da588e5952d2ccd0843
theorem b546:Impossible (0x680800100200008000000000000000000,0x800100003220252802000000000000000000000):=k 9 6 10 0xedebd280c4628548dbdce222d09acdb6953815619e24e6fb796dde2542654d995bdfe5d386439c866cb62b0ccc8529464e2dcb
theorem b547:Impossible (0x680800100200000020000000000000000,0x800100003220252802008000000000000000000):=k 9 5 6 0x72990569b6aa6484c55cf424512b0cd8d5e756e3
theorem b548:Impossible (0x680800100200000000000000000000000,0x800100003220252802008020000000000000000):=k 9 6 12 0x28d239b088af150e7a439204bf2dc57fe546a13e9a730e5ceea6eb73615e0be1789dd0695766702ac16c9321870544bdae274a741cd6ea35986cdb245ed692d3
theorem b549:Impossible (0x280800100200000000000000000000000,0x800100403220252800000000000000000000000):=k 9 5 9 0x1dadc06251d79cb7128468bd921a33b489c803307ca94e11b192d1135a5388cb
theorem b550:Impossible (0x2200800900200000000000000000000000,0x82220242000000000000000000000000):=k 9 5 8 0x94035f2a644a978b3012a639ae1698199501b160982e6a08729620b76491006e3
theorem b551:Impossible (0x2200800100208000000000000000000000,0x82220a42000000000000000000000000):=k 9 6 7 0x116a0d8ac66b5735090a051d6095ff463c996391a8462e0af78a3166357b992c7a962270c643
theorem b552:Impossible (0x2200800100200020000000000000000000,0x82220a42008000000000000000000000):=k 9 6 11 0x73418745931a75f1715a92a9aff2d5c2b101ce8134c9bbc30c0312b073904b895d0f5615b9c32152b02643
theorem b553:Impossible (0x2200800100300000000000000000000000,0x82220a42008020000000000000000000):=k 9 4 7 0x2cf1f1535a9b1b8d2
theorem b554:Impossible (0x2200810100200000000000000000000000,0x82220a42108020000000000000000000):=k 9 5 8 0xc5b145e3753639a7090a337fe15619004dc52a029b8cb2ea84a5ab097b45ed6db74b
theorem b555:Impossible (0x2200800100200000000000000000000000,0x82230a42108020000000000000000000):=k 9 7 10 0xcc55cd70146af56b2edd98c5aa5dbd8c8799b0e1b25ce28d6b819a55cd1ab6cedfa4735089443026bcd46d5382891aa962f52a3dad5fe64bb0cb82bc32a3850a009a21831998edfca8f09965ced514134005026d164376783
theorem b556:Impossible (0x200800980200000000000000000000000,0x2082220242000000000000000000000000):=k 9 6 10 0xbcfd304480ed2145c96445005c968b784570725fd1735daa72e1114b4476d3391bdc4211530ab9cf51739c8892d17af9a22603
theorem b557:Impossible (0x200800180300000000000000000000000,0x2082220a42000000000000000000000000):=k 9 6 11 0x52c1eb334235659750172e4652a46bd3308846190cb0f2b52e9539e569fbfaba4ea60ef5d8ce9daa2834a8a5ff3764e7a88b9cbd603
theorem b558:Impossible (0x200810180200000000000000000000000,0x2082220a42100000000000000000000000):=k 9 6 11 0x1974eb225c98a416688fd54404ccb548171efcc148b34664b47bb03214e562c4ad52649a23ab306e35e88eac521cd12c75603
theorem b559:Impossible (0x204800180200000000000000000000000,0x2082230a42100000000000000000000000):=k 9 6 11 0x5983d15ac54a47990c3367ca1e15719dac568a4b612a640659f6981d3ac8ed80cde4b6db0794b3721ab0799731cd1f6921ab01803
theorem b560:Impossible (0x200800180200001000000000000000000,0x2086230a42100000000000000000000000):=k 9 6 12 0x22ac2a33c4994d58be1aacbab1cd668724c31da945ce36c0db3893a2eca9e3204f26f3732645ee580e6a85cb1fd3d674ec3af41145d43b6868d12a973ab06117b923ed3d603
theorem b561:Impossible (0x200800180200000000000000000000000,0x2086230a42100001000000000000000000):=k 9 6 12 0x23361456586a4ca463e4e9e4d3ae8c2e63953b091a42c65c52c56ce5c54b9fb580c162a69a9875467bba964b4b98adea73c72acd480743
theorem b562:Impossible (0x40200810100280000000000000000000000,0x20822202c2000000000000000000000000):=k 9 6 9 0x37287d885b183bc822cb2fca6919be588c006a769b398163576b7983de2680fb2a5810cb
theorem b563:Impossible (0x200810100280000000000000000000000,0x420822202c2000000000000000000000000):=k 9 7 13 0x1b68bc2802ad52f5630dbd90221735e564a946ed41b4cb7219397cbb2766dcd72579d5112df2a1135c9a160d85e69cfb3bc6af293a6c9026c901ca5c98354a3325b822680d5204ccb64cd635be7035433
theorem b564:Impossible (0x200c00100280020000000000000000000,0x20822302c2000000000000000000000000):=k 9 4 6 0x39a0a95832b2a36db800860abda
theorem b565:Impossible (0x200c00100280000000000000000000000,0x20822302c2000020000000000000000000):=k 9 6 11 0x1d98cc53b3fe46d666eaa01fe6f930640a009a667290a5100767839c8517be0ec8f7fa51a4d49b65b5ef637ae538a4ceae9c021734501f4621599810abacc27eb51be41539d8c4b
theorem b566:Impossible (0x10200800100280000000000000000000000,0x20826302c2000000000000000000000000):=k 9 6 11 0x4af5160947ba280d99ea972c3d6082234635427680e8cada95d0f72a369ebcc950130e779aa3318fa648d6618da6655d97673430b9a8366e945a801570a2289a874d8c4b
theorem b567:Impossible (0x80000600800100280000000000000000000000,0x120826302c2000000000000000000000000):=k 9 5 8 0xe37f8ccdcbd6735080c4a41a04de979caca5b9b3332f5ee6c809873
theorem b568:Impossible (0x2000000600800100280000000000000000000000,0x800120826302c2000000000000000000000000):=k 9 5 9 0xea0dc56892c86bb4e933788ce67ca6c949812d39aad0ee6cf1aadd2f35ee443d2b753642013
theorem b569:Impossible (0x2000000000000600800100280000000000000000000000,0x20800120826302c2000000000000000000000000):=k 9 4 7 0xe57648dc9a60a9c2a138a0979364b94b99b3
theorem b570:Impossible (0x600800100280000000000000000000000,0x20000020800120826302c2000000000000000000000000):=k 9 6 11 0x836558f82151086cda6a77f13543e5a0c4260d068137db27971eb2ca5f79066eb7784f363d27394e0e661b7c6889e1c9af33254dfe5a9504c09d53
theorem b571:Impossible (0x200800100280000000000000000000000,0x124826302c2000000000000000000000000):=k 9 4 6 0x5a1c0dae584dc3887acc84b66b
theorem b572:Impossible (0x200c0010020a000000000000000000000,0x20822202c2080000000000000000000000):=k 9 5 10 0x15b668af50c7ce48b26528d723606793cc24cea9a73
theorem b573:Impossible (0x200c00100202000000000000000000000,0x20822202c2088000000000000000000000):=k 9 6 9 0x1a922803539a5a27678339a35946352be2e730073c455ce60116d53e34e7e6946b8004d798397b708f623c8654b0228457ad999e688aa968899e9553549372aa51af89913
theorem b574:Impossible (0x600800100202000000000000000000000,0x20826202c2080000000000000000000000):=k 9 7 10 0x1f912e3a1012c5a20c9cd46cb845ce4c7b27245b14e6a37392e6cccb29ca5b4a7311d1752ad4e25305ba912c19d5314a53ab53b434f5be5988af5ca6288b5e693710664dd56990d7a444cb399a2d17abe2dcb
theorem b575:Impossible (0x200800100202000000000000000000000,0x24826202c2080000000000000000000000):=k 9 6 10 0x96aaf93104b6cb45228a7a449e469ab12c88a5ca5ca3699096a7352d36a330597b995caaa7692252c97289b8a46bda72e8b4514e57d5a6d32ecb505265a5694f8b
theorem b576:Impossible (0x80000200800100200002000000000000000000,0x20822202c2082000000000000000000000):=k 9 5 8 0x3922e4a1cc468722bdcb054b0da5e7491a2afa227494bc399d325a1342a5e071ab
theorem b577:Impossible (0x200800100200002000000000000000000,0x800020822202c2082000000000000000000000):=k 9 7 10 0x229425ca19a34036ae1da2222c0dab3c0998d01c568373395c004c1c2be55e3244b04898d674d158b32f7a24c985002971b72f1672db378d462d46ab529f1609226575024469469a24c14f6ac113a5204560a31bbc301cad294f954a7c5d53
theorem b578:Impossible (0x200800100200000000000000000000000,0x20822202c2082002000000000000000000):=k 9 5 9 0x2d2bcac9138da3df280313378cc50a72bc2608de4cd27af8b
theorem b579:Impossible (0x22000800100202200000000000000000000,0x202220242000000000000000000000000):=k 9 5 9 0x4adf2df21346a3792ba669be51f475352f4240ea6a5f246427edf7a1a1086e371569c24cf6b
theorem b580:Impossible (0xa0000800100202200000000000000000000,0x2202220242000000000000000000000000):=k 9 6 10 0xc9e8a3dec683360d95a067f39c8df6fb11b6402339c8d385a27e8d1308eb57ce8669e5527408b
theorem b581:Impossible (0x80020000800100202200000000000000000000,0x82202220242000000000000000000000000):=k 9 5 9 0x4ac310110d8b7b869bb44b6e9a10524580c16a284a5da8cf8b
theorem b582:Impossible (0x80000020000800100202200000000000000000000,0x80082202220242000000000000000000000000):=k 9 5 10 0x7227460660eba8d42113d11529cef109c3b23d08bf9a325408a9b603
theorem b583:Impossible (0x80000000020000800100202200000000000000000000,0x80080082202220242000000000000000000000000):=k 9 6 10 0x349d0d2a594d34dd32666a35b92260266a5a95aedfa81c703c70ebc5bd49f2b5e0e9a268fc590d5582deaaa59b3
theorem b584:Impossible (0x20000800100202200000000000000000000,0x80080080082202220242000000000000000000000000):=k 9 6 12 0xdca3cdf972b5aff6813e5e0031becd75a0a5060a914dc55a2d64593334c3e288744ce2d4b6b34b83a71290d653548e8a69331a706cf36f034c95d3421821d33
theorem b585:Impossible (0x28000800100282000000000000000000000,0x202220242000200000000000000000000):=k 9 5 8 0x397380b60e0c1a3a7c4a371f0be8ac003b525125e6dd3e4e2b04116b
theorem b586:Impossible (0x220000800100282000000000000000000000,0x8202220242000200000000000000000000):=k 9 7 11 0x251bf2b9a7c13305a9cd16ad1374e493e581a2594d1539c906774b64987e241a6ce06a1f65e249a4c9528e981799a6e84b627ca94f96aed5a50cc97cf927cb65caf5ed465817990dd4d6ece9ca5cf878e79c2d27ecf1d9f2933f1ac4ceb
theorem b587:Impossible (0x8000020000800100282000000000000000000000,0x208202220242000200000000000000000000):=k 9 5 8 0x19376b92b465af0c8e9bbc120392c16a9374f247bb5334a568b72bcc992f00743
theorem b588:Impossible (0x8000000020000800100282000000000000000000000,0x8000208202220242000200000000000000000000):=k 9 6 9 0x2244fae0331c38f393d13fdc168f3b1b158249d6d5ae38960b7003311f2c92b8240c327192e3902045ade66985a9c5a1d4174cc93243a26719fad2b
theorem b589:Impossible (0x200000020000800100282000000000000000000000,0x8008000208202220242000200000000000000000000):=k 9 6 11 0x133578a5e6688d11ef0b5794314c931bde2abe7ca6b424a7385a4cdb69324993ef923deb9a9927b5d8d62f4492092c97825ca52a829049c6890cec6b
theorem b590:Impossible (0x20000800100282000000000000000000000,0x8208000208202220242000200000000000000000000):=k 9 6 12 0x38d5a42d26661d5e6d328ab3cd68c36498def1ca2d2484c4653433ac9f68b56a8e434c9ed68952ebc4be491355f808ca6e519312c16c9e7b70091d2576a64ed7450c6b
theorem b591:Impossible (0x28000800100202000002000000000000000,0x202220242080200000000000000000000):=k 9 5 7 0x8ba409b3cdb778ebc0d168ce1bc13674cdd6a5605bf8b898ed839d7e501d53
theorem b592:Impossible (0x220000800100202000002000000000000000,0x8202220242080200000000000000000000):=k 9 5 8 0x4370e2553499c2d0abbf4b6cd27490fc02575c0c869b3
theorem b593:Impossible (0x8000020000800100202000002000000000000000,0x208202220242080200000000000000000000):=k 9 5 10 0x15aba5222d91269ced39a01d19d640eb57525fe4526cea94321a944364ba103
theorem b594:Impossible (0x8000000000020000800100202000002000000000000000,0x8000208202220242080200000000000000000000):=k 9 6 9 0x43401e479a92d62fca1612d060900dd69d78a521e62305a07aaeeb44ea5a334c0e8679a25500eb4081385d6e983888ae4b
theorem b595:Impossible (0x8000000020000800100202000002000000000000000,0x8000008000208202220242080200000000000000000000):=k 9 6 9 0x29b07ba1483006a4acad12d6175c1c86f5643419c9629aa01d154f8ad86a9452d70b698736a9c674674cf247d1acd97588cf345ea87360e03041530e9b4dbad2b
theorem b596:Impossible (0x20000800100202000002000000000000000,0x8008008000208202220242080200000000000000000000):=k 9 6 8 0x17b66b890274e4cf52437413ec48d9e957f41bbdd311d1dd0d7a9fc8dedd2212a84d335a37f2655712c868d703
theorem b597:Impossible (0x80020000800101202000000000000000000000,0x202220242080200002000000000000000):=k 9 4 7 0x3c6a0d2b1a35c9098c4
theorem b598:Impossible (0x20000800101202008000000000000000000,0x80000202220242080200002000000000000000):=k 9 5 7 0x2a6c0bbf42021ba20f7b5d8a319d836354b3a44dd25d653b
theorem b599:Impossible (0x20000800101202000000000000000000000,0x80000202220242080208002000000000000000):=k 9 6 12 0x54d35a6209e324621a60aea69b8129532232eba83083818ff4290093cd0a414cc5375c5304ea9eab8c8b3c85e248057b0269b1347f3488537af5e7a5ccd6080122fa4f1933
theorem b600:Impossible (0x20800800100206000000000000000000000,0x202220243080200002000000000000000):=k 9 5 9 0xe358bedf8b245e02d1dd82b139a60b6e9db8d7a50cf03275e9722133
theorem b601:Impossible (0x20000800100206000000000000000000000,0xa02220243080200002000000000000000):=k 9 7 10 0x18b2405b243a5a66de16d8d627b5b8d23dc6ed7a269ccdf10b4eb36fc58b678e24c89cab8f1a4c99c305dc942de6b769e9643706dd0ced49d6e5ea6487504dc6f50e86728fe6f8926224d2133ae14ec6b
theorem b602:Impossible (0x20800800100202010000000000000000000,0x202220243084200002000000000000000):=k 9 5 10 0xc54da69b4525a69b3546e85bcd1a3ad4b49b644e63064b489d8dc3af38433048cc4b
theorem b603:Impossible (0x80020000800100202010000000000000000000,0xa02220243084200002000000000000000):=k 9 4 5 0x499561a2d4d76a339546e03
theorem b604:Impossible (0x20000800100202010000000000000000000,0x80000a02220243084200002000000000000000):=k 9 7 12 0x9b518a59986e095adc026483588c26a91e6d6e466c1103b7325a84e113c92d6434e8536e847f94a695d8dc496dd25752d2653b1aee9a324a41cd6e42233610dd29160b5caa3369c733616a7829dc2758d704c52b4c77a1a449a29d34a454a5a6a68c851bf06a3
theorem b605:Impossible (0x20000900100202000000100000000000000,0x202220243084210002000000000000000):=k 9 5 8 0x1a516ad25ec305aa43a7f91a6a6436094b88cb6a
theorem b606:Impossible (0x20000900100202000000000000000000000,0x202220243084210002100000000000000):=k 9 7 15 0x1a9a2f0c69a2475c9346b97cd28d04ca3b73b83b8d2e4dc4849aad9220c92c34b4dac0c849e358e434cb6ad263592b03a2f305c94137e4a87245a51b4ad86c24cf6b4a19aad3a26f348541e9706abc15d096bc8192518c1c65db
theorem b607:Impossible (0x20000800100202000000000000000000000,0x202320243084210002000000000000000):=k 9 7 11 0xd3729a6ad6536e86b70434a68d695956ab5dd344a5383a08d5ae09b4d6ca96d902674c51beeb4dab5a8db2346dd788ba4c88e5826f3657c7ca1f142799a4e8d4bcf86f8322262504cd716699acd1c753da21a94741af49e28d78c3f244b6a703
theorem b608:Impossible (0x20081800100200000000000000000000000,0x202220242002000000000000000000000):=k 9 7 9 0x637a81939f1f2e203b2ff2591ac9294d4325ad0659e3ee60f83844b8ac1044649b5c1f280fc6f905019960abc450678da986d06f982b13fa1aeac876341bf50dfa58a35ca37a531321cac0dab
theorem b609:Impossible (0x20480800100200000000000000000000000,0x203220242002000000000000000000000):=k 9 6 10 0xe6810f314ed59951adffd9fe68a0c73d9974db349f8dae399d4daa3738a6fb5d2dcce6ef3877cc47bb62bce483732e5e4b887f06a72d2b
theorem b610:Impossible (0x200a0800100200000000000000000000000,0x603220242002000000000000000000000):=k 9 5 7 0xa6a977ca33356ab274f566a0cf73d464d5534e990d2b
theorem b611:Impossible (0x120080800100200000000000000000000000,0x623220242002000000000000000000000):=k 9 6 10 0x69716b778dcee7935b8e4d14e68568424e36da6800c70f4db6b5553798ae332c4e1913bad2e371c8e9ee5499912b0e2da69dfa46ad2b
theorem b612:Impossible (0x20080800110200000000000000000000000,0x100623220242002000000000000000000000):=k 9 6 9 0x76d9eccd1aae36da54de36629f1349bc79cf992f989d334df53e036d32ea423453be9edb53835a2c0f89a33
theorem b613:Impossible (0x20080800100200000000000000000000000,0x100623220252002000000000000000000000):=k 9 6 11 0xe552ef923c0ea4ac569beccd1aae31192de1ba1984740e0e6b56230ca06a4aef99e418979a9d2c6b726b7023256a7128e54e81940e0477cc2b
theorem b614:Impossible (0x20000800108280000000000000000000000,0x282220242002000000000000000000000):=k 9 7 11 0x97a74290183b45b24cde87319f92e3aaa78b8a35d8d5e2d372df24a1dd79816bdc877c0a5ae668cb0f0a34d4f8ba67caa7ae66b0ed4e2d56481c3ac51ac06ccf967833fa2925f744c9169da877fae0b
theorem b615:Impossible (0x20401800100280000000000000000000000,0x28222024a002000000000000000000000):=k 9 6 10 0x74f51ad6bd26b110b3a1a5e6a9266e478cc42ce8d9e24dcd6cf22a09abe4a16741ce325cc19ad5ee596bfa8c6204b
theorem b616:Impossible (0x20001800100280000000000000000000000,0x68222024a002000000000000000000000):=k 9 6 10 0x49327c9e4bbe0d1a6cdc446b8115e8d55140b973079cc36b5e97e50137204c1c179359394f4d920b5ab4ac143baf0cb0536e8896d4d6b
theorem b617:Impossible (0x80220000800100280000000000000000000000,0x28322024a002000000000000000000000):=k 9 4 6 0x44c502de25ad16e5f4344ad01041d3eb
theorem b618:Impossible (0x2000220000800100280000000000000000000000,0x8000028322024a002000000000000000000000):=k 9 5 7 0xe553f89128c562c361d3025e60e340c3ae63
theorem b619:Impossible (0x220000802100280000000000000000000000,0x208000028322024a002000000000000000000000):=k 9 4 5 0x12091af2fcda2ccd263
theorem b620:Impossible (0x220000800180280000000000000000000000,0x208000028322224a002000000000000000000000):=k 9 5 9 0x6a4e839f469a087c13eb09c2d3a265f206aa84c53c3
theorem b621:Impossible (0x220000800100280000000000000000000000,0x20800002832222ca002000000000000000000000):=k 9 7 11 0x72d6458a45dbccd76e02e674d76aed19ddae025da2d4e65c5acd315f404c66f08c97352f738775a2730a48cfd1852173dce0ce9f2880261b5112f0537ce6b560b70173b295e2d6b19a7b4b9ee7098cd2e5d34222786a5d33
theorem b622:Impossible (0x10028000800100280000000000000000000000,0x20028322024a002000000000000000000000):=k 9 4 7 0xf275d6a72cde297c7ef1403
theorem b623:Impossible (0x10020000800100280000000000000000000000,0x20828322024a002000000000000000000000):=k 9 6 10 0x3801e4e56355b78954faf46a28f3c1a568a3df0ea4cc80fd031489a277cf92f5d2b2f1e7640714e871929bf5e4d3af15ce7bbf252fda7c9a2cc995aa9926bc9562b44c50d0f3c1853
theorem b624:Impossible (0x2000000020000800100280000010000000000000000,0x1020028322024a002000000000000000000000):=k 9 6 10 0x34fd25e290a72a343dccfea54e57439c8f0297ca6f9a5c19f95f5fcd13a338fcc76b5168091588cd263
theorem b625:Impossible (0x20000800100280000010000000000000000,0x200001020028322024a002000000000000000000000):=k 9 6 11 0x114a7e01d1235f4b583f434a58279627535f814fac66892f06b3aeb28a53f0069ccc4ad5a02d626346339a289f46d0c28f931b33
theorem b626:Impossible (0x20000800100280000000000000000000000,0x1020028322024a002000010000000000000000):=k 9 6 10 0xe56bd562bce46458a59d00979ca9532d6b7db7c348122be5be740b54335afcd86b12f89580e5275c08635f9822806b463
theorem b627:Impossible (0x220000800180200000000000000000000000,0x282220242082000000000000000000000):=k 9 7 11 0x5aad2a72fbe50f17ebdca951fb3c047f587b61b7cfadadd6c6416b57498b9ad68d25c26a592d10644b6fb1da6584d9985395ca3a68db2669a05cf46ddfff6e0ed4b7222ef214a1f46cc67bc5cd2ccbe6f96605703
theorem b628:Impossible (0x20000800188200000000000000000000000,0x200282220242082000000000000000000000):=k 9 5 9 0x14f2d3762e75accd68d1d41364d90de8b1372cd69d40c15ae344b9c6ad20b453ae8b
theorem b629:Impossible (0x20000800180300000000000000000000000,0x20028222024a082000000000000000000000):=k 9 6 9 0xdb44e29c511eb36da37f28375241964119bf5f5675c13f5b49d1d50d8274e6aa95234d9fc1191396934986b6534fb6851d703
theorem b630:Impossible (0x20000800180200040000000000000000000,0x20028222024a182000000000000000000000):=k 9 7 11 0x2a4cf5510887205f38aed7af05ba481885510a5e562925c14369a7469ba372022908df3137282868b9a563cf9295c183b682d41516f96608dc8d498d484750341a45dc46e214b16629c5d6689df04dcbeb
theorem b631:Impossible (0x10020000800180200000000000000000000000,0x20028222024a182040000000000000000000):=k 9 6 9 0x2338396a31e48879ba419a5739800f57431481f02339cda7d929de09dcd1380c9af315040c522dc7945853
theorem b632:Impossible (0x20000800180200000000000000000000000,0x1020028222024a182040000000000000000000):=k 9 6 10 0xa4c1d38870e524ef4e201dbe3a2d15062d173c648032fa366a95dbd5af3ecd10731ca90c6c1233649ad038f32a8ba1a6488d81b46b11b2d8cd1614e99d13
theorem b633:Impossible (0x20000802100200008000000000000000000,0x2822202c2082000000000000000000000):=k 9 6 13 0x5cd06271149b43314cf954940f2632e64a534b8759aac979a268fc59b04b028eb365c49912cd87931b0d3294067535594e7a807824b
theorem b634:Impossible (0x28000802100200000000000000000000000,0x2822202c2082008000000000000000000):=k 9 5 8 0xd539b900734d419b339ca72a993304b975c17e645d4d4e28366f3498892eec141110703
theorem b635:Impossible (0x20000802100200000020000000000000000,0x82822202c2082008000000000000000000):=k 9 5 9 0x7e6ca8bf291e97f2bf3a05ce93ac804cd23628e54183df2987a92caf7d2cb26ce4b
theorem b636:Impossible (0x20000802100200000000080000000000000,0x82822202c2082008020000000000000000):=k 9 5 8 0x8c8b0011f63488779113395a599a7a309aa0d9b264f10d348728f4b
theorem b637:Impossible (0x20000802100a00000000000000000000000,0x82822202c2082008020080000000000000):=k 9 5 9 0x22027287b2d6659aa77995a0322f1539a32ceaa16c072a1070335b211a9cf4b
theorem b638:Impossible (0x20000802100200000000000000000000000,0x82822202c2882008020080000000000000):=k 9 6 9 0x11348935c48d84cd2d484dd2ea6b91b3b9a0d5099d4d506cda69113be9709374103fa773beda2575f550f03d023d43a4d3ac125bb266134c8d9a4dd488d4e65bb25e56a92c677a5f13
theorem b639:Impossible (0x22000800100200080000000000000000000,0x2822222c2082000000000000000000000):=k 9 5 10 0x1552a56e5e65f414c325b802b9739cbf089d664b11a137e9f12f81503
theorem b640:Impossible (0x2000020000800100200080000000000000000000,0x22822222c2082000000000000000000000):=k 9 6 10 0x45d581a2c052cf235a33ce8dd1eaa96d5a2600d4e64f6ae6806493222fa3686234b863dc91029ce6ca4bc513b5013028d6b19b64947e1a42ba8f8b
theorem b641:Impossible (0x2000000020000810100200080000000000000000000,0x20000022822222c2082000000000000000000000):=k 9 5 8 0x668340c43354d1cc0d6bb4037395b82818d7e00d2bca
theorem b642:Impossible (0x2000000020000800100200080000000000000000000,0x20000022822322c2082000000000000000000000):=k 9 7 11 0x6e4892a5dd164b5511a3854b6ac1925e0ad6023310dd10a184e6888d018d6291195c56e906f83e918a15294064654b0a7494e5252ba483374a9d81106b11ee41ba73968b8228319d3
theorem b643:Impossible (0xa0000800100200080000000000000000000,0x20020000022822222c2082000000000000000000000):=k 9 6 10 0x169d73ca72798cf514eb4e30cd302c8d34583138fc22689c14202d7d173049d68d25fa2b4ea874d5cadb28ae4b
theorem b644:Impossible (0x80020000800100200080000000000000000000,0x20020000822822222c2082000000000000000000000):=k 9 5 10 0x1a4d2fca08c2e6c2b28fd1d35a527e113458117d4d5ae4b74adebb4e9a8f578b
theorem b645:Impossible (0x20000800100200080000000000000000000,0x20020800822822222c2082000000000000000000000):=k 9 6 11 0x1d3b95e68912c392a44f022798acf2d5813dc8662a003089a317ce5ab92c06794e45e595ada94b45290046c019df29772212ee933de88c21489a733a62378b
theorem b646:Impossible (0x20000810100200002000000000000000000,0x2822222c2082080000000000000000000):=k 9 5 10 0x1528de8250a689285ce54d834c3222a76b69a5c9561ed66599e87e6895a0aea3
theorem b647:Impossible (0x20000c00100200002000000000000000000,0x2822322c2082080000000000000000000):=k 9 6 9 0xcd11011448536663351265d2918c3a4c1d4889c16234d8979e48ba3387b8d37e8688988dcb19a37a2b96a3
theorem b648:Impossible (0x20000800100600002000000000000000000,0x2826322c2082080000000000000000000):=k 9 6 10 0x64af723ee9323ecf3d50e64dc1687278a269ee581b3edbf4627d096d354f00d35cb2cc9f442cc9fa4d80968c6b
theorem b649:Impossible (0x20000800100200002000000000000000000,0x2826322c2482080000000000000000000):=k 9 6 10 0x4b7008dcac972be96b552eedb44e44f68c806098393186ed7b36c86b49a274a5904d0be0754c9578890e68995911372f32fde9225034a72d9705a2eb1c90116cb55b0e5701f9e8e2b
theorem b650:Impossible (0x22000800100200000000000000000000000,0x2822222c2082082000000000000000000):=k 9 6 11 0x3cd12d20c85745eb33cdd23cfcc5794c3a4c5113fc98d8ae4b19ac08999b3f8b34e9e1c128ac13a5346afa9a24bbed11333658cda6e443a6d358ea90044f6a6b31b15ad3
theorem b651:Impossible (0x20000800100200000000000000000000000,0x22822222c2082082000000000000000000):=k 9 6 12 0x19bda816c56895a01c5865a84ef366838fcfa95684d5aecb47a86688524959635a2b5fc535458289a3853f33ccb8aa2dd86f3748684a4b6ac66d0e2e111a2cc284680e6b4e7a3
theorem b652:Impossible (0x200000080800180200000020000000000000000,0x20202220242000000000000000000000000):=k 9 5 8 0x1299a0047a4807a64b40bd00094c3295a280011d64cba52682a57aa680703
theorem b653:Impossible (0x200000080800100200000022000000000000000,0x202022202c2000000000000000000000000):=k 9 5 8 0x6219a38845a9580c123537857248e1c4a2b
theorem b654:Impossible (0x200000080800100280000020000000000000000,0x202022202c2000000002000000000000000):=k 9 6 9 0x1f2957c3ca5190d3171b56f802746456c902233c46d4a35725a2ad72d2e35257f5a2c0eca5603
theorem b655:Impossible (0x200000080800100200000020000000000000000,0x202022202c2080000002000000000000000):=k 9 6 10 0x3a60ebb56b042a6fe26a7660c52269f0e4d68b6cb1ad164ffa3c80daf455a04c0e2bc674b7e6e90ab120a366d5cda4a8dc86b04c0ceb
theorem b656:Impossible (0x200000080800100a00002000000000000000000,0x20202220242000000020000000000000000):=k 9 4 7 0x115382749a94f32a37284ebd8d764d703
theorem b657:Impossible (0x2000000a0800100200002000000000000000000,0x20202220242800000020000000000000000):=k 9 5 8 0x12aaa64e68011db2406929a2b972ae348634a3
theorem b658:Impossible (0x200000080800100200002000000000000000000,0x20222220242800000020000000000000000):=k 9 7 10 0xf2943c96ec55c6d71331a358ab560d4a0af13fa72b408fa0c6c0cb76c9cee35c97994222e34a8187d4a23e8805bb4ca2947a10f6b89a3d9a18d603b5a135e9864468ac931201d011826494c321901c0d8b
theorem b659:Impossible (0x200000080800100a00000000200000000000000,0x20202220242000002020000000000000000):=k 9 3 4 0x3f29dfc24d8083
theorem b660:Impossible (0x2000000a0800100200000000200000000000000,0x20202220242800002020000000000000000):=k 9 3 4 0x20de9529a8
theorem b661:Impossible (0x200000080800100200000000200000000000000,0x20222220242800002020000000000000000):=k 9 7 10 0x1b29b7a886834696e6ac5503560de272923a5205f332f334205cfc576b89a66808be7158add236d266e08df294db22bb5c4cb73d3c3e96fef90301dcd25e92b8d0157592bd009273dc810cbbe78537ee8f40192a125321826845e090dc40d8b
theorem b662:Impossible (0x200000080800100a00000000002000000000000,0x20202220242000002020200000000000000):=k 9 4 8 0x726cff19df88f31586d71a2990676360683
theorem b663:Impossible (0x2000000a0800100200000000002000000000000,0x20202220242800002020200000000000000):=k 9 4 7 0x1573c9355afb2950004218d6599a62a83
theorem b664:Impossible (0xa00000080800100200000000002000000000000,0x20222220242800002020200000000000000):=k 9 5 9 0x53d8124059a69c123ca0ca7a37c90877348073
theorem b665:Impossible (0x200000080800100200000000002000000000000,0x800020222220242800002020200000000000000):=k 9 6 11 0x22b8404b7a8860b43837b562a80cb25a4725a94cc68df7c11ca60715fe4189420e46b031592ff4c543b96ec36f13ecc04a025a98d603
theorem b666:Impossible (0x200000080800100a00000000000000000000000,0x20202220242000002020202000000000000):=k 9 4 6 0x13374b170359644fd24e6e346a00313883
theorem b667:Impossible (0x2000000a0800100200000000000000000000000,0x20202220242800002020202000000000000):=k 9 4 9 0x66c86b829115ab12408b2ad5ca89643
theorem b668:Impossible (0x200000080800100240000000000000000000000,0x20222220242800002020202000000000000):=k 9 4 6 0x2122a55cd038e99a0486941acf2b43483
theorem b669:Impossible (0x200000080800100200000000000000000000000,0x20222220242840002020202000000000000):=k 9 7 11 0xacd354e519392143f1825a978d413d01adb24b5a9d443eda3483fc8d22a0dab92d5455560679413415d24e7f4ee760949a5bbe268c0be62ae749b0362dd2c24fe56a001183431ae2b
theorem b670:Impossible (0x200008000802100200000000000000000000000,0x20282220242000000000000000000000000):=k 9 6 9 0x99209966644599279be3323669922361a6486de802896439e7aa279b126c9086d3538406bc668b85d148b15d06ce8b
theorem b671:Impossible (0x200000000802100200008000000000000000000,0x28282220242000000000000000000000000):=k 9 5 7 0x9362ab911609d1a2d348966c51b4d2272d0db4494675f2e17362ad1722e8b
theorem b672:Impossible (0x200000000802100a00000000000000000000000,0x28282220242000008000000000000000000):=k 9 4 8 0x84a71d09fc9c26cc4ccf322
theorem b673:Impossible (0x200000000802100200000000000000000000000,0x28282220242800008000000000000000000):=k 9 7 13 0xece8224a520869a541536417535a6e120ba9aa36dbc3fa773bb1e913884aeb93013a582486cb7fb8968c9648d9f1304e10d8db4d9c369b0584d06e946de56896ccd18245df37c824dbe8c26c55b3049100c5708246c82d8b
theorem b674:Impossible (0x200000000810100280000000000000000000000,0x20282222242000000000000000000000000):=k 9 6 11 0xbcaa5ce65c50d2a5cb2bd1a67a5f40968f95ad68b156ce121b468a9b580e326474ca6aa3f32c40331b672ba8e9caa27475498feb
theorem b675:Impossible (0x200000000800900280000000000000000000000,0x20282232242000000000000000000000000):=k 9 5 7 0x11748873e8d76db0c1d3bcee4c7f4996afd525ad7aac42cdcfd660ca0b
theorem b676:Impossible (0x200000000800100288000000000000000000000,0x20282232a42000000000000000000000000):=k 9 6 10 0x96c2db1b6c0df3f59d3954608acd0ed86347590ca7189aed3acafa246d4a4f35ac16288fb2b2a94e7998cd6fd705c2d82fa4622409c2da1c4d25bcddd283022d4f3ee64b599dc02502e603
theorem b677:Impossible (0x200001000800100280000000200000000000000,0x20282232a42008000000000000000000000):=k 9 5 8 0x635af8a74c568d1294a9718132e46d25caa2d6bb565ba331b4da0b8566603
theorem b678:Impossible (0x200001000800100280000000000000000000000,0x20282232a42008000000200000000000000):=k 9 7 13 0x227f913709b320fd566fa3dcb3701aa46946d151ad1bd92adfd901bb334c16137c9727203666bcdd2895afb693e261a719e5206bb3046ba266933daba89680050fdf8e4b31b078656bdcc900fa992b51d615a75956b340eb5b5873
theorem b679:Impossible (0x200400000800100280000000000000000000000,0x21282232a42008000000000000000000000):=k 9 6 10 0x6cb1f1346b1392f496d9603955ab676ad5196aa675472facc6b178da018b74b8fae0b74d1f352bbce3294c018ca6fdf2a23b618debc48d464b5c2d66467b8c45c0e6db76b01af3
theorem b680:Impossible (0x200000000800100280000000000000000000000,0x421282232a42008000000000000000000000):=k 9 4 6 0xb58c98c0faa616b34e8e542680f3274e0b
theorem b681:Impossible (0x200000000800980200000000000000000000000,0x20282222242080000000000000000000000):=k 9 5 9 0x11697192946a5004d691493a75125be4cb11ca6692ffac97ea0b
theorem b682:Impossible (0x208000000800180200000000000000000000000,0x20282222a42080000000000000000000000):=k 9 6 13 0x33c05b817bce8ef294b598d74833dac522e23ccf12330198d0cbd706250abe503e50b2c36d3e58b2e5163b69bf4dc0e5c75b4dd9804d5988dda2e39743056954b99ad0aa04472d9903
theorem b683:Impossible (0x200000800800180200000000000000000000000,0x8020282222a42080000000000000000000000):=k 9 5 9 0x185e8a42e71901642e68f73349599293345dfb334b5d0ce6d05a829ef49fe78466113
theorem b684:Impossible (0x200080000800180200000000000000000000000,0x8020a82222a42080000000000000000000000):=k 9 6 9 0x11756898b0a620344c7df15589854f354a863ef9e3498c4d10ad534792e511a81ac39d255b831ca8ea04333
theorem b685:Impossible (0x200002000800180200000000000000000000000,0x80a0a82222a42080000000000000000000000):=k 9 5 8 0xb9bec54fd6d68b408eded7aa0971cda27141cd5384d8b
theorem b686:Impossible (0x200000000800180200000000000000000000000,0x80a2a82222a42080000000000000000000000):=k 9 6 10 0xccaa8706badbfde781cac81362d980e66a9432a60917c5220712fda026635f2235648d72e87c5f5dae370eef9e2fbee9ed2ab16a3
theorem b687:Impossible (0x200000000810100200080000000000000000000,0x202822222c2080000000000000000000000):=k 9 5 8 0x950be14bd1875ab725b65caa83045a06a8bc5a982df0c4e3f3
theorem b688:Impossible (0x200000000c00100200080000000000000000000,0x202822322c2080000000000000000000000):=k 9 6 9 0x9923d33fdf5604f3e498c278a45913953c98d460e1542cd1bf2819a39c99ea99e419058970356b29d3e019873
theorem b689:Impossible (0x200000010800100200080000000000000000000,0x202826322c2080000000000000000000000):=k 9 6 11 0x237022e04ca8226ccc1c3916990e6242344bd7268948b92ec2692fd1132edeac578cfb6fd0d1d7db4f2638501a6779a6605f3fa9e6395ee89227828b
theorem b690:Impossible (0x200000000800100200080000000000000000000,0x202926322c2080000000000000000000000):=k 9 6 9 0x4b032ac6b90ef257251301a2d14f114ebc9a99aa3172a5cd564b01c8d9efcb45f6dfa3ae0416d5822215f8088f2b05cb972a0b4e609d3c140c268809a031ae2b
theorem b691:Impossible (0x200000000810100200002000000000000000000,0x202822222c2080080000000000000000000):=k 9 5 10 0x904d0d8fda365260fdbc68d844cccd68525f9507ad3252943faaa6c9561a546697e7a3
theorem b692:Impossible (0x200000000c00100200002000000000000000000,0x202822322c2080080000000000000000000):=k 9 5 9 0x448295b1f0036ed66c83d17e88b870d8e5b4d69ac4f88c4090e05635a3
theorem b693:Impossible (0x200000000800100200002000000000000000000,0x202826322c2080080000000000000000000):=k 9 7 11 0xc9461912e0f972b25cafa5af338096b6d11913b9a440e689102580f53a27ba6568060de698d2661cd780e57d0966c4c8d6d58e602eda102a986d72ce6e52d401282c36b1fc434c012d12158d68e2b
theorem b694:Impossible (0x200000000800100200000002000000000000000,0x202822222c2080082000000000000000000):=k 9 6 10 0x46f2d022457f9a3aa706d5e6dc39126bcce6dd2f8b74cd051e4ab4989896ab5922799c23b38b72e168963c5c3c54ba53ce16bb8012dab11a0b643425cd7a3
theorem b695:Impossible (0x200002000800100200000000000000000000000,0x202822222c2080082002000000000000000):=k 9 6 10 0xccb26cb8bcc9b1dbcad12f28113e0735c249b9b215125a5c06acd395022b69b036829a6b132cf1659601c69ac5cab69bc5a589356837956bca8115f53
theorem b696:Impossible (0x200000000800100200000000000000000000000,0x222822222c2080082002000000000000000):=k 9 5 7 0xa48d4ad34d97c58268a921cd13ae35cd6091bc4f64fc04c0e2b
theorem b697:Impossible (0x2000800100200220000000000000000000,0x200020202220242000000000000000000000000):=k 9 6 9 0x536cf34e93573433759a26fb25a6f34a8e6e07615053da71925a801d3193ccb2509ba9a26d5d0ca689355ab32026592e28da24f892f0643
theorem b698:Impossible (0x2000800100300200000000000000000000,0x200020202220242000020000000000000000000):=k 9 5 8 0x6b65a9b1d2ad3fb92ecb28353639e6bb404de5378907cb65d8767f93054567d613
theorem b699:Impossible (0x2000810100200200000000000000000000,0x200020202220242100020000000000000000000):=k 9 6 12 0x14ac292a3b0d9daff38dd769d7a9dab1e6542dff9cad69a04e0cdda71cf329eab333fcc9764b546295e6a74c35014e19e6b3c59e58504cc16cf9ab1b5bb32546517fcbb187a9b1e13
theorem b700:Impossible (0x2004800100200200000000800000000000,0x200020202230242100020000000000000000000):=k 9 5 7 0xe69531eea638633603ac335b5316c4d5999cbc02ad8e48c153
theorem b701:Impossible (0x2004800100200200000000000000000000,0x200020202230242100020000000800000000000):=k 9 7 10 0x26b0d4041461360be8dd4a9f035d64d1d4998ac9f60d37a95e66b42899671592c6f784e94a7eac79a5504c564fdafe7b96292c264bb35dc80b221e364e344a5f094250c28d58274cf3636185398843da2658cd5d3644331cf3
theorem b702:Impossible (0x3000800100200200000200000000000000,0x200020206230242100020000000000000000000):=k 9 6 11 0x6a74fb56725c712e6d4f13a7200c87b901a339ba9d27100cd5097eaad60833d5caf1f6cb4a8c59782d5ad39135780ceeb7aac4a4dab59b09626e3
theorem b703:Impossible (0x3000800100200200000000000000000000,0x200020206230242100020000200000000000000):=k 9 5 8 0x6cd8da2199204bb0cbab56eccd5af7161d48784cd2e34066b4a898d5af3
theorem b704:Impossible (0x2000800100200200000000000000000000,0x200021206230242100020000000000000000000):=k 9 4 9 0x4ab5e636c9a92f324900e14e9b65ab2b
theorem b705:Impossible (0x20800100280200000000000000000000,0x200022202220242000000000000000000000000):=k 9 5 8 0xd2028e37d767170b45cd29462c724a0d9ba532e48b58b34a8e89c96d073
theorem b706:Impossible (0x20800100200200000000000000000000,0x200022202220242080000000000000000000000):=k 9 6 13 0xd3715e110d874e2523154f52442903ad1b372dd3c4b555f36910656914e99b372cebb519a6311ab791755f369a40116e5a0c36b5fc41b66bc622d4188d23e786c3ac469b2c7a3
theorem b707:Impossible (0x8000802900200200000000000000000000,0x200022222220242000000000000000000000000):=k 9 5 7 0x3cd2a21a373a385f3514a4cd4cd0a980fec8533
theorem b708:Impossible (0x802900200200000000000000000000,0x20002a222220242000000000000000000000000):=k 9 7 13 0xf9138b705c83cc095cad5108072e01286a4335cbd4d9d8110b947754ac8bc6c01c5939b65092c28136c257c384cacd0a9f289f733543759a4aef9a254b7d9168c6684db67caeaa5ca81311de686a3
theorem b709:Impossible (0x8000000802100200200000000000000000000,0x200022222220a42000000000000000000000000):=k 9 7 13 0x28551a88c236e50b1465cd1a89165a80daa99de5465c9e6f3588ab7484ceb6a87676761bac704cd4a0f44f3b1ac3c1de5482bde56b750182b559d8282e50f8bfca256f42267ab61d9af364baade65c4d72656008988d2a3ab51371aa6663
theorem b710:Impossible (0x802100200200000200000000000000,0x208022222220a42000000000000000000000000):=k 9 7 12 0x10aeb779398b947e22268d57470d54c21e0f0a870a74ba335d668b65429837ce8eee5ca190ca9aa91c28336870f53c7912818e99ea5126444e178b49a845a8183dc81099028709f67f346a3
theorem b711:Impossible (0x802100200200000000800000000000,0x208022222220a42000000000200000000000000):=k 9 6 11 0x5a984495781d9e14065156e992d451d126564740044c66c084a100ba92d172c946334a8a3878319a6157028f8b
theorem b712:Impossible (0x800000000000802100200200000000000000000000,0x208022222220a42000000000200800000000000):=k 9 5 9 0x1e4c6851aa60999e4c6a5afcaa1af34cc014a8f07ab4731c5ea4c113
theorem b713:Impossible (0x802100200200000000000000000000,0x800208022222220a42000000000200800000000000):=k 9 7 9 0x133011281460b0d260135e709806951b67478319ac455f41a6828f8b7553e88044fb3c14ee974a9c09af34cbae851e0de6a64abd22262360f4b87e22268cf2e479e231395cef94476a3fe64bb
theorem b714:Impossible (0x200000800180200200000000000000000000,0x200022222222242000000000000000000000000):=k 9 6 11 0x292c5948a8415259404cd38ad06f0a22d1b60130e6895bcb8b36550b63e4b29a8099285652974384c94992656ce556ba4990b05395d0f8b29a1410f9a1a342cea59b3
theorem b715:Impossible (0x280000800100200200000000000000000000,0x2000222222222c2000000000000000000000000):=k 9 6 11 0x29a592e357358a407b985ae1701d3956b225e709950249661af1cad743759ac074226736872b716b6bc269821873853a1b39db2b438cad6638b
theorem b716:Impossible (0x80200000800100200200000000000000000000,0x2000a22222222c2000000000000000000000000):=k 9 5 7 0x1cd9c8b8716f8dad3459e51d3149291ed9d24591b48f95d0d6b8b
theorem b717:Impossible (0x200000800100280200000000000000000000,0x2800a22222222c2000000000000000000000000):=k 9 6 8 0x1f26c9db438b85c3a2686e96a716ab6c312a84f80735aef2638f85e01ce14d9c2b16e6864b4029c5aae00e7c4d4b
theorem b718:Impossible (0x200000800100200200000000000000000000,0x2800a22222222c2080000000000000000000000):=k 9 6 9 0x79ab40a45a4793371a4ce3f6b45a359b1168fc79d117696b81c4f368dec50066d031c7c29d3a6683
theorem b719:Impossible (0x800120200200000000000000000000,0x200222222222242000000000000000000000000):=k 9 5 7 0x315143bc4d60c445b8c728329ab477c2a0c7387e271c13
theorem b720:Impossible (0x800180200220000000000000000000,0x200222222222262000000000000000000000000):=k 9 4 6 0x66467e136db80cc9150e99aa851849633
theorem b721:Impossible (0x800980200200000000000000000000,0x200222222222262000020000000000000000000):=k 9 5 7 0x9492a57393292c0f135883235a5e14c7681cb9b95a92c094355b39714b
theorem b722:Impossible (0x800180200200000000000000000000,0x200222222222a62000020000000000000000000):=k 9 6 10 0x297cd92914d5234de0f56af319bb5c5a2d2e0128f0ed51f029784c268aed05286aa470ced60b176fd3afe40c2983550a716ecc52f9d0a58314d1f6b8b7cdb7d143320380bcc8b
theorem b723:Impossible (0x800900280200000000000000000000,0x2002222222222e2000000000000000000000000):=k 9 5 7 0x2f3b901c2da218ccbb4432d56e9156e53761d26d4e763
theorem b724:Impossible (0x800100280220000000000000000000,0x200222222222ae2000000000000000000000000):=k 9 4 6 0xd5aaa629983470409f151329bc4036b
theorem b725:Impossible (0x800100280200000000000000000000,0x200222222222ae2000020000000000000000000):=k 9 6 10 0x114e17148076653568c001498a67a279e0dc6e2e46be79c2dd192cf7762d70b40743ccd81bf9a7f29ce19953cd56cfb4ecf8b
theorem b726:Impossible (0x800100200280000000000000000000,0x2002222222222e2080000000000000000000000):=k 9 5 8 0x39dce97c0a5f282dc0d5cd00c669822f80e98e57bc244f02d6397e1a72a8663b214f8b
theorem b727:Impossible (0x800100202200000000000000000000,0x2002222222222e2080080000000000000000000):=k 9 7 10 0x1cb84229e0e6788b8352d176846e0767999e6aba2a84580cf2608b9d311b35caa00d16582d71bf8d02d2268c8b5ae4691e2976fb5f17d93a03ad1d1dbcabb00e7489ab5957ca00e8359b3
theorem b728:Impossible (0x800100200200000000000000000000,0x2002222222222e2082080000000000000000000):=k 9 6 9 0xd36923423569a7126f161b56ba726b05bc40b69b9161c9cd379e7f99ee9cdabd18cd5ae3daa16a29166cd1b4d72ceb
theorem b729:Impossible (0x20000002000900100200000000200000000000000,0x200020202220242000200000000000000000000):=k 9 5 8 0x2e254c01774807498db9896098323660a5e65c5ce49486d5c543
theorem b730:Impossible (0x20000002000800100200004000200000000000000,0x200020202320242000200000000000000000000):=k 9 6 12 0x3256aceea9de02d651d39cd97253154de69d6a40455aea616b061b32c8330624d5baa0c39a9137c8f142965f438ac122eeb8375366e3
theorem b731:Impossible (0x20000002008800100200000000200000000000000,0x200020202320242000204000000000000000000):=k 9 6 11 0x1b32aa7956a52e52fccd2e3abe2e14d691c1885c291fcb60c35120c2dd9841e0d5696feb3b4cc1901825aadf0c05579b25e863da3203286593a856adc1b3
theorem b732:Impossible (0x20000002400800100200000000200000000000000,0x20002020a320242000204000000000000000000):=k 9 6 8 0x11699711a65d088cf964b39a6dc55c35013e24ae7334fcda6dd4c9b24cba1c2649e8897e6ac44a575663
theorem b733:Impossible (0x20000002000800100200000000200000000000000,0x20002060a320242000204000000000000000000):=k 9 6 8 0x1342696ed564979aa996abb5a2568e8636ced61e1528d9f15679690e877cc964b29c0ada3e5f159cd7094c9caf8b04f11b0e9993
theorem b734:Impossible (0x20000000020800100200000000200000000000000,0x200022202220242000200000000000000000000):=k 9 6 15 0x2158fa4f13412ac7ba91662a9be76877d8f083281875daa29a6ad7c5a345a0411ac4143628d10a00021b38b46e3
theorem b735:Impossible (0x20000000000800120200000000200000000000000,0x200022222220242000200000000000000000000):=k 9 5 8 0x2e4af124e26428eb041b2f0e4a8cf2eaa1b244b21d248bf129e92458e786e3
theorem b736:Impossible (0x20020000000800100280000000200000000000000,0x200022222220262000200000000000000000000):=k 9 5 9 0x2aad18be3e68f02d860c9a51326029c8da3a5051d4c603
theorem b737:Impossible (0x20020000000800100200000000200000000000000,0x200022222220262080200000000000000000000):=k 9 7 12 0xcd0ac6024e9c4149ce920c23f6a003a79b36a99a2d29bb59b207130413a40ea9e8d5a4d048120304857a3b1c8dd1c4cc9b2c6ea74e20aceba4b500853a6ea15a7e25516ba4a73ca44d80a06608519bd520683
theorem b738:Impossible (0x20000000000800100200000000200000000000000,0x220022222220262000200000000000000000000):=k 9 7 11 0x3cb4d414cca6f12d14d81d24eba4ade0c80836668a00bc2874e586e3372b29b8207cab5c5709ca30094ef7cf78090a6d5d252f5ae2f46aba75531bcc5264e14b283070a258532198d0a750a22eb35cbefbc320522429913e29daa414366e3
theorem b739:Impossible (0x2000000000080010020a000020000000000000000,0x200020202220242000200000200000000000000):=k 9 5 7 0x246c1f4024369a42013f746a3d49110150668feba5d490d324c209cc18294640e0b
theorem b740:Impossible (0x20000000000800100208000020000000000000000,0x200020202220242002200000200000000000000):=k 9 7 9 0x32d5c9e4b57149cc19209aa30cfd6336011f546ccd16d5349b0c4a424082ceb04c42d177c95654d33134c7f5c90a79b8cda6649320131bea739a51d2d0615f3950c992fe993317598df539c1643
theorem b741:Impossible (0x20000200000800900200000020000000000000000,0x200020202220242008200000200000000000000):=k 9 5 10 0xa6a520f110b254d9398a84dce62a55b5e433751532c33a3fda67c96734ad080c1a
theorem b742:Impossible (0x20000000000800900200000020000000000000000,0x200220202220242008200000200000000000000):=k 9 6 10 0x1d52fa047ce44f25408b47b960aa1462cc6a5f41f96355754acb3673260355ae0cb84552b5a0618e0b6cd853db2237e03053b932417a1ca68c10feb
theorem b743:Impossible (0x20008000000800100200000020000000000000000,0x200020202220a42008200000200000000000000):=k 9 7 10 0x1b20b659cf32a33963453bd5739b26cac7993271ca8d59677b0e0ab7c5a29de0d0e2b1bcd89b6435e731480567138f49e642868ef044815633c805638f73077cad257a2723de8739b380f39af3
theorem b744:Impossible (0x22000000000810100200000020000000000000000,0x208020202220a42008200000200000000000000):=k 9 5 8 0x2530785715dacbd686a873b682d28c16ef94b463
theorem b745:Impossible (0x22000000000800100200000020000000000000000,0x208020202230a42008200000200000000000000):=k 9 7 12 0x66606882d4cd02b6869461923d831866c8546b2cb8c298aed5364ef0a47caf06854d3686690e060cc1a35a65c799804be4476acac198346ba1e938500b43360b74c52d672868c2ad68d03103ca026798271af3
theorem b746:Impossible (0x20000000000800100200000020000000008000000,0x2208020202220a42008200000200000000000000):=k 9 6 10 0x392008f34134b80339d81575c2673073bc550d79d6532b53443b01923c16791ace62a19b2ce761d60bfe783bdb3447b19cfcc16aab4a7cefd9b1bac17fcf8b
theorem b747:Impossible (0x20000000000800100200000020000000000000000,0x2208020202220a42008200000200000008000000):=k 9 7 12 0x8a8b8db3b5e522f8dd60d10c5739a648ee9b1ce72b39af3a1f2738a7ac96739c97b59921638527c17cd359b434ea43d27a9da1ac1a435e78314b97d6849a4c05a430ad3a8db305ba98f8b
theorem b748:Impossible (0x20000002000800100208002000000000000000000,0x200020202220242000200020200000000000000):=k 9 4 7 0x26c54ac33eba59a6d21902c6334a6c0c2b
theorem b749:Impossible (0x20000000000800100208002000000000000000000,0x200022202220242000200020200000000000000):=k 9 6 11 0x566481ca4a10816315ea038cdd18d60f1056134dbd5028ea1435a395a14e1d24688bce689fae2b02c68b746706b23ee77e20ad462a5415519152a9fa866a821e8feb
theorem b750:Impossible (0x20000000000800900200002000000000000000000,0x200020202220242008200020200000000000000):=k 9 6 10 0x256811f73669c3d14ab4220d22902ab181c15a712595394e718a54c80395b1c172b5c96407ae36449f2429a2ad6895a95a94d643eb
theorem b751:Impossible (0x20008000000800100200002000000000000000000,0x200020202220a42008200020200000000000000):=k 9 7 10 0x6e73bb1e3c002963f983c00eb0ddd46b03d0f498adf0d43245eac96c3725b095acd1adc69325dc5b0d2dc358358b64e7729df4b1d65c712d056693a7d6c9ceee1925ce896006bcdb32bc59d15739d2798b5a285671155980cd3f5913
theorem b752:Impossible (0x20000000000800100200002000000002000000000,0x208020202220a42008200020200000000000000):=k 9 6 13 0x1ab17e80019210584d83fe8c68528d13e4846517906ab1435e6293a2d29c10a2f03215c178319ae70cad67453a646b09f5ea66f82c898cd62d0a7a4b141699faf8b
theorem b753:Impossible (0x22000000000800100300002000000000000000000,0x208020202220a42008200020200002000000000):=k 9 5 8 0x2d60866e8ec7a148192e531f995a7a9b1e6429002ba4cd0d6a3
theorem b754:Impossible (0x22000000000800100200002000000000000000000,0x208020202220a42108200020200002000000000):=k 9 7 10 0x2660411664fda2a0a68b9dce8b4a3b581a208f29c748d6a3cc9086f992195c0b7e85146706ba1e9364c1e3dcd36c51a2e550d12a56c0089a1e93e2f3214e1a11305c07519a3592b502b51af3
theorem b755:Impossible (0x20000000000800100200002000000000000000000,0x2208020202220a42008200020200002000000000):=k 9 6 8 0x14995b63d5d1048a41e6d8f6a87a4e93636b32a20b73a3d27c5a2d8f1b34fac989349815af3
theorem b756:Impossible (0x20000000000802100208000000000020000000000,0x200020202220242000202020200000000000000):=k 9 6 10 0x4c8575140465e8c570b5f156525f8d23f8497476b83016bc4433ca2ad56a00630267632ca702b
theorem b757:Impossible (0x20000000000800100208000000000020000000000,0x200020202222242000202020200000000000000):=k 9 6 11 0x1d3349dcc6b529fa126c8d9263403e22eec52654b49a74f8947a9d4f13a5d1fd763750388d6115f1267eb45a2b46f4e408ace8a34196449670c8100e60ab14951f2630ca0d1fd643
theorem b758:Impossible (0x20000000000800900200008000000020000000000,0x200020202220242008202020200000000000000):=k 9 4 4 0xafea4d72c532bf58a546e3
theorem b759:Impossible (0x20000000000800900202000000000020000000000,0x20002020222024200820a020200000000000000):=k 9 6 11 0xac365a59edd3ec6f53926e96e3a56b5eeb4f06f5270479d813329ab4a469a1df1ca578f700b4e999334c30d31314b040d524be8086ac067b7c8c3194d6aba155479ccab
theorem b760:Impossible (0x20000000000800900200000000000020000000000,0x20002020222024200a20a020200000000000000):=k 9 6 13 0x52d5ae8a91ce43eb31247b5ce658aaf3c1a5791e6bcb25a0248c4d2489cb2d26b8ce491865920d460ca4b4b
theorem b761:Impossible (0x20008000000800100200000000000020000000000,0x200020202220a42008202020200000000000000):=k 9 7 11 0xa9715511699fd22d66ea3851aa4a8feb47ca0711ab59d3885274a66851fd58cf6d9c6866a9e74e251b8d56f1ec3749a241bd911361b49061335e687b9a47dd6056ea4ce49baaa805a6893a00226abc5e9739016445e69e73
theorem b762:Impossible (0x22000000000810100200000000000020000000000,0x208020202220a42008202020200000000000000):=k 9 4 9 0x9daa5a21305a31f94066e81a5198
theorem b763:Impossible (0x22000000000800100300000000000020000000000,0x208020202230a42008202020200000000000000):=k 9 6 8 0x4581a02862dfb746c9d02994d31c166b178cd5ae13a20051c6499a0a1d351a646695e5374b413451e73
theorem b764:Impossible (0x22000000000800100200001000000020000000000,0x208020202230a42108202020200000000000000):=k 9 5 8 0xe501673cd1dd70715a28523685146eb05b567455b0019b9a381c6b21eae8d581e73
theorem b765:Impossible (0x22000000000800100200000000000020000000000,0x208020202230a42108203020200000000000000):=k 9 6 11 0x458bcd5ab9adcd81a21eae7315f3c3303449f8f1a4249d8de6d97ab610653586085140d74be2ce937cba52165c295f61074a142e49281acd3783
theorem b766:Impossible (0x200020000000000800100200000000000020000000000,0x2208020202220a42008202020200000000000000):=k 9 6 9 0x36485bf5421fa8e08417c9505b9491578a4f560b064cb18ad1f8916e8db28b746a345aa7a55a1334889c94164bb
theorem b767:Impossible (0x20000000000800100200000000000020000000000,0x200002208020202220a42008202020200000000000000):=k 9 6 8 0x106a81540e9b18d725d739af3a1a67e852a4518a549059137575e1e835355a132c634a30cd941783
theorem b768:Impossible (0x20000000000800100208000000000000000000000,0x200020202220242000202020200020000000000):=k 9 7 10 0x3c5a2b3c48375218ad853dd501d3e245a8b15e8d466a415984d0a4bf28936524066c9d3853584053cc9a4409a8c6bfce50983785273ce749fced1b982c9054adb1a575992b0150335b00ce0b
theorem b769:Impossible (0x20000000000800900200000000000000000000000,0x200020202220242008202020200020000000000):=k 9 6 9 0x2adf04dd5691c99674e7836c16486e249865ab38bb568e39a7c94e59c16f85a73983f41031e975fd725da2951b8c66957229db2541479cc6b
theorem b770:Impossible (0x20008000000800100200000000000000000000000,0x200020202220a42008202020200020000000000):=k 9 6 10 0x3559b88daa6790a514c45bf7d53b1acd72c16cd7acad1d107a4348ba5c5e8dd516a8de6ab371d26c131d6699678986af3d2cb3c459ea5e635e73
theorem b771:Impossible (0x22000000000800100200000000000000000000000,0x208020202220a42008202020200020000000000):=k 9 7 13 0xd4e0d1ae6693087e36c20e66ce669c28399b3449a410743d260d9f3334d2260d457c96ace8534868a8ba593339af3d4a4d5aca41a4d31a5ea54e35f17a9b3ce53965a59e428a1069980145035913
theorem b772:Impossible (0x20000000000800100200000000000002000000000,0x2208020202220a42008202020200020000000000):=k 9 6 10 0x1c93cbf3b7c2ba44c1a51acd31babae7375218aa0d2743454553a0f56c783d4d9c954eac41965441696d9538d644f546fd2b0638b
theorem b773:Impossible (0x820000000000800100200000000000000000000000,0x2208020202220a42008202020200022000000000):=k 9 7 11 0x57386ad5c2886cb9670799e608c3579956719560a8d357435e68a402855d162fd3a8ebfaa715d1c0ce6ea1505e0c53402855fe866d3751e8fcc16998231f16893a0853f06a9e00f351b8356113
theorem b774:Impossible (0x20000000000800100200000000000000000000000,0x802208020202220a42008202020200022000000000):=k 9 6 11 0x2d4b72160d5264c560aa075cee090d79d0d66adf147443acd438d38f53632ce9f9cc899e4550050a98aa051ab1d60bc1ea456af0290799927c9d2c6b8b
theorem b775:Impossible (0x2000000000000000020800100200002000000000000000000,0x20200020202220242000200000000000000000000):=k 9 7 10 0x254b864020a44050a9de4369b14bba7e0a429b96436df053462368713b74cfb116dd329bc4c585039d4d0a3122d5ad18971b652dccb85472bad4653569556f4aaa72ab4a711a3d572bac8b
theorem b776:Impossible (0x2000000200020800100200002000000000000000000,0x2000000020200020202220242000200000000000000000000):=k 9 5 10 0x3527343b9138aea9225e8c123582d7245b942e8484990d33c44d64345a27853
theorem b777:Impossible (0x2000000000020800100200002000000000000000000,0x2000000020200220202220242000200000000000000000000):=k 9 6 12 0x2251ba664bb5d023152afc189b9dc84dd695dad521055d1d1a3c3b7d827584ce38294c5b93f347b9846ccf2876ba38b15d3897c936614e56e859c052e5a13
theorem b778:Impossible (0x20800100200002000000000000000000,0x2000002020200020202220242000200000000000000000000):=k 9 6 11 0x9a3df9375eeaa814e1b4d0a557e25d1537c8215e86135f81436774e58a785d2add39684f368cd71f11c8c6850de42eb519a4d2e5d6742928ac72bac8b
theorem b779:Impossible (0x2000000002000800100200002000000000000000000,0x20200020222220242000200000000000000000000):=k 9 7 12 0x9a0026850f6d0d4273cc81dfb8f706864a14c5429b4a36e64b399492549da5185076ab00f435ae56e0da1e654614cad86cad0aec0240bdd5d70485362c578aebed050a9c6d7ef740a68d32eb65fd98cdc26a34add61242c1adb024f79c266b019c0a0a213
theorem b780:Impossible (0x20000000000042000800100200002000000000000000000,0x2020200020222220242000200000000000000000000):=k 9 6 10 0x116ce6bcc0b26791e6435e990d363979936153cda15dc6870d82405da6e13e9a2575dd362f36fadde2500be0a063709b16e4a3
theorem b781:Impossible (0x20000000000002000800100200002000000000000000000,0x2020200060222220242000200000000000000000000):=k 9 6 10 0x250a925501c240057291daa4ba4a8d3984d0a6e78151cb0943a9aa35ad564b32a364f2a8c29aaeae0c8719e0047e79588d51acc625004e3215f36a8f077503
theorem b782:Impossible (0x2000800100200002000000000000000000,0x20002020200020222220242000200000000000000000000):=k 9 7 14 0x1d9dbc46af1d974246cda3cbf048d819dac676d3606d16ef89a654f25b46cba5a609b7eb0d570710928c543b894962b27dd6c4c13a39795dbaf39e1ad12c864cec9512f367b56395a4cd1aa14e56a8dac46dd0940c2b
theorem b783:Impossible (0x2000000200008800100200002000000000000000000,0x20200022222220242000200000000000000000000):=k 9 5 8 0x749d0d39c52453a644e9297e57169952c1a237853104b
theorem b784:Impossible (0x2000000200000800100200002000000000000000000,0x2020002222a220242000200000000000000000000):=k 9 7 11 0xccd677be7129c4fa7836688f1c933d1b4b4c73a920eccc687395dbc5bc95d69912d89d2fd297e9a3266d10b188dba1221a94c46894d64344b398d70a5ea48b7dbb52d9b64d2e346232ca706fdabac2b
theorem b785:Impossible (0x20000000000200080800100200002000000000000000000,0x2020200022222220242000200000000000000000000):=k 9 6 10 0x5468f2b4952a0422dd363c99332dd6a973af6acdf78e423c1a8ae5a562cfb24731a35c96db5b3c435ed22f3722c2b
theorem b786:Impossible (0x20000000080200000800100200002000000000000000000,0x20202000222a2220242000200000000000000000000):=k 9 5 7 0x14d5e02d026536dbbe628e8235a227494a39f38b543
theorem b787:Impossible (0x20000000000200000800100200002000000000000000000,0x20202800222a2220242000200000000000000000000):=k 9 7 11 0x1578914a711d066d852f89a0dca53d1347b60538b3a18d3af034da17a5110a6b5b33249e5082b45b412988de20a6e3440bb1e847ce0a13cf9788894309aa9120e14551ad99c24682825e73
theorem b788:Impossible (0x200000000200080800100200002000000000000000000,0x20002020200022222220242000200000000000000000000):=k 9 5 9 0x95456b45ac5f32b4c6916c6d913a2a5615f33b58db74d98e525a2b9e978b3
theorem b789:Impossible (0x200000080200000800100200002000000000000000000,0x200020202000222a2220242000200000000000000000000):=k 9 5 7 0x60d9da479a686bccd27462e698a3a2d30a0e6335cf9c3a2d113
theorem b790:Impossible (0x200000000280000800100200002000000000000000000,0x200020202800222a2220242000200000000000000000000):=k 9 5 8 0xdb43d8536d9cc3263912ce6391244ad0739ac32e5d36d9615a2f3792e2053
theorem b791:Impossible (0x200000000200000800100200002000000000000000000,0x200020202800a22a2220242000200000000000000000000):=k 9 6 11 0xd2aaa7d4d2284c0bbd81371ced02e63428a5f13cdac5c4a491f74620a40e215305a69a0bc766c4f39a244e8ae2d998d0a73e72876ab594d81b33
theorem b792:Impossible (0x200080800100200002000000000000000000,0x20202020200022222220242000200000000000000000000):=k 9 5 9 0x23695198e4eb7785445426cc7292ce6d916fbaf2bece935bbe2390b3
theorem b793:Impossible (0x2000200000800100200002000000000000000000,0x202020202000222a2220242000200000000000000000000):=k 9 6 11 0x13b4283419e270158a8cdd2eecc194d31ab5851799a78b23ef10504b62699f605013676c8563503aaea2dba6536abf77bb7dec62ca77493cb16acc5676b16697015873
theorem b794:Impossible (0x200000800100200002000000000000000000,0x202020222000222a2220242000200000000000000000000):=k 9 6 11 0x2a9926828a7ad11fd6a1279090a0976fda8c84f65d08bce7535dbcf039534d35bb22dc78342a7ba2b10284b9dae039b1e1b6e99168ce686d0262ac41de877922dcb
theorem b795:Impossible (0x2000000000000802100200002000000000000000000,0x20200222222220242000200000000000000000000):=k 9 5 9 0x149b2eb851a6b96aa9575822029401ba643683960a5f41f9916397e4ad0a7c3
theorem b796:Impossible (0x20000000802100200002000000000000000000,0x2020200222222220242000200000000000000000000):=k 9 6 11 0x4275bf64db8297b862cab21a4481dad45d02352a48d51e076fbb5b4149c913474a81a134ca909e6cba609363d7728488d5489030a77fd19bac63e075348691207fcc8b
theorem b797:Impossible (0x802100200002000000000000000000,0x2020220222222220242000200000000000000000000):=k 9 5 7 0x1548f0a3f154290395b0086c1d89ff344857e3dd22847e0520773b
theorem b798:Impossible (0x2000020000008800100200002000000000000000000,0x20200222222222242000200000000000000000000):=k 9 4 6 0x13c439a19a4039257c013a3
theorem b799:Impossible (0x2000020000000800100200002000000000000000000,0x2020022222a222242000200000000000000000000):=k 9 7 11 0x5b8b594274cc960b701718aad7954304f674634635c886958a442244f426b6cd1d29e4d1e00c2adf70b59845e76dcd0187395038960a338b29a27039b3ba72ab537aaa539553e956f11bd1155980c86ab70ac8b
theorem b800:Impossible (0x200000020000080800100200002000000000000000000,0x2020200222222222242000200000000000000000000):=k 9 5 9 0xe5f300c9887cd1c32650711b165972560567942112371140062ca56a70b5024b
theorem b801:Impossible (0x2000000a0000000800100200002000000000000000000,0x20202002222a2222242000200000000000000000000):=k 9 5 9 0x5d984441a1af3a495306292da0e68b7719aedf49b66c157c089ba967686b03c91b3
theorem b802:Impossible (0x200000020000000800100200002000000000000000000,0x20202802222a2222242000200000000000000000000):=k 9 7 12 0x1a167da9562e137f85374c11bd8959952244f40284314c0d99aa88b62529e74e209a940381c4df3471da03756044da52c1691206e344d2959150038e441e687358552900a7a3
theorem b803:Impossible (0x2000000000028000000800100200002000000000000000000,0x202020200222222222242000200000000000000000000):=k 9 5 9 0x8a96d25188a7b7fbd610d5ae43589d8622aca6805563dc77503
theorem b804:Impossible (0x2000000000020000008800100200002000000000000000000,0x202020208222222222242000200000000000000000000):=k 9 5 11 0x3b43b891b3896aab8301c679666db70845cd343349b372fb3a3
theorem b805:Impossible (0x2000000000020000000800100200002000000000000000000,0x20202020822222a222242000200000000000000000000):=k 9 7 14 0x2aa95d2a8f0d22dc09a046082b43cd4b6ca9e02e8c9c2d3490d025dd40edf60dd29136e0014385a1cdbc81b068291982b495a9f4b740eb36204864346b04d9bd371a1cba45366e5b6d12ba81a13
theorem b806:Impossible (0x20000080800100200002000000000000000000,0x2000202020200222222222242000200000000000000000000):=k 9 5 6 0x9a79a1992dfe0a37924268dfe56424040c8b
theorem b807:Impossible (0xa0000000800100200002000000000000000000,0x20002020202002222a2222242000200000000000000000000):=k 9 5 6 0x15554399e7690b85199d4d424a445901c299b3
theorem b808:Impossible (0x20000000800100200002000000000000000000,0x20002020202802222a2222242000200000000000000000000):=k 9 7 11 0x41a6c149168342977b7398d22a4ade012b3495e4129431c811556b11aae0361a48b52e168940ea9dab656adf62a074268ae1688bb50a6634011e1481b33554a6cc0b7dca68e02021304f11b2e9f13
theorem b809:Impossible (0x800100200002000000000000000000,0x20220222222222242000200000000000000000000):=k 9 5 10 0x5500478a682108aeb148b1542f729a0004dd202e886ff322e06390bc698b4608dfc3
theorem b810:Impossible (0x20000000000002000800900200000020000000000000000,0x20200020202220242000202000000000000000000):=k 9 6 10 0x23202328de829139babaa97b96137d84a6fc4ac1ce72806ac19de4c2d719a09414664ab96e3
theorem b811:Impossible (0x20000000000002080800100200000020000000000000000,0x20200020202220a42000202000000000000000000):=k 9 4 4 0xd5a02b00c9d4d73c137c62d2b
theorem b812:Impossible (0x20000000000002000800100208000020000000000000000,0x20200020282220a42000202000000000000000000):=k 9 5 7 0x1e62a68329cec02550c74ea9d3c00cf5606b443
theorem b813:Impossible (0x20000000000002000800100200000020000000000000000,0x20200020282220a42008202000000000000000000):=k 9 7 12 0x3672838894a19ae344a538d27f96bf38a372f5c8335a21c26c6e279ba4b3691284719ae30e7434da9c0c865abd4d8d2bdc9850b58cd2bf2b9564d92f0c829b8f8b25b2509a1a50a9770a72ab5c4d53440c63373690f36c0d894783
theorem b814:Impossible (0x20000000000000000802900200000020000000000000000,0x20200022202220242000202000000000000000000):=k 9 5 8 0xdb6ef0c990de840646458c495a8c106eb49463
theorem b815:Impossible (0x20000000000000000802100200000020000000000000000,0x20200022202220a42000202000000000000000000):=k 9 7 14 0x1808966e637ca5350b9b943ca9a8d5804491c682855f73033c98cf234a3d270b0d84a2e40f730751cf3a18cd2aecc5574a56a32cb05bd28c7c5aaa9251a48e0b74b71a35852558b51ee54faacce078351ae4cc13a2c0a1a54aaf34f45a6435a8eeb
theorem b816:Impossible (0x20000000000200080800100200000020000000000000000,0x20200022202222242000202000000000000000000):=k 9 6 10 0x2ee8971053a6bb8902a198648f621813539a13156ae2329a0a1adf22ca49733a5b16bfda25cc84ba5e6b0a7ca3129c0fb3679a750ad2b
theorem b817:Impossible (0x20000000000200000800100200000020000000000000000,0x20200022282222242000202000000000000000000):=k 9 6 10 0x34d3c9e4e9a97152528b5a2d5a72ec6799da047cc0b660cd874f9428a5c2e5716499a0a392d643
theorem b818:Impossible (0x20000000020000000800180200000020000000000000000,0x20200222202222242000202000000000000000000):=k 9 5 8 0x3e702a8538b14db200519982a58714ab38b59abcc8b19bb4403998d0a0dabc01d1e4aeb
theorem b819:Impossible (0x20000000020000000800100200000020000000000000000,0x202002222022222c2000202000000000000000000):=k 9 6 10 0x3c911a6866901831ca5f94b5c58959c32016852b58334f166912d06a2e581321c8dee4a7f982a57ce0f4d96b94e85354983437c804672484cd2eb0322eeb
theorem b820:Impossible (0x20000000000000000800100200000020000000000000000,0x20220222202222242000202000000000000000000):=k 9 4 7 0x3e60e470cd1c5847c071ca48aeb
theorem b821:Impossible (0x200000000000000802900200000020000000000000000,0x20000020200020202220242000202000000000000000000):=k 9 4 6 0x1d96669c8a095426c331a063acd256a3
theorem b822:Impossible (0x200000000000080802100200000020000000000000000,0x20000020200020202220a42000202000000000000000000):=k 9 5 7 0x4c9518a55cb951a51baa5f735c67b57835956d913d0000a5703
theorem b823:Impossible (0x200000000000000812100200000020000000000000000,0x20000020200020282220a42000202000000000000000000):=k 9 5 7 0xa951675486eb3cc892bd523a2469c15743856f863f3
theorem b824:Impossible (0x200000000000004802100200000020000000000000000,0x20000020200020282230a42000202000000000000000000):=k 9 6 12 0x116cffc89c26d97acdf2b4a744f9f98049a1ad1c110e12f92a6a343f30cb55929d89840c6fbaa35c2356349af0f394e2798cd807951eac16eccab
theorem b825:Impossible (0x200000000000000802100200000020000000000000000,0x20000020200020286230a42000202000000000000000000):=k 9 6 10 0x146832c3b1aa4780792acf254c3f215b1cf315ad7ad0034c0ebc933a6c793052edb64ab0272b51214a0b4a38045af3
theorem b826:Impossible (0x200000000002080800100200000020000000000000000,0x20000020200020202222242000202000000000000000000):=k 9 5 7 0x2ab4f91611d09ba86508e4434aea69b1c61348f8c7103
theorem b827:Impossible (0x200000000202000800100200000020000000000000000,0x20000020200020282222242000202000000000000000000):=k 9 5 8 0x1d335c4098af53a46cb1a2d8a81d4dd753359b169b6df6fa2046dc26f9ba6e443
theorem b828:Impossible (0x200000000002000800100200000020000000000000000,0x20000020200220282222242000202000000000000000000):=k 9 7 12 0x16e951f8848d8f9c06ca0aa14a6759e2ea7cbc46c71d6d9a5a655b8d1274c5753e50afa201b1c7499a5a6c34c9b0af05a85c48867b5a6a5664ba68b448d8fce569b7e272ec6e96c82d21813acab1a97b98d32e8781f24712e4b
theorem b829:Impossible (0x200000000000020800100200000020000000000000000,0x20000020200022202222242000202000000000000000000):=k 9 6 12 0x9cb1e84221cd5314ab254694775d4de229e045a94dd6f90687c43344bba2a68b40012e98baa10c32b5f194b630481032b46cf8ae887a3149971e2cd026434a9a26deeb46e3
theorem b830:Impossible (0x200000000200000800100200000020000000000000000,0x20000020200022222222242000202000000000000000000):=k 9 7 11 0x9db17b534d9ae568945f8cdf33b601d33da744a9cdb30a2973b51343e2c3214725ac8659213437eedc02ca8f965496cd6b1cf3199032c909a0a4aeebaccadb14be23a02472e495dd739eab24a064292895824e9d57412d4ed9ad763
theorem b831:Impossible (0x200000020000000800100202000020000000000000000,0x20000020200222222222242000202000000000000000000):=k 9 5 10 0x112295ae54329ba0015f2900437e60d552b8b15722abad32404b
theorem b832:Impossible (0x200000020000000800180200000020000000000000000,0x20000020200222222222242002202000000000000000000):=k 9 5 9 0x10828d591a748c3c18ac002fa002f364b0e2e192da0e67b7e6f12f0c9d24050e4aeb
theorem b833:Impossible (0x200000020000000800100200000020000000000000000,0x200000202002222222222c2002202000000000000000000):=k 9 6 12 0x12b62fe29ac6ef912e234d1c2825c54ce8b8cd66e3367343a6655a64051c4b898b078b6b21ba4323584d5ad1606335a2ac1d5509ad10eeb
theorem b834:Impossible (0x200000000000000800100200000020000000000000000,0x20000020220222222222242000202000000000000000000):=k 9 3 5 0x3e5c41c88d2e2eb
theorem b835:Impossible (0x80802100200000020000000000000000,0x20200020200020202220242000202000000000000000000):=k 9 4 6 0x3544fcad4a792c1a1de48fa562d2b
theorem b836:Impossible (0x802900200000020000000000000000,0x20200020200020282220242000202000000000000000000):=k 9 4 7 0x3e54a736ce829e08106f094270ad663
theorem b837:Impossible (0x802100200000020000000000000000,0x20200020200020282220a42000202000000000000000000):=k 9 6 11 0x10a0198eaa17bbb7850a333e4d8f226550293ce87c94531a8e4b142b59463513ce1466a8f09c2b33e2d554f8219acdc66e1351e0e56d1fb20bf39513d051af3957ef1951e0c8b
theorem b838:Impossible (0x2008800100200000020000000000000000,0x20200020200020202222242000202000000000000000000):=k 9 5 7 0x15713419a1865d93c71c59cd5e11c4b6c9b3
theorem b839:Impossible (0x2000800100a00000020000000000000000,0x2020002020002020a222242000202000000000000000000):=k 9 3 4 0x22d6c87312ba
theorem b840:Impossible (0x2000800100210000020000000000000000,0x2020002020002020a222242800202000000000000000000):=k 9 4 7 0x1374978ae8b7c84a18a9b146d36548663
theorem b841:Impossible (0x2400800100200000020000000000000000,0x2020002020002020a222242810202000000000000000000):=k 9 4 5 0xaa94aa0c7e21395a63
theorem b842:Impossible (0x2000800100200000020000000000000000,0x2020002020002060a222242810202000000000000000000):=k 9 7 11 0x21a97c95d78ca13a9a64a3fc9b1afb2206369a9deca29a6d8dc26d5ee4a1ce8e534d9dd10ef9f8d4e5945026c609ba2dfcac96d369a65a652f062f3049b0c643e5025d1b1c624c96c93e6864ba7930d8a330f9a1c495a53
theorem b843:Impossible (0x20800100200000020000000000000000,0x20200020200022202222242000202000000000000000000):=k 9 6 12 0xb54fc7bb739a29a1f107305a20669533073746f962c4b349b323ea78f349b31563c574625d8e57438c53a0d234a3d54aeeb
theorem b844:Impossible (0x200080800100200000020000000000000000,0x20200020200022222222242000202000000000000000000):=k 9 5 8 0xcf3739b4d9689334958b341bbded9159262915ab92d162b882b
theorem b845:Impossible (0x200000800100200000020000000000000000,0x202000202000222a2222242000202000000000000000000):=k 9 7 10 0x25a6e526969b5f494efc582416d00e2d38af4f499ee995e759a182ede4ce2f53a712cd963fcc2f15963429a392db35aae79b70e1c29a259b049f2f1071112cd93586d661b1cb85acc14e0c5273447804b0a643
theorem b846:Impossible (0x800100200000020000000000000000,0x20200020200222222222242000202000000000000000000):=k 9 7 12 0xaa14d3910e6eb95b17cd065698644f4e68b438e5864061e178ba1392bdf845cadd3897630489ed8636dfe8b569cb45f3a19a68e25c46355c06912c2990d5598aa45e64807371c8d13a3a352448377716fb6cb64ab5611775953
theorem b847:Impossible (0x2000000000000802100200000800200000000000000,0x20200020202220242000202020000000000000000):=k 9 5 8 0x45116ec485aa8801eac57ab95aa857262a90cd863
theorem b848:Impossible (0x2000000000000802100200000000200000000000000,0x20200020202220242000202820000000000000000):=k 9 6 11 0x337525912e684341ba0de68cd8212c66a0c7f774dd429d48899b66ce6ccb30a830a6a3752c89681f9b8d700c12d66334d89cd26b9775f1af2144fb2d26833290643
theorem b849:Impossible (0x2000000000020800100200000000200000000000000,0x20200020202222242000202020000000000000000):=k 9 6 10 0xe98a5a68d58bc12d5dd6b919ac3b24c9313255a80e7ab34dc73911adf52c5a028559850fc4182788d975d434d0a7e763
theorem b850:Impossible (0x2000000002008800100200000000200000000000000,0x20200020222222242000202020000000000000000):=k 9 5 9 0xb3480aed3849530ea378b365d3d543e9105e7b5aa63
theorem b851:Impossible (0x2000000002000800100200000000200000000000000,0x2020002022a222242000202020000000000000000):=k 9 7 13 0x12aa256af315b097997f9b2b1b58ae5eb49463fced10367e4996729d9ac29d746651910f32e30e77cd126523588c7b3be35f4b15a0712b6c624e120b6c6e992e2a54cb3094d54c257a530f4ce6a6686612908fcd5803
theorem b852:Impossible (0x2000000200000800100200000000200000000000000,0x20200022222222242000202020000000000000000):=k 9 7 15 0x567bb90dc0a4ca6e06a652f344ad5266a1966016b64cb4cd1ec660943bd96911dc2046c66329ef3d4d9d0566eb69b61c624cd5c12dd694e144f23a2d30837014cd586c57158c66dd38c2b
theorem b853:Impossible (0x2000000000000800100200000000200000000000000,0x20200222222222242000202020000000000000000):=k 9 7 11 0x994c851c642178813f90385169b574b1596628af4e5d633656b73a4f1f493a695e510d3a0334198dea0623d40c69a94ca7739fced5733512614944e6693489334a530a7e76375312a61d56fd147babe75cd54c253554ae53185321953
theorem b854:Impossible (0x20800100200000000200000000000000,0x2020200020202220242000202020000000000000000):=k 9 6 12 0x3a6a8c5b44bfc64250777eaa1f19a30da838f090a1b2e9466a53b586a4bf2af46e321a89e2d3315b53895a8382d322721a0cc86a531cdfeebfba147c97e763
theorem b855:Impossible (0x2000800100202000000200000000000000,0x2020200020222220242000202020000000000000000):=k 9 5 10 0x31b2b7c05a64c002d4a653f95ca32e0016a532a643251212d4a4a601f9925289931b74ca76a3
theorem b856:Impossible (0x2000800100200000000200000000000000,0x2020200020222220242002202020000000000000000):=k 9 6 11 0x159ce04d13f4886e056ebdbe3cb33e18421ba3861ecb775970a3739a0e264bb4d92064f964f0a79c00b4c86f061a1cf58d3438a33529da25418d92f683b90d29d90e05f3
theorem b857:Impossible (0x200080800100200000000200000000000000,0x2020200022222220242000202020000000000000000):=k 9 6 10 0xdb73959e6eb42be33ca0ef98a95e25a5c4ff264ce2d323ee89ca534b365ed21d8ff361b6a0c2b
theorem b858:Impossible (0x280000800100200000000200000000000000,0x20202000222a2220242000202020000000000000000):=k 9 5 10 0x62814baf0c9b269be7b2c624d16db0e864df334122c952c79cd132414cd6c6702b
theorem b859:Impossible (0x200000800100200000000200000000000000,0x20202000a22a2220242000202020000000000000000):=k 9 7 12 0x791499345a14e769970ab19e4952b2b9ba052ed6b7280e54b45bccd6b049b029816a859384813ce639e0b7aad933525b15e55852d56d8c79140026e329bcc15ba1139f2809a0a49334828b594d81b33
theorem b860:Impossible (0x802100200000000200000000000000,0x2020200222222220242000202020000000000000000):=k 9 6 8 0x56f4af20ab03d3915ed2395115d3e6b765206cccd6a6a1f59c24290f0305a248087591581ccd56078c54099e50655953
theorem b861:Impossible (0x800100200000000200000000000000,0x2020200222222222242000202020000000000000000):=k 9 6 9 0x74dab8c81e4f2cc43e3346792a4175a66eabfbf9baf1990de21e58b666434cdd1293367294b4bcfc10e932a15c4f43f3b1953
theorem b862:Impossible (0x2000800100200000000000000000000000,0x20200020202220242000202020200000000000000):=k 9 7 13 0x34d5ae4c69abc09ab7a575f65864290bb134e72940a0a12ec222418ccc1698767748379a335064c12c16dd1b07742800a0a153d2eb2e1769b1c09395a6007f936184a6d375935cad3015873
theorem b863:Impossible (0x20800100200000000000000000000000,0x20200022202220242000202020200000000000000):=k 9 7 12 0x59afc12e9472006900bde86ab729c21f54c0d734e2dd5c6a0c89a2cd0d9f8da26d29e4ab59d096f17d9a9a473654d1035ed28dc68026a5128f75245b74d4663461cee6ed29c552b554a2cf86a518d7aa8aa74ad06594134eeb
theorem b864:Impossible (0x200080800100200000000000000000000000,0x20200022222220242000202020200000000000000):=k 9 5 8 0x576b4926fd3e21aad34db17de64b7bb965374c9f1424eb3246494c6b
theorem b865:Impossible (0x200000800180200000000000000000000000,0x202000222a2220242000202020200000000000000):=k 9 5 9 0x22e108bf105066bb34522cd8c9b6f4040de63569873
theorem b866:Impossible (0x280000800100200000000000000000000000,0x202000222a22202c2000202020200000000000000):=k 9 5 7 0x69b8036826c734b5bae534d319d3e215a8a53b66e8a1cd589b46f12e2b
theorem b867:Impossible (0x200000800100200000000000000000000000,0x202000a22a22202c2000202020200000000000000):=k 9 6 10 0x5a9df4b46ad0d2630e60b6f6896536bb8731ac8e8a6dc4884ed04a514b8acc6af722092d688979a4a1d30ca538bb1f291d5700122bac85305b0c1d319b40c71683
theorem b868:Impossible (0x800120200000000000000000000000,0x20200222222220242000202020200000000000000):=k 9 5 7 0x78d73906cbb0820c129cd86854d349b349ca0c8333
theorem b869:Impossible (0x800100200000000000000000000000,0x20200222222220262000202020200000000000000):=k 9 7 12 0xda8a252b439cd61b78b95b15e9fc6e94d7fc9b169824129cdc86bb18a40e935f915aaa9fc58e43874d06aa1c362af56aa94dc70a144532da24c0771aa260b4493bad06ac6436cd1c422002adf68dfe72acd1c877cc8aeb
theorem b870:Impossible (0xc002100220008000000000000000000,0x2a20240000000000000000000000000):=k 9 3 5 0x1aa8712bac4ab
theorem b871:Impossible (0xc002100220000000000000000000000,0x2a20240000008000000000000000000):=k 9 7 12 0x4604162a3adb0451aa33be26294ee27e9132795489f020abbe75b6f9001117454f46916a3609a32dda8d2273bb2e8b3e1f9b2d8055b13fcf1f17e6e0f30421a90b7c6833549b053decb12c26d569b7c8442daaf195723
theorem b872:Impossible (0x88002100220000000000000000000000,0x6a20240000000000000000000000000):=k 9 6 13 0x895e2dcc66d360b7f4b1661cb22ecf0fd2196a11fa58b4c89e2b329249a2701f64c7c0a9de4ca28c49417eb708dca9af4ed90ad7953e0a3
theorem b873:Impossible (0x8002100228000000000000000000000,0x86a20240000000000000000000000000):=k 9 6 12 0x52f4ea03ba64b89a658e9f35cbd91571356593aaaeaf66f5390a986359ad10e9d48b68bb0d0b1482dbcdb1c988e2ba505f20678bd5ae50b8fa501c2b588f2b
theorem b874:Impossible (0x8002900220000000000000000000000,0x86a20240008000000000000000000000):=k 9 6 10 0x74d5e4c3a42425cdd2d56059f04fb1adcb45462d1188e942cc9cbeca9213766a9d5f3b1e8899aa6abeca81acc7a93af1a58d57c3
theorem b875:Impossible (0x8002100320000000000000000000000,0x86a20a40008000000000000000000000):=k 9 5 8 0x549abf333f15439006b928b066570a57f9d526580f11e6275e2a59d3
theorem b876:Impossible (0x1008002100220000000000000000000000,0x86a20a40108000000000000000000000):=k 9 6 12 0xe952e06a37ffe6d94dad5c4bc2af4a146bc26892bcb9250ad43e7c1d9c25cb53e645d2f6d9061073cf16bdd254f4dd20ce06288d4aab
theorem b877:Impossible (0x8002100220000000000000000000000,0x1086a20a40108000000000000000000000):=k 9 6 11 0x497a982d66b959abf0f9f064e519264b76c932604cdc6a0c58156fc3ad186d9b5608b10bdcbd752e9505570f8b
theorem b878:Impossible (0x8008002900200000020000000000000000,0x2a20240020000000000000000000000):=k 9 6 9 0x3b64e7354673603335496ed52edd6855ab53835b93c668c8b3e3cb52e19a01b45933044222cde88c0d0b
theorem b879:Impossible (0x8002900200000020000000000000000,0x8002a20240020000000000000000000000):=k 9 7 12 0x8508c89459fa64b2cc8cb6c0d4a13964fb09a8464a9b2f3d09bb30cfa587d90607e952ccb10e3bcb13308926b891a8050532dcb5a68b51890fe5a1e791ca9f24b15a2006b531669b7c69634580cabe4b31ca545ba8eeb
theorem b880:Impossible (0x808002102200000020000000000000000,0x2a20a40020000000000000000000000):=k 9 4 5 0x4520e78a8d485063
theorem b881:Impossible (0x808002100200000020000000000000000,0x2a20a42020000000000000000000000):=k 9 7 12 0x71b0b8df8835db80d7e619b242c586e305b455507882c90c3261f52a2f2c06f8cabc1ee70bd2b8666a9238b3c9d9fa48bdcd29802cf9558e58fe4853ce86597e3280d2eb9f0dce14f9d57a4aae416fe194ebc79655913
theorem b882:Impossible (0x2000000c002100200000020000000000000000,0x802a20a40020000000000000000000000):=k 9 4 8 0x1ea943457f2509eadd62ae3c508ca43f3
theorem b883:Impossible (0x20000008002100200000020000000000000000,0x806a20a40020000000000000000000000):=k 9 7 14 0x42bf1c611b2ccff254ec70e4f544eb42c00e10b3a85bf9c4ab71f970e4d998abd0cf84423f1c0f305ba4764ad9e685b64eba1eabb742387e1174afc714ae295999a6ff2e4ce889834a75fe469c216691a70e4cceeb
theorem b884:Impossible (0x800000008002100200000020000000000000000,0x20000802a20a40020000000000000000000000):=k 9 7 12 0x22cb64adc5719f322e2930950ad5ce80256b83065a50b307d5a9db3e2ef2e44579a6704ccec810d3bac16d53b0c5d4b371a03569dd52d0cbb321a9cc68ab2553c432d83e8b71eac87e783
theorem b885:Impossible (0x8002100200800020000000000000000,0x820000802a20a40020000000000000000000000):=k 9 6 10 0x43c7eae0fb3c4c05b7028c2637b11b81998ad91f72239fcafcc8b5493e2db80ab7e5569370bad78c9f7b60b1cb967e9102ddb6b956eeeb
theorem b886:Impossible (0x8002100200000020000000000000000,0x820000802a20a40020800000000000000000000):=k 9 5 8 0x2f3435468891bde0d120c22785fd6dfe8b488e5b8666b961458741a34eab
theorem b887:Impossible (0x22000008002100200800000000000000000000,0x2a20240020000020000000000000000):=k 9 5 8 0x295008d11bfcdd9b0d21fd16319990f71955f64d980d49b8cc4b
theorem b888:Impossible (0x20002000008002100200800000000000000000000,0x20000002a20240020000020000000000000000):=k 9 6 10 0x3961a4492aacd8c36a99539896035fbccd03f2815827312f1980d22365166a5ba889b9aeb3c619c116185bbb51ddad3aaa5b94fb2845ae25c139cb3
theorem b889:Impossible (0x20000002000008002100200800000000000000000000,0x20020000002a20240020000020000000000000000):=k 9 6 14 0x93484ad09cca42ca3e010e1a32de8fc4443c9166c72cf29c208345abcc489d53f3a9ae4fc12c126c1a00da2cab
theorem b890:Impossible (0x2000008002100200800000000000000000000,0x20020020000002a20240020000020000000000000000):=k 9 6 10 0x1a6d1f2c01b2c25d8cea5aa25f88ee498cc5a446a235cb2a81e2de19b077683496e7396ca4baa6f12aba9a25f64d98acb36670c7387aaeccb381e53
theorem b891:Impossible (0x208002100200800000000000000000000,0x2000002a20240020000020000000000000000):=k 9 6 9 0xcb696e909f64afbaa5a572eeae765bb65acb786cb5cb1cd6fc1304f37683608435468972ee76b4cf3578ed04a96a169a4d7aea5759e729cb62d538b546ec42153952a704b84913928bac6b
theorem b892:Impossible (0x8002100200a00000000000000000000,0x2000202a20240020000020000000000000000):=k 9 6 10 0x4ad766b098a36e7f2b5d85bbe4f062eab4cc116feaf2ae26a71d8543582f0c5850c16a4d7665583056055c591056f805225035cb325ee32b7e69827c7d10573d622a755ad3
theorem b893:Impossible (0x8002102200800000000000000000000,0x2000202a20240020200020000000000000000):=k 9 6 12 0x2ad43dd5735482f710b4c0fe95efe2189cf4e0b2db68ce62819e447159e4859425440109cd0bf4b9fa20816a8e4b2cb9e8eb3b9acab4e09a871b03d513d69749cc6b
theorem b894:Impossible (0x8002100200800000000000000000000,0x2000202a20242020200020000000000000000):=k 9 6 10 0x14ba18b8f61a44d9bdaf11116bb0d62c8b09ae7f05ae546cd86aad5ae5b93989603539f405a2407aadb2c82d361a594e09635e33
theorem b895:Impossible (0x800000008002100200002800000000000000000,0x2a20240020800020000000000000000):=k 9 6 9 0x2c6cf296f9eecea82680450b367c9f2f044eb39425b2618afc0ed1195ae580842f8b45101de60a4be53e0842eeb
theorem b896:Impossible (0x8002100200002800000000000000000,0x800000002a20240020800020000000000000000):=k 9 7 10 0x836e9c157808b459c3c458a3447c5536e8abb4d72e0bb5bc953c3d96eef3e487c7c48b4b7f74d13e38bb9e3e5b4c869b0477cdd68b388680ddf838af244ca9d8d222e7c955c1309a00d9ad3
theorem b897:Impossible (0x208002100200000800000000000000000,0x2a20240020802020000000000000000):=k 9 6 11 0x41bc1c81c3d96fc0680de1dd36d366b4c168bcd5934dbaf1c8d72ba4e6d3700375d12d35496e4e556c5dac0055a1b3918645ba24060e2da9e0834da2c6b
theorem b898:Impossible (0x8002900200200800000000000000000,0x202a20240020802020000000000000000):=k 9 4 5 0x6cda2f0b617a9f6d25df8fb6f9eab
theorem b899:Impossible (0x8002100200200800000000000000000,0x202a20a40020802020000000000000000):=k 9 7 11 0xc792d5c4d5e6c35070813cdd2c366f8dd30595d570acdd436d91c102f4ca66e89c2689aae09d67e6b65c9f8da9c6a1654f8bcdb0792400b3f244f1644c12aea2e7eb46cad74da0741f8e4d56c5b8d9e5515701b04e4788d783
theorem b900:Impossible (0x8002100200000800000020000000000,0x202a20240020a02020000000000000000):=k 9 5 7 0xd1a61137dcc70cd92b54841862ed586a2d62d9991f4b731096c35b28462cd9c13
theorem b901:Impossible (0x200000000000008002100200000800200000000000000,0x202a20240020a02020000020000000000):=k 9 5 8 0xad6a0706244942cd8aa0059159485033521a3bb41b00a9826f375d6ed8b
theorem b902:Impossible (0x8002100200000800200000000000000,0x200000000000202a20240020a02020000020000000000):=k 9 7 11 0xc508168644c00b51f12d36d9113e3bbf162ce1a28595476db7cc1c0d13578ee11a2454c468956ed8b0582367799194adc62b377fadd79c3ddf394490a462aa0c654cd809365d1844c56efd5f80c2a6c5d33
theorem b903:Impossible (0x8002100200000800000000000000000,0x202a20240020a02020200020000000000):=k 9 5 8 0x23607025c2358a07f3e584f16446662b5bd62c4bc64a6987909211b3
theorem b904:Impossible (0x8002900200200000000000000000000,0x2a20240020800820000000000000000):=k 9 6 10 0x950a19d4241bc7fa934e899e355f0c5fa3f8b77ad5e4cf569306b31faeb789a5bf4e6306bc7cbe93186755b8d94f8036c806b91649659849d685b2d5e65964e946c84255635bb3
theorem b905:Impossible (0x8002900200002000000000000000000,0x2a20240020a00820000000000000000):=k 9 5 8 0x1251eafc63e58f572588f47722d766e3749c31c69331ac77bd41a2614d1181d98910b
theorem b906:Impossible (0x8002900200000000000000000000000,0x2a20240020a02820000000000000000):=k 9 7 10 0xb960852dd868d361b04e16d72cf1201d7325ae4eb8918601085896137c63e5b032aad16a1032e330257354404e0cec144832841942444989704f19a0dd6e9c41b04db374a38034c9335134189c71b65a172cc6b
theorem b907:Impossible (0x800008002100200000000800000000000000,0x2a20a40020800820000000000000000):=k 9 6 9 0xc51cd170b4eb15864ad5c584545d578b7cbf1630490b5869371885897b34192dcea79b35a94598c64683
theorem b908:Impossible (0x8002100200000000800000000000000,0x800002a20a40020800820000000000000000):=k 9 6 9 0x32d3aa243fabf3353aa235a2aad964f3ce86a97eee216aa64683c1f2596f93f087227d9462fd9a35a16cd5efe341cb3
theorem b909:Impossible (0x808002100200000000020000000000000,0x2a20a40020800820800000000000000):=k 9 5 9 0x1ea62afe5dcd0e4f04462f65607cf1b6d31a14b341fa8d06b
theorem b910:Impossible (0x808002100200000000000000000000000,0x2a20a40020800820820000000000000):=k 9 6 12 0x1168f1a48450f179ae578a65c2d3a43a166a35e0d1508680be475d102cf3a180da26c9d6a93a4191301a4214433790a06b966d9549d272790b2cd073348653b
theorem b911:Impossible (0x8002100200000000000000000000000,0x802a20a40020800820800000000000000):=k 9 6 9 0x316909e09ec3416466092434e6b922f441593e339e4b3b6c81a7558ab30c4b7edb3996704f1161290e4683
theorem b912:Impossible (0x200c1002100200000000000000000000000,0xaa20240000000000000000000000000):=k 9 7 11 0x72b1cd224ce6a77f2fabf3e3fcb572b6792ad7156b5b8059cd1ae84a401cab5659bb9a17829b33da84d5a5ddedd32449a25924d3d5eb31da94d40ce556f8a00d4a3b0d8299ed5ab87ad36d6e7bcce6a9339b05ba5cfe56a62d9895ad3
theorem b913:Impossible (0xc1002100200000000000000000000000,0x2000aa20240000000000000000000000000):=k 9 7 11 0x12aa0dbb77e4b31a6b777ce1351e0df6e8df2b5a51b6a8a78a056fb70b7a60a6df4b0859a65990477ff1928434c5e99de469a65e914ef385b168a8ac5e999d22cb3adead7f3e483339ab40c8a6e9c1cb14f790585953
theorem b914:Impossible (0x81002100204000000000000000000000,0x4aa20240000000000000000000000000):=k 9 6 10 0x27207057a74bc3480f6a05f0df004ff3c0d895f964bbded9c0b6b4dbe7c009be5e99edecb57c12b1665b786274809fe5ef4ae0b
theorem b915:Impossible (0x81002100600000000000000000000000,0x4aa20240004000000000000000000000):=k 9 5 9 0x229ad62f83d5e74f4b55d28d78596597c410b369e35585de7c0d6594af4b
theorem b916:Impossible (0x81002100200040000000000000000000,0x4aa20240404000000000000000000000):=k 9 5 8 0x6af1d0b05a8d00f4ac10596d1203f1207e0fcb652cbd775aa37e01307e3
theorem b917:Impossible (0x81002100200000000000000000000000,0x4aa20240404040000000000000000000):=k 9 7 11 0x2d4c6833cbb23e5f2a1f9a4f0763769679a8935e72db53661537027892efef3f2c0bfcd65299ae901665da8d10816cbb52dbc2cb51d2e121033fcbdefced5d6d97891ab251fe5eb09f9e0cc95695e658b858d20d5325a70b87a5817e3
theorem b918:Impossible (0x8201002900200000000000000000000000,0x8aa20240000000000000000000000000):=k 9 4 6 0xbcbd2f204cf8c9238edf180df223
theorem b919:Impossible (0x8001002900200000000000000000000000,0x28aa20240000000000000000000000000):=k 9 7 10 0x2e4e80f8c4863688cb29baa03d5bd7e1124ca8b34d93c30d99933c5e9d78847abc00c769d342e112124b3e4c37ae432b0c2c4b1da05c4f3b29a52bab21be7cb164308100bb27c3
theorem b920:Impossible (0x28001002100200000000000000000000000,0x8aa20a40000000000000000000000000):=k 9 6 11 0x12c7c37941850ed53a72682c12c99ea70a69e4802aeba3e42c7e755ea45739165a9466b42939cd355c859ea70bc635b25572b809e24d09d284c4c16a04226643
theorem b921:Impossible (0x8001002102200000000000000000000000,0x2008aa20a40000000000000000000000000):=k 9 4 6 0x6a8b7822cf510d88091a62153
theorem b922:Impossible (0x8001002100200000000000000000000000,0x2008aa20a42000000000000000000000000):=k 9 7 11 0x1ad2da15e10af0e123b64e34a2e1dae1755f642f15e18d7bda472a48e949b96746c9d215f55d28d68ac3c2c4b2da1795353271a024de8be1965f98591331a05a06aa9e809d3953050aef389aaf860b5a88743
theorem b923:Impossible (0x2000100a100280000000000000000000000,0x808aa20240000000000000000000000000):=k 9 5 7 0xd93ad314393301aecc16d5696b9125921313
theorem b924:Impossible (0xa000100a100200000000000000000000000,0x808aa20240080000000000000000000000):=k 9 5 9 0x5cd0a26424c41ac4c2aab3a9a4e49b8978b65a99a78f0b
theorem b925:Impossible (0x2000100a100200000000000000000000000,0x8808aa20240080000000000000000000000):=k 9 7 11 0x186b11733476e14c471ac4f67559244f6027354282e69890678e15a1d137f5be7b135c85755dd355bbd27dcae6470574f9284f734389b9767cf824170f4bc4f9c1274800fe5fcd123ed1e00df681372118b18b
theorem b926:Impossible (0x20001002100280000000000000000000000,0x808aa28240000000000000000000000000):=k 9 6 10 0x9374815899a93305b2966eb344e12729926c13312f36dedd2426e5a912f460a85dc9922412cd9b4dfcd56f344b896bc3483069fe5049d6929b1b1213e5e2ec4a301b67628a7c3
theorem b927:Impossible (0x20001002900200000000000000000000000,0x808aa28240080000000000000000000000):=k 9 6 14 0x69862f0496407be56feace8644b34c1683932f1387d903d69cd3c78d1fcb553216609040827b1609d1ea4e82994c92969b9623
theorem b928:Impossible (0x20001002100200000000000000000000000,0x808aa28a40080000000000000000000000):=k 9 7 11 0x2042480066a0e6c13080b9cd97274b816e5bcd84d579704cad53465f18367f97535ca0bd2c1b2020af87d905a05a2f5621268d3274b65c2cc311016a10904e2c829a13312c106f64596005857a3
theorem b929:Impossible (0x800201002100200000000000000000000000,0x2808aa20240000000000000000000000000):=k 9 6 8 0x6ca6682598dabc2b71ac965af4d2955b244bd2f96855ec912c87ea07fa81e5cc5593a444f180ce6ad70abcc8c098204b59b3
theorem b930:Impossible (0x201002100200000000000000000000000,0x82808aa20240000000000000000000000000):=k 9 7 12 0x8b94c7fab1412af459025e9609d27204b1643700837bc817a7f48128111cbc9a89c19118b0ac76c83e79f9baad0491cb22ce46058edd3a0d41be39199006b91628558a722f354d942fd1aaa13027197a00020eda18b0b9ad1b3
theorem b931:Impossible (0x2001002100200000000000000000000000,0x2828aa20240000000000000000000000000):=k 9 7 11 0x1573853f3f3c395ae02b168b0b8755c242fc2d2a4e902e1604c4b04e9c29c12a53f3226a3709126415b2fe6880665c3a1aa74ff5218ae244bd1b8d62ec79530b838f55c70c481fa30af068374f12d3cb3
theorem b932:Impossible (0x81001002100200000000000000000000000,0x2a28aa20240000000000000000000000000):=k 9 6 13 0x5cf88cb4daa8659af34b1a842b5c89605e2d4c019bcdeccd34b1ad571d16db50848abf00a8594078f0b7e7193e1b77db238643
theorem b933:Impossible (0x80041002100200000000000000000000000,0x2b28aa20240000000000000000000000000):=k 9 7 12 0x18953b02a0b29355a8d6ce160374b2c8578351b8782d6085879377104ce876f7765c1e1ecb74b2a48c4b05c03cb1ee1333c4a51530512c1cb7ce09a8d6251026099670b51d25c9c453366897244cd3208ba79504b364b3
theorem b934:Impossible (0x80401002100200000000000000000000000,0x2b2caa20240000000000000000000000000):=k 9 6 9 0x3168ed063f01205cb269e2d41bc0d9b8c4811f9f8c068538d264810972cf2c06cb18f12c5ba5964d9fac538643
theorem b935:Impossible (0x80001002100200000000000000000000000,0x2b6caa20240000000000000000000000000):=k 9 7 14 0xc902202b55e2c385d29091896e961f9f1f95ae910f0659d251e7eac489e74c898afe49825cb3c581244f3a3a66cf16e054d9f14c73a653519593c5ad7e5194d36cbf2d701b3f1825afca3a190b369a252c219f3
theorem b936:Impossible (0x1002100200000000000000000000000,0xaa28aa20240000000000000000000000000):=k 9 4 7 0x4240be1d6b96d9c244808031515d29a743
theorem b937:Impossible (0x28000402100280000000000000000000000,0xba20240000000000000000000000000):=k 9 6 11 0x1d50b5408168900929b50b27ce1285b13f4b97521244b42ca6b9b0d424846cd26892f7408963cc885933
theorem b938:Impossible (0x28800402100200000000000000000000000,0xba20240080000000000000000000000):=k 9 6 9 0x6db6726eeacdd095582cd3c4f96a6a98684f36c6e375c2609350b0af72a073e4f0c3b035e2d4c2c4b50b776342b09c9e4dc2310f7a4c4cd36f92f74749a1683
theorem b939:Impossible (0x28000402100200000000000000000000000,0x80ba20240080000000000000000000000):=k 9 7 12 0x3913bd076a29b2a92358b11a73d4e14e5384df09069349be10d6ca159a44e6cee98e692248099ee4f88b586359a6cba57318ec5dc02139b372cd612e3cdb8b449067ce21af12db5c684366a3
theorem b940:Impossible (0x8800402102200000000000000000000000,0x2000ba20240000000000000000000000000):=k 9 5 8 0xd54b0422ac1688680b4454c16894643a543f1618d6b942ee11485083
theorem b941:Impossible (0x8800402100200000000000000000000000,0x2000ba20242000000000000000000000000):=k 9 7 9 0x3664e34d1b47ae6f9858a5492341a34eabf4af71ae6abde4645ae696474b45d28d301be0af418591386f90a8e32c0a90df36daa3a2e1be1514616391ee8a4782f8d86592beabcb919b3
theorem b942:Impossible (0x8000402100220000000000000000000000,0x2080ba20240000000000000000000000000):=k 9 5 11 0x11f284b33021100685ec4446ba2f1aa2742e26b13c212f305f2e7689e0bcb53e3619b3
theorem b943:Impossible (0x20008000402100200000000000000000000000,0x2080ba20240020000000000000000000000):=k 9 5 8 0x1a50f96e471a95e2238d1566a54843922615ca888211a3dd8212d7c9919b3
theorem b944:Impossible (0x8000402100a00000000000000000000000,0x2002080ba20240020000000000000000000000):=k 9 5 8 0x426dd94a9393ce9b8e4d853f9e4531da8b5996ccf69f391a3044427ae4898d3
theorem b945:Impossible (0x8000402100200000000000000000000000,0x2002080ba20240820000000000000000000000):=k 9 6 10 0x3ed9db052cd16f66295bbb9e119834df2452c1bdc31354c51f6d6eeb6c27ca2e28e345a6f19a2e280109de4f8b5de4f895c26471ae3cbb6e7c919b3
theorem b946:Impossible (0x200402100a00000000000000000000000,0x800ba20240000000000000000000000000):=k 9 6 10 0x39d05972e00d43e494025c9a6d72ecf06b95ce91b87c7ae97cf027558e66acb4806d9e0c23e09874be5913a5f3e08469df688f262ca7b9b6d778a0de09da5cb22c4b
theorem b947:Impossible (0xa00402100200000000000000000000000,0x800ba20240800000000000000000000000):=k 9 6 10 0x3f2c269e6b82a6242db6bd1cdc264484a511ae31e74ac5d8ed335de6c27c719163b4068131dae3d2f2f2b5cb50415e235c723
theorem b948:Impossible (0x200402100200000000000000000000000,0x880ba20240800000000000000000000000):=k 9 6 9 0x169108996b14d2ab7a45d0591bd1747a58280916068ab12e13a4548ae590c06ae7af52cbcb287901e683756a9e801bd6e3
theorem b949:Impossible (0x840402100200000000000000000000000,0x820ba20240000000000000000000000000):=k 9 6 9 0x157541b83da2c0ae10bc6ac3a85013aacd50fb08b61c3d6ea877045af3050bc00b2925563cdaa33666baa359ac8f5459dbf4af01cb3
theorem b950:Impossible (0x40800402100200000000000000000000000,0x824ba20240000000000000000000000000):=k 9 7 13 0x295c3cd2a7023506036daa92bdc20c182d026454a82599abd795f2de4d9cb1e86be5e6e0b409bd39ed283357a427632ce97721d291ef0cb01cf9783a5f3cd9964b38352524e581d644c2b
theorem b951:Impossible (0x800402100200000000000000000000000,0x4824ba20240000000000000000000000000):=k 9 6 11 0x3641728099abd66b2ccd489f2950a7ced5dcdf25cc33e722749a4cf741e28545e79dcf95cb9733570e4147ce9244c8ba540e18fa5708006235e859c851a93
theorem b952:Impossible (0x80000402100200000000000000000000000,0x8a0ba20240000000000000000000000000):=k 9 6 9 0xd521abe303c129715cbc28f8cb95059cd01a578913f578b90d34a9fadb3656200090a71237ada6812c0240b16623
theorem b953:Impossible (0x2000402100200000000000000000000000,0x88a0ba20240000000000000000000000000):=k 9 6 9 0x2d22447da62b88d7a5260911b1f6bd7222c2b1da04c3db8c782f9300af120301ac7127905e959b3
theorem b954:Impossible (0x40402100200000000000000000000000,0x8aa0ba20240000000000000000000000000):=k 9 6 10 0x1eac487d8d51ac12c78158218ab968a448a25cd0e68f058e59b3f5166ad5088062a4c625508ac6e37db05d387340922e9b1f0812d5d76582645a2d72c2b
theorem b955:Impossible (0x402100200000000000000000000000,0x8aa4ba20240000000000000000000000000):=k 9 5 8 0x3669380c6ba487aa41c62a6cc2806958aa85a5cf8c486e70a01a93
theorem b956:Impossible (0x8400a100200000000000000000000000,0xbe20240000000000000000000000000):=k 9 5 6 0x35af46b4d6e978e1665e2c52c7f98184f403
theorem b957:Impossible (0x2040400a100200000000000000000000000,0x8be20240000000000000000000000000):=k 9 4 7 0x18927c29365f2cc89449e405643cf7343
theorem b958:Impossible (0x2000400a100200000000000000000000000,0x48be20240000000000000000000000000):=k 9 7 9 0x1a917749733e6334c311b8902cb87c6015ee74425dccb4c9710b1e6992e7e501960b0483a5056c5c2cac2cb9a74b12a8f0b9c6681f3608592504d0658665c2e7b5a64de7c3d2a4fc723
theorem b959:Impossible (0x8000400a100200000000000000000000000,0x2008be20240000000000000000000000000):=k 9 6 9 0xab278195d564e0b03266a90380da3c069d763905580d25abc8a09c664153d59eec5b1301b070ca5705e2803538594e313918563b4b215d2d9fe403c532d084b0b
theorem b960:Impossible (0x20000400a100200000000000000000000000,0xa008be20240000000000000000000000000):=k 9 6 11 0x3c8e596915f20615bad3ef6c750232d0bd8960b9d92063ce930415d2e1d8f4887304e060335b73ffe48da8d07b625413afea9e0229b162b85f125504e527c524a62d96d57cdb6fbf85ce0723
theorem b961:Impossible (0x200000400a100200000000000000000000000,0x2a008be20240000000000000000000000000):=k 9 6 11 0xb1e8ad2dcbca25279e86db60bd91a83cf1a38f0c9b67d2043dc3343aa6a411d8f6829032a5cd409a9d6ee1651e65cc8b
theorem b962:Impossible (0x400a100200000000000000000000000,0x22a008be20240000000000000000000000000):=k 9 6 9 0x1096dac7ad29170cba566f7ca3f36dab3335a45d5413b1e261323bf0999b6d222cb173aaae09856cb5968f31c9adb1579141332603
theorem b963:Impossible (0x2000a04002100200000000000000000000000,0xbe28240000000000000000000000000):=k 9 5 12 0x8cce613f935085ade65b32e15f88dfa524b0555415c22705b14445ba90dc62bc3
theorem b964:Impossible (0xa04002100200000000000000000000000,0x200000be28240000000000000000000000000):=k 9 7 11 0x5abd1b9abc2d6a98f339b55f6dbc08909cce46d9d81100879813e9bcdde8646e43608937c55952a102b80163cf464ac3cb16f122b256105dd2c08b7521f336da4b6f9c553e1aa178d1161933d098f32e7192be96a82b5c85e5cd8b
theorem b965:Impossible (0x204002100280000000000000000000000,0x80be28240000000000000000000000000):=k 9 6 11 0xd5023e3674e07420f20b9562b50ff160123595ec5eaa172ad2d06e87571bd6b9a591e3d4a718f905485fa541974b69d2ec7c3
theorem b966:Impossible (0x204002180200000000000000000000000,0x80be28240080000000000000000000000):=k 9 4 5 0x10c255dad174921af5be42f3236623
theorem b967:Impossible (0x284002100200000000000000000000000,0x80be282c0080000000000000000000000):=k 9 5 8 0x32ca85fc389158e52b88022ae663b540100e54a75d11024e7cb5b8844a2ad8b
theorem b968:Impossible (0x204002100a00000000000000000000000,0x88be282c0080000000000000000000000):=k 9 6 10 0x319a34c131e560f5a51d96d3715a5ce5634f4cabe4910486982b2ec6e64656235ad30e680b256107f931f09d2e1fa5811694c73aa4523025672f7ca57234623
theorem b969:Impossible (0x204002100200000000000000000000000,0x88be282c0880000000000000000000000):=k 9 6 10 0xfc89feb6012c5c10ab1ce5775267eb948560abf584c1e44f4dd529bab128f4be1ee4088ac72e28e49718b42d5244d454952176b6815eb4e1e391aa66ff065aa68e6432019b3
theorem b970:Impossible (0x2001804002100200000000000000000000000,0x20be28240000000000000000000000000):=k 9 6 11 0xdc95edb6abd6e2e20db69702b1571c8d2bc06d80ae32d5e0843862366f71df365b842ef4a81b685754d478ae4b9db0afe069abc2b716fb65a5dd0e156fd2e38c8b
theorem b971:Impossible (0x1804002100200000000000000000000000,0x200020be28240000000000000000000000000):=k 9 7 11 0xc5a847a676f8f166e44a71cb1782615d56c7692cd09487e45cd725df47b93241752f7245e56ca39b265ddf25369bc08b9ee56b1e6ca3dfd2e0798a3b70b8205764e122012963b5470b5aa6b5df3
theorem b972:Impossible (0x81004002100200000000000000000000000,0xa0be28240000000000000000000000000):=k 9 7 11 0x1a6e29cc4c89ac2bc446b04e6cb40ecb6472cca2aed4d8e28b52e9709c45e090a7123ca758be687988d06957af0e940583674a022ac0d097899a01ac30ac0bf5c2fea54f86264ea03ca82763d423d643
theorem b973:Impossible (0x1004002100200000000000000000000000,0x80a0be28240000000000000000000000000):=k 9 6 10 0x316e2d426a34ff521917e4882b1c9071ea971f6c8c79b932c01b365aa196a80aff3c3b5a5de4e3c7501f0218ab8deb
theorem b974:Impossible (0xc4002100200000000000000000000000,0x120be28240000000000000000000000000):=k 9 6 10 0x28d80f439d15bd7a612299cd8a1cdbe6a37daf58576b4d9a454817dd56ce64a73332d32cc0228b4c532204a82a715c351ae973f3cff3a5a66934d9a5591a2ae29d4d7ad8b
theorem b975:Impossible (0x200844002100200000000000000000000000,0x128be28240000000000000000000000000):=k 9 5 6 0x2b39535eb364f5ace1302655f26420fd4f6f9c09d90882b
theorem b976:Impossible (0x844002100200000000000000000000000,0x20128be28240000000000000000000000000):=k 9 6 12 0x76e8d027a3d205ebdcc9b27d07cce6816c5acff99ed75ac5867b9cedb1a6d9a521f3021e6eb37c53a81302a8db64aac010176582dd5ced92ae4724d128971b2f26cb0add506c3
theorem b977:Impossible (0x80044002180200000000000000000000000,0x1a8be28240000000000000000000000000):=k 9 5 9 0x15254a567f57bcd9aceb351bacc26cb1e60b6ce6cc212dd61ba2d96c3
theorem b978:Impossible (0x80044002100200000000000000000000000,0x1a8be282c0000000000000000000000000):=k 9 7 12 0x3e6d558517b469e8866c75b490cd934fd70be110361571942cad4e97ab115715d29b2c625d2a17add73da844c5ca9714c884ba8c8b4b231e68b67f930d12f94ad9676d9785b2d0291a8c2b
theorem b979:Impossible (0x44002100200000000000000000000000,0x81a8be28240000000000000000000000000):=k 9 6 9 0x959109504585e096eec7ca856646cc72e365b27820513e4e4344c8fdb7414c135045856f991496214e4e1062dd48e45b8deb
theorem b980:Impossible (0x84003100200000000000000000000000,0x124be28240000000000000000000000000):=k 9 5 6 0x169021908ad295f9fee45c0df6bd191e406a3
theorem b981:Impossible (0x804003100200000000000000000000000,0x12cbe28240000000000000000000000000):=k 9 6 10 0x468907b9f172644411a69b026f93adc656bf485fe9da6910b1ab2e95c82415a2442f569bfa5c087c32fd235cd70985a17facf741a8f66e91f3223e7802a332157e3
theorem b982:Impossible (0x4003100200000000000000000000000,0x1acbe28240000000000000000000000000):=k 9 5 8 0x6a9105f4a4331aa2d41388f322d08a086f5b2d7a02712e4c6cb0ad47a3
theorem b983:Impossible (0x84002100200000000000000000000000,0x124be29240000000000000000000000000):=k 9 5 8 0x42f4e4d9f3503514b4087c6a8af5601558da6e1280cb540ccb
theorem b984:Impossible (0x804002100200000000000000000000000,0x12cbe29240000000000000000000000000):=k 9 6 11 0x658790a4d584d70b5665ae4af63d128705a55b82e6b9d240a33e457e960872a1adb2cb5066a0470f5d8c331507ae57315fa58597e93261e53597311a04d06c178252c2b
theorem b985:Impossible (0x4002100200000000000000000000000,0x1acbe29240000000000000000000000000):=k 9 6 10 0x292e97a642d6583971ba8966c2560159290d4b84b9cd9aac7a1076e8f548b0ae0b31aa1d729c6ad8cae190deb
theorem b986:Impossible (0x8080102100200000000000000000000000,0xfe20240000000000000000000000000):=k 9 6 10 0x1a680d1a2a29e9b38a75bd06211b83b4d9a2d505634d1508935c6c7a27ce4f95331a1b362639d51ad16689c3666b4af4e557858258faad5724e0d63b4f8000805e46cdeb
theorem b987:Impossible (0x280102100200000000000000000000000,0x800fe20240000000000000000000000000):=k 9 6 11 0x112aa49b54c5d8bf48b7ecb16935400f4b755ad3f86191bc1885e9b18063f8156ca2de7220066cc569f0c80350082b
theorem b988:Impossible (0x1080102100200000000000000000000000,0x820fe20240000000000000000000000000):=k 9 6 12 0x6b74f3626d85a8058560ba4249cbd36bc94f982891af11b5092d4026191279190162cdf6910d61e143974e1654cd8d374b8603
theorem b989:Impossible (0xc0102100200000000000000000000000,0x920fe20240000000000000000000000000):=k 9 7 9 0xed32010f2a1eac67945aa372ed40adf2f46bed301c9c5679c2661d211e5435665a8d8a3df1b546a3489b91402603ecd31a6bf3f854ec7b6f999d6d3dae5b4d2a7f96677ccf38445b6daa290e6ef3518b3
theorem b990:Impossible (0x80102100200000000000000000000000,0x924fe20240000000000000000000000000):=k 9 5 8 0xe903d65a9897aee93e665bed01bf38dad4e9027790a323e7f93c85313488bfcbd45301a93
theorem b991:Impossible (0x200102100a00000000000000000000000,0x8fe20240000000000000000000000000):=k 9 5 8 0x136b1c0a560ff210c7366696382d6005896190143
theorem b992:Impossible (0xa00102100200000000000000000000000,0x8fe20240800000000000000000000000):=k 9 5 6 0x19656af7ac328a17152cfd54a864a079f12841b3
theorem b993:Impossible (0x200102900200000000000000000000000,0x88fe20240800000000000000000000000):=k 9 6 11 0x76b51f1727c10d5c9226199d89b2448d4c040d7396a05a47824bc1823ab01f2668f5c44e686a88c0685ee54064f9aa766c10886b02f92d7814d30ccb
theorem b994:Impossible (0x200102100200000000000000000000000,0x88fe20a40800000000000000000000000):=k 9 6 9 0x18b44a09197ae13a4083a589645baba9332a0574c5664c2558507ab1e97095a4521436312f863949a5384b04f0e327c7a39e0b6a89843d4b9e25bd663
theorem b995:Impossible (0x800102102200000000000000000000000,0x28fe20240000000000000000000000000):=k 9 5 8 0xa552281495ec4d1a22134806be495e2742cd668f8222b
theorem b996:Impossible (0x1800102100200000000000000000000000,0x28fe20242000000000000000000000000):=k 9 6 7 0x3d295198cc8c0becb57e98c81719aaee1abb2719616a05b523260922cdab0269b6c84a3c4ad4b
theorem b997:Impossible (0x800102900200000000000000000000000,0x128fe20242000000000000000000000000):=k 9 6 9 0x115afc4bd01e04b53e76923e248b0198d92a932c9449f258695be458f4a2abde56f0151b7ca570423
theorem b998:Impossible (0x20800102100200000000000000000000000,0x128fe20a42000000000000000000000000):=k 9 6 10 0x7560e77c99e14cfb095ba88d070b6885c02b04341a61ca68806b5c88fc8d756d4dcc52d1976136b0c54c016bccd6792bd544eb2645cc95860562ab
theorem b999:Impossible (0x800102100200000000000000000000000,0x2128fe20a42000000000000000000000000):=k 9 6 10 0x6a7c03d9212e7590105b922c16b65a600b8cf90288dd4ea89d5e2c5ed4f92d4618142897610b62ef7198478238ca5662c372b64fd78755813
theorem b1000:Impossible (0x10102100200000000000000000000000,0xa8fe20240000000000000000000000000):=k 9 6 11 0x136bc7894b0d905c3878570024a9f3af1201328288e09866ce93c38b24b2c53870b12cc76a07902c50d93608f54480904aeacc9f294c36a420598deb
theorem b1001:Impossible (0x8040102100200000000000000000000000,0xa9fe20240000000000000000000000000):=k 9 7 11 0x7354c5d158854f54cb8f02066862415823427be6abc2e57131472e0876b7128063b62ba50133672a196a8a257a3712b8b72d14848e468e5b921077339ac5d891aa30182419614565098604deb
theorem b1002:Impossible (0x40102100200000000000000000000000,0x8a9fe20240000000000000000000000000):=k 9 7 10 0x212ebfce2909044b22e123c1639e6ce18beffa418f01925cfb7ec518bb1b8c168b9ad8a7da85993167cf5324261bf3acb1c94f982c519024882b62e0b6c929b39573cdbea58fb3c54646b71bd6a3
theorem b1003:Impossible (0x8000102100200000000000000000000000,0xadfe20240000000000000000000000000):=k 9 6 9 0x2a448b4af62ca839938568b58f62639a3c7323a6411b3049b30bf4d822e26a6af97e940046b498c590deb
theorem b1004:Impossible (0x102100200000000000000000000000,0x8adfe20240000000000000000000000000):=k 9 7 12 0xe413c4c58e74b864b608fc725366b9ea71a5ed9527235c465a9470c8a8639a212a5f1425e21e6c5b24c8b9be5031fa4a33e3f37ae568ed8a3dea4db2fc0a2536695d2daa8c978e05d0e0b
theorem b1005:Impossible (0x1810002104200000000000000000000000,0xff20240000000000000000000000000):=k 9 5 9 0x1f222abf8f77c68b32520891ba90bac5a2c2aacd97cc168b0a58f463
theorem b1006:Impossible (0x1810002100200000000000000000000000,0xff20244000000000000000000000000):=k 9 7 12 0x1dae48cf77b2465e9d57a8cc38cc6549d461263b5c99347b98619f3f4cd745abe8a32e4fc60a3c11fa6aa784332c76d261e1d0d0734d8f834a8dc26798e1c25cc0b51af450278cc132155c724386f951bdcea363920845cf2b
theorem b1007:Impossible (0x810003100200000000000000000000000,0x100ff20240000000000000000000000000):=k 9 4 5 0x16924f52f324b5259fa4caeb
theorem b1008:Impossible (0x850002100200000000000000000000000,0x100ff21240000000000000000000000000):=k 9 7 11 0x1b6ddef97aba21b65b71b658e5b6ab7bedfa57a005a231cb305606cf559975d5375aa7ee16db3b0ee556eb7b8c2c16db3d56f5ea4af1be29892cc102ef42b4599b36db75d46c7321437376cb0d83ce0b
theorem b1009:Impossible (0xa10002100200000000000000000000000,0x104ff21240000000000000000000000000):=k 9 4 6 0x1da0b48995b2580176a89025e64432f16b53
theorem b1010:Impossible (0x810002100200000000000000000000000,0x124ff21240000000000000000000000000):=k 9 7 11 0xf9a4913ba459667350a4f853961eb84bcc09fa5938405b5136b0cd992d1e6be42291c3859137ce308858a3486d4966ca4ddc884f598f727467b0b503cf96a04d79fa7aab3d4c365b2141887c0f332c89dd3f3
theorem b1011:Impossible (0x8090002100200000000000000000000000,0x80ff20240000000000000000000000000):=k 9 5 8 0x624a9aa37d4daadebec95058e5c68f94a52df2859b3
theorem b1012:Impossible (0x90002100200000000000000000000000,0x880ff20240000000000000000000000000):=k 9 7 11 0x1ede3d4d13bd634554a3e2a8d00bd57ae7c1c82df32a753543d6230ad46dcd13813d67ce0147b428abf0be665c2f5f78043e5abd256347e6a81e1455db3610b88f588e2b251aec9324ae46df0abb948d51e248b118b3
theorem b1013:Impossible (0x1000a100200000000000000000000000,0x88ff20240000000000000000000000000):=k 9 6 11 0x14913a530b532f8f8ca511351bc2876a45da81285a91e2b74b26113878b750a12d46fb6889844a9ca10f8efb48f2054c46e1663
theorem b1014:Impossible (0x8050002900200000000000000000000000,0x88ff28240000000000000000000000000):=k 9 5 9 0x2da4781078eac1d4799240b0a2a6093e62b7c210b3152a02509cb8a331eb
theorem b1015:Impossible (0x8010002900200000000000000000000000,0x8cff28240000000000000000000000000):=k 9 6 11 0x254780487a8f9824fb83764a576adc61d07da7dc58dc611b6369f3e0dcba63cc0b649f7b5f4bd5bec2ad8d4f13e7eac5867347981739b55b201024f981012caccd2b1e396c902351294b
theorem b1016:Impossible (0x8010002100280000000000000000000000,0x88ff28a40000000000000000000000000):=k 9 6 8 0xb2df8b6680da18971156f9a1c48b59659e537cf1502af870b409880b4998245f69b7c9965884caadeb
theorem b1017:Impossible (0x8010002100200008000000000000000000,0x88ff28a40080000000000000000000000):=k 9 6 9 0x5b6f36cc2c73554b878974b2cca9a6db2727526d066c9e29cd975096e5ea4293982af7960928deb
theorem b1018:Impossible (0x8010002100200000000000000000000000,0x88ff28a40080008000000000000000000):=k 9 7 11 0x2d3791a024f82cb66179b59845e87244be2e1eaa1d9432a74e55312c1b02789f8ae9bd64cd1685f690ac215dc20dc0a111daa969ccb6b1308ab87c38e3d1755ea70b1283705b7080fd5a538198576b84157fbd4b102ad7749c272d46f0a2c8b
theorem b1019:Impossible (0x210002100200000000000000000000000,0x888ff28240000000000000000000000000):=k 9 7 12 0xca03484f23f56abb90245907bdc6a9abc887225b2d8c4ab21c264235815102ddee5415305a7d991d2af7225558f4be1f6672044582d326024079570c2b65650ac782c11b916371e8c903c89c3019b3
theorem b1020:Impossible (0x20010002900200000000000000000000000,0x8a8ff28240000000000000000000000000):=k 9 5 7 0xea14c9018b1d5d44f23c07d916623440f43
theorem b1021:Impossible (0x820010002100200000000000000000000000,0x8a8ff28a40000000000000000000000000):=k 9 5 9 0x26515390ae4104bc191a5ea43a192f5293
theorem b1022:Impossible (0x20010002100200000000000000000000000,0x808a8ff28a40000000000000000000000000):=k 9 7 10 0x1591632406c95e50cacf6a15e72b099ed427ea83754212dd44f72c86eaca25f109c1295d0bc9de590609684a4a422c2b1513c52df5246946091bea841cb554a427bb549487b5cb3db04c8116e3
theorem b1023:Impossible (0x10002100200000000000000000000000,0x28a8ff28240000000000000000000000000):=k 9 5 9 0x55c5269254c8b15d501aa40b6a0a99747c5aa4f872a0a1780119b3
theorem b1024:Impossible (0xc0012100200000000000000000000000,0x1ff20240000000000000000000000000):=k 9 6 8 0x6ad24c4ac5740f9d2654d9e93a70b7a66b58e0a8a6daaa833c06164a01b9953952da84d94a727cce5709b884c59cd4a31f4d95c25180deb
theorem b1025:Impossible (0x80012100200000000000000000000000,0x5ff20240000000000000000000000000):=k 9 6 9 0x12b684ad524be56e150da9da6c184be15fba91f36196d310a56a37829dc9c387e93f332ff30a342aff3f97aff22df0b7e6d5928005ef318d3ab
theorem b1026:Impossible (0x80002100200000000000000000000000,0x1ff30240000000000000000000000000):=k 9 5 10 0x7dac439a54f4a1373d6267503fc8250bf3c4e2b0099167f962cc3d60ba551f61404b0b
theorem b1027:Impossible (0x80000a100200000000000000000000000,0x9ff20240000000000000000000000000):=k 9 6 10 0x32b06613152d59ad3ad486b2405ee6040ac35c81ec2ab7ac72ea05c15eb9260ac35e6e99a0294b28f3d1badbffb8047cb270f9e2829d36302743
theorem b1028:Impossible (0x80002000000a100200000000000000000000000,0x89ff20240000000000000000000000000):=k 9 6 11 0x1edc3db83dcd4ab66baccd50a49d650987d37583c15a84e7b0f8bc4b862e9c35429260ac35e6590be93a515bad0127a6cdc42c4b
theorem b1029:Impossible (0x2000000a100200000000000000000000000,0x80000089ff20240000000000000000000000000):=k 9 7 10 0xb85fd974a489e3c22fd42b4759c4e978d08e6a142bb36261533a272b5796749ba64bd05e7890bc4b02f18a321e16548098acd6872335a00b64dc8c67ccd6c374a7117a66a806e97230a3523ea8c6c3
theorem b1030:Impossible (0xa100200000000000000000000000,0x2089ff20240000000000000000000000000):=k 9 6 10 0x482d12c2fd36c7a0572a0b44b0b6db471291953e9bac603c6601353ea15e1096c5d6d90aa4454ce6c518b4caf30b31d274a15bba57e64654e0b
theorem b1031:Impossible (0x8000002100200000000000000000000000,0x9ff28240000000000000000000000000):=k 9 6 9 0x254f8f4e48ed8a6dcdd50ad87c6e056035523596d2ac2a150c4d8b39a9455ea159b0a9b4d553e62b42c7d939a3cd8b6da3c73e537146c9554e76437d50ad41b0deb
theorem b1032:Impossible (0x80000002100200000000000000000000000,0x809ff28240000000000000000000000000):=k 9 7 11 0x1e98c9f7b4e1316e5cd21397e2d1af086855c24a8864a946cf12c463cd9eb593e62a34c5bd6e385c803d50b01b87e96258f65b232dc55e57ea7dca913858d625d2b156681f35ca128cc82b
theorem b1033:Impossible (0x2100200000000000000000000000,0x8809ff28240000000000000000000000000):=k 9 6 11 0xa34c7b9faa3790ec9050c5c258527d9954c5245b8e571469c6c7ba8f715a94c5b966cc33e56484a73e580ac7217c224c7da48b718309966ce0b151c8f003dee304d98d3
theorem b1034:Impossible (0x20080008110200020000000000000000000,0x2a22240000000000000000000000000):=k 9 5 10 0x96ef760043e12b90412e40b4aa8668b971256212562b54e3
theorem b1035:Impossible (0x20080008110200000020000000000000000,0x2a22240000020000000000000000000):=k 9 6 9 0xed4c8fed8e8f9e8b0dc982d61a4d58221288f2ab4c14638d3885a6526af349a85e94904b
theorem b1036:Impossible (0x20080008110200000000000000000000000,0x2a22240000020020000000000000000):=k 9 7 10 0x429c13fd72bc3729efae539e40d66a734182add8fd6fb44249c2e5cf2a582d23eb0c4b85ab23efd68ab359ac77675590f6f957925793cf46d5f4cc06a26459f4e77c2a6035d33cd060a24d524f6b4b
theorem b1037:Impossible (0x20080008100600800000000000000000000,0x2a22250000000000000000000000000):=k 9 5 7 0xbdac4921ad31d4e6692ede6cf74192ce52a4bc64f3202eab
theorem b1038:Impossible (0x20080008100600000000000000000000000,0x2a22250000800000000000000000000):=k 9 7 13 0x856bb4d5ae335d99d60b50bebca9b30a2d7927893aaef24061b0964a07a269a650f81b659ad9a66b4eb64c9321e2ad055898966b606f8627566b44bc66b3235b9461d562b27facae47dd014c2e13220683
theorem b1039:Impossible (0x20080008100210000000000000000000000,0x2a22250400000000000000000000000):=k 9 7 12 0x4749d55c03cae1e96a33eae55261fd64b4146fd5f2b0df6b1eddef295b8d918cdc2de69d20128188d0b3db8700037ef4660a1c79b8588fc6bb558f910eceaf25b34c4bb04271a75a04c80d427b5df30cd76a561cccb
theorem b1040:Impossible (0x20080008180200000000000000000000000,0x2a22250410000000000000000000000):=k 9 6 9 0x3dbe05b9814e0dbf9487e348317f5e3e789313a444b56756033dabcf2126277acdaad8665a2d45ac3323ee1b5860e13211986d20744b53980cf6b0c3804678d0b
theorem b1041:Impossible (0x20080008100280000400000000000000000,0x2a222d0410000000000000000000000):=k 9 5 9 0x1ca7c009c7cc9e0188c7d43319a87fd325090653d204f86ce460833
theorem b1042:Impossible (0x200800081002c0000000000000000000000,0x2a222d0410000400000000000000000):=k 9 6 10 0x16f5e24f9b44764318b94f426bb36227342e16a10d6953d2d9409aaf9427b4df269f8670bf49587349a83
theorem b1043:Impossible (0x20080008100280000000000000000000000,0x2a222d0450000400000000000000000):=k 9 7 11 0x64967c849d5f58ad0efa564d5c11267b7abae60af03be90a40022589305cba20049e93cbe552b2cf694752b3dbb4dd9d5b139594976c532a5dbde72aa43e620bbb658745a1c2ac241411b932c8a4060f49829344624c14248052bead0b
theorem b1044:Impossible (0x20080018100200000000000000000000000,0x2a222d0490000000000000000000000):=k 9 6 13 0x8ca798c48484f31b9e2e2b1785996c96ee8de2ba87da2301d4d36557d76b4c82ce520adccc7cac5e49993ad66d56899556972384ce0314cb0459793083b242d2b
theorem b1045:Impossible (0x20080008100200000000000000000000000,0x2a322d0490000000000000000000000):=k 9 7 14 0x31327994a458cc06936e4c369ace693fe85875bcc9b0070342965b8d0e0b007d195578932fe26b9f8c4996cccebbc80fa52df3ecd261352400d31fd2e4078349b95d89a41c2ce1727de4400c4b
theorem b1046:Impossible (0x2000080008100230000000000000000000000,0x20002a22240000000000000000000000000):=k 9 5 8 0x1995a2e5878424e6d356bbb0eb853cfd6237c655a283
theorem b1047:Impossible (0x2000080008100220000000000000000000000,0x20002a22240010000000000000000000000):=k 9 7 13 0x28208de22f46d1b02875c24d9b4334abe5d2fc78bf912ca7cbe73a327cba424037202d326c5ae7912c8fba20050abbdb8cd2dabcce50f3b464f334b0301fcd0235253a5622a05371a22340b32ee5f980034a28d620a683
theorem b1048:Impossible (0x2000080008120200000000000000000000000,0x20002a22240020000000000000000000000):=k 9 7 14 0x644b4f0d5679eafacda04b0aaf32b4e4982f11e62b4e78c5ed5a5c2d5e10773488b225a32bf49d3e10643b958bccbc31eaf12c5ab8b4b81abcaa3ce936bd14a8ac020f1980d01b158e606b2ab438d86d5356c4ee6e881b419aaceb
theorem b1049:Impossible (0x22000080008100200800000000000000000000,0x20002a22260020000000000000000000000):=k 9 5 10 0x3979449a267de6899365e2c07b4477cda6b520b78d7a109291cb470053
theorem b1050:Impossible (0x2000880008100200800000000000000000000,0x20020002a22260020000000000000000000000):=k 9 4 7 0x1d7c657624936bd295cc802f883
theorem b1051:Impossible (0x2000080008100200800000000000000000000,0x20020802a22260020000000000000000000000):=k 9 7 12 0x56dadbca84ee771b693212911e2b18301a87dac65cee16a1f1429278cca77b6f86472aa62784dd6291bbc2ab5b935605ca7cf18edc0e9123e74ccc6a6df1833e20f6ab769350632e7f336b7683648c4d8b
theorem b1052:Impossible (0x2000080008900200002000000000000000000,0x20002a22260020800000000000000000000):=k 9 5 8 0xab24840077a84dd5898cc768a8eed89a31deb136b
theorem b1053:Impossible (0x2000080008900200000000000000000000000,0x20002a22260020802000000000000000000):=k 9 6 10 0x5cde4e31d9e2439eeb4b3ae6c9872584f2c755b0df167e1dc9892e5a356e942ec156ca42c391489923a1669a621318d5b13
theorem b1054:Impossible (0x2000880008100200000000000000000000000,0x20002a22a60020800000000000000000000):=k 9 7 12 0x51b57838deaa488349b24aa3a766fb60ae7e0ad55bbfa43ca4056ff46eb24e537c2a655bad569cc6992f854f76f91134888a624de883c50a49925e887c6794c120128899775adc01e8d552b992f854fc6c93c5b1b5b13
theorem b1055:Impossible (0x20000a0008108200000000000000000000000,0x20802a22a60020800000000000000000000):=k 9 3 4 0x1ad5226d76ec5d0b
theorem b1056:Impossible (0x20000a0008100200000000000000000000000,0x20802a22a68020800000000000000000000):=k 9 6 11 0xeac43a23ec93c66295ff4419ac92ab950085f76d33c611f5d924f5691774cd7eb98daa72ba097cd5e094932a313ada547664399b626690c558b896835db9d68366f903e3e22ad8b
theorem b1057:Impossible (0x802000080008100200000000000000000000000,0x20822a22a60020800000000000000000000):=k 9 6 10 0x87b60ea52940a21785a1441f4d4ade05299dcefd287b9b24f144a99e8add9a96fd3843a7854d54f6de449ef3f48b0a864eb6a1248035560f92a7596ab084e4894d46b96a3429b13
theorem b1058:Impossible (0x2000080008100200000000000000000000000,0x800020822a22a60020800000000000000000000):=k 9 5 10 0x451887e0554af5c322931205526d7a37460a258029aad469cd4c0af6b779d7f6f9e9cab
theorem b1059:Impossible (0x200000080008100220000000000000000000000,0x2020002a22240000000000000000000000000):=k 9 5 8 0x63636a524bfcb178003ddad4074a3166a47c0dafacb201c9a9c2031838bf59a98e6b
theorem b1060:Impossible (0x2000000a0008100200002000000000000000000,0x2020002a22240020000000000000000000000):=k 9 5 8 0x213546cbb07355031f78cdb354ec69a3bba66d3656a86c8155a138491108083
theorem b1061:Impossible (0x2000000a0008100200000000002000000000000,0x2020002a22240020002000000000000000000):=k 9 5 7 0x1c6b89e4d1d2e4c7aadc6928314f21873849a60683
theorem b1062:Impossible (0x2000000a0008100200000000000000000000000,0x2020002a22240020002000002000000000000):=k 9 6 9 0x1d497be3220e3a89755a033ce530da55a0f120826982950704812c2abe4ad032020cf39929d9b013f4c15a9d9d8e79c8d6280ea84fc69b2a8853389be1cf54401f3ad012c7b5b13
theorem b1063:Impossible (0xa00000880008100200000000000000000000000,0x2020022a22240020000000000000000000000):=k 9 5 7 0x3a6c0ad1266a59f7200d46e8be69451ba04fe3c8ea6b
theorem b1064:Impossible (0x200000880008100200000000000000000000000,0x802020022a22240020000000000000000000000):=k 9 7 10 0xc6cd45f24834d719f4c0759d44c99f114a7cdcc6c968cf73a35f18cc0763658a75a20cba524b4c8e76b4200d898271b92d1083e9bb5e671506458a45364bfddbe222a6eaeb8cceba6b13d1df3
theorem b1065:Impossible (0xa00000080008100200000000000000000000000,0x2020822a22240020000000000000000000000):=k 9 7 12 0x49b61c09fc4d0d5c4f33aa53ab06cc54972035713ce72871270ecc664be2490881b0eb0e6ea094e6934a882c4f351b59f01cf19e96d9126c8eec561ba71c68e5224e72a60a5109b13
theorem b1066:Impossible (0x200000080008900200000000000000000000000,0x802020822a22240020000000000000000000000):=k 9 5 8 0x3d2212a556b867a52a197c32d3247955ab1c96996eecb5c51ac35ad281863
theorem b1067:Impossible (0x200000080008100200000000000000000000000,0x802020822a22a40020000000000000000000000):=k 9 7 14 0x18d857a70a7cf46c91809a634c77cd2f09f29f394f9a5b24ab6cb17b003756a07045ed06d21e968be665dff4ab4ae7f609688fc89684d5c4e974af9c57a36abed6892f5432d5873e086e6e91151f60a16b700c31953
theorem b1068:Impossible (0xa0008100220000000000000000000000,0x202020002a22240000000000000000000000000):=k 9 6 11 0xc951c89518d432e94e94004e9f135fd362f54ef6a40046ad7817d3052837bf1b3440f346f1d7359166350680de6cd703040a6b6b
theorem b1069:Impossible (0x20000080008100220000000000000000000000,0x202020022a22240000000000000000000000000):=k 9 5 7 0xf488461a98d0a31665ca528e90a68cd62cd9466b5725ca5c80feca51abe51135e65c663
theorem b1070:Impossible (0x80008100220000000000000000000000,0x222020022a22240000000000000000000000000):=k 9 6 11 0x88032920789ad01f12464c59a98cc69addeed356bb12d99ad561ad6aadd9b1e9c0018cd659ae264a47ed1b169ba5898b319bc4622d24bfc9b0c6a3
theorem b1071:Impossible (0x80008100200002000000000000000000,0x202020002a22240020000000000000000000000):=k 9 7 11 0x2f3a205f7cce8162d319b018b59b63d819b20b6c81e4858addc6b11c6d8e06a3d5b244065c095bd72dc6c970da550106458ac051fad40e7a83cfb74045b8deaf558c0cd884ee768b4fb804ab5b6b52b026c7be67329e6472c55474cfeb
theorem b1072:Impossible (0xa0008100200000020000000000000000,0x202020002a22240020002000000000000000000):=k 9 6 11 0x84fad15927b48422fd68125eb501466970848054c554ee4c55b946c10aa8db9eaad6848481213542a6e31563c554695d33
theorem b1073:Impossible (0x2080008100200000020000000000000000,0x202020022a22240020002000000000000000000):=k 9 6 10 0x2cd80843db4d908e201533c80d56fa46c81d927dfb394ca6cf1445982a773b59ad98be48c15336533
theorem b1074:Impossible (0x200080008100200000020000000000000000,0x202022022a22240020002000000000000000000):=k 9 6 12 0xf2d355902fbe11cb6b1cb97b3754267b53bd8dbc896a0050a9ca9b7ec85026d6e86633528b59535640fe6e95a8be48c157c22b055a8d9d33
theorem b1075:Impossible (0x2000000000080008100200000020000000000000000,0x202222022a22240020002000000000000000000):=k 9 5 9 0x19789a9c72df4811b992885afd2e38ac66b9d8b55d1258a8aa12516b24a52a9c663
theorem b1076:Impossible (0x80008100200000020000000000000000,0x2000202222022a22240020002000000000000000000):=k 9 7 12 0xd2a7c06cb10b20496795aa1f2d7cb73656a819937490704b4940b70413992db1a13bcf8e6011116eb591614f5ac4e731a6556c76b64828a44ef4db55b99020490d39d8427f9428bc589992d6bf4813405284938d142329281ff3
theorem b1077:Impossible (0x2000000000080008100200000000000000000000000,0x202020002a22240020002020000000000000000):=k 9 7 12 0xcda6c3486dd2e245725f969a43496b31953f4882dcb4e245f240159f2d0615762c0695774f12070c5fd6098be48c61188d3146992cc157d2fd317cab53832c02b304d98acd146b9557d9abc807341f5e33
theorem b1078:Impossible (0x80008100200000000000000000000000,0x2000202020002a22240020002020000000000000000):=k 9 6 11 0x3cb375159922a679c21b2b335bc2a7c4d46ab7362d324957e49b3b1ce5d509c02aec5e671847d0576763a54191e6a47a8cf69911e6c5bd080c8054cd48f2a1e5c01362feb
theorem b1079:Impossible (0x2020020008100280000000000000000000000,0x82a22240000000000000000000000000):=k 9 6 12 0x3c6a1e259465b47a2ceb4713765ba08da424c9af249f66e84dd8bea649b8d261d74cc16e6d22e155c936bbda83
theorem b1080:Impossible (0x22020008100280000000000000000000000,0x2000082a22240000000000000000000000000):=k 9 5 9 0xeccae13ba13709a1b49f7ecd13d93e6052524fb38441e6d65e1d339523ea6f0f6b
theorem b1081:Impossible (0x2000000020020008100280000000000000000000000,0x2002082a22240000000000000000000000000):=k 9 6 8 0x31438190e2002ea6b53872f143837f32200278a1c7392b73e2f56d6b764ad4dcdd3959ab5e0cd4b
theorem b1082:Impossible (0x20020008100280000000000000000000000,0x2000002002082a22240000000000000000000000000):=k 9 6 10 0xf5a77e670be0ef7681f80bbb2a8b2ee0a4cc5dd0078b74027aaa5f1371a77e29339cbed71fb39ca0e7324dcb
theorem b1083:Impossible (0x20008008100280000000000000000000000,0xa2a22240000000000000000000000000):=k 9 6 9 0x9cb738ba8d7192c50b38b44f917fe69ba032c58a586d04e0ea6270e989e8c97d3958b23325c17b9920217eb2fd36276b0b4088ba6eca84d950854dd9b2c93240a79e9723
theorem b1084:Impossible (0x2020004008100280000000000000000000000,0xaaa22240000000000000000000000000):=k 9 5 10 0x14aa80ed58b551e002e7e3798e94e6810f32f07ccb3bdcb80792f16ae192e78e970c0b
theorem b1085:Impossible (0x20004008100280000000000000000000000,0x20000aaa22240000000000000000000000000):=k 9 6 9 0x5ccd65e4ae32573813dca1e65c5ba6681997fa512a332d4bc1ebe58f41aa32e713adee50323204426ccc07a358968aa070e6891cb100d898cf512b4f88c4ca7a3
theorem b1086:Impossible (0x20000108100280000000000000000000000,0xaea22240000000000000000000000000):=k 9 6 14 0x7cc9d98818f252e7ebb5929f306098bc521664f86588d1a6dd43c3e3539fcc41a9cdd28303b2492d581344f8044a82e4b
theorem b1087:Impossible (0x22001008100280000000000000000000000,0xaeb22240000000000000000000000000):=k 9 6 11 0x2d709a2e81dd78257dfb27b4a3e6442739cad1b1371b0c4e25652d3fca1765b84c12e5ea74b8723
theorem b1088:Impossible (0x20401008100280000000000000000000000,0x20aeb22240000000000000000000000000):=k 9 7 12 0x31538b439ac5982ca0d3ada70c04b503369a249cf89ee685956ea6c0ce5b49b61a97833d9f4de25f16884d999ed6e15757804a0dc8670b53986da00cf46a9b236fd93ef24aad5579ea649a1009723
theorem b1089:Impossible (0x20001008100280000000000000000000000,0x24aeb22240000000000000000000000000):=k 9 6 10 0x96ae6424248139564f0a1db0c5adb7027196aea64db3305cd925ce060448c0b0489fd76915aab57a3
theorem b1090:Impossible (0x24000008100280000000000000000000000,0xafb22240000000000000000000000000):=k 9 4 6 0x958bcc97395982c8f2a35044a109723
theorem b1091:Impossible (0x20000008108280000000000000000000000,0x40afb22240000000000000000000000000):=k 9 5 9 0xaa0752e197dab37a64137335a741c71ccd824ac06bb70562723
theorem b1092:Impossible (0x20000008500280000000000000000000000,0x40afb22248000000000000000000000000):=k 9 6 12 0xade1499a8d438b9a4d9d7af0f59aadf135e5a42440496a0731e6b98bd89e32a49a260fb6227874324af04b
theorem b1093:Impossible (0x20000008100280000000000000000000000,0x40afb22648000000000000000000000000):=k 9 6 13 0x4ac5f94735a9c24661f2a489d1dac8db204f501faf052fd7473cfb9b678b1026d96600ef323355e071886cd192890d6b53866d129b9946b5c76b23a26734d8072aeeb079c5996d8b
theorem b1094:Impossible (0x20020008188200000000000000000000000,0x82a22240080000000000000000000000):=k 9 5 8 0x6d25f821b5894bc1dcae001cbc009d33b582e32a4c48462e836ab4123
theorem b1095:Impossible (0x800020020008180200000000000000000000000,0x82a22248080000000000000000000000):=k 9 6 10 0x3cd25fdde79a339cb35a4c4183b61a4dc498bea439824a7f3c41bad5a51269d33d4b0d760913189a091b24c9871f03579c24bf848761ce78e364e14ceb
theorem b1096:Impossible (0x20028008180200000000000000000000000,0x800000082a22248080000000000000000000000):=k 9 5 8 0x1ab1982f970904f5b4ccb9ca50ba97934089bfd2ff46da6f04b7d88d0242723
theorem b1097:Impossible (0x20020008180200000000000000000000000,0x80000008aa22248080000000000000000000000):=k 9 5 9 0x2d4c211cbb383a10282f36f03572e99ee78211c8eb41bc5d6692fdcbc1d0475d9a6755fb3
theorem b1098:Impossible (0x2020008008180200000000000000000000000,0xa2a22240080000000000000000000000):=k 9 6 8 0x4be10817c1d63b5bba53163d110b627a92541977221a81794e120b6fba6e547678ac45ca166a65e2f8f0b
theorem b1099:Impossible (0x20008008180200000000000000000000000,0x20000a2a22240080000000000000000000000):=k 9 7 12 0x4a2cacb33e53e06d553278fcb2b95c07c32c95187c8ad138a331665cc962b9bd6d660f31644d3a8abe7a3dcb55932f11a274a3e196aa20f915c65ab46973220b382e1c07c6a43e110d47c8aef6b710b08f84432d4b
theorem b1100:Impossible (0x20000108180200000000000000000000000,0xaaa22240080000000000000000000000):=k 9 6 10 0x1d220c2a5afea0dab4c93441c62603cc8907317ab12356e7720352918379be5050342dd2f92afd118e2384440e2b
theorem b1101:Impossible (0x20004008180200000000000000000000000,0xaab22240080000000000000000000000):=k 9 6 11 0x1f3a0b8031ca3202e5cc439c403acdc20ce211ac0b995a12a9700764c16320ca0033ac46b042844fc4658052f668894c131621908e53c5e8fd261d88445dab1723
theorem b1102:Impossible (0x20040008190200000000000000000000000,0xaeb22240080000000000000000000000):=k 9 6 10 0x2374e0036b10a7a1c625130104c36a97ad928982d01e93cc910981ce186dd391735daf29a6641889ac59f3
theorem b1103:Impossible (0x20040008180200000000000000000000000,0xaeb22250080000000000000000000000):=k 9 7 12 0xdabcc5f3c48c00f55ebc0649613588d52f2b14ba64f99222962ce26d1097ea01f66418d89be60802d74480b270b44ceaf6acd3e6b35a8eb0be123f18a50e746a079addacf955ae78b14a1c89af00696686113d54859b0ccb
theorem b1104:Impossible (0x20000008180200000000000000000000000,0xeeb22240080000000000000000000000):=k 9 5 7 0x3114e5619b5127e5e0078be31ca703e5566b4efe2ccb
theorem b1105:Impossible (0xa0000008110200000000000000000000000,0x82a222c0080000000000000000000000):=k 9 6 9 0x2269df8b5bbe4f0caed4e9048e1314439d4140f160e6be47595db304d5e813688f075ed2432b507bbd20725b29f1bbe2c333591e2ea50795853
theorem b1106:Impossible (0x22000008110200000000000000000000000,0x80082a222c0080000000000000000000000):=k 9 7 11 0x142edc5db3b7eb2b4262a091dd306a6ce63e694f511db08bc56bd1e1c3a41b5a29dd0696eb4b84a3ccf9e9426094e524eb4123948b0f85ccae549479e51f1b9853c51211bc5ef9210703
theorem b1107:Impossible (0x2020000008110200080000000000000000000,0x82082a222c0080000000000000000000000):=k 9 5 9 0x31a79da62bdbbcf327c5e110492b118e58b6bebbfeee606e9a8fa2ccdd2859336511a5853
theorem b1108:Impossible (0x2020000008110200002000000000000000000,0x82082a222c0080080000000000000000000):=k 9 5 10 0xa9aca7c22d8929a9bae440b16235cd5f2584ddae062058d1345a243fb6e053
theorem b1109:Impossible (0x2020000008110200000000000000000000000,0x82082a222c0080082000000000000000000):=k 9 7 10 0x330326a8d2274cdac4f988d0688da61f2e9fa48bb5dafeb87cf6a7892d129b5aa8ff234d827a9fe7c72a226b0a753546e97e9e0c5a53d3e7da88da925c0447855f478f12d3c9944d949b9510994d12aad4c59c4dcc29a73
theorem b1110:Impossible (0x80020000008110200000000000000000000000,0x2082082a222c0080000000000000000000000):=k 9 6 11 0xde4025794270da2129a6d4bdb92592f7d6d33fad1fad489d2b84fdf95a0c530dc06e576c5cf892d292a233afd3acaad262b6253111f96a725a73
theorem b1111:Impossible (0x20000008110200000000000000000000000,0x82082082a222c0080000000000000000000000):=k 9 6 10 0x3a4401cb89b4401344876f9524da20070cc66a7314db040532b39a4dd8fd2da31a22068b429a3b4e34990345a14ceb7cc9e943c81d48469b488214f0a755b33
theorem b1112:Impossible (0x2020004018100200000000000000000000000,0x82a222d0080000000000000000000000):=k 9 5 7 0x2126facc6cb4b2cca8f7d86c4b4c7fa00eb549f0b8c2ab
theorem b1113:Impossible (0x2020020018100200000000000000000000000,0x86a222d0080000000000000000000000):=k 9 5 7 0x1ada9b85e268b5afe9dc916ca14d8b528436675f4d3ef6a5ceab
theorem b1114:Impossible (0x2020000018100200000000000000000000000,0xa6a222d0080000000000000000000000):=k 9 6 11 0xad4c5e13a28b876f926b5cb3a7dab9e6998b8dbc3469ce1da226289ba33af132aac4f0902bcb0d953bf53d482d931305926b4e5495a8b9b130a4b10d8059d6234cff155853
theorem b1115:Impossible (0xa0000018100200000000000000000000000,0x2000082a222d0080000000000000000000000):=k 9 4 9 0x18a67b280c281c18530fe5bc85053426dc
theorem b1116:Impossible (0x22000018100200000000000000000000000,0x2080082a222d0080000000000000000000000):=k 9 5 7 0xbb428018d00144e6234f9f798d01a13653223fef45e82c0a6dce922c10012b
theorem b1117:Impossible (0x20000018100200000000000000000000000,0x2082082a222d0080000000000000000000000):=k 9 6 10 0x12ca80c969a7e68c785219f598076f62c39288e926414f958fda0a20d9980d410a14005355c2a0c464a274a6ab71283fadcb
theorem b1118:Impossible (0x22000008100600000000000000000000000,0x82a322d0080000000000000000000000):=k 9 6 10 0x20b2c8c460be932f282982df1e43bc9b8912d130aad07d7f935b559a9adaac48eb04c86f192055e7941e948e4b
theorem b1119:Impossible (0xa0000008100600000000000000000000000,0x2082a322d0080000000000000000000000):=k 9 6 10 0x12098656ec969b700d7d3558948c16b05ae748218499b12ab1292c26c82afee64f94d091e535501e0d1357a044ad33a01a0a4ccd70b91853
theorem b1120:Impossible (0x80020000008100600000000000000000000000,0x82082a322d0080000000000000000000000):=k 9 5 9 0xf5a6ec404075213ea4efaa41f5e280abf4a4b
theorem b1121:Impossible (0x20000008100600000000000000000000000,0x80082082a322d0080000000000000000000000):=k 9 6 10 0x1cd56901d768504297ca2273874db259e4f275a01180c66b4d41542352d99e2d5204a60928488c66b5722167a446a5a2757963c8b5214cd8b4d1fa2526690534181723
theorem b1122:Impossible (0x22000008100210000000000000000000000,0x82a322d0480000000000000000000000):=k 9 6 11 0x4cd5304c85e6405ca85fe0caafdac882741b53699a0df66cb3c927579b106c9c96c334aabf6bcca0feb653211a23dc91119ee4882ccac29ee4c98253
theorem b1123:Impossible (0x20000008100210000000000000000000000,0x2082a322d0480000000000000000000000):=k 9 7 10 0xf58746158a1c32c4e9925918534cee4c0548f0689abdcf91f5ae72841e4efc3b2ed08d9982768d8cbb55586d41a71cbc529819685276faac48472355c382e17305951a808f4603
theorem b1124:Impossible (0x2000020000008100200002000000000000000000,0x82a322d0490000000000000000000000):=k 9 6 10 0x6df3f942687eb03d4c082cf26c62a4a33b664a23a4c1f13b5d560fd49b9b1d81c0da15853
theorem b1125:Impossible (0x20000008100200002000000000000000000,0x2000000082a322d0490000000000000000000000):=k 9 7 11 0x6a429a90eebcaa367deb926fb49b40f6fb4125e6499848314124c46e5faddaba464b90393c96c954062309a14f53c3509fb249f5c163344605dab90a780eb6b90aff580b99ad0ab2cf2d5fc9a6fd7801688c0723
theorem b1126:Impossible (0x20000008100200080000000000000000000,0x82a322d0490002000000000000000000):=k 9 6 10 0xed22022ed305cf94bbd9344b8f90a513b23338c8909e4be9cb4dbc46219b8169d93468913e00a7d296094a92fcb50b983252669053d4fd723
theorem b1127:Impossible (0x20000008100200000080000000000000000,0x82a322d0490082000000000000000000):=k 9 7 11 0x26fd12eb512befad3eda4c725244be144d76d935daa5da8965e9427b552faed44a4b72c942866a2605f330144bbb206da293c40528992e505296cced44a4f1014a2fcb64c36f951297a3
theorem b1128:Impossible (0x20000008100200000000000000000000000,0x82a322d0490082080000000000000000):=k 9 7 9 0xfcd17e68bc764ab57397c33c764095e7804d970b44f145c8f521de8bc026cb82d699e5ab8b257808e13bde125cf860d104b53f20a6890027928ca90905382c9365e4c026b0442fb2c4bd1a73
theorem b1129:Impossible (0x2002000008900200000000000000000000000,0x20082a22240000000000000000000000000):=k 9 7 11 0x2a6dcee10451ad7a8d9ae0623408f98cf493ebddb28e4067ca67f9b9fc136b8da979f07854d6b65b8fae7b7bb39b4cfb254c29f65c69dec4aac666b40f2e1f099ba6d6c52a9827cba784a66e9abdd4ab2a7536af61b5563dafeb
theorem b1130:Impossible (0x2000008900200002000000000000000000,0x2020082a22240000000000000000000000000):=k 9 7 13 0xa8b42b1cf07a400189c9249e664942fd29415e65483de9224e3bd04649e3d0d2807491ee190a4ac59ad68d04a03a53f481c320788607c0ac5814ce681e7c24e32a99cd72e54c9bb6d85ce09ce7db932299a628f9aa74cfeb
theorem b1131:Impossible (0x200002000008900200000000000000000000000,0x2020082a22240000002000000000000000000):=k 9 5 11 0x34891a78b5dad598d5a9add689dc6eb04aa8a989f5db232c2cba2a5ad7639dbf443
theorem b1132:Impossible (0x2000008900200000020000000000000000,0x202020082a22240000002000000000000000000):=k 9 6 10 0x29b2f0b9720f049480b31addd2a030d5ad4ac639a6c9501484eb4cb699f5b57aba9b9d98d5a8274c474643
theorem b1133:Impossible (0x20000002000008900200000000000000000000000,0x202020082a22240000002020000000000000000):=k 9 6 12 0x1a7af61e565a424694ae2cd2690ee258cc9619e755cd70b74976d56bb719b56ab44e946ee49fbd2b8113568b5d8cb367122dff443
theorem b1134:Impossible (0x2000008900200000000000000000000000,0x20202020082a22240000002020000000000000000):=k 9 6 8 0x9da070a2d79dab5842a58c06e12000d0a6195ae45c648aa9fd64a69b182639cd53eb25659a0ae726361ab7d8cd354faf19d33
theorem b1135:Impossible (0x2020018180200000000000000000000000,0x20082a22a40000000000000000000000000):=k 9 5 7 0x106c50d6d57ede527dfd40b1481e00caabba60853
theorem b1136:Impossible (0x2020018100200000000000000000000000,0x20082a22ac0000000000000000000000000):=k 9 7 11 0xd4dd70a114654a855325a7c3200f48032433426235cb89c087c32ed5028442c02c03e5884432db9a0df480f481133ba64badd369955754e12e7640bbc9130a6234fb91723649100f1ee7c01234887b8032d6b
theorem b1137:Impossible (0x2008018100200000000000000000000000,0x200a2a22a40000000000000000000000000):=k 9 5 8 0x11a2dfd446b1059957a52b05e43d7160564b5082df09de58b824ab4a464a205815953
theorem b1138:Impossible (0x2100018100200000000000000000000000,0x200aaa22a40000000000000000000000000):=k 9 4 5 0x94039dd509e28f733d6b
theorem b1139:Impossible (0x2010018100200000000000000000000000,0x201aaa22a40000000000000000000000000):=k 9 6 9 0x65ebaa80fcff9220171972ebc51b43eaf1fca5e85d86ad97d4aba56c3a5d2054a0b02bfcc87af84c7686d0a9a1e654fd436bd32242d91a5f0ccb
theorem b1140:Impossible (0x2000018100200000000000000000000000,0x201baa22a40000000000000000000000000):=k 9 6 11 0x11bd464d4e12ab6c175661247eb84148f02b561f3854be33cc30dce46dd24654eb6b7770b374a47c3ac8558322501a53
theorem b1141:Impossible (0x2008008100300000000000000000000000,0x20082a32a40000000000000000000000000):=k 9 6 9 0x14954e571952fae404d3261a4b44d89a928d91b8cb30897793e6974a55fe96bd1715fac1ca9a41cfa41e2f413e52326b
theorem b1142:Impossible (0x2010008100300000000000000000000000,0x2008aa32a40000000000000000000000000):=k 9 6 12 0xfcd920449906db21202d0327c58eab1da67811ad811d2fd25624c168704a18aecb11258c2bacd84067af226b73a87bd4611a54930a4fd4520b143a2c92e413e52ed4ae6b
theorem b1143:Impossible (0x2001008100300000000000000000000000,0x2009aa32a40000000000000000000000000):=k 9 4 5 0x9249f1d91e51bca996222b
theorem b1144:Impossible (0x2020008100300000000000000000000000,0x2009ba32a40000000000000000000000000):=k 9 6 9 0xaac12f15a942304f0b581a3314e576a2515ccd025d7950250f67b48a540dc62b784aa9757c08cf022c0b
theorem b1145:Impossible (0x2000008100300000000000000000000000,0x200bba32a40000000000000000000000000):=k 9 6 11 0x256eff92afc32b4aa4c0ed6048d66c071bac9c2f51b27f18a72b9afd3c1c2528de12315b34146481c5627
theorem b1146:Impossible (0x2003000008100200000000000000000000000,0x20082a32a40100000000000000000000000):=k 9 6 11 0xcdb54245505c668b128158e559d8f6a8482be6d21eed022e116a95e292a9b2d22aa6d7f5d2851009ba5ed42daa91a258532a6eb54214972dacc6e97c3
theorem b1147:Impossible (0x20000003000008100200000000000000000000000,0x2020082a32a40100000000000000000000000):=k 9 6 9 0x176a11b807b520dfbc28944aed4669d607aed21c644ff5b90a715fe42803487d6d5e56f34c7d2525207b5053067abf519b23a52b2a63369354f69e9fe484f3f242ab0e70d6b
theorem b1148:Impossible (0x3000008100200200000000000000000000,0x20002020082a32a40100000000000000000000000):=k 9 6 13 0x4ed162b745281485ca0a5aeb2d55492ca98cd59ad92a725e130db7df46d30c6156387596a216106d1cd16553cc90e1a2568a99ad8426036c151caf993b51ae584be60efeb
theorem b1149:Impossible (0x3000008100200002000000000000000000,0x20002020082a32a40100200000000000000000000):=k 9 5 7 0x636d973f564ed4a0b309ea4386342b5670fd6d572291b237874cfeb
theorem b1150:Impossible (0x3000008100200000020000000000000000,0x20002020082a32a40100202000000000000000000):=k 9 5 9 0xad43c522652549ab0d324940a1579db17ab391a84fae99ced0a560e6a8142a773b
theorem b1151:Impossible (0x3000008100200000000000000000000000,0x20002020082a32a40100202020000000000000000):=k 9 6 9 0xb509a3374b2a759566b94157873eb850ef0a3374b2a2a75930ace16c7f386eb69315385a83b5a13bc8f1b9c2a9e678e840a3e78553a67f5cf3
theorem b1152:Impossible (0x402000008100200020000000000000000000,0x21082a32a40100000000000000000000000):=k 9 6 11 0x24eb85a92ec6c9ad1c72b15fa7810ed628832b8ed984d3223b2a56dc14e560c85e0e3fae1b546e031592d29e281e4376a50a895b72b3c7b5fadc623
theorem b1153:Impossible (0x402000008100208000000000000000000000,0x21082a32a40100020000000000000000000):=k 9 5 8 0xea143983f001d24f3c2c623b62cdfc953fcf0e4bd1ac5c8e6b48e4cba7c088d69d40feb
theorem b1154:Impossible (0x402000008100200001000000000000000000,0x21082a32a40108020000000000000000000):=k 9 6 9 0x1669ed2a7eb7de737aa13e1a25afb5bc3567d67b6cf3b40b9db25fe4c9f9aac481524eb2c311eac5ed5d8253
theorem b1155:Impossible (0x402020008100200000000000000000000000,0x21082a32a40108021000000000000000000):=k 9 6 10 0x295812d4adae14617364e570523ab192586ed6e7032a1b24ac0b2481ec293e942e0b1ab7dab9b3930eb74fd09945b10870b4b32461c3898491c5188e3
theorem b1156:Impossible (0x402000008100200000000000000000000000,0x210a2a32a40108021000000000000000000):=k 9 6 9 0xe9d20aa4e970dd254ef30b8d59daa339db6b5b8e2470fd6cf03750a929054c47495601d66e935f25a53
theorem b1157:Impossible (0x2000002000008100208000000000000000000000,0x421082a32a40100000000000000000000000):=k 9 5 8 0x5ad26c41315e21e60b96ed696279c52921dceb
theorem b1158:Impossible (0x8002000008100208000000000000000000000,0x2000421082a32a40100000000000000000000000):=k 9 6 10 0xc58a311c908d6c1f800df681e159adb511a32c7e96241d592334b1f1496c8e285cf72c76a45f8be4623567cfeb
theorem b1159:Impossible (0x2000008100208000000000000000000000,0x2008421082a32a40100000000000000000000000):=k 9 6 12 0x12acad4c5ce979b25a8c99ad6bd49c9e1347914522d60deedaf5907199d485e609f0c985351bc1ca4ffcd9f34159e6c62335ac99ee036c3133a81d6429da90feb
theorem b1160:Impossible (0x8002000008100200020000000000000000000,0x421082a32a40108000000000000000000000):=k 9 6 12 0x15023e65e948903db9b813da9f00e94f14f6e5e6309d2d247b9f3022a6599e1d5170d6b54950299ab0daad490e8b352114d8973d3afeb
theorem b1161:Impossible (0x8002000008100200000000000000000000000,0x421082a32a40108020000000000000000000):=k 9 6 11 0xeb4b805499cc7ce0f2a047c2a6a9e1fa81fea7524c06b905091862306b2ac6a3e7e98bc86d73b4017354b5e8d1fc39da75817f5b2c1d58ca54fe9669f30a70883e45e41c253
theorem b1162:Impossible (0x2000008100200000000000000000000000,0x8421082a32a40108000000000000000000000):=k 9 7 12 0x317801ec972093d2878a9a32c95c8bc02c069d4d30d6bb503a5399b5781f55ed40f3e10c56ab98e1b5fd6499ac572c27002d4684d3184f810cd69adaac86d38c46d96ce3315fe7d4f36c906264b37aed02ceb0cb82145853
theorem b1163:Impossible (0x2000020018100200000080000000000000000,0x22082a22240000000000000000000000000):=k 9 6 8 0x18e1e132e16a68a31a94334f772217059aa68ba0d2acd6d8c075bd8a5d78cc52855322077884d66d6e75b14f78e59f3
theorem b1164:Impossible (0x2000020018100280000000000000000000000,0x22082a22240000000080000000000000000):=k 9 5 9 0x2cb17a271a1976e246ca664f8ebc5a226689109493
theorem b1165:Impossible (0x2000020018100202000000000000000000000,0x22082a22240080000080000000000000000):=k 9 5 9 0x356d30a98a84cdbb0d1204f02afe8c5c25c6d53d664524
theorem b1166:Impossible (0x2000020018180200000000000000000000000,0x22082a22240082000080000000000000000):=k 9 4 6 0xa42bd2b1249fcf083344b
theorem b1167:Impossible (0x2000020018100200000000000000000000000,0x22082a222c0082000080000000000000000):=k 9 6 11 0x1db70f1ceb1c6853926396264bd9261ec476133d4b10d98938dc493046a1322e8bb9a14bbf9adb9bd4566cb4293669d59ac9bd6ed06b1645c249beb309c258815c4b64e3719a4cf668349b624266cceb
theorem b1168:Impossible (0x2000020008900200000000000000000000000,0x22082a32240000000000000000000000000):=k 9 6 9 0x39167864910b3c4d60f5ec2570e4901cd6b58250ac290e458b5b578a928dc1d2b576771b4cb9a84c33444cceb02d540eaaa593e26530a843
theorem b1169:Impossible (0x2000020008100300000000000000000000000,0x22082a32a40000000000000000000000000):=k 9 6 14 0x72f289355e5acdcd619e64e6021531f2abee9ed3119301ae5f285386684a8ac208afb367a2400580d9aacf80d72d6b
theorem b1170:Impossible (0x2000020008100208000000000000000000000,0x22082a32a40100000000000000000000000):=k 9 7 13 0x314f2c4e525d094c41633516e6ac788da97952dab05b6524858bd8e669d78a838ad5609a96224d832e026a06aac02988cf2141661983dd2a829e5b8f5325dc68cecea669518990cd7d3e4c8f951661344b83d590d6b
theorem b1171:Impossible (0x2000024008100280000000000000000000000,0x22082a32a40108000000000000000000000):=k 9 5 7 0x3535b44bcc27a922f15894dca8b99aa2266ecdd6ab
theorem b1172:Impossible (0x2000024008100200000000000000000000000,0x22082a32a40188000000000000000000000):=k 9 6 10 0x35ab885532064a48f01be5f89ac069158c0619abc06f8ec86b62688b5af36cf29245c6d63f94d512d33c9158c168cd9e68302d96864c81411c2dc278f163d56e3
theorem b1173:Impossible (0x2001020008100200000080000000000000000,0x22086a32a40108000000000000000000000):=k 9 6 9 0x150c9adb190019272936a52966ad5e644bd6ecae1ab22b2491fe4f0c91210d6b5ce3d5f6586e3
theorem b1174:Impossible (0x2001020008100200000000200000000000000,0x22086a32a40108000080000000000000000):=k 9 5 8 0x34eb0a82832b4d12d781452d20cc6801c8576319ae3
theorem b1175:Impossible (0x2001020008100200000000000000000000000,0x22086a32a40108000080200000000000000):=k 9 6 9 0x1d361d8a921bad110fe68a294dc9ce6b6888784e1247b004e98ac8b755a7540d7f002e281a4ff021e6d71af3
theorem b1176:Impossible (0x2000020008100200000000000000000000000,0x23086a32a40108000000000000000000000):=k 9 7 12 0x3d3d96bee8a401b2d6e6f00f1b428f9e52d72ab7dd293016697040ef348de4391e4c80e3486d5ab3324386134590192c05901c62a97ad761d94d26ee76bb5c8d72e14cc06e934ab33e72a641e29755813
theorem b1177:Impossible (0x80000020008100220000000000000000000000,0x2022082a22240000000000000000000000000):=k 9 5 7 0x48258baa3293722c281b40f3ac97a4bde2d784435a7425c2140e6e3
theorem b1178:Impossible (0x80000020008100200200000000000000000000,0x2022082a22240020000000000000000000000):=k 9 6 10 0x1add0b04c6ed34ef266d342840a9a06e60ea409d5ebc1491c398a489e57a9abfd3c7af281108b0e127a981b35af5357ea6084587006d9ce8d9a13
theorem b1179:Impossible (0x280000020008100200000000000000000000000,0x2022082a22240020200000000000000000000):=k 9 6 12 0x5cd260778cb05bcd6ab1c7558a932a857b9896cb49fadcacd4b1373dad3260b5a138b34e37abc89eadc52673941916cab7e2a13061b3
theorem b1180:Impossible (0x80000020008100200000020000000000000000,0x202022082a22240020200000000000000000000):=k 9 6 11 0xf912223606d360930d36e256369a8b439a6dca53c4b21a25b805cc86952eb7b9463425560902e61c74cc55a6d8e2a140b1586fc5c291429b35ac36be44b71c13
theorem b1181:Impossible (0x80000020008900200002000000000000000000,0x202022082a22240020200020000000000000000):=k 9 4 6 0x2b3562f205ba5bba114b148b16b
theorem b1182:Impossible (0x80000020008100200002000000000000000000,0x202022082a22a40020200020000000000000000):=k 9 7 14 0xa4e1785d982e37a84009af36cad26dc67b7a64918424cd581404eab05a0dd0807cd45385af4e531373555e5124b2f6e031c2d300261cc558f150a3b30e05096736b74130701156831d805ced5ef0873125ac8b
theorem b1183:Impossible (0x80000020008100200000000000000000000000,0x202022082a22240020202020000000000000000):=k 9 6 10 0x45adc26e2b58f64ecc2aaf01ae725ca2187301b60d99ed562df941b48688173220ec08d0e38c56c11e2a1cdb225ba9b329dc13
theorem b1184:Impossible (0x400020008180200002000000000000000000,0x82022082a22240000000000000000000000000):=k 9 5 7 0xa80dba7036afaa62b4dea9c364d6d21b16a006894175103
theorem b1185:Impossible (0x2000000400020008180200000000000000000000000,0x82022082a22240000002000000000000000000):=k 9 6 10 0x2a6e65f6d566301bedeb30c527955dd3dae198d65b59bb5128ac13d7b72c9b1799b5d66b362b953855754d92240ef1429c0962643
theorem b1186:Impossible (0x400020008180200000000000000000000000,0x2000082022082a22240000002000000000000000000):=k 9 7 13 0x1d6abbad0e71712a8c5a825ec9169342642d561c0da2453b8562aa4f3826b3498250463f07b542a66189f2e17e1b7c2d6255fecf56d8ba7595262cd690c06c3b7eb2ab062b54a5b52b2a9c530db8de12548a60eed6284bbe5dbf5954f0b
theorem b1187:Impossible (0x420008180200000000000000000000000,0x82422082a22240000000000000000000000000):=k 9 6 10 0x94b1f5b7870981c252c7f00e6dcdf69971612b1ea3251ef89119921314f87c586da6ec7a122865d485787830db4dccbc25470b708e84b8743
theorem b1188:Impossible (0x20008180200000000000000000000000,0x82422482a22240000000000000000000000000):=k 9 7 11 0x1194e0cf8cb4a8670ca5146abc3048b311a2b83a095ad7e9f48972a7c227e9e2fd204954351b143e5081c3065ce3301470468e88978388cb0b41a8b4a9e1313b55075fa40a57b825ca48980db208c1b2f1714d4b
theorem b1189:Impossible (0x2000000000020008100280000000000000000000000,0x82022082a222c0000000000000000000000000):=k 9 6 12 0x1cb3785036897959ae56ab04a5edc04e571581319ac5ce9dbe1d9688ab5ce69281cd46c52abb5502580d9a366a5d6f7d2dcf8b95958a603493803998c9334a339b838a870d6b
theorem b1190:Impossible (0x2000000000000020008100280000000000000000000000,0x2000082022082a222c0000000000000000000000000):=k 9 6 12 0xa34c3134dc1cb97a54535013d4ed06d363161b78603e205a1c23ca9c16ba2f32ca04e262d41845ab454d899ad1dc4c41a903b1609b9ca3d4f0ceb
theorem b1191:Impossible (0x80000000020008100280000000000000000000000,0x2002000082022082a222c0000000000000000000000000):=k 9 6 10 0xcca030c5c0a9992262a22a313d5305462add04dc6b17071aa33afd203409a8d76e459a78b36453
theorem b1192:Impossible (0x20008100280000000000000000000000,0x2002080082022082a222c0000000000000000000000000):=k 9 6 9 0xa34c06d8a7099cd51b14f8a78cd96e6629e4eadcc4c96c57cc972c116692a62962e8b14be5498bd48775183c40422ceb
theorem b1193:Impossible (0x2000000000020008100202000000000000000000000,0x82022082a222c0080000000000000000000000):=k 9 6 8 0x22d0483c5d4d8b45b55f59838734d0f6b39a8441aa006b46cdf6f0427d79ef536a855cc31379a5415c73aeab
theorem b1194:Impossible (0x20008100202000000000000000000000,0x2000082022082a222c0080000000000000000000000):=k 9 7 13 0xe5c54489717813e241aa1887b609a0da2f944a29ad683543eda262e02976b83d6c2d6245306a96af87ad3ad1a0d7f08ac099abedabc098e706cb547062a1eab140366037db42c7b8354913849514450d9a9629add0adcd09c5d53
theorem b1195:Impossible (0x20008100200080000000000000000000,0x82022082a222c0082000000000000000000000):=k 9 7 10 0x1b48b89d3c44bf8260362b8303c674ab7ead818327988d5bc0297151623438b7800da05acd007ca0a5c5e179b67844490a110733ac66895512429540588d2e0258f3004dd35405f2b8645609c1ca3c02714500314b1f540a61fc5d33
theorem b1196:Impossible (0x20008100200000000000000000000000,0x82022082a222c0082080000000000000000000):=k 9 7 12 0x4b87a0446ce506870b7a902a8099b31245816034d80701a6c026034d8a5b5639a0bcaa366266839ad6fb6af01b4301a840e669922108b8ac5283459de681f30f421168375b85146037863370f62f8b
theorem b1197:Impossible (0x2000008008900200000000000000000000000,0x220a2a22240000000000000000000000000):=k 9 6 10 0x3b7cf09163d3f3e73a52f152b8687c5ad620b7ce0304cb6ace6b17080792a6b45cf83ac0b
theorem b1198:Impossible (0x2000808008100200000000000000000000000,0x220a2a22a40000000000000000000000000):=k 9 7 12 0x32b2ad608873a6d02c156b0549684333655a10dcc152025a22c4b74ade8910d48ad1ca71ae44f70758cf7d20920c0ba18ed526bc722296af22f1b8d46b83a47c20c0bc1a317d28167360854c271913
theorem b1199:Impossible (0x22000008008100200000000000000000000000,0x228a2a22a40000000000000000000000000):=k 9 6 11 0xd966111d223787fdff2ccf8bc023406893304f63d66257c5b73068ce6f10b334c57152e93b1abfee8b628af659a0af4999ba53bad101012d18bcafd2625566b449c743
theorem b1200:Impossible (0x2800008008100200000000000000000000000,0x200228a2a22a40000000000000000000000000):=k 9 6 11 0x14a4cd009ca69de16c9046d1624b4d5452cc468781ab9a25fcf8f8baad168913012159d609922ae96430482719b5f34093af0b
theorem b1201:Impossible (0x802000008008100200000000000000000000000,0x208228a2a22a40000000000000000000000000):=k 9 6 11 0x2d6c8100c1d6489d6de2c4b13bf8f048171415e956452478938c09898a68e2444c5e2f0b
theorem b1202:Impossible (0x2000008008100200000000000000000000000,0x8208228a2a22a40000000000000000000000000):=k 9 7 11 0x2b6d5e4395068b66b944907cbfdc8849c785aa892a40fc186476816b4c328b4eb8ab9d8568a2d4be81ad01e0d16a5ea00507a7aa47890b335702585de4efe3d6b140b8a0ac5516d5625a5c13
theorem b1203:Impossible (0x20000008008100200000000000000000000000,0x20220a2a22240000000000000000000000000):=k 9 6 12 0x2d7a8b69991eb6d6d6277c5bcb8e345aaa816b70d981b3365ad3568c545b670b65d543f8b626e5d2ab054c8592505e8839e132b88c8b086098ad89ead82f4b4cc1385df354e37c24e057a3
theorem b1204:Impossible (0x200008008100200000000000000000000000,0x220220a2a22240000000000000000000000000):=k 9 6 11 0x1169285e55c7ea439b33c49d3978aacd5a74d504c32d585e8c13892264b87f16cb4eb0839b8e9494a98bd2d1ac58588dc1034192f4e99984e1a443
theorem b1205:Impossible (0x8008100200000000000000000000000,0x222220a2a22240000000000000000000000000):=k 9 5 8 0x2ac5ed5a75a61b7cd3b8cf2d514798a6a52cf2b5ba7469971b33
theorem b1206:Impossible (0x200010008100280000000000000000000000,0x220aaa22240000000000000000000000000):=k 9 5 10 0x1cb8dce80f342424cd18c270b3c048977262654e17281ce1da81dcb4b
theorem b1207:Impossible (0x200010008100200020000000000000000000,0x220aaa22240080000000000000000000000):=k 9 6 8 0x35b04c20ce33b9a6b76b2632d5aec445a15e8cebc4fd7d04c31a036b71fa49629c9f802c512683
theorem b1208:Impossible (0x200010018100200000000000000000000000,0x220aaa22240080020000000000000000000):=k 9 5 10 0x94c39f1283a5762b098c43ad96ab247601f641192acca9a30533c2b
theorem b1209:Impossible (0x200010008100208000000000000000000000,0x220aaa32240080020000000000000000000):=k 9 5 7 0x1eb07c5b5c674b7b9fa9d2f364a9322f157bfaf7335b62298b3
theorem b1210:Impossible (0x200010008100200000000000000000000000,0x220aaa32240088020000000000000000000):=k 9 7 11 0x42dc6312cf8941fa52a476a1475a26d84c521d2b092d581365b572c2801a8930c809e7430ce9dc6cde75e6453c49045fa85fa3b1b0db00765b6431bad2291a0f06b3781ad8126eb9535f2892ce15913
theorem b1211:Impossible (0x200000108100200000000000000000000000,0x220baa22240000000000000000000000000):=k 9 6 11 0x366c2f0d5c5812f16c206a5af57c5e650380e779b39b392f5b09b549ab95b3e2507c5e0df3678a7103
theorem b1212:Impossible (0x200001008100200000000000000000000000,0x220bab22240000000000000000000000000):=k 9 7 11 0x1cba794c9cd44b4703a4b92f7a1c6d93ca74787e0633ce9dabf4e859a7de47022b5594c0dc6790da872c971ab65b07e1a563b521e0c76e9c8564831604d6699deb8af0e86cb6411fd48f6336603
theorem b1213:Impossible (0x200004008100280000000000000000000000,0x220bbb22240000000000000000000000000):=k 9 6 10 0xd364f95d9716429624d126244d65902fe1398ac435bb406654130e6cb75284919b3d2e003
theorem b1214:Impossible (0x200004018100200000000000000000000000,0x220bbb22240080000000000000000000000):=k 9 5 7 0x1894a91a83746073ae15067369295d8dd4cbca4f9ae5786509326033123
theorem b1215:Impossible (0x200004008100600000000000000000000000,0x220bbb32240080000000000000000000000):=k 9 5 8 0xf49805906594eb5a863d1bad226a2969b4cbe26450fa68331c99603
theorem b1216:Impossible (0x200004008100200000000000000000000000,0x220bbb32240480000000000000000000000):=k 9 7 11 0x6256ba7156991d683104f96452344832a3f0993c0ca065933cc822da6c805a65030ce560c82763866ac8393b4b87961a7c0af46b901ae54bb1a061ac40ab075b4d3e7131503533cb1593849b209ee77845c8c0b
theorem b1217:Impossible (0x200000008100200000000000000000000000,0x220bfb22240000000000000000000000000):=k 9 4 10 0x5573d42cc532ec3a857c58a9b3a044
theorem b1218:Impossible (0x2000810008100200000000000000000000000,0x2220aaa22240000000000000000000000000):=k 9 7 11 0x729f3d244ee013072993945cf834d8a60b72feaf2764c46b4da2ea9a6d55f3750af948935c65e9800803f188d360ed92c59baaf1d6af0a01b35d0dd44935234061425aa5d66b0a22623753ee0599526eb4f8940114d9681d285cc8b
theorem b1219:Impossible (0x2000800108100200000000000000000000000,0x2220baa22240000000000000000000000000):=k 9 4 6 0x1d28af0334375026e38a
theorem b1220:Impossible (0x2000801008100200000000000000000000000,0x2220bab22240000000000000000000000000):=k 9 6 9 0xeb413cccc85c9489f41abf4b551c48c915c668f796a5704f365f3dc89e6c32605ae5a8cbd5646a0812cd803
theorem b1221:Impossible (0x2000804008100200000000000000000000000,0x2220bbb22240000000000000000000000000):=k 9 6 10 0x94e9c721911aa5855eab35badf31cd5193f1b8f1118be2335cef9a642b466b1c88dcf96d41cd1c79e3326059ed2e59233e3849701277a002f7363f2da803
theorem b1222:Impossible (0x2000800008100200000000000000000000000,0x2220bfb22240000000000000000000000000):=k 9 6 10 0x7cdf0c84b3588da3c46df3c4084415be61343224d69b488440432715be57824d5864127415c6708046e09e4464c0b1c8b76e0e4c989e03
theorem b1223:Impossible (0x20000800008100200000000000000000000000,0x22220aaa22240000000000000000000000000):=k 9 6 12 0xcb5f2a567aa6295aa3eb354fce335be8aaf349841c1365c2d99baced04c96b581480b01a6c126adf2cc35a25c57a3c4c119baa54fc3a51688ba58245052c4eabc48e589896e3
theorem b1224:Impossible (0x800008120200000000000000000000000,0x222220aaa22240000000000000000000000000):=k 9 5 9 0x11a8709b59e277caadc51f493ac1c2c52b469d1c53
theorem b1225:Impossible (0x80800008100200000000000000000000000,0x222220aaa22260000000000000000000000000):=k 9 5 9 0x1497525dd2d9c2999d240f5a9e66b6ab6da2774e0d684b464b940b8a5a22629b3ad351b3
theorem b1226:Impossible (0x800008100200000000000000000000000,0x222a20aaa22260000000000000000000000000):=k 9 7 12 0x14a38d9f06035a1ce1c480fca9452f944a16f955a0dc66d58c137cb075ad6ccf122128397a63642201bad2e789b229783754a3e351700607511de58b9adb1ad625c644bcd2de2b66f851262392226e3
theorem b1227:Impossible (0x2080001008100200000000000000000000000,0x2228aaa22240000000000000000000000000):=k 9 5 7 0x74c522b5a8d55e1b3194d9df38cd012e3e204cb6c66cc0664
theorem b1228:Impossible (0x2080010008100200000000000000000000000,0x2228aba22240000000000000000000000000):=k 9 7 12 0xe5d495716243b5b82c0af95b82cbfeb33125670f1edb55844e72844ac1d08271952deedc149f345af4c592adc7a0b2099b339b43015e1557ff296a82999d244bf4bd3ce0a43161b32a6cb5d3d4c0cb8b39b40862c6db4047c3
theorem b1229:Impossible (0x2080040008100200000000000000000000000,0x2228bba22240000000000000000000000000):=k 9 7 10 0x3b45825790ac12f5c122ccf979bfdab311b4154f9f4de3de9aae0e09824414d0f8954c98394c17566133362c1661105339b19aacdf171b54fc18215596a743e1e25b6ef355c157df304f1e15953
theorem b1230:Impossible (0x2080000008100200000000000000000000000,0x2228fba22240000000000000000000000000):=k 9 6 11 0x5ad83e0e5c72a644db436ad561264c0b8da94648ca51f331c5ca682e40f3e616155bf562ac13e16ad4a3b1603
theorem b1231:Impossible (0x20080001008100200000000000000000000000,0x22228aaa22240000000000000000000000000):=k 9 5 10 0x4a00db84abc3551e68897800b248771271b6daac4896d5baf1da84a2b
theorem b1232:Impossible (0x20080004008100200000000000000000000000,0x22228aba22240000000000000000000000000):=k 9 6 13 0x34d2aaced930b6e651486970a4f186daa62640d6b1e85a2d9a84b56e006b1721996fb43bab346cd61603589e56fb4d26cda6c5734d16558e44a96ab62763
theorem b1233:Impossible (0x20080010008100a00000000000000000000000,0x22228afa22240000000000000000000000000):=k 9 5 7 0xb55212e287f904c29ac12854515a34de090d1763
theorem b1234:Impossible (0x20080010008100200000000000000000000000,0x22228afa22240800000000000000000000000):=k 9 7 10 0x2f34b15b0d0ef8595a284b3708cbc4e574b15f131cb0d0e77b5585555891b2f9aa628ac7da1cd52846cda6e166345a4423e782a1ce18a6bd58a55580d1215096c4c069244b62e03448ab2491c76a5296b436763
theorem b1235:Impossible (0x20080000008100200000000000000000000000,0x22228bfa22240000000000000000000000000):=k 9 6 10 0x13971954915a2ff8398a6f98bc32d5a93a4dba73a6dc28522d025460cf11884b8ad2b11aca408b6650cae93c5340b4d824d5e1623
theorem b1236:Impossible (0x80000008120200000000000000000000000,0x222228aaa22240000000000000000000000000):=k 9 7 14 0x159e21c8938d55abbcd645994c5df0c333a4f1c1385942ccf914d16b8465b3448660b99c326586d01b8d96c50ce038b8500d5e0f468518250ee44e26e60d6570188474c550e09de78370948986dc1c2f162514d6b
theorem b1237:Impossible (0x80010008100200000000000000000000000,0x222228aaa22260000000000000000000000000):=k 9 6 10 0xc5c3913170e1ceb7b7de4698d88a474258582ca881e58e49d22340b1666cd1205f074d11c4ccc125579206cec7c3
theorem b1238:Impossible (0x80004008100200000000000000000000000,0x222228baa22260000000000000000000000000):=k 9 6 9 0x8906224efb2294d6734b8d370aa9a26c9a241ba96059cda4a5749c2f8b85c2367004931886c62dabc5b39882e087762e136386e3
theorem b1239:Impossible (0x80000008100200000000000000000000000,0x222228bea22260000000000000000000000000):=k 9 5 9 0x8de2bc9f02f11a04e28274922013898b6db89027a342b8be1e24d988e12dc221b24b
theorem b1240:Impossible (0x2000001008100200000000000000000000000,0x2a28aaa22240000000000000000000000000):=k 9 5 9 0x5aab28e44dbf9489a5bab2d6adc71ca95580d9e69f94e390c556f61a438e059b3
theorem b1241:Impossible (0x2000040008100200000000000000000000000,0x2a28aba22240000000000000000000000000):=k 9 6 9 0x1cb57ed18dc2f04d2d16d5f602b357185fa559ded6cdd72660376b75abf4b21c301bc38fdbc8153
theorem b1242:Impossible (0x2000004008100200000000000000000000000,0x2a28eba22240000000000000000000000000):=k 9 6 10 0x391cfe7c6d3407631c8e6ce039ac72d46ada6e9115500b95b549b4cc98541e60374a498652f11ba5c3aa30f8b1cb8d95720c1e56eca9a7f05536643
theorem b1243:Impossible (0x2000000008100200000000000000000000000,0x2a28efa22240000000000000000000000000):=k 9 6 10 0x2a9b388734ccf8d3446d03659355e395196c8543e1b3f1e2428d8d35b9a508bb52a56d652a66cc86d3429587de54c9870c95d295953e2d6b
theorem b1244:Impossible (0x20000000008100200000000000000000000000,0x22a28aaa22240000000000000000000000000):=k 9 7 12 0x34da3d6f69b3c69b45a966354fe25a41a294dc53c186b6afd201aa5445a1b361a6df89b4d666b5d8d5702514f2e1ad0e172d7e1b59204243674cd6b21e254f4a18d52fa3170e06d62556416b9271aa589578a873c2f4c13d345e12df246cdcb
theorem b1245:Impossible (0x8120200000000000000000000000,0x222a28aaa22240000000000000000000000000):=k 9 4 5 0x1b3848b50e3971c533486dd4b332271c13
theorem b1246:Impossible (0x8101200000000000000000000000,0x222a28aaa22260000000000000000000000000):=k 9 3 4 0xd756d8dc10
theorem b1247:Impossible (0x8100200000000000000000000000,0x222a28aaa22261000000000000000000000000):=k 9 7 12 0x1f29469b25be6c983b60af1cd8b5be788d8a4654ad6f3da94a4d9a8de0f96d99a64bae67372b08d827b502f6bc580db1c0899b16b45a6cb666a69b1c25c7831e749adc6c49ae5e2507496da6cec789d4f0d89c6c3
theorem b1248:Impossible (0x820008004100280000000000000000000000,0x2a2a240000000000000000000000000):=k 9 5 8 0x548eff690566466bb4cde47168d9266a0e27216bc54035a3
theorem b1249:Impossible (0x20008004100288000000000000000000000,0x800002a2a240000000000000000000000000):=k 9 5 9 0x124395b5c6937dbc9014494cd01d3350e01f25230513c92d6935881c3a35b3cfdbc2dc27a3
theorem b1250:Impossible (0x20008004100280080000000000000000000,0x800002a2a240008000000000000000000000):=k 9 4 5 0x216e57805374bf13b385ea711d28525873
theorem b1251:Impossible (0x28008004100280000000000000000000000,0x800002a2a240008080000000000000000000):=k 9 4 8 0x8beab4e4f0351ad4e4f10b567a873
theorem b1252:Impossible (0x20008004100280000000000000000000000,0x808002a2a240008080000000000000000000):=k 9 7 10 0x85b4dd16f854f6916a710f1aa26da1cc9fa8ba3927135a78a934e90b35b45d8dea510f8a06bf4a82afa056d73a956b904b485ed61cdc78a84c5fc6873548d07169a2fa439e509f700d30521d9a13
theorem b1253:Impossible (0x8014100280000000000000000000000,0x20002a2a240000000000000000000000000):=k 9 7 12 0x28906694cb0e7d92a42a5adde978a8593789a5f0c12c5e79993ae54c8c26588754584c39f0518ada3e15d945e790aa342ce98b92d8d9ac56f57b9508587355a84c4d2ca9a64cbb2d1316894660464babe5db3016aa972f26c8c050feb
theorem b1254:Impossible (0x2000008004100288000000000000000000000,0x20002a3a240000000000000000000000000):=k 9 5 8 0x5410b786ecfa6512e7484c4c9fb6ba32af5649540b2a2a7d073
theorem b1255:Impossible (0x8004100288000000000000000000000,0x2020002a3a240000000000000000000000000):=k 9 6 9 0x163da65ad28d68cc4130da1b679a64380c1380c4c369d6a3650ee53a981b40f5a6261b679b2ad31781a7c9e750399d654eb6b17d503e83afeb
theorem b1256:Impossible (0x2000008004100280020000000000000000000,0x20002a3a240008000000000000000000000):=k 9 5 10 0x1d261ff1454722957398414b4abc1f2d6ef76c2b73c054c1500b7322afeb950feb
theorem b1257:Impossible (0x8004100280020000000000000000000,0x2020002a3a240008000000000000000000000):=k 9 6 11 0x16bd25d4b4afc3c16cc6c98418cd86c1783d468d439535583cc73cdb6c17d726821f83e969f26e718f93f4ecd89d2bb106120f71ae101536ce051aafd675aae030a2176a0b85fae8b
theorem b1258:Impossible (0x1008004100280000000000000000000000,0x20002a3a240008020000000000000000000):=k 9 6 8 0x1ebeae982ed4ab6806ecf17af07cbf5d2ff345d56d92efa19781548d5305f67ef56702a01e93349ad03ad682a66983953848d6695f05cf3
theorem b1259:Impossible (0x8004100280000000000000000000000,0x21002a3a240008020000000000000000000):=k 9 6 10 0x1736c7094192a53eac0cc1d35db8bf7957c101add2f47b951e7830066b5c6b1712674bb50b406b74b5db45c170a820ff5c216d54cd410301bf5f02ac1e3e9723
theorem b1260:Impossible (0x8014100204002000000000000000000,0x2a2a240080000000000000000000000):=k 9 5 9 0x1c69adc2fa1af543bb130be9c7c313c3e84b5c9930726d0475e58a12a3bcc17f5d4cab
theorem b1261:Impossible (0x8014100204000080000000000000000,0x2a2a240080002000000000000000000):=k 9 6 11 0x1ad0e41704e16c40b584930b861b58985c0a983c0c3a780f347f59a673e3cd3c81a76af5da5cbde479b50d20b
theorem b1262:Impossible (0x8014100204000000000000000000000,0x2a2a240080002080000000000000000):=k 9 6 11 0xfc8d77a35ba42523b51ae547a2512da71d88af91d2b969cd26e94161b509c8345475f35a34549cc15c9e30572077a22aa26e3
theorem b1263:Impossible (0x8014100200200000000000000000000,0x2a2a240084000000000000000000000):=k 9 7 11 0x31a56ae6a1a2527c6d53505fab9273a4e1277a543fc66b708b69573582d1371a257da4c705c9c3b9068e374c142fd65465a544bd6869b975588d320bfd46bfd15675e24a9c9fac83a2b7a9bd683
theorem b1264:Impossible (0x20048014100200000000000000000000000,0x2a2a240084200000000000000000000):=k 9 4 6 0xa486d71a4d1aee6a72ab65eae2b6e366993883
theorem b1265:Impossible (0x2000048014100200000000000000000000000,0x20002a2a240084200000000000000000000):=k 9 6 11 0x1b807919c0c30e424af3ad9803789a5e295e85e282ed3e1b2f9e44b58bd3bd51d30d0a19ac4b
theorem b1266:Impossible (0x48014100200000000000000000000000,0x2020002a2a240084200000000000000000000):=k 9 6 12 0x625cf49c262e075a4dc4d575b70907493aca9c2b9e941609d330b470b8c4ccf3c241a64ebfacd43b856942b115705ff2553ce96a989d2576b115675e2a16178972e0b
theorem b1267:Impossible (0x8014500200002000000000000000000,0x42a2a240084200000000000000000000):=k 9 5 9 0x2500258993256841056d90a40f5faf0cd7ebc9b6a34fea08ab
theorem b1268:Impossible (0x8014500200000000000000000000000,0x42a2a240084202000000000000000000):=k 9 6 13 0x6b979a3249b4be35dbc06bbd312c955f97cae79244d73ad189a73816d7a9e312ab95e035d26c8cab61c2555425da8d70687d6359ad83f569ad124e723d2e16fd5cd4e3d683
theorem b1269:Impossible (0x8014100200000000000000000000000,0x42a2a640084200000000000000000000):=k 9 7 10 0x3a681cc5ad2e0b12b04d0c176f2e4176da4415e12169157662e0b2db07c85af0982d0e49cd7269f1a2138e5655874b7cbbc99675caa7186c102a738ae1a260be5e36a34b6439e64c8aff2d802d12ceb726a3
theorem b1270:Impossible (0x8004100608000000000000000000000,0x2a3a240080000000000000000000000):=k 9 5 8 0xb4a992541993b8fa62ce974e04b5e4ef69330b4b19aad06fd5eabddc8740595073
theorem b1271:Impossible (0x20008004100600000000000000000000000,0x2a3a240088000000000000000000000):=k 9 5 9 0x31ebf9345873d70fabe8f3a6561b45a80e6e30dae7d03586d3a415114f7ce1c02d960683
theorem b1272:Impossible (0xc004100600000000000000000000000,0x20002a3a240088000000000000000000000):=k 9 5 8 0x25544e407b95074e73e455f1b2c1d4116aa07873918ed0daacc0819a39592a04a5ce0b
theorem b1273:Impossible (0x1008004100600000000000000000000000,0x20006a3a240088000000000000000000000):=k 9 6 11 0x35d123f254faecce6a6c452380f4f1e2a05dae3d0a91da55c8c3996dd38ed81231674a820b84d2e3964b4db65a54d202f16415ef4e0b
theorem b1274:Impossible (0x8004100600000000000000000000000,0x21006a3a240088000000000000000000000):=k 9 5 7 0x625cfa37695f02474b05d2a0c96af2bd68cb70af323718ad5e0370241873
theorem b1275:Impossible (0x8004110208000000000000000000000,0x2a3a240480000000000000000000000):=k 9 7 12 0xe4589900b4e4a386a8d591ad793d535ba4c75123009cc466b0cf139ee7c9c0c16f900d4e30d599e598ac44ebd54e655e289d57c996dd3a4d91e335ef3439b4e9dca408d874a9dea907a4a8ebf2c0b
theorem b1276:Impossible (0x8004110300000000000000000000000,0x2a3a240488000000000000000000000):=k 9 6 8 0x3f327006be4e183c111a82af1e4c0c0688d8ee4c73e2d22343fac1696058ad16eb4bcb041d24a9cbb03ac56ad7c61d2082e8b
theorem b1277:Impossible (0xc004110200000000000000000000000,0x2a3a240588000000000000000000000):=k 9 6 9 0x6e7d79255ed7ac117381a65725cd599ae94d7ac168f2c0ba5d3cab77a497382d474a04a23349f05e674347fb6841623
theorem b1278:Impossible (0x1008004110200000000000000000000000,0x6a3a240588000000000000000000000):=k 9 6 10 0xc6a988b45c071aadcb54b0d2b51a797f982c0b5cc12b3c4a0d23ade01f2ed64ee504c3050b119a6120523f52e703
theorem b1279:Impossible (0x8004110200000000000000000000000,0x1006a3a240588000000000000000000000):=k 9 6 9 0x995ae8a54e35dbc308a95955fac1d072983b64d7470423450e05b6d910475b5602de21c7a179dadaad7a04e9902cd3a159c0aadeb
theorem b1280:Impossible (0x8004100218000000000000000000000,0x2a3a250480000000000000000000000):=k 9 6 11 0x1ad93ad797d593a70929c5ac008c925c00b41b4e9ab324c0d22f230c14a3e692bbb00e620d6f2893f2c0b46a913acab
theorem b1281:Impossible (0xc004100210000000000000000000000,0x2a3a250488000000000000000000000):=k 9 5 10 0x3caa618c973566a204172a64f23a6b901c67935dcb8c3f202eb3bcc2241e23
theorem b1282:Impossible (0x8004100310000000000000000000000,0x6a3a250488000000000000000000000):=k 9 5 10 0x6ce2f5709563ac0214ad1855cae2a5e74d6805168b4480e92f32017c95a0023
theorem b1283:Impossible (0x8004100210000000000000000000000,0x6a3a250588000000000000000000000):=k 9 7 11 0x6295f4a34aadc2b704e8b5d5d2c1e4b7c9c745fa9a9535bc4689a7c0b65abd6bfad5e3b60b2ac29134fcaf515216cb559b8d0116b34f907fa7c8e9a249f2c0b29a05a20966b8d007365d17982ce9a4deb
theorem b1284:Impossible (0x8404100200080000000000000000000,0x2a3a250490000000000000000000000):=k 9 5 8 0x1cd8ca111739a24bf732781c160c4846f92e414b983301ae28bdce97ca2140deb
theorem b1285:Impossible (0x8404100200002000000000000000000,0x2a3a250490080000000000000000000):=k 9 6 10 0x5e416ad75ca502bcaf7eafc97345913c60a8b090838992bfcbc1ae46b543bf938c46856f5d2f50771602df2c4b
theorem b1286:Impossible (0x8404100200000000000000000000000,0x2a3a250490082000000000000000000):=k 9 7 11 0x11be5a7b4c82e6b5c46e3311b44d3387e583cc517e94c913c034c4836ae44b472982debaad73497aed3e78969cc73e4f01c1672d10909395227a0ee25d5a106d2bc0ba8898e552f5f84e796e3
theorem b1287:Impossible (0x2008004500200002000000000000000000,0x2e3a250490000000000000000000000):=k 9 5 9 0x11f688b73b70dab4d76d1c38e5ed2a48be02ae069175e3011a541cc2b
theorem b1288:Impossible (0x20008004500200002000000000000000000,0x2002e3a250490000000000000000000000):=k 9 5 8 0x92209d93e30e791ad9046f8fd2698890c0e60940e3cb2e6737848138716b
theorem b1289:Impossible (0x8004500200002000000000000000000,0x22002e3a250490000000000000000000000):=k 9 7 9 0x87ce0c81180df2f1a5a3fd7e90623f5f2c89c244f245141d17948cd7cf01e0fb32093d564e72c0485423a5f2c4b554aecb83e655febb2a31dae4b434c57ae4737e947ac5c81cab91873
theorem b1290:Impossible (0x8004500200080000000000000000000,0x2e3a250490002000000000000000000):=k 9 6 10 0x6dadb645a6334cd3279d142da2faf1f28c9e48b5e7a481a25c19e58384f0804df11183226735cbe00e7a90e097233cb2d34d93f26995a11f2b93c7ebe5871eb
theorem b1291:Impossible (0x8004500200000080000000000000000,0x2e3a250490082000000000000000000):=k 9 6 9 0x36e9092cd82faa66a37ea960b9e6b368fa9226c3706c344b626a37e946b9e0c82e8b5c873d24586d01ad2ede1a351ac5058d36dbc15365d9b97359ab5f80968dd6a1770b482deb
theorem b1292:Impossible (0x8004500200000002000000000000000,0x2e3a250490082080000000000000000):=k 9 5 8 0xa5d241f3ca59ef23e4c8a2d24cc8f2f06f50f502d921ad1a49cabf2c4b
theorem b1293:Impossible (0x8004500200000000000000000000000,0x2e3a250490082082000000000000000):=k 9 7 11 0x36893d68f5c5a619952f561b4af548d1e8d687068f5a3fc87246b4ff3441c1ac660b5c845fa952bdd87e4e3f1d2b9d158f45d5a543d5ab455718730da1b7474b47f5694168d00eee32269970f5d13
theorem b1294:Impossible (0x18004100200000000000000000000000,0x2e3a650490000000000000000000000):=k 9 6 10 0xd5810c2bcd09ebdcf5ec10a86c915b458822a0b35eb0e62b46838a35ebab226eb444355a70f2758961b488f425eb47057ac4889033cc1e5582d2251683
theorem b1295:Impossible (0x8004100200000000000000000000000,0x12e3a650490000000000000000000000):=k 9 6 11 0xb4e02202bdf82f344ec9f2f2d0f9489b25c845e94a7ac36f8a1aa913a265cfb2f4a210b9566459344bc9a208996da27a08c542f256743c003
theorem b1296:Impossible (0x28010100280000800000000000000000,0x2a2e240000000000000000000000000):=k 9 5 8 0x1c6f92d835c735b9dbf90136ce460a4fd1a20767e4b61d6c965ec8148f69bb1c0d313
theorem b1297:Impossible (0x28010100280000000000000000000000,0x2a2e240000000800000000000000000):=k 9 6 10 0x1635db82589f29975373ecc8ccbb876a354332571f8d40d44be4d58364f91d34617325ad46aa266b68ad43999f6a1dcea6b05bd59adeaf2ce6a0c0b
theorem b1298:Impossible (0x28010580200000000000000000000000,0x2a2e240080000000000000000000000):=k 9 5 8 0x42dadd3a647ba8c464b6cd7319d1a801ee5e8c50e335c639940d32f2fa94b
theorem b1299:Impossible (0x28010180200000000000000000000000,0x2a2e640080000000000000000000000):=k 9 7 12 0x18f5e65c582b54b948a6cb1d6fd633a3adae7d96dc9a66477364f77d3987a8cda7f8e5e936a352b26230c89d48536cf3c89d580f1715c9d40751a97cd1eea4742332e947bd934e27949929783
theorem b1300:Impossible (0x28010100220080000000000000000000,0x2a2e2c0080000000000000000000000):=k 9 5 7 0x355c846b0d664ac12982dc44765e2a9d28a5d9119568b5f814a8b
theorem b1301:Impossible (0x28010100200080000000000000000000,0x2a2e2c00a0000000000000000000000):=k 9 6 10 0x6add5aa411d70814b3657ae132a2d36aa7c7cac305a0795356a97ac5a27a6e62386609c608d42855021d993259da9109683af575699d5343d69903e8844a2c6b
theorem b1302:Impossible (0x28010102200000000000000000000000,0x2a2e2c0080080000000000000000000):=k 9 6 11 0x61a6152ecd86b97084a3744621f5a2dd9aa6c9290ceab8503e16cb2cd011b1cc6cd65942d86bb13263a2c6b057659165b9c301521094b21ac4b
theorem b1303:Impossible (0x2028010100200000000000000000000000,0x2a2e2c2080080000000000000000000):=k 9 6 12 0x10922925be2bd5254158a7a84b84b97a90e392a5d988d11bb4d964f44eccab0a426835c8c52d62e442ac28495387010816ecdb9824a9ca8a19f2b5ee9c155a27595fd912c2b0b
theorem b1304:Impossible (0x28010100200002000000000000000000,0x2002a2e2c2080080000000000000000000):=k 9 6 12 0x837863478564b40190132ed3b2057675362156c934dcc9a12ed2a30ba1152f7a8c20ad06a9f40968b32aea9dad9da178225a8c95abc29749121aa5c2c47a3
theorem b1305:Impossible (0x80028010100200000000000000000000000,0x2002a2e2c2080082000000000000000000):=k 9 6 9 0x835976b95e25232da57c3354bd0d6a965a26e62911450ced44ea54523548d74a27a2c2eab8585e03586dc2548d615e33
theorem b1306:Impossible (0x28010100200000000000000000000000,0x82002a2e2c2080082000000000000000000):=k 9 7 10 0x1d3d4da16db2d886c85b8c0ef441586de18dc36bb1ea8b1afb3678967346bd6d1bc68c4ef2cb50b950c7458a6894dfb8c45c4489e16a942f0a244dcb463245dcbe18a693fca03698a70596c42acd695e25c8eab
theorem b1307:Impossible (0x20008010500280000000000000000000000,0x22a2e240000000000000000000000000):=k 9 4 5 0x1ad35b7ccd68f30da75c246b9d2ea62e63
theorem b1308:Impossible (0x20008010108280000000000000000000000,0x22a2e640000000000000000000000000):=k 9 4 7 0xd6b9228c61c17d56839a032c95090353
theorem b1309:Impossible (0x20008010100280000000000000000000000,0x22a2e648000000000000000000000000):=k 9 7 11 0x85326aea10e905eadd2846146c56232da37a0355a0e603539a59cd13bd149899977594d6aeae54a7a4add72af45a4144ccb2e60a2c6a751a9966a35828b0cb29928739516f77b13b50e310c6a3
theorem b1310:Impossible (0x220088010100200000000000000000000000,0x22a2e240080000000000000000000000):=k 9 5 8 0x15b46f408a8399cae051a234799857891bf12838add3398c9d2958b329af4426ac063
theorem b1311:Impossible (0x220008010100200000000000000000000000,0xa2a2e240080000000000000000000000):=k 9 7 13 0x35a4cc2fc36a55682bc485f54eb68de8ad389f04531cb3050e13115296b0aa9e8ddda84a4edc988f0c6b95101598a664b146931caad056ccd07a913d97a4f92d022ee0b64c79d6d053241ea76b667293ae0434d1b20119296e3
theorem b1312:Impossible (0x28008010100200200000000000000000000,0x200022a2e240080000000000000000000000):=k 9 5 8 0xb829bb9f732cea9999622836668b1c769132e30d02d36ed723
theorem b1313:Impossible (0x20008010100200200000000000000000000,0x208022a2e240080000000000000000000000):=k 9 7 16 0x4a3599c26237680816098b71b578d71349a3584d69828add260ce823d52874c08c43d56c56c3f1d4f43201ac5ccf02dc66991a16bd8db3c0f71a649807a73c408c8eb0ac97c2d06b12c5b2e976a05683
theorem b1314:Impossible (0x20008010500200000002000000000000000,0x200022a2e240080200000000000000000000):=k 9 4 6 0x7e5019fa9aa21ba5a031fe42b
theorem b1315:Impossible (0x20048010100200000002000000000000000,0x200022a2e640080200000000000000000000):=k 9 5 9 0x35ac9890c36db05218b4ca066ea5ebc3afefb24ec46acce13c3d3d9cd36566ab4174eeb
theorem b1316:Impossible (0x20008010100200000002000000000000000,0x200062a2e640080200000000000000000000):=k 9 6 10 0x25ae0e862733ad9497307cadb60b96c8d86959ab5335f54bfd706c3ba32d29c2f542f5e5cde9f29d280f3d4588dde908f3ba63b479e5b4e3320c9b6503adc0d9403cd863b6eb32d4b
theorem b1317:Impossible (0x8000000020008010100200000000000000000000000,0x200022a2e240080200002000000000000000):=k 9 6 10 0x99a34d1990262426db74613acd5f2761ba3e19adc20e1d4cd3a3670990678b22aabbac06dd18cb3a199744a079d6159a7084e4ad44be18b58494d56ad615960483
theorem b1318:Impossible (0x20000020008010100204000000000000000000000,0x8000000200022a2e240080200002000000000000000):=k 9 5 8 0x455a426116b82a2e28d2ab32dc7eb2ce1b2c9d9863
theorem b1319:Impossible (0x20000020008010100200000000000000000000000,0x8000000200022a2e240084200002000000000000000):=k 9 7 13 0x3a4d4cb616bf996f54638438e30a40e4e33c02a47ab17acc4e6b17fa98cd489b4159ab1e85fe51b9d303514b25bb4f4ecbe589a5c3a6db609025f81870ad5e65a99a99694db280cf6cd5692031e2877d255a830ac0b
theorem b1320:Impossible (0x20008010100200000000000000000000000,0x8020000200022a2e240080200002000000000000000):=k 9 7 12 0xda74e726029de1590debcef960d749b3c940b4192ed217ac9912b173a42c9746d304635b8c1746b129634bad1abe4fa386634c840120d102438569b52bf5017aa9e947a011931da9402dad92046a94ccbc9deb3
theorem b1321:Impossible (0x20000048010100a00000000000000000000000,0x20022a2e240000000000000000000000000):=k 9 6 9 0x35aaf5b588758575e281192de093a4af0b4669c5a26e6958505c274ac814eae9e28771e7c2969bd291346165780589723
theorem b1322:Impossible (0x20000008010100a00000000000000000000000,0x20062a2e240000000000000000000000000):=k 9 7 12 0x252234a8cb21b67a06a68c7aeb9c573d5345d1968c6a28cd5a894e5340d74bd3655f1b93fcfe6cb9a403ccd7874a828a06a0a22274b74935d91d78bb5dc967af04b02db38494f5f92b94ad299d3
theorem b1323:Impossible (0x20000008010180200000020000000000000000,0x20022a2e240800000000000000000000000):=k 9 6 11 0x468f7a6da411a74fc0ed43ef365a33e5728c9d2560b0694d870c22599c0016aa878b0c12da003eac56951d75ec3e68d303928b8cbd742ccb
theorem b1324:Impossible (0x20000008010100208000020000000000000000,0x20022a2e2c0800000000000000000000000):=k 9 5 9 0xc5222209c56a1e8cc0b130c426a78a97e04afc98bcc08c06816c33491ea8ebab
theorem b1325:Impossible (0x20008008010100200000020000000000000000,0x20022a2e2c0808000000000000000000000):=k 9 5 9 0x392edd6b9a6eb4e10d21a9cf6b49ba5fed82f278211b27bac1d566930f9a6194cd56ad51643
theorem b1326:Impossible (0xa0000008010100200000020000000000000000,0x28022a2e2c0808000000000000000000000):=k 9 5 11 0xd1b275ac23b0381b6e9b32b3cb5b9bc03ad5b2858f52b918d3fced5e6410d0b
theorem b1327:Impossible (0x20000088010100200000020000000000000000,0x80028022a2e2c0808000000000000000000000):=k 9 5 8 0x768b13bb2e975499139a5e99563b40e5345990ef2a3
theorem b1328:Impossible (0x20000008010100200000020000000000000000,0x800280a2a2e2c0808000000000000000000000):=k 9 6 9 0xe480d2db57ed32db57bb391e2dc66eecaa4e6993bf0be5abc72ec3ac8272ff779bce8d990499a02c21e13
theorem b1329:Impossible (0x20008008010100200200000000000000000000,0x20022a2e240800000020000000000000000):=k 9 5 10 0xc36af2521f66af36693526c32ab766961b679275afea9b4cb4410f3f56af9383aad56a0cab
theorem b1330:Impossible (0x20008008010100200000000000000000000000,0x20022a2e240800200020000000000000000):=k 9 6 11 0x2336420dc6da444ad08e0556fa5d24adc53369ac9f271acc36596094221d80d5a109e655e257cf75ae4ac961e3aaf18e08073d5b8d9e249cc869723
theorem b1331:Impossible (0x22000008010100208000000000000000000000,0x28022a2e240800000020000000000000000):=k 9 4 6 0x1b74ab989d213908ac54ab490b
theorem b1332:Impossible (0x22000008010100200800000000000000000000,0x28022a2e240808000020000000000000000):=k 9 5 7 0x64d299e4349a67816a9ea21a43026a62b6b8ab70939e3e58ad0acb
theorem b1333:Impossible (0x22000008010900200000000000000000000000,0x28022a2e240808800020000000000000000):=k 9 5 9 0x295ec95a154d52c580d3a6571a1304c9ebdd60ad4e5835b889c3
theorem b1334:Impossible (0x22000008010100220000000000000000000000,0x28022a2ea40808800020000000000000000):=k 9 4 6 0x5adaed6e3496ab2dbd4f13acab31bd4e3
theorem b1335:Impossible (0x22000008010100200020000000000000000000,0x28022a2ea40828800020000000000000000):=k 9 6 10 0x3a66a96f8ec89467a43bc7d4c94eb31a21a867b2586d17e3aaf176bcc955d19fca8590f94ebce634839216e3
theorem b1336:Impossible (0x22000008010100200000000000000000000000,0x28022a2ea40828820020000000000000000):=k 9 7 12 0xad3ab29aa5be5d1166b98edf3d8750edabe7945f8dc6f528f8af17aff2a231aaaf4ff83b6ef3b366526da865a243678f4c86cf0776e93a527c54eb69d93b342cb2b5dc6a7305b2a221b8c62a97c9819755e53
theorem b1337:Impossible (0x820000008010100200000000000000000000000,0x2028022a2e240800000020000000000000000):=k 9 6 10 0x72d2dae7dd41617c9c2e2555c12cce46b3106db4b69968514e5a57c9426db702102a0eb2be57021f4787304efc5408589616e3
theorem b1338:Impossible (0x200020000008010100200000000000000000000000,0x802028022a2e240800000020000000000000000):=k 9 6 8 0x1d97105f56b804957568ea985828d0aa77932badb2941c3512c2f4675ecd12accf32bdb282a84b0b3669533
theorem b1339:Impossible (0x20000000020000008010100200000000000000000000000,0x200802028022a2e240800000020000000000000000):=k 9 6 10 0x6db04db60b93ccccb1da77b81db759001a3b545d669218ed71fd335665d6adde75dbf60be4b8d6980eb6b64490553821db75b0d72cd2e0862cd568f2bf1793f4f0b15d2e2b
theorem b1340:Impossible (0x20000008010100200000000000000000000000,0x20000200802028022a2e240800000020000000000000000):=k 9 6 10 0x4cc10f795828ad33042a95bd0069982ba72166090ee6cd2c6f05e94d87582434598d3fcadf45ad3
theorem b1341:Impossible (0x800208010100200000000000000000000000,0x20020022a2e240000000000000000000000000):=k 9 6 10 0x65a8a07d1744b7491817cb1b52b93dd25306ef51aa8f3c49fd4cb42fc91006e98adcbf5a4de4b67ad6fe935b039fae9643
theorem b1342:Impossible (0x100208010100200000000000000000000000,0x20820022a2e240000000000000000000000000):=k 9 6 10 0x86f9eca584393a0819ed41e6a9326a3529c960f96484a6412bb5b4ac0b8c4a5906ca8d19c24842518a58e4132c62d4603
theorem b1343:Impossible (0x208010100200000000000000000000000,0x20920022a2e240000000000000000000000000):=k 9 7 10 0x29529cda55eb542bd8b519094f901c0bc1f64e6aac295b1723ec8f78dadc91c66af952bceb62ccbc5ac7a5e858265706972b85c5694fb2a711ac3724432d4b1eec4d37135bbd572f1d932d8b918ae9e9b7061715db3
theorem b1344:Impossible (0x102008010100a00000000000000000000000,0x20020222a2e240000000000000000000000000):=k 9 4 5 0x8cca528e980148f0cb
theorem b1345:Impossible (0x102008010100200000000000000000000000,0x20020222a2e240800000000000000000000000):=k 9 7 11 0x6a24e2548bb65899572a84701df09b2d3aa2904b552959907325bd42792d00e3626c59adecdd0948c528dc038c16e6b44a95d2b36799c65114e21ac4d3baa643b35ad2e32d5d55e9a56285d48cd9203c52bdc20ba32f0b
theorem b1346:Impossible (0x4002008010100a00000000000000000000000,0x20120222a2e240000000000000000000000000):=k 9 6 13 0x664883de368e4d83cccb0cd9016d411ba2930f7aeca4b539953433278e138c12621d634590dc532f0b04c8c47894a321d3
theorem b1347:Impossible (0x4002008010100200000000000000000000000,0x20120222a2e240800000000000000000000000):=k 9 7 9 0x9057192f66472a632afd56b4b6c81cca560b98ebfb74e3dbc8cd9b6716f9aa52f31e138532a6d2a2096bb6dcd53eddc6d9f6f2362c86b676902174be76a7500d52e7ba2ad1a8332f0b
theorem b1348:Impossible (0x2008110100200000000000000000000000,0x24120222a2e240000000000000000000000000):=k 9 6 10 0x1aa5c0bcd9bdd13a6905e6c6e7593184e52052aa32e41314970a6c27431c315a16aa9171b865a574356408d8b
theorem b1349:Impossible (0x2008010100200000000000000000000000,0x24120222b2e240000000000000000000000000):=k 9 6 11 0x111485212572a03955232c7320b9891ef39a133992b2e6ede5ac5b7351c66b6b1f49b49b9c811ae583779cc5c02e926462b6912932120bc2991b391dad6ef4dd08c5a9783
theorem b1350:Impossible (0xa00008010100200000000000000000000000,0x20022222a2e240000000000000000000000000):=k 9 6 8 0x216a1c853734d308413955a217549a6675e285e3577a4d72f0b45155ae341cc16881bc99cb3
theorem b1351:Impossible (0x800200008010100200000000000000000000000,0x20822222a2e240000000000000000000000000):=k 9 6 10 0x93641d3804a7216b8e593b4eb26693658e29275ed74a24cce262d53312cf672a77b3729eb37722af1687341bad5273d505354418253ba072f0b
theorem b1352:Impossible (0x200008010900200000000000000000000000,0x820822222a2e240000000000000000000000000):=k 9 6 10 0x2a685e736d8f4319cdb63d0ceb4ce6fadb35a39763da60ed6621606a91e15d7ea4dc1584939db4cc15484b0b71de7090c816004271f2b7731cb3
theorem b1353:Impossible (0x200008010100a00000000000000000000000,0x820822222a2ea40000000000000000000000000):=k 9 6 10 0x19c25a56f609274e7896e25110eb45c24a6e20cd3ea95fa88d29fedf51e697ca40660869d6174de679e46237a68aa4e907b3f52ad1f399616d4b671933cd5a98a5198b3
theorem b1354:Impossible (0x200008010100200000000000000000000000,0x820822222a2ea40800000000000000000000000):=k 9 7 11 0x4b8b4599885c512d1509c6c34c20c13009de40d6a734183d1a61b2258ae0d3723b6609938b32ae09d289273369de25a3f5f52ac112c6aebbcdb1cb04c9d26a1e244cadd8edc26e371b7437a0f0b
theorem b1355:Impossible (0x2800008010100280000000000000000000000,0x20222222a2e240000000000000000000000000):=k 9 5 7 0x33324adfd2a1ec9b2f29867a86fcc996841ce32d5d422cb4b
theorem b1356:Impossible (0x82800008010100200000000000000000000000,0x20222222a2e240080000000000000000000000):=k 9 6 10 0x2b3e2976a66d3368676c9c2eabfc89166abc6709618e1e55a387dd7f9dad39c6dc6f8fb525524d69fe69bed4b3
theorem b1357:Impossible (0x2800008010100200000800000000000000000,0xa0222222a2e240080000000000000000000000):=k 9 6 13 0x326f8104351d1b258192109f13329c119385a7334cd19e8f8eab14d6fd083ba48e9d393248c9b2ee62c21dba76965a7924f35a7888ea11b49bb98b0eb
theorem b1358:Impossible (0x2800008010100200000000008000000000000,0xa0222222a2e240080000800000000000000000):=k 9 5 7 0xc5a94f954a64bd5b0d0ee7405d6d34d49d2ee623
theorem b1359:Impossible (0x2800008010100200000002000000000000000,0xa0222222a2e240080000800008000000000000):=k 9 6 11 0xd49281ee94a6a5d4234b450ac13544df332dea87feb4648812f4b444fd20ae09c4d31a21868a05a375e53fc8909c968bed3052fab0b
theorem b1360:Impossible (0x2800008010100200000000000000000000000,0xa0222222a2e240080000802008000000000000):=k 9 6 8 0x4295c410da609ecbc4dd757a9c5a1cc2b08069370ad2c21fddd30490e9e2d761a34247582586c909835cb331b0d978f5755c13
theorem b1361:Impossible (0x802000008010100200000000000000000000000,0x20a22222a2e240000000000000000000000000):=k 9 6 9 0x36d6dad4f4eb689f078b70ecc4a73b7074d10f4c068a294ebbbdc66ef4e872b39f554a72c86cadd3126a7a6e94a62cd95569371b716e0cc9e2d4274a24154cd4b
theorem b1362:Impossible (0x20002100008010100200000000000000000000000,0x820a22222a2e240000000000000000000000000):=k 9 4 7 0x2d6867afde01fb9a550
theorem b1363:Impossible (0x20002000108010100200000000000000000000000,0x820b22222a2e240000000000000000000000000):=k 9 6 10 0xccb9c4992e712c2e15944bd2c53400698eff38126481e291a1e334d956d91db081663123675b6ef11506a12528cd26dcb
theorem b1364:Impossible (0x20002000008110100200000000000000000000000,0x820b22322a2e240000000000000000000000000):=k 9 5 9 0x197c8f473a11cbb2e1942b52c150b8550dd3d55b689a3b5b0749b76601663
theorem b1365:Impossible (0x20002000008010100200000000000000000000000,0x820b22322b2e240000000000000000000000000):=k 9 7 12 0x8d0272304b54bdc99ea7ee52b64d0f13245288992ed65caac968fbb48803a6dee54f01992e50f0b7a74974991731da558152b0c8993494c9a307688f466b5e857b0a57a0164431d2971e9493222695ae40f7a1100783
theorem b1366:Impossible (0x2000008010900200000000000000000000000,0x20820a22222a2e240000000000000000000000000):=k 9 7 11 0x256557265bc52f06094bf7807c65a9cb25a4fef14bb677bd21b85e287774e53c24264349f32913b84cf0a176baddb2b5467018c046687ecde9f65e83b70e6325b39878a5b73eca53d6bd325a64a58b3
theorem b1367:Impossible (0x2000008010100a00000000000000000000000,0x20820a22222a2ea40000000000000000000000000):=k 9 6 11 0x5349f8da94c52dcd1468669f953a6aaa494604064e9dcecc6e15d761a2971957458ddfb4191202d39d6ede9a28dcee3681ecaa5d288eb776cea6893d74a290b3
theorem b1368:Impossible (0x2000008010100200000000000000000000000,0x20820a22222a2ea40800000000000000000000000):=k 9 6 11 0x7648680cc252957f448c5d68deb825329ddd243baf07bb6e824a42cc46ed7e6ebe52638d9225b65ebdb07ba909351578b5196365f5513d74a025ebe06e5b047ecf0b
theorem b1369:Impossible (0x8010100200000000000000000000000,0x22222222a2e240000000000000000000000000):=k 9 5 6 0x13b40f0922f472b7188c62358916115a3d440c7c3
theorem b1370:Impossible (0x28008400100280000000000000000000000,0x2a3e240000000000000000000000000):=k 9 5 8 0x1aa1348cbd4d11019b953ddb65ea8f4f540879e6dd2cda5481973
theorem b1371:Impossible (0x2000028008400100200000000000000000000000,0x2a3e240080000000000000000000000):=k 9 5 7 0x18dc5a0ceeb888c82f9e5ce07f98c9339253209a8
theorem b1372:Impossible (0x2028008400100200000000000000000000000,0x2000000002a3e240080000000000000000000000):=k 9 5 8 0xc9b49f440b9ba576411a043ccc6826cf70059938cf9e1cb2173
theorem b1373:Impossible (0x28008400100200000000000000000000000,0x2002000002a3e240080000000000000000000000):=k 9 6 10 0x32db232d0e19362c4385cdd6a82e53384a0dbbdc4b27bb5ebea993aa7092a173463304e32a3a66e3d532fab04b220daa6f4f56c83cc36dd71e1739668a771da5cba7535ab028eeb
theorem b1374:Impossible (0x20048400100a00000000000000000000000,0x8002a3e240000000000000000000000000):=k 9 5 9 0x43079d16438835c871c7a3127484249dce6c87a68ba6acbaf16ee3c7a113
theorem b1375:Impossible (0x20008400100a00200000000000000000000,0x8042a3e240000000000000000000000000):=k 9 5 8 0xb3e3c9862e73a41a4f1f2739d1b335f22261c
theorem b1376:Impossible (0x20008400100a00000000000000000000000,0x8042a3e240000200000000000000000000):=k 9 7 11 0x124abe1c6a04dc56cc134e0172a3c70acf1419b6607b4d73e13ba0c4c80ee75dd38cb1ecbcb8ad064e769f8d669dee100732cb53ee789d20c539b803db29c52cd4e836e93c60cf1450e6e159993
theorem b1377:Impossible (0x20009400100200080000000000000000000,0x8002a3e240800000000000000000000000):=k 9 4 7 0x24d03c18a246c140c921c21ea4e9aa8b
theorem b1378:Impossible (0x20009400100200000000000000000000000,0x8002a3e240800080000000000000000000):=k 9 7 12 0x54b6d9ef5c0942b114862a37e135a789561b3486b92ecd9558b4c768f18699321a136db6783009462476e96acf96b772e36d7a643bae52b35e82cf868917bf97396a6e9d53ac39964069d64e2f301abdc4990c4b
theorem b1379:Impossible (0x20028400180200000000000000000000000,0x8003a3e240800000000000000000000000):=k 9 6 14 0x48d13a3acd93e559b22268167909759ae78418710a09a289fc2b3c9a5dcc919b26a3c7a87c025043
theorem b1380:Impossible (0x20028400100200000000000000000000000,0x8003a3e2c0800000000000000000000000):=k 9 6 13 0xb3646acd42f8482f4485a7c996487666c1adcb7308434cb2d062b20b455c83396673418345de9bc1682189773406cb208ea8b2073547883354a82035c8d53e1683
theorem b1381:Impossible (0x120088400100200000000000000000000000,0x8023a3e240800000000000000000000000):=k 9 5 8 0x1d36a6a5775aa35622bd33263b52b6cbd2424dba2b18be5a54db823
theorem b1382:Impossible (0x120008400100300000000000000000000000,0x80a3a3e240800000000000000000000000):=k 9 4 6 0x52ac5ae2459a241a2e3
theorem b1383:Impossible (0x120008400100200000000000000000000000,0x80a3a3e240900000000000000000000000):=k 9 7 11 0x736c8991db058f36cb7713e2275e67370b5d665aac4ad196461d3361a247913e475496228c0d490663443ad8182ab35271b160996e8b4dc4f21e2348394d15975271a8fa6ba6932b0d62ae9a56d9d03ce3347dd119973
theorem b1384:Impossible (0x20048400110200000000000000000000000,0x108023a3e240800000000000000000000000):=k 9 5 8 0xd3cca4dbb79895c6d65e6723d5c31664c468df030a47ae841c244718f3
theorem b1385:Impossible (0x20008400110200000000000000000000000,0x108063a3e240800000000000000000000000):=k 9 7 13 0x3d3536094d9280520b9b0f246364d6ebc99cd82c1415c9b2d025e643fdb49bcb4ac46a831b499b8959ab805a87f27e15205e582504f008865cc79b2f9c1207a86a7eaa3cb6cb171e5ce9571c4c86a9c6b21993
theorem b1386:Impossible (0x2020008400100200000000000000000000000,0x108023a3e250800000000000000000000000):=k 9 6 8 0x6e66ac84f46e68736a7920dc229cdc9128b4da25031acd2343b5098ff759028907cb934bbc0f76f777a621c68dd7e3
theorem b1387:Impossible (0x20008400100200000000000000000000000,0x2108023a3e250800000000000000000000000):=k 9 6 9 0x127344f7598d10a4d58872cb2e20f57c7938c12410685cb8d726b03c2154acb99659ba9cc6d132ca023f82e68b0d1226358f3
theorem b1388:Impossible (0x8028400102200000000000000000000000,0x20002a3e240000000000000000000000000):=k 9 5 10 0x522b40ab36c9ee781cf092e3940d9357d12065a21ad09c655240b9a57292e033
theorem b1389:Impossible (0x28400102208000000000000000000000,0x28002a3e240000000000000000000000000):=k 9 5 10 0x373089d7855f01b076a70f96e4d720ccd6893ab35b5443
theorem b1390:Impossible (0x28400102200080000000000000000000,0x28002a3e240008000000000000000000000):=k 9 5 7 0x4942d5f3a138c1438440662a840a24266359e64ec52994b73f4f7372d43b3
theorem b1391:Impossible (0x28400102200000000000000000000000,0x28002a3e240008080000000000000000000):=k 9 6 10 0x4562821cb1414246844a087135a679a211b47bb3abc690993f568ec05a21ae1a2838d64d1a3b3aac83978b8b79aad878be5a10d7aa8720e6e3
theorem b1392:Impossible (0xa08400102200000000000000000000000,0x20022a3e240000000000000000000000000):=k 9 4 6 0x1c8df15b95125b148
theorem b1393:Impossible (0x2000808400102200000000000000000000000,0x20222a3e240000000000000000000000000):=k 9 6 8 0x152857bd926d397eb666d1696d66349a2449a858d13735b24c4b448fc00be3b982cf7d6696ec0592ca683
theorem b1394:Impossible (0x808400102200000000000000000000000,0x2020222a3e240000000000000000000000000):=k 9 7 10 0xcc8ed52224278bdda6272eb3249b4898b12dc6674f22310f7fc9105649a1368b998cd58f91a404f450635c2708cc8218e14724c12d89a8ed6b9e84222dffd072873512d8b71ba992096c4e0b
theorem b1395:Impossible (0x8400902200000000000000000000000,0x20822a3e240000000000000000000000000):=k 9 5 8 0x13e11184584b97748ac7b8cc28d06b268806a5ab75b2bd0c723bcc800620b
theorem b1396:Impossible (0x800000008400102200000000000000000000000,0x20822a3ea40000000000000000000000000):=k 9 5 10 0xae5d7824aaf049f1549cf546b1c9814dd48e09153827bb0c6d28d89828d1816073
theorem b1397:Impossible (0x8400102200000000000000000000000,0x800020822a3ea40000000000000000000000000):=k 9 6 10 0x57f795898d0e5b82de57072341a34fd599d6ddae562661988360b1a16d1ef99821666039e13bcc9d439d07a98ebfa847249a25a031a5c13
theorem b1398:Impossible (0x22000088400100200000000000000000000000,0x20002a3e242000000000000000000000000):=k 9 5 8 0x16b60b26bd73198da6c64c00b01598d42304e90af2d58d1cb
theorem b1399:Impossible (0x802000088400100200000000000000000000000,0x20020002a3e242000000000000000000000000):=k 9 5 8 0x3952f39b05f4d10f5c06c94a02d6af96a51e8e573bc4db7d16e774e930b3
theorem b1400:Impossible (0x2000088400100200000000000000000000000,0x820020002a3e242000000000000000000000000):=k 9 6 12 0x28d1a9ebe2ddd4f83748b34cf93d70516739c1ba44f6b5474a77f9d8884f4d2983d9e167352bcace6ee331e98ed4a0b30af72012b0f6b6ebb33dba11e9f2a9e09b9ba4599b3
theorem b1401:Impossible (0x288400100200000000000000000000000,0x2020002a3e242000000000000000000000000):=k 9 6 9 0xf4ca4a9e265559ca4a980d06b31c8a925a64e69f08be4fed32654c2b1c86dadc0c4db85a6d6e664e92f5e0b0582f24ad8b
theorem b1402:Impossible (0x88400100220000000000000000000000,0x2020202a3e242000000000000000000000000):=k 9 6 9 0x3a44eacac851f3c5426cb578aacc59e80573d386305cca08ae4876ba4a998c2a0bc5e20258982b5096031f28d6a3
theorem b1403:Impossible (0x88400100200002000000000000000000,0x2020202a3e242020000000000000000000000):=k 9 5 10 0x99e5a8411be4070a3e6734cb9a5b8231661374654d46a105ba8d92e12adca93815c16a3708a3
theorem b1404:Impossible (0x88400100200000000000000000000000,0x2020202a3e242020002000000000000000000):=k 9 6 9 0x692af04a3547493634d6521a58aadf3cca9a8d3628e1307de5462a54c92bcf1a7e335674cd32d9053e6137468ab7421660b80c654ef25449a54326610905f2f295334ab351b13
theorem b1405:Impossible (0x2008400900200000000000000000000000,0x20082a3e242000000000000000000000000):=k 9 6 12 0xf3f79650b34c0f185417a4b775aa670b37d9313052f5a4e2d75da55bb04a1139902b3ae5255f69cf65ab5f89d6d12c46ed1902bd502c398e46599a3a43fc24d2cb1ceb0af0b
theorem b1406:Impossible (0x8400900200002000000000000000000,0x22082a3e242000000000000000000000000):=k 9 6 9 0xf200269f20006674c0da0780e59e4e69105bae4387cd06a9701cbfad951529ae7ab4bc368b3c792974ae787714f8c06d92ac4e2c30ac4a0723
theorem b1407:Impossible (0x8400900200000080000000000000000,0x22082a3e242000002000000000000000000):=k 9 5 8 0xe973cabe23524028f6660de5a9e5e14b87c9ce550309a5c83e4d7a780c723
theorem b1408:Impossible (0x8400900200000002000000000000000,0x22082a3e242000002080000000000000000):=k 9 5 8 0x54e132d16153c4d12a70946e584d33853a6930352f260a978da8196a16723
theorem b1409:Impossible (0x8400900200000000000000000000000,0x22082a3e242000002082000000000000000):=k 9 6 13 0xad73c0f995a52f94c767a2954d7e056af18153575b68a1287f8c2d5254c36cf318c4fac168b089e40a0148c07711be4c5944e9438d58a6cb549815a031678e46e3
theorem b1410:Impossible (0x300000c400100200000000000000000000000,0x20082a3ea42000000000000000000000000):=k 9 6 9 0x2e418273981bae4686129ee7efde56eb5b61d2ac17c30f66f82e704e46b16a5b2d53cc01673608c4a3
theorem b1411:Impossible (0x204000c400100200000000000000000000000,0x1020082a3ea42000000000000000000000000):=k 9 5 9 0x6db7359695744a039b2d7a15088c4a20b058af2c52a08b
theorem b1412:Impossible (0x200000c400100200000000000000000000000,0x1060082a3ea42000000000000000000000000):=k 9 7 10 0x16560dce152d72a7b72bb66be20e3b60b54f852cf2caf4cc739b4c809ca12964796509cb865860af30e62930c70602f3f1b53b9b2a6d3105ccd95b9c2c09cdb6436b50c694db6989cff25b9a8f76c1cb98f3
theorem b1413:Impossible (0x200c400100200000000000000000000000,0x2020082a3ea42000000000000000000000000):=k 9 6 12 0x9cbd752041bb7354a0d6e7dfcc623054d43d273619b2b5a54c890b32dded6a8e2b2cc51136bd16d057097ae634af12954dab297e118a4d8e799c369a1a2d962f5e759dadb98f3
theorem b1414:Impossible (0x200000000c400100200000000000000000000000,0x2022082a3ea42000000000000000000000000):=k 9 6 9 0x9581ab01890b5ca5ea34456a350b80e33a70dba1c0d30aed6dd12901b373ba61e5c4135063
theorem b1415:Impossible (0x8000c400100200000000000000000000000,0x2002022082a3ea42000000000000000000000000):=k 9 6 11 0x4725cb20a67304cb864d9479fd7b9b21ab733245001e1851ca716e7f7c54a407aaf41e634c18cb732e153
theorem b1416:Impossible (0xc400100200000000000000000000000,0x20020a2082a3ea42000000000000000000000000):=k 9 6 10 0xc8d4bfeb14d32a9f7b16cb6062a3c31d6daa02e33ef02535b4b9a56d9a618ca98e5068021ca6a98d33cc17c70b5db4cf73143c5200608674a3
theorem b1417:Impossible (0x2000000008400100300000000000000000000000,0x20086a3ea42000000000000000000000000):=k 9 6 9 0x196e9d484009c85f05ae4400f50ad1e2d1e17c17eb0470632a6a9c42f444b5c882acebf52bcc5568f938e07c9f2f1145983fcbc4978f900cc1f3
theorem b1418:Impossible (0x8000008400100300000000000000000000000,0x2000020086a3ea42000000000000000000000000):=k 9 6 10 0x2a42f125485e25d482d5307c85a7d9823cc8eabc9a3b4a823a50aa2c3689ebccebe480d1c9a4dee64ff43cd76896a4833ca9ca92068e3
theorem b1419:Impossible (0x40000000008400100300000000000000000000000,0x2008020086a3ea42000000000000000000000000):=k 9 6 7 0x206c5490f0d7149766a193ae79a646bc8aafc78bf7c6413aca98d2160b96d2a608f14beb91873b5adcf581a64ef56153f57a623
theorem b1420:Impossible (0x800000000008400100300000000000000000000000,0x42008020086a3ea42000000000000000000000000):=k 9 6 10 0x11912fbc127c7a28ca834c4b9ff79506955f67ef50541a38cb695114168b73e2908fadcbbca3f5e8ceb04fdf25792a51088ae94e8451056620b
theorem b1421:Impossible (0x8400100300000000000000000000000,0x842008020086a3ea42000000000000000000000000):=k 9 6 10 0x16d2a2806469956e3c5216703768c053b40665b402f3f1c20c9200091649454e4074b436d1615a560b476957995e2b30db5545810f382fb3195291951b2e4a3950bc041623
theorem b1422:Impossible (0x2000000008400100208000000000000000000000,0x20086a3ea42100000000000000000000000):=k 9 6 10 0x1571eb747f3e4e830e2041309a478256e7dd8a99d2601d7f9e48718be4857090a818d384855ed82310d6d5674e20723
theorem b1423:Impossible (0x40000000008400100208000000000000000000000,0x2000020086a3ea42100000000000000000000000):=k 9 6 10 0x4c82cb4c67dd89e90146d90e35196c0218d32c871cf54754b5435ce816d373a62643c49d1041fd6cb5a82196d6e3522c43520689a8736a7d723
theorem b1424:Impossible (0x8000008400100208000000000000000000000,0x42000020086a3ea42100000000000000000000000):=k 9 6 9 0x54369df8abccf3046211a8e13020bece882fac769f1b80fd2f35dac4dc7064c69c242b57ebdcb1012f78488e0723
theorem b1425:Impossible (0x2000008400100208000000000000000000000,0x42008020086a3ea42100000000000000000000000):=k 9 6 10 0x1345bb52d683118c0785bb85180cda63b4697c93e730f179ce408c98204f49ccb4d9b29a16623
theorem b1426:Impossible (0x8400100208000000000000000000000,0x4200a020086a3ea42100000000000000000000000):=k 9 7 15 0x4a74227c523239e1b747f58ae27134cdc7893208fa72f428c92043c951628d0f41e30ef3a24b06466f775b52f7a42547a078bcc523c7a2811d7f60be102be8c9c169b75486790e3520979d27e988c98d3
theorem b1427:Impossible (0x8000008400100200001000000000000000000,0x20086a3ea42108000000000000000000000):=k 9 6 10 0xb346b4bd6afada34fa21bb35da472db234b5a6e974ad3f58beab6daac62e35f43421957aba059000481a38cf2c4792a705934b8c50791ba51479fd683
theorem b1428:Impossible (0x8000008400100200000000000000000000000,0x20086a3ea42108001000000000000000000):=k 9 5 9 0x4590ecbcb138dfac6a13232ad86d29d615ccdd0cc51790054e438f57ea0b564683
theorem b1429:Impossible (0x8400100200080000000000000000000,0x8020086a3ea42108000000000000000000000):=k 9 5 7 0x9cad2b9f524e35cb9d49e960b0aec6b9272bcf7688d0b
theorem b1430:Impossible (0x8400100200000000000000000000000,0x8020086a3ea42108080000000000000000000):=k 9 7 11 0xc5202a74ecc069d28dfa1a10d69b0daa20c3792c5fd1d6e34ef91957e3568540535218695014d68f32c57c2a28d6672166e8ceb0ad76f8d02724bf41f05854f3277d16128d52214fdc80e46e3
theorem b1431:Impossible (0x28040102200000000000000000000000,0x2e3e240000000000000000000000000):=k 9 6 10 0xa903c16116bf2403b74265b5dbd5e4c20cba180d6e5a668f72da0da431ae1a32a7c02e73871e764470f472b0c0641649b2f0340c8600d062ba7d4c17e906fd440400c4b
theorem b1432:Impossible (0x408040102200000000000000000000000,0x22e3e240000000000000000000000000):=k 9 6 11 0x196e9e0935ba0e643448fb8b1b9a5b17c93ee591666ce5207f70f8236912278c52d27364441ad4779221a64348989333607247c3
theorem b1433:Impossible (0x8040112200000000000000000000000,0x422e3e240000000000000000000000000):=k 9 6 9 0x128a85d697563556a5653c499a0d112debd4e4d6e29625791a78a9e2307a5e658943d29fa375235e8ee81395c52234464ce47c3
theorem b1434:Impossible (0x8040102200000000000000000000000,0x422e3e250000000000000000000000000):=k 9 7 10 0x6ae13974f79b0369b099c3b4e9cb2a5c3e03690da769326190efe28b11231af73a1b3e20b41a0c85c708d739f1a962cc8690d0e65b6e8d9f2c1e34d2f9209d175040582593759737ae4b
theorem b1435:Impossible (0x88040100280000000000000000000000,0x2e3e242000000000000000000000000):=k 9 6 9 0x16dbe02e91f71a4566b69438758d00655cb6f0e5307e800935d93ca5a2329829978101cf8723
theorem b1436:Impossible (0xc040100280000000000000000000000,0x82e3e242000000000000000000000000):=k 9 5 9 0x6a978d5ac091fab8e3245647a4851ebf45ce0bd532a52e71e048d4b
theorem b1437:Impossible (0x8040100280000000000000000000000,0x86e3e242000000000000000000000000):=k 9 7 11 0x22a2070669504e2416d90a7daa001fab8db9acd81c22f01b991c902bb6408f7205793e664c8b14b24485bb65da7e9326088db99e4b2072a74a1c2a708034d3255eb3c30cd940e47f5dcc4b
theorem b1438:Impossible (0x88040110200000000000000000000000,0x2e3e242080000000000000000000000):=k 9 5 10 0x18d720201a146f051c270f82c12afc2468b87f00ad21a69b7ca094f94c9c46a1eb
theorem b1439:Impossible (0x8040110300000000000000000000000,0x82e3e242080000000000000000000000):=k 9 5 7 0xf52adb9223efe4cd64fa0598379d1de6462304e91552a0e0b
theorem b1440:Impossible (0xc040110200000000000000000000000,0x82e3e242180000000000000000000000):=k 9 6 9 0xb4c250ea353e5469014946a88e46293551fed11e8d53b4492ae974b3cfd6104d2e48d078a55643412e0b
theorem b1441:Impossible (0x8040110208000000000000000000000,0x86e3e242180000000000000000000000):=k 9 6 11 0x12e29703e7a88fd4c9de7932047634d319322db32916416cb23d05c7ae12ddb432373a543caba49b4b815e769d9735ea2761f73
theorem b1442:Impossible (0x8040110200000000000000000000000,0x86e3e242188000000000000000000000):=k 9 6 8 0x3d7441429dcd34129ee36cc1366c94bd05c419adab33f4b8d73e1ce5cef295d4ad4470246a95668eab
theorem b1443:Impossible (0x8040500300000000000000000000000,0x2e3e252080000000000000000000000):=k 9 6 10 0x94ab4a7c99ada56ba0d1e2a091ca4680195d61cfd267f976bf7b6d4065c0775a2d40ecc6ef23119e7e8ca0b
theorem b1444:Impossible (0x8040500208000000000000000000000,0x2e3e252180000000000000000000000):=k 9 5 10 0x373f956597e52a64d2e24ea61e525d2df5326206bc59bc488b0c2b
theorem b1445:Impossible (0x88040500200000000000000000000000,0x2e3e252188000000000000000000000):=k 9 6 8 0x16a6b546f03ad4704eb4d58bb56232f9325bd68ab910e4ed275badf211c39192a9003e250d3
theorem b1446:Impossible (0x8040500200000000000000000000000,0x82e3e252188000000000000000000000):=k 9 7 11 0x724ef1a4afde9491aedd3a6546f001c8db996d03a95528d3afe9ca56cb967a9878c89868a5c61cfca461b748cf952e7d7059b3c540e0b905a13215f264be4e8fad72b93ae88b345a4d036439c8deb
theorem b1447:Impossible (0x408040100210000000000000000000000,0x2e3e652080000000000000000000000):=k 9 5 9 0x116e6e6cbced90e7046cd112d1bac56b7713913
theorem b1448:Impossible (0x8040100210000000000000000000000,0x402e3e652080000000000000000000000):=k 9 6 10 0x12b2a7c2e6b952eab11183a50af0841cc144b053c997f46dde817eb554fd52e665e0cf3f78972983f50822705e2231112331bea5411856b92a4a5a6d3c2462332eeb
theorem b1449:Impossible (0x408040100200000000000000000000000,0x2e3e652090000000000000000000000):=k 9 5 7 0x51beadcc36f8ebf76f864f8166859b364a1790962910a2eb
theorem b1450:Impossible (0x10008040100200000000000000000000000,0x402e3e652090000000000000000000000):=k 9 5 10 0x42b93efd409360b3864713479a168c9c79691663582f91ab0c2b55b45cd31b7b4dd780cb
theorem b1451:Impossible (0x8040100200000000000000000000000,0x10402e3e652090000000000000000000000):=k 9 7 10 0xe546eb9da212826c8a2417a2769f045d7ca35cb25d36ecb8508b372d73f216528f06fc50b4cc14978aac36090b3b2e76a537166890f059d13b261358fd4650c9e3565fa4db8ed7af56eb2556fc97a783f1973
theorem b1452:Impossible (0x18100100240000000000000000000000,0x2e7e240000000000000000000000000):=k 9 6 8 0x21023e5a4fbc288dd22734ddd689f08eab7d275b9ad0724f9e9bafd2f5b561cc36a1fd247fa6eb7a21af3
theorem b1453:Impossible (0x18100100a00000000000000000000000,0x2e7e240040000000000000000000000):=k 9 4 6 0x7a412812b65a1c8263816d4
theorem b1454:Impossible (0x18100110200000000000000000000000,0x2e7e240840000000000000000000000):=k 9 5 9 0x93694bd867c3553955d2f705ac31180d63b536a
theorem b1455:Impossible (0x18100100200000000000000000000000,0x2e7e250840000000000000000000000):=k 9 6 9 0x95ebc48c1a89b492276ae5586e921ad79cde188e46cbd4d4c0798d6ca7ded3218823b4a56d347998c1689705a7c73b0d1151e7d5de44e3c6ad0b
theorem b1456:Impossible (0x10008100100240000000000000000000000,0x12e7e240000000000000000000000000):=k 9 6 12 0x1e9ba49a5b7ea0ae9eaab39b203b9d6800b6522a1997acb6f07abaf05a701f321fa6eabbbbc3e60e2bc4c8350efa47af926cf1375bada1fa91c76d76a105e0dab
theorem b1457:Impossible (0x50008100100200000000000000000000000,0x12e7e240040000000000000000000000):=k 9 5 12 0x1b48abba10f18ebb7ab05638f3aa6be521a6d9670d72926079816cac22b
theorem b1458:Impossible (0x10008100100200000000000000000000000,0x40012e7e240040000000000000000000000):=k 9 6 12 0x15923fd40f0e62cacb53840f0dad7d240b9610c1d2d6181a99930dae5ec8f412750adae016ca1dd87592129966d4c79b2f9708edaeec70dac71e605f50acb1a9aed846f1e75c75a85b5743
theorem b1459:Impossible (0x88100500200000000000000000000000,0x10012e7e240000000000000000000000000):=k 9 6 12 0x10a9b489d383aaec9194573379da6c9fac12e5819453d74db3264a9b60889864b4db8532de6d4f4c76f093c28769966287297abe73028c451f3
theorem b1460:Impossible (0x88100100600000000000000000000000,0x10012e7e640000000000000000000000000):=k 9 6 9 0x5b5151bd2a99212f42391c264f5a18842fd5ead3a442eb863ec8b73209e2be551a2df8283259392ed3ab23352aaa3ac2ccb
theorem b1461:Impossible (0x88100100200000000000000000000000,0x10012e7e640400000000000000000000000):=k 9 6 12 0x13697092c3a9a96582b0d259048ab46a419627fdb65895e9ae6c9973077963991f3ea9af7387b4f0327ad36702cc47c963a2e11967ce2b
theorem b1462:Impossible (0x2008100100600000000000000000000000,0x10092e7e240000000000000000000000000):=k 9 5 9 0x564c894fb882ad8ed1069b253efa4e96d1302eef45db142332c1c2d774292870f8619743
theorem b1463:Impossible (0x2008100500200000000000000000000000,0x10092e7e240400000000000000000000000):=k 9 6 14 0x13428c4b0d9593222c95eb54fd05188a69a65b734bf1449992c7a90151460c9fa8572d4bec865990c50e1a16b58e5cf07098a5a65bd3ac991f3
theorem b1464:Impossible (0x2008100100200000000000000000000000,0x10092e7e640400000000000000000000000):=k 9 6 10 0x227cdce0f94f9256792e02e6434da136cbe52e72cf96e084c210508faaf27cf73cb52b7a59041e4f99973582d4bd8e644bbdf4983e57a96691a864c0464a7ce2b
theorem b1465:Impossible (0x2001008100500200000000000000000000000,0x12092e7e240000000000000000000000000):=k 9 6 9 0x1b494a3749666e29b2299f4dfd261b436d36c7275b663861b6d71d584dae7774592a2cc860c9ab
theorem b1466:Impossible (0x2000008100500200000000000000000000000,0x13092e7e240000000000000000000000000):=k 9 6 11 0x1db49326396a101efe58769a4580c9c0cd47be03234d33de9bd69b48793d1b0c78a1dec9e46ded4c2070f5b6ddc8f322d2b
theorem b1467:Impossible (0x8100500200000000000000000000000,0x2012092e7e240000000000000000000000000):=k 9 6 11 0xdb5038964a528f8f564eb215f46445fa439ca529d3d525c2a07bccb21ca46ba851b420281a496391ae659e468a3169f38afeab6d03618dcb
theorem b1468:Impossible (0x8100180200000000000000000000000,0x12092e7e640000000000000000000000000):=k 9 6 9 0x16629d6c508eb334c3068f57caeb64a87aaf4dab69a2deb2844587057ab6a3e430c0dd2c1ebac9f3c1973
theorem b1469:Impossible (0x8100100200000000000000000000000,0x12092e7e6c0000000000000000000000000):=k 9 5 10 0xa4b925e344416b1d2b7ac94bb8d1e8c0f74ad511e0e338044b3
theorem b1470:Impossible (0x9000980200000000000000000000000,0x2f7e240000000000000000000000000):=k 9 6 12 0xa90e0910da063cb34d728bc8c7f203d2bc553e4059961b4b964a9b2f27a063c7833e02f9c3803
theorem b1471:Impossible (0x9000902200000000000000000000000,0x2f7e2c0000000000000000000000000):=k 9 6 9 0x5a64f842db275a66254c2866396a9f38135215a90a1cfab01a6dc22d0c2d6ca006beae0eeb
theorem b1472:Impossible (0x9000900200000000000000000000000,0x2f7e2c2000000000000000000000000):=k 9 7 11 0x5b5eab68d3e972f59d72bf477b96c9616be30da278d2cb64d361e126cb1964e9449a9c2ad0abc69cd86d918fd58ca5b4b589d7154c8b4fcbf01c3ae47ab870db27e1bd2a993c869da7cf3aeeb
theorem b1473:Impossible (0x8000902200000000000000000000000,0x3f7e240000000000000000000000000):=k 9 5 9 0xb55c98c0f50bb655c65cf57ef5cf891a97eaa0cf058ad32500600f55141bc8eeb
theorem b1474:Impossible (0x8000980200000000000000000000000,0x3f7e242000000000000000000000000):=k 9 6 14 0x32f8839805b45e703e69aa869519321e5e9433e25191739c80eea158e07fac0c186505b2fd624ca0b52e9265f423
theorem b1475:Impossible (0x8000900200000000000000000000000,0x3f7e2c2000000000000000000000000):=k 9 7 12 0x6db0fde14620bb535a63f0b5f1d3c49827324a2977665930e8bc8eb91ca64ec7f2bac721c63f949fd713ac079914a518d26a8528065c17aa04a575cd78b394da57a97f933e29cce80b91e28465ea6382c967323badab
theorem b1476:Impossible (0x22008000100200000000000000000000000,0x2f7ea40000000000000000000000000):=k 9 5 6 0x39aa36925cc12dcd2b8da69f12193155a05090f3
theorem b1477:Impossible (0x20088000100200000000000000000000000,0x2002f7ea40000000000000000000000000):=k 9 5 7 0xe6a8b6c1dcd6ebcaa8c12f4da9dade3c6da6cdcc878ef1ebfcd4afcb
theorem b1478:Impossible (0xa0008000100200000000000000000000000,0x2082f7ea40000000000000000000000000):=k 9 5 8 0xd7cfd4d42a5dcc8dca6de0b540252704d53648910de9faa710686de1a012218f3
theorem b1479:Impossible (0x20008000100200000000000000000000000,0x82082f7ea40000000000000000000000000):=k 9 6 9 0x6de5addde843c58242cb741e58709227aed4198e0432e6834c2a539c3d3f161123532c890ebcb0e097a9d249b44d4fc8388324b5e87421805a1ce186d12c8723
theorem b1480:Impossible (0x88000100200000000000000000000000,0x20002f7ea40000000000000000000000000):=k 9 6 10 0x396b7753e884c8f5645b3954da6463c69acd51c2646f4e5305ab05c9b9db13e56a56533a513f93836a91f2541d7c950641a654d46a8a6e752bd35e9ce6b264d9cdbce47299cdbc1a7c3
theorem b1481:Impossible (0x8000102200000000000000000000000,0x20082f7ea40000000000000000000000000):=k 9 6 12 0xd94104c20779db81441696eb5a8f5cc3660b9af8ff283cb6490ff3196a41b5391b65042b8b26a34da34c5652258274b82e07cb478c3a9a8d606a0564e958ac84a82cd74663eb
theorem b1482:Impossible (0x40000000008000100208000000000000000000000,0x20082f7ea42000000000000000000000000):=k 9 5 7 0x1194db070da54c68d5a67d6c9a6640d039b53498a8ac8cebab
theorem b1483:Impossible (0x208000100208000000000000000000000,0x40000020082f7ea42000000000000000000000000):=k 9 4 5 0xb5b6b8079b66d8f415f2c1993
theorem b1484:Impossible (0x8000100208000000000000000000000,0x40000020282f7ea42000000000000000000000000):=k 9 7 15 0xeb4785ca4cbdd2f327a98dd69d48b672a3c819e64e74bdcc8f4fd7860c04abafc964a56bce55819365b0c8cc6dcd7225ccbc1c00af918e4fa0e689706417831dac7c57055e0ad6b660e54e03ce46bcdd6bd0c743
theorem b1485:Impossible (0xc000100200000000000000000000000,0x20082f7ea42008000000000000000000000):=k 9 7 11 0x35436a1ed54e3421b8019add20e157e5adc1e7d62a1c1a7a3c5a9454bf5e2730c6a683f285a4371b3cd2c54a9c40d03d0b62841873919cdd0a215bbc8e942a8fd2f2f5808450dc619733cb8903ce0b
theorem b1486:Impossible (0x1008000100200000000000000000000000,0x20086f7ea42008000000000000000000000):=k 9 6 12 0x85e4f25af2a6a35cb4af96fdf00e996fde1b4a9c06acf2ccc6923350efa4d7957d1fafae82a70079f67432647ddfd693fdc6e256a36441079f0e3255db691c69b2de16b3ccd5c07391bd3
theorem b1487:Impossible (0x8000100200000000000000000000000,0x21086f7ea42008000000000000000000000):=k 9 4 4 0x3d7b295c67868e3255e0b
theorem b1488:Impossible (0x20001400900280000000000000000000000,0xaa2a240000000000000000000000000):=k 9 5 7 0x14b7c79e0b44b13afabe1b65e2f0d62765e10b859a09093
theorem b1489:Impossible (0x20001400900200000000000000000000000,0xaa2a240080000000000000000000000):=k 9 7 10 0x79ad475f2699721296524c0958c4643715a396c366877a14b3d552e8467c55a763ead727561bc39f45eed26e491e78b1de6f5785e475926ce25817ea3dc86d81dae4a169a93c66885f644fe5343add44fe53412ecb
theorem b1490:Impossible (0x21400900200000000000000000000000,0x2000aa2a240000000000000000000000000):=k 9 7 12 0x4a992479ec0868b0f895eb0364a13d075e2f9ec3168b249d58e57cf21a6641d5963ce544e541cb14564494aead498ad94a976cb35cc56c9dbd161459451189342db289d760d69d10c4b
theorem b1491:Impossible (0x81400900200000000000000000000000,0x2002aa2a240000000000000000000000000):=k 9 6 10 0x26509483b5999e4f277b333ca167952654e1b202bcf57a36067783d565010b5248fd70946bd058858224526a3
theorem b1492:Impossible (0x8001400900200000000000000000000000,0x200aaa2a240000000000000000000000000):=k 9 6 10 0x179321579167906ce1452452626649f5ead46c52459641499e6cf6358f47cb32af797a28e42167982f84594e48c4b
theorem b1493:Impossible (0x1400900200000000000000000000000,0x280aaa2a240000000000000000000000000):=k 9 6 11 0x20d6c89345664cb9f097cd979815e2a1317c5be78a158d39714f26ce673cb1cb16b9256ca17b872d19f0a98ab81ab12c51b2b9efb8012051e0939723
theorem b1494:Impossible (0x11000d00200000000000000000000000,0xae2a240000000000000000000000000):=k 9 7 10 0xa3533c229e4d12ee402472a77c6d8af1b647c3bae36c9f8e24638dbc70778f4d922cc69caaa5cb4e3cd922dd28eb649891a069fd64960cc15bbc5509b91d7797a17080d37daf5f790464b06a71b4876b447c305b6424139012deb
theorem b1495:Impossible (0x11000904200000000000000000000000,0xae2a640000000000000000000000000):=k 9 6 11 0x24d2a868b850a4854437c7443aeaf16018ba119260e60144a0f23649de2484f5b244ffaf734db96bd3103b40634c878ac9a21085c3184b3
theorem b1496:Impossible (0x11000900200040000000000000000000,0xae2a644000000000000000000000000):=k 9 4 7 0x5b44e1c7ae8d93751268d9d2b
theorem b1497:Impossible (0x11000900200000000000000000000000,0xae2a644000040000000000000000000):=k 9 6 8 0x851a0ed7aed23b6411c6980c86bd7b4a560086bd74a0163b4ef1ebda52b04a13df6a6240d30190fab1da35c55eb816900f44a23f5679d054b5238d304dade390deb11893
theorem b1498:Impossible (0x2000201000d00200000000000000000000000,0x1ae2a240000000000000000000000000):=k 9 6 11 0x42f5c57062a3cc082a3dc0959b6c98e145ced5c8132e2a459ef364c6d618b74a6597ae24a8d6a1cd9224d4ed6884ba886038cef1479fcb7783c6a64bd44316193
theorem b1499:Impossible (0x281000d00200000000000000000000000,0x200001ae2a240000000000000000000000000):=k 9 6 9 0xb2585946df2de9d051af47a5cef30271b58f6789fc88350c9c240955db6b1c2f4a546f862508e3798b3
theorem b1500:Impossible (0x80201000d00200000000000000000000000,0x200009ae2a240000000000000000000000000):=k 9 5 8 0x1c9a3c9cd6b9698204bcce67a744c1254c7fd3116954c13d41c6cd1643
theorem b1501:Impossible (0x201000d00200000000000000000000000,0x208009ae2a240000000000000000000000000):=k 9 6 10 0x8dbc7320b25277b3324bd3cf1638e46cb38dbe7e3bc126ab07eac8789e39df398610e5849327180ed5098accc76d9e241dbe5b8ed2b9c2661092ced30dfcf32ea21813
theorem b1502:Impossible (0x21000d00200000000000000000000000,0x21ae2a240000000000000000000000000):=k 9 6 8 0x3b2736c9a3eca1246f97ab4b96a923bd68fb2f5231e7ea4364256435eb849507804ceb5c903381791a36882b4783
theorem b1503:Impossible (0x20001000d00208000000000000000000000,0x23ae2a240000000000000000000000000):=k 9 4 5 0x934b224b1bcdf2107582d3c8812643
theorem b1504:Impossible (0x20001000d00200000000000000000000000,0x23ae2a240008000000000000000000000):=k 9 7 10 0xc7cfb254893f5bc8872e26c885724210d9993361a4240f391ab4d3b0d72ec30d82ed4f2919644ed4f2bae73209bfae8d0843e1a242d4b9810578e84918a8876e14b472cf3e790baceb
theorem b1505:Impossible (0x81000d00200000000000000000000000,0x2023ae2a240000000000000000000000000):=k 9 7 11 0xd6f9f4b6cff2c2e53a198b902f00a9e25961e1791051a6dc7cb2123c1eae10a8ab2719d5734d21ac28a7891bf49384247c394813b3bc4ad99994279fd4c30a46aa04167678654ceb
theorem b1506:Impossible (0x8001000d00200000000000000000000000,0x202bae2a240000000000000000000000000):=k 9 6 9 0x1d6908da0491bad8db296e70129232660badd190c676b0c089b7c886f391e0c562bea74acee236d9169a0d21c8f87892a3ad6a1adf2c848c4b
theorem b1507:Impossible (0x1000d00200000000000000000000000,0x282bae2a240000000000000000000000000):=k 9 7 9 0x4cd24c98bc1cb248f29383e1a38a6d9f0011861df2c72fb21425a32a6d99610c5a03a4e8d47993bf08496164a3708eb71e2e6479b97a9c271a758d10e18a89700e4eb45840c989723
theorem b1508:Impossible (0x401000980200000000000000000000000,0x1ae2a640000000000000000000000000):=k 9 5 6 0x15225cc9f2479cf8e4739f3870a9e26424239cd118d3
theorem b1509:Impossible (0x400001000980200000000000000000000000,0x41ae2a640000000000000000000000000):=k 9 6 9 0x29484e4ab13221c8cc6bd0a9a875b74422ba884ca46639c8eda2d44ed7a7012e43a4d1190488a25e882b86231a6091a783e4e706c0cbeb
theorem b1510:Impossible (0x1000980200000000000000000000000,0x40041ae2a640000000000000000000000000):=k 9 6 11 0x12d3e60108dd6494672c264e6e344662491c34db0e8cbaecb444ba32112232cbecfd18d531478934775e3b270f8baa09509e7c78384b6bd73ce0fc665973
theorem b1511:Impossible (0x401000902200000000000000000000000,0x1ae2a6c0000000000000000000000000):=k 9 6 11 0x3c9a6c0343dbb5e19010b222a6d25dd0b067e711a8cc148e0b5268d78de9c010d4c550934805931e38c9cebbad06c8def518b834fab
theorem b1512:Impossible (0x1000902200000000000000000000000,0x41ae2a6c0000000000000000000000000):=k 9 7 9 0x25a23012d469b60ecb25a947946250f3c05ce168f7232593e5b23270250b9c0d4a61d1965dd63b51b659ea9f1e0d56f9fcf2246dbbf0e34b2d19a3445b694ebb2d870a3439a0a0ceab6434c49c19dccb6bd305a2257d5813
theorem b1513:Impossible (0x601000900280000000000000000000000,0x1ae2a6c2000000000000000000000000):=k 9 5 8 0x4a4a2405a5ca1d5a7325eae67b9a025ccba8099676bc0d52273550668d36867e3
theorem b1514:Impossible (0x401000900280000000000000000000000,0x21ae2a6c2000000000000000000000000):=k 9 6 11 0x3b50bbe7abc0ede104427a0c6093103b1ec131023948e8946f92e432b9404b829960b4e90bab64d967b499cb50b79a75f8deb
theorem b1515:Impossible (0x1000900280000000000000000000000,0x41ae2a6c2000000000000000000000000):=k 9 6 12 0x8dbc37ab2ee5b4cbab98f5d19804126c9f8d1eac4688cecbf51a082db83c6fb7846d1a68ce94481c24a1665a4d9095d5813
theorem b1516:Impossible (0x1000900200000000000000000000000,0x1ae2a6c2080000000000000000000000):=k 9 6 9 0x22637a8b9d2f508f1a28cc7076598dea4cc50a8a04604c926459ea3c951882679b27e3a585a2d57ab6a70a795198d5211126d1433b27ac4603
theorem b1517:Impossible (0x2008000400900200040000000000000000000,0xba2a240000000000000000000000000):=k 9 6 8 0x464abbd3a63305bd33e0ed02b676b4c807ca67324d1e694cc6966736f4cc6ce651e0e324decee3cb8adc085e315b57f9703
theorem b1518:Impossible (0x2208000400900200000000000000000000000,0xba2a240000040000000000000000000):=k 9 6 10 0x373ca3b5c9ce6ed6910b8941e6199638e5b25e1558f97c7ca85f9649adc9b779e130e9b7cad99f0c9fa60293
theorem b1519:Impossible (0x2008000400900208000000000000000000000,0x20000ba2a240000040000000000000000000):=k 9 4 8 0xb20b6c8680bea4e1540
theorem b1520:Impossible (0x2008000400900200000000000000000000000,0x20000ba2a240008040000000000000000000):=k 9 7 13 0x1bb52f3ca93e5f6fbc4a4e6cf33999bdadb5acce0680f149b726635ab31b01499e50ba8d9a4b8435cbce6cb2d5f88c9a5291d4abcb426636cb16d332cbd3d75205b034a58c76c0dac32d495fc96bb9aa6c8899e5285cf736b706b504058f3
theorem b1521:Impossible (0xa000400900220000000000000000000000,0x200000ba2a240000000000000000000000000):=k 9 5 10 0x4a66833d95a5afa565d5313866f99b65a173344a6bc9098056234087ba861e3
theorem b1522:Impossible (0x8000400900220000000000000000000000,0x200200ba2a240000000000000000000000000):=k 9 7 14 0xe99af10d159052d10a33e354a105788a6c34a9a871e284d534a78a68c153b952299b59ba1600cb56a3baf14224d926d9d03cd9552e3c7c8f8e5dd3d7bb70291a8f6a134c8f34592714eab
theorem b1523:Impossible (0xa000400900200000000000000000000000,0x200000ba2a240020000000000000000000000):=k 9 5 11 0x14d9058db6591482390f331bd5679a6a20291e01705d96c108a70c93af20052cd2b
theorem b1524:Impossible (0x28800400900200000000000000000000000,0x200200ba2a240020000000000000000000000):=k 9 5 8 0xc5b77f452af2ddd363e26eb65f92212f74a970a9b33e9b6ff2ee913022e771cb
theorem b1525:Impossible (0x28000400900200000000000000000000000,0x200280ba2a240020000000000000000000000):=k 9 7 12 0x21acc002ae59edbbd39a3d7eaf96492dc4cb1ba897b212f550bd5badda2c26e2361d138fb2a1283b7e8231ac1e2ea344eccc76815d6e495f641284434bdd28525dd681186db44b11a2a4d6b
theorem b1526:Impossible (0x200008000400900200008000000000000000000,0x202200ba2a240020000000000000000000000):=k 9 4 7 0x1d95144e7aa0ce37d4d1763a5edb45cb3
theorem b1527:Impossible (0x200008800400900200000000000000000000000,0x202200ba2a240020008000000000000000000):=k 9 6 10 0x6e5d6df146d90b8a577bfdaa583b71d290dca955735452cf56c925819a221b899aeb58bd1213aad99aa4852cb3d5ac4a2aadcb
theorem b1528:Impossible (0x200008000400900200000000000000000000000,0x202280ba2a240020008000000000000000000):=k 9 6 11 0xa54975672029c3cb335b63cbb16a5875544caa519a2f06e30498d04ce6d7998d721e7caa4c45e40fbca5311e972d86b5aedc0cc54b8f45d4b0c6cd10dc92b
theorem b1529:Impossible (0x208000400900200000000000000000000000,0x20202200ba2a240020000000000000000000000):=k 9 6 12 0xd6bad169982629005c35b044e72cd528b4f865d8b030116b509cb31ac920a24327e431a64013cd1b608d01b3209a28710a59d138d5247cdb77996e1199cb37103
theorem b1530:Impossible (0x8020400900200000000000000000000000,0x20222200ba2a240020000000000000000000000):=k 9 6 10 0x75701b5081589ad10e9bca698f93238d952f94b8d6b472a64219adc639704c32e4ea43b4214c072ae75b5c879f660ec36579bd5a139675fddcf1109cb7208365b9072d06e8e8b
theorem b1531:Impossible (0x20008000400900200000000000000000000000,0x20222202ba2a240020000000000000000000000):=k 9 7 10 0x12ae052b5ccdae79f60690a062952e2078c16f05f21e4b1c74cf2691180f12a171b658111ca07d942704d952fc3cb9c3a1546c15732dc838c1a139580eab591079e38749a85b0e8b
theorem b1532:Impossible (0x8000400900200000000000000000000000,0x22222202ba2a240020000000000000000000000):=k 9 5 6 0x4529c0a45b9f16bf4e311612af6bec8092703cdb073e56756859a13
theorem b1533:Impossible (0x60400900200000000000000000000000,0x800ba2a240000000000000000000000000):=k 9 6 11 0x246d574041609604450e5da5431ea99cce5bb3ec800aa48939013ec8b3b1ee8d440e1e2ea9326134c8960b673a0ad2b865bd81adf30714b960a5ec5f65eb99b4c51c37dff8a346e3
theorem b1534:Impossible (0x2040400900200000000000000000000000,0x802ba2a240000000000000000000000000):=k 9 6 11 0x255b87356879c6588af84dd7196212ec6090e21306ee0942818258212d6b9424ac86a17930c2c2bb4b1394648845b7711aa2062352bcca82261603
theorem b1535:Impossible (0xc0400900200000000000000000000000,0xa02ba2a240000000000000000000000000):=k 9 6 9 0x736fba4dfe4ae15d362ff68b1cbfdac4734c80311b7dd6f6e0b32a7794cbadd3b7cf5b330595aadca81399cae862e298ed3201d46cf7166a3
theorem b1536:Impossible (0x840400900200000000000000000000000,0xa0aba2a240000000000000000000000000):=k 9 5 9 0x65da51abe3c5a35ea8b10b51aa006fb5415e25634cd8752a78b8ba3b114c2b
theorem b1537:Impossible (0x40400900200000000000000000000000,0xa8aba2a240000000000000000000000000):=k 9 6 11 0x15fd1266e41d4a727082871d2484b057d8e322d16680b8dd4684b0aaa749048f02a146ef402166a901b8c121585824296bd188d020509268563565b650bcbb68a3c11a030ae2dcb
theorem b1538:Impossible (0x40020400900280000000000000000000000,0x804ba2a240000000000000000000000000):=k 9 5 9 0x17ca681d5a24f566b826744365990d32e4366b8a744435eb
theorem b1539:Impossible (0x40020400900200000000000000000000000,0x804ba2a240080000000000000000000000):=k 9 6 11 0xa5424d212e31224cd1de195262539b7cb9daac3ae87db75cd72c81bacb086e89ad460a1cf294c16a5c35c3bdd5ebc522056434ef529ac0ba50ab3a64eb79b2ce8b
theorem b1540:Impossible (0x60000400900200000000000000000000000,0x806ba2a240000000000000000000000000):=k 9 6 11 0x525c883ab91a58e15c17aa0442eb05a754485191ac136315ac7124d217905703754af45b95ee43720a893d572fa4124d6d44481b35c875603
theorem b1541:Impossible (0x40080400900200000000000000000000000,0x2806ba2a240000000000000000000000000):=k 9 5 6 0x3a8541e79020be29a0deaa48172311a2dc0ea3
theorem b1542:Impossible (0x40800400900200000000000000000000000,0x280eba2a240000000000000000000000000):=k 9 6 11 0x1aa5c1a0cdf214a6a953c1733b1bab88aed95182c16b92e2f36a886909cb167b9221576ca8dd60b01bad22f2bc9de391658e29925821110ef82c2b
theorem b1543:Impossible (0x40000400900200000000000000000000000,0x288eba2a240000000000000000000000000):=k 9 6 9 0x3124c461101295dc98fbca51468598d2bf1432644a15784cc68976331aa006398a3aa5352bc8f18e4402c2b
theorem b1544:Impossible (0x2000440900200000000000000000000000,0x4804ba2a240000000000000000000000000):=k 9 6 10 0x2bfb8b1109cbd5c27ab75ea44b93f65e8485bde479f5864af12b1eaa160206f37ce84030b
theorem b1545:Impossible (0x20440900200000000000000000000000,0x4a04ba2a240000000000000000000000000):=k 9 6 9 0xbc81ea232079250887081e41d9b733da25440bd5866f2eccef1e0171951c8f14c8a4a2eaf516e05a81aff69f7c5ec8f342120278a40136316703
theorem b1546:Impossible (0x440900200000000000000000000000,0x4a06ba2a240000000000000000000000000):=k 9 7 12 0x11953ef205a8c9a44a7f536546031c8a6c6ea3cc054db38f7227ac55c31742ece83bc15c615de799638a6eaa36575daf26ce6f14a84b09935c6e514f3399b1b822d448e0789e42b3db63429480cf6a8eeb
theorem b1547:Impossible (0x80401900200000000000000000000000,0x4804ba6a240000000000000000000000000):=k 9 5 10 0x2d323401106a724f042c9cc0b96090cc9bad8293fa80dd6c8166a3
theorem b1548:Impossible (0x800401900200000000000000000000000,0x480cba6a240000000000000000000000000):=k 9 5 9 0x727ea40ad1660993c14b1c1022f3244cc913c659dbc725cc49b50f3c5ae00e2cfa90a3
theorem b1549:Impossible (0x401900200000000000000000000000,0x488cba6a240000000000000000000000000):=k 9 7 13 0xb2408f54b9f0946b569f4e873e8b4c8b3abc9a641e2960993ae44849eadc969b2dc6a3fadd540f01756cb20e44a42488af20a1c9d9a71b9c65448fd48f1e2d7aa07425ca10f02bc2e0b
theorem b1550:Impossible (0x400900200000000000000000000000,0x4804ba6b240000000000000000000000000):=k 9 5 7 0xf304e5f359be0badf6f66460d8c0a3070f82c5235f5993
theorem b1551:Impossible (0x20040900280000000000000000000000,0xbe2a240000000000000000000000000):=k 9 7 13 0xf9002c2497324a102dd6ecd32e3789e13d2c5eca61509f397d9ecc16004b06eba8bae465902f29021720b24872880b05baef25c01833ec80f481417eaa22975c0f73078100044b050fbad2b
theorem b1552:Impossible (0x20040902200000000000000000000000,0xbe2a240080000000000000000000000):=k 9 6 10 0x12b0c060d32418b4e723551f9c926d1061d6cab9c88e2eecf73c7b2418a006cb5468d09d2aa41ba6e4d4693109a0eb2ccd79293f5a8f8cef5423b31e6e58ad538300baaeb
theorem b1553:Impossible (0x20050900200000000000000000000000,0xbe2a242080000000000000000000000):=k 9 7 11 0x21a740b673abaa5b39d5d3b36e77942ebe320582f5f4972a2dd40b28daa40f2cd13974aa37672305a20db4561f3e5e365b002e96cea3e512b39d02c17a0470cfb22555a9c025633ad5bac6b
theorem b1554:Impossible (0x220040d00200000000000000000000000,0xbe3a242080000000000000000000000):=k 9 4 5 0x114bbb8d54857495a723955afa3
theorem b1555:Impossible (0x20040d00200000000000000000000000,0x20be3a242080000000000000000000000):=k 9 7 12 0x2e7c59e560b41b558660fa254d57a1c9f26417109792a7cce4a572b759e646202db68441a2dc01537cf33ba5caa58695d26ce6bde735cf64b091c10b37dbcde116604fd756dd695dd33aed357b9fa209d6468364f057902396758f3
theorem b1556:Impossible (0x20040900200000000000000000000000,0xbe3a642080000000000000000000000):=k 9 6 10 0x238d178ae7a104acbeac54ba1288167f55d78c1fd544072eadf30715aa3eabade6bcd26683bcab7cdd707ea82e6b
theorem b1557:Impossible (0x680040900200000000000000000000000,0x2be2a240000000000000000000000000):=k 9 5 8 0x1b596a375fd2c87246c4b54a2e593164351a07a928e2c46f1c096a046e623
theorem b1558:Impossible (0x480040900200000000000000000000000,0x22be2a240000000000000000000000000):=k 9 7 11 0x6ed62eef8b2cbe62a64f165847e2426cce9b64e24a39adb5c98bf951b39b7cdd5bbdd311bd60b640cb5edd00b5523b96948123759ab5f1d978dae2d302c72c11e2d90439db897ae1f16a3
theorem b1559:Impossible (0x2000080040900200100000000000000000000,0x42be2a240000000000000000000000000):=k 9 5 10 0x1b263436b10eb74421817f06340bd2dd275193b2d924039e26be2
theorem b1560:Impossible (0x2000080040900200000000000000000000000,0x42be2a240000100000000000000000000):=k 9 7 11 0x13b516d567b7cfea1274b5ebc03daa39acf6b96f54be78726fc563cd07702f882b0c8976019c055ca408470e665d8deac65a7c6190e6d494b93d147571635e259c486b94a74b7c756758af5293b5b072cbd34a167c10f0763
theorem b1561:Impossible (0x80040900a00000000000000000000000,0x200042be2a240000000000000000000000000):=k 9 6 12 0x296d34dccd88b8b952e89abaaf423f196d33c3b893143b88f0c302f958fabe3c52a0d12854a039d2f97358643bd2a17e5c5a8d50f563
theorem b1562:Impossible (0x80040900240000000000000000000000,0x200042be2a240800000000000000000000000):=k 9 6 11 0x3add7423decb34ec754270c05239538f0a29a2db48162b358d335a835c0d53331aeb03756238e29e10ed65de6244a24d1a9ac69f33e4b2a9d89bac1dc45345a04f5df3
theorem b1563:Impossible (0x80040900200000000000000000000000,0x200042be2a240840000000000000000000000):=k 9 6 11 0x5a718ae3421da78b85bd7b0f1c92004e6bb1e957518a929e59eaa51ad2255102a64a9eece066b666956e38a6835ef01a544229b1763
theorem b1564:Impossible (0x200040900a00000000000000000000000,0xabe2a240000000000000000000000000):=k 9 5 9 0x86aa1a25a48f42640f35d2d119f8485888618a7cba51a42614be5cd6e3
theorem b1565:Impossible (0x600040980200000000000000000000000,0xabe2a240800000000000000000000000):=k 9 5 10 0x1e92542766c99a51d4422aa4d82bd60ac4f73c76e093
theorem b1566:Impossible (0x600040902200000000000000000000000,0xabe2a2c0800000000000000000000000):=k 9 4 6 0x9fb342aa5f1d28d6b4
theorem b1567:Impossible (0x600040900200000000000000000000000,0xabe2a2c2800000000000000000000000):=k 9 6 9 0x188decc04f03282c138f0e47a39354c942221d7c5824ab81de09e123d12a635448e0b9ae130991dbe950648e2773dbcf136228d91b121312e4b1fc484c8f8643
theorem b1568:Impossible (0x200040900200100000000000000000000,0x4abe2a240800000000000000000000000):=k 9 5 6 0x1aac0a9f2a94a29643a5a3df335bd717ab278da3cc58f4e3
theorem b1569:Impossible (0x200040900240000000000000000000000,0x4abe2a240800100000000000000000000):=k 9 6 9 0x36e8829169e2fd78a0a6b4cf024a77426dc0dbc4427091c021c4da3c6a2689352a5a3fa848291ac79aa459aa55224f662b4559b5cbd751bce46e3
theorem b1570:Impossible (0x200040900200000000000000000000000,0x4abe2a240840100000000000000000000):=k 9 6 9 0x192bd52241db0144d6e33db37ad3e1ebc44152c771fe580ab8e145b65ebf18b331bc53477be54a59eaa946da202d53c5c8e1b497702290f3d5a291b8c6b
theorem b1571:Impossible (0xc00040900200000000000000000000000,0x2abe2a240000000000000000000000000):=k 9 5 7 0x979335fa5438ec7a90c97c59f19af56410ed9826cfaae32023
theorem b1572:Impossible (0x800040900200000000000000000000000,0x6abe2a240000000000000000000000000):=k 9 6 10 0x296ce6519165e60bf4e1ed923b4a8f4a891813753e296e37cc87cd9e0bbcc852c8649b261671ac56015c265a2f893c215c22cccad9fed1a32165abd151cfd01588c0b
theorem b1573:Impossible (0x20100040900200000000000000000000000,0xaabe2a240000000000000000000000000):=k 9 6 9 0x173c785e65b975bc58b345b043cd95403007cb4020d702cd06d9e6a58e079a97535cfa3c92c0cbc0160c8ca9723
theorem b1574:Impossible (0x20000040900200000000000000000000000,0xbabe2a240000000000000000000000000):=k 9 6 12 0xe60f4596e0a74e39a6734482986a70cf16051d2adb181699823aa4d8f8bc4caf8c3468eac8a43cd869d017521678f5e64291260371b26c80e29738b396623
theorem b1575:Impossible (0x40900200000000000000000000000,0x20aabe2a240000000000000000000000000):=k 9 7 12 0x2a8b66882178d92852b1ac129b644b90ec6636d64e4332cf6ae5800df18b30481e9c2a212794b8ec62ae308cbb6649739024a51cf634211c252fc4b9fc1472a4971e1483222e72cb85b811faa9c8127c033b6603
theorem b1576:Impossible (0x200100902200000000000000000000000,0xbe6a240000000000000000000000000):=k 9 6 10 0xf542e2bc3ba0c8734969ccd63f4bd2914101c4990d06e0a57d5a2d0e356210b45a1c6bc0848206b
theorem b1577:Impossible (0x200100900280000000000000000000000,0xbe6a242000000000000000000000000):=k 9 7 11 0x992505efd7e9591240f84a5e3ca1d780eb9b2b5227352fa022e80624d89c640e204bc648688e83572bd5a161b68a4f2b2a57c8f8b548700fe1b34559f14b99abcb1b47816736186032958664655865787cc076b05ee50b9ad4e217a123baccb
theorem b1578:Impossible (0x280100900200000000000000000000000,0xbe6a242080000000000000000000000):=k 9 6 8 0x6488c0011006582fac1e6586d160801b564ad7d25e8647ccf6f960c04d729a0bc55e5b0bbcc59b0c068b763870cb25f2c0b
theorem b1579:Impossible (0x2200100900200000000000000000000000,0x8be6a242080000000000000000000000):=k 9 6 10 0x5ea012a5799649f2ea33800a84a93865817098842b4201099735a2678552501003050bf532dab
theorem b1580:Impossible (0x200100900200000000000000000000000,0x208be6a242080000000000000000000000):=k 9 7 12 0x52a935f0a2c2e000a02d68d2691acd2858267334950609040966b4abaa709e180c28ebbc81e56150b0603aa95852cd665f174a1c6206d0bceb85e19b509c059a7302f36a1387e508eb8b0e57f5887445b5723
theorem b1581:Impossible (0xc0100900200000000000000000000000,0x20be6a240000000000000000000000000):=k 9 6 10 0x21b4c51f285b160bc7ad1cd7a356fb40998c76b30a8a059c2158ab9015abeac266125e9e8630b7854f12a301a2c0c26bccb
theorem b1582:Impossible (0x1080100900200000000000000000000000,0x24be6a240000000000000000000000000):=k 9 6 10 0x5e5eb95750f938ad16764dd68900bf5779301405c28b1af3e7eae97a63b78290167c32d16d27de824c2e9bc247ea1b5afc2d4603
theorem b1583:Impossible (0x80100900200000000000000000000000,0x124be6a240000000000000000000000000):=k 9 7 10 0x253ef8192d404fd204c16916e0792f17b59937cbd272353cc22a67b509c961833d351b91c20c7ae3b4b87ce7204e298ab5ef5c0011eb31de5480f9cb5ef4e52a46791833db796bc1980c1026a3
theorem b1584:Impossible (0x2800100900200000000000000000000000,0x28be6a240000000000000000000000000):=k 9 4 6 0x152f8b54f600e95ead9c0e641423
theorem b1585:Impossible (0x2000800100900200000000000000000000000,0x228be6a240000000000000000000000000):=k 9 5 10 0x233c00f02290e5aba3fa4ab91fc8c64ad4a4db2a3
theorem b1586:Impossible (0x800100900200000000000000000000000,0x200228be6a240000000000000000000000000):=k 9 7 14 0xd8450aeacca16ea24e7949007582e7a2db385a2d896654e5409d44e033289bb92198deb554a305c03d94c9a880f774e0318b14b1575b6711ad714c17ce2406e335a3407966a3
theorem b1587:Impossible (0x20010100900200000000000000000000000,0xa8be6a240000000000000000000000000):=k 9 5 7 0x1f2ea0424c51216e618695ba81c58d9b040c623
theorem b1588:Impossible (0x20040100900200000000000000000000000,0xa9be6a240000000000000000000000000):=k 9 6 10 0x3aba9032e56559998d56c8d1ad2acf89a264d8dc6d9b390e5803956c8936cb56d9618136cf32ced9b380cca0b
theorem b1589:Impossible (0x20000100900200000000000000000000000,0xadbe6a240000000000000000000000000):=k 9 6 10 0xa8f2c68f3a6cd2088756f35d486d5d0c3242c62d9ae43ab027532d2b4573d851caa8d925e6cf6d8aad888e63
theorem b1590:Impossible (0x2040100900200000000000000000000000,0x20a8be6a240000000000000000000000000):=k 9 6 10 0x62837c26bc81a509a8818e12a0070b9cd3ccdf3c7ea6a019a4e6ad566c15aa671431d8c29d240cb
theorem b1591:Impossible (0x2000100900200000000000000000000000,0x20acbe6a240000000000000000000000000):=k 9 7 10 0x39510c9ece146543f524b0b1853a9032d2b878f95c263cd7ea05b57a90cc789913951fa99e0c31baa135ef91270bd5f2d28ec8e198465d0e1693fa5d78ad832fb2620b951b824d2b0182c9125e594c6c34ad6b
theorem b1592:Impossible (0x2000000100900200000000000000000000000,0x22a8be6a240000000000000000000000000):=k 9 6 10 0x1573eac578786f94af8b75f3c8017134aaaa6bd2a1c644abc78c9f2a3695c5a0d249532180d16fa4b893586d5c205caf918f639c90d6b
theorem b1593:Impossible (0x100900200000000000000000000000,0x2022a8be6a240000000000000000000000000):=k 9 5 10 0x34cf254042d126f48266923d16d9c2d96b355585bdb38352655bc8714c1727c89dc6a3
theorem b1594:Impossible (0x60010900200000000000000000000000,0xbf6a240000000000000000000000000):=k 9 7 9 0x34168887235c8058e66891d6e9f0e4614dbecef1920305326aecb0dd98ab94245dea0b866dcc56f8c7cb22038af5f574bd54b6332e538af5b0dc7ab688d68d1e9c769a2b182b0966a93ac6b
theorem b1595:Impossible (0x8040010900200000000000000000000000,0x2bf6a240000000000000000000000000):=k 9 7 13 0x15214f401734912b2c39aa34a2cb6bdf44c371bad7bc06c5301a34e583b6eb1adf2ccb23de541a547f836dba8a749e9a0382db9a8d7da7cdd681c2b86e9a8f82d9761bd6b588df2127dae7f4db2f74f5d130d2b
theorem b1596:Impossible (0x240010900200000000000000000000000,0x802bf6a240000000000000000000000000):=k 9 5 7 0x4a5eb5583136480f332d0856f8422cad7578913c48b99603
theorem b1597:Impossible (0xc0010900200000000000000000000000,0x822bf6a240000000000000000000000000):=k 9 6 8 0xad6a427bc96d285aac5725c22a755b0ac95efd05451ccec7ac1ef2a0ac5362e56a31501713c32a3d14603
theorem b1598:Impossible (0x2040010900200000000000000000000000,0x82abf6a240000000000000000000000000):=k 9 6 10 0x39ae16929d7a9839dd2236aba261694658ed957ad0b5c910ca97cf610b053ac2b35be1c82b7c1134239ae30babc4a519603
theorem b1599:Impossible (0x40010900200000000000000000000000,0xa2abf6a240000000000000000000000000):=k 9 7 11 0x26532c5a658fc5b6fb9a72359843401c5743162ba079f0f5237b033ec6af5e4401b8f3399b1b66c213eda8d65d486b1e6eac9b251ed016a8f08980ce6e102a5634e18b72d7284758d8c2b
theorem b1600:Impossible (0x1020010900200000000000000000000000,0x4bf6a240000000000000000000000000):=k 9 7 15 0x3d5c84c1e39ef4c7749d58fd6e86f0e16d619d4d7d97a73a1247960b921260d1a80b51ba54b059382ad6d79910c181a74e442f0bc6a6c0ca8b84f9315eb01b44093aa2f27ea74f58d7695afab
theorem b1601:Impossible (0x20010900200000000000000000000000,0x104bf6a240000000000000000000000000):=k 9 7 12 0x197a88326ab840fc135a648517197ad499244d51eebcc07abd4a4e72065ea92a9664e103d6f1ef643212813771a70b404dd2e9518aaf72dbe58167cc334443546697043c1f2d9008734a867b51a879b64c9a9663
theorem b1602:Impossible (0x204010900200000000000000000000000,0x6bf6a240000000000000000000000000):=k 9 6 9 0xf5847bfaf8c3264318002d532433c86434cf9be88c88a4380f3f59be88c8c5ca4c806a3
theorem b1603:Impossible (0x4010900200000000000000000000000,0x26bf6a240000000000000000000000000):=k 9 6 12 0x5254ea497c1f2994b0e6a53e5bad8cc8cc9e53b6289527b24e6e8b8cfaf8c08d4f4f16b0db268e0aea336ded6c53b5b05c8d47294ad2e04f0d4a5faaada8ff0b628c8663
theorem b1604:Impossible (0x10010900200000000000000000000000,0x6ff6a240000000000000000000000000):=k 9 6 9 0xcac79cd497203c00f38cf03e0edbac76c170a01eba1a6d056aed4a9bcc5b3bd60a67d145b0d2b64de77bbd016c9018d3
theorem b1605:Impossible (0x40000010900200000000000000000000000,0x7ff6a240000000000000000000000000):=k 9 6 13 0x459be96cde1ccc979a5e56a74c3b48b730d5ba40f7a70d86a5192d8b4b510b056ac870a14014b
theorem b1606:Impossible (0x10900200000000000000000000000,0x4007ff6a240000000000000000000000000):=k 9 6 10 0xed520546e93ee0148c7899da5ce1238db05da9d767ab2114c1421dad5f051f2428c625400d4ba18a726c3bcd4a80177903d48f9b24cbca54f94a8ccb8db43018d3
theorem b1607:Impossible (0xc0000900200000000000000000000000,0xbf7a240000000000000000000000000):=k 9 5 7 0x9b5873742d59ca8126eb5598f16a32f9234c4816a0b2a515d458c2b
theorem b1608:Impossible (0x200080000900200000000000000000000000,0x4bf7a240000000000000000000000000):=k 9 6 12 0x41aeb50b83299a8d6efd350983259bacd453c233c3e1a80ac10952135fd6e9020532f024d96b9ee5a808c9caa926b91a4d9bfd6c615ca4148f62694996d23996e906603
theorem b1609:Impossible (0x80000900200000000000000000000000,0x20004bf7a240000000000000000000000000):=k 9 6 11 0x195f6a9394ca7cb5cb8963503341a0c93ce629bd35c99018a5fa90cc7ebe4e981f254b067a90d2bc4019792e6cb94f901749000cf194809a42e520268cb218d3
theorem b1610:Impossible (0x2400000900200000000000000000000000,0x8bf7a240000000000000000000000000):=k 9 6 9 0xb76994c7cb5e99922819e646128d499e4cbf48d76531ba5460cdd2eaf5fd4afb14db21c669b0178951a6d1efbc6a06743
theorem b1611:Impossible (0x2000000900a00000000000000000000000,0x48bf7a240000000000000000000000000):=k 9 6 11 0x10a7344767ced13d9f85aad8f12b4b2f5b1d51d30c0f05b10d67cb965964976aa344a225a70aa4a164d94185502464aa5b8cf6b9d693964935472aa5c205e67d314c8942540e6b
theorem b1612:Impossible (0x2000000900210000000000000000000000,0x48bf7a240800000000000000000000000):=k 9 6 11 0x14c8daa396732e4c79b043f1749e4c12fccd0d4963157dbb4a790a1fa549fd7eaa7d521ba7c9294b551e01663f5512aaa945cfd5467c21aaa529700cb
theorem b1613:Impossible (0x2000000900200000080000000000000000,0x48bf7a240810000000000000000000000):=k 9 5 8 0x18903da8819e1fac52476a32ebfb6fb09c3d4c763
theorem b1614:Impossible (0x2000000900200004000000000000000000,0x48bf7a240810000080000000000000000):=k 9 6 10 0x55d35ccb265d21fd6b9f1e257aed9061ab552bcb8a0c10e171a176a297189d1527994ae556a450c52ab6454a4a24640c76314c06bccb
theorem b1615:Impossible (0x2000000900200000000000000000000000,0x48bf7a240810004080000000000000000):=k 9 4 5 0x520c502933816aad7815f3
theorem b1616:Impossible (0x600000900200000000000000000000000,0x208bf7a240000000000000000000000000):=k 9 6 8 0xf52bcb87c05bea64e334da8605b6594872054cb7a7ea4741b2259a8c540f0da55a83e1a409a9833
theorem b1617:Impossible (0x210000900200000000000000000000000,0x248bf7a240000000000000000000000000):=k 9 5 7 0x554fd70b9e682b65319e419491cd1605c8c9335192e60443
theorem b1618:Impossible (0x200000d00200000000000000000000000,0x249bf7a240000000000000000000000000):=k 9 6 8 0x32241531b6673ff585367ef0a2e70a15a3c6178517890f2de7358b502b4dbfb42f3045f91032723
theorem b1619:Impossible (0x200000900200000000000000000000000,0x249bf7a640000000000000000000000000):=k 9 6 9 0x1391065ab239c88facc6ac9fe9734c3e49c818fd4c68e59aed54cd013908f802f2186f93e64b2289e9194cfd6432e6e3
theorem b1620:Impossible (0x20000900280000000000000000000000,0x228bf7a240000000000000000000000000):=k 9 5 9 0x7afa916eb488c80452118a5d56b4ae9716c8a2c2624a34ca814ad533b9d2cd5d3d1663
theorem b1621:Impossible (0x20000900200000000000000000000000,0x228bf7a240080000000000000000000000):=k 9 6 10 0x8c29e5294b14d316b016301a74d7c2817a334b530da381723a59a2d14febc4814314a5621f3a106a5296639667952a38a4c6794ae1628c4a5193268c46e3
theorem b1622:Impossible (0x2208000000900200000000000000000000000,0x22abf7a240000000000000000000000000):=k 9 5 8 0x13681ed44236bd2730f2d9a65ab81f3441aab76e996453
theorem b1623:Impossible (0x2008000000d00200000000000000000000000,0x2022abf7a240000000000000000000000000):=k 9 6 8 0x2523c8cca7c9d939db14de116eb65a544d4ed6b1eb3a007992687e324d1789a21aab0b3964aa58b4ae7e3cb
theorem b1624:Impossible (0x2008000000900200000000000000000000000,0x2022abf7a640000000000000000000000000):=k 9 6 10 0x3196ee233e086d58cb7adb8d32d9a510da8ab4dbe56b5e83cc57c9a8d4258a5aa876334cd352a7181b8d875bd839f3
theorem b1625:Impossible (0x200008000000900200000000000000000000000,0x20022abf7a240000000000000000000000000):=k 9 5 8 0x6cd6774759d5ad95cf2cb0b7b674764d95ab4e69b1a3bcc68b9a966e14b
theorem b1626:Impossible (0x8000000900200000000000000000000000,0x2020022abf7a240000000000000000000000000):=k 9 7 10 0x118dab40345935a3290e520c42296d9965820eab4b232d2180e560bcabd311a37541bc259a53852ca9ce6cbad2c10ada4796013ada474506ef3b64b352eb6d839a05cd56d6ae06b71d6d464272cf0b46a3
theorem b1627:Impossible (0x900200000000000000000000000,0xa2abf7a240000000000000000000000000):=k 9 6 9 0x9472a5c0655dd4c9d681057a75a528a6091e58a3151503c55c77ce93e4e96a714db2458e4bb9f149824a8294723
theorem b1628:Impossible (0x80010128200000000000000000000000,0xaa2aa40000000000000000000000000):=k 9 6 11 0x554164bcf2c019f2119657874c16c2a803f970be788fc62b4079d0b9516e85ea94c5cc6c3
theorem b1629:Impossible (0x20080010108280000000000000000000000,0xaa2aa60000000000000000000000000):=k 9 5 7 0x25205296a66b52f1a190c1960ae5c0915098b99623
theorem b1630:Impossible (0x20080010108200000000000000000000000,0xaa2aa60080000000000000000000000):=k 9 6 9 0x10a272da600b522da088f59ca46807fa9974a63b5b97c1da03fdacc9188ee98ade6f204f2a071a688118dcb35aca15c53282b9047ccf12236292b0182942cdd6e1d08c6a3
theorem b1631:Impossible (0x800080010108200000000000000000000000,0x2000aa2aa60000000000000000000000000):=k 9 6 9 0x17b46f829e6a8773aebfa1504a30bd1a8a03bdba58515d825a04cbbcd57c67c0ae29a349f2258d21a6636ebeb1121aab968856cbd911e168e9723
theorem b1632:Impossible (0x80010108a00000000000000000000000,0x82000aa2aa60000000000000000000000000):=k 9 6 8 0x594a7a54b7db8505e2e11534518e5ea69d68a17232c883bf11077b9315a85a93ac5036a1003af0b06a3
theorem b1633:Impossible (0x80010108200800000000000000000000,0x82000aa2aa60800000000000000000000000):=k 9 4 6 0xedbc8052ef68011fa8165b5c885ac93a53
theorem b1634:Impossible (0x80010108220000000000000000000000,0x82000aa2aa60800800000000000000000000):=k 9 5 8 0x6362f2db67a1157e5538d3d980c153a506ba1290b3eca81af53541d68523
theorem b1635:Impossible (0x80010108200000000000000000000000,0x82000aa2aa60820800000000000000000000):=k 9 6 9 0x1aac7862f6510638662b58e749b40805968d9216dcc528dd0f60e315a4cca2080d325a4742dca466b616299d428d32dae52351b1431b499988523d53afb234f09873
theorem b1636:Impossible (0x40080010120200000000000000000000000,0xaa2aa48000000000000000000000000):=k 9 6 12 0x2c5164c45693077972fb4d21126876c5172d2e5c59a16bc3a61b44906952db2d785b5e8c7696e00c33bc16605f6669e90f6ac06dac9c686af5c57eaf463fca16c3
theorem b1637:Impossible (0x1080010120200000000000000000000000,0x4000aa2aa48000000000000000000000000):=k 9 4 7 0x15902e5a2009878990b4d5f500
theorem b1638:Impossible (0xc0010120200000000000000000000000,0x4100aa2aa48000000000000000000000000):=k 9 6 9 0x52d5697e52bbd49d0b2daf5297a5185eabd73248e2b5ccd217508df2f180fd5e8c6737f324deffcf948c14e9028c482b
theorem b1639:Impossible (0x80010120200000000000000000000000,0x4104aa2aa48000000000000000000000000):=k 9 6 7 0x72ad72c56840b4c8042cf1a8d8e97519301fa70001af883d5b57a74f61c8dd3d40183d663
theorem b1640:Impossible (0x280010180200000000000000000000000,0xaa2aa68000000000000000000000000):=k 9 5 8 0x3d208b3b5aa4a0b33454432a64a3407c6d9388d154643862950fb58b90deb
theorem b1641:Impossible (0x8080010180200000000000000000000000,0x20aa2aa68000000000000000000000000):=k 9 5 11 0x210da15544299957fa501b5335440543995351aa02bfa8a6a36462aa1eb
theorem b1642:Impossible (0xc0010180200000000000000000000000,0x820aa2aa68000000000000000000000000):=k 9 6 10 0xa7405e8b55ac0bf878a1780c2e570ecc121fe956b0870e474963e0b7db85c751a4d4ceb320a1eb
theorem b1643:Impossible (0x80010180200000000000000000000000,0x824aa2aa68000000000000000000000000):=k 9 7 13 0x3b54810a53f4707a453659ccf491ca60b49ac7a9ef47ad46a2f0de947abc2d5e9a901faf14e25e99976aa752466bb46f32ebd76f9fe302f566befd5e08cd86cb27fa3e7431545e381e424704a077a8423a87ad2b
theorem b1644:Impossible (0x80010100200000000000000000000000,0xaa2aae8000000000000000000000000):=k 9 4 4 0x14df4d0c1515c981233
theorem b1645:Impossible (0xa0040102200000000000000000000000,0xaa3aa40000000000000000000000000):=k 9 6 10 0x1236d58b22648168ed48fd5d1a0cd48fd025a6d0e18da8da6d7663586db24a01756d78a546b5d81cd03276bbb1b9bcd12e5474190e6812b0da0cc1d2fb43e59fe26b94498d643
theorem b1646:Impossible (0x800080040102200000000000000000000000,0x2aa3aa40000000000000000000000000):=k 9 6 9 0x199d23521d2aadd2fc6c9f1a7ad3b48d62a49d3fcbfced43349a554b486dccb6a87a4ac36e929c68f435c574aec0e11f68543b8d723
theorem b1647:Impossible (0x20080040102200000000000000000000000,0x80002aa3aa40000000000000000000000000):=k 9 6 9 0x1b46fd212e272e9e35b4252586deadbc69173d4696033daa57f939747262cd5c38d0e0d7b523
theorem b1648:Impossible (0x80040102200800000000000000000000,0x82002aa3aa40000000000000000000000000):=k 9 5 7 0x3dbc9c18d0c68d762d4698dc198d1a66344b8acc68d04a4b2daa111aea452122a603
theorem b1649:Impossible (0x800000080040102200000000000000000000000,0x82002aa3aa40000800000000000000000000):=k 9 6 12 0x29c024998ac1203921cd9e29f28948c13678a9282c129ad5e69e2c634c56a91c091648634c4d162f922da2a55d4b01873
theorem b1650:Impossible (0x80040102200000000000000000000000,0x80082002aa3aa40000800000000000000000000):=k 9 6 10 0x5b62f9284e9c097a90c12c1a835bac504d0123462340f14458262f9124006b2c830680f14432acb68de2a3403158ae4839953
theorem b1651:Impossible (0x20080040180200000000000000000000000,0xaa3aa42000000000000000000000000):=k 9 5 8 0x84a2074ced48c2b5980d1ad189423169cf4682e1316f9829cff24c9c8c040f3234a3
theorem b1652:Impossible (0x280040180200000000000000000000000,0x2000aa3aa42000000000000000000000000):=k 9 5 7 0x320068d113130412bd3955e178903f0cd691fa0691f3f5b8edf3cabaac2b
theorem b1653:Impossible (0x200080040180200000000000000000000000,0x2020aa3aa42000000000000000000000000):=k 9 5 7 0x1ea53d3af14a9e28d70e16856fb4ea4073b5aa6d62a140f0b
theorem b1654:Impossible (0x2080040180200000000000000000000000,0x22020aa3aa42000000000000000000000000):=k 9 6 12 0x57529d90f61300a773c2ac26bad1291c97f61e6b245d515379a4fab6fb08bba5f1084912ea98b627eb84e0135098b0e70925aaf0b
theorem b1655:Impossible (0x2000880040180200000000000000000000000,0x22220aa3aa42000000000000000000000000):=k 9 6 11 0x2ca13b705ca725c3367b0426270e1d08ab35aa35d99d78d975309ad5b7bbaac158b8974a7424593aaaf0b
theorem b1656:Impossible (0x2000080040180200000000000000000000000,0x222a0aa3aa42000000000000000000000000):=k 9 6 13 0x76dd10b6fd08a2b6cb4223d64fbe91088f75c3986dc3a1156c5a0d23a0d238732a2a6a3406e309f3b16975c39a3fc75a22e9e53e1d4d0523c68ab35bec22d6615b26af1fc392af0b
theorem b1657:Impossible (0x20000080040180220000000000000000000000,0x222220aa3aa42000000000000000000000000):=k 9 4 5 0x246d56d0257916b9d262d562503
theorem b1658:Impossible (0x20000080040180200000000000000000000000,0x222220aa3aa42020000000000000000000000):=k 9 7 11 0x32a96971c9034dd50a8976fdbe0a509be529fb5e9eede60114b22ee7609a480b7ddf094280116c5e99ba80d0ac394a1358f0e653b3db81084854d3fa412b1b138a6ea2a342a69b760955313074bd51562b241cc28eb
theorem b1659:Impossible (0x80040180200000000000000000000000,0x2222220aa3aa42000000000000000000000000):=k 9 6 14 0x57442d92fa0ab0e31f234889fac5e80af36825098bc2f46f3000227216492f7bb6b08c9fed0189f2c85912b09af4e93290027b2313d1c0e9733541cf0926d5e03759857c3
theorem b1660:Impossible (0x80040108280000000000000000000000,0xaa3aac2000000000000000000000000):=k 9 6 11 0x52d05b27669cf51add67874a209d71589c534542d24f015d9c8e06fb64653860b2709a00191ed34af51ac399ad8a06de3a148feb
theorem b1661:Impossible (0x80040108202000000000000000000000,0xaa3aac2080000000000000000000000):=k 9 5 10 0x1693db23466894c1548ea0ec43dbf5e95960aa507fad2eadf6b124273
theorem b1662:Impossible (0x80040108210000000000000000000000,0xaa3aac2082000000000000000000000):=k 9 6 11 0x358b83859d625466b406f9c2b8a67344fe00ef5dada4290b0806bb30b86232249b55e391c132a5115888206a3eb
theorem b1663:Impossible (0x80040118200000000000000000000000,0xaa3aac2092000000000000000000000):=k 9 6 10 0x5a70b13e902080e64db3534dd8d6386df02106e4c36887a8252d26f9d26893c1bed7ad6257b1be1c9da589a5cd6893b2d0b
theorem b1664:Impossible (0x80040108200000000000000000000000,0xaa3aad2092000000000000000000000):=k 9 5 11 0x1b0dcefc51ad0697ed91f4c3f5fa61a424fe6f578a0792b5faecb2cb975262438759d3
theorem b1665:Impossible (0x80040100200000000000000000000000,0xaa3aaca000000000000000000000000):=k 9 6 10 0x358bf17dbe4e6b3ab0391a2bf1727156146f98ab094f143cf6a0d73e2c60cc36dd74522b278e1c36455f27abd4aa0e68be33ac0b
theorem b1666:Impossible (0x280400120a00000000000000000000000,0xaa7aa40000000000000000000000000):=k 9 5 9 0x226b1f490a72b5c484c170c9c1845d960a0ac1b9ad033c60364e8c1256b535b8
theorem b1667:Impossible (0x280400120200000000000000000000000,0xaa7aa40800000000000000000000000):=k 9 6 11 0x272941b48fa52a22ab6a35e8c9c4c3224424bf098b8ad1d3c32c0a9c6d6978db285c8c36f8527ab70462a95e20cc07d902ea0c80213ac0220f4c368969107ae4b
theorem b1668:Impossible (0x200c0400120200000000000000000000000,0x20aa7aa40000000000000000000000000):=k 9 6 11 0xfce24b7eb443e91092ef69ae9373d27e70bf1ba7c21c39a56358715ba740650097a409504342d46992112d26e78a03a42c2b
theorem b1669:Impossible (0x20000c0400120200000000000000000000000,0x2020aa7aa40000000000000000000000000):=k 9 6 9 0x2640065d6b71082b01038da448aa4ce6de9c6d2be36d56e5201b9e1212f059c2245e2169253
theorem b1670:Impossible (0xc0400120200000000000000000000000,0x202020aa7aa40000000000000000000000000):=k 9 6 9 0xf2a208d254c14a05024c690f682a79d331cc0d054823ca8d8982792aea24b84e88085c304159d60997d00e82a7040a8f0b
theorem b1671:Impossible (0x20081400120200000000000000000000000,0x24aa7aa40000000000000000000000000):=k 9 5 9 0x49fca0f1b252f02123d059fab31c9b8979920b01ba41cce6e52e6a17f443
theorem b1672:Impossible (0x81400120200000000000000000000000,0x2024aa7aa40000000000000000000000000):=k 9 7 12 0x294285bfd2882a52a6bb54410710690f6989a8d0da47d251fe76884f32491f6989d33a5da16e792a72982fe97691e028cebe4a832e030b95c9b57e940da72f57b9bcef37cf322dcc98288df18700723
theorem b1673:Impossible (0x40080400120a00000000000000000000000,0x24ba7aa40000000000000000000000000):=k 9 5 7 0x1eb535eb0ee735ef91b42cf17eaf34d9ca4645c8d6656d22f6a0b
theorem b1674:Impossible (0x40480400120200000000000000000000000,0x24ba7aa40800000000000000000000000):=k 9 5 6 0x7243170a06c92acdc220b3e9a6ba42cc3841eb
theorem b1675:Impossible (0x40080400120200000000000000000000000,0x64ba7aa40800000000000000000000000):=k 9 6 11 0x1295e6d611ad77049040757cd324440c9e6486264556d5a26b3583c5841ebfac55c3dfab48a0ad243fac36c8c168b342eb6a6589ca60f1648c338582d21041c7ae2b
theorem b1676:Impossible (0x80400120200000000000000000000000,0x4024ba7aa40000000000000000000000000):=k 9 6 10 0x2ed0127c2e485fc9fadd6c148c59799380d7683742312f3f5fce981b5084b48141bbb1072322d49c283ef00396c8b36c80cd74a46a4c36f8038e7eb066a3
theorem b1677:Impossible (0xa0400108200000000000000000000000,0xaa7aa60000000000000000000000000):=k 9 5 9 0x18b60fd4412f31eb2c51dad30644ac19adb3c3294cb337f940c32a781d5a93
theorem b1678:Impossible (0x880400108200000000000000000000000,0x2aa7aa60000000000000000000000000):=k 9 6 8 0xb9ee4e6bcd8001495f2693332927588d7315c58b962fa523e4e291694b98a615a93e4c852f893ae4b
theorem b1679:Impossible (0x80400108a00000000000000000000000,0x82aa7aa60000000000000000000000000):=k 9 5 8 0xf68d315e9f2b1ccbc9250170a53c4c2779cd527238211af5db9d9d61531a623
theorem b1680:Impossible (0x80400108220000000000000000000000,0x82aa7aa60800000000000000000000000):=k 9 5 8 0x14f5c9419cb2941115d4d3a15a74a3167abaa64d2b54460392
theorem b1681:Impossible (0x80400108200000000000000000000000,0x82aa7aa60820000000000000000000000):=k 9 6 11 0xf68b76a0844a77ea35f59f2a9040d0c10e1468e5a809baae3155035c8ecd675990c51a2914784c39eab372c9f128a4f0766b77a953c1d93e75996584a634f4b
theorem b1682:Impossible (0x880400102200000000000000000000000,0xaa7aa68000000000000000000000000):=k 9 6 12 0xe5039a9520a40321460c53526392a7e40895d0ff1238afdadca4c03ecbd2816623d5ddadc8a6077241af5a56fb5a8b8eb54e031512d27ae4b
theorem b1683:Impossible (0x80400102200800000000000000000000,0x80aa7aa68000000000000000000000000):=k 9 6 9 0x4a98108358a0be5e5c26a3d542faa837acf6c902a91a846a0a9ca5c849391ca132ae0394ca5ebb900c48c5836129a30ae5a820f58d3
theorem b1684:Impossible (0x20080400102200000000000000000000000,0x80aa7aa68000800000000000000000000):=k 9 6 11 0x4a8335bb121cf6a57067adcd7631309a0118d6bb648ef9a0646b40edd175bbb2481cc36a0ca68b25f36a1362643
theorem b1685:Impossible (0xa0400102200000000000000000000000,0x2080aa7aa68000800000000000000000000):=k 9 5 7 0x12aa215caa9ca9862f541ba1c8b31a35c2c90e5425643
theorem b1686:Impossible (0x80400102200000000000000000000000,0x2082aa7aa68000800000000000000000000):=k 9 6 10 0x48dd6e194a1f06b8d6421418e1011e7b669d2c3420528249a0e68a1ec269898d7aa07161821953852a4809b0598d9af501ce6c634e7281c0d4a830861cc564f52364c6c4d8b
theorem b1687:Impossible (0x280400180200000000000000000000000,0xaa7aa6a000000000000000000000000):=k 9 5 6 0x4a88e0370b1c8edf2c40568a8857610deb
theorem b1688:Impossible (0x200080400180200000000000000000000000,0x20aa7aa6a000000000000000000000000):=k 9 5 10 0x9991b1b5b964d190fac7234779537db220679c2d46a108f0069eb
theorem b1689:Impossible (0x20080400180200000000000000000000000,0x20020aa7aa6a000000000000000000000000):=k 9 5 9 0xfb5068111de8958ed05a24f2027a10cc75b6e6fb3d18423c489fd6e125703
theorem b1690:Impossible (0x20000080400180200000000000000000000000,0x22020aa7aa6a000000000000000000000000):=k 9 4 7 0x1cce6807992cd6c5308a7f894e66b48663
theorem b1691:Impossible (0x80400180200000000000000000000000,0x2022020aa7aa6a000000000000000000000000):=k 9 6 10 0x992bc383b4f9a02bd5a84c2699c2f1297bd0e681d10af470385082fc24c85f843fb1db2420abd636d6a1205527250391be64f3cc57bee00292b9ca51f690cc9bed2398feb
theorem b1692:Impossible (0x80400100200000000000000000000000,0xaa7aaea000000000000000000000000):=k 9 5 9 0x132f40dd298b1481d4d23d7305648af032c8e4eb02d2b4da0dc0a4bb4837b4e15539663
theorem b1693:Impossible (0x84001100210000000000000000000000,0xae7aa40000000000000000000000000):=k 9 6 10 0x1282647cc720349a4d6e2d48f1812c69f00894df6c832e45e77db2c907cc0903b1b2bbcf132026a305d2090e6f33c623
theorem b1694:Impossible (0x84001102200000000000000000000000,0xae7aa40010000000000000000000000):=k 9 6 9 0x5cead962116b85c5a15f201b93e5a0be404c14b9ae407a4e36881260fd4853be5f680de8490311e3
theorem b1695:Impossible (0x84001100200000000000000000000000,0xae7aa42010000000000000000000000):=k 9 6 10 0x665580d579c1d2f232d73b590f33632ca1fc92167f25387590b01a4c11024dd50bc664e3
theorem b1696:Impossible (0x80101100240000000000000000000000,0xee7aa40000000000000000000000000):=k 9 2 2 0xcab7
theorem b1697:Impossible (0x80101100200000000000000000000000,0xee7aa40040000000000000000000000):=k 9 7 10 0xa352c459bdc6090e104160172fa5b575ddd2ed9b14dbbcc922c0bccd071c6036add411add76b5622b8c4624ed2379802f0af47cdd44629b211fd222c68b5535ed7f5d5be7abe817be010da9546f8635eaa2cde6e945de779a6d80c422fe6c604e59b53
theorem b1698:Impossible (0x80001100200000000000000000000000,0xef7aa40000000000000000000000000):=k 9 6 9 0x2cd3cab2cb3cb9c499e5058b480219967920d5e32dda80f076a6eb5b2030600b1ce24da8d42334a5e20b6f1ed76b02761abab
theorem b1699:Impossible (0xc0100102200000000000000000000000,0xae7ba40000000000000000000000000):=k 9 6 10 0x11514398e4abac877c27790115c32487188379ad219a646d6e1eba543f322480aac7144929c5435f2b5187c8bd5c6c4e060bcc7cb50b32cb5f25bed1a00e2b4b
theorem b1700:Impossible (0x81100102200000000000000000000000,0x4ae7ba40000000000000000000000000):=k 9 5 8 0x6db3fc9f25db69e78160b7c9a9966f21c42dab5503c144809c26000fab
theorem b1701:Impossible (0x80100102200000000000000000000000,0x4be7ba40000000000000000000000000):=k 9 6 11 0x38193ca64f6b6500bddd4c9f93240e0cc69bed02ef902c53bc6a68b67a541a1072f2034b7db036ad76828136a013ed63f4807d5de5af023e743
theorem b1702:Impossible (0xc0100180200000000000000000000000,0xae7ba42000000000000000000000000):=k 9 6 12 0x86cbf51a0ef9e18658eace4f0962e1b5592382e9247d506b6a028cd685566f71ad927038a70c9e93059e629a8c2cd6fb745a670a8daf09eb
theorem b1703:Impossible (0x81100180200000000000000000000000,0x4ae7ba42000000000000000000000000):=k 9 5 7 0x368170025c9249da79605f261459e0619ad13cf367e17634390485be7030dab
theorem b1704:Impossible (0x80100180200000000000000000000000,0x4be7ba42000000000000000000000000):=k 9 6 11 0x32d27eae8a362984f453ba4e13d2731cab364af7f20610cc6f9ebda8028d668b76381fbb4494b81f2140beae16943835e4db23d10b6ac15af51bf4a2470eac0743
theorem b1705:Impossible (0xc0100108200000000000000000000000,0xae7bac2000000000000000000000000):=k 9 6 11 0x84d234b3647844a0116a9bd60c0fd787358656acaa3f24a043455a7bed646691a7f9de7630da82c9cbfe4cb01a2b749b0e2b
theorem b1706:Impossible (0x80100108200040000000000000000000,0x4ae7bac2000000000000000000000000):=k 9 5 7 0x1a07c500d03c59f962d520b0d4c06b2810f915873
theorem b1707:Impossible (0x80100108200000000000000000000000,0x4ae7bac2000040000000000000000000):=k 9 7 12 0x2ab2e262f059acbb1961368353de759054af327d36c0b9ada779a00782df292b55650c07aa60c983d2613653bc56ea5c00b09a64c1aab530265b4b207993b5f29a03e867ced5e86b8a5550b550e707a1a643051a58e6bab
theorem b1708:Impossible (0x80100120280000000000000000000000,0xae7baca000000000000000000000000):=k 9 6 10 0x2e40b01f0cf008346bbd20d9199e6324812069469382ed36ae4bf4aad6ae875900b46782b5623
theorem b1709:Impossible (0x80100120200800000000000000000000,0xae7baca080000000000000000000000):=k 9 5 11 0x49458680b3034ca8ef364b1069b255a073f1b8c5a4f31cc148aadabb482d91c9f400b
theorem b1710:Impossible (0x80100120200000000000000000000000,0xae7baca080800000000000000000000):=k 9 6 10 0x6a2730ca2434f167269ba9b289789ea20c298b2da74ca15896ad0f511a0f5996dc2f506617533ac50ac4954449d1c2d064592b2b0e192f12d7cd50c92c30a16ae29008eab
theorem b1711:Impossible (0x80100100200000000000000000000000,0xae7baea000000000000000000000000):=k 9 3 5 0x756aeaa059900
theorem b1712:Impossible (0x80000102200000000000000000000000,0xaf7ba40000000000000000000000000):=k 9 6 11 0x2646b68ab8250024bb6090196d0e609626c5967cbab54060972e077b5cbeb4da74d48735a25bd6797a9a43833cbd09795f4b
theorem b1713:Impossible (0x80000180200000000000000000000000,0xaf7ba42000000000000000000000000):=k 9 6 9 0x89abc062cdaee24d143ba8d8025d898978ed0cb8559f85d29978b4b4c2f2b9de4c986daef0c1278b14b51a755b0f120370fe1e255986d03d70495475e244b51a0378634fcb
theorem b1714:Impossible (0x80000108200000000000000000000000,0xaf7bac2000000000000000000000000):=k 9 7 14 0x9583bd0ed2a417d2394d2373e9eb39bf52301b67e16acf13758068d7f3b1e92f80ee35a523c27cc53a8dbed02fd5e287c324ca442edc2027e5e0c93640358b873cb2ce1675de46f34f5f85e55cf58f9f3ea37d97ae2ca18d3
theorem b1715:Impossible (0x80000120200000080000000000000000,0xaf7baca000000000000000000000000):=k 9 6 10 0x1a52946fd4f3bcc1153e989aed76f0c3ad76ced4a2cd8adf35a0725786f5b2696d9785de56f42610d3
theorem b1716:Impossible (0x80000120200000000000000000000000,0xaf7baca000000080000000000000000):=k 9 7 12 0x1ae10d036a095870b853989614c5824193bd20f59b258091882782500570385b4dd1de2541377ca707ac3681c480b729c8cb395c0617a5e35cd24025297a01e5c0d0ef2b5dd79f574b74978241c12643
theorem b1717:Impossible (0x80000100200000000000000000000000,0xaf7baea000000000000000000000000):=k 9 4 6 0x6246905e60f543475e0
theorem b1718:Impossible (0x8020010100a00000000000000000000000,0x8aa2aa40000000000000000000000000):=k 9 5 7 0x6d73e08d9b13cd162980db0f5a650f05628b
theorem b1719:Impossible (0x1020010100a00000000000000000000000,0x808aa2aa40000000000000000000000000):=k 9 6 9 0x2d413ec73eab75aa254271f0aa7ebc735aa72c6b31a2294ebaa59b4b55b97049b54e5c3e0148d36ad58c8b
theorem b1720:Impossible (0x20050100a00000000000000000000000,0x908aa2aa40000000000000000000000000):=k 9 5 7 0x1aacb2722c7283c4d121dcb65a2b182d12a40a466aadc0a8a19b2d47ceb210d7a3
theorem b1721:Impossible (0x20010100a00000000000000000000000,0x908aa6aa40000000000000000000000000):=k 9 7 12 0x466c8a7f5ad9b174d40a608e9ea428aa723640d7c35ca01aa222f193e761d54624e5ead8b4e1396235bbe1417e9fe0f049448c8bc4e28d7e9be7ebfcd150879cedc3e36c8d4625a3
theorem b1722:Impossible (0x20440100a00000000000000000000000,0x8aa3aa40000000000000000000000000):=k 9 5 9 0x32d52736323f268d09d582340b11a0cf47eaeb5404c06c9c8b1281acd7aabc33e444c49cb
theorem b1723:Impossible (0x20040500a00000000000000000000000,0x8ae3aa40000000000000000000000000):=k 9 6 10 0x91bb972ec3ab93d68b44793bc788bc3418e4efb1913451230410f8b1d56c3506d7093873451ae6b4444ed4681cc36bd7a3
theorem b1724:Impossible (0x20040100a00000000000000000000000,0x8ae3ae40000000000000000000000000):=k 9 6 10 0x14a9431a0cb18e40e8731aa08fccf0e4760135527010359b57be606e5eac9c12ade19ae55ba560340be01281e8e2b
theorem b1725:Impossible (0x20100120a00000000000000000000000,0x8aa7aa40000000000000000000000000):=k 9 4 5 0x1ca0357845f240f714312
theorem b1726:Impossible (0x20100100a00000000100000000000000,0x8aa7aa60000000000000000000000000):=k 9 6 10 0x18b6006c1e47eb075230e3b582d96469d35a29ae5c11160b438c76a42c901604c06d803d95c74312
theorem b1727:Impossible (0x20100100a00000000000000000000000,0x8aa7aa60000000000100000000000000):=k 9 7 13 0x56d4396d424091d6409cb1cc082f96c7cae3e4f24c7c983f072310b558134408e7b80e7081f43e489653595cbacee4e9815091b2c1645d26e16afd5be4756006b2f0e46e307d99007b2b8e86190293eadf241b9116255bb
theorem b1728:Impossible (0x20400100a08000000000000000000000,0x8ab7aa40000000000000000000000000):=k 9 5 7 0x625cf46478982eaf0dad4d39126d819d7c906e47e88163
theorem b1729:Impossible (0x24400100a00000000000000000000000,0x8ab7aa40008000000000000000000000):=k 9 5 8 0x1cbd6801b0793ee479a31a6997dbe40360b819e48b4ad324464ed362987971e814c1663
theorem b1730:Impossible (0x20400100a00020000000000000000000,0x8eb7aa40008000000000000000000000):=k 9 5 8 0x9a34abc69cf2db8a34026ca25db9bd68cd418e00bbd18d86d50ad06e83953ac8b
theorem b1731:Impossible (0x20400100b00000000000000000000000,0x8eb7aa40008020000000000000000000):=k 9 7 12 0x2a41804d92dda2da4195c41d100d63d108ed325ab39501ae798d02352d174ba2f8c49e53562894980d9af2a24c915558c69c354e7a295ebdcc090379a9788d1ce54bc2958822ceb
theorem b1732:Impossible (0x20400100a00000000000000000000000,0x8eb7aa40108020000000000000000000):=k 9 6 8 0x652642078d381ac14b84ebc59e31d59f64c5d069d48b54d84035a309aea235209a9405a666902b3aadeb
theorem b1733:Impossible (0x20000100a00000000000000000000000,0x8af7aa40000000000000000000000000):=k 9 6 11 0x49c51a68825e61c02f235ca0a33a37ac06b9ee0069d4170d8e87236041e737478395560e4ef910375019266ac2d6590608dcc11d4881b8cd325a93
theorem b1734:Impossible (0x2010010a200000000000000000000000,0x8aa2aa40800000000000000000000000):=k 9 7 13 0x72d4bd43cd0e11101e604a05b55449d946db5027e5816f9429af2c1da817b503812cb7ccd68ceb27344b911aea8938180ed44b9651981311ca6bba1ec16d5e66b7cb248ad2ae6b3a709424084a8325010e381b604bb13d70fab
theorem b1735:Impossible (0x20100188200000000000000000000000,0x8aa2aa42800000000000000000000000):=k 9 6 10 0xdda85c376a97031558700b9250a68430c1b28a7ab6143bfe9a54a441394e010437c880e28deb
theorem b1736:Impossible (0x20100108202000000000000000000000,0x8aa2aac2800000000000000000000000):=k 9 5 7 0x2d6afb51a0aa976a03a1be548e8016b06f900a4b4837848deb
theorem b1737:Impossible (0x20100108200000000000000000000000,0x8aa2aac2802000000000000000000000):=k 9 6 10 0x3e6851f0434bd7590074a66b3566813a0f453439be62f3a556ab54b4e460c28730706a50b05ed6298130686295ae3aa98e99daa03069e3a0314cdeb01a1c7ab4f0e4643
theorem b1738:Impossible (0x2004010a200000000000000000000000,0x8ab2aa40800000000000000000000000):=k 9 6 12 0xf344ba0b223817502a361a547b50645f2a90af41a3f52e1d341641ba749b028c0ba909a66102fd447d40973c22cd7d5644351c3
theorem b1739:Impossible (0x20040108200000000000000000000000,0x8ab2aa42800000000000000000000000):=k 9 6 12 0x3646109fa9d6e1e07ab0007ea2751010eb446ab8ad86e841bc34556b368e1c41817c94045c3874c06e0b1da9a9cde187359bc286a954e8e0b0643
theorem b1740:Impossible (0x2040010a200000000000000000000000,0x8ab6aa40800000000000000000000000):=k 9 7 11 0x12953faa54860f17402971a8d8f04af7013529420e060b7c31180d6aa9078c0ab459a67b50645a21932605210ecf2a55cf9586cb4440703cdb2a79a706a45198e5606347dd1738351ca817d50aa0c894a5a13
theorem b1741:Impossible (0x20400108300000000000000000000000,0x8ab6aa42800000000000000000000000):=k 9 5 10 0x30d563168c4d60ad791c2c170b644224a2d065b7009700e3
theorem b1742:Impossible (0x24400108200000000000000000000000,0x8ab6aa42900000000000000000000000):=k 9 5 8 0x190cc54168b8c9e5120cf3c9d145d8e5225e6952812fa54103f2c862960e3
theorem b1743:Impossible (0x20400108200000000000000000000000,0x8eb6aa42900000000000000000000000):=k 9 6 10 0x12963cd7469982903dd92a4c1d3c290c698aab315401cc8b4455b355af079926cee252434c907122ab0e0d36ce119c54c165838c39a960b559813
theorem b1744:Impossible (0x20001108200000000000000000000000,0x8af6aa40800000000000000000000000):=k 9 5 9 0xe6bd5040a954893550389d0b96762489222041f37a64b8016a59d845c783
theorem b1745:Impossible (0x21000108200000000000000000000000,0x8af6ba40800000000000000000000000):=k 9 6 12 0x6481796eab00438c956b24d5ebc4caf03834d5849abd783cc0bee57204d537df47833ce81ee343cf9f8396669f51276a628ba1da9775ab582e45aa1079a37ac0b
theorem b1746:Impossible (0x20000108280000000000000000000000,0x8bf6ba40800000000000000000000000):=k 9 6 10 0x16a0799a994394ed8944f59ad008be481eba2c1dab831221589e331a2eaba581a8346838f56c176245289e8c61ce335ca025c11399052012bae4ad0d0b452ad687d5cb3
theorem b1747:Impossible (0x20000108202000000000000000000000,0x8bf6ba40880000000000000000000000):=k 9 6 9 0xb97bea800900f4caad54b14b002301b44f00b7c01603152d6a8b84168f3cea8d2bcfab
theorem b1748:Impossible (0x2000010a200000000000000000000000,0x8bf6ba40882000000000000000000000):=k 9 6 11 0x2e5d4845120068f5e62b4423e28945893c68fc5c98a405011a17294a34970050c42341294beaeb2cb23a58be89a3e52e6a9aa5ac06d13c296c3
theorem b1749:Impossible (0x20000108200000000000000000000000,0x8bf6ba42882000000000000000000000):=k 9 6 9 0x186da9885d1d56995afeb4555c56089e152d530af54cf406d918176954ab286b5a0d540fe5023d5052ed359c1fad0c46ab44f01dc36bd6a3870f4206e3
theorem b1750:Impossible (0x1020010180280000000000000000000000,0x8aa2aa48800000000000000000000000):=k 9 4 7 0x8905a07829d6c1680dc9d59ad1bce908a8cb
theorem b1751:Impossible (0x800001020010180200000000000000000000000,0x8aa2aa48880000000000000000000000):=k 9 6 8 0x114a62d7af5c2b7ddf1cb65a4fb2408c94be0a3051e70522ad120b6af9aeaed369aafcbaa680b0501ab3
theorem b1752:Impossible (0x80000001020010180200000000000000000000000,0x80000008aa2aa48880000000000000000000000):=k 9 6 11 0x5ad52109429d6ba15e01fd4ca94d14a756b364b269b7e431ac31adf6b12885c607caadcb51a34e04a22936a32544cb6bc4529950ab
theorem b1753:Impossible (0x1020010180200000000000000000000000,0x8080000008aa2aa48880000000000000000000000):=k 9 6 10 0x83594a8f8e59887af56252140b73d95cf64b056755fb32db77996b3488ae34f66ca945e1921344cbebc4a70dd6a918c6b
theorem b1754:Impossible (0x28020010180200000000000000000000000,0x108aa2aa48800000000000000000000000):=k 9 5 9 0x6b10d5520bc66c86404e5a2a8d155992d72b68f35043
theorem b1755:Impossible (0x8020010180200000000000000000000000,0x2108aa2aa48800000000000000000000000):=k 9 7 11 0x1535a279ad0e72c72c522b97207ded26073ab35b65b961b48755fa5724009fed03dc90b90e6f33b262339bcc13e0c54cb9aca6a975e1b486ac327b9025a8f1c82329eab18f8301b3565d5e405a53
theorem b1756:Impossible (0x80220010180200000000000000000000000,0x908aa2aa48800000000000000000000000):=k 9 5 7 0x8a7437fd532ffc25d82cd068ea59e29172e12b0c09eb07af0cb0c4b
theorem b1757:Impossible (0x8000000220010180200000000000000000000000,0x8908aa2aa48800000000000000000000000):=k 9 4 7 0x5ea1ef69618a6aff2ef2017980d7bccb
theorem b1758:Impossible (0x80000000220010180200000000000000000000000,0x800008908aa2aa48800000000000000000000000):=k 9 6 10 0x2e580832defa91ac2e8b2cd1205cb88952e327ceab72c56e0106535d8f446f9f5580f544ebceca813af1870a832deb
theorem b1759:Impossible (0x220010180200000000000000000000000,0x8800008908aa2aa48800000000000000000000000):=k 9 6 11 0xb4991d75bd77c2f352cba6cae463b2d97d34abaaed2643af21486ba5053a6034abab02b4996436573d585557fab90d61903fab58350d92b3a80aabba74b57bb1e84887c3
theorem b1760:Impossible (0x80020010180200000000000000000000000,0x928aa2aa48800000000000000000000000):=k 9 5 8 0x84a832f8972d7244018adf765a43f9bd68a55fecb0cd468a879a812b490e6b
theorem b1761:Impossible (0x800020010180200000000000000000000000,0x8928aa2aa48800000000000000000000000):=k 9 6 8 0x5cd208ac44229dcd217cf16b9f350982fb26452f14683824ea4492603ba71b5b86452450cdd30cf5253b26a3
theorem b1762:Impossible (0x20010180200000000000000000000000,0x88928aa2aa48800000000000000000000000):=k 9 7 10 0x232a4c913c0e64e11e091002708644b9186d2663358586506a3d5d572709766a7d9c9355e8863cfd204c4a8c4ba9a352420a5b97ebd96252fb27cdf6df1eb75b741e2906d75af5ef1c92949b51d53
theorem b1763:Impossible (0x1020100180200000000000000000000000,0x8aa3aa48800000000000000000000000):=k 9 6 11 0x29c3997479e78166a1c150e216d5e2d2bd1f22075a10246b63e147ba90554b627aa400ea404f5f57d98274cd013e4a96c3
theorem b1764:Impossible (0x20020100180280000000000000000000000,0x108aa3aa48800000000000000000000000):=k 9 4 7 0x32700155380874e002a6e63
theorem b1765:Impossible (0x20020100180200000000000000000000000,0x108aa3aa48880000000000000000000000):=k 9 7 12 0x1d23dc0f83d6ef0d70855bc12a9e2e293342620aee494ee19a41792b362d2b35c56034acf9253b63dd5855384c51cb11c8d5abfcac2e3e6c013966364b53011ac1a75a2172cb34e7883c242316a3
theorem b1766:Impossible (0x20100182200000000000000000000000,0x2108aa3aa48800000000000000000000000):=k 9 6 9 0xa45864054ba8d16a9c2d4a8a20683504d78265f2d8b4ae33e7e0e4b5725fac13e5cb45b3f0d154623
theorem b1767:Impossible (0x24100180200000000000000000000000,0x2108aa3aa4a800000000000000000000000):=k 9 6 12 0x16a8480a47da05d6a474d9a61cf58231f020bdca94d31f020b84821a5708174a84a548e10588cd2cb4384009a90ac1663
theorem b1768:Impossible (0x400020100180200000000000000000000000,0x2108ea3aa4a800000000000000000000000):=k 9 7 14 0x10ab71e410075aa365612421455372c54281a2f0cc02b94bf54499d3c5eaf544f24d59ad5a1d30c4b35bd7891842d2a6023864b85b14e4906278463aad9693fab8dca70de24e1589873
theorem b1769:Impossible (0x20100180200000000000000000000000,0x42108ea3aa4a800000000000000000000000):=k 9 5 7 0x56171b94e1bc49c2b1375b0a74e16084669149d1b9a576a2c13b252b45b980c4b
theorem b1770:Impossible (0xa0020400180200000000000000000000000,0x8ab3aa48800000000000000000000000):=k 9 4 5 0x65be4406bbad151e6e423
theorem b1771:Impossible (0x20020400180200000000000000000000000,0x8008ab3aa48800000000000000000000000):=k 9 7 11 0x2154821cf3da21cfc9b0431d568b9e606b7565be434d96a56fb6c8e42365a63c5b60d75996d1ad4754c52cbd4a431a9a62011c1395c48bc508d59b28f733b967b45283c24228d8b45416d5154cb6a872f727c02b0a0c643
theorem b1772:Impossible (0x24400180200000000000000000000000,0x2008ab3aa48800000000000000000000000):=k 9 4 6 0xa8d7d1b54471532695b2a9466060348663
theorem b1773:Impossible (0x1400020400180200000000000000000000000,0x2008eb3aa48800000000000000000000000):=k 9 5 8 0x1bb4ebf0b64d320348f646312739b2d4994958616689f53439e8d2b
theorem b1774:Impossible (0x4000400020400180200000000000000000000000,0x102008eb3aa48800000000000000000000000):=k 9 3 6 0x16d04ab04b814960c
theorem b1775:Impossible (0x400020400180200000000000000000000000,0x400102008eb3aa48800000000000000000000000):=k 9 7 11 0x42c2a8e016d3022d6dd12f1061181fb305b14924511824c72cbe624e12549097c26408e56063465a40c755facb2ebc5196d330a586304cb146cab9f177b5ce5634f16df72487339b49ac988dcb
theorem b1776:Impossible (0x100000020400180200000000000000000000000,0x42008eb3aa48800000000000000000000000):=k 9 5 9 0x46a852c7c0517cd32a069aa2372f5746f375a2c0e104bfd4582301f648e1c96193
theorem b1777:Impossible (0x20400182200000000000000000000000,0x10042008eb3aa48800000000000000000000000):=k 9 6 9 0x68dd572e1264c18c98cf8cb54bd5118b01b231e64eb371933a555f2a3410038506ea509eacc9f73
theorem b1778:Impossible (0x20400180200000000000000000000000,0x10042008eb3aa4a800000000000000000000000):=k 9 6 10 0x35ae7ea8f1492a45733da2a958d17223019643bb27cb2da43327d99a7910aaff6db148781b6bbb97ea955596d10034c87006d66d337cd11a2872f09913
theorem b1779:Impossible (0x20001180200000000000000000000000,0x8af3aa48800000000000000000000000):=k 9 7 12 0x56a9e9423b845c92e453c32239661b5c8a7886e68b54bc12ea04468a1c52c16eb18946f586d82114304cb112266525c2e890826fe4d9669c5f39730120b37c8a4e64a9105c0c198f374cd9f64e564689ac4783
theorem b1780:Impossible (0x21000180200000000000000000000000,0x8af3ba48800000000000000000000000):=k 9 7 9 0x93c9c3d01256623705081f292439ae44b2188da208f1687083e7065379c2ad62d82d72c009d570f955eb9abe87081779b14a187301a1cf3cb6b0e59b969935610d578a1cc099e608c06dbe68f0624c0b
theorem b1781:Impossible (0x1020000180200000000000000000000000,0x8bf3ba48800000000000000000000000):=k 9 7 13 0x4436826abab73d5823d980d83d5b8a40e64115455fa81147ebc078a4e5b1688d76b592e5ae438a352b590a4290188ea9c2b5e25601c094e442e16a84bab01a65b2f9643d1b59f3c43962932703
theorem b1782:Impossible (0x60000180200000000000000000000000,0x108bf3ba48800000000000000000000000):=k 9 6 11 0x4a66bb845fd74699079a382016b62888a5bd6199cf8a4011396729a4d39bc8520089b73659a8a0c99111829783
theorem b1783:Impossible (0x220000180200000000000000000000000,0x10cbf3ba48800000000000000000000000):=k 9 5 7 0x2540f81cb5403668f589413057b991878d940680fcb
theorem b1784:Impossible (0x8020000180200000000000000000000000,0x12cbf3ba48800000000000000000000000):=k 9 5 9 0xf49912949bbb29002619b5ac303c860f54081355d5c0966b357205f28729b90deb
theorem b1785:Impossible (0x20000180200000000000000000000000,0x92cbf3ba48800000000000000000000000):=k 9 7 11 0x2e40f504054562f6aee625ae596bbf907359bd5e78960340bcf9cdab15af302629aa39aa4033202584d644c521dc5334e0a04b30db05b99a54682567b9a8d05032183e4ab791b05c0b91bc086a1eb
theorem b1786:Impossible (0x820100102200000000000000000000000,0x8aa2aac8800000000000000000000000):=k 9 6 11 0x106f07572c8229d0ffe13255590d503a95dedd327c16135cb12c14a021632a174bcc925059ed6bce805e4c2694d1a643d48ada4f890a98d0465594d24b50092b74a93a1240a9c4683
theorem b1787:Impossible (0x821000102200000000000000000000000,0x8ab2aac8800000000000000000000000):=k 9 5 7 0xca874ca13310a5545badc2373b941cbe4c5193
theorem b1788:Impossible (0x820400102200000000000000000000000,0x8bb2aac8800000000000000000000000):=k 9 6 10 0x2e468a410b91a29042287f6624fd486aa8d822831a0dd696d1159b2ae8b951c8b149882bc8094d689571ca841c244bd542603151ae2116f6a0f72d45598dcb
theorem b1789:Impossible (0x820000102200000000000000000000000,0x8bf2aac8800000000000000000000000):=k 9 6 9 0x366aaf8d06c1759dd38011e244206b1cca52b048846695231a0e55d6f931025dad65dc91695aa6876b44a351a6321834782858d0a4020c4a944813358660b5a94a89003c1a93
theorem b1790:Impossible (0x8020000102280000000000000000000000,0x88aa2aac8800000000000000000000000):=k 9 6 10 0x32759922555f12b693e15a8355122a65cd468f7510912e8434804bd1e5f393aff12123dc68a45cc1255559d3e5023a0881bd53595ae6b8dcd92d45af8b
theorem b1791:Impossible (0x8020000102200008000000000000000000,0x88aa2aac8880000000000000000000000):=k 9 6 11 0x1c341b810175a86af6a2e296cb13668abd1b2c96a465060e6efee37c95554e72e5a128b0cd13915674e954b96cb0c88fb35405b2e0149d1c994d5e664100b43a2f8b
theorem b1792:Impossible (0x8020000102200000000000000000000000,0x88aa2aac8880008000000000000000000):=k 9 6 10 0xada3de9432da22a508b68f2a51f4d8b65a7403d12a588bda5597b9755ce5c88b9c95f97e8e72c42a72eca255d56448e5e2911c5e8c4b
theorem b1793:Impossible (0x800020000102280000000000000000000000,0x888aa2aac8800000000000000000000000):=k 9 6 10 0x5b6888f51565c5ca5f400b04080dedfb4b74e466af92ae8804a12b89a04592ac6b4660b7c8c88a8ce82288f8b352be8822832a56f35524cf5255a8f2b
theorem b1794:Impossible (0x80020000102280000000000000000000000,0x80888aa2aac8800000000000000000000000):=k 9 6 9 0xa51009906a54240ce5257a0124ac125435a338ce01246fbb67308e068d4d3e69962e1f04b4095e56c95cf5016c9cae4b
theorem b1795:Impossible (0x8000020000102280000000000000000000000,0x88888aa2aac8800000000000000000000000):=k 9 6 10 0x15fd26f9b7884de69ea668e594de2ca462841ee6887c2a2812e96f5f4b439ca9d129c485a2d5e60b5060a75f88a99560926e1c349d7654a739466558d3
theorem b1796:Impossible (0x20000102280000000000000000000000,0x888888aa2aac8800000000000000000000000):=k 9 7 11 0x7a5f28cfd2c96a717bb519a5286f992f93e911ee4f854cbe86f992ef9de51bea51b9938cd93de0492ee98222865e08373a7a9d4dd306c8b83cd19b2c96a3050e0909255c3096b73a5924625019d2964af4669492918d3
theorem b1797:Impossible (0x80020000102208000000000000000000000,0x888aa2aac8880000000000000000000000):=k 9 5 6 0xe4162f11e5e59a2037ea46629464edca01a3588f8b
theorem b1798:Impossible (0x800020000102208000000000000000000000,0x8888aa2aac8880000000000000000000000):=k 9 5 8 0x3ab01bca7e694aea422af2af5375ef83472d16b1e4434a3
theorem b1799:Impossible (0x20000102208000000000000000000000,0x88888aa2aac8880000000000000000000000):=k 9 6 11 0x6b34f2538d01bea88c56f514d066232bd511c5964480dd46fa7d988fa919aac12514d2da5cfd99250bdca5eb5a53
theorem b1800:Impossible (0x20000102200000000000000000000000,0x888aa2aac8888000000000000000000000):=k 9 5 8 0x465ab02327a9355b6be732c0cc6919f10e4094893a75a728588f2b
theorem b1801:Impossible (0x20010100280000000000000000000000,0x8aa2aaca800000000000000000000000):=k 9 6 12 0x64f2af364993f2b482646c9a2ea0a8099647c304c9f462305a37f5fc08a860b2794c0d42c06f5635a337daf463
theorem b1802:Impossible (0x20000100280000000000000000000000,0x8aa3aaca800000000000000000000000):=k 9 7 12 0x1134690bc8022c04a466393094fd48f72d060e8ca94deb4543e88060d603b3c1da9d62b106b09b6595556035e9956929da515288b3a6bcd540fe952d556b92455a80994ac4126049674cd6964fb97246073c9d3824665351894c4b
theorem b1803:Impossible (0x20000100208000000000000000000000,0x8aa2aaca880000000000000000000000):=k 9 6 10 0x566696b866043c7f0e1a059608cf8f72c320b5822cf308466b6788cf8bd18678a0baad1698f45356b898616536696a4683
theorem b1804:Impossible (0x820000100200000000000000000000000,0x8aa2aaca888000000000000000000000):=k 9 5 9 0xfb446a891ff097e23703b341b87c524556535c896c16459a9d39e03647eb57e8c6b
theorem b1805:Impossible (0x20000100200000000000000000000000,0x88aa2aaca888000000000000000000000):=k 9 6 9 0x39515223089e2519c5a2d3be0b82d91916a9c2aad12537880919bd68b5ef45af44cd8ad3c79163982f45a740d663
theorem b1806:Impossible (0x28200010180200000000000000000000000,0xaaa2aa40000000000000000000000000):=k 9 5 8 0x72baf532d023933079c4d62f23499ab186238cc1041d3
theorem b1807:Impossible (0x20200010180200000000000000000000000,0x80aaa2aa40000000000000000000000000):=k 9 7 11 0x3952bb27439ba35229a0452b9dbe52b89e572a2b83c5862b32b02344e9f33149d0822904262a5c72e18a48be5460168c79e650f1ced682075b0da2f1589b8d62132c6a920ac11bd58d60345aae45a11b8b3
theorem b1808:Impossible (0x800200010180200000000000000000000000,0x200aaa2aa40000000000000000000000000):=k 9 6 11 0x10ad233d66fde190328a44f0846956031188d03993ab04c8a346b3f7b6c55345b1158249bd50d6d48dcb059da5590e11a2ca1185ad15cfa5f087f57900d19ab3
theorem b1809:Impossible (0x20000200010180200000000000000000000000,0x8200aaa2aa40000000000000000000000000):=k 9 6 10 0x6e10ae1ce8a4c4cd6d5eace322c01856b54989f2788acc8b01a03095884dd45646890199919d35a72f32415863
theorem b1810:Impossible (0x200010180200000000000000000000000,0x208200aaa2aa40000000000000000000000000):=k 9 7 12 0x2a5c8c83dd32e5e93229117958b04691e0341ae555c2a98561e0c131451eb293a6e580d4268993d6e991660f9867cf27ca8a316cd92c11b8b35668b280c182ca62bca007cd5267c55b325a2cf0b
theorem b1811:Impossible (0x200040182200000000000000000000000,0xaaa3aa40000000000000000000000000):=k 9 5 6 0x1791bef354c122f53a0886b868b949922018b1eb
theorem b1812:Impossible (0x200040180208000000000000000000000,0xaaa3aa42000000000000000000000000):=k 9 5 8 0x317ebc2847523053a60b4c2689709a85f24430d899260e594e3d763b516e436bda88c6b
theorem b1813:Impossible (0x204040180200000000000000000000000,0xaaa3aa42008000000000000000000000):=k 9 5 10 0x1c90b39f180ac9619aa7013900cef08b91da91417692a9261a359a441921973
theorem b1814:Impossible (0x200040180200000080000000000000000,0xaea3aa42008000000000000000000000):=k 9 6 11 0x64aff4d1592b30a0cd28179674136cbc2d944935654b45ded0a1af86593ee0503bcb7759b54c69878c50d4d2cd03f5679c728ab0af2d73e18743dc8f7ca5cd100f722cdeb
theorem b1815:Impossible (0x200040180200000000000000000000000,0xaea3aa42008000080000000000000000):=k 9 6 7 0x26ee54a8bbc8132f8c2bde28d1cf0c5803dce53e472a5a6488b98f37c97059a67148b15bd43580deb
theorem b1816:Impossible (0x20200400180280000000000000000000000,0xaaa7aa40000000000000000000000000):=k 9 4 6 0x21540158d12263b2c67c
theorem b1817:Impossible (0x20200400180201000000000000000000000,0xaaa7aa40080000000000000000000000):=k 9 5 8 0x234f997fa62bf491006cb6afecd5322806361aecc5267630a
theorem b1818:Impossible (0x20200400180200000000000000000000000,0xaaa7aa40081000000000000000000000):=k 9 7 11 0x85a49881a0c8ea4405b1078263ce69c3578d0354f41cd85cbd8e241079c0fc6ea2952ec0c995c57a5cf80639c80d53600a69e016f9d0b1e64588d8bc29b6d32a844346300c36c623
theorem b1819:Impossible (0x200400182200000000000000000000000,0x200aaa7aa40000000000000000000000000):=k 9 5 9 0xe752556730b9918974456f9745c2a139703
theorem b1820:Impossible (0x200400180208000000000000000000000,0x200aaa7aa42000000000000000000000000):=k 9 5 7 0xf342690c42e446166b51b3989024f269119e439703
theorem b1821:Impossible (0x204400180200000000000000000000000,0x200aaa7aa42008000000000000000000000):=k 9 5 9 0x10b61802cd305a64614ac7aafc65906526058f727c6e05e6461a11170a55015843
theorem b1822:Impossible (0x200400180300000000000000000000000,0x200aea7aa42008000000000000000000000):=k 9 5 8 0x721795311240c1eaf11da179162048c3752ae0344903c41aacaf0afcb070b
theorem b1823:Impossible (0x200400180200000000000000000000000,0x200aea7aa42108000000000000000000000):=k 9 6 9 0x196cf1da947580bcb44f5749f3c49a8dc606ac61e670f7aeb370ad9e3e440a9a251f2aa12759b3394e5c0c16c00a52a70e5f1521598addc893a5b3897aaacdc2c872e0645af3
theorem b1824:Impossible (0x201000180200000000000000000000000,0xaae7aa40000000000000000000000000):=k 9 7 11 0x35aacf3d9f871272910cb6a04ade0be4adc06d1604f2b2c8918627cb20a35068f2b8c386bcf144bd16158d765530c860d53630af2c3c4d5fe5d0e12a7ab9192077b416b0267c3870b12cf32cc0b
theorem b1825:Impossible (0x204000180200000000000000000000000,0xabe7aa40000000000000000000000000):=k 9 6 14 0x76916cdf045077a2b00809b29168d6680d571207ca60645c8d66c162366a28465983c9566e5604c56ceb597273695610c067923e0841091a93
theorem b1826:Impossible (0x200000180200000000000000000000000,0xafe7aa40000000000000000000000000):=k 9 7 12 0x17902f0baf0caf8014a9c2c8b91a37a9d53b5b26c6058a4c61bd6aa048b45b5955abdf41875582f0cae4c81aa2c8239a238055cb3a525b1da40757358b4b55854d30c89a29d5a89702d1489d8c4b0c4b
theorem b1827:Impossible (0x200010120280000000000000000000000,0xaaa2aac0000000000000000000000000):=k 9 5 9 0x12db3d56f97d40725b6783d58d688f001d749b5c4668582d3aed5158670e04d5d463
theorem b1828:Impossible (0x200040120280000000000000000000000,0xaaa3aac0000000000000000000000000):=k 9 5 7 0xa5b3c16aa86b9b2954a2168a24c4ba5d1c90270c39e0
theorem b1829:Impossible (0x200000120280000000000000000000000,0xaaa7aac0000000000000000000000000):=k 9 7 13 0x4281c1ebc480d0ed409e07a2582018149c968b5725a8482009784582a4b4f584d1019f202c4be4a9125a80743f503c12d60d298adb3c16bde441c1e217ca0a25872527ce2b04eabde9580c36bde04da81259d3
theorem b1830:Impossible (0x80200040120200000000000000000000000,0xaaa2aac0080000000000000000000000):=k 9 5 9 0x18872af1a01ba580d12e2f3cb0d4e0d09605c2206f8a4213f8b
theorem b1831:Impossible (0x80200000120200000000000000000000000,0xaaa6aac0080000000000000000000000):=k 9 6 11 0x2b30ad4d6d4a4ccad72a0cd103be375a7248838f4c7d2aac2b05b8de130582dc6eb40e60b1782cd62312ce982953970b49107192c2abd2ff2630cd67876c139d0b3158312f8b
theorem b1832:Impossible (0x2200000120200000000000000000000000,0x800aaa2aac0080000000000000000000000):=k 9 6 8 0x1a4427fe4c6234ebb1fa47358f3af5594d8668eb8155645856f922c0393a6393af35f67818e2f6b
theorem b1833:Impossible (0x80000200000120200000000000000000000000,0x820aaa2aac0080000000000000000000000):=k 9 6 15 0x116896644a55c937b0d28039daf56cd04b3a6cb25865542bd2124a6ca8cff30ed7c5d57596af1e50a0ed7c5a73
theorem b1834:Impossible (0x200000120200000000000000000000000,0x800820aaa2aac0080000000000000000000000):=k 9 5 12 0x3330348f22594d9a0cfa6ca688f3a6b415865ab8b876bc7ed6e9a49d381d570b0bb5ad3
theorem b1835:Impossible (0x800200010100200000000000000000000000,0xaaa2aae0000000000000000000000000):=k 9 7 12 0x16963d8b499607caa8dd7ca69d54783850c8d72dc36b1181aaad162939e30c42b225d2ec68b60eb0db54e7ef001295f8535c8c464a0be535830da2321e2db1a50d9d6b4da7c2e709d272f521cd291a53
theorem b1836:Impossible (0x8200010100200000000000000000000000,0x8000aaa2aae0000000000000000000000000):=k 9 6 9 0x1a431692d7086db743931362fb3044a424861cd172754a7a5822752a50e49d2980d0e57113a65546dcba50e10ca9ded2632d72b1b2b94b3d490deb
theorem b1837:Impossible (0x80000200010100200000000000000000000000,0x8080aaa2aae0000000000000000000000000):=k 9 7 11 0x7a4974f4a76cc2e6921193a1f36e7e529c1375aa7582de251f315b67294ab6651d301a0a55e2dd2f0929b161b58f09e6546dd547892a0e25395012328e9953047957cb1174ac64195a894d69eb
theorem b1838:Impossible (0x80200010100200000000000000000000000,0x808080aaa2aae0000000000000000000000000):=k 9 4 6 0xa563e768b1970784f36c137a
theorem b1839:Impossible (0x200010100200000000000000000000000,0x808880aaa2aae0000000000000000000000000):=k 9 6 11 0x51bc5f16c8c27f92a410815693636883a48d8be11adc20e24d216fb9a7c925e91070ebafeff13994d4a4b305329043c5b4c910555956cb873a0866f2913a524784d8b
theorem b1840:Impossible (0x200100102200000000000000000000000,0xaaa3aae0000000000000000000000000):=k 9 5 8 0x14af63c14af81a8d657ae0396c9b2f9763e01d697207baf562247c3
theorem b1841:Impossible (0x200100100200000000000000000000000,0xaaa3aae2000000000000000000000000):=k 9 6 10 0x629d702056886ca73781d76a430e72ae7e2d8200364b00e2f16b527add58524c02d81d9e148674c556b3491c07830da3de487239d261c91f66d5e8384364cd76006a543
theorem b1842:Impossible (0x200400102200000000000000000000000,0xaab3aae0000000000000000000000000):=k 9 5 10 0xa3654ab883520abb97ea55cc61b7b3a584debd822cd655b17f9cae672abda2a55b9703
theorem b1843:Impossible (0x204400100200000000000000000000000,0xaab3aae2000000000000000000000000):=k 9 5 9 0xa95cd833c14274605a871abcb3e8819e4ce43
theorem b1844:Impossible (0x200400100200000000000000000000000,0xaeb3aae2000000000000000000000000):=k 9 7 10 0xca17953b32172631e6171990e798f58590e5c0dd608c4548045af38539b8cfd7418226e556393ac8073e4b6d33bcdc26ec4e74a25c04552d5e30b2eab0da1b6698255a3c358f65d105675913
theorem b1845:Impossible (0x201000100200000000000000000000000,0xaaf3aae0000000000000000000000000):=k 9 6 10 0x26d5be586996f95ae78f84990e6bc05a791270b03cbc1c24a90259dab962605737521fccf23cdebf5750bdeb4669b39091c3808991c77a80f92a6e5d0c0b
theorem b1846:Impossible (0x200000100200000000000000000000000,0xabf3aae0000000000000000000000000):=k 9 6 10 0x49ac7068f80bcc396b47d5679a01cb55a1d3d6059e592f5aa78f55d8d1a3d400e3c0b57ae59d640f6582d9409e2f262b96585ac76a801820cd7888b19a4ce4352783
theorem b1847:Impossible (0x800040120280000000000000000000000,0x2aaa2aa40000000000000000000000000):=k 9 4 6 0x28d8224c5324db24a4627e0
theorem b1848:Impossible (0x800440120200000000000000000000000,0x2aaa2aa40080000000000000000000000):=k 9 6 8 0x5963927a9bbb270b8509cef37c20f49bd6f34ef4e6d2277d1056f36efe49d2373e49f3c24191324c53823e916326965faa0eb284c482c4b
theorem b1849:Impossible (0x800040120200000000000000000000000,0x2aae2aa40080000000000000000000000):=k 9 6 10 0x1093e28938274705eb058304c1f25be68095b24893658b0f06e34c9244f918260b3522f6cf9227d092c0b
theorem b1850:Impossible (0x840400120200000000000000000000000,0x2aaa6aa40000000000000000000000000):=k 9 6 10 0x13693ed9526d98ae11bc2ab2190ac09d57597bc890ee179d674b80f02443822471a2f274201266be1bbb0e882b2260b6486909ef35a348424eb244019ad850b9ac284b
theorem b1851:Impossible (0x801400120200000000000000000000000,0x2eaa6aa40000000000000000000000000):=k 9 6 9 0x255436647891679b50e1505de482882c9a2c82918960b50fe7657a3324390b30748142b1282c16892110deb
theorem b1852:Impossible (0x40800400120200000000000000000000000,0x2eba6aa40000000000000000000000000):=k 9 6 10 0x526af70cddc9b6a8128a765ebb276973f15c33322db27df097989abdc096cdfb2f58b305d2da12626670f546b4444c482b82d9678740b629a2bd643
theorem b1853:Impossible (0x800400120200000000000000000000000,0x402eba6aa40000000000000000000000000):=k 9 6 9 0x1b2f7f9e0880b013078b2d2438a6834a905d9128a7eb76a47b97ac8b4520804846831c6a3
theorem b1854:Impossible (0x801000120200000000000000000000000,0x2aae6aa40000000000000000000000000):=k 9 6 9 0xdc8073ad1a72b6c90a4c166b2324c1ec5f9385b26c980924625f66450e469072049091d244a0b7ac0b
theorem b1855:Impossible (0x800000120200000000000000000000000,0x2abe6aa40000000000000000000000000):=k 9 7 12 0x3d757470403560b9314e8a191826aa4ed9a2c3355444cdb224c4fe9d56f92c79a03e29a8d7c8872b5daa801c7a4d330af790f7287aa6a21237194c168919c43644e0a2421d0d6b04e2e51948006ab5ee40166b375405be2ca46593adc78e50d2299643c1a93
theorem b1856:Impossible (0x800040100208000000000000000000000,0x2aaa2aa60000000000000000000000000):=k 9 6 9 0xc5605935a744a30e2bf4b0caed320e87ca23042ed295d0f31ba5ecb3a0ce2d1129b0d97e6d1087336cb7da641094c49d8c13249e0a4b
theorem b1857:Impossible (0x2804040100200000000000000000000000,0x2aaa2aa60008000000000000000000000):=k 9 6 12 0x14b679212f69d25a74875b1da3c9234da1664c2c6d9cf8eb64b6165925ea8bc6ea3c3e0ffc52942adcd6496155a24ca4293
theorem b1858:Impossible (0x804040100200000000000000000000000,0x22aaa2aa60008000000000000000000000):=k 9 6 10 0x66c8548cbd769fdbe9b054de88b86c9fa486a5c360f8c5990562deb026137b99b598f504e1b137812284769d2f55e7c9ac535d9327ed9e853443fdaa5ddcc6bd316734f991723
theorem b1859:Impossible (0x800040100200000000000000000000000,0x2aea2aa60008000000000000000000000):=k 9 7 13 0x427c2a410a6cef95242f9287f57900e18aeb274e4a4fde72b562b66759b2a20f35208e5693e0ac229b9b2a8166a474ca6ae406a56ccc6aa678c59650513a48166358755bd61362fb5d249c0b6da8564d966b476a945054026a543
theorem b1860:Impossible (0x20800100100202000000000000000000000,0x2aaa6aa60000000000000000000000000):=k 9 5 9 0xb9a242712f136bbeb46461fb01681f83a8430dad9335e08a9c2a73083
theorem b1861:Impossible (0x20800100100200000000000000000000000,0x2aaa6aa60002000000000000000000000):=k 9 6 11 0x64a5e0be45874e8842418e102876b05b6544c2418d1da5e511d00d89e2a0c2260adbca5660b9d10a6f53528fd7ab06d6b961a17aa97eaed08f9297b0e2b
theorem b1862:Impossible (0x1800100100200000000000000000000000,0x202aaa6aa60000000000000000000000000):=k 9 5 8 0x858ae5415ac30e0ad5c3e405c8d92d4a5f0d4a9561d245805b5013
theorem b1863:Impossible (0x800100102200000000000000000000000,0x212aaa6aa60000000000000000000000000):=k 9 6 9 0x355929582589f245897b25a8e8c7c851a162983c93e5a5f291ef80a689625cb2bceac4763056be4b
theorem b1864:Impossible (0x800100100208000000000000000000000,0x212aaa6aa62000000000000000000000000):=k 9 7 15 0xa52b00131d95798a6b999f72047c01c54285c30a5664116375523ed826118e48a9bed8242a4110c96c4eb2a4112585c17a99242ccdb194ee1b3c54f3d4d9d0a2a299d02e16a3
theorem b1865:Impossible (0x800100100200000000000000000000000,0x212aaa6aa62008000000000000000000000):=k 9 6 10 0x89a897ea0182b10e98112716cbabbcc130c0a16ab02729f2f51a1401176410cb614876406288b2a6eb594d549917596a9a602391d644fb992eb295c1783
theorem b1866:Impossible (0x200800400100200000000000000000000000,0x2aab6aa60000000000000000000000000):=k 9 6 8 0x3da45dd44b05967a9ca615f305bda5445cb28b9da440491639b2e543e4b301e2d9d0a32d48483c23da54deb
theorem b1867:Impossible (0x20840400100200000000000000000000000,0x2002aab6aa60000000000000000000000000):=k 9 5 9 0x624580173448309878d72c0891585629a89763
theorem b1868:Impossible (0x20800400100200000000000000000000000,0x2002eab6aa60000000000000000000000000):=k 9 7 10 0x768b18f937084ff2f76de50b15b49fee7b3ddb04d73858f3f5a0a54c980a830678f910160a8b229e24bb910c644a4ce6a10299ef713335bd42658f6763729046e052120e116fe585ee5b854d2b
theorem b1869:Impossible (0x20000800400100200000000000000000000000,0x2202aab6aa60000000000000000000000000):=k 9 5 8 0x10acddc6b3148958301a978133dbb37c7918d2a59820af3224b046a9e958214a4c8b
theorem b1870:Impossible (0x2000800400100200000000000000000000000,0x202202aab6aa60000000000000000000000000):=k 9 6 11 0xd7688ff4d5f2c1202f8199b902da3e11663ec800a11966b8e424000896735cf012ce4b
theorem b1871:Impossible (0x800400100200000000000000000000000,0x222202aab6aa60000000000000000000000000):=k 9 7 13 0x1122ecd118c1666a13132acda45eddd42801570b842282609f3a4806e78444c16a8497972f7691370066a7c0391330c6089149ba88c4b052dd6188c325112799ea124272c1406c4e5982f465acc1e6a4d1bb922d2bc1c53
theorem b1872:Impossible (0x801000500200000000000000000000000,0x2aaf6aa60000000000000000000000000):=k 9 6 10 0x10b7c12ee46b448dcc1d2f8527ee703418804b0b72c3f582b2f06035c82a874ac7f273e958fe464c04b3
theorem b1873:Impossible (0x801000100200000000000000000000000,0x2aaf6ae60000000000000000000000000):=k 9 5 8 0x24cb1af32c4801cb9c92e5978311b828965f968093578b448b9e2d5af2b
theorem b1874:Impossible (0x804001100200000000000000000000000,0x2abf6aa60000000000000000000000000):=k 9 6 12 0x392b45c005930b4048c97305018650ac897759b2ca8d7af188aa63905f1883ac13340a0ca2ec886082b17892260812c8f9e24266f9ecb2e723
theorem b1875:Impossible (0x804000100200000000000000000000000,0x2abf6ba60000000000000000000000000):=k 9 6 12 0x1b97a8a465c88732f5125e6854469526198f73519f24590149720b4ae32f4321a6225269cd14234ca936d8a10222e7292e11e424743
theorem b1876:Impossible (0x800000100200000000000000000000000,0x2aff6aa60000000000000000000000000):=k 9 6 8 0x11a04d5012cc15eb3382d0596624a4c332de1721d11324b314096f4231ccb0aba88a02bd743
theorem b1877:Impossible (0x1000100280000000000000000000000,0xaaaa2aa40000000000000000000000000):=k 9 5 10 0x3d29424f0d972a068936e61dd6692588c680e7c006b128bc1ba43bd150c92c5c4b
theorem b1878:Impossible (0x80001000100200000000000000000000000,0xaaaa2aa40080000000000000000000000):=k 9 5 10 0x44b770eecb83a48025b39b725149e00ce8644c4896a9c22a58b2a4b3
theorem b1879:Impossible (0x1000108200000000000000000000000,0x80aaaa2aa40080000000000000000000000):=k 9 3 5 0xe50dbc303dcb1223
theorem b1880:Impossible (0x800000001000100200000080000000000000000,0x80aaaa2aa48080000000000000000000000):=k 9 6 16 0x1cb4b8a9562d3a5a252092b07854e0634185cdc966c34592db2d69aa40fc4d964bbacd8258bead826cb6585cb0e6d03145d93865bc343a26f96e5056ee54523
theorem b1881:Impossible (0x800000001000100200000000000000000000000,0x80aaaa2aa48080000080000000000000000):=k 9 6 12 0xd6acd664f2866b68b0bb327983221271a2516e41cf1225aa438c4966b361424183c582120a19109259a2c39e258825cb3e9f642802b710e913d299adc204c8c0b96133
theorem b1882:Impossible (0x1000100200000000000000000000000,0x800080aaaa2aa48080000000000000000000000):=k 9 6 10 0x2486d02cc7072ecab3c481e0cc4ab3e06152a9a191258e5acd41bc3306b65944e5ddeeab59b855798df55664cc06950c6e5eb6cca1255e4c31a4df0644e1dd3
theorem b1883:Impossible (0x800000000100100200000000000000000000000,0xaaba2aa40000000000000000000000000):=k 9 7 11 0x1f2dc12e09ead2f525af5e0ad5d0c72397ad93434663984a892c2c6151495d2a1f5dd8ad1982b530a1c2b5d9486a4c5d528182b386882b31e0dd20404b1701ea412c4caac60b5a984565972f596185623
theorem b1884:Impossible (0x100100200000000000000000000000,0x800000aaba2aa40000000000000000000000000):=k 9 6 10 0x5542fc0c5250bf003f2dde31d560b96a6ab87cbc2a8c774e556b05010b34c643f481157657af801d66f07a60278aed4c7cac7020ac8b
theorem b1885:Impossible (0x4040100200000000000000000000000,0xaabb2aa40000000000000000000000000):=k 9 5 8 0x42499bd8656a9f3d95a950938ae94488181962a0c84a96858e4a898f563
theorem b1886:Impossible (0x40100200000000000000000000000,0xaafb2aa40000000000000000000000000):=k 9 7 13 0x18903c8cc910a4523ce731908aabcc910737aed245c25989022ca5b18a4cbe2dd566997e5354314d00daacc2b678b44a0be13d3c5a7cfd6e11f2096b409c884ed39719be68c89ebf5500c5012c865bb4892731c8204e5974f8623
theorem b1887:Impossible (0x4010100200000000000000000000000,0xaabb6aa40000000000000000000000000):=k 9 5 7 0x840f52855980de38258b54bd11609603c9668c464b6bf91154952d2b
theorem b1888:Impossible (0x10010100200000000000000000000000,0xaafb6aa40000000000000000000000000):=k 9 5 9 0x6405a99760284f8b78ef454a18220c64ac12b
theorem b1889:Impossible (0x10100200000000000000000000000,0xabfb6aa40000000000000000000000000):=k 9 7 14 0x29d5521e64a1b55814e4ed9c27081dfd6b1e445104566150956156b344b0b7a719521263d66916dcfd7cfcbe282ac1f3aced26a61f07bb1eb37466ac15b916f5eaea4a9d42baa32de66a939b2d966148ba7a9aa5e7c3
theorem b1890:Impossible (0x4001100200000000000000000000000,0xaabb7aa40000000000000000000000000):=k 9 7 13 0xb339a1559be6c8460c44186005aef7202174ea9b262f6ab364bb15be038bcb230adc403169fa443971da232b0dbc1e84e39ca006159f8ec9a0da3d06ab363c469f15b91723b4a1f656036d1643
theorem b1891:Impossible (0x4000100200000000000000000000000,0xaabb7ba40000000000000000000000000):=k 9 6 10 0xca3de93596aa2e102e15660a4305ddbbc3acc352e87b9600b17b54d3d30c90f32608996b1614a5a56299a54c5623
theorem b1892:Impossible (0x100200000000000000000000000,0xaafb7aa40000000000000000000000000):=k 9 6 8 0x1151aa3439917a9e3952598e713c3b531a82263913bd69956e1599227a78b70b86398db84a8ce5a11eb152a743
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 77 (s 75 (s 106 (s 123 b0 (s 103 b1 b2)) (s 88 (s 64 b3 (s 78 b4 b5)) (s 94 (s 64 b6 (s 78 b7 (s 71 b8 b9))) (s 91 (s 64 b10 b11) (s 103 b12 (s 97 b13 (s 100 b14 b15))))))) (s 95 (s 123 (s 79 b16 (s 88 b17 b18)) (s 139 (s 159 b19 (s 135 b20 (s 111 b21 (s 171 b22 b23)))) (s 83 b24 (s 67 (s 127 b25 (s 116 b26 (s 171 b27 b28))) (s 155 (s 51 b29 b30) b31))))) (s 83 (s 145 (s 143 b32 b33) (s 135 (s 110 b34 b35) (s 155 b36 b37))) (s 123 (s 110 (s 137 b38 b39) (s 90 b40 (s 80 b41 (s 70 b42 b43)))) (s 119 (s 135 b44 (s 155 (s 96 b45 (s 103 b46 b47)) (s 125 b48 (s 55 b49 b50)))) (s 103 (s 147 (s 135 b51 (s 110 b52 b53)) (s 91 b54 (s 67 (s 135 b55 (s 125 b56 b57)) (s 43 (s 155 b58 b59) (s 59 (s 171 b60 (s 163 b61 (s 179 b62 b63))) b64))))) (s 91 (s 110 (s 135 b65 b66) (s 96 b67 (s 124 b68 (s 68 b69 (s 47 b70 (s 54 b71 b72)))))) (s 111 (s 67 (s 125 b73 b74) (s 59 b75 (s 51 (s 55 b76 b77) b78))) (s 127 (s 67 (s 96 b79 b80) (s 79 b81 b82)) (s 139 b83 b84)))))))))) (s 97 (s 83 (s 75 (s 161 b85 (s 137 b86 (s 173 b87 b88))) (s 135 (s 131 b89 (s 110 (s 161 b90 b91) b92)) (s 85 b93 (s 55 b94 (s 155 b95 b96))))) (s 71 (s 131 (s 108 b97 b98) (s 119 (s 135 b99 b100) (s 143 b101 (s 161 b102 (s 125 b103 b104))))) (s 119 (s 79 b105 (s 63 b106 (s 91 b107 b108))) (s 131 (s 75 b109 (s 67 b110 (s 91 b111 b112))) (s 125 (s 103 b113 (s 127 b114 b115)) (s 143 b116 (s 59 b117 b118))))))) (s 67 (s 83 (s 95 (s 129 b119 (s 135 b120 b121)) (s 85 (s 129 b122 (s 59 b123 b124)) (s 55 (s 135 b125 (s 127 b126 (s 123 b127 b128))) (s 135 (s 100 b129 (s 90 b130 (s 60 b131 b132))) (s 145 b133 (s 155 (s 110 b134 b135) b136)))))) (s 95 (s 78 (s 98 b137 (s 84 b138 (s 70 b139 (s 133 b140 b141)))) (s 84 (s 74 b142 (s 76 b143 (s 72 b144 (s 70 b145 b146)))) (s 85 b147 (s 79 (s 126 b148 b149) (s 76 b150 (s 89 b151 b152)))))) (s 89 (s 75 (s 127 b153 b154) (s 79 b155 (s 127 (s 73 b156 b157) (s 123 b158 (s 99 b159 b160))))) (s 71 (s 101 b161 (s 125 (s 99 b162 (s 91 b163 (s 139 b164 (s 131 b165 b166)))) (s 161 (s 61 b167 (s 85 b168 (s 135 b169 (s 55 b170 (s 145 b171 b172))))) (s 131 (s 53 b173 (s 173 b174 (s 185 b175 b176))) (s 155 (s 173 b177 (s 29 b178 (s 185 b179 b180))) (s 135 b181 b182)))))) (s 101 (s 79 b183 (s 78 b184 b185)) (s 59 (s 125 b186 (s 131 (s 85 b187 b188) (s 143 (s 85 b189 (s 79 b190 b191)) (s 79 b192 (s 103 b193 b194))))) (s 53 (s 131 (s 127 b195 b196) (s 125 (s 143 b197 (s 136 b198 b199)) (s 143 (s 127 b200 (s 91 b201 (s 123 b202 (s 111 b203 b204)))) (s 79 b205 (s 75 b206 b207))))) (s 47 (s 125 (s 92 b208 b209) (s 137 (s 86 b210 b211) (s 173 b212 (s 29 b213 b214)))) (s 79 b215 (s 103 b216 b217)))))))))) (s 92 (s 83 (s 66 b218 (s 108 b219 (s 122 b220 (s 129 b221 (s 136 b222 (s 59 b223 b224)))))) (s 75 (s 147 (s 127 b225 (s 72 b226 (s 50 b227 (s 171 b228 b229)))) (s 137 (s 119 b230 b231) (s 127 (s 119 b232 b233) (s 157 (s 119 b234 b235) (s 47 b236 (s 177 b237 b238)))))) (s 79 (s 59 (s 70 b239 b240) (s 123 b241 (s 131 b242 (s 99 b243 (s 139 b244 (s 147 b245 b246)))))) (s 85 (s 111 b247 (s 95 b248 b249)) (s 81 b250 (s 73 (s 95 b251 (s 99 b252 b253)) (s 89 b254 (s 71 (s 76 b255 (s 88 b256 (s 84 b257 b258))) b259)))))))) (s 112 (s 75 (s 137 (s 114 b260 (s 132 b261 (s 123 b262 (s 126 b263 b264)))) (s 127 (s 125 b265 (s 119 b266 b267)) (s 47 (s 143 b268 (s 119 b269 b270)) (s 147 b271 (s 37 b272 b273))))) (s 110 (s 123 b274 (s 129 b275 (s 126 b276 b277))) (s 89 (s 95 b278 (s 125 b279 (s 100 b280 (s 90 b281 b282)))) (s 124 (s 95 b283 (s 125 b284 b285)) (s 68 (s 114 b286 (s 126 b287 (s 132 b288 b289))) (s 145 (s 83 b290 (s 95 b291 b292)) (s 152 (s 47 b293 (s 61 b294 b295)) (s 61 (s 159 b296 b297) b298)))))))) (s 72 (s 127 (s 106 b299 (s 118 (s 89 b300 b301) (s 94 b302 (s 100 b303 (s 76 b304 (s 70 b305 b306)))))) (s 147 (s 106 (s 83 b307 (s 71 b308 b309)) (s 110 (s 85 b310 b311) (s 118 (s 103 b312 (s 96 b313 b314)) (s 116 b315 (s 109 b316 (s 108 b317 (s 119 (s 100 b318 b319) b320))))))) (s 137 (s 123 (s 118 b321 b322) (s 111 (s 83 b323 b324) (s 99 b325 (s 91 b326 (s 103 b327 (s 119 b328 (s 95 b329 (s 83 b330 b331)))))))) (s 132 (s 57 b332 (s 157 (s 119 b333 b334) (s 47 (s 106 b335 b336) (s 167 b337 (s 177 (s 27 b338 b339) b340))))) (s 122 (s 57 (s 126 b341 (s 111 b342 b343)) (s 47 b344 (s 157 b345 (s 167 b346 (s 37 b347 b348))))) (s 57 b349 (s 157 b350 (s 167 (s 131 b351 (s 91 b352 b353)) (s 47 b354 (s 177 b355 b356)))))))))) (s 62 (s 127 (s 75 (s 119 b357 (s 89 b358 (s 95 b359 (s 71 b360 b361)))) (s 71 (s 131 b362 (s 89 b363 (s 91 b364 (s 123 b365 (s 147 b366 b367))))) (s 63 (s 89 b368 b369) (s 79 (s 89 b370 (s 131 b371 b372)) b373)))) (s 132 (s 94 (s 119 b374 b375) (s 116 b376 (s 61 (s 119 b377 b378) (s 50 b379 (s 39 b380 (s 28 (s 182 b381 b382) b383)))))) (s 122 (s 147 (s 116 b384 (s 94 b385 (s 160 b386 (s 50 b387 (s 171 b388 b389))))) (s 137 (s 135 b390 b391) (s 57 (s 131 b392 b393) (s 47 (s 91 b394 b395) (s 157 b396 (s 167 (s 135 b397 b398) (s 37 (s 177 b399 b400) b401))))))) (s 91 (s 108 b402 b403) (s 75 (s 119 b404 b405) (s 79 (s 99 b406 (s 123 b407 (s 131 b408 b409))) (s 63 b410 (s 69 b411 (s 85 b412 b413))))))))) (s 57 (s 127 (s 83 (s 131 b414 (s 145 b415 b416)) (s 71 (s 131 b417 b418) (s 95 b419 (s 79 b420 b421)))) (s 132 (s 83 b422 (s 95 (s 116 b423 (s 61 b424 b425)) (s 71 b426 (s 101 b427 (s 125 b428 (s 131 b429 b430)))))) (s 83 b431 (s 95 b432 (s 71 (s 131 b433 b434) (s 101 b435 (s 119 b436 (s 131 b437 b438)))))))) (s 122 (s 47 (s 78 (s 98 b439 (s 119 b440 b441)) (s 76 (s 126 b442 b443) (s 74 (s 126 b444 (s 91 b445 (s 133 b446 b447))) (s 66 b448 (s 80 b449 b450))))) (s 127 (s 126 b451 b452) (s 71 (s 157 b453 (s 147 b454 (s 167 b455 b456))) (s 85 (s 95 b457 b458) (s 106 b459 (s 99 b460 (s 141 b461 b462))))))) (s 126 (s 143 b463 (s 137 b464 b465)) (s 118 (s 108 b466 (s 114 b467 b468)) (s 114 (s 86 b469 b470) (s 106 b471 (s 94 b472 (s 86 b473 b474))))))))))))))) (s 119 (s 97 (s 135 (s 131 (s 109 b475 (s 153 b476 b477)) (s 126 (s 152 b478 b479) (s 146 b480 (s 136 (s 138 b481 b482) (s 161 b483 (s 156 b484 b485)))))) (s 125 (s 126 b486 (s 136 (s 138 b487 b488) (s 151 b489 (s 116 b490 (s 96 b491 (s 91 b492 b493)))))) (s 85 (s 129 (s 71 b494 b495) (s 133 (s 132 b496 b497) (s 137 (s 147 b498 (s 159 b499 (s 165 b500 b501))) (s 157 b502 (s 131 b503 (s 99 b504 (s 83 b505 b506))))))) (s 120 (s 94 b507 (s 86 b508 (s 98 b509 (s 78 b510 b511)))) (s 110 (s 129 b512 (s 126 b513 (s 114 b514 (s 138 b515 (s 132 (s 131 b516 b517) b518))))) (s 100 (s 126 b519 b520) (s 130 (s 65 (s 99 b521 b522) (s 55 (s 126 b523 (s 99 b524 (s 123 b525 b526))) (s 70 (s 155 b527 b528) (s 80 (s 155 b529 b530) (s 155 b531 b532))))) (s 140 (s 70 b533 (s 65 b534 b535)) (s 155 b536 b537))))))))) (s 129 (s 127 (s 95 b538 (s 155 (s 151 b539 (s 88 b540 b541)) (s 140 b542 (s 120 b543 (s 100 b544 (s 130 (s 85 b545 (s 75 b546 (s 65 b547 b548))) b549)))))) (s 133 (s 107 b550 (s 87 b551 (s 77 b552 (s 92 b553 (s 112 b554 b555))))) (s 103 (s 107 b556 (s 92 b557 (s 112 b558 (s 122 b559 (s 72 b560 b561))))) (s 91 (s 112 (s 138 b562 b563) (s 118 (s 77 b564 b565) (s 136 b566 (s 130 (s 151 b567 (s 157 b568 (s 181 b569 b570))) b571)))) (s 85 (s 118 (s 87 b572 b573) (s 130 b574 b575)) (s 73 (s 151 b576 b577) b578)))))) (s 137 (s 85 (s 81 (s 133 b579 (s 139 b580 (s 151 b581 (s 163 b582 (s 175 b583 b584))))) (s 91 (s 135 b585 (s 141 b586 (s 159 b587 (s 171 b588 (s 165 b589 b590))))) (s 61 (s 135 b591 (s 141 b592 (s 159 b593 (s 183 b594 (s 171 b595 b596))))) (s 96 (s 151 b597 (s 75 b598 b599)) (s 86 (s 131 b600 b601) (s 76 (s 131 b602 (s 151 b603 b604)) (s 116 (s 56 b605 b606) b607))))))) (s 127 (s 120 b608 (s 130 b609 (s 125 b610 (s 140 b611 (s 100 b612 b613))))) (s 91 (s 99 b614 (s 120 (s 130 b615 b616) (s 141 (s 151 b617 (s 157 b618 (s 109 b619 (s 103 b620 b621)))) (s 148 (s 135 b622 b623) (s 64 (s 169 b624 b625) b626))))) (s 103 (s 141 b627 (s 99 b628 (s 92 b629 (s 78 b630 (s 148 b631 b632))))) (s 109 (s 75 b633 (s 135 b634 (s 65 b635 (s 55 b636 (s 95 b637 b638))))) (s 79 (s 133 b639 (s 157 b640 (s 169 (s 112 b641 b642) (s 139 b643 (s 151 b644 b645))))) (s 73 (s 112 b646 (s 118 b647 (s 94 b648 b649))) (s 133 b650 b651)))))))) (s 153 (s 127 (s 65 (s 103 b652 (s 61 b653 (s 91 b654 b655))) (s 73 (s 95 b656 (s 125 b657 b658)) (s 57 (s 95 b659 (s 125 b660 b661)) (s 49 (s 95 b662 (s 125 b663 (s 155 b664 b665))) (s 95 b666 (s 125 b667 (s 90 b668 b669))))))) (s 109 (s 135 b670 (s 75 b671 (s 95 b672 b673))) (s 91 (s 112 b674 (s 107 b675 (s 87 b676 (s 132 (s 57 b677 b678) (s 142 b679 b680))))) (s 103 (s 107 b681 (s 147 b682 (s 131 b683 (s 139 b684 (s 133 b685 b686))))) (s 79 (s 112 b687 (s 118 b688 (s 124 b689 b690))) (s 73 (s 112 b691 (s 118 b692 b693)) (s 61 b694 (s 133 b695 b696)))))))) (s 81 (s 133 (s 77 b697 (s 92 b698 (s 112 b699 (s 122 (s 47 b700 b701) (s 132 (s 57 b702 b703) b704))))) (s 125 (s 91 b705 b706) (s 109 (s 107 (s 135 b707 b708) (s 147 b709 (s 57 b710 (s 47 b711 (s 167 b712 b713))))) (s 141 (s 103 b714 (s 139 b715 (s 151 b716 (s 91 b717 b718)))) (s 101 b719 (s 103 (s 77 b720 (s 107 b721 b722)) (s 91 (s 107 b723 (s 77 b724 b725)) (s 79 b726 (s 85 b727 b728))))))))) (s 161 (s 57 (s 133 (s 116 b729 (s 74 b730 (s 123 b731 (s 130 b732 b733)))) (s 125 b734 (s 101 b735 (s 149 (s 91 b736 b737) b738)))) (s 65 (s 87 (s 85 b739 b740) (s 107 (s 141 b741 b742) (s 147 b743 (s 157 (s 112 b744 b745) (s 27 b746 b747))))) (s 73 (s 87 (s 133 b748 b749) (s 107 b750 (s 147 b751 (s 37 b752 (s 157 (s 92 b753 b754) b755))))) (s 41 (s 87 (s 109 b756 b757) (s 107 (s 75 b758 (s 85 b759 b760)) (s 147 b761 (s 157 (s 112 b762 (s 92 b763 (s 72 b764 b765))) (s 177 b766 b767))))) (s 87 b768 (s 107 b769 (s 147 b770 (s 157 b771 (s 37 b772 (s 167 b773 b774)))))))))) (s 73 (s 125 (s 193 b775 (s 169 (s 141 b776 b777) b778)) (s 133 (s 169 b779 (s 185 (s 138 b780 b781) b782)) (s 141 (s 169 (s 123 b783 b784) (s 185 (s 127 b785 (s 151 b786 b787)) (s 177 (s 127 b788 (s 151 b789 (s 139 b790 b791))) (s 127 b792 (s 157 b793 b794))))) (s 109 (s 169 b795 (s 149 b796 b797)) (s 149 (s 169 (s 123 b798 b799) (s 177 (s 127 b800 (s 151 b801 b802)) (s 193 (s 147 b803 (s 123 b804 b805)) (s 127 b806 (s 151 b807 b808))))) b809))))) (s 65 (s 185 (s 133 (s 107 b810 (s 127 b811 (s 87 b812 b813))) (s 109 (s 107 b814 b815) (s 141 (s 127 b816 b817) (s 149 (s 103 b818 b819) b820)))) (s 177 (s 109 (s 107 b821 (s 127 b822 (s 112 b823 (s 122 b824 b825)))) (s 133 (s 127 b826 (s 141 b827 b828)) (s 125 b829 (s 141 b830 (s 149 (s 85 b831 (s 103 b832 b833)) b834))))) (s 109 (s 127 b835 (s 107 b836 b837)) (s 133 (s 123 b838 (s 95 b839 (s 88 b840 (s 130 b841 b842)))) (s 125 b843 (s 141 (s 127 b844 b845) b846)))))) (s 57 (s 169 (s 109 (s 71 b847 b848) (s 125 b849 (s 133 (s 123 b850 b851) (s 141 b852 b853)))) (s 125 b854 (s 133 (s 85 b855 b856) (s 141 (s 127 b857 (s 139 b858 b859)) (s 109 b860 b861))))) (s 133 b862 (s 125 b863 (s 141 (s 127 b864 (s 103 b865 (s 139 b866 b867))) (s 101 b868 b869))))))))))))) (s 109 (s 123 (s 89 (s 122 (s 75 b870 b871) (s 127 b872 (s 87 b873 (s 107 b874 (s 92 b875 (s 132 b876 b877)))))) (s 65 (s 107 (s 135 b878 b879) (s 131 (s 97 b880 b881) (s 149 (s 122 b882 b883) (s 155 b884 (s 83 b885 b886))))) (s 83 (s 145 (s 149 b887 (s 161 b888 (s 173 b889 b890))) (s 129 b891 (s 81 b892 (s 97 b893 b894)))) (s 71 (s 73 (s 155 b895 b896) (s 129 b897 (s 81 (s 107 b898 b899) (s 41 b900 (s 57 (s 177 b901 b902) b903))))) (s 107 (s 81 b904 (s 73 b905 b906)) (s 59 (s 143 b907 b908) (s 131 (s 53 b909 b910) b911))))))) (s 120 (s 127 (s 126 (s 137 b912 b913) (s 86 b914 (s 94 b915 (s 78 b916 b917)))) (s 135 (s 107 (s 129 b918 b919) (s 137 b920 (s 97 b921 b922))) (s 137 (s 111 (s 91 b923 (s 139 b924 b925)) (s 91 b926 (s 107 b927 b928))) (s 129 (s 143 b929 b930) (s 133 b931 (s 139 (s 132 b932 (s 126 b933 (s 130 b934 b935))) b936)))))) (s 118 (s 135 (s 137 (s 91 b937 (s 131 b938 b939)) (s 131 (s 97 b940 b941) (s 89 b942 (s 149 b943 (s 95 b944 b945))))) (s 129 (s 95 b946 (s 131 b947 b948)) (s 131 (s 126 b949 (s 138 b950 b951)) (s 139 b952 (s 133 b953 (s 126 b954 b955)))))) (s 122 (s 111 (s 127 b956 (s 137 (s 130 b957 b958) (s 139 b959 (s 141 b960 (s 145 b961 b962))))) (s 129 (s 131 (s 145 b963 b964) (s 91 b965 (s 103 b966 (s 127 b967 (s 95 b968 b969))))) (s 132 (s 131 (s 145 b970 b971) (s 139 b972 b973)) (s 126 (s 127 b974 (s 131 (s 141 b975 b976) (s 139 (s 103 b977 b978) b979))) (s 108 (s 127 b980 (s 131 b981 b982)) (s 127 b983 (s 131 b984 b985))))))) (s 116 (s 127 (s 135 b986 (s 129 b987 (s 132 b988 (s 126 b989 b990)))) (s 129 (s 95 b991 (s 131 b992 (s 107 b993 b994))) (s 131 (s 97 b995 (s 132 b996 (s 107 b997 (s 137 b998 b999)))) (s 124 b1000 (s 126 (s 135 b1001 b1002) (s 135 b1003 b1004)))))) (s 124 (s 131 (s 132 (s 98 b1005 b1006) (s 108 b1007 (s 126 b1008 (s 129 b1009 b1010)))) (s 127 (s 135 b1011 b1012) (s 111 b1013 (s 135 (s 107 (s 126 b1014 b1015) (s 91 b1016 (s 75 b1017 b1018))) (s 129 b1019 (s 137 (s 107 b1020 (s 143 b1021 b1022)) b1023)))))) (s 127 (s 112 (s 126 b1024 b1025) b1026) (s 111 (s 131 b1027 (s 137 (s 155 b1028 b1029) b1030)) (s 135 b1031 (s 139 b1032 b1033)))))))))) (s 111 (s 127 (s 137 (s 100 (s 77 b1034 (s 65 b1035 b1036)) (s 94 (s 83 b1037 b1038) (s 88 b1039 (s 103 b1040 (s 91 (s 70 b1041 (s 90 b1042 b1043)) (s 112 b1044 b1045)))))) (s 145 (s 89 (s 88 b1046 b1047) (s 101 b1048 (s 83 (s 149 b1049 (s 131 b1050 b1051)) (s 107 (s 73 b1052 b1053) (s 131 b1054 (s 125 (s 99 b1055 b1056) (s 155 b1057 b1058))))))) (s 153 (s 89 b1059 (s 125 (s 73 b1060 (s 49 b1061 b1062)) (s 131 (s 155 b1063 b1064) (s 155 b1065 (s 107 b1066 b1067))))) (s 89 (s 125 b1068 (s 149 b1069 b1070)) (s 73 b1071 (s 65 (s 125 b1072 (s 133 b1073 (s 141 b1074 (s 169 b1075 b1076)))) (s 169 b1077 b1078))))))) (s 137 (s 91 (s 125 (s 145 b1079 (s 133 b1080 (s 169 b1081 b1082))) (s 123 b1083 (s 122 (s 145 b1084 b1085) (s 116 b1086 (s 120 (s 133 b1087 (s 130 b1088 b1089)) (s 134 b1090 (s 99 b1091 (s 106 b1092 b1093)))))))) (s 103 (s 125 (s 99 b1094 (s 155 b1095 (s 123 b1096 b1097))) (s 123 (s 145 b1098 b1099) (s 116 b1100 (s 122 b1101 (s 126 (s 100 b1102 b1103) b1104))))) (s 100 (s 139 b1105 (s 133 b1106 (s 145 (s 79 b1107 (s 73 b1108 b1109)) (s 151 b1110 b1111)))) (s 112 (s 145 (s 122 b1112 (s 125 b1113 b1114)) (s 139 b1115 (s 133 b1116 b1117))) (s 94 (s 133 b1118 (s 139 b1119 (s 151 b1120 b1121))) (s 88 (s 133 b1122 b1123) (s 73 (s 157 b1124 b1125) (s 79 b1126 (s 67 b1127 b1128))))))))) (s 133 (s 107 (s 145 b1129 (s 73 b1130 (s 153 b1131 (s 65 b1132 (s 161 b1133 b1134))))) (s 112 (s 125 (s 103 b1135 b1136) (s 123 b1137 (s 128 b1138 (s 124 b1139 b1140)))) (s 92 (s 123 b1141 (s 124 b1142 (s 120 b1143 (s 125 b1144 b1145)))) (s 132 (s 145 b1146 (s 161 b1147 (s 81 b1148 (s 73 b1149 (s 65 b1150 b1151))))) (s 142 (s 77 b1152 (s 87 b1153 (s 72 b1154 (s 125 b1155 b1156)))) (s 87 (s 157 b1157 (s 147 b1158 b1159)) (s 147 (s 77 b1160 b1161) b1162))))))) (s 125 (s 145 (s 112 (s 67 b1163 (s 91 b1164 (s 85 b1165 (s 103 b1166 b1167)))) (s 107 b1168 (s 92 b1169 (s 87 b1170 (s 122 (s 91 b1171 b1172) (s 132 (s 67 b1173 (s 57 b1174 b1175)) b1176)))))) (s 151 (s 89 b1177 (s 81 b1178 (s 153 b1179 (s 65 b1180 (s 73 (s 107 b1181 b1182) b1183))))) (s 103 (s 142 (s 73 b1184 (s 169 b1185 b1186)) (s 130 b1187 b1188)) (s 91 (s 169 b1189 (s 181 b1190 (s 163 b1191 b1192))) (s 85 (s 169 b1193 b1194) (s 79 b1195 b1196)))))) (s 123 (s 145 (s 107 b1197 (s 131 b1198 (s 149 b1199 (s 143 b1200 (s 155 b1201 b1202))))) (s 149 b1203 (s 141 b1204 b1205))) (s 141 (s 124 (s 91 b1206 (s 77 b1207 (s 112 b1208 (s 87 b1209 b1210)))) (s 116 b1211 (s 120 b1212 (s 122 (s 91 b1213 (s 112 b1214 (s 94 b1215 b1216))) b1217)))) (s 131 (s 145 (s 124 b1218 (s 116 b1219 (s 120 b1220 (s 122 b1221 b1222)))) (s 149 b1223 (s 101 b1224 (s 139 b1225 b1226)))) (s 139 (s 145 (s 120 b1227 (s 124 b1228 (s 126 b1229 b1230))) (s 149 (s 120 b1231 (s 122 b1232 (s 124 (s 95 b1233 b1234) b1235))) (s 101 b1236 (s 124 b1237 (s 122 b1238 b1239))))) (s 145 (s 120 b1240 (s 126 b1241 (s 122 b1242 b1243))) (s 149 b1244 (s 101 b1245 (s 96 b1246 b1247)))))))))))) (s 123 (s 110 (s 91 (s 137 (s 143 b1248 (s 87 b1249 (s 79 b1250 (s 135 b1251 b1252)))) (s 112 b1253 (s 87 (s 145 b1254 b1255) (s 77 (s 145 b1256 b1257) (s 132 b1258 b1259))))) (s 112 (s 86 (s 73 b1260 (s 67 b1261 b1262)) (s 81 b1263 (s 126 (s 137 b1264 (s 145 b1265 b1266)) (s 106 (s 73 b1267 b1268) b1269)))) (s 94 (s 87 b1270 (s 137 b1271 (s 122 b1272 (s 132 b1273 b1274)))) (s 100 (s 87 b1275 (s 92 b1276 (s 122 b1277 (s 132 b1278 b1279)))) (s 88 (s 87 b1280 (s 122 b1281 (s 92 b1282 b1283))) (s 118 (s 79 b1284 (s 73 b1285 b1286)) (s 106 (s 73 (s 133 b1287 (s 137 b1288 b1289)) (s 79 b1290 (s 67 b1291 (s 61 b1292 b1293)))) (s 124 b1294 b1295)))))))) (s 112 (s 125 (s 91 (s 71 b1296 b1297) (s 103 (s 106 b1298 b1299) (s 79 (s 89 b1300 b1301) (s 97 b1302 (s 133 b1303 (s 73 b1304 (s 139 b1305 b1306))))))) (s 137 (s 91 (s 106 b1307 (s 99 b1308 b1309)) (s 141 (s 127 b1310 b1311) (s 81 (s 135 b1312 b1313) (s 61 (s 106 b1314 (s 126 b1315 b1316)) (s 171 b1317 (s 161 (s 86 b1318 b1319) b1320)))))) (s 149 (s 95 (s 126 b1321 b1322) (s 65 (s 103 b1323 (s 87 b1324 (s 135 b1325 (s 151 b1326 (s 127 b1327 b1328))))) (s 135 (s 81 b1329 b1330) (s 145 (s 87 b1331 (s 83 b1332 (s 107 b1333 (s 89 b1334 (s 77 b1335 b1336))))) (s 155 b1337 (s 165 b1338 (s 185 b1339 b1340))))))) (s 129 (s 143 b1341 (s 140 b1342 b1343)) (s 133 (s 140 (s 95 b1344 b1345) (s 146 (s 95 b1346 b1347) (s 116 b1348 b1349))) (s 141 (s 143 b1350 (s 155 b1351 (s 107 b1352 (s 95 b1353 b1354)))) (s 145 (s 143 (s 91 b1355 (s 151 b1356 (s 71 b1357 (s 51 b1358 (s 61 b1359 b1360))))) (s 155 b1361 (s 161 (s 140 b1362 (s 128 b1363 (s 116 b1364 b1365))) (s 107 b1366 (s 95 b1367 b1368))))) b1369))))))) (s 118 (s 137 (s 135 (s 91 b1370 (s 157 b1371 (s 145 b1372 b1373))) (s 95 (s 126 b1374 (s 81 b1375 b1376)) (s 120 (s 79 b1377 b1378) (s 125 (s 103 b1379 b1380) (s 140 (s 127 b1381 (s 92 b1382 b1383)) (s 100 (s 126 b1384 b1385) (s 145 b1386 b1387))))))) (s 97 (s 125 (s 135 b1388 (s 87 b1389 (s 79 b1390 b1391))) (s 131 (s 129 b1392 (s 145 b1393 b1394)) (s 107 b1395 (s 155 b1396 b1397)))) (s 127 (s 145 (s 149 b1398 (s 155 b1399 b1400)) (s 129 b1401 (s 89 b1402 (s 73 b1403 b1404)))) (s 107 (s 133 b1405 (s 73 b1406 (s 67 b1407 (s 61 b1408 b1409)))) (s 122 (s 145 (s 144 b1410 (s 138 b1411 b1412)) (s 133 b1413 (s 157 b1414 (s 139 b1415 b1416)))) (s 92 (s 157 b1417 (s 147 b1418 (s 162 b1419 (s 167 b1420 b1421)))) (s 87 (s 157 b1422 (s 162 b1423 (s 147 b1424 (s 145 b1425 b1426)))) (s 147 (s 72 b1427 b1428) (s 79 b1429 b1430))))))))) (s 114 (s 97 (s 125 b1431 (s 130 b1432 (s 100 b1433 b1434))) (s 91 (s 127 b1435 (s 122 b1436 b1437)) (s 100 (s 127 b1438 (s 92 b1439 (s 122 b1440 (s 87 b1441 b1442)))) (s 106 (s 92 b1443 (s 87 b1444 (s 127 b1445 b1446))) (s 88 (s 130 b1447 b1448) (s 130 b1449 (s 136 b1450 b1451))))))) (s 116 (s 124 (s 90 b1452 (s 95 b1453 (s 100 b1454 b1455))) (s 136 (s 90 b1456 (s 138 b1457 b1458)) (s 127 (s 106 b1459 (s 94 b1460 b1461)) (s 133 (s 94 b1462 (s 106 b1463 b1464)) (s 106 (s 145 (s 132 b1465 b1466) b1467) (s 103 b1468 b1469)))))) (s 107 (s 120 (s 103 b1470 (s 97 b1471 b1472)) (s 97 b1473 (s 103 b1474 b1475))) (s 137 (s 133 b1476 (s 127 b1477 (s 139 b1478 b1479))) (s 127 b1480 (s 97 b1481 (s 87 (s 162 b1482 (s 129 b1483 b1484)) (s 122 b1485 (s 132 b1486 b1487)))))))))))) (s 107 (s 120 (s 118 (s 137 (s 91 b1488 b1489) (s 125 b1490 (s 127 b1491 (s 135 b1492 b1493)))) (s 124 (s 106 b1494 (s 98 b1495 (s 78 b1496 b1497))) (s 106 (s 129 (s 145 b1498 (s 127 b1499 (s 139 b1500 b1501))) (s 125 b1502 (s 137 (s 87 b1503 b1504) (s 127 b1505 (s 135 b1506 b1507))))) (s 103 (s 130 b1508 (s 142 b1509 b1510)) (s 97 (s 130 b1511 b1512) (s 91 (s 130 (s 129 b1513 b1514) b1515) b1516)))))) (s 118 (s 135 (s 145 (s 78 b1517 (s 141 b1518 (s 87 b1519 b1520))) (s 89 (s 133 b1521 b1522) (s 133 b1523 (s 137 (s 131 b1524 b1525) (s 153 (s 75 b1526 (s 131 b1527 b1528)) (s 141 b1529 (s 125 b1530 (s 149 b1531 b1532)))))))) (s 126 (s 125 b1533 (s 133 b1534 (s 127 b1535 (s 131 b1536 b1537)))) (s 138 (s 125 (s 91 b1538 b1539) (s 137 b1540 (s 127 b1541 (s 131 b1542 b1543)))) (s 114 (s 133 b1544 (s 125 b1545 b1546)) (s 108 (s 127 b1547 (s 131 b1548 b1549)) b1550))))) (s 114 (s 125 (s 91 b1551 (s 97 b1552 (s 112 b1553 (s 106 (s 129 b1554 b1555) b1556)))) (s 127 (s 130 (s 129 b1557 b1558) (s 145 (s 80 b1559 b1560) (s 95 b1561 (s 90 b1562 b1563)))) (s 129 (s 95 b1564 (s 130 (s 103 b1565 (s 97 b1566 b1567)) (s 80 b1568 (s 90 b1569 b1570)))) (s 131 (s 130 b1571 b1572) (s 137 (s 128 b1573 b1574) b1575))))) (s 116 (s 129 (s 97 b1576 (s 91 b1577 (s 127 b1578 (s 133 b1579 b1580)))) (s 127 (s 126 b1581 (s 132 b1582 b1583)) (s 131 (s 133 b1584 (s 145 b1585 b1586)) (s 137 (s 124 b1587 (s 126 b1588 b1589)) (s 133 (s 126 b1590 b1591) (s 145 b1592 b1593)))))) (s 112 (s 126 (s 125 b1594 (s 135 b1595 (s 129 b1596 (s 127 b1597 (s 133 b1598 b1599))))) (s 125 (s 132 b1600 b1601) (s 122 (s 129 b1602 b1603) (s 124 b1604 (s 138 b1605 b1606))))) (s 127 (s 126 b1607 (s 141 b1608 b1609)) (s 133 (s 130 b1610 (s 95 b1611 (s 88 b1612 (s 67 b1613 (s 74 b1614 b1615))))) (s 129 (s 130 b1616 (s 124 b1617 (s 106 b1618 b1619))) (s 125 (s 91 b1620 b1621) (s 135 (s 145 (s 141 b1622 (s 106 b1623 b1624)) (s 153 b1625 b1626)) b1627)))))))))) (s 127 (s 112 (s 99 (s 101 b1628 (s 137 (s 91 b1629 b1630) (s 143 b1631 (s 95 b1632 (s 83 b1633 (s 89 b1634 b1635)))))) (s 101 (s 138 b1636 (s 132 b1637 (s 126 b1638 b1639))) (s 103 (s 129 b1640 (s 135 b1641 (s 126 b1642 b1643))) b1644))) (s 114 (s 97 (s 125 b1645 (s 143 b1646 (s 137 b1647 (s 83 b1648 (s 155 b1649 b1650))))) (s 103 (s 137 b1651 (s 129 b1652 (s 141 b1653 (s 133 b1654 (s 145 (s 131 b1655 b1656) (s 149 (s 89 b1657 b1658) b1659)))))) (s 99 (s 91 b1660 (s 85 b1661 (s 88 b1662 (s 100 b1663 b1664)))) b1665))) (s 118 (s 101 (s 129 (s 95 b1666 b1667) (s 126 (s 137 b1668 (s 145 b1669 b1670)) (s 120 (s 137 b1671 b1672) (s 138 (s 95 b1673 (s 130 b1674 b1675)) b1676)))) (s 99 (s 125 b1677 (s 131 b1678 (s 95 b1679 (s 89 b1680 b1681)))) (s 97 (s 131 b1682 (s 83 b1683 (s 137 b1684 (s 125 b1685 b1686)))) (s 103 (s 129 b1687 (s 141 b1688 (s 137 b1689 (s 149 b1690 b1691)))) b1692)))) (s 108 (s 122 (s 88 b1693 (s 97 b1694 b1695)) (s 116 (s 90 b1696 b1697) b1698)) (s 116 (s 97 (s 126 b1699 (s 120 b1700 b1701)) (s 103 (s 126 b1702 (s 120 b1703 b1704)) (s 99 (s 126 b1705 (s 78 b1706 b1707)) (s 101 (s 91 b1708 (s 83 b1709 b1710)) b1711)))) (s 97 b1712 (s 103 b1713 (s 99 b1714 (s 101 (s 67 b1715 b1716) b1717))))))))) (s 125 (s 95 (s 112 (s 135 b1718 (s 132 b1719 (s 114 b1720 b1721))) (s 114 (s 118 b1722 (s 106 b1723 b1724)) (s 116 (s 101 b1725 (s 56 b1726 b1727)) (s 118 (s 87 b1728 (s 122 b1729 (s 77 b1730 (s 92 b1731 b1732)))) b1733)))) (s 99 (s 116 (s 97 b1734 (s 103 b1735 (s 85 b1736 b1737))) (s 114 (s 97 b1738 b1739) (s 118 (s 97 b1740 (s 92 b1741 (s 122 b1742 b1743))) (s 108 b1744 (s 120 b1745 (s 91 b1746 (s 85 b1747 (s 97 b1748 b1749)))))))) (s 103 (s 112 (s 132 (s 91 b1750 (s 155 b1751 (s 163 b1752 b1753))) (s 135 (s 137 b1754 b1755) (s 129 (s 139 b1756 (s 159 b1757 (s 163 b1758 b1759))) (s 139 b1760 (s 143 b1761 b1762))))) (s 116 (s 132 b1763 (s 137 (s 91 b1764 b1765) (s 97 b1766 (s 122 b1767 (s 142 b1768 b1769))))) (s 118 (s 137 (s 139 b1770 b1771) (s 122 b1772 (s 142 (s 144 b1773 (s 158 b1774 b1775)) (s 152 b1776 (s 97 b1777 b1778))))) (s 108 b1779 (s 120 b1780 (s 132 b1781 (s 126 b1782 (s 129 b1783 (s 135 b1784 b1785))))))))) (s 97 (s 131 (s 116 b1786 (s 120 b1787 (s 118 b1788 b1789))) (s 135 (s 91 b1790 (s 75 b1791 b1792)) (s 91 (s 143 b1793 (s 139 b1794 (s 147 b1795 b1796))) (s 87 (s 139 b1797 (s 143 b1798 b1799)) b1800)))) (s 91 (s 112 b1801 b1802) (s 87 b1803 (s 131 b1804 b1805))))))) (s 129 (s 103 (s 112 (s 137 (s 135 b1806 b1807) (s 143 b1808 (s 149 b1809 b1810))) (s 114 (s 97 b1811 (s 87 b1812 (s 122 b1813 (s 67 b1814 b1815)))) (s 118 (s 137 (s 91 b1816 (s 84 b1817 b1818)) (s 97 b1819 (s 87 b1820 (s 122 b1821 (s 92 b1822 b1823))))) (s 120 b1824 (s 122 b1825 b1826))))) (s 101 (s 91 (s 112 b1827 (s 114 b1828 b1829)) (s 139 (s 114 b1830 b1831) (s 133 b1832 (s 151 b1833 b1834)))) (s 112 (s 143 b1835 (s 135 b1836 (s 151 b1837 (s 139 b1838 b1839)))) (s 116 (s 97 b1840 b1841) (s 118 (s 97 b1842 (s 122 b1843 b1844)) (s 120 b1845 b1846)))))) (s 131 (s 101 (s 114 (s 91 b1847 (s 118 b1848 b1849)) (s 118 (s 126 b1850 (s 120 b1851 (s 138 b1852 b1853))) (s 120 b1854 b1855))) (s 114 (s 87 b1856 (s 122 (s 133 b1857 b1858) b1859)) (s 116 (s 137 (s 85 b1860 b1861) (s 132 b1862 (s 97 b1863 (s 87 b1864 b1865)))) (s 118 (s 141 b1866 (s 137 (s 126 b1867 b1868) (s 149 b1869 (s 145 b1870 b1871)))) (s 120 (s 106 b1872 b1873) (s 122 (s 108 b1874 b1875) b1876)))))) (s 120 (s 91 b1877 (s 139 b1878 (s 99 b1879 (s 155 (s 67 b1880 b1881) b1882)))) (s 116 (s 155 b1883 b1884) (s 114 (s 122 b1885 b1886) (s 112 (s 122 b1887 (s 124 b1888 b1889)) (s 122 (s 108 b1890 b1891) b1892)))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H2 :=
  OMA.AP216.finish OMA.AP216.closed_root
