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




def initR : Nat := 0x300000000000000000000000000
def initB : Nat := 0x220040000000000000000000000000
def palCh0 : Nat := 0xafb3abb437aaa83834acada939a77340a436a6a53c3ea1a0353b3aa33d4170a23f9f4577796e7a6f9e9a99727d44748c6d46787b617c4d8b509d847e624393646342989b8196496c485f8065879551866b859157924a544e895e4b605647839c82975a5c8d944c538e8890585b5d59558f4f8a52
def palNc0 : Nat := 0xa83437acab38a9ada4393c353b73a7a545a03ea64036a1413d3a3f70a29f9aa3799e998c446d727446434d7a509d6e6f77484296787c98499c7d614a514b7e9b93646b957b8b6391629254476c4e8665815684575f5a4c87828d5c60808e89599488855e5897908355534f5d5b8f528a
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H3 := by
  intro c h102 h113 h104 h117 h105 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 105 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h104
    · exact h105
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
theorem b0:Impossible (0x8000c0004300010000000000000000000000,0x220040000000000000000000000000):=k 9 5 8 0xc4acdf26db5984cf840d72749025a5498d402a500829b10f3
theorem b1:Impossible (0x8000c0800300010000000000000000000000,0x224040000000000000000000000000):=k 9 6 10 0x99b94abd37083cf92e4c07234cfeb379984b1b04f39ccd19aa362027944ce66e931f49a65f722657858e701b048035b9a8d41a4c3671b4499560a1b679b17635283dccfb85b7159853
theorem b2:Impossible (0x8000c0040300010000000000000000000000,0xa24040000000000000000000000000):=k 9 7 13 0xaa17825a809824abb259b27957e25079bad22057ca6e7c4d52c7a5470b324d5255890f7e48f2c849abc2c1224d49352a49ab0a80b59ae992ec42a558f381acd1204c93154a6eafcd525475933
theorem b3:Impossible (0x8000c0010300010000000000000000000000,0xa64040000000000000000000000000):=k 9 6 11 0x1e34aa1727e1331cda7c32e795723e9abcd6297932525b2e43d1ab95b2b5cbb6429ddaa10a6b34a2a3662419a2490f415d79a90f3
theorem b4:Impossible (0x8000c0000300010000000000000000000000,0xa74040000000000000000000000000):=k 9 6 11 0x16543f0b2042a97b83a51bf04a57c8a1f8bb7cb91f6449c9ead36433a680eb6d56f25e09596241e6edb
theorem b5:Impossible (0x8000c0010300000080000000000000000000,0x220040010000000000000000000000):=k 9 6 10 0xac112a90130815ca9d64b408f283dac54afe6a04ece92c593766807a57acfd3344706a44a95ad6934025093
theorem b6:Impossible (0x8020c0010300000000000000000000000000,0x220040010080000000000000000000):=k 9 5 7 0x12ca8164a0545be7c9cf2a05e564b270489362c556b
theorem b7:Impossible (0x8000c0010300000000400000000000000000,0x2000220040010080000000000000000000):=k 9 6 11 0x126ade89964a853a28202d125592d028272d12a5a262baf718a99e5a96510e5c6664b0a683
theorem b8:Impossible (0x808000c0010300000000000000000000000000,0x2000220040010080400000000000000000):=k 9 6 10 0x2258f02526c814072c724b58b75a15c0b5a44a0d2bd1af457fdcfb356e390aeb57cd060e369916ed2165caf9bada3d0663bce1c48dddd6f5f25be506e3
theorem b9:Impossible (0x20000008000c0010300000000000000000000000000,0x80002000220040010080400000000000000000):=k 9 6 9 0xed529dbb42472c56a915390ad1266355456bdac220c18ed7292f2c733b4c68e116b0235b4fd39e20d2b
theorem b10:Impossible (0x8000c0010300000000000000000000000000,0x2000080002000220040010080400000000000000000):=k 9 7 14 0x7a4af76ea73123b75cbc5f292f55529dd496b62b57a66293915090c6934528371fa812d0ed3a41a56bb5d8045db85f977b55409aaef1d9c8d0bcc9d90370b267f4eef7aa14934e875fa5c8e9249cd27b42a61c6b35a8da44cc98be669222b3ccb941639c0612995ef56d29cd55cbfa765b
theorem b11:Impossible (0x10008000c0400300000000000000000000000000,0x230040010000000000000000000000):=k 9 6 11 0x10a3e5c10b2928c8de888965e5916624dc6e9c18cd827a50123170cf25448dcc28a90198e558f5add327a1b4e95ac0b
theorem b12:Impossible (0x9000c0400300000000000000000000000000,0x1000000000230040010000000000000000000000):=k 9 4 7 0xbc94a05302c275baaac744cfb203
theorem b13:Impossible (0x18000c0400300000000000000000000000000,0x1000100000230040010000000000000000000000):=k 9 6 11 0x1768e49beb7fa5a6d66d767a5912b452ffa607d1aed6466133de74924dd1cd6e694e330c4b926e44e5817935cd91e803cb
theorem b14:Impossible (0x8000c0400300000000000000000000000000,0x1001100000230040010000000000000000000000):=k 9 7 10 0x59af4b4ff93d4085c8ef0de06da7ecb19bcc8ee33703603b1a25ef354a5f6ba14f83cca53972b818bf4b313b891c866817d09598d56d9e54dd6137ca80ac36bd349a9475b8fd7afb5518925e05933
theorem b15:Impossible (0x8000c0000310000000000000000000000000,0x630040010000000000000000000000):=k 9 6 10 0x18de0fc0db2567c0da3bd079a26e9e9230dae52403122e61b7547baa9d7136e647d251e6c970dcd40537572372eb0b3e6891efbce1477a32592ac2ad4bf2058565980052349a75b33
theorem b16:Impossible (0x8000c1000300400000000000000000000000,0x630050010000000000000000000000):=k 9 6 10 0xc5e572619020123449b2e949caa2ab61b64e047593344ef74a466b2a867cba30fc5819300879f24d40985acd3a2664400084b
theorem b17:Impossible (0x8000c0000300400000000000000000000000,0x1630050010000000000000000000000):=k 9 6 10 0x2d2a9f2e9523e0b9123ad0d004c79ead2cab74a664e1f9964ef3551b5cd74953f6479d96adc82424ccfb0f573b429d0d56a4dbcdb66c77d43acb384159f3
theorem b18:Impossible (0x8004c0000300002000000000000000000000,0x630050410000000000000000000000):=k 9 5 8 0xea57e25b824dcae8b263b3d5bf31cbf33ba3d5e506d0a67ccd5fba33
theorem b19:Impossible (0x8000c0000300002000000000000000000000,0x400630050410000000000000000000000):=k 9 6 13 0x2374a44662648bbb6dd167b74a1c4bc915177a1ded7a7236c758f479a902b6dbb34a8b9c8e19f64fb971b27dcd4a8b9d0c124c2ee159adc26259291ef926600737414c97a949a31f9c3
theorem b20:Impossible (0x8000c0000302000000000000000000000000,0x630050412000000000000000000000):=k 9 5 9 0x38d6636d561e7690665a219cab37257e7c3ecb377e1f04b3525da72d88eb
theorem b21:Impossible (0x8000c0000300000000000000000000000000,0x630052412000000000000000000000):=k 9 6 12 0x6c8134829b48769aa5dac139708510ee44b4ab4ad46971b6b30b8bcd525dd184afcf6998a36c9a56d36d2ccf86a9722ef8b34ccceb9572f55e6a47e5a4e99989663
theorem b22:Impossible (0x8c0001300000000000000000000000000,0x800000220040000000000000000000000000):=k 9 6 9 0x452f51a25950e9d4a8742cc868f73e60c72d4db23dc013048868f72609153a1a64244c66763
theorem b23:Impossible (0x8c0000304000000000000000000000000,0x800000221040000000000000000000000000):=k 9 6 10 0x39498ea01a9158f91930f9aae1d56cbcb2e6c9400484d9367bcc9da8d89cf2d2999caf9293
theorem b24:Impossible (0x408c0000300000000000000000000000000,0x800000221044000000000000000000000000):=k 9 7 10 0xe485fd9a66036ce74ece5472558344f965cc95a82c1db6ac5c158c124c122ac19f325b24a89609b25c60489783f2527aae12a0b957522a735648a9498edb0598ab06c5043cd13e5c93
theorem b25:Impossible (0x28c0000300000000000000000000000000,0x840000221044000000000000000000000000):=k 9 7 12 0x3e618b3499da6c43166c90f284fa68102ac3331e64cc2c06ef393dce4681079a8d42231d9d96d37a99961a964f9266659a593e5b24abcac74979a85c78c5c93352222a7361a818b666034b9c8c54a8c795866e0ac484c4b
theorem b26:Impossible (0x2000008c0000300000000000000000000000000,0x842000221044000000000000000000000000):=k 9 6 10 0x59b87520aa13349f301accca6ccd4bca8e3ec97742153062b24c76c9e2acbcb92dd699201dac4cced26008c9c3149304a33250242763
theorem b27:Impossible (0x8c0000300000000000000000000000000,0x200842000221044000000000000000000000000):=k 9 6 9 0x69349116b1638623cc1665d902f40124c4502743099ad6481333c2cf69edb04cee8659a680939349c6b502b3282683
theorem b28:Impossible (0x2000800c0800300000000000000000000000000,0x800800220040000000000000000000000000):=k 9 5 9 0x456f90d43ae5a544a753d38db8440d402649460568b5784cb8709d33
theorem b29:Impossible (0xa000000c0800300000000000000000000000000,0x880800220040000000000000000000000000):=k 9 4 5 0x2d21b5a9f65068a7b706036a
theorem b30:Impossible (0x2000000c0800300000000000000000000000000,0x800880800220040000000000000000000000000):=k 9 7 12 0x7644fbda4c7a1500f0bb38732d93802b15b27ec9b72e14d4180d6e631405332d9253498a325aa339824298566b50025405312fb9aac2d4be25159844015929378a096092a5a701d6f32a01c13842f84cb3480fab
theorem b31:Impossible (0x8000000c0800300200000000000000000000000,0x200800800220040000000000000000000000000):=k 9 5 9 0x246bd006d87be47035489b91393b23da47e96242934d26c784e36b8b3bd603
theorem b32:Impossible (0x800c0800300200000000000000000000000,0xa00800800220040000000000000000000000000):=k 9 3 3 0xb93cc332494f429a53
theorem b33:Impossible (0xc0800300200000000000000000000000,0xa00880800220040000000000000000000000000):=k 9 7 11 0xab0cb27a24db1bcc51e302982e0eacd3d7da99e9e77029e172ce330aecbaf43cad517136da65840a04f130a76a0a15f574365ec857c4b591d5a53b1af457baa36b25591b54667bea0ad57a929c13
theorem b34:Impossible (0x400c0800300000080000000000000000000,0x200800800220040200000000000000000000000):=k 9 4 7 0x52decc17a3e13a495e226172370815be4cb
theorem b35:Impossible (0x400c0800300000000000000000000000000,0x200800800220040200080000000000000000000):=k 9 7 12 0x5505a182d4db1e05295b6f672ae5c1a919ec79b64d34577b2da94e32b25ae02f827a40ad402625e6558142cad293834e64b5a9808944a5dab1744d52e7cbc28b9d2d15a804dcbc516fcba41465a42238fab
theorem b36:Impossible (0xc0800304000000000000000000000000,0x200840800220040200000000000000000000000):=k 9 6 13 0xd5af491b84539370ad14e8a198fcea26e65fac2edb1da15fcb2cb9dc92b2cd8e47a42b628444c2a14d8a413b2f26d7eba19e150426fab4e82bd0c0825f644f90758796967b33958134b0b
theorem b37:Impossible (0xc0c00300000000000000000000000000,0x200840800220044200000000000000000000000):=k 9 7 12 0xed41a25958b0f320ea0bd64849958b18becd762daa3098f3f387bd76ba46cc296341a15a48342b4939c6d16251118b5acb295f9385b9759b402b04c334b41a65e0d92442beba851971322053552bf9130b72c86bf773aa9928dc88b
theorem b38:Impossible (0xc0801300000000000000000000000000,0x200840800620044200000000000000000000000):=k 9 6 11 0x1d53894243ce93908b7262856b752ad06893a8130b32d2cca8366d9720969053b1a0d0ae485097a4434cbe4e961783
theorem b39:Impossible (0xc0800300000000000000000000000000,0x200840800621044200000000000000000000000):=k 9 6 9 0x392ca61bc272e10f36c9b3f9b6ca63d79964d56e9814fd5fbaab332675dd3485e941e68342b4b099e6cb48d9a0d9024f5c13
theorem b40:Impossible (0x200c8001300000000000000000000000000,0x800800a20040000000000000000000000000):=k 9 4 6 0x26ab02967c0cb52828e463
theorem b41:Impossible (0x200c8004300000000000000000000000000,0x800800a21040000000000000000000000000):=k 9 4 5 0xe45546cb529046304c1f63
theorem b42:Impossible (0x200c8000300000000000000000000000000,0x800800a25040000000000000000000000000):=k 9 7 12 0x194550ea2c63940a3065993bb30bcb354167fd250d02017275db0cc2e185ca99827789cc0acb253095d66ef3e04ce498aa8f241b83167566ae44dc069b00f406379bcdb3dd88c8c997b619a73354a6aae4c19af9416edb
theorem b43:Impossible (0x200c0400300080000000000000000000000,0x800808a20040000000000000000000000000):=k 9 7 11 0x1c96409cf22ecb77c1a8ccbb8986f34ea6c9094999b34e63b669e9d383153675359334dd26cf39ba40f261b77a6958ed72f5365b33a6f94e59f7b61bd90972076f5ea04899af386c15784aba56dc72093
theorem b44:Impossible (0x200c0400b00000000000000000000000000,0x800808a20040080000000000000000000000):=k 9 5 8 0xb3a5248772b5c3a8c953bcd607192f7126a534bcdb80d723625273f57260c0b
theorem b45:Impossible (0x200c0400300000008000000000000000000,0x800808a20840080000000000000000000000):=k 9 6 9 0xe6d30a0c998e7cad257b9610d50834e64a0a5fb057bf4959ad5d639b0e18b9707a4d5682e93b9ead4a50cc80b
theorem b46:Impossible (0x200c0400300800000000000000000000000,0x800808a20840080008000000000000000000):=k 9 5 8 0xeb543b236a0fbbbabb7d12b3483026894e5f724c84ee3b48a4a0bc0a3826ab74b
theorem b47:Impossible (0x200c0400300008000000000000000000000,0x800808a20840880008000000000000000000):=k 9 6 11 0x3cd82f495ae6799967b1c9d048f483e540b026a35e9a5c6d5638d23b34765cb062c4542b0e9e7c16699db3df425605e73
theorem b48:Impossible (0x200c0400300000000000000000000000000,0x800808a20840888008000000000000000000):=k 9 6 9 0x2f247e0bcf9774e795a4c96e107e94efe956779bcb30d9a56058a8a9b3248119f749069ce9692d0d56c32099dccbc19a40bf640bb283de64982e57b1541a425c16a3
theorem b49:Impossible (0x200c0001300000000000000000000000000,0x800808e20040000000000000000000000000):=k 9 6 9 0x8ae18814c233352ae8a56246a75a3744cc19739533c37956a383025a93c554b1e2cc1225c026933b1b33
theorem b50:Impossible (0x200c0000304000000000000000000000000,0x800808e21040000000000000000000000000):=k 9 6 8 0x3b56bfa53814d5449498a8519243507e5b25468c19658940158d09b2458e0e8b2749272f2d06c82660cb9baef77591c326333
theorem b51:Impossible (0x200c0040300010000000000000000000000,0x800808e21044000000000000000000000000):=k 9 5 8 0x2c68104b087bbaa776c8518b91aa890abb3d1c359a247439362d413f57a6335d9933
theorem b52:Impossible (0x200c0008300010000000000000000000000,0x800808e61044000000000000000000000000):=k 9 6 11 0x2aa9b63cd910c4e74cc5b3e187405fac3099bd364a8255a61419a637596e800980d14ef4c79a4ce10a2b0a80b766c931a3
theorem b53:Impossible (0x200c0000300010000000000000000000000,0x800808e69044000000000000000000000000):=k 9 6 10 0x3256bd214cb305cd50b508ccb2e25568d214cc20fc6a528d126eab619d9216e5e95e597d3b964c2537a1ce0dd6c938502482c79c93
theorem b54:Impossible (0x200c0000300200000000000000000000000,0x800808e21044010000000000000000000000):=k 9 7 13 0xaa8824e2325b909152740306694e0ed020aeb42a6d4c06a38309a67808d4d4982a25c2d31c9b7c09c9e0535aa48128c86a774a50639261340862570757a40484c553897caa8c76b92538cb205e5f6459b33
theorem b55:Impossible (0x220c0000300000000000000000000000000,0x800808e21044210000000000000000000000):=k 9 7 12 0x14dc044e4a785bd455fc93994d53b8623a6c92ae24ed2c4f93005a5639c0a73553816c4a35c66a84a21ae9366752572cef23c64b8826c37cbea64b336e6c9422d2192f95fa59884ead6a4b
theorem b56:Impossible (0x200c0000300000000000000000000000000,0x802808e21044210000000000000000000000):=k 9 7 10 0x165488c15927e9eaed385d99b2d2e62aa1895884e54d6a90ab067b4a9aa701525493952a7a528485524f57cb8549242a60db9c25cf3ca8f9f2a4a8e49e2ad785a14f2ba8a37aad5cabe2c93b672b04b5c9603
theorem b57:Impossible (0x1000c0400300020000000000000000000000,0x820800a20040000000000000000000000000):=k 9 5 7 0xe4f11c417670ec505859a8ed5a722f275d84a7ab6ca08cb
theorem b58:Impossible (0x1000c0400320000000000000000000000000,0x820800a20040020000000000000000000000):=k 9 5 8 0x114ee292adf27e9f91b274c4abba2555801d133
theorem b59:Impossible (0x1000c0400300000000000000000000000000,0x820800a20060020000000000000000000000):=k 9 7 10 0x166141966c7d9c1f670eb5f2bf3a4c582ad36a8ba6659c3c2839ca57a6316c931d941d130531a350745813b54539f646680dcb9da44718cd324194d0063eafb365d25bac0be961344994cf12b94e780958bc2d6b
theorem b60:Impossible (0x1000c8000300000000000000000000000000,0x820800e20040000000000000000000000000):=k 9 6 11 0x7b5f87b6ff1edc67454cc09b6f5747d56ae9454c5400505e584d4ab1b0d9a6a60c09e96270b
theorem b61:Impossible (0x1000c0001300000000000000000000000000,0x820808e20040000000000000000000000000):=k 9 4 5 0x2945026ea7505faf576981a25973
theorem b62:Impossible (0x1400c0000300000000000000000000000000,0x820808e21040000000000000000000000000):=k 9 5 11 0x72793d494e8229d666294402eaa1d33c2e49576a6894ac52660cb9a29d233
theorem b63:Impossible (0x1000c0000300000000000000000000000000,0x860808e21040000000000000000000000000):=k 9 6 10 0x1a5b20484e26ad01353ea21bd98a41383fd2800b42e59c27e74b4a899ea05da60a09a33b18a8281013e493722ea7e65934d80274cc2ea4502d09da40b0e5ceeb
theorem b64:Impossible (0x10040c0000300000000000000000000000000,0x920800a20040000000000000000000000000):=k 9 6 12 0x146a3b5e7a3834649a8db1813449718ccd48d4426d18d0260580d6576e94d183eae16ad68a120b
theorem b65:Impossible (0x20040c0000300000000000000000000000000,0x1920800a20040000000000000000000000000):=k 9 5 8 0xc4a33134cd76d0027c9a65161b68fc97a6d36c6058e519679a82dd325d6b
theorem b66:Impossible (0x40c0000300000000000000000000000000,0x3920800a20040000000000000000000000000):=k 9 7 10 0x130b689ab00b9a81156d3302d56ad7d589b8de351974c7969ea465d77670b49980e86953f90b52803e54a68f92d4a0b4ece8695315a963c1b5d97490261731b4cd296569b1ab4d4027d4ecf4b
theorem b67:Impossible (0x40000c0000b00000000000000000000000000,0x924800a20040000000000000000000000000):=k 9 6 9 0x69921510ef36549991152eb754219a65bb6e73b5825dbe6ae0a9f2ad6d01645a3e55261c722476daa4a83b7cb2a92603
theorem b68:Impossible (0x40000c0000320000000000000000000000000,0x924800a20840000000000000000000000000):=k 9 7 12 0xd90246491f90421a047a41106abe7e02e2300695024a849c9301bcd2202c2d3c12245a04c112bc8c067424bb4cfe7996edb04c17ca26e05843b5c8980404ff23c4af8488f20982409bb6d19f360ba13d19a4c7ae93b6df8390276fe8f6b
theorem b69:Impossible (0x40020c0000300800000000000000000000000,0x924800a20860000000000000000000000000):=k 9 5 8 0x53592094e60524f66a341d9bcca83c76da2a33
theorem b70:Impossible (0x40000c0000300800000000000000000000000,0x926800a20860000000000000000000000000):=k 9 7 12 0x9cbb7c022fc827b5c9766ab6f9aedb7d04da763d5aec36b5eedd2e0968b240976ddd216d94201fe4c53008f5f13b2eb12930fe4bb3e4a5eedf2a14db1bd6834749d403b36a6bb6086aece1680ccb
theorem b71:Impossible (0x40800c0000300020000000000000000000000,0x924800a20860800000000000000000000000):=k 9 5 7 0x46ead748edb6a1ad6a210d6b5319811067b70b6b
theorem b72:Impossible (0x200040000c0000300020000000000000000000000,0x9a4800a20860800000000000000000000000):=k 9 5 7 0x4db3bb63daedd5a767b55ad40270b6c6568a13536b
theorem b73:Impossible (0x40000c0000300020000000000000000000000,0x200009a4800a20860800000000000000000000000):=k 9 7 12 0x32d33de9b265c4cf6f73d5b9cdd30b5a851fe27ddd69ee6ceedd4668c018ed5dbf7403974795b676b25c3d29a0c9dbbb95268fc9dabb7e86b3776cd49268ca37b567b85a8cb3c86a6d0cdd0e97afc9813
theorem b74:Impossible (0x8040000c0000300000020000000000000000000,0x924800a20860820000000000000000000000):=k 9 6 9 0xec9114de5b23cb3db65f7a1e603d9a3cba6cda6eec7a266859a76fba40d586d40ed84bccc1186a0f4b
theorem b75:Impossible (0x8040000c0000300000000000000000000000000,0x924800a20860820020000000000000000000):=k 9 6 10 0x8976db47b768776eac9d1bd793450ea745e90eedae9c667b76e951e8723cd1b5091134769a94cd14ae6b7cda9aae58188c68cf6bd1370a00d241d13
theorem b76:Impossible (0x200040000c0000300000000000000000000000000,0x800924800a20860820000000000000000000000):=k 9 6 12 0x46f6a1e3c03ad376ef73456b86d42704ca6c12e9db50db3bd1a803d2d1ba0a61b72b04f67797401a11d30d6af6b35a54bbc26c11db6bb60b80d46dde0029e64afdae8b
theorem b77:Impossible (0x40000c0000300000000000000000000000000,0x20800924800a20860820000000000000000000000):=k 9 5 10 0x1dba816b99e25b3daad324a41334d9ca900536da1b5464a9cba0a7a5bb772b3481d2bbb36b
theorem b78:Impossible (0x10000c4000300000000000000000000000000,0x4924800a20040000000000000000000000000):=k 9 5 9 0xca249432c2c9b8bc009bb3dac592e950b7860e544b01cae1eeb
theorem b79:Impossible (0x4000c4000300000000000000000000000000,0x5924800a20040000000000000000000000000):=k 9 6 11 0x52d74dd01334a91553705f23004e0b0992e80024c36e1cc2d61b414c154d743c9b7b7ca680981353
theorem b80:Impossible (0xc4000300000000000000000000000000,0x5d24800a20040000000000000000000000000):=k 9 7 10 0x1c9dbdf204d1dedf2bacd6f9e3c5db74e96f0e86f24799a779bb39ca0256afd5c349a3c254ae498252b7971b064cc077b68fc769b044b24cd7a92bb48920b06f99ac9992dedeac0a0a990cccb0dbb5c91efc9267a30db344dccba5b742e00f0b
theorem b81:Impossible (0xc0004300000000000000000000000000,0x4924804a20040000000000000000000000000):=k 9 6 9 0xd6c4dfa0cf74ed6168972b4a57bc2a9a1e00d9618099260715b85a3344b56f02767a5813
theorem b82:Impossible (0xc0000300000000000000000000000000,0x4924804a24040000000000000000000000000):=k 9 7 12 0x176d33418d2e224af927cba7a63b0d40929bb6c07ab75b9126a366f76fa2f6e051b35813c26edd7e2d6edd76ed337e50ce84b55a8dd1735daccd192669259bc49bb6ccb749174e2ad32d1830da97951de94e16bd723
theorem b83:Impossible (0x20080400301000080000000000000000000,0x40220040000000000000000000000000):=k 9 7 12 0x365e879c9825cb047652629d96f36cf8a2612f8f6be52ee9425bc5cd09666b6523699d076603ecc32e97f902e61904d968963465dedbda6ce6695edaaaf94c906010b99b635000aa4e639109cb4ddd358b932825e723
theorem b84:Impossible (0x20080400301080000000000000000000000,0x40220040000080000000000000000000):=k 9 4 8 0x4aaf0e8204f09b57887085da8d6594ee83
theorem b85:Impossible (0x20080400301000000000000000000000000,0x40220040080080000000000000000000):=k 9 7 13 0xe345995f6a7297ab058b913dc86908f8e3ce62be76e554d16d1127b2a0934cb27d8e70f335c7accc7a27e5c1ccd9ee69ca370cb71e9325dac2996409320494204b157074d3207b842d546b15566070835a6eb49569c6d566216b
theorem b86:Impossible (0x80400301800400000000000000000000,0x20040220040000000000000000000000000):=k 9 6 10 0x14d4a5c8f79a7a37e8868d35e0961355b96ec74869c16809abc91a8e122413489237e6ea752068334091592db2d0b
theorem b87:Impossible (0x80400301800000000000000000000000,0x20040220040000400000000000000000000):=k 9 7 13 0x99b44b5ed9e99e2b3abe736c562d0680ba9ab44e7091a21e6de4979e902d36c51b721eaa4eabcdb35f36af39cad7da1b34e6a3a9aa1728750cb5f9a7322659aa4e3726bd51d6af39c9b32c97ecb294444e2d375abd38a369ca89efc42b6663
theorem b88:Impossible (0x88400301000000000000000000000000,0x20040220040800000000000000000000000):=k 9 7 12 0x666781485074c8494d13fae0d4ee565aadb3f1992bf1b6a8e2f003350b026acf932b39d27c4e72ecc253ab34179b3c98a48ad18162ae4220b148128bca81e3f15992dc26db55ba53148141643
theorem b89:Impossible (0x480400301020000000000000000000000,0x20048220040800000000000000000000000):=k 9 5 6 0x2f3e7bca10d373bca042551ad2b5ca1ee482ab
theorem b90:Impossible (0x480400321000000000000000000000000,0x20048220040820000000000000000000000):=k 9 4 5 0xd32ae3ddae58a569349423
theorem b91:Impossible (0x480400301000000000000000000000000,0x20048220060820000000000000000000000):=k 9 7 11 0x35be2cf19a35ae4996a35ae46959d338706a538e46a8aaef2e5965c18d270b95a8d74596697a9aad9639aa1ad5990c66dd7f047b226365eb4c88dcb9723007cc86a6532e5a091e24d6e9c832c00d3
theorem b92:Impossible (0x1000080400301000000080000000000000000,0x20448220040800000000000000000000000):=k 9 5 9 0x4a4aa0e6f522bb21a566735ce9c1105a662949495ee3581708d1f3
theorem b93:Impossible (0x1000080400301000000001000000000000000,0x20448220040800000080000000000000000):=k 9 5 12 0x95babca0b3ee979cd0e6cd2ab95a9ce56a8e56cad1672b546e5e304391a783ac91c6863
theorem b94:Impossible (0x1000080400301000000000000400000000000,0x20448220040800000081000000000000000):=k 9 4 6 0x76669e36e89c5260256eb
theorem b95:Impossible (0x1000080400301000000000020000000000000,0x20448220040800000081000400000000000):=k 9 6 10 0x2e468d701aa938a1a02e868f73a5edb2ea396fcf1a3590c968fcce5705ccd75a9c13d670614f2812fdd41a318d3a1a67e139c41f3
theorem b96:Impossible (0x1000080400301000000000000000000000000,0x20448220040800000081020400000000000):=k 9 6 10 0x12a2256db2d37536a6c966adcc45d375aae9b4f934dc6c15b34e66ae12940832de39432c3346b81109a70cba112b5565af3
theorem b97:Impossible (0x80000080400301000000000000000000000000,0x1020448220040800000000000000000000000):=k 9 6 11 0xb4cf4b05729da91c687c020a64b6a9c80b2b751ae4008c68e1d3bc2e5ae62aab9da3431eb39cab7021596794ca840f31976e1413940acc960b65b14f4000b3e2d3
theorem b98:Impossible (0x80400301000000000000000000000000,0x81020448220040800000000000000000000000):=k 9 5 7 0x2cd264509624732cc0689031ae77225ee6cf42c16e8eb3091a82df6a9c0e7cf09ad3
theorem b99:Impossible (0x40080400328000000000000000000000000,0x40220041000000000000000000000000):=k 9 5 8 0x59533c3cc54c51305125811536ceb525a8d120923a562582e04bdf01559bad4ae49cb
theorem b100:Impossible (0x40080401320000000000000000000000000,0x40220049000000000000000000000000):=k 9 6 10 0x1e4819cf3ac9aec5b82536384e6c97024c130a576dc1224c1344506cec6eb54f2b7c31aa58b72cd5c4ab1623
theorem b101:Impossible (0x1040080400320000000000000000000000000,0x40221049000000000000000000000000):=k 9 6 8 0x5589130451aa57325a0cc3b2553759b9689b3ec9e58924df26489785cbd6709216dc7244cc6ad78d9697258f3
theorem b102:Impossible (0x40080400320000000008000000000000000,0x1000040221049000000000000000000000000):=k 9 6 12 0x12d70134886dec64a136d863b07902185a6718b7095c2d9af2b6cc4a1f25afb46cd39fa53b912a6a56635c2b7d66e5a2a072955a31624f3257aa691339e50576b4dab4e4b
theorem b103:Impossible (0x40080400320000000000040000000000000,0x1000040221049000000008000000000000000):=k 9 5 10 0x15708b1c458e413a268a29309cc26a5ee492c483441bf5a0c26a5f240a24fcb12
theorem b104:Impossible (0x40080400320000000000000000000000000,0x1000040221049000000008040000000000000):=k 9 7 9 0x226c026c9251a27d363a1b43cd164ff2fd24364b418e6a6cae0e5669b96b3451003539e65cb45f3d14798aa5e794e6832dd9b395a97f51b80ac4e5accf3b409125acb76136c4ad8125ac93725c73
theorem b105:Impossible (0x1000080400320000400000000000000000000,0x40040220041000000000000000000000000):=k 9 5 7 0x7933df78688c5d517305e544b14bf3e1aa392ccfaeaa34b221d3
theorem b106:Impossible (0x1000080400320020000000000000000000000,0x40040220041000400000000000000000000):=k 9 5 6 0xe538cb4e99cd3a272a9928f21bd94294a4e4b
theorem b107:Impossible (0x3000080400320000000000000000000000000,0x40040220041020400000000000000000000):=k 9 4 8 0x250bc16970788219c709589c8eb64a93
theorem b108:Impossible (0x1000080400320000000100000000000000000,0x2040040220041020400000000000000000000):=k 9 5 9 0x59a24b2521d2a54874fdd73e5aa5483cc99c0db21229229acdb23a12593
theorem b109:Impossible (0x1000080400320000000000000000000000000,0x2040040220041020400100000000000000000):=k 9 6 10 0x1cd4e1d172a492c76fab976cbcde6bb624d7224524960993e3964a42512714ea69d17325a2449d939e72aa48e1d0cd7ee0b4b904ecb01a25ec9ca956b24530e18849a9229d53
theorem b110:Impossible (0x481400320000000000000000000000000,0x1040040220041000000000000000000000000):=k 9 3 4 0x39c3cd2e44ced40b
theorem b111:Impossible (0x4000081400320000000000000000000000000,0x1040440220041000000000000000000000000):=k 9 5 9 0x5cd216a75c4a38f4d06d0f699309d0c77972d00563b6496b
theorem b112:Impossible (0x81400320000000000000000000000000,0x5040440220041000000000000000000000000):=k 9 6 11 0x3aa0d129a6d370aa85472ed3416a9dcd2a62589341b75f64a700b785472e3565b3666b9547c231b65e9942298f1cb8a996a99212e1980d417972fce341784d4bd6938e425c73
theorem b113:Impossible (0x80401320000000000000000000000000,0x1040041220041000000000000000000000000):=k 9 6 9 0x32d1488c4f07c68b15b64eb1c8f22f04e1e204b05c98275fd6834293894b561068872f6b252526e1454d5215e33c8966b604393253accb
theorem b114:Impossible (0x1000000080400320000001000000000000000000,0x1040041221041000000000000000000000000):=k 9 5 7 0xfcfd50056272d6693486bd6b4d2688126e95ce964166a5ee4f6b
theorem b115:Impossible (0x1000000080400320000000000000000000000000,0x1040041221041000001000000000000000000):=k 9 7 10 0x136384358b84b66cbcadd659f2f2f93b982dc8e69344657f5fe68eb9116312196e9d220e4dadd2f5e8425ebc5c9b5e314651cf145b4d811fd6e98e6d6645bb49a2212f5820d8c08cbc5c9b5e5683456ce2432e599b3
theorem b116:Impossible (0x80400320000000000000000000000000,0x1001040041221041000000000000000000000000):=k 9 6 8 0x32db2aae8a8cd14465fd46010832c06d9e2515693a4b32bc6f5bac244bc3d68a65d2ed709f0258b42faceb332c26fd6b92a78dace9c73
theorem b117:Impossible (0x8082400300800000000000000000000000,0x40220061000000000000000000000000):=k 9 5 8 0x2468cb5eaaf5c8cd7266ce48470925b2f0b19b57c9233
theorem b118:Impossible (0x1000082400300800000000000000000000000,0x8040220061000000000000000000000000):=k 9 6 12 0x22c9608da812b4e266c25605e495a6c96ee789b7349a9deaa4ac98edb9a95c91339dbe078e44aca39adc4aaae4846999ee99d272aacc76a0f0b
theorem b119:Impossible (0x82400300800000000000000000000000,0x1008040220061000000000000000000000000):=k 9 5 11 0x41a42af047be12a994e5e949965a58ed12cb98262fc538259d333b1a944c96e56681eb
theorem b120:Impossible (0x82400300200000000000000000000000,0x40220061800000000000000000000000):=k 9 6 9 0xeae426f999e784eb49f0936829c30e1643429ab3352ff9378489392132f93a58531a72365ba8d29e02d8a6836cbe8a47b451e6a0299f3
theorem b121:Impossible (0x82400300080000000000000000000000,0x40220061a00000000000000000000000):=k 9 6 11 0xeb7dd28eb529478137572696ad26e65f56290a664294465b8be4cde2e59e6f678cbd264305a2782dd2e29c80d53307825ceac196843b6afb20e733a4e27640a72ae44cef35423918d3
theorem b122:Impossible (0x82400300400000000000000000000000,0x40220061a80000000000000000000000):=k 9 6 11 0xd6a7711bb52ab6c9e68b8e5cac91713985354d1ee46b53985059fa42bd8c169f2d7ab0a5871daaa4e98f704ea6b54ed4969b468e8b9bad022b016f8ac218234e46a3
theorem b123:Impossible (0x82400300010000000000000000000000,0x40220061e80000000000000000000000):=k 9 6 10 0x116f55cb367c53a8d320ccf101a94f5a724bf5725911129c98a7ac8557d9021013dc87535c214161b3
theorem b124:Impossible (0x82400300002000000000000000000000,0x40220061e90000000000000000000000):=k 9 6 8 0x26699ec7abc429b2d7af52c8b7ba48c87e5a0d5a4b199eb55dd7895226668cbdcbed221967cf2b
theorem b125:Impossible (0x82400300000000000000000000000000,0x40220061e92000000000000000000000):=k 9 6 12 0x635b8a72ca81a6565dd53e214c59ce7e9d840ef14893d263b58b74da5ddc957dd6238666d7763955c91b312e615fcb7ccf3d223460b32ca8cadcb
theorem b126:Impossible (0x10000000a0400300080000000000000000000000,0x42220061000000000000000000000000):=k 9 6 12 0x1a6d5e9449b57852482c8db5788c872ae78829a61f03d56b049b16a3655c8068d5644ed4a84cf1140931c9da507656980cd9a29788121b769b55a93f482b4f58534499d3
theorem b127:Impossible (0x10000000804003000a0000000000000000000000,0x62220061000000000000000000000000):=k 9 6 10 0x1268294ccd26882e68b3b56989d405276a566ccb20412238394cb2477aed5097ba31499cd5a69736755b2d4cd0f73a169ed1d3
theorem b128:Impossible (0x1000800080400300080000000000000000000000,0x62220061020000000000000000000000):=k 9 6 10 0x24d7da24d33ac69aaa03126eb40f3c6e232c79cf32e996625f6a8ba5af53c2ccf309a5342d6eb5573bf1331bc5e99b4d267280fb225e13f9b719e865824cd1e93
theorem b129:Impossible (0x1000000080400300080000000000000000000000,0x800062220061020000000000000000000000):=k 9 6 11 0x2d448b44529b5aadbe2ad41e1026c5fca4cf46ab699a28b02779127a5cf12589e6a9363732a436765a24c068b7caa3a04d36623eadd6bad766f4435d984cb22129a64468d6b
theorem b130:Impossible (0x4040080400300080000000000000000000000,0x1000000042220061000000000000000000000000):=k 9 6 10 0x6355466d8c0990daaa5acb6aba1ed4802c66d1e40cdb1f560af94a664439cdf77a76765d9a34a2d6ab5e6a5246eb6a9cb1052d042c2b
theorem b131:Impossible (0x4000080440300080000000000000000000000,0x1000040042220061000000000000000000000000):=k 9 5 7 0x63216a9681229e2b44cc288b3b52bb4d8aac0b
theorem b132:Impossible (0x5000080400300080000000000000000000000,0x1000040042260061000000000000000000000000):=k 9 6 12 0x5e6a80348e795ab4d8537c88d268e704731154b26f984f505714c06bde5c74a1e35e5cb83b69d84344d310e5558175b507579133
theorem b133:Impossible (0x4000080400300080000000000000000000000,0x1001040042260061000000000000000000000000):=k 9 6 9 0x5af5f6b679b2db59a66c02c28cb589e8460a8124664a1792ed7390540f5995571cdd5c833487ab6f8ab5c69440158a9deeaf4f13afe78905665973
theorem b134:Impossible (0x220080400300080000000000000000000000,0x1004000042220061000000000000000000000000):=k 9 6 9 0x10a1c83fd9d674a3424e4aad76b9098245cc179a4c8e6a48648c1ebd0900225cd60a81275fd98eeecf2d56cd09603
theorem b135:Impossible (0x200080400300080000000000000000000000,0x1004020042220061000000000000000000000000):=k 9 7 13 0xaca224ce9d4a9c451a24d1903404862dd5c84c91dcc18e566460306aaa4c69aaa9755f4a55b6c1a2688932668b931aead36aaa93462a8d605c0df3dd1d90c3bfa6d0ec4855ecb330024f1355919c0d55a94918d643
theorem b136:Impossible (0x20000040080400300082000000000000000000000,0x1004200042220061000000000000000000000000):=k 9 3 4 0x1eb3b484b02b
theorem b137:Impossible (0x22000040080400300080000000000000000000000,0x1004200042220061002000000000000000000000):=k 9 4 7 0x2f6ff2e8e4f04c31b4106d8dcb
theorem b138:Impossible (0x20000040080400300080000000000000000000000,0x3004200042220061002000000000000000000000):=k 9 7 11 0x3ce6487d9862d156812c99d0e449e331a9dd4090c6d176bb9e60a8c38217cd72b54a4de888837c6dd3a1b7bb21df37db445afce7307af955ae897ccf24349e1395104409bacaa96273f50a62ca6bb742c1f65498d3
theorem b139:Impossible (0x20000000080400300080000000000000000000000,0x1004240042220061000000000000000000000000):=k 9 7 13 0xa5260d20df024eb5dba58e7559e71ec8812dd9a0d42dd483d78e1128e3eb9ac173fcbabce0891cbc8998d05eb346886a9aa15008eb9315355f11b931da2446e4c2a01629b42ba0b42312cb98ac5e353b44e3340b21b33
theorem b140:Impossible (0x80020080400300080000000000000000000000,0x21004200042220061000000000000000000000000):=k 9 5 8 0xeb3b5055e4b35a16f54ae4122e7894274a5097739f2b5b8c72ed376b4c3603
theorem b141:Impossible (0x80000080400300080000000000000000000000,0x21004220042220061000000000000000000000000):=k 9 7 10 0x27345dd5096b7489210cd52130060a5242158d01b93ead57b203722577aec81e468c0b848012e2ef4eb593952c7db7cf49e137c8125359acc93e8c866b5c8e972097d6a9f3faa962f6674a25c8d06d5ecc90858d3
theorem b142:Impossible (0x1000080400300080000000000000000000000,0x21084200042220061000000000000000000000000):=k 9 6 11 0x5dbebf494d2de64c15ea7260b378aef2e7f97533176b9fd4ccea639666f31ca3e5f53a59989321bcd264771c80f1260934cf5e23953af8e52ab86615a8d76f1459a94d5690c6b
theorem b143:Impossible (0x80400300080000000000000000000000,0x21085200042220061000000000000000000000000):=k 9 6 8 0x5b551dc86903a724d74a4c0bc1689e18e4cb9c246bc333a58a52725c9aa5c9bc21e4d0279c852d4d11bcdd985603
theorem b144:Impossible (0x20000000080400300024000000000000000000000,0x42220061080000000000000000000000):=k 9 5 9 0x172fca62d63e58a02bfc81e866b4e95475e2d93f769b3b1fe68a58a36b
theorem b145:Impossible (0x20000000080400300004000000000000000000000,0x422200610a0000000000000000000000):=k 9 7 11 0xac4c942e69d6e566b5992dfd6e8e9ee612ccf12e795b650b54d10f935cf364b24a360d92c9766853c1665b52ac62a3719580ef347e658b715b5460b40e792e62ce17195a33fc824d9badf38f32999fe4b9fe529c83c3a69b4f997cd623
theorem b146:Impossible (0x200080400300024000000000000000000000,0x20000000042220061080000000000000000000000):=k 9 5 10 0x6b599c348ee41aa1abc5165c8df34341a75ce6d5675de4d955d782a80a615a24d963
theorem b147:Impossible (0x220080400300004000000000000000000000,0x200000000422200610a0000000000000000000000):=k 9 4 5 0x1503146d0021470a0c10364fe5853
theorem b148:Impossible (0x200080c00300004000000000000000000000,0x200000200422200610a0000000000000000000000):=k 9 5 9 0x2283406b3054183c849a0d0163fcc521649027d892c053c21123
theorem b149:Impossible (0x200080400300004000000000000000000000,0x20000020042a200610a0000000000000000000000):=k 9 7 12 0x10d1db8029e272bd5a699a126bb51b19d48b2c101d5d1b2dc9f56085139f90a08467734707f941358d3450ae20e80164b39597ef321441a2301d4cb22000935555b4dd915499880165fe556c0531ad1843
theorem b150:Impossible (0x80000080400300024000000000000000000000,0x20000200042220061080000000000000000000000):=k 9 5 7 0x26561f18f199c87db6ffb600cb344eb679bb68b4ac52bceab
theorem b151:Impossible (0x80000080400308004000000000000000000000,0x200002000422200610a0000000000000000000000):=k 9 5 8 0x2e529ab6c9284356f0ced0a7e9be7d5d1226ee402b346f99f3
theorem b152:Impossible (0x80000080400300204000000000000000000000,0x200002000422200690a0000000000000000000000):=k 9 5 7 0x33e917564a81e7945cb189c68525eabedcc760f769b26ac713489853
theorem b153:Impossible (0x80000080400300004000000000000000000000,0x200002000422200692a0000000000000000000000):=k 9 6 10 0xf93e5f7a23add034a2e58e346947a3d5ce72bed4b3566f9be56d962b31a4f146791a3168b3df488a34d593b558aa34f0688de24c3348e7c91b8d967e5853
theorem b154:Impossible (0x4000080400300004000800000000000000000,0x20080200042220061080000000000000000000000):=k 9 5 9 0x6b599add11264ba36b3a4732839be66e9af129e8e4813d723
theorem b155:Impossible (0x4000080400300004000002000000000000000,0x20080200042220061080000800000000000000000):=k 9 6 9 0x9974a536f1e78eb7122ad42b1ce42b667eaab42b2e72b6719bb5bed0ac06037e8893a673adb2474aa4e64342fd0c591346e938d4a633409bd723
theorem b156:Impossible (0x4000080400300004000000008000000000000,0x20080200042220061080000802000000000000000):=k 9 5 10 0xd984af653b30a64d102844d26e37a82af9a387bd0538d023a3
theorem b157:Impossible (0x4000080400300004000000000000000000000,0x20080200042220061080000802008000000000000):=k 9 7 10 0x1f9da62c6010b2c5a4159f0b32ceaf93a70ac2bcbe58a4694e66e531281a767235d367b748133e3a7ab55b23c9a415daeca767985882b0b5492db19285679d2614cd6a3310e95e2893857a6c7b405f73
theorem b158:Impossible (0x80400300024000000000000000000000,0x20084200042220061080000000000000000000000):=k 9 4 7 0x58f7ac12751a6cb1de70fd272e436b
theorem b159:Impossible (0x80400300004000000000000000000000,0x200842000422200610a0000000000000000000000):=k 9 7 12 0xaca5776425d33ca26d97ad14581319a07a512d202457c9c3f93a34a393eac1678f9e265962be693ec807ac207bbcf1d9ab3ec88d1a5176ed5164355720922e323019f3851238b3f2405936e44b18d3
theorem b160:Impossible (0x200080400300000000800000000000000000,0x42220061084000000000000000000000):=k 9 7 11 0x2151aeacc1aaadc6c4aa74c7b25c7e59ad9a7ae4b589450cd69d659ebcb234431a48f06a94eea911d648e3462d123beda66e31669b4b27cc76d51a6287c71f56835cc9ef35475a64e8a0efce7ea14c0b
theorem b161:Impossible (0x200080400300020000040000000000000000,0x42220061084000800000000000000000):=k 9 5 7 0x3d6567bd8f94e81b1e5643738c59a52979a5ec053f5ebc29a4a3
theorem b162:Impossible (0x200080400300000000040000000000000000,0x422200610a4000800000000000000000):=k 9 6 12 0x2385d5e78b146397913f516e238406853b1ae6b69d3733c95389a14c44214b1e0c068246f1a78b4299c0ad723dfc868868be79f362d929b429468a7de10ad14698532cf5683
theorem b163:Impossible (0x200080400300020000000000000000000000,0x42220061084000840000000000000000):=k 9 5 9 0x993a2855e63d0e9eb9cf498b99b446498ffd8e349d80a6c93a0524f8bd311d7632b
theorem b164:Impossible (0x200080400300000000000000000000000000,0x422200610a4000840000000000000000):=k 9 6 9 0x7e48ba80a166af2cf964b4f9d595b8ff214b1d6448a93e63454c85664b7cb62ef2adef39cd8f44806e28d564ac053c1c6d63d42a9d0fb8538da3b429f5683
theorem b165:Impossible (0x4000080400300200000800000000000000000,0x200042220061084000000000000000000000):=k 9 6 12 0x590555aa64df08cfa44aa01e6679c6d7014c09bcdbe733ab39ab422285ad13e673648d9800b
theorem b166:Impossible (0x4000080400300020000800000000000000000,0x200042220061284000000000000000000000):=k 9 5 9 0x2242954893a55502edc39dc28b59d02de4d9a35a70cf2f88d568f6b
theorem b167:Impossible (0x4000080400300000000800000000000000000,0x2000422200612a4000000000000000000000):=k 9 6 10 0x42c4834bbba88aadc689366863dc796a93a74b16a93a38c59a247b8252be87a9182da3ed4801e0e57d2239ca73aaf9bcc9cbd6a159ccd63c293cef8f91a4a6ab40e3c648891e8d6b
theorem b168:Impossible (0x4000080400300800000000000000000000000,0x200042220061084000800000000000000000):=k 9 7 10 0x16b13d12fd3d4732507f9c962a878a88d19651822ab7cdf1288344963cdd23ca272f2e8d0b51d9a3cf1060339a15c006d10245e556eb55883a8690aa984dea1125c8c123480494173
theorem b169:Impossible (0x84000080400300020000000000000000000000,0x200042220061884000800000000000000000):=k 9 4 5 0x4cee428ccf721358aab9184da6f5403
theorem b170:Impossible (0x4000080400300020000000000000000000000,0x80200042220061884000800000000000000000):=k 9 7 13 0xbcf56e6cf941255d1ad3050a6c44b73bf5656d9f5da76613529c8dea74d9ec66813b5d94ee66a80ad258876b75a944ce8d69f73dcd53e42b3adab18b58fd27e99dabdeab5a73cfd729ec31b95fab177951a64b80169d33
theorem b171:Impossible (0x4000080400300000000000000000000000000,0x2000422200618a4000800000000000000000):=k 9 6 10 0xe36b6cd159b87550addc6f538dd27c54c8566c5e5659daec47ceaa258cb357887175c2acc1c4d02164f98edeacd695756683
theorem b172:Impossible (0x80400300020000000000000000000000,0x4200042220061084000000000000000000000):=k 9 6 7 0x133b54a24f5a0d1e67921e7a51a103ad999646b9059b74e4d49239ce52a932ff78e2d0a05769bc549ccd9803
theorem b173:Impossible (0x80400300200000000000000000000000,0x42000422200610a4000000000000000000000):=k 9 5 10 0x54dd49d096f9cf56e5dd4ab85069a27cd56babd685d96600c2b
theorem b174:Impossible (0x80400300000000000000000000000000,0x42000422200612a4000000000000000000000):=k 9 7 11 0x9da15f2906e1eea8cf12f414cf2e42003dcd5e9b64b9c9b311a215cd89cd6b75a44a22deeacceaa2053c4a8d596375af920157c1a053561e689d5a72c8d3f4ab351e0c77b3df4691d345ee40baa486acc69690ad8b
theorem b175:Impossible (0x480040300014000000000000000000000,0x40620040000000000000000000000000):=k 9 6 8 0x96937fa2a4d9bb759ef385afb493e85f4d2bf489e384cf1f0d75bac91956ca343e0a8523bdf67a10dab
theorem b176:Impossible (0x10080040300014000000000000000000000,0x440620040000000000000000000000000):=k 9 6 11 0xccf5ff9ccf562db2cdf0882b6b9f675bb8d6ae6979b8e06f93b3148c1e734d5a586483f344997d18bcf19076b6d523992d2ada28c96eb3759d50bb7d34ada6f9f49f823
theorem b177:Impossible (0x1000080040300014000000000000000000000,0x10440620040000000000000000000000000):=k 9 6 10 0x28eeb21374d787377996440912bfd328eeb1784dbe84354df142b0402ac5e73583f4dda618537b361909ba63db04a366597844e1374befeedb2de6689f5e19af04273
theorem b178:Impossible (0x1080040300014000000000000000000000,0x1010440620040000000000000000000000000):=k 9 5 7 0x32947e691cd0cd73738674b8663b57924f0682046cdc6901ed964cb7e99a5e7e3
theorem b179:Impossible (0x80040300014000000000000000000000,0x1011440620040000000000000000000000000):=k 9 6 10 0x1eccaef30479c33e52a9a26f5b5183cc1779d96da6d97e1857e249988f1ecd9a0493f35e3d9be079c572be9d664b48e6c22157e924fda695d67f4c6b
theorem b180:Impossible (0x480040300004000000000000000000000,0x40620040010000000000000000000000):=k 9 6 10 0x61fa75cdda549582e234318b116532c848c5f1cb31ae94042d91ded4a4dbe39501a235c6b31e27cbe2b111a6642ce954b2267973be459a6d64c0cc683
theorem b181:Impossible (0x80040300004400000000000000000000,0x440620040010000000000000000000000):=k 9 5 8 0xaa146b449aed90cbe02b1268d5214a96aca3b6c305523e135aa4b255913
theorem b182:Impossible (0x80050300004000000000000000000000,0x440620040010400000000000000000000):=k 9 4 7 0x12c951ce6a521e4a470857aa37b5093
theorem b183:Impossible (0x10080040300004000000000000000000000,0x440630040010400000000000000000000):=k 9 6 9 0x3132480152b1325acc564ad8e716176e860a2c5044155e6b9502c2ede36495c8c36c9200a39d43ad8a131182cc2b
theorem b184:Impossible (0x80040300004000000000000000000000,0x10440630040010400000000000000000000):=k 9 7 10 0xaca334ba224da6b85015d28d354330db3527c48d5d32ee86d413415bed9a127999a91f8d798aeb1ebb4d8024c286fc4bd3130cf3237c95d1acd764cb205e391e5777695593f1534aa1980d2b
theorem b185:Impossible (0x400080040300010010000000000000000000,0x40620040004000000000000000000000):=k 9 6 12 0x256e77a24cd0bcf80439a14d942f3e5538a64b5569f30a0490f0b4da4006c9e134417355d39dd40d36902c8b32a46689aa3e429eb0cf0ee6a732ce510c0b
theorem b186:Impossible (0x400080040304000010000000000000000000,0x40620040014000000000000000000000):=k 9 4 6 0x1da8852038d18014aacf34169200b
theorem b187:Impossible (0x400080041300000010000000000000000000,0x40620044014000000000000000000000):=k 9 4 8 0x18e57264e75420f637410cc619201483
theorem b188:Impossible (0x400080040300000050000000000000000000,0x40621044014000000000000000000000):=k 9 5 7 0x5cad18fca89a832ce975a1762acd685f4246b00b
theorem b189:Impossible (0x400080040300000010000000000000000000,0x40621044014040000000000000000000):=k 9 6 11 0x7e4585554190a62c09a6c0649526d206301cb365aa6216e9b7aa0729d5cdd26142198dd6850e8559131daac2aaae14020c90b2fe77342b813d32c8178cf23b606400683
theorem b190:Impossible (0x80044300000010000000000000000000,0x400040620040004000000000000000000000):=k 9 6 10 0x25ae754d1ecb64c59e78e231678f9e940765c13682433acc74a00e8ab0265f22cdf278b2fa71ca5861d15763
theorem b191:Impossible (0x80040300000010400000000000000000,0x400040624040004000000000000000000000):=k 9 7 12 0x9ad90a28d388996050b3758a7a90619cadc7558983d50286309be744dd05fc30db2523b5b271ac0b5c9003e05b763835e259025a6ac160b7c54ab7239258c3287cac4c1c80d0c693500176dd9258ceb
theorem b192:Impossible (0x80040300000010004000000000000000,0x400040624040004000400000000000000000):=k 9 7 10 0x103619036196db85b74863d385b741ad76ef7ada9c926e368f5df7a5d30184d0aacf296d86615db6f10aaedf0d946fe9a793e40de7fc019e66bbdb8a433e0501f132c21ae6abb64adb4873434f4ceb
theorem b193:Impossible (0x80040300000050000000000000000000,0x400040624040004000404000000000000000):=k 9 7 13 0x36cf85a540771bc3a1be5c310132d1ad2221562314401176c94a80b49c8d922c10543d99254ca2cccb65c55e1e585629a221ef205eb325ac802ad69ae600f74af91acd2bf192603e163
theorem b194:Impossible (0x4000000080040300000010000040000000000000,0x400040624040004040404000000000000000):=k 9 6 9 0xcb4aaebf2d0a926e340aeb972cb5c815d7c5b27233cb6d91973c66b456c196841ad140b7b8224c8fca159f068eb
theorem b195:Impossible (0x80040300000010000040000000000000,0x4000400040624040004040404000000000000000):=k 9 6 11 0x6b843ab50adc6850150c0f89152a819f0d408a886145b46b919e4f323e18ad1d682465a25cc7e3e545b83523250aecb
theorem b196:Impossible (0x80040300000010000000000000000000,0x400040624040004040404040000000000000):=k 9 6 11 0xd54bc9192e10155d40f14a378adcef335ee80ba50134233552f2403c2d6e699d61d114d9dd016aa2be4033a11bd3
theorem b197:Impossible (0x80040300090000400000000000000000,0x40620040004010000000000000000000):=k 9 5 9 0x1d6ad033c736513e1ab7ed72273b42681614d36f52d049fa539d296654d573423
theorem b198:Impossible (0x80044300090000000000000000000000,0x40620040004010400000000000000000):=k 9 5 9 0x6242b8aa8d36d72a94aa844dd688ef6cd0f139dedf278446879893
theorem b199:Impossible (0x4080040300090000000000000000000000,0x40624040004010400000000000000000):=k 9 5 9 0x67d4d9a917f68bd514889c4d0251da6a9690236614e56d53126cd398ad50f1a8a93823
theorem b200:Impossible (0x80040300090000000000000000000000,0x4040624040004010400000000000000000):=k 9 6 10 0xec9d165484835d94244444981082edaa803ab2aa65963c889c1af894e40f86dedf161b54910bb6eb42820087990f8665b2471269cb2c4b
theorem b201:Impossible (0x80040300280000000000000000000000,0x40620040014010000000000000000000):=k 9 6 11 0x436dd7957c4d70a14ba9be136c0ecc01e507a10c4b0c9d6595e624ce6a6dd27bb6496cd67bb7cab827af049a73
theorem b202:Impossible (0x80041300080000000000000000000000,0x40620040214010000000000000000000):=k 9 6 11 0x54de3c244b85014d1169af3e583d4d5e10ceb4cb82ada6b144d5ee7555b852c1335c4f555e69cc26f55b7a9b203275ad28b2caf1a6af28b23f57ad140f4984d909cc26c83aa2623
theorem b203:Impossible (0x180040300080000000000000000000000,0x40621040214010000000000000000000):=k 9 5 9 0x7a4bb232d877d5ed354b5dad97ae756cd1824d36e90eaaf122f3
theorem b204:Impossible (0x80040300080002000000000000000000,0x140621040214010000000000000000000):=k 9 6 10 0x994e2666baf2b9f413c49c2d4dae0ab5cb5e3c92e9cdd6ab01a6d20278cd70bcd33d44387a369abcabe26a96bb44aa8bc4ca33127e3
theorem b205:Impossible (0x80040300080000000000000000000000,0x140621040214012000000000000000000):=k 9 7 12 0x3d56827a9ac54ad423127ca03449c84e62b44f54bb44f549c5e69339b57b4d81c04783539ad31dbacd729df111c8d19165c7835dd6410e0066cb1278356ba77513b5ebc85a08da6c069be711893967a3
theorem b206:Impossible (0x800082040300000000000000000000000000,0x40620040084010000000000000000000):=k 9 6 8 0x53991620c4c8b185305a1443dd02d52c96d8d4643428adecf3342844d26a333804d20a28d6b
theorem b207:Impossible (0x82040300200000000000000000000000,0x800040620040084010000000000000000000):=k 9 6 11 0x9a14751db15d1605c26d87a02f04d20a2d7235e689e04fd49ba9febd245509c0a67cce6b776be284b49153814c6984d0a0ed962d029e5c26c703
theorem b208:Impossible (0x82040304000000000000000000000000,0x800040620040284010000000000000000000):=k 9 5 6 0x99f2160a5d781f36581b8d944896c56348163
theorem b209:Impossible (0x82041300000000000000000000000000,0x800040620044284010000000000000000000):=k 9 5 8 0xa5a2902643469c0753a0aeea15ec7eb47b8cab0c8d2cea1c657ea5562a86b8b3
theorem b210:Impossible (0x82040300000000000000000000000000,0x800040621044284010000000000000000000):=k 9 6 11 0x1459e569e1b2bd09d6f2da55a938fca94272f0a15292d644fc6cb204866bd1b1e99f791a7de46ad765aaaade18901325a335e8ec5ae2b553aa5d28ac486982c120763
theorem b211:Impossible (0x80048300010000000000000000000000,0x42620040084010000000000000000000):=k 9 7 13 0x15690d7a76013a659e1b46b09b944e5d0518940ed41857e92ef8ed36553925caf3cc897d5faa2407995e48e66b1e258d399ac789f0399a3b64b0ccb3397cdb899cef2c5e673658fb7a985339a6cc0b
theorem b212:Impossible (0x80048300000400000000000000000000,0x42620040094010000000000000000000):=k 9 4 4 0x1d2a782850ab49b8b42f92c0b
theorem b213:Impossible (0x80048310000000000000000000000000,0x42620040094410000000000000000000):=k 9 5 11 0x3c8d20009da17a234d5925e863e144b7159a973b64f56050ab21a178d076c0d063b60ee3
theorem b214:Impossible (0x80048300000000000000000000000000,0x42620050094410000000000000000000):=k 9 6 9 0x21ba39bca1525b654b4e20c36e57f5518164b4ab7cba606192add54bf04e01194ea068344816e3
theorem b215:Impossible (0x880040300002000000000000000000000,0x42628040084010000000000000000000):=k 9 6 10 0x5aaab570baff32c01dae10d6eb4096bcb1152fc32b62767cbd7bcd5a72cca62d19658f41aa5d4abf202f5f20201aa95010d7f34e6991f3be20ea68956d5e624bae8b
theorem b216:Impossible (0x880040300010000000000000000000000,0x42628040086010000000000000000000):=k 9 7 11 0x54296999a14e698aa3228b334ee364b8b27b16b90a7a596502258b025a63b6a82917c93653ae16883a85b25aaf0ba10dbafc079c56ca8cf128962c36ad7d23a22625f53c49d32cd49743479159b3
theorem b217:Impossible (0x880040310000000000000000000000000,0x42628040096010000000000000000000):=k 9 5 9 0x36c2d213de4bd1941b429ba40b8da752c627da14d5214925a683
theorem b218:Impossible (0x880040300000000000000000000000000,0x42628050096010000000000000000000):=k 9 5 8 0x1aa74c79501224af5202927ab97b15ab4d8a6e7096ee03925ad3699491055d181623
theorem b219:Impossible (0x4000080040300000000800000000000000000,0x842628040084010000000000000000000):=k 9 6 11 0xa3b5cea058b41b56be989699738b387bb6ef40e7162f325d0e13224eb25bd339b23257024d19240b4fcb255a112abc50a8ed5ad79c93
theorem b220:Impossible (0x10080040300000000800000000000000000,0x4000842628040084010000000000000000000):=k 9 6 10 0x14585b6e8154bc5060b802e86e346aebcab3d483025a709040887232c91e2bc8084f55c348e7c1a52cebccc909eb324d6b
theorem b221:Impossible (0x80040300000000800000000000000000,0x4010842628040084010000000000000000000):=k 9 6 10 0xd502c5b8445ac4e2b400948f2d124c2591b500926cb5184a00f9b8e868abd3b6f545e2308e75ded2125c6b
theorem b222:Impossible (0x10080040300000000040000000000000000,0x842628040084010800000000000000000):=k 9 6 8 0x5a6af92feabcabc599cd92f2df214ca62f55a0170922e9364b5ac4659aeff640844974a744dc445763
theorem b223:Impossible (0x80040300000000040000000000000000,0x10842628040084010800000000000000000):=k 9 6 10 0x18a2cf2a59a0bff3e4759ad3a6a00dc925ac46f9f202cb2443bc1022ed8ed22553f55e78b24150a15e35c9763
theorem b224:Impossible (0x80040300800000000000000000000000,0x842628040084010840000000000000000):=k 9 4 7 0x59128a2ca33920b213f923b73005922623
theorem b225:Impossible (0x80040300020000000000000000000000,0x842628040884010840000000000000000):=k 9 5 6 0x1cd254e63b5458ea688d26eb2c49753578b5eab
theorem b226:Impossible (0x80040300000000000000000000000000,0x8426280408a4010840000000000000000):=k 9 7 13 0x229d16d501455b8490acc09a2e8ace515ba2658a31dac5a9699b0c49951852eb6485059c2830aeb22df28e68518aaac5d659419f399aac63cb22dec5d5575b6c2b752d010cb2bdece9c4556e9c50a5a4d16f6312a588fab
theorem b227:Impossible (0x80004300050000000000000000000000,0x40660040000000000000000000000000):=k 9 7 11 0x2d2340581ba5e952c7a16a963c69d676b82cc6911c2d74da43efda51b2996d3d2d6fcf86d11b9bb68bb72fb88e26a8ca6ed68a2edb5b998d5a69cd0695049b6d33e268246980f688998d36bf08bb29106ba8dc02df14b5d98d6d3f3339dd6834d59a13
theorem b228:Impossible (0x80004300011000000000000000000000,0x40660040040000000000000000000000):=k 9 5 9 0x2e618db54211d69b44b04c07e457035668f31ae26b1ea069b507c0850b6a7234cc603
theorem b229:Impossible (0x80005300010000000000000000000000,0x40660040041000000000000000000000):=k 9 5 10 0x2d6d60b04c702550f5a05016c1ea3721a6194a723e6834eb6b65c710a675bf3
theorem b230:Impossible (0x80004300010040000000000000000000,0x40661040041000000000000000000000):=k 9 6 11 0x59b0b4490c1aca8e4b28a5c9522bf9cab9150e6b0d86635c547304ef3c25151f186b925156d7494a92603
theorem b231:Impossible (0x80004300010000000001000000000000,0x40661040041040000000000000000000):=k 9 5 8 0x19556d131db6c120f3a5a49f079bb04b2c911382441a5554dd8e5aa50b
theorem b232:Impossible (0x80004300010000000000000000000000,0x40661040041040000001000000000000):=k 9 6 11 0x10b4aa88ca85b2ef761be312c6b176f3e051cb1cda7c9bf667297db39c897bccaacbb0c1cbb1084b1e6393e6394250b21e156d6837323cc7698e04e468cbf344ae49eb3
theorem b233:Impossible (0x88004320080000000000000000000000,0x40660040010000000000000000000000):=k 9 5 9 0x2568f7450b7e092a911bdf88495caaf056fd372d06a0d9ae73957c6adb6d56a423
theorem b234:Impossible (0x88004300080000000000000000000000,0x40660060010000000000000000000000):=k 9 7 10 0x236a521c3a526a72a4ef9c25b9322279e92b2857cf42d669525f79ce8c0b5cbf2546f7250fce271b68af8e429beea3c26db4797deb23c7e2d694c878e1076a926884f365b355921df31ca1284a7a02b
theorem b235:Impossible (0x88004320000000000000000000000000,0x40660040090000000000000000000000):=k 9 5 8 0xe525ab44e6044b5cbc38a7010d3aeb5c0b15cad339952d06c967489ad5ad6e423
theorem b236:Impossible (0x8a004300000000000000000000000000,0x40660060090000000000000000000000):=k 9 5 10 0x1a4a94a1339b28ac1a9516437199a55ba11a62b02640d689e54428aad496b
theorem b237:Impossible (0x8800c300000000000000000000000000,0x42660060090000000000000000000000):=k 9 3 3 0x544e2b83
theorem b238:Impossible (0x88004301000000000000000000000000,0x42668060090000000000000000000000):=k 9 5 9 0x1eaadc08548629510e8c0f1cc242acbe9af07343cccb1b814a356783
theorem b239:Impossible (0x88004300000000000000000000000000,0x42668061090000000000000000000000):=k 9 6 10 0x12b44ea2f285a04eb582508e855ce44e4450a582a4e93a7aa7451e0c55d2275acab0628ae0e86959cda0a0295bbedcca5080a6559cd0af2c10a00b3daa592dcadcb
theorem b240:Impossible (0x80004300000440000000000000000000,0x48660040010000000000000000000000):=k 9 5 9 0x396da8f3f3dac0d054f18add2e4cf2ec203df865366bb481173
theorem b241:Impossible (0x80014300000040000000000000000000,0x48660040010400000000000000000000):=k 9 5 9 0x7a602555ea95a41ec5a297c3059cd50d4a2c0b95a84fc2ac26c07e752894b72
theorem b242:Impossible (0x80004300000040000000000000000000,0x48670040010400000000000000000000):=k 9 6 12 0xd9a0a04a4d968b72ae171c32dbaae5e76a75ceb3c31549c2192e67c4469fe42855b90b39dad471e2bf34af15ab9ad4e0b309ae35e78aa42ab4a30cad150b39571953
theorem b243:Impossible (0x82005300000000000000000000000000,0x48660040010040000000000000000000):=k 9 6 10 0xeb8aa4604ff0a4ed4486b59b5df544b09a2411aa496a80a50f06e4e12c89d49e9ad3878c139cd30423aa2c957898ceb
theorem b244:Impossible (0x80005300080000000000000000000000,0x4a660040010040000000000000000000):=k 9 6 13 0x40d8655600e43ce1c6bc776ad12faa5ac284b750bc462913d42151d1425a69975fbcc90bebce569db12b5ae942b9c9d6a4e06997d49534d9a5e13428dba733ca7750a5ce42f11953
theorem b245:Impossible (0x80005300002000000000000000000000,0x4a660040090040000000000000000000):=k 9 5 8 0x1e4e88f149968c178ae7d12a5ca0b2e6a983e88a9c3c74abca822d52e59f3
theorem b246:Impossible (0x80005300000000000000000000000000,0x4a660040092040000000000000000000):=k 9 7 11 0xd554d1eea544ad8f25aa5a2add36f0f94969f322d473b7946bb16ac4db7cd6ea372f064b5461cb2559e54b9c99157f543d49b1ea505a6d2e39623f5a3c4fca478851a7136c1ed297cad4bce89c1024a2ccbe0c58b3
theorem b247:Impossible (0x42080004300000000000000000000000000,0x48661040010040000000000000000000):=k 9 5 12 0x3aa116d4e60479a48d02b06b404a4a371ab952c2239755abc753c93
theorem b248:Impossible (0x2080004300000000000000000000000000,0x40048661040010040000000000000000000):=k 9 7 12 0xa4a1e64f45354384e394d3dc9136e425bbd56ea34a5c8bb4e5010ad52d416e4b95c8132a6392610e16b586d56fc67b778258d36ac55caabe9950a4c479c98e441be0d5c01550d70cd6691e795a82d086425973
theorem b249:Impossible (0x180004300040000000000000000000000,0x2048661040010040000000000000000000):=k 9 5 9 0x5354ee301e5694e69566e4e269e0dc05412eb45a226dc
theorem b250:Impossible (0x180004300001000000000000000000000,0x2048661040050040000000000000000000):=k 9 6 9 0x23689770b492e89af339ccf33536e24ba62495b6d5be09c2ad425218d79fa99d52ac92f95913f4c975e373
theorem b251:Impossible (0x180004300000000000000000000000000,0x2048661040051040000000000000000000):=k 9 7 13 0x2b40127332c12613401b719b6932c6845bed0bd68593b42fda6fb5699734acc7bb4a867427a47b9d7f4b50585cd2b45a8b6c1cc173c1b17eabc23c9274cd68a4e9a5779126e3bc915cd2ee6c01344ac0b04bac70b980470f246adcb
theorem b252:Impossible (0x40080004300000000100000000000000000,0x2148661040010040000000000000000000):=k 9 5 8 0x2e2d53ca521daa55544e57554be0c799aad1142d361160ea946caa45cf8e124d0b
theorem b253:Impossible (0x40080004300000002000000000000000000,0x2148661040010040100000000000000000):=k 9 6 10 0x1538a58a9c52aaa26ca95ab834ca94f79263cc1776a5316540a9cea8d54b12c929de16a9754a381a5b6a9cb149cb
theorem b254:Impossible (0x40080004300000000000000000000000000,0x2148661040010042100000000000000000):=k 9 6 10 0x2851442e5e0df0e026e0d3996d85af7278c1893148b7c0c795397a8ee52524809e5ccc66b489c695d252bd29dc48943ccd52a89d250b9551c93
theorem b255:Impossible (0x800080004300000000100000000000000000,0x42148661040010040000000000000000000):=k 9 6 9 0x357cf4a479d7156a08f352e1fe78ea73a023ce13e74953c936af1618978895aa1f827f1b5173
theorem b256:Impossible (0x800080004300000000000000000000000000,0x42148661040010040100000000000000000):=k 9 6 10 0xd60b55cb2c824c634c727cf5794cf63dfd4e9c2d6a1f1cb35527e665b2d7e491eb21afc70d413e06c331cb5329698bc6cb638ec36550e983fcde56b11973
theorem b257:Impossible (0x80004300000000000000000000000000,0x842148661040010040000000000000000000):=k 9 6 10 0x6a242a70048976a2d296eb559119ea9aa629b3f4a967b60e048a926fb6a8ec8e04d52c69c26ddc8f9b565933ed459a6d319172c0e08339582b5973
theorem b258:Impossible (0x44080010300000000000000000000000000,0x40664040000000000000000000000000):=k 9 6 9 0x18a5ddc5b2fa8558c312d3678361bd79876a9466a848242d26f9623a9b5539f2a660346ac9ce69bbd1a98be415a13fcf57940e4b
theorem b259:Impossible (0x5080010300000000000000000000000000,0x40040664040000000000000000000000000):=k 9 4 6 0x5ca29b35da871ab0e5fa5cace23
theorem b260:Impossible (0x4080010300000000000000000000000000,0x41040664040000000000000000000000000):=k 9 7 11 0xf5b21c9d0d597d68419524e44679fa7a42c5f9f6517eb4282e0497fcc7240687355a2fde379ed7a2180d76725c7365a8ab93a783451192d872c94b24314f5207c36c90580daadc301b55a38e5c9723
theorem b261:Impossible (0x4082002300000000000000000000000000,0x40674040000000000000000000000000):=k 9 6 12 0x52dd20a66739ab61460354ae969850b344c09aa95ee100e5c200a74584d50141a74ad48521d834b5c344b44315b03
theorem b262:Impossible (0x4082008300000000000000000000000000,0x40676040000000000000000000000000):=k 9 5 6 0xab64f1a25b75ea950e54946adf6b09a35d5883
theorem b263:Impossible (0x4082000300000000000000000000000000,0x4067e040000000000000000000000000):=k 9 7 11 0x4c8f2cf6552f1b9012a7e2e4301a0a958c06d87a7e01c095f6b04e1c6b05bdd9930a389ead4a64391a0db2f1aa256514e9756c77404c36e177bd0485088638990deb0da45c9205e8696160de9ab
theorem b264:Impossible (0x4088008300000000000000000000000000,0x42674040000000000000000000000000):=k 9 6 12 0x1eda229d00171c89c7234a5dd0255a05660f25466303b71488f551e9015677ca660e030f5816e925aecfab155609c97cb74a0c18562a39c1f90e48b88e0b
theorem b265:Impossible (0x6080008300000000000000000000000000,0x4a674040000000000000000000000000):=k 9 5 8 0x2534fdea304018f66c86a40faa09133e502b
theorem b266:Impossible (0x4180008300000000000000000000000000,0x204a674040000000000000000000000000):=k 9 4 6 0x23e7b25a9ea95329b4dfef0205653
theorem b267:Impossible (0x4080008304000000000000000000000000,0x214a674040000000000000000000000000):=k 9 5 9 0xad00c7f0f3c56b1fc046abc96ac060d1c388527cb7e90a4024401e53
theorem b268:Impossible (0x44080008300000000000000000000000000,0x214a674044000000000000000000000000):=k 9 5 8 0x537160847e42b05d543e5d2a63b1a9d2e1fca478b44f83c82b
theorem b269:Impossible (0x4080008300000000000000000000000000,0x4214a674044000000000000000000000000):=k 9 6 10 0x93044b793c069c129679e51ef5dbf8f5de6a84b48bb514bfad0b32214796646bb5306f971bb392d57ced46033e59e5c18a5c1a931db870ce9496a4d42a683
theorem b270:Impossible (0x4880080300000000000000000000000000,0x4267c040000000000000000000000000):=k 9 5 6 0xa4c57d3d2e174b34d5aac57d3acd0241767cbc2603
theorem b271:Impossible (0x4080080320000000000000000000000000,0x84267c040000000000000000000000000):=k 9 6 11 0x40dfe72daaca6881e609d7f3b3614bacc734526081e7f5d67c61216f3498f374e23a5c2e468a8ae594dc2c182dc22536fc6c6236ad12035cbf4ab7d54e6a24b071344603
theorem b272:Impossible (0x14080080300000000000000000000000000,0x84267c060000000000000000000000000):=k 9 6 10 0xb1a05ec68f087a01215d2f55317215c0d9a0262b437ac56b3e308e28ba6f03452626b0267b7461087f5d8d23850122923
theorem b273:Impossible (0x4080080300080000000000000000000000,0x1084267c060000000000000000000000000):=k 9 6 8 0x72f2e66476009aae9c0b440b461726450444090f3c2643ac81e26b1090f3550165d00ac5497633cf09a4ac900a0271d33
theorem b274:Impossible (0x4080080300004000000000000000000000,0x1084267c060080000000000000000000000):=k 9 7 12 0xf90215ea655d34495bb17501013a22215a2348b8c1a02fa8d3600f791181013c54afa0876b7c01c2b1e6791ee09f003c6cfb4d5d975953fc2281e4c103cce6e0b135d2930298404634462a22c6d5d33
theorem b275:Impossible (0x4080080300000000000000000000000000,0x1084267c060084000000000000000000000):=k 9 4 8 0x337086ff04355e929b5b6406aba3
theorem b276:Impossible (0x4084002300000000000000000000000000,0x426fc040000000000000000000000000):=k 9 4 4 0xd5fa905901a039103
theorem b277:Impossible (0x4080002300000000000000000000000000,0x466fc040000000000000000000000000):=k 9 7 12 0xf4a71192f129c222968e81191e4a094045fdfc3c4b540f102855bfaa9c0b22e968d2b7a27a8164b40829b968953a11d3d6e9cbf2e4857c1a2e7a11d0ab1ce08da00d325a71410d074b70fc0134347bbb3e610c0ba2f6b
theorem b278:Impossible (0x4080000300000000000000000000000000,0x426fe040000000000000000000000000):=k 9 7 14 0xd25944cf3b1d2b9178dc41a74d5be853e1c8b85d6ab0282992db1b9639c51a5ac72430a318e4a6d8e0b464264449e06abc349b5b70f43548463cea8a845ba9d55f4a24545e273f552cce5353b95402216749f522dc735a93
theorem b279:Impossible (0x85000300000050000000000000000000,0x4040664040000000000000000000000000):=k 9 6 9 0x166dd24e2a19be7694a734f1da933066975fc00f156a8e84b488229a625866e8bb7c74a4c12ecb
theorem b280:Impossible (0x84000300000050400000000000000000,0x4041664040000000000000000000000000):=k 9 6 9 0x4ad2a16e155a42c1568e9cb1f287bc817335c755396a2d71cc55c2028c3554193e2d7239a
theorem b281:Impossible (0x84000300000050001000000000000000,0x4041664040000000400000000000000000):=k 9 5 9 0x595a752875aae92c5ccd71cade12b649951561989016ea00a983
theorem b282:Impossible (0x84000300000050000004000000000000,0x4041664040000000401000000000000000):=k 9 6 12 0x130dcab826ab10e1acdde0d702a5977ddda266697ab6ed561e7e329b35df768e2ad5f6ba9693ce16a8f2923a52a49007699bc5480f300db6fbcd10ba6ef3237b37784cbedc8c4b
theorem b283:Impossible (0x84000300000050000000010000000000,0x4041664040000000401004000000000000):=k 9 6 10 0x15669540176f13221988c49267ca176425ae694a85db1153619f640709054c1da6c93a549aac936012269b98a9b3552eda65d7aa465366bea77db
theorem b284:Impossible (0x84000300000050000000000000000000,0x4041664040000000401004010000000000):=k 9 6 9 0x186f55258b2aa9b34eda5dbaa017db428b535ce9d423ec92407217322db6aaf4f13204b99bd4149c976a1d6489232ce7140135389ab4eab629b
theorem b285:Impossible (0x84000301000040000000000000000000,0x4040664040000010000000000000000000):=k 9 6 9 0x312e749a5449d2a9a7c30552de3726ab9c22c9dab47195375de32d56db4ab3c89f359e568a988cd6ede143b56992665904aa3c9ecde035b73e50a2a783
theorem b286:Impossible (0x84000300000040040000000000000000,0x4040664041000010000000000000000000):=k 9 6 11 0x1916fc054a8a994d63c0ab9a64aa689974c5be34c9570ca8bcd92735065524f16a87be51932bce68b823
theorem b287:Impossible (0x10084000300000040000000000000000000,0x4040664041000010040000000000000000):=k 9 7 13 0xea8272a3f344e102e103d4a72558aa0e498aa9201551b538501f39e65b4e6ad0576b50d4f540b29c4d409951c93a2c55c6579c809124e0b3dbf484bb4848df998db3c0e1782f9469eab57a04aa36b02703563815a13
theorem b288:Impossible (0x4000094000300000040000000000000000000,0x14040664041000010040000000000000000):=k 9 4 4 0x6e4f680e8f0c92ab701a13
theorem b289:Impossible (0x4000084000300000040000000000000000000,0x14050664041000010040000000000000000):=k 9 7 13 0x92e72d31b69bc501973c789db4fdb61efbcfe2af9335a25b6dbdae3ba60a2c7e78d79e369f1ef20b825e340173c7392bdb974c47c942c212860edb8ddc76d36aa558ac1401a2648f27bc468fe512f1bece1884e0bc783
theorem b290:Impossible (0x84000300000040000100000000000000,0x4014040664041000010040000000000000000):=k 9 6 10 0x34884649950a6e1c68f3e34dbd41425a130592f4b23074a231282cd2540510d441692cc7b469ecc860ed3d7a01abedf8c155c1aab8c4b8182356a42078c10c881e625bf3
theorem b291:Impossible (0x84000300000040000000400000000000,0x4014040664041000010040100000000000000):=k 9 6 11 0x10e7729b87927d79407ab85ae0b682d2af39530724a2e074a35848508d0578a2770259a448d254cf3e301a1355262af8c009416aa344ab442440f1e2881ee25bf3
theorem b292:Impossible (0x1000000084000320000040000000000000000000,0x4014040664041000010040100400000000000):=k 9 5 8 0x21aeebc31a078ac0c995b407835563d44de233cf9fa6a0919300493
theorem b293:Impossible (0x1000000084000300000040000000000000000000,0x4014040664061000010040100400000000000):=k 9 7 11 0x256ad0e6b8c269508f16498257c2a5a07e68850902bc52cf325d788304ab460e142a1449bc1a13c516ea008a98a042795179c4d2fc59f39a559d0cbb0946db9ecd2a6b3c18a9cd2ae49de68b9ad9ae5588e8b
theorem b294:Impossible (0x84000300000040000000000000000000,0x1004014040664041000010040100400000000000):=k 9 4 6 0x42d85aab07c1d16fc85b820b
theorem b295:Impossible (0x84000300440000000000000000000000,0x4040664040000040000000000000000000):=k 9 6 13 0x1c344f455c4e6b0487b746aa241ae1566d65344ba8560a539a0eb6de569b50c688d38f91262962db6912b36e60927ee6916b36e15076a842ed4f1913
theorem b296:Impossible (0x84000301400000000000000000000000,0x4040664040040040000000000000000000):=k 9 6 11 0xf50a15ea91c3273a0a766aa142454fe6caa9ca48dbb90d5786d6637285cd18ab8d6eab55b651ee79422a69ccb80332eacd3adbb9974b8958906b
theorem b297:Impossible (0x40084000300400000000000000000000000,0x4040664041040040000000000000000000):=k 9 6 13 0x12a5f835b83db28c591095e5b8d30844a4e7e34a379270c36a9de79153a92926c96a9a565cf14cfb2e147a120b32141231604291228ca6a11398ed5095eb3
theorem b298:Impossible (0x85000300400000000000000000000000,0x44040664041040040000000000000000000):=k 9 6 11 0x2a42ba1c06dd6090ae3586d5502621ad53e76211d4e06fb4b3542a227b4094ee83151acc76a142484c96a80282dd6e6a1c88f4ee6a1c89e31581541ad2b
theorem b299:Impossible (0x84000300400000000000000000000000,0x44041664041040040000000000000000000):=k 9 7 13 0x24d2256d5e5b088831adac600579c98636cb3a8e62ac4ac2adda54bcc452890d257bb7c2527304ef5e271869de3d93849bf3faa71b9d67e995251d33cb127140141250aa510f6a56ebd6723
theorem b300:Impossible (0x1000084000300040000400000000000000000,0x4040664040400040000000000000000000):=k 9 5 10 0x1734bc361afc925d133c37a6e35695955833458d00aeadb7d99bee84b
theorem b301:Impossible (0x84000300040000400000000000000000,0x1004040664040400040000000000000000000):=k 9 7 13 0xc6ebb65eb8d654b4893eb69d314ca8f5e349b75c068d663628f5e32a5976b4cfb2422674a791ae6a16bcdf1bd3c42b126764c79a66d6fb5a6e9672f4c79f0c36f30a87b5c21e94898f329a60bb1ab81e7d49ac4b
theorem b302:Impossible (0x1400084000300000000400000000000000000,0x4040664040440040000000000000000000):=k 9 5 8 0xb9a991ef8298aa68304a8bb750d52b9ac546bba
theorem b303:Impossible (0x1000084000300000000400000000000000000,0x404040664040440040000000000000000000):=k 9 6 11 0x1329cf1fc43ced068b9c8169caadb5a662b8520089ae56a86b95baf1699f04847e6252f8672b24db6d95d379b57f0de9e65976b0cf1eaf3a20c693297cd77db
theorem b304:Impossible (0x400084001300000000400000000000000000,0x1004040664040440040000000000000000000):=k 9 5 7 0xaa316ebe232efa647b1561e7d4053175a92b41440cf54d2b
theorem b305:Impossible (0x84001300000000400000000000000000,0x1404040664040440040000000000000000000):=k 9 6 12 0x6a55e1b8214db60b0bfa216b4bb1b12a19dd0eb35a0744a24d68cf2ce10821dac168cd42b351103f1d274f4973d50830659a8881a1133
theorem b306:Impossible (0x85000300000000400000000000000000,0x1004040665040440040000000000000000000):=k 9 6 13 0x4f519c58e00aead4f30341e2644ccf287dab2db3f4656442183596d2a1bc85d36556996410675d26926107734898a981ac4b
theorem b307:Impossible (0x84000300000000400000000000000000,0x1004041665040440040000000000000000000):=k 9 6 10 0x2ad3a215d685b67f812aa759f06cc1539e574bb78e1342849e36e7af0226bb4cffa421aeab8e70347bb598e65bb31b95a152952ebb598e764c944b3a7cb5e8637c6991acd98f3
theorem b308:Impossible (0x400084000304000000000000000000000000,0x4040664040400040400000000000000000):=k 9 6 9 0x3cef0a847faeb3caab44893980dd675294a8a7225734e29649f23a6aa99422a576c7680d2b
theorem b309:Impossible (0x400084000300040000000000000000000000,0x4040664044400040400000000000000000):=k 9 6 11 0x2944fe4a0c0a5c7a1546bc5038d028d15355f191329ae731e4838706a7731b88539eb45951ed0aa261355988e6b
theorem b310:Impossible (0x400084000300000400000000000000000000,0x4040664044440040400000000000000000):=k 9 6 10 0x7b6eba73c854abc8c365c2235be730ed52a916032267b6d4b9e8cb2fde0250a688146325b95ba68f63e0b2ee9578b270a3a22e6b
theorem b311:Impossible (0x400084000300000000000000000000000000,0x4040664044440440400000000000000000):=k 9 6 9 0x31389f23a64449006a6a95914d69ccd50f35eb34fb277eb12bf2aac06ff71e5cd952664b85850b9d2a5e870c8d72335bacaaf2b4eb7aa4ac066aa2a93845893
theorem b312:Impossible (0x400000000084000300000000004000000000000000,0x404040664040400040400000000000000000):=k 9 7 11 0x3125c22c2e9ba7ba6da6a959526b32f12494bcf990c9b9ad9a3af1321ac1247ecc771e55e44936e94b32e068f08bebe1be77baa66f1e609aae1d66afadb543ce49d64150e94e6851d32c634e2566a9791090d489399a8529d4b2a603
theorem b313:Impossible (0x4000000084000300000000004000000000000000,0x400000404040664040400040400000000000000000):=k 9 6 10 0x188274685ab55492e78e14d675eac9733c6ba1b24918269374c072b473381ca9c0dabd331c1e2963b6a948075b54aaa47c3
theorem b314:Impossible (0x84000300000000004000000000000000,0x404000404040664040400040400000000000000000):=k 9 7 12 0x216950a6c3305b0c3af128780dbbccb04f9e43266a9aa154af89a18cd76739310cc36dd34af1277826e988e4923354bd3324fd2a79156d4aca980c1051045a4d32feed4ad67593ac124cf2eabeca9d588729a44d3221b9a97c3
theorem b315:Impossible (0x400000040084000300000000000040000000000000,0x404040664040400040404000000000000000):=k 9 5 9 0x1ad13a7049aa9cc489eab744cd4aba51aa9f24d06ca54eae54f29cc944992dd557e5aa46b
theorem b316:Impossible (0x400000000084000300000000000040000000000000,0x444040664040400040404000000000000000):=k 9 6 11 0x35a79ba634496dbf5bb36a688ef9aacfc0dbe59964ce16950414d52cb96580daa8ee037eb6a28f45452c33e36ab291973580dba91be5d4232e7e381a1b7efda52cc6917c3
theorem b317:Impossible (0x4000000084000300000000000040000000000000,0x400000404040664040400040404000000000000000):=k 9 6 10 0x6951ad9a4e73352f3bfcaab95920ed03cd15347cbc49d624d86bf2eb4ca708925f12444e573f252d97f8a4f9a4f9603a59cdd391daf9ca92b0475cd623
theorem b318:Impossible (0x84000300000000000040000000000000,0x404000404040664040400040404000000000000000):=k 9 6 10 0x957921777cb29a95ca95099c2d918254b2d5220d44257597e11ef6c8ee9cada6f26f2cb3ad32535b845c06d56a5a32047c3
theorem b319:Impossible (0x4000000084000300000000000000004000000000,0x404040664040400040404040000000000000):=k 9 7 12 0x49a6762023a14d624a0a10022ae57caab85a076dba4c815f7971d2508c5de4c6036ab12779aa90034c35500cd52a08ef9ac4789c4946f8664e824ea49325ae2a8e824056e7e59af5e7c6a3f1bbcd08d4b
theorem b320:Impossible (0x4000000084000300000000000000000000000000,0x404040664040400040404040004000000000):=k 9 6 11 0x535b804979ad9a2ad12e14d9ad39b64985de44d1500680c49e258809c2aa734abac0694df2039b3553a651d9da2cca36e9ce94eb9ac4783539d4e38f72a04c8f1e0d3a093cb9ac488d4b
theorem b321:Impossible (0x84000300000000000000000000000000,0x4000404040664040400040404040000000000000):=k 9 7 12 0x25e5fadebcfb4346dfb3c08b1dbe5e71a36f745cc12a0d1d026dfc7358a91625398280d4e7894aeebddbe46dc06f0d1e661b229a11e244980c9412f445d5283f1d2ed60893681a2ea0898ed4180f06f53589cbaca6883a9ad4b
theorem b322:Impossible (0x481000304004000000000000000000000,0x4044664040000000000000000000000000):=k 9 5 9 0x1732df28191dd7ce68f6c06d77d600cd214560815a44ea9aae1c41d3
theorem b323:Impossible (0x481000300204000000000000000000000,0x4044664044000000000000000000000000):=k 9 5 8 0xd5f27cc60644cf204f5b8d8183c4f900098b82
theorem b324:Impossible (0x481000300004002000000000000000000,0x4044664044200000000000000000000000):=k 9 5 10 0x291be099214bc98db200abc522d560b21f5524f9dac10d6280ed60bc703
theorem b325:Impossible (0x481000300004000000000000000000000,0x4044664044200002000000000000000000):=k 9 7 11 0x154fb8294550355f2a3c032bdb4cc8649aa651a4d8eccb6e03a723162828e7889e55036d9cd355b2c44ff2ef3e3bca56b99055cb31ad76f7096d0e98044b60b23d2480d6f9200cb00b82b2f6b
theorem b326:Impossible (0x40480800300004000000000000000000000,0x4045664040000000000000000000000000):=k 9 6 10 0xe57cfd533763e68f0166ef1d819bb1de2b91aa8ff5842b5d9d93a5bf7b2b53928785e0337c767d4f9480d1eb09d923
theorem b327:Impossible (0x40480000300004000000000000000000000,0x4045e64040000000000000000000000000):=k 9 6 11 0x2adc3b102d82e86d86a4a7596a6d6f972f6b64ea0920b784355a35aaddeee461a4cfc057ca4cf17b7c3b381e53
theorem b328:Impossible (0x1000480000300004000000000000000000000,0x44045664040000000000000000000000000):=k 9 6 8 0x29466bb31a7cbf3848e337abdaf5656a0f1daf1aaf639278bb033e343e668f1a101af73aa44d8aeb6ceb72cd53b19f3
theorem b329:Impossible (0x1480000300004000000000000000000000,0x1044045664040000000000000000000000000):=k 9 5 9 0x22b971a2171523d96deb91a20ec493a5d1bf377844c8659f481763ca64a8b7423b2111f3
theorem b330:Impossible (0x480000300004000000000000000000000,0x1045045664040000000000000000000000000):=k 9 7 10 0x21b8b4cbc5ae2efa58391341f5bd0ac1756d66350565cbf8226637b2f4dc6a0daf186716816359d3c40b48e3480d11371a83aae39b0dc509d5b5e2ec4cb92ebda05a2435e533e12e2d1ae56c139741a35ed71cc8b
theorem b331:Impossible (0x481000300400000000000000000000000,0x4044664040004000000000000000000000):=k 9 6 11 0x25c54ae8ed9263a88df98a9970814164a459a9121e6ae82b3e0a850552b360ad3731da5f9c15291635aa7cf39b2ddcec49435d29139abcdd67352988090703
theorem b332:Impossible (0x480800300400000000000000000000000,0x4045664040004000000000000000000000):=k 9 6 8 0xcb014f0543916f4092d17c77e0305ae5c21c8b6adb2fb69992d0e0f2279be3ea870dd60603
theorem b333:Impossible (0x480080300400000000000000000000000,0x4045e64040004000000000000000000000):=k 9 6 11 0x9289175e65c139749b6aa563ba24cd615acd23e841127abc832c868b7565e26c6c8dd80206eb208f55b2e095606006b
theorem b334:Impossible (0x480000300400000000000000000000000,0x4045ee4040004000000000000000000000):=k 9 7 12 0xb359dc90e4ed5d5b67af72eabf43364e14c69dabd7d4821aad81cd6ab54f7953b1292ad53aad12c0644cd54e838455ab84077592c9d4ac6fc426336f847b2b4b2981ad56803c3ac916adc87358ab53a48ac159684f6b
theorem b335:Impossible (0x400480000300000000400000000000000000,0x4044664040404000000000000000000000):=k 9 6 8 0x18f521293276a3e61920aa358247a95d794e92608f499057810d6e3489046a0443419737cc0a1bf4ec2186729e25ce6b
theorem b336:Impossible (0x4000000480000300000000400000000000000000,0x404044664040404000000000000000000000):=k 9 6 10 0x1d9b4fb72b3698abf0a7ae78497ca1f2ab7c81101a2e4f9b6d266d5a6d6c90cd6086b6bca4d64b794bcc7c3558946c2ac9485564b7405973
theorem b337:Impossible (0x400000000580000300000000400000000000000000,0x4000404044664040404000000000000000000000):=k 9 5 9 0x627482b85a90ef6977866e370b35b659260ae9ce600af31caacb25c3a552515723
theorem b338:Impossible (0x400000000480000300000000400000000000000000,0x4000404144664040404000000000000000000000):=k 9 6 12 0x1c6a9e4874eac57e65923c9da9d87dd32a4d524cb883a492817d567be487b5d6d3a25295d78b75d56f0c12a91ef1fbbe7299adca40d544e34e6b
theorem b339:Impossible (0x4000000000000480001300000000400000000000000000,0x404000404044664040404000000000000000000000):=k 9 4 10 0x154168d395aa8ae29a1eabb39397329030a
theorem b340:Impossible (0x4000000000000580000300000000400000000000000000,0x404000404044665040404000000000000000000000):=k 9 6 9 0x59b65fc15362547379b5dff3c33169f3cf1cc8bc5aaba43239e14b955cd5774545cc5469f45c91113de412adca723
theorem b341:Impossible (0x4000000000000480000300000000400000000000000000,0x404000404144665040404000000000000000000000):=k 9 6 9 0xc9f069d4aa7dd56d9e5ce4883d54da7c6ae458c190db54b249f76ac94b9dd6db7555bd33025a82dca53abb3f6b
theorem b342:Impossible (0x4000480000300000000400000000000000000,0x4000404000404044664040404000000000000000000000):=k 9 6 10 0x156ae2b5f992646a57764091a2b5794d55a8f9dedba3a26409abac956934465cd154a435493
theorem b343:Impossible (0x20480000300000000400000000000000000,0x4000404004404044664040404000000000000000000000):=k 9 4 8 0xc8179e1995cf92424815d08f3973
theorem b344:Impossible (0x800480000300000000400000000000000000,0x4000404004424044664040404000000000000000000000):=k 9 6 10 0x3da0b5d8655991ded6af298aa0839882c5024ae96e84597355b4298d982c95afe19f305a651dc16a538279ed4b90cee819c488f16688b91bf3
theorem b345:Impossible (0x480000300000000400000000000000000,0x4000404004c24044664040404000000000000000000000):=k 9 6 11 0x216d31f9f799610ac8e16bb7bda5dd0924c2fe8ca16f0e062b6cfd40b66b6a490698664f59e1e11f3
theorem b346:Impossible (0x400480000304000000000000000000000000,0x4044664040404000400000000000000000):=k 9 5 9 0x1523c33358654bb580039195d7297c03e7b923d49a83335bf3
theorem b347:Impossible (0x400480000300000000000000000000000000,0x4044664044404000400000000000000000):=k 9 7 12 0x22474ce5335ac5cb1164973c4684c0155e2dabd36a5e635045913a4ae5f8432ef49807cd072afc4258f16e29770cc11f742173c6c340644d7301f884b186717e65c9ac4789dc90dfb8307bf201f30ccdf94d4b
theorem b348:Impossible (0x4000000480000300000000004000000000000000,0x404044664040404000400000000000000000):=k 9 6 12 0xa1bc195c9b64839385576b5942704a7da6dc6b8d92297fcd06d51d23982d0dae4c987c71a436ad56ed217bda14e4ea1aca6caa7c93653e603c4d608d5c98d6d78e539af1297f95d173
theorem b349:Impossible (0x400000000480000300000000004000000000000000,0x4000404044664040404000400000000000000000):=k 9 7 12 0x4cf56df7364e3592955500db6cd663506d529f17ab01a0d6db031a4d623c5a7c9398d7e4d7d92e6ca948401dd78b78e620b15f98d0f899f29a8185222a85cc6d7746bb535b9331b744cd4b
theorem b350:Impossible (0x40000000010480000300000000004000000000000000,0x404000404044664040404000400000000000000000):=k 9 4 7 0xab880daaae6806d86ba43243914b
theorem b351:Impossible (0x40000000000480000300000000004000000000000000,0x404000414044664040404000400000000000000000):=k 9 7 11 0x6686a96190aba4de2345b691c6956c0e46999a7e5d3ace2653ea8e934e4cbb699b09911c2db3ed2977535d4d1d6fcb6a85cc3355cd62dabce93575a6668469598d3e3f26aebef1a833358589a1c31c99b3
theorem b352:Impossible (0x480000300000000004000000000000000,0x40404000404044664040404000400000000000000000):=k 9 6 10 0xe5a4c7201cc6c8cb89b5c81535be716599ad41ed2321aac68366b12619423f056cd70d2aeb81be4861e6e9b8d91a3b534e4cf6e50f84cd4b
theorem b353:Impossible (0x4000000480000304000000000000000000000000,0x404044664040404000404000000000000000):=k 9 4 8 0x5fba2884262b6cfe0847e624465db4a
theorem b354:Impossible (0x4000000480000300040000000000000000000000,0x404044664044404000404000000000000000):=k 9 7 13 0x8688449a22951b3ea09186892ce6088e1b99d314c336dea6e674bc91c69d4c474902e16b6d3105b5c2dca0d7791a7e11385a079e0120e68bb70b586d9d59d500d61afcb189371a871a7e1137dadb55bd8c891366b11d53
theorem b355:Impossible (0x4000000480000300000000000000000000000000,0x404044664044444000404000000000000000):=k 9 7 10 0xad952e78b244bc072b3596dc5a946395f29238d8a1681daa6ac754ebbac93af87930b9ce5d84ddab15be554036db35976f1dbc89e985b54ec6634e998db155d2784e7ab29b50689b429099f00749c57ee430a1a4d623
theorem b356:Impossible (0x400000000480000300000000000040000000000000,0x4000404044664040404000404000000000000000):=k 9 6 11 0xdb45bf916d62eb33481c6db4c6db594c359e43ab6b7c80e93449ac46a92dbf5c99e5559d195fbd5e9b68935b6de1e588eeb89b0b507d58b9cc3f3c488c1f2d4b
theorem b357:Impossible (0x400000000480000300000000000000000000000000,0x4000404044664040404000404040000000000000):=k 9 7 12 0x20d904cabd26d766ad3245925a8d9d65c8348135b8d6be48036dbd4dcbcf559ee4dad06a9e89d5e55403357ee471a4d623bcbf3b243ab6b25b441220c6ba4a24c078b66b52c5357891b8999a4ac98db6af2289b3588eeb
theorem b358:Impossible (0x480000304000000000000000000000000,0x404000404044664040404000404000000000000000):=k 9 5 8 0x22b0d7e176c32fcea60b94161d316987fe84762cb05a5ba08c8b
theorem b359:Impossible (0x480000300000000000000000000000000,0x404000404044664044404000404000000000000000):=k 9 7 10 0x94b22cfc8b6b178b58928c789410b6c37d485a9592d96e385b3561b1abdaa68d9c2d4aecac69b5b696df180226f972e61df165ed6c3533c3365958f18014aa34e6b1192daa4da4089a29126847bb648e5cdbc2db0d91093459208b2d4b
theorem b360:Impossible (0x400081000300000400000000000000000000,0x4444664040000000000000000000000000):=k 9 6 13 0x6235cab1d1daa130e436cb6041aec34c86b80f42adca0057f3069846a36d3a2d6432278d1f16a6490aef2b5c892c269ed7267c20734a9cf4a0ae6b
theorem b361:Impossible (0x4400081000300004000000000000000000000,0x4444664040000400000000000000000000):=k 9 4 5 0x156aed6a113157aed4418ab506b
theorem b362:Impossible (0x440081000300004000000000000000000000,0x4004444664040000400000000000000000000):=k 9 5 8 0xe5967291d38ecc56f8f28e7cb959a7ca46794aece0e6b
theorem b363:Impossible (0x400081000300004000000000000000000000,0x4044444664040000400000000000000000000):=k 9 6 11 0xa576481e453f214c13230b2244cd6215c8a69d56cf3e055e99260a6b8d649226f357685ee4c2ec935c7335357af04131686c910d773489c9093
theorem b364:Impossible (0x400081000300000000000000000000000000,0x4444664040004400000000000000000000):=k 9 7 14 0x62ede4629cc3eb240ce840a65422c4a5e9c9229a4534eab78ff3c4a813d3c4cbe44e6a39caa13089804450cd138790d22491536da352414d124589344c1e79426aa8735cee54179f084b322494d257d91a22c0783
theorem b365:Impossible (0x400090008300000000000000000000000000,0x4445664040000000000000000000000000):=k 9 5 7 0x2a64fb0c91af8006888d15144835d0600694b
theorem b366:Impossible (0x400090000300000000000000000000000000,0x444566c040000000000000000000000000):=k 9 6 10 0x6acde34891a01daa5ffc0ccd600f2e70222c3214a5dd71b60f89ba41477a5168903a57aa0782cf9da91065ce240592d3962eb41a4788d36917f3bb004d11ea5b53
theorem b367:Impossible (0x400082001300000000000000000000000000,0x4455664040000000000000000000000000):=k 9 5 7 0x106933924b6fbeb8190a4f501392273e61b68e0481b56b3481edc19edbac332752c6b
theorem b368:Impossible (0x400080801300000000000000000000000000,0x4457664040000000000000000000000000):=k 9 6 13 0x9a4440cf69a44197028b39ad5f337c4e01f09c6a0456dc1bad4e01ec6e5a375804256eb6ce0709ae752c26d1e408e0b
theorem b369:Impossible (0x400080001300000000000000000000000000,0x4457e64040000000000000000000000000):=k 9 6 9 0x59abb6472bde1588cf322eb3ca97ab076acd36b033da439573eeb0290560309ad49014479805a0387006b
theorem b370:Impossible (0x400180000300000000000000000000000000,0x4455665040000000000000000000000000):=k 9 6 9 0x103549a8730581480720169254b0f04d5eac8df9eabf109eae11e9f7aed5db83526ae92f40a6a00f938507302aa7a138291e53
theorem b371:Impossible (0x400080000300000000000000000000000000,0x4555665040000000000000000000000000):=k 9 6 12 0x8a8ae58824dd600336740d98175bf30da39b22149e1645972ec6cb657588c96c9d2a0a5bf5400975c0c33043b6cee580cf9f2742ed0ca96cb71976946cf6e800e35a08c89e53
theorem b372:Impossible (0x40880010300000040000000000000000000,0x404444664040000000000000000000000000):=k 9 5 11 0xed348f315caaade3799c982936db1ef5b52aab734cf6acdb18d62bd5b2476b8fcb
theorem b373:Impossible (0x40080010300000040000000000000000000,0x404c44664040000000000000000000000000):=k 9 7 10 0x66543120848fd588d745e38b42ba095824d84b5c537027262ac5941ac55005684e73950e51139ce553301a2aa34015b2546510c13675a62158d705d27cf414951e3b58b537a0d7c3
theorem b374:Impossible (0x40080010300400000040000000000000000,0x404444664040000040000000000000000000):=k 9 5 8 0x89ac7a285314c15102946035b8fb5b955bb608e92acc06954b74542f32a5893
theorem b375:Impossible (0x40080010300400000000000000000000000,0x404444664040000040040000000000000000):=k 9 6 12 0x114480d872fe479b2fc27365a73aa72b5bbdb2c057220642956a15969cccfbd4a251beda3fa824f5982dcacda6f1424140aadf92a759986d524442ea92218f181643424a2d4b
theorem b376:Impossible (0x40080010300040000000000000000000000,0x404444664040400040000000000000000000):=k 9 6 9 0x7a55bae68b1206489d67865342f04b931a80836070aeddb314a714436ce5bae68ba82263b6cf41d935c8d02a138242221354a708863055241bacd7ee88c49943f9328d754f1b6745bd3
theorem b377:Impossible (0x40080010300000000000000000000000000,0x404444664040440040000000000000000000):=k 9 5 8 0x20d42eaf201a61faaaa59341b8b397266cea9556cd06f9187c56f0a2757955301b55bd3
theorem b378:Impossible (0x40181000300400000000000000000000000,0x404444674040000000000000000000000000):=k 9 4 6 0x6cfd3d1d8ab66a19c8
theorem b379:Impossible (0x40081000310400000000000000000000000,0x404544674040000000000000000000000000):=k 9 5 7 0x2d6d30cbb31cecbb39015f664530c886799103
theorem b380:Impossible (0x40081000300404000000000000000000000,0x404544674050000000000000000000000000):=k 9 5 10 0x1563be26408dcb98d0a13a572a5598d6ae06e2447892665565b81ad571ba5b413688da899e3
theorem b381:Impossible (0x40081000300400000000000000000000000,0x404544674050004000000000000000000000):=k 9 6 8 0x326c42114130d4a8261a63d2950344c1755ba266a7996f25059e5098337cb028cb5192d24a735db1dc9895e8d1a3d049c90652f9ab6683
theorem b382:Impossible (0x40081000300004000000000000000000000,0x404444674040400000000000000000000000):=k 9 7 11 0xf2d4da90d4553589362a48995f74fb36c2ac488f1219876db3c488caac9a57492be3935c440d1171b95a519c15e22384cb2d98dde1b77dac58394d560bb27e5a2449035aab9d2da164d534fb295aaed1b1889244e6847e3
theorem b383:Impossible (0x40081000300000000000000000000000000,0x404444674040404000000000000000000000):=k 9 7 12 0x5adf3d36d10f2e422aa51f51e469e5cd1a95517eaf2aa78b66acbb0da277b4a974b2756a2d988df3e5444a95c005f3e0b95a2e0a8fa8681952ae66b8fcb9660352aa994db4f5ea046095796ecd7297c148e4b
theorem b384:Impossible (0x40080081300000000000000000000000000,0x404445674040000000000000000000000000):=k 9 6 9 0x328678576e123c013a95933c99eeab3c752de99e576f0ed6a567b448142375b956372c520a144598e49f02a870b97261f78558430a32c52c78520783
theorem b385:Impossible (0x40080001300000000000000000000000000,0x4044456f4040000000000000000000000000):=k 9 7 12 0x2cd53dc52a9cf6f071b96955368849eae9244a37daab506bd0bb723ddb75dc824cb2c4d4c29cb11864416543802e19e12341a9b699e3e0f4ea6e5d8e1855820cb8797efea32e8b8109167b6c0522b971270f0d66e5a560f557688c148f32c1953
theorem b386:Impossible (0x40090800300000000000000000000000000,0x404445675040000000000000000000000000):=k 9 6 10 0x12a4573692f4c47088e5e1d120daa6b12b7db05828d2022f064924d76c16c9d65041e45458352c94133e8b04a92b1da4582d02507a5970e4b
theorem b387:Impossible (0x40080800300000000000000000000000000,0x404455675040000000000000000000000000):=k 9 7 12 0xbb78f6226a811dd6a994025ae04270954b514582a84105c2a79178334f834eb3a5c024d66d777a9e3b1b967b78f2166c8b1cadd6b36d255c3f1bc7b1c9689b3a96bb47969f762960c6b
theorem b388:Impossible (0x41080080300000000000000000000000000,0x404445e75040000000000000000000000000):=k 9 6 10 0xb5ab35e9866cacbe2f4c46195da9c8608f976b866346bcb658658d16cf81e372c57aacf457ccb3726f9a4f96e560867b6c40d56a90d783
theorem b389:Impossible (0x40080080300000000000000000000000000,0x405445e75040000000000000000000000000):=k 9 7 13 0x256b8cb63f261b02cacba5fe5c2c5d699e3a0d1e58ed6f04ad731dd5365fe9f96e5a2f0f252d66fd7b660ed457e8230f24ab7abb2c57aa4f52c10435aadfaf1cb661ed4796dd4b5da2395a39949615953
theorem b390:Impossible (0x40080002300000000000000000000000000,0x404445ef5040000000000000000000000000):=k 9 6 8 0x396a15214b408d2e4431af6b45b6ef4aa2e6d8f411da8de142a142a04d6acb92ed20524e4651a614a5953
theorem b391:Impossible (0x40080000300000000000000000000000000,0x404445ef7040000000000000000000000000):=k 9 7 11 0x7382cf870f63c9c98e7059de834d57cfc593dcac68972f231b58d6a94e477fa1562892c39355b677a0d364897b02ae18b0156ed8635958ac69580ab92d7682f5f448202c1c9226ce34c470ede2b43b149566de2b43b0e4c68d3671a6a5953
theorem b392:Impossible (0x4000081000300000000000000000000000000,0x444444664040000000000000000000000000):=k 9 6 10 0x6edf3b539c097b82953b5a934e925b6d3a2f311aa883a49ef4f2cf6891e8a96aeb374990bc49e35e759b2764e9e34ace6f9f6fba11aa9e645d6fb64bf2dcb
theorem b393:Impossible (0x4000090000304000000000000000000000000,0x444445664040000000000000000000000000):=k 9 5 7 0x16a7c05a982d524841176ad43e296bb6e6d77de8d4dab
theorem b394:Impossible (0x4000090000300000000000000000000000000,0x444445664044000000000000000000000000):=k 9 7 12 0xc9f0326484e4f31bedd58c364b71b243663cc576fa02442e7c22e93b7a0d04ae90264b85c93ca1f1ab0511490a3e52d33265640bb4ed516bccc6d1e6328636c2133e60e9740aa8daec98ac03cc032ca619226a67c92d4b
theorem b395:Impossible (0x4000080010300004000000000000000000000,0x444455664040000000000000000000000000):=k 9 5 9 0xd504a939381bc3d51ad025e81ae1e20e6e1e05ed665d7227179636add335de82b6c723
theorem b396:Impossible (0x4000080010300000000000000000000000000,0x444455664040004000000000000000000000):=k 9 7 11 0x8bc01726835aac9dad14c5302c27a6190cb57394cc7390d5c35e68b1c1e6a8d74bc339a9cb20a53965c29e22325a3e08c0178b74732836d82b1e167b46f81aa56381b57ab6b603568ae4e4783
theorem b397:Impossible (0x4001080800300000000000000000000000000,0x444455674040000000000000000000000000):=k 9 5 9 0x159b00b6042f77a5d70a702822924cd56c0c948bc1966011080cd8dcb
theorem b398:Impossible (0x4001080080300000000000000000000000000,0x444455e74040000000000000000000000000):=k 9 6 9 0x32f8b02af4df3e564c127b7462b05c96a16a36b39a7484d9a96a8931ae183ec7835da45d66cd74a0cdd105e3a48160f6b01a35dcdc3c280b03f4af2f8ac02c458dcb
theorem b399:Impossible (0x4001080000300000000000000000000000000,0x444455ef4040000000000000000000000000):=k 9 6 8 0x66ef52b52622e17030608abf2c7e40f95d6eb5001f05b7e0d0986415225a400b07b5b53
theorem b400:Impossible (0x4000080000300000000000000000000000000,0x445455674040000000000000000000000000):=k 9 6 9 0x55097939a45a28f3ca6fc553e6037f874aa31a4580d91dd74abdf82a6479619b1e573e2960955a49d1c8cc6b5355527e6093e783
theorem b401:Impossible (0x4000000080000304000000000000000000000000,0x4444444664040000000000000000000000000):=k 9 6 10 0x17a90ab94df98856d6846903f6997af26efcc12671dc8f9b578b90069b3557235396abe02fc3f921341afccb9b2953
theorem b402:Impossible (0x81000304000000000000000000000000,0x4004444444664040000000000000000000000000):=k 9 5 8 0x627364ab383819cdc124fcc560f871084db6c002c39b34489c8b
theorem b403:Impossible (0x80000304000000000000000000000000,0x4004444445664040000000000000000000000000):=k 9 7 12 0x1393272fc9218d0291223e81919f3c5a7c23f84055caf6109b67e9f98d639100abdc439030306fceb3b5f2b9c411e8a6cd7bd76f4e0d15cb3e6d5daa5ffc52b5fa9ce53ea3e116ca6535b5153
theorem b404:Impossible (0x81000300000000000000000000000000,0x4444444664044000000000000000000000000):=k 9 7 12 0x3a412446c8e596cc6cb7953a725bd2d4131cd78e81522822032c78e9f20975a81f8c3234723d10fa369ab5db34e91a7d9028221ba50497881c8e1c223da468630ae0563556ad6894a91c0fd295242422c6b
theorem b405:Impossible (0x180000300000000000000000000000000,0x4444445664044000000000000000000000000):=k 9 6 9 0x5e7e90bf98b5c9f4844590d42fac5a7c7e616e49ac934a74bedb8d80fc5e65902549167b7096206e4dab059241aa3162f1b6b520b6b448908f82ca723a4c0cae7c7e4914b
theorem b406:Impossible (0x80000300000000000000000000000000,0x4444545664044000000000000000000000000):=k 9 7 10 0xf69f0f3b5ea8f11646aaaaa304a948a1f0e49dad8d0fc3da8186e8fd2a56324ed167af7e735b9325b08342ba07e60a131a62a85c6905dd96741036532848b729bf924c220a40418e6c67cdab
theorem b407:Impossible (0x220010480300000000000000000000000000,0x80220040000000000000000000000000):=k 9 5 9 0x1afb096c150d8b9588f8259ab0e2e15162cf9e586d2ee0916ab6d803519250b
theorem b408:Impossible (0x220000480300000000000000000000000000,0x90220040000000000000000000000000):=k 9 6 10 0x18a504a86d0cbba64e81451b1ceae23a1bfc01de48b64d0d4f170ee8e4b2675ba91e0006c104b8a5203f1c0de1a66d34e54117235266b5ff8591aace860a7cc16f9e8c131262deb
theorem b409:Impossible (0x220000c00300000000000000000000000000,0x802a0040000000000000000000000000):=k 9 5 7 0xcb486718167e98353c42b926c30faa15a9a53f5aa7fa61d543
theorem b410:Impossible (0x220000400b00000000000000000000000000,0x80aa0040000000000000000000000000):=k 9 7 10 0x1962bfad0245086856b8145915c46c8f5ee623786a3441ba9d8be4ae5c183ad546b21c132c81e60584742057da827b98e29a538c85113a02d008d0aec0382cce699fc3b8ad134501727998d94c835fd6990eb652180c80cd4743
theorem b411:Impossible (0x228000400300000800000000000000000000,0x80aa0840000000000000000000000000):=k 9 4 4 0x92a8d3315c59e6d40e3
theorem b412:Impossible (0x228000400300000000000000000000000000,0x80aa0840000800000000000000000000):=k 9 7 10 0x18d0d23c415008098a99ec9305da99ccf68b12942cf0ae72098ac174a50026c5b2d920862da6972517d77db5d044a6334ca002744d56bf20d4a715d54c9348cc8a94a9e7395b6e74115da46a536983b4715581663
theorem b413:Impossible (0x220000400300000000000000000000000000,0x8080aa0840000000000000000000000000):=k 9 7 12 0x3da94a1048c8b770396a7f596da0d423b0f26c518a32a34c971aba9e1522a8a9178c03d7037cf0c1a704e94c9036e98d723529e590cd6c2bd6b346be0f6d73d704e16c0d7bfc625b2e006e4ac1ebe2e8663
theorem b414:Impossible (0x20000c00300002200000000000000000000,0x200080220040000000000000000000000000):=k 9 4 7 0x316ccd6206f04e6685349e2d0a10c86cb3
theorem b415:Impossible (0x20000c00300002000000000000000000000,0x200080220040000200000000000000000000):=k 9 7 12 0x36baa07bcc81b52be192cf77bca8c4df69d388b28309b2c608582d52e5442519168c2851eb72c26b1052c68feb5d94d848b15e853ee693407574a72848ba66f92bfa096104af6b806ad71dd39b7d4ced904e668530b29a87d2e79833
theorem b416:Impossible (0x28040400300002000000000000000000000,0x200080a20040000000000000000000000000):=k 9 5 9 0x973b9025023164902c2ee1294eccf30f36a4d01a0eae46fb779b0402014332063
theorem b417:Impossible (0x28000400300002000000000000000000000,0x2000c0a20040000000000000000000000000):=k 9 6 11 0x13207c500151cb1682d61a88551dcc8ba1a8f8d54c82584d901a93854af7493f11911f1bd649a501953626991562ca30bdbc50c31a938531147aecb
theorem b418:Impossible (0x20000400b00002000000000000000000000,0x208080a20040000000000000000000000000):=k 9 7 11 0x9346b4697d2a4c7f67f35face6cac406696c5ca88d00c4dc91d3cf364f0ca07351fad1a93fd190b800b6df726e00288a8c66817a40cc86ca0c9ee237b9c2418a99c233789bb209a46211a430e6435284a74da17ec7fa43bc8918b31c53
theorem b419:Impossible (0x20000480300002000000000000000000000,0x208080a20840000000000000000000000000):=k 9 6 15 0x10bdddc9d2ec6268b1f44cd76705964e8634cccd23e09881c5a62b6cf68745622c3518e748c0b3430ce1c35acc82e66b05628d183edf72ce11a939ac10de64c92a7fac010cd58b
theorem b420:Impossible (0x20000400300002000000000000000000000,0x208080aa0840000000000000000000000000):=k 9 7 11 0x560b26d2d8a72c506b5a8f54c8221b0e92d4a4e8e92d411a020be941ef590f1d3c1ff5b16fb5030627bec7bdcc6024c62f47937d8c5f5aa44090083e86c8d5e6255fbacaf712d2f72004f6a60370b992c68332e7d68c8663
theorem b421:Impossible (0x80020001400b00000000000000000000000000,0x200080220040002000000000000000000000):=k 9 5 7 0x1b636f9ec58e4182cc46bade24ad6b79b3df1690be69455a34cc72a83
theorem b422:Impossible (0x80020001400300000000000000000000000000,0x200080220840002000000000000000000000):=k 9 7 12 0x1a9751a6ac407b5468734b74a50720beb62c93a790619ed8a4170439c5c2d44188d0e096cc5ac7689152942c11493a6e5dedb3d14a4bd704f16a12bd763bbcf9608d705eb12cc6c90a304a0e1142e90c66b05e53
theorem b423:Impossible (0x20041400300000000000000000000000000,0x80200080220040002000000000000000000000):=k 9 6 9 0x3aa834e8cc5edf27200dbbe462565a5da7b3a751ba58f3190c06e9e3362baa58b19a4331c8dd2e2518b3ab
theorem b424:Impossible (0x4020001400300000000000000000000000000,0x802000c0220040002000000000000000000000):=k 9 6 10 0x1ab5086fd640d454c7b3a4989666a2a75c528e54c3164329c65c9e6f1256336aff29a8aed30ade95bad40632a7d5d2502d4640f25a45ad2051c6d3aee7bad51a03192d2b962cf6b
theorem b425:Impossible (0x20001400320000000000000000000000000,0x842000c0220040002000000000000000000000):=k 9 6 10 0xb5d24331e9b79a090eb99f6b84ebc90ade659349251e0e55f6ab33a3975912b6116a931e53
theorem b426:Impossible (0x20001400301000000000000000000000000,0x842000c0220060002000000000000000000000):=k 9 5 9 0x6b2c8a18d16085628c130a16b74982182b7a3b5981ccb7ec8851e53b278ad533
theorem b427:Impossible (0x20001400300000000000000000000000000,0x842000c0220061002000000000000000000000):=k 9 6 10 0x42f56d46d11db5880bca6f9f602d966338a2d0cd6a10c96333cd8b95b549cc0594a72f53e0986de687474d36cd73a0ed1a455c651b93246bf5623b2663
theorem b428:Impossible (0x24000400301000000000000000000000000,0x200081220040002000000000000000000000):=k 9 6 9 0x1cbb9a1294035f5ad6421fbf4b35161a74f0374b51ed60adf8e051c2c32dab40e286154991198d0b
theorem b429:Impossible (0x24000400300080000000000000000000000,0x200081220041002000000000000000000000):=k 9 7 10 0x3b3e50a4bb5a115304a8c4c1da7a422520f7d650b8e74b4a85ed576eab1cbb36b95039093d74af36cb42e6b34d92d6cd3ece9ecb4ce0526f939a74ce6d562391fa66bc93b8edc1e25cbf488d7375fc55603
theorem b430:Impossible (0x24000400300000000000000000000000000,0x200081220041082000000000000000000000):=k 9 7 12 0x66ede0b76b4739fa7480e874b0d5734437681ca74cd19aa1b969944e0729af72ccdf3947ce503998d72e47c37cf2e13514217b5a48f9739eada508331ac537d2f900d93d523166c4c1690d2b4e9f4b6b840f94e0b
theorem b431:Impossible (0x10020000400300080000000200000000000000,0x204081220040002000000000000000000000):=k 9 4 7 0x1969979000f691deb94e375a50436b42
theorem b432:Impossible (0x10020000400300080000000000080000000000,0x204081220040002000000200000000000000):=k 9 6 12 0x3130d57b9a390fac76b45a8588e733936757ce446e42ce72079124c72079aaaead32ddd8be532f22168e7b486f5e343eb29a85e3b59d3
theorem b433:Impossible (0x10020000400300080000000000000000000000,0x204081220040002000000200080000000000):=k 9 6 9 0x149c5ebc76b429ca4d021074cc99a5c843df2942dae6b1da635699cd31af534ce9ee5084645838b639e2619a924793589f2b5ae50bdca928603
theorem b434:Impossible (0x90020000400300000000000000000000000000,0x204081220040082000000000000000000000):=k 9 6 9 0x7cb3316f51dea43275ddb1de5d4ccfadf32952674033da2c3e04d560b32982de0c4728262d46b5058b5bd7c92da1cca65b5867b458b5a4deae4923408490054e5275a8d0b
theorem b435:Impossible (0x10020000400320000000000000000000000000,0x80204081220040082000000000000000000000):=k 9 4 7 0xeb23ead2f5e9f69d3f6b24aa80c1b9653
theorem b436:Impossible (0x10030000400300000000000000000000000000,0x80204081220060082000000000000000000000):=k 9 6 9 0x6370aefabcd2da849aafa21a64e433146c9dcb324193e8f990166c9504156eb1c8b32da45e53
theorem b437:Impossible (0x10020000400301000000000000000000000000,0x80214081220060082000000000000000000000):=k 9 6 11 0x1c6ce4861669d2cd3dc218edf85f8d8e1091f464d2d463b55913446b7850169051b538752e4fb5420c668ed2a6347a827c47cc8210b3bca9d807216721cc59e53
theorem b438:Impossible (0x10020000400300000000000000000000000000,0x80214081220061082000000000000000000000):=k 9 6 11 0x313b7bd18d0192ede435a9947ad09998b4065b5e8e9cb4c96d01ede841cecbdce9755e54fb5ae4cf073b885fa5c98bcb55bad12a741ea66872031cc8c59b13
theorem b439:Impossible (0x800020000400300080000000200000000000000,0x10204081220040002000000000000000000000):=k 9 5 10 0x273392bdda7a897f3c82966335a90443b4a8bef04c340cb89faf12603301a3
theorem b440:Impossible (0x800020000400300080000000000000000000000,0x10204081220040002000000200000000000000):=k 9 7 11 0x106f09bc89969120d3a73464c92eaa4c69eb848df3c7122647764d77f081424a0e19a0d2a164a90cc4983374a50c939325aed36c14304b4586f96c3049294cf96a90a9a28773638ecb2613489c848952406603
theorem b441:Impossible (0x880020000400300000000000000000000000000,0x10204081220040082000000000000000000000):=k 9 6 12 0x2368571a35107677bd964a7f374a0ebc877334a0ebd6abb6235f3a352193c49a7af200cca8a401da513270ca6f58ae001548046ad64b5a8818bea24a81630d0b
theorem b442:Impossible (0x800020000400320000000000000000000000000,0x90204081220040082000000000000000000000):=k 9 5 7 0x2156b4f94905bf4769d4c8d1a5a8f6915215080e659e53
theorem b443:Impossible (0x800020040400300000000000000000000000000,0x90204081220060082000000000000000000000):=k 9 6 11 0x11b74f4da8272c44279d8d0a20d2c978b0b51ca40f41a9d2e1eac8302500c5acd125d00925af470ac523506d309b812a4b64e97092b1685b53
theorem b444:Impossible (0x800020000400300000000000000000000000000,0x902040c1220060082000000000000000000000):=k 9 7 15 0x18dca565b3a329dccc6c394d81ed5ae99916fb5d3d5e96519681c98e4906444c92329f56928e1487b92a6862d92d45085b1305af5540b5e88b258ee24f49adf24bb5bd62d527235545b25d5114d193b4bde0b4c9a3667c3
theorem b445:Impossible (0x40000020000400320000040000000000000000000,0x810204081220040002000000000000000000000):=k 9 4 5 0x4d9e00dd3d47b42a37e53
theorem b446:Impossible (0x40080020000400300000040000000000000000000,0x810204081220060002000000000000000000000):=k 9 5 9 0x1f2146ca0c062dc007fa422a7d94bd89c1c9eb75e034c16c3001938293
theorem b447:Impossible (0x40000020000400300000240000000000000000000,0x890204081220060002000000000000000000000):=k 9 6 11 0xd2c4637e936f52d7c104c0681f6feafaafd8b371bf40340680feb6beac2cc6a5305bb4a41aca623473e4346cfeb4b
theorem b448:Impossible (0x40000020000400300000040002000000000000000,0x890204081220060002200000000000000000000):=k 9 5 8 0x860b9042876b6c8b3ab64b94245ea40f6262bc3ca6235ca122f4b
theorem b449:Impossible (0x40000020000400300000040000000000000000000,0x890204081220060002200002000000000000000):=k 9 7 14 0x537e69042eadad20664376b86e45b7151916f92601751f295837729c917d9e18ab1331b8439166a016b53848fd2ca776bb29b5931aa32895f0fb25b5475387089895833850e04c4f16a8163965916eeb5a8a305b94c8bee6f95af878e48b4b24b935321ad451c247b90b3154bdca122f29d33
theorem b450:Impossible (0x8000000000030000400300000040000000000000000000,0x40810204081220040002000000000000000000000):=k 9 3 5 0x577669980c5c993
theorem b451:Impossible (0x8000000000020000400320000040000000000000000000,0x40810214081220040002000000000000000000000):=k 9 4 7 0x5a4046b10d1eb4bdaace53
theorem b452:Impossible (0x8000000000020000400301000040000000000000000000,0x40810214081220060002000000000000000000000):=k 9 5 9 0x23b6d855e19a2d85ca2d282a7658265c4b00ea97d9e200133
theorem b453:Impossible (0x8000000000020000500300000040000000000000000000,0x40810214081220061002000000000000000000000):=k 9 4 6 0x597262dce57da3daa10b02dd61b2d4883
theorem b454:Impossible (0x8000000000020000400300000040000000000000000000,0x40810214081320061002000000000000000000000):=k 9 7 11 0x22a44740d115261cf7285b407be56b4169d3a910bb207dac39d977b4a98986e2412e5668d8243265b779792a765baef701a2e9f414613938459d7c2b480587cdf2a087691600dac99833acb9099397a12cb6d9601cb
theorem b455:Impossible (0x80020000400300000040000000000000000000,0x8000040810204081220040002000000000000000000000):=k 9 4 6 0x19699775b242fb24912f8191eb8ce02ae03
theorem b456:Impossible (0x20000400320000040000000000000000000,0x8000040890204081220040002000000000000000000000):=k 9 4 5 0xe97a84860356bed66340653
theorem b457:Impossible (0x20000400300000240000000000000000000,0x8000040890204081220060002000000000000000000000):=k 9 5 9 0x172edff80dd09169932dbd7e5309a8de3b12bb6ea55d298803
theorem b458:Impossible (0x20000020000400300000040000000000000000000,0x8000040890204081220060002200000000000000000000):=k 9 5 8 0x764480764dbb3000335510a400c4fb22401cb51bc3
theorem b459:Impossible (0x8000000020000400300000040000000000000000000,0x8000060890204081220060002200000000000000000000):=k 9 5 10 0xa69319929660949eb264f86e4eb743213019f64c8c4f52244c155a204cb2c8b
theorem b460:Impossible (0x20000400300000040000000000000000000,0x8008060890204081220060002200000000000000000000):=k 9 6 10 0x12b170b4f04adc8b22c5045b25469e8bd1f355b8453ed72354ec47cca663719a15aee103dc8b2a08b9ce93735335be76bcb067d919ba464d8992edf94e1cf3
theorem b461:Impossible (0x20000400301000000010000000000000000,0x810204081220040002040000000000000000000):=k 9 5 7 0x31a277231a842dd871343b813072ca6cb77bfa991899cd2a6a3
theorem b462:Impossible (0x20000400300000000010000000000000000,0x810204081220041002040000000000000000000):=k 9 7 14 0xec89002a5ed2a1312bac91fe946d6520b25f3e19af09b303df2834ac558aeb16764abcd58f977b933060cfb201987472c7249f1da49f06664d603359d189f2da7f5864660aad204bf04d7c3
theorem b463:Impossible (0x20000400300080000000000000000000000,0x810204081220040002040010000000000000000):=k 9 6 11 0x6e7b3a7c11a8f790f26ad106aff5bcd06e3454eaf735fffac65648794c9729698264bc5a5ca65bad28b5de294f6b8dab96a68389d4c8c5f106694d0b
theorem b464:Impossible (0x20000400320000000000000000000000000,0x810204081220040082040010000000000000000):=k 9 4 8 0xea54f2b0218fd3f196653
theorem b465:Impossible (0x20000400300000000000000000000000000,0x810204081220060082040010000000000000000):=k 9 7 11 0x1a5f27c5a625a6f99e6135299a41b8a98e2ccf372c8b4b11a74bda9445edff5d467dee3e50ad76237afda429e704c72abf46422de6ef72a033d2d466901220bae588859029a47fd7a4d4ca6a2ce7b99c02d89a67102f870a45e53
theorem b466:Impossible (0x2000002400b00000000000000000000000000,0x20080220040000000000000000000000000):=k 9 6 10 0x5cfc575816995cf97dd2ad8f02d0d6391cf9775601706b4759a466e563e597334c8e2b
theorem b467:Impossible (0x4002400b00000400000000000000000000,0x2020080220040000000000000000000000000):=k 9 5 6 0xd327a0daad06d5e65fab9226da7dc955c8d26fd12b9108173
theorem b468:Impossible (0x402400b00000400000000000000000000,0x2024080220040000000000000000000000000):=k 9 5 7 0x103573e23865b29d0d864c16d5295b874e476be9b250b79821973
theorem b469:Impossible (0x2400b00000400000000000000000000,0x2024480220040000000000000000000000000):=k 9 6 12 0x1af9c4a42ad35d258faccad6463c72659be073018b0fb5cf6e18d61e5737826d4c99b314cedcadc557c3b5b5a23266df52e43a76992d120b68b71099755827e90690aae47a3
theorem b470:Impossible (0x2400b00000008000000000000000000,0x2020080220040000400000000000000000000):=k 9 6 9 0x333eaa1cb84fd1938fd62aaa133c71f960acb558b3f4f1cea2ac6a94dae4c52e0c8eb1a455cc8f868b25278af0709e3e812d4a7110d6b
theorem b471:Impossible (0x2400b00000000002000000000000000,0x2020080220040000408000000000000000000):=k 9 6 11 0x1f984e8f2d94cf202ccc690d20646de48c9c8b1ba76ba0d92e8a2af36fb4224872c32d4f8379a04c65be825bf5947986d2e643d2c719a371a0d32f22ce6b539e3a41cd6b
theorem b472:Impossible (0x100000002400b00000000100000000000000000,0x2020080220040000408002000000000000000):=k 9 4 6 0x1aaae8f4915386df8769239773ad562b
theorem b473:Impossible (0x8000000002400b00000000100000000000000000,0x102020080220040000408002000000000000000):=k 9 5 8 0x6b5c0cd1ac8e8b80d69d60c32f128a9c3661b54955f0ec69966469e966347899919722b
theorem b474:Impossible (0x2400b00000000100000000000000000,0x8102020080220040000408002000000000000000):=k 9 6 10 0xa9d6e1b47b9d39a35c22a47983392ac8ede19d451b365ba06a2aabf52e60a6a5dcd87591d1701ad3acd4199978c9f466b7c1a64715ea4dbea76aabe1f13
theorem b475:Impossible (0x100000002400b00000000000000000000000000,0x2020080220040000408102000000000000000):=k 9 7 12 0x188b72dbe5a4a088e5a272bcae9c7034ea28dbc958cd6a7736fea6ddcb7489331f2b934b8029d71583853924890e6b5daaa8d01915c2bb7cae4e5d19d45613f5e1f5dac710683334cd66cfd4cee0b9d53
theorem b476:Impossible (0x2400b00000000000000000000000000,0x102020080220040000408102000000000000000):=k 9 5 8 0x6d164ad52716b550ef63c0eb4cb8e751463348df2b6eb878991d714e3
theorem b477:Impossible (0x202000400b00020000000000000000000000,0x20082220040000000000000000000000000):=k 9 7 10 0x1ebe99e1865becf19b2d841b64c4d732319a75a172a0c5ca5ec4e41d316b92625f675ca5f23bc9b0eb21de4085faf3d4ef324c544d0693045836e61874345b2ac5a2d92c86a559d88746cce8a3
theorem b478:Impossible (0x242000400b00000000000000000000000000,0x20082220040020000000000000000000000):=k 9 5 7 0x116c13ebb3a5fcd85899d633bded9ed264cd031d8a354a9d865743
theorem b479:Impossible (0x2202000400b00000000000000000000000000,0x60082220040020000000000000000000000):=k 9 5 8 0x392858c73e4d6182da1c5f198b808c5e6d9e0ee29ca3
theorem b480:Impossible (0x202000400b00000000000000000000000000,0x2060082220040020000000000000000000000):=k 9 7 11 0xdab9525d3177971e55e44863e541ea6e90c951e7597a48e16162b51a7435b2a93b26dccd4c74298b3d9af33d20554d1795aa58954a311ea54ff50f258b91a5aa66f0648c66b3726f1246438585b3de528d2a1933
theorem b481:Impossible (0x42040400b00000000000000000000000000,0x220082220040000000000000000000000000):=k 9 5 9 0x252ea4cc06a24d16f676b1239604fb269f202725f25c6c91200d72f2b
theorem b482:Impossible (0x2040400b00000000000000000000000000,0x260082220040000000000000000000000000):=k 9 7 12 0x55e00a60866a6a47e271b05563cc30c5c7c4db99a47b8970da62255cdc7a578e595cac9d8925816cbc7ecd02ee32acb2a7a35c5a72b5cf15bef69138cc54cfeb9124f36498c8639cbe860a644a6a44b21c009933
theorem b483:Impossible (0x6000400b00080000000000000000000000,0x2200c2220040000000000000000000000000):=k 9 5 8 0x933efeccdecc766934989911c8d73c4ec45027d9d2fb3f5b2549828603
theorem b484:Impossible (0x2000400b00082000000000000000000000,0x2240c2220040000000000000000000000000):=k 9 6 9 0xaa03e8169d2f3ecf19aa73bae74b62d56af3a01ecb643c1195066c83a01a1609324e85f443
theorem b485:Impossible (0x2000400b00080000000000000000000000,0x2240c2220040002000000000000000000000):=k 9 7 10 0x3abb3eb123cd9693019ace864d980bed62126fb58889df1400c16a122ad10807b4fb327324a68e035cd1ca6f1685ba93078ec42ecfd6995bd66b1364a150c0604d46da4c982d1393247cce8b
theorem b486:Impossible (0x2000500b00000000000000000000000000,0x2200c2220040080000000000000000000000):=k 9 7 14 0x2e70b83268a83b35c892d20c29bd06d9556834a83cd0b06af7526497f582e404c4c145532546d31c8b741e5458aa0f292d12e4222b700344a22c4004e301b27b901ec932b42c11c5723
theorem b487:Impossible (0x12000400b00000000000000000000000000,0x2200c2320040080000000000000000000000):=k 9 7 10 0xb9b5b67bb3e5fae6f6cfe7eb050b06abd1a279ac79aad050bb3827ea86cccc69336b82cc9a06aba2c557223664d0355e56e0c9f672fdbd3347e52d7f9a180d36a397d964236b945723
theorem b488:Impossible (0x2000400b00004000000000000000000000,0x2300c2320040080000000000000000000000):=k 9 6 9 0x2d9bd9979aa03c4132460aacde4cc06aa4de73230bbc9b0477993ed0170a17e709ed48018f3ecfa446aa853cd56f8a00b84813280743
theorem b489:Impossible (0x2000400b00000010000000000000000000,0x2300c2320040084000000000000000000000):=k 9 6 10 0x192a05769821340bcac561500114efb9258204e3e4b310a44d36a798270f2a08a2d724c94a1eaa8b89b27dbed069307922abeb2b29ae5ec90f5cf975219302743
theorem b490:Impossible (0x2000400b00000000000000000000000000,0x2300c2320040084010000000000000000000):=k 9 6 8 0x6347be1fa905b231e13341b3522d26dc79da6ab119a4438257663cb4e53832654c150e2cf21db54216b4ce5603
theorem b491:Impossible (0x2010008400b00000000000000000000000000,0x22082220040000000000000000000000000):=k 9 5 10 0x7e40e649aa5a255015595ab384281ca28efcc02713a502512395d525314f85502683
theorem b492:Impossible (0x2000008400b00000000000000000000000000,0x32082220040000000000000000000000000):=k 9 6 11 0xb4c9e223bf84ce5669a2ef6973c47719b23ca72cd6e938bab2d3c5e294c399ad35b43d4d96758e51f0c4e80263bf8b2d0b
theorem b493:Impossible (0x2000000008400b00000000000000000000000000,0x2022082220040000000000000000000000000):=k 9 7 10 0x1f9b18118a41c6416872867499f3a35cd173eab2be1c2b1772a3f28738ae143ba162ccd691e36fe56839d17e5050c0699f3a35ce8916ab2be1c6da2720e45644e334703a2d062170b47b20ee4ac4e2b84d9f020e1ad3
theorem b494:Impossible (0x80000000008400b00000000000000000000000000,0x2002022082220040000000000000000000000000):=k 9 5 7 0x9b4970947e201ae4071ff47592d50d7a3fd16d767c3
theorem b495:Impossible (0x8400b02000000000000000000000000,0x82002022082220040000000000000000000000000):=k 9 5 10 0x11903b9387d1075aac4085d2b2a150c09f434d162033098e43917ead5650e1a13b3
theorem b496:Impossible (0x8400b00000000000000000000000000,0x82002022082220042000000000000000000000000):=k 9 7 10 0x8b2902f032a0ed7b4de1384c36e08bc07163451c24061d96c656cb2901a0c89faa11b715c0032e3ad3e0120e1384d96290b0f6069cf3154109c3e5427820c89fac6d0e3122b4dbc351f33
theorem b497:Impossible (0x40020400b00080000000000000000000000,0x2208a220040000000000000000000000000):=k 9 5 7 0x196415f7c63364e75458e74f1cd93061731c8f22b8cc1765d2ccb
theorem b498:Impossible (0x20400b00080000000000000000000000,0x6208a220040000000000000000000000000):=k 9 7 12 0x2a68e678134a320dd54eb33cd267c8f11588d82013876be10bd48324172c9b73b58a36feba4bcef26cc1b97a8932670966e093a6834ebd68b04c566ce133b68baadd6a88a9dba597311824c94b44bc5390b9953
theorem b499:Impossible (0x200020400b00000000000000000000000000,0x2208a220040080000000000000000000000):=k 9 6 10 0x228570e3146d63c38834be52bdcaece588a59c1c135196658e4a94eee4228b7daa314f17a3a1282bd2c1db04c398b3
theorem b500:Impossible (0x80000020400b00000000000000000000000000,0x22208a220040080000000000000000000000):=k 9 6 10 0x8678235cb99ded2e6a352f72f1d2b973ae32e5f7c6629c66df6834b8dab4402c42d56f13a944728af920dc964755c3
theorem b501:Impossible (0x20400b00000000000000000000000000,0x8022208a220040080000000000000000000000):=k 9 6 10 0x1cf006264380c5a60b50914272de6ca7c216aa04f87390662cc46b28b3826cbcc8208d026cbcc767f4a364d507f5e845d6b05cb8c81f928247c3b4e072400cf4b
theorem b502:Impossible (0x2008000400b00000000000000000000000000,0x220aa220040000000000000000000000000):=k 9 7 14 0x19ae06f3e10e2721ee9952fc442959b8d7c3455a7a1d5960b0b95ca74bbb18016b4c4e534381a6de86f8aedd51a46879f17c1c993630eb2ecccb81bc7c5595e5ce94c5f81cdc02c32d4995155e8979b2cb80d683
theorem b503:Impossible (0x208000400b00000000000000000000000000,0x20220aa220040000000000000000000000000):=k 9 6 11 0x4c98ca50e53a0665133e059e6da271a2ed74ce93339aed7a2718b1b99aed7360f15275a7d041cf38a6cba9a1a97f49d6238dba790d4a5031fab0d24a38c0b
theorem b504:Impossible (0x20008000400b00000000000000000000000000,0x22220aa220040000000000000000000000000):=k 9 7 10 0x119739804d0f573f13118281017898162345b88d4a794d5a828714cd7e96046b29d62cf280952f1ca180cb6bd75a06e2a816989828731da4dbd3d4c1409b01218e1204f1243de39cb6191c01a0a1953
theorem b505:Impossible (0x200008000400b00000000000000000000000000,0x222220aa220040000000000000000000000000):=k 9 6 10 0xaa0848d030f894c555ba0d2c572994d5672a53402ce134463440b52018bf02a62a359280066e3
theorem b506:Impossible (0x2000008000400b00000000000000000000000000,0x2222220aa220040000000000000000000000000):=k 9 7 14 0x2da270004aa00c63dd1fcc8c87d2314326c4cd78bc5008050d1aae1aaa97469b90e28eb79a3c3e609e035c245569c206264a950972073a1a3c32a6bb4083453628e4c862e401833
theorem b507:Impossible (0x8000400b00000000000000000000000000,0x22222220aa220040000000000000000000000000):=k 9 6 10 0x4365bf2df321aacd12bf827e8030de68021b8e14a695ed7243ebd994dafdfedcdb7c9e73331ae7e9ceeb3cf29c6da1f13e5039ae9502a60483
theorem b508:Impossible (0x400c00b00000000000000000000000000,0x2a0aa220040000000000000000000000000):=k 9 5 9 0x5acdd73c0c9b2d948c17c20c1940341a0296f31ce2c4a10e869033
theorem b509:Impossible (0xc00b00000000000000000000000000,0x2a4aa220040000000000000000000000000):=k 9 6 12 0x2593b282e138beb80b741800654db38fd69073e0cb81288b830b51a4658d6aa4b81c992e001c8d4459d04a10cb280b28129b9d4196a94382e1d015301a5833
theorem b510:Impossible (0x400b00000000000000000000000000,0x2a0aaa20040000000000000000000000000):=k 9 7 12 0x6b5ca9bd0622ad963378a2be02a1c31c06b8cc57035b20060ba3ac56cfe035e9643794bbd9f15f0651af0b35a3c80e46498035899a6470b57c8165d70d49e377f13f290b274b78885966d3174c38a7898e71341a033accb
theorem b511:Impossible (0x8004400300082000000000000000000000,0x20080220840000000000000000000000000):=k 9 5 8 0x1521348f2a00a2c9247ce6eb44e4794d3a6c306d874a5bc4b4c0b
theorem b512:Impossible (0x208004400300080000000000000000000000,0x20080220840002000000000000000000000):=k 9 5 14 0x1932a5b69bf16706804c09f6c9d272319b43948100d619d7881300e6aa3c2a093
theorem b513:Impossible (0xc004400300080000000000000000000000,0x220080220840002000000000000000000000):=k 9 5 10 0x13b7389b44a19f5ab6868b532741e654e2e89a235c1aae2c875394b17a0b404c14afc4c3
theorem b514:Impossible (0x8004400308080000000000000000000000,0x224080220840002000000000000000000000):=k 9 6 9 0x11362681e74ce6b734945de5781cd8a26a8e768d79dbd5d36a33a2d9518e9b2c0b11c4d6ef543a1b253a226a5301893
theorem b515:Impossible (0x800008004400300080000000000000000000000,0x224080220848002000000000000000000000):=k 9 6 9 0x15655409289e7187a56b75a8253a107d71b502d325be0b37498e62e8b45a29a230e291ad6d3
theorem b516:Impossible (0x8004400300080000000000000000000000,0x800224080220848002000000000000000000000):=k 9 6 10 0x66e30c6a1cc6a53a668b74e8b52990cb6b10d345a55f8b75de257c6326f88a0da69904a8253a6649d3aa52990f53200101a761bf5a6e8705b45d55198d3c529f17a714afc5559d369c73
theorem b517:Impossible (0x8004400300022000000000000000000000,0x20080220840080000000000000000000000):=k 9 4 5 0x14e57bc91e89627958a568c3
theorem b518:Impossible (0x8004400300002800000000000000000000,0x200802208400a0000000000000000000000):=k 9 4 8 0xdb87882a22496ad389eb41f44580
theorem b519:Impossible (0x8004400300002000000000000000000000,0x200802208400a0800000000000000000000):=k 9 6 9 0x1122cbf16c644995ead7ee1c5a67cc5fba45ae4787233851901a26b894a08b21e7344a9e574c5df8135269d32b5045ab34c9d30f2a465692b546137e81aaf29916a96200e8b
theorem b520:Impossible (0x8006400300000000000000000000000000,0x20080220840082000000000000000000000):=k 9 7 11 0x4a1b4580b4e84525834cc94f212b49222f0906a34cc943b4abe4919a262b0b44a9c8b4c9b00bcac96235acb6a37b4dd7961620131c02577922da658315916c3856889c6a24cbd9485ac46c32b
theorem b521:Impossible (0x208004400300000000000000000000000000,0x20082220840082000000000000000000000):=k 9 6 10 0x56863a3021f32893e4234ec3156ce8ce64a440504c93a2801325ac385cad46c9aacbeb69d7a9b3f522c38c31660b1f2988585b48b55c1e53
theorem b522:Impossible (0x8004400301000010000000000000000000,0x220082220840082000000000000000000000):=k 9 5 7 0x21fbc9569c2acf523df8573c5aa21438b4e4b1dab7b0d392d51813
theorem b523:Impossible (0x8004400301400000000000000000000000,0x220082220840082010000000000000000000):=k 9 4 6 0x1da2008135bb9524bae0262b
theorem b524:Impossible (0x8004400301000000000000000000000000,0x220082220840482010000000000000000000):=k 9 7 11 0xc628dba72498f0b55871d6ab32f5a25beba3f5166c38cb0ca7e996257c2fce8d6f84b0d6988cb6c9e2213955c36e65d11ccdae496b4c52400b88697c4013679cd3f4a2d11a2d3a4520e13559d6a3
theorem b525:Impossible (0x18004400300000000000000000000000000,0x220082220841082000000000000000000000):=k 9 6 10 0xb505a45ba711688c5502577b70603951009b309a6c4a5bf934315c01ce4b1e70a82c31a63981097012cf0382ce4b1593f2b91e2d1616d0262b7545da458052582bccaeab
theorem b526:Impossible (0x8004500300000000000000000000000000,0x230082220841082000000000000000000000):=k 9 6 12 0x44668d38a8b863998dce4b189826de251c966354308ac0f4da94c25af8364b46e99251ad72ab49e0acf14683872b
theorem b527:Impossible (0x4008004400300000000000000000000000000,0x230082320841082000000000000000000000):=k 9 6 11 0x132f45b6f9ab0090715a5196901da56805e8d11e4730b85faca12d86e3969a1258112b34e9e564bc74f95873
theorem b528:Impossible (0x8004400300000000000000000000000000,0x4230082320841082000000000000000000000):=k 9 6 8 0x10569e015c15ced2055b70725c2d2da94f2b19b1580d5007a22dd87094a1d2d68e0e968d38a8f9274adf818809a5743
theorem b529:Impossible (0x1000c400300000000000000000000000000,0x28080220840000000000000000000000000):=k 9 6 10 0x14ad9d007fe6d22ceab3104c1691ee996f2be039e500d1aad32ade092351cad6ee9447d0d5e1b3d61a49681725fe75bd5635760732979d563ccd547de29e20a409e17eb74683
theorem b530:Impossible (0x4000c400310000000000000000000000000,0x38080220840000000000000000000000000):=k 9 3 5 0x944ba73072872ab
theorem b531:Impossible (0x4000c400300200000000000000000000000,0x38080220850000000000000000000000000):=k 9 5 7 0x16d62f0462abb66e92345b27d2a73355095c73
theorem b532:Impossible (0x4000c400300000000000000000000000000,0x38080220850200000000000000000000000):=k 9 7 10 0xedaa2224e5273940baa14c7328c704ff32ac305280bfcd56994a31e3440e63ce329791e294bc0b5488cbe39158b7c663bdbe307c5a263bd0d23cc48cd26259a2d93e86c5729f187374e56a3
theorem b533:Impossible (0x200c400300000000000000000000000000,0x78080220840000000000000000000000000):=k 9 5 9 0x1247bdd0d3fcc99d98bc09f59939385ea47809e292e523c0272902caecb
theorem b534:Impossible (0xc400300000000000000000000000000,0x7a080220840000000000000000000000000):=k 9 7 12 0xd47ba57827138dc2e57c413923cff2638ba196d303df8bc886b922b0ec7094d22ca1c178f2a4784758cd840fba167960a19281313f48f79a04825878eab04c8cc60c170a087eb21434cea38b22e2b
theorem b535:Impossible (0x2004480300000000000000000000000000,0x28088220840000000000000000000000000):=k 9 6 8 0x5245c51923c868b43847c164904b0fd48f82c124332c16c520f04c538b025a8f08664e26b0828ce5017c403
theorem b536:Impossible (0x40004480300000000000000000000000000,0x2a088220840000000000000000000000000):=k 9 6 12 0x1298c8b1880b07945616c962e246a5045bc301b6593156fe787c5ca62b32d56e9198c98d3395810b38643
theorem b537:Impossible (0x4480300000000000000000000000000,0x6a088220840000000000000000000000000):=k 9 6 9 0x4cc648ba49822fae5247f1b035e8459974b85c8c16ae48f231ac93c7f081b55e296f1e64d9685948c878c152d91aaf8e2ccb3acd26c1ee6992c1355b660887d78e148e2b
theorem b538:Impossible (0x40004c00300000000000000000000000000,0x280882a0840000000000000000000000000):=k 9 5 10 0x1d78be8f69960b70f438ca9c4b0f20abc5f29960b95f0d5568585b7050deb
theorem b539:Impossible (0x10004c00300000000000000000000000000,0x680882a0840000000000000000000000000):=k 9 6 11 0x29bca6c1e7f9aac1682822c97f26c1e7550d022ccb054504cf17842dd6aea52e750644582a833d0723
theorem b540:Impossible (0x404c00300000000000000000000000000,0x780882a0840000000000000000000000000):=k 9 4 7 0xd9a955434479270bc6c347293e324e5723
theorem b541:Impossible (0x4c00300000000000000000000000000,0x784882a0840000000000000000000000000):=k 9 6 10 0x10c31292723c48a6c14357c8bafcb2b0424599608b7b26cdd019216645c11245943557ee454087f916381164940b05896d9126cc8cd34332deb
theorem b542:Impossible (0x802004400300000000000000000000000000,0x28088aa0840000000000000000000000000):=k 9 7 10 0x355acaecad313ebec8d19647da6d24dfeb329ad92b40ac98acc7946a4594b5f592438c7b1b4129959ed02f6b709d56319963ce3374042cf2b50266d7198eb3654214398298d8b248f286566a3ddf8b5993
theorem b543:Impossible (0x800024400300000000000000000000000000,0x2a088aa0840000000000000000000000000):=k 9 5 8 0xe554aa99e75f055a2320198e33790e5ad0389331a8cae17e0916b
theorem b544:Impossible (0x800006400300000000000000000000000000,0x2a0a8aa0840000000000000000000000000):=k 9 7 11 0xabc06a2814a7aeb359aa9199057bc5a444cb159925c6f58b304d55aa8dca56e08b1175a67cb55220584cb3ac106ab2293f0c17d227226182b528b7ae28c6493a248d714642c912b77ad6b
theorem b545:Impossible (0x800004400300000000000000000000000000,0x2a0aaaa0840000000000000000000000000):=k 9 6 11 0x68122d1af216743449ce44a02c22ed683118b4c886216f0b47226e32b2da2434b5aa4f69d312e21a3db59123a093ce6fb45bed18604b463
theorem b546:Impossible (0x6400300800000000000000000000000,0x828088aa0840000000000000000000000000):=k 9 5 7 0x5640b8248aaa13579d74393d0d8aa1b27c2f41264eab85e8a1c51eb
theorem b547:Impossible (0x24400300800000000000000000000000,0x82808aaa0840000000000000000000000000):=k 9 4 5 0x462b47deca3de082543
theorem b548:Impossible (0x204400300800000000000000000000000,0x8280aaaa0840000000000000000000000000):=k 9 5 8 0xd96ce8dd344dd2831a02ee9b3c8a09d263faff2079185a07bd24c6509743
theorem b549:Impossible (0x4400300800000000000000000000000,0x8282aaaa0840000000000000000000000000):=k 9 6 12 0x325c08aca1443141663b36595f272a8607048edb2c0bd0327f35dbcd071723cb3d73a3325aad9aae7ccee6ae60878ece131358136555b341c1e71583541ccafeb
theorem b550:Impossible (0x24400308000000000000000000000000,0x828088aa0840800000000000000000000000):=k 9 5 8 0x136a9419dd2c5b2994203d114e16db04c6f44e95198d8beb
theorem b551:Impossible (0x4400308000000000000000000000000,0x8280a8aa0840800000000000000000000000):=k 9 7 11 0x5a9d126abef32e183476399f15e4d4cb0a2d7264c59ab17d74925a45e8faae92c5c4d823184d300596d61d0deb8cbf1931435858ba1c169962056282d1a38918604e16880919826114e87176b29f2a1817a3
theorem b552:Impossible (0x4400300080000000000000000000000,0x828088aa0848800000000000000000000000):=k 9 7 11 0x49e39d0262fc49d20be2d4d5722ee1ed3a72abc11846a4d604f474927dec45a75228b627ad1d0491ef15fa99634d1328a83e162f32e2f3347d3324f1f17aa930cb026aa25c013222b1a68c5e0932f4743
theorem b553:Impossible (0x4400300000000000000000000000000,0x828088aa0848880000000000000000000000):=k 9 5 9 0x1cb054991f2406a53177a503a82f467b740d3
theorem b554:Impossible (0x8410300000040000000000000000000,0x20084220840000000000000000000000000):=k 9 5 10 0x7327d245b210bd129d0840ce15421ec013172003d4c6406e4c55c82a34c55c887c3
theorem b555:Impossible (0x10000008410300000000000000000000000000,0x20084220840000040000000000000000000):=k 9 5 10 0x35a6d9693d701e67490b943f83d556a95cf11a9b34e75403
theorem b556:Impossible (0x8410308000000000000000000000000,0x10020084220840000040000000000000000000):=k 9 5 11 0x853005e900b7e7181002b1a4d36e23153a6e919bc790019d3a40597c2ab
theorem b557:Impossible (0x800000008410300000000000000000000000000,0x10020084220848000040000000000000000000):=k 9 6 9 0x45b648782747a990e4cd265e45570d9419ba528b78131725c1c345c00ce15bc0b051603
theorem b558:Impossible (0x40000000008410300000000000000000000000000,0x810020084220848000040000000000000000000):=k 9 6 10 0x72bc06a9a2d03f1f2a3dc863436673706b3f5b23a6d9b3c72758e64ef5d6d3670e54400e8b21a755b7860e001d73
theorem b559:Impossible (0x8410300000000000000000000000000,0x40810020084220848000040000000000000000000):=k 9 6 10 0x2cdd0f5e972675e9e1e20ccd2e5f53838b01a430188de09901d86c13ac3a63c0980cc558bf00658601d73
theorem b560:Impossible (0x48000410300000000000000000000000000,0x2008c220840000000000000000000000000):=k 9 5 11 0x169dce8026c5d16d8691c0d2f43cfc7160b946906765a2d7272933c560906e43
theorem b561:Impossible (0x2008000410300000000000000000000000000,0x6008c220840000000000000000000000000):=k 9 6 9 0xc5cf6096fe486c588d7382f96234efa12059a2d41b0e06ba72bf167f108d21ae4780c1ae296b
theorem b562:Impossible (0x8000410300000400000000000000000000,0x206008c220840000000000000000000000000):=k 9 6 11 0x1e9d24a689a8daae0e4b591a662b1a6c3130c547ab18656e91a4555f4ae91e393b23a8a367e9aa7efc199ad6836c87875cd92583
theorem b563:Impossible (0x8000414300000000000000000000000000,0x206008c220840000400000000000000000000):=k 9 6 11 0x256cbf1cf165f93a63dc769d0c9aa4e8e5235c9b04874675ced3c452d76a632baafd2c741632a4b
theorem b564:Impossible (0x8000410300000000000000000000000000,0x206008c224840000400000000000000000000):=k 9 7 13 0x7a58f85b6b8d726caaf2b4cd9f1522c7a96dacce564613419ad782f31df94e8db9935c83354c8cc7b9d1ca8299a65333cd32dcc15b93cce7a4338a72b218a4cfc584d12281a7087129523cd054d127a448dccbf2a45365d53aad6b94df343861c53
theorem b565:Impossible (0x20410300800000000000000000000000,0x2808c220840000000000000000000000000):=k 9 4 9 0x1974093924266b9a5fd28d9155e38a
theorem b566:Impossible (0x20410300080000000000000000000000,0x2808c220840800000000000000000000000):=k 9 7 11 0x46f1ceb268b188cbd499fe1c9d29d2a9ef762288aa91c56835268846130cb556655457f5aa6479cb24c460108acd562432f53202b8f3523c36754c97afd647d74590f14127062af8d551b812a93332e2b4b
theorem b567:Impossible (0x20410300000000000000000000000000,0x2808c220840880000000000000000000000):=k 9 7 11 0xe96a0b00bfad32ce62916f412814e1347d1ea240e5032feb658ee3cfa1c87078ccd160f0e7062193a4c7745b0404d5223c723cc9968903c1988d73c46d8d5526833c1f92045b248a1c9206605a8f4b
theorem b568:Impossible (0x200410308000000000000000000000000,0x280ac220840000000000000000000000000):=k 9 6 12 0x2140a5b84d021618a2d564699784c5a2c563d06b479ab118bfad928c151af4b14812b0b6b0d8ba31596d31c5d0f940f62b13dc8899b02cd183c18c4b3c5f9c6a98db45e7008c643
theorem b569:Impossible (0x200410300080000000000000000000000,0x280ac220848000000000000000000000000):=k 9 6 12 0x759029a5b7990020b023da24c38af920d5308acc8b6d17c5d0f97c0d6972ae49cb024458b88d0024c48ea82a806a7459ed9e5f1c67305860443
theorem b570:Impossible (0x200410300000000000000000000000000,0x280ac220848080000000000000000000000):=k 9 7 10 0x5b08b9fcb5500c5ef321f9bae1000a033166044b4085409c6d1611152e30a63933c5be73a4b0f182a4d53a4b10e9e30523fad8be4f2589a2c1e0435de6441e43bcb941f6009030f4b
theorem b571:Impossible (0x2410300000000000000000000000000,0x282ac220840000000000000000000000000):=k 9 6 10 0xabc79ae960d56569990b5a664e6760b4438514b0aacad556bd1a656f8ae40c9e6d006af21c8e2bc7efc4c98d769a0b9e2d2cb2675a21833
theorem b572:Impossible (0x2000410300800000000000000000000000,0x282ae220840000000000000000000000000):=k 9 6 11 0x651e5a7dd805e335515825c99581f06d1072b26df2b5cd1f559934cf1e804a2f91fa5398049c9a2fd363112795833
theorem b573:Impossible (0x2000410308000000000000000000000000,0x282ae220840800000000000000000000000):=k 9 6 11 0x8d84932cf457d284d8a1c16c9e56183cb55d1604f95530d8d85082e8b8b460f026904da1835524c58160b59bf2993154be0a46a973b17644879630206643
theorem b574:Impossible (0x2000410300000000000000000000000000,0x282ae220848800000000000000000000000):=k 9 6 11 0x2317b00208d91b9c91aafd6998be4e0c6190e1289b1a07283f8882240b84e3703d183c4681604e924362c564f024530f4b
theorem b575:Impossible (0x410300000000000000000000000000,0x2a2ae220840000000000000000000000000):=k 9 3 6 0xd455388368b5837
theorem b576:Impossible (0x402000400300800400000000000000000000,0x20084230840000000000000000000000000):=k 9 5 7 0x17397c511f2a8c8626e492e1a28a92aaf93141e173
theorem b577:Impossible (0xc02000400300000400000000000000000000,0x20084230840800000000000000000000000):=k 9 4 7 0xdc8f79a5db619990d310444fc3265c
theorem b578:Impossible (0x402000400300000400000000000000000000,0x820084230840800000000000000000000000):=k 9 7 11 0x4e716e335cae50bca458bd969605a2d6a28d005c6196d3dab431b158a268a0900c4c0b0260a04632bb6db2026195e97170f6dca66106c5709aa3cac16b1705b27ef1daa7e4b17a5b2793c71e656858d3
theorem b579:Impossible (0x480020400300000400000000000000000000,0x22084230840000000000000000000000000):=k 9 5 10 0x20d4c99e0ac366bd4cd692b5a56534994930031e63b40ec4dc8d72b86e660b5ac8b
theorem b580:Impossible (0x400020400300000400000000000000000000,0xa2084230840000000000000000000000000):=k 9 6 10 0xb7722dcf99250b2dbb9a3ee48614f727c425a73982749848bfad6b24f016ecb04fcf2b14d5fa94e00de90fd5b192bdbb349b932827f5bed4ae834b88c9a694b4a1825c9c1e801708663
theorem b581:Impossible (0x400200400300000400000000000000000000,0x220a4230840000000000000000000000000):=k 9 7 12 0x3db618eac0235a44b5f2c176792d02825a1ef69aafc4570b97fd1a8975a6537da632be96be2ff2445b58b2a866b6a849b6db1b5256724598825ac8749a14991a6449cac12d3a4d8e92b59f3
theorem b582:Impossible (0x400000400300000400000000000000000000,0x222a4230840000000000000000000000000):=k 9 6 9 0x29245a7a64a995e2bd49970c92c5e29c885b2a7188073e68b6cbebb8d24b0e6b4e3ada3dc19c12c321fe5811139046b48715da6287c35ca6085a2d907dfeb51ab443e1bf3
theorem b583:Impossible (0x400000c00300000001000000000000000000,0x20084230840000400000000000000000000):=k 9 5 9 0x6e7727b50f7435c539cbd0d6161b468b94aba7ac99ee519b24587b44689341953
theorem b584:Impossible (0x408000400300000001000000000000000000,0x20084a30840000400000000000000000000):=k 9 5 10 0xc51691ea9ae4863a3351a6f405e385a6d320f740f445cad1215354a5233
theorem b585:Impossible (0x400000480300000001000000000000000000,0x28084a30840000400000000000000000000):=k 9 5 7 0xe70f248934f2a6aa35ae6e89ba2db202c36917a3d9bcb71943b3c6854a84547e2deb
theorem b586:Impossible (0x400200400300000001000000000000000000,0x28084ab0840000400000000000000000000):=k 9 6 9 0xda0437925e85b686246a10d73f7aa5a84362d768924353495314a9e2eca86a92198f963935f96d1ecbba01a24f2b
theorem b587:Impossible (0x400000400300000001000000000000000000,0x28284ab0840000400000000000000000000):=k 9 7 11 0x8dc711ac18fcf103c669274bfaec9110cc67b498544669ff4418ba48ae9ec590cac69bcd30b926e0791231461b6c89bb17a78a9131ee6cf0098b15223190d06d941e0455e2c680921e57a3
theorem b588:Impossible (0x400000400300008004000000000000000000,0x20084230840000401000000000000000000):=k 9 6 12 0x6e46ae6e9c192af59331c99032b68f311a7cc124328ea73595b419e862603dc8d0320b0b4da0dc29d2404aa172af58d2338c8d72ee435e819953
theorem b589:Impossible (0x400000400304008000000000000000000000,0x20084230840000405000000000000000000):=k 9 3 4 0xada9c7214b12ab
theorem b590:Impossible (0x40000040030000c000000000000000000000,0x20084230844000405000000000000000000):=k 9 6 10 0xd6ca8339593da6eb386d924d94acab71cd574e352b5c2ceb30670cdc6c105293858123269cad54d1701965c4d0261a762e4293a7c9c86b130e350699ed3e603
theorem b591:Impossible (0x400000400300008040000000000000000000,0x20084230844004405000000000000000000):=k 9 7 12 0x71a340220e34870e36e2d226e34680c5a7e545e2434bf510699f06839a2d65eb438e56e9d4705ce5c98c1e0726010d3b4a8d7ac687cdb204359512bcca86a0cd424e033e4933465403b13956238d213cf7214e92958590d7bf41330221af454ecb
theorem b592:Impossible (0x400000400300008000000000000000000000,0x20084230844004445000000000000000000):=k 9 6 10 0x18903a3196a8ccd73c15419cd3acc7771a65b553ee0346624b89b746b39134e72f47c440869b334aeb692d4a2ade24cb76dd99639522c6b4076dd9999309534eab
theorem b593:Impossible (0x400000480302000000000000000000000000,0x20084230840008401000000000000000000):=k 9 4 6 0x9cb64a9159271b8e68fe2cf8f59246b
theorem b594:Impossible (0x400000400302000000000000000000000000,0x200842b0840008401000000000000000000):=k 9 7 11 0x2da1f9d1f2987ada69151f93958d31488d22619869a44c731a3ec8a4c6fcd33632f1a64305af5190668fb314463f35ad06ab298b4490054026d9d3b5086ca8c2a110d342c46bd72bdf8580df0f79334662c5c79c1e818036593ca99f3
theorem b595:Impossible (0x400000480300000020000000000000000000,0x20084230842008401000000000000000000):=k 9 4 7 0xa90a009571a2e5dd6e40b
theorem b596:Impossible (0x408000400300000020000000000000000000,0x200842b0842008401000000000000000000):=k 9 5 8 0xa6a1c0b06dde459f1b6d9c5295a648848a35ad16c873a8cad1255d1844c3
theorem b597:Impossible (0x400000400300000020000000000000000000,0x280842b0842008401000000000000000000):=k 9 7 11 0x9354fcdc92486c311a1cd3fe86bf296487a4fce1324c70a103dbf5cac1696f5ad7997034caf736906f697af53206bc2d36f05cb31eb2668c054a655bf2869f2bd60354c92de80a99f3
theorem b598:Impossible (0x400000c00300000000000000000000000000,0x20084230842008421000000000000000000):=k 9 6 10 0x46a6d45b6dd79548b449b8f2ba9a24cbf72020bb1c2d55d6a9cbeb88b11f90525b044a7395aad6b
theorem b599:Impossible (0x400000480300000000000000000000000000,0x20084a30842008421000000000000000000):=k 9 5 8 0x2c86da3dc61c24b0f728447a2daad73a7424ad38058ae9e0b
theorem b600:Impossible (0x408000400300000000000000000000000000,0x20084ab0842008421000000000000000000):=k 9 6 10 0x569bb67729c5ae980af7a700bb2c55c99a913df158cd4cd1304e2377e68912334604cd4d4a9fe519a6538058d3
theorem b601:Impossible (0x400020400300000000000000000000000000,0x28084ab0842008421000000000000000000):=k 9 5 8 0xaf6d9650a231d24182b43fa5ae32058de5944b4a32b
theorem b602:Impossible (0x400000400300000000000000000000000000,0x280a4ab0842008421000000000000000000):=k 9 7 10 0x46f1ed9026574197eb44ade3514d5f4b2583e320b60b61d27ea88c6b99bcd6833464f8a2e696d362f2e7d6b5ca5160b5ab4a5e05e57a381bc7d945182494d31fd649825a02b48d64cd2ed3a42b43cadeb
theorem b603:Impossible (0x40000c00302000000000000000000000000,0x420084230840000000000000000000000000):=k 9 7 13 0x3cd421a0250a99a6d026ec55ba552842826e4683cc87a3646873e2f1f5e2e868b7f20cccfeab70a79ce76a99a6dda0e7b9a1e3329a537c53323f46e2d3278ce989c676f94953e18a76acba1f59241234f9486d729a0f5e34019933
theorem b604:Impossible (0x100000c00302000000000000000000000000,0x460084230840000000000000000000000000):=k 9 5 8 0x28d907783f434c6996c84e8c42d94a982f6708a995833
theorem b605:Impossible (0x8040c00302000000000000000000000000,0x560084230840000000000000000000000000):=k 9 3 4 0x14d29a7b5283cf0b
theorem b606:Impossible (0x8000c00302000000000000000000000000,0x5600c4230840000000000000000000000000):=k 9 7 13 0x94a51ebcfb991aab953331b20d224aa365d79e4073551a72c79fad3beea4ecc1e0264013c7d69913ea4eb66793a5a3369845d2c532a52dc2e39f0e96bb389e88f464530acb09a3372b55f08cf53c7f00b6aa462355a1dfce75b9cbe4645bf3
theorem b607:Impossible (0x8010000c00302000000000000000000000000,0x568084230840000000000000000000000000):=k 9 6 12 0x567b8391195d287323ca6a1c69f959ee60be039e5193acb77105493db222ab8c9d15066bf3448d645c7381a6dee87982ccfd70a3b813d7c723
theorem b608:Impossible (0x10000c00302000000000000000000000000,0x8568084230840000000000000000000000000):=k 9 7 10 0x8b4a83c11aa36476db11b2199f4d540bdb31cb3047b91e7e6af92326993ac6cbba91b3019e4d332393147ac1247d0c17eecc066d10d5418e7ea6403147eaccf0b8e6093222638d936675740cd122199933
theorem b609:Impossible (0x400c00302000000000000000000000000,0x578084230840000000000000000000000000):=k 9 6 11 0x3f3e369e88f81b55ca5f835e464d980ca523ccbb33b20cf0bbcb9e45b924c73a2d1441155656db5eb8beb09c6391c8822fc723
theorem b610:Impossible (0xc00302000000000000000000000000,0x578484230840000000000000000000000000):=k 9 6 10 0x4ca53c8dc55f27d2508bc224d90d36d26e0cc46b94d1a6d909965b6d7211dd02c5d32c413bf305cb8e649f1c8deb
theorem b611:Impossible (0x8020400302000000000000000000000000,0x420084a30840000000000000000000000000):=k 9 7 14 0x12418fc32c5f865e331a8362a42ac507988ff3278af08cca9e9cbc8bf27c9a5aa27dacd22d070c6db75921b6873cad15a68ed71ce120b1516677490cacd56809b5a5329a3de83f2122feb
theorem b612:Impossible (0x808000400302000000000000000000000000,0x4200a4a30840000000000000000000000000):=k 9 7 11 0x1f9706bc5b5344a628c7561968bd3658ee36cb5311bc5825323c61ab0cb8e6e902091d2c3e4ddec53b9e26191663696ef3023a58714d19e4eb22433e501346c538987f95674b478fc5ad299edbbd29466e9a3d811603eb
theorem b613:Impossible (0x8000400302800000000000000000000000,0xc200a4a30840000000000000000000000000):=k 9 5 8 0x30341a2e79c319ba0398ed02f443b7c63b62b31a0d7e75972033
theorem b614:Impossible (0x800008000400302000000000000000000000000,0xc200a4a30840800000000000000000000000):=k 9 6 11 0x54a70cee9327e28f298892cc90c973ad3b546e20015049d0dce3238946a74598d566495aee319f5a735a094cc866e83256237227e6c3
theorem b615:Impossible (0x20008000400302000000000000000000000000,0x800c200a4a30840800000000000000000000000):=k 9 6 9 0x113626fd6e913d1f44cad56e5379b4a54f7315d52032a5166341be206b283129c5311af5ec070a98ed8a118cfa8e00fd63bc6529e16c3
theorem b616:Impossible (0x8000400302000000000000000000000000,0x820c200a4a30840800000000000000000000000):=k 9 6 9 0x1b3a129a9a2e65ee6cf063f0c959c2512aee4f16b10d78b613b5ab311ae7324a5afe52989ec66e171461d33
theorem b617:Impossible (0x800000480302000000000000000000000000,0x428084a30840000000000000000000000000):=k 9 6 9 0x8cf9390cd73fc807c2149ba24b26074d94c999a8d8501b96759ac70cbae48f91ca48ffac6b
theorem b618:Impossible (0x480302000000000000000000000000,0xc28084a30840000000000000000000000000):=k 9 7 14 0x172c48bf80d52d027145fc1e6d3779b1dfeb8b3accb79bcb8bd15ffa768446a7ab679df1c517ca39a2d59813e5638a58bb92b3c677962e74244e187dae5b8a3c174915f18c3e2deb19af584c77daacf6b
theorem b619:Impossible (0x800008400302000000000000000000000000,0x428084ab0840000000000000000000000000):=k 9 6 11 0xd496df136cb33089c2eac4a225a9b0dcb2c98dcb0ce992de51a6a311b85d286a34fcbdc9ae9756713853a858ad29bf3
theorem b620:Impossible (0x28400302000000000000000000000000,0xc28084ab0840000000000000000000000000):=k 9 5 7 0xcb14553268f66931cba2529c3a19accd51ad7d68e819b47e1813
theorem b621:Impossible (0x8400302800000000000000000000000,0xc280a4ab0840000000000000000000000000):=k 9 5 7 0x3280d0ca0c01a189b6743938cd1140cd7ad0fce2b
theorem b622:Impossible (0x8400302000000000000000000000000,0xc280a4ab0840800000000000000000000000):=k 9 6 9 0x87ef4a610cd8bf2a87b905ba34a6333da9487ebc2a67f9a3f6d96425474cd56fd427e9ebc66acf9658a02697ea3ba546e9966c37daa159813
theorem b623:Impossible (0x2400302800000000000000000000000,0x42808cab0840000000000000000000000000):=k 9 5 10 0x94c5487bf43a476e08ad5743d743658a061325e4d33251cc9923ace8326e97ac1843
theorem b624:Impossible (0x400302800000000000000000000000,0x42808eab0840000000000000000000000000):=k 9 6 11 0x6a6b43e8cf70a6a04fe8d487c58a4131831998d1ad8a65e3c687917973ebacc5e430466d170d3220c69962604f466b64bc397d1c228d44834438499d89f58d3
theorem b625:Impossible (0x800002400302000000000000000000000000,0x42808cab0840800000000000000000000000):=k 9 7 16 0xe925d7c7da141a709d26eb476e93a2c52e2d6f94832e06d519e3c91c3b5fae337398d64962f603867c88af53f5a32485019fadb7dcc82633e89f50cda2bb148eff8b2fee7258acfd6f17d26fb4199b8cbe6e3209c5b8df6e7046bd304e33fae4933d1bd6c3
theorem b626:Impossible (0x800020400302000000000000000000000000,0x42808eab0840800000000000000000000000):=k 9 6 11 0x5af77b5a004c5214ed7eb844680afde8822354218a69de43b8e68b4a795de43bcf2581450595197813e5e03cf1827191ca526708f0999cd5247b32ef22769ae58e4e89cd451663
theorem b627:Impossible (0x802000400302000000000000000000000000,0x4280aeab0840800000000000000000000000):=k 9 7 10 0x233d90ef9cdb2e7faa504745fe7393372beb49b175b6583b546d3225f066b774613339e90c7a911bf4e32c46ee8c223a7a96e23233619669960422fc9825132341acccc823b9b252735223260c266c3
theorem b628:Impossible (0x800000400302000000000000000000000000,0x42a0aeab0840800000000000000000000000):=k 9 7 12 0xb5b57188b12355bb974236b9f4580d70e4440c053af177fe63ed8266582c1733ef2d4e8bd9a67f135286c3e56af841cb091b428b32dc3167b6b3e4febd499bad32e26a5165bd7dad4d8663
theorem b629:Impossible (0x2040030a000000000000000000000000,0xc2808cab0840800000000000000000000000):=k 9 6 9 0x41a294a7a97efc099e9e46996598a1ab9516a276d3079081dc8c4ccb4317f5a2644391681f87ed32e59c267c1365d1813
theorem b630:Impossible (0x20400302000000000000000000000000,0xc2808cab0848800000000000000000000000):=k 9 6 11 0x3943bb10521c32f725dfc28d3a532f21c1e7159931e6b413159928e66f13d28a2d46c9c53f5c5e09778af0e4c46f0d06cd2bf783a32e8663
theorem b631:Impossible (0x2400302000000000000000000000000,0xc280acab0840800000000000000000000000):=k 9 5 8 0x266b2bd09e8b74fd6e753a3a1b0f920e9f194c748d71747fd663
theorem b632:Impossible (0x2000400302000000000000000000000000,0xc280aeab0840800000000000000000000000):=k 9 6 8 0x2d7ef05bc584d514009c64c8b9c5ee74345fef026c5bcd19b17fd6337851e0b0fac66b0a1f17334668975a51604f2b
theorem b633:Impossible (0x400302000000000000000000000000,0xc2a0aeab0840800000000000000000000000):=k 9 5 7 0x2902e2919a049dbc5b0e876bf7d005a04d8be563c2f1663
theorem b634:Impossible (0x100802000400300008000000000000000000000,0x420084230842000000000000000000000000):=k 9 5 9 0xdb641b64e0c3a04d9674f123b64a466a0cdcb21a75078128fd6cbcb
theorem b635:Impossible (0x100002020400300008000000000000000000000,0xc20084230842000000000000000000000000):=k 9 4 6 0x19408aa64d2d5687eb07b107943eb
theorem b636:Impossible (0x100002000400300008000000000000000000000,0xc200a4230842000000000000000000000000):=k 9 6 12 0x16e53884340b5da74c4fbff343e5ce30c4c8018cf4b82c86d1740b5e247bd9e0ce5a3c72093b0b5696a769c2688f70650f12892dd54760e66b0183189813
theorem b637:Impossible (0x100000020400300008000000000000000000000,0x422084230842000000000000000000000000):=k 9 7 10 0x7e416e679843318248e09fada9f248253e49ed1e6e783f51463b7ec283f5a3c4a10e0b1cf901e419189d2d4a01c94c9f0fa6f4df27d361864626f49065e96234cff4ca6741f904d72e5de681955b35b65aab5a7c8c3534f5a4731e78e3078134b66743
theorem b638:Impossible (0x100000000c00300008000000000000000000000,0x4220a4230842000000000000000000000000):=k 9 5 6 0x8b4cf04f0d948426583355000c3ad552ba8dc2d95cecb85c136566009194deb
theorem b639:Impossible (0x100000000480300008000000000000000000000,0x4220a4a30842000000000000000000000000):=k 9 4 8 0x2d4a8cac456ea364516c009eb3a
theorem b640:Impossible (0x100000000400300008000000000000000000000,0x4220a4ab0842000000000000000000000000):=k 9 7 11 0x2962f2bd07c8dc235227950f2b51b9909a876a604e28b59ab51c28daa6743571959eda3c8feb1cd37622b719aac6a206184d02ef3220b25662d7a5b66872d9ec406728f33a6435a84430e5b66d4c4150fcb21a619990def
theorem b641:Impossible (0x40080000020400300008000000000000000000000,0x100420084230842000000000000000000000000):=k 9 5 8 0x528f2402d04c8e2b04dfe0219689aaaaf8f3866b07b28134610cd68bef295198110b
theorem b642:Impossible (0x40000000020400300008000000000000000000000,0x180420084230842000000000000000000000000):=k 9 7 12 0x2d7bf7ee50b8c91087f931ccf936b4ce43fa6a7f944c687bed2219009a2d1e5d0a9f59ed3390d29dac15ac10264e41e6f8ccb1373cc46f069a2079d96ed227f2b491331ccc9416bd255ca47acf53f475ad3321cd46ca6454f4b
theorem b643:Impossible (0x40000000000c00300008000000000000000000000,0x1004200a4230842000000000000000000000000):=k 9 7 11 0xca8519a2826200d76e1fc700ab41207a67a58cd21fa5a81c19ac4de8658334ce9f6b14d14cf0a68adcd12742a635aa8cd5a6ab879132cad01b10584da2dc608062ee594debe9af421c7820622c4ceb
theorem b644:Impossible (0x40000000000480300008000000000000000000000,0x1004200a4a30842000000000000000000000000):=k 9 5 9 0x29027bf80aa168bdf4b50b6264b6d68bab009b09ce9017159d4290d7a02c6b
theorem b645:Impossible (0x40000008000400300008000000000000000000000,0x1004200a4ab0842000000000000000000000000):=k 9 6 9 0x169600b4cc66b8026c5d168f0d4a9c56d91efc96ae61c3d76592d60b47b540174c1aed4ce0b8f72d4d298443
theorem b646:Impossible (0x40000800200400300008000000000000000000000,0x1004280a4ab0842000000000000000000000000):=k 9 5 10 0x2920d8f2cafd67be16aa23cac41fa5912d2d4c13a5883e89c60b47cab10eac41663
theorem b647:Impossible (0x40000000200400300008000000000000000000000,0x100c280a4ab0842000000000000000000000000):=k 9 6 11 0x1ca5782612d4539295e2f551ad1854c2fad1e1200ba3073054b5144416638ac169843b902daadf9332cba19ed5672d8b3fc16b439bbc09a2d3302b3f9375671af4b
theorem b648:Impossible (0x40000000000400300008000000000000000000000,0x1004282a4ab0842000000000000000000000000):=k 9 2 3 0x2cbb606f
theorem b649:Impossible (0x8000020400300008000000000000000000000,0x40100420084230842000000000000000000000000):=k 9 7 11 0x3d4a9996200d06a15aef3309b2d99ba760c694cd58905a59ab5384c2647720b84c11810099ca98f3e4b13d1f4dd3dc9ab50bf3de47b871c81305c57d374fa4c56a36111951c9e82e743fda3c2c91740a72a6970d0ccb
theorem b650:Impossible (0x8002000400300008000000000000000000000,0x401004200a4230842000000000000000000000000):=k 9 7 11 0x3536455118083d6acf0718b40913c1715a4dc283c6b5cbd7a3e1267a272a26b453673e4036268b1782c09de6699967c8e0649db0475d9964e3304cb54e29fe4c51eb4c3d642882c4643
theorem b651:Impossible (0x8000000400300008000000000000000000000,0x401004220a4230842000000000000000000000000):=k 9 7 12 0xe4e57b5e000a6e1190d60ad9cad182a5b2386c4f19d67ceb3e557d6716e950b2e28f690ce9dae915904e32b65a0c48271a42c99ede260b04234672e17237ac17d4a9cceb243c78d322b3da04d0b
theorem b652:Impossible (0xc00300008000000000000000000000,0x40108420084230842000000000000000000000000):=k 9 6 11 0x8d90ecd3ff2e5f481ba29d785d246835271e3b0120cc864a4b3cc1a2c126cd88e4d906685d2f2568e32923b214e16f5a0d253db6029833e4e51eb451accb
theorem b653:Impossible (0x480300008000000000000000000000,0x40108420084a30842000000000000000000000000):=k 9 5 8 0x1d3678d01ee91a61994e4cb0a99a2df3c5f21efb5d18d013
theorem b654:Impossible (0x8000400300008000000000000000000000,0x40108420084ab0842000000000000000000000000):=k 9 7 11 0x22d8a1afc81ec389c256b41b14d9021ae99caad76a01e211854452a6862fc018030274b15dc5afa4e96a01355ba32b89a274ca33a58aaefb900cc634f9385f971b51e6a30008d01458d0c643
theorem b655:Impossible (0x200400300008000000000000000000000,0x40108428084ab0842000000000000000000000000):=k 9 6 8 0x2d7cf82392d45332b4d197981a50d56d2054cb2d569bea64013627691ad9640f28e34f4b
theorem b656:Impossible (0x2000400300008000000000000000000000,0x40108428284ab0842000000000000000000000000):=k 9 6 10 0x1a35ed3c5f2fa1da81f79ce3041b8ce0b5a46419280d3d2f520c1532d16d001ea4696b027ab756c1308a66b59823fce901184288f07901643
theorem b657:Impossible (0x400300008000000000000000000000,0x4010842a284ab0842000000000000000000000000):=k 9 6 10 0x42446d96e85835a3a204e36ad1a8625b95e351c98a26ac5a227a58260839434f22350120c2e0240663218d3
theorem b658:Impossible (0x100000000c00300000400000000000000000000,0x420084230842008000000000000000000000):=k 9 6 10 0xb49974782de8e0c8869a3b598d321d19849ca01829148ceb9522c5a6467b44ca4513249cd23e46fcc36c9ce9b31ebd4b938153
theorem b659:Impossible (0x100000000440300800400000000000000000000,0x420084a30842008000000000000000000000):=k 9 4 6 0x850263c385239d70901a434c13c1eb
theorem b660:Impossible (0x100000002400300800400000000000000000000,0x420084a70842008000000000000000000000):=k 9 6 9 0x1d247c94ac9ecba3488116f59278e75f9023933279b62a1245a0d4a92e478bdeaba35c9d71409360d229c9973
theorem b661:Impossible (0x100000000400300800400000000000000000000,0x420086a70842008000000000000000000000):=k 9 7 11 0x1952988608936e83666b487d3dfb5ca45b92e6b9d39b31e667ba487233f5c9e5c05a6cf4fe9d391386d6e936e49aadf13d744d9794bf68982c4835d16e10693c566d66993c12c4fbd686cf46a3
theorem b662:Impossible (0x100000000480300000400000000000000000000,0x420084a30842808000000000000000000000):=k 9 7 9 0x3378fe043529b7c5729828ae054d06d2606bb38bd2ceb8556010cdc2fc9950d16e33b58a7c5bd68b47bd107347a802f26b0c73099074e0b04b1385e60be2f4633787281d985c5cc8cebb5939734643
theorem b663:Impossible (0x100000008400301000400000000000000000000,0x420084ab0842808000000000000000000000):=k 9 6 11 0x164c650d70276d0af05f6de4cb35663b4dbd12b8b49622dd1b0dd3152a03e1459edd2ccb0cc42f1ce9f990c96e278b1da34e1486a3
theorem b664:Impossible (0x100000008400304000400000000000000000000,0x420084ab0843808000000000000000000000):=k 9 4 8 0x6b6558e14027bd392ac702219d3
theorem b665:Impossible (0x100000008400300020400000000000000000000,0x420084ab0847808000000000000000000000):=k 9 6 9 0x1ca40cec09698f5a944d72c43a71b743972cf94ced4c2d145a2d2ffcb288ebd1169e6d36e67c439e25cb6222786a3
theorem b666:Impossible (0x100000008400300000400000000000000000000,0x420084ab0847828000000000000000000000):=k 9 6 9 0x10b05616584170b07d8c6690d4529e861c26400e2e1345093a7058a47b9b7d49d319af45cc69de4c83c9000125cc8663
theorem b667:Impossible (0x100000000400308000400000000000000000000,0x42008cab0842808000000000000000000000):=k 9 7 11 0x4315c734383f9586f368016a9b004d723c93824c99943f590c66813e85438acd2e33443df868d688a243a5a28c69f29ad1f8b549d3459a2cdf4f094e5bd7eaa7a06b45c38c849d50d87fb546328869bf3
theorem b668:Impossible (0x100000000400300080400000000000000000000,0x42008cab084a808000000000000000000000):=k 9 7 11 0x2f307e9e928b64516f5fa54e34de6a802fc505a77a74d7ec9b2cd40d3d2f925cd3daf1ef5824bbc8a5723331a74345a74fdc16d1fe1132f974f2e634d54c8796bf59b012745cf46934bfe29fad1769bd643
theorem b669:Impossible (0x100000000400300000400000000000000000000,0x42008cab084a888000000000000000000000):=k 9 6 9 0xaac43203f0113f39234208982f36817a3dcb500fdc9d72e5d7ea45e6d3af778136d22defbcc91b0b9ea45e8c86c3
theorem b670:Impossible (0x8000000400300800400000000000000000000,0x100420084230842008000000000000000000000):=k 9 7 11 0xfcfe4a99f78c917c29498cb7aac51ed7f93a00a37cf95a5c50d36c99fd5689f1331ebf4ed0b72571a2d7948d1469b4c71348fa061a9a17735125c767092e48d1285c2a822657db6b86b4cf685440e7a3
theorem b671:Impossible (0x8000020400300080400000000000000000000,0x100420084230842808000000000000000000000):=k 9 6 9 0x44dd10932c67b3849950c844d42fd21c2dc3b4a777982d326b4d9d1351fab1152b49a6eb4eb696861b09adcdd254cbf8af9a4e8b
theorem b672:Impossible (0x8800000400300080400000000000000000000,0x1004200a4230842808000000000000000000000):=k 9 5 7 0x1d6e6d365f18633d74b1374b09a09375bb5d169362b6ad4e9f9a11ad8ad1e93
theorem b673:Impossible (0x8000000400300080400000000000000000000,0x100c200a4230842808000000000000000000000):=k 9 7 11 0x9cc5e6509d3bd193f0a6c5fb5ca76f7a32a6745c2e942e72fc45ba3a2c0984d9cd9ee4624e5ef8ace98a45344d1769c250b499b36daf5e942ef9b0dd38cbcedfa35eb7e424db9d34745ba686a20b
theorem b674:Impossible (0x8000000400308000400000000000000000000,0x100420084230842888000000000000000000000):=k 9 7 14 0x1ea5495b3f83082e3c0908721a2c87a3bcb951f401488437af93a7a3ecfe4f0c1699d042e92e414e3229c5bf385be59d0815b6ed3c652c17847592d09afc4a71de5cf05d84572deb2a1f3a4e929e93a34551a1f98d3
theorem b675:Impossible (0x8000000400300010400000000000000000000,0x10042008423084a888000000000000000000000):=k 9 3 4 0x1c6a2546c20f
theorem b676:Impossible (0x8000000400320000400000000000000000000,0x10042008423084a898000000000000000000000):=k 9 6 10 0x166f2b4cf9eb94db6ad288f9eb94c8b70db5c651cb6dba0691447aa5cb51fa91f4fea477e6db746d70b96c3
theorem b677:Impossible (0x8000000400300400400000000000000000000,0x10042008423086a898000000000000000000000):=k 9 6 8 0x72ad774ad36b050e653c469ebc0a8fc3e6e3486530a6e932e57e190d36da35cc8f9f0d3607289f0dda5a1b7566a3
theorem b678:Impossible (0x8000000400304000400000000000000000000,0x10042008423086ac98000000000000000000000):=k 9 6 8 0x10d53f25c1056653bc8a6ab53a16135ce1cdca179eab3a483e6e99384dbe21647aabde85a228e9b6d2e6c3
theorem b679:Impossible (0x8000000400300000400000000000000000000,0x10042008423086ec98000000000000000000000):=k 9 6 11 0x26d20b474d160beafce89b69d3d2d33e684e34084329a6d4e3a4697ca2cc6bf10b4450d08944f1284acd460afcb5d220f595096f16d6335ea2b5523e8c66f168f571c5216c3
theorem b680:Impossible (0xc00300000400000000000000000000,0x108420084230842008000000000000000000000):=k 9 6 10 0xd4997e78690d341bc1d86454e26b971f6bd4b31469d089b6d57233ac92e0172b610afdff33cd6b42db2d945e2cc6993a1c3d4d960b4dc699782dd761b6ad7234532deb
theorem b681:Impossible (0x8000400300000c00000000000000000000,0x108420084a30842008000000000000000000000):=k 9 5 8 0x729901f75735997dce8134d998fd2b5da768eb8f04c56408b
theorem b682:Impossible (0x8000400300800400000000000000000000,0x108420084a30842008800000000000000000000):=k 9 5 9 0x24d09eff9a2d1bf1a92ac441a94fce4b138a36644b4c53c94645789b226cb3da663
theorem b683:Impossible (0x8000400300000400000000000000000000,0x108420084a30842808800000000000000000000):=k 9 6 9 0x849003db6dd10d22c521cf6b8cd3281901e495aeacf8681026a33125179584d23fe3158cb3a9811180598f679b4eae8cbcd5093a2d06ed3c64d8acc8afbb496013a2663
theorem b684:Impossible (0x480300000400000000000000000000,0x108428084a30842008000000000000000000000):=k 9 7 11 0x94e9e6514b9e245b6a3ce4456f5d278a12f5991d729039d238c8a71fa409b2e4457b59a97fd84a587b3965e478e4136bf6338ba2f46abc47472a4b338a049d00daed6ca323cf4643
theorem b685:Impossible (0x800008400300000400000000000000000000,0x108428084ab0842008000000000000000000000):=k 9 4 8 0x35a3c8bef3c4e527ba1d6ab54e43ce180
theorem b686:Impossible (0x8400300800400000000000000000000,0x108c28084ab0842008000000000000000000000):=k 9 5 6 0xb9821aba4c166f8b84811d3e9318738ba2609e3fc45f29b2d1bf3
theorem b687:Impossible (0x8400300000400000000000000000000,0x108c28084ab0842808000000000000000000000):=k 9 7 14 0xdb576ead8ad86435e809e251f4a2b82ff2c20b0a8a99d2d08a611deaa3c33d177db94acd8414574961a3d1a1c01ea65809a1e97c5aac5e3901f0d004ff699cd6866b2cdd239e18e407458d3
theorem b688:Impossible (0x80000400300000400000000000000000000,0x10842808cab0842008000000000000000000000):=k 9 6 13 0x311aef56b67809c407c110d3bd72901a663e4f2589bdf09027110d1b0cd6e9e8bbd3316b
theorem b689:Impossible (0x800000400300000400000000000000000000,0x1084a808cab0842008000000000000000000000):=k 9 5 7 0x84813d4c6c0d72869aa99170d68f0cb2b5ab1b27660f187a3
theorem b690:Impossible (0x400300800400000000000000000000,0x108ca808cab0842008000000000000000000000):=k 9 5 10 0x26dd10a638f6616729845ef4fcdb68d37da6184a72bd1d0e52ccdcbf391afcd1813
theorem b691:Impossible (0x400300000400000000000000000000,0x108ca808cab0842808000000000000000000000):=k 9 5 9 0x16a5c85a2e3deb51bc434e163345f1e2983d850c09a725b477ac26bf00834f2b
theorem b692:Impossible (0x100000000480300000020000000000000000000,0x420084230842008400000000000000000000):=k 9 5 8 0xa686db08817b5a28151f1869a2cf8f5a2e7dd585ce0f102ceb
theorem b693:Impossible (0x100000008400300000020000000000000000000,0x4200842b0842008400000000000000000000):=k 9 6 10 0x956b8e6798a569f9e0d927223c26816d4fd22443fac14b7f4a1e8b72c89a3a404ae04d54bf392f1315d8e94b940eff4ad0eb13e3e1808afcd37766968374893c38a7e6a3
theorem b694:Impossible (0x100000000c00300000020000000000000000000,0x42008c2b0842008400000000000000000000):=k 9 6 11 0x4d539122438b5e6416f1c0196928d064961e0d8db041c92ec794a900cc7bcd274223aca8e3
theorem b695:Impossible (0x100000000400300000020000000000000000000,0x42008cab0842008400000000000000000000):=k 9 6 11 0x126392c3a481ae7b514a8492fdd0963d6aa77f06a02a55de4562f8f590d86a370f4a2d76a693dfb9558be870a77f07a21a2bdfa5bf38c8971a6b58e5c0d32b
theorem b696:Impossible (0x480300000020000000000000000000,0x100420084230842008400000000000000000000):=k 9 5 10 0x6901b5519c1d87014e172ba82b109c1ed617cb179d6d00d15c153
theorem b697:Impossible (0x400308000020000000000000000000,0x1004200842b0842008400000000000000000000):=k 9 4 7 0x1091292f434543ee84e3
theorem b698:Impossible (0x400300800020000000000000000000,0x1004200842b084a008400000000000000000000):=k 9 5 7 0x6e509abca914151113f491577da18da2cb8a3
theorem b699:Impossible (0x8000400300000020000000000000000000,0x1004200842b084a808400000000000000000000):=k 9 5 9 0x168968d9005446365b2fcd069b5d98c56695a5175cbcb8c8b51a2b65f8a370c3
theorem b700:Impossible (0x400300000020000000000000000000,0x1004280842b084a808400000000000000000000):=k 9 6 10 0x1ed0a51125174814c06d165471925ceb4cd3602bf6d3e2d36dab41c913a2f6bdcd0dadced350867c6192694eb1a2a91e35924a99f781aec2aefc1a696db70f797e20d5668e845ed6a3
theorem b701:Impossible (0x10400300080000000000000000000000,0x420084230842008420000000000000000000):=k 9 4 5 0x1e91251fe9dca109361acd120d3
theorem b702:Impossible (0x400300080000000000000000000000,0x420094230842008420000000000000000000):=k 9 7 10 0x436868f4b322b7491f88eb1da34c534af5e845b65e22b5cb105295933aa63b6d92b4eb067b4386cd369777024db9c4da4bdefcdaa2f95410a21a614fd319619ce880af7e50cbd589a3daa2fd27434c8b
theorem b703:Impossible (0x400300002000000000000000000000,0x420084230842088420000000000000000000):=k 9 6 9 0x7a91e1c24a56e47dc06e525390ed2a4d7dc91268eb22d864943fd49294f5950f994d95a7791794e8b868b4ef52af47ce0b
theorem b704:Impossible (0x400300400000000000000000000000,0x42008423084208a420000000000000000000):=k 9 6 9 0x14ad73e6503b9110667d4f9e5293943e0734e05394dae5374ed747b6d321a7593a323e704a3
theorem b705:Impossible (0x400300200000000000000000000000,0x42008423084248a420000000000000000000):=k 9 5 9 0x293494be8b51cac74daa3d2ca6e9e7cc5265e6a129cc52835f9a33c2e512310a9a9d0b
theorem b706:Impossible (0x400300000000000000000000000000,0x42008423084268a420000000000000000000):=k 9 6 11 0x29621b30b32d4aa61485288999b2cea66a9d28897594de490d18ed31da7d4a72f9c128e13b575ea3534c89b0c8b955044cca6d4aeebf2aae56924444dcb
theorem b707:Impossible (0x2c008080300000000000000000000000000,0x80620040000000000000000000000000):=k 9 4 5 0x293c45349894c134cb286633719e3
theorem b708:Impossible (0x24008080300000080000000000000000000,0x8080620040000000000000000000000000):=k 9 5 9 0x739cb1ba3880b608903f0173ba19bc544e9589c0554909ab3
theorem b709:Impossible (0x24008080300000000000000000000000000,0x8080620040000080000000000000000000):=k 9 7 12 0x11b4b2e5c4d9e18cb2e7821ce76b031fb359b8aa4e42375a270a073cb9489cc7293af202b8730684e520421a2721b7fbb1cca606bafdcb3a5ba0d7056e5903e59954dc08020b04068f2c980c2609ba02787c4d11e0d027cb4a643
theorem b710:Impossible (0x4008080302000000000000000000000000,0x20080620040000000000000000000000000):=k 9 5 9 0x6db4c426dbc5de6d33a3e4dc2e94d2d0987ca04f46c2b9e6309ccd60e7b10c2534cf177e643
theorem b711:Impossible (0x400c080300000000000000000000000000,0x20080620042000000000000000000000000):=k 9 6 11 0x336994b697cb09a53ebb1a6a94c8749d1aad1ef3543cc26d2937a501d0cd3e229c17434d30ccd54b078d098262a94989f17d9a1e7a3e574f01d4310b04c8d1c3
theorem b712:Impossible (0x5008080300000000000000000000000000,0x20084620042000000000000000000000000):=k 9 7 12 0x6db65cafc4c76b6c6e9605e643863cf503484f539d27e6a59877e87419be4c968af93b1cad7e58dd2c126004a7e58cd8662a03c6e5ce5f93950e54cd5bce40bd5a9421b6d50adc0809f292dc2696091e8512537e2141783
theorem b713:Impossible (0x4008080300140000000000000000000000,0x21084620042000000000000000000000000):=k 9 5 9 0x6556e7b58604bdeb82a1cf2d86c107383f0460b4ab913
theorem b714:Impossible (0x4008080300100000000000000000000000,0x21084620042040000000000000000000000):=k 9 7 10 0xc49d196ab45f2aa22f905372db6ab70e0aab0dbd6db2c29e0cb367c044b3d1578443665340a69c96c34c4b76daadc298ad11b81ccbb8cd43d7241fbb917335be5ec9036e9f01e66cc96a1795a9482c38846b643f392db6a155623
theorem b715:Impossible (0x8004008080300000000000000000000000000,0x21084620042100000000000000000000000):=k 9 6 10 0x464b24472c5344319a60b856963529a3937ce8b14e931481f294a18e899ac4da2e0b118a5472a873e8909758a54ec378b651ad4bc4de5cb0e60c5305ab3
theorem b716:Impossible (0x4008080300000000000000000000000000,0x8021084620042100000000000000000000000):=k 9 6 11 0x1721c8cb11c959aede3ccf44c126761a2c5ca92079058cd33d17e3dd345c26f13b202c739b4eb98c66ce40b366a4c319a04fd27452aa82db6d1f490b8b2a5205a2c1739e252d59933
theorem b717:Impossible (0x844100080300000000000000000000000000,0x88620040000000000000000000000000):=k 9 2 3 0x2e50924
theorem b718:Impossible (0x2804100080300000000000000000000000000,0x40088620040000000000000000000000000):=k 9 4 6 0x6b5b6d91935cead3302191abd9b4dec90b
theorem b719:Impossible (0x804100080300000000000000000000000000,0x2040088620040000000000000000000000000):=k 9 7 13 0x286a177e701e3532fdec35f96464daa86f01e7190a32f207969b0a62b416a13539e6299badd21884c16e1705b4cc16c84a765c0d0bfa8a9a879c0d860f38605a8dc0d78cd1e48ec9b2e2d37e0e931bf355099d6a347963352bfaa46337eba84839c53
theorem b720:Impossible (0x1804002080300000000000000000000000000,0x188620040000000000000000000000000):=k 9 5 7 0x3cd4cd8e927c9b1ec53eade699fc42cf93145260906c9d2629a53
theorem b721:Impossible (0x804002080300000000000000000000000000,0x1000188620040000000000000000000000000):=k 9 7 11 0x7abd01f2c1758b14cb98cd0ef60d3745cd083cdd3c58514453ab1dbcde2167ab742133e5a934cd9e49993a1a04e602459a9176c93d1b5fae84f1cf17cb86d8e714de6a5332e9209e269445c2d0b
theorem b722:Impossible (0x1804400080300000000000000000000000000,0x18a620040000000000000000000000000):=k 9 5 7 0x65a59227561b4430f96c9c0ab7ca52cb060b
theorem b723:Impossible (0x804400080300000000000000000000000000,0x100018a620040000000000000000000000000):=k 9 7 13 0x6509c19695052514faa81a940a9ac66b3332d95d7f9a947126b33650a2ab29afeba58e06df155b303335a1779df25552da0e56575cab9ad5b0e4c4df34781e33260b90e6ebc0b360f6455973
theorem b724:Impossible (0x804001080300000000000000000000000000,0x58a620040000000000000000000000000):=k 9 7 12 0x226e976cd7c3c181a3c9134e8689ba4a7a901651cd2fcb1c95ea449a67caba44b70ab11dd30da8b44609570cd123370b8a0122d63c908c4b3cc6746790e4804e9c9679bacb3141ef40ca04d783
theorem b725:Impossible (0x804004080300100000000000000000000000,0x58b620040000000000000000000000000):=k 9 5 9 0x26558e02808738ce8c142e7b7494598bc9b30e30fd2603844cf6c1c39c24b
theorem b726:Impossible (0x804004080300000800000000000000000000,0x58b620040100000000000000000000000):=k 9 5 10 0xadbe40aa58b0b6d166c62020dd6a484f54d874aa31eac9073
theorem b727:Impossible (0x804004080300000000000000000000000000,0x58b620040100800000000000000000000):=k 9 7 11 0x225498b9a759b50d21cd97f262866ad4d3325aa9cd12a7ab36260ab00a4b0073e2709a439b82db65c061516934ce1cbaeae32acc099a54e2be580af6036a9b5353a3d5c12ccd20525b0dbac2b
theorem b728:Impossible (0x804000080300000000000000000000000000,0x58f620040000000000000000000000000):=k 9 3 4 0x112e42b54bb516ec3
theorem b729:Impossible (0x8000006000080300000000000000000000000000,0x800088620040000000000000000000000000):=k 9 6 13 0x2687026a5154e90bb119698c398cd1687009b0d9699d9699d08c3e2c15219d96b13c48d2938605fabf09be4daad2712e486a05a90e6a4e07a990fddd46b2e3ed0eea4e0b
theorem b730:Impossible (0x6800080300000000000000000000000000,0x8000800088620040000000000000000000000000):=k 9 4 8 0xd48f0996374bc24479c5dbf6898809aae33
theorem b731:Impossible (0x800000006000080300000000000000000000000000,0x8000800888620040000000000000000000000000):=k 9 6 10 0x2b3270009771a040396a34422a4c68398f3553a6a51ef7d97aa754a0344b91844f965ce402b1307ad89ee589c7d64e82b4260af7bf3
theorem b732:Impossible (0x6000088300000000000000000000000000,0x808000800888620040000000000000000000000000):=k 9 3 5 0x2de3d768f068e82b
theorem b733:Impossible (0x6000080300008000000000000000000000,0x808000800888628040000000000000000000000000):=k 9 6 9 0x4a4cb529435bc5e119773148cd7bc0bab45b4798e2cd42bfaf4b558bb52c22d2e6091ac53d4c149813
theorem b734:Impossible (0x80000000006000080300000000000000000000000000,0x808000800888628040008000000000000000000000):=k 9 6 10 0x1290a6dbd5b08265a05a24cdc813c2192acd137e2004a6cacac4e2d1681382fafaa8b94f505414b3
theorem b735:Impossible (0x6000080300000000000000000000000000,0x80808000800888628040008000000000000000000000):=k 9 7 11 0x6ad4afd47b43894ea5a0138cb13d589c582bd013ea82fae526584d933c09a3a5d24eb85083dbc188a4c549875b646bfaed70809634400c2faf1f6a37da0b5694582d82d16c15cea3fefd2020168a9c0bab6582960576fb
theorem b736:Impossible (0x2004100080300000000000000000000000000,0x802088620040000000000000000000000000):=k 9 6 12 0x352337eb8a2cd42e52d44566f64cc7b37570393e439c53098e5afb1a2d484d4ecb05af98a7c3d4b5487e70a87c520b
theorem b737:Impossible (0xc100080300000000000000000000000000,0x2802088620040000000000000000000000000):=k 9 5 7 0x790eee5290a82e16f1e84ca6e97114dfae453379a02cb
theorem b738:Impossible (0x4100080300000000000000000000000000,0x280a088620040000000000000000000000000):=k 9 7 13 0x3532352052003a8100e2cd5f894dd5eb9ad8e29bd6cbf58aa23c4a6d4a67269804e5f015426fc61bc5a31482f4b2c81002c81533648f70e7937e8c62a0432ffb547d7c37db5fffa82c86aadde62c9dbf7487b40bb0c0ba586717d7130084c2b
theorem b739:Impossible (0x44200080300000000000000000000000000,0x802188620040000000000000000000000000):=k 9 7 12 0x15aab67b2799b2ee7b5e4cf2c568560d5649a0d9039b1d973532c1bed624298fcb9225355b1e58393418493c2f268b7b54a6bb6475669267ca6524ed794c6840aee9be6dbf240cd8da1b5619267e3
theorem b740:Impossible (0x44800080300000000000000000000000000,0x802388620040000000000000000000000000):=k 9 4 10 0x8b83ca4974d286617ecc934a19e38b32
theorem b741:Impossible (0x44004080300000000000000000000000000,0x802b88620040000000000000000000000000):=k 9 6 10 0xcdba5ade2667950f57c98bca509c16170342b98094a78561d1e5d342cf6817e2fa8a73006ca7ab0724a1be4a6b0d2994dc2ccb
theorem b742:Impossible (0x44001080300000000000000000000000000,0x802b8c620040000000000000000000000000):=k 9 6 11 0x937af603342b3245ba5dd11689db3a4435abba131cb92f2e16ea4a19dadd49153b5c48570583
theorem b743:Impossible (0x44000080300000000000000000000000000,0x802b8d620040000000000000000000000000):=k 9 6 14 0x85d3c8974b5326e47da9ccdbae4c9090461bb5e5ac4ecaa9a29e72b164e40b92e726b35ce42a59e0c5585ac125394fd6d40943fcb8944e659b00ad4bba
theorem b744:Impossible (0x4010081300000000000000000000000000,0x842188620040000000000000000000000000):=k 9 5 8 0x119cab01902e4f8cc1f08b21c2c85663c1866ebb581c485190ad4b
theorem b745:Impossible (0x4400081300000000000000000000000000,0x842198620040000000000000000000000000):=k 9 5 9 0x355cf090dced50b4a799ae9053350e1a8530ad16f002f5322c84b0bd2f166503
theorem b746:Impossible (0x4000081300000000000000000000000000,0x842598620040000000000000000000000000):=k 9 6 11 0x1668610e686160cf6b9ef9b3b5028c6c4f19ed2239fcb21a8146312edfa2b5fb09a4df0a860a57ad059d514f866a2c5a310b6f0c56b57e2f196d62b1e081b643860c9b303c3973
theorem b747:Impossible (0x10004000080300000002000000000000000000,0x842188621040000000000000000000000000):=k 9 6 10 0xa5b8c5675710ad6afc50315ba5867a8cbb548c2e9387fd70b454dde693009f678b79bd5fa5f375a940deb
theorem b748:Impossible (0x10004000080300000800000000000000000000,0x842188621040000002000000000000000000):=k 9 6 12 0x427417b6dc2e01976daccca6eabf3d2c280d5b6d3db050391865fb9e589257454e5275a178ab409afc80c472f2c32e5630c8b37cdf731866bbf0d531b8c32d4deb
theorem b749:Impossible (0x10004000080300000000000000000000000000,0x842188621040000802000000000000000000):=k 9 7 12 0x56c8aa25afdd99b6d8280a5ce4c921fbea4a9a8d6cc8cf38464df387fd6a4d72cc52ae62f0c33e5b5192848185bd72596d7017b52c1d6ad57d1938612932a02bde64427e6f932f030cc8eeb
theorem b750:Impossible (0x4000004000080304000000000000000000000000,0x10842188621040000000000000000000000000):=k 9 6 11 0x757526470c92386d932f3ee90c2e7c9361a509f0527a92e1d654068bf50b688026d92a0861bf3
theorem b751:Impossible (0x1000000004000080304000000000000000000000000,0x4010842188621040000000000000000000000000):=k 9 5 9 0x1a5b6c05a7b96a7b9520572017ef63d497240e6ab721d68a6de73037e153
theorem b752:Impossible (0x4000080304000000000000000000000000,0x1004010842188621040000000000000000000000000):=k 9 6 10 0x5aea6ebc0c16f0c26ea6864b45822c684fcdb224c9b3b5386f5b2d5e65dc875eaa16afd654db3f419c265bd465a53ea87b932fa3ae868f732f542615973
theorem b753:Impossible (0x4000080300010000000000000000000000,0x10842188621044000000000000000000000000):=k 9 6 11 0x3d22b58b987211b64cecccd54b15a6de7322ab9b2932588f93c584cce17af6a52df9e2b2d56c4721d7135fb9d609232e79fac0d5953
theorem b754:Impossible (0x4000080300040000000000000000000000,0x10842188621044010000000000000000000000):=k 9 5 8 0xcd01a15e10244f42d96ab8909c112c2df9f66cbdd1b6f0c1354d425bd68b44a724cceb
theorem b755:Impossible (0x4000080300000000000000000000000000,0x10842188621044050000000000000000000000):=k 9 6 10 0x9a1cabceb5275549c366cc8c95256ad3d2bccabdc81705e525a4d652adc853479e2bf76da578b1eb92db69abd674cced429d5eb6ae72fddea462335ad535cd90c66266a8143ac5688dcb
theorem b756:Impossible (0x10004080301000040000000000000000000,0x4080620040000000000000000000000000):=k 9 5 7 0x8ad785c176d26d732ce950aaa8477b4f254c26d565534fc6947e56d5655bed996d2b
theorem b757:Impossible (0x10004080300040040000000000000000000,0x4080620041000000000000000000000000):=k 9 6 10 0x85b5b5b85471d6d621515089a205e1b854d657315d6e54c46e40d2a6bcd54495588fcd982315d6e292a6a3
theorem b758:Impossible (0x10004080300100040000000000000000000,0x4080620041040000000000000000000000):=k 9 5 9 0x159aebb50b5ef7495a8555b1ef2a0b4c8a884bce39d29cd11e4c895523
theorem b759:Impossible (0x10004080300000040000000000000000000,0x4080620041140000000000000000000000):=k 9 7 12 0xbba948b529878358baa09a025646239daaca24f74c883671352b850e73932b56188a2c5994d13a2e306abcac1abe0b555ee999af2411a8e54afc56daa5eed920856c624ad44739cc6d51b8c0b
theorem b760:Impossible (0x10002004080300000040000000000000000000,0x14080620040000000000000000000000000):=k 9 5 7 0xd4b24cba4c53b582c2f5303a4e001a2d80e3a80b
theorem b761:Impossible (0x400002004080300000040000000000000000000,0x10014080620040000000000000000000000000):=k 9 4 5 0x7b5b688f1579a4d22de57331a3dcb83583
theorem b762:Impossible (0x2004080300000040000000000000000000,0x410014080620040000000000000000000000000):=k 9 7 13 0x12ae1f964d902b8d5d9a98814531eeb9223ca57bcc125c7007dd1131312cf68f7de3126854f903d88a92b460ec44646993b2c4774c547bb104f6da64f540724ef6dc747bff2e965ca824a3603048d783
theorem b763:Impossible (0x10040004080300000040000000000000000000,0x16080620040000000000000000000000000):=k 9 4 8 0x2d754a3192a82bda956a40c3383
theorem b764:Impossible (0x40014080300000040000000000000000000,0x10016080620040000000000000000000000000):=k 9 5 10 0x1ed0e0f35589a125343c3d16d0e5e2d0b5c87233430ae13c897a9e2ccb
theorem b765:Impossible (0x40004080300000040000000000000000000,0x10016090620040000000000000000000000000):=k 9 6 10 0x93204c83250cb6e177b616946c6b072ac495de7236336fbca1da04d0a0190f312dd6b9835b9a648dcc1342ca56e176a40e092bd4c1f79dd3
theorem b766:Impossible (0x104080300000040000000000000000000,0x56080620040000000000000000000000000):=k 9 7 11 0x59be1a9a9c2c157be086f2359a6361bf17f54922c2eca4216d9d4c320619c282e961884c882bbeea52f269652b6e9a64a97bd7219c90930decb064305b8b07125d74399242b6a1932497395839148c4b
theorem b767:Impossible (0x804080300000040000000000000000000,0x56180620040000000000000000000000000):=k 9 7 11 0xa1b6b55fcc4fa1a9464cd3fc91d0d85b0ce4eb34a965acd326ece86c3366d966445ad4c2453884b21ba853b2322dca933d51ccf23cd48cb95b6a25e0c5c014e56ab91c660ae80b86967d2b065cf1409c2f7a49d7a23f2b9b24a92b327e3
theorem b768:Impossible (0x8004080300000040000000000000000000,0x56980620040000000000000000000000000):=k 9 7 11 0xd9da2125e16b0d1e08ee9e3b50ce56930420f41e7f50b6ab919a4d374c1263779c33b2de68102d71288bbbd669f07bbb35da3dd884312db6997b5e2057ae3dc4b1542e64dd99e4cabb7f21975953
theorem b769:Impossible (0x4080300000040000000000000000000,0x5e980620040000000000000000000000000):=k 9 6 9 0x49baf850c5586f74b2e113c92eb8261999324dde8b40b158845a2de26ecf161847b108625cae045bec6a5a60a7835c6a68605a8de242f0585f8f9689f7409f1c67cff5953
theorem b770:Impossible (0x4080304400000000000000000000000,0x4080620040000040000000000000000000):=k 9 4 8 0x88ed3a40d11007b12842694fc
theorem b771:Impossible (0xc080300400000000000000000000000,0x4080620044000040000000000000000000):=k 9 6 12 0x49868fc426d0d4016aca5b29105b570ae78b3ae96db0eb9246bf2e25015d2ca54597a342c409c547f268f5cf94b9ca7c603
theorem b772:Impossible (0x104080300400000000000000000000000,0x4088620044000040000000000000000000):=k 9 6 10 0x67ce954b54e4f09d0ab326a9871ab8c813d5bbb8c8ba5a56ae44b152ac6e6a5ead1ee2b8039563e0f051931911242fd04026b9c38c503966aaaac5c1c8a69973
theorem b773:Impossible (0x2004080300400000000000000000000000,0x4188620044000040000000000000000000):=k 9 6 8 0x1267f83cf86acf24201733cbe709caa82cdd25ab018ab5e5c1da035491734e954f22a4bf08879e1ab64d1212801b73
theorem b774:Impossible (0x4080300400000000000000000000000,0x6188620044000040000000000000000000):=k 9 6 9 0x24d2a96aa159247885eac0e1d51e644d5b8deae220590e3104d71c0d08769adb6615d6d6a570095b6a844e31db558ab997abe36e603
theorem b775:Impossible (0x4080304000000400000000000000000,0x4080620040400040000000000000000000):=k 9 6 10 0x56d9074f52e62146eb0e9594242f0381b34a02cb2948b4b9eb196a9b8c561ce7b0af65512b3e1b5de8986ca3de3695369fd38d4b
theorem b776:Impossible (0xc080300000000400000000000000000,0x4080620044400040000000000000000000):=k 9 7 12 0x10b05e7ae625cdf6a1517490a74f00aaaf2b15b22879d950f21428b2b3cc3a33a2e6ca9dd2a398178fe42b42166d90bda90973a39cc833a5411d6596be45570cab651a42a3dd215c32b1583d0855b0de15cd4b
theorem b777:Impossible (0x2004080300000000400000000000000000,0x4088620044400040000000000000000000):=k 9 7 13 0xd4d5f55c12eecc6a9661c8c9d3427da847471c65c55657192ef5c714484c79cd5fac6e7f99a605dcd9cb1d28d9eb33274c53559560cb71491314823cf17c1b3aa61beda204a5304fd596137cb81d216dcd4b
theorem b778:Impossible (0x104080300000000400000000000000000,0x6088620044400040000000000000000000):=k 9 7 12 0x8cd5e991267942f2cd5c0252b8215562cee6eb096dcd4ace9e2c79cab3367e922ec28aab2ad9616bf7f485d544a2bc0f0af29798901c21a8c7e83945c295f455c708581619f3c33e32a2e641d7c0494b
theorem b779:Impossible (0x4080300000002400000000000000000,0x6188620044400040000000000000000000):=k 9 6 8 0x52a9eccc647ab23efc22c933cf84436af57ef32bc8929eea5590ceb2da2916e0aa5de548d85590e522c70548b4481c52fc703
theorem b780:Impossible (0x4080300001800400000000000000000,0x6188620044400042000000000000000000):=k 9 4 6 0x149321532d864c0b0b997f7a969458a4ab
theorem b781:Impossible (0x4080300000800400000000000000000,0x6188620044401042000000000000000000):=k 9 7 10 0xa3654b9986d6151b12698652d54325cf14cf81848b4c072410dabf4a163bb35a6c51b7c3618c08a85385d08618d8a5946f54d8034abf9986d56e7e94a1530de2ff3d56e643952a3bca8f4db265076ad562e3360a83802c2bf1993
theorem b782:Impossible (0x4080300000000400000000000000000,0x6188620044400842000000000000000000):=k 9 5 7 0x1737d4b9eb19919160a72b2a02aadf2e702148733daacd4b
theorem b783:Impossible (0xc080300000000004000000000000000,0x4080620040400040400000000000000000):=k 9 6 10 0x1d2d4b350b13ba42a0989e5ca478341485a2499ad92526e981c290b4256c34c411d7ab5de934596d027c3
theorem b784:Impossible (0x4080304000000004000000000000000,0x4088620040400040400000000000000000):=k 9 6 9 0xf52a00d567eaa47462c0b069ad3bca8dcdc6cb346dbe5d56593dbaddc7136b959a25170b8c0b4ad145a85fac8f2aaf55aa6790ae79cac8b553a2e623
theorem b785:Impossible (0x104080300000000004000000000000000,0x4088620044400040400000000000000000):=k 9 5 9 0x1a9ad6e4d00bf29533f9093f52e796a64bb73aad33a92e25645fa976920ad6e57375f2d4b
theorem b786:Impossible (0x2004080300000000004000000000000000,0x4188620044400040400000000000000000):=k 9 7 12 0x2953e54c6e1f2c58ad000358b70190406a5eed13a51172cd940f81d52981d5bcc9be492fd80dea0260ac5d680a50733a82e564875c3c82b6e779aabce538d960317f93a0166b44fe045cd3
theorem b787:Impossible (0x4080300000000004000000000000000,0x6188620044400040400000000000000000):=k 9 7 13 0x3f25cfc970bf62b4e8f98135488090b8f28b815ea916ac0dab54eb2272b74926a95305a4996ab54ac804f8613541127048f933e89c0a54b8cb822c599423248a4c695cb335fc980e3822cb3aa14b22603
theorem b788:Impossible (0x400004080304000000000000000000000000,0x4080620040400040404000000000000000):=k 9 6 8 0x575b911253982d16511e2314bb7a591a10395d5799d6e9c6522538a48889a72b9a960f9251100d1ed9d3
theorem b789:Impossible (0x400004080300040000000000000000000000,0x4080620044400040404000000000000000):=k 9 6 11 0x317c0f2b68913803b57042d746aaf4c13e314a824893109cd600ea9878dad2479bd346ab07f1e0ddefe454f003227a901206b
theorem b790:Impossible (0x400004080300000400000000000000000000,0x4080620044440040404000000000000000):=k 9 6 10 0x18b03802d111f94558a742214973966a35169739a7a3c566eaa6422ce88b74e5cd86037f354cb8618a6a51175403
theorem b791:Impossible (0x400004080300000000000000000000000000,0x4080620044440440404000000000000000):=k 9 6 10 0x8b1c895b669a5e744e551a912a80448b4734e54cec4aba0ab9666b4e86956060ac4032a6291644d46d50b7bc97e2a18f9289972a5cc8b61893
theorem b792:Impossible (0x40000004080304000000000000000000000000,0x404080620040400040404000000000000000):=k 9 5 7 0x5cd6e1d2b82ac14aabcb01a491ed80daa623a1be0e92b
theorem b793:Impossible (0x40040004080300000400000000000000000000,0x404080620044400040404000000000000000):=k 9 4 7 0x56ef25479d9704c9301a3cba6d919a65953
theorem b794:Impossible (0x4000000c080300000400000000000000000000,0x444080620044400040404000000000000000):=k 9 5 9 0x366187429a03cb24a9582d0ba4e8e52034b9e50102b
theorem b795:Impossible (0x40000004080300000400000000000000000000,0x444088620044400040404000000000000000):=k 9 7 10 0x1390a6af4b7319a57b8323a0a6a7a72be4d58b01a889caa11d02c0da9b990f1413e45444f1659ff701a540461bbeec90eae8f4fd49b9002ea15820ee158a758907b78acc049d36ab52e65db6e7a3
theorem b796:Impossible (0x40000004080300040000000000000000000000,0x404080620044400440404000000000000000):=k 9 6 8 0x1bb6b254e49e93a09096871b9f965364845d49b64fcbaa649ae70be7d64abc93c8d994df23a70b4e9102f1d640153ae65db
theorem b797:Impossible (0x40000004080300000004000000000000000000,0x404080620044440440404000000000000000):=k 9 6 13 0xb6e511551517f4e8c42cca220c911565dbfa02a2d62c5854455ce946814880654d93734abaac522d2b953a5e458c3cca52b0ab85aafcb
theorem b798:Impossible (0x40000004080300000000000000000000000000,0x404080620044440444404000000000000000):=k 9 7 15 0xa50034978abed5a310515844ac9532ee953330ceb9ba64996d22492b35cfe8759566a54ae0160d2a28c8bccc97fa795577dd22d64acb6df19d645dacd93acf83aea9de458c4934ab228525a57b7302cbb6959b3
theorem b799:Impossible (0x400000040004080300000000000040000000000000,0x40404080620040400040404000000000000000):=k 9 6 10 0x7a6e93bc2d85f2c49b248bf9ea5daf1f783b59bd1057cb6ac54bbb13118ab379a327cb4ac14a54b1eebcba59a755aa6e86b
theorem b800:Impossible (0x400000000004080300000000000040000000000000,0x40444080620040400040404000000000000000):=k 9 7 12 0x1adf3eab32c82becf8d19e4cfaedb4a798d22e396ba721e2e999f0c16ed19470b8758ede06ae04ba91d679639535db490a02d1de487b423d5d521aed3521f861b2ed7e5b56b92eecaccda86b
theorem b801:Impossible (0x40000000000004080300000000000040000000000000,0x400040404080620040400040404000000000000000):=k 9 7 11 0xacd64aa49a2d33e550d4bc8b3afc912ec992ae3c92e934c92d554759b32eed6649952cbaa92edf975b6a9b95c3ad4b15aca852317c9ebb562b4b9b0fd786d60348aab92d5973468b7c928a34acd795f296667bd57044ea80623553beeb
theorem b802:Impossible (0x4080300000000000040000000000000,0x40400040404080620040400040404000000000000000):=k 9 7 11 0x46b2d5e5a8d9035a05498d5f8c069535e44036eb4cf9ea5f0f32a7c9344a9a6528d48f127750b6b8a59d6caa5557b78793c8a8d5b3286c8e86952a9c6ed009d7056d538e53c7cacc80623
theorem b803:Impossible (0x4000000004080300000000000000004000000000,0x40404080620040400040404040000000000000):=k 9 7 13 0x2a5df3359ae0536094542ac55425117546dd92e1d22b48655cad578a779508b1278a51f4cf968c8665d3c5c532ca6aceb11a4d3bf33d412493cc8909687168dcfcb85ea7e4b3b3cea38db988d4b
theorem b804:Impossible (0x4000000004080300040000000000000000000000,0x40404080620040400040404040004000000000):=k 9 5 9 0xcb2487cb85539240113ae62b4ab14ebf1e46cf06c913980d126034b31504dea623
theorem b805:Impossible (0x4000000004080300000000000000000000000000,0x40404080620040440040404040004000000000):=k 9 6 12 0x5355844602a546617002562ac139e0d63a708b36e49362709295dd759c5f22e6d5200150a691624d92034a300f86e6d0095917f9652a0f32480d2adabfc99e22146019b301b7466623
theorem b806:Impossible (0x4080300040000000000000000000000,0x4040404080620040400040404040000000000000):=k 9 5 7 0x15ac715bc3470a44f1d2ed6fb76953b467b04a822603f4a72eb
theorem b807:Impossible (0x4080300000000000000000000000000,0x4040404080620040440040404040000000000000):=k 9 6 11 0x74ed0d0ed2e6537c8af6ae553845e29b76bc5691679d05cc4649126cbe153a31a6662a6dc89384976e499660372b01b2dccf1103988ff2c46dcc31109301da972b680c5588d9b32eb
theorem b808:Impossible (0x400080300410000000000000000000000,0x4084620040000000000000000000000000):=k 9 5 9 0x12d61ac5fa4ab7cb54ab165439b64996da4a7a8b2438065aacd157ecf14dbb9433f4b9573
theorem b809:Impossible (0x400080304400000000000000000000000,0x4084620040010000000000000000000000):=k 9 5 9 0x4a9942fce04df2073acf0699067c619329ac33618cbc48ce9b6dadae5973
theorem b810:Impossible (0x400080300400000100000000000000000,0x4084620044010000000000000000000000):=k 9 7 12 0x17913b102acea51f65ab4e5b5a8875901d86c5691573d55cc8c8a1ea6ac92b96af470bf38acf0a9ae9300886b0c80dc7b3498f96acd685921201d3f1aed6bcb691ecbe281885665d65536c3a6b9327e409af869d7d648df2fc6acab
theorem b811:Impossible (0x408080300400000000000000000000000,0x4084620044010000100000000000000000):=k 9 5 10 0x395084d78b01022af15cf7e287274b65aa95008af160d60b4a6ab7022af8b
theorem b812:Impossible (0xc00081300400000000000000000000000,0x408c620044010000100000000000000000):=k 9 5 7 0x3144e67b516e141cc102ec6f13ae8cc98b52
theorem b813:Impossible (0x400081300400000000000000000000000,0x488c620044010000100000000000000000):=k 9 7 11 0x4314101423b242b844b91c28f3dcc8b7c85f79ea21d0dd3c7e2851d3204644437e70f5e29510d134559f1609510d9215996590215a47b0d8a4eb881238dd5ef8c9b048d5f8e12a4504197e9120ad36e232aecb
theorem b814:Impossible (0x400080300400000000000000000000000,0x408c621044010000100000000000000000):=k 9 6 8 0x36d7c917290a11c51f303c4142ba3e2658a58fea8180cf249fac9300b9d2a51548c06214858b230c973012cc6b
theorem b815:Impossible (0x40400080300004400000000000000000000,0x4084620040400000000000000000000000):=k 9 6 10 0x95acca4d5335aec4a5ed32cf90b60c82b6af46d1e03e4bb125470465b937da1c23d89dae57d70663edda605cd2b
theorem b816:Impossible (0x40400080300004000000000000000000000,0x4084620040400400000000000000000000):=k 9 7 11 0x7daa70e05036cb12b45223566b6ef0552f2a960bc308905f65ab87290a32d59bed53910530028c694c5b2b83161d244fabcc8652b65f1c655995aa619c1c6192065cae3005f7458b3
theorem b817:Impossible (0x400080300014000000000000000000000,0x44084620040400000000000000000000000):=k 9 5 8 0xb257d2fa42855b33c5d67e9aa1a99156e72b11e2e505325aa0286c02dab
theorem b818:Impossible (0x400080304004000000000000000000000,0x44084620040410000000000000000000000):=k 9 6 9 0x5ab97cc9d3ea2db5582992b705af5d5b129779cc9d379de589f82ca565b6ab3264b7a98bb22ce96b874c4173
theorem b819:Impossible (0x408080300004000000000000000000000,0x44084620044410000000000000000000000):=k 9 6 11 0x15a4545940973f1cafc102922c968532ac922b72b0528b9cad2acb6f8ecb2c91010d78a2c23f15abdcfd4737266b7e95b9a914a8532ac44938b
theorem b820:Impossible (0x500080300004000000000000000000000,0x4408c620044410000000000000000000000):=k 9 6 11 0x3cd9cbae3028c995e2c2da5ce070b60b2946e21464fe8ab0a62916e7422e54e8ac62924d00b
theorem b821:Impossible (0x2400080300004000000000000000000000,0x4418c620044410000000000000000000000):=k 9 6 9 0x5267bc5041ad81c3d445c2d83911ad41a5c22e08a846c3c592350adc67f4c449eac89ae7e9d90cf0d78300b9cd3
theorem b822:Impossible (0x400080300004800000000000000000000,0x4618c620044410000000000000000000000):=k 9 7 12 0x106f310b96dc205108e3a22da65973b2e4bcd65a6855821415a65b24e109284c28e324d732db4596456986fb265ecb7342ae920cd0ab2e643f4d7306c52a9ca95e14cb6917e914d708b2a11bd335a8426e0a579d05845b0d2e40c29e3
theorem b823:Impossible (0x400080300004000000000000000000000,0x4618c620044410800000000000000000000):=k 9 6 10 0x1193a55052a6bed2ace929eacc62b4ca88598adaa2e41773679014b14d27ef2ace82cea22c56c1fab14e5305d445d25f847e27a2665b7aa07e3
theorem b824:Impossible (0x400400080304000000400000000000000000,0x4084620040404000000000000000000000):=k 9 4 4 0x66f45a2722f13e14b
theorem b825:Impossible (0x400400080300000000400000000000000000,0x4084620044404000000000000000000000):=k 9 7 10 0x2954f2a8433e771b5269be4f9001aa15be14b95b645590de6f1f8b03ead1913bc88aa03e94598ad2a766078ea94bd5aa2ad878a47d57de4932649b0c2be324c02ae46f923c08b98d7536a84022cf281805594d80a5d668fa20a42820ab22e6b
theorem b826:Impossible (0x4000000401080300000000400000000000000000,0x404084620040404000000000000000000000):=k 9 4 6 0x9686deac59890bf12fdc866559b2cab
theorem b827:Impossible (0x4000001400080300000000400000000000000000,0x404085620040404000000000000000000000):=k 9 6 11 0x14d22c40b71b55a89fe6ef71098548c91719b3b002d0b248128e96d9f4b67607cdf9964af528c816e922fab
theorem b828:Impossible (0x4000000400080300000000400000000000000000,0x405085620040404000000000000000000000):=k 9 6 10 0x2b257f64b302c4c1685131b9f8ec8d156a58af5e2c1063740a8d655916293ce570b1ce14cbf10b342aeab05a8b4cb49f3c3e2c69f2544365320ae6b
theorem b829:Impossible (0x400000000500080300000000400000000000000000,0x4000404084620040404000000000000000000000):=k 9 5 11 0xa6b6911d2a8931ce4f8e374a1932afaa486b42b
theorem b830:Impossible (0x400000000400080300100000400000000000000000,0x4000404184620040404000000000000000000000):=k 9 5 7 0x1ab7926dba71dae69a6615fbf5296dcfd36324c9f81668982b087026b
theorem b831:Impossible (0x400000000401080300000000400000000000000000,0x4000404184620040504000000000000000000000):=k 9 4 6 0x1e74f35792287a9c6c00aeb
theorem b832:Impossible (0x400000200400080300000000400000000000000000,0x4000404185620040504000000000000000000000):=k 9 5 8 0x5bd5246a85ad5d565c2de2e028d6162e82b
theorem b833:Impossible (0x400000000400080300000000400000000000000000,0x4000604185620040504000000000000000000000):=k 9 6 12 0x79d4c86a218ad0aead1a8d6ab1aadd62b48ef9e2e6b51b34ac6a9262459f502d216fbd5d1742b48f026bb0dd16e9e3cb6a2c936a219f02b2b854cb5152c7b50a478135c73
theorem b834:Impossible (0x40000500080300000000400000000000000000,0x404000404084620040404000000000000000000000):=k 9 6 10 0x153a68db2c211f47569923f1767140c59cad2917c02b659264924d5416ab1df18150305a15c319b69fb2cab
theorem b835:Impossible (0x44000400080300000000400000000000000000,0x404000404184620040404000000000000000000000):=k 9 5 8 0x2d4ab3254dc21a4d2ad1ed3e54f3a172eb15a5563
theorem b836:Impossible (0x140000400080300000000400000000000000000,0x404004404184620040404000000000000000000000):=k 9 5 7 0x1ad2a0cbf0876362907d1ed4ab13858ef2c5d2aeb
theorem b837:Impossible (0x40000400080300000000400000000000000000,0x404104404184620040404000000000000000000000):=k 9 7 11 0xb53e48d9bdd8336ebdad1c5ce7181b747576bc42ce066b4aa7207c0f1d8c5affe328214e48b9ac123d2b85d6c3746158a883a4e614e9b30599aa56f762197576b41897922c2b45b24e7255f2c8d23d89b5643
theorem b838:Impossible (0x40000001000400080300000000400000000000000000,0x404040404084620040404000000000000000000000):=k 9 5 8 0x172352915a556588d7349e2c680bc4f85788bc91c59b5117899ce3355b8c858e62ce4903
theorem b839:Impossible (0x40000000000400080300000000400000000000000000,0x404041404084620040404000000000000000000000):=k 9 7 11 0xe342a6befc4d0daa3b9246f2a170935467971899e639c36a8662b75f475c55598a8654b1522fab0cd8fd682cc548f3a0ad56199acab65aad6188ed5f8f730b68b85bd5a0cb29b95f831a07956f9105445c8dbbc2f2e6490215b1e86aecb
theorem b840:Impossible (0x100000400080300000000400000000000000000,0x40404040404084620040404000000000000000000000):=k 9 5 8 0xc5da35ad5fdf54b8dcf462b4b8c7223cdd1f8d46c8b1a2d53eeb
theorem b841:Impossible (0x400080300000000400000000000000000,0x40404140404084620040404000000000000000000000):=k 9 6 13 0x32b8db5429beeb4056cbc5ba6066b46b8672932e1a3968cd31042e62b1cc2b749f1abf1bcd0da458d1f216c0e46f9f38d11e49f1fcd14af918a91152c3574a5cecb
theorem b842:Impossible (0x400080304000000004000000000000000,0x4084620040404000400000000000000000):=k 9 6 11 0x6aa6409894992047452b0dd1699e3b1128cbbab17ec8940f800e438ef2ea590ad89bf32b05bd5c782d21c0957501990e90a9734159968b5b8e7aa61bd4ecfd3131181173
theorem b843:Impossible (0x500080300040000004000000000000000,0x4084620044404000400000000000000000):=k 9 5 6 0x3160f750a426fc4646299312819e63855c3
theorem b844:Impossible (0x400080300040000004000000000000000,0x4184620044404000400000000000000000):=k 9 7 12 0xb5af5e691b68f2218ddb3471d71b9c397b8a23c82d738b42b5eadb9b8d5391301a4d02e20ad4c88193117399313d1e2f1fb59a92d50608629626a9ebc4a061535f0de0adc884b4884b4af665a4d8643c32238f86d73cca87e65763
theorem b845:Impossible (0x4000c0300000000004000000000000000,0x4084620044444000400000000000000000):=k 9 6 9 0x799bc4e2ddf32483a5efb626cd62331d52646f9a0513a537302e33994a6e619d1ca4b204430a2eef50d9039af53071acab
theorem b846:Impossible (0x400080300000004004000000000000000,0x4084660044444000400000000000000000):=k 9 6 11 0x15bd5459467466be8c326a430cf519c0644f1459b5aad519c32558d62916e593615735fe556a9b54d556272f2a36763
theorem b847:Impossible (0x400080300000000004000000000000000,0x4084660044444004400000000000000000):=k 9 7 13 0x16dd0552ddf2405b9511385aa4193174602af36171b9a64b9c7e2b93dacc3a6cfcd5763148b7b18e5604190226dfe408bf619300544ff215d876539b60764df6976cf3c5c3b5bc7ba373e8618b31b32ae6b
theorem b848:Impossible (0x400400080304000000000000000000000000,0x4084620040404000404000000000000000):=k 9 5 9 0x428125e8b5c847c8b59ac46498121b6e57e03265d562ac55420e9d6d3a5714b
theorem b849:Impossible (0x400400080300040000000000000000000000,0x4084620044404000404000000000000000):=k 9 6 10 0x2235348d2c0c28f8344cb6da64d49244f598ad23eb9bd3fc95664e9e24476594d73d718f8b2cc324cb0e90ec88889893
theorem b850:Impossible (0x400400081300000400000000000000000000,0x4084620044444000404000000000000000):=k 9 5 8 0x14ae68fc1ac331c267d17a222f1a3f2b45b65000b5ca6669d70ab
theorem b851:Impossible (0x400400080300000400000000000000000000,0x4084621044444000404000000000000000):=k 9 6 9 0x12b4af24e21595cad23eaa0b8cd51569902f4619b516f944444c932cc066b48e025599a0d621620d22cc37835af30d0348b7a654c3
theorem b852:Impossible (0x400400080300000000000000000000000000,0x4084620044444400404000000000000000):=k 9 6 10 0x5933b104d63cd00b2aaa352255018ac5a39a6c90cb1e63b5abc59864a855e3455796dea0e6a08b2270b4587433a3018b2a966534eb99eb69d28f702ce54b979a2ef35cc8b61893
theorem b853:Impossible (0x400080304000000000040000000000000,0x404084620040404000404000000000000000):=k 9 6 11 0x937875ee7ecf658bea226c96eedb6ab1675cc1ac5d09d4b1c4d9a3f3aab8db489c679faea32db6e57135f9d4b9aed990b988c5367f50898827ae1d3
theorem b854:Impossible (0x400000000400080300040000000040000000000000,0x404084620044404000404000000000000000):=k 9 5 8 0x2d71345b7332dca281bc5cd3c4b719982d326bdf9daa4d71a4da2fab
theorem b855:Impossible (0x400080300040000000040000000000000,0x400000404084620044404000404000000000000000):=k 9 7 15 0x2b36445dc5826053528d1a62fd367eae48c992573c4937f136588c5569d9b3ab3ecb164b6cee3ab4c892b924db6b5f29a2cc996c4e6aa846f4c52b47160285688cf4d0698b45eac520524ff35cc4bd7b2a2c475db
theorem b856:Impossible (0x4000c0300000000000040000000000000,0x404084620044444000404000000000000000):=k 9 6 8 0x19719a11e541624480b11d12b31ea5e8200bc4999799627c130c9dad49a6ceb325d2b7a763
theorem b857:Impossible (0x4000000400080300000400000040000000000000,0x404084660044444000404000000000000000):=k 9 6 10 0x7cb10b009f3051922eb9e3c4fc224c915168a455ce39b2b54ab1c8baa159adc7290aea924119789e3c56d9e6485bf32b
theorem b858:Impossible (0x40000400080300000400000040000000000000,0x4000404084660044444000404000000000000000):=k 9 5 7 0x3163e8da7c80c52608b2833c00b9aff363
theorem b859:Impossible (0x400080300000400000040000000000000,0x4040404084660044444000404000000000000000):=k 9 7 12 0x156ff7f239744b974d32c44a03d88e7bc81bc305a97f031b3445c8f1d1b42ae715cacb935d8b2f13f960acfcd16056b1c2e71734cd699513c4d48b2a6bb0fce176a168805359d335b3780b1d5d93
theorem b860:Impossible (0x400080300000000000040000000000000,0x404084660044444400404000000000000000):=k 9 6 11 0x33699758ec4659ed62a2e152bcbb8db6917627195c14a9118e1c22c532b52bab49b3462e72436a499d0c749cbfdbfe4c763
theorem b861:Impossible (0x40000400080304000000000000000000000000,0x404084620040404000404040000000000000):=k 9 5 7 0x549d19626cd55117794ac472a271522ae084a3a64db
theorem b862:Impossible (0x40000400080300040000000000000000000000,0x404084620044404000404040000000000000):=k 9 6 11 0x236f57504ee77c89c8855b77a5ca2a3671b5cfb4cafae5424e16a4ddafa620e9b27a932d595097c5f0346ccc6867c65346b3a7592bdaa4874ae65db
theorem b863:Impossible (0x40000400080300000400000000400000000000,0x404084620044444000404040000000000000):=k 9 6 9 0x3e40b171659a64af2e37321924a8d454c335bc7ed7e36a8a8d403c5a3f17abe3e062e50570a54437cd9f4384002e6b
theorem b864:Impossible (0x40000400080300000400000000004000000000,0x404084620044444000404040400000000000):=k 9 6 11 0x15b34f97c996f971b73c76859d88229ad40b35917959b66f2e3303274cd6e51b302f1259914dba1659eae6c66649749b3eacab
theorem b865:Impossible (0x40000400080300000400000000000000000000,0x404084620044444000404040404000000000):=k 9 6 11 0x1799abcd93c4a5789e191197f148f49d1ed377fe62c0e224857358d6f146b591288849a66b9c74a2224e95ed454366f4ef25cfe3d09261b2495655e40b9aecb
theorem b866:Impossible (0x40000400080300000000000000000000000000,0x404084620044444400404040000000000000):=k 9 7 12 0x14b24ae7d31408bb256936abc5f163bcb519e088992442cca2a28d924aab9927b6b772ad2b05caae7a4abb1fe608569d0c7f936f632cd9cdba5157792a22c9b70ae715a2c62056ee74cc7059519aa22c1488473cd940d1926ca00d78ed6499acab2ed893
theorem b867:Impossible (0x4000000400080300000000000000004000000000,0x40404084620040404000404040000000000000):=k 9 7 13 0x314c8dbd9c152856b172433e50b2c165a8b895345596d2a22c49fe5f261bb52a15cadabc5c4c9abde629b7c5ea6e4d99dad71c654a7a8db9579b6bb81735e0d63e0d12744ccd13a991623cccd3a86c10491276acb2c9e4d3a82771b7349a27ac9132ad4b
theorem b868:Impossible (0x4000000400080304000000000000000000000000,0x40404084620040404000404040004000000000):=k 9 4 5 0x6496d26556a449149955623
theorem b869:Impossible (0x4000000400080300040000000000000000000000,0x40404084620044404000404040004000000000):=k 9 5 7 0xf363693385ad44c0184d6bcaba88b840bfc8ad2ac5695f34fa823
theorem b870:Impossible (0x4000000400080300000000000000000000000000,0x40404084620044444000404040004000000000):=k 9 7 11 0x545669d5e8a572b246216650ad2e553779e4d150ab7cc64ab22c49e2e5311b31408898ac36e333050295cac078addc89b555daf5097ea511811629304459d6e090abca49a9405cd623
theorem b871:Impossible (0x400080304000000000000000000000000,0x4040404084620040404000404040000000000000):=k 9 4 7 0x24d4a35a619f245b8d0aaac464c52
theorem b872:Impossible (0x400080300040000000000000000000000,0x4040404084620044404000404040000000000000):=k 9 5 11 0x16a2b5cf4455792273421e2dd790d44cd1ed2a48f8bc5c09ae53d403
theorem b873:Impossible (0x400080300000004000000000000000000,0x4040404084620044444000404040000000000000):=k 9 6 9 0x496afc91064ab9aeb275d268d557f92a8135be4af22ebb78b379b3c48d42cd0d5d326333a498c4d50d6564403
theorem b874:Impossible (0x400080300000000000000000000000000,0x4040404084620044444004404040000000000000):=k 9 6 10 0x2b645d0af26628162b73c5c52272c4c95edcc87e9222a618adcbd32559736b55e3c5583938043f254040ac40455d5d9735a0da222daae2d433116b91aaab649eac0623
theorem b875:Impossible (0x101000c0300000000000000000000000000,0x4484620040000000000000000000000000):=k 9 6 12 0x1ab0364fca5272d5927d6c50ac44059e131525fad158398e3162cea0e65b417abb1d2c30560473c47bc70b6b13b3b27f9c2ffb699d90160f648e664c2b
theorem b876:Impossible (0x1000c0300010000000000000000000000,0x14484620040000000000000000000000000):=k 9 6 10 0x17364978734542802cb0e64b70f0a000272f1c4af6e70b5a88e1414c01e5a8b26dcab02d099cd03c0050c6f9626a053215703
theorem b877:Impossible (0x1000c0300000000400000000000000000,0x14484620040010000000000000000000000):=k 9 5 9 0x2722dc3b89240ac1e15f9cb6e17914936390570ccf207866c94b16493
theorem b878:Impossible (0x1000c0300000010000000000000000000,0x14484620040010000400000000000000000):=k 9 6 9 0x480b2724478e5db3acde9992e684d4439c96e5190c893326d900f4ee9aedd3c0102da551c91e2ab859902bb26b9aaf8b25b642f12397e3
theorem b879:Impossible (0x1000c0300000000000000000000000000,0x14484620040010010400000000000000000):=k 9 6 13 0xa4988c8523244f336ddc657d509032a58b152e7148771211350e5b65cfb63d0386392688e5e999186c149e8b96f4866397a5d33572f1d73
theorem b880:Impossible (0x2000c0300010000000000000000000000,0x4584620040000000000000000000000000):=k 9 6 11 0x5b65e384c32417ecd94d703499e3d0e935f182976fb22ba2cb5e62a5dabb74ae5f6409e9b576ae3c5577a42d104c3260b972403
theorem b881:Impossible (0x202000c0300000000000000000000000000,0x4584620040010000000000000000000000):=k 9 5 9 0x1d456f297b803e4bf18289e5b529c70eeb2db65c715809425cd74be403
theorem b882:Impossible (0x2000c0300000000000000000000000000,0x24584620040010000000000000000000000):=k 9 7 12 0x7644fbad0031374e5dabb2db5c25612ebd0259a80d9ac2603126c97054a4058a2c029af4005a76a27f09bf14fbf10100bc7d915b03b23e00e866a6be33513eb9d2d92d6e106d9a02c4b00958ab97927d93e09e8b56e411bd3
theorem b883:Impossible (0x10c0300000000000000000000000000,0x4784620040000000000000000000000000):=k 9 6 8 0x1d5c8ea43c510e48401b0585639861cdb6796881096e920236af164b41001a03552631fe7dd703
theorem b884:Impossible (0x8c0300000000000000000000000000,0x4785620040000000000000000000000000):=k 9 6 11 0x6d13f116e25c34caf1c883289dcf2a529ac53c0d8277261c67d2bcedb576f4871e9b958e92036af166fb0c913eeb0103
theorem b885:Impossible (0xc0300000000000000000000000000,0x4785e20040000000000000000000000000):=k 9 6 9 0x22f1e8a0b64643c436c288dc9a16ca25c7d93ab93d1a2af1bb8511499e10e44a6b43936ad164bba5cb95789b0d5ba485d09703
theorem b886:Impossible (0x40000090300000040000000000000000000,0x4484660040000000000000000000000000):=k 9 7 10 0x2a05dc8402b550bf16035e82933d09c5dab93e53242056f5aedb57276bc5a2d320aca990dc28ca9792136c913ca0bc5e9b41ce18d62be1b95494e485f2dd6ab480ff2626eb43bacdb1e4dc26edd178b59a25c4158d703
theorem b887:Impossible (0x40100080300000040000000000000000000,0x4484670040000000000000000000000000):=k 9 6 9 0x537816d65faed69502beab6d80d04a10a994d4af2b26536b9e50cd9388b3e1c73c1a94792242153e16ccf285cf6870870c06c0c4b
theorem b888:Impossible (0x40001080300000040000000000000000000,0x4584670040000000000000000000000000):=k 9 5 7 0x534a6db6c54abdb387cb400d0ee54e008cf255c4b
theorem b889:Impossible (0x440010080300000040000000000000000000,0x4585670040000000000000000000000000):=k 9 5 8 0x2d7080ba2d76191f345a840224a1239bb14b8b95223201ac4c2b
theorem b890:Impossible (0x40010080300000040000000000000000000,0x404585670040000000000000000000000000):=k 9 7 11 0x68b052c5c67ab2dac5d451b7c9f186f17a591006b1e2c14f561b68ba8a365b7ab4b25a078b3a8c9956e174804147cea7cad1c25113e4eaf167cd2f26d1fa402ea3262394f2fde7cc588b4168f3c22e10e7099615f55b3
theorem b891:Impossible (0x40000080300000040000000000000000000,0x4595670040000000000000000000000000):=k 9 5 8 0x297af04880bc84b8380d8ef5342b01bd5ead97f2e0237ad17cb809f6b
theorem b892:Impossible (0x40100080300400000000000000000000000,0x4484660040000040000000000000000000):=k 9 5 10 0x1f2935ab49b24c4a8fae124a6d51488ad9acd6ae4824e30c973
theorem b893:Impossible (0x40001080300400000000000000000000000,0x4584660040000040000000000000000000):=k 9 5 9 0x2626ae82f75238535749e20ad196d94857b580d0bc58d503
theorem b894:Impossible (0x40008080300400000000000000000000000,0x4585660040000040000000000000000000):=k 9 5 7 0x3cab208b6813f119563557386cf92f8826cb6ae8b
theorem b895:Impossible (0x40000080300400000000000000000000000,0x458d660040000040000000000000000000):=k 9 7 11 0x4b429d78972f80ad06f26060368780adab0583a4da2e49965c40b514a71cfeaa1e8d76196963b7c624d59f38c9824a10c411f29215ed3a4b90f9c5f36e939e4159971930e3b5ba5dadce732cc3945953
theorem b896:Impossible (0x40100080300004000000000000000000000,0x4484660040400040000000000000000000):=k 9 6 9 0xb5a2497b53285356ac17012d5986656d9badae4672b704395bad76b5006873a2c598adb3e079fc1d5d5e9fd704ad8b
theorem b897:Impossible (0x40001080300004000000000000000000000,0x4584660040400040000000000000000000):=k 9 5 6 0x8cdb10688e8689e06036cb894adf1b572be5e36b
theorem b898:Impossible (0x40008080300004000000000000000000000,0x4585660040400040000000000000000000):=k 9 5 8 0x7920c05bca7ceacc16a528f1192dcbe8acbacd4a7a5e1ab
theorem b899:Impossible (0x40000080300004000000000000000000000,0x458d660040400040000000000000000000):=k 9 7 11 0x95116bd5dab8a20e0b39595a2e56b9b176b5f68b7ea62f1be78621d42baa6b7ae958ba8284a52e05bc0cf982f1c48c916857e6c7f9f2d738543868a15e3127ac76c37ae6e795e865f0f7225acdb19e7c67cdab
theorem b900:Impossible (0x40000080304000000000000000000000000,0x4484660040404040000000000000000000):=k 9 7 12 0x14d45a2304957ba70b67597cf90d7d3b5fafe7d5345be7c7301bd555c46c92ae3c35a54e144ca6a8faa546bb6764cc69774162fc2d99532e3d395b6e4c1064c13e0294f5a2d0a522a72b0742701ac4b
theorem b901:Impossible (0x440000080300040000000000000000000000,0x4484660044404040000000000000000000):=k 9 5 7 0xa983f10506608f9b2d1da87c0a2a603640541d76f0c6b
theorem b902:Impossible (0x40000080300040000004000000000000000,0x404484660044404040000000000000000000):=k 9 6 9 0x22c9381e7890853d5bd60986f0f0daf3e729dadc68cd927177b6e83c95aa2c985654d86d9ca92459b5da4bc0e16f0c6b
theorem b903:Impossible (0x40000080300040000000000000000000000,0x404484660044404040004000000000000000):=k 9 7 11 0xa585af59f0f325f6b9cf9153651ac068a7aff27ac16bcf9ed0ad9215385a55c1e271ad7d56e6994df2ed689ef3e75754ec9b2dd1f324ed78f0c6bcf9c2da3eb9b5b28d6f4ca6fd701b5c6ac990b5599aa573926635c695311993
theorem b904:Impossible (0x440000080300000000000000000000000000,0x4484660044444040000000000000000000):=k 9 5 7 0x32870f96af5f8353d6e3713c580d0aca98ad2a173
theorem b905:Impossible (0x40001080300000000000000000000000000,0x404484660044444040000000000000000000):=k 9 5 7 0xf3a2000d6adf3e565ea9ca4554619b2f2cf254eacc9865f245e5015b3
theorem b906:Impossible (0x40010080300000000000000000000000000,0x404485660044444040000000000000000000):=k 9 6 9 0x79b281b5c70035c87ccadc6e5f8933c44a2cbb629ae6538aa6f4c66bd73e60d71949cee865892c4327276cc06fd01392d78b3e75193
theorem b907:Impossible (0x40000080300000000000000000000000000,0x404495660044444040000000000000000000):=k 9 7 13 0x2971e565e86ca7873b492e189fe40ba214f5764c568575597fc81493ba70b6609e20aea15ca927c216dd37a683406b5664deb45b01a8f9dcdb61116d220275c3522a2e323de8597085abcaf6b
theorem b908:Impossible (0x400100080304000000000000000000000000,0x44484660040000000000000000000000000):=k 9 6 9 0x1297636d427d69922127035d8db509f5eb3d59a0522fef54bd7e4d86917032ef4d4c93c9e199761aecc2ba5f2054ace6916737ce0442723
theorem b909:Impossible (0x100080304000000000000000000000000,0x444484660040000000000000000000000000):=k 9 7 12 0xb6853f39324c5f484d922cfa72ce685fd4459e7abeb86b370b06a50f30bec4a81ff4c484df88ae15639b122f5669b1e5895e69415c0c89f34b940495aa9a228e615f0cc9b2ca9564a2af938e49e742e0b3b1be49163ab79a4454faecb
theorem b910:Impossible (0x2001080304000000000000000000000000,0x44584660040000000000000000000000000):=k 9 4 7 0x9a94fa6232ef424bd02b
theorem b911:Impossible (0x1080304000000000000000000000000,0x46584660040000000000000000000000000):=k 9 7 11 0x3588e4f422b2b52a617aaaaf9780f3e395abc6db832a3d345b201441531cc8f2fb215e3b2debd9a39ba70a047930df96795a09307e3390ae059d421799cd91a17953156017f97ca15e3b2f9640b726327ab86703
theorem b912:Impossible (0x400010080304000000000000000000000000,0x44585660040000000000000000000000000):=k 9 6 9 0x4aeb7957bfe893619620f39cc1ff99ed7bd0a53c380ca97857359e6d429e51e5c6c0088b64ab0294b
theorem b913:Impossible (0x10080304000000000000000000000000,0x444585660040000000000000000000000000):=k 9 6 9 0x18d100c9e79c1cd61993c79b2a242b6252df245e2672acfa842f7b57017a9e2a45db3d9a49b675348f9e5108e4b866cbfc651e67378f35d4d9ca80bc47d445bd3
theorem b914:Impossible (0x10000080304000000000000000000000000,0x44595660040000000000000000000000000):=k 9 6 11 0x3cd93d25323af0a7cd9735ce68486a7ed0ac4bd1b959aaa25b138196d5a0299167034c825b137e699567d622cc2b6b
theorem b915:Impossible (0x80304000000000000000000000000,0x54595660040000000000000000000000000):=k 9 6 11 0x1a945f2b2e4326cff1ce5f9ae42f42dac16b10568d33205bb119781926a84fbb7c92af2bcccb96d6232c15890ba591c0db6e8c4b
theorem b916:Impossible (0x402000080300000400000000000000000000,0x44484660044000000000000000000000000):=k 9 5 8 0x1c920d7c2c298e0a031389ac0080ba2de2db6b1086496221186e96c3647c415973
theorem b917:Impossible (0xc00000080300000400000000000000000000,0x46484660044000000000000000000000000):=k 9 4 7 0x525a8ec4a1f76bc8690d61973
theorem b918:Impossible (0x400000081300000400000000000000000000,0x846484660044000000000000000000000000):=k 9 7 12 0xb5022ed93b138be3a2d3281f263257e0523e701ab5515ca5a7ca158ab90f901ab7adc6d92e4bb6f4d57bf4acf3e405a6196a6e360073fcb8d766843b4cb0aca99a995905e7b45528c056f5973
theorem b919:Impossible (0x400000080300000400000000000000000000,0x846484661044000000000000000000000000):=k 9 5 8 0x10d2a1f1e9af3caed61957948549e55f865c71ad5bb3
theorem b920:Impossible (0x1400100080300040000000000000000000000,0x44484660044000400000000000000000000):=k 9 4 6 0xbbbd483d2f5229f0dc2e1a52a5e7808b
theorem b921:Impossible (0x420100080300040000000000000000000000,0x1044484660044000400000000000000000000):=k 9 4 7 0x697107c22232ec3489eb
theorem b922:Impossible (0x400100080300040000000000000000000000,0x1064484660044000400000000000000000000):=k 9 7 15 0x25a055357874ae15619f2fc0a604d6196aea9b244ec81af5b56b315b07222a0936ce8218bb36c953eb4cb56996a8391152eb61cd868ae10a953fad95086089eb6af262b5e88f15fbdea29e13d3
theorem b923:Impossible (0x400000080300040000000000000000000000,0x44584660044000400000000000000000000):=k 9 6 9 0x3c9f172fce00ae13df0081f1ab6cc0ec853d343d724cf2b992cf6c1f882bc62963ec6c1cf8b4c26b5038acc9685735953
theorem b924:Impossible (0x400000080300400000000000000000000000,0x44484660044040400000000000000000000):=k 9 6 9 0x6e4a85c32ed569a591573cc30b9cd6a923f105177d18664ebb6ab489a64972866196bcb86b48b9212789549d1abb2c6b
theorem b925:Impossible (0x400100080300000000000000000000000000,0x44484660044440400000000000000000000):=k 9 6 10 0x1a1dc3215b5232196a61465b157a05631dde9d8d4daa69e242f6a1976a866d9a2027ae1c55af4d4ecbdce214f18a7a96ac2e011093
theorem b926:Impossible (0x400000080300000000000000000000000000,0x44584660044440400000000000000000000):=k 9 6 9 0xa5d13539d124e0fccf8798eebb744937ac92c7d109769a2f26b6adc691761e79a449d1884be8db2c7d0d5973
theorem b927:Impossible (0x4001100080300400000000000000000000000,0x444484660044000000000000000000000000):=k 9 6 11 0x46578e47412370552b8ae8f0ac366a47e140026cab30264b76944bdfc9921c32d865e94bf1a28658b56229d0481ce32059578d970a1140456a016e3
theorem b928:Impossible (0x4000100080300400000000000000000000000,0x445484660044000000000000000000000000):=k 9 7 13 0x1a914c6487026b90190a15f27912aed1d3bc90e72f43c91e4c59a2c845b6d82d843e4793ead568f0c98d9702228a48d29aad86553aee359a75e4b748138cc803d5629950abfaf13a19701aa5c93
theorem b929:Impossible (0x4000010080300400000000000000000000000,0x444584660044000000000000000000000000):=k 9 6 11 0x79f1a952a575a04ac826d5d8f56bd61388ca0e0be0cb8b4bb50ac32ab4099ae17562932826d5cd749d3c96c101286ae10af6b
theorem b930:Impossible (0x4000000080300400000000000000000000000,0x444594660044000000000000000000000000):=k 9 6 13 0x9cbd52d0275727899330b93037e640b301e83384fcec68b07f53f7d1f2c1309b347c731504c130a8b026085008ab91a3c42f1ed6d9d0d7f27c35fb5c93
theorem b931:Impossible (0x400000001080300400000000000000000000000,0x4444484660044000000000000000000000000):=k 9 5 9 0x4a481323204c5f42c221adc6b64086b6acb68df2503
theorem b932:Impossible (0x400000100080301400000000000000000000000,0x4444485660044000000000000000000000000):=k 9 5 9 0x6c8b3abeac342e41c0271972f1a4d9a1d2f2a5b8cb69d24b
theorem b933:Impossible (0x400000100080300400000000000000000000000,0x4444485660045000000000000000000000000):=k 9 7 13 0x526dc2ba0d02c56c88ced481e7e99ab2663456e0f73cfd2115f259d24464e8e1ab5282f147859026adf6890e98acd6e5e3a5f514c26cc8df9de64f04a9617997d1b496a78dc58d026d5de549aa4703
theorem b934:Impossible (0x400000000080300400000000000000000000000,0x4444585660044000000000000000000000000):=k 9 5 9 0x394cbb2e491ab70809bf32cd8f4524090d37f38102bdadaf
theorem b935:Impossible (0x100080300400000000000000000000000,0x404444484660044000000000000000000000000):=k 9 7 12 0x18b249cbe42a59e285f196ae49a4db9836c719d3fdf4a859ed21aeda610f3a260f74c2bbad926e3fe3ef4592755b3669374964a5ae58ad7e74ae3afa50ae95ab8191093358215afcc56851174a17b540d4b
theorem b936:Impossible (0x80300400000000000000000000000,0x404444584660044000000000000000000000000):=k 9 7 11 0x1163301ca727dc0901f9cdf391e428415e25c9ed709b7122958dab41be77a4e60194d76ae20e2bd46ddc9d8d06ed654d76a51a810ac578880e4e83c9671280af6bc55a09c49070ad135fa4321423c512725973
theorem b937:Impossible (0x4000100080300040000000000000000000000,0x444484660044400000000000000000000000):=k 9 6 10 0x155ebcf655ef1cc06a5329a434ab95674fae56d862ce6867cbb1d586736bd405efe3f2b0d5dcd15a64c2e32bdce8e405c02a493
theorem b938:Impossible (0x4000010080300040000000000000000000000,0x444584660044400000000000000000000000):=k 9 5 9 0x52b5f34ab7e9af7ef89e2ea98adf3c39795516d6bcf1264c86e2f0e000d0ae4b
theorem b939:Impossible (0x4001000080300040000000000000000000000,0x444594660044400000000000000000000000):=k 9 6 12 0x32fdcf9b5f579eaf27ac7689f36d8e49e1fba2f5754dd243f363dcf8f73f5b5af301b2350878dcc16c110bc9e8782322027a6e9da85af4db80b639a32799f135e9579c93c9cb
theorem b940:Impossible (0x4000000080300040000000000000000000000,0x445594660044400000000000000000000000):=k 9 6 10 0x206ea5cbeb0a263e6ce8af9e1cd7036d68564cf1bdf4a640f9253267d3e7e9f9e8d940b89f6b62679c5f1c3dbe0493
theorem b941:Impossible (0x100080300040000000000000000000000,0x4444484660044400000000000000000000000):=k 9 6 13 0x126cd15355e4abc61973d702fda904b5af31a74c1300abf1af315a150798423f0f303f2c16f562d7ffc380af86f3709f303b1e2cb85b0d02e49826002de1953
theorem b942:Impossible (0x80300040000000000000000000000,0x4444584660044400000000000000000000000):=k 9 6 9 0x31abc9252bdfa016bf3da6dbc90adae49f0d158b8572fd10e9484d40f10ced7fa9acf9b56cbc78ad761f3c4f881953
theorem b943:Impossible (0x1080300000000000000000000000000,0x444484660044440000000000000000000000):=k 9 5 9 0x2b2c92da44d5cd3bca57e7ba4ad63b5f8810d7e5e2456ed623
theorem b944:Impossible (0x100080300000000000000000000000000,0x444485660044440000000000000000000000):=k 9 6 11 0x15a2c628db840b429915332c8adc2d922c8191516093250dc6eac8e694167d3549086893a35314900b
theorem b945:Impossible (0x80300000000000000000000000000,0x444585660044440000000000000000000000):=k 9 6 11 0x36d7c853d60b42b6b5da4b48bf8e6b47e44e1481634513c0223e7caf4d1c7f26cf8deb95bc2c65e73669c28b652af15582c02f1ed6d5ba6c35f4b4455b5c93
theorem b946:Impossible (0x52000b00000000000000000000000000,0x806a0040000000000000000000000000):=k 9 6 11 0x425c9c1ebd2f5a5a25d9a0d12e00b81cbc550e17038d2deaeb35127a35b3dce6931c5e97c26b34953b28397e1b582a2701530c498d76811c765c2b82ab3f4be1a3
theorem b947:Impossible (0x42000b00000008000000000000000000,0x906a0040000000000000000000000000):=k 9 6 12 0x1b17b92d68e5b5d9b0d06f09ade6ad2833de86bccf0939d625b8c23244e48ab22549d07059ae64e1c3af2e15ac8683496b97a1ead5610f329c51875a2af2e2f6b
theorem b948:Impossible (0x42000b01000000000000000000000000,0x906a0040000008000000000000000000):=k 9 7 10 0x189715324258adba092f3b5205c3ace69cdaed9cdda7c344971533412f15799d701663b54f8ca7179e2893319adba1d628de2589735a54bcd958e1cbad96ed0b8f525a564b488abb463639ed7ac9971524a354a70c783
theorem b949:Impossible (0x100000042000b00000000000000000000000000,0x906a0041000008000000000000000000):=k 9 6 11 0xb6e52d1cd121566348934e5c962707eb0e0eeb05d3b0daf57a6699acd325dd553c45bb2ddee3c744d60d68aa79a24af5a54af0c70b8d3cd6e4e887836553e1d95c775b73
theorem b950:Impossible (0x8000000042000b00000000100000000000000000,0x1000000906a0041000008000000000000000000):=k 9 5 6 0x155546f32d56cd5d697b3738e705be18cd54643
theorem b951:Impossible (0x42000b00000000100000000000000000,0x81000000906a0041000008000000000000000000):=k 9 7 10 0x42aade3f864b68f87acf97a59a5463785761f3856ba065d670f23851da1c319aa8d9641d2171e38c866b81d3873a91aad0dab5c5f0e5267c6f19607ce32e1850ccb8527ee71c60a6321f13
theorem b952:Impossible (0x42000b00000000000000000000000000,0x1000000906a0041000008100000000000000000):=k 9 6 10 0x44d6dbbe4939e1d1375e4a59adbbf9484d6e3052add7862b81ad6699fa5c26b0534a8d6887b5990dae3acb9f06b40364f2ae5294fa2f04848cb3598ea9c53
theorem b953:Impossible (0x20000000804002000b00080000000000000000000000,0xc06a0040000000000000000000000000):=k 9 4 6 0x5431212248f544073d51163
theorem b954:Impossible (0x20000000804002000b00000000000000000000000000,0xc06a0040080000000000000000000000):=k 9 7 12 0x4cd849bedc478b542cf4cf7b1853459e22ab3227e913910534bed0b6d85668a44d878345b9cd92f3f85730ac68a44cbfb5f8cfa14a188c39965566bff38be645113270e67371a6458ab8352754a4374c88f811784a3
theorem b955:Impossible (0x2000804002000b00000000000000000000000000,0x200000000000c06a0040000000000000000000000000):=k 9 5 9 0x35b271e025d8cb0c32c191916098ca9f39cc32e4593553037d915453c2
theorem b956:Impossible (0x20804002000b00000000000000000000000000,0x200020000000c06a0040000000000000000000000000):=k 9 5 9 0x33361cf997252920e7e9ccd88e62414ff6aed9009bbdfedb26230a1a910c6c81191784c3
theorem b957:Impossible (0x804002000b00000000000000000000000000,0x200020200000c06a0040000000000000000000000000):=k 9 7 11 0x59bcdc6ac7bcc0265976765848a8ac3b256f7bbbbed92286b4c8c36f7453e66eb44e14808b6f74537666b57264f0b71ecdd9aa7b9dacda1dcdd9e363bddef25973324e33c9bccba43314c7938a665aed020f1ef32049140326bb647a3
theorem b958:Impossible (0x2000400a000b00000000000000000000000000,0x8000c06a0040000000000000000000000000):=k 9 6 12 0x4b569e6a5329a64d3275e17be87aeefab7913a10a65de889e592d8af8ca0b56304a9bb4b725329a278619324913519649214566496e0514783
theorem b959:Impossible (0x400a000b00000000000000000000000000,0x208000c06a0040000000000000000000000000):=k 9 6 10 0x4b78be10a6997222663347635ea2992da591dce94c9965598379aadef9a386ecfb23cb3e47804d9764c9da647a379b8c76694c12a58f232fbb4d894ec6df128ac2264b70743
theorem b960:Impossible (0x4102000b00000000000000000000000000,0x8000c86a0040000000000000000000000000):=k 9 6 9 0xaba155eb4a64d76649856bb99a5b8458cccb04f1c121422c199faa61eb8a7eaf432ef5b99004ec6e978a7859a74b
theorem b961:Impossible (0x6002000b00000000000000000000000000,0x8001c86a0040000000000000000000000000):=k 9 7 11 0x65b4e1f80f34cf019bc079930d3c14e61958645996bb709a7c367854ac7a64baa5ac09d876ab3d1858dee013d553e579f89d950cc98a6f2a5552444445ac0b92459aa44b5e337af33828f23
theorem b962:Impossible (0x10004002000b00000000000000000000000000,0x8021c86a0040000000000000000000000000):=k 9 6 12 0x243243466d0edb619c201b756092e444e87c4d1556e9799a181321ac3327692ab0c1154b72b49509c8be72d2a4e4b91ea5493377a92936ac96ade05e0226c1aa9714deb
theorem b963:Impossible (0x200004002000b00000000000000000000000000,0x108021c86a0040000000000000000000000000):=k 9 7 11 0x7adcca535214d13993b4c8c1ea707971354fa4536eb7935cf33568a3c261375805de9b2dc0644a5950e26d8d02609e165ad775baf1ed9320278cd25552e6425a44d294361b29a54a465952c3b56cb57b11c9e4d45432763
theorem b964:Impossible (0x4000004002000b00000000000000000000000000,0x2108021c86a0040000000000000000000000000):=k 9 6 9 0x1ab52681336e65daa424d10f584a582d1f5b48bab305c111b9817451067e93d513bad86bd19613aa977a33f7385e3319a64a1a29138696c3
theorem b965:Impossible (0x4002000b00000000000000000000000000,0x42108021c86a0040000000000000000000000000):=k 9 6 10 0x6cb64c9d4c86d13d4d97b922f0c94a51e8c8478404f73a4c3dc81108fb542d229f1e29e3e07c9426170e378a1966b4d2d5990ad1e193a1f13
theorem b966:Impossible (0x403000b00000000000000000000000000,0x40c06a0040000000000000000000000000):=k 9 7 11 0x199acc0cac8968a9d4c69344b99cd48bc5ce55af30c8b7305537ae76b3532ebcc48964311a4d222389ed4830c569946486e3bade6c82bfc63e7a8166d7e9be15e444761d6d6ab3cca04243badcb
theorem b967:Impossible (0x1000402000b00004000000000000000000000,0x40c16a0040000000000000000000000000):=k 9 5 6 0x62913f255b58648b46495223c0f1dab8aae59d6763
theorem b968:Impossible (0x1000402000b00400000000000000000000000,0x40c16a0040004000000000000000000000):=k 9 5 8 0x253670ccdfa06a8bacd832d14ab05a44d16319ade68d6e3
theorem b969:Impossible (0x1000402000b00000000000000000000000000,0x40c16a0040404000000000000000000000):=k 9 6 13 0x5aae03729ceb560c1119335b16cc48d44816d9a9349b344465c16a9cae5e6560c15552d9e244b118389ace1702db5b3c4fe6c764d166adb883a370c9a28812d4b
theorem b970:Impossible (0x1402000b00000000000000000000000000,0x10040c16a0040000000000000000000000000):=k 9 7 13 0x2d305f19b5a3128a5580a998d0a64cb3cd2e4cb245c4ba19a5c947e6cf1232433c15331ba2c9d29161b5d3ccf2bc133fad66d9194586301161432d86f282d51cd7f932baf172b6bd4f8f0b
theorem b971:Impossible (0x40000402000b00000000040000000000000000,0x10050c16a0040000000000000000000000000):=k 9 5 8 0x36656c10e8ab25360bc0a08bf5e8f2b5cd9ef690f41aef71accb
theorem b972:Impossible (0x40000402000b01000000000000000000000000,0x10050c16a0040000000040000000000000000):=k 9 5 6 0x85721ce223f182608fc465c289d49cb2b
theorem b973:Impossible (0x40000402000b00000000000000000000000000,0x10050c16a0041000000040000000000000000):=k 9 7 11 0x40d35f1e538c3c17c68d26b9c860b0d0d9bac68cb74903213a4d13e538c173dd760b2e7c1a2e0051198e6bc4c53f3f95e7f95a7f9b670b4582cf0e9e160b03c488e3249f33f6869a2c53f7a1189c1c6dcd4b
theorem b974:Impossible (0x200402000b01000000000000000000000000,0x410050c16a0040000000000000000000000000):=k 9 6 9 0x54a9dd439ab26f41aa7d1e2e453dd6e9422a6eac9f2d53721261aed538b1529463a55e625806b
theorem b975:Impossible (0x200402000b00000000000000000000000000,0x410050c16a0041000000000000000000000000):=k 9 6 10 0x196ce1b496a8b1c53e5638d6168b57ba81263d811bcde27aace0db9a9f0f2c364db9d2f1413ead6e02192d50c28623450eeac30e14453e5c2e6b
theorem b976:Impossible (0x602000b00000000000000000000000000,0x412050c16a0040000000000000000000000000):=k 9 5 8 0x72208f0b63002632a9af1126e6131d58a5eab979ce6893915769cac8b
theorem b977:Impossible (0x8000402000b00000000000000000000000000,0x412052c16a0040000000000000000000000000):=k 9 7 12 0x2ede3d28471aa513c53173e21ce064b52985a96e931a351cf3243878dd244cad95d52843cce8cabc045ba4d2d95390da7451ce174d17ccd52c3c60b0b195a6dd0559cd0a59252279538a6138e6b
theorem b978:Impossible (0x402000b00000000000000000000000000,0x492052c16a0040000000000000000000000000):=k 9 5 10 0xc709b329c222d4b09e3e3f9f64d3c7b93e003705760a213c3ad0a157b421c73
theorem b979:Impossible (0x2006000b00800000000000000000000000,0x44c06a0040000000000000000000000000):=k 9 4 8 0x133242443c44d9e29ccbc9a41eb6a
theorem b980:Impossible (0x2006000b00000000000000000000000000,0x44c06a0040800000000000000000000000):=k 9 6 12 0x2d44be8326b2cedf75b4b68936216d71ece595fb348b35448f4fbcc8c60b4d488cbf672cc66ab72699664d5fca96b1e9b13eb51eabde49fadeba25e864c87a9055065eaa9c324595fd743
theorem b981:Impossible (0x10006000b00000000000000000000000000,0x64c06a0040000000000000000000000000):=k 9 5 11 0x63e07ba4d53d3377b05da430e7ab77ad6c432f548989f5aedbbd76b0daba56123
theorem b982:Impossible (0x1006000b00000000000000000000000000,0x164c06a0040000000000000000000000000):=k 9 5 8 0xdb5c355aba52f19256ae8a9b658ed91aeebcb05b857583
theorem b983:Impossible (0x6000b00000000000000000000000000,0x174c06a0040000000000000000000000000):=k 9 7 12 0x35249fad570fa9f2ec9ab23c6aab587a66299812ccb5521ea910b30185a24e030a4f5d684bd5306ac4f54c3d3055b992d64335527511d6707237ac69cbc5e71ab2c2761afd7891af123359e5f0b3c5f8b21e38fd66923c8dc703
theorem b984:Impossible (0x400002000b00040000000000000000000000,0x44c46a0040000000000000000000000000):=k 9 6 9 0x1297a392c8840c4e0d31808b55b85c06ac3324f1383733cf138086160a1c819ae022c6b
theorem b985:Impossible (0x400002000b04000000000000000000000000,0x44c46a0040040000000000000000000000):=k 9 5 7 0x172b47a626a8886be59bc8bef85b0f5953452aef04e699c2f95cf0339a2422dab
theorem b986:Impossible (0x400002000b00000000000000000000000000,0x44c46a0044040000000000000000000000):=k 9 6 11 0xe9abd89c2bbb35e390cb2e3cd619c2548b08b6ac568d0b994d74b562b4886badb2b42ba8b1cd7838cea6c6f490ab03831344c4dfa83f07a9aca9a6d2e623
theorem b987:Impossible (0x12000b04000000000000000000000000,0x4044c46a0040000000000000000000000000):=k 9 5 7 0xad94b5fc372024d335864b9a2b85e42e306d5d96ca0ad5c33
theorem b988:Impossible (0x10002000b04000000000000000000000000,0x4044d46a0040000000000000000000000000):=k 9 6 9 0x39b6c726ada5a34cded96aecb95100ad3c9d8348d2d7f9dacc9bcdda1b0158290f37ab526ed5bd3
theorem b989:Impossible (0x2000b04000000000000000000000000,0x4144d46a0040000000000000000000000000):=k 9 7 12 0x997721cdf232ee4a513f95970307c9ebddbe4bdf022c5006d8f10322c23260b0739a45e086635b64c88f6e0b355c693458e3c6bdf53840b03f2f7387c06cf8326f4b1ae41619937800b85e0dab
theorem b990:Impossible (0x400000002000b00400000000000000000000000,0x4044c46a0044000000000000000000000000):=k 9 6 9 0x9593ed4dfc7842947d512723b245a36cb97b281b5b56aaaa65ba253a0d53c9654d96bde8895291b8c6b
theorem b991:Impossible (0x4000002000b00400000000000000000000000,0x4004044c46a0044000000000000000000000000):=k 9 6 10 0xce96a7460ba7813595754cdf7991a2a8c3e029635e2bd3176b9bf1444df23e1f2c81ca82a521278baae332b1b640bc345956d6348a55cae32af0d9c99e8dab
theorem b992:Impossible (0x2000b00400000000000000000000000,0x4044044c46a0044000000000000000000000000):=k 9 5 9 0x45c4b8d3c17468ae4ca9a2f0e06c0db1ba6c38dab35b1250c92962b44bb8c6b
theorem b993:Impossible (0x2000b00040000000000000000000000,0x4044c46a0044400000000000000000000000):=k 9 6 10 0x1dba71a09d890d9d1452e04735f0e16f902c1f0ac6d5b29b3cf658a7a70b81631af7389320dfb99a6af52d5c3c2e26cf7aa0df14d15c40d12e112f5b1745b23d17864e188ecb
theorem b994:Impossible (0x2000b00000000000000000000000000,0x4044c46a0044440000000000000000000000):=k 9 5 9 0x3ad4bdc02a3452acc492d597c899ee7cf0a70d0c2d1606d580da5f281b5173
theorem b995:Impossible (0x8808002000300000080000000000000000000,0x806a0840000000000000000000000000):=k 9 5 7 0x32dc1244b60aef763d7613345aa422dd59619817f58e67b79996df1a33
theorem b996:Impossible (0x8800002000300000080000000000000000000,0x80806a0840000000000000000000000000):=k 9 6 15 0x1b6cbe03dbc5044cf52245c72639a458ac521f38222c29794667b558650423b5720d32496d522331ad2685096994108d969168a1c6a233e1aa68fce41072f20c8d4987a3
theorem b997:Impossible (0x8800002000300000008000000000000000000,0x806a0840000080000000000000000000):=k 9 7 13 0x1143965d39a5b519b73da411d6340a3704587580d52624f5e65c5834f9312c15ed94e84b99eccf9bad43da8d1d693f582c6863450e624b87799198a412e2cd469a054891d41703a492d2e677828cf6b
theorem b998:Impossible (0x8800002000300080000800000000000000000,0x806a0840000088000000000000000000):=k 9 6 10 0x3aaae8f81d02e8dd1fa891938b1a40cd3895264ccd2dccd6e6dbe1b187eb35a2d6e7b4234dba106976e4facac893c57075ed233
theorem b999:Impossible (0x8800002000300080000000000000000000000,0x806a0840000088800000000000000000):=k 9 7 12 0x129edce78a2349f648bd44675da6b73da78a942411a5c182d26d8ce6c349257c9040fed877cd26e97ada2463e93d9df1268914924ce6e349a5788165e4bf68b9cf55861cfd4aa49e92ffa9326faa5c6e78a5c8191113
theorem b1000:Impossible (0x8800002000300000c00000000000000000000,0x806a0840080088000000000000000000):=k 9 7 14 0xa4ea92e2268ccbd5c6d475f4df08875d260649bee8a6cf863fb69abc12b1b4cdae5910ef35b27d1e24d92444e386855fb69b21485c3a45b638685a34b9a3826ca25c7a50c8c7ae089a4d1fb3
theorem b1001:Impossible (0x8800002000300000800000000000000000000,0x806a0840080488000000000000000000):=k 9 7 11 0xcb514585475829d0a858779cd43dd293267ead5f12779719855e8d6aea4cf689f24c590365a558abcf57d4ab7182870af4aec02e84a76de2cc859a33bcb70ef90ea75d1ba5639121de2cc8b
theorem b1002:Impossible (0x8800002000300000000000000000000000000,0x806a0840080888000000000000000000):=k 9 7 10 0x25235c5bc2d2e38cb6b11064b506d6bb6c8ddc14584cc1519d25c0b0476a3455a65cc2665b438dcd969165b519e733e79995225173b4cf34d1145b8c10e60b8b077a157764ac0970c6959a13
theorem b1003:Impossible (0x208000802800300000000000000000000000000,0x8000806a0840000000000000000000000000):=k 9 4 7 0x26f1610b6d1e146141061360b
theorem b1004:Impossible (0x8000802800300000000000000000000000000,0x2008000806a0840000000000000000000000000):=k 9 7 12 0x3dbc584c592f3d285962820e16178b85c268b05c2a0e6b452bfe9296913610b6bfbe68be43a91c5b2a5795863e1309a45e0b55c258418d65b7d406dd492934638c26f9582a63911a9b4d525375552f6bb41fac17e3
theorem b1005:Impossible (0x8008802000300000000000000000000000000,0x800080ea0840000000000000000000000000):=k 9 4 6 0x226ea6a92c385a2419a5c201a413b3
theorem b1006:Impossible (0x8000802000300200000800000000000000000,0x808080ea0840000000000000000000000000):=k 9 5 10 0x3488742a5a0b2c6e8b3d8e7cb00b1c67355da62507acb6df3
theorem b1007:Impossible (0x8000802000300002000800000000000000000,0x808080ea0840200000000000000000000000):=k 9 5 11 0x3551b9930377d59a7a92e7a7852278cd25c348b026a968cc6bba
theorem b1008:Impossible (0x8000822000300000000800000000000000000,0x808080ea0840202000000000000000000000):=k 9 3 5 0x35caccf8dd85b66b
theorem b1009:Impossible (0x200008000802000300000000800000000000000000,0x8080a0ea0840202000000000000000000000):=k 9 3 5 0x1a4c697e5d19adf3
theorem b1010:Impossible (0x8000802000300000000800000000000000000,0x2000008080a0ea0840202000000000000000000000):=k 9 7 12 0x21768722dd8651a74bd103986d7252c171bf9bcc51a5c9ac665b6bf7aa67a268d1ddc53127fb7d448c963fd4daecce2c8a653b75b1485b95d0f4719626d1d22d12c368d6d7adaeb3da38a70b378d4287307a8b3d1d7ef8b
theorem b1011:Impossible (0x88000802000300000000000000000000000000,0x808080ea0840000000800000000000000000):=k 9 5 8 0x12e260f6a38056a20c29a2b8beef4eb60fe67a37ced4d8763695d905e6584168f2b
theorem b1012:Impossible (0x8008000802000300000000000000000000000000,0x80808080ea0840000000800000000000000000):=k 9 6 11 0x179d3ad088e971872937c9da44c384fbc50e38d3fb333ced82f1491acf6c16d78ae10614c160adff83b41132b
theorem b1013:Impossible (0x8000802000300000000000000000000000000,0x8080808080ea0840000000800000000000000000):=k 9 6 11 0xb1ad41a1ed63dd60b841af6a321b588c3d1a2d6a02f31a95fb3dba5d15c416b4d8e8a1c719decf18d6a6a374fcccc6e93380dba922a6aee3430fd9a6df6f95e33
theorem b1014:Impossible (0x8000102800300000000000000000000000000,0x8008806a0840000000000000000000000000):=k 9 6 8 0x65b6b23a692c105312e29ea70ea4bad49d654d544f326a4eb854ff2c0a4eeb0b1c990efbad4a5ea149fae0c8b
theorem b1015:Impossible (0x208000002800300000000000000000000000000,0x8009806a0840000000000000000000000000):=k 9 6 10 0x52b3188eb80a9a910f752afa5d2a97e489d7693366774e5c92ac1f279254c4b6afb3451c55b3ca6984c61957d9ee2520949e394917caceb
theorem b1016:Impossible (0x80008000002800300000000000000000000000000,0x2008009806a0840000000000000000000000000):=k 9 6 9 0x22d1a3d16d10cdf56ce8119f0f5705d153655264924bd363c2b841a6441d2ebc5b19d68be0369930133d563fe66bfcdd7f9b188c36e02a61b5820166022dab
theorem b1017:Impossible (0x18000002800300000000000000000000000000,0x802008009806a0840000000000000000000000000):=k 9 7 14 0x22f93d73235ecb6b498d5b33e4b5ec4e489d98d7d938a1504b15a498a613966412a6f8cd4b32937784fe92a6d5913d324b93261d7ea034aae90357c149b2cd32c9e2cfd48b6516ea441a33
theorem b1018:Impossible (0x4008000002800300000000000000000000000000,0x802108009806a0840000000000000000000000000):=k 9 7 11 0x6a5c855d4973dc2a625180cd41a16eb2188d913ee8a4deb348915366f9430a824c3ece1fc848a88375fc953baf9265636ad158665cfab44c34162c37aa82c15729bab195bad8411cceb
theorem b1019:Impossible (0x8000002800300000000000000000000000000,0x842108009806a0840000000000000000000000000):=k 9 7 14 0x5695149ab0a557399b2d71a0d8e67594dec9d653449abbad969edd22a76b68ac33a9568b95b56d36cf2308d441c34daa459a24d5953f98cd40d35c9f153116ab74511d96b942dd5eb1a3ac3089ab456a153525bee6b
theorem b1020:Impossible (0x8000022000308000000000000000000000000,0x800880ea0840000000000000000000000000):=k 9 4 7 0x1138a77b94d6eb631aba
theorem b1021:Impossible (0x8000022000300000000000000000000000000,0x800880ea0848000000000000000000000000):=k 9 7 11 0x1db6181b468899add1a0cca0f65aa1cd6e8d46d35db9d14a469c6a8b31a29a4ab9308b468913b5218ecd96c31064aa34aac66342c9325c9322ab1fab92eb29ad7b90e9064913d1835ea546ef3f39a9732ad1a13
theorem b1022:Impossible (0x28000002008300000000000000000000000000,0x8008a0ea0840000000000000000000000000):=k 9 5 9 0x328d31c5327d8bae38d3b315bb5e2972e98e1b70517a3
theorem b1023:Impossible (0x2800000a000300000000000000000000000000,0x8008a0ea8840000000000000000000000000):=k 9 5 9 0x1db58f8a6374ddeb220d2a61426516e98a62b4569d5d30fd469a9c94590d566a3
theorem b1024:Impossible (0x28080002000300000000000000000000000000,0x8008a8ea8840000000000000000000000000):=k 9 4 7 0x429ae56337486db0b461a2d82d58a3
theorem b1025:Impossible (0x28000002000300000000000000000000000000,0x8808a8ea8840000000000000000000000000):=k 9 7 12 0x1d3ec74a8e0ab3a3d96aa36194d55b04221d6934985461bcd26153463545fab2e83abbd853d5ebd746e9afdd93f5d1eb5fb26747b2aad3ac68924cd1a8f72358ceb3234eb5db20ea0b4714f2b
theorem b1026:Impossible (0x8008002000320000000000000000000000000,0x208008a0ea0840000000000000000000000000):=k 9 5 9 0x361c0361c656cb61447848c31828913bd3f0c7f5b0ecf928dc8b46cb4e906a3
theorem b1027:Impossible (0x8000002000320000000000000000000000000,0x208088a0ea0840000000000000000000000000):=k 9 6 12 0xacb13691740d1d18e172b75756af83d0d76519a344e81acada6ed745d6726d9e0268f6b2a29b4ddbd15ea16c1d7a32ba1827465bc2a69d7a06b2b75c16437e96a3
theorem b1028:Impossible (0x808008002000300000000000000000000000000,0x208008a0ea0860000000000000000000000000):=k 9 5 7 0xe9701351ba0cf6d1369a95da6e8d951ba0dc30c96161ab3
theorem b1029:Impossible (0x808000002000300000000000000000000000000,0x208088a0ea0860000000000000000000000000):=k 9 6 10 0x74a8d5269d46e953b0e95d94bc3b57ad546bd5663909317d1d170aa7a28a42e8f2b74a9e156e8345168374233dac96b53c6d14d22460d75941b4d5a13
theorem b1030:Impossible (0x20008000002000300000000000000000000000000,0x8208008a0ea0860000000000000000000000000):=k 9 7 12 0x43b7b4d1bf06b82e1d663503568484c29f9c2f5a19290ff0a49c6528d72d45351835a1369a87718485b0f12d4ab7c70debd6421dc2374a0d7eb74379adb2f728cf6b65a5351835d65ab427950a1d8237c242e8b
theorem b1031:Impossible (0x8000002000300000000000000000000000000,0x208208008a0ea0860000000000000000000000000):=k 9 7 14 0xf512f574d93f5267eba0a9d964a65846bde848950bd0a4fd6c9ea4cfd48bf52a6e4d968911e35ce448ea72a4dc9d36886b4662b5e9094bb92768d785d6512c5d0b638ad69a35a1314b5fa5b5ab3
theorem b1032:Impossible (0x800002800302000000000000000000000000,0x80000806a0840000000000000000000000000):=k 9 6 10 0x840b88d05da1d635c9823d79cc941739b28851e97a3698eca5bcc7a427182acf520c55e182526a0d26ab37af89d67fbbacd34e717394a6c3
theorem b1033:Impossible (0x102800302000000000000000000000000,0x88000806a0840000000000000000000000000):=k 9 3 5 0x6e75321d903d2
theorem b1034:Impossible (0x200000002800302000000000000000000000000,0x88001806a0840000000000000000000000000):=k 9 5 7 0x3f3c4d7fe4eb25727ac8e076bd5642a0d288588de3f08fb5420f4b
theorem b1035:Impossible (0x2800306000000000000000000000000,0x2088001806a0840000000000000000000000000):=k 9 5 9 0x3aee753141e0338be1f244f6be06b91229a75e342c26cb1ced78334b
theorem b1036:Impossible (0x2800302000000000000000000000000,0x2088001806a0844000000000000000000000000):=k 9 7 12 0xa3448a8a4e5d280eb01eb42657ae3e869213d361bab910a47a74b657a66e43555eb06704fb3a485c77a66e24748cf1d8fe6c1228047bdd58f43e48cda630d0b5562503af5ce6c2063b7831d469683
theorem b1037:Impossible (0x802000302800000000000000000000000,0x8000080ea0840000000000000000000000000):=k 9 5 7 0x68d8a3d06d46172798d1146a4aeb8b550dbbc4e602e7a3
theorem b1038:Impossible (0x802000302000000800000000000000000,0x8000080ea0840800000000000000000000000):=k 9 7 13 0x6a6f2c4438d48da9d28068ea339c4e3d5d780b9c8d217de783455d1fa74989f72ebc5a0619cd5546608969cf18a71697d034be0739acd2a4106b74bf10d345f1050d68241dedf0b81ce4b
theorem b1039:Impossible (0x8802000302000000000000000000000000,0x8000080ea0840800000800000000000000000):=k 9 2 3 0x1ae530
theorem b1040:Impossible (0x800802000302000000000000000000000000,0x8008080ea0840800000800000000000000000):=k 9 5 9 0x266bd39ef85fd41f1224c834cb263758a7bf36a0dc68dcc876716c3
theorem b1041:Impossible (0x802000302000000000000000000000000,0x8808080ea0840800000800000000000000000):=k 9 6 11 0x2ab1f8fa66e748d5d9fb319c674fc57c406775b37bb3691327b2122ffa0c299adda74ed7b3cae2998d01a5ff4185774ee78b61fa47ffec63851c5f38b465743
theorem b1042:Impossible (0x80000a000302000000000000000000000000,0x8000880ea0840000000000000000000000000):=k 9 4 4 0xf525bc4d16a0c46c51d253
theorem b1043:Impossible (0x800002000302080000000000000000000000,0x8000888ea0840000000000000000000000000):=k 9 6 12 0x2a65bdf0390b350870bf64ce329c75a3cdd6ed31cd84e20df6b1d2f724e090d9a33f58af4a336e7e9853ac48c422fd2c7a2149df148429d1e93be0d046234c86b853
theorem b1044:Impossible (0x800002000302000008000000000000000000,0x8000888ea0840080000000000000000000000):=k 9 6 9 0x1191aea34186cb392d6e724b597f4af6e7d9e73d7889768b4e90623496f13d6e365f5e0a4fc84c4a196c3
theorem b1045:Impossible (0x800002000302000c00000000000000000000,0x8000888ea0840080008000000000000000000):=k 9 5 7 0x6e66fdcc96453b5c3de74fd415eb9dae10bda6e925deaf7f168d273b5599b3
theorem b1046:Impossible (0x800002000302000800000000000000000000,0x8000888ea0840080408000000000000000000):=k 9 6 11 0xa378e0c3a11a7554e72caccce9126c428adb9dcd12e74753a3af24e5dae8dcf17d1a4df6b8e8b04bd7aed34ac9fb9c99a3cc39d2c51d5a8f3866cd19d288d4ac49669d6393670c8b
theorem b1047:Impossible (0x800002000302000000000000000000000000,0x8000888ea0840080808000000000000000000):=k 9 4 6 0x328d75608d3c96cf00b92d51a5e716b
theorem b1048:Impossible (0xa000302000000000000000000000000,0x8800880ea0840000000000000000000000000):=k 9 6 9 0x3950886a1633c9af5a34a96fac5713a1a130e1738ac8bf950aebc004cd69adc18254c1b9627159d0316b
theorem b1049:Impossible (0x8002000302000000000000000000000000,0x8800888ea0840000000000000000000000000):=k 9 7 11 0xfc829aa0c94cf954ce8b2becb106272b14a1cc634c9559a664ae9126c7a46fa35aed745ce65b347420a844e940898a5668cf19b2d8a10542255a435eb464a94cc9588cc098ed9a4a38a66c3
theorem b1050:Impossible (0x80000002000302800000000000000000000000,0x8808888ea0840000000000000000000000000):=k 9 6 10 0x84a71493b5eb6390d61ea0ce27758ad3a7af1c24cb49d9c1154181c33fcb18eb4dccb7d2e29a3
theorem b1051:Impossible (0x2000302800000000000000000000000,0x88808888ea0840000000000000000000000000):=k 9 7 11 0x3e6d65471455acdc79238ed435c5d2bd689051874dd81c35b252cf468996e23609bac52324bc6fb45683209dd7b956f237c196c384810cbe6e97c26ca0c46716ecf728dc6b34bed11fa519bd68f4b
theorem b1052:Impossible (0x80002000302000000000000000000000000,0x8808888ea0840800000000000000000000000):=k 9 6 10 0x16ba1e6cb1f698f268314f4e814634e1e2d950eace3267e9313c5ee559dae13462676ab1ebc670936f35c38ba64b3d4825f939cd725eba1977642372eeb10a9ca4c7c09688d46c3
theorem b1053:Impossible (0x2000302000000000000000000000000,0x8888888ea0840800000000000000000000000):=k 9 6 8 0x26ddce3374ba469df27945c2a8c53c78d29640d7c49728fe2f4714df6b9e524bbd0091693f59bd8727474588d3aa2743
theorem b1054:Impossible (0xa010300000020000000000000000000,0x80000806a0842000000000000000000000000):=k 9 6 9 0x3141bc06a8b29b25d661be0ca69004a94594d2ad4f9cf0a3cab07659a50f72ef429d21ad199a4095cace1e8b9252c74f42e055833
theorem b1055:Impossible (0x100a000300000020000000000000000000,0x80000806b0842000000000000000000000000):=k 9 6 11 0xc5d5a523ca9496a2bd4977a28abac460c5e47ad20525186d02573c156ac5763840b954506da3b97d2c22e783
theorem b1056:Impossible (0x10000000a000300000020000000000000000000,0x80010806b0842000000000000000000000000):=k 9 6 11 0x106950b97782f7b9759b8a54d0b46703533e32a85e8bc3261482e675ca6b804a2922a0661b5c94fe9e0544215f29d250b58ed5e11649aabac47622b
theorem b1057:Impossible (0xa000300000020000000000000000000,0x1080010806b0842000000000000000000000000):=k 9 7 12 0x1ad239de0962124b9d54568b50b848ec48ae19ede2720d1df393a466537072b295311d88ad950bd41843edab413c5694f95ef34f17e0d317d1011d941c9ae50b848334b5c9d030878ccab
theorem b1058:Impossible (0x81002000300000020000000000000000000,0x80000886a0842000000000000000000000000):=k 9 5 9 0x12966f156739a4dd9b832cba64828ad86593e20e1365c8b086b6ca835ab5a12eb
theorem b1059:Impossible (0x480002000300000020000000000000000000,0x80010886a0842000000000000000000000000):=k 9 6 13 0x17b4c805f88922087b9dc917f1a66ebdc8d739060d3b3248821a05ad3367ba29a35b4d2a20d4623494a98d1f369af78310b730454d87590587b913d8d0053
theorem b1060:Impossible (0x80002010300000020000000000000000000,0x84010886a0842000000000000000000000000):=k 9 5 8 0x1591efaa83acd564a14c4692c5684eb35c40a3d4d9330a685080332532e53419a1456c3
theorem b1061:Impossible (0x80002000300000020000000000000000000,0x84010886b0842000000000000000000000000):=k 9 7 11 0x251a20144506e8c661f3dc83178308684f728dd9914a3486c32520536b2547ad09867cc674af4cc69be720cdf861b436d96c4d3697335b82e8a9b0d40f40702dea2288403509bb3f115933
theorem b1062:Impossible (0x80020003000008a0000000000000000000,0x80800886a0842000000000000000000000000):=k 9 5 8 0x8a1b548a9b7072a46ce045c2519dab869bb4f0bf4d736823
theorem b1063:Impossible (0x8002000300002820000000000000000000,0x80800886a0842000080000000000000000000):=k 9 5 9 0x196c1765b044567b1ddcc6cbd6cb70f7da433e6d92a11673
theorem b1064:Impossible (0x8002000300000820000000000000000000,0x80800886a0842002080000000000000000000):=k 9 7 15 0xa4d3081f3152f71b7c11d882741a6b71a6b31cae92b39b44d56e75cb1a4df2caf78b7497a4d2a796897bcf823f66cb6137bb01a2ba89ec29da401a57b44c2d2bde932773b4bf7f371985bd77c0da55f0918459cf1648f9ad3
theorem b1065:Impossible (0x8002000300000020080000000000000000,0x80800886a0842000800000000000000000000):=k 9 5 8 0x3dab7bed61aece096311a24578245a89afd2d5d4212eb69b5dd4e83
theorem b1066:Impossible (0x8002000300000020000000000000000000,0x80800886a0842000800080000000000000000):=k 9 7 10 0x4523cb1029c95a949d9b381325025170b436b534544b53826b5a2b514657b2bee6d82767ba5bc14659ee9099248f2c7dbdcd4667b34cdfb9aab1a2a0fb6a137da5fd69a5fb6967b450268351e73
theorem b1067:Impossible (0x1002800300000020000000000000000000,0x80880886a0842000000000000000000000000):=k 9 6 11 0x1cbab826fecd8c92359250604cd215e6f2cd8c9235f731495e02e8a14d6967b45e3dea841329b67892eca00997a4ce6990184cd88c3
theorem b1068:Impossible (0x400002800300000020000000000000000000,0x80890886a0842000000000000000000000000):=k 9 6 9 0x46d23e7725218f0c68d92a0d604cd254b4d91e58d00536cd07601169f2f2e16534b37ea57a0266c40486c3
theorem b1069:Impossible (0x6800300000020000000000000000000,0x84890886a0842000000000000000000000000):=k 9 6 11 0x1bc934a979071a9208635f2da7c6bb753e2864390f5ea997c2c5f1233ac469248f23855184047af69f1997c3
theorem b1070:Impossible (0x2800300000020000000000000000000,0x848908c6a0842000000000000000000000000):=k 9 6 11 0x1b93a54b678ee48e60dd18cc6c837c46a46aaeccebb5c6655a8d1a6a51bda599f0ca84a97e02cd8ccf29b82386c6639351bc30668a8aa08f4106ecf075933
theorem b1071:Impossible (0x800002008300000020000000000000000000,0x8088088ea0842000000000000000000000000):=k 9 6 11 0x54bc9048469332495490980c82667f4505aa7995e373d566091ad128af54eb55e188d12ca234a22d87db6a93c22ce76910e21275e5a8d3ab1853
theorem b1072:Impossible (0x200002008300000020000000000000000000,0x8888088ea0842000000000000000000000000):=k 9 5 9 0x10bd11e4502f9cff6ee4894329ecb733db4ce28d870b602994d4619fc299961c13
theorem b1073:Impossible (0x202008300000020000000000000000000,0x8a88088ea0842000000000000000000000000):=k 9 5 7 0x45c671f1494f9eea87fb5568604c36f04591c13
theorem b1074:Impossible (0x2008300000020000000000000000000,0x8a88288ea0842000000000000000000000000):=k 9 6 11 0x1f3429dc826644f9104026ea836cf6edd165999e450a604f486d8bda949f65dbea5e98d5d06d027c361ea6439114a8d5c13e2d36b2dba6aceb53e709ac2eb40cb5d9c5743
theorem b1075:Impossible (0x800002000300000820000000000000000000,0x8088088ea8842000000000000000000000000):=k 9 7 12 0x8df53265cd4c97127af5289529a7acb851bd52a5255351a6b641d68b54066237864cd4692a852724f49de4cdb9e2f938b014dd7829d288bb532482e6a68ff45e29735a25bd789905c3ae1660f0ca15e48f8623
theorem b1076:Impossible (0x800002000300000020000000000000000000,0x8088088ea8842000800000000000000000000):=k 9 5 8 0x1e27a35ad4e1234a385b596a19ee09c2d47aacb51e8cf604d16c92ce8911853
theorem b1077:Impossible (0x2000300000020000000000000000000,0x8888088ea8842000000000000000000000000):=k 9 6 9 0x56a8f5b21a9c5332ec8bf814d6af8b2bec12cf564aff14e15466592dd0d787ac36832d58ecb64fe32cbb38ad328028692e675ca61546992e31c28d4dabb58a1263a0bae4b57f1bd743
theorem b1078:Impossible (0x402802000300000000080000000000000000,0x80000806a0842000020000000000000000000):=k 9 5 8 0x4a5f699d0410138aef368968c9d2c5512d208af23
theorem b1079:Impossible (0x400802000300000000080000000000000000,0x80020806a0842000020000000000000000000):=k 9 7 14 0xd5b09525cb2b14d99a653be7148f505aa44f56c6cb5e8c88525b4d41f8e728b478e43260a81ab1dbdc6bcc9fcfc5d6290ee1485c25f34944633561058a50735b655324a560c9d26494a2bc8daae86b
theorem b1080:Impossible (0x400002800300000000080000000000000000,0x80008806a0842000020000000000000000000):=k 9 6 12 0x62d52337325f9c56917e104f5396a827af190d4e25209d9d8ff2ca272af73a4a5cd6f3409a435f2d65a809a644725c68594dd2eebdcee68685a4c3
theorem b1081:Impossible (0x400002008300000000080000000000000000,0x8000880ea0842000020000000000000000000):=k 9 6 13 0x39746e746976cdcedce8d26c3a2e5a278cc66a09cb0e8a99e2d82252ba63ad63229434b8b99bc5a01ee1876fc58cd0a80d3
theorem b1082:Impossible (0x408002000300000000080000000000000000,0x8000880ea8842000020000000000000000000):=k 9 6 10 0x3525a65168b75a19648992251d8924a41ad6d371bba5c200260a329992b8e27ab69985b0c36a3100d3
theorem b1083:Impossible (0x80400002000300000000080000000000000000,0x8008880ea8842000020000000000000000000):=k 9 5 8 0x276f1208263e66c30ba19b0c164441bd2d68b74299af2b
theorem b1084:Impossible (0x400002000300000000080000000000000000,0x88008880ea8842000020000000000000000000):=k 9 7 13 0x1d3479ed820daece2cd6a3346b586d3a06701ae3f93c5a3cbe2992e320f1a6e5ced441056fb73045fbdcc113ec76cd3d20966c3a48d146097751a14d01177499355a99d1a7325250a705d65eb5af4b
theorem b1085:Impossible (0xa010300000000080000000000000000,0x84000806a0842000020000000000000000000):=k 9 5 8 0x45a23098f0b65c09cae607b9a3d4f727b9918d23394833
theorem b1086:Impossible (0x802010300000000080000000000000000,0x84000886a0842000020000000000000000000):=k 9 4 5 0xb99ca3315a89767a22b39b25634333
theorem b1087:Impossible (0x8002010300000000080000000000000000,0x84008886a0842000020000000000000000000):=k 9 5 8 0x9b6ceca0dd6fd1a6d955ad06ab75797c23341ea8871df146833928cf46c3
theorem b1088:Impossible (0x2018300000000080000000000000000,0x84088886a0842000020000000000000000000):=k 9 5 10 0x5a5c8d5c1ea86884e962362a8944cacc06452d7c5c274f09a18d3
theorem b1089:Impossible (0x2010300000000080000000000000000,0x84088886a8842000020000000000000000000):=k 9 6 11 0xf6d678bd56a0668ed3a755d3c53caff25fda493ecf6a0966c3d540a374a01a197662ad66f15c264233cda80280cd6bd2c96098f096082120cd1ad6236cecb56f82d1e5743
theorem b1090:Impossible (0x8006000300000000080000000000000000,0x84000806b0842000020000000000000000000):=k 9 6 11 0xb3b6f8d97638d860a4455940a639ae76df0699b6a9c775b64162b89c00231d69b3c1463441acd02e3432f65a3
theorem b1091:Impossible (0x6008300000000080000000000000000,0x84080806b0842000020000000000000000000):=k 9 6 12 0x2b2343e2ac138a5d3564d63dd457c7b8de20da75aadb4d338bb9c522b6ac2ed3e71a7af17cf7543
theorem b1092:Impossible (0x6000300000000080000000000000000,0x84080806b8842000020000000000000000000):=k 9 7 13 0x84b53d685cee5d987e3325d0678a60a8345bfe29459ed0253398f4b99114dd9a16b81c2c1380a42dd684a50b5d0dd2e98a709d143caf72ecb283d2bd564eb91da69646d582ddec3881bb548e19f3
theorem b1093:Impossible (0x5002000300000000080000000000000000,0x84000846b0842000020000000000000000000):=k 9 6 10 0x18dd2425a50d5d4f9cc0b3b33f4911ea098f99a2e6b45c2c382dad46d8c46437c2e40985a7761a44ce6f9f60c9a52eb
theorem b1094:Impossible (0x1042000300000000080000000000000000,0x84040846b0842000020000000000000000000):=k 9 5 8 0x1c6b9eb9ab7567953fca9dc6b8ceb71a34e1967cb4da85d7255db8ca4cc868533e763
theorem b1095:Impossible (0x1002040300000000080000000000000000,0x84040c46b0842000020000000000000000000):=k 9 6 11 0x136c05c90d3e6e9bae2c688a82ea6a06bcfd7c591ae5514dfe340d2c9d530db35a2d9fe74fe04fe48b49834948d0084dbb1bd3
theorem b1096:Impossible (0x1002000300000000080000000000000000,0x84040c46f0842000020000000000000000000):=k 9 7 10 0x6cd9cc6b534dbb40ca0e6bac9f371ae36a9a29933da272efd51e9fe58baf3b2e93c5b7a6d426b942ce6b1ce6d8cf99d6d9d2e164748abce14b5df3aea9db1c6c073af7a505e188c95c796194258cc9b8ddae4b45e510d43cfbb8cb8f4eeb
theorem b1097:Impossible (0x4002000300100000080000000000000000,0x84010846b0842000020000000000000000000):=k 9 6 10 0xac90ddaa044e0813a7af87a4e9d2f7f082118361999338513d851a0c226034e9ebc66f3686d21253
theorem b1098:Impossible (0x42000300100000080000000000000000,0x84050846b0842000020000000000000000000):=k 9 6 9 0xb91a5ad7267484d9e1a6d42e8ac0f9a125359ba7a16114d4bd528cb1b93c66c36cfd3a1229d393f5e1933
theorem b1099:Impossible (0x2000300100000080000000000000000,0x84050c46b0842000020000000000000000000):=k 9 6 9 0x37379522a789838d341739c933868dcd6db7559a2e2f381bb7e250b71a4ca58e72346675b0d8084340ce8cb920328475b33
theorem b1100:Impossible (0x2000000002000300000000080000000000000000,0x84010846b0842100020000000000000000000):=k 9 6 8 0x63713237230d766d70ed2c369ebe498caa4ed6a34b834427a3355a46f0accce90b55a04ca30c2150be4d13082dae2b
theorem b1101:Impossible (0x2000300000000080000000000000000,0x20084010846b0842100020000000000000000000):=k 9 6 10 0x855bc8bc892d4e15d9b5e45cd573355c29170ab45cceb35b553467953a1b2a8b8b5a3335aec5bc896930c39afcf1e162bb1b33f522273842f1ca85c9aeeb
theorem b1102:Impossible (0x2000000002000300000c00000200000000000000,0x80000806a0842000020080000000000000000):=k 9 6 10 0x372b7f2516f134582e1a66b485babd70e3f421355c27a42323e7eb143c3225ec12d21643c9ba742c284f16436b
theorem b1103:Impossible (0x2000000002000300000c00000000000000000000,0x80000806a0842000020080200000000000000):=k 9 7 14 0xbcde54744c3477e4972aef1525944bb84b539670921b44bf6a05331fdcdc5086cdc6853d9913ddb5cc20f1e829ea85cf885f99664bb9ca12bbe28442aa72c2fddf374d084e891c36b6533de8f9a1513
theorem b1104:Impossible (0x2000000002000300080400000000000000000000,0x80000806a0842000820080000000000000000):=k 9 6 9 0x2d205d0908fb5d28544e7234e0ac62914c1687cd7eb145c6ee8b5a90535a6d82b190c534dfd62b8b9cc17ebc097ab5c110f6b
theorem b1105:Impossible (0x2000000002000308000400000000000000000000,0x80000806a0842080820080000000000000000):=k 9 6 11 0xeda45e79b4a9bd49661475524dfb4b5ca854cf321c79b09dacb777ce2e8be542da82e13c0088434d137547df3d5e8899f3
theorem b1106:Impossible (0x2000000002000300000408000000000000000000,0x80000806a084a080820080000000000000000):=k 9 6 9 0x6e40b9f136ade84cc7ab790d36bb082ded492d36a17207cb1a2b5fc1ea6b14c2678b5c13290f6b
theorem b1107:Impossible (0x2000000002000300000400000000000000000000,0x80000806a084a080828080000000000000000):=k 9 6 12 0x6daa3e21332639d6fb3d551ca54f44e1309b20268c97a3ba5b873f5f4c57c10a8996f745166b4b7f09b2d1a8e26cf35af1700a56b82f6b
theorem b1108:Impossible (0x2000000002000300100800000000000000000000,0x80000806a0842000420080000000000000000):=k 9 7 11 0x28d5bed345b5e662fca2cad743ac91e51a4cf36e7299d121395dae1c84d13a239b62f9a17ea2922257ead4fd3633e733666d12285331df6d0a51073d53617e2227fed0508993f73863b325fbbe6634c698d2bd363da643
theorem b1109:Impossible (0x2000000002000300180000000000000000000000,0x80000806a0842000c20080000000000000000):=k 9 5 9 0x1095266519b30c68a66b22396634299ad89a0cdbb8a489a57999a0e789170e26d0a763
theorem b1110:Impossible (0x2000000002000300100000000000000000000000,0x80000806a0842080c20080000000000000000):=k 9 6 10 0x2739df321ccc8733981345222d511f38ca1301a9504690e684455af6b459575be922647d9e79cb19f351a35ece84e26c2502d705b585374ed79e956951a45cf9d8f2b
theorem b1111:Impossible (0x2000000002010308000000000000000000000000,0x80000806a0842100420080000000000000000):=k 9 4 6 0x10994b33b3d518d318a688c14b
theorem b1112:Impossible (0x2000000002010300000000000000000000000000,0x80000806a084a100420080000000000000000):=k 9 7 11 0x4506f099192e770a3650ec3427192105c56b331d19cc09f2a8d2185369b14c35ad951b88d904cd4e8702e8ab7c1301aa4b5618685c28d10ba8d1a0d03133278ac86235d6ed11bd8d02aa3761a1663acf13288d1ac874ad7d2e8cd3c3b2f6b
theorem b1113:Impossible (0x2000000006000308000000000000000000000000,0x80000806b0842100420080000000000000000):=k 9 3 4 0x66d63f918
theorem b1114:Impossible (0x2000000006000300080000000000000000000000,0x80000806b084a100420080000000000000000):=k 9 5 7 0xe984c9ed38b8286590ed44691d86b4344278b1f420f59ad0b
theorem b1115:Impossible (0x2000000006000300000800000000000000000000,0x80000806b084a180420080000000000000000):=k 9 5 10 0xeb689b443f36a1d68864a7cc36a13ccadf0a0da992608528329a4575b4d2bc50bcb
theorem b1116:Impossible (0x2000000006000300000000000000000000000000,0x80000806b084a180c20080000000000000000):=k 9 6 9 0x2525aa539f3427a76954d941a9d6b74bd01725f242c9509c3544bdccf9e7361a995ae099a5690053
theorem b1117:Impossible (0x2000001002000300000000000000000000000000,0x80000846b0842100420080000000000000000):=k 9 7 13 0x6b450aa32ca831816bfdb8c5adaed24973e1bad8684ed2a0c3042e10a303e66350e0c12ecc52f571a47af3bac36a9353f531ca46885cb27cf070a609429f9674d1569b3b5a2f965fb543fcfab708b08c6859af112d168ab5a13b4c12d73985328f9db3
theorem b1118:Impossible (0x2000000002000300000000000000000000000000,0x80010846b0842100420080000000000000000):=k 9 6 12 0x39aa3ef0942d0b781304a3743c81f108d352bc5a9b0cd27dd0840298e692c14795bcd61ac79aaa6a922ed2470a663
theorem b1119:Impossible (0x800006000300000080000200000000000000,0x20080000806a0842000020080000000000000000):=k 9 4 7 0x2d257b38604691ee9e246784218614
theorem b1120:Impossible (0x800006000300000000000200000000000000,0x20080000806a08420000a0080000000000000000):=k 9 6 12 0x92808884cef2c814489aa10b5a24415f816829a4d53e4ae848e7552a0ce120ee92b54b9f53f4c36e8c4846c3b542d165d5e5d246eb749bceb9db9ca260c4d69d6a668b6a663
theorem b1121:Impossible (0x8006000300000000000200000000000000,0x20088000806a0842000020080000000000000000):=k 9 6 8 0xa681308c83204e4bd3b4b03104d060aa32a86c9d896a7598e6b058ed93a51c2b5dd7497562e04c69a3
theorem b1122:Impossible (0x806000300000000000200000000000000,0x20088080806a0842000020080000000000000000):=k 9 5 9 0x5cf87be95aba5ba7e409e04b32629a5407ce4689603574816bacdd1aa0e29e8
theorem b1123:Impossible (0x6000300000000000200000000000000,0x20088088806a0842000020080000000000000000):=k 9 6 9 0xbb6083467dabd69b743a629e56aa24eaf596555878582e77acbd14e04c28d953b0ccb3e62b71b8118f87c8d84a82404ccb1a2a58f75c5a13
theorem b1124:Impossible (0xa010300000000000200000000000000,0x20080000846a0842000020080000000000000000):=k 9 5 9 0x6e4c9692a6b370b490e606b46f8f160c86e8e26cc2f13e221833
theorem b1125:Impossible (0x802010300000000000200000000000000,0x200800008c6a0842000020080000000000000000):=k 9 5 9 0xd98221eab14e12b5f9e12f54362f91da6c333218d7e64fa3
theorem b1126:Impossible (0x800002010300000000000200000000000000,0x200800088c6a0842000020080000000000000000):=k 9 6 12 0x4cd71794a220d372c0831a8d1224d66ea4244e754216b4530b414cd4405146a945d084f464bc892468cd170b54b31b9851952846c3
theorem b1127:Impossible (0x2010300000000000200000000000000,0x200880088c6a0842000020080000000000000000):=k 9 6 11 0x3ed63c2a8d36f13a58684d86ea8137db09f1e9e23609d8f554550d6a353954a106d9a4a0d2d86b5d6745274696e98a795f2608680b04e4936c12d20db3e78230d36e8d0b
theorem b1128:Impossible (0x1802000300000000000200000000000000,0x20080000846b0842000020080000000000000000):=k 9 6 11 0xc48d581cd968ae7a2b11a93788c4b1ccf04ebcb065f530cd144bbacc6dd4564b748b35b33
theorem b1129:Impossible (0x1002800300000000000200000000000000,0x20080008846b0842000020080000000000000000):=k 9 6 9 0xe5ea294682994d1250c3e3dd58e14251a02665da54200541930d0b3da15d400d6194d1241f659bf8c6b4b
theorem b1130:Impossible (0x9002000300000000000200000000000000,0x2008000884eb0842000020080000000000000000):=k 9 5 8 0xac2d3f91a7050f176188d36c17f5865332665484b1f0b
theorem b1131:Impossible (0x1002000300000000000200000000000000,0x2008008884eb0842000020080000000000000000):=k 9 7 11 0x19368936a8c97a5b976c1068cb9e41205aedfb0b8cd6a156947c7da70bdae96e300987c2e3765026658d3414d82f2370b6b8570a319f1684e10a71ee945becd16930094ce29660a8146c394c11878da4034b5c2e375a82f4b
theorem b1132:Impossible (0x400002000300100000000200000000000000,0x20080010846b0842000020080000000000000000):=k 9 6 9 0xce708badf4489c6058e6829cad8cac5234292135d8b49022663bcdf028624ad3d422e234a06c6c3
theorem b1133:Impossible (0x800000000002000300100000000200000000000000,0x20084010846b0842000020080000000000000000):=k 9 6 10 0x71a8406c1116bcce57893a5562446235bbcd12bb04431ce7d4f9a11c7eb2a7574ed508ef067d3f5d1ee4a9e26c6c3
theorem b1134:Impossible (0x100000002000300100000000200000000000000,0x8020084010846b0842000020080000000000000000):=k 9 6 11 0x74a1157e08dec95448b5b4b91258c19da68a28697488d09a1456f34d3a0bbc80630219f108eb058690b1b33
theorem b1135:Impossible (0x2000300100000000200000000000000,0x8021084010846b0842000020080000000000000000):=k 9 7 12 0x14a35590275981b640880b9b5ade19a2d36e9f4b03ca94ed714c940bd3180a5871634427ea0df01f325dadcb0d0bf5dab015e8b321413d85ac16ee59a211359a446a3366113b063f571ea95fa88c13658d8643
theorem b1136:Impossible (0x400002000300000400000200000000000000,0x20080010846b0842100020080000000000000000):=k 9 7 16 0x89a20d20b9245d3904c3a4c926d5be09087cd3c0995008990d02404261f8d86dd729c20241f4bf2a292043261a1735ca58fa7bcdcade6c0d09a38532211df15c112c16fb0ccfd66bc499d0f627692e643
theorem b1137:Impossible (0x400002000300000000000200000000000000,0x20080010846b0842100420080000000000000000):=k 9 6 12 0x4cd69a445461926154bd2c2989cae16014dfa31d4b0c91789cad5397850f905b8c94889375a560b33546146a62950b414c1ae43275b9feb83528566663
theorem b1138:Impossible (0x2000300000000000200000000000000,0x20084010846b0842100020080000000000000000):=k 9 6 9 0x6b516951d25ceebc08ab455cb9c11990d59bc5bd03375f861ba38ae73b557913a6c48dd26ab4c0865ccebfc917f3c2ade6086cb97cd69b6010b1b33
theorem b1139:Impossible (0x800000000002000300100800000000800000000000,0x20080000806a0842000020080200000000000000):=k 9 6 11 0x2940c35086710ef6671c61c068f923a1ed36ff45232d9ad79e939da27f4d8d149718e6a2f39cb8ef9ced3ae1cbe32d25c65a3497c31ad4d4cd9913
theorem b1140:Impossible (0x800000000002000300100000000000800000000000,0x20080000806a0842000820080200000000000000):=k 9 6 9 0xa81088931a44f321cd6bccb84107ccc120dae8b043919b1e560fd1bbd80eee3110e28b0c9b70ee7422663
theorem b1141:Impossible (0x800000000002000300100000000000002000000000,0x20080000806a0842000020080200800000000000):=k 9 6 10 0xcca1266913321cd6bccdf32b49ab5a5c3bdf186ad18df6744c1739910c799ce697deee37d88535ce74baad42f010a2b5267374b82e73221edd1c57cc86c3
theorem b1142:Impossible (0x800000000002000300100000000000000000000000,0x20080000806a0842000020080200802000000000):=k 9 7 11 0x3321dd04aa1f321cf6b75a1dcf9a10c6d1e29227959282d4b144c38a35e901135ad26d883efb98d425a425132224dbee7449b559128b31eedea020bd64921cd693357067bc48ffe89c254b9031dda4899cd4a2238ce6c3
theorem b1143:Impossible (0x800000000006000308000000000000000000000000,0x20080000806a0842100020080200000000000000):=k 9 5 8 0x3960e191a062eda3f13d625d2c57c93e6ad7650c16099960a626f05bad0b
theorem b1144:Impossible (0x800000000006000300080000000000000000000000,0x20080000806a084a100020080200000000000000):=k 9 6 10 0x2d58e82d2678d685c14cad23c321aed7470b15c241990f184c5332ed5030523e8f59ad16a0d0b
theorem b1145:Impossible (0x800000000806000300000000000000000000000000,0x20080000806a084a180020080200000000000000):=k 9 5 11 0xa81137ca209c893b745f2eb223db847a71a0619edd0e2f8c7bbc154bc07b4bf20e8b
theorem b1146:Impossible (0x800000000006000300000800000000000000000000,0x20080008806a084a180020080200000000000000):=k 9 7 10 0x2133e133e0b450fd46ad56b06eb87084a288b4084c469d372b20af58330b46429445ba8f73ad0097ac464329be420cf3e6036937c11dac120f664982fb941ecdc60b7ca228d0b
theorem b1147:Impossible (0x800000000006000300000000000000000000000000,0x20080008806a084a180820080200000000000000):=k 9 6 11 0x38d8ce9069dc425bd087cce61b5012a13acb53d214e5067ce33548214067b5ac098324b7c13
theorem b1148:Impossible (0x800000000002010308000000000000000000000000,0x20080000846a0842100020080200000000000000):=k 9 4 8 0x20de21a1db65ee44b662ed1a7a8acc6833
theorem b1149:Impossible (0x80000000000a010300000000000000000000000000,0x20080000846a084a100020080200000000000000):=k 9 5 9 0x2651b81313546780195ceb24742d08de3383065162364b
theorem b1150:Impossible (0x800000000802010300000000000000000000000000,0x200800008c6a084a100020080200000000000000):=k 9 3 4 0xdca9f45096bd9863
theorem b1151:Impossible (0x800000000002010300080000000000000000000000,0x200800088c6a084a100020080200000000000000):=k 9 5 8 0x6cd64cb42f09b034c1069709b3a042eb2a362b4506643
theorem b1152:Impossible (0x800000000002010300000000000000000000000000,0x200800088c6a084a180020080200000000000000):=k 9 6 10 0x12a1e414feb6084a8a82a9999cc09ad7aa8212b5d659824f7c5030860b5fbd80a8d0b6182949c0e5520b4c11040a344c14ed41b0f4b
theorem b1153:Impossible (0x800000400002000300000400000000000000000000,0x20080000846b0842100020080200000000000000):=k 9 7 13 0x38d5a02fb902210f6b8225f1ef21ee4f9ee50b61d254ee920e9c2754f45c5af13043df0849927acb8c3d2c13847a639a68b819ad23a7208d691e26a738261badaab1c2d11324205173598db2043a808537e26df7841e553d1732b
theorem b1154:Impossible (0x800000001002000300000400000000000000000000,0x20084000846b0842100020080200000000000000):=k 9 7 13 0x7e5eb993f26209cbb3e72c731946b789c9b59d60a1c3a05b3ce979db3d5cb85505ddd6e56e27385028bf064c52f4eeb0c9acd7a173b5e0ff337c2bc619aa1347f9b1b33b4edf61869b1869135db60c9bd30e2b
theorem b1155:Impossible (0x800000000002000300000400000000000000000000,0x20084010846b0842100020080200000000000000):=k 9 6 11 0x1a4c89962e5cb2d130b27adf80c393b4973467b92e333dc91f5464fcb338523e82e6759ae518dd005ec914888cd6b24a773612489aedd0f5b0e2b
theorem b1156:Impossible (0x800000001002000300000000000000000000000000,0x20080000846b0842100420080200000000000000):=k 9 7 11 0x355d578745431d26bb9d39ebc71a8d520ccf28aebf2c526b44e5b0da20e6e35c78351b1b6894bba14e0d46c35156bccf96574443728974f32ce67de8908e351a744dc88a984a36066321adcf526749c2c3695351db3
theorem b1157:Impossible (0x800000000002000300000000000000000000000000,0x20080010846b0842100420080200000000000000):=k 9 6 11 0x30db53e6679c6a11f6911019e5ac09dcd95467aa54c148b619ed63b4dc218641545c51e97b973b518e69a2e0639dc911c6a32b51a74c370b61b84c722209aaa6c348b259a2a6a360663
theorem b1158:Impossible (0x200000000000006000300000000000000800000000000,0x8020080000806a0842000020080200000000000000):=k 9 6 12 0xdc8171a32f871b85ae645d0d788a70b7784eece07a156b1c08859656f021f036e2b53f2c1a20743251a05781b9bdce7e26840c32563a8c94698ba3dcb8cc643
theorem b1159:Impossible (0x200000000001002000300000000000000800000000000,0x8020080000846a0842000020080200000000000000):=k 9 6 9 0x27339819f348327cc262983e174921ab590d3e789da767881d0dc6f2c1f090619dac264bb453fb5d8295fe828e266aa069813
theorem b1160:Impossible (0x200000000400002000300100000000000800000000000,0x8020080010846a0842000020080200000000000000):=k 9 5 8 0x25a251b0029f246884cb2b5a2e579902f00830c52c3122663
theorem b1161:Impossible (0x200000000000002000300100000000000800000000000,0x8020084010846a0842000020080200000000000000):=k 9 7 12 0x4e6851e05d723514b5c1328d51f150355b4348f99ab0739aa2b8e79c4c16c20e088659308069ce48602a172cfb49f0688cde6d0d2424da84e2b35c3aa6c60ce17cfccb011d8667693195b475933
theorem b1162:Impossible (0x200000000000002000300000400000000800000000000,0x8020080010846a0842100020080200000000000000):=k 9 7 14 0x394c698a3c09ead79b4346b5c24e9abbcda1a3818662b8668705f274869aad3e6a3414eb749d0d0b990d46b8d76f379ab33353dac332720c3643709f2e90d080f3a4f883e9101a053e5d2207c7adc68d109da4685cc4b
theorem b1163:Impossible (0x200000000000002000300000000000000800000000000,0x8020080010846a0842100420080200000000000000):=k 9 5 7 0x86b1e1549028ff27c8271da429690269b74b14c0f07c9a490d46c0c6863
theorem b1164:Impossible (0x20000000000000800002010300000000000000800000000000,0x2008020080000806a0842000020080200000000000000):=k 9 6 12 0x452a1eeeaa7bd66c41398145ccd6cb0f490988db0836b548871b9daa2c8825aa45ec6633531a835188dd209146da833b1b1086c091ed053
theorem b1165:Impossible (0x20000000000000000002010300000000000000800000000000,0x2008020088000806a0842000020080200000000000000):=k 9 7 12 0x4a4ca14183a35beb235e0b29f6b0e92a355a090a78c6b42d7a5b29961713d725eb47177394e9684d73a702e8374973a37ae2f6bb4e9f699499c453a0c0b9912adec20868ecf090b5cedfa146adeece15dba1703
theorem b1166:Impossible (0x20000000000800001002000300000000000000800000000000,0x2008020080000806b0842000020080200000000000000):=k 9 7 11 0x119b4a051b8d4238c94c6637cbb4b2891f30da84ec7aa81d280c6a9662938dd225e40716b6b064ba36bcb3a7095245666e9dac1956eb58ec36c71b4697c717590d4230eb54735da747b423
theorem b1167:Impossible (0x20000000000000001002000300000000000000800000000000,0x2008028080000806b0842000020080200000000000000):=k 9 6 10 0x16fd5ae3eb385d6f84c6f5342d7c5e96634cb0b4909b650b55b5933d77b2b8b450aea1c6967cf12a347bc3389e130fa5dae2ed2847c76703
theorem b1168:Impossible (0x20000000000000400002000300000400000000800000000000,0x2008020080010806b0842000020080200000000000000):=k 9 6 11 0x156e85bf4f4242c2a1009a17c9d23e7c99bfc6881bad6a31d4181ee14f5427ea5ccf6bd643
theorem b1169:Impossible (0x20000000000000400002000300000000000000800000000000,0x2008020080010806b0842000420080200000000000000):=k 9 7 12 0xdcc0d242421f1c6e573921a4d4dd27c21c942f28174b5194d02e87da546978981e0ed3a34f81ea1c6a10f14266321a85c9d23e684fcad30c429a12c6e3569098321ac76a6096a3d11e150998cab
theorem b1170:Impossible (0x20000000000100000002000300100000000000800000000000,0x2008020084010806b0842000020080200000000000000):=k 9 5 10 0xd6b334fda5be8a17680ba166340be921351a0c3a3e6cab3419a2b3385b12742761d643
theorem b1171:Impossible (0x20000000000000000002000300100000000000800000000000,0x2008021084010806b0842000020080200000000000000):=k 9 6 10 0xab556c0e5385b5c6d4004d6f55b07daa2ed74b886884ed749d87cc9582160a820f47e6438e040674ac614f32d35abaf3f511e659b9b2c6c314850b2e3221a440732cd8cc643
theorem b1172:Impossible (0x20000000000000000002000300000000000000800000000000,0x2008020084010806b0842100020080200000000000000):=k 9 6 11 0x12974ade04fd6bb008b798dafde96e9afd450355ae9d27a02685f2653a5a13f5bbdd87cd725dd89c1994ae0d260b99d643
theorem b1173:Impossible (0x800006000300000000000000800000000000,0x200002008020080000806a0842000020080200000000000000):=k 9 7 13 0x26682a081da917d1a85de9c79971eb2046558375916abde0cf2cf6e17920d87335950ec3518295f83c90053b5b3dc7dbf5e8cb898278f7ace28ee70a1d08f5ccf72d4026e940d48a663
theorem b1174:Impossible (0x6000300000000000000800000000000,0x200002008020088000806a0842000020080200000000000000):=k 9 6 11 0x136ad5a8d1eb42d013f57ad14325ba33c0b92981a684d97c19fc54266e167cf734ba38bc2a5d143e55a767030cc2e2eb9ad10a0d0b
theorem b1175:Impossible (0x2050300000000000000800000000000,0x200002008020080000846a0842000020080200000000000000):=k 9 5 8 0x3a5001721a606990de2f97440d1609031c28a114c643
theorem b1176:Impossible (0x2010300000000000000800000000000,0x200002008020080000846e0842000020080200000000000000):=k 9 7 12 0xe4c683792ef2e7b2f9570c691392e39a25c912e40cd1934cc6c9e19619527c578b248ced3043426716d2290c199b344a32526a34c80331278ba4eba4d32ed46cd164b8aed26dce88cc464ac27345d100b90ddced7c590d1a7595db878336390d546b80940d4b
theorem b1177:Impossible (0x800001002000300000000000000800000000000,0x200002008020080000846b0842000020080200000000000000):=k 9 6 11 0x1ae79b049814815b2a3bad98a36e9d3758374dd79674d970157a9b3d8d13cc8349ae1ca5a1a5d68b5cf7c61da74623
theorem b1178:Impossible (0x1002000300000000000000800000000000,0x200002008028080000846b0842000020080200000000000000):=k 9 6 10 0x61b73dd3d0a82d73921bb54382c694ba16f5169daed3b543e2c3686df115f2f1097297633381f647867dae940a19672a6ff035c59f3
theorem b1179:Impossible (0x400002000300100000000000800000000000,0x200002008020080010846b0842000020080200000000000000):=k 9 5 8 0x12a1232b5d17ae2446b4840a6599bec656c34524421c031f2d1210468f1e886c3
theorem b1180:Impossible (0x2000300100000000000800000000000,0x200002008020084010846b0842000020080200000000000000):=k 9 7 13 0x31b95010968f88032c329a8a8181d68cc9581deccc06952c8e5ceb936b04808634e1833e5dbc69d689ec31f3263f54488ec05321c564a5de48abf035a278aca6ba707e932dc30670be7e25808ec0319992aa91d8675933
theorem b1181:Impossible (0x2000300000400000000800000000000,0x200002008020080010846b0842100020080200000000000000):=k 9 7 13 0x1892a70b4977bad1255cb9c119da46885f56ede5ce2bc613e3455ae1b3361a47b3126d89186481733ac86c09cc1d94863cc86a128d9085033e1027db8dcbf1619830db8d9a2014c33c47c850a1821bd789f06884dd2b78d214865cc4b
theorem b1182:Impossible (0x2000300000000000000800000000000,0x200002008020080010846b0842100420080200000000000000):=k 9 6 12 0xd595a8463c02214a9704e372b719661506a361ab4a31214f06f34ef1cb1379ad4c3847c60663
theorem b1183:Impossible (0x80000000000000006000300000000000000002000000000,0x8020080000806a0842000020080200800000000000):=k 9 7 11 0x14396b0109cf9ce66a1389a1c5af12bc8b0204262b585301b334cf3ef0109c795da508853b586e735a2198c7faab2ce0f47e55ac927b4ab75a2327f9aa0966b443e4e8dd1a6590d09d2e1e656a433e6c3
theorem b1184:Impossible (0x80000000000000002000300100000000000002000000000,0x8020080000846a0842000020080200800000000000):=k 9 7 14 0x16733eb35b0e8f33446b3252643fbf52662344b6190d951bc5291d031ab736730ccd6bfcad216590e2decac3852ce7351ba4c8788571a684dd69133ba0db3b5130db890484028cc06b5ecceb275853f4df0899c3211a347443619f3
theorem b1185:Impossible (0x80000000000000002000300000400000000002000000000,0x8020080000846a0842100020080200800000000000):=k 9 7 11 0x16729091b428fb4899a9ad96614a26b596728f9b2b37a4adf410915b2c11d6c394c1626089f6c7e4c0966a34c6c56b5da50b427e428434c9867cdabcc8665991e33cb7bedcae923492b0b7900a6192063a4d1cd6ad66b4867c7491d09b0c4b
theorem b1186:Impossible (0x80000000000000002000300000000000000002000000000,0x8020080000846a0842100420080200800000000000):=k 9 6 12 0x6d63d52072854252429b8cb38361ac7b48536a78a14e6066331b41090999cef94143e6a9b3ad6637f34342f5ca60146a79603e6693ee34426b474dab
theorem b1187:Impossible (0x2800300000000000000002000000000,0x800008020080000806a0842000020080200800000000000):=k 9 6 8 0x21615c60b9582db1ab8cb0e50aee3ca5270a9b72b9cb1dc62375b39d2ceee30e3668695248614db30108830cab
theorem b1188:Impossible (0x2000300000800000000002000000000,0x80000802008000080ea0842000020080200800000000000):=k 9 6 11 0x29349a3fb325a3c1012992cff204dac3d969120a865922fa5b2d2251f46b583a2f8e10ba5a84e16955873e288d66493d1aa4d07a3746d9801492e591211c1643
theorem b1189:Impossible (0x2000300000000000000002000000000,0x80000802008000080ea0842000820080200800000000000):=k 9 7 12 0x18b04041a664392c704333f6d210b6493820c6d4178e90d30a6f36869742e596fec4282c69959a8533b96469a13454da35904541c2ddac2bea95ea36cea34489cd4a4991f4292c11913ace17c7461cd6b
theorem b1190:Impossible (0x2000300100800000000000000000000,0x8020080000806a0842000020080200802000000000):=k 9 5 11 0xb2caa49a2014d261c71a42f9e335a5ef863b05ce78ad113
theorem b1191:Impossible (0x2000300100000000000000000000000,0x8020080000806a0842000820080200802000000000):=k 9 6 9 0x3321df6b10ee0a1941d167ce76cacf3a3c89958a43bb84260a28822763740d039ad619d2a490c1b01c21ae33e69b50990dd2e45d6b0a60a15e7691ef99131da2251663
theorem b1192:Impossible (0x2010300000000000000000000000000,0x8020080000806a0842100020080200802000000000):=k 9 6 10 0xfc81784293b4c643fcfe6f9846a18e06593034e73432f8105a8d463902c973946e5480a5d25c11046c349a218ea0129c5b905164a63f0a6e90e7aae9cbe884644d6b
theorem b1193:Impossible (0x6000300000400000000000000000000,0x8020080000806b0842100020080200802000000000):=k 9 5 9 0x5a60052930008345a3e656e920632c93ebeee032d4dc6a110d26c3
theorem b1194:Impossible (0x2000300000400000000000000000000,0x8020080000846b0842100020080200802000000000):=k 9 7 11 0x3531a04c84035ca1a67b468b58a729c1f3456e4325c16e36b8dc71ae7966c3e49ac0ff21442510d3874ee9226b58671b06382c5394e0f9d26f8d461a7c7191186258a60ee95af9234c32d5dc30f93036a0b14b09db74c1c67cdab
theorem b1195:Impossible (0x6000300000000000000000000000000,0x8020080000806b0842100420080200802000000000):=k 9 7 12 0x5a5868730a5a5ab911864ba095a8c30a28e14fbb8cb2a7f2cae7240c70b77c28322f22563a9d4b8707394238e950884d36b94443319ae57f4ff3f971dde6b35da4c41d06c346bd109821db3
theorem b1196:Impossible (0x2000300000000000000000000000000,0x8020080000846b0842100420080200802000000000):=k 9 7 12 0x42b92071a0471ba5e5051828e32b4a03244f06e358ee3b4d106586d4ed344196198d46b8da250a5dd524c397698286b8e0f9e0d368a606b4636041659aef0d179443428e33e76cdab
theorem b1197:Impossible (0x10048010300000040000000000000000000,0x826a0040000000000000000000000000):=k 9 5 8 0x12a86004d91af142b816a951331a799160e58010b146432daa314592cc2b
theorem b1198:Impossible (0x1000048010300000040000000000000000000,0x100826a0040000000000000000000000000):=k 9 4 6 0x166a907b85103e488a4c04348603
theorem b1199:Impossible (0x48010300000040000000000000000000,0x10100826a0040000000000000000000000000):=k 9 7 11 0xcb79619933462a372a3a528d4267a9261ed4a433e2e53030b42f530c34897c2c2b5da4c4ae8bcc1661740878b4dc2a155b15e3c80d2398907bc0d326d99502e19e96cb529c7b0da2c143549e163b7050d527436ce950219295257210c26603
theorem b1200:Impossible (0x8014300000040000000000000000000,0xc26a0040000000000000000000000000):=k 9 3 5 0x223c0eee5ab9503
theorem b1201:Impossible (0xc010300000040000000000000000000,0xc26a4040000000000000000000000000):=k 9 6 11 0x6989bc78044c970f5a68c0d590bdf86d4c57f294c95a9cf3d5c10701f9a270f170217436553f032a0cc9a3d54da15c74220f01e74016a34678941cc50e30818b3
theorem b1202:Impossible (0x40008010300000040000000000000000000,0xc66a4040000000000000000000000000):=k 9 7 14 0x1da050e0c76e0a18771da540563066700dec76a1f00155315966690e6d972e42cbe2d86fa8a5a13861222714b8429995676309aa052a081134181313a5a8702e4810d7f9029ef40582aa321f0c567b8ab53221ed166cb834703
theorem b1203:Impossible (0x8010300000040000000000000000000,0x400c66a4040000000000000000000000000):=k 9 5 8 0x3a50b8d02e5c7255f970ee6cf308098995032040ae38d0a8de15c732783
theorem b1204:Impossible (0x48010308000000000000000000000000,0x826a0040000040000000000000000000):=k 9 7 12 0x1a8125e9352982b0dbe643bdb325abccab15f498d39da4aa1804210acc624e14887951c24374a73c538445e7ea44854a69ccca821893b1aae1706c90e159e08a49b1ede1385b245d59986cf255e7900d98cdc2f22a2a00d4b
theorem b1205:Impossible (0x8014308000000000000000000000000,0xc26a0040000040000000000000000000):=k 9 5 7 0xcca8468257995108f386861cf97440f1b1b030a9c90c686a38b9c85517a24a663
theorem b1206:Impossible (0x8010308040000000000000000000000,0xc26a4040000040000000000000000000):=k 9 6 10 0xcca815abce36ee70b4969c6d0395089c6d51b133cd9217a7995064fd24b68b9e2f3e18a480518dd244cca70c703
theorem b1207:Impossible (0x8010308000000000000000000000000,0xc26a4040040040000000000000000000):=k 9 6 11 0x397d365a644fc3c7855f0395cc873c40fa231f08173476bd31260304e9c2a4034701877b48131346470f945903f4dcdb655674907936e791199331a93
theorem b1208:Impossible (0x48010300100002000000000000000000,0x826a0048000040000000000000000000):=k 9 5 9 0x14f1e074ae54d1bc44794c0f0b6cf0c7345abe4e41cf472935218d34b
theorem b1209:Impossible (0x48010300180000000000000000000000,0x826a0048000042000000000000000000):=k 9 5 11 0x276d12768539da340e744d9e3d297c619b7ac9b70ee14b6780b2e5f29d152c093
theorem b1210:Impossible (0x48010300100000000000000000000000,0x826a0048080042000000000000000000):=k 9 6 10 0x855ef8216c7aa6c6392d1a0534da1ce143863bd2e32c346736b3a46cd8faae91a1b30e643754526cf0b566ca9b74b0ce1614c48b4d136eadd521cdc9969080bc72618b3
theorem b1211:Impossible (0x8010300140000000000000000000000,0xc26a0048000040000000000000000000):=k 9 5 10 0x264476d855a74589086ad742f44accf689d96cb2abfa49b68cb62d30e6735cb8cb9113
theorem b1212:Impossible (0x8010300101000000000000000000000,0xc26a0048040040000000000000000000):=k 9 4 6 0x353e95e60db006734eb44e8ce8cfd5cb
theorem b1213:Impossible (0x8010300100000001000000000000000,0xc26a0048041040000000000000000000):=k 9 4 8 0x1290a02b00752664cf000e8cd5200eb
theorem b1214:Impossible (0x8010300100000000000000000000000,0xc26a0048041040001000000000000000):=k 9 7 11 0x9ba248c892d9d4d0ef838ca332552f1946f83869a54842cb95a95f0118900754eb3c1c919593acf285a149b4dd4a31498f365ba97cdd1c9e423aa7194213db341a79f2c3bab3072aac0e233019b3
theorem b1215:Impossible (0x10040008010300000000000000000000000000,0x826a0048100040000000000000000000):=k 9 6 9 0x196c84e2414d714f1259305068529664e530712464d8a461acb8c85783ecb902b8a80f052794a51073b2ed3c7e881a33
theorem b1216:Impossible (0x1000000c010300000000000000000000000000,0x400826a0048100040000000000000000000):=k 9 5 9 0x1d3875e470126cee6bd11955b2b2c735ce9c2bf9a965b42fd064cd21503578723
theorem b1217:Impossible (0x10000008014300000000000000000000000000,0x400866a0048100040000000000000000000):=k 9 6 12 0xb60f65e35c98d1901126344a1cbb25034a92d40e53875a0240e915aedf1396a565b563b4486940b434543663ced20545b432c191aeabe58123
theorem b1218:Impossible (0x10000008010300000000000000000000000000,0x400866a4048100040000000000000000000):=k 9 6 12 0x1364e06c6be4567829683409bc0a32e99f80d679e39e6a965c720588726c41a2a29664d322ad5c0d149573663dc52bde5284744e6d5e0c93a740c951abfe3a528e94a5175db52ecb
theorem b1219:Impossible (0x800000008010300000000800000000000000000,0x100000826a0048100040000000000000000000):=k 9 7 10 0x23733548ce2689c8bcf046a8d6b021556200e19f43b91349badce8a3c195f497089746b4c95593cc96c17d044e73c3990429a87b93800a1b2d903119a351a967b757734741cf3749138daa7d528dcb
theorem b1220:Impossible (0x40000000008010300000000800000000000000000,0x8100000826a0048100040000000000000000000):=k 9 7 12 0x46a779546709d01bad093b4812f339a8c11dcd03aa419ae4e988560166439ce5c9c0028f06d9656a2adb28376a1aaa7593671b468e9b966a4b46889f0d1250d2a59783aca338da4450e5af14b
theorem b1221:Impossible (0x100000000000008010300000000800000000000000000,0x408100000826a0048100040000000000000000000):=k 9 7 9 0x54d64cba93d48ad968cfd5cb15a64c1b2e1db2b9d1b978ad601260ce7375f7335f0f9e7cb595e9ae669d0d9509465452e15a12ea9d3a8300423acd579603038a3064b67bd1d7254d429603
theorem b1222:Impossible (0x40008010300000000800000000000000000,0x1000408100000826a0048100040000000000000000000):=k 9 5 8 0x5a44e2454ad7aaf99516cd4b54833856900108d52d19c654717460d6aa812783
theorem b1223:Impossible (0x8010300000000800000000000000000,0x1000408100400826a0048100040000000000000000000):=k 9 7 10 0x41babc3bca90d6ca34834a9c0694b327a91e39705a4200d68cc3235ca85e85552e1a93f4e65cf41ea78016b41348bcad5e71dc946a59d7aa24d3f0355143890b1cf1280930bac890ce4469b4048a321833
theorem b1224:Impossible (0x800000008010300000000000200000000000000,0x100000826a0048100040800000000000000000):=k 9 5 9 0x4e5830d41c2b5a9784d90a13c1a321b18169d2058333dbc006a04a62cc2841be8dcb
theorem b1225:Impossible (0x800000008010300000000010000000000000000,0x100000826a0048100040800200000000000000):=k 9 6 10 0x540f074261f52b7e05268c41a85d66c0f53c352eb2a7a31cb29a0266cb70e6e961a9e595a2294ac51a0db28e8c0b6cc6558b4a1e8c1833
theorem b1226:Impossible (0x800000008010300000000000000000000000000,0x100000826a0048100040810200000000000000):=k 9 6 12 0x2140a5e182e4cb2e134e844326a5a3215bed3444e09181114b020671b54e04818688d9e66c0a783ccb4d53ea946e5ea7042e58b3
theorem b1227:Impossible (0x40000000008010300000000010000000000000000,0x8100000826a0048100040800000000000000000):=k 9 6 10 0x76a31a6f92f311a74441baf059ad0934518230c81d48d9800019fa439d4de70f075936e6a2c6bea9fab9068e9b970b0b43b20711426736072b46b86cb341a72d4b
theorem b1228:Impossible (0x8010300000000010000000000000000,0x408100000826a0048100040800000000000000000):=k 9 7 11 0xaee9def446292b28b4e994d727052cc9ce78210c98761a759a87202336aeb264d4a931e7a9e5e1ca74bc2350a164ce058aa8c860cfd28c89a2c5a127694e09006b29937a2318623546a5c2ad012908d06ade5902f0603
theorem b1229:Impossible (0x8010300000000000000000000000000,0x8100000826a0048100040810000000000000000):=k 9 7 12 0x34d56bc9489cec0ad85e7e94e19d19b4db38933580035e8034608c5540af1e337088634067e9e1cedbc81663c190de184d99afd424d8376cf02da60efb24648cd458d5d5324e966fa313c8d996d304df7a0a8d674dcb
theorem b1230:Impossible (0x2020010300800000000000000000000000,0x8a6a0040000000000000000000000000):=k 9 5 6 0xd5d512f52a4ce833192ac19b2997918a0ce2b
theorem b1231:Impossible (0x2020018300000000000000000000000000,0x8a6a0040800000000000000000000000):=k 9 6 8 0x6a646c01ce0b0dd169360037664965354f120599f8dd6330019956035c8a6a0cab06288e2b
theorem b1232:Impossible (0x2020010300000000000000000000000000,0x8a6a8040800000000000000000000000):=k 9 7 10 0x1aa65d4824ccec83384c8a38f18909908dfd40b067a5b2d660304b52a9067400b90d46891d450a833d2e93eac4d969d4550feb62d578e4aa44dc19f570975666a34e8d2222b91aaaad01e60cc168b3abe489e0dd3315e848d5598a5f5d1703
theorem b1233:Impossible (0x80120010300000000000000000000000000,0x208a6a0040000000000000000000000000):=k 9 5 8 0xe64b87aff36552cd4c879aed83c786515d99ea81ec93114648cc130486e4229833
theorem b1234:Impossible (0x120010300000000000000000000000000,0x8208a6a0040000000000000000000000000):=k 9 7 13 0x272ca8dc0b5568d3d5913826f902e854b5083cfac830d5a11bd59134a78aa701d373e48e70330e887f414fd4f285824c8d4a5f5a331ca330017ea24a795331f2473f5b4d3390d94a8858b3f5750270906216693a21b53
theorem b1235:Impossible (0x80020010300200000000000000000000000,0x218a6a0040000000000000000000000000):=k 9 5 10 0xd378eaa8dd554f833a664169489c0048c066e42370faa4ce128cca863
theorem b1236:Impossible (0x20010300280000000000000000000000,0x8218a6a0040000000000000000000000000):=k 9 6 9 0x2651539a50eda2505fb4552606e79973c46b51b3589ce1355a334546ec90a72c76b3309a1583dcdf14517d6d370395821853f4e1c52a5953
theorem b1237:Impossible (0x20010300200000000000000000000000,0x8218a6a0040080000000000000000000000):=k 9 6 11 0xd55be55595484cd324c5eae0467de040a72429ccf54185351885fafa816ca74dcd09c135182d4232f5705c89a2d2cd02188d53a16235c8a9d58b3
theorem b1238:Impossible (0x4020010300010000000000000000000000,0x218a6a0040200000000000000000000000):=k 9 5 9 0x29b55cc33a50d6194311ad4d322b4c86cfb34cb219d99f8c724360b063d3
theorem b1239:Impossible (0x10000020010300010000000000000000000000,0x618a6a0040200000000000000000000000):=k 9 5 9 0x1134abb0d4280d7c37c1aa4a687109192240d4b12d18ea3930d5b33
theorem b1240:Impossible (0x20010300110000000000000000000000,0x1000618a6a0040200000000000000000000000):=k 9 5 7 0x3a90d54896ccf5320eb0cc13d2243390cd50b91ba5833
theorem b1241:Impossible (0x20010300010000000000000000000000,0x1000618a6a0040300000000000000000000000):=k 9 7 12 0x86c2430ca14137566196dd4180b56f22705c4688d324173aca859124177a096637cbab3146a301904de8235984331d0c46b320b8b351a252018ea5406413d2ccb29b2032a78968c664e61d663dd29880ce4b
theorem b1242:Impossible (0x800020010300000040000000000000000000,0x218a6a0040210000000000000000000000):=k 9 5 7 0x1caa3419a5b1e7b48884f322c0a67b73904fa43c541be96a3
theorem b1243:Impossible (0x20010300000040000000000000000000,0x80218a6a0040210000000000000000000000):=k 9 7 11 0xb569b1424cc5491715966a3d2c868b169ab81468596d0ee5972fab2daa5e19148c81b2812b18828d5d92796a6b4df22aa457b824b1461953c89a133daa2841246ad3fa8426b1685f5165694781bb3
theorem b1244:Impossible (0x800020010300000000000000000000000000,0x218a6a0040210040000000000000000000):=k 9 7 11 0x21b018f64853503b60f8a14d6b2ca572cc13427b9bbfa9146f8c5264042af04cdd4eb498ffa819a5c829aa533233a46663d4891798a65d49ea645519c58548cf52d7e0f33e94ee143a090c6a9c0b404c4a306643540b199b73
theorem b1245:Impossible (0x20010300000000000000000000000000,0x80218a6a0040210040000000000000000000):=k 9 5 9 0xe9bd465d322736456a912fd2a4d574919f27e9d606d374b52e9284fbcca93a5b33
theorem b1246:Impossible (0x2810010300000000000000000000000000,0xaa6a0040000000000000000000000000):=k 9 5 8 0xd55c8f361aedc55c613b167be499d976c879833
theorem b1247:Impossible (0x910010300000000000000000000000000,0x20aa6a0040000000000000000000000000):=k 9 5 8 0x1a6fa7063dc554b896092dd4eacb0fd234db0c7eb0c1e5938d4b
theorem b1248:Impossible (0x810010300000000000000000000000000,0x21aa6a0040000000000000000000000000):=k 9 6 9 0x46d25a804e32a7ae419996b92ac46a324b0506e0aa5828378a61acd6cc372603321b422b92dd99a5af3a34d12056a09e8c618ed13ec6a5b647bf5297124645497e3
theorem b1249:Impossible (0x48010010300000000000000000000000000,0x8aa6a0040000000000000000000000000):=k 9 7 12 0x116a9f5df41a27e4d3280f188a5993d512d14cbb91386dcc309e2b35b09455cb4790ce3c2849ca4294b0666b04a3830f23cf07290a34a550d1653834266959b15acde2c19d6d4e29f0d3741bc464d06c4e4b
theorem b1250:Impossible (0x8110010300000000000000000000000000,0x408aa6a0040000000000000000000000000):=k 9 5 7 0xd34cbc56084e092f52e2a6e03218fd4c865a114b
theorem b1251:Impossible (0xa010010300000000000000000000000000,0x409aa6a0040000000000000000000000000):=k 9 4 6 0x69b2932faa4cc199d02794ca08c9a93
theorem b1252:Impossible (0x10008010010300000000000000000000000000,0x429aa6a0040000000000000000000000000):=k 9 3 5 0x348264919892262b
theorem b1253:Impossible (0x8010010300000000000000000000000000,0x100429aa6a0040000000000000000000000000):=k 9 7 10 0x73518a465b833ca914b59bc7c5310294925d240b92d061d09313725261b9d0576a5524a5dc90b27856838260b612a384c1e63ca427530d32e734af0666ae14b61e2faaf3c5466a4c06aa5a0cf29547fc996c47ca1d668f306709526042725bb3
theorem b1254:Impossible (0x20010010300000000000000000000000000,0x88aa6a0040000000000000000000000000):=k 9 6 8 0x45e996c2a07ae870906f0961bd6968d1c46e8f2b44d20cd6b3481da8d207155ac1a3400cfab
theorem b1255:Impossible (0x210010300000000000000000000000000,0x288aa6a0040000000000000000000000000):=k 9 6 9 0x2360f11b07b0f4f1561a50b61050cc6cb5c9caa5dc803121acad17c32d12721af160394e8c6909aa4401d8b82632da600e240cfab
theorem b1256:Impossible (0x80010010300000000000000000000000000,0x28aaa6a0040000000000000000000000000):=k 9 7 11 0x6a82248439c7e0d48068883a24eab752f1419d8ef29df0f2952d0634234075f4c25a04c5502b38b92d720902f67f26cf8afd5e9416b8b067aac4fb2b782468099978b5953c1914b5c256fe2d09f2830e865da87869ca8a01c17a3
theorem b1257:Impossible (0x2010010b00000000000000000000000000,0xa8aaa6a0040000000000000000000000000):=k 9 5 8 0x352a99262e3b44092490980fd5ab34d9e6901833
theorem b1258:Impossible (0x2010010300000000000000000000000000,0xa8aaa6a0840000000000000000000000000):=k 9 6 9 0x9ac05682419821dc182354b0181344a901e0404b138b15a01496bfad1e4d0cc8782b404160906795a0d1a8a470032296b11b1505c2eab0ee7aa57c9413d4c57d7c5a13
theorem b1259:Impossible (0x10010300000000000000000000000000,0xaaaaa6a0040000000000000000000000000):=k 9 5 11 0x16b17a6eeaeac4c09928f2cb91a81c9f27e8c716d44a00eb462b54c9029852c6b
theorem b1260:Impossible (0x40800110300000000000000000000000000,0xba6a0040000000000000000000000000):=k 9 6 11 0x991db673664341b8919c869132f700dec7e424ee6a67ca2bb608ff345c8bba6c112a9d97ccdb395b53449342276a9cc19a960a440522696567b5c01643476e8d8f658da9cc88e3f2e4b
theorem b1261:Impossible (0x10000800110300000000000000000000000000,0x400ba6a0040000000000000000000000000):=k 9 4 6 0x263923564b8a04c704b
theorem b1262:Impossible (0x800110300000000000000000000000000,0x100400ba6a0040000000000000000000000000):=k 9 6 10 0x2d448e813209929328660dd1649c917a9ce58715aa585806f242590db3a4dc84e50e549c6c311b17d8c46a924b76709121e624dfb225828ac976079c503364b9cc84a2a47a3
theorem b1263:Impossible (0x40200110300000000000000000000000000,0x8ba6a0040000000000000000000000000):=k 9 7 10 0x13299ec8f2c66cee6db014136306624d9394c1537c31b805a2f1226a5dadaaf6c35ea8adf355ea9f2a5bd311b648e1358f74b0d0b15d2c269133363eac66f301679b66c713669e543cae4b
theorem b1264:Impossible (0x4200110300000000000000000000000000,0x408ba6a0040000000000000000000000000):=k 9 5 8 0x394161ebfaa90461e0d0c8739ca320323f188debd09a3
theorem b1265:Impossible (0x200110300000000000000000000000000,0x448ba6a0040000000000000000000000000):=k 9 7 12 0x1b3e72160720a91cd0a0861b70863923a1651938b1e6678055c3270a483d5d19d64baa65e4a410ed4294f91aa04824bf1ea9d78d1a9321a64f4b3a049af4262a6c84ca1ea9977a0f30bd221be4c89bc8d1833
theorem b1266:Impossible (0x2004110300000000000000000000000000,0xaba6a0040000000000000000000000000):=k 9 6 10 0x44a96a8a83394ea813826ad0c064aa5f5f57aa640c2183e5298a610093d070aa5a168daf852e120cd6b
theorem b1267:Impossible (0x4110300000000000000000000000000,0x2aba6a0040000000000000000000000000):=k 9 6 9 0x2193d78244a25159d6aa03085f282b35e5e184eb2cc068bb309878340ee7cbe152e4bec80822d112a4e34548c60aa52585a0d0b
theorem b1268:Impossible (0x2040110300000000000000000000000000,0xabe6a0040000000000000000000000000):=k 9 5 8 0x3550be910d022a54886c5a4d6192a9757aab5b27a9680b
theorem b1269:Impossible (0x40110300000000000000000000000000,0x2abe6a0040000000000000000000000000):=k 9 6 9 0x8a896a6648c9e8c5685d120744a0fabd523e5615d270f761ae1e4344937356185a0fd70a858625b12789066a963cf9295c9980d0b
theorem b1270:Impossible (0x110300000000000000000000000000,0xafe6a0040000000000000000000000000):=k 9 6 7 0x253da43d48900f160034bfc800ac163ea88b1c6d2636498a5a0c021709aecbb5abc4cf52ed407a3
theorem b1271:Impossible (0x42804010300000000000000000000000000,0xba7a0040000000000000000000000000):=k 9 6 11 0x2810b053142dca80b954b6196da3e562b47eafb315f0bbcd8aa1b172b04348f3c54aaa12fa96b
theorem b1272:Impossible (0x2804010300000000000000000000000000,0x400ba7a0040000000000000000000000000):=k 9 7 12 0xeb09129a576dd7fbc96ebc099e2494b44ad3502a80f3ecf8a592e954b34894d24879996cb65f90e0509714ccf9257ff7b0de4de5d2cfa1a25cab724899fe4f6cb330db35a844f140987347592c79833
theorem b1273:Impossible (0x2004010b00000000000000000000000000,0x8ba7a0040000000000000000000000000):=k 9 6 8 0x1d9c2004a0c96dcb48b101b332d15bde9c304992492bd4d044a51336e027c807ca05833
theorem b1274:Impossible (0x2004010300800000000000000000000000,0x8ba7a0840000000000000000000000000):=k 9 6 11 0x2720b4cf52ff33dd3223021e759648b3e8cb5cd00e7049464c102ec35449958f71da24f182248a2aeaad4a92b01a3e41e6f256d1192570a55833
theorem b1275:Impossible (0x2004010308000000000000000000000000,0x8ba7a0840800000000000000000000000):=k 9 7 13 0xecd90304bad2807233c461bcdb3de43a468747f168d1c4823b2ddce84e2462e1656ef24e322556fb48b9570588d5aec95a50c52890e7f5817498af4902a1856c91651e0467f0057a02499430a751e09306643
theorem b1276:Impossible (0x2004010300000000000000000000000000,0x8ba7a0848800000000000000000000000):=k 9 6 11 0x4a45205aa5e940ea0bac8928fb5ce60505d539c027f4caa92637118040cd8643e5a27ad114fc5fab1f059054870ea830d0b
theorem b1277:Impossible (0x8004010300200000000000000000000000,0x20ba7a0040000000000000000000000000):=k 9 6 11 0x6cc6de3a52120a54c6098582785c8ed6cb855e9454a475d2582121263c20ae54afa28a5aea16b
theorem b1278:Impossible (0x8104010300000000000000000000000000,0x20ba7a0040200000000000000000000000):=k 9 6 10 0x2db232e2e3d4dc12514464338546e012996d5e4d181af33356055d4d122f3520c6e6c1c70be4820a92c126432f0b
theorem b1279:Impossible (0x48004010300000000000000000000000000,0x21ba7a0040200000000000000000000000):=k 9 7 11 0x95aa34c834dd32ae96dd72679679766274aaabf1ce2f983cd3255278970d1e4fb4bb379b4ce6717c33560f9312cecc530e86c3616e98f02b61a61f32cf56a987235a4a60dd7905b58fd525aa88db2ba6dcf0b
theorem b1280:Impossible (0x8004010300000000000000000000000000,0x421ba7a0040200000000000000000000000):=k 9 6 8 0x2db0951eab8c3384b5c129554e37cd50b3656ee9554a392db2e0f233646dcd5429449643
theorem b1281:Impossible (0x80040804010300000000000000000000000000,0xa0ba7a0040000000000000000000000000):=k 9 6 9 0x72df3e86956d34d9e369b55ca429d6aa60b5a603679eaf9ecc71b5259a8d120602a7746714c3948b74ca5096992a16f34d9899eae4b
theorem b1282:Impossible (0x40804010300000000000000000000000000,0x8000a0ba7a0040000000000000000000000000):=k 9 6 10 0x3cb53ebfbdd24132ebb2028ce2c4cc93531e6eb4ce233bac9dc6d37049266484b6a769167c3555a0a33a264e14e3b48b394a378a12926a7e3
theorem b1283:Impossible (0x904010300000000000000000000000000,0x4a0ba7a0040000000000000000000000000):=k 9 6 10 0xea64135d449b0d0e61474e3653a1231a8da1b67da70bc330678f919384ed56b0a1e785825d419b53c592b25c85433c512c1b8b3
theorem b1284:Impossible (0x10000804010300000000000000000000000000,0x4a1ba7a0040000000000000000000000000):=k 9 6 7 0x3db579ed52f5646d36af90dcfd23de38d354b90c3e516728b26996da1d5fe679417874d332712e4b
theorem b1285:Impossible (0x804010300000000000000000000000000,0x1004a1ba7a0040000000000000000000000000):=k 9 6 10 0xf5b58262cf571b530812cc91cb840cd877993b31b20cdb9b65f343e56a09725c28b20803458e18e5b64bc2d46c539d8e135c0b3aa4ba1bb3
theorem b1286:Impossible (0x20004010300000000000000000000000000,0xa8ba7a0040000000000000000000000000):=k 9 7 11 0x4c9f52a475aa25bd743547d78b0a199e550ec16ba498caeb3c0eb9225c225e3850205392a34a7aa379084b0e16a9290663e4b708725870ab4024974375903c038259843948f3c785a13
theorem b1287:Impossible (0x204010300000000000000000000000000,0x2a8ba7a0040000000000000000000000000):=k 9 7 10 0x16debf29938791c19aa641d652aa1c6987d74a2521d5a99d10cc7f982eb2476ae891dab896aa94f92f5dd449b508f859d2131552551596663a480d6e79584d42f9525fa548cf94077533f1e04f1b0cb284ca307b4c30c8743
theorem b1288:Impossible (0x4010300000000000000000000000000,0x2aaba7a0040000000000000000000000000):=k 9 5 9 0x14b24bb4064392ecc3d0e4004577b5e897a9103ad5274e7156a7aaa3bca918c6b
theorem b1289:Impossible (0x1000002840010300000000000000000000000000,0xbe7a0040000000000000000000000000):=k 9 6 10 0x2140992048be4f2b0dc96294562d92b5f33148ad12d6c404df34540872b16e3c70fb1a44d13e4c5588389cf2f2b51aa599b2d80d01d64058b2cab
theorem b1290:Impossible (0x2840010300000000000000000000000000,0x10000000be7a0040000000000000000000000000):=k 9 6 10 0x72683240bf93f5a6584ba6ab4cb79d9fca47c185d56d0aede2c521391faef7ba452c681312c7307bcdc210c7380d8549524dcde64cfb369f4aec957cb6575e479603
theorem b1291:Impossible (0x80040840010300000000000000000000000000,0x20be7a0040000000000000000000000000):=k 9 5 8 0x95bd43b7037364904ae530ae36a0f3dc904e1b14b0796035ef2180ab
theorem b1292:Impossible (0x40840010300000000000000000000000000,0x800020be7a0040000000000000000000000000):=k 9 6 12 0x36f3a94543cf231827abc9c609f21660370ed4f54afa1b23cbd1b85c79b504b952af23ae06d9432c6f1ffccf6817b2765d33db23b490c592c2eec82f89a83cf4b
theorem b1293:Impossible (0x80800840010300000000000000000000000000,0x420be7a0040000000000000000000000000):=k 9 4 8 0x13c5e069376a903ce2cd719d584d92e3
theorem b1294:Impossible (0x800840010300000000000000000000000000,0x800420be7a0040000000000000000000000000):=k 9 7 10 0x91ae7302c2c98e6f04948b38660982f85c4b04bb30bfcd848f3099d717a58282d9c7bd9ecb6b9e0966f1744c16b36c9c763f27ab60b896bd9b64ece205e226675e6679a4617367121ee89267b4ff344c0c58ef1984f0b
theorem b1295:Impossible (0x940010300000000000000000000000000,0x8420be7a0040000000000000000000000000):=k 9 6 9 0x26d6cb3cc0dee71f8b84f4b55b65c3385b49135cdd0523cf060962d92b50de0b64bd785ae52b56c8abe4b567b40bd8d867bcc4b
theorem b1296:Impossible (0x840010300000000000000000000000000,0x8421be7a0040000000000000000000000000):=k 9 6 9 0xb9c2260124aa6df7822ac76a1028a96e271098b71aac32c8cb6cd01672b8c5498592a8acb26596589c763b1b143c91a7aab1e8585b268725bb3
theorem b1297:Impossible (0x1000048040010300000000000000000000000000,0x8be7a0040000000000000000000000000):=k 9 5 8 0xc5d2b5a2f1fa7e159ef92d4f924ca1e2813fbd8635cbcab89e302b
theorem b1298:Impossible (0x48040010300000000000000000000000000,0x10000008be7a0040000000000000000000000000):=k 9 7 11 0x227034db0b36e9835c6b312693669635be0df304f9c19a5b9c9769b3c90b2dc904a133ba5e746be07992d2bcaedf612e512866b346bf54af4208ea6386133ecc3239c32aee3b69a3965593cb538b2165fcd7374fcb
theorem b1299:Impossible (0x100008040010300000000000000000000000000,0x408be7a0040000000000000000000000000):=k 9 6 9 0x59a9436f8aa59d34d4104d26c28c6e30c66d8e17aa4b7664a841e25705ca60c35b9a092c2c87c9ea412a8dd870a57b832cab1aa54a4bf5b26e7a3
theorem b1300:Impossible (0x8040014300000000000000000000000000,0x1000408be7a0040000000000000000000000000):=k 9 6 10 0x1738494c586674136c590541335b1c961c93b36cca4287bc331ac76890ce8a95d4643c756c193e4d97a3
theorem b1301:Impossible (0x8040010300000000000000000000000000,0x1000408be7a4040000000000000000000000000):=k 9 7 12 0x1d3422ae87b40be9ecb91a4345674576f17af1d03ce29ead1ef0a831bc33a63a502dec1d367f82eb34cecb855a1be92ece2b3da37e8e2cd7f235ae609856a963d6915c6565b4481561b8c3455a0a3190f0b
theorem b1302:Impossible (0x2040018300000000000000000000000000,0x88be7a0040000000000000000000000000):=k 9 6 11 0x62d9b3c69f3c5906145b6404a93392c26b92521d691568c5c8dd20e6c0ab94b021aa4dc0756e3858af6485c2ec801322b
theorem b1303:Impossible (0x2040010b00000000000000000000000000,0x88be7a8040000000000000000000000000):=k 9 6 11 0x548174a3d08f8ca1e93a122a58fc0b5c4db9c29c655ee95b960d92c0bf48914bfb8e44861b7a6ac9667d12edcc99da7011152dccf34079e64abd59236796bb78603
theorem b1304:Impossible (0x82040010300000000000000000000000000,0x88be7a8840000000000000000000000000):=k 9 5 10 0x169b4d55f9af8bd29675650b05a23da42b8a8a70984a8c572b5a4678b67c50cd1e71603
theorem b1305:Impossible (0x802040010300000000000000000000000000,0x888be7a8840000000000000000000000000):=k 9 6 11 0xd5ccd8d443e4e302bc893f345e9153c48a1330a799cc098be4e52d6a944890998adde152523344893326cdb98a57bc929016c3
theorem b1306:Impossible (0x2040010300000000000000000000000000,0x8888be7a8840000000000000000000000000):=k 9 6 10 0x19936e97995145429562402f0b45298a2601316c951e6542d7a951e517ba8d7eb5df3600d018f38b54800ef0c1615c536481f0ad70b0ad60415d0f2b
theorem b1307:Impossible (0x800240010300000000000000000000000000,0xa8be7a0040000000000000000000000000):=k 9 7 11 0x8bf9e638cc0b3469371e0962a6182204ace14cf05aedea606107a5baa8d267d9b3de41276b592ac35c271cc7bf92c68adc26e75f67c9036ce2c1e6f4f0b91a04d2054260b9582d8de2166c325be31cc743
theorem b1308:Impossible (0x240010300000000000000000000000000,0x80a8be7a0040000000000000000000000000):=k 9 6 10 0x22e1e4b090219c58031aeae5215147b40904e3f11e4c9c4258d684d1726e162437856970984b0d03d78533f1e6a6b9585603350a82743
theorem b1309:Impossible (0x20040018300000000000000000000000000,0xaabe7a0040000000000000000000000000):=k 9 6 9 0x1299f491a1aa5a9e1725ab8ae96cb5f8c98813a1a385c96bb5d840680456137140c30b19b15f0b4b1c891818cab
theorem b1310:Impossible (0x40018300000000000000000000000000,0x2aabe7a0040000000000000000000000000):=k 9 6 10 0x62b36c86f45a61ae1321bb00be4d9450cd2c9173184c8714e96a5209547895c87651403d54495e95e435c11540f301f1633709694191f8b0b
theorem b1311:Impossible (0x40010300000000000000000000000000,0xaabe7a8040000000000000000000000000):=k 9 7 11 0x1ab815538b166b8c5428ece4b356e2253bf0352181614619aa505904d21acb682c519012870431a48344f2c9e4301a9cf17060384aa40bc52d63b40a4f150115da8e404566325a8f16891be540605b168ed00ba265c52d7a5b53
theorem b1312:Impossible (0xa00010300000000000000000000000000,0xfe7a0040000000000000000000000000):=k 9 5 7 0x351eed44346b00eb1509b1e1fa443b5b62d3fcb6ab5d10b03c248743
theorem b1313:Impossible (0x200010300080000000000000000000000,0x8fe7a0040000000000000000000000000):=k 9 6 10 0x95a9a2424e12404e00102d871b4c84beb08e44e5684a9d6b441aa46bccb0a23ed02f8f7521964086b85a3a145763
theorem b1314:Impossible (0x200010300000000000000000000000000,0x8fe7a0040080000000000000000000000):=k 9 6 13 0x2924086c1f1b48f43e0c5a0d1a3afe4c7d65cee584dd0c215c655d8e4ab1c3052f967bd65838c0b4262a8347bd31cb148b732f54e82b87d5f2f08582d0b
theorem b1315:Impossible (0x800010300000000000000000000000000,0x2fe7a0040000000000000000000000000):=k 9 6 12 0x949932472bce1b8d15cf8da77db331b290aa3959166f324bb4f77de10ba7695e6c92163c2f5578736c4966a64e5e9788f704811c9f064bb71e597a3
theorem b1316:Impossible (0x10300000000000000000000000000,0xafe7a0040000000000000000000000000):=k 9 7 10 0x652c9134551964c74b6dbf8a622b7a4574480f4bb5e4c262be9684c2bfcb0d0490ec9e3a4c4c32a29b24875616c94bec65e43a80bd1b28cdd2d1496e60b54e29ea4cfe08b49f2765e16c360acb800d0b
theorem b1317:Impossible (0x1000c002300000000000000000000000000,0x826b0040000000000000000000000000):=k 9 6 11 0x529dd290f4a9dc5295816736d8946301a806b06735a801b72aea6af2ab15a2e734af39a058d659a25a20cb2870251c96337c225074b24a3c5f2d4b
theorem b1318:Impossible (0x40c002300000000000000000000000000,0x100826b0040000000000000000000000000):=k 9 6 10 0x212d9214cf54fbd161e4b75c99e086694147ca95723ec92c8e2b81e6d438d7d06dc0a58586dc0a523f14b15a1334f82da5cc526940432aecb
theorem b1319:Impossible (0x200c002300000000000000000000000000,0x104826b0040000000000000000000000000):=k 9 6 11 0x2578a71805e014d0e95298e4b83cf84028b9640df6ad713cd218958326d0e5c6717e3319a452c0098580d01833c594f8c5204ecb
theorem b1320:Impossible (0x1000400c002300000000000000000000000000,0x124826b0040000000000000000000000000):=k 9 5 8 0xd2691e78b8148588207aa83170684ef22752c063
theorem b1321:Impossible (0x1000000c002300000000000000000000000000,0x164826b0040000000000000000000000000):=k 9 6 11 0x1a79788978b066334d978b874266933a108e359abd7aa992a40a48ccc9240b5af1db23922552f06691670301a8094bb6a50f920523272a8cf5500b24b94eaa0fcb0603
theorem b1322:Impossible (0x40000000c002300000000000000000000000000,0x100124826b0040000000000000000000000000):=k 9 5 9 0x1aa10d327e6f1c021a45925c0d725dd5639b565b5018351608fc816900260e2b
theorem b1323:Impossible (0x200000c002300000000000000000000000000,0x4100124826b0040000000000000000000000000):=k 9 6 10 0x6b4550f74c408da0891e78311be581deb16cbe383f26ac9458556b4d5025774ef223448d59350a64783d4f9703
theorem b1324:Impossible (0xc002300000000000000000000000000,0x4120124826b0040000000000000000000000000):=k 9 6 9 0x5c8015a74528aecbe2c5e02e9ae5ef009582d44b2ac33df164b64a698262f3a7830c91e57000febcb
theorem b1325:Impossible (0x408002300100000000000000000000000,0x866b0040000000000000000000000000):=k 9 7 13 0x3ed56e1c40047368b9cad70ee800a59d9a2ce6a3187030c8acb360fb5097be0a2ecb4caf725b83e192d0780365ae6f8478a75a4ce06c324d57d72bcbcd145b97791244d42119cd4655713439fa66b8f1a618a7d27461b9663
theorem b1326:Impossible (0x8006300100000000000000000000000,0x4866b0040000000000000000000000000):=k 9 6 9 0x297e8991c450ee608a2b84e82e669ccd1f409f078dab1cd8349939529f8ee80314d9f00c153
theorem b1327:Impossible (0x4008002300100000000000000000000000,0x4866b4040000000000000000000000000):=k 9 7 11 0xcc957f4af347cb659a760320b4061dd5983f4d9470994a458072d869b24888ac65f3d083980d5e396a58cda3d08c3796061c3045c5fa57867f8c9b7a26c36698f309a1dfcbc52885d29b763b9623
theorem b1328:Impossible (0x8002300100000000000000000000000,0x44866b4040000000000000000000000000):=k 9 6 10 0xa46f2e0ad6525b2ca9a974a5c5c95301b534a9a96e340697394957b095c6b92d94b8e580c10256586bc6b84655b8135f659a8d00d1a0eeac6ac0783
theorem b1329:Impossible (0x4008002302000000000000000000000000,0x866b0040100000000000000000000000):=k 9 6 9 0x850a172a1f2a1285670a1013a5a391189e1c4e8719c67081361ee706e70633a601226d2cd18662868503bcb9f250700899608d8e43
theorem b1330:Impossible (0x8002302000000000000000000000000,0x40866b0040100000000000000000000000):=k 9 6 11 0xa52e767cfe45ddcf35a5492c06b98037ae601536abad1237865ab1c973c1864d5839f83c6b92e675a2e4260d0d20364d3c10a8e34fb387c0f99ed0b235e00658725833
theorem b1331:Impossible (0x85008002300000000000000000000000000,0x866b0042100000000000000000000000):=k 9 4 7 0x35b1936988402d86ab3206ac3
theorem b1332:Impossible (0x5008002300000000000000000000000000,0x800866b0042100000000000000000000000):=k 9 7 15 0x36a959096d8f525fffa0e27148eb88b204a12b3c18a70fe5ea509d9f542c829224a654e7343bbcd0264ed6c08cf1eab68b567131a9cd97835cfd212538672963d962c7b202fc88813294236604274663b6cfc1c2c215a67456297e3
theorem b1333:Impossible (0x1009002300000000000000000000000000,0x40866b0042100000000000000000000000):=k 9 5 7 0x49302310240448cc550b824e9e4341cc54c783
theorem b1334:Impossible (0x10001008002300000000000000000000000000,0x40876b0042100000000000000000000000):=k 9 6 8 0x549df899752c3225d14f98d12db0a52942409cecbc1864c0edaaa2d73898e06d3560cd324a486990e01719c18654b11a33
theorem b1335:Impossible (0x1008002300000000800000000000000000,0x100040876b0042100000000000000000000000):=k 9 6 10 0x12d06f19467549cf5223024fcb146e672211b2ad739a21298ab0aa10bc3aeebcdae351964235db0decb827309a740e6b9465e6c374756783
theorem b1336:Impossible (0x1008002300000000000000000000000000,0x100040876b0042100000800000000000000000):=k 9 6 10 0x1a681e2b830cab1411e23c6058fd5b205c020630438ca64f0e095119b6780332561a05b03ad970f6b5086922f81d6d9a18701867d48b466036c2a7060ce39d73
theorem b1337:Impossible (0x8000008002300000020000000000000000000,0x10866b0042100000000000000000000000):=k 9 5 7 0x3d4a914e3786e35850f948f8be969d7abc3519add490e115a13
theorem b1338:Impossible (0x8000008002300000000000000000000000000,0x10866b0042100020000000000000000000):=k 9 7 13 0x186d170e5f0819c32344db4301a7cc298acd1b7529261ba5c87545cf88961814d10519a9a798e5de8649aae78a1781e32e1de5485339a9ab0fd9a6da201183561d0c26910570684c812547159d3
theorem b1339:Impossible (0x8002300000400000000000000000000,0x80010866b0042100000000000000000000000):=k 9 6 12 0x3d57254d7277e97d3220e4eba911230a85c4e69b4cef59af10f8c2c8ef4610e6a86c7399e2c8d4ef2e6b92ee0324d901d08a98a615cba59c95322c1293469d11004b0cc715a53
theorem b1340:Impossible (0x8002300000000000000000000000000,0x80010866b0042100400000000000000000000):=k 9 5 8 0x953af573d8555d6ca436eb0189d605c2405d58e528401e909179cd92d4b
theorem b1341:Impossible (0x804802300200000000000000000000000,0x8a6b0040000000000000000000000000):=k 9 5 10 0x195399c16e59fac52e258c029f5c5cac9f23529c61582dc2777d13e19e0cb
theorem b1342:Impossible (0x804802300000000000000000000000000,0x8a6b0040200000000000000000000000):=k 9 7 12 0x306ca9d3bcc908e56ad363a646f9a38c46b1dc796893a0eee14ba509b7444920ee03448d78305a26055f2648c9329c9e09f35a2700f74c897e36506a84b018d2d6aaabe34c8d699101c018b3
theorem b1343:Impossible (0x44802300000000000000000000000000,0x88a6b0040000000000000000000000000):=k 9 6 7 0xe4f1c4b93c7120186d051aeb2c3e3e16eb2780dc05cf9529c61580dc3f130ce82225bab130ccb
theorem b1344:Impossible (0x10004802300000000000000000000000000,0x8ca6b0040000000000000000000000000):=k 9 7 11 0xd9aa52acf2479c28503955a9196bb7c34d21c8e534083564b4792a9317aaa35a0db87c652941979ce1e4f16b4c29ca40c98603558e466bb609250248c21a26a8a92a57060334f8feb
theorem b1345:Impossible (0x404802300000000000000000000000000,0x108ca6b0040000000000000000000000000):=k 9 5 9 0x2590241b702910c2b08948fc4d792b8327f5214acb
theorem b1346:Impossible (0x4802300000000000000000000000000,0x10cca6b0040000000000000000000000000):=k 9 7 11 0x173c7e2d0e5254b4828597d7692a02eebf5996d9b4b11515744e0f186da20e01712ccb1acd3408e1b707dfca434274bf7900e68b4dc1e35db821982da1996d594d8600df1829962b8a1a574ac7bbf8f5083d689684c2b
theorem b1347:Impossible (0x400802300100000000000000000000000,0x8e6b0040000000000000000000000000):=k 9 5 9 0x3651822795940b422fb2d7b4d91bd3c0e40635c394857d1a44b3493303aa8d703
theorem b1348:Impossible (0x401802300000000000000000000000000,0x8e6b0040100000000000000000000000):=k 9 5 8 0x1a40e08b75a619246b8539ae5802b1c91696831ccad92f1c906c37064443
theorem b1349:Impossible (0x10000400802300000000000000000000000000,0x8f6b0040100000000000000000000000):=k 9 6 9 0x12446375bd03688326a912c928cc92490e3560b429a848078305d4c300ea8d8450a74dcb
theorem b1350:Impossible (0x400802300002000000000000000000000,0x1000008f6b0040100000000000000000000000):=k 9 6 11 0xad9562f55030e66fd02c3219e50f5024e4808872258301ead504d0ad16d107089ab3488eeb1a
theorem b1351:Impossible (0x400802300000000000000000000000000,0x1000008f6b0040102000000000000000000000):=k 9 7 11 0x1ce064ca5468324b250990c684689e940cf003911278193facb28760d5925c8854d526272418e7c986351ceb9aadc5090ec7c1355a85859cc36ad30a32a22dd8887e916f85b0cb6c0e8b
theorem b1352:Impossible (0x40802302000000000000000000000000,0x48e6b0040000000000000000000000000):=k 9 6 10 0x2a58f5003586495a6136073321b03699a5b267bce2d20366030e8b6ca2b4d81a6c0d20010365d6e95e5a5c964a346901973
theorem b1353:Impossible (0x1040802300000000000000000000000000,0x48e6b0042000000000000000000000000):=k 9 6 9 0x1b66943100db180894ab9b258516794280d348b4ba0e354a960ba34acdb7dcd634b35e9bb0cb
theorem b1354:Impossible (0x40802300008000000000000000000000,0x148e6b0042000000000000000000000000):=k 9 7 12 0x53787a439a7d8d1486c96e5e590d45c2f860db287c2996d94669694cd33c2cd8d41524f2e128071990568b0dc070454b45170be183266b9f3c94049f60e9832500e590d43a26c624d152c4b
theorem b1355:Impossible (0x40802300000000000000000000000000,0x148e6b0042008000000000000000000000):=k 9 7 12 0x22a95aacc379a09307e4a44367b80d0a775e24061d69495986d448774e60d6956a24785401a96b4c4b955a227252bac10ae3b4a844a7095cb0a733428e3b66596127c297345c6acf54b8c745c6b4c2b
theorem b1356:Impossible (0x100802300000000000000000000000000,0x4ce6b0040000000000000000000000000):=k 9 6 10 0x1669503225a36b140a6140c5cfa457cd00c4b72ed52865ec80064c966d96d5a28997c20590978334b2d56193a6192a00167a98380226aeeb
theorem b1357:Impossible (0x40800802300000000000000000000000000,0x5ce6b0040000000000000000000000000):=k 9 6 9 0x56baa33def4b5dd2841938c95e0a90a78f12a20736af065b4d28c8ca96d5f0f15d569965808e6b
theorem b1358:Impossible (0x800802300000000000000000000000000,0x405ce6b0040000000000000000000000000):=k 9 6 10 0x14a65daf15a54eef45a1b7c3562b5c84294d7aab5e6fe1896297065e1afb2c36cd22d909193c7c3062b51609826c7270c5aa6081abf1a33
theorem b1359:Impossible (0x10802300000000000000000000000000,0xdce6b0040000000000000000000000000):=k 9 6 11 0x459a9c95e5b4a98a39851adc532625b2668460315a25648963f536471f5b50572698095aec0398960352c142f5ae20581350a8f8cb8fc1935775ce4cb8233
theorem b1360:Impossible (0x1000806300000000000000000000000000,0xdde6b0040000000000000000000000000):=k 9 4 5 0xb50e114291fa6d978f5407c3
theorem b1361:Impossible (0x1000802300040000000000000000000000,0xdde6b4040000000000000000000000000):=k 9 4 7 0x3481ccfb56276a541cf105400ee88b12
theorem b1362:Impossible (0x1000802300000000000000000000000000,0xdde6b4040040000000000000000000000):=k 9 6 11 0x2cdf08cd0960abb4c82386fe56015eb82993e180d7ae0993f1dad909d94c80312eeb1dac96488d10a684cb2ac106cccfb9c5a5a853a2dd66fb0eb5b47980c39e24143803054191783
theorem b1363:Impossible (0x802300000000000000000000000000,0x1dde6b0040000000000000000000000000):=k 9 5 9 0x65048e4c9e7627c0060dde0712c12448f0d19ba9e499a50c1201973
theorem b1364:Impossible (0x80400a300200000000000000000000000,0x8aeb0040000000000000000000000000):=k 9 6 9 0x54d514d1292d6ba4d53ed924e3b5ae2bf225c4136cc175a6993ad79d281272956bc978311a6434c95d3b59e76b8475c1799512b
theorem b1365:Impossible (0x80400a300000000000000000000000000,0x8aeb0040200000000000000000000000):=k 9 7 10 0x6ae0d13d4f227ab8304f11579e0949719025ab491375025a526190e46a2479cd388d3c7f0f54a84b01d2d29d711abc9a63cc26b1e09c2f17191124a4895a55625dd79b65412bdd280baabaed74842a8096b755ee7364b2ac6b
theorem b1366:Impossible (0x904002300800000000000000000000000,0x8aeb8040000000000000000000000000):=k 9 5 6 0x179612b529d782f3aace6d70e69512bc125a240b
theorem b1367:Impossible (0x804002300a00000000000000000000000,0x18aeb8040000000000000000000000000):=k 9 5 8 0x1332444c592659a60b4c767499925a6bcf16492b
theorem b1368:Impossible (0x400804002300800000000000000000000000,0x18aeb8040200000000000000000000000):=k 9 5 8 0x2e428489dc4624029031861b585568ad256b128bc7824b
theorem b1369:Impossible (0x804002300800000000000000000000000,0x40018aeb8040200000000000000000000000):=k 9 7 11 0x414a61ba64faa91cba3800d12bc9ac194b27000c82734c46d0de003e593cd9558354bf1ca95784f8e6bd5aae381e6a96995095c125f5f8eab74340e79f1c13a26b34ebd66b84fde65a32173414a3271582564bf19d3
theorem b1370:Impossible (0x804002300000000880000000000000000,0x8aeb8040800000000000000000000000):=k 9 6 12 0xe96cdeec368334e83b9bd3a62836c9616a9d38d61e3b64848258336a7ae4f16801dbef72ab4cf0b4633448704fb2759bc391c0183094a712c73919289ef5c53
theorem b1371:Impossible (0x804002300000000800200000000000000,0x8aeb8040800000080000000000000000):=k 9 6 9 0x18cdf54892ae56a52f0e6d572abc92d068a09ad0412f33e95f44118163b6a8e8736a9290663
theorem b1372:Impossible (0x804002302000000800000000000000000,0x8aeb8040800000080200000000000000):=k 9 6 10 0xb2243631d955261b0a5f3586c4e65366baf0952b1dbb92af07258adee2244a6b75a149188c192c6818eceb0073
theorem b1373:Impossible (0x804002300000000800000000000000000,0x8aeb8042800000080200000000000000):=k 9 7 9 0x3d646e17a2944f3ae1a229de4cf43052bcb3546389a05ccd05aab62f3449568301b800a669d731ccd2dedb179a0c4778cce6d538bbdd6871c15659c1fa42954e9a9b808674cc799c0e1065fb
theorem b1374:Impossible (0x804002300000008000000000000000000,0x8aeb8040800000800000000000000000):=k 9 6 9 0x4281129b038623314cbf66a045b587ecde69952d0aa5e2e9401975fb156124e209cb3e4e2404566a0583c7240b5c743
theorem b1375:Impossible (0x804002300080000008000000000000000,0x8aeb8040800008800000000000000000):=k 9 6 12 0x2127537f8548d601182532524c2fdb432edf77f8f3ebe0cbd18cdd200cf2ad4f8e29e2e31d506372fdcaed321e4d0a7143
theorem b1376:Impossible (0x804002300080000000000000000000000,0x8aeb8040800008808000000000000000):=k 9 6 11 0x4288dd182957c0831abccde3579122d1061c60eb438c215064fb8a72b37aa747aa7461fb3bc80d12b35d0f3697f7696fb2feed229ca44907d643
theorem b1377:Impossible (0x800804002300000000000000000000000000,0x8aeb8040880008800000000000000000):=k 9 5 8 0x346cadf21525da0c672b78fd4af3cb1241f580d7552e326c2ad017ed126c0e0b3
theorem b1378:Impossible (0x80000804002300000000000000000000000000,0x80008aeb8040880008800000000000000000):=k 9 4 7 0x254eb82a960be5bed02f1317956890e0b3
theorem b1379:Impossible (0x804002300000000000000000000000000,0x8080008aeb8040880008800000000000000000):=k 9 7 11 0x1795232ed71c1545753253661cbcf915015e6eb8499610b30da75e89e4358cfd992816aa7702a2644c5be7a4f4cd3ce655c2a2fd86d02448b32af6714e971b97e33cbfab4e2c76f1f5ff95c6615a24aa29cb3
theorem b1380:Impossible (0x2400a300000000000000000000000000,0x88aeb0040000000000000000000000000):=k 9 6 10 0x9d5c1aa425980dd5d4064305e56b227d9fbfcf17854a7c70c16c3e3ba60e0240399a4392d96bb9a44bc6ebc24be5e204897d715812eb
theorem b1381:Impossible (0x20400a300000000000000000000000000,0x8aaeb0040000000000000000000000000):=k 9 5 9 0x14d44b00af19e7ce758575c4d8200e9496c13e5f38f3219e719a9004312dd6e86b
theorem b1382:Impossible (0x42000400a300000000000000000000000000,0xaaaeb0040000000000000000000000000):=k 9 5 8 0xf5b400fc6c9c2977322a8a78e178b40800cb2a24f600e0aa52bae141813
theorem b1383:Impossible (0x2000400a300000000000000000000000000,0x400aaaeb0040000000000000000000000000):=k 9 6 12 0xa5859223bb2d40975a26ebd0f1d280c79d2c9e6112a5a258f75a8e86c301699012eb7606dc125e301c5a240987e4c33c505b259901387093acd324a3c683e4c373a44f8c6b
theorem b1384:Impossible (0x400a300000000000000000000000000,0x20aaaeb0040000000000000000000000000):=k 9 6 10 0xb78f35026b35ebbb2d6e001908acd2f4ba01e083570a9e0776017e48f38887c30da821c6ec391a808675ea4369d7c9e194d93fc79343681312c6b
theorem b1385:Impossible (0x800204002300000800000000000000000000,0x88aeb8040000000000000000000000000):=k 9 5 8 0x1a901e7d948d3bfc1974b35ce87352bcba1893af2857e9167f463
theorem b1386:Impossible (0x800004002300000800000000000000000000,0xa8aeb8040000000000000000000000000):=k 9 7 10 0x21abd4b544e3cd9315fb265d084890f32e76b785adf18f1abf4d934d0e66128c9d2f0f5aa4c4d2b54c6034881cfeb79b84001688ce6c8d867832e870367eb4e6997a901434ae46caaf20874d41cd418d0918c2b
theorem b1387:Impossible (0x800004002300080000000000000000000000,0x88aeb8040000800000000000000000000):=k 9 7 12 0x6af2479f64cfa14a3ccb992bd7a1c43c6ac97ce4a95993d5a4c462d692102feb45f6caaf0cf63cc1274df6a8cd2bc452b41b4d4bf82aa5ee179a3831af52004b0af944876de52bce75916f59da745ad3d66b41334e947923e9e8b8dcc00d3
theorem b1388:Impossible (0x800004002300000000000000000000000000,0x88aeb8040080800000000000000000000):=k 9 6 10 0x29d38d1d70ad746344daf567bce7b9d3d7fd422d322bdc22543027a9d3d951ee933fe712b99ac4e09ba52f0e7d7eb73ba2d328264af7813b5fad6b
theorem b1389:Impossible (0x8000004002300080000000000000000000000,0x80088aeb8040000000000000000000000000):=k 9 6 11 0x3260bcdf2950c345b434bf6338a315af88a51a0e3299c67aaa3255015c345f49c5c34187db6294140177904c5ea5c335ad7a3758a5063bd70cd000d3
theorem b1390:Impossible (0x8000004002300000000000000000000000000,0x80088aeb8040080000000000000000000000):=k 9 6 10 0x14d510b434be140c4c552b81950d194d1243e87ad168d3a9a078ad121ef4069873a53aa533e803e740f5a2469b133ce8010e9c01285665a56e94017f0d6b
theorem b1391:Impossible (0x80000004002300000000000000000000000000,0x880088aeb8040000000000000000000000000):=k 9 7 12 0x5ac94d7778201076c530f334ac3127ac46a531c09a365120af041a72912824de0a9dca6c5605346b7c7aa240361c4d0a63bd62a290251d138932888f84d3c9a679e4b9a5609e2f1b243983d19adf0641a663
theorem b1392:Impossible (0x4002300000000000000000000000000,0x8880088aeb8040000000000000000000000000):=k 9 6 10 0x8d94a83311bc311b34959acc799aa3acd6ec16f8c6232cd2240df8180ac96d746b92a74b6c8c78deb
theorem b1393:Impossible (0x800001002300000800000000000000000000,0x8eeb0040000000000000000000000000):=k 9 5 11 0x54c265d780252a3ca2b149aad011d3be3109623464b5c8961e4c1001cb64a33
theorem b1394:Impossible (0x800001002300000080000000000000000000,0x8eeb0040000800000000000000000000):=k 9 3 5 0x3d41227a334688d3
theorem b1395:Impossible (0x800001002300080000000000000000000000,0x8eeb0040000880000000000000000000):=k 9 5 9 0xc90e252730feb546e1d71278a8ce54a8e8e5d289fea2912e6980f57a9adb823
theorem b1396:Impossible (0x800001002300000000000000000000000000,0x8eeb0040080880000000000000000000):=k 9 6 10 0x79052ac4424e959ca91212024b444f12799a60f280a8032f062914e0df6ae74b02c47194a466c5fa8aa17154e1978305a279d0cf08d6b
theorem b1397:Impossible (0x80001002300000800000000000000000000,0x80008eeb0040000000000000000000000000):=k 9 5 8 0xf55ee249592eb297a3384bab134a69b146c3a18c467352959992ff8b33a0895ae0862dcb
theorem b1398:Impossible (0x80001002300800000000000000000000000,0x80008eeb0040000800000000000000000000):=k 9 5 6 0x296b82352b3a11a948a131da63c1c25188912f4f134480623
theorem b1399:Impossible (0x8000100a300000000000000000000000000,0x80008eeb0040800800000000000000000000):=k 9 5 8 0x1d46f03c09c4a9927621fc3ac51d0d615bcd40c5c5a3
theorem b1400:Impossible (0x80001002300000000000000000000000000,0x80008eeb8040800800000000000000000000):=k 9 6 10 0x3a719678bf08d62684667311a8c0034e3387724649464cb4e2302dd40e236c83835ab31c8879ac54347ea83f58a1ae26813acfb1b979112cc0b49aeb2ccd22435801a663
theorem b1401:Impossible (0x100a300000000000000000000000000,0x88008eeb0040000000000000000000000000):=k 9 7 11 0x462f6a849d6346934e1456d4244a75f8d49dfe06b0af144712b2b5e4d5bd8acf771d587f5c59a7b2c59de0113a1211857a33cf6412270ae2f067644bd1f81accb2449b264b06393ac9f83018d3
theorem b1402:Impossible (0x1002300000000000000000000000000,0x88008eeb8040000000000000000000000000):=k 9 7 10 0x295d4cf75626ea0cf46f4237052bd6237068c69d9c0c4d4f4c946ec972d19a1192e0c2b348d331d0f1288d37a8ca25899950d1a2d74916b5fab1e6ad317812127415e8e15eb34b13706998feb
theorem b1403:Impossible (0x1800102300000000000000000000000000,0x8feb0040000000000000000000000000):=k 9 4 5 0x28c33c489f173dd625f0
theorem b1404:Impossible (0x800102302000000000000000000000000,0x108feb0040000000000000000000000000):=k 9 6 9 0x1cd8aa32e99b02972f11189603449d446cb1dc4a8f72c074a658932e028b3ae32c28fc9ac7a3d68cb0677963b9e888e2b
theorem b1405:Impossible (0x800102300000000000000000000000000,0x108feb0042000000000000000000000000):=k 9 7 10 0xb362f8523cd190ebc4b9f242439b34bad1ba93cd53824d69897d93bd13f4038a44d558016960434e6214a261358962309a05891cc920c0581014fd6bbb8055a621868d04202ee3c18c2b
theorem b1406:Impossible (0x40102300000000000000000000000000,0x88feb0040000000000000000000000000):=k 9 6 10 0x1c9d0f434e4ad62b5eb43ac9f14ab40985684d1422298c2f250055f42275b161b5d3636aed260956bb101312d0b1516424c312102b79ac902c89120312dab4b
theorem b1407:Impossible (0x8400102300000000000000000000000000,0x8cfeb0040000000000000000000000000):=k 9 5 10 0x5299132ca296fc602d304ac5f176962b4b17d6c93190c36a9c958bc498c2b
theorem b1408:Impossible (0x400102300000000000000000000000000,0x88cfeb0040000000000000000000000000):=k 9 6 10 0x11c21a6875c61961479611df13a1e82bc6798af1217a1168cbfac728193ddc97eb64c13426b95ad26a92f01449a2e598c06b90001ae423126190d163c2ad71197a98af4b
theorem b1409:Impossible (0x10102300000000000000000000000000,0xccfeb0040000000000000000000000000):=k 9 6 10 0x3ac0d63c1fae722585496073ca2210b8ac17a05a071a6b92668c1681e290b35420ad4b7543eeb
theorem b1410:Impossible (0x20102300000000000000000000000000,0xcdfeb0040000000000000000000000000):=k 9 6 11 0x21ae4e0d577b0d01ac5c37e005e396b4c8c972fc74539fa5ad1c34a4b01da48bd8728568145ad2bacb2c4b4d292c4b
theorem b1411:Impossible (0x102300000000000000000000000000,0xcffeb0040000000000000000000000000):=k 9 6 9 0x2db238350ad65f0a599301a810a142958d4c4a5d974bc09bda44eac4a62c6aa50ac07c95bd09437cbc10c15bcc317d6d942e2b
theorem b1412:Impossible (0x810002304000000000000000000000000,0x8ffb0040000000000000000000000000):=k 9 5 8 0x7985a3dc2d7b6357e993d8e1cb02cf73253423
theorem b1413:Impossible (0x910002300000000000000000000000000,0x8ffb0044000000000000000000000000):=k 9 2 2 0x3528c
theorem b1414:Impossible (0x810003300000000000000000000000000,0x18ffb0044000000000000000000000000):=k 9 5 9 0x2b4dbc2db1687492e3360499d1ab052e944f9c9d623
theorem b1415:Impossible (0x810002300000000000000000000000000,0x18ffb1044000000000000000000000000):=k 9 7 13 0x148979236224d88cf52a5ea62bd49d76b248c09aa59d54d6bc585422c704f52a90e27089635585811896ea643ac132f158ed6bd19ae75315e2a3392fc709f5e2f5507e5f7822c1e61479067a3
theorem b1416:Impossible (0x8010002300080000000000000000000000,0x88ffb0040000000000000000000000000):=k 9 5 7 0x3ce29debcc52e0e849a2a33bcb10ed0adc2968fa6c73423
theorem b1417:Impossible (0x8010002300000000000000000000000000,0x88ffb0040080000000000000000000000):=k 9 7 11 0x16d7519b159e7b99160b68667d0bc080cc568b3873342f32e123541d205ccb69bc39485410080cd8b75062bdca0ee72b43e491251961b54919c314c9194501019ad60b40e235c9c502de2c69146809a13
theorem b1418:Impossible (0x1000a300000000000000000000000000,0x888ffb0040000000000000000000000000):=k 9 6 10 0xb6c9c8073ae4bb70115c24e86b04e322f5afbe13f7f17a3757572634f5bab24c9f5e2b240b896c9fae4b03ba917327de07d0a5e2f8d0006a2b05a758d3
theorem b1419:Impossible (0x10002300000000000000000000000000,0x888ffb8040000000000000000000000000):=k 9 7 10 0x312bb6d609833008e8eb2f5c241b80e4bd7a0698900d37ce95a37a748d331d0d1e3a502d5a280d70e64b37f07a464f2a1a78a23468dad91d68c4ad6bf5008c84a3346eaf5e2d9c6998feb
theorem b1420:Impossible (0x20006300000000000000000000000000,0x9ffb0040000000000000000000000000):=k 9 6 10 0xe4f1e87d32d844817e38328316858e41814d2e9781d7ac5700668f16ef2c01a20cb1e22dd8849a86b31bab508d6e4b2c18c2903
theorem b1421:Impossible (0x420002300000000000000000000000000,0x9ffb4040000000000000000000000000):=k 9 5 9 0x2b416901a8e723753a75025f5c0f1e3a20517a9fbc286a2b
theorem b1422:Impossible (0x60002300000000000000000000000000,0x49ffb4040000000000000000000000000):=k 9 5 8 0x45c943431fc986f434056e96ae468113004055a04c4b
theorem b1423:Impossible (0x20002300000000000000000000000000,0x4dffb4040000000000000000000000000):=k 9 6 10 0x22e005b19c180cb381eb9a4c98979eebc50a12720384d13daaeb1ad977264fae4913f196569f41344b34f9c49abbac1682d86603d4b1157de25a9c650ee057a3751ae2b
theorem b1424:Impossible (0x1000002300000000000000000000000000,0xbffb0040000000000000000000000000):=k 9 4 5 0x2b3090ac174b451aba81e8
theorem b1425:Impossible (0x20000002300000000000000000000000000,0x10bffb0040000000000000000000000000):=k 9 7 11 0x436c62560f0e8bb5d46b0175b4d18609367868a944cdd6d8b34e9932c375355815d69e370b4b80eac79d158c38e725c2c41b4af70a51d236b168360434d225bb3027b34368f3e392ba58b527201e5ba4060e2b
theorem b1426:Impossible (0x2300000000000000000000000000,0x210bffb0040000000000000000000000000):=k 9 5 7 0x55ba06a15c41f8969ee653a5ab3acd2de24a09697a18b
theorem b1427:Impossible (0x18004300080000000000000000000000,0x826b2040000000000000000000000000):=k 9 6 12 0x30ea9f345c94fd6736d8b436f649de930306f2c57c588ec6fd2052c48d5ca89138b5e123dcdbc4d52e68b8236cd701315c395db30ae1488d78338fd4e042cab
theorem b1428:Impossible (0x18004300000080000000000000000000,0x826b2040080000000000000000000000):=k 9 5 8 0x1154846aa174a0e7d62a81489409098305439b57f94ee0dc2b
theorem b1429:Impossible (0x18004300000000000000000000000000,0x826b2040080080000000000000000000):=k 9 7 12 0x664eb97248f28507c0420714b14872734505a100bdca1774c0d08ab84a14e62f83f4fc214d1f0b4596d592e1fa5a3eb74e10571956110ebcd108abc1b674bea93a585a02b61aa7c908c4695763
theorem b1430:Impossible (0x201000c300000000000000000000000000,0x8a6b2040000000000000000000000000):=k 9 5 8 0x5cc5497652864cb8278ce0b0234b8637055da6cb156b8b25305434dab
theorem b1431:Impossible (0x2810004300000000000000000000000000,0x8a6ba040000000000000000000000000):=k 9 4 6 0x52b58c054065d49856a46fb4a0f8beb
theorem b1432:Impossible (0xa010004300000000000000000000000000,0x88a6ba040000000000000000000000000):=k 9 5 9 0x6bc933b566b81af82fb22c2a32f35d34c8f46af86334598c6a32cb6833
theorem b1433:Impossible (0x2010004300000000000000000000000000,0x888a6ba040000000000000000000000000):=k 9 6 9 0x4a9b50e35f5c3c43563412e6f48287794bf943982a798feb5ae93496188d825ad522dcd688c95ab2a31e96799bda8b82cb5702c3a70ab4150bf5a8c6b2b
theorem b1434:Impossible (0x110004300000000000000000000000000,0x208a6b2040000000000000000000000000):=k 9 6 11 0xd597058167a704dea46342ed3abc3827aeb69b3009148cf1953e49c76233804937829d3950e305a25a2e4b1670321aeb63dce938cc213
theorem b1435:Impossible (0x50004300010000000000000000000000,0x218a6b2040000000000000000000000000):=k 9 5 9 0x1136c8a84a53f56243cc9e899ce54180ac128963d07078542c964f707cc59ae4e8ab
theorem b1436:Impossible (0x10004300010000000000000000000000,0x21ca6b2040000000000000000000000000):=k 9 7 11 0x3c99eec94a0fae11a67c7a860f89ac57c1398d290bdc89e4c8e4255bb66b3a9a5420960f3cc954212135ccd12b61aa039c96c9838650a0b0583b03e21280e6c90556783732ecfc08d09a6d49a230c8d18b09a1598d4b
theorem b1437:Impossible (0x10004300200000000000000000000000,0x218a6b2040010000000000000000000000):=k 9 7 14 0x19956510a44981292729213559c5040ce085a268819c0f9b2e90d30a51daf043c7685e0df81f31da2992d80970a3a818b314897a0750721a25ce8f98642b71e0d0cd16d7b80c851733c83312ea9da0b029489cc26a9663
theorem b1438:Impossible (0x10004300000040000000000000000000,0x218a6b2040210000000000000000000000):=k 9 6 11 0x3674889002838b49cf9d6b04995a78b3e0d1e819bc668770a123b3b5f1a162ccb6ad1f34a13c348698528c32e3
theorem b1439:Impossible (0x10004300000800000000000000000000,0x218a6b2040210040000000000000000000):=k 9 6 10 0x46d1070c886ad2d2a4a3f5daeb411a5598c46f03216685aad33a1e6484ed22b54854ec31faf1e642cdc40f12297a0b3c4b8deb
theorem b1440:Impossible (0x10005300000000000000000000000000,0x218a6b2040210840000000000000000000):=k 9 7 12 0xa609499284c9d2c0b3c9f74dbc547c281a14e52f5a0a016978394f0064132a92d1f3651a6a3dca14a4ef1231f035487142d62cdc6b8c768ed4a12c26a7709a9584d11d1315a2512805acb4d9a574a17ad139a1663
theorem b1441:Impossible (0x10004300000000000000000000000000,0x218a6b3040210840000000000000000000):=k 9 5 8 0x186864b9aa4bbd530cb1e2cca30546cc3285d4b
theorem b1442:Impossible (0x51000304000000000000000000000000,0x826b6040000000000000000000000000):=k 9 5 9 0x1d905f28c9f75a62c1856ac0c864eb4801f31668b27c8583b5c61582c0debab
theorem b1443:Impossible (0x11000304000000000000000000000000,0xc26b6040000000000000000000000000):=k 9 6 11 0x5b4b0d1acd1a7b469107cc56e88602e011158f305100a20f9ed220ed745bd59769d24428f9996c9448b31daf4e339b243b62b1182758381a2612444e3d08dc6b8c8b
theorem b1444:Impossible (0x400011000300000400000000000000000000,0x826b6044000000000000000000000000):=k 9 5 9 0x1ca041ae7c421e5d925ee587ca647dc681403dc9f26b
theorem b1445:Impossible (0x4011000300000400000000000000000000,0x4000826b6044000000000000000000000000):=k 9 6 9 0xf2c397482b978b44a9c8f4a7b580d8398eca133222e5fbc98940a1e7a35ca536f5c85603
theorem b1446:Impossible (0x11000300000400000000000000000000,0x4040826b6044000000000000000000000000):=k 9 7 12 0x626cf7c9f2d78b74933b23270e911e600b6fd134bce5215b5356cc06dad0b6775da619507c9f7a1bb5d9664f86a51173631496030c8656a59a374bb24b41bb58666bc49d69b5c96a7cf682bc80783
theorem b1447:Impossible (0x11000300000040000000000000000000,0x826b6044000400000000000000000000):=k 9 6 11 0x1b67890d817bd40d019da86f646c8afd3791206093c19e41bdb634a6d0adaf2cab05516cd769f71a0509603
theorem b1448:Impossible (0x40011000300400000000000000000000000,0x826b6044000440000000000000000000):=k 9 5 9 0x56e9d868d30a64854d417c225a25de827b5113407cc96cadf230558b02b6b
theorem b1449:Impossible (0x11000300400000000000000000000000,0x400826b6044000440000000000000000000):=k 9 6 9 0x56891d30d5da14747cf53147503419e4fbaa4ebebd42b1640e6b15a25c326cc19e98ae52157b4c84c25f1c0cebd1a0d25a9c32d34155060d9c56198a3af6b
theorem b1450:Impossible (0x11000300000000000000000000000000,0x826b6044400440000000000000000000):=k 9 6 8 0x3e4cec93e27059f923a3c8ab5db085e83359af41a92d22ca8eb5e6c90ca1dc7e4b90a7caf2066364be4290ee33ca1de803418c19893
theorem b1451:Impossible (0x2050008300000000000000000000000000,0x836b6040000000000000000000000000):=k 9 5 8 0x42c04a1ad9e945ca91332ae13875a306be4cb83719ab07055f56692bdc132c9ab
theorem b1452:Impossible (0x58008300000000000000000000000000,0x20836b6040000000000000000000000000):=k 9 5 8 0xb9d28a6bcd288570e30f2c55818cab87ab
theorem b1453:Impossible (0x40050008300000000000000000000000000,0x208b6b6040000000000000000000000000):=k 9 5 8 0x253a782f1ef590d4a729d3cf98c4a156334f80b873085bd75669d27ae3c4b
theorem b1454:Impossible (0x50008300000000000000000000000000,0x4208b6b6040000000000000000000000000):=k 9 6 9 0x25a4b64b54d91566b0443f0b3305e06f92ae3e29125504f4b41ca4c6121e2b57257b558f4b7a7a78a63a90f84aa7af948965525e2d8f4bc5ea81bb3
theorem b1455:Impossible (0x14008300000040000000000000000000,0xc36b6040000000000000000000000000):=k 9 6 9 0x255ae197a227b91a26d7a4a784b5f555844c468b58f5922f06e600170ab441b8c154fc004810f3224a9201a6a3
theorem b1456:Impossible (0x440010008300000040000000000000000000,0xc76b6040000000000000000000000000):=k 9 4 5 0xbb77235ee78b64b1355bc9226c9518d3
theorem b1457:Impossible (0x40010008300000040000000000000000000,0x4000c76b6040000000000000000000000000):=k 9 7 11 0x15591962cd24450e01559be68809883404956d8b8e70b1fd56ced38762227dfa9e3f5668a3cacb2c81069a53dcb15a707d588e66b13d707ca160f56694484a17d4234db430b43e74bf2cab
theorem b1458:Impossible (0x4010008300000040000000000000000000,0x400c76b6040000000000000000000000000):=k 9 6 8 0x1b3a5a3176af255a3c1b674b6bb255e5d5a3118ab0138918dc3817576a34d0c5a8df204ac60e3
theorem b1459:Impossible (0x400010008300000040000000000000000000,0x440c76b6040000000000000000000000000):=k 9 6 9 0x8684dd256f6309a9b58b51c28138d52f912e83d541fce53a7f0b2766b9f1aa6c9e9e0f329b5ef3278e73a4ecde823
theorem b1460:Impossible (0x10008300000040000000000000000000,0x4440c76b6040000000000000000000000000):=k 9 6 10 0x1d2a71a63c93c046540a55a384cccb856674dcf011ba4415765c0d521219763bce449f56ca65f8ee242afb3a7da11ee74b4133af1aea9167fd874ed3a71190dd055d9783
theorem b1461:Impossible (0x400010008300040000000000000000000000,0xc36b6040000040000000000000000000):=k 9 6 9 0x1095398708725bfc41bc5643476763dce94041196192db1f8d1432f5a4e34533c69a4a34da631ad1486f1f43ac9d603
theorem b1462:Impossible (0x14008300040000000000000000000000,0x4000c36b6040000040000000000000000000):=k 9 6 8 0x17973a884c3841a6d7a8115e309a4a6354872828e140e3050e2d50c180ce6f050606b
theorem b1463:Impossible (0x10008300140000000000000000000000,0x4000c76b6040000040000000000000000000):=k 9 5 7 0x1d3141dd82e4023430e091c7095aec784ed623
theorem b1464:Impossible (0x10008300048000000000000000000000,0x4000c76b6040100040000000000000000000):=k 9 5 9 0x64cf82fa9f1ae4c9a3612906d894e3803d48d6b926f05a700c2d3a7d21ae2b
theorem b1465:Impossible (0x10008300040000000000000000000000,0x4000c76b6040108040000000000000000000):=k 9 6 9 0xd314637c52c33ec9d6e9dab1e2cb5c997c129e48d34a60331b293261ca76ff04ce2b11c353579a4a7da66354f45e67ef2638e17115ab3
theorem b1466:Impossible (0x40010008301000400000000000000000000,0xc36b6040040040000000000000000000):=k 9 5 9 0x10aec754a69e8b4e8cbda84e8fd469cb325aa1c1d4b784b0d0b
theorem b1467:Impossible (0x40010008300000400040000000000000000,0xc36b6041040040000000000000000000):=k 9 5 8 0xd49ba57bd37c99caac193c5b666378f1a466cbc1e66e8634c9a722b
theorem b1468:Impossible (0x40010008300000400000000000000000000,0xc36b6041040040040000000000000000):=k 9 7 13 0x34c54b70e324d23b56b7062599ab0dd7a98b079113b0eef04ff0647a5958ea9dadd7f68cbe2a57056afe9e998d32c1c644be4a573a32fea25e07a0d349b874e1f39cade1c5260a643b7c9e9e0b2e72b7ed45661b
theorem b1469:Impossible (0x40010008300000000000000000000000000,0xc36b6040040440000000000000000000):=k 9 7 13 0x22f91815bd4e34db1dfc514538b9b1dd8bf4dad1388a967ebe455d4e71cc76d530e356a94a12e33db4c3e6c126ea95957835491f6a25ed6d998d52e38528a9398ae049ce686b41cc1a93
theorem b1470:Impossible (0x14008300000000000000000000000000,0x400c36b6040040040000000000000000000):=k 9 6 12 0xa7c057ae1204a770ece06dcd0e277c38860d5990d9e305a77b10cff114a77061064953da98c6b
theorem b1471:Impossible (0x10008300400000000000000000000000,0x400c76b6040040040000000000000000000):=k 9 7 11 0x1db093a3a72a7791779366b9360901654491cceb3afea75d8f122a5c69c6ad06f92232fea0bd7d96d5e8c13a0cda5b85f9c08d59d52b5e64c86b5f15c65af3a157b5fa8edaaf65eb210275f4a64d5ae4ab36763
theorem b1472:Impossible (0x10008300000000000000000000000000,0x400c76b6040440040000000000000000000):=k 9 6 9 0xd4b1f32c564f415b2f1d8cd442f1d6c9d446b95e6d59aaf2d6c8466dcc98a890c380c865869b747b42322ceba4c0326390d23e5263dadf209fac8fd189e2b
theorem b1473:Impossible (0x40010100300000400000000000000000000,0x836be040000000000000000000000000):=k 9 7 11 0x18d3e52a174bd598df2c12a7d53d2a4455dbb666b55cc69f23980d4e1b28bae11387a6437eba82a93aa94f6b64c172d1e25342e2bf1ac9726cb588b3e096e6a5b258373cb92d92fb5818e48884b
theorem b1474:Impossible (0x10100300040400000000000000000000,0x400836be040000000000000000000000000):=k 9 5 9 0x2bbba7fbdd87cda39b6c3ad12ecf0a4c13f7c04592f08582ddae2b
theorem b1475:Impossible (0x10100300000400000000000000000000,0x400836be040040000000000000000000000):=k 9 6 8 0x37277a9066ede8515896e77244e13a3da3a6c9b02c8bc7baed5e29033b485159166cd96cad244a4cc6ad6654845f9456092212e4b
theorem b1476:Impossible (0x14100300000040000000000000000000,0x836be040000400000000000000000000):=k 9 5 8 0x91a0760810f09ab7e8faa150f74a0818674756e3
theorem b1477:Impossible (0x400010100300000040000000000000000000,0x876be040000400000000000000000000):=k 9 4 6 0x46824881975997732e13999136e979603
theorem b1478:Impossible (0x10100300000040000000000000000000,0x4000876be040000400000000000000000000):=k 9 6 10 0x74d9ec7c0d81a3ccc6d9615a2b826769d3bd6d52b1e64d721793019a96b93618d8e715c24471d7b16a7af627cb8d93e5956cf3d4a1f2e3b6603cca3a5b8c1a5d946c7ab2eb
theorem b1479:Impossible (0x14100300040000000000000000000000,0x836be040000440000000000000000000):=k 9 5 7 0x3a60ec594e9f0a9b600cc64b6ba384a16a3a9b395e6e3
theorem b1480:Impossible (0x10100300040000000000000000000000,0x876be040000440000000000000000000):=k 9 6 10 0x1d24430e9da5188d8a53b8567f9fcd8ea6af01914a31db09b667431ccd82e0f4e30add21353bab126db089892c71912511d13691331e66ebc4542746a3cca8b6e243a38d8b
theorem b1481:Impossible (0x10100304000000000000000000000000,0x836be040040440000000000000000000):=k 9 6 10 0x1193659dc5b781a55a52856cecf54eb6896074536ef4178676859e644ba9a19d1a46ce16e60aa049b160cc148b
theorem b1482:Impossible (0x14100300000000000000000000000000,0x836be044040440000000000000000000):=k 9 5 7 0x1cd360f7a5053620cc9fa6d845fa4b6910db91694f94212603
theorem b1483:Impossible (0x10100300000000000000000000000000,0x876be044040440000000000000000000):=k 9 6 11 0x21162774a84c66d9b8d811dc98c5ba60fa5b47c167635c9302ac091d2f3a53ae65cd6db990c3bac12c0644c92501a368598a58a0e7c4243b8cf3a73c80f68c6eb5ddc58c19893
theorem b1484:Impossible (0x60010800300002000000000000000000000,0x837be040000000000000000000000000):=k 9 3 4 0x1735ff248730b65b43
theorem b1485:Impossible (0x40010800300002000000000000000000000,0x200837be040000000000000000000000000):=k 9 7 14 0x8c81182971be1546bb4e84bea2cb0ea11a446482c2013e2c920cc3f8a090b8db3b658f92261ce0b4b7ca80ef45194045d97d6cb478fb40b85185274bca12e154680521ceac97eba182da1491262b4aac6ea34a086b17f41cccb
theorem b1486:Impossible (0x50800300002000000000000000000000,0x400837be040000000000000000000000000):=k 9 6 9 0x19912ea992d49d5b39cdb3836cb16d92276378fa06585c4eeb6ce9052f79221a84d4c479425a77590d0a12735f0d225121d669110e24df24c92d93a785210a58f1661775bd3
theorem b1487:Impossible (0x40000010800300002000000000000000000000,0x400c37be040000000000000000000000000):=k 9 5 7 0x4650f6a10a99bc69060eb2814ba524a0ceb
theorem b1488:Impossible (0x10800300002000000000000000000000,0x400400c37be040000000000000000000000000):=k 9 7 11 0x17975c135a9077253a4d516ea226fbbd4874959a4e88bd5d59ae1de54a07046922ce90ba581a74a51e6a4799ac4be5b35e219d2b2d1aecb32c92750ce53a12dd507f334c644b9acd3ea25f8c97eb851e0b48b8733491704f4dab
theorem b1489:Impossible (0x50800302000000000000000000000000,0x837be040002000000000000000000000):=k 9 6 12 0x64b045008a6ceeab9b2ea5e986d30ded11581b365c266374a020e1748d3d590deab66240392fd466a170b85c0a2d76b1c390b6312602ce9b792d97000cab41b65679cc0c2496032b
theorem b1490:Impossible (0x10800303000000000000000000000000,0xc37be040002000000000000000000000):=k 9 5 9 0x1da2096a0acfd6d4644480f07594087f06a0a6cb642b01a93c532e6c1180eb
theorem b1491:Impossible (0x10800302000000000000000000000000,0xc37be041002000000000000000000000):=k 9 6 11 0x79d213eea7214d4a4e36ab24fa2c1ea7f2f95127e5073a201c2a025fae8f6aecb751ef6370f7c89717a44b85f8beb01e2e1dab4481f0e4340e23327c344ba8f3756add6f12032703
theorem b1492:Impossible (0x200010800300000080000000000000000000,0x837be042002000000000000000000000):=k 9 6 10 0x1c93c85325ac347eb65a1569b00c0a769b0ac10c302228dff5a5364a500bb2429a3f5a2b0f0b11a75f564acf991261c62d58888f4b
theorem b1493:Impossible (0x10000010800300000080000000000000000000,0x2000837be042002000000000000000000000):=k 9 5 7 0x19680a3ae70e828b14d8625a0e62b5b264c06a4eb15b759168a920b
theorem b1494:Impossible (0x108003000000c0000000000000000000,0x102000837be042002000000000000000000000):=k 9 5 12 0x24d144d960737cc2ed6174196b0525ab0c494cb7769b17cdf2a462b0453cc934069a0
theorem b1495:Impossible (0x10800300000080000000000000000000,0x102000837be042002040000000000000000000):=k 9 7 10 0x8cc111326ef0671b7538445ca436a53c2067b4f56eb541988dbbc6815bdd418a580f54458ccb61b548896b6b6981349a44d6070e8236e88bc4dd12d22661d00adf6b52c937c61b2fdfb579a1a0e8b
theorem b1496:Impossible (0x10800300000402000000000000000000,0x837be042002080000000000000000000):=k 9 6 9 0x83748c6fd40f53c3658129a1a51974b6ae96ea68cb94b674869cbc5f0f36d16541689e3faacb9499603
theorem b1497:Impossible (0x10800300000002000000000000000000,0x837be042002480000000000000000000):=k 9 7 11 0x5e6b6c91d13998d56f47c9296892ac53c01900c98bf495e4bdb66b409a6798b3a07311a64c7b04e2a768d863679c97e5fe446c97e5ab5a64a0dfc0cdc232f29192d8bc1b24ace329525d5b2b93cf406dc1bc915763
theorem b1498:Impossible (0x10800310000000080000000000000000,0x837be042002082000000000000000000):=k 9 4 6 0x46b1f1b429a2ab3e5d251ec382
theorem b1499:Impossible (0x10800300010000080000000000000000,0x837be052002082000000000000000000):=k 9 5 8 0xa48f26aa6892eb000f06e5297137a83ba51b24ba48cdcae4bd255833
theorem b1500:Impossible (0x10800300000000080000000000000000,0x837be052012082000000000000000000):=k 9 6 12 0x5a7155985036a6d92e581cdb29462e5294d275aacc27106dda4a6f903dd697c3d4f1e24948ce976598d602b6eb89a2469e2c07438db7c81a3b7c1623
theorem b1501:Impossible (0x80010800300000000000000000000000000,0x837be042002082080000000000000000):=k 9 6 9 0xf564dd68c96c956297690e5e6498bc5c2e014d0128531648c839fb3c1b25f2c41ce0a33495661425a64c3f668adf6b24c5cf3118215d8982b20bcb
theorem b1502:Impossible (0x10800300000000000000000000000000,0x800837be042002082080000000000000000):=k 9 6 11 0x13b558c7da9aba75a1c564158d12641de76ab782a2d122992dac29e0c7687052f992d8b0dbb4230dbb5e596476c96c7a2559f558d1215c3987f22a25b634510b5a0a1cf3
theorem b1503:Impossible (0x214000b00000000000000000000000000,0x83fbe040000000000000000000000000):=k 9 5 10 0x2db8911a52a6498eea7423c045d2e1e2c81ce673a006151e493a573126740ad663
theorem b1504:Impossible (0x8014000b00000000000000000000000000,0x283fbe040000000000000000000000000):=k 9 6 11 0xb6a25c6d9d10a20e8382cf01172a23038e192e1eab5c703fc812d7b279a3c9d38344cd0071d0f970817f88394cd6cb4346340f289371800663
theorem b1505:Impossible (0x814000b00000000000000000000000000,0x8283fbe040000000000000000000000000):=k 9 5 9 0x6cda707968c19bcc68971fde898bf28d459e3258cc96e33264a1b5038dab
theorem b1506:Impossible (0x14000b00000000000000000000000000,0x8a83fbe040000000000000000000000000):=k 9 6 11 0x39b248e0f952bd4c9450b394cbe6542d7d600460b4ea860c8b04e1fe0c9693ae4535f5aa56a800cc60b4070cd7cfa7358ac4a333b568b41c3180d1e18d3
theorem b1507:Impossible (0x814000300000000000000000000000000,0x83fbe840000000000000000000000000):=k 9 6 9 0x5e52f3604dcdb4495af33cb104d4e61c52d36c14f0881b4288962f0bd4b1f95a309a75a9f198c472a6c2532f6c1271992dd4ef118b3
theorem b1508:Impossible (0x8014000300000000000000000000000000,0x883fbe840000000000000000000000000):=k 9 6 9 0x184c928e969de14e354c94288dc02a5743753bff223b48b37065aa7f22354b8e0b64d1c1709415d2da00a15ad3fc99451d6b463
theorem b1509:Impossible (0x14000300000000000000000000000000,0x8883fbe840000000000000000000000000):=k 9 6 10 0x1e4f3c54333d4d8a92fbcc22459ad66b04b405590af2b09b0a15d1dd2e058632b5a7aed458b7e50d3
theorem b1510:Impossible (0x10000300000400000000000000000000,0x87fbe040000000000000000000000000):=k 9 5 7 0x166ba68fc399754a4bb2d72a7993a532405dbe7cab2ceb
theorem b1511:Impossible (0x10000300000000000000000000000000,0x87fbe040000400000000000000000000):=k 9 7 12 0x96d9cf301b307d293ecb166793196d39b632db624b8ace6890eb84b5eac8cb016775c27829c52caa702ead59f58a6cf80b98adab84ab2c07200b315a635cc5180af070850a54eacd4b
theorem b1512:Impossible (0x2800100302000000000000000000000000,0x926b2040000000000000000000000000):=k 9 7 10 0xcb19b2f743b58b839603a5fbc720355a659d7ea8db346c9af149e2713f5b282439cd00e94ca4625826af5eea5d95db8a439b29091e274c46cac772e2b85954e3917364b8dd61bbcd2666580db115833
theorem b1513:Impossible (0x2008100302000000000000000000000000,0x8926b2040000000000000000000000000):=k 9 5 7 0xb904f8cd6f801825deeb8cdd3960c1cc2f9a1980e08e2b
theorem b1514:Impossible (0x2000100b02000000000000000000000000,0x89a6b2040000000000000000000000000):=k 9 6 9 0xa4cbc01dd6d109e2bb5fa266e615c8cb22c15ab05019d74af7832b55fa91665835444ecda9f6897972f0fc00d49fab9e240391033
theorem b1515:Impossible (0x2000100302800000000000000000000000,0x89a6b2840000000000000000000000000):=k 9 5 9 0x17224ea347a1380ed7c170eb853a7a13c572b199608e8105260c
theorem b1516:Impossible (0x82000100302000000000000000000000000,0x89a6b2840800000000000000000000000):=k 9 6 8 0x791a10c74ba2659ced40944d8b99b447502fe00e0c1a6a311b14eae3c45057091279af581320c3
theorem b1517:Impossible (0x2000100302000000000000000000000000,0x8089a6b2840800000000000000000000000):=k 9 6 11 0x850a1a32db28a0004e5215ea34c06f803891d0d70a62f72c4c3fae6682a411a24d46c8f181046c5663249d19ff4d54acddca29eb9109aae440cd8643
theorem b1518:Impossible (0x3000100300010000000000000000000000,0x926b2042000000000000000000000000):=k 9 5 10 0x14690d200cdf6a11050c4a37b20ceb9a8db2ebc721232d813b4ba8318bea32d93d4e3
theorem b1519:Impossible (0x2040100300010000000000000000000000,0x10926b2042000000000000000000000000):=k 9 5 7 0x44a2416d98572920c2121582c9133464f12d8b
theorem b1520:Impossible (0x402000100300010000000000000000000000,0x10d26b2042000000000000000000000000):=k 9 5 6 0x5ac6479a8d9af1203bdacde94073475a8daa0489c7680d99258d3
theorem b1521:Impossible (0x6000100300010000000000000000000000,0x4010d26b2042000000000000000000000000):=k 9 5 11 0x219244786ab443affa7ace813d50311eafdf073a62d19adbc2b
theorem b1522:Impossible (0x2000100300010000000000000000000000,0x4050d26b2042000000000000000000000000):=k 9 6 11 0xa656ded6e0d32b66f411ee6009fa82a4b44850872d1baf7219e1b33d59244b168911a276bb2d76b979c33f7b142a8eaccba9ac7b8ceb
theorem b1523:Impossible (0x2000100b10000000000000000000000000,0x926b2042010000000000000000000000):=k 9 6 10 0xa93652d90e4cf7a3acc6bd0f22b52e402f4b572c4a28060b0a9ee46c02c1606eae7a900c198e592a14b441bb8e4b
theorem b1524:Impossible (0x2000100310008040000000000000000000,0x926b2842010000000000000000000000):=k 9 4 7 0x21773f5ba81c46960aaa013827e969503
theorem b1525:Impossible (0x2000100310008000000000000000000000,0x926b2842010040000000000000000000):=k 9 6 10 0x5e5b8cb4e8996cc469b3a9b1b6a900e9dd6934e80dea999516cc66b778ad4b05ba40470f5d54b96ccd6897995da74fd749b9c562314a50a6ebf481c89cab0dcb
theorem b1526:Impossible (0x2000100310000000000000000000000000,0x926b2842018000000000000000000000):=k 9 7 12 0x8db23a59a7515c24ebeb0da04259d75497fdce05391e170152819aa40619001c52cc7190252daf540b54c6234c01296d6a30da24dda745e739daea5b0d49828acb7dae32a7b8426eae73afb9d2522502a2f5e297b98292d868953d4623
theorem b1527:Impossible (0x6000100300080400000000000000000000,0x926b2052010000000000000000000000):=k 9 6 9 0x1b951a4dbf85cc73e2180396eaa0952ef2cccb80187eaa7d57ad70e9cd3f5dc9d556742e373
theorem b1528:Impossible (0x2001100300080400000000000000000000,0x40926b2052010000000000000000000000):=k 9 5 10 0x146d29d006655351a74bcfd5cb3ca7762d3d08431619e53ba91668f08734f19ac4b
theorem b1529:Impossible (0x10002000100300080400000000000000000000,0x40936b2052010000000000000000000000):=k 9 5 10 0x51b6b6c8e948ccaa7eaa4662f351af4c7681ce9cb04c80044199ac4b
theorem b1530:Impossible (0x2000100300080400000000000000000000,0x100040936b2052010000000000000000000000):=k 9 6 12 0x2225890075ced60dcc4df73a4d365a24499a01d73e6789d1a43890f00a4f17ae038d97b3c149dcd0e576ae4d392ede1c3006bb686d535e5968b54d76025813
theorem b1531:Impossible (0x20001003000c0000000000000000000000,0x926b2052010400000000000000000000):=k 9 5 6 0x530dd96c322b04a979a78d96c5e2b5798ad9a7c324cd17839f1aad8aceb
theorem b1532:Impossible (0x2000100300084000000000000000000000,0x926b2052050400000000000000000000):=k 9 6 8 0x8bd220cceb92156cfd5ab14a82209152a08875a8d3aaae95b1709ae7854896940a5c8af0759d3
theorem b1533:Impossible (0x2000100300080004000000000000000000,0x926b2052054400000000000000000000):=k 9 6 11 0x1ad64b77ba5734a06ecc59a0395a8d7309b799a69545a3075238fb24400b98968be40edc3a38fb2279733add579e3
theorem b1534:Impossible (0x2000100300080000000000000000000000,0x926b2052054404000000000000000000):=k 9 7 12 0xbcd51d08d0095ae57227e0d6ad39a51ad4be13559d7735a8b86b439d29d311a5c4af128509aa755a935e6134e935c56a92d954ae7737878d9297ea6a0e1d179be6c3571d40013f05caaecb579dcdb6695c26f3d4d4bced955b33
theorem b1535:Impossible (0x2000100300000000000000000000000000,0x926b2052090000000000000000000000):=k 9 6 11 0x149d3e92090c940216c39c89d8e81488f0484d96c0cf20c17018b45b822d5a908020d102fab
theorem b1536:Impossible (0x2200040300010000000000000000000000,0x927b2040000000000000000000000000):=k 9 5 9 0x91c54818d73c55fb18099cc88685d5ccda219d8bc733d5a13
theorem b1537:Impossible (0x2040040300010000000000000000000000,0x2927b2040000000000000000000000000):=k 9 6 10 0x3972f426244bfcb8928a89ac12986d203412d8b59a641bd12241e639921248ce848ab69a2cff38d93c2c502dab
theorem b1538:Impossible (0x2100040300010000000000000000000000,0x2d27b2040000000000000000000000000):=k 9 6 9 0x61b09faf6da120df4f27d5c26498b165a871c8c6a5bba135cc33e88e6481956c34d48765f1c2f102dab
theorem b1539:Impossible (0x2000040300010000000000000000000000,0x3d27b2040000000000000000000000000):=k 9 6 10 0xf9756acbc39b27182b4860c8d0181101e66305180454678bdaa86f9f3c946512c595684e12c7fdfebf901ea62bead9257c9453272b0209703
theorem b1540:Impossible (0x2800040310000000000000000000000000,0x927b2040010000000000000000000000):=k 9 6 11 0xf506eaa35ce84b849921234cebeb2eeeb2aabf2502d71d1c36b9d2839ba8935266b64986506d32e3c2ee84c2b
theorem b1541:Impossible (0x2040040310000000000000000000000000,0x8927b2040010000000000000000000000):=k 9 5 10 0x18e22cca8494815c90a9e6793a15291b9f242b0b35c5cae572f62c0b
theorem b1542:Impossible (0x2000040310000000000000000000000000,0x8d27b2040010000000000000000000000):=k 9 6 10 0xa4c2a17e2c16b50910d9280161a170af94819c142789d316f5829787116ae0c742f942a721cd8b050ef95ce4869775d22700e24c38635274930434c50d1105461098d3
theorem b1543:Impossible (0x2000040302000400000000000000000000,0x927b2050010000000000000000000000):=k 9 5 10 0x959533f0d26eb6a8ce9424c3814c931d4f5f2428b990d0ef431a043479cb7318d3
theorem b1544:Impossible (0x2000040302000000000000000000000000,0x927b2050010400000000000000000000):=k 9 6 11 0x6267e10b1013288e146a6aa4de8ebabc2c72a714957a52f0e093653a72cc74a24753b689d48695ee52fe1b0d19acd4da95824ce64259d7001f2995925e74f91a7ae1b73
theorem b1545:Impossible (0x2000041300080400000000000000000000,0x927b2052010000000000000000000000):=k 9 4 5 0xadf0f980b4e268737a
theorem b1546:Impossible (0x2000040300080c00000000000000000000,0x927b3052010000000000000000000000):=k 9 5 8 0xe57245100cba90cb9d2cd1c25697d9a84b4dd69d049a93
theorem b1547:Impossible (0x2000040300080400000000000000000000,0x927b3052010800000000000000000000):=k 9 7 12 0x2689152b412dc80294a8eb90aa3c8ad520480ea432e72a7404d53adaaa1e93e5cbea88474aa5a7734137cea8e824d49c2452473ac53d4b4df224deba530f8f715a6cc07a4af8a4264346b813a90e0173a57095a4a3ca8930e3e569a9315ea20f5cb3
theorem b1548:Impossible (0x2400040300080000000000000000000000,0x927b2052010400000000000000000000):=k 9 6 11 0x312194bd36c03a625864080625cc54684129e3004b69b03eb2adb20046c56262beb1281b160b4ca0e0403ab41bc42a34dab
theorem b1549:Impossible (0x12000040300080000000000000000000000,0x4927b2052010400000000000000000000):=k 9 5 6 0x94908a95c2507ac693287d2a5f43154bc39a93
theorem b1550:Impossible (0x402000040300080000000000000000000000,0x104927b2052010400000000000000000000):=k 9 7 12 0x1536af5ca73c4a56f9c3d190049e4dd50641e29b121312ee34d6619ebc4690c3234c49e130cca867c9cb3c41935b00e78a9312e62a34d06eb04ba91d0aab98aa312b7a739d280f3469c40ccb923
theorem b1551:Impossible (0x10002000040300080000000000000000000000,0x4104927b2052010400000000000000000000):=k 9 5 7 0x327ab7255a28cd5464d34dabcdab69aa7b4d12699b9a8c12734da68975e7a9aaebce546695a93
theorem b1552:Impossible (0x2000040300080000000000000000000000,0x104104927b2052010400000000000000000000):=k 9 6 8 0x69b53539a93932d6a5e7597a0615e8d518b69b59b2767aed866bb6c803527cb220e8346a401754ead2b
theorem b1553:Impossible (0x2000040300000000000000000000000000,0x927b2052090000000000000000000000):=k 9 4 7 0x7ca1193f785750940df2f344f8185033
theorem b1554:Impossible (0x2001008300080000000000000000000000,0x927f2040000000000000000000000000):=k 9 6 10 0x1a4489c0bc68b5e55cfc0559a70aa9ea249e6dc3a6a94469a4d21b16ea179009b2dd18a9a6dc1a623
theorem b1555:Impossible (0x2001008310000000000000000000000000,0x927f2040080000000000000000000000):=k 9 6 9 0x7ac503048ebcafb2781ddc302acf385049efea15037506e4358073900344b7362d36b2607196221c2c415b258623
theorem b1556:Impossible (0x2001008300000000000000000000000000,0x927f2050080000000000000000000000):=k 9 7 10 0x1a6faad04bb4a05015c4d5ae1dcf2a36ae468501f08f33ccf30362ed28c4d3a433c20e6e579bccd362cab95ab5df6d1309a1ce26cd2498b75f3a5351133ca8c478b07e664bef81c2c11d6e3
theorem b1557:Impossible (0x2008008300000000000000000000000000,0x937f2040000000000000000000000000):=k 9 6 11 0xd920df14a20c9c31b3e72ab2f0775a9f3ca7cf836bd19a2433e79ae0cab067a35f3e33adf209576913c3d5a4debf38a70ac10ee55e0e144e5409b0c9c07223061598e2b
theorem b1558:Impossible (0x2020008300080000000000000000000000,0x9b7f2040000000000000000000000000):=k 9 5 9 0x22b5e0326d020778d233c7594634d000ccabc50ae2ee1e4994324801e08fae2b
theorem b1559:Impossible (0x2020008300000000000000000000000000,0x9b7f2040080000000000000000000000):=k 9 7 12 0x1d4e823ce77be4289825e772456c9120a8a0672378a46d7399830cfbe1eafc6d5b24ab556a3bc5680c320cc33142649df23cc18022b64957e58adea7c8d23026f5357e392250e3115763
theorem b1560:Impossible (0x6000008300000000000000000000000000,0xbb7f2040000000000000000000000000):=k 9 4 5 0x329576412159560d1ebd10afcb
theorem b1561:Impossible (0x2000008300002000000000000000000000,0x40bb7f2040000000000000000000000000):=k 9 5 7 0x1d49907e2d26898b21e2b0f158f2640e52ddc07ac0d26e1d26a51d64cfab
theorem b1562:Impossible (0x2000008300000000000000000000000000,0x40bb7f2040002000000000000000000000):=k 9 6 10 0xc60754678f2101f3e5d17ca4dfaf9512c29f3e5caf905f6392da6a5ee52ac354ad762303936073f4b0ec6296115f080465840fcb655bec3922b161374bb32562061ccc60cab
theorem b1563:Impossible (0x22801000310000000000000000000000000,0x927fa040000000000000000000000000):=k 9 4 6 0x6d5232dc65031e506d06e02498b
theorem b1564:Impossible (0x2801000310008000000000000000000000,0x200927fa040000000000000000000000000):=k 9 6 9 0x8c27ef34a93462b4b098e64bc987347c297c6224cfea861b54b997f1a9facd2e44cceb95302dc729460998e4c7d723
theorem b1565:Impossible (0x2801000310000000000000000000000000,0x200927fa040008000000000000000000000):=k 9 7 11 0x7ac240633fcb0c608f1350e51f63b4c8895be0e987636838cbf70b79aa4c87331e3385706369a931cde5c604897261ea57914e5959a5c8c7f5b2d63988c917ce1b014e6873527458b3
theorem b1566:Impossible (0x2009000310000000000000000000000000,0x8927fa040000000000000000000000000):=k 9 5 8 0x62fc0e50931c24e8041749027e50286105c5b2d1a743
theorem b1567:Impossible (0x2001000318000000000000000000000000,0x89a7fa040000000000000000000000000):=k 9 4 6 0xe748c02a8e791252033
theorem b1568:Impossible (0x82001000310000000000000000000000000,0x89a7fa048000000000000000000000000):=k 9 5 7 0x441b9950468e640c51a2e7a21cc18c3150063
theorem b1569:Impossible (0x2001000310000000000000000000000000,0x8089a7fa048000000000000000000000000):=k 9 6 11 0x34a501f1933d45040504cf204fd4380df39c6608ca87d6390da0c72104361de588ca123cfd7d629c8cb758a721e679125203321e31415879e629b2d8a266028663
theorem b1570:Impossible (0x2009000300400000000000000000000000,0x927fa050000000000000000000000000):=k 9 6 10 0x119a04ab40e452818cb68e40b9666a207255a24a1cf1a93257224a00282e2daba2c330408f731ad6792294c242b1e69b686a3
theorem b1571:Impossible (0x2801000300408000000000000000000000,0x9a7fa050000000000000000000000000):=k 9 6 10 0x56413e14bf29973a8afac3685649b2dae1668724a8a798821bcbf5a908997ee54488726ff44aa4c28c68aac57f7a3e149854d3
theorem b1572:Impossible (0x2801000300400000000000000000000000,0x9a7fa050008000000000000000000000):=k 9 7 11 0xac9331a0a4ef315e80243fac769322b8eda18572b64b1b95fea1cc6f192fd827880467c6b4d49faa9314998b3c498b1c75dcb53bca5de43390358f38beba2c13e70489c59792ac998a988c8f711fd689109c0ad6b
theorem b1573:Impossible (0x2001000300c00000000000000000000000,0x89a7fa050000000000000000000000000):=k 9 6 11 0x211179d2f13f58205e113e97f42a20c63ce2699e500b61d2c39cad13a831d0e102fa52b44e67518cc102fa42cc540be93179951f59963b4381340f25c16c99ee6a4cdd4af0181033
theorem b1574:Impossible (0x2001000300408000000000000000000000,0x89a7fa050800000000000000000000000):=k 9 6 9 0xf2601864bb64051832fad54578b483982635526610103305401e6590d3690d0ae7689f088743
theorem b1575:Impossible (0x2001000300400000000000000000000000,0x89a7fa050808000000000000000000000):=k 9 6 10 0x59a74278b1a82888493211de48934a7c4d17c904ea2ba80ac69a584da232d82e14034c86a80ae86a926e79c2c08ebe652838249a1573b6f224c38a4e76d14d4244a6988c8663
theorem b1576:Impossible (0x402001000300080400000000000000000000,0x927fa050400000000000000000000000):=k 9 4 6 0x1c91a5ad8ae15de6581c7a5acf21c5a1ee43
theorem b1577:Impossible (0x2001000300080400000000000000000000,0x4000927fa050400000000000000000000000):=k 9 6 10 0x1795065f5355ff1e2a2ab1d76b694cbd56fa6cd3d4a8c06fb7483355ba2f899a59751a33d9ae42a8ad537cd49b33c80e2b10a8a3adcb3cd76262cdd1be3ba790c9de579f2d9a2cd6e7158f3
theorem b1578:Impossible (0x2001000300084000000000000000000000,0x927fa050400400000000000000000000):=k 9 5 7 0x114bfc4ad120012e1217909563f1de3ed26655c0c08eb
theorem b1579:Impossible (0x2001004300080000000000000000000000,0x927fa050404400000000000000000000):=k 9 5 10 0x251aaade7862a44b7daa71a12da20d262914e34242cdd569a5673448ab
theorem b1580:Impossible (0x2001000300080004000000000000000000,0x927fe050404400000000000000000000):=k 9 5 10 0x109d269e744c895d513295545e64912d9297954a8960cef2471abc9540ceb
theorem b1581:Impossible (0x2001000300080000000000000000000000,0x927fe050404404000000000000000000):=k 9 6 13 0x2949275cad3a0d5e4c9c64e8f4ef24dbaa2565b4292f2a3a066ebd9c4d1c39f79910867d92097dd3ac8f3c624a4c5609e6f668615e28de744103752bc8675af3
theorem b1582:Impossible (0x2801000302000000000000000000000000,0x927fa050480000000000000000000000):=k 9 6 9 0x125a6b978d96b4df1c668f866bce954b8014ad233724ac727463e24e8b36461ca2d542838c58a438745ac46295ee736ebb9b1535d9344dd69d3118a6558b72ceb
theorem b1583:Impossible (0x2001000302000000000000000000000000,0x8927fa050480000000000000000000000):=k 9 6 11 0x46410ae899c84813882838c311ac5e9feb47c25483ccf279d2c19b2d454875c5b1c72c00982c70ae8795f246815b590d139d028dd487495b2d13a50f304480bc651bfd7a4658316b
theorem b1584:Impossible (0x2001000300000000000000000000000000,0x927fa052480000000000000000000000):=k 9 5 6 0x628811a2aa3d2c46d0cac12a05b45b2dcae06198212f74218b
theorem b1585:Impossible (0x2008004300000000000000000000000000,0x937fa040000000000000000000000000):=k 9 7 12 0xfca264f1850e72f09b49b26d3f1b5739aac1a1cdc846a5655d29d48a5b3f06c11c9459394d0dab3ccdf04e4e28460b572b9b2e04e53e36ad72d7f852769f385715393a0a4cee59578386d90911fa800615763
theorem b1586:Impossible (0x2020004300000000000000000000000000,0x9b7fa040000000000000000000000000):=k 9 6 11 0xd3634910602d5817e5e55a013e6516cb6cbf0f18315ce6726cfe80551566355fa16ecb44a53f598e078aca1cc44014aafd10eb69b1d6b739628d578e8598f2b
theorem b1587:Impossible (0x2000004300400000000000000000000000,0xbb7fa040000000000000000000000000):=k 9 5 9 0x5cd23d0e542daf9c80cce2b402d7cb19a2d680f03
theorem b1588:Impossible (0x2000004302000000000000000000000000,0xbb7fa040400000000000000000000000):=k 9 6 9 0x252ea05f882b2b8c92b0dd5018d410ed48f19756181342e144b950809b25ad6ea80cb831940703
theorem b1589:Impossible (0x2000004300000000000000000000000000,0xbb7fa042400000000000000000000000):=k 9 7 13 0x16684d6bc0277522ae1e2d5009a096335d569cd0475932f6b35e29b70672b6e82403acd5695fe4a908ca524c6acebe59bccab22480c9ca5ab3cd001f8c330a0545031ba654a69a894c9990308740c6e3
theorem b1590:Impossible (0x2008001300400000000000000000000000,0x937fe040000000000000000000000000):=k 9 6 9 0x798602145565d2851923205cabc596d58ad652ac19822be304abb3e01d62aa7ebc5855190ae2b
theorem b1591:Impossible (0x2008001300000000000000000000000000,0x937fe040400000000000000000000000):=k 9 6 12 0x3cf1d4b52bc8625026ab295973278d49e2833a5526a44ea56582d81b90eb59bc0ea2b35f3a97062cde115c275be542973a118b3c55259ae4a51582d83d9451d62b7d4ab06763
theorem b1592:Impossible (0x2008000300000000000000000000000000,0x937ff040000000000000000000000000):=k 9 5 8 0x1e3a252bf02aa5c7800cf2cb68a509072a05ead1f1525e1294783
theorem b1593:Impossible (0x2000001300080000000000000000000000,0x9b7fe040000000000000000000000000):=k 9 7 10 0x3b7ce947559265d0492f3ab67e91e55e19a20642b4e76a6c0641f86d15536e256bccf3f413c1579c27c1d6a582a5782a39ba4df28539eaa1ad3bda65ecfc6cbf25464ee9ded12fc1d72a2781e1360e04a261ce947b8905623
theorem b1594:Impossible (0x2000001300000000000000000000000000,0x9b7fe040080000000000000000000000):=k 9 5 9 0x957581a02aaab48739562e768d02b2f54d1ec503b53bfab11b272846f56e3
theorem b1595:Impossible (0x2400000300000000000000000000000000,0x9b7ff040000000000000000000000000):=k 9 5 8 0x6df04cf3eb297f91b3e532a5fbcca06a58294458ad90ce6922dab
theorem b1596:Impossible (0x2000000310000000000000000000000000,0x49b7ff040000000000000000000000000):=k 9 6 11 0x220cafc2b40033198299e85904ccd747c781c08d4aef2a46c2edd0c5302a8d895acd14768c7964d0cb364adc3db9ca0331a51ab881893
theorem b1597:Impossible (0x2000000300400000000000000000000000,0x49b7ff050000000000000000000000000):=k 9 6 9 0xb340786a35702b5298bccb1256b3dcd1f2c5a784eb6d9e8f0d131d6d22ed48f924ade98a54a48120cc13bc44f8c06296ad6b11a3dc04267a2dcba2238dab47c743
theorem b1598:Impossible (0x2000000300000000000000000000000000,0x49b7ff050400000000000000000000000):=k 9 7 9 0xf4a770c9b049a4df125d52641895daa5fc08b04d5784aa38921962d623a511a95caf8a511be12bd27430ccb3188d0d32e7c1ae3c9d042d698ed1154fb41895ad62b5789911cadabc4bf4d52a92bbc9976a01e312663
theorem b1599:Impossible (0x409000302000000000000000000000000,0x20926b2040000000000000000000000000):=k 9 6 11 0x2add2607de59194a1c933524550c724df0f01a51445be488386c7ca811dd5289de6f5f4c3e616e5d96616a36df1d6bb3c24103
theorem b1600:Impossible (0x408800302000000000000000000000000,0x20936b2040000000000000000000000000):=k 9 6 10 0x180694dbe4e58e78e45650369b6404073caf7e306a92838e40c8cad08b8055e28584d9e1d8d7ac24a596d906639be617e225287032b
theorem b1601:Impossible (0x408000302000000000000000000000000,0x2093eb2040000000000000000000000000):=k 9 6 11 0x15a448a220367af24c288cc10e006469e56fb44e1dfaf1a422ae7387b3dc8a41a40f19a91408ae6b
theorem b1602:Impossible (0x409000300080000000000000000000000,0x20926b2042000000000000000000000000):=k 9 6 8 0x69c22521242140b0b52639b3c54eb90dab8489300cd0cd0dcb75b04945e655c2582f2694419abc9e3963354623
theorem b1603:Impossible (0x408008300080000000000000000000000,0x20936b2042000000000000000000000000):=k 9 4 7 0x26b5e2056a9319bb4f109a34fc6cb62b
theorem b1604:Impossible (0x408001300080000000000000000000000,0x20936ba042000000000000000000000000):=k 9 6 9 0x1ab0922d294bb67eb14a7e719b958cd8e623bcad1178fda70d17795e58f1e53565dd36f6c9a467072942a388d9600658619a208d7983449a2158cab
theorem b1605:Impossible (0x408000300080000000000000000000000,0x20936bb042000000000000000000000000):=k 9 6 13 0x34a9f6b9874d9e9aac469348f4aaa5263909b8ce3c168d39ca53a1fa654db85088dc067208aa979aa80aaba760ab
theorem b1606:Impossible (0x408000300010000000000000000000000,0x20926b2042080000000000000000000000):=k 9 6 12 0x4ca17464d66decf8e2959ca405026477f1958b923be385e34269b5c9c56535b562b66b68695272f1e54575739c3b90e646396ad54980cc46a338ce1fa4449acab
theorem b1607:Impossible (0x408000310000000000000000000000000,0x20926b2042090000000000000000000000):=k 9 7 13 0x1333c853ef0a80b9c2a1315aa415eae79d0e530118165b9e22235cbe9be679a531cd530ca34d520600b5cb2e70a84c7383aba191361ac3652828644df2843e4f3c2c7220b884d2c56f1f578e0b960c3e6f973f030405cdf31434426a3
theorem b1608:Impossible (0x408000300000080000000000000000000,0x20926b2052090000000000000000000000):=k 9 6 11 0x71bdc72e00c4232d65a21b9a4dd6113ba7ce8dfae6ba2d86f2bb0fba11abe5427d6b9a084ead49e361bd7a922b05b4742173
theorem b1609:Impossible (0x80408000300000000000000000000000000,0x20926b2052090080000000000000000000):=k 9 5 6 0xc4fd12a16278b949736ac1724da1ce0808ab
theorem b1610:Impossible (0x408000300000000000000000000000000,0x820926b2052090080000000000000000000):=k 9 7 11 0x3e55b852721cd01674e885d48272e48052e4815805d5cf3a19cde3dd6d97d6491a61a74d034d42397d494c1525619e3a1668908e5a0eaa191319a1dd062af0b8acc96ad325abdc89be558f9a2cb93cdf344f92ac7280b9d0f0b
theorem b1611:Impossible (0x2000000500800300002000000000000000000000,0x209a6b2040000000000000000000000000):=k 9 5 9 0x72a7b30c9c705b65dad8a05109ce749b3f5aa85382c72a582e88b
theorem b1612:Impossible (0x500800300002000000000000000000000,0x200000209a6b2040000000000000000000000000):=k 9 7 11 0x2c69240537e6e8d3209fd649fbf9bc110b24853efeae6e0b609a36b40413c26430c82db242450a07ccc92c981c13e2ec6bd2c848b245f582d42e2f4b0cc290167d4495232e85ab044523527a93491ee54ccd264a640f87d619b212f0b
theorem b1613:Impossible (0x2040400800300002000000000000000000000,0x219a6b2040000000000000000000000000):=k 9 5 8 0x10bca55ce458c51cd550f7a393eb11b402b61b8bbcf11ce1b13abd4b17a5bbcc4b
theorem b1614:Impossible (0x60400800300002000000000000000000000,0x200219a6b2040000000000000000000000000):=k 9 5 6 0x6986e2016daec16f8a6e4ac7e081c1385ca20ebd480c9c670743
theorem b1615:Impossible (0x40600800300002000000000000000000000,0x202219a6b2040000000000000000000000000):=k 9 5 6 0x14b6294b60b90c53c58b1d56b96d61ba8531ce5743
theorem b1616:Impossible (0x200000040400800300002000000000000000000000,0x202239a6b2040000000000000000000000000):=k 9 5 7 0x1cb49826cb05f5c8d818adc3ef03264e0b4b91bf9ebe8643
theorem b1617:Impossible (0x20040400800300002000000000000000000000,0x20000202239a6b2040000000000000000000000000):=k 9 6 10 0x19b5c0b7870a4296fd7d9fbe0685ccc33990ef63bb1efd21533c6696193260e00b60b34c1315f6c16c1f34c934502f9c1325bd42b499c37cd8fc864360413a892e414e29832fecd2c741743
theorem b1618:Impossible (0x40400800300002000000000000000000000,0x20002202239a6b2040000000000000000000000000):=k 9 6 9 0xeac42c34c1328b325e6719529104feba4d1d9499e4d8e4336582faf4b7cc13e88643416c1305bccd0b
theorem b1619:Impossible (0x440800304002000000000000000000000,0x4219a6b2040000000000000000000000000):=k 9 5 8 0xcab5cb2144c62e5459e321bb8525499f56a99ef00289425f2852724cc89ab
theorem b1620:Impossible (0x400800304002000000000000000000000,0x421da6b2040000000000000000000000000):=k 9 6 10 0xdcca88aa19345ae41942fe9e94b1ca5657891c8de24107d4d975ea0399e458bc10c4c172cb9bad9164b21ce79c32c8862669227d04ee5b5673752b4f76b9f34425a08f52a4c8b
theorem b1621:Impossible (0xc00800300202000000000000000000000,0x4219a6b2044000000000000000000000000):=k 9 4 7 0x1cba59b75285c58462d9215c13
theorem b1622:Impossible (0x80400800300202000000000000000000000,0x4299a6b2044000000000000000000000000):=k 9 4 6 0x19676cf742694d3428e5e2e708b
theorem b1623:Impossible (0x400800300202000000000000000000000,0xc299a6b2044000000000000000000000000):=k 9 6 12 0x52c3397972cbf1cdc00cb2624e6821385fa4adb9be4e6a8ce73ce668a508c3bcd5217e17972feb46779aa2befd1d772f04cd5e645c329fae66f96a23bd70c044a1853
theorem b1624:Impossible (0x400800300012000000000000000000000,0x4219a6b2044200000000000000000000000):=k 9 6 13 0x327b2558371c95eccfb2c463ed9d4dde0296d5535788caaf5472cccb24c6ae068b028a9a8980cde9f6640e42bb5754f9c2aa3e5b9a9643657290396ace6d57e3
theorem b1625:Impossible (0x400800300002800000000000000000000,0x4219a6b2044210000000000000000000000):=k 9 6 10 0x3ed6e09c16e0b3ca11a55a2d13b0da26e6a5dcdbca3325a7472dd6d139e2322c169a2059b2831899588d2ad26a9639aa171284116f4d52e48b60656735c8eb8b32a149d1cf46117e3
theorem b1626:Impossible (0x400800300002000000000000000000000,0x4219a6b2044210800000000000000000000):=k 9 7 13 0x526b6a98b500a1e74f2a48718b95167b3a487147f5c3a5ce757cbce779f20a78a2c8ca96ca0cc1f56c3439d782dc464134a7e7ab0ba5a1c82d2c72940af9459caeae86f369b9306690c7394f5ee644538b464069ae583f2bcf0bf1913
theorem b1627:Impossible (0x40080030a000000000000000000000000,0x209a6b2040002000000000000000000000):=k 9 6 13 0x6483e585fd3f49a2f04612b31486669a159717cb4494d861976f29e3b12078f94384306a80644de6931940700446d65217cf0bb18646b
theorem b1628:Impossible (0x401800302000000000000000000000000,0x209a6b2048002000000000000000000000):=k 9 6 13 0x6cc094d9077624013c21c815590d7ce1701cbbac1ebe53a5fd4001ae48993031afd2bc39a2309fa488e7af042b3f4864184534db3e76cbd31ab2f8b619e493a5b260683
theorem b1629:Impossible (0x400800302100000000000000000000000,0x209b6b2048002000000000000000000000):=k 9 6 11 0xccb1e891bccda29e621f24740698572c269b12b01d0e328de1658e5af04116bb7c192720336fac1c8822eab8673529eb9131e16c6f9600306759b0c2150703
theorem b1630:Impossible (0x400800302000000800000000000000000,0x209b6b2048102000000000000000000000):=k 9 7 11 0x332e7e6439a300460b60316ab63965dd5aa39e2470126fdf018b01a44fbf38a341de5b821786c01a9474106c5e124e86ce2649061b0e987fa446d3c27a4d96c9db7848c32a4fc906c3
theorem b1631:Impossible (0x400800302000000000000000000000000,0x209b6b2048102000800000000000000000):=k 9 7 11 0x2526798e4933d3c41c2d508019246b2581badfbc93d5b081e4a4f49d08969bcd6259531d6b9e09174dfebd49b7b2721c991898245f7375a820657b85c3c822d22fae9bcf196c9880917dcdb3c503da7e3
theorem b1632:Impossible (0x400800300110000000000000000000000,0x209a6b2042002000000000000000000000):=k 9 6 10 0x1cb874612d9e61fa461d226e590d73c96b9face4799d2c273d99d24b2e5b57cb1dd52dc0a35703528f472633647caaaecc2c99833
theorem b1633:Impossible (0x400800308010000000000000000000000,0x209a6b2042102000000000000000000000):=k 9 5 6 0x1d6b2679b2d1c3904b4e92b5e92236219bd5913
theorem b1634:Impossible (0x400800300010000000000000000000000,0x209a6b204a102000000000000000000000):=k 9 7 11 0x41a8b7c999821343991142968b7ca06b930664b496af0bf6ab50a7982d6e62028025305fb3c5a59cd0659044a4299a40743042894e39b56f9c67d408269a215905d4cb64c4825a694e93e9c01c825a6aceaa1bafa5cbc08c51a354f991e17e3
theorem b1635:Impossible (0x400800300600000000000000000000000,0x209a6b2042012000000000000000000000):=k 9 5 8 0x23008ba300285cd2e46c0d262d489379f1e6d5629266cf0e9d16492e6a3
theorem b1636:Impossible (0x400800304400000000000000000000000,0x209a6b2042212000000000000000000000):=k 9 5 8 0x32438a1b20dc03908ae6396bc078eb3c41ddc94173
theorem b1637:Impossible (0x400800300400000000000000000000000,0x209a6b2046212000000000000000000000):=k 9 7 11 0x4e78fd3cf25dd47aa1358b14a8db98e60b56b9ccdfaa2d95af32364980ccab25a4b60b2e7a994b0d0e413ea19bf5b5749c2805cfc7cb44c5fa6a72e57c4012fa9f347973c28c0644d7301488b14074922805cc6b
theorem b1638:Impossible (0x400800300000080000000000000000000,0x209a6b2042412000000000000000000000):=k 9 5 9 0x14a391c977aad4aeb1a11b77b73606b418ddc2883
theorem b1639:Impossible (0x400800300000000002000000000000000,0x209a6b2042412080000000000000000000):=k 9 4 8 0x996cbb20396dc1a6cb1f75a0
theorem b1640:Impossible (0x400800300000000000000000000000000,0x209a6b2042412080002000000000000000):=k 9 7 13 0xb2ac118439fbfdbd7e062904d86c1137d2e9385c064b7781ab54e5858e7eba53b2da2d8213d2499d2429e9405cbd186c110f546bbac2c4b1c92d73d861973fc62972aa52bad050c898a4b855e18e346b5882975ad3
theorem b1641:Impossible (0x800601000300000000000000000000000000,0x209aeb2040000000000000000000000000):=k 9 6 10 0xd9a1a4234c96b077973c7244236ccf216870595834504c5b8dd68ab8d019411cd066b2220afdd8d41a5bab336b88ea62c2c10bd8a8663
theorem b1642:Impossible (0x601000300000000000000000000000000,0x80209aeb2040000000000000000000000000):=k 9 6 10 0x1896017d258f499afeb33822dcc2d70b357595e2b912d328aebb719b0d00b7853c8e629a0cc7d5be4d42f01b65a0e08b99af4b
theorem b1643:Impossible (0xc01000302000000000000000000000000,0x229aeb2040000000000000000000000000):=k 9 7 12 0xd2c437a6588d42944a26211cd62913d539315d6eb795dbe171314ad5656fa20e754e55962f8bacda58949bcdfaccb227d37c9c325cf32c72735c8bf764c9524d3e2d8639a00ac1ca8b1cb1683
theorem b1644:Impossible (0xc01000300080000000000000000000000,0x229aeb2042000000000000000000000000):=k 9 7 12 0x1e702931a5267d53379a802b7c857d197235d9dae9774ee68304bb2d62c1e67afbcb1654e5a4dbcd126b11cf3a5bc95667aba21adf335d64af10a46cf56437c8520d79be7c1e406cb42986793afd5359e50743
theorem b1645:Impossible (0xc01000300400000000000000000000000,0x229aeb2042080000000000000000000000):=k 9 5 8 0xc964f8c01173cdd6cb7e829886b94b1f35f2b1e83
theorem b1646:Impossible (0xc01000310000000000000000000000000,0x229aeb2042480000000000000000000000):=k 9 6 9 0xcb58828f365b7ca918b99b9e120c255a7659f285d8b9988d1ac58fbac888279e16ab4820e66974a02120c7261ca6eb4143
theorem b1647:Impossible (0xc01000300000000000000000000000000,0x229aeb2052480000000000000000000000):=k 9 6 12 0xc6efc6820c0baffa446a16889839c67f4735037269d590cab0afcbe68aebc42b09078b43527044a3425d26d55d6218b
theorem b1648:Impossible (0x401008300000000000000000000000000,0x2a9aeb2040000000000000000000000000):=k 9 7 11 0x10a079142a0c16fa7abe521f978c560ef3d7b10dfca4331be49bc5590d02a0f3e12e424d43962c418f010f4b2525c2c952992e970dde830609d3c819600c7235b2dbee64c311ac7af30325cb4198c2b
theorem b1649:Impossible (0x401000300000000000000000000000000,0x2a9aeba040000000000000000000000000):=k 9 6 13 0xfc81615ad764a7154b74bb58a63943e55d50d402c5c28d0e6ebf2de6df04bb924d11c2bc72ce688d1b3446903167344f3598e15003f4f386c85a3c504f358b3
theorem b1650:Impossible (0x404008300080000000000000000000000,0x209beb2040000000000000000000000000):=k 9 5 6 0xf99c910876a79f1b0f10a1a20f544f42a50ac6b
theorem b1651:Impossible (0x404008300000000000000000000000000,0x209beb2040080000000000000000000000):=k 9 6 8 0x4275daa152c80adbaed46814a741c290d5221ad06ab1c6a1506858af861aa35a081c2bd6e3
theorem b1652:Impossible (0x604000b00000000000000000000000000,0x209beba040000000000000000000000000):=k 9 5 7 0x139122511e49118b7a54bd8843663915e3132d8663
theorem b1653:Impossible (0x404000b00000000000000000000000000,0x229beba040000000000000000000000000):=k 9 6 12 0xb5f2a594fd74b237532cc719102cc954f2553ccbd51bee9048c94c9b8cb6da99c58e01486c32da0b5c7359a8b1b3f7b8c6b8ca5115d64916e6116c0c4a56e341a161b66900d3
theorem b1654:Impossible (0x404004300000000000000000000000000,0x209beba840000000000000000000000000):=k 9 6 13 0x10aa9134067acf0f0ea65a644e5523c16a4b23167593a571288f25aadc7032dac4b588b32b7afd2c188af22aa4a9bd546b418a24224a9bc6900b335438d60d0b
theorem b1655:Impossible (0x404001300002000000000000000000000,0x209bebe840000000000000000000000000):=k 9 5 9 0x6ca1db2dc5e2951c818f28d70f029db44c52ac461e508c122d0b
theorem b1656:Impossible (0x404001300000000000000000000000000,0x209bebe840002000000000000000000000):=k 9 7 11 0x373e90e366ab62d48908e0649ca64d54288e0685a654f9488c978bebfc89e472357bca45982449425997534c8252abcccf1489c8b2bf4af0ab8a42ce6b1d28f30544c28e856a4311bd663
theorem b1657:Impossible (0x404000300000000000000000000000000,0x209bebf840000000000000000000000000):=k 9 6 8 0x129f223dd5a5066a34d3281ce2c75738b0cba533fd70384a9ea743dd266efdc9130e1506e385058a4198d0b
theorem b1658:Impossible (0xc00100302000000000000000000000000,0x209feb2040000000000000000000000000):=k 9 7 12 0x12a6dc4f17f5a6489d66b32c06daa0c06bb3f1299ad15c305e7793621ec3977464c72c2d5d9639aa1a67b8bad92e73241833cccd38feab5f083cc897e46c9541c42575dab863b151396ab68f7cf9196e04603
theorem b1659:Impossible (0x420100302000000000000000000000000,0x289feb2040000000000000000000000000):=k 9 5 7 0x627cff78a4870dfad6ba531ba81f4bc529781c0a59f2b
theorem b1660:Impossible (0x400100302000000000000000000000000,0x28bfeb2040000000000000000000000000):=k 9 6 10 0xb5708a61c089ad072a2e56e007e006a094fdec5e39c60146305a3921e56c9ca32d2ed44baa578c3319960e5881c88a2fab51b6762aac7c0011dd305adeb
theorem b1661:Impossible (0xc00100300002000000000000000000000,0x209feb2042000000000000000000000000):=k 9 5 9 0x29515a6233275d490f6354400fab252dcfb739f00ad539952c42644fbad8b
theorem b1662:Impossible (0x400108300002000000000000000000000,0x289feb2042000000000000000000000000):=k 9 6 8 0x756264a9e74eadf294e1a37af30438242d113a5316ad89eb15a25620f0247ab7c90f4b
theorem b1663:Impossible (0x600100300002000000000000000000000,0x289feba042000000000000000000000000):=k 9 6 9 0xecf2b5614035010cf247319aa1799448a8e84402b9491dabcac944ba2a9659a2bac3688d8b
theorem b1664:Impossible (0x400100300002000000000000000000000,0x2a9feba042000000000000000000000000):=k 9 6 10 0x5923b1c19af56c6f35068aa4e420069348a3686d02db82369a4d02115dba9a17896af57aa2462c72242301a2dd5562960eaa4e5d5a0d0b
theorem b1665:Impossible (0x4400100300080000000000000000000000,0x209feb2042002000000000000000000000):=k 9 5 8 0x4361cbaf1c8963962e13a22af3720af72c7b023
theorem b1666:Impossible (0x400100308080000000000000000000000,0x609feb2042002000000000000000000000):=k 9 4 7 0x19b6eb40c89762ecf3444
theorem b1667:Impossible (0x400100300080000000000000000000000,0x609feb204a002000000000000000000000):=k 9 7 10 0x2b48b587412e493a4d08d93ac3a3978e3f5bdf8a578241c485c8d05b85c0f69bcdc2766278ba1b8d0d78f5e278fc27640c26a1c00d3a2f55cb5578b4f55c97874ef225d49c98bd53a002294853d409ac47e3
theorem b1668:Impossible (0x400100310000000000000000000000000,0x209feb2042082000000000000000000000):=k 9 7 12 0x3e729f23358709ca0adf394f58d213035a6f9ca058e87bd7508d81e52d3c2dd7f3d4f5b2469bac0c89c2d2428c3aa1215a1399a052c6e5add7aa24418e4430d0b05b9434d468ba9969b5e8ec20ea03cae2b4b
theorem b1669:Impossible (0x4400100300000000000000000000000000,0x209feb2052082000000000000000000000):=k 9 5 6 0xc4bae1fab542342c1225085ebc4616f5822503
theorem b1670:Impossible (0x10000400100300000000000000000000000000,0x609feb2052082000000000000000000000):=k 9 4 9 0xd5364779a7afab7464d78e4a36684b
theorem b1671:Impossible (0x400100308000000000000000000000000,0x1000609feb2052082000000000000000000000):=k 9 5 11 0x42c97cd12a848f90e6b4cf2c14685b6408293c5a31111eb21a34df2c503
theorem b1672:Impossible (0x400100300000000000000000000000000,0x1000609feb205a082000000000000000000000):=k 9 7 11 0x64f53df8e90d37cb5217031a0152985c2c66f128e1ae685be70fa1038e6599cf135e25d5034bb4c2a138542e0617aa85dd58872242342fa946c358050e6a87242e2312628044ccb
theorem b1673:Impossible (0x440008300000000000000000000000000,0x209ffb2040000000000000000000000000):=k 9 6 10 0x45b84a97b7369f924d018341a4c802b6b9d8c56d770cf976399c34592db243e9205a5a28a17d5be606e3
theorem b1674:Impossible (0x420008300080000000000000000000000,0x20dffb2040000000000000000000000000):=k 9 6 10 0x214382d01de46b7c911051e09994ae64fad2689d8887e305a75c412d1d8b860bd0eaccb8a
theorem b1675:Impossible (0x420008300000000000000000000000000,0x20dffb2040080000000000000000000000):=k 9 6 10 0xe632a58355bf4656305bd5446955be7b1ad34a639ea217481f22b6eb2083cb15a24b5febabce6563a1aad4a50b0ec712bfd7cb037eb32826a3
theorem b1676:Impossible (0x400008300000000000000000000000000,0x20fffb2040000000000000000000000000):=k 9 4 6 0x35716a4c0a716321a1963dc6606b
theorem b1677:Impossible (0xc00040300000000000000000000000000,0x209ffba040000000000000000000000000):=k 9 6 10 0x31592eb8a6444c0680698e797ab12fac572266a99057833b1a227833cb64a1ec38f1753d5d0d62df2c4392aec74367960af05a6585d598c6b
theorem b1678:Impossible (0x420040300000000000000000000000000,0x289ffba040000000000000000000000000):=k 9 7 10 0x434cffcb97f90664bd782dcad220659290066c9b081f3e32143167f9f2ed6d6cec941fd688de834b07b95954d8cafb260cccfde2c32c878a641351bf8c56aaf9cab7c996aaf4764576364f520e8663
theorem b1679:Impossible (0x600040300080000000000000000000000,0x28bffba040000000000000000000000000):=k 9 6 10 0x11c28aecb8402868a17f48a17d52f564ced71283ebd27264ac9b1fde8549f3cd50e2b858262a4ed3c4cad86e8bf1ca0c822af962b2dbd5cad5fd19643
theorem b1680:Impossible (0x600040300000000000000000000000000,0x28bffba040080000000000000000000000):=k 9 6 10 0xca94e5d906629c56cd160cc16d042f380e188da25bf2690eaf48cb1664350bcbecb2c1216c4e3
theorem b1681:Impossible (0x400040300000000000000000000000000,0x2abffba040000000000000000000000000):=k 9 6 9 0xb5ecb121c580cd9307997065b18a95ec48f566365321668a6b37bb38b351610fd3672660cd0b
theorem b1682:Impossible (0x400000300000000000000000000000000,0x209fffa040000000000000000000000000):=k 9 6 12 0x7285716ea0b6a8fad1165810a34ba500c792d162de070801acaf14cf2245f154b416082a91fe58f5a528b305a40ab01e28332da948211741f4137ce45c5283a1b5663
theorem b1683:Impossible (0x10004004300400000000000000000000000,0x24926b2040000000000000000000000000):=k 9 6 10 0x48de3cc8fbc042d54250e3509400db9d2d1c6b8281fc40ee6a91f32270c9c293baf14a1d66831a
theorem b1684:Impossible (0x10004800300440000000000000000000000,0x24926b6040000000000000000000000000):=k 9 4 6 0x4d31a3444d012b8c93e4d4a3
theorem b1685:Impossible (0x10004800300400000000000000000000000,0x24926b6040040000000000000000000000):=k 9 7 12 0x634ca5b98d42e368732549aa38e71982728507086821c3e86d7191ac19be7997412c3e86e1038e3b1ae3ab0fe21666356838a3b58e0f72af1430196d4ee1b402071b10814b7710a38439b56898c80e324b547b582a0c688b
theorem b1686:Impossible (0x10004000b00400000000000000000000000,0x2492eb6040000000000000000000000000):=k 9 6 9 0x1286d05018d21688d20d51a71c0c9469f28b00bd2d9621480892a5e22b69ab45a8f6b
theorem b1687:Impossible (0x10004000300400000000000000000000000,0x2492eb6840000000000000000000000000):=k 9 6 10 0x4e769133cda64a0f0b3ced205a72b44905108998d4063754084134390371f27964197195a0d3da44856a3
theorem b1688:Impossible (0x10000004300400000000000000000000000,0x24966b2040000000000000000000000000):=k 9 6 10 0x3164f398135c2a7b578a4dc49a806d9d270a3c02c2dcc8843f4a920ec62fd48d803412fb35d879471ca8527a6b599501cdab019f3
theorem b1689:Impossible (0x10000008300400000000000000000000000,0x24966b6040000000000000000000000000):=k 9 7 13 0x75b2b3c21cbad928321caa03803454043522502eb8c80c69e6db6110c2d13bd80e0871a156544a3dadf3d90a122aa3981a715aadda0bcb28a8dc75729bbd0003ee34752185316d9dbc80eda2badab44d8da49b62480655833
theorem b1690:Impossible (0x51000800300400000000000000000000000,0x24966be040000000000000000000000000):=k 9 6 9 0x11b4398fd1928f1ea81f519826e30553f8db1e96097a413c6d76a671c3225b5b6b854e169e13a1f8d8c993d6465398b3
theorem b1691:Impossible (0x4011000800300400000000000000000000000,0x424966be040000000000000000000000000):=k 9 5 8 0xc4b6ed35da436a8bf1b8442f1dad1139a2820e1332280e3
theorem b1692:Impossible (0x11000800300400000000000000000000000,0x40424966be040000000000000000000000000):=k 9 7 11 0x3b26dd4aea7307e541c66086deeb3cd09ac86ed693445a7e329cfd2441c5e7e5e3867aa619043426b07c63b415b9c64460b03265d664ce6eb04795aa97d91175837464de9dad11004b
theorem b1693:Impossible (0x10040800300400000000000000000000000,0x34966be040000000000000000000000000):=k 9 6 11 0x4ad1c0fcab41c0da35ca035a6258298d5a6159e61dafab0da6c4a6e59d184998907321ab5c8dd2c20ad8b45da1a95badd49894031668944b72c473456e0d1b3acc3375aaf80cab
theorem b1694:Impossible (0x10000800300400000000000000000000000,0x34d66be040000000000000000000000000):=k 9 6 10 0x19a144b43324200d9755a6135c6f582dea0a2adaf56e1389040df22c05a2ceab6daed8600b67e459a00abd48012c6b
theorem b1695:Impossible (0x10000000300400000000000000000000000,0x2496ebe040000000000000000000000000):=k 9 6 9 0x23344f99e50e72b5f0b05b694a784f9a1913b4e964b4ab1447d78d210b315a1463cdb85d7d4d166296e59e23adbe2b6d1767b56a3
theorem b1696:Impossible (0x10008000300080000000000000000000000,0x24926b2040400000000000000000000000):=k 9 6 10 0x42b5292ed72f164234c89e2ba58a13af0e6a96a4ce695f0984db3f4a515552f3526a409511423426291395290cd0a528acf20ce6b
theorem b1697:Impossible (0x10004100300080000000000000000000000,0x249a6b2040400000000000000000000000):=k 9 4 6 0x212a7a07a78a9a22a6a9603
theorem b1698:Impossible (0x10000100300080000000000000000000000,0x249e6b2040400000000000000000000000):=k 9 7 11 0x192e420e6a50b1a84727890588272a2c6211e3666eb7af73c53d7a96bb7b3d56ce15cb1180e130a2de558bea01c25c75e736aac02b96d5b133385b0e0022b07025c508ff2e2bbb6ddc8060be17864e294b81a22dd8828402a58d3
theorem b1699:Impossible (0x30004000300080000000000000000000000,0x249a7b2040400000000000000000000000):=k 9 3 6 0xb5f04100d217
theorem b1700:Impossible (0x10004000300080000000000000000000000,0x2249a7b2040400000000000000000000000):=k 9 7 11 0x6347d2f9939ac3d51ad6b39a335c7576a8cce6b1c3bad10c26bd769b230596ec039ad00e32b435b4d93ad10685be63205d0806085128888419a44420735a2184d418d38cad3e715291980d5507ab2746fe3b48d703
theorem b1701:Impossible (0x10020000300080000000000000000000000,0x249e7b2040400000000000000000000000):=k 9 6 11 0x49a1449a95af0af64a962114992a8ad312c7207360b3b53248223629057aa01ab8c81cab4511a33
theorem b1702:Impossible (0x10000000300080000000000000000000000,0x24be7b2040400000000000000000000000):=k 9 6 11 0x99109537a07501eb2d6978ba5b2e04558d15ad15885835e3c5677a94f5ed454ea8ad5a2a5ec0dbaf0ab42d15eb39b1de2a14ab258bd4b0ad09833
theorem b1703:Impossible (0x10200040302000000000000000000000000,0x24926b2040480000000000000000000000):=k 9 6 14 0xc9d3f93673cc28558e2775a6442f7aec6414c96e5e31ae512019f305b20041f306c052d229d17570bd567a0859cdabd136f25d142688008d6b
theorem b1704:Impossible (0x10000040302000000000000000000000000,0x26926b2040480000000000000000000000):=k 9 6 11 0x2adde8396410db241334301a2d53942d811dd0e406d5f66cf74394ab04306719ca06193eb0f00359f79593ad01c8297c419a2e1001ad0b
theorem b1705:Impossible (0x10000004302000000000000000000000000,0x24926f2040480000000000000000000000):=k 9 7 11 0x2366846996e73a50007394380367395137c958118ad36e21eb82d7fa41990c16bfc7392004a1a44bc5f5ca896396ac067ce9418d52a42970b0192b5e020634855a4af595a759b4b001a5685a93
theorem b1706:Impossible (0x10004100302000000000000000000000000,0x24926f6040480000000000000000000000):=k 9 4 4 0x3270dad5d4ddbdd60603
theorem b1707:Impossible (0x10004000b02000000000000000000000000,0x24927f6040480000000000000000000000):=k 9 5 8 0x5cd6e2555126aad9926a846a566cd33e7b2386bc18bcc92334c9c7801a664623
theorem b1708:Impossible (0x10004000302000000000000000000000000,0x24927f6840480000000000000000000000):=k 9 7 11 0x8cc9f95e07b92c9e451cc1415283ce38bb48b42c957b8895aa8e5d64a952788f1c8c1bab5a4b035e6d5ca49be2b8c2c8819a665365fc1b305b6693696b999775895c963b68824a1084603
theorem b1709:Impossible (0x10000100302000000000000000000000000,0x24966f6040480000000000000000000000):=k 9 6 13 0x4265ab9b7c652ac550d301b036a055e67360e3412c56be5f355eaac9bd076db301cab8838d04b118ade4a574ad2f1b7ca4f8f5fe689c277fcdf3818cd1a603460e3412dcb8a
theorem b1710:Impossible (0x10040800302000000000000000000000000,0x24967f6040480000000000000000000000):=k 9 5 7 0x49ac996ed69308a19bcd452668b1df0b3678a957b4a92a4b7572c068a1353bb8e492aeb
theorem b1711:Impossible (0x10000800302000000000000000000000000,0x24d67f6040480000000000000000000000):=k 9 6 8 0x2227bae0d4e0edb190dd660372c14501b9f734d8bcc1f493300f4c4aeb5da27b901d332a03bac6b
theorem b1712:Impossible (0x10000000302000000000000000000000000,0x2496ff6040480000000000000000000000):=k 9 5 7 0x9c95e6dc1bcab1e36a5f27c555775c2cf03823
theorem b1713:Impossible (0x10000040300000000000000000000000000,0x24926b2042480000000000000000000000):=k 9 6 13 0x1d7e82ad6883c8ad0a827033e7cb94ab4038db217d03e78a16a4db3f90bf4b0a09b2486ab42f426840cd131c15a04cc88685613789d776297885a5409bfd053578c568900deb
theorem b1714:Impossible (0x10004000300000000000000000000000000,0x24926f2042480000000000000000000000):=k 9 6 10 0x66dabd7c2d1a18d20233c53e129e05b5ce76aafe50a33d0a1dad4b5dae75db436ac16c6856d6160b430667cc169957750bfcb87af641201b13
theorem b1715:Impossible (0x10000100300000000000000000000000000,0x24966f2042480000000000000000000000):=k 9 6 10 0xc6c00ced5d665ec866a9f2427dbe04561932096398e13043272bb3a58d31cbd24b6b05b0305ea07562403
theorem b1716:Impossible (0x10000800300000000000000000000000000,0x24967f2042480000000000000000000000):=k 9 7 10 0xd5a51cb8ccbf288263d3bad144e598175896b953ee8486b45bbcf31c05b2156dcc86b82afcd1156835b46cc56895d614d14af4ae6368473c5ce15f289714d931de15c477ba0ac3689785833
theorem b1717:Impossible (0x10000000300000000000000000000000000,0x2496ff2042480000000000000000000000):=k 9 6 10 0x4362f44f2244ca3c5634f11a477c468434d8bc8e655e2b8eadb225b57286d0afa5ea9561615833
theorem b1718:Impossible (0x80009000300400000000000000000000000,0x124926b2040000000000000000000000000):=k 9 6 11 0x66f4d8da64e2800b1439659402c5088734aa1acd026bc5820288b94957d6294e5280cb92c5615a134da4a65c1411585663
theorem b1719:Impossible (0x80001008300400000000000000000000000,0x1249a6b2040000000000000000000000000):=k 9 5 8 0x3a95051e6e90100115e28540f1b4da48980d1bad52b43a20dab
theorem b1720:Impossible (0x80201000300400000000000000000000000,0x1249a6ba040000000000000000000000000):=k 9 5 7 0x18da99712751bdd4860cd8bc48d18eb224616b
theorem b1721:Impossible (0x80801000300400000000000000000000000,0x1269a6ba040000000000000000000000000):=k 9 7 12 0x13568c2385dc0d11e2f334278834668ce4cd8b4da65c537c964d018d1572901a44c0e0ae575da61b8d61358906d5d64675ac8cbfa1ce831e7c948d2d62ce06c0d2a7248067894064c2b
theorem b1722:Impossible (0x80001000300400000000000000000000000,0x12e9a6ba040000000000000000000000000):=k 9 6 10 0x95e681000678a0a1aa4cb2da4a15837c5050c9245e0880cb518a807526197416bc53a1174063e57532c89173c36873226add46b254e5d1e6ead30533ce164400199f3
theorem b1723:Impossible (0x80040008300400000000000000000000000,0x124936b2040000000000000000000000000):=k 9 6 10 0x119b1c7a5014550774aa4301d5bcd02812901897c96ca0e19e49f14ecf69b2430ae46d84536f6b4484990c579915b5dd3560b8c9639b1baef2400c269802dacab
theorem b1724:Impossible (0x80000008300400000000000000000000000,0x124d36b2040000000000000000000000000):=k 9 6 8 0x461e3f99a921c5e32a6ac5695433c4015c574b4a64c48941f1b5c33ba258439c5c0d32c06d79f3
theorem b1725:Impossible (0x80000004300400000000000000000000000,0x124936ba040000000000000000000000000):=k 9 6 11 0x2d4aa28d46b25a210800e6c8d58ad1a015ced2a02fe220d7f8c133c57991a19cabdac32e405c53801cb2cab1c11664d59f3
theorem b1726:Impossible (0x81000800300400000000000000000000000,0x124936be040000000000000000000000000):=k 9 7 13 0xf4991668335487232f9066643678986e6c0a75b4cf291b0ca09b9d931cc11908d5699437f5b69809e341a25d299381d261b990998edf3811c195661b833059bd019322e52ac2aaca871877ada634389ccc8e5d6d2bdc4160a45dad7cc30480999603
theorem b1727:Impossible (0x80000800300400000000000000000000000,0x134936be040000000000000000000000000):=k 9 7 12 0x3160e090489654dc752ac5b4d853b1b8b3596d2a7670364ecd166c94a61b42b1ef74c5d8e4f0b7c8b08b81a2df97abe5bbc2ac13404b0183324c086e0b6cb0516fd4096cc08665583359a57f57d00d112c6b
theorem b1728:Impossible (0x80000000300400000000000000000000000,0x12493ebe040000000000000000000000000):=k 9 4 7 0xb485f0e13b4a539510672228e2f141b8d3
theorem b1729:Impossible (0x80200040310000000000000000000000000,0x124926b2040400000000000000000000000):=k 9 5 7 0x2865861930834da1504c330484453190ed6993b225f8d122403
theorem b1730:Impossible (0x80000040310000000000000000000000000,0x126926b2040400000000000000000000000):=k 9 7 14 0x62d7dac135e7cc965280c8c90504dd800840cf2f5e08aa43f4d9d87f20842d36dc3ce27cf0be485108a6858a873cc13761081833a5ca84d9d01335da5c0645373fc91c478c0fb2042a63f14ce94c324382018d3
theorem b1731:Impossible (0x80000800310000000000000000000000000,0x124926f2040400000000000000000000000):=k 9 6 8 0x5c891771a06009fd98175b57034abd2eac7dd6b36cab26ced3614d16402857ab0c2accfa2cf0bd4dde4b0504cb68d6ec81833
theorem b1732:Impossible (0x80000100310000000000000000000000000,0x12492ef2040400000000000000000000000):=k 9 6 10 0x1d7a8290b8374264a12efc7c5960c2da212bea49980deb45133c59ea40e4cc2a9484a708640312e06ea0c05a4c162244b35b24895188c0634e12178cd8bc46334682cf6b
theorem b1733:Impossible (0x80000008310000000000000000000000000,0x12492ff2040400000000000000000000000):=k 9 6 11 0xdb1c3c86daa714cf2ea144395abc3658ee829e375d41b5ab250ae06aa54d5885785e31c2a81a55d5aa896035c864062419120da802b0667923c565ce524a432cc5e0c82f6b
theorem b1734:Impossible (0x80000000310000000000000000000000000,0x12492ffa040400000000000000000000000):=k 9 6 13 0xace2b5050b2823bce13dcd1207724419c531729d9ad584d010e061b7c02e58491bca5a94c0688910c69bae20cf95cfe506775bd72a8b96636b
theorem b1735:Impossible (0x80008000300000000000000000000000000,0x124926b2050400000000000000000000000):=k 9 5 8 0x116dde2b796c8b9fe7c31301ea6d294c4f0c19ae4c4e6a2b44954ad8cbe2989acd1af35833
theorem b1736:Impossible (0x80800800300000000000000000000000000,0x1249a6b2050400000000000000000000000):=k 9 5 7 0x113768c788d1a00c35a04dce30719e58e79ce683
theorem b1737:Impossible (0x80000800300000000000000000000000000,0x12c9a6b2050400000000000000000000000):=k 9 7 10 0xda5dd88448c04913ad8d4f8d8980d09d405d06d051187305668801b968a33226ac36b66cb125c80c886b51a6cba008971a68071af2e992a311245e385808679905ae233003370bb1a2aa507758ef00625833
theorem b1738:Impossible (0x80000100300000000000000000000000000,0x1249aeb2050400000000000000000000000):=k 9 6 8 0x8832eb8f79b091262d68cb83d2b370da64e96e845976b7c00d1ba5ad8c19bd61b546d9ee84ba512eeb758ed13de82364b96030da5901979958c198d3
theorem b1739:Impossible (0x80001000300000000000000000000000000,0x1249afb2050400000000000000000000000):=k 9 6 11 0x8d59b041c910d639f1cd0e43bad4801dd2a81e684634c920c3230c54046ad6f59e62bacd438d38a86394bcf21c11b16f98cf163413ad703
theorem b1740:Impossible (0x80000040300000000000000000000000000,0x1249bfb2050400000000000000000000000):=k 9 6 10 0x1391a455e5a552c588e9482550e1058b72ed28993ee197236cf6a550cc4819d290412a8dc6b84f8c5f164e996932c06631a6f96273ed689610337da5fbaf5a32f1446998deb
theorem b1741:Impossible (0x80000000300000000000000000000000000,0x1249bff2050400000000000000000000000):=k 9 5 6 0x358ac586e956019baf87a48849519ec603
theorem b1742:Impossible (0x400800800302000000000000000000000000,0x924926b2040000000000000000000000000):=k 9 7 12 0x56b12a813e4940dd892902357758254bb1012f5b9c004e2dabf1b24521c95b3cf89f2df309b44c1c7caf5c2856d35a98864e2c06aa64faa6eb364e64c2c1686d7adb2c5a93071635fed8234d7ae291d864b0e2626993a30620ae168683
theorem b1743:Impossible (0x400000900302000000000000000000000000,0x92c926b2040000000000000000000000000):=k 9 5 8 0x6a7882887d01c36ca892e8060ce144e39ba851180dab
theorem b1744:Impossible (0x400040800302000000000000000000000000,0x92c927b2040000000000000000000000000):=k 9 6 8 0x3348eecc6ea29e281858ba2660b202a802a518679238d657859e6450c0952b80abb4c8de603
theorem b1745:Impossible (0x400000800302000000000000000000000000,0x92cd27b2040000000000000000000000000):=k 9 6 11 0x28c00d7aa81f086b9cb534d1a66b5a9cb1e6d963ad3eb29c9ef1a028cdc9900688736ae86d34d6d16e4f7a10d34d6aecb
theorem b1746:Impossible (0x400020100302000000000000000000000000,0x92492eb2040000000000000000000000000):=k 9 5 9 0x72798073391d93f5ad63e196b920ec326eb819659bd9f2b
theorem b1747:Impossible (0x400000100302000000000000000000000000,0x924b2eb2040000000000000000000000000):=k 9 6 12 0x8cd03784d2cd32bc66aea79da485f384a0d92e391ba921e160a802bd48203f0236c6237e90673452239ad9375f16c9066b04a979aaff9900789a3fd8b40ac5c1365a64f199703
theorem b1748:Impossible (0x400001000302000000000000000000000000,0x92492fb2040000000000000000000000000):=k 9 6 10 0xac8e44050e442d63311b14f2826c85afacd44785be86f5d67190e501344fd6d364873d483a18d3
theorem b1749:Impossible (0x400000040302000000000000000000000000,0x92493fb2040000000000000000000000000):=k 9 6 10 0xb50a9542066d9ebe825e64f90672a2106c13fa42a169a04331bd78f2773f94a0f321a118e73670da1cd2a868f5eb5948465dad23a1130198d3
theorem b1750:Impossible (0x400000004302000000000000000000000000,0x92493ff2040000000000000000000000000):=k 9 5 8 0x12c9f152807895a2194f58294c080040859aa1ed6000f11ad9207b18d3
theorem b1751:Impossible (0x400000000302000000000000000000000000,0x92493ff6040000000000000000000000000):=k 9 7 12 0xd9bda3cf147cb209c50d486aae1eb8b08c9040c32875502e031a6bb483b133e40342d57288505a0afc9677d9944279fe485f3a50be47172a14b41c32d040d32952a4cc22581af3054a93ca8562342e6b
theorem b1752:Impossible (0x2400000800300000000000000000000000000,0x924926b2042000000000000000000000000):=k 9 5 9 0x62c2c5d29036a910b0daf5a8d52312c40d13740dd4ac3d036c8c6b
theorem b1753:Impossible (0x400000800300000000000000000000000000,0x20924926b2042000000000000000000000000):=k 9 6 11 0x629504392e6f7a14e42949a2dd637514f1760530661b5cf065902b8e48301cdd7495a58c46d5aac52d798940a6359e54879fe7e06b995993d825e26270a15c130dacb7c6828703
theorem b1754:Impossible (0x400001000300000000000000000000000000,0x92492eb2042000000000000000000000000):=k 9 5 9 0x2b3d417c8d21f5d59439038118e80d305a6a1443c4c6550deb
theorem b1755:Impossible (0x400000100300000000000000000000000000,0x92493eb2042000000000000000000000000):=k 9 6 11 0xa340053e456f680d0b3206689b009a17df2fc8575ca99dc10ff68f709bccdcf40c00c193dce7431e381c367408b160503291318d3
theorem b1756:Impossible (0x400004000300000000000000000000000000,0x92493fb2042000000000000000000000000):=k 9 5 9 0x373ca15779081a2c7ba42e72f5b9619106ab264f9407ca0cfab
theorem b1757:Impossible (0x400000040300000000000000000000000000,0x92497fb2042000000000000000000000000):=k 9 6 12 0x72d8b5c264b8f5343bac841f142d10a3c9120be1234381fd04d4272b0d0be5c221ca40bce00818deb04022a9d0b05ac5c0ca45418a03318d3
theorem b1758:Impossible (0x400000000300000000000000000000000000,0x92497ff2042000000000000000000000000):=k 9 5 7 0x3200d62b8568600e35ea9e629aad00a01e2841585ee70b100e381833
theorem b1759:Impossible (0x800300000000000000000000000000,0x4924926b2040000000000000000000000000):=k 9 7 11 0xab6ef86332ca0f6b77b32c9eb2eeab8ed1573931ac1c998de27103166bb6ce5961945c219a4a94b6b852eee21639dd6158330dbb5e20e6350b31a0de059780ad49acd0ca977489b3acd2ad66dd0b3067b36cbd4a92edda066a4c6b
theorem b1760:Impossible (0x8000300000000000000000000000000,0x492492eb2040000000000000000000000000):=k 9 6 12 0xdb2901c2178e42fbade90c61bc442800cb98d6a99714a822294975f8dd0b34488c06c4cd6840a583f56794200c4d4986d5390e4a933cc0167c9448102b0c982ad09833
theorem b1761:Impossible (0x8300000000000000000000000000,0x49249aeb2040000000000000000000000000):=k 9 6 10 0xa4b562d415a8d8a9485597032ee1b5af83c2f42c811828bacd2c4042a01900ac19d259b831eb
theorem b1762:Impossible (0x40300000000000000000000000000,0x49249aeba040000000000000000000000000):=k 9 5 8 0xb5bbd4bf29ad62d0e7963eeb64d8d96b510e078d1ec31e61eb
theorem b1763:Impossible (0x1000300000000000000000000000000,0x49249aefa040000000000000000000000000):=k 9 6 14 0xc62f1a2545b20cbd945031568d785264b2583a2cf32102cd9164359e6478d8bf9bcce2bbe87a952fca65d4be086715637b343b2d7254c40cc870364c52832d1cd968b62b0610deb
theorem b1764:Impossible (0x300000000000000000000000000,0x49249befa040000000000000000000000000):=k 9 6 9 0x97af74406803d6235e2070900158dd0039ac75260cf133e51a91fab7ad96c506dc5498503381b13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 127 (s 126 (s 143 (s 88 (s 110 b0 (s 119 b1 (s 114 b2 (s 112 b3 b4)))) (s 112 (s 79 b5 (s 133 b6 (s 70 b7 (s 151 b8 (s 169 b9 b10))))) (s 118 (s 156 b11 (s 140 b12 (s 144 b13 b14))) (s 100 b15 (s 94 (s 120 b16 b17) (s 85 (s 130 b18 b19) (s 97 b20 b21))))))) (s 131 (s 108 b22 (s 98 b23 (s 138 b24 (s 133 b25 (s 153 b26 b27))))) (s 119 (s 153 (s 139 b28 (s 155 b29 b30)) (s 93 (s 155 b31 (s 139 b32 b33)) (s 138 (s 79 b34 b35) (s 98 b36 (s 118 b37 (s 108 b38 b39)))))) (s 137 (s 123 (s 108 b40 (s 110 b41 b42)) (s 118 (s 91 b43 (s 107 b44 (s 75 b45 (s 95 b46 (s 87 b47 b48))))) (s 108 b49 (s 98 b50 (s 88 (s 114 b51 (s 111 b52 b53)) (s 93 b54 (s 133 b55 b56))))))) (s 140 (s 118 (s 89 b57 (s 101 b58 b59)) (s 123 b60 (s 108 b61 (s 138 b62 b63)))) (s 134 (s 144 b64 (s 145 b65 b66)) (s 146 (s 107 b67 (s 101 b68 (s 95 (s 133 b69 b70) (s 89 (s 139 b71 (s 161 b72 b73)) (s 155 (s 77 b74 b75) (s 161 b76 b77)))))) (s 122 (s 144 b78 (s 142 b79 b80)) (s 110 b81 b82))))))))) (s 118 (s 96 (s 137 (s 79 b83 (s 91 b84 b85)) (s 95 (s 82 b86 b87) (s 123 b88 (s 130 (s 89 b89 (s 101 b90 b91)) (s 144 (s 67 b92 (s 60 b93 (s 46 b94 (s 53 b95 b96)))) (s 151 b97 b98)))))) (s 101 (s 138 (s 99 b99 (s 108 b100 (s 144 b101 (s 63 b102 (s 54 b103 b104))))) (s 144 (s 82 b105 (s 89 b106 (s 145 b107 (s 68 b108 b109)))) (s 120 (s 130 b110 (s 146 b111 b112)) (s 108 b113 (s 156 (s 72 b114 b115) b116))))) (s 121 (s 95 (s 135 b117 (s 144 b118 b119)) (s 93 b120 (s 91 b121 (s 94 b122 (s 88 b123 (s 85 b124 b125)))))) (s 91 (s 156 (s 125 b126 (s 89 b127 (s 143 b128 b129))) (s 146 (s 138 b130 (s 114 b131 (s 144 b132 b133))) (s 141 (s 137 b134 b135) (s 161 (s 138 (s 85 b136 (s 157 b137 b138)) b139) (s 151 (s 137 b140 b141) (s 144 b142 b143)))))) (s 86 (s 161 (s 89 b144 b145) (s 141 (s 89 b146 (s 137 b147 (s 119 b148 b149))) (s 151 (s 89 b150 (s 99 b151 (s 93 b152 b153))) (s 146 (s 71 b154 (s 61 b155 (s 51 b156 b157))) (s 89 b158 b159))))) (s 141 (s 71 b160 (s 66 (s 89 b161 b162) (s 89 b163 b164))) (s 146 (s 71 (s 93 b165 (s 89 b166 b167)) (s 95 b168 (s 89 (s 151 b169 b170) b171))) (s 89 b172 (s 93 b173 b174))))))))) (s 114 (s 86 (s 88 (s 130 b175 (s 136 b176 (s 144 b177 (s 132 b178 b179)))) (s 130 b180 (s 82 b181 (s 112 b182 (s 136 b183 b184))))) (s 76 (s 142 (s 88 b185 (s 98 b186 (s 108 b187 (s 78 b188 b189)))) (s 110 b190 (s 70 b191 (s 62 b192 (s 78 b193 (s 54 (s 158 b194 b195) b196)))))) (s 91 (s 88 (s 70 b197 (s 110 b198 (s 134 b199 b200))) (s 93 b201 (s 108 b202 (s 128 b203 (s 73 b204 b205))))) (s 121 (s 143 b206 (s 93 b207 (s 98 b208 (s 108 b209 b210)))) (s 111 (s 88 b211 (s 82 b212 (s 100 b213 b214))) (s 131 (s 85 b215 (s 88 b216 (s 100 b217 b218))) (s 71 (s 146 b219 (s 136 b220 b221)) (s 66 (s 136 b222 b223) (s 95 b224 (s 89 b225 b226)))))))))) (s 110 (s 88 (s 90 b227 (s 84 b228 (s 108 b229 (s 78 b230 (s 48 b231 b232))))) (s 123 (s 91 (s 101 b233 b234) (s 101 b235 (s 121 b236 (s 111 b237 (s 96 b238 b239))))) (s 78 (s 82 b240 (s 112 b241 b242)) (s 108 (s 121 b243 (s 91 b244 (s 85 b245 b246))) (s 133 (s 138 b247 b248) (s 128 (s 90 b249 (s 84 b250 b251)) (s 138 (s 68 b252 (s 73 b253 b254)) (s 143 (s 68 b255 b256) b257)))))))) (s 134 (s 112 (s 138 b258 (s 132 b259 b260)) (s 121 (s 109 b261 (s 111 b262 b263)) (s 111 (s 123 b264 (s 133 b265 (s 128 b266 (s 98 b267 (s 138 b268 b269))))) (s 115 (s 131 b270 (s 101 b271 (s 136 b272 (s 91 b273 (s 86 b274 b275))))) (s 109 (s 122 b276 b277) b278))))) (s 122 (s 78 (s 76 (s 120 b279 (s 70 b280 (s 60 b281 (s 50 b282 (s 40 b283 b284))))) (s 96 b285 (s 66 b286 (s 136 b287 (s 146 (s 124 b288 b289) (s 56 b290 (s 46 b291 (s 156 (s 101 b292 b293) b294)))))))) (s 94 (s 90 b295 (s 96 b296 (s 138 b297 (s 120 b298 b299)))) (s 70 (s 90 (s 144 b300 b301) (s 144 (s 142 b302 b303) (s 108 (s 142 b304 b305) (s 120 b306 b307)))) (s 142 (s 98 b308 (s 90 b309 (s 82 b310 b311))) (s 62 (s 166 b312 (s 158 b313 b314)) (s 54 (s 166 (s 138 b315 b316) (s 158 b317 b318)) (s 158 (s 38 b319 b320) b321))))))) (s 130 (s 86 (s 120 (s 98 b322 (s 93 b323 (s 73 b324 b325))) (s 138 (s 119 b326 b327) (s 144 b328 (s 132 b329 b330)))) (s 94 (s 120 b331 (s 119 b332 (s 115 b333 b334))) (s 70 (s 142 b335 (s 158 b336 (s 166 (s 128 b337 b338) (s 182 (s 108 b339 (s 128 b340 b341)) (s 146 b342 (s 137 b343 (s 143 b344 b345))))))) (s 142 (s 98 b346 b347) (s 62 (s 158 b348 (s 166 b349 (s 174 (s 136 b350 b351) b352))) (s 158 (s 98 b353 (s 90 b354 b355)) (s 166 (s 54 b356 b357) (s 98 b358 b359)))))))) (s 142 (s 120 (s 82 b360 (s 86 (s 146 b361 (s 138 b362 b363)) b364)) (s 124 (s 111 b365 b366) (s 108 (s 121 b367 (s 119 b368 b369)) (s 128 b370 b371)))) (s 138 (s 112 (s 78 (s 131 b372 b373) (s 94 (s 66 b374 b375) (s 90 b376 b377))) (s 120 (s 94 (s 128 b378 (s 100 b379 (s 86 b380 b381))) (s 86 b382 b383)) (s 108 (s 115 b384 b385) (s 119 (s 124 b386 b387) (s 115 (s 132 b388 b389) (s 109 b390 b391)))))) (s 146 (s 120 b392 (s 124 (s 98 b393 b394) (s 112 (s 86 b395 b396) (s 132 (s 119 b397 (s 115 b398 b399)) b400)))) (s 98 (s 158 b401 (s 120 b402 b403)) (s 120 b404 (s 128 b405 b406))))))))))))) (s 118 (s 137 (s 141 (s 115 (s 124 b407 b408) (s 119 b409 (s 107 b410 (s 135 (s 83 b411 b412) b413)))) (s 85 (s 119 (s 81 b414 b415) (s 135 (s 126 b416 b417) (s 107 b418 (s 115 b419 b420)))) (s 120 (s 151 (s 107 b421 b422) (s 126 b423 (s 146 b424 (s 101 b425 (s 96 b426 b427))))) (s 134 (s 96 b428 (s 91 b429 b430)) (s 148 (s 91 (s 57 b431 (s 43 b432 b433)) (s 151 b434 (s 101 b435 (s 136 b436 (s 96 b437 b438))))) (s 155 (s 91 (s 57 b439 b440) (s 151 b441 (s 101 b442 (s 126 b443 b444)))) (s 78 (s 162 (s 101 b445 (s 151 b446 (s 81 b447 (s 61 b448 b449)))) (s 183 (s 136 b450 (s 101 b451 (s 96 b452 (s 116 b453 b454)))) (s 151 b455 (s 101 b456 (s 81 b457 (s 161 b458 (s 171 b459 b460))))))) (s 64 (s 96 b461 b462) (s 91 b463 (s 101 b464 b465)))))))))) (s 107 (s 121 (s 145 b466 (s 82 (s 134 b467 (s 130 b468 b469)) (s 75 b470 (s 61 b471 (s 68 (s 152 b472 (s 159 b473 b474)) (s 152 b475 b476)))))) (s 133 (s 141 (s 89 b477 (s 138 b478 (s 145 b479 b480))) (s 126 (s 138 b481 b482) (s 91 (s 134 b483 (s 85 b484 b485)) (s 116 b486 (s 136 b487 (s 86 b488 (s 76 b489 b490))))))) (s 123 (s 145 (s 136 b491 b492) (s 157 b493 (s 163 b494 (s 97 b495 b496)))) (s 125 (s 91 (s 138 b497 b498) (s 141 b499 (s 151 b500 b501))) (s 135 (s 145 b502 (s 141 b503 (s 149 b504 (s 153 b505 (s 157 b506 b507))))) (s 119 (s 130 b508 b509) b510)))))) (s 122 (s 135 (s 91 (s 85 b511 (s 141 b512 (s 134 b513 (s 99 b514 (s 155 b515 b516))))) (s 85 (s 89 b517 (s 83 b518 b519)) (s 121 b520 (s 141 b521 (s 96 (s 76 b522 (s 94 b523 b524)) (s 136 b525 (s 116 b526 (s 146 b527 b528)))))))) (s 123 (s 136 b529 (s 138 (s 100 b530 (s 93 b531 b532)) (s 133 b533 b534))) (s 115 (s 133 b535 (s 138 b536 b537)) (s 119 (s 138 b538 (s 136 b539 (s 130 b540 b541))) (s 143 (s 133 b542 (s 125 b543 (s 121 b544 b545))) (s 95 (s 121 b546 (s 125 b547 (s 129 b548 b549))) (s 99 (s 125 b550 b551) (s 91 b552 b553)))))))) (s 112 (s 123 (s 78 b554 (s 148 b555 (s 99 b556 (s 155 b557 (s 162 b558 b559))))) (s 135 (s 138 b560 (s 145 b561 (s 82 b562 (s 110 b563 b564)))) (s 125 (s 95 b565 (s 91 b566 b567)) (s 129 (s 99 b568 (s 91 b569 b570)) (s 121 b571 (s 133 (s 95 b572 (s 99 b573 b574)) b575)))))) (s 142 (s 82 (s 133 (s 95 b576 (s 143 b577 b578)) (s 125 (s 139 b579 b580) (s 129 b581 b582))) (s 72 (s 119 b583 (s 135 b584 (s 115 b585 (s 129 b586 b587)))) (s 87 (s 74 b588 (s 98 b589 (s 86 b590 (s 78 b591 b592)))) (s 97 (s 115 b593 b594) (s 77 (s 115 b595 (s 135 b596 b597)) (s 119 b598 (s 115 b599 (s 135 b600 (s 125 b601 b602))))))))) (s 97 (s 119 (s 138 b603 (s 140 b604 (s 135 (s 126 b605 b606) (s 136 (s 147 b607 b608) (s 130 b609 b610))))) (s 135 (s 125 b611 (s 143 b612 (s 95 b613 (s 155 b614 (s 149 b615 b616))))) (s 115 (s 143 b617 b618) (s 123 (s 143 b619 (s 125 b620 (s 95 b621 b622))) (s 95 (s 121 b623 b624) (s 143 (s 121 b625 (s 125 b626 (s 133 b627 b628))) (s 125 (s 99 b629 b630) (s 121 b631 (s 133 b632 b633))))))))) (s 87 (s 152 (s 133 (s 143 b634 (s 125 b635 b636)) (s 125 b637 (s 119 b638 (s 115 b639 b640)))) (s 162 (s 125 (s 151 b641 b642) (s 119 b643 (s 115 b644 (s 135 b645 (s 129 (s 143 b646 b647) b648))))) (s 147 (s 125 b649 (s 133 b650 b651)) (s 119 b652 (s 115 b653 (s 135 b654 (s 129 b655 (s 133 b656 b657)))))))) (s 82 (s 152 (s 119 b658 (s 95 (s 114 b659 (s 121 b660 b661)) (s 115 b662 (s 123 (s 96 b663 (s 98 b664 (s 89 b665 b666))) (s 99 b667 (s 91 b668 b669)))))) (s 147 (s 95 b670 (s 91 (s 125 b671 (s 143 b672 b673)) (s 99 b674 (s 88 b675 (s 101 b676 (s 94 b677 (s 98 b678 b679))))))) (s 119 b680 (s 135 (s 83 b681 (s 95 b682 b683)) (s 115 b684 (s 123 (s 143 b685 (s 95 b686 b687)) (s 139 b688 (s 143 b689 (s 95 b690 b691))))))))) (s 77 (s 152 (s 115 b692 (s 123 b693 (s 119 b694 b695))) (s 115 b696 (s 99 b697 (s 95 b698 (s 135 b699 b700))))) (s 91 (s 124 b701 b702) (s 85 b703 (s 94 b704 (s 93 b705 b706))))))))))))) (s 115 (s 134 (s 123 (s 137 (s 135 b707 (s 79 b708 b709)) (s 97 b710 (s 122 b711 (s 132 b712 (s 92 (s 90 b713 b714) (s 147 b715 b716)))))) (s 143 (s 128 (s 138 b717 (s 145 b718 b719)) (s 121 (s 144 b720 b721) (s 130 (s 144 b722 b723) (s 120 b724 (s 122 (s 92 b725 (s 83 b726 b727)) b728))))) (s 133 (s 159 b729 (s 131 b730 (s 167 b731 (s 111 b732 (s 87 b733 (s 175 b734 b735)))))) (s 128 (s 145 b736 (s 135 b737 b738)) (s 138 (s 129 b739 (s 131 b740 (s 122 b741 (s 120 b742 b743)))) (s 108 (s 124 b744 (s 130 b745 b746)) (s 148 (s 73 b747 (s 83 b748 b749)) (s 98 (s 158 b750 (s 168 b751 b752)) (s 88 b753 (s 90 b754 b755)))))))))) (s 122 (s 78 (s 136 (s 96 b756 (s 90 b757 (s 92 b758 b759))) (s 133 (s 148 b760 (s 154 b761 b762)) (s 138 (s 148 b763 (s 124 b764 b765)) (s 128 b766 (s 131 b767 (s 135 b768 b769)))))) (s 94 (s 98 b770 (s 123 b771 (s 128 b772 (s 133 b773 b774)))) (s 70 (s 98 b775 (s 123 b776 (s 133 b777 (s 128 b778 (s 73 b779 (s 83 (s 84 b780 b781) b782)))))) (s 62 (s 123 b783 (s 98 b784 (s 128 b785 (s 133 b786 b787)))) (s 142 (s 98 b788 (s 90 b789 (s 82 b790 b791))) (s 150 (s 98 b792 (s 82 (s 138 b793 (s 123 b794 b795)) (s 90 b796 (s 74 b797 b798)))) (s 54 (s 166 (s 138 b799 b800) (s 174 b801 b802)) (s 158 (s 38 b803 (s 90 b804 b805)) (s 90 b806 b807))))))))) (s 130 (s 94 (s 88 b808 (s 98 b809 (s 68 b810 (s 123 b811 (s 108 (s 131 b812 b813) b814))))) (s 86 (s 138 (s 82 b815 b816) (s 88 b817 (s 98 b818 (s 123 b819 (s 128 b820 (s 133 b821 (s 83 b822 b823))))))) (s 70 (s 142 (s 98 b824 b825) (s 158 (s 120 b826 (s 132 b827 b828)) (s 166 (s 128 b829 (s 92 b830 (s 120 b831 (s 141 b832 b833)))) (s 150 (s 128 b834 (s 146 b835 (s 152 b836 b837))) (s 174 (s 144 b838 b839) (s 152 b840 b841)))))) (s 62 (s 98 b842 (s 90 (s 128 b843 b844) (s 114 b845 (s 74 b846 b847)))) (s 142 (s 98 b848 (s 90 b849 (s 82 (s 108 b850 b851) b852))) (s 54 (s 98 b853 (s 90 (s 166 b854 b855) (s 114 b856 (s 82 (s 158 b857 (s 150 b858 b859)) b860)))) (s 150 (s 98 b861 (s 90 b862 (s 82 (s 46 b863 (s 38 b864 b865)) b866))) (s 158 (s 38 b867 (s 98 b868 (s 90 b869 b870))) (s 98 b871 (s 90 b872 (s 74 b873 b874))))))))))) (s 114 (s 128 (s 136 b875 (s 88 b876 (s 70 b877 (s 76 b878 b879)))) (s 129 (s 88 b880 (s 137 b881 b882)) (s 120 b883 (s 119 b884 b885)))) (s 138 (s 78 (s 112 b886 (s 128 b887 (s 120 b888 (s 124 (s 142 b889 b890) b891)))) (s 94 (s 128 b892 (s 120 b893 (s 123 b894 b895))) (s 86 (s 128 b896 (s 120 b897 (s 123 b898 b899))) (s 98 b900 (s 90 (s 142 b901 (s 62 b902 b903)) (s 142 b904 (s 120 b905 (s 124 b906 b907)))))))) (s 98 (s 128 (s 142 b908 b909) (s 120 (s 133 b910 b911) (s 124 (s 142 b912 b913) (s 136 b914 b915)))) (s 142 (s 82 (s 133 b916 (s 143 b917 (s 108 b918 b919))) (s 90 (s 128 (s 144 b920 (s 137 b921 b922)) b923) (s 94 b924 (s 128 b925 b926)))) (s 94 (s 146 (s 128 (s 132 b927 b928) (s 124 b929 b930)) (s 154 (s 120 b931 (s 128 (s 96 b932 b933) b934)) (s 128 b935 b936))) (s 90 (s 146 (s 128 b937 (s 124 b938 (s 132 b939 b940))) (s 128 b941 b942)) (s 120 b943 (s 128 b944 b945))))))))))) (s 121 (s 107 (s 126 (s 124 b946 (s 75 b947 (s 96 b948 (s 152 b949 (s 68 (s 159 b950 b951) b952))))) (s 134 (s 143 (s 173 (s 91 b953 b954) (s 157 b955 (s 149 b956 b957))) (s 123 (s 149 b958 b959) (s 128 b960 (s 133 b961 (s 148 b962 (s 153 b963 (s 158 b964 b965))))))) (s 130 (s 120 b966 (s 144 (s 86 b967 (s 94 b968 b969)) (s 132 b970 (s 150 (s 66 b971 (s 96 b972 b973)) (s 141 (s 96 b974 b975) (s 129 b976 (s 147 b977 b978))))))) (s 122 (s 133 (s 95 b979 b980) (s 136 b981 (s 132 b982 b983))) (s 142 (s 90 b984 (s 98 b985 b986)) (s 98 (s 124 b987 (s 136 b988 b989)) (s 94 (s 154 b990 (s 146 b991 b992)) (s 90 b993 b994)))))))) (s 147 (s 143 (s 79 (s 135 b995 b996) (s 75 b997 (s 91 (s 71 b998 b999) (s 83 (s 82 b1000 b1001) b1002)))) (s 131 (s 119 (s 153 b1003 b1004) (s 135 b1005 (s 71 (s 93 b1006 (s 85 b1007 (s 125 b1008 (s 165 b1009 b1010)))) (s 151 b1011 (s 159 b1012 b1013))))) (s 119 (s 128 b1014 (s 153 b1015 (s 163 b1016 (s 148 b1017 (s 158 b1018 b1019))))) (s 125 (s 99 b1020 b1021) (s 149 (s 111 b1022 (s 123 b1023 (s 139 b1024 b1025))) (s 101 (s 135 b1026 b1027) (s 155 (s 135 b1028 b1029) (s 161 b1030 b1031)))))))) (s 97 (s 119 (s 143 b1032 (s 128 b1033 (s 153 b1034 (s 98 b1035 b1036)))) (s 131 (s 95 b1037 (s 71 b1038 (s 135 b1039 (s 143 b1040 b1041)))) (s 143 (s 123 b1042 (s 91 b1043 (s 75 b1044 (s 83 (s 82 b1045 b1046) b1047)))) (s 123 b1048 (s 135 b1049 (s 95 (s 151 b1050 b1051) (s 139 b1052 b1053))))))) (s 77 (s 123 (s 112 b1054 (s 132 b1055 (s 152 b1056 b1057))) (s 139 (s 132 b1058 (s 142 b1059 (s 112 b1060 b1061))) (s 135 (s 83 (s 79 b1062 (s 85 b1063 b1064)) (s 67 b1065 b1066)) (s 119 (s 132 b1067 (s 142 b1068 (s 122 b1069 b1070))) (s 111 (s 143 b1071 (s 141 b1072 (s 129 b1073 b1074))) (s 143 (s 83 b1075 b1076) b1077)))))) (s 67 (s 142 (s 131 (s 133 b1078 b1079) (s 119 b1080 (s 111 b1081 (s 135 b1082 (s 151 b1083 b1084))))) (s 112 (s 123 b1085 (s 131 b1086 (s 135 b1087 (s 111 b1088 b1089)))) (s 122 (s 135 b1090 (s 111 b1091 b1092)) (s 132 (s 134 b1093 (s 126 b1094 (s 114 b1095 b1096))) (s 92 (s 134 b1097 (s 126 b1098 b1099)) (s 157 b1100 b1101)))))) (s 157 (s 82 (s 83 (s 57 b1102 b1103) (s 91 b1104 (s 99 b1105 (s 75 b1106 b1107)))) (s 92 (s 83 b1108 (s 91 b1109 b1110)) (s 112 (s 99 b1111 b1112) (s 122 (s 99 b1113 (s 91 b1114 (s 83 b1115 b1116))) (s 132 b1117 b1118))))) (s 57 (s 122 (s 143 (s 79 b1119 b1120) (s 135 b1121 (s 131 b1122 b1123))) (s 112 (s 123 b1124 (s 131 b1125 (s 143 b1126 b1127))) (s 132 (s 131 b1128 (s 119 b1129 (s 135 b1130 b1131))) (s 92 (s 142 b1132 (s 167 b1133 (s 152 b1134 b1135))) (s 142 (s 82 b1136 b1137) b1138))))) (s 167 (s 92 (s 47 (s 83 b1139 b1140) (s 37 b1141 b1142)) (s 122 (s 99 b1143 (s 91 b1144 (s 131 b1145 (s 83 b1146 b1147)))) (s 112 (s 99 b1148 (s 123 b1149 (s 131 b1150 (s 91 b1151 b1152)))) (s 82 (s 142 b1153 (s 132 b1154 b1155)) (s 132 b1156 b1157))))) (s 47 (s 177 (s 122 b1158 (s 132 b1159 (s 92 (s 142 b1160 b1161) (s 82 b1162 b1163)))) (s 197 (s 112 (s 143 b1164 b1165) (s 132 (s 155 b1166 b1167) (s 142 (s 82 b1168 b1169) (s 92 (s 152 b1170 b1171) b1172)))) (s 122 (s 143 b1173 b1174) (s 112 (s 114 b1175 b1176) (s 132 (s 155 b1177 b1178) (s 92 (s 142 b1179 b1180) (s 82 b1181 b1182))))))) (s 37 (s 187 (s 122 b1183 (s 92 b1184 (s 82 b1185 b1186))) (s 119 b1187 (s 83 b1188 b1189))) (s 92 (s 83 b1190 b1191) (s 112 b1192 (s 82 (s 122 b1193 b1194) (s 122 b1195 b1196)))))))))))))) (s 112 (s 123 (s 78 (s 126 (s 136 b1197 (s 144 b1198 b1199)) (s 110 b1200 (s 122 b1201 (s 138 b1202 b1203)))) (s 99 (s 126 b1204 (s 110 b1205 (s 90 b1206 b1207))) (s 92 (s 126 (s 73 b1208 (s 91 b1209 b1210)) (s 90 b1211 (s 84 b1212 (s 60 b1213 b1214)))) (s 148 (s 138 b1215 (s 122 b1216 (s 110 b1217 b1218))) (s 71 (s 155 b1219 (s 162 b1220 (s 176 b1221 (s 138 b1222 b1223)))) (s 155 (s 57 b1224 (s 64 b1225 b1226)) (s 64 (s 162 b1227 b1228) b1229))))))) (s 125 (s 133 (s 95 b1230 (s 111 b1231 b1232)) (s 128 (s 139 b1233 b1234) (s 93 (s 139 b1235 (s 91 b1236 b1237)) (s 88 (s 134 b1238 (s 148 b1239 (s 92 b1240 b1241))) (s 78 (s 143 b1242 b1243) (s 143 b1244 b1245)))))) (s 124 (s 131 (s 133 b1246 (s 128 b1247 b1248)) (s 135 (s 138 b1249 (s 128 b1250 (s 133 b1251 (s 148 b1252 b1253)))) (s 137 b1254 (s 129 b1255 (s 139 b1256 (s 133 (s 107 b1257 b1258) b1259)))))) (s 116 (s 131 (s 138 b1260 (s 148 b1261 b1262)) (s 129 (s 138 b1263 (s 134 b1264 b1265)) (s 122 (s 133 b1266 b1267) (s 126 (s 133 b1268 b1269) b1270)))) (s 122 (s 133 (s 131 (s 138 b1271 b1272) (s 107 b1273 (s 95 b1274 (s 99 b1275 b1276)))) (s 135 (s 93 b1277 (s 128 b1278 (s 138 b1279 b1280))) (s 131 (s 138 (s 151 b1281 b1282) (s 128 b1283 (s 148 b1284 b1285))) (s 137 b1286 (s 129 b1287 b1288))))) (s 126 (s 131 (s 133 (s 156 b1289 b1290) (s 138 (s 151 b1291 b1292) (s 143 (s 151 b1293 b1294) (s 128 b1295 b1296)))) (s 135 (s 138 (s 156 b1297 b1298) (s 152 b1299 (s 110 b1300 b1301))) (s 133 (s 111 b1302 (s 107 b1303 (s 139 b1304 (s 143 b1305 b1306)))) (s 129 (s 143 b1307 b1308) (s 111 (s 137 b1309 b1310) b1311))))) (s 129 (s 131 b1312 (s 91 b1313 b1314)) (s 131 b1315 b1316)))))))) (s 109 (s 123 (s 122 (s 136 b1317 (s 130 b1318 (s 133 b1319 (s 148 (s 134 b1320 b1321) (s 154 b1322 (s 145 b1323 b1324)))))) (s 92 (s 130 b1325 (s 110 b1326 (s 134 b1327 b1328))) (s 97 (s 134 b1329 b1330) (s 132 (s 134 (s 139 b1331 b1332) (s 120 b1333 (s 148 b1334 (s 71 b1335 b1336)))) (s 147 (s 77 b1337 b1338) (s 82 b1339 b1340)))))) (s 119 (s 122 (s 131 (s 93 b1341 b1342) (s 126 b1343 (s 136 b1344 (s 130 b1345 b1346)))) (s 130 (s 92 b1347 (s 120 b1348 (s 148 b1349 (s 85 b1350 b1351)))) (s 126 (s 97 b1352 (s 132 b1353 (s 87 b1354 b1355))) (s 128 b1356 (s 131 (s 138 b1357 b1358) (s 124 b1359 (s 132 (s 110 b1360 (s 90 b1361 b1362)) b1363))))))) (s 122 (s 131 (s 111 (s 93 b1364 b1365) (s 95 (s 128 b1366 (s 93 b1367 (s 142 b1368 b1369))) (s 71 (s 67 b1370 (s 57 b1371 (s 97 b1372 b1373))) (s 75 b1374 (s 91 (s 63 b1375 b1376) (s 143 b1377 (s 151 b1378 b1379))))))) (s 111 (s 125 b1380 (s 129 b1381 (s 137 (s 142 b1382 b1383) b1384))) (s 143 (s 83 (s 129 b1385 b1386) (s 91 b1387 b1388)) (s 147 (s 91 b1389 b1390) (s 151 b1391 b1392))))) (s 120 (s 143 (s 83 b1393 (s 79 b1394 (s 91 b1395 b1396))) (s 139 (s 83 b1397 (s 95 b1398 (s 111 b1399 b1400))) (s 111 b1401 b1402))) (s 116 (s 131 (s 132 b1403 (s 97 b1404 b1405)) (s 126 b1406 (s 130 (s 135 b1407 b1408) (s 124 b1409 (s 125 b1410 b1411))))) (s 124 (s 131 (s 98 b1412 (s 128 b1413 (s 108 b1414 b1415))) (s 135 (s 91 b1416 b1417) (s 111 b1418 b1419))) (s 125 (s 110 b1420 (s 130 b1421 (s 126 b1422 b1423))) (s 132 b1424 (s 137 b1425 b1426))))))))) (s 124 (s 110 (s 123 (s 91 b1427 (s 79 b1428 b1429)) (s 133 (s 111 b1430 (s 131 b1431 (s 135 b1432 b1433))) (s 128 b1434 (s 88 (s 126 b1435 b1436) (s 93 b1437 (s 78 b1438 (s 83 b1439 (s 108 b1440 b1441)))))))) (s 120 (s 98 (s 126 b1442 b1443) (s 82 (s 142 b1444 (s 134 b1445 b1446)) (s 78 b1447 (s 94 (s 138 b1448 b1449) b1450)))) (s 111 (s 126 (s 133 b1451 (s 123 b1452 (s 138 b1453 b1454))) (s 78 (s 122 b1455 (s 138 (s 142 b1456 b1457) (s 134 b1458 (s 142 b1459 b1460)))) (s 90 (s 142 b1461 (s 122 b1462 (s 92 b1463 (s 87 b1464 b1465)))) (s 138 (s 82 (s 96 b1466 (s 66 b1467 b1468)) b1469) (s 122 b1470 (s 94 b1471 b1472)))))) (s 116 (s 82 (s 138 b1473 (s 90 b1474 b1475)) (s 78 (s 122 b1476 (s 142 b1477 b1478)) (s 90 (s 122 b1479 b1480) (s 98 b1481 (s 122 b1482 b1483))))) (s 119 (s 85 (s 138 (s 137 b1484 b1485) (s 126 b1486 (s 150 b1487 b1488))) (s 97 (s 126 b1489 (s 96 b1490 b1491)) (s 79 (s 141 b1492 (s 148 b1493 (s 78 b1494 b1495))) (s 73 (s 82 b1496 b1497) (s 67 (s 100 b1498 (s 88 b1499 b1500)) (s 139 b1501 b1502)))))) (s 122 (s 107 (s 129 b1503 (s 135 b1504 (s 131 b1505 b1506))) (s 131 b1507 (s 135 b1508 b1509))) (s 82 b1510 b1511))))))) (s 133 (s 116 (s 97 (s 131 b1512 (s 123 b1513 (s 107 b1514 (s 95 b1515 (s 139 b1516 b1517))))) (s 88 (s 132 b1518 (s 126 b1519 (s 142 b1520 (s 134 b1521 b1522)))) (s 100 (s 107 b1523 (s 87 (s 78 b1524 b1525) b1526)) (s 91 (s 82 (s 134 b1527 (s 120 b1528 (s 148 b1529 b1530))) (s 90 b1531 (s 86 b1532 (s 74 b1533 b1534)))) b1535)))) (s 114 (s 88 (s 129 b1536 (s 126 b1537 (s 128 b1538 b1539))) (s 100 (s 131 b1540 (s 126 b1541 b1542)) (s 97 (s 82 b1543 b1544) (s 91 (s 82 (s 108 b1545 (s 83 b1546 b1547)) (s 130 b1548 (s 136 b1549 (s 142 b1550 (s 148 b1551 b1552))))) b1553)))) (s 111 (s 120 (s 91 b1554 (s 100 b1555 b1556)) (s 123 b1557 (s 125 (s 91 b1558 b1559) (s 134 b1560 (s 85 b1561 b1562))))) (s 120 (s 100 (s 131 (s 137 b1563 (s 87 b1564 b1565)) (s 123 b1566 (s 99 b1567 (s 139 b1568 b1569)))) (s 94 (s 123 b1570 (s 131 (s 87 b1571 b1572) (s 95 b1573 (s 87 b1574 b1575)))) (s 91 (s 82 (s 142 b1576 b1577) (s 86 b1578 (s 110 b1579 (s 74 b1580 b1581)))) (s 97 (s 131 b1582 b1583) b1584)))) (s 110 (s 123 b1585 (s 125 b1586 (s 94 b1587 (s 97 b1588 b1589)))) (s 123 (s 108 (s 94 b1590 b1591) b1592) (s 108 (s 91 b1593 b1594) (s 130 b1595 (s 100 b1596 (s 94 b1597 b1598)))))))))) (s 130 (s 123 (s 97 (s 120 b1599 (s 119 b1600 b1601)) (s 91 (s 120 b1602 (s 111 b1603 (s 108 b1604 b1605))) (s 88 b1606 (s 100 b1607 (s 79 b1608 (s 139 b1609 b1610)))))) (s 119 (s 85 (s 128 (s 157 b1611 b1612) (s 138 (s 145 b1613 (s 137 b1614 (s 129 b1615 (s 165 b1616 (s 149 b1617 b1618))))) (s 98 (s 126 b1619 b1620) (s 93 (s 131 b1621 (s 139 b1622 b1623)) (s 88 b1624 (s 83 b1625 b1626)))))) (s 97 (s 99 b1627 (s 120 b1628 (s 92 b1629 (s 71 b1630 b1631)))) (s 88 (s 92 b1632 (s 99 b1633 b1634)) (s 94 (s 93 b1635 (s 98 b1636 b1637)) (s 79 b1638 (s 61 b1639 b1640)))))) (s 120 (s 129 (s 143 b1641 b1642) (s 131 (s 97 b1643 (s 91 b1644 (s 94 b1645 (s 100 b1646 b1647)))) (s 111 b1648 b1649))) (s 122 (s 111 (s 91 b1650 b1651) (s 107 (s 129 b1652 b1653) (s 110 b1654 (s 108 (s 85 b1655 b1656) b1657)))) (s 116 (s 97 (s 131 b1658 (s 125 b1659 b1660)) (s 85 (s 131 b1661 (s 111 b1662 (s 129 b1663 b1664))) (s 91 (s 134 b1665 (s 99 b1666 b1667)) (s 100 b1668 (s 134 b1669 (s 148 b1670 (s 99 b1671 b1672))))))) (s 111 (s 126 b1673 (s 125 (s 91 b1674 b1675) b1676)) (s 114 (s 131 b1677 (s 125 b1678 (s 129 (s 91 b1679 b1680) b1681))) b1682))))))) (s 136 (s 94 (s 122 (s 110 b1683 (s 119 (s 90 b1684 b1685) (s 107 b1686 b1687))) (s 110 b1688 (s 111 b1689 (s 119 (s 132 (s 138 b1690 (s 146 b1691 b1692)) (s 126 b1693 b1694)) b1695)))) (s 91 (s 123 b1696 (s 116 (s 122 b1697 b1698) (s 122 (s 137 b1699 b1700) (s 125 b1701 b1702)))) (s 97 (s 114 (s 129 b1703 b1704) (s 110 b1705 (s 122 (s 116 b1706 (s 107 b1707 b1708)) (s 116 b1709 (s 119 (s 126 b1710 b1711) b1712))))) (s 114 b1713 (s 122 b1714 (s 116 b1715 (s 119 b1716 b1717))))))) (s 139 (s 94 (s 120 (s 123 b1718 (s 111 b1719 (s 129 b1720 (s 131 b1721 b1722)))) (s 111 (s 126 b1723 b1724) (s 110 b1725 (s 119 (s 132 b1726 b1727) b1728)))) (s 100 (s 114 (s 129 b1729 b1730) (s 119 b1731 (s 116 b1732 (s 111 b1733 b1734)))) (s 123 b1735 (s 119 (s 131 b1736 b1737) (s 116 b1738 (s 120 b1739 (s 114 b1740 b1741))))))) (s 142 (s 97 (s 119 (s 131 b1742 (s 116 b1743 (s 126 b1744 b1745))) (s 116 (s 125 b1746 b1747) (s 120 b1748 (s 114 b1749 (s 110 b1750 b1751))))) (s 119 (s 145 b1752 b1753) (s 120 b1754 (s 116 b1755 (s 122 b1756 (s 114 b1757 b1758)))))) (s 119 b1759 (s 123 b1760 (s 111 b1761 (s 114 b1762 (s 120 b1763 b1764)))))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H3 :=
  OMA.AP216.finish OMA.AP216.closed_root
