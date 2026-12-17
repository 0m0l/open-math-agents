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




def initR : Nat := 0x200100000000000000000000000000
def initB : Nat := 0x20040000000000000000000000000
def palCh0 : Nat := 0x33a55e9faa37a33599322ea630ac9d2a36a8a4a1a06e396a5245723f3d9e98a2953b34627a5a3a93589a40386b6c3e70616d7c446f56469b6097638a90927d87778d484a3c4d86744c9c7b697896437e678e948b815965644b5091805f5d5373835c4241578979544755494f847f514e88858c8f
def palNc0 : Nat := 0xa3b299359dac39a436aaa13032a8453b3d952a2e6a3f52a6347293986ea06b9e58a2627a97389b40466f3a633e776d70449a7b4d8d908b41695661814a9c925a488767436c918e8a96607d837c894c657e863c784b735374809447645d595f4f4257497f795c508f518c54858455884e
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
-- Check adjacent subtrees in larger blocks to amortize propagation over
-- many colorings. Each lifted definition is verified independently.
private abbrev Cert (s : State) := PLift (Impossible s)
def b0:Cert (0x600101800400010000000000000000,0x20040000000000000000000000000):=⟨k 9 6 9 0xd0aec5350857a59ac19ca62a6b899584de58a703739dd2f047698a9a35ac5b978d132bd6eb72c5c6c96e368b71a0ceeb75b5797504ccb⟩
def b1:Cert (0x600101800400000000000000000000,0x20040000000010000000000000000):=⟨k 9 8 15 0x4e5402519d405cde93a5f997ce568973a65f2d968b40d4e368f1c68f399ab32ac57c857d521a7f9fed6a793326549cef6db138ac95a74ac2ae1407fb66960c9d5351aac90f3609abc89ae92cb66b24dca6968532cdded2cd15a8d28f8a645ac5a8f8bf1a04e5c2689345f3ceb74dd1dee3419a0c1483d0c9382371a0912315d27392ed397880619516eb538d9ce70897e0c5b9644ef2201864d90666505f6ca36eb4b3453c5029e450377262eea478f8689782d24879be422271478a43549d4f1408cb9e77b4cf28d01d5286cad9d2fc35a9cf0cf63d8088935af3⟩
def b2:Cert (0x600101800080000000000000000000,0x20040000400000000000000000000):=⟨k 9 8 14 0x296ee4f9e0d8ae33cc91f2b5e3d84feaa5ccde2e640ef23d9c9f0d3e48d46add46d2d51a485a00cc8b7b951990619fd50b6399bcce2e79cd3fdb8ce669339c29a76b99c343566cb696936d5384e111924a822694b8284a9b5db35e6ab526cd2f78a622ad83d4b6a68e9db3cdac46a033cdabdd66f289f698f6e380962d5998de225b43b672cd166e679cf369563389445311c980e92d45e4cdbe111464b456953577c6a310c9b2dd232d2cde71a8c4e2d46b5e599b6a8f99de4abc0d1186d9617ffc9cb31aa2722515833b674923d6c6a32d12c94a86b2ceb508854a39e7e3⟩
def b3:Cert (0x600101802000000000000000000000,0x20040000480000000000000000000):=⟨k 9 8 13 0x42add96a732bcc8e99aeeaecd38a357224638ab5667cd469f1b6ef34e4347bcdbe6acd47ea81cbe7366a73f596207ab64e6a9a8566e94e0970cba659d139301a9cc274b458b6cf1539a9774ece2b6cd9fcb2a694b5471f4b696df33e654ace46a82ff9364e72345b535269d3b66ab556916cc6f91106ad983385b79b669cce7799ada5670edee9ba9ae29439301fed5604dce4d09b08e56993d489e315699eca863bc589325f2ba951262093834cf6b9567620784c169d08a259b352592606cb4e906a5caab0fbb2d322722b51352359b4b54ace69b5af3⟩
def b4:Cert (0x600101800000400000000000000000,0x20040002480000000000000000000):=⟨k 9 7 12 0x3ac5fc35c853cc2aea864c650c0ecb40467c719c6717897197245b3cce6736c73335a034c95723c6dbe283315b3ded89ca0acf14aadbcf3c6eb8a9734d460a49a5bfcc932cc069b3eac9383489fab10a8ca69a96e3⟩
def b5:Cert (0x600101800000000000000000000000,0x20040002480400000000000000000):=⟨k 9 8 15 0xd52be96ab74e789199013e14ecb646036232d6263430384d03eadf304e37566a351aadcfbd2d56f8dd470b8dcc9e3c5c5566c401a568b7578b75567236da0762ee3eae939df06b90d6f2a0d488b9563309c59cc073935b079d3053af6c40f43cce66900a1c9a73a541c7902463fb51ccf58644ad98f0d354f72a35671962f846bea919c26304b45a51b698b80a9c9ab51e2cf7cef8473dc7b34aa46ecf170851f6a09b1cc26b16a7d4be704f3be6a4897c41a9257c34694f543220e1c66154b4025c3876291f8e2b⟩
def b6:Cert (0x40600100800000040000000000000000,0x20041000000000000000000000000):=⟨k 9 8 14 0x3ed3a85adde280ce16831bb90d92fa5caaa5c373d23ae069b489dbfd086e37561d38382cb7d2665a6e8e9033ad86d86a9c548983cb149e041b246660cd072984e908b2eb9240d13c7dc6422f69cc560ce8b99a9789488585667cced6f52ef45a54c186362a4980cd3f5dd855eea4979066c5c96134abd8741914c86d6db0ddb621a83f953a280cc29de53bbd38998de205116fb48628ae49e170bc92aecbb8574f401ee78fb0fddf6c08ad4988d96d845bf5f0818032ca3199a2d920334f19b635268a2c62eafbc46ef1374b964014b330a49116bb01974f06c3⟩
def b7:Cert (0x40600100800040000000000000000000,0x20041000000040000000000000000):=⟨k 9 8 15 0x2d643e4d36322cf247f0d12226a36a98c6a3e070df6bdbc45305f253984e66a703944d322296b881f578d8d46917c672708f9af6c0b31ed130f45b6ce688947c39ee57b7c9b1bf391b23539c96accf78b546bed7087cdc70b34c1a990f191eb7727ce184dce4d0392333d9a53847a2bf1ab453e7c961c17b97eea3668724655f168c0510b401bcd049f2b082cd6e77d9b34c472179a659447c2431f15ecd5e6b4c95107ed72b6ac46f51e96c4e116a159e2749ce9097e00ce181849caf6f83a418e9c9a0cde924ca824cf2247ae23ce68ed70627036c1e1689311c339e16b939a4386ace2b⟩
def b8:Cert (0x40600100801000000000000000000000,0x20041000040040000000000000000):=⟨k 9 7 14 0x1d6cb82246a720f9153370f064983b3c584d3909ced643b7de72b60fc04821d229b45b3c8bdab3c8b1877962e407374a113959470ea462210365e1b2c8d94477cd960e2410d4f728e0c831456ace56853a854c62b256ba4eb8a15049887591af3⟩
def b9:Cert (0x40600100800000400000000000000000,0x20041001040040000000000000000):=⟨k 9 6 10 0x654cbf3457045ba83712e217221598a439dedce715e34b549e316b78d543477be9078e31923⟩
def b10:Cert (0x40600100800100000000000000000000,0x20041001040440000000000000000):=⟨k 9 6 10 0x20683309962912f5e4f82ce69ce546a4b9518653b38cd5097f6b171454b5b2b170f368d6ace7255178a58e49b20ea726f159e7a4cf2078b083561cc9789f805ea47b021cd3⟩
def b11:Cert (0x40600100800000000000000000000000,0x20041001140440000000000000000):=⟨k 9 8 13 0x548ebd9337cb0b78d2384200f71f0209de87eb45897f0f5ae315b1b5a8b5fac1e2396eb1ad1d2ed455eb58b718160881229731a2308245ece3948d6cb5af3e70c861ccf27c76e795eda2a73e53e4f268d68a6cc6d09abac18211c1861cdf9e0d25e3b8ce60883a22c4d5858af01ace69cc528b7878c71334936b91e4e5c6ea25c6b14f0f79daa53561cd52b9218d4257ae549aa5e6c0e881d261e0fd6a89f610d7a89321faa009a24e498be1ab35c8f2a98c5a1a70ece2b⟩
def b12:Cert (0x10002600100801000000000000000000000,0x40020041000000000000000000000000):=⟨k 9 6 10 0x598174f1a658345ecc19aee4f6e4b43997994fefcabb759a6073c36669b65c985309a6de07915309a2492f1ba7d240256d3afec5381b668bb1a0ddc945e5bd3⟩
def b13:Cert (0x202600100801000000000000000000000,0x10040020041000000000000000000000000):=⟨k 9 7 13 0xadb6378b5a662556da2e020ada820691d6f98af5b6075b6e9e93975b6b6bd309b15e69f26e6c5019b161362ba56052053cacf6cffdb6ba58b2cbd3018659934ccb15b75dbbd8df2ee6de406d4ccf46bd0058e81953⟩
def b14:Cert (0x2600100801000000000000000000000,0x10240020041000000000000000000000000):=⟨k 9 8 16 0x11cc95306664193fb09a87f21e6e343917d91ab366666990d73cd97961834507e55963a3c9a6033f2d03a501d68b64be2784dd36b419cd1d265cb5ca4a898f0673fb45c6b1197340563c19f961368ac6837f2e4af20c3ac93b93419c5396f4f95993ff151e6134d9cd086cffc79342dd90d73cea93e5a0c2614e9406873faf61df3ce9f2509d4a6000675fdafec51cb92a4f96f4ca9c0c06a09262aeec1ee9340604dea6c413429b96b36e8e7e9052b68570667583937880cfcf729232e568ad0a60fb70a0cd81c4f2ebb6c301ad780d01cfe363ed863327fe00d903acf132a7e36ceab964b50bcf26bb1033ca09be0a9c8c06857b4e56e5999232d95c8ea48a9b93⟩
def b15:Cert (0x2600100800040000000000000000000,0x40020041001000000000000000000000):=⟨k 9 8 14 0x54f8642b1591509c9f78aa04a1b449b11968b5c8078b0cfa074da9b6513e3e6224ab99093f562c26da674c567b6991465916536c911d3aa78c50c9b24454cc686d8ac8a857edb334ba24e02a674d46b504d6a50cd2458a56a3231849e122bca6bcf94c9cf949b24b0dadc819424cc6915032f2c0688cc9aedca3bcc699396d97ae548388fc879a8d23ce7c016fcb4daa55d88f9dcd2a4a58b8ac269174106137db83dcf2cd24bdcf5419ecf16f96c5e5006e1709b23acc17a360654f13a42d4e78f0ba9cda533065d6c3⟩
def b16:Cert (0x2640100800000000000000000000000,0x40020041001040000000000000000000):=⟨k 9 6 13 0xb973ae57bb9c82e52b767eb8097c8489583e7881219e54e3201cdf2bc3c816444247692a52446e4fced6e6429d29978a97b4ad6e1874cf320358743⟩
def b17:Cert (0x2600100800000000000000000000000,0x40060041001040000000000000000000):=⟨k 9 8 16 0x12dcae841e04dc3b930d6f6593ce84881c9838db6c5f21f84b753f8d81cc6b45aac8bdf8bd99439b6d56eca1ce47c991eb0c23fad7a6e321beb5e9ad6e3438a4eeb6ad52c5ca8268d6888526bb5c3564ae544c7408ad6596a526e2c762b58e8b9664888cd9b65cf3fbccb9d2b172257261d3345c9f98f347cf361512443d375638646b1e333b1a74603c32c32cddb87544c754d3046a4eeb54e1c96c8ce6692ac86f2628c86cd2b00d6692bd06b072cc9c78b1789251281729614cd49953f1c34dd288014a62f71b231acd21ca0099ebaa66c70c891d334d0a61935afd6c834d8efd4ebbb35587ea836adc6d3329828d1624f541dd6e39db0773c33074183954df063cd8b⟩
def b18:Cert (0x80600120800000000000000000000000,0x42020041000000000000000000000000):=⟨k 9 7 14 0xa4b9ebb596f70194cd86c3718d4078640949aeda60b0f6ff322116570f529520086bc2eb237ea7863c2a6891671fd6810f362d17cefdd17286a47405317f0f6b74ced61a20cdd3b5ba58b3666426e56f4f46830a9f2c5112a7a65c8b1acaa9ee91d183507805e16e96a19036af312603⟩
def b19:Cert (0x600120800080000000000000000000,0xc2020041000000000000000000000000):=⟨k 9 7 16 0x199cc9d6e9fe366801d26f80a396e4e0689d80300e549a317809a1472ceb9665914f93d9a78b259a221b9d56c35ce2c3bd86b9c7955ce66b8188d24b94d31495e3a72311cbc65bd718c7cc096e63b01b0d5262e4b0593e94c76637c18fd78c258847191096f9f76b1ea7b2cc062ce8b⟩
def b20:Cert (0x600120800000000000000000000000,0xc2020041000080000000000000000000):=⟨k 9 8 15 0x21aa4a5aa9da44a2c56b770ccdeccf4bbe6291230d3209729d926683463b220f09355028bb9ae40f492ad48ddf538c227b7f20ad7ee35a54b335a24666236af3a1240f4be2c96d662b24af6c46889aaa122e58b91ea9d4d12ba179618b9585e29b04934dc664ebc74cf19272fa993f0841b314d5633602f7aa0cd072b96624c07d5fadf50e2f3e4a56b9a2e1bf096c8c96b847c7c29986d3a8c88dd387d1e6c19a67b1b910ab8a5998ed727422a992688932dc46d4dd225ce826d162179927c6d166c6180c59d6576d30eb79a63b8b25b27c66594acb27798f4d9993f5226078c9929ba9311a8d1647e512d47c77903f8a66759668889cedabcea8a69b8d4b⟩
def b21:Cert (0x40000800600100800000040000000000000000,0x42020061000000000000000000000000):=⟨k 9 6 11 0x467b88943af0e803c9ac761bc4c298b7f924d99b8d5ec7c8aea711e9a33c3e5375ec042a45c5316a43db2dcf69d39dac375b4c5e673458ecccb⟩
def b22:Cert (0x800640100800000040000000000000000,0x40000042020061000000000000000000000000):=⟨k 9 5 8 0x233997eeeb579d314b9db87833062ac40153f523920d723a0660c0b⟩
def b23:Cert (0x801600100800000040000000000000000,0x40000042060061000000000000000000000000):=⟨k 9 6 8 0xd38aa31522c5732035edc8dcca8ed2838af32a7965a5868299acdbcc861d2dbe66459911c28c56420c0b⟩
def b24:Cert (0x800600100800000040000000000000000,0x40000043060061000000000000000000000000):=⟨k 9 8 14 0x86fb18ee575d7622d3332c13018e74f1922cde264b4cb24f101ba2c51cb61adc1192dc0558dd145803e065a8de9a0da629c8a162979846836f348d42456c35087422e49928b25b8ad96ecc41de488e9928b08913200b51f1359b6a84ea69128ccbb5b6dd76c5273420cd0286533f9b53a49b0f0b61b149261ec35eb88dc916b6b3106a019a2e3745019b14ebc96197a3418eb4cb9230f6bcc8b7c1c4b7fad1a02c96a330712700896c56259ede6256ea8ae7a90aa7f64aa42a6ac5ba9c45a2db064b40b999563345161b351c0de6155e57b39643dc61b0cb71e2adee056cfeccf1b299e28961c26ced70c352f92edd40b354e90454e7083e1853⟩
def b25:Cert (0x800600100800200000000000000000000,0x42020061000000040000000000000000):=⟨k 9 8 13 0x20da9c93540d50cca76b160b0a00c979ce70944570b0b15d335eca5ce452039c8022c157982d339cb9005eda0d8699e079c92d5180f2cd34c5e0033d92d5ec075075ce401162cdd5883bd30002af14197390115a12163e6691006bdb02c26bb1c80893beffad7a6691a2bc7c6af5b4c91a4f0b51a1ddd94c62cc6b525869cbfc8e88aa9af11387a0d800d154f99ae4e66c8d460aa7f01242b006f239a643⟩
def b26:Cert (0x800600100800010000000000000000000,0x42020061000200040000000000000000):=⟨k 9 8 14 0x1528754a135ca935a61a35e2893811d72a4d157235ae78785b56b9455ad7235d4f648498ecb54d070d8b7483040de87962e48954f72b58c5e7b588d74c00aee5b06274b95b753f93b589329e2e2c95f3c502e4690e7f6ea3790a5be7e4223564b596873c674a9dc39c345366a399b6a47a9f98ee323443d9c8d238d4968b0b84234572c3dc9c2ed73b58f5eda911351b8b0e7283c551af04b5dabc23e2eb178a14b12603⟩
def b27:Cert (0x800600100800000002000000000000000,0x42020061000210040000000000000000):=⟨k 9 8 15 0xe4af17b4ed0e4834e93348de1ddabc2d951515e48f19a327a670cd20435d2d22492d734f926378f4ce431679e095eb40b90bcdad940896c778cb5325b43c1a1cd943be338b957994ef59cada6efc2252b521a250f6aa421a914ed95f92b57992d22c877cab49de9805fb334e1df6a9605e354f02d668b53be664b43813605d39357af32b56733781d64b48b1668ab4eb699e29cf781cc57991344436446b3656291b65d9c96a3⟩
def b28:Cert (0x800600100800000000000000000000000,0x42020061000210042000000000000000):=⟨k 9 8 14 0xe481eb78d725156b6ad15156b1a62c33ca05d3269aed5ec1cdad968705bc6446e0d48fcc8a334ce335456f8dc86235c934c556719a6605a8d94588a63699b1085d70e1f0a47163d39a42471616ec4729e6f4b9404da14c62dd247027e5330b52d768b0c6a8cbc688624ed6a8a08af5ee9170b32dc992d7e724cf02f6be532bbf970b6ada6cb16bdb0192d7e530c7afde9883c553bf7855e70b4cd4b8585e66356a25f169357b81f1a6712f1468cd06d4ff9b9a79863b99aa45044cc6ed01c4b02db2e5d4952fcdae401c1699216b9da1c6388d629fc8376213862ccd3098dde6d587ae669c2c5f0d7235a8d6ab5227545190cab⟩
def b29:Cert (0x10000600100800000040000000000000000,0x842020061000000000000000000000000):=⟨k 9 8 15 0x4963dadc2e16b9029cd36996a100f460b026ab14b3612643f0fb9a578a3dab0d956db4abe135f3b4f986d8ac26b9147a36480cdad8237580d26c9013039225ac48bc289b7c9140654a37265fd856a69b789c9556247553dad01dd1d6f4e06c1c4abfadc9fde52c12749f3c696ad38575fcdf6a97559254e54c261a14dc9c2c9e964934062f3ba94b0cd9996db6eba0cdac530c61a75bd36da6c1aba42c332a689b7f1b2c12734f269064e5d7de8e40a6e5e2e3036b72f9ca6ab4f1271769e4c333a1a41e2a9d798afcc26d3352e368f7d4d504dd6663b7553bf039ccc8805a93⟩
def b30:Cert (0x10000600100800000002000000000000000,0x842020061000000040000000000000000):=⟨k 9 7 12 0x2ed91eb5781c15ab41deebe5c2dab857be9cbcab35e1e4d8c714a0c39ed74b4ddf93b43875cd3edb4c5e0739548a3686d356f4c9db430b0e55608ad6e6cbe5b93e5bc5992aa184a5a508d52683a52bfbe6a71572b418e5a2a93366a3⟩
def b31:Cert (0x10000600100800010000000000000000000,0x842020061000000042000000000000000):=⟨k 9 7 14 0xcb4382b5e975d4da4956f42185a2d5e43c7b521ab305a47320e7b5c0da676dcaf23a9db75b2ddaca92ce92c16b94c925baf0069d20c4986d06eac720d7596a22e54d1b259a2cd551b079d8dda0379220f0b01b2950072ebdc46a7381ae7a2d01a909694fc868b40ea46e6ace998b6df088f8aa4e66911a8ab0e6a3⟩
def b32:Cert (0x10000600100800000000000000000000000,0x842020061000010042000000000000000):=⟨k 9 8 14 0x7264725ab34cd35dacbc039ed71924cd21a27dca5bc5bf3c5e3d062a974ccd32dd4b885982a79b39be12a46b02e46b032756035da23668e44e6134fb84d8aec1a9a7013d53ce99b6d9a03179c67a946b510c39a8d157b4a699c8f5b2038bc6ae103e1218775e6d60924b66ebda2a4b324f95d156817ccdb25424bd3d26f9a665f743af212634fb6103c8356ca7cc06dd0cba18580c9224204b4e848034699c89a6db459d44266b54d08e1cd16cad1ec7ce99baa020bcd46e3⟩
def b33:Cert (0x80000000600100800200000000000000000000,0x10842020061000000000000000000000000):=⟨k 9 7 11 0x2b138d81a74e061b74836809673b68ec555cd30c933f892a36a59926eb61a07b17259a7697b49f74e581d2b93c2e56fada1997ad62f55c8bd80bd563c0393ab167967b496a85be59d5d8dcbf0a56d53aa4b52c4988da388df262c46d1d162a0ec5ff3e56296683⟩
def b34:Cert (0x600100800200000000000000000000,0x80010842020061000000000000000000000000):=⟨k 9 8 14 0x2a7b2de059f604b2e86cd26cb79fc099639345d3db3d5a91b392e95d344ee15259c0d272c3686d72fc695186d2ecf6d8ed66cb3b9c0f48eb94f5e42d459e9664c9b3d58b1b2034b366597267b4d24362fcb01b01d2e91664259f8dadee5f2cd4b1272994c0e53fdd2bcb9481e8391b3edbe55bffe77006d6fe9f4954edca59a0e76d1d8af2f5c83150e5619d7eb4ab865c98269730dee677a55081dd1cbc5a6c9a72b3eeb7063081348bfc45a3c0d4aabd2d14dbdd3c2db6b6dd55ed8b36dac5d5bcd967f087eb489eb5ab519904db997e36202fcb01a7b6073972ebc12186df0442ce59f8dd29629624dd68391b709a136b761369f6a5b2d062729673972a013682973b58f72f1b43966950341853⟩
def b35:Cert (0x80000000600100800010000000000000000000,0x10842020061000200000000000000000000):=⟨k 9 8 14 0x3edd6e88324bb48941fc819187da990086a031725cd70b84540a79f24e4e734153e58a6eb6943149755ba659cb03f6e4494e973992c1540967586d320dac40ced6154b91b595824abacdf014d874992e092ae0cc53ddd49878588df66b0782344b81e0c36b6dc2c53845561b07fbcb3070b70f14dd614666437092c62d3681e862341d2fd83cd5c212d49a0c468a5abeb385a547201fc6d2f304f1290c984dabf82548b574c26e0db385a8e15d984d9242d92e5986dda06f742b70b41893⟩
def b36:Cert (0x600100801010000000000000000000,0x80010842020061000200000000000000000000):=⟨k 9 7 12 0x2322799211260226e9a4817c3579a2b2af315dd5ecafa4192997007391ad4dd6f8962f089e28132e307f61b58bf9ed6132562f27acdf28c20ca8329d9292e577b7cbb6db67b483e4cf3026dabccab6db3c7cdb356e1c7ce137997f7c8e37c984fabc6db579df3⟩
def b37:Cert (0x600100800010000000000000000000,0x80010842020061001200000000000000000000):=⟨k 9 8 13 0x885756f746caa47883f2cd235d2568946b2a62b50f49c189052b5089149dd6cb7c88ab32cd48731ad687985b56b95a5c8d7236943864f86e902c38f362c97cf1230d3a3964ac354e1ed69824a4dc90749418b649f10c894c98785ae54bdd78a2412c3953440878c5f8d86b90d984593631797a996396c3449c8de0c346bf083dae6692d73e1844e112c794beb5cb8619c0125ccd30dc195a6de23620eff653b8578e7ccd5ed74866b94183c9c01233dc2d12f252dd812810f3abd92cb70da879ac2f338036a0fc6e9f21278bc435c2d9bc972b2552d8bd673b782e500976a3595603⟩
def b38:Cert (0x600100800000000000000000000000,0x10842020061000210000000000000000000):=⟨k 9 8 14 0x530276f776e54e9665903cd9da8774501d32832d30094629c3cf6dd72a609e014d870ac414caf0609ee4b7ddb27e1dc52c1d8f40f8563f2badb34e07a4e5e2d4521ec1e0b259e930db1d0a004b051663cd2819d68a0b123361a2cc9695f6f94ccd2058b30659b51ac1f164ba443f2c56ee579ced21ace3240c99a6802d33212ced48531d9be5d2bc21a8c499a4d34c2a73b70b34bada67e3a4f8b52387365160700a87b5ced8cdd73b78b299508b6806ca04440abc1fddcd42e9b65843b668a45e4f694683⟩
def b39:Cert (0x800602100002000000000000000000000,0x20040800000000000000000000000):=⟨k 9 7 12 0x3af26401637f257b2d7eb5686b0b14bd765d720739375a2e168a5435c257b7eb5c984f44b6eb12feb01b5484af6c6806ea8b5499a5c2ae87195aaa56d2add9ba896a35cf9f84aa48dd015f1546245ceb06b2ae535414af37aa5b85e411259a802ecb⟩
def b40:Cert (0x800602100000008000000000000000000,0x20040802000000000000000000000):=⟨k 9 7 12 0x129154ae53b4f4e75edeabf7510a0444f08fb4bf2571b52f2ac59a269022a6abae86ddff5ba81616eb77ed6f5795e79e5404031ac14ebaf1d86951f9ea5f34cfe434d9971860a75d85e5eb055e68c5193b3bac4b⟩
def b41:Cert (0x800682100000000000000000000000000,0x20040802008000000000000000000):=⟨k 9 7 12 0x4207fa501369965eafd003ae817b73b5f8237c7131d78e351abc01a816669500ba3d55e38cdfe036cf01a03c262bf40f928f8b94c1d0682ac4b248d1ce4b45b8950fae4680dc6ba8968d0d469582a825bf78012f1e28a32b2c0b⟩
def b42:Cert (0x800602100000000000000000000000000,0xa0040802008000000000000000000):=⟨k 9 8 14 0x19362b89b4e34cb851a4be12a06f2ad99f2b32ebef7a05468a35436bd5dbdd7c7d6ebc4a313e1459de6aba512df395635913548d6deeaa391b0f178a18542bc7c6576893855e48b1c65c6558d64b4df7112d2ac4b15222f2402c81acaf1667b4f6d01a0512d79a4d1642f8b2d2689644c76a11448c0bf2dd716b7358aabce22276348f6d9afdc294fc49ccd0ccd73e595e35ca40f3b647d669b2c59d2d221501fe940b3b2d901a81af18591e38b8a561959605f64968387a175e0b31a01a2aad0d4695c73⟩
def b43:Cert (0x20800600100008000000000000000000000,0x22040800000000000000000000000):=⟨k 9 8 16 0xc486e56e34cbb1b4ba9f330e9acd3285a746629753b153c89ee08904cc1ae2f86b67d98d1a6a9bb2f9e2ad0a7cb02d1aa4e546f4eca9eb33d1b73a9eb378dbe5a254ed950c5ce5eb02db275d52a38daecd4bfe7e37d8c744e984d3263d46d9766437d8c77ac99f2de57b61774a7d0d6661f436eb22e535de7689e34cce462364b8cde21327f5d6c5a0ef355cebde516cb5184d62663d6134c9d9a2ec52dc6d6eaa68a9da2f4635d993385b285b3fb7a85b85f8dbad890643⟩
def b44:Cert (0x20800600120000000000000000000000000,0x22040808000000000000000000000):=⟨k 9 7 10 0x53f5163c6bd025b778012db9adfcb49895a24b73658f34c731496e22ebf66981bec2672352aa7739fe74bb9cb9f186fb9ca2c78d3a08937b035ca5831096b5816bb5b329afdaf3afedbea7c235b99d354b0d4b⟩
def b45:Cert (0x20800600100200000000000000000000000,0x22060808000000000000000000000):=⟨k 9 6 10 0xe5b0dd68bfeb923c329fa4dff9616baa6cbe5b8dbdd4f96f6e6898e48e5b73b87f8c79104d7a48e976d9626effcb0b5b65b8e932fe7e5c6d4efac924845b24859197ecd29590c0b⟩
def b46:Cert (0x20800600100000000000000000000000000,0x22060a08000000000000000000000):=⟨k 9 8 13 0x1cabd9f8ec94d2eafdfcdbfdd576cf963b5280b1563cdff2bc554e969be21b66e87690fcb01a6cd5482ad8202b6fb37dd3ef2e501a76e6b5e0f7413ff896b96b2a57e5ca6e9ac3a2cdfe7e79e7fb88db7ddbf746dccdf6a58269690d781358b9ca9ed5d958a2b9cf8feb04f904d62ecbd523e162e152dc7299ae03c0cd7ae9fbecfe316b581625ca5689fab4dce7f4e56aa9f900d71e2bdaebd6cfefc8872920c4a40a3450408b7e6a82406e1684b4481d7b605c33⟩
def b47:Cert (0x808600102000000000000000000000000,0x20000022040800000000000000000000000):=⟨k 9 8 12 0x366d6e16a980ecb5a6523bad17819ee7b0d03f0b19b742319a078d20755d7f4bf4fe80978a5c999c5c29bfc49e697e12aaca6c8f548981633453232270d15b3035db402bd4fdb9ad6c321bf4a003d72dd6c794996089712a54982d715469f0cd3e7e5ae63402f0b22f14d24faf770a53ff204d539139fde304b16defecf632a754f44b5aec6917b3d8c21b53b3c897c319a336a765c06e819e4c96897634b844c0b21bac2e771b353b4afcb⟩
def b48:Cert (0x808600100000000000000000000000000,0x20000022042800000000000000000000000):=⟨k 9 8 14 0x62c129006eb71adc0a6d5c60b7c8cfb1edd199e295625a25cf07f8d1af15c70fb9f172369ff3fa043216148b52634091f0a13509c73aae1f8d5252ffb8eb05c149ecc56cfeb1daa549c0d2a483c4b0b1153bba373d182c7ba5ef295ae53236c91689e57e30e0b3ca562df3c415635c3066c2e87e11394916a4ec7cabdb15c68e1a91546be55bc88bc2290259e4669979637a92c7eb406f0d110a4c96914812ea76895ed8ae3878abc229025aa46bfe605a2a538750212d146b554a2ae2028622d0e1da8d644e33c04f1a66f2314b81221b75acd6e64378e5ce590b20084f708a35f2ab7420a89457c3619172994b0c26e15d2938e683⟩
def b49:Cert (0x80000800600108000000000000000000000000,0x20008022040800000000000000000000000):=⟨k 9 7 13 0x3270843f711afdc4b29afc451ac4946aa87efc058235fbf051a3022270b8a2c0e6535435623776930e9c4badf9ad6c3455502a1cadc27ad3813f3c55bc08a9d6fd68d478a34e3681117d1c329b0b64f5468b4a1f98964584d55e27d906e24e029d12042c1a78bc3489a31670ed58f840c0e53362d178415a91345e0b42cf86a9f468a35c73⟩
def b50:Cert (0x80000800600900000000000000000000000000,0x20008022048800000000000000000000000):=⟨k 9 6 11 0x2ad1d7b6298f5036489896aa9d9e8f86e3654afe0981e8a1b8edfa64bc1500a3829722d54e45eed63dd2d7e4258a8971e82f8fb7d957ad68c6b⟩
def b51:Cert (0x80000800600100200000000000000000000000,0x20008022848800000000000000000000000):=⟨k 9 8 15 0x6289628971f79be7e3716f9e13885982d22e25a3e1c670f3244ae824b1ed6eba053667ab2238b358bb2f0ac238c5a7be0b0299137dba7165562a1bd0a58ef8e36cb85059f96559a4bf610a8776edaaee91912e86c54e6cfe4c61bed3a72c79a24bcdd87b6c095eec6371b7068dcb87e0b3a7df2950d394a9f9aabb7e192d07e09614c9689feb6c77cd105ad67b48f61c36399a4495233bafdcab8f2f24d64812a5de4f5ce2cd67b112bc9025d566982e4b8c260b22cee3c98abf04b5acf6d812f2c0b⟩
def b52:Cert (0x80000800600120000000000000000000000000,0x20008022848a00000000000000000000000):=⟨k 9 7 13 0x15339c27131d78e35da236a7ee3aa6a7eedf9a8853f0c53fb4526d952ec29e0d385f2af662ea9eed3afd970c34213eea7a0b7d9cb302f927b7438e8e8357b7399cfb7b1c44c49a1c0d399a8d779a7e470004b5ac46c0d9a0509599430b42753df61d3548b2d35baa953b3dbecd87c3⟩
def b53:Cert (0x80000800600100020000000000000000000000,0x20008022868a00000000000000000000000):=⟨k 9 8 12 0xb417402f93700aa395c66fb25fbc96e337143446e0d47c5a96698a85aa2268cd209d18089f93c5449124313454f225560f16b9f178a65c7b8f87795044bc25a07c1aa37e609718aa8ce1be8522ea876aaa8c89af38b2ad1e9a0be089d56bcecf822e40168e9f54cbd56268cd7c225af5e29f1475cc46fb30709b551d774525cabc34e00d1c1f93454577c1c7a277eab53b6683544f351a075e50df9f2b8d6b⟩
def b54:Cert (0x80000800600100008000000000000000000000,0x20008022868a20000000000000000000000):=⟨k 9 8 14 0x129feb7f9aa4b55543d990d7bdb284d42f609aece8093e1bacf60931982dadd19c214feb76b3f9d8dee79e8a96d9cbc43074d6eeabf2679f66eab7d540d00b3e1b87912c7d0a5dd8dfefe4adde5c64085955acd60a5b258fa054837182d7bf56b96454a3ddac3f2ec960c912012134551d92f621da257b0ed7005d536491ec192c5a0c8982dc531c74ca7b5c221630cc6955051e2ad3a6ab7ad070de4b1f82b853ba9eb30ab767a3⟩
def b55:Cert (0x80000800600100000000000000000000000000,0x20008022868a28000000000000000000000):=⟨k 9 7 12 0x155e6b8d55cf4755fad5be6801d90d305aa4e70e5338489744e1607f0fccab1550b931c071aefc2af8bdcdf753d31d61284fe7ec99b7503c5d1bf3e5b03438d6b0617cb96eeb7a83440afdf0dfe68815582e3089ca72f7f3cb155ac0b⟩
def b56:Cert (0x40000800600100010000000000000000000000,0x80020008022040800000000000000000000000):=⟨k 9 7 14 0x2b6f730fc5b9534e5549d3c5c2821a9eb33db97f9450280e51d674d36c1293bb8adb18ad4a1672ccf681c144690d4988de1baf0021ac9247c8f1f266844a414d0779226dad5a2407e179da6f24475bb321a15cb9cb6076a45210643499bd7cb5ddea86d30070b766871d9d4e99e3b5eee74c2d8773412bcd6680f6cb3f4b0f6b⟩
def b57:Cert (0x840600100010000000000000000000000,0xc0020008022040800000000000000000000000):=⟨k 9 6 11 0x5a98de38932f2e6145345e015d33c0b98514f96f73a94ba49d575b6478b668ec3a611d032ccac20a64592f7774a9e97053bbcfed33c00aa7769266c3⟩
def b58:Cert (0x40800600100010000000000000000000000,0xc0020048022040800000000000000000000000):=⟨k 9 7 15 0x2c6d4df251dd7667b366da68e727c11674c86fb7418ad864112e0e1672cf8bdad80cca9b41984bacd09eced6d0223a699164b38a75365b88df6e562dc02cd67eb5af9a227c674d16d314603509a250614ec69d2591459a825845a930dabc830d22d4a976b3659aa8323d4acf724d970754fecf62d81dcdeef14967a375bb900da9dd2e667db789ddd06c53f6699a9fd2ee4d9ee49fa513c3018cf23a6c3⟩
def b59:Cert (0x800600100010000000000000000000000,0xc0060048022040800000000000000000000000):=⟨k 9 7 13 0x24d25b55e5e761b026985395a1495a5ce045395af4da0a39249a2676f178a28f1691f15c06f13924d3b5af4dc6dad5f6a45b3269853a9be5b5e570a42392c2e79057ca3ac0680ddae5685301af4c46e9aefa3439d31d2a3e4d33c6d73b6d7ebed03be57699ed799cacec25667d345a843a7e30a6c3⟩
def b60:Cert (0x200000000800600100000200000000000000000000,0x80020008022040810000000000000000000000):=⟨k 9 7 12 0x8c8d4168548d2d643a6a1ce8a1790523486a5c65930346a553df3c870cd9353806d9eab80dfe613507004be59512e19d7f67f1374035aad5185c6f2181753d71bc7f7359ac1d884266c931c75f58a5f2a9e440b164107c3⟩
def b61:Cert (0x800000000000800600100000200000000000000000000,0x200080020008022040810000000000000000000000):=⟨k 9 8 14 0x1c37085fdf26106ba9e93019fd2c265570582d228caf312e560889bcd2210f16a2c17e903c4bc5a43f4c1de6817e9ba7962cd6b3cc67cb549002d3354d4b04d57959ff97efc993628e7912c0b866b93eea3d3e502868ba28f0cc1aff9007cbc5b014b2bead62cca7b85c8e044c1af17c968152c4b2ae531cd6e2423ff73dbe7d4ef9694f48e44e2fb9f27cbe8a9ee11d7aa78b586a5d6f48e4452267c3⟩
def b62:Cert (0x40000000000000800600100000200000000000000000000,0x800200080020008022040810000000000000000000000):=⟨k 9 8 16 0x1536457fcdf766ab2bef17964b63bb06271ad7c85e79695f4df1b03f26ceb78055a9603496a5e55ca5eaebe1049035afd69bfc8f4776222f5bc555f0df2d680b8c9301f5b54d4be1b02ef7ad2ef74fe6a4c36a764c02e0b44ba933e2400b0514dc14dfe192ad79a964b508a4fb4b84ccf3e2a776100162580d222d4af113341575fdaaf264ad6058d72a0a078968b62873b5d98d43395c2e4c1bde6b246b5ae1d60de05baf94002866b9508b3b66954e862c5eca590d73e7ea91f1c6202dc689087fdfa6f4d2222717a3b384c42421f730cf9e6fb44e40b55763021d4ec46fa4c7675ec6867b9cfe61a96891745aad49c690c99baa9feb58b8889e290d07c3⟩
def b63:Cert (0x800600100000200000000000000000000,0x40800200080020008022040810000000000000000000000):=⟨k 9 8 19 0x48d25b1dd83141091bec89195e0b7f2fd6d9c4f1a21e983d4f7cb166b5aad7ff73e3ea3bb0622237dd51a4860ad7399efe3cb7db55a734e17218d73b578259564b544ffcdfe4b57b5338bcbb4c2cfede97503057bd30aba9ed5782fc6c1e3297f93cb01badcab167eb6ab98d01b43161564352e5796a715552d68e76d1c494b6da454068aff271b0321c339ca8a0bd917a4107458a49b95517ff5741565fd3c833c26d9b0845ede4c5982d1e19f0d800b6ef7aab4c5fcd491266c99fd2ca9dc1739f13b586534419f2df2c4b3c8ce84bf60ce5be58d605e2d408dd5bed270c508aa94a39e414c269320093b499391500f1824cba3259b8b6eb61a3e5b17c3⟩
def b64:Cert (0x200000000800600100000004000000000000000000,0x80020008022040810200000000000000000000):=⟨k 9 6 10 0x3caf6455be864b5296a73e567d601635cad1d7b0d4330c8d067478a05a9385a0bd9d92bac03c6b5537fe08004a4c86e9e5baebbc16ed74e0ff8a482b7699a67b5c3⟩
def b65:Cert (0x800600100000004000000000000000000,0x200080020008022040810200000000000000000000):=⟨k 9 8 14 0x3cd1d7b1e6148b5ecec21a5066993b52b46aa05f4d81800886a4c32a45caf6e5d5a95dd7f5f87af5b40d394de8064b506d60b56f4a5234a5fe5a8c59a2ad2f645aa8143a6254882cbfa6916e79b1d7f4888320aa4099956ab614254e64754e7354c306c360ae925cf6f932a9cc8cf6d57ac02d2695e2dec4aeb00bf2c6b14fb08e53fa9bac1be08c773b4097b1130489365a9eea816c5c7116ab71aa5e8dc6dde147a51b42cf868ab44701ac9b0c921f91572ab5aa95f630739b382dd181635aa8a40bf1b5fa0600221a936552e936e8041fc96b49a00ab49a016bc0162ce7347039ed95a1fd607a2d516b52128d70592e2d7721a96a91702d96a94b468b8df18577a51b42cf8767b⟩
def b66:Cert (0x200000000800600100000000000000000000000000,0x80020008022040810204000000000000000000):=⟨k 9 8 16 0x95a3af64545a18d149b2dd398eb04403c268003d697b7652315156b1a705a6d555ae5329913fb967959c97d9eb3401635e283a3c502e0806f300f1ad2b25a9781eb9554add38737d84d567ff82014ed1489a9391b67af676296aa6ffc502e1990d95328b7c21ecf5863b651263b48fcb476a0c0b2263b68270f89419767a3e1ae57b3b0f2050cfd69174ac3cae174a02c6b55025ab2555ed82e1d28086b82e154f8537de67ef9c9128fb2a0870365b18b4e8a5f964b496a5754e52420fe4b5eafd5529485e1111256bbb92d6400b12c52420bdba2a1088089a0d1278a95a3a1a4ddd30aecae7dcf32edd42966963d0625f0f8b⟩
def b67:Cert (0x800600100008000000000000000000000,0x200080020008022040810204000000000000000000):=⟨k 9 7 12 0x1f2eee037f9826a904fefc6b333dacdd06ff37516ea479ae7dcc13210625d6f5033787f9c267f644d97bb82d6660921553fbd1c282f5a104980d1154c3c69970359ca4c898cac3812911d57b3⟩
def b68:Cert (0x800600100000000000000000000000000,0x200080020008022040818204000000000000000000):=⟨k 9 8 16 0x1634490bac766bd99488d38c62c26b07adc6832eb5ce57939309a7f794d2122f2c592df2ecb9ca1f6b44df3a580330754b5a940c818edca4d01855f928f55b6e5345ea0e05e467bd5c3c2bd40fcb1992df17590d9a6b58970a47762f69cfdf2b56ba1be3f1b34518970cf552f1a12d23c89c8d3b2f6b56e824024be73e06980c06b28083f929739b2f391a6d4f005a8f17544b5ac59ced0154e9b2354b4ac96ddf0713e980b071a6b59e45bd895ab7896058ed5ec258382c3355c148ba502d5a12f073905511cde681c8baaec90cab3dbecb1ac1202ec68b7fe2e44bb9ca67f15e2563f2c6b⟩
def b69:Cert (0x40600900400000000000000000000000,0x800020040800000000000000000000000):=⟨k 9 7 11 0xa5108a5cd9325c764e101ed3a5cc0b1e6535569738604008b3c8d7d1ad01c8f5235e9c22670e96910bb88d01817559e42b9d11f8e15574364882e4ffc1426b57be7d6b405f00db4ba6a0643⟩
def b70:Cert (0x40600900100000000000000000000000,0x800020040c00000000000000000000000):=⟨k 9 7 11 0x19b27aaf5570140b11b3464d732278b41bd7179b0c46dd40e007c532648394b85e8d8b4545bc31a228a4cc2c06534038c8b1513f003f1c2e4e1133d1d5679510702e0aa2383574bc7116ac962eea061cd5782ac0dc643⟩
def b71:Cert (0x40600900200000000000000000000000,0x800020040d00000000000000000000000):=⟨k 9 6 8 0xc903d65f2035e6c36496b94f0bcf1e4b62df3c1f69334755c8de4957a781a54c515c8e338e13ab2ae043⟩
def b72:Cert (0x40600900020000000000000000000000,0x800020040f00000000000000000000000):=⟨k 9 7 13 0xabc4040a045c2260e85e6aa016fbac96d0de24d1f1468f562bec8172364af764a378ac1e2c178137d18a93702d8be9a838a32e00b1e78b742add5776ef00f3259a4b9d8fd3f7f0704ce17e9076ae3e80b22d16168695385e2e0643⟩
def b73:Cert (0x40600900000000000000000000000000,0x800020040f20000000000000000000000):=⟨k 9 8 12 0x791e3102d621a60b589462bd7d2a055a4cf47c315510b2374ba719de4f8e335ab5a881c2f0c86eb14e7d1e91e2a80c0f452eeb5b25849173d303718d3064b15c0ac97d58a910c70160c968e9506ab8ae31563d44964cf874b8b6e899a0c2fe34ab464fd9ff950148e95c70e26a2d2a62340fc16916a8fea4b0591b9620d371c0c8645e2a2b5a3854ad930932c2d457c48d50819a6c0e0f78181634e924484d9a3e1f8de489c0be01b51728398f7d10321a93⟩
def b74:Cert (0x2600900000000000000000000000000,0x840020040800000000000000000000000):=⟨k 9 8 15 0x25245caec6194d510a43aca50d08293b4bf3bcaaa8e14860b0c4b9cf71181d0ed2bdb72e72a015390fd2a720a4c123917aaa003f3059260bdd6a148645076e0964b7ef00a20f43055ed9d68a2db6428f29e2910640889f8bd879900a68ed6caa463b2af7c798cdb1a47128191654c1022a2382896a920a4eeb41c2c2d1d7b2934b0db99061575ed8f385a6fe02bb0c56dd623⟩
def b75:Cert (0x10000600900000000000000000000000000,0x842020040800000000000000000000000):=⟨k 9 8 14 0x35656af395be22b3cf955101a6d9f3ea8807325a4b4ab621922bc21c8c6fa4d530e1c94a1ae76c510c469b07b90aa1a6a4c5287364d7454bc82b827c9e98adae5d654f19a46985ced21b58970eded479dbfd387871ab1a679dbe52d5c560b4169736202d72fc6bdb8519620daf0a86eac3c9557955c825a9c2bc8637fa5ca1ae6404b45e28a2a1a69106481fe36288755b0527595ee1c2bc68e286a3⟩
def b76:Cert (0x200000600900000000000000000000000000,0x10842020040800000000000000000000000):=⟨k 9 8 13 0x2948eca45b25850ef2409825ced73b2896caecdcba5e390b5b521bb36565766fccf241c0ad5751c3a1dad5e5279932c25edd57a971d7b644ff3d198cdabc0b7ca385f96966cfd6f0718409121e69396ca24bdb695214fcb7263355384f944a79b9352243ce1b8d46f6a05e2d8390fa9c6bb7b8cae4ce6b738655af6f5ba7fad466a95ec059654705edd5f8ceb04c8db4af5390d76c290f868a4c1ef334089844f8e0877b58054c8645a2a532ede4434cd26c03f825456bdbe4bf08f8bc3a1965d6368163cc829391b436288995ea1a3362b37dc2c9d19a26286805aed2189683⟩
def b77:Cert (0x2000600d00000000000000000000000000,0x210842020040800000000000000000000000):=⟨k 9 7 12 0x4d8177ea8d5df29e3ca419e17c4e9fadcca7b7a5d6773d94fd3a6dcc2c468d5d6c3b58177f2b06e61724ed5b90abcf4bc952a5aaf1d769931222fb36a44d14bbecf172b439c2bf321853a7ec0638375d3f74bf2064a1419ea4121eb31222ca6b1e4901b9953⟩
def b78:Cert (0x600d00000000000000000000000000,0x212842020040800000000000000000000000):=⟨k 9 8 15 0x2a890ed481163364fe38d6b3566a33ee10260976bf5e005d30058796737c881304f520d50c2c520af4c53c30b92e6b9cea8539a5d0aa9e86bb469b92976e3541c64ce7229bae4b65d004fdf9469c6f992f0b651af2eabc5b57c82c9176a47c967378a146fa1d5f966ce14a90a1b40281adf8440aa04bf2dc9b0d61e721b42af3605760a3accd361aa1861609d26054dcb⟩
def b79:Cert (0x600900004000000000000000000000,0x210842020440800000000000000000000000):=⟨k 9 8 15 0x2c851d2e348fa58a89133066296e68b2df58dc63f6826933f239b2c4592fcae88a07ca6960c94b1f2cde830db98ad664b70678580dc20a735a2f561e09e14761daf5fe5f282599e1e2b576d0d86cbe585359b4763e52254db9d568c908f91543cc3cb2dcc3c6695361496efa40cfcbb50215eac19259b30658036aab76f9dbe0293334a59b4349aa21686c366b3603372d8680d61149a6eb2dcb225e5e53acc9233cb0b7523c5761e454f16c0d2f254a976ba008a879c2917337cf8005334ab2185321bedd66d1d9814d8f734124029833926532e16091ca9eb344e1e1466e8a3dd49d06e683⟩
def b80:Cert (0x600900000200000000000000000000,0x210842020440804000000000000000000000):=⟨k 9 8 13 0x396e9542923b9371b7481e4aa37d0aac99b2d0c2f96a8d8c339be79304f6da35b2709a1c9c2735bfa4a570376741cb94950ca59cbe7e96bb4f23c12e1687033af95d80cb27f3d24b61b030b851aa10ac7bb372dc87920edc4a841f96599d6caede83e4e86489a1a59d6e4f2f325971bc3abf2cd983301ac0c8ece3ea4e80efcc069b0069d6ab558d603648e9140625dae1e8d566c049b3cb61a75a8a1b73⟩
def b81:Cert (0x600900000000000000000000000000,0x210842020440804200000000000000000000):=⟨k 9 8 13 0x1a7c0deec7e5ad0dc68f186a40aa7e3caac99dad02c8d625e592d7aeb376b9bd8a4b5dabdb14c72f286e992b5f2c6b25a452992fc84b3ac5207548d5decce92bc5274107c9a489373e5d3cdbc960a42d549d00daace926cd95468354d06efcba59b721a42820d9227b17e58cd63ee879070db7483b49cd3a664dcf2f930a8cdb9a59d603748e6c91518b72e1262334703c90d5482d28d93c72045c26c722d29d93c3526c34ef723632a0d97cb1ac12598210d0f29439d6e54b7cb01a6ce8655833⟩
def b82:Cert (0x20600108010000000000000000000000,0x800020840800000000000000000000000):=⟨k 9 7 12 0x117ceb9d676b48828a30f06ef61d735cf0c5ba503078133027af16fb34a7fe29022667b448790311e281fc1174b0633161edb537c53bb5226433c93712cb9e2c674bc5e3f14c778b7cc99cad1a4cd119714b8498e22017e9102ccab749d0d193806bc5049863b02e0b⟩
def b83:Cert (0x600128010000000000000000000000,0x820020840800000000000000000000000):=⟨k 9 6 12 0x1c9bccd78e55160ec1eb7482877a67861e0e6815cb07ce758f3c6039390d6bd30d79a38788dc1cd39036803ad4b⟩
def b84:Cert (0x600108010000000000000000000000,0x820020860800000000000000000000000):=⟨k 9 8 14 0x286f133385dcc9375fa70e74a5eacd2ce237202449c24484c5cd8eab8259354e7f7e937d9ad721d091b9f066689c5f3e2d9ad1f061e65c874a5eaaf2d5c87445ae54bd67aa2178436cfa4dc262d7aaf79d117889752ee99564a2410094394dc5f1e0e695546913c6f5c288d860910c71e396b99fca4096e780eb6572625e2e4bdf4f75a84f3a8de4a93302d6ab750a235e6c3848d116c63cd72e421a56aabc5a5229a3cfd2c9bad6fa1a3422c924b4475c1a2963c29a4312cf6dd6916579aafa40b1e77b5a88695965544859a445ad1ad4074a595703⟩
def b85:Cert (0x80000000600108020000000000000000000000,0x800020840810000000000000000000000):=⟨k 9 7 15 0xf9a0de12cce841428b7e1a6c03a8d1f1467045644e162b8f85d18b04b9d7cd6611e37c83c06c8e7a9fa79bc5e75e654a784ead7c1bfec9ba910d9d670090eb8b8add54fe0699170a8a836e23c58614d70b790aec3470bc1de4016e2251073af52ec5024d4b64bd2383410f163cd54592abdfb3a3f272b71907e2d6b⟩
def b86:Cert (0x80800000600108000000000000000000000000,0x800020840830000000000000000000000):=⟨k 9 7 13 0x217869eb4791278c04ad0b344f1d468e130a831e67b6a69168ebfe8b09d1d2ed496a1613a7e18f3f26b92c91f1ce1ad1e4599675b8b319c2e8f09de540d28467ab59cba329a24cb76b91aebcd7235e81655559a0dd3c19a8c8b522c8916b251aea31e18f332649d3d6b45a9b0798920b⟩
def b87:Cert (0x80000000600108000000000000000000000000,0x800800020840830000000000000000000000):=⟨k 9 8 15 0x5649820480deb38186b93ac469b7b0e42c883ad002449e3846ddc8593af036d625e1120c26a9e24cc9eb386a7695812436319c23ced50e241673b5468e13a120d6c93a410a27463424cc9fa4469b39a727a4eb55248d624c89b333c8d38de277149c82410a3c44834c08b2a43c557ace9b688e154f9da5462c499564ba75272082bede5450b2be63b74624cc9dd304cadc261b151e335411a20eb199256b4444d1d01634d73e93ad812448c58f386798bc6b927000c940b1ae0b⟩
def b88:Cert (0x28600108000000000000000000000000,0x80000800020840810000000000000000000000):=⟨k 9 6 13 0x119ea1ae0932f4329bcdfc86387809f044e33d464d46592270d9235e2a7f10976ba7c0e4e28965cc59a28dd37575c2d86978b8a55933b522e2c2e7491640c0b⟩
def b89:Cert (0x8600108000000000000000000000000,0x80000820020840810000000000000000000000):=⟨k 9 8 13 0x10dba0644f03b4bd4274709bad93036489f004704ab74ea4ce1964470444d868b8993a3eedd2c708898b069ea786535cfb526784c98023c6c8688312f14f6973548d373d0616297761822351a97a91643a7040b16256eb3c614dc5808178bde03eb0a2b1a6434138574dd40a06a364e040258f3b9ac7e550340816e5de6b9191a6081785baa56b7660a44b41c73b563e2b33957a12dc9ca3412ba653540940c8b⟩
def b90:Cert (0x20600108000004000000000000000000,0x80000808020840810000000000000000000000):=⟨k 9 7 13 0xc5b9454c21203c117c76a24c29be54501ae10bc059ae607021da816f5c2805296366078213754b899b2d301546c3ae7cbc06a0b65e0f780bac204a982cfee054a311be683aa8f85240bb516609727021973⟩
def b91:Cert (0x600128000004000000000000000000,0x80000828020840810000000000000000000000):=⟨k 9 5 9 0x1d68d7a1c1ef75ad51408f7d22270e7385431ac1da893⟩
def b92:Cert (0x600108000004000000000000000000,0x80000828020860810000000000000000000000):=⟨k 9 8 14 0xc35978ea424c1924b20dce849d3ee46f0eab53a121136671b7d38353e2241a605091258d2e60cc9dd35cae6e9ae599ae5735bb5cb335cdd3926c36e9e93aec20c024d67e98eeb940c58f3c9ba7020f49d62476695fa5e896ad47047842441e92cda9737af08174e2c8537d94de2f820c48ccca6897b1a8352e17a66f7426655c2a1c482375ba2419ac2ae83c9a15cebb1a24c698648709c8318153061b6e849d73e51a0114da0a179ad14de03ce36e5e4b8e956b5ec0cf6f35af8a1a604437ac369d390b2f588d174e2c1e21c36e0ceaf2c07bbd65cd54588a3cd0e09d23ad15782c5a1e3d67b44995703⟩
def b93:Cert (0x1000000600108000000001000000000000000,0x80000808020840810004000000000000000000):=⟨k 9 8 14 0x4b55dddf25789305a238618aeb9d4040b4af021670325b04c03e0b758be1c00dec12c1622a807892c175434c6b559502d9984f4d3fd99ac326f9d63ed9fdd3e52260244bb332ae925ffa4ab306197c2224e8ab81b8d7bc12e6cb44755a8d72cdc922462458e6eb143ce07881fe85b8ed1a017498aeabbcc17c35cfa572ccc86cb35999325b67bd0d04556891a1d766bbbd450d159d550d1ae534eb22c2703218a57bab14f2abdfeba8099690c6992deac5fa02c17210c06cabc7660e274244055c2c7b0d272d11e3b38ad2b⟩
def b94:Cert (0x1000000600108000000000020000000000000,0x80000808020840810004001000000000000000):=⟨k 9 7 12 0x4a928f799a6402aaecb4cd374407c30525aee4b05d8a6625d2589d964012b051aea68f276fd30e320449bc5b57f67c30e798d3adadb579da8f2c317e36584ca4c0d86c98e64b67bd082e556a3952a1a05a57f0c481689099534ea0634c8b⟩
def b95:Cert (0x1000000600108000000080000000000000000,0x80000808020840810004001020000000000000):=⟨k 9 7 13 0x22a42495c1a24cfc6be6982c1a0d15f2cf59965524cc135f8afe024d99a29904972cde932cd48abba7e351781337bc45578a25eb13eab76e8327536a949014d218b0a7609202799eef88923a97648ea425b2a9193d66aa5bf2ae07ab4dc4fa491386340b60e35540034e0b⟩
def b96:Cert (0x1000000600108000000000000000000000000,0x80000808020840810004081020000000000000):=⟨k 9 8 14 0x4aaf1969f7f0bcb2dd9e9abe038d56737faf02592d4afb3e06b4ca77f1c38ad95796a65f10320d510f84576ac305a408b05a478d603a4ea9171c4e7a49303c2788253bd6124417312d2b12e55619b188d7660dfaae7391e0332ad47882f53bcdb325b95de54273bccf3659caf22bfac6992d76e8986c4ac160e2b12f669f076af3a1bf590f1829af17fd0d6e348bef554efe22be1f648e048b7e98649896cf3d522ed6d8088e134ed58b4cf0fae2b1a6ab234782c05d9cce93077668d2b21aaa2c52c9855c362570625ead91933cc174cf1b12b94c1682d5e70c73b2e1c1792a06634104b631e64ae4104aa5a250f81e8e8f6d57032e68b4cba56865a9c2278a55f0d464fb⟩
def b97:Cert (0x4000000000600108000000080000000000000000,0x81000808020840810004000000000000000000):=⟨k 9 7 13 0xec91c0bb3c371af46bda8c409aec6bc933d64b56bc64b485970b5ecab4c39a6e37c4d3eb1a68c00a420cc949881c9857324d960b5af8a2f1808f160f5d0d0631f1c221e6adb068d582488786fb55226a91e11179956a39492dbafae684b6cb46bb88b251d33⟩
def b98:Cert (0x600108000000080000000000000000,0x4081000808020840810004000000000000000000):=⟨k 9 8 14 0x186b3173a08974f86d506ba28d6c9e1c16c99fcf5e3446a721bd7cfe1a74ce155b278f69ba263043cfec4ba5a471668aa455e7d0b7e62d0d7e1e4ff691fd83b4676966399449e83263b5ea76e772220b453bb5abd82488819ee1d6625d2d1afc012bc5a12e0b81bedaa7db8305b2dc4982d4cdd7c190d1272b6bb8d20a59b960b65418f5836182d12524afba414b311c25d60bba2666f123d333b5027beab266c9b3d6b3b78024699566466753418c359a0c16c8cb84d2af86a9ebcb3e9982de1ced00adce88b0baa99321c2d77110af592db2c4b44eafd6a0012639659275bb167b5eb1a7d9b27a0035e0b81f53⟩
def b99:Cert (0x200000000000600108000000001000000000000000,0x81000808020840810004080000000000000000):=⟨k 9 8 16 0x32658f996facdb69379630dadd92893332cf59a57a94389332444ab04cd99a2ae54b0fd464f32e41278dea11a5774dc6ab0050d5611d4a46817d434dc6b90bfeaa040cd47437a8470ca6ab286f9025a1af49e1f9324911e400d323f0c264b7aac694ff984302451e749b3f95eb459a08f47c3758534a768df316695c0df235df2f951be68664c105478d0c0b29a206b1da222b875592d9cab303c146b2c932001e34d299207f0e0b⟩
def b100:Cert (0x600108000000001000000000000000,0x200081000808020840810004080000000000000000):=⟨k 9 7 12 0x55a2c1efe7b3d2f45aec5e32db3eb9f590dc6912e58bebe1da76eb126eb78d16f9c29b2d09b6cd13e362f327421e9be7ce0c9159820cdd8f5835407b1084d31a7083710bde12bdd3845b724d092e42159d0d96af096b5046cb5d8f59e408fbe8c22f0895cd156832bcc69be4cbb2daa4a220178ba35e78d72f423afb9a4cd0829221e113477306156a3⟩
def b101:Cert (0x600108000000000000000000000000,0x81000808020840810004081000000000000000):=⟨k 9 6 9 0x5a92d4bf83b304492acb1dabdd38ac9a50e56d7707ef167d52ac7cd00b221a6498eec09375a354c98e6494175fd60b669d26cba675fdfe7720f435ea93545cf06ea3de0e8305a3c266a3⟩
def b102:Cert (0x8000600100020800000000000000000000,0x800020848800000000000000000000000):=⟨k 9 8 16 0x3cd778703288e2f95a35c31802b99ed204a438b4520f37c8f344673e2c57765eb3058caf62165d678a2b1daa269c7d7329da2901619eef24fb571487d64b547cce2e144efce326ccaba51dac48702d768b3205cd14f2bdfea2fa62f61602fd59721d8d800595325a2cc502cd9c2ad1bffa6ad10f869100b92e15f9b8d25a409f6cac554fef1a25b63ac8d93451b2e33e2ec64b672446245ebc41c2bf75eceb57baf637dd8fa6c5ebd978a5b27f83b44573b9d0d6241f2d81dcb1f16e3⟩
def b103:Cert (0x8000600100200800000000000000000000,0x800020848820000000000000000000000):=⟨k 9 8 14 0x34df72a1deb3709b57845d3166fb45b9131db1b49ba01610e20662049c4d2a20d0da20abba7a5d0d5ec875ca1f4b8b25a238f0e1b05986d75127161c21d2d16017ace86dd651961f63394e06eb7ca1533480d26f50a97590d3660ccd255cd394f26952eb00434d9b0cb3dcf389036c8d7b397c9ba2a393b1caa08bd7b326f992d1df8b3a1b795ecbcb1f156ecf6eb355abdf41a57af9b657b15febf0b3f5ae7953b3bbf17434d37cf8899dd371d0d1db5c218136dbaae1025badfc8e52309fadba27db6dba9005d8e4b⟩
def b104:Cert (0x8000600102000800000000000000000000,0x800020848a20000000000000000000000):=⟨k 9 8 15 0x12b59abc5ce548bf92cf773d5dae7950eee56592a27bf2753bf4833d2e5b927f72be4a5c54e1a1cc0b959506624dd4a7fe42cd67b9d2ea1a832e4fed06daf659893f481703ac833d35c619d0ed2bde5ccf5501255b2c29132ddc5c8de271d9ee535dcb822b3032cb960c9fd86d712a6cd76fad71b960c1daa7885ec75d4ecd367ae7df1996f659a546698c96ec97113c605eb31da5453fd60ee6cd4e6ce0d1ba419727f7291a420ce16cb126cce33fb478a000d39cd2e6be16593432e2ca965b6dae7eb50864236c9d03bbf0b9e3d7997add2f10a77311a14627257ee7235f8b71dd3⟩
def b105:Cert (0x8000600100000800000000000000000000,0x80002084aa20000000000000000000000):=⟨k 9 7 18 0x7ad7652d96534b9335458f17733c5e66962e2dc62bd9005b8cf63085f1c353fda4318e1d982b51062327334a6b8d47658accdc56a71b53155a3273973bb35ed8ed50db709abf4a36392e87d5ccd324cd32696bb632fcc666412725d36f94bd5baf1644d06a05efbb1c6f17d4e3e1c6576d8c80278bc49464a86c92a661b714d9c90161b78a4887658f3⟩
def b106:Cert (0x80600100010800000000000000000000,0x8800020848800000000000000000000000):=⟨k 9 4 8 0x11c67883f6f849704f5acf6a8d33c3⟩
def b107:Cert (0x80600100000800000000000000000000,0x8800020848810000000000000000000000):=⟨k 9 8 14 0x2156a13233c853d2a3da61a64bba080bd98b49aa239a654becbb781bab340a634fd6973b1d990bda0b71ac77acf69ede3eb3ccd97aa1463e14165982165d35683b20986f5eabb18e4c72b1d2edab3dabda2978a7b8d5ee4309aa77648fb2a05bf08512dd8c3f49d3a4b974e003678213d336059b0e9fb74d2d32a5f93f5b648a90337da2ddeb045bb1f48b99a58e2dd72cdc6bb1fad90a4bc82dab2a63b7ab17864b5497b026cbe105ae6c0d7d9f1ab214947347a64b16c2133484a8e09c2bed62e55864132a595312f8b3c9076eabc329b5c7a49b1c52d22e67963d8c599ed5ecb91670e0b95122f16a4101ac39d8db184801b3bd0d381a44b1a14af782d860dd34bf48b71da2594dfbeca0b52d1c283c76a8c212e399b3⟩
def b108:Cert (0x600180000800000000000000000000,0x8880020848800000000000000000000000):=⟨k 9 8 15 0xf4c15938b4b933c850a9072e31ec34ac62086b096e22cfa8cc2d1739339aed374546669e2bcaa3855e7cb64c5a2e75ac840f958e3b58b4c885ac84b3e4b8e55e62a8c5ac7690cb99d7cac74cb3763e964939b3f986cc2e6e9d25e165c2d7c921c0cb259818abb7a0c3266f5a0d764841af507d2f32541db434b29ef1db2cd4165d9c0c98c58ed81ac2186d5e287629624dc6b8dbad6f25a84512381b84e35c99d0914b84fdf098da64ecb34ad3b321f2b2bdf61d9b0e4b⟩
def b109:Cert (0x200680100000800000000000000000000,0x88800208c8800000000000000000000000):=⟨k 9 5 7 0x10a873cffec699750ece1e2e2a984d26fa4ccd65d0ab⟩
def b110:Cert (0x680100000800000000000000000000,0x8a800208c8800000000000000000000000):=⟨k 9 8 18 0x2946bb8d39a2ccb994d71c65c090b17b416e37d6b8df85dde9d98385304462afc820a853267840acdb3c001ef4f0a4b9ac76851c6ed153ef9a010d13374c54195c95b05933b52e6e5fad12c2ca6eb7839734847e9c215be71e69ccde38d302a7edd392cd9d0d8221a5de005373fd305858a825ce0a4b65a04a732528ed1640c7988dc98ad9e8f77a5d058320688d52e77e3d795b6414c2695309b75b641bcd4fef59f8dca5d7cd838532a69729be38b5d6757acfb7ed3e81058892ceba1a342afbf18a29418342e70c869705666c97c355a5f83c5952488765d280e0e17b7f35578e14d8896a8e870b58803ce27a536152cb85018ce15ce33c7a7e9befb3037190d264a6065589683⟩
def b111:Cert (0x8600100000800000000000000000000,0x88800a08c8800000000000000000000000):=⟨k 9 8 14 0x12af58524135072a0427af6760b3810d321ad92236e9c0925aeeb8ce80213dd44e35f4d2a7526705e2435062ce5409f9c1d88a35c25c660b39188d762af10109708d62c64f0c898a6cfe946608b35ad872accd64fe2a02f1bca5581233164034f0f4b14a3706c6c34ca48c099812aaf6a1a35c10901617eb4086f4512d071cef2c941a364b9209202ecf8611daf467b2a02c4bcc953b38749992ae7e140c598f3⟩
def b112:Cert (0x80000600300000800000000000000000000,0x88880a08c8800000000000000000000000):=⟨k 9 5 8 0xf4a1e6a7241ebf48288e3241f804f58978c1388a9fb40f92dc596bb5efb5029ae0b⟩
def b113:Cert (0x80000600100000800000000000000000000,0x88880a0ac8800000000000000000000000):=⟨k 9 8 15 0x2be97bd6b502a0102f6e86fdea0038a1d0d93c89cc25b7c46f2993c976394e658b8586e36dae734c9eccb1d7ee54853f6ef92ee92a2466754d72e1735bb92664fee55c73236913212a24addf4dbe10e212eccce6dd32aeb7bccd2ba4a587ad62e4b02c6b25a84fda5c667d939a032186d43c7384f924f4652daa716c5e666846a9a46b5001eb61c2509ab3c5efab2361de78978c5b8e13d36a9e4f548961f9bac06260e35ac4ba535ae4bad068a448b8ccf4a466b795eb61b8d7a9a5512710315d27bd8709ca7125fa5c396c5c738629b5b5bad6b25b2384cd30c76b91c8491ce0b⟩
def b114:Cert (0x8000000600100000800000000000000000000,0x888880a08c8800000000000000000000000):=⟨k 9 6 10 0x4ab85ecec1da7790d1271de55992379b74122d6b9fbe46d960168862cce697743d8b3ee310e1b40b92b2dd5c3cd1163f4b31062cc79ae6cfa009722ce0b⟩
def b115:Cert (0x600300000800000000000000000000,0x80888880a08c8800000000000000000000000):=⟨k 9 7 13 0x5da8df40110852ee54e2c859b2b9317792004ec45b2c58e4c5615199ed2a7292a3f35dabb4b9aed0a65472c36c106db2c47635db67d1b97ee431da240586dea71028c059bd7e971634ebc7e5322887cdf4b30298aa8c59fa4a9c09769a5cd795249c59683⟩
def b116:Cert (0x600100000800000000000000000000,0x80888880a0ac8800000000000000000000000):=⟨k 9 8 14 0x516ff344ba087e500a0eb9a7a948016f05a59ad7a1261436211672a8cd99c2586b945eb84bb2cac28f0b4b91c295710e4ec80b25075c2eb049d0da1a54e86b9170a965a841c731543ae5e9068d1745882c86c65c1beecf2ba3022dc258ad886c096bd919b165941b04f2f25eb5c68bf35cc257b62505d8e1225daf84dd7c209039a3677e68bd48dbe59ef0824718b35ae9681d6896fd649fe20b0b5258edc67d716fc91b4bb998424fbe17a125962344803dcad62ce544825f78046643⟩
def b117:Cert (0x20000600180002000000000000000000000,0x800020848800800000000000000000000):=⟨k 9 7 13 0x42443cdb2de6f004dfed68a76e36280cb3dc6d73100cb1eb33db6d32ea11ae60c21bfb782d40deb117cd7367887a96332d4094b22f6a57f9614d52cc994d23e13fdd9835826e8ebc03259784f59b0d525a21aa567e132e68b2de12e44cd4ba6c0fe130bf6e3⟩
def b118:Cert (0x20000600180100000000000000000000000,0x800020848802800000000000000000000):=⟨k 9 7 11 0xe9b63080750f37401d40d68f9326ab8552c88c988d83e96e16138db6089c246b05aa5f592d9629f65a802eb28a6deabf284917a950a5f0d46d10141988d6ee234b983069888a85b19adce4a668e9a324c2d1ba0e60c7ad6b⟩
def b119:Cert (0x20000600180200000000000000000000000,0x800020848902800000000000000000000):=⟨k 9 7 11 0x1b2a36926d0d226c3e4a700e336c030cbb1b246664590d6ee0ca9e9b7a1bfce58ccd67e5aadd4c9745efb09cc06b59675b832c79ee59e61267b3c80e00505d4f4dbf954f7f9ea49754e667acd66dd3d00ecc3201b3faeab9b73aad15e212559990d72f52a178039575b54d08bc62723⟩
def b120:Cert (0x20000600180000000000000000000000000,0x800020848b02800000000000000000000):=⟨k 9 8 14 0x9699009c4ae8e610d8a3968973e4b500d6bc5d1193260c871f240eb5916a340fb901f581fd91a78a75a449bafc9468299322dc7b9fa1501c8d14002b4e37ad7b73b613995edb8dd98ac57baf4917055c32fe9f282aa6d966172b8c324c155ec0f207ece1ecccb845bd7e9ecd733cbd6ecf864b4692314694c5e4802c96b548327a9abf154bc576e6491f0cb2b934cb3f2d1692df262490c344844d4b71d964b5d35dc18e402460991c34385a767e95cf33d4d801916a3⟩
def b121:Cert (0x20600180000000080000000000000000,0x20800020848800800000000000000000000):=⟨k 9 7 11 0x10990935d7eb4c8b00634e98aaedc46b9028d329a239cbd62cd468b736face1ff5e385e37a755cb7331e8920b01d2d02cb3ac6e1528c6b25660935bb7228402c7b31eb6cb33039038186435ebaa417c3⟩
def b122:Cert (0x28600180000000000000000000000000,0x20800020848800800080000000000000000):=⟨k 9 7 12 0x212bdf75fbd15ecec5ac69c2768a6e108d7ac0709d4e17f5d0dd74324479193763d596aa54f434b2163b08947bb748a68168d14682cc668d7e57ae1365913ddac726417c319a55ee8b2f5c2d4fc59a50b499dd30b29b0464c372abecfe2658d6e623c5f2c6b⟩
def b123:Cert (0x20600180000004000000000000000000,0x20808020848800800080000000000000000):=⟨k 9 7 11 0x6a487df8ce5a5a5489d1990699001c25dbd01628ef23421a4c82f87e37cb0b80d33dfcf189af5dac16dc59a5593319a4de1385f93331afd6b5194cf6f79ed85a1ea46bae7e0ab178e3505c6d21a46399449f3106b07a22634d6b⟩
def b124:Cert (0x20600180000000000000000000000000,0x20808020848800804080000000000000000):=⟨k 9 8 13 0x2cc55abde2a794da3af65aef98a7819ec86eb359a4de03082dc6910d7071b235ece36cffada3cb31eb1a74354fd5c26aa4cd68a946691bc76bd70fb20972cbda1a7a9b3e99a8f2704ef269f1805ed881e86993a1e281152d50d0064c69b24450d618d629aee0286d0d54ab51fa60ad4cf757ffe7a78ea58a4496ba322133e5d3b8d5024e1225c89a25cd2d6bf27a9a3828d3abeaa933d480f0a5b3386c9103582ea4a94b661314764db98cdc1040a40a9ef1153d6e65c451bf84164cd724cb3cb822094b8497208468d34cc571d4101ac5e39032150d36ad5489c720abc71a635044fb666295ec3429b05ae46b90d4af6c6859044fb84c257b7040346bf26b5953⟩
def b125:Cert (0x8000006001a0000000000000000000000000,0x20820020848800800000000000000000000):=⟨k 9 6 11 0xf28b4c32485a44b9deb5ed8ad3245962ba7c82252848916b1a7a9b2018cdcae439ad74315124884eb1c0918b3da53438597ac49ad7c3⟩
def b126:Cert (0x800000600180000000000000000000000000,0x20820020868800800000000000000000000):=⟨k 9 8 14 0x4cd8da88b3e1d2d160171b45be30a6f330da2dc9f67b718d5ad73340590248946b5a329b4ba15d82c1a110735ceb05854c76a3321ccd44a9f47095ec2ce5c664b658c7c87ab2d12a302e72452099c319a5cbe58a3af65aff680d9664c525a84b106b916e3f2637d27d8ce1d378105229d9a7d245908c94e5afd9b2ad32a96b3e66c94490c27c4a5c347f3613ac8268c849d373d2d12bd8069150d6ac603468c923d4a42d2f6d9365f07199304ad02469925ce4324e0151a62a4322d145c6b78d3b2e1a96f218b324925cec590d918a90c92a5d96796daac6ad12a5337c9cc5ac3982772b5b7325a4119d0cab⟩
def b127:Cert (0x20000000600180000000000000000000000000,0x820820020848800800000000000000000000):=⟨k 9 8 13 0x14db3d7b0240f431663266d6499658172b5db8d7c6b96286b5a35ddb822c6f9ec069e3231ad17236f2ce21bf332dd7b6c37cf64b1765b8c94d3a1495469bb3f4b93258b73805ed96717cb01a2a4cd8bb2eafb59d67596e719f3cd8e31ae5498578d80aa5c6dc6c6b5d0cc9ae54e491ae45d674f6252b2cb2a41ddc024698b3b9ed7ec49be962a6c5acd3873a66635d661579b1d92c5915654b9dbe96e6d52ba41ce54d9ad7432af33234c9233c89736012e51367231acb20bf4c324a96446b4e848b58d319ab90e66ca1d664ec2b2b5d333c8971074e45cfef999664c3638e0b⟩
def b128:Cert (0x6001a0000000000000000000000000,0x20820820020848800800000000000000000000):=⟨k 9 7 13 0x89ace175926739d2c18cdd25a264b049f2a9f2dd08235c88726c34b960987996157d2ca6d052cd305ca8e18b72e768d32f113996ee5e03c9733ac9359d1c4040734e9cc9f5d6498e384cd1d6ed36f61cb5ac6994dfbeb2e4b588d36ee403a1a2bde74e52dfc6e0e124cc66930d98d61b59be1fd3ec36659704cf86c3⟩
def b129:Cert (0x800000000600180000000000000000000000000,0x20820820020868800800000000000000000000):=⟨k 9 7 14 0x93c9a9ffb3598389a8cd2f326cdb6b913329badf99e59274f6e61b5b8034d997371ac7c3ca79587cae4fcb3a34b917b3976329b5cb27a1daf48c39a3fbb5de2dc3f91b2f9c24e6e9799367f3788d983c5a55e975af178b4d9f97acd13a3dbe5931b9e646baf6ccd0ec644d9237c24985c6da54dab84cd390eb08985c0e7099a2e61131b99edcce171af8b952e13119e668f64346ccab⟩
def b130:Cert (0x600180000000000000000000000000,0x820820820020868800800000000000000000000):=⟨k 9 7 12 0x1563f4ac7b35d64b9d670bc020b24de68d963030c13a4e5e64a8e25b9d72b2b57bf3db84a5c19be5ff39cf9e3b707c580da9e812308f6ca57f2572e2ecf799a7dcb30dae7b0f3cd98ad674b6e4b0b8a5fa44981b88914d037d8a58e44db6e97c921cb3449b385d3cef1229655eb3⟩
def b131:Cert (0x800000600100008008000000000000000000,0x8000208c8800800000000000000000000):=⟨k 9 7 15 0x1cafc23e81254f102e8df8042cd488d53a70216173f1aa4c95cd97412a2953923610dc0c55c7bd42138b12c97cbbf079c56a92618fc0996a7347fb44fe2c69d29b30bd264848bd9150b942743f2689215ca1afccc9df325d231fb28931e0902b5f33439bf05995749d241a641e5f354a17e2d523c02f9285f737c03bd62ce0b⟩
def b132:Cert (0x800008600100008000000000000000000000,0x8000208c8800808000000000000000000):=⟨k 9 7 13 0xadf34352649b9bee32278b3f48170916ea99a71b5193354e8416634c0a4743506b0fad11a6a97005c7346c6d2e6eeabdce86d0d2f0bb1be416630b85425058392a573c113322d66d7ea5d43759e9e73459dcfcb⟩
def b133:Cert (0x880000600100008000000000000000000000,0x8080208c8800808000000000000000000):=⟨k 9 7 14 0x2a8f0e6e8a5e2460960b6410652bc53b3276bb8442ed825020f5c651834d535cf5365d5ed14c853747a966f238e2ab16a9aac86bde8079b738482d1a66932f6584d95b25bb3a563ea8850ef9f4d91f348b45d864d2f95ef323b2ab85c879bcd21b8d525b913a5c2e9ef9558ad97de2b958a916432acd24425d0b967d8c37523e43d7d348f3264ae43ce0b⟩
def b134:Cert (0x800000600100008000080000000000000000,0x808080208c8800808000000000000000000):=⟨k 9 7 13 0x112ecbee3b5d98cc846d1668a07a24bb371b2e816425c75592c2f42de4755eb58b9c8d7ae117e4ca7b7dfc88c8490e1dd09be7e4167e3519a385c68931d9ed12655c2a1212cde481883639e2f555e7345098b59bbd6a08bfda89719bed1a1aa321af5a1246258ab1e7b6ab3af397ad724792c8c96ab426592cddec95e999b0e0b⟩
def b135:Cert (0x800800000600100008000000000000000000000,0x808080208c8800808080000000000000000):=⟨k 9 7 13 0x737410f48f05834aacc7a89d198f448431e725f82cd1855aed37c5b878b921a30c9f4dd0549246096b9aaf3b719991737ccdf0b20b65652531dd9ee1d04049a30cbae74e2344843461565982c48cf63b5551840c9967b98080b2aba498f449a320b9166b916e8ccabe9a2c82c8f6a93218e1e06d84a044b7392ef9a0d54b0c788cc36c93df4b5ce96cb21bab5e8c29a1cc59e13⟩
def b136:Cert (0x800000600100008000000000000000000000,0x8000808080208c8800808080000000000000000):=⟨k 9 8 14 0x2120ca550463b19b67b5da47c81e1032e2be4c960b02e7f2ad2a0c4b9cc70784119de57b1073ca64b85ea976970c17a5c2cd06ce5068cfd6b5417b4c1297073c1a2f4538c925a7d2e3db55b73159215bbc2bdcc87494660b416f73cce960b48092ef62ce36c25c7a781753643169f1b45955b73b48778a56ffb83dc4957dd2e9760ecf784ce6f4dbef0971f939ce9416255fdf2d23262b0424734c98f38dae0e6890c990ce68f3cb92700f7d282cb247c81e193a4d25068c12e922432e4333da26382ac59bfdc6d2ec55082a83467970a81d88990f5a134b6da2103d46dc1b6700b31e77929ed7329e8b2cb1daf527df3a54382bd6ec7190f09ff3⟩
def b137:Cert (0x600120008000000000000000000000,0x8008000208c8800800000000000000000000):=⟨k 9 7 14 0x667077934faa1e52e19b57bc2f99ca5cdbe1ad2eaf716134e9cbf9c8d1a6ef4b9f80b4a986d72e92647acae321b4af6234294baa9aa46b61b33d50a150406dabc5c0a65757b9217b4cd606186d23c0a4b548f027e30d16ab7afa6a70a88fe9a05235a3260b415f8f584db3fb3306bb5cb1e64cc16b7745e8c84cfd24c8ef8ac3bc806e17098c722f07695a2efec6631c599b3⟩
def b138:Cert (0xa0000600100008000000000000000000000,0x8008000208e8800800000000000000000000):=⟨k 9 7 13 0x5ca006e221504e4c99ad626161ab9c2dba467f60ce52c18a8553d7bb4477ce19a71a240cf96bd2e99bf2fb37ae5688e729de4491d8255ced774940349488e535ce1b2f76bd757b81a5486977297af1a27f824e16b16e36cdd5cd7a3122c567bc5eb9d29f6ccb1dc0d0399571899995c24488269b73⟩
def b139:Cert (0x20000600100008000000000000000000000,0x8808000208e8800800000000000000000000):=⟨k 9 8 16 0x8a8cd2c1eaf66e633519a442af6334c80fa4bb34bd48f119d0dc2e43fe6d9fee29d2e86d5efe373e2ef2ddcb8b58a519e921b3305b34a153d9a500674fdfe20b7ee131092a9a1b9b8e16b0f61ad1231613735ca006634d1b1a2540cbb6546d976624dca15c988d622a5d20eb98cd72e5764d61b5c9d4f40aab2e70b0510b4311ead50c6e9c8531d9ca4a8c4835502aa45e222624a3b2d4b1dae22b84d21a5cce98ed32c410d29ba312708d51e9401753b6cf9f8ae0c824a5ff3b1af7bb076bb2a775b5ef50640199225ef34a8cc8ecae70b84a1fad7bdc6d73b2667a584dc22a5d4a59bc8d872bdf0b4a95cc8b419b3⟩
def b140:Cert (0x20600100008000000000000000000000,0x8208000208e8800800000000000000000000):=⟨k 9 8 14 0x328b16fadeb77e2c6697199d9f59843759c658f94a963c56dccf6f8be4508dc255ee26c4dabdad65cecb06aa243c21b4038a91e091b98d30db741b509b0505347988f92cb7c2a2a6ea4209babf3e5665ee54f73e50e54eeb73737ae15d9a72210d1e6aa259735584a82a6e374ed5d96cbc555e36d53881ca057b45f268a42b765fd2ad1b8c998a91e2c1211a35fc11ed93845c162e6876554dd4bbc572469eab5f65a8d7244bd9c09193f48d7f4d308596ecd4bc55202f6330868b7f2ef25dcc85686c78c8d3e6eb38953b69d6f4a9c4e5a9d853119edf2db980dee70a45421385f288fd2654187a5c8d322a817109644f495696e3656f8f934029e138c999b3⟩
def b141:Cert (0x800000000600100028000000000000000000000,0x8208200208e8800800000000000000000000):=⟨k 9 7 13 0x57dc38b344709448a5de4af6e61deb76e8c39709f654ea6dcd2af1cc2dcad2f5a2a834c3124a5841297371076bd6e1539133751bea8134e907e5f1623418e960f793387cb4667909ac1cbc9045689c0c7b1a0c8cc73c2fc9cb3254c69d91cd63bd67b4b99b3⟩
def b142:Cert (0x800000000600100008000000000000000000000,0x8208200208e8820800000000000000000000):=⟨k 9 8 15 0x33274735070893444969ca61d5c3984d7a826aa8048dced225c521461b91d1537e60cb224466ed417cd97d9a4358a48b464ce337cc61012e63b16e06e710df1920831663cf2c138dd1835a0d9ae4b3ac1220cb8bb4b22961bd680f321bbaa907e15624dc899c0daeef54b8b3a10091b9ae58391d153bc900e6fcc18cd5da8721ace106fac85b98931e79609874bf66836664c93e360bbf1063b449bacd3a5b8f5a035bcafc7ad863b5c9c65f8e59333da1df88f695775720a65940246e719d6634ed2540db63429b0c36b975cc6695052c37af06cad79ed201cdf90d7721e8d386cbe2fcb757ab231f80db3d94d16f65c584c126f8598ccd9913⟩
def b143:Cert (0x20000000000600100008000000000000000000000,0x8008208200208e8800800000000000000000000):=⟨k 9 7 12 0x45d26e7143c7964c98955ef32411459c425ff345c8ea973703967dc2150955ec0689f089f57be2f33e5135b825ff3c1d6f6cff53bcff4fb306735063b5d824f33e45c19b8315a9f81231061b700376506fe5b7049993e5a24ddbc7b7306637c19008df1109419c5c648855a0c4b52d154f45f2e33e78ab0c8be2a9644337cf2e47312ee7ba4a92252cc7bc425e5c6de2226559b3⟩
def b144:Cert (0x600100008000000000000000000000,0x208008208200208e8800800000000000000000000):=⟨k 9 8 13 0x525ef44901268238599a40c3725c9ad72266b9700dff9a48352e173852afb658884b9f972b7c889a3d86cf16a2a33f9ad3af17cb466952d7cb78bc1f2d9fc2a55e589307b095b9a9757d33c035b997315c785c66951188b488e32fde2d97421e4f9b91564cd93e5cb81b9e67d9a240f16173f4f91566ce92f7f2bdec372137e58cb258b1203319a75b03da5cfcb74c67cb2617238337b8a793316f16c3f49d783e5b4bbcb9697347d99b3b3dd0d2e15525b9a23c6efe4e146669220f1c62aea54d0ea5bafa5199cd6da4cd152dc7e5d4f58e892215382678aa7c82241e67d9e2b1e38445cfd22cf2cd9d3ec4b⟩
def b145:Cert (0x680121000000000000000000000000,0x8000208c8808800000000000000000000):=⟨k 9 5 9 0x1ad35ac407c975fd5ee3c9608e56c1dce2540694c3afe695328b983⟩
def b146:Cert (0x680120010000000000000000000000,0x8000208c9808800000000000000000000):=⟨k 9 6 8 0x17b446b56db4e89254d1694d026af7985b8e948834023acc9d0f3f19294d22aa6892ad1aa5e5c9e002f564845dec354a99d603⟩
def b147:Cert (0x680120000000000000000000000000,0x8000208c9818800000000000000000000):=⟨k 9 8 14 0x1e5c0063af0f3d932727a572220275926a9b8f339c2c9d1cf3a62c36fd60c169d607201816bdb91a04e79d60ccb81e60c2c16de5cf3ae69e64e82bfa5cab985c670b07f59e5c39e8f9de80c3af0316f3673c5c546742d7b9228a600580c69c6408a9d719e6589cc620db858319b8309ce700161b4d855fd609be02049855b138c1360f7348d187c34d8bcd6b2fee05536ee0abfdb27f901718164b7c8b580c4b24b9d15aabf52e1cb45ce75cd36224926ebacb80a799920e317f5a2231726cb6abc9e758327b978b036781880743⟩
def b148:Cert (0x680102000000000000000000000000,0x8000208e8808800000000000000000000):=⟨k 9 8 13 0x1da3422f55f080fa46bc1f09e33eca80107aa1af65c582d8043056b9cf1ff7a80035c96ce78f51d9625e3ac80334479301a244661c5ca30394ca182d978232d00d582a330e764071634c15684b057367882a7d9e2cf21cc860370550d043f32af33a45ca9ef979981a3dce8a184b0eb11ae4b1b2c3acab99b55ca91c27e4e060fa70b9bef1690c2f54c668cd81dc31de104855d56e3⟩
def b149:Cert (0x680100002000000000000000000000,0x8000208ea808800000000000000000000):=⟨k 9 8 13 0x3b38a8f193d6b8583d538fb309d49112a9c6bdb3ccd317cabba8dd9d8d9ab1b3b5c675c2b9c79e5e091a040834fb029499403a79784e4b61a4cf2aaf23599913258527cd54b499752c812590f6038ea9ca6592795203802eabb2ec6d9f5c27d248c2507cb99b5cc69c59cd7e19e0398d8afac0b8cbf06b835cd6b12e156a5287aafdbf50371c2ad631f825ccd5a50ecc86eb2a9544982d5581d8daa9628121536ac12a61c36cb10623c89824e2c0689119a2a1c488a873a81b260556e3b2cab⟩
def b150:Cert (0x680100020000800000000000000000,0x8000208ea80a800000000000000000000):=⟨k 9 8 13 0x15f4c7208bf1414cc0b412dd15c11d900a22f5e686e764e1403961082603e583ac33fa0d1988d01a8098c96e61634e66eae100d6819de4981b5076582e12d4ed5188cd9a4da6e34b2f392db3e56d7301a2375a34d465373be6d227f5f17aab7d0d45008c0623706809a573054e2f046a37e6b9c5a43ff2cafa4cc66d4e26e6ce53c544afc1b69ffe5dcc768572668335a75e5556bacfb8cf2b1d9adf2d6729f241d24a8f4f2a4e17dce06e3⟩
def b151:Cert (0x680100020200000000000000000000,0x8000208ea80a800800000000000000000):=⟨k 9 7 12 0x2b257d5ed4990c4e9903f5b4ce1b15fad31df973b49f7636b7203679edc31a398c693ec8a1ce70b2329bf4bce07c5d651503c27eaf38183e4f2d6b5cc915f7c84cf55f8029fb5b8876137f9b27b9e4fcbf1a1369f683d55e1d79ce130e723ccafb8c51d0d62a001070337df2df21b1121ff90d9e5f0d267635876579bcd1e703bc83773ef20dc0769a1b120c0b⟩
def b152:Cert (0x680101020000000000000000000000,0x8000208ea80aa00800000000000000000):=⟨k 9 6 11 0xdc04a3ce95460362f5edb1096d713f5b9eb17992e8cc6af79ca0e4fd9222f78af452d620db8351f17fb4a88c6e485003f6e8cdf70d2da5a83abdd2ce479a033dd2d33d27f920c1acc0b⟩
def b153:Cert (0x680100020000000000000000000000,0x8000208eb80aa00800000000000000000):=⟨k 9 8 13 0xe6812d716a81fd9c6716b557becf1e6f968a760367f404067b49b19fad1407aceb2b7d65460b448b96679cfb2c4fb2a292c16bc1d05585c26a34f8442fc9ca0b580db9ccd3c8f760bc01ced73c028d26d2d7a61b5cb34997d3496b002c06a3c62311a6df0373c52b7319a801996208dc192d62fef11ae4c4a3e2eb2fcc3aed0182c5ad64ac5395ac001634c66ca7cf34625aee6ded224fee69cc29eb73198cd321134630df64a24f26ef2584c36bf118b5a8ff6de4cff84d68940b01d73⟩
def b154:Cert (0x680100000000000000000000000000,0x8000208ea82a800000000000000000000):=⟨k 9 7 11 0x7503fd3aa8c068275a024a84125d96bb646f92f632739dabc80fead2873a5edd9127cbe8936350765957eb4c9c0dc67902c39b0e9f939a55ac6bbf1d9de49234c9235d6b9c8d702c669909369c26034e8c9c0dc6bdba5b27e17b1a44ca893074592dc7658f3⟩
def b155:Cert (0x80600120000000000000000000000000,0x8000a08c8808800000000000000000000):=⟨k 9 8 17 0x457b3f280b394c9aa89759b3f926c325328759327ed3648c6b64a24d98970999b2b9514ccd1b399ee36933449b30182ddadf9957991eebda468ed8ee0b65232268c69ae4c9a00f337c1d1249864c79bf325b558dc469b3d58aa60f3b212f158f2a247e1168b16aafc0155aa9b2c84b1af8ba497348168f1769707b99eff986d726bfc7d22406bdfdcf8dadc80c6988d6e0700fc963e2bebc650ec815096229f9ca8d72cf73417b01d172a3fd6534798959613c55efca91069d902d31d606b12e2fd68979d7695309f6c0a5d80d53f586db2cb2aa25558d64cc0b⟩
def b156:Cert (0x80600100200000000000000000000000,0x8000a08e8808800000000000000000000):=⟨k 9 7 14 0x199d3fd85424fe3a9335a362a8938f3c8cde2c899edf3b293fc99a3acbd566c6dcb21648f6866b295365e2d76b9624cab6670945b9992a8b9d0bd8c9c58162db4bd31d8b461b74e2c7ab26e48f6a32b52c12655dd3455dab5fadba1d3ad8b2f2d898716aabda41b312d54a6b7311a237475cecaab⟩
def b157:Cert (0x80600102000000000000000000000000,0x8000a08e8a08800000000000000000000):=⟨k 9 6 10 0x196ce5c95f277479a67aab1203e76bd78ae5f0869135dbe7ae09754b594d9040a6c8f26f344998dcd869a482e6ce41ab66654de68d7a648201cdf89343bd020240d9c83f35acab⟩
def b158:Cert (0x88600100020000000000000000000000,0x8000a08eaa08800000000000000000000):=⟨k 9 6 10 0x2578c74ac772248d1d4d29b1445cad9796441da3cf8b19a3dc0b79bc5e0682ae12536298fe4dcd1265d2058ef2bc83f87e1568c720e5cd6b⟩
def b159:Cert (0x80600100020000000000000000000000,0x8080a08eaa08800000000000000000000):=⟨k 9 8 15 0x6d263f1570803411210d0ccca980d0393301a0726efccabadb4fa0e0b5b9926abd9a2e8ba6337183c9a5720f54f668667e9655ed6345ae7fcc15ede0bbcadb1a2c1cbba307b195311a0c538e023cdf6c061f9373f264b4885c2a1a4ad015ce56d8d17aef2c092c2d9cf3c6fcd6b9cb021543346372b145523298cd06f747212f0096f8ed98247c89a7aabdaa8135b8547a9fdde4ab29c2669fd72b629eac6d73a1a53b34b0f2aa6e7237433721e563c6633756c7eb729d0dd56e70929dd8c6779222155e534d6bd52a6ab732ad560f58f35cda41ba0e16298f8e4881d4d1e13324dd3cba4b73a4953b2f8b⟩
def b160:Cert (0x80600100000000000000000000000000,0x8000a08eaa28800000000000000000000):=⟨k 9 7 14 0xbb7d6bf19bc6dc2e647615f4b914dc5edb25f9c0ea96b5dabdb8bd4f110c92e4bdfecf85efcaeb0369735efe1381d5017a90221795ad0a7a61e486eccab652bf324c3a32fc5924aab30302eaacb⟩
def b161:Cert (0x8600120000000000000000000000000,0x8800a08c8808800000000000000000000):=⟨k 9 7 11 0xf68a580b0bf6c9b02c37dd244e4347985b73f5b642c34af04b819ed05a4dd11e190471b45985b73a1a4de13675edd084d9c4b1640cf6c24c9431a37dad799e2eefcb2b447eb6809616dcf15ecfcc44bb1aa6af2270b42cea98a69223a4e1629ee6bb6a7a35d909133948f04ebb478e5d8cab⟩
def b162:Cert (0x8600100200000000000000000000000,0x8800a08e8808800000000000000000000):=⟨k 9 8 11 0x2113c1697ee5486d7ecdf6fb6a84999e5d0dabee8a9666dcf535f8dfe0b4687b419d70458f2e9fa2788df2666036e9b6499e5cb5c11d56dcd6bbfec83c872417eecfbfb4b2e36e17eeabf9ba52be5ad58d2cb8f16e755e1344bed5ac66d567990bcf2c4bbcaf79064c0b84416488c372956e6667ffc5ca817e5eb73cc6418e4e4f2c4ba9eb1d1bfee964cdca528b237246de2ee7e5dd32ce2d90ddf0b44d20cdc88372bc9bfe4f6712f2d99aab7725ed4ea9ee8c99c2708d2c34556e5fa408f4baacab⟩
def b163:Cert (0x8600102000000000000000000000000,0x8800a08e8a08800000000000000000000):=⟨k 9 7 10 0x7929bc5bcd738cd15f2d6ba1ae0685fd664fef09c5fad60ddcbfb8b84cb98cd2e17ffcb02eabf1a3340bcca9dc71e2ab59e48879a55405e131db57f6e582cb8c0f448d7cca8f8bf27039529be594d5e6536ab2201b55c5e2c82202c46c1dc8bd8402f58cd81635ac4b⟩
def b164:Cert (0x8600100020080000000000000000000,0x8800a08eaa08800000000000000000000):=⟨k 9 7 11 0x664c6957e993ed7e76c92d72cab57564b411cc66971eaab31a57f9fcbb2f547bea91709e6f85a4f044f5579b8f975708b771dc79aa45de5c2adf1af3957a91fd74b7c2af8d52ddc7375aa3ae7399ba96ec79b6dd2fccf044db6f37bcf8d7980ca683e42364dd203d6fb6038d1f2abe1374db34206dccd3ab75917930805cc66c08e5d7958d6b⟩
def b165:Cert (0x8600100020000000000000000000000,0x8800a08eaa08880000000000000000000):=⟨k 9 8 13 0x112897ab2702b644ccc76bb642ed226bc222bd63ec82fd0f390441da03e94505e68cfd2dcabe41110d22f208ac7a319abb48a075444bf3cb59b14ba3320fe96e6b357bf14bc45f9f9763c4bbb27084373aa10d6eeab4058c26ddebd8b988f2d19c8d800d8d1264246985886e7a35ad76d5f1c9db8bf3f2c8b5569791c1e0cd25a4cfcb466035bb930c7e892bda0c140e4135ca079622c6c96e1178e1142937aaf4655e3e7ff01aa3edf2c999e60f99627976391be48311a0b601963b589e7a0666dcc0691e5e112a913ecb77aae16e0f32af8b⟩
def b166:Cert (0x8600100000000000000000000000000,0x8800a08eaa28800000000000000000000):=⟨k 9 7 11 0x31796c8abbaface52bf09e7c0ec6dd0c84401b65816797502df8eaecf3384aa925bf328df4666c72ab5f1193c5eaafccc9785cc805af6ce6e8e232f99405582d64d549613a5227996219304cbcf724055817658f3⟩
def b167:Cert (0x80000600100200080000000000000000000,0x8880a08c8808800000000000000000000):=⟨k 9 8 13 0xb363c9cabfab5e48b952ef3334e4addd4d61e4e4b3d89613584dfbb58ef5b94165972396658b7523d8a40ac12d6f5aa7cbba7fb60fe63cd83cab47aa01fbf109763a26bf2269527f41655a5f2496f115e31c6fa0bf26cd4e09699d05582f80e2821a584dc755c2e40db1cf3334f5a59a483dec345a075bc8487bdc882eb84ab2520cc395c62fc69e7c823b1285b3fb4707bcd21a1c6c36ea7f373aae4b⟩
def b168:Cert (0x80000600120000080000000000000000000,0x8880a08c8a08800000000000000000000):=⟨k 9 7 11 0x6da5ded2e58aff2af849160311a235e9c69356ba4bd78f5709680625fa56f11b34f4e305a5dd172fc68b922f5d500c69e2d5ef7b005bf5b0dabf0807095e52cd3908b0669c975b054f2489d56b5d0d17bdce6b5c9c9e311be2af7200df9eab9e3de6fd55e6ae9dc4b3aadeacb⟩
def b169:Cert (0x80000600100000080000000000000000000,0x8880a08e8a08800000000000000000000):=⟨k 9 8 12 0xd4dd784b94974b85cc903057daf5b7396973aac564f65c2191040fd6d5645e2e7c9ef34c90319a5492a638aaecb8c8f7f388d6efabcc9562e4bf252da9b85f87e603d56ee5c9cf8b1e0d62173c9c4f5957d7aadb4a9d27cfcc6292e7349f1f1765c25b6db279e319b0933dca40680ec7392e7e4c668f21267bb1c5ad70905ef22f323ccc7a57fe519f98eaa74981d574941e5a4da1b55c078d86536993c91af4bdb9dbb582d53c6c5b8c4b⟩
def b170:Cert (0x600100000080000000000000000000,0x808880a08c8808800000000000000000000):=⟨k 9 8 13 0x168d77e43a5552585f54c9caa0226bdb0504b7fe0aeae949784de6c9f74e2ecb9584a9c707ba4952586d8e0f74859641e45d49765a339596fc5fb56b88afa5fbf255644b5ec1e5bf11562cc66b9e140366cbb1b75d8f0b8cd905fbba0ac6709ace94bff846e7558ed61bc563327ab67dae480b3e13abc33416eac72cf5bb0dba754558d62a8734f93ecea67283f1d0daa7eb5c7fcc57c80d8f86e297189c683f4a33f5adcc56cf494673973a31070d6fe49b9d5ec668cd1a92c66a33bcf93f498fea9ac1e2071ff3c262933c4b440f118e32ad64e507434a9b9f66af6b7b1b03b1f17e9b38d0aaf7fe72b54cf6b0b1035ac4b⟩
def b171:Cert (0x600100000000000000000000000000,0x8880a08c8808880000000000000000000):=⟨k 9 8 14 0x176b2f128e3240c9caa37e2e9ae35db5c1a38d5326735d98beff9cad0d2ab12a0346642578baa60b5437d67d927e58e54cf2337db5ddc98b99c5f938c91e535ff21bdc61c6648e9d8e0627f2519dc5ece4a5aa5ece4c2f9314bd98bd4d510d292ccc9f636ac16d2b7375200cc42a6b990d13e4ac775965d419aa446a9d2ae7600635cadd0146f66157cb5b9c9e2e5ae3ae68a811972ab05aee20b92b68100eed4fc7055c0ce6f14aff380258b3⟩
def b172:Cert (0x50000200100400200001000000000000000,0x420040000000000000000000000000):=⟨k 9 7 14 0x226a8c00da3f0bf90a6f92570857535284ba48509391d3a555bd3626c364bcd210b354637db6b769e539301d66a68f20767d9a7cc8d29b26ab2e7c9aae6c3dab7bf3c501c6d37c9582d22d1aed01a2a8036a8398174391ba30ba2d91c5ad22d9145aa94de2d692bc0cf295eab0a21ba7ca59042cf13067e659e574cd6987a81d5573⟩
def b173:Cert (0x40010200100400200001000000000000000,0x10000420040000000000000000000000000):=⟨k 9 8 14 0x1f3fb498058b2926ccf6e1391aa5a50a7a92bd50cd82c48529580d01a2cc80129066ebc066133ac81ff5f91adb9df6cdf6336596b65bc97391e13721ab4ee98cd7a63c0172b9032daa5558e60177ec80eb80cc72a485c17eb30c34120cde9b97fce928072ecd95f99b0d509c9faf2806f356b8d7392e257a5d2d0ee53aab930596d5a2db558f3c9f64d8040b569e134ad1aabd2d42ba8933e79997329a1dd8b05a1443e480c8b⟩
def b174:Cert (0x440000200100400200001000000000000000,0x10010420040000000000000000000000000):=⟨k 9 6 12 0xb6f529737e5a7402c36e97c9427ab978a65492117e972f5c048faada30d8a669bdd639e8cce973d7c4fd6386923b32b8f5b2971c9853da21b750489b44eeb10d2e05344e93106982dae663⟩
def b175:Cert (0x40000210100400200001000000000000000,0x410010420040000000000000000000000000):=⟨k 9 7 12 0x1093642249225301a5492516ca5c54977e4b13ae1b319a95c49bd2aa31548613589d1614c3203cf5502e87c9d3bb005aa90937af536645fa64ff4a53a2052e5d37db5cd32944de89cb21a876e5674b06663⟩
def b176:Cert (0x40000200100400200001000000000000000,0x410010430040000000000000000000000000):=⟨k 9 8 13 0x1f9805b52945f93ed8145594a6dcff26adceb982944be72e463abb5b1472f1c7cf9316608bacbb1e9292cae7a5dad223af47b1f5b58a481472ff2ec22726892af037ebd10e9c4ca6ed089ebb902691ff5c53652244d0d97eb0a6f5f2489c7021ef2929a143a694cc64cc0681e27d641bb92b32c72c2b2dbd415e4958e56bf552428d9c96d3488871d9569f655245856392005d166a149236df4b7199a4c5c5321a670a513451a1a053c8e9d7129a0f15bb930ce89726535f29cc39396a7593154ce984d0bd28068961364bb481115168344f94b3b51ae44ac817e43cd4b⟩
def b177:Cert (0x40000200100400300000000000000000000,0x420040000000001000000000000000):=⟨k 9 8 14 0x3d6398b93deff4db5397b509aa8242989e56e36d9f5a2d8ce8fad8839b32d577bb1154d9f5aae6487d6c40a659b55a8472ae3150d7ae273cd56c2779bad1efef18b8ae96d708697026f1d29c62dd3a5c06f37880e35d4f9d1fd735aad64a126b48158859bba6fb42844da6c2c5ed9801adc6d120dd1fd6aa390e70489b44d5706b13badaad0a7959ad1a629eab6ec5c73ccc83a406233196d0ae6e4106ef77a6261366f423d00c8b⟩
def b178:Cert (0x40000200110400200000000000000000000,0x420040000100001000000000000000):=⟨k 9 8 16 0x19b5a9e78a0e02d92030cea3429440c727f5ea489e46a79e2838f9faca6a2f505193c7141c7cfd649b2e72356bf50519ca6870d9f24cfc936665ea870dbf24c6f4df3d90e0565cf99aab571a38d7a5322698e49e39da3d809e1aba8df13cc39dedf115c2593a4ecc6b47d6c5a29b7e1b7dfce1caa7abf5c7d1d0f14681cfa21c270b8d2d4db852d3c9e6dd4f904b7bc85a134c684f1c24cbe12d982c5e40e754cb69b06bb5d19a9d3d790d500577b6d844fab6271b6a8ab54a18bd030138cf469314ee978c966fc7157b6d9f5c2418c4f09b278e04595a614a5e4fd76985d826d0d419966c124cf2724aa05a816bf5053b3226ab78aa9d7c21584d52cc9a0de9a51ff1a0db67d7085eb4623a423130e603⟩
def b179:Cert (0x40000200100440200000000000000000000,0x420050000100001000000000000000):=⟨k 9 8 14 0x6a489a9226d6d9da7e62932eb4cbccacd73d1966d3b92776b4b98f4b83b8d6b96a6986595ed14cf5cd8914cfcccb37e3c5d2e5980649dda227824eed2730e68b4388b79239b32d1687033958e50b8f129d475fe46b2218f54cfaa0c32cb36e94aee941c6479ed6c4d16a2d0e6db6989c55a1c1cd9973b7ce142cdb653bce53be57b5b5351bd78d31ee440535cdf3e457dea2263405e349bd54cd1691189be4cff09b3a80b227edba36181ac39cf3⟩
def b180:Cert (0x40000204100400200000000000000000000,0x420050040100001000000000000000):=⟨k 9 7 14 0x17b6d867ea489bdf5244b6663a18376b62e6b40930276b4e703648737469080a659f8519a3484167ca6b1331aad43a96d65348943f19274285348849db67862663da0e7591ad1c45532251018e87e6890fb5fd6e9d094e93a4a24dc249f4eed4daf140bb72b3ade70f8d26e8fae2b⟩
def b181:Cert (0x40001200100400200000000000000000000,0x424050040100001000000000000000):=⟨k 9 8 15 0x1d97be8bc89bd0dd2d068dae29799aaa2264ed4a394914df124d0649caf6bccf66cb8d6f32d4fd267b80f139c0da6393ea93e3e939b52d377b589e2d4789cda979b2fe9264eed4dad66e50738ac66f1d6895e48c29a05e483a1f261767d775fb0c0bf544df6811d78c52e37eb02ae70dc7c69ced0e7d00cacc7f99233a0aa45a497fc99a951699ae3728bcb32df6c940357a3960a39b51a078a19a45c0bebc6a3439b8d4e66fb45a6352440afaec99e5dbf298ca018d726292bd2e95ef967253894dd9aab590b5021e695a3059924e45df56e90137305725a74ce6b⟩
def b182:Cert (0x40000200100400200000000010000000000,0x1424050040100001000000000000000):=⟨k 9 7 11 0x1fb46888c5ef3ca49f4e73b5396c627b5aad7ac6baecae32d04ef4cdd692620835566ba187345b8a6329a754374ed6c4f499ad0a6e6ac4fb6936a1a9ce2bde6090a1cb5703c6849b842bf4d0ce97a26b05aa4146372cd54f0ae666a59f1a31305aa55cfc78a59b936c42654d78b436587282b45ca52cc603⟩
def b183:Cert (0x40040000200100400200000000000000000000,0x1424050040100001000010000000000):=⟨k 9 8 15 0x167b96a4ce469ab9e9c0e1d305a252cd3295242524426a5d0d7ce94dee5b0dd2064de7544a5a2a955644e1a3cd6d1c025349ae78052db2e403086fb32038b3679900058f36ca179ada2eeb9fbfc733840a87abf52362b72c26fdf37e26301e65b284c128328c70e56d6c4c2be4a2d8a626f3b488e53ad099b6dba126bf1e65b284c53a26bfacd6967e78e7d73a6e8a1d333343eb4e3cdf3d33789c063130e18d56ed6b5a8da6f8ac4dc6e97359ab6649939b8dc611139a5d88d49e073852835a3eb35a5980643⟩
def b184:Cert (0x10000040000200100400200000000000000000000,0x40000001424050040100001000010000000000):=⟨k 9 8 13 0x2f2c4b614d24d8e493312b98b43f1e2c5e59b166ba003dac5c1aab681b32e2d73b58815a8d21fd7cad46215f48b850974dbdb16b2cdf9d56ef355a3441a8a6ccb8b7a28f30af1926dd26786888c5f6b49ac5eb94049f5f642f1e76489c5f8bf535dedfaa180c2b6a903d690926fc3bdbf46b4075444f57eb68d6ed11352ef6cf0dbdb3ef621ad55b40d9973c7b4b5ded24cd449b437249ac4ed408063cfb200863db⟩
def b185:Cert (0x40000200100400200000000000000000000,0x10040000001424050040100001000010000000000):=⟨k 9 8 13 0x125cbafe004936b9344c22557c98a75ac4b6173ebdaf0b59ad3a96e74408452f94053306b526fdaa1f5f2f8fb2d48af1423130ae76a8d24c1cd57ebeccde0321eac562fd61cecf80bf54798242be89365cf542f2efaa179b3e67aa39fae29cb05bc95a39b55cd6e134a7c9d1c31e7d9d2400415d0f36a4d6a61dc86a3473fd9f059b1cd0f331580fb3d924f973bcfd3976b55aba16bb5227f543bcd001f24062fd64314ded3⟩
def b186:Cert (0x40000200100400050000000000000000000,0x420040000200000000000000000000):=⟨k 9 8 17 0x1ab7a699e2239796a340b1a3a51a179be227d76b57f67c8eb282b5271ab5ba4798a6fb365f787ce9afc6a679248f314ded33c8f176cde6b42f72ed37d9a0e5b4c7b631dc64934fcb4dcedb21f724d8f7768759454ca366b4d6fdea36872472eeb4504c96a3556f8bad856a95ac225233e20ca3029abf6dde7e0a9f6698334a864e4de6c93b26c5c8d1e0d761da6c5f2936063d6ec22c73b5c26fb910749b393ec8d3a52b766e972ed4dab⟩
def b187:Cert (0x40000200100400011000000000000000000,0x420040000240000000000000000000):=⟨k 9 7 15 0x548122d97e1b64e39539254a33e262f520504251cc126c32f84e38d011bede698fc528c4a7397ae76d5354bb35ad46e1048e69937611699320d16d12c8992a53aa096f05a9cc270c53b5a0b6e076625bcd1202dabd4bd090b26cfab53a912f52d402f6bcce0a63b339a2ce3a8da6754c2b⟩
def b188:Cert (0x40000201100400010000000000000000000,0x420040000241000000000000000000):=⟨k 9 7 13 0x8be7456ad68f235a29d31f81c989c34ef5b49274dd9534bbb118939e06c66d4dd67eadc2e4b329b57b11d329aecca6810f37a77b6cbad58cd54ff1188301a3c32c1e2a5730476cc95cbd2dc62ce992bb3926492ee396a8e60d890b5bb9718bcad5295d3786e3538b5d33⟩
def b189:Cert (0x40000200100600010000000000000000000,0x421040000241000000000000000000):=⟨k 9 6 11 0x8b7b6e96b2236d22f06ef247434d6f9f2348d6d56e5b57c9e3d1528cf619920c91288cf754ff2954575aadbe7111064df63db86b5bc8466d14d2536ad8b⟩
def b190:Cert (0x40000200100400010000000000000000000,0x421040200241000000000000000000):=⟨k 9 8 15 0x8a191202f1f0d2275efcc54af55fb9f3418ecf6e0461ed96794c1ac439a54de6c5a2d36e8b6d9f8ca6a71abaa739ebc2872d46c82d1894c7bbe96da6cf19bcc32346acd224ab52bb6759f1bd67b49be45b148ad9a71afc1b244e78dd9ad719d392a33c3cdf06cf8948c9bcde212c94eb164e091a754dd9c370844d19f35488fcd6b9c9cdaafbce73e35dad58574b5769f3c7235abc5c2316058f3a4b108956d0ae5f6e5da7758da70743535ce39c6da3b108bde63952248f38e1178c954a8a945954fa956a5799ea4ad03dbcc810b2abf52568f1b17c35c93955e97ab7e6829a95b57c3⟩
def b191:Cert (0x40000200100404001000000000000000000,0x420040000210000000000000000000):=⟨k 9 7 12 0x2a4db82481d6f44b55dd8c7bd357c5eb6bd1d5c76291cc29c2a7e935e792175fe6e3eab60be571cdc6a518b9063f4e0dcb967374457fcad601ac1225b16794a43087b59cd20cab5a38aecac4e8679913cb5be7c409629164f4816b5ec523074c205b4b72d31f20868e6b⟩
def b192:Cert (0x40000200100604000000000000000000000,0x420040000211000000000000000000):=⟨k 9 6 14 0x79ad791cd6b164a63f21c57cfcb5e598c2b30e784e12cf35aea6b119349b346347a9d0b523⟩
def b193:Cert (0x4000020010040c000000000000000000000,0x420040200211000000000000000000):=⟨k 9 7 15 0x126989ad4e822cd698358e7f9fc8161c4a6af5245e0cd6ddf143c81356e5aa910b31822d2e6aaa59b4e7e0d6b530e06438d5b16734d865e36ad68b715ab02d13a5d5b9cd20da46a78f46cb5aa781ce873991a945a6aeb99ae6d32117c91ede0ce44c5b5313⟩
def b194:Cert (0x40000200100404000000000000000000000,0x420040208211000000000000000000):=⟨k 9 8 13 0x12377309a1989a4ae0996a71a8058962c7266f308805d4dd18978d5242a6b54ed326812fc619023209633dae36d1cb34e647436993cdd6911a5ea6b629c98f6959ce5d6c8d399aaed9acd6b96eb44fc1b118f6f863dd1ad2190543f1f2e9749af53cc39a679b91049f263bacf5253d6998c9298ee782590aa6f93a08c08c4a64bcc13f8f354e10c3242f9bb36ad6bd4bcd204b55cc9a53acdf0cb90aaea5aac33ac9376511ce52ba33cca96cb4c7adcd48369b0af7599e7a9221aab79e096692a6fcf460d6b44bde0b6b3acf7305fe488dcf06497ee890e6dc922e7c9219ab97e97a6e316058f3⟩
def b195:Cert (0x40000200500400100000000000000000000,0x420040004210000000000000000000):=⟨k 9 6 12 0xdca0d4e66b74bb12649314eb6f9484fca736ad6b4da813294de908640276b4cb06a126b01aaadeaa05ea66feaf530cf56e8e3eb205b8d222d62ce327dc068aa10feb⟩
def b196:Cert (0x40000200500400040000000000000000000,0x420040004310000000000000000000):=⟨k 9 6 10 0x4e78859dc2c4dac6e5019ce7e9d9bf0c7134b3353ea6b949cd28dd67c84dde2e0804cf9ba5086294cf34e9fae26ecfb2848266a0cdab⟩
def b197:Cert (0x40000200500400000000000000000000000,0x420040004350000000000000000000):=⟨k 9 8 14 0x1aac5ea9422e9c027c7fcc33810dd6d03546ec4e527cd16b5f3ca08b589f0d96b5e7dc8663409ee7c91c13e86ab5113d53e6fcd6ba9be7e5626ab40be8ea6d1eb28c9e6ace5626b58a5468133e69598df1537cfc39c8d659d75a398b33f7d0349cd368a679b53c6193619e2cc441aacc1db8b94a70ccf9813326a340ba775599a9ddf9a2d84f176a604dab51b1936166d86a51089dda8d5f8d169362fc3f8cf2deca85c6b6bf49b98e78cf9817b9dca538e27769b1ca9b25e138cd4d6ac2bf10ca332463a59ac89d0e39ad63e38ab050c1a02740c9b4d8e464b36d46b5a980d8e377358ef54d39d4da1ce638045232753548f9b4d5286605ee7f28ccfb9afe519aad51ab4e7f93e0d7e6a991304a30c990feb⟩
def b198:Cert (0x40000200120400040000000000000000000,0x420440004210000000000000000000):=⟨k 9 7 13 0x4a940e217fa65a1c13b938c8710bfd531c84af7b92f367cc92f580436d6af89aed261270651d8a5d22f92b1ab11a1286391e295262981216d072cf32109eab1665ba446354d92a464c86e1c9894dd2a7c842663e5cad5be18bd498c97540b426f92660027ac8b⟩
def b199:Cert (0x40000200120400000000000000000000000,0x420440004250000000000000000000):=⟨k 9 8 16 0x276a53f3ce34c347804d54cbccda66ab5491bf048f6e84ac72a5f7aa56b91a3cc0b0caaa5092a91299ad6091e6aa04caf65cc16ff16b9b129a79dbf4941660356f5dab4d2899cedeae4699078a5f3345a654d22f1ea742ae32a8aad5816248b23a60f3e4c64eb178f7e66c326e93ad1925a8f495813454a9035aa892ad33327a9d0d5534017f5e0c7207890a5f9a8d026a340bd3369a49a4769939664eb5b570993d30c8abeca202feb72db24489966aa94debb2b43c0e78a2c92aae6b747e3022a8966b4d68736a4af46f17319549b2510cb9aa59bdeb91b178a07aa8f391b234399f00f326a9974a75fa299ad6ab87261293341b0c9897d743⟩
def b200:Cert (0x40000208100420000000000000000000000,0x420460004210000000000000000000):=⟨k 9 7 14 0x189a40b4102668340f9acac19a402964bcb701d14bf27cb744acce384be5b0d52db980daa628e18d52e41536545c1e5d522a970991aac737e68341699214b0ae76a12587453e4b91a946a034f9f8dcd03044f958faa60365b4c2255387ad5721fd6cb0962f468b5586bf5f9427c8cf799aa3b1ebc6b5a33⟩
def b201:Cert (0x40000208100402000000000000000000000,0x420460024210000000000000000000):=⟨k 9 8 15 0xdda24b1a297e7634a9a30a760c90a7bccd6719d3ad017d273a14b74849f78d010739094f9758ab2cde8b294eabdda1b74b31ef2529e8e19a4d918dd72d5f6f3e7d7f9dc8733e26de6ed4c06b9e618eaa61580d862d717b0940bd80340aa7694e6683528e9c6e1595119a5ba7ca4699ec49e84ad36d506529b0d4afc5c652bb31b9a24e91cb2ff7f12cd6aca9c28410a4538c7a37e8da33d8a6f987391bf7fe40619c661590d74eb7a2cb294d19913⟩
def b202:Cert (0x40000208100c00000000000000000000000,0x420460026210000000000000000000):=⟨k 9 6 9 0xc55a0e013971bad3f399a735029113019e4c6d52f9b4d5ae666ac4edea844e99f278b4f99a8374e378dbc444d1982f822ea5a563354956f1e8355bccbe723⟩
def b203:Cert (0x40000208100400000000000000000000000,0x420460826210000000000000000000):=⟨k 9 8 16 0x849179db4b5491e8de6ad02da9ae5b131016d0c16c31287dfa6e130182d8625299a0dfcbb3c22716bbe689f5c27d70cc6739da3e52f5719622d6ab699ce5894039a6df2fc508737dadce192c0644e7295eaa19f963e9406c4227a3e18cd03917c5d1b0d22f75eabab05bca5c72d2e198171963d89808be2e8e731c0e7c97e7d36f9c9e2fa6e17d1c380b3810413fcb738ca337ca092c8980e96af4a16529455584c0b8db8b54ff2ab79984f474b40b918d71b40b410d01a87c1ace152c1ecc13d40599e2f06971952c024c95174fc1e4e73838b2275358b4704cc6817f0b57c41aecd3f19d4dd1bf325222d62e538352971c259192e96862ca9c2e9d23a2052e4b8c91342e6effce96b59e744cd6afe089b172348ba968cd2b⟩
def b204:Cert (0x40040200100400000040000000000000000,0x428460004210000000000000000000):=⟨k 9 7 12 0x85a8a84d06de63e78e0c5e99f09679f131caa732058f3027d053cc81e250c1ee4ae404e06fd31735dabd7422ad02092d7a156f1cd96b4b9fd7e9c0c405a0d01916f9165556619698798562d571fa828492a18d5bad9a62c36e9c7203320911743⟩
def b205:Cert (0x40040200100400000000100000000000000,0x428460004210040000000000000000):=⟨k 9 7 11 0x2a8739205b6d766f0fbce58987387c91aed6ba5087cd06e5354518a6ba00355a15c8ad68508b2be4cf342013b8eb29f229ce704f3e2eca14e832b14d76b58fa09b4c992b10174a250219544322feb⟩
def b206:Cert (0x40040200100400000002000000000000000,0x428460004210040100000000000000):=⟨k 9 7 13 0xd352f7cc300e4089a0d91a0d0e6db5e92485a2314a1339a22f367cc332166daf520f29193ce93490a41a30f9fe605d2069f311f13a4b4d626691e21c98e59a7eb15ab3e10c29aed9c9091b4d3e6d358839dadcbc06398639e018887d735bcd2201f8e34b40440e6c37ea326148a40682a4645aad3e1648f9afad12d7bf007390e743⟩
def b207:Cert (0x40040200100400000000000000000000000,0x428460004210042100000000000000):=⟨k 9 8 15 0xb64bb9108074dab5a6d918126d20270e7c96bd068100dd681385e88a032cb978e0ef367cdd20702022287369b97c8dd2e9b8df2589a2909114febdcb13e9f26c0264b239e6eb40bc81e13710394181603e7c4e1a4bd3e4b50a64604fac1f65cbe48171e52459236268a141dfeb92d590c29aed6575ab5c9c08d590dcbc087cd06e500c730c056625321a84818303992b31c98b9243fae6b69aabc3204bf79931cdada2e00e72f3ac180331a05d64082681c2b91916635af624e5a8399ad63c88064ba447cd7d743⟩
def b208:Cert (0x50000200100400000040000000000000000,0x40428460004210000000000000000000):=⟨k 9 7 15 0x276a5250d6e9832495479221cd1e68a440ac591ca9a95ea4292b9d072389449b2e70b49215ea408e879f958d03c3864aacf34c148161c22d1557867b52b128e7837c8b078cb42b861100f12c50e687e68340bc712b44d33e667932533721cd89d263954fc553e3f0496b41b2c411dd2b1cd337c951190df02b361930e50eb6d1f9335ca74aa888c7b9f3eebd43845fa8f342603⟩
def b209:Cert (0x40000200100400000040000000000000000,0x10040428460004210000000000000000000):=⟨k 9 8 15 0xa9c1548019261d144aabdae16a092a5aad8b85b53429b969b7f89b789852c7b0c0a51385a75d029fa571b9c99709947354c215810708b318e6897191845a78cd19b44f0675a2548883c9da640acd4882f02c5884df6c04a55496a409f895d5daa93f1b88aa7c963cc595912e6ba4cb1d817a50d5cf3a73b68006e64902da12479d5011522c0262d1639aa468088bc19ed4ae89767c9e3aed5ac4879933454a054a12c581900ecd56f0c57e61c014c1e6a5d267685741176b44850b049295205b171c4192e8c523c06c4e4d0f8e2ce4fd72d330ae6685f8aa5f90002256391601684e8b⟩
def b210:Cert (0x40800200100400000000100000000000000,0x40428460004210040000000000000000):=⟨k 9 7 12 0x372c407ce7461ce4ed7c91e739e387273b49581633cc9f731b4cd9439e2e300b026a99203e73a31af32c427e6683109e05aae1d6699e45a18ba1c32503f80d68b8df82b3f245c4aa9fe7476a3590feb69ae4d3509b171333494267cf32c42108d5ce68603⟩
def b211:Cert (0x40800200100400000000000000000000000,0x40428460004210040100000000000000):=⟨k 9 8 15 0x2a98e3ae9459aecd95282907cab7900a1e66a6484e92148de924cdb2edc78a5a28d20db34109f64018dbeda28510b3da2a1f19ce509231add86ed42a40f7dcd0e4ed68355ad41c012129a25d9b4d33b51a43845d042744e92194674952c36b10e478e4c51c32f893b76b41c2ec1e1160bf4d46006dd3e8cb2242764d15283257b69afc0e530068112b90c4ce693103968348bb3229845a4c729553b14f1e1cc2643b5faa1853cced473920240f34a1a913b3b4b2fde65b291741098330c864695786c4da68f0877b5a83943e52242fca3cc0623⟩
def b212:Cert (0x40000200100400000000000000000000000,0x840428460004210040000000000000000):=⟨k 9 7 11 0x159aa4a7e479ee769f204cf23cf52b5c32e7c93e724f804e419619a65edb670c6a420d1e013e4b56c4c52b495d66a04a12479c330528958510cf3c3788ab41c6ae86fb752843a0f207b9f3c7921299ed1e55603⟩
def b213:Cert (0x10140200100400000000000000000000000,0x40000420040000000000000000000000000):=⟨k 9 5 8 0x74f576dbc4ca6907480c8b59ae4620ed2e6e515853579375ea87093e74cb3743c0a743⟩
def b214:Cert (0x400140200100400000000000000000000000,0x50000420040000000000000000000000000):=⟨k 9 6 9 0x1b34831014f9d6dba022ad9e7c4ecbabdee8869700998ed5c3173e5a99e0a82700322c16b8d22c7353b03fe79b8ed3e7a4cccb21348b2e715f6dc4e9d30e45e0a0422d8b⟩
def b215:Cert (0x140200100400000000000000000000000,0x450000420040000000000000000000000000):=⟨k 9 8 16 0x29204024acc9822f48130c957722e317d59a817221e1a87721c33f1becba157065d0525344c26b738a32b102f8a1c1f3240d407424b3a61586d0675430d9997cc9674d94abb132b14975b4b9b73466db4ab83326d939e5c8adb6fd1f30a10d2e18c269a9d3fa4562e1d0f97d2b5b8d62c09d79b3d2b37c38faa18cd1200c8057637c85152e8bbc918debdcb308ce52c3673033074f960e0cfd2436bb29d37615322f4b9cde68bd86c03ae54e26ab62ad8c358fb566641c98536502437eaf4856637cb1e4078137c30dd2fb20026e33c674c2ba1a6d0dbc315eaed4d406159168361a39d2e52890a6ad0ce9c0cb80d4e04865cb5a1833ec90710258e5a13⟩
def b216:Cert (0x400040200104400000000000000000000000,0x40100420040000000000000000000000000):=⟨k 9 8 16 0x30692901a7b98a0d159c8dc873653e64a5c6bcf915aa5af44e9324cc4d6f04f247867795bd29de56fc1850f331a4722903594ddcb13656bcf982dda2adbac39f0ca6b507323a5a5cae4567923badae63991ccc39b8fd35c626022a1b23faee6e9e43478799669754d586deae6378992742f6a42f69aad3efc5d0ae3bd431dd66378b989a9182d660e48f67ce619fed7ab197ce287344e322c73cdf4953c33b96628cc46a1f38a603⟩
def b217:Cert (0x50200104400000000000000000000000,0x440100420040000000000000000000000000):=⟨k 9 6 11 0x9ce93edd28a659222115deb82e9720eb57d4d948a44f3066fb593d4dcadbdaf556499b93d30a6fb7481720a7c444c866e39d2c1998cd3b40be29e9b592dc98bf4e01e76a15a5c93⟩
def b218:Cert (0xc0200104400000000000000000000000,0x440110420040000000000000000000000000):=⟨k 9 6 9 0x44930b9a46a3dd99934290b4b066e48933a27ebae5e48a8fb4eed0580cdcba9d10a99e787d05f0e9653479b1493⟩
def b219:Cert (0x2040200104400000000000000000000000,0x440190420040000000000000000000000000):=⟨k 9 6 11 0x2978abad4ad69f67ab2db0c91f242bf1c79dab8002a39b09a14b260a8cf482b4da9b7861443b8e98d96ead6853ef067d92a6608b⟩
def b220:Cert (0x40200104400000000000000000000000,0x442190420040000000000000000000000000):=⟨k 9 8 14 0xda6086c97bb4d85cc12e150c573a51ccb176ab069d5c072cb8537afaca510ae66381a42e81854120290319708bd2c7324620cad7861b2ebc00ce96e5be7968570c05c6256692236725d6d367543128b9bed922e5674b31d8fb284453c63fabfab291e8525a250ae9c5344d1229d4a7ff66a8792088d9b2f573e7c4ef25b46999a5d4d89cbec8f2410052045c0de26840cca6e4dfae86c567c4209addfd2401914e88459539c903dbc464860f7e0f4d56c88afae698a8a70348bd48718f20e5d4ed9821c63dcab9f5853b2e9507be932fd7a4b9e008753bae45a48b31933⟩
def b221:Cert (0x40200100450000000000000000000000,0x40100420044000000000000000000000000):=⟨k 9 7 11 0x6672a280c9711bb44e45f2ba9b578bed1a9270b62994ea6567cc192663a446cacc2e493ba85ae5cd79350875d94b8e575c3245c926858a5cf3afaa0792fb205d3fcb32886b92799bafd6dbf9598f1351e7081e561c6ba1c627f9ba49206d2b9faea606439499e48e5853⟩
def b222:Cert (0x40200300410000000000000000000000,0x40100420044040000000000000000000000):=⟨k 9 7 14 0x1d2622822492b6dbf50a6d3fc810d3251af7cc671014532d05e6018874ed3ea74f0e40a6bd301698a62f4edb7934f93414da66a1472d598e40b1808d2f8b5f0001cff3c2542be2648174b24aafe78a2b966cd032d255bc69d851a1c02e07e3⟩
def b223:Cert (0x40200100410000000000000000000000,0x40100420244040000000000000000000000):=⟨k 9 8 16 0xe51a310158874c12ffd013d2b97c99f089e3e58a62351f1cfae75993e89922cb1030e7997c91732333acdd37cff0d925d6529e671b4de67699ed6ae86b95d70305fcf5efb459ad6195a64a6c5a5a0d6bcf4b4ccac1d6992d516835828c7097814122ad31ad2c521deeb91aa56fd2c3a503bb6051624b4f5244e18294c87ca4a7425ae4f3249d6ac1ab325bc55456112f81cd6b45b194e5f17290a69599a87301b6d0e02ab32270f10a3e501133c80567cab780b1d2d02fc615e2d0f382ab33ae1c14d733c94d31b9090b81b4b8dcfab45ebf84571495326609add1716febd2815fcc1266293662331acb4395cea6cb50ba1a63caeab⟩
def b224:Cert (0x48200100400040000000000000000000,0x40100420044010000000000000000000000):=⟨k 9 8 14 0x31abc88169138f11e6590a7235b7588e25ad3a6a99bc19d2ecb223005f7903c798ed0e01f7486557d9b10c91a2917ccd36c9df2050c0278e28345c1e9057543922e59964d5066b831017dad30dc0e01f0caad36f17cccd74079a2f00a3e5022fc66a736b9829335dd3bc84d9ac36d0cb2dc06e63b1ea89e6362bc0571b439816334cf679a866393e509045ad7899a621ad2cd9f22a974b35b4ba5af3eccde13748c6aa6dbfd77598c09dad105419b14e478f178a422c98eab94951e9034f9c822c6b⟩
def b225:Cert (0x48200100400000100000000000000000,0x40100420044010040000000000000000000):=⟨k 9 7 12 0x136851e5cb0110d63c03d5692c5011168a3cea8284b35424f33bab1c95c919e4292b41ba7f3c572c56964be722cb2cca1e75a1a72aac2b879994831ca799adae6072fadc999ae1d731b6d11813⟩
def b226:Cert (0x48200100400000000400000000000000,0x40100420044010040100000000000000000):=⟨k 9 7 13 0x14a59aa2231822335a67406b64250919d07336670852d698c4031899641bacdba030998e41ba0c460d13c5db688cd2844454eb6b33481997369b555cd14d4699ad11231efd90acd6883004ea9cb⟩
def b227:Cert (0x48200100400000000001000000000000,0x40100420044010040100400000000000000):=⟨k 9 7 13 0x6b681ad4250ce7b37b2e5e03a7699a5ef99f1bd3721ad35accf01ada1873c74aaab9e6409c0d91f65886b439f65894abcf4b6da8a1cc79a0dae5566b5069600e7d057d9620d08b91436ef0639013ca7cba415548a3cc54088b44b50d3cca27075c5e6536af29a3cca6916c4c735cbbd7845f5810d6bd7c0e55c91fd3⟩
def b228:Cert (0x48200100400000000000000000000000,0x40100420044010040100401000000000000):=⟨k 9 8 13 0x666b917ded6ab25e64b468c4db6d73eb24ed91abe82ba24a986d0671391aad02743452d564bcc680b4eb950435e1cfe88a86c8f3204f948a2f44b13350a15026d71abb25e66b5cf06572468991f5813e9936fb3643c1db81b449d2280c02576f520565c9ae7d6190274bbe4952d69d32cc501982893a654e50664cc26d0b39334a6a4b2c9d0a8590666364e09a72d6b21b43036d72cb322b985381ad3418c4c16d7344e0da6b9635e53⟩
def b229:Cert (0x2040200100c00000000000000000000000,0x40108420044010000000000000000000000):=⟨k 9 8 15 0xb34888ff7f2b9706457239439f815eac96871ce4b409f0f095daea64013dcf24930532ccd66922feb45faf1ab3e4f1c8bacaacc39f58640bc7d9cac38133e6cb7f6913ece13e2c5abb8b7d98dc53e7139a2242c4cd35354c568bf59444e3967898a9a565e7eb06483805d8ca2262f12e40c22f8c718a478821ad361b0c43e811093c1a59d09b159f10a49fa91f0ca1a6d661118fc603⟩
def b230:Cert (0x2040200900400000000000000000000000,0x40108420044810000000000000000000000):=⟨k 9 6 11 0x3359bd2c05a25e64e480e19a81c0b026336ef6618d8a64362874eb6b1319bd95a7c34620874bc766e5ca0d34fbe82196d23e27c0160322c15bb91f325c02f80f3⟩
def b231:Cert (0x2040200100400000000000000000000000,0x40108420844810000000000000000000000):=⟨k 9 8 13 0x1523c651acc8f393e02a70689214155c090d6ca2ce8b02d66b1e04a7fcfe0245a2c5247d255a741bd8b8c81090138182c7b334b069590da4e26af7c42b85cc824ccd2a078966fcae24b651e40c9986dbcc01580aac22f4accc8ba57004c15583cc5243a2f86e985a740dbacf4f72e53a40cc14092b802b8f9284e08745866d3418b908a95c0099149619a5f8674b2ca5e4381ad321b6973a565973dc897865998af2e970362c57e6a32492b0260b0d92c5694c9b3322fab⟩
def b232:Cert (0x60200180400000000000000000000000,0x42108420044010000000000000000000000):=⟨k 9 7 13 0x353279701b3fe66af79992a531ff3ccda8d0c65c667a5f2d121803d718ad4a698d9990dfe173cacf3e0395ddc8b804e034a11914ad74b3342bfe6031194d050252dfafc0cd1ac0b19a1c03c081b440d35add3ca5c2a724841ce1da94feaf5f0b8dcc55acc9933⟩
def b233:Cert (0x41200180400000000000000000000000,0x42128420044010000000000000000000000):=⟨k 9 7 11 0x10b43204e1030cde649951a68082a014ab97de72fd2d2b81893fc8aa57d50e39d290b6665903dd2544acb264cf2e38193385ae942c66c97ba256e15381973e52ef67f4cd789d641330c90286962a9464804cdcb⟩
def b234:Cert (0x40200180440000000000000000000000,0x42129420044010000000000000000000000):=⟨k 9 7 13 0xa5e24d08318cd189268913cd40cd6b124f304ca9dc2d19ae2070b729d3248a775694bc992cd2e4bae6e98af7364985269d307318aed056070c266cccb24c6498067f342a078355700c21b2c864969b65924e53032e6aab4048a159ad3526de51c66b34034da8cadb75a5c1680496147cdcb⟩
def b235:Cert (0x40200180c00000000000000000000000,0x42129420044050000000000000000000000):=⟨k 9 6 11 0x236eaab34bef3e00bc5b10ca5113445d73635cc5656959ed61a44f19cc02c06592ee07fd6199601d99734b9eab96e3⟩
def b236:Cert (0x40200180400000000000000000000000,0x42129420044850000000000000000000000):=⟨k 9 8 15 0xc66ab84368571caf36ab768ab7e8e9e66b9833a69d118c40e794c96c539f42b8c4fa6e992426a0e25fa9e1aa8167cdd29b7cf5c6af8b528cdd285e337a10730194dcceb33206d73e0bccf11ab8d92142e652330e3a50b6e3334a02e50162984d19b94eeb92e942b8288e95b86345ca42e07d9e3fd2616ba573cb805e641903121431f4c192c566794dc7a95bf138cf325c62571c69598d6a4542c326301f2686bcf4b4db25aa64c9489f1ef275c19e3d2acd6fc53270c69d2d1cb80584dd4eb38649ee942f95d264e0603d4b3780c42e1677ce4401b8c8b⟩
def b237:Cert (0x800040200100400000100000000000000000,0x421084200c4010000000000000000000000):=⟨k 9 8 16 0x1d22307e4f38c866c9ca5a74a24e1da6c60424d5731395c8d669379ab5cac1d8026ccf95e95c42750e88a432be526e426ba52a58cf25c86eb4e0dceeb4500409bcd2281c86574a54a5c23b189530645d0dcafc8162de188d73c726755e27892f0cad3453ca5705f2716e66b48a4be1e96c9110dd548377be70c36b274a4b0e0163ccb68908eddd66e534dca11d8f97280ea9fadd204f82a481157ed536255b824d99d2da5d8cd021e7833c9912b85adf3a5bc5828176a43d2c2b⟩
def b238:Cert (0x800040200100400040000000000000000000,0x421084200c4010000100000000000000000):=⟨k 9 8 15 0x10681f437eb2da15638632d63f2b61a07d8ca11a2a1785b2af4c4769b64f670620979bca40b02657c4d16af1e12b17498661374b1e95ce7c61e6688c2b8ae725426faa0c0e60d088a23a1ba703912e5333ccf509be55d78e55568ab4e195a5ba44e1598d170e13499ce49bce70795a1775de48132b10e4e9bac1dc095c72baec3b69b4f665d0339ad969499a5606bc5e9c009c7abc78619381b6ae008e9a2833a1c0d0648e55e690f540b0ac8b⟩
def b239:Cert (0x800040200100600000000000000000000000,0x421084200c4010040100000000000000000):=⟨k 9 8 14 0x25ae99a62c8894c7de04da6c8f133520d2bc44f8d8867b9cd70b321114d5d7c9900b6bbb931b66325bc991d97a4e46df3336dce80cae011898ed02030cebce86813eb64d863e69cab91582d44cd5d68931f8fe9ca5174f5e6ab7e9784325b55bad5ef15435898718b74a12466abdcd58981322448138f2a2134dbcaf30e783ca66a8589919e786966a8404e86d56eb73335a13176a45ab3⟩
def b240:Cert (0x800040200100400000000000000000000000,0x421084200c4210040100000000000000000):=⟨k 9 8 15 0x3269d1c869ae76b0c6bc399a7e809ba6b9829205a5152b4e930ce9207a51944969ba6b90cf1b7a4c96de48b7b930b41e38e19ccd49be55872669ae7b95e310099ed1e50123278fe9fe5322c1202d7253438c5ad70fb243834d82fb225ad3ec91e4729163c86794d32b7a5152b4e189b47805a246bee439f0d59ce72f35a840efb4ce93972669ae7390af1967616e54d68404db687069035c95c918e58bc765b9b3e00274364e6b6f33595b166b409936ef373962e798ae66ce5c6bcdd380d74b91de42b55a04e721404f1fd33db5c62070848bbc56cb86972b818b45b015ccd6bc94b3ed45e72ac4c09e538db652755124921638297604f1205ecb86965b55786c5ea8138056acd2b⟩
def b241:Cert (0x40200100600000000000000000000000,0x8421084200c4010000000000000000000000):=⟨k 9 8 13 0x14acb54d958a4f94d5605c8da526e05ba6b804dce8b4cbed4ad9345e355ad364d3eaa32569e2dce199ae5f340b518cb54e39cd54964cc66f25c10c4694fd65448ccc26d11822d925462f06c992d223fae01045b274a498be1b2416c376e6fb6880bf592cc817b65d6d13346b62be99a40881f3bae9596a88846035a739661374a7ea6a424333c4c116c5a58331ba58e910cb385c411755c3f6673648a95faa93920e5278ab72e9ca6e94adceab02f32c7911019a540e557c305a436e954e58cde24a19a19d2d99c96434b3c20ae9e65164725891335a63372a948e04aa267350cdd334cbdb643162accc5439559334a64374f2a04d26689062532b72c1e53⟩
def b242:Cert (0x40200100400000000000000000000000,0x8421084200c4210000000000000000000000):=⟨k 9 8 13 0x54f161ce689fea435a78926fa5078b129a249b90fc8b3251e6fb49bd16012c0bfcd521571e6c577cc522666955105a7ea3de95088baaf1fe68aa849f0cb26a8dc5995fac2d2e66166b961364995e0d172ae8442335ca66f630ad14d4d5b9d73a530e535e656b91e920593345450aec657de20bea894e08ce1996d4a6064d1571c8b85b6888714ed49bb24a995836672ab445e04cd296b45dd63b67f250089b86dc1b1789a7fb3259809894d2dd2c3446fb6f395ce40805e0f1ca2ce53333c81307630ad2b⟩
def b243:Cert (0x4001200104400000000000000000000000,0x40040420040000000000000000000000000):=⟨k 9 7 14 0x152fa6485af5b46996d2e3ad29bf4b5cb9b5980a38c52145af2593329bc14fea5ae5cd2ca6edeb369814d0603606e52f2c99e7685371ad3dca965922192039fab15fbde69912bc66a030aec73b413d41563a50a2e76a34e6b⟩
def b244:Cert (0x6001200100400000000000000000000000,0x40040420044000000000000000000000000):=⟨k 9 7 12 0x7a69ff3fbd2243503a526e058646964435290b0c973c497099f0e46a50d0325cec2972ae35809d24ac5456c25664666b971a503eac36c4dd3cb854a7dd6e149015d1a495c0d26f9c0969a6725ad305a60102c56b3699aa74a605371de40f3b7c604b1de4eb8af8c080b4cd69b0d1581ba599a1615fa604b24974abf5e9854e8b⟩
def b245:Cert (0x4011200100400000000000000000000000,0x42040420044000000000000000000000000):=⟨k 9 5 9 0x14dda1a629e9be4c8594bfab59be6598f3c62a1404f76d33⟩
def b246:Cert (0x84001200100400000000000000000000000,0x42050420044000000000000000000000000):=⟨k 9 6 10 0x40df4a1393a60ed7aee4c4d90130cedf5fb5e60a5237e207abd214dadc619dbc33d5a1674cb6fb033d5cb3dda3479b5d7c43cb8e3ab327ebb78f3⟩
def b247:Cert (0x4001200100400000000000000000000000,0xc2050420044000000000000000000000000):=⟨k 9 8 14 0x3e7d2b4ea0a154ae0639ea967e9f2c32143c8390d5ae152cfcb132dfc8598ed704b5a804f528780d86a1fd5e46b362b0543e2a99f57958a6bfad44ae58b5c1665540d4af2869a095035a9eb321b045cb2423a763598b3409420b9662b078650fb2cb864fabd2f94c1662b2c8a9d3adba46a74e09a57e981aac02657e9d2cb25c7074f6b61a545ae1b4b9852642928886471f5659b49d30241f3b4699d6a596dea053a1aea81a0e5533ca754c15c75e341952f2a20581d5324d2e0ca3382213533a7ca19f2d66fb200d2d3c4ade012f90e009d5b4d3a29744bcc0680d8015867960eb5f56593be07529664c7963⟩
def b248:Cert (0x400101200100400000000000000000000000,0x44040420040000000000000000000000000):=⟨k 9 6 12 0x5af56b73a4b0d529fe4b9a8ddbec68918ec60a47b4da2196620b9da190e6679da65d96934698ad82e373f3645c6e39325b039e16ded406dcec8e9ea459c128482a99e0d1ed641ce2b⟩
def b249:Cert (0x402001200100400000000000000000000000,0x44140420040000000000000000000000000):=⟨k 9 8 13 0xb5120a43c06a1e4a25e242b926037a966ad30a43dc9acc72398e619ebf805216cccb28dcd215d0bfef57a329567ba1b434e885c931482e843f8614cced2e2b8344282694f92944a89a1de99f351904d6634e268573065659cda5d040ae0b15995737c8d7020aae2cf256b4f9304b1ca856c374f5b608747190d4ad67602ab69d34b42e07e345499f1e549b8161b78ea5d0d7094f149ba971c0ad2846495ad3950ae4b⟩
def b250:Cert (0x400001201100400000000000000000000000,0x46140420040000000000000000000000000):=⟨k 9 6 10 0x276a1eb4b9a143af89a6715bed80adf66ab1e9d3069e1c729454d81a40d0bcb29a5369804f2e4b950ca5069893⟩
def b251:Cert (0x400001200180400000000000000000000000,0x46140421040000000000000000000000000):=⟨k 9 7 13 0x8edaaed75b82f0666d9bdc04d20cc1774fd265eaba1b0494ed6c6d73b1b659660bb4d8e0783b4c5110e496a57ade59634c9a173b578743255763db1a4b367f6b381f96990a4a965d79206432bcd1307cb381d534daeed90a38d29893a1a84b3599acd8264b71294e0663⟩
def b252:Cert (0x400001200100400000000000000000000000,0x461404210c0000000000000000000000000):=⟨k 9 8 14 0x1f912f436092bf965b55285d94560cc0ed6a8a229a303942fd99ad6aea939a6598ae68b3462cb1cc578b67f4112bcb10b81a290d4a5d30e604924659e53294c08769ad7342e19aad381e8d66d9ec69d10b4bf3ce689335a14a5c0a85e0c96a50c63b5aa28280a85cd0ed4a0935ccd4960a50c7ecc76b500dfc893c014ed40792163b55bbd7fc873021d0c7c99ae09d292c042327e95a212f3c4e1f5982e49665b5c25332d2ba1b14d4098c048d3a19386f357b8274cc80592d321d12bf3c14a660263925a74a195e68a64ce84ccb6a1372ebe24eb90d3275592d4ce533a40f06c9f2925cb776485371c11a8d319b2515a2eed5ad2b0f247946fe5a1694c6b⟩
def b253:Cert (0x40000101200100400000000000000000000000,0x444040420040000000000000000000000000):=⟨k 9 7 13 0x336c72f8eebfe981b4f16e95332cbb32cf729bbb2fb7ea3b5b96207ea097637392c182a26e3b0a9d8d765525276bb207a5fd384c8d4ee52e534a537da3b289bada04459a3cf1d6917f4ca69728a99a25d9c531cd9e0aca0f6b42f81459849a54ce9db77196ddfafa7b4f53a66a1cfd5f244e3767eac37af4aa2c67e9a2ee74cccb⟩
def b254:Cert (0x40000801200100400000000000000000000000,0x444140420040000000000000000000000000):=⟨k 9 7 12 0x12a941961a7401c0c14eba506b29a6755b7442c88295cb16952dd9e2d3ca50158f934cc9a53629851d9933dad66bb1c6a5126cf6812517edc6c8fb2355cdc6a9665f2ced3a05722d260276ed653566d30298e48b766b3566fd76364f0a2a5b6d148a9999683⟩
def b255:Cert (0x40000001200100400000000000000000000000,0x444940420040000000000000000000000000):=⟨k 9 8 13 0x6ad7066b33923e7d9b574e86e5719a94e07896e6deec1a555a1a5e0cd326eceaeab927ca31b83366b71a95a5be42ac6f9522a7240b5dba90295f5133126f98250d32cb6f52f3b6c0eb314fd7004dcc929823cce8d92da19eaf4b44da7a99d3e8644cec3b331aa4b23441698a8d757498c933c9b299385a5c1e097c395f24a9931202c5205612b71a9489028bdb9d8f408b9ad2a6b312ac615c1d66d71d833599c9076d7168dc654ad6703449821b6dbee1968a97850e59997371bfdecf38d1ae0495e9694ed375ae3e5b6291234ec7d332cda6403c68bf434221cd8e9994db0eced789156a35f414ccab9c9683⟩
def b256:Cert (0x400000101200100400000000000000000000000,0x40444040420040000000000000000000000000):=⟨k 9 7 13 0x65c3e528a9a3113402bb386df637369a03942b70092a60adce0be4b846372cb61b14ddc3215636cd96837dbc7ca7285229b98a853720b0c8945e15ccacbf2c86c15569e646387c866fb39fd07e50a21e59996abad24de0cb24e853b5b0822b05a1eac511654e8b⟩
def b257:Cert (0x400000001200100400000000000000000000000,0x40444140420040000000000000000000000000):=⟨k 9 8 15 0xbcf9f448914a1683c4be4b9e2528280fc48717986429182cd49f6a1e8c2eeb42678307f300112ae7048b44a059757b05b6bb0cdd70ca5381545cd52ec8014fcb89b57f26257a7eeb11bd5f75904c2a06ccfcd5fe0024cc1966cc42d06c941c971d4e10adc6c0ae132d48f0a20e11ad0ba2ccb2db1360f545cf0e0b606e46826d2cfac81f9619826b10fade96d8aa1f2a5743639c0d0765d5621d96a57e3780d70c5f42122c074901fc51b15f414d969160a35f9196d942227674595371b6359885be59894eaa8a26a5eec0cb33ab89be5dd339bcb6099cdbaecc39b24e09e590d41997ebea9cdf6d13b371b75e899825b8d71b75b0e233d5b9c9321a877dbd5eabb342c9990d6cdd3ddb55e9663⟩
def b258:Cert (0x5200100400000000000000000000000,0x440444040420040000000000000000000000000):=⟨k 9 8 15 0x19bf976696e3499f9ec9127443b5a8b3e78d01217a3713053c4e26294426d808af92e78a22d0633466a1133b1ba5966bb689d22e5131dae3ebc1cb887d1a877669614c76937d2763d31db245c43c1331b0d5ae8dd156bf04a5730552c1499c9e090aec95a7042a1c016dda27d75ccc6336b907ebc9824ed46a4f96290a452e3e9d9fa529933a2d15125ccf6a502982b778aed4102d142b42df3f78d57319bede593f82945a0ccb19a8c4ce97442cf53a4e9ee7a2828a7e9d282b2826c37f214cb9e350f45fa9722b2ca9fd50599675b8df3e8a2b80d3a6e74a75a5824e933d789314bd7fa38d52e8b32dc6cb099953⟩
def b259:Cert (0x1200100400000000000000000000000,0x440444044420040000000000000000000000000):=⟨k 9 8 14 0x5a6c0664f9034c0692a05a70e02e6034490b5068599689c125f5e96cfd4c5325e4ddc69626bb499663ada644487526ce0ca9d296505ac9704e95e9ae506268bfcbb3cf7ca9093fcfde83826c992a56e5aefcf53a576f2c4a6968cf2d568b7a665c264eca3ee9252414ae7abb4a13b314d1e65bd3c4cf2286504ca9866a995f58f9323278ae7323e5ceb4d4bce33c75a0731a3b3b9bd54a83f532e8998eb980d64d17e9f2c1d0df115b5e988307d64bc899b5c10ca869920ca98a4cfa1b434cb4a2c94d4ae6426635bd3254104cc6d92a06da270991882675c73⟩
def b260:Cert (0x400001000200100640000000000000000000000,0x40041420040000000000000000000000000):=⟨k 9 6 13 0x19a136bb99390178c1585bd526402e14afcb7dae44cc66d882c190d82b0e056c2f341d5864c8210a1990d73a53d503f010dc094e8b⟩
def b261:Cert (0x1400001000200100440000000000000000000000,0x40041420040200000000000000000000000):=⟨k 9 6 10 0x7e54b4896e832fd60aa7e2178d971bf3654da65b916706758e64f4a2126d06683f4a50e916c32e9831cbab⟩
def b262:Cert (0x400001000200100440000000000000000000000,0x1000040041420040200000000000000000000000):=⟨k 9 8 15 0x65c2aa526d066f9d3e7366789963b509cb453260d552acf420cd8dc10c327c7e5735562ebb5893c5e76ac5c39ea5526433d803e6f37aa8ac2a60bae7d63dbf1aa7f8d867e499c1e28415a6529865c7569b43214f90a4ab276304e04a755970b33490b554aeaae7f982edf6f97c833b238fcc16092675253059753dc0237cd73c0df33a5e3a50175430297681ee117463cd7681e1cd0935f8e331daa8125384a62afdd2909ee78a78979675c6fc5e6c973cb80b67b996935587c1dda2b9ef3706192e649b4da15cceb864fc6994cd13250aea7c85515f38225ae30671b58b9f1f82365a7c7e12a53421299375abcfc64b76fd0947c4dafcd0b31a01f95cd6b⟩
def b263:Cert (0x400001000200110400000000000000000000000,0x40041420040040000000000000000000000):=⟨k 9 8 14 0x1562e8abcd56f9736381a62ac436e535c75674356cf1060d1d8d5ced83dc6b8eb344c54cfa05c2014e1651afa9d80cfeb874ab28158ec0da75b2426b13826ccd96bb1e9c34df86b8c268168bccd1739a2dce693fae4f01262665b645449d9973d4f0ebd96a0cf21c7075d0fc609ea0a2c99205a609d226416e34eae924b1824980545a2c172e65b6cf56759c3128993afd355fa68b6cc93a274b07b82cf80d4a6b321b054524cb6c336cf3257cb66693b30674b74a5ba516b3afef9413066edea3672609d56d94124c4603⟩
def b264:Cert (0x440001000200100400000000000000000000000,0x40041420050040000000000000000000000):=⟨k 9 8 16 0x14fda249e0b789e3955bfa3cb3e5ace57caf3f71ba925d8dabc8574f88f4ec6f12afaca092c06dd3a9dbedc7d9e3d5e3b5a0a1eed53c853f4dbf9603776c9755d2bb7365b77d9d16593655795d365aaea42fd6ab89d73f54a79fa3499fab72e3750a8e34829133add824d9d4f64f41b3305c0f80de2614a9f94d01aa7c17454304b72c5100db2d06d1366675da6b7f47da69ffe525e2dd665b75957a8a88cce9fb4505ebe5659d665d6f7f875ec1a596ed461b24ab34bbae7cb569da750ba7ef9ec9f2b18e50b71a64b4eeb6d9a2f26d2ee5a64b4eaf629f3d6981ad3196b3f1b27dd09814dcb⟩
def b265:Cert (0x400001000200100400000440000000000000000,0x40040041420050040000000000000000000000):=⟨k 9 8 16 0x26bd35343723219bdcc192a0667b913c89400efc1a62b8eb24c4180978bb4c65f8e58b3a522433ab4ade6be4899244b02d9319c1a6d11a30c9f962a0435976db6c683344f86413925a49b96d32f5205fcadd9360997372e895267aa7cf028600c19f2b301b950c8eb52f5239e271e2edfa00b1e74a4b4019d2d0666d74acc41d2b30186cc26aed76665a290d718d2ca1875fb34bf4997a68b064952c168573451a1a432808eab⟩
def b266:Cert (0x400001000200101400000400000000000000000,0x40040041420050040000040000000000000000):=⟨k 9 5 8 0x2a694862901be5c7e78ae640b1e6a903d1690d52e352c868281f0cf4b⟩
def b267:Cert (0x400001000200100400040400000000000000000,0x40040041420051040000040000000000000000):=⟨k 9 6 12 0x5b5c1e46b728cf3d99a467969b2df32ceb906b671c60cd53e78ad562354f9189f459aaf22cde6d2cc7cd52d5d73⟩
def b268:Cert (0x400001000200100400000400000000000000000,0x40040041420051040040040000000000000000):=⟨k 9 8 15 0x2a40868ca67f45ae77c2da0912fa869ad6bb5581c760f61ae3cf9235fcf29ba5d50d78d7312cdcb8643921871d8f9362955573aedd65d81c1ae434d8a559aaeb9887a6e329afdfa9950f24d2deac69d716b84e9f835c7990d4ac4d0d5af9809d20a66cf1259989d59d14d7e6e35dba459aaae6592ccf32c966cb2fcc69aedaa118d76cc537dd68e04ecb43237db3d2e598f24a35b89e634cf3a7d5217b5e271267b14bf0c68d10ef9a4dea4a1af4b917f487cca0acc32341cd9529d98d3a5a1442f488edbb8d5237b8ae6d5c6d09ae3d4b9c8728175cf36d777c8a76b3ab6634feb⟩
def b269:Cert (0x400001000200100400000001000000000000000,0x40040041420050040000400000000000000000):=⟨k 9 8 17 0x2d432b4fd294d02ed921175f2818336ce832999856a9924a2a648e4fcdf6c92506fca6134425129f80209cae02cc990a4e6e4737ce3412cd9ea9cd4a7b5bed924aeaf935dec8343db5c89bd4e34a0e78fd64abbf801bb30c8502a2f8c4b7204d152e694d07e590debfd86c4202a5e43542b767596605e83d2c542a4fdbd326cc56099815d5d0d03b8d23e56984dae2d74b44e5ac06053aa7134d884db68533286ad02925ea8968352d32bb494d9bb16f840b1a6e36d8b7b8d269b1d9597187346640bf18f32c967d86cb1dd2973f9a0dd21174eb3d5e5b8d29bd5e56fb44f2454fcd0df2d994595d674b1aeab⟩
def b270:Cert (0x1000000400001000200100400000000004000000000000,0x40040041420050040000401000000000000000):=⟨k 9 7 13 0x2ed03c669987176816f940947638c55f88cac89f0c31da10e6a53a1aecd6b4da9b5dbad7a5b2418649b5069b426eb129f97a4431515daed8bb6552b0e3802f184d10fc018562ad9f1e203ac89d29ea80767aa00146b427558a8d34bdb2c806fb0c8576b7620f18f3⟩
def b271:Cert (0x400001000200100400000000004000000000000,0x1000000040040041420050040000401000000000000000):=⟨k 9 8 14 0x2ad3e40d4eec4a61f349aad04a51f3b2c571964c5e996cdc689e29e54a79609d20a6fcdd68d3950bd492b05ba385fbed3b0296932dc6eb748091e551f354d5050cb02fc79b6cb1b21f34db24f3887e60301a4149eb8d7aeebd139d329215e429b0cd0839d0d3e6eb7c90c1ae21083b92469f89ced9a2da4873a4903e765aed762a4cb3a24bb089e2a11d9a5e2fdc48c6e312b0e01380ac86bf745d065bb0869d63cdb3993ad4bf1924ca542bd224a97e704967cf80ce154a9642cb74f908c0791b⟩
def b272:Cert (0x400001000200100400000000000010000000000,0x40040041420050040000401004000000000000):=⟨k 9 8 14 0x31ae72698acaed98d1ede2f4d5684da67b5aad4e072cb3cb174e072d9f25f8b5eabb6b8819990d974b4da0ddc94bac89eab858b9f02b01c4d41a4bb4080ec44572c2b4c977c3d73a8a8234aabcccac3e5c3019a962aec40fc1e7e3c1b649df167ba7299ced1db6cd057189d0dda3e74a8c70fc5dae3998176b975c227bb56fd2c55cb073188159288ae5568ae055f9b1079f8c55f8250c762ed5adc6adfa5b8d3e10cc6a2f8c2bac89cc6d73aac077db⟩
def b273:Cert (0x400001000200100400000000000000000000000,0x40040041420050040000401004010000000000):=⟨k 9 7 12 0x1b255d196a041cdf8536b86ddc6873a1a27a33a1a347e6b5a6d4dacddc6dd3825af4bd48d0f8fddb35cd20e76a35a485be4a9d0dd236755d0d1a190ed7275544e5637cf54d8c69099433066a582d7618d2a68c4231afccb6d5f4494d2e7c6243f5db03990cc6870c680d33f598dcc966d26bf2aa79f8c2b⟩
def b274:Cert (0x40001000200104400000000000000000000000,0x400040041420040000000000000000000000000):=⟨k 9 8 15 0x161d5ae5942c1814dccf0f8635f9fd57309a0729a4322c26a101fd6c3250b218e7ceb4a20639679d2ed5e372033e071f9f55cfe98642a8bcf01bdcd55195ddb982d70820ca696db0032dae590d2ee365b4d9440de4ace0a536c10c26c1e4ab9b7309a0016c0ae640172f4b2dae7caf842019e46ba110c99f53955a024755ea33341bd401a179350889e660f377a7f9a26a218d3071344ccc29c648112aad5ab0efb9019f3eab9e57aa49d25a59b90fc0a7d973857f14598d24c63429867cf1a22f1ad331bf55cccb⟩
def b275:Cert (0x40001000200500400000000000000000000000,0x400040041420044000000000000000000000000):=⟨k 9 7 13 0x54f9e035f9fb3136700c9f300d8f922f4039f4da69f30c80c32e79961b7cf31a6cf1f6700cb59af325a348e2ed72f1267b705bd596441f77e1b3a532edb659461b75281accc990daaf3c99997e7ecec9f700fc81cae925e2c5dbc3366635f8e799684cb6f94724bda8929e04211c92c3264860916df201aa4f983325aa952c8010c6a5f1ce0683⟩
def b276:Cert (0x44001000200100400000000000000000000000,0x400040041420444000000000000000000000000):=⟨k 9 7 13 0x22588428377249b34b9aac88c9371ffa377ee12dd2c12c9b39ac06bd7a9c23d67998003519626846d6743cd369d1089a239a4a69b5bba6dabdc029ab48389630cec310c069b1ce34e5b0c5a743e5a94b1a250cf2ea766b796d5ea9d71b19a146ca26ccd060bd7c490fe90bd2a7af4626090e09aa603372075b9213⟩
def b277:Cert (0x40001000200100440000000000000000000000,0x404040041420444000000000000000000000000):=⟨k 9 7 14 0x22f572409c000af12212bd5b3d92108d660966fcdc5203c492429b978921a2598008391956447acc56090acbc5b6cc9e653690d33cccc6f8ed5c013f7d014c79fac1137ca9a0520234a60aca14ec080542d09eab6429867a99bd299765d81083⟩
def b278:Cert (0x40001000200100400400000000000000000000,0x404040041420444040000000000000000000000):=⟨k 9 7 11 0x9397cd1ed9a32c40ed83c81da1472ce69b735aa5eb33278b7ca41374cad06995cd364a6db7826234a639d3207467cf5116117852ed6b6b1e7691a52645976295b3035a74a2341f660ba6529c8cb29a759f3101a13⟩
def b279:Cert (0x40040001000200100400000000000000000000000,0x404040041420444040400000000000000000000):=⟨k 9 8 13 0x6ca37110b44e34b25e6d99ab3d09b2231a253ac81df887881a21329bb5643cd76ed005a12d33f69f9eb6df01c9006d88641311e4d119465f14a60afc42685e4d41ba58a4464434ed99cd22f5f211ee678c41af64bcca6d919389a6427c50b1a1cdb2d298f0399ade51a3f0182664599a1065acd79d97712e4033e1962656db2cb64468cd6664db3134c8478cd694e5443f73e0f34481d5441f3ccbf332427e3⟩
def b280:Cert (0x40001000200100400000000000000000000000,0x40404040041420444040400000000000000000000):=⟨k 9 8 13 0xc68e835cb7ef99a07cc86d86a0e4759241c2da70b6990788472edb525025315e704ce6eb32232d53898225674fc41a81284571d4211586c0649f222b1b0029d8daa4a4160348969d9511966b4b6a5fac5e76366ac193f51e789b0b4426e5b2614a37364d17f982e15a743fa6e93a4ae3c34a574182d4a1d52528894188b0d90dd2212ba0d4a52550771dc2dd86c06037b8a7e916d1a20c985366b49afc0023a1c360ef95b8df532a1221daa562e373489caf0b6ccf46dd644f8c1d6480a7495e78a2c168f242f2cb451ee644a4160b68816dd6c4665873⟩
def b281:Cert (0x401000200100440000000000000000000000,0x440040041420040000000000000000000000000):=⟨k 9 7 14 0x3747cc30198e5083ca2d269d20ea1a7da39ea667457cec773433d43561bfcb668ba2619ea1cf525399a4d5ac49f9ea1ac19d874b8236ca5ff91afab32fcc29b8cf2a5bb7b957eed667e494c7905a6d02ea4da9464c94ea033106aa3cecb39ae116bf35da84d0573⟩
def b282:Cert (0x401000200500400000000000000000000000,0x440040041420040040000000000000000000000):=⟨k 9 5 8 0xc6873cfd2525da85d36e9e9b7aaabf276643506d5b67b27c83e530ca133202cc41c73⟩
def b283:Cert (0x401000200104400000000000000000000000,0x440040041420440040000000000000000000000):=⟨k 9 7 10 0x7e4b9f35e945d8e491ebc5a72a895a6695e7d353938c2980db3ad1957bfd1a578031ca52517b96406d5b8c198282d0ee594200dab49ad593406bcd0b75a4520b24459c15dbda5e7f44a445925b83227a6d58d3⟩
def b284:Cert (0x401000200100400400000000000000000000,0x440040041420444040000000000000000000000):=⟨k 9 5 8 0x92cc43b67cf4a63c81a2bb58adb387eb8e6abd5f5a9019174987eb7cd9723⟩
def b285:Cert (0x4401000200100400000000000000000000000,0x440040041420444040400000000000000000000):=⟨k 9 7 12 0x5edce1e5599131715a49675c7bcec979b285292f076c733e6291e3841a3c7cb8f79d948d13208b2b3ebb5120225a95c8709373b8d36ae922abcc564765f5f3598f46ac3980d939122729fcd666979166c5f006b8f29af31521aa435b12ace469922cc9fcd25f6697134cbcb89a14ccd06997073458e20bcb4a603⟩
def b286:Cert (0x401000200100400000000000000000000000,0x444040041420444040400000000000000000000):=⟨k 9 8 13 0x16db1041405d2aa42c96d968b275e1a469fe6ca4f88d179a577345529f563b57bed6ab5a8a6885e6fcf1b25e1100c96bf24005da00f849ba4af1769938c298a72b92d7e64b76b1a749eae2e2305be495c1509a179cf12346bca6e0d6a1ac7802ca478c4d1a764bcd59bd389b61db232df8756dd135db6ca5ed91aceb12bde43f3b9a2ab41a4133e35669faecaeb769b6ed48565f4c56c2d0454db635113f0699a50b25a3cb2de9ee506a5246991ac208b01873⟩
def b287:Cert (0x5000200104400000000000000000000000,0x440440041420040000000000000000000000000):=⟨k 9 6 13 0x1a134b9dc0bc859741bf963cb1c2d2e40064d7eb5c2a4001a0cf0669f48f389a14f2c99eada5c64abdd69d70cba1b25e869963986587c86f53f3833d5150660ad3abdc61a6f4f4b⟩
def b288:Cert (0x5000210100400000000000000000000000,0x440440041420044000000000000000000000000):=⟨k 9 6 10 0xb9b4cfa51132b425b75bf3d3096fd1f1f95cccb823246f4cad06903c4857b3823d3bae92d33cebc7735e9833⟩
def b289:Cert (0x5000200300400000000000000000000000,0x440440041430044000000000000000000000000):=⟨k 9 5 8 0xf4d8f5b283e0e69269b346fd2064cc11cc33d9e973b7ced342bb8c72b40505a6db2ccb⟩
def b290:Cert (0x5000200100400020000000000000000000,0x440440041430244000000000000000000000000):=⟨k 9 7 13 0x9a655cc4c10a924ae16419ea832fb651b6cfd355c0d2c9e9b90179759a7cd1978ec8198edf15cd79a6419030e736c9c4119789b206190a5f924f4b85a64bb4298a8d64cc09b2d14d9d0ac9c9d31560f1a026099a038a8130672364c73⟩
def b291:Cert (0x5000200100400000000000000000000000,0x440440041430244000020000000000000000000):=⟨k 9 8 14 0x1768ed32e169962559fd372064cf3e5736c9d057925a52fa27040265b436d10e4b9ad3c614b8e8d32db0cb2de98d74b9035698a8170a6436e37d2cee01984d42f7235f41971e2a51f009d7395263d71a794c26d7068fb6c6137ab84dfe735d0d803966fe40cf0613668335cf01960a50d697acc540833e5c7029b3f4d9334f4f12e4db35cc96d34c0db02b9830cbcb6c8a9176670c09a65259ed81f640416a5e8dee4d19057a37e80c21ae208cb91c732984dd1b24067b2e963f9acc83dd306fb4180b33f64d74357bc853fd6bbc7332f59d53⟩
def b292:Cert (0x4000001000200104400000000000000000000000,0x440444041420040000000000000000000000000):=⟨k 9 6 10 0x9540035696113e40cd0806c9648d364a176087635b80350b01a4554b4c068f01bd8f070f709839aa426f9421319b9e70f55f532e6395e1102af08969ded2cc47f8ccb⟩
def b293:Cert (0x4004001000200100400000000000000000000000,0x440444041420044000000000000000000000000):=⟨k 9 8 13 0x625b707590a5a20fd324d941f2d81fa411e76941b4d4277db52f53946ca0ee6a530e64a482398cdc10100f3b4d8374fe54e13f739691eb3fca1d4e41fe6a7b2589396dd34065d2eea7a87847983faf496eefb72967dba54ed663cc1f53b6ecfe4a3d3896b5b9a6d0cc30cf137c4a9dd4f75b8f129d4c469b6e95387b8cda9c834a197e5e257864c392d13cae3c4a128f1293596dac897210866c0d09d7750beed0a5a69aee6da6a2683f1a24448970c8e1865b33⟩
def b294:Cert (0x4000001000200100400000000000000000000000,0x444444041420044000000000000000000000000):=⟨k 9 7 12 0x66d91731699296198204b834d6983f4a574c8f3266191a7034426536c8b8d95a6830ce1d890a5f43bae87349b6c87c74cd14685283026230daa790dba170a96304c7088cb96d425e6894a64cc669149402e20e556905653583ac4a0f0668cda9db1364d24a990e1f3ea8b9a2578b4a1b4d2da34bcfcfaa0188c524342bb8e0b15ee945a665b93⟩
def b295:Cert (0x4001000200104400000000000000000000000,0x4440444041420040000000000000000000000000):=⟨k 9 8 14 0x43346b501160732f521d70965619f67c18d28d8aa5002181798cd4181ab0ad06e04134652319a5356983159ac5429066445b3395ac8d7c18f3650019ae76371265e3225a554ef0753d66e890a68314d85a0d0548771d22018a8d04ab9b7354f8715c32fcb448e7a968ccc54cb7cc30b996da4ad1b71a783956bc7361c48e36d8704580d368d7704314b801f4bdd36b575cf4b⟩
def b296:Cert (0x4001000200300400000000000000000000000,0x4440444041420044000000000000000000000000):=⟨k 9 7 10 0x22c300681083e707b9a59666a90234fd38ccb54c1e8a34f06535c50cd98adab3392b581b66198a85683e49f392e2cbfa155ee34de7594a6b704812081c32b3874025f8eb2e0099d6534c6946bed98df051ad371c1545f1b57f90ae6e04f6b⟩
def b297:Cert (0x4001000210100400000000000000000000000,0x4440444041420244000000000000000000000000):=⟨k 9 7 11 0x1037d843448d9c021a0443ee40895b4da1ae3367b9a1bf58a8131af29d654fa1a2921d2ec66a1e0797f4cf3c117c7f5435affaf0359f3bda0404beda5de8dea697a3599eb34ccd1cd9fdc0da689665d8d44c0c495204ceb⟩
def b298:Cert (0x4001000a00100400000000000000000000000,0x4440444041430244000000000000000000000000):=⟨k 9 6 9 0x1ada9ea0e121a24cb6ca1f9699e23c11cc545907f64df5934a1615cb428e3418e45285e0d999ede5b538476348e2badea765c661920fcb⟩
def b299:Cert (0x4003000200100400000000000000000000000,0x4440444041c30244000000000000000000000000):=⟨k 9 8 15 0x66f51b0b6dbfc56869b4866415a6d22fe6ff754f00a25a2f69ba5dacfe6ff75cd2ea2753bd9d8d0a128045dcc1befd4f697614c94cb52cb6e044a966c2da15c731ca321ba953ff07f0c8b6855776066c1ce0f5996dea0a3650d866dced5b90dc2bd9f2d3660b5b5da0614f4bb8ee5388cb82b953be99cdd3ecbbace977cdfe724ec6d8da5c15c31b9d976a7053a9e997e5daf552fed7a9c69b5b9aa6186cda6dc7cd344d0b95d512051c68415b33⟩
def b300:Cert (0x4001000200100400020000000000000000000,0x4440446041c30244000000000000000000000000):=⟨k 9 8 14 0x72df203e27ccb22286cd083e659f201b4daeff4cd990df672a35e2048e6d64abdc948b021d7f359969dfa696658a61bd4f40b95b99e6b9f5767dc1a6d5a0a0248366334d94bbacd9ea7b83ace962136997e592e975e6c25f67b5434cb6669b52acba65d59a4d9b4d12861d7b4a5db6d728cae564299bf958c96c724110264ebc01b2813a9a04ae7a5b4d83d0aa6d73c19a7af69b05d4dae665e53⟩
def b301:Cert (0x4001000200100400000000000000000000000,0x4440446041c30244000020000000000000000000):=⟨k 9 7 13 0x15981594db03b4d92c73acb77100932e977599bdb96093832532d99cae0aced08fcba50582d18036b9827cab3230522ec669f3d488a398339b046971d70cbca765d25de230067c83f2e01cb8dee8c0186428f98e70ff4cd990df672a7370675fcd66696032eb2e71a23006d7321be4435b9d12c7895a02a5e400ab9b8dc8d3d2cb6a289573c1d66bb8281378e332f29af3⟩
def b302:Cert (0x1004200100400000000000000000000000,0x4444444041420040000000000000000000000000):=⟨k 9 8 13 0x7cbb3d974c4fb72e68a44dde07a3752ecae6434838325964cdf6c0d658daeebcc55af155e75dd09d98f34ba4fb719b74aedd2749b949f66f4cb308f3d9d13119259bd2486b7341350384eb26bb32e77407cfa5c2324d64eadb76dd5e649d663ca1bf5e8883f4d71d9e9614d93a571a6bf3ac1e08e930734c708906692276794aed8cd83c0d528e1331cb7312bcf58eca1a831e697f4cd6d72a6911331149d2e17e173a2724c7691dc680e80edea7534cbc0dea692f3d63b2b9ea606af31e08ca9da693447da141ab6d88fd6db3d2880a3788c96c70b36dbbad447a2ad9004c29b8e169971e2520ba9a94b4885e6ec5a7d900e198a5a36db696bdf927c8e75cccb⟩
def b303:Cert (0x400000001000200100400000000000000000000000,0x4444444045420040000000000000000000000000):=⟨k 9 7 12 0x49d532c45cdda3ac76f3af1dd6ed2654ccb32449b64490a78ccbfa63b7d3a454ca256592a650d9ea926b232cb2841aca68d6d6f4d96817d053d46b02609942d324db072e26d32d998136cb668b6ceedc2c14f8903922970a10ca4f7c81194375ef24ed367d264935ef03d2e97b254e221781c90b69510629020a010cb8e7e9804b64996dea8619755d73⟩
def b304:Cert (0x1000200100400000000000000000000000,0x404444444045420040000000000000000000000000):=⟨k 9 8 15 0x727c167678ecdc6a11c6a13cb2154a451b049519452501f6995b6f132927e5a6d923324a06960aa5a28df278a4d98711548d8e3aad798a7a97bbed800873426fb6079f4ba592e9556ecdab21afdd3bf83e58dca27193a4656db5e6bb509813b9a3b6b87cd93a459f6695d0d6ee9983e0e869331ce966ce86a1106933d21afd569a7b1a95fa8d7636451e49d90e331b05ad0298646acb14af7d49f3ae6658a469b5c73⟩
def b305:Cert (0x10000004200100440000000000000000000000,0x41041420040000000000000000000000000):=⟨k 9 7 11 0xb99651e39ea82d68b9c5798a4084e64f1222598f1e98a7f6cfe2e63179824c99adc4e33f5113fb35aa45ce598e4d295b9c66855176a1485a0c7814df6be60b425a625684cd46ad764c16c946216e5d3f6bfe15ed408290b41e53⟩
def b306:Cert (0x4200100440000000000000000000000,0x10041041420040000000000000000000000000):=⟨k 9 8 13 0x3449d5c8806d17a507c4c06933d28342df3a7f9e24a24014d925c4135827ab52bc4a133125122429448a0bc30a42fd202cb41c93b5b355df0521618b994cc691cb814f2b1da898266b419aad8a7526873d42e614ceb51b347c31b64435db379166db23e65cd895df31b5dfda18d96e4385b442e769bf9a3513789da6a4cada6d76f133e6a340e401d663340a59a173444f4c769f723be4fbc11e998d3a2e614c470b4442d11d4ed3af4116535d649865d78c9ca72cada8342cf3c346a65895e235e32dfab25ac4d0358f566b78fd47cd0614dcb⟩
def b307:Cert (0x4200101400000000000000000000000,0x41041420040040000000000000000000000):=⟨k 9 8 16 0x5288348f24f125250609262cd41cd673666193620c503dc09257962a249544814baafc993141c8eb9e334a4094ac1689cd98241205a57041973852f6bdd32452ea8798a5ee239b139da9434635ab2db3b7cbd291b0daac78e5ea714a7a1152883ec81e941ad550e94a662589c8d45f241a50c87cd2b21c2d2cda7d73d4ca982d2dbc7c8c47b3789d262b89a09066e59535c327aa42c07498e172926b54b018cd53f8250fb90ceb⟩
def b308:Cert (0x1000004200100400040000000000000000000,0x41041420041040000000000000000000000):=⟨k 9 8 15 0x12b65c18b9ae623d2a97657306553268b7209a0b4e9acdda623b4d84dae08e26e9e1ad5f26d93b1966aa0b14ad4b0869550f0467cd46d1e5c82115c918d7240e6f13e665e66cf2b75bb0cb98ae0cc968f39bcb1160fbe2d623a182479554928eaf3d9a7cc96ef3a4bb1ab5acc6b8d451e79cd5204bce9253f86357ccc968d7ea17cb358ec127158cd266912dc4c4b62bcac736739abdcc8ec96133f576f2ccaec6e9714d9429784b646658a5ab99178e9020be5988d0b⟩
def b309:Cert (0x4200100400040000000000000000000,0x1041041420041040000000000000000000000):=⟨k 9 8 14 0x30d1e45701a5cd2bc933f4cd724ec3b145b62a6b9230d42dcbb0ec90e9e27f3a7bf7fef0405a3cf6644c18a6ed81a5d50f00b89a334e86ce9274962d207e58e566f97a52c1e58d86dad3a66b5799a4c98294c6b1196454b8dcaaf13a5c934974350816ad3d24b06a8b2c893e5a04342332dd2b932cd699173a533f333592635a3932da9b666ac36b4f13b15ce9947524b1ba694b84c32e0b31b15cead31250457a1f10c819dad329aae60b49ba019be7972489971d8a20c19b24b92480cb64a064dd2299939685e53⟩
def b310:Cert (0x4200100400001000000000000000000,0x41041420041040040000000000000000000):=⟨k 9 8 17 0x59750fdc8629e91d3d46f23c4d4397334891c6f9682b9e56ca5cae493a1a5c9ac96b17c1bbc22cacb20f6b4db45e50c736770432e4d1d6ca5920bcc88b6c8c72a4b34d9e2af22bae20c96c5411d6ca15c049acd43b2c8466e34e8a5d16659ad6a6cdb17982428cf9ada7434cf1ccd72371b6de29b9663732143e453ccd7279fa9b7ea8af4324c5783559bcf5f5b4dd707b6c9123951453a1a4179fad724665953⟩
def b311:Cert (0x4200100400000000000000000000000,0x41041420041040041000000000000000000):=⟨k 9 7 12 0x6a78e3c3efa91e457899ee7c8aa0bcf122932cb6d8103ce674976173212304931b9952adc39b95b2ade3423150e45353d66f9acb8f173c12ed8ad6bc46b96743629769f07b7890a452ed6a6f4ef2fded99d3450cbf2296b5dbd494e3651ad79aedd0bc4aa1afc71d0d91acdc6381a8add9aa9b1d83cdab⟩
def b312:Cert (0x4100200100440000000000000000000000,0x41045420040000000000000000000000000):=⟨k 9 6 7 0x2e6c5356caeb9bf106766d35d59665e239b1ae60bb286689338c298e4d84b538e3f0e9b2f6b⟩
def b313:Cert (0x100200100440000000000000000000000,0x45045420040000000000000000000000000):=⟨k 9 8 15 0x7a447a5008826640b2b71999dadda0a173f4917e90ae84f56c8bbcd70b9e0a8ac93bbe6cf82a2fac76a1e6a99fa509996899ada4da14cbb9032c0d4c4208eeb1da238bcad9382383a5830a64b0b8df301058c969b88f6bd51045a64452d1fc971c1053acc13efa6752cb32ce98e4cbc33817755a23c4b96dbd36da6b2220dea946d52cdb1354f9b29f794e508b6a74ced3d4f54399735f5b2870ca6889098332583ec22d83ec37eb61a99ad11b6419a66ebe67cd08bafd361c03329c6d6566171c7b5fa7024dea7c47cf270735b2d4e1f326d76ee8cbb2f2b⟩
def b314:Cert (0x100200101400000000000000000000000,0x41045420040040000000000000000000000):=⟨k 9 7 13 0xd9ca4b1029e51d29ae3398f331b4cfa2182907fea2f549f3659a329e6bcecbabdfce0ca63968bb5c7b92803252fb6a2dce64301a078933152e0cbb4b9663406d99efb4435e674d269f2280f80caaa76990863c59a0c0e2f3cad66f8e4a736c877faf5418749e6d93a656f9abd4a99acd067e69990eeb25a63538198af39b640f4a567691195872e190730cf0f1c73⟩
def b315:Cert (0x1000100200100400040000000000000000000,0x41045420041040000000000000000000000):=⟨k 9 6 11 0x1c9a619ee4ecd1a47da7578448c6ee89b1f29160fa9833c1bf54c8bfb27cf6b66dd6aaf3a1fa8a6c67c9db6c8ae088b3a6637689781d1d8a3699c56e362f22f2b⟩
def b316:Cert (0x1000000000100200100400040000000000000000000,0x1041045420041040000000000000000000000):=⟨k 9 6 11 0x44dca74a512a5b973448330c812d609da7ce6826d0c73808bb1f6d7638dcadc986e50e6c674f56b80abae5ce63946505e6440ce2b9dae5db6ebe501a459d3e5749160ce0b⟩
def b317:Cert (0x100200100400040000000000000000000,0x1000001041045420041040000000000000000000000):=⟨k 9 8 17 0x2d6c51f1098d0db241b030e50e8c52a19cda39121319a81491867916064cd10c8450f1427b4fc7899710fb80d28dbcd4e933e1162b0544228735154cf1bcd8997c4223a66b48b2ffaf4d108a1873b5baa45c53b371b4dc8f9a9db149bfeb86e3f0af3ea29cd12d11d0c19caf265b88e09894695eaf353b44769be5a66733ccb0f224badc53066135cbbcecd71ed78a38d3a2f3caf1067331064b35abaf6b⟩
def b318:Cert (0x40000100200100400000040000000000000000,0x41045420041040040000000000000000000):=⟨k 9 8 16 0x1698a22b5a447c420cd4251029cd333049b039f7a7298e3509cd52c00ace02c4fb2c4a6456dcfb284a64170a32dbff54ca2c728c7e3736bacdd675424794e63376bd56b109aada662332d06ceda4a77a608fb34ca26bb509853865698ec8a6eb69944d09c4d16d32d509916736eb3b2dbff484a6196a9e03c9acb9e317a0dac88ccb86c1d79db0465ced11853eca129935b97499a4269d369bed095a5aa91fc75da15a52330cea528afae30ad06a94ca32abb8f86b9c2b29b45c329b4495a969906170414dfae1e1f5743⟩
def b319:Cert (0x100200100400000040000000000000000,0x40041045420041040040000000000000000000):=⟨k 9 8 19 0x293c3c95859f24d64da42a59cd794761a3dd4a97796960c06e9296d7e55e66598d1cc575e7d62bb5d781c4274cb4e8e629af2860ccd6e015e0a5e0da1f54c0aed40aa84ab7857029dc338879b964b609e2645c25322e5138230d2e532eb3971cfd3759d815dcfc466d81141798e5c51d9914ce9aada4a0a1da6d33965c067b5b676bfd209ca4b7a9d13d2808b06693598654126d05e7ca459d38e153⟩
def b320:Cert (0x100200100400001000000000000000000,0x41045420041040040040000000000000000):=⟨k 9 7 16 0x89a7472ada0ce96d0211429b6dd799ad65a0e78a8214db4d977b8f68a62abcc198f762bed3b6db75e6e5c10b3e587205c728e614d334333422b65a29bb4d7909b435e7934e91cca9a4d73cca81e4b834c53e35069ccdc8b3a15e2868c4ca690e99f2971966f0a6d96250a2d56d8c681cef2c5ed2b45cdc8f344e732dd9fa5c98914dbe29962b853e4d0d083936070bb917698e5cd60ceeb⟩
def b321:Cert (0x100200100400000000000000000000000,0x41045420041040041040000000000000000):=⟨k 9 7 14 0x3317e5eac51b77d33765e4f81494af2860cf4695765cafdb61523d2e6573cb3c56ba66534450eebc6394de09de559291af14ecc94b84299e56e35cbe5e50a6e704b91025b43c1ca14f95b98d3548f069699baa64896c1e58959e61990e854dcac1d8dd36dc9699b2d5e50c4674d56ef393157b7abb1320dde4681c624f3edb14caf92e71a50d86e2b5dd6bcef3a660cf6b⟩
def b322:Cert (0x40004010200100400000000000000000000000,0x41145420040000000000000000000000000):=⟨k 9 7 14 0x31ea64ddaecb1c5abdab234a1f14d46abced76cde9da74295981d4f26a12820d7e749421f3c4850cbda6c34c88079d374213fa6bb6c688827d549f6749366f4fc7d9f07c85b43e8079376b06779907c7ca036410c8f9e3b5367d7655ccb221f245e092abf7436cb29e26344680a7e068c9aa88d2660312b5489cb3ac8f35da6c0a4181305ea02c137015aa7901810d9d33⟩
def b323:Cert (0x40002010200100400000000000000000000000,0x45145420040000000000000000000000000):=⟨k 9 7 11 0xa6eff4b9b3e3f49957389d0d827e9667f36bbb30b943619c930c8932c33abeb708e5c4a63359982d9d9b8560ce86d324fd91a0269b52b4fa610c8b942b65aeed3428cbe5a5cec773b4288a59b4daee5c92703⟩
def b324:Cert (0x40010010200100400000000000000000000000,0x47145420040000000000000000000000000):=⟨k 9 6 11 0x143606bf3b1bfcae50b1af4c19d5965eb9724bdd019b5d8d1e7b3050542c16b940199b3b8ef51eb8329807e48329843a159d6e0a94eb9c13⟩
def b325:Cert (0x40000010200100400000000000000000000000,0x57145420040000000000000000000000000):=⟨k 9 8 16 0x276d70768172dba7d73a1b75d959942b903afdaf305360d5a4146bca629038a409db6cc9aaade442ab4c330ceb305da74e0ae3eac14a218b0268ed0190321ad29d0d05afdc5265f8e86fd6d91bdf804e86f801a1381b5c82257f4a57927cb52bc301984d54ad77a741f25ceb974c530caae5984d2e58dbdf86c1e75989b14ed305d08d953bc4996dc21af9aaee6ed49374c0ed7765dca75fb46ca1b04e075341acdcf69ed7e7b47b46beaaafb699e834b9d03da255ce067b6afe14d6253fe6934d895e49434db8d6d5d3b1a84aef03d2e0682f8c14099160a943376bf4dd73674cfcb651bccbaa16be6ab2670b72b41b2c20c368beb1b8cce87668657326b1092cae70306093⟩
def b326:Cert (0x400010200100400000000000000000000000,0x40041145420040000000000000000000000000):=⟨k 9 7 14 0x71a2b4cc1979ce0f38f7e0538da6cb5d9797a60c6af66de5e994d766bccb20dc394c9dbb5fd76b4404d8a10bcc950f112309ae75a44d11917035d8d7af36be4b538d5e64594c074909a1c96e641e48c26871ab7cc9ecc563d72c8330e2f3b2fd3990a73b4cf066088dce083026af34225169d290d81d8ee68e548c9fa5298f20b25bb7f2407d49565813⟩
def b327:Cert (0x4000010200100400000000000000000000000,0x40441145420040000000000000000000000000):=⟨k 9 8 16 0x1b2879552d292c4822dba3cccfdf4c01fd276db632ed373b40f4943890b32588aed92a01eea575bb2da6d37927d0e44bc3ece58436652997bb658e5b0d739b02a48b9ed64374ab75ad8275b4cb36137125e69844a7c4d32d2eb7a6514e4ba4eedd2e282321b1436ffcf63974bede54f96a941e00cd9f532648cb0274af9f60d00e094a65d969b65894761665629c96242ced047db5cbdade9fa5a6b4d7a665d70121b29954f6b840ca9774942530cf6cbd38a63b7819f5c0487a5c96242c99e5cae16487aa84fe6c934da6c5a0553341cedacfd67dcca0983d5fbf54094c32fb204dadd8e5853⟩
def b328:Cert (0x10200100400000000000000000000000,0x44441145420040000000000000000000000000):=⟨k 9 8 13 0xd349b97249012d900493de9dcd0a1a40ec97cc9604de9c937c9b3d823b4b2af7916d9e965ed02c0d0a5739263b5eb8504704f46d727699724ddb15ccad3605ee6da74cb8244dbadd970b7e9b4760136b1db5dec699258a4d9bac3cfc6ecd5a66c34c9c07924b63e48bc116deae15bbb25da434e60993c2beb31b4cc0985361aa4e3479eed4da15a5b0d2e62a19e2c2969d6dc1b2342d8688c06592eec3748465973852d3daeb227dda6c1a327aab49663c02749bae0b7ca59d64b9da8de95a5d96f4dcb⟩
def b329:Cert (0x1000004000200100440000000000000000000000,0x41155420040000000000000000000000000):=⟨k 9 7 11 0x306a1fa9dc8975cecb1799a12fba092d3a4927da9082955f9c17d9520cf5292ad7ed79dae1d48c98edba529665b71619c3eac4d37920314cad2b150ad0624d768272ffaca619456a7accc6b53af1a3a639d53e257a116bf31a3263c2da437ab21a9415a0ec6297e6d7a5fbc0f6624cb55dad7992cb349a3cf869f7da42465aa538c29142929f9a0e8b⟩
def b330:Cert (0x4000200100440000000000000000000000,0x1000041155420040000000000000000000000000):=⟨k 9 8 14 0xd5b25a5728bd6498889b43559801cc10d87ce26856a831ab92779d560045b24a61f311da6f523cd5ae1b3125cd926c3479493e623ea7ebebe3b8ed960cacd9f94f530dc6996af00b09b752cea6ab726af3b674af5e09749cc957bbf249a061b828b2b11ed6597ae74ba7dba5001987262cdb1f5361af5e97fa5037a97588eb36ddd61d2eb59af4e29823429261b3a1a04fc5e60f29e208332914d068598dcbe4959fadd6c93d72b15d61910273c509d365d1636f6bc9b43533e4e09b0d12f448cd3215b84cd2fd686876c32599b3b4d8a568bb60b4ca1232cb2db5cb2aad56bbc121626b9054bb4cad69b6598d1b3ca75b72883136589b676db4ca108ea78d3345e15de0acbebbaccb⟩
def b331:Cert (0x4000201104400000000000000000000000,0x41155420040040000000000000000000000):=⟨k 9 5 8 0x7a9d2528dccbd2ac93329ae096f951795a00cf05af4583⟩
def b332:Cert (0x4000201100400000000000000000000000,0x41155420044040000000000000000000000):=⟨k 9 8 14 0x22d33ed3d4ef23420f92db669c11e2dbac2732ca6560b4782ad3c1a858d3d576c972a0d342fa6acca6f57fa61f26a16964cb4e532bdc85fa5548a007988f12c90ae85d4d868f02be532b94e95526db51a63cc479cfd6d34ba554231a65357bad342566f4c94b3b9c32c989b47b88c123c8e20cb6a15919e3b4cf4054c7699e8029f292c731e556908f69ecd8e19feb24f9658644054fe9d4d1e61f4b268572660ed725a2921e7a549aac46f4fc7d9bcf82e7691a76484200685057a9b070aabd8ed0c8d3d676b75c06e9256b4f064ab5d925ce961be014c3099d29b311d5674e924dea6ea8568311886dba0a20dd28259d175342924cbcc846926d2daa5f520c49833⟩
def b333:Cert (0x4000200101400000000000000000000000,0x41155421040040000000000000000000000):=⟨k 9 7 12 0x26ec1026bd286a37824932a0859b8f8eb979b3e61b445e75eb936cf80b40715c30369979b3669734d772cd8362ba6653ece53d3c1f39db04c29ced9392d110cb24c8a657968598dfaacaf3aefd93a6691e5d7c003305a3cf1ca7b36deea474cccb⟩
def b334:Cert (0x1000000004000200100400040000000000000000000,0x41155421041040000000000000000000000):=⟨k 9 6 12 0x6ad71ad4c96d3e0ce06ca9d3a656d0674351b6409ab4cf9fcd91a17c9169ecdb65316b1a74a92012782aa2b39aedc73d555e09db0582519801999783596a13daebb70ef4f26bd019d310b⟩
def b335:Cert (0x1004000200100400040000000000000000000,0x1000000041155421041040000000000000000000000):=⟨k 9 7 11 0x35418ec71a0c1169b950608f07ccb223cfac7488966ecc4ea0e2b81b15fe9e71c8f0b944ace99db5e94c11e3140674321b97a1158836878fb321d9d33569905f2ed7a608ccb01b0485ecba84566837c6f4065310b⟩
def b336:Cert (0x4000200100400040000000000000000000,0x1000001041155421041040000000000000000000000):=⟨k 9 8 15 0xc4f979b171a0c10d5f53c9b936982371a8249c573b418849208a196dc9bf5429945e4d426d7a074a608ccbd9b6c420310b31ae34788424ce35a9d2419cedf3b50187cf5249f3e16641ad5daf535ed4d06d130650dd3b93a6296bdd9c5714e928407a8d969b41b4ccab4c7cc73a55515ca74879554311c4d100c3e20da2080650c63b543a3b1f845d5ef5425766d5c5724dd32dd09618b28b7588e2885bd3⟩
def b337:Cert (0x4000200100400001000000000000000000,0x41155421041040040000000000000000000):=⟨k 9 8 13 0x1969b2d8ec9e757d53e6e362ba49b7aca978349050e769a5d99a6b9997936287cbae9960ddb27c2db04acce9c2bc4da6dd00f6eb9b65054d1aceb9a6186dd0573b67836998e4c68f6ef2bccc6c73f18e5c0f68af6a3470d58aaf32da152376614ca6bb729aeddc6cf3ea73b6cf455c3e6790a76f15d6687437486de56b87cc6a5553628a184cdd9c11c6dc7ce9144185386b21474e98a35d9d1f6a4245738232eeb⟩
def b338:Cert (0x1000004000200100400000040000000000000000,0x41155421041040041000000000000000000):=⟨k 9 7 13 0xc9765109226bf2c64b4c8747659d326dc99d67957999783cb7c98fd326dea9aed5e6734c9bb2176193875945b1449a1a1bf38272996e352cc6bf2cfa9c1bb352ece1c3043285d9b8c2b149f745b42980cae1971ceb2acc4dba08268a6dd01f3e55bdc013f3e5a6197594161d98f3⟩
def b339:Cert (0x4000200100400000040000000000000000,0x1000041155421041040041000000000000000000):=⟨k 9 7 13 0x1436987dcc6c12d372ad7bf2934c3e704ea6bb68793509b8d4235e834f98a9f1f915d04124c726c3eefc8208f532c1c9d389afc5e68442fd7f87368ff2eb205da7566bb3a9a71083599765d0620d5670451abc5da84e79d4d53c3498c133caf1f9d0c26bd206ab3822170af22b41a821d2e0883500d67cfd6e9fcee5708bced56659ae0165b68bcbc9a9c420d66592f57c9b159f0c9d9953⟩
def b340:Cert (0x4000200100400000000000000000000000,0x41155421041040041040000000000000000):=⟨k 9 7 12 0x18db4a10d313f4d59f2cb1a88108bcae775d066e91efa0dbadbb351a841e677c4ab3bc8d1d9bd37cd6d106cdebc235e42b3aca0ae7797676cf1ada841083446737a769ea4f10839dc50b49db33a76b43afbca106b41afccf95cc526c4195ed4f983381b6c9e64d2a613649a1028eceeb⟩
def b341:Cert (0x4010000201100400000000000000000000000,0x45155420040000000000000000000000000):=⟨k 9 6 12 0x3a6dbb49ea54ec83f2469a3ca66b9f2a9d9580da6ae42bd245b1cdc79bd30cad2930cecff94024c870376b8123865c23c1c9b354c307ba0a2e112743⟩
def b342:Cert (0x10000201100400000000000000000000000,0x4045155420040000000000000000000000000):=⟨k 9 8 14 0x2da23295e5a2fe68d257d65561cc52c347945b0d367eb637a629abe8ac3d7451e55fd4e192604ff37401ab404a2cb6d574cc1a3c903804a612995d7a48579661e065b505812493f4952ab6ce1e8bda65b5058a2baf943804fcd338271cc66c9409230d2a0529705e5b639f2c1c79d8dbafe5e0ea6c1d531dee87974e531c92ec63350a090073259b301a342da340e65b468acc5409ab993c7bb45569d2e1ab6633592dc92c95b9ace05867a74b578990cf219af4cb924d959629a6df26e76b7cc08594cca6f85bf5499eac33a1d5674fd7f34cedb0402674f5a9d80e54484361b672e73b476813f2c1838b6df7f28f81b4e08f4f2b⟩
def b343:Cert (0x10000200101400000000000000000000000,0x45155421040000000000000000000000000):=⟨k 9 6 11 0x12c977a2732ab3d5ed3356b9c0034d98532cf1345a7dc9379fa5eb75997a920e12bd5629f4c0ef27c41c304f26a724865c73⟩
def b344:Cert (0x10000200100440000000000000000000000,0x45155421041000000000000000000000000):=⟨k 9 8 15 0x28683388836eb94d7794c73065a6c19243d7789a49b0a6c34c894b4dc40a3d784c924c3295d01932b3c991398215f2fa6429ce399f389a0c7af03472258289eb833ba427c962480a5d217ea50d7a639bf50675139248e1f332c946f95caba019b08b41a4df61a944e6d9da793648842ca57423d38275996211280a7c6ced3acd2eebb64a6dd05a6c19c2dd2f59424929969bacd83eefc327a674e86bf25609fafb314a6dae65c3660342928d9210bf50cbbad0b⟩
def b345:Cert (0x10000200100400040000000000000000000,0x45155421041040000000000000000000000):=⟨k 9 8 12 0x1c9b0fed1f3c4fd904349979656529833e532048b3a613649048065e7d28934b2ce9468a485e5a7788d5d575ce26a0425a740699740122ce9d65e94c0678974f9fa4d5d732a6d9b675249b5ff21b6d9fe5a959b67b4f06c137a70b76ba8d96251e9e735db6de49941cc18c9daf57c919e0b7d9a28d50abe48d9a08221305afceaf67e50fabe098a506f966cd01a6dbe84abe4adba1c91459975ceeb⟩
def b346:Cert (0x10000200100400000000000000000000000,0x45155421041040040000000000000000000):=⟨k 9 7 12 0x216e9577fca5f05fd4cb1a8e6837963983096d7314c13936c7a21675f9639a0da49b208f4e803309b04f3f4a18e75cdab44a245355a16636094019d71b31cfc654c26d71130977a15c3e7892eec4ae50826b357887bf3a5b1a3cdae8942eb945aed222edeaf2cbfbf9f2c6baaccbf1c30d77bcdc25de810ae1f3e48321ae704c169b20882bbbf36aeeb⟩
def b347:Cert (0x400000300100400000000000000000000000,0x55155420040000000000000000000000000):=⟨k 9 7 16 0x36d922ed7cb5dbc01491cb95c76e6454cd21467b0d8a62bac962f0cf80d976775b0d760d15301acdb2c54082fdae8b052cda52b90fd42bdaec906e3504edae6f344c807899944d0ad2c4d20cb530445c51530192d3cf0c60573356f1ad2f534cf2f6b2c92df2ecbc1be497384520cbb0d14b576e35d4f9d201dd76a348b23abde0e472ece0834c370fecd93d580ca9b0db2eab⟩
def b348:Cert (0x4000000300100400000000000000000000000,0x455155420040000000000000000000000000):=⟨k 9 8 14 0x1f2ecdc8d64b616865e999381aece98030222ed6a926ea9fee4c6e58d068dfa5acd32263e74b92cd9ced1cd9c526cd06f10ca495dbb4c04da6900adacb241b325e99e5d96d364bd30298e4d854d060a6d32eb9a4190a8658c132f2c054bd6889e1bb326689e3b4d0ac142f22020ed0210e4986d9e63b4081b4074cd0624d146b85a42f43da50ecceb235a5c234a9821a367e5813bc995cdea7a9f3f2b80daedc9369a4595e99dcdea1979ef4c0629d3c96eb258a941f9765a2566b3385d9f5c5284fcb2a783⟩
def b349:Cert (0x300100400000000000000000000000,0x4455155420040000000000000000000000000):=⟨k 9 7 13 0x153d655e62cc3b2a0d069909339b80cb48848dc80f3c84882744ae74350833748c9c6e9f25930d9a6d6e69130c83284eb8190a76624d06bb09bd5743758eca2eebb523d04234cc84b9d7286f8eca8b1ce960ec7a4435559d3⟩
def b350:Cert (0x200100400000000000000000000000,0x55155520040000000000000000000000000):=⟨k 9 6 13 0x5ca0b15c55125519e4594026092655fe43351945ae68809830cff5e26f4d56bbd5e67dd76b7d6ebf44ae1964454e86fde0486c6195293e049049f6433a0cf652e193f302745853⟩
def b351:Cert (0x100040200500010000000000000000000000,0x420040400000000000000000000000):=⟨k 9 8 15 0x132ccc3d15ac11335552e9580978669d045d4bf0b54af29bb319a234bc6e9e21b8a4f84644f8214b33c1c2f014db315a35c139cf1e96b432662ac9e1a92091894d9204590a699c3932c695c130cb3258a902a5e1c15aa564cc66d1619824a7ecc86c9029f996697cbeb74ee7f9abdb73c2d548bbbe4deee230da9415b74db98a6c8e914a563ed898a917034464cd73a2d394ec5bc4bc196d26e295a333e5e38d2d6995268a412bd2c9608f227ad33c904aec703dda4ddb87933c33707288c8985345a1cda09c0b64b308bea488b58d6b9eaec3447813299d2c47b32cf8dea7031512e95d2a0b29e5619220660eb5d8fab⟩
def b352:Cert (0x40200510010000000000000000000000,0x100000420040400000000000000000000000):=⟨k 9 8 15 0xacc9e5ca245a4dce98a928d795d9383d9dab8b582e3c0aa768c26e635392087fcf2bc22ce021bbb6e9c4daaf06a735687032662b593c392df6d5495b7e0985a045b0715a945a1324bcac2982f87652c04e6999147a2d81c66c5f7c292f0b69932489ef0c04e7413395ed3a54ee8b68704ca9826dd68947512322a56b5660892de0b4d9e2a93ee7f9acd57254ae04a07c5ca4b9842bfcfd975c56d562a0525d87768597a703266c982e95d52814bc97a92a128190c469915e3811335a291326ceb2a472729caa2c569b2ab45522d24b2511a94ee4353be16d33b4c29a672b21bb5ca9f6dbae0663⟩
def b353:Cert (0x40200500010100000000000000000000,0x100000420050400000000000000000000000):=⟨k 9 6 10 0x469520688f56f9c0925f29d2498e6da6c467cdd315d53e7926e92a71596d13e0b54c6c5493d57a7b9427ab43995de539a93e4f865a59b74a71ab8ae1853⟩
def b354:Cert (0x40200500050000000000000000000000,0x100000420050400100000000000000000000):=⟨k 9 7 12 0x6395d5daf74badb62732846f9874232b778b43305d594e798af537394c021c933e68be792f0b679942351967543a911ab0cb13dcf8cb3b24ca654a82b667cff6812a966d94f9a730a60b648476d83e560b60053a5110249832464db6cc680da65980e5dd663⟩
def b355:Cert (0x40200500010000000000000000000000,0x100000420050440100000000000000000000):=⟨k 9 8 13 0x16b75f322b6e9956f9326f972ee495b8d4a6cb4014615ad5c0cd5869b2e9aa5d8f9de6e5b268b19a6a4cc33a5d881dd769950a5a6c14a0a6d304ce08536ae16a5799ad5c7d125fe548d7c0d2b4bb593e8928d7aa8d1f3b593d2944a3cc8538a74b45037bbab5f64c12a0e602eb218a51569a91d46feaff2c95260bd59136489e5952659b49331acd46f0211b8dc018227d5ad66ae5dd2e98a77424e5223c6ea79e821fa9304f74850c0223526ea79cacf244f560017d5aa81416d5d57794e71c1540962a025409470598de49b7e014e1681d4635c73⟩
def b356:Cert (0x40009000200500010000000000000000000000,0x40420040400000000000000000000000):=⟨k 9 6 12 0x255a827ff780737bbf1133abb6996a9fe674d3357dd206d714b9684c33f480c33cf5e2494405786ecd368931c544a0683⟩
def b357:Cert (0x2040001000200500010000000000000000000000,0x8040420040400000000000000000000000):=⟨k 9 6 12 0xaca9371680b4d954db6a16d28f74d5759eaba6291a39674c33f5d7355ecf09860b592e5a137c91720f9aaed48b766c9d6224688894ccc49c883⟩
def b358:Cert (0x40001000200500010000000000000000000000,0x2000008040420040400000000000000000000000):=⟨k 9 8 15 0xc4b949550910db55a4974463b2db00c9ba6d6b7383b0e95c916ab2cc0d099cd262dfc1d9d2c04196dc5e221c354c12566786b4ea3a68bc1690017ab3260b6039213556bcf81cf1aa1ce1bb304490649b064884e4727488b6dda54f463724fba5674b3a6596bcf9e1d9d2c072426b372aa7b3f918dcd87e364f66493c6b71860aa4042281a0efb6d354bab126e6c05eaedb6735b9a5db48f021333cb80055543275674c13cb709b9e96b3ddb07ea6ef6adc81d44cd8659ea263b374d5f42875e99fc2660b607f1b9867afe0dc2a81a5a1304913a81341d9ec86b70169b305b4a74d08c10296736c3a6e874d83b28b05bfdcb235dd985d291196816990dba38d3211719a05d57d5e33⟩
def b359:Cert (0x5000200500010000000000000000000000,0x40000040420040400000000000000000000000):=⟨k 9 8 14 0x34685354e9ba6570695a72b519670a899484e16bb3b4f9ce9db77e867e542f83a6090a791bce6cb5394c9a1e741f2c98b4cc126fb4ac8acd46a34c8a379b66d27452df267d56b3508b5f8f69ba4987421b97e11d34b74d561b4287452ed3aa74fcb6acf23df59b44c2cf2b35c6259554b8d38d5ac7b7ea75f0b6acf384d5ec84ba584ace98a364f1fa1ce237199cdd047b4bb35af7992e1f03d9e361d2c1266768119784994cc97575474da9d2c3088a34ab04c0d095bac16a311ab37d98ac0d869b6d669a67838ea8c9813⟩
def b360:Cert (0x401000200500010000000000000000000000,0x40004040420040400000000000000000000000):=⟨k 9 8 12 0x1555607b976f070cc1c87a5da6e6a65d549f5713ce78b599ec83c16d3c74092035755a676682d5ada6d503f2d33b4662cdda26599d178c119133b974ebfa43759a0c9b44c2df260b69c0c8b2c92ed34daccc97caab6cd16837389cddb73957f9ad6d38181387d9d5eb5b85507ece1a6d43fb346c98651093edaf4a2052b7ef915b559002713152bcc824ccc1687369a95c0df2c923c0903f6416c3⟩
def b361:Cert (0x1000200500014000000000000000000000,0x40404040420040400000000000000000000000):=⟨k 9 7 13 0xeb48ea4eb56b048ea4096af3c5ad46cf15800537b4f069d7bdb44c16a96179cdc6ade4088f5ce879c2d968859c185ef33c90c24c9d3b662348bae7410d6806c315a23688745adc08d3a088201916e34958699da74aa78ae320b3a60c1057e2264e988c2e960202c9d18744dab⟩
def b362:Cert (0x400000001000200500010000000000000000000000,0x40404040420040404000000000000000000000):=⟨k 9 7 14 0x16faa1556d351a0b4c9813e4f2559911561996d5cf576361e2a9e66b5365820e645ea5a8b358e8951908b0edaa68faa80cc8245a9a16d355ad44c896a34ab1ada6daa42c4d54135351a896278c326244db47548b0e603b4eb2ed341bbcf19cf16c4337be2905201f861fab92029e0b0f16d56d5b2ad24966b53aa3005ad464c8ba56a02c37541be46909a672bab31864c09a73⟩
def b363:Cert (0x1000200500010000000000000000000000,0x400040404040420040404000000000000000000000):=⟨k 9 8 16 0x6a40bb0cda99b6689178c13c00f3268c60133a7b35ab5549868b0c6084402902861936a013c2c66c1e4908b354ca609225196509b07da44f9f630f1b609a53232e8402644c2db6f5c36ed7ca76d32ee6df6d0366db6e4e16b30bb9534936a1d87e91174fd6197df1ba72582d60db60845f301b45550b0eaf781a6b0ba78db655204824537b4d9538d59e409be5030d9240cb1845db6ce9e174eba394d16c9355ab35a98176a2cb70e8c34da642a22edb78580c1251f85d99cf66db34586552978dc6db3c11683569b355b6d21a942e5d96aafb651b54c3169b35582d804352da6fb53275f0aab804580d16d8d83a15d369912270bde75db⟩
def b364:Cert (0x4200500010000000000000000000000,0x1040420040400000000000000000000000):=⟨k 9 8 13 0x1a7410037abf132b81a748e7cae5a8d2ab5a444dbb4ed08aeb99241c4f39da7686a48b59a54d54ab19c4ec9dd6035c9a90b7888932e59dad323a74be4e4ecd13c4149968334c177271a74baca9f8f26e56a52874a5b4d95381a23a9a55eeb89fe4abc57536b695354c51669175d4dca665dcd96192ef42c079b4b3082a1962e9714eab3f1b4ca33501d9280ca36dd04a999cac8de1cca9c7301b534a982d22aede56cbb5cabb2da6653b9ad5b96a3⟩
def b365:Cert (0x4000200500050000000000000000000000,0x1044420040400000000000000000000000):=⟨k 9 7 12 0x45f245ad46cdd6084b9b259e2d1433163855da6d239b4ad077b4527ccc6a14f159a6de015d39ba678eb72ba9b5664e76e5743e56f73cad60b29cf3293865b5353b6e9a699c9346e176b2200ae8324177594d56f8a6e4a9cf2a4814d87b9f1bc20cab0595eac9315b054ce66a5e649e6a3⟩
def b366:Cert (0x4000200500011000000000000000000000,0x1044420040440000000000000000000000):=⟨k 9 7 14 0xda1b55324f4a169d029e5909da15eabc9b35ccf113b429e46f39ae6f6ded20deaef109deda672452fd3e90a785b36c8acde6539a556b9e0adf78b598d566f08714fd26ca2f25ab4d56636c8acde10f69ba72bd6dc2c46acae910f24273cca2a6e90a6d5b2db25d7f796daf6ad6577b649d3216d3029c2da615385b4cc2d86a35a8f8235ab9f2c98a786f3a6473⟩
def b367:Cert (0x4000240500010000000000000000000000,0x1044420040441000000000000000000000):=⟨k 9 7 13 0x64c90c1286586413f19f2f0d5698a4db285e58646ceb7961910975e92d6f9864b04bcb2513d93806b5255683739bdcfbab0861b726d08a623972829b56eb69994964ed0ae84839da64d0923⟩
def b368:Cert (0x4000200500010000000000000000000000,0x1044460040441000000000000000000000):=⟨k 9 8 12 0x593a510b3a9dd5865a2d0a6854395f2a41ae06592eb094c9bb1005342ada64834ad38361de6f3c31abce2d5286b5953de7cb948853a9407b64acc74f96a51cbadea44bf1d06908bcc9a06b41a59c1435af79ea6a6b1e79a284ed5c63a4b7ef31a50eeb4566b1d96c53d1a54e870d1c29e16d5de4068d196a3508828669422176a35cb20636c341bcac36ae53149067a144da2697e56ad8785e4d9ef1479a19e68ed5c82ca0c0c32a70b6989c3cd0c965998f4e9ca64e833cd1d86ec0a7e3⟩
def b369:Cert (0x40010000200500010000000000000000000000,0x5044420040400000000000000000000000):=⟨k 9 7 12 0xf9324b10327b9ec758675680c987bb64691ff999627bbe172a17f301bb432ce9b6659e4d3261c66d40010866483a2d46a541193528249a2618c3647259cd6c9d39620a2cd9f2b5fcad780e5326a6f9327aced2856dd32e81d3b4c174dbddfabd99930eab⟩
def b370:Cert (0x10000240500010000000000000000000000,0x40005044420040400000000000000000000000):=⟨k 9 5 9 0x1c9da3d7a61a6db724e4d76ed685006b5634fd5a6d2ee280f96b9d2f2b⟩
def b371:Cert (0x10000200500010000000000000000000000,0x40005044460040400000000000000000000000):=⟨k 9 8 13 0x17295d128382ed93a794890105c950656a30514c733aea2d36698a00d6ac192c02422db381b345b0f12657d973813bed2bb795f9470704c09820348a09e522020be509374d16a37a70b5865ff96104e972f41d2c93fb92fb3808a0f2f44870f8d504d4629aedb953a503283827e30a6898a36789437322db69cd1259c2d6d9afe260853cacd264599a93bee75357dd2888bb6d80c16d20dd129c4dab1a60b6d685009c52414d4c80f02022e09b24c9ac4a7e70624b5a6545a08e785d2d102e160a74df6c908d4047d17959289209acda3e39953⟩
def b372:Cert (0x100000200500010000000000000000000000,0x15044420040400000000000000000000000):=⟨k 9 8 16 0x22d3a513d7068d8201389aa37a64a0b49499a424e09fad520a26a095055417a2013ca68b60b8172ca082fe30a7a34c8e947893f225d0785b268f15bd555b2449dd6b982f440490226976a0707e544e9820137a6037286825d92a555dd7b982f957405fc05359b0d13ba0582654fd606c52db00e1a2a26298277585a1305492a0a574812662354b1277340b95033a5ed34b285d6d914c1373c2e8bf512524a4182821810404d5301000c32b982d55af5bd40012f0bc1c73⟩
def b373:Cert (0x1000000200500010000000000000000000000,0x115044420040400000000000000000000000):=⟨k 9 6 9 0x296e825e8a2696d524a20a58037b260b367cb619d3c4e8b8e785ca6c028329a2943dd76a47e5745c4dcac1cd3⟩
def b374:Cert (0x400000200500010000000000000000000000,0x1115044420040400000000000000000000000):=⟨k 9 7 15 0x16b6ad5c204ef6f051f1764fe449a670614cd2819294aaccbb4d894c700803529dd253258936480aec044c81029dd556d35e9537419f85d1684cb3e561a6f911095d1280364b1268966097960ed6f52494c0e2df77ca646047505499a44be045f95168a4a3580d55918312c14a293aae69faf900d41be68906164b44f5f0856d5f457580c16a8d0b⟩
def b375:Cert (0x200500010000000000000000000000,0x1515044420040400000000000000000000000):=⟨k 9 8 12 0x348d7ba348d75ca0bae0814e28640b041a5d493aca093c344240265368a112645c265e5a2642015a24f4b0513fa8160b0532d3269213ceaf4baaec3bc4c0f82da24da24edb724bad0b04dedaedc2c2d42cd36df32c078969b20cb0a45289da5060826c9f243edbaec36775a13f583c486996d0d12a229f2915e4028e49b2748524df4aab64d1624b5518314a0f89b260250b6c10960e154f14933aac526cc29a2518ea358cdd39320b4069a2c528b05d5665c73⟩
def b376:Cert (0x40008200500040002000000000000000000,0x420040410000000000000000000000):=⟨k 9 7 13 0xb6029de928194268213278f1296e935acdba18f4699645099c8ae363db2cc1f015252128432253874b54946ce95d3eaca767360e4365907e0d298a44343270e1294eae799652bd6d56e4bc5991937cdd702046b426f4d152bd14252903d4a51eae9b73⟩
def b377:Cert (0x40008200500040000000000000000000000,0x420040410002000000000000000000):=⟨k 9 8 14 0x7346baa33079906866c300bb583c6aa7663bd4dd78094e3c3266a2993526fb7c80a1895f56a46bd2d161b92950d7d44350b90d7acc88129c32582d33c1bba0c08c19a335498cd4670c02df6d1df6cd7c47da65f57ace1c08c861894ba7570a64e1d5f9322338601773b09b0ddf2f906704e2253663e6abe9bc7eaba7a59136cf171f53c7d2d4a1235d5ea6b74300b92c14c7bc7862921189daa32194ced6197cc1e05360b87cf2a800b731ae19c5ba912f9f99bf886189d33ab05ea4aef48404f851816e3⟩
def b378:Cert (0x1008200500040000000000000000000000,0x40000420040410000000000000000000000):=⟨k 9 8 14 0xce83271f5305a2f56abd44b49b6656aacd33a94270c063db4ccaf165407a5d2b095829542501f35e38e57071e64cb3dcba810911816eae1e695205e0d30245327a31af132a254d066d9badc8c6bcd0198d0063b3a72a37a32f6b8f42f3c55b9cde2cc9820c05e1f52132c885582ea861f7badeb5aec3b44e21e4e9a0d7a72481a7492167c8be98377c31cdd6b517829326e59970d12491dde9c959ced3e7e3d1ae565dca664f99d34cd4dfa7995667c066eb618e78a40a39996a3⟩
def b379:Cert (0x48200500040000000000000000000000,0x41000420040410000000000000000000000):=⟨k 9 7 15 0x186977400b499fcd92f8bd293229bed80801e125cd6634c6e5331a49bfad256df1be659bed81544cd051495d6636ef31bd45114dcb19a8cc04ae5a0b543c9702d64fd2e49a2c9f0116183555d29d7821171374b7cc373eea24bc53149f79a45a1915d623⟩
def b380:Cert (0x4008200500040000000000000000000000,0x41040420040410000000000000000000000):=⟨k 9 8 14 0x31221169865c2dba3cb832f1305c54f9ca4cbd678ba12f0270ab07ad6d91af29af36c9f297eb43569f0482546c16b5a66976aa35e5335bf3468cbbace9ca9cd8632dd03dba5db66bbed9bafc673702d64a4c1acc992a97864a48bea7d97525d2e8f86e3aa5235a0df3538c7e99f668b25be7460b46974860138e59e4d9219086cc01053b8cd322bc90456ee16e010a4555532c47573cf1866a3⟩
def b381:Cert (0x8200500040000000000000000000000,0x45040420040410000000000000000000000):=⟨k 9 8 17 0x16be7ca7489925daa0e06de776874c186341bb2d32dae358c6c2658335e79b4f864d93a69cebb6634c88abbea350f223e356d3cda47b51d39da8464d40cc07cb6981b829d3dce91e98d325a343e757c9bc4d174712178b4de4845be52b99287a9407432c5284d468d1d6eed227169b50644bcd460fb136c96a3512bcd47bb6cbbad9e60f4a1aa54aaffaf314b67599937cd5fcb285a525314a137a704c26da66bc96b50520342c06c3096a032681acf9d2c908bd582e7ca1fac9410cbbac474af5cc81f3d0028d38f05259d3b4e82af249e988cf23407a20d21874bb543b33aede2f4c198a65899ea1af2f12c364983046136583483bae6b⟩
def b382:Cert (0x8204500200000000000000000000000,0x420040450000000000000000000000):=⟨k 9 7 16 0xa5f226366e9060eb11ba0dee60e86e68aea6fb40137146bc45d064d09a5d2933b1a1374999c920cc6436069f4459b125d2a0c1b592c99bd6c90270893e165071319a873198d32c063378f0219ba351a2c2e8e863378fd034f0b87540f322570b2d16ce83428dcb⟩
def b383:Cert (0x8200510200000000000000000000000,0x424040450000000000000000000000):=⟨k 9 7 12 0x71a1c5e111e69138b71b2bcce25e655aaa7719b84c948987148f360888b5c25d8bc2ac06db7400d6e6176da1cc9489f166af421c855a8ef6a73d649ebfbf452bdfeb24ecd000f140682a51c262be1d28731abe8a48bf659f201b558cda2d9325e13552ac0b⟩
def b384:Cert (0x28200500200000000000000000000000,0x424050450000000000000000000000):=⟨k 9 6 12 0x8ae7ca70b9281e46780d6e68a54ec72fc480e36eb33a2c0c2f4b45b5b050016eb7adca53c5e4864e4c99f26c87ba6350a2980dbae52d580c15cb78446a518d1163204acd17cb5e623⟩
def b385:Cert (0x8200500200000000000000000000000,0x20424050450000000000000000000000):=⟨k 9 8 13 0x10d404c357a9a92e95ef71a6381ba817513249d506e4d36c94011e64e68122a32e9c009b01b9e168b67a2c11654eb04cdf204dc2658da2c476361bd4f5999281777ea32ba767dba40c66dd794c520785bad7f4775d0c903266088f4b5aca6c5310af06e8e71649716f34a80be4c2eca5426038c800e150d38da4bc5a571971e2e472e3d466b5c9c9159136dba794d11c66286bb6d01820731d9d3bcb91d994d83a135acb24c4bc3255840181770b3034cdd72cc0e4a6b4da0de88b30311b64a9e7ba39bdc3a1940e160b72f14a92b4f400a23726bcfcb⟩
def b386:Cert (0x8200501000000000000000000000000,0x420040650000000000000000000000):=⟨k 9 8 15 0x6a51989850a4cd5ebab1662e3b4822df8230cb73dc8d99639f35dabd60b041384d9adc81b4111bd7a5c8ed2a1cbee642508f73226b82f6a2ad5c872e16400cf6e2e35e7e5e264c5a678873cc42bd7d5b274a98a4cd5cb1d18b3c4c16619b8eab15bc1284f4a20ab8e94e4c5782518d4bd4bd3902f4fb4c6e3a5a22622a9cc6c93272deb861b5ef8782a91725a05a8cc7a9c3a072d49c73⟩
def b387:Cert (0x8200500100000000000000000000000,0x420041650000000000000000000000):=⟨k 9 8 13 0x6670812a355c3d78a40951a568b87a298dc8a681297e444e395d3e3016fd6a129138b901557e4e38668b4444ecb84afcff5fbdc11729d22251327cf4ad6b64b9db692d51fd017997208d0b5d562cc06ccd70544caac968d0d44190a946c35c6a592d37c2cb06b548ca2ac68d6b82c36ea70b30f403548d669eb08c98d3eb84af0a6e1f55f92ab9ea5a8fab074f7bfc390d139a7c5f2db2671003409c98ae872ee90b25a968b70befecab31a765b29cd5805c8dfbfc39391ea2b8e60e1f8b6d1154f59faa0cd6884a7d35680a2aa9ab79c2f46f5917c3⟩
def b388:Cert (0x8200510008000000000000000000000,0x420041750000000000000000000000):=⟨k 9 8 14 0x4a8016df2d05269b64980a4c9241eadde42039a70b6dbf0b729b6759829d38e785ca609299188d1a74ba4d992694d32a1e6eb4ae0385b05d462359a07c486a0eeb71b072cbb7ba72585cd78fd28d5b4c8ad5bf7c8eeb7260beb02a9acda6e346a68296efa6e34c59201bb364966395df727536bbe64d9d28ef94ca6853c2cb24c812544ce8a331b2d8dbc4edd59e365ab5e2965d9e1679f185d99e3b3aa1e6dbf8fa5672326e9abb3d0eb5c820c2b351bcd6219c36887dac431ad6b34cea30dbf7e16030da14c28adeb⟩
def b389:Cert (0x8200500008000000000000000000000,0x420051750000000000000000000000):=⟨k 9 8 14 0xa34c3de937b9046cd10e64e592a31ebc5fcbd417aa01ea13f5810d059b6d7a767759ad10e4ecdf70216453d7a59ed05fa029a0b764bb3bafb30cbef4c33822cf4b5ae66a54a709ca8b816929aa335b84d58289e69c9234a773db3ee309894166337338583d66e24a0b7cb11586f9f6a524b8b22feb00cf342ce334c71bb3f2f159baae91935573f0ae9acd417932face4bdccf232a3a639f0ae4dd9a968a59be664dc81c0a978b2278a6a45cc85403a60722b470926edc7da037599130705c73⟩
def b390:Cert (0x8200502000000000000000000000000,0x420041758000000000000000000000):=⟨k 9 8 14 0x2573cd689280bdee4c8b64bdfe922f0902c282330d9c2f172eab87092b9ae15568b03d2cd6686a5403b93c2c513b9209a660397e5fe689160fa5f92a815570a0791390e368aa94692dd2657b40082e469ad53b3226b5d330535ae4ccd15c41e89284588d4af034b7ce295e0717f98005f9799850388eab1a60f4dfbec01438503033391d8d710733bd3904764048d6b4b05c5c8a305510a2372113eca835a0391b256bf2d2b⟩
def b391:Cert (0x8200500000000000000000000000000,0x420043758000000000000000000000):=⟨k 9 8 16 0x55c18788dba0a151cbdc8025ba146233cd573cc70c9aaa8cc779a66891e5359ad8738a89e6919c299d55c08e6a0b22e12e5044432026705ebc511c2647a598dd3f119dca3385fde3349981d74b226aa45f480b8e72b842262fd193c502f15cfc21055a965922eebd44c7ce9664f1ee133488b81755c8df200357211702c19233c4d11e261eb064529132ac2f4645e20accd291c67140b11b8cc8ba5d22c931018e399649955c2c288ed264d4a8cc74b85a9634d49cac3773e66ef90a4b7b801b552729ab4a5a8fab0482d90a3526db5ca691bc9cb28df02d7e4a495bb3⟩
def b392:Cert (0x4000200504008000000000000000000000,0x8420040410000000000000000000000):=⟨k 9 7 10 0x6ab1f556b5265ac44be478b8b7cf41a48669fa1a4136acd24094899abd5d75334dd427c30daa09f16cacb14ee8a6da699b0d19da65c8c73be247d0d1ab2a6b9f29da432c9900d9ae4725e4d65d2e4ee3⟩
def b393:Cert (0x40200504008000000000000000000000,0x4008420040410000000000000000000000):=⟨k 9 7 14 0x14a5cc294e115107b92af8583264d32429da5938089b0d578993244364889c5fd633498c992ff32444e2c06c9fbdc645e2b11128337ff4d166ab49bd2951077cd9345248089c5e2e0e46aa8c13552a7e4fc9138b8c8735add4c844c5e2e494680e32ade79d35ab91d5f58ae9807321ba59ba531d9374d943bb8819edd040abb28737094c56da60b93392f4b⟩
def b394:Cert (0x10200504008000000000000000000000,0x4048420040410000000000000000000000):=⟨k 9 6 12 0x4e70a89a343ba73de166fbd3341086e69e4d3ff498bba70b58f60406b59b84c5e984352929024b8be4f110fcbb9ac964c96f4f082698c8b01a2d6bc04ed06f8369985b17b9318d3⟩
def b395:Cert (0x4200504008000000000000000000000,0x4058420040410000000000000000000000):=⟨k 9 6 8 0x2f9517654057caf120369f74ba5f67c053badd287ba54614ea153bdbf7f891736400dd2a332d1680d65d2cc806d9d3c0ea3699dd663⟩
def b396:Cert (0x1000200504008000000000000000000000,0x405c420040410000000000000000000000):=⟨k 9 7 12 0xca45abf445d922b6da734db4ba591cb26587b6419b174a476af2c66c9750069d706636d86d9204ce2874b8899259160359b84b5e4c959a14e2c8b65bc5840c62c69da4394c0008243d2f720de8a07973b4f21cca3a9c2cc036186d53964068b7eb22f2b8cadfeb2445ef7fbcb2457dc828dd1f100d137df4710d3c573b2c974cf7247d1c41ceeb⟩
def b397:Cert (0x200504008000000000000000000000,0x505c420040410000000000000000000000):=⟨k 9 8 13 0x1d2234a81c61897a2e494d2a785836ca27c9b9a001a42524593312e8e1f7447f97240ea087459e46be53a7cbd5fa22f068586d6184d9c2fbe89a8d53c3e58246eb439b67ef4e704e968905175cc1301bd912705e8865c4da230d56d37c4997d724066a985b64d12cbe5aa68ba7db6586978580f46c1326c172cbd361b268bc9182fb96054f060cc66b26e3452c9d3ed2c2c69a24284dccb4a948ff191af4c0a7a4836ce128bbad8b⟩
def b398:Cert (0x280504000800000000000000000000,0x8420040418000000000000000000000):=⟨k 9 5 9 0x4a4bf7a872e171407f434051a7970a34a2f0316eb7b3641b407159cd51b93⟩
def b399:Cert (0x200504000900000000000000000000,0x84a0040418000000000000000000000):=⟨k 9 6 10 0x1d9b2514581cf75b14014393ecb928a09d92cfcf17996758803c0c5887518a6cb4872558c31cd967589dad64b9d873ccf3aae3b28adeb11af4c509b2e06bd31796100e6b⟩
def b400:Cert (0x200504002800000000000000000000,0x84a0040418100000000000000000000):=⟨k 9 6 12 0x4edbdaeb749af3bdb7b46b5a0e71565f9aa7912de281e2d843c934d35739bc535a4cb345613c4b578a72603⟩
def b401:Cert (0x200504000800000000000000000000,0x84a004041a100000000000000000000):=⟨k 9 8 14 0x78d5202f560a677a5a70be099e0c4cf7f189317582c5e2ce2727e5b6dde0dee3185b4cfe3ccbe602d0c783eb79a67724d00c53bdc564908ce54f186d33a17d6f34cf3403c1e586d0a79c571977ef252e5e3319ad300361af3f5c02b0325f1fe73263c62b03d2fc896d33e8cf797aeebc4984da67d2c57af16796e4cd7ef51a35ad568d700f4ab40e6abcfc73b588bc09b8403eca1f02f78263454e70b771ef5c0e769373dbd5a596d92b3e92681da529a0e568b8749ebbaf146bc90e4b698c47a2670992d2dc9ded53b121c1bded2f5fd7d9a661c99ab4e3d707d6bcc556869e8d8b⟩
def b402:Cert (0x200504020000000000000000000000,0x8420040418800000000000000000000):=⟨k 9 8 14 0x5c62e4776896a68962067234df1540e9a55546667378819eaf1e2ce5a74804335a8cfcb5ae7244f37cb05be53c81a14fe2cb8b11a61cbcfe9d19aa1edc126ab05ca9c5035af072a34348ce82278b875ae1497474c62fd7d6bf7eb4fb559fdaaf72ea1c4dd624f1628e4db9ce46b8cd92cae06436483c5e0aad4980d62a600d9dac5d8c36e0c06a3319b808bad52d56c5a35a62343680c958f85e482fc40a54c06c96c5ca6021fca8a15b20392dc994d2a35f8c29b84545ac36c5eb5e30db24a372d4b⟩
def b403:Cert (0x200504200000000000000000000000,0x8420040438800000000000000000000):=⟨k 9 8 15 0xaaf1b6f96c9f292e3fc6e9edcd1b16ab5582d0533b13d5d7dc25b141c819a97fde69becab46aacde0ec92acb3e5b9321aa91ef3a17939f2518d257d82c1268357a0e6432ae8b8dba154f98721315aa99d89c8bce3699dd6a888f5f9f72445e6130648cef55545a301ae4c06aae931bd391c9470d169d8f1a6b4e33a179097532710d362eab1714fb80d1e2c560b85c88bcc1693fd73fdcbf61cc86a4dd74f2cc0db8cba149e2d513339b14bc0e2a97fca80634a2c17235fe392471a5d6ca3431f4d5ca1070868ce201f96b59ad5e0b747a92a81de57857a9049aa95e64225528cf225cf3a31a783⟩
def b404:Cert (0x20050c002000000000000000000000,0x8420040638800000000000000000000):=⟨k 9 7 12 0x22dde197c25e439559ad72325eb8498dc816b25eb8498c369872ff9ab32c8917264c143c3955ae41aae4be4c95175b7924bb7bd29e57198398e8cfb3879986d0e6960c96336487ff4a6fb4a68e1986d99b25ea75680d0ba5bc58d36daddf9345f4d27d542fd25d8fc6b27ab6e25066a50976c9ebea8dc11a94ec9be52874c9fb27c2696b9301df88df7e97cc970c5ca53d1913⟩
def b405:Cert (0x200504002000000000000000000000,0x8420048638800000000000000000000):=⟨k 9 8 15 0xd68d7f284a8c008d9bfd39584f5a334aeea47bac0cad18ea8cf2d5529ad7f9322394e4d59a95301a67a4b3564d5f244bb33cf34cf11335120d35cd5f024bcb01b252847d2bc67889fed2adc6b9723059954c9c9c26acfc947b98487329aac6bc395594d4a7c933cac1a156645afab11a0b5c80f96c5aa83a246f362b0e3d6aa7dd781c31fe5933fb95c665c80f782f7a3a7e4c0f2b319abdfbc7278b406b93adbc7c0dcb51f264aabc8e6c36309fe647f9d1b2606f5c3b9c29188d8188dd1cd6736008d47898ac0f09c2b56168cc66ae7356ad19c4a1c980eb7beae4fe7ec15c2e948194f528d7e8d6b8661b666c96e782d01ae4d896b0db85c9a3e498ba5f272603a5c5e2caa958bb2d4b⟩
def b406:Cert (0x200506000000000000000000000000,0x842004063a800000000000000000000):=⟨k 9 6 8 0x464a9d788078ccc95ef901d3305be5d4e3f5c6f5486abcb8b05bd5a8f150fcda679a0e689a2c2eabe444d46e16b⟩
def b407:Cert (0x200504000200000000000000000000,0x842004263a800000000000000000000):=⟨k 9 7 12 0x4b41aa5f3a5939ab1797c59a4d5c979e8f156a03dee5c7ded23da9b6c8d6b46a35cf908d013592d72d54c634e1baa831c8ab9599dd2d7c38cd131bd66926e81cb75a6abccd51384e44f38b25ab5a31a6b4cb2e7c9db6c033a062cd30dd7325c0f2c06ad4851f657bad48d034fab⟩
def b408:Cert (0x200504000000000000000000000000,0x842004263aa00000000000000000000):=⟨k 9 8 12 0x66416b94e7ab3260b54a73a3049564b4c9a936dae931b2d860717140b4881cd1bd6135cb5c984dbc555c852ecf658b52ccc8cc9d2d80a52048cb7eb46b5f571b4898a5592ab7867d110c9badd2ece9396e493bad22ec311b448206dc27ad8b52d1a9351aa81e6f8ce831b942c2e8c9448e534b9d0635afabecaf78cb172272a5c6de263e446489a91571b5af8dbe4c950ba5bc5ad6598ce1390a58cd498d3⟩
def b409:Cert (0x8000200500208000000000000000000000,0x8420044410000000000000000000000):=⟨k 9 7 16 0x1120a63356e77963cc6960b8423d5bc5f78d1958803dcc571916e53a483990d81448ce2039e469c50305441ccc7674f164866eb3652ac0b72440e67b64a2baa7398be32b51434c8faf9221042d52444cd118ec8f3578bc5c900ce6b1e628b007361a28662b8cc77fad9439c64814e122af3247e2226a3c4c0039e4698335e07db0049a136495f0c4ac4b374ae4c332262483⟩
def b410:Cert (0x8000200500200040000000000000000000,0x8420044418000000000000000000000):=⟨k 9 8 16 0x21b0c11b45a3ac92254de603284d07ab1d0879a2aa42e13182d9af09dd68a54594ac49159578959656b26de2509346b506b385c6247364bc4e14d184269784e068350b0a53d5d092485a1ce6b86ef8063f1c2dba407da198198d53833c8a933aadd5285b895162379bd7c6619f24a8c75e2116b45028425f7e241abce328c8acab1268b1f630baa64a8b03ca896a568a85d785f96b82fd7896a29d335a420d6877928a3a6d4f13152ccc686d8acc0664a6b10bcee6951ab2f26696e446a3dcc374a41b93⟩
def b411:Cert (0x8000200501200000000000000000000000,0x8420044418040000000000000000000):=⟨k 9 6 11 0x232442acce0e3caa284b25a4b78b6dbc445fab71ee70bf11510f339507359abac564947d45071c9f25e6af311fad518ec2f5344b2af18170a1ddc3152f1113bc90d2b⟩
def b412:Cert (0x9000200500200000000000000000000000,0x8420045418040000000000000000000):=⟨k 9 7 12 0x1b32407b84cc938fac83aaf760079cd9221a52281c7436cb9e4372bcc8ae5703107926fc27ce132eeb820275dd110036db6726d92601fc51cc172f12cddd606cb60b1195a8ebba9c858e7ea59818882cae132bac399e652220997aa07a4e974a0f04acd53457454e940e0b298d3⟩
def b413:Cert (0x40008000200500200000000000000000000000,0x1008420045418040000000000000000000):=⟨k 9 7 10 0x22ee57b867c743159bdc845f586dbdabcfac9bbbc5e35619c3f3284659f3c7159adfbd1355cc73500ff192d5bcbfbd5c339690ee6b974226eaf26b1005b561cf122226cd6d7c4d73d0866e57824d7f59e62966b5107d7858d34da40abeb122a8535d1256ab713f5c67ef3e66669798c6d6b55bf4a37c605813⟩
def b414:Cert (0x8000200500200000000000000000000000,0x40001008420045418040000000000000000000):=⟨k 9 8 13 0x35b0a84c5ba679a28535858962e068a24dddc2250b82ca6fd3e5471354ec589389a84a77264b629d2e46da54feba9a35f0b450ef15791a6c58667b9652f0281c101321dde7eb33f4ccab3ec8706904ca994d4197b089a74d8b7481e04d968e991a6e98af0bc5c934f5d97ebd40b74c5785c0dcbc191358784c5e1efd5d33cd1b3e9d10995b4db3e9397350309a54e4c710995c654ee5bab106ba88ac2c49ce40fa2548d16b82dd2a772794dab05bc7bcdeae14090ac18bc2f4a25c59300b0614cb19b9464200ba2da6be546421986d50046dac5a573fb⟩
def b415:Cert (0xa0200500200000000000000000000000,0x8008420044410000000000000000000000):=⟨k 9 6 11 0xe527214826c7aeea0d6144e0e632c8b04814cfc5cf2248534abde8cd60bcad3207eed22716ab0504f0b558272f76da7d8843a40c98835b98cd7ae148278423⟩
def b416:Cert (0x2000080200500200000000000000000000000,0x8028420044410000000000000000000000):=⟨k 9 6 12 0x177dd4a93265d7e4a15ae5774c13ba63bb5569d4b5c9e19133c993667fb4992c850104f08afe0048b9625ca09e129382f1295a2b311784172676a000bcbe24c9ad6a4e4a125703⟩
def b417:Cert (0x80200510200000000000000000000000,0x2008028420044410000000000000000000000):=⟨k 9 6 10 0x4d35e0c313e09d2795208d324cd332cd32c3ba6e94c833610a16cce12a711be38211a2384b041c3a2f52539d45989213638cc5e05134a8b589703⟩
def b418:Cert (0x80200500200000000000000000000000,0x2008028420054410000000000000000000000):=⟨k 9 8 13 0xea34bca93884b54c10163b7c193d4f9388067b52b8732a7ca7aa1c5e29dea0990d82fd4815569cd00e328c66edcc2c89dac132855de83340698594d31ae44ae6e15eee6806b5a24c13ed573c08992d25bc5896b9326ccd283690d61e1416b9cbca96b7b995d864cba76a55c183370ba2f92f7a085608392f5dfec1469a4e3397bd29c07561b5ef44e983179e266982e6c07325ab4c74034e32a44a51c1381b166b0772b9a01870b3c21b05018704c32992274bb4c89113a6912973a568ccec9b73751a7a9171201fcdd55e333e3fe6a93327f340b6ae32b922eb5c644f02d2919829938fa5a4409a44d1df0abc602d60df12b54a501685813⟩
def b419:Cert (0x2800200500200000000000000000000000,0x8088420044410000000000000000000000):=⟨k 9 7 13 0x18bc78d2295406aa435af237409293558eeaa4590d5e7aba0899cde2d0cc2228ea6b10d39c8963350809b270823410cab8cc7725a5b98b75027792a39ab4ea844e950b121c1190d2b8cb9e888d043c59212d0c5aabcd2a01c5117c3⟩
def b420:Cert (0x10000800200500200000000000000000000000,0xa088420044410000000000000000000000):=⟨k 9 7 13 0x5b40ba964a9a8cdd38445884499ec98a382348faa628e6b3aa643446c7346e8b40ba1689628e153923a60b4148b058e7896e49680272cc76e131013120361ce6a80f44ca19a8c9205ba38e6e4a34638e5ddc188a1cd19488db9e2e4adca9c92f3⟩
def b421:Cert (0x10800200500200000000000000000000000,0x1000a088420044410000000000000000000000):=⟨k 9 6 10 0x46a84fb1d8b759a22cfe6f1e042b40886ca2cd1a9ae52cce9dceafa49bb8a206b0c99fb3c5a137b874f16eb344d528ff9b4d29a04d66cb40680496689025528f0b⟩
def b422:Cert (0x80000800200500200000000000000000000000,0x1001a088420044410000000000000000000000):=⟨k 9 8 14 0x6b0923e56a15d71c2a72cb5a24ba792192463c19ca512047ac1698e3995b267f7774dba7e26aaaaa4ec472ebe104c39caf196a9475372fd667494b0d5224d07916641eb81acd8a3de0c918ea6fd29f01411530626408a9a005ddf242b69f0100886c3f668badea8bc5055e48190b95b2812e72bf9b03927aff98291eaac5aaf1e399ed4c9f3468c5ad5409aad2fd56bf663d16685ac0be5bedf76e8e49d44990f0b⟩
def b423:Cert (0x800200500200000000000000000000000,0x9001a088420044410000000000000000000000):=⟨k 9 8 14 0x4d0db94f099607e3606152fd0bbbd7f7b854afef725285c0f0859bed964fec26581a3385c2f34665d2d028714116048e22d57fcf2bccd1228c7066558d9fc54e9fb3f836817ecc8fb5fa7284430db1dc08c5896221817392095a2a1f634eb9535ae060adffcec68bedc49618faa61cb6d607f30b8f12f3384c3d9ca7d9fcb1d2eee6d6d7ad43054822cee6fb33a779a0f7e5759b24c2c8b2a65b67f093f9847b6068cd66a2f0fe725933⟩
def b424:Cert (0x200500208000000000000000000000,0x8888420044410000000000000000000000):=⟨k 9 8 15 0x139445b8cdf66734c936b73ee6b339a2598df6cd31f2838f5a2792f7c736023727cc2b0210cd943bbed6e68c81be44393466b0cf53287781bd6735cbd2ce6b734880cd0ce96b4ef21c23c3379a47eae4b39a8966eb441b9f0d0e37119a5a240b3075afab7ce94331268920fb6a7608b38ca304b0da8cd2e520043936583c314e644272518c31267b60ec3960eccba373058efd348b5a2104d36de44b466ca0b170c0e6f5ce4888230962c80739ae26a31cb8c81c3864028efa962f1788b205916424b266c9e20e26d2611705c26c92ac874b85ca8c82495070616dd4964cd8bd489337c593c9991683⟩
def b425:Cert (0x20200d00200000000000000000000000,0x8888420044418000000000000000000000):=⟨k 9 6 9 0x2da4364bab61b2443c486f903904dc3e64bd2d56e8f0ab75ca4c6cbe345d497097da63b2ba659fd88db9d2b8c5b9933⟩
def b426:Cert (0x200d00200000000000000000000000,0x88a8420044418000000000000000000000):=⟨k 9 8 14 0x52b84619c5419201cd62a6753807274a1903cd78e8463d63360e63357a53aa987a1200c89b0d86c06e0cd4630f5223404d6e455ea31e96b5e649925f7f670b5501c28061a096eb7556664b4030e06534387374610077592dba1198e1262a88ba92c5741adbad840deb8573c418ddba34ae906e4c86f9404c92f05fd065d6735bb8ac91333225a64d2dd3748381ca4478937412992c66c6d20e394c97037ae13c781ce6ad71971992325589302609377c995de4ce5b5fbab2f39ba5eedd63732cb84637099c0cc70ba7829337261b5cbaa7d90326ef5ca66a52f5c97cb4cfcaee06deaed7b072aea37c4cc558e2aa33269624d8b⟩
def b427:Cert (0x208500200800000000000000000000,0x8888420844418000000000000000000000):=⟨k 9 6 11 0x25504a81797c252872f9e968bc4599aec0132cc1d0ee462f3205a7d8411cf96cfe52611192466838889e64131884043⟩
def b428:Cert (0x200500200800000000000000000000,0x8888428844418000000000000000000000):=⟨k 9 8 15 0x78d93d01ae2e4634bc519a4e42cbd7292a2370e7120c36a1dcac71ccb28cd23354f1e83cca0b181384c9f845931de415cfc586db1a0d8b84c080542e578bfda87302039caa33b1a0b756392c87c916e4333635ae06ca8cd265d29adc94b63412ccb361c934db4afbe415835b6209f178e911246c5e345afa6c66065404fe6e941dc8c5b8cb26a22399658b5a752187321bd363b906281b004c60a0c10608ca9c34ff85cbf81055d3f6a9cfe3da4348ce82068cf13583e96443592394fe81b5ba060404ed2f7c1d8b94d9eaf41c8725933⟩
def b429:Cert (0x208500200000000000000000000000,0x8888420844418800000000000000000000):=⟨k 9 8 15 0x1d44aebca60814d22a40d868cd81dd01267a4c32ca274aeba2486940c99cd68e941df6b2e940e6bc2d93a58b74ae9c65bbf51311466434a066355222a9cd818138e2a91086fb454840f4b72dd488eba5dd71244c7086940c4799c2fadec6b8d215d2c27d93270341b64a907ba63d93a50703aa4e68159ee1d203c5070bf775bd6aba40472db377f10b30331a24407ba30236cd9c99a45962dc9c97891f96dd376c0d99d5bed6654ef1ebe4b79ae721b04d164bd2e52c7d2f1f57f9630db377c031d4f607b38fabfff046dceab⟩
def b430:Cert (0x20200580200000000000000000000000,0x8888428844418800000000000000000000):=⟨k 9 7 13 0xccdd34ac6c97195aabe8b3b1dec122650fe4c1413d2c56c970359a64c772e4a108f4a4a7f68aa80caf52030b891e681d41904757bc745500a94144784ff9aac9ec1a688f8b84dd186382cde6aacc46b5b7311ae4996e496cccb3e482f69823de2039daf4e821b9a65b925933⟩
def b431:Cert (0x200580200000000000000000000000,0x88a8428844418800000000000000000000):=⟨k 9 8 14 0x29bfde6e8d96bde81c860cbf25ef4060abc26962a677dab992c9ba640ef4ccd8644d73079925b932e9ca1c81ca891e8131e97095c80c14c6c3357a666b59ab2586c972e0f19ba0096932dc5aa5dc5c64af2fce3819e749b825d92dc9aee98281e9c999bcde3c880751192238c0a4b026b996ef350f2c6667911ad454425c873c27035cb725ba91982b7fbb309844cd6877d184e4b21a259839339ae5b75c98884d00bc51c0cc719023879a438ca8e0e24cb2e1cbb37bc90706481a0d8b⟩
def b432:Cert (0x80000000200508200000000000000000000000,0x88884288c4418800000000000000000000):=⟨k 9 7 13 0x29789a72cc17dce5a6575d8d63ad2a8b199aad7ec83cdd2e061b58f7db246459066136eb31e554dd20242916430b1260e9f74fb6484988d52c75ce95d3549e748c99edf26ca1ce078ba57937d811092deb11a849961de44fe3c0b4691081b2b108d6183a5c9735d8d2bc8699321a6f84b55320949683⟩
def b433:Cert (0x200508200000000000000000000000,0x800088884288c4418800000000000000000000):=⟨k 9 8 14 0x4ce9f6258ca4cf16aa0abf66ffa5412a4259932a9b66cf547b7457fcdf697190e20c168d05be958412ce331b7880f88d35104c38134a99332ac16c95805b244cc0b443885a799c4130b24caacb3624be499198245fd92d073fb6ccd0b7aff9e74e2c29e9ede668c2643fe60bccf60b0aff23aeb3823ce812fb9de5471e27ae609aa4ce242a7244cc3687388f695664126592d070b952e650242cf264d0400839c969703⟩
def b434:Cert (0x200500200000000000000000000000,0x88884288cc418800000000000000000000):=⟨k 9 7 14 0x2574b17b5b8ab3dbecb11374bf265983993e59a106249099a10c3c419b93904b75127571d4f5c310b1b9dd3bc8013e1247b071c67d9d88487761a5c168b172d814bbc4c47702311157ee26d7f607a5f2dbe10e4bb5e95415af4aa0a0987355e6936db6880e743e6cb27f69416e354d4ec459b73f1b7507e2f5e59753f9b9b892eab⟩
def b435:Cert (0x20000200580040000000000000000000000,0x8420044610000000000000000000000):=⟨k 9 8 14 0x466134c56003e16db1c5f33c641138cdf35cd51863ba5d35582cd661098299dca6979965cf1a19d466b5299ad92e6b606e5994bf085f94601ebd19acd3040f4197bf47c304e13c5abdf0de5789877cd86f974a17ea5be2f89596dc27a3cdb85e1bb8fe5a0678a197cd36d8c898168a6af36ebcca96245e68b4689444fafa6df1a8f9e293f709a54265867bd190ff249f5c982fdf932599e53597f78f1a69b529c7f891c27898b80fcbd78c14cef534bcd2b554a04f9717094067b3e78f025be39024226e3⟩
def b436:Cert (0x200580040200000000000000000000,0x20008420044610000000000000000000000):=⟨k 9 7 13 0x2fe8309692d4e72313e78b10fbbd70ccd39b5ab783b999c64df73019c6618cc2fd956837ce7c86d884d57ad89a0d40f5c5c2a11eb4709629ee9b7c79952f42f34ac9688d60a0c6c45357bcd6e97ae0b11a4c64b1662c6926d2609335122f321bab75c99358910990dd3cc68873c99891eb64b310644c12e3a6784cc144e0a4cd14693cc2e6b3c98d2265f8adcf8b12619e241a53⟩
def b437:Cert (0x80000000200580040000000000000000000000,0x20008420044610200000000000000000000):=⟨k 9 7 11 0x3f28be46a2aea97260d3e1599a449c5adeb9bafc39586f2b74d2859aac0b226ab7c8d5c58ab75e62638b5af8417892dbae8c0cc624358cb0e1447559e59879e2665565fd665081bd7a379af34485582dd1fe71aac4844de695113435643⟩
def b438:Cert (0x200580040000000000000000000000,0x80020008420044610200000000000000000000):=⟨k 9 8 15 0x4709891543063fcb41b55da4b2c796093aa72d174253f2a04988fd3fde59a7a6d839704619e04cdebfc9179552633e08395b95840d54ab0debb50274e8dcb65024ca53462305a94be26d22607e2b33478aea94c864361845f470e976d5ee496cf3bdabc9bc96cf36ac5eb428f499ad30535ab3488d13ce9694f746a35670b0abc9e6d4c503f43564dbeccde6136a51ab01a8d539a5793cccbcca539bbed4a1134bd6bf2f5a33e72a9463d82e7695f0792f9584af99ca88dc1892d7cbfcf0419137db0af5031242d57a3a5d80d4202d9a30c0692d518761a062f08958ef5ba42b8670ec4d14c3a30d5546eb54196e582947ab4b0c1a65290c12683c84704f8b⟩
def b439:Cert (0x200580100000000000000000000000,0x8420044650000000000000000000000):=⟨k 9 8 15 0x317b24b7c6b5a91ab0f2461374c346b5a6d226899de96f5155ea4cea5ea652e49a7afafc42546cbc3b26dcfb241e6a5430814d227e5aa91158c355fa52ec6c0ba25179e6469137cbecdd77b586535e981134cb9ee4355beebf28561af3b5fa52fc9c2f8fa84a9fe979d932a68a47d09464f04b4c4d6132d53d7f592d55fa21a8f526772d4b9353c870e4b8513eadfbc06ddfbcd78e4cf3d921b244556c1eb0e64b05c16dd627a53ce8558af63c054dcb01a81cb3254c439328e9e5898831f65984725fad2ee6e91867903cc8a3eaab7ad1468b7ae4c3910ea917cbc2dab⟩
def b440:Cert (0x200581000200000000000000000000,0x8420044750000000000000000000000):=⟨k 9 7 12 0x3aa70c6ddf4445eb4e673452825d0793570f92e7830c8980d87c98f9e69b7888b9509321a57e8d7980d4ee94e5a946611321ba0ab21ba5d3e5ba506c7d2da506e4c1538c9bbd85939add2013825c166b7208c86e949e642a222539723041418918fa580c1418d86864a906e4d4b⟩
def b441:Cert (0x200581000000000000000000000000,0x8420044750200000000000000000000):=⟨k 9 8 13 0x44d00653c13de5c9a255e49cb851b261c01bc5b17ab4a9c52463c54a401fc341233619b3309c952a6d0e755e8e321c2ad158f059199351f264437c24928daa725868c6599c93920de889f258f327c301b8b7cc630b628254a723b4a1dcba2a0c6a5d2d2201e1de6f5c780d7a0e6c5a570932424430aae022d13b04a6db4c065cb057294c9f654cd34c22e9cd12b409799acd7d72b4097bfd76578acc969f327dc26d2e4dc8cb33746384b0ec9c964b55448559920f8a0c449a53466845568b5ef949f772735259ad93ca8e5b5643⟩
def b442:Cert (0x200588000000000000000000000000,0x8420045750000000000000000000000):=⟨k 9 8 16 0x79aad5be425be7fa93a161c4ac16d97fbdb6ce72bb2e9c726acd612c0c55593d4e108954d582d5531b910b01f64049e6b64faa726ac1669c90b8afb355d992e999a559f4e462a5fda05037ad1812424c14c680cbc09eb62faaac3990de6ce556b9762c123326694af72846b44982464a1cc89f0cd6aa3294aa928da1ce42502de6e55ce5aa4166f2bd4af241a90d49d2f42440618be4d2d5af86a149070c9f1556accd32557816b99fdc18f30bcfadf69a52b92b1a8cb2e535804090b374245e6b910b91175e92d6ea4b545e250899ad3272311b35c9812424c1464b3190e94cea5c64a94e27ec809adcb1223310f92c2e94c7558d3⟩
def b443:Cert (0x200582000000000000000000000000,0x842004d750000000000000000000000):=⟨k 9 8 13 0x3326140d0d5c7d004ad552fc229c030ed5aff0536ef9bfebb535a9580e66e1c4821c9472325a8b2345e281c640ff4a0d5c8bcd2bf2d32abc40584dd7094cde6f0c96a1fc4a784f0c96b8c0256c5829a40e34c06804adf6e119ba543c58738644cd21ce4f0cd34ce76f254f4c81e13050e624394cc89f65ce1c2ac96912157885c2544871b6d45eb0e695ad679fa2be469513799b84d29fe4899e4025643e481cd568053311a234c00c6990dc2fa70225aa35ab0e2d7d37465e642316e7c5a8eab⟩
def b444:Cert (0x200580000000000000000000000000,0x842004f750000000000000000000000):=⟨k 9 7 10 0x1aaaa8cd4c895f588d728513893ccd8c46cd7b9078b31ad71912f350ad5195acb224c22266371ca43bae406a086c243bd3172036191329e9121580935ae324c2ce0f52c26b9196668b2a0c7636269534b4489e0dea12c049b17c3⟩
def b445:Cert (0x40000200500100800000000000000000000,0x84200c4610000000000000000000000):=⟨k 9 5 10 0x2a6812a6902a68a4a44c4bf3a302fd98a8e7d921a3341a05fc88497537ce7cbee2c8ad0e3⟩
def b446:Cert (0x40000200500000800000000000000000000,0x84200c4710000000000000000000000):=⟨k 9 8 13 0x5e4815734b12168b008f25d292f170cb2c7ad0d382ff3e5ab2700a111a4851c5c13a9bf9f291ad38dd6c9e73222b0563d4654cc69803c7761b8098c5faad68ce16094a2ca93fab16858b384ab2c88af7f8c1389267895668462f398e016734860334a0d52c8314e4800e99ba456d9bde8439a076a7159a489c7a6d9a213464ac7f2567398e456a312c1c06701c1d6a83e22f7b17938264a5b507d99e3d6d9608e1e018da9b2701660664cd689c8b83a34a7334c28d19a0d85425f3fc9171a430c717f94268dc68989a359aa266b35c59acd10cd6b91966b4c21392d069376241349429b45b2506979685813⟩
def b447:Cert (0x4000000040200500000800000000000000000000,0x400084200c4610000000000000000000000):=⟨k 9 7 13 0x164bb808ca93867963ce56a431c072b58e1cc1578b44495ac362518b3443b801610d9223898b0e6a327ce73379f114830c0739518968a88ee6b5808d291b118d21d974a22b693041f3c5470930471325d226080a72aab42934b6de4db6659926c986ec9b1cf361813d58eeb48a04e55084c2a492f32143⟩
def b448:Cert (0x4000000080200500000800000000000000000000,0x400484200c4610000000000000000000000):=⟨k 9 7 10 0x2d672a4fb20096b90851cd0968d005862c5986d6244a8c40365b39220fe2ae2d473412e17ea694395267718ee55fdee130478b95a8930f8bf4d9fc868148587903305cb1085813⟩
def b449:Cert (0x4000000000200500000800000000000000000000,0x400c84200c4610000000000000000000000):=⟨k 9 8 14 0x768ed218ada0bcd06b1c0697136b1e81f2eb0a08f280994d13e547301b7414a3fd6240753641f765a1852cb04ad664048cb3e4bce38a3727296581c314808a45a1a5cbc963b533218f34dd304858eda0e4fcbe53db43c669524d301a87997a6e98609825eec029813464f65b97635482c2d72be4ad7e094b2c96896e94ae2cf9242c2933daa41a68304d844a88365821658fcff332cf6b4d63d8c812d0e7d19674db3608697e5b164b64e1ca014e5bbfeb65f3c4f3c8b301ca74bc985524e42cb1da0bf43441a67cb62e6b⟩
def b450:Cert (0x10000000202500000800000000000000000000,0x40000400084200c4610000000000000000000000):=⟨k 9 5 8 0x91a800f535466b44391885a2c59827ef514385b0e962c105a98283506361b35813⟩
def b451:Cert (0x10000000300500000800000000000000000000,0x40000400084220c4610000000000000000000000):=⟨k 9 6 10 0x9c8034d31168f9dbe5889ca0c0625aaf0c96f9e53f5cd18859d777d689dd00d813544e5813⟩
def b452:Cert (0x10000000200500000800000000000000000000,0x40000400085220c4610000000000000000000000):=⟨k 9 8 15 0x42b6d300737de8108b11ac7353897058d4d31d96099c09b6d721099d38b20e4c31ca89f88b3f2e9772b688418e0db496c70c62cf13165cadb2e02c10fb4982dec8c67b6cbcba5d8734da63744550f1e1c7c568b2e08132b3437de27c91e256af3e2e19a8ac4ba9edd3cf01a2129e64e82348998b3719ed821274c041f931f34b1b77d1e2374b33ca17591ceea8fa9b750305e91df2ae998f94c3d73a477953175b0dcadc99ed21152218629f1cf213d482c51aaa9fe5e485b26e28669b2dcb2a66b4d6bd33562066e4c5eb92d3a6e4b6d9ad629a576c102ec467e5b35b9289a6d5a4033b139317248fcaebfcc0f263dc995ca68fc1492085900dba9ab482a33181372e4b⟩
def b453:Cert (0x2000200508000800000000000000000000,0x40100400084200c4610000000000000000000000):=⟨k 9 6 10 0x1099a185e48c4c47395ac365d1618b3529b201486c3d274c7329b94ac62ca9fe7869caf5a9beeafb4495e010e4b⟩
def b454:Cert (0x2000200502000800000000000000000000,0x40100400084200cc610000000000000000000000):=⟨k 9 7 12 0x35406b17d739518344942600f854d90c469f16580d6251f04544563c580ca9cafd0085e002472b5798290c39ce672a3358eec52006c991c3466aa217bb1dd2c5c8fae085cac85e4b273a494c98e942457125726796e3⟩
def b455:Cert (0x2000200500020800000000000000000000,0x40100400084200ce610000000000000000000000):=⟨k 9 7 15 0x36dd7ed0a7692a41ec729867299a7e50b95c281299a3cf0b1580d53bad027345e6c495abde2806b131cdfd355b4c912b40baf35501a67c617268bcd47a4f9666d3390bcb58aef6e88a2522fe50c9a2f351e531da735097804dd2c70db248c52fc946ace96d93a5c94ff26251d501aa496848c01a0378b8a91abcdc67ce46f093d190c40442c06af096c56e34da8cf143c8603⟩
def b456:Cert (0x2000200500000800000000000000000000,0x40100400084200ce630000000000000000000000):=⟨k 9 7 13 0xd467f5d005a753d26253190cdd6e8e1a6d55e1a6db0146260b4e4bd1ac73021ca3325a386858c76d919be2f0071903f0dc651d8da44ccfde1372a79e8d59ccdd0e0d489f178ae099a335509b94e4b4c13e50cf84ae834c33e01ce5394f4e51c0054c1556460462a9e9300296424becc538ecb9db150cece3087c012b5f8496e0d6e8d409c2c7346743⟩
def b457:Cert (0x200000000200500000800000000000000000000,0x40100420084200c4610000000000000000000000):=⟨k 9 8 14 0x8d1ed378397ebc2018fd782d1484780132c13ca44f45ba44fc1f53c68a6b832d108c0a4d104c7352b447831a2c59c24d59688e39b1295961cd126e0d9d97fbd30e84ce8b64ca581d3ca4dba598c1b3e526dd2dcbadb75a4f7826359b1deea8b11ce70654d938269938115ef0331b25efc02325812c9bcc027cdcba9a4b34c931880264aa590a1832c4445abd6e44ce32acca02c1897793501fd477ecc8d8986ad62cd1982cd31ca6dd7ea94639133db0424bccf68948c1c144c58203b22cc48860832c72c46307961326b4a4ad16099c18e4230604d0b21ac44132056b7cc12193364b30832897411994dba13b0624cd7fe9f09703af6a4ccc6e452e4b⟩
def b458:Cert (0x20000200500000800000000000000000000,0x42100420084200c4610000000000000000000000):=⟨k 9 6 13 0x10941ba7da5ef4213331cd5a5ea6ac605c86937460ed0258e12a4e165a5c8e13697bf2b62dd227d9d3284d2fcb849802eab6596498a4c872973d88c3914b⟩
def b459:Cert (0x200500000a00000000000000000000,0x42100620084200c4610000000000000000000000):=⟨k 9 7 13 0x2d26b7bbb1f2b4ad60a82d01059a44cdeb1da15ee8a8e47a69b35aa459647cdcb55460b0e6a9fdce68126f9a6a33267aa00a32f28bf7099a598c158f1c84f7784933d2d484609d2e9bc427d8fcb⟩
def b460:Cert (0x200500000800000000000000000000,0x42100620084200c4610200000000000000000000):=⟨k 9 8 14 0x2aaad97c2d60b849ad3e180279993af147c04b05200b235e281676b05a791a6a04f153fb84c51f012ca689c59d2ec96ad00fae06b834f65d1a934749efc135292c8842f1ccf2bccc68bdf3423b24731f5394c7082f0cec910f59acd3074bb1678cd3d622df15a733d2d16239aad862d4acb0e70b64014f266013d922300b304ce70623460a7900a059c2642df99b6e5c518012e12e565b2fa668b5d0ec654e5753cc21a7ca5c80b90d1a93c74fd005e0be05946e96b904059a17899196f0be64333a5e66c7993199b1e8fb2a2d4d7eb51a3b143c4c2f702e6b4c00f151897d900a059a33⟩
def b461:Cert (0x22000200508000000000000000000000000,0x84200c4610800000000000000000000):=⟨k 9 7 14 0xf974a36709fe7198cdd393ff88c9817dce1786253c9d9326a391a09c6634f100ac2ffca75bca6af7399ffd2ea2d29ee54617e232005642d4a68db9c670889fa3e603440c6699eb14554c87f3788e421a6374452800ac37d97eabd3fb94b0abeb336e6aa02aff4bf526640c4b8ce3156c5193d480d4d5321f8dd4d5eed72a7c8dce8b47c3⟩
def b462:Cert (0x2000200508000004000000000000000000,0x200084200c4610800000000000000000000):=⟨k 9 6 9 0x26dd3990589b74e9b74e00ab65bf50c326a39ca970d36990cf348cab18b1a76a65e185963d29e34582598667cd7295f82e52bc30df603fcd1193f30cf4643⟩
def b463:Cert (0x1002000200508000000000000000000000000,0x200084200c4610804000000000000000000):=⟨k 9 6 10 0x7b536e9caa72a51c326a355d291f98144c5a970c16329ce56c8d2b92d4e486aa2e18aaac11a0332643bcb1f1c5600d4ab0010f48698e74d24fba9aacef3e34603d70b04e0c4b⟩
def b464:Cert (0x80002000200508000000000000000000000000,0x10200084200c4610804000000000000000000):=⟨k 9 7 10 0xb5b5c66698e09733579f40a27d5321eed12aae4731c64dd6189b4c9a31c12f46ab8cece84aeab0cc872348ff9d199309acc8e42e8d501b0c4b6ad7247d095ca9561994d3262359bb08e097c5fe6b7b078651252395fb8c89e1366907865168e9776368b8433d584704b37df93⟩
def b465:Cert (0x2000200508000000000000000000000000,0x810200084200c4610804000000000000000000):=⟨k 9 8 13 0xcb4cbb2d32e04f5234e46a20c37d8964fdc21befda27992a990fb28b747880d59c3d4f009a21810d29aac1e46eb332f0a342add784fef4e0e75abdc0f0096135843365aa765a34d56727cd38434a64a27c32a6e9c494a07390271d29f938262351c192d9eca6ab0cb956b34408c4a98e74bf9cc70b76aaa594dfa21c0d5554abb531aacce6637455ef084b65ba0c9b3334810121c3329a5ba36c11999be5ce8219ed29e90e97694f8b⟩
def b466:Cert (0x2000200502000000000000000000000000,0x84200cc610800000000000000000000):=⟨k 9 7 13 0x2a578cf1301740295ec559b99ec5401332aca6c821337428cc691dc784c148eaaac470f018d311b94c7b0f251f1719052ae8b34802bf06a9c21119bc648b89337f2d520a44d9b933e5b8a40af704cf8b17178b01f2dc21338a3267b5678bc5a34a6c9f205919081a2ccba552aec5d17c3⟩
def b467:Cert (0x2000200500020000000000000000000000,0x84200ce610800000000000000000000):=⟨k 9 8 14 0x34db2007359ba24df739a3c89f922a756e349a7ae9e4017227237cbe2f073b48529bff068cc6b515605d54aacb25e3caa66e1036d161f8b5662378f46491f351c64a9c65fdc2c02a88e6f0b01bec54ab01a978baad467bf6b97c5e337255824c98262b34b172bed330705149f8baa60904ff344c21656c952f2f154a99c500c86f122c58374d2a101369a45b15174a67f2af9a54ddb746525d16a5e8f87aa691a105e71464049bffcb19e2e31569938ae1ea64632c806a8cf98df54e5fdc673b616288b52e1e8d94cfe691231ee948df70266e10cf7972952f22fdaaf0c0789052202af361dd1a446b314645ced31c8ce2f2ea9c33⟩
def b468:Cert (0x2000200500000200000000000000000000,0x84200ce630800000000000000000000):=⟨k 9 6 10 0x3b408ea43c504d0d930722e94c8442ac52a02603d1c375c2716b7b5a9a04e1234f2aaf4381f2c96b4d978b41f2859253⟩
def b469:Cert (0x2000200500002000000000000000000000,0x84200ce630a00000000000000000000):=⟨k 9 7 15 0x426127cf42835c2edde9f40f24a00d738c51a0f802a944b4ef3eb54f5384f5f56e72565da9088980dd68b47c3b532ebcfa04956f37d64b368842da889f171e32b4d4806eb194af44b4d4b478f1eabc7ad3c7471f24a59f3027c9ecab3d0ea04fa52f927dd69e64122368bd1f0ed64aa9d0e33072aecf1e94e8bd64fe275567a387ea442a52ecb⟩
def b470:Cert (0x2000200500000000000000000000000000,0x84200ce632a00000000000000000000):=⟨k 9 8 14 0x6a07504b4dfeb4dc9577cfdab4e2f12943e6734d285f100c09b4db2ef21ce231e9565fdc27dfb98af8b66810c7e55df304c652982619d10264bc66c9867de9c1a3d14d5cc9297435cb55f24809993e50219744c8ca839c444f1406912864368a36997126ea8cc618efa6ab08991754e46950259825dd74b79b25df3a528eb55f3621be31c4c3273b6f8cb4df765cc7a6fa9847bd22271b696fb9932a9da6fbd50f6a92be644d7245f8b02603a5a2f52ab2d4f62e5ba9224933375e2d4a968b0278a95ff85bd220cd23de9433c543e4999d2a96d368b22f47c3⟩
def b471:Cert (0x40000200500000000100000000000000000,0x20084200c4610800000000000000000000):=⟨k 9 8 15 0x1235480b6896bc24043335053527dc973b5724401f17ab48a2b56c9c880685a9315b45b970074a62cc87194204c9e845cea698ea680c86d57520aad739e2e7304f79194600c95cb166a331ea77cad5327aa9caa68499be1c3d77b539e055eb8ae738cf0e29982485dfa929d8b54e18418b908340f45aa10dab01ded8200a572d4f84e062e334cf2d4625c6d19bc5aa9542bd71625fe74eddc95b867ae8018e2e4bf3a742d49fe56a120a94f8b82c06c17ba006248f25dde680ff38ccc233c5496854946ad168042c87a9c60ef5c37d4a97095a65b60919c790d094dc604ea6d4d8267b449690c89a436ae49156ba2bcd21a27470cdc6d353bc11a6b971c46743⟩
def b472:Cert (0x40000200502000040000000000000000000,0x20084200c4610800100000000000000000):=⟨k 9 7 13 0x835d48b50ea637523ca9fed64f0ea85553549a50d259f6044a209fe49ba3148902caa8b9654d52654fc9e2e8554ee4402f16a92954c8693006d17c72acd29c5adab4cfe646034abfc91391b8cd2531a78a43fcc9c06d511351f16a92a91a44e1529a3364f1e32472a1a4678f234a6e3⟩
def b473:Cert (0x40000200500020040000000000000000000,0x20084200c6610800100000000000000000):=⟨k 9 7 13 0x35423552f01ad308ccd5089586f5ab6a6966ea9a284c4e13092667931dc8d566d5ca4cec0ca6909098178935426134accd6b521230c762b689385fa19dcfd6c88b0c92ca86942d1865ee50909e8d1aa8552d169535741ac4c09aadd22862e99d4d2a491298fd479ed5a138259aa27a46715aaa2913aa22a165b71b96df22260554b269b7cb29386108b7e8aa35643⟩
def b474:Cert (0x40000200520000040000000000000000000,0x20084200c6630800100000000000000000):=⟨k 9 6 14 0x45a5c4933befead44e2d7a91302c36c522b57832593ad1138be1ee4a9257de66d51bb95138d52405b844c717f9d1ee62b1a789bee4a94d1ea529c5813⟩
def b475:Cert (0x40000200500000040000000000000000000,0x20084200e6630800100000000000000000):=⟨k 9 8 14 0x55025545d10cd18e391b09517de46b8f09965c48e36b8d055aab7752f502d17064c84e9644cb38b704ba9659c1d3f74899993e1c8de3ee619e17c49338eb486113900b61b99321bcd7a6a111e69551495f7fca772ad1fe5aa09196a6e725f942c89ee712d57cf4193e183c78122e8e3307f24a425284cf86a4f352b990888cdc679c502e3295e8b08c94a1133270e338a8cdc2d3d4a96435ca3193266344b07ae198132584e10a954c9917198e74aa5c8554537d0cf26ddcd698e2d5409154b8b92d17d7468581345088b81f7c8a5cc91138b1a6ab248340b8bb22128d96e9d546766912553d02ddd66c9663b26535386455c260b52844f8b21a93⟩
def b476:Cert (0x40000200500100000008000000000000000,0x20084200c4610840100000000000000000):=⟨k 9 6 10 0x9b71934b5867933c9e45989104521a3870c6ad930495f148f7c025a6c9e1c31c6cb25fe6888f7b48b64a528a39a33⟩
def b477:Cert (0x40000200500000000008000000000000000,0x20084200c4710840100000000000000000):=⟨k 9 8 13 0xc9d4814ed0273933866f34a81264d73a21992913dc81e45f4517c3ecc85af19a3f864334d322b12ab2444e1e24b9985194f4c709233ccc892434e56b7793e76a8b278e893c52842cbfbc590d49a2970c18f48807c656b8ce8dc0d3c5717cbce0c8696e37c63f71c5f0e0b6565fad93c5c7521ad4ae1b707f5b29312bb8c69fe4168d305a44d46ca95ff244e998b355a3db7395b9225eb554e7b95671937d8139e33dbab558c402c5646e4e92b706216be2cd2a5f72b590e73c7d18d3649044937c1925a4e32a423c8841a994d63d89eac8e99ea718ac15b0cd18b2f691ec46ff8e32d160d1ab65ab5b2df123e2c84ad8611299a8c4b⟩
def b478:Cert (0x40000200500100000000000000000000000,0x20084200c4610840108000000000000000):=⟨k 9 5 8 0x39a558128b5095ac0794a745c33c90ecf871b525143d433⟩
def b479:Cert (0x40000200500000000000000000000000000,0x20084200c4710840108000000000000000):=⟨k 9 8 16 0xc4e24b9d298cd295ff31991fe489a8c59c2668a4c678dce32473369992ccd6a19b84f89694b2a252e185266b07a7cdc866a312e76d11a5699ac3753ad0972b719f9fae4ff9a6714a14990e954f849171c62dcbdee4adf1de7998e78c89eab51119395aa4222ad4faac53495a5599256a738af158f8aa34225299f0d46b16f38e64506b4e86451ab5e33d58b8f3986654a312d17046529c162a95e32a316634dd77304e081529dd4841193422960902ce6c660bc1d2b509e41c2d37da6fff2e0c6ee6bc582c424314485826792d4992838289878a54f5c4d427084d16ead567f7b5193e1e278e334d6c9684a4d96f141719210b25debc1448cd29813⟩
def b480:Cert (0x10000000200500040040000000000000000000,0x420084200c4610800000000000000000000):=⟨k 9 7 12 0xab08e1e58e25eaa698ad9a5d31c4bd5512164b41823a699aad1e3893a262d17cae884035ebcd2e8499cd42a2c461349ba30152fc24ba53a5d797359cde6ec4fb418dded64b708c126b463⟩
def b481:Cert (0x10000000200501000040000000000000000000,0x420084200c4650800000000000000000000):=⟨k 9 6 12 0x4b9c80b1151bb89212d36d57f912744c78aeb7323ed923a7a358f09abce38a3319ed707344b90426bf54a2b3d54ae9aa7cb853381623⟩
def b482:Cert (0x10000000200500000040000000000000000000,0x420084200c5650800000000000000000000):=⟨k 9 8 14 0x1b686d1183742aedc9231a2dd49310b9a7e44625e958f42a2e96a8a154c998f123e42909755a2c12a71218e6949e249bdf73c99e968b02d72638b82f87eb548b43955e5a9e389362e3934f5aa11830dd6865cc78bd99a553026db34300c82a764c16c5705b7cfeb8b45b698b6d9ad5ed737cdb6fd61cc16e9755a3c42d68b48f94fd76049a16a4c87ea07d51482b546c919b45f0e73345520898a43c71d044cf8a3e2d7295d16a48fae182d52e9434f0d461ccf2a38233fcfe786e31668a8a4bb3a08a622d93e8dd2e463e69755b6ef9a3736da54ec9aaae638c4c117cbba7399ad139a6714fc9ce49bcb2180792d8a52dc6eaa796553cfa27dac7a2c73ba3180d9ac423301acb75af196684b62aeb9db94d8723d7c98b42c4b⟩
def b483:Cert (0x200000000200500020040000000000000000000,0x100420084200c4610800000000000000000000):=⟨k 9 7 14 0xb5a216f898a2aa02ef2c452c16937cb701f5421faf1d688340b8668c26b772a60d9549cba11d20c600b66b6e68dd30153b265b7d40b167a81f0cba1335c9852ea6e0fc9a6dfe72d02cb6f03502d4b359a03c99c8d0221c96e964bd62268126304b33068cd36930823016b160d0b⟩
def b484:Cert (0x200000000200502000040000000000000000000,0x100420084200c4630800000000000000000000):=⟨k 9 5 9 0xfb6010d3cc0f86a407066b705af10934a62b4a915045f87c53b56b665178a43⟩
def b485:Cert (0x200000000200500000040000000000000000000,0x100420084200c6630800000000000000000000):=⟨k 9 8 15 0x35024da9435a95f4f7c4e72236e82ac9646d93a7daba402f4889965b9809864f87192255512d013248b993868b8bc3866438ca24af02be719d1e380c392a8c9b278a153854c9326459674f7c02c11ce954b91c3bcdaa95f3c5b2fc582dc65a91302c699aae4c99a8881ae64b358672b4c391128588a2e950aab21a935cd531f29d7052d56ab4588d92224a6b3c98d1619a6d52dcfa88e2d69e281643463258f458113a2524a6b39ba9126b46339b25eb0cc5e2c49ad3d7c30267340fd4d30d409a932dbc48c21d972b4a05825498a2de231d2d5605a5069cad12925009e26ef39349122f47c90178bc5f0e0b⟩
def b486:Cert (0x200500020040000000000000000000,0x2100420084200c4610800000000000000000000):=⟨k 9 7 15 0x18cd1e98b96889a2652edb86a23c8a9827ca4bb5b34c2c9b26c1aa96e3359a466e909b7594c5de5c98805a2238c3b9b7535c5395263269776a050c5cd936e72adcf276a0340b92dc1ad308ceaf609b5b3504d13009f27646e6034c082a6c9b0e335356a7c48e233ba73974f92c8c39a21b54a409f27646e69966295e58b2a60946783⟩
def b487:Cert (0x200502000040000000000000000000,0x2100420084200c4630800000000000000000000):=⟨k 9 6 10 0x3ae8e291f9e3c0946ea8ca67f971fac253b95116834ce21ea39c6647c301a24aaa221b2baa8201cf896b⟩
def b488:Cert (0x200500000040000000000000000000,0x2100420084200c6630800000000000000000000):=⟨k 9 8 14 0x6b0ddce054a245cc952e977cd1757adc7ea63de2a24e7ea55e8cb3a09864f86b9e3ea8b9d24e7217264f8eb94af2a64d699ad314ae1eb8664335c5e9ceb4d1519c248f0971cabdf1931993866734e6e96ca24f5325c65c7f98ca57a24e65464d1f0c0982d93f4b0292e78b2512fc9d2ef9fa9abd696c9474be4e5624e33540292c87193222787a90e11f95eb0cfe886b9a2306b25813d1a934515b2a6232c58178f1fa16b1a6c370fe4a457aaa9335e3d096b0264370e25f16bdb81cd2e3325b8e1c171902fa752e048aa527ea78bfca332192d555e48e1bb8ecb⟩
def b489:Cert (0x10000000200500000002000000000000000000,0x420084200c4610840000000000000000000):=⟨k 9 8 15 0xecbad97a92a0264785339a81382d72600be30e6e10d6bb377e2ca9466a245ac4b95100900ee095305b998c66d6e19b74dd35b8b2ccd95a987019031270b2c60ddc08b30392d4990d9252e2b788a889544371c34a88c850265e0525896b4d1699cd542933595a614625ce69bc825b204b7566f21c7658ad9f34fa3551d0e19c28841b07853a4966369ae472e966b19b75d166724891e4008b5033cb086624f874a5c1629f55d2e4a312e1792a4e32a712c87998e29db6b97d7433db53698a4e7225cae57d10ecb2da8b73424601344c71880875f32a3c4b0d09c3a2fd4493452e475cd14d70e56cad51f012e22168b1667951f534a1a53⟩
def b490:Cert (0x200500008002000000000000000000,0x100420084200c4610840000000000000000000):=⟨k 9 7 12 0xa966fc98a526a9e2f968b455bf119cb224c36c5eace27ae888b29a25a485fa1a1141370c59659ba93b9096629159a128906a538b0265fde4c171140c9955172c3321b4d1a70d6aa1a8d69af5a8dca1312d6b⟩
def b491:Cert (0x200508000002000000000000000000,0x100420084200c4618840000000000000000000):=⟨k 9 7 15 0x25b6792d1396ad91ba5c959ce41992ba68b72ca74b453fb4dbddf8a2812acecb44a91734da54bdc418d4719eee6bfcd734461b9e03552e484b4c83026e1e09e8d84f73357a566dcd16d17ccab3ee4a509a166ab930dccd7b9ea60b066aa5f160904d13e24249604d526429eff333d0910608bccd2bd6632bcc98867f54443⟩
def b492:Cert (0x200500000002000000000000000000,0x100420084200cc618840000000000000000000):=⟨k 9 8 15 0xf556fdcb005ec9c1ac66c0135a7a9d4813d4d96b5da6d04a7d99c98027ea63eacb52c870b0973ad10cf389884916a4e3eca85a21d0c96826401664b2e1992daa78f595dce13cc98c034e2ca94bdcab06809b1ad3dc90fe546f7842fdc52b54e19a8e3387cc9852c08e6c92d3027aa9cf498c1e4cd27cf0d45e27116af286d5e260d54ba2c1c5ad625e64c29dc0104b95c55369ae38b252aca6890166b19a2d6b84e04a705bac656be5a6092df8321b85f894ee1298b3⟩
def b493:Cert (0x200502000000000000000000000000,0x420084200c4610842000000000000000000):=⟨k 9 5 8 0x3b4d2734088533fae3203608db579b9016a3c6692bb8cd48f204af69acd179b928d6b⟩
def b494:Cert (0x200500000000000000000000000000,0x420084200c6610842000000000000000000):=⟨k 9 8 15 0x26d9584c3384c3771ee56b35af5f590d36c261bb884ad64322f1727a4a1acabd6948491fc7c26c6b4cd5496894466e3c5a918e16be6473a6f843d7997a31c33c54b218132ce66c6a54a94e2c08d519b9d73638f5af39308a2352c8765c2ad388ca915ee2578f5ac09c17a9e3ef805651b573c5d2d1271e55c656b027ab699cb473f645674b74a4a19c66cb9ab969719a67f5ca44bc951087a22e940b21a9304d9ea01205e4dd5688f091167816d5de656c258a47099a456b5a8d5e19195eb02609666a419b52cb3562725765e6304c26b96f4a3e2d96ca32a353d1247525272ab4e73e00b92e57c9698b9311852cd5897bbd016e31dae9922631660d5468ccd6ca72a00904dd2f4dce1519e0c4b⟩
def b495:Cert (0x4000200100011400000000000000000000,0x420440400000000000000000000000):=⟨k 9 8 14 0x2116027ab4dbd58aa7f5210ab752229e809884f1973353a25b1c2a60b904865a8d61b26183c26da2a6f9093c5ea29614c96e28573a320278ac3f1d8f54a99bc6d70c342f02e02cf1913854808d4e3945ccd32750529383ad22f8c4e3ad45a9a73c605d670e8bd5bad22ea5824d9632ae0bb4967398e7698e47914c73d504bcc087b78753260b61a1749aa6afbc9e0a68af69a4bd3ce6992a4cf73c62f36ce5525e9fa429a8d2a9a78c0269956f8c7a2648814d8623⟩
def b496:Cert (0x4000200100050400000000000000000000,0x420440401000000000000000000000):=⟨k 9 8 15 0x4335aa6761ab3597344d6d86d36a6d41af136a5381e6c029ba9f2899415dd6890cba498c161b536c989a3561f8ec64b60cfa4e1ec09029acd1e190c769b4d8f030e92645e05747c735c17495e200af6943af0cb251efaabccc70857f0c3a2f26e2624c7dc93b5dfba32e13240d1e7b349b0a916f187cc29da492f4e6b9485186230c80d4bc0879bad9d008866b911abaabcd2b31ea01e3330acd6e0b4e1e2441f0d9369fe60c32556382d0b⟩
def b497:Cert (0x4000200100010440000000000000000000,0x420440441000000000000000000000):=⟨k 9 7 12 0xdbe71c81417292a51761b6892ebc06dc2baa2ee6953084905997036cf45f2bdd153c30cf367a26ae399561af289a2ab5a8bcfc66394b0d5b1cd729a3926ef9ad808cf365dda795cc677a4c534c8e4c6c31cf52d65730bcd0b⟩
def b498:Cert (0x4000200100010400040000000000000000,0x420440441040000000000000000000):=⟨k 9 7 15 0x6c8f73a19db2235a9a024ed03e0571e68414d14db249fa49f3b6f98d9a3514d8d0e9da6c083231699ac7b9adb0b5b536ccde7c3084eeba499e7ca48d61a524f98534259b743dcc651b31a234cb42d1bd43231c0d9ac7b98d32429a419aa1391a8d0ae54c526cd429a29ba06329aa5c2b989aca3ac46a0573085af34c8d0a6d0ca6e1679420a659b49334260ddb6331cacf72a6c3⟩
def b499:Cert (0x4000200100010400000000000000000000,0x420440441040040000000000000000):=⟨k 9 7 12 0x146ad31d16e7390bc950af75ca56f1a6a368f716b05a26240d3c2d468e478b563b582ed7a978b4e33cb1f3920699e5c7042f95a86b3434d57838c57841679ceec2d64685e16534a6e3351a2068b59ab09e5071a678654f79cac64f92179bc5264b6c97ca9b20ab1a633bda653c138d16be17b4dfe834a363c5a8e2f1c63990695e685cd3⟩
def b500:Cert (0x4000300180000400000000000000000000,0x420440410000000000000000000000):=⟨k 9 7 10 0x4b6d2b4504361be2470c573a7d09b2ad01b168e173c9573356b8337456f965d3227abc096ad6958b3d5939a459f082c96c89aee93a18d88d70986a022fe3627192dc58914c36201e2851b6c0e672c34b16036419fe3b2f5446ab3325b05a8c2b⟩
def b501:Cert (0x4000200180800400000000000000000000,0x520440410000000000000000000000):=⟨k 9 8 14 0x55aaa4e545933506e2112201335323e037100345321006ea32af156f00a166a0516369aa047a9e60b0b9f8cd506f8cb3a445ee04d726798600304f370225a9dd58b59914705a0df3c8de251ce6ce208bc100e2b24f93984b60b4c927999564b7c99c2ae6e05a52ad75be4f1baaf399d50c992d24956435c99e8b3cb1ae65995d66588355b3c11913b2c128278c465f39c34c8bcdd6f3762156ea64aa659de65509255c3e40c82f27e331eba62a0bbcc969cff68375ca949663d6667ced36423c167d89ab15fed3e739124b104f3226e3⟩
def b502:Cert (0x4000200180000600000000000000000000,0x520440c10000000000000000000000):=⟨k 9 6 9 0x4e54429118885966b34f0b7a915e2ce14f8eb541f3c990d064e728eb2ad140eb579913026795e593ad22ebc1a7c09692d4e649ca2ac8804e0b⟩
def b503:Cert (0x4000202180000400000000000000000000,0x520440c10200000000000000000000):=⟨k 9 6 9 0x4b7c4aaf701d1e7244c532643488c7e8dd40a46ab24443210d2ac8765f031a6c309b48965ae48bad355452bb1813⟩
def b504:Cert (0x4000200180000400000000000000000000,0x522440c10200000000000000000000):=⟨k 9 8 16 0xe516293879d15e41e8d8ed2230265961ac361be5a355d964b60f51b8d34d9667b4d4c897b2d863b4c67c5079aa53bb7e034c5b3ad00982de38120bea7c5825b375e73560868a39428a2cb5e72bd5d08c379b67f891cae53174b7196ab5a20eab6199e139cd85a326c359967913861a54a0b27de38d1d485cec30d1aeb7a8e105a3e55565f9329aedc96d968d9f05f1654cd7c6ae1185bf15796401d0c16a93766cd5e28d33c374af0d647b36abb2ca6c3949514b2c86791da22c11385d19025ba12b841604e4b95108c1e5c1160068af16f0107d50b3c469bb1d6a949baa9eb4bc553215416a3c563a883f86c3579218f8b4cfaaf53e5d97335e69568c76c223b044c099b3⟩
def b505:Cert (0x4000200105000400000000000000000000,0x4204c0410000000000000000000000):=⟨k 9 7 13 0x16d82fa9ecf15f12bd49d6e95e1130acd217c978b840bdc66c4db049255719b272bc9e12de22ac240dc92b230ae73c39acb6bad9184121102b4674965e03c2a66c7523a33753203233f4959d05783⟩
def b506:Cert (0x4000200104000400000000000000000000,0x4204c1410000000000000000000000):=⟨k 9 8 13 0x22849aada15c26cd76932db254f7984d41b459ad4238d69334b6b8ec68346994d35aa4cb6e3351ab5b8b6669602b4cbb3e051a3442735bccc66354f15b258c7163159ad8b09a7dce6e025a84cc639648b35c8d73e12652f26d8c298aad2536306196b36cee02bbae12181b7892bbdb3cb044c69b0f66b02a23859cd52420e6c6791a775c57f5ce419295a5806196a357bdd3100db4d74c40ccc72a0c9ac56c8c3b4e96d8a64932b084bad845603c50bd6b86d0aa2d4f2db83a4f965057306451ab7a446184d9262ec6a3⟩
def b507:Cert (0x4008202100000400000000000000000000,0x4204c4410000000000000000000000):=⟨k 9 6 12 0x1a4bb8d2c7de4b4f80b92a9b8f8364b9456228078a245dc68e28859866a92a03750222ee3a1a297114cf4145b67ce07ad58c09e2f922e9fb90079aa81391c2cb⟩
def b508:Cert (0x4008280100000400000000000000000000,0x4224c4410000000000000000000000):=⟨k 9 7 15 0x68d10c769b35a8253cc1ee28604520b1d44b0a2bd9e78a0f16250ab1cf8a38f4a9502c4b8dbfb5c7540aebf769350a30a26a90aee3b4cd0331c9ad1665cd10a22149aec769ecf51873434ed2545023de72ae0f23482c54a89fb635025f4daa0b39503fd280ac89c8d40c961a8e1e32cec806a78bc1498a15d531ca0cc8392ef60428e2b⟩
def b509:Cert (0x4088200100000400000000000000000000,0x4a24c4410000000000000000000000):=⟨k 9 7 13 0x116cfa49974a5270b67c4d3ecd16c664c3367d810c399cad9081e6889c8985639838b347142f42e2869490a13956088b18965344f22628555ec7244be6a9d055f0fb2342262bc324b24753d12ece8ec30d22604ed639aa4f6f0d2bcba5b638251908815e295fc43ce0b⟩
def b510:Cert (0x400a200100000400000000000000000000,0x804a24c4410000000000000000000000):=⟨k 9 8 17 0x1694531a2ddf012f16634a1e71ca3bccd2c1142fbaca9e35264b500179c2fa9be712c58e315b34c5488c7aa26646913902cc96c73564625d2469fd699c205e036163dd2f02b8e0f3c66b585502fe6603c5b040467882a22c0c16192dc24122234581a3e30ac7267c8fe699e993a7e5d96a913e88299a54eb52b8c9568d595db59ac7f5f61963b41935e9345132e9337b07a68a33c32eeb1c8118fc604f95f69a98ef09234c754ee6b1f0bcc052488058566b6a72f352bc0af186604de6d2559bcde65f088958e4078b54c59ad6d9a4f947009dcc968150b202092a459c0d53a31ca90aa0bedb691e604b4b0c46a3⟩
def b511:Cert (0x4008200100000400000000000000000000,0x824a24c4410000000000000000000000):=⟨k 9 7 11 0x10a69baea811e7798219632430c56098fe43c4c972ab2676abc21b65231e5e5c056833dac961af056f03dac3cacb91a645bad619eee80324ce8090b079828ed02cd367a0c2b1c81e03740640b1efdcd147bb096133c6c90604e6b⟩
def b512:Cert (0x6000200100800400000000000000000000,0x84204c4410000000000000000000000):=⟨k 9 8 16 0x12906173eff00451c1c527ceab4885549f189009ba9704f75be64079f5e28119236f81e716a3bca806ea93ae4889c3567aa05e162bc08425a388cd8c49f654788671b4a94ee296fb9be2238fac867cef3c0784944cacf0c3abac56853f1ba456d8fd275b178b0cc2d1428ac512c6b62ad99a7c614e57cec590d81fcbc973bc833a2bae970bfac13cb7c82c9fddedf1845cf828ea988d62f4c5749b1ad3ef3db2a44d498ab4f84a8f3f1eaa162d9e79cab0c4804d2b252491253279d112c64922233aa6b983d1331147844964d7812bb2f5224e05486c09317ba50b324678d10b3f55ca16b9b2f07e9ca226595c49ae4a990dcbce8c5b66ebb196d9661314d603⟩
def b513:Cert (0x6000200100000400000000000000000000,0x84204c4c10000000000000000000000):=⟨k 9 8 16 0xa6f880f20e9782937a202fd786cb0cf13eeebc22becf07014c36b0e95c28d4b46088c42c1927d6c17152950cfe6342552f2654d3689d36d8d68cb469f16536c2d24b5266b6180cf1b02c60c3169c2b0a2c1b3d178d8167827e4d36d9d692596d4586f630cf1d112f0685baa9e05c168e34dbc72e3640fa2dc4a44ba5eb4d19813a4d9c12a5d690c29a3cc815315b670cad392cb681c083c466ca579beaa4a95f458154daae0169b8e874aa5f82d218d361bd2a935a58f12541e60d1619c119d972a4acaca55ca7c84f92b1da05a2438745953040812a02a2f032604e48517c342c86d1e4c0478012b02e08cdc0b3⟩
def b514:Cert (0x4100202100000400000000000000000000,0x20084204c4410000000000000000000000):=⟨k 9 6 8 0x4db83d3e58a9901579a96b95afaba901d8cd50b9730afd217f9f5217a900dc50ca69705992c33520d530aecb⟩
def b515:Cert (0x4100200100000400000000000000000000,0x20084224c4410000000000000000000000):=⟨k 9 8 16 0x16ae9d22c9d331cad1c98e7986d700dd6820f9acdaa1515bf708510450c56f06af5432457798a529d35aecb62a0b074a582351aa549c0832d960ad782b2d4b8d336525813bc81feb10264b6a965857358ac374a02f649b5f6c929769ba93dc1520625830582c1f5568032a567c5e7aa05dc2d591ad0199335b0706e8a5d530548eb90d81959908518568b34746ae09aa7e92a4928d49d8d86a9fe5a35441e0d8ccb28a9bcdc641d4fe0e395c4e9af132214f51e32cc2b1660b54b92d96416992cc1e22c7938270b2c8a85964172b4466b63d4cb194c8034ab2c2b85ca4c99654f07cb0784d8581ad300962bc3658e293d1b29fbeb6af1460ce46a9e2b81b75e31015a13⟩
def b516:Cert (0x44000200100000400000000000000000000,0x21084204c4410000000000000000000000):=⟨k 9 8 13 0xc4b0d5a45099490ae84c115a0e60216c58e68f319d3a4d00270447947cb02b61be42cccb46713776d1eb40642b0a266454da6a33ec812541e15e0e2699d832429b4d0ae65c79e95190d81a45c61c5329a673da8dc2a48298e6098674d4b69ba2c68d325d6e3cb0ecb30660a3715b25de42b2e6cb40132e04d1bf2811c609061aa5e9056b4e952a0b4cf642b009932ec91e604d0b9ac324a3dd16472b487ea0c52c4ba55268cd21454ad7a1f3f4cdea554c2b01a14422b946ba601366b02a1a13⟩
def b517:Cert (0x10004000200100000c00000000000000000000,0x421084204c4410000000000000000000000):=⟨k 9 7 13 0xa9b274c1394f94960347854c0689e85c6d61aa45c82f307c8c9d4f68f81e43cc082b95a27f0a01484f86c17b4cd2c90b15a472a6995ee64960902bc192d805c8db0db3c2904c76c96c340bb0db2f2bb4d0a685cd78d4d1e13e2a60abdea9ea3cc2b466b9a6cb42c59a31c1e0b281af9fe800564ab942e8a5265e58b4c09a33⟩
def b518:Cert (0x4000004000200100000c00000000000000000000,0x100421084204c4410000000000000000000000):=⟨k 9 7 15 0x1892608b9a3c0ae5b4ce034298285e5763479a575d4e52232da673a69b6d397c0f76c0d2f2fc44cdd3e5b0ec61b5a6e5e14fd304b41a65e7431aa78056224d86a5b4d302443d66890c2d3444fa11b602d02bb18d119acd3395036a1f0514cf68901346c1634b0c345a6e5614ed25411e0ed2534c76929b75fd78a100c72c358722cb9aca6f0c4a9385001ca7eb9a213⟩
def b519:Cert (0x4000200100000c00000000000000000000,0x40100421084204c4410000000000000000000000):=⟨k 9 8 13 0xd6817f9a25d952dc74b120b0f265d7354c14f8bcec63cf55a19d09856b365937a125214b1c9749ee084252509ddc462d0a513b1a2841114c1953051a590117217f0c1da66b421e7c31d86c8f55798b342fb3c000f2547bd2407432dbe00701e097492aaa7de0059e25d33563d4e85a604d19e339266e90ae231a26630c2f2a0ed02052176359b631395c1ed619f28138133964aad3466d350f8dabdcc815da4c233ada54f07ca1b5863931a121369a69b3ed36009a170349bc9735fb3⟩
def b520:Cert (0x4000200100000440000000000000000000,0x421084204c4410800000000000000000000):=⟨k 9 8 15 0x3944e39a2c72c5e8d1ce566304b9dd2202b1678b5cf0474856c7a50a859fd97047a34415342b1e263944e54d0b07cb393af2c8ad09d263467891cd9e84ccc56a1353c6c50d66c972994cb33a0339ad14abc92304fa54650d09aa5a6c335a7ae2d12f3072b020ac7324a4c76c131b206056a95ef2ccaf3442f94722482ca9e0f14a73012228974aa4c568684ea6ca42ba4d0c26a10137485f4902ecb4660e87270cae1373804318e6cf75cd62b53304ed5c7ea201815a30599965b40a950a6b0da8563e52ae8583252ae2cd1782a48708668cd971714c778f164179839582059e6ce2cdd3075a332588cf1364231220a80cf0615fb3⟩
def b521:Cert (0x4000200100000400000000000000000000,0x421084204c4410840000000000000000000):=⟨k 9 8 15 0xc418092135cad024270ac563ecf84672b83250af2be38a1574d89a0eed0b95f3d2509f5a806779f08c52c084111ccd6c2d8e4b0af566fc0a4c57cf8a1305851cd2866ac5445b78233c4e0c96a926d0acaec7690608f085358131542a4f8c7347d842fae68090a518b3a5348f1984b34d4c192565ea59949320338e490136591ab43cd488abcb3cd23219d0e154fa5d04048270654d16cf2596df004e08cc4b3502594de8ab5630da858382fd4af1ef1c902b44a14b5a3cc162ce954baa569b2a28974382130618b4e16ae315a25054209a2c3384968535a660bf2c11534ca1783b55a017a08bc21965a330dae3d519cad42c59997a3⟩
def b522:Cert (0x10000205100000400000000000000000000,0x4000420440400000000000000000000000):=⟨k 9 6 9 0x321902e3cda690c13c30c8178c8f7e1aed1a58e0b8cd574bececa65d4b12d933354b91bc75a6e60b5b345953b525a57ad6fccf3c3181cc16815256be00b54b718b3⟩
def b523:Cert (0x10000204100040400000000000000000000,0x4000421440400000000000000000000000):=⟨k 9 6 10 0x467940c6285e6bc5a56eb746d93129314301b2a1c32b90aec72b070bf067cd96c603ee75d776e972d5c29da94fed47b6dc120cd120533e64a653cd83f3⟩
def b524:Cert (0x10000204100000400000000000000000000,0x4000421440440000000000000000000000):=⟨k 9 8 13 0x18d4a3215a75aa4cb4edb5b6857c495ccd52e75853b53ef0741a9594d52e832a64b072532cf6b841b656f704bc37e779c62b14b901516639c1bf0eb9a7aaa4c91ee2b5298b3421ed33e68a9f1e8e922dd4953e109a574b648798c5a7804b8d0663bcb01c8b732d16e908ba1cafcd528a3033a320af8a4972e37e4d386c167cf6ca8567cc18da2cf8102cee9048fcc8bf5416026893a19533da67dadafc94819290afdecc3217b8e24198d6a38202484cc603⟩
def b525:Cert (0x102204100000400000000000000000000,0x14000420440400000000000000000000000):=⟨k 9 7 14 0x1b649c007e254cd621000a5aadbca8019b3072b06a922c9468fc82cf204940d570dbf5a978000b344b85462bafbeb367959e3f1ae9b665ceda74366a36cb0507c853e35381b75e394c56030ac5749964b605c0ae9963a8653e6d4e151ea684f1813⟩
def b526:Cert (0x100214100000400000000000000000000,0x14002420440400000000000000000000000):=⟨k 9 6 10 0x948d2d9837d305f6863f4a92ebfaed606badd615a93c6636288093f007ebab60b6571c0d8afc28f5428a35eb9d28b2e013⟩
def b527:Cert (0x100204100000400000000000000000000,0x14002430440400000000000000000000000):=⟨k 9 8 16 0x51b14a71c90526968c57dec5b5978b31c96df1141913c0814b5d99f3351abc51ddca6aa78773f2e2f540994ace162b2af562989c2d17d1aac6a76a25e38a01a2a1520450b4d968d374c56a4ed317aa409075a634045804a2c86a5a36963c53d58a32f696b4cf82759d4857a50216ebea90af1801cbd361d1329ab4324cb0d33033db6961d1674f06a8d8a51fd0e58bda51a04f2bc1ae7c2976cf88a0bd48dcf542f52173150bd481b6f203da16745b4d7e0282a5bf02b5a683eca865a17f8fb3e00288ac1227b8e5315f7a894b57f114030bdf9298afbef20316745f6469a33⟩
def b528:Cert (0x1000204100000400000000000000000000,0x14100420440400000000000000000000000):=⟨k 9 8 17 0x5e51ae6cd2b6b9299e20e0525603976b4c830d9e0c26e1f4926802662cca6ad05459a0ed25de89c23329a6dd132257b4a796d1620fd519f534cb4d52d19d9166737f22ccf98e549322cd189594d5a20c545bed795fe668cbf5a8f099fca8f1fe419a67d980c11a61f48986cc36b0c5a0ceebe9948322fd28aa782e8969f90678d384d0196d41917ebe5e10ac38e059d652968f20a565ccf23c0222a8e8b69a6dd69168e2c02516e346665da891b7d094d3548832e0cd20a5c140985516aa67aa506e3b501a0b217a5705a6469a13⟩
def b529:Cert (0x102000204100000400000000000000000000,0x15100420440400000000000000000000000):=⟨k 9 6 12 0x95b1786652a586dba36640782c05ba66e952952e526cc2bb19edf2aca958c8a685cf16dd58229a65517ab34da15a2545f298b1a68912ea00995c13dc2a6437abd12eb3dbb5833⟩
def b530:Cert (0x100000204100000400000000000000000000,0x17100420440400000000000000000000000):=⟨k 9 8 13 0xbf0144f74c0cc92b3db00ebe5196d6c5ca5c6295a04624adf87b716d8c9884019ed92950ac0e94fcf66d37c286232c3345cc97693319b958b73daa5ed745ba5082439b38d20a09a5ed35f9b2749d2978558e067b5287b4494bdac49b4d01d9f0046289be008c495c0d6201c0da6a544d01997ab40801f99e528b945e05bc643919e3b7329afce0bdaf0699b3a92315304dce0689f044cd06a30cb4c9d14fd2263640f0a82b1c9699b3a328b09b0489a74067d699b115e1f8a309a897a6039559b67ba7941604ed76bc19b3⟩
def b531:Cert (0x204100000400000000000000000000,0x115100420440400000000000000000000000):=⟨k 9 8 13 0x2410bc849f6304d17ea8301b94e2ec94114d26f1749b14c19ae7c928d9b414e92bb547678552d181349bfad8d1874ce6c532a673436dd6a851401119915164c1cd9c8a688332dc9c22df6f50d9876b49a14c09827cf12517ae0d53b7fb201958d04d3cac1054aa2e484817890668ff2b3e519380a1660f9e8cf768371c9978339b603217d9fc8cb3dbb7c8a3e0491532db95a0d8b⟩
def b532:Cert (0x400001200101000400000000000000000000,0x4000424440400000000000000000000000):=⟨k 9 8 15 0xa35980c42c3da8933155241360ecc8655491964b548525294da24ccb359a426aecc35a0ccd6c9703018e50a48732485031ca149196958258f01f6f0455819b1c0f064b4729501861354624f92a7c50e30eabb2eb1ecba74cc7d58e50f66e2a44322533704b302b6194d6aecb4c8398a9902999e252b818e51bda54b92d061377be92d48b85011a99ed5e79b606e51a98a6c9baac6a2f073e65b2d5e27348b368961966e26ccba8d4cc7a9c6e54bc1c98c96bf4b101973cd16ead4e5c6d968e6d168e4c73cecba65a8d96cf35244b269c8aceb⟩
def b533:Cert (0x400001200100004400000000000000000000,0x4000424441400000000000000000000000):=⟨k 9 5 10 0xa907411e0a50c685858325a1588315a95f64c4532e9722ceb95fbf6b⟩
def b534:Cert (0x400001300100000400000000000000000000,0x4000424441404000000000000000000000):=⟨k 9 6 10 0xd51846028386058c16470c1aa8005eac221b2483e1c2002b22e1f3c8ac6012ed586b12869e019daf076a9482c6e1663b532fce17558b3⟩
def b535:Cert (0x400003200100000400000000000000000000,0x4000524441404000000000000000000000):=⟨k 9 7 13 0x317af46108626d92d73011bc9257bb494958774ead73e495c92021be36e8a5f8d6e093b9b759d60ba9eae11e0071c0c2ba5d3d2a57b45b6954b61a95c8d0af01d68c920c06a37f1acc92c2b16b31c70312e154e861a24ee8ebf1a8792d49bed663ed2a60a950a75a00adc0b3⟩
def b536:Cert (0x400001200100000400000000000000000000,0x4002524441404000000000000000000000):=⟨k 9 8 14 0x126e1cc5d77cd57c90a3ad122b7ab15acbd5a4d166dcd522c4661c041961d68a812fd58560cc9325c77ca93053aea0ac86d5251482cf17c82ddbb83d40bf43e1d6159ad220e7240cf14287c0bc48585ce2be4c1d5504970c330786551adea78ba3a9b9a2d808ce480986d05aaaa30e69524a4c928dc19ad481418560b660e759502a484b5a60d5496298e6a0f1070c1207d1b4093ad01a890af31a94c89d581335b4a742452d02e4133833350a65ceac2b49a07f11100d466a4804b249242bba5536d122e419a53166e3⟩
def b537:Cert (0x400100200100040400000000000000000000,0x4001424440400000000000000000000000):=⟨k 9 8 14 0x355ee9435a44a32bdcd51a4dafd3446335bb79467e6cd519adfaeeb6899ac2312aa3b0dd9355a658083e4b9807cf02067c20ed98f480cd5a3cde05cfabb194c13e9eae5363ee60aacda9a8dc5ba4c8f94e979af36b0e06f52082a7ce26b13dafc697318a311b658284756f5e408bca6098271266c9be42b6553fa9c663f1b450168a535d5b583325a9cc1c415b67c0c345a599f3cdda9fd090c6659b538bcfa9aecb⟩
def b538:Cert (0x400100200101000400000000000000000000,0x4001424440440000000000000000000000):=⟨k 9 7 12 0xd491f52a02b39a734875429b49a6032642192d566a1592e95e42b3db55df6ca370a2421b2cd86bd3aa6c80226c34499430a35e9857737768925975b3053769e990d86eb799a01a914f35b55f652a688689902d526b0aeebcdad47af947cf377af8073664b9ebd684012240acc63920cbd4cca798e60b0109ac1512add487b5f25388993d375b94dd695351af3⟩
def b539:Cert (0x400100201100000400000000000000000000,0x4001424441440000000000000000000000):=⟨k 9 6 11 0x26ad45431c04d21f0c488bc2bd6812b4e38a04af222510c59a305c0de6312f20353c330c5a10c4b⟩
def b540:Cert (0x400100200100001400000000000000000000,0x4001425441440000000000000000000000):=⟨k 9 8 14 0x6cd97b9b1583026880488c3c059304d97063d0a85952ca63dbc7ab8f82231f829bda62a0b05fa972e6ad382b27a3608747a617a4b243ca6d4e66db00172d7196c0054e66972cbe168b60fe63d38afb6876c652d01dcf08460bdb406537a03322fd2d5e28403186dd74464a0782f16973c2fd3448a4c972c983329c532520a44483701cab578a99b81ffa08c96c7300a0819bd381b45c186361a65eb80b2e9d3b695365ca764cb244c08225e9aa4c60cc42f3⟩
def b541:Cert (0x400100200100000401000000000000000000,0x4001425441441000000000000000000000):=⟨k 9 6 11 0xcb17cd56d6252d8ae698639aa766adda60a0dda9641a30d722c12760d17998dc68d33baf0a9b65b344e09b364da834650a3dab5c5775d19b158d26bbac53bb5e29751794d9af0b⟩
def b542:Cert (0x400100200100000440000000000000000000,0x4001425441441001000000000000000000):=⟨k 9 7 11 0x2ed6a451f113347c6a0c6d1c41845e9344b09a44cd0c6d1335a4eebd4e904f4423e2b0b25bc494cd639daf1404cd5d71584d9a3cc1fcc8ad87ab418cba4c269f365b2ee22b22f29b64fbfae8db241645ca6d6088b8aca9aad0bdd844236c9d87d15e147df8c4a277dd28fe71787347363bad83f158d4c13a46358815b02206663⟩
def b543:Cert (0x400100200100000400000000000000000000,0x4001425441441041000000000000000000):=⟨k 9 7 12 0xd994e722b5db65e2868e75ae045dcd2a45f3573658d422f56b506847e93c2c56a880c8bc5db64c96b1725a59b067b35fbb1069fe7a82883cd0bdf839d2e096be0d4d520916eec1220e34c8b16b4cd176a0311234f861358fab419c445a93d26a3410662c763f068b7b65ab8e449d80cec8ea34dc68906f9b469a93b6663⟩
def b544:Cert (0x400010201100000400000000000000000000,0x4101424440400000000000000000000000):=⟨k 9 6 11 0x86c13f3cf12130869375269b83ba6d9c004e2e735f895de43365b338281e205dd894ff224eda232603354c16a4789491af2d52804e4b⟩
def b545:Cert (0x440010200100000400000000000000000000,0x4101425440400000000000000000000000):=⟨k 9 7 11 0x14d70bb455fbe735db75c8659e48d02b7071131f9917bcce6fe60b44b8d12b4cd245744047a4f13f9da769bad548bb4c8cd234febc4dad43c4646ef222ebc48b01a64152ac3593d48f029b2a5711813⟩
def b546:Cert (0x400010200100000400000000000000000000,0x44101425440400000000000000000000000):=⟨k 9 8 14 0x32e50ce8d974b8a530266b4915b0c61d965b78f46389202665ccd71c1b262ebeb09abdd286404cf99a692a40a1a2f3ba8ca3028c7891ed1365995d86bd3aecc3ba89aea3ce96ef7aa723b2c96c1c951924658134ae562ac9520ddb9a324909720dd1b2c96810898653b2ea501b98eea074b675a5d7ec345031126fdb64e032cb4232ee698c6cb81a3b729b0ee69822e0980e92795255694b571036da94aa80c2e6bd2c3614a57212fb38023026a36c34a44684037e62a341eee0daecf49190daefd2d4eef4d8639e26a60aefa8dd23d35e765de50af2c329a2db269179659801bb3⟩
def b547:Cert (0x4401000200100000400000000000000000000,0x4111424440400000000000000000000000):=⟨k 9 8 15 0x18954c082f2f49d690d41829d34a056a3479fe6930315acc41ed7e7ab321cd9fe9303153a281e0969347885df6f39b67a9c6ad789708c21c2a5e25c0f331a3dd7663ddc21f76a7d00c2bda66344bcf0403454bb663e415d9e960881e78f96a94ab9a3c818ed418e7ab52d79fe4f9a07283ea3dbb58e50e64ea5e597d9be0adb1d90d1d9c8c86b7129edd97120352333ab25f24a5a599a0e16612a92d9fae07a601d990d53fab6b61822453d72a782e0fab8bfcf5edccc6804c913ab0afd6cef90165a33557c9f3da7c8244980dc604d9501969da695e34eac9baf41eca7b67d3b32cea85e32e9371a55f580c8b⟩
def b548:Cert (0x501000200100000400000000000000000000,0x4004111424440400000000000000000000000):=⟨k 9 8 14 0x352f5daccee819ea7e3b0005624bb7d8394190deada982bb36a8b81b2b44ccdf2f5d76b330a6e3250095a3428fcc86d86e10da2614eacd365f6b82c322bd58aa0fb2ecf68f2eb54bdb33cef3da7e634c9baac21b04d3295b5a2d5e071d98e6080381b05dd84376b89a03c4db8dc3b8d5262a14031cd8662680f16092b6b626f95ca8826ac1c937c06ecea765c3d50b13b4a4da2769bcd44ea413667ea8cb003599d5bd3b2ec059a83761e76b59ab7a8827830cab1d9b44354c12ede66a132b580d0b⟩
def b549:Cert (0x401000300100000400000000000000000000,0x4104111424440400000000000000000000000):=⟨k 9 7 12 0x116ed24d76596a3558a38479bcdc690deaf0886bb74a0f20683d76bc5acdc2f860053cb59ba590d1e791bce76b05d4b50bc2cbafaad923cfb3bc0ac46e23db21a94dafb234c867921885603da6436093c6501a3650182060a233dbb5af37cdafd52ec76fd0538529ccf08f6ad723⟩
def b550:Cert (0x20401000200100000400000000000000000000,0x4104111524440400000000000000000000000):=⟨k 9 7 12 0xf5fcd57f966775a42a3dee899a64b8202b94e9297ddacdc2b5a58cf22dd482557e9010d36782b21015e0c96c8d3dc6af245d7f95004c76d56436cf0b05970459057d5caaf3aa970ed1e7740a56968cdf25b60ac36994cc13b0d64fd344fded5d9a67467983cb9d5b5364bf7d0ecea1a60bdc15bd588c8b⟩
def b551:Cert (0x401800200100000400000000000000000000,0x24104111524440400000000000000000000000):=⟨k 9 7 12 0x12ed7660cdd633086dd71321b7561bc54f75f3599ed3c2ef3b558b6c37f9eefb4d76804ad67f916f62efabddc66665a2432bcf2b9cd163570e710e6a57acfb6b57e2070960b51aed5db75b70c879c0cf6b371eebc4a6d62b42ad42a524b03bfdb531db217974441cc06dd0d129ca42895aaf70722ceafb236b076199bb3⟩
def b552:Cert (0x401000200100000400000000000000000000,0x24104911524440400000000000000000000000):=⟨k 9 8 15 0x65addc404f53330e025b242b76d37898e4494fea666890e6dcdf3838baed66679e0d4c389434e92a414d5dc68f30713150a666e34398e52bb2d76f6daddb4dda71315a408839d252b11aa653c4c1295871996359b916b4d1209326c90552d48b4a364e1c79c16995a380526f820f115f8b6c1435fbd678d7e81916c964d7e2e6dc1e67b60a0197965b60fc4bad76b706bbe5a6c80ac1c16f92e60ad366694ca6ad07365830580db3d578b6ff3655aeccdd5fb8052645f2d662656b1daa4c5988d4cd7fe06a590db5acc6e6337c9a678b4cbf34ca502beaeab⟩
def b553:Cert (0x400080300100000400000000000000000000,0x5111424440400000000000000000000000):=⟨k 9 7 12 0x2d4f22cdd905b79a5f894178932b5101d02bad70e69aaf04074763648829ed4d3ebd5bbc0db618299cdc6f92d0503b4438a70ed3b186a999b05af351a2898a304546f4d1334f6b7689c2f12e1044454c060aec49aea644a8a60b769866a986436cc1f0380560ed02c16bcc3267b0d83d2b6b8559c8ecb⟩
def b554:Cert (0x400000300100000400000000000000000000,0x5191424440400000000000000000000000):=⟨k 9 8 13 0x1ca9cd38582bb70510802b34d97d78e6491990d4a26400a102cc93b35d97cf0aff5916e4d959640970b3c81202b65b2d1bfe7b2b495c0799025aa7fa0ac10af0af4d862cc1f4e17f7b2cd3b5b879500645d176a426baabb3ebb52003fc9526869c3feb6551d90b3442bb8dc2fef64977e0a3d9a4587c2f07a76a54c074ac09965f5755aed1da65aa76b766cd4ca500fab050bdd9650345ea865a4a815a0c16ca0849d9e7c963955b3ccb76223cf2dae0516cbb7a81c8900c4763⟩
def b555:Cert (0x410004200100000400000000000000000000,0x5111524440400000000000000000000000):=⟨k 9 5 9 0x8944e932a32aed8a72176af39a6bb7088f3e18d0a604c1c215afcd4779516598d8a5003⟩
def b556:Cert (0x400004200100000400000000000000000000,0x15111524440400000000000000000000000):=⟨k 9 8 15 0x29299ea163f3cbbab9bb5859dee6ed596d35da7c5185a341965b5813d1ad4b23e0eddac7287c28aeeb7cbb30a162b06117c4d76bb389d43e18d2282d680c95b15fac16d77965166d765c53b5aa196ebfb5b28b3ab6f51659a45bd894e7247571595369a458dfd786d3479cd2c9f30b85bb256a1df38595761b61a950c5a5158d41e5549368b2ae53ea8cc58c4ea76e3519608baa4f3dbd4e37aac7e5a4da2df22c0a4620d99a4d39b859cd41b8dc222cb990dbab382d1663b7ab2252614c468526817811336119adee6d9d6903bad3245a6569d7a33e6b32c725b4d80d35f988d03ed28167e365bddf6371a59948fcc3c8ba2f16dd4b27f0528f89a5cc86823cc2ac60c4188d0a42d1ecc804c520b3eaaaccb⟩
def b557:Cert (0x400000200100000400000000000000000000,0x5115524440400000000000000000000000):=⟨k 9 8 13 0x1eda51225086036ce2ca9d9ed5db07f1b25d8e921354b4459d16f4cb8fb43345c04a60ce68647bf90b3f4a9747a644011a6d178c0f0785c2e1173f3f98adbbbed11b640702254b1c59c16d992ba40b2c49a4deaf3c42a506f943aed12f2e4b5cdd389ac7e22a50639320024c440ec6ea27e16d4015a0a25ed40b1bf016dbe1cc3ed5d486838045d163b52688f9227a4997119be958eca069444e1ebb59883f9b1481ed5178325250ae647ce0e89c2c36993001fab87e755cd3⟩
def b558:Cert (0x40010000240100000400000000000000000000,0x404000424440400000000000000000000000):=⟨k 9 6 12 0x44996d56666f91b732f69862b6cff8c9082c0924b15a24ba68920f45db84a4e8b69a14a5e96884828862b50710937754810d98ad42496fcc669369fa65f96bb44828bb990e487dcceb⟩
def b559:Cert (0x40000000240100000400000000000000000000,0x414000424440400000000000000000000000):=⟨k 9 8 14 0x2cfcd7e1d7ea2eda2683e2e0d9e88485992a252c03a6830a70d1453a52e132d3142b6c65c419972b635b8e4b1e5d524d53d976ac74583242b48516832a61959a4c367d5ab79fa684956e72d165cea769bcc74d07b4a94bfaaf26cc76f841d50e75824ccb61fa9d759a83f540e4ca7ebb50453fa88a29c3c4d87e6498551976954a02e7042442785fa47686dc67dcf232c545bbf1063b58fb54194299d7f50429c5349b4289a97ca15cc6f012453e68a1c1769f05cc682b4845684ceb⟩
def b560:Cert (0x240100004400000000000000000000,0x40404000424440400000000000000000000000):=⟨k 9 8 14 0xc9b699268f728dfaa08a7895e64b235da8425422924dea2268356b21b4d468e662213f7da5e6bb50923318261ea52a2fb4cf22483d1554539185a0db15b60f244b74d4bd2200949ba5aed8a78cc9748877349b85e5e6dc27e48c470a0d1169be5e552eab956b2114fb3d7c14f0c2f33ad2680d92c92dcfd304cd9135b914d926de33e741f5365438b3c55a3ae6dd669d62b60ba8631275709e7ab8601b3ab976b3a76381ba5f6b16bd73ac46ca27d0426c3⟩
def b561:Cert (0x4000000000240100000400000000000000000000,0x40404000424440404000000000000000000000):=⟨k 9 8 16 0x42e4adb85be5489863858674c952f2e40270202af5b70b05a2dc482baa418ce9878d06a9010148b33c275eab0d14509b299c8bc2df287653395182966a4cd085cd1aca136da243ad2c86f5e6c8083352670927d36e3332c29b8d15bcd7488b5ca22cd4a50cb319d48eac3682d5ec30c9d731c2b03ad4b549e7af4a0ac735589012c0eb42705b6dc21675090c7e48f0c91c59a0c7224630685b2448b349b99215d00689fac7db2392cc6b3508836d36392051b064f22d76d124654d527b76fee4140e219f4fdee117afdc43a7d4f2d66f9edc2618c56a9752a606831cf509361d8e112554274b1b1c73672a197e969a65a0454b3aecb⟩
def b562:Cert (0x400000000000240100000400400000000000000000,0x4040404000424440404000000000000000000000):=⟨k 9 7 11 0x872b9ed43d0f8cdf6851976b49a44841cc6789d200c4bf3daee72047eaa971d8642c4c9c9c2ed09da8e108398265b4cc6690e6257691754890e761bfca124da2eaa4b0b6bb7a88f42dab6d9ac16d2eddab3daedb2c66bb647b4ca9a0d0bc485839121617365250ae8b100982dd6a832b2ceb⟩
def b563:Cert (0x400000000000240100000440000000000000000000,0x4040404000424440404000400000000000000000):=⟨k 9 6 11 0x4482d26639822047d172482d6a111feb14fd3056b68b42da785de778889c2da14ad1216d3318259509a03ac7bb898a76b49b70d2a42b6d916042ceb4dde6394ae950475a4da6b53da623⟩
def b564:Cert (0x400000000000240100000400000000000000000000,0x4040404000424440404040400000000000000000):=⟨k 9 8 15 0x21e5daca20d4014e1c1c4db697732d1285e1749a4908a67b44883f08b0272509f923118e5f9275da45e25c804f12202865b4cc693506a07e073fc9b7ea7e116937a903f247ea840b7976a8bc2dfaa0b6dc536cd01dbb7993f07b70946d76a5722d76c8f69953876bfa5019088a675926ab1387990f36c9d10c36e262b0b1da470a507588d0bccb65a1c8a4228aae490f9215da6c7b78990776cb93d53aefb08d3aaa24bf02b21b4ca36ca14e426d87a0dc3f48b880c8eb2a52428808e29825b26cc56bf313dad1efdca9e2990aa97ab31e2ca85a8d0e1b392fcf13d5c16d3e261645c20b7686798d4688c09d93⟩
def b565:Cert (0x40000000000000240100000400400000000000000000,0x404040404000424440404000000000000000000000):=⟨k 9 6 10 0x31245b5e5eb24f4d76ed108a6fb64829bed9232e15cf578de6d06b5742cdaa04603da95ca70a1206f9f6319be788ccb6182f4eda74c56a1e06d30f1bcfe3636999663⟩
def b566:Cert (0x40000000000000240100000400000000000000000000,0x404040404000424440404000400000000000000000):=⟨k 9 8 13 0x426cd2e4bd7a0362b344bd0284bc4cf9fe64b6b44c041b46395421b721aa441d6d42eaeb2097108eba0c45e6cb2f98a794df2236b61a67a90603a2284d084617f942ba4902d42c2cc63d79121105289d0849d53e42949636199779dda020245f6d227a789dae040689088be26fb51345dad81c5344d0b0ce48afc44488d0b0bc4b4d83b4d1258ba7242332d66995ad11acd32da6858916634ca654faacc091002ddce8a7a0a2c1f61d77cfb329d4d72659ed04897010763ddad91260ed5174a83fcc95b63db7cd29f314cd988d536742d8603⟩
def b567:Cert (0x4000000000000000240100000400000000000000000000,0x40404040404000424440404000000000000000000000):=⟨k 9 8 15 0xf54115d0bd502111675f93aef47daa7e9100a28fed385428a6fb76bbd08b11de618ae746a7ea5c54eedda763f1a8dd26d77a08d09876b446247a0df3b52298674f0b7cd6d049d3367693ae83da454fc075c9629a13d64bd9824eba0f68a9a3d54a0ac336689da20f68468fa629a284fb6c51808ceb348e42bb0f13ca51b04d1e84c33a6230b4e689421dbb5da7d94a6ced283da11a4d7ae27840688ce9950ebc40e5cc486a4b2ee9006d1d1d324925a9d924d11bd361af3⟩
def b568:Cert (0x240100000400000000000000000000,0x4040404040404000424440404000000000000000000000):=⟨k 9 8 14 0x2d36485b589c5b60cbf5420a6631da67950eb15a64c335604960d4ec9e9e268987a85126a16631da758ed30c0769d69cce9fa50b13f4df287e24cb3a3a7892a714727aaddfa9e34d9a131cc5e5a9cdf48b48348ab6b0fc68454c36b06af0ac78ad09e9faed7b5af424ee914273da30e568b6ba70c7793ace9caa1170a91487a9b254b1c51d3726898a41b0598d23e8b2e14758273722250bc2e56890b6b9d1825b14b5b142a192156dba7b4c46bb4d9b5ca8621a3c41d674f12541179855ee233a6e4f1b603⟩
def b569:Cert (0x10004200100000440000000000000000000,0x404000464440400000000000000000000000):=⟨k 9 7 13 0x11b6db16d4eb0c0cf892b743a6656ddc2b0e833e2193ed3a63db45a49f50094e166f4949207ccd4a91370b28ded311a743b6d3033c8e9530da6016da6ce99ae17e7af2a7b4cd4cbce63dd1e51cf9148455f966a2acb8a7ca7c508413406c1331af3a5ab5846782ea368e7caed813⟩
def b570:Cert (0x14200100000440000000000000000000,0x414000464440400000000000000000000000):=⟨k 9 7 11 0x313f5e0867dcdcef14b9abcce9b4db3cc6817daebb03309b9cd53a03179810c7892da8465c40667321b7432e221e0c02779d4ad306453c2cc6fd126f4c016292ced4d76977b1e3f485f1596df3e0130b965d4f49969f4da14878114f892a87ea60ceeb⟩
def b571:Cert (0x10000004200100000440000000000000000000,0x414010464440400000000000000000000000):=⟨k 9 7 13 0x1390252408c5f4fd629ca4c05f2962e9204db9df31217d0020165b5082f023f3948f18808d35f9a0d1568794784d26680598e67315d2ad3359282e950b11a618819f57ea5c9230b9daf4b8a985f0cb19bd2e0263c35d2e1121ed4049b868bb9de7c633ca5d763⟩
def b572:Cert (0x4200100000440000000000000000000,0x10414010464440400000000000000000000000):=⟨k 9 8 14 0x6d19aa7964eb49a595231e52152265a6d727460099aaf30666a934c3120ec5d7496201a746013075dcd4bf4e96cb7c8184ce934928dd26d37a91e6d3bab1953ea6036f283bbf8bdcd952efa589b1c947cb3abceebc70a853c8025005765caa9e59896957ac12066634ca9c2698e832459f52308699e4a53028bb1c51533528ea32c45153851994d26d08abaceb3553c128309a67ead18c59d325aeca512612ed267d5fa924199f7a4f9f44754311a3dc46951d9c56a5d29d1268fb545a3324e13e68f15b40cd0709cd2a685c53⟩
def b573:Cert (0x40000004200100000400400000000000000000,0x404000464440400040000000000000000000):=⟨k 9 7 10 0x38d2a54f4f6b333233e93fc8b71273b1679761cda1bf36b350a51210ae134c7d4e14645399a65cd01315a41d825677c901271a276a0bfad13346b6099add266923d56c73465a2684d1d62b66f7531d07e7e3⟩
def b574:Cert (0x4200100000400400000000000000000,0x40404000464440400040000000000000000000):=⟨k 9 8 17 0xe4bf28bb2982a7d7a344213f146d9763f2872d13daf1345d8b352a4d7df09b0f8fc51ed5d6d1334d936f9451fa5ce8726757329a42112a14d2066911265b6459408848eba2663da6c83762d9265141054f799add2067aa68cb859a3acd6c17a3e90f6cd751960344f3ad4695ee65062417c5917c4aa26fccc79b5f265bf0e8a9ba8b72ced0f6b6c9d6d317e3b4b14d24d82e143aee6d170a7a50e334b8a5933d3742658e0998c9324628acf0c370222d9263abc4db7e6b32d76aed0a41311813⟩
def b575:Cert (0x40000014200100000400000000000000000000,0x404000464440400040400000000000000000):=⟨k 9 7 15 0x2b4c856ea42b4617309ae1691569066939531f8958afaf16410653aecbaa6436126585263b48740b6c1196a9e049b261c04a33fcb8cb9e8f57d2e04f21f5c65c0133e72bc41c954671995f2722560615a56ca278b210ae0c02709319b902e597b5eabf3⟩
def b576:Cert (0x50000004200100000400000000000000000000,0x404010464440400040400000000000000000):=⟨k 9 7 14 0x935d86c3a8652857861d4534db53b1c817aafcda6b88a013f28ff57e173d24ce57904cc8b1c8107347dce4da1500b9a508b7e20f55c685371b15a2ad382eafd6088bfac1117aa059d0b3bda79dae10bc4872ecfebb4a1cc83c0c9f1a98131ca1ce8646a0f3c763⟩
def b577:Cert (0x440000004200100000400000000000000000000,0x10404010464440400040400000000000000000):=⟨k 9 6 11 0x394fbd6d2a187e7caa43afce6a08578a41964a875b162bd563c41452642bf81edd93eb7ce572cecf22a81d66a9dec293b3b2ce6a03cd8ecb6b⟩
def b578:Cert (0x40000004200100000400000000000000000000,0x410404010464440400040400000000000000000):=⟨k 9 8 15 0x11aec11aece27aa75d8d1e251d8632c931d8c5aed761d42ec31e2d262062efb6897ca0b1b4fc3188dda7e713b5bb4873ae932c4014ed24587a24eb7e35344f1762ecc5f3922c29bb39cd0f4b12958050614ed2c4fc43ed794e8980d9ced5b6c7699329a50e6d81e7cb05f287c0ae2be1d6f359663a9ed2e0a6d69340f2262d0769deed415ac4b3a959714ecfa9b4da3b13e72bc11f8ec71b2475dad0a61753d1da431db43f2dc6d16a58edb6c65e95184494e73652ce94798ed767a58ed2db652cd1294e736464cb6d93b3266934850620429b9ed3bdf95c715b40ce72d3686a42145dcd823b36acb41c53⟩
def b579:Cert (0x4200100000400004000000000000000,0x40404000464440400040400000000000000000):=⟨k 9 8 13 0xf4b11d7339cdb054fd60a2bb4dcaf149af0b11bf96254ecc6a121cd8fcc22e6234862385b481369b55b5c3d4c5fa58fb2da3ad769d22429acdb3a04cf566598ff3f97634dbaf0c32dc6933eaeb685e3c622da8404d19e240ffe43028835db15c5d44263854014d4bc2d769129c0849b2c4744cd768283b66b85202349a658ed52109bccad36d9f3ed6365946d26d9453d5b291da657e8633a8a62428a047099604db205d3299de7695a02749f198c926c83d4645c13⟩
def b580:Cert (0x400000000004200100000400000040000000000000,0x40404000464440400040404000000000000000):=⟨k 9 7 13 0x1a68578a315aa305845a5dcd2676b61429a976b72914b5a14d07399ce942a97859d6234b9f3519b77f4c041d844933249102870a7a598ed6a90173591824e98b8a033adb2214da25b16fb61804f96dd210a6742ccd214ca6d311802757393159125d30bd2fc8b7267d445da4c1ad2ef69a56332d12143004b6e9d5960924d9ffb9c9566458114623⟩
def b581:Cert (0x4200100000400000040000000000000,0x400040404000464440400040404000000000000000):=⟨k 9 8 13 0xc933b28572a08c5690a1878536a6b1c85368a865c2ec33853699361db99f0a6b353da54ccbb4d9e2391be6ce6784eb85b1d4237c99604d2692729f6789436b0b048f04f47322a714e15027ca324124c2e759ea11e25cb04c32cc76982854b90a02342844e5cf0b22c1ba41754edf2739bd4a404c19950b283d304f088bb54a523b7821a7d3c4d3394f0b11b27020339aed6d04ccd779b543a95170445da6d3414b461538a75b54b97013f91670b34442cd1e16ca898a29385b256683e5e550adf8a294b161b3b4c9e28044acd6c334da1ca91293eac475db⟩
def b582:Cert (0x4200100000400000000000000000000,0x40404000464440400040404040000000000000):=⟨k 9 8 15 0x139dbc1b886c88bada24c3119f39223adf939dafc7796a3ad22d27a91e11ec4bb647e37ced673548568920febc2d26e1ea37e88ac18c46ed053954399078d432c401334d77d1289902334cd785dad429a28ed248b90637cf1c485819939129344d0c29953c66b62920d7088bfac168f0848dac92549a103dfd528dc50d68891d96d9a0bb7494176cb331de2643cc3264f14a7a94a4f36ca1c7894faf3691389f3f5b53026eb5f87435ea6395250213582d32d968190ed6cb13c7857db28deaedff56514f942bea448bbf32818fce23487d6cad95278e094645da70856d031c275c5195abcf0f823876a106f8c0a708f0c66581326dc13⟩
def b583:Cert (0x40000000200104000400000000000000000000,0x404004464440400000000000000000000000):=⟨k 9 8 16 0x7ad524dbc85036f7352f4918ada0a20ed3b5637e5e78b8ed618519548585b6c7b59d3b4c3791a1052f6b8a77b70fbc80c8b7cd8fbc03adb08cb2ccb3ae544955f780edac7320075da581961684cb3cc2c90c04ada506ca0099df6c15f9f4e96b20cd182c22d3ed2b42db2326653428b441d2d67a866a935a033b1f537552005ae39214aa4ec6695e15e0ced480d34272ad5d976be86996d460cdeaecb65520533a72b61f01a895a74561a99e78291f859a45b3e829fada7abb1659966325a60484dff2b40a41faad251ce142ced28773ad09282cbeac3214556a47acd0a7d46a747ad2ca3234d4bf5f56e7d4e3c389b689c63b428c72e1a60689a2e0cc2b15a1525d8d8b⟩
def b584:Cert (0x4000000000200104000400000000000000000000,0x40404004464440400000000000000000000000):=⟨k 9 8 14 0xada440b714284b0f690bc49b331dbb40cc76804ad8689aa25f2ed506242a6882d2a31feb0084cb6e1d0b1283009109e174b010f83d20099d8952da87c1608bfa60b65468c309b03402f0c8b75b03491a13f4a28c6e6391e04d22ca6b0d068906f24b961d8e9244c099f5345a88d3225e22513a3e0032db67dace98ed1ec3b6c146fb365b4bcc068371cad315b7492b1d948ed5abfd2800459966334a97e035dc2132b9f49a25ce34b06329a4b5c74a24e2c7b5a8d44a24ab066a357b9130b1a100c14d499b4e28caa415a346a6c404c3706fa4d79ccde2210f3329a55c8fe6cb0480897b1ed0d234eebb947a796c3b2e6b⟩
def b585:Cert (0x40000200104000400000000000000000000,0x4040404004464440400000000000000000000000):=⟨k 9 8 13 0x13941a5cd06b528bada845a6834566b066836690b44548b7570c7f55a116758ab16734a969b5d642f1e5542c3f536116c485a24e908d2c59274992a9312128ef2a7a3306d764e89fa68969146b50bcdaa369098adb64aa4a7422112ed6494262e89a7331ba34c683322e14136b6299d22bbca9ec304d970632c56459d67921e47c22326084ec3a0c3184d73d6d605c06457359cd2244a1344a0d1335a1603c4b13add2eeb7eb87e90b62daa2609fbf68e9badfbce6dae0f6b628a6cbc4a5d56f0ed5c7bdd56b17799e6d7358d3⟩
def b586:Cert (0x4000000200104000400000000000000000000,0x4040444004464440400000000000000000000000):=⟨k 9 8 14 0xadb3c9d80e76bbe64665a1232109c367c9d84d749862d148ddc59d580566b62c56967e792173234999f12a4c638c4c526b799add26c595f70290cec5f5b651980ce84fb618ab4899d4d765af349a448434af0d3b5cd60a065b1f5734a1315b671116899acc75b546a9712e127dab737135b1634c977bbd1092b4a15675222a2c36a160d8b0da93543d33ae8983871212db1914aa94a911ed32c498e4cfb3a9115160d158b245b9dac042d1254f06c5a4dadac22b50656ba5c8b3ad1e2688787b50a307242c7d4c72b4bc6232dd579f44598d124892cbda30a3588c5cd603⟩
def b587:Cert (0x200104000400000000000000000000,0x4044444004464440400000000000000000000000):=⟨k 9 7 11 0x1b389b261b1e8b1f358ed92426063c49518f3a9ccd76db05b44818fd5a75d131dac71dbb4859d0edda9ac76e8da31af345d6e8448b868f13da31a4d46cbfa3ac13c096ed7358d3bcb046cb2cec511f94ca979626d6778ed3a2a3062d26a24b9a8db1c50327f91d3062b2e6bb5ad5ed6e8dab2cc603⟩
def b588:Cert (0x40010200100004400000000000000000000,0x404004464444400000000000000000000000):=⟨k 9 7 12 0x7b548bb6a8a5e46e7352d1165ac174089f0d4a7e0ad82e82d77b646bf18313c6abf5ed48dd681720859c23254a4f7bd2dc0a4a0d5cb34f3d38132b4eb2a4c937e322f9279e08cd26b8eb683792c56b7362fb3b51952643⟩
def b589:Cert (0x40000200100004400000000000000000000,0x404014464444400000000000000000000000):=⟨k 9 8 19 0xcd638ad6a377aa3a901e66452c99596e31e460e93210673502251a8f83dad95f8c7461ed23e0fb2d4aa1914b3ad0b9449528cef21942c59de54b62d1ea4651c16e1d48ebe562d0a9387423a7e7f4c92c42b5d4b9dc31e2d62d4bb53bef3ac7320f29371b31b16976b426c13d4d138c8701367718c6c58305be4c798266808b87156ba919d952c831c13759d679218b482968156fd756c77cdd6634289b9b5d54943c675a111674d72a7a03c8f7a3d260bc1f2912a882edc1aa5688233bced29644759cda3aab5791b15916c5c53bdbe9739b34991f422812436b84dce6f92175f6d83c12c6a006645fe64663449042fd2f9a1c1096d623⟩
def b590:Cert (0x40000300100000440000000000000000000,0x404004464444404000000000000000000000):=⟨k 9 7 11 0x2ed325da836cf07e756a9b56a22e77fac09a137ca133b810477956328960c4d12d868df742bce6d906167cf8d906713eb02735d2754ab542b8220cc9095629521c2b21159ad22e54040a21f5a0d4004842bd4856121843821f3bdbe11ce6fcc8b⟩
def b591:Cert (0x50000200100000440000000000000000000,0x404004564444404000000000000000000000):=⟨k 9 7 11 0xd341813769c1026dd67b6e9c4d06116035134586dba7020884df68108913c4de914ba7da440ceb68245c139af369667532166d4bf3d4e9322d66bd22935c4b5a836ebb4d9f341a31a87158b7cf1145447ba85e6c7e51339a8ceb⟩
def b592:Cert (0x40010200100000440000000000000000000,0x414004564444404000000000000000000000):=⟨k 9 7 10 0xcac59c6afe056f0444b444f5270b2715a25c7158762af375b0ac92090bdb96dbb268b7c3f394f2c5322826b4d46a273b936b26fb4ea2b2491273c65cec6c30124c12e039ff3ac81a90be198e44b5a729825d764d1e1998f472acf889845c67b875956a9bae7515833⟩
def b593:Cert (0x40000210100000440000000000000000000,0x414014564444404000000000000000000000):=⟨k 9 6 13 0x1d48f519b687ca5547b844ad3b0ec1649b01a4d9f9f46461d48b50893e764c93e547c176559e465825680840c67c65b436a70b49a1c2d022fc7c34ab8e735c50c85248303a12e2b⟩
def b594:Cert (0x40000200100000440000000000000000000,0x414014574444404000000000000000000000):=⟨k 9 8 13 0x1292d54917305a8302d3048a8b3a526d02cbc57822e8b6cd170dd4957abacc4a060c19acd32fab8d61dfe6c932ba70b07e517f532f69f67f9743af04c9bb04b2fcbb5e15104fc645c2fd4111d64110116ebac1232c1998f46c1e5c8a065e62973541908bd2bca2569b29151674d19a2a118a7aa458347d50c859d6a6392a83d4744d8691e0cd86a88ad4b09b04bcdf6ee6b04cd4ff8904e29a26842d022f397344d0a2d5355422b042f225206f05ad289ead120f5a16d8ace9e0ceb⟩
def b595:Cert (0x40040001200100000400000000000000000000,0x404004464444404040000000000000000000):=⟨k 9 5 8 0x3e519db507ea2dccb24f1039eb6db87698308bfca370a1cad36e5c758712280ce6b⟩
def b596:Cert (0x40040000201100000400000000000000000000,0x404005464444404040000000000000000000):=⟨k 9 5 7 0xd368f46e6b44a59ed7e08cf6d1e83158215166fc09a04e6b⟩
def b597:Cert (0x40041000200100000400000000000000000000,0x404005465444404040000000000000000000):=⟨k 9 6 13 0x4334cc21aa5932022deaf96911d37364a52c31ad6666b549d03282df6a173a25100245ad3b0e9923752a2d129952ecca9c4109d4f5494084d60cec3b75e881823⟩
def b598:Cert (0x40040000200100000400000000000000000000,0x405005465444404040000000000000000000):=⟨k 9 8 13 0xd9a040b6f2c17bcfe914a6f20f5a5d6db307ad3f2c36b973f1acdf4dd38014ed3e246fd715c4dfced782502e5d311da48988d358327f971b8429b3369a145cc7359ee77b78bac9338a527408033e547cff960e3462be506620d9bed80c209db6a7412e3f1469a40298339aed305d80812684d146ea5ca84d469162b480579ac63a141198d8212167a54690c8b35b43d26392bf98c499a0c9a52683669195b441d3aba1f8d66d0604485d48418d06e2084d604ce6a6580e548404984567c426996629072042e6426bfaceb⟩
def b599:Cert (0x4000040000200100000400004000000000000000,0x40404004464444404040000000000000000000):=⟨k 9 6 12 0x1cb5c2d208976b3a4cff2e87474d324983f6b8a64970b482427ab1490c26bfc9d10a084e528dfe76f5114ff374da3a4201390234640110b⟩
def b600:Cert (0x4000040000200100000400000000400000000000,0x40404004464444404040004000000000000000):=⟨k 9 8 15 0x3ed53c1295e5b7132dc3660b499a50f6947cd6a124683409d86cf6ed183a249d38a114294121d213648b7ec85735b4d1c8938cd6c166ab4eb285e68890be66ccd528942cdbd5324e821142789308b31e285ceb2e76aa0926009a4d24a132e64923e424d0262335dae38e64117d68951a4d02705aa569e0d86f71084c9bf54b9a8dde28f047bad3381390231cc822022d3450b9266b82d49a249284cd76969a25c68933ed224cf56d2e67588cf69121643⟩
def b601:Cert (0x4000040000200100000400000000000000000000,0x40404004464444404040004000400000000000):=⟨k 9 8 15 0x1338763f65450e245385f396d6a6459260f5a61d16e769419319280949944c8b31fe56bc12641914f6bb49802f144c85704b9e08eb618aad20ae3b146ae759166ac08a4684d12d5e0f5a051106735c2a01e1ad3a8a66a6a84c09bedaa3a22e408eb2804885c43245954808b55b35a176b6845709be9a1e322ce85b60b06d6995a264194422df25ddcf04b43a66344980489091c68960898ce849220b42639e629285a91f2169cd77b7c288a224ce84026d35092311acd69a242084c432cd7e92045a164db⟩
def b602:Cert (0x40000000040000200100000400004000000000000000,0x4040404004464444404040000000000000000000):=⟨k 9 7 13 0x179610d138a16d460b3a8cb3da3ce147ad20a2b6b47697431b4d9147ae6e9f6d31b0427aaa903fce5cd68837ced482e2a6bb5b55028ae8231c9cd8642856fce0baa7355d53902ee82cd0b⟩
def b603:Cert (0x40000200100000400004000000000000000,0x40004040404004464444404040000000000000000000):=⟨k 9 8 13 0x24a134d2db14c5c2811890b3a68b4d42cf6b1665ce58586b2f08179014da914634801742e6ba481790c092c0e995006b032fd4e986d3bca9c092329a1324da7c12849a3ada720474a9422f741cc8521e016b922015d18771d661a599c4ef305014a6d3edaf9738536198e10bc58a0088582d02f43aff512201670a263122333da240452f171608599cda181307b5827a9580b68b69aa458a547a14901774863167b5f2b4c3aa3daa452c544697504304b1675d13⟩
def b604:Cert (0x400000040000200100000400000000400000000000,0x4040404004464444404040004000000000000000):=⟨k 9 8 14 0xb9fbeb3b5fefba30c558efb603336985365fbe2b518a92a70624ea36116336e3ecc21a45fa5c053440923898cd66586ed6c1d93c483853f620d4a2066665b4ce68170a165adb1d71beb7c8b1480bb8ef100bc8fe6334afd66303ea22c1998d1257f1c169b198544009a241690c59f5a842d12252ecae344e3195c7a4d76a93c6a90a427d7e9d3f00823dd54bd4c3048a886a33ad948885552209f8244be79e03009ed6a9c3a96244aa85be8fa886a536be27f9a0cf6896d639123ad8b⟩
def b605:Cert (0x400000040000200100000400000000000000000000,0x4040404004464444404040004000400000000000):=⟨k 9 8 13 0x1637381c23ec7bc90a6818749d6204a30da60cb5120223734f0842beae932059e2c9aae884845a1609a3da68935da2c52aaf132daec3e8c78a2ca004c1ed6095c9b18ed350b5c9520614c1ee291b7125d3adb23eba50e2668484ce730e30d568fc4d9db6d088b42669aa42f5aa42da7eb5485b5d598adfaee90c05b248445b17a98611e0be148b624cd6d0adf8bb5198b08b4bac891cd36370b9aa6805517a90bc8aaa0b5a724a80cf0693716831a98adbce53aa6bb4c9fac128d4be58aefb71bf2bf3b983187b343845a134488ceb⟩
def b606:Cert (0x40000200100000400000000000000000000,0x404040404004464444404040004000000000000000):=⟨k 9 7 14 0x20699d088f09bdb6c34e6403331c2b5f6b3dad344ba33b516756859960c5224b9ad316c178b5b869020b0cb42d3385dc5015820a16509cab3fe68fd7cb0cc19cd6f952093f0cf93b6409b67cf61a28445a130482d3da3cc8296d341b2341a04ed691623c5fab0fb0c5fa22619cc16154bb76bf5aa62f69c53⟩
def b607:Cert (0x40000010200100040400000000000000000000,0x444004464444400000000000000000000000):=⟨k 9 7 11 0x2ced0913cfa05ba40b3ded82c9368b077dba37dbb58e7e8eb8ca5765b65b26cdb295e6dfa62251d66926c9c7e64dd3e7e321b044b52b06abba0cd33e1666a420bb4b99d614fb69de49aac15f99b58875b0fd342e988c14a364afb0d92b0301eed361f3b8efa7b9d642a058ed284c81d75943981149267b5833⟩
def b608:Cert (0x40000000200100040400000000000000000000,0x444014464444400000000000000000000000):=⟨k 9 8 14 0x7cb261974a2920658ed25c063242a021c49e563eda070a529960a65437da0c22c4684f182ef90ad198bf35dac431afc2acc913439521a65f688ec0345be6020067cce977134f8196615311f9fa997e326ee304d669964b76b2ceb10e6b5301e2fcd6bf533db295937473197567c21b5bfb8c0b7360fcc29be6e88a0eab1c284f532feb057e11624cc7e923c26da4ebaf36a3299352d97aa2b84d22df8834687285344c11226838c19b0df0142e6b44268a1751be0184582ab7cf8cd1394fb874ec761d6a3e486d120f19e5e359bd7a12c053b232e57a9f8a3595f6f73acf960cd2645ea92d28db128769d25a14cf9ed08ceb⟩
def b609:Cert (0x200100040440000000000000000000,0x40444004464444400000000000000000000000):=⟨k 9 7 11 0x31a888da526ce0cc6e5722ceb7c8523152090ad19ccc132a44834a30126992a5acc649da606288936298e7ab0230cbd4e8b17c705445b166a0c579caf732f064b573f5ae5a99f2c6b9fa84f99166344685cafe5ce59b9511accb6f07389759b5e2d1274e324a00acab45223a61a82c7035cfde7c42e6b⟩
def b610:Cert (0x200100040400400000000000000000,0x40444004464444400040000000000000000000):=⟨k 9 7 11 0x3672887c4dca1918d8a68d58b29898827a4e1b24e172c485997a3c49ba6463aeecd66b7499b304a8ced962fab95364d6209bed98df2c59f341b35d45571b71d61824159b054cf632c8b8b90bc48c66cbede295fd79044c16634af0ac72a52a6cc4b048886704ceb⟩
def b611:Cert (0x200100040400000000000000000000,0x40444004464444400040400000000000000000):=⟨k 9 8 17 0x87af526c89d09a0dc023690b62b4a1f369b35cc94032f1dae6b6c9b743f6972a15bfcd5194e144865ed18d8906dcdda42d8bb691749bd56331ef3a272b2a6c75bf497d6d107cd1d1e0c1f21259ed3831097da70e204963472a6cf6ac9cada707bcd0bb4b1e48421304b372be996836c2917354d9e090b06635498ade0092bfabf9aa0d9badfcf8d2b9566ea5a3dab272b4b89428c3f219b3fbf814f252f7998f525982bc84b6080970ccdaa1f2a4418a3691478d33f5825a9d93c50be3832db0c6e58ee6a0d0699d4bde675c13⟩
def b612:Cert (0x200100000400000000000000000000,0x444004464444440000000000000000000000):=⟨k 9 8 15 0x76612aee0388911a48b1b6aced3af913dd79350967f41bace54db896c37cad10f44108491e6d22e09c30d1387a8e9a108b2998e52a36796cf786775a4b687c34a370d9e655cc117e39499e533ce2beb25a428e1431934430ecb3ae536982e75f5c294419559b29d76586558639ac123d941024809609412013d474fa86365a4c5185d50c46caca25c14d7b59ad4ab9ba4898a12a27143af698b⟩
def b613:Cert (0x10200105000000400000000000000000,0x420440400400000000000000000000):=⟨k 9 7 12 0x6c374a39cc8240aebc5230ad5315ea7a6c9c49a1c60415d034fab54f1ef35d3b5c323b4e5e613903748930ade69320e24ead5699ff28b3079024921a7615489a93a58008332cc0da82694c864b4b0406aa4b2ba5220332181296a88e34d56c500dcf8c60d312d4b⟩
def b614:Cert (0x10201104000000400000000000000000,0x420441400400000000000000000000):=⟨k 9 5 8 0x52ab0dc2918e315205ce180550dc8e3563dce023b2a97135cb29198d3⟩
def b615:Cert (0x11200104000000400000000000000000,0x421441400400000000000000000000):=⟨k 9 5 7 0x89a58047b1971720422fce9c484371eab0306a0cc12e58d3⟩
def b616:Cert (0x10200104000000400000000000000000,0x1421441400400000000000000000000):=⟨k 9 8 14 0x9a7404b9799f27e04d2e09634f4c5683006b9724d08e475be7b4ee502834d081224d2e3181224eaf3cb4dae5e9d7760ea4240a60ce06e5029677031d75b94d56ae4b3614c69e56cba01b95ee055ebc9279e32ceda75ab293cc69b962a15ec999f1a1393026290232a9712651ad7204ec7ab64091c8db5c819bcdb6891ab5c81371b660bb9371f30cb1aa419973c6b914f8dd69d329c8098d331a0db4ce44224d10b3a3425e31cb53b3ea973d551ad455be44bb8c19aa469af8ade9866f819b279b4f855b8152e3535cc568594dd3672e5976a786566fa4440ccc603⟩
def b617:Cert (0x4000210104000000400000000000000000,0x10420440400400000000000000000000):=⟨k 9 7 11 0xbc8c6d22254de6d90db1594d9e7e314e50aaa4b9d8064d3d5b3973a8c2eb6ae52c729b3ce56dd4562ad5fd7ab5a9e1af254609e406a2b3e00cb6d97074faaf2ba6a6d9c04c6cd8e88b9e3d5e293b865a5db2b8d2ecbb2781e5dd03325d2ef9c1e3fa1a663⟩
def b618:Cert (0x400000210104000000400000000000000000,0x4010420440400400000000000000000000):=⟨k 9 7 11 0xa4a99840b8a4157afeaf5ca98a8576a2262b65b0f99ea90bbadab55a3cc2975a1a754a12f23438e69aad4bdc4855a34feb7595b74c3b9a658a91ef374386afd468e0b3614d54af1a18c0996d35b235f61ba23e52a05119da98ac91522b0c8921603⟩
def b619:Cert (0x4000000000210104000000400000000000000000,0x404010420440400400000000000000000000):=⟨k 9 6 12 0x66d0a3502d1260fac031c14144ba1654c3201abd91b85cb0cae2405315eef22052e61740cc32e082a80d0b75bf5a41a663⟩
def b620:Cert (0x210104000000400000000000000000,0x4000404010420440400400000000000000000000):=⟨k 9 8 14 0x1b3691a0cd32aedbd1860b57151a6f5cc8c7eb45ca9ae50f19b0029128cf2c86fb3bbe24284cc86a0cc849ca850b88726370d9b24caab61865a961828b5d1b18d192dcb0ee968598fd345cb6b53f4f8da6890d08b8aecd1721a5c6e6c329a6321a43f2b4a2f7d8b9853d52cfcf088cb3aeeb652cd1415cc88abbb35de8536bb05301b0931b86ce16e1d775b0c94a9c3810b69a944a34c97e9a3d5fafa48dd52f702b64789219a528488576c69dcc952f129040690385b9a4579e486eaa4eeb31833⟩
def b621:Cert (0x200114000000400000000000000000,0x10430440400400000000000000000000):=⟨k 9 8 18 0x39a3dd44f7054fb3a59464e71a023a896c35c9e4d9804b7e0d000110bf4d83241e7f4cf32ce520126ea5cb3ca74b4065832a46eb2b9cc0552379ad7f9dd56b881980c6b152a026a35d56b448f1bf3953c9575971896e92e1e736cf3c7496ac0855e70f3942413c59831a66335151abad72e7d26a97e0d0cf3cf1aa5f9bcd4695ec42e191d094ce0cca6b8cac09ca4e867bce56378100675ba73bb672b999248855f664634ab4a84b156af1e973ad18df9be713cccb8f9d0647cad655b1009b9395123884493c73f56ea0786ef81a16bad38c6bc4adee04b85a601b8aad5d634d8b⟩
def b622:Cert (0x200104010000400000000000000000,0x10430450400400000000000000000000):=⟨k 9 8 13 0x1296bef32b24ba2a357e344c85429b65a9f80277b409e0ebc9a15cc6c9332257ae636499533a950afd4328acae69ba6f375de669b5fa4a5aa4722aed7f8db204dc9fad85a0a9f71cdbdc73a7c027a46a0a62a25dc9a1a9ca7a980e9346a1a62a25a2c857b27a9f3d4fe85b4cbce6f973e8e66c9418097e9bae03a74b4aac865866cafa55cc6afc663b2ec17553a6b36eb33e6df00472729d067cad0b⟩
def b623:Cert (0x10000000280104000000400000000000000000,0x10430450410400000000000000000000):=⟨k 9 7 10 0x15c9799ae7962f6873678a01bad3bd8acb21ce4f3b5a4df1cd1b6b100c36f9c962bfad2bec9663bc322441820bb174a14e4dd42f72c09f66ef2a12c5e55626982fd151cb758a7263b64f3cf1654fa62c4b⟩
def b624:Cert (0x280104000000400000000000000000,0x10000010430450410400000000000000000000):=⟨k 9 8 13 0xb23b7e819f640397992cb90530cfd1539a6e449b25c169531ca50951e24aa0a63b62ba9a08eaa25a530e168e76bd6c013fa0a60ac35490a3d6854dcb69bf415e29c9de40ff58b719456086d6ebb7c53023d963b469ea42b6f02675e560ad405dab1cad49b54d68ab75a77b1597993a62027d99a5a69e1f25569f5e2c829f666964c312e732b7ea73342cd8539cfd30e794a77d9f6b4ad26aadfac2bf66bbe2b7c6b4149a68cf292436b3ac699d3⟩
def b625:Cert (0x1000202104000000400000000000000000,0x104b0450410400000000000000000000):=⟨k 9 7 12 0x16da4973a495781d56f4a12e06967c9cb2e38fd5cf3ce0cb804f5680df1a4dd16583006ea299e7a31375b93d295fcb6b21faf704bc849a47ecc8c57fbed2d013a5d92ed0799a76b16c0fcb4db74c4ad207a5ee76beac8768136196d6a32d968414baf2b⟩
def b626:Cert (0x202104000000400000000000000000,0x10104b0450410400000000000000000000):=⟨k 9 8 15 0x44a6c57d5dfd9b2f698f937680685013eb0a674e06c92533cfe9d6f5385a0775b65ca7eb8add69f381a5461d5f7b86c90f5c56ce6c91f58538a6b90ae5368ff3f6becdcda2050099a5ebd76b2d879584dbad5fa01b514ed377badb2ed2c0b3450b69e78c97eb47a819213cfeb6bdced00ce9b2d94a74869ede5b46b94ddad96cbfa61e5675e4d73e2b9d49356edf95a4d2a67c84a8e4ca5c02f95aa481d30a7296bfc7d124a8038adc9ca56695301b871203359a54726a94a20028f72200db83cad0b⟩
def b627:Cert (0x200106000000400000000000000000,0x104b2450410400000000000000000000):=⟨k 9 8 16 0xccb6d60e483cc933c0534ef726dbeae5e658b41f668f400c63dc9134d8e59336dae4934ebccb0ec799c1c5387017725a2c14ce75d900e5b918ac64a85a5f0867542bb1f65cf91be4c59a80d2f95be45593371ce749340ced77972fb40321de7ef7501e24a89bad625e25d7bbe8ba31cae03afb2e58d33a62925061afde02ce15f11503895de4010df3997220b015b6d7224d13ecad6c193e534d2b7192a5e410b258bfef0025996eb62888edb76ace0bf515a560bf5233c8640f15fd096aad7e93ebd44be83ad5749f4e58644be89a60ae4c32b92e510502bdadc61949a431242f73f434f2b⟩
def b628:Cert (0x200184004000400000000000000000,0x104b2452410400000000000000000000):=⟨k 9 6 9 0xbc9d1cfdcc54f0ebdcc534d72f2b94953290b3486d7a7756792dd7d6d44ba009d2df1a073ba2eb3a663⟩
def b629:Cert (0x200184000000400000000000000000,0x104b2452414400000000000000000000):=⟨k 9 8 16 0x3a680d629e60358849bae8fb39467359e7993085e3accb169c99661bcb1684985739259aee42505cacc615c8ff6ee619913992b539ce679cad6a5a2ac95a80457b99e1dec4aa45d1699ece82b9598ecba5b3c748081dd683cb5ec4d9ca01b9342c87d924b904dfbccfea31659b9c8afd6c3d5ba05710ce26a720b6fd659df3fd1d305facacc7e95a1ad8db6857cadabd56afa1531ee7eb2b9e62b7ce03ea2becfa40656676ce5796e9c1a1695da5818d606419213cdcbecb02ccd47598dcccf362d720dedb62d12413b4b97743b74fe2e8e9bad73e56636c8571533d69924c8c58dc9813⟩
def b630:Cert (0x200104000000400000000000000000,0x104b24d2410400000000000000000000):=⟨k 9 8 12 0x793c97315aa9e2c52e7b0307415d96e955ee1d734a2c9334627498c699276b9334e2b04ebe521719c3bad507bc8d91b838b1ad2bc4f1495579fcdcc0a4d5492e46e7e37084c81e65c8609f62a55c3345a972035ccd3423a057264a74ca318574a2b586b376b290b95b0b4064bf5a377850e9f6404d0cb81b340a48cadcb5490b3ca68960fac0767078f68eb5490050adc9c5763⟩
def b631:Cert (0x4200110001000400000000000000000,0x420444400400000000000000000000):=⟨k 9 7 14 0x18a04e02f64c5410977b42685f7cd16dbc1715e0cb4da0415237c94fb04c82de6c8f19a5397ce2b99aa4938ea9966cdf815fe4d835de40bce6aa80698bc513a0c5b1ce4c9f9e35279b4dbe8ace523304f488b788cb1ae06982fc39067e5943acd66827f0f4fccab⟩
def b632:Cert (0x4200110010000400000000000000000,0x420444401400000000000000000000):=⟨k 9 7 10 0x56bab9ec9ead6a60dd2216eab7ba8d6e04734f568c63c89f49ba89ec8d5db336db1c663151a75c686b5aaad2937ad36b572239f94a8f699eea8ed4d6bcdb9c6248fc78a50d857fe46b466a6199a95e1c5aeacf3a149813⟩
def b633:Cert (0x4200110000000400000000000000000,0x420444411400000000000000000000):=⟨k 9 8 13 0xd5eaf355d0609249abd693d2d01b3cdae9e679b4e8c3135c99ccb352afab91a6dd59d52375524932d41a64ab478bd764882e6a495bf460cb36779f0ab5eb753180d62ceb12fb2f90a902579d532c0be66399025d933c0bce649a26cee429f8f19a72b44bd40b90631502fcc8deb2add59360aab3e391eaf24ab02d49d2bdf45042403689c6c58d7aaa5f73d79f16b956bc6b35b3c5410e5ebfaeb3e72a5be284bc1aead5a662beb02e862ab404d911a5cd98ad0e2d3a824eb406c719f3a4c109364cb913cf7c2a527a315a2bc92ac0b754a635b26c52f2499c16559b794a9eb02e7307ce4899aa02adc7d5813⟩
def b634:Cert (0x14200100040000400000000000000000,0x420454400400000000000000000000):=⟨k 9 7 14 0x2926c3970658e519b58a5f9b64e89395d86c324d8cb6995187cce8c6a301b614e1f22e1d76da5a2775dbaccbf4e57eda65fa60ac3795c90c36768e829d938454a8060a03e7494065fa60651d60cf368cd32f68e9f9e355007cf6206532db3247e685e6d3e007e76d0a651d623⟩
def b635:Cert (0x14200100000000400000000000000000,0x420454440400000000000000000000):=⟨k 9 8 16 0x99b4c99ea6d5e29fb96d6e172872b53e526e0cc7369f8ac56893f10ba5722e3576483314fb73a118a5f874296ae2b7a6a91a7e50e51ab3971d274b4ec9aed1a64d82e50da9aa732fcd0bca60339a3540b2fcc128c90498ac6b152a0bd2d79d6fcd76d0eebf182c8217912c920c821ad334314ad1c7a5c35303a1653fac268803a90b34b63060288c6bd512c52b5bc09ab4faf56830400fc50c55aaebf2ad7fa406d4f7344eebaf4d20ad716cd66bd00623548d78df998c521dcce298afafc053f4da48e04e3bc91d69c100d5af602806f882df99640693032e5ad3a54ab1967ca0b1af6b⟩
def b636:Cert (0x4200180010000400000000000000000,0x10420454400400000000000000000000):=⟨k 9 7 13 0xd53382715899960be22b6ce55970db24323a31a5e6648e8c233ccc919e75a34c6c4ec6e9aa123a7cbd5021d6a36eb782cd1331ad315c65e4e9abf039d01b64f7255e4865a5b1006d93a02705cad749d649b4d8aad011887cf3395992a7243a8ae810dba26e496655ff152bd2cc6f580d7201ae534e16cd7d25a6ca52dd603a5f272baf1e650653d62be0eb98d0b⟩
def b637:Cert (0x4200180040000400000000000000000,0x10420454410400000000000000000000):=⟨k 9 6 11 0x848324f15a15c1ba0e57cb84933c9b40f81472c26de63efa376bcdaaa8c3e799dac29e56b99620d29224c93134373cc9320b85ca4ac799925a72ae3490e0cccb⟩
def b638:Cert (0x4200180000000400000000000000000,0x10420454450400000000000000000000):=⟨k 9 8 13 0x4e7c2d2e6cef4036cb65ca2bcc8712bbcae629ae4cb5ce566b677a424ac06ab5cf8cfa01230aef2b98bfebc480ef2b780166438491d49e674f0adcb1739f2f521454058e6dbded33dcd1a887399eed5b57b5a98a2b09a6587339b6495ca6ae97c8eba0b01b72b8add41b98e96c2d2720cccb01e64cfca75f1398ac19d299eb4c154963918d67963cf263da4cd87a6ae560a28926328f5dd7d6ab6552b8af1c2418672a00e7375f79a9252bf1f64ef8ae89b256bde4a819b260b01a244074e5638a77b6576ba55af61922482feb952ff8331895e35cad59c2f0199743⟩
def b639:Cert (0x4280100010000400000000000000000,0x104204d4400400000000000000000000):=⟨k 9 7 11 0x356889a013102e7cc36e8d3ae0695046d586d3a1007a1b4d52692972d3824ad331aa42928331e5abb1286aae129abf18ac15170cc1ee256910bffe45588dd436e73f1a8e15ebb94ad32c73a0724db6c1361939654e48d9bae2b⟩
def b640:Cert (0x4280100000010400000000000000000,0x104204d4410400000000000000000000):=⟨k 9 6 10 0xd99c9d64985fa32d2bc4df231599f1b2200739f00015462ce17c06dfaee9b3750be0a980c2b65be7fac40743⟩
def b641:Cert (0x400004280100000000400000000000000000,0x104204d4410410000000000000000000):=⟨k 9 6 10 0x1a6e20c01b4d3e6a9164ad0ad5528f995ee988099964910a34ca914eca82960b46735c1f7324ac09853⟩
def b642:Cert (0x10004280100000000400000000000000000,0x4000104204d4410410000000000000000000):=⟨k 9 7 11 0x354382ae7902aac9d62a5615b28b34ca935186d348b1482a2598d52941921b56a93e673789aaf85504a301ded3c98d968572a25fe3249f0337de0959f928f72cb419e4636cd82a603a1c0d9244d05318f092a39617ec66cfe31bacd04b019b0d518cc3305de9e5d7f52f3ab3fe33c829813⟩
def b643:Cert (0x4280100000000400000000000000000,0x4100104204d4410410000000000000000000):=⟨k 9 8 13 0xd52a7027b0df0158aa90580a15c8c397dd15366eac49cb9693fa955a4f34ad4695182cc03d5b213e93cd8e039a37db3406e7cc0986dbafbcf2979e74604fc0cd6afe019e5cd9aa159ae501964c07431555caf2158aa35ba26aab5e08a9c05387a9fcd2d1e351ea89faa2c520918d5241abd5a279f30524bd79a5134c8b14814c1559b90389619e2038b35278d4739501ce52d7ca7ebc1aa324bad56697f8e069dfaa632a06d7a19603a19d3⟩
def b644:Cert (0x4202100040000400000000000000000,0x104a04d4400400000000000000000000):=⟨k 9 7 11 0x2d327a07af5806c400ce1324e26e81a000ad0f99b1cb1cb9f899263931bf38595b23536b2da942e1f7f4b96d614f2bb4a6d7ae5c4da6365a1a068f814e065b4521593219ecd002d036623⟩
def b645:Cert (0x4202100100000400000000000000000,0x104a04d4440400000000000000000000):=⟨k 9 7 12 0x436ea532475965b89431a0b4ad7b0e5fe5684cc86c72ea8b3af993a5aecb45eab24060cf54ebd42f022ae03dab1c53955a01fc3f3a9be7d4c53298ca83ce93592a6593180e9359d2d4623⟩
def b646:Cert (0x4202100000000400000000000000000,0x104a04d4540400000000000000000000):=⟨k 9 8 14 0x4e5ab6a163e2b656251fa95e0494355a6033aeca540c49b23455a16d6add62b01c5384a9c065609b219a7c70466bb5991a2aec8dfb4438acd46fda91c6df1145df984093b455a8ef2a36bd20c318274822f42da8a693546574b54e852a631180c2bfca4d0ee934af628afd62994200695ce54643798014e158b3d5b4c7c3085ab23ac8f78e3128d97d85480d83474ac3e564e900801c5625a4d34b33d28480f109052a715c2d75f054f28a342c4e5fb5ca977723185779511cf269262b428594e9d10c7b575bf3⟩
def b647:Cert (0x10004200102000000400000000000000000,0x104a24d4400400000000000000000000):=⟨k 9 7 13 0x12b407a414e9a05213036b2dd1b814d29da68b8e68aa483b71286c8501458f3acd64abbd03214d29e962b45345a28d1b3aae569d692a90ab495b2a9e556b7e7792219e4abc9b3a251b0736252d6030aef349839b0a982ad7a8d663bc909a7790397281051c2d02014fcb⟩
def b648:Cert (0x4200102000000400000000000000000,0x100104a24d4400400000000000000000000):=⟨k 9 8 15 0x850034e396da59985729b49d72e76973e5274ccb06516136892984d21ba590dd22e66cd7695ea4ef20dc3275cb9f960d5128935429089c2a972c95f548095a52e984d8ee97905134c17c384c892d659518175b4c8d4e9f2d3a1539cfe62f8a6f5b64e9a40cc6bacbf0bbacd62500cfcb266434c8abbf0efa4b9767d4189126801a50fca2dd56808998a5f8a4c12e29cef155083358a1e4486580df815835ff225106d0a457ca14e5dae29aad7e7e5d8ed20c427a84a814a802c998a76af3b4035145ca4a8c514140cc16d7694be2f51f96bb4f3b590d3272e61051b6629400c2b849518a72658a429c2428a34a66342864840b546a4f2b⟩
def b649:Cert (0x4200100010000400000000000000000,0x104a24d6400400000000000000000000):=⟨k 9 7 13 0xd6494b9aad30db3fa4f2e056198afe5e2713b514e5344c7369b549b94adb21786d30a4cd619ff3b2767d85306424e333fb0bcd619e96d3749e0cf42da2c9918d89ee799414bc33472b4b6c500986d9fd14838569b74b95b1cc1ca8279623c484aa575986096ca6c862506b95ca3d212e4c7091af550f2e0a68bdae3207027b3401001a55a8c2b31a654141852683⟩
def b650:Cert (0x4200100000000400000000000000000,0x104a24d6410400000000000000000000):=⟨k 9 8 14 0x995381d282f05ba6cad41e882b074b0511e58d76942da8ae191ab23134691960aaa35e414cc1928421181301b1c5510c4f2027204b2cc72b6c223f2fd46f00a1682ba198dda2da659672b31a0047a016cb9509619020cad3a180d02aa25e7926eab45e3e5956b41ae97422ad12b4034a4f721dfb34374990856551461344350cf4250030ac8765d655670a65b2d32ba41b64b85440eb3ca801d9f60ec902d69880f2dd68b26eab005a4eb051182996158d7881cf9534f89465ca50635692a5d1d625f657217957018e44ef5d0e2b⟩
def b651:Cert (0x240110010000400000000000000000,0x4420444400400000000000000000000):=⟨k 9 7 11 0xeae2d3a1451a92a6ae49db76d9fe649e9fae092f6c7a15394f5751b0713bd37adb27459af4ce61ce4c93f566111d64253557a3530e6d3f5f5f62011db6cc6790a43fd78829a9b834956b9eaf2b⟩
def b652:Cert (0x240110000000400000000000000000,0x4420444410400000000000000000000):=⟨k 9 8 13 0x959532f0303f5638dcd9b65726780f5568ce247aeadb2c741af58288cd9b8e96e2e113255f16ea085f256382326a37c45411ae0a206e5581639b08b05f8be22c57c37d42b75a6cc3855c8c105eb4024025cd50574a8041b3a2718d6ea671260252a7adb227257acd9ba80f1666265c64078b83b9a64558d7596643cccb98000b351a2ba81d0029b3526d9849b382dd528ea05e2d51560c6b5ce51809b0249ebeac098ad023815b67027495012a37047831add54ba0e1c00934a0d870e07adb2c726eb520a07448b2588cd9bae8c4b⟩
def b653:Cert (0x400000240100010000400000000000000000,0x4420454400400000000000000000000):=⟨k 9 7 14 0x6aa1c51166c6197085e26c16efd6ebfcb73f2dc8ac06c720f74926958e16bd74424c32a48668cc6c24c6f914e0e2b15a15cc00d221723158a84b233480562cc1a1744f9b1ed67b406c648457960ff9bedc3fb30cd9fe6e0e069b5cf59b61a07f992d0623⟩
def b654:Cert (0x1000240100010000400000000000000000,0x400004420454400400000000000000000000):=⟨k 9 7 14 0x1092c96508ea0744fe8fb4b90369b902dcd219ba435deba9c27e9b2696069744de9f6d7a7d0b2dcee5132a75dd72a5d3faf0c911ce55b91a6a5aa8e74bb1d13926a9dafe7b4d109bf69da6e3b0ab6772ccb01b8101321ee7a0a6ed7eac91a6a59d3f5a2e744206bbef459a2724c13a56db7db458b4ca8903da623⟩
def b655:Cert (0x250100010000400000000000000000,0x401004420454400400000000000000000000):=⟨k 9 6 10 0x2d26fa5254b24fb6dd64b072e7a42bdd675ead6a1f7b9b158315e48a372e1259d0a64aa7f88ac13a0f995332⟩
def b656:Cert (0x100000000240100010000400000000000000000,0x401004430454400400000000000000000000):=⟨k 9 6 13 0x64e960b06569f572baea72b44ce854e55eb99a7b47b62b779db0f6f125e640cc73c86995357836c9bc0cfe65ab3e62a54a32542c7234ea2cf6b7542b4d99d2fb59f1d4f9a45199623⟩
def b657:Cert (0x240100010000400000000000000000,0x100401004430454400400000000000000000000):=⟨k 9 8 14 0xea944afca9324a4d727a2a66583d5dc89d49158d14b0da74f5d5928268b25b0e5eedd204fb736516ea643da155bb4a0e40e564b4a08cb225f4480aff911bd64ad950233ade9d2c08e0a8d1cb7a3a18ef8d50a6e7e67d5296db05c9e988cea2badae79d28e13747459a2342fb6b9167c4e858bd332c83729f5ba495b6fd649e9e274baf5116dbf510f4ca986dba32edbd5de864233af134887a6f5db3⟩
def b658:Cert (0x250100000000400000000000000000,0x4420454410400000000000000000000):=⟨k 9 8 17 0xbcd6608d5808de8062a6ce6ee55901a8c152ba510ef247526cb83281b441f356627df1ca6add62b21557910c301ba9b301025aad462b7002c96e31606ce4635b2ad0a8165547a8d058aca9c2968982a9114a4d544483666aa2462e4092a715e0c4b75839254b84964a88b1d705f2dd2c077ab3c649a2e25aa55c588e66907551865c61ccd580dfd46cca22acf13e7230ad46fd02b13e8c78dd3d03211a13bd033a8c349e4d06e135eb3af1ca7a01ab1ab1cb1cc59e8972f5aab8cb3629e610beeaae38483092232ad4709c4cf71b52798130db9433b026fc2cf0c56587a4e06b9032d223538a7151fd456758d3⟩
def b659:Cert (0x400000240180000000400000000000000000,0x4430454410400000000000000000000):=⟨k 9 7 13 0x2e4c394242f5204d7a1aecb332404c7689730f5d4cdf78933bd34db22024ff9e24a9e56705ebfcd4e7a64d72c80934da0df12ccf1374e018f4b1dbe7ca603d660e982b1da695fcc004049b934d31e8dd64e17b2d96a47da94060d7c902783⟩
def b660:Cert (0x240180000000400000000000000000,0x400004430454410400000000000000000000):=⟨k 9 8 14 0x126a915784b905324dd7083832ae392a05248f5fa548001b3f9609da41b0fb3b7baa71ab2cc7c511580ebc4e8f1b41340bd28b14834d4b319d301a80ab8addaee4043b2850936184d92266c3731689209984cd86f5da40ba67c28d583b43304a3567d3b4a10a6c9c4575951e53bce254106e480372d26e6469a88a1502e83c075c5309ad36cfe5ca5072b4a0cc49b1e96ae4af654143441294764099d619203454e16950939a654e04ea75983ec5949372cf690520d04d7395581a1628c26d11c80998ccb⟩
def b661:Cert (0x4000002c0100000000400000000000000000,0x44304d4410400000000000000000000):=⟨k 9 6 10 0x2260952b09ab9c09586d9271a332fc689fc8168bf56155de4cb06391213d134d127198e06eae326865c61c92026ea27b87521d96a4418a886a05f64a3538e404f6b⟩
def b662:Cert (0x4000000002c0100000000400000000000000000,0x4000044304d4410400000000000000000000):=⟨k 9 6 10 0x2a6a978b3521031bf4eae0c625924432df3b812e08d4e859a8c26c2d15439903331e20c3ac09b4d84c69d7b44365323bdc6a2cbaca06398da75622a486758d3⟩
def b663:Cert (0x2c0100000000400000000000000000,0x4004000044304d4410400000000000000000000):=⟨k 9 8 14 0x65a400256d157b4c10b196cb3ada6a2f5cc00e96c8324300ad16602b7da2cf6b54853d7922a429ebc928b19af5c1924c1e8d1efacafc6381b25332ccd2002f12524970b606a954a9300c3bcb00666ce14004d0261348f6582a4d07637d9d5c1ba3d496e8833b6eb737a68a4d21c55d639affaa62b56100a79342915b4a1f6a89e744ceb118ac5070829172e715f067fa0185703454c7f40b3c057a69cfa8ac4ba5b3d660b71190e3816689d41e5c35b1880ad468ba093e4247182d45bf47590c92a3b2e96e80c9240d4e7d1d7db4197df09b44cc6eae2c4139604ccb⟩
def b664:Cert (0x240102000000400000000000000000,0x44b04d4410400000000000000000000):=⟨k 9 8 15 0x1994013706ab52fd180952f0ce01af46532cb9e0c53b026d866c897328351ab3cc9501b0818603da29b873ae29c20c04b881eb49b02a856a0d86abb463054ae9579c19d674f3224310a2589fa4acc20c26c04389396b11cb3163ac852160ccb85a247a306b1c61034be13581a93a9a3cc1a287474a06ca9475a53150094822217f41895864080096b575a46ccf29477c2ed7f941d8d9225e246ccd52f5a3640fcbd1a25c4a706b2992af675922724c5b187533cb3ed460836030ac460a0bb4434ca575180d55003494dc624b9527250a06b94a78133b5e5a570a97a660e03da0af2b⟩
def b665:Cert (0x240100000000400000000000000000,0x44b04d6410400000000000000000000):=⟨k 9 8 14 0x8cba80d0749425fe6890ea4c86fb7e6681269550d64348759e5400eb1120d6941582ea344a52704081d2815ce64906cc2ba526f2c6e05529b3440e64e972e06692bdd681790a4c05658e2772e8bc5a17d2ed2c18d70829f2060970a8009cd9e0acf96032c4b15a15885f89569524358cd52e8314a903225c2b32f6886d9400a75ff98014466cc4fb2a5052b2cc83678d17806b0c9a4af1ad49c5763⟩
def b666:Cert (0x204100000000440000000000000000,0x4460444400400000000000000000000):=⟨k 9 8 14 0x4e429b4743b428a36816c84a845708d412f34007b42cf9609ca03149d68ce299a6ca78293186432ace872a55dea8fdb7d76b83059a918c07090a45674391abcd0167b588cd237890540d0be84560a60d54e15aad13c2acb522aa912b5215d0d4b354bf88a86a6a95810905779718b332cd2378512452e4679d056a45192469d974c8a69575678bd00e8684c3684d0a60a6dde9b2d54e8cd9ea35fa8528a003318a80056498c6b35ecd07a30ca86ce2695741bd6d91bcd42fdcd0c06238501a35891a8d33ac8b⟩
def b667:Cert (0x204100000004400000000000000000,0x4460444400400040000000000000000):=⟨k 9 7 13 0x3654e4a75ccb6b89aacda8a32b2ed2c72a59656eb42f44bf0c880d6a714ed67346926e50d351659d6296abda29b67b594db2c462a2dd4844891ad420d2211b434cf69a44233b2cc72bf93a0de8cd8b3db0475f73147c3a11c2bf329afc5084deb⟩
def b668:Cert (0x204100000000400400000000000000,0x4460444400404040000000000000000):=⟨k 9 8 13 0x4489f11a3577914ee686233adafeb97684e031cd9d4a26a33653aecbdcd1c4eb4ace9369a869d65196598d76da509da6298ad83890ab985da14c8b44c1d01d22d923f311bd7cbf4d962f131ce72aeb1cd8a91bcf1aedd968a0d46316d45ee59849a3b4818c460341a9cfa0afd961987afe9ce4e698f2f9c8b705b1c533da676232f94c8a8a94a53c528ccc62329b4109ee7ebb215400645833ecaed8a1a6d689d0d0c6b031a7590e2acbbcd9316935c876ed1d7ca231db418b0182222f7e02916f59d3⟩
def b669:Cert (0x204100000000400004000000000000,0x4460444400404040400000000000000):=⟨k 9 8 16 0x893bd76c563453c28d0c67358b8542f14223a7af32746112f580ef367162314acb74b9efdf6bcda64fcfa14d9600f6ed6898a1a3d7b66d7d0aa88a04e13688765e0dfa019d7797e7d7640629dacf6e179e416d596e5f2c50b0928cd8be524d961b406231cd1ecfca2cd190a778822deb3a62936227ebde5972c559d4a1509c291794e148b49a0d53911f3853e502a293130306a23351bd45e6864580d126703a254764c465833⟩
def b670:Cert (0x4000000204100000000400000000000000000,0x4460444400404040404000000000000):=⟨k 9 8 14 0x76b658b41a44a725161929596f4e17f6d967b442106bde68931a4db090484debada65cac339b4762c41885a04580cd3a0d83567a8223553b10a6cb26dc2d0b21a22ca70a4504c76b1196297a42c933da8c52a198bca918faf948b018d6d1343135420882689b3a13298d66a85c4692168217ca695e284a3a28b30295972b042b0484d470922cf9c2d9311978b54a421736739825261cac2298258e6188cb653388ce6855050e08b01db3⟩
def b671:Cert (0x204100000000400000000000000000,0x4000004460444400404040404000000000000):=⟨k 9 8 15 0x33263628ebb3c93b5825f84477a8cf6e04631689d126c37cba462597734ef62da8ac3688c064b69166fc221da5ffd1cac2d46645dcd1305f288deb74911a513a7e6836864414d26bf22884853bdf8458d314824eb25dac545ba9196293648da8a765da4c21744e88b248979114deb49a936c98a4f6ed765aed1661f6f0a689b20d1d69f1406daecc332b2f68122c46607e190533aed27b70bcf20b6acb72c768b080ed466c5b2914f2d24058fc2281a260b7ad76aeda3bd61b406293a01658a48290b1f9b588ce9db3⟩
def b672:Cert (0x40200100050000400000000000000000,0x4464444400400000000000000000000):=⟨k 9 7 15 0x7552eb4ea7cad12b1490653263ca4a57eba920acee9a921806b3ab0444db81b29972a654ac88e49c3c901e62a93c54acb764a6792136c46790a4a155a4aee60aaced37535867af0ac6624c9334945a62a935a4ad1aaba499d64af22c12e3046d9e29cc53c7c938c9332bc1c2a31471a57570a9dd13acaec705e290655bc49798dd55b8d11249c2dba427e3⟩
def b673:Cert (0x40210100040000400000000000000000,0x4464444410400000000000000000000):=⟨k 9 8 15 0xdc96d4be798ad5cf577341835d2871f6891550ff6913d1a8da0eb589a5704fd488a5e154b9b335b246506635ae442e5a944f1a8a4e9688410e5324a2a1a570b419d5936e974fe0490407b824927937ebe5019d2b37205cbac26857cadd6a82211e9389a0c920821bccc33e0cf35149a8d6a2af12e6acc72b9ace8c41571348f626f92e70a4319b8c130c9b02aebf5067433ad1284626a26c928789bbe288911c909b603⟩
def b674:Cert (0x40200110040000400000000000000000,0x4474444410400000000000000000000):=⟨k 9 7 16 0xb6baa939ce52d383e6aa24860f1c3ac169902f660345a2f2e5b700050b40545c58344b44a014968a8cdd56bd138c6b155afeb24a4e194a05a0cd6fa6ef8a72931ca68e2315a6b46b755268c56e93cda037500acd866cf944e80561bad2c79475d2d2ad38d75512432725ce281ae64bacc1654b5ee68110f9192ac07aaeba3aa928005a6601538fab⟩
def b675:Cert (0x40200180040000400000000000000000,0x4474454410400000000000000000000):=⟨k 9 8 12 0x94c9ee56962f26c1e4b56e90675ce7b887926c905bf4d182dee77463f4dd491ca95c8e9abccdb2789b649a70f9d2b24187c72ce9462b64f720a673546ad1c4f3a5d1c4dfa003a126435c8a6e0c99620b61c530506e61009099e9bbf76b33b48329761358b818660a0053960ab715b1070a9582d9994c030c33004925cd613519abcd94d35ac0c6d3b498066acd3357929d207240cca643707518e63e9d2a772583d56d34cde7d4073b498500ccf9aab1d33a18e0cc064358fe951983af2b⟩
def b676:Cert (0x40200100040000400000000000000000,0x44744d4410400000000000000000000):=⟨k 9 8 12 0xe50af2931a2d4679c53442947302324c0cac76f82536fa4c534ba3ca62b7cf64192ad8959bcdd0209b00e6ba513e81223978881e297e283053e65f03e4f10d783053e626492f01eccb6a0e952835cd64364b25cb5c88c1b13109715a643eca826e743511c13fcf77d02411edc07fb6e80667018c94d6dd68ba3ca63584d925af448b0cc9883c40f73cc6b13c707880cd9a33⟩
def b677:Cert (0x40200100010004400000000000000000,0x4464444440400000000000000000000):=⟨k 9 6 12 0x1caaa6759a85fed1a4cdb1db3952209244168de6a4e33cdf7be9079ae60844d19fd3354e44a4d929364d6ab20c7a4cc6cd50de6358a4cf7edde7a429a67b484db5ad73a266c16a3⟩
def b678:Cert (0x40200100000004400000000000000000,0x4464444450400000000000000000000):=⟨k 9 8 16 0x5a4a8c15b9d1ed1a95460b3aaabb98a4536415631da343926df2e8fabe50ad2aa167031c8d591eda1dd72a2c82ce98a4e80c94e80ce816614352a2c82f36c8ef362916f61190a7b429ab29a051565f5779d41ab345aa285ba3076b50a679c575794e16d262c63921a30f998d8a50601120570bd7d963960d514a0599d7958a6818d3a8ac56e021c217a33cdbca8340d6e5425704eb21494758b3119a4805eca8e5365baf4bdcd31a67bde6cb234ba38329db32536639ba318d66ac4b43cc66f28739a0347122cb9acf6ca811108f8a4146a4e66ab14ecb44704cb64615d27284da14f9d24eba1a13⟩
def b679:Cert (0x400000040200100010000440000000000000000,0x4464444440404000000000000000000):=⟨k 9 6 8 0x1adc4a820da26690a2ad9e29ed2afa9d42b55a9598df245c6b733434e49929ad4063bc526619227571543⟩
def b680:Cert (0x40200100010000440000000000000000,0x400000004464444440404000000000000000000):=⟨k 9 8 15 0x56850a913abe614de2e1581d106c72cc823a24a576ccd24dec20c135f94a1198c95f25dd84d62b52f11c9385b745472307484fa6d937914a94ad18c6acf6d8ea5bf154b9568e52218256d4e8649a221045651be014fb0c7254744b8cf2b1f234dab953a20c978e528899528d52449115aad9e52e524427791cd8c474322eb5ec4b4ba98c7ba35a86d4ca6e9354b12d9c674bdb24645fa6e819ea92cb383a9cb95f61b18735bd3470fd4534e9af511444f4e14a6a1641b15ac42a6bc890a2ad9e281ca892c4e9305c729422256d3c1be49be072cc653642131491068f9626aa5494192a1a6d5e2e44da2ba1fd3⟩
def b681:Cert (0x140200100000000440000000000000000,0x4464444450404000000000000000000):=⟨k 9 7 13 0xa91aa117e2ef2cf14eb546ebddc18358916d1a6396a320d04a2a8645967bb8306fc4dbd12d04bf4890429c2b4674b4a94e34eac423c69acd22a1f578e2a34a09a35a2469ca47214c66833a1a13⟩
def b682:Cert (0x40200100000040440000000000000000,0x104464444450404000000000000000000):=⟨k 9 7 15 0x3515a243515ce4881424d58a8eb6886182d10631661b589a942118466393daa4518d7565961793546625cd7793591e6d7af6c55a631af66bd730a322ef313418fb4a9b1451ab5645e28d58d5b14d44588e6a870b0a45153435a8d6aa1a13⟩
def b683:Cert (0x40200100000000440000000000000000,0x104464444450444000000000000000000):=⟨k 9 8 13 0x9501ad0119ad0b1aa42af235a33ac85e3434a084cd68729b3e5d19ad01ac8b21b54c4a453912241834f3343ead06882244d0ef24489eaa1be719f2cd674ef3d7a30d509c89a7a779b54d0151668c34a80aa154cf68ad12c56a8e868cd48f44f733523c19c83491e05358d78b6409ec232692b85314216299a8d799a34a191735d5c13d48de2941837e8d98960b6c233a9926dfa88b39a442381a0c23d098d3acf646b23e47a4c568ad166354b44bbcc8de67d645aa456a566b488dba24c635c8c5224eb45b787c512e66579d69b76a5262b4898b51cae24c557568c8773d5c53108b14d7035556a79db1f26322d1284c69ab3⟩
def b684:Cert (0x4000040210100000000400000000000000000,0x4464444440404040000000000000000):=⟨k 9 7 13 0x2274bd48f9e62b614499bd2e0ac785354116cb406913547a5c0f948b46c9a2c04a158f092a7f4e01a7434b82cc69d1166d221a649de3550eeb99ae0d6d64299298c6bb48dfbcd12adfeb31a6aacd4723⟩
def b685:Cert (0x4000040200110000000400000000000000000,0x4474444440404040000000000000000):=⟨k 9 7 15 0x4cb2d03c8f16e88015150455392a71bcdfc857d09395c1e5cb3417a1e685f0374982ac066ae2db80fa918d6e93498c0e74ac51eed816dee8c0de2b4a9070d83ac4b84e855475634c5274793e76dfe892d596773899b2614c96ac0743⟩
def b686:Cert (0x4000050200100000000400000000000000000,0x4474454440404040000000000000000):=⟨k 9 6 11 0x549a8dff52354c243b2f7234d5bb2f6469f6646ca45a8704d946f14850945740f9c2d63e16dc74c7f575d6586378ac8fc90ecb84d9004becde60608939015d642a8603⟩
def b687:Cert (0x4000040200100000000400000000000000000,0x14474454440404040000000000000000):=⟨k 9 8 12 0x294c9b3f50a41ae428871c8d647c1d6501d45e4951852b274c3b1e0d9e657820ed506cc72833a466591be783b7474b0c1260a378d2caeb2ce0ba0ac72a7b21a417d5928f7fce962962cf6cf314d291ec68ce5eac59a3951ef69ebed3ec167634bc4f5fcb636672ac5c0e168053175f059d3444b85e8429524126600576305838e50634990bceb16629ee0e4499a8de82468cc66cf3f30c92d1a6d921260a4a35d962549b305364c5c0c523482c9404292b0c2824e082beaf2b⟩
def b688:Cert (0x400000040200100000000400400000000000000,0x4000004464444440404040000000000000000):=⟨k 9 7 14 0x3b4486952458a48a79e2429493a620a58d52cdd8a6b14d90a49b057d59274faa1665b74faa1e6e54136df994d1222e062b4681aa12d52942cca6917a31ccd06469d582e9ec42ce15f98293722e0ba54a1d1248e8c26ec13f30ac936791d16987e63ceaa14011623⟩
def b689:Cert (0x40000000040200100000000400400000000000000,0x404000004464444440404040000000000000000):=⟨k 9 8 13 0x39ac7921d1cd339cd0a6f90be4918c31c8b7461d7959ed361d0cd360575714f7685e292159d2c780a75178576324a3311c28d0b35435c2c80ad09d646f938a6b2258500d16286fea2165cd66b6c0037aa8d1d0964a17b541f14a37c9d0d322c9488d582a478a46ae66c5ea326d828d61d18c7cce964424c72391a61e90ad22f323cc47b92203ccd4a51c1659dd2fbc1bc786a0391bf3⟩
def b690:Cert (0x400000000000040200100000000400400000000000000,0x40404000004464444440404040000000000000000):=⟨k 9 7 13 0x7ca32b24941a22973d810f06aac73ab1f4dc02429b05a2dfad1f5714f069875520548cd5469912d11a64592a30832e60ad98add2284e60b2731bf3ada890a2a749c3a25498534263b5388bf11467d4cc5242aa90988fc6eb199d5e73543c1060a939aa66753bcd86dca33369be48e00162ed3836630fc6f708ecc623af2b⟩
def b691:Cert (0x40200100000000400400000000000000,0x400040404000004464444440404040000000000000000):=⟨k 9 8 13 0x21855262c85b2c6a148b15a3564453ce14686b4eacb29a45e8c868565e39427350e91bec0fcc3685181d1170315a3c20150b729d3dcd06e540d9982a8b2226e9839ad36694c17e942572344ea5493d5c5315a2cc08ceae4a8c61e564366b427e428c0e88b127d9ea4573a2c85344d89a7e30d12e493850be15f9a1657058ed31f9827e7e94af3295f99255393f3fe72a19827e6394269922e06bb518448436659a4a5f039220d7691591d623⟩
def b692:Cert (0x400000040200100000000400004000000000000,0x4000004464444440404040400000000000000):=⟨k 9 7 15 0x32d51101ce69d6193e224eb9e789e52a1d0518ac739708415d5f2c29d614421660a4766e0b65a5b14d62bf40092a322e07cb3429fa8bcd6a90485803149d5966b6865bb1dbca03c2653687d18db2e79dd689fa44927b9a24bf689c66a354d001e8cd40f654145542917ca447588c7359421664953d042eac1492a322e6a0b⟩
def b693:Cert (0x400000040200100000000400000040000000000,0x4000004464444440404040404000000000000):=⟨k 9 8 16 0x5cd1bf952b3e3aa51012a003e5223ae9528e9f98a453d5d268f63e5424a167693a1a7e6bb66b548d08b1c8e469f983055216686342a49c6615f57490aa3d8c580ac5408b29a24cdc53a5b14d64db81e24bf633af1614d22d966be5052fdb2e33e59aeeb656bca947b2659aa00322ee784c922dc922dc69b2f77b2cf6d0e68a69173ccf68d1ed3a1a1a7647b47975430c8f720ca15bf3aa05057e0d50c8b11f28d054d528100709434eac14598a5c090d08b6488c134fce0b⟩
def b694:Cert (0x400000040200100000000400000000000000000,0x4000004464444440404040404040000000000):=⟨k 9 8 15 0x451a0ad751ac5843248967b52b7e0a4536305a3d90d757cbb94ac59925f9aa5292475408b14d023f53f08a6b1c8d0e6c639eae1680b324bf3b9b97a73ea8117ca076afa9ac9b703e56bc3235f5f29de7cb2d536434446b48a8603c27cbd7a3058fc2229a41f895b97e50f29aed1650e5b2cbf6091e3caa5491efc666a920fc3ad76a534a0dafca1f73a4aed666444a2550929af46bb52a80f70ae5aac1681168903a8b22fd9ad0bae522eabb9a266b118e4a6d0eac76801672b0a5fbaca177322c954efce6a0b⟩
def b695:Cert (0x40000000040200100000000400004000000000000,0x404000004464444440404040400000000000000):=⟨k 9 7 14 0x153431220ac96c05e95a0d12688274e0161a9168491f70d6cb32c0073592a6da271b702a4b298d60b14a32f10142de337b546902b4262a7dc720322e06c92e5d492e6b0e2ba12f34ac14795cd428d0c14d50c322fab26ee51127ccd3bcd132349e33565e2844641669ac88066ce573284d12147b42947958e68591108ceb⟩
def b696:Cert (0x40200100000000400004000000000000,0x40404000004464444440404040400000000000000):=⟨k 9 7 14 0x53bc44e528ec913439779fd59653854285426226b136e83a8d235917a4e16b03560847b62bcae14d263a084d73472aec08b14910e6b7ed466250932feb5347220a299ed425822408936623018a453bc8acd22208063942fd504a3b26513cd50c1681167cc73058b72835d950c540d5022ceb⟩
def b697:Cert (0x40200100000000400000000000000000,0x404000004464444440404040404000000000000):=⟨k 9 8 17 0x4c8de34c39671b9b07814cc1d0a4c050eba9924b2142dc16cb29a7f56bb729834630ca6ca5f998d32fdc7814f2b2cd50514dea7936eb19b24ceb28c2ed821d053426293e1d42d7e6496380c4b98d73e487579018d1f975c53053222c55e7b98d624997e6e2b2fc749d634c8bac8d0ed8267c1da7582d33b08aa0031cc1e4acf94341a1c9d6fcc54684588c7691455e4d98af5729102401e2241582df9cd76960378011948dc520059de5958e60f91583bc8d119bf3bc82bf068191acc6bb429a13a582e3780a51bdf9cd62afdef2358ad0a1a0191723⟩
def b698:Cert (0x4000200100050000400000000000000000,0x44464444400400000000000000000000):=⟨k 9 7 14 0x1953c2bb9e88d68bd8c33c5d4a5602bc1609461e4a8b9aaa9092c7194be8b150af2c6a51c5b93270a9ce0b1ad9cd53cb809b1a4da2c1305b5324d8867125f9b4ab223508306428c7e32515baa15c308369932ee08684e64a6342c83a192266d1ac64ca8f8d420cf4c53ac46a3e106927b9d21063e26d6a795ba8ac330a4e623⟩
def b699:Cert (0x4000200180040000400000000000000000,0x44464444410400000000000000000000):=⟨k 9 8 15 0x4a7055057b4dd1d69351ba2d71b16736526ce09d461cad285230b9ead960c31a64d419ce6cb92729925cf8466146c4c8d3a995e79ea891ab09acb659f3f49b3ce0c251a6a329b95d86b90be490133072e51727cd198538a62b6208560819bae100f0165865c78d16cf1a84b1cd6a56659d9e6d7b93ac69cd6196af648ba129ab0cad7b4d8ec9d6c178a94b5c680b05f53e2c130409da82d2cb3b07cf0df6994ad1b8ed20cb20acd6ed2a85392e5468e20f4ba3b4b577034b231b59a893467958ed75aa3156bc1753e2cd566bad6268b74775b75224175371a2d9f620a4b9526ecf019bad0005658569906f646cccb⟩
def b700:Cert (0x4000202100040000400000000000000000,0x444644c4410400000000000000000000):=⟨k 9 8 14 0x2dbe2b3dcd4ab202ebc9b2942c2903428c381e26c85205e4c598366d62b80082826dd050c2570729b646cca69b14bd575a34c7365ed735a29f1130b9f665b609a5600320584d0241ad141b2891abda5abd16e03325000bd7cbf54ac18d31cd97b5e572962d03480d9d926fcf2ebb84ab4025ad19b1468d06bca629d06ca3b042826f3449a1aa690807194bcc840b6b8f40af73121f38a6c97db4592d1132b764b04c94990cf66aa343b4f9ed17083ad495a180e068a9587a28620e570f006a18a3526f8ec9c72d8c0b36623⟩
def b701:Cert (0x4000280100040000400000000000000000,0x444664c4410400000000000000000000):=⟨k 9 8 14 0x9cc09ca0fd2b40a316d70a606b8501875928571531aa8573e2a9f0c703006342ba0c56482b6b29a39338333af2b49a393ac024d6bc93b52583c58517ed26b540d924960a9415c2dca0af04d59bad1ced64951e33e50662355c4f9e20315920adad9433c580d8094e30ab4c9675cd78ad20b1824cc134cf53e2e5569052582e27cf43ad86256e315dbcf82b8c4af10185665ca97019aa0a7c066349ae541865c2d64cfec17a7745c151a014b3119b3⟩
def b702:Cert (0x4000200100040000400000000000000000,0x444e64c4410400000000000000000000):=⟨k 9 7 12 0x79a07d1b5678a4db852115759924a521244b1af18d168eb7438e9219d3f0136c525bfbacd6a885b674a146ca1a72172b11e3746dd2a79e2a5fd91afc61975526340e0a23c9b312c32b4f476355b0714fad2efd60716e0192d084619a25209315ba3c9a088f8f01b25a2c1fc90b7135bcda3d2856a509e09822405ab5ecb6be2f129b03da42f0643⟩
def b703:Cert (0x4004000200100004000400000000000000000,0x44464444440400000000000000000000):=⟨k 9 6 9 0x27239f35cbcd4e9be629a132986d367de6b6cb04b575951f2a37ea4278ceb34f8d23519cd6b16f98ca1351ab3⟩
def b704:Cert (0x4000200100004000400000000000000000,0x4000044464444440400000000000000000000):=⟨k 9 8 15 0x768e6d26d24d7e6834cfb58b9d47647b6c7524d2af83348dfb7a338a2109209dac476cde9a8d2cd43499b6cbcdb77fd69374bd97d28ce6095398b21dbf4c769882769e504fd775983af11db3cf49b29cda1d2f5e8c1ae15c75f05ed76cce9e6d351bcd56b1825bd20a6d9ed75b6698b41a83441537cf933dbc5824eb8836684a30488da82b6e4aa952fa918f4dab5663b58e841431045602519b5ee68e6b75d5d8b4a333ac36dd316245bf52b33a8a629a08dc568929789d2e2cc466aacda3a9acd7487484f734095ebc92685ba85a8da1853e52a7cbb5be702126a3387ea3a6637e7e3⟩
def b705:Cert (0x4004000200100000000400000000000000000,0x44464444444400000000000000000000):=⟨k 9 8 15 0x9b42f81a3589264450e15c05e39fa1ad66db7fa12c36b150e2b2daa5c495689790088c2b79b67c505f832186406d170454354bdc6191efe5746cd73e0d2243e72360ff0a3d5a1a672b996602b167734a96995214d580dd50ac582564c515a11658bc8e863c1a5ba1f1e88af393074cb223a1a331ce57b22a312cdca3e769d8ae17c91b0a8c4a3421cf524908d865dcd3a18f542f8ae0e97949051d3a53619743eaf18bdf27431ea85e6732f132a1a979347324c73f5d0149242ba0f4c1242536db3a18c86e9453b375d97bb457ab62e6b⟩
def b706:Cert (0x400004000200100000000400000000000000000,0x4000044464444444400000000000000000000):=⟨k 9 8 14 0x548b1f814a971824cf35e39cc56098161b97958b3164c568d0b28353856283c5689d4d62d0bc58a46362f1bcd8bda86be3baec6aa378654f73c95e519897aba36c9e14b0ad468e7aab6cd233f1ca62ba1ad31cd0c00f8d02ccd5199abf36ca9745ce72f749b18bab5daf5d76e53c1ce54be5921d30ca5d3158e0bec9f132c4c83b40a37a4e57ca326b09ed4e7afac8b382ed9c2e1782dace7cb17f50b0d519cd78ecb47976b04d56de0b62935b07a6297af6dc83492d3783685d623⟩
def b707:Cert (0x4000200100000000440000000000000000,0x404000044464444444400000000000000000000):=⟨k 9 8 12 0x2254629cf53c45bcad9756fc92629b233c45b310ea820cac6a950db74232cdd0d52150ca2429532cc70b410986d85b44f26ca687ca2ddf924c470b6c49bd4c76ed4935daa5d5628665f2cd7cb892a6a109dd6f1364fc51d4c486d11c53a96ce55f867a64b855e29ee76f3dba554a454ee84743dc826ce20abd0d323455d4684f97a971a883b688cb4218f6992615859f26e0df9f29ed95ead464ac38a7795daa3dca328684d76b5e498ad06bf0e946bb76b2cc90b6fb3b38e7bb8d6093ae862339b6046ed4645096fca16535bd3⟩
def b708:Cert (0x4000200100000000400000000000000000,0x404000044464444444400040000000000000000):=⟨k 9 8 15 0x834e9f95b72ba884fa3164e55c1716867a266a7cda6a769d95c107953ba3da8c7e6d715aed5cc812d728c22056bb60b42eb241f31f467c52cb0db67db70db95a1046bb608430e532fcd523454c72a341b750569b9ada8acd6ed3f76a66b6cb466bdba367819b0f6bf32fdad769d62335a734b7a248a61b72bda9a8ad26b006445334cd765a2635c7205ba4d21d94a9d28e542f16ea484464d50d191343588ed9bd3e5e5a2be6bb4ab1ced505a67b7a9f905f2df7e52ad68bb768f482c437cac585d76a31687368b126e93252d76e9f59c1b1416bb76b8ad26a65fbbd36a7cbb44cb5ebb62b1cbf1471b5450de9a0d8bda80b54a8654f6846834ab9813f182da0ad26987e685ab3⟩
def b709:Cert (0x4000001200100004000400000000000000000,0x4044464444400400000000000000000000):=⟨k 9 6 10 0x6b5151147b4c797c52692b39b82686b39a61a944565fca8de29d8d74956e981ba44b22ceb⟩
def b710:Cert (0x4000010200100004000400000000000000000,0x4045464444400400000000000000000000):=⟨k 9 6 10 0x5a75a829b931be468b2c0d9da62883b2d126715ebcd8a7ee55b90ecb8275dd6552f2024ab2cc0d944bb2c76fd5d6ea2414ceb⟩
def b711:Cert (0x4000000200100004000400000000000000000,0x4055464444400400000000000000000000):=⟨k 9 8 15 0xacca42804f36c13eb468110175023ece5689a52a7560a0d3a7578a10d9a2442131b6acf23b89ad37514f04e4d3a7579583e1475e45a2746a96d36c88623ec82409a13826092207abcbda6a9e1b60684da6f5e6c53ce9e53318645bba7ab854663b408a59116de2522dbd48c62170b2a5834acb3e7e5602e4172ac42e5270745b4dfa62e797c9932da8cea4ae86e9ebd185cd3383d67e4f72f9a39178c53d4f922d4609355195ee58505023b2f95435110132afb3e1a8283b7e8a9438a7502e5d2d06f960451b4d4218f5542ada004c8b81a2f134d1dcb5d50b879362d3998a47681159d534156c469a4312ceb⟩
def b712:Cert (0x400000200100044000400000000000000000,0x4004044464444400400000000000000000000):=⟨k 9 7 10 0x5a48982af5e3429ca7b9566634412a33044c58a5d69666a56735b28d4652b82c3fa7af523190d4cc0d292535828df8b0f34c5ed7b95cb5e63252e75fb96a69087b5fa7af524228df245dcdba9aceb⟩
def b713:Cert (0x400000200100004000400000000000000000,0x4004044464444440400000000000000000000):=⟨k 9 8 13 0x1d951b5b9b224ed6ab791af68e98bc4d9e3b46a0b6bda6acc9214ca1254f11b4631db37a4d31dd6fb2a194ef42b2f6abb649fbc92d5d96d5d674c56e97629c9ad1bcefbadab35a7565aaa10526344b17834eb518737c8d1d6321f98ad7ee947b6c2106b15eaceb49c4debc5284d33877cf33a54615339951d6a314f532d7e6891ab6eac3adab14eb531cc283becb0cfe45ba306badaa78a223ad8bcdad5211b824ef314582cb82357e7b5bd3⟩
def b714:Cert (0x200100004000400000000000000000,0x4404044464444400400000000000000000000):=⟨k 9 6 10 0x159d2f8b609a17e54295dac4683444170488dacc759a3c24301a806b29b2ed735d2d1d4fb1141084e5d1a4c5eac8becd09aceb⟩
def b715:Cert (0x410000200100000000400000000000000000,0x4044464444404400000000000000000000):=⟨k 9 7 13 0x19851ba91f3f4a375660922018344fcc568de95a5e1559804264ba1fb96dc00dfd98ed301481cd6335281524fc9bd06b0d426d52c04598dcda45b2971475db35ac1d401708bbaceb24b0920aa9fe9466191acd47e619838a9d643da69b6ce091f06499252e0982588545c1cc13f3069cf6b⟩
def b716:Cert (0x400000210100000000400000000000000000,0x14044464444404400000000000000000000):=⟨k 9 6 10 0x6cfa98fd48b84c02bf28ba266b581d2266b29dd7a4c764d76d5f345cb0aafde8b0ce9d49c614db3ea5c3182429b53068f6cab0c734aa6aa5a24ca6a0675833⟩
def b717:Cert (0x400100200100000000400000000000000000,0x14044474444404400000000000000000000):=⟨k 9 7 12 0x6cbf268548b7c99d3245cd24d53fd3d5cd11626ec99291d72b5ec1720bab7e0cda23e6d267a9992962b045ca222da9be6c3e48613449a97399f5d5e8c6699faf22126899a9c997eb80ebcfe1218d4b8ca94648b82c1998d0e0e5b255b8db2a7e0250a5a4d605baa9fb505a1e6e802fab31ad534ebb590ecb⟩
def b718:Cert (0x400000200100000000400000000000000000,0x14144474444404400000000000000000000):=⟨k 9 8 15 0xce1057afb105a67af6ca84ad4b0583dc5958a550a5a3088498278f31a1cd19831da5cebd54011755da60eb5ec172c90673788e6f962b078934125b5ae54f05b9c415d591037fc913af522e02429aa829f14b066e344a246b44996fcdaa2d36edfa176e833f6a8b5dbb565d26b53ba6f9d389211210d3a73f94b0676309b82c2300f8a079075a4471f57a92024daecb31f6d5dac3fc972c7e569d86f93d7a50d06749864cb4ce8123f301b564e95296d932935c724c29e6d325675e036acb0565a993e6099201fb305fe66aadcd4f9d877a9718c00e0689960ce6b⟩
def b719:Cert (0x40000100200100000000400000000000000000,0x404044464444404400000000000000000000):=⟨k 9 8 12 0xc0ea704e6a65b64410c76f87af4314a21cd66a14a523d1c47036809e6b1da9de80ed318e4d9f5996a5b6584d7835a9dc29987e75fd33e29347459b61be5f19adb2c19d59ad97356a66b43c7034c500669b5afd25b139b9a188c8b2db2ab42e353e55af61f25cfc761d660cd32c872da197029b285760596e10318cd8a1165b7c50c19d65d42bb4f851afdc8e6bb6d029d0eb2378f0488b11a13⟩
def b720:Cert (0x40000000200100000000400000000000000000,0x404144464444404400000000000000000000):=⟨k 9 8 14 0x6a9f594676014269b36cf9f636cad715b6312755cb934882904dd68508b49a24074b546588d09fa82a90d991e0aa436e27aa1221346216436e9aa1492ece936cba242876807af910d168e42368deb42401a3387c806a1c19a9623ac8d753a8801917aa14b0c9a2dd54bd290c4639a2e211885bf39510844db12037e213a9ee3049e5550012b922e8b32cc60bb48997db6484dd11272a833144c140cdd76931017320a4320a74b68137749993f3c6d920e1f6e8fb20335daecb65057e30eaae82315bec15b0321a01486cc06812a8110faccb42c7287804dd28c599ebdb11324cb3a63a1f4030448804183e60ce6b⟩
def b721:Cert (0x210100000000400000000000000000,0x40404044464444404400000000000000000000):=⟨k 9 7 10 0xd6a1181cd77ceba5a26c98df2b4123ac9263e9e8d92828ad275aa50a89f36e904cc7dcdb30433cd1a9d703b4cd5f74ef823aab331a96eb68112156769a42936796a389b5932e14eb7a70355bc10c623⟩
def b722:Cert (0x10000200100000000400000000000000000,0x40404044474444404400000000000000000000):=⟨k 9 6 10 0x206d056f8364940067c85b4c858248b033654f31b5df21f53aeed0ceb855b865688291f344996035488807f350ba8adc124403e5b0c53c88cba26ca89a5d80da5f8914b82663⟩
def b723:Cert (0x100200100000000400000000000000000,0x40414044474444404400000000000000000000):=⟨k 9 7 13 0x2ac140ebd53e20a058f26cafb754b17446352d9797ead305189e839c6d04bec6352e1da4335903ab32c121d9a0f4eae29eaf5105265eaf43eabbe1481cd66b4c9ebc0d84b969b6aca753e4a2b5743a4aa8972a35f518c8b⟩
def b724:Cert (0x200100000000400000000000000000,0x40414144474444404400000000000000000000):=⟨k 9 8 15 0x1107cba201bd7c53adb07c024a222d72a791756032eb3ddd1bf52a5f3dcec6eb600e03609bad2ef014418a85497566c52c942a19e54fd7055e4dca9dd667f62453f76c91d79fca7f704903ab32d73006f15eadd4064598d5601ad8c14075d1982e8454191685be6042d41baf5e6a6ce032a0d59d8d814a6be3ee4002f12e08749d6566db6a59968926490910183e6eaa92ad1d293188c40c5482308849d289098b34c6a580e6b⟩
def b725:Cert (0x10000204100050000000000000000000000,0x420440400400400000000000000000):=⟨k 9 7 13 0x12a5df8bd97769758353874e8999a24132aeba9f11ab59b34aed7529b6271c969b74f13dcf533e783439230692b96569c3e6c992f958785ae5971ab0a7a94a2a8f3f552e5347a0d952a5b99100f2c7b5d4f5d38345a5cebbbd472d87db6e9c846d1754937069f70a7d4d19e1f139eed1e5549395b84e4ccb⟩
def b726:Cert (0x204100050000000000000000000000,0x10000420440400400400000000000000000):=⟨k 9 8 13 0x1d277b908d3a7239b95a10469d39650d6ec36d972e834a906b8e0969859d428c94f52c684c4cc3b26d9ca39b81019f85b65cb74a9cc8eb421cda3cb8b474d8dd3620b61b53f514a0ccf924284cafd4492ab42e20d867368f825cb1ec6e5d139512217859241eb459aa5a30d347b842785ca96d82c3e089981e0d86ab07e2d56191052d082ba524c0b9633afd617441f83467a72f4e58dcb0a7935464d4267473504ad6bfa99cd51c9365b08c7285b87b9264840f0614f06cf138b9e08cf030deb⟩
def b727:Cert (0x244100010000000000000000000000,0x420440440400400000000000000000):=⟨k 9 8 17 0x9718095ad4000c9e43815b2a56375ae0359c24a04a0736da032ac46cbc0413310bc7983c5d0578f1070ad452e8b99aa356bc6a8640af3220afa3cd8143586d721c99711e64435301e2178f374b928ec67b56f1e18d23b90d7c353a0f8d491bcd136b24a180cc6a80e6f5f0d2248d31c81e8ab84a560a277a4a62de92f4b7e314024400c4b8ae572841f7955210d5c560d6a6270f95125e9436226870e152f79d6782a4c8a580dc64aa4942ddd69df2378846f58712ff2358d3⟩
def b728:Cert (0x4204100010000000000000000000000,0x460440440400400000000000000000):=⟨k 9 7 12 0xe5b2ee57288e5538ac2a79362946c5273badabc56fe0349c0e3d74b4567e4e8a3c6f41ed62b4481a67e515309a9bd4516d3e69093e99b0d4dea2839a253bc8dbe1f0936e93a2be05535311b9515e7351acda3cb8b4b0493aff4b049bbac234cfada23501977dbe5ea6d2b36c9311880e9b53870fba3a4570b62f5141ebe5bee99779a0f5df7772acce854c4603⟩
def b729:Cert (0x204100010000000400000000000000,0x4460440440400400000000000000000):=⟨k 9 8 14 0x315a5a444168b2ade45d01a7cbc75a8acd347c2b4ed6b0220a416eb72a80d341b9515c2c4a4e0e9280b9d2686236ae16c88cd23cd13646a08e1baad1a83410b5e932da34118e274ca68872c2dabc6c2d069bcca9d270f610515132b06e1d01d3aee8516901b0ebb0ef21790da2c6f058b3d54b14d1e83c2ef22c83cb8b3446e5ed7db4e9b4e7d248094b75adae74119d4a8d39438741195351a8d01a60904a120b8acb3a69b6f2422daa2914b770a188f0b01a28983c82af246526ee414ed568f8d515d40a5a64988f699a4f91514ada14d83ad22d121411e17b901696115d420dd6d613cd3969427f4ed244299e79342845c3b4914170b44674deb⟩
def b730:Cert (0x204100010004000000000000000000,0x4460440440400400400000000000000):=⟨k 9 7 12 0x132b41a1e6f33c6065c3c4c86b41a656a5c3211953de6d986899d1669961d4906173356b84a95e406b11ed64911bb35382322d468861a8d622704fb580f5692d80a6e98ad8f8a443585bad2215e443475a8cc6c562c314a8deb⟩
def b731:Cert (0x204100010000000004000000000000,0x4460440440404400400000000000000):=⟨k 9 8 15 0x124439124a9e65afc72989c56d6934a82749ae59d00c958f6972dd36da8814aec75a8c36cad1e2451b830192b578a51ed24dc195a27c8a55b3e05185369cb74a11d3bc2a68340649d04b5355c3d852c50ae2b519d6f4db3b4a01797e84594846acf849b41bb4aa7c51d934499e84ca6a62a9dcc7bc44c15cadab4cb851a650985341b0e565324c493aee1065356994c816836e9a0df2ce8070ed64aa58a2484d560f1242656814715f2c500d26d1d705fa779dacac69aaa28f3fca52938d868f128b5bab5f15c385bc48a45b2432c899315430188f0b⟩
def b732:Cert (0x204100010000000000040000000000,0x4460440440404400404000000000000):=⟨k 9 7 11 0x1a962e2b047cd42270730831247ca6427c6fb6d9425932db870ae232b4e7ca27e56a603dcd9113958d3b48d2d234c2d06dd6b0c141a1d7935092a84bedbd70b22d29cc6995bd37532386bf9489eb4ca8c12b7f1464abc5496f6a634e121b58ea369a9c2749c2446d313019d3⟩
def b733:Cert (0x204100010000000000000000000000,0x4460440440404400404040000000000):=⟨k 9 8 17 0x84e2d7bd470942e5b5efa1a2543de1b4469cd898e930182ed0d354991a92378947794261dc9ab44926212344ed31341ac48aa196d11158b8a7c9e663509d93158231b15e5625be541a7ce418da115916c568450ac51d7bcfd3f488f2852e109204116e6695e35ba0d5ccdc3a0dae1265e32e3906933f8d6f49c244869c628161d154b82d469cf9583dfcb61b44a72808ef69668adb284a021a9f2a268211eb64f1089afc5bc4324e74046492217ef2730b719ede0d745335715916c079b589cad5e2d7cf3fafb99e72b133a6eb6c9da62b6b2bbcd9749ad48acac4b634f0b⟩
def b734:Cert (0x240100014100000000000000000000,0x424440400400400000000000000000):=⟨k 9 6 12 0x5cdc9b14ecbb446bf6a499285342437ddf54a4f3e9e0ca9c24c2a692121d2d0c4a266335a2f85d97508f5d25e89b626db7ebc4df6d1113a4a96a74aebab92d2823⟩
def b735:Cert (0x240100014000001000000000000000,0x424440400500400000000000000000):=⟨k 9 7 11 0x199c284da5cb2a5d5f6c9347924a7a9d93252ce03aca8e56095ebfa66bd79a8f10760b277964c784a5d1335d52cd540f6b0683a9968e77964986352ce9e664849a25abad36a516b4bd4ea4677a92fd9edc66a59e756dbf3319890b079acd7a5d79623⟩
def b736:Cert (0x240100014000000000000000000000,0x424440400500401000000000000000):=⟨k 9 8 15 0xeb506f96b7e2c5c864b55eab1346e1674eb4eb88d4b0daeb7c2132cc215dcb04e1654a26096ae547a3a7791eea34384452f1400708623e4e670aabdb0393cc36964cf44ce98ae4236a6f93ae6772c2e21501223f18a6f69926d2e788c2226a7de68357de4f18893679e31e78a3dfde5b27bdad9e506a7e16b91bccde52dbe11279b108714df30c4da24b7f9755c9219e4898c24f8c79e654b28dda41345cc7993aefbb64a215304d17c2e16928f7f2aa526a02406c431952d314759d3058a1ee2a022af25fb52ebbb84f43a79623ce6791efc66d9e0d5bc6b39d26abd938cef3c6125e9d688c39c3633284d26cf046d4f1e24f74204d0fc7cac4eeb⟩
def b737:Cert (0x40200100014100000000000000000000,0x464440400400400000000000000000):=⟨k 9 6 13 0x91a55c519022a8c9500c799b6d857d506b8cd53c844c389e4aa4e368d6b5ab3252211344a808a6a1688d59a272bc2cf2b435a8302937666b4462ec7a5f6cd6ab34516b5735f4d09e3⟩
def b738:Cert (0x40200300014000000000000000000000,0x464440400500400000000000000000):=⟨k 9 6 9 0xd4ea746ca94e66908a0e29344d826e88f933ce57f22583f1fe7ceecd1ad64a45fcfab89b3c025c162a9302f162f0e311920d8d09e3d58a305668be7826ad2b⟩
def b739:Cert (0x40200110014000000000000000000000,0x464640400500400000000000000000):=⟨k 9 7 12 0x6e533a401a701552b7a93189c016cce99e5af15ac4f72c4b600f0bc628c036b004477dbc726c504116c113df6de9d6dc2cf6a326b00815b633cb8eafe99cd3ca93b98ad28d9e409484cc56d1716eab4e3ab3a7e3dc95ee7556af0b5bb3c552f3dcaf7cd516907e30c9d289c4902944e2480a4dd48608812096b5ab3⟩
def b740:Cert (0x40200100014000000000000000000000,0x464650400500400000000000000000):=⟨k 9 8 13 0x143be13b246812562a4fc683453e35407d5be5abaaeb261f6a5296af7e37cb86a81b2dc26bc4624d00f8121af7711ae7c684275592b8dc3a3049f2708b6e0d193cd53874678c145224acdd6f8c3823d0c339a21d69163a62b6ce8446064ababf1badebd181cdd975ad7b95bce6d1ee305d3ea8174faab4d96679b4cb354d5cab1771b85a5b8d14cf3c1b0e06eb48b1d7752dfcf0399e5d9dd659426502b1e6959bb2b6cd656168343989359b855b582b3050e623e4bb34643⟩
def b741:Cert (0x200104014000000000000000000000,0x40464440400400400000000000000000):=⟨k 9 6 11 0x1d6d90a9bdc56ad5dee9c2dd33c72e69ab26e891ce89c025d6b8c8f31919c0b5bae338949c8f418d1275e8987dd06d63851cb424a613af85a162366b35b84e574ac3da3cc1d474cc7e3⟩
def b742:Cert (0x4000200100014000040000000000000000,0x40464444400400400000000000000000):=⟨k 9 7 13 0x638318a5d35335a22eaa8d4967cb3c25ea31da769f26331dda76bcaab6914c9b37dd754ce98ad15a44d28d6c1679a1a6d82520118ec9748c49154eebaf449a60e9e14d3536186526d052e420d142c4e17b4b34988118230053e5bad668b2c60318f3c4ddef93ae632a213⟩
def b743:Cert (0x4000200100014000000000000000000000,0x40464444400400440000000000000000):=⟨k 9 8 12 0x17b4ce6b74d5a2d3149caf6b45a84d1a6301a23cba6bef34942c95084a232b6180cb345d068f32b3192fd71195b5bd35c88a4c8de78918eb0f979586853594cd254c077b406e506c8de998cd686d11853535425618f3e9a8dc3bd3dad59ca5afbca65ab81aacf6b94ed026e8c6033a68852856d61a8c52d2cd499a0a270b62987d263a17d3b2ee72eb4b8250357b474d26acd31d09af0b⟩
def b744:Cert (0x400000200100014000000000000000000000,0x4040464444400400400000000000000000):=⟨k 9 8 14 0x25245226ffc8f102170e93c3d56e774ce718485668dd073a4911e439c479c66d4d129cdd6c130566ea2bc5a731923b66695acee69c2d588952eb41cf7998c93a54cee9c6211ec252c109aae1e8aea1c2d0b44c8c3e52c329cd60b73b9273b9d70e615d67921b43a30f66aad0e77370b22c93b9dde985233180cf227f566252478ab32510444ac71e67334c01208566f4ce86b03416e73bacebc1a75eef9ad7374f9919abe48b3aff2950c2dc4a24ff3239af0b6ac94ce7911cd1acd08d2822513cd7d35664a4a63256388de9b2d33cd1d3adb75e5295ac96463cc2f6b⟩
def b745:Cert (0x10200100014000000000000000000000,0x404040464444400400400000000000000000):=⟨k 9 7 12 0x196ca76bd9b200e35d03b5641d6a3578f6939e2cb5a9bc52e0a43a882dde973a974aacb248e09ab04ed7b3415c10e435273b677354691f04d5ba26459344d13ba65ce355d111d331e344566f765a25c46801a2546b05afc743⟩
def b746:Cert (0x100200100014000000000000000000000,0x404050464444400400400000000000000000):=⟨k 9 7 9 0x2b05e0569168a53f3034b75af9a3f8c01d346765d81b14e895b7890358674e936c3a05354d51d731a97cb15ed6c5028c34c83c6afe99a804ca9406ace9e0c153bdb279698af7343bda0396d8d591623⟩
def b747:Cert (0x200100014000000000000000000000,0x404150464444400400400000000000000000):=⟨k 9 8 14 0x1292e09d48498d17ea8345a3c4c8f159d9086e93718f2c3225079f4c123c11d8db1cd7973183c3a7834493705a24d2c16ed1d3e491f23684789d0890685a2815ba66c9faa9e0b54b3992f520526af16f11065ee29609ee20fa986f9bafd327d129f7504459d32db0032c7327562c451ee749d2ed30c63c138874d4bf580942676b4eb8cdd6696c7474a477483a2689b4c93895d91304d59d26082b76814f8964e26d13f523ce9e8dbac4663⟩
def b748:Cert (0xc0200104010000000000000000000000,0x424440404400400000000000000000):=⟨k 9 7 12 0x16607a609b90cdee48b3ea6411765dda10dfaef4ee9b0f0a93679a3ed9ae49eaed7616c4e6a951908fea654cf3e7c52a4a3270df6e8f33179140d9230e4714fd4b374d83ed61a335ca1522924612385ac7127db4cec32973649c0f2b⟩
def b749:Cert (0x50200104010000000000000000000000,0x80424440404400400000000000000000):=⟨k 9 7 14 0xfb6d640f297694974a83c1a9c818e74aebaa8174ee44e0691785bed8244d8198e974701276db56665952703cacb3c7ee166064374849c9334850f216813b581a5b96c919bd41502c6c97aec3649dd345a4582a5f8656c3⟩
def b750:Cert (0x400040200104010000000000000000000000,0x90424440404400400000000000000000):=⟨k 9 7 14 0x31a9cc5166838eb9538576a1dcc9d5b2d12321f038b59e40895ca85eb43cd868382f4cf2e199f57ccc86a1e5204e1d4c556886a0ec5a8b3d2f41e64233dc9f24597b54e64595669224aed3645d057d4c91620eae1973a4ad0112f4a2d3724924dee580b341c3627794a5a2a0c910ab4b6db23458c33eb2404c112057791e66b2341a93⟩
def b751:Cert (0x40200104010000000000000000000000,0x400090424440404400400000000000000000):=⟨k 9 8 15 0xda617214ed3446db14ee8eb65700890ab324d315f1746ae4f82224c8996d7cb137cad10c8699cab7ca50b9916792388d6055d64b9ae59bcb0f3d5a516819367a5a33f49045899e4ab94812a98757e92a22e690230567e92aba68cf17578eb4d1c8321e5c10eb294ea2e70b22cbbada2f64f1a73178eaccab22c99bafa64a5955e7f371574f9055a9344b92405c8bab94c8720902b15af444c966169aa4a94bad099d2b94a4eba4a5eb4ea2c856c31c8f249c0ec70b6d64e04ba92e9c0a684391e03a58571ce90107924ca9a36ebea76aa415bd5ebc321da8f375725d0576991c537cad02810af7460a8745591683⟩
def b752:Cert (0x4000200104010000000000000000000000,0x40424440404400400000000000000000):=⟨k 9 8 14 0x734996b215600139ad05ac8026566b340228b5d1ab646e3ada5434d505385867460d509c0d0aec26bf1cad64e91d26bc60951c565cef264391ee14f7375aa8f318ab21c6630c850f75249e2b43e6930cdc7e3b0e8a95513152a62680a6d434b8d1e302609a4c0c7300737f3d49f3185564c72a415be72af4b7512f4981f8c182619a351d8cf36ae32a95b75158ac51e7cf147ced786f1679e0a42fdc8ed5482c2aeb764ab7f9e28f3c1482b7ce47b91eac9d6a282b55d5d07cc4b85024adf18aab3c0107762b4585fb2ad99ead755ae26ae56b1369aacd45a55bca6c7e46b34fc72b4133451c5695c2ef166f8ca308d9a59726cac53ef3c45335b5cadabba35026d4e8b⟩
def b753:Cert (0x400000200104010000000000000000000000,0x4040424440404400400000000000000000):=⟨k 9 8 13 0x26d4a4a7c8ab32949ad7265ce1408b4da6b6d51d8c92f435b94f7277a12eb349779bf0b2a7a5e854c269a499c9a8c5506d16d951639a761b45b77e135fb945ae4c56c4d604c46b9147ebeb639a744d12c16b98db2e4d938e3348715459a28ce8b55a2b1b2d0e48555a5845ae3f5609c2adab427f933d539d55d78e4582ebc341d176269ead6bda89c73d89ac29a2d3bdc977e106dc27228e5688f2a4d3f46016d8ad1e5939a715a26afa2b16a83c135d183dd4a4f89ce1e831937656c5381ac325e1937739a37228d0b⟩
def b754:Cert (0x40000000200104010000000000000000000000,0x404040424440404400400000000000000000):=⟨k 9 7 15 0x12be78aace16d36d2b35a9b56834293c6a60448353944ce9e341a75c568f64e357159d70b6f27595269acdc3d0b45ad9f1a2d42e2b73a424c851445b24991179e2b562939d13bcb650888c69119210f6fc69c3a6e4e57727c4e0ad31a9c32fe99d029acd6a7ea67fa99ff4db2b5e88e9f8efbbf43a21663⟩
def b755:Cert (0x200104010000000000000000000000,0x40404040424440404400400000000000000000):=⟨k 9 8 13 0x41af986371c6b444a164955aec2be331eac54d66a858250bcd5a99e02e5190b249778a5a3edf242ebb785a254e047269cc93b92cd892267485f0b24cd36cc90086b4c9cf44b4428ac2dc9925a6b93dcde5c42a1644da6f86a33d9ad8665b457c6a0ebc2ca89ccb289d21334b9e6bfdac42242e69bce89cad01ad92678c0685112d331ad44499fe371b4d938934129978ec6636ccaad0c7e95a616547274b4c8d6c7359a811f38dc1681347e35085b64980348969a8d23a0d2e6e315b27eab0ec66711a8a10c685e266bde7aaaab4dc58154265b6c393959ada680dc2cc2842d39c13⟩
def b756:Cert (0x40240100050000000000000000000000,0x424444404400400000000000000000):=⟨k 9 7 12 0x6daa348badf6a64d13c72ad598a991b68e449957a1ab61a246bda80385ae472b52ad2989aad56057dcba67998d0a4769ba9488ce92485a359c9959f394df685b44e5223853e05721b00c795873⟩
def b757:Cert (0x40240100010004000000000000000000,0x424444444400400000000000000000):=⟨k 9 6 9 0x196a828442840da1442a2769cbca97db28d86dea5f687a82a8988da72a819628a82ba165622eb95c0210923⟩
def b758:Cert (0x40240100010040000000000000000000,0x424444444404400000000000000000):=⟨k 9 6 10 0xd535a0178f0a3779428a60b59689e0466878c4815f2f9c79b56095775f3e88063caa5119163933c4d33e51168523⟩
def b759:Cert (0x40240100010000000000000000000000,0x424444444444400000000000000000):=⟨k 9 8 13 0x1ca44b99e2de6475a2471ea746d5e3778ae86ad542be532f552a6208b3e729aa203c6a8ad569f0c2add0408b42717c0ca522b9183fc927581674250bad06d56634d49ba0b14312044b063ccb208930760f254230ad524a44dd6b90f986d113ddc84a632ae13c9513364e02a6c931d0c8bc6dbb934698e484ad5147c3084e47e3750dba420864a202baa95c0416f54816ca55946db6f81221f890a6db62bc56aa8828e299ed2580e4123a88c2bcc891510ea9d6e2816295c578c79b56ab6ce1b616c53cac1da4c213cc8578a302391e4d7a5b02bbac831e2db6f95381b1472f6d84645ab3⟩
def b760:Cert (0x10000240100010040000000000000000000,0x40424444404400400000000000000000):=⟨k 9 7 15 0x12be5a4a4676af892abe6932cdaac4da0e48696b36fb7970b14614bb4d9377ceacde310b36262943538a6a9f3c83ad2df1f1056099d4b1e673048f1c94685679d15412d53e795603478a464dab85aa34cb55ad4dae13a18d4695ed581381bab24f69b349b21645e56f8e09b193f52ff910b3c7162532aef6ab3c07322c93b03749c0d926511659a06fe5c9e5356c95232f4a8301a94cc723⟩
def b761:Cert (0x240100010040000000000000000000,0x10040424444404400400000000000000000):=⟨k 9 8 13 0x1b556d91a889524278cc67594db72a2bcca9ee4dad120d283555a9f33719aa9e1b4eb0669eac89f32109f8c9384e472ca8acb9aa506980dae5e11ad03a6a5f29d18c2bcb51cbc188d72419a916d350f81d48bcae8b85b79adb94a1f2c93e502196e5a25ebea47943923eda29253fb90109ea5c9953f5b268d6a6837c6638555d2a270b61b6a4565763ada64e4257a6e79293353634063870b6cf52c364651b874114f66aaf33799aab36248f2be4926d20e7f36db6f2f22d0b⟩
def b762:Cert (0x400000240100010000000040000000000000,0x40424444404440400000000000000000):=⟨k 9 7 12 0x7278924ba494072558439a50674071a9d16ab456e8c06c0118e528c97cf9364d26a5e640e686a763a48778a672e9543b91663d403c3268a4e83219ee9264be72342cd264e3c3106993ab55b2129b8ca3a0b4fbe7325a4a56646ae1b1d5a91e60c32e5c8e2b⟩
def b763:Cert (0x240100010000000040000000000000,0x400040424444404440400000000000000000):=⟨k 9 8 14 0x106a032738e7aac72a84a2e142e1b109151654e1421ad04238e2906d168585a0d7397288ebadb49ce6096ac086b2351b2c1e328779094c8b11faa1491080350557a50f4595341a8342bb8cb94475c0db02493c56bd28bba1d30d1e1924988eebc6c2a706698ab3a1653158ad6ed4ef284d49672b8079e2858072a356feacd3a06bb1993d4dac8c836a644f315324550d062b429f2145cef3228b426e5928f74a2de4a95fe74723324df4bf28385285cd13230a13adb9b8f95069961473d92891e5d31cf57949663b1c0dc23085c13⟩
def b764:Cert (0x240100010000040000000000000000,0x40424444404440400040000000000000):=⟨k 9 8 13 0x1d45941d549c28978d8420566a743cea915c1aa8c8ba4e1d0428f14bea22a49138d0ac4ab5e4520cf0977b054ce89b704f2699086c916f16c950420c797dbc65bf2c8418f289927a841a798972674c9284e57122b6f2cce9cbe5c922d063c42593c4950ea1688cc89282868426ddd72a2303674ac6010d4cf6d51a92cf1f58163f5c18f354a50ad0dd6d01e69362b824d20db924683beeab28815e48eb7d34524e29d26ce65b6d923ad0ac782351baa97160d6ad0adf2145ce16d1684dcb⟩
def b765:Cert (0x240100010004000000000000000000,0x40424444404440440040000000000000):=⟨k 9 8 13 0x5bb2413e6d62625cbb53a270b44cb5442956d411aac8b1ca6150e4e53c365b2342cd315c2d9cd489408cf3c14216aaa7cef7444d4e53222b16de570adb62ba242b00911826ab8f318a08b51a270270f17725250bb51e02d51e7306ce04fd48bcae468f0b917d13e50b6ce264995952c7ea80ea4823bac338dd06a93354201355518a4abe518b1c13b27291129513354593b1ba69375a164db⟩
def b766:Cert (0x240100010000000400000000000000,0x40424444404444440040000000000000):=⟨k 9 8 15 0x72f062631b6d9d08c9ccdda02702af962bc4c5350c6812148c509a855ee54708af39bad6d6a7b9c64568435bc5c9baa501288acef8b6d8adabc50a2a460416dde73bde5a9c9812c99e6144e7942e29cab57209b795ead51b97b6db276311b954926d2342e098274909ab5a8a3409c8b1c23c508485b2683628d4e8bb48c624ca338d5222bb4d254673a4a88a64b55cc8807923254004d0ba4d25abd4a06a0f0b3d41ce573c9228e29a8d027898a9188dcb⟩
def b767:Cert (0x240100010000000000000000000000,0x40424444404444440440000000000000):=⟨k 9 7 11 0x938c2d13b5722eb75b1b752e32a6acf82a3ddd6a0d89badbefba9366a625136a6e59a5a92b3c95119f7757163f223626f9b0638af0c9be9e1f395626d4c7b6eb9ddaf15b021898b6f2b95c6193444dba6db95956d7a8db615fa189d93⟩
def b768:Cert (0x44200100050000000000000000000000,0x464444404400400000000000000000):=⟨k 9 6 12 0x33605d3e867b8ed10cf75ca4ebc28748982b48fc2dca298a50f24cd540a6e924c52675144f269f2298ada2f1422c46b900d7dcd3e7d5d169522d3ac4116a32b⟩
def b769:Cert (0x4200100051000000000000000000000,0x40464444404400400000000000000000):=⟨k 9 6 11 0x15be742f49013c12e69884bf6531865c9197169578c11d134e6d910e59253bb5751a7c4e6108f2b⟩
def b770:Cert (0x4a00100050000000000000000000000,0x40464444405400400000000000000000):=⟨k 9 6 11 0x5ad9a3124116b68bcd61e7460d4d5a9d1711a7387e699ecb88e09aadb2186a1380cd691587cd6c532944d12d4cc6e108f2b⟩
def b771:Cert (0x2004200100050000000000000000000000,0x40c64444405400400000000000000000):=⟨k 9 7 13 0xadb8788dc40493aed88db6dca88d322e60a6485fcdc2aec238269b42929c172889ba00936d4f4b53c775fa689b31442c43969b5d48863b1cdc96a7c932789306524109cc9b0367a211be0b9dd789caee5d13d1ba05685173a244e108f2b⟩
def b772:Cert (0x4200100050000000000000000000000,0x2040c64444405400400000000000000000):=⟨k 9 8 12 0x46b9664479922d88d4e4cdbae086788b272a67c2d5a2372a272bea8cc411657a353bfa609e8d1586593baf56a100c462e5f24e96bd882119582c10cf1165e6699fb911b9513dc9166d32f6b2b6a6ab53867cd597fa0835bb4232bb672cd468f634ca95e41abb27e91ca97339583da874559ad9cd6a16434e66a8c35b1ead9ac06094656d32b1b962b04448c6ce536ac795e8d6cc13ca45ad474b560335a64e5bab902689997100db182487acc17d395b94b311993⟩
def b773:Cert (0x4200100010140000000000000000000,0x464444444400400000000000000000):=⟨k 9 6 10 0x1d22329aa67cd3a50b112ce5446d172b45e36ce521621065b7150bb6ec91104664cb267cd65084a72a6109eb⟩
def b774:Cert (0x4280100010040000000000000000000,0x464444444500400000000000000000):=⟨k 9 7 14 0x1b3588b35ab11a35b24edd6c36e16cdbbca9846596db13596d31d93adb841b75ba0bed86d11bc4a114c46d02cc6588d9aec988de2503134acdb377e50a85b4b6db6f38633a6d4cd493b3459ad371435b098f399a924ebcb1e9e13562365acb687ab73be118e6b6691258b35a988d41b57e351a1b709caea59a08af6689efbfab15b3446acf7227c4ca2bfa7b36e8d5c4783a6a3⟩
def b775:Cert (0x24200100010040000000000000000000,0x4e4444444500400000000000000000):=⟨k 9 6 11 0x336a8a1ea1395ba5abd5229686474a175b7124cf29ebeaf72673ae6ad464d43a5af7ac47634c874966937352b7cb1484c2e7b3586992eb42f66e108e6b⟩
def b776:Cert (0x8004200100010040000000000000000000,0x204e4444444500400000000000000000):=⟨k 9 7 10 0x42a5098e983d68e942fab5491f4952e229b9b24b9b0d3221735c297735c2ca42d0708e56bf9c2649659385d2eb6eab56c4ec66b4036e13d0e969b11af42a06d3a7959cef2854229c4d33bd216dad82785e535623⟩
def b777:Cert (0x4200100012040000000000000000000,0x80204e4444444500400000000000000000):=⟨k 9 6 12 0x6271bd52339cfd6f34b40ac3530aef287510cc86e92534e62b71a3e581590deae16199661894c89c250a1285758735cd9cf287ad3ab32789b049226d33cc5e84b48a77942bac4b⟩
def b778:Cert (0x4200100010040000000000000000000,0x80204e4444446500400000000000000000):=⟨k 9 8 16 0xc34b8e93a2b1abf8a2db39485bd664492ca291b0ce2bf584e562cdd2dc74987acd50beadd394bcdd77dd6219f9585d1ecb4aff02362b2e7798aef5e662be521683c5a646bd5ab2150ad36f9fe011d65673749edda61b4c3777a696d5b0d65bfcc0868eb2a2988ef25dcb3c4b4c45a74b2e424bad0b9ae17d503d2802e138a8cabe2f525fff1182189c554ff6a8d56591890cf1e2cc9d8f12679d32986c5346e7345823c4cd7a925c2189632da850c8a1ac50a6b8485f0cb1c252864eac59a5c2646991eafb7797acacd6f53d1d3bad6b⟩
def b779:Cert (0x44200100010000040000000000000000,0x464444444440400000000000000000):=⟨k 9 7 11 0x3da57b10b94256eb15b410e4930548a23335a115b5e282385a541114b18568a4cb4ec51a84755ca4e98561d2c9d2fb5d784858add13741a42b70b8a65926324e9c1193d547665d6631c89732d568ab19a45f8293b5d3b8a188c8b31a852a63115b4c0ad1191723⟩
def b780:Cert (0x40000004200100010000040000000000000000,0x40464444444440400000000000000000):=⟨k 9 7 11 0x1cd9a0499e2b66bb266b6c513048e4cf46760566b35b6289b53e5b2f15e66c8cafa26459332c56d5056db3b2f35c2d329a6ccd353a272cf14582434395262b5b9da813823e45176b4ea68c8b98ad93d134180d31fd53af75725bd1986d3a21ae4633252c9335d4f658d971f57a5c726d9e2618d4c9b69c22d154829b85c419d3⟩
def b781:Cert (0x4200100010000040000000000000000,0x40000040464444444440400000000000000000):=⟨k 9 7 11 0x8528d0ad5c5146a833917e943cb12839aa2290633495334ed6692291aa7d5114831ed513b26090a28d5b4e8a450d5c299c8b910a2529b514226c9ecd53911d3aed9a51320c7085f236bd9a14eb7384d88b51d134e72a20d54ff26a61b65982429a8ce74d02cd322620b039aa11a8dcb⟩
def b782:Cert (0x4200100010004000000000000000000,0x464444444440440000000000000000):=⟨k 9 7 11 0x2b56a822dba94db331e2f1d46d92a9e3246b516bbbcd304c7bb2139ed60b4a994c228c3d94691797e241d22d6cca6ae45a7351f2900aaa8523acdca0aea8a363924da474d85aeebc4c548deb⟩
def b783:Cert (0x4200100010000000000000000000000,0x464444444444440000000000000000):=⟨k 9 8 13 0x698bc88d2a434e337063c50b13c71a327a243815ae056c8f0b44bd7a4f181b44dcb172ca2a788a8d48a27e99acadcb0bb0edd6b4c626888568d2d1c353badd2e454749d26aeb8aed3a614844f5b568b1417d562a5247b5baa9f2a57856a420092bc8292d3709c6c05ea544f29abc495e7ca5a5bad8d515e73f5b08b05e30495e220cb9cc4f5dbc72b2add44f94f5916a3⟩
def b784:Cert (0x404000200100050000000000000000000000,0x4464444404400400000000000000000):=⟨k 9 7 9 0x10b0a5ce8a16c60d9e89f305d1385b0dc255479a449a2c6635a95779a71c70b87d4d8faa0b0a70f1c4947bad1258c1417ab053258e0b6a68a8c9beac39a7a64b45b59adf58a60d268ba5da64330575baecc3aa0a623⟩
def b785:Cert (0x400004000200100050000000000000000000000,0x400004464444404400400000000000000000):=⟨k 9 7 11 0xab4f8a34f9e34cab724eb51e989a3b4d5de9478c837aa5dd5401920ba4e1d1945a17a852372ccd781eb31ead142f9e0be5af5c47b9d531a83e3d724ce6b57a3d0846305a65188043d73ce185f3973254629357a2ed334f5bedaa867ac302bd6eed325c29d623b4f1e021ed335e010858266ba9d7a94705a73⟩
def b786:Cert (0x400000004000200100050000000000000000000000,0x400400004464444404400400000000000000000):=⟨k 9 7 12 0x2cc2c1e65a2a0466b692676911bd663d1e22d6a7ea14f5c24c9a33c68a094b46dbe41f6ce926dbdd90fe4927345fe43279c2d1f5b936b33e5a95c9493418a90d7ae16a7186394a418e41685250163cdd5c411939aee6bd52429db74837490587334ab428f1d064de99ad2ca17ea6c80c332f4e97f1469cf1ea2140d61994f3474b523c32cc763⟩
def b787:Cert (0x4000200100050000000400000000000000,0x400400400004464444404400400000000000000000):=⟨k 9 7 12 0xd595265cd3104d0216f4c9b08029c90c6a8a28561e3c9af590753814d0a29c2d04c1769b1badb4a7342ccbd581a9c42e16bd73590761305e293ced29cebbaf55bd4a04c1775b926599619789a3ceb7b0494c351693e3537a623⟩
def b788:Cert (0x400000000000004000200100050000000000000000000000,0x400400400004464444404400400400000000000000):=⟨k 9 7 12 0x25b3631ce9194d7290a08f05cd33ee8837ac93d52488db3a485a739e20d16d9d16cf20b45a85ee6795986273119936ca7730d4edbb3c9242dea72a65c2d0a08d4769baeae6115af621f249e33cdeb⟩
def b789:Cert (0x4000200100050000000000000000000000,0x400000400400400004464444404400400400000000000000):=⟨k 9 7 13 0x11699f350ae0aa0ba9d6d32b0dc27dd38a10b854eed4c49e3ad3eec4ea734f598d31b2379b13b6b0d61255db0af5dd8a5d70a65a73edb77cf394852bb493a4b050f4c468852cf6952d17ac1a0c4b07af3c8a6a34c86732dd6d2583d311ca76983d2ad63bd3c4ab53059ad6bd887c7ae499ad3231aad3e4f375ad4f2b645b⟩
def b790:Cert (0x44000200100010040000000000000000000,0x4464444444400400000000000000000):=⟨k 9 7 11 0x22748dd503a9acd2638545a84921964ac3d54689b50c7ab15d85d50e8b01a59eadb2c0c2966a4cd66c50d265a265acfb6d166910de0e0b24a8a1355b70f34c37adb327da5d42c36498d0b⟩
def b791:Cert (0x4000200100010040040000000000000000,0x40004464444444400400000000000000000):=⟨k 9 8 14 0x35e530ace150940d3d5ee31918ec9a3ca54f69131d1385ba34430f6f41a20a9f2a12cbdd775ba4bd72a13a4b55658723abdc6e58a7348c811ab335a3df391490c289bd3e533f6daa09e59faa9f89a2c1cd1674552c693446c34483e6b53982d606345aa86f5a4d4ef40799aa17b0cba9f2d7a732a35fee6fb02324729a1a1345a95884f4f9b18851fd3c684d306cb09abaf1dac16852955fe892961458276bb02e663e53134f59d3⟩
def b792:Cert (0x4000200100010040000000000000000000,0x40004464444444400440000000000000000):=⟨k 9 8 15 0x8c25099884d0daf84b13b9a6139e2f5a4ee6a4d1120abcae53cae144e9cf1254ba427a3776b1ee90b3192765689c41513854245749b3a331509e09a42e151cace846ea220a92a474226a89b537a66a8e52eb4698e8b6cb0dad1a6382e52233a79cf26983a7ae74106ad5caa4d314482e2909e841ad37d0982d2d46b1349a87c53d60e16d9c6b2846f4cd4e9b0ee695106bd70ad5e17d509c56b9827ad0b12c0478d0de9dcd7a3a714ef2f579a3deb8789aecf47adcd518e0b3583e294b39b828f8242dad26b020d7960a376b4e74047b4dd6cba0d4e657da55ac731a166b34f5ee4a82391ab3⟩
def b793:Cert (0x4000200100010000000000000000000000,0x4464444444440400000000000000000):=⟨k 9 7 15 0x1f28c6bcb9c0c167f9741a0206c675f5d06f51d3bad66bd2975974e8ccdaf954180d681d3e56a11ed33cd4ffaa0903428238a78a0b175857192556129133a06c6b5866c1d7ae0227a3709926f810688818163cf1b4933f526213aaf146609aada226b18144de9e282b78558c7235e2a700bfa784c344d6884e6cb68937887a724425974c723⟩
def b794:Cert (0x40200100010104000000000000000000,0x4004464444404400400000000000000000):=⟨k 9 7 15 0x216a702ba118439ad8d96c50573084f174e6f919a5f78c4a2eeac40164d59358e74a829a06926d16c573ceda1405b44cc6ac11e36a3c4a5155617f09e819def84f48ac29ca42885beda2edba41103aa31b4d0ae2901a4e6bdda73729b0f2b⟩
def b795:Cert (0x40200100050004000000000000000000,0x4004464444404500400000000000000000):=⟨k 9 7 14 0x1928cc08435b6127cf814c728b669071641d42b821347ab2260a04660ba43c1ba1063616be26b02d728dc1a2419ab0c1da581811e0d31358d78ca64b819368934c3b1a0d3aed6d96407d2c482c1d1aade1cd7eb00e8c64918cc3a5ba46a2714699e067adb9466a1f335613cf2b⟩
def b796:Cert (0x100040200100010004000000000000000000,0x4004464444444500400000000000000000):=⟨k 9 7 11 0x7340f25260d71369303b1be51875e28b09ba3093d46c1cc0ec744c149bba20b49e2f8e6bb4e8a47302c7b4ba69345aa38555b430a62335baff5725da6790a1e3d3f1a3caefd1292f4c29c1ebba1405da6caf9226143c7a7ecce95692a93699e77be91e9be5ebed00794f2b⟩
def b797:Cert (0x40200100010004000000000000000000,0x104004464444444500400000000000000000):=⟨k 9 8 15 0x26ef875e18a6c42936c49a041274fe190e1b13409d37da74230af1425567b6c4288cd46f5105f2c5126f19ed2218ee1e2f5e84aaf175e19277c6b58ad1063489c315ba321f2e8e049d1cad50fc66b684163cd96f1d92841155bacf0462f0c860b07f011be31e629bda6ebc73daa43103124cd9ee4da0e4a63bd84492d2e1e29568c4843f53a92e3c33580596206e93187b13505ba44985769350a0b3cbf9509932abb4a14d4ad0f3680f169b1e651b3daeb15f1751adb18284a5f14a86b45b6f8bbcf8600867366ac0f304cee93014cf942b24cf4c0e6b35af9cad0b5ac1b4e5fd5930569b09823aaeeb⟩
def b798:Cert (0x40200100050000004000000000000000,0x4004464444404404400000000000000000):=⟨k 9 7 13 0x18a07e87c817338cad3819714c8f57811702d174783b5c50aed4777d34cbf071a0b378c5502c07fb5a9a49e71ee7d05fd2271f4489e016c4e66ccd2248c92f9f391302d446d22f199ab105e8d49fe40e056a44f422fede199321b2dd0ff428464a24c52e3c78a444941e0e196705835a24e0be9b812b9d4126729cd32f02fde8cab⟩
def b799:Cert (0x40200100050000000000004000000000,0x4004464444404404404000000000000000):=⟨k 9 7 12 0xcad70aead522f8cd55af5489a385d07cf5519aec2011235273356b45a853512bc722169d0f9973f589a7481da4e90711e2b5353c30d14f2adfc0125608856e64d669f39268dd7649c8f07a9222b76a066db5b79e490f990d06917be22c9742186ada803⟩
def b800:Cert (0x40200100050000000000000004000000,0x4004464444404404404000004000000000):=⟨k 9 6 17 0x23690e395f212b1899c617ee66993e2452bed9b5f3c74b5e01a9ba64815cc4d25ee93ae3db0ab4668c48d89b2c5209242492769e57d35a93c1edbad22d9f389b4433c91d5a884e79e3⟩
def b801:Cert (0x4000000040200100050000000000000000000000,0x4004464444404404404000004004000000):=⟨k 9 7 14 0x16752f32637b582227a94ae2d33c0ab56e836493c8ce89e116dd6ab3b52bed4c9966b66d5a2493490f2549463d5a3da799a95f6cd899acf3133cf159aad1399e783dbc6d220e8c7d3249d3b667cdd6b107b6adb662b712ad88ace470b246497766326030c198d469f279f8d14290add88d4450a49a1296a8d5acc78c9108d263b6603⟩
def b802:Cert (0x4000000000040200100050000000000000000000000,0x4000004004464444404404404000004004000000):=⟨k 9 8 13 0x4cde2b52270449d2cdc72ad33c31899227a9227173ca5a59fb2fa36ad9696ff8414f1a9b2ab7a5aac2cce96a63db1521c782b67fb60966c90ce207b73ccf9ccdb2f6ce2359e212d8d58f74f9e29e599cccb98aa4d137c53db044c1882ad59c8f36b1e14836f940693e0f30724fd2c0c6ebe4dc98227b93123356a684e145325791a87c9e7e32cec855be3a489b1f49c2d421814c59a4356996a603⟩
def b803:Cert (0x40200100050000000000000000000000,0x4004000004004464444404404404000004004000000):=⟨k 9 7 13 0x235d305a2465761fab2506533361ac32949bed61830a68a66465714f14e889af7590c4da845d3e66ac0b9e3bae165b35a1214d6b136a3e65724e16d51571dd60b56eea24826ae16dd1f331ba331b0b4291460ace470b6e91a27e302dee5a87cf185b⟩
def b804:Cert (0x40200100010100040000000000000000,0x4004464444444404400000000000000000):=⟨k 9 7 12 0x46fbf0b62990d33d1385ac26b052889e936ffc4a62385b746109de44f79f6411868906f036e40f2aa4d1c1a73f54a54fd182e8e9053c198cd509fd3c1a6b44604e724250af1492213c2d131a34c308a11e4cd1466c9926184c982735df751fa68c53c1828a5344c962311b24a22cc0d09bd3⟩
def b805:Cert (0x60200100010000040000000000000000,0x4004464444444504400000000000000000):=⟨k 9 6 10 0xf2778d012e489f2b1cc7d7c245a6281d322d1789482c45223a9116beac46290275aacc46a2da074c8b266492bc93432e213⟩
def b806:Cert (0x40200110010000040000000000000000,0x4024464444444504400000000000000000):=⟨k 9 8 14 0x99a07b52fdc53c5ac940fd02370eb781056d4cbfaf9c16099e4e46f97c600fd5c74a4df8ea4f2fa3a1a8df261cc7a6fa86b7e8714b7001625c0d25eaf2e24630eecf315d1432264b6de78c9b1437cd0e638d5347e668c56e002cf9925862d5cf88fe4467435b1ae9f0336f4e9690d27ddb621b74c17af19a2fa783318a74f96451bab4f9c1324e96e7a457470b11a3db1ad92f53310b1fa7893a7841db9e65940236887426782c755928655bae2a93a4d51ab469d1a9f3364d171e8f6ab49a2af992a8119af18a4f46b34cec0a86b49b06d9a28db578bd28be254450a2230fe9e2df71e1d3d2603c59ef642bc03adb263351a73⟩
def b807:Cert (0x40200100010000040000000000000000,0x4024464454444504400000000000000000):=⟨k 9 8 13 0x1166f2622a5627504527634662f4fa22a5413c2c1d66eb9d3e529f2c97c3654e8ab4a81bed4281043a2489e8500abe9be601d5026f9d3c508e893620745b4eebac8660767464a8d0111307036492b439ad86b58224039e4a80909e24c01c86d11568cdd417abc5166234552e5402820e16c10a3f13648adc8804d5d5f607d046d311a247da238a70b3c56fc514c3c1e389d64b89b361a2d1292f1617503b18564ab7a0d418c4ace68815a244cd0602264ac45be2802b3a5ac406690293070605a0d0506759293193472e25f03b18f3⟩
def b808:Cert (0x40200100010000000400000000000000,0x4004464444444404440000000000000000):=⟨k 9 7 11 0x51a891273a48ffdafc52a4e117b92dce97a0c6d862385224ee792ad46ade44f860b508c352cd33acd05e988f088b7dac374bb022069172679584c382f1315da9d29c1aeca9d4134e3d3c261c0d1ac9c22c49a395e286b04f12c24985ba966446b69c4444137a7891e898cd50bda723⟩
def b809:Cert (0x40200100010000000000000000000000,0x4004464444444404440400000000000000):=⟨k 9 7 13 0x3ae95ab0dd27425f841080af52431e66d625ac127322d12349dd1394c4e466b5e84dd31e2a13251e50f15afb278ba4d89b9a061456d2bccf117349ccd66aefb58228dc50a3ba4621176cce9a2d53d0dc901e4d684c312c246ab72b734322f13a9a6be162a29b020ed022c8b68c834e97621176cf0b⟩
def b810:Cert (0x410000200100050000000000000000000000,0x4044464444404400400000000000000000):=⟨k 9 7 12 0x64acf2b07ba7e56b4ac192bd28b15b74edb03923ca5193b4e125315a943cc1967037dbc061cd64b57fe7b6e0ee9dad53a5100f2078b6e8e8b36f37c4a2cc7c94e28d4e1176b493e7cd86a77b8051a9cd1bad13db7e9c4f0b6af93bdcb696e18d049cd36a770e576d1385a8ceb⟩
def b811:Cert (0x400000200100050000000000000000000000,0x14044464444404400400000000000000000):=⟨k 9 8 13 0x868b002df4fe516f0e4680a6e35ca80cb534429e1e17ab82dd532d4c32e76a23359ad5c2983a2d93e4ccc174a2b198cd29c0ae0b4b9aa8643824dd439a2ab5a6aa8cfe517b0c8b74fc2405375ad4e8b05730119e97ac0d1d8d09a672bb1f93b4fd324fd305609376ae72eeaa245a76356c1761bfcbe528a8b982d2630122d3a5b1aaa57606482e89eedea83d68e19ba66ab924ac97f9424b0e9030a735caaad0105ca7d449e855a020bb26ab4387c24f828d6b23577b6c8a3b0d96da2e3baa9c0416d4ceb⟩
def b812:Cert (0x40000100200100050000000000000000000000,0x404044464444404400400000000000000000):=⟨k 9 6 11 0xa0be0836a36d3faad410d598d33ce822dbb358534e6b342bf86a3a8011a77c0dea47874602747c6b35a9bd359a3c3211755840637551a03152db64d66b534e6ea9cf1a13⟩
def b813:Cert (0x40000000200100050000000000000000000000,0x404144464444404400400000000000000000):=⟨k 9 8 13 0x216bd21c2dd68911278347294679063893467034cfa200d12753c9b819e89c11d8d0bc65689caa13288cc9b6607376c853c26cf8c79d289f76a9f4a41198f28b423a769faf44b3b0f468e64bb3884198c06dd1988503d357c0c6d9cb3159641ea992413ba160b44664c3243cf104c11a200685173ba68a14a4aac7990d4a418aa77b22cd224ee85c0d4e08f73247a273c6c39aeb28056d9c49fa6ab056a5ca1e9ced7a94845c9ba95f8e6b0543c33e79af152849e16ca15d168042c868531ee9256331a13⟩
def b814:Cert (0x200100050040000000000000000000,0x40404044464444404400400000000000000000):=⟨k 9 6 10 0x99a233a11325b66b04b9d694484e8996d9bec369933b6509b53b51268d24600de3dad1334890cb41ea50117b355885d17c8b32b139cd6859ad6a4ee49d9270b76944b5b04cc623⟩
def b815:Cert (0x4000000000200100050000000000000000000000,0x40404044464444404440400000000000000000):=⟨k 9 6 11 0x19324822fab04f144ca10833d13868b8ac1211d37db44e208cce9933a14f3b26993a68d1199ce90939ded4e4873ad17285a13⟩
def b816:Cert (0x200100050000000000000000000000,0x4040404044464444404440400000000000000000):=⟨k 9 8 14 0x2676ac30268893b4b4df2a48440e3551e1926f323a41614c57abe8644a65b59d0aa8427e34c9d1d7423535ca31b283b50ae0535a1649850b42264b6d86d166f51b5e36a3666a14eb11a0d6c9d10685a73aedc0dc4be489e244433561118f933cf146909e2556471182143c5d80731ad69c4fb3c4b3332da6636ced7da429e7b9f059bd2e0898d213b2609aa123ad1e9441fa83a4cce276966196d360636cb2a3342c16ab2960053a580058a8acb34a1905479dd305b49ba70369f6d61cd65b5726c42d94d2a405d1684d39d13⟩
def b817:Cert (0x300100010000000000000000000000,0x4044464444444400400000000000000000):=⟨k 9 7 12 0x3560b4688f0687317870449d3084f1a64537b4f141357df05a9dcc5132cd1109aad1f55356b4c795e73ac98ebf06dadcae6bac890c213bacd516b2db679535e0d319483d522e8b46bcaf23556684e465942e834b2f4e6bd1a8361ae55bf273889b3123d3a5829399353041cde96cf92274124d86d1209acac8b⟩
def b818:Cert (0x10000200100010000000000000000000000,0x4044564444444400400000000000000000):=⟨k 9 7 11 0x16a02c9ba664c16dd7e24111324ce9ecd6a3528d002d4a6b36c3fca632b89c1097c8ebdd4a609d576b60894dd3c5e09039ae53c4b5a9df29ab8ad9ad4a3d4bd083fc9caed845d8762945d59158b558d5d0ceb⟩
def b819:Cert (0x10200100010000000000000000000000,0x14044564444444400400000000000000000):=⟨k 9 7 13 0x990893a61e3fc9d40ba6115a2448b59b9d5018dd2d0bc8191c6e7729cf3825a960b549aae8b2c322e19e48b466b9dda952b5a91178d06d1741be3b248d6982d5281b7571b04df607c296861c859b44265d774e96aa07f3b5a8bd3e4dd675e0d7a1822cd395973⟩
def b820:Cert (0x200100010000000000000000000000,0x14054564444444400400000000000000000):=⟨k 9 8 15 0xda3c128301b0497515faa8fd7cfa1ba8948a3e82832fd26dd32b42e60c480368b61acd46f6b5840dd4db322f06d128e294be58afca74f0699a2f6422d9c5678a18b74b3845a8bf86bd87a373989f6a6115ecd6a51a13b5a45959d70b41265824e9c10132112837868a24a5a27468991ad38553d09459a51289918d6d14094919cdc68a7594d9ca2611705d1389b740904c17457474fb6dd19795ea0982e89b5304a2758c1025108b4c95098a04a59320b849945c12c088e999210b9acd2632689fe5419684a2fc663⟩
def b821:Cert (0x1200114004000000000000000000000,0x420440410400400000000000000000):=⟨k 9 7 13 0x2565224d04cdd718ac2ce1e954b5ca0ef9ccd227160b60909324b2a1ade2d0b47c384af04df7326b4c92a2168c799ad52e3f40971903827476a0347830558b35586e54b44351ba7be43751ba75a7b9f0d4e3f86e3⟩
def b822:Cert (0x1000200114004000000000000000000000,0x1420440410400400000000000000000):=⟨k 9 7 12 0x3550b8f05962194b4cbd2d5acababbee69e60ae2f0f545980f567bc82ad5383e2dd2f9e665b7a8b9eaa70ab8cef3c27007a3442854dc95e5c0db830667b49ba02bf996a3c121660e6a09aa9e7b99d35662bd7aac33152ac178b5593dc71352d643⟩
def b823:Cert (0x10200114004000000000000000000000,0x1001420440410400400000000000000000):=⟨k 9 6 9 0x5556900a67970c315cadeff4f09ef9585aaad2ade19e4abab70792181359b95ee6e5ef5aade2f94b661603⟩
def b824:Cert (0x40200114004000000000000000000000,0x1011420440410400400000000000000000):=⟨k 9 7 13 0x116c579e20c1a9c9e116e158e2dd2a61484af20f4c171b855aeeeeb789c2c8e1c1c38a6aceb69d5d40d9e30e069374014efb6cb27da9093ed568c31269759809b4488497637cad026953868375ac7c1fd33ce86ee2ba0abaa52c0e1bb28b129ad0d383056f323845ad4d1f56ebc7b5ed49e46589f0f2b⟩
def b825:Cert (0x200114004000000000000000000000,0x1051420440410400400000000000000000):=⟨k 9 7 13 0x161ba84e9953870b2503e570342975aa0228a983294a825d0517aaad12604f2b4270340ba885ca56408a3ca49a6a861bd33a609e16af4e069cd715db51a8de3c86862652bb013cae1d23aeab95953b6edae1d4a8bbd375a74c97a91bc952e6e1532bc2f36b518805d56e9007a344b78e3695ec421f5e069d3a235654b5ea20d79532bbaceb⟩
def b826:Cert (0x440000200110004000000000000000000000,0x420444410400400000000000000000):=⟨k 9 8 17 0x3d69383520ad3a5a947779bd6645109738b218646af369174dad58700b4dbbc7bd01914483c87218d5ccd86693be7b9224821dac110421ad89bef892276ce2b15bc0c7e8a49e18f304f0327090260932e1cd8980ef6b2b5375de313c4c560acad5b2b53dca14576cd155698ec98692182784139c048e2f39aada4c14561cea98ad00b799038546a07c055a9527c5ba977521a80c0b159045caaa843755382f5a1457d5dada8f33255143521439d4d90ab5ef1e550061c6a3aa8dc643649060af435a6199c332db0ba4e1e770222c3039b17a3⟩
def b827:Cert (0x400040000200110004000000000000000000000,0x400000420444410400400000000000000000):=⟨k 9 7 13 0x3146dbd0aa68a2d32a4708b6ccd9a02c932aa8902178e07ed3142da4ce2621e9dad11437ac8690525b2a7aa404d5292d9db6c105bba9633446f4c56faa33dc88e8675e0df4a93ce046a9e7c9ebfcecb40980a1cd62b64f6e172966b7da5c11a6d19a6cf4b41890eb37575c66d164cc86c921955e9e1057525f5663⟩
def b828:Cert (0x400000040000200110004000000000000000000000,0x400400000420444410400400000000000000000):=⟨k 9 7 14 0x6b75275b16ed2a61db820958b427a7ab0464c3882562d96f86231f93e2a9aad326d49ae8609b14949a7c288f521b547834646ef302354d78cd2173cec7a5ca9d5d84888f3b9fa759bb6a7705e1478c1b9826cf06f90e6b086c32bfa3c6103d6373b1b4bbb1b636a7725d9f75b9b3d2e26830474b63419cd63368f26663⟩
def b829:Cert (0x400000000040000200110004000000000000000000000,0x400400400000420444410400400000000000000000):=⟨k 9 7 15 0xdafb75b8861b45a17137ce052053bab4f12142c40ad9af01d5ad2a3176ceb2748b32075ef7b11b34b9ca96334efc18cd3bc46f4c950426cc86a1d0b19b8715a8362e49b0d521def97bcd9e9fa956ec4022183a563c56c7341b2c52b047ab59566c49ae86ca4378290efb5a846cf4bac8714bd08490c464350f41fa832b31cc66830ebc1ca79394d97035735cf3⟩
def b830:Cert (0x40000200110004000000000000000000000,0x400400400400000420444410400400000000000000000):=⟨k 9 8 17 0x18936fa79a9b0d4064cf05e506aa2dd004dd3cf311c27afd5d1808a689d6a58bf56026b24a15b742841bb5a1424a13d3b67534e90a79d674fc1c9b6fd767a051b9930c6334991c4292769923156648c6834ce1d490368171498136a320fe46ca2c4ddf301a279082252a527c2a76fb689f2a4216ce2683386373052e44d3a518f258a5faa0c476ad7dad03db369b95e79d8d4105c299431aa800e50e6b81b41330ca3c13e582ed58adc0cf49271709d3c56db284d6f9e08392ca914d59ce6dbcf3b6dd4214cc6334994a83428e49394f10296de780b1c926ca024bdd05016bbefb6db704cc6239c82db3b1a801ca6639e4d70c724bcf229d93⟩
def b831:Cert (0x400000200190004000000000000000000000,0x40000420444410400400000000000000000):=⟨k 9 7 14 0x336e50c5e539a401a2d2d22456e0ebb5dcb8ca80b60a03df940696a5742d08f4c062a49d1a8c564001503ed331e73cdaa1abc2c574b4b91442f39cdab35ce71e8c71a4356ac0674cd3146ba4018338cadf1b4835e55e884e97fcb5603026ea77951af24813152ad077a8c0073⟩
def b832:Cert (0x400000200110004000000000000000000000,0x400004204c4410400400000000000000000):=⟨k 9 8 13 0xb563cc283a030388b43804d7380c6244187a67352b9ad92e0809e262966b3a66b80399a88066335a9c231069841a610ad9bd335a74f369ab1313356ac09dadca3de6019ce4a3354e5898738180c26ce5407359a0c850e7c9027a34dacc80943a7e648099a83335426562c3980d0719a4b8f261b5468ca3b198ac06a4c5a84e28ca12a9826a915de4076cf7251dd200c1548ab15a8f36f974601ef2a322dde74807b6674c8bb6c15a6482f9b45f9755ad50322e956030667b549b9153231301de78aa982a8d187355a99e2f5307aa5a10c56df715bc5f93d9bc7b174e0734604ceb⟩
def b833:Cert (0x204110004000000000000000000000,0x440000420444410400400000000000000000):=⟨k 9 7 12 0x1097ae74638809a63652ae23d438c3dc8107188ac2063f6673566ab09bbdf0911eaab0386381e8e1456950462b5eb65a6341b2dfa1d1e8cb59280e9bd6a9f387152a456663367290db741ce16ebe9df77e92963d132a3d3c1acb5ab0dbd5de96ba5d09e6db660315521160e5b14674ceb⟩
def b834:Cert (0x4000100200110004000000000000000000000,0x440000424444410400400000000000000000):=⟨k 9 8 16 0x965549ce4b9814945fabe7cb2e6082d9756e738b15bc132a45ad59b2db0438aa9f240ba8eac56a912f1c79d50a93326f9f3cb919c1c17e4f59b0d5a9ca9609527d5886d7aa1cf3a884306b75d172378fa3a999eabe519c5a339bc34a6f97cfd3464a821d2fa7c33552f56eb8511e2eda6f853d49b37c00ed6d7b9c2a5885662b7810aa7aaa3abd6655ead1cc3d2526188399aa11e94bb8498425f7758f4db9d7772805cc7cd7afa9ce54233254054e068b15ab54e15e813e404f16635c953567a04b⟩
def b835:Cert (0x4000000200110004000000000000000000000,0x440100424444410400400000000000000000):=⟨k 9 8 11 0x2950bb1164c66b358825a592316b354fc063fcbd1d0cf358861a04c3649b1fb9a3bd1ebc748f6e0d48c70301dcd21a19406b986ea4e4a972456667dcc56ae8c83b6ca0600683559bd709300456f29aed6a6301cd68369aa102b7b8ef51a6d133a6538584e9e3826ab5d6c9d2d90a189c5eab8c066755a6b05fc715abc4c401ea7cbc3233032a566f5c24c32d0270930039afab⟩
def b836:Cert (0x40200110004000000400000000000000,0x4440000424444410400400000000000000000):=⟨k 9 8 15 0x4da3de978640594b05b2df20a68587b78f2a492168e078b4b7c90589226b590b5bef27a10adbef810a0664f15e690cc9c22b35a0735ac4c852a12d173d1a2220157d5c6de61560c5aa92a5026a3d295d9924b5f56c9c105baf9e3681caf152d614052e28f070c66932a7a435b9e0ed3879ac4b8da57e3149fac0d618b33668c50a9134a9a5964b3033a62b5bbcb203d761b143a6233afd7725442819cd3acb6f510d62e1c9683⟩
def b837:Cert (0x400000040200110004000000000000000000000,0x4440000424444410400400400000000000000):=⟨k 9 8 12 0x89be7bce8558a62136e082b40fd02ac4f499b321b43cfa7050aa9a0d56ee4c5e6c733ab8f1a05589e9351ad4ab74693ca6a3588d5cbe3827d5be6b294d2e5979f054c669b0a9037c95f7952740808ceb24ea846fe420cc3589bcde1a8cbe6c4d2649d20c59988d48b446930265fd2cd84963cde66b479ba4ed99cd0cfb53e61905cce180b4d36ad057abd3e937539ba3c628f39e6d1528da6d46ee1a80b28eb55f3352cffadf728df166ac4fc603⟩
def b838:Cert (0x40200110004000000000000000000000,0x404440000424444410400400400000000000000):=⟨k 9 8 13 0x336d977ab45ac7b4e88cc46dd2603adadc19aa5e28008cebb9aaba4e141b42fb6088d81801829d3e4dbe063be44675f4de9e737cd67ab4980440f7db22e99c43003e2d13917e09bd322e9d68880db610822078a0d1103d1aad9d8e0a4da79c788cd9e2d425841c2542cf2a924b1581d508fab89ac39446eb681533afe9f8d178956f1690d9e2b845be16bd52afab89a7513589a222b283fae9cf479b588d504319b4479b588c301813⟩
def b839:Cert (0x200110004000000000000000000000,0x4440040424444410400400000000000000000):=⟨k 9 6 10 0x5c8288c569b742df3a372c401cd708970398cf2557dd06817c42b05c18b80d148693d570b41c15e6782afab20ee913bf80e68ceb⟩
def b840:Cert (0x204110002040000000000000000000,0x420440414400400000000000000000):=⟨k 9 6 9 0x1a9e3d180857611710ac38b4cb6bcd914598d81f1e5b439df32db6a6358984c2b71e2a3771b34f9f49c0ae2b⟩
def b841:Cert (0x204110001040000000000000000000,0x420440416400400000000000000000):=⟨k 9 6 11 0x568d633879ca3bccf3f16135696aa4f1e8d16d1152d00bd54e3de0c84ad28ac0d68b5ef06293be76baad405e882e36e174e22d527aa9c0ae2b⟩
def b842:Cert (0x204110100040000000000000000000,0x420440417400400000000000000000):=⟨k 9 7 14 0x922f8caa39c46cd0ab35fafa5cf849d954235645bf1ba9677f2d5f8f474b7cbe102b15abe8f8e379ae75a6837e8f89c2ac0b3ca94224aa526342cb1e5de6ad7e0a4e331ea12c117dabfcd1584677cf55ea1223d52cc0b6fb1d2eb641b0b8ac2686d3630f54196b15daad3c2c2698f731b4a8a99811ab3⟩
def b843:Cert (0x204110008040000000000000000000,0x420440517400400000000000000000):=⟨k 9 7 11 0x625b5eb59af788b6689d043256875debce62a277a9a6692a42e64c1a7dda966db7ce7d6f5e171b52b9d18325eb0679b6126442146f5284d4bd56509946fe9a2d28edb247a43e056d54cba5192f5e29bfc0909916fc7aac72dbe0d8f59d20d2a3e61715a668ba267b6213c7d36d823ec98f70865d28c0c60ce2b14c8ab8229aabaa3322d9cd3215ed0688ace0d197cd72d5c48c0a166f5ab3⟩
def b844:Cert (0x204110000040000000000000000000,0x42044051f400400000000000000000):=⟨k 9 7 10 0x46df2f5f25ae1280dbd11560bdf457c8dbc455a9384c26f9c274f8df32ad29c274f26636315550e6835a7eb7dd68ab4f81c7198ddce13f1a0d7a82e96fd257d9a84cab02cb28c01a20cbd8dd50663d83ca80bd4a9fb9f08375c278b1fd04d53f5506134eac6c4f1f0877a02fb315b8c2b⟩
def b845:Cert (0x204110001000000000000000000000,0x420440414440400000000000000000):=⟨k 9 7 12 0x467ceebc31245e2527c935f1de515c6738ce1c99e30e616eaa4202483aa6ea4a041589290c7a44842b12bca93aa6db5399cd266cf522b4d88c26126c655d2d525668ac1577cdd6f9cafe2f6699ea441b45e77395605a2d2bcb6873218d6ea4383aa9315aa425c25c413653363e9e53931aec540d723537ace7bccb690bca930e659524065847457f31b274a4fc7a3⟩
def b846:Cert (0x204110000004000000000000000000,0x420440415440400000000000000000):=⟨k 9 6 9 0x1aab5e0816f9d4b9508c8fb00a8f94b4aaf9ab6189e81adc71b4c7311596247f99aff96a6f395fae56fd2b30db346dbf59f3d043⟩
def b847:Cert (0x204110000100000000000000000000,0x420440415444400000000000000000):=⟨k 9 6 11 0x16d360dfc24690f0fb51a726ea25c084d3bcb9714cd34e7599a15e5b549b106f751bdd78919f590c469cd2bc6b849b3e1ab391b87b2d7bcd9c2046dc4b452a45527595a5119d898d7e3⟩
def b848:Cert (0x204110000010000000000000000000,0x420440415544400000000000000000):=⟨k 9 7 12 0x1d506bd6f7f07cdd747aac77bcc6e8552af0b36709c2f07588d4073747090236743d4f9f39c711a75e7aafaa7cc2b718cd4133739e1fe0ea12db5ebef45af7a93419d2b33c8adfafc68c4b91ba30f566f79a2afd643⟩
def b849:Cert (0x204110000000000000000000000000,0x420440415554400000000000000000):=⟨k 9 8 16 0x10910b403e12e395a433eef356988e73efbcd59b99a01e634d8b5e85627341b7dda2137423d7f94269eb225ad708d42528a452d19932da54b4236a99abd61026c313367234f982746e3f1a655bf836e35a1d6842592f7baa13c2cf988df4d02a11b87be6f5d13270fc3c166ce3695f406be57bd69a3e1aa684ae813d063464cb6c11536d4e723741f3c605cab6d3a673499ab17c2f3c67398d67ce5d1b8e9605515392690983a0ce69c45b54c56c1502dc3dc9bcd3835b251987ca8d7f9522d0a906accb6b8d190feb⟩
def b850:Cert (0x300110040040000000000000000000,0x424440414400400000000000000000):=⟨k 9 7 17 0x15f741be0222e8a6f8ab6ca2906cd6813d342717a9766300d88353250049e1f74f484ef984d7bed9c6d029abbe68f49cc2ba8a2dbc52a22da643bd9384d908b673948a418c1ebb67094e7f5c0d06e59424d031eb31ebb08321136bd39226d32785b5641dce6f1aac96c84a732cd937738598735b02b424df1016dca9be11a4322d9f375fabe4d2006e8bd70b509f50585ab3⟩
def b851:Cert (0x40200110040040000000000000000000,0x524440414400400000000000000000):=⟨k 9 8 14 0xcaabc35ab532716aa05e5fa69976ade69938bc519926d940a0eca042345c26caa4c2e44a064d1f0d4662f166356b8cb171946617c333dda9174562fc58cc27423264ec9ea4c6f0322d7176aa4a28679345d119861936ac52b46cd36d1233be7d3773a402de6f17a318f348fc47cde6b13719245294f86815f388b768be5cd8d5c4e309c6de2e1f0d149b3e271a32acb24cb181548b7d94e4532ce0be64aeb03a9b892cae0b⟩
def b852:Cert (0x10000200110040040000000000000000000,0x40524440414400400000000000000000):=⟨k 9 7 11 0x23596906e369be8cf32969579cff3c7f30afde6ac75828da5504632b9a27328dba98cbff2641be1e66249a70a51f6df109dd7490509a075e296193c2dab8db1b746b4793271b40bcbd511394a1719ae2099595699aed1b6eba59a69cf4984dc2e9b7c2195ba6699f3⟩
def b853:Cert (0x200110040040000000000000000000,0x10040524440414400400000000000000000):=⟨k 9 8 15 0x748a9720b2f3ae6bd50ba672f31c4dcdaec3a7c924fad78c956b9d1c149c705959d6c4c34c8945af97cd761bf5cbeb6b0a3f00930b1582b0634cea528639a6e962dc6b9e5274c25a7626ba264924cd312d32e0274628b3582f2f35b25c780245235a74b4c1300b9e2955170585a0dcab0c77989abad72c74ce5734ec9aad6acdad594eafd340a8764e06db282b3e5ca1d36cd77f2995fe75924d4ab2060d8c1301c76b65c12661716235abb571870ab9ac558b9f24bfaea6c7a982d96957f58acb765a4c32743152acad8b5cb1e69aaa959ed4cba520b4dad7b11c76bf7e70b32b1a8ab31833⟩
def b854:Cert (0x200114002040000000000000000000,0x424440454400400000000000000000):=⟨k 9 7 15 0x39a47b164f84b26f9c1ccd36d976a25e2f9384a2ef98e756c33b198daa6172248d2263255eb85b39984c2b01a6b647c93e40f8688678bd5b8c06c00bd6a14a74585f462e2e13e1bcdd047909cc33d98d0bfab89c6f378969e6d177ce135545c41cc0cc69924889c3f50bc49d9342f1416e13ebde6ad6f35ef3a0ae96bdf0ce2b⟩
def b855:Cert (0x200114001040000000000000000000,0x424440456400400000000000000000):=⟨k 9 6 10 0x1276c8b5c12558a7878ed41364d6b824ab45ac7983a45af5f8f8b24e950b77c7a3f4ead3a625a6e99a516f9b1c64590e570de6997eadebbe74b6c997a71d29c7ac5334e2b⟩
def b856:Cert (0x200114000040000000000000000000,0x424440457400400000000000000000):=⟨k 9 8 15 0x3a5ef9ae3d88c36884bc8f184d5c23dfaa75c56e3d4e85533df25ab4f7cc26b5f15891415d64b7327c78479b7ce299295e8b4655f4d31ef90df457a3d6f9ad7a98da54eb7cbacb77b925a22a0e15edf6930d833f70dcc597c9af1e2d51b7a2c27eba3e2c6bfdb4549649b089a16634cb82501135a6f37cf54649b089b8e92ea2cc12b5dd22366b42c89ba84d3ac2759226e3e2f1788cf21fa95a663d32fe3626594235fc4b5ff694e42d56f8f55c655a3ac916de61356a0dd5a63b6278cb99ac324c5c64eb5a65fd66ee94a6752545ee78b4f8cb519ec99f0199284d41cd434595a166b5728331b95bcde2d2debbe7c3⟩
def b857:Cert (0x240110100040000000000000000000,0x424444454400400000000000000000):=⟨k 9 6 10 0xb7032548e80ca2c26a0d732a24b27136bb6add27e3a536457ea0cd862b456026a0cc7ebe725a2a27a3419d662bc2d56b7f0d53c5b01b9957b5a0cf76c04063acd82630deb⟩
def b858:Cert (0x240110002040000000000000000000,0x424444554400400000000000000000):=⟨k 9 7 13 0xb993e893bc8b51255709c1448213219ef368d6171c4593fca012685c2b942cb8f495d7287b33852bf9497552346b10661fd9daa0e8bbe639b1e265604927a77225ad5715fad51100a46bd057d4e3⟩
def b859:Cert (0x240110001040000000000000000000,0x424444556400400000000000000000):=⟨k 9 6 12 0x629b78a9537de82bc0954afb08b45f17aa5444d104b27a930835924bc54ee27c27a3668b4a889c5f0e32994e6790e62ce66f9cab72674e79f14abe2dd696a73c605ab02b⟩
def b860:Cert (0x240110200040000000000000000000,0x424444557400400000000000000000):=⟨k 9 8 14 0xacd102da2b06b5545eb95b0fd4cf5474cc76ea8887a78df7163108374b6098c7a511e274d39a293709b8331baa2d28dc88da047cd16c56c4cadeb45c08a27c62b2bc0e92669cd737dc0b0e4ce1c6d2a03f99ba8b34a7794afea87f1c899ae52572ad06b971f9265523c12824e0b0dac2e95981c908eb3549981a2c96f5d8426aaab2a4cc1a4d936303132bdae6ab04537ce0caff2a441993⟩
def b861:Cert (0x240110000040000000000000000000,0x424444757400400000000000000000):=⟨k 9 8 17 0x4a9166e4cd322974b5e908a8df3132b91af5f464d4b1384816e309a2113666296b25589d93546c82eb2828b25c5d08342f49a25492eb360855d8273acfad10a9e288d09b260f85c7f99211834598fc683789bbe8025274c910899ba50779fa925e4421336755883306c983e8a10661344663c2f13c360f2a31aac0a2d9295d086cd6b09a23d586334442dc3cc9c684d2864410a1624d14ee842cec86218f1127734c153a906ef7f0f4366b5bd7c3⟩
def b862:Cert (0x40200110100040000000000000000000,0x464444454400400000000000000000):=⟨k 9 8 13 0x10df7e1fa6c9a2622b2c324c0c4c77936ec31537d157cb66f4e18244d31c4d11be509759275878b08af727b49378c2ce916d1929576115c4db23822eb577cf6996748b1174df7b9be68c56f4fc70887da4cc12a71b40a4bd5827b348371b56bf08638df3e0b315a640b0ac56d7ab4604f9a25bd8969ccbe72bd57dfc79c6ace992a0ea15266f34cff8bc7c238d92c2a905bcd2ac0becbe5368d6dabe1b049b5c79cc55abc7a32db8219e5d36b8fd7aa18d5df3e1b556b607b42a8af0b4db67264552906d93c78638f66c5e1592a6d37da2c68a4cdab152dd84e0f9e65f364816f360f0c2a8aec9833⟩
def b863:Cert (0x40200110002040000000000000000000,0x464444554400400000000000000000):=⟨k 9 8 15 0x29499fcb51208eae97d9d2b80a4281fad5250578e14758a8540ff225e4424c819531c950c64980c3248e60623a51061852986035d2fb3bce17a5919f02a062a08568c425861a233ade9e73cdb8b846acb6a330a79ae3a52dd84102b03b6779c2fa01688e4685f0b84e079cce99244bf0d1b9dcd918835bc4b17b6784c83af443cf6db32270b1585c899cfb25bf05e99f3ecf64f9896276cc4b766cbe73918335532f6ba13991306d9750c48ac274b4cff648cd52f9c8d59c8d07eb55aacce6e62989958284ed984d36d540d425b30982d126836978be573503107cfd64ad50b865511304c7bf799ef73c57cd9300f885993c48565e84faa5cbd09f59ccb6b842b6e832c9db35648f0b⟩
def b864:Cert (0x40200110001040000000000000000000,0x464444556400400000000000000000):=⟨k 9 8 15 0x22d0da8c0a91059582844e08c8695731b0a546053d32dedf74efa4c5e38d410b02b399d38db1564d20d6d5b7cb6cf4bce566339833d9af5d3245cc8492ae4213c4a87364b89e77caf0b3da49f2cc51b382da3684d3a67328fbcdd1c459b81a74063566379a642a9084d122c1b587d304e983d3e1a74c93f9c6a8c966d39f8cf6f5016e101aa3272109a6636c1193c204d4123318adbeeb4824c8e6cb369139ab3⟩
def b865:Cert (0x4000040200110200040000000000000000000,0x464444557400400000000000000000):=⟨k 9 7 12 0x69850b55aacce106f36de559b2d8a3e313496ce36c5310837d4cc6b12c8ab48b7c370922d9c67099cde695712b3faed60bb9d9bae440319274c6933698beda3149a30acde9c6db6e7932110ab49ae7af31d7df88f9c834b13758af2b⟩
def b866:Cert (0x400000040200110200040000000000000000000,0x4000000464444557400400000000000000000):=⟨k 9 7 10 0xe1aea8ccb6f538c2a5446d4ee968a298b26af2c4caeb76c9410c0e4b0ae360a701074a4bb7dbedaa4a02d92ea77f9fbd3994c5d2f1ee8560673746ccdb992441811b85b064813acc673c4c1cd3ad39bd3⟩
def b867:Cert (0x40200110200040000000000000000000,0x404000000464444557400400000000000000000):=⟨k 9 8 13 0x8a8a7cce6a138626ab4f97cd169122b8dbbb7295bb15126494a6576e6fb5989412e0f9128dcca998ecd17bed19427195b0cd3934eb499261cb8ca76a45d398490c34cc090637a79ce1b6fc1014a517e499a0da6f34c9f7db0b6c0b18139966c26707b4d876dd4e5122883609832c2a6d311c4d476998e5499340b52900478c031bd35678951827705a8248ab884272931d6dba8209ef27c42e45d4e654d84a5818f6992604104fb3656689849b25b04cd26c319bdc66132eb9a6f9bed2667331bd3f1b2d626711e2f6ce268394c1922a714426f34a917448c252ed92cdf01bede699381f586da580ddfb994c86f138a6566358841d20eab335b9ced366979be34739ab18849bbc9f18904ca6f4f0b⟩
def b868:Cert (0x40040200110008040000000000000000000,0x464444757400400000000000000000):=⟨k 9 7 11 0x68d8271316e57ddbc4ed9e26db90618fb2dce653751af9f0b31066ade9fac0f58054c4453525500eb426aa559dc6ba2b9cf8f3e76b7b695328dc8758acc6990a86bf9c6aeb6b13cacb354cc8231a2db31bb34899bede6c30b3544ccc990dda511d3c4e096b759c0dd48be7c6274d225b3565adce674feb⟩
def b869:Cert (0x40200110008040040000000000000000,0x40000464444757400400000000000000000):=⟨k 9 7 11 0x1569460da21812419a254ea674b67b9621a493651913a4224fda6b66f4c3692583d328e96624b07a744df6c04a09ca8c3e9c6ddc97efb94b1484eb2a126e966b3a69cf6698f539ecdd3f162ab32cdb2d26e992e984dc1e72f8d5b2dbe48cf3558490c4cc66a09d304466376b9d0a9a13⟩
def b870:Cert (0x40200110008040000000000000000000,0x40000464444757400440000000000000000):=⟨k 9 8 13 0x9300d585cd0446c0c3d3ce7d9625b3d64899010696733a6635abe9939cfb27cb660cf105bd59d46d81a05671b628cf46d31c6f9ab621f116c53101eaca7699f317f4d2a146cf8c43a76cef2359af3e5b019c0dda6518f65dda18e36953c52ceb1139e10e9e0d300cd59ad709d1cdb6609509274f39924ebab37483362c66833fbf610dba1536022369d7540adba42312c3ce6f4df6b0c53afa153566e964e940ce886a0fa819893⟩
def b871:Cert (0x40200110000040000000000000000000,0x46444475f400400000000000000000):=⟨k 9 6 10 0x6ae11e69a89d078fe80b11a25c461306f8e2b7498ea2587483719a2cb103399ed81e33db85f16ea8756723⟩
def b872:Cert (0x200110100040000000000000000000,0x40464444454400400000000000000000):=⟨k 9 7 12 0x24cd3cd4239e36d176ab4e36c169956744f72e72a41ab4822a02f472457399f1aaf98e613195216ad5988c5bbf4a4e77a2639c2fc0afb55a67b7a89905ab306645d2cfe91a993d5ea84e26a13499f106b566fb7ca1093fa441ad5df3d4a37f20570d0a2cde92926442356acfc781d61942a48d40c5d660e5484e2b⟩
def b873:Cert (0x200110001040000000000000000000,0x40464444554400400000000000000000):=⟨k 9 7 12 0x1543bc8f50eefb6a889833527588c26a1017ae843ad06973d1a6742517e3c5c65516948f22ced56af9e8d50bc8805c176b65f9344fc5a97382e49d08c6699fd5c467066558cd4629087afb36d995a664be53178a5484e2b⟩
def b874:Cert (0x200110002040000000000000000000,0x40464444555400400000000000000000):=⟨k 9 7 12 0xc56ef25c40b439b502de4d16235c99722073521cd1a0d91ad379b00c210eacbd26a884a266a2c7a03305a2371bcdf556113e4fdf37b0fd4799649957824c9acd693049993f5925b7d4d17d6d96651f95a0c1e4c8070996d0222745a1342cbfbcc050909e1705a44e2b⟩
def b875:Cert (0x200110200040000000000000000000,0x40464444557400400000000000000000):=⟨k 9 7 10 0xc108a235a7b4eb15f137ba50bb672cc94ce85837ea6b618e5d50f66739a2d150f92d07198ce8d6baa956e1560b559bc48810b3274a09d7816b9270416fb4ef80237da45e04902a412685a13⟩
def b876:Cert (0x200110000040000000000000000000,0x40464444757400400000000000000000):=⟨k 9 8 14 0x13e308b91ff93687c78437df27c18ff55878941817836a915c22b6de33f5e54d7a94063919cdc51e190464cca6cb31168faeddf6826520dd3adce9ea4cc3c97ca1e789aa4ce0cc990dd58a56517248362d119a87db7ed9e251067f5e24465735a274322647bb0325e4836f4f18ab67a913c565675fad1042cdf388065532c9d1874a838dba236b8d925cfcfa34c9580cc2688e08c998f52aaf36db747c02fd8ac9e1bef47e1331eb8d055991998380c3cd9145c170b6451f4434b578fb6c92451e238499478910b2277b5599c6a59b043e62731ac4f1827c2a8aceb427c3⟩
def b877:Cert (0x40200110040080000000000000000000,0x424440414440400000000000000000):=⟨k 9 7 11 0x1b915a9ce32846267361a3e012f954855e4cd9d2f313bb2e1379be3702a558ad2a05a54c4dd539f8227d5bcd2afbc944391d709cf1398a9b0efc2c2f3c6264be31ac569b3e988d57df72c433de28978dc2ad6a4e157a3⟩
def b878:Cert (0x40200110040200000000000000000000,0x4244404144c0400000000000000000):=⟨k 9 6 9 0x8ce31f3c7bae8dab75bcc2e7a58b8c956ab43f1b278eebd5daad60de3e132a21ba61b9b2b3d5df374f31e690d88ab8b3e78356bc64fbe8e192619f4d8c957c0d9a6d22e55d5b13⟩
def b879:Cert (0x40200110041000000000000000000000,0x4244404146c0400000000000000000):=⟨k 9 5 7 0x26d521976582eac665b549a399b34362d759dcdf321a388ab⟩
def b880:Cert (0x40200110040020000000000000000000,0x4244404156c0400000000000000000):=⟨k 9 6 11 0x96c1331c1c5e5324b6df0a887c5859cd808524add071b4df5820e93efc59d60b24ab2c93386b4b5c1bb37526fc774ba4ebc221b2483527a3755a60e3c6b⟩
def b881:Cert (0x40200110040000000000000000000000,0x4244404156e0400000000000000000):=⟨k 9 8 16 0x3cdbefc44a44fafd537cf9be62370f95c5bb375e3cf99cdc670d12e2ef91b4dba02ad598ad4ef1352bc9555150fa6d5097caa4227e75a15f548c43eeab5884bdcd0d56f822667b2fefaf93225f345b89e2f1da70968d5957a32dbc47dc6b15697c33dd596d79a67bd1aad567d30d058b9720985aa8fe4a52ed68d5aad4a71629d085956434db1b6872a4c62d48a933d7c21b8d51aacfaf17af760d684e641b06ce638df4e53343e629347e92a525f3f2783558c475b044d9587ce3691d89498139a2df1f17f9a2c0b4c5ebc946b35766d4f17afd0ec121af1a6dbe68cd33a7657664a35dae1685b8d1bf840864109266f98553b7cc10cd12ef85ccc7a6faf855f4d75bf47c62273474311bdc1103066cd6b⟩
def b882:Cert (0x40200114001000000000000000000000,0x424440454440400000000000000000):=⟨k 9 8 16 0x1d4d4861b4c1737cbe799c660fc16ba9284381ac7c2ac98cab11ac5fe4d85cf4b4694c69b4b9825c3676354b8b55a2e61b58b3cd91c22d724564322ecf0ab2665921b03920ae492a785e93ae210631f40cd076b7eb0ab3f7829cca9ea568a889c72e0320d9b0f26b3706f65d82765d7a663c1ccd91f49b42be97322bf4e9fe9abfa62b26d90d2e637b52acc9222ac99e79855e95afa2a2fd86d24dda95e5cee67b4e6c95f3e2c669cf2b⟩
def b883:Cert (0x40200114000100000000000000000000,0x424440455440400000000000000000):=⟨k 9 7 10 0x158ce9f6399c2cdc1855ca9738cc52df83acf37f5361575962783668395a319b30635c6de2872989c37df88ab84985cc36c6d0af88d983e1d2c374a63711a24e18e4af1ae3354225b7d246d86fbcdc643⟩
def b884:Cert (0x40200114000000000000000000000000,0x424440455540400000000000000000):=⟨k 9 8 13 0x46697af2619322ea72784df16a0e6b2b46cb5b6f166464f1d6b4625ded2bf8f8c551aef6ab1ab952d64379ab583739c5eae8dd6b6d8047b6645b0da0cfa6cb64ed708b57ce2d195b8e7255f92e6ab75244161732a266596631764d1316c92acb883fc910c5974f9a40cc73c5d98ea0ceb244d87eb85e0fd2c42acaed50f62d706c474eaad7c5c395c7d18974b4f693762fa6f1156aa5cdc7f5caa036f0d80acf30049e3074b4b8e37586630c6e13a9e6c33718e4a86b39a9dc93e9b538247cb66b590e2b⟩
def b885:Cert (0x40200110100000040000000000000000,0x424444454440400000000000000000):=⟨k 9 7 15 0x55b7cfbd92d50c24cd92550786251ab826c94054d9325b25b88046cd66cf47b962eb7c24cb1a312eb287b02c14b26a99d1becf3450cbe6ea0b4dbba933a2e1ca93219e8dc7b9ebe57aaf9b254bf57976ad199384456587f5c96f8354a1564eac36883a031066c3e759b2127d890150eb59a25fac953c2e2b⟩
def b886:Cert (0x40200110001000040000000000000000,0x424444554440400000000000000000):=⟨k 9 7 13 0xc964a0eabc670ea41ac5681fc57ceae96e2d06202ac26a93d18add39274bba90ebde6e33d58752317d326dfae1ca9d58aa9f56825a54273c721b347efb5ae4de8842e6d58cc2c86aaa53c855c3c762e1e3b52a9b35268345b4ae9513b21733ae6685f0c2bef0fa8bbc3acd4c0e44225e0fb3a058c5de61e05c85ab3272149ab3⟩
def b887:Cert (0x40200110000000040000000000000000,0x424444555440400000000000000000):=⟨k 9 8 14 0xd5b3945e2c1b109b7e9d4913078b55f43165585ce70151f3858f31a64c1f0d39a64d8998f45855ab3e3ba9f77c856ea35b8cc698f46faa792c313d9bc3589e8eb2ea35e8e2cf3c4c5cf255f32d4dba0c1ab312f6682d26f96656f034ebc270e162759930db9c55526c5494a60cf9aa9f70da75a73a5a65c0f1acc6e71882f160d38c9549878dfa0f68ad41ab3854bb17330011f31ca1c08eb12e2b11a2415a411a23500961554d569acde2b459896146dd56f1c2906acfa6df1591b4082b65a6f8084b3e7f9befcc11b04e3cd0c1e408d9e0e137f8b2940b527d3408ab11a85ed861898d723⟩
def b888:Cert (0x40200110000000000000000000000000,0x424444454440440000000000000000):=⟨k 9 8 13 0x16a43efb9b692a082513c86567ce2b5565fad04db65d264a25c080565e7ce462b56884327953870f021f5aae01bc82a8dfc084f365be74bc741c8e33001eacd88146acd544f1ab2eda44150f9ab386abc15487f592b1080ad418b68da8159b2a930050e606832b91a295450dfa0d94b44831c8de80e9d0ef2540c4d61c97574a83c581b351be4f8ac64b1e5404359376a989820d7a2d26159e24f990c53046c12e720e508fa76a25bc3e649dfa566a9c7863475c562b50e15cc0831ba4cae46c933e26ccd443a85341b0d3af047520233ac9395a8dc9a73⟩
def b889:Cert (0x400000200110040000000000000000000000,0x40424440414440400000000000000000):=⟨k 9 8 14 0x22d75be68b40be4b1355aa38b3cd1edb696893728b45a1c119560b70b9501e645a67982dd5568700b5a718d679c503f156b5a6f35483ba2e290dabe22ae178416099e4107771f56ebc441d28dbde781cc5438ea3db54ef362613568e1d779b57f40b4ea698af9c92ae0939e8fd2790e6855556e61c2ae8bb53bd69bab5e1c71bb3f535ab5caa0a13238c298ac11546d822ad4b8c7b60cdd4dfec42db4443e48ab138cb918887bcda9f26171b2993119f3⟩
def b890:Cert (0x40000000200110040000000000000000000000,0x400040424440414440400000000000000000):=⟨k 9 8 14 0x6a48f434fa92ee8bccf52a4f5343f18ade06402a043ebc4cd0831f5a97635651df187309b343ae59208eb335b2a510b3e6f993ee8e368b7cc166771b45dc9d974e835ac3ed459a2dbc67592585102935be7ebd6749c13d3b9a1903ac93ad4d2196ca7cc47a36b2c3ac88e690b4e71b54bb1312d455b8dbee6fb44f114a211a8ecf1bab5189e24f9ad6a36794395ab3e1076879088d43e31371a2d75d3b576910d43e64371b4b4df38f43afe4a86bd0ec3e350861cf798a816aaada007a0df3b11c7a4cd9fe43bb855b6c9a31d2dd03aa5302dd40f15bc59931acc7a57ad0b690f83a871c7d5d93⟩
def b891:Cert (0x200110040000004000000000000000,0x40400040424440414440400000000000000000):=⟨k 9 6 9 0x1899bce8c4e4c413f531c94275539b33e08e69b64c1d08b2eca642742fa7ea5cf4903e08fd305cebaede26df14a0d7f9eafd648ece89b93⟩
def b892:Cert (0x200110040000000000000000000000,0x40400040424440414440404000000000000000):=⟨k 9 8 13 0x2a48f434ed7e27eb09a21f2e75a58826ac39b6d28dcb0ba70272645bf184dc23a107cc26983a4208429a2b3e4b10085547d697366496204c66a84c2d932aa4cd894727341af15a10e0eb5081ddabc38f93f53451f572b4cbfd285666aa055478d89aaa41cdd9c299d06e178cb128e4d9689e69ce7d5152998f5204671134ff2e4d0699e6ad498f0b1ad133a12ad7387109d2528e4e686ceb28587b14d6a5c9bb3a2764ed25cb067d5a1ce4a169933a10290a10470a1704cd56b40ae8626aad5f2a1210c073354228e89e176ba720b4eaa3650e593b4c15811f4dd4fba813fd7b2576cf3a1c6b13556aff23c0e62b70f32363b0694744dc9a8d0e31cc51269ef3⟩
def b893:Cert (0x400000200114000000000000000000000000,0x40424440454440400000000000000000):=⟨k 9 8 12 0xd5bb37129cc36b9ec9b57a95a75ba1d6c9b8e699e50f5c85fd4609bad5b8c399250846b93548d389a715ecdb619c5669c548dd5b39dcb9818854ab7021e9cf87231254e1d7045625fd6134b90956e216b045a57853a2fd5c2d2cbda568aa5cfb6c1f4516d4f93207b12936c1998fd7d3ccf49abbad1eb42e593b2ee9730b9159abadd1c2bb6f4066759e789ce8b4ab26ed776689ce2b726a3⟩
def b894:Cert (0x40000000200114000000000000000000000000,0x400040424440454440400000000000000000):=⟨k 9 7 11 0x296df737c17c6d9ccf30bc399f22b52e3d327b973a1ede926dc5625e26898f2e6ab136da637ba70ab9c9f3e1fab1e8b7eb9d0c7344245bbc3e6db539348ac875912217c2d1ae4e568b7b91cc723⟩
def b895:Cert (0x200114000000000000000000000000,0x40400040424440454440400000000000000000):=⟨k 9 8 15 0x1ab340e20dd261e549188d9a28f93204980d874c5356a1c42ed616851b385a8e942be148dc9aa439230f349539a73950746392cb2351d92eedb68b5a51342c2ebb7bccd7efe3909c9851aa487030549a70b428a77261b588ef9a8572744d39ce6164070c76a25e335a45be8c46b4c6916cd58a6be98539cd13356272510b9b8cd48e2563b533b12d36ca0c1f7f1e13e38d0b55b34121a957210db6cd3138dd6900e62b3378b86359b70b2a1ad7278e46d92e2d19264e33392a05262d4764d143fef12e490db6f83563d69a8d39c13⟩
def b896:Cert (0x400000240110000000000000000000000000,0x40424444454440400000000000000000):=⟨k 9 7 12 0xf778e2440933512746fbe414548e1eafaef24bd5a051a0d407de92846586d42c2dc0a456e8c4b45a542443151221f598deaf552601ac4854866342b91ef325111545045439a271de6f855231bc54a9d52b8d779707cdd746433da83a9f2e723c5153af1635e851873⟩
def b897:Cert (0x240110000000004000000000000000,0x400040424444454440400000000000000000):=⟨k 9 7 12 0x65b222994399f04f0a659a5b2a336f8d1e35f542c836e1c4241b0db3a3a9018e1b3d1213e4d88047ca3480a9be5018edb6293651e5c42c4997e9f2a2f52e20ca9e6d3e4265b93653211dd70b0bd5e334d8d923799e0b659085c13⟩
def b898:Cert (0x240110000000000000000000000000,0x400040424444454440404000000000000000):=⟨k 9 8 12 0x1f26cfbcd70f5628cd4cf7037bad1bc58a3201ccd4d943b5125122b2e73250f12424ea159c2f83535fa6e30e76bf78a890ad0fc66b40688073d55628ec9c1315a55c71231b15aad26fc8f468a891909b779b27436c950df23d5050c53d5a0861ceeb7570244152e4fd78eaa2590facc6fd2d08d8ac850c13470a75218730da205b06dc26511fd391aa5cbd08bdf3f5b287365d04a4387562350835c8e8992a1f05c731ae7a19014900e75940e714d8cd60b254085c8e09ef3⟩
def b899:Cert (0x200110000000004000000000000000,0x40464444454440400000000000000000):=⟨k 9 7 14 0x21261b73e7ae8d5899ead146b4cd812e1a3e942ac71342be52bb0a6eb42c8649e3890d2a468937bc9c9d5ded58a7c6e9aed395499775fd715f658852d463e8861cf131b4c7234cfd21f3c723c4d4d9964b820eb65a873023d26c139d75db65f05427149320b82779821037e56a3⟩
def b900:Cert (0x200110000000040000000000000000,0x40464444454440404000000000000000):=⟨k 9 8 12 0x2b3912c6a54b905c04956e8be38e87ca1cd14bb9922977526c4a39c89e1cc6d5c18d8a86637a86bd3859891dac86c8536214997960f30ba2764f56b9d53c3eb0e08d312caa0f247ab4d64eacebb76a252289bac8148b6d58cb6bb76b54c3f1c3d58646cef2ac9e1d63544d47bcdf35475711435aad51b441edef1d4f964de69f22be18f7779648a12d578e24648ad4c5365a9d1355f49936cb8ef2259d36c9f04b8191f27c3a8aec9d0ef6d12abba8d7a43e48eeb⟩
def b901:Cert (0x200110000000000000000000000000,0x40464444454440444000000000000000):=⟨k 9 7 14 0x11bf4c5ca634877930c5a96a2118621ed8d6ebc437937686f93e10febbae268dfca499c6c7bad01c8d38dd52837f54a9f321fd764d946b0f151bd8b75be710deebd79f087f5e56eac437de686637435715a83bca531e10f799ac6d1bd5954fae4649c265faeac11d9755904f182c2364a883ad926dc6ba27bddd5282c5269ef30554ef217d50ab894835e56a3⟩
def b902:Cert (0x210104000010000000000000000000,0x420450410400400000000000000000):=⟨k 9 8 12 0x2a5168d16be4890d3199e640d6cb21c6295c9530dac2c934c9bb44c54685385aa5c0d4d372c7baca37e64e949936eeb555bd5548258d0e48ee34e6d59376ef95b74e586d73c12143dfbac13544db12f324df7192ade4aa5d505384e64be4f9aad72545c72c0b5e654b1a7f588d9a151cf26eb938d1b8565d72e4775a73c65b52f79a2596d1adc14d8c950d7e5fe44884378d096e84b5ac522555ca64f3615069592a256a5e270ff58187e1385b87951c836b0c49be529a324d8bac36e159752c8603⟩
def b903:Cert (0x210104002000000000000000000000,0x420450410410400000000000000000):=⟨k 9 7 14 0x5ed82f74eaea6361958a9512d1792169cf7257b1374a3a5ed9859507ba9cd2e6375b34c9ba9c6add6b51d6b57bcc398a7320c71ba66945d8352a65e9c05a24b175a167cc92034e9a9ca52f94a93d5ad452ec66368fe3f538d1b00d10cde3f7207978580db175820b6ebf5b2fc3d0c4cad0b01f27d779b9f33bdc570bb27eb29b180e471952d5b814b49cf1a8d35899aa100e40d3⟩
def b904:Cert (0x210104000002000000000000000000,0x420450412410400000000000000000):=⟨k 9 8 14 0x16de3893e469a57a89253895a39bef1a65b46944035add287ba569f268bb5160d31a2da25b8aadd357ad72adc877a2cb6d8fbc0097d94afb234d4b5ce074d56e9e2920e1d6e9017ca2dd37497d8e53e3bda9c0e5ed4e3132acd6989efc7be59800b925c395348cc69bab5f3c71f2756c113974d5809483278acfad0b0266b3457f53894ead6ae69f4958b0d6a96b8d7eb81cb2a68546858631a723⟩
def b905:Cert (0x210104000000000000000000000000,0x420450412412400000000000000000):=⟨k 9 8 15 0x5424bfb200b884e3874b5c2515767c1d369a8cdd6459334e0c69867578604d5020d35660a195a026343c8965b4a816f1d0b349974a2a1a7d5b13755a12c4ad28b7bb92d3adde15e45c39f0f549b1377eb26e8734af552f94d82dfe13c0d78bab58845d0ba2e180ed40fe01409ad38fb2d415324f354991c557d9000bc3226a952d46fd2d634c26f873c572f02fe2c9cad97f00315d5c6382270c69c8f8bc4baaad42feb750e799b3d1210712b3ca50960b5284a8f648914ff2121ab180dd6d53ad0e1f3a6d93c615ad38ef6d15ed71d8f4e70a9cbebd1ad933b9775e3f5b0039182f8eccf7f2c15c5560bf4a59ac8c698b3⟩
def b906:Cert (0x400000210100040002000000000000000000,0x420454410400400000000000000000):=⟨k 9 8 12 0x1f28dc38195a83828700bb190d4a6bff2cc46649aa826ab4b8d5e9518092dd6b5280e6b4c3304454aa3d198a7d3d5c960a97ea0e77cd9405a5402f93826b940a17214e161cd23375b69d26a03996d663e4865c01258d30cb1790a0331c35b070666b58875b579b6f6a8d56b5649c24a21c3aacf61ccd2c730599416d80a4270635704cabe4d514e45b20bf65b7abc982a57c27ab5af2da59ffcb569ccb6872389462655f0de3ad18bb5256e3⟩
def b907:Cert (0x40210100040002000000000000000000,0x400000420454410400400000000000000000):=⟨k 9 8 14 0x174b966facdaea59ba09cc33fde3695793852e6d58ad1d093b873524df4e46d9a0e6d59254b9972af1946fb200b3b4056812169cf97c62b782d056f02bd5bb85a24dd486d58b6d5354735c7d339a53f120f60e5f3e4817b92cc098dd68683b9bf4001370b9ad89da82d5a6ea4a95fac96080a4c5680d2ba5a7d9e1a0df3c07b7ac092093e50e77cc469d008a60c972729bed812585d28700735d93f552e0b4dba1230b99add9aa31ed86415277dc15a20fe6c1e4a6b29d8ad5a70439cd929aeb776aa4bee0a0e6849ab33506f244266ef95a4976a4a95dd3b536e811545085a85e174596d93cb6d2eed6ad20990d2e2170364f5f55cf3⟩
def b908:Cert (0x40000210100040002000000000000000000,0x400040420454410400400000000000000000):=⟨k 9 7 12 0x24c1ee96b45bed81cb1df789ca2c1e3f51b77cc968a8ccb9f8d1426a2d174bb94c70b94420d99244725580ce09957eaf92aba6ea038e75bcd2a1ade695016e3b4b8f5808ce10af04c9325ad3f5fbfe829b2fbc4e4f36498a2149b3be7ab77ef1f6a7314fd2b0073596de083853bee559f40302d0b⟩
def b909:Cert (0x214100040002000000000000000000,0x440040420454410400400000000000000000):=⟨k 9 6 10 0x252e12833a289a14c55b345c25ccc79b58f134caea79d0fcdded5ee626d0cc829b67680cba15a357dca9c4133188c96cf445cdc88ceb⟩
def b910:Cert (0x210100040002000000000000000000,0x440040424454410400400000000000000000):=⟨k 9 8 15 0xfcb9cb9628bd2b368b0a30f92e2968b2e1d6eb53bd77cd544f069d97401951311924d2c334c94d6846b509e9943134471265cd3d76bc0318a50b29d93a260826c9837cd68e01267c41263de655b2d35b266bbcd0b8270f2a811cd68d3a2a602941389aaccc7ab4755ac39a30a0af810a259d634c19b24d961b36049fa568838419da50bebe50c805909b94da107126090d73a5341cd6137e905c01918d968137eb28349aad3542a164e09c2c7308540078993f96d566588cd6b17fac5abdcfe56964e09c3a495fd355dd129c6134b820d9be44f60b8d960b4e4b3aeeb⟩
def b911:Cert (0x210100042000000000000000000000,0x420454410402400000000000000000):=⟨k 9 8 13 0x3ce32af4a22ad6330994dfac601113718a2404873c56adc156f353bbcd626b7fd16f63224ca7b84cab1af12d5ff6e17fdb7cf193cc3b9377a689384d12d25285cf352fae66c246925f114d0e73dca6c9ea594dc26c4dd666824ab42b278a25f09899e6f5e377e301eb26db5695ead702347365344077e270c38c8d771c9700d55936a76bf598ca6825c735fac012e346706ceb48da23baf1c2e69d90283d53d6d59acd22e2dd2ba1103cb456af56b535cc0e1f5e160e1ef5a1603⟩
def b912:Cert (0x210180040000000000000000000000,0x420454412402400000000000000000):=⟨k 9 8 13 0x17b539948b645d74b5403e52e5dfe3c5e382d5ae97172aab02c17292b5a7ca778506599aad50941c000525f0d5bf8630680a07e9a0a383268e5c02c0556f5c671c08ce1aacc940716b5c648bf0f1559c378b850ef7cd2be1a63a3295eab9982d0226058d33c8d632c6eaeb7c6663b19b9437e96cb6f805cccf28a5bbbdab4060d247e089c25afe20e370499568bc5cdcb92b4d304cd244bacd3bcf14699ad93cf14939bd31334917dccd187a4ad7294c06091a3d5b13869f1c581156e3⟩
def b913:Cert (0x2101000400c0000000000000000000,0x4204d4412402400000000000000000):=⟨k 9 7 14 0xf5aa3ac211aea39b0e08dd473e1c5652dbe3d587034627f46304b6b8c262bc3cda458b6b824fb135608d870962ff535e325334d9b846072862372846b0cb6926f92e75a5f0a3a398ab755662344a335305b6b032dadced439bd6d5b2d13cae2d5fd037d9a9dd7297ad0b⟩
def b914:Cert (0x210100040080000000000000000000,0x4204d4412442400000000000000000):=⟨k 9 8 13 0x24472dd7344ef8d55d3d6a91a7ca54c4fdb8b7cca9498af0fb384c5c4b29a8cd56aadfa12fb2c40af1526a348b94d12d56b8f8675f9339a35d1c2311ce68a9a3e0493d6d9a552795d4d0448b9aaa4d8854f5d2638f434cd9d4dca15ab44e66b34a280d3b552e5c6eef59d6acf12b4ecd0baf124d178cab544e75638e67344292fbb51685595ca950383a1ca3db89ac5fc0383a13ce3695600e6f59cd1e0d34ad5692bcd5a6694e58d8b99ecb7b8462ed4d56aadf2724ab52bc25f355ae3c63bb2d90f5a70ab25c3d3bba89dc588e64af5f8c6b⟩
def b915:Cert (0x210100040000080000000000000000,0x4204d4412482400000000000000000):=⟨k 9 8 14 0x95aa5ccb892d3815e1dab10aa56d852679323af8519d7e4ed468a1d4b6e5f3452664e1553e16b1a703acf3872a7532e3ce1549baf0cd9ab3e496d66733ce0aad189e2f01e5a8965582a505f0a6983252488b1e3be15388e7d92dbccf392b3482f1cc1936c162e5459e3890440c1bd73358b950d34ac975757eb2ac96f6a73c156a32db80b7b4b7c655a57ab2b031261c67be7527aa2412b05599355be7bcd2bcd9baad371aad526ae0d6b1afd4eb0a56cad1cdb12408ca6ddf856b077ae6b55b45ec83495a39fb22b1892046c3ec8de6315460f1d61227c35262e7b0b41adab05596ad5b2d91dafd63376bb5e29b1a4ed7ebbae16e1ef5a1603⟩
def b916:Cert (0x210100040000000000000000000000,0x4204d4412482480000000000000000):=⟨k 9 6 11 0xf2e3b387c1086e57d9cabae5639e2ba6f9e07ae668d34acb6a5ff7fe5cfe16b1ac32b51b602538603⟩
def b917:Cert (0x250100004000000000000000000000,0x420454450400400000000000000000):=⟨k 9 7 14 0x15916f04aa6dc4b8c8d6435cbab7cc1796ab078b049116e246ceb3c7e01aeab754a3be0551b0f6d0f669468237039c4e20b0512d4b154a820cc561902e121dca8e12f166243ceb2e34ea902c164f2a2ae01bd5700966ce2b1480e2d6b0cd00512e952ba5601ac8799d000144b15360d723⟩
def b918:Cert (0x210100004000040000000000000000,0x460454450400400000000000000000):=⟨k 9 6 9 0x3698d2e1b559ca4eb55023da359cd33416bacc1501e721eb34ab728eb0d27296075833e555ba4c02b05275c73⟩
def b919:Cert (0x210100004004000000000000000000,0x460454450400440000000000000000):=⟨k 9 6 11 0x16e7753ed728dd961c283375003dc83d66ac49e457d008e6abcc62604bea699cd7298603b4b09a063d75705d2483df43⟩
def b920:Cert (0x4000000210100004000000000000000000000,0x460454450404440000000000000000):=⟨k 9 6 10 0x15362f625cd8248ca91358920c64ae5c7c54646f1221d2769140dac39045b0db59eaca6334d875e9339fd7536428ea6d4ddef20c7534782991bd68bcdf392751ab3⟩
def b921:Cert (0x210100004000000400000000000000,0x4000000460454450404440000000000000000):=⟨k 9 6 11 0x1ad60854a84a33c8f0a99a4c77362874f5d4e14476920c654cae9609f3c168d569c0d837e73aaed45b8f30551237add69ed8adef0531c73⟩
def b922:Cert (0x210100004000000000000000000000,0x4000000460454450404440400000000000000):=⟨k 9 8 12 0x6d30a01bbdc8a822fb3d66a07d26532b349267bf49890daf51c0da8595c574006735468a434bc8de4f23201a99cdceed4039d06dcac16901e487ae2bb66f4f36a31c62e6b434980c149285779872d96ef8a3d7f5a814b5189a5e1277e93eb506b606bd0cdca6548ace6d914740079cd14869704946b2697509cf56f135375eaa9b9c5ae2c87d70b3ccf3c7d9248a94a41cb03a854aa78556191e641eb8aed99d3⟩
def b923:Cert (0x214100000004000000000000000000,0x420454454400400000000000000000):=⟨k 9 7 15 0x84f1012abd35788aef243bca8c1489146b87ad7803817c782cc6c27468a44fa563d00d54af711475ea9a428e34583933c9d224e8a0b8a2488ec32d9e188a7ad2b9583c5552500218b3c616c68af5b88a4bef2c4aa78bd78d58ae041440cf9de78eacc2b⟩
def b924:Cert (0x214100000040000000000000000000,0x420454454404400000000000000000):=⟨k 9 8 13 0x55b61a1683d7ca23256bc4f21c28288ad46c27132d8505074ed9b65a985050a9a0a22b24bded444ea2b7a79ceebae78231a9951a2d0deb14903ee62d4684b38d58a81fa2862354f2e8c8311a9c65c465498b08bb9c12e845785a2b10e6c568a45f8ae1e245f6bc0f22eb5fc5e811ad7b131ac8bb14a339b7cc5f2b115d0fc70911e0cec04689de836b0f1b574a8c36251cd3670e2b11b1788a1ab3⟩
def b925:Cert (0x214100100000000000000000000000,0x420454454444400000000000000000):=⟨k 9 6 9 0x55aa366aab9f0b509cd56a8de715ab5c628d58b268c46b1331a45dc2e2bf1da993cfab15ab3⟩
def b926:Cert (0x214100000000000000000000000000,0x420454554444400000000000000000):=⟨k 9 8 13 0x65d0ca9cf73878a5ebd5b841414bd7f5ab311a65c114d5a9898d7e345aaa49b5c2d2b4e357093a650bd186c4bf0bceff5aa419f4eb04a491ae02b552192d674625e17bcc9324602029c7ac8f3182c0ae0d5d6528e69b38787fd6aa6dd6fc642d7a93160642bc42f11a6cf86f5ab311a4ae5996238c2b15b8788d3662b058e852675f0fc715a662af3f5c53a7211435b0677922ddb1323587b2815b34e6291282202b4c6e0d1058a741560588d0bd19a0469b30c85ea43ae2bce7991bf8291d46f527162924a93d188d1ca90eb8afc6a3⟩
def b927:Cert (0x210100000004000000000000000000,0x424454454400400000000000000000):=⟨k 9 8 14 0x627124365aa3478f02e3c16ea6971c17885902316749a1a2a65c15452652954a324891d2d7f96e95ac7895866a8862cfd47ba95e647c7bc90d498658e6b3ca2765cd3bcd39ea97f565615a35d826d9209d11332a2cc0807439a60a978b7e14355c6e7c29301ea55927ced4a5e0b876b431e74b444955cac0a07b93bec4d0092b7cd0ef25507d2124b12fa2166434524970a80281664114dbacd3ae8755ba8b22b8a8013a89e09c7d983f510e322cc521f0c86a930104ac2b0c91d4b826cace97542cdd6d92a97956615c8deb⟩
def b928:Cert (0x250100000040000000000000000000,0x424454454404400000000000000000):=⟨k 9 7 16 0x3cc8e3c09338ac046f40890f305c2dba35e49ba392963c60237a4ad329c8c913a4a56a30c90c59d254a471ef243527b98a92c6b305796e644d8723f2434ce0aac6bdcd91d7808c669bed4f05b83aca9f542cfd47959c155d65c09d86058367a2f595366c3aad1ead8bc8625cab8827a04d1e79b1bd68c16b0dcbd605c0dcee3db6855f09c854e96461c5743⟩
def b929:Cert (0x40000210100000040000000000000000000,0x464454454404400000000000000000):=⟨k 9 8 15 0x6247ba9483ce2479b0e3e2a9205c16993c956994a48d326366bc66a237a2266936e8953461a5a8c8c4508de99681416958b34ca656b1e62a97205b9274a954b90a4d464919a45ffbe5012168a87ad38bf52e3d4538166432cad209b9821d26e3cd80b4c92f4c02382b51221eb4822488c89f972913bd3a66a9449e5d666849a34b42cb287c130d6b25105943c42b3156262c8443d2d209e6b8f47232db024806a1e20d3a169b84a7f9f27a5a084ac8635bac145212640fd02c25d02c5ad87881e3344456e14b2522e748b134ca13802c799ed9196d2db64cb6a332db44048590c4bd58a70998bf102c588aac6afcb553622e8f26aad5ad6cb5968b365ba31e743⟩
def b930:Cert (0x40210100000040000000000000000000,0x40000464454454404400000000000000000):=⟨k 9 7 14 0xbccd210de940e773a70e8067850f1e26486fa1a5e24e9e0a3aacdd62f19bc58b34016731bf12078b34096aa0543aaed6f225d01e6297a677148b159c28b7f1c8f12a2a5abe246210a4e8112b66f4c1248962c05286b3a643⟩
def b931:Cert (0x210100000040000000000000000000,0x40040464454454404400000000000000000):=⟨k 9 8 13 0x2e698e3d86e918ba42d190a948bc782d144b951aca9e2628fbe2749e2589b52f24340a78b1495346628df042485e737a7cad7ed2296ca5ce699e3dc231e9b6584d50bad1a2e633a69950b36c9b52168231ebf2953118a5eb952491915f6d60b9f2e06c8c6f1242d59c640836a852699024581f51d1101920db0588425ac3688aae40d62a8c2a281661b582cda4d93badaa87e3⟩
def b932:Cert (0x210100000000040000000000000000,0x424454454444400000000000000000):=⟨k 9 7 12 0x333c73cb9e136250b345a8b9715d0c9319928c856e5ee539a8d16ee58bdaa938b26d9f072e7ab3918adc1d905a75f0dc05e191662b6ef0bea86b81b34d9a51be9f640b0bdcc5fc4047586408f994747b22f50b389ab567190bf668d62caad467b7431155294673553eeaa75dd749aad38b1aba18645bf159762b05a37b13b242178b312606b5668a178b06b0bc42f03cf9c8deb⟩
def b933:Cert (0x210100000000000000000000000000,0x424454454444440000000000000000):=⟨k 9 8 13 0x1e4956aab4e7c12d1aa1af5254244305b97bd52d53072c4f1accf0d5998d7035b952e254b543590d3998d8da37a354f669f38ad55cf61d22e8536a3d0162ab435a08759b2388ad39a2d8a567431c89f7395e6609ccd1601711edbeeb5d53d7149971148b07d90aa2b39bac11edb2714d5a73518e4527c21d6480968c46f0d706c3e7158ae2ad0df7cd560bcce05512c84569ce12ab7ab4714176a357ccaa12e5b936097c22b56723⟩
def b934:Cert (0x10200104000010000000000000000000,0x430450410400400000000000000000):=⟨k 9 8 15 0xa5c65e2a9cdc86839238d09250e6d96471e5f3374f06e5c72d38a91a1a7b5b6d1a05b804b73d39e3c0ec57ccda6d86641994d584ddce5634dac66d972cc9f91b19ad5d2d9db8c37201a0b732e1d3ca62ddb6271c9958580c15c80ceda2b446e0cd715db7a30c7bb6c7a357207bb836c9230a795b6d916dd5294344dbc1b64c7b00f0e5d96a91a702ba7ad69b5c23303a42894c54186733fa3930e9629fe74b2188d19ac37db87d2127cb74a061592a521985f4781e67970191e2d386afc5948deb⟩
def b935:Cert (0x4280104000010000000000000000000,0x10430450410400400000000000000000):=⟨k 9 6 11 0x1a34cb29cb32643b72b01b6689f7b9f95640dbe932e569532b01a56796bdd264dc2e5801a2d01ccb2c8723b6e5ea3⟩
def b936:Cert (0x4000280104000010000000000000000000,0x14430450410400400000000000000000):=⟨k 9 7 15 0x1b708f38c9a72b44ff1c0dbafa524b4c2da5df17692e61056234285c92e16970d995147936cba0cbab6c41b7a00c148bff4564d196b519814b4b00c0a09765d518d3ebdcedeeb66994d5628eb3344bc4a478d536d883f15d800d109a25a8d9ad434feba268fdf340129fbd6a68012b900a43f5c6e002f922a28ccb850069b4b574bb05b3492f725c53fd22030af23b149054f2b⟩
def b937:Cert (0x280104000010000000000000000000,0x4014430450410400400000000000000000):=⟨k 9 7 15 0x5372995294072d3a4dc2cc97ea54c383dbcbd19275c6f64a4c02592b5f67d512b454797d9320ef3373f5d2950d895a2a320030db979960a521d6dc26064a34e6349a68cf7ea68d12d5a4306f8403adb87a7309bab62be1634ca69029ba544d94cbbaca6a820f98c89641473385656ab2f68a98564e552a5234f4bcaceb⟩
def b938:Cert (0x202104000010000000000000000000,0x104b0450410400400000000000000000):=⟨k 9 8 13 0x2837f5125d7291a68d94a03a685e16cacb85a77c9af4b6037c201a4d2000ebf662be1634ca694de66534ab004015268021bd229b282fd6f4a26192000cbbaceb11aca9cd56904e5d6b3446c534003726b9fbfc590a4682cf2c327b5c65b7cb03012c68b5ee76a522dd8a7f59ed01a5fab8400b425857abb565231db149e10dcb7ce1347894ad619c03cde689e4a95a80aecbba70ccf7867732c853e975ee40393219e718e2cb66fd1abb278919ed94e92d7296e02e97802b254a703ced3a581e6ad27786191b990e1b3e4744deb⟩
def b939:Cert (0x2200104000010000000000000000000,0x104b2450410400400000000000000000):=⟨k 9 8 14 0x34dd2032f951725b9ba01a4c4bd483dee82b2b42dd2b36eb04480707448120d3ba7ca932b9a6c3053234d77df334eb6c80a795b28f2d3a415c8badc9a4d3aee403b28d31dbb447151e7735e815e5749050af92e02887759d7597cb8df22c7c8a7a8e9e5357e582e41260d80247228ebba3dbeb59b67bd166853f1ea890060a65aa00e9dd615a6d055015ca66925bcd8638c872932cab3ed365e39a48dcb54b8751bc59231e0aa912b010f564e592e5d6e40ad52e300cd52f808633700f3b49f17302c99708697149a5e00ac56850a70723cadeb⟩
def b940:Cert (0x200184000010000000000000000000,0x124b2450410400400000000000000000):=⟨k 9 8 16 0x1dbf40017cbec800afe6b5ec9d292c2897c90b5ac06c27c2d6db5e803adf0e5856e3adb6dd6936b8e96abe2719ad2ab8e69c382a8e9c86689352f835e6c3139ad6aa2471b562a9dcef94e5ee4d1dcdd30cae96c537ad72e92a6e17325b9765bcd4a33d4b489c31d2e5cd046d956dcbdeb7264a449a792160321ba6688b766965ab8a30caceb074f0648a813270c218224c0158adada032e65f55bd74b4593c700b7c7a20091cb5182e8126a7cb05d3d56f3448d7e2406432cc0a5b84f00923285a35ac69eaba6cb1dae4dd2349a723⟩
def b941:Cert (0x200104000010000000000000000000,0x124b24d0410400400000000000000000):=⟨k 9 8 13 0x1eaf509a243df3d72b2a6497a6e68991d32b690ba48d28da0e63b769e6a8de680c2b01a6c754a23c84a60ae5ce892e5bd057599aec0a6a1629bbc0393652e153d609b772c99e260fe4ca55d1e2a8507a2f24ac55a940072e236cb8cdd2ceb0572c17ac2b85aa152511c2a4253caca6cd742a4bd7895bfb2002b819e52b47497bdcbc679f20a126e93ac272dae1323c18b3⟩
def b942:Cert (0x240100004010000000000000000000,0x430454410400400000000000000000):=⟨k 9 7 12 0xb35437d012a9a95fc8d99903e1133b5001b4ebe1624c1e4d03913cf248f38e0290c462cc17ebc9723449527816bc46f7a3ac02421c8eaf973284543a65309ae4f40957058674d9478f5d14e6230184d45a07121a11ed763cce152fc46b7394832b6b97b35abefb9b3cf0ba262b6d2f94a6ad41d70ae790daeb385d67a841f7a52a730188d4b⟩
def b943:Cert (0x40000202100004010000000000000000000,0x470454410400400000000000000000):=⟨k 9 6 10 0x1495af5dacf2a3468b7ea686b5b006096bd84715986673c3a4a5252d8039ca8fd4d8034257d62cd122e6b40f81c96b0c9510e1a9d354462c6b0cc5288c7c707943⟩
def b944:Cert (0x40000200100004010000000000000000000,0x472454410400400000000000000000):=⟨k 9 8 15 0xa6c8d41c15a0a258646f43c38439ad17861006e1c42560b49bcb2063e5a538b850e6e93a082a64a4ca21d006b1f95886e7f9439d016e56699ac421749906cc59c2555a9baa8e468de64d49660b16796d5e65eb6897eb00a4227fb5a86fc4fd60392a4c86e99aa5a74c36d131274f2b4bc49b0478246a8d1ad7a9b63560ddae47d5faaa96549a23c82e4bf53a12753732ce072daf56ef24c5d13e4db18ea9966649ad86b7735b07e17aaea92f2b056a0e42b733608d4b⟩
def b945:Cert (0x200100004014000000000000000000,0x40000470454410400400000000000000000):=⟨k 9 5 12 0x29cbcef2a47056f570a0342016e3079c06b2b9a7af120b5eb8e28c12e99ad8b9cc736b⟩
def b946:Cert (0x4000000200100004010000000000000000000,0x40000470454410404400000000000000000):=⟨k 9 7 13 0x56bdec509621cdacdca7be15cb39ac5e53a9ac4c5e92c51c21bcec9ca75e9395bdec5359cc12f4cb35b15b30182a862c1ad5c2ad0f148520982dab74b17e4e93e4a514ba628186d6a50c4e5c2b1026d989675d263869b67bc6a7bd184b571c01d25466b492dde4b2b62d59e658b5223b1996246709926b35ac43580d023a62ea9a82f6b⟩
def b947:Cert (0x400000000200100004010000000000000000000,0x4040000470454410404400000000000000000):=⟨k 9 7 12 0x1296be53f5a8da49a85ee406d4d64945aab2499aaeb39b94c07290a7d6036c0b146f9461cd1221ed6e5be748148649104916755828f305421655e0a43051e645bb510f91490ea8784dbb511543c2003a4d51d76cd94798f06ad59bd645d3bf284564569d6459eb566d473⟩
def b948:Cert (0x200100004010000000000000000000,0x404040000470454410404400000000000000000):=⟨k 9 8 13 0x84ba66b29e8dca10e7e3b9f221656f580f6a176893b4c5a124d6ae49da51b971cb9a37f51d429de004649eacadeb22e81f684f2b83a8e814e846f58a7ab298901e21b70675ed6576cde9e8d10a762dac4a9a4d0a757a1b4e15891b38b14b04538511bd39ced4e5b9ce526b13d392c96c0b016ed08ce988a986d62da42f2bb56ad3fafb08304ae0eacadf28c7ca31e9ed0468b162769cd6f5ba639ab3⟩
def b949:Cert (0x206100000010000000000000000000,0x430454414400400000000000000000):=⟨k 9 8 14 0x1e596e17d600123354bc9826a99f01c0244acc7aa403e1a2f003fd10f173ba5f093a01a8fb2a3c5edb55af19d7d9f1a3eca8de623dd478d2b3c9b149468168bc304f3311bf580ee681eb2ddc0903d6acc4bc70f3279a75bcd81ce78eb40b978db6bd083a01eae17d695dac8fb297b8c328092f7b5006258b391baba3d53e70a7cce033c00d669de49402356765c3e761290a08c17e9c9a2c1d2903168a1451a94ca01ccbb488c14e9e1743⟩
def b950:Cert (0x2204100000010000000000000000000,0x432454414400400000000000000000):=⟨k 9 8 16 0xd5e3e921cf326cd2f714ae0860a6ff65be002d32dbe4b595028160ae375d3f178232e12b85d556ef58ed56e018674135e865a2d3cab30074cd98971913c9646f1723439a572352f718b324e73b6ab38419c2e4e12a12f4e070f9396a5a566493dae2077504e4019d38652c3d5561d70ae5b90cb155afa5195ee56a52f5e359b77bd00c4615b6da5d0e4039d384850460a65eab9e143c7a36743⟩
def b951:Cert (0x204102000010000000000000000000,0x2432454414400400000000000000000):=⟨k 9 8 14 0x113a3a6508ddade786da03118ad5212f1e1c8d3e6d501231b2376bd1c3f552c271fc9f0dd154c202b577a4025b56dcd56a803c096e787d76779ae50e03f1544af8b3ce32a879c655103168b558d5c8d1e25106f37a84ab784e73c2faf32f424c26da2441a908d7208c069370ea941c2429b423f18572b656996c36892b0bf54a0a3afd76b1ca5006a51b6d534af2b65c2e95e89169f2a984f01580d9ca534ad060ad5c93e554d4b7188d95af475e3b5c2243a7215792ab8f1e92b65ba36a47f90a520271a4d21873⟩
def b952:Cert (0x204100000010000000000000000000,0x2432456414400400000000000000000):=⟨k 9 8 14 0x249f36876fd3cddacf8956bf4030ac16cd7510a1587305c04a6cc4f0570158e4874153a745a237eba00354d0e0146cd862a6382f6dae906784204b54a9395b43418ed93dc11f822dfa23b80ae56ab1c96911d0ea9ecd000aacc4f0521aa75bcad61f0db688a1b53dc927b295f65c6159055daf0334d8acc4b6dbf7d0cc9b6792497a73461a4d32f3cd1cb050bc66d119785b9033b595a8d4b⟩
def b953:Cert (0x40200100000014000000000000000000,0x434454414400400000000000000000):=⟨k 9 8 14 0xe9a4414d021d536dd5d2c2b14f560c525785f648cc542fb29c8d7393aa1d8f94324365a74158a708eaab1668ab7c21ca0c36c934fba1da35558a4884c61c2f8e52e6120c2beae9321823430bc188dc385e2921a33a264a7dd58634f6c1f4bba21b29deac61f2b7765e61100b8ca90ef16755c81186429732c11341ad722b8c96c05bc3516b551b4a886441af7244b2cb2a75cc374e38c2beac56924f922cb9485f206bb1825544944724e1384bc798abe5d46b21d5629c25648df295540ac59e5629b262e5e526d8d65359ac78df85ded1bec959b2e0d83c302ba07ce6b⟩
def b954:Cert (0x200100000014000000000000000000,0x40434454414400400000000000000000):=⟨k 9 7 11 0x1da2364f45f798ed9388dda6ad8939cac10b284e7c6f06bd5b62737829dbecac9cd70ede3b548736d4a2639626a39a178d6d76474eeb14ddf2052d5ee740dfc1498b9cc8b2e72a3cacd251d53c81975df7ca66c94bb0cb2047759ed2009a1ef775ae4251650ec9d13a48a546731490bae155be13576aa41a20c31daadf0a4795cd3⟩
def b955:Cert (0x4000002c0100000010000000000000000000,0x434454414404400000000000000000):=⟨k 9 6 10 0xc6e8c02c91ac2cb1ee8916b0b86a411ba93e7b49ccf6a528dcb092d16e6d9c08149642c2a6ace1496584a3cc36c920e9546c04b8513d870d4803⟩
def b956:Cert (0x2c0100000010000000000000000000,0x400000434454414404400000000000000000):=⟨k 9 8 14 0x88b3824dd027a8d1a1aa89ed93e50eebe5e0a0dbaa78502a61b6094823e5922a196acd9681df855963e11d390cb75a2365a790a030cb49a23520b1113d170c36b88af4372f7986d4ce16ca77e15d699c3ce9cb2584abb072cc6dd608b38285bab2c46c35430f4b718f5dbc50f5961dd665a7344781921a811adb419c2b970bfc37da30196a3543085605fb16525452b0d3988c4b44c93b9f3c2813f876aa4f33594054c92e4722a1974301c2d0b524a8e8593ba0da41d1ede72442b57b9720f773943b26acf86ab369c256a787234c84349b2325aaeaca1ef3c44f16dd5ed543d3a489e4387d7eb09d6e54301d13⟩
def b957:Cert (0x240180000010000000000000000000,0x4b4454414404400000000000000000):=⟨k 9 7 11 0x172071bd1402523c350b5daf974ac2c8eaf5b90cd79a646af5325b8de601150496adbba138472f321125a732192a92cb85ab96b9c1b2b82a9929931af52412949c8de1ef3d4f04ab273fc6235970656cb64234e723⟩
def b958:Cert (0x240100000010000000000000000000,0x4b44d4414404400000000000000000):=⟨k 9 8 15 0x6644fc369524fb15a255565db99e5286f24a930c896d5865482485c27f2e31aa0a014694995e02594e525fe5b56e9aa8ceaa57e59130545cb7a46e8136fc49cde5d7962315be59582dc1ad6f34f25582a8e812617ad2b1e6636861089892ac4856ef2ab8aef0f9e25a959804a61b5092b218b30ca93136f4059ea54952435a92174b54a55d6b598d02c054b7c29cfa01c2ee52b702ceca87964a1912a2d554990c56d01e6a9522b76dbb5bcf17ac53b4213986700dea4cae4763⟩
def b959:Cert (0x14200100000050000000000000000000,0x474454414404400000000000000000):=⟨k 9 6 11 0x76acd7a6e5843b6fbaf4f08a376b628a35e9aa76b59ae565e7351b494a5f6f06b52a8290bd069411a3cec9fcd42e2f24cafd2dc3a775ae57375bd1d38588d167293a201e097f91adab⟩
def b960:Cert (0x4280100000050000000000000000000,0x10474454414404400000000000000000):=⟨k 9 6 13 0x39a64228fc272d4c4688d32f29b82380b27365b64450c79ba443811a74641b72b45bcc1e08c4b74d978d0e59ce44fa1648328eb532d28cc465d2f13135656a3⟩
def b961:Cert (0x4202100000050000000000000000000,0x104f4454414404400000000000000000):=⟨k 9 6 12 0x12652830bfd45bd01e64092c5c2179011a3ccf6a0bae162ccb1c8b2a94b44e474d36b1e4048594b4415bd6a9a12cfd47984d45e03cd890714ee3a07c29d760682f2023⟩
def b962:Cert (0x4200100000050000000000000000000,0x104f6454414404400000000000000000):=⟨k 9 8 12 0x1590dadc7029abcd99d3321cd140dcda60cb8e81d319a65a0c3345ea17dfed957215d4ec1aaf72e3cae16a8323cd6886a85651f24eda6b2d50bc926cd479cf1ba234ebcafc8d6d588c7388d639a18e72fdc88f942988e9e2354259b53c42fe142a9d29d2b6933a50216591642bcac534046f5d29952e563911a534573c64086b19a8420878f97cb64dc4262d07d5ee61237d05ac522c1221a8daa56d072b10f5ba443df748324e56e44664a30ac9264a75a0bcf3431e763⟩
def b963:Cert (0x40000280100000050000000000000000000,0x4474454414404400000000000000000):=⟨k 9 6 8 0xcd3bc466669e9aa5e93788b66d963ce844d2735498eb632d5319a278e4872cd07d70a0b17499af2b⟩
def b964:Cert (0x40000202100000050000000000000000000,0x44f4454414404400000000000000000):=⟨k 9 7 10 0x18f528b7864860a5317036d649e3356ceb6a09a024e6b9e184fac2b24bd196c93853bd89399ad0241ccfa6f1fc40b66190263c2887d6259ad1189d7e4191e6eb2352b5add52894c58b3041875eae585f593bc79fa49385e584c6e60c2a31743⟩
def b965:Cert (0x40000200100000050000000000000000000,0x44f6454414404400000000000000000):=⟨k 9 7 14 0x16a241017c25ca7344c36b718f7a723a664336b6bd6e44cfd5c9e9061b5b84a5c6e3160bd795e075a941647954433b925ab7ac462cff3835399e5a8abdcb135351c1e690d2a138784e57091185739a1f574b44f16067dd78e21e96cc66a15de45d26faa739b574b018bcac52a41c8962c0c90feb3da24caa442d39d67116f75f0adc50e6b⟩
def b966:Cert (0x40200100000050040000000000000000,0x40004474454414404400000000000000000):=⟨k 9 6 11 0x35981831488d022d73a901167594025e2178d63963c450ec68a37b8c605e290aa155b1756a97ca03a2488d38159244f1e6c48ccb2d5b9618f18a6b⟩
def b967:Cert (0x40200100000050000400000000000000,0x40004474454414404440000000000000000):=⟨k 9 6 11 0x1490a35a25a70722dcb217f56f9cab1a32068374e4d624cf2a0802d12f46cb64a439a25e133c851b05bf54e519ce66be1d2de19dc92179b186d423⟩
def b968:Cert (0x40200100000050000000040000000000,0x40004474454414404440400000000000000):=⟨k 9 7 11 0xf924bd37c83725f6751d3d312739ea06e4af4f864bd4f5d958a00337cf0f2b87809202e5e9cd6495bf986b46b6205a3c35ac5b0d5a31136e06f965aa1ad95699cdea62f8674dd399aa610369db72b3a7a639203caa3a623⟩
def b969:Cert (0x40200100000050000000000000000000,0x40004474454414404440400040000000000):=⟨k 9 8 14 0x6b589641c8f16aebccddfb414d9376cb9f18873668a8749cd8b7ccd27762146c3bbc349b7590213f8283a4e6d5a39926682168b3c1998649a33958649c530501d08f146f0aebec0e44065aff2710516ef80ae8c59e564907802d11c93a51029e2675349ce6685fd7e36385e6310b39acad94b7fa309c3eb1cf734089aea1650ce9926fb7d0e69d51385bc43a3a659dda1cd3ac4659d1a9ac5367851bc2bab8cb80a1673595bd3ce639ba28d89cbd8b6039face6da896a41635739614324d9073f5f4c9324faa074f9693c5feb9acf698dd212e15f0caf39833⟩
def b970:Cert (0x200100000050040000000000000000,0x40044474454414404400000000000000000):=⟨k 9 7 11 0x4e66f5294a4d52d8907391c881678269b2a5b0d16dbc9115399ed71e2a706b35aa5c346d58b5aa198ee720904a5615d970ada82186592eb3a3035ac5d0ea9e0de24e05ec439eac724462167ab6d8f4c539a96a3⟩
def b971:Cert (0x400000000200100000050000000000000000000,0x40044474454414404440000000000000000):=⟨k 9 7 12 0x216b09a44472358126d43e51934d5c0dce40c24105eaa43b2d3315c73b4ed42fce6737aa6a09abca66b7eb68d5b5ee473551a89dcf6e71a841b3ccb0936536ad9e0db3f53f51a967d673687759ad87abe583d8c2f3da9c31c45fce38f94c7f546a24db668cd8b⟩
def b972:Cert (0x200100000050000000000000000000,0x400040044474454414404440000000000000000):=⟨k 9 8 14 0x736d89348ea952296c483ecdb32987d9a265353c54e05ed484a3dcf2e572a4532cd9c2f7ca1795f96890a8854d86099283d0b2f4cfd7418bc7c85953fab26d8f0080ada90b1467b4d59ba4522ca0acf19a42cbed9b2d6a6e9adad4acea98e4d9596a673048a7ebab04735956cd872a3952c592bf5ed9e3e4426a566a37a609f2baca6a74b16036d3f14ba6a74b1639ba6a62ca754f954f13ca58a49359ad4262cae599ed94cb31a0db15ee84986dba218ad1294d0d4b41e0dc7e9d11595b72b6a6251833⟩
def b973:Cert (0x40200100000010040000000000000000,0x474454414444400000000000000000):=⟨k 9 8 13 0x947b9b73a251eec48365a7c43c8d1185864084841d615e2d664614359e46f3cb150f173b9e5c62a1802beafd3804f5951e2e3906950a4c723936702728312f10c9b75af1918d64963d850ec629ceed475d1aa90c4a4b0527418be982d623495361c4a4c81291a15d545305a3c7dac59d3e52e55e23c2cf23c4bf08441214a0a248d598b3b5702dd969f04b348d7426b⟩
def b974:Cert (0x200100000010040000000000000000,0x40474454414444400000000000000000):=⟨k 9 7 12 0x7a6c988ef04f5311966962dac322de92258d616d99a6cf2891d744c53cbd5cd58161d304cd1df8409b027be42ba03465d93bac76ed6d0a342e73e5460b3a98b1dac5b5852311b47da146ce48aed8a45867cd512ebde60935aa52cd2685f2c31bb474cc7629a1c2455354947d96e16d356a91ab29199304b66c6a372c736493692b46f8f9e812f66fe4599a519d81ad4273⟩
def b975:Cert (0x200100000010000000000000000000,0x474454414444440000000000000000):=⟨k 9 8 15 0x4e7afaa2adebc59b5b9e723dd01d092f5ce529b2d4629056f982f877b5abb2ac5cae5c7d585643acfdf6c3a1cdfbf6ac1939cf1e7243eb41ce768799245961eb12d86e5e644c4a20dc9d310b9404c24b1f95887aeb2f7d65298b384e929a2e747ac4233eced3d58c6b9cf02490f191c3c7eac5299a4d98b365b19266ba4926e906a5d962949b6346292cd46ea4c5e8d3a65356a3⟩
def b976:Cert (0x10200104006000000000000000000000,0x430450410410400000000000000000):=⟨k 9 7 11 0x59b67947d3baaa2de228db53bdb2389a9c7ac2ca054e611d36ad5518858378b2cfb51d4c89356b6ac56f1e8c91ab38cc9e329caa19314e9092cfda7055be5294acf45a04f473ccd2c434d7e31d365c6718f378f2ac0988d6bf2fc4c93c4a7301b13⟩
def b977:Cert (0x10200104002000000000000000000000,0x430450414410400000000000000000):=⟨k 9 8 14 0x7570e7e562d87add367d12c3d212b313a1c4f34e67984f1e9c2ad89ba41bd839b95606a1857df1eb09a51f9e6872de27155eb718a5ef42cf988dd1a9ce086b2a04f2b155a351ac1866e955a14c6a19c37ac39ba4b8936c6ab3c28dbddc7135c996e576598d0e0df62183b72bbda1c28daa99fef9f9b2d59ded2bef8c4deb919276b6a5033e4f15f34da8c0a0e311a99475899519be6e96a6f5b0d126d29117aa63173e43594c4d199b7389cccf9650d313e2ecb7c852ac3379a17c27cb87d4ab0cc8b6e374caf965451a989a1603⟩
def b978:Cert (0x10200106000000000000000000000000,0x430450412410400000000000000000):=⟨k 9 7 12 0x56128bdfc374bd38c398a9707244472b1a7ad86c01cdd326091c5644b1ab180ebbb447201943599ca0aee374800bdc32df19739cb9cd406340a15d8ed4d901292aac0adeb91aad678b8f23c67e64f54c4e334f1fa116b13018d3⟩
def b979:Cert (0x10200184000000000000000000000000,0x430452412410400000000000000000):=⟨k 9 8 12 0xbc7ab2cf8ce8b3e4ee95a0e7396dbcdd89caa15f0abc716034ae33197af19507346aab96eb95c8e578fbe154a9568c06eab581355d5d399226e50739165a23348bb16f582b0f242f87c352889218064df2e489b16b4690aed678eb9c6211a0391f8e2fe6bab3302e0b235ad1b8dd568f32375be3b5f3dd6813aa525a11be247c5ee4a8f323322b3ccf30a80017aa0552c156b91a35c88d9e7244e1501700234048d898d3⟩
def b980:Cert (0x10200104000000000000000000000000,0x4304d2412410400000000000000000):=⟨k 9 7 13 0xa51e02971d365f0e26e559e5cb09582896c96eeab404978a55c5f1ed7c6316800969434e54cbad0d09027c01d2b84df7b05417ad3aa57237501216869c8d810c24984094cd3e5b8c120713d2b932af495ad013d52a74a5e34f5c8c3234d899a56956c881a5e535286929c30768013d294bd1a33⟩
def b981:Cert (0x40010200100006000000000000000000000,0x430454410410400000000000000000):=⟨k 9 7 13 0x6a46858d7b50d237ed00b66aa9ce81cde4817dadd7e946b52d7c4a4c035ea5a895e382a9b4d35e2220170e7a39e62b49b16e91aa5e8ec8dea4024f34e0a8105b071a69d331f26862b5468d61902795b1399a005869b6fb9c13ce94c63582c9212938ca77313cd499e78d5fa5aa7ba1604e82b3⟩
def b982:Cert (0x10200100006000000400000000000000,0x40000430454410410400000000000000000):=⟨k 9 7 14 0x59bb46a9167850c6d52ed039b4c5829446ff992c09da75a81409405288ccd3a525865abb2cb2cc2e6d6e984e809ed053a5d3cc60ed3160cd26812102f25ea40bb57a902e0119a1396aa518834e40fbc0231314d9000e3531da790273cf924da78201ea126d5828d48deb⟩
def b983:Cert (0x10200100006000000000000000000000,0x40000430454410410400400000000000000):=⟨k 9 7 12 0x93526801dbb4008b62926db402d99d326ebd006bfb245b26eed4f31cef5e3494f3518e3f3c580dd275b13027b93ada017b40ec5e7804dd7eb6f34f5146c05b314a538924612e84a63cc4133a1da25b58aa300645b0665b61977b1187a357a165cd3a02695bad06650177aeaee68e69ee05f19a3fcd531702e2c01bad02fb5873⟩
def b984:Cert (0x10200102004000000000000000000000,0x430454412410400000000000000000):=⟨k 9 7 14 0x17340ef4cb7c64b4bf3a782552785a67c65638590dc04a14c94470587b57e5b0dd5d64b205d6143169cafb3aa0372d115aa785a97c93a2b16680dc815afdcfd413ec816842ff3c149c785d579956fe2268d03345d1d9d104c06a5119825c785b16f9820006f09f1da4c316539565eb566ab40fa015ab84c13fcb8fb234acd085a64155894cd9e1723⟩
def b985:Cert (0x10200100004080000000000000000000,0x430456412410400000000000000000):=⟨k 9 8 14 0x9b65bb090c40ac5232b7ad572cf2ab6a9f8d530f564acf56cb4609f2aa90cb4ab2e6d7ab84b4237cb45a63094baa0188dda62c4b09b84abe3d5da56623528eb68b9eab130c9a76bc1aa92ed694c5c16237c485a05c252c170faac32c5a93057ac2f2aa65a600297c911aacd8be4cf16ba1a4d00849dfc08dc0e5b7f525006ac15af0e61368e1de40ada5a036ad576939d93c5d10897a940639295bb15ac4dceb3c7f121d2d5b0f06b1187a052aaa4b2bb2e160e5f96eec30ba1ab3a5aaebf0f39a0c7aca567abb5aaf51b08bea76fc20672494e5aa52b062355bd0c32a4e79927083224a923da0df3f474e1659d01a2de62b37af17185bb99a296ab34a152275694d89813⟩
def b986:Cert (0x10200100004002000000000000000000,0x430456412490400000000000000000):=⟨k 9 8 14 0xb7a4356bb2dee337367170e73823281e8c8cccb725604c3244dd6476b8168945ac768cdc3e7bfd10df4c933761d2fed2272ccc76eae4cdfe6b719bc0f32cde4b7aeb2038a32545bb79a6a6cd9991129813d9bf902755ecdde4f1a6a736a7800d373bf3002b35ac46d28179666411a54c40094e47d5e658e0aacf027cb3ca2668591d3ecc65584c12f0b041a2763f680c249fc41c71d596d46edc9213e59bac1257032604d4b⟩
def b987:Cert (0x10200100004000000000000000000000,0x430456412492400000000000000000):=⟨k 9 8 13 0x1999e7d25e2bc2cb2563c084a44d686b95663102643140f81e46b065425ba8de94c7864898ed52e42a7f2e31a050f2af5a512b026c4f7235b380469a028073fcbd78f16ab93e14b91d90e01322df66461e0c0e427c7090ca0c09cf3e4917ce3548154a2a02764f66827c61cd50cd2d2adab0272013abf7813d9b2322d88d52ee427754666911a04f073cc8bb9cc20e0324229461acdd4975830c7b85813b27c58ed3cf97cae59565559e4ab72a5e819352d17a4a4f75bf725581344d429959ab072d86a53fbe01185c8d5988d11be59a8072c252f53c1caab8da440e6280f8ff94af8691128e3152ac09b4d35c2e46c4fab⟩
def b988:Cert (0x10200100042000000000000000000000,0x430454414410400000000000000000):=⟨k 9 8 16 0x1a953d489429c2e6422091cd0e256f5a2d32e944aeca5e67889aa4888a49fa22270cf664d29ab45bf9227fb408c9829264af8bc5a5a958a4c8448cd56abc49594ef5357a519ec39ad3ec804e62a50c88cc17e95539f177b729e69134fd494e5be5eb4e35765865af45a65f0844aa4ae2c169912878f41cef9ea706ef3551a72d5529eb4e32dfa3e18dfac559b96191a7ac52c5f32accf9bcd39c5aaa770cbd61ccab55fbc52f78737573c333c1a223d67cf32acc06d83efa13980db1995660342c16f4de004b48bc5a53051bc06ad6934af270001663786aaa5e1314f5072f6bd3577b4f9c3a3a939956f97ca53226e3⟩
def b989:Cert (0x10200100040080000400000000000000,0x430454416410400000000000000000):=⟨k 9 8 13 0x9358a7263c4fde630b04cf5f152b4c12cd65c667215b51568589c2c065b509399a6d223c50bd4a37e2425a7695a3ad4e5011e285df3c50bd868d09cd9bcd42cabd48f05ba63ab23cde98f69e30f1b974932252364c144f7ce338a15956134e92928b4d1066d2cbcaf66e1711a38272b2154bd5c02e6194a5242b8033818305d367c96a4cb2dce24af7480150b4189c92d8b1ca5401c8f6d80e41bd252b9e68b6f9d5e24b72deb⟩
def b990:Cert (0x50200100040080000000400000000000,0x430454416410400400000000000000):=⟨k 9 6 10 0x52c0a5418d0e60f25d5ce67bd93e587f4e53a5cdbf252be4c1e4bab1aca6abd53c064b2b7cb160faf0bb5113981b7754f0f6e6c8184c3b28ce9728cc4fa0e603⟩
def b991:Cert (0x10200100040080000000400000000000,0x40430454416410400400000000000000):=⟨k 9 8 13 0x58216063189faf129dfeabb6ab5a838e75a215b6c023f430c46a8fd785db76494013199739dae16dafd7d9b670b062a1980183355aa5f0fda847865a4daec9cc26c5248c34cb01b93ace5739a6c4aeac2d86ad30b6b1c9b0eb7596f85f7db0079b4ea3680fe9889ca1a2393af1303aa5264919b558ed818ed6182c10b32eeb45a1c9cdd7aa800ceca72c8721ccc772cdb3d792a924b464a7592a56c375c209bb5e84a1e6294a32739b501f139c46b1e5c5a694f2b⟩
def b992:Cert (0x10200100040080000010000000000000,0x430454416410400400400000000000):=⟨k 9 6 9 0x1d383439e1eba4fe72b7a91f5e07b7992daf5e65ebeb84c8c384dbd4a50e6bd7e415b60cbce5b5c7a3fcfe5ebf1d5fe73223f1b5a73⟩
def b993:Cert (0x10200100040080000000000000000000,0x430454416410400410400000000000):=⟨k 9 7 11 0x84c674b80c385b4aa5394e4e3e4bd75942d39c24384915b0b4dad3993675a5a57a73a4a73807301b5619d03dcc7192ebf3a7eada4e6f5e349a3df23ee73c21c798bb78d5b372c5500aa538da3cde6910b6d80e76cc06a99243e214b66aae7b0543cdd2277c8535a152534e7c979bc9d1f0ca7f445b432b0b79a444a4e16f74851ad81cc06f5b13⟩
def b994:Cert (0x50200180040000000000000000000000,0x430454416490400000000000000000):=⟨k 9 7 13 0x727862b8f9295baa500cc6ad073152b951a01daad790abebe2dd6d93c027cde6911ab0e271c9169f0ab752200f474ae782d8efac321cfa0a7734f802c719c571801ad89d64b8b4be22dc2790cf7e0ab17878a9c552ac0643516623395120568c9695ab3⟩
def b995:Cert (0x10200180040000000000000000000000,0x40430454416490400000000000000000):=⟨k 9 8 12 0x1c9562873400e1f256bf82a5af86851538c72aa55aad2bdc6eb8c755ac9244cc956ebc5b8ed9cb31da23b68d517c2f4688b272cb6c15865b658ad0023caef6dd652ad01833551a2a14851500d33c355b42c70d5a654b5a2d45ac4e78e331d828ed0608cac56d00027065d62a27b272ed9b0dd6323795e03e11b42f22157138c1415c9e10a85232eb65b3c72d2b41c64669b34729f1c6596b1342d705866cbe9acc5a3ca73018a749dc0313249138b71a53⟩
def b996:Cert (0x10200100040000000000000000000000,0x4304d4416490400000000000000000):=⟨k 9 8 16 0x7552f05c1c16da5526e259daf9f72941ce25a65559e20e41760c9924cbd652b756e70ba63cfb38ab4de8142ec24d9196d56e44b064d6a36f0d33dad3872bf4645a12cb6ab7055ae44feac2570903ad0d6f35e8fb801a4a2202a5371c270e9792ad68c1d96fd1b3e18aa97094019326b4c5287c67c6b479a94b5c4e34a7a3155a0a4a3c8de0b9f67ca4ad86a91a7094830cb9ec0f30cf05a149116abf7138fc59253843383e12a97f03662a2a35a537ad89a33⟩
def b997:Cert (0x50200100000000040000000000000000,0x430454454410400000000000000000):=⟨k 9 6 14 0x796230978b719a6df00f7d5ac36203f40b04b94b01aed4882df146b0e7390cb1313c69568d23315ba584378014806262928d8a449598b3919e58b92c7f5743⟩
def b998:Cert (0x50200100000004000000000000000000,0x430454454410440000000000000000):=⟨k 9 8 15 0x8a2bc11939eaecb0c93156799cc0fea7cce70016b59cd2264acb58b03e4635daa548d4f15f12f71d592f30aa968f002569971b2d1be4605856192206468d908056fc5a5dd48c784a97bab8f81a406158b305e08ade29b3f51e40146e7815acd9e424cb26c58162ca1bac1e526049079660262570c92a5617494c54018dc2d0752e74a0f24c248941ae36c972e2512b0aff214296a155f12b1674b7ab41f28643⟩
def b999:Cert (0x50200100000000000000000000000000,0x430454454414440000000000000000):=⟨k 9 8 15 0xab72a4ec43c5a0a14d80a4663b45895c2831eb415d58e67307e16cc7251b39817d928d9cec9f06f16116f76ce6079590d948bf6a24ca28fb1245b374b2916f39bd3e51216728b16bac8b71e71916e51d02c2b22eb504dcae52d5f5e708674ff3012848285b8a42bab548501629fa28ec862cac868b43c2cb23ccee7b42f1e108a76a17b560d90d0570042f1bf87576a1790eb3c7d02cd86e9fa5cf00ad9224d02cec98bac850e5ebc2d0668cf13834a319eecaf84391ab3⟩
def b1000:Cert (0x10200100000004000000000000000000,0x40430454454410400000000000000000):=⟨k 9 7 16 0x1d99ca333c816697021142c87f92e030411c08a936f1d4a411d69856eaebe0b9ca52b9d25880462cd15594384068f34a16d9382df25459b8c54001615d2428f6816871aa8148ecb1dbe4744437dc4995662df402817d5c3452bc169967903f41a55980c6b35c228fc17de14755803551da05dd74349a012680166a34a301ed2c3419a15d635d021b93⟩
def b1001:Cert (0x14200100000040000000000000000000,0x40430454454414400000000000000000):=⟨k 9 8 14 0x14d00a8ce8025a68ba053c59574906172c0b71aa17ce546fe1a8c16741d3608e0415b535513c59e314f911691c082bb2c185c70d8d0892856119f50105e735688a85b8f025865cfe14685f63166ca804791d7728afab7df3a655d765b13e50a5ae296bc28ab1c95f7ca023d9b146a7b9f19a729d3d58105e69e2ecb7cecd6a9185ee73914ca76485ab30489ec5ed4494fd1e289f406b82a46aab548ad96a5da8f314a13819b0c2aec05605e2f9f5437d034dd216a6a9632a7015f57089098b37f24cc2c465c348f02ac6094a7138b2c59d93⟩
def b1002:Cert (0x40010200100000040000000000000000000,0x44430454454414400000000000000000):=⟨k 9 8 14 0xd2e755700c63d691982d5a02c6f8c9575381502c2b3c997aa38f183569e18bab00b2da55a312df2eaac02e86091e3571028cc281214e30cb9cb9c65181549be6398154a4e991b8d6699de89ca1e3118b3058874d210ab4405eab44b6acb2a41ae2c068646b124677c24b518b9d348182311af1060b37190c5329d0259a6eaa980de2a15f57d91bfb225f002dd2e9520d6968cd09b46adbfd65313c1a69faf295990d0b⟩
def b1003:Cert (0x10200100000040000000000000000000,0x40044430454454414400000000000000000):=⟨k 9 8 13 0xf9207b4858d95698865b2e5367655a76422d99edd040b8b411659cf1b21c90a02749b22cb6a215b3548d352c876a1116f39bd3749a8d6e832c8b67cba7eac4b8b221ca58859916f06d0eada3039167531764e53290ad4988769910116e53218ad9b13067392e4e60ecaa5ce46848868e458ce6c0d121486946e259cda1c0d2015ad31cd0da11dcd42d59e0d7a270c01fa04ff48854d8dc0b359ac1eb981ac8bac4b6184e5968d9272ace87e3⟩
def b1004:Cert (0x10200100000000000000000000000000,0x40430454454454400000000000000000):=⟨k 9 6 9 0x2b45824cb48ecba24765fe45baad03c58258d22d566458243cd4b569165648ecbf1ea5c2d670e6dd743⟩
def b1005:Cert (0x10000200102000000000010000000000000,0x10430450410410400000000000000000):=⟨k 9 7 11 0xcc779a067c619723d38f3a72862984f8e12e49de69a8e148ba5213849c8e7236528d441cdd6e4fcf1e36b5087221454a695c731526d2a691ae09e1065c7089af463a8ceb7ac39c25af51c926deaaacd38e07349f24e91dc1904dd744d70607392a33ae92a2b23de39dce92a019c2f978588d918d3⟩
def b1006:Cert (0x10000200102000000010000000000000000,0x10430450410410400010000000000000):=⟨k 9 8 13 0xca951dc33e315dbf79094bdc78d3943d5b24a223958a904e6e4952a1dad5e3692b951db343065a51c6934871cf73ca75e13d61cd16c770e36d7af1c8ea6b9392a6cd395b6439b34966c46d4d9a6db6cb3e60e13d5a7ee806b505294c7224837a8e70bd48cc6b363b86484d3dac5275fc04d8e7aaf590f6c84269b0f92747a849d3d32a131e16e9e23df2a63c27271b609c1b057c815b2873224d36ac07b90075c16c8728e78e1262821073350668b42993417a6081e49b56610a699676405781bc4c16c73f32331d034a17858d3⟩
def b1007:Cert (0x10000200102000000000000000000000000,0x10430450410410410010000000000000):=⟨k 9 8 15 0x6db34f02be7a1a2d9aea314a2d7268b4d468f9e38e72349a7ce3824292b31ae395a7df688721966ba8d94ef7250c39eaedf83546c11f3d0f734396598914729d3e5abc78c0d647e34680737ae16e89481c472ccb0f2f076bc508697e7cb1e309263920a4639a769d7ad51ab4f9f314b5fc4c7294406a418c1699ca8f543727835b6b570972ed7f13c1aa3fc9d101a54663c2c07b9ce1aa80661c654eff5cea9325cc00e699675d718d7d26466315b2742f732147858d3⟩
def b1008:Cert (0x10000200180004000010000000000000000,0x10430452410410400000000000000000):=⟨k 9 6 12 0x44d02e7475a05c8557d34559bdfabcb3c026e582a91075a60098ad0210ee66be5cd369b8b6ab52f2c2e26dd250e805cce0cf7384143123⟩
def b1009:Cert (0x10000200180000000010000000000000000,0x10430452414410400000000000000000):=⟨k 9 8 15 0x16ae4f3b6d05ac379d1784e8c37904c93f97270c2d461cd34e66a57d51ac92c9b0d6081289ceebb4c0d53e28d43a62aa7cb3451cb8db6cf12b41c6d8a200261b964ae5134ebe8c389b24723571370a79b2d319cd5bc81cd4ae66b8cf9bd604cd6cb837ba65ac740e5d974eb08ab41f318b5e1ebb54a5ace665e809b93a1ded351bf8273727e5832d43b072c09c8ff2813bddf0dded378596a78b40d44e734c76c174e39324da68696eb5aa855775cb045630deb0e66a0dc16dd2142f0b09b4446db7897a68a17f00249334810c6690be16b00269ce6982d46eaa86bd553c0900570ede7c1561b501346cb72cd217fe409d93939499cb37240bb572b3461bd603⟩
def b1010:Cert (0x10000200180004000000010000000000000,0x10430452410410410000000000000000):=⟨k 9 7 13 0x256a9765a0c84ed03268c3ba5af97cb65bf484a831659586d56ee5f2ab7ee7961755ca608c590379a612970915bcc5662b78ba5b0cb1cf22605b885e80b883982dc3b95079b5494e67a30262b626b97238498359a740d2b52b5a839a9365b6582d0e2d6802643⟩
def b1011:Cert (0x10000200180000000000010000000000000,0x10430452414410410000000000000000):=⟨k 9 8 13 0x6ab6da1a2c2528d45aff3a345a2bc58ae3347159691fd2b7ad29a36ac3341ef6a78e532dd04a529a6dca4bdc3d67cc09b2d0bdd2aa6ab5b2d0c18cdeb5556f94e5813ccee4827365aa5e5e351ab5c5a009cd351baa91cb329cd9779b9095d307b1c5546e581391ca4d22b408c32b69b65f7944cd2378501385d734f95d204dc98a6afe561dd0a5c282553ab30af36e162e32c297205cc1b48267c026f5873⟩
def b1012:Cert (0x10000200180040000000400000000000000,0x10430452410410410010000000000000):=⟨k 9 7 12 0x24fe5018d268089a744a18c19ee4f8a26695002039c1d2973dad66a04a18f2b09b97ee5a80325200139cd3e531bcad4ce9cb0d27de820cf327b546daae2c28f3a0d9a8d9215daf82e695015a31869b361b96a358e6266a2c1102add407a1ab3ce338946adfc49cd460b54b865d2b5973c0e47cdeb⟩
def b1013:Cert (0x10000200180000000000400000000000000,0x10430452450410410010000000000000):=⟨k 9 8 14 0xd545b645dc06e0c72e5909aea3b55232ef345cb1da9cd9538e4e4e47196adcf00ca8d49d6d43cb3288591c245ca928d5d666b8cd36fc4f5b0c6b84b1c3294d249d0b4cf82a6ade6e37aa41ed4f0a3da0ad17259603349069201f788e56694e735c15af423e39385abe142b65651af830deb0e61b438a786dc20aea9a80ee5eb6b003b9743651a82dbe26bd0e86314a928617ab4753d6886de6019f282509eba8f6ab6b00a65472e94481cb2826beafc56a61ee486f58d3⟩
def b1014:Cert (0x10000200180000000000000000000000000,0x10430452410410410410000000000000):=⟨k 9 8 17 0x36df3c6de20bd104f978e69a8c1688d9a10d42976db6580d1ac6695e40a533489abccd46db302e96a81ae2c2b01daa81a0a2135e1583d6ca14e4c39b28a429800fc396e6f9a3c071c9d0e14cf0cb12807726e52345a8a376b86ef725abd743e5e4f1506a719d1bcd469374ba2906a6eba28733696a8dc6605f128d39f2a714fe3d515a07e33e285be30dfccb219d6e6e0a973525002f15c10cab75a09cd1b56db4a3690d5d3b5b53756a3560b48bdf213a3a180e15c923027caa788daae36910a9390bc5c2e8c09967438d35a98ed4e643cce172d5006648da40ab255239716d588d918d3⟩
def b1015:Cert (0x10000202100002000000400000000000000,0x104304d2410410400000000000000000):=⟨k 9 6 10 0x84877e58e6235ca38f40932fcc12e131c1ac060a74f565c2746d00a0494a3d5963b5e800d634ff3b7e5fea0d8e39fae5e04a4e5867d984f5813⟩
def b1016:Cert (0x10000200100002000000400000000000000,0x104324d2410410400000000000000000):=⟨k 9 8 16 0xcca149d46247954191ac482ac80669011ce84cd01a0c8546aa28f80947512aaea6634af8260d509373e2e36b9f542513432e5bd156d5e650b0269345224d582d05a358ed12f8b49a54d0869ea5a954348bde15d00e69b5c80b8ad019a8d3f5f512e9769b600170104f3205c042469fa950952ed36c002e0209b560a6bb434e8153f55278d1a43392ca68280c9cf02685c2542928073e5b2508a128456ac0615d8e1c29ae3b7847393cad51ee756b5096a342b358ef6580e1656a930e69378477a18ada50635597430869e652806fb259ace168b54a1cc92c510335438f14413d4925c8abccc136ae147964000ad5b7305a620fa96e6e93bf52834a02f849604d4b⟩
def b1017:Cert (0x10000200100002000000010000000000000,0x104304d2410410400400000000000000):=⟨k 9 7 12 0x366a7256c8d16d0d4426cf80c6a56d05649724d2cea4a4e8073d4b5ec495b65f791c0e78a795258f468ab40b707606b04c9ea3519ccd5a237cd09a8f41cdd34972e26e13d6d5a578984e5353be5926d4daa5d8719f3027b97a1204edfa12acb8c91168121dd692bd004f9297a93848adb1d6d90c3caab06358d3⟩
def b1018:Cert (0x10000200100002000010000000000000000,0x104304d2410410400410000000000000):=⟨k 9 8 15 0x12b6422da1acd7a8e0ed8e03384d9393356a42c2e680314d94d71a62bc15403529345ef1ae80732dba700934c6ed657493e001ada6e7f94a1241a4d02f8b5579a036add31c49ac3f2aa0e6ea37ee4067c3503b932dca986496d65b50fa3b1829f36a127dd852a536bcaed618dcff6ad308978d6676b02d19f245408877495ae3e1c238d181c3e708f30b895500d86baa0c79a3cc9d266f3106534a879a56a5813⟩
def b1019:Cert (0x10000200100002000000000000000000000,0x104304d2410410410410000000000000):=⟨k 9 7 14 0xe54e48508b544d361a4c7be12a2c7806f31aa149b6da187309b9cc214a7269f28731a6e949b4399b89da0e6d4ef6871d46bbdba351e24480f1a11046e332a99b298265157b59295e35ba519a9b1ea4a94bd1b565b5091960a6a96aa35a7302613408e48bd78439129a7095037faa934532096db66815d8c92e47224bd7191aec84b7204d1983552b42b6da25d96e409a9603⟩
def b1020:Cert (0x10000202100000000010000000000000000,0x104304d2412410400000000000000000):=⟨k 9 8 17 0x212298e6db47ba979472a6b90069d61615e65e86b0188d7a8ef5342b0e7298e39391b6853860aa4db6799cadbda9cb335da566646b94b9e14fd72bf28620d17462b8c1b3a563ced3b5e20be51af8bae3894c26cabd306562dda2652b12f65ad4dcb6ca5f1cd869b592dc4a43209a6d3669b50769c2deb027290572d52e39235c7369af5d968b4188b758ae865a05b97b3548283804727a9b3ee9170b8e7431da022680e58e604e268002ef5bade2e1442a1858d3⟩
def b1021:Cert (0x10000202100000000000400000000000000,0x104304d2412410410000000000000000):=⟨k 9 8 16 0x1c914897001a8057ab2db6b930dc203c73a1d2ddbc04263965d4da18d3f58616d27c95e64d991711a0317680733c6799dbc68d8b5c2546cf772fc604e164028d764258bc1d5c84ba9a358d361a87f6610d1b20216d3d226a7352678e665d26086503d42ba0c6b6936c0366e5e28d191af01813e2ca6d0b284b0c146fa08bc2cb8e60b643ce1223516e738e664798ee5ced47863d7a1e67345a49b72ff264e67535280304d12523ba2b9743027a3⟩
def b1022:Cert (0x10000202100000000000000000000000000,0x104304d2412410410400000000000000):=⟨k 9 8 13 0x216807153c2800c689368000268b4cfa005c76db38500200f94698fef920069ca6c1ada0004ec6534009e3429b1e78ef43b5c4ed273b52e68b4cb01aad49ca1813d1f2657828900346bb2018d04688dd19b06b68d3244e390cbc4ed36d6ac0604f8b6cc27078b6218e5e28297ad16ac7ca35e8d16eaf7314ed58e138772e2f326581605e546b4ed902eca8488e6936a699607d2d2ac035864f9b415d00e6095ab502721a6f948c2a5b65404bb9a4db212a16302c5229c195125cbe2c69cf3⟩
def b1023:Cert (0x10000280100000002000000000000000000,0x104324d2412410400000000000000000):=⟨k 9 8 12 0x1b6c7002901544942b923965f0cd3ab35d4759f26a5ab11ad4c4db6d93018961b55b9ad97720e1474d5abb200dc9ea80711ce869975e1b8acc929209c4b3a5e3ead82a12d96d023c95a0f9516c3568b6279ee4afac95ea4e94d88387b982d295999324c1e99821b1c37206eae76e516992a8271372e98f3e4cf15997ba6b2acdcb5181355b0c1e4281349ad36ca7998cc802a518972b58f3c30a20b09aaca18d3⟩
def b1024:Cert (0x10000280100000000000000000000000000,0x104324d2412412400000000000000000):=⟨k 9 8 14 0xd2a2872873dcf80e6dfb991e0389581349b85cad4d26d52827391ca1cc698ed1da34f86e4098936da180d16f8a9b413bf8dbf552b0266352839e6de5aa6eb436b4a1a73ce540f23836499600e25eac770165924d9ac4a0013439b7e91520354a56839606400f3026d3686493501e10d3627aa27851a63bd961c6da6399494e627f001c65a80e9c72e493639e02cb84d35186d6a50070da0772c1639d0e939912c46c77ca49ae5806acd50e3c5104ec698ff4a112e151630add277a51a80e4bb573cd981345eb832d3a1472e394a630e6d2a6d227b966cf926cc2c69ab3⟩
def b1025:Cert (0x10000200100004000000000000000000000,0x104b24d2412410400000000000000000):=⟨k 9 6 11 0x4a74a42d06556c33d54a3241ee999867658f3a4fb0d23c366791e1d6814983536e8ebda82e18075b401684b⟩
def b1026:Cert (0x10000200100000000000000000000000000,0x104b24d2416410400000000000000000):=⟨k 9 8 17 0x522535e12251cf32e5c9526b138e7e7b2ea696d73cb6bd71c9e62b704f2db82746c2e7b564cd6c95376a79f8db6e518a5a45f1897d2746353cc76e5f0931ab391d6740d4ad8e6d789da49ba4e42b3548f0dbe81ada9e69cd16c26d8f436270c2b315a4af7c712bd06c1a827998e2aa7332dd2f472270eb89a3d9531ce26a73dad898131da6354834f7f8d380bdf953dc53b53dd39925efb2604d46ab5cf75ac47ad56b9369bb51ce86eb1dc6f52128def7c702b3542daacc0c0f7a7239534cbda9e7136a699675b4c4c09a2f7d0c39a2d5385f895a6a8e0d7534293825d0dcd0c4ed3530268bdea02f851e66b6c45efa1813b262a17c246be1a935398131262603⟩
def b1027:Cert (0x400000200102004000010000000000000000,0x10010430450410410400000000000000000):=⟨k 9 7 14 0x94bd29687759a0c01fd1d7034920cd8b7205ebb57bdd9b1e069df8565d063b18ef5f13b576f03418c5b9053d9a0ae012d7c88260ce539c14806ace9c0d0009aa3beeb8e0739ca952e9cb739cc13918598d5642b70e4a58a4616abf4ecd0b⟩
def b1028:Cert (0x400000200102000000010000000000000000,0x10010430450414410400000000000000000):=⟨k 9 7 14 0x65711dd3849d3e2118044be81a40c345210b8dabc4cd7c4b5619b2dc99274aeaab76da9d6c37acd6cf824bd13a3e19364c784e3ec90e3987349a2376938ac8e7b9723d07391f25a80c0bd28db6417706256e704c00a9aed9da7276309b34fcb9382ec953c42cc13d70ef3483b0d96aa418deb01cad7a6a0ef894a12fad468e6c6f403b563851ef91bb3⟩
def b1029:Cert (0x400000202100000000010000000000000000,0x10010430452410410400000000000000000):=⟨k 9 8 15 0x30d40ac7a3d625eb0b84b1e3c5272703712e4cd688d50bc2c2b65af7e25eb0b1ac0e8cab1721efece151f6239b6d0015873a9b6598dcc9801a2ad00dae937cf140fe10c078257ebe539f22e18d29b8c143b1ee46cb6659a00cb31a8c372d69b6dda34a5fa033b5b0e58391e7635500b933ed76582da6e6b0c94c63596dc061064342be16f58130ccab1da86b00191a8e708171ab200e58a6d2837ac7687742f13858a4eb1a6236e909ebef4bf13b451806a1f758a50f6ac07993cb9345eb0268a21472f26b03ad95290b1a6ea343cb5e290a6c1eb91bb3⟩
def b1030:Cert (0x400000280100000000010000000000000000,0x10010432452410410400000000000000000):=⟨k 9 8 14 0xd2235ceb4b024a4b2018a90fe32d5f4b4acc76e174e00d46f1ec35038cf9bcd6a0f12b026635481951a7cc098731da6ae403aa0ed4ac698e438d469a02c649b2ed78170e15765991a6ecc76f00512d3387315499712cc56a5701241baa5f74353a82c7981369a942567dc9571925d55c74a5a6db6cb7673963852930789010c634f4753439c9b2e560949c026b93084bb201aa6ce55c9b2d69c9718ae8967eae45b4eb350196d018c4ad58d4c76971c490f3027390234d3acd4078434c0b⟩
def b1031:Cert (0x400000200100000000010000000000000000,0x100104b2452410410400000000000000000):=⟨k 9 8 14 0xa40bcd1d9b4a9a3c15d8f5b8d8e4d2cb5a0a6c803b069f170902eecb279a2414c8c69b5653568a5e12b4a29a550d7097661cf9234121db34da76685b8d0e4702bf5c1640471b345aa3e950a0ee37cb4ac3345831adc6c7002125f81684b046ac84969c3b782b9302e0aece19865b68970ca242f1b25a9395ae40398d4203bb30ac7692cd724bd637cad0adb31dde9c96587314c25c82580d53091bc05d71346a79924039365b091ae4619220921c17ac79a361ae2db8ab534da830c8f3dac098ed4c80cd204c6981763⟩
def b1032:Cert (0x400000200180004000000010000000000000,0x10010430450410410410000000000000000):=⟨k 9 7 13 0xea4009435241374eb6b39e27f327ce302cb566355abd32c37ad59a2677a0670a8d5413d709fa2b10b0e6cb2301834c166ba7e052785c2b82a8c99f0a463b5468c96f9a3eb7670aabc4d82383da3cfd6015d198d26985be1746e5813⟩
def b1033:Cert (0x400000200180040000000010000000000000,0x10010430450414410410000000000000000):=⟨k 9 7 14 0xdb589c8c32a5733b732e4655804d4cca33d29c98b260c968c7383b182d63dc82a7ddcb5a74b5461cb05f093ad4c0acf92a7d1c16db5c98916a031d9739c042c8a37894619d3911ab255bc0a960b469cfd2cce2ec039c2d0e2b2b6de6c56f13fcd5030c67cdeb⟩
def b1034:Cert (0x400000200180000000000010000000000000,0x10010430450454410410000000000000000):=⟨k 9 7 12 0x4db1871bd49c116d97271db09b24e6a345ae4ff688d7bdc88582e45a7b92e28e724b34e520b0c8ea1eb1af52a4829a70d3297ad0d4e5838d43921382698561cc5783df856b34c5613c33e609e3fd72b4541b8f765224ecb31e148e06e116d6a59030c63b418c2698a8541249cbd4872497215f6439c4a4aadeb51bb3⟩
def b1035:Cert (0x400000202100000000000010000000000000,0x100104304d0410410410000000000000000):=⟨k 9 8 13 0x116ab2cf8ee191a3e587e36ad0c6b8c19ce4c6d593eca70f8d4d576acb653525ca63590d2620fe6b338be16f58139cc725244455ae1785862e43d62a6b635a3d01369a635eb0ac39f2476bd28c7692bd7230c817754bc79a24a942e18dc8e52352d18ed021f7dc810398ed919ab57062e4efc2f67d348af7aec94643766a95ae1cc34c70ab0ce0c76bb1cb34a94721204da6b97a371b850912b2762171c72dc893b2c8eb71a77a536b21a4df5dbc4b24d96058d3⟩
def b1036:Cert (0x400000280100000000000010000000000000,0x100104324d0410410410000000000000000):=⟨k 9 7 11 0xca1e5608c98a8f395b2ee14605c55686b6302e1cf72a7901c766492e08d0207306546a05dd8e58d334a89ae63539870574f494ac0998d6a42d8cc695669721d596ecc56d93b154ce04dc6b9634c866950add383b76857463b5a8958132da9405c398ed5077e13297306d634c0b⟩
def b1037:Cert (0x400000200100000000000010000000000000,0x100104b24d0410410410000000000000000):=⟨k 9 8 13 0x538527503b6142b8e709421a31af78561ce12d795f09918edda3e7b950c3586f7a1073767f94eef7d9076b561c0262933d971e6b84f4d5870a83b5d8858a76b1a70b223bccd2ae9b09b262b74b0ce8e1383918edda3e6eccb6e05218d0acd26745eb9a426eb7661cc334582c9d87912cd2a4c698a528324bb49b64d36a6d81e965b747ea24da81830268b75237b0dd24112b15b27b8d192a77dac0992cd79cbd637c25587c4a0ac95281a2d18130e64b0484c0c56e8418ad3ad3204dac6981763⟩
def b1038:Cert (0x400000200180004000000000000000000000,0x10010430450410410410010000000000000):=⟨k 9 7 10 0x6e6954614dab4ed15373c46811af69aa33ace6e97b263966507912e79e1b56f5aa91d6bc956ab04c894b08036d57852342cf2418f9b5467375f2ea35471604f86c2f168bd7bac85f57919e4aae362f1cb6952d40f6ba9b5663⟩
def b1039:Cert (0x400000200180040000000000000000000000,0x10010430450414410410010000000000000):=⟨k 9 7 14 0x1a7471e690acb873706834e84a33db8df2350515649daeae51ac98289752da6a7630ce82e730a9c8f3a0a8d406dcd16e17d1ad45acc6a5721101856635a9c582b092e0b39b696ac33e7e04154c5e118d6a3ad69a29de8b4287c62dc6f1e8c31d960a39fec8a6d8e60d40e59b79b8de0b428c33c7c91e572958574a8ccf9828970c913478bc36adeb⟩
def b1040:Cert (0x400000200180000000000000000000000000,0x10010430450454410410010000000000000):=⟨k 9 8 15 0x172e515d852d83f82d6a4421364d5a9dd46f52708291b87b2e4789b293b938552fd9e3d8ea1a86b14f1f2505a279c2e04d4d47d36d6ae36a530bfe4ab33d8356b9182d52685a2e7b920fb069c386d72dc984859675a932a37ac2b1cb1c26b16935c9d9603c48a6c8730bdc62c5364c3c262b48e9424d97467953ce52b82e1428d593428c58cd83b0f86f5e27139cdaa432b2893f240c39a7b9dc9f1098b90e4c39ee48701dbc0f982787d72b473934a814aae284ac37ac5690d9ac309fa6afd1a16e4a3956da62cb91bb3⟩
def b1041:Cert (0x400000200102004000000000000000000000,0x100104304d0410410410010000000000000):=⟨k 9 7 12 0x9cc24b362963f92f5c258806c371be4e22a54db26a07390633495755c6793462ab9f27e2c921cd460b5ebd58551d623639c257a5317c92a010305b5425461578c0e093e49ab100d4b11aec227148dab454ae2400c8f762d188d2bf8b448d0b⟩
def b1042:Cert (0x400000200102000000000000000000000000,0x100104304d0414410410010000000000000):=⟨k 9 8 13 0x42b31269134a49cc6b2d97c9a87e73555a43e299e7430c3367b56a39a62921b94ac327ce14a6148e39e274ef3538d45ac3257d87a42fadd6c32a167ccd4afeced18b19e70e5c2054f5c8dd9b6d7a5229ecb36fd625eb84a8f39c2bdfb4db6dabd657a1026cb6af124350109a619238a706f5b0c33843481d9893272723dcb64b9df2c4135246a5e8f0e45971cc39ee66bce5c99aed1734709c97c6a5160991b5ab5c9d8f93c5ab54f34726105705821b7a8998a6a385e266073edc669d703606c37ad1627259603⟩
def b1043:Cert (0x400000202100000000000000000000000000,0x100104304d2410410410010000000000000):=⟨k 9 8 14 0x1a6130942da84302354234a830f58d7b9c272213d4812c0f0ac7b07bf72a18487bc2b0e60b65f26459f1cc15412769544be0935a8ef21d96798e6e7688789da50c7c7346358d3e4a5e791a61991d254b47a95adcbd591f30e48dcd96e5eb1a6437670b4ca390da4d2c35034d26f9092c6636cb62d26a2c5a224d1a4df36a51669b1ee5178053c9ac31a6e5cac3c7b2cc793486853e21860f5813⟩
def b1044:Cert (0x400000280100000000000000000000000000,0x100104324d2410410410010000000000000):=⟨k 9 8 12 0x1c6a5f2b54ee35481cc070dc69570d6a01897495063544132db64d5a64cbbb140f1b9cad9297e12581354c11aa88269b589b9ce64b4c8731a6db54f0a030bf824d30d40712c94b6d93570b04c76d1580ac76c9604d52a96ae726209872d6b092c69816695135d469f7911cc73640395b2903b4f9bb3758549b64cd546d60cc6a8d1f16eb64b26ae4809ee54291d81ced6a4d28da4d31c5c8ddbd849623588c3561c1a643⟩
def b1045:Cert (0x400000200100000000000000000000000000,0x100104b24d2410410410010000000000000):=⟨k 9 8 17 0x95b6782d16b431af5c2689694bb1db038093680b8edda1dbc580cd2ecdb9c1154498bc3da02e3b5d9c2406d5c25db95371b1c0015c6d6a307bca9681ce32540e0a64ed58a76b1a6535d9a7fc8de00383491b8d81828d1d9b5a170a0a5f65811556a8fc0b9e4c8f08958d60b212ff4e9c4922a6c0f06258cd8387169b8da5dbc09c33f592abff134ee34dfedcc1541a48e46d7fdb8b472624527b90eff52b6470ae5e060d5024f08d4018563925b2e4e3951cd78e6e46f128572e1580e96ce6383598d6a9015900e6a940ea35c9c56c9fa325a2e3dab6b0269b4080ab5834096a43cf10c28da82c6981763⟩
def b1046:Cert (0x10000000200102000000000400000000000000,0x410010430450410410400000000000000000):=⟨k 9 7 13 0x26f8338ed424e6f0725c3582d72c7b19af8c0734e1439bdd38b962a3d7217d8d942ad3f1490c40ceb6c862a3e0ac78c06e4cd30b34e1448c3ced48c8515e0ccd26dc2ac619e06df882a0b01b972b50abb62609e25399cd850ae8fb0e5bb30cf8f5b164400a867368f0cd105173d50bf8ac704736cb01ead971e541da8ce4769359a35335b2c39c73⟩
def b1047:Cert (0x10000000202100000000000400000000000000,0x410010430452410410400000000000000000):=⟨k 9 7 13 0x66a9200203ce40e358902d0dcbfad80a34897a9f380a1fab2a531e20b562ce985971cf9794296b8e685176108137c9180d5680551f600f2239b97ebbc820033a16270b356167d1588e68ad5d17c76354f468b122d3040fb196d21a2a7e80090b72c099a9d392540bc820e5bb3⟩
def b1048:Cert (0x10000000200100000000000400000000000000,0x410010432452410410400000000000000000):=⟨k 9 8 15 0x3582e0072074e31e69c2db3c4a422d02742398e40f1c91abdde001372e93cb1cdc9e24d53904766399a7891a125ca00ac0ee4cb6e25498906d501581e68ec5c81372c768128f0a8e789c2c4cd345b04427660aec2a0524d02e85b96d341656d2fd52dcecbe2c28391cf0643b575b3c1512d242812e160ba64069cf572f3213406e4e394395b65b6d6db04d39ea55dcb767536a69d6c4c35bb96d92cd985cac1248d8e581305a3897051136cb9afcaa00ee4eb347e024140772d52145b40f438e66ac559c2fd5cb02605f2d4d72026db5c9d9828560ae5dca38ec02516e37b3c78132af321781c668135a7536696590d4b⟩
def b1049:Cert (0x10000000204100000000000000000000000000,0x410010430450410410400400000000000000):=⟨k 9 7 11 0x72252146db1c8db47981385b0b5873472b2e816da26da158ed0a0e60c862b48e14ca079025d0f554e8c818b2d4bd503c80a9593896296afe01294e35562727258c09a2817d4f8e86fb7c86a162d546986e565a3345bbcf1ab6586789c28df0158ed466039582a2352546bc66b65873e4f8918b3⟩
def b1050:Cert (0x10000000200100040000000000000000000000,0x410010434450410410400400000000000000):=⟨k 9 8 14 0xd6ef9a525c9a8d151e6e588d7211ae52cd528311a19727343a72766235c879a2d720cdb3cca5006a7991e605a960a75ccf7b4eb453bef0051269b0dbda9c00837277b538030b11a6213ad85d77b53802694b4b63727293add9eac141172aa0563b28292cd3e2ce8c17646cdc6832ca082b8da63f3af2c24a5e440a41b071b97d5a6d2dd6714bb0abd5b6792fd568db5d92b4b6b93de601b6a736db3c72ec7c5faca6680ae4ec61cc176b462957569b6c6e321a2d6209a6331a02592a3cc7367124a68b767aae106e4d46bb2cf69bafdd51769bafdb65a764a36cb2b7ea3ddd882fb749a4d4ec4685229815a61883a26e5a33⟩
def b1051:Cert (0x10000000200100000000000000000000000000,0x410010434450450410400400000000000000):=⟨k 9 8 14 0x42d31abab6575b03a639521da51b8a48067aa091618ce6d1eb472c56852310bc2d96530b17aa15a33ea6512b1ead8167f9951600d17c72394d0dc9be519c0154843953af104909c002cf56efa1b970e68f81532104e72a4012e716fbcef68e52b16fe3a1ead63d11f23b54bb175947655869cc39a25c8216edb448b90252ec22178f059b8d33c31a1cd9c8684039a60ae5042487305b212d2b12eb61084bc4a567c0e0a6ce031663b43964c4b9006e45b6c816f9217c3eac92071a6db8485f7925080695a339ccadda0e71b5b6ead62ec73942c0739613472b2c860be20bdd68ddac2e540ee4c17c68dba03d8dcb91bb3⟩
def b1052:Cert (0x200180004000000000000000000000,0x10410010430450410410400000000000000000):=⟨k 9 7 12 0x86c31fb2f469b299a7d6c381bd495bf5b5613686758264bf50e8282b04ea30e8397d9e205133c03bd0c872d56f5ecdaa7563cd756672e88986413a3a5a058a7c15623799e1c604e52d354fba92dc10d152d4c9f74f2724d52aea812e5b566394aafd10ea90b⟩
def b1053:Cert (0x200180000000000000000000000000,0x10410010430450414410400000000000000000):=⟨k 9 8 15 0x5ad07af38e6859215de9c11a878ed3e76b64d582da1bd61ce688b50df2ae3c0568d962b6c829aac393356134cb6e176b4c353d6031495f0cb9bb544ccf13584d3353af0856192433cd308066ae75a1ab09a69cc923b53b8031dd62b7dd16f05a20014b31f8ed0a30eb3c499f09c71b531cc9104a01836489c71a0dcb24e10770639711140071d6ab8b853eb92357836489c3e68b27ccd0637345401ce86336975502d663734bba31bd604d16dd4d0e815cb721f214a2085bb3⟩
def b1054:Cert (0x200102000000000000000000000000,0x104100104304d0410410400000000000000000):=⟨k 9 8 14 0xc6a7711b995669ca1c26cbc7083633abbd39f36d3329d697734eaebaa7ac9689c92b4475e13ad3a7ae398739c98da149b7e20a70c301b47b1dc91b3aad170475c7335f5704cc55066b637266b0c0b3a718734f570b24c0b4dd940cb83e2661eb0188d11a235cbcb2264a0bde2a6c72c99c2415cbb18f345cb0556eaeb84aa6ac11a4db08958021f2fae061e11d47395a15cefd506e630572c55282be16a58d3e4cab9e9cfae727cda7259c07b90077da5cb25c242c69bb3⟩
def b1055:Cert (0x280100000000000000000000000000,0x104100104304d2410410400000000000000000):=⟨k 9 8 14 0x15fdb0e735acb0e38e4c212f84ad8e5961ce4d0c46b902df7716cc46a2d3ad2953b567019ae3159b53cc8f3027598e3ada075ea809a012e8c6d340396a9c2c69b6d3a724a76e3b5dbb6dc201c704bb48330988268a85372ed500f0c604c469d3934d318d369ae4e48e50f4623539751c51ae58170e2a54815671cad3d5ad406011c60345b74e48d9c06ecc15cbcd0958f1cecb47b214e81de490a6160b34020cd02f8598c3205e83b1cb1a643⟩
def b1056:Cert (0x200100000000000000000000000000,0x104100104b04d2410410400000000000000000):=⟨k 9 8 16 0x3ab8de270981b8de1ed34d76001a3560bdeb4b200ec79ba069f165363969a034f58730595b65856e350bd56dae1b6b9c2bacb1cb6b8da6a8e6e47a12f32c731347a1ac073949a1475b927237bd61cd26c77a1cada049317582f791e1e68e52e504d24f375af7f8c92636b0260b347a4cd072e926369b40eb421a6e361309e26dc2da83d1a34a14e5a10e4ebcca13b3baea6b1ed3415d99d60a347639684eb4f814a9b437ae060aec7260b342498026ecdac8763⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 118 (s 95 (s 96 (s 82 (s 64 b0.down b1.down) (s 79 b2.down (s 85 b3.down (s 70 b4.down b5.down)))) (s 126 (s 66 b6.down (s 78 b7.down (s 84 b8.down (s 70 b9.down (s 80 b10.down b11.down))))) (s 121 (s 84 (s 136 b12.down (s 129 b13.down b14.down)) (s 78 b15.down (s 114 b16.down b17.down))) (s 101 (s 127 b18.down (s 79 b19.down b20.down)) (s 131 (s 66 (s 150 b21.down (s 114 b22.down (s 120 b23.down b24.down))) (s 81 b25.down (s 76 b26.down (s 61 b27.down b28.down)))) (s 136 (s 66 b29.down (s 61 b30.down (s 76 b31.down b32.down))) (s 81 (s 151 b33.down b34.down) (s 76 (s 151 b35.down (s 84 b36.down b37.down)) b38.down)))))))) (s 131 (s 109 (s 85 b39.down (s 75 b40.down (s 115 b41.down b42.down))) (s 137 (s 87 b43.down (s 101 b44.down (s 93 b45.down b46.down))) (s 123 (s 97 b47.down b48.down) (s 151 (s 99 b49.down (s 107 b50.down (s 93 b51.down (s 101 b52.down (s 89 b53.down (s 87 b54.down b55.down)))))) (s 88 (s 150 b56.down (s 126 b57.down (s 138 b58.down b59.down))) (s 81 (s 165 b60.down (s 179 b61.down (s 186 b62.down b63.down))) (s 74 (s 165 b64.down b65.down) (s 165 b66.down (s 87 b67.down b68.down))))))))) (s 107 (s 126 (s 94 b69.down (s 92 b70.down (s 93 b71.down (s 89 b72.down b73.down)))) (s 121 b74.down (s 136 b75.down (s 141 b76.down (s 106 (s 133 b77.down b78.down) (s 86 b79.down (s 81 b80.down b81.down))))))) (s 99 (s 88 (s 125 b82.down (s 101 b83.down b84.down)) (s 151 (s 89 b85.down (s 143 b86.down b87.down)) (s 123 (s 125 b88.down b89.down) (s 74 (s 125 b90.down (s 101 b91.down b92.down)) (s 144 (s 60 b93.down (s 53 b94.down (s 67 b95.down b96.down))) (s 67 (s 158 b97.down b98.down) (s 60 (s 165 b99.down b100.down) b101.down))))))) (s 83 (s 135 (s 89 b102.down (s 93 b103.down (s 97 b104.down b105.down))) (s 127 (s 88 b106.down b107.down) (s 103 b108.down (s 115 (s 129 b109.down b110.down) (s 123 b111.down (s 139 (s 105 b112.down b113.down) (s 147 b114.down (s 105 b115.down b116.down)))))))) (s 103 (s 137 (s 85 b117.down (s 92 b118.down (s 93 b119.down b120.down))) (s 125 (s 67 b121.down (s 123 b122.down (s 74 b123.down b124.down))) (s 143 (s 101 b125.down b126.down) (s 149 b127.down (s 101 b128.down (s 155 b129.down b130.down)))))) (s 87 (s 143 (s 75 b131.down (s 123 b132.down (s 139 b133.down (s 67 b134.down (s 155 b135.down b136.down))))) (s 101 b137.down (s 137 (s 139 b138.down b139.down) (s 125 b140.down (s 155 (s 89 b141.down b142.down) (s 161 b143.down b144.down)))))) (s 115 (s 101 (s 96 b145.down (s 88 b146.down b147.down)) (s 97 b148.down (s 85 b149.down (s 89 (s 71 b150.down (s 81 b151.down (s 96 b152.down b153.down))) b154.down)))) (s 127 (s 101 b155.down (s 93 b156.down (s 97 b157.down (s 89 (s 123 b158.down b159.down) b160.down)))) (s 123 (s 101 b161.down (s 93 b162.down (s 97 b163.down (s 89 (s 79 b164.down b165.down) b166.down)))) (s 79 (s 139 (s 93 b167.down (s 101 b168.down b169.down)) b170.down) b171.down))))))))))) (s 94 (s 138 (s 81 (s 60 (s 136 b172.down (s 124 b173.down (s 142 b174.down (s 112 b175.down b176.down)))) (s 80 b177.down (s 100 b178.down (s 90 b179.down (s 110 b180.down (s 120 b181.down (s 40 b182.down (s 150 b183.down (s 160 b184.down b185.down))))))))) (s 76 (s 78 b186.down (s 72 b187.down (s 108 b188.down (s 93 b189.down b190.down)))) (s 86 (s 72 b191.down (s 93 b192.down (s 87 b193.down b194.down))) (s 106 (s 80 b195.down (s 78 b196.down b197.down)) (s 101 (s 78 b198.down b199.down) (s 111 (s 89 b200.down (s 85 b201.down (s 95 b202.down b203.down))) (s 126 (s 66 b204.down (s 56 b205.down (s 61 b206.down b207.down))) (s 66 (s 136 b208.down b209.down) (s 131 (s 56 b210.down b211.down) b212.down))))))))) (s 126 (s 128 (s 136 b213.down (s 142 b214.down b215.down)) (s 98 (s 142 b216.down (s 124 b217.down (s 127 b218.down (s 133 b219.down b220.down)))) (s 88 (s 90 b221.down (s 105 b222.down b223.down)) (s 123 (s 78 b224.down (s 68 b225.down (s 58 b226.down (s 48 b227.down b228.down)))) (s 133 (s 95 b229.down (s 107 b230.down b231.down)) (s 103 (s 125 b232.down (s 120 b233.down (s 90 b234.down (s 95 b235.down b236.down)))) (s 143 (s 68 b237.down (s 78 b238.down (s 93 b239.down b240.down))) (s 93 b241.down b242.down)))))))) (s 120 (s 134 (s 98 b243.down (s 133 b244.down (s 124 b245.down (s 139 b246.down b247.down)))) (s 142 (s 128 b248.down (s 133 b249.down (s 108 b250.down (s 103 b251.down b252.down)))) (s 150 (s 128 b253.down (s 131 b254.down b255.down)) (s 154 (s 128 b256.down b257.down) (s 122 b258.down b259.down))))) (s 132 (s 154 (s 90 (s 93 b260.down (s 156 b261.down b262.down)) (s 100 b263.down (s 150 b264.down (s 70 (s 66 b265.down (s 96 b266.down (s 78 b267.down b268.down))) (s 60 b269.down (s 50 (s 180 b270.down b271.down) (s 40 b272.down b273.down))))))) (s 150 (s 98 b274.down (s 106 b275.down (s 146 b276.down (s 90 b277.down (s 82 b278.down (s 162 b279.down b280.down)))))) (s 142 (s 90 b281.down (s 106 b282.down (s 98 b283.down (s 82 b284.down (s 146 b285.down b286.down))))) (s 134 (s 98 b287.down (s 112 b288.down (s 105 b289.down (s 77 b290.down b291.down)))) (s 158 (s 98 b292.down (s 146 b293.down b294.down)) (s 146 (s 98 b295.down (s 105 b296.down (s 112 b297.down (s 119 b298.down (s 133 b299.down (s 77 b300.down b301.down)))))) (s 122 b302.down (s 166 b303.down b304.down)))))))) (s 122 (s 90 (s 148 b305.down b306.down) (s 96 b307.down (s 78 (s 144 b308.down b309.down) (s 72 b310.down b311.down)))) (s 128 (s 90 (s 134 b312.down b313.down) (s 96 b314.down (s 78 (s 144 b315.down (s 168 b316.down b317.down)) (s 66 (s 150 b318.down b319.down) (s 72 b320.down b321.down))))) (s 124 (s 150 (s 134 b322.down (s 133 b323.down (s 136 b324.down b325.down))) (s 142 b326.down (s 146 b327.down b328.down))) (s 134 (s 90 (s 156 b329.down b330.down) (s 108 (s 98 b331.down b332.down) (s 96 b333.down (s 78 (s 168 b334.down (s 144 b335.down b336.down)) (s 72 b337.down (s 66 (s 156 b338.down b339.down) b340.down)))))) (s 136 (s 108 (s 146 b341.down b342.down) (s 96 b343.down (s 90 b344.down (s 78 b345.down b346.down)))) (s 116 (s 142 b347.down (s 146 b348.down b349.down)) b350.down)))))))))) (s 106 (s 88 (s 126 (s 140 b351.down (s 100 b352.down (s 80 b353.down (s 90 b354.down b355.down)))) (s 132 (s 150 (s 135 b356.down (s 157 b357.down b358.down)) (s 134 b359.down (s 142 b360.down (s 86 b361.down (s 166 b362.down b363.down))))) (s 122 b364.down (s 134 (s 90 b365.down (s 84 b366.down (s 114 b367.down b368.down))) (s 136 (s 150 b369.down (s 114 b370.down b371.down)) (s 140 b372.down (s 144 b373.down (s 142 b374.down b375.down)))))))) (s 123 (s 90 (s 138 (s 73 b376.down b377.down) (s 132 b378.down (s 126 b379.down (s 134 b380.down b381.down)))) (s 93 (s 110 b382.down (s 100 b383.down (s 125 b384.down b385.down))) (s 96 b386.down (s 92 b387.down (s 87 (s 100 b388.down b389.down) (s 97 b390.down b391.down)))))) (s 98 (s 87 (s 134 b392.down (s 126 b393.down (s 124 b394.down (s 122 b395.down (s 132 b396.down b397.down))))) (s 83 (s 115 b398.down (s 80 b399.down (s 85 b400.down b401.down))) (s 89 b402.down (s 93 b403.down (s 85 (s 99 b404.down b405.down) (s 97 b406.down (s 81 b407.down b408.down))))))) (s 93 (s 135 (s 87 b409.down (s 78 b410.down (s 96 b411.down (s 132 b412.down (s 150 b413.down b414.down))))) (s 127 (s 125 b415.down (s 145 b416.down (s 100 b417.down b418.down))) (s 131 (s 133 b419.down (s 148 b420.down (s 136 b421.down (s 151 b422.down b423.down)))) (s 87 b424.down (s 107 (s 125 b425.down b426.down) (s 83 (s 111 b427.down b428.down) (s 111 b429.down (s 103 (s 125 b430.down b431.down) (s 99 (s 151 b432.down b433.down) b434.down))))))))) (s 103 (s 90 (s 137 b435.down (s 81 b436.down (s 151 b437.down b438.down))) (s 92 b439.down (s 96 (s 81 b440.down b441.down) (s 99 b442.down (s 97 b443.down b444.down))))) (s 83 (s 138 (s 92 b445.down b446.down) (s 158 (s 126 b447.down (s 127 b448.down b449.down)) (s 148 (s 109 b450.down (s 116 b451.down b452.down)) (s 133 (s 99 b453.down (s 97 b454.down (s 89 b455.down b456.down))) (s 153 b457.down (s 137 b458.down (s 81 b459.down b460.down))))))) (s 133 (s 99 (s 137 b461.down (s 74 b462.down (s 144 b463.down (s 151 b464.down b465.down)))) (s 97 b466.down (s 89 b467.down (s 81 b468.down (s 85 b469.down b470.down))))) (s 138 (s 68 b471.down (s 78 (s 97 b472.down (s 89 b473.down (s 101 b474.down b475.down))) (s 63 (s 92 b476.down b477.down) (s 92 b478.down b479.down)))) (s 78 (s 148 (s 90 b480.down (s 96 b481.down b482.down)) (s 153 (s 89 b483.down (s 97 b484.down b485.down)) (s 89 b486.down (s 97 b487.down b488.down)))) (s 73 (s 148 b489.down (s 87 b490.down (s 99 b491.down b492.down))) (s 97 b493.down b494.down))))))))))) (s 82 (s 134 (s 88 (s 84 b495.down (s 90 b496.down (s 78 b497.down (s 66 b498.down b499.down)))) (s 103 (s 116 b500.down (s 95 b501.down (s 81 b502.down (s 109 b503.down b504.down)))) (s 98 (s 96 b505.down b506.down) (s 123 (s 109 b507.down (s 115 b508.down (s 127 b509.down (s 121 b510.down b511.down)))) (s 133 (s 95 b512.down b513.down) (s 128 (s 109 b514.down b515.down) (s 138 b516.down (s 83 (s 148 b517.down (s 158 b518.down b519.down)) (s 78 b520.down b521.down))))))))) (s 110 (s 136 (s 108 b522.down (s 90 b523.down b524.down)) (s 128 (s 121 b525.down (s 112 b526.down b527.down)) (s 132 b528.down (s 140 (s 133 b529.down b530.down) b531.down)))) (s 142 (s 120 (s 96 b532.down (s 86 b533.down (s 116 b534.down (s 121 b535.down b536.down)))) (s 128 (s 90 b537.down (s 96 b538.down (s 108 b539.down (s 84 b540.down (s 72 b541.down (s 78 b542.down b543.down)))))) (s 124 (s 108 b544.down (s 138 b545.down b546.down)) (s 132 (s 146 b547.down (s 140 b548.down (s 116 b549.down (s 149 b550.down (s 131 b551.down b552.down))))) (s 116 (s 127 b553.down b554.down) (s 122 (s 136 b555.down b556.down) b557.down)))))) (s 114 (s 150 (s 136 b558.down b559.down) (s 86 b560.down (s 158 b561.down (s 166 (s 70 b562.down (s 78 b563.down b564.down)) (s 174 (s 70 b565.down b566.down) (s 182 b567.down b568.down)))))) (s 122 (s 78 (s 136 b569.down (s 124 b570.down (s 148 b571.down b572.down))) (s 70 (s 150 b573.down b574.down) (s 150 (s 124 b575.down (s 148 b576.down (s 154 b577.down b578.down))) (s 62 b579.down (s 54 (s 166 b580.down b581.down) b582.down))))) (s 98 (s 150 b583.down (s 158 b584.down (s 138 b585.down (s 146 b586.down b587.down)))) (s 138 (s 86 (s 124 b588.down b589.down) (s 78 (s 116 b590.down (s 136 b591.down (s 124 b592.down (s 112 b593.down b594.down)))) (s 150 (s 120 b595.down (s 108 b596.down (s 132 b597.down b598.down))) (s 158 (s 62 b599.down (s 46 b600.down b601.down)) (s 62 (s 174 b602.down b603.down) (s 166 (s 46 b604.down b605.down) b606.down)))))) (s 90 (s 150 (s 124 b607.down b608.down) (s 78 b609.down (s 70 b610.down b611.down))) b612.down)))))))) (s 70 (s 98 (s 124 (s 96 b613.down (s 108 b614.down (s 120 b615.down b616.down))) (s 112 (s 134 b617.down (s 142 b618.down (s 158 b619.down b620.down))) (s 100 b621.down (s 88 b622.down (s 115 (s 148 b623.down b624.down) (s 109 (s 132 b625.down b626.down) (s 97 b627.down (s 103 (s 86 b628.down b629.down) b630.down)))))))) (s 122 (s 100 (s 84 b631.down (s 88 b632.down b633.down)) (s 124 (s 90 b634.down b635.down) (s 103 (s 88 b636.down (s 90 b637.down b638.down)) (s 115 (s 88 b639.down (s 76 b640.down (s 142 b641.down (s 136 b642.down b643.down)))) (s 109 (s 90 b644.down (s 92 b645.down b646.down)) (s 97 (s 136 b647.down b648.down) (s 88 b649.down b650.down))))))) (s 114 (s 100 (s 88 b651.down b652.down) (s 88 (s 142 b653.down (s 132 b654.down (s 112 b655.down (s 152 b656.down b657.down)))) (s 112 b658.down (s 103 (s 142 b659.down b660.down) (s 115 (s 142 b661.down (s 154 b662.down b663.down)) (s 97 b664.down b665.down)))))) (s 110 (s 66 b666.down (s 74 b667.down (s 58 b668.down (s 50 b669.down (s 146 b670.down b671.down))))) (s 126 (s 90 (s 88 b672.down (s 112 b673.down (s 100 b674.down (s 103 b675.down b676.down)))) (s 74 (s 88 b677.down b678.down) (s 66 (s 88 (s 154 b679.down b680.down) (s 128 b681.down (s 78 b682.down b683.down))) (s 146 (s 112 b684.down (s 100 b685.down (s 124 b686.down b687.down))) (s 58 (s 154 b688.down (s 162 b689.down (s 178 b690.down b691.down))) (s 154 (s 50 b692.down (s 42 b693.down b694.down)) (s 50 (s 162 b695.down b696.down) b697.down))))))) (s 134 (s 90 (s 88 b698.down (s 103 b699.down (s 109 b700.down (s 115 b701.down b702.down)))) (s 86 (s 146 b703.down b704.down) (s 146 b705.down (s 154 b706.down (s 66 b707.down b708.down))))) (s 86 (s 146 (s 120 b709.down (s 124 b710.down b711.down)) (s 142 (s 90 b712.down b713.down) b714.down)) (s 142 (s 136 b715.down (s 112 b716.down (s 128 b717.down b718.down))) (s 150 (s 128 b719.down b720.down) (s 112 b721.down (s 136 b722.down (s 128 b723.down b724.down)))))))))))) (s 88 (s 110 (s 90 (s 136 b725.down b726.down) (s 114 b727.down (s 122 b728.down (s 58 b729.down (s 74 b730.down (s 50 b731.down (s 42 b732.down b733.down))))))) (s 86 (s 114 (s 80 b734.down (s 60 b735.down b736.down)) (s 126 (s 80 b737.down (s 105 b738.down (s 100 b739.down b740.down))) (s 98 b741.down (s 134 (s 66 b742.down b743.down) (s 142 b744.down (s 124 b745.down (s 128 b746.down b747.down))))))) (s 98 (s 126 (s 127 b748.down (s 124 b749.down (s 142 b750.down b751.down))) (s 134 b752.down (s 142 b753.down (s 150 b754.down b755.down)))) (s 114 (s 126 (s 90 b756.down (s 74 b757.down (s 78 b758.down b759.down))) (s 78 (s 136 b760.down b761.down) (s 54 (s 142 b762.down b763.down) (s 66 b764.down (s 74 b765.down (s 58 b766.down b767.down)))))) (s 122 (s 90 (s 126 b768.down (s 84 b769.down (s 119 b770.down (s 133 b771.down b772.down)))) (s 78 (s 80 b773.down (s 115 b774.down (s 125 b775.down (s 135 b776.down (s 85 b777.down b778.down))))) (s 66 (s 126 b779.down (s 150 b780.down b781.down)) (s 74 b782.down b783.down)))) (s 134 (s 90 (s 142 b784.down (s 154 b785.down (s 166 b786.down (s 58 b787.down (s 190 b788.down b789.down))))) (s 78 (s 138 b790.down (s 66 b791.down b792.down)) b793.down)) (s 126 (s 74 (s 80 b794.down (s 90 b795.down (s 140 b796.down b797.down))) (s 90 (s 62 b798.down (s 38 b799.down (s 26 b800.down (s 158 b801.down (s 170 b802.down b803.down))))) (s 66 (s 80 b804.down (s 125 b805.down (s 100 b806.down b807.down))) (s 58 b808.down b809.down)))) (s 90 (s 142 (s 136 b810.down b811.down) (s 150 (s 128 b812.down b813.down) (s 78 b814.down (s 158 b815.down b816.down)))) (s 116 b817.down (s 136 b818.down (s 124 b819.down b820.down))))))))))) (s 100 (s 86 (s 98 (s 120 b821.down (s 132 b822.down (s 124 b823.down (s 126 b824.down b825.down)))) (s 138 (s 142 b826.down (s 154 b827.down (s 166 b828.down (s 178 b829.down b830.down)))) (s 142 (s 103 b831.down b832.down) (s 110 b833.down (s 146 (s 128 b834.down b835.down) (s 126 (s 58 b836.down (s 154 b837.down b838.down)) b839.down)))))) (s 110 (s 78 (s 85 b840.down (s 84 b841.down (s 92 b842.down (s 87 b843.down b844.down)))) (s 84 b845.down (s 74 b846.down (s 80 b847.down (s 76 b848.down b849.down))))) (s 78 (s 90 (s 116 b850.down (s 126 b851.down (s 136 b852.down b853.down))) (s 98 (s 85 b854.down (s 84 b855.down b856.down)) (s 114 (s 92 b857.down (s 85 b858.down (s 84 b859.down (s 93 b860.down b861.down)))) (s 126 (s 92 b862.down (s 85 b863.down (s 84 b864.down (s 93 (s 146 b865.down (s 154 b866.down b867.down)) (s 87 (s 138 b868.down (s 66 b869.down b870.down)) b871.down))))) (s 92 b872.down (s 84 b873.down (s 85 b874.down (s 93 b875.down b876.down)))))))) (s 126 (s 90 (s 79 b877.down (s 81 b878.down (s 84 b879.down (s 77 b880.down b881.down)))) (s 98 (s 84 b882.down (s 80 b883.down b884.down)) (s 66 (s 92 b885.down (s 84 b886.down b887.down)) b888.down))) (s 90 (s 142 b889.down (s 150 b890.down (s 62 b891.down b892.down))) (s 98 (s 142 b893.down (s 150 b894.down b895.down)) (s 114 (s 142 b896.down (s 62 b897.down b898.down)) (s 62 b899.down (s 66 b900.down b901.down))))))))) (s 112 (s 98 (s 76 b902.down (s 85 b903.down (s 73 b904.down b905.down))) (s 90 (s 73 (s 142 b906.down (s 126 b907.down (s 138 b908.down (s 110 b909.down b910.down)))) (s 85 b911.down (s 103 b912.down (s 79 (s 78 b913.down b914.down) (s 67 b915.down b916.down))))) (s 86 (s 114 b917.down (s 66 b918.down (s 74 b919.down (s 146 b920.down (s 58 b921.down b922.down))))) (s 110 (s 74 b923.down (s 78 b924.down (s 92 b925.down b926.down))) (s 74 b927.down (s 78 (s 114 b928.down (s 138 b929.down (s 126 b930.down b931.down))) (s 66 b932.down b933.down))))))) (s 76 (s 98 (s 124 b934.down (s 115 (s 122 b935.down (s 134 b936.down b937.down)) (s 109 b938.down (s 121 b939.down (s 103 b940.down b941.down))))) (s 86 (s 114 b942.down (s 138 (s 109 b943.down b944.down) (s 74 b945.down (s 146 b946.down (s 154 b947.down b948.down))))) (s 110 (s 109 b949.down (s 121 b950.down (s 97 b951.down b952.down))) (s 74 (s 126 b953.down b954.down) (s 114 (s 115 (s 142 b955.down b956.down) (s 103 b957.down b958.down)) (s 78 (s 122 (s 124 b959.down (s 115 b960.down (s 109 b961.down b962.down))) (s 138 (s 115 b963.down (s 109 b964.down b965.down)) (s 126 (s 66 b966.down (s 58 b967.down (s 42 b968.down b969.down))) (s 66 b970.down (s 154 b971.down b972.down))))) (s 66 (s 126 b973.down b974.down) b975.down))))))) (s 124 (s 98 (s 85 (s 86 b976.down b977.down) (s 97 b978.down (s 103 b979.down b980.down))) (s 86 (s 85 (s 138 b981.down (s 58 b982.down b983.down)) (s 97 b984.down (s 79 b985.down (s 73 b986.down b987.down)))) (s 90 (s 85 b988.down (s 79 (s 58 b989.down (s 46 (s 126 b990.down b991.down) (s 52 b992.down b993.down))) (s 103 (s 126 b994.down b995.down) b996.down))) (s 126 (s 66 b997.down (s 74 b998.down b999.down)) (s 74 b1000.down (s 78 (s 122 b1001.down (s 138 b1002.down b1003.down)) b1004.down)))))) (s 136 (s 97 (s 52 b1005.down (s 64 b1006.down b1007.down)) (s 103 (s 64 (s 86 b1008.down b1009.down) (s 52 (s 86 b1010.down b1011.down) (s 58 (s 90 b1012.down b1013.down) b1014.down))) (s 85 (s 58 (s 109 b1015.down b1016.down) (s 52 b1017.down (s 64 b1018.down b1019.down))) (s 109 (s 64 b1020.down (s 58 b1021.down b1022.down)) (s 115 (s 73 b1023.down b1024.down) (s 86 b1025.down b1026.down)))))) (s 142 (s 64 (s 97 (s 86 b1027.down b1028.down) (s 109 b1029.down (s 115 b1030.down b1031.down))) (s 52 (s 103 (s 86 b1032.down (s 90 b1033.down b1034.down)) (s 109 b1035.down (s 115 b1036.down b1037.down))) (s 103 (s 86 b1038.down (s 90 b1039.down b1040.down)) (s 97 (s 86 b1041.down b1042.down) (s 109 b1043.down (s 115 b1044.down b1045.down)))))) (s 148 (s 58 (s 97 b1046.down (s 109 b1047.down b1048.down)) (s 110 b1049.down (s 90 b1050.down b1051.down))) (s 103 (s 86 b1052.down b1053.down) (s 97 b1054.down (s 115 b1055.down b1056.down))))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H4 :=
  OMA.AP216.finish OMA.AP216.closed_root

