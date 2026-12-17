import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
-- Two red cells in a triple force the third blue. Fourteen blue cells in a
-- progression of length fifteen force the last cell red. After propagation
-- the tree splits a remaining cell, trying central positions first. Each
-- packed block proves its contradiction by kernel reduction. The last term
-- combines the blocks by cases on the colors of the initial split cells.
-- Store each independently proved block as a lifted proposition so Lean
-- checks the definitions as it reaches them. The case tree projects the
-- proofs with PLift.down. Every certificate still uses decide +kernel.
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




def initR : Nat := 0x100008000000000000000000000
def initB : Nat := 0x208228248200000000000000000000000
def palCh0 : Nat := 0x2f36b5343caf2db9b037a4a73133a2382ba6a0b3ab35adb13b3e5ca940a370393aa59e6b98659f7796427a9d733f7d3d454d679a9450724443a19988925f8461477f8c546e4c9c4b4186628f6c7c594990747e486095535a85978d5878808352649b4f555e76914e896a51564a878b935b8e828a
def palNc0 : Nat := 0x3c29af21372f2ba02da7b338a63ea2333a403badabb1985c313565969e949aa97744394270506ba348929d8845434b9c4d9f5a7d4c3d86904773a561546e7a674a627f5e97723f6a8c41524f59649599a184499b8f58535f7c56604e7e8055856c74838e768b918d51897887938a5b82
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 87 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h104
    · exact h87
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
    · exact h111
    · exact h123
    · exact h99
    · exact h129
def b0:PLift (Impossible (0xa040002100008000000000000000000000,0x208228248200000000000000000000000)):=⟨k 9 6 10 0x119a6f0cdec5fa65b9650b6285b135ad312e530db786d366f33f553147cadce2be58107c0d826cb026b6660b4cc0a76282193⟩
def b1:PLift (Impossible (0x8060002180008000000000000000000000,0x2208228248200000000000000000000000)):=⟨k 9 5 8 0x860be259822162f13b5c166961c3b5426b⟩
def b2:PLift (Impossible (0x28040002180008000000000000000000000,0x2228228248200000000000000000000000)):=⟨k 9 6 12 0x353596f636699f1988cd1284f960ee4dc6cd41f1355983c5dac878b5896bf11b463064fe5eacd4eb0706b3481801f0cb244153563⟩
def b3:PLift (Impossible (0x8040002180008000000000000000000000,0x22228228248200000000000000000000000)):=⟨k 9 6 9 0xb4b882f0429805971e24ef26e6bc382e153c8e59d6da0943059b6e6934dd37a11ed5529b1735966d26ae26969dd413b4ad0d5387c4631705b33⟩
def b4:PLift (Impossible (0x200008040402100008000000000000000000000,0x22082282c8200000000000000000000000)):=⟨k 9 6 11 0x59a6118d43e328a48b3085da913332cdb78e1861eed239519375321d7b5b754988674ea1c3055b17a9a24a237652242cb2c584d4e6b⟩
def b5:PLift (Impossible (0x200008040003100008000000000000000000000,0x22086282c8200000000000000000000000)):=⟨k 9 4 5 0xd480031afccd488eb⟩
def b6:PLift (Impossible (0x200008140002100008000000000000000000000,0x22086292c8200000000000000000000000)):=⟨k 9 4 6 0x12afdcd27431a14eabb2309b14cc6221b73⟩
def b7:PLift (Impossible (0x200008040002100018000000000000000000000,0x23086292c8200000000000000000000000)):=⟨k 9 5 10 0x254828da66a942e894666153d4e4e6690cebf49b7b2fe0e2e1b4d628a6e78b1193⟩
def b8:PLift (Impossible (0x200008040002100008000000000000000000000,0x23086292c8210000000000000000000000)):=⟨k 9 7 14 0xf4c9053097bee4abe2652e7e9fad943984dfbcd9c4147a72b7792bb12162d994372aa6dceb9485269cf190a613963b331b0d6e70449d64395c0a4b5d85d16ed78b3c124d40e36cb31e22db6637b26d153466e9aceb91d68b5b9b9385a1cc8b⟩
def b9:PLift (Impossible (0x80000008040002100008000000000000000000000,0x2000022082282c8200000000000000000000000)):=⟨k 9 7 12 0x72f2b8c496943c532cc7224b4a63f391f2c0f86d93690a43c293f385ae18b8266ba972614e274e56c34eb81168f178c14b34cb8d82fb35617315f9da9b386a58902dd18d3134bcde242b59b2a5722626a7c2c6c3⟩
def b10:PLift (Impossible (0x20000000008040003100008000000000000000000000,0x802000022082282c8200000000000000000000000)):=⟨k 9 5 8 0x12b2b65af9a2ead4260a671643a55a6eb23eb⟩
def b11:PLift (Impossible (0x20000000008040002100008000000000000000000000,0x802000022082292c8200000000000000000000000)):=⟨k 9 7 12 0x469d3afdf836e7128d63b0d91cd02c176121d9caca9531e4b36aa98edd5b8c31d06638c8b34b9e6a090b0f2b051105e4028861b29165078477238d4b559a1ce130e40972354698da6186d6123701b646d314d763⟩
def b12:PLift (Impossible (0x8040002100008000008000000000000000,0x200802000022082282c8200000000000000000000000)):=⟨k 9 6 14 0x4a6d7ebc78b1c158e759506d9aec6db6a3f8ca4d0dd49436a2f8cb3159a8dc76ba1bece2fb50ca4c6361dad33c1321aa89146c54d6c04b⟩
def b13:PLift (Impossible (0x8040002100008000000020000000000000,0x200802000022082282c8200000008000000000000000)):=⟨k 9 6 10 0x3ac865aeb2311b15aa582b3549882643c523febc6bb6438d8e6618e64b1bac085b2312d5247f16146ed1823f8b0c30553fc581273975b1cd797b⟩
def b14:PLift (Impossible (0x8040002100008000000000000000000000,0x200802000022082282c8200000008020000000000000)):=⟨k 9 6 9 0x30d6064b563ba93246d35c6a3546b0d86c8ff304c8b3dafdcc83c70a590d16b0456ef2dd09f8c24625c8d75a61866491e3⟩
def b15:PLift (Impossible (0xa000000c0002100008000000000000000000000,0x8208228248200000000000000000000000)):=⟨k 9 6 13 0x2f6a330854b66a48ff0a4d4dc5cf0ca8858cd23d07e6b37ebc2709acd0e1534ac66eab57d34c9539ad66a6679925d9b54d0f3⟩
def b16:PLift (Impossible (0x2000000c0002100008000000000000000000000,0x800008208228248200000000000000000000000)):=⟨k 9 7 11 0x4cc5e993bd862afcd321b5eb8a7e3a6984c5a4536d2a8486fcd0baadaa583f0558f14497e66ce164f42d52843c0af8984db2e234c3d6592049a1bf3b4a90c508aeb6b12830c29aa5802907e603⟩
def b17:PLift (Impossible (0x20c0002100008000000000000000000000,0x200008208228248200000000000000000000000)):=⟨k 9 5 6 0x2a5eeb14a334c51892cd31500c216a93ae618b⟩
def b18:PLift (Impossible (0xc0002180008000000000000000000000,0x20000a208228248200000000000000000000000)):=⟨k 9 5 7 0x165bcd41705aa4335bd6999a81f2ee403155380c3⟩
def b19:PLift (Impossible (0xc0003100008000000000000000000000,0x20000a2082282c8200000000000000000000000)):=⟨k 9 5 8 0x1662b8887bad0c1c4a38684532d61b160f1f7580⟩
def b20:PLift (Impossible (0x400c0002100008000000000000000000000,0x20000a2082292c8200000000000000000000000)):=⟨k 9 7 11 0x1a626cd46478d5b174343686dae674a1ed0e69949b88b4ba31bd7cb37d0d1e31ed5bd2b36da44c039dad8a76a14d256df83d9a6a4a62ea9c4d62b9b0c00c51cce9b0e52b5e99751375ba530e17e703⟩
def b21:PLift (Impossible (0xc0002100008000000000000000000000,0x20004a2082292c8200000000000000000000000)):=⟨k 9 6 9 0x394031c06a711bb2a16f798e52c7aa60351bc250b81ee414ef42c29d519b172a13962ba294c971cd4b⟩
def b22:PLift (Impossible (0x200040802100008000000000000000000000,0x8288228248200000000000000000000000)):=⟨k 9 7 13 0xc51e151193dd80a5d988d9074f4cdaa584df18960ee1f16049ea78c054c48e69bacf1d6d73dcdb310cc8638c5c289928e74371058a85216560b279eee12b4542bbc8df26a318b75b611bc92118d128dfd88495e2512430a50dab⟩
def b23:PLift (Impossible (0x8000040803100008000000000000000000000,0x208288228248200000000000000000000000)):=⟨k 9 5 9 0x8d5294b505291710b2a3245a8b5ce1327ad16c8c26e38b⟩
def b24:PLift (Impossible (0x8000040802100008000000000000000000000,0x208288229248200000000000000000000000)):=⟨k 9 7 12 0x256560b4bed6dd394ab8a18ac172a17b1352c66f176241356f086649c2e250ed6dada4de0f160914a4c46dd48d12c7a30290a41d643cce032e858dd169161370b15af4d4c5ae5932cdc05763⟩
def b25:PLift (Impossible (0x200000040802100008000000000000000000000,0x8208288228248200000000000000000000000)):=⟨k 9 6 9 0xe582ee30edb70f6b8721dd19345b8bb345a4584d71b1cf0b61f253387e318aebb506fb932633218091baab30f62f5c67b9c4e25d9e3341a45c2c5db37143⟩
def b26:PLift (Impossible (0x2000040802100008000000000000000000000,0x208208288228248200000000000000000000000)):=⟨k 9 6 11 0xc7f3f9a183be678a5398c7ed285931489f5be3439a6499ce13065992479925c6c4ff295e3cb3911ce7077ccc528c1488e698a4975a682471d6b0dc31341a3c70959d3⟩
def b27:PLift (Impossible (0x80040802100008000000000000000000000,0x20a208288228248200000000000000000000000)):=⟨k 9 5 8 0x6d2b0c18a5a6084ef3bdcf5c25c1505036f2a14566421d53⟩
def b28:PLift (Impossible (0x40802100008000000000000000000000,0x20a288288228248200000000000000000000000)):=⟨k 9 6 12 0x191b54c1c2e74703d624e5c6530184782e890c0c47ac495cd16b125044a599a55538ad32134291963c7c70d773a45e43a1beddb6b51e90ba1a202b626c3⟩
def b29:PLift (Impossible (0x8000060002100008000000000000000000000,0x8288a28248200000000000000000000000)):=⟨k 9 7 12 0x21b4f670416a5dadb5b23b592866014ad6d26c190c93c403c7aaa5808b56dd5005878147ab4030a084c18cc5691d848426062ec6d36f8fb5a9d8669a9c110c948ed64fd4fd703d384ab9a51c67a8d44e4b1c0862ed5b84cc0b⟩
def b30:PLift (Impossible (0x200000000080060002100008000000000000000000000,0x8008288a28248200000000000000000000000)):=⟨k 9 6 12 0x42f320689269e5437c848b124acd3ca21a972a12338352b1a8d600c122978d06bb7e52af849ac09aa40b⟩
def b31:PLift (Impossible (0x80060002100008000000000000000000000,0x200000008008288a28248200000000000000000000000)):=⟨k 9 6 9 0x69564de695609334b0e1223d74b55a4849092384814560ab394cb3c9092cc6ab1b98c12e16a1319ac1999d3⟩
def b32:PLift (Impossible (0x80000060002100008000000000000000000000,0x8088288a28248200000000000000000000000)):=⟨k 9 5 7 0x1a6b40a46e358789661d371bc9460570495c66b35084ce0b⟩
def b33:PLift (Impossible (0x60002100008000000000000000000000,0x88088288a28248200000000000000000000000)):=⟨k 9 7 13 0x1ca5795466835431e29999d714a1315603089a972648d5655208862b586043b4a7b5cde876a31392cd14472339b2776354d34d64fd070cb6d342b221105c0d4e4b72a08aa783753a551c011e70416ccd8b⟩
def b34:PLift (Impossible (0x80041002180008000000000000000000000,0x82a8a28248200000000000000000000000)):=⟨k 9 4 5 0x2a9f74ae59ad333523⟩
def b35:PLift (Impossible (0x80041002100008200000000000000000000,0x82a8a282c8200000000000000000000000)):=⟨k 9 5 10 0xb108fb1e1a886c84ac094691ca8f335c881f2d0a9063⟩
def b36:PLift (Impossible (0x80041002100008000000000000000000000,0x82a8a282c8200200000000000000000000)):=⟨k 9 7 11 0xeaeb94cc6dd566c194b258cd14ab9e479ed0854ed31d59ea0ceb9a8d6640c3f719127e4e9237a09a25e064bbd1b2789af5ab00a3399919095f1815538cce449b32076cc36f11ef901361e3cca6bf1d88c81663⟩
def b37:PLift (Impossible (0x80040402100008000000000000000000000,0x82a9a28248200000000000000000000000)):=⟨k 9 5 6 0x9a8c85a68b8187999017a1097899ac3eeb⟩
def b38:PLift (Impossible (0x80040102100008000000000000000000000,0x82a9e28248200000000000000000000000)):=⟨k 9 6 10 0xf54223c193eebb307a3315a8593371a1c200f7307d9924088cd72410b8183826f839264f0047025533542100633186082d8b35b090c2b⟩
def b39:PLift (Impossible (0x80040012100008000000000000000000000,0x82a9f28248200000000000000000000000)):=⟨k 9 7 12 0x548a6e9ca89fbb4871cb7d14043ce544f958ac8b8415a7198ca1625b322a066b64e4348929a88ea404aa64962e04029a6a81ee4d8f4d4dccd653599c16c5a2c9014611e6525b5166a16297da45826179b514829933⟩
def b40:PLift (Impossible (0x8080040002100008000000000000000000000,0x82a9f38248200000000000000000000000)):=⟨k 9 4 6 0x336489214e1926a97ae27eb23⟩
def b41:PLift (Impossible (0x80040002100008000000000000000000000,0x80082a9f38248200000000000000000000000)):=⟨k 9 7 11 0x112140a29b25e18b14813c48e728594df50a66c14977925242dc9cab1066c73f00419a74e55884f24c976b54915e082e123de8a4942b66b6a81a33b4ed2654973f00354bd26e5ea2d389d4692c87eb8583d549873⟩
def b42:PLift (Impossible (0x2040002900008000000000000000000000,0x882a8a28248200000000000000000000000)):=⟨k 9 6 9 0xea05e6b9487f933dd5a88b3ad94a844925325b5359bf47c6eec79b335ac7c658f31f2c0c07f963e0f31010b⟩
def b43:PLift (Impossible (0x2040002180008000000000000000000000,0x882a8a28a48200000000000000000000000)):=⟨k 9 5 8 0x2cedb2e69b698b8cb1e6cfd58f019a794c6a3⟩
def b44:PLift (Impossible (0x8002040002100008000000000000000000000,0x882a8a28ac8200000000000000000000000)):=⟨k 9 7 10 0x3aaa669800ee74b515891992d86d3556692b8afd9baad09985fd58e2453ed63b659c042d32852c26f8b6de23134242d1689867100b065c930e469955826d4b936f248505c829ad344456849261d2d2a9ad8b⟩
def b45:PLift (Impossible (0x2040002100008000000000000000000000,0x80882a8a28ac8200000000000000000000000)):=⟨k 9 5 10 0x1cb1d89954401cc04add669aa16b5f844a4a66d9ab6705c062d0b⟩
def b46:PLift (Impossible (0x44002180008000000000000000000000,0x8a2a8a28248200000000000000000000000)):=⟨k 9 4 7 0x3177214c5b5dab2d3125c8fd44949e0⟩
def b47:PLift (Impossible (0x40002180008000000000000000000000,0x8a2aca28248200000000000000000000000)):=⟨k 9 6 11 0x1334cb9578e4cd369e27aa4de698b367698014d1313607759add18fbcecd40c07ca61981583cae4e4f15b75e26c0d66b16030ae1b8dba90c9a2661658980cc6b173e38d3185763⟩
def b48:PLift (Impossible (0x40002900008000000000000000000000,0x8a2a8a282c8200000000000000000000000)):=⟨k 9 6 10 0x1ea07c0634060e19ac264f4222c28eb23f2dd1df05a2d4350af178be54632d51809ae1428bb9510bb1c2a1e150a8c4b⟩
def b49:PLift (Impossible (0x8000040402100008000000000000000000000,0x8a2a8a28ac8200000000000000000000000)):=⟨k 9 5 7 0x4add00c52a598ac4d79cab154d6a4661545e2d93a309466d462ccb⟩
def b50:PLift (Impossible (0x8000040002100008000000000000000000000,0x8a2a8e28ac8200000000000000000000000)):=⟨k 9 6 13 0x698600f5323af9653c5d888b82ed6dad91c3152c4329291a24e180fb304010c626ade22f38536516648b259d643b5bd983e56e989903af8296634d4eb5200e21c9d197e3⟩
def b51:PLift (Impossible (0x40002100008000000000000000000000,0x808a2a8a28ac8200000000000000000000000)):=⟨k 9 6 10 0x18980c414c5f16abd93c5cae08a693143adb4cd10d88758a6c713518c4950c909784a51821475d8dad0b⟩
def b52:PLift (Impossible (0x1010002500008000000000000000000000,0x248228248200000000000000000000000)):=⟨k 9 5 9 0x257d48f339f386085da6dc0212ed2292fd509998167356f2005d5a0⟩
def b53:PLift (Impossible (0x1004002500008000000000000000000000,0x258228248200000000000000000000000)):=⟨k 9 6 9 0x5939a1c54aa60b22fd54ba18291f04a4c3c4c688a1e2c380259a548031918cd0e08a1ad6e35566b8566f2abcd0b64df146e34064992f9492c0b⟩
def b54:PLift (Impossible (0x1000102500008000000000000000000000,0x25c228248200000000000000000000000)):=⟨k 9 5 7 0x19354d50af12be490e92048983d6bab22c954b⟩
def b55:PLift (Impossible (0x1001002500008000000000000000000000,0x25c328248200000000000000000000000)):=⟨k 9 6 9 0x3abaa56d42b14c9cef498cec321c65568789861a05ae54e987c649c282eb7da674115dcd9230c0b99b57c214fad78c9c04219c5c65865ebc3cc071a022c4b⟩
def b56:PLift (Impossible (0x1000002500008000000000000000000000,0x25d328248200000000000000000000000)):=⟨k 9 6 10 0xea07baa564056f56636ea56b83e621269f28633608e8058adeae328334a0b9b69a8905b0c4b⟩
def b57:PLift (Impossible (0x1004002100088000000000000000000000,0x248228648200000000000000000000000)):=⟨k 9 6 10 0x3ed0aec9367c4aaeb9590d1355c5034497cc0b45ac009a27c68b5186acded3459b352d76f10504b⟩
def b58:PLift (Impossible (0x1004102100008000000000000000000000,0x248228648280000000000000000000000)):=⟨k 9 5 7 0x16986e6b68f6600d487966f44a5e6632078d700ccf8b⟩
def b59:PLift (Impossible (0x1004002120008000000000000000000000,0x248328648280000000000000000000000)):=⟨k 9 6 12 0x6aa96ac57da86490052327eb23d4c9a101667dc80028bcf325ee44ba19e7d6864931bf3⟩
def b60:PLift (Impossible (0x1004002100008200000000000000000000,0x248328668280000000000000000000000)):=⟨k 9 6 10 0x16514a4a01152631a017ea85ccecc326b34499914e36680a06a4a180daa524da85d7825c5bf3⟩
def b61:PLift (Impossible (0x1004002100008000000000000000000000,0x248328668280200000000000000000000)):=⟨k 9 7 11 0x2369e640d2ab9552cd342401497eb0cd869d7ea07b30068961b15a264b851aefca2d992b63bcad93cdb7940a1139352613598035ebd644330e04d02e86797bc698aa324f0a1d3f32c8d754bf35a76ac3509c5331498f3⟩
def b62:PLift (Impossible (0x1100006100008000000000000000000000,0x24c228648200000000000000000000000)):=⟨k 9 4 6 0xc9e3ea8944e64f1ea6e76a5792b0118d3⟩
def b63:PLift (Impossible (0x1000006180008000000000000000000000,0x34c228648200000000000000000000000)):=⟨k 9 4 6 0x69a23161f562a395ca0e2904193⟩
def b64:PLift (Impossible (0x1000006100008800000000000000000000,0x34c2286c8200000000000000000000000)):=⟨k 9 4 6 0x34d70a7053ac46c064b8df986d72291c0d3⟩
def b65:PLift (Impossible (0x1000006100008040000000000000000000,0x34c2286c8200800000000000000000000)):=⟨k 9 5 12 0xb2e0cbbf57c5a1b082937eff97127d50d3f5702b48293326a186c05a290eb⟩
def b66:PLift (Impossible (0x1000006100008000000000000000000000,0x34c2286c8200840000000000000000000)):=⟨k 9 7 13 0x2e6a11685b4abc5526e2000d6e7578a273064e169a9b04675c23b44e75a8d13f48b468fcc1fa541938b45a34112c800355320d149967a9b9c910d868d186d01a190799a9b149f646b956e1ab⟩
def b67:PLift (Impossible (0x1400002100408000000000000000000000,0x24c22c648200000000000000000000000)):=⟨k 9 5 6 0xa972a2cad12869ba882a519e716bd7c19e50679667c3⟩
def b68:PLift (Impossible (0x1400002100008400000000000000000000,0x24c22c648600000000000000000000000)):=⟨k 9 6 12 0x3e628b474e5394b0dbe1d45744e980bce33c741c94738c8d75e0e68b92ce64a041b546991a6740a64da6bf3c1b4d5a493⟩
def b69:PLift (Impossible (0x1400002100008004000000000000000000,0x24c22c648600400000000000000000000)):=⟨k 9 7 13 0xe970ea2364a531240d1238a2dc6b8d8e6e3781b6dd38394d7671b9cc5472232a01bc371835ade9ba658e0425288483955219b30e6d9e9a6d517cc0b7dac346945b31ab01a9592f1c369d7e3⟩
def b70:PLift (Impossible (0x1400002100008000000000000000000000,0x24c22c648600404000000000000000000)):=⟨k 9 6 10 0x1aacc9274af3c566f246db29ae45e49265c8d474af32ede2b3741246db8e78cb148437c3570f29b0d3a4c8d3e124da6c02af4a85a783⟩
def b71:PLift (Impossible (0x1001002100408000000000000000000000,0x64c22c648200000000000000000000000)):=⟨k 9 6 11 0x73692600b1a191f86941c6411e65b6184c727038dae4be3edfacab85c3a0e192b813f280823⟩
def b72:PLift (Impossible (0x1000002100408000000000000000000000,0x64d22c648200000000000000000000000)):=⟨k 9 7 14 0x792bd4821c3248a10af146724c36c0bad083680d52789819520cb2b3549c96fdd55b8a5ca841933ca090b35fbb081c65f864718a495f9b3184d190ab7513cc8231a6e36488176e0fb3158107566b87327c3⟩
def b73:PLift (Impossible (0x5000002100008000000000000000000000,0x64c22c648600000000000000000000000)):=⟨k 9 6 11 0x7a9df88d34cf0c56488e044ac44b51965564faa51964eb0596fd47501b9f022d557395e656857b8319f2e6b1c4677b4da0648e0a90d694649e19b3⟩
def b74:PLift (Impossible (0x40001000002100048000000000000000000000,0x464c22c648600000000000000000000000)):=⟨k 9 5 8 0xf257a90437094c4542d5ad6875c3e76a4a04cb722df9f0⟩
def b75:PLift (Impossible (0x1000002100048000000000000000000000,0x4000464c22c648600000000000000000000000)):=⟨k 9 7 12 0x349df2a60cba2d5ac7324c3bae19cfd552cc7eea4db91ce52c3549cb38116c364f661b671afdf8288e729e045ad33cae56bba5a086e42d439d63435a045782cb3110b4923fb71993a4bd0aa520b1199508b486e37e783⟩
def b76:PLift (Impossible (0x1000002100008000000000000000000000,0x464c22c648640000000000000000000000)):=⟨k 9 7 13 0x9b616fae56e4e52c3479ad361aa4c56997512cd86991c7c1d264cce2258d30db25ceb8564c93518e4c9259e5015e8b5c68b44789971a789d7d943cc88029192ddc40d460508df9a6d410a040a326d425ebf181575d25288e44a3e1e0eab⟩
def b77:PLift (Impossible (0xa001002100008000000000000000000000,0x1248228248200000000000000000000000)):=⟨k 9 6 10 0x5a636d9a23e33d798a67170ce33c7daa6fd44375b1799e980345acb04da691e0471f2b4d326d356bba9ac495b56f91e0e13163⟩
def b78:PLift (Impossible (0x8001002180008000000000000000000000,0x3248228248200000000000000000000000)):=⟨k 9 6 9 0xe6b30c8598266bb9223e77b7092cdc70b816be2b5c5626259c8e36d5ee421b5791429735a6934397503b5e1cb26b⟩
def b79:PLift (Impossible (0x2808001002100008000000000000000000000,0x32482282c8200000000000000000000000)):=⟨k 9 5 7 0x3b716ad70e31339aca1ceb9e659986df1b97a623⟩
def b80:PLift (Impossible (0x828001002100008000000000000000000000,0x20032482282c8200000000000000000000000)):=⟨k 9 6 12 0x878928cc84399f106853b138c5ed4aab9b315901f986db3c57b532e2f65a8b080609d6cba44a3160c461b6ce63⟩
def b81:PLift (Impossible (0x808001002100008000000000000000000000,0x20232482282c8200000000000000000000000)):=⟨k 9 6 8 0x10ab04a10a3d379b645640b19661b9885f99f08b74c021b60e6916e3827a9e2e491f85a8d4272c0505826b4dc6c0e6b⟩
def b82:PLift (Impossible (0x8001402100008000000000000000000000,0x8032482282c8200000000000000000000000)):=⟨k 9 6 11 0x196ab368c31c49345910618e64c1dc8d34b0e4389ab27d90e4df190db759a4c78a4dda96dc46c362659564de69326b98cb17c4e9ad351b03e5a45b5b0f2b⟩
def b83:PLift (Impossible (0x8001003100008000000000000000000000,0x8032486282c8200000000000000000000000)):=⟨k 9 4 5 0xd75245c355c660fc38b94972ab88cb⟩
def b84:PLift (Impossible (0x8101002100008000000000000000000000,0x8032486292c8200000000000000000000000)):=⟨k 9 6 9 0x9513bf038a360489a60c4f73844c5a59399b5464444c54b121b8539a70bc414b50a19049c2f14d60930030f2b⟩
def b85:PLift (Impossible (0x8001002100008040000000000000000000,0x8033486292c8200000000000000000000000)):=⟨k 9 6 10 0x32c702bdaaa70b8669370fa6f54b4c15f87cc1faeed905cdc6bf29bb6d8add699d878582c57c1c305abe99445a6aa24900bec61ed643⟩
def b86:PLift (Impossible (0x8001002100008000000000000000000000,0x8033486292c8200040000000000000000000)):=⟨k 9 6 12 0x89aaca130296b4ddfbb31586494ed457045499049b2f05a4d6a37792c2da630be0b405defb5b0f2b⟩
def b87:PLift (Impossible (0x202001002100008000000000000000000000,0x9248228248200000000000000000000000)):=⟨k 9 6 10 0x186ae408c36473cc55698a58ecd26bf74a1e3de0b2cdc7497e31224804daae95e9953d6d584d09af582cb3127e9a498c5343a5a6eb931e062e6b⟩
def b88:PLift (Impossible (0x200081002100008000000000000000000000,0xb248228248200000000000000000000000)):=⟨k 9 7 13 0x2252f1a1574da15ee4856d46097e169068d11895a6409cf361b6a95ca788a879b0d42dab54cb0088b05ee72d6eceb6b10688c45e24ad873b478d4f94aed42897c2cb38a6195893b523c97d0f532f6699ee70942d328ce6b⟩
def b89:PLift (Impossible (0x200101002100008000000000000000000000,0xb2c8228248200000000000000000000000)):=⟨k 9 5 9 0xd2cdcb6ed2d699662ad8bfa6f7029ebcaf73630073114395c3e881bc57562ac8c1bf3⟩
def b90:PLift (Impossible (0x200011002100008000000000000000000000,0xb3c8228248200000000000000000000000)):=⟨k 9 5 12 0x5cd23805a72a12984cc2960cf4911a248f75b1d53094a32d6986023bf3⟩
def b91:PLift (Impossible (0x200001002100008000000000000000000000,0xb3d8228248200000000000000000000000)):=⟨k 9 6 10 0x26d5adae5c1b8d426daf446553de95b8d1398b3e0618cd11eb0df8820876a65e371b9788b1d0c99ce485871bc94ac69a6de488ca21c52c7871b95cb1c3a18d1439885ad8603⟩
def b92:PLift (Impossible (0x8020001003100008000000000000000000000,0x209248228248200000000000000000000000)):=⟨k 9 4 5 0x74af7424552ad2a8e8cb⟩
def b93:PLift (Impossible (0x8020001402100008000000000000000000000,0x209248229248200000000000000000000000)):=⟨k 9 5 9 0xc65997ef2a9695a06dc678a9ca2cac88c4ed2b4c66f08865a2dcbc4eccf14f827c2962f3⟩
def b94:PLift (Impossible (0x8022001002100008000000000000000000000,0x209248629248200000000000000000000000)):=⟨k 9 5 9 0xf596e23688eeb739890c19badce00db682509dac77a62136b26724⟩
def b95:PLift (Impossible (0x8020001002100008000000000000000000000,0x20b248629248200000000000000000000000)):=⟨k 9 6 9 0x2e7801c19b9923ed06645da42889d2276b6ae52459a401ed0a3134599c56564385e2b5019a49986d23c986475a5769e219a946581c3695083ad6b⟩
def b96:PLift (Impossible (0x8000020001002100088000000000000000000000,0x8209248228248200000000000000000000000)):=⟨k 9 5 8 0x766b1650168be3b03368664c3f69a8814b5896cc⟩
def b97:PLift (Impossible (0x8000020001002100008000000000000000000000,0x8209248228248280000000000000000000000)):=⟨k 9 7 11 0x113466954b18b3cb111913759c207b17b351867f1257d5c35dfc013299704ad17839028c4df9a2143340929eb1a681ef4c586de12c4acf2c4d6b09a079f1142962d3744a532743a51219ab5b33⟩
def b98:PLift (Impossible (0x200000000020001002100008000000000000000000000,0x8008209248228248200000000000000000000000)):=⟨k 9 7 11 0xd2849226d226b9e1852cda0e69985f38589763c5d66945c2e034d95084413ec50cf9ba768c4ae3d7544ddad769550c0b3c9e6bbd0910962784d7207bd6fccd335c4f15dab1ca7c713686d01623⟩
def b99:PLift (Impossible (0x20001002100008000000000200000000000,0x200008008209248228248200000000000000000000000)):=⟨k 9 5 11 0xae656b660a8a56bcc9739670666644998f5e57b93201630839ae56f7e72a5474400b⟩
def b100:PLift (Impossible (0x20001002100008000000200000000000000,0x200008008209248228248200000000000200000000000)):=⟨k 9 6 10 0x74f5501a330561a2f62d67cd2695fc259841cd16adfe1f9a2f9ec09331c6e562354ae6461c9884dd6adf24d880b⟩
def b101:PLift (Impossible (0x200000000000020001002100008000000000000000000000,0x200008008209248228248200000000200200000000000)):=⟨k 9 6 10 0xe9c29234d22709029c815c6eff1965b654e96b55b5475e3d9a55e69a80b4272a74b7814966b5457cb309069f1182312f15bfa8e68d37e5174aca25b33⟩
def b102:PLift (Impossible (0x20001002100008000000000000000000000,0x200200008008209248228248200000000200200000000000)):=⟨k 9 7 13 0x2a7dd326cf08a14b08be30e68b72ba8da6d9af3c46524f988c14246191f9f28d24016e356952cce12c4dacc7af2b69b841ccf88afccd341f8cc41a7c5ac4609124f0a93405b8d32e8434b4e021244db95bd72b4c81ce927ce26b336fa0b42345afcd16c85da34c0bf2793b⟩
def b103:PLift (Impossible (0x88002001002100008000000000000000000000,0x229248228248200000000000000000000000)):=⟨k 9 3 4 0x1b22d32493993⟩
def b104:PLift (Impossible (0x8002001002100088000000000000000000000,0x80229248228248200000000000000000000000)):=⟨k 9 3 5 0x3965920e6b8da6893⟩
def b105:PLift (Impossible (0x8002001002100008000000000000000000000,0x80229248228248280000000000000000000000)):=⟨k 9 6 10 0x23317ad61e55cb378938785e3349c2c06cd70e3255d73a5a97e8d629ae969f2696b39b6b8495c566b8704997d58426892acc9b8c76997e58268b5c62445b35ea689c250cbf293391cb3⟩
def b106:PLift (Impossible (0x8000000002001002100008000000000000000000000,0x8229248228248200000000000000000000000)):=⟨k 9 7 12 0xa5002a24d54af3a34dc22a91cd1af02a702009d24c915438c9339786e98ac69e2aa54de98b8aadf9e0e926b6a9bb7c6592335b5441c62a24d965935833e501a2cf94e9e1c8843ab⟩
def b107:PLift (Impossible (0x8000002001002100008000000000000000000000,0x8000008229248228248200000000000000000000000)):=⟨k 9 6 10 0x112f795265ef1e617b51358868d42a34aa6ecd738455d56e131e26589eb964d6ab732735287934f5e0f6a463b5298916d0c4093⟩
def b108:PLift (Impossible (0x200000000002001002100008000000000000000000000,0x8008008229248228248200000000000000000000000)):=⟨k 9 6 11 0x4c887ce0850bc8d89aac84cbd2a8a9eb8a1a60489b99da65b71a674a44cd6a137ae2a86f920f515d5fa4268976a702c90c4f46c549286236b⟩
def b109:PLift (Impossible (0x2001002100008000000000000000000000,0x208008008229248228248200000000000000000000000)):=⟨k 9 6 10 0x61ac5d56c6508098362f339fd023d787862bc9019d0d73340490e90678d335ae32244dafc5a7ae46d301a0dde1a3d7d5c25c0aa1e644a127236b⟩
def b110:PLift (Impossible (0x800081002100008000000000000000000000,0x22b248228248200000000000000000000000)):=⟨k 9 6 8 0x34d70c22d77310cb733c344655cdd9c13ccef08435ca02cd72646b679ae4c9ab31bd6335a698e6b⟩
def b111:PLift (Impossible (0x40081002100008000000000000000000000,0xa2b248228248200000000000000000000000)):=⟨k 9 6 9 0x113940aac9660b415985fa985616dc38915629bac2de6d7281856196f5ee4cecb6a9746159a2bd6b4e46f289331a60e82c7af6b⟩
def b112:PLift (Impossible (0x81002100008000000000000000000000,0xa6b248228248200000000000000000000000)):=⟨k 9 6 9 0x32d35af78b319a64dac669d719a2ce2b8cc5009e0c6290232ad00644d7264b465422d04b0da5404e132f1d0c3686d4ae2ba4d2261e69c1ad04bb5027e2eb⟩
def b113:PLift (Impossible (0x800021002100008000000000000000000000,0x22b2c8228248200000000000000000000000)):=⟨k 9 5 11 0xaed2acd61f12ae187a60308708975cfb340e998⟩
def b114:PLift (Impossible (0x40021002100008000000000000000000000,0xa2b2c8228248200000000000000000000000)):=⟨k 9 6 9 0x62cc54c87e6748496dc055c3c301b20474321ae749b5cc4466b6c8e5980d8af0cc1c3f512ee9f5a8db0d8a78cb089e0e948a69e329ab89bd663⟩
def b115:PLift (Impossible (0x21002100008000000000000000000000,0xa6b2c8228248200000000000000000000000)):=⟨k 9 6 10 0xdce0846698ce8d5e204fc2ae1ec76b8d8da69ad16fb5e0c4ba5f0043ef5b76fcac4632c45f198c99c26cf0240434e32c31d8eeb⟩
def b116:PLift (Impossible (0x84001002100008000000000000000000000,0x22b2e8228248200000000000000000000000)):=⟨k 9 6 11 0xdbc0a9322ddefd268a499786c85eef24d43638cf9e65ce24da16e9b5ce695a525098b37af2ba5bae722dc478ed3d0cd9004ed5c17041978e56c663⟩
def b117:PLift (Impossible (0x80401002100008000000000000000000000,0x22f2e8228248200000000000000000000000)):=⟨k 9 5 12 0x4cd74882aca3a7eb366160e7324d978716c3569295335204b32d14c2d71163⟩
def b118:PLift (Impossible (0x80001002100008000000000000000000000,0x22f6e8228248200000000000000000000000)):=⟨k 9 7 11 0x86bdfb4b4dcbd77610f72047a6d0d2f4acc89c8a50a21361a1b50bc568a140da44c862d426f5e66475ced6c39d094ab4ce6d9cab8512f226ad66b2f8c917194adc785a65aa68cb167197bc3688919d3⟩
def b119:PLift (Impossible (0x1002100008000000000000000000000,0x2ab2e8228248200000000000000000000000)):=⟨k 9 6 11 0x624dc3693081f70e38d11dd0961b4ceb52116fba645bb6d826fb5eb3191e17ae94a97a56356b5b2e716897c8c06035c3d665148bf83a62c91c2748a162b242d625bf3⟩
def b120:PLift (Impossible (0x4003100048000000000000000000000,0x1249228248200000000000000000000000)):=⟨k 9 5 9 0x1aa32e8436ab3a0dbc200801ca7d355a13c49f1c1cd11e0dd2228b⟩
def b121:PLift (Impossible (0x4003100008000000000000000000000,0x1249228248240000000000000000000000)):=⟨k 9 7 15 0x59aa04cd4b0faa54e98e4c96fc1c0f288eb7c11857c9d208a3bf3a919c2fd0f31284bef0abcc48b9f042da6c519c1586c912c143ea0182d0dae069e145c52a99d76977e0c320aa4cd09993⟩
def b122:PLift (Impossible (0x400403100008000000000000000000000,0x124d228248200000000000000000000000)):=⟨k 9 5 6 0x3c8d173c179829971a516b9122b0c1658683⟩
def b123:PLift (Impossible (0x20403100008000000000000000000000,0x164d228248200000000000000000000000)):=⟨k 9 6 8 0x1d9abfe854c5d5f3153169aadda6e909af361ab5b569ba31d17694db75d26810d8691369aedc12e36a31996095fc14883⟩
def b124:PLift (Impossible (0x403100008000000000000000000000,0x166d228248200000000000000000000000)):=⟨k 9 6 9 0x1158e0afc2616586833bc06fe4f9340ac31a61b61416ab7c95a77cdd4c557f4d4c1726ba4c684f937dc8b060a8342c0b⟩
def b125:PLift (Impossible (0x10003100008000000000000000000000,0x124d628248200000000000000000000000)):=⟨k 9 6 12 0x99ad43e1cd2a67365994da21197761266537194d2e157ef9f91a19118435a1edf4a536a36665bed325a22b83664583f5a248eb461ab436ed4c1d561b6183e71686cff39c96405a7d603⟩
def b126:PLift (Impossible (0x803100008000000000000000000000,0x125d628248200000000000000000000000)):=⟨k 9 6 11 0x84b26dc13097640a21b3a66c087abc4a5c46f1e09e230c0cb21993b55261c13c5897da6cccb21f5609239655bf57161b6011195560c4b⟩
def b127:PLift (Impossible (0x103100008000000000000000000000,0x125de28248200000000000000000000000)):=⟨k 9 6 9 0x129962d57874493344c9731a6c3221993c5462f7a28ca0c97eb0482507336aa8b3660a436ab060b340ac341f1603⟩
def b128:PLift (Impossible (0x3100008000000000000000000000,0x125df28248200000000000000000000000)):=⟨k 9 6 11 0x1267648eb406f80f165c32c881e3feb2560953555897995211d15484ccc994d2bc4385cc0552e2d3e2d1695e3c71f5e301d569d5603⟩
def b129:PLift (Impossible (0x200000002101008000000000000000000000,0x1249229248200000000000000000000000)):=⟨k 9 6 11 0xf4814243158e04de8ea67af1ab87abe1a6d058a2d3560bf40a65b1c09e2059d78896c94064c7750ee25e260eb251a017632563d9faa940bc4da8568425bf3⟩
def b130:PLift (Impossible (0x8000402101008000000000000000000000,0x201249229248200000000000000000000000)):=⟨k 9 7 11 0xf2835f9c6d0a3e63b586e030c5fd30563df93cd46987eeb5233c94d7e7ca8c1e7891e1931260987ef6a6447aa326e329b978700a6b8db844344f8a7cc878a7ddf88cd126612ed2670d69b463c5c20e6c3⟩
def b131:PLift (Impossible (0x8000002101008000000000000000000000,0x201249629248200000000000000000000000)):=⟨k 9 6 13 0x46857e21a70262edc08926675f55a42864d769dfc00b45a15c98f4dd5966b45e27e76a15cc98202484c323ac4bc563b4deacc99b514d8c37075813⟩
def b132:PLift (Impossible (0x402101008000000000000000000000,0x209249229248200000000000000000000000)):=⟨k 9 6 10 0x136b0d62d6866d375650c556b065b689452b4cb7ce0cc60a65d691586759311699e4506dbc16b7db2b579f24cb6180c163380c301a601080b⟩
def b133:PLift (Impossible (0x102101008000000000000000000000,0x209249629248200000000000000000000000)):=⟨k 9 4 7 0x22d87f3740219603449d64c⟩
def b134:PLift (Impossible (0x10002101008000000000000000000000,0x209249729248200000000000000000000000)):=⟨k 9 6 9 0x4361976931a80a068f10f0acaeab648061a15a330bc4df77dabcf2baa55924e669f1af02133f4ad30c19b345a6dc688c6bd12e009df0cb⟩
def b135:PLift (Impossible (0x2101008000000000000000000000,0x209259729248200000000000000000000000)):=⟨k 9 6 10 0x5b4f81ccac56b49af788a196d872b31a2d71b145b5877403c51439fa6eb12c69da81c46d1ebc35a3d780311a64c29e5fe900a40aef4fd225bf3⟩
def b136:PLift (Impossible (0x802100008000000000000000000000,0x1249229249200000000000000000000000)):=⟨k 9 6 9 0x3a6596b800e7441e9ba56876b71ce433bc8b522cc1769b020b90599e6595294a508b7a38c0b⟩
def b137:PLift (Impossible (0x20002100008000000000000000000000,0x1249a29249200000000000000000000000)):=⟨k 9 5 9 0x279da73cb041d7891cf324d54f82029a9311aec70dcc9315d4940088fc3⟩
def b138:PLift (Impossible (0x2100008000000000000000000000,0x1269a29249200000000000000000000000)):=⟨k 9 7 12 0x6291cf2f4c68a969a4ce56e57266061ee6d2437a6ab2dc166b6489e0ec3026237965bc1673609d2646735c6b37149bf0d86a59cd70a485a7366a4993386eb9585916bb4801675b4dc2021a12632b5c0be1b73ab⟩
def b139:PLift (Impossible (0x2001800120008000000000000000000000,0x20822a248200000000000000000000000)):=⟨k 9 6 10 0x1eb44e049ab84f168a404de024f15c6c4e564fa221a4424d8b5501a365853212e74d29a25f6fd66423⟩
def b140:PLift (Impossible (0x3000800120008000000000000000000000,0x20922a248200000000000000000000000)):=⟨k 9 6 10 0x1542fa2c5126cb4ea4b24fa449d161391b64ecd582c9357991109359b47b8d8b2484d126636a82b6da7525d0c92e74512649aa82d29f2d8088f7b3e0b1da02af32766093212623⟩
def b141:PLift (Impossible (0x2000840120008000000000000000000000,0x120922a248200000000000000000000000)):=⟨k 9 7 11 0x12c1212c31f11285e0929caca857646c042f367d6948e603432ecdc8b9d1210994dc3b708644e8691ff2e4861f20b5cc84180d96c1129d20b068bd7127c301bca47425771da74d0056e3⟩
def b142:PLift (Impossible (0x2000800120008000000000000000000000,0x120926a248200000000000000000000000)):=⟨k 9 6 8 0x12a17e2bb0474b4dc19d500069920cab5da8b83049910df2d5d769102b1532685632553d0f067e3⟩
def b143:PLift (Impossible (0x200000000800122008000000000000000000000,0x220822a248200000000000000000000000)):=⟨k 9 5 8 0x4a2901a5a36712fca97c9212707060d0c8b1ac5209926e038322dcb⟩
def b144:PLift (Impossible (0x200000000800120088000000000000000000000,0x220822a24a200000000000000000000000)):=⟨k 9 5 9 0x113fc4a11002237bd305ab343835a9659a23b03264d2ec74be3⟩
def b145:PLift (Impossible (0x200000000800120008000000000000000000000,0x220822a24a280000000000000000000000)):=⟨k 9 6 9 0xb1ac48b13d0d9c3ca68dea5d0d95b367a964b64ba53a52c25668c969f0aa78d729f1c8d2992d6e36708ebc4b50160864ec64925a3563019248a4e8e8ce9ca174b92e8b⟩
def b146:PLift (Impossible (0x2800000800120008000000000000000000000,0x20000220822a248200000000000000000000000)):=⟨k 9 6 12 0x332e40e0ed10242a21f8d2651480d468a331daa4247074c96a81667b4a9849ca254b11d8d46683⟩
def b147:PLift (Impossible (0x80002000000800120008000000000000000000000,0x20080220822a248200000000000000000000000)):=⟨k 9 6 14 0x8913f400d3e66c90c84f225241b291d96880c23a0ce8614f555e61e25a0dc3e488b65a62c635b2b800279128e53e3⟩
def b148:PLift (Impossible (0x20000002000000800120008000000000000000000000,0x8020080220822a248200000000000000000000000)):=⟨k 9 7 12 0x1a35b247526b3ddb39526c58e746f9526512d948637866288912c86960a8c3243deafc6630ce9eca279d227ab21a8166ab6dc788c0be8846254a399c0fd7f844427027fab708b52f083⟩
def b149:PLift (Impossible (0x8000000002000000800120008000000000000000000000,0x2008020080220822a248200000000000000000000000)):=⟨k 9 6 11 0x4b5f2e34f472bc914664035f6e16358960344f32680ce1e24925182359160b015284218ed102412d4b01b4437eae96f9aa0def9d2e0733b1a2468c8ef046babb1e3⟩
def b150:PLift (Impossible (0x2000000800120008000000000000000000000,0x802008020080220822a248200000000000000000000000)):=⟨k 9 6 10 0x2a05b8a7c09de6e8d062a22063b7a85237e908ce9d8df2f399e7936bdded6273f4ddff58d92252f0c5d53156281f33⟩
def b151:PLift (Impossible (0x800122008000000000000000000000,0x20200220822a248200000000000000000000000)):=⟨k 9 7 12 0x15cf51a107a58867a0804691f9464d15081b2808b1db0dd48c4cae2b2192d7ae2a37916b58ae840b50a3dd6a2b4542e506f5824c98968832f3f7929168bd6ac320d6a5be568c197ec997d2d16ab06bd163⟩
def b152:PLift (Impossible (0x800120008200000000000000000000,0x20200220822a24a200000000000000000000000)):=⟨k 9 5 8 0x5d04af7c032516193225324f979a5144d0ad692943⟩
def b153:PLift (Impossible (0x20000000000800120008000000000000000000000,0x20200220822a24a200200000000000000000000)):=⟨k 9 7 11 0x21bf447896d9a3146a53a485e88b10153a1fad5150769502beac86f8b02315a24a0e5008f150bab238a8a8b34054c26a9ee7f807c20eab1581672ae798a8aa0c87b6fb9c99d40e4a906c4c16d817ae68bcaecb⟩
def b154:PLift (Impossible (0x2000000000000800120008000000000000000000000,0x2020200220822a24a200200000000000000000000)):=⟨k 9 6 10 0x297c652a56b2a03e1298264bab11395279ab4acea6ad652940e7986672274640cb34330c4d5eacaecb⟩
def b155:PLift (Impossible (0x800120008000000000000000000000,0x202020200220822a24a200200000000000000000000)):=⟨k 9 6 10 0x1b2618b92dbe567aaa37abcaf57af8192ab7f4c0e6be502a06274ab5ec25626195a51e15ba530485757e95be04508dd9d53⟩
def b156:PLift (Impossible (0xc0010120008000000000000000000000,0x208a2a248200000000000000000000000)):=⟨k 9 7 11 0x128656a07140543507281619a640cf315d960c9e14008504f331414790a41c919264298a04e79c291ec0102d002765bd68a079adf200b31cfd49bad0860b1dc8805e674f63cce66b9ad723⟩
def b157:PLift (Impossible (0x80010120008000000000000000000000,0x248a2a248200000000000000000000000)):=⟨k 9 6 10 0x2a40b732402c808c904d95e84a978530155d00437ac9384644922c9b8a429ee48be8860246ca64026b⟩
def b158:PLift (Impossible (0xc0100120008000000000000000000000,0x208a3a248200000000000000000000000)):=⟨k 9 6 10 0x1ad7a35039aaa5b978401d2363ecf642b00d452feb8da94d57a66d8a8e493f16c80ba9645e28841a74a59b3⟩
def b159:PLift (Impossible (0x80100120008000000000000000000000,0x248a3a248200000000000000000000000)):=⟨k 9 7 14 0x529b01377910138309a0cc990d9f57ae7040c066cf1bad2630224a8c8160a14d47bd855f87004cf19520cd695390d681feb99a05d2b0b36226f205e6b0b22d46593007f85a049338553a042c2d94d9a67c2d0240980dcb⟩
def b160:PLift (Impossible (0x200c0400120008000000000000000000000,0x208b3a248200000000000000000000000)):=⟨k 9 6 10 0x72a528fd5c0a76290d4f54c8072b70f0b45af02b4285763e5c9c2bd28833589697990e4b⟩
def b161:PLift (Impossible (0xc0400120008000000000000000000000,0x20208b3a248200000000000000000000000)):=⟨k 9 6 11 0xecd0ecc7108616b91af419a165a335ab375a444202c2680223ad423ad4200b4d3375a3a3aa66b7418ce92395008e8d68926b6680713489dd703⟩
def b162:PLift (Impossible (0x8000080401120008000000000000000000000,0x248b3a248200000000000000000000000)):=⟨k 9 6 12 0x18a51885df2a2e2f785aacee5c29b5455d16135ef905dc269578346068d511559cecb358efb444d4a1684f95ef3248d5aab2ccb⟩
def b163:PLift (Impossible (0x80401120008000000000000000000000,0x8000248b3a248200000000000000000000000)):=⟨k 9 6 12 0x426b758034e2d73348b33a6a54be8ca19cab03e68a2b0c4773508ea65dd74358fb4840590dd626a523a3cae92947cef2a028008c0ae6ea99684bae0639ba42f8353f55465913⟩
def b164:PLift (Impossible (0x80400121008000000000000000000000,0x248b3b248200000000000000000000000)):=⟨k 9 5 9 0x3ae0cbcc1f008f3bdd158fb48a03cad16af3218a76b14c8c34501c0d14022d81913⟩
def b165:PLift (Impossible (0x1000080400120008000000000000000000000,0x248b3b249200000000000000000000000)):=⟨k 9 5 8 0x6b719e41335b659640849f6712a6f4619e4a6dd72345bbc0a6b⟩
def b166:PLift (Impossible (0x40000000080400120008000000000000000000000,0x1000248b3b249200000000000000000000000)):=⟨k 9 4 6 0x7591345ddd703536489cc1f0cb⟩
def b167:PLift (Impossible (0x80400120008001000000000000000000,0x40001000248b3b249200000000000000000000000)):=⟨k 9 5 8 0x2de4468341639cd36da475a7f335a202a568bfacf3273cd9694e6b14f82015a5d604c3⟩
def b168:PLift (Impossible (0x80400120008000000000000000000000,0x40001000248b3b249200001000000000000000000)):=⟨k 9 6 10 0x66d764d1777a0f26699606a68b45f5bedca51216a6ea047c22f26bad17f5ef33cbb0d6cf77acd6cb124d06d2db459645814c4cb22cd4851d3c18930f2b⟩
def b169:PLift (Impossible (0x81001120008000000000000000000000,0x208f3a248200000000000000000000000)):=⟨k 9 5 11 0x1db6fbf6d13996c11abeed4c3815db3f5b670050b8459aca42b106ce12ee6580⟩
def b170:PLift (Impossible (0xc4001120008000000000000000000000,0x209f3a248200000000000000000000000)):=⟨k 9 3 3 0x11b617e94b⟩
def b171:PLift (Impossible (0x84001120008000000000000000000000,0x249f3a248200000000000000000000000)):=⟨k 9 7 12 0x4c2a5ded4a02919250b249b33218d019cd10618b34c8a7661c7542fa4268344db6c542c3e70bbc2a5d53d613702002c866a00b95444cf249a2b9d65a304e152821a40214f30481ecb7af554893ccb7d810092a4663⟩
def b172:PLift (Impossible (0x80001120008000000000000000000000,0x20df3a248200000000000000000000000)):=⟨k 9 5 7 0x18bac33c506e599fbc6b34c339529a32b44b88a9754634439993⟩
def b173:PLift (Impossible (0x81004120008000000000000000000000,0x208f3b248200000000000000000000000)):=⟨k 9 6 10 0x29bf42048fb7ef02e24c180d7db9425d25e9a4d0a4a1161352b350265cdd52b97352941db9590d26a5723c15287cca2e62584dfa4a257a9fefa94a7d9fac09e166a05d28eb⟩
def b174:PLift (Impossible (0x810001a0008000000000000000000000,0x208f3f248200000000000000000000000)):=⟨k 9 5 10 0xfb5785dfca606aec90e63b4b9be6f294c8b54f6dba7acf6c8dd929bab2feb⟩
def b175:PLift (Impossible (0x81000120008000000000000000000000,0x208f3f2c8200000000000000000000000)):=⟨k 9 7 10 0x4660ef44b81865c4a1a97129d9726da4309a55c860ef98166a6b8364b2529fd0d6c9fa64a5332d2b75b24ae473cad68dd568a9ea66b22dd4bbbac52d153d4912548d16558117a34c977229ac4b⟩
def b176:PLift (Impossible (0x80000120008000000000000000000000,0x209f3b248200000000000000000000000)):=⟨k 9 6 10 0x120c9553ceb55a145582c51e8471222021d396088da60714b358005d29d50bbb14b3ac6b⟩
def b177:PLift (Impossible (0x20050120008000000000000000000000,0x288a2a248200000000000000000000000)):=⟨k 9 6 9 0x249b99e1c591e8ef6d0e54492a2a24de9ad72ba7403b642d63b5c48b0b54322d19067c642d603509c20d56450c4b7cad5001b2076cd6637ca0c0b⟩
def b178:PLift (Impossible (0x1020010120008000000000000000000000,0x288a6a248200000000000000000000000)):=⟨k 9 6 10 0xeb4cb5f09879263938512027065cac0d7a0911393be0533c8df2a4414feb14813554fe4b9009933aac12a7e24cf02603⟩
def b179:PLift (Impossible (0x20010120008000000000000000000000,0x1288a6a248200000000000000000000000)):=⟨k 9 7 11 0x103647deb3476a335e19e2b010526a360feb026fb5926592bd7be7d605eaa10db7f332bcfefccb93b1aa897aae5df6d1513eb52f15294549b5a638e7490bd28b368b226b35c7aa1dd4b25f5a1f0c8b⟩
def b180:PLift (Impossible (0x20040120088000000000000000000000,0x288a3a248200000000000000000000000)):=⟨k 9 5 7 0xedfab3c499479da5aa00712f15e8d342cb3512763⟩
def b181:PLift (Impossible (0x20440120008000000000000000000000,0x288a3a248280000000000000000000000)):=⟨k 9 6 10 0xd50aa4893c51219f542b46f36cbdbe5aa1dd70e9dd686ea243af8b6ce85118c0b1531a670ae9267a2c4835ea8916f34e8c06d118f2b⟩
def b182:PLift (Impossible (0x20040130008000000000000000000000,0x288e3a248280000000000000000000000)):=⟨k 9 5 7 0xa8de429263404d0ef23a045d2633446355d18280c50c0b⟩
def b183:PLift (Impossible (0x20040120008000000000000000000000,0x288e3a258280000000000000000000000)):=⟨k 9 6 13 0x3c99f45031b546704c304f5ad2f49baef357816bb4bb1913088398d50c556f20f95a41400bc18aed315a42a8017f95ac172b01893⟩
def b184:PLift (Impossible (0x20100120008000000000000000000000,0x288a7a248200000000000000000000000)):=⟨k 9 7 13 0x7905a1c02440893f79160c6b62c16a8dad08f2bddb2a306d9021238a2e496ba49b06f5023d5025cd9ea849a25c9408cc7eb61488b01835b031be169509f8e8649923cfd6e49cd56458c90d99e680d683⟩
def b185:PLift (Impossible (0x80060400120008000000000000000000000,0x288b7a248200000000000000000000000)):=⟨k 9 4 7 0x3a85ea423169d38049a21063⟩
def b186:PLift (Impossible (0x60400120008000000000000000000000,0x80288b7a248200000000000000000000000)):=⟨k 9 7 10 0x569edae695c06d1233d56389046a34092ba30b2c0099d33ce6646ac11a4433e490999fbf0604d8bccadf750316c8d46c8628183d1924a69529ca69100c670049d8da49d3b629056ea9c1180dc5b07c8f1688c405d1663⟩
def b187:PLift (Impossible (0x20400120008000000000000000000000,0x2c8b7a248200000000000000000000000)):=⟨k 9 7 12 0x1993234e8d531d0bac32b5435508646302cb28463d0b696b46a98f2be5425ad0632f45152181655f2ad1a7466b568d224d1dd603688296806e56630cb132d55a2cc605a8c16cf121a58623⟩
def b188:PLift (Impossible (0x21000120008000000000000000000000,0x288f7a248200000000000000000000000)):=⟨k 9 3 6 0x1c9c3817023a92⟩
def b189:PLift (Impossible (0x20000120008000000000000000000000,0x289f7a248200000000000000000000000)):=⟨k 9 7 11 0x4ac500b8244ba1e862a832a18758015405b446803af1c3305ab4834656b97203c918c922900e404e164b0e6195a1db0aa581335bf95ae4fa1c2a90ac964a24d49fa8114806359ada04aa4c92031bef205c49cb11853⟩
def b190:PLift (Impossible (0x2801000120008000000000000000000000,0x2a8a2a248200000000000000000000000)):=⟨k 9 6 11 0x46164fd2cd5b6c830e36dbab043180e54ce74dad081d5b24eea98c3b1be5d8f93a40a6e0cb2cd2021489893059196d922a4ebb1299b0e6b0b⟩
def b191:PLift (Impossible (0x801400120008000000000000000000000,0x22a8a2a248200000000000000000000000)):=⟨k 9 7 12 0x31aab5c02e1424bafb2b435aa8170a1218e46890468b83500e02b05a2d111892078aaac5f6a8f12055d60342958359a4c7537e9a82361a8dc61a40132df59128c6a370986d5d60bf7aed30c3f5018d723⟩
def b192:PLift (Impossible (0x801000120008000000000000000000000,0x22a8e2a248200000000000000000000000)):=⟨k 9 6 12 0x10bd9105ce28aab525a8dc586a961b5f676fd49111399a35f58175a7c8966a95c8f0bc5e88a25da46809a53644823c6036c8174a451bc478ceb⟩
def b193:PLift (Impossible (0x20800440120008000000000000000000000,0x2a9a2a248200000000000000000000000)):=⟨k 9 5 9 0x18ddad50a3a6699278b05ddfaa8c0a1ae46c8da318268aef90024856980ac0b⟩
def b194:PLift (Impossible (0x800440120008000000000000000000000,0x202a9a2a248200000000000000000000000)):=⟨k 9 7 12 0x14e8d9b24ae200954cd20209f67286b6804d78ae3357169a200d56d203920ab16d4c54176b00e24b41a858aeadd7aa630ae0bc5ecfd78ae305dac569092524c60302f1508ddf3375a235816a84d0ac08c723⟩
def b195:PLift (Impossible (0x800040120008000000000000000000000,0x2a9e2a248200000000000000000000000)):=⟨k 9 6 11 0x256e927f27932303c384c3027497502645a56291761c9a200c0bc7c60b04c1b2dc91817352023f1ea6c02c19c2d3c9e728bbe5701b702ba2115cd9522694ec8530d0b5203c2c4b⟩
def b196:PLift (Impossible (0xc40400120008000000000000000000000,0x2a9a6a248200000000000000000000000)):=⟨k 9 5 8 0x29a54a58b396a654a545d1256c960b8cecc0c16e9d10cb⟩
def b197:PLift (Impossible (0x840400120008000000000000000000000,0x6a9a6a248200000000000000000000000)):=⟨k 9 6 12 0xa6fd291abd33a422cd53c569861c96b35a8ea67420568c927aa61abc90531d498b59bf559f5251b41ab80d46614c3baf1415c8e3521499d872385a201f0b2321a47b52f3f5857410b⟩
def b198:PLift (Impossible (0x800400120008000000000000000000000,0x2e9a6a248200000000000000000000000)):=⟨k 9 6 12 0x6a689c9aa63ca02c515b0cf14c68816435da49a282e0654ad8d26006a59013bca1002afde60309e624e568b3182906ae01080bd50ae8cbcbb76a60047e3⟩
def b199:PLift (Impossible (0x800010120008000000000000000000000,0x2a9e6a248200000000000000000000000)):=⟨k 9 7 11 0x2ab6d5afac0bb2a5653708cbe80b65a266689f590c49975652846a6e4f16f21df0ba27d6a5aa40958c42aac0a724a360608a41aaf254bc491391916a379687809205d944b5a919ad523adcb⟩
def b200:PLift (Impossible (0x800000120008000000000000000000000,0x2a9e7a248200000000000000000000000)):=⟨k 9 6 9 0x7a99c4071cf2a1a3502e94a437b91d788d01709a059e4d6d118cb3442608c0689aa3213810d1d7e3⟩
def b201:PLift (Impossible (0x1000120008000000000000000000000,0xaa8a2a248200000000000000000000000)):=⟨k 9 7 11 0xbf7a92bb4d68d642ad9083dab6779da559a5ae42532cc8e5b20e9ed42834ad56aa559e09124eb7eb81d319b3424708380c5f8d1da1585df2325cd124c1a01ca830bba7197125c83194dfab3dd823⟩
def b202:PLift (Impossible (0x40120008000000000000000000000,0xaa9a2a248200000000000000000000000)):=⟨k 9 6 9 0xb456e1d071992b231a258f22c2050ad124cc6be5a080c05eb357955258ed23d79f46cc19b24dba2670ac4b⟩
def b203:PLift (Impossible (0x120008000000000000000000000,0xaa9a6a248200000000000000000000000)):=⟨k 9 6 9 0x54c0248be8d99a5066a031db57fd01fce3b6af726101dcb85410b9006b348f92c6be1ba796cb4501c952588c05637b73⟩
def b204:PLift (Impossible (0x60800102008000000000000000000000,0x20822a268200000000000000000000000)):=⟨k 9 6 11 0x5581a3ddc5535bd04aeb3a4e12b98e44609518d23850aaa9a0a18327070601738dec663⟩
def b205:PLift (Impossible (0x4080010200a000000000000000000000,0x22822a268200000000000000000000000)):=⟨k 9 6 11 0x2965ac97a1e18d6b4149a19298d1c27403a8ceab43044b471582ef70c984e6e1862a335818f412df3c48819ec9bad61e40a129852d89fe52bdb282d723⟩
def b206:PLift (Impossible (0x2000000040800102008000000000000000000000,0x22822a268202000000000000000000000)):=⟨k 9 6 12 0x53453f5a6592d40083cb2563911abd8c4b0bf5b224b53ba68368fa0c59fec463904742a270c48dd6a920c79b2dd12741b90ca0c32eb669c8cc645a224a3⟩
def b207:PLift (Impossible (0x20000040800102008000000000000000000000,0x200000022822a268202000000000000000000000)):=⟨k 9 7 12 0x7a4101c3d5eceb3d9218902ee740eec324bb82d1d3e39079534e5960aa91f84a306003254714385527797635270a9d5a17491cc33e20e40663648450e46a9341bad89a20e9d250723⟩
def b208:PLift (Impossible (0x40800102008000000000000000000000,0x202000022822a268202000000000000000000000)):=⟨k 9 6 9 0x5250e19ba117541749401982e47b915152afd5a17d350986136382b63747058ed0a286a18c936364b6a2115391d934426f5708023e1ea3a987e9056ad88b449d3c10ed31d9391a73⟩
def b209:PLift (Impossible (0x2801800102008000000000000000000000,0x24822a268200000000000000000000000)):=⟨k 9 4 5 0x7ca2e31489d7309a14bde14c8899d3⟩
def b210:PLift (Impossible (0x2001800102008000000000000000000000,0xa4822a268200000000000000000000000)):=⟨k 9 7 12 0x25be5c475c9d4946e47ad1e3ad737075fadae0f1c753c9a84c276b8eabc2d1f490e43d551968a47045b9d1a9f3e5a55568c7303d3e1ea991d32f4c8f2b9a2a0c86a538cab7cd6639d6649827066423⟩
def b211:PLift (Impossible (0x101800102008000000000000000000000,0x224822a268200000000000000000000000)):=⟨k 9 6 9 0x26d1df3d5a2e9ca807801257a3a35678a1341170c9177063a5ac464a562ced5290723cc95193⟩
def b212:PLift (Impossible (0x40001800102008000000000000000000000,0x234822a268200000000000000000000000)):=⟨k 9 6 10 0x4da1b4ebeac45b8500f00ae1603db97a53500e14c96b951d65b4330cd071592a66d779c257ad6923c4a8126587e1993⟩
def b213:PLift (Impossible (0x1800102008000000000000000000000,0x4234822a268200000000000000000000000)):=⟨k 9 7 10 0x156992aad325c2df2e3460b62f0cab241d330646ad145bae4ca399292c7391ee50e88b32571a32a838e715a572945a1b7ab3a61b2da120880347aa8396f954983a31187201559e8c138799085a44dd1a0fcb⟩
def b214:PLift (Impossible (0x3000800102008000000000000000000000,0x24922a268200000000000000000000000)):=⟨k 9 6 10 0x8c9052009a81e69113294418f35260929a3cfa81215e2f17c307d401d68b0e1f55599653428ab1da3b4cb80fe70ad4d0a76b25050d2815b8fd606ff1a924c5a2b57928a7d423⟩
def b215:PLift (Impossible (0x1020800102008000000000000000000000,0x224922a268200000000000000000000000)):=⟨k 9 6 10 0x8a4821331a85dc70f9f145490c76ad74941a9325aa5e503514798501c1706a421f0d52608e2455bcd4023⟩
def b216:PLift (Impossible (0x2000001000800102008000000000000000000000,0x226922a268200000000000000000000000)):=⟨k 9 7 11 0xa4e80cad2e44b5262ed4a69965421d54b4714d174f25e2ee990dfa03fad5497c1e5c24cbe24cb50531e64a3c75a872a6a5c946855ccb249d104118d1917491e680cd5292d70ca82b⟩
def b217:PLift (Impossible (0x21000800102008000000000000000000000,0x200000226922a268200000000000000000000000)):=⟨k 9 5 8 0x2d54bc9192a799a2f15d34db4136a9322c3255c02b⟩
def b218:PLift (Impossible (0x200001000800102008000000000000000000000,0x200002226922a268200000000000000000000000)):=⟨k 9 6 12 0x4da84b4ab5c81c4183a305456bd1b900857bbab4e6b90a494339407593ac94c4534522ed78fd58b325b806bae429c90ae9d0bb270b64bdd0664b85620a7e98a3100c57420d0a2b⟩
def b219:PLift (Impossible (0x1000800102008000000000000000000000,0x220002226922a268200000000000000000000000)):=⟨k 9 6 9 0x3db67a1055ed1104f63168a10508d8a317d474d542f47ab442f73c1375aaa431262cc7992a2da77805a759b552d6929498a805a20a5c3102cd331df1d09514c4846ad683⟩
def b220:PLift (Impossible (0x2000840102008000000000000000000000,0x124922a268200000000000000000000000)):=⟨k 9 6 10 0x1cb5dc8f243a20c712ac241b280c12bb704532262baecb857a4811bc2ab92f9685b1292a7462165b764a53a03cc86a9555b79db434a38c2b⟩
def b221:PLift (Impossible (0x20840102008000000000000000000000,0x324922a268200000000000000000000000)):=⟨k 9 5 7 0x136926860a0a5426658a6e882011a2f4444bfcb8b19570952f22db8087c3⟩
def b222:PLift (Impossible (0x100840102008000000000000000000000,0x326922a268200000000000000000000000)):=⟨k 9 6 10 0xa5be916f2345ca4abd7e465a2bc559f2529f48795bac029596ca85b2cedca2e65425938f32593b8c2b⟩
def b223:PLift (Impossible (0x840102008000000000000000000000,0x336922a268200000000000000000000000)):=⟨k 9 7 10 0x62c945e23644120d5596a932a61ee485011a15d09e68d361c2445a48c46881a0510a2b0aeadd6934991b04e7e9dee5460978b305694996f895c560aa5cab845762c25669354ac05603⟩
def b224:PLift (Impossible (0x8000800102008000000000000000000000,0x124926a268200000000000000000000000)):=⟨k 9 6 13 0x1162f560f755b74f7314d2f45e99ed163a91002b3b1d2e37628a610965b6ce64e94d43967b530b45a2de3801c3168c5302c1beef5da81cb3f26cf5590de2c2b⟩
def b225:PLift (Impossible (0x800102008000000000000000000000,0x924926a268200000000000000000000000)):=⟨k 9 6 11 0x7cf5e29148b3018a63844a48b701c8fd20186ea15e2a2f4d10a2571b4cb452e828298a03cae2b7cb86ae5b70806aa15816c9716711a15ec713d3b512d17558f1a18b188d0a795993⟩
def b226:PLift (Impossible (0x20800100088002000000000000000000,0x20822a26a200000000000000000000000)):=⟨k 9 7 10 0x1e4848d5ad82a5556b02a490f4b1560358ac9011d28d17d247366eb9df8717e57362b85359a1ca6fe942f230a4adea21e960d9f16ab007206b82d17888e0e0cb6900a6492105d4be091406b8648e94703⟩
def b227:PLift (Impossible (0x20800100088200000000000000000000,0x20822a26a200002000000000000000000)):=⟨k 9 5 10 0x36696946b32fc0c936289b65ebb654bba64ba5e789589aeb41592dc572c0b44bd7c381ea3⟩
def b228:PLift (Impossible (0x20800100088000020000000000000000,0x20822a26a200202000000000000000000)):=⟨k 9 7 12 0x1524c8db280b329c0831a91e592e9e34a5cac04025b66c734e5593a7a01a8065b446847ba6d953ec0f3074bab82c191a7c2447bc58c3f20f5705b97cb140a41dac93028c0b⟩
def b229:PLift (Impossible (0x2080010008a000000000000000000000,0x20822a26a200202020000000000000000)):=⟨k 9 5 8 0x153429506d913fcab237a85ac0a048e949602d604c3⟩
def b230:PLift (Impossible (0x20800100088000000000000000000000,0x20822a26a202202020000000000000000)):=⟨k 9 6 11 0xf2490a793964100d12f4a83456757a558a103d7f4d068e5598130f33a7a8acc9001ac968d417024649dce97e921a01a041eafe99246f5102468964a021a95802619f3⟩
def b231:PLift (Impossible (0x20800100808000000000000000000000,0x20822a26a280000000000000000000000)):=⟨k 9 6 8 0x9b4b235d399ed5c951d99e5860b024615a6d33c1290168e35b668e3481b5709b618c21670ebcd21a6e3⟩
def b232:PLift (Impossible (0x208c0100008000000000000000000000,0x20822a26aa80000000000000000000000)):=⟨k 9 5 8 0xa5ba1b0c9d6ce02e817aa9731490baaacab⟩
def b233:PLift (Impossible (0x20880101008000000000000000000000,0x20826a26aa80000000000000000000000)):=⟨k 9 6 11 0x81ac2440a2dc9732cd4d1ef7423b940aac181c5d97b9b05ca512e2d26890002b102ab71ee6f2e1810ed4d8ebe5852062972c2b⟩
def b234:PLift (Impossible (0x20880100008000000000000000000000,0x20826a26ba80000000000000000000000)):=⟨k 9 6 9 0x3732912739970366aa47ba83f6787c5ba9970f2f739932f803818293556acee65c5ea14f040dcb⟩
def b235:PLift (Impossible (0x20800100008000000000000000000000,0x2082aa26aa80000000000000000000000)):=⟨k 9 5 8 0x2b5c51e05f92e5e58001aea6f91c6ea05857eae1488d01adab⟩
def b236:PLift (Impossible (0x2001800100008002000000000000000000,0x22822a26a200000000000000000000000)):=⟨k 9 6 12 0xbb4069de83242b99d113e50344b2e92f0d49b66c8e66b24cd4d983649b23b8061c38b1dbc3e8cb11be74ea35869ce98ab140d0b⟩
def b237:PLift (Impossible (0x2000840100008002000000000000000000,0x22922a26a200000000000000000000000)):=⟨k 9 6 12 0x6599a3cd1be54a2bfcd2e77c0c80c46ea44f2d1c7cbb2e56fcd2e6bc0e09c2bf9aa788e12590d42eb473e1194ae8119b3⟩
def b238:PLift (Impossible (0x2000800100008002000000000000000000,0x22926a26a200000000000000000000000)):=⟨k 9 7 10 0x1eaea77c8d604311825d48634fd26dd16882069c94168946cb442bc4c8699d3eca270e34e062b077085daaedba796270bc1e3f9e34c173ba911484665c0d9a0d2e38e02a3481a17e3⟩
def b239:PLift (Impossible (0x2000800100808200000000000000000000,0x22822a26a200002000000000000000000)):=⟨k 9 5 8 0x7254259ef5973dcb953e2c73e0b9acd9ee34aae97ce591a3cd627a1465972e76a0c2b⟩
def b240:PLift (Impossible (0x2000800100088200000000000000000000,0x22822a26aa00002000000000000000000)):=⟨k 9 7 11 0xc506f82b2298182832aef2bc0beafbc85717e4590a367e3aca9037ace0f4bb582ee421aecca6c5344b52ea0744b530fd9e25a4bc0adcb841e3cd9e359bc7c93cbac8a6ab36024d9837a6a3⟩
def b241:PLift (Impossible (0x2000800100008200000000000000000000,0x22822a26aa80002000000000000000000)):=⟨k 9 6 10 0x25a44a7a5046bd79ae4b4798574443696a502879d561b48e59aadcfa8ea8c1283e2c33a7b92841a83a26ca02c53704e9ea201006739223290d430cd579c78a6ab72cab⟩
def b242:PLift (Impossible (0x2000800100008020000000000000000000,0x22822a26a200202000000000000000000)):=⟨k 9 7 11 0x9580542a2cd33f254767646a445291b01a68359546134db67c0d0b25be113fce104d1fe1b249d2edd0705be4d74f517cc72f4fc2948d12a1eba27f9e335be6a565aad3679f15cb9ca8d8623⟩
def b243:PLift (Impossible (0x22000800100008000000000000000000000,0x22822a26a200222000000000000000000)):=⟨k 9 5 8 0x19b541af437692d166a4e55cd98bb74f16e85a37cbcd21c2bc51faaf05bfaaf0e9b9623⟩
def b244:PLift (Impossible (0x2002000800100008000000000000000000000,0x2022822a26a200222000000000000000000)):=⟨k 9 5 8 0xc953de506eb7d244c00b34b79a44f1e287f101998650b⟩
def b245:PLift (Impossible (0x2000800100008000000200000000000000,0x202022822a26a200222000000000000000000)):=⟨k 9 5 7 0xfdba92a7be69ae74596835998e5011f6cf4a6fb517a6fb529b539da47ac93992d2e623⟩
def b246:PLift (Impossible (0x200000000002000800100008000020000000000000000,0x202022822a26a200222000200000000000000)):=⟨k 9 5 7 0xb2e34798df4c3bfc17d83a79ed5e28c8f63bdb6739ea623⟩
def b247:PLift (Impossible (0x2000800100008000020000000000000000,0x20000000202022822a26a200222000200000000000000)):=⟨k 9 6 12 0x741d10067f2ccea68fe6491eed8231673b44fa139ae6a688e078a11d740cb7141e8517bb64b9e81410a609f40b3c50a0704f11cd2913138b3c4aa0773b⟩
def b248:PLift (Impossible (0x2000800100008000000000000000000000,0x202022822a26a200222020200000000000000)):=⟨k 9 4 7 0x3f2f454fc91eaa08ccd08b3a3⟩
def b249:PLift (Impossible (0x200000080010080a000000000000000000000,0x222822a26a200000000000000000000000)):=⟨k 9 6 11 0x36504e4146b403fad77a9c22a3a0b226a0deb1db6c160aa52d8832a62ae384b1e62060a35535888381a3⟩
def b250:PLift (Impossible (0x200000080090000a000000000000000000000,0x222822a26aa00000000000000000000000)):=⟨k 9 5 8 0x2341801d401d28c46f8f15aea421ebb39988d7511b8b26aab5a0c7303⟩
def b251:PLift (Impossible (0x200000080110000a000000000000000000000,0x222822aa6aa00000000000000000000000)):=⟨k 9 4 6 0x6cf116707d7da8dea4d1259aaceb⟩
def b252:PLift (Impossible (0x200000080010000a000000000000000000000,0x222822ba6aa00000000000000000000000)):=⟨k 9 7 10 0x115e594cd41a27494b85e72437c0d71e441ad7292a43902551fad9791686b35d2fcb04890176f120f49d691018aa44c18d625b289e293a72981b24e8b7de486cb44b8035b248fe489d3d2dab⟩
def b253:PLift (Impossible (0x20000080010000a002000000000000000000,0x200222822a26a200000000000000000000000)):=⟨k 9 6 10 0x3d3a76c89ff53cce87c9f220b42a25ca5cb653a5188db075e311d290ac9d609f251ba70ee58d3⟩
def b254:PLift (Impossible (0xa0000080010000a000000000000000000000,0x200222822a26a200002000000000000000000)):=⟨k 9 3 5 0x206ca586235c627ea⟩
def b255:PLift (Impossible (0x20000080010000a000008000000000000000,0x280222822a26a200002000000000000000000)):=⟨k 9 5 7 0x1288fff33cf5335cf8ecd935457d977940e39ca91c86bde5c50d0b⟩
def b256:PLift (Impossible (0x20000080010000a000000000080000000000,0x280222822a26a200002008000000000000000)):=⟨k 9 5 5 0x9b49305e79a6d7c88d09d9d289c16b33251a6c3⟩
def b257:PLift (Impossible (0x20000080010000a000000000000000000000,0x280222822a26a200002008000080000000000)):=⟨k 9 7 11 0x19b716630dd89b5c7f96cb33113952b035e736312239e6f592ce599e2446849b712237af1aa6ecdb35466e534780d812fac4765b8d21a0b7ebf3f53e3b024230549cfd08069b8eb36147872a541b3016906cd8ce6972cbc62361cd3⟩
def b258:PLift (Impossible (0x80010008a002000000000000000000,0x220222822a26a200000000000000000000000)):=⟨k 9 5 9 0xd972bef24cc4e38bda7354393b37074e06adf29f1fa4e96ff251d53⟩
def b259:PLift (Impossible (0x80010008a000000000000000000000,0x220222822a26a200002000000000000000000)):=⟨k 9 7 10 0x14345883ced9b19296d0182df2fc1cd1bec6c4e53d4bb54e352972fcb6cd8d52cb706cc41e39a7eaede729cce6bb74e20e97c1d3a5f154f999ed70745da02a9fa8b3046fb3fad5600f0b3275a0d6b⟩
def b260:PLift (Impossible (0x80090000a000000000000000000000,0x220222822a26a280000000000000000000000)):=⟨k 9 5 8 0x12921a5c6f94e165ca49d05880a9f4da0349aec4155ad1a2356e3⟩
def b261:PLift (Impossible (0x88010000a000000000000000000000,0x220222822aa6a280000000000000000000000)):=⟨k 9 6 11 0xb971a7f8556ab0c7c51aa5968ff3d47e03219b26b92e6138627a58b374fd77a7154d7384e0c70973957072d9466d9cab49b6481a9c627a3a9b79cadc683⟩
def b262:PLift (Impossible (0x80010000a000000000000000000000,0x22022282aaa6a280000000000000000000000)):=⟨k 9 6 9 0xedb611e89a8348faecd1a53a5b4317daa91fd173db362e94a1b43cafd3a74a506ae06d518bd0da1f33⟩
def b263:PLift (Impossible (0x200000880100008200000000000000000000,0x222822a26a202000000000000000000000)):=⟨k 9 6 11 0x2dba73a84c5311586890a3a90c1c1e8fc609dfa1464906f8b375cd166cea8c8289942e65c5826de884710355e0dcb24d85083⟩
def b264:PLift (Impossible (0x200000800100008200000000000000000000,0x22282aa26a202000000000000000000000)):=⟨k 9 6 14 0x4ad124d4aa38ab5685d2c3e736f741450245b6c0920db3a049048e69a242837893952a0e0b64a0128a58522d72a6dd435623⟩
def b265:PLift (Impossible (0x800100008200000000000000000000,0x20222822a26a202000000000000000000000)):=⟨k 9 7 13 0x1c9b2451ed54b3ca38ab5685a66d60bd9240e6d7f228bd5b5a2b273cdaa69fad09a942cc16c1680a98e539924933cca87cc69ce4e69d24e2b6cb1ad1214b21a39649b1e483a4f841a9cf2da94623⟩
def b266:PLift (Impossible (0x800100008000000000000000000000,0x222822a26a202200000000000000000000)):=⟨k 9 6 11 0x5ed62e8c4aebe844d314328d5b5194a8a3606cb34d9729b2d339cb5305bc31a689a622729a2d4f85a9b16bc48dee4a5ca4cfe21c9b30678db282c69b5d365b5623⟩
def b267:PLift (Impossible (0x21000900008002000000000000000000,0x208a2a268200000000000000000000000)):=⟨k 9 6 8 0x49a1c39a85867cb21a5421a0460c86c90a1e092e97b3a2879640d446759a95e2340d013⟩
def b268:PLift (Impossible (0x60000900008002000000000000000000,0x209a2a268200000000000000000000000)):=⟨k 9 6 13 0x660f840a0b6b4184e6193145c8d75567b474e81e680011a5aa741d0f26305a1b7311a098a181033⟩
def b269:PLift (Impossible (0x20040900008002000000000000000000,0x249a2a268200000000000000000000000)):=⟨k 9 6 10 0x1ad9f168296b368ba900cf6b9179948c2e70b7c9c74adcf232c10383740229956ab45c10e6f355fa0024890ccb7ab4005972b4b8bc0e05623⟩
def b270:PLift (Impossible (0x20000900008002000000000000000000,0x249a6a268200000000000000000000000)):=⟨k 9 6 11 0xfcfe4efaa2671033b482640311be78678b0c93300dcf13be4b88080402d6d4e9a93066e5a291c9819aaf20182e5e1c3e58eb2042a067e3⟩
def b271:PLift (Impossible (0x20080900008200000000000000000000,0x208a2a268200002000000000000000000)):=⟨k 9 5 8 0x11214a45caac5aa52204911e970b4029e2310adcb14bd0b95420ab⟩
def b272:PLift (Impossible (0x20000900008200000000000000000000,0x208aaa268200002000000000000000000)):=⟨k 9 7 10 0x1b3a5e1b36350096e2950e16d0b2f236ce529e4faca9ceb49a8376b91636cb9373a2db28b9e34dcf32ec01a58a8df6394827cfb1a8c2b6ca4d21a9037d259be474a3c5c5d2d26fdf55535c9a8ec623⟩
def b273:PLift (Impossible (0x60000900008000020000000000000000,0x208a2a268200202000000000000000000)):=⟨k 9 6 11 0xb340b9e4083c0ae8b3241c81ca2119a4eba08054f4b1e234c960cf5648d38009a8ea6e5094120d02e17e809b73⟩
def b274:PLift (Impossible (0x20000901008000020000000000000000,0x248a2a268200202000000000000000000)):=⟨k 9 5 7 0x883141d1ab928f8db558d306eb8d012a30278810338b⟩
def b275:PLift (Impossible (0x20000900008000020000000000000000,0x248a2a269200202000000000000000000)):=⟨k 9 6 8 0x96a81cb933c95315b95034dadc73fc2933c9571e6296ee6b4692a04066e5d672b5669cad1e5d14ba9b9403d2dd728d5c934ece699a55f0fd604d4623⟩
def b276:PLift (Impossible (0x20000900008020000000000000000000,0x208a2a268200202020000000000000000)):=⟨k 9 6 8 0x49b0aa0099ad35bf4e0ba1b5c1534f33818e60013a1a05c148cd69ab9fe149e0dfa32c5681735b4335a058d76a55bb3⟩
def b277:PLift (Impossible (0x20000900008000200000000000000000,0x208a2a268200222020000000000000000)):=⟨k 9 6 10 0x629a740d30254dc5367d62349a690004f57968823348578358a8804d0a0bfa6592a0add18170cc1e34ff24a54f174605bb3bdb44158a69c074a3119a44401a78ed016c3⟩
def b278:PLift (Impossible (0x20000900008000000000000000000000,0x208a2a268200222220000000000000000)):=⟨k 9 6 8 0xa47bf97c4813c47bb64436519f9382c568103223c9c8e868dea44db03824daa046c335bf7a331237e932a23f40cf0a348b9bb3⟩
def b279:PLift (Impossible (0x202000000900028000000000000000000000,0x228a2a268200000000000000000000000)):=⟨k 9 5 8 0x8a13664f6e04d01c5d10335ceaf1397ebc435f0df2d4e5a200d05e7c763⟩
def b280:PLift (Impossible (0xa000000900028000000000000000000000,0x200228a2a268200000000000000000000000)):=⟨k 9 5 7 0x194e8681384440cd96ab4b85c2a258df3c000d3⟩
def b281:PLift (Impossible (0x2000000900028000000000000000000000,0x208228a2a268200000000000000000000000)):=⟨k 9 6 10 0x12011e1ea4cac6740cf3c270f00750b878336503f0dcb0491765b2cd80c15b1c2259352c7c1d3846007a5be5b80ce0ab781b38da4584d4cd2036522856be0b42c6b⟩
def b282:PLift (Impossible (0x2040000900008002000000000000000000,0x228a2a268220000000000000000000000)):=⟨k 9 6 9 0x1d3c7c2da6683a9266961c18b85a0c59a43872598dd3d30a8cf79627264006ab7099688e4d53408619da1e18c12a82d0b⟩
def b283:PLift (Impossible (0x2000000900008002000000000000000000,0x268a2a268220000000000000000000000)):=⟨k 9 6 11 0x9b419690407c314101ea4a885d8ce8928786629686701833f1a281f82e60920f6d0167eb0583379b04dc3adcbb5b24fbd484f065d32880af8064808051ae5580f4b⟩
def b284:PLift (Impossible (0x2002000000900008020000000000000000000,0x228a2a268220002000000000000000000)):=⟨k 9 5 12 0x1182e2b68b8a73c8782c96679c520c52034b148d3b04be0eb⟩
def b285:PLift (Impossible (0x200002000000900008020000000000000000000,0x2000228a2a268220002000000000000000000)):=⟨k 9 5 10 0xdb4080a1711070f4b548e54690260cc49b6d8dd254b96e397e0eb⟩
def b286:PLift (Impossible (0x2000000900008020020000000000000000,0x202000228a2a268220002000000000000000000)):=⟨k 9 6 10 0x311bd56ea881ac86e9d2f84721246963808de9ce506904d0155d0401aca9ba4946b026ab78fc22adb280eb⟩
def b287:PLift (Impossible (0x2000000900008020000000000000000000,0x202000228a2a268220002020000000000000000)):=⟨k 9 6 11 0x3f91aeabe2a0d720df8581a40e52545cc0e0992d1a74d8d225b9cde982df1606a9992b10de4355ba434026544a75bb3⟩
def b288:PLift (Impossible (0x2040000900008000000000000000000000,0x228a2a268220022000000000000000000)):=⟨k 9 6 10 0x50e5648fa0f68137ac320404e8322139d179382e86c12042f29d063748af93a1bdce184374d3343d039d964b48ba2786a962b27a01bb3ada1931c1035de0b87a4c3⟩
def b289:PLift (Impossible (0x2000000900008000000000000000000000,0x268a2a268220022000000000000000000)):=⟨k 9 6 11 0x2ade1a94416188ece75a93488c19824126c0660387e305e9207bb248b0b3511837b522e1e2dc3adcbfc880cf908b1ea4400f10678f0f4b⟩
def b290:PLift (Impossible (0x82000100090000a000000000000000000000,0x2228a2a268200000000000000000000000)):=⟨k 9 5 8 0x316da6dc6bf203b6d203794df2faaa11d8e13859a8dfe420eb⟩
def b291:PLift (Impossible (0x2000100090000a000000000000000000000,0x802228a2a268200000000000000000000000)):=⟨k 9 7 12 0xd44ec91a7a62e06ac7e1b2e3cb649530fb03422f1c459d2e1166e15cb17db13f55da541ac271e5d2fde5c11cd33513a0dfa3b3b9c2f9166e15cbe66cba5ee839e42a9ceee359a88dab⟩
def b292:PLift (Impossible (0x2000004090000a000000000000000000000,0x2229a2a268200000000000000000000000)):=⟨k 9 4 7 0xacdd69ecfd901f065b0006b⟩
def b293:PLift (Impossible (0x2000000090000a000000000000000000000,0x2229a6a268200000000000000000000000)):=⟨k 9 7 13 0x2344fc4ebf3e275880dcb25b572c0e75c3c4eac75dd208c0e0ab12c867ae20e562f035677351af4eb4898298418b920040b592dadbef5708e8c76b5db21a47cad3a5e643466a70839c3385e23670c6b⟩
def b294:PLift (Impossible (0x20000080900008200000000000000000000,0x2228a2a268202000000000000000000000)):=⟨k 9 6 10 0x14a6c339288e122059e6dba861288d59a8d6a9e6f349b750c7285aa45ebd5cac59884054c130cba05a27b578b02314d831a7307448d03b96936cfe089294703⟩
def b295:PLift (Impossible (0x20000040900008200000000000000000000,0x2228aaa268202000000000000000000000)):=⟨k 9 4 6 0x10ad5091af56c6a4896a013⟩
def b296:PLift (Impossible (0x20001000900008200000000000000000000,0x2228aea268202000000000000000000000)):=⟨k 9 7 11 0x2570f95f3c6a4b2ae4340f40d5c985de4ebf3ef27595de6458e8b45f3c886a4f79b6359bfc3175943585b568923d9b507652b6480a9bcd31654be54b95a0d3992d9f00644f00e0623⟩
def b297:PLift (Impossible (0x20000000900008200000000000000000000,0x2229aea268202000000000000000000000)):=⟨k 9 5 6 0x620773fd441b06b41b67a0d2c88d0684137c763⟩
def b298:PLift (Impossible (0x220000000900008000000000000000000000,0x2228a2a268202200000000000000000000)):=⟨k 9 2 3 0xd5b3a8⟩
def b299:PLift (Impossible (0x20000000900008000200000000000000000,0x202228a2a268202200000000000000000000)):=⟨k 9 4 7 0xc48df67d250d7f2457682a0d3⟩
def b300:PLift (Impossible (0x20000000900008000000000000000000000,0x202228a2a268202200200000000000000000)):=⟨k 9 7 10 0x94a81a0c99f540975e507032d7d002064aa47bcc598e45bc169c9469b5d29d0d065afa251ef35664a00687435eb8544a38ae52995182d864f305bc73aeca8f49d2e96ad9d479592d05d9635035953⟩
def b301:PLift (Impossible (0x200000000900028000000000000000000000,0x22228a2a268200000000000000000000000)):=⟨k 9 6 8 0x52609b962dfac44282a1c86c81d4f6306f0c098264b8a0b6a4329b2a8120353a288d7c302683⟩
def b302:PLift (Impossible (0x2000000000900028000000000000000000000,0x222228a2a268200000000000000000000000)):=⟨k 9 6 9 0x8df0540c3a39ae7261d28e168705b9504699383e6e5ecd16e33559c50e40b9f339a54d07c984b93731c8175a1cb57bcd54029d59c2d8ae12dc2a7a3⟩
def b303:PLift (Impossible (0x900028000000000000000000000,0x2222228a2a268200000000000000000000000)):=⟨k 9 5 10 0x3674944e409c7d235aa3d2639022d3a20ab2a9ce809a0e52010fab56944d18d3⟩
def b304:PLift (Impossible (0x200000080900008200000000000000000000,0x22228a2a268220000000000000000000000)):=⟨k 9 6 11 0xab4af04e8f1c283735a4006e5fad5187a4ccf3a5aa30f40920d8f32bba3e1ad559c46a3⟩
def b305:PLift (Impossible (0x200000000900008200000000000000000000,0x22228aaa268220000000000000000000000)):=⟨k 9 6 9 0x268035bc30662f8b1cacad00ad5902301d272a8f59a23b1eaef744917d057236ce2ce401351d2d2ad09e068560cf820d2e1edaac0bb2f9f602b0cbd2aacf82808d4683⟩
def b306:PLift (Impossible (0x200000000900008000000000000000000000,0x22228a2a268220200000000000000000000)):=⟨k 9 6 11 0x2571305ad037c48df63a50270f46d9f05076f0817b22d3d7646b646a395000df82363158a115835b408ac3d74b65d29a81391a8f466b673a009547660b79b811eba9b65c10d3⟩
def b307:PLift (Impossible (0x900008000000000000000000000,0x222228a2a268220000000000000000000000)):=⟨k 9 6 11 0x21ae721a2319a845be09cbf023418034bb0755973c2f9f85da446a315ab51559301c10e5e30adccebb0ca2784d0163d2fd4e80672b324f93e7933949168d8d47a3⟩
def b308:PLift (Impossible (0x21100180008000000000000000000000,0x208a2aa68200000000000000000000000)):=⟨k 9 6 12 0xb78f8e0aa072b52260ce49a98a4324887ea0340b1af12bc12ed58352935f8d5e324ab176c810d1ede52cbabf8bd48bbcb57d783⟩
def b309:PLift (Impossible (0x21000180088000000000000000000000,0x208b2aa68200000000000000000000000)):=⟨k 9 6 10 0x1a50e9dc576ab869c250418abe76ace83ae3d78922ed9fae8f54ecbbcc8f3325805b9ac0dab⟩
def b310:PLift (Impossible (0x21000180008000000000000000000000,0x208b2aa68280000000000000000000000)):=⟨k 9 6 10 0x2129342b89335ba71491a68e82c66b831ae336c461aed50c06edff4c5c0cb6a1e322cc89b5f5a3ac92e08e779dacab⟩
def b311:PLift (Impossible (0x60001180008000000000000000000000,0x209a2aa68200000000000000000000000)):=⟨k 9 5 10 0x35aa5942fd51663487d19681080c30070cd688a5ef2a5800a60a10bba9033⟩
def b312:PLift (Impossible (0x20101180008000000000000000000000,0x249a2aa68200000000000000000000000)):=⟨k 9 5 7 0x4cd06f63b2041caaf936722ce69032ce6d1e64838b⟩
def b313:PLift (Impossible (0x20001180008000000000000000000000,0x249b2aa68200000000000000000000000)):=⟨k 9 6 10 0x3209e22acb80996734e6870c69cd526432e7297aca05a40f9870cb2daa40042a3b958734614e33941c353e6679701423b2a31f0abb18ae5e7c022bd1ca02d1833⟩
def b314:PLift (Impossible (0x60004180008000000000000000000000,0x209a2ba68200000000000000000000000)):=⟨k 9 7 11 0x52504006068cc89373ada236a06892cb3a0429723ccf10d5b9be508424b95a450313002b125929743249a9702b249b099d9754a8980d41aeccd5c992a3322dd448a503850aa24021a9395b47be43bc97eb445e60b57907a219603⟩
def b315:PLift (Impossible (0x200060400180008000000000000000000000,0x209a2fa68200000000000000000000000)):=⟨k 9 5 9 0x464536cc06b04672a7c6a4e4d31623472e1daf913543⟩
def b316:PLift (Impossible (0x60400180108000000000000000000000,0x200209a2fa68200000000000000000000000)):=⟨k 9 4 6 0xb1cc6ed779a2da4e7d66a6403⟩
def b317:PLift (Impossible (0x60400180008000000000000000000000,0x200209a2fa68300000000000000000000000)):=⟨k 9 7 12 0x6b094e393d4fd10d195b686a74647dbca5346316eceb6a3341a509430693f64b24630826735cba3082118bfaba6436c91ca7893daf40e7e5ea58fc3d1093eb0ac5566ed603489e26830fe88b⟩
def b318:PLift (Impossible (0x60100180008000000000000000000000,0x209e2fa68200000000000000000000000)):=⟨k 9 6 10 0xc4a739335b56cd8649357ae1f19bb37541744285d3aca3592183bca97f58570f77ba35665c8424b22f97974433dac4c110c1c2428703⟩
def b319:PLift (Impossible (0x60000180008000000000000000000000,0x209f2fa68200000000000000000000000)):=⟨k 9 6 10 0xdb2bcd1301b64a5c6d7235231786ce569178dbc972133a2253e4d100665e64388cc4ed7c9464734a5e54b22f26af289d87c7dabc4e7935c965c344d5badba05116260624feb⟩
def b320:PLift (Impossible (0x1020100180008000000000000000000000,0x249a2ba68200000000000000000000000)):=⟨k 9 6 12 0x7cd0e29391780c266bafe57661403669a903c1d5609520671b636cd71b5ab3e42d7643d5dd2cb8da200ea46199719abd4b0e45fa48ae808f8238b⟩
def b321:PLift (Impossible (0x1020010180008000000000000000000000,0x249b2ba68200000000000000000000000)):=⟨k 9 6 10 0x11acd65c9a93dc9178e0ad9003a9b1dd09de66a1449ed6035a98f1a40ccb249b0cb0e8a4cc06853d1cada5c965a267b5623⟩
def b322:PLift (Impossible (0x1020000180008000000000000000000000,0x249b3ba68200000000000000000000000)):=⟨k 9 6 8 0x321dc46a30f9cab0c5b2d26b97a2e14d588dd60b927cdad140f526b34ca0609edcad1439dd68f92558d3⟩
def b323:PLift (Impossible (0x20080181008000000000000000000000,0x1249a2ba68200000000000000000000000)):=⟨k 9 5 8 0xbcbb70cc53ecdd3ac9b02ba57ad22287384bb2461d87977503⟩
def b324:PLift (Impossible (0x20000181008000000000000000000000,0x1249aaba68200000000000000000000000)):=⟨k 9 7 11 0x1d6c2c789113da95a03c4e509339a2186f9b3c48c10603516c8898039a1c46086190d162ba280d14eb153e080e58c1217e0f160f614a42eb855968384d77858b07068c06d0e07c3⟩
def b325:PLift (Impossible (0x20000180008000000000000000000000,0x1249a2ba69200000000000000000000000)):=⟨k 9 5 8 0x3db35e9262704789720edba1962340653985373⟩
def b326:PLift (Impossible (0x2000080180028000000000000000000000,0x228a2aa68200000000000000000000000)):=⟨k 9 6 9 0x139d2400be1032b9625d2d73b9fa40cdf36b79c2f55af236d5117c34cbd5a6eb69b138d46f354fa3⟩
def b327:PLift (Impossible (0x2000080180008000000000000000000000,0x228a2aa68220000000000000000000000)):=⟨k 9 6 10 0x29500ac31ce8cb20ac39a62901a7b936da3c0409c51a56ab042a626bb0d1125039d1d9615f0db3dd92180e5ebbcbb1815305be1438e01f3⟩
def b328:PLift (Impossible (0x2000010180008000000000000000000000,0x228aaaa68200000000000000000000000)):=⟨k 9 6 11 0x44850a9f2149895cd39f4033ead3f156bad1df19eac1207e1b971903c2cd42b8e4b2caf7a222859bdc66ce7682d9734d3ad729f30ac6b⟩
def b329:PLift (Impossible (0x2000040180028000000000000000000000,0x228abaa68200000000000000000000000)):=⟨k 9 6 11 0x9c2ba6532706ce1418f961d5b530cb14539528c68eae4b84a8c798e3b87ce8d468a1ce3e16d0d31ed94acc5a576a8f4603⟩
def b330:PLift (Impossible (0x2000040180008020000000000000000000,0x228abaa68220000000000000000000000)):=⟨k 9 6 8 0xaa502d04a1fd8ad616de8251533db1505e3553c3fbcd54bb2c92ecc470a0ddab9a89d46e3⟩
def b331:PLift (Impossible (0x2000040182008000000000000000000000,0x228abaa68220020000000000000000000)):=⟨k 9 5 8 0x4352fb62aa52d8a39da15a64d578e432b675b457e94d3384ecb⟩
def b332:PLift (Impossible (0x2000040180008200000000000000000000,0x228abaa6a220020000000000000000000)):=⟨k 9 6 9 0x296c50ab0f1a0c146a9c2b4734c5636ea91ee06d1e4f929b163b6830e368511131468ecb357a1b76a3664b00a12b⟩
def b333:PLift (Impossible (0x2000040180008000000000000000000000,0x228abaa6a220220000000000000000000)):=⟨k 9 5 8 0x55bc3ef13c8dae4830e9b3e0bd1864f688ecf8ade6b13e756cfb6417a330c3⟩
def b334:PLift (Impossible (0x200010018000a000000000000000000000,0x228afaa68200000000000000000000000)):=⟨k 9 5 8 0xd1b8b8122d62a222b1561b66cf62ed2a7ac910d7a3⟩
def b335:PLift (Impossible (0x2000100182008000000000000000000000,0x228afaa68202000000000000000000000)):=⟨k 9 5 8 0x764b24cf3aae14072c0634c9d115937455e09c2723535e5970a56a3⟩
def b336:PLift (Impossible (0x2000100180028000000000000000000000,0x228afaa6a202000000000000000000000)):=⟨k 9 6 12 0x45178838c7ecd81e101dcb45722f24f648700635f24b987f96659300b984d238c1de70133aad3374aa252e7c5c6d2e55116a3⟩
def b337:PLift (Impossible (0x2000100180008000000000000000000000,0x228afaa6a222000000000000000000000)):=⟨k 9 6 12 0x2a5863a14e82698e4cf41b2a0731793ea223db65425362c16830db20bc7a8f4765a281dcf1a8592fd5469594dee02d96072cf520e6691392c90497aaeddc5908519f3⟩
def b338:PLift (Impossible (0x2000001180008000000000000000000000,0x228bfaa68200000000000000000000000)):=⟨k 9 6 10 0x6367ea46b4093b4854d7b4e53eaa88acb719f216a9ce345c9ac53079bec8f85c8c8d76936e09126ab400a4b955cd7a310a3⟩
def b339:PLift (Impossible (0x2000000180008000000000000000000000,0x228bfba68200000000000000000000000)):=⟨k 9 6 10 0xed4be295245f4625d92e42a25236a734bd5365b8f193bb1c72a55960b159f385f315829ed4ad28c48344896ab74357aa22b2e6b⟩
def b340:PLift (Impossible (0x80000180028000000000000000000000,0x2228a2aa68200000000000000000000000)):=⟨k 9 6 10 0x66a52b68d1911301a24e3b4c227920391a374b97a9e1a146337820e2b7485152ac3e31f2346967362906c34c910029df2c2c6dc4ca1f8703⟩
def b341:PLift (Impossible (0x80000182008000000000000000000000,0x2228a2aa68220000000000000000000000)):=⟨k 9 5 8 0xca660b25dce9e8059b0dd3e195476792d5095e88ae936751c12fa4b0b6703⟩
def b342:PLift (Impossible (0x20080000180008000000000000000000000,0x2228a2aa6a220000000000000000000000)):=⟨k 9 6 9 0x12d8d438d78910871bf8788d033840f1e3006f0a68851069724bd2f93e7910dfc706c6a1c6b81a2c614c4f0c9a35924b99568d2c2b⟩
def b343:PLift (Impossible (0x80000180008000000000000000000000,0x22228a2aa6a220000000000000000000000)):=⟨k 9 5 7 0x10b656be58aeca1d1a93a676ad7154bc34703⟩
def b344:PLift (Impossible (0x20080000018000a000000000000000000000,0x22a8a2aa68200000000000000000000000)):=⟨k 9 6 10 0x1d2a0694a345173b01aa78add33ca28a61eabd0a89b6fbccd9e714e9a1b569b5f2a3e09cfe98a698e4e91ae8e398ac168d76e58a2e69c28deddec2e7872a2451db3⟩
def b345:PLift (Impossible (0x2080000018000a000000000000000000000,0x2022a8a2aa68200000000000000000000000)):=⟨k 9 6 8 0xe4f969ebb78ee5d28d7c941be5e9e9b4e9cb166d979b8701a5c0d81b34fe96434e06f28b3b1a0db2d9b1eac569663⟩
def b346:PLift (Impossible (0x80000018000a000000000000000000000,0x2222a8a2aa68200000000000000000000000)):=⟨k 9 6 11 0x1b2a0c1a5394483058aef34a37b95b382eb2e7fa5212d3c16a1d0849fa31924399ed338539da9c6e635b66c6cb3def345a719283850a589db65858b335715ce294723⟩
def b347:PLift (Impossible (0x801000182008000000000000000000000,0x22a8a2aa68202000000000000000000000)):=⟨k 9 6 9 0x69ac870c5e5069cd96c21c95c7aa87daf82b35543c37ada83cb250e6622baca5e6362844f832448c6d00703⟩
def b348:PLift (Impossible (0x800000182008000000000000000000000,0x22a9a2aa68202000000000000000000000)):=⟨k 9 5 7 0x74c0d4e41c69ba6ef7498e9439f8e16f91de0c2c8d7e1b96a36021cb203858014c6b⟩
def b349:PLift (Impossible (0x200800000180028000000000000000000000,0x22a8a2aa6a202000000000000000000000)):=⟨k 9 4 6 0x2384396a4970e193da8a2c6dc⟩
def b350:PLift (Impossible (0x800000180028000000000000000000000,0x2022a8a2aa6a202000000000000000000000)):=⟨k 9 7 11 0x14a34509b6d774b834c5d07016eb79b2a73518b355a5c2538b3567ca34e51a55305be15680f3f0fb36329a5c0e61e45a58b34da835eb6212d1664b46a0b566c39cb29169769c6e095e11796f3619b291073ca653a31a8e2b⟩
def b351:PLift (Impossible (0x800000180008000000000000000000000,0x22a8a2aa6a222000000000000000000000)):=⟨k 9 7 10 0x94abde5286855f545713104ee9cd31660c120566e9d28adb2e4dc21ae493fc1558c94172496d4e1aa6412c80a4d3f1a7545f4c16a56a3dc8e619bd6aa72eb6e426790ddeae9b9f4ed2f5a5ee92b1a703⟩
def b352:PLift (Impossible (0x200000000180008000000000000000000000,0x2aa8a2aa68200000000000000000000000)):=⟨k 9 5 8 0x66c5765e9c6395563dcb3e64a742445038d552b3e1cdd501b96c3⟩
def b353:PLift (Impossible (0x21000000180008000000000000000000000,0x202aa8a2aa68200000000000000000000000)):=⟨k 9 5 9 0x25a9a6329ce2cd58aa2de7bdd65070a99298ba0e0577bddbc52e365e055fd5c62cd01f3⟩
def b354:PLift (Impossible (0x20000000180008000000000000000000000,0x203aa8a2aa68200000000000000000000000)):=⟨k 9 6 10 0x42c1184089c3c00334ff1358cdca16f9b72ae90661c629552e03701a58a7c68376babd920c2b6506001480f19f3⟩
def b355:PLift (Impossible (0x180008000000000000000000000,0x222aa8a2aa68200000000000000000000000)):=⟨k 9 6 10 0x4a60900e4af324383048142568a9d10db0bc351a0e6b8ad974ff0aae592b91314759de27019cde399be2b05aaaa33e723⟩
def b356:PLift (Impossible (0x8200c0100008000000000000000000000,0x208a2aae8200000000000000000000000)):=⟨k 9 6 9 0x1f3756405b75e386432dbaec6a364baed1667465a2c22605c271719e5aa6b21d673bc90293922c8bce68b8528d22f197582d13dd797a61990e0b⟩
def b357:PLift (Impossible (0x800000200c0100008000000000000000000000,0xa08a2aae8200000000000000000000000)):=⟨k 9 6 13 0x18d6e51c990b61975e08696eb92629f0e089b900db2a3bac84e7392ef3598c06cd1500d9140cb59ae33a75910d7a73171c266b1670b5cbc31caefece0e1337b0e0b⟩
def b358:PLift (Impossible (0x200c0100088000000000000000000000,0x80000a08a2aae8200000000000000000000000)):=⟨k 9 6 10 0xe58a54d13d18ecf54893045bc5f89ec95640c6d5c263909faf329dd4b91a25b40125cbc18a43ce78ba96a113524267927c8368b7ae0be590e3⟩
def b359:PLift (Impossible (0x200c0101008000000000000000000000,0x80000a08a2aae8280000000000000000000000)):=⟨k 9 6 11 0x3668b699e8f82b699c87958207070755a4c53f9eaa211395a45f95c7f583070110070a1217ae298166a79ae00c39c2428b6fd5d3f2d1c00b14eeb⟩
def b360:PLift (Impossible (0x200c0100008000000000000000000000,0x80000a08a2aae9280000000000000000000000)):=⟨k 9 6 8 0xeadb6862b2385a2b95813165b68483cb1674dd485d4160b45459d2c5239d2b8d8625af2e1b3c926a4d12ec790937accb⟩
def b361:PLift (Impossible (0x1120080100008000000000000000000000,0x208a6aae8200000000000000000000000)):=⟨k 9 5 8 0xdcb97dcda6ab426093aecb6330cf6b8db5484c8197636e6a73a211c3c5ab87aacab⟩
def b362:PLift (Impossible (0x1020081100008000000000000000000000,0x308a6aae8200000000000000000000000)):=⟨k 9 4 5 0xb9e088509955b049a9f7e2ccb⟩
def b363:PLift (Impossible (0x3020080100008000000000000000000000,0x308a6bae8200000000000000000000000)):=⟨k 9 6 9 0x428202ab6492231b5591cc6c5019a13048b8a4b9595709cf95cf45ae66bc198da279b0504cb681ce9bed229accb⟩
def b364:PLift (Impossible (0x1020080100018000000000000000000000,0x2308a6bae8200000000000000000000000)):=⟨k 9 4 6 0x8931098b8551105f15170a4c99a0ce4b⟩
def b365:PLift (Impossible (0x41020080100008000000000000000000000,0x2308a6bae8210000000000000000000000)):=⟨k 9 6 9 0x3d6eff50e6e93e6aa23d513da9f30e3d305b5e175870f845c25c5930d63a8660ba2d183d181b0827234490474f2b⟩
def b366:PLift (Impossible (0x1020080100008000000000000000000000,0x42308a6bae8210000000000000000000000)):=⟨k 9 6 11 0x7242bfe59324f41e08db87c3668926e14c00a74019968ab90a1d68c1fd6ab55979456932e4b0717a8570660e282c8b⟩
def b367:PLift (Impossible (0x2008110000c000000000000000000000,0x1208a6aae8200000000000000000000000)):=⟨k 9 5 10 0xd48272f86b63ac9d70b44a2eb33555825cfb204ea0463ecc170155841f410f8b⟩
def b368:PLift (Impossible (0x120081100008000000000000000000000,0x1208a6aae8204000000000000000000000)):=⟨k 9 4 5 0xccda76f2e68853b205c5957b983c8293⟩
def b369:PLift (Impossible (0x20000020081100008000000000000000000000,0x1308a6aae8204000000000000000000000)):=⟨k 9 6 10 0xaf7d9093072e6cf042824f2b46d202ea49d660641d2636ac140b44e885654988dbae0b⟩
def b370:PLift (Impossible (0x1000000020081100008000000000000000000000,0x20001308a6aae8204000000000000000000000)):=⟨k 9 6 10 0x1d923996d4df37cd968610bee14f52634998538117d9759a03e18430a5576939a43e06cc3255c3cb⟩
def b371:PLift (Impossible (0x20081100008000000000000000000000,0x1020001308a6aae8204000000000000000000000)):=⟨k 9 6 10 0x602977cf1e45c33505aacab06e8f27921c168eb245c33db0346e813c721932ab6bcfb32a04a4f84ad5089ba7410c66dd727c949c160f1cc7c9e4d3384c17570931c0e8b⟩
def b372:PLift (Impossible (0x200020080100008000000000000000000000,0x1208a6bae8200000000000000000000000)):=⟨k 9 7 11 0x113c932c0f0a9029ee5544997a25ab31aaa2d588d172f820e68f15d64345a2aa7265eaa3baf29ce0909a2c46fb6ab0e535c9554599073b1bed8629c265f543649958601b5f09b0c2a59b725967b6861e28a6d969368b0afcb⟩
def b373:PLift (Impossible (0x20080104008000000000000000000000,0x201208a6bae8200000000000000000000000)):=⟨k 9 4 5 0x2375faa12222994db3c4a882b⟩
def b374:PLift (Impossible (0x20080100008000000000000000000000,0x201208a6baec200000000000000000000000)):=⟨k 9 6 13 0x210a583291aac60c912b2825141722131588e9693f19a11475ca739c521565044c53e198d92e0bbf13e50bd8c022d9f070e2805fa428796784853320e6896d32f8aeb⟩
def b375:PLift (Impossible (0xa000080100028000000000000000000000,0x228a2aae8200000000000000000000000)):=⟨k 9 6 10 0x55b6073b5fd2a22b81b04f5c730da242cc89086dc1d5c2540cec70e947bc52d795b84f580e568375a5d5aa5fd922deba550243cb26e3⟩
def b376:PLift (Impossible (0x3000080100028000000000000000000000,0x8228a2aae8200000000000000000000000)):=⟨k 9 6 8 0xb98787756b87e3be6ebeac9699eb42a09ac089858962b70f1e5ad538ed4ab0668b838e89326bf0b45451ee635a603⟩
def b377:PLift (Impossible (0x8002001080100028000000000000000000000,0x9228a2aae8200000000000000000000000)):=⟨k 9 5 10 0xeb48b8b0617851e66584548a45a9aa4278454e3⟩
def b378:PLift (Impossible (0x8000002001080100028000000000000000000000,0x8009228a2aae8200000000000000000000000)):=⟨k 9 5 8 0x16d225d60c2748032e126dcab54c52e889a3⟩
def b379:PLift (Impossible (0x2001080100028000000000000000000000,0x8008009228a2aae8200000000000000000000000)):=⟨k 9 7 12 0x169c04b4c8ab0a499063c72121c32daeac5838418cba159c9329ac765a0acc86e365e2bbc5387d8c8992daab0db5ef32df308960cc2ed688dbb82adb6e02270d46c9775a66db64644d18b3⟩
def b380:PLift (Impossible (0x2000081100028000000000000000000000,0x9229a2aae8200000000000000000000000)):=⟨k 9 6 14 0x248e4c15b245af744c20e7420da4386445db2b60b61d8e10db24c8842569d374aaad33180df22b48983b4b0e96a1155499518c4b⟩
def b381:PLift (Impossible (0x20000c0100028000000000000000000000,0x9229a2bae8200000000000000000000000)):=⟨k 9 6 11 0x14b07981652f50ad6a1b129c7379a6c42e5b5784311a240c4c82c5f56bb6eb47059861ae7afb49131fa879632261b742ed826182486b7304b0c4bd4d503371da47944d3c270b3003⟩
def b382:PLift (Impossible (0x2000080100028000000000000000000000,0x9229a6bae8200000000000000000000000)):=⟨k 9 4 5 0x1940ecb63eab51e75033⟩
def b383:PLift (Impossible (0x8000002000080100008020000000000000000000,0x228a2aae8220000000000000000000000)):=⟨k 9 6 11 0xd1a8555c268e6a9ef1eb9c90d51bdf031ce911e4a1cb969096d3c5ea2b6276723486a9deb19b036ad56ed092c58e62b4291f292df02592d066e3⟩
def b384:PLift (Impossible (0x2002000080100008020000000000000000000,0x8000000228a2aae8220000000000000000000000)):=⟨k 9 6 11 0x5530e7f8508207a540cdda29c4f704c16a8dae5962c72e710c34e7a3589ea05166a4453e8daa6822b⟩
def b385:PLift (Impossible (0x42000080100008020000000000000000000,0x8002000228a2aae8220000000000000000000000)):=⟨k 9 5 8 0xaa1f236c9ab69c8d62c55c6aa22f6b9fd2234e744c305c3d4e822b⟩
def b386:PLift (Impossible (0x2000080100008020000000000000000000,0x8002040228a2aae8220000000000000000000000)):=⟨k 9 6 9 0xe905ad582d61ea53bd071ba6731423710066ed18a002d814325be2bbc5654f39e8d16626380e0d6cfe3d5757063e506f0372c72f7b841d33⟩
def b387:PLift (Impossible (0x22000080100008200000000000000000000,0x228a2aae8220020000000000000000000)):=⟨k 9 7 16 0x12aa7722147a70f6eaa72082cedf31307c397b31c9125458e590da7d376905a28918e816da629f4789825b69115430a3a2d720b7c5eec9f788feee0527305a1d965349841c886e4ea8cd44e28d2b0c9853901572d0b⟩
def b388:PLift (Impossible (0x2800080100008200000000000000000000,0x20228a2aae8220020000000000000000000)):=⟨k 9 6 10 0xd4f10370db6351b80125ce206643a50179a66021f8ed22b648408802cb95a95facf727d41383cf4b2c90911406e336d668f4c50316533a1a336062c566a3⟩
def b389:PLift (Impossible (0x2000080100808200000000000000000000,0x20a28a2aae8220020000000000000000000)):=⟨k 9 5 7 0x62f6c9cf5039b3d8ba504837ba5182da07412ec98e5eb⟩
def b390:PLift (Impossible (0x2000080100008200000000000000000000,0x20a28a2aae8a20020000000000000000000)):=⟨k 9 6 10 0x6d7a5307360aba3c1066d1d3939d2f52ad20660b4c0962a9c51d96c5da95e549aeab748aacb9551da95fa562d2db686a3b2629d23daa362c16e9287ad2b⟩
def b391:PLift (Impossible (0x2200008010000a000000000000000000000,0x228a2aae8220220000000000000000000)):=⟨k 9 5 9 0x1895066e104152cbac95f09a22bf09d674f50e454c475341af4858ad1669ef3547a3⟩
def b392:PLift (Impossible (0x200008010080a000000000000000000000,0x20228a2aae8220220000000000000000000)):=⟨k 9 5 9 0xf95e5e6060da917d58cb20312f18a9d20fa278196ad468353bd03a4083da9e9cb⟩
def b393:PLift (Impossible (0x200008010000a000000000000000000000,0x20228a2aae8a20220000000000000000000)):=⟨k 9 7 13 0xb9c2ef4caa4e054c111ba4d446f45480c5927c907ba4af83e0596d41b40e25d40cf383d7242cb05ab5115ae5e6a8a1c107315bd63ce1e3910008d21c24d5d9c27a98f2cb4bfdaeddaac947a3⟩
def b394:PLift (Impossible (0x3000080100008000000000000000000000,0x228a2aae8222220000000000000000000)):=⟨k 9 5 6 0x11e02a2af58f3fcc065af5a57f980f485ba4aba6509eb10c3⟩
def b395:PLift (Impossible (0x20000c0100008000000000000000000000,0x1228a2aae8222220000000000000000000)):=⟨k 9 6 10 0x18924880079aa609407bbd6f34192296448407a37cd062557161d3d3a782fd2f5a57fb70bd4d4a2a78bdcafe5a34cbd6c3⟩
def b396:PLift (Impossible (0x2001080100008000000000000000000000,0x1228a6aae8222220000000000000000000)):=⟨k 9 6 10 0x3a4162b19b5b594a8c7158f33536ebc8786444ad523df86b140d96bd685c4d8074951674bd5b24d80cd1a27a354b150c23d44d7cd0167a3acaedc055ae639d12b98830c3⟩
def b397:PLift (Impossible (0x2000080100008000000000000000000000,0x1229a6aae8222220000000000000000000)):=⟨k 9 6 9 0xca3c03b28f2c6891e03375eaef344bc06ef9b196de18280e06ea47ebe15a1304b7542b1e2748bd08ce0b0c07e3⟩
def b398:PLift (Impossible (0x20000000081100028000000000000000000000,0x2228a2aae8200000000000000000000000)):=⟨k 9 6 9 0x46d25a5cf8aa895464be79f1d4c6758ad34b0c46a5f048301a6479c7fe6aba21cc5003564b70793d709aa0e7a3⟩
def b399:PLift (Impossible (0x20000001080100028800000000000000000000,0x2228a2bae8200000000000000000000000)):=⟨k 9 4 8 0x4ac0061f6a55da9d45003d43039a3⟩
def b400:PLift (Impossible (0x20000001080100028000000000000000000000,0x2228a2bae8200800000000000000000000)):=⟨k 9 6 11 0x4e1e6455a266d1ebc14d56c91e733f493100f2c99ed627e58243255e5bd3f4a0b2ec4d045be4e8987370b951860c5286cb7ab31a27908a68dab⟩
def b401:PLift (Impossible (0x20000000080100028000000000000000000000,0x2229a2bae8200000000000000000000000)):=⟨k 9 6 12 0x5a024740cd1a9aa05c2d8eea0cd96c2a1f8088c20b31d5be44f2105a375d11421c9ba4ac07a58289e29b26437c88a0b45eff2ba4439a5683⟩
def b402:PLift (Impossible (0x20000080100028020000000000000000000,0x20002228a2aae8200000000000000000000000)):=⟨k 9 6 13 0xf483005a80e185e7bd08836e158d46cae04f72d17822a0b9f8c36f0da7165d5589a0e737b457639c27caa7f02dea854f69ab⟩
def b403:PLift (Impossible (0x20000080100028000200000000000000000,0x20002228a2aae8200020000000000000000000)):=⟨k 9 6 11 0x32b50e473631cf8c12958e5abbae728a65af8d5bed4acab82e483c6d62b529ab461cd1f3e90654683cb05a836f7063⟩
def b404:PLift (Impossible (0x20000080104028000002000000000000000,0x20002228a2aae8200020200000000000000000)):=⟨k 9 5 7 0x2d3e721b47b52f08b4b81a2a7402c954d92c9627646a4a166a3⟩
def b405:PLift (Impossible (0x20000080100028000002000000000000000,0x20002228a2aaec200020200000000000000000)):=⟨k 9 6 11 0x85f094ca2780f02900e5a04cb528d944f01a7b9784ca0e19e9365526801a7f884f774cb539351b926473d564d0775c2bd2174f50e5e39992d2ee95a3a7f87250d5873⟩
def b406:PLift (Impossible (0x2000020000080100028000000000000000000000,0x20002228a2aae8200020202000000000000000)):=⟨k 9 6 10 0x33d4815497470ce954fa5e1c9173e0b91ba7da4cb8d0775b2bd12d402c82d1ed796435788ce4973acbd345177b68bb93c71ef3⟩
def b407:PLift (Impossible (0x20000080100028000000000000000000000,0x2020002228a2aae8200020202000000000000000)):=⟨k 9 6 9 0xb672e4f5ce74bcb9cb9417d9d9be5a0ff689ea1c18d32fb42f57096e1325be787346d592b8d0190ca840f5e93c9ae0c64af792d6bd2984f55a94f8445a3f2e698b3⟩
def b408:PLift (Impossible (0x2000000080100028020000000000000000000,0x20022228a2aae8200000000000000000000000)):=⟨k 9 5 9 0x7ca17ab8c4f73f53e3552228d57695589a0e72a1ab⟩
def b409:PLift (Impossible (0x200002000000080100028000000000000000000000,0x20022228a2aae8200020000000000000000000)):=⟨k 9 6 11 0x1cb5e2f8d3d4d0928723ce52e40ca679071b9acc97cac129d6a36982d30835827cd71cb9357c973d4256f58adb10dd33e5871b9a3⟩
def b410:PLift (Impossible (0x2002000000080100028000000000000000000000,0x200020022228a2aae8200020000000000000000000)):=⟨k 9 5 16 0x55b5c843cbfc39ae639b26c461e89875d50b608e861cf0be10b22396eb488e1ef41e8⟩
def b411:PLift (Impossible (0x2000000080100028000000000000000000000,0x202020022228a2aae8200020000000000000000000)):=⟨k 9 6 10 0x4e541007c39705d973d4767abd6e0b58b9cc1eabb495e8d569d28ea9cb97a2d769cd56aadead2c53e3ac8710629f08156c17b7a160d6e38dcb5551d93⟩
def b412:PLift (Impossible (0x80100028000000000000000000000,0x22022228a2aae8200000000000000000000000)):=⟨k 9 4 5 0x12d2deacf6e8c9532c482d1ab3⟩
def b413:PLift (Impossible (0x201000080102008000000000000000000000,0x2228a2aae8220000000000000000000000)):=⟨k 9 6 11 0xf6c2a978b2ed41b8053c7bbd7c9ba359ef95741cb26e9510c1f1c8a00deb4acd78bf245a1613485aa97e2d4ca0b86f8dca08b14dabc1b741c4af4799412464846b3dc9f256c3⟩
def b414:PLift (Impossible (0x200000080103008000000000000000000000,0x3228a2aae8220000000000000000000000)):=⟨k 9 6 9 0xe5d23ceac18f7fe614ac0ec5ca4101a5f15a290df0d565aa52b61f26cfe392d5e0dba0e257a3⟩
def b415:PLift (Impossible (0x200001080102008000000000000000000000,0x3228a2aae9220000000000000000000000)):=⟨k 9 7 13 0x7c808bd17ac94045e8b1765daf903d583273e44cc02168b5f953962e7b72b45abea684c38521e2c3855b275932b0e1abd1d28022e832978e5c785cb5e1a265aade2721938d2b⟩
def b416:PLift (Impossible (0x200000080102008000000000000000000000,0x3229a2aae9220000000000000000000000)):=⟨k 9 5 9 0x51117e240c30c18bc7bc28592c52564ac30184d442915e64830fabac90a50e7a3⟩
def b417:PLift (Impossible (0x20000001080102008000000000000000000000,0x202228a2aae8220000000000000000000000)):=⟨k 9 5 10 0x948fec82ad32e7292da83004bb790ccb14904055fa786bb48802bb9d103d07219a3⟩
def b418:PLift (Impossible (0x200000000c0102008000000000000000000000,0x202229a2aae8220000000000000000000000)):=⟨k 9 6 11 0x76fd291107ba5212e5862b42b184c43b0066234924cf00adb2eb30c0e256c10bab2da414bfe4ab04cb1003⟩
def b419:PLift (Impossible (0x20000000080102008000000000000000000000,0x202229a6aae8220000000000000000000000)):=⟨k 9 6 9 0x18a278a419a087cb8c11a4cf13aff220075952e090a08cabab4499d7f0f3243cf29a2b6abf21187347e3⟩
def b420:PLift (Impossible (0x20000080102008000200000000000000000,0x20202228a2aae8220000000000000000000000)):=⟨k 9 5 9 0x46d261a50ea3c7abd18a8347f0b382e495e83d1d4c166bc165596935cfa10b⟩
def b421:PLift (Impossible (0x2000008010200a000000000000000000000,0x20202228a2aae8220000200000000000000000)):=⟨k 9 4 7 0xaccd7ca16e0b686b20b5531a0⟩
def b422:PLift (Impossible (0x20000080102008000002000000000000000,0x20202228a2aae8222000200000000000000000)):=⟨k 9 5 8 0x56c2a8ea1664b5e6a8dc933a1077bb1cb95efc9f60b74906b3b4830069ef354743⟩
def b423:PLift (Impossible (0x20000080102008000000000000000000000,0x20202228a2aae8222000202000000000000000)):=⟨k 9 5 7 0xa99c57aa0b91b426ba660ba0ec6d082d59ba5c2175066b8100a209f64b5450e698b3⟩
def b424:PLift (Impossible (0x800080102008000000000000000000000,0x20222228a2aae8220000000000000000000000)):=⟨k 9 6 10 0x179f3dab96813be644bcf6ba4ba6e071cbb27d96e071cf0ac55cf5055d00ad73d4204e723e4b2d20ab0482fc62a4039043a413967b60883a5ac451ab3⟩
def b425:PLift (Impossible (0x80102008000000000000000000000,0x20222a28a2aae8220000000000000000000000)):=⟨k 9 6 10 0x1ca942350b13c01d1a569c12989e959bcd1cb9256c4ab4e9c90bbc82d42d39c8f86a1e7b6c909298b9cb91d1eb4cc8fab95560cd16e33559a5683⟩
def b426:PLift (Impossible (0x2000008010000a020000000000000000000,0x2228a2aaea220000000000000000000000)):=⟨k 9 5 6 0x4b5c8b80b546160a9fc3970c960b8e7598a5045623⟩
def b427:PLift (Impossible (0x2000008010080a000000000000000000000,0x2228a2aaea220020000000000000000000)):=⟨k 9 6 8 0x6dad4f28159038978c128b5364953c271a5ea70816c3703678e32facb562cd46296a4ef41cb⟩
def b428:PLift (Impossible (0x2000008010000a000020000000000000000,0x2228a2aaeaa20020000000000000000000)):=⟨k 9 6 12 0xc3b298e6e0c18df3c85ad860a00f41d40cc6f9e8306c32902853dc90eac12272a70758978e6689e0c2bfcb4bac914d0bba44e32b85c26af13161b51aad124d4e741cb⟩
def b429:PLift (Impossible (0x2000008010000a000000000800000000000,0x2228a2aaeaa20020020000000000000000)):=⟨k 9 6 9 0x1c9b3b535306bd3c9af4cbcc1b3e27db4425aa57a0e95a926b50b351f829a54d2fcb648a546b364c139cc5623⟩
def b430:PLift (Impossible (0x2000008010000a000000000000000000000,0x2228a2aaeaa20020020000800000000000)):=⟨k 9 7 12 0x21a27d8f25205b4aa380d5a0d460a5cff08272a103d7a4d7263729b52899592dd79b76beac511ecc629d581bed0cd16242dd47e31257f0c241bcd2afa5a979723496125c6a78e2b11cd3⟩
def b431:PLift (Impossible (0x80008010000a000000000000000000000,0x22228a2aaea220000000000000000000000)):=⟨k 9 5 7 0x2a91d56c7abe5f27c8d883b553c8396aa47b1e4a3⟩
def b432:PLift (Impossible (0x8010000a000000000000000000000,0x22a28a2aaea220000000000000000000000)):=⟨k 9 6 10 0x1ab42d2e4820940798ad1ee77da8f7ead0023c039d751566b54d78f751c56a93a2a72849de57b95960b4f9b160a15d54ebeaf49d157e90628064c51b2da09c72d0b⟩
def b433:PLift (Impossible (0x200800080100008200000000000000000000,0x2228a2aaea222000000000000000000000)):=⟨k 9 5 11 0x93eaa5439e170012a3e751a4deb0495ea219ce6c00bac9413e752b2c46dc⟩
def b434:PLift (Impossible (0x200000080100808200000000000000000000,0x2a28a2aaea222000000000000000000000)):=⟨k 9 4 6 0x856a949564348f6aaa51c24b9e3⟩
def b435:PLift (Impossible (0x200000080100008200000000000000000000,0x2a28a2aaeaa22000000000000000000000)):=⟨k 9 6 10 0x156e90ab0e72bb4a9cf9dd4e511e6394adeb55a01af5249a44a5e2cb4540312b4ca928f07cd8b8482d06289e765ec6953a5a54b2c4fb399e6543e6c99ee9c6a2a256c3⟩
def b436:PLift (Impossible (0x80100008220000000000000000000,0x202228a2aaea222000000000000000000000)):=⟨k 9 6 10 0x12440eea5b522d4b1fe2f2e854f1ca7f8bcd49534ae798a5cfd2f093529469cc52e5a543⟩
def b437:PLift (Impossible (0x80100008200002000000000000000,0x202228a2aaea222020000000000000000000)):=⟨k 9 5 10 0x4aa0869705aa105d795a9a09c4af06a163921a5ecbd5416423⟩
def b438:PLift (Impossible (0x80100008200200000000000000000,0x202228a2aaea222020002000000000000000)):=⟨k 9 5 9 0x5e5a9099556e97e1c9043325be056b968145d64b35d26c1596234541648463⟩
def b439:PLift (Impossible (0x80100008200000000000000000000,0x202228a2aaea222020202000000000000000)):=⟨k 9 7 12 0x4cde52f5660b72816d07ac412da29ef94220bd5a063d5d5ca4a9e68384ae502e6ebb9219cf32531ea68a7be56397241e0462cc728016e8410cc12a4552545ab05a0bac333dc7283451795a22cd582d008d59cd3⟩
def b440:PLift (Impossible (0xc0100008000000000000000000000,0x2228a2aaea222200000000000000000000)):=⟨k 9 4 5 0x41a5c52f092e196292ae430b⟩
def b441:PLift (Impossible (0x1000080100008000000000000000000000,0x2228a6aaea222200000000000000000000)):=⟨k 9 5 9 0x4a4035fea823895b2f052d17808f5d67ea9cd1786151643f0093733cf688c4b⟩
def b442:PLift (Impossible (0x81100008000000000000000000000,0x3228a6aaea222200000000000000000000)):=⟨k 9 5 10 0x29a29506cc46f97c5604fc296f9296ac524c9a7d70e2ccbdcfd1ed32d93c5973⟩
def b443:PLift (Impossible (0x80100008000000000000000000000,0x3228a6baea222200000000000000000000)):=⟨k 9 7 15 0x3c7f488d14b9852945e095b291714ed4ead327dd388e801964b35ec9db578d588f861797ab296accf4501d17364911008f0ac7eadb49927fac0e2ccb09bc45ce1ebf0bf5e1b25af1190ed2f45c9521449c11ca903185896a3⟩
def b444:PLift (Impossible (0x20010100808000000000000000000000,0x208aaaae8200000000000000000000000)):=⟨k 9 6 12 0xa6c77128a4240581476ac168b9300b84fde158dee98e79f2444e0fd4064c84a9010d689c39306b46e580d6a0a1dbf96ae682b460942f47c5f2d1b8f4b⟩
def b445:PLift (Impossible (0x20040100808000000000000000000000,0x208abaae8200000000000000000000000)):=⟨k 9 6 11 0x196ca96b935cafc8f9197155a9365c0ae8c2bb18ed9060d2158b23d1bac25c74392c1257c242b47d58a92d9f000f5a18d7c9aab6d47eae1893⟩
def b446:PLift (Impossible (0x20400100808000000000000000000000,0x208afaae8200000000000000000000000)):=⟨k 9 6 10 0x1c8d7a6081789309c26fbd51a4c02d0c6b5c8aed181ad47838cd002ea4a40d70c02b8c8dfa1c09341d65cf2b7460a4d854c75361441ae4bc52bd4f2b7182a159a8931ac4b⟩
def b447:PLift (Impossible (0x20000100808000000000000000000000,0x208efaae8200000000000000000000000)):=⟨k 9 6 8 0xc97152800b8f1ae520094498654b0662a05eb4771c23527b564b2902d1aabb1aa86159ed3e4d35756ab70fc50f1397e2d46b127c3⟩
def b448:PLift (Impossible (0x8020040100008000000000000000000000,0x208aaaae8a00000000000000000000000)):=⟨k 9 5 9 0x159ae49a3e56f78a8aa50438caf6ba51ad96ede5b6c602ac6a680b5a⟩
def b449:PLift (Impossible (0x8000020040100088000000000000000000000,0x8208aaaae8a00000000000000000000000)):=⟨k 9 5 9 0x1b9a11597a5126d1f34db347d971b7ef4a124b9ae579db3a9a4f8cbb256cf13158f3⟩
def b450:PLift (Impossible (0x8000060040100008000000000000000000000,0x8208aaaae8a80000000000000000000000)):=⟨k 9 4 7 0x1f93cd0c045c24792479d86e936319fa933⟩
def b451:PLift (Impossible (0x8000020040100008000000000000000000000,0x8248aaaae8a80000000000000000000000)):=⟨k 9 7 13 0x4ed9db6fbdccd3fcb562b802be572b5534059e486972b36e773b5c53ba0e00e938321a3c0e58cab85b60042daaba09e45e4b56359ae42951b9daf7ed2b332d76e024f85ad67a993d4aa368d0567c3⟩
def b452:PLift (Impossible (0xa0040100008000000000000000000000,0x8008208aaaae8a00000000000000000000000)):=⟨k 9 5 8 0xae5e6a1cc08af05b800b86897281972a416a9343cce24898cd21d5354e256b0216623⟩
def b453:PLift (Impossible (0x800020040100008000000000000000000000,0x8008288aaaae8a00000000000000000000000)):=⟨k 9 6 9 0x1f9825774aeaa5479e1ed3160b54324051b325d0e15d83c1bd198375f123cf123deb9cedbae3c16623⟩
def b454:PLift (Impossible (0x200000080020040100008000000000000000000000,0x8808288aaaae8a00000000000000000000000)):=⟨k 9 5 8 0x2e447977488c573acfe98e44fd4c78d5a2f01134ff3c732fcd508ca80b⟩
def b455:PLift (Impossible (0x8000000080020040100008000000000000000000000,0x200008808288aaaae8a00000000000000000000000)):=⟨k 9 5 9 0x434a88790929f1237b83222d7234aa34540585739023c882182a3338cdb8258f3⟩
def b456:PLift (Impossible (0x80020040100008000000000000000000000,0x8200008808288aaaae8a00000000000000000000000)):=⟨k 9 6 9 0x227c4d589c684f152f2f005c35c8506bdc90cbec9f902debecee50b996792add6e70ca49c331be7f2021acf34b7cf1402ea6791e7b59d3⟩
def b457:PLift (Impossible (0x20040100008000000000000000000000,0x8888288aaaae8a00000000000000000000000)):=⟨k 9 3 5 0x5281127cac010b3⟩
def b458:PLift (Impossible (0x20010100008000000000000000000000,0x208aeaae8a00000000000000000000000)):=⟨k 9 7 11 0x3248b0f8c938e0a653a3cb32cc6ad20d1c592ed4578e0913384b25af11a45ad78fde258533c80ff26b033522c954b5be9261058d154855018fa22c289805caed471c291664233eb12c6b⟩
def b459:PLift (Impossible (0x60100100008000000000000000000000,0x208afaae8a00000000000000000000000)):=⟨k 9 5 8 0x4205b4a9a502aa6793a7016bc5b4b82076b81466304923ceb2a3ac85649f0420743⟩
def b460:PLift (Impossible (0x21100100008000000000000000000000,0x248afaae8a00000000000000000000000)):=⟨k 9 5 11 0x5dd06108e490c8f3c594d16f5ca39803cc69821d5e65c583⟩
def b461:PLift (Impossible (0x20100100008000000000000000000000,0x249afaae8a00000000000000000000000)):=⟨k 9 6 15 0x874231431a2d0c8f59a3a908f24d5ba86632291c058a10e049007aa84066536af5ef456354e25e85caaa2f8bf1dcd03c90f3e40732cf3c59e7c8860dcb⟩
def b462:PLift (Impossible (0x60400100008000000000000000000000,0x208bfaae8a00000000000000000000000)):=⟨k 9 6 8 0x165288c10b7caad6d1d296ad40f46cb56f029a41fe6c691619208c2a51a367d26256189633a1b25804a0663⟩
def b463:PLift (Impossible (0x20400100008000000000000000000000,0x248bfaae8a00000000000000000000000)):=⟨k 9 7 12 0x3130c7223821a3cb26a13b2d33e568ad7e507381c672f0e0120c15e90e09dac96060b9781156eb02e6917606351bd928dc536b4a2011a4df2725b7a249a0911ed681c6693cb8f46a341bab944a05956c93533e8a2dc7e3⟩
def b464:PLift (Impossible (0x60004100008000000000000000000000,0x208ffaae8a00000000000000000000000)):=⟨k 9 5 9 0x524d44f5a20089f2598d13c888452e860ed1656b40a4e12537c6a403⟩
def b465:PLift (Impossible (0x20004100088000000000000000000000,0x248ffaae8a00000000000000000000000)):=⟨k 9 4 6 0x2da008faad4aa431272d16a84f20a3⟩
def b466:PLift (Impossible (0x20004100008000000000000000000000,0x248ffaae8a80000000000000000000000)):=⟨k 9 6 8 0x154059510cd72448f8d4969173f9c5207c055956cc719c25276ad9a50b339dac5207c05598c46a2a8c13055d0f2b⟩
def b467:PLift (Impossible (0x20000100008000000000000000000000,0x208ffeae8a00000000000000000000000)):=⟨k 9 6 9 0x7c832e7aaf5269228e4331ae9307e4e8c6832543565ea4a86a8b0cf5e84db3470241833⟩
def b468:PLift (Impossible (0x2000040100008000000000000000000000,0x228aaaae8200000000000000000000000)):=⟨k 9 5 8 0x54b074a9317a9abde895884099c3f1c88f98af9588444a61a8f36b1e3dff36cc2b⟩
def b469:PLift (Impossible (0x20000000040100008000000000000000000000,0x2228aaaae8200000000000000000000000)):=⟨k 9 6 12 0x6a46a4f0a2842e48d00d2fa4a562a162b4583ce87f97cd531627132834671945b2d0826e132546e543cc94777790ae8534d39f92a0acc66abc463559e23⟩
def b470:PLift (Impossible (0x20000040100008000000000000000000000,0x20002228aaaae8200000000000000000000000)):=⟨k 9 6 9 0x15acb60a6964d33e4998612a1073f22a64a1de19e534c59e25b36cd398a9acf3286ad9a302b⟩
def b471:PLift (Impossible (0x40100008000000000000000000000,0x20022228aaaae8200000000000000000000000)):=⟨k 9 6 9 0x1ed4c8b34ccd05762d3334c5ca14ec9a645bbcd0a69916e035ade6b24a9a710b151542c26b16159ed1bf090fc4cd62b58bc4a1597c459ad723⟩
def b472:PLift (Impossible (0x1100100008000000000000000000000,0x228aeaae8200000000000000000000000)):=⟨k 9 5 9 0xdb6a65a206f3587e78278bc76a65074aef295c7c37c20602884ac1d666f2a1ac0b⟩
def b473:PLift (Impossible (0x100100008000000000000000000000,0x229aeaae8200000000000000000000000)):=⟨k 9 7 10 0x1140f754bc44c0beea9418c9f2d0b84c2a7040c07e309a2a5c72f25ce5d6ad73983b0e72b515dd74983e2b0e931580c6bc4da6afecf1685da468c9a9ce7caaffa0acb249f0b51580dcb⟩
def b474:PLift (Impossible (0x40400100008000000000000000000000,0x228beaae8200000000000000000000000)):=⟨k 9 6 10 0x954a9a422cdd62b426a89005c0d196408d52a46b5d2d020a8e629d334c702ae804940e0b1506c3⟩
def b475:PLift (Impossible (0x400100008000000000000000000000,0x268beaae8200000000000000000000000)):=⟨k 9 6 11 0xc56391003e528480ec206ea83e5d07b532645420598530c26ae4430f40171358e8a570351a21def20792c0c79d260013011baa5157e3⟩
def b476:PLift (Impossible (0x1001100008000000000000000000000,0x228feaae8200000000000000000000000)):=⟨k 9 5 9 0x10b54143cbac0cb98203469931a05598ad0b8e5ab0c00d70d5e090a623⟩
def b477:PLift (Impossible (0x1000100008000000000000000000000,0x228febae8200000000000000000000000)):=⟨k 9 7 10 0x32954b4522be5881669c618a50fc587a33287a570364cd742b9a45ea33cd626598e7e592af04b8ad53b7aa74216cb74f1444c322276d73ada2059b0c0b4cc06c894522bc1b143485c31423c243191ca8cf4204b61853⟩
def b478:PLift (Impossible (0x100008000000000000000000000,0x229feaae8200000000000000000000000)):=⟨k 9 6 11 0x49a21cf11ab45dc8f549774ac8492916609a953012bfca71197dfe94b3ac6b0c864b83cfbc6b1079a4c50f781d640b4693408abbca30b214c46a9a2405df04cdfa52c6b067e3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 109 (s 126 (s 135 (s 133 b0.down (s 103 (s 125 b1.down (s 137 b2.down b3.down)) (s 153 (s 118 b4.down (s 108 b5.down (s 128 b6.down (s 88 b7.down b8.down)))) (s 163 b9.down (s 173 (s 108 b10.down b11.down) (s 63 b12.down (s 53 b13.down b14.down))))))) (s 127 (s 153 (s 155 b15.down b16.down) (s 133 b17.down (s 103 b18.down (s 108 b19.down (s 138 b20.down b21.down))))) (s 119 (s 141 b22.down (s 147 (s 108 b23.down b24.down) (s 153 b25.down (s 145 b26.down (s 139 b27.down b28.down))))) (s 125 (s 147 b29.down (s 139 (s 177 b30.down b31.down) (s 151 b32.down b33.down))) (s 139 (s 120 (s 103 b34.down (s 81 b35.down b36.down)) (s 118 b37.down (s 116 b38.down (s 112 b39.down (s 147 b40.down b41.down))))) (s 133 (s 107 b42.down (s 103 b43.down (s 147 b44.down b45.down))) (s 103 (s 122 b46.down b47.down) (s 107 b48.down (s 147 (s 118 b49.down b50.down) b51.down))))))))) (s 132 (s 106 (s 124 b52.down (s 122 b53.down (s 116 b54.down (s 120 b55.down b56.down)))) (s 122 (s 91 b57.down (s 116 b58.down (s 101 b59.down (s 81 b60.down b61.down)))) (s 110 (s 128 b62.down (s 103 b63.down (s 83 b64.down (s 78 b65.down b66.down)))) (s 130 (s 94 b67.down (s 82 b68.down (s 74 b69.down b70.down))) (s 94 (s 120 b71.down b72.down) (s 134 b73.down (s 90 (s 150 b74.down b75.down) b76.down))))))) (s 120 (s 135 (s 133 b77.down (s 103 b78.down (s 143 (s 145 b79.down (s 137 b80.down b81.down)) (s 118 b82.down (s 108 b83.down (s 128 b84.down (s 78 b85.down b86.down))))))) (s 141 (s 133 b87.down (s 127 b88.down (s 128 b89.down (s 124 b90.down b91.down)))) (s 137 (s 147 (s 108 b92.down (s 118 b93.down (s 133 b94.down b95.down))) (s 159 (s 91 b96.down b97.down) (s 177 b98.down (s 45 b99.down (s 57 b100.down (s 189 b101.down b102.down)))))) (s 133 (s 147 (s 151 b103.down (s 91 b104.down b105.down)) (s 171 b106.down (s 159 b107.down (s 177 b108.down b109.down)))) (s 127 (s 143 b110.down (s 138 b111.down b112.down)) (s 125 (s 143 b113.down (s 138 b114.down b115.down)) (s 139 (s 134 b116.down (s 130 b117.down b118.down)) b119.down))))))) (s 108 (s 122 (s 90 b120.down b121.down) (s 118 (s 130 b122.down (s 125 b123.down b124.down)) (s 124 b125.down (s 119 b126.down (s 116 b127.down b128.down))))) (s 96 (s 141 b129.down (s 135 (s 118 b130.down b131.down) (s 118 b132.down (s 116 b133.down (s 124 b134.down b135.down))))) (s 119 b136.down (s 125 b137.down b138.down))))))) (s 101 (s 119 (s 133 (s 120 b139.down (s 132 b140.down (s 114 b141.down b142.down))) (s 153 (s 97 b143.down (s 91 b144.down b145.down)) (s 145 (s 143 b146.down (s 163 b147.down (s 173 b148.down (s 183 b149.down b150.down)))) (s 97 b151.down (s 81 b152.down (s 161 b153.down (s 169 b154.down b155.down))))))) (s 127 (s 112 (s 126 b156.down b157.down) (s 116 (s 126 b158.down b159.down) (s 118 (s 126 (s 137 b160.down b161.down) (s 108 (s 147 b162.down b163.down) (s 96 b164.down (s 144 b165.down (s 162 b166.down (s 72 b167.down b168.down)))))) (s 108 (s 120 b169.down (s 122 (s 126 b170.down b171.down) b172.down)) (s 120 (s 110 b173.down (s 103 b174.down b175.down)) b176.down))))) (s 125 (s 112 (s 114 b177.down (s 132 b178.down b179.down)) (s 114 (s 91 b180.down (s 118 b181.down (s 100 b182.down b183.down))) (s 116 b184.down (s 118 (s 126 (s 139 b185.down b186.down) b187.down) (s 120 b188.down b189.down))))) (s 131 (s 120 (s 133 b190.down (s 118 b191.down b192.down)) (s 114 (s 118 (s 137 b193.down b194.down) b195.down) (s 118 (s 126 (s 130 b196.down b197.down) b198.down) (s 112 b199.down b200.down)))) (s 120 b201.down (s 114 b202.down b203.down)))))) (s 119 (s 97 (s 126 (s 125 b204.down (s 85 b205.down (s 157 b206.down (s 149 b207.down b208.down)))) (s 120 (s 133 (s 131 b209.down b210.down) (s 128 b211.down (s 138 b212.down b213.down))) (s 132 (s 133 b214.down (s 125 b215.down (s 157 b216.down (s 137 b217.down (s 153 b218.down b219.down))))) (s 114 (s 133 b220.down (s 125 b221.down (s 128 b222.down b223.down))) (s 135 b224.down b225.down))))) (s 125 (s 91 (s 73 b226.down (s 81 b227.down (s 65 b228.down (s 85 b229.down b230.down)))) (s 95 b231.down (s 115 (s 114 b232.down (s 96 b233.down b234.down)) b235.down))) (s 133 (s 73 (s 120 b236.down (s 114 b237.down b238.down)) (s 81 (s 95 b239.down (s 91 b240.down b241.down)) (s 77 b242.down (s 137 b243.down (s 145 b244.down (s 57 b245.down (s 65 (s 177 b246.down b247.down) b248.down))))))) (s 85 (s 145 (s 95 b249.down (s 107 b250.down (s 108 b251.down b252.down))) (s 141 (s 73 b253.down (s 143 b254.down (s 63 b255.down (s 43 b256.down b257.down)))) (s 91 (s 73 b258.down b259.down) (s 107 b260.down (s 115 b261.down b262.down))))) (s 81 (s 141 (s 115 b263.down b264.down) b265.down) b266.down))))) (s 107 (s 125 (s 73 (s 120 b267.down (s 126 b268.down (s 114 b269.down b270.down))) (s 81 (s 115 b271.down b272.down) (s 65 (s 126 b273.down (s 96 b274.down b275.down)) (s 77 b276.down (s 69 b277.down b278.down))))) (s 133 (s 89 (s 141 b279.down (s 135 b280.down b281.down)) (s 73 (s 126 b282.down b283.down) (s 77 (s 145 b284.down (s 153 b285.down (s 65 b286.down b287.down))) (s 126 b288.down b289.down)))) (s 137 (s 85 (s 120 (s 143 b290.down b291.down) (s 114 b292.down b293.down)) (s 81 (s 115 b294.down (s 114 b295.down (s 120 b296.down b297.down))) (s 141 b298.down (s 69 b299.down b300.down)))) (s 89 (s 141 b301.down (s 145 b302.down b303.down)) (s 141 (s 81 (s 115 b304.down b305.down) b306.down) b307.down))))) (s 103 (s 125 (s 120 (s 116 b308.down (s 91 b309.down b310.down)) (s 108 (s 126 b311.down (s 116 b312.down b313.down)) (s 126 (s 110 b314.down (s 118 (s 141 b315.down (s 92 b316.down b317.down)) (s 116 b318.down b319.down))) (s 132 (s 116 b320.down (s 112 b321.down b322.down)) (s 96 (s 115 b323.down b324.down) b325.down))))) (s 133 (s 115 (s 89 b326.down b327.down) (s 112 b328.down (s 114 (s 89 b329.down (s 77 b330.down (s 97 b331.down (s 81 b332.down b333.down)))) (s 116 (s 85 b334.down (s 97 b335.down (s 89 b336.down b337.down))) (s 108 b338.down b339.down))))) (s 127 (s 89 b340.down (s 97 b341.down (s 137 b342.down b343.down))) (s 131 (s 85 (s 141 b344.down (s 137 b345.down b346.down)) (s 97 (s 120 b347.down b348.down) (s 89 (s 141 b349.down b350.down) b351.down))) (s 141 b352.down (s 137 (s 132 b353.down b354.down) b355.down)))))) (s 115 (s 125 (s 114 (s 131 b356.down (s 151 b357.down (s 91 b358.down (s 96 b359.down b360.down)))) (s 132 (s 128 b361.down (s 108 b362.down (s 133 b363.down (s 88 b364.down (s 138 b365.down b366.down))))) (s 108 (s 86 b367.down (s 128 b368.down (s 149 b369.down (s 156 b370.down b371.down)))) (s 141 b372.down (s 98 b373.down b374.down))))) (s 133 (s 89 (s 135 b375.down (s 132 b376.down (s 120 (s 147 b377.down (s 159 b378.down b379.down)) (s 108 b380.down (s 114 b381.down b382.down))))) (s 77 (s 159 b383.down (s 145 b384.down (s 138 b385.down b386.down))) (s 81 (s 137 b387.down (s 131 b388.down (s 95 b389.down b390.down))) (s 85 (s 137 b391.down (s 95 b392.down b393.down)) (s 132 b394.down (s 114 b395.down (s 120 b396.down b397.down))))))) (s 89 (s 149 (s 108 b398.down (s 120 (s 83 b399.down b400.down) b401.down)) (s 137 (s 77 b402.down (s 69 b403.down (s 61 (s 98 b404.down b405.down) (s 157 b406.down b407.down)))) (s 145 (s 77 b408.down (s 165 b409.down (s 157 b410.down b411.down))) b412.down))) (s 97 (s 141 (s 132 b413.down (s 96 b414.down (s 120 b415.down b416.down))) (s 149 (s 120 b417.down (s 114 b418.down b419.down)) (s 137 (s 69 b420.down (s 85 b421.down (s 61 b422.down b423.down))) (s 131 b424.down b425.down)))) (s 85 (s 137 (s 77 b426.down (s 95 b427.down (s 65 b428.down (s 47 b429.down b430.down)))) (s 131 b431.down b432.down)) (s 81 (s 141 (s 131 b433.down (s 95 b434.down b435.down)) (s 77 b436.down (s 61 b437.down (s 69 b438.down b439.down)))) (s 114 b440.down (s 132 b441.down (s 108 b442.down b443.down))))))))) (s 125 (s 95 (s 112 b444.down (s 114 b445.down (s 118 b446.down b447.down))) (s 114 (s 135 b448.down (s 147 (s 91 b449.down (s 126 b450.down b451.down)) (s 127 b452.down (s 143 b453.down (s 139 (s 165 b454.down (s 171 b455.down b456.down)) b457.down))))) (s 112 b458.down (s 116 (s 126 b459.down (s 120 b460.down b461.down)) (s 118 (s 126 b462.down b463.down) (s 110 (s 126 b464.down (s 91 b465.down b466.down)) b467.down)))))) (s 114 (s 133 b468.down (s 149 b469.down (s 137 b470.down b471.down))) (s 116 (s 120 b472.down b473.down) (s 118 (s 126 b474.down b475.down) (s 120 (s 108 b476.down b477.down) b478.down)))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H3 :=
  OMA.AP216.finish OMA.AP216.closed_root
