import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9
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




def initR : Nat := 0x800040000000000000000000000
def initB : Nat := 0x1069141000000000000000000000000
def palCh0 : Nat := 0xa3243331aab22c2fae32a526b03037a12eac64a839a27d3a703c343699a69f9d3b58a0623e9b809c3f6e7a536a5f413895465076984384a43d7382759a928e485797425c879e40567b93528b458f6769968c4e7e5d6189654a81634490947f4f4c4d5e5b7779888a4786546d839159514b8d8555
def palNc0 : Nat := 0x2435a1aa37202ca52eaeac39b09d9ba83070329f41a6993aa23b643f3c347d955f5836a03e43623d975380456e9ca446387a92939a6a57988b5673898f6948425c528e754740964d4e5067875d9e4f84826176918c7b4a816355777f94655b4c444b6d51597e90795e83888d8a548685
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H3 := by
  intro c h102 h113 h104 h111 h107 h120 h108 h96 h114 h90 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 90 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h107
    · exact h90
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 108 ∨ i.val = 96 ∨ i.val = 114 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h108
    · exact h96
    · exact h114
def b0:PLift (Impossible (0x5080100800050000000000000000000000,0x1069141000000000000000000000000)):=⟨k 9 4 5 0x12636bad82764e9698c32ca139e0cd70d8b⟩
def b1:PLift (Impossible (0x2005000100800050000000000000000000000,0x81069141000000000000000000000000)):=⟨k 9 7 12 0x152246a5cd6828eb4d215ad0506b78e1e24e5cb35ae42b0a54ee5337b1c498b45850368b253478a9a1734f72d7bb136b510f73a38ac19a74f01d6971ab85afc0a0b3b1ab45c71a1349a74608dd68d508b9e5193⟩
def b2:PLift (Impossible (0x5000100800050000000000000000000000,0x2000081069141000000000000000000000000)):=⟨k 9 7 10 0x355e7a4a9c2248572216c059a289133a3c60d938da24aa67b61161735e18cf6bad41b0dab45aa59114c70961a65cfc58f384a92f7e549a435a2aa3dfa51304dab8448bc2ad184d8205703⟩
def b3:PLift (Impossible (0x1000300800450000000000000000000000,0x4001069141000000000000000000000000)):=⟨k 9 5 8 0x4aca80c8364c909c4d2a7496200f5e5222b7188304bf108c5ea479973⟩
def b4:PLift (Impossible (0x1800100800450000000000000000000000,0x4001269141000000000000000000000000)):=⟨k 9 6 9 0x5573f09b24535f64cb5cddeb93afb2475a32d7245e56f92a608354e1629bda99736da47321d3⟩
def b5:PLift (Impossible (0x40001000100800450000100000000000000000,0x4801269141000000000000000000000000)):=⟨k 9 4 6 0x3ab9e249b70bdc9963348a6b⟩
def b6:PLift (Impossible (0x1000100800450000100000000000000000,0x40004801269141000000000000000000000000)):=⟨k 9 7 14 0x29264b25a62249e893bccaa9aacf346785b608245a6241ba894d633453af96688be1aeb44e92c5fcccb2e60e1177aa1537573c4936ed616ea4535b6d32debdce31f6cf7922220e934475a8ddae92659d3⟩
def b7:PLift (Impossible (0x1000100800450000000040000000000000,0x4801269141000000100000000000000000)):=⟨k 9 5 7 0x51a736cab9fe569a3127239b64d92a0d6ca6db31dadcf0b⟩
def b8:PLift (Impossible (0x1000100800450000002000000000000000,0x4801269141000000100040000000000000)):=⟨k 9 5 11 0xd9a8e17f355b8514e56d97cb15eeb6c95770ad98170dd59f44df6a5e04f96ca28dcfe6a13⟩
def b9:PLift (Impossible (0x1000100800450008000000000000000000,0x4801269141000000102040000000000000)):=⟨k 9 6 10 0xc5ad4b245ad4b6e05a2d8a70914d7ae78d6a570cf75b6b9b5a568b9f3465b7bad73a26eab4f9b35d2b95b44ae604cf3a0f265e1213⟩
def b10:PLift (Impossible (0x1000100800450000000000000000000000,0x4801269141000008102040000000000000)):=⟨k 9 5 7 0x7aa51e41dae29b98256804fb3a433d09a24c9b3b535ba81f74844a2265fb⟩
def b11:PLift (Impossible (0x1000100800050044000000000000000000,0x4001069141400000000000000000000000)):=⟨k 9 4 6 0x29aedcd2c4f8846991d62b66b⟩
def b12:PLift (Impossible (0x1000500800050004000000000000000000,0x4001069141400040000000000000000000)):=⟨k 9 6 10 0xb52fc4b84e88cf249d21609e3361b2be5edb5962267b5e9c9f2c11817341ae48b849552e89a0a17ee12256b35d9ed56930482984ed66fd014a2ceb⟩
def b13:PLift (Impossible (0x1000100800050004000000000000000000,0x4001469141400040000000000000000000)):=⟨k 9 6 9 0x2b4d8eb4e9b4d7a0476d3fdd96cf08d9822b4eb3a754c56c0a9bb5e3293a780f475cabd1b7a232d96b2d62e55e889b022f2b⟩
def b14:PLift (Impossible (0x1000500800051000000000000000000000,0x4001069141400004000000000000000000)):=⟨k 9 5 8 0x1aeb03005dd408c7ec98ca6f0cf9f2bb3050a167478465e3⟩
def b15:PLift (Impossible (0x1000100800051000000000000000000000,0x4001469141400004000000000000000000)):=⟨k 9 7 10 0x5ed9db8c2e166a9c2bb0d9964e9b736da8afde086cce884e9201b6a8cd84902211b874e4b752ffb0e14a27cd78c13efb7e8d066a3409ef3041f1a130c97fc33e36e74a7b44b19a24eb2a7289116ecf2b⟩
def b16:PLift (Impossible (0x1000100800050000000040000000000000,0x4001069141401004000000000000000000)):=⟨k 9 7 14 0x1ca24e4fc54bf319db3528305e00454d1375ea48b49a1b6087b719ea5a90614e2b24bf724b70a9a02245afdd1689775e8d126c6a439114dbacab6c8ed02da8db62b45f38ed426b4cd3a715bc5f0ceb⟩
def b17:PLift (Impossible (0x400001000100800050000000000000000000000,0x4001069141401004000040000000000000)):=⟨k 9 6 10 0x1489bba1016ee84c5abc669957eb54ca6e1573222d188d7bf7927fad928de04dbcada8d6b73fca12133af46c9f0926fe57096ae13c4dce2b⟩
def b18:PLift (Impossible (0x1000100800050000000000000000000000,0x400004001069141401004000040000000000000)):=⟨k 9 6 13 0x2cc535f7409de84da6bd165bbc9743418047a15adcf2b8550f477a1341b37bf04a86e8ca8569d71575b6508d58ad6db54e4856b77cada8637ca0c425d69cc6dd456234ab22da33⟩
def b19:PLift (Impossible (0x40008100800051000000000000000000000,0x1001069141000000000000000000000000)):=⟨k 9 5 9 0x424c9af06e9daa10384d582a372c36e175a4609ca8ca6580dd50f0532026089703⟩
def b20:PLift (Impossible (0x40000100a00051000000000000000000000,0x1009069141000000000000000000000000)):=⟨k 9 5 9 0x31b49ba2856759aa3554dba2b3aca8e078b75f1459826067354685cab0c126403⟩
def b21:PLift (Impossible (0x40040000100800051000000000000000000000,0x1009069341000000000000000000000000)):=⟨k 9 5 8 0x9b478a18eac55aa2073b4a995e1baec5964a83ce26e502a06a10b⟩
def b22:PLift (Impossible (0x40000100800051000000000000000000000,0x40001009069341000000000000000000000000)):=⟨k 9 7 13 0x132c0ab88d4eb449acd7235b89c1085965bb8834c04e6d431bb272ba18e00aa6f54b1e56067599ee925c5630da4ed43d82b146287ab186f39576725a4de2353ad09d2950b8235c8927355b37b5683⟩
def b23:PLift (Impossible (0x40000100800050004400000000000000000,0x1001069141001000000000000000000000)):=⟨k 9 5 8 0xad52e5a45c5b66b346e6a9ba6a953f819ed27f754c0a23bef99d3⟩
def b24:PLift (Impossible (0x50000100800050004000000000000000000,0x1001069141001000400000000000000000)):=⟨k 9 4 7 0x1aecaae0372b86d4eb6ad38f9aa373⟩
def b25:PLift (Impossible (0x40000100800050004000800000000000000,0x11001069141001000400000000000000000)):=⟨k 9 6 11 0x367483b741d709d35e9c95b7cbaeb6a29d6ecc4775b57375ed229d664cd552a5dab642bba21657b31af53c6cc5304eae99d0f9dadbefa315ddbb72a9cad06370b9928373a35623⟩
def b26:PLift (Impossible (0x8040000100800050004000000000000000000,0x11001069141001000400800000000000000)):=⟨k 9 5 8 0x2f2ac81790da447ae09b6456a0c68c688f0b31a6344675e384b940ece8d871b58a01d3⟩
def b27:PLift (Impossible (0x40000100800050004000000000000000000,0x8011001069141001000400800000000000000)):=⟨k 9 7 10 0x9db84cba10986cbe39da0063fcbfcf0874d52590a63b50fbbf0bf035b15b0961d2a977b7293885ded0a63b733a3667b98d7a22774356e6693a64bb31bfc31a659d5d0d6ed368a93d35086cbded4230b9db6ccb2202bb0df221a8e9df3⟩
def b28:PLift (Impossible (0x44000100800050080000000000000000000,0x1001069141001004000000000000000000)):=⟨k 9 3 4 0x49b2cb49d7d96e053⟩
def b29:PLift (Impossible (0x44000100808050000000000000000000000,0x1001069141001084000000000000000000)):=⟨k 9 5 9 0x8b009b83755b27991086980540cd69ed22b55ac0f864b2cd10995b036aeeb⟩
def b30:PLift (Impossible (0x44000100800050000000000000000000000,0x1001069149001084000000000000000000)):=⟨k 9 7 11 0x3f6d5226d1e1669b5698bc55a0a0d6334a85cd26930066b08510b16e69622a70984284c42c063cdcaa578a5851ab9a70b5ebc89ad45462db33799130060857721e64abc0af032ac368374265e9350629ca21e4cd26cd5d7a3⟩
def b31:PLift (Impossible (0x400040000100808050000000000000000000000,0x5001069141001004000000000000000000)):=⟨k 9 5 7 0x366bb701bbccd6ef24b6a421a6e809327adcb4373⟩
def b32:PLift (Impossible (0x100000040000100808050000000000000000000000,0x400005001069141001004000000000000000000)):=⟨k 9 5 8 0x48d6aba6cd9364f9fb355ad57464d5300ab35b7414c06d29d7e66dc76213⟩
def b33:PLift (Impossible (0x40000100808050000000000000000000000,0x100400005001069141001004000000000000000000)):=⟨k 9 7 9 0x62f485c92d5e307420479e8bac12ddf1426d4696db030a5d62b4cf42f4b759ab5645bb8d80d95b75a13c365a81bb65b9e284fc733da693669a88b60ee565a2b970f183b1342d3951da14cd6b738bd115bb3⟩
def b34:PLift (Impossible (0x40000102800050000000000000000000000,0x5001069149001004000000000000000000)):=⟨k 9 6 11 0x16b5f80dd31db2039ac13c312ae31b4265628d6301bf84213305e1148319b87b4d01855d10975a1603782109be54edbad0f07030e8b⟩
def b35:PLift (Impossible (0x40000100800050080000000000000000000,0x500106b149001004000000000000000000)):=⟨k 9 6 12 0xfce561fc5cb2cf15d419a4c2d0f34f16fcdb69edd200c67b36cb688ef3ca6e3520df29c1afb265a3010faef75853⟩
def b36:PLift (Impossible (0x40000900800050000000000000000000000,0x500106b149001084000000000000000000)):=⟨k 9 6 11 0x286812a849046365c4635603539829b4c8b9ba992336e60a134da735b865ae4286575cd3a5c3ee898658010a6081e6b72e678a2669065405e0153575bb3⟩
def b37:PLift (Impossible (0x40000100800050000000000000000000000,0x500186b149001084000000000000000000)):=⟨k 9 6 12 0x3b3f9f3df8dcd06804e684c9b59bda8cc636458145bf33baf1b663724e91b96c1acafb6cc7b9871124cf17e683c5f3d130ff2e054e9400b3b88b60e2c2678384d528b1f9a264b85775bb3⟩
def b38:PLift (Impossible (0x40004008100800050000000000000000000000,0x41001069141000000000000000000000000)):=⟨k 9 5 8 0x216f084b0f8852bc2a6ab635686a8f66aa39640c36ad2a89e9cc8b⟩
def b39:PLift (Impossible (0x40000004008100800050000000000000000000000,0x40041001069141000000000000000000000000)):=⟨k 9 6 10 0x3d2137c98c5a72c18a5e356a98a32ebc824af91b3b1ab580cf681e5429cae16b503f4e1e01688b⟩
def b40:PLift (Impossible (0x4008100800050000000000000000000000,0x40040041001069141000000000000000000000000)):=⟨k 9 6 11 0xc6da6095ca6090280385a8d406e582b91161360847e1030cc069a835e2304ea9637d354d6bb4ee5799d119a244a0d9ca9145789a9ce26e7e435ed3⟩
def b41:PLift (Impossible (0x40000008100800050000000000000000000000,0x45001069141000000000000000000000000)):=⟨k 9 7 12 0x42654cfc615088b8438db2a67c511093956067cab0229ad8b95b2f53a06cb5811396e3dcb02561c404d12431da1912ec4d4f6a6b3ac26d2ad704ed6b1e4a6c5a8196d5bc8b2dac5d5244f1b12e586b9e1a8d0b⟩
def b42:PLift (Impossible (0xc100800050000000000000000000000,0x40045001069141000000000000000000000000)):=⟨k 9 5 7 0x25351ac94d9ad39c46b91d643488b46c09bb4d0b⟩
def b43:PLift (Impossible (0x4000008100800050000000000000000000000,0x40045005069141000000000000000000000000)):=⟨k 9 6 12 0xa9ae75bc8f5612915167b48ea92aff69708954f699734e4c5b8c069376a6fafe8961403b95cd55f2e06e922f54f2e279b1685c4d349d6d325070a7bf0dc6a3⟩
def b44:PLift (Impossible (0x8100800050000000000000000000000,0x44045005069141000000000000000000000000)):=⟨k 9 5 8 0x36b4df203845c7395351a24cad3e43567b97139ad769d557184cf2b93adc00d21a8dab⟩
def b45:PLift (Impossible (0x40000300100800050000000000000000000000,0x41009069141000000000000000000000000)):=⟨k 9 6 10 0xb6b1eeafc72cf22108dc22056a795c3db3358b3e9adb678e4d946b2cb7154198a5dbcf351c0ff685173568f40c5dd3⟩
def b46:PLift (Impossible (0x50000200100800050000000000000000000000,0x41109069141000000000000000000000000)):=⟨k 9 7 12 0x6554e871a532a33956da235a7672a743cbb1c593f1ae74026e874addf0dd274aa6436a7bc4924651e7208f14285cba07362d321b52685623d4a8e5274d6b8be9b3cce4910d6e03046b54b2c723a6c3⟩
def b47:PLift (Impossible (0x240000200100800050000000000000000000000,0x10041109069141000000000000000000000000)):=⟨k 9 5 12 0x1343688d54b6d51dbf1300acf69730cfb3c1a75a8d15369d0f33581ad774⟩
def b48:PLift (Impossible (0x40800200100800050000000000000000000000,0x210041109069141000000000000000000000000)):=⟨k 9 6 9 0x5248b14b9e2915f75c8c5970464a3caa5d0e996d63d368f3c1a459b385a7962fc28d4ae1a6d3aba63e97868cdc8197044deb⟩
def b49:PLift (Impossible (0x4040000200100800050000000000000000000000,0x210841109069141000000000000000000000000)):=⟨k 9 6 9 0xeb4dbced5ac32547208c973bced63e8f0523372111ebddaedd12b4c608dd2e345be761c086a3⟩
def b50:PLift (Impossible (0x40000200100800050000000000000000000000,0x4210841109069141000000000000000000000000)):=⟨k 9 6 9 0x67188188d58901d325d6ee411d4da7fa253904d87b166e33d5226a35ce57a227769a54aa73b6c9dcd23c89d2b0d6b⟩
def b51:PLift (Impossible (0x1000000000000204100800050000000000000000000000,0x40041009069141000000000000000000000000)):=⟨k 9 4 6 0x42eb4d8f5c255898e72271356b⟩
def b52:PLift (Impossible (0x1000000000000600100800050000000000000000000000,0x4004100d069141000000000000000000000000)):=⟨k 9 6 10 0xe9001c3dab4c400b21cdb9a6d001caa6190e0042603799e136911d3734212749fc439128d3add9c96e90e1b088e3⟩
def b53:PLift (Impossible (0x1000000000000300100800050000000000000000000000,0x4004140d069141000000000000000000000000)):=⟨k 9 4 5 0x2593edbbb491a424b85a4c719b3⟩
def b54:PLift (Impossible (0x1000000000000200100800050000000000000000000000,0x4004150d069141000000000000000000000000)):=⟨k 9 6 13 0x206a1ec84c7540449cc36d5276c9654c33e7b97258044b5b4d3a1e61949a85e49389348bb8d068be793359a870a603d5d1010e74441ce986cf7695749a870a01e99544e7aa4dc294c366a3⟩
def b55:PLift (Impossible (0x1000000600100800050000000000000000000000,0x1000000040041009069141000000000000000000000000)):=⟨k 9 6 9 0x293aab5b112a0c416d26f5962bac288007bb5c36428231ae76856a956ecbe29336db1575da58fb220c9214e4b⟩
def b56:PLift (Impossible (0x1000000200100800050000000000000000000000,0x1000000040041409069141000000000000000000000000)):=⟨k 9 7 11 0x1492ae353cfcb9d385ce26c96a69945944e68d9051735add38a07160a6064cf5716035dd62916000a68973288311b29374009badd6b67875bb14d93adea1c288439a8c20ec92c86a55d77367887ba71b17a9a627381a3c71658899b3⟩
def b57:PLift (Impossible (0x40000000000200100a00050000000000000000000000,0x1000001040041009069141000000000000000000000000)):=⟨k 9 5 7 0x91b65e4691301be5c4d62fe5e1eb1dbe006f962309a214273⟩
def b58:PLift (Impossible (0x40000000200200100800050000000000000000000000,0x1000001040041009069341000000000000000000000000)):=⟨k 9 5 11 0x29d4ea546b474106c565933cd939750ac3a083656ec88e936273⟩
def b59:PLift (Impossible (0x40000000000200100800050040000000000000000000,0x1000001040241009069341000000000000000000000000)):=⟨k 9 5 8 0xb489d588bdf59118d70b453e5f056270d9d24dbced3a644d66df759a0cd6b⟩
def b60:PLift (Impossible (0x40000000000200100800058000000000000000000000,0x1000001040241009069341000040000000000000000000)):=⟨k 9 6 9 0x568de44653a3678810abbed626d631bac9b73a1cddaf3fc08d39fcd144b56e8c4f8329d38b22272f9a2df2e1e136b134e033⟩
def b61:PLift (Impossible (0x40000000000200100800050000000000000000000000,0x1000001040241009069341008040000000000000000000)):=⟨k 9 6 10 0x1d7c0a6a9c8df2dd21ce2c88cb53984dc52e5d06bb6e851508d941bad62b4a8b352ff084fe6eac4e09cbe6fb52b40332adea540a5eb3a10d366b376f225aed2b42318dd93⟩
def b62:PLift (Impossible (0x200100800050040000000000000000000,0x1040001040041009069141000000000000000000000000)):=⟨k 9 5 10 0x1aa442daedc528cd28b6b8cd9acd362b391ae16b09b71ab2e4dc2354c46cacaecdc08d4adeb⟩
def b63:PLift (Impossible (0x200100a00050000000000000000000000,0x1040001040041009069141000040000000000000000000)):=⟨k 9 5 7 0x44d5592de91f3f928d03b16c04613546c54011a73⟩
def b64:PLift (Impossible (0x200100800050000000000000000000000,0x1040001040041009069341000040000000000000000000)):=⟨k 9 7 11 0x1364f957184d4e7135d2a0d8e309ab4f52584d562730cc050f48c11d9309af527ba54110d8e3250daf564d808c26ab139a0cd6812562df1f015a21d981026b9c4272f9acd10e3f986d7a13a7019933⟩
def b65:PLift (Impossible (0x8000102800050000000000000000000000,0x41209069141000000000000000000000000)):=⟨k 9 5 7 0xa4e2b16011aefcb4cc48b9118322df3814e29d262b178046c3⟩
def b66:PLift (Impossible (0x8000900800050000000000000000000000,0x4120906b141000000000000000000000000)):=⟨k 9 5 7 0xa9a6c11a3dd36b54f18b1188d0429892d20cf30529b16f5f292896653403⟩
def b67:PLift (Impossible (0x8000100808050000000000000000000000,0x4120986b141000000000000000000000000)):=⟨k 9 5 10 0x116b07cdd720c59a893357a124edcbc430b4bd6c58ed22e6b15a442592a8d7ad8053⟩
def b68:PLift (Impossible (0x8000100800450000000000000000000000,0x4120986b149000000000000000000000000)):=⟨k 9 6 10 0x12b53d823164449e0c0320315ba5f8316659a893957a253a72ac34c9ed62c8b86e80735d258f7bc94e99291625caaad62c780dd54e1e00f8b⟩
def b69:PLift (Impossible (0x8000100800050000000000000000000000,0x4120986b149400000000000000000000000)):=⟨k 9 6 10 0x969827b642f322d4d66a14c5689f8af791009acc68532584856f7cb1a88846890a0f34ac66881e4a950430e566fe29512ce992ab04f31a63609889ac8b0043⟩
def b70:PLift (Impossible (0x4300800050000000000000000000000,0x49209069141000000000000000000000000)):=⟨k 9 6 9 0x520714cb1c8c4a35a2cc23c010b58b71bd67b5019173c34f4ce36ed3957392d53257ae7988d95eb2b⟩
def b71:PLift (Impossible (0x400300800050000000000000000000000,0x4920d069141000000000000000000000000)):=⟨k 9 7 12 0x24ce0b9dace6ad3b295bd97668817b2ec80266dce1205d1693311a2dc21147f5a6577515d270bc54d1a82695b0d12410786400558250e641240c3ed3ea3f824a969cd3163c0da0962c06e3⟩
def b72:PLift (Impossible (0x300800050000000000000000000000,0x4960d069141000000000000000000000000)):=⟨k 9 7 13 0xe55aac85320142974d3341090ef3cc4e7b500936b81381932b51da5cf97a286d3ac82d69b5c5a43883462361ca498e04e03c5703dd42e406272af57572f550a11c0e59aa2701ab3⟩
def b73:PLift (Impossible (0x40000000100a00050000000000000000000000,0x49209269141000000000000000000000000)):=⟨k 9 6 8 0xb335e09e0922cd5628e858accb24158f529b2e9c6211c0c534cb1b4c1a13a5609d60a9c86c3⟩
def b74:PLift (Impossible (0x100a00050000000000000000000000,0x40049209269141000000000000000000000000)):=⟨k 9 7 12 0x1b2fe49c1e3156538c4b35470355124a8f088c46c2ad599289c7803acb145e9474f5b2b0c668f18a92091664a55ab32c8b096e8e8ab7ad54d89c53bd40d46c112f2513c122b2003553a61993⟩
def b75:PLift (Impossible (0x100800050000000000000000000000,0x49209269341000000000000000000000000)):=⟨k 9 7 11 0x45b1b746250b698c535a2d33d96a52ad73e1d939647b2ab77a126ca558ad0c9528ed7c56ee56d4808deac9ca88d12a646272a65b17039489156bbd3188486592aa91735aa91fc7ee6d396c3⟩
def b76:PLift (Impossible (0x100800640100800000000000000000,0x1069141010000000000000000000000)):=⟨k 9 5 8 0x41aec73caf325cfa27434afb45d0420acd2e4c7f7325ee91c80313⟩
def b77:PLift (Impossible (0x80100800640100000000000000000000,0x1069141010000800000000000000000)):=⟨k 9 6 9 0xafad0af1b0aee6be3d6f9d8573c2fd6b0928ae4b4070a1e2ce49ee7cfc5b6360a4fd6f77f0dca257249c3⟩
def b78:PLift (Impossible (0x100808640100000000000000000000,0x81069141010000800000000000000000)):=⟨k 9 4 5 0x6e581aaf3629cf70a9cb⟩
def b79:PLift (Impossible (0x100800640100000000000000000000,0x81069149010000800000000000000000)):=⟨k 9 7 12 0x34a922da6215178b5bbb138f843340293450f468724d152e4b24f19db37da678554bf734649bed627a6c297ee7fced7b9242bda0d32492ac6680c5a8762e8b1dbe2868f17a4e73440ac525da49da5fb62649348b7d0a4eb9dceeb⟩
def b80:PLift (Impossible (0x10000100800640010000000000000000000,0x1069141010100000000000000000000)):=⟨k 9 6 11 0x68deaf1dc08ab6f9d771db62b8c0e87cd537dca375176a90f9e166a744acb3e3c588ec1dac0e87ce46f8f6b⟩
def b81:PLift (Impossible (0x100100800640010000000000000000000,0x10001069141010100000000000000000000)):=⟨k 9 6 9 0x2c6de50a8606fa8aac92e61331a5c919130db7992f0beb36552e29143cb19a33589ab0db244586d364900e0b⟩
def b82:PLift (Impossible (0x100800640010000100000000000000,0x10101069141010100000000000000000000)):=⟨k 9 6 10 0x1b93af9429a1b50cd6c80c69c9dad1e9b70948c4da52f8892c4b1c5e543c26496a64b511324b2489b5753f5a4df6aba8a63b64975e598d3a723⟩
def b83:PLift (Impossible (0x100800640010000001000000000000,0x10101069141010100000100000000000000)):=⟨k 9 6 9 0x49c24a7bd1a1b2d03a66941446350f95754322613441270a87caf5e133c98d226798a7d431be43a723⟩
def b84:PLift (Impossible (0x100800640010000000000000000000,0x10101069141010100000101000000000000)):=⟨k 9 7 11 0x6cb55ad0b1e163b5e8df192649ef3a507563c48d34e883a0d5b2d0757ace9e77583e4b72651bbdaec99aec26dcad4af46bb3c6ea3b52b0c8b0078ca36c90a23cd406d55dcc6e178ef239b5a3e3ea723⟩
def b85:PLift (Impossible (0x100800641000800000000000000000,0x1069141010110000000000000000000)):=⟨k 9 5 6 0x48d4cb1570cbe1a9c34bb33496ffe9e36a6b34328469522a6c5f73⟩
def b86:PLift (Impossible (0x100800641000000000000000000000,0x1069141010110800000000000000000)):=⟨k 9 6 10 0xada9b7b9d11a869ae786afe5f8d72f5be7ae4908b5da2cf722741aecf0c08b2a35359aec4dbe3e2ee785ccd65adcfcf65ad49ce55bbd7186891565b8445198fe881916773f1a93⟩
def b87:PLift (Impossible (0x100800640000001000000000000000,0x1069141011110000000000000000000)):=⟨k 9 6 12 0x11488f814c429a0189b5d0d756a6c4f1a0d2af38642f007cba15296d665b6d53d0b8916cd2d8dc5261932b678fcb1ce8e42b2ac52abe67c55b5df6ae9dd76a51f41a63b624512b⟩
def b88:PLift (Impossible (0x10000100800640000100000000000000000,0x1069141011110001000000000000000)):=⟨k 9 6 14 0x2f245f5e12d522a69b5b9a431dda91289d6d2dd246a60116b13f5a148b689a992d22fb9153b9b6d23c44a2785965db810c7feb5a9a6d0144f865358895da80a3f8ad54bf1a0782ccb07cb⟩
def b89:PLift (Impossible (0x100100800640000100000000000000000,0x10001069141011110001000000000000000)):=⟨k 9 6 11 0xca25dc9681cc98b7cc1e458670f0acc76ea147c22f737a9ba85373826a61b436916f42cee6d9d64137189865ebcb⟩
def b90:PLift (Impossible (0x1000000100800640000100000000000000000,0x10101069141011110001000000000000000)):=⟨k 9 6 9 0x6e6b374878b35db45eb76b01e2cadbe3919ed56d025be45cca368912146be1d04373edb44edb54c969731acac8b⟩
def b91:PLift (Impossible (0x100800640000100100000000000000,0x1010101069141011110001000000000000000)):=⟨k 9 5 6 0x3a4eb8a568668072743cadc9d70c8b1b3b403a1913⟩
def b92:PLift (Impossible (0x100800640000100000000000000000,0x1010101069141011110001100000000000000)):=⟨k 9 7 12 0x3e496bd67415a02868a00bbc95aa90011e51d21f203d0dd7c9eb0db2594eaf5d8d3a62b5d4c8074322651b4709b9418b85c7e137ad95c899e272308a7d4a18a456b933a6f9baa39d089df3⟩
def b93:PLift (Impossible (0x100800640000000100000000000000,0x1069141011110101000000000000000)):=⟨k 9 7 13 0x1d45788c735228ebdc43d493b94d7663348987c4dcf0bbda63afb81622ec910ace551956db86358f348a63b788e9a57e340b99e922ed19b6cfe20c44a91785f97c358bf0d6277149d0d15e2604457bee312b99a40317daeeb⟩
def b94:PLift (Impossible (0x100800640000000000000000000000,0x1069141011110101100000000000000)):=⟨k 9 5 9 0x2553d08a7a459d38e0434c118da04404f0bba⟩
def b95:PLift (Impossible (0x40100800241400000000000000000000,0x1069141410000000000000000000000)):=⟨k 9 5 8 0x4ed0044cbf5d91222d49a0d72e2dcd2070516774dd6916d48375a47dd1a94b⟩
def b96:PLift (Impossible (0x500800241400000000000000000000,0x41069141410000000000000000000000)):=⟨k 9 5 13 0x3d2a7d11ae115fe68a0e82cfe20ef254d56996335488bfa⟩
def b97:PLift (Impossible (0x100800241400000000000000000000,0x41469141410000000000000000000000)):=⟨k 9 6 12 0x10755851a896c5db34067b34a9e39daadf94c754de7b37e888a8ac7673b55bcaa374cc72a74db99a4d89b56b562730c86419e7136c8c32e4d58db64fa250da630f1ab14623⟩
def b98:PLift (Impossible (0x900800240400000000000000000000,0x1069141411000000000000000000000)):=⟨k 9 7 12 0x19a01154bf0fae55cf010350800b3853ef2066af019e8c46134c5d7f500610f0a60166ca03468315a2de7680c56e8eebc65681058a4d1024514573457af3cd332d9594a3fe7fa31be2e8f98e6cb0650c8b⟩
def b99:PLift (Impossible (0x40102800240400000000000000000000,0x1869141411000000000000000000000)):=⟨k 9 6 9 0x640bbedbae28535492402016835b323f186452878b0ab78ad2493441a90a6cd2eb067b97e21c8acb⟩
def b100:PLift (Impossible (0x102800240400000000000000000000,0x41869141411000000000000000000000)):=⟨k 9 6 12 0x655a63914ede480deb1cb7775a0cba11244973b50e9b56b35a6cd39c321c823653ef74bad0b24fd12489f643974c73a211f331b740ccd374cc6693a1f715a0cecb8b⟩
def b101:PLift (Impossible (0x100800260400000000000000000000,0x186b141411000000000000000000000)):=⟨k 9 6 10 0x32649dce4b536501f26e91bc803a285dd335e2dc81f16b168595329afdfb887d06481701b75b2d119528b1668ad08e593dd9ca23ba42ca6e12968b548c49250c8b⟩
def b102:PLift (Impossible (0x200100800240400000000000000000000,0x186b141431000000000000000000000)):=⟨k 9 7 10 0x62d2a01e56e8f415f0dee396ca49bad00b34dbbddb9753b5bbd0c411629548b3ebbda494e6496e654e52070a2572c06ab059bd08c06dd701b74166f575cd30da342b489fa9f147ebf574c368b7ba2b386d9f44565bb3⟩
def b103:PLift (Impossible (0x100800240400000000000000000000,0x20186b141431000000000000000000000)):=⟨k 9 6 10 0x1d9c2ba6a1f74daa003d0b2398cdba2a78c94abb90b019aa44944c213dde481c84d16031622da6091cbea8f4445b2793230c80162b350899a03311a93⟩
def b104:PLift (Impossible (0x580800240010000000000000000000,0x1069141410400000000000000000000)):=⟨k 9 5 8 0x154a894476b6b65e12548ed200d5062a95ca4362e0b152a0a7090864743⟩
def b105:PLift (Impossible (0x2000500800240010000000000000000000,0x10e9141410400000000000000000000)):=⟨k 9 5 9 0x19321042b5228bb3c34567e1aad5167d05444c552880a853521cd16c5b0⟩
def b106:PLift (Impossible (0x500c00240010000000000000000000,0x20010e9141410400000000000000000000)):=⟨k 9 4 5 0x968ae10131543891484b⟩
def b107:PLift (Impossible (0x500800240010000000000000000000,0x20010e9541410400000000000000000000)):=⟨k 9 7 12 0x7b5589474228f63d56917b08962c8b605342b406448259e42b459653409af35dac7d392d10934306a6142b03448eb2a25609591714fd245b9dcd022ec67b556c8d425620d408a048eb35aa1050120e5280964a28bd1b13⟩
def b108:PLift (Impossible (0x100c00240010000000000000000000,0x1469141410400000000000000000000)):=⟨k 9 6 11 0x2374361aa15d16b7ad492a16a4e92e30e4f95a2c57355dac5c9d0b160d30cb5106b17b1a9345d6695a2500c1b285a948de9d98cd9234dd6acf9385cf8ac91637c2b20b4506623⟩
def b109:PLift (Impossible (0x40180800240010000000000000000000,0x1469541410400000000000000000000)):=⟨k 9 5 9 0x642a4e2073e7d1e25582b1fc3112b2029de36747a9aaf2765903591763⟩
def b110:PLift (Impossible (0x180800240010000000000000000000,0x41469541410400000000000000000000)):=⟨k 9 6 12 0x149e48f3cfd6a343d80a542b33522d0846465b7462d4416cb45229aa77485ea6ea0b366ab228f823a62a97851041726e90b7ad96b1ecb758d9067f485929a6a9c1623⟩
def b111:PLift (Impossible (0x40110800240010000000000000000000,0x14e9541410400000000000000000000)):=⟨k 9 4 6 0x22ee50b349dfa1899add3a11a4ebe1d8⟩
def b112:PLift (Impossible (0x110800240010000000000000000000,0x414e9541410400000000000000000000)):=⟨k 9 6 11 0x18d86253f264f53a1729c24958d9251ea56b22c57849f750586d4220c7d85665b4b2c4f1375c30c8042b1badd21eecdeb159390cbe1a223c03d2b1d99b3e9aea87c962b759d3⟩
def b113:PLift (Impossible (0x40102800240010000000000000000000,0x14f9541410400000000000000000000)):=⟨k 9 5 9 0x6d4a1cf9ca6dd30f8b29b648bc80621689d324df24030098ed922912acb⟩
def b114:PLift (Impossible (0x102800240010000000000000000000,0x414f9541410400000000000000000000)):=⟨k 9 6 11 0x9574d11178aa16ae90ba1b25750592de4c9e8855d6859b325bbdc56c92806fde644dbcacd234dd8036eb7ac720451695a0a1c80d0b11b2dd410375c59d3⟩
def b115:PLift (Impossible (0x1008002c0010000000000000000000,0x14fb541410400000000000000000000)):=⟨k 9 5 9 0x26bb0e82094d6d0cf6a90410a2f72edd890b22c958711500cd68811a55c8dba42deb⟩
def b116:PLift (Impossible (0x100800240010000000000000000000,0x14fb541490400000000000000000000)):=⟨k 9 6 13 0x16a9515c08a0e98f115e793adeb74ede87953aa1e546cdd50f2a119d095d283522582c950b91a6cc950f119d08b004b4b6f862e04a0342deb45ac460ab4eb86692a7ac050dcb⟩
def b117:PLift (Impossible (0x110800242000000000000000000000,0x1069141410410000000000000000000)):=⟨k 9 5 9 0x19b473a1142bed12fc32ad56ad1b80dee9b6cd3867580de1a36da9cdbdb6a936db5c06643⟩
def b118:PLift (Impossible (0x400100800242000000000000000000000,0x1079141410410000000000000000000)):=⟨k 9 5 9 0xf3449ca5473c9aa22995f58450462e8ce846f02ac1986da1a71095e3⟩
def b119:PLift (Impossible (0x100c00242000000000000000000000,0x401079141410410000000000000000000)):=⟨k 9 5 9 0x6e40eb415b911a970dad58b0f46e93ac06de78b6b9513a73c643⟩
def b120:PLift (Impossible (0x500800242000000000000000000000,0x401079541410410000000000000000000)):=⟨k 9 6 13 0x3e66b81058a2f691319a4b54655b1cd1e4474d2f452fd074551ce552ffacf2a744e98658293462558b30670a9c9ae19619d12f062ad9a6d643⟩
def b121:PLift (Impossible (0x100800242000000000000000000000,0x401479541410410000000000000000000)):=⟨k 9 6 8 0x66a29d2ad3ee959e76887399a06746748b7c10e89e3a268f94e2930c9d76a741af6b95a712b8a6a3⟩
def b122:PLift (Impossible (0x1008002c1000000000000000000000,0x1069141412410000000000000000000)):=⟨k 9 5 8 0x3220d3e729a87ed669527437780cca9b29d0ceead44e7b96aec36ac06a90d3b5dd3⟩
def b123:PLift (Impossible (0x1008002c0004000000000000000000,0x1069141413410000000000000000000)):=⟨k 9 5 9 0x1320181100d119a48a2ba8f1374ac62e51d06765e1f6d9fbcdeb⟩
def b124:PLift (Impossible (0x9008002c0000000000000000000000,0x1069141413414000000000000000000)):=⟨k 9 4 6 0x34322146d9b2063add78deb7533dd3⟩
def b125:PLift (Impossible (0x1008002c0000000000000000000000,0x1869141413414000000000000000000)):=⟨k 9 7 12 0x26d15b67ed64a0dcf9e0ab8edba6497aeeb24ceddac9387e02a62b6eb767cab441ad583ba0608f86b575a26df3e0eb6db2cb51ad4f175e8d324db780dd56a6447a0931442d699a910ad11ca5d8c256f8d0bc2d06f87a91a9cba775a93⟩
def b126:PLift (Impossible (0x100802241000000000000000000000,0x1069141492410000000000000000000)):=⟨k 9 5 9 0x8552fe2f22400c1af9c832e99a58782a6d4cd6830920c2a68b5486742820142e9d13⟩
def b127:PLift (Impossible (0x100802240004000000000000000000,0x1069141493410000000000000000000)):=⟨k 9 5 8 0xc9e1bb524226ada82b779864ab86911528cb21dd784454f5c53⟩
def b128:PLift (Impossible (0x100802240200000000000000000000,0x1069141493414000000000000000000)):=⟨k 9 5 9 0x9da547a5daa3da22108340965c3c1168dd4ab⟩
def b129:PLift (Impossible (0x100802240008000000000000000000,0x1069141493614000000000000000000)):=⟨k 9 6 12 0x124a6bdea04b98d93c15022ceb95a7c6eedb6680cdd6ebbd597e10697244d731dcc523b289a1619b3c56f8f46535e9abc6837a2623⟩
def b130:PLift (Impossible (0x100802240000000000000000000000,0x106914149361c000000000000000000)):=⟨k 9 6 10 0x62df1246ae194dad4c4da94434832e9956d61985848deefb5912166a447592446ca45e0abc2cb255434efc2cd320d29cfc7775264fdee1157189dadd76a2cd1334b13daecb⟩
def b131:PLift (Impossible (0x110800240000080000000000000000,0x1069143492410000000000000000000)):=⟨k 9 7 11 0xd9c2da7563eef75c2f04d34c91f081c890b5260ab48ee3348819d8f94d2c7f2917759d70a1dec9444577a375c325b47e362b845e0f47b9ae32559fcce888a8db549e2419f65b847950322cf06ab4890806d643⟩
def b132:PLift (Impossible (0x100c00240000080000000000000000,0x1079143492410000000000000000000)):=⟨k 9 7 12 0x75155a7e3516b733eecb44ace744b45885a3f18338619f3c9266c85af07742a21c82b2315566693e7e30b25bb9caec3d1b9019258070b71a81322c969816639c4c90851b2a9c8819a1643⟩
def b133:PLift (Impossible (0x100800240000080000000000000000,0x1079543492410000000000000000000)):=⟨k 9 6 11 0x106830969d0896ba532f0dd38309a7421a8d93fcd25d473eaf698fe480cdeb86831d568b6cc576209369b754780dab⟩
def b134:PLift (Impossible (0x100800240000000000000000000000,0x1069143492410080000000000000000)):=⟨k 9 6 9 0xea8be75a7393eedb6b84477a2dd1833e1a2915173ee2a07160a91774eeb99b7419d3f8ee983⟩
def b135:PLift (Impossible (0x8900802040000100000000000000000,0x1069141210000000000000000000000)):=⟨k 9 5 8 0x81a2712186be06a1e243251c299ec58e44e03⟩
def b136:PLift (Impossible (0x208100802040000100000000000000000,0x1869141210000000000000000000000)):=⟨k 9 5 9 0x211a30750a3454f1c292426c9bf146c539923f0072a475a52e03088b⟩
def b137:PLift (Impossible (0x810080a040000100000000000000000,0x201869141210000000000000000000000)):=⟨k 9 3 5 0x19ee19ea4c2⟩
def b138:PLift (Impossible (0x8100802060000100000000000000000,0x201869149210000000000000000000000)):=⟨k 9 4 8 0x1f696eae2938e47c2887e633d52493⟩
def b139:PLift (Impossible (0x8100802040000100000000000000000,0x201869149230000000000000000000000)):=⟨k 9 7 11 0x15951392ae652a45d930cce4cb91d654e043a5ad0231faedb2695be4098946800464a3f53a6a4c7395c48d7a8220134c4689e3c2dc2fc6f1ccb41aacc5b4462797f31491002bdca95332526e3⟩
def b140:PLift (Impossible (0x88100802040000008000000000000000,0x1069141210000100000000000000000)):=⟨k 9 5 8 0x1a6c85f996e1fe5f2b133490b1f2a1ec5c2030989c3⟩
def b141:PLift (Impossible (0x810080a040000008000000000000000,0x81069141210000100000000000000000)):=⟨k 9 4 7 0x13976f3931e131396c6693187b118b⟩
def b142:PLift (Impossible (0x8100802140000008000000000000000,0x81069149210000100000000000000000)):=⟨k 9 5 9 0x9db88109f0b94e1506a381a81abc499d0f9511a4d919500cb7a01021e89570d8d8b⟩
def b143:PLift (Impossible (0x8100802040000008000000000000000,0x81069149310000100000000000000000)):=⟨k 9 7 11 0xacb122791231f2a53710b1ad56ce9350ed403cb11cad53cb3cab257b578a538df287b81aeb35dc38fc91a85a0e55a806cb311db3e555227ca8b48663b55661f5c62d54bf6c455c3d49e5f2cd1c108ae1953⟩
def b144:PLift (Impossible (0x2000008100802040000000020000000000000,0x1069141210000108000000000000000)):=⟨k 9 5 9 0x2700e5c0d7e927f873b9150b80ab32c72540a85fd76a6582b8036b915953⟩
def b145:PLift (Impossible (0x2008100802040000000020000000000000,0x2000001069141210000108000000000000000)):=⟨k 9 5 6 0x7dad429a55f2f930ee739c27e75960093ecd4b766aa4e2b⟩
def b146:PLift (Impossible (0x208100802040000000020000000000000,0x2002001069141210000108000000000000000)):=⟨k 9 5 8 0x94c0d9199168c0e4c429531ac368d0e729dd3b9ec0dc6614e57e6a3⟩
def b147:PLift (Impossible (0x8100802040000000020000000000000,0x2002201069141210000108000000000000000)):=⟨k 9 7 13 0x10b4c07785adf892f3c6193d25cf20ee6c0605d16b06cbe5eb42b8cd46891acb6b0b064e99ca554c8097344d1edab449928e16c0c68498ed5502796647c8802103230e76f91972b9db8ccc794e141224ca82ac4ba7398a81f13⟩
def b148:PLift (Impossible (0x8100802040000002001000000000000,0x1069141210000108020000000000000)):=⟨k 9 5 6 0xf5c43385a16096ee533dd8f120dc0b08ebf564d96e3⟩
def b149:PLift (Impossible (0x8100802040008000001000000000000,0x106914121000010a020000000000000)):=⟨k 9 6 12 0xf3629fa448588704b75cd235b81dda2d25d9cd43c4382dff13656db344a718650f010b01bed5ef2abc2fd873b825b291616534fb825b9cd3b8fb5b944ccb⟩
def b150:PLift (Impossible (0x8100802040000000001000000000000,0x106914121000810a020000000000000)):=⟨k 9 7 12 0x2ad33ddc6a026b5a9e014e1653545d12b42570c6fb62fc2c00e135355ae6c3f5023730f9aeaa95655cd1384d4dd99cd2df92ec0d435a5bf12ae65fb0497e33c8906f34d26a1c0190919eae7eb4cf12c26a763⟩
def b151:PLift (Impossible (0x8100802040008000400000000000000,0x1069141210000108021000000000000)):=⟨k 9 6 10 0xca3910432b4da2009f291c398a897ca004f6ce52054d1626111685b834b855b67aa54ecb⟩
def b152:PLift (Impossible (0x8100802040000000400000000000000,0x1069141210008108021000000000000)):=⟨k 9 7 10 0x45b15abe7a9391a21c0f6dd26c0da47d0eb27ddc683418230268b6c9dbb2b8f2d8809b1993e55218d6228d97e65b64eccd68958d9683579643157dbdcc2f002e1353aca93e1bca45b1342d96dae1ee9f28331498dfad54a99d59663⟩
def b153:PLift (Impossible (0x8100802040000000000000000000000,0x1069141210000108421000000000000)):=⟨k 9 6 10 0x3b646d9e951c20a4cf242b9a3334c723486d4cf31de59237c887c37c8f9dad9604f9794a37e5605589833⟩
def b154:PLift (Impossible (0x8100800443000000000000000000000,0x1069143210000000000000000000000)):=⟨k 9 5 9 0xecb51b9c109f5db6d134cb77e3a12f9cab500220c8012639823a3178ed29207e3⟩
def b155:PLift (Impossible (0x8100800442008000000000000000000,0x1069143211000000000000000000000)):=⟨k 9 5 7 0x50dbe3264fd9ecad3be5d5d38a7e340fe34a99af6f884fb225278a7e3⟩
def b156:PLift (Impossible (0x8100800442000000000000000000000,0x1069143211008000000000000000000)):=⟨k 9 6 9 0x1b2848e32df19cd8e52b11f75678ce6f81edf1341bf5eb27de89a0d5a6835f2dc91a6d567bb40ea3f1813e5ba6db1c8a2568439bd5db914f1df3⟩
def b157:PLift (Impossible (0x88100800460000000000000000000000,0x1069143212000000000000000000000)):=⟨k 9 4 6 0x1129bcb24ef994d52216bb54804c9205c3⟩
def b158:PLift (Impossible (0x8100800460000000000000000000000,0x81069143212000000000000000000000)):=⟨k 9 7 12 0x2ed527025aa00ec4d4c954008af72c4bc62fe96a6bb7801255abf9c578c5f2481a2a29789a264c13071c80d0b2bda0e557bead69afc32685c0078a062c6bf4d8d55aa349b2301fac561708188e76d9480392df236f5911c0eeb⟩
def b159:PLift (Impossible (0x8100820440000000000000000000000,0x1069143232000000000000000000000)):=⟨k 9 5 9 0x7a596e96bb4de27736b5db2a84f86eb85c0f72b4dced7c007396a72a93c62956e9cfc88b⟩
def b160:PLift (Impossible (0x8100800440020000000000000000000,0x1069163232000000000000000000000)):=⟨k 9 7 10 0x2984c776be7b28d11273614cc725c228a82153168b1fc5c0d75ee4515762c950fb445b29708873e5a81a1dac580d0b65b9dc268050ac4184d8224ab32a70b58b811613559758edf243c0993487c04703⟩
def b161:PLift (Impossible (0x8100800440000000000000000000000,0x1069163232020000000000000000000)):=⟨k 9 6 8 0x176c5e49266495a76b40acb872a53729a4d01911ad8bc924cd6849e1c0d4992ad7e09903e24206a4f8b⟩
def b162:PLift (Impossible (0x208100810040000000000000000000000,0x1069143610000000000000000000000)):=⟨k 9 6 11 0x2554909c194cb2eb4bb850556b11c0d2e0d3a4b83484cc6548196d062de7b56a46741cade232a116198ac3d862c1239b1e254bc5e632a16d3a603⟩
def b163:PLift (Impossible (0x8100810040080000000000000000000,0x201069143610000000000000000000000)):=⟨k 9 6 10 0x36d525d71c4bdab16c92ee555dc97e9dd71753dca1162509f4ba127c4c5831cb119c48ac8551801014c3397a24ce12ee67518220e9832402763⟩
def b164:PLift (Impossible (0x8900810040000000000000000000000,0x201069143610080000000000000000000)):=⟨k 9 4 5 0x40d4ca9ccb058b951003⟩
def b165:PLift (Impossible (0x8100818040000000000000000000000,0x201869143610080000000000000000000)):=⟨k 9 6 10 0xa9a891b26326ea3d409c0c558b2211a790671301b7cdd34009cedbbd28944975d681998ccb⟩
def b166:PLift (Impossible (0x8100810060000000000000000000000,0x20186914b610080000000000000000000)):=⟨k 9 6 9 0xecb13d287fa955bc4703e4a05e513163b49bf2649d100c959221937d840fed79b240f459965340f42032fbca9d386c99004c8b⟩
def b167:PLift (Impossible (0x8100810040000000000000000000000,0x20186914b630080000000000000000000)):=⟨k 9 6 8 0x10b078532c891699c99c16803b4a3275618e944b86990a009a6230533a395e962006391da4008d2b⟩
def b168:PLift (Impossible (0x8100c20040000000000000000000000,0x1069153610000000000000000000000)):=⟨k 9 6 9 0xb55e4ac843c8117ca275db852352e393075e284f221c0d571bd100c14e8ab1424d2f944f0495190ccb⟩
def b169:PLift (Impossible (0x8100c00040000000000000000000000,0x1069173610000000000000000000000)):=⟨k 9 6 10 0x4e78916b727324e2f81b01a9e0e544be2c595f4366ba80210ccb059a21f3b70f85159a402937e66a6092672ee418b35aa2098fe2d57c19e24e149bc2c80276442070b10970b42ceb⟩
def b170:PLift (Impossible (0x8110800840000000000000000000000,0x1069553610000000000000000000000)):=⟨k 9 5 9 0x72866c62b8475a921ae4a50313870b839edb1850f680e2b⟩
def b171:PLift (Impossible (0x8110808040000000000000000000000,0x1069553e10000000000000000000000)):=⟨k 9 6 8 0x5549842aa4c202cd6d9d490942c2da9a667384c40a70c12c8c461038ad568ed27df17fca8be6994ee04e560e246231bed0210ccb⟩
def b172:PLift (Impossible (0x8110800040000000000000000000000,0x106955be10000000000000000000000)):=⟨k 9 7 10 0xc4808bd16b106a2fc2b663b532020915ed62ac9567ed318e40715dd70b7505d4914fb62fb1acdc2b0db6c2334fe9df08665fa9a53bc06a76729b8309b5c83c304c1ead43808258e2b553cc50295763e982481558be6b432feb⟩
def b173:PLift (Impossible (0x88100800040000000000000000000000,0x1079553610000000000000000000000)):=⟨k 9 6 9 0x1f38ce209e3b549842a25c0f94ebe8b2d5c562bca859a6cec9c1fd7d9e21ad51210ba1a4312fcb95152025f640f6a25225f70621320aaa33accb⟩
def b174:PLift (Impossible (0x8500800042000000000000000000000,0x81079553610000000000000000000000)):=⟨k 9 7 12 0x2b2051cf12b2b6fbbe7c4468969408027598e78318e4c4d71c9d339be75190cf6ead206107f98192d8a23b1675a329826212f853ad12aec0967b6544be0b0c455c2950011ca90feb⟩
def b175:PLift (Impossible (0x8500800040000000000000000000000,0x81079553612000000000000000000000)):=⟨k 9 6 11 0x1d42baf749b674a353ac840cb2c5c24544bfa0182cd713a2c501f9f56325c7e80655f2487e5a304b392e0c76e141c03f33a1c912c8cf04a04821d6e80688c0614e2b⟩
def b176:PLift (Impossible (0x8100800040400000000000000000000,0x81479553610000000000000000000000)):=⟨k 9 5 7 0xcb6c9b227fd293fcfd32dd3f3b1b6428737eb8ac06e7242b1954643⟩
def b177:PLift (Impossible (0x8100800040000000000000000000000,0x81479553610400000000000000000000)):=⟨k 9 7 11 0x1bf403708805154eb11f4a325fa8bd2ac1d5ed21a9ccb95064afd61b5c84923a8ccb4265956e3972634ab15b7991d28c5589d92792d4265953e57746cd38aaab47b39bdcd11ac06cf3e9462a4b50b8d1d62912cb988c0b⟩
def b178:PLift (Impossible (0x300100800440800000000000000000000,0x9069141210000000000000000000000)):=⟨k 9 5 8 0xace1f396cf908c2cf9ce70886db64fb2e725de80f725be503e51664b407e3⟩
def b179:PLift (Impossible (0x10000200100800440800000000000000000000,0x109069141210000000000000000000000)):=⟨k 9 6 9 0xa9be7222ad221f365c3e48e923655a3ef1c0db935b8c4d0803c6a3749d30ae986d017493d1a1e364ad739e2b074ecb⟩
def b180:PLift (Impossible (0x4000000200100800440800000000000000000000,0x10000109069141210000000000000000000000)):=⟨k 9 7 12 0x1d60fca117c25bd9da0a8e651af84089d6d22da3abaca25220a8e68a51fbe10e478a0109d5c9b372d568b8e40dac4d0803c64b486a355ba609aee2354853b9cff35dae5f1018961489daf86ddfb4c4ecb⟩
def b181:PLift (Impossible (0x800200100800440800000000000000000000,0x4010000109069141210000000000000000000000)):=⟨k 9 6 9 0x18df74256d0ca93ea641dce76942595d2d6736cbf7c11b759d39db65e879616f9460bce2ada044c7680b2c320247e3⟩
def b182:PLift (Impossible (0x200100800440800000000000000000000,0x4010800109069141210000000000000000000000)):=⟨k 9 6 9 0x3983ba8f3dcb2b934228ce6a97d03951859162c749d276c8b2dba61c2e808a277c2db042242d5d6e9b3d9244d9646a3c603⟩
def b183:PLift (Impossible (0x300100810040800000000000000000000,0x9069141610000000000000000000000)):=⟨k 9 5 8 0x4b39e18f53a7d9678fe585c201482764e939cdd675e3⟩
def b184:PLift (Impossible (0x40200100810040800000000000000000000,0x109069141610000000000000000000000)):=⟨k 9 5 8 0x6c9d217fa0da9574c5285ceaebe889e2594697ced360fa91a385e068a3⟩
def b185:PLift (Impossible (0x2200100810040800000000000000000000,0x40109069141610000000000000000000000)):=⟨k 9 4 6 0x3a4db8a4e9925440d1a72720462b43⟩
def b186:PLift (Impossible (0x200100810040800000000000000000000,0x42109069141610000000000000000000000)):=⟨k 9 6 10 0x9b59119130f15b40478d06f8be0316b28edd08834cf2ec1074eb3c3c0370db42e984d2e11309a49a1b7cc46e4c5227a06c23e00f2461cc9383869e4689653549d80a16533⟩
def b187:PLift (Impossible (0x2001008000c0800000000000000000000,0x9069151610000000000000000000000)):=⟨k 9 5 7 0x13942fe4eb44444a2351926f8735c87cd4593d70b6b314f3a9312ac877a201853⟩
def b188:PLift (Impossible (0x200100800040c00000000000000000000,0x9069151690000000000000000000000)):=⟨k 9 5 7 0x196eb4fb952e45cad95d093842cc29ce589a046ba81149ced62673409a392feb⟩
def b189:PLift (Impossible (0x200100800040800000000000000000000,0x9069151690400000000000000000000)):=⟨k 9 7 10 0x10dd16f7e9b58ab13eb0cbdf0b546836480087d7291045751b4c125cb830399d65b64f620d106a831fd684f47ca146498fae174f6149ca14da9dd320ea28adba1129329dced1a7caf7c2a8d083b607cb74ceb9ce1407500a4c2ba614e2b⟩
def b190:PLift (Impossible (0x100300800440800000000000000000000,0x209069141210000000000000000000000)):=⟨k 9 5 10 0x256cb1e81eb9c80e061fb933c298895eb94c0ed407e347cf6590⟩
def b191:PLift (Impossible (0x300800440900000000000000000000,0x309069141210000000000000000000000)):=⟨k 9 3 4 0xad460b44e9a343⟩
def b192:PLift (Impossible (0x300800440800000000000000000000,0x309069141210100000000000000000000)):=⟨k 9 7 11 0x2b695f04747a249d23990a524bd649a18a4e98ada0c93a6e4d56d0ce77cc969d282ada11cf53079d2810c89d292d4261455b901f64c91cd56d110d46ca079581c34587f81bdeb9480a1ee5ea36b128c56a81ace99f3⟩
def b193:PLift (Impossible (0x300800040800000000000000000000,0x209069141610000000000000000000000)):=⟨k 9 7 14 0x2595b05c3263c0e16506ed45e49ee19eb1a9128562beb85a5475bd665d2f978942fe43b7f30742675e8d54482bc503c26462858886893318a8d601eb01af40207f95144003905953⟩
def b194:PLift (Impossible (0x2000100a00040800000000000000000000,0x209269141210000000000000000000000)):=⟨k 9 5 8 0x65a3c85119cdf3a575959a6047207915924e885da839a3ccb749d22bb1826e843⟩
def b195:PLift (Impossible (0x2100a00040800000000000000000000,0x2209269141210000000000000000000000)):=⟨k 9 5 8 0x18a5932c131aa107158277950a5d987c56c5ce508145952197e395109cc12f423cb⟩
def b196:PLift (Impossible (0x900a00040800000000000000000000,0x220b269141210000000000000000000000)):=⟨k 9 6 11 0x6ced2085af7a8ae5589380de38ea04f1b5f2b7ce61eb32e141a1c22059da4c3d7e5ca928731cb574cdcbd7409559cb3⟩
def b197:PLift (Impossible (0x100a00040800000000000000000000,0x220ba69141210000000000000000000000)):=⟨k 9 6 11 0x729514401f2157a56653f65307992d04ab362e46c5e4106ab8b5a92cee9e44924a571b7d8a4e15ef6a1658ccb3c900ae8b553a041b182a4c81d78c13054069ad093⟩
def b198:PLift (Impossible (0xa000100800040800000000000000000000,0x209269341210000000000000000000000)):=⟨k 9 5 9 0x19c56269373d658b839ccb1c8f04b29ae729ae7ea60894b1c497e168e963⟩
def b199:PLift (Impossible (0x8000100820040800000000000000000000,0x2209269341210000000000000000000000)):=⟨k 9 6 11 0x251e0873d83a2149a18cd33e9b9d315251e6744a237af06d8c0aac596640820acc688b⟩
def b200:PLift (Impossible (0x8000100800040800000000000000000000,0x2209269361210000000000000000000000)):=⟨k 9 6 11 0x76e97e0e74a2a85a44e075d6de0e79da843aca98bc0ab58b9962d6a2ada0b4c4d92b47432d07632cb85a1dab563c5c1893⟩
def b201:PLift (Impossible (0x40100800040800000000000000000000,0x8209269341210000000000000000000000)):=⟨k 9 7 10 0x1aa555de99aa47d8f07e7019215c20f1c69bb8c8b0c9d7a3b4d8a66094a1c59c3808b12c174027459d1f8d686824d1433f54cc13673274973c568d55e451158d0649064b7b3fd3826603⟩
def b202:PLift (Impossible (0x20000100808040800000000000000000000,0x8249269341210000000000000000000000)):=⟨k 9 4 6 0x6d699d6b854219fa3c634⟩
def b203:PLift (Impossible (0x900808040800000000000000000000,0x28249269341210000000000000000000000)):=⟨k 9 4 7 0xa571852a45052aaccc21ccb⟩
def b204:PLift (Impossible (0x100808040800000000000000000000,0x28249a69341210000000000000000000000)):=⟨k 9 7 12 0x94b1e747a44a2894168b698aa538c70706a99a3253212c1b1a0c8b652551ab1a68f2986444b1705836755add826b5799131683a1aab6769536273b6151a1332d5a641e312ad50838acc703⟩
def b205:PLift (Impossible (0x100800140800000000000000000000,0x8249269349210000000000000000000000)):=⟨k 9 4 8 0x3f2a4d3e03239a659cc128b01099949634⟩
def b206:PLift (Impossible (0x100800040800000000000000000000,0x8249269349310000000000000000000000)):=⟨k 9 7 13 0x4672f417990961b5a8c925296212020339a04251203a328d913c499e350664919cd12e0102b3b500734070c08f9326a3f1b0d864b425d1422a01064e39baa93809fa0870b12cf4a3c0080884bc6ef22d1d96e3⟩
def b207:PLift (Impossible (0x300800440040000000000000000000,0x9069141210800000000000000000000)):=⟨k 9 7 10 0xf564f8e396368329b299b24398a426d07260315b4089df3a4d1e981368080187132c553406f7d0c2689d70481e87536a680deb2267cc26c90803c02da55bc9eb566c9565260533b5a01cd269500ecb⟩
def b208:PLift (Impossible (0x300100800440040000000000000000000,0x9269141210800000000000000000000)):=⟨k 9 4 6 0xacc11b725a231480ba112873b46b2b⟩
def b209:PLift (Impossible (0x2200100800440040000000000000000000,0x109269141210800000000000000000000)):=⟨k 9 6 10 0x3245589869b1ea81133e64a2b68113be73352bc126f9d64b6d0c4150f9c8c568e54ba64b62cb⟩
def b210:PLift (Impossible (0x800200100800440040000000000000000000,0x2109269141210800000000000000000000)):=⟨k 9 5 7 0xe5225f725f2452267cf947b914091b24fbe1f74d16b138292cb⟩
def b211:PLift (Impossible (0x200100800440040000000000000000000,0x802109269141210800000000000000000000)):=⟨k 9 7 11 0xe50a224e55699342110f9b242b0b16f9db7679e4743e72341b6775a9fdf1087df0bba6bb58bf0c21db87d73c588a4c4876d8ecbe523c568e1585cbd4e47cb7cd9656db6f23a48c887ccd785816597cbf9ae762e9d33⟩
def b212:PLift (Impossible (0x1000100800440040000000000000000000,0x209269141210800000000000000000000)):=⟨k 9 6 10 0xacad7613691e3158e62ba9caf1ab306c477ba72b5d8c3c61e8b603130aa501c76212c76d8ecb⟩
def b213:PLift (Impossible (0x40100800440040000000000000000000,0x1209269141210800000000000000000000)):=⟨k 9 7 9 0x45c44b9cf032e9b8644fc4070990070d1d730c89e5b78313466b7958996df180f4998d01e7f2e1a0568f088009624cb6d1e1941ee5297ce0d59ad1ef89162ca66acfcc93f324d196d6afc8880763⟩
def b214:PLift (Impossible (0x8000100800440040000000000000000000,0x1249269141210800000000000000000000)):=⟨k 9 7 10 0xedae4a748c54cc2eb6e8a61256980938dba5d8be06592bde7422c576b17e4acc4b24d5116b9eca61138dac36b9f0327962b559230f123262c06e92a21fa291533456249331a74f2325dac4c0763⟩
def b215:PLift (Impossible (0x100800440040000000000000000000,0x9249269141210800000000000000000000)):=⟨k 9 4 5 0x328ac31232d81a2b1e032d12723⟩
def b216:PLift (Impossible (0x1000000110a00040040000000000000000000,0x9069141610800000000000000000000)):=⟨k 9 5 8 0x295924adc3a74931b0e8b1628cf8a1cd0b048f1b803⟩
def b217:PLift (Impossible (0x110a00040040000000000000000000,0x1000009069141610800000000000000000000)):=⟨k 9 7 10 0x2db47313965a748acd412010b3a58e958591d7b4d66c5e6912303ad92d4f474b1a3304aad00c2c74a75c4d1a225f0ce29560732b42dd98252b9128ec93a7297ac7685e64d441b1598d2b⟩
def b218:PLift (Impossible (0x110808040040000000000000000000,0x9069341610800000000000000000000)):=⟨k 9 6 9 0x1a9d3f274626ab6bb933868f1aef4cc449aad81a9345c2fd6c70ba2bbd894b172912700cb⟩
def b219:PLift (Impossible (0x110800040040000000000000000000,0x9069349610800000000000000000000)):=⟨k 9 6 12 0x32d523b30f3205d07933bd2173985d1d0e59b2dac8f7aca120653d00188c6f42b4c61e8b3ce1c66f9e0484b1d0feb⟩
def b220:PLift (Impossible (0x100800040140000000000000000000,0x9079141610800000000000000000000)):=⟨k 9 5 6 0x31b096bde82b0ce1e77b1397888bb234615953⟩
def b221:PLift (Impossible (0x100100810040040000000000000000000,0x9079141610900000000000000000000)):=⟨k 9 6 9 0x8480a4c2c8d49834029c45588d8ae669577c695f28ed2663b49bc0cebdda9520db88e50a8a7231f958e47802865b47bb118d0b⟩
def b222:PLift (Impossible (0x100100c00040040000000000000000000,0x9079151610900000000000000000000)):=⟨k 9 5 7 0x1c0578e5f963829c81c944b9c856858ed8a6a157e494ab32f08eb⟩
def b223:PLift (Impossible (0x100100800040040000000000000000000,0x9079551610900000000000000000000)):=⟨k 9 6 9 0x18af9a0e44278a444b60eca2cc89c98160944ef7421963340b0a7acb2792a0ae1315ee6841084275360f76e4b5198cd129192d11816d58a95222de87c54a34e442fcb⟩
def b224:PLift (Impossible (0x500800040041000000000000000000,0x109079141610900000000000000000000)):=⟨k 9 5 9 0x10930c827fd1e659f56287456a8483d83acf275e8f1cd0c7203a4a571a9e4811853⟩
def b225:PLift (Impossible (0x100c00040041000000000000000000,0x109479141610900000000000000000000)):=⟨k 9 6 11 0x128d6705371b43e072d4630db68d1eb04a2c487bd233e5e666cf162b9bc17ca546a17bf149c5224ca8b0c9d70523⟩
def b226:PLift (Impossible (0x100810040041000000000000000000,0x109479541610900000000000000000000)):=⟨k 9 6 9 0x72f108d1db00999968c9217e119293857bc76a12290322423add62b349b041a5ebbdb8798d2b⟩
def b227:PLift (Impossible (0x100800040041000000000000000000,0x109479551610900000000000000000000)):=⟨k 9 6 9 0x428545b852130c9d0d82281a6869c58594222ea981619a3d142f8856b8fcc29e5c245853509a365166802cf3ddc2b997cb394a0a615826c057f2deb⟩
def b228:PLift (Impossible (0x1000000100800040040000100000000000000,0x109079141610901000000000000000000)):=⟨k 9 6 10 0x8a1dc04a59203aa6c93a0d607ca6129c114006c91ae9468c7e5e227850e829568573a8ad56997e4d5a4d0a8ad2fc0c907d4d03e2a7215e2278579685953⟩
def b229:PLift (Impossible (0x100000000100800040040000100000000000000,0x1000109079141610901000000000000000000)):=⟨k 9 6 13 0x10a64f96611300855c6deb84aadb8db570a54d9274f2310a358503e414f596428d59511984dca3a186a2a6d331a5434f962b7113ce907b564b4a9816ece1217c51a92b⟩
def b230:PLift (Impossible (0x10000000000100800040040000100000000000000,0x101000109079141610901000000000000000000)):=⟨k 9 6 12 0x4da6c3a653d26d82c183dab55af559a1aad6aee37a35b874f798d5ace9b4df2f78ad1600a650da956951e855ab82d19a28521719a1544cd214f2da8472b5a92b⟩
def b231:PLift (Impossible (0x100800040040000100000000000000,0x10101000109079141610901000000000000000000)):=⟨k 9 6 11 0x113114790a6ae2b98d8a0aa26cb89d78a356593aff435a1365656adea841016ca6c7a3a51eca94a1f110d8ad05420c76b15c3f2e46a33d51905953⟩
def b232:PLift (Impossible (0x1000000100800040040000001000000000000,0x109079141610901000100000000000000)):=⟨k 9 5 9 0x426800e4d1c6b03c26a2b13c2315c3a1d28f0c72ccb2ab68b2db436aed4005153⟩
def b233:PLift (Impossible (0x100800040040000001000000000000,0x1000109079141610901000100000000000000)):=⟨k 9 6 11 0x19207a10abb3c03deb95ac902fe9ab2cbde6c2c98db6a37a1cb32cbb0a984dca3a3d353a5e8e9b4c5509473a353d233a1a8464e27544d09152cd168f6ac4694e4fd4f2f5b25ab2a113⟩
def b234:PLift (Impossible (0x1000000100800040040000000000100000000,0x109079141610901000101000000000000)):=⟨k 9 7 10 0x4261314f1fd4cdfa726c97485050398009b95402954c0b3484d43e99e2c0d23c16073a1b2d0019280807514639665368bcf8ee536298115307ca3bc5295a9e515fc649da4ad1edc2749cad3af399302dab⟩
def b235:PLift (Impossible (0x1000000100800040040000000000000000000,0x109079141610901000101000100000000)):=⟨k 9 7 12 0xb74ab22ddaf2c15a9c06ba2d4612b8a62943cc863cf95afb70bcb04a1e63966592a7b9322ada231b571cd968182da748a35709963f3cbf198d3a5adac95342cc685395ad475a2803216df2b085d0c0b64a118e12dc0beb⟩
def b236:PLift (Impossible (0x100800040040000000000000000000,0x1000109079141610901000101000000000000)):=⟨k 9 6 9 0x1cb50b9af4cf797147656429ef6a8e6ab5168607227a2a5a79bc1f41ab02cd2f7a26cd14231cb3⟩
def b237:PLift (Impossible (0xa000500a00040000000000000000000000,0x9069141210840000000000000000000)):=⟨k 9 4 6 0x20c131e42396afdc9a19763⟩
def b238:PLift (Impossible (0x8000500a00040000000000000000000000,0x2009069141210840000000000000000000)):=⟨k 9 7 15 0xb5a841ee4b0a1079b138589cb64bce11e6bb729b537585c2c996059ecdb390f2e72cbb495900aff274ca3d0d289003748942004b26ab54d9478c4d869cdf390d8b9da6355a4775527e590f7d694e6220fa633699d8ccb⟩
def b239:PLift (Impossible (0xa000500800040000000000000000000000,0x9069341210840000000000000000000)):=⟨k 9 6 9 0x7e516856b35cf53da6316d6456a394e75b98a5883c2c96e931b9ad961532274c84a4b1067b5418faec7abf5e7f03db22c66188cb⟩
def b240:PLift (Impossible (0x8000500800060000000000000000000000,0x2009069341210840000000000000000000)):=⟨k 9 7 13 0x1db820bfa50783506062317a066b83eeac51640c8741cd32ef9f292e520b341978e99f8d43c2fc2a7d68cc88774982e8188c957eb04eb55d3bf3fa64a3c22860863b4dac7913134da737ebd1c93⟩
def b241:PLift (Impossible (0x28000500800040000000000000000000000,0x2009069341230840000000000000000000)):=⟨k 9 4 7 0x13685ecb641e659fe7eb94b8ccb55fbe5983⟩
def b242:PLift (Impossible (0x8000500800040000000000000000000000,0x22009069341230840000000000000000000)):=⟨k 9 7 15 0xf2425859c1b4cb27c3c8568d46dc1ecca6c355959a3e608399d63b5c6c599643d2bdf49220d4e31196573a481c35925ceca682b9f29970e5acbf30ae15cea76ab65c0b38599317f9c232e107d0a6739ae12d1005a510fbf07a3⟩
def b243:PLift (Impossible (0x2000500a00040000000000000000000000,0x8009069141210840000000000000000000)):=⟨k 9 6 11 0xa7eaf2ce2ac930648ac9274822564319c29778bc8026a7f23dadd6afb1582439930cb04900491e47f98a1e683152612c56798a21e523fcc579193049f7f4c8cc623⟩
def b244:PLift (Impossible (0x20000500a00040000000000000000000000,0xa009069141210840000000000000000000)):=⟨k 9 6 11 0x482608a9b678cf6952835501a403944c725cf19960a07ac12ebe721d85662b146782719825074365a65e06ab2466036af155c9c1623⟩
def b245:PLift (Impossible (0x2500a00040000000000000000000000,0x2a009069141210840000000000000000000)):=⟨k 9 7 13 0x54bd4d33c2a0cc91592983ae1414278fc886b3588f9f9c26e40491e7ba8e16af18bca29f842475357b8724e6311c25932661eb2cd9138871e62c55973260c5316ace26cad918c18a62e0b⟩
def b246:PLift (Impossible (0xd00a00040000000000000000000000,0x2a00b069141210840000000000000000000)):=⟨k 9 6 10 0x66a11a90ed456e50b05d01970be9ca20e18532c79d0ed2821220f304a1d8b566ea758347bd64c0736232deb01b2c6a422dc78d4f2e06b96bb438878ae11e3119623⟩
def b247:PLift (Impossible (0x500a00040000000000000000000000,0x2a00b869141210840000000000000000000)):=⟨k 9 5 8 0x14a8a204b447f98a33cf6ab06b103cc13078ac52b362d76c5e4b48683⟩
def b248:PLift (Impossible (0x40002500808040000000000000000000000,0x8009069341210840000000000000000000)):=⟨k 9 4 7 0x20d55a2409322660cff30574e402e514a3⟩
def b249:PLift (Impossible (0x2500808040000000000000000000000,0x48009069341210840000000000000000000)):=⟨k 9 7 10 0x1495a5582ea344b178b131d1fedb2f04c4988c9aa99315bc8b89ab790119299159d26d6298b3228e46d3788644254e84973a83a593e1c2da3f93312124ec60d862c92e7ca3a132b7683⟩
def b250:PLift (Impossible (0x502808040000000000000000000000,0x800b069341210840000000000000000000)):=⟨k 9 5 10 0x34dd07b2b8c409d37aa183652c598a4d0d521dd06c3⟩
def b251:PLift (Impossible (0x500808040000000000000000000000,0x800b06b341210840000000000000000000)):=⟨k 9 7 11 0x129aef49a6729aef4c22e0691156192a62c94c9f3941c9d322c94abb1fa6bfa1ce5394f132a66c50343ba0d56e52b08411ed5a91be6094322c1da0cab0c533ca31156e59299f0c101f0b1616734cb22c4b⟩
def b252:PLift (Impossible (0x200040500800140000000000000000000000,0x8009069349210840000000000000000000)):=⟨k 9 4 6 0x6b7cace2bf4fd628a8d6d8ef990⟩
def b253:PLift (Impossible (0x200040500800040000000000000000000000,0x8009069349310840000000000000000000)):=⟨k 9 7 9 0x567819f5961c30bf5027a99e925f3e16301b67966736598a5f60cb1519a0386e32db2405d132663879625ccd73e26470be55c21eae88a46c77ce0687006ad82045ba8b32bdca768056781022e152f16724dcb⟩
def b254:PLift (Impossible (0x40500800040000000000000000000000,0x208009069349210840000000000000000000)):=⟨k 9 6 10 0xb5749918644e7da877070e64260f32212da6990f7b49930f47f913f6814488b8da09c1ca549930cbc6d208970ef9be5cf129264cfac49ca4726299f1f9264c1fa26603⟩
def b255:PLift (Impossible (0x500800048000000000000000000000,0x8049069349210840000000000000000000)):=⟨k 9 6 9 0x89006b4cec4819cd0658f144f71ebf5c93d58ee88930766c605fafd60833fa68bf39769c6149962001232d09e3⟩
def b256:PLift (Impossible (0x500800040200000000000000000000,0x8049069349218840000000000000000000)):=⟨k 9 6 13 0x735d7e9244acfbda91473450c99157e394c50255b2d22c8619b2dcf29b248ee7c06292bb219a65f8017f5d2bf3a1b6a44d4ed4880bb54a32c4b⟩
def b257:PLift (Impossible (0x500800040008000000000000000000,0x8049069349218a40000000000000000000)):=⟨k 9 7 11 0x39a7dc1841d6cb75b3c838c06d90969343254da72cf6b12c7d6eb67fd0ed02ca825c9395561f13683313d560e01f98cd80fb4cb12fafe98a82436a1cd02256bb746535d4a8059e4cb12d96e3196e93fe0822da950065b8d17e7e3⟩
def b258:PLift (Impossible (0x8000000500800040000000000000000000000,0x8049069349218a48000000000000000000)):=⟨k 9 6 10 0x19aa5e4807950d6ed396ca540ad36a092617ca42c9c803f3f5fbdf98501ca97eb95e526b358924e2b⟩
def b259:PLift (Impossible (0x200000500800040000000000000000000000,0x8008049069349218a48000000000000000000)):=⟨k 9 6 9 0x355567365a5397c36886789257949996a9dad12e5858cd7057be8a48ac57081329c2dcb35a0425c93⟩
def b260:PLift (Impossible (0x500800040000000000000000000000,0x8208049069349218a48000000000000000000)):=⟨k 9 6 12 0x9130b1ab6c1909312074609f4c10af7f461a40c493819af8b3c92439db006b856eb85f28976a4563457e789da9495edd5cff19964a4773c48f2e2cac6a9dac2e49d33⟩
def b261:PLift (Impossible (0x40000100c00040000100000000000000000,0x9469141210840000000000000000000)):=⟨k 9 6 11 0x5a8b64e0d315b98374581772165eed4e06d92f290f59ac37a51a658ef444f1638a440878275ab339b89066440daacd66a8e0b⟩
def b262:PLift (Impossible (0x40000100810040000100000000000000000,0x9469541210840000000000000000000)):=⟨k 9 6 9 0xf2edd96a5eeccaf8689072958d345b0741b41996646aca1907545f15884c5354b8c6991d4d56623⟩
def b263:PLift (Impossible (0x40000100800040400100000000000000000,0x9469551210840000000000000000000)):=⟨k 9 5 10 0x1f69510dbd0190a6d443a4351d92b1b9c247539f15884d18746f4354365a23⟩
def b264:PLift (Impossible (0x40000100800040000100000000000000000,0x9469551210c40000000000000000000)):=⟨k 9 6 10 0xdb269bca759539e147932c1a26a3846b6b40a5282b327ac568cd00f451d3a1ac89964887cd1500d6d5ae83ac9691ccb5182e44b4ca060a8de959a13⟩
def b265:PLift (Impossible (0x2040100800040000100000000000000000,0x40009469141210840000000000000000000)):=⟨k 9 7 13 0x567f36425a33c900acf22440cb75a79e0246523b28aecae5c691689092476429567e59d1d6ab244178996d34d2ee876a609141644dc6cbaa95cb92584f525c5660c0499c2bb8aab394910931291cb3⟩
def b266:PLift (Impossible (0x3000100800040000100000000000000000,0x40049469141210840000000000000000000)):=⟨k 9 6 11 0x5a931f88765bb5a276f16116ea4c50659cd95b2719d3054f13678e34e7aa8ae107abb5993d7aa3422e0c0daacd4153⟩
def b267:PLift (Impossible (0xa000100800040000100000000000000000,0x41049469141210840000000000000000000)):=⟨k 9 5 10 0x256a6ab3d483356cbdda941a9e2b3accf1cee4d86eacf3226f5ea917d55ad41d31ca73⟩
def b268:PLift (Impossible (0x2000300800040000100000000000000000,0x49049469141210840000000000000000000)):=⟨k 9 5 7 0x3174524cb349d259c257b2d13bf31491158a099b8f54d215953⟩
def b269:PLift (Impossible (0x2000100800040000100000000000000000,0x49049669141210840000000000000000000)):=⟨k 9 7 11 0x18ed0522d7e7ca14fc54b8dae39aedc3ec2a76b45b61f9b2a724517d5b2c69c341e21950e7ed70ed3f3a48706815a4d4e4d34dbe52c066a4ed6baa97719333ccb7f234a73b5a879d3754084f5853⟩
def b270:PLift (Impossible (0x100100c00040000100000000000000000,0x42009469141210840000000000000000000)):=⟨k 9 6 8 0x35445a9d5805c6228b61a279540c525e2957d2ba90b9e2cf342f152827b489108b9cf20b⟩
def b271:PLift (Impossible (0x500100800040000100000000000000000,0x42009469541210840000000000000000000)):=⟨k 9 5 8 0x4c8912d1f6b4c989d0053c4988732b05408508f8b⟩
def b272:PLift (Impossible (0x140100800040000100000000000000000,0x42409469541210840000000000000000000)):=⟨k 9 4 4 0x69f3d32852cfd42bea8de858b3⟩
def b273:PLift (Impossible (0x40000100100800040000100000000000000000,0x42449469541210840000000000000000000)):=⟨k 9 6 9 0x10ac55186458a00b2db0484e550fa295e2e57a9e2a1fc4a72274ae5cb84505b8cb2ca44756db9c9d70326e723436d108c8a799a489cb3⟩
def b274:PLift (Impossible (0x100100800040000100000000000000000,0x40042449469541210840000000000000000000)):=⟨k 9 6 12 0x13943f88947845058e4694310e459a1e4ae5dce9919ac5a117382cd3458cd1a5085ea6cb30a759438d0720fc588c9681e1b5bbc138ea6a1fe5a73⟩
def b275:PLift (Impossible (0x40100800040000100000000000000000,0x42109469141210840000000000000000000)):=⟨k 9 5 9 0x699cd4e5e19e752cf97016700965932c8b0549c305304f3c8531665b4c9eb⟩
def b276:PLift (Impossible (0x400100800040000100000000000000000,0x42149469141210840000000000000000000)):=⟨k 9 6 10 0x2da67897622512ed33dd33b4f4603489458a273268029a2be52bfcf032b271c178a5471e57cd53e76b7c8a80cfd42bc8768538f54a9d96297c91644d0b⟩
def b277:PLift (Impossible (0x1000100800040000100000000000000000,0x42549469141210840000000000000000000)):=⟨k 9 6 9 0x65d3be49742108c8b6523c5884cb68664619b2dc7aa9c51d4dcac5c211910e6883e6ca0cd4153⟩
def b278:PLift (Impossible (0x200100800040000100000000000000000,0x43549469141210840000000000000000000)):=⟨k 9 6 10 0x1f993d248baa429c4b247958e5398a48b832cab3233a7ea45a3568af986741f3b5be40cc323523119ad3e00d11953⟩
def b279:PLift (Impossible (0x100800040000100000000000000000,0x43749469141210840000000000000000000)):=⟨k 9 6 8 0x1f32723e1619d0196f2b03b5aa1872a7474c29d29504e4ae753883a7c59292a8619d28b⟩
def b280:PLift (Impossible (0x100100a00040000008000000000000000,0x9469141210840100000000000000000)):=⟨k 9 6 10 0x28cd7aa5002a83ba71582703967910158edc0db62b4a96609426f942317b53acbd8b6140b29cc0b⟩
def b281:PLift (Impossible (0x100100808040000008000000000000000,0x9469341210840100000000000000000)):=⟨k 9 5 9 0x4b110fb0aa872a7da24e1fa310523c3628c2d0b72c12e56215499e589c0e944b⟩
def b282:PLift (Impossible (0x140100800040000008000000000000000,0x9469349210840100000000000000000)):=⟨k 9 5 8 0x5ad70240a847bb9624ebe7dd0d6db3cf719af2d8e598500e921c73c022258b3⟩
def b283:PLift (Impossible (0x8100100800040000008000000000000000,0x49469349210840100000000000000000)):=⟨k 9 5 7 0x18afcc51220c1acd03e176a8443171aa85625d2404b77163⟩
def b284:PLift (Impossible (0x1100100800040000008000000000000000,0x8049469349210840100000000000000000)):=⟨k 9 5 7 0xda84848ae99cd1ca73a4d24b9910508ca9bed4ac20da20870d96e3⟩
def b285:PLift (Impossible (0x40000100100800040000008000000000000000,0x9049469349210840100000000000000000)):=⟨k 9 5 9 0x255cff516614836c9bb911c7cadb446839749fd4b3c40befda73ec054385dd3⟩
def b286:PLift (Impossible (0x100100800040000008000000000000000,0x40009049469349210840100000000000000000)):=⟨k 9 7 11 0x5ad09bbb4c6dce55cf16051899bbc2561c3c9b995392e46a51036e5c9cced9620cc684c9604acaa0d48e5aa459ce72935f394fab2dcc2e598ed0ac47eb08d79e44366394a173f511b8d95cf2aa5dcbd512d11e312841a73⟩
def b287:PLift (Impossible (0x100100800440000000400000000000000,0x9469141210840108000000000000000)):=⟨k 9 6 9 0x8d6efc73275e67962340b994e62bf23e7cb6cdc97e61e5c4dce727cc866911ba4d12c4e19a4eb8b48d4eb69530f9a30ae689c2e399e2aec1693daecb⟩
def b288:PLift (Impossible (0x140100800040000000400000000000000,0x9469141610840108000000000000000)):=⟨k 9 6 8 0x34f9e35592e06d1ad542b0196d1bc59d66b3c10ac0b311aa5ec00e599a453633a153a2e65921dd3⟩
def b289:PLift (Impossible (0x100104800040000000400000000000000,0x49469141610840108000000000000000)):=⟨k 9 5 8 0x3ad25b258d62a8ba18f29f2e41a11e28d48cd2624173⟩
def b290:PLift (Impossible (0x40000100100800040000000400000000000000,0x4946d141610840108000000000000000)):=⟨k 9 6 11 0x6b4880f6542110b1c9da4efe4a1f442cc886b652e7d19e6b442cdc829ebf5161932856a391b3dc89f4234c8b3c36e72ccd2edf9628ef4664a60b994dc276fc08669122022b1dd3⟩
def b291:PLift (Impossible (0x4100100800040000000400000000000000,0x4000004946d141610840108000000000000000)):=⟨k 9 6 11 0x216a1e14a2e2465bbad2a70b4dbd3146878ade2ed3709a50ae2d36d1784cd254848d7230db8a54e0bf4eb72ae63⟩
def b292:PLift (Impossible (0x100100800040000000400000000000000,0x4000404946d141610840108000000000000000)):=⟨k 9 6 13 0x396dad33a3301a672e7227375cce439dbf5c00b9b902e410a4a923de629517435b75d418dea58ecf53e4a0ce8de14b9a6d918cd93ccf75d410db9d8d36ef45c91a8c2e1031c1213⟩
def b293:PLift (Impossible (0x100100800440000000000000000000000,0x9469141210840108400000000000000)):=⟨k 9 6 9 0x6da94846dadb62bada745961a566469f2cf99a726f174a3c2e06d363161b40615058168a97a18e1e24e485d29d6ca01471643⟩
def b294:PLift (Impossible (0x100100800040000400000000000000000,0x9469141610840108400000000000000)):=⟨k 9 7 12 0x5678ad6f0eb3c2b23cd4983c319a78bb30b2af720a4b78725e130b5b47f72698cd7e7637da95c28a082f8a2b9c85213f58b7acb13ef05f2dadcbe4dd305c28ef7c9660b1df141a92725dcd90595342eb2e483a834d0ba643⟩
def b295:PLift (Impossible (0x100100800040400000000000000000000,0x9469141610840508400000000000000)):=⟨k 9 6 10 0x1540bc71d8dce58ee80994a2c526890ae2ed38414428b11aaa928b8939a0d024b7ba7250f16743⟩
def b296:PLift (Impossible (0x100100800040010000000000000000000,0x9469141610c40508400000000000000)):=⟨k 9 6 11 0xad91bb97aca925daaad17056b6e885f11a78716f39dbf4a71a7a25a5cdd9e5749422a26d43cb9a73b5a141b4a885c12242b8b119a8f25bb90af250bba70916743⟩
def b297:PLift (Impossible (0x100100800040000000000000000000000,0x9469141610c50508400000000000000)):=⟨k 9 6 11 0x6699425cbec91c18d5e94ef2a32c069f129d8dc8ac2ae9ded33c29ebc708087dcb3179947304a9218bf798332a60b8405e722362b7daec524570db9f2e5efb44695cb3⟩
def b298:PLift (Impossible (0x2000100a00040000000400000000000000,0x109469141210840100000000000000000)):=⟨k 9 6 8 0x2b222b2a4c733432eb2656334a779da6301a239dbe543653ee835b80cee8f5c573b4ce09f3c4643⟩
def b299:PLift (Impossible (0x3000100800040000000400000000000000,0x109469341210840100000000000000000)):=⟨k 9 6 11 0x1575234d48d2688cc39a94e0d10b848acb72f529ca0258a88d35a347ae2bdc997f5ccd6da43c50f6cc48b5498e625738fb5d96e3⟩
def b300:PLift (Impossible (0x202200100800040000000400000000000000,0x1109469341210840100000000000000000)):=⟨k 9 6 12 0xb35c397222d0850eb5eb6572ea0893cf54db9295375b27e504693539c8e76da7eef0e6ef7969348ac69c44b822743b5aa2e94fd22663⟩
def b301:PLift (Impossible (0x2200100800040000000400000000000000,0x201109469341210840100000000000000000)):=⟨k 9 6 11 0xa9648568b5f9aa44b863b7e91794d62492c6936b9864b7fa491a55e49e166b6e8eddc6d71cfd6587c21f4cb4278e4d96d3724818d47ea55e59f52359af540c5d349b63e819a93⟩
def b302:PLift (Impossible (0x2000300800040000000400000000000000,0x1309469341210840100000000000000000)):=⟨k 9 5 9 0x9b658e4152a2194dd68130e5a8851d920d10a06889646b686e3⟩
def b303:PLift (Impossible (0xa000100800040000000400000000000000,0x1309669341210840100000000000000000)):=⟨k 9 5 12 0x870f52195836e9c09a9c91982dae7201364645d274587ad136567205b5c743⟩
def b304:PLift (Impossible (0x2000100800040000000400000000000000,0x9309669341210840100000000000000000)):=⟨k 9 6 14 0x89b1aba4021030a4f5486a8a99ef89ea9019b4cd49f0c571aef147a1cd5eecb281c72d16c4b335b029f2c88e3152025a0c574bbaf0c55c0de2318a4dd6ea91341993⟩
def b305:PLift (Impossible (0x2000100a00040000000000000000000000,0x109469141210840100400000000000000)):=⟨k 9 6 9 0x59a07baf978b65e2889a7c9f3ec949b285e95b24c637a4a1f206b2dbe4c48359be4238aeb27996763⟩
def b306:PLift (Impossible (0x3000100800040000000000000000000000,0x109469341210840100400000000000000)):=⟨k 9 6 11 0x11354f74d54e6ab5b83455a84fd485938e8273098ed39bc3b14354a89cecb62a44d54e62b8cc56cf39da458adfae4b548521392f5952e863⟩
def b307:PLift (Impossible (0xa000100800040000000000000000000000,0x1109469341210840100400000000000000)):=⟨k 9 5 8 0x3f38afc52673588144cc5a838625d6ddab54191617593ca179666b7c9c763⟩
def b308:PLift (Impossible (0x2040100800040000000000000000000000,0x9109469341210840100400000000000000)):=⟨k 9 6 11 0x72b2ed1161ed3447d46d22ec71ced360cf62a8ad37e88ac74cf0995f76b54478cfa154222d49a4dc22daf4e4f3cc271cb1215bc9f2e58e2c683c56230f2acb8b1933⟩
def b309:PLift (Impossible (0x2000100800048000000000000000000000,0x9149469341210840100400000000000000)):=⟨k 9 4 5 0x16b428ceeb5dfcb04f9565c763⟩
def b310:PLift (Impossible (0x2000100800040000000000000000000000,0x9149469341218840100400000000000000)):=⟨k 9 7 12 0x93795f86cf29643b42b7573dd70b1dbcb634e6a8dfe5d642bbadc73157e16d1a9167bb5baa44eb2e24f9e251c9bad93e466cf95cf625ad70295ac8ac794dd6a8be0d39ecb41e2f9ec441a53868c4b1a4d75fa93c969cd52fc0a31a93⟩
def b311:PLift (Impossible (0x100810040000000000000000000000,0x2109469141210840100000000000000000)):=⟨k 9 6 12 0x1e4b254aa679cad16f33e92909e2c81196d1a687d27122ce8a860370928b68d343d171254e8b7acf30e0ec22de18563068c28c3c4a97d09b6c603442112b3c9d703⟩
def b312:PLift (Impossible (0x100800040400000000000000000000,0x2109469151210840100000000000000000)):=⟨k 9 5 7 0x5743f775a00ddcbd9a22287c75b2c29824a8e5a3eb⟩
def b313:PLift (Impossible (0x100c00040000000000000000000000,0x2109469151210c40100000000000000000)):=⟨k 9 6 15 0x94f922a6e50bbe2486a3c6ce4cc184a4ba7640b64345205687ea5080de45d2c90f81ced3e032c8d69d6f5a28530c94b814b37087cc36dd3223e4d887b051c169962d1604a8b⟩
def b314:PLift (Impossible (0x100800040000400000000000000000,0x2109469551210c40100000000000000000)):=⟨k 9 5 7 0x3a882ca9c868a140ce5747d679c60d2a9d7b4abf5dd3⟩
def b315:PLift (Impossible (0x100800040000000000000000000000,0x2109469551210c40500000000000000000)):=⟨k 9 7 13 0x256a2c50f364c4ee98b133a79db0315b089205d30a60b6276bd68feb8af97063f5ed291d60b3a524594364c03a0d679baff7f27b879de634066f58ad1a03721f58906f14d46e58ad35a9435aaed6202b⟩
def b316:PLift (Impossible (0x20340010800040000000000000000000000,0x1169141000000000000000000000000)):=⟨k 9 6 10 0x2329cc5cf9ac6ab39db385a5dfa9c947986d3079c394e69966983ddc9942e4970b6983de16913abe4d565340c3⟩
def b317:PLift (Impossible (0x340010800040200000000000000000000,0x20001169141000000000000000000000000)):=⟨k 9 5 9 0x72f106fca351bcd4b98f3d4e528e16c332a33c4fab6c98c132ddc82a6b1e26555683⟩
def b318:PLift (Impossible (0x340010800040004000000000000000000,0x20001169141000200000000000000000000)):=⟨k 9 5 9 0x2d403b46b8c8560b468525cf89f240b59da5039ea4dbe54b8c4c082a4b⟩
def b319:PLift (Impossible (0x340010800040000000000000000000000,0x20001169141000204000000000000000000)):=⟨k 9 7 11 0x724c17722729770e6ab46b41c9206bd73d49554fb51b62a8e9b0f52185be5f371b14ed37521b0d1ad2e39f130db0e97cdf33f590e490438170aa8d6d4f920415718d42b6b8dfcce130a06b4b211ce4b⟩
def b320:PLift (Impossible (0x240010800240000000000000000000000,0x101169141000000000000000000000000)):=⟨k 9 7 11 0x45900df9704531502c148675db33902d880bb57555f055e5e0d402ec634d52c4dcf9fa37ac165b0d454a453cc90d39bed94ce5a9c96ea05754b549c8cb698927add5a83c6cd15563b48b1261943dd60feb⟩
def b321:PLift (Impossible (0x244010880040000000000000000000000,0x101169141200000000000000000000000)):=⟨k 9 5 7 0xe6ef05a6006d6f90e3e6464590dd2d4d2789c312b7cc338923d5a1cc6b⟩
def b322:PLift (Impossible (0x240010880044000000000000000000000,0x105169141200000000000000000000000)):=⟨k 9 5 7 0x25690f0c530c26799ba354115ed3960352ae8886ac6ea44357583⟩
def b323:PLift (Impossible (0x240010880040000000000000000000000,0x105169141204000000000000000000000)):=⟨k 9 6 9 0x8416c09360190e6d94a23228044089c267ba99a4212202e4b559a30fccd119d2d92c6b4af56bd49516ad7a1db23920e63b76a8ac09354a91874fd610cfeb⟩
def b324:PLift (Impossible (0x240010800040800000000000000000000,0x1011691c1200000000000000000000000)):=⟨k 9 6 9 0x29b3c5240e99e6b96076e8f08eb850e00c48d614c14692cd1694d52609b19cd6a1320433531de96b53526c4c76e0feb⟩
def b325:PLift (Impossible (0x2240010800040000000000000000000000,0x1011691c1200800000000000000000000)):=⟨k 9 6 8 0x290ef04c9aaa7b7eb31e246b22739ca59497a921b04cf28c3a69c95a041993a57d644eeb2da3421b2139d13⟩
def b326:PLift (Impossible (0x240010800040040000000000000000000,0x21011691c1200800000000000000000000)):=⟨k 9 7 11 0x2db15e3804e7b89652458d4722281f5ea7a8b6bd6e7ce7082b9c85610f3e4d9f088bb5bf5278187355a4455b33489eb3960652f9cc5ed4f27291fd663c6c25eeb75897c8461d31ccb069ccd4bc696525e2c774bc6844c151ba548fac6b⟩
def b327:PLift (Impossible (0x240010800040000000000000000000000,0x21011691c1200840000000000000000000)):=⟨k 9 5 8 0x1a6950b2544a6ab489accb24375a956445c6b960ed6a4502f0a272feb⟩
def b328:PLift (Impossible (0xa04010800040000000000000000000000,0x41169141000000000000000000000000)):=⟨k 9 6 10 0x65b941e11771a77faab7666d3eadc6c2acd29965025731b65e88ddb2f46643d581642471346913649d9bcd7190d5d5de7aa7cea8aa34e7982c9684a75bd72e1431f2d4602d3e6941a48c6b⟩
def b329:PLift (Impossible (0x206010800040000000000000000000000,0x841169141000000000000000000000000)):=⟨k 9 7 13 0x166b573cf13c1a24bd64f018aa50ab53e2f25831d663c4fd64bc1f4d59be4c3a5c70ba73ae17c829ad365b94f9eadf3acc6855a9816b02bad46fac97cb64620498f472371628c783666e91a2ca334a20e971bd384ba40aeb949d385a7d9020a7a723⟩
def b330:PLift (Impossible (0x2002040108000c0000000000000000000000,0x843169141000000000000000000000000)):=⟨k 9 5 8 0x94ad63158e98a015d729d3b664b8160d99865abe8b5c1bd4d6abe7bd3⟩
def b331:PLift (Impossible (0x200204010800044000000000000000000000,0x843169141080000000000000000000000)):=⟨k 9 5 6 0x1cb9e37ddfd3647add63535a2910ad8af4a4333⟩
def b332:PLift (Impossible (0x200204010800040200000000000000000000,0x843169141084000000000000000000000)):=⟨k 9 4 5 0x117296b66879c522d2a9bc8b⟩
def b333:PLift (Impossible (0x200204010800040000000000000000000000,0x843169141084200000000000000000000)):=⟨k 9 6 11 0xf355c6f1cf3379ae437ff32c93308f2e5c4d8ae3994d71b65dcb8a4a67366f21a2cde675cab304c8666aaf4c09aa55bdd3d076e2d76e4149b5e15914db1cd609e0ccc0b⟩
def b334:PLift (Impossible (0x2040108000c0000000000000000000000,0x200843169141000000000000000000000000)):=⟨k 9 6 12 0x1721cb2fe4f35566b31ba916652a40d06baad96c954fe164b19cf21729be4cf241c22d52d44a90606bd4bd629ead29c659924aad4c094359e4818c5241e9d53⟩
def b335:PLift (Impossible (0x204010800040000000000000000000000,0x200843169141080000000000000000000000)):=⟨k 9 6 9 0xccb1e09dac96a764b3cf183429919557dd3e6ea6b22c52396e688706b2b2119c5b67c014baf970333759afd98d3⟩
def b336:PLift (Impossible (0x40000300010800040000000000000000000000,0x45169141000000000000000000000000)):=⟨k 9 6 10 0x40d6281a03f6d3e62d0719e481719dae06b13138c8b049f2755084362014961b4860d47a912057590ac1034536ceb34fb856b75bac2d4b69ab792d3ef89faed7b8c4a8cdc49703⟩
def b337:PLift (Impossible (0x40300010800040000000000000000000000,0x40000045169141000000000000000000000000)):=⟨k 9 6 12 0x1d384c45cca4941f53c9a6644ca30dd6b1f8c922220e46ea58fd66b41b60b05a5cfaca9e648252170dba4957586d4e6f3529c6242592d29b0dfa201b54f966a3⟩
def b338:PLift (Impossible (0x401300010800040000000000000000000000,0x40040045169141000000000000000000000000)):=⟨k 9 4 7 0xbcb9732f4cc52a0d70b60e540a2e61b42a4b⟩
def b339:PLift (Impossible (0x400300010800040000000000000000000000,0x40041045169141000000000000000000000000)):=⟨k 9 7 11 0xd79569860e0695206b0dd30340a5ba5e99af1392c4ea6d024672a8259d3f4885b587f5c2458c71ac958f0142d7b4c14f80475259660cf80441850ac2d92d2fb859fa62c2a065b6993c51e663be67eb2a769b⟩
def b340:PLift (Impossible (0x4000000300010800040000000000000000000000,0x40440045169141000000000000000000000000)):=⟨k 9 5 8 0x61bea9481a84ee43666d9e35fd3a46a79f2519a4e2d37bb7d51992e96e129953⟩
def b341:PLift (Impossible (0x300010800040000000000000000000000,0x4040440045169141000000000000000000000000)):=⟨k 9 5 8 0xb6eedba81b0494222739e69b540deb356b59b3cd66bd35829e26e96024d29b6715c705973⟩
def b342:PLift (Impossible (0x140202010800040000000000000000000000,0x145169141000000000000000000000000)):=⟨k 9 6 10 0xd96cdb3058a66779b2ce6a2d37cabfd9f36c80d6e69b4f9bd2cadb6090a421c72c12ccd398e702a5e99568af47cdf34249605a7994efb4924230dbafeb⟩
def b343:PLift (Impossible (0x40202010800040000000000000000000000,0x100145169141000000000000000000000000)):=⟨k 9 6 9 0x1e6a9337558529a731ca97d705c73f787359ad9667d6c3860b870a9adcf2192a5d273b24a67b6c99905a6dfae4b⟩
def b344:PLift (Impossible (0x40a00010800040000000000000000000000,0x147169141000000000000000000000000)):=⟨k 9 5 8 0x39476d9f05572bf435a3749775034e58a729ea4898b9f84ccd55398b3⟩
def b345:PLift (Impossible (0x402000108000c0000000000000000000000,0x947169141000000000000000000000000)):=⟨k 9 6 8 0x39532c3544e4ab826ccc96b37b292cf3fc8a0d4b0811305521ad9af0972b4d9939729a2ad6b⟩
def b346:PLift (Impossible (0x40200010c00040000000000000000000000,0x947169141080000000000000000000000)):=⟨k 9 7 10 0x8de6463312072e690824a413e5d6e94217348252cb92e72e58133350358b06e4a5ce7859f04d117f5c357b9314e49994800639bbf8291f3678e7ebc1e10282e971c7a5b0727cfea6b22d6b⟩
def b347:PLift (Impossible (0x50200010800040000000000000000000000,0x947169541080000000000000000000000)):=⟨k 9 5 8 0x79b9b837ae5c1a37cf529645c9690fae4e0d8925aa6338355dbc59c13⟩
def b348:PLift (Impossible (0x40200010800040000000000000000000000,0x10947169541080000000000000000000000)):=⟨k 9 7 12 0x13925c2d566fc222caa122cf92997a0666fc2e572d4b2268ae45c6239af4f2b29bf088b2a5ac09aa7298c625ccb1989cfac78844d735dd9824c8b252ac584af95be4a59a9bbd69f5ba48925359162c4a783⟩
def b349:PLift (Impossible (0x600010c00040000000000000000000000,0x40145169141000000000000000000000000)):=⟨k 9 5 7 0xc36f28cd86c96435e6804a765a3a922f530cd6bc64a68380316252feb⟩
def b350:PLift (Impossible (0x10600010800040000000000000000000000,0x40145169541000000000000000000000000)):=⟨k 9 5 9 0x7246b96d5aaaf76adea58e4b6a524410d342653330cf77c23a4ae5b679e51edca82e4b⟩
def b351:PLift (Impossible (0x6000108000c0000000000000000000000,0x50145169541000000000000000000000000)):=⟨k 9 5 7 0x19a3c5b59b9e5e9d6569c964a478733cc9f34a423eab⟩
def b352:PLift (Impossible (0x200600010800040000000000000000000000,0x50145169541080000000000000000000000)):=⟨k 9 6 10 0x8cb8d22d4b92cc1a024099bd50d24b866199a7a3304986439e25e8ccaa920e34d62c6cd36a9f26db7243452d52c50cd6b⟩
def b353:PLift (Impossible (0x600010800040000000000000000000000,0x250145169541080000000000000000000000)):=⟨k 9 6 10 0x232cc0cfd4974b4896f21b95c248f5bed36e3646e360b0cd2d7cc156edd365baac3219faaad6925b4d6662a5780d298d3⟩
def b354:PLift (Impossible (0x400202010800040000000000000000000000,0x40545169141000000000000000000000000)):=⟨k 9 6 8 0x42dbcd8d8b932139b8d2aef29dc5363625acf6e539364dd2a4359e54869e9b0d1a666c3254ae2952de8d9fad1873⟩
def b355:PLift (Impossible (0x400208010c00040000000000000000000000,0x40547169141000000000000000000000000)):=⟨k 9 4 6 0x35234aa356590d824e6a91cc57a4a18beb⟩
def b356:PLift (Impossible (0x400208010800040000000000000000000000,0x40547169541000000000000000000000000)):=⟨k 9 7 12 0x5983e5835f54b5cfd16fbdda8de06c103864b20d6591a82c9646dccb3f44374b3278e921b5b8d92fac769d6a375b3c90b3618ebc4edf64346966c8db9acdda02148d3257248c8699821ed7222d3ec89e5683⟩
def b357:PLift (Impossible (0x400200810800040000000000000000000000,0x4054f169141000000000000000000000000)):=⟨k 9 6 10 0x2c2b4c59aee83824e122517b2c5b6eb91f250012e469b66afc1ccd6e55f7454cf35785725e242b1706ccd36bd3⟩
def b358:PLift (Impossible (0x400200090800040000000000000000000000,0x4054f969141000000000000000000000000)):=⟨k 9 6 9 0x296610d82bbf1582866695acd82ec089236c8d55ec7c1b8d71a8cdc692dbad2b5a54d5ca0d3995186fd725f27858a6437587b155c6569ce599893⟩
def b359:PLift (Impossible (0x400200010800040000000000000000000000,0x4054f9e9141000000000000000000000000)):=⟨k 9 6 12 0x1895afa63f02262d332da874a4e151e9ee569da62f265171d3809619a856c4ccf158a6b549318ed99ced615baa8f5254f1c593d49cd20eab⟩
def b360:PLift (Impossible (0x1200014800040000000000000000000000,0x440545169141000000000000000000000000)):=⟨k 9 6 11 0x153432a2cb6437492bc9549039caeeb21b9cf628cbe89be599865c6816191a78180291f05f2a428e4b⟩
def b361:PLift (Impossible (0x1200010800040000000000000000000000,0x44054516d141000000000000000000000000)):=⟨k 9 6 12 0x749aa51e974095212481a61b43219c66b50c7672bc3aaa5ac392d99d2c9f2b01998e59bde4499cd194aa24b1a78b016bcad17a4ad062674bbbdf344c6869953⟩
def b362:PLift (Impossible (0x10200010804040000000000000000000000,0x441545169141000000000000000000000000)):=⟨k 9 5 8 0x26742948a9aa7c81a7c902cca525391259e64f4af2139cadfa963b7451229173e4c8f2b⟩
def b363:PLift (Impossible (0x10200014800040000000000000000000000,0x441545169145000000000000000000000000)):=⟨k 9 6 9 0x133568ab8e64bebd4e8419e6cf808b748e63be97d727ad39ce1590b793e6b4db27dcdfa93f2b9003⟩
def b364:PLift (Impossible (0x10200010800040000000000000000000000,0x44154516d145000000000000000000000000)):=⟨k 9 6 12 0xe992e4d974dc48d79cd53f4b4fdb4c1a9afa6fd0d55779d00369aa7ed050dee35ad56cbf7c7044db6c8d61bfc7190b2c7319218d3cda75f5c979586d719b72bbcd9ff525ea66f00b5953⟩
def b365:PLift (Impossible (0x200010c00040000000000000000000000,0x451545169141000000000000000000000000)):=⟨k 9 6 11 0x7b728c557871e9ab27b52191bd007391592c36a668f6db469f525cd6b90e7a990037a116b36a9e4077a40f5317f0ae292af8c8f18a6b61b19cade9c33⟩
def b366:PLift (Impossible (0x40000202010800040000000000000000000000,0x451545169541000000000000000000000000)):=⟨k 9 5 7 0x14870028dba7a796f36abf0de6bcd71b93cd6669cf523563⟩
def b367:PLift (Impossible (0x40000200010800040000000000000000000000,0x451547169541000000000000000000000000)):=⟨k 9 7 14 0xa728011dae5c22f5219a3fc960d29b4d8c8d7fb626e330182d54132953a8f7edaa38dccdfedaa5c6dc5aef06f124869e6a77b15547bda7a9d651eaa6d715aaaa48dc53ec8b44ab8620e332922ca82b⟩
def b368:PLift (Impossible (0x200014800040000000000000000000000,0x40451545169541000000000000000000000000)):=⟨k 9 6 13 0x65c68003c690371b915a6de680daf54ed3a5ce4666efccb3375ca3d39e70354bd0bbb8d7a5bf7d83492e32a4f42e7b4e438dbaf64f341c2745dd894f61fed0e5329325a53⟩
def b369:PLift (Impossible (0x200010800040000000000000000000000,0x4045154516d541000000000000000000000000)):=⟨k 9 5 8 0x1e6dd31c2946dd40d29898cb01a29789baaa11702168975a22a5e24288b8125b33⟩
def b370:PLift (Impossible (0x40012800040100000000000000000000,0x201169141000000000000000000000000)):=⟨k 9 7 13 0x2c930b324c146f40e3b275c914ba4f541181106f418c6af725b6299902c26c164106748b70667878cd12db458f06bc589e445cd6b91a223a5a78d6d9ae003629e65c7f31ac76ff78a69e94f14bba51ae974b429c705c72eb⟩
def b371:PLift (Impossible (0x40012800244000000000000000000000,0x201169141000100000000000000000000)):=⟨k 9 4 8 0x16683742708ae0346b9c90db275c0b⟩
def b372:PLift (Impossible (0x40012800044000000000000000000000,0x201169141200100000000000000000000)):=⟨k 9 6 14 0xc521ca6995161981a3f8b70126824f87b91e30c196da3e184cd33d9a27c75256d025109980e540f216755c19acb37252e54084c6ad32b4cf3a5f0457c749a805fa9d772f1612ceeb⟩
def b373:PLift (Impossible (0x40012800040004000000000000000000,0x201169141004100000000000000000000)):=⟨k 9 6 10 0x6a93154c62973dc29608d494cd02226d5864e969bed55ca1b7cca33026aa45e18245592d474b499b4d03b009a458f0e9d56ab736a70892435d6dc08ce2bea82d3a71ce0aeb⟩
def b374:PLift (Impossible (0x40012800040000004000000000000000,0x201169141004104000000000000000000)):=⟨k 9 6 9 0xe5553314f2b21b34e1409ccd5192d46017851aca64365681087959b3ccf31735575cb7486b8a71c960666f219d3⟩
def b375:PLift (Impossible (0x44012800040000000000000000000000,0x201169141004104004000000000000000)):=⟨k 9 6 10 0x851680d5385eb6352c12191e60f83f3d6c755e2640dc32fcb043447805cd73340bd6c72b63985dd74b5a6d314117f9c134743cc02d3⟩
def b376:PLift (Impossible (0x40012800040000000000000000000000,0x205169141004104004000000000000000)):=⟨k 9 6 13 0x2db0545d4969eb0535fe6abfca579618ff2e06bc6af9a5a617ad773e5d612d1335dec3f0f85bbcac368d2e729b640f062339a68bf30969ca47ca18c09c666968a326273⟩
def b377:PLift (Impossible (0x40010800440004000000000000000000,0x20116b141000000000000000000000000)):=⟨k 9 6 11 0x85b07dc2b268640f7c5a4306b4cab700d4b44a7ccef2ab71220d75b58bf046775ad229b64d86b418ace0b4cc301549917eca318d52c36cad189e2d33fcab13b1c73⟩
def b378:PLift (Impossible (0x40010800440100000000000000000000,0x20116b141000004000000000000000000)):=⟨k 9 6 12 0x15148aab33135e315e0aeb55a274b569b6648b46cad219b536c986ccd3b62a98827096189355a2efcf33145cc2b9689158c6b1561059052db2b462fe4d952b1c73⟩
def b379:PLift (Impossible (0x40010800440000000000000000000000,0x20116b141000104000000000000000000)):=⟨k 9 6 9 0xa4c497851bd4be5b0b4c57ca6b01ba4378a41be97333526c0de0bacf05a5839ad4c2e599cdb613621ab314837212454d852e96c2d3559ad86ff751b14e176f5a588e7759d3⟩
def b380:PLift (Impossible (0x42010808040000000000000000000000,0x20116b141400000000000000000000000)):=⟨k 9 6 9 0xfcfde536cfe565a26049a8d306ce1e39853812b36ca7cfcb2ef294fc266accf69e5f8039cf9fc1a6a1c019249ab395ea1e1890b4c73759d3⟩
def b381:PLift (Impossible (0x20040010808040000000000000000000000,0x20316b141400000000000000000000000)):=⟨k 9 6 9 0x6c94ddadb315ad316912edfa353b1ca653f45662aa58af092799b3eeb72f16c502412acfe99e6eb65ab4ccbf51e3edda038f1a9bad9e4009cbf5b222cca6b⟩
def b382:PLift (Impossible (0x40010808240000000000000000000000,0x2020316b141400000000000000000000000)):=⟨k 9 5 9 0x2a606d163c0717efcb53b31de93172f19af6474b180c269d004108b⟩
def b383:PLift (Impossible (0x4001080a040000000000000000000000,0x2020316b141600000000000000000000000)):=⟨k 9 6 9 0xbb7d76bc209a63d5bdc92072c6ab439c3b5a1df32b368980e1566d4c394b52b00517ab772c7ca70b4fd0e30e8906014b⟩
def b384:PLift (Impossible (0x2040010808040000000000000000000000,0x2020316b143600000000000000000000000)):=⟨k 9 7 12 0xecb17e0b368bad386353b31de3a4d46997ead4452c49b045193f61ee6441c9262fce699e6eb32c4ce9d0d6afe40565faa112899d8db207b652989b67f205d958d56932c956813f2dd60b98e724cda3261853⟩
def b385:PLift (Impossible (0x40010808040000000000000000000000,0x2220316b143600000000000000000000000)):=⟨k 9 6 11 0xf6d132d1e729c3efbf1248d57445b03db4445795630c328b54b419960aed41045a1170a9763⟩
def b386:PLift (Impossible (0x40010800260000000000000000000000,0x20116b149400000000000000000000000)):=⟨k 9 6 10 0x126faf731eefb478d4df6d57c90255fa9a7ebf4a3cca4d02ecb3a00d1aa52c15f83dc2953d1a0ef04ea7a1de092392f5bf0062ccb7a2cfbca6a1140b069d91d08b⟩
def b387:PLift (Impossible (0x40010880060000000000000000000000,0x20116b149600000000000000000000000)):=⟨k 9 6 9 0xbcaad92364eb993c4c9c99b66684c51214b01828930c99e5216e0ee2b547eb739c95b712ac21e56f534c9883⟩
def b388:PLift (Impossible (0x48010800060000000000000000000000,0x20116b1c9600000000000000000000000)):=⟨k 9 6 11 0x95261d158d95ee6400882986d8211efcc12652a4c81917e407f58e7ea12ef0d924170b761cf92079a6a1b3659d1cb⟩
def b389:PLift (Impossible (0x40010800060800000000000000000000,0x20916b1c9600000000000000000000000)):=⟨k 9 4 5 0x1f983e24c019adb5b6ce0824d112053⟩
def b390:PLift (Impossible (0x40010800060040000000000000000000,0x20916b1c9600800000000000000000000)):=⟨k 9 5 7 0x3e69ad82e38050bfdc731cd329c3a06d56605853048cdf2e7205a13eb⟩
def b391:PLift (Impossible (0x40010800060000000000000000000000,0x20916b1c9600840000000000000000000)):=⟨k 9 7 13 0xadaa4e189b20a64ca5848b848e6d9e9349532c41e3088a9593eff9627f580e49d280957ee83442993213a421a4107a454a269b7e80f0249ab387842504d3504c4a05013159fa9072b2e73c297064cfadab⟩
def b392:PLift (Impossible (0x40010800241000000000000000000000,0x20116b149420000000000000000000000)):=⟨k 9 6 11 0x42eadc567d556cb4c7e54b4d68934e7596e0291069d2d0060489cc3274e4779300bf7829d3f2d3381ab990527382739dac0996ae9cf934cae7270624f2e1318f3⟩
def b393:PLift (Impossible (0x40010880041000000000000000000000,0x20116b149620000000000000000000000)):=⟨k 9 6 10 0x43a5f934cfb3f7b712a18a1a6e5a6549f6a569902053777da95ed5933cc8ccb6db2a95ab1c81caca2812783⟩
def b394:PLift (Impossible (0x40010800041000000000000000000000,0x20116b1c9620000000000000000000000)):=⟨k 9 6 11 0x2660007205fbe95f9c2b960afb7ef32f0b127472ef9a973965b83b5b858a4a9f467e0e5c9365b65f589b2e198f26af46db1b88b70b8597c3780d3a26b4⟩
def b395:PLift (Impossible (0x20000040010800040004000000000000000000,0x20116b149421000000000000000000000)):=⟨k 9 6 9 0x1c93396d54b0c17ef31851ab049905752e16b6e08a71c82859c85f8229e2c730a739c1144cfaeeb053bad3⟩
def b396:PLift (Impossible (0x80040010800040004000000000000000000,0x2000020116b149421000000000000000000000)):=⟨k 9 5 9 0x28de480ba0af0ddee5b0c534a03eb31b65689cd5213558871260eab⟩
def b397:PLift (Impossible (0x40010800040004000000000000000000,0x2008020116b149421000000000000000000000)):=⟨k 9 7 11 0x1864035b4c33a5a8372f0a1429a29dd888a930c52635db3343b8b0e975b96fc9c9ad7386e8049336968d733506e59aa1c4983aad5382af8cb5605aede39860a79ab9e249cc33aac149975fd723⟩
def b398:PLift (Impossible (0x1000040010800040080000000000000000000,0x20116b149421004000000000000000000)):=⟨k 9 6 10 0x119310adcf19512f87aad522461e2b518d224a715e124c02c898d325bccc57e4536cb9ed90a71cd39aa54f8573eeb5a551d3fcd7266a92d0cbfcddf035db89852ee9cb35523177e0feb⟩
def b399:PLift (Impossible (0x400000040010800040080000000000000000000,0x100020116b149421004000000000000000000)):=⟨k 9 7 13 0xd50467d9c263bfcd5eb4d26934499ad739cc3101313235d4b32f0a19236584338789abcd6f0cc296e5e24cfbe1538a7bf381e644bd5e35db89c6daacf2698bbfebc1c4df5227e462f26139853⟩
def b400:PLift (Impossible (0x40010800040080000000000000000000,0x40100020116b149421004000000000000000000)):=⟨k 9 6 11 0x2f28d91d2a9de448c422708571260967d7960ae4c3bcad2e9398a6580bf598e961bd2e153385aa73cc9c2d520c986aadda8c5560db29dd9698c298f3⟩
def b401:PLift (Impossible (0x80040010800040000000000000000000000,0x20116b149421084000000000000000000)):=⟨k 9 7 10 0x146a8d1cdd69ce100d55b6eb61dad0a597d796c34268d6cb659aa7eb31f26cb9263e4f9735ae79274ba72f0556cb49bad02b9a98aac1e2416cbae5df54e59ad9a57306270556d96af20489cc52639af4b⟩
def b402:PLift (Impossible (0x40010800040000000000000000000000,0x8020116b149421084000000000000000000)):=⟨k 9 6 10 0x6668b98ac986e6a3716eb8aea37cb99d65691cd39c28a58645eb37a0ce9fe4bf30e007cb069aa6495986f55f6669c71a68d9202fca6b59a67b513244c4eabc969aa70457bafeb⟩
def b403:PLift (Impossible (0x400001100010800040000000000000000000000,0x241169141000000000000000000000000)):=⟨k 9 6 11 0x36d4a4c9f34c81355cbda929a652805c642b49a0494b2f6354e98b3103d583d97b1554b6682a039d8b366d901ae32a7ab53a4b0191cb5699317d973f50534dae7126c3⟩
def b404:PLift (Impossible (0x1100810800040000000000000000000000,0x400000241169141000000000000000000000000)):=⟨k 9 5 6 0x16d2e0e1a282abd583e0b1da60eeb7a90663⟩
def b405:PLift (Impossible (0x81100010800040000000000000000000000,0x400000241969141000000000000000000000000)):=⟨k 9 5 9 0x59b3dd14afe41a94cf36ae97aba546ee0982c92c16c95930d9271c1ed3076216663⟩
def b406:PLift (Impossible (0x1100010800040000000000000000000000,0x400080241969141000000000000000000000000)):=⟨k 9 6 11 0xd68a64fcaeaa5626160d9b8c16c31e8048797e137b23bc81adcbc94d9f538e06b37524b07cadc70cec982da53af172fea7182b08082c60b4a9a33⟩
def b407:PLift (Impossible (0x1002010804040000000000000000000000,0x341169141000000000000000000000000)):=⟨k 9 6 12 0x18d929e17033c4c6651b3952e45f0e0c27e68c784c3a6262941a73a62cd6a8cdb95c17121b168c7398a3ab3c94e946093a266c3⟩
def b408:PLift (Impossible (0x1020010804040000000000000000000000,0x343169141000000000000000000000000)):=⟨k 9 7 11 0x1b544b02bb2c4054e754c2543375c386ab605cf172f51238adb22922c185308dbea658e78e458d28f4609303217828dc0b4e70d5789c1c32ad66e3095072a35f666693332c8ae92b⟩
def b409:PLift (Impossible (0x1080010804040000000000000000000000,0x363169141000000000000000000000000)):=⟨k 9 5 9 0x94cfc40f61a3c4c1b7610aa340c5839a⟩
def b410:PLift (Impossible (0x1000810804040000000000000000000000,0x3e3169141000000000000000000000000)):=⟨k 9 6 11 0x3d3ea03124205b90af4734ea0414e5b4d4e1ad31d54d14d82f4467bedb2baf474c06e84994d4ef2b559ade19841e0c16af5ce0e18d3⟩
def b411:PLift (Impossible (0x1000010804040000000000000000000000,0x3e3969141000000000000000000000000)):=⟨k 9 6 9 0x421c5ad38f25500d006086d41893062a19532f463c3a61b6533040115a3044ae5585d68ce94b⟩
def b412:PLift (Impossible (0x1020014800040000000000000000000000,0x341169145000000000000000000000000)):=⟨k 9 6 9 0x176ea5ce145a70952ef280af35d1bae2787232155e2e299156336c887ca04076be50adc7358e6eb⟩
def b413:PLift (Impossible (0x1008014800040000000000000000000000,0x361169145000000000000000000000000)):=⟨k 9 5 7 0x12c24db816292236f8349a390a60cd634c174ec35c8930153⟩
def b414:PLift (Impossible (0x1080014800040000000000000000000000,0x369169145000000000000000000000000)):=⟨k 9 4 7 0x9350f6732c6afba5a68cf6cae8f0614⟩
def b415:PLift (Impossible (0x1000414800040000000000000000000000,0x3e9169145000000000000000000000000)):=⟨k 9 7 11 0x213da17e2cd65972dd3838438b5a3a2c169bcaaf01c1c138cb97ea055e63c419564364b1ba9c721dd0603042f055e7aae5e40d20f5395e4518932ce160326ca06cc1370ea75b96c3⟩
def b416:PLift (Impossible (0x1000014800040000000000000000000000,0x3e9569145000000000000000000000000)):=⟨k 9 5 9 0x11a0503b583839bda6e2e032f681b12b8341d578bb58169e24087802eb⟩
def b417:PLift (Impossible (0x141000010800040000000000000000000000,0x34116d145000000000000000000000000)):=⟨k 9 5 7 0x2d43bda933a50a2a65785d2be0965c4db3c989b72b922e7792cc1c28ab3db8a55d96e3⟩
def b418:PLift (Impossible (0x101000410800040000000000000000000000,0x4034116d145000000000000000000000000)):=⟨k 9 6 10 0x1ac2c7848561cc0995d90e133b283e5d1c18ac40f56c83cd16048c3b6619c04b620614d92261ea7b3d35c4d65cd0765828dece5519608dc383ce1004dc388c918d3⟩
def b419:PLift (Impossible (0x101000010800040000000000000000000000,0x4034156d145000000000000000000000000)):=⟨k 9 7 12 0x15cbfaa48976f367805469b0fce5008bc1d1c2c028a801c70cfb27b7415039c66c6578ac1c645e267215a2d9f834157c234c1c3b055e3624fba2532f436eb860452f14561b13d3c4d6d8c0703⟩
def b420:PLift (Impossible (0x1000410800044000000000000000000000,0x10034116d145000000000000000000000000)):=⟨k 9 5 10 0x4a608c5e10ef64a099356387b6a9c498709955ca8970e70e92249592d18c3⟩
def b421:PLift (Impossible (0x1000010800044000000000000000000000,0x10034156d145000000000000000000000000)):=⟨k 9 6 10 0x293a99bd697445c255643169b44980150a4d41352f120016975033caa6afe0c0861372a470cdb335c7adbb7bab9762f265c383aacab⟩
def b422:PLift (Impossible (0x4001000010800040004000000000000000000,0x10034116d145004000000000000000000000)):=⟨k 9 6 10 0xaea8b088a8c659da22c77867809b4e7fa6a5e22962f95ce1431d85a68a745555d08197a16496eb0c8055d5ba90d026c471bd3⟩
def b423:PLift (Impossible (0x4001000010800040000000100000000000000,0x10034116d145004004000000000000000000)):=⟨k 9 5 10 0x35a2c0e665d965f5c8d662d4e9dbbd3aa7994621379a35d5d0d7a5a98f2b⟩
def b424:PLift (Impossible (0x4001000010800040100000000000000000000,0x10034116d145004004000100000000000000)):=⟨k 9 6 10 0x664526036bd3aa70a5cb1a0e88496b92ee428b8d3d3ab79bccc5a2e4346657799a7553d898af05af4378ef4e0614e3⟩
def b425:PLift (Impossible (0x4001000010800040000000000000000000000,0x10034116d145004104000100000000000000)):=⟨k 9 6 11 0x669526d55a2603ec95303ae0926ab8289a96ea042a60e3da8b02863b0b4e178580522163139ad148a180a558b2ab75066014c6ae7ea74a67ed150e919bd3⟩
def b426:PLift (Impossible (0x1000010800040004000000000000000000,0x410034116d145004000000000000000000000)):=⟨k 9 7 12 0xf358291575e6aa1aba562e3349965b5e0850acc6e08581854a5af61ef3357387129d280525a0ad6ad46635e805c968c095c2f24f4ba52faf7aa563ec0701ba1260dd52d83ad86d5a33⟩
def b427:PLift (Impossible (0x1000010800040000000000000000000000,0x410034116d145004004000000000000000000)):=⟨k 9 6 12 0x165ebdd75ed97adb395d2e9fb4c2e9ab3da4782850970044d5a9626207ab0cc3299e261416431872590d20d7a9c2ad4c40d55af61f93⟩
def b428:PLift (Impossible (0x40008010c00040000000000000000000000,0x1241169141000000000000000000000000)):=⟨k 9 5 8 0x3553bd92b229abaa6cc8835830306102d9643a594d2a938a9182c541305722afeb⟩
def b429:PLift (Impossible (0x50008010800040000000000000000000000,0x1241169541000000000000000000000000)):=⟨k 9 6 10 0x39b4d142daac65b6415f6b35b8309b0321eed36e441ad06ed2c875c36c8666ac9666a4b02c99ae1f464a00abd4c8feb⟩
def b430:PLift (Impossible (0x4000a010800040000000000000000000000,0x11241169541000000000000000000000000)):=⟨k 9 6 12 0x134152137719564b5eae52de1cd1e6d94fd7ac960d593ecfdf2c71a4259d9faf598d365384decb283913678e35ae09aa9f1d354c156f0265cea69f74e39d1821330e2dee936723⟩
def b431:PLift (Impossible (0x40808010800040000000000000000000000,0x11243169541000000000000000000000000)):=⟨k 9 5 7 0x133080b1c383d5ac5e5265800a70b4b921cbe4d77e48a5031372ec0a72b9d307a3⟩
def b432:PLift (Impossible (0x40008010800040200000000000000000000,0x11a43169541000000000000000000000000)):=⟨k 9 6 8 0x11556ad316293ae4cb28268b04ca65b5f2b592956f933f18fc8276b4d6ad65cd0699ca0a5d3f5e8c53948265419919b3⟩
def b433:PLift (Impossible (0x40008010800040000000000000000000000,0x11a43169541000200000000000000000000)):=⟨k 9 6 7 0x396d4b95ced5d3a362cf699e24d14b8e58334c78901365fd31504e4053254c9720865e120f6b⟩
def b434:PLift (Impossible (0x108010800041000000000000000000000,0x41241169141000000000000000000000000)):=⟨k 9 6 12 0x42708b919eace8ab4cfc241b045a6a14cd9be54e6c7c973c1ca796d997a8ce805f2db0b9d47453eaa118ff2aa3676b7a8e86c41c2c3026b36c75e936cb9d58cae54b9eedca36703⟩
def b435:PLift (Impossible (0xc010800041000000000000000000000,0x41341169141000000000000000000000000)):=⟨k 9 6 8 0x72c78a640e68b22c2684d02604291a603f593c5369b75e163cb098aa3791a8c86d931244d17cb0b9b32ca8cf6ed426d30d31ac946a46c3⟩
def b436:PLift (Impossible (0x100010008010800041000000000000000000000,0x41345169141000000000000000000000000)):=⟨k 9 4 5 0xc4953aad36a6c95394d034f2b⟩
def b437:PLift (Impossible (0x10008010800041000000000000000000000,0x100041345169141000000000000000000000000)):=⟨k 9 7 10 0x1329b4abceeeb0f565c2a23351a8dfaf924ac169724b2acbedb25d7f6d926af36c9657f5e252b56cb69ac50cc4e8febd4b84669b4886b964892b4db65a29d552c7d7b4dd4a835c56cbfacae41b3⟩
def b438:PLift (Impossible (0x8410800041000000000000000000000,0x51345169141000000000000000000000000)):=⟨k 9 5 8 0x10d35a3ecb701c7da1cb221a9dc09f5794b346923⟩
def b439:PLift (Impossible (0x8010800041000000000000000000000,0x51345569141000000000000000000000000)):=⟨k 9 7 13 0x8ca700f2a728d31ce4d4bc0f848900510d32a2339a7892a2f206562a149a31c39acd92eb454e0aaca3ac3935582816945273b2c39b1c8d7a266adc7a604f33b78113bb8e32872a40a501a6da2c168bb0ecb⟩
def b440:PLift (Impossible (0x1000008010800240000000000000000000000,0x41241169141001000000000000000000000)):=⟨k 9 6 12 0x7256a88480313949a2cd625bc09873722a459d37083f521a8fb32b5ac38e179e27ef59b248dff6912f32b70b5967284474cd9ea95399a136483255a2c1d302dc6873126ce5325fd6a3⟩
def b441:PLift (Impossible (0x9000008010800040000000000000000000000,0x41241169141201000000000000000000000)):=⟨k 9 5 11 0x22d2d620264a4cdc0a4e9ad0929578543600c26951eb21bf4cc69a6cce8a3⟩
def b442:PLift (Impossible (0x1000008010800040000040000000000000000,0x8041241169141201000000000000000000000)):=⟨k 9 7 11 0x698dd2ca989d3de6996b34eb2a45371a9c8e6f9ea31a9582d3a6058314a4d2e5523f3a53acb2e59adb1b89c71ad66346bb311bf927235d9844dc6ad72cdf2b5435eb07172f04051ba3eafeb⟩
def b443:PLift (Impossible (0x1000008010800040008000000000000000000,0x8041241169141201000040000000000000000)):=⟨k 9 6 9 0xea35cdd36aad1ae29eaed40c0345ae54f3141a72cdc68361c8e9816f90e130d7ab46628feb⟩
def b444:PLift (Impossible (0x1000008010800040000000000000000000000,0x8041241169141201008040000000000000000)):=⟨k 9 7 12 0x8b5dcd5469c130cf072ac0cfc024dd3033571ea74dcb84498901b0b1e25386cca7a8d0d9032bf5751a64cf1309b06cd81d37054f59628d569b00f4c8d34c9140f54e8c32a2ad35867d6a327ded3⟩
def b445:PLift (Impossible (0x40000008010800440000000000000000000000,0x1041241169141001000000000000000000000)):=⟨k 9 5 10 0x65a05d3264e0045bd06813b2b5cb159c0cd8036c906df06b35b1cf532cd4654⟩
def b446:PLift (Impossible (0x440000008010800040000000000000000000000,0x1041241169141401000000000000000000000)):=⟨k 9 6 9 0x5adebc868d77ad452d5ee2b7dc566b0220e96a085a24e98a359b035aed6c08cd82ccb31a51ab3⟩
def b447:PLift (Impossible (0x100040000008010800040000000000000000000000,0x401041241169141401000000000000000000000)):=⟨k 9 5 10 0x44eac68c02b44834c94af15ba35c9d6cb4496341c4d5e2df0ed1d7d3d66cd96c0c56953⟩
def b448:PLift (Impossible (0x40000008010808040000000000000000000000,0x100401041241169141401000000000000000000000)):=⟨k 9 5 8 0x14a5465b072a72547b4d96eb259097280b5fd0137574ab1d2bcc0b360ed76fb4519526b⟩
def b449:PLift (Impossible (0x40000008810800040000000000000000000000,0x100401041241169149401000000000000000000000)):=⟨k 9 5 11 0x196a1cd9c951951d38996645b8dab781d890ee95e66ce4d5fed8a32a3b3b9bf52c5a2a733⟩
def b450:PLift (Impossible (0x40000008012800040000000000000000000000,0x100401041241969149401000000000000000000000)):=⟨k 9 6 13 0xb37e9d204d0fc95bfa869f24d9c0e4a8fd30cc3c4d1a6b7f53d46d5bcd9c0749b3b3f5a8dd9eed1ae816f80a08b6ab5aba826a05ac6a0733⟩
def b451:PLift (Impossible (0x40000008010800040000000000000000000000,0x10040104124196b149401000000000000000000000)):=⟨k 9 4 6 0x133caa3800a25c290026c0b1c13⟩
def b452:PLift (Impossible (0x1000000000010008010800040000000000000000000000,0x41041241169141001000000000000000000000)):=⟨k 9 6 13 0x86c4d4acb3b4fd59b8d1d9b4f53a0d2c919faa56d5fa4c8447ac86da50156e99668cebab2a6ed62e4bb590d4a6afa8a8e389a052c1a71aab5973⟩
def b453:PLift (Impossible (0x1000000000000408010800040000000000000000000000,0x41051241169141001000000000000000000000)):=⟨k 9 5 12 0x20687115889428e5c039990869735a61ae4efd0ab52a09ba4b9a0ed3d4b42a831a654⟩
def b454:PLift (Impossible (0x1000000000000108010800040000000000000000000000,0x41051641169141001000000000000000000000)):=⟨k 9 4 6 0x15d32c73b0e06a953⟩
def b455:PLift (Impossible (0x1000000000000008010800040000000000000000000000,0x41051741169141001000000000000000000000)):=⟨k 9 6 11 0x1330982e6b7467429b3fd7ebb1b84570c72a4001daa6d9a62a4fb84d5961c127d598d2e38d0393315d054d7d2f5765a29708839a0d63da7840dc6b58646843408b244e16c106b619d3⟩
def b456:PLift (Impossible (0x1000010000008010800040000000000000000000000,0x1000000041041241169141001000000000000000000000)):=⟨k 9 5 10 0xd6ed60451a700a8e1328ddc35789226074c86950b81b76bd5266b8cd990d3a6a3⟩
def b457:PLift (Impossible (0x1000000000008010800140000000000000000000000,0x1000000051041241169141001000000000000000000000)):=⟨k 9 6 9 0x3dabc45b0c315120081950f6d8d06cc551b8af93ebe48a9699ad39d1b35182d3bf5255ab3⟩
def b458:PLift (Impossible (0x1000000000008010810040000000000000000000000,0x1000000051041241169141101000000000000000000000)):=⟨k 9 6 9 0xe35b834c49658e83ab3a729ea6e0d054e8b8837acd504070acdb6db086f5ef52495f676b01d3752bd99fa99f6cda1a6a3⟩
def b459:PLift (Impossible (0x1100000000008010800040000000000000000000000,0x1000000051041241169151101000000000000000000000)):=⟨k 9 6 12 0x6e4498901d8c499f89419d4531533f8abf302ca94abc6ae53d46c1541951ebc4f5f0e8a3c6cce986d02e2bd7816acc54cf40745405aacb4a56cc076869816a3⟩
def b460:PLift (Impossible (0x1000000000008010800040000000000000000000000,0x1000100051041241169151101000000000000000000000)):=⟨k 9 6 10 0x25267f2cbf3c4c54ebcc6d9e34663d6592a2e2b309acc05aacd461b4db911ef0dae15984d3a6cb40f51eb3⟩
def b461:PLift (Impossible (0x40000000000008010800040000001000000000000000,0x1001000041041241169141001000000000000000000000)):=⟨k 9 7 11 0x2af7daab336eeb7ab35565adeaee6fd1b3227594e1de554a6cb2d1499dad8438a9d1b33a6eb340471ad7137f26cc26b8ca835f2994025a60345df0f204cd69d26b3af269d7e48d1b3d1ba4886c922a15613648e9699ab2d29c6a3⟩
def b462:PLift (Impossible (0x40000000000008010800440000000001000000000000,0x1001000041041241169141001000001000000000000000)):=⟨k 9 3 5 0x12a541be292c⟩
def b463:PLift (Impossible (0x40000000010008010800040000000001000000000000,0x1001000041041241169141401000001000000000000000)):=⟨k 9 5 10 0x76d6bfa8a829023667dce999d3e66c69b4ab1a72b46a58dcfd52b⟩
def b464:PLift (Impossible (0x40000000000008010800040000000001000000000000,0x1001000041051241169141401000001000000000000000)):=⟨k 9 6 11 0x4cc060e4e4950898d75f6a746dd1bbd7d9261de556159acdd3d8f481fb475c24db9ac5654b35198132c9558e4e8c99ad64348bf521c168d3602ab7a30e8d99d3⟩
def b465:PLift (Impossible (0x40000010000008010800040000000000001000000000,0x1001000041041241169141001000001001000000000000)):=⟨k 9 5 6 0xd5c4d2d96d5a29d38eaf5559e8d4dadcd36d96a3⟩
def b466:PLift (Impossible (0x40000000010008010800040000000000001000000000,0x1001000051041241169141001000001001000000000000)):=⟨k 9 5 7 0x6d02967d72689cad02967d497998a590128dfadab⟩
def b467:PLift (Impossible (0x40000000000008010800040000000000001000000000,0x1001000051051241169141001000001001000000000000)):=⟨k 9 6 11 0x4ddcea89361d584db0f582d5668dd96b8d03cdbbd7acd15c844ebc5559fd6cb5ebaa5998db3f274674e35588dc09f25035f7565b2db3e8266d9561d335a7c5ced6736eaca0663409b8d6b⟩
def b468:PLift (Impossible (0x1000040000000000008010800040000000000000000000000,0x1001000041041241169141001000001001001000000000)):=⟨k 9 6 10 0x2e69b7f4f24d9c0606b58e34354e0130cdad69b5c92c5aeacd6ade0b40b967d2b3d535ac76afa958541af93c9d2f929514cf27456016a3⟩
def b469:PLift (Impossible (0x40000000000008010800040000000000000000000000,0x1001001000041041241169141001000001001001000000000)):=⟨k 9 6 13 0x1b2544dbccd36817f52cebf93ac3669b5369b3d6391eb5604d03d969b3eb9628cd49964a20999963d3eacb46135415799fabab2b1b66c98e6c50e35acd6ab1392b4d9952d6a8c6b⟩
def b470:PLift (Impossible (0x8010800440000000000000000000000,0x1041000041041241169141001000000000000000000000)):=⟨k 9 5 6 0x9a2996756791be58a3eca9c26a7187d932704e40d6b⟩
def b471:PLift (Impossible (0x400000008010800040000000000000000000000,0x1041000041041241169141401000000000000000000000)):=⟨k 9 4 7 0xb9b2c5610d96756348ac741016b05aa3⟩
def b472:PLift (Impossible (0x8010800040004000000000000000000,0x1041000441041241169141401000000000000000000000)):=⟨k 9 4 7 0xb5aeb5eb561b326a37ead969edeac6bc9a34a3⟩
def b473:PLift (Impossible (0x100000000008010800040000000000000000000000,0x1041000441041241169141401004000000000000000000)):=⟨k 9 6 9 0xa4ebee4d9d2d10ab0fab351a62804a8ac381d5ad6e963af10151eba52aa5b1ab315feee349b1f0697cc18a3⟩
def b474:PLift (Impossible (0x8010800040000000000000000000000,0x1041100441041241169141401004000000000000000000)):=⟨k 9 6 10 0x137b29dd6b561ac05bd599354613602de35c1d23535e66dd984d61016f749b089ab352345bf1fac09472a6cd3d2d93820d7a5ca5c8f7f52b2d4eb40128c26eb39596771b⟩
def b475:PLift (Impossible (0x48000810800040000000000000000000000,0x1249169141000000000000000000000000)):=⟨k 9 4 6 0x724cf63c49a1d2a0a803⟩
def b476:PLift (Impossible (0x8000810800040000000000000000000000,0x41249169141000000000000000000000000)):=⟨k 9 7 13 0xe3472b9c0a3e4a9dcbb270f26ae980ad41c63ccf3db87a64d71b589cb3a69972c5a839a3452270f29adeb4db836b94ce1ba8d30936b97a18b1ca9ca89ce54a9e580e930de92832dbe40372c52a3d30b15cb7c99e8306c5ab3⟩
def b477:PLift (Impossible (0x8020012800040000000000000000000000,0x1249969141000000000000000000000000)):=⟨k 9 6 9 0x313275493236900acb6e0fabc4e00a5af5452e3ab90b4c34633d59b359aabf5fae1d3bb014f0d99acd01e2d37ae556a3⟩
def b478:PLift (Impossible (0x8020010800440000000000000000000000,0x124996b141000000000000000000000000)):=⟨k 9 5 9 0x65ab9a620d46cd28d56ad2b16975ca9dd33e5cd615ba4a9b0⟩
def b479:PLift (Impossible (0x8020010800041000000000000000000000,0x124996b141400000000000000000000000)):=⟨k 9 5 9 0x59bc2a98593e643578b9f57806a51c657bd97cbd38acd53249a5a3d001d3⟩
def b480:PLift (Impossible (0x8020010800040000000000000000000000,0x124996b141401000000000000000000000)):=⟨k 9 6 9 0xb35af6638d5a4e7d557194eff4341af129c01a2d9bdb2e5850c6f960d26fb749b57e93c5ae78a14f02931e64364e396bd46e34d9a205f1499dadfa518f3aba4fad5ef4919d3954eeacd2b⟩
def b481:PLift (Impossible (0x8004010808040000000000000000000000,0x1269969141000000000000000000000000)):=⟨k 9 5 9 0x1e69914eae050d6cdef472c11ccd6e48ad26989a8d468577229a426bdade6b9ec3⟩
def b482:PLift (Impossible (0x8004010800440000000000000000000000,0x1269969149000000000000000000000000)):=⟨k 9 5 7 0x2e63bcb1e6ad09472835135ed6c1b215e682b⟩
def b483:PLift (Impossible (0x8004010800040000000000000000000000,0x1269969149400000000000000000000000)):=⟨k 9 7 10 0xc3632f4366d97a11331b8451dcd506384e2bcd22e6b79ae5e2ed71033839bde904c872b2b94dcf85220a66acdd0733409cf410a14d2b51a15c32a3a8869862e6b8572c872365b39aacc1073e173c07835ca98b350ea087358f3⟩
def b484:PLift (Impossible (0x8080010800040000000000000000000000,0x126d969141000000000000000000000000)):=⟨k 9 6 11 0x84890f6a56cb4d8a17224b2722084309b1b429be544d63cdd337ae729640595236cdea33ad72b7a1d72a3070996ad4d615ba4a9b8c26acd8264405503563d01ad60b34cc7ac14c7a3⟩
def b485:PLift (Impossible (0x8800410800040000000000000000000000,0x12ed969141000000000000000000000000)):=⟨k 9 6 10 0x4a9854e11910d52cb568cb71bcd65acc5a32ceb55b3c38e3b365d590d4a4f146c35eb3109881a8129ad7a3⟩
def b486:PLift (Impossible (0x8000410800040000000000000000000000,0x1aed969141000000000000000000000000)):=⟨k 9 6 10 0xb37ea0b871156b53d67e938b7a0dd234e56cb36a579034d98f9b251f5f2439891eb04b9085000f3454ebc723acf2a70a71ab3⟩
def b487:PLift (Impossible (0x8000010800040000000000000000000000,0x12edd69141000000000000000000000000)):=⟨k 9 4 5 0x352a39e1200799e7ea4e0ae43cdeb⟩
def b488:PLift (Impossible (0x40002010a00040000000000000000000000,0x9249169141000000000000000000000000)):=⟨k 9 6 10 0x12aaac30e2773db20e9b0d96496aa599124d5469e9d2642d3367f5c9b22e4a48f91c116b55e49055b26758cd0e297622055c2c79f2738a1b294cb9ab3⟩
def b489:PLift (Impossible (0x40000010a00040000000000000000000000,0x924b169141000000000000000000000000)):=⟨k 9 7 14 0x1cb15b4f92e0f2460cd6a505725c16385607a749c3ed5242bbadd217cd647ca91de6b8ce815542b9a1e72a5cc368f059ab3356ccd11ed920c3b266b04cd64674d66d26cb153a90b5bd16641d300a1ab⟩
def b490:PLift (Impossible (0x1000000010a00040000000000000000000000,0x49249169141000000000000000000000000)):=⟨k 9 6 9 0x1aa845828456b867295ca8c8be48b77add2794e7e46980f13291a2d6459e5eb59aa36ac9482d058f4d95a4d4338487add62b35916298af1c02619d3⟩
def b491:PLift (Impossible (0x40000000010a00040000000000000000000000,0x1049249169141000000000000000000000000)):=⟨k 9 6 15 0x10ba752a381a4d74805115bcdba71908670b449242cd92c51ec69e81c0134b7eacdea322d32f3448e39580c45ce94eb0ce1ec6acd1b3c11b2ac223ace98a8d70da07cb2ceacfe9eb⟩
def b492:PLift (Impossible (0x8000000010a00040000000000000000000000,0x41049249169141000000000000000000000000)):=⟨k 9 6 8 0x135e6ab1eb9503b57aa7504039d394d97a4b16a2b203819ed00b95a04d227e49c1e70cc5275eefc580acde8c3⟩
def b493:PLift (Impossible (0x10a00240000000000000000000000,0x49049249169141000000000000000000000000)):=⟨k 9 4 5 0x65b4b5d48b7186479d8⟩
def b494:PLift (Impossible (0x10a00041000000000000000000000,0x49049249169141200000000000000000000000)):=⟨k 9 4 7 0x85a75c394456ecb5e9c2d62b0addab⟩
def b495:PLift (Impossible (0x10a00040000000000000000000000,0x49049249169141201000000000000000000000)):=⟨k 9 7 11 0x156f53d3660113d0f0074bd7bd3d3eca5016a7079aadea021b026a537184dd2251c11f63566ab5c6ae1305a5c220d0a546b57ce55ce5c824a8f3d272bd45c5a02659b189d2cf6a56e0b894dab⟩
def b496:PLift (Impossible (0x1000000010808040000000000000000000000,0x9249169341000000000000000000000000)):=⟨k 9 6 11 0x79ab79570209acc5192bd6e943a87a6ac56b53e5786c02f96c2de54dc6a8c8bd561caed2a6c30ce9ca81233e8d82ad79885b00360b5c2adea1b2c33a703⟩
def b497:PLift (Impossible (0x40002010808040000000000000000000000,0x1009249169341000000000000000000000000)):=⟨k 9 6 12 0x2ad79b65aad55ac59525f337cc9ef93a714dd6e51d7360d6ab486795a1d79661b7982a873221a8d4aba966acfb24c51f594dd0eae7b241bcdb3ce975a651a6090abd1042e6568a4cd6b⟩
def b498:PLift (Impossible (0x40000010808040000000000000000000000,0x100924b169341000000000000000000000000)):=⟨k 9 6 10 0x45563d5afb18806b92a126e51b48f2a51a676b79ab7bd2e56f22d5854c574724e8ac72c48c3⟩
def b499:PLift (Impossible (0x2010808040000000000000000000000,0x1049249169341000000000000000000000000)):=⟨k 9 6 12 0x6a4d9d40b719b916b564fea36316936cfe97e31795be55b9b0556b22c48f9e4b1652d356cc51be5c98c7e34d723f0d9a4db3ad603⟩
def b500:PLift (Impossible (0x10808040000000000000000000000,0x104924b169341000000000000000000000000)):=⟨k 9 7 11 0x3d2b78700e8b4cfd12972ec30d520702fb42b58674fc6d4fecf46d12012899a94cdde804ccbc403d2eb463b754e9c3aef4c35a042a09374b1735b2d9bdaae80f622e48153b19164aadd72459e58f329a29ae92a76301890ab⟩
def b501:PLift (Impossible (0x4010800040000000000000000000000,0x9249169349000000000000000000000000)):=⟨k 9 5 10 0x334a81514a6a108f83b5dad06a0288b755003⟩
def b502:PLift (Impossible (0x10800040000000000000000000000,0x924d169349000000000000000000000000)):=⟨k 9 7 14 0x3cd43caed6d43970394a60a431a1cb8d54a6347cc89492ab2ed59992ed24dc1ca4a9a4d51fd6997382d8de68970bf0157a16b22d15ab179305d46558b1eba4b8a4b8202cc48f970bdc79d4a10e55ab3⟩
def b503:PLift (Impossible (0x204000810050000000000000000000000,0x1179141000000000000000000000000)):=⟨k 9 6 11 0x31d3f146f4ac26a01a09a459d76610a4af79e570e9313105a59d1e48b4262b568f3059e48657b46e78a246c1bc88e9548b8d20fabe5c19caa2025b0325ac37cc105623⟩
def b504:PLift (Impossible (0x1004000810050000000000000000000000,0x201179141000000000000000000000000)):=⟨k 9 7 14 0xece5f8ac2380c023566adcdb6a1323964aa481449ab42025b9e97493a2aa4997a480f08a82b7bc962358924dcc76851f1099ed1e68321a3acac46e30c901d3569596da59ee4a67e0e4cf9aab1f0093a6074b802baa623⟩
def b505:PLift (Impossible (0x8004000810050000000000000000000000,0x1201179141000000000000000000000000)):=⟨k 9 6 10 0x85c8a39429c953a58f3ada27e162e59910ff384279289196e455d2d3272c5726b423c4c8eb2482dca4210d544783⟩
def b506:PLift (Impossible (0xc000810050000000000000000000000,0x9201179141000000000000000000000000)):=⟨k 9 6 11 0xcba0b30cd0c4c4af3a20658851e3a73261b902b454a56404b39ba705a846a504374a050404783⟩
def b507:PLift (Impossible (0x4000810050000000000000000000000,0x9209179141000000000000000000000000)):=⟨k 9 7 12 0x31aee05dd247f1e074b5cb6b54b0df2c5f6f5a22d26707fcc1ccb7572cc78b044bf1704ae08271582c751a3fcf08ada3adb69657bd3e6db1587106734ab6db5a9091cfb317e1091cdc18559321b2d476f51fe44b0a2af8b⟩
def b508:PLift (Impossible (0x304000810040000000000000000000000,0x1179141010000000000000000000000)):=⟨k 9 6 11 0xa3709123dd469081a24287bb1402c92a0fabd66d4e114e540d802dca0ad2b14ed3568df4314e57ab58b290fd5e0c954b⟩
def b509:PLift (Impossible (0x80104000810040000000000000000000000,0x201179141010000000000000000000000)):=⟨k 9 6 10 0x154c862368009a4441b93ad62cc5162924a13488497f983c2a0dc9799660ee424d4c560ea36890783a1fa812ce44d5a818754c4620b⟩
def b510:PLift (Impossible (0x104000818040000000000000000000000,0x80201179141010000000000000000000000)):=⟨k 9 5 8 0x6b60d6288829b25cbe254810d8a185001d6569e2d2410ea0c25703⟩
def b511:PLift (Impossible (0x104800810040000000000000000000000,0x80201179149010000000000000000000000)):=⟨k 9 7 12 0x4bd514f7a5197959e652178aea41e289282500bc41f164af4142b44bd4a8c552f03b12841d17e98064f4a0e0b54a9c4bd2f933ec3168352e10e0b3d2a381a148785c979f5743⟩
def b512:PLift (Impossible (0x104000810440000000000000000000000,0x80201979149010000000000000000000000)):=⟨k 9 6 9 0x553243c5bae17a2e81e4c8420b0cd9cc94bbc89e79520a70f16797a81d93b1a8752a2bcd0cc233⟩
def b513:PLift (Impossible (0x104000810040000000000000000000000,0x80201979149410000000000000000000000)):=⟨k 9 6 9 0xf481d851cc2084c94b95a067fa5074592c0a59e64b006ba541c2611345a91162a87dca9300a7ca2c31b158571625ab5790321d93⟩
def b514:PLift (Impossible (0x1400c000810040000000000000000000000,0x101179141010000000000000000000000)):=⟨k 9 5 7 0x127537cf6bba69bd4d0182d841f0f16870c9ea59843⟩
def b515:PLift (Impossible (0x1000c000818040000000000000000000000,0x4101179141010000000000000000000000)):=⟨k 9 4 7 0x189b17dc10aee560c789f09404f13b443⟩
def b516:PLift (Impossible (0x1000c000810040000000000000000000000,0x4101179149010000000000000000000000)):=⟨k 9 7 11 0x468939117e7f31479203595ecf3ea43b670b71812b4da6945b6bf2d10c8bec9824ed3762563f5c8665e8e368ad418d2a997645533d19d8dd4c8162c280d8dc6aabdcc8c467e0d00c5b5b4daefecf4d8c1b0c5a0cab⟩
def b517:PLift (Impossible (0x10004000814040000000000000000000000,0x109179141010000000000000000000000)):=⟨k 9 5 9 0x2d7423725a3df5255e876713515e60314345eae46c964389b24428e23⟩
def b518:PLift (Impossible (0x10004000890040000000000000000000000,0x109179145010000000000000000000000)):=⟨k 9 5 10 0x17686a9254658a488c8432d85e6cb2588dc1d0c947bd87145fab9e0b⟩
def b519:PLift (Impossible (0x10004000810040000100000000000000000,0x1091791c5010000000000000000000000)):=⟨k 9 7 11 0x46d214cf3a01a9abcd2b049073e2d1706227da496cb25a0061ca18387f70e8f38299fa754e92b01b4d323a7a0e74594d3be9274bcf13b422c8470ec32d1e0148345f29f10875a5663⟩
def b520:PLift (Impossible (0x10004000810040000000000000000000000,0x1091791c5010000100000000000000000)):=⟨k 9 7 11 0x25a2b47a57a29387753ab6167a9a5496c93c9d7a331e2405529a429b8086640a6aae312125c160ac4d4e0e1ea7cba192af7c0c34f3a4ef9c055888725821ccf2bc01d1749c3965c251092e92bcc32651dd08aa0ce8fa331ad3⟩
def b521:PLift (Impossible (0x100000004000810040001100000000000000000,0x10101179141010000000000000000000000)):=⟨k 9 3 6 0xd53efb4241404⟩
def b522:PLift (Impossible (0x100000004000810040000110000000000000000,0x10101179141010001000000000000000000)):=⟨k 9 6 9 0x7a9a4699839ae2f354c568f0c0d3c2688728f05d06385eae2f8bb5dcc39c582a16ea75a53⟩
def b523:PLift (Impossible (0x100000004000810040000100000010000000000,0x10101179141010001010000000000000000)):=⟨k 9 5 9 0x3e6a8d571b99ebd7d24cf2bc534eb1a6d4959a688c25711c289e835861404e3⟩
def b524:PLift (Impossible (0x100000004000810040000100000000000000000,0x10101179141010001010000010000000000)):=⟨k 9 6 10 0xb3a08bfb350fd074eccc6bb1087347b695be6386b69b7ca53119af1f29a2cf2634271e29a5e845a7cf285e398d399b54cd219b4805865d865b4748d1211d08d29f53⟩
def b525:PLift (Impossible (0x100000004000814040000010000000000000000,0x10101179141010000100000000000000000)):=⟨k 9 5 8 0x2d2ca81829789238f28b55e1c59cd1ae63c4e9d49e90b⟩
def b526:PLift (Impossible (0x100000004000814040000000000000000000000,0x10101179141010000110000000000000000)):=⟨k 9 6 11 0x1a746d722c69d085dd9e2d52ed48e63dde090992d02c47d91ae3d9d84391b2b44685e38836396cdae55d8e5b04605e2ead4c0887d4d55d639aa816aa04ca362b50f0a09c8033⟩
def b527:PLift (Impossible (0x100000004000810044800000000000000000000,0x10101179145010000100000000000000000)):=⟨k 9 6 9 0x84b125f1ddd9334ced5d4d76f005499a5a99f3856a2c9f3426ab07a10de69c3850c7496af4b⟩
def b528:PLift (Impossible (0x100000004000810040800000000000000000000,0x10101179145014000100000000000000000)):=⟨k 9 6 10 0x6e40057365ed55ea697a10e6833bca10512fd2d1a2520a211f312f72889de8298ad42c2b454220734cf24d5d4d974101e2169783⟩
def b529:PLift (Impossible (0x100000004000890040000000000000000000000,0x10101179145010800100000000000000000)):=⟨k 9 6 10 0x6c0d3860b498004abce17d9b2b0d4bc5c034e2d95c064c8458e8bc59e0833a26c6014341ad0b⟩
def b530:PLift (Impossible (0x100000004400810040000000000000000000000,0x101011791c5010800100000000000000000)):=⟨k 9 7 12 0x3131dcd468d4e92c5c7bd7390708482ac71709906b810eb4ac54460cd5009ceac152968ba428071709d68c3029e20581112d82052e10a2afe98a850c2305a227b2a0c5586a5c93⟩
def b531:PLift (Impossible (0x100000004000810040000000000000000000000,0x101015791c5010800100000000000000000)):=⟨k 9 7 10 0x8af4231384ed30435a2584968a3c45c07cf57280106f5694c16801e01301b948ae3366534687834cc6ca8117ac27089497e960806bf4a0318a81702da05daae5861867684b85449055e07cc6b1a724d4b⟩
def b532:PLift (Impossible (0x1000000000c000810040000000001000000000000,0x100010101179141010000000000000000000000)):=⟨k 9 5 12 0xdc9811b9ce70a21970604bcd94e98619aef17e05a69c33632a51a75b83da004743⟩
def b533:PLift (Impossible (0x10000000004002810040000000001000000000000,0x100010109179141010000000000000000000000)):=⟨k 9 6 10 0x464c1911ca11c3351183649d60aca4ceaf29bc3484fc60799c1ad3c1a5ffca78d0b8cb338b⟩
def b534:PLift (Impossible (0x10000000004000810040000000001000000000000,0x10001010917b141010000000000000000000000)):=⟨k 9 6 9 0xeb09f1b4b4cb385dab831a75ee446bcd92c9119892cb2a342bb9517c519d5d25a685b530cd9e29f3eb67d2a2e3302862365ca0e2d0c21783⟩
def b535:PLift (Impossible (0x1000000000c000810040001000000000000000000,0x100010101179141010000000001000000000000)):=⟨k 9 5 6 0xdc9a4c70a2313c5259cacc0861a2442194c743⟩
def b536:PLift (Impossible (0x10000000004000810040001000000000000000000,0x100010109179141010000000001000000000000)):=⟨k 9 7 11 0x18d13b298c522194c7433602b46a6895aecc42f34b55aed4cc3260d8aad79ee51a1c1164c6c9302392d0699e9305c48555e650f13d130210a86b4f182e2667ab4711e3d1a8d83e3227d16490a71942d2b⟩
def b537:PLift (Impossible (0x10000000004000810040000110000000000000000,0x100010101179141010001000001000000000000)):=⟨k 9 6 10 0x5e56844f015468f7f8b991086374318ed1c686341a34478f43c498f099575aba8d321a0168e174e210b070a95a53⟩
def b538:PLift (Impossible (0x10000000004000810040000010000000000000000,0x100010101179141010001100001000000000000)):=⟨k 9 7 13 0xc936756305c4849524a480a38510969b254b1ac96d5ec9926b492f129557b2e1c292f154bc76e0c69c93469746840a7dd183cd6998ed307016961c1f45836d2c352e9515e7ec31f1356c961442368879886531b33⟩
def b539:PLift (Impossible (0x10000000004000810040004000000000000000000,0x100010101179141010001010001000000000000)):=⟨k 9 5 8 0x28d521da69e1ad7c4887124cc70bc1abbc8df834c687d56cb47be50b44a97e3⟩
def b540:PLift (Impossible (0x10000000004000810440000000000000000000000,0x100010101179141010005010001000000000000)):=⟨k 9 4 7 0x8da242f3fa41d198dabd5094b⟩
def b541:PLift (Impossible (0x10000004004000810040000000000000000000000,0x100010101179141410005010001000000000000)):=⟨k 9 5 9 0x1a6af5245c139d3d57245231fade5099cde1b33f49a746a5e33583e8949ab⟩
def b542:PLift (Impossible (0x10000000004000810040000000000000000000000,0x100014101179141410005010001000000000000)):=⟨k 9 6 11 0x29a54b18eb37f1d7b522a16560a34c6fa769a8598e94ebda6bb616ab452a666d5cccc6a96884a90d684748a84746385b4da33⟩
def b543:PLift (Impossible (0x1000000001004000810040000000000000000000000,0x10100010101179141010000000000000000000000)):=⟨k 9 6 9 0x1e4f3f4daf05e155e271295c93148f33bad2d331a4770940cd150b91645e6f85b31a84766a378210c3569779c0d790ce6c2b56959f3⟩
def b544:PLift (Impossible (0x1000000100004000810040001000000000000000000,0x10100011101179141010000000000000000000000)):=⟨k 9 4 6 0x6498d70d4d93a30cd1d4b7a⟩
def b545:PLift (Impossible (0x1000000100004000810040000010000000000000000,0x10100011101179141010001000000000000000000)):=⟨k 9 6 9 0x51b14636a8c35389a0413e3234cf691f1b7aba1a96a35995547a531f168c330079d4d583854f31acce2deb⟩
def b546:PLift (Impossible (0x1000000100004000810040000000000000000000000,0x10100011101179141010001010000000000000000)):=⟨k 9 6 8 0x8cc2d5353b5aa70a5d291c7983bc80aaf48031a3c5e8f554f24f16f5d2d548d20d4d547983846a8fa3648deaad4c3355a966378f5240f5df3⟩
def b547:PLift (Impossible (0x1000010000004000810040000000000000000000000,0x10100111101179141010000000000000000000000)):=⟨k 9 6 11 0x3509a03442998d63bd00e2e268d0d88c319ae773dac7aa62ae46715018d352f56e32c953af3c48263cd3ef3cdee37ab58208cf171e799d3d83ab2fdb631a33c7ce8aa47cf48920cdc743⟩
def b548:PLift (Impossible (0x1000000000004000810040000000000000000000000,0x10110111101179141010000000000000000000000)):=⟨k 9 6 8 0x8d11b11a198d5e5974609c0d46663b56bd9859f1dae8aa717ced741f3ead17ce0784c8d5d5331eb⟩
def b549:PLift (Impossible (0x100000000001004000810040000000000000000000000,0x1010100010101179141010000000000000000000000)):=⟨k 9 7 13 0xc50a5055108463ce6f0cf99cd066b5d1479470a649f30655637d26af14ad38c83392cb2aa3cca852c423f4cf715a94ed438aa3ce4b551af4b553e5b31200493d2b066d5eadd027654a6ea404657499e66348e2019b33⟩
def b550:PLift (Impossible (0x100000010000004000810040000000000000000000000,0x1010100011101179141010000000000000000000000)):=⟨k 9 6 12 0x34faf02014e2666d503789ec654a687d578b2b33657155d0cd2201688b4daaf0a1a96e350f854b5566ea5430678b37d4f12ab85a21855296e350f1094f4b⟩
def b551:PLift (Impossible (0x100000000000004000810040000000000000000000000,0x1010110011101179141010000000000000000000000)):=⟨k 9 6 9 0x94b264baa34887bcd74fead998adea8446d5f4dabd4a1a255aa60cdca53ca6ae26cf37294e818d7a066ccd6b⟩
def b552:PLift (Impossible (0x1004000810040001000000000000000000,0x101010100010101179141010000000000000000000000)):=⟨k 9 4 6 0x3a68d6a88318a52f52a9a34f5b575344333⟩
def b553:PLift (Impossible (0x100004000810040001000000000000000000,0x101010100011101179141010000000000000000000000)):=⟨k 9 6 9 0x296a71a84e17c553317988dec98e146a87a314d1d4b31a95deb31a636cb0d2f314d1f4629a3a96f581b⟩
def b554:PLift (Impossible (0x10000004000810040001000000000000000000,0x101010100111101179141010000000000000000000000)):=⟨k 9 6 10 0x2f22194c21253bc8166c71ad5f57c92965b46e364b41a1c52e8688ade2c56a16a46086ef215a9a24dd49c4cad1b28f24b65301c52e8781b⟩
def b555:PLift (Impossible (0x4000810040001000000000000000000,0x101010110111101179141010000000000000000000000)):=⟨k 9 5 7 0x1a9a079aa6564a45279b371b0accaa623dc9810d5c65a999819eb⟩
def b556:PLift (Impossible (0x1004000810040000000000000000000000,0x101010100010101179141010001000000000000000000)):=⟨k 9 5 7 0xf4e32ab92af00253f49b35db69a155b2d0bccb4c6b44c17c64f715a94c69ab⟩
def b557:PLift (Impossible (0x1000000004000810040000000000000000000000,0x101010100011101179141010001000000000000000000)):=⟨k 9 6 9 0xa516064c56b03ac2681d15af8b31acca2dc6b28d6858cdd6492f1950b07a1468574acc7e933c933026b29b0f98d743⟩
def b558:PLift (Impossible (0x4000810040000000000000000000000,0x101011100011101179141010001000000000000000000)):=⟨k 9 6 10 0x2f36dd70859b3d2946c31e0d3620d1a37198db4868ce14390bc4ecb7254331b0b579e4cd8e36dbb6586ba1a2e57b274da38d78c51b6db2964f2eab54d79fa4d998d6b⟩
def b559:PLift (Impossible (0x140400810040000000000000000000000,0x5179141000000000000000000000000)):=⟨k 9 7 11 0x266b53079ec3ad1aca5592f33c7b12341b6c2e705ea4b9207355c40ba902d0963d67d4c86ed1c84376835e517057c48cab6e351bed0b98d55891f6487d5a247bad750d6512749085cfeb⟩
def b560:PLift (Impossible (0x100600810040000000000000000000000,0x45179141000000000000000000000000)):=⟨k 9 5 9 0xc5f4b0801c4043e49931c4a530341632da1b60b71ca7f21c4182c3fcc0ceb⟩
def b561:PLift (Impossible (0x8100400810040000000000000000000000,0x45379141000000000000000000000000)):=⟨k 9 5 9 0x8e14330395aaf2c95415fe5c0acf78202683d1a04f1672a65970c3⟩
def b562:PLift (Impossible (0x100400a10040000000000000000000000,0x8045379141000000000000000000000000)):=⟨k 9 6 10 0x16a49cef238232056a8af55f37ce9324993200b60a796dd6b0bc01341f67cec4b2fcb07b1703⟩
def b563:PLift (Impossible (0x100400818040000000000000000000000,0x8045379341000000000000000000000000)):=⟨k 9 5 7 0x4608abc335499cb6009a0ed2e0980481aa50ec3⟩
def b564:PLift (Impossible (0x100400810040000000000000000000000,0x8045379349000000000000000000000000)):=⟨k 9 6 11 0xd7d8e4191e3062e7363809e14e9b054c1b2e3c61893e51ce562a25e297b8ed6c13381e203c4afb0278a957173270150264cc722039f652881e6cb621c683⟩
def b565:PLift (Impossible (0x100000008400810040000040000000000000000,0x105179141000000000000000000000000)):=⟨k 9 5 6 0xdf3daa1d833324af101658695e64a359e0a40d3⟩
def b566:PLift (Impossible (0x100000008400810040000000000000000000000,0x105179141000000040000000000000000)):=⟨k 9 6 11 0xf49504e005587e9b39509e895361034382a4cc487b7c4d32a9aa600a823402f381a4400420d9587c3c1b57af0009f6a4cc399464e1607de068701b38964c1a6092a663⟩
def b567:PLift (Impossible (0x100000000600810040000000000000000000000,0x10d179141000000000000000000000000)):=⟨k 9 7 12 0x28f12fc4fd2d4560932b18275b805baa74547a46789890c6b50cdd3aa24f5629e895ed261798f3d54aec5bd62a742a745cd13942c0e256e20b8615e0f3e4ca52b3ac86af741637003⟩
def b568:PLift (Impossible (0x100003000400810040000000000000000000000,0x10d379141000000000000000000000000)):=⟨k 9 4 5 0x1836d3c45e63364e3c7083⟩
def b569:PLift (Impossible (0x100001000400810040000000000000000000000,0x210d379141000000000000000000000000)):=⟨k 9 7 9 0xa4877ca70796621e9214c4b651e4863cf3f434418b3c60b8f17815899764bf053b0832ac1b10b971b74976c174ac7961c096c3a49562458245cf12cc91c6d0e09ec252834ae186c050c899c6daa12c47eac12f71893⟩
def b570:PLift (Impossible (0x100000000400810040000000000000000000000,0x110d379141000000000000000000000000)):=⟨k 9 7 9 0x52df481e1923b55e0700e7902ee08b3cbd1870ae78668374e5524c70a50c48e16996913cab118e65225cc9987aeb6c0d1e2535489c7864f55067b47895d018e19d24cf958b23449975e6ca3c908301853⟩
def b571:PLift (Impossible (0x1100000400810040001000000000000000000,0x100000105179141000000000000000000000000)):=⟨k 9 5 10 0x894498df68225d8df6d8028aaac1622979a38b14715027e3c5020209333⟩
def b572:PLift (Impossible (0x1100000400810040000000000000000000000,0x100000105179141000001000000000000000000)):=⟨k 9 7 14 0x1267aa24d8d1f38c6de8f348f4020eb4aebce09d3eead99240809d2c69c5344d0f392d50f3216df64f9d9254b6eccd2f03655bddacc65f192629ecd2004cc89a63c7acfa98a81e43abda4096dd126e241c1a7a5bd20b⟩
def b573:PLift (Impossible (0x1004000400810040000000000000000000000,0x100100105179141000000000000000000000000)):=⟨k 9 7 12 0x20e9071a434b548502ff182aac0c48436e34820c3aac0c284b398a82e299efc6a90bf05167494f550f02f2258164366bd4d2ad34828a073c5010099e2143104258d320eeb7ea8206153⟩
def b574:PLift (Impossible (0x1000000400814040000000000000000000000,0x100104105179141000000000000000000000000)):=⟨k 9 5 8 0x8a3edd78814bf5e5721a615828bcda55f21b9ceafa8a9cee0ce864b9de0b⟩
def b575:PLift (Impossible (0x1000000400810044000000000000000000000,0x100104105179145000000000000000000000000)):=⟨k 9 6 11 0x167cfd444f579e689eaf33d482d320b630b845364b2449c10134cc1097198a86f8a141264cd938bd745041cf3992bde3c252a0e00c16d1c49a345a33⟩
def b576:PLift (Impossible (0x1000000400810040000000000000000000000,0x100104105179145004000000000000000000000)):=⟨k 9 6 7 0x167170516a5993a8aff952f6019d0cb3d4bcd1033c54a097578c16597a008af14b44c092068cd2b⟩
def b577:PLift (Impossible (0x400810050000000000000000000000,0x101000105179141000000000000000000000000)):=⟨k 9 6 10 0x12528d7c49ecc4a6e35eb310b0972614792518634a623a4c5102a66ee3528d79580b3123e62382fb2478a10cdf337b41980d0276cc46f5ef91282cf9b0d0678d6b⟩
def b578:PLift (Impossible (0x10000004000400810040000000000000000000000,0x101000105179141010000000000000000000000)):=⟨k 9 6 10 0x353bea6eb02b98d86a02a42c3a2e1529c0a8413683384a05e6b1368933ce0c449896991667ce0b8582ae73852154d125c2a2054d4b⟩
def b579:PLift (Impossible (0x10000000000400810040004000000000000000000,0x101004105179141010000000000000000000000)):=⟨k 9 4 5 0x6a99a21afb3a7b8d3e70598⟩
def b580:PLift (Impossible (0x10000000000400810140000000000000000000000,0x101004105179141010004000000000000000000)):=⟨k 9 4 5 0x1a4b707146b00eb2a⟩
def b581:PLift (Impossible (0x10000000000400810040000000000000000000000,0x101004105179141110004000000000000000000)):=⟨k 9 7 11 0xb95ef21cf4681325a0c2a12ee6b8c13834f716cf26d1cc384a6a833f1eedbe033c496c980eb87c26192da11582da3c1156cccd6d55449f5f436495664f57ac5ad923590d31dae77b526e1c125ae522c3e7058d3⟩
def b582:PLift (Impossible (0x100000400810040001000000000000000000,0x10101000105179141010000000000000000000000)):=⟨k 9 6 13 0xc9d535b266be4c6b568609702359b264b6a66b97d298ed686a5eabd7b935cad296bb5ed74b20e2861b4418f0361b7681dfd5f27db7ebf0ccb608ce7d9fa6669e41c613⟩
def b583:PLift (Impossible (0x400810040001000000000000000000,0x10101100105179141010000000000000000000000)):=⟨k 9 6 9 0x3564f7be94492fbcd152687f5d262883331acc6240098415be4b8fe652b39fd7d94bc833382ef26212a9b145984a66ad44a52ce41623⟩
def b584:PLift (Impossible (0x1000000100000400810040000000100000000000000,0x10101000105179141010001000000000000000000)):=⟨k 9 5 13 0x57a2c91e2be53c54f03d0982c90a8ced23cca84b04f082ea0260b75995b8⟩
def b585:PLift (Impossible (0x1000000100000400810040000000000000000000000,0x10101000105179141010001000100000000000000)):=⟨k 9 6 9 0x3549fe6430046cc12af5634d980b35c1499d244bfae56f51566602d2ad6cc12092a3a02e8975f5df3⟩
def b586:PLift (Impossible (0x1000000000000400810040000000000000000000000,0x10101100105179141010001000000000000000000)):=⟨k 9 6 10 0x6ba9a21a333aa87894a46e637a05a8dc86f56b12bbca531c49f5ee683331af369ac9e95e24c167d67971a04c587ce0b⟩
def b587:PLift (Impossible (0x100000000001000400810040000000000000000000000,0x1010101000105179141010001000000000000000000)):=⟨k 9 6 9 0x3b2eddf2346610e52550b478c366e95d4d4a30d12d868b311d2449042ab5e1f5f4dbacf5e4f4e32a9ad60a95f81011e2044af4b⟩
def b588:PLift (Impossible (0x100000000000000400810040000000000000000000000,0x1010101001105179141010001000000000000000000)):=⟨k 9 7 12 0x6a23504ad021328b7af52f5d543359a070584ca3c460b59344a5f5b27288688eafe8f98d7b9f9ae01690e879348657b9e2a0f494c46a0fcd17037efc0c43c9541aeaa182d05b83a3bd253d2d6b⟩
def b589:PLift (Impossible (0x400810040000000000000000000000,0x101010101000105179141010001000000000000000000)):=⟨k 9 6 8 0x194c6e7ef93e8779b6ea3287f7b8d9e635db767344a2dae237f343a24a7f5ad62b7c80ac352b14a962315ad36a98ad2e7e45ae0b⟩
def b590:PLift (Impossible (0x100280810040000000000000000000000,0x5579141000000000000000000000000)):=⟨k 9 5 9 0x12892a9e974c9b210eb6e97d58fd2244a1bcf375b8e158ea23387367c9c3d0d0b⟩
def b591:PLift (Impossible (0x300080810040000000000000000000000,0x5779141000000000000000000000000)):=⟨k 9 7 10 0x39c167952a508cb1673b678b97252b074fb1572c01534e160f8b1c6a02d314583a182dfa51ee70e1454fc60a39310305a1a8c1ad4c0f485919534db82eb3cf9d8815e16c9ba2a0d31754d8ca784c3⟩
def b592:PLift (Impossible (0x100080a10040000000000000000000000,0x205779141000000000000000000000000)):=⟨k 9 6 12 0x16aa36c7978af579b44614f963e0699a23228c9796c66cc147bc8f3f2f2873a20163a18e4786de534cc67550d418f95cfcb6320c3⟩
def b593:PLift (Impossible (0x8100080810040000000000000000000000,0x205779341000000000000000000000000)):=⟨k 9 6 10 0x72d2587a5858c5782ae0d8b1515c1fb3a49558714cc4bf4b0f6310ab0a66e5d4d4654e2e2f7f654f586541278da8f28616a4c64ff185212ac603⟩
def b594:PLift (Impossible (0x140080810040000000000000000000000,0x8205779341000000000000000000000000)):=⟨k 9 6 9 0x60da6077b4d3079b08515c21e61c15c215c199381c2d8e0c1cb8da4cac908ac1c33b4d309803⟩
def b595:PLift (Impossible (0x100080810040000000000000000000000,0x8245779341000000000000000000000000)):=⟨k 9 6 13 0x14aa5d46a2c527fa35049c312e161be24712f078b974a024f9a58e96ce8f0f0b44e1c98c3⟩
def b596:PLift (Impossible (0x300200810040000000000000000000000,0x55f9141000000000000000000000000)):=⟨k 9 6 9 0x89814a4b0359b53c54ae1439077cb17c951ca6ababc1965465e639449828eade9ca893⟩
def b597:PLift (Impossible (0x140a00810040000000000000000000000,0x2055f9141000000000000000000000000)):=⟨k 9 4 7 0x1099f1554a7af2d3c95e724a3⟩
def b598:PLift (Impossible (0x100a00810040000000000000000000000,0x2455f9141000000000000000000000000)):=⟨k 9 6 11 0x9b0372af204e32620c48291243709b4ebf290729ca366c5bcdfc9b7dac0ab6856037cede6dc4829ebb4bde6cb4a06253d79240851e9f570805e464c9e56a3⟩
def b599:PLift (Impossible (0x100200818040000000000000000000000,0x205df9141000000000000000000000000)):=⟨k 9 6 12 0xf36294e6af5b2476f56997ad7982a4c2b0bdd321cfb315eed267d9504cdac07ab94877cf528dd6e8d9b16ea5cda592b39781364a8e73c1c6eaa426703⟩
def b600:PLift (Impossible (0x100200810440000000000000000000000,0x205df9149000000000000000000000000)):=⟨k 9 6 12 0x62db116a9315b9e92d895b3749c3c6358241295a4208ccf3b5cc842c9a0f14ad2f968bd64fb85013c665a2dc264f8d2aeb⟩
def b601:PLift (Impossible (0x100200810060000000000000000000000,0x205df9149400000000000000000000000)):=⟨k 9 4 8 0x81a0b4cb7ca303bd909903f48728898038a⟩
def b602:PLift (Impossible (0x100200810040000000000000000000000,0x205df9149420000000000000000000000)):=⟨k 9 6 10 0xc502365085aa6db7cde8a364db79a5f1e804ce6c94651994bca8cd439897560b54f82a1ea68466699406a9466a1cc4babb2643⟩
def b603:PLift (Impossible (0x140800810040000000000000000000000,0x57f9141000000000000000000000000)):=⟨k 9 6 11 0x1a972e875a3207244a60f0c725e70972864b5e28e949309c2ec70933cbaa1e66940a9f3f858b25548e12e4a5af3ab⟩
def b604:PLift (Impossible (0x300800810040000000000000000000000,0x457f9141000000000000000000000000)):=⟨k 9 5 9 0x7658f0087503963c26bd006258e58f0ac94964654d94556b0bc8d997243a6465703⟩
def b605:PLift (Impossible (0x1100800810040000000000000000000000,0x2457f9141000000000000000000000000)):=⟨k 9 5 7 0x4515e7193661344467ab418522403d38faa04b1da5055703⟩
def b606:PLift (Impossible (0x8100800810040000000000000000000000,0x12457f9141000000000000000000000000)):=⟨k 9 6 8 0x40d0a727a54d32b779226c63cd135bbdbd31c87255ec6036513cd9c951a242b2f41b2c8bac44bb0e454d8b⟩
def b607:PLift (Impossible (0x100800810040000000000000000000000,0x92457f9141000000000000000000000000)):=⟨k 9 7 10 0x224dc09070caf188014db1be6068325364004bd0cba8d94d96963e048caed2c7d8ead0614c55c97baa7d90c519501865a6c8f40b6c9258395a8c16dd4833dc8a9b160d502db1c0debccfcab0c5a0d4b⟩
def b608:PLift (Impossible (0x300000810040000000000000000000000,0x5ff9141000000000000000000000000)):=⟨k 9 7 11 0x1594b16f36ab85b54c463396cc956bbe549e84cd9357f9326d9e0e9f6c994d8df355b106dca6518d6b65712a6329b23050cf3a4ba3acafc6391c9b3e4e50c659cad86134c25fadde8d3594a97b408a9dcebf6d92a0732648f0b⟩
def b609:PLift (Impossible (0x100000818040000000000000000000000,0x205ff9141000000000000000000000000)):=⟨k 9 6 9 0xd979bb59aa57e273c076ed6e3d4b70d959a1b89cb779cf9795813859ef0b43cb64fd6a327ef9fb7bac92eb24d802e1549933⟩
def b610:PLift (Impossible (0x1100000810040000000000000000000000,0x205ff9149000000000000000000000000)):=⟨k 9 6 9 0x1515a38133ca924f6394484795c28f7c640f149828170c2b193386178497a9b2e3cde7a35b923c54881469331260b72c2d14b0da6a6ccc256e3⟩
def b611:PLift (Impossible (0x140000810040000000000000000000000,0x1205ff9149000000000000000000000000)):=⟨k 9 6 12 0xc72a3225c29336da04f13023e499c79f67126e24231e697889ea009893393fd700138133c60c81e2d78b6484cc2ec6496cf0ea655b66f96e375b679e43⟩
def b612:PLift (Impossible (0x100000810040000000000000000000000,0x1245ff9149000000000000000000000000)):=⟨k 9 6 9 0x10a044a072f4258c36b30478ad0987902e1e56332719a970c0821c289d2949f9c230e33521853⟩
def b613:PLift (Impossible (0x400200810050000000000000000000000,0x105579141000000000000000000000000)):=⟨k 9 5 9 0x2728a00884dddd748af42f1b32d76f13d08b6e2c96a3d4a8c52270404d2b⟩
def b614:PLift (Impossible (0x10400200810040000000000000000000000,0x105579141010000000000000000000000)):=⟨k 9 5 8 0x136917252bcc844f4b11916b52c1f2c03474b77fa751a715a0d32025585256e2ab⟩
def b615:PLift (Impossible (0x100000400200810040000000000000000000000,0x10105579141010000000000000000000000)):=⟨k 9 6 10 0x627d2544da3401f8c578010c511f3e352c16b804ed0d3aae269b12f09a0cfae138434eeb8c850f314abd00a1485b33⟩
def b616:PLift (Impossible (0x1000000000400200810040000000000000000000000,0x100010105579141010000000000000000000000)):=⟨k 9 5 10 0x96c9e03608af66789abee9986ccb37930ccd2e327cc190b6aa5d55d33099e50496b⟩
def b617:PLift (Impossible (0x400200810040000000000000000000000,0x1000100010105579141010000000000000000000000)):=⟨k 9 6 10 0xe35b26dc6b71a0312a598ba5add305b652999246c09a94dc69b782ff2044264a53036b5833e9b2504791ad6893f49437dd7882d3e60c41a0c1ae096999e4d062dea5e73⟩
def b618:PLift (Impossible (0x1000402000810040000000000000000000000,0x105779141000000000000000000000000)):=⟨k 9 6 12 0x1e6b0c2f0690ee9b43bb02a46634f36ca4aa1947f1dac143069b0bafaf56db664cf47bafaf55b21cc03d1b9c2d54320869ad7190034143a5211b6581a80db235d2aab7a1b3⟩
def b619:PLift (Impossible (0x10402000810040000000000000000000000,0x1000105779141000000000000000000000000)):=⟨k 9 7 12 0x42a1fab05b2a96143a74a9e69666631377930cb5596492ecd2af223bbdc5361a62788ddb6ed374f8663b325a61492bb2dca595a69916b52e46f860ccea76695a3229e62150f666e5b2a1ea4979d3d3⟩
def b620:PLift (Impossible (0x402000810050000000000000000000000,0x1010105779141000000000000000000000000)):=⟨k 9 4 6 0x9a8798349d0d779139542a16b59e60b⟩
def b621:PLift (Impossible (0x1000000000402000810040000000000000000000000,0x1010105779141010000000000000000000000)):=⟨k 9 5 8 0x1b20cbe2dedb633438c9871ea9b33e6c930e72a5bfc629821a6cc⟩
def b622:PLift (Impossible (0x402000810040000000000000000000000,0x1000001010105779141010000000000000000000000)):=⟨k 9 6 9 0x10a69a0cc3094d9260923442c6b8271a20c329b1086bd5a3985adc6adf05b0d64985af0360cd9394c92662413442168375419d05495279ad71934d066694c06ea74b7105e73⟩
def b623:PLift (Impossible (0x408800810040000000000000000000000,0x107779141000000000000000000000000)):=⟨k 9 6 11 0xc51b89ee36866972b034ca822a6fd0d7661a46ba33a5a8423a9ac7c96a371b2505a2343db4334a8d15e4104b5acd2002904abdec5e32a8c9220a9913⟩
def b624:PLift (Impossible (0x400800810040000000000000000000000,0x10f779141000000000000000000000000)):=⟨k 9 7 12 0x25b4414c5255be088975fa42ba668685e30e689a3f182f14a98b47b42de996d32e19101c91aa741289745d08251b1485a250b86cce968928e0952e09b1a17558ac112f9584da6c22745d64dbfb24ef42221603⟩
def b625:PLift (Impossible (0x400000810040000000000000000000000,0x107f79141000000000000000000000000)):=⟨k 9 6 12 0x1c964e960cc262486b8ea3e7896e69785c18b5c15a400d0d599ea8d1a6d0d6b352a08e47a9a9a65c47bb70864c4cf35ad4753d32f57aa9ecc4fbb33db8d385e0c37c8851da4a9913⟩
def b626:PLift (Impossible (0x10048000810040000000000000000000000,0x505579141000000000000000000000000)):=⟨k 9 7 13 0x2542bce8925de4101491f3992d92d33d7a331a6a902fc0c857fd7895e4199da9d6d78cb968b0748cc55bbe8d9a011bbdb1980cfabc886e16bc9bb5ed606c0c49c301be44389ba732623⟩
def b627:PLift (Impossible (0x1000048000810040000000000000000000000,0x10505579141000000000000000000000000)):=⟨k 9 6 9 0x38d44b1c69eae278f9589464c65311c2758c225ad94a8bdc57c75655bad33db7556e60bc73027f1e367310434c93f9022933ab1f5a26af3da633dbc932642a9ad703⟩
def b628:PLift (Impossible (0x10000000048000810040000000000000000000000,0x1010505579141000000000000000000000000)):=⟨k 9 6 12 0x664a816a37074806db3f1a72a12c1b07507ea2674ae35add3a705a55b3315e26d3578640c6ae520bead1adc69f7cafd2358c69abdc6b2998f465423⟩
def b629:PLift (Impossible (0x48000810040000000000000000000000,0x10001010505579141000000000000000000000000)):=⟨k 9 6 11 0x1899285817181b9a837819cc46f9ce612abf27f2e20033d5c26bcec6b8217c6dae34b65fce8dc0331acb3a2c90b6099171b74f21ba4e309f56b58a45325a58a4b80cf54b984e0b⟩
def b630:PLift (Impossible (0x10040200810040000000000000000000000,0x50d579141000000000000000000000000)):=⟨k 9 4 6 0x453a06af1a73344982abeb3490abd6b⟩
def b631:PLift (Impossible (0x10000000040200810040000000000000000000000,0x1050d579141000000000000000000000000)):=⟨k 9 6 10 0x44a12df6b8c32da8582d2c69ba469759a56fabc69d263f1ea7126cc060e9e0a99b27042182e168c11efd455b33⟩
def b632:PLift (Impossible (0x40200810040000000000000000000000,0x1000001050d579141000000000000000000000000)):=⟨k 9 7 11 0xe346a928a35ad68a8ba5b3707868d3d9ba53824566e8a0ccf8b5dc6d1fbe4ad7438aac16b33058c9b3660d6e360b8cb307bb8d6a601ae926199a371b55d5ad784f9304b4e9fa1ae4852295afc6e9bac147bad41228d799ead99e73⟩
def b633:PLift (Impossible (0x40800814040000000000000000000000,0x50d779141000000000000000000000000)):=⟨k 9 5 9 0x28d8a32429506297ae05e644cf1f8dae194a89685c3⟩
def b634:PLift (Impossible (0x40800890040000000000000000000000,0x50d779145000000000000000000000000)):=⟨k 9 6 9 0x82412a732d06099271b502df69ba11da44fe3a5fad499254bb6df12a63f1a7a31294a1cc9c412e65f0dd3d4a39234918910b⟩
def b635:PLift (Impossible (0x40800810040000000000000000000000,0x50d7791c5000000000000000000000000)):=⟨k 9 7 11 0x3a6948b28bc1228fd22c91c250a9993540334a4bd169be030f8a10bcb74ba439924ab99e92ec66bdb02442d499789651a533d1f0d69d8d060cd42ea91ad5a5690bcb458a3293e970eeb⟩
def b636:PLift (Impossible (0x1000040080810040000000000000000000000,0x50df79141000000000000000000000000)):=⟨k 9 6 9 0xcdb59dbf0969ccd468035bbc55699b36e709aa1a786034c754137112d86ccc55bbc53c9982b8c26fa2f02fd82ad311f8d46e0059a7143b56bd558feb⟩
def b637:PLift (Impossible (0x10040080810040000000000000000000000,0x100050df79141000000000000000000000000)):=⟨k 9 4 6 0x422720cb83155e6cba3⟩
def b638:PLift (Impossible (0x10000000040080810040000000000000000000000,0x101050df79141000000000000000000000000)):=⟨k 9 6 9 0x85f231d1e3a2b0d99c90a5abc27b74b92c55c979fe502168e1f2338d60c460ba7b0e232cc3e60b6460a36c754634b061b3⟩
def b639:PLift (Impossible (0x1040080810040000000000000000000000,0x1000101050df79141000000000000000000000000)):=⟨k 9 3 4 0xe4a2883e60c⟩
def b640:PLift (Impossible (0x40080810040000000000000000000000,0x1000101150df79141000000000000000000000000)):=⟨k 9 6 12 0x36d2ac0bf582fde94c92cc92d1d449c5abe86e655ba817eb1ad943954cc3e79cc26e2cdfc35371bf54b4d9af36cf85a0df0ac199e8c19c64686df1c1678afaf72834eccf3325e13⟩
def b641:PLift (Impossible (0x40000814040000000000000000000000,0x50dff9141000000000000000000000000)):=⟨k 9 5 7 0x654295c21dab4ccb47f91e6842d2c1654c643⟩
def b642:PLift (Impossible (0x40000810040000110000000000000000,0x50dff9145000000000000000000000000)):=⟨k 9 5 8 0x62f0c139e115c39a6746026688968b134b92342c83ae3⟩
def b643:PLift (Impossible (0x40000810040000100000000000000000,0x50dff9145000000010000000000000000)):=⟨k 9 7 12 0xd50859b6db0d2330ddc925c2ad723349324f8a8c472bf7950cb992ae42e753d003cfbe463943c9823b18e469449e395ae330a1639266a047a314d257927722831a664ea00675c4dd649c06b93511b4381931c9d42d6e3⟩
def b644:PLift (Impossible (0x40000810140000000000000000000000,0x50dff9145000000100000000000000000)):=⟨k 9 4 6 0x1893751292621669fcd8eabba⟩
def b645:PLift (Impossible (0x40000810044000000000000000000000,0x50dff9145100000100000000000000000)):=⟨k 9 5 9 0x10b6560b0e471ca8bae3e0d1d5761d686d91eb7b6c63⟩
def b646:PLift (Impossible (0x100040000810040000000000000000000000,0x50dff9145104000100000000000000000)):=⟨k 9 6 9 0x7680d3e38f2c146f92b1fa9a419ed5b715702108f98a8829a85b73aaf66b701874e34aeb45b15c09b56df4f6526e840ccb2e5f08737a9f91a440333e663⟩
def b647:PLift (Impossible (0x40000810040000000000000000000000,0x10050dff9145104000100000000000000000)):=⟨k 9 6 10 0x1ce721418e4d436409c8d931a5f33acd8c7c8078b11c97c06695d7a9be3975027aadb9d646f00eb4c629aae16a8d99f3⟩
def b648:PLift (Impossible (0x1000000810040000000000000000000000,0x545579141000000000000000000000000)):=⟨k 9 6 10 0xc4ad005d32b71e980d1bf320c9218c0626eb657a7037cdd3d38be4913d265cd25ce008d4b⟩
def b649:PLift (Impossible (0x4000000810040000000000000000000000,0x1545579141000000000000000000000000)):=⟨k 9 6 9 0xaf5c540687a2b5271cf8000af4d0b81bcd79b45e2f5d0b2acd39460bbbcd22482daa33268b56b9300699cbc93c1c9da772889bcd919579b5e8aae4f520791c0d4b⟩
def b650:PLift (Impossible (0x810040000000000000000000000,0x5545579141000000000000000000000000)):=⟨k 9 6 10 0x46422c80e2d1e945a115f2991a410933e301925b8f4f8b0db2085a972410ce6699efd4611982dca31f586d90491a156424b01be7551a644d4b⟩
def b651:PLift (Impossible (0x1004000800450010000000000000000000,0x1179151000000000000000000000000)):=⟨k 9 6 12 0x266f7189b7cd2b97b70bada85e695b6b9c53a9a2dea5cd722b309ab5db3adb244aeb69568e492cb22ee1e84d2f24e1e3⟩
def b652:PLift (Impossible (0x11004000800450000000000000000000000,0x1179151000010000000000000000000)):=⟨k 9 5 9 0x1cbc0cb796bc733c9385b936df135ed649c3f94184312f13135b9c6557461b0c9b13⟩
def b653:PLift (Impossible (0x4001004000800450000000000000000000000,0x10001179151000010000000000000000000)):=⟨k 9 5 9 0x16daa0d01c58f4c1d2418f7a12dd3a7e8aaf65b58f50b1703⟩
def b654:PLift (Impossible (0x1004000800450000000000000000000000,0x4010001179151000010000000000000000000)):=⟨k 9 6 10 0x6b5186b76986d356fc2ee91da64cbf765035db99dac19849425820e936b626141ed2c3e512ff9a8dc213d812b979e591076f32d5955381ef3⟩
def b655:PLift (Impossible (0x1004000804050000000000000000000000,0x1179151400000000000000000000000)):=⟨k 9 6 11 0x9533d069d0a28e91b965af91be4fb82058204daf2196d5eec5e9838f18b59d29f7027263423⟩
def b656:PLift (Impossible (0x1004000800050000000000000000000000,0x1179155400000000000000000000000)):=⟨k 9 7 10 0xcba0a814288749d0395a8388df9ca92984bc820d952f6532d1d4d63c86c39aed4141ea23bad182ed78d2d736bfcc46e13842b4ac4b476952643c618e5687394b5c37c98c132642066a6a64cf2639a12ceb⟩
def b657:PLift (Impossible (0x10000004000804050000000000000000000000,0x1001179151000000000000000000000000)):=⟨k 9 5 9 0x62db778a0c72114ef65d2d9487c5e65b9992154e4ba8432c8f142e079cd3e754cad0b⟩
def b658:PLift (Impossible (0x10000004004800050000000000000000000000,0x1001179155000000000000000000000000)):=⟨k 9 5 9 0xd5ce0ba3212a0535041e7a90d1389300b71f171945a278168c895707214b⟩
def b659:PLift (Impossible (0x10000204000800050000000000000000000000,0x100117d155000000000000000000000000)):=⟨k 9 6 10 0x478789e48300409265570478554f36b306cd548b6f6a2d067f0cf0c7f336097834c90c5532316c3⟩
def b660:PLift (Impossible (0x10000004000800050000000000000000000000,0x120117d155000000000000000000000000)):=⟨k 9 6 8 0x6a6b2354d5fc1842d09b3ce4316a584d45ae48b1351c6d7261866e8e9484b31c292d70c9c6dae30c4a9200568f004f302f8b⟩
def b661:PLift (Impossible (0x50004000800050000000000000000000000,0x10001001179151000000000000000000000000)):=⟨k 9 6 12 0x86e935e9c6e1e48b1f76e38e16bd3914c06c55939e39de5bb8205d14cb891914be1f12bf0d5f0ddbe288be7ddc643⟩
def b662:PLift (Impossible (0x10004200800050000000000000000000000,0x10041001179151000000000000000000000000)):=⟨k 9 6 9 0x32a30ef44e175bfc69694ea9537ba9f129f990eb68338026ca399004933821c4016e3050273⟩
def b663:PLift (Impossible (0x1000c000800050000000000000000000000,0x10041001379151000000000000000000000000)):=⟨k 9 6 9 0xc529cf3ccd6fc0668eb51a95e087993a112073d7b50821b332532be02c7cd664e04961c086e3⟩
def b664:PLift (Impossible (0x10004000800050000000000000000000000,0x10041009379151000000000000000000000000)):=⟨k 9 6 10 0x24da66989924870fc9578fe4c247992bc9204959ab30ebada64e134036ca39d4dc22d75b49864e13405b8eb3e2c6c86664a0ed78d8707190e8b⟩
def b665:PLift (Impossible (0x1000004000800050010000000000000000000,0x10011001179151000000000000000000000000)):=⟨k 9 5 8 0x12b9c95ab05a8a44e3457134bc126ad4bc49907406c05ac315accd0b⟩
def b666:PLift (Impossible (0x5000004000800050000000000000000000000,0x10011001179151000010000000000000000000)):=⟨k 9 3 5 0x195be9486e77a⟩
def b667:PLift (Impossible (0x1000004000800050000040000000000000000,0x14011001179151000010000000000000000000)):=⟨k 9 4 9 0xabd7c0da25bc821c922585124840dab⟩
def b668:PLift (Impossible (0x1000004000800050000000000000000000000,0x14011001179151000010040000000000000000)):=⟨k 9 6 13 0x55c0c200546d53d0a8816bd357b37490ce659a2c0bcc16ba5ab4e38427a4185564c2ab9d0b81aab0cf9cad35811cd12148354ea06b5ef3⟩
def b669:PLift (Impossible (0x104000800050000000000000000000000,0x11011001179151000000000000000000000000)):=⟨k 9 6 8 0x634aa168f1e74bd40083310b7487155690744d79d70b0a7dfc7a9221b0870a6dd6bbcf1016e3⟩
def b670:PLift (Impossible (0x4000800450000000000000000000000,0x11011101179151000000000000000000000000)):=⟨k 9 6 8 0x3720089ead3b8475a0722319b38daa7a15ed23e8b25306cc4b8585caf64d922339b342e068936066d3f3c52e880b⟩
def b671:PLift (Impossible (0x4004800050000000000000000000000,0x11011101179151400000000000000000000000)):=⟨k 9 5 8 0x179552aa2c16c7b944cba81a2e910a212e26a0d0b⟩
def b672:PLift (Impossible (0x4000800050000000000000000000000,0x1101110117d151400000000000000000000000)):=⟨k 9 7 12 0xa5c025998e217ea1adaa937db955f3284e97ab0262b44e84ea02e163bda6aaf69deaf7996dca2c90f4a1e980309da6cae2c32c4bc29be7b138b0b896a582c6d5e650ef81867d2779568c279412c28c76a87a2dab⟩
def b673:PLift (Impossible (0x104000800441000000000000000000000,0x1179151010000000000000000000000)):=⟨k 9 7 11 0x12d30a9a1e2f168caed64b42b0292d73b781024b66b42dcc121056698202e4b54f12f36a64a6a14e1275036481353a4dc740b4a06d5f4e478a15c0e843c7201a84d28188d52357ea84c252394937e7ebeae7b128c894b⟩
def b674:PLift (Impossible (0x1000004000800441000000000000000000000,0x101179151010000000000000000000000)):=⟨k 9 7 11 0x112e58a0b4f9aa54609d2150f1439f8d128b68e15a34259a1c31035a7eb60a8e035a8158cd12e57ab6b9ad5347c5c8ca7245896696223f6b52d06a8062b68ea0a06eb640cf015b57b36bbed4df23573e5f06ac0b⟩
def b675:PLift (Impossible (0x10004000800441000000000000000000000,0x1000101179151010000000000000000000000)):=⟨k 9 7 11 0xf5da9bd68d4a36c973b5814e4d6f8dac0a39d2d83f8be9c96d3589d44828061cf50a726ad68bce1329a8641e898a1f168f720711a7dec9ab7e783698e547e5e0642583348f9c29ae58bdaf26db0c69f302d4b⟩
def b676:PLift (Impossible (0x4000800441000000000000000000000,0x1010101179151010000000000000000000000)):=⟨k 9 6 10 0x1161b43c74b47a25a6c9064719205a39afd5ab09b39d20609605414ba55af246a0261b43c7799a6af00cd72b464f8c8998d9adbd16682bb2e0b⟩
def b677:PLift (Impossible (0x4000804041010000000000000000000,0x1179151410000000000000000000000)):=⟨k 9 6 10 0xcb4894792118d1e48428f1a3a9ea9ecd6261c0c859c503ab5c9912d28db2d61f025aace2dab⟩
def b678:PLift (Impossible (0x4000804041000000000000000000000,0x1179151410010000000000000000000)):=⟨k 9 7 10 0x6b548e79abb22beca90cb0499756a9a38111469d2ad6ac16eb728e341ac92a5e2b839e39fa291978953c93c287a351e9659d225f0cb587c273c34b72dd703b761c22b1c924f9a4a332dab⟩
def b679:PLift (Impossible (0x104400800041000000000000000000000,0x1179155410000000000000000000000)):=⟨k 9 5 10 0x18ac14487e392337b941639f3a701364c16c614c12b40a9ab2fc5d299fd98adc8eb⟩
def b680:PLift (Impossible (0x1000004400800041010000000000000000000,0x101179155410000000000000000000000)):=⟨k 9 5 7 0x1282a5c14de4b4881a2d8f75ae79619b1853⟩
def b681:PLift (Impossible (0x1000004400800041000000000000000000000,0x101179155410010000000000000000000)):=⟨k 9 7 12 0x12640c514d72d065374832343c51e5c52e4cbc18cd0ae750c566535b5d64d6a91691599564cac1d60c1703dc9166aebb629e939f1434e969248b0af39fa057862cd31e535d65cb32a2e082b⟩
def b682:PLift (Impossible (0x10004400800041004000000000000000000,0x1000101179155410000000000000000000000)):=⟨k 9 5 8 0x1246b9f3039fb90af36830142bc67c32c96bf00b⟩
def b683:PLift (Impossible (0x10004400800041100000000000000000000,0x1000101179155410004000000000000000000)):=⟨k 9 4 6 0x62a2c10a9cb758ae9707873f4b⟩
def b684:PLift (Impossible (0x10004400800041000100000000000000000,0x1000101179155410104000000000000000000)):=⟨k 9 5 6 0x4505420299614d154b7257e0dcb070fa02b⟩
def b685:PLift (Impossible (0x10004400800041000000000000000000000,0x1000101179155410104100000000000000000)):=⟨k 9 6 11 0x628128d02e04147376b18cea14057cd19faa1018b45af26947409ba63981031a6952d34b1a7eb6be585772c53a725e7ea65eb35b960c1264e4a59674659abc14ac98df99f3⟩
def b686:PLift (Impossible (0x4400800041000000000000000000000,0x1010101179155410000000000000000000000)):=⟨k 9 7 11 0x6241ce0d52dc7c6bcbacd64468579ce29811f3eca1d469f3c40d5234c0b4bf4e852066a98a1ac58a7a56582359c5485e51b653a54f0c2714c0906ed627e9aa649ad3c6978a0cca6c56d52f873f4bb2e0b⟩
def b687:PLift (Impossible (0x4000800041000000000000000000000,0x1579155410000000000000000000000)):=⟨k 9 5 9 0x32749ba70a321675696b91a90acf2e93d4adc0b⟩
def b688:PLift (Impossible (0x1104000800440010000000000000000000,0x1179151011000000000000000000000)):=⟨k 9 6 10 0x34d83f1205ef7352b910d8c5ae51bda64b220f3e9a45cd9240325a9d8cba7262354896c9c81e211280c6b⟩
def b689:PLift (Impossible (0x1000104000800440010000000000000000000,0x1001179151011000000000000000000000)):=⟨k 9 6 10 0x2691e0963e0619ea1a324d30e183d0c9552bc41d16196252da6ad62dde4c41acc7bea6a86b25ead0b⟩
def b690:PLift (Impossible (0x1000000104000800440010000000000000000000,0x1001001179151011000000000000000000000)):=⟨k 9 6 11 0x53f5859118542b5f864c96e97953fc612b9005e20dd2bc2516092f2c991745fa71b84d09b64c6b15a83e2e546a870c1e17200c690b⟩
def b691:PLift (Impossible (0x104000800440010000000000000000000,0x1001001001179151011000000000000000000000)):=⟨k 9 6 9 0x10d0619254d813488835aa2cb6a1f8bd4911c8b5d48582daa5044a5e648691142d63309ab444bac86f5e44362d20dd6c3ab4068cec83cb9a858d743⟩
def b692:PLift (Impossible (0x104000800040010000000000000000000,0x1179151411000000000000000000000)):=⟨k 9 6 9 0x4a8f333d7a166a2caa22ebdea47e9a3d1bc24b45c11564a82132735078f325416981c30029c2bca2e46d5c2505129466c9b2553058f37cb978392d57d485a73⟩
def b693:PLift (Impossible (0x144000800440000100000000000000000,0x1179151011010000000000000000000)):=⟨k 9 6 10 0x2359819a47b80508af36a7e3508290316c26d9a5a833dcab13a5420ad2b3485059e9b2dd50391c6d5e46d32ea94b⟩
def b694:PLift (Impossible (0x10104000800440000100000000000000000,0x41179151011010000000000000000000)):=⟨k 9 6 9 0x215790f1f0d928b31ca14da9c2a0da2d2b878f21a874af45bd65972f69f84ede748cd68694b⟩
def b695:PLift (Impossible (0x104000800440000100000000000000000,0x10041179151011010000000000000000000)):=⟨k 9 6 10 0x1a9eac51acd3f5cd2d5d4b72647ac4bf4989084158e469866993a53d40cf99aa14084c0a64b34c8fe99a4009f0900c30a6a63940eae487a2f89eb853ee2340210568360695a53⟩
def b696:PLift (Impossible (0x104000800040000100000000000000000,0x1179151411010000000000000000000)):=⟨k 9 5 8 0x12a5942f2e130c305d11578b054404918f106a5ed49039f2e55cb3adab⟩
def b697:PLift (Impossible (0x104000800040100000000000000000000,0x1179151011010100000000000000000)):=⟨k 9 6 10 0x12af50c1e578f31409236afcbd3ac50f5e9f4eb349abc726f5cccd217a84a24d5e2950e40d6b90a2e4c20c2a05e547416b5c85ebb5fba540e8416e3⟩
def b698:PLift (Impossible (0x1104000800440000000000000000000000,0x1179151011110100000000000000000)):=⟨k 9 5 7 0x73a0b17a5a922486af177bae6ebffcd2941c9a2428d9406b⟩
def b699:PLift (Impossible (0x104000800440000000000000000000000,0x1001179151011110100000000000000000)):=⟨k 9 6 11 0x3d3e951a0d6ac26ae506f5ea5f8bc6a857eebc7270bd7b91e5030a50ae4e17ad19f33854ac83c42354164e3d0929d4f5080e3c5143c5a1231acc6bd6942a95072634a16b⟩
def b700:PLift (Impossible (0x104000800040000000000000000000000,0x1179151411110100000000000000000)):=⟨k 9 5 8 0x12a84954e62a543cd3f693346a092bdcc7332b5c10d48dab⟩
def b701:PLift (Impossible (0x1004000800440100000000000000000000,0x101179151011000000000000000000000)):=⟨k 9 7 10 0x5dbe26982e69375f8514351b1dd76a56fc85aaba626d9de703e5bbe48b49ab553d0f1ed70945ae78d1569a3034493aaf9be349b5358edc224cd77585788dea5543b639241be6b5cb57e00b⟩
def b702:PLift (Impossible (0x1004000800040100000000000000000000,0x101179151411000000000000000000000)):=⟨k 9 6 11 0x18b57ae6a9464902db3a704813b3a52a73c29d50456b91a017232beed5d05ee514b902d2bb583f108d00fce94af72c29a5b5663656d629ab7672af48a81ab91b33⟩
def b703:PLift (Impossible (0x100004000800440100000000000000000000,0x1101179151011000000000000000000000)):=⟨k 9 6 10 0x1cae53414bc8e5ab00f4835ca9f79626a35ce81c8530ad2699e070ab5e6a947975a2a978e86c91bda9169578c0b⟩
def b704:PLift (Impossible (0x100004000800040100000000000000000000,0x1101179151411000000000000000000000)):=⟨k 9 6 9 0x15aa316a9cb4b64c802c16d0bad3c0a457364e9eab4f90b4c56153f47b91e779a22ae95048dab⟩
def b705:PLift (Impossible (0x4000804040100000000000000000000,0x101101179151011000000000000000000000)):=⟨k 9 4 5 0x3252be9ec35d998df3ea6801723⟩
def b706:PLift (Impossible (0x4400800040100000000000000000000,0x101101179155011000000000000000000000)):=⟨k 9 5 8 0x3552a46a548b4db4dd28a723646978ea6da6a9b2302f178fe552c7214c6b⟩
def b707:PLift (Impossible (0x4000800040100000000000000000000,0x101101579155011000000000000000000000)):=⟨k 9 6 10 0x3c854df55bcf2d2ccf8c0bd2d4d0b5eaa1476df31db35c735cd05ced7090ad72c5e13b5d08e63b76a6faa64ad3fe635ae6a8268dea58168d1fc4536386329a14d4b66d0fc6e3⟩
def b708:PLift (Impossible (0x1004000804040010000000000000000000,0x101179151011100000000000000000000)):=⟨k 9 6 12 0x6b6509424b4e54e4f9ba2bd352332580834880c1af520dfd2c444dab11d25899406a930ad38d6f5b96ae474a01015fa11bea646a3⟩
def b709:PLift (Impossible (0x1001004400800040010000000000000000000,0x101179155011100000000000000000000)):=⟨k 9 5 10 0x4242a0f450c0620a5169321a44923278a04e956bd255f0ed50ea26b⟩
def b710:PLift (Impossible (0x11004400800040010000000000000000000,0x1000101179155011100000000000000000000)):=⟨k 9 5 8 0x1360cfda453eeeceb6a4d327c009a59ed9bd2b452864e134e3⟩
def b711:PLift (Impossible (0x1004400800040010000000000000000000,0x1010101179155011100000000000000000000)):=⟨k 9 7 11 0x86c29592c10478ba5cc8eb35b8e46db12b536592f2ad9e509946e46a33a6a57136fb08e92c56b55bf029c2d66bce67cea692804a6347b507b168a805a853227d95bca8299cf4bb8e90749b38fb36c1a697e99211833⟩
def b712:PLift (Impossible (0x1004004800040010000000000000000000,0x101579155011100000000000000000000)):=⟨k 9 6 9 0x4ac9f88d66972ea24fb48d7558a54b3cb83e6cd766967970a3f180d46e2ddd2ed3c34f1aeeb⟩
def b713:PLift (Impossible (0x1004000800040010000000000000000000,0x10157d155011100000000000000000000)):=⟨k 9 7 11 0x7357e910697a47801455f2aa596d06483ca8e6b92f96d5ea48a956c9ac6b9ce9cabac585225cb946c83b23450a15ae73399b34ea60cd16a2dfa4d3a9e97758ad4a6494622679b63b34bc514dc6e4799765b147e3⟩
def b714:PLift (Impossible (0x1004000800440000100000000000000000,0x101179151011110000000000000000000)):=⟨k 9 6 11 0xc572f7186853dc6a6213cc6ed653529e9b815a534498ddac2aa9a2f70286fa1e8d1ec944587344d4a39286a3⟩
def b715:PLift (Impossible (0x1004000800440040000000000000000000,0x101179151011110100000000000000000)):=⟨k 9 6 9 0x5aa5e35b944f0a610379e2ef113ccd18095a246b694d162c57ac68d98a402e5cb8d0f38143⟩
def b716:PLift (Impossible (0x1004000800440000000000000000000000,0x101179151011150100000000000000000)):=⟨k 9 6 10 0x2cde14bb42414a0c6eb41112dd649a962ac40ada75fefcbbcc83aa3fa77b544936af18adaaaf95d7878b588dde92c4036b32e6b⟩
def b717:PLift (Impossible (0x1004000800040000000000000000000000,0x101179151411110000000000000000000)):=⟨k 9 6 14 0x6275a7d2b01c9541d405319a004b1ca9d84d665e6509ba8522b751a69f2b6981c8eabe5a22423070a25615825afa56bc684e84d99e673355f64a3fcc91a467c55ad56d5a73⟩
def b718:PLift (Impossible (0x4000804040000000000000000000000,0x1101179151011100000000000000000000)):=⟨k 9 6 12 0x52d0259752f1b7074a64e9680e1dadac852735ea44f8e972106c9e381268c8272a05ac52352c7214c16c9e8b⟩
def b719:PLift (Impossible (0xc000800040000000000000000000000,0x1101179155011100000000000000000000)):=⟨k 9 5 9 0x5a44e8c85e98a8829b4e79690a48c3309da5f304857b064c5708976b9ace6b979f86e3⟩
def b720:PLift (Impossible (0x4400800040000000000000000000000,0x1109179155011100000000000000000000)):=⟨k 9 6 10 0x7a4afb5327095f0c91c6d13a31d214b2191d283da62915a871a71ca56f00234a7aa65f542b00149e7c5ea758b48c45ce94f56c4f35cd97b1556ac5c8e8b⟩
def b721:PLift (Impossible (0x4000800040000000000000000000000,0x1109579155011100000000000000000000)):=⟨k 9 5 8 0x212390afb90a00fc749321311728638f568b14f17558e752f5228b1cd0f8a6b⟩
def b722:PLift (Impossible (0x108800c00040000000000000000000000,0x5179151000000000000000000000000)):=⟨k 9 6 9 0x10d77f6430cc1d3253446298e5c0d8cc335085ccde502c16da7dce67e072f182b9fcb5d920cbfad8b⟩
def b723:PLift (Impossible (0x108004c00040000000000000000000000,0x5979151000000000000000000000000)):=⟨k 9 5 10 0x65494ba589e2972644b85f9c6b940b070a0b71fa488162ceb1ce175e5cf58262d0b⟩
def b724:PLift (Impossible (0x108000c00040000000000000000000000,0x597d151000000000000000000000000)):=⟨k 9 7 11 0x2132c25249d1314a41192a240fb2f05cfd9f9c1158c623278485bcd83c16b106d252e2333182da1f2f5e0cb4d86dc6fd7986282fc6eb65e1c849484be30b02dc64925f66492e740eb⟩
def b725:PLift (Impossible (0x300800c00040000000000000000000000,0xd179151000000000000000000000000)):=⟨k 9 6 10 0x1ab77b67ce0cff3f5c3d40580dc3ee80916562f89c7309a1c410b64bab6a78b750b538cd96537eb05a05e0db2144c13e17c70f20ac2ca6dd60de986d8c80f522105d317d523⟩
def b726:PLift (Impossible (0x8100800c00040000000000000000000000,0x20d179151000000000000000000000000)):=⟨k 9 5 8 0xa4e52934cd040d051e70cdd3670196d30e5e249fa32ec6ad93960e0d8b⟩
def b727:PLift (Impossible (0x100800c00040000000000000000000000,0x820d179151000000000000000000000000)):=⟨k 9 7 13 0x99a0c0fa649e067bd3060586a6f352bad52d40d5de9e331ccd5ae5b0d7c95d750172374f24ce64c781c1ce0d5a1cff23cc4bb4e03a72ed3695e60b478a3070ce06cac97c4078352380cb202fa5e72bf7e0f56ad48d0743⟩
def b728:PLift (Impossible (0x100400c08040000000000000000000000,0xd979151000000000000000000000000)):=⟨k 9 6 9 0x6e7b20cd38e74b603f37dad4c96d13d329a87901c0252933500cfd204501ca5a1bed82d1620e517e3⟩
def b729:PLift (Impossible (0x8100400c00040000000000000000000000,0xd979159000000000000000000000000)):=⟨k 9 5 9 0x1c0c521730c7211fe466a8f182f0160714133eb1cd9763⟩
def b730:PLift (Impossible (0x100400c00040000000000000000000000,0x800d979159000000000000000000000000)):=⟨k 9 7 11 0x113e3e8180a0a27a8d16735e96b9c0891603149c8c869972e054d0978023a5c2728ace6937418384d6283c60bf5d8eb20449faec9868338ce1e6b4b86969738acd47939f4e0c993424e53030082c60b489678324743⟩
def b731:PLift (Impossible (0x102000c08040000000000000000000000,0xdd79151000000000000000000000000)):=⟨k 9 6 10 0x3678227cb34811bb88ba700ccd3b7bf0d342b9d802fd6394fad82a616b7e5640ec3b2db26749a83a10a99a18970d668604d9365bcd7e217e3⟩
def b732:PLift (Impossible (0x302000c00050000000000000000000000,0xdd79159000000000000000000000000)):=⟨k 9 5 7 0x97e365d84dc4bc12362a52ec8a62fd64f7651efcb0b⟩
def b733:PLift (Impossible (0x302000c00040200000000000000000000,0xdd79159010000000000000000000000)):=⟨k 9 4 6 0x9cd13ef6cd85259723549e3c2⟩
def b734:PLift (Impossible (0x302000c00040000000000000000000000,0xdd79159010200000000000000000000)):=⟨k 9 7 11 0xc6102db20cc13f5fe7d6c714736eb4b154499c57138e66b769cf76292c4e5045784d4d135c74d8f08d7081994db2dd618ac99f5c8d1ca2081a800573c7cebb6cbb1926c81985bf3⟩
def b735:PLift (Impossible (0x102000c00040000000000000000000000,0x20dd79159000000000000000000000000)):=⟨k 9 6 9 0x4493079cab43c2488d49fe40ffac5078ec7ebf565158ae15903006891f9e371826c290168aa93084604c17ef7e3d099b2d812f6681e1b78e2485bc77e7e375a6041b1e9b8e0b⟩
def b736:PLift (Impossible (0x300080c00040000000000000000000000,0xfd79151000000000000000000000000)):=⟨k 9 6 10 0x1ad9a3640ac9f9f80a35a6b5f986da1f58560e72936eb02e093669839ad26f9f938b5f9e3a19f3102c499f5a13fcbf00763f9b4342a0b8e24d06765390af1e2d62f202f0b⟩
def b737:PLift (Impossible (0x8100080c00040000000000000000000000,0x20fd79151000000000000000000000000)):=⟨k 9 5 7 0x5621ef3912f8a27facd6c588f1f59acc9c7cb64ffca17faec9846d620da24c5680fc763⟩
def b738:PLift (Impossible (0x100080c00040000000000000000000000,0x820fd79151000000000000000000000000)):=⟨k 9 7 11 0x11b70091887bc51cdfa4ca3d5f8ec6990672bd3360e40feadc689e57a014d60ab962e19a24c8cb970284988d334b692e18ba4b8a664b639acc62aa4357182d3093670e6c04bada4cf653126932c603ace1c7bb886743⟩
def b739:PLift (Impossible (0x100000c00040000000000000000000000,0xfdf9151000000000000000000000000)):=⟨k 9 5 8 0x993bcce291e45264eba1ead170bd4e782d869771ee4b7ab0562d0b⟩
def b740:PLift (Impossible (0x4001000000c00050000000000000000000000,0x105179151000000000000000000000000)):=⟨k 9 6 9 0x1b6eaa1464c656b7d6dc3dcfca2582e1216dcd9515fbe1217947ce0693581ae16ddf3220f98b3⟩
def b741:PLift (Impossible (0x100001000000c00050000000000000000000000,0x4000105179151000000000000000000000000)):=⟨k 9 6 9 0x1caf93e62755c5b85e508f1a92eda1b85b9c97009088462cf322395f814edc4690275f8dab⟩
def b742:PLift (Impossible (0x101000000c00050000000000000000000000,0x104000105179151000000000000000000000000)):=⟨k 9 6 11 0x416db36e6139e336c3e46d11933fc896d368885d0dcac36ca5bbd5344873abccb72eb44d37301c11ca6d9e32be2d33941c026644b44db344f8dab⟩
def b743:PLift (Impossible (0x1000000c00050000000000000000000000,0x104100105179151000000000000000000000000)):=⟨k 9 6 11 0x3408c92419b008743686f53c2ed32411a15d2de3e0294d30b6e66905e2d49a8c92434822cd169940da8868b5c5a617ca69e2da82bf1a248e1585c7928910859a25abe5819f3⟩
def b744:PLift (Impossible (0x1000400c00040001000000000000000000,0x105179151010000000000000000000000)):=⟨k 9 6 10 0x41d474b94c923209cf0bba78ae6e6b041e6965c4c8b75043faf32752080d37db25f082bd264c4fc52678a640e623⟩
def b745:PLift (Impossible (0x1002000c00040001000000000000000000,0x105579151010000000000000000000000)):=⟨k 9 5 7 0x2354a1a84e81a64677460d3049d3e6464286b8cd9a4d127268ba97e16823⟩
def b746:PLift (Impossible (0x1000080c00040001000000000000000000,0x107579151010000000000000000000000)):=⟨k 9 6 12 0xaa35d71a2e71e3f04921399256be9d1448438afac726cd5469ca6a7ec42411c2804c8d3fa8ca971ccd7846cc733788d0b⟩
def b747:PLift (Impossible (0x1000000c00040001000000000000000000,0x1075f9151010000000000000000000000)):=⟨k 9 7 10 0xb9ba5eea0b69861e3ef24b9f5ca62108d16bba2b84201ca50f22f9554cb62d39a971372a87df0ac43c51291200d399a514e38c8170d9a8dbaf077a114d33f8218d3451485fe394e9d69a908f8b⟩
def b748:PLift (Impossible (0x1001000000c00040010000000000000000000,0x105179151010001000000000000000000)):=⟨k 9 6 10 0x31385ecb29001ac4dd70765ba1671344f2e6506dcab66e913c581ca54662315527013c99b90e634dab⟩
def b749:PLift (Impossible (0x1000000c00040010010000000000000000,0x1000105179151010001000000000000000000)):=⟨k 9 6 11 0x3129cabd4b1335d9664bb139791a744d95c3ed7143bcd04e7e3c48cd4e775aed9bd33a2c7b583802e225cd369a24225a4808c598a8d7b6133d9a04dab⟩
def b750:PLift (Impossible (0x1000000c00040010000100000000000000,0x1000105179151010001010000000000000000)):=⟨k 9 6 10 0x173a74220205b9a74f37a66ab99ba2ebe2cd3578081a2a278e64119d4d2cd21b2b910b52f96bb080cd11b290d2e2288c4b166130eed6de67db5d9a289e5cc868b04644dab⟩
def b751:PLift (Impossible (0x1000000c00040010000000000000000000,0x1000105179151010001010100000000000000)):=⟨k 9 6 9 0x1a37cff4d94e6b3566d8d16e8c11b5775cae710a5aa2059b578d97479d49b29cd97ce2cd170b232c6a30465c6afa9913⟩
def b752:PLift (Impossible (0x1001000000c00140000000000000000000000,0x105179151010011000000000000000000)):=⟨k 9 4 5 0x14e8048b38cad11a263503⟩
def b753:PLift (Impossible (0x1000000c00140000010000000000000000,0x1000105179151010011000000000000000000)):=⟨k 9 7 13 0x349ed8bf46a7a2e17c66f1db17f0aad6863550144c174325ebf1f168d1726e8425038ccd61794e1f8625ebf1ba80a262cc1780ab138f8bd6983807345eda3cd4609b489c4983e02cdd78096c9424922fdae04cdab⟩
def b754:PLift (Impossible (0x11000000c00140000000000000000000000,0x1000105179151010011010000000000000000)):=⟨k 9 5 7 0x1cdd398db1b248b6235a949d9824e6f165cc4682da02ccf6e30699c4cc13c9b5643⟩
def b755:PLift (Impossible (0x100001000000c00140000000000000000000000,0x1010105179151010011010000000000000000)):=⟨k 9 4 7 0x11ba05459a1719a7dc86cba1d843c604⟩
def b756:PLift (Impossible (0x1000000c00140000000000000000000000,0x101010105179151010011010000000000000000)):=⟨k 9 7 12 0x1cb5d849a0d571919c2d1066a10d64399abc7e2928d8ad1a24a3f4421e13552e0975e02746f5c7aad5eb481a28cdd0436af142e2704916a26f086a5e31445fe60831a5cc66b578e034a459a9f8e8843bcf140422621328db93⟩
def b757:PLift (Impossible (0x11000000c00040000000000000000000000,0x105179151110011000000000000000000)):=⟨k 9 4 7 0xd5ca2da24e3d4933e5dab1a66c⟩
def b758:PLift (Impossible (0x1001000000c00040000000000000000000000,0x10105179151110011000000000000000000)):=⟨k 9 5 7 0x58d1a4ee34748d2062c19bcc13ca4fbc5349398d1ab⟩
def b759:PLift (Impossible (0x100001000000c00040000000000000000000000,0x1010105179151110011000000000000000000)):=⟨k 9 5 8 0x10a340a49d1c64498b341b84f4e831d106a15ce3414d0c5223f1f16b3469e0694b⟩
def b760:PLift (Impossible (0x1000000c00040000010000000000000000,0x101010105179151110011000000000000000000)):=⟨k 9 6 9 0xca6ca1a604f6cdd70bb9026a3308e431b5273a51619e880a1c1635634cc6a2600b1a94869d2b514d120b31182bb7448b0ab76c4e7e3⟩
def b761:PLift (Impossible (0x1000000c00040000000000000000000000,0x101010105179151110011010000000000000000)):=⟨k 9 6 11 0x73446a917e31b005824d69e324db3bc99e14d4f3a73bca771034a250d28de359a34360d6b346688c68d5acd6ad08952f0998da529ad5a92654a8988e330724f1634e32a49cdc99f3⟩
def b762:PLift (Impossible (0x100000400c00050000000000000000000000,0x1105179151000000000000000000000000)):=⟨k 9 6 8 0x11516ad31f1badd7831a25680722919d6890a638261980b2e2d178bd76944d780ca8b⟩
def b763:PLift (Impossible (0x100000200c00050000000000000000000000,0x1105579151000000000000000000000000)):=⟨k 9 6 12 0x751243d1924e6528e54999912f521ca64310a0004a6db63be11128375c226663750278f3c899588ec6d51bbdd75024ea4b5021eb⟩
def b764:PLift (Impossible (0x100000000c00050000000000000000000000,0x1105779151000000000000000000000000)):=⟨k 9 6 8 0x1b985dbc9215fe44b6ca0abc2b0685c2c33fcbae0f08487294ca1192c2917479eb85aca120ca44f9e63119d703⟩
def b765:PLift (Impossible (0x1000000000c00050000000000000000000000,0x101105179151000000000000000000000000)):=⟨k 9 6 10 0x21573804687bd0289d38879d1560b85eba31380dea62238d10d0579ca0321a28d6234e6a5aab0d2085da900706111d4b553ac46f5035502e6fb93e6434829f449cec9ab⟩
def b766:PLift (Impossible (0x10000000000c00050000000000000000000000,0x1101105179151000000000000000000000000)):=⟨k 9 7 16 0x458622c54ad21a9700669d3ad978e7911f082b8b45a2e1bee4cf6441b95e293395adc060b342cd30345a89a6609127810a07e40f85a352c47aa2083291e19f1eca6c42d954b5196de5001423d516701eb⟩
def b767:PLift (Impossible (0xc00051000000000000000000000,0x11101105179151000000000000000000000000)):=⟨k 9 4 8 0x7ceab549683506ed324a53e3d0948466c⟩
def b768:PLift (Impossible (0xc00050000000000000000000000,0x11101105179151001000000000000000000000)):=⟨k 9 7 10 0x59ba7bb041ad4e233b5161b7d54627341bbb51988e3982d6a31be4cc6f565382276a2c6a92f5488a9f285a73872ac6e5296f942c47e331ae2d6cbd5b222619b542d39a64af007569e3c5800a90b11a53⟩
def b769:PLift (Impossible (0x10008000c00045000000000000000000000,0x1105179151010000000000000000000000)):=⟨k 9 5 7 0x1a4cf5409aa8660b847374795aa6ab0f45aa7098b⟩
def b770:PLift (Impossible (0x10008000c00041100000000000000000000,0x1105179151014000000000000000000000)):=⟨k 9 4 5 0x6a7afa00b84d5f2f5e55818e3⟩
def b771:PLift (Impossible (0x10008000c00041000000000000000000000,0x1105179151014100000000000000000000)):=⟨k 9 7 13 0x143469ab57a8d99f78ca2f730208df2e358d99cc13c014098f114efe988d5a7b55c92e1488e4a2e2629a7237aa85b3074f97b130feb64e518d4238eaacd0e4b01be4a3c97512b960cac8982be5cb6a8c80e2c47e3⟩
def b772:PLift (Impossible (0x10000400c00041000000000000000000000,0x110d179151010000000000000000000000)):=⟨k 9 6 15 0xdcf100da195756b7cd03e69946eb5473145dc0e32739e6419e2394792d87d66b47d0b2e161619a6688c30c69a678f9023⟩
def b773:PLift (Impossible (0x10000200c00041000000000000000000000,0x110d579151010000000000000000000000)):=⟨k 9 6 11 0x6a446487364af7123509347c1d56534487c4c8d3fa064b409187c91a1842e84d70b44be086fc9c3c6449ba747435a70a131f0ad74403⟩
def b774:PLift (Impossible (0x10000000c00041000000000000000000000,0x110d779151010000000000000000000000)):=⟨k 9 6 11 0x6e766e1e4ac97383eb0511d0f1365f4210b4cd1f57472648ea890bc6635a12516c962ba39147a100d32e58273810baacab⟩
def b775:PLift (Impossible (0x10008000c00040100000000000000000000,0x1105179151011000000000000000000000)):=⟨k 9 5 7 0x1436a91b917593a5b88e68a7484235c635daa297334e97ca54e3f19a446e8feb⟩
def b776:PLift (Impossible (0x10000000c00040100000000000000000000,0x110d179151011000000000000000000000)):=⟨k 9 7 10 0x45c147d04215be75a19c7344840386cea49ce0eab2af5363055fe10f51b99f1d0c59ea96494ab648734cb9c07e30491629b4700f5a5a2a4f3b8d69ce62b4876d7148e3aaf8b21bc9a3e9721ab⟩
def b777:PLift (Impossible (0x10008000c00040000000000000000000000,0x1105179151011100000000000000000000)):=⟨k 9 6 12 0x11324885f6bb243176912699526240972ca6c560cabeca1745ad4d6b930cbb3243260e46c97252ad086732457a3052bd0b⟩
def b778:PLift (Impossible (0x10000400c00040000000000000000000000,0x110d179151011100000000000000000000)):=⟨k 9 4 6 0x2d30c00611a2ed62ac56de13527e9743⟩
def b779:PLift (Impossible (0x10000000c00040000000000000000000000,0x110d579151011100000000000000000000)):=⟨k 9 7 10 0x8a87e382cf15471cf1fc99383aa00858b305a5b2431ad0550f55a8d0db27c8d003a2e731794d52fc3abff20342cab074621cd16c4d699c1a05261eb5a6a3498eb5c8ac4baf013a421ebaaed50b400f8b⟩
def b780:PLift (Impossible (0x100000400c00040100000000000000000000,0x11105179151010000000000000000000000)):=⟨k 9 6 11 0x2b3c2c4ad22733b48f7b4f072d1e97937cf2248c16fd10e969720800a8788d8cd747228b94d2d5a754038b⟩
def b781:PLift (Impossible (0x100000000c00040100000000000000000000,0x11105579151010000000000000000000000)):=⟨k 9 6 13 0x16ddfa33a1e8b65c18d0f2ae156bb640789d3e2aabe2eb360ef1e481aa60705367badb6db6faf23182f9c3bbad7be15e6632ae93a7f968050ad6bdd71743⟩
def b782:PLift (Impossible (0x100000400c00041000000000000000000000,0x11105179151010100000000000000000000)):=⟨k 9 6 10 0x3b394f931c2b579a65013d629957cf09a0d4607008e4d53811935c3804d2d948ab263a2a123⟩
def b783:PLift (Impossible (0x100000000c00041000000000000000000000,0x11105579151010100000000000000000000)):=⟨k 9 6 10 0x2481d69450a010b34891055e2ab4e15e18e870c1c9d3e749c9434c48e87035cad353992260c47992250f8b⟩
def b784:PLift (Impossible (0x1100000000c00040000000000000000000000,0x11105179151011100000000000000000000)):=⟨k 9 4 6 0x1b9c4caaf5a50ff2b5e8f03⟩
def b785:PLift (Impossible (0x100200000c00040000000000000000000000,0x1011105179151011100000000000000000000)):=⟨k 9 4 7 0xb94a5015b945c338d673a533b93⟩
def b786:PLift (Impossible (0x100000000c00040000000000000000000000,0x1011305179151011100000000000000000000)):=⟨k 9 6 10 0x29696d45b5c188d162a69870c75b27801a30f5f16198642802ae8bb1b71845f31267e569a27c6195e3d18e69f68907098d5e97f92be09a78822743⟩
def b787:PLift (Impossible (0x1000000000c00140000000000000000000000,0x111105179151010000000000000000000000)):=⟨k 9 7 10 0x3495405545424ee03327a4ab52d14c8d3a0c8069de5247421002068a1e20ab31a30716624ce55bd689b08557ad3102064d60993df8095213169c0fd62b81955e0ad32ac103a773db19c66f4fc81a9743⟩
def b788:PLift (Impossible (0x1000000400c00040000000000000000000000,0x111105179151110000000000000000000000)):=⟨k 9 5 8 0x6a773248c1a779468b4e7b962e58a7cb4f804ef28cf721cc5823⟩
def b789:PLift (Impossible (0x1000000000c00040000000000000000000000,0x111105579151110000000000000000000000)):=⟨k 9 7 11 0xb5808b175716dade9448c40cc86c975699226a59a4a6d100f0a92ab5a15789abcea071b608bdd6680c6889d569843481a962351a2dc06f940f16fb96d0618f3245c19258d27359aa7d9743⟩
def b790:PLift (Impossible (0x100000400000c00040000000000000000000000,0x1111105179151010000000000000000000000)):=⟨k 9 5 9 0xcb57cd3e406356b4598fc81d0864d392e9156214b152495743⟩
def b791:PLift (Impossible (0x100000000000c00040000000000000000000000,0x1111505179151010000000000000000000000)):=⟨k 9 7 10 0x2d78ad3a7b7a8688b09e529689102e8d4f2abcf166301ba46a038b39a6701a705339560ed6013f288b7013311a96d58291e2816c62dc178b0c89d4b11aa9c104d140d5f034dca127636af522b99c1a1c48d5864c69933c4ac60f195743⟩
def b792:PLift (Impossible (0xc00040000000000000000000000,0x101111105179151010000000000000000000000)):=⟨k 9 7 12 0x3adb245e3e180e9ec4328b94ae688c68e08a5b574ad4a48b698e50253957cd1419a9f84d068314f23aaa9f84dc988ef28434d83260043d62a844054432df3c26aa8420198a906bd485569d9743⟩
def b793:PLift (Impossible (0x10200004800050000000000000000000000,0x5179551000000000000000000000000)):=⟨k 9 7 12 0x133506eaf8c06e5e4c02d6b5639eaeaf8c068176bc4b5e73dadd458541352921d72b81e334428b54a54b44ded63985129a31dc2923b9a945acac470900645a052ae330cfd459a0e12b50972c0558b08b⟩
def b794:PLift (Impossible (0x10000204800050000000000000000000000,0x205179551000000000000000000000000)):=⟨k 9 5 10 0xebc078ca3c009583ca238489df9c566a026b460358b891f3ce34098e604e32a⟩
def b795:PLift (Impossible (0x10000004800050000000000000000000000,0x205379551000000000000000000000000)):=⟨k 9 6 12 0x65a55ea0704c33074b3265cc45703048822f94ca2a13222c18115614c76856d0125f88138c17802e33d2d180dd639dab1622b8161170802ae8b⟩
def b796:PLift (Impossible (0x100004800050010000000000000000000,0x10005179551000000000000000000000000)):=⟨k 9 5 7 0x1aa0ad7a22ce8b01ae7e2d55c296f94679973a90b⟩
def b797:PLift (Impossible (0x1000000100004800050000000000000000000000,0x10005179551000010000000000000000000)):=⟨k 9 5 9 0xc6b283773c0c2bbed1e131c35eaae059d16ca5c6583b8f8b0516fd359759f940d0b⟩
def b798:PLift (Impossible (0x100004800050000000100000000000000,0x1000010005179551000010000000000000000000)):=⟨k 9 5 8 0x69ebcab7979d68d31ccd380116ed4c311a2cdbf084b11a1582789490a0643⟩
def b799:PLift (Impossible (0x100004800050000000000000000000000,0x1000010005179551000010000100000000000000)):=⟨k 9 6 14 0xa71486698e61b428159913f0051776accf56438e0d18da4882e4f10ad36b3abc71c3490eeb7fcc0688de512f00536dd28190db6b87669031b683086b58e46be52382d42e39ef3⟩
def b800:PLift (Impossible (0x10100000004800050000000000000000000000,0x10105179551000000000000000000000000)):=⟨k 9 4 6 0x22512033da279168902d1c0e2⟩
def b801:PLift (Impossible (0x10040000004800050000000000000000000000,0x110105179551000000000000000000000000)):=⟨k 9 6 9 0xc1a0b5868016e84a7734886cc142b828b322cf6b0106c81a2b2c0c07168a27a6428c3c0cb03d5206cd4b⟩
def b802:PLift (Impossible (0x10000000004800050000000000000000000000,0x150105179551000000000000000000000000)):=⟨k 9 6 10 0x53513f2898e219e289600a729ca81d8dca84a5383f1769d3916774745537ce0025e6c110a40f543909da66cd4b⟩
def b803:PLift (Impossible (0x1000000404800050000000000000000000000,0x10010105179551000000000000000000000000)):=⟨k 9 6 8 0x217f21c83b0d3188f15005701a30ba33213d0689e06aa8352d52eb74421b800ad86e0e8b⟩
def b804:PLift (Impossible (0x1000000004800050000000000000000000000,0x10010105579551000000000000000000000000)):=⟨k 9 7 12 0x220b4c70dc1428ab355bc1698001c11c6dcae83689c6d3668352929366236cb90c7d485c0e14b8c50ae9aaebc3608c4f6513d0689b26180e1aaee436f1356fccf910c46e936ee936ee4cc703554618ead4b⟩
def b805:PLift (Impossible (0x204800050000000000000000000000,0x11010105179551000000000000000000000000)):=⟨k 9 4 6 0x7c8704f07a542cd203⟩
def b806:PLift (Impossible (0x8004800050000000000000000000000,0x11010105379551000000000000000000000000)):=⟨k 9 7 10 0x8486707ea63706835cb5e0e8c17380d868fab8c87ae8dd40e45d48589609e513f4609c2e1ca05b8d1367886eb135c944d0b81821473a10901f55a6a042e07eba384e0ca1205c6459b3⟩
def b807:PLift (Impossible (0x4800050000000000000000000000,0x1101010d379551000000000000000000000000)):=⟨k 9 6 13 0x21c087b291365005099737cba83b68b92980b6d377b4f9d554cac3347a9894d8698f29ded3e0151301be575a527d32b203a9ac088c66cd0b81a34a0268c7aac7a2dab⟩
def b808:PLift (Impossible (0x108004800040010000000000000000000,0x5179551010000000000000000000000)):=⟨k 9 6 10 0x14b5043d5a13100dd67906d5be79a00da231a0da0a01184e79d5c0f55d21cea12d78808b⟩
def b809:PLift (Impossible (0x140004800040010000000000000000000,0xd179551010000000000000000000000)):=⟨k 9 5 7 0x29284e7c24c42aac0680df20264cb281bada4ca57823518d0b3⟩
def b810:PLift (Impossible (0x1100004800040010000000000000000000,0x4d179551010000000000000000000000)):=⟨k 9 6 10 0x5269227d3344b16ca3c126010a3689ce90baf867c489d0a9909593dcb0008ccb2640027eaa0c79a65008dab⟩
def b811:PLift (Impossible (0x300004800040010000000000000000000,0x104d179551010000000000000000000000)):=⟨k 9 5 9 0xcb940dfc9d2e5cb93ce12244ccaeae57a9fbb8e2e180b528c140b3⟩
def b812:PLift (Impossible (0x100004800040010000000000000000000,0x124d179551010000000000000000000000)):=⟨k 9 7 9 0xf4b5e88910e0b9482072a8993a4a0e1985395710962e2abce150036af544f120016745f64485847a51658ff2944088528f17084b11be582003c21c00bcceb3caabf301be57cd8689c168041fd3fca93cfeaf1b8f8b⟩
def b813:PLift (Impossible (0x100404800041000000000000000000000,0x5179551010010000000000000000000)):=⟨k 9 5 9 0x5ed1239eb204c1618e77485867c508df2f07abc7c0e66f84a25bd404fc82b⟩
def b814:PLift (Impossible (0x100004800441000000000000000000000,0x5579551010010000000000000000000)):=⟨k 9 5 8 0xcd211af44f5e02d41c330485e25c5ce448894b04f1ebc9024ecef228c9cbe929703⟩
def b815:PLift (Impossible (0x100004800041000000000000000000000,0x5579551410010000000000000000000)):=⟨k 9 6 8 0x528500d2250c96e77a5a18d608b046857d59a61957a254f22c15c9c485442cf322350babbc89e35c0fcb⟩
def b816:PLift (Impossible (0x10100004800040001000000000000000000,0x5179551011010000000000000000000)):=⟨k 9 5 9 0xa56a73ea448fc6a39d06b9d2bf1e65a9c2d7bb749284473⟩
def b817:PLift (Impossible (0x100004800040001000000000000000000,0x10005179551011010000000000000000000)):=⟨k 9 6 10 0xc91c8881ba4b9b93cf11aa4818764f9e7b9ae4d25ae06e3a4910083c29c5991224ad01341ccd65e2e07492e30dab⟩
def b818:PLift (Impossible (0x100004800440000100000000000000000,0x5179551011011000000000000000000)):=⟨k 9 7 13 0xf1ab414839e5a81582d7c88ea82f5975b6db4be5c12530ce1f2400b415cab44ae105b7316f53bcf9604e1617a9b70a680e3e890bcbea51de70f14a577983eb74aea6bb4cf6cdbe7b952027e59f3⟩
def b819:PLift (Impossible (0x100004800040000100000000000000000,0x5179551411011000000000000000000)):=⟨k 9 6 11 0x255c90f3a05a3469161561aea3e61b68669d6fd4a3d2db3c015264b52bd235723adab5cb9327894949e92a669a485a264d422723afcb⟩
def b820:PLift (Impossible (0x100004800040000000000000000000000,0x5179551011011100000000000000000)):=⟨k 9 6 11 0x324f3fcb4db431bbde4759a1dcdf2518d7991abdb4451867cb6a8e7aa94c16b562c9f946186f74a38e0b⟩
def b821:PLift (Impossible (0x10000404800040010000000000000000000,0x105179551010000000000000000000000)):=⟨k 9 7 11 0x296ba4c995d40b42a36e16c3865a506500f8bd561b0ce1018534505b0cf552918e93bd06d301d1771dcbfa92844922c9568b08cd157980524446193e004d2ed52ba264c0895a397b8e0b⟩
def b822:PLift (Impossible (0x10000004804040010000000000000000000,0x105579551010000000000000000000000)):=⟨k 9 6 13 0x1e40965d4b99006fd20f87270674198014cf3d42c052ae8b9ca0d3c2a44af02160ba0d2750cd1b8670f0c424ae0b⟩
def b823:PLift (Impossible (0x10000004800040010000000000000000000,0x105579555010000000000000000000000)):=⟨k 9 7 12 0x14a440e893fa8afe282c66d0c968975e68c59ca1e2ccd3037e7b986f09570249dad1fc5402879d085a28b388a90a0bf180d145939c02b810655c6d410cd9501f7a001920059ce70202ae1866858282a1657d082d52142ca2eab⟩
def b824:PLift (Impossible (0x10000004800140400000000000000000000,0x105179551010010000000000000000000)):=⟨k 9 5 8 0x34d5e02180a87c5581662bc58e56b9a6abb542f1c0d1e3e89ab⟩
def b825:PLift (Impossible (0x10000404800140000000000000000000000,0x105179551010410000000000000000000)):=⟨k 9 5 8 0x58f0c01c7a3459251b82dacd6898f802990f0c9e970588⟩
def b826:PLift (Impossible (0x10000004800140000000400000000000000,0x105579551010410000000000000000000)):=⟨k 9 5 7 0x6b6d576e9783b5e211a2ce0456190a40e232dd6285855f993c0eab⟩
def b827:PLift (Impossible (0x10000004800140000000000000000000000,0x105579551010410000400000000000000)):=⟨k 9 7 12 0x14c8d355e847c33146c555665b942d1c3315c147a271a858b3c7006d925a78662161481daad7328ae2e94a8c9cb8f19d16588d71a7cc6915c530742d725afb6c6950e8aab0744d6b91ac1327b3f4999ef3⟩
def b828:PLift (Impossible (0x11000004800040100000000000000000000,0x105179551110010000000000000000000)):=⟨k 9 6 9 0x2d66fd3c72cc6be2bb58a224ab531a585799f3b30f6981bdab72c14af8621cd3b58d115563b4298415c499da2af3337f093f28c356e3⟩
def b829:PLift (Impossible (0x10010000004800040100000000000000000000,0x1105179551110010000000000000000000)):=⟨k 9 5 10 0x215aa0710e686235b9aa6ab4386a8045acc46da630d4453368644e96b51140a123cb⟩
def b830:PLift (Impossible (0x10000004800040100000000000000000000,0x10001105179551110010000000000000000000)):=⟨k 9 6 10 0x59d5927abab25ad3318b0df885935ee48aab69a81ab2ca5f0b8dc734ba3419d2330ceb38a7aab5e6ad7688aab95accd2982ff076b9f49eaed70addcd3d5f96b34b457045a29d7e3⟩
def b831:PLift (Impossible (0x10000004800040000000000000000000000,0x105179551110110000000000000000000)):=⟨k 9 6 10 0x2a4c952578b24695198cd13b5e231e960924996097202709a93e478990c1134b6ae32617267f04903ed655f16a7a96b9cc89d9f1b56e3⟩
def b832:PLift (Impossible (0x1000004800440010000000000000000000,0x10105179551010000000000000000000000)):=⟨k 9 6 9 0xb5abf3364a5b4d0160afa05fa9e245c9be0cf1b1a5c324d2e64e165b5779e5a3dfb63b34b31ba76a29597e3⟩
def b833:PLift (Impossible (0x1000004800440001000000000000000000,0x10105179551010010000000000000000000)):=⟨k 9 6 12 0x2257917143286ff1abe54a929153d5e0936bd12ae19b5ba81d8888d9d2de2e500a58379c2fe680dab8ca9116258cde53235644c3⟩
def b834:PLift (Impossible (0x1000004800440000000000000000000000,0x10105179551010011000000000000000000)):=⟨k 9 7 10 0x63717c6490bf69af91f6463ae4dac6889a2408d56b0c16356d7c3c696a37c437e28c80e522d4b5db84d5f298d2a41a52d708d9ed62354889a986eb337c69324ff3224ce8c22add66f8675b74b8b0aecb⟩
def b835:PLift (Impossible (0x1000404800040100000000000000000000,0x10105179551410000000000000000000000)):=⟨k 9 6 11 0x6b8897089ed4ed2cc0543956eb99c1b021d566a030b4f60a9cb54b1e2ba4e9793a1ee97380ab8a6ced4de60a3a04d2b35e20a6de430ad14a9dba301215f4b059215e4ac0b⟩
def b836:PLift (Impossible (0x1000404800040001000000000000000000,0x10105179551410100000000000000000000)):=⟨k 9 6 10 0x156afdae516ea90e64c61e2d4c5cb2ae946de69510cbaa12c72e7990d3ece9fe913c46400b⟩
def b837:PLift (Impossible (0x1000404800040010000000000000000000,0x10105179551410101000000000000000000)):=⟨k 9 6 10 0xc44e942782d1389f84d86dc7ddbaed32e94f49f7d26044afd3e9aa75346643736e1411684b119133546e2b54fc166044649838804327012f4b⟩
def b838:PLift (Impossible (0x1000404800040000000000000000000000,0x10105179551410111000000000000000000)):=⟨k 9 6 9 0x750bcc80bc52520ba85651b94ef38a1f3042f40349182ed1a8131a696ca1cca3ee44c4877c48b3d2feb⟩
def b839:PLift (Impossible (0x401000004800040000000000000000000000,0x10105579551410000000000000000000000)):=⟨k 9 6 9 0x3975b7991d978a7dc53230c85f65c5351b348901c3754e854856559ade2cd6af755618a48e25e9d4bd2c46d901d99546b6af52c0b⟩
def b840:PLift (Impossible (0x10001000004800040000000000000000000000,0x410105579551410000000000000000000000)):=⟨k 9 7 12 0x1278e642490c4fd392426d9755e2e9f15a69c93a7218970cf144b8b64d809b43463cd4d1e46205988d52151e0b3901972160d3eba26891329134a3365c3319a038b6513ccbf020446b6ab52c0b⟩
def b841:PLift (Impossible (0x1000004800040000000000000000000000,0x10410105579551410000000000000000000000)):=⟨k 9 6 10 0x322cbbec6832c8064a2109f28564559ad1675596d62d3f274e0334916a5a3548af9b2d3d57091ecce1019578a0766fc5b2b10064916a5b93⟩
def b842:PLift (Impossible (0x100000004800140000000000000000000000,0x11105179551010000000000000000000000)):=⟨k 9 7 12 0x34c1ec69b27823f3a753e871553fc8520fc45cc0b3491ea7f1501c877ccc80268503f2df21c267af17292640c6b35d3d529f292629f997221703eae16288c478f5231441cec68308995931ab⟩
def b843:PLift (Impossible (0x100000404800040000000000000000000000,0x11105179551110000000000000000000000)):=⟨k 9 6 9 0xa6f2e4fcf027cde4c3938a759d1a05c52f9da7554becf9f1441d8da2cc6960ed7a40be59a61c01a03347144723⟩
def b844:PLift (Impossible (0x100000004800440000000000000000000000,0x11105579551110000000000000000000000)):=⟨k 9 6 8 0x1a34c78b1be0c6969962f5d19103309a2d80ec523f50a2aef354b4bcde74bf1e64920ccc703⟩
def b845:PLift (Impossible (0x100000004800040000000000000000000000,0x11105579551510000000000000000000000)):=⟨k 9 6 11 0xc741909e1c53d9227c0d13072e609a60615a7f577924ed09e845555b27ce278114f22f26e67c63503f2d137de0fa14f649100d81b3305da5209f954a85d150aac0b⟩
def b846:PLift (Impossible (0x1000000004800140000000000000000000000,0x111105179551010000000000000000000000)):=⟨k 9 6 10 0x5e605e578c20253ab1a354a17068c74b648a01676346bc0b72e74b77f851a2deaa3303005ce96ef4459e3d674a35f9743⟩
def b847:PLift (Impossible (0x1000000004800040000000000000000000000,0x111105179551110000000000000000000000)):=⟨k 9 7 11 0x66e9fd78d04d86f02954b718a4530c2a0a14c0c59e5d2a3d434a5b8c474a6b62ba2c0526e6358cd81390a01f9f33b42dc04974a35f9743451dac18ac18d110ac10ee079488f544e64a5c0dab⟩
def b848:PLift (Impossible (0x4800040000000000000000000000,0x1111105179551010000000000000000000000)):=⟨k 9 6 11 0x23548c30d33886aeb343048f0ce3d544844a5964831c086894a2fd26c8194eb52988d06b5e83689e9465c8d894b2cc66b726912c80b54c579a5958d411c167a5d0c6b⟩
def b849:PLift (Impossible (0x1000100400804040000000000000000000000,0x517d551000000000000000000000000)):=⟨k 9 5 8 0x3f204c6a80b43aaaf129839cc1e8993d0eb12c2806f1d3355a640f8222743⟩
def b850:PLift (Impossible (0x100400804041000000000000000000000,0x100000517d551000000000000000000000000)):=⟨k 9 6 10 0xb345a7e42c5f50b60b7660970794153459d30fd4e81c3ed0141743860c1e5370f45d560a6782d02e2c02c141c004c58f4f8b⟩
def b851:PLift (Impossible (0x100400804040000000000000000000000,0x100000517d551001000000000000000000000)):=⟨k 9 7 12 0x4c800a46486c566a95c1e79d2aa6143a21e7ea1c4385392fb4480b82fd2828b11c67841f8d0e88ab11abdd84d7350270951c01da01ab897142b4cb35e3f161cc8e012d20fd7841744f4ceb⟩
def b852:PLift (Impossible (0x140080804040000000000000000000000,0x557d551000000000000000000000000)):=⟨k 9 5 9 0x3cc861d429a266ba78e68f69370b5985525c988d6184fc0aeac0b49aa3⟩
def b853:PLift (Impossible (0x100080804040000000000000000000000,0x4557d551000000000000000000000000)):=⟨k 9 6 10 0x2dac5eb95c87cb0d54c7ea57be40887ca6c020a11d16736c7b0048c405fd3d1e6980211d443e2d946feaa22102943e540e7ab02fd4286fcbe5446f4d0b⟩
def b854:PLift (Impossible (0x100200804040000000000000000000000,0x55fd551000000000000000000000000)):=⟨k 9 6 10 0x357aeeafcc2c06414aa0b446f4e06cae5d94b9be68107dba4847a08c6b3cbd2c912f5c87d5d5659f57a08deb⟩
def b855:PLift (Impossible (0x100800804040000000000000000000000,0x57fd551000000000000000000000000)):=⟨k 9 7 10 0x76707de41e869abf8017d9c00c2003783d3349155e05f2483cd31bb3812a14150aaf3994ec56fabde01e9cabd19d89cb0a86550baae69aaa9ef2c7b26ab649170c0b25a27f582eade9db3⟩
def b856:PLift (Impossible (0x900000804040000000000000000000000,0x5ffd551000000000000000000000000)):=⟨k 9 5 8 0x66416d9323bcd3ac782985aa7e07e757c4ccf5ef4d0b⟩
def b857:PLift (Impossible (0x100000804040000000000000000000000,0x805ffd551000000000000000000000000)):=⟨k 9 7 10 0x34bcdd2b66f362fc2f32fce5508f4f9827a6ecc16993d72b3bd560b5552c76e13e7a80b0a7cf53d342d8be4f5287a4202d3bc780b50bb9a237a66344e648f045cc96aaa962325e202ad6fc42eab⟩
def b858:PLift (Impossible (0x40400804140000000000000000000000,0x10517d551000000000000000000000000)):=⟨k 9 6 9 0x1305cd66b00f33a35b05aae9e0cb25ac102058bc7874c4d540bc7095e3caad479933c0a2972e4559d113⟩
def b859:PLift (Impossible (0x40200804140000000000000000000000,0x10557d551000000000000000000000000)):=⟨k 9 3 4 0x797a3202⟩
def b860:PLift (Impossible (0x40080804140000000000000000000000,0x10577d551000000000000000000000000)):=⟨k 9 6 10 0x955e171bd3f080cb234c575e094202ed62909eb2277b5e8d7abd3d721932c2805c8f11e48cc88d0973c09895ae4c88714a3⟩
def b861:PLift (Impossible (0x40000804140000000000000000000000,0x1057fd551000000000000000000000000)):=⟨k 9 5 8 0x9590f7b902d4cbd755832b15e65ef5398fc2aa9eabd9aa795d2f1d501703⟩
def b862:PLift (Impossible (0x1040000804040100000000000000000000,0x10517d551100000000000000000000000)):=⟨k 9 5 8 0x876ae8e91b98d95de66bc514c16f1ec00b4aed517d787e088d5c8cb314e443⟩
def b863:PLift (Impossible (0x1040000804040000000000000000000000,0x10517d551100100000000000000000000)):=⟨k 9 7 11 0x86811cb8ad21ad58d113ecc8c73e721b55f03c91351d28d02689340cc530e131eba5518264e094adab0674a3443608c169cbc8eadf319cbdc98309299aae46d5a67d419446bf87a9b2f5545ccff19114643⟩
def b864:PLift (Impossible (0x10040000804040100000000000000000000,0x110517d551100000000000000000000000)):=⟨k 9 5 9 0xf243d7c105aeae56d1019ba77b81116d3694d3d29522c21913⟩
def b865:PLift (Impossible (0x100010040000804041000000000000000000000,0x110517d551100100000000000000000000)):=⟨k 9 5 8 0x15c9a6995334ca155fb993e09e346e455e0d06684a99ce7861396a9d094858b3⟩
def b866:PLift (Impossible (0x50040000804041000000000000000000000,0x10000110517d551100100000000000000000000)):=⟨k 9 5 8 0x21b9c3e0cd81a5b77cdb9b74beaef39def28ccf6a324b8a60c⟩
def b867:PLift (Impossible (0x10040000804041000000000000000000000,0x10004110517d551100100000000000000000000)):=⟨k 9 6 11 0x5653ce739ce9252335a8a68356818a7a5446e64369687339ad756a9860733bad0333ce92373ce96735aebd06d10a68b7d2db9a2d7212c2067c3cc820e97d5b7019e3⟩
def b868:PLift (Impossible (0x10040000804040000000000000000000000,0x110517d551101100000000000000000000)):=⟨k 9 6 11 0x20d5ad6e335a819f555303b13519212b4b59f6d91a469466b5d5f8e93095769d6e2342aae19a3235229a446694ac59ea594cfd1e3850aab2ac89ddf7b8042accb5669d3e408167c3⟩
def b869:PLift (Impossible (0x40000804040000000000000000000000,0x1110517d551100000000000000000000000)):=⟨k 9 6 9 0x33217f1f99358ac78d5c8ccf5e0599b204b90336ad52578b066e9633466f560580da2010d71906f8d92abab6ae4643⟩
def b870:PLift (Impossible (0x1000000804140000000000000000000000,0x14517d551000000000000000000000000)):=⟨k 9 6 10 0x5b586a0610048f9830148e95c1abd2c5765c8d4614d421474cb8a4ac15810d46fb738ca51889831402519cc4ab2c0b⟩
def b871:PLift (Impossible (0x804140000000000000000000000,0x114517d551000000000000000000000000)):=⟨k 9 6 10 0x8b019415940b5acd66fe00b944351a960a95c6681e23fcb932a18f4c344635826b40016b5f160ed0205faaa40acbc182ad7eaa93202c1a8e8b⟩
def b872:PLift (Impossible (0x1000000804041000000000000000000000,0x14517d551100000000000000000000000)):=⟨k 9 7 13 0x835e823948bda79a9480c0cb79a95c690119c660e035e82461e56c34690e7de43d30e040a91c8fbb0c720c1a61ce958689cb91155715b565babad9333fce0f0f721c123175b7693265d560f97ea9e4909186a3⟩
def b873:PLift (Impossible (0x1000000804040100000000000000000000,0x14517d551101000000000000000000000)):=⟨k 9 7 11 0xeb22a9c8a6b9e15e7767086ab2ae958bc355b0e1159a81f234b9206b74f6783b3f512c66ae766b57b2e6b94cf0e4683d1a643234ecc52a10113a540c5c3c5a2786292e681e30d2b⟩
def b874:PLift (Impossible (0x1000000804050008000000000000000000,0x14517d551101100000000000000000000)):=⟨k 9 4 5 0x2524c43ca498c3b5d0a3⟩
def b875:PLift (Impossible (0x1000000804050000000000000000000000,0x14517d551101108000000000000000000)):=⟨k 9 7 10 0xc55e40603d8f3147df786b35c0bd270c0600799365a5b2644dcb17eba25295f17f91207689895b0d299a9934897c8d32e8ce428c191a559a89d061d6865a3a56027fca0c8846ed66495c215f34298997e6115813⟩
def b876:PLift (Impossible (0x1000000804040001000000000000000000,0x14517d551111100000000000000000000)):=⟨k 9 6 8 0x2e73b8250894cf83b7845e9404e727434fb3945dd121c11e339626004f91816094bef3ab992e46a3⟩
def b877:PLift (Impossible (0x1000000804040000000000000000000000,0x14517d551111101000000000000000000)):=⟨k 9 6 12 0x3e44808889e5cc47652f1051b9c9172efcc24b04ada6b108c4f2db95d6d3c884a7c0f244c399f37db081325e0bdfaa72c4c00972344e863ec3476cd7a4022564364a46a3⟩
def b878:PLift (Impossible (0x18000000804040000000000000000000000,0x114517d551100000000000000000000000)):=⟨k 9 5 8 0x354a0e5e99b56a2843c0d9a91d6819a2f9ec8c554c3abf5210dca984f3⟩
def b879:PLift (Impossible (0x10008000804040000000000000000000000,0x914517d551100000000000000000000000)):=⟨k 9 6 10 0x197801228cab5d9229554d466957351954c24f0474b74553c228338754c52302dd6a0dc2794cb23ebe33d5accd4ef40222996640806643⟩
def b880:PLift (Impossible (0x10000000804040000000000000000000000,0x914d17d551100000000000000000000000)):=⟨k 9 5 8 0x52a5fd932707a74a4305af4210dca8048d86c85ae5f1d90e40b79a65e721853⟩
def b881:PLift (Impossible (0x804050000000000000000000000,0x1114517d551100000000000000000000000)):=⟨k 9 6 10 0x112891e62b43af410e2c322029a26d3652a8174481784ec94b3506f45ba40b90439244b24aae0c0829ba81e95e04f3afd70516797605723⟩
def b882:PLift (Impossible (0x804040000000000000000000000,0x1114517d551110000000000000000000000)):=⟨k 9 6 7 0x179a21e42c210a715ee6472b74f354165e240819c676a33c00b8c8d3040a8f35aa5e0e4643⟩
def b883:PLift (Impossible (0x140000800140000000000000000000000,0x517d555000000000000000000000000)):=⟨k 9 7 12 0x4caf205290e962f723ae534b95d07d4a980bccab1542e05b5f53ccc16a81a4a2660096092f4bb4c6d921ad29d49582f910c79ee44997ee4398a99edafa091f98099aa700b304b95960a25973⟩
def b884:PLift (Impossible (0x8100000800140000000000000000000000,0x4517d555000000000000000000000000)):=⟨k 9 4 7 0x254172dac1c192d8107454000b⟩
def b885:PLift (Impossible (0x100000800140000000000000000000000,0x804517d555000000000000000000000000)):=⟨k 9 7 11 0x13941c26092e52f02d54120475a24e69379a090165ce5380cb8053c081a4c0e6002418908f8bb5114a25bced6009673a5124a7237487b9d7a5a980ab0526e4a240025aed9ab2cb98cdb29a4ad122302e0b⟩
def b886:PLift (Impossible (0x14000000800140000000000000000000000,0x10517d555000000000000000000000000)):=⟨k 9 6 11 0x2d6d66be0642163616a0c246d0e2535ac1486590e19394a2bf12999007c5d3f6c81c5e0a7099500de1cd3ad14e330990e5264d4b⟩
def b887:PLift (Impossible (0x4000010000000800141000000000000000000000,0x410517d555000000000000000000000000)):=⟨k 9 5 6 0x1ed73c66996095239e34cf6c1e67ed77904d0d532368865c541783⟩
def b888:PLift (Impossible (0x110000000800141000000000000000000000,0x400000410517d555000000000000000000000000)):=⟨k 9 6 10 0x35463c30020c4c2df27d435d1a553b4fa6af6b4d1b64e4f69a97db6a9d54582e56236c28d06557e543⟩
def b889:PLift (Impossible (0x4000000010000000800141000000000000000000000,0x400010410517d555000000000000000000000000)):=⟨k 9 6 11 0x311af34a51e50c3cd1f80a8a01039634c39e2712a5e278ba024d14024d3ae2818343826a9ae08d21d88da19ccea0433⟩
def b890:PLift (Impossible (0x10000000800141000000000000000000000,0x400400010410517d555000000000000000000000000)):=⟨k 9 6 11 0xa9b6b65f82cc5eda1c2925490325b83aca136b95a84f14326d9ed75f1d4d30c31ad82a560b3507ae718a5d005a2f8869d4d31954012a480f9a1822cdac6b60a95ee54816c174069e73⟩
def b891:PLift (Impossible (0x10000800800140004000000000000000000,0x410517d555001000000000000000000000)):=⟨k 9 5 8 0x3724b68b4992d402b45a532c91732719e1e355626b548d7dac1009606730522663⟩
def b892:PLift (Impossible (0x10000000800140004000000000000000000,0x410597d555001000000000000000000000)):=⟨k 9 7 10 0x372a46aa50cc26b983cc6e6160b529af67d344ba930866134278984652d068b16408274a75c66c25268c0f3a19ac1f0096c0826743c3270ab98a723ac55730598f5a2e0988d11ba4cc934634603⟩
def b893:PLift (Impossible (0x10000000800140000000040000000000000,0x410517d555001004000000000000000000)):=⟨k 9 6 11 0x3a573a75bd870c01c7964e6e9d868a03a2cb360abd4af9ad768094957c3b5326a5fa5103e2acb4783d70253058057f0e26f908b9ed46664e0bf4daa974a57e0c174663⟩
def b894:PLift (Impossible (0x50000000800140000010000000000000000,0x410517d555001004000040000000000000)):=⟨k 9 5 9 0x39b40f69568b65a78f7b936844c6bb4362f72c034d1982e9c868772a52d794a01f9f93⟩
def b895:PLift (Impossible (0x10000000800140008010000000000000000,0x4410517d555001004000040000000000000)):=⟨k 9 4 5 0xbb6ce934eb159a8180ab⟩
def b896:PLift (Impossible (0x8010000000800140000010000000000000000,0x4410517d55500100c000040000000000000)):=⟨k 9 5 9 0x14bc7d124d7a22ec20b04c138cc1f00ab4cf974641f0079ee4d579bf1e8eb⟩
def b897:PLift (Impossible (0x10000000800140000010000000000000000,0x804410517d55500100c000040000000000000)):=⟨k 9 7 11 0x179a49d516237723ccea862a65828f82dcaf1eb050c178b44b34354e0a2dd2038b27da5339a7b4ab008a0dd254028b478bdcf108da240f588d5e62415c1d0f49a25547a3672a52d06a1007167b45649a1001541699abcaf3ad489079d0e6b⟩
def b898:PLift (Impossible (0x100000010000000800140000000000000001000000,0x410517d555001004010040000000000000)):=⟨k 9 5 9 0x15a3f8896e9d46e02ac96c567464ce6aed95aa4c0b9aef3c44982f87eb498b4e115e463⟩
def b899:PLift (Impossible (0x100000010000000800140000000000000000000000,0x410517d555001004010040000001000000)):=⟨k 9 6 11 0x4535bc2c39684f2a1a848e59456c932184230d225531795e7018cab51a65e725ab44264b5480b99b65e8e73355c6201e75b2608969934a1cd31c561db⟩
def b900:PLift (Impossible (0x10000000800140000000000000000000000,0x10000000410517d555001004010040000000000000)):=⟨k 9 7 11 0x313bec1579ec98205327c056ad492538aca6f03efe7dedeaf793e684fc02639da4aacb41b17a138fa204d0c19fae0810a3de2b39b845adccd18a1d8ce692509c5d118d1fada4e6cd74331eb8772a2cab18ded3⟩
def b901:PLift (Impossible (0x100000040000800140000000000000000000000,0x1010517d555000000000000000000000000)):=⟨k 9 7 10 0x1399239f800866870cb7cd90b066d91738ac46fa5d394c49a074ca5ebf54bf2b164134c98466d3616bd62c2e76319b378cdc1fe4596385eaf3c4b5ce93d90e0ec7e4499969930b4e9eadcb2aff3e51529ca72ceb⟩
def b902:PLift (Impossible (0x100000008000800140000000000000000000000,0x1014517d555000000000000000000000000)):=⟨k 9 7 12 0x1d3be439633a10d945be5f032c52b79d64c92b3980daa6258225b5e0d455ac96956225264f072b509d401956f9222d426646501b0dd3d40042f3cc8d7540d11a0c0b7480d382a33284c118d3⟩
def b903:PLift (Impossible (0x100001000000800140100000000000000000000,0x1014d17d555000000000000000000000000)):=⟨k 9 5 10 0x14db572ed5030aadd62b5c98e2eeb46400940a55c900b⟩
def b904:PLift (Impossible (0x100001000000800144000000000000000000000,0x1014d17d555000100000000000000000000)):=⟨k 9 4 7 0x8e9e0b90012c38798a1664c⟩
def b905:PLift (Impossible (0x100001000000800140000000000000000000000,0x1014d17d555004100000000000000000000)):=⟨k 9 7 10 0x39ab52419b75c0c8f9fe76bfced19fc0a6dd69425d0d33c18aa21f3c5cf13d868b35da4cf4bc19ae51e4149b61cd73c0c8192bdda649c189ae7800c4b5da5400999cdf6425582cd193002cc0b⟩
def b906:PLift (Impossible (0x100000000000800140000000000000000000000,0x1114d17d555000000000000000000000000)):=⟨k 9 6 9 0xd4f245c3336ba89604a643448384c1a6632cc52f2172ad294deb19a1c2ee0993056b2bebacd61c426c341bb408d37ca0100580f8b⟩
def b907:PLift (Impossible (0x1000000800140100000000000000000000,0x10001010517d555000000000000000000000000)):=⟨k 9 6 9 0x1120a41a9a2d80580432a72e96cf8ed402ae7307da21d56bb58fb515826874351bd0d92697b3779442e6bb5d9dacdf244ac0b⟩
def b908:PLift (Impossible (0x1000000800140001000000000000000000,0x10001010517d555000100000000000000000000)):=⟨k 9 6 9 0x31aad08a9e65e2c5c001749d00957ea23266834f2258d2e3b43020e6990dac34c88c59b240b2b⟩
def b909:PLift (Impossible (0x1000000820140000010000000000000000,0x10001010517d555000101000000000000000000)):=⟨k 9 5 8 0x4e672d49ae48237494932735835ced76352b5dbc3⟩
def b910:PLift (Impossible (0x1000000800140000010000000000000000,0x10001010517d575000101000000000000000000)):=⟨k 9 6 8 0xc370e23700d30211a0286bb4bfe0b45d1106d01a50dc196ec398aaed8bf076a659270e05a3266c3579190e090420d7265a08e2344960b9b0d1a18b3⟩
def b911:PLift (Impossible (0x1000000800140000000100000000000000,0x10001010517d555000101010000000000000000)):=⟨k 9 6 12 0x328d154460c3be562586d0b3453212f0bbcdc8bb44ba8a42010d119a25d9bedc7685990f39e207a64a840b3e5aec2e02d1181e25e13⟩
def b912:PLift (Impossible (0x1000000800140000000000000000000000,0x10001010517d555000101010100000000000000)):=⟨k 9 4 9 0x22e970402d44acf31ceeaf690d5689d2a13⟩
def b913:PLift (Impossible (0x100000000800140100000000000000000000,0x10001110517d555000000000000000000000000)):=⟨k 9 6 11 0xb5d027ed603dba206435d9a9d2c0b35860021c5fabe74e418745aa9539794518fd7d4636a98a8e6f34b2143⟩
def b914:PLift (Impossible (0x100000000800140001000000000000000000,0x10001110517d555000100000000000000000000)):=⟨k 9 6 12 0x3d614fbaa469de60604a9a18737502a0432b85b994a68328c8628b12a5fa88e8133bc98ccd0c4b⟩
def b915:PLift (Impossible (0x10000100000000800140000000000000000000000,0x10001110517d555000101000000000000000000)):=⟨k 9 6 10 0x2b4071ec368b21a63cae2344698c16c69d8e028b0563c0a531a961cd9708a7f122e24477cef3c5a5896eb82892bef069a7933⟩
def b916:PLift (Impossible (0x1000000100000000800140000010000000000000000,0x1010001110517d555000101000000000000000000)):=⟨k 9 5 8 0x1469ea59a1fa8a9d7150d19cd3c4f053f89723432e1828625ba8d2f205c2f0a1933⟩
def b917:PLift (Impossible (0x100000000800140000010000000000000000,0x101010001110517d555000101000000000000000000)):=⟨k 9 6 10 0xbcd107785b4781a83529a6234c51295026699a3f162a58968ac77a8600e3df6e2004bb493352df6e225e24ce874571b⟩
def b918:PLift (Impossible (0x100000000800140000000000000000000000,0x1010001110517d555000101010000000000000000)):=⟨k 9 6 10 0x11aab43a20eec9ca66b432b7c987629f39a1896c91a3276831fbcf13b3bc88c0b851043d4efa10a59a1a339a6435d8432b8546ed34c8a798e211fabb312cf9e13⟩
def b919:PLift (Impossible (0x40000800140000000000000000000000,0x10011110517d555000000000000000000000000)):=⟨k 9 6 11 0x292591e5b661825caaf2a78ac0b312ca413b1b8cd520decad8343da3cb6d873551a4a4784056dc6f4b558e59749dce530f09a33847944fb499478f019c3443cb2e4b⟩
def b920:PLift (Impossible (0x800140100000000000000000000,0x10011114517d555000000000000000000000000)):=⟨k 9 4 5 0xdcc97321ad1e5cf46ed608043⟩
def b921:PLift (Impossible (0x8000000800140000000000000000000000,0x10011114517d555000100000000000000000000)):=⟨k 9 6 11 0x14b6c6e70081e25dba39a7948bc45dcc81cc148e2cc98c319a47322f361b9de48bbdb758f0cc2683⟩
def b922:PLift (Impossible (0x800140000000000000000000000,0x10011914517d555000100000000000000000000)):=⟨k 9 6 11 0x22b1e184364908e5f28d4490cdd688d94c8f5f17134680c723e448999ccc70827430d0699fd9e240b0ba13350e083278921b34f2a162ca638d03990d4b⟩
def b923:PLift (Impossible (0x140000800041000000000000000000000,0x517d555100000000000000000000000)):=⟨k 9 6 11 0x8e5e2c61a341cf3204ec9c30d85c98d5b6cd6e67c5979305080495f5629846979c942d1e664b989324c8d52958337ce1675a941ab6df2d92fcb⟩
def b924:PLift (Impossible (0x140000800040100000000000000000000,0x517d555101000000000000000000000)):=⟨k 9 6 11 0x2a74fba5cf163375a830da358e553a5aa429a975a664633f5418d1133c85455ab97d5ea8de0cd26c73cb⟩
def b925:PLift (Impossible (0x140000800040005000000000000000000,0x517d555101100000000000000000000)):=⟨k 9 5 8 0x3592e66ae65c7331cc35ea55334e0b8e0384e733c0445a140ad89e3⟩
def b926:PLift (Impossible (0x140000800040001000000000000000000,0x517d555101104000000000000000000)):=⟨k 9 6 8 0x2a55b5ed6dbe96491a2e6e9438d3a46b79fa936acdd70f1b53d1ab7b67c624dc629149f3b6fc0d1a92fd4cac0d136c66d5fc22ad98a94d26fb8fc723⟩
def b927:PLift (Impossible (0x140000800040014000000000000000000,0x517d555101101000000000000000000)):=⟨k 9 6 9 0xd497242094a83a403444f5498a05859c0d956e5295cc804148b79ae0b84cd72634dcac04fab⟩
def b928:PLift (Impossible (0x140000800040010000000000000000000,0x517d555101105000000000000000000)):=⟨k 9 7 10 0x1f69de299ae4c02173862a1b1953e40f0c81bc3af9996519a62a4ccb36dc09c2459c8c5454299d4d7260134ba5ae9c6680685779f2852c353a5a53ae976b15bac69f9be6096aef74e334024eb244b6f08d136e46e3⟩
def b929:PLift (Impossible (0x140000808040000000000000000000000,0x517d555101111000000000000000000)):=⟨k 9 5 7 0xa681e00e7aba2c089c175196935a949b1fe673f4e38fc6a40fcb⟩
def b930:PLift (Impossible (0x140000800040000000000000000000000,0x517d55d101111000000000000000000)):=⟨k 9 7 10 0x5abcc85327f2d86f9f54141efa58e52b8ce67cb85b455465d8c150f0c948f0c8e475a8312cb6a1029956536112482268b6449f2fd37e3512a0b3cc833f6b4aeba9f66f8947cc9ed9f96e3⟩
def b931:PLift (Impossible (0x1000001100000800041000000000000000000000,0x4517d555100000000000000000000000)):=⟨k 9 5 8 0x8b155e02f4a032b84b9000a0e6234cbcf8760142cf17cee3⟩
def b932:PLift (Impossible (0x1000001100000800050000000000000000000000,0x4517d555101000000000000000000000)):=⟨k 9 5 8 0x10da4e96f94ae925cc4688e95825f0d1597f284173c6e3⟩
def b933:PLift (Impossible (0x1000001100000800040000000000000000000000,0x4517d555111000000000000000000000)):=⟨k 9 6 10 0x1db49b492372cdb6f2226d9973844623403f726c535f96cdc6bb6692b153a46e592e74a8046334980a25e968990539257a9d2c57e6d44a71f8c3688d1bbc6a7871aa58f004685695833⟩
def b934:PLift (Impossible (0x201100000800040000040000000000000000,0x100000004517d555100000000000000000000000)):=⟨k 9 5 8 0x1a6d5fd45792d5f2325b9c243cd121c11a67c5b0b6b912b10e3⟩
def b935:PLift (Impossible (0x1100000800040000040000000000000000,0x100020004517d555100000000000000000000000)):=⟨k 9 6 11 0x119bf0b8846e0e3215ea74f9e11196a7398812e1309d2c56c8c4658e4c90b4c85cfa836e578ce36f022e933cc72492eec588e060d9d72c43cde699eb922dc6c3⟩
def b936:PLift (Impossible (0x1100000820040010000000000000000000,0x100000004517d555100000040000000000000000)):=⟨k 9 6 11 0x21200a9010d1aa480121738cd891b8c0dd244464ab716b63e2719e2b02ac39ae96a9898003264b6abcd882c8407c3⟩
def b937:PLift (Impossible (0x1100000800040010000000000000000000,0x100000004517d575100000040000000000000000)):=⟨k 9 6 12 0x4ab91261b78b21b97c91df8c229e00d7b8225cb3c5b0cf337d9f09b12791069c683b497715e3c97b372b46eb8582678d9703⟩
def b938:PLift (Impossible (0x100000000001100000800040000000000000000000000,0x100000004517d555100010040000000000000000)):=⟨k 9 5 7 0x89d512c0da2789daf0c936c4a3cef33e033c5ca9a628b37043⟩
def b939:PLift (Impossible (0x1100000800040000000100000000000000,0x10000100000004517d555100010040000000000000000)):=⟨k 9 6 11 0x119e28c8564b95648cb20f0469d6c3a4e2b00e6838cd9f030428722019dab9055976a74f4c4b⟩
def b940:PLift (Impossible (0x1100000800040000000000000000000000,0x10000100000004517d555100010040100000000000000)):=⟨k 9 6 9 0x51a9569c1a2786cbe7d526de2a560cf1f3e2a56f4e12150f9cabb2f968370da3c901b5c9a4432ab2f141964412bd5160903744e00a616582c7c01443c4def3⟩
def b941:PLift (Impossible (0x8900000800040000000000000000000000,0x104517d555100000000000000000000000)):=⟨k 9 5 8 0x3e714586564c1058881cbb192b90de236a76035e840cb40e32533dc8eb⟩
def b942:PLift (Impossible (0x18100000800040000000000000000000000,0x184517d555100000000000000000000000)):=⟨k 9 6 10 0xa4e856bd1cfa4491a4acf2f4218337ceaa53b1a4992f2887e5aa5e8e7c21678ac556d3d662b0b4eb61a5588d5e61e8bf33e78b221cf3⟩
def b943:PLift (Impossible (0x40000208100000800040000000000000000000000,0x1184517d555100000000000000000000000)):=⟨k 9 3 4 0x179d203494⟩
def b944:PLift (Impossible (0x208100000800040000000000000000000000,0x4000001184517d555100000000000000000000000)):=⟨k 9 6 10 0x5488d0ac92b404dd22b5525f92d8200bd4c9c7235ca5c39604a76db748e48635f97094fcb14e1206fb2c92381a1c7275727a38d29eb3⟩
def b945:PLift (Impossible (0x8100000800040000000000000000000000,0x21184517d555100000000000000000000000)):=⟨k 9 6 9 0x6b66f63c4819b3d6e0cb16038cc33e239ab932de9e554e46b5f954e4bcf07abec0ae9962f64e96801239797e986f55bcd32e27e2c2b⟩
def b946:PLift (Impossible (0x4100200800040000000000000000000000,0x904517d555100000000000000000000000)):=⟨k 9 6 10 0xa6d35378db84e785b55679e10c9928d530393c81fa896f35405712c065e944a13830e694d10ac27af1cd50e5a7e0687129f8d86817035c0708683⟩
def b947:PLift (Impossible (0x400000100200800040000000000000000000000,0xd04517d555100000000000000000000000)):=⟨k 9 5 9 0x1256868c8f37030d0a419e56f37c0d4f325ea0661394b12d253b1a94f4877ea9e643⟩
def b948:PLift (Impossible (0x100200808040000000000000000000000,0x40000d04517d555100000000000000000000000)):=⟨k 9 6 10 0x1f26a47216ed06b5a4672d4f2ccbc72999a82e8c982d0e053eced59e019297fd6b7a76980c1072ad753161cb4ad14dc2d79ea93039537297980c0bf54a9a010d5038c3843⟩
def b949:PLift (Impossible (0x100200800040000000000000000000000,0x40000d04517d55d100000000000000000000000)):=⟨k 9 6 10 0x2d2a7eaf48938033668c986d34c839ca416ab41824c91baf28a32467639594eb34679de6b4d86a760cf4929b65001769621220618b64d18358a486e3⟩
def b950:PLift (Impossible (0x100000a00060000000000000000000000,0x904537d555100000000000000000000000)):=⟨k 9 5 9 0x1f249065900d47c7652312d4265f69f34c936d280fb239ac4b502f0013c72903c8683⟩
def b951:PLift (Impossible (0x100000100000a00040000000000000000000000,0x904537d555120000000000000000000000)):=⟨k 9 6 8 0x5a881cfb3248d58dca9e6ad9a91816834c9500bce8d4f133e7b4da0f29469370a3bf30188e56a85f23a4953841f8d1cab5418cdf3b124605a53⟩
def b952:PLift (Impossible (0x2000100000a00040000000000000000000000,0x10000904537d555120000000000000000000000)):=⟨k 9 6 9 0x89655192484205db6c92b405c13caf4d090361af37c625be649e848a328e8160cd12a07207a0fab⟩
def b953:PLift (Impossible (0x100000a00040000000000000000000000,0x10200904537d555120000000000000000000000)):=⟨k 9 6 9 0x52b0d49b0391ca449d5959e7a9076983a835a479efebd5a0dd9a2245099cae52020f23650c9d654834ce28b20193f50cc3129c8dd68d7e7596d929c8559e683b27e3⟩
def b954:PLift (Impossible (0x1000100000800040000000000000000000000,0x904537d755100000000000000000000000)):=⟨k 9 6 9 0xb9fcd8c0ff9dae1aa4ae58026839c81745aa403ed203c641c739f3d8267031dabceac6c0ad9ec0607fad9e05a5fb5278c940f5a51be3ecf96f4c4b⟩
def b955:PLift (Impossible (0x100000800040000000000000000000000,0x100904537d755100000000000000000000000)):=⟨k 9 6 11 0x25c92f6a60d1ac5578f4d45ae382a2a1c01bdf1c45b8561a9d2d84ac0b05531cd538495f8353ec81257e385b07601961ecc92c006899a2adf2b5bd3f561979e546e03843⟩
def b956:PLift (Impossible (0x100000000800050100000000000000000000,0x10517d555100000000000000000000000)):=⟨k 9 6 10 0x46d102b07e4d4174ba7d2dd644b9419568e97ac0010483f522c2bc570e8c32a54461d778b9e005c16e3⟩
def b957:PLift (Impossible (0x1000000008000d0000100000000000000000,0x10517d555100100000000000000000000)):=⟨k 9 2 3 0x33b447⟩
def b958:PLift (Impossible (0x108000000800050000100000000000000000,0x10517d555180100000000000000000000)):=⟨k 9 4 6 0x15902e058006a8d1448c3⟩
def b959:PLift (Impossible (0x100000000800050000100000000000000000,0x810517d555180100000000000000000000)):=⟨k 9 7 12 0x6ab17da11a25e0ac89f82a98227b83e60a15c80298ec09be78f5251a25c41e0ba14be202cd5d781320783540b2ced01386d3f949451d9ecd48b2a36c010a9019148cd6018d54c98352b990848c33958298c299ae910d025c5e53⟩
def b960:PLift (Impossible (0x100000000800050010000004000000000000,0x10517d555100100100000000000000000)):=⟨k 9 4 6 0x255c1a85710962370b04cd0d7838f6b⟩
def b961:PLift (Impossible (0x100000000800050000000004000000000000,0x10517d555100110100000000000000000)):=⟨k 9 7 13 0x199e00c25b77f96970dace0d6e53953401b0425a246bf14dc2537575711cf1d2dd4284819ef37db592bceb46909714707ce46b0de1a580d0ab4e1311a94c46e147c342a2f04c575a70c18598a71b5813⟩
def b962:PLift (Impossible (0x101000000800050000000100000000000000,0x10517d555100100100004000000000000)):=⟨k 9 4 6 0xd41abc04c39a372bccfa97ec284b⟩
def b963:PLift (Impossible (0x108000000800050000000100000000000000,0x110517d555100100100004000000000000)):=⟨k 9 3 4 0xcbac35cca8fcbea⟩
def b964:PLift (Impossible (0x140000000800050000000100000000000000,0x910517d555100100100004000000000000)):=⟨k 9 4 6 0x890238ea3ed4512d9409f978e15d453⟩
def b965:PLift (Impossible (0x100000000800050000000100000000000000,0x4910517d555100100100004000000000000)):=⟨k 9 6 11 0x2b24461954a89f2e476a21c10327a917f291d672b0a7934859eca44d9e91b2a9f976bcf60259ae56e309a96934bf0501705aa30e1644bec8704b69b2f9facea53e644bc2659caf8b⟩
def b966:PLift (Impossible (0x100000000800050000000000000000000000,0x10517d555100100100104000000000000)):=⟨k 9 5 6 0xed83ed48d10c7346b6258552a9f44897648c0b⟩
def b967:PLift (Impossible (0x1000000800050100000000000000000000,0x10010517d555100000000000000000000000)):=⟨k 9 7 12 0x114d44f1efa34b84af8ad05ce42e7801ea1c7eb8df4aed74a560bb88a2ad2c673cba467098381452e52f5ce963cdb33c41a38576702acf6a1c12c32e7e4d26cd2a7882895c262bf58087d1ba8138e4b⟩
def b968:PLift (Impossible (0x800050100000000000000000000,0x10110517d555100000000000000000000000)):=⟨k 9 5 8 0x24814adf00444e49a698b59e68cc320149e8c6676ae919cad149723⟩
def b969:PLift (Impossible (0x100001000000800050000100000000000000000,0x10010517d555100100000000000000000000)):=⟨k 9 6 12 0x225028dc24a13f02533512c154e4696519a5385183a0a9db972408ada95b802ed7f804d142b⟩
def b970:PLift (Impossible (0x100001000000800050000000000000000000000,0x10010517d555100100100000000000000000)):=⟨k 9 6 11 0xf5f5f5826c2d74616279f35c81e04438cd9bcc9cb0986836a894020220d0201613fc954d77582724c3f9896734a8b367bb49517ed46b92615eda75a2c11dd2e48b0ad2b⟩
def b971:PLift (Impossible (0x100000000000800050000000000000000000000,0x10110517d555100100000000000000000000)):=⟨k 9 6 10 0xdda8cbce970971dcd02464f056f1e94c470b4c88e568113bfce63f552d2b21a94842b998110d4a425480b4ac328911d7d952c4f84e0d10a2920c2bc723⟩
def b972:PLift (Impossible (0x5000000800050000000000000000000000,0x10010010517d555100100000000000000000000)):=⟨k 9 7 11 0x246a57a512fe7089406004ce6f500b44c0bcfa52964b850a809815b361ae7e1ed49bc0f96ab8566b0028098178cd66ba3784af70a602ce10260141ced38032bc33b118a6992c136c81606192f1616259f3⟩
def b973:PLift (Impossible (0x14000000800050000000000000000000000,0x10010110517d555100100000000000000000000)):=⟨k 9 6 9 0x94af00aa83553224d2123f3853b490dc2649d62af8f2c19d494f96d84af5e39e7c5fae2767bc25f923f180df390d4b⟩
def b974:PLift (Impossible (0x4000000800050000000000000000000000,0x10011110517d555100100000000000000000000)):=⟨k 9 5 12 0xaa05fd69d10da4ae7c0240d57ce15e6b06490ae83518630ac86c2a5312f1f089a262c0b⟩
def b975:PLift (Impossible (0x4000001000000800050000000000000000000000,0x10010410517d555100100000000000000000000)):=⟨k 9 6 12 0x1089039c7c3038791d4630d1382aba276b02533ca57e0a3ada4df6b08cb07002d769505009cae1c1026430ced057e3⟩
def b976:PLift (Impossible (0x4000000000000800050000000000000000000000,0x10010510517d555100100000000000000000000)):=⟨k 9 6 10 0x35486a90e2d0655cdea418be721c5a5619551e437b501911d63b429810056280c8a8b4488298b45a5723⟩
def b977:PLift (Impossible (0x800050000000000000000000000,0x410010410517d555100100000000000000000000)):=⟨k 9 5 8 0x62c0dcdd54e41a75b0ef3d7eb3720b6a77b9601c3af1905a8cb255b59d50523⟩
def b978:PLift (Impossible (0x301000000800040100000000000000000000,0x10517d555110000000000000000000000)):=⟨k 9 6 11 0x22573a5bb34fe9726b0ab04e82e7ea1472aae1eb35c8c9643908965f45d648aa7eb25facd17330e394b9f348370e34d3f6aab7043⟩
def b979:PLift (Impossible (0x300000000800040500000000000000000000,0x110517d555110000000000000000000000)):=⟨k 9 6 9 0x4cbd4717362c9be4c4262b8ca9ed47ab1c135c891a88b129655ee7173d0f46c9beec9e186403d01e8b439ac0923⟩
def b980:PLift (Impossible (0x100300000000800040100000000000000000000,0x110517d555110400000000000000000000)):=⟨k 9 5 7 0x15355678ca9f4246090aaa2ad16089caa1e8d131e991a286e3⟩
def b981:PLift (Impossible (0x300000000800040100000000000000000000,0x10000110517d555110400000000000000000000)):=⟨k 9 7 12 0x54d9c7225caaab452025f18b4abe8b150a7c56ae0c6392157b8468b54b9214ba06216810e29db6e33a70cd139f55632a4cb9f39daaac863b78aaf150a715c29f7d1b4315aa371833⟩
def b982:PLift (Impossible (0x100080000800040100000000000000000000,0x20010517d555110000000000000000000000)):=⟨k 9 6 11 0x62b044e1e6a0bd512f049be862ae26880ab8a196d9a1ee5505e2494485582d9331a2602e6863491be5c5c76cd605c8c299eda3ead8240d5367466f30e312d4bf50a1a2a60bd0e8b⟩
def b983:PLift (Impossible (0x10140000000800040100000000000000000000,0x20018517d555110000000000000000000000)):=⟨k 9 3 6 0x54b8e01844f2⟩
def b984:PLift (Impossible (0x10100000000800040100000000000000000000,0x24018517d555110000000000000000000000)):=⟨k 9 6 11 0x18cd391aa8cad1a4d728acd6b20c51b8c81ac31eb8bb4a9400a7cb519a5a794b08163acae74b1e7699a52603c7182d21d0eb2a79552d15c581230d14182be5f550e8b⟩
def b985:PLift (Impossible (0x100000000800040140000000000000000000,0x1020018517d555110000000000000000000000)):=⟨k 9 6 9 0xcca9f054567a52ae56e64abc54fa2a16372c2af305090ae012d6194d726276d24f0b6714e86e3⟩
def b986:PLift (Impossible (0x800100000000800040100000000000000000000,0x1020018517d555110040000000000000000000)):=⟨k 9 7 13 0x465c84f0a2ae27a448541e6388078abca2c46e845755e634f06c2af37201a04b52d3203882989032417037ca9f44a345b14b6344568b0368b6db37190a50271358b89ad1c569743⟩
def b987:PLift (Impossible (0x100000000800040100800000000000000000,0x81020018517d555110040000000000000000000)):=⟨k 9 7 10 0x109522e0f17307d129002ad72a7e3354389b05b8d92e7d221c2d014aa5c4d72f89d2c0a0bac91287452354e2ae689cb2ac794a15fd42be14052f8a2b84f2f1e694b5cc16e304b8d221e73⟩
def b988:PLift (Impossible (0x100000000800040100000000000000000000,0x81020018517d555110040800000000000000000)):=⟨k 9 6 11 0x22b82dbd584d1b4d9053d7355c59ad174a002bd148f5629ca9335d0d76e81db178537139e2c064e042ab24d53976b80683b5cb88794346a84b9ae0b⟩
def b989:PLift (Impossible (0x100010000000800040100000000000000000000,0x10010517d555110000000000000000000000)):=⟨k 9 6 9 0xb4808db94002992408afcce8d4b871914f1791acc7ea979240a39a5fa8d38e8749d07b6d9e42af15c9d9d2743d632788cca6c5390501257a97ae13366b320ad31b8e0b⟩
def b990:PLift (Impossible (0x100010010000000800040100000000000000000000,0x10010010517d555110000000000000000000000)):=⟨k 9 4 6 0x169906359790a4f3f2⟩
def b991:PLift (Impossible (0x140000010000000800040100000000000000000000,0x11010010517d555110000000000000000000000)):=⟨k 9 6 9 0x1791205209ce4096956ab0dd81260880d325be4d564bd2d1e3c288a017224c95865505e93⟩
def b992:PLift (Impossible (0x100000010000000800040100000000000000000000,0x4011010010517d555110000000000000000000000)):=⟨k 9 6 11 0x6a7c907ee7ab310b8992f25a482a66b318ce0b858481fe4a9df57db4c797a5aa92d571188264a6461fa4ab83c139b6a715643abc9be7f2f6b⟩
def b993:PLift (Impossible (0x4000010000000800040100000000000000000000,0x10010010010517d555110000000000000000000000)):=⟨k 9 6 11 0x19204f984ed6d39e6b384d01acd7329404d93c38c8f388066449b09ae0b28ee97d5dadd6897c62d2b9a5c1e79de697fe0276b067998a7d443⟩
def b994:PLift (Impossible (0x10000000800040100000000000000000000,0x10410010010517d555110000000000000000000000)):=⟨k 9 6 9 0x7ad4d82fc1168583f4bbdba5c16e97b44324815a77af0610f597348014f375a620be9ed374fda21fac17a9c8126e334ae0b451e31e0a0835f93⟩
def b995:PLift (Impossible (0x100000001000000800040140000000000000000000,0x11010517d555110000000000000000000000)):=⟨k 9 5 8 0x44dce603c856793eec395ae76a1e748aac39615438c850d3⟩
def b996:PLift (Impossible (0x100000001000000800040100800000000000000000,0x11010517d555110040000000000000000000)):=⟨k 9 6 9 0x9de3804b8a2719a250dcef5471eb3b5aa2495ee5d0d71946d736a27c06155c56334e5e976a27997e0792a9ac0b⟩
def b997:PLift (Impossible (0x100000001000000800040100000000000000000000,0x11010517d555110040800000000000000000)):=⟨k 9 7 13 0x524009f0116b508150574ae5d2c56bb6d66b02ca3ab96005cf38481f191a63364b85116f02ac4b5c857703b5c2644bd1c53950e32542481aab0ed66f54cd0d31da4dda9c176cdfc0c8e3b4d578b9625aa992074319fac666869af784f171009c2684b613cf4b⟩
def b998:PLift (Impossible (0x4000001000000800041100000000000000000000,0x10000011010517d555110000000000000000000000)):=⟨k 9 5 8 0x25c697c5f3d8c5aacaf6b94cd73074069a5c676b54d704894c3⟩
def b999:PLift (Impossible (0x4000001000000800440100000000000000000000,0x10000011010517d555111000000000000000000000)):=⟨k 9 5 8 0xbdb9cfe6d4266b882b816961d6d359ad76f0c0b⟩
def b1000:PLift (Impossible (0x4000001000000800040100000000000000000000,0x10000011010517d555511000000000000000000000)):=⟨k 9 7 10 0x1468f2c6815d0ecda6d50a6a9cac719e115c6409920435e8cb9c651302a80b8746c90a01f638cf08ae46a9def8ae451bc58a66a15b537c900b4ad15cae5cbaa31da2b09beaad3d4034e25c935cd9c46c56e414f4b⟩
def b1001:PLift (Impossible (0x4000000001000000800041100000000000000000000,0x10400011010517d555110000000000000000000000)):=⟨k 9 5 7 0x6a1c948d76ae7c5693da0582e551555a34b⟩
def b1002:PLift (Impossible (0x4000000001000000800040100000000000000000000,0x10400011010517d555111000000000000000000000)):=⟨k 9 6 9 0xeb17a2950160b488578f2d227b0b581d0d1e9653514a9cb8a359bc2b3db8ac39bc0b4ac53a714a5150571513778091a7558a50691a6993e093744d605973⟩
def b1003:PLift (Impossible (0x100001000000800044100000000000000000000,0x410400011010517d555110000000000000000000000)):=⟨k 9 4 5 0x293ea3c8a2e688901f23⟩
def b1004:PLift (Impossible (0x100001000000800040104000000000000000000,0x410400011010517d555114000000000000000000000)):=⟨k 9 5 12 0x14d29a34820bcd1f8c1cb7dafca3aed61b8e2ad34963cd6600815aed7cc177e309ac0b⟩
def b1005:PLift (Impossible (0x101001000000800040100000000000000000000,0x410400011010517d555114004000000000000000000)):=⟨k 9 5 9 0x110a600dabca9becea99c12ea7b47b283354cb9430a89bea5cc96cb683⟩
def b1006:PLift (Impossible (0x500001000000800040100000000000000000000,0x410400111010517d555114004000000000000000000)):=⟨k 9 5 8 0x640f4c81f5412d14481594dc024f5d1a0e9227b0c150e2475b5432743⟩
def b1007:PLift (Impossible (0x100001000000800040100000000000000000000,0x410440111010517d555114004000000000000000000)):=⟨k 9 6 9 0x5251685f400b478b156b9980b7670903e93a1068a543c12d844da1e970b0ce225805553457e5969e653d0168a247e5532a52647ae86e3⟩
def b1008:PLift (Impossible (0x1000000800040100000000000000000000,0x410410011010517d555110000000000000000000000)):=⟨k 9 4 5 0x16ba7ca6f2558a44990d32a9aa0e723⟩
def b1009:PLift (Impossible (0x800040100000000000000000000,0x11110517d555110000000000000000000000)):=⟨k 9 4 6 0x179a2a179a08ce130c00a5424b⟩
def b1010:PLift (Impossible (0x100000000800045000000000000000000000,0x10517d555110100000000000000000000)):=⟨k 9 6 10 0x64d9023406960347259921f32cf105019e9453ca72b40af92b40a47a53973c28198731c82d04c17a5830099ed5a05194ab606c5bbace1224b4ea974019da54a8a8756a3⟩
def b1011:PLift (Impossible (0x100000000800041000110000000000000000,0x10517d555114100000000000000000000)):=⟨k 9 4 6 0xb35c7fa0b34fcfea51b8⟩
def b1012:PLift (Impossible (0x100000000800041000100000000000000000,0x10517d555114100010000000000000000)):=⟨k 9 6 12 0x3b2ca05e8393f3e160a8397a26c9f3dc6eb5097cdd429d6d0cd7a04c1983b78102b05091ccda27cd22d4426c20f988d75aa5852f9f9f592adf64ab5e48b744067d4a3⟩
def b1013:PLift (Impossible (0x100000000800041000000000100000000000,0x10517d555114100100000000000000000)):=⟨k 9 6 8 0x16f686ef269d668804dd4ab031c60349b3802d76e973a2bc35f2c936e29eab914a397cf552066b903e4623⟩
def b1014:PLift (Impossible (0x110000000800041000000000000000000000,0x10517d555114100100000100000000000)):=⟨k 9 6 13 0x226d96a194941afa646be45bc98a505e4eb26dc26b277f932c936e29d8dbac9475cafcfbcd1606cab74377913686559626db27c9833f4b4dda29623ea⟩
def b1015:PLift (Impossible (0x100000000800441000000000000000000000,0x1010517d555114100100000100000000000)):=⟨k 9 5 9 0x3af9eecaa8c81709f3ea82ba1b24f3eaa068b6686bf44f3e879b6b2e4c18c3⟩
def b1016:PLift (Impossible (0x100000000800041000040000000000000000,0x1010517d555514100100000100000000000)):=⟨k 9 5 9 0x2e6b906beeb49b773447e7e8d1144eb31435f1114c6ba234b⟩
def b1017:PLift (Impossible (0x100000000800041000000000000000000000,0x1010517d555514100140000100000000000)):=⟨k 9 6 10 0x4259d2e2e418a00ac0b34305549d30c2852754346734ef344597e5530e056446c53d2a1c24b314c9b016141cc06916a268df2c0af68d635c2e4db9114f2b⟩
def b1018:PLift (Impossible (0x14000000800041000000000000000000000,0x10010517d555110100000000000000000000)):=⟨k 9 6 10 0x1154c5433251a784a41f28d11164cdfa093020c152680cc9f8c29a4d0205604cad069a64f9e07759d40c4af8be5600352b8483069d65d6ad3ab0678d4b⟩
def b1019:PLift (Impossible (0x4000010000000800041000000000000000000000,0x10410517d555110100000000000000000000)):=⟨k 9 6 11 0x23265b7aa4c8b3e581364c65c8ca0bc1b261203881857b68ca0b0ac46a95075abf8714179def3420919d0dd2fb475a5e31a66a8cbce07cab64352923ab18ec16a9320af00cd2b⟩
def b1020:PLift (Impossible (0x10000000800045000000000000000000000,0x400010410517d555110100000000000000000000)):=⟨k 9 7 11 0x18a05a5fd3a00f728a3ae56e967de13a5f68eb4bc639ca0f178c599453ac398e684141364a90932ce33af2ce8913ce19e73353bfaf2ced6b354a10efda1c9edf27d4634b82d32c279a33⟩
def b1021:PLift (Impossible (0x10000000800041000000000000000000000,0x400010410517d555114100000000000000000000)):=⟨k 9 4 8 0x358219fb5ea75f5fac0768ea0b⟩
def b1022:PLift (Impossible (0x1004000000800041000000000000000000000,0x11010517d555110100000000000000000000)):=⟨k 9 6 10 0x8cb8d5dac57550605c26122dc399441c2529e0cf3aa15fc615f6439d9e53e6e38190d84e923229c300007375abc2a28098d3⟩
def b1023:PLift (Impossible (0x1000000000800041000000000000000000000,0x11410517d555110100000000000000000000)):=⟨k 9 6 10 0x204145902ec37064b42b49a75a54306aa86d03830a25a05a5725a664932c992f2992d0a515e68b40092c39a34209198d3⟩
def b1024:PLift (Impossible (0x800045000000000000000000000,0x111010517d555110100000000000000000000)):=⟨k 9 5 9 0x4642a28affa43a021eef0d8bc09a220558708931660a4973d49873d2f143ba6459833⟩
def b1025:PLift (Impossible (0x800041000000000000000000000,0x111010517d555114100000000000000000000)):=⟨k 9 6 11 0xea6405e850d02e0cf4b14c80b9cd72c23202fccc19a5eae446f0b12f0482ce16014041ccf988d959768c809d6dda3a8a010cd8a0108cf98312b⟩
def b1026:PLift (Impossible (0x11000000800040014000000000000000000,0x10517d555111100000000000000000000)):=⟨k 9 5 7 0x21ad3501135da24e34990d69a44cc98104689182373592ed4bfe1444e6b⟩
def b1027:PLift (Impossible (0x10000000800040014000000000000000000,0x110517d555111100000000000000000000)):=⟨k 9 6 8 0x19b4532596519de447a9f2606c8688d4a30445316dacf36de64b3da8cc46a908fab7c991f20341aa87e59ac54eba1f64c8a5913⟩
def b1028:PLift (Impossible (0x10000000800044010000000000000000000,0x10517d555111104000000000000000000)):=⟨k 9 7 11 0x179bc95667dcdea84cf3454a689de55147c82d73b9e134643ac6368cd13e5e68113b5eac188374b99106cd705e97d37aa79b489b05d4889279a3305b0525c8d1b541da5fb8938bb4cd29623⟩
def b1029:PLift (Impossible (0x14000000800040010000000000000000000,0x10517d555115104000000000000000000)):=⟨k 9 5 9 0x3d3a1e9191dcdeac2f736798ad4a68ad5b3b4804449f8f8bb4c3169d3e369ab47cd4b⟩
def b1030:PLift (Impossible (0x110000000800040010000000000000000000,0x410517d555115104000000000000000000)):=⟨k 9 5 8 0x8682d766e34863b2b7a928eccb6f975696e3c6c34fbf64eaa91ea12f4b2da9471db3⟩
def b1031:PLift (Impossible (0x10000000800040010000000000000000000,0x10410517d555115104000000000000000000)):=⟨k 9 6 8 0x192a5048def2147a767db60fa0f5a5fa58801c64b51bbb2b33ceaecf082e46c36082bd0d2c96b8e4b⟩
def b1032:PLift (Impossible (0x800040014000100000000000000,0x1010517d555111100000000000000000000)):=⟨k 9 5 8 0x4482c904f4a66bd2bd2422e20c9a2749ce4284f35102ce6b⟩
def b1033:PLift (Impossible (0x800040014000000000000000000,0x1010517d555111100000100000000000000)):=⟨k 9 7 11 0x252c480025784e32101993e562352493594d2fde0af49009f64abba40278e1324e66b9c485804924d7d4fb334ca65c083348b88464d651becd9fb39dc478fa9c8d76e05da64cd7b24d26041db2460045da2594d920b39af4b⟩
def b1034:PLift (Impossible (0x800044010000000000000000000,0x1010517d555111104000000000000000000)):=⟨k 9 6 12 0x5946e5c1109c6ce7454204be5a20398b0f986d100cdf69304bf22494d1264d123b4284cf49aedb516735e9709b4f00e78933b5e2e4b5464f80963b404d723⟩
def b1035:PLift (Impossible (0x800040010110000000000000000,0x1010517d555115104000000000000000000)):=⟨k 9 6 11 0x1ee9938502aebdf44b6dbed263815a2cc6b7e4b64e68827b85ac66b81eef0df63b3b651380972588⟩
def b1036:PLift (Impossible (0x800040010100100000000000000,0x1010517d555115104010000000000000000)):=⟨k 9 5 8 0x16d19af445dd997066e5527d83df26c25ca44b296b9188⟩
def b1037:PLift (Impossible (0x800040010100000000000000000,0x1010517d555115104010100000000000000)):=⟨k 9 6 12 0x86f64b99d365ef927188ecdc62ca3344810b988ec93671f5347a84f7031912147075d4d15e20e9abc160012c28b231b1ee956a20109b75322659d4936ea6b5c3004723⟩
def b1038:PLift (Impossible (0x800040010000100000000000000,0x1010517d555115104100000000000000000)):=⟨k 9 6 13 0x2c82daa6731ccd32bc5a24509b073c2ee6db8cecc16e7119c4db65117b80ead2fb680b2c45cb9d8d95b19626a4c28048c4b05e2e64e115e922432313ea74e3179da58b13f36c80e64a2416623⟩
def b1039:PLift (Impossible (0x800040010000000000000000000,0x1010517d555115104100100000000000000)):=⟨k 9 6 9 0xab02fce72e2e6ceb9aae4771d2e2e6ceb9aaf848c198f7780a82d620012e6b0269689161464cd57c65d03349ba5a26048d722c06ee9d2ed5ce4c16113b6623⟩
def b1040:PLift (Impossible (0x4000000800040000000000000000000000,0x10517d555111110000000000000000000)):=⟨k 9 6 11 0x3150879f175b5c85f54dd4112c92d484b925615ea606844a6ebf45a1ae11a9933592e6895db28699f090adcbc604d121c35326899a6843e74b2972c66996335098d3⟩
def b1041:PLift (Impossible (0x100000000800040000000000000000000000,0x410517d555111110000000000000000000)):=⟨k 9 6 10 0x75a7371204ca1222ddc6f144f266517394813299204f1826d98d247889e041a6961dd9226ce3⟩
def b1042:PLift (Impossible (0x800044000000000000000000000,0x10410517d555111110000000000000000000)):=⟨k 9 6 9 0xb8edac28f0a82b19aa0cb4acf69d0f1726557957a596d13c982c2e72b3caa4678497f922723⟩
def b1043:PLift (Impossible (0x4000000000000800040000000000000000000000,0x10410517d555115110000000000000000000)):=⟨k 9 6 11 0x9562ff9dac5589c4c28ffe17e02608962342bc68ea00927f9a4c02173ecb9e1495fcd5045f9526dcad13071fe7b404dc7e3⟩
def b1044:PLift (Impossible (0x800040000000000000000000000,0x400010410517d555115110000000000000000000)):=⟨k 9 6 9 0x3557334cc94741a0932326c3d5723212db335cd4c985609b572dc0215a8fe69e4f9a5319afaa64c7355d0cf204f5547e3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 116 (s 88 (s 132 (s 134 (s 127 b0.down (s 145 b1.down b2.down)) (s 94 (s 117 b3.down (s 131 b4.down (s 68 (s 150 b5.down b6.down) (s 54 b7.down (s 61 b8.down (s 75 b9.down b10.down)))))) (s 74 (s 78 b11.down (s 118 b12.down b13.down)) (s 84 (s 118 b14.down b15.down) (s 54 b16.down (s 154 b17.down b18.down)))))) (s 138 (s 84 (s 123 b19.down (s 105 b20.down (s 150 b21.down b22.down))) (s 74 (s 70 b23.down (s 136 b24.down (s 59 b25.down (s 147 b26.down b27.down)))) (s 134 (s 79 b28.down (s 99 b29.down b30.down)) (s 99 (s 154 b31.down (s 164 b32.down b33.down)) (s 109 b34.down (s 79 b35.down (s 119 b36.down b37.down))))))) (s 123 (s 134 (s 150 b38.down (s 162 b39.down b40.down)) (s 150 b41.down (s 122 b42.down (s 146 b43.down b44.down)))) (s 129 (s 150 (s 128 b45.down (s 148 b46.down (s 153 b47.down (s 143 b48.down (s 158 b49.down b50.down))))) (s 180 (s 122 b51.down (s 130 b52.down (s 128 b53.down b54.down))) (s 156 (s 130 b55.down b56.down) (s 174 (s 105 b57.down (s 141 b58.down (s 78 b59.down (s 87 b60.down b61.down)))) (s 78 b62.down (s 105 b63.down b64.down)))))) (s 135 (s 109 b65.down (s 119 b66.down (s 99 b67.down (s 94 b68.down b69.down)))) (s 117 (s 122 b70.down (s 130 b71.down b72.down)) (s 105 (s 150 b73.down b74.down) b75.down))))))) (s 93 (s 94 (s 80 (s 71 b76.down (s 127 b77.down (s 99 b78.down b79.down))) (s 76 (s 136 b80.down (s 128 b81.down (s 56 b82.down (s 48 b83.down b84.down)))) (s 84 (s 71 b85.down b86.down) (s 60 b87.down (s 68 (s 136 b88.down (s 128 b89.down (s 144 b90.down (s 56 b91.down b92.down)))) (s 56 b93.down b94.down)))))) (s 82 (s 84 (s 126 b95.down (s 118 b96.down b97.down)) (s 119 b98.down (s 109 (s 126 b99.down b100.down) (s 89 b101.down (s 129 b102.down b103.down))))) (s 76 (s 118 (s 115 b104.down (s 133 b105.down (s 106 b106.down b107.down))) (s 106 b108.down (s 115 (s 126 b109.down b110.down) (s 112 (s 126 b111.down b112.down) (s 109 (s 126 b113.down b114.down) (s 91 b115.down b116.down)))))) (s 85 (s 112 b117.down (s 130 b118.down (s 106 b119.down (s 118 b120.down b121.down)))) (s 91 (s 84 b122.down (s 74 b123.down (s 119 b124.down b125.down))) (s 97 (s 84 b126.down (s 74 b127.down (s 81 b128.down (s 75 b129.down b130.down)))) (s 67 (s 112 b131.down (s 106 b132.down b133.down)) b134.down))))))) (s 123 (s 97 (s 68 (s 119 b135.down (s 129 b136.down (s 99 b137.down (s 89 b138.down b139.down)))) (s 63 (s 127 b140.down (s 99 b141.down (s 92 b142.down b143.down))) (s 53 (s 145 b144.down (s 133 b145.down (s 129 b146.down b147.down))) (s 48 (s 61 b148.down (s 75 b149.down b150.down)) (s 58 (s 75 b151.down b152.down) b153.down))))) (s 94 (s 85 (s 84 b154.down (s 75 b155.down b156.down)) (s 89 (s 127 b157.down b158.down) (s 101 b159.down (s 77 b160.down b161.down)))) (s 100 (s 129 b162.down (s 79 b163.down (s 119 b164.down (s 99 b165.down (s 89 b166.down b167.down))))) (s 106 (s 101 b168.down b169.down) (s 112 (s 95 b170.down (s 99 b171.down b172.down)) (s 127 b173.down (s 118 (s 85 b174.down b175.down) (s 82 b176.down b177.down)))))))) (s 83 (s 129 (s 94 (s 128 b178.down (s 148 b179.down (s 158 b180.down (s 143 b181.down b182.down)))) (s 100 (s 128 b183.down (s 138 b184.down (s 133 b185.down b186.down))) (s 91 b187.down (s 82 b188.down b189.down)))) (s 117 (s 94 (s 128 b190.down (s 80 b191.down b192.down)) b193.down) (s 105 (s 133 b194.down (s 121 b195.down (s 119 b196.down b197.down))) (s 135 (s 133 b198.down (s 101 b199.down b200.down)) (s 126 b201.down (s 99 (s 137 b202.down (s 119 b203.down b204.down)) (s 92 b205.down b206.down))))))) (s 78 (s 94 (s 117 b207.down (s 129 (s 128 b208.down (s 133 b209.down (s 143 b210.down b211.down))) (s 132 b212.down (s 126 b213.down (s 135 b214.down b215.down))))) (s 112 (s 105 (s 144 b216.down b217.down) (s 99 b218.down b219.down)) (s 80 b220.down (s 128 (s 100 b221.down (s 106 b222.down b223.down)) (s 72 (s 118 b224.down (s 106 b225.down (s 100 b226.down b227.down))) (s 56 (s 144 b228.down (s 152 b229.down (s 160 b230.down b231.down))) (s 48 (s 144 b232.down b233.down) (s 144 (s 32 b234.down b235.down) b236.down)))))))) (s 118 (s 135 (s 105 (s 133 b237.down b238.down) (s 133 b239.down (s 89 b240.down (s 137 b241.down b242.down)))) (s 105 (s 133 b243.down (s 137 b244.down (s 121 b245.down (s 119 b246.down b247.down)))) (s 99 (s 121 (s 138 b248.down b249.down) (s 109 b250.down b251.down)) (s 126 (s 141 (s 92 b252.down b253.down) b254.down) (s 87 b255.down (s 81 b256.down (s 75 b257.down (s 147 b258.down (s 141 b259.down b260.down))))))))) (s 68 (s 138 (s 106 b261.down (s 100 b262.down (s 82 b263.down b264.down))) (s 133 (s 126 b265.down (s 132 b266.down (s 135 b267.down (s 117 b268.down b269.down)))) (s 128 (s 106 b270.down (s 130 b271.down (s 126 b272.down (s 150 b273.down b274.down)))) (s 126 b275.down (s 130 b276.down (s 132 b277.down (s 129 b278.down b279.down))))))) (s 128 (s 63 (s 105 b280.down (s 99 b281.down (s 126 b282.down (s 135 b283.down (s 132 b284.down (s 150 b285.down b286.down)))))) (s 58 (s 94 b287.down (s 126 b288.down (s 110 b289.down (s 150 b290.down (s 134 b291.down b292.down))))) (s 94 b293.down (s 70 b294.down (s 82 b295.down (s 76 b296.down b297.down)))))) (s 133 (s 58 (s 105 b298.down (s 132 b299.down (s 129 (s 141 b300.down b301.down) (s 117 b302.down (s 135 b303.down b304.down))))) (s 105 b305.down (s 132 b306.down (s 135 b307.down (s 126 b308.down (s 87 b309.down b310.down)))))) (s 100 b311.down (s 82 b312.down (s 106 b313.down (s 70 b314.down b315.down))))))))))))) (s 112 (s 129 (s 126 (s 128 (s 137 b316.down (s 81 b317.down (s 74 b318.down b319.down))) (s 93 b320.down (s 103 (s 122 b321.down (s 86 b322.down b323.down)) (s 83 b324.down (s 133 b325.down (s 78 b326.down b327.down)))))) (s 122 (s 131 b328.down (s 121 b329.down (s 141 (s 91 b330.down (s 86 b331.down (s 81 b332.down b333.down))) (s 91 b334.down b335.down)))) (s 128 (s 150 b336.down (s 138 b337.down (s 142 (s 132 b338.down b339.down) (s 158 b340.down b341.down)))) (s 138 (s 121 (s 140 b342.down b343.down) (s 131 b344.down (s 91 b345.down (s 106 b346.down (s 136 b347.down b348.down))))) (s 130 (s 106 b349.down (s 136 b350.down (s 91 b351.down (s 141 b352.down b353.down)))) (s 142 (s 121 b354.down (s 123 (s 106 b355.down b356.down) (s 119 b357.down (s 115 b358.down b359.down)))) (s 132 (s 110 b360.down b361.down) (s 136 (s 98 b362.down (s 110 b363.down b364.down)) (s 106 b365.down (s 150 (s 121 b366.down b367.down) (s 110 b368.down b369.down))))))))))) (s 126 (s 109 (s 80 b370.down (s 86 (s 93 b371.down b372.down) (s 74 b373.down (s 62 b374.down (s 122 b375.down b376.down))))) (s 94 (s 74 b377.down (s 80 b378.down b379.down)) (s 99 (s 121 b380.down (s 137 b381.down (s 93 b382.down (s 97 b383.down (s 133 b384.down b385.down))))) (s 89 (s 93 b386.down (s 103 b387.down (s 123 b388.down (s 83 b389.down (s 78 b390.down b391.down))))) (s 84 (s 93 b392.down (s 103 b393.down b394.down)) (s 74 (s 149 b395.down (s 139 b396.down b397.down)) (s 79 (s 144 b398.down (s 154 b399.down b400.down)) (s 139 b401.down b402.down)))))))) (s 132 (s 128 (s 154 b403.down (s 119 b404.down (s 139 b405.down b406.down))) (s 98 (s 121 b407.down (s 125 b408.down (s 127 b409.down (s 119 b410.down b411.down)))) (s 110 (s 125 b412.down (s 123 b413.down (s 127 b414.down (s 118 b415.down b416.down)))) (s 140 (s 138 b417.down (s 118 b418.down b419.down)) (s 86 (s 118 b420.down b421.down) (s 146 (s 74 b422.down (s 56 b423.down (s 80 b424.down b425.down))) (s 74 b426.down b427.down))))))) (s 123 (s 138 (s 106 b428.down (s 136 b429.down (s 121 b430.down (s 131 b431.down (s 81 b432.down b433.down))))) (s 84 (s 128 b434.down (s 122 b435.down (s 136 (s 152 b436.down b437.down) (s 118 b438.down b439.down)))) (s 144 (s 93 b440.down (s 147 b441.down (s 66 b442.down (s 75 b443.down b444.down)))) (s 150 (s 94 b445.down (s 154 b446.down (s 164 b447.down (s 99 b448.down (s 119 b449.down (s 109 b450.down b451.down)))))) (s 180 (s 136 b452.down (s 130 b453.down (s 128 b454.down b455.down))) (s 168 (s 148 b456.down (s 92 b457.down (s 100 b458.down (s 164 b459.down b460.down)))) (s 174 (s 60 b461.down (s 48 (s 94 b462.down (s 136 b463.down b464.down)) (s 36 (s 148 b465.down (s 136 b466.down b467.down)) (s 192 b468.down b469.down)))) (s 94 b470.down (s 154 b471.down (s 74 b472.down (s 164 b473.down b474.down))))))))))) (s 135 (s 119 (s 138 b475.down b476.down) (s 125 (s 109 b477.down (s 94 b478.down (s 84 b479.down b480.down))) (s 122 (s 99 b481.down (s 94 b482.down b483.down)) (s 127 b484.down (s 118 (s 131 b485.down b486.down) b487.down))))) (s 105 (s 138 (s 121 b488.down b489.down) (s 144 b490.down (s 150 b491.down (s 147 b492.down (s 93 b493.down (s 84 b494.down b495.down)))))) (s 99 (s 144 b496.down (s 138 (s 121 b497.down b498.down) (s 121 b499.down b500.down))) (s 122 b501.down b502.down)))))))) (s 100 (s 122 (s 88 (s 129 b503.down (s 132 b504.down (s 135 b505.down (s 123 b506.down b507.down)))) (s 128 (s 129 b508.down (s 139 b509.down (s 99 b510.down (s 119 b511.down (s 94 b512.down b513.down))))) (s 136 (s 123 (s 134 b514.down (s 99 b515.down b516.down)) (s 98 b517.down (s 103 b518.down (s 68 b519.down b520.down)))) (s 152 (s 68 (s 72 b521.down (s 64 b522.down (s 40 b523.down b524.down))) (s 98 (s 64 b525.down b526.down) (s 83 (s 86 b527.down b528.down) (s 103 b529.down (s 118 b530.down b531.down))))) (s 160 (s 48 (s 123 b532.down (s 109 b533.down b534.down)) (s 72 (s 123 b535.down b536.down) (s 64 (s 68 b537.down b538.down) (s 74 b539.down (s 94 b540.down (s 134 b541.down b542.down)))))) (s 168 (s 132 b543.down (s 140 (s 72 b544.down (s 64 b545.down b546.down)) (s 148 b547.down b548.down))) (s 176 (s 132 b549.down (s 148 b550.down b551.down)) (s 72 (s 132 b552.down (s 140 b553.down (s 148 b554.down b555.down))) (s 132 b556.down (s 156 b557.down b558.down)))))))))) (s 118 (s 128 (s 126 b559.down (s 117 b560.down (s 135 b561.down (s 105 b562.down (s 99 b563.down b564.down))))) (s 152 (s 123 (s 66 b565.down b566.down) (s 117 b567.down (s 132 (s 133 b568.down b569.down) b570.down))) (s 144 (s 140 (s 72 b571.down b572.down) (s 134 b573.down (s 98 b574.down (s 86 b575.down b576.down)))) (s 88 b577.down (s 160 (s 134 b578.down (s 74 b579.down (s 92 b580.down b581.down))) (s 72 (s 140 b582.down b583.down) (s 168 (s 140 (s 56 b584.down b585.down) b586.down) (s 176 (s 132 b587.down b588.down) b589.down)))))))) (s 128 (s 115 (s 117 b590.down (s 129 b591.down (s 105 b592.down (s 135 b593.down (s 126 b594.down b595.down))))) (s 117 (s 129 b596.down (s 119 (s 126 b597.down b598.down) (s 99 b599.down (s 94 b600.down (s 89 b601.down b602.down))))) (s 119 (s 126 b603.down (s 129 b604.down (s 132 b605.down (s 135 b606.down b607.down)))) (s 129 b608.down (s 99 b609.down (s 132 b610.down (s 126 b611.down b612.down))))))) (s 130 (s 117 (s 88 b613.down (s 136 b614.down (s 152 b615.down (s 168 b616.down b617.down)))) (s 121 (s 144 b618.down (s 136 b619.down (s 88 b620.down (s 168 b621.down b622.down)))) (s 119 (s 123 b623.down b624.down) b625.down))) (s 126 (s 123 (s 136 b626.down (s 144 b627.down (s 160 b628.down b629.down))) (s 117 (s 136 b630.down (s 160 b631.down b632.down)) (s 119 (s 98 b633.down (s 103 b634.down b635.down)) (s 115 (s 144 b636.down (s 136 b637.down (s 160 b638.down (s 132 b639.down b640.down)))) (s 98 b641.down (s 68 (s 64 b642.down b643.down) (s 92 b644.down (s 86 b645.down (s 140 b646.down b647.down))))))))) (s 132 b648.down (s 134 b649.down b650.down))))))) (s 122 (s 88 (s 132 (s 94 (s 76 b651.down (s 136 b652.down (s 146 b653.down b654.down))) (s 98 b655.down b656.down)) (s 148 (s 98 b657.down (s 110 b658.down (s 129 b659.down b660.down))) (s 136 (s 138 b661.down (s 117 b662.down (s 123 b663.down b664.down))) (s 144 (s 76 b665.down (s 146 b666.down (s 66 b667.down b668.down))) (s 128 b669.down (s 94 b670.down (s 110 b671.down b672.down))))))) (s 84 (s 94 (s 128 b673.down (s 144 b674.down (s 136 b675.down b676.down))) (s 98 (s 76 b677.down b678.down) (s 118 (s 128 b679.down (s 144 (s 76 b680.down b681.down) (s 136 (s 74 b682.down (s 80 b683.down (s 68 b684.down b685.down))) b686.down))) b687.down))) (s 128 (s 76 (s 94 (s 132 b688.down (s 144 b689.down (s 156 b690.down b691.down))) b692.down) (s 68 (s 94 (s 126 b693.down (s 136 b694.down b695.down)) b696.down) (s 80 b697.down (s 94 (s 132 b698.down b699.down) b700.down)))) (s 80 (s 132 (s 94 b701.down b702.down) (s 140 (s 94 b703.down b704.down) (s 98 b705.down (s 118 b706.down b707.down)))) (s 132 (s 76 (s 98 b708.down (s 118 (s 144 b709.down (s 136 b710.down b711.down)) (s 110 b712.down b713.down))) (s 94 (s 68 b714.down (s 78 b715.down b716.down)) b717.down)) (s 98 b718.down (s 123 b719.down (s 118 b720.down b721.down)))))))) (s 106 (s 128 (s 123 (s 119 b722.down (s 110 b723.down b724.down)) (s 119 (s 129 b725.down (s 135 b726.down b727.down)) (s 118 (s 99 b728.down (s 135 b729.down b730.down)) (s 121 (s 99 b731.down (s 129 (s 88 b732.down (s 81 b733.down b734.down)) b735.down)) (s 115 (s 129 b736.down (s 135 b737.down b738.down)) b739.down))))) (s 132 (s 88 (s 146 b740.down (s 152 b741.down (s 140 b742.down b743.down))) (s 72 (s 118 b744.down (s 121 b745.down (s 115 b746.down b747.down))) (s 76 (s 144 b748.down (s 64 b749.down (s 56 b750.down b751.down))) (s 92 (s 144 b752.down (s 64 b753.down (s 136 b754.down (s 152 b755.down b756.down)))) (s 136 b757.down (s 144 b758.down (s 152 b759.down (s 64 b760.down b761.down)))))))) (s 88 (s 140 (s 118 b762.down (s 117 b763.down b764.down)) (s 144 b765.down (s 148 b766.down (s 84 b767.down b768.down)))) (s 136 (s 84 (s 123 (s 86 b769.down (s 80 b770.down b771.down)) (s 118 b772.down (s 117 b773.down b774.down))) (s 80 (s 123 b775.down b776.down) (s 123 b777.down (s 118 b778.down b779.down)))) (s 140 (s 80 (s 118 b780.down b781.down) (s 84 (s 118 b782.down b783.down) (s 144 b784.down (s 129 b785.down b786.down)))) (s 144 (s 92 b787.down (s 118 b788.down b789.down)) (s 152 (s 130 b790.down b791.down) b792.down))))))) (s 110 (s 88 (s 136 (s 129 b793.down (s 117 b794.down b795.down)) (s 128 (s 76 b796.down (s 156 b797.down (s 56 b798.down b799.down))) (s 148 (s 140 b800.down (s 138 b801.down b802.down)) (s 144 (s 118 b803.down b804.down) (s 117 b805.down (s 123 b806.down b807.down)))))) (s 128 (s 76 (s 123 b808.down (s 126 b809.down (s 132 b810.down (s 129 b811.down b812.down)))) (s 84 (s 118 b813.down (s 94 b814.down b815.down)) (s 72 (s 136 b816.down b817.down) (s 68 (s 94 b818.down b819.down) b820.down)))) (s 136 (s 76 (s 118 b821.down (s 98 b822.down b823.down)) (s 92 (s 82 b824.down (s 118 b825.down (s 58 b826.down b827.down))) (s 80 (s 132 b828.down (s 148 b829.down b830.down)) b831.down))) (s 132 (s 94 (s 76 b832.down (s 72 b833.down b834.down)) (s 118 (s 80 b835.down (s 72 b836.down (s 76 b837.down b838.down))) (s 142 b839.down (s 148 b840.down b841.down)))) (s 140 (s 92 b842.down (s 118 b843.down (s 94 b844.down b845.down))) (s 144 (s 92 b846.down b847.down) b848.down)))))) (s 98 (s 128 (s 118 (s 144 b849.down (s 84 b850.down b851.down)) (s 115 (s 126 b852.down b853.down) (s 117 b854.down (s 119 b855.down (s 131 b856.down b857.down))))) (s 126 (s 92 (s 118 b858.down (s 117 b859.down (s 115 b860.down b861.down))) (s 132 (s 80 b862.down b863.down) (s 136 (s 80 b864.down (s 84 (s 152 b865.down (s 138 b866.down b867.down)) b868.down)) b869.down))) (s 92 (s 132 b870.down b871.down) (s 132 (s 84 b872.down (s 80 b873.down (s 88 (s 75 b874.down b875.down) (s 72 b876.down b877.down)))) (s 136 (s 135 b878.down (s 123 b879.down b880.down)) (s 88 b881.down b882.down)))))) (s 92 (s 128 (s 126 b883.down (s 135 b884.down b885.down)) (s 136 (s 134 b886.down (s 84 (s 158 b887.down (s 140 b888.down (s 170 b889.down b890.down))) (s 74 (s 119 b891.down b892.down) (s 54 b893.down (s 64 (s 138 b894.down (s 75 b895.down (s 147 b896.down b897.down))) (s 164 (s 24 b898.down b899.down) b900.down)))))) (s 152 (s 126 b901.down (s 123 b902.down (s 132 (s 80 b903.down (s 86 b904.down b905.down)) b906.down))) (s 132 (s 80 b907.down (s 72 b908.down (s 64 (s 101 b909.down b910.down) (s 56 b911.down b912.down)))) (s 140 (s 80 b913.down (s 72 b914.down (s 160 b915.down (s 64 (s 168 b916.down b917.down) b918.down)))) (s 126 b919.down (s 80 b920.down (s 135 b921.down b922.down)))))))) (s 128 (s 126 (s 84 b923.down (s 80 b924.down (s 72 (s 74 b925.down b926.down) (s 76 (s 74 b927.down b928.down) (s 99 b929.down b930.down))))) (s 132 (s 156 (s 84 b931.down (s 88 b932.down b933.down)) (s 66 (s 141 b934.down b935.down) (s 76 (s 101 b936.down b937.down) (s 176 b938.down (s 56 b939.down b940.down))))) (s 135 (s 131 b941.down (s 136 b942.down (s 141 (s 162 b943.down b944.down) b945.down))) (s 117 (s 134 b946.down (s 154 b947.down (s 99 b948.down b949.down))) (s 105 (s 89 b950.down (s 152 b951.down (s 145 b952.down b953.down))) (s 144 b954.down b955.down)))))) (s 88 (s 140 (s 80 b956.down (s 68 (s 91 b957.down (s 135 b958.down b959.down)) (s 50 (s 76 b960.down b961.down) (s 56 (s 132 b962.down (s 135 b963.down (s 138 b964.down b965.down))) b966.down)))) (s 80 (s 132 b967.down b968.down) (s 152 (s 132 (s 68 b969.down b970.down) b971.down) (s 134 (s 132 b972.down (s 136 b973.down b974.down)) (s 158 (s 132 b975.down b976.down) b977.down))))) (s 80 (s 140 (s 141 (s 132 b978.down (s 82 b979.down (s 152 b980.down b981.down))) (s 127 b982.down (s 148 (s 138 b983.down b984.down) (s 78 b985.down (s 155 b986.down (s 71 b987.down b988.down)))))) (s 136 (s 152 b989.down (s 164 (s 148 b990.down (s 162 b991.down b992.down)) (s 158 b993.down b994.down))) (s 132 (s 164 (s 78 b995.down (s 71 b996.down b997.down)) (s 158 (s 84 b998.down (s 94 b999.down b1000.down)) (s 170 (s 84 b1001.down b1002.down) (s 152 (s 86 b1003.down (s 74 b1004.down (s 144 b1005.down (s 154 b1006.down b1007.down)))) b1008.down)))) b1009.down))) (s 84 (s 140 (s 86 b1010.down (s 68 (s 64 b1011.down b1012.down) (s 44 b1013.down (s 136 b1014.down (s 94 b1015.down (s 66 b1016.down b1017.down)))))) (s 136 (s 134 b1018.down (s 158 b1019.down (s 86 b1020.down b1021.down))) (s 144 (s 134 b1022.down b1023.down) (s 86 b1024.down b1025.down)))) (s 76 (s 136 (s 74 (s 132 b1026.down b1027.down) (s 86 b1028.down (s 134 b1029.down (s 140 b1030.down b1031.down)))) (s 74 (s 56 b1032.down b1033.down) (s 86 b1034.down (s 68 (s 64 b1035.down (s 56 b1036.down b1037.down)) (s 56 b1038.down b1039.down))))) (s 134 b1040.down (s 140 b1041.down (s 86 b1042.down (s 158 b1043.down b1044.down)))))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H3 :=
  OMA.AP216.finish OMA.AP216.closed_root
