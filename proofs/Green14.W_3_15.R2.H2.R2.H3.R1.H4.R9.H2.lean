import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- Each conjunct has its own starting masks and independent search tree.
-- Two reds in a triple force blue. Fourteen blues in a progression of
-- length fifteen force red. Both colors are tested at undecided splits.
-- The packed checker is adapted from the source above.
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




end OMA.AP216
namespace OMA.AP216.Cube0
def initR : Nat := 0x1000800000040000000000000000000
def initB : Nat := 0x42c544044400000000000000000000
def palCh0 : Nat := 0xadc0a5b4aeb8b0358aa7301c579db2b63ca3a86c6422201a7aa48c2ca6322eac607f9c2a5893943f96428289a036507b28378041484b55954d983a3e90977d3b7347389e34914399705d3d404667535f748d5c4569757e4a778e849a8f494c519244864f54877c6561596d8381795b8b
def palNc0 : Nat := 0xb8b4a8262fbaa11a302db63cabae22477aaca6b09fb24b3d7f6c93a48a952aa72e963641289caa378257978d48945d38324d899e73993b6443502c608c3f98917540496955343a7b907d77a087468f538054454258817e4465704f3e8674595f514a7983925c9a84678e7c4c6d615b8b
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=false→c 110=false→c 78=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h110 h78 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 78 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h78
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 90 ∨ i.val = 86 ∨ i.val = 82 ∨ i.val = 110 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h90
    · exact h86
    · exact h82
    · exact h110
def b0:PLift (Impossible (0x1140800010040000000000000000000,0x42c544044400000000000000000000)):=⟨k 9 6 8 0x15213d1d18eb400a798a66fd563cf3c1eb3deaa078ae4da5200dc6835480f89b2069941af3⟩
def b1:PLift (Impossible (0x1040800010050000000000000000000,0x52c544044400000000000000000000)):=⟨k 9 6 9 0x434768b37a47005e335c600a1677ce56aab3d4e426717035d8544c0a62b64238cd92330743⟩
def b2:PLift (Impossible (0x1040800010240000000000000000000,0x52c544044410000000000000000000)):=⟨k 9 5 7 0xcb45bbd3a485f314a8b3d94a60634d565719d846aa06ab82cb8c9aeee6108743⟩
def b3:PLift (Impossible (0x1040800010040040000000000000000,0x52c544044610000000000000000000)):=⟨k 9 4 6 0x3a92ed38f8a3690f948464c61543⟩
def b4:PLift (Impossible (0x1040800010040800000000000000000,0x52c544044610040000000000000000)):=⟨k 9 5 6 0xaf2816749cdde544671b4c1d1c78f540dbe643⟩
def b5:PLift (Impossible (0x1040800010040000000000000000000,0x52c544044610840000000000000000)):=⟨k 9 5 8 0x4a5c12bde4b7cd5589650386ab67ecb531a679b221d9203cf1b2eae8623⟩
def b6:PLift (Impossible (0x1040800180050000000000000000000,0x42c544054400000000000000000000)):=⟨k 9 4 5 0x1516971b9d65a8f992b13⟩
def b7:PLift (Impossible (0x1040800100050000000000000000000,0x42c5440d4400000000000000000000)):=⟨k 9 6 9 0x29059ac20e7cb4c620d70aa349aa47443f4fad138a292a6813a8eb25b83947854eb2ecfc2332e68b7d64643429ca99663⟩
def b8:PLift (Impossible (0x1050800100040000000000000000000,0x42c544054410000000000000000000)):=⟨k 9 6 8 0x42d6ae9348e54a4e154fe52a454d76475f65abc628f345b22af06aa1dff38329b871acc8d3704733cb11a804145623⟩
def b9:PLift (Impossible (0x1040800100040000000000000000000,0x43c544054410000000000000000000)):=⟨k 9 6 10 0x159852e609578a0a8e08cc69df1c6221ae478672a548e5087590cb6c5e2a41b91cc46bcf10185c8e60a9598116a9e62c846a3⟩
def b10:PLift (Impossible (0x1040800000040008000000000000000,0x42c544154400000000000000000000)):=⟨k 9 5 9 0x62e75c9d0562b64239ce652bc258664758cd70a08f418821aa89f0980480b⟩
def b11:PLift (Impossible (0x8001040800000040000000000000000000,0x42c544154400008000000000000000)):=⟨k 9 6 10 0xc5ceb9153ac2b44ed2918738a85623a5827184036964ba5f2d8e647592d420cd22c96f9a0c410d120a00b⟩
def b12:PLift (Impossible (0x1040800000040000000200000000000,0x800042c544154400008000000000000000)):=⟨k 9 5 9 0xa57004148983c542b9ca8e188ed51b816139ce0cd4925cf1318ab8ceb12⟩
def b13:PLift (Impossible (0x1040800000040000000000000000000,0x800042c544154400008000200000000000)):=⟨k 9 5 7 0x51520759ad30040b7862312353535ae6a5ea636a0c491992aa88c0887178425b⟩
def b14:PLift (Impossible (0x405000801000040000000000000000000,0x46c544044400000000000000000000)):=⟨k 9 6 9 0x1cb9d52f421c2f90d1a8b36a67b6b254659291cab4bf242d1518e706c2d625e28c2e127c96bb488c840d92edfc8e6a2359f344598e51bc5613d21683⟩
def b15:PLift (Impossible (0x5010801000040000000000000000000,0x40046c544044400000000000000000000)):=⟨k 9 6 11 0x9a0bd304bf06b850a63b5339a7dd069b4698473ceacc2e085ee6cba8a8abc73ce4b85c2ad61cc52caacc5247a10f3e19b56b65611cc2dcb⟩
def b16:PLift (Impossible (0x5000801010040000000000000000000,0x40047c544044400000000000000000000)):=⟨k 9 6 8 0x9355892f910c0639000d53a2748083c8cb982689e9d5e9bac73041aa76a02461ce79ae43881c00d73c86c3⟩
def b17:PLift (Impossible (0x5000801000040000000000000000000,0x40047c544054400000000000000000000)):=⟨k 9 6 8 0x25dc852b900a08438f72270732e7e56435ccae96e3618239c50201c2b0dc67b6799ed2e683⟩
def b18:PLift (Impossible (0x5010800010040000000000000000000,0x46c545044400000000000000000000)):=⟨k 9 5 8 0x4bc1fb925c98b01b77d130bcfba8291764c3883⟩
def b19:PLift (Impossible (0x5010800000040000000000000000000,0x46c545054400000000000000000000)):=⟨k 9 6 9 0x852cc2a9f80eb0acf2d7e3058011b2ed35e5459c1841590c563b8523721acb0582cd1d6208697d6d25c1e4c951529199168305c205c28e64762dcb⟩
def b20:PLift (Impossible (0x405001802000040000000000000000000,0x47c545044400000000000000000000)):=⟨k 9 4 4 0x1145ab44ab0da202b⟩
def b21:PLift (Impossible (0x5001802000040000000000000000000,0x40047c545044400000000000000000000)):=⟨k 9 6 11 0xd5713dfd3e028060855164ab5824af7252e1cf492a57600694db35dc083403cf45abc552c22ae950833506ca02c694e5b2e1056c3⟩
def b22:PLift (Impossible (0x5001880000040000000000000000000,0x47c547044400000000000000000000)):=⟨k 9 6 9 0x569d3c2de8a8a8b76924c46ad4b11a26941ad29f640588d024865a812846ad20c1a53c406ae926b4a61e2bcc2b⟩
def b23:PLift (Impossible (0x5001800000040000000000000000000,0x47c5c7044400000000000000000000)):=⟨k 9 5 7 0x1b64906d02b654b65c16952ceb11aa40291a56bda02d13c7ad014f3⟩
def b24:PLift (Impossible (0x5000800000040000000000000000000,0x47d545044400000000000000000000)):=⟨k 9 5 11 0x8685116e5345b24f72bc1ac2f148de6344ab59a1c0bd4681620ebcb9488e1b4d00c1cb⟩
def b25:PLift (Impossible (0x40001000810000844000000000000000000,0x446c544044400000000000000000000)):=⟨k 9 2 3 0x16f9097⟩
def b26:PLift (Impossible (0x40001100810000044000000000000000000,0x446c544044c00000000000000000000)):=⟨k 9 3 4 0x228b1314d1f69ab⟩
def b27:PLift (Impossible (0x4040001000810000044000000000000000000,0x456c544044c00000000000000000000)):=⟨k 9 5 7 0x567380dd1227daf09cd55290306fbe79aa743⟩
def b28:PLift (Impossible (0x40001000810000044000000000000000000,0x400000456c544044c00000000000000000000)):=⟨k 9 6 10 0xc503d902a34e05b4d5e29d626d574f4460026552c3b2f17dbf7042881d289c0a8356c586d2a1167d2407ca2028d5cd06516cb6af1893⟩
def b29:PLift (Impossible (0x40001000810100040000000000000000000,0x446c544044404000000000000000000)):=⟨k 9 6 13 0x5ac0013963e18210b24ac4ac164c86be49ab16c9eac06d5b64008d21a5ec9c52676351dab644b0af6a246ac5a1496646391a69b24ad54058c112cab⟩
def b30:PLift (Impossible (0x40001000810000040140000000000000000,0x446c544144404000000000000000000)):=⟨k 9 4 6 0x8a26455e2ed103231a8⟩
def b31:PLift (Impossible (0x40001000810000040100000000000000000,0x446c544144404040000000000000000)):=⟨k 9 6 11 0x155ea7235ee7c84c3a13a275b5ad1f9a2d5163412c37afb26c5a6d010d69584d03989c88821ac49c2ad7110bb581c4b⟩
def b32:PLift (Impossible (0x40001100810000040000000000000000000,0x446c544144404100000000000000000)):=⟨k 9 5 8 0xad72fe781d76f9d681b76b3182558234042369ab82⟩
def b33:PLift (Impossible (0x40101000810000040000000004000000000,0x456c544144404100000000000000000)):=⟨k 9 5 7 0xad440f1af2ed4eb8295ad7da3184d048f0040d11230dcb⟩
def b34:PLift (Impossible (0x40101000810000040000000000000000000,0x456c544144404100000004000000000)):=⟨k 9 6 8 0x61ac12fb1b00196312324ce54b5f6826b072d8b4412bcec80cab9513c101356db4eb8a56ba56636dbac800c60e59f3⟩
def b35:PLift (Impossible (0x40001000810000040000000000000000000,0x10456c544144404100000000000000000)):=⟨k 9 6 8 0x3f2e4eb5d52bb02420dbabf771b4495d8125e6db683391b0cb6eebac800cb1b0d4ae56c320030498b3⟩
def b36:PLift (Impossible (0x40001100800110040000000000000000000,0x446c554044400000000000000000000)):=⟨k 9 4 6 0x3267b5a6701e8606903af3⟩
def b37:PLift (Impossible (0x40001000800110040000000000000000000,0x456c554044400000000000000000000)):=⟨k 9 7 10 0x336477e07ce8c54ef842f5034c1742d705d034ec9f1321be086f8c66798cf8c9982b9ff24780bcc1407a02b87af1e6f73cd334be1b172ac931c4dfa5d00e568b89a67b678a214763⟩
def b38:PLift (Impossible (0x40041010800100040000000000000000000,0x446c554054400000000000000000000)):=⟨k 9 5 8 0xc5d3aaf5e552454e160bb9b5dd586de566bfce0c86e35997403⟩
def b39:PLift (Impossible (0x40001010800100040040000000000000000,0x4446c554054400000000000000000000)):=⟨k 9 5 10 0xcb75ca3d88f0d1c9e37ca10de63acc9133bce5490f017ab72eb3d5c3⟩
def b40:PLift (Impossible (0x40001010800100040000100000000000000,0x4446c554054400040000000000000000)):=⟨k 9 4 7 0x11227ca4480c1d5c3c972fa4f195724ec⟩
def b41:PLift (Impossible (0x40001010800100040000000000000000000,0x4446c554054400040100000000000000)):=⟨k 9 6 9 0x2ca9dfa256eb07e0d6f13b67292255aa21c17299d5479f02a6d370b0053249df3582de0e4f1893⟩
def b42:PLift (Impossible (0x40011000800180040000000000000000000,0x447c554054400000000000000000000)):=⟨k 9 5 12 0x1c9dee3b455c939158d0f9bb1890bb23ddc7ae8e26c500f4be58a5a373d1abc1e5298e4b⟩
def b43:PLift (Impossible (0x40051000800100040000000000000000000,0x447c5540d4400000000000000000000)):=⟨k 9 4 6 0x34f2e8cafac8175e34bcb1643⟩
def b44:PLift (Impossible (0x40011000800100040000000000000000000,0x4447c5540d4400000000000000000000)):=⟨k 9 6 12 0x6a6a15c415f124c464b02867e054dd37346a481c21cd624cd7d360abf1d66f6c97cb441e18d92dc60942e1cd4b97a992cab21a3⟩
def b45:PLift (Impossible (0x40401000800100044000000000000000000,0x1447c554054400000000000000000000)):=⟨k 9 3 5 0x640377d24a⟩
def b46:PLift (Impossible (0x40401000800100040000000000000000000,0x1447c554054404000000000000000000)):=⟨k 9 6 12 0x15c1a79fa69774a2ca6397c98c81516d119aa5724cd4b2471155e0d7a4e210b109a415de4181259065a2cc6592ae470a212aeb⟩
def b47:PLift (Impossible (0x440001000800100040400000000000000000,0x41447c554054400000000000000000000)):=⟨k 9 4 8 0x6a77a0d119cdd18912a112db689193⟩
def b48:PLift (Impossible (0x440001000800100040000000000000000000,0x41447c554054400400000000000000000)):=⟨k 9 5 8 0x39724219d96cb438ff202a8c08d2690cb20e9c46db448c6cbf9e165c295b8f4b⟩
def b49:PLift (Impossible (0x40001000800100040000000000000000000,0x40041447c554054400000000000000000000)):=⟨k 9 6 8 0x1ac2e8c7bc8d8509c2c5b28933182693f49cd38d66ba5c780379af36c9c2c7890c9a118e8b⟩
def b50:PLift (Impossible (0x40001010801000040000000000000000000,0x446c554144400000000000000000000)):=⟨k 9 6 11 0x212a77204c1d0bd5a844db9ccc853467881925cbf56280e4f442c6b05bc7457a2160cd972a4ebb7c4d0d7992251873⟩
def b51:PLift (Impossible (0x40001010800000040000000000000000000,0x446c555144400000000000000000000)):=⟨k 9 6 10 0x670b4604a2489cd52b32693526a50d3e00cef3a47e493adcac8909d6e570c6b01a1dc69c16b⟩
def b52:PLift (Impossible (0x40001000801010044000000000000000000,0x447c554144400000000000000000000)):=⟨k 9 5 11 0x253641b69bf13cdca6e39ea05825b4ca980d60e7a5140916df2818539a⟩
def b53:PLift (Impossible (0x40001000801010040000000000000000000,0x447c554144404000000000000000000)):=⟨k 9 6 11 0x19b16b8cc69c853c4e5459b0d5ce972b852a54c16853f0a2067ce56c91baa4869d039c9aad198e429471654c36817514d0ac29baa539400961c5034c26b51a7433857978c8b⟩
def b54:PLift (Impossible (0x40011000801000040000000000000000000,0x447c554154400000000000000000000)):=⟨k 9 6 9 0x213d9cee9524fb28c931a78ba7c04270a4a5427c645d8e1ce053c41e06a134b7522c6b05a47873⟩
def b55:PLift (Impossible (0x40401000801000040000000000000000000,0x1447c554154400000000000000000000)):=⟨k 9 5 7 0x1b23442650601e084b4a1adce1246923c703⟩
def b56:PLift (Impossible (0x440001000801000040000000000000000000,0x41447c554154400000000000000000000)):=⟨k 9 5 7 0x15208783771b00c98650af2e5bd6e92cbed013598c4b⟩
def b57:PLift (Impossible (0x40001000801000040000000000000000000,0x40041447c554154400000000000000000000)):=⟨k 9 5 6 0x12b097039ba8710a968b92e948b81ad0e096576b089725a53⟩
def b58:PLift (Impossible (0x40001000800000040000000000000000000,0x447c555144400000000000000000000)):=⟨k 9 6 10 0x320360173b58063b595e11481ca9dfc40445e8f73a0c253860ec30caf3059ad4f03a393eb73b2f101603⟩
def b59:PLift (Impossible (0x4401000801100040000000000000000000,0x4000446c544044400000000000000000000)):=⟨k 9 5 8 0x2d62f3ace3a4f38585364907065888e6b3c9908f19ed73a31ebeb⟩
def b60:PLift (Impossible (0x4401010801000040000000000000000000,0x4000446c544144400000000000000000000)):=⟨k 9 3 5 0x17a2022665e8a3⟩
def b61:PLift (Impossible (0x4401000801000040000000000000000000,0x4000447c544144400000000000000000000)):=⟨k 9 5 9 0x157327785412d365b244d4606f4bc4ff313f4e8b12d4db3c108a7f66c3bca28322033⟩
def b62:PLift (Impossible (0x501000801000040000000000000000000,0x4400446c544044400000000000000000000)):=⟨k 9 6 10 0xd6d628ab93aa668b6e9250896341a099ac8680c68b699aed62baac12796a75c96290133bf2e4d603⟩
def b63:PLift (Impossible (0x4000401000801100040000000000000000000,0x4410446c544044400000000000000000000)):=⟨k 9 5 6 0x699a554adce0a94cd318a9654b51c56b378b0b⟩
def b64:PLift (Impossible (0x4000401000801000140000000000000000000,0x4410446c544144400000000000000000000)):=⟨k 9 5 7 0x1f25cc5c61921e9fb35f30cc0d966cba51a8c3464a06a3⟩
def b65:PLift (Impossible (0x4000401000801000040000100000000000000,0x4410446c544144500000000000000000000)):=⟨k 9 4 6 0x109838906529c264696ab58e8354bea06a3⟩
def b66:PLift (Impossible (0x4000401000801000040000000000000000000,0x4410446c544144500000100000000000000)):=⟨k 9 5 6 0x1cd0cb0ca779220a56b167898a0108d3a0b3f2e768931c185b51f2c8929525ae07c3⟩
def b67:PLift (Impossible (0x401100801000040000000000000000000,0x404410446c544044400000000000000000000)):=⟨k 9 6 9 0x3299d4bd781268bf5d3e830ca6d5a6d06308bd6688aa32703b4a9054178b809bc7a945603⟩
def b68:PLift (Impossible (0x100000401000801000040000000000000000000,0x404410456c544044400000000000000000000)):=⟨k 9 6 10 0xb516820c88635e90c56f93afd4eb336ab48e2069bb3b4b668a2b00d90117d0d56c01a7233dbeb03c60b01e5d2d04a26d83c01138491207c3⟩
def b69:PLift (Impossible (0x4000000401000801000140000000000000000000,0x10404410456c544044400000000000000000000)):=⟨k 9 3 4 0x6af9110382⟩
def b70:PLift (Impossible (0x4000000401000801000044000000000000000000,0x10404410456c544044500000000000000000000)):=⟨k 9 5 8 0x132994222357ca542088b46503c5aa7f216211120b⟩
def b71:PLift (Impossible (0x4000000401000801000040000000000000000000,0x10404410456c544044504000000000000000000)):=⟨k 9 6 9 0x2b543916f94c525943c0828ac08a3b4b2d1f0515c091a30776f3b4cfa102468c1d80b36c99feb03f2d0b⟩
def b72:PLift (Impossible (0x401000801000040000000000000000000,0x410404410456c544044400000000000000000000)):=⟨k 9 5 10 0x2ad6a32de122069b4f9c22be073e102776c8e0f4d8456492dbc7a2da9eb2366743⟩
def b73:PLift (Impossible (0x441000810100040000000000000000000,0x4000446c545044400000000000000000000)):=⟨k 9 4 7 0x1c92ab3a9fa1cf0aa22b⟩
def b74:PLift (Impossible (0x401000810100040000000000000000000,0x4004446c545044400000000000000000000)):=⟨k 9 6 11 0xd921746a9ce6be8d3693add2a590552670d4b57ccd1548848c29a2f0c7e8ab87e949ab11faa1fd6067790aaf540137e00bdf843362b6af8b05c3e28cb⟩
def b75:PLift (Impossible (0x401000810010040000000000000000000,0x4000446c545144400000000000000000000)):=⟨k 9 5 11 0x3113c36852ab888f9551c186494e76334b88a13cf235bd00c840⟩
def b76:PLift (Impossible (0x401000810008040000000000000000000,0x4000446c545154400000000000000000000)):=⟨k 9 6 10 0x749649f647eaa17191a4047ea896035880103d64b40e85933d543c36d5712551733cc350645f964b40e87a8d3bcf28362121dbe56740012b22cab⟩
def b77:PLift (Impossible (0x401000810080040000000000000000000,0x4000446c54515c400000000000000000000)):=⟨k 9 5 9 0x4d4e69106a8b3c44b1caa7e8ab7ac739482c5064b406410b1dad792d01e305e2607c3⟩
def b78:PLift (Impossible (0x401000810000040000000000000000000,0x4000446c5451dc400000000000000000000)):=⟨k 9 6 12 0x295eb55e8368968b0a678e92b3c8966926e836222e86a1cd32bc59d04b4a04831685a283018b34d5fc425f8e1ed659353a2578c0b⟩
def b79:PLift (Impossible (0x401100800010040000000000000000000,0x4000446c555044400000000000000000000)):=⟨k 9 6 13 0x12a654b1db55b285f54a4c4d33bcc9778699a9205e5434a4c4e8bc4ab26d5645928a685574b46b4192497ea878816237ef7180e151409d99ad72011d08bcbe103⟩
def b80:PLift (Impossible (0x401000800010050000000000000000000,0x4000456c555044400000000000000000000)):=⟨k 9 5 9 0x3923c5837bd0cd8ca9c998e442335a3e3e4a73fa0ad46fd15743⟩
def b81:PLift (Impossible (0x4000401000800010040000000000000000000,0x4000456c555044410000000000000000000)):=⟨k 9 6 12 0x1165bc845e074f88422335c2978a8c51a8de2923bdf3c4c5e8f1cb44623108c2b8c8509f878f81395743⟩
def b82:PLift (Impossible (0x401000800010040000000000000000000,0x404000456c555044410000000000000000000)):=⟨k 9 6 10 0x49c4e0a18d02f582d50d3d10a20102d98264974a1568a0002674706070c121471ade98b⟩
def b83:PLift (Impossible (0x4010018020000c0000000000000000000,0x4000446c555054400000000000000000000)):=⟨k 9 4 7 0x2828d6c9c085d1a19158c15eb⟩
def b84:PLift (Impossible (0x401001802020040000000000000000000,0x4000446c555054480000000000000000000)):=⟨k 9 6 14 0x2354804a26d751b0c8ef29b830da14d194d9147e57ee34d2b44a65e829a2429d588f3284f483⟩
def b85:PLift (Impossible (0x401001802000040000000000000000000,0x4000446c555074480000000000000000000)):=⟨k 9 5 10 0x232b07d288d4ba51a08d1a73d310b050e976b25b4355888588dab⟩
def b86:PLift (Impossible (0x401001800100040000000000000000000,0x4000446c557054400000000000000000000)):=⟨k 9 6 9 0x6903be52b94cb8ce5edc9211b573991b932eae3207822dad5b104615ce7860c143239229b04d42305b3804af132cab⟩
def b87:PLift (Impossible (0x401001800800040000000000000000000,0x4000446c557154400000000000000000000)):=⟨k 9 6 8 0x394a9525952fe9c629b38d29e3b5859d07d74ad7fd1b311cab9d082a28aa27a54ae586cf566a586cfaf6b⟩
def b88:PLift (Impossible (0x401001800080040000000000000000000,0x4000446c557954400000000000000000000)):=⟨k 9 5 9 0x528900f34e905a01ac1453a29625e653b85ef5ca99e5b539a1608d3⟩
def b89:PLift (Impossible (0x401001800000040000000000000000000,0x4000446c5579d4400000000000000000000)):=⟨k 9 5 9 0x28ed84cb722d29858c6a1020968982b0e7855a6cb07a0daceb⟩
def b90:PLift (Impossible (0x501000800000040400000000000000000,0x4000446d555054400000000000000000000)):=⟨k 9 5 8 0x14bfc1619ea801a40bcd4500919aa019b04c16a404cd086b⟩
def b91:PLift (Impossible (0x501000800000040000000000000000000,0x4000446d555054400400000000000000000)):=⟨k 9 6 10 0x1ac9cd6598a4017117c10eabe2b5004316f73ebfbdd28b2b04d28d75401b9a295f5461a8290623⟩
def b92:PLift (Impossible (0x409000800000040000000000000000000,0x4010446d555054400000000000000000000)):=⟨k 9 5 12 0x114d502175592f999253975a75490e140633a85f1cb345aac148fc59ae1ccb⟩
def b93:PLift (Impossible (0x800401000800000050000000000000000000,0x4010c46d555054400000000000000000000)):=⟨k 9 6 10 0x2b54ca952315d1021a2ec85906659b1a8ed3a1858900932a2c16e98d70b0c502b31c36b8cdc690bb5066a2eb⟩
def b94:PLift (Impossible (0x800401000800080040000000000000000000,0x4010c46d555054410000000000000000000)):=⟨k 9 5 9 0xa8a80e1e26264aa481aa4c68f1c48505c2e70ac18e851a135613702135f00eb⟩
def b95:PLift (Impossible (0x800401000800000040000000000000000000,0x4010c46d5550d4410000000000000000000)):=⟨k 9 6 12 0x95b325be51659c214745342f82704012baa71acd45eac283caa5ce83a92cc65994e001c1196b9c059d1a24eb2cf8cab⟩
def b96:PLift (Impossible (0x441000880000040000000000000000000,0x84010c46d555054400000000000000000000)):=⟨k 9 4 6 0x1a6a9609a2552527cb60804a7dafd603⟩
def b97:PLift (Impossible (0x8401000880000040000000000000000000,0x84014c46d555054400000000000000000000)):=⟨k 9 4 6 0x139c1ca142355e6f22582a045211993⟩
def b98:PLift (Impossible (0x401000880000040000000000000000000,0x84814c46d555054400000000000000000000)):=⟨k 9 6 9 0x59ba71c81325526a9b0a592a97b5226a52d52430a689b3e9e5204df28410a4d39c3816688b1dd76900a493aa7401259f32d2755582a40208feb⟩
def b99:PLift (Impossible (0x401000800000040000000000000000000,0x84010c46d5d5054400000000000000000000)):=⟨k 9 5 10 0x1091f728354b1740a9a26230bf11cf8d7223eb31a2d59a5294f2e1562a5932c8233⟩
def b100:PLift (Impossible (0x4000041000810100040000000000000000000,0x4040446c544044400000000000000000000)):=⟨k 9 4 6 0x25419e302ac160d5d24c8a3⟩
def b101:PLift (Impossible (0x4000041000810000040000000000000000000,0x4040446c544144400000000000000000000)):=⟨k 9 6 10 0x1b2f7892e4f9acd9224c34e02ea24a2d28d9da0251b6448a05b60bad162b5c929e2547958ad74a833ad30291aab930c8b⟩
def b102:PLift (Impossible (0x41000810000040040000000000000000,0x404040446c544044400000000000000000000)):=⟨k 9 5 8 0xaa45eae0c8d7a8a18344c013dbf7b0e46f5a644b⟩
def b103:PLift (Impossible (0x41000810000040000400000000000000,0x404040446c544044400040000000000000000)):=⟨k 9 5 7 0x155d5932322db30cba110b305d3cfb9a700908b753e3337ad1da8255b54c4b⟩
def b104:PLift (Impossible (0x400000041000810100040000000000000000000,0x404040446c544044400040400000000000000)):=⟨k 9 5 7 0x2a85535d9ae802d57c7eb8017acc8a0f9f299e4007c33⟩
def b105:PLift (Impossible (0x400000041000810000040000000000000000000,0x404040446c544144400040400000000000000)):=⟨k 9 6 9 0x738269c6d2f8cc012a912aa7332f5ba67cc540a198d60dd194ce45837515a7911f364c3364d771230deb⟩
def b106:PLift (Impossible (0x41000810000040000000000000000000,0x40404040446c544044400040400000000000000)):=⟨k 9 4 6 0x1eb491be8b6a034575a2f7ddee4c3⟩
def b107:PLift (Impossible (0x41000801000044000000000000000000,0x4040446c554044400000000000000000000)):=⟨k 9 5 8 0x55a29f2e66914cd7e50d828eb3d4e78a7cf42e92024e0c09ac33250ccb⟩
def b108:PLift (Impossible (0x4000041000801000040000000000000000000,0x4040446c554044404000000000000000000)):=⟨k 9 6 9 0x357568b5c9adcada5eb0180b48b4a709905dd0690d72e35cc25c92998d87991a69e6b5862b05c6b23117493650c06d0326a3⟩
def b109:PLift (Impossible (0x41000801000040000000000000000000,0x404040446c554044404000000000000000000)):=⟨k 9 6 10 0x95a2329c9adaa795ea993379251c15493547327eac019c200c307ae13099c6e7c32d40d723⟩
def b110:PLift (Impossible (0x41000800100044000000000000000000,0x4040446c555044400000000000000000000)):=⟨k 9 5 8 0x72d9fa1cf0b9c1119528d1227ea2a2ae0911b271ac0629b2ccb⟩
def b111:PLift (Impossible (0x4000041000800100040000000000000000000,0x4040446c555044404000000000000000000)):=⟨k 9 6 7 0x42e15b9919314d3c2cf3419cd6a09ae0ab0abcb96c387e9cf081f822bc53659774c932a7499dd878439c29b3326a3⟩
def b112:PLift (Impossible (0x41000800100040040000000000000000,0x404040446c555044404000000000000000000)):=⟨k 9 6 10 0xeae7c4c9e4b44853d5de2c63ba4848d06091aba2672b9f02139665c2d920d6a9032629bafc90e46a3⟩
def b113:PLift (Impossible (0x400000041000800100040000000040000000000,0x404040446c555044404040000000000000000)):=⟨k 9 3 5 0x1533950acd56eb02⟩
def b114:PLift (Impossible (0x400000041000800100040000004000000000000,0x404040446c555044404040000040000000000)):=⟨k 9 5 7 0x3132792dd3b8bcf510d070aac325d197499a6174a3⟩
def b115:PLift (Impossible (0x400000041000800100040000000000000000000,0x404040446c555044404040004040000000000)):=⟨k 9 6 11 0x5314007bdd42f8dd5f999ee9214ddb8e485c1002d07ab17dd301a51c237ab7d52064e4b⟩
def b116:PLift (Impossible (0x41000800100040000000000000000000,0x40404040446c555044404040000000000000000)):=⟨k 9 4 5 0x7e5c9f6bb77db75a0dd41b2baccb⟩
def b117:PLift (Impossible (0x41010800000040000000000000000000,0x4040446c555144400000000000000000000)):=⟨k 9 5 8 0x95088445f966f2089e6b1216e5824fbca5cf5195b10d329a02ca084fc3⟩
def b118:PLift (Impossible (0x41000800000040000000000000000000,0x4040447c555144400000000000000000000)):=⟨k 9 6 10 0x25515b4482f71b4d3ac9405ac5363e2d9d298adaee6decea3257bc692321aadb590c304e22b4d9d8d4605a28ad53817c3⟩
def b119:PLift (Impossible (0x4000011000801000040000000000000000000,0x4044446c544044400000000000000000000)):=⟨k 9 5 10 0x18d63c14140803abaa78b8780d3a4130502a73bb2498d826743ce0c0a49bd193f79b22b⟩
def b120:PLift (Impossible (0x4000001000801000040000000000000000000,0x4045446c544044400000000000000000000)):=⟨k 9 6 12 0x9224b47b576c0d22a0839198e1282f2b580d76ae6818f5486c3c55cf0d6e44fb6440c19e0d804d94d8c3f501913⟩
def b121:PLift (Impossible (0x11000801000044000000000000000000,0x404044446c544044400000000000000000000)):=⟨k 9 4 5 0x18960f4aaf29e2fad123⟩
def b122:PLift (Impossible (0x1000801000044000000000000000000,0x404045446c544044400000000000000000000)):=⟨k 9 5 8 0x12e032b5dadd3812400651efd971806191384e262a060a17cb43acf5396195accb⟩
def b123:PLift (Impossible (0x1000801000040040000000000000000,0x404044446c544044404000000000000000000)):=⟨k 9 6 10 0x8344e61d5c7e49961d44cc8e4b35d0999398d072b74983a916b58ad1cc6d1fa98ad1ea9a8e9334adcc524d9c2d225accb⟩
def b124:PLift (Impossible (0x400000001000801000040000004000000000000,0x404044446c544044404040000000000000000)):=⟨k 9 5 7 0x2f2e48a2ba5a0f13a2262ba7c05af11e2b0c2d197d36b917e9ea3⟩
def b125:PLift (Impossible (0x400000001000801000040000000000000000000,0x404044446c544044404040004000000000000)):=⟨k 9 6 9 0x448387ca2a0cc74a6732c886b47421128c324450835439ca4eb0845042cdd314a7c532e4a873b7ceac02c23085e33⟩
def b126:PLift (Impossible (0x1000801000040000000000000000000,0x40404044446c544044404040000000000000000)):=⟨k 9 5 6 0x195bfd20089a6d0e42dda69b43814fd21c9accb⟩
def b127:PLift (Impossible (0x4000001000890000040000000000000000000,0x4044446c545044400000000000000000000)):=⟨k 9 5 8 0xa4d9ea454ed09013d498c554b04957bad1a3e3⟩
def b128:PLift (Impossible (0x204000001000810000040000000000000000000,0x4044446c5c5044400000000000000000000)):=⟨k 9 5 7 0x1a982e7cd4f83074d72617204d3205a3a67a92a02f83ec9b04e837c6a3⟩
def b129:PLift (Impossible (0x4000001000810000040000000000000000000,0x20004044446c5c5044400000000000000000000)):=⟨k 9 6 10 0x28da63e7c6084d02644c269e4d47c370e98178699da7400c1c2a38ad46e9edbc64198adf18b44c92f49a5933cd522dce0992492dcce98136530a4a402d14cdeb⟩
def b130:PLift (Impossible (0x1000810000044000000000000000000,0x404044446c545044400000000000000000000)):=⟨k 9 6 9 0x18a7944a96230c8671360a0d936662951a1aa101f537e60a861a9f0e911c8da9a248a084b⟩
def b131:PLift (Impossible (0x400000001000810000040000000000000000000,0x404044446c545044404000000000000000000)):=⟨k 9 6 11 0x119c3dedd1ce7c72b5b89c4211d4dc29a3d40008a54c32b7c304376cd86d29f36a6cab484c98f3080986e5412d368c60b7c683⟩
def b132:PLift (Impossible (0x1000810000040000000000000000000,0x40404044446c545044404000000000000000000)):=⟨k 9 6 9 0xe84689eaf8c447a1112dc74377255bb04e85c2b960dd5f8e3603f059ba866182cd06eb6126e058107431c8968a808fa07b40096ccf2b⟩
def b133:PLift (Impossible (0x1010800000044000000000000000000,0x4044446c555044400000000000000000000)):=⟨k 9 4 5 0x75ac53449ab5a244e0bd5b1f43⟩
def b134:PLift (Impossible (0x1010800000040040000000000000000,0x4044446c555044404000000000000000000)):=⟨k 9 5 8 0x5289d172d69c974916b5e290dea72e868f7ba36786ae94c743⟩
def b135:PLift (Impossible (0x1010800000040000400000000000000,0x4044446c555044404040000000000000000)):=⟨k 9 4 6 0x1d668440ae5e490f43059a213⟩
def b136:PLift (Impossible (0x1010800000040000000000000000000,0x4044446c555044404040400000000000000)):=⟨k 9 5 8 0x1329986684d50ca839a83919aa13f7fca0d76c8dcb3556fe9c0cce699f3⟩
def b137:PLift (Impossible (0x11001800000040000000000000000000,0x4044447c555044400000000000000000000)):=⟨k 9 4 6 0x192636cf8a04b3e0c8769fab536623⟩
def b138:PLift (Impossible (0x400001001802000040000000000000000000,0x4045447c555044400000000000000000000)):=⟨k 9 5 11 0x14b41994ccd55a91b2f57bae0c63d98bb5048d59c272ad9c27b6c8da9b27cf40b563⟩
def b139:PLift (Impossible (0x400001001800000040000000000000000000,0x4045447c557044400000000000000000000)):=⟨k 9 5 9 0x6305e969530189d6560b502d33365b0401234ce3400b5ab1daa9e6c03e8173⟩
def b140:PLift (Impossible (0x1001800000040000000000000000000,0x44045447c555044400000000000000000000)):=⟨k 9 5 6 0xdcdada813b501ad7c133e9f040068d82e723⟩
def b141:PLift (Impossible (0x1000800100044000000000000000000,0x4044447d555044400000000000000000000)):=⟨k 9 4 5 0x8b8ca451e2f42d6ea22cea3⟩
def b142:PLift (Impossible (0x11000800100040000000000000000000,0x4044447d555044404000000000000000000)):=⟨k 9 6 9 0x1f2878619fac9f328307aaacf2bf52afa7c18aacd8bf5c282e791e61785ac1d26299e4401763⟩
def b143:PLift (Impossible (0x1000800110040000000000000000000,0x4045447d555044404000000000000000000)):=⟨k 9 6 8 0x37260724c6498d98fb4d26741c8f2b25e4e564b8711f242f92f9215c5d8c12eee3408d023192b9f446428c64cd8b⟩
def b144:PLift (Impossible (0x400001000800100040000000000000000000,0x4045447d555054404000000000000000000)):=⟨k 9 6 10 0x65ba481f3c4b18e5c9ce2a535a89bb8e4b44a0d8b8c90e4d11d85cce6b700b830c62a77f288cc6b5151d975a394896c9b1b8f2b⟩
def b145:PLift (Impossible (0x1000800100040400000000000000000,0x44045447d555054404000000000000000000)):=⟨k 9 6 10 0x49b60d4c3a486566921e9c2719a49bc50c763a2f72cae3949d1771e7e9d1a92e2310133458bca914ce6e37ca4392b1664d08c723⟩
def b146:PLift (Impossible (0x1000800100040000000000000000000,0x44045447d555054404400000000000000000)):=⟨k 9 4 7 0x551a2d8fb04bd404e433e674723⟩
def b147:PLift (Impossible (0x1000800000040000000000000000000,0x4044447d555144400000000000000000000)):=⟨k 9 5 10 0xbcc04e304583e927180ed60ccf2b89becaa00da2d858c33a4eae76191316e961c3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 114 (s 88 (s 116 b0.down (s 76 b1.down (s 81 b2.down (s 66 b3.down (s 71 b4.down b5.down))))) (s 92 (s 76 (s 91 b6.down b7.down) (s 112 b8.down b9.down)) (s 63 b10.down (s 135 b11.down (s 45 b12.down b13.down))))) (s 122 (s 96 (s 130 b14.down (s 112 b15.down (s 88 b16.down b17.down))) (s 112 (s 88 b18.down b19.down) (s 108 (s 97 (s 130 b20.down b21.down) (s 103 b22.down b23.down)) b24.down))) (s 138 (s 100 (s 74 (s 83 b25.down (s 116 b26.down (s 146 b27.down b28.down))) (s 92 b29.down (s 68 (s 66 b30.down b31.down) (s 116 b32.down (s 128 (s 38 b33.down b34.down) b35.down))))) (s 92 (s 88 (s 116 b36.down b37.down) (s 112 (s 126 b38.down (s 66 b39.down (s 56 b40.down b41.down))) (s 124 (s 91 b42.down (s 126 b43.down b44.down)) (s 130 (s 74 b45.down b46.down) (s 142 (s 70 b47.down b48.down) b49.down))))) (s 112 (s 96 b50.down b51.down) (s 96 (s 88 (s 74 b52.down b53.down) (s 124 b54.down (s 130 b55.down (s 142 b56.down b57.down)))) b58.down)))) (s 130 (s 96 (s 134 (s 92 b59.down (s 112 b60.down b61.down)) (s 128 b62.down (s 146 (s 92 b63.down (s 80 b64.down (s 56 b65.down b66.down))) (s 116 b67.down (s 152 b68.down (s 158 (s 80 b69.down (s 74 b70.down b71.down)) b72.down)))))) (s 100 (s 92 (s 126 b73.down b74.down) (s 88 b75.down (s 87 b76.down (s 91 b77.down b78.down)))) (s 88 (s 116 b79.down (s 76 b80.down (s 146 b81.down b82.down))) (s 108 (s 97 (s 79 b83.down (s 89 b84.down b85.down)) (s 92 b86.down (s 95 b87.down (s 91 b88.down b89.down)))) (s 128 (s 70 b90.down b91.down) (s 123 b92.down (s 143 (s 76 b93.down (s 91 b94.down b95.down)) (s 103 (s 126 b96.down (s 135 b97.down b98.down)) b99.down)))))))) (s 126 (s 100 (s 146 (s 92 b100.down b101.down) (s 66 b102.down (s 58 b103.down (s 154 (s 92 b104.down b105.down) b106.down)))) (s 96 (s 74 b107.down (s 146 b108.down b109.down)) (s 92 (s 74 b110.down (s 146 b111.down (s 66 b112.down (s 154 (s 42 b113.down (s 50 b114.down b115.down)) b116.down)))) (s 112 b117.down b118.down)))) (s 96 (s 146 (s 124 b119.down b120.down) (s 74 (s 124 b121.down b122.down) (s 66 b123.down (s 154 (s 50 b124.down b125.down) b126.down)))) (s 100 (s 146 (s 103 b127.down (s 153 b128.down b129.down)) (s 74 b130.down (s 154 b131.down b132.down))) (s 112 (s 74 b133.down (s 66 b134.down (s 58 b135.down b136.down))) (s 108 (s 124 b137.down (s 142 (s 97 b138.down b139.down) b140.down)) (s 92 (s 74 b141.down (s 124 b142.down (s 88 b143.down (s 142 b144.down (s 70 b145.down b146.down))))) b147.down))))))))))

end OMA.AP216.Cube0

namespace OMA.AP216.Cube1
def initR : Nat := 0x1000802000400000000000000000000
def initB : Nat := 0x428544044000000000000000000000
def palCh0 : Nat := 0x3dac3ab867999cb6b0209b6da39f386c2d72483b7fa73f53734da440479891597a3ea0a8697d5d348a829d5f60804244a696369588934f875b584c978e467490943c497e8b7c79894e8c4b77867b6392839a458154518d
def palNc0 : Nat := 0x6e6424279fabaab0283a9ba1312d5518381a37a72eb23d30bc9ca3a2939948a09daeaca8267398913432414d695f7d956c503f53425c4059a63b6d977772a43c497f8a6747453e4c3663605b445d464f96904b94898c798292587e9a518b7a887b7c87804e548e8d83818674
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=false→c 82=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h97 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 82 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h82
    · exact h97
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 90 ∨ i.val = 86 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h90
    · exact h86
def b0:PLift (Impossible (0x101004802000400000000000000000000,0x428544044000000000000000000000)):=⟨k 9 6 11 0x2284793bd00a6460cc1b3cbb8298402a61010dc64ae58285e624be1f2c88cf9e83d2c5549011f85288cab0c971968be4b2a0c06a3⟩
def b1:PLift (Impossible (0x10000001004802000440000000000000000000,0x100428544044000000000000000000000)):=⟨k 9 4 6 0xd4296913b59af1cc68c36b1173⟩
def b2:PLift (Impossible (0x10000001004802000400000000000000000000,0x100428544044040000000000000000000)):=⟨k 9 6 9 0x12c92667dd46cb2889925ae702298c2803976ab9f2e4ad64033624ad5255eaa5a6dd3c28c00c725dceb0659699c3e8757bc4829f6428c05749bc7b1765b5a2d0622e7e3⟩
def b3:PLift (Impossible (0x11005802000400000000000000000000,0x10000100428544044000000000000000000000)):=⟨k 9 5 9 0x2b7d26451aadba1acefc56c8160e09b26390a5aa6e84b25bbd8846e97e3⟩
def b4:PLift (Impossible (0x1000001005802000400000000000000000000,0x10000110428544044000000000000000000000)):=⟨k 9 5 8 0x7cacd2bcd706433a052bd52fcc1a90c62a6cdd323⟩
def b5:PLift (Impossible (0x400000001005802000400000000000000000000,0x11000110428544044000000000000000000000)):=⟨k 9 5 10 0x3a59325a582a561d480bc31207c6433648⟩
def b6:PLift (Impossible (0x1005802000400000000000000000000,0x411000110428544044000000000000000000000)):=⟨k 9 6 9 0x4a568cf5c9051a224cc64893066a49e3d96c424b26d4db2070ee14358c851e3c2681dcd2c4e08658b335912932fab⟩
def b7:PLift (Impossible (0x1004882000400000000000000000000,0x10000100429544044000000000000000000000)):=⟨k 9 5 9 0x15125574c564e3c4d9a5212b720c91f1f2fe866d96e92bcc317e3⟩
def b8:PLift (Impossible (0x1004802200400000000000000000000,0x100001004295c4044000000000000000000000)):=⟨k 9 5 9 0x5ce32208028c960a8688035bf93afae40733cfd486e6eb6cf060a4c83e19c3⟩
def b9:PLift (Impossible (0x1004802000400000000000000000000,0x100001004295c4244000000000000000000000)):=⟨k 9 6 12 0x27c925da95e23b42f9063410e19a816962a17c5069131d0df3394211c59d9156e3a5d506256eb7dc584ba419fac29f8e97152b9c9374a23dd03214f6bc70cc4b⟩
def b10:PLift (Impossible (0x45001802000400000000000000000000,0x42c544044000000000000000000000)):=⟨k 9 4 4 0x3c92f290c06736e909e3⟩
def b11:PLift (Impossible (0x41101802000400000000000000000000,0x442c544044000000000000000000000)):=⟨k 9 5 9 0x1490244982cc578fa484444385abd088c61826762ed49b893⟩
def b12:PLift (Impossible (0x41001802000500000000000000000000,0x452c544044000000000000000000000)):=⟨k 9 4 5 0x1aa0425fca10d645ea890eb⟩
def b13:PLift (Impossible (0x41001802000400000000000000000000,0x452c544044100000000000000000000)):=⟨k 9 6 9 0x108ac0f57ce03541d604d522e132e56480b9d2881d56c902e43580178df2a7c0759af5e04458d3⟩
def b14:PLift (Impossible (0x80005001802000400000000000000000000,0x4042c544044000000000000000000000)):=⟨k 9 5 10 0x2299f007b53041811143e101646c350e344382d526304c1648603⟩
def b15:PLift (Impossible (0x5001802000400000000000000000000,0x8004042c544044000000000000000000000)):=⟨k 9 6 11 0xb9c70b460a88031d100c5c94a50e43d2fd289f0c3458b9206058eb2878a12d4167f03590c18291a8fd304c424920542910c8b⟩
def b16:PLift (Impossible (0x501001802000400000000000000000000,0x4442c544044000000000000000000000)):=⟨k 9 3 4 0x1563c868109392⟩
def b17:PLift (Impossible (0x401001802000400000000000000000000,0x14442c544044000000000000000000000)):=⟨k 9 6 10 0x1b2d47460b2e00f3a1c98c69f2906a34d8e2150d96c714bea8cbf719a3c4270454c86810d31ac5589f38c9bc866912603⟩
def b18:PLift (Impossible (0x40001001802000400000000000000000000,0x44442c544044000000000000000000000)):=⟨k 9 6 11 0x2d504b05e200736db41ef2a2525685573ccb32ae45142ab1e78117c8133a29b81c957a9719a18d76a820e2953c480f0cc603⟩
def b19:PLift (Impossible (0x101001802000400000000000000000000,0x4044442c544044000000000000000000000)):=⟨k 9 5 7 0x315023041cd15080545aaa07e028160f0c07f903c6b⟩
def b20:PLift (Impossible (0x1101802000400000000000000000000,0x4054442c544044000000000000000000000)):=⟨k 9 4 6 0x553a1c8264d8e0b17a583c3⟩
def b21:PLift (Impossible (0x1001802000400000000000000000000,0x4054452c544044000000000000000000000)):=⟨k 9 6 10 0xb51afabaac325ad50454dc691ec481a6acdf240ead7c70c9e0b05ad41602d618160ccb861c1c0ea4195562ac08f6240d33cd8907454c6b⟩
def b22:PLift (Impossible (0x40001000812000400100000000000000000,0x42d544044000000000000000000000)):=⟨k 9 3 4 0x1a5a8438⟩
def b23:PLift (Impossible (0x40001000812000400000000000000000000,0x42d544044000100000000000000000)):=⟨k 9 6 10 0x2d28a17b51f1816582f3d1aae9c6918a7608d780304fa8d39158b4e1223470cd71c12b411da40b81a314ec01a530ca9c40242b85b2e26adc1ed9a5114960798d3⟩
def b24:PLift (Impossible (0x9000812000400000000000000000000,0x4000042d544044000000000000000000000)):=⟨k 9 6 10 0xacba80eb2458e5b205cc0532498daf14878ab5de6490fd0968bd7831192c283908bf583056847a3⟩
def b25:PLift (Impossible (0x105000812000400000000000000000000,0x4000842d544044000000000000000000000)):=⟨k 9 4 7 0x3ade3a9081811b23bce50498e83⟩
def b26:PLift (Impossible (0x101000812000400000000000000000000,0x4000c42d544044000000000000000000000)):=⟨k 9 6 12 0x319242c48d7c76c8d2148d01d0262af52d1b23520e3c4f1d48422b5ac4ab402384479ec92a48d68d4510ef24741a8c72ddfaad4c2d6808b⟩
def b27:PLift (Impossible (0x1000812000400000000000000000000,0x4010842d544044000000000000000000000)):=⟨k 9 6 12 0x1a80b4b861f42345d192d06e97c91262b2dbb49517f841bf57589cd2b4234625b2468ac8c92ed64046f4e37a62b4d202a88824e06bec98224225e8d0b⟩
def b28:PLift (Impossible (0x50001000802100400000000000000000000,0x42d554044000000000000000000000)):=⟨k 9 6 12 0x11b391245627a52ec1d0d9fe598a42ac28296938e22459c9a6abc857d5eb0c9802cad18e1abd69a86b⟩
def b29:PLift (Impossible (0x40001000802100500000000000000000000,0x1000042d554044000000000000000000000)):=⟨k 9 4 7 0xccf5e04a48b613bcd625eb43⟩
def b30:PLift (Impossible (0x40040001000802100400000000000000000000,0x1000042d554044100000000000000000000)):=⟨k 9 5 11 0x13104a9551083303cd16993ab8011822a0222b01b406b⟩
def b31:PLift (Impossible (0x40001000802100402000000000000000000,0x4001000042d554044100000000000000000000)):=⟨k 9 4 8 0x4a990445e346154c00ce6a8a0c922c2b⟩
def b32:PLift (Impossible (0x40001000802100400040000000000000000,0x4001000042d554044102000000000000000000)):=⟨k 9 6 11 0x84c2e31552127228da828b20dc166e045588fd687990e4d0a95f4047ca4541c6d415d5c21deaf0cf9d29466344bb071b5056d3⟩
def b33:PLift (Impossible (0x40001000802100400000000000000000000,0x4001000042d554044102040000000000000000)):=⟨k 9 6 10 0x2481f412b9e46800522258455993f532de6d8e044637a44b2222b31b67dd3500c06d01ac2894880e351415d5853⟩
def b34:PLift (Impossible (0x41000802100400000000000000000000,0x4000042d554044000000000000000000000)):=⟨k 9 6 9 0xd504c9c3052adce6a64a70522926496260ae372f3325f121b5066c72b22271e16391c873e3e2543a71ca80b45c66bc5860b54b15a7402d4703⟩
def b35:PLift (Impossible (0x401000802100400000000000000000000,0x4004042d554044000000000000000000000)):=⟨k 9 5 8 0x1c935c57bc287411fa4c763a55a8cbab8d4bb55bfcb1cc8822d015ac4703⟩
def b36:PLift (Impossible (0x1040802100400000000000000000000,0x4044042d554044000000000000000000000)):=⟨k 9 5 8 0x7940e754b2bd106004b951117a000e5da400204119958e96d50073100992d703⟩
def b37:PLift (Impossible (0x4101000802100400000000000000000000,0x4044046d554044000000000000000000000)):=⟨k 9 4 9 0x535556840a902d05384e9a24a9cec1eb⟩
def b38:PLift (Impossible (0x4001000802100400000000000000000000,0x4054046d554044000000000000000000000)):=⟨k 9 6 11 0x2ca5ee2167244f950182054e37a7cbbcecad289d33e9d5e804cc4872c94a94f123a02a53900f0b9c9d1bb9053d0bc99226103131245ebc183876e15763⟩
def b39:PLift (Impossible (0x101000802100400000000000000000000,0x4444046d554044000000000000000000000)):=⟨k 9 4 6 0x115d66be59220c3b4b802e5202894b⟩
def b40:PLift (Impossible (0x9000802100400000000000000000000,0x4454046d554044000000000000000000000)):=⟨k 9 5 6 0x3b2ea75e2c52b301037544b7035bed718b43a58bfc1530ccb⟩
def b41:PLift (Impossible (0x1000802100400000000000000000000,0x4454846d554044000000000000000000000)):=⟨k 9 6 9 0x42bd1ad0c4c8c80291cab71a27c4a710ae219896094a71e75c9b28108ad168b00e5f25060055864344375367230b⟩
def b42:PLift (Impossible (0x1000803000500000000000000000000,0x42d554144000000000000000000000)):=⟨k 9 5 9 0xd4facdfc58a7411c06745b5c90f819445c2b9e0cc26e54a83751d8cb691654aa9ec743⟩
def b43:PLift (Impossible (0x5000803000400004000000000000000,0x42d554144100000000000000000000)):=⟨k 9 5 9 0x11679a9dcb0a281f8f53c5a2881da65f122c312c06e9e898561a8e1c1d8d339403⟩
def b44:PLift (Impossible (0x4001000803000400004000000000000000,0x442d554144100000000000000000000)):=⟨k 9 5 11 0x1120dc926409301432ead6b878926c01655924ca5486a34cbad8e86ab089783⟩
def b45:PLift (Impossible (0x1100803000400004000000000000000,0x400442d554144100000000000000000000)):=⟨k 9 4 6 0xea62c7928acf2a8cad082b⟩
def b46:PLift (Impossible (0x1000803000400004000000000000000,0x400452d554144100000000000000000000)):=⟨k 9 6 10 0x3558ba12aa17961508b31599f9212a817890a2ab143cac3227a11a4ca87121056e9ebd08cad6c50f2b1af94c01f2bc42ac3cae16a17978b1d4703⟩
def b47:PLift (Impossible (0x1000803000400800100000000000000,0x42d554144100004000000000000000)):=⟨k 9 4 8 0xc681cc888e10f654ee4a0381c2f9f0b⟩
def b48:PLift (Impossible (0x1000803000400000100000000000000,0x42d554144100804000000000000000)):=⟨k 9 6 10 0x3201cf34d02a22b1b2d2a8c8b0bc65406d6b48584dda96716e5ab8183212a0e09d1633dbc491f44ca63968b7140e4423c2d19c251895b43c160ed71913⟩
def b49:PLift (Impossible (0x1000803000400000004000000000000,0x42d554144100004100000000000000)):=⟨k 9 6 11 0x31c02789bc42cd180149900a29a6022070983804ca77dcad78046cb4a2780e1e8d19ea44e99d180f503e68440eeb848b04113⟩
def b50:PLift (Impossible (0x1000803000400000000000000000000,0x42d554144100004104000000000000)):=⟨k 9 6 9 0x6e689ab73448cd953bd1195d7ea9dd87152913ccf30caeb95558145d26144fb08cd86bcf466a5354615a213994e63c11fae842112a984da4cd5d6445e603⟩
def b51:PLift (Impossible (0x1040802010400000000000000000000,0x42d555144000000000000000000000)):=⟨k 9 6 10 0x835861e294ac10b8a1c3bd7a319af7c0c52450342f76be6a53858722e02374ed2ae8d4603⟩
def b52:PLift (Impossible (0x1040802000400000000000000000000,0x42d555154000000000000000000000)):=⟨k 9 6 10 0x1a9b184297beb8298184d1e55f49aa3d604fc629d02306cb028bacc16cacaca74a3b1ba44616ab832b8003⟩
def b53:PLift (Impossible (0x1000802000400000000000000000000,0x46d555144000000000000000000000)):=⟨k 9 6 10 0x42ec556a2579ac9602576ae92c7aac8a1d1c2824dfc02609b0f93e12a6b85f03cc36b1d0e7cb0ecc460d804b9695e0f8a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 110 (s 128 b0.down (s 148 (s 78 b1.down b2.down) (s 108 (s 124 b3.down (s 144 b4.down (s 154 b5.down b6.down))) (s 103 b7.down (s 93 b8.down b9.down))))) (s 108 (s 126 (s 122 b10.down (s 116 b11.down (s 80 b12.down b13.down))) (s 122 (s 139 b14.down b15.down) (s 130 (s 128 b16.down b17.down) (s 138 b18.down (s 128 b19.down (s 116 b20.down b21.down)))))) (s 100 (s 138 (s 68 b22.down b23.down) (s 123 b24.down (s 128 (s 122 b25.down b26.down) b27.down))) (s 92 (s 138 (s 136 b28.down (s 80 b29.down (s 150 b30.down (s 73 b31.down (s 66 b32.down b33.down))))) (s 126 b34.down (s 130 b35.down (s 114 b36.down (s 134 (s 128 b37.down b38.down) (s 128 b39.down (s 123 b40.down b41.down))))))) (s 96 (s 80 b42.down (s 62 (s 122 b43.down (s 134 b44.down (s 116 b45.down b46.down))) (s 56 (s 71 b47.down b48.down) (s 50 b49.down b50.down)))) (s 114 (s 88 b51.down b52.down) b53.down))))))

end OMA.AP216.Cube1

namespace OMA.AP216.Cube2
def initR : Nat := 0x1000810004000000000000000000000
def initB : Nat := 0x428546040000000000000000000000
def palCh0 : Nat := 0x9c9daf329b3bb86c3d3628589f38435f9430abac959e3fae3e9347a237a6aaa1b2408353a4428d5c445b74467b3c708b4c7592a57a866382873a4a9960599065988f4d7754884e45497e847f73554b8e527d4f799157897c97696d5181
def palNc0 : Nat := 0x12b8a82428beba14b0af9b275f1eb22c2a209d2eac39a52622b447b6383037a7583daea632439c9f7b7083a06c9695444d7574a4a13f3e53364f8f405baa9373453c4c94a242778d9e657f7a8746557d88499960595c827e974e3a895798864b81908e637954924a849152516d8b697c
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=false→c 100=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h97 h100 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 86 ∨ i.val = 100 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h86
    · exact h100
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 90 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h90
    · exact h97
def b0:PLift (Impossible (0x40001002810004800000000000000000000,0x428546040000000000000000000000)):=⟨k 9 6 10 0x125563ef5e726a80ba4e0dd7efa66159fd64a8117d93e30c6b3499679e4d572c34c90d683⟩
def b1:PLift (Impossible (0x40003000810004800000000000000000000,0x42a546040000000000000000000000)):=⟨k 9 6 11 0xec9d50853cbd149ea75fd743861940e40b658646b0acd5d62be81982af30573a9286ac061985ba5d0754065640b953f48d64351a9c81aebf58d783⟩
def b2:PLift (Impossible (0x40001000810004800000000000000000000,0x242a546040000000000000000000000)):=⟨k 9 6 10 0x16a074a47030d1579a2d9f358af250601a61c168d95568a17e2448cc001344a13d3813c52347bd41643⟩
def b3:PLift (Impossible (0x40031000810004000000000000000000000,0x428546040800000000000000000000)):=⟨k 9 5 7 0xa5526a8cff2d58531c9ad97a7bac28532499718a54b5123⟩
def b4:PLift (Impossible (0xc0021000810004000000000000000000000,0x10428546040800000000000000000000)):=⟨k 9 5 9 0x6a92814a1d808721a603538e525da549f9824bbd1fa3⟩
def b5:PLift (Impossible (0x44021000810004000000000000000000000,0x80010428546040800000000000000000000)):=⟨k 9 2 2 0xd7f2c3⟩
def b6:PLift (Impossible (0x1040021000810004000000000000000000000,0x84010428546040800000000000000000000)):=⟨k 9 4 6 0x55ae455aa0a72b75aad548e544b⟩
def b7:PLift (Impossible (0x40021000810004000000000000000000000,0x1084010428546040800000000000000000000)):=⟨k 9 6 9 0x12d9157d860aac28313e4e084a0e87a997135d9406b31b2d030f782d93df96360b3709ea0fac521ad1a33⟩
def b8:PLift (Impossible (0x41001000810004000000000000000000000,0x20428546040800000000000000000000)):=⟨k 9 6 10 0x25faa3de48b0639600a95e8467795a8aa3e322590c16d959d7977a3729a45eab0229180f1533b4101cb1aed61aae110c2b⟩
def b9:PLift (Impossible (0x40009000810004000200000000000000000,0x1020428546040800000000000000000000)):=⟨k 9 5 6 0x2a84d5a05b197305b388f15cd01ab2b1c13⟩
def b10:PLift (Impossible (0x60001000810004000200000000000000000,0x1028428546040800000000000000000000)):=⟨k 9 5 10 0x1ea145b4c803f5ae292832f742414a4c54554f32d3923⟩
def b11:PLift (Impossible (0x40003000810004000200000000000000000,0x21028428546040800000000000000000000)):=⟨k 9 6 10 0x46781d5d290ac95d291d2330daa94e7649425c64d998d1a73e178f7454cca471b40835646a1c72c2b⟩
def b12:PLift (Impossible (0x40081000810004000200000000000000000,0x2102a428546040800000000000000000000)):=⟨k 9 4 6 0x12921c2b25cb2cc2e70b⟩
def b13:PLift (Impossible (0x40001000810004000200000000000000000,0x210aa428546040800000000000000000000)):=⟨k 9 6 12 0x1c89d68c02a376ca1482e024ebb483301a51d30543de84f236421e0128e99ab9e5c3190ed2740a5ccebb64ef6c813b2cf323d4cf42356639ae19ca650f0e35604f0b⟩
def b14:PLift (Impossible (0xc0001000810004000000001000000000000,0x1020428546040800200000000000000000)):=⟨k 9 5 9 0x9421900d32b2629722ae1e03c0a51a55274708902a4b⟩
def b15:PLift (Impossible (0x40001000810004000000001000000000000,0x81020428546040800200000000000000000)):=⟨k 9 6 13 0x842b14393465d19c2296f11b37d118ed416d8f0614d5824c8cf4950b5e0a48931cf0cd6a905723⟩
def b16:PLift (Impossible (0xc0001000810004000000080000000000000,0x1020428546040800200001000000000000)):=⟨k 9 4 5 0x25267348df6335c2d9628f8e423⟩
def b17:PLift (Impossible (0x200040001000810004000000080000000000000,0x81020428546040800200001000000000000)):=⟨k 9 5 13 0x436560f894c203c13432a266c3172a878722f3e1960a1788d544f83⟩
def b18:PLift (Impossible (0x40001000810004000000080000000000000,0x200081020428546040800200001000000000000)):=⟨k 9 6 9 0x1e4eacf291cf108d598af1117544b66b870b3c970cf4a0c846bc045c237c20cf058e53c02847393185a93⟩
def b19:PLift (Impossible (0x40001000810004000000000000000000000,0x1020428546040800200081000000000000)):=⟨k 9 6 12 0x6ab2db1d288c0fcc542a80d139aac274d8699e6b72cc9922301cd924e6135686839156a1c9663442789acb0f81c3a669b1953b4a9196293aeca35b9643⟩
def b20:PLift (Impossible (0x409000810004000000000000000000000,0x40000428546040000000000000000000000)):=⟨k 9 6 10 0x291ac01489715580d0a9ad32955822c56191a6232262a5dd7254d72b4c1cacf2ac8beaac08e09e20c5a311944ff1e0000e56e3⟩
def b21:PLift (Impossible (0xd000810004000000000000000000000,0x40400428546040000000000000000000000)):=⟨k 9 6 12 0x18e9d1512cdf0acb47e382564d36569b365e10815ac3827ac16acbc1940469c9221eb0aed58ee3⟩
def b22:PLift (Impossible (0x4009000810004000000000000000000000,0x40404428546040000000000000000000000)):=⟨k 9 6 11 0x4cb93a912e7db34ce5f41a9c542e550062d08c62b7adb3a1e81b98e1406797a13ba68763⟩
def b23:PLift (Impossible (0x9000810004000000000000000000000,0x44404428546040000000000000000000000)):=⟨k 9 6 11 0x1cac5c49680036a2b0ce28146ad158a0b71a5da8869b144ae5fd639f044d92c20b71d5037575e1913abde7414dd3c2eb366d78a27c6458c16a3⟩
def b24:PLift (Impossible (0x4005001810004000000000000000000000,0x40008428546040000000000000000000000)):=⟨k 9 4 6 0xea77e25aa0987a17243⟩
def b25:PLift (Impossible (0x5001810004000000000000000000000,0x44008428546040000000000000000000000)):=⟨k 9 6 9 0xb024b30492987d564963c9e6b05525aad7165b46b9ed527247425a5087aa412884db499e4ecf57c0f34687a3⟩
def b26:PLift (Impossible (0x4001001810004004000000000000000000,0x4000c428546040000000000000000000000)):=⟨k 9 5 9 0x944203bc08eb21860c16def5a26b80335a43⟩
def b27:PLift (Impossible (0x4004001001810004000000000000000000000,0x4000c428546040004000000000000000000)):=⟨k 9 6 10 0x940ec1c94ac169f334dc9b5a2f5c096b7ba295e64f82d345207b40625a0dea329aeccc49979097a3⟩
def b28:PLift (Impossible (0x4001001810004000000000000000000000,0x404000c428546040004000000000000000000)):=⟨k 9 5 8 0x4aba913d70509e656b258260258920b5b73dac15d76f7ac08eac30040ab⟩
def b29:PLift (Impossible (0x400001001810004000000000000000000000,0x4400c428546040000000000000000000000)):=⟨k 9 6 9 0x6ab2dca1678db207e0a422e12d7a90869e4a0146258ae9fb575a265e742859e212666b7a766886d9ad0a86db5e8d48f8eeccc480723⟩
def b30:PLift (Impossible (0x41001810004000000000000000000000,0x44400c428546040000000000000000000000)):=⟨k 9 5 6 0x39bad3c9486d64acce232ea38532f99767409648a00723⟩
def b31:PLift (Impossible (0x11001810004000000000000000000000,0x44404c428546040000000000000000000000)):=⟨k 9 5 9 0x6c8315843c113a48a3bf94ad26724c66b8d0e1701843fcd022c4b34e579ea3⟩
def b32:PLift (Impossible (0x201001810004000000000000000000000,0x44405c428546040000000000000000000000)):=⟨k 9 5 7 0x2a46b87276ba78b7a02733608c41658f11aeb7b29d3c5464375a811303a0c3⟩
def b33:PLift (Impossible (0x1001810004000000000000000000000,0x44425c428546040000000000000000000000)):=⟨k 9 6 10 0x8b5c6a8c0b5c3d4c0e82a4ebaa6028c93c08bc28521c168354752a46998dea210344e88301a1f3061b5944b9232933a1ab3c55ce0a0c375ab790e6b⟩
def b34:PLift (Impossible (0x5000810014000000000000000000000,0x40008429546040000000000000000000000)):=⟨k 9 6 9 0x9372876c0161f3d55be28c60e72098866098a3123704402d1684d91e84a380a45b27220b3ecf1683⟩
def b35:PLift (Impossible (0x4001000a10014000000000000000000000,0x4000c429546040000000000000000000000)):=⟨k 9 5 8 0xc5b045d06f91948cd243b4b8eea94af80a1ab⟩
def b36:PLift (Impossible (0x4001000810014000000000000000000000,0x4000c429746040000000000000000000000)):=⟨k 9 6 9 0x1cd43e0e502f1481538543ae4c0168951006725c2a1c08c8f9836a6582096ac0bc195ba873⟩
def b37:PLift (Impossible (0x401000810014000000000000000000000,0x4400c429546040000000000000000000000)):=⟨k 9 6 8 0x18e074a9ea099232c8805c80bc08089a6de2e9b6e98aa96e315a34721387328d28307816643⟩
def b38:PLift (Impossible (0x400001000810014000000000000000000000,0x4440c429546040000000000000000000000)):=⟨k 9 6 11 0x52a9befb58ed64dd41fcc0a00f86962a090dc0a60bc700111381e357f89ac78a0b3628c5239f3db84c3250ece94cb4a06c9126081e80132c0723⟩
def b39:PLift (Impossible (0x1000810014040000000000000000000,0x44440c429546040000000000000000000000)):=⟨k 9 4 4 0x937152d26882662ae3⟩
def b40:PLift (Impossible (0x1000810014200000000000000000000,0x44440c429546040040000000000000000000)):=⟨k 9 5 8 0x7695f3c923e7c80ee352dcee64b5188de0014ea4e34b⟩
def b41:PLift (Impossible (0x1000810014000000000000000000000,0x44440c429546040240000000000000000000)):=⟨k 9 6 12 0x34b5fe7c234cd6c35ceb795374adf15837cc9390ad7556382a75481e908d726000cd9ac2fc0042a3f2c1c546558ad81c2a96961b6038c0b⟩
def b42:PLift (Impossible (0x401000810004040000000000000000000,0x40008429546050000000000000000000000)):=⟨k 9 6 13 0x12d90d0a856a529a223c68c16c0812f84e7875689b388d5512fc704c56100a5e8153ee204b9192a0312a25e32184df0e3166ca4df448044b2cb8f8b⟩
def b43:PLift (Impossible (0x14000001000810004040000000000000000000,0x40408429546050000000000000000000000)):=⟨k 9 4 7 0x2958b4e4c708f9cc1012fd61225993⟩
def b44:PLift (Impossible (0x204000001000810004040000000000000000000,0x10040408429546050000000000000000000000)):=⟨k 9 5 9 0x45b1ca75965c013dcfe54b2512dc00f5408c9020c9d36a649d3c48e4c10ab67d515a3⟩
def b45:PLift (Impossible (0x4000001000810004040000000000000000000,0x210040408429546050000000000000000000000)):=⟨k 9 6 9 0x12ae15364cc9800a5c2407579cb00055933d52199aa2201896e3558f7922c45e48f31e3b52083d18b3⟩
def b46:PLift (Impossible (0x4001000810004040000000000000000000,0x4040408429546050000000000000000000000)):=⟨k 9 6 9 0x3cb50cd60006685316e8a1400d59572a03ef95226e080b705ba00689169ea483864e8c29b5703⟩
def b47:PLift (Impossible (0x41000810004040000000000000000000,0x4044408429546050000000000000000000000)):=⟨k 9 5 8 0x2f22cd390d00434070f88ab21bc76668012a2ceeb4b⟩
def b48:PLift (Impossible (0x1000810004040000000000000000000,0x4044448429546050000000000000000000000)):=⟨k 9 5 9 0x355c6af806198244c80305b881bcdf4cdf5489f1e33e50a7ca0e33e50a62cf4b⟩
def b49:PLift (Impossible (0x4000000401000810004800000000000000000000,0x40008429546050040000000000000000000)):=⟨k 9 4 5 0xcaab836513e574a3c31c26b82c603⟩
def b50:PLift (Impossible (0x4000000001000810004800000000000000000000,0x40408429546050040000000000000000000)):=⟨k 9 6 12 0x18c92d314050d1588009373d4c0c9569c10934d502313620057a170963ede88802ec9daf11e703d1c258ea9f2a1000b9524b8c06e9c50055b1723⟩
def b51:PLift (Impossible (0x14000001000810004800000000000000000000,0x4000040008429546050040000000000000000000)):=⟨k 9 6 8 0x4891540d719802379ac77a20e1ecdf7f240c0b2cf9f1c838918b04c43dc61829131609953181743⟩
def b52:PLift (Impossible (0x10000001000810004800000000000000000000,0x4004040008429546050040000000000000000000)):=⟨k 9 6 10 0x79824cd56e16692d1e70750259b0d6a8362160b2f9c7b8537da742300d20326cb94621e0969583871a87ce05824106081e3961d0e8b⟩
def b53:PLift (Impossible (0x204000001000810004800000000000000000000,0x4010040008429546050040000000000000000000)):=⟨k 9 5 11 0x250e59aa40593075e2916f981f002f7267804a230ce0d4759223a62f9543115e03⟩
def b54:PLift (Impossible (0x200000001000810004800000000000000000000,0x4014040008429546050040000000000000000000)):=⟨k 9 6 10 0x454a52a072dd2a1ebf02a57d97ca15ca69b289a284e0f4ac499427b5e2a3d1829501ef962c06299c0f6251a172983fc020798f144924735cb6a20e8b⟩
def b55:PLift (Impossible (0x1000810004800100000000000000000,0x4210040008429546050040000000000000000000)):=⟨k 9 5 8 0x4d6c661002edea10b460ea3472be73145b27d506212b⟩
def b56:PLift (Impossible (0x1000810004800000400000000000000,0x4210040008429546050040100000000000000000)):=⟨k 9 6 11 0x564e8c702501e2c3e2c28d894a3580c20619ed0185608e4c745d2d2f96c4011103cd2b054a7ae0010b⟩
def b57:PLift (Impossible (0x1000810004800000001000000000000,0x4210040008429546050040100400000000000000)):=⟨k 9 5 6 0x12940c7657262c32978164a943c06c70cd4c6a3⟩
def b58:PLift (Impossible (0x1000810004800000000000000000000,0x4210040008429546050040100401000000000000)):=⟨k 9 6 11 0x29395e3bc6479c662befea6a0120f2e4a1769569b10b1db03334cce8c48c1a2f73d48810f3806a8049a57ece14d9593a406382891a15a98a2da6e25a9e5bed12695d13⟩
def b59:PLift (Impossible (0x10000401000810004002000000000000000000,0x40008429546050840000000000000000000)):=⟨k 9 3 4 0x46c0938394e3⟩
def b60:PLift (Impossible (0x10000005000810004002000000000000000000,0x40408429546050840000000000000000000)):=⟨k 9 4 5 0xc68f08d609802f97ce83⟩
def b61:PLift (Impossible (0x10000001000810004002000000000000000000,0x4040c429546050840000000000000000000)):=⟨k 9 6 10 0xb68942c1734e154c19753a168a3f4e103c420c26c9110a0cc9fa9531e24c322395070344a93de5606dc92e56e093e52ae8723⟩
def b62:PLift (Impossible (0x401000810004002000000000000000000,0x10040008429546050840000000000000000000)):=⟨k 9 5 10 0x1551200c681940b058b2c88e4e4b9423c38d11043⟩
def b63:PLift (Impossible (0x5000810004002000000000000000000,0x10040408429546050840000000000000000000)):=⟨k 9 3 5 0xf49d72c88fc18⟩
def b64:PLift (Impossible (0x4000001000810004002000000000000000000,0x1004040c429546050840000000000000000000)):=⟨k 9 6 11 0x550f9c249d3509283ce4e4031504063fe70c9e4c84ab1250ba68924420a26550321b15f5200abe1faa2cd6b9566e2eb⟩
def b65:PLift (Impossible (0x1000810004002000000000000000000,0x1404040c429546050840000000000000000000)):=⟨k 9 6 9 0x650b9aa0a055b72023892c90c6b5dac5a8c54d44057e0826d71e8df20af5e9d1b5649eaca6a8d11b590d0b⟩
def b66:PLift (Impossible (0x401000810004000000000000000000000,0x40008429546050842000000000000000000)):=⟨k 9 4 5 0x6c13297ab44144643⟩
def b67:PLift (Impossible (0x1000810004000000000000000000000,0x40408429546050842000000000000000000)):=⟨k 9 6 10 0x3e74a86804a71703628c574f31a43aa06a3476a05f45419b511aa8d681478b63ef21d5030ad1c628d996481d6628b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 138 (s 83 (s 109 b0.down (s 121 b1.down b2.down)) (s 125 (s 124 b3.down (s 139 b4.down (s 134 b5.down (s 144 b6.down b7.down)))) (s 132 b8.down (s 69 (s 123 b9.down (s 137 b10.down (s 121 b11.down (s 127 b12.down b13.down)))) (s 48 (s 139 b14.down b15.down) (s 55 (s 139 b16.down (s 153 b17.down b18.down)) b19.down)))))) (s 123 (s 130 b20.down (s 122 b21.down (s 134 b22.down b23.down))) (s 108 (s 122 (s 134 b24.down b25.down) (s 134 (s 74 b26.down (s 146 b27.down b28.down)) (s 142 b29.down (s 126 b30.down (s 124 b31.down (s 129 b32.down b33.down)))))) (s 88 (s 122 b34.down (s 134 (s 105 b35.down b36.down) (s 130 b37.down (s 142 b38.down (s 78 b39.down (s 81 b40.down b41.down)))))) (s 78 (s 130 b42.down (s 146 (s 148 b43.down (s 153 b44.down b45.down)) (s 134 b46.down (s 126 b47.down b48.down)))) (s 83 (s 158 (s 130 b49.down b50.down) (s 148 (s 146 b51.down b52.down) (s 153 (s 146 b53.down b54.down) (s 68 b55.down (s 58 b56.down (s 48 b57.down b58.down)))))) (s 73 (s 148 (s 130 b59.down (s 122 b60.down b61.down)) (s 130 b62.down (s 122 b63.down (s 146 b64.down b65.down)))) (s 130 b66.down b67.down))))))))

end OMA.AP216.Cube2

namespace OMA.AP216.Cube3
def initR : Nat := 0x1000802004000000000000000000000
def initB : Nat := 0x428544040000000000000000000000
def palCh0 : Nat := 0x646eadaa3da7a83bb4a6352fa39c5943953e999b7a32a4557937a19f4e82935b3a965297588a5d4c48735c504f36866342729d4d833c478d847d986d948c6549458e69518b70403f918854907481444692777f607c8789
def palNc0 : Nat := 0x7ba39924270d3b26bc1f39b82ab69c385f9fa095ac505b2f2da6b237a828473e2e8aa1323c7d439d969e5d4565554ca4aa79594f4d53a2488b7e6473408c98919736948d4e83933f513a4258895c906e498e6963827f74446d707a8784468652927254817788607c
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=false→c 86=true→c 97=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h97 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 86 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h86
    · exact h97
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 90 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h90
def b0:PLift (Impossible (0x409040802004000000000000000000000,0x428544040000000000000000000000)):=⟨k 9 5 8 0x1140ab5597445ce9859262fbaa291aa90dbac2f2b⟩
def b1:PLift (Impossible (0x9050802004000000000000000000000,0x400428544040000000000000000000000)):=⟨k 9 5 10 0x94f885c96cf0ef3e55784b792d560cb3854483d4a8261a81643⟩
def b2:PLift (Impossible (0x19040802004000000000000000000000,0x400438544040000000000000000000000)):=⟨k 9 5 10 0x69a24528dcd114452deb420e311aa1060cac92e158434b⟩
def b3:PLift (Impossible (0x10009040802004000000000000000000000,0x410438544040000000000000000000000)):=⟨k 9 6 11 0x65506ad402df2244eef90ad401213d487197438a19a8718b3da1c0bf46940eabec8122af38510054362466297a5bccf15a41c2a7c9c3f00a4a9933⟩
def b4:PLift (Impossible (0x9040802004000000000000000000000,0x10410438544040000000000000000000000)):=⟨k 9 3 3 0xf4a3559a44b⟩
def b5:PLift (Impossible (0x409010802004000000000000000000000,0x468544040000000000000000000000)):=⟨k 9 4 6 0x14a67402c3db9524e12ba5ca712403⟩
def b6:PLift (Impossible (0x9010802004000000000000000000000,0x400468544040000000000000000000000)):=⟨k 9 6 10 0x14dbaa273cb30e56d5832145894b7fe48bd8dd64b75c19e458944371f254081611d03ab892c95294e6307a3⟩
def b7:PLift (Impossible (0x9100802004000000000000000000000,0x478544040000000000000000000000)):=⟨k 9 6 8 0x84d111dd469ce45847d1f65694e0ba4b445f6412b5a570941b0a84d6b319960b653a2010c0691f419723⟩
def b8:PLift (Impossible (0x409000802104000000000000000000000,0x578544040000000000000000000000)):=⟨k 9 4 6 0x5ad2686aa4455c262f84dd680b6e1663⟩
def b9:PLift (Impossible (0x40009000802104000000000000000000000,0x400578544040000000000000000000000)):=⟨k 9 4 7 0x28d1d4cba52a210b83401ba803043⟩
def b10:PLift (Impossible (0x9000802104000000000000000000000,0x40400578544040000000000000000000000)):=⟨k 9 6 12 0x2a941ee74ca05ba5b9e593054e7f531506af10662ba50385cf85ab04c0e466ac44c8067fa48623426a8e14ef6a9ac06e3⟩
def b11:PLift (Impossible (0xd000812004000000000000000000000,0x578544140000000000000000000000)):=⟨k 9 5 10 0x6a194120ab0ce0c231a26f985ccf3e370534169b94ac951556a3⟩
def b12:PLift (Impossible (0x9000812004000000000000000000000,0x4578544140000000000000000000000)):=⟨k 9 6 9 0x995a356bc1874e1681535f032b21a951455240355bba8f3a53a63348998c6b06192226637c25656b4ed680ad11cd45ff911346301a65c8e55f654723⟩
def b13:PLift (Impossible (0x409000802004000000000000000000000,0x578554140000000000000000000000)):=⟨k 9 4 6 0x6a87f14a63902b1403⟩
def b14:PLift (Impossible (0xd000802004000000000000000000000,0x400578554140000000000000000000000)):=⟨k 9 4 5 0x2150f20cf455085d1843⟩
def b15:PLift (Impossible (0x4009000802004000000000000000000000,0x404578554140000000000000000000000)):=⟨k 9 4 7 0x4a5c4033c684b0087d98003⟩
def b16:PLift (Impossible (0x400009000802004000000000000000000000,0x4404578554140000000000000000000000)):=⟨k 9 5 7 0x14d2551c248b11ba5e32cb52a69954e32cc0d072981a7a0dd3e29c603⟩
def b17:PLift (Impossible (0x9000802004000000000000000000000,0x404404578554140000000000000000000000)):=⟨k 9 5 9 0x12b00d314035ca1fc55f021314c5ea8b370ac700066b0086e3⟩
def b18:PLift (Impossible (0x40001000812004040000000000000000000,0x8428544040000000000000000000000)):=⟨k 9 5 9 0x16b6aa77cf8d76c10936ac970f0a244a6b52475a32143e70e24144678c485ccf3238b⟩
def b19:PLift (Impossible (0x40001000812005000000000000000000000,0x8428544040040000000000000000000)):=⟨k 9 5 7 0x26b550b28204d46e0e0a185361b6559526d741c8eb⟩
def b20:PLift (Impossible (0x40001000812004000000000000000000000,0x8428544041040000000000000000000)):=⟨k 9 6 11 0x2b7ef01220fe5012307690a3a9280c49220bc51235050ebcbb50a073a4d0deb14c9c112655ca68ecded3698ae8017691a094160ba72014c8b⟩
def b21:PLift (Impossible (0x40011000802104000000000000000000000,0x8428554040000000000000000000000)):=⟨k 9 5 10 0xd6bde6c9ae4a97ae5a54bcd764396261b46a680b6a76a29726546be14eb2e3968b03⟩
def b22:PLift (Impossible (0x40011000802004000000000000000000000,0x8428554140000000000000000000000)):=⟨k 9 6 11 0xc93a64990e989a2d45a75cd6c9e3c81d6d60370e458aa472416d5e287712332041f8b0029828dcd9a738a1270ff49411aa16b0db1405d88bddc68af7d2c72ade184206c3⟩
def b23:PLift (Impossible (0x1040401000802004000000000000000000000,0x18428554040000000000000000000000)):=⟨k 9 3 4 0x9372a55c9894b⟩
def b24:PLift (Impossible (0x40401000802004000000000000000000000,0x1000018428554040000000000000000000000)):=⟨k 9 6 12 0x72402fb2f794e0109240f98467f0242252c899e4a8d84565d299c9275c48431b1c52aac1c93149b0ce3980bc82d96cd156692250d6b0490dc1897d656c3⟩
def b25:PLift (Impossible (0x50001000802004400000000000000000000,0x418428554040000000000000000000000)):=⟨k 9 2 2 0x195d54b⟩
def b26:PLift (Impossible (0x50001000802014000000000000000000000,0x418428554040400000000000000000000)):=⟨k 9 5 8 0xe49519f1f18b05441aa9645a5029a40b06c3⟩
def b27:PLift (Impossible (0x50001000802004000000000000000000000,0x418428554050400000000000000000000)):=⟨k 9 6 10 0x195144300a7670a0420542b7a68a878832d326c0a2374552bad154941d3c4ce5e80bf1ba42ba1ea44280a6cd850146cd94eb7543c542b458605af3⟩
def b28:PLift (Impossible (0x40001000802004400000000000000000000,0x10418428554040000000000000000000000)):=⟨k 9 5 7 0x114d3194e62307cfe5918d2482be4e37f532356293ad4b⟩
def b29:PLift (Impossible (0x440001000802004000000000000000000000,0x10418428554040400000000000000000000)):=⟨k 9 6 10 0xf9f6073a36f4a42cf394ce1e66b538ed927d29e86cb6346d6236562e525c454e75a5310e608d40253d0d4b⟩
def b30:PLift (Impossible (0x10040001000802004000000000000000000000,0x410418428554040400000000000000000000)):=⟨k 9 6 11 0x31ba33314e56015a3766735e9c6633ea45a3766735e9b17ea64338a7eb4ac56202f191229d29f3275b588c29cb65109b408d874a344498743⟩
def b31:PLift (Impossible (0x40001000802004000000000000000000000,0x10410418428554040400000000000000000000)):=⟨k 9 6 9 0x627ef24e812f1234d154b1f8b6c8136d3a52dd215d8fae7234da6e94e54b9ca9f2cd46a547312d8b⟩
def b32:PLift (Impossible (0x401000802204000000000000000000000,0x40008428544040000000000000000000000)):=⟨k 9 6 12 0xd5b3c17078d16c8418c897375c7918ed5be4b06100e9586d915266042a15d9ecb64c540685644d9646011375f9c2d86dccf24462b200460e530eab⟩
def b33:PLift (Impossible (0x81040802204000000000000000000000,0x40408428544040000000000000000000000)):=⟨k 9 4 5 0x69e53af8973a30db5443⟩
def b34:PLift (Impossible (0x11040802204000000000000000000000,0x40488428544040000000000000000000000)):=⟨k 9 3 3 0x991da416b⟩
def b35:PLift (Impossible (0x1040802204000000000000000000000,0x40498428544040000000000000000000000)):=⟨k 9 6 8 0x1b0b9aac241f805a84d160d2f4a27083fad737527a5b1f164be1d68568764dd38d9a6b5a4d5af4bd2d20cc643⟩
def b36:PLift (Impossible (0x5000802204000000000000000000000,0x40408468544040000000000000000000000)):=⟨k 9 5 11 0x1920c5cac97a624a41a50c60e1cac06211c289e82482b⟩
def b37:PLift (Impossible (0x1000802204400000000000000000000,0x4040c468544040000000000000000000000)):=⟨k 9 6 9 0x2b3088c29b20149c68ba997d20fc5e4cb9d0100685e2a4190afcb35324223956e05723⟩
def b38:PLift (Impossible (0x4000001010802204000000000000000000000,0x4040c468544040400000000000000000000)):=⟨k 9 4 7 0xedbafae2317984f9904a779e22183⟩
def b39:PLift (Impossible (0x4000001000802204000000000000000000000,0x4040c478544040400000000000000000000)):=⟨k 9 6 10 0x1e9da6ca8a1c2a72c4b2153960cb62059a19f6006e5865520401ea48685d658f26665f9997265401c29d76e10d4b⟩
def b40:PLift (Impossible (0x1000802204000000400000000000000,0x404040c468544040400000000000000000000)):=⟨k 9 6 9 0x8dd51237544a5a66c20002375b015e2021e1f96b95cf0c3215c8d52678074d8aac1a2e3e555eab67996ecd0b⟩
def b41:PLift (Impossible (0x1000802204000000000000000000000,0x404040c468544040400000400000000000000)):=⟨k 9 5 6 0x1943fcbf3c791b28087cbc4048d54f885a93⟩
def b42:PLift (Impossible (0x10000001040802004040000000000000000000,0x40008428544240000000000000000000000)):=⟨k 9 5 11 0x1663994c4e1609400958e2d734c708346c71cb9aad8d1a246b⟩
def b43:PLift (Impossible (0x10000001000802004040000000000000000000,0x40008468544240000000000000000000000)):=⟨k 9 6 9 0x44a1f795389d49ab61290b1e7ea076209bb5a26c2168922756e374e5224008c6be54ac5b2624a74a8f87a3⟩
def b44:PLift (Impossible (0x10000001000802005002000000000000000000,0x40008428544240040000000000000000000)):=⟨k 9 5 9 0x45c9604ee79adf2fd7c1e6a9c31c7eb24e9e1e8cd6ede4cb57be86c3⟩
def b45:PLift (Impossible (0x10000001000803004002000000000000000000,0x40008428544241040000000000000000000)):=⟨k 9 6 9 0x5a957a6870d7305ce8707078c9406e58a7c008192d43a504916860d86f943f8b3cd586006b⟩
def b46:PLift (Impossible (0x10000001000802004202000000000000000000,0x40008428545241040000000000000000000)):=⟨k 9 6 10 0x75f0ab25a7e1aaa5783015a2674af0010b35d5a16405a240802143a4ecb6bd5a0c58298026c3⟩
def b47:PLift (Impossible (0x10000001000802004002000000000000000000,0x40008428545241240000000000000000000)):=⟨k 9 6 7 0xd496a0d17e61b4c50b66f3604160a80562bd573e0cc9e2854f0693224c71a0262a252464cab⟩
def b48:PLift (Impossible (0x10000005000802004800000000000000000000,0x40008428544240042000000000000000000)):=⟨k 9 4 5 0xaaaa508bc5b27aeb204a3⟩
def b49:PLift (Impossible (0x10000001000822004800000000000000000000,0x4000c428544240042000000000000000000)):=⟨k 9 4 5 0xb49a8128c56b07ad10263813⟩
def b50:PLift (Impossible (0x10000001000802004800000000000000000000,0x4000c428564240042000000000000000000)):=⟨k 9 6 12 0x13344b5606a32e311af181928d11e55197aee9928d407e643251a456201c06a84061be4af9afea25dd34db4056816047e683858ef7c64ab10f963a8f8b⟩
def b51:PLift (Impossible (0x10000001000802004000000000000000000000,0x40008428544240842000000000000000000)):=⟨k 9 6 9 0xb566e4983c39dab3722f160f0ee55b66c9ce35ab046346d939b045405f0cce8a1b0deb4ceaad6fb48e639563b8cd58e35813⟩
def b52:PLift (Impossible (0x8000000000100080a014000000000000000000000,0x10040008428544240000000000000000000000)):=⟨k 9 5 8 0x72d8bc896801216049c659829531c8e57e849862a25a3⟩
def b53:PLift (Impossible (0x80000000001000802014000000000000000000000,0x1004000842854c240000000000000000000000)):=⟨k 9 6 10 0x1320b45db255078b642c83e6b248e62b8cd170788e944005531031583a170f85498dc76b898e46c9820902f14172a638786c37ad5656c30cab⟩
def b54:PLift (Impossible (0x200000001040802014000000000000000000000,0x80010040008428544240000000000000000000000)):=⟨k 9 5 8 0x1549707cb632512cb6ab70e2315c30a887cb25d6815c603⟩
def b55:PLift (Impossible (0x200000005000802014000000000000000000000,0x80010040008468544240000000000000000000000)):=⟨k 9 4 6 0x2f9cc2ad24c623d59ac548b⟩
def b56:PLift (Impossible (0x200004001000802014000000000000000000000,0x8001004000c468544240000000000000000000000)):=⟨k 9 5 8 0x6489c168f3c486df5f18f3c419b56099a72c66c24046e31cb509ca8880903⟩
def b57:PLift (Impossible (0x200000001000802014000000000000000000000,0x8001004400c468544240000000000000000000000)):=⟨k 9 6 8 0x651108f3c4198a9115164470305a5507062170989a05438298dd2604806232a84f82a116e3⟩
def b58:PLift (Impossible (0x1040802014000000000000000000000,0x80210040008428544240000000000000000000000)):=⟨k 9 5 7 0x1494182c2203dc9504b044b05140d823ac2c6b⟩
def b59:PLift (Impossible (0x401000802014000000000000000000000,0x80210040008468544240000000000000000000000)):=⟨k 9 5 7 0x3538a0fd6695223318b3d4074a804883a448f9c508b⟩
def b60:PLift (Impossible (0x1000802014000000000000000000000,0x80210040408468544240000000000000000000000)):=⟨k 9 6 10 0x35710672a01ab04914d396335cf04826808dabc419996847930f78324f5448254cb06232a64a33aad59bd011916e3⟩
def b61:PLift (Impossible (0x4000000001040802004800000000000000000000,0x10040008428544250000000000000000000000)):=⟨k 9 4 5 0x47480eaa07bae1831582886b⟩
def b62:PLift (Impossible (0x4000000401000802004800000000000000000000,0x10040008468544250000000000000000000000)):=⟨k 9 4 6 0x2a01ef2a440e23c48b⟩
def b63:PLift (Impossible (0x4004000001000802004800000000000000000000,0x10040408468544250000000000000000000000)):=⟨k 9 5 9 0x15933c984032410b0469c45453c06a90390118cd0388eafd409c3⟩
def b64:PLift (Impossible (0x4000000001000802004800000000000000000000,0x14040408468544250000000000000000000000)):=⟨k 9 6 9 0x6757cfd5012304bd71e75089cb9996e594df2e189964019ce44ecbb5d033c8624400dab⟩
def b65:PLift (Impossible (0x1000802004c00000000000000000000,0x4010040008428544250000000000000000000000)):=⟨k 9 4 4 0xa281307c116ca23⟩
def b66:PLift (Impossible (0x11000802004800000000000000000000,0x4010040008428544250400000000000000000000)):=⟨k 9 4 5 0x32292843cc17192ade94c3⟩
def b67:PLift (Impossible (0x1040802004800000000000000000000,0x4010040018428544250400000000000000000000)):=⟨k 9 4 6 0x6e50f2db800b044647044fc3⟩
def b68:PLift (Impossible (0x1000802004800000000000000000000,0x4010040018468544250400000000000000000000)):=⟨k 9 6 13 0x638bd4271e788331ca02e1091e3e5865288216abf5b7c8420aa04ce5138270b04817d5a2437543e0e1e8e1699ed9dbc460a088faba5f1c3c486e3⟩
def b69:PLift (Impossible (0x1040802004000000000000000000000,0x10040008428544250800000000000000000000)):=⟨k 9 4 6 0x2a659f993d2d8f87cb612b4815c603⟩
def b70:PLift (Impossible (0x5000802004000000000000000000000,0x10040008468544250800000000000000000000)):=⟨k 9 3 4 0x1b9440b51c7⟩
def b71:PLift (Impossible (0x4000001000802004000000000000000000000,0x1004000c468544250800000000000000000000)):=⟨k 9 5 7 0x367ccb52960b6046079481e1da119974992c5c4a1da980c26ed08fab⟩
def b72:PLift (Impossible (0x1000802004000000000000000000000,0x1404000c468544250800000000000000000000)):=⟨k 9 6 10 0x6af5390207160892d2f2e1ea5245e3c2a5b5723dca1713546a304a773c4665a2f1daf91a10f3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 123 (s 114 (s 130 b0.down (s 112 b1.down (s 124 b2.down (s 136 b3.down b4.down)))) (s 112 (s 130 b5.down b6.down) (s 116 b7.down (s 92 (s 130 b8.down (s 138 b9.down b10.down)) (s 100 (s 122 b11.down b12.down) (s 130 b13.down (s 122 b14.down (s 134 b15.down (s 142 b16.down b17.down))))))))) (s 138 (s 100 (s 78 b18.down (s 84 b19.down b20.down)) (s 124 (s 92 b21.down b22.down) (s 130 (s 144 b23.down b24.down) (s 136 (s 82 b25.down (s 88 b26.down b27.down)) (s 82 b28.down (s 142 b29.down (s 148 b30.down b31.down))))))) (s 93 (s 130 b32.down (s 114 (s 127 b33.down (s 124 b34.down b35.down)) (s 122 b36.down (s 82 b37.down (s 146 (s 112 b38.down b39.down) (s 58 b40.down b41.down)))))) (s 148 (s 78 (s 114 b42.down b43.down) (s 73 (s 84 b44.down (s 96 b45.down (s 81 b46.down b47.down))) (s 83 (s 122 b48.down (s 101 b49.down b50.down)) b51.down))) (s 88 (s 163 (s 99 b52.down b53.down) (s 153 (s 114 b54.down (s 122 b55.down (s 134 b56.down b57.down))) (s 114 b58.down (s 130 b59.down b60.down)))) (s 83 (s 158 (s 114 b61.down (s 130 b62.down (s 146 b63.down b64.down))) (s 82 b65.down (s 124 b66.down (s 114 b67.down b68.down)))) (s 114 b69.down (s 122 b70.down (s 146 b71.down b72.down)))))))))

end OMA.AP216.Cube3

namespace OMA.AP216.Cube4
def initR : Nat := 0x1000800040000000000000000000000
def initB : Nat := 0x42a5c4000000000000000000000000
def palCh0 : Nat := 0x39a928af262d1fb12fbcaaa6b6b5ad9bac2e48a3a53a3633a760a4313ba8614234a03735a17263739a9e648a419470937d849d6e403e988c4375744a5557974f4b827a537f3d505c4787599545903f999f81547b5b6c4e805f4c8d868b9183588f46524d566577927e518e888944
def palNc0 : Nat := 0x29beac2b21af2d2e34a5322cae383042ab272f3a41a048a7a931a3339ba839a635a13b363761985d846e3e9e749d739570934b47404397604a9f3d949a87575063557d905c72997f4e458c7582918f3f7b64927e56838a534480594f8e528b5f546c8d655b89467a864c88584d778151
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=false→c 109=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h103 h109 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 90 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h90
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 103 ∨ i.val = 109 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h103
    · exact h109
def b0:PLift (Impossible (0x4003000808050000000000000000000000,0x42a5c4000000000000000000000000)):=⟨k 9 5 6 0x49d090308945391a29a547e3c554a8c4aab⟩
def b1:PLift (Impossible (0x3000808050000000000000000000000,0x400042a5c4000000000000000000000000)):=⟨k 9 6 11 0x13982e5b73904566536a8f8a4c46a771e5548ca690daacf84d94bce478e4d144092b34556fc91e7236ac468f24f3594d907c52e796ad159274fc1968aa00894aac6b⟩
def b2:PLift (Impossible (0x3000808040800000000000000000000,0x42a5c4010000000000000000000000)):=⟨k 9 5 8 0xa4b64580dc43974912c56461cd34454e16a3f2db385c40108b⟩
def b3:PLift (Impossible (0x103000808040000000000000000000000,0x42a5c4010800000000000000000000)):=⟨k 9 5 10 0x31a5c9a6a796257387100c1adc3130c106e2a04c4b72⟩
def b4:PLift (Impossible (0x3000808040000000000000000000000,0x10042a5c4010800000000000000000000)):=⟨k 9 6 11 0x14923da93912d55a68f372f930b53ec831cb6c89675acd59a55a11d55586d78d3a5c6e9aac59aad529f080c750267565aadf18309a758aa385c19ad1e1d033f2deb⟩
def b5:PLift (Impossible (0x4003000800050000000000000000000000,0x42a5cc000000000000000000000000)):=⟨k 9 6 10 0x48bd32385c87b9118e5633a5f58745cd9479829822ec68969a05913017785e88845d570d77300a6c4ae8c100a8da9c65cb8cbde228b07e3⟩
def b6:PLift (Impossible (0x400b000810040000000000000000000000,0x42a5cc010000000000000000000000)):=⟨k 9 5 8 0x6e5b2944aa5ba3954264c0e67370e21562b51e3⟩
def b7:PLift (Impossible (0x400b000800040400000000000000000000,0x42a5dc010000000000000000000000)):=⟨k 9 5 8 0x82230546e9abcc02278a51e302c1244e1abf6b⟩
def b8:PLift (Impossible (0x400b000800040000000000000000000000,0x42a5dc010400000000000000000000)):=⟨k 9 6 10 0x3c9d0771a9a44e02e6135462b653e14645ee70f140c548d147e59e6a9c6f8aa51b6d4ce9702c269130e6c3⟩
def b9:PLift (Impossible (0x44003000800040000000000000000000000,0x842a5cc010000000000000000000000)):=⟨k 9 6 9 0xf387da45aa7276583f73a71a23345ba761a34e2b952660cb207f25cd96540cdcb49a1926073f6390304b⟩
def b10:PLift (Impossible (0x4103000800040000000000000000000000,0x4000842a5cc010000000000000000000000)):=⟨k 9 6 11 0x252cb8369a0cc01cd8fab67b6899266a40ef233cc9e17c58c2ec32e0d78b270e6298f16c73583b5e04b4ca33012f108c12ee540cdcb⟩
def b11:PLift (Impossible (0x4003000800040800000000000000000000,0x4010842a5cc010000000000000000000000)):=⟨k 9 5 7 0x18922e27d861b2427d0e596456c396a4dd48ba25cb952660f2b⟩
def b12:PLift (Impossible (0x4003000800040000000000000000000000,0x4010842a5cc010800000000000000000000)):=⟨k 9 6 10 0x319ada02639e7cb0c8976197cac9b36372c54c48b0ca446ced6258ab66c6e5864c62e423c6a8e5159ed3db659707983caeeb⟩
def b13:PLift (Impossible (0x43000800041000000000000000000000,0x400042a5cc000000000000000000000000)):=⟨k 9 4 7 0x197503f47648a1982dd6c9996eb20eb42⟩
def b14:PLift (Impossible (0x3004800041000000000000000000000,0x404042a5cc000000000000000000000000)):=⟨k 9 4 5 0x32dc25288c113f6b34b1cd2210783⟩
def b15:PLift (Impossible (0x400003000800041000000000000000000000,0x404042e5cc000000000000000000000000)):=⟨k 9 5 8 0x28f0d0b6f91a2442e081ab21af555b2503e529a9836412dadd582002ccb⟩
def b16:PLift (Impossible (0x40003000800041000000000000000000000,0x40404042e5cc000000000000000000000000)):=⟨k 9 6 10 0xa536e35c53a39ce07aff28a81abaa9cf13826cb6c85c3e424c22de2304b40ace523c94a13aa84eb91c290d72d6b⟩
def b17:PLift (Impossible (0x3000800041000000000000000000000,0x44404042e5cc000000000000000000000000)):=⟨k 9 6 10 0xea80f6b9217acc90906730550211205b581eb424556e838274a652304d822e3b6d7ad6b⟩
def b18:PLift (Impossible (0x3000800060800000000000000000000,0x400042a5cc001000000000000000000000)):=⟨k 9 5 7 0xd97a13db20c7a91913008d74b548e152948d40a90cb62dcb⟩
def b19:PLift (Impossible (0x3001800060000000000000000000000,0x400042a5cc001800000000000000000000)):=⟨k 9 5 9 0x72256c6e6648b1c970112e0bf4dd1f72da25ed639f261837556ed788d4a5adcb⟩
def b20:PLift (Impossible (0xb000810060000000000000000000000,0x400042b5cc001800000000000000000000)):=⟨k 9 3 5 0x14249d69566b⟩
def b21:PLift (Impossible (0xb000800060000000000000000000000,0x400042b5dc001800000000000000000000)):=⟨k 9 6 11 0x14913dde04ac98dabcadb7c2a49802e920cd878cd2d0cae995a9b2bf2e80b876b22eb245e5ea71905743475396a7a9dac4b⟩
def b22:PLift (Impossible (0x3000800060040000000000000000000,0x400842b5cc001800000000000000000000)):=⟨k 9 6 10 0x36d6bc4e044603393058315ac04b132332d26e04ae158128d4d31db225e26848f6bc00902e2b⟩
def b23:PLift (Impossible (0x3000800060000000000000000000000,0x400842b5cc001840000000000000000000)):=⟨k 9 6 10 0x1362f1a110ad02e7247d669b971a98942a77855ae1479b96835cf32e0b1573d720c91ca44bacb1fc8486f5c8131665a0d5a90ea95f65cf2e4a586252991b169911204bc86b8aceb⟩
def b24:PLift (Impossible (0x3000800840080000000000000000000,0x400042a5cc021000000000000000000000)):=⟨k 9 6 8 0x33412c5bf0b2273620e5453540358bb023465d72b743cdaa3e3f34262bc51541c1666b79b98deb⟩
def b25:PLift (Impossible (0xb000800140080000000000000000000,0x400042a5cc821000000000000000000000)):=⟨k 9 3 6 0xc4a81284f9d548⟩
def b26:PLift (Impossible (0x3000800140080000000000000000000,0x400842a5cc821000000000000000000000)):=⟨k 9 6 9 0x128d42cd72ad9a211a332b858bc18959cd3ee134ab1f04b45b35dacdf23e1bad572429868d0908e46c465924459f89a2d0b⟩
def b27:PLift (Impossible (0x3000802040080000000000000000000,0x400042a5cc921000000000000000000000)):=⟨k 9 5 8 0x8dca32ad36c813e3926eb753389c08659255b8a4c6ca04d69eb⟩
def b28:PLift (Impossible (0x3000800040080000000000000000000,0x400042a5ce921000000000000000000000)):=⟨k 9 6 10 0x5299d0ad3743cc08aab4aa1bd566bb4b162319b54ca05ff23cdebfcd5217741cc7281f6a712b0ad06850df0a1ce68cb⟩
def b29:PLift (Impossible (0x80003000800040004000000000000000000,0x400042a5cc021080000000000000000000)):=⟨k 9 4 5 0x9c506394005f676b85856adcb⟩
def b30:PLift (Impossible (0x203000800040004000000000000000000,0x8400042a5cc021080000000000000000000)):=⟨k 9 5 9 0x114098e7cb49d7906088048385338042559adcb65bbd0995066563⟩
def b31:PLift (Impossible (0x20000003000800040004000000000000000000,0x8420042a5cc021080000000000000000000)):=⟨k 9 6 9 0x16d9386432f5f061f25eb6bcb866b08cfc991caa83383089c26702d06837e81c7db231cad19e6b24ae6eb6adcb⟩
def b32:PLift (Impossible (0x3000800040004000000000000000000,0x2008420042a5cc021080000000000000000000)):=⟨k 9 5 7 0x25b00a0d82a82a9ed5cd396393eec5b58240b⟩
def b33:PLift (Impossible (0x80003000800040000200000000000000000,0x400042a5cc021084000000000000000000)):=⟨k 9 6 8 0xd43f13ae2f151a5a1976bb4e4b409026d2d31ae1ba673b4c52d5140355b9515c59ed33c99c2e49cd2b⟩
def b34:PLift (Impossible (0x203000800040000200000000000000000,0x8400042a5cc021084000000000000000000)):=⟨k 9 5 10 0x18928932c964eb8ac954aa9abb958e19edb08584d526aee4f59ed64b16b401a341accb⟩
def b35:PLift (Impossible (0x3000800040000200000000000000000,0x8420042a5cc021084000000000000000000)):=⟨k 9 6 9 0x2b305756bc35ce13d66589c66ac6c3078b179e7c60b3454eb9542c4bdac566a52b7a568352f32dcb⟩
def b36:PLift (Impossible (0x203000800040000010000000000000000,0x400042a5cc021084200000000000000000)):=⟨k 9 5 8 0x1edb1c93231ec0cd41e0c17820f532de9a9b6d41600b⟩
def b37:PLift (Impossible (0x203000800040000000000000000000000,0x400042a5cc021084210000000000000000)):=⟨k 9 6 10 0xb4edf298acd355829863c80c89680cb0ca17012277558ae6b0c8e44865992a18e1b53b0590241b578b1cf9690241ad3⟩
def b38:PLift (Impossible (0x3000800040000000000000000000000,0x420042a5cc021084200000000000000000)):=⟨k 9 4 8 0x2a8a4cb81e09a9da40113067240b⟩
def b39:PLift (Impossible (0x89000802040000000000000000000000,0x242a5c4000000000000000000000000)):=⟨k 9 6 9 0x79faf5f531d57178a8d2c9409c14073478f2ac190d6bfd63863c5ca8e0d1aff1a2e86bc39d4d1a18d818d55623⟩
def b40:PLift (Impossible (0x80400009000802040000000000000000000000,0x8242a5c4000000000000000000000000)):=⟨k 9 6 10 0x1b7d64928924587314f17a955c1acc3689112e98b1c60a9f4badb25294a7f5baa84af952443⟩
def b41:PLift (Impossible (0x600009000802040000000000000000000000,0x8000008242a5c4000000000000000000000000)):=⟨k 9 5 9 0x3b78b484125cfa421b9d170dae704956200b0da552414c369f730744a39a1cc8b⟩
def b42:PLift (Impossible (0x400009000822040000000000000000000000,0x8020008242a5c4000000000000000000000000)):=⟨k 9 5 9 0x44be5b8428824cadb254dca1aa732233cd0c69d8dcbd324129853⟩
def b43:PLift (Impossible (0x400009000802040000000000000000000000,0x8020008242a5e4000000000000000000000000)):=⟨k 9 6 9 0x2488da02226805081ac96037c9ac96b5f2c1d769108c0844f5214ebcd4e834119aa571a472863b64bdf006560a4752e6ad5d5496a3⟩
def b44:PLift (Impossible (0x409000802040000000000000000000000,0x40008242a5c4000000000000000000000000)):=⟨k 9 6 13 0x6a4ddab72e73252351d345bf7b852cd748a9e9ee573443a13009d8e3d20c9564980278908bd198de225c074f408d568571a15e2933c17d622522789068b445dada631d68010e4b⟩
def b45:PLift (Impossible (0x9010802040000000000000000000000,0x40048242a5c4000000000000000000000000)):=⟨k 9 6 8 0xab57a9ee6a90924951ab3903b59304c451ad6d5b24412f1053aa71b8c122914703948112b⟩
def b46:PLift (Impossible (0x14009000802040000000000000000000000,0x40048243a5c4000000000000000000000000)):=⟨k 9 5 8 0x8b48450d78b71a1cd1f672faae66d0cad1e5a9024a674fd4269d32b35bda74d29933⟩
def b47:PLift (Impossible (0x4000010009000802040000000000000000000000,0x40448243a5c4000000000000000000000000)):=⟨k 9 5 8 0x1f3f4238a0690d92f48a1081b24825623528d7873⟩
def b48:PLift (Impossible (0x10009000802044000000000000000000000,0x400040448243a5c4000000000000000000000000)):=⟨k 9 4 7 0x26e289388840dc6891ab29bc4412b⟩
def b49:PLift (Impossible (0x10009000802040000000000000000000000,0x400040448243a5c4004000000000000000000000)):=⟨k 9 6 11 0x64e9351aa5624250e6ab68b6d35e9b5ebc50840c38e4f06a0e0e424a0a62b3da35dbda92b253ad2d56c52a8840e0984d4aa556f94da6ad32f5e29558a246afa6420723⟩
def b50:PLift (Impossible (0x9000802040000000000000000000000,0x41048243a5c4000000000000000000000000)):=⟨k 9 2 2 0x354a⟩
def b51:PLift (Impossible (0x40001800802240000000000000000000000,0xa42a5c4000000000000000000000000)):=⟨k 9 4 7 0x6acd1f00ba32046406af56a3⟩
def b52:PLift (Impossible (0x1800802240000000000000000000000,0x4000a42a5c4000000000000000000000000)):=⟨k 9 6 12 0x179714aa39ac4a738c970f3b53980c37269c6678960898037e14d00d693843496a1069e314d92e9826e91a6a4d4675f654e4340b8d614b4e76d918b3b2c130e14e6b97600c4b⟩
def b53:PLift (Impossible (0x81000802240000000000000000000000,0xac2a5c4000000000000000000000000)):=⟨k 9 6 10 0x12526e5e13509d0442bb2d978bd04e20c5b04779801f8d56022a3d2c54d862c9522b4351c0fad560f002a6ccb365e2d9ea988c992c70c623⟩
def b54:PLift (Impossible (0x8001000802240000000000000000000000,0x8ac2a5c4000000000000000000000000)):=⟨k 9 6 9 0x232e3325ded51b1a25cc6988d26a82c9902bb5d08446ee384cb83635211d960b256b53e250013a5128188fadd556c410d305a6208068c15e60a9597e3⟩
def b55:PLift (Impossible (0x8000000201000802240000000000000000000000,0x808ac2a5c4000000000000000000000000)):=⟨k 9 5 7 0xcb63336cd5459620b652ae2b5070d0d398b35993⟩
def b56:PLift (Impossible (0x201000802240000000000000000000000,0x800000808ac2a5c4000000000000000000000000)):=⟨k 9 6 10 0x355563b98d1d92f0b2bcb2ea707e2e25447352a4ad23bc905664c54f8a0295538dcf5717476505d13⟩
def b57:PLift (Impossible (0x1080802240000000000000000000000,0x828ac2a5c4000000000000000000000000)):=⟨k 9 5 9 0xca1cb0e71aee9267b973af0ca4b3cd9296a91a5d70459d4a48d382c2b⟩
def b58:PLift (Impossible (0x801000802240000000000000000000000,0x828acaa5c4000000000000000000000000)):=⟨k 9 5 8 0x76d2813e100cbeaa52826db21fc4cf736cd193fdf6464d469b66b⟩
def b59:PLift (Impossible (0x1000802240000000000000000000000,0x8a8acaa5c4000000000000000000000000)):=⟨k 9 6 8 0xc48ac6529857bce5e1eaf8027198cc730a21ba099a8d04d2c8ec38fc0d351e30b547ea640ae11a67971a44cfab⟩
def b60:PLift (Impossible (0x8001001802040000200000000000000000,0xa42a5c4200000000000000000000000)):=⟨k 9 5 8 0x896d5005964a9964abf732cce789cd153c9c39542cea581f9a28918f00b0e0b⟩
def b61:PLift (Impossible (0x201001802040000200000000000000000,0x800a42a5c4200000000000000000000000)):=⟨k 9 5 8 0x31aca918dd713aec78b5297532553928d6196bc2b0e6190a53d570a91f3⟩
def b62:PLift (Impossible (0x1001802040000200000000000000000,0x820a42a5c4200000000000000000000000)):=⟨k 9 6 8 0x1190273e9e146f50e74ce89ae86e96605e8b6ab8bd3a21786d4a81c5e578596d42f89a1bd21c22db016815b8cad26b83e4d68d4b⟩
def b63:PLift (Impossible (0x200201001802040000000000000000000000,0xa42a5c4200000200000000000000000)):=⟨k 9 5 10 0x1a92a4661986659a932793018ad76582a19088a9f2ec22c23182982a02e0b⟩
def b64:PLift (Impossible (0x201001802040000000000000000000000,0x20000a42a5c4200000200000000000000000)):=⟨k 9 6 9 0xd4f30169112d023182d2216733a48978228c8b3018e0bb5166036634eb3872daa582d823ab1964b9dad822caaeb⟩
def b65:PLift (Impossible (0x1001802040080000000000000000000,0x20a42a5c4200000200000000000000000)):=⟨k 9 4 6 0x1990185d58b85d400e6f5417a3⟩
def b66:PLift (Impossible (0x1001802060000000000000000000000,0x20a42a5c4200080200000000000000000)):=⟨k 9 4 6 0x22bf786057b50a1b31c9b20b⟩
def b67:PLift (Impossible (0x1001802040000000000000000000000,0x20a42a5c4220080200000000000000000)):=⟨k 9 7 9 0x1d90af0c822501ae58f6a65c0693608d9ae63305a701a3946cdd9b8d6699e1815d15172f92759eaee66ce0b96b3979d24980c16b285386020788d918580f97af03952b285dd86382f47e3⟩
def b68:PLift (Impossible (0x501000802040000000000000000000000,0xa42b5c4200000000000000000000000)):=⟨k 9 5 10 0x18aa540d8190be494a81d37ca950c523d91560e001029fd28d71a3⟩
def b69:PLift (Impossible (0x400101000802040000000000000000000000,0x40a42b5c4200000000000000000000000)):=⟨k 9 6 9 0x6a9adf3acee42ba1959b07691c28d5e9248cce9fd12b14cd54d130a3a1131186d83a502f71aa7485b2cc47a3⟩
def b70:PLift (Impossible (0x181000802040000000000000000000000,0x40040a42b5c4200000000000000000000000)):=⟨k 9 4 6 0xc6e5f4ba3460e409e0⟩
def b71:PLift (Impossible (0x101080802040000000000000000000000,0x40048a42b5c4200000000000000000000000)):=⟨k 9 6 10 0x1924c7a3e72b0ae193afb90a61963f2b0ad9214a59a952a42b45261d70a38e4b31a94e2867b5781de120424ea8d792b8f26be6eb2231623⟩
def b72:PLift (Impossible (0x101000802040000000000000000000000,0x40048a4ab5c4200000000000000000000000)):=⟨k 9 6 11 0xd70ff96bc470256a5076e57a21586891caeb6bfd569be6efd04462c46c37d449b942a0e06394004c2b⟩
def b73:PLift (Impossible (0x100080a050000000000000000000000,0x10a42b5c4200000000000000000000000)):=⟨k 9 4 5 0x3335c56024b4d9b032604⟩
def b74:PLift (Impossible (0x80000000201000802050000000000000000000000,0x10a42b5cc200000000000000000000000)):=⟨k 9 4 6 0x5640f61730c19ba780cc981066810ebc1b3⟩
def b75:PLift (Impossible (0x201000802050000000000000000000000,0x8000000010a42b5cc200000000000000000000000)):=⟨k 9 6 10 0x5911b74cce54acc93f21864eb2033c9b30cc3e7023ad58b482d16eb99ca864006c0559058931c81f5508943064d954bb10e0f2b⟩
def b76:PLift (Impossible (0x1800802050000000000000000000000,0x30a42b5cc200000000000000000000000)):=⟨k 9 6 10 0x115419d172b45fbd660bc55272c74ce6877cf55419782961d304697bb8c2cac078ab483c03ed3af154958edc195853⟩
def b77:PLift (Impossible (0x1040802050000000000000000000000,0x30ac2b5cc200000000000000000000000)):=⟨k 9 5 8 0x199014749a8374f03c2f1e20a70bc83f564b97c1d4053⟩
def b78:PLift (Impossible (0x1000802051000000000000000000000,0x30ac6b5cc200000000000000000000000)):=⟨k 9 5 10 0x5a6b4a90cd1f55e59d87578505f64a860130585305aadd726384e11d603fc9b3⟩
def b79:PLift (Impossible (0x1000802050000000000000000000000,0x30ac6b5cc201000000000000000000000)):=⟨k 9 5 6 0x84a2038205549b38756868a3382f5426a8c469d2332e6e3⟩
def b80:PLift (Impossible (0x40001000802040040000000000000000000,0x10a42b5c4210000000000000000000000)):=⟨k 9 5 9 0x22a5840c1c2bd571b2d46010b996da3d0d5a9ac08ab2db344322⟩
def b81:PLift (Impossible (0x10000001000802040040000000000000000000,0x4010a42b5c4210000000000000000000000)):=⟨k 9 6 16 0x19b01b28c6cc0c2b2cc0a175ce937805dafce7254d66b1c0b25727393a2ae0008b988c942f254668981a270b9abc9f3d2d7337c25bbbf30481655e6d5bc4f893e40c8b⟩
def b82:PLift (Impossible (0x1010802040040000000000000000000,0x1004010a42b5c4210000000000000000000000)):=⟨k 9 3 7 0x84a9f604e8c0240⟩
def b83:PLift (Impossible (0x1000802040040000000000000000000,0x1004010a43b5c4210000000000000000000000)):=⟨k 9 6 11 0x8b5c9aff562e02379cd531e8b8e005709a02a2b5c9abb18046435af4662ac7449d70321a5dc098d6e9304be48cc081963c0f0b⟩
def b84:PLift (Impossible (0x200001000802040000008000000000000000,0x10a42b5c4210040000000000000000000)):=⟨k 9 4 8 0x1973a10142b9ad52a01757cb43c2⟩
def b85:PLift (Impossible (0x1000802040000208000000000000000,0x20010a42b5c4210040000000000000000000)):=⟨k 9 5 8 0x2a526a17ca0a21c3011989c185354e168b43⟩
def b86:PLift (Impossible (0x1000802040000008000000000000000,0x20010a42b5c4210040200000000000000000)):=⟨k 9 6 12 0x44d16190f6cd2d63b7d8a4029a51a72c2cd4e502a60f46b2ea82d2e10c0724c9685615f2b26cd1fad54bb853ee714e140e60488ecbf5970a9122c899af561052f3⟩
def b87:PLift (Impossible (0x1000802040000000000000000000000,0x10a42b5c4210040008000000000000000)):=⟨k 9 6 10 0xc75712180cd46f81a4746614fcc56b2b9654c56890176b4082736cf80c957f5f921a8df309c50190e6b⟩
def b88:PLift (Impossible (0x2010808002c0000000000000000000000,0x242a5c6000000000000000000000000)):=⟨k 9 4 8 0xf4ad1d7a403b36e028f059fa6cb5da63⟩
def b89:PLift (Impossible (0x201080800240000000000000000000000,0x242a5c6080000000000000000000000)):=⟨k 9 6 13 0xbb46fd251b0586609b8c582f8cf99900435da55c182cc6c7e5bafce536c98618b3d406258247bb2b1e6b35d3dd00e4799f49d153638e40683⟩
def b90:PLift (Impossible (0x2000001080800260000000000000000000000,0x20242a5c6000000000000000000000000)):=⟨k 9 5 8 0x3caed921d530c60ab0ce25c2846c1ee02467c⟩
def b91:PLift (Impossible (0x2000001080800240000000000000000000000,0x20242a5c6020000000000000000000000)):=⟨k 9 6 10 0x325d299e281a650835f8cb3a036af3a51260a432e958296a34b8569482ba51205919804f8e16986078c2c74a9c0e6e3⟩
def b92:PLift (Impossible (0x1080800260000000000000000000000,0x200020242a5c6000000000000000000000000)):=⟨k 9 6 12 0x425bbc2547846b2c6e611d74c3c9f0d800b9a2a95965b459b1ed5166b84b7308a9824583ce12039192b1d8949396ac214e6032b149576380a2c4b⟩
def b93:PLift (Impossible (0x200000001080800240200000000000000000000,0x200020242a5c6020000000000000000000000)):=⟨k 9 4 7 0x16ba7bab31482b064e8181b1d689643⟩
def b94:PLift (Impossible (0x200000001080800240000000000000000000000,0x200020242a5c6020200000000000000000000)):=⟨k 9 6 10 0x5539e780d3a2ae0a9417e4c335d2b1ee4a9e4b7a71042406f8f8b32430ad261a8da2b1cd32cae5083365f8c1280862904a97a5ff3⟩
def b95:PLift (Impossible (0x1080800240200000000000000000000,0x20200020242a5c6020000000000000000000000)):=⟨k 9 6 11 0x1d4d93de549814c24a9a7ca15c9804ece1215e21c89b04ec826b963c86670b25dd90495bad12c3686d9e714eb499bd0d990f4fcb090ae8b⟩
def b96:PLift (Impossible (0x20000000001080800240000000000000000000000,0x20200020242a5c6020200000000000000000000)):=⟨k 9 5 8 0x74c13d42999ea8b3ece8b0a5d11ae9dd3c5e029a642ba29a76ba7d3c87f3⟩
def b97:PLift (Impossible (0x1080800240000000000000000000000,0x2020200020242a5c6020200000000000000000000)):=⟨k 9 6 11 0x12c095fc90cebe5666097390367a70dba7be05109d122b3068402b094b54858358266ac7b8666a5a39570d435f9599d659884e79d1433⟩
def b98:PLift (Impossible (0x1080820050000000000000000000000,0x242a5c6200000000000000000000000)):=⟨k 9 5 7 0x5c98b5e2c14a14c092c0e4314c2c0fc6894d0a49719a2e55294a8806e3⟩
def b99:PLift (Impossible (0x1080820040800000000000000000000,0x242a5c6210000000000000000000000)):=⟨k 9 5 7 0x7cf86c95f3451a0391aa64a8ac62b51367a3cb⟩
def b100:PLift (Impossible (0x101080820040000000000000000000000,0x242a5c6210800000000000000000000)):=⟨k 9 5 9 0x394815789c98b1be5c697891e3e58291f886f46ab8d38d86f97af428a6b⟩
def b101:PLift (Impossible (0x1080820040000000000000000000000,0x10242a5c6210800000000000000000000)):=⟨k 9 6 11 0x1ed509942501acd788aa6b85d2d168d5100a00b25c2956c9474b2a1266a37891f2bce82931657759e4a814148fe0a8ebba91f290b1be4eff2d2b⟩
def b102:PLift (Impossible (0x1080800042000000000000000000000,0x242a5e6200000000000000000000000)):=⟨k 9 4 5 0xf5a27cb9f860350b32⟩
def b103:PLift (Impossible (0x1080800060800000000000000000000,0x242a5e6202000000000000000000000)):=⟨k 9 4 5 0x1116f640b4888ba13a2⟩
def b104:PLift (Impossible (0x1080800060040000000000000000000,0x242a5e6202800000000000000000000)):=⟨k 9 4 6 0x10b49fc9d48c52c3226eac00b⟩
def b105:PLift (Impossible (0x1080800060000000000000000000000,0x242a5e6202840000000000000000000)):=⟨k 9 6 8 0x2a2bb5ca64f342ac322604ebcac4e5ca64a83ad1715a2e7a5675f2ad2800a4896391017b5c3⟩
def b106:PLift (Impossible (0x1080800040020000000000000000000,0x242a5e6222000000000000000000000)):=⟨k 9 5 8 0xf4da7c7a9a2d5588684b92b9cc6f1316346588f5347e2c7bae541990908c0b⟩
def b107:PLift (Impossible (0x1280800040000000000000000000000,0x242a5e6222020000000000000000000)):=⟨k 9 6 11 0x498a10e0192345645d7c08b1c8e58b6024058a7809d1324a71d8e520bc33af1866c0041ca50b⟩
def b108:PLift (Impossible (0x201080800040200000000000000000000,0x262a5e6222020000000000000000000)):=⟨k 9 5 10 0x91252926bc19252126d9e1baedfaa1dc483444dd40b32e120c73ec2164ae483⟩
def b109:PLift (Impossible (0x200001080800040200000000000000000000,0x20262a5e6222020000000000000000000)):=⟨k 9 6 13 0xe642d2f74e1d25e47d2052f4084159e47849b2c89d62b7383c5aa8f0e855e885856e5ea418add78685b582c04856ef22c0b⟩
def b110:PLift (Impossible (0x1080800040200000000000000000000,0x20020262a5e6222020000000000000000000)):=⟨k 9 5 10 0x233242a113b008d769cac3f3d57094ca6b9dcf02b2d46f1050b3⟩
def b111:PLift (Impossible (0x1080800040000000000000000000000,0x262a5e6222220000000000000000000)):=⟨k 9 4 7 0x124c8b225d4887928d19644d53c0c80b⟩
def b112:PLift (Impossible (0x10108002c0000000000000000000000,0x24aa5c6000000000000000000000000)):=⟨k 9 6 10 0x1495bc968cda385765ce466ad703c77930c2bbbad967368e64e984355c3fab4ba504cde82078d560b45bad623⟩
def b113:PLift (Impossible (0x1010800242000000000000000000000,0x24aa5c6080000000000000000000000)):=⟨k 9 5 8 0x6a0719aa7e18b03326c2f3e7fa62c922b56b90f496b⟩
def b114:PLift (Impossible (0x1010800240000080000000000000000,0x24aa5c6082000000000000000000000)):=⟨k 9 6 10 0x11160a896544ba199ad12a1e102f3e7fa0a699a2050470c5725de74ed4a21107981b167983f05af0b553cedeb4b451e2d08af8133⟩
def b115:PLift (Impossible (0x1010800240000002000000000000000,0x24aa5c6082000080000000000000000)):=⟨k 9 5 8 0x88524fbca8b204957f58586dc3f4f242b430aef3a750c50c961423⟩
def b116:PLift (Impossible (0x1010800240000000000000000000000,0x24aa5c6082000082000000000000000)):=⟨k 9 6 11 0x5c891531d03e58e8113018f0ab5c96dcc54d20403c9d0d72315d6f3aa131573203918e6a84c6388d01896830b⟩
def b117:PLift (Impossible (0x1010800042000000000000000000000,0x24aa5c6200000000000000000000000)):=⟨k 9 6 11 0x2356b19ab5c83dd6b86595a6242eea14ab55a2221a4558cf190b5c37ce9217b5a28483eb⟩
def b118:PLift (Impossible (0x1010800060000000000000000000000,0x24aa5c6202000000000000000000000)):=⟨k 9 6 9 0x6a8370ba125ea2c55514982f0b79ba79e2ae9f0b22deb65b21852512f445ed775c0d62a491685a22de4f0aa4957dac0ad44117c3⟩
def b119:PLift (Impossible (0x1010800040020000000000000000000,0x24aa5c6222000000000000000000000)):=⟨k 9 5 7 0x1a409c87285c1ebab19be9badd4890bac91251ebbcb97f423⟩
def b120:PLift (Impossible (0x1010800040200000000000000000000,0x24aa5c6222020000000000000000000)):=⟨k 9 6 11 0x5e41690d5bc7845bd69423506cb6015742ed3743dc544e14b5a250a06e5bab034a512de1953163adc4e1287ad14aed447570c8bdace6f550470b7bc0b⟩
def b121:PLift (Impossible (0x1010800040000000000000000000000,0x24aa5c6222220000000000000000000)):=⟨k 9 5 8 0x125e9c8880c8c8b10bb169065824d248885830d205d8b2fab⟩
def b122:PLift (Impossible (0x80001000810060000000000000000000000,0x24ba5c6000000000000000000000000)):=⟨k 9 5 7 0xecd945e77dad1f4197a922f240085ea56f00a5c3⟩
def b123:PLift (Impossible (0x80201000810040000000000000000000000,0x24ba5c6020000000000000000000000)):=⟨k 9 6 9 0xb3442b2a8444c18bc85a0ca522f0b46032cf1c16c196291bece75d960b748328b2a5158a8d19663⟩
def b124:PLift (Impossible (0xa0001000810040000000000000000000000,0x2024ba5c6020000000000000000000000)):=⟨k 9 5 9 0x572f3a7d0a9de0cd4893d5dad9fc316d7b563f2b3a00c568b⟩
def b125:PLift (Impossible (0x80001200810040000000000000000000000,0x202024ba5c6020000000000000000000000)):=⟨k 9 4 7 0x632019143b419157582cd70ef23483⟩
def b126:PLift (Impossible (0x80021000810040000000000000000000000,0x202026ba5c6020000000000000000000000)):=⟨k 9 6 11 0x3b26093c7a09a74b07500cb5e1d7329a0cfae292ca6b320e940628965e449f24cbdcb9f8603⟩
def b127:PLift (Impossible (0x80001000810040000000000000000000000,0x202226ba5c6020000000000000000000000)):=⟨k 9 5 8 0x1d5294b2b520c1daa31e1e1614018a6295b96402938c16eb5af3e4b⟩
def b128:PLift (Impossible (0x281000810040000000000000000000000,0x800024ba5c6000000000000000000000000)):=⟨k 9 5 8 0x252cc95b0c79667b4359a500de248198d65ca125d68a0106d598d31a75c5f296abad8b⟩
def b129:PLift (Impossible (0x81000810060000000000000000000000,0x802024ba5c6000000000000000000000000)):=⟨k 9 4 6 0x1eb812992649475cac04ce0d0b55be1eb⟩
def b130:PLift (Impossible (0x81000810040000000000000000000000,0x802024ba5c6020000000000000000000000)):=⟨k 9 6 11 0x3b2b9900b94632262a51bd441d89abc684c96d9e4401b2446314a52ab57e34562f8bccf9f80874bd78af550feb⟩
def b131:PLift (Impossible (0x20000010008100c0000000000000000000000,0x800824ba5c6000000000000000000000000)):=⟨k 9 6 10 0xecf50025aecc147992df201e322a2ecd0ea54d1643c78655e449a64cee74c8d66582c5623⟩
def b132:PLift (Impossible (0x2000001000810040080000000000000000000,0x800824ba5c6080000000000000000000000)):=⟨k 9 6 9 0x4bb20292e4726523e5322d78c07ea6423f8f2fd4429502055f27af5214b5e941198fd538a4055ae1fe5071923c8bae8b⟩
def b133:PLift (Impossible (0x2000001000810042000000000000000000000,0x800824ba5c6080080000000000000000000)):=⟨k 9 6 10 0x5a2ea7a4db2bd4a4e3ca76ae72afa3a709a21eff45463b4c57032e543f032066ab75da4cfd1fabd64369a87b262e386f5e3⟩
def b134:PLift (Impossible (0x2000001000810040000002000000000000000,0x800824ba5c6082080000000000000000000)):=⟨k 9 6 11 0x6807ae2b5ea0061c72af407348330efc9423a72bc98a766631180dfac93c94bf8194160b50b951194de3a9743d53314d168537acab⟩
def b135:PLift (Impossible (0x2000001000810040000000000000000000000,0x800824ba5c6082080002000000000000000)):=⟨k 9 5 8 0x136f8a3ed7408ccf99a2b488f068934adfe301a2c1e679d228035d1f0d150bf57acab⟩
def b136:PLift (Impossible (0x401000810040000000000000000000000,0x20800824ba5c6000000000000000000000000)):=⟨k 9 6 9 0xb521630e3b4996088542ba5088abd1ea50b957d10a2ca6b152d11510e94880f80858e866901a941c87320c4608b5512e0f0e2ac623⟩
def b137:PLift (Impossible (0x4000010008100c0000000000000000000000,0x20804824ba5c6000000000000000000000000)):=⟨k 9 6 9 0xa9238a78f54b8c8757090645710d0850d1238728b05302405e1a112a0f66901a1971423⟩
def b138:PLift (Impossible (0x400001000810042000000000000000000000,0x20804824ba5c6080000000000000000000000)):=⟨k 9 5 9 0x1d28b74669d3a1086a9352ad185335e5e53ae09b307225b252beae968b34ade4762f143⟩
def b139:PLift (Impossible (0x80400001000810040000000000000000000000,0x20804824ba5c6082000000000000000000000)):=⟨k 9 4 6 0x114022d17d0b31481faf05a2c8be52143⟩
def b140:PLift (Impossible (0x400001000810040000000000000000000000,0x820804824ba5c6082000000000000000000000)):=⟨k 9 6 11 0x1489cce8e0d120344d0e3a2659560a2be0c8a99202cb3023a10c09e0e5e929f57ebe9baf820a2c8b⟩
def b141:PLift (Impossible (0x10008100c0000000000000000000000,0x24804824ba5c6000000000000000000000000)):=⟨k 9 4 5 0x2580c44b5c7cac423⟩
def b142:PLift (Impossible (0x1000810040000000000000000000000,0x24804824ba5c6080000000000000000000000)):=⟨k 9 6 10 0x1cde0f40a836501f49b459933b4a51cdb2c45280cc1a4aba222e95552bb4a081faf552f8a1a285c229010d49c76962fcb⟩
def b143:PLift (Impossible (0x6010008002c0000000000000000000000,0x24ba5d6000000000000000000000000)):=⟨k 9 5 7 0x276b02e5297180f38db748741abc1ac098ad16e35216b4ce85e5d59390eb⟩
def b144:PLift (Impossible (0x6010008000c0000000000000000000000,0x24ba5d6200000000000000000000000)):=⟨k 9 6 9 0xcb8b83c52209742c140a8b1706241ce1e59a0c102d169ba3a31d906d92c1c560364b0fc3⟩
def b145:PLift (Impossible (0x4010008000c0000000000000000000000,0x2024ba5d6000000000000000000000000)):=⟨k 9 6 10 0x108139c87951c522402a2f5749c7a5682f95e0a4e3d292e1327b9c142f21d16295a9c90ff3152a4cd0a3e0e3a1b13a5a3b9f4b148783⟩
def b146:PLift (Impossible (0x810008200c0000000000000000000000,0x4024ba5d6000000000000000000000000)):=⟨k 9 6 8 0x226b5066b58b852c839caa50f7c68f65f166b5298bc910f143f80224e369d20cc6b50d4971423⟩
def b147:PLift (Impossible (0x2810008002c0000000000000000000000,0x4024ba5f6000000000000000000000000)):=⟨k 9 5 9 0x10a991ad046daef6cc56a01672b5521990297ce359d609812c946a4b⟩
def b148:PLift (Impossible (0x810008002c0000000000000000000000,0x6024ba5f6000000000000000000000000)):=⟨k 9 6 12 0x1ad326b7aa3a52b254c9501a62ba7bac58b4fe3bcd97c5da81e19e757e983c9629cae80566b7c80fd4ebc0d6d945795a52546f6a4aa190dd469041f112026a34b⟩
def b149:PLift (Impossible (0x810008000c0000000000000000000000,0x4024ba5f6200000000000000000000000)):=⟨k 9 5 7 0x1ac56a817417365d5f9329de248152cb15a022623⟩
def b150:PLift (Impossible (0x2010008002c0000000000000000000000,0x4824ba5d6000000000000000000000000)):=⟨k 9 4 7 0x42ad2f348d71469b8d8b96a9a932a4c6b⟩
def b151:PLift (Impossible (0x200010008002c0000000000000000000000,0x6824ba5d6000000000000000000000000)):=⟨k 9 5 11 0x193e95a6343b42b898b41b61968806bb25a88683569b91c4aea9f2e4a2b4c9334ce5056e3⟩
def b152:PLift (Impossible (0x10008002c0000000000000000000000,0x206824ba5d6000000000000000000000000)):=⟨k 9 6 8 0x621cf5e2c2b572f9252f14942b4cc9ee3a2f73c5b971ee42beac06ea933abf4cf77a430e680f4643⟩
def b153:PLift (Impossible (0x10008200c0000000000000000000000,0x4824ba5d6200000000000000000000000)):=⟨k 9 5 10 0x14b4b45d052b50e673783041c5da80d4180d42dc7a40350e4324e2e10623⟩
def b154:PLift (Impossible (0x10008000c0000000000000000000000,0x4824ba5f6200000000000000000000000)):=⟨k 9 5 9 0x8930778f3968fea257023e5a1a171495cb47d0ea2488c0b⟩
def b155:PLift (Impossible (0x81000800250000000000000000000000,0x24ba5d6080000000000000000000000)):=⟨k 9 6 10 0x2e5d5843558d799409183a47269e891e663c7efaaff3818790021bae940852bddb27a5091d0d7e3⟩
def b156:PLift (Impossible (0x81000800050000000000000000000000,0x24ba5d6280000000000000000000000)):=⟨k 9 6 11 0x317be28495445c4e67659003b55103cb34f162cf0d3c59a509f6469f8ed200668f1c86319be31190bc90aa910a85fd783⟩
def b157:PLift (Impossible (0x81000800242000000000000000000000,0x24ba5d6090000000000000000000000)):=⟨k 9 6 10 0x26d63c9647e08553a72b568724e91ae2b4da414b9e769ab5a4e5528c268deb5c3f4fd69782103⟩
def b158:PLift (Impossible (0x81000800042000000000000000000000,0x24ba5d6290000000000000000000000)):=⟨k 9 6 9 0x6274f179963226b86e9d27acd31457e921669e205ebc70905af59560a43c1a2a305911b1cbcb28bd1543d67592d53c065918342feb⟩
def b159:PLift (Impossible (0xc1000800240000000000000000000000,0x24ba5d6092000000000000000000000)):=⟨k 9 5 8 0x3f202f2042afe91502205243804ecb44b3272d597389b65e3⟩
def b160:PLift (Impossible (0x81000800240000000000000000000000,0x424ba5d6092000000000000000000000)):=⟨k 9 6 11 0x9b0372e5e1e1006bba61b2c8822bc13b5a59297305a5c561d48f1e6486037c95794c9ea859a9679dce73c39335bcf8d59dd273⟩
def b161:PLift (Impossible (0x81000800040000000000000000000000,0x24ba5d6292000000000000000000000)):=⟨k 9 6 10 0x149d48b346a9e0f42374e9101044f533416016071c817d09cc72a846494e97acd3f5b2dde05956492201c0bab⟩
def b162:PLift (Impossible (0x1000800242000000000000000000000,0x824ba5d6080000000000000000000000)):=⟨k 9 6 8 0x2ab051af4f55c691938cc2669873950bf8be98b2553d1f32b7c560ad3000644260a85e0643⟩
def b163:PLift (Impossible (0x1000808042000000000000000000000,0x824ba5d6280000000000000000000000)):=⟨k 9 4 4 0x1150f451486835593deb⟩
def b164:PLift (Impossible (0x1000800042000000000000000000000,0x824ba5de280000000000000000000000)):=⟨k 9 6 10 0x1c951cb47928ae550b852065c2f0cd5eb64e9628071952ad95d2421d362a1be54be1a54f5f24cf41992a7ac8783⟩
def b165:PLift (Impossible (0x1000800040080000000000000000000,0x824ba5d6082000000000000000000000)):=⟨k 9 3 4 0x79a40018⟩
def b166:PLift (Impossible (0x80001000800040000000000000000000000,0x824ba5d6082080000000000000000000)):=⟨k 9 4 5 0x2c66f240062961b13⟩
def b167:PLift (Impossible (0x1000800040000000000000000000000,0x800824ba5d6082080000000000000000000)):=⟨k 9 6 10 0xfcb03251600089319035b3462f4400c10266ca7473ca8773a08c861ed345f5a254a0f5ce06003968254cc9825b9c8d46b70c6c4e4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 99 (s 88 (s 134 b0.down b1.down) (s 83 b2.down (s 128 b3.down b4.down))) (s 134 (s 88 b5.down (s 123 (s 100 b6.down (s 82 b7.down b8.down)) (s 138 b9.down (s 128 b10.down (s 83 b11.down b12.down))))) (s 84 (s 126 b13.down (s 110 b14.down (s 142 b15.down (s 138 b16.down b17.down)))) (s 89 (s 83 b18.down (s 108 b19.down (s 123 (s 100 b20.down b21.down) (s 78 b22.down b23.down)))) (s 79 (s 95 b24.down (s 92 (s 123 b25.down b26.down) (s 97 b27.down b28.down))) (s 74 (s 139 b29.down (s 129 b30.down (s 149 b31.down b32.down))) (s 69 (s 139 b33.down (s 129 b34.down b35.down)) (s 129 (s 64 b36.down b37.down) b38.down)))))))) (s 97 (s 123 (s 127 b39.down (s 142 (s 151 b40.down (s 141 b41.down (s 101 b42.down b43.down))) (s 130 b44.down (s 112 b45.down (s 136 (s 134 b46.down (s 158 b47.down (s 86 b48.down b49.down))) b50.down))))) (s 93 (s 119 (s 138 b51.down b52.down) (s 127 b53.down (s 135 b54.down (s 129 (s 159 b55.down b56.down) (s 115 b57.down (s 131 b58.down b59.down)))))) (s 108 (s 69 (s 135 b60.down (s 129 b61.down b62.down)) (s 129 (s 141 b63.down b64.down) (s 79 b65.down (s 89 b66.down b67.down)))) (s 128 (s 130 b68.down (s 142 b69.down (s 127 b70.down (s 115 b71.down b72.down)))) (s 88 (s 99 b73.down (s 129 (s 163 b74.down b75.down) (s 119 b76.down (s 114 b77.down (s 84 b78.down b79.down))))) (s 78 (s 138 b80.down (s 148 b81.down (s 112 b82.down b83.down))) (s 63 (s 141 b84.down (s 69 b85.down b86.down)) b87.down))))))) (s 115 (s 93 (s 129 (s 91 b88.down b89.down) (s 145 (s 89 b90.down b91.down) (s 89 b92.down (s 153 (s 81 b93.down b94.down) (s 81 b95.down (s 161 b96.down b97.down)))))) (s 101 (s 88 b98.down (s 83 b99.down (s 128 b100.down b101.down))) (s 85 b102.down (s 89 (s 83 b103.down (s 78 b104.down b105.down)) (s 77 b106.down (s 117 b107.down (s 81 (s 129 b108.down (s 141 b109.down b110.down)) b111.down))))))) (s 112 (s 93 (s 91 b112.down (s 85 b113.down (s 67 b114.down (s 61 b115.down b116.down)))) (s 85 b117.down (s 89 b118.down (s 77 b119.down (s 81 b120.down b121.down))))) (s 100 (s 139 (s 89 b122.down (s 129 b123.down (s 137 b124.down (s 117 b125.down (s 125 b126.down b127.down))))) (s 127 (s 129 b128.down (s 89 b129.down b130.down)) (s 145 (s 91 b131.down (s 79 b132.down (s 85 b133.down (s 61 b134.down b135.down)))) (s 130 b136.down (s 142 (s 91 b137.down (s 85 b138.down (s 151 b139.down b140.down))) (s 91 b141.down b142.down)))))) (s 91 (s 130 (s 129 (s 93 b143.down b144.down) b145.down) (s 127 (s 101 b146.down (s 93 (s 129 b147.down b148.down) b149.down)) (s 93 (s 129 b150.down (s 137 b151.down b152.down)) (s 101 b153.down b154.down)))) (s 127 (s 88 (s 93 b155.down b156.down) (s 85 (s 93 b157.down b158.down) (s 93 (s 126 b159.down b160.down) b161.down))) (s 85 (s 93 b162.down (s 99 b163.down b164.down)) (s 79 b165.down (s 139 b166.down b167.down))))))))))

end OMA.AP216.Cube4

namespace OMA.AP216.Cube5
def initR : Nat := 0x1000880040000000000000000000000
def initB : Nat := 0x428544000000000000000000000000
def palCh0 : Nat := 0xc8b2a7afb822301fbc3626a92f3935ae28a4a33b2aaa72a898a2a0432c203fa6b09d32865541b6487a5d3d50a1757fac5b4b73428f9c8a8e80344e386c9f92579e7b3e4053827d87613a999377475f60849597464f8b44704a6d5c9a45596491905279888d946551838c584c5481
def palNc0 : Nat := 0x212d29c626223db3b1a539b237b843a3be6e33aaa2a72c3220419d86ae552e3fb64ba09fa6a4b042365d53483b3a9934a1aca84e939872737b9c4f5745903875477a8e5f8a6c4095877f808f9e82503e46607d61978b918492514a79598d5b6d64835288779a70655c8c944458544c81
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=false→c 106=false→c 98=false→c 90=true→c 103=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h103 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 90 ∨ i.val = 103 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h90
    · exact h103
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
def b0:PLift (Impossible (0x41000880040014000000000000000000,0x428544000000000000000000000000)):=⟨k 9 6 11 0x4ad04a98a8514bcb45a07caa91d00de889d9e66460a7188ea24e879973f960d720b50739f2fab⟩
def b1:PLift (Impossible (0x41000880040004010000000000000000,0x428544000010000000000000000000)):=⟨k 9 6 10 0xada07053983c307cb53d2644f79cc0e1cada26634029fcba67992a5d1e94e0c8f038de125a13e5c12483⟩
def b2:PLift (Impossible (0x41000880040004400000000000000000,0x428544000010010000000000000000)):=⟨k 9 5 8 0x71a0a73e0e706c6e71093cf17869c21fad57975e137c94683⟩
def b3:PLift (Impossible (0x41000880040004000000000000000000,0x428544000010410000000000000000)):=⟨k 9 5 7 0x9a8754d333381c64219965c2ad21c8c737de18496bc048c73d586d73f04125a13⟩
def b4:PLift (Impossible (0x41002880040000100000000000000000,0x428544000004000000000000000000)):=⟨k 9 6 10 0x9370ea27215e6b9553a9ef953ec9ab07e5c2d1dd2b583927caa248a9c3a14e7b56b06c347c994830fab⟩
def b5:PLift (Impossible (0x45002880040000000000000000000000,0x428544000004100000000000000000)):=⟨k 9 6 11 0x59a05dd6b05197be54ea4c97c64a348c11a975946ed5a0d53dc92a2119d96b36153a97d403⟩
def b6:PLift (Impossible (0x100041002880040000000000000000000000,0x4428544000004100000000000000000)):=⟨k 9 5 9 0x11208ac832e80c16934868c428c945822d2a4fd2432cb9290841783ea⟩
def b7:PLift (Impossible (0x41002880040000000000000000000000,0x100004428544000004100000000000000000)):=⟨k 9 6 12 0x19953901023492a3aaebb429e71a33345ba4d7c40c021883ae1200dd32a70b4302ed4e6d4d78c4493⟩
def b8:PLift (Impossible (0x441000880040000000000000000000000,0x42a544000004000000000000000000)):=⟨k 9 6 10 0x1d4079d480fb79e2738656b903910101995056952680ff9d03598d16761c62a0d89ae540e042a683⟩
def b9:PLift (Impossible (0x41000880860000000000000000000000,0x40042a544000004000000000000000000)):=⟨k 9 4 8 0x5543e9e66e703b81d944b2211c8⟩
def b10:PLift (Impossible (0x41000880840080000000000000000000,0x40042a544020004000000000000000000)):=⟨k 9 4 7 0x1170077039102da3c9026e00181305ab⟩
def b11:PLift (Impossible (0x41000880840000000000000000000000,0x40042a544020084000000000000000000)):=⟨k 9 6 11 0x8ca2a17f541d59100e0b17081de984d03b11104e943276b44e07021961cd068e5e9f56c32cc6b5427d285fa84603620e643⟩
def b12:PLift (Impossible (0x41000880040200100000000000000000,0x40042a544800004000000000000000000)):=⟨k 9 6 13 0x3522407523db85d4e44c1d4075552e481cc93640e0faac7697ad109bce561ccd6d990ef397aae8de86b⟩
def b13:PLift (Impossible (0x41000880041200000000000000000000,0x40042a544800004100000000000000000)):=⟨k 9 6 9 0x179fac632759dd4a7e8c9fe6f4de6bd41ff43504ed20c56ff509a2e8bc39a6561c161cd97e958346981915b3⟩
def b14:PLift (Impossible (0x41000880040210000000000000000000,0x40042a544801004100000000000000000)):=⟨k 9 4 6 0x343b81c102645aa07226512c6b⟩
def b15:PLift (Impossible (0x41000880040200000000000000000000,0x40042a544801014100000000000000000)):=⟨k 9 6 10 0x152a0d1e95647d5992a7965ee4a345c197b0d76bedc0a20bcbef3234260c2f55569b744934503f97e3⟩
def b16:PLift (Impossible (0x41000880060000080000000000000000,0x40042a544800204000000000000000000)):=⟨k 9 4 7 0x3db003b81c8a1442b36937ae84b⟩
def b17:PLift (Impossible (0x41000880040000080000000000000000,0x40042a544820204000000000000000000)):=⟨k 9 6 9 0xf5565e652acc3bfe476ab301a4441e5603355656439a7249a8d80c5635563ef2e18116a34190404c5982440464805a7e919b05b1643⟩
def b18:PLift (Impossible (0x1000041000880040000000020000000000000,0x40042a544800204080000000000000000)):=⟨k 9 5 11 0x8cb5f734684b21b2df69f7f0801dcb2ac7a0967b6009301facde43506c08b⟩
def b19:PLift (Impossible (0x1000041000880040000000000400000000000,0x40042a544800204080020000000000000)):=⟨k 9 5 8 0x3ab145115a700869932f0488462c9a70a2c3222d118d708b04859326e3⟩
def b20:PLift (Impossible (0x1000041000880040000000000000000000000,0x40042a544800204080020400000000000)):=⟨k 9 6 9 0xac059a879a60458ab903bb2a377a6246acf6b11ed1ac86c0c064b51bb50edd0038039116cde86b62129cf2868c9ad3⟩
def b21:PLift (Impossible (0x41000880040000000000000000000000,0x100040042a544800204080000000000000000)):=⟨k 9 6 11 0x20c8e323579400351c64060c1651663445b666b9f11939460962ad4b343b90bade824c5a3245a6f953c09acd22d6b⟩
def b22:PLift (Impossible (0x14001000880041000000000000000000000,0x40428544000000000000000000000000)):=⟨k 9 6 12 0x6277ab203376499cd934d4d842746223425199e2b0e89ca8f1286c0663352bb8f12ac9476e57890a68e14c683⟩
def b23:PLift (Impossible (0x140010008800c0000000000000000000000,0x40428544001000000000000000000000)):=⟨k 9 6 8 0x156e8b5b3d5a1ccbd543e8d46d2ad6535d998d32e2eaf0698c478e223bdb3463c6ea01186268d884cab⟩
def b24:PLift (Impossible (0x114001000880040000000000000000000000,0x40428544081000000000000000000000)):=⟨k 9 6 9 0x1c92a1d299ed8a2b0ca122cf2b3ca1f46597a5a529f5b64cffa56684198cf347a30786c3a22d31facd623⟩
def b25:PLift (Impossible (0x8014001000880040000000000000000000000,0x100040428544081000000000000000000000)):=⟨k 9 6 12 0x3903810a6f101d280805d5e274f1664a074a226f94a5ad12c5dada9560811060c062b1c207c2c5c082663⟩
def b26:PLift (Impossible (0x14001800880040000000000000000000000,0x8100040428544081000000000000000000000)):=⟨k 9 5 9 0x9205d5681429d3aaa86584d960d625f279337d6e12d2be4a508d9609603⟩
def b27:PLift (Impossible (0x14001000880040000000000000000000000,0x8100040c28544081000000000000000000000)):=⟨k 9 6 12 0x81bd4f42ac4e8d0eaa95a5c29d04709d0e3ace06ae755674687c5320087f1e9425c70a87d2111913b8e09fa9b7a4810f1061374b06743⟩
def b28:PLift (Impossible (0x44010008800c0000000000000000000000,0x10040428544000000000000000000000000)):=⟨k 9 4 7 0x106a1f4bc25f6aaa8301ea50fe08b⟩
def b29:PLift (Impossible (0x4401800880040000000000000000000000,0x10040428544080000000000000000000000)):=⟨k 9 3 3 0x14a6a7403⟩
def b30:PLift (Impossible (0x8004401000880040000000000000000000000,0x10040c28544080000000000000000000000)):=⟨k 9 5 9 0x797d66b048834c4b2507eb3ad697207a203c08c4e58ed1e516130ff59afca074bc3⟩
def b31:PLift (Impossible (0x4401000880040000000000000000000000,0x8010040c28544080000000000000000000000)):=⟨k 9 6 11 0x372070202253af072aef4b0772e175bab939dbbddd8e76a765f9e65cfe0e9896891a74329b4072278160415a222c73a4959b3⟩
def b32:PLift (Impossible (0x404003000880040000000000000000000000,0x10440428544000000000000000000000000)):=⟨k 9 5 7 0xd309d0228709406357464311b4781c786a8cd87a901c9a2c2b⟩
def b33:PLift (Impossible (0x4040010008800c0000000000000000000000,0x10442428544000000000000000000000000)):=⟨k 9 6 9 0xb902e05ade7334d86e95140466095a024a809a574b4a04d72259972a393199012267aa40642ac568971603⟩
def b34:PLift (Impossible (0x404001000881040000000000000000000000,0x10442428544080000000000000000000000)):=⟨k 9 5 7 0x8585114335f388f5d19739c8139d92837ac726710c3⟩
def b35:PLift (Impossible (0x4040010008a0040000000000000000000000,0x10442428545080000000000000000000000)):=⟨k 9 6 11 0x3d412ac327bca8d264fc6c97a32e5463a57a2e2ae1351d3aa25026236499d298955cecd23dcd8946498f0b34b176e089ac8709044c604c3⟩
def b36:PLift (Impossible (0x604001000880040000000000000000000000,0x10442428565080000000000000000000000)):=⟨k 9 6 8 0x8d6529bd464c6b92062b21c41e8f17055891af178b11d2b100fae16594b84e20189173474af1a5dacdfc444ccb⟩
def b37:PLift (Impossible (0x404001000880040000000000000000000000,0x210442428565080000000000000000000000)):=⟨k 9 5 8 0x2050a04d720a57d68f8a502aa60e17c4659d6894ad4b56d902d6b⟩
def b38:PLift (Impossible (0x400004001080880040000000000000000000000,0x410440428544000000000000000000000000)):=⟨k 9 6 11 0x3aade3366b75a34d23490ff3e34746235ebc6841997b9ca550075e32af8af2ac4067d64aa0663⟩
def b39:PLift (Impossible (0x400004003000880040000000000000000000000,0x4104404a8544000000000000000000000000)):=⟨k 9 6 10 0x7aa019a43a53a29ab545b10330312657b983d10916bc7034e944092a81b104823057af5166b4c5a3⟩
def b40:PLift (Impossible (0x400004001002880040000000000000000000000,0x4104424a8544000000000000000000000000)):=⟨k 9 5 8 0xa94039d18292d724198c9712bdd6bd60c81f8e1658c5d568b126e676896038023⟩
def b41:PLift (Impossible (0x400004001000880040000000000000000000000,0x4104424aa544000000000000000000000000)):=⟨k 9 6 10 0x6c9658aeb62bc5cab0583eb80b502160ba331e254142474d53c912e16f0e6b557cb57c232b444c0eeb5ad06b1152246ba304b8197395af894b⟩
def b42:PLift (Impossible (0x10000004003000880040000000000000000000000,0x400410440428544000000000000000000000000)):=⟨k 9 5 8 0x7cd1f847469366c98055e041af116878f590c3205b4143ae4d1619e212c2b⟩
def b43:PLift (Impossible (0x10000004001000880040000000000000000000000,0x400410442428544000000000000000000000000)):=⟨k 9 6 11 0x56b900fc33204cc6f0219acd666ebe06cf72b40c012ec697b0da2f27c81e040ac81e44ac6a59292f00cc0e956b21c299e2780b1913⟩
def b44:PLift (Impossible (0x4001000890040000000000000000000000,0x10400410440428544000000000000000000000000)):=⟨k 9 6 10 0x18a008bc0d6a1d366dbc112c506886dccf22419fa9a450c82b3a695e281297b95a4a44b73356ee43d5120ac8b⟩
def b45:PLift (Impossible (0x10000000004003000880040000000000000000000000,0x10400410440428554000000000000000000000000)):=⟨k 9 5 6 0x2b819bf41c218642f352a2182cc6198c174e23⟩
def b46:PLift (Impossible (0x10000000004001000880040000000000000000000000,0x10400410442428554000000000000000000000000)):=⟨k 9 6 13 0xf297910f2a5b2d46c373acb770ac495489ca478d4472e586014b5aaa96491a663852f520a51a275ac69a3⟩
def b47:PLift (Impossible (0x4001000880040010000000000000000000,0x10010400410440428554000000000000000000000000)):=⟨k 9 4 10 0xcce2813558225b3c5218112f04ad2314b⟩
def b48:PLift (Impossible (0x4001000880040400000000000000000000,0x10010400410440428554000010000000000000000000)):=⟨k 9 5 7 0xa94200d6398c76ea91683a1aa7911928068384590dd488e3⟩
def b49:PLift (Impossible (0x4001000880040000000000000000000000,0x10010400410440428554000410000000000000000000)):=⟨k 9 6 10 0x25ac0150900cd0afa80434ac151984ce254e42bac9900b52c729799f008982bd050ed33d882a010c8b⟩
def b50:PLift (Impossible (0x10201004880040000000000000000000000,0x4040428544000000000000000000000000)):=⟨k 9 6 10 0xe595b2177a1c335b22861689b1cab5281f2c1d6f93a30d56812d8e944f23551230e6b⟩
def b51:PLift (Impossible (0x10003004880040000000000000000000000,0x4240428544000000000000000000000000)):=⟨k 9 5 9 0x74d65d2c1e99924d11816e9950ae8157a9a3eae1e5cd80b355952e6c06b⟩
def b52:PLift (Impossible (0x10021004880040000000000000000000000,0x4242428544000000000000000000000000)):=⟨k 9 4 7 0x1aa047df5329de734d06a56c44b40f16233⟩
def b53:PLift (Impossible (0x10001004880040000000000000000000000,0x4262428544000000000000000000000000)):=⟨k 9 6 13 0x14a5dd18854ba90e1ad7a6ac81ad2140c00f32c949bb161932d0206bbad568a51b8961197099e35c062b2dd32cc24a251a12ec7aa9584b5d8a5607c3⟩
def b54:PLift (Impossible (0x3004880040000000000000000000000,0x14040428544000000000000000000000000)):=⟨k 9 6 9 0x56f5fb4c2cf15b4709a14eab6ad50aee912617c3e50aefb4bbd03ad1a074d38869a7431b0e54bbf24f982d21a2610e62461f5603⟩
def b55:PLift (Impossible (0x801004880040000000000000000000000,0x14042428544000000000000000000000000)):=⟨k 9 6 10 0x709145d98533523a223a1a267d0b5c0312971932b2c9588958e840391aad238b18b0f2c900a6f91212296a3⟩
def b56:PLift (Impossible (0x10048a0040000000000000000000000,0x14842428544000000000000000000000000)):=⟨k 9 6 9 0x94a5e8d063d96279cd5229780d1016598c96b020940c98cd69700f646da1441c9fd08fab44151377b06e60a75e5619206305e62385dde09b2da846a3⟩
def b57:PLift (Impossible (0x10048800c0000000000000000000000,0x14842428564000000000000000000000000)):=⟨k 9 5 8 0x1f362a83233669c501faa54b4eebb224ad70e09091ab⟩
def b58:PLift (Impossible (0x1004880040200000000000000000000,0x14842428564080000000000000000000000)):=⟨k 9 6 10 0x2256fb087d522e1e8288323424c26b13f2bac17aa529584c475a26c3131a2f484bb2f574e60b6c8e54ae1d1d58974b0bd59d603⟩
def b59:PLift (Impossible (0x1004880040000000000000000000000,0x14842428564080200000000000000000000)):=⟨k 9 6 11 0x23a3af5cc518a478b146224b578ac41c35a05f3007398a3cd2ae202451e635e2c5896a3628c4b588c92d7ad106b10961356b82b174bd47580feb⟩
def b60:PLift (Impossible (0x400101000880040004000000000000000000,0x404042c544000000000000000000000000)):=⟨k 9 5 7 0x31ba96aed7544815b900c9681e284825ea44e61e88b⟩
def b61:PLift (Impossible (0x400005000880040004000000000000000000,0x414042c544000000000000000000000000)):=⟨k 9 6 10 0x4533b6407d050265f8dc866b920db2f523542b5229a15759285fab63b2c461b4c79c452d10610783⟩
def b62:PLift (Impossible (0x4400001000880040004000000000000000000,0x414442c544000000000000000000000000)):=⟨k 9 6 13 0x6264fc81ea9f2daa871078aa2b2e49b383f5218dc68c8039aed5401f1c1e1688966da402a428cc1938b⟩
def b63:PLift (Impossible (0x100400001000880040004000000000000000000,0x400414442c544000000000000000000000000)):=⟨k 9 6 12 0xd4fe4060d579a41840dd1f3fcc4d92eeacb6999c0fd4d28310e5ea852541e2acf29be145d74ad59a66f32221521460312e7324b5e2d03b975a03f58d3⟩
def b64:PLift (Impossible (0x400001000880040004000000000000000000,0x10400414442c544000000000000000000000000)):=⟨k 9 7 11 0x10bad87593ec8060c2e19e3ae17c482cbb56e38db77c959226444e4140329b41280f65830be4c1ecf9286944e7412d46856391034c070a03007c1d8e56861c8995c8c8036ae6b⟩
def b65:PLift (Impossible (0x1400005000880040000000000000000000000,0x404042c544000004000000000000000000)):=⟨k 9 5 9 0x210ee2403b51ad13c0c12d4b5836574d434e14183⟩
def b66:PLift (Impossible (0x400005040880040000000000000000000000,0x100404042c544000004000000000000000000)):=⟨k 9 4 7 0x3322730815215659add70984183⟩
def b67:PLift (Impossible (0x40000000400005000880040000000000000000000000,0x100404046c544000004000000000000000000)):=⟨k 9 5 10 0x3608c9a3c1cda618d9741841ea88d3e05485e6a4791e58c586b556240d623⟩
def b68:PLift (Impossible (0x400005000880040000000000000000000000,0x4000000100404046c544000004000000000000000000)):=⟨k 9 6 12 0x525f23cece05b952db275c36d9c692bb20a02dc997720f1ca401cf2a5812f305503454885e681eba9e53⟩
def b69:PLift (Impossible (0x1400101000880040000000000000000000000,0x404442c544000004000000000000000000)):=⟨k 9 5 8 0xd691364284f555aea9ea8f04848ccf89968542659670a12c8a6b⟩
def b70:PLift (Impossible (0x400101000880041000000000000000000000,0x100404442c544000004000000000000000000)):=⟨k 9 5 8 0x18bf40da81c4b32c952be25eb1c98e06b9320015f27d2a346f4608b3506e23⟩
def b71:PLift (Impossible (0x400101000880060000000000000000000000,0x100404442c544001004000000000000000000)):=⟨k 9 4 6 0x2f11281e0669d007721175344b⟩
def b72:PLift (Impossible (0x400101000880040000000000000000000000,0x100404442c544021004000000000000000000)):=⟨k 9 6 11 0x1091e79026d5536d4ef8438459f286e99ae4c0dd2e422dd2759f0497980d86a5054285e0eb74b916b258ee25d8cd681d4b⟩
def b73:PLift (Impossible (0x4400001040880040000000000000000000000,0x414442c544000004000000000000000000)):=⟨k 9 4 6 0x23090066c923b9417f94a4810622b⟩
def b74:PLift (Impossible (0x4400001000880041000000000000000000000,0x414446c544000004000000000000000000)):=⟨k 9 5 10 0xece033c86c0e158992407d707bac0fa71de58895d96eb4b0689460cc06a522b⟩
def b75:PLift (Impossible (0x404400001000880040000000000000000000000,0x414446c544001004000000000000000000)):=⟨k 9 6 12 0x1a913e4de3c0eb94e62413f894e960ccd287b9e63c41649c4d09d24d190c30c698dd6978a1715bae003e144716e3⟩
def b76:PLift (Impossible (0x40000004400001000880040000000000000000000000,0x40000414446c544001004000000000000000000)):=⟨k 9 6 10 0x3174191ea1d25e744f4e9fe20b34e6d118a702f371a2b55d6084c7240a2063715b2d2db8596d61d33⟩
def b77:PLift (Impossible (0x4400001000880040000000000000000000000,0x4000040000414446c544001004000000000000000000)):=⟨k 9 5 9 0x108a7001ea4e325a499430c511c5eaa079a406a4e354c1e0aa22b04b8e99e53⟩
def b78:PLift (Impossible (0x100400001000880040000000004000000000000,0x400414442c544000004000000000000000000)):=⟨k 9 3 5 0xc910c45a042b⟩
def b79:PLift (Impossible (0x100400001000880040000000000000000000000,0x400414442c544000004000004000000000000)):=⟨k 9 6 8 0x8c8d0a50264248715826c92366a87cb602829aa4999a486833cd9754c05aa18a56a005320e3⟩
def b80:PLift (Impossible (0x510001000880040000000000000000000000,0x10400414442c544000004000000000000000000)):=⟨k 9 5 9 0xe6a05ef0595df3851cf9205ec98c16f99ae878a1e09928044d64394933⟩
def b81:PLift (Impossible (0x500003000880040000000000000000000000,0x10401414442c544000004000000000000000000)):=⟨k 9 5 8 0x1a35786b4691ce1a3c794321ca85a240acb6a⟩
def b82:PLift (Impossible (0x500001000880040000000000000000000000,0x10401414642c544000004000000000000000000)):=⟨k 9 6 12 0x5e56bfd6894885ac1377d93530d3e0d0061594d9a321e1829a07b2b19a46b348164c348821c0eb3017ba942817ea071e350b3cc9add64cdcb⟩
def b83:PLift (Impossible (0x4000400001000880140000000000000000000000,0x10410414442c544000004000000000000000000)):=⟨k 9 5 7 0xd1c284012145a31901f5d658990d62f83044763⟩
def b84:PLift (Impossible (0x4000400001000880040000000000000000000000,0x10410414442c544100004000000000000000000)):=⟨k 9 6 9 0x11ad5b634ce0d2f14306ce14e1b3933c58be021c6da0ca4374a66872086166a476ae2b⟩
def b85:PLift (Impossible (0x4000000400001000880140000000000000000000000,0x410410414442c544000004000000000000000000)):=⟨k 9 5 8 0x4ca90f2cb9641001c3828f20d486d590d8a10d80c4fe8458d95688a8b⟩
def b86:PLift (Impossible (0x400001000880140000000000000000000000,0x400410410414442c544000004000000000000000000)):=⟨k 9 6 9 0xd48a8b96d1e7290900304d486d5bad1705d254ac90b948f4606e40355b07fa116395a26171356eb45bf3⟩
def b87:PLift (Impossible (0x400001000880040000000000000000000000,0x410410414442c544100004000000000000000000)):=⟨k 9 4 6 0xe9ecd0e43290d948f45c28563⟩
def b88:PLift (Impossible (0x4000000001040880040000000000000000000000,0x40404042c544000000000000000000000000)):=⟨k 9 6 9 0x8b040e5caec11aad5e5b50b31e2f1c0303cc5f0485c8c169f72e5082912961a8c46c5e23506398a72e4b⟩
def b89:PLift (Impossible (0x4000000401800880040000000000000000000000,0x40404046c544000000000000000000000000)):=⟨k 9 5 10 0x49be12fa2c1899f020b2ab5aad5297d10ad4ac1a0ff2096272e9706e3⟩
def b90:PLift (Impossible (0x40000004010008800c0000000000000000000000,0x404040c6c544000000000000000000000000)):=⟨k 9 3 5 0xe686456951071403⟩
def b91:PLift (Impossible (0x4000000401010880040000000000000000000000,0x404040c6c544080000000000000000000000)):=⟨k 9 3 5 0x2a990de04ca03⟩
def b92:PLift (Impossible (0x4000000401000880040000400000000000000000,0x404040c7c544080000000000000000000000)):=⟨k 9 5 9 0x3aaa4cb0ca91d5c6806b1652b9caa88a9e4192da94e33ac06935c8d5c9c6800b⟩
def b93:PLift (Impossible (0x4008000401000880040000000000000000000000,0x404040c7c544080000400000000000000000)):=⟨k 9 5 8 0x31a34e41da37b16176982f240e0b260ab01da5db8b00b⟩
def b94:PLift (Impossible (0x4000000401000880040000000000000000000000,0x8404040c7c544080000400000000000000000)):=⟨k 9 6 10 0x22e96285c5e99f1058661bd2d82dc6cabc8241e2b14644b5522c08b295b2fa9d6540192aab906b0255019f3fc8b008d9c13⟩
def b95:PLift (Impossible (0x4000000005000880040000000000000000000000,0x40444046c544000000000000000000000000)):=⟨k 9 6 11 0x1d38780ba94953aab5dad0b73c28f42518a4542f90a30a72a6c9591c670f8c990f74aec61583⟩
def b96:PLift (Impossible (0x4000040001000880040000000000000000000000,0x40444446c544000000000000000000000000)):=⟨k 9 6 9 0x13207aa466b96574305b15ca5598f72e4f542a9c78c55ca468de48e55965888f15a361c783⟩
def b97:PLift (Impossible (0x4000010001000880040000000000000000000000,0x44444446c544000000000000000000000000)):=⟨k 9 6 10 0x23dc5e2287a922b49a842ac1821f2430200a4179b8ed6d68f04df6b151cf86c2192c8ed50ac6eaea94db8f9a1b0e0b⟩
def b98:PLift (Impossible (0x4000000001010880040000000000000000000000,0x45444446c544000000000000000000000000)):=⟨k 9 4 4 0x16d95251af86098bd0b⟩
def b99:PLift (Impossible (0x4010000001000880040000000000000000000000,0x45444447c544000000000000000000000000)):=⟨k 9 6 10 0xb5a9144704082b05b1473549a2e4f798f105a220c45e85d0cd34781ea8f9964b6cb006357902eb8c3⟩
def b100:PLift (Impossible (0x14000000001000880040000000000000000000000,0x1045444447c544000000000000000000000000)):=⟨k 9 4 7 0x10a11e91ec80eeaca0b94bdee3aa⟩
def b101:PLift (Impossible (0x4000000001000890040000000000000000000000,0x1001045444447c544000000000000000000000000)):=⟨k 9 4 8 0x1e48907b8bbf85523410b⟩
def b102:PLift (Impossible (0x4400000001000880040000000000000000000000,0x1001045444447c554000000000000000000000000)):=⟨k 9 6 10 0x628a91a99cd825a7a4daa431b0f481548235db5597fe6c88907d518e2842162a091cdbad901146db682412037ac46e3⟩
def b103:PLift (Impossible (0x4000000001000880040000000000000000000000,0x1041045444447c554000000000000000000000000)):=⟨k 9 4 5 0x4daa442f515ba4231b73⟩
def b104:PLift (Impossible (0x405000880040040000000000000000000,0x400040404042c544000000000000000000000000)):=⟨k 9 4 6 0x9551d95075b90235fc98e42b8d3b275c73⟩
def b105:PLift (Impossible (0x5000880040040000000000000000000,0x400040444042c544000000000000000000000000)):=⟨k 9 6 9 0x6d95da60847431a64ce1b746f4eccf2340af3973d6987b5233cc095e1caf1dfbc333cf01192df23f0d8c0eb15421a6a3⟩
def b106:PLift (Impossible (0x4000401000880040040000000000000000000,0x400040404442c544000000000000000000000000)):=⟨k 9 5 8 0x99d285aa4b4a1715b6d2e5882fb2842af158b558868199f3669f1ebc5a39a8532a2e6e3⟩
def b107:PLift (Impossible (0x401000880040040000000000000000000,0x400440404442c544000000000000000000000000)):=⟨k 9 5 8 0x367834d1a416540341b8ab8e1854d4ed60fc029cbbbfa468e455953⟩
def b108:PLift (Impossible (0x40001000880040040000000000000000000,0x400040444442c544000000000000000000000000)):=⟨k 9 4 7 0x264ef2a157814b8dd45bd8148d6c3⟩
def b109:PLift (Impossible (0x4100001000880040040000000000000000000,0x400044444442c544000000000000000000000000)):=⟨k 9 5 8 0x2162a0b2f357023a396d52221618d7261481166b91ac98a3⟩
def b110:PLift (Impossible (0x4001001000880040040000000000000000000,0x400054444442c544000000000000000000000000)):=⟨k 9 4 8 0x189e27af5124011d1cc78e506e14f4a3⟩
def b111:PLift (Impossible (0x4000801000880040040000000000000000000,0x400054544442c544000000000000000000000000)):=⟨k 9 5 8 0x1a913929648b1a751a36704f12e1eb0a0c973⟩
def b112:PLift (Impossible (0x4000001000880040040000000000000000000,0x4000545c4442c544000000000000000000000000)):=⟨k 9 6 10 0x76ae48a8b4ac4d128d13c414a2b2d76a714324fbc10b815c5a26cbc59be171356a592d2e3372582ef45cc2c56b872320ae2eeb⟩
def b113:PLift (Impossible (0x1000880040040000000000000000000,0x400444444442c544000000000000000000000000)):=⟨k 9 4 7 0x8a8455c5478fde39270546c3⟩
def b114:PLift (Impossible (0x400000000005000880040000400000000000000000,0x400040404042c544000040000000000000000000)):=⟨k 9 6 10 0xa481c6858040a2bb58e7a9e530daa348c26506d4d320dc4205e62bb7d269b98d41250795a2933⟩
def b115:PLift (Impossible (0x5000880040000400000000000000000,0x40400040404042c544000040000000000000000000)):=⟨k 9 6 9 0xd6153ed70d1469e2bcc4199593212aceb154224f1d47b56a793253c98a345ba526a68475df3⟩
def b116:PLift (Impossible (0x100001000880040000400000000000000000,0x400040404442c544000040000000000000000000)):=⟨k 9 5 8 0x153c8455aaacf2a7900cc52e3e551d983dc373dac9204fdce9214133⟩
def b117:PLift (Impossible (0x4000001000880040004400000000000000000,0x400050404442c544000040000000000000000000)):=⟨k 9 5 10 0xdb39b2924501e16835a8890ba28df0375226244501f0fd444379bd5c6643439e306273⟩
def b118:PLift (Impossible (0x4000001000880140000400000000000000000,0x400050404442c544000044000000000000000000)):=⟨k 9 4 5 0x9256b44801e7337680b92⟩
def b119:PLift (Impossible (0x4000101000880040000400000000000000000,0x400050404442c544100044000000000000000000)):=⟨k 9 5 8 0x152c4a73e5e1b30559867de4c71b78e3cdf9928f0c47392⟩
def b120:PLift (Impossible (0x4000001000880040000400000000000000000,0x400050414442c544100044000000000000000000)):=⟨k 9 6 10 0x5260e440149a4b530db253cea9a6498090d99e377ed490247f1f5b927371b97a91c8c783521f0e92027899da5a929e33361a440185e246f2600e18264939833⟩
def b121:PLift (Impossible (0x40001000880040000400000000000000000,0x400450404442c544000040000000000000000000)):=⟨k 9 5 9 0x31244d4a94278e1d260eb4e489a222c33c371d2596b915654d96aaad273248970eab⟩
def b122:PLift (Impossible (0x1000880040000400000000000000000,0x400454404442c544000040000000000000000000)):=⟨k 9 6 10 0x23536d8e1cb45b8da6b8152aca9a2926c3f3aada6c9ea0a8abf28ac2d12e39e24e8612f5212927e755933⟩
def b123:PLift (Impossible (0x400000000005000880040000004000000000000000,0x400040404042c544000040400000000000000000)):=⟨k 9 6 8 0x32b1d00e4b2636a6a942fe102f32cc9782c98e9982caa0ab60c65726182e0dab182403948f2b⟩
def b124:PLift (Impossible (0x400000000401000880040000004000000000000000,0x400040404442c544000040400000000000000000)):=⟨k 9 3 4 0x15b0e7ec9b0eb⟩
def b125:PLift (Impossible (0x400000040001000880040000004000000000000000,0x400040444442c544000040400000000000000000)):=⟨k 9 5 9 0x5363b38e0e010d1e065c4b4622b14b8d11ab004c3⟩
def b126:PLift (Impossible (0x400000000001000880040000004000000000000000,0x400044444442c544000040400000000000000000)):=⟨k 9 6 9 0x16a99cbfc1a90d29c2c8f06ced323c6278b07a5829a90d1c10cc132324a1364c3347e1460a0752024cd8de6a901fac8663⟩
def b127:PLift (Impossible (0x4000000000000401000880040000004000000000000000,0x40400040404042c544000040400000000000000000)):=⟨k 9 5 6 0x149ab8ec70555155f650b76f03e28db26cceb⟩
def b128:PLift (Impossible (0x4000000000000001000880040000004000000000000000,0x40400040444042c544000040400000000000000000)):=⟨k 9 6 11 0x2df3d247d1926fba8f1ca782148ed369d1bb3051da19e2caf47851dad5699600f8cc7430553aa7848ed26287b58a74133⟩
def b129:PLift (Impossible (0x401000880040000004000000000000000,0x400040400040404042c544000040400000000000000000)):=⟨k 9 5 7 0x22daa8c9d68b4dbc13b57077d550c1277c8f7363⟩
def b130:PLift (Impossible (0x5000880040000004000000000000000,0x400040400040444042c544000040400000000000000000)):=⟨k 9 4 7 0x62741a784187c70ec3⟩
def b131:PLift (Impossible (0x40001000880040000004000000000000000,0x400040400040444442c544000040400000000000000000)):=⟨k 9 5 10 0x89b2c0adb074dd920564ea3a1542ae4a7a0c3⟩
def b132:PLift (Impossible (0x1000880040000004000000000000000,0x400040400044444442c544000040400000000000000000)):=⟨k 9 6 12 0x1b38b0e5383878e26966a72d18d0c351da572639810cbf428d1318af8e86cb758bc391d0d40a114eba54501dd7061d5133⟩
def b133:PLift (Impossible (0x400000000001000880140000000000400000000000,0x400040404042c544000040404000000000000000)):=⟨k 9 3 5 0xb2412be93664b⟩
def b134:PLift (Impossible (0x400000000005000880040000000000400000000000,0x400040404042c544100040404000000000000000)):=⟨k 9 5 8 0xe1a0ba59cdcadace6edf698a61a16031a2400d2965fe96a6a34c99d4133⟩
def b135:PLift (Impossible (0x400000100001000880040000000000400000000000,0x400040404442c544100040404000000000000000)):=⟨k 9 5 6 0x9b50b4be926d46b9a8c53a01be2e9cc488af6b⟩
def b136:PLift (Impossible (0x400000000001000880040000000000400000000000,0x400050404442c544100040404000000000000000)):=⟨k 9 6 9 0xb531a234221490084cce134d1520d699458ce0c860348823d2e2f16a0ac8d2c8037583828c1539842dd34028548722c6d629d3d08ef92e2b⟩
def b137:PLift (Impossible (0x400000000005000880040000000000000000000000,0x400040404042c544000040404000400000000000)):=⟨k 9 5 8 0x6fa7476bb786d06697e951e568b15f2dd2fa4a046cb2483⟩
def b138:PLift (Impossible (0x400000000001000880040000000000000000000000,0x400040404442c544000040404000400000000000)):=⟨k 9 6 12 0x48dc586cbe2438e1d51a8499604142c994d108c7158a452842345d183301b20438cebdc93314e9e840c3be4b⟩
def b139:PLift (Impossible (0x5000880040000000000000000000000,0x40400040404042c544000040404000000000000000)):=⟨k 9 5 7 0x9554b0f6a4fe0e69520c180dd19514824b⟩
def b140:PLift (Impossible (0x1000880040000000000000000000000,0x40400040404442c544000040404000000000000000)):=⟨k 9 6 12 0x44d7e650298e18bc19a305a2771d1e16b8e3078d703284f428c562f65c5e195723854245f6ae3149861d56d6234a852540c3aeaa4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 126 (s 74 (s 76 b0.down (s 64 b1.down (s 70 b2.down b3.down))) (s 109 (s 68 b4.down (s 122 b5.down (s 140 b6.down b7.down))) (s 130 b8.down (s 95 (s 89 b9.down (s 79 b10.down b11.down)) (s 81 (s 68 b12.down (s 84 b13.down (s 76 b14.down b15.down))) (s 67 (s 89 b16.down b17.down) (s 144 (s 53 b18.down (s 46 b19.down b20.down)) b21.down))))))) (s 134 (s 136 (s 84 b22.down (s 91 b23.down (s 140 b24.down (s 147 b25.down (s 119 b26.down b27.down))))) (s 130 (s 91 b28.down (s 119 b29.down (s 147 b30.down b31.down))) (s 142 (s 121 b32.down (s 91 b33.down (s 96 b34.down (s 101 b35.down (s 141 b36.down b37.down))))) (s 154 (s 115 b38.down (s 121 b39.down (s 109 b40.down b41.down))) (s 160 (s 121 b42.down b43.down) (s 100 b44.down (s 172 (s 121 b45.down b46.down) (s 76 b47.down (s 82 b48.down b49.down))))))))) (s 110 (s 136 (s 129 b50.down (s 121 b51.down (s 125 b52.down b53.down))) (s 121 b54.down (s 131 b55.down (s 101 b56.down (s 91 b57.down (s 81 b58.down b59.down)))))) (s 142 (s 74 (s 128 b60.down (s 122 b61.down (s 146 b62.down (s 152 b63.down b64.down)))) (s 122 (s 144 b65.down (s 114 b66.down (s 174 b67.down b68.down))) (s 128 (s 144 b69.down (s 84 b70.down (s 89 b71.down b72.down))) (s 146 (s 114 b73.down (s 84 b74.down (s 154 b75.down (s 174 b76.down b77.down)))) (s 152 (s 50 b78.down b79.down) (s 140 (s 136 b80.down (s 121 b81.down b82.down)) (s 158 (s 92 b83.down b84.down) (s 92 (s 170 b85.down b86.down) b87.down)))))))) (s 158 (s 114 b88.down (s 130 (s 119 b89.down (s 91 b90.down (s 112 b91.down (s 70 b92.down (s 147 b93.down b94.down))))) (s 122 b95.down (s 138 b96.down (s 136 b97.down (s 112 b98.down (s 148 b99.down (s 160 b100.down (s 100 b101.down (s 154 b102.down b103.down)))))))))) (s 78 (s 122 (s 130 b104.down b105.down) (s 130 (s 146 b106.down b107.down) (s 138 b108.down (s 146 (s 140 b109.down (s 132 b110.down (s 131 b111.down b112.down))) b113.down)))) (s 70 (s 122 (s 166 b114.down b115.down) (s 140 b116.down (s 146 (s 74 b117.down (s 92 b118.down (s 128 b119.down b120.down))) (s 138 b121.down b122.down)))) (s 62 (s 166 (s 122 b123.down (s 130 b124.down (s 138 b125.down b126.down))) (s 182 (s 130 b127.down b128.down) (s 130 b129.down (s 122 b130.down (s 138 b131.down b132.down))))) (s 166 (s 46 (s 92 b133.down (s 122 b134.down (s 140 b135.down b136.down))) (s 122 b137.down b138.down)) (s 122 b139.down b140.down))))))))))

end OMA.AP216.Cube5

namespace OMA.AP216.Cube6
def initR : Nat := 0x1400804000000000000000000000000
def initB : Nat := 0x28140104000000000000000000000
def palCh0 : Nat := 0x20a0b8a6b1a540a863b62b86352f5d3380ada3a13698aeaca2739d3fa44782997c9b6e936443419a5f9c79947f9750385a53679f3d346a486196697d7e4a3b654690873c958d7591454b8f925b4d847b588c888b5257494f555183424489
def palNc0 : Nat := 0x5463a923183222a7b0241eb7a12babc3a82e332f2c7227203a35363116b693a52d3f9b6ea4a09f70827394ac809d99984d9a3d907c9646405f3e3ba2438667795d509c974147654b7f9269878f5a536a4a387e95644591347b8b615b3c758c8d484f7d495758425284448851558983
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=true→c 118=true→c 86=false→c 92=false→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h118 h86 h92 h98 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 118 ∨ i.val = 98 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h118
    · exact h98
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 86 ∨ i.val = 92 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h86
    · exact h92
def b0:PLift (Impossible (0x10003400804001000000000000000000000,0x28140104000000000000000000000)):=⟨k 9 6 9 0x31a47b0082e96d4e4a331aa793a166ba241100f164e4419d3c8cac94e8c6f9f065a76adc64962124ceb5813⟩
def b1:PLift (Impossible (0x4003400804001000000000000000000000,0x10000028140104000000000000000000000)):=⟨k 9 6 9 0x1481726d3b4858936af8aa4e008193045a33bce80ce96d763e5362a8114b6ba184db4a112f4633305a84f155a2ede0ba3901ce4b⟩
def b2:PLift (Impossible (0x1003400804001000000000000000000000,0x14000028140104000000000000000000000)):=⟨k 9 4 6 0x1ad262506680e122309b6dc26bd7000b⟩
def b3:PLift (Impossible (0x100003400804001000000000000000000000,0x15000028140104000000000000000000000)):=⟨k 9 5 8 0x394610d21b74e083b4013342157097efe2cfc0c4b5a2a12f24cfc191b3⟩
def b4:PLift (Impossible (0x3400804001000000000000000000000,0x115000028140104000000000000000000000)):=⟨k 9 6 12 0x66ade27f0c3509c8b5242001563b509c8b494f125ea032c88d49a2c939d09b81457885da548cb4951339201d57cb2429b200942afc1b3⟩
def b5:PLift (Impossible (0x1400804001202000000000000000000,0x2028140104000000000000000000000)):=⟨k 9 6 11 0x6db895bc9407644596741cdd045e266fca69b65e8967d9764968bac4744737412df3258664a75e0f959682587b5b13280c2b⟩
def b6:PLift (Impossible (0x1400804001280000000000000000000,0x2028140104002000000000000000000)):=⟨k 9 5 9 0x6d9a356a74907a9d292debd2ad517875c18930632b5a560474bc703ccbd348eb⟩
def b7:PLift (Impossible (0x1400806001200000000000000000000,0x2028140104082000000000000000000)):=⟨k 9 6 9 0x6215f802d2601d2b3be96c800935ca82a011c6e10980381ca66bde40150299d757cb3792dc1801083⟩
def b8:PLift (Impossible (0x1400804003200000000000000000000,0x2028142104082000000000000000000)):=⟨k 9 6 9 0x2294b983825ab0cdd0738a73973d72d52c81a2eb606941ce79c3e017af528361ce64896bd0934506e39584a98b3⟩
def b9:PLift (Impossible (0x1400884001200000000000000000000,0x2028142106082000000000000000000)):=⟨k 9 5 8 0xdcbf0d285bd2e9e6a5fcab58537571c3d5b90a6e02b⟩
def b10:PLift (Impossible (0x1400804001200000000000000000000,0x20281c2106082000000000000000000)):=⟨k 9 6 9 0x25b67e214fb4aacb91be714ef0da752424c6765b8f947202074941ae42f0407745452ed5bb950f2c02bba7ac10124f5f52830c89371853⟩
def b11:PLift (Impossible (0x1400a04001000800000000000000000,0x2028140104200000000000000000000)):=⟨k 9 3 3 0x125f1a0⟩
def b12:PLift (Impossible (0x1400804001000800000000000000000,0x2028340104200000000000000000000)):=⟨k 9 6 10 0x106cae53d204d0b532d0b3daac3ca57756b437532ed7c6235556e54140232a17d24210433c887a624501b0b1856b90af6a2c218229da01955958fcb⟩
def b13:PLift (Impossible (0x1400c06001000000000000000000000,0x2028140104200800000000000000000)):=⟨k 9 5 10 0x4b97aa825bc92497e6d4d78324d96654ad7d2d5603b481c32ecf495351a297ad623⟩
def b14:PLift (Impossible (0x20001400c04001000000000000000000000,0x2028142104200800000000000000000)):=⟨k 9 4 9 0x117412b10a80e04caa3255ac862b63cb⟩
def b15:PLift (Impossible (0x21400c04001000000000000000000000,0x20002028142104200800000000000000000)):=⟨k 9 5 9 0x3b25475f492bca952b4b468b538e0878903fd335da50763⟩
def b16:PLift (Impossible (0x1400c04001000000000000000000000,0x20022028142104200800000000000000000)):=⟨k 9 6 9 0xf264935c00d83240f6a65a174b64010ac797e92e7ad560537b2b170acb5580ef2431b1b0c2b⟩
def b17:PLift (Impossible (0x200001400804001000040000000000000000,0x2028540104200800000000000000000)):=⟨k 9 6 10 0x1790a487ce8c524a0351b90ae642404c8b81a8910ccd6a883688566443951230da234643⟩
def b18:PLift (Impossible (0x1400804001000040000000000000000,0x200002028540104200800000000000000000)):=⟨k 9 6 9 0x2948fa28c817e52e070a9caa8f064a9447d844862385b40952f45d163c1f2559670afb34340508e9415a4ac8b018289020af122d8b⟩
def b19:PLift (Impossible (0x41400804001000000000000000000000,0x2028540104200840000000000000000)):=⟨k 9 6 9 0x2ce932d9c860fcbd7a88e233cd9002c80119178ba91c465911a08fe3755bc4e008bc7cb44f80adab⟩
def b20:PLift (Impossible (0x1400804001000000000000000000000,0x42028540104200840000000000000000)):=⟨k 9 5 8 0x6be094cf42dd44647150ac1dab3f96195adbc3234dd4470932c8b⟩
def b21:PLift (Impossible (0x340080c000400000000000000000000,0x28140105000000000000000000000)):=⟨k 9 5 8 0x1640729f1451cab4da8b53a5a38f302d16f135550339502054a3af530972d4683⟩
def b22:PLift (Impossible (0x340080c000800000000000000000000,0x28140105400000000000000000000)):=⟨k 9 4 7 0xb26932780d24343e527cd942b⟩
def b23:PLift (Impossible (0x340080c000200000000000000000000,0x28140105c00000000000000000000)):=⟨k 9 5 7 0x4c9a9aa0219ad0d47c2d536816b487a80123⟩
def b24:PLift (Impossible (0x340080c000000000000000000000000,0x28140105e00000000000000000000)):=⟨k 9 6 12 0x651483302410b55d9cb287063002b542c042b00628f472ae48e8c7244e0e4a2c7439586868e2b851ef39322291312e15858b572e1d1c8d950010314643⟩
def b25:PLift (Impossible (0x160080c000000000000000000000000,0x2028140105000000000000000000000)):=⟨k 9 4 6 0xd60f8a9c80719abd0091b64d40643⟩
def b26:PLift (Impossible (0x2140080c000000000000000000000000,0x2228140105000000000000000000000)):=⟨k 9 6 9 0x5a0e711a672be468a2c22ee1523cf1414206128c128a2dcc72321e24df130831499e878e17a3⟩
def b27:PLift (Impossible (0x1400a0c000000000000000000000000,0x22228140105000000000000000000000)):=⟨k 9 4 6 0x7ac9f0f62464fc3d011ccb⟩
def b28:PLift (Impossible (0x140082c000000000000000000000000,0x22228340105000000000000000000000)):=⟨k 9 5 10 0xd7414d2182a37055ae26b110b84c97999003955a79990c3b2c54cb⟩
def b29:PLift (Impossible (0x140080c000000000000000000000000,0x22228360105000000000000000000000)):=⟨k 9 6 10 0x12b57a044c9eb6489f20c90255418e46ad094cb6ac06997213f83033b66cb1540658a6536731c546d2180fcb⟩
def b30:PLift (Impossible (0x11400804200100000000000000000000,0x28148105000000000000000000000)):=⟨k 9 5 10 0x548d09ca6fa44604840329a37982af566bc4aa698b449939c10e683d5c240c3⟩
def b31:PLift (Impossible (0x11400804200000000000000000000000,0x28148105100000000000000000000)):=⟨k 9 5 7 0x31609a946d5ed45c72e15ef3556356e3152232851ef62718f3⟩
def b32:PLift (Impossible (0x31400804008000000000000000000000,0x28148305000000000000000000000)):=⟨k 9 5 7 0x22453b464c5203050b0b64d9c6b5ca57274663⟩
def b33:PLift (Impossible (0x11400804008000000000000000000000,0x20028148305000000000000000000000)):=⟨k 9 6 10 0x255c8c01f552fd13944a0e16ab3da54c401fab164311a3b5a71af52189e5681d0bc2c94940b2520a31a09e8b64d5e60164be5063042e6857af912a058d1408c2b⟩
def b34:PLift (Impossible (0x11400804010200000000000000000000,0x2814830d000000000000000000000)):=⟨k 9 6 9 0xb51389386563fad13a66cb9ccac4c8ab6b060a6b1cc971cd52c783fac1059b81268b87cb032167a3⟩
def b35:PLift (Impossible (0x11400804000300000000000000000000,0x2814831d000000000000000000000)):=⟨k 9 5 9 0x3c95f65670211465f2c2c634dd21435ba8722819038cd2acf9c2818643⟩
def b36:PLift (Impossible (0x11400804000600000000000000000000,0x2814831d100000000000000000000)):=⟨k 9 3 4 0xb9d26b0d63224c4b⟩
def b37:PLift (Impossible (0x11400804000200000000000000000000,0x2814831d500000000000000000000)):=⟨k 9 6 10 0x55b00d6097300863425c2471a5222719d16a27c16354a08a4331323e6a955a8304aa06c374b77c2f5118b3218a89f0050d6a3⟩
def b38:PLift (Impossible (0x11400a04000000000000000000000000,0x2814830d200000000000000000000)):=⟨k 9 5 8 0x95204b27a521c0c169965687874e4a27c06505f6487858a89ec98b⟩
def b39:PLift (Impossible (0x11400804000000000000000000000000,0x2834830d200000000000000000000)):=⟨k 9 5 11 0x2b0434e90a74852162232252b644614a321daf5f05ba42ba849c70e50548eeb⟩
def b40:PLift (Impossible (0x1440804000000100000000000000000,0x10028148105000000000000000000000)):=⟨k 9 5 8 0x42e1e15808f8ad62a121f8e94161604311a0d92d420068a07c0c30b⟩
def b41:PLift (Impossible (0x1440804010000000000000000000000,0x10028148105000100000000000000000)):=⟨k 9 4 6 0x31aa71e290075e225e2c3⟩
def b42:PLift (Impossible (0x1440804000100000000000000000000,0x10028148115000100000000000000000)):=⟨k 9 6 10 0x1d5387782c004c04e7aa638788110aaf40759f00b8666c04e6d412d33b409ad5c040c3⟩
def b43:PLift (Impossible (0x1440804000000000000000000000000,0x10028148115100100000000000000000)):=⟨k 9 6 10 0x332a4cc817007b82c0238d72ef008e905c247bcc178e0338d6e58966b77813042cde008b0b00d78b1583458287c3⟩
def b44:PLift (Impossible (0x1400804010280000000000000000000,0x10068148105000000000000000000000)):=⟨k 9 4 8 0xa4f08149166e901e0af3617018a3⟩
def b45:PLift (Impossible (0x1400804000281000000000000000000,0x10068148115000000000000000000000)):=⟨k 9 4 5 0x1120e01add26dd1800cc12e743⟩
def b46:PLift (Impossible (0x1400804000280000000000000000000,0x10068148115001000000000000000000)):=⟨k 9 6 12 0x264ef84e9cf52c76c223c25572c558e954580172a1f82afb28b8403c06ce959706d91197335066a3⟩
def b47:PLift (Impossible (0x1400804040080000000000000000000,0x10068148105200000000000000000000)):=⟨k 9 5 8 0xd500eba59d197280206221ee50117b963bb787a92b854065b2d0feb⟩
def b48:PLift (Impossible (0x1400804008080000000000000000000,0x10068148145200000000000000000000)):=⟨k 9 6 10 0x8094fd60b9207ebf78d60e165b51767080e5fde4902c19b3fc88a2068b86f9c0203982c59570e10d61d52a70211973⟩
def b49:PLift (Impossible (0x1400804000080000000000000000000,0x1006814814d200000000000000000000)):=⟨k 9 5 10 0x4a478a55c6e23f94ac87f93256787595103918d032e35590996cc0163d28e410eeb⟩
def b50:PLift (Impossible (0x4001400804000400010000000000000000,0x10068148105080000000000000000000)):=⟨k 9 4 6 0x2201146c9d1feb472b6a⟩
def b51:PLift (Impossible (0x4001400804000000010000000000000000,0x10068148105480000000000000000000)):=⟨k 9 6 9 0x435953f86e4c9fbf2946690252504334e2b97c132800b82e1843943baacc092294205f0e468c3744399f0e856f0e2b⟩
def b52:PLift (Impossible (0x4001400804000000200000000000000000,0x10068148105080010000000000000000)):=⟨k 9 6 12 0xaea4c6278254ba4f1f54d427a93962a45c4f81b262b41b620f15b6286391bc88c7c3853bf54c096e335a3c66c4666b31bafd59c860a81c6a3⟩
def b53:PLift (Impossible (0x4001400804000004100000000000000000,0x10068148105080210000000000000000)):=⟨k 9 4 7 0x45fbc6a936282af1700c6034ce83⟩
def b54:PLift (Impossible (0x4001400804000004000000000000000000,0x10068148105080310000000000000000)):=⟨k 9 6 9 0x8bc7c5e77be6e98727051bdc028268a46e38b1c881be430f86896aa49d7d51a755d0d224ed4e331c7aa75f17004bc489f24e0671530748ad4b⟩
def b55:PLift (Impossible (0x4001400804000000000000000000000000,0x10068148105084210000000000000000)):=⟨k 9 6 13 0x3491c56d0cd2671bc146f04a129743e18adbaa1c78ae9204a4c38809e672494dd0968b751444cd3039182618ef94250c7712ae6d5a46315cbe86a301b54676a13d1546e3⟩
def b56:PLift (Impossible (0x80001400804000000010000000000000000,0x4010068148105080000000000000000000)):=⟨k 9 6 11 0x560868d915b164f144a0d88c9b67ef1195e2bd70aa503a1e2a452029c85f05c2c8f1344e3e18e60f1a52d023e10e2bc5893247b195bad0827afcb⟩
def b57:PLift (Impossible (0x80001400804000000300000000000000000,0x4010068148105080010000000000000000)):=⟨k 9 5 11 0x1d2e7e908339d06fc42fc1f547b1fe68e61c6590532643a2⟩
def b58:PLift (Impossible (0x80001400804000000200000000000000000,0x4010068148105080110000000000000000)):=⟨k 9 6 12 0x18b8a634c9d3d71fdc72d79597a5e327a875b8fd2044940c33a70bcead32d4237ab8acd46ab395e58285f83eb8f5e50c46c57c345c58ad4b⟩
def b59:PLift (Impossible (0x80001400804200000000000000000000000,0x4010068148105080210000000000000000)):=⟨k 9 4 5 0x664ef61591bdc70f54c9c780d7ac4b⟩
def b60:PLift (Impossible (0x80001400804000000000000000000000000,0x4010068148305080210000000000000000)):=⟨k 9 6 10 0xac5f09f077e244b1cb0e13e056c30d47ea4c82e0a598cd2a314c513c531c3953af05d0d145606aa631562e8b⟩
def b61:PLift (Impossible (0x1008001400804000000200000000000000000,0x84010068148105080000000000000000000)):=⟨k 9 5 9 0x88e48b86e06f94bd6abe711e5d5599bd6d2a91663⟩
def b62:PLift (Impossible (0x1000001400804000000200000000000000000,0x8c010068148105080000000000000000000)):=⟨k 9 6 9 0x2a44b4f3ea90f3f264fe4f8d29acd5a21ab5e35a61588d759221da5199142a5311baba91c15c1162332c92606a09abe1141ed783⟩
def b63:PLift (Impossible (0x1000001400804000000100000000000000000,0x84010068148105080200000000000000000)):=⟨k 9 4 6 0x2dbaa626b59be0460b16a9ba8a04c683⟩
def b64:PLift (Impossible (0x1000001400804000000000000000000000000,0x84010068148105080300000000000000000)):=⟨k 9 6 8 0x15782ac8d547baaf0d49ee642f3855349ac49401ab4c1603d4d60b5b2b588c4b05058ad4b⟩
def b65:PLift (Impossible (0x1400804200000000000000000000000,0x1084010068148105080000000000000000000)):=⟨k 9 4 8 0x15557abe0d44e7116d9ccd625b0⟩
def b66:PLift (Impossible (0x1400804040000000000000000000000,0x1084010068148305080000000000000000000)):=⟨k 9 5 6 0x6b788f3c4a4ff3275490d86c40a77a86083⟩
def b67:PLift (Impossible (0x1400804000000000000000000000000,0x1084010068148345080000000000000000000)):=⟨k 9 6 9 0x1520a042e0cd6c44395e19258b0086145a36702291e44fb39aa97058334a364b01b01e98627c2806b9e5c093ba51f2cf752c8663⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 84 (s 121 (s 136 b0.down (s 134 b1.down (s 132 b2.down (s 140 b3.down b4.down)))) (s 81 (s 73 b5.down (s 79 b6.down (s 97 b7.down (s 85 b8.down (s 103 b9.down b10.down))))) (s 71 (s 105 b11.down b12.down) (s 106 (s 97 b13.down (s 137 b14.down (s 125 b15.down b16.down))) (s 66 (s 141 b17.down b18.down) (s 126 b19.down b20.down)))))) (s 99 (s 121 (s 82 b21.down (s 83 b22.down (s 81 b23.down b24.down))) (s 117 b25.down (s 125 b26.down (s 105 b27.down (s 101 b28.down b29.down))))) (s 124 (s 93 (s 80 b30.down b31.down) (s 87 (s 125 b32.down b33.down) (s 81 (s 88 b34.down (s 80 b35.down (s 82 b36.down b37.down))) (s 105 b38.down b39.down)))) (s 114 (s 68 b40.down (s 88 b41.down (s 80 b42.down b43.down))) (s 79 (s 81 (s 88 b44.down (s 72 b45.down b46.down)) (s 90 b47.down (s 87 b48.down b49.down))) (s 134 (s 64 (s 82 b50.down b51.down) (s 69 b52.down (s 74 (s 68 b53.down b54.down) b55.down))) (s 139 (s 64 b56.down (s 69 (s 68 b57.down b58.down) (s 93 b59.down b60.down))) (s 144 (s 69 (s 135 b61.down b62.down) (s 68 b63.down b64.down)) (s 93 b65.down (s 90 b66.down b67.down))))))))))

end OMA.AP216.Cube6

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9.H2 :=
  ⟨OMA.AP216.Cube0.finish OMA.AP216.Cube0.closed_root,
    OMA.AP216.Cube1.finish OMA.AP216.Cube1.closed_root,
    OMA.AP216.Cube2.finish OMA.AP216.Cube2.closed_root,
    OMA.AP216.Cube3.finish OMA.AP216.Cube3.closed_root,
    OMA.AP216.Cube4.finish OMA.AP216.Cube4.closed_root,
    OMA.AP216.Cube5.finish OMA.AP216.Cube5.closed_root,
    OMA.AP216.Cube6.finish OMA.AP216.Cube6.closed_root⟩
