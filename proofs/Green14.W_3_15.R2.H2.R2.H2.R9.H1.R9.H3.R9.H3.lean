import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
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




def initR : Nat := 0x8002100000000000000000000000000
def initB : Nat := 0x228242200000000000000000000000
def palCh0 : Nat := 0x33252a27bfb12ca8262823a39ca0aba7afa9219f99299032512ba536302d31359a3c346c4538985983a1629d5c2f8b373e964a94806776587f5b538f92956b60933a919b3b658539816479734c433d978d5e498c4f3f7c444088845a77706a4d527a54508778417d4e42564b477e4882868a6e46
def palNc0 : Nat := 0x192ea0af511fa227259a36322c8ba7a523b130a32196a99c2b3134299d9833a13c949992354a6c452f2d973a3e388576378362813b8c677c93443960918d9b5880954c79595c8440657f70495b888a3d4f7a42646b778f73503f43535a5e877854485682466a477e4e7d6e41864d4b52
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 123 ∨ i.val = 109 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h104
    · exact h123
    · exact h109
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
    · exact h111
    · exact h97
def b0:PLift (Impossible (0x48002100068000000000000000000000,0x228242200000000000000000000000)):=⟨k 9 6 10 0x2964c503764c5057b911d968963d3324a4d144b31a66886917f2b56b91185344ea447cb148acb2d5e16b9a23cd261a1122b10e3⟩
def b1:PLift (Impossible (0x48006100028000000000000000000000,0x228242240000000000000000000000)):=⟨k 9 6 11 0x32e93c683a52365eaab6cd9fb96a71c856f0e97c4a936a82d958fe1f5ecc76bd7d5f648b15e2b05d1757b1eb06d9d3b2f56f90a71913⟩
def b2:PLift (Impossible (0x48002100028100000000000000000000,0x22c242240000000000000000000000)):=⟨k 9 5 7 0x3550bc6712af86168c9692d32c897234d322dd3385a936afd2e3⟩
def b3:PLift (Impossible (0x48002110028000000000000000000000,0x22c242240100000000000000000000)):=⟨k 9 6 8 0x3cc86c8d349f26cbebab35f1b5e8b0fd75634e4a538689fa6ac4b2daddd49d7a654b88e432d17a3⟩
def b4:PLift (Impossible (0x48002100028000000000000000000000,0x22c252240100000000000000000000)):=⟨k 9 6 12 0xcbe96a6565b15f871c225856ab6aa471b64ab8fa9d185328377af49b0db254e975c2e88abd9ba5b3a39e6cb3489adc9a57216b57d5bab561744acdb3a77044de6e9dc353d623⟩
def b5:PLift (Impossible (0x801210002c000000000000000000000,0x40228242200000000000000000000000)):=⟨k 9 4 5 0x7a7ce0bc3712905c2c6b⟩
def b6:PLift (Impossible (0x800210002d000000000000000000000,0x40238242200000000000000000000000)):=⟨k 9 4 5 0xb4a924a3347a930684⟩
def b7:PLift (Impossible (0x800210002c000000000000000000000,0x40238242201000000000000000000000)):=⟨k 9 7 11 0x27695fd52911c6d919e5d6b574586d94ddea229ad2cd450a765c25c867220f32adc3821726d95ae53443cec919a2a654855be559458ad17a68846b5b6458d9be75b50b94857b911d9694e9704e7828e7384759e701ae12937e7e9a3c6b1043⟩
def b8:PLift (Impossible (0x8002120028000000000000000000000,0x40228242204000000000000000000000)):=⟨k 9 7 12 0x3d3c7f02133c73af05b78053772252756a39da75e9221cdc2f86206b156a156a33d0de3a8ca9926cf4a62a3cf163f831c2919a3e30196d10c0082919d7e16aa9c6806e345e3a13⟩
def b9:PLift (Impossible (0x8002101028000000000000000000000,0x40228262204000000000000000000000)):=⟨k 9 6 9 0x562bebeb1388b45c30f319678eb4a42cb932cfd625fa70ec9b3c7995c712c57ea8949d5a8d96a13⟩
def b10:PLift (Impossible (0x10008002100028000000000000000000000,0x40228263204000000000000000000000)):=⟨k 9 5 8 0x5a7e86138849cb1e204b2da1474e3b5c21ed625a0a8ad72d5b2bdfdcc6b⟩
def b11:PLift (Impossible (0x4000008002100028200000000000000000000,0x10040228263204000000000000000000000)):=⟨k 9 4 7 0x14a0b15f282bfa9cad6ebd495ccaa9eb⟩
def b12:PLift (Impossible (0x8002100028200000000000000000000,0x4010040228263204000000000000000000000)):=⟨k 9 7 12 0x112c7a17d19c0e5b5cb9c8a4a8640351a284f94c31efb72f0afe84bb4891e645bef944f440744d1422e7e989cb6ae92c079b2b1eb90a1ae72a3428ad59f2b5ec7e2c170d6852e5f5925ebc51ada1511815853⟩
def b13:PLift (Impossible (0x200008002100028000800000000000000000,0x10040228263204200000000000000000000)):=⟨k 9 5 8 0x8787d29c57e80b15f58ac0bc72b56c5b2519e02b75f023⟩
def b14:PLift (Impossible (0x200008002100028000000000000000000000,0x10040228263204200800000000000000000)):=⟨k 9 7 13 0xdda5dcf265a5117233d8bd271e32c4a425b859d68b8ed3e3fbda6f98328b3c8908de85415c81596d7a5a6fcc489f897a72d8b14a173af94474be9be153151e7f94a62b55daf0f1a8fab⟩
def b15:PLift (Impossible (0x8002100028000000000000000000000,0x210040228263204200000000000000000000)):=⟨k 9 6 9 0x332ca0365fa12de6b86af0a3456af084f14639769155a55ee628c2a2b91a840025aa8c71ae7542b51a2dc139518852f3900e3c057cb542713feb91b93⟩
def b16:PLift (Impossible (0x28002100008002000000000000000000,0x228242220000000000000000000000)):=⟨k 9 7 11 0x1468f22f2a0e729c28cd162d144c12672a7d23dcc96a8d1ab37587e84bd0eb14c58e74e35c965344450111d38d2298bc5c0d722069b6461fd468c609f0a3d5427e9c0d41a81893⟩
def b17:PLift (Impossible (0x8002100008002800000000000000000,0x20228242220000000000000000000000)):=⟨k 9 6 11 0x16ad703f937c52ff4a3c6283484a545644804ae1329515812d359a95c37cbc274b40bc6ac0d7bead54082c19b160354be8e4a304f97cb62d0b⟩
def b18:PLift (Impossible (0x8002100008022000000000000000000,0x20228242220000800000000000000000)):=⟨k 9 6 8 0x54d82656a693f301afc02d468b0c87def8a3157e350a893655268c269f7f4c903382c6b4cc347921ad0b⟩
def b19:PLift (Impossible (0x8002900008002000000000000000000,0x20228242220020800000000000000000)):=⟨k 9 6 10 0x6e2d01a4c827047ccd3aba4e1394385a9c78d1aac5f0362d5682a89302cd3735d907f1345660356bcd20984d3241623⟩
def b20:PLift (Impossible (0x8802100008002000000000000000000,0x20228a42220020800000000000000000)):=⟨k 9 6 9 0x8b54f05c93995a317e4f96a52ac9139af16bda6f9dcee76cedae6f9ee2f382066194a75689ce88270423⟩
def b21:PLift (Impossible (0x8002100008002000000000000000000,0x20a28a42220020800000000000000000)):=⟨k 9 7 9 0x44684463efbb2512248274c321f314ad38224d0451be06495268a3a5e660266ab1af474ba5f5a2fc85b5435f0e76c952f8d19e646a534623e3a1f2d1c182a0dc560b88cc70362c8b⟩
def b22:PLift (Impossible (0x8002900008200000000000000000000,0x228242220002000000000000000000)):=⟨k 9 6 9 0x3d43385d5a5810eb16012d0f1903401e88cc1dc6c5dab033d125cc00246804d52f58241bad097c958c354b5e402b4487382c6b⟩
def b23:PLift (Impossible (0x8002110008a00000000000000000000,0x228a42220002000000000000000000)):=⟨k 9 5 7 0x57aa7279e1d0e97af12cf2544a34c6bd09933cfba270b14c16e3⟩
def b24:PLift (Impossible (0x8002110008200000000000000000000,0x228a42220802000000000000000000)):=⟨k 9 7 13 0x92012bca589a3657075ca469b4d15d6465ab004a35b81a6ea75bae8d86ea643474e850f5c58893231a270b0225fa50e361fe51021538532d2b2e6294a01f461220732c6829039538dd795af710302723⟩
def b25:PLift (Impossible (0x8002100008280000000000000000000,0x228a52220002000000000000000000)):=⟨k 9 5 7 0x44682424af3c4ad31324d78a5f2a57324486b8321ad4bf5846b61973⟩
def b26:PLift (Impossible (0x8002100008201000000000000000000,0x228a52220082000000000000000000)):=⟨k 9 5 10 0x4650a16a52680b3566131c0d089f9ee7afc29ad26334eb3cdb723c6d705cee8f374459f3⟩
def b27:PLift (Impossible (0x800210000c200000000000000000000,0x228a52220083000000000000000000)):=⟨k 9 5 9 0x654e1acb3875844121330bd4b31c265184cd32a08b2ac1314aa82c06dd3309803⟩
def b28:PLift (Impossible (0x108002100008200000000000000000000,0x228a52224083000000000000000000)):=⟨k 9 6 10 0x1d68f1973c4f75a18002c32fc35a9c3e783c48f208a730b90130175a8d66f2718434da45a17089ed4440603706c3⟩
def b29:PLift (Impossible (0x8008002100008200000000000000000000,0x100228a52224083000000000000000000)):=⟨k 9 7 13 0x2162f02baf0b007205ad329b8019b8e6fc925c04791e5a20186951cc92880d3261c714c958f55bad1c0517f5260d1c3570b0a951cc320229d5456190cc509605e73449ad1a5d64935ae0f990dd2881391ef3⟩
def b30:PLift (Impossible (0x8002100008200000000000000000000,0x8100228a52224083000000000000000000)):=⟨k 9 5 7 0x65844fa005e3473ad06ddf2922d46e98a120050c3⟩
def b31:PLift (Impossible (0x208002120008000000200000000000000,0x228242220202000000000000000000)):=⟨k 9 5 8 0xb4fe799a244d3b258b85fadd9c2ddfaf719962cc6fd721b7563fe8cb⟩
def b32:PLift (Impossible (0x2000000000008002120008000000200000000000000,0x200228242220202000000000000000000)):=⟨k 9 6 10 0x8b2b4f80c1144b2293c501ab0adcfab255388d61b5345c70c102f9623d19a528643dcb325e35235708cd13e24725c7888e064a54d8b⟩
def b33:PLift (Impossible (0x200000008002120008000000200000000000000,0x2000000000200228242220202000000000000000000)):=⟨k 9 7 11 0x45aa72a3064d9345aa7c1e5ce53275e20caa150479961a6547a3f5a06729a0306637698088a30ac869114fca2361f5e64a9446bf190da29d65701f3259483a31c60b0283978d8b⟩
def b34:PLift (Impossible (0x8002120008000000200000000000000,0x2000200000200228242220202000000000000000000)):=⟨k 9 6 12 0xcb7cbe37b20302bf2639da479fe6019cc6c568988054fcbfcb0e1519cad065911818cdd607334cc0f3ecba5aa7c9a44a1251598811cc2b⟩
def b35:PLift (Impossible (0x8002100088000000200000000000000,0x228262220202000000000000000000)):=⟨k 9 6 10 0xc555b5de28846df61ddd8156aaa270a7678cc86b92a0ef6be9d01ce478a434add3a30e3404e87a518640096802cd48264699edd188d73a2dbb260f4cd564b3ad4b⟩
def b36:PLift (Impossible (0x8002100008000800200000000000000,0x2282622a0202000000000000000000)):=⟨k 9 6 11 0x5240912fcf921de0f544116a96235551865122780fac96c050a4f42d09389afc89a55e969909a0c520a60a61ca4bcc9114b990d3b307a3088e30240f56079e8b51924a5d0d8b⟩
def b37:PLift (Impossible (0x8002100008000002200000000000000,0x2282622a0202800000000000000000)):=⟨k 9 5 7 0x2a89006af33da343a52dd5d7464a243ac68b59ed13ba877321f313cf69d355012643⟩
def b38:PLift (Impossible (0x200008002100008000000200000000000000,0x2282622a0202802000000000000000)):=⟨k 9 5 11 0x112c79d10d11da569723bb7487763de82843735cc9352c16852274eccc895a2d53d6bcb⟩
def b39:PLift (Impossible (0x8002100008000000200000000000000,0x2000002282622a0202802000000000000000)):=⟨k 9 7 11 0x28d63c28330cf960b7cf4aa66aac729a345ac39da80d76664c576f693a0e757bbcaa892af6c3b9aa5f53ec904a5a5293dd6bd1134699020904d5a52a661348290738182debca8d6bd624fb2b7da4294ba1c93⟩
def b40:PLift (Impossible (0x208002900008000000000000000000000,0x228242220202000200000000000000)):=⟨k 9 5 8 0xf913c80c89c2bc86e6ab24e4880a72189907ca51f701a340ccd21411b034851c81ce0b⟩
def b41:PLift (Impossible (0x208002110008000000000000000000000,0x228a42220202000200000000000000)):=⟨k 9 6 9 0x22dccc56e7e64c7f4aa675054c331971a30a62957f03cbad2bc406aa8f32e392470397568b2982c2627a322e1394c177c942e346c3⟩
def b42:PLift (Impossible (0x308002100008000000000000000000000,0x228a52220202000200000000000000)):=⟨k 9 5 13 0x2920cecc551dc925a4249a218a64b488beca84ad102bacd3a9519a4c714c3⟩
def b43:PLift (Impossible (0x20800210000c000000000000000000000,0x100228a52220202000200000000000000)):=⟨k 9 5 9 0x12945bae47652b34cb7425630dbbea48989b4df10b226b24d5705a0d74c1719b64d643⟩
def b44:PLift (Impossible (0x208002100008000000000000000000000,0x100228a52224202000200000000000000)):=⟨k 9 7 11 0x471847224a01a0ce96eb85c8c2861f267334438512a775d93e4e2e9c2127d53443224c8244e34e5a0d106344a9dd7a99a25b779f37c8330e6a54e7544d2b6db9b48737890c6e5096ab3bad87c3⟩
def b45:PLift (Impossible (0x2000008002900008000000002000000000000,0x200228242220202000200000000000000)):=⟨k 9 5 6 0x13922200360b850466906e149e4172368ec78ad023109723⟩
def b46:PLift (Impossible (0x22000008002100008000000002000000000000,0x200228a42220202000200000000000000)):=⟨k 9 5 7 0x73194db849ac8645cb82ebdae133da440470b4fa6ad20723⟩
def b47:PLift (Impossible (0x2800008002100008000000002000000000000,0x20000200228a42220202000200000000000000)):=⟨k 9 4 6 0x66f1fe81337857ab3df2927751292d8b⟩
def b48:PLift (Impossible (0x802000008002100008000000002000000000000,0x20800200228a42220202000200000000000000)):=⟨k 9 5 7 0x1a9a90b266bc314be639fd6eb424b1408e2072794c822d8b⟩
def b49:PLift (Impossible (0x2000008002100008000000002000000000000,0x820800200228a42220202000200000000000000)):=⟨k 9 7 9 0x23c18bb6ab3eb46c9c0d7eb2196de137825387505da92f0fe8b6c94062e46a37c86b24cd6e7614c96c999e19ae1c9325be606c5a8dfae09a964b14722a31e19ea91c32cd569417fac8b⟩
def b50:PLift (Impossible (0x200000008002900008000000002000000000000,0x2000200228242220202000200000000000000)):=⟨k 9 4 6 0x1ab1e35099c892805364850918a4623⟩
def b51:PLift (Impossible (0x200000008002110008000000002000000000000,0x2000200228a42220202000200000000000000)):=⟨k 9 6 9 0x1f3014f94a53a841a44f059165ca5aa7964c6d34678e56bfc0534cc96435c09d41120723⟩
def b52:PLift (Impossible (0x200000008002100008000000002000000000000,0x2000200228a52220202000200000000000000)):=⟨k 9 6 9 0x8b54e5442a490067254bb264950846a2345212149f972b46f352e3e54b2211a170d9327120266b13a3e40c2242feb19a6a0ccd7cb65ae5c36c528701331caa8a05352d282b⟩
def b53:PLift (Impossible (0x8002900008000000002000000000000,0x202000200228242220202000200000000000000)):=⟨k 9 4 8 0x65a4c01d42482901902902b498040a623⟩
def b54:PLift (Impossible (0x8002110008000000002000000000000,0x202000200228a42220202000200000000000000)):=⟨k 9 6 11 0x8aa78ab4d4e28eac0384601d775ba925c4536dbd4a300ebfc0621417191191719004c105cd96c540a55a70c5146131db248c0a4006685ead4047015c4723⟩
def b55:PLift (Impossible (0x108002100008000000002000000000000,0x202000200228a52220202000200000000000000)):=⟨k 9 6 10 0x3a608480099ea24a003569bf0f98315a834184351fa44f700493970d4486b7293590e724588d1540910b⟩
def b56:PLift (Impossible (0x8002100008000000002000000000000,0x202000300228a52220202000200000000000000)):=⟨k 9 6 10 0x3207d2d80a3427c837052023452085d930488906ab5c127cd08d4479cfcbc515a35e1704910de740cc7320d48b01a5cd69ea54e4c3e6092242cd4b8f952c8847c3⟩
def b57:PLift (Impossible (0x2000008002100008020000000000200000000,0x200228242220202000202000000000000)):=⟨k 9 5 7 0xcd81b05378164911358bc99e08e0ba1c644e75859274b⟩
def b58:PLift (Impossible (0x2000008002100008000000000000200000000,0x200228242220222000202000000000000)):=⟨k 9 7 11 0x4af7956e4412916f42b52a8704c96af6195668a235eb9ae1334b35596af4dde6b4aea6ca6f8dc9ad4b3c95116c4c6681f412f526ef4ac774c51caa94b2e6394a61f3c02c553e86b5d2d022e0b⟩
def b59:PLift (Impossible (0x2000008002100008020000000020000000000,0x200228242220202000202000200000000)):=⟨k 9 5 8 0x106af3d3237575d23e6bc21ae24784e3321d98cd7a3aa38cd9e6e93a91b13⟩
def b60:PLift (Impossible (0x2000008002100008000200000020000000000,0x200228242220222000202000200000000)):=⟨k 9 6 9 0x86cd6a83319b3dc66e9604434b6cd72361a337810d28981e862c868d6a5d2f2cdf234af560e240455121a82ca88b⟩
def b61:PLift (Impossible (0x2000008002100008000000000020000000000,0x200228242220222200202000200000000)):=⟨k 9 6 12 0x73d78cd1ae03786f5910e457eec5a4d157e340bc75e2912e26957e99ae466b0b540d1c101ca95cf12c48a5ba8d39f9494c57aa4556cb6180e5e5093c6ab279ae0b⟩
def b62:PLift (Impossible (0x2000008002100008020000000000000000000,0x200228242220202000202020200000000)):=⟨k 9 6 10 0x16aabd2d05e82739566b96eebc3e4d63961745a03c46ad50dc1a605ee123b019c17035782713e680923⟩
def b63:PLift (Impossible (0x2000008002100008000200000000000000000,0x200228242220222000202020200000000)):=⟨k 9 5 10 0xe466a56ddcb84ba425353c4780969293f481384b04a526e7235581b2355fa82c8b⟩
def b64:PLift (Impossible (0x2000008002100008000002000000000000000,0x200228242220222200202020200000000)):=⟨k 9 6 8 0xcd14af314437352c570f025eec3b4a900839f0e385d1aa5a537391f251bd5292d63981e08b⟩
def b65:PLift (Impossible (0x2000008002100008000000000000000000000,0x200228242220222202202020200000000)):=⟨k 9 6 11 0x391c9e46935bd7697a824d2aad623f5c215f8a54a2b74a9e058a4ab3563911f89a919e7c49c8b⟩
def b66:PLift (Impossible (0x20000000008002100008020000000020000000000,0x2000200228242220202000202000000000000)):=⟨k 9 5 9 0xd4183354be8be6436160b7e6334eb19af504359ac1216034cf05b7bb44893099f3⟩
def b67:PLift (Impossible (0x20000000008002100008000200000020000000000,0x2000200228242220222000202000000000000)):=⟨k 9 6 10 0x32b1e355c21ac78d1d6b324cd0d384f9314696992890d03382df2a79172646a326431493c1b94d567091e6c3⟩
def b68:PLift (Impossible (0x20000000008002100008000002000020000000000,0x2000200228242220222200202000000000000)):=⟨k 9 6 12 0x22743b42bc92b18b1ac2eaa479714a12b58ad5ac3d8ad5af26b4f72896a22ef6ab16b3e6cb48fd591ad29033d569be08b42eb69aab3c62819b2dca6c3⟩
def b69:PLift (Impossible (0x20000000008002100008000000000020000000000,0x2000200228242220222202202000000000000)):=⟨k 9 5 10 0x2150a586aa4e787c89ac108ab359af72a48403586f5c2933⟩
def b70:PLift (Impossible (0x8002100009000000000020000000000,0x20002000200228242220202000202000000000000)):=⟨k 9 5 9 0xca6da1830ca104b930ebd485e0c51a6d61f25848539318b42⟩
def b71:PLift (Impossible (0x8000008002100008000000000020000000000,0x20002000200228242221202000202000000000000)):=⟨k 9 4 7 0x2356bcbda4ab09ea419b042⟩
def b72:PLift (Impossible (0x8002100008000040000020000000000,0x2000a000200228242221202000202000000000000)):=⟨k 9 5 8 0x5a50869730a8505d36e323921d5bd28c72578def9922a31644e32b92189304933⟩
def b73:PLift (Impossible (0x8002100008000000000020000000000,0x2000a000200228242221202040202000000000000)):=⟨k 9 7 12 0x74b51564363348e358e66999825c6b95a1277b416c819c264ec342e263365375d0121a6832729ca2907dd66b358907b7a99a1cc1f43e2784e53cb00a364b952559b09a0c53b042faed4e9890b2988d063abf02b3a6242a1d13⟩
def b74:PLift (Impossible (0x8002100008000002000000000000000,0x2000200228242220202000202020000000000)):=⟨k 9 6 12 0x6e4822d52c8856d33dccad2c88fc5d6aa74a0688644f4f33e2ef20440cf72a9259a328a6e59575f28d72446435522cc78be043714997c1168b44e43a1ee4892acb⟩
def b75:PLift (Impossible (0x8002100008000000000000000000000,0x2000200228242220202002202020000000000)):=⟨k 9 6 10 0x166b015a2378f4ade17a9b731ca53779aed679336c80cd8bb711333589971b823bac927911a2dd68ac46e4d643⟩
def b76:PLift (Impossible (0x8002900100200000000000000000000,0x228242208000000000000000000000)):=⟨k 9 6 9 0x2ae1dd50992daa0c95e15aae0df9faa13075016aaab8330b9b56065d0d8bd53201d52d4da9c20dd756a88b529896740ab54e17899387ac6b⟩
def b77:PLift (Impossible (0x8002901000202000000000000000000,0x228242308000000000000000000000)):=⟨k 9 4 5 0x3103ca8c3d51322c783⟩
def b78:PLift (Impossible (0x8002901000300000000000000000000,0x228242308002000000000000000000)):=⟨k 9 5 6 0x968eaa9c7055aad064c0cb254c1d8c97ab⟩
def b79:PLift (Impossible (0x8002901000200000000000000000000,0x228242308102000000000000000000)):=⟨k 9 7 11 0x1aa25ebd5022afd4f235d832e958070976815ce69365cd72aa55a2538379ed6a7a30ba1a61a9d596414c390d92ccb26c1a2d3b1c96aafdd5387801ad52f4895a6a9967634af1c7064dc1918295993⟩
def b80:PLift (Impossible (0x8002900020200000000000000000000,0x228243308000000000000000000000)):=⟨k 9 7 10 0x437c6aa13c70a0643539eae2c0df26009cba53bf076306db82744ce1027a3c4af7a25b6e3422b532f0ba5b18d7aa048903f09ab0da0cfa4ac14c396032cc53901e08d67414e3⟩
def b81:PLift (Impossible (0x8002900040280000000000000000000,0x228243328000000000000000000000)):=⟨k 9 6 11 0x75457582f46eb4d9536dbb82ad8904649cd52d4c94c6354e5b98d753a700c656072e86815030d5e24de36a5168230cd85e619c282e4b418a710266c4532dc173⟩
def b82:PLift (Impossible (0x8002900040200010000000000000000,0x228243328080000000000000000000)):=⟨k 9 6 8 0xc964d84ac942b050f0cc5254188c95a8ab2665929a3492d148f1a60d4b75a35da874ea5cccb⟩
def b83:PLift (Impossible (0x8002900040200400000000000000000,0x228243328080010000000000000000)):=⟨k 9 5 7 0x34b91664a7863c51325e550d936dc6805b8⟩
def b84:PLift (Impossible (0x8002900040200000000000000000000,0x228243328080410000000000000000)):=⟨k 9 6 10 0x3192aa35a21a868e18b04da9974355d2011a588c6e2d456996a5432acf681f4152637109a0671a6033db415235d3840c6a971813⟩
def b85:PLift (Impossible (0x8002900010200000000000000000000,0x228243368000000000000000000000)):=⟨k 9 6 13 0x6a60d487542610615fad6bc03d417508e10643946361f291328eb34c83197d8fd74583a7226673405039ae5a2680031d8d0c5b8⟩
def b86:PLift (Impossible (0x8002900000200000000000000000000,0x228243378000000000000000000000)):=⟨k 9 6 13 0x538705c18f122b571e21484f338ae06f3780b76a8a116960220b00cac043d62b6375357163156a71d5f65aa28ab22cd5090d0e558f10f5d0da1d580f19b3⟩
def b87:PLift (Impossible (0x8002100120280000000000000000000,0x228a42208000000000000000000000)):=⟨k 9 4 5 0xe340e9c14b8d52e06b⟩
def b88:PLift (Impossible (0x8002100100280020000000000000000,0x228a42228000000000000000000000)):=⟨k 9 6 9 0x11b4d6e1d9bb979649ce124c72139e0e99ed1ee542afa50f6d57e019d247b8a7c194732a01b424859eab9f24cc5e6c3⟩
def b89:PLift (Impossible (0x8002100100280800000000000000000,0x228a42228000020000000000000000)):=⟨k 9 3 5 0x52a53f95cf55f8⟩
def b90:PLift (Impossible (0x8002100100280000000000000000000,0x228a42228000820000000000000000)):=⟨k 9 6 9 0x62652345a6a3458546b652359d341a3dc59ca55a9724db2a71a71a04a21a296d9a09c9480cf6b531a61af341a9dcc41193044ae6495b2d41a9cd2a08a5973⟩
def b91:PLift (Impossible (0x8002110100200800000000000000000,0x228a42208080000000000000000000)):=⟨k 9 5 10 0x1950216f71bc889546ccf74857c273cb3158346723415abe0d42a60ae96551c56e2ab⟩
def b92:PLift (Impossible (0x8002100100200820000000000000000,0x228a52208080000000000000000000)):=⟨k 9 5 8 0xcb57cdea19ee356180a94e7980f3294aac2dd4ab⟩
def b93:PLift (Impossible (0x8002100100200800000000000000000,0x228a52208080020000000000000000)):=⟨k 9 7 12 0x2d51ba94a70157463ae80a23aab50a9a33c146d0b91a5479d1ba40984ea55857abc5f051b2aacb3756aabe798171cd51910c2d9740a5c740abacd16fccf30e9dab58556cd944b088b148938d974ff50ce2a2d5538e1a8099f3⟩
def b94:PLift (Impossible (0x8002100100200028000000000000000,0x228a42208080800000000000000000)):=⟨k 9 5 8 0x32d405dd6b5ed49adc6ee7a9f4e86a51aa79a4d6bf121cb309bbcc06ea8e776afab⟩
def b95:PLift (Impossible (0x8002100100200008000000000000000,0x228a42208080820000000000000000)):=⟨k 9 7 12 0x14a8b68eac61a102e7724e08630fcb4cdde45b58e03ae9573bfe1f056a170e0310a8dc30d8b5dbb4c7c240b01a4462023e62b50b868ec3faea69a62894a58e4b9ce5c095d70c9f2c6aba61ed32e17501000910c2b⟩
def b96:PLift (Impossible (0x8802100100200000000000000000000,0x228a42208080808000000000000000)):=⟨k 9 6 10 0xf2495145e9f87d0242b550a85e385233962270f25f415431515a2c68e248899566b5c9ab833068049ac5409570729f21ac8b⟩
def b97:PLift (Impossible (0x8002100100a00000000000000000000,0xa28a42208080808000000000000000)):=⟨k 9 6 10 0x4a4b8978a5cfe28833c315660d6162bd4e1065b78afba64c7f94adab3e62ac47e0d057429dab0cb17115f4435af3⟩
def b98:PLift (Impossible (0x8002100180200000000000000000000,0xa28a42208880808000000000000000)):=⟨k 9 5 8 0x306f91d255873350eacc558e8495c290d6620cd690cf9c2a094ed6402b⟩
def b99:PLift (Impossible (0x8002100100200000000000000000000,0xa28a42288880808000000000000000)):=⟨k 9 7 11 0x94bc299649745c69be1062aa088433e7a9daccd061ead1561ad236a0f19925aa14b945b289333dca37aa20e33e62be5c48360894e66cb1088854fc104ac53e09690f1548ca16cc5234f32e30acab⟩
def b100:PLift (Impossible (0x8012100000240000000000000000000,0x228a42308000000000000000000000)):=⟨k 9 5 11 0x5585f2f611266d9f29934cbde14c5158d78a098bc6b027699074c04b46c0d110eb6b⟩
def b101:PLift (Impossible (0x8012100000200800000000000000000,0x228a42308040000000000000000000)):=⟨k 9 6 9 0x11b5af8044abb97201ed60b2f0d182459b3f5366825b03435604d1d6402ccb3390d1ec5b56434d86417a2a8e2d56b16fcd1514d9f0c4b⟩
def b102:PLift (Impossible (0x8012100000200010000000000000000,0x228a42308040800000000000000000)):=⟨k 9 6 9 0x8553e88c91588e88b13f149baabd7ea65ed70b0750d5c030d322212e6b1ced20d43ca4b9ed5b3a261a65b29d151f7325222c6b⟩
def b103:PLift (Impossible (0x8012100000200000000000000000000,0x228a42308040810000000000000000)):=⟨k 9 7 11 0x4a9708301bd1d004f1492c365e074439ad5225a2786d61364883556bd78a7432d065c54bd6d78a27dae81ad4b0a62a6dca681304e94f6025e29d7449d296426bf5e161ef749d197b58b3⟩
def b104:PLift (Impossible (0xc002110400200000000000000000000,0x238a42308000000000000000000000)):=⟨k 9 5 11 0x1e781373236350ea5220cb6b11a645ccf204458207c540e123⟩
def b105:PLift (Impossible (0xc002110000200000000000000000000,0x238a42708000000000000000000000)):=⟨k 9 7 11 0x256462f0eab045ce512d5ce4d9964ce0414b1e21401ed68be0e86940b3b94a136aa669c9b51a2b81b56a0972bc58c16bc0604c1aa0263c606734c5880bce5528342e00c13a49402ac6b⟩
def b106:PLift (Impossible (0xc002100000280000000000000000000,0x238a52308000000000000000000000)):=⟨k 9 6 11 0xa681735aa4697a6069a032a4190d7a49605e663526e0ca8b98d78992f195eec349ac77ce118c4599d341e254b9af72336ebef30da3ce7337fad87262cca9d681c09d4bcf6b⟩
def b107:PLift (Impossible (0x10c002100000200000000000000000000,0x238a52308080000000000000000000)):=⟨k 9 6 13 0x35b63a80f1cd8e1d262b443995b83513c0c4fec850eb8281296392191228495cd66b670ee0e0025a70941c264e85c2447b5faf5166c754d5c19b3⟩
def b108:PLift (Impossible (0xc002100000201000000000000000000,0x100238a52308080000000000000000000)):=⟨k 9 6 10 0x537af016014d9828130ea1ad214b84459f3a526c946a5248b4ae949982a9735c349fa5eae920952119d3d35da4de42902872840f2f2bcc9803ce941aa1744c4b⟩
def b109:PLift (Impossible (0x100000000c002100000200000000000000000000,0x100238a52308081000000000000000000)):=⟨k 9 6 10 0xf5b0196a78c4f56534060f8ea019cc12076a4339afb3399bd87393acd9d2e20796546c3642170cc4b⟩
def b110:PLift (Impossible (0x2000000c002100000200020000000000000000,0x1000000100238a52308081000000000000000000)):=⟨k 9 6 8 0xa6bd0f38331a558de534132f6bc70ec0938e5715f4f1a154e6b2cc52b78059a1e00a1b3⟩
def b111:PLift (Impossible (0x2000000c002100000200000000000000000000,0x1000000100238a52308081020000000000000000)):=⟨k 9 6 13 0x86d33f7acd4bd5c2e1e9c28732b2c89fec0db8304bd31ac9220099287760236b0c87710c26b853666a236f54b0d26635ba814542f4fb395896f9a155e6b2ce053cd9e73⟩
def b112:PLift (Impossible (0xc002100000200000000000000000000,0x1020000100238a52308081000000000000000000)):=⟨k 9 6 9 0xa69901ec7aead8f6b6502660d2259803057a0150f1cd6cb67006cdf2f9eaf1cf14e2870f4c12679f2442af352ca6ca2099813⟩
def b113:PLift (Impossible (0x1008002500000200000000000000000000,0x4238a42308000000000000000000000)):=⟨k 9 7 12 0xa897020916d21d8dec9f3fc9976956723121df723cd5854f5ba6ab856c35c82bd086bd064006b644b91f96ab4b6a736a171d323a4f970a5fac8695dada7c82809a3f7f00a12eeb09bf495aac7fd71202ac66f0c8b⟩
def b114:PLift (Impossible (0x5008002100400200000000000000000000,0x4238e42308000000000000000000000)):=⟨k 9 6 9 0x9a550c3cb11a87a861f5c24e901c8fb4af0042898578b6058018b049b0aa690a470c269d08b8b⟩
def b115:PLift (Impossible (0x5008002100000200000000000000000000,0x4238e42708000000000000000000000)):=⟨k 9 7 11 0x2c97da15b04201b240ea04984d4399e88d303cd76bc484d35ebc25ca50511371bb5e9b1108ac635b8d0044367a903ede0801ad8bc1a6a5c8e6a352979dd04d1e60eb1a9c40360b37581791ad39a281e14d9d646b21813⟩
def b116:PLift (Impossible (0x1009002100000200000000000000000000,0x4004238e42308000000000000000000000)):=⟨k 9 6 10 0x7acd093d62b4709101d81ad8846ed4d06d4ab3893c1bed46055df698bf68acdf6e702be849fac57062a6d9ade60009a5452da744f884b⟩
def b117:PLift (Impossible (0x10001008002100000200000000000000000000,0x4005238e42308000000000000000000000)):=⟨k 9 6 9 0x42a5453906f01a79aa2706bc180dfca730f1af547935f91ac06c4a3050e30f3c3685673547d60a75c37da8c62c4b⟩
def b118:PLift (Impossible (0x1008002100000240000000000000000000,0x10004005238e42308000000000000000000000)):=⟨k 9 6 10 0x49846fda22708df85926c68de46b01b106dfa4a0ee852916025ab0ae1b0fb0c4b849699813⟩
def b119:PLift (Impossible (0x1008002100000200800000000000000000,0x10004005238e42308040000000000000000000)):=⟨k 9 7 14 0x844bda401b3b4d77e8864a4c5625c30048099cd8ab5b3897c18e69bf24c90a429edaed139570ab542c39b4cd383450e214562580d025a870ab809703f5120e51825a8e99da401b7849d3123036a560d407182109761b⟩
def b120:PLift (Impossible (0x1008002100000200000000000000000000,0x10004005238e42308040800000000000000000)):=⟨k 9 6 11 0x8809ada62f562367a9f3d8251a54b12e1802404d16ab03924e474b141f0576dd2c464e882ac427a88ac46a90d6644f1228c56a909f1588d520a12f83248104a074cf0b⟩
def b121:PLift (Impossible (0x8000008002100000220000000000000000000,0x1004238a42308000000000000000000000)):=⟨k 9 6 14 0x1799fd0aacc56cd30424add2e97495f63088bd1c2448315bc311bc5e6516a3319a57967ce17cb890196b36e8aba0d8a406375023e0805067e5933d4e1e292a494b⟩
def b122:PLift (Impossible (0x8000008802100000600000000000000000000,0x1004238a42308020000000000000000000)):=⟨k 9 3 4 0x46895d20⟩
def b123:PLift (Impossible (0x8000008002100000600000000000000000000,0x1004a38a42308020000000000000000000)):=⟨k 9 7 12 0xe4a8d11872b7790646f123dec4bdd86b9058eef7b0d66d6e426095973657bca8b86424cc854ad0b6b5c84da5966335ab2670bd432d56bde645ce12c7062a49874e39b24e8c19999109076351559d252b649843e64af066099c464ceeb⟩
def b124:PLift (Impossible (0x8000008002100000200000000000000000000,0x1004238a42308420000000000000000000)):=⟨k 9 7 14 0x2adebe8ad26c3381502ad5691789d7f26135af755ac24833506034d85cc32e0db9e684d6459f3d4ed30d22e166b61a85a57b912f340b60dbb851b5bd789648979a41e2a8dad16eb2674ac9518049829b38606012d4b⟩
def b125:PLift (Impossible (0x2000000008002100080600000000000000000000,0x8001004238a42308000000000000000000000)):=⟨k 9 5 8 0xc572bdd86899f033212bdd870badd61518ce9a0e1498941443⟩
def b126:PLift (Impossible (0x2000000008002100000600000000000000000000,0x8001004238a42388000000000000000000000)):=⟨k 9 7 13 0x9512e352a25c09277aa5439338266b34e548bb304b812546bb1c2a1c6f8543893354212ccb54b315283b025e94b6ab77a7446609d4096041a2192d12e35e3b488452e6435598838509817263619b3⟩
def b127:PLift (Impossible (0x8002100000600000000000000000000,0x2008001004238a42308000000000000000000000)):=⟨k 9 6 12 0x39a07a204e446e747a15109d28d1139cbd04b8d7839be4a49405e0dd46a889285c29032649e17598ef28441552f02cc695109de60be0e2b⟩
def b128:PLift (Impossible (0x8002100000200000000000000000000,0x8001004238a42308400000000000000000000)):=⟨k 9 6 11 0x14d29ae0ab949330b756a06da5c1b52c6a9a189325a6155c457400982e36b05435317850e6bb58a06032339b8028c6e116866ce96c8ea0543cbd1881380ac6b⟩
def b129:PLift (Impossible (0x8002101180000000000000000000000,0x228242208200000000000000000000)):=⟨k 9 6 11 0x26567b00eb26a2ce1507abb5b290ec6b921438a5cd0958ee94640198ef28703f8a516e3c7ac1680021a1335c4e252b8e3d7234c9abab20a3⟩
def b130:PLift (Impossible (0x8002101080020000000000000000000,0x228242308200000000000000000000)):=⟨k 9 6 11 0x565c689d062c955088b305448c92a1e9a35912c0b45ebed0886331b14c7f24aa1e572bc42c2481eab459d03ac323525d652bc5999922994df3e12f4c3c64ad60958f3⟩
def b131:PLift (Impossible (0x8002101080000000000000000000000,0x228242308220000000000000000000)):=⟨k 9 7 11 0x46a16de4a84bc98d072b47f39a983ad56eded4f0749ce5413adaf86c3586b57c1ef25f1a224758b3caf1275d86254b850e4d7327a693f58b391e24c884cc09b873645503195d283838a0db1484cc698e39de58e3cd0603⟩
def b132:PLift (Impossible (0x8002901020000000000000000000000,0x228242288200000000000000000000)):=⟨k 9 6 11 0x3a8d19e28d3d4e0ef348d70354f5104592e94cf1a1d744d96ac1139d0d68b47e8f070957648732b6498d0acc68a643445a2f060b67fac4b⟩
def b133:PLift (Impossible (0x8002101120000000000000000000000,0x228a42288200000000000000000000)):=⟨k 9 5 10 0x7a5a859c3c19027c586cf56a305ef21e109ae7a81285ec6e334d8200b8c6b⟩
def b134:PLift (Impossible (0x88002101020008000000000000000000,0x228a42388200000000000000000000)):=⟨k 9 6 13 0x392ec2513fcb56f8fd03299e913fcb919e54f604b4104e154217fe18ac8e0996dca81c913cc7824b8b0da27c9053⟩
def b135:PLift (Impossible (0x88002101020000000000000000000000,0x228a42388208000000000000000000)):=⟨k 9 6 15 0x68da27d70467105795642bcae9dad73c5e02ccafa485051b214855cd6919abc145ae842cdebe4f0424679051174a842c598aad39182a97fae0b47acda0a05c5780accb⟩
def b136:PLift (Impossible (0x8002101020000000000000000000000,0x80228a42388200000000000000000000)):=⟨k 9 6 10 0x8a348b63a4ab74a4540a183832dd601850f5d64cfa51bd4587ac863ce924a6c2261b64bc543d3d553d8c19e44e4a642791a731459dada99720876a090ce8ab12f2b⟩
def b137:PLift (Impossible (0x8002101000080020000000000000000,0x2282422a8200000000000000000000)):=⟨k 9 7 11 0x54d121786603e30fab15988e7593a181e66b67fcb8ff26324f82ad76f816795bcdaee642c21e2b558c659e280c97c6b5836c04a51f9fe5c60b5c6946fea8101676be324e77304186247874dd56b32f4b⟩
def b138:PLift (Impossible (0x8002101000082000000000000000000,0x2282422a8200020000000000000000)):=⟨k 9 6 10 0xa8b3f294fc12649a79d369a2c32c49d32e60b50697be9fb901b0f1367f1a7ee6ce0391e2a9c1c05aff6e2a81afe68bf0eb723583335a347cf6699127898b18643⟩
def b139:PLift (Impossible (0x8002101100080000200000000000000,0x2282422a8202020000000000000000)):=⟨k 9 6 11 0x15321caac5185054d6992d3167512cc170843203d4173d5b065872a3092d46a92ce01a9876666a97865c284230d0b⟩
def b140:PLift (Impossible (0x8002101000080000200000000000000,0x2282423a8202020000000000000000)):=⟨k 9 6 9 0x6a40f315e948959a0785ac959822cbd1f64a9b95ae05a8d61c2c8c3a119982b3711aae1dc9b34c684a0759a971821603⟩
def b141:PLift (Impossible (0x8002101000080000000000000000000,0x2282422a8202020200000000000000)):=⟨k 9 6 13 0x5ac91e780a4bd4968469d16839d73fcf02ab25a9272932f1643c4bce94be042d7c58ed11b25c78716b82ed506aa5d9c93152ef055dd964bc330e68361b9971643⟩
def b142:PLift (Impossible (0x8002901000020000000000000000000,0x2282422a8280000000000000000000)):=⟨k 9 6 11 0x635cbe1d15970e75bf00894c0158f475912325e5076153873ac07ebe354e2e1d686559646b9951ec8c56601871896f3468e2c6006b⟩
def b143:PLift (Impossible (0x8002101000020000000000000000000,0x228a422a8280000000000000000000)):=⟨k 9 6 10 0x2b2ea8341a821995e5b780548f54d4280623aca01bfc1274b32de6d84ca64a987079a2d9789e2acd8ed688321620c076b4c8587c7e627861ec7a592d7ee23c6abc3d507c475933⟩
def b144:PLift (Impossible (0x8002121000000000000000000000000,0x2282422a82a0000000000000000000)):=⟨k 9 7 11 0x24d9e493e60ac34ec9b380cb203c6744cf33eb0cf14599562a3782e7d2fc1976bc2d4ef42052a654710760060b8d2d3680f1c8f1d58e6086d42714607981dd255c054544b3add4c00fc65623⟩
def b145:PLift (Impossible (0x8002101000000000000000000000000,0x2282622a82a0000000000000000000)):=⟨k 9 7 11 0x75a879566f874258c0f89e055ece81868c17d587e31571e0eb54f9e4a74d80d70aa57983c94c4b3b0b7d90d69916f44b78244f29165e8c15bfc779e225a60ef320ed66734c59b96145de55bb8d9e6b378a59a0c0623⟩
def b146:PLift (Impossible (0x80021000c0020000000000000000000,0x228243208200000000000000000000)):=⟨k 9 6 9 0x172152bc58cd2846c17b59eeecf88c86304c71f44abd615c40588d7a76e135492839a4d3e3d20cc943⟩
def b147:PLift (Impossible (0x80121000c0000000000000000000000,0x228243208220000000000000000000)):=⟨k 9 6 10 0x15a83416649ca04ac574cd66f1070c9e4c992d014f4c3bca567362a32f4830b22de9e2a1cc875d2915e988a5853⟩
def b148:PLift (Impossible (0xc0021000c0000000000000000000000,0x238243208220000000000000000000)):=⟨k 9 6 12 0x54810521263c24502725612682d832d4ac98282a1e4874ee9294bd6c6022f8773655e9980543853f2d66c9749af5f020deb⟩
def b149:PLift (Impossible (0x80021000c0400000000000000000000,0x4238243208220000000000000000000)):=⟨k 9 6 12 0x36d0ee1378054d315a64c56dd71779c3ef34302c5ba3218dc6f8028a3245309ae4a3c5608502e942688028a3265634bcbd331c733cc242981181e683⟩
def b150:PLift (Impossible (0x80021000c0000000000000000000000,0x4238243208620000000000000000000)):=⟨k 9 6 11 0x15b35d889930831c865078e1116b963a274e1f2d2a544f85ae4c6b9a1a73044b148b0b954c9d6446395f045432af2b⟩
def b151:PLift (Impossible (0xa0021000400a0000000000000000000,0x228243288200000000000000000000)):=⟨k 9 5 9 0x2332de4a8998d56a946219da997881d4313⟩
def b152:PLift (Impossible (0xa002100040080000000000000000000,0x228243288220000000000000000000)):=⟨k 9 7 12 0x2fe6a854cc051f23dc19c66c8b25401a81da6322c5269b2cb21b64b1e7b5864c2f32faa14e947331a6971aab91469740799d314faed03079d92567352b9958361530f8b95c039aca6c4acc6f9b27a6578d231ba46392d6b⟩
def b153:PLift (Impossible (0x8002500040080000000000000000000,0x2228243288200000000000000000000)):=⟨k 9 7 12 0x5a4206c13290e32ece49ee53997e936d8201c656b65cbe4b010c39838780f37c4966010ee9c2acad94e806a9b1e34b8c90c36853cacb41a4d5222cad5b1a580b28ce1e161baf14990e8b⟩
def b154:PLift (Impossible (0x48002100040080000000000000000000,0x2228643288200000000000000000000)):=⟨k 9 7 11 0x1695bdc8d214cb62baacd2e7c355ad432557b930d5ac19e17f93afe5b557b2c96deb5f65cb0a6595a7231caed5155ee5c0a969c60949a2028f9f282d060a43811e0be0a80cc56f9745e2d9272daecb⟩
def b155:PLift (Impossible (0x808002100040080000000000000000000,0x42228643288200000000000000000000)):=⟨k 9 6 11 0x94b77822ca57d0dcd582c39c4d627814baad65423f5aa7ae736c05330d5dad51e2ab4629f105a0cd2cc5aaac6a995e882e55a6af6bc50351529cf681f00b55e8e0a8b⟩
def b156:PLift (Impossible (0x8002100044080000000000000000000,0x842228643288200000000000000000000)):=⟨k 9 7 12 0x5ad62264988cf10a852d851693582841c23c30050a822696436daec23a65411e8b854417aee21881441a2058046d765b0d4593f6f31812d70972050881b6576829e0f560f9526620f2e36b92eab⟩
def b157:PLift (Impossible (0x8002100040080000000000000000000,0x84222864328c200000000000000000000)):=⟨k 9 6 11 0x1b23b415cbaa2218418ab92d72d97b583541da9cc1698cb2e5f5e576acfd202dc2d39d518690725a31b882e4b⟩
def b158:PLift (Impossible (0x8002100060008000000000000000000,0x228243288280000000000000000000)):=⟨k 9 6 12 0x7cccd42027162b2bce7f7a96a13e8ac02de26a4a5d616accf3949c722a20b4d7a50cb04a882ad85ac2b34ba64ac717ca14d2949e22bec0a48960b945e8ecb⟩
def b159:PLift (Impossible (0x8002100060000008000000000000000,0x228243288288000000000000000000)):=⟨k 9 6 11 0x1368d38150edd202b3f8d16639110b295e08e9a3878118b2e2c0669d3ec8a936d91d20b8807458ac1e0b70f6aceb14e9576b5224560565a911bc58f3a5e3d6b7190⟩
def b160:PLift (Impossible (0x8002100060800000000000000000000,0x228243288288008000000000000000)):=⟨k 9 5 6 0x56752bc9fdb678bab3c1a3c5aacd70ab4adb2b5ecb⟩
def b161:PLift (Impossible (0x8002100060000000000000000000000,0x228243288a88008000000000000000)):=⟨k 9 7 12 0x750a92d0abc4ae2f218cae341d173d4c0d1c45cfcaf219d169378bc320b26693618eb0dd078ae0b9905ada69d781c4992ae8c953aeebc5b3658168e542acf5aaad3c01db944a0ae2ce95cfd494870ccab⟩
def b162:PLift (Impossible (0x8002900040020000000000000000000,0x2282432a8280000000000000000000)):=⟨k 9 6 11 0x8d40640e61d96c68718193eca579598bcd93a51363eca5417433125e6684158d1865c207640ec6c1f8c90d38499ca82331a67c00311a1cf8b⟩
def b163:PLift (Impossible (0x8002100040820000000000000000000,0x228a432a8280000000000000000000)):=⟨k 9 6 9 0xc68fd9a240cb4771036cbb2ebf2c96ea8fe1de48b87040ed92f7455de6cfaa82d06af14926a95730789d17a3649856e8a7cf132f133ef2234562765f240ff92261c4af8b⟩
def b164:PLift (Impossible (0x8002100040020000000000000000000,0x228a432a8a80000000000000000000)):=⟨k 9 6 11 0x2cd43fd50f59410cd8855acd767a648ecf2f8051938ab3e9e20268332c328154c9b272f1e71623⟩
def b165:PLift (Impossible (0x8a002100040800000000000000000000,0x2282432a82a0000000000000000000)):=⟨k 9 6 9 0x4a4555282b7634db367c3cab5e643180ecfadb4089595780fb4abbd0c6a3451e07505eb715351b5bf067af0826636cf9623⟩
def b166:PLift (Impossible (0xa002100040800000000000000000000,0x802282432a82a0000000000000000000)):=⟨k 9 6 11 0x5ed0626d5a81ba7ad7e74faa5ae278ccf9aed0e15078c98e0f0064b87b8aaf1d2cb2c913cc6b5ab35dbe4136398f00e797155ad197d902a1873124b7ead1ec4d2eab92d93e63cd2b⟩
def b167:PLift (Impossible (0x8002900040800000000000000000000,0x22282432a82a0000000000000000000)):=⟨k 9 6 13 0xed3065e57b214dab060f114c0e20c3b289256568b4c76070141c970913bb74063a1a2444266905a2c120e1689dd9c0db68a4cbc17a3⟩
def b168:PLift (Impossible (0x8002100044800000000000000000000,0x2228a432a82a0000000000000000000)):=⟨k 9 6 11 0x99a3c149b6762799f4f8d76d8e152e8b84a0f4b256ca0826261689128f84b13d2dc55719118bb732313152aaa4489550e97c219b101aae023a2c1e01486086220ecb⟩
def b169:PLift (Impossible (0x20000008002100040800000000000000000000,0x2228a432ac2a0000000000000000000)):=⟨k 9 6 12 0xadb25c96841081cc076734c3302ea19198154bcff3c7aad23e6a41949a02eb51aa472aa819288e1d97a92ae8b0e0df6383c8cc1e85965483⟩
def b170:PLift (Impossible (0x8002100040801000000000000000000,0x20000002228a432ac2a0000000000000000000)):=⟨k 9 6 8 0xd9c6eba50e9c22372bc12b448aece9374cc743466b8345e2e4eccf39901d822193068fba775ca8eda2c525422313b31daa5479e4a90774c3903⟩
def b171:PLift (Impossible (0x8002100040800000000000000000000,0x20000002228a432ac2a1000000000000000000)):=⟨k 9 6 10 0xc5cb960fa23a6eaea03b2d5b115f32dccc39775b6da2d3f101d950eb6d9ee5550306818db0e5d50ed3a0eda180c33a59512a6db2a1b1683⟩
def b172:PLift (Impossible (0x8002180040002000000000000000000,0x2282432a8aa0000000000000000000)):=⟨k 9 6 12 0x8aa48679ea9b083d51afea926e498be596582270fd4689c6a206ae00a6ca0b3498c7cf0620d36f83a7c582a9fe016c7a782c158bc95089d5608375f9597a3⟩
def b173:PLift (Impossible (0x8002100040002000000000000000000,0x2282c32a8aa0000000000000000000)):=⟨k 9 6 10 0x49a392e62ac4838b442d8670aa7b132af953bf02ad232c555255e5fabc2c3961953c0623⟩
def b174:PLift (Impossible (0x8002100040000000000000000000000,0x2282432a8aa2000000000000000000)):=⟨k 9 7 12 0x42a9371002d82e3214c72c1b935c38cb0c8241c0f41ad83d884a5430b7a0c16b73e2ff3c7991a6e1f0483aca973e2082c2e18e50e55e5ea35d54ff094418264ff3c580c1e065da6e1e55048372eeb⟩
def b175:PLift (Impossible (0x8002100020048000000000000000000,0x228243248200000000000000000000)):=⟨k 9 6 9 0xb339c2b2f52e5e993d962cdb224b9ebc191b967555ce6c7176cb93d764640856b5f2c9cc8d5a84bdca51aac78443⟩
def b176:PLift (Impossible (0x8002100020040008000000000000000,0x228243248208000000000000000000)):=⟨k 9 6 12 0x9b4881b6464370ac353e489c0ee813c5a9dd26c16e034956c0f115659074c1d6b0af956b9412e4e4609d3902aeb4c8571605ea752a5ce8599006ef1e6c3⟩
def b177:PLift (Impossible (0x8002100020040000200000000000000,0x228243248208008000000000000000)):=⟨k 9 6 11 0x5b33412044612e558c1726442e64cd76a375da3ccd902ab72e485d7965abb1bd749b3f29c8d3a087e0d315f2ac9c9199b11b3e075523⟩
def b178:PLift (Impossible (0x8002100020040000008000000000000,0x228243248208008200000000000000)):=⟨k 9 5 9 0x6af484154903d25cbd2aade6caa702427bc983cde69aa164395b502d6b⟩
def b179:PLift (Impossible (0x8002100020040000000200000000000,0x228243248208008208000000000000)):=⟨k 9 6 12 0x14bde144bc74e65ee5a555bcd36d549f140899916337db55950228e97215aad42c0acbecd25bba07ac52f79735c9163ced56b⟩
def b180:PLift (Impossible (0x8002100020040000000000000000000,0x228243248208008208200000000000)):=⟨k 9 6 10 0x16af9b3eb2432ee4ce94e8bba05ac76ad5137016c16f5d24e90f342e1172a0772e1550a15741bd8397e93a7fbb9755bcf92059942c2acbb5b3bf08723⟩
def b181:PLift (Impossible (0x8002100100840000000000000000000,0x228243268200000000000000000000)):=⟨k 9 6 9 0xd5cf423a5aa57abe2d005de79507d7ce50ed5e865e2d47ea67519991a22b62f3265e10f399a6410b⟩
def b182:PLift (Impossible (0x8002100000840000000000000000000,0x228243368200000000000000000000)):=⟨k 9 6 11 0x29ba71a45c16f05a6cb04c4cf287320243988c94e989d0b9c2de24ac53259918b952bf81d66973d0b36689822bed204840345024221be43bad68911d95ae94874a03e2c4b⟩
def b183:PLift (Impossible (0x80021000000c0000000000000000000,0x228243268a00000000000000000000)):=⟨k 9 7 12 0x4b64693a41eab34b1c5bb9f540169131018b0270b95aa37f0e4e192c529416f45d96014b5ab23419d3c4a374a2978aad1d4d84bba1390b3a4aa5cb41f568f17a582d72ac80cb6912afd19b3⟩
def b184:PLift (Impossible (0x8002120000040000000000000000000,0x228243268a80000000000000000000)):=⟨k 9 6 11 0x445be542a1397cbe7bca33b0a4033da028bf55114179d2110c76b95110108a0312c185620a467e14857e98876e513702d0a8b0410ad0887a5ca4984711a3⟩
def b185:PLift (Impossible (0x8002100000040000000000000000000,0x228263268a80000000000000000000)):=⟨k 9 6 9 0x5ba7f55ae55bd80b30262439621c816f93a7158c161e9f8a25d176b0791a31e2cd9eb59a0758976bc7e9643⟩
def b186:PLift (Impossible (0x20c002100081000000000000000000000,0x228243248240000000000000000000)):=⟨k 9 4 6 0x5bbce844942341a26c3⟩
def b187:PLift (Impossible (0xc002100081000000200000000000000,0x200228243248240000000000000000000)):=⟨k 9 6 12 0x1f3e43990f4bb645d2960d080ae9ae7e94e1350b02a674a871067a28523dae93b4959ed3af2153e12bd674f6a425073⟩
def b188:PLift (Impossible (0xc0021000a1000000000000000000000,0x200228243248240000200000000000000)):=⟨k 9 4 6 0x119e03a5aa440530204cf1123⟩
def b189:PLift (Impossible (0xc002100081000000000000000000000,0x200228243268240000200000000000000)):=⟨k 9 6 14 0x8b68e395619053906ba5b6d3a31b404754c268510b39ba7d0357a0a7832ce0fa8a02e13a7814861a1c26b084a522ef72a91c139a639860e446879a417e589952536d2a91873⟩
def b190:PLift (Impossible (0x8012100081000000000000000000000,0x4228243248240000000000000000000)):=⟨k 9 5 9 0x34cab57893acc8ca643aa666b7e94e73529c817a138a7a7793af0a976a95e2ed614c174b⟩
def b191:PLift (Impossible (0x1008002100081000000000000000000000,0x4238243248240000000000000000000)):=⟨k 9 5 10 0x1141c1d2e905f218cac6051fa503d7942a50574ddb1c3a1c0⟩
def b192:PLift (Impossible (0x8002100081000000000000000000000,0x1004238243248240000000000000000000)):=⟨k 9 6 14 0x25a1376aea062b6861b40a96fd749c1d2a54560b14e10ae05407980d5264426630d6ada9a30ecb6701c502c550c154749dbe682a2cd05ab040851ce56f2c31e684f4b⟩
def b193:PLift (Impossible (0x8002100101080000000000000000000,0x2282432c8240000000000000000000)):=⟨k 9 5 10 0x3d419192d51c59cdc3a240292c396845da3492e2a872b2de890999a3⟩
def b194:PLift (Impossible (0x8002100101000000000000000000000,0x2282432c82c0000000000000000000)):=⟨k 9 6 10 0x1553aaa12c6093784cb44d072b3c8eeb29a433573d09595182d2615715d02a1c28cf1648ec7b5866568e55865499af12842397650aa997c960a1b8dd1d8c8b⟩
def b195:PLift (Impossible (0x8002100021000800000000000000000,0x2282433c8240000000000000000000)):=⟨k 9 6 12 0xdb878a03d642acf15a0d81b7032c56a36cc0ecb057229e02302c795aac9515560bd577cadc4a0c382029c29d3929c9540dc85b5cb81e2cb233e058dcb⟩
def b196:PLift (Impossible (0x88002100021000000000000000000000,0x2282433c8240800000000000000000)):=⟨k 9 6 11 0xd926f49d3c9364ab8540e542b8b2ac8b1545f792e2e581dd52e0ba4a20f164ae82b32c1362501a3d0b4623⟩
def b197:PLift (Impossible (0x8002100021000000000000000000000,0x802282433c8240800000000000000000)):=⟨k 9 6 11 0x1caa108295ad1a282dd260b459833f5aa15003cf56a0166144ce5118a917cba002d614f97956829f172dd7a00b⟩
def b198:PLift (Impossible (0x8002104001000000000000000000000,0x2282433e8240000000000000000000)):=⟨k 9 7 12 0x40d010a8041d2d64a2dd05250053ecc1e4fc1439591b972b2b43cae06e27881bad20ecb7beb3491123acd972af7d0c86db444283e12a74216bcac5424120ab200b1962d550b3a21a23b2c8b⟩
def b199:PLift (Impossible (0x8002100001000000000000000000000,0x2282473e8240000000000000000000)):=⟨k 9 6 10 0x2e6c8956b149165348ed926e2a45d97759292a73220c99e4725200328b6a9ec3972322bad104c0c99813⟩
def b200:PLift (Impossible (0x8003100100000000000000000000000,0x228243249240000000000000000000)):=⟨k 9 6 13 0x3db599a9044430f6315a04b3b962b44b6a0cdd62710f601538879bccb01824781086b96d43da87723ccb1d6b976301b56c942e60a699dabe1a3⟩
def b201:PLift (Impossible (0x8003100020000000000000000000000,0x228243349240000000000000000000)):=⟨k 9 6 9 0x2ab24dbe84512f86a90da0591006ab6150b99e038a6ca27238289df9c313cd8ca03cac57a9f8434030fd40bc4a1e54cbe075aad0208dcb⟩
def b202:PLift (Impossible (0x8003100400000000000000000000000,0x228243369240000000000000000000)):=⟨k 9 5 8 0x86d644e03fcd279bbd0c06dc08403cae6b4523951ad9012100c8b⟩
def b203:PLift (Impossible (0x8003104000000000000000000000000,0x228243769240000000000000000000)):=⟨k 9 5 8 0x39728d502900f964e0a146321cde092cb9356c41079e1caaaf0cd74313551180c8b⟩
def b204:PLift (Impossible (0x8003100000000000000000000000000,0x228247769240000000000000000000)):=⟨k 9 7 10 0x7ab8e3dc9680ec812634210022dd39604c95c84b8c0e18f3049171f060b95b24290b88d43e55ebb194bb5c8943cf06037cbe6e9e28882664c382f377a050398aa0c5ab3abca500c0b72e6b⟩
def b205:PLift (Impossible (0x8002100080000000000000000000000,0x229243249240000000000000000000)):=⟨k 9 6 10 0x10b796af14c8e09953230d480639039d6a5829097b59582414c051062c853270a1cdeb69cb⟩
def b206:PLift (Impossible (0x8002100000000000000000000000000,0x2292432c9240000000000000000000)):=⟨k 9 6 11 0x1217798dc197ddf43a8068551ef595501d97a972d5486458964b796c63b78f0a0960b4868f6b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 87 (s 89 (s 126 (s 90 b0.down (s 110 b1.down (s 80 b2.down (s 100 b3.down b4.down)))) (s 86 (s 112 b5.down (s 84 b6.down b7.down)) (s 101 b8.down (s 96 b9.down (s 136 b10.down (s 81 (s 146 b11.down b12.down) (s 141 (s 71 b13.down b14.down) b15.down))))))) (s 73 (s 125 b16.down (s 71 b17.down (s 77 b18.down (s 107 b19.down (s 119 b20.down b21.down))))) (s 81 (s 107 b22.down (s 100 (s 83 b23.down b24.down) (s 79 b25.down (s 72 b26.down (s 86 b27.down (s 128 b28.down (s 135 b29.down b30.down))))))) (s 57 (s 101 (s 129 b31.down (s 169 b32.down (s 153 b33.down b34.down))) (s 91 b35.down (s 71 b36.down (s 61 b37.down (s 141 b38.down b39.down))))) (s 129 (s 107 b40.down (s 100 b41.down (s 128 b42.down (s 86 b43.down b44.down)))) (s 49 (s 145 (s 107 b45.down (s 149 b46.down (s 143 b47.down (s 155 b48.down b49.down)))) (s 153 (s 107 b50.down (s 100 b51.down b52.down)) (s 107 b53.down (s 100 b54.down (s 128 b55.down b56.down))))) (s 145 (s 33 (s 77 b57.down b58.down) (s 41 (s 77 b59.down (s 69 b60.down b61.down)) (s 77 b62.down (s 69 b63.down (s 61 b64.down b65.down))))) (s 41 (s 161 (s 77 b66.down (s 69 b67.down (s 61 b68.down b69.down))) (s 84 b70.down (s 147 b71.down (s 66 b72.down b73.down)))) (s 61 b74.down b75.down))))))))) (s 81 (s 107 (s 92 b76.down (s 96 (s 73 b77.down (s 80 b78.down b79.down)) (s 89 b80.down (s 90 (s 79 b81.down (s 64 b82.down (s 70 b83.down b84.down))) (s 88 b85.down b86.down))))) (s 92 (s 79 (s 89 b87.down (s 65 b88.down (s 71 b89.down b90.down))) (s 71 (s 100 b91.down (s 65 b92.down b93.down)) (s 63 (s 65 b94.down b95.down) (s 119 b96.down (s 83 b97.down (s 91 b98.down b99.down)))))) (s 112 (s 78 b100.down (s 71 b101.down (s 64 b102.down b103.down))) (s 122 (s 100 (s 94 b104.down b105.down) (s 79 b106.down (s 128 b107.down (s 72 b108.down (s 156 b109.down (s 149 (s 65 b110.down b111.down) b112.down)))))) (s 132 (s 106 b113.down (s 134 (s 94 b114.down b115.down) (s 120 b116.down (s 148 b117.down (s 78 b118.down (s 71 b119.down b120.down)))))) (s 147 (s 77 b121.down (s 82 (s 119 b122.down b123.down) b124.down)) (s 82 (s 157 (s 91 b125.down b126.down) b127.down) b128.down))))))) (s 96 (s 91 (s 92 b129.down (s 77 b130.down b131.down)) (s 89 (s 107 b132.down (s 92 b133.down (s 127 (s 75 b134.down b135.down) b136.down))) (s 79 (s 65 b137.down (s 73 b138.down (s 57 (s 92 b139.down b140.down) b141.down))) (s 77 (s 107 b142.down b143.down) (s 101 b144.down b145.down))))) (s 90 (s 91 (s 77 b146.down (s 112 b147.down (s 122 b148.down (s 82 b149.down b150.down)))) (s 79 (s 121 (s 77 b151.down b152.down) (s 106 b153.down (s 126 b154.down (s 131 b155.down (s 86 b156.down b157.down))))) (s 89 (s 75 b158.down (s 63 b159.down (s 83 b160.down b161.down))) (s 77 (s 107 b162.down (s 83 b163.down b164.down)) (s 83 (s 121 (s 127 b165.down b166.down) (s 107 b167.down (s 86 b168.down (s 149 b169.down (s 72 b170.down b171.down))))) (s 73 (s 103 b172.down b173.down) b174.down)))))) (s 78 (s 89 (s 75 b175.down (s 63 b176.down (s 57 b177.down (s 51 b178.down (s 45 b179.down b180.down))))) (s 83 (s 92 b181.down b182.down) (s 79 b183.down (s 101 b184.down b185.down)))) (s 84 (s 91 (s 122 (s 129 b186.down (s 57 b187.down (s 89 b188.down b189.down))) (s 112 b190.down (s 132 b191.down b192.down))) (s 92 (s 79 b193.down b194.down) (s 89 (s 71 b195.down (s 127 b196.down b197.down)) (s 98 b198.down b199.down)))) (s 108 (s 92 b200.down (s 89 b201.down (s 94 b202.down (s 98 b203.down b204.down)))) (s 91 b205.down b206.down))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H3 :=
  OMA.AP216.finish OMA.AP216.closed_root
