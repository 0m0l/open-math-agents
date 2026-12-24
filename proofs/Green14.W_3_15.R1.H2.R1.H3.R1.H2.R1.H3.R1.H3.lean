import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-! # Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3` -/

namespace OMA.W315R1H2R1H3R1H2R1H3R1H3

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

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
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

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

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
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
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
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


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
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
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
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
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
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 218) (g := g) le_rfl s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 218, AtBit j (pickMask g (tiles g (low 218)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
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
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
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
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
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
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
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
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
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



def initR : Nat := 0x81000800000000000000000000000
def initB : Nat := 0x200000000000000000000000007e800020000000000000000000000

def palCh0 : Nat := 0x2e21272530295dad2f61afa4a72cab35347b3c37b128a8a9a531a6a0a2aa9e3b36a3968f63329b97436681a156398b6760773d3357689f3f519d743e9c557d995b7847957c6a94389083648962823a585c8542497f44404f5e7e4d8d768c54805a8e849a484588419150935386984e468a4a924c
def palNc0 : Nat := 0xac2961ab282e30ad2fb13ca4a3a72c3734aa3ba535a8a97b81a6329e31a29663338fa0676036a19b579f3966979974774347558b9d3e7d58493f945185789c5c5689643d38953a4d685b7c7f4f906a41544244838d62458c9a76829350987e805e5a408e91538448468a4e86884a924c

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro r h108 h115 hgap_108_115 h89 h107 h95 noRed noBlue
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 115 ∨ i.val = 95 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 115 (by decide)]; exact h115
    · rw [hc_lt 95 (by decide)]; exact h95
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 89 ∨ i.val = 107 ∨ i.val = 217 ∨ (108 < i.val ∧ i.val < 115) := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl | ⟨hlo, hhi⟩
    · rw [hc_lt 89 (by decide)]; exact h89
    · rw [hc_lt 107 (by decide)]; exact h107
    · simp [c]
    · dsimp only at hlo hhi
      simp only [c, dif_pos (by omega : x < 217)]
      exact hgap_108_115 ⟨x, by omega⟩ hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 117 (s 134 (s 86 (s 136 (k 7 9 22 0x1d97388b20a0d329422d15116898bb7cb05a1472ca519b375d64f28b98447c21fbd14907f95738b800c5499e424c738c422650222859aa048e0899596e75b640ee273a262d50706ce934c9e5edfa4082cf9aed71a143a428ee361172c2add0b613e7149e3c69af00643748a6484f818642348b2872cea36d5286b455f82ec90b63a638e108108b9d8c26157c46b8c49d94d65bdd22671e23798349ae4258e3a4d973553569c10964174921c7d32791b54954a2791681974810580e93c7c6579059f350f586544b0f841782ad9ca7a2f20b85a7c822239353d14697965b6c954508509c6733ca584197974c86659d02728085412ebcb275a240cd2f26717875c7d32cbcb51c3e4d307691c0bc8f42563506c75be593309b839e99cfe337c1ee73f8cdef358679be58ade6d2e9845d95a5e8cc9e073a5b79ac37934944d0994cb3c75af0471cdd307ad632808755aca795964203a5a6956f78548274cf381e4e3b52266b6889943c8b59b7c9e592d5a7a66cd121f9108511896aabd7ec0b5fca320442f3731c43306090641814c13ce55a6b41cc36f93d301e0f684f759b7faf7111c88308b18716bd12d3d1c6f967cd2b (by decide +kernel)) (s 88 (k 7 7 23 0x491a67001b72a5845023939cf994d43221a3950c268841c3a1afe35c7bccf8e594d4817c21c1609d39a1583d77384221e40433f96a13379ab213279e52355a4c900c3add2444c23a81a9ab1c7399a87ed7cad2aa41e7c9e72738f4804caa0338c8716bf23a74d8d2b6cc72cb (by decide +kernel)) (s 118 (k 7 8 19 0x41b445dcb41a366bb45199b11e4060c9ab2e079d2625dcbc8cdf34b5b90e0680f1b4de4d6fb4b1200694d7cb58960b8c5bc5e70c36dc7ef88584d5dcbc0194cdc8e54ae7138f99f65cf66e22696005b761e0f285c1831507024fb9a2753425a85fe4eb4bb1e49589ebb796b12d9bd283a693375e31092b934943b876e91d1789534bb9c84635b2d1dbe30ef4066d7ece5a666e85343b781e40983360f4e790b0b2710d7f257e03a8024d5310b4b0698d4e44189c19b916ab9c9e7970e6d627d1e964d2f2a60908b11f4d21dc45cf0c534c4a4a5765853 (by decide +kernel)) (k 7 9 21 0x96a994140dac028241cc8a0fb238dd2220a337260d4f2c8e346a293c220e7d4e984b200a8be4cf74bd68a95cb2d736460f4918c802ecac749cab1a4b9a453cb14489ca6a59112ee80a35e9e814ed7624035a75a2e5b5c7a0a5900ef8e386eab457dde39da9646cea40c2914a18120d9da6c52cb8e4ab439ba8e69e4d6ab5c88b663cd721212e0a6d9806de6ac255962304b9dcf1db649a36392bf57199453cd7748f076981b54ae5af7999f2876bd21612b5af2553e791339cb9e241a1108e409f0937c03485697dbcb055246e9a64f2b8e9e625624b02381ccdca25fe03321e44c228634d12100e1100600c1db0cc4605cad9e17184334ab9fccae418968938c2a5aff499824a1c7029f8c16f021a4c82a1c5c8508a5f02478d96c0be432a90425c008838e168484a1a9ae928f1f1c90bbb805068cce924dd893911c80a7533e6e3644083c69e9788b052404adc6c1e956bbae00dc6ad28125935920936411d976a814666b420446cc32236384c365090cce8b25d211f747a9161d502a35b3310056381b4dd2b848e2f3ec59755ee568b565c7e5b2351b0582d0e412df3c4ae926dc485bdd62d26b8bae2ad52416d43cadf3c4adb37ca23e7dde868b9c5dc43982313ff3649acab9d62b3b8302733c16d4ae6592780dfc84598921c70c9db0c8e79605aede2026f2d964946c739025b549e5100bc886f32cba8238640d3e13355a6dd2bf1c0ceb (by decide +kernel))))) (s 91 (s 128 (k 7 8 21 0xed725a614d253a644abd4b2c70c0a5df55875fcc3c730bb9838394c626adee5ffe4b0a69829b22874b5fd95f8c73cf6689ebf6931845c6d8611796a3c66bb9e38ab52a8935f060b62ab55a1cb1e42e34d4ae18032ac580e5e5a9739c0c4fa4f02824954700c31ca03375b6725a5c45d167a02d12bc551cf3a208f9649400110c91e6dcaf2fc7c9b3ee00e6199268a1a40cf1e5b55825ba56cc1c0c9238afc592bfd00e18fc88a79dc689b3dea914ca67247c3 (by decide +kernel)) (s 79 (k 7 7 19 0x32832a925a15bc00e4f35401109ba658d6ed51a093e0387a4e868737201494c8a665e204f25344866ab9589e47049ef14facf194d5dcd0e19fa200d623759e4854f8703584542219604e13ddc68cb93ddfc66b4674822c4473c3f12eb6012f90343e497195f0c28fc333dcb578003462c633dd3c875856f6bdb7c4388f2576c9e743 (by decide +kernel)) (s 72 (k 7 8 17 0x1505126c1ca5387a4db665cea510683b5c940d347546c118cd52d0ab5cad855ab7223881ac0499b286196a6951206b08650dc5eda2628651342963444021d147b369bf5d402893d2de611b00761d0123bdbf42a431cb0f55a24518d0d82709b859dfca47f34496c01f8de6adec41c1a4f2c111721cb13c06483a07e92cc9b6fac48225fec9b7e462660268e6a20d3c4d2e68708f4f029850c5180d9b6c6a0534072c5114bb9ba588dd4b8544b81824b63894c30484b8d82c2e28d85cd2ad6c0a1512e2dca591287e99e29c38c484f9019a900f2d2b (by decide +kernel)) (s 149 (k 7 7 19 0x18a5688488d0ab5cc1fe7189ecc6bf0a5a272e4d0895f988349e21256a3d626686a573cc2d968104210d1c5ada1ac1f8acf08cbf64f06b59a0c128ef3c2225ef4a376fb355b87bf301d0d4a22d62f855d66eb40caa0134699be588618c89e15bad0f3a0aaa6e13518c880c56e953cdc364595dac93c5226547ecf1bb00143 (by decide +kernel)) (k 7 9 24 0x4b48f625e4c0118b151a0269fa6951a959e31608df3846209736110c2d64901a2d844f66a3589a4619912b66b40ad452527d38001a7a6175968e9882c2261533f2dd2b5e4304962796959374c0b26865c70209711a4d8c253ed7024f2aa2a1d186ac098591016383bf6bf786cddae53c9664d8c34dde796442a6cd3134c2110a8e51c95605cf24f39c953cb12c063b44691059c31afd618030b077816510e84170b21cd68116512d0d70221d2d94cfa68d006646b701932cc093c9bbc00a4443a32da2a230020d7ecd959680ce985a089e3879184f3c5ac4b6d3cc1d6bbc303af2c16af2652781c26c540449abc99411b8164ad5a0a153132232d6025e4f2cc25795833b14086ecdca006c8e670e84ac944ccfc9841cd5621af3ccb25432e0340df596269e247afb2c51068a34eb443849e8556ad9b4df61712b24b31f980f498ed150a6b04bd875a2f23f301964cb95a00d8b52319b62c945ecdd668144ad8998f5b0a1f86368954e38d1486409b339e36a0972b5294ea43183a066d9e5a2561713566c9a053d9a441c62b0e99e63588e06832a8c56b8c1b2899be17a6499b96e31853cd2a56c78dc050c12a06477c2cee1ca22d6adc65762af250952a7858b940b0d99dce9891cb095f9783 (by decide +kernel)))))) (s 81 (s 136 (k 7 8 20 0x298e4dee44c7ac2c0e4a1ec2c9540d125b42382048a9e0aa00e5295e4b245169547bd7711646c4de34425dddc4c894de34caf0809cb0cb6c953df0c123a80459c6056b72b3b9301692db7739bd1c9eba803d62eee84005bd5e087b61346562e52939afd80b40b858a157b093f54b594944c7190e56eb345d08d063d067076c9e7974286911ad01cf2d84329a4d956a501ce9c90c79b67b5a5b03981604049167001d204e08735f0cb38ca28cdad5e6138ce705966c8e3c908ea4977db226e33f65178db650c14025783f4a5e42d903023afedbe610abfc32898ac8e01399bd4c22b3288704e26b09a95eca6132c465584cb2f0cc015024208abd845816a3 (by decide +kernel)) (s 146 (k 7 9 19 0x6cd8e29c8157426c8967414e42a9a25771b009880c1583cab85ceeb45dc0c32d46e0ee39940db6de451e0c8b6ca9345d480202f42590e8d679477e1e0a9b9522f82cd141460c3ae02cd75524f2d73330642d361e994b20b304e9ef9820b89432906aca517b8d9cd1562a0c72159accb0e7cb70032f9740585b4d7e2adc134bbb8a683fb59a6454be288e7cb4a864b360b0843ca0250c06995746f72be5961c8335175050b74a08ac4f30734a35e964b0e464bbb020e7021baa5ba2ac40cb818580dc681eb4f266367060cc506f2046b960e96d13298016c434c96c32c5504f92bcbab3339c179912aa3a06623588e58349b250c000cb6d949e53303002f0b9aedb442a7e031c8af309e1515903b596394322854929db0c82b0d01f954faf7ba6ac673b5b5c3429a0486313a99554b20940fa60cc36d9279630659e6410d0055300161cf963bcd41117e3 (by decide +kernel)) (s 156 (k 7 9 20 0xeda8b74afcd5fc4a92d540b2652cf0e994ac27c02383462e4c02a5a18d6d9a28e613d2c8b422f2ca602ac19a2f22d26af98cc589915564349982d5cbd4001fb2802f78d1899570a6ddc9eca075a9354f28b3cb2b44df3c59e0b0a983ca868d798499b0c4dae80a69c6cb97b9010b278d9b65f1c61354af05971ab9a39a01f0f56b0d209052016d963d2ad2ad68454416153865a92e8c0e30502fd9824e8134c7a0215ec05875a3b610dc25f20f1609153ea02588293c4a72e868982a055e3899f9a951b7c9c176c8e014b301fa5c8c6e9039a39a0005c3edb85c130585a30239752030fda2cc1356cdaf7d94804beee816396c026c0cebbafc7eb54c04dfeda55f2af9547bc469647705089cb561d652ad50abfa37af1af20be5a54565b3d819ba050eaa8bcf1d0f334cd3cf2d934225a551eb2f12e004ccb (by decide +kernel)) (k 7 9 22 0xc589ebeca65d407396638341912a62d2bbfec21c851c0065358671e9f3c391358b351b4256c0605cd68f364309e613a91ce134f42cc39e365aa210b725b340e497ec15d3c062780222c97ec8665582a11779a5d3d72a85f084f57404f65301784850ac9e572e97535865862cccbfda84e9327a03936c54ca478ba82db22434079a1570f0b5d2a864352f25cbb9981c2e59189e0ef21cb1e736482149b3da4d668ea7ed3abaec79cd8c2410ce6aa57ee4d9c8c20e0669687391e33cc318481271c0fd2e56249c0d67765d0e59de4899c10732bbcb9301a0a7a649881cda5b2c57e6614d720a332c30ce705b4dae5872b640e40900c19a630a8040a1d3938e19575e9f2744d9cb8775b97a82e438c74855c029cc2102400e6bd5b8524b0441c665d0916568acb3d61996c229a0e70e96f96914ef475929d49199608a69cbd1ac491e0d6b02 (by decide +kernel))))) (s 76 (s 136 (k 7 8 26 0x149c167a993cf22d1e974cbfa942322d9f8419cba4bdf4c5e2d281532db64a177cb35511d50cf86408da0c7255b051c9bde8a9d5149b66591c2270d5812a98dca812c366a999bbde01b722ed5c703708a9625ab2dd50aa00d30522e228687a4530282d66e07a58d24ac93078d3a99431dd1d4b0ddf008a9eb51a66d997cd033a073165f9cb7f2d53a5c7e5392d3092a78f405aee9ae196d4af4c95f2a8a47a862508555a0e69a494b1c665ebba705ecdb20d7724abe52c1ef4aa3d6a4d2cf9719ab5845d8ee33b874156f1dc4d689d225a55b321ceff08d211bac52116f479be42212e39b53375db4cef3bac54eb2f3094772661cb190da17451b25a59f279aeec1529c8733d01643 (by decide +kernel)) (s 141 (k 7 8 18 0x79ba5c40af5eddabc945b081b3b5361708757d1099103cb4af93a79a6175c5db6cae50ed486a82055f8c14309964807321b54b8d39bad17221c881be9ba36640160396933b833997cd222720f9d4f92e7b67308838b4c2623701133028f7c821a382e068e64ce10aa86928e42538e6109ac96d5cbd245148a55461cb942502affe4d5d494d1eb79a89ae13322c3963 (by decide +kernel)) (k 7 9 24 0x59ba605e1f16bd117298cac470fcc3eea18445265f22125584838f4862f2417188e0c9776195249430e935e05039cbeb8d4e0877852721a9a1cdd1566acee5cd25265ea2692ba671cd13a41b6840b7d85e2a4e10196e9c494b5dda816f6bb04f379ac5f48f42da43a1ecc333481ac90a3968e5ebd122ff6895dd458787203d73375a5464bba04b79adda7cd2f6117c6c3e24f590daad5a946e369a67c314407e1161572eeb82e158fb59ee05e189cedf678d2f8a1f100a86b3bf96f465b0c1282819c516386d78bb602d3673c82d5b2713d06f8104bbb667192a7b086cb0d9aad66f556b8770ce1afc437cb2097760503c3cd79a251cf870af48ef006854c21d14645b2dd0d0f2bc1a654d60d1d505113a02914b4d8177102ad541a2f0cbe0cdc969d23b9320501a2f0594cd8bd7288191e608d86574359ce96990d6972583cb95a4128184b44b2a0557167800b84f3e5d2d0b4ba87c6072714052553b1e16f348b96f8b9d9e48ad7a450c2afcbb7ec0a245199daa8028a30fee0cf16bb04f384a8bc44a50d70b51c977665e6696b338658c39ba4d8f44be282db8495f049cbc267a8e5ec8a4d06fbe696a156a862a21734aa8f4c2c27960fd6197b70b0895e914d92e2f2b15be0d3dbe2dc29a596f13cc0b04ff148c3c431458c5618542fab94329a4fa887c8615282ada3b6a5f240c2a86281a1b382d330371a43a098826c916ee60b6e114d3cf321bc5cc8221d6386405dda9623 (by decide +kernel)))) (s 71 (k 7 9 18 0x1d2190e10f803393fc4487086a40674d25cc4b7d4c0e70d4836a9533d98b3b5864d073869156cb696cb3d9c328198d4d065425553d984c4f269665c2e15926a78e7f67052c194d624d01be948a4c0c194d2260e29ac54cdcb04d61cdcaf089779541643485d1455e2acce1a4bc22156cb5286ba9383934855e99d65b469c29468a3c1fb35ac08c68de4434f6ef9e28252400e4d77c54f721ea66cd7984a9960134979dc51b34870ceb84dbaf156e1d49209841c95c55f6635f0f59af46534b6ab3d837e0ec365185334856f8549ac4a48186588df39467d9046bd603e29311000a1264e068097ad796b78bc89590e66c011c9e4e532ae65143aba0211815982996b204720b4a51c3a1e9c6d7ff47d0af105e13eb3da4e44a02c428dc1c99e644d135f0e127c21d74a4c0545670b4ad116070a324af34af6663 (by decide +kernel)) (s 66 (s 136 (k 7 8 17 0x9e3e02a40328782eea182e85dd47821ce812c1c2eb2968a87cf09eb29abb9f9acca2260af56c026af4872e827521f1ea81911168866ced2ccc0545618d36111eb93436a9e61970545ad1489032842d75ab1aa4cf20214905cd68b2c6af66cd7a580e650141093d7ea7c21c2e0d99444d2be5be10d094543e08a14a05bab8db0044358e0832b30e089adf2e72041dbbc73102a3a4a5ab06444e0b8c8b0cf0269a400a86946cc92442301b2c41e947cf66a3 (by decide +kernel)) (k 7 9 25 0x50e60d2522adc4f5834f9f850f9d3f07cc02a0d304948b5de3c2ca6d33c13e2dd459cc21115943e562e434a83d12b105992062b7a3aadc20ee2dd6ba984b74616a086203935866c6873cf3c3250e371a1cb1af7ad39ac1408a20102a05d64d2825b2cc10b32c14cf50040e644e0b45e842dfbb420f4109581056fb5f0182cca4ac024e1ef82c5224b5eb6e977bd6621685af22060bc424446a41743f662b226aef3e1b207ad0b1e40490eb73818ade6bd1fa4db952e9840daf5dd5738505583c4109aec6e83e3128e6c81b43d9857f210895a5ce9183356d133ac2687389b63f18d2287096fb7cef73b68240cb9b74240c3aec0728416e9b04c1a4ae9739a5ba93e2dcf7cd644e92e7c25be51e4ba1d11169243e782cb80270e32b4f26061190a08872077fd2e49019eaccc88e26b44e5772845088e10b68f50586da52263565d11a503e490e4bd9957e9ba288a23e412921d393cf662d2864b478a0d4d70e962822e304d9a75206637492a2984921cd7186b45d24ad1fb36510750246998a1d40b1e0d6b02 (by decide +kernel))) (k 7 8 18 0x7adbaa1eaacd5e004f57810f997541c7ab75eb0082b39ad9bf2d6a14dca27c0a1c7a5866065bd7008416212ad5ef1a5210397be192149e347021828139cd534fbe2f72dcac202287ecd17492bc80889ef5dd0366a692b5e8f95e5112bc8ab956ab80f859bed05f925656f5cb0cb4ccde94f7aeeb1ecd9be503527b357779381a04d4af60d28293d9a5ba05f1c8ac260d0b3e4b4e41a133398112da196f74b455ddbaa56f590c12e7d2d12c2dd7cf610023debc7e0f75aaef2a105e61688f63220454466e14029af8663 (by decide +kernel)))))))) (s 94 (s 131 (k 7 9 25 0x36195d9eaeb806de0cdde9e9a2f511d41101800f9001e2ea1f3a8840daf46ed509a5a23c30dc09e170a47bbf12a30809c3791b85340611179658cb0e7c2ca46ed4d3f8248165beb7a0a6d549b2e94f611f84372e2d48e56ed0571a50afd61989a008035e9c8067076797b0b805a6da4b9fec7a6cf97b1eb87358353bcf302c1983b7eade9c5e3f39374004cd2e438570d54c728047b78fcf65764e428d34be4de683dd8d54cb2d9a3481bf268a9d9e449330270a0b66ac809d724bc0590e091689cf6577b5d9c93fc80805956c36896befb0d24042c5c828d0d6f5387b0af655fa84bf59a1a68908bc26a4617d421cf2168ba84ba39ece27e4d0164b45c45c7a25e15c98b4e2192279f5d7ed2899da4bfca4253e8249e0b076897658e787518d222f300926a08abc2579c08625926cfa94c9297e30af533faf4073854be998c5ef64e10b8205905935d8761bb1018e54c129216093bad86497664ef26245018648a95c204f39ab5c09a662349709711a25cb7393510e4a6a617005809ae45286f247925147345bd1a0135481eb425d97c3473f83f71b3573bf24db3404025094d885b7285804d61f1440ea2c894d7f41b6bb890174cc39fb047e900d90a1f380fcbcfed6ab3d64c37e7d010508717f9a001c9f8eb703d1a847d695d660256530db5d6fac81ce292c0a179e7d1017e99e6fcc2d4b (by decide +kernel)) (s 128 (k 7 9 21 0x173e4223be480183ade2514a48f9a3b0b96005d3b3cd90269029c288ef7a749b025e6df2713ca7877801261893c4a8fbfac712b252659e7834c2e530cba7174bf41a7129749b7ecf7da43019e7853d2ecba70fe3806ef4ceb2a71b67bd52b6b0c80e68e52276b13c192ed7b2526c9c45e7759590cc1bc4919de02e8c375ab4e24934824c3011624f94287544979148d22c0343660b804981098bb5ab8808e73bc02d348f491fd69ced7a9ce231128f4a2130dbaf2b80b6b9426809f5292ac32cb5f65282d9b054259b179a9cc0909c1a2f147c4038619c406513b9940139254c2ae5ca4f7263e78287a6e36cf53389cc4e700eb65b1c4a7e18d8180693ce99c5cc82c2f96fb3d7a6430984586d3a9209b3cc1a66441cd8093e575c1239689f3201d6c21984454c56623a4e534acf4855ac44a5f77e808e1390c96700658c8b88aaab6e9832bb43347d50f2f48ebb5eb1339a5c4f286711b128444a1cce57245113945a4c4b0e7809a783a4d9f539956ab6f757692b7d9c12b09449a9c00d4978928f1a573d2d044c30522c2614055b81d68988944e1d653a90c0a4d3518a90e9e304bc06a5badd7c7b70f2173898218c399441da9c01aac2251b0a67d3a7e97ccae24d11695339804eb9a6d83cd09096c872f873089d680d8096ab69925c453f4d367f5c4a588ecb (by decide +kernel)) (k 7 9 24 0x94ef25714561d924d58f6503af4acf133620718f2288558033018702a52a4f0b1d41963d0929a26720a8384b825343ae3f14b5ac078c9169144e48a26ab941f2b55e90c17d3c72ca83c52489ce881c55a745544066ab710e5d7442a723ac1996ac0d18c5a86692881c8e757e5d16aad0aa48a6c8c501a36fc2a0f4e186190249724d566612d3ab5ac99893b3edbef2488a6511137ba7a5812ea601c52c0ab556a570d222f2d131c7a58f2ea90c099ca54b01de68844e4ac33d56ab064f156af9e4172310e6b21962887522074bc425b98e6c038e9862f36beaf036740303bf955311848c55aaed85024e4583baf17181cb232c339b674712b238c31dafab26624c460b578b413e02d52ad2f0a9e788e195782dce62d8b3da44dd6ba20e30c088b5251f31ea71ee44fbdcf42a75433498b54ccd6ab223f2f048d14009032afc10cf3e6a8829fd759be510c8d922f2d55da88ab74a4a89542b0caa60929e35773599a72811ef448b54a9e48e5aa912424c6802815311e25a841b2000abd28c0390c9025966783451073615f22480985397429c07ade2a240dc8286cca52c8684d0a71602382343864742200512bfaecb (by decide +kernel)))) (s 104 (s 118 (k 7 9 32 0x395d34c9630ea8593cc5402db61179ea32bc5f3c184c1278c02212738caf0d8947cf6583a5d018d36b8fc4a2bd6c3a4159e53897c2253e590680787926041cb66ab34ba13cc0875449a428436893b216dde5f32f721ac0038cf676b787c51b94d61cc46135e81c427275661370e2f0b6d80e092101019e561b56843bc97584af3544412225228de792db45371bc42561cb8658d52097ca4a39733397451e49221b09ae84f333940636439c16a35e961a08582acc0ee449c54d89e774c464a200997f9689644b064324884c3078d328713d2165082284d09a7a5a11013d2cc78d1689f20b49297941cae6c941395022d23e28d56f83867968b45a2e54279a26687c1a55aa3b0c272a390736e65b78845d20f9e031d2a00fe4c10a0f027b049d4d76357925eccaa08d4bd59c5545a033022adb3ccb587e4d505bd62962171855047950c6995ea26c301844e12c311a5b2f1751ce84bc100c852a281246679d9006c076a1691ebc1a2c15b68af4c0a44d8612d127a62cea965ddaba257f4d086685e014bb04aef25f142095d59a300920859a4c371ba4239ad8b (by decide +kernel)) (k 7 9 25 0x75b40481902e42324a2d275a0c6e1d7a7c27c9f2d6a5111d3a2eaf5cd18594e9550e433de153b48712946f4631dbb4025014d14555cd76906683ae9ca1f4b1e58cb4b53ca78347c74c64389c8e1536a104af098644f9360883937d033c81da0c6a17246d631880b71864eb89256afda4a711d31c2a3d30a1664fa4441411a66c05388f58405b152df049e8a824e6b45e245d2d73798c071eb481824c462c5648f40e796ebe4c47a27319f41271507ac2a4d812430c605b8f07c714adec41a470f8253c11e4c5cb89b250c3daff498969e80c9a1180d162e1b5a7a9af7cd080e113a4593ca1054580d86e2d587b2e93c1a10829a12e7c75aaa2c4a61e900eab4c902bee528da22d2c49039053c02659d3d0ad93cee28d2b952f51b05812e69d37a3d7ca55bcabf7d2a6b9ef5ccf2164f0689505f02143c5263910126e3b9af7f011acd095423305a0860b430b4653970b8129c846155683a68e07a30d0c78939ac16c3049541c9e60854620d9da609ca8331d6b12d019e294747e10d639093d26bd2b2ee0ee69d0460331a9324d05e15218d961a8da3a82d391512c3d249e80a32f583aa04870a97c52097b32a03949412138f08130c524109de9c2e606a52775a13e82064f1ce21a80589353733668b6cc39311447cbd5d2fe2c21ec4d8d92c86514139152c3d34d1a507e41088640d870bc4e2f3e57c606ce89ead2f4c349d5f8ac453060580d4b (by decide +kernel))) (s 124 (s 128 (k 7 8 19 0x1d6e23b58133b0dcba543cb71fb1574faed436691f83a501813bd0f2d46579648b0ea196b9a089401ed80c12735ec05ca1d7e27a79092c2831f2cf258dcdc683389384ca63ad620953113872609108653112247401f15868e645e158119ed10a93a4f07b5b3d803c3827b678c4ec38dd6f648b51d97c355ac9f1477ca22f156d538f5c5dc44b43661d43ae1e96094784230182dbe030d6d12ee01f29d00a2366dcc869652807873a0604df200ae25eb4b0e361ba53df0fe4ecb0a3b2d4b65ba54564224e0acf2a9c3c390920364ec22a67566d3a5e277b3d09a823a5a893a2ff307c11caedc189d26c94c26114323824ca366c371abbb8a769b30653396f174d1a36764a611743739c5614b35b6588feb (by decide +kernel)) (k 7 9 23 0x9484daae5594bad7d4243465ea3447b0cecead2eb7b0c72a249a2aee36297ea7a80741354bcd3d2f08ed4a24998db929b060e94165b9c31192d362f2bb2d4d3d34a8583384d9e72066d8bfd945e0d279e43a692d4308986e356889808feb0daec0c9b2cb90611709718c8029741a3dac1f1c590c9993c31873ae1acdc1e92270e015336096dcacead1d2d7032c372c939045fb4e87cd0ac6e2561f86a3a8f68648b870344b9f1d8ac6e3d6572522c3ac332c6bf592251c852c3304e725438093920e68400a1f0d8631caf241516786f4036e10f9678c17680cd8ac1bcab2f128e876853abb22aaed03552b3b9b3072daefe5863ab4cca25fab0164ca6cccb518301b2a043862355ba49c0a113d290187b6c5d74e2805e1e0d6a160251d7a1b4b521459626380c52e656490446cc8875f2616d324110d89cc18136cb20e9175e351eb2babb8ec81c0ebb0c399b9cd26a58f4f16bc1253156a729994b2c454499ad5ac212288a0eb366942a6de8670a96588febf2e12a28c279fa5c04eab6fa3843b0ff3e69c544f471aa1f9d7292f4ba0960b0b58ac915046bb8077b702ee822a0ac13d229445401f2b9f44532a88eb18a0d9b7371a740a31e798a2016e2568b801c5c6429d9276ccd76031859088eb006cfcbfacb2135b8e78e086a0a256591164c014519d3aa95c7d6aa3d8a803b2d4b (by decide +kernel))) (s 129 (s 98 (k 7 8 23 0x395a86842d686b0870c60b702ca71d8a23a85aa40630df2ca6201ecc71fa648a0598cd923ab9d8445a4459665690eb0ae345303daa8b0765826cf204c366f4bba0be9a681ec4a7c2b3ca905e9fafabbce80ce93abe11b792b1830646dd2415effa8492b858060b7fafcc0e105f5d56269872f20cd1647ad25b2c60d87440315ae70fa7112f5dd6c21a5e41084354214d9836e629c06df8106eef5842b85d8429b138dcf2c0744992a25fecde3314e6c49b859ed050640e8643681b0a9b4c9b42070d1f0d0a402a61504afcbb2cab (by decide +kernel)) (s 128 (k 7 7 19 0x2d303561a9d565d0240b274a5ea7b2c2404b2360508b777db0c67ea6205086ec3a6a08c1b525c97d00124c4eb280d5945322b25f146253b429b8d5a0446cec60fef950446e97a3aeb4a1f4c37c849e318a9466c536a0a080e7d50b2f0936b8dd24584f403120556f6ca000f8dcf07c3 (by decide +kernel)) (s 140 (k 7 8 20 0x59563f39589234a2559e4c0ca52ee1218c26e9f976b222e448bba0132c30d66008dcf94e961988d4d265d3d89cb6a942a7c92a4d50d99d975ab13659ab0b4787b0da524f962623b2d5375e1745962ada5aa74596c1c28136e68ae544aa224875ecba799662534b31a8c96cd2ebfb08942cbba5a50cfb4154a56092e8cb44578499494e36e6432be96ed1f857c919695ed43a6b36848287582f934ec3b7c92d608ecf20c4b9eaf96d3229d46cacd11b12b91b14cc88c4a4854d1385944c0271b64981eb6cfb283930824361f08663526ab7fffdb65441ca6450ebfc9d0d91921bb0e928235cf66f99537c0b23618e460d7363b26371b0624ab711304d434d2b24bca97c90d451f56fb4abe24bba08a81cb18bb575b06ec444feb (by decide +kernel)) (k 7 9 26 0x3daa0e8872de49d08b0608e824d7670016269c4a074d292d099b2fa52871158778133daa4b6d1409bf58ede5adcd635614d66c2004cf69b3084b32e26f09aea6e7d08cc78a04b0df7c8df340e8b31df07653d875e4d3c1894920031ea8d7f26153168d44a2efcb9a4dc9a0608f56e5348b914061165592e95fe1a61092e960ce2cd2086192a9117280029096e287250ca050019e4a287465e97019485f0f8aa63bae020e8ac4f2652280349a5956c2b3a57bb04948943a162cd014aa7b2caf610361a0209c9a588d06e3139c311a04124973aa0012b1cbc48c70c198ed4a4a52e1687a121082b2d2474d54b74495b2c9948a3b0684bd9251f2084665b0300ceac36e8db6092803d4d17ffead2304e6d933faa49b98306bc418604b3afce0e36611d52db5d020a8529b3c1de4c478301b71ae9236c3e25593ae494a40d94a259966301bd54c0a11cceecd5ca1d6d411830768332877a7782d208ea618297d91c824718b681b3c1fd7e5a6d4e7b388a259b3428bbb0824e07cb5ed7e4a7e5726bfa92667ea89b4a19b272b6c2541c74a03d3c48cc844803ab1674c89a02c306d227b2694006962c84fb12a8597778ccf4fcca5300434dacc12cc6659739304d45dc0cbbd647601c08f91a44bb140300955ccb9185fb3817036b919f21f6fd76588ed6cf9213b8d5729219ba4ebfe94064906b2242d302128431ce6698a5cc7d425828900dd22259f5c3e1d3fad867b4a85c76406c99ec0190b6cf3e4d00ae25612eee1881ac1aa3572a9cae33048356fac8a771f5a8d33c4bc1b161c (by decide +kernel))))) (s 84 (s 128 (k 7 8 20 0x61be560afa74e60d3cb792c73cd217570b075fde6cf49d12f8531628806993a1f08b08c17256c11697e95a744e192db21abe28cd9839255c39d41296d9c2f2e5458289bc5f03a38c0294e76a98a0049fecfc98b61b742676498e792dd9e400499d0edde697b1586ca22563149a6e709a444348bd9e85180b2d5485cef629edb0926803785ce124d089698095a0c5a3022b6da598cab (by decide +kernel)) (s 130 (k 7 9 24 0x3d260144698ccb4b450a1d36943b0caf2a3498ac7057d985a5994931af92149225b14aa18c861b5d8b79851b432c24e7e7e6fb352610ae12b2ef5b631e97b36d7576dab6fbb019258130179e5067f2a9b5fedaa2d28c0033a29713628ec5134a4cc6c905dc05f0530f8958444d18c5174525a659da9bf1601d77220a50586d923b1cff66b596680d39105dccc5a48d3ad97478a9574aa03716310d1978049e902906726a7112b6a6f62767182c710322226385bb69c92888b5ca9e8502ac7871d9344e252880c3660c9255dc3654610598229b494d5bd2a8f67a5d96a36eb2de9421145dd67d4562666a3299b542ee4a6b4c36ad389edd2865a598d0b85bb350baa280db744af5f939ecb7c34b5dfc66496bbb3979d1fc765b7dcf923e4d84535ad60b245dd0b76f5bd69829092c8849a912548a7b89a500315f603148495124961ad026a4a024f62d30dab476257b49d0098aab1aa6a49af3d8bbb4b44dd3d95d8192580319332491188a032a924527ca51d9a40dae7d21116bb4a738293280c3a18d155b8d2574693688f7f3c8a3da267062ebbd24712c62257658052d2fcb (by decide +kernel)) (k 7 9 22 0x9c9100724009585afbcd9ec9225b6d81945e5695134ebeb2347191dd80ce06cd135449264bc1d86c1dbb5c068a00b9f3e899cd1d78057afb2a06c81340cc04901b854269c3b289ae4d8a29874267ec3ac068b389e505ecc1a5a16a4cc74a43686e1ed2f42b229365b2afd85ab5e6e136a69e4f0f5925704345e0b7925e639145225f66bcc180deac89a5b1e4a2cafd5d97964c12463b49127277ad779ba18d780b945c3bfeb266c3556154ac905dd2791093fa5e51eca7c70a3458695a143e687075913164baa30201cc26e2ee2150e69cd1405814d231ca810030f22734bcb6cb8a00dc59e4cb545043eb00c1368128093d803d648bb859b495ec7b0069724c3c8c64ce36e14d4d00491c8182b740063c0cb64444bdc68061861be4194c86166947a01824022170ecd7af65c3000c1662a62ebf14ba7d00c1ad362ccb (by decide +kernel)))) (s 79 (k 7 9 25 0x62f1cd91433d7e9247e9416568bb809e9f1432c89150450b4564fc4a57bdd448a032df18c36c30896b027aa6156df253b0d4c11e915986d3077aee327024cabc56aea2e6d2480582210245511f5b0f93a4a62d1105146957eca38e2051702257d2222a19c6ac293926108969113d1aa1cb3f151b647402283afeb8ce9715508886ab6fa98c039e4c01411e6408bb8c665a6595c105045a166f161383be16e8dcb5af969dfa40c2249b45e06e6f95065acd2ad6fb980c6e2575ddcb59bd97edb1d084a520b388b424a9129e96634c95069c2b7c0cdd66b52d00844d18951a530e5962b8cee6d371c3371572600c5219130ebc024cab42c9692dafca30641282298d9ba531411ccf49bc31180c6b50b37c2416d388b7d0d31bb28699694109362895f6965956937084597e49f0bee1aee4a30c29f902082c89d28c7810bf224aa22c16d393330e212d1d2a00bb921253760a74b0836e92d29988cab90c24b62f192d1057c00c41c8024c2eca57b0cb48202131bbbe5772d24f8180b8c5d930a1a7424dc6aa140074b21272681335195f888d067c5b83aeea8d067a6760f6ab0d6dae727a600e19c46edba38b2f4253b08852c6b08f8c4a72600c7024cebe1cacd18a8ac92bf2d91858d1314ce95a9d4a1c1b3794a75d0917a74a4cd2bc735daa06f6f12b8120b7cd8c564755f00824cebfac0b (by decide +kernel)) (k 7 9 20 0x24af2b24482cafa62e12c1498f423a0a6dca272debf080017e9b4c257726d4a5dc03a0e486614e1ad6cda004720022527995aa023d8456028c331c2407b0ce9c2226ec4a20a021422ea4f62833f0a0345c851662276b13d8c3cce50130b62ccbec917ea2b7825bcd68d21ebc22825dca50c6e7cb609861117c4f2d5e74309c7c4632cad500a08d469308a2945442ca950f2e0807894a63dcb13aec5c444636c80fd995793573410838b44a31637df2c80f31c913a1133669d00590eda16447bbe016a32bd1609b863cb10e030d99c620504780cbacc93029c4819a0d9e9d2c225307519581ae92c50423a4e8eaf6252c190df05598211e500cc29304927064c826e0a8b139cb24121bec945062fc6eb00f2a2f2c373823db04b5b8f2893d5fe4ab7b138a44cb164c5aca440feae0806a5926c370029eb95dcc28289c811580a04e23a184a74214474c51ec62e12ddc01b0c00d11e90e9f224c99da5770a529e70c080142b3becf4b15126150708a241dbc4949cf66e4c5f2d22b0c228286e6eb6f9a0060595759a0979d62d0421014ec6cdd3ce8835e825fab0194635268350f00f36885412fe003a693102823a044306590e4b (by decide +kernel))))))))) (s 97 (s 129 (s 100 (k 7 9 21 0xcac2c8a8b798d57000a9a4e49c304cc9499a49492b263b96d55050c317696194d485d2bf0e8c282a62b51336281a546a42c46c81a596442352f9912fac22550484ef4a9704ccf8d91041e98b32c0a9418f7d1078eb43ae10d6a25cfc321ac5a6590c088a3f0875cef251e16202e6f90f1ab02c24aecb8c88b2572d96a01860c61bd422324202a1441a03268a0c3806c9675144afc5ba38436ac57290b4e24492e351821b1624d07694a01ac5a4a0935cee4c342c442708430123120c76a3678a28f680baa0ae92216883872da03bed0aea92f3a4c8111691713960d37cdef540a013114101a654c2554aa803db6be1502b7be555256d47ac329cea384cb82a47069a803b50ea865bdd390d70546a6e461a94f94d98e3f2d8d4438063348b4ed443b0bc5b2cd21a35e155404032b0b692bb2d4b (by decide +kernel)) (s 128 (k 7 9 20 0x95a5a74e1ea4884a9f0010b1c51460c4621e56aa32c4419ab6ac29d52a7b6d811f6e1253491960eb1290230533a0c96db013435276a8d866d3bcf8030ac6e6cb11aab93a994b3c3c3e0031c6db024c5e0f862b40c86c2034f56b6434e720f4a0eb355044630c9b116932c802c16528b99d1b14755964b2449ccb263039ae50940b2c12ef738c83cd28aec5e0d4b95b044d4c491192c00b212317e6c62db2e2584ae87d048c4f5eb3f874ecd9613101371bb1f26189d8008659d2112aa420058c828c2be5120a404cd552ed6178456285220c4e43a74bb4f7b0206c05a1857234c87c1a38d097da42904d30b21ad7d102b41b3548d7563150d1996f49f0d2057317e674018a44f2307035f27181c9f2c8e1242584c462ea8338c61c2d37692b90e0eb127e3 (by decide +kernel)) (s 142 (k 7 9 25 0xcae308c0c6864794228e460b580ccac18d1a452a92c560950521a7004a532ecb59bac0218d66ee6ebeb3a967849d0070fb5c3589581c8d596caa01954f102829623b7ec92c82770943a300c19b64b23a13c93d553d4c60caac9200c39324971c093c00ba4e60d95e46bba61f8dda32e39b2078ba61a25cd8fc7ac72e2a9b0d3acc62d96004b0da79c26301b2e85569cecc930deaf2e5829c1e70a100c6a5f96cba4043acc9712a396c7a020d2e76950b2d14a9c0063348b48c49287a99390f0e9c50c212ea5c953cd20597e00183e2d36ad10278b3fade49d21e350e9ae4c695001d2d5a5ce3ad2025974b56b0849896637484f55c88b875c93a2e11596f91155f82d7125aec6b94e69033cbecd9eca14d2ef341e50f1616849acd5ae06311aa41af1c0794006e4d06796a3c9e6c356811e2e12624a5494a086bc5965acd10742a76479420296e40218d0b9cd03601115d947811f3dcec674726902b14853923948202158766830042e596697e75c29bc009a0787cc4c68f14b42c1bb7b07e3b148e815a5635b2b940907c4cd777e60311a35b460c8298a5d0d0040e4f425ef5ba9375aac793ad532bc080a5ac0874e269c756a4240048023c59173126bb4b7b64e58f186e7c212707815a4d2a187a8e16e1e297836c40e8759d3e395900f0f47942922929c4ac61b5ea28d56f8cb31a3069821da483022a4a880f300016ee863cc2d8b (by decide +kernel)) (s 72 (k 7 9 25 0x1f2f9b0c4cee96fb2315b6b8a7ba722085806ce911c468ac74665798db0d45bacf64b57d063286803f23a4650b682dcf800c316a7122ca51d068431dac3419651b891e85b931d9e4247434140c8926997a8720b742f6915458aa52ed5509b28ba6071a423a119046c30d2110ada7c1aa0c58b741b5525c0936aef3266528e485dedae1d7f0998402a6dd311a02ae9377ed34d12d6f621a5568af47554c1324331a93f49f1c8442184ba2a12c8427dac33a75353894ae3109419c80209300ea008050a85944418ed0155a2b96106b1821252408c16c28901402224106c5f8c53291a52ec7122708b4998055ce5169656ccd89350e646a624314359a3425742a11f80589a7c73f83a3531e1501345a0b341a5bca899a5596dae1243ccb8123005ed8032981e446d9304325b61286c05a64761d0c580662c42dc98ae25ef166ec2208023e583b3c74ba44e084a5d04984354086c5b2e6448443a10eab0ad948b5b1e886d2311690dabdad595661822d71018c498464b3562871964b759f6cae393f1e85b9d103a68cd222b8a2d6cb028a8e283d3f18bf264cb2d8744aae3861f2528e843f2ac0669da5678d4b (by decide +kernel)) (s 149 (k 7 9 21 0x3ed3252ee15554e67341eb0270c2f0c59b07faf51c51dc4a1a1fed1cd83c2cb80266334a91a5492ba9b041a44c16914ba020d5b0abc44a29854461c7a3c2d68a041e4730bc316e5e2d71890a291935393de8341b12b27cac1e23349b8e91185c226135888e95fad722547387b9a227c6148156bd30e421e18b519d315bc7523d62d1e0ae25c44adeb6c534170096069a5147eb47b8eed07414b8daaa5191f428b8843b89f0fe52d2bc2b2c92b4b06c4e0f12fae616254391c55100034c7215ac6a224246bc424e8c868461555b29708813456d7ecb89c4075b0ca6a92a814a309ae078b78cec511c70c86b8d3933a709134612124159f8b094a4023d61316d9566d3511290f72bd6c64ed2931291415e6a25da51723b9035078747daa34af0acbcadf2e4525f0569708f4d1489b573ca8b68c251c8e33513e4841e58762a98b78d44b6c1873d8809e17bb7c9a94aaa46dae63ed215a537225fb962354e0519669607588d16152561008d4a431d8c2deb24f909655d1c9446ddcac94be2f5742668f1bab0b23a180ae521424836acc854b0a90383a10ef024544aa5a2b61d3c05556596ad894b01a0db6c746aa2022324b422aa8ae54b6c041232fb3b455256289a958e74057d6a563d68cb2035260d52d3801ac5d12714b1c9d2100a2b154802bb21ae92aae5ceb802ae968b0ea8907550932ec3aa90d8a55463a556252cb3595ae15ec25811a93172350b8ba51027307692e3651a84544547462a82b51bf3 (by decide +kernel)) (k 7 9 21 0xfb6f8e4036a5944d43c2563e815bb47423cc9551156221241f0ee9d7ca2802a9884a52248352c56ed624423549b7aa722b0e9a22ce2583adaaa46093f183843cfc8d31212f11ebd1a5452aa00c495856b92a46e6ca5627209106f78832d33b90a6d635e1a827f4d15968b085dd5a58964f2a241a8f329c12a243950ad1212b165465813a48de4484950b9618586c3aaec8ce9283023e588325b98113002962121bc888052546009b8c2bbaaad0fb40b84d46ed44dc580430a962610118bfc9f12989c8e4837accbbce904591d32e6d1225270e8c79744c4420215769aaa20ac96ed16988c5e48ad0b18ac989e583ba241a8cd4f8d4b12c53e0d3ae1449621f0e881a8c988ab0b2a680278a14248deab15a62c586960837ad73a0a9a80653658044e303ae223049ee5439350d9f8cd4b814074e25340a546ac0512019435ded5154c5c34971d4b1a99584463528c2debb4a7309558444acf1bed0a7211e188c7da1230a0d3559b352df9d0 (by decide +kernel))))))) (s 141 (s 100 (k 7 8 22 0x19aa52ed991ac5a5624da69a45aea2831217fc7bea8405759d4a32314865a1b983ef09b583e63108e869862747c12e48c19003d6a4ea6990f90400e8c57b449718693314d388562049657f9f2c86fa74724c42351a0cd6e1131e94443b960650adae2257446ad43e19168d9dacaf21a6a1332cad77581410b5602837a6295a5e00acd71981c9e80308b86462deb21b40d295a0986147cb54927630d0c42e350e943d755a964b5ef1e1d1c1f0c8a2a8cf01a9a8c4ea645a486a45b236fc2966115894d413e895588526f3569a0015ec21f299854554b9621252c88c3b9a4db471f84a11600f3887f253d3268825dc61aabcc6e641936212623469a944019110643 (by decide +kernel)) (s 142 (k 7 9 22 0x3cf92494a88e491ae7e100527be29a7b30ab100d9e745c663d452a8638ea97a0027f8f56d91d29304c0365c9fe74c45235301a7a4ad4baad32b36a8a55581296bb0b69f1282969c91934556e6c3912ac8c8258049ab4d154c492583249296f592d86014690160468aa5e8f1b178a1410546a72c668821222a2501a012e6da4c965dc2d2c2b45a55987ac3325a2d3184eb4785170f8b43230622a7ad4b25a02c5e5d6bde04d62b0d9404b120528b90c42ab1abddb2f4035824ec25317e34670b5c87435e53910c5cc8259168bcf9d583c62ec44d00a3268978e9558a3c631aa68bc52c105ebafc7565f9d1a822a5b6ba6964b3c63e186541b2dfb42cf0f67a52f3835d56aaa4e48cd1a8cc252695c6d122f2aa6636897452393496dd93844aec69179695528b27aee3a4554c6b65a00796c666949655a2cc1e4161f6ca04a02cb7da0495d0f5c66cb0c80d46cbfc1cc047ab230436c996ad392272e368c9669843caa0d32f01f0e960aa8f7d9e625542d51361cd0301a3c614d06998db71aab30f4e188d4c8a240d466cf2f2af920d5082120a00f17add5c61971d400c58852788970157a334526c30a2dc3178f46dd32b086a0ebc89b4b84f0acf3d60392a93a29315bbc72633e940492585c5801eb41a6c12171295f998acdc7d9b7dc42a70da1c37cad7784e8988030f19576fd463d35ec17949b2003585548a30a2c18a2c7e5f8d7ced16452c4b019400634a2ab4545ab4b3d653470a2e98cde98b52eeb (by decide +kernel)) (s 149 (s 126 (k 7 8 19 0x4b4c714aa56c4a10e296057a0225867cd7ea3d8f1a2d185911000b395b74b242766746332c3080880d5818ce84b7afb245db2bca3c68c0e8598a786d86afc2cc41d302acb680c1ea6f29827d5141118c862b5dbdd138833874f92145e2e12012d878e36a9e44ce0b786665d98784b63ce845a90525a7629c4d7e1d765d8aed4b200bc3a3640afcf4a1741acc0920eab (by decide +kernel)) (k 7 9 27 0x5b7cea487832535c890b57844a43bc4b5a20e72fdc49418e164e167346445e503bc585b6878cc30e56ce6a9c2d524e62115cbc0b6cc2cf67048eb41accfee754cb3de4630a68857709360858c3210c530f20d8b958a297f49d4518932c401eb52cb690c526c564511b90f1d16b36cbd5b45950cc5aa4ff9d9f3d18a5b470442a4bf19cf7d960069d6764b813490c523de537c644fcff2e2ef420620457a2f1eb1a1064af1e881822f0fb799ce0389a4da52525b0d442912b4a067884da8631a8042c0da1a136a0e3527cd7bf0a86d3513602775b67081ca7af81110f8b9a61b5e8c214d7e25feb0d5fb320c92265b104e42834d79c1478350a1b1abb50d284ad5487fcec3b74824a29ad32da44f05b6f769129fc1a8a25759d56e43c242d1ebf3d38843b09735fa36ed1e9a56f5d93162a6dca86b5e8d8e119e069d0ecf021fdc786b15f8290eb30858c4adc998d5e10ec22bd0282906f360d20b184446750280148c3df4bd9c61b18984954c2a35005a11185264472baf1508584460871348893633c6c32af1598f419d034448305acc13bd319147a64b53cabf255f2e3a03c5865c6c9b65f2aecb304106a394d9e00c093d10eaa14ccab146e14537e62321c34484a501aa9fb9d861223d2b8b09e92ac45f0b36303a74005178f14ab6fc2bcb02a3a7acb36c4a3a3d078aca0a2cb5265b78fd0579978f76633a2fe31f6cc2f5ea2b06bc20cbd41d309bd45e2809a9435bf3548d25295e1528d2d8ac7e70565fcdea4179513f7a00352eab (by decide +kernel))) (s 72 (s 124 (k 7 8 23 0x95bad2dc686c221d58d7ae741e5f38bcacfc2123aca8526d94c425e351758208959660c87c04c1b3124a8500361f286bb559843aef4240160284bc6f34efee036455e528d065376873b698a855140662abcdbda8d815e3119a4f964359644ba2d2bc95850dfc8eb6fd144526bc22481a1a5a70868f5742ad85a7ce54742330191a12ebc823e1d0686106caa284822083e19178b4556074208825341a4185643 (by decide +kernel)) (k 7 9 27 0x169ba33118f4120bd885c0a355969c8072460378a051562952ed4b22e01258d4e50cd2142d49185585194087c45020d318e722656d2330acebb9a445054600869525121247ee00d1634b8913394bde424312bf5504bab8b2c0f2db46dd1b17b4cc9e2a90576a721085038d61506229710c37121069d3e4588c721195da609a8e35a300188002210b098644652b8df3b56c738f1c9d2c12f2c998c5ed32aeeb1da947001484bca8f3e2d2152c2266c463c81034a240dd1af5d89dc163b18ef44404daaa59e66216a4015499d244bb9397021716944c14805d365b85888b804b3cb443d4803501999296e94978c592dc0e9d7a456295a41999046558a85199628848d8ac7289aec4a516088c78d17843025a4c87c262f0829723696e063afb8a4aa74b47a3052ce66411857e39cc88489a2d90950457b8f0a1718795bf58bf9a25b101859b8cd5bd289e33ca909ba505188cb9417992328cd494420746a74a23c8e8347a525e4161033cf39560d048bc4a71dcdce680a635c5b51d6a921e4246385c8781b40184a11c5b27f8e7a3140015b2cc10dfeea2c92b0b485c067145a6594a7a5b610a5fdc788d96c5f915683 (by decide +kernel))) (s 156 (k 7 9 20 0x232a5cc8a404d2211d4e6f9c009fc12220846739125a3109699628a0b02190c72af43a25a4dd4b42225de20c8c461bede03c03bd26bb0467120da1e4f4a4e9c88c33aee6a54b149c3104a694c8231a0d92e41ae2793e646a55f22864a262c88a9ea386179d229392216a58ba48a512339cf9601eb51aa2c302d1e7f32e2d78a3146dcbcc3de2129c982e4f7d950fc90655a2c51eac363214d97c3e4b068d585bc7a310a77992a8f56dbb2a08335aeca2c2de0d017ac96b1251d593104ef424596617189e92946f96c48a32d61a0df9f0d526c323d2835318bb5a9ef504a644aa6550c00d803434196d8251425975a9331bd4e04fad8f5f99a0f06b09a55b40d72cbf77a70c6a152b01f64f80208d83c7a28c5686a5d56cb40517a087ace8b2822d52a014dd8218b549b2809237a2dc6c1e24f212a0c345c6282ac34156a3e50ea004198dca62b0230cb0c26d052eabc5422e295e568a42e293166c01b7b0aa41c36a900060c4ed7b24621d013fda74038823dc80a25c8a9d179991298b6105957e3 (by decide +kernel)) (k 7 9 24 0xf374c7d115559e7522663c620d0423721e45922157ba20e1c8479c6965c11834c461d975e87599dbc82d10f56309ce933aecab0d88cde823c6158cd62490511813578406894450c601439aa8d5c5256982857d8a051062362f1a897715c6fc63358924149a62984cd3ddb8567968208133650ad06a1013550a675a0d95e98ec50c29b8401e849c4cb46bbe5b7f1ba523aea29329a34440114d0799667113e6a431d974a2482981a95abc7b4c4cb85ac92f0a588d66dd10e202baadd4e8f45a0658ba4bd0582168a5b002111b2c7907a2b148152a3d87606823c62b4eacb585aef49cbb181043da8ea0490ac467aa44ac6608ce9e9e30ac11a79d48440450d415e8921a84032c329288b85f74c4925e1158f1b4c45e520eb71a94a46258867918d060bd198140a53f1621d7e2d0a584f4d542c8c62a44a0a3f006748349b2c1ae14d422ed4a5438b6a48296423aad7221680272f42085aad4c2206cbade949b00211054286c2114a004e2712aa48c8a007ac323c021108152162c01d2ebf22ac83bb4a43bd882b54ab00164285403c929e84ac3a2e940086bec13e0a317890fe315a446436ce25d29d6f40afc643408d415da92085916d5054619495b422e17b108ac6795afb40ae75bd11c2622531e02c8ab75d044f231d11069953cc31e843368280b51ab8a86d78d170ac8029306c590214624d0e9a8c5920debaaee9c1664 (by decide +kernel))))))) (s 123 (k 7 9 22 0x1b3e4e4a242c56239492298046e1254b2bf11177425a20c09e3125ca53886582d2ae72456cf1e79312854aacc3679eaae4f3e68832631339a0db678f3e425307393ccd141334a0160962131c9496394c865b01060b4c9f00dae442f1e7b12c11253066be2d6933294f7440b295e32e694b00589311864809111cfb20a74601174a4f96062c06ae27ad16af3bce73a8e0c9e7cd0d9a960412702a45a8b5d78ba62965405a2d504783045d21226140117436675436bb11330c8259647824e19432393419ab579048a2680432f07e04bc70628ce29532c017246bd593331d64a981afe26a197909189481011ebbdebd2e96433c82a02bac96c98514160aa9701c00a954bf2e685555a8d223aa60b04a4876837c20035a2a8f5df91427c199ce1717c1eb93e9a7e425bc2e683b2e55ef96172401026bd1a98424c43bee8f7e90b82247299352604092e0cd7beca29836a50db124c064d4bbce73862919aecebb4d2db49110093d305820c84c54b50450c200a5c2880939a0c5c190c22a619098200985c56302fc78b87867f2cb3f2299cba01379c1f24401c269b2d72701068cd722c66150ab33a809610f3a22b20ad30084cd18b4df34decf7159e890f3a9181f205f8c523c523ca9656f28410f019a0db03c1a5005f50270664ef7bd477f700812bc020d093a8c9a0ea82b (by decide +kernel)) (s 81 (s 125 (k 7 9 21 0x876bb1cebcb17c9878f144f7182800b199b4512b4caa8c5a0e92a059b4c427aa556a9a9ad79b2c68e06e85498a2ea0d36b8603355ae5414a394ad7718aa92af46216e546d268830205380561e554d56c0024f5e560ce404da294f1190c20da808f7a3a390a2686a44c00975a65435290c190872ac1e915f985d56f9d52e16447b455e5c5d1165e84f8e945618baa46a8eaea8986936d864fc70394989243c8c4afd6489541ed0865b4af71cad9243bb0a8c2128d57c985c7d530f1c0d9600da761d3ce3409b0c5821a80ac0bdcc0cad2350d1946d1295aa6a62526c3020cc01a00c580230532f738c1a355c63269c040518124d504bd42bd27e3ecf191aac08f68c9818410c590cc20cd709e864ae0f2a8342bdb4ac5e6b0ab48023a39280afab (by decide +kernel)) (k 7 9 20 0x6c90812e302b4f240b9a8dae1353864c192e3124f4df857d28959f97ce64ca3f3388b529596342c2b3c851161ece1920f442e8bc513d50a83466193d795321158eabc6a8848dc83138cc927a6fca5c2a14a178b189555ccb907923255a3cb95460460ec683d5667288c290043271312f2e8373ca64f0bcbd90a73975542080920901b7882dd86b4cb99a45907e0246132e1094ba8563b2c41e410bacd374141279a85c86678cc92494d8b14f9cc282da240dcc20f140f963d0492a834b278c29b931b679e480dee901572354f2c155570947b427caf39e24e8b92454a5f19678d94a9028c19c92ab54c90b22957f12c012a8274e5125188cbbca5e644a1d4ad93c4b68d1eaa8a3c44d00a3c65496c2c9d56190af610783f2e544313d19394417792322324300c53f9755866a82b25b073021aa463069520c73850cba4d5ec4a30a75a64615789cc3110d07d5d248979696abe391efba3a205e62913d0bbd158d63c07f2d70830744a6432ac3697118e3964bb3e89387cb10460cc982a0d12b8c7590305483448fb2c0c5250caaf872341934a56ad8aea92e344616022eab51be7059dc8159a888c902a10f5c422e2d161d5287a432b3b218b71a0c120a42620820c7504b22898b4a7891e94500abc0a00ce5168423a4a3050040674bc421c644a7f18bf2d9681389065631186b5c66b53b887a25019457c02283af1297f1011ebbcc0d20c3e242c5580562a028b688faa087934bf0b61b24bfd6caef545c623adda46783088bb1f8c0b (by decide +kernel))) (s 87 (s 126 (k 7 8 19 0x52a29865ecf6509681672d77528563162116905057da220859d0120b1ce4788aac1a32a9d48d4d066cc718d4c238aaee511b1486a555c1ac01112b15a812fc4c15550ee406c824bd4b15a61050027190db4ed6545188da03b9a8a420ddc2bc14da2a50037ad7294dbc1281c622b8740502d62128fb344a7e285a51c1b088095428e2a9d43a41c0ed409800fc6c92a8e516118f5c9521183a60087a582c34a98b4c4e95881bab062bdcacca523e19282ede2226d190075608d746291d1b06b4b80eaa32805bd63c21a74406c766108a069f20c000221933 (by decide +kernel)) (k 7 9 21 0x4ed04cd72228206ad4fefd447d5609c1e916c3d2e181e0cb07528abe415797b9162111f93e35219754826694c48a8f4a2d2412d2ad168f2b844a3aac0160ad35eb208790544ce5240d9a789792524588607821c4cc66e971788e6730556ea9588c064a95c0869fe4642a5a580605d0870553a29755b094e9f75b9f2ecf764c9d8504a135c0910b7c45cd10605daf021d963e96ea9c02fa89998ed7ce57d8ce6091778d090f2524359b4cda2d0a9420878894666e33211098177e894a0d14bbd8922a1cb122894c06952564cf182d21a160b416f1724c3b1be5832f309469b05e75180c21d280514c6685142004b50ee5095f4b261560e86a52e040b50b61a4d0057e320982021a2f541384065bd7f37ab8f70c425d2442984ccc95554971e741e10d2f12993a7d44afd264708ae10716740dad42afa8c1f9a7aa606d282a204cf69b259815c16dbe1e3320716b4e161e2f26b7c65c320174b952554920d08425040b8b9e242c2655a5352d8b04f012d2113540a61502649aff3f02a41a5f8d949100f18f0160fe3006743500b16297c14864f26c11d14a038e0952b0702927124ea29e65c17274f1a9129ca7445105707900e98296c3389146a407a527852ed587a5b1609da1134839b376b8d4f3a290884a2349896943c665c099a33 (by decide +kernel))) (s 69 (k 7 9 21 0x634b6401debab196312b3c6aafc48087af4c623f138559ac5180959f9c69a8c608a738880d20f058c2b0a0e5e9f9a70cc9ea30a12adb5c1e0d5908c064c47e20cd58924a5b58420c053e4c082b265aa10002bc324624838eca0b0b39ee548a9e997362c53a549d3f82d0418e36c178e034b465a64d19bf2f3a5e46388580c0a59657f54aa8723a10d21a12f1d9ba49091957ef035e58e5ca4a18541cb54b21961eb220970e4bdf879074f1a33a2f56286405a26195053c9a8469329d3f925c731b742a7bda9e3466844b01a943a991f8a7b5287afb9c0c64dd1230e003dfc7be0f04770e974a5d4a2cb02eb3a63ab16a802fb3d52c27f8de50b47a60953f123058204ac764097bca824fce882bf48f11887e9725c2d08e15c2a465e38663605853e4112d6c670282c5a2910b04807e0566435829803f25a94b2f30220a4b0a32b2e52a0c828c097e51857a967048298193131e22caa390c196b951e248a9a8568d19614fcf4bbcae4a855a310adba1534925629739aa1924a19e58a558c412c9586714887958ad00a5d0b40501d1e5846a52d16d8a20ad33e349bc4847c2210e0693745ed71a0cbc15349aa4a2b06492308ceeaf6a1050c096409728c841ab82c545628f5cb8642ac2a922484c3882bc605bd6c5a53 (by decide +kernel)) (k 7 8 20 0x22d7e5889a04206587d37b61b0c965e5badad516008c3018c4526cb02e06a330489490020b2aab6056092a3afe56bba969ea04e08151d77a5a7a9901307571663b5ab4467b415e864c98102b6278dae00b2df9a592e89291d4050a84c80fa8466a040450f7f67888615aa6ebecb0025252709a086a46613613000755933e532ce7558b2e543ba08438daa52205cd7374fc2e1b3ecee5e9f9b4d405e2982e24a3d0abd3b2c32047e716b347852466436af53d50eba30298711b047a5b2456dd0d6a5e143d40d7e10daf2141b384bd2ab266acc8f (by decide +kernel)))))))) (s 93 (s 102 (s 124 (k 7 9 21 0x1906b7878b24ca815bc4f05d001e80cd219c8752ccf30a9124f1304e7ca32e000c096c5b0362e5840360d341812f4cd5a58e1b3552dc84a2c064cc874ac7f1f84604541e93c714c821e1b09859b114fa0f3d72b6a4f3391151332e02d1e585ad1468fcd6690ab684577b09049e7cb24d398daa262c06a5c30109d4946c96417ad0d79c7d30986931944b045caa35157f0b296b265023f51160624c5ba4d8284f928b76169154165500a60ea634a0a829649421ad7e48921f228b4d67d2096aa9e9da814855ab07c7a18c870006833523f735984810522d5e9618ef307ca226ea46ceb6e9e2cfa1708a66bb18210d5896b82fd32378c5c0cecce04f006e368106a6928972d492696d702c6a34c922165903b884905b9073c1db445b869b7c02663cfeb (by decide +kernel)) (s 131 (s 129 (k 7 8 19 0x159e094299212471290503802d9a2d61fc249a9a916609a8084399b412b3114e3ada878ada81140a0d75a8221ccb24a4e12b2bec118c494a5c662d42bf12ac70ac4e29a98580d1516f2036a7eb21819e6087d47cf1ea6c8d7248c34893075f95c27263419964de08cca16e6440a46108298e4c60b187b842d593c5394633e4021c57db50a2fb5b95835da145a33303832c5382058465f04863027358ad25c943793fe29caf96da03f0f9e354f707c9add4c01119899051182c02082e624e0872206948bbc90e44290d45059ce70662c617a3 (by decide +kernel)) (k 7 9 20 0x1132e04c52716006ad61eb4c2dda840566b4cf266d7f228b4c3455668726170b063751bc4909ce22f915a3588d53912b18500705aa21cbaf5c8720b40571115d8a5fe395ce7a085a484af0584ccb06321c962925eae61c914032b8357d253105b5ab2be80492958d19167046f9da20299965b5e8b452007c31bac52b2039083e1891d590fd380a8698400e0852d199361aa5143e18822a0a0d7d00eb94a52b06703c05ab53124b48ad730407816ab5959f3ab21ba8edfa31199a542e648e04110424c39c0d5161519bd8100b46854660933e616a5a3419643fa043238c2ea34953971732481432f4be5438b0c924f92be49a48a71a342ea3040ca4333100bc328068a265a203998321276ad5d5dc1003cbd92181c3222dc022c9144198913b64230c8e24bb1b654a4ac5de911df5285637989356c329978085e8c1a34e3c9a7cee651368a6f1c94b566e993e8b2e2539adf337f0fa1a1123422d901401a1c2e0d68045df44b811c9188168bcd1fd610b3852bdd5e4849850a24855e60f46691ae9b04c3166052414580c06b9481bf0b8030494209ce03497081bc197c451835a3918535e6418204806659a704922d41a142641609492462126f5066d71a83f4d704bcca4a7d5a13 (by decide +kernel))) (s 119 (k 7 9 23 0x18eb1c936c90109678831e64b64704a9ab5bb524d495238393f5024dea91a61093825e624e808cce0c348807bfd795e0c6a1d26a6b386aa1352782ca2d50ad682420358f741a379011359966bf49a720a2a990732375bd427c77e7106e4c9825d78a439911cd60df95f41c912d489ad78c72e2d146c01623d41a6b1296a75b52507382727448cf47eae564da210d15909df2cc0b5c9e0430184a0dd98641cc986b6811632e0420b09950087492498f458975e3505295c5073206d428a61d9923469dfdc425acc82c1ac2b5271a0d92080bf2b40510756db7d4c83bc3119ced6225049b40ef59d4a09e492583693cdb6d0924a4e644c93256d9e6cb439d9388896b61e3a4fda45b59c535faa0bd91c8035993cce0b3119338128b30f6b2f827e2cc889a1504986a96610e48b5c8d56eac137215f579849b6b94178e3ab292ae8d4ee371105ae00570a2b78ed1e393084fac8195f5839e6bc86711903814e735cd21243814e2e6bb289084324e78b7a72498745a0d82123a4b827ca922724b0e148c7db957446290b39e6c9238324905950a95c573988ccd1d43cc1ad7d36784cd169130e890603 (by decide +kernel)) (s 134 (k 7 9 26 0x22d33e142a5612304750cee4c4a8754aadf9c54c13526a39c597f0201cd380385b0ed51ab488515926287c2e4150d200c4862f2e9e1d512913c43589209c9956aa8f5586425adf24258148a1d5f65a10258d0568ade420e4901d7901ad8720869b72a5b1ab08458507ead117da9f3b943eb74ed0297900f899ee402a614575b4aba0037c8f781a946c0e39392a618c4fbd404796c27c74b4fb9401ea506bcd9dc61981264cf964700a0874e9604668e8754e7055038034da422a86a602305840389c3e00fa9a998bee9a43823798edc181e3207428a7576b8c5209b95ba59be53c9eb69998c4c07d46312e324517e81e11e12a691ab42545e1535bedfac6baa548ff5dc7212ea0d4b058851c92aa613aa415601263364981a9eb6492a455069a354d3e2a4858b44f8487c0e64a60805603726290abce910a2b52fa4c8cdba08fe8492108598add38d503ad873cd56a145e414829e9231539d16ab45bc13916a1709ca7baf0c8a4ccd1d0872841f22d03282f8cb33864930d9eef46660c064c849bd15099a1c26f5ca201f10a649fc8a6535057d5d2c823b5106ee005e54d02691384cf809e3b67bad5086110933098641a27172140381ba60b28cc12e545ade40c23225714d112f347aab56b92b807139249eecca125c574b545dac4c122ea8ac6410102b262ac524989d5c343320958b42427c949b52b84968eade643a1592a68e0e4a60913823862f215dbd594d38b444bce2cc763 (by decide +kernel)) (s 116 (k 7 8 21 0x12a599a5801d026e2c82856ac1940a6c44536516f90efbb7496814f49ea02981c126934311d2b4a598fa5160b646f32c0919761d615cd63954b0da5be400f546b0be04925028e35594c0a7d3e84903686b528598bc9b3a2f4689703ce689c8d99f3e8084ce099a66f72a049afcc452a24a0a309be80936b866c451230faf14a115d82867d2350b22463c570309a5c123306b44ed3577930559ca164fe2500a65d272bdc1c93e841080ade7636a65a341a1641509015a4122e493530c9428b4d4d16d2d7e9afd94cc8a92c946b502649186d4c06598205a24d4ace6c65bcdd05824d86cc9c9f369abd1cf3 (by decide +kernel)) (k 7 9 22 0x2e5801dc95825602909b1a854fb459634b84692c0a1b0c9857cad432357d6166d23e145634f99a7245f671a2cc8867111e0917b08608498d07332c14c3e445f0f934a4bb48e214abb7f56395ac98ce112d621f3379099b15e57d2f0458c17680bb106b077328cbd2dc85b5abe8c252b6b1198bc22912362bb19930adf2db4c9c81582cde24e94c6a98acab11a6404729a6250205425f86c9f05301845248a3d2ce146115a9057d328f75282a0bcfa455e05ea474552444d5d8d2cc516f96609390d8608655288c2333aa6faeea90820359b1f9ce4f99455000845ab394940a3986b525ac818363978ac281b1995930477276cace0a0146ac49cad129351d65e3542092187d6eb379b1a805d8253ed603dfebc592aa2559e72fb49a582e755148f4bb1ab21c573cd0b64d830a52ac006a71a96b084794240341ad413478e5fd0005420a6ac2000e456a91a3613ec21500f14245e68cc9b64f98543445ec31b10115e007601180d4032615b67a985801a7fa810af2d0d1587cc2726e28a986390f98a12643064b28496c6cc93904855fd1864953f329c8243ac942fc649481cef75201e53e819270a421c8c624366396a494812150131cc50482752603b4c7a32c915c64a2569710c8efd05594b0df48b86bdf3a4dab1c8e46d4dead248ca90b4cc010c32c90d02431c573ce11bfe97cca306c2a0be1fa480bd815510de7c01aabf0f93c23c73b915c207faea698ca63db1cb42672ad8ec565f0382109abfa3490c0824e09933 (by decide +kernel))))))) (s 92 (s 106 (s 129 (k 7 8 21 0x7ac121e13541621c46ec42c064ccbb301972b19d0e0a8d4720ac242cd24cfb6e8b0c5c3ab6ce3080ba8d4e19b7f84cc14a81ce05c4209a632a41ad36ae49f6fd40729255e11c2ee1cd5166838cb911309a885aaa01613325b9472be2138926d2cf7d016140b48968c9d8cd768e0a86500987c23b6606d0f3e10ba3d5ca22de64842c1215aed322a38d19217301d3536b80c9707ccafc97635326735b936c9560a70640e02b334a6f1e6b2cf091c8a885996acde2472266dced442101350d6592524ee087da4742c2b6889e0e03364ad749c6336490b6a60e52e351d9d80a113598d9293c524805fc10ec6a6075c020cb0ac2d8b (by decide +kernel)) (k 7 9 22 0x1ca349201e221864b44ca391110169909385a57b50e6c15179a7e105744e9b147bed307c74c33482c76352c2f3fa92d57025f108326636a865c5845c7608d2d8b052a1202fd1092b82d8c2888c9a6446138d2c0b49adc307cb5afc72c3c9215621805f43cdb9a5c826643465e5c19430e84ac3ad0a2da979fa51e547c1223331b87d8e22e08d3c5254b9ce2c3504496c5bada2b074c5f43e12dc2150f864c4867e6d86f6b8a822c57e5a32090e8c659624cb8cc69e558288b12326659c04c813442f5fa2b3b90341566a6a9c6257b1d350b58c5b8c0b99bf41258227e3826f24f2513270969021e15450936e781bc443f9a49b0187e351539522f4b05ab4bb4a864c46a6a3176088c985735b0d92032490bf940e84ad324d5a34b3255cce96544cc16b822e2238d745a604130c8b74d743d4c9c8af616bc059223af38156a0fb4ab602aca2e383e494d6896ac2d59a2d2bc284898652239b335da642398d1c0876133241f9ac2e493576a9afd4f985d05e19533a234d1236ba8b09f5841cc956b9065058e546b11b0ca98141cf36c372a4d1c88899ae48a460b6d3235ac79ba60869848b6c222a733470a65451ce2c49ba48b49f88ab5c94332866f3079dc6ad2922a5b380938af2ccf2477d25a8650c524464df9a375bab1cfa85c5aa22cdb346eb6eb412d0b2d9259588d91a1c68ad656d0ca449510f31226468252405a4e219c590c131349338023015c94ab13d088b42e4921783819489aec683 (by decide +kernel))) (s 118 (k 7 9 21 0x39a1dca929c4b12106a1e20a9fbea91d79b40a45aa8f48495d09f161c0ac16e30c0b1048c48563741c5a1731a4c823d111c7ea84d66aa11d3d05212f9c5dad113dc29d8e1c993087f59cd864107b9a438542535a0d42132530ce78b44a1ad4a2d06b12cadd36018543c2e70fe919ae42a784c74d9ea2ae233950b6beb583df46507109f0405c82e2f0849fae2702151152091c3463dda941d36442dbc881454230b55a940e21601eff5aed23d0c21d838f0a4240e77afd4cbd12108413cd39511efa21cb4127935948b722f855c96e5644da2dce9da0d6b109a42c41804215148d1e272f563a78720f998de1b795050730b7135baeb09371ff4bc7e21172859130ac81420c201db3cd16cb218ec9ab3cf2464362c14f93df26c0d5657346e96a609e38f8a44d67543e9d261cf4109b73 (by decide +kernel)) (k 7 9 27 0x1068b028193261511b16898bc31b51c32c12dfd42277b4f9ac6a4043d89b2e00b780a04e51ce035109bd1ea0909f08b3d0eda226e44543385398f595c8a9a3cae5b0a8498c6e5642c6f1573e9945431b8da9aafc23952a69507991341f2458d91ee43b795c82da2a6b0d867a05c6a0b279ad3ed41c0910e1079bcda2270411fd65946312171ee2366b2c9110ccf21b3404805fa4f9a54561133cc590c6cb1710f72cb92c5326b31a0c131c721f21b9adb025ce6eb26b72c1b51d37bb0192c9142acac3e2118f35b447ca06341e8d368f26b090f5375875a4558195c62b0da2480b45a4c913cdac2421add2daa21e61317346371f0c32c972c29049a11a47a0e423644377a39753318d5f74e9f6a108ea86006ef74247246fb4d87c9107863f208636440310793069457b5f87cc87f5926f86c827e51353a8471e1d3ed36516106b72c89e29edc21df45419935af0690504fafa31711ad6e5110dcb5679099355a234c97c2221b96d18e5819d58219259cd151b983d2126cf6d03bdd5b8c52cd168b298520ab411cbd52a3ed7e66ca2e2218d6e30afd6d16a931594594e5bc239b35e50c2c23f23215359f1c0ad9a0d5f26f72f55bc68f520861449a122085cd125441c4004e3e2cd48961a48ec11208806b9483185231c998d7388465ed0aa22e39fc4232ba8bc2180d455a170f94461c6f5890b3c90a3184437135b172a0b4c98b24841d489e2105394237b93d0cbd71135c7e5157691cf2d3dcbe0f15855b5688af0f2790c21b968266e3a0dccab (by decide +kernel)))) (s 132 (s 86 (k 7 9 20 0x135a888bb4a915ad18b522370582430b44315ae94633088cb04b34230c3468d497c3bc30c4ae230f9c70c8d9c2b3303120e6416090d80b5c3141d0adbb947e00b5c1c32171887cd2b14ed0f63ee44012c3282d638b0438af95384545cf3dda343c011c2e311a6c31139d3820880086289ee8cc621672cc16e1895c075d4d6be0d56974cf0982cc69536bb8838c4b45c3104e38709048c2670019128b8480e67125f8c83db0c8d9a1311bbcda828e0d0586168433117a12ea2264b156b0d0a0e646ce146907226347346a598439a95b02610019cd222552d8e22e31d991503be1071e30302142f40e055802d52e3316b52888151c2667ce09b24d8e471b047cd0816950f9698196d202cdc6ca54361f0cb51b675a26302034cbc098e1a92bc5c9c46484c2806c962a24a81bbc6281c2b16f1e8e43e644d070ad269c2482226c1c788b334e17384121385b7fd12212ce062c3d189387dc48235e13384d012211c0d52db0f8140b5086c161d6c256da64208c816e81a0eab (by decide +kernel)) (s 106 (k 7 9 19 0x3a8895ac514c08c5a42220815a2cc020a8a98e52bed04331187b40ac65535c970943e59c004009b6a01ab0935e85e2574cf05a58c880b5a3263b599602843513347186c3a4caae107895c47c2cb01e153aa57601a33024cc11710b700bb5bc4ac20d3987c6ae09a0d62602cb055c9b9b0392475699a223ab56e59eae78789b2444e302c76957de1b3021664eaec9a3044b55d8421333411712355e7192b01c2a6057401a339e7db75935c8b193cc2be39c2841ad4e011b0ab405192dbacc0a6e66911639e3521649466f30653cc7254e20ad8b99b67624e6f7a02470ab5ab6e13321e2b3043139115c1b026811138bdc3cc48e44a4e6ab0b51155281b0eb665642b62c1ea5ce496b2cde76d903b9d5b0d6a0221abce041b01cd2a8ed82e2b4ce398940321a2dee2160d4d1af0369b8598dbcea14730a06f3d06421913b1a0dca106631213044b3216ab6d97208f99b20224eb19c1558844d5243c2c1665b20aa82c96390d8e39e683 (by decide +kernel)) (k 7 9 23 0x22c05e0b089b8379ed8221662533444246ac60b168cbd112914b7004422c61a909099ad8279942f359cb1045e5e6ca19088a9e9241beab5cd06aacc5796644378b08883acb51de5400f4629be888ba4c721b08800c3521341a0099247024342ca222e8372c2b3db4049040a42e2c55ac0d254dc956d7e5a1518394ada2ea98b2a1acd367360710b30ab5c93492188621112b0a932245504e4b18e9da2a4b128894e09412b08997000d09309cb46709e5d249393196c4e644748c84b646855a69800ec68332cd438d454230556e940179241c9e51377448d39e7901bbc10d97c42c921c4a5822e540a22ccc070abc6b9c06d2d71336e6cbc4b78920612b1a6d8616193263172a54ac26086acb201788b57f08bbfcb8d54b1b1664be492ab0afaa56a916e90f9a358885639e1862ccb34970ca888bef7c23639fac127ad7e69c796b71a5955810d0d3abc7693c825527d63a582360f2db2d615bdea89245c08f980c134ed08ac609eae8a0b8b6a4190d13543425f46e8238d00e12e0cb46d54330190d438589324e1e34666801a13e2bce01a01c55545ca24abe56c4f3c2c174350063df2a8b9258018666109b172b80a85960eaab8846ab70e1c3a02db2e705a742ca0543e68c0b3254923e08ea6b84247089aad9a7e195802e223dc34d75662738ef3434710921816160341b2dea150aa533588d2a864d15844daaf347ad4d0d0062348bb528dc3c48558060483467c3 (by decide +kernel)))) (s 127 (s 129 (k 7 9 23 0xd261885cc553e69a2a9e5921b83a622508817c9190904bb584d0ba1649f15e21bc803c01406b520ae726361bac314201d7d66c1212e0e0e0f00e6c1638afcb5b0c1164e6a82c3185ee45c4a030393901092a7a187240a43b298c6211113415732db988d717cc0443b5b844b509ba3884b81acd941cbbdae5844422218571b48b8b236e0ce9d4688bad50de30feb3da89de75472c611894352d36fa706f3e8c106e090a99ed22e55c87d3b38ad0b05e9280cd6d251cbba50b3cd1a8d200d8a5fa80b1022b65a45a9b2c757ce1054048256792ccb34d0063d2de244e1561364ffa33e68246a960d4042522a6e68ced4c45311158954e726761af4e14beb65a97dbe52a6056455412d55f695633d0b87f1198b317a858159a539345232c055a0703a228ad76bf059807f553a163b5bfd412895493bd8faed5d729d011a35857eb6d9aac327148e8ab7d408ad86a912683aa (by decide +kernel)) (s 134 (k 7 8 19 0xddbc46c3e0f75582f0ad73142c2f1657b4593e98475bc3088987eb80ab403262c49daf46a698fa611212c7c333a3622c00acc95bed711b5df0e6131e654cde0f3dc8255f43c223166505c2d930a983c622f08bd2d93422f2a3645058624a86a736244ab08f1264ce56912bb5d148049229413b8b0537ba29999200d88bc2396d3e297c9d201312cb214130292732e23053c138a515c9709fae0a58a05b44e68cb54e703a8ae198adb5c2cb5eb138630d2670445b2ddcb55d3ab8a2aa84b541a3e797b2716534ae66e468ae4554625922896e3350ab61e4f8a9c434bc2180e805763 (by decide +kernel)) (s 124 (k 7 7 19 0x1135db91ebb31ec193ac129a6d495a5c6cba463ecf2443061970ab4ec5db95912ebc2bd087404817cd1e8b90a5c4270b448c7267f58224a167826389017cb61e88b84127c427d8660eb0df00160f1324889b97188f98506bebe1fa9d3b36be1417ad31792422ed37c7a054158d123ce1616b99bf7cd2b1b8c44cd4b (by decide +kernel)) (s 119 (k 7 8 21 0x92449400748a046128862a57a6116f0c2d106a0f32206d309c2dad4de8800cd8191e5766a111882c13a5bd085994ce11070483de56399b099b0cb98a2414a67d3802226516ee78501b0ed6af341b28272a98b6798f54925ad8b064ac41ee4089386c24c95526ac803a1c4c4dc31a977b519f4549cfd101ee0392c5bcd28c64ac4b7b0d3a02be004a7832270d540106e71110498a482cb2427a9db9ad82ae25710d6890f36a00eb324166b582f51121275a6d5e031cfbc16f24ba2950d70dc2af244a5e00c96b83444d874ae7f5292f2a875834a615ba6484827ed006b1761d82b6c447263c19ea2412e492b9308938c32ae92601bc724aa18c05b3591139a18edcccb (by decide +kernel)) (s 99 (k 7 8 21 0x1255815898e96a52c74a3c809b76b91386ac4b4ff24291c79853434240bc8ac6cb6048b5a16ca2406f985f48e4d0f049b4e5cd34817c904da1b3560b83c01a963b70e85249b4c715aaa1196394a2ad1982b5008e4df17baede40fb8d153eb1231d13bc9a21fa5242c461032d94485593395d2b1ac1e01c694f0635752509266b52571e5812456bb538f4264722f7ae4c1fc494031afac0b (by decide +kernel)) (s 149 (k 7 9 21 0x494e402bf005564780af0a8a5a33e83383870aac8ac328ddc9c5015b036a29c0f10bd4ef00bfa04a30836f3e8ca0b14c57d1970a043e2e69ba7381b7a925d514ac22195aed2b8ad92328a5e5931e2710a369d7d4d22f161b389e9290b4d82c3a1ae03c01f4a5e2e5e94e301b40e9c057816b12e5380c50d480be0702919f34003c5d049ab5a9665359275cb894f222ac67220b0d6a52168223246f7509f4314ac37138cab0054459a43ce8005643fa6e65b6cb096b1c8a9f4a7ef068585b469154bde1561464eb44a4834542c53c28c8b6b529ecb24b0dc228e444022bce315bb5422b068b3415970cb69ab31cab0c551a9ef84c0e2fa0bcc887059a4cb87a81050023a96e59932fac79e13165b7d768c8a889bbde909ff7f97943098b16273945924827ee44a0bc04911790cf76e04600523a9a1e0a788e887402bda763 (by decide +kernel)) (k 7 8 20 0x16c26f85ca635087679888ce180c9d6e325995dc5a1dac7267cc32be7d614a4037c9c48467123ae0024270a7b7355f259e62090ab350959f5e9c900f75f23b0488598c115fa4b9816bc8a7891d786348cc53240a1525081961535da46f221710af860d68f048d407b7301abcb0d84c7bad6e66086eb4aac5a40b64c70084919f0c175bac4a237c1b82a60bce56218dd4c6af2f735157111e3b83d5dc2ae24e1ca4935a5362d1448e8144b02d2b76a9adb9a96ea3c53d18842912702a78b812b873691403d69d20209898119911d285a56235bbc1614905225cac9358a7e91292bc52bf4111214881cf098b85b6321c570ea50bd4e51ed1bef824128a9ae09eb823332e4b (by decide +kernel)))))))) (s 87 (s 106 (k 7 7 16 0x72741423fd605da4401834085619749ba792e42251035b3e1845aec81d48ae60ab0ab1e90a561964362dd7e8e7c0ebf40747815864c891680d03364f32088163218168c1cf1002efd474604ac01651d3c43c3a319c2a2d0576b293211781d407a324951a5c4903670e01664d4d888683 (by decide +kernel)) (k 7 9 22 0x1b00c1141610e95204031e42b7314c57fe66d5a6afa77088620b8805acb76a317cc6016f5b252884458d8d466351d064018626300b45b5dca94c998ab58d684c33847c0e3141470e6f166439ab461a8068339b43f887aac2bdc829b25825b99240e71ac7874238bf4d0a621c6b4e1403488943484cc5a428f5d500c1ba2174e3163300de54dcccb11aac22e6c3e064c257aa35aa8e60423648f887be016b23bd8c73cdda855a485b0d73e150d814960f3d0036a45a45c007308f874936c6aba7870c83ccc3256a050623e556d5b582d5ad3cc81c3a22f2c11a4c719f2a8052e53f1ce01a8787c8105d4d04c2adb990cf6a177a2a6541a33457a2a1b1285414ace87aaa45998301a5404e73e407ae2f098b39ad43c1295366d401a85cf92acc3e116a083e2df9844216f98cc14138134c0d5009bc5d31f9a5e1612c55615de58a815f0a522b933123a49b612f261139fb9000b01a07c9198c461ce84c1265f084c73c64e80840510e8556dcd9384a1851c466a5a3137f8e70085e5bb1da84ac0702b85a964e60f7b1047c96ec5c224448475da7e1f0af30d182dc99994274248c0799acae61282d663558a251ce02180c3e1002c1240c87b853550ee9c5ab04c6a61000893bac1e173984cc0ca84c0883538da8737e8d44c05b4cfa3ed21a1168a83cc0872c008729590b180d0649de2fa0f21fa171e9c00f04043d8d600e520c7b8d2d614aafeb (by decide +kernel))) (s 142 (s 77 (k 7 8 16 0x8cb521154b06858299e25eb5d58f1d43805145a1e1d0dee30bf463546a149e552a9eb4509a82cf2313a42b0a6224aadab135a2798d665925f92c2bddca1042a0f27bb2608e3580f2ab4552634c8f0c493173cc330c1edc4b219d88780580db305e7954b415ca589ef3492e92c218029ace8788cd4b94994de04e1926a453cd56cb02992678e1f884dd4c0160304ed624e19a4e82937891136702c120c824a038f0c75091920c388c935368c93325247241810927998d42d13b5642260f4120a2240b1270e2b (by decide +kernel)) (k 7 9 21 0x3a5a9bbcdf2c1c85472a9bbb65c74324e9dc1ed8adad0149ac063c756ab618700799052a968141a0d0a181a0f3e1c2b157e225beaf65a94c56bb1a8144a6214d4b381607827f5ca50f9292557a608d895f50452de257b05c02d03a609abe9015051199ad9f88c5da4c05385522d00544db05a0d6b7af53a38384cb5180234c56c5ca5aa56098518a2b4216d36801255500f95146c852203b5313d3942b9771a805e0dc20508b4b0035287f5a0e799ad1bc7894dc0019aad0800b2bebd0906f3e0f002aade5586f4270589d24f0aa8156b085864ab01769120de7c02018a94323d6e58502bdcd9106801085d6b45c9060473433618b3e4f2aa06a7097586a1f00b648b00849c8483fbe843b08e70083966d35996c1ee0484242e05355a84947a125e894c49df0567a798710b892b12391b3bda035a9c413b0c679df176cb301d72d884735cb889460f46238e09fd68b3c4665155edcae24aec1f002ad00d404f588dc269e745535ca4c8b4c76e586488b0c5824aa79e8d93c5ac4a2a95bac1e00fe906c9e3c19bc5a0e33113636ae9a4bab96c705432309e704d4b71a02b9f799078c99acd224c0f34990687c960720847d3163b489ca086caefa1480f9e7590255bd4245a63b488a89c82ea313dd8874ccb1b1501241c5703 (by decide +kernel))) (s 77 (s 152 (k 7 9 22 0x465385482d2bced18b610c5a4aebc1363aa8c8c62a4379e2d20da62d3f32b5998c78077249a45d1bb90063850e848d900e30285d7cbe939725ab20226981e33cc960d620e0898120c148331044d2180475bc450e111066369a2d9c10b02c308769a05cf00eac3aaaf878b13b00ed424b9fa886d7089aa6b59841e7318691412d58f9342694c5a710128c6872a00e79cacf72ae04d43a92467541452dd54fe61536884de62809258ab54faad1608d4ab297b442a994ab52cd40ae4b07b15652ea8809ef73dc8e3b0a8a798f72f4221ed0c6a2a4d6131e00db38416f635aac070c6ad2b308959d754e389a7455959550317e8b7c308f12740403a1e20d5843461130ae56a9c9d58a8c1255181665c92627ab1e8c3a424d0b7661149189e61c55ac7853a5ee611c0d1a88b57452b96654d282a1692a0518416510c0f0b90499841c10cb45803b5c470f8fc266870a49010f0cab21c5a0158dee1370045c132d061484b924b3e257234c16e71dcd26312b6b4ffa191d05e69b0e0c63838b761e0a1968047d2498b14b518b049b0d484e107093ad76c71a8fc219337502e6b6c90820280140382e20326e3cac8165c0a4d704e2b (by decide +kernel)) (k 7 8 25 0xa0d9a6ad021f6891c356b1c855808aaaad69516e70546a31e81e01e04ab968321828112441527bfd256bb30b0ecaac780352f32d5ca937a33da39ab790101c63e64a908d00e74ac7e11341d2d10ec563124a1224419577b4a88c7a6160c78ab36a5805ba984381eabe1ca91621b4f48c3a8135d86a1d88b461875dd04e10ebb5039300868e90763c572683488b7e12382375802278ecaac2bc628e430541c41a8441c2f10481461893cd5698e12b0c924f2f904018555665829912dc561933549832b029b124d5cca79ca4492504dc88cd32ab483e65635883428cb18c0a98d089bacf0c88b89086d5934840cc20db690eb5e81c7935f0801405d8d6be480305652d41240463096352e2b (by decide +kernel))) (k 7 9 24 0x212d4d0996e6d9d03422351060b6a81b0da0c016e3dac4db1a6f57ba030a9086baac641013edb64d5826fc5843e412000641e112b2235bc09cbdccde8088adcab424c250d990c2b463af1ed467049738838548cd2937cb06894c2de94b0adc2bb1b37d8d005b41c62150f92c6e66b60b350a9ad6386e0f006a5a2044016d7003d1c0d0d9ba58f04ce690de570286845ce699726310c4d1c7895259c505cb735078055c01a0d16bd098e3498039e42439c8249e74dd657000d0d9f118ea2ad82623aafeb759bcd8212824fa70c79e137e2208946fbb582966421d4705584d2a1a11c870909bb102b0458acd61738ac4de6cfadee6435a6b54936ef39a6441da25b01184d3e0938b40ede2b190d06bb66f20dddb6e8407c1a00dd448434878c2d8e3eb02e2b (by decide +kernel))))))))) (s 129 (s 77 (s 131 (s 142 (k 7 8 23 0xeb793a753300392909208eef4ecb164d6a0876c0ebed44bf8dd4b8e324973a809a9c84b80d3254d4ab2f5caf0f0768901ac4ac25bf639c025c37982dc09416f969a9ce235a809f803dcb002f189395ba5c47657e5a1d040d45183e3acd6ccda25de3875cc326791a634f66031ab8b997e0c6f56b44a800a2b4b87974e58ec8877e344403004814a960201bef854e1158276bc84b9d204501382978c32d480e80515c033e0094b6640018d31cee4ca39a0a823706198846971a1ab02057ad1e24808c1f14604c9ae08740b7c83c4810cb1335be40b31c34c951c16f5cb003452e86fb46bccd720a9aa004dc2648b5901147198a026af34e0018e18f3 (by decide +kernel)) (s 132 (k 7 7 18 0x10e803a83e3b0c0f22bd769caa809a228c8c101e5875be557f0c3f04735e6617241a130103c01543424ebb5c478e0749b1541a4e72a9c8469a14b92f8c46cc328a3c9104ecc211483eaf1ea9a100117893e785909232c78c0b (by decide +kernel)) (k 7 9 23 0xd4ea5c3d596e1bb1176053c6790a215f643c54d702e759709444350a08b0600adf5570d1aa20f48a1d18c0080660332cd65501553ab52c330b6df3f00878a79001910094b408092df137ba5538c2b85ac059347421afc22106a6680486b40193474b7d54a42128d5aadffa4a44bbfe6cc7221d33448d499a95bca1b510eb2d1062d555767ada60e40414eacd2052de01310912164e248ec02763f18970b5f9d4f404a7824c5570d940998d476fd54a5c1a08c8013845739122acb50b5d9b1c958f6fa480baa8cdbeb5fcad6a4c311f578fcba51a667888911e13fee29625be9265a5c5a5e543116883aef8b344f9ea8ac8a51a525ac11d9679ba45011028260aed214d0484763d4ed306b80a697250535a32ae89ea342910e155f0d068ef4348ae165a5a118c5225e5c46062ab52e46108599258394d359b4151caa7918c4c097995a78cd38814422e623ead49c4d6c8906ff0f5c085031a96a7000e565d54c21e59e6db59689a1201316699d3cb8d496352246b21c347964a63b06ff2c88c3acf7344d18f16b5f85cb7de3aff2e16680988f5334610709b2708f02e7a2a80ccd6cb4d0422408d92044566f9dbf2801d1c869a2513843a0fe567d91a7acdf242a999e435dca69f9ed384c1789aa60d0f947b7c95c4db2d540cea223e7c9010c455312ccb (by decide +kernel)))) (s 124 (k 7 8 22 0x65ac018eb54a0c9a2f0c16b01d2bf30ec4b00c32d5b13706741a0630c36f0ecb5049c145c1418c86a778e09792564e86946aa881f0b2eb367a9649a114ca3d7812172c944c3f022800329a08906fe189510c6d12cf8ce001f12c85cea52cc6e53067136984475c3a819eb678d1e832e3800fa94b31f96c996150af0d36f26d6fa9374e0632e7a9511033c4d508003ea15ebf8785a9209344a964cc46d053e07e6c103650d10424518abf288a98a10da81e558f18edf1c390134b99453f0a103c0a8920781da55b8775e0c546bed4344aac5a22266c445b259760787ceafd55854a03c20a53588fd41796c303387014490544fe33a68f930f390d024f95486b94070cf3a4d2c3cd36a48a3b2c0b0a (by decide +kernel)) (s 138 (s 142 (k 7 7 16 0x24dd04839eab798df6e852383224857234bdd3978bcdd0d91594764936da240e0338512cd121b368236e806534078dc2d625a13253aca18d76650480cc113f8f03ab457ed5aecee848e16b24dbe2e092bf62c93aec37a7149a915f96db6c78d1745c076b985a1a6c8d9f8b10452f84af503c06b0782d3528ac0b (by decide +kernel)) (s 132 (k 7 7 14 0x1a9adc6225a80e53c3078934210b4b88084d7e35add6c8ca6f808ccc32d43cde243115ca88c56891d1d85c9a6d10a0349cc17671ee9d4e98689365a24b4439d2c597e31a02d106c90605f9c601fe32063ab (by decide +kernel)) (s 127 (k 7 6 15 0x13912427610ba222730faec8a43d96a0fcae938412bc3e896b30db494be85ad01a91041a14504baba4d0d629453b1c8840cc7ae8d210f174a5d4e16b (by decide +kernel)) (k 7 9 25 0x9be783953885a9c40206b52da64cd7242b3264f0119d3a5d1040a2ce862d8e15e1bdfb8707f69f049c32d19ba502d215050420b3bcdad1edc228b41e6962339a2ddc15130385ca08188b5853ab89250fe273cc9e4470361a85cb86c3a131d980e94e802b85c1bf4352d5e478d475a11bc1350e88248b5a5c0263b10ab3ab49c2e771a924238add327ad3590096e8ed6e9f6b4aa068599e1dd6294e08967076765d8760472484982d112540396db58409687329e9eec31c224d2f6da4b14285883bcd932bb31608208598eafd5689823fbc240465cb06ef4220b2ce8c49c857b44c102cc48896a42eca43b881c4e0565c039138013b319a8ad5f8824dacda24b3c17f13f997309e93915f681712bbba138e0894210045c767c4b2c76ed4d38e09474e2073f182d73d680a37d07a45d2e265039e36522615f0d0e156f38b104b3686889c2cb2e7a9b2811208f48cc4875fa8901804e4b35095db800e72c40a42657aece32218f33045cd3d1b8840e906663497793f85c3a69f6f8450622733104121960a9752728ced59f8c1278ccbab12c768d0780bc3c2559f94acef021041201784a21c3c01990edf0945c76413ab4e77942e124d3c18a44b14b7c9c81e361b94808752827822453ab1182d16f4b95dd965c04033fcc970c678821d25697eaec260177932e94b9d5c57ab45bdbe064a6ef627f2f3455beafc9ccb9ab479006a2819c1d9ead82625fe7024923f099c42e5be3ad934138348076d37f1aed72dc173ab5afcb (by decide +kernel))))) (s 68 (s 106 (k 7 9 28 0x12932e1bc2c83833439c2388dca8829302751908d125b9a80c1a225cac591d612b2a4cca886b021e697b9c15f0809076905a067563c3601206d923ea98c809504d4b8df041be4f9c098a46c31c2d4f159b23a5f07f6114b19e1a814304b8b70d0499455c832499917634af2b078556424827195e1a84369498cd3a02685ba4c1af0cd8999a6a78e0ec0191e953402ff29c32e03c0e17159608b4ade1a411e8f0043cf1249ae4eac59390dfa2488482ea31c0d8043241fe76887e3c52d061980436216fb586f50d184acf83c027e76838743e10fc6984e1e8006c02c4983948f38291c00d04dcc988813337a176a63808d382bc0059091397fb6b418c1f2bb3fbb8427cdd69a0934211d66c4e0f019a0f26ac74a1c621d10acb02e4719aec27b8ed761aca173ab079b698345aafc3c2ad3295e5cf827821e53288cba1b61abb1167439ca021d0f83ce0a46391b75c0b04c8fcb (by decide +kernel)) (s 81 (k 7 6 12 0x130595292bde829aa7be7332a520cf8016071d250297a29642e80664be525a00bc00359b470e57069cc59a63ca8ab980060c43a29475400b0057490e09056032fab (by decide +kernel)) (s 76 (k 7 7 18 0x92fcca13c8960f0088464a92c8cef20bae7514d9241116b1e00acbf4a1e5854b3f946a413119350432fa9964193b28b4498c83f372ec6bf2cf4e79d490b21181545240cc09cf22acc5cd0230458934b32b1fee909ea443a30ab01852c825655d52ea9045a8411b00bc101a72ab4b204831aba28f903302b2cec2ac0b54495e57c3 (by decide +kernel)) (k 7 9 22 0x95ca7a4a426652d73448f348b79549018a008c8c75133bdae232a49534641ceadf3634aa69a44cd4baa88cbc6fcd723424e9517f0a8877e7d5022dc55b2b41b39a81635073148980454b5a94a5202935ca7c38ef900c3f31e2338c9952c71f8444c90049c81eb40696335a0fc46e1455228b94dd79484065f8c26927ce34a545986552484a0a1973596f78f02fbcaa023c05c7364102b2b329a1e7d4e5c6432a5991f24290a9c1424d21c578970dfb46c0a32308c02e0e3f52a34950825db902da5104bb05b84ceb56511289e59c02a479197e321a95a33a63902d5f2b1448202d78dc527c495802c3a30c33387336e948e9441fcb3440128995e1dc3e6986043120a442cd332ed54e656fd91916ae0e6492d38da02248de022958fca89f8c72e4a454e679c8bab85a10393448175956acc56f8606856f9282a60444cb009e047291a312371235a9c44679cd704923139242acc38bacf334464932d1bcc48964d6d028e58ad2a312bc4d4665bf3d50222c06347299a5d6d1d3188c6a524cb45ae02ad470bb4ca3a310394cda7e21f0afcd24672c25a64b2080b85422a0e311f88385d1f9613c6cb4a8288c5a024c2d3c0508ff44d397b6871df081ce192c2d43f102b07e5496270d231a714b4aecb (by decide +kernel))))) (s 54 (s 145 (k 7 8 18 0x1ca80080c7cc1059fc916a4cd2161dea4d46af9e49a4a44e40118ac10120e16e91449ec3507c41120cb3c814733375fc11f4d42968cc802d0250ca103e39d92344a20a32b527cbe6eba16c46da94c402c83bdc73d889cc212eca11d8d81a978e12a1908226158e429148085220e4603cc89640cd705d10900580f56023791ba40c11e00a84a842ef234820e2700bf041ea817c2701e00513402d4a2bc5a3eef533c84425a942c6888000900462f8464529011d24450230ad11a1600918234a2eb85d745821e4730693479a5a0ecb (by decide +kernel)) (k 7 9 22 0xccf015b4cc51182d0aec838459716ffc8ad11b4f59452604201b789940a11e040aedfbc4660b328a40e0122b42c1456387c4666cd2721e2cde09565c24684dca984b20e25708ae96e80a596bcd75c08222def3108a5260341d9f488810f2e3b05884e10f00175ee859245aee3b8b37a161c8ae16a0b5d055e24875a334e6a407011c8cd4287884aa1494995211bb3150b8ac04d00b3cbb069668108f21f2cca0db758d704ca9c3975342a0d7041d965366a59c194b7070a8844180c09f389ee1b008f5e10b0e7f0e9926c0005b31682b7ce83a43e88038206ca528e08368001715e0cf2a4bdaf5b5890ae23c604a672f872d6b25d6aa49c1613349ce04f47788e4ad3b138aa0587069c9e1c83bc19fc11e34664420cb800919449597d00218d4be838d48520c520e58d11f8d122615b6518220f8c026082cbdc48da065a741924116f90eec9661e46d70ca98ae7ed4b02b808f5daa08cca923c7c9f21087e3913b2c36cb20080243c6784b3c151c0160d10678da1e0d00b04d32880560365227095a1cb7d4c42413110713419d9e0469a07f14208084420230ab7ed1e75b4e3c9e4411041623332c4b (by decide +kernel))) (s 71 (l0 0 (by decide +kernel)) (s 145 (s 40 (k 7 9 22 0x16c816173aae9cb480854c20f089c9021822b2cd5d80b658f93e550994106f4631dbb55943dd0b7ae1336b01f346ec9a08f5500b24845d3d233475941c237915db05d2514db2f98d21da54041bd00d49f0d925d14bd1110e9d28c22284bcaf413298ad221d3b384a812217064926899b2b4d16656bcdd48301c8d1e21eb5831502e133404d66ed3b1401088230ae3377f520aa5d690743444020506d7a2248466d3540df0594826510fef7010882332f95d85480b4640c12e09e201368196594d766d0300868036da07931690010c82b1cbb329424f6dae341510b020e74808b44e2d20e402c1650d1d895200b46759bfc845480043573c88c4024012db2a00f2a48c6ba5492012eb6b0623f1caa8d220329088931dba5a4025d60c01074af1724491c6900038302f86f971c26ac8882c5a3125e113d4a3c1502a48344cf554690852601dba1c60f054c16cd650131a42e16dbea3c6845e4ca49f091a4121604312a44d208e4404675993d73949ab7d242e08aa0d644300b508b4213920c40f86952d423035838c98920b039a4657c71c009a0fd5d9eb35834c897b2e0c4eada85566d15e719e707e66ba7319c16d28e47cb057cd6031c49380501302e2b11a20082bc22ade081454264726f64e8c69334997434f182deadcb99bac4e0f07f75611178493c1506980e28a6a1d68c014508d522811852b7b2d4b (by decide +kernel)) (k 7 9 22 0x293380d5d21c19d50c140526928454a823e4871cd3f072f5f518fc565931c1af086346f214209c641d821e10cad1456008f28c89984f1c649845ac1a8034a22bc3c52c2bc4e96520828d33597332801814a504e3f54a9a7e0d209b2f59966be5e480c762d2cf686ce8b3dc435e04ca167b892309a2eb641b5221ba20bf1a33446be82e9f92c1be081862b2f5c10a6c07ad10499260d32b5268a15f28166af7c0d09ca034baf18e42a6a810c86e920879aca087a295ca9a384e2568d6233e582e05a9609329045c3019a812110672c613244142f9c39b5ac160d268792792052cdd24d03028e9d9e09999013ea05a8594001782d7232d00d6c9d11c51f251bc9e6069e24600da343c024d016838715c640297be6d3662b9bcd6408bae66e33ab59415bad14b9624d5a21386a3137b40fcad5baf99b4e5e120926a0da0103f1ea886229750abe3b5a1e8ecb (by decide +kernel))) (k 7 8 21 0xd51a411f8e7dd1711889d6411f88c1a20caa5c4a20af2ba5525a0e4833bf0529c92820e254b3f9746354b024663442c6d00adc7ea3465a2444c42c2196a81410128071ceaa9cc5a449c9145b9634fe3a4cb108cfc7d443478fc9a728243c10d9448ae128c68c53ed6081c6c8f06835bba7e41651b236f5100552dc928c6a4d9680d11468b4a584d8e10c40f02b61bd42280d3c68be31255a6b4aa51a10ccb64c712b8603ac94d1bef9407865b9e937696a6f1dc578d85cb5bae838ed539cc657135eb14b9642cd6d0104480ef415857a38e7a4d01b503f1b27b85c43a10af5d39e4b9c4b3c70ecb (by decide +kernel))))))))) (s 85 (s 102 (k 7 9 26 0x10a948e4dd191339aada2c767570bd92347115dd4e6e8ecb2d0b9c8d3e9e8805454a6d84d9c83914400683470107ee640b6e8c9fba5369386473cad0ba8188467135394079b5a502d47834daba491965721924301e2509298c52451a5d206d570064372bfad14e8ca439c420e5b2fa0f25062593ea400f14418c640ecb3505b2de86b3281482b45a4cfac41a729b5879aca72200334996d4c4b15ae078b440404766cb4720d54a880639ca66b43b8e3182421fc9a1332823423017c9000e52ec9a590785cca795df2344806402a80a5c664266d381dcf6735dd2a08e88cc483911a526b45318cd3ae5354847f139ad314582168b58e4e840490829f9871930a03a00b033a5960cd40104168e863d2cd79be2473351d920ef35dab2e2ba02b62b6a684c0198fad160092732b18e0e865f494ca454979e43a459e301c0ac1b0e5689b45ad3e472ea468c392b5e891811197cbd97efa7892b048ccc1256432d69808c868969e24504cd06391e5cd68d129231cb05178965184e3d052d257a931bc504cd964740020c1688648d06f4044d421158548daa1d08e640218e8216434e8ccd21a51010f72416a4099d012847b80e15149da018d2018feb7276a4c325091237596c82a0a188416f321256596312b65b0bae55a95cc62d2b145774e994bbed762a6074a09c01f964c322968a7cba403bcc8c0b9c9ca1713908912a49c0c489201d6c232fc1230ba630e91cfcbfae682aab (by decide +kernel)) (s 92 (k 7 9 25 0x156fbaca1e68327a22ec710e144787965a8d8bcaa0594b109b55cca312a4cf41a9977424cd49995d6ab820f36c8acafe130c116e5fe7143964097e60c97100ac1688da76212ca0e348af5265b5346226376c25ab9566a31dc120710614b5cac1fd6f5748c69b9580293440e9f7a50a6e525259b474b2f76eb25835c8072e8ac7db65cd6d08d1824f1c2d514b8c559690a89281cf380d0e7f0403269f844c06bd6d107e18db23423061582ed0d213c351a499e520f9b4446a67342a44b085d09332c4bb570477603283ed6a9ada2101d982d4818feb44b30a8783441c07100274909a14922b39a81f86a04840c4a1824896d4266096a5a41347411856a9d174f49b5c635c8196e4c56ad17306d2b0693927fe18165d49691d0524cc18c9bae2c0e5e6da93830e8634899cc922122b12a11911b474e6631088cfad94588c564b0f80c9a42352ebbb79f1a983ba81a5bab92c1cdbc23cd49a3e63099b4fc4218c1a3e4f9131d24c31e07199639308426501015b73 (by decide +kernel)) (s 72 (k 7 9 22 0x1a360845879024a2620ed01e5ddee4846313758cd24b138628919c2910e9066a7b499952310819611e578f8744a51064685786b4639754440ad068df04615304858d2b88cd171bb8d3484cc0684620d225722844879895b1402c068b068684cd1954159a60b555644d31ad5c6ae29e5a3290774a3ec8b246843ef00681551302b219cd72571a802298726425c0074c10971f2c8795c8a6835da45d92c9061133e6012dabc11b80b936a064793908f39116d5f2b863119ed0a462d030c84c61bb497c12b894321311875d2499a55c22620c0ed7e414d03897ad192c9ce748257307499a13348435364ed2e52fa04fb6ab804d4e088c261801b0db6d70c92297b97cb21182d10c30aaad06d0bef0a4b8284c27ce422645aa887f58250bc8efb9b641c065d35e2c41c53b36b64e95ccba3b1af6a79597a36846735062d774a1330af17f9b7fe419fc407c6af415609d2f24213045d1cd83f48400d3a79765b0f55099423f96424c12259491735d9e7830a80acf3e6510119302aabf1f27290402b9876e1031a4786f3a757ca304ba683c89b2cb2d2f22ae32d221e2708785a45183b2c9c48c00163374823c10650a0242103e6f1283c1a1164cd9658e108a376f0638423931a02dde2d16efbc00861f821e5c242bf847808815e0e6a9e5a814544269b56e3f2c361a5c02066534845979600c20dd364218e8ce2b (by decide +kernel)) (k 7 9 21 0x2b5cf410974207283418ba51d510c44857b9148ceabc201a20ca239ad398f88a6541e0c56cf2242d12c1279c78344369a8e46e02993c6b14108ac0b34a51d980288a4392969a8144a157745354bb5ad43a2d5d48f38f1936bae9aca2250e9752086d9d660da3aa0a5d276916b87470e5fd62412d16e8e929d9e7d5729aaba06484db83926e66ab4849ac66f015af4a093c64401ae7a22d50a5909472c6b1da435285324a0d385251d2dd04955dd064c9ce294e0520a12a6425c86ad19de4c4d2f994d4442b50a4511c6534ab4927f9196c252947e5128390de25a3cfb3c85230629a015a8d95de095b3065cbbd805211ca6a8296dcd59d16b4057e61d420264a88f22108568ca021e35350e5d2b92815723055bb84491a33aa31ac71e1073da8e9c2768f2743183e582907432f2e2b6c917e4fdc150a1d06b68cbaa26790f3734345dee79da326ac78c96a634d95c0510a9a43b16e0d8641db5d8c117450824f802a89a9eadf3cc8871304055561c7e257f5aacac90e9741c7195e734c790832e2993178170b540be5e51d041cd2231be58832feb451c871c5f3eb224a0560aec1143cf4da6285d1d3421614694ef047e0708ae8e805e0db99f3 (by decide +kernel))))) (s 81 (s 92 (k 7 8 18 0x2554b8d2d9b405d444bd6d173860cfa95e00c1e50bac1855ada228825d4832dd365f41409d67d60ca264d6351c1a4560942915de6fb274a51d9200944defc82ff24cd1d08e0d3c7036b9f78140e5322ddaccaf96039102ad66e1c28976b2f0a0a12e321972a44390a304ce4b051202ae6b19a89e26579585781654734596aab4acaa12d1a59053170e216a356bf30aae320ff374e03cca0a02c66910d10899d14a6d94490340222322179715b560980634464d2b5811907993066cd6fc4428b48293830a44290899dcfc6c5d278f87da6db756cfa32e04215dad12b0815769da463a768849208e94f80ab424215ea851d151920a8955081cf019735ba608b975a2cb5585b948585421c8084cd26402c525c2226715b73 (by decide +kernel)) (s 102 (s 103 (k 7 8 17 0x1ab95055f8c6bdf2186a9b183105de972925041cbbe8061c81abae08df24c1eafd684c66853a8469777034d43cb143a947695a0b1c58e51a8acc0cdea7d495ab3144e628632d72538e22d69b62b07891a172b8199a24aa874a34e84795f56a13ae2eca8546198a3701822c38b5a526d4e11752c0d4932e0c86d760e1d7d089045d597341867475097299fc10494540608523178397d008a405bb705cc8b11e7d4920906186b644bb20d6328352066756e193835afcb (by decide +kernel)) (k 7 9 29 0x1ca37408b02efe97a41942cc6a42246854b3ec00fcb55c5d0d270cbba7d41592808b241ac065209ac1fd5ab90502a4b0224008d07570b243c162372ad456a8314f9e89063139b5243574c5222d4e800972463ab64c0faee8156f8aca6d79f34923120398344c57d327284a36d117180b20317125a5d3d4fd68cd4751a7285ccabac943a5a0f06b6a45d7fa65ead97692b50630567ebc45685de458004938b450b5aa9c5ae0c4cc5d632b94febaa0875220bfce6d3aeac050d0759538d00e02b5c807881cd0a6294171048120054fe8466ac91180ebeebea484cec7f92ee4bbc215effc84a4b2928f2e50319b62ef1025010b2900a559e0d33956a146328020faba5b349242728a252504814a2d04b2ae9f5609afe98bee62ae4948de005109890154a6eaf99541cf8995970c9ef8e414e2080375a2ca43d890250f2b935a731539a46220ba728a1281932e9e0d414991943cdf834fae532381d1462d9472895569ca2a8ba9ab20651244b4265354f69878250a1ce8702dd2483f4db20515f12fa025a9cad0b6229a24e36dbf951c93138a219b6b848ea496b41e5e0c77a942dd8ca154b0ead316538c6272e349301c89754f2c8828924593586578488492842d14266115f1595480422f925a504cc384348211778e517925ec444cc55624e0d02a0133a18c9fe58028240341f56d58377e1e6a028ca1c90fabead400d385d730db5460f33241a095d645991a7d7e5a6dd17400aa484ceab (by decide +kernel))) (s 72 (k 7 9 21 0x49223db410a8b2bd548359528c2170a0c601c9a56377467b9bad1a426680ab73a2741cc502c01cd2a1167208ea4600c5c613322c5680a2eab56c8b85780501033499b53120fc952e4c9bd456310e8cc9a7208d9bdab82d085e26e3377d235682668e550826adad22334055a8d52a7bae5404b934a2bdd443dcb91cb735c31b5ceeedc266d4b3dcc137238ce843eb11a55dfa4192dc1f480af4ad93816c32beedf779532898272145f58816155595f6c8a8492bd830a1d006a579614c5827ea086a218654579981cc539474c385682a3a19a1cea24c53b99474e4842e60d86891aa54c46897039d443fad560b4b005f675541d3eb58c1c5be2e6449cd5fa5ad9855e5b93f1a6da4a0c41802462285d368d02d22c0b4652d0a3a5ab21060584c9083b1d67030a2208439a4ce0a13a2e011938b95ef2e47d356cb088f00723263c8c9052c70008016dcd15a5661c80534d70350403444df1fd1002c66f96e4e2b (by decide +kernel)) (k 7 9 23 0x7b544520726a5c806662ffe4109692e9d954c37a1541df750390abf4a08201e30666ac1c964aa1ef047a2e62e44271b2d3217059dc7115f64cf8a4084c1c78feb15d1446e390330461442dda1079535c2131372830d1e6812bfcbb1080316b3346d7597bcce57440fc315fb5af060a34b2c1bb41c018920d5a66311722b98c9b24220eaad2844064c04b995574c84d6358f5372c45c9ae925cda825812639138d0214578faca6f57b2ba31005085cf688ca90a2a76b1390b97483f18384a695307239dcac848b98a988a2ac4951872664cc6e5540d22723b1998c8a51cc2a91a605914dcea8cb72c44210ee9cd63479b167d72355933106c113839c9c7823299a35b5317a972eafb4d485a8d6a42783f596370838721edb21e3922b21b04c3049049c1d3c69139321e302da6b66c965941261acf26cb93f1b3229b864e2a868f68d3c10f6bab5672325aa0531073205815f48cfa8d285c0dc1f457baa0a820c669d129ea949bfe86b0790332bf3350401c78f22d654d870a39da824a4dee269d05380121a21c296b849b8ca22af9ed7d649249535659114b7000a157da3aea78325bee44874a0061d582cc5a60a2a9e5b572adb628eaa9832a4490faa084f472d02055d0bcc852d211550466dce14819fc3c324abd93ebaae8b (by decide +kernel))))) (s 69 (s 102 (s 86 (k 7 8 23 0x55e8e9e5b544895074ecb5e14d927c0a281664c44850e9e440ea88c795e28b056c633589ed3d34592e3087a12b6bb11854a2d2b0c30480e6d00dd2aa3b3090331898a279682cb84e89883c86828d5bb53995b5c01e7ab81054d76213250352018b8de010c395605c163167ce2b659389055275243498b0a7db6432916ca8a1562e49238d4918319b67fe11474501c16765e41441ea518748a79200a5174912523a6530a23180f555388b6ebb657708452830858934dc60931cc7972a410917bd286a0ab0c244cf32356567f2fdac3ada1dcf8146a60d2792275a73c825a0fabc4e9678a8b0285c52d9275db774a87520772458967062fb24ceab (by decide +kernel)) (s 100 (k 7 7 17 0xc74f342037bd32bd20c49401c92642607181d081bc03ed8e3578ca01a43c7220c2b0a1889b60a92cb6c1c1605e7c92f214801ac94101c4e30dd4583c01534f9d1107158a568c40a18a1d52a5168b162d22941843da68b0282460a82315d0f4d48aca2ae80cc20ecb (by decide +kernel)) (s 79 (k 7 8 22 0x198cc1573368539732f95c2adb43a71485a1372c1cb7825928522b57cf759415380a311485b662909e895bcfe5038292ad241c722aba614232a729c10038735ab787caa0908f2b06b1745940ab5428ae368920d420e156976b14558ce88c60107f35585c12011c3201a843c5a0710056a9eae39dfa6e4e10f24b971e252c10e4271583a0e9baa1ee02a2ff4bd1d0f8659cdc1a3a0c58d7cb242427ca6f0019252c0c8b40e200015f0dda50704b98b077bc1302aca31a2d56a5ce44597aeb04397ae50c08d21e57205ae9398e31a52b18cdb3df8c3567d35f820b8c71be0828620632ca2b0e32fedae6e58cd182e851a65030f0a485e92e41772cf8ac49ab49b158425c4a6598d2d0c5e6d31c34c9d16d0e9a33 (by decide +kernel)) (k 7 9 22 0x76d2a7908befb4ac8e79e66df0a989948b259c710597b9f23a42719d3146eb5a37ad4103546e742a0a52ca0910df23a153912db08352716580dc914991296552b1c84148d2072ab2e2a53e4a4e7f9a34b1a5d00722b3a0d78ae71a20a4811943ccbb0a8479203a78d189462054a8c7941a82a8059a0abaab2c14abc9a86f2678d194d48acd68ac413d68aa727722ab9bc01dd38198e0e94ca0e08dc9458818bf24e10d51948dca85954e3721d21a2aa12722052e054037ac43a63b92e722978d21d17893a42bf1ac4121a2b18b5aa2719aa14d36838341e6006b6cb9c2881583ca18a6896bbbd10aaa8868725855a2a84969ab41790e2514a49a1035e3c1638ca30c554a36a4298502cb6511d04a558a28b42a4180e72e2382b57da62a425a2030e319ca4b8a4e20743b2f4becb55b2c5152506e2f294921adf70a6ec01a1afaa519ac50b1d945c334dd712a2251cd7cf074c9407a01de771070a60b9009b2d296f59a5ce21034d2a165de8424148028631b8819b7dcaa06296a691871d966b945678c7943f1aa4c7955d1d40a24231a4b8681c0adce141e2041a6bd356ac9e524b5cac25d8f36a749568e2b3a1a438a5bc3e651a974828ac38018d783 (by decide +kernel))))) (s 127 (k 7 9 21 0x64ffcef00070c60e0102a54c9228440a4830c2ef8043aa68f69578000e98e0b5089798e98f23e4a734bc1c59833db0400e8c614fae26b778a33f003028156f4a31138c3dda031ac11ac3972128922653730040cb807b5a8eae802123c25d0000d6402b12d099ed8a1cc5172cfc27821043c00d79f2498e6ca2b525c0ca7299e186a98a0a5d32a674facf6dd7e932fbe48a815b99d2e6850aa2b00358387f14c2e22f8823a1032c7367fd674604bf2c15a855818bb45841a95d889d2728fcafcc4eaf120cc5cb574c721e3b5da580c423c1a05b2ca30f07241981b9957f96e693e8edebb1d2bbbc5fc313b31cd2eb9b2dd269354d0f3a1b616b21f98e652c31286159ed2ae45c808d2174c014d23075f59ed0e053035726c4707841d99d06b8ad0becf11aa6f4a504e2d48967d66dbfc03eace8976f4038d574f0e16b0db02859da9b88585767da5b4b589a891d04e212484ac49a3da25644e69725db7459996036094fa4220d7d0081673e4566306bf068e96f8798b6db2d694009c34e93b10fbe27128dcf4855a33f531d541f6f5451557eb2f4fbbeed3c96f86abf6910840e9d5258f30326df273f501e8d4e797de02a89b7a80404db03c55019d401abb2eefa75940e69f4cf231018158969b778e5e2bb8f20839a5c9fa8075f04e751039a357caee3cd282216bd0e715c26d378fe57625fa01dc6ea1641057ebf4cb6e9a9f8faea3176941172cb61b43b186d3ab6dd48a1588df20175659d2bf30da040e9e45cd9690b0d00f81cd8683 (by decide +kernel)) (s 132 (k 7 9 20 0x159849d078048cea01991044ea0165f928d0f99f2ec8d774010772159ad128951d969c19ae0f91453e0cab6ca063cf6cd654741bd94a88980f220090eaccbb4cde40ebb801291137a3301ac5d69379ab8d143a94602cb9678ff6bb349b567b91c0d370468d071084bb01caa0c90b871c4a666d9383ace82119f66c8020e6b21e499da9bc7834b4b90837069599d00be1d640bcacf72411a8b0e953e3816535e2769d487a01044c04b08456296a450a628799ed43d3825243a18321621089f6d6a63385d038d46306d7559754ca248399d4647b74954252cc7f45111c60bd44cb0810b078d937412b3d0884e963b714581e352290113b1b15bce678ed6a89621007ca0105a7ca090456e3819e4729c42315ae0e351b95c02267896644b6ff2b77b1550962d09184c51dae2605ae0e5b1396db16126e760109cb218260b3cadbeec2e30c529c2e7931715c250ae8d5c72c5a9d067cfeb (by decide +kernel)) (s 137 (k 7 9 24 0x625c01a600a59dae01a6029929841fdea0d4abf61af30b043b2bb210c86ff1c186970cbb894b6d6fd8a7f5e530d4260e2be50600727e0de40c6dbeb8cf55484378244a60d74260f4604bfad28c5ca780f742251f837e511097ebd12c6e6437298dc884c40a3ef878373a19e5c6e449078de387afd4a9468057e6359ed83d41f286292a30a912aa6e770a8c8687b68f158340e319fd328799ac151f2a5264e58c40f59d1f8a515eb54645c2aee652051d9629c0e10067c051008a2371a848cb057a524063848ab73e8b4d52c12318a6e964125261b0d32d012b8c5659558f305f0ecb0cc7a2200dac96ad018ea6b01044da454755d97f5fe459dc71a48a0d1e447a08840c9962b65139918862a9c6020dce36a1683ab2a60fe488014640afc56213eb25f078647147de3f1a86ba8e8f5958f32896b96a9967ef006a582d3a0d62c51086b06c3152c16ad31dc7f5ee4a9cccade351d2b2e6d501f72a32a59644204352814fafc6235a8b8ddd38c4c9007c01b67882dc3c007c61fd75931a9c2e0d16baafb31cc8c4e31ae1f05444d9689c56791a21d4548a6511004e6810fcfd60186a10703 (by decide +kernel)) (k 7 9 21 0x351a9480ea0e21057f9ba4d2aac3932846e30b8336df71406157a254180567a0ee8028c15e8c611ab2ab3946259d64c28f4206521c74c02976941696a5a4135e8350a5d7a5c0170565fa4a907577379a007e304d725beb029f3418b49c8a4d2d320ce964e92e607f08b728049471fd6335abefae772733798ea681e593731805ba972d34e7684170976618b724e486b97fa0f30e75150d6792e772693680fab325c1ace90715ba719d41e45140d2502f3a0aedc03ca89b4284980b15884df6a9c28242c2ad0e46e2170b48f64d41aa0396b86b02d36db0c6d21715a260496b31ba203910bc7d2375ea35237a9e5710cff05cd082ae70b365fa922d609725d6370cc968ba92702a68343f68560d2b8fc1ad468346fc1bb435c38ad8b8ce51f95cf019e0d40186d7e4042e0337c875241ae0f4e484a7b1e5465a9fd3eb8ab5b6de10aeadbaf5e0d1a50d8b419f3 (by decide +kernel)))))) (s 73 (s 102 (k 7 9 20 0xa4ad6b206956d0d505fad0e4e459a5f0e08414364a9c87c2a386a50c86c5ee02be904ee3506bf9a1446185cb041d5791a4af12708cc54ac39378033155b9304ce8714a209a9ee5d0d70325a02d609448ada86f50a903a825d65b9757297054a3c17ac0422df64e216e2104d4d4728ad43e5a945b2cb25ca517ca2256145b42a60fa610c861c946521674e1428a4399282823b24151a9886da232959a4e5656324c10e904c39cc5653916e6ad4233aa9af18e65e7c20542dfcadf7ea9bfca583b899b442b8e5fad39a03688271c985146b9ca7921511413fd39f4120e40cd72f99a5594909eb6b88401df2470e584cda80bb60e85222b1a14f56d4f10a69f6dc803b58a234b3e5f1a9e24cc69e296fc9f0d2725451c0320a9330aaafeb (by decide +kernel)) (s 92 (k 7 9 23 0x35458844c63f54e8170396e4d4ed540b7ad50119658354e0c722669732ea83732aed2cadc2a680996540d440d691b855d47cc7294b1111a88615fe489206b95351162dc55a6ad397c8a29bee9b9d0c5d3e4380a4213e72e89be09e41d373b244f88491b35c88262d4640cbb5ae0695b4b72d073a99564dae2ad70f994da090168caf5980c9c31070e9ad35719192ac40115113f4d05473e0cf85bb94cb40736e6d4e5c35527fb973a31151f06840382364b5bed38ca20c44c6e7039473aa21d84cd59fd288b7a4dc14ab4620e5020a4a08b0c5c0c1691e8470c5c39ac88e5158a49841042ed150f8dcda6ed15210a27d812062c2844b0e93a5165f62d840f9936458b621362e1a0d5a0a321f08fccae37088e5b884db76a2639750f903cc85085be39a46418e85093409610da12fd504845a20f9c2584362c980b78637f55bcc804ec2a402ad6cc1285cc0a21b872634feb (by decide +kernel)) (s 72 (k 7 8 21 0x22d263771bc8909d1f482fce5138c34668313558c1be09880a2881caca8056e7ace815a61015368ab704ca38d3a6ed610c8934c8058cfa6d3731acf6e93108ee156d1e567930078902826a5f0dfa60dba157e62328804dc5a1054c5e54913e30573120cd7a8747c02f26226635ba68b48a90e14dc22643588ab0500e2b69a8229e4c5540b688a8ddc69492a1322b4631484035f2b120905434aaf22ae047b6a918c523c80765dd28ff3f4ee10d5bf286466392a8995c4e1f2d983843e2935396e23776d9200e5b3ae02d1aae7ad9189ce949a9e2706db390270aaad4637806eaa016602a89fe7ca2c16a00e6528be80b5cbb51f2d9d7356c9946660d19db522d8033e29593538afeb (by decide +kernel)) (k 7 9 25 0x26a841a621a7d0070dcbd686735abd5313948d25cb5dc8d5ea946dcf1bc2f8b7b571a7f5db353f460ac8275920b7990df092064038609965d0040e504a3c9b41b8c41660aab213189949834ed9f5da6a94b96af53d12cbf5b6bb2ae86f59e43284484a5046e6aa27ca40845bbd3ff245e86f1c41ee4ca3515da2a416b8198d7f9c2396d00a0e3c68d704c1ce6a9b943ab5ac11be7283ab3a133f5a2cb270617698f4f31dba0b5ce0976b7f6499990b70d3728e7e4c6958613e052abd028d57296f84f244e312c33b2af324260e4e1b9fd654fcb9a84f3238c574ea13fe0954e06ac909b569116940b5d522c9045aeb2213a95ccf6f65c1538f74c6899ab36a9bc687c1cc515212014a0420d603074933ff3bc0e63258e00457f97220e8756db43915b45bd8e10f21a6a53bdde266acef9640596f7845e2014460d0903ed9a6ae0813884dd48a38e0698aa801332deb7088581cf728c6242225722a138c6a77b629abdcb7326624121c5235574618cc029b69a98d3b61f3fae47a92af2004a54c24001ac46902ad4902a82cab570f845dcbaae4ad1f0a8c01914a4400481bcb73908dc0247c0605231850c88d9a0a484949adb9c67b243a9c4aaf231142b5b9d84e6967cdc9cdc1c8c6f9535c9123e2335af9728b71571dc7c0e60387c9b2004233740a522a3e237307443554ae90b1cf9139e5b7385ba790761d033cf3e4d000aaad04128c53a4b515b554395a8aaa2a7835455373f354a48466050c29d8731a996b73e054c9f67cfae8b (by decide +kernel))))) (l0 0 (by decide +kernel))))))) (s 125 (s 81 (s 100 (s 102 (k 7 8 19 0xa5ae4b4f3d4d72826641e126298e15201ee1365631f44131ac13a41735bddc6f80ecd1df143112d220a5e30dbfc62365ea576725105c8868f5447462fae564a0bc712939e544c5a358998354503c84a496b958af8f1a19086e913f949ec4aab7bd052b7832681cdad002eb0814910832071584382629b2c0c719505cea4b1a30c1ca82f402b6ac54b3c7d83a314b71ad936c42f075c503b57a1a06d1103b9e8c034d1ad71f63b10cd119250b198425a2db079e571a48857cb035a4bb50a42cadab14889280092917957c0e49305a81c5928d4062cc10d076a610e191a6d19187d66af45bd8496324f43218f410eab (by decide +kernel)) (k 7 9 22 0x34db662a738fa22d10e2b53cc4e4d009c6876cb80acd2e5e49ce3eb874aaf1ed30da16c51344188cf04cd2c10d2ee4622b51a44f54107e036bcd0e0111033c8c20db914b5b57ce8b322d3728b1e881c2e272c35518b6bee38ae79de953e7d726a85a669a946f5e1d295a28860abf41eb28868335056e78e222e845057035cb55f34eb462041128d6c9ee2e3011ad9af03d0c356bcb8f2dcd4344a019821a1c1225e5a41a063026e9d1695cbe6b1a8c01214656a068c5234c231d2bb5e3cc2510d0715ed2ad51c80ea20bd5528c6daaa0b2c4510de938c46585625f99501182392b3688f448b4020e5235571b9c5a6f4acda5afcb8beda27aadc69159e755a7895651790d7d6b25a15b0c33cc7e3d05815b48a225ad362fc78580dda6e2d397d6c96a34a709f2120eab6befbe1adc219f7cda0a718a48f6d0242b2abb0308f35674fbd587b6bb1910070c2531ccb46ff12a6855ae8b4c1021583015c938e09b2e568e058d223a6adb8c87920b2468c78a334b9f289f7d79256d71ea05215b4c59d3135582ab013a392d630fb303f1af3 (by decide +kernel))) (s 79 (k 7 9 18 0x11539ad2197ff1a840570882acd6a81cd5b5e855558508f19ed6a9a1a5010e2ba9ad4c4614ee398e5e0162b15a01d8c7e20afa39a81ab450955c2218b862b3054ef6a326bc5011250724da02a31cbc7892a51851a58b248e63047628ad1b43ce67176a15293014431485231c71404dcd59c8f32b5e0a8e98aa853e0a8e999f5556db94f774a19352338a29b9a4f5519f4b562490b29b40e26d4a684d26a1692071ee0d6c1724a49a451b4aadd2e4818213178d57d000e1562a6e6433c87742597e0548560f3b555f5c0a98117ea1c22078a4860aa2bf1f494c0ba2d326a54f682926d777e78debea39893226cf5002852155b5281454cb74722bc497038551911f8c940a4193b863eb8cc73e80a48382006f09ae242b95b91e5a18c2887c59d2132682bd0914736e8cbd4900adb99e4caf39495d057e1e5863208e2070ab71a2169853161b689646e1833d8a40549082e5a57265a2d5a51a00a957acab1c993b90c8eeb46108ef4205456d5813 (by decide +kernel)) (s 86 (k 7 9 20 0x4ab901750354404c10bb13e56978c544c172058d5b106295a116be5b0af011ca06a4908b484d388b44a0d172d5b7029819cc8d990d5a15ff5884544515fd802ca4ad0e419284ddcad6516338f3a413b51a71e4304d1246105900c894026493211e099af45ae78f361141d87b442715d4df20243b9253186408e0e76b8a45adcf2f12227d8441c133da2dd3894861570264e4d31c89a4a9dedc61a0025e74adc27c2dc88c8e584819b1098b74784985bb24eb5ee6ce221b8c5604860578e8bdd889302d9dcf260c545cad125e0d40b61908b3da40086b69a68d0e849b1861b6f96d2f3619cd439900a06e38692e72220c383db0699457d1a2d08986de8202933236755a2d825511627de7957aa012293e6391e0226c14c5035a3d769dcad0c827ed210a9d5313558902e3e898aa812c371903a2f313ee511e8414e7af0c8a9c79d3b9b404d140b4140b341117aab90891bd0542f52b50881117040bec268342716e3438149797088d4af053d0c8bcb01c11b0dd6898becd7009397c365110aae07e3 (by decide +kernel)) (s 128 (k 7 9 23 0x1f355030b723c0184c1065b483791910fd42543b70c804c9bb8d81ffa1c69c4b4c2db9d401c8e19abb0a9ca440d8e0d0af72906cd5257c8b1c1c80784a3c52e795d356d5890c38e0d853909a492ac8d820de81724a53df380136f8294e180e23346944a5ee9981bd166ef5aed044f501051655b8e17afe15e3059727a320a9162006040aff684d5189057a90c3e008001c362132e12d2a9a1734184e1055b1e1e6c46c270018d04206b9817cd0669b616e2144cad2e808f326aa84643da641ec43d004e2ba57e57692366bb6176cd5ae6362e6510672df4d2d95da4975959aa856bc2db6c11c00202f31b6ab0811fe515342a81aaed288aaacca8ad55e909cb2848aa09f96d6161344256515705e65992a12cbe2ac11684990bc8c880a84496513e72ca690c09f168c324129708616335009593082882f3f2a261ae484023fcbf824d347315e4aea5811d57e3 (by decide +kernel)) (s 72 (k 7 9 22 0x1035323c00c4042bed38457a096c3620ce9a8142ed45c2bd410f8555dd28d72a009a10847dae7570a106089cb471e6cd1d0e45575448108a006b962da8940f343a360ad118daf18d555a93c5aadc833418d4be27090c6ef05dea26e8c257129bbb15d6abe577bd5051a2ab2af5549c485de9585782b65565d524ab9a5d1eaaf2bed1f898b12608371b6da2661902888af30a4d1c7fd2a8862bcc2ae6cae1d352b06ba82782eead574f3e820c28098b56919b03c1603322da00d04b488466c63dd140501054418e96df1a93962e8b422da1b10684d73a2f994873054f432512471e8b74920a9c7b7321c572b7499dc3914749522b88710ab04425ab602dd216d3ae213f69042655703883852b282b7c91f4af6179dc464b68974da5b128c9b595f4b9b7882af8ba4b94d0586a648a2a6ebc4ac5bfc90f326d65c14a012edb95c44a111704b45ef439a0ce6aa4b57845c59936b11967cac1cde2eeb34e115ff6b2886c359a57c8bdeb0c4210cd4e590a842d57106337fb9937c895736ac744c5c2f50dfc817aae20f12f455e25e968e00791b0af5130e1c3d415edacee6c11d57e3 (by decide +kernel)) (s 156 (k 7 9 23 0x192a349703825fe20d1e968818ecc24b32d9c4a222f2aa30c1e8ab527296e5134db65d20c29465b709eb86e9e22bd09b825610988ae0e2e25571890635495ab5cdc661115745ad2e9950bc776218c946b75e16142b7c5a090568e282ecbb4a109af39498e282e99aaf132cbaca6e80e2f3b9e40144b109a9371ee6f6906b600d4b9adf043d2af420a20ca336604bda13405f0c7129359ab45abe7f3995d8a9d82c9a1530a35b8580d1bd38657c6e790b0c39e56c68c021381a9c1bfb680cd86172849cbe68d0749311ddaf42e04e2bdc8aa0de8a856955763105c16a127ae5599e401282c1a1c8317bd4970302cb3c54ec30d09d53292bd6a1890745854a56a4a0bd57d382139c830d308c495b930e51dd286803b4a528f43d616992bc4db890e35c742320a6da399c611d36aa9c4abc8318426251af311af7864c00d26cb1ab187436557a326d5ec425246106a4cf6c92936ac98cda2f309f984f592f2522a99f5d958ec3124a4c2193b6c8189cb46f4a20804f2b (by decide +kernel)) (k 7 8 21 0xaaa36867d1383d152d18c6c85c8a3d1812aae56bb217235ea2abb6842a2213c78b58e27e82e3328914aa4e3d185a50835480d426f44a6096c3576e0f460a9b0fc312ab03155b6df115b98a787a22d87920e8b5a0510dc27d0872178211e62ce993a7af10c210bb330c335f2b1b42e1248baaec6a8aa104396a08b4d8a9708c55440d3047afb6ab2891885150dfc88b12c3f572426114b4fc625e178b25c2842f0c3a42cab15c2b26955d4d61e0e838e4c5a7418ade22d0c619f1b4d58c20c742ec4694e312d3149d662ab72c4e400c20c4b5265975d190ea2392cde3deb51534a874a278c5698426dc82013 (by decide +kernel)))))))) (s 73 (s 87 (k 7 9 26 0x4aa9eea61860409a83a56e35203a29056b92bec8840022f365f0e79128a0eaab88af22c49f222cb912920dd4e90861870fad01a5072c52905231a114984d412c239d1d14057d9da95a648412da6a54d10e74c2717d0870d02b6849a9cc603924cec124230bac064bbdccf70a485b454dcf06a1611d16e526d69dc21009833cae53545346815b407c6230e9474a22525b8ab71e7cca9611ed1a840a5c0fb2208e2b508e7c5a9f0e36b7721614b078ee206314906a014271304a7629056059a40ee372c1b9b119fd94061c293516951a14beac722cea61016a45070c340bf24380d5a701522f9db5c156da6afe92c02d56a62cb1a208b6b4f4aa26a486e64335bb434f23e00d42b04ff22f2903da015ee3cafb2398d5f0c66401202035374990f803c919d2418cc888353698684f320477924821391a214b5dae0c88b72840583bbd2ca3a37369870b8422802da816188baafeb (by decide +kernel)) (s 123 (k 7 8 17 0x3513a50eac117006cfadaba15348158c126205aed71050d4d625e1695d92be6f020a01d48362b367d20918e6952844dc21f5c24025e74860d70de79086116f5c991457e59ed80a01857a65cf22404199232282892943a00d06112d2985bbb0a34af406b15e12b39ad53144423c021db5f5813f59501a00903ea24fd665e404d0eea1b202067434832801168cea10beb41bf543ab41dd293 (by decide +kernel)) (s 69 (k 7 8 17 0x1127c020043abea2ad62889f5341cd2518b6df657d31745f95a91f6bf7521159f02003eb17e6b4ea28141ce585500eaf2b86e7ebf2f4912478e981051e457b650834d442a8ab711f3878b15808cb91f10bd510fae8b5aed7e8071eb4a2c8c49c5a653507168aa01a98e7724554920d4c706b51d5b91a50794510bbce595927e86387a9a290a0d693e51a5d55fa82716a8906c369241a8c964ce656134a1800496baac69f5a93 (by decide +kernel)) (k 7 9 22 0x6ce37ba42f555f847510b5dae26e05388afa29a63e84b0276c5db8c5757f5c2466b6cdcf1183529be73d4d7e2541f12940f1abfeb92f2fb3540b97171fb32c2a7d30f1ac865723b384e0cb48c8390a21d6c8e3850d42a193e95435a9757d9006c5005b70135ba3a53fd1ca06a89a23043722b525af8a066b54e1a5f68a8ec929005a23874cc991d3a844219528ba8640105453730270c0e3cd8a0f97c8e04d50b47cd2026a6dcecf090247cd2362900a0557f5916534a9a94209552bf110c01352aaf5b8424444245516c0e6c543087aa930a870f95026dcd3c4bf5128a72c229b55c40dd4884e8b79b255fbcbcae93414291a5018525084ed9346e5a44942072bad66d570329a5554698ace7231552290539193ab45ac4cc42587566252df3b088604b02f55214b7693e53d8a28b255d1735adf592210e6aacc27c8c90148f9d4e5ad7aa20f804022a3240524666c65020175190ad1a2a4a1d08985699b1c48794c8520242211c9add6f75ced2ea60b484e2b39a80c9d5719474979ad4d211815578cdfc4a49c92153a8c9f2a404221857c24af0a21953aa4864c34b84a8098490c99b026d8672de45219e5242bcc80aebe48171caba8c94aab6e645ab3 (by decide +kernel))))) (s 69 (s 137 (k 7 9 25 0x9b0936213ea2daa4b2011d6c7a25763212a0eb2bca06caacb683140d41df864b35478ead76b50d905f297864a203721e2730332854947560335063b1094c8ce7782fe3a903d18755f588dd6906ace612b272d421586cf2f79b2f8385961586cbfdaf3723285b677a0b0e86444ca5938010832f74753b578643662d3341c95134a1518f16c31cac86149598434f372b0ac68221d000d7f2f9461d6756d93470226118c69d5480b32d5bc2f840d86462d3b9cc3bab0170b3a41d13d52004a4aec74a1369f0068e0a2878ccad7cbb1d40b109984a715e4d25dc7153639c02962ae524525e7663894cc85584dd105e81922bea32057282f546c327d6dccf6c8320ca801f5d484327e04d2a6e67c4a69cc56a8a6c539496f108830807291a4520506cf12a3a4019e002e98f54523083b3e2ab50dcce795bcd63986a514dec81348921094213bad4d022283ac152ed555c2a51544f188d70a3c1529510020e07b96e32af2837088c35dbe002841f56a9f3d501062738f221b0f884f03b69af711026910695fbce31cebc50609f9c419cd06fe089d483c999c2091b0469c5ca93a69b33aeabfad6b (by decide +kernel)) (s 153 (k 7 9 20 0x2573f0107406f97ce58801d1d7c7a2072ba2c01689962933cc29466000023a6d3702beac927c96e043f8922066b0e0991f47310fce9fd7a95164f1410814e930004712275b52a7c6a98e31456a9f015a126b15ad484c3cf8b602b6e3ab7176b0d391581669159bd392c5e783ae491427d5da5c8d89cfe5524822db0579cb6c70ebf5af3586d484feb918e5e6e901855ea40b3da633db5da86f093258b34a457ecf32b15992290e30e239e42245e64c32dba5e059744e6df1c32faceb049d306ad1a9c06491196ddba6a02f48ab50f3539000bc7d588d10d23aea32cf2ecea32fadeb75a746228f9e119bcca5e74b2843d4aed6e2f0698e8c8a62ec693020e7a9c5a433843a38019606f56aec3e670007239f58b18684e8bd4a303904e3c569b33a2f24a8a15231f6746b9d13982090500e28e9390a0e1d34b38ac367534a87454f7a8c13616e3e61179f421e5620f342c1dea40188181ceced514b068a6e83a517836740830d3200461343914214502af15681c4e173e9604504241142308217391140e88ca23e18e070e50071618eb7bac9d80de2335a42c45741141b42d46b8b725bd59c70e802282b8dab4a6380a00a1ca2a09447c31ae439f570ea983e6744e6a442ed31c84e0551211b6e9073ead8b92678a46484e210e814031bec720b9d09f500a367f5a93 (by decide +kernel)) (k 7 9 23 0x12a878aaa86753d208658b510543557338f4fae8752d3a2692936e51564c70a16af4ce7f04aab4948c627b823e843a868c2d49b70f6c50adaa6e136cf9a9224d756d64353e26b0a8745f654bd131dc6e10563799291b0c55110837209cad52a06289a2f5f843e23179da773226fd2120ac252193c292f0d4c917857852aaead6b8e51df90484a95bf618d4f457d06155b9f1c8120ac254d020c554a4d496b7a7634b343a82a490551521149dbf6c98523727b4d59fac518a2e84aa92a1d4f483c2718b73b5fa8f8e40ce0849a5ad268128c55aaed03c681b6cd008ad88566facf8c84000c4159a5c34d0014b5034e2862723e7d723c5a0bd13e3cfd57321416ba2d4856a119e45af527109a721d21400e3303c0568b94a24188af52e5d7f13f016272ef5f0ce7ad721fd435ac36e165780022e896888a31e91094172451305c4136dab594a0f9d7985262c5b94ce3d20bb12716a8803fad49a4df119c210800415e8d5a2826880cb41c7c3c7170ad6540526e788704a440baf3a1068644982e9c30e34293c4cb3864007eb681f1683944067ad0708b59ada02c2e1d303e20ea6d86daf1c8c49f0172cc178b28021080728b3c88a2ee03904feb5e763 (by decide +kernel)))) (s 77 (s 99 (k 7 9 23 0x1113d4860ebb5e55e425b5b739e89145d4f921b525d5a993c905097a168458e468ea89ea4919204f50b4d019eac26d1488a51d4638e6ccf4ab3146c44c023ef2837e483aa2292ea133eea075496d331c5f678bce6500588dc681843a901ad06515f1aba84530ca2b7c856604bd0aceab16810cd86fd4bc20e4acd86aa204a4b4032981b54955ad16b44f8a48679ccb2980d21fe1a890861a7f8fe98eb0a8f4d4a535c85488ee39305601634652bd2146b1c397561582b09101e69f00bf508526a148c76ba3418c3e9ed0877cd52060d3aa48c02f300596d0dac2cf7f2ef7d321d1c1180ee6cad8e2b00f60806b8aeb214e3cb915328809e269698a0caaa0a728a3d78700ba4ca303402657b39ad7630481b0950783ce736cf564b96b02dc8880e40442564b218747452ea454638c90d80d4cf90c6a30840961eb1d4e858c779b6440c75af5835a88afcb (by decide +kernel)) (k 7 9 24 0x1eaa309c47c1600b3a173a1b34ab688ceef43483343d7ea40ccd2cd7830060cdb7c34366d3f21084f54aa2f0a06687afa983a9552722fb44c9c8805097a2ea4999d89aea95984d50802681104d140330a1043aa2a9bd7ee213fa11e934ab00859e42f22ce736bf7967c36750d3d2253a314dc8ac02dbe22b0fcda62a54a0fc8bcc6bd4d14991700666b42fd121c75755b9a0ec31ac798aa4cb0c883495aa8630a025d33bfee3e1a4531fa34da7c5bcd925174343114a2d1546cf4bddaa5438f8a3f18932379ebef2875556d3b4d33451bc42c6eac4f472735ab35ad66b802bae3c8809b0d2166a11716b09c9196704b726825bad11dfe8b431216ba6ad71065c1704ff0acf43926b6660991e79ccd6299004f90251e3520ac03e6ef9290a5000828418c12640c1a188ade6d9e5aec6092037be97b9f8445c6679744c1785d5571e74206cafc0a6c6663f9f94cd3d5b87312f7816b046880a2156790883944d0e3ba842f226935160400b08acdaed78b0bf478cb90f10d3ebc9500e1842e09a2d2c076386c1901d0bd10895805e5af3 (by decide +kernel))) (s 57 (k 7 9 25 0x9c8d388a5e5d190ad82085252025c41068a4848ac56f8d73445e1965b7c5d6db7540a001129850832205e18f8b04c89a1608a034a211202370616d0616d4278b7d04e4a1379e08b427a67369a70b6d334a35057090bee8479526df3950114c526636552e44bc6a494d5120f232dc691cab4d39350d5264116aa15a4f4b65134521db5fc8e688910746841e6b6a7bc6a1a4395985ae92046242538ac4bd08b5ce20c8898c20bde44d396a549ab4191174541e879a1acb63519796bb418a48c31a045d1052f21ca68e699086911745035e9c4449422295d796b5b0c12a3b9b2a948bcb974d444a0c92946a6a3d042702b02749412332258a4060cbc9268216f4e2524ad8a4c09c9d56e7922b456ed69ca630922f2db664f2a2186a2da0596d02684e32bd32e775ac10b48e72acd541caaa8b10a590d4219218d44781245b22bace81045b088bc91046a30a4159cd6aa25e3979505065b73 (by decide +kernel)) (k 7 8 22 0x2ed5daf3698b4667f4d44e5c8c9a0811e64f46a6239e949052e449e8c191f751adca3dd202490b4030088b52327afa71c2e253a606dd608fad27498b7d8910459695b50bc3d1812767d3e3f44b129c0c82852704d66b72096ce2924ae616a89ee6428de632697447b3752e6180d3d4d7e4230b66d77e67176ce789eb42819c010bbf24ad834fc2d694d570656de38945292f0dca269b758a5dc9b87b6e80557d350cff441c6992698c76a7ad06142abd0c5567ce09f96bb4e864221d151e659750490dc2211032079502a20cbeca93de1ad220040e8a40ce5e65fd34a7a2b6b720e04fc5065044a7962a3b8c869de50bc054e4c6792280d46e083a7bc51a5af3 (by decide +kernel))))))) (s 85 (s 137 (s 124 (k 7 9 21 0x92749140032d3e3316a461116a1b464a1199acd1200644879221aa800283c9309792086aa42895ef2d844b91272b644544bc01c841a8c9ba3d893758444e3a53a764a176a512688e350dce1694d5a71bb1441385b0b688c590f1c616a12806a5d4d8235378d5447cc2a1c4e348809122a6513a51a765c8f1a2ad116008b24bc98c87f96a05146b399b4979908a09736c974b5a8348436a87338b496b01a96aa9dd5840d4eac3711e8416b31e992156b2cec6a01d5903b9e2a6a8c485b4492cca619d033bae429346c8eb0998a46187d22232ed4b75504942cad481d08a264368eec661f312f406052c9927cc46b58300f923fcc09075d3479b47c527a5b2382322d731c71b565944bed6e51108c668f0e8448d7364a4a1b0ccbeb (by decide +kernel)) (s 96 (k 7 8 19 0x4e002472f8d422dcca0641144fbd168fba4904411151068643a2530455e0d513035248e95d98016014b1ced86e211e4af409f12e64af73e136504ba4b153ef0004882764097034345a3bf29c8029513862100915eac00224dc1c4724ae22c3484ade98953db6d0e1860baeaab594e701206be5e55a4271a800a5c135da64300475050c00a352b8139798b5f2548c90c22e44138eeb2ae974630e905247e2f7b63960d239ab93a38e286809dd247d510cb (by decide +kernel)) (k 7 9 25 0x280b9a6433a96bb469cde8252100456eb4084f88ae9643a5d612f3c7134786198841abad0b5230cf1485bce80239191a0114a4958660e34000c7024cab39a47ae97425f08f88b579a539196f903f394168ce59561811851729cbae6110b1d6e9e8157394109992869928998e76ab282534a99dc33d93500b0a296b9a005edba51f378b41443a942549c2ed4e2d1d215172209fd7f943a97e40fb4a574429074e110ced632c98085be31f1744d49ce42bf910503a916484d5a63b16b5e02449f288fc78a9c01ad4f897bdb2ca87e53895b52ac1368ef766117236a730e59252460ac45ad2f25052c2e491530ebb2438162d62670c6ec3216716a960025a6a704e89e2de65ae6aee4d49c6641735b40411497d4b2f0640a6841b538029739991d691687762138ac06dcdc1c5f74554200db65108256579df019046f9d2f93748a2103bd124190c6b9d2faccb12d66ddf7412e02088404b9408883d2556db0352697d6b34f2f4ee20724be98d424d08a53972128081080359b75d0221cd1e590d20ea44143eb0673925ce4d497bd359e7c200c36bba75f9209db1094a5cb241a928488ac06db301973b50be94ed723e7d19e1cd86c8c4679b7c87c2d1bff875b6d7040029644e3728b982eb6db410939f1ce4010bae8b902036850b99cba41ad6c31c8e7e87264c9768e076a0d09a6dd2c8b4a22dd2890845ad1d271241c23e12d032422ac45a44635a1220f00ed7ae89b93 (by decide +kernel)))) (s 141 (s 127 (k 7 8 19 0x1790a3002859e4daa4a9a19df25e1488cd46f86e4524e8be0ebb5d256790b01a3c2a31240442455e297e30112934baa06cb508a2260a490b546840444b964076fd7277ac1a3584dc92414d3500e80564a2493f8e17efae7861a6db5cbc52d098ad3a50f442202be0564a289433da6d1b40a786a49315b241256e947ac1a97ca0c0a0d48e1b87b6d619d8601840e9e955a3149a4d5e500205015ab9ae93608e7a0046e6c3549f82ad93e10b807a5a9de255f929b0eeb (by decide +kernel)) (s 132 (k 7 8 19 0xb36d3391b9891291e9acd5169b7904c2225a5d0f2e5037cb55fe1228565730998a4229ad0b01a5cc173a0bd51cb18e751e119f2af2d77892330c9a6d8a79d5277cde2126f8e088cc2b44c1d556f3496911df83938449a624e47a46d6490e830e53a5268f8ec99234c563d081d9293ebaad06cb649c16232e32118856a3be48842c9a45269c6ca6008e5a248709aa7227196c8040c1a0d80ede21f26b44b119c49362954c3062b447e3c5ca14f9d90094b0434127f5a13 (by decide +kernel)) (s 102 (k 7 8 16 0x69df9c30440304d3e8b6993054a9827bd1468820acc2a667349c9a0f14c11593d09e8487f0f4a266a20c94052d4d6b836462845783a40204b01bc43424ce0f3064b44211102fc108372615e2a57106425c19e5d99861966681884bc49a626be8d3d86e9415de228110cd825a685f172a45a7dde0c126ed8391611f078e2841216c351af4340283cda1c5a0d26a5213d3f10ee128e4cab49aedd134198ac844bb1cc09693d3bad26890863088cb9d034c3a6481ea9bd0c5d69b5685ce600a1a0eab (by decide +kernel)) (s 92 (k 7 7 18 0xf23c6e6538da05028c3d02c53b029f525d35c0d282b3c63c467cacdc691865c385c42426690a0926dc1e0283824fa689d225a261b700f3fa857a5668e2fa0934dba4e41e681a6834c664ed4d6f506888addc510c0f3793425ad34392868341ae711b4bcf024e56e657a12eb (by decide +kernel)) (k 7 9 23 0x5af47bd901f520c164d047e1e8f375a6478acfa110e680dc7e76958e3c5d6a1100179121929de45100e28dcf8b250236480d0685993a73f65abc657a1140aef003041dd70322d2929c995aec3cbb0845322503b629e1b97594d638010b4f0a05629a332ac55a841b802284213653a46293d28200246c5290b0c210d217ce7822ce68f08b850ea08978812c2bc1a34179ad52cb9e057c5d755f4d620f38b1aaf3b11982444de181e29350045280662b55915c5a5c6d3a8da149a63358608938bc5562423dcf9c8835bc1e286a00bad06bcf72c04985afb1cd8255591d0f046010e85f5a6da2f6c60b4d282331b69568b91644009af18276c0ac94cb8083c48ac3093586e4c27afc16dca0184379105ea3c6e4c1141411a978014b6c972084f888018853e7f5c90b2a752f165f4178704684d5709a964a20f2b3af43c0085da9f427ba569d90f214f47660e25c434a47cfa5655664cb6d57d1a559d2d7b25502a7db3c353e84ba572fac20a6237dba1a9455591c411851aacaad06207642ab466617437220f174e2465c020d129cc907048c284ac03d7e0441129ce673a5cb044e50b88fe6708839e2dd2af7a6a39188834a24dd239c296f98085e02bf2cb8934ac7a7261655dd783 (by decide +kernel)))))) (k 7 9 24 0x1f384ab6f845932f7e1d7422f335a62909f1804c8625dff481e96799141d1b8459f30a8b88d2c42233eb6dd6396e6604480ca910ca256845e65b641841b23e888a00901b9157fd5a193466444106810c97984395e6522ad9c5a0d53a17887918423a2705b2b52ef3a45310b275e059513fc98a235232892b4202908a0a5e74370a098f335ba48a32100446e3c6e4d1041b871e18521d0d307521930a2cf895916214a4959df4fe3e17009c95c694a90a70a582d481159a518396adc68f19a48674d79d2b17a65b1c9c1728b4972b9d2f8b1e4134a6697a5a0536b4a00e52974a4202b06294a5d0832d03c5265c6e7a4c90ae9294594d0a91c1731bac0a902329ea0f1e1a56944d4c4f3583ccf7bd0923c39ca68d620a6c0f400e2c06c883c44046e2b04801490630a2001ab5c8085bac569d0cb0a6e6bcdc8cce97e8dcf047dd15c7211049a4174f40911e36084da44f80af135cd0dc1232fc504ba3084f0c02a46897e2800f5a21975e00f60798ac05463a6989a78b8020c8b34a035f1d170332555ce8e666118c90c692cd03465f12ea1aa51181122283205c90e68944f5a107a942774d5917509f7cb06a0630aa2a4ae9b9813658e10ee28225088e894db50844fc3a1cd4a1adc78c0491e32c9a3c4269474820245774999014e2589465a9a20a32918187e3349528e14038c615eca21af33cdd0f0c3d09ec4a26da4388944a65ba81f44186e47242cb69ad82fe8464483585120d57e9f8f4d49893 (by decide +kernel)))) (s 81 (s 137 (s 124 (s 141 (k 7 8 19 0xd5e5bac3222dbf5942552020c870350f25791a62153b38ad944d37890f4595833d1adc9210743497ab10800b8e4c190e1a0dc3971c00210b8dfc05c13b82afab26c8ba2a36d22b648ba21d9079b81c9d2db078032e20d475923c2ce014818bc3d6c8eb0625957a9064c0f2a1e05cc2a0c079012a400d0789bcc820e240bc3b0c4018f3608f42e71b50ef41e2521048800eeb5262a02470ca43b0acf0d6004240712443dac418404812e15e80186a0c61c0f87a830b8c04b07758aab3d7499dedb6b32bc4d91062419895d206db4b92cc2c1de789d9cc4aeac47e3b51e6d0a9d60adce20a5b386b350e6368782c91bb017abc06789a878343462171d9b0d0688df1f508feb (by decide +kernel)) (k 7 9 22 0x356830c96ac3e8e8e4c328e06615ea2ba40fc61983c900b0550870c4dd357020056cd780345a54808180e447016632497f99847b6804c17845b10f30db4205d1de55c183d22547ac78150333805258dd1cedcf01e447e4c3688c144ef3a06981d088264bb2e764a933c780482851f05b4a2193ea66906dafaba8da03c6bced90be77a3ad0d43442897264fae070b5af2aa2619348655a42a719008754841fa689840dafad49c2c0bafa7e6d639c07c20562132a5e65c8532172f719f0319f441b99e60f6cfa8e7091ccdc1c34198b2ca89953e2f97690854f423aad458a0459609e39d18c39929044966a477a35152e964a5f8150081236da3cd074b05b4e8e94cb5ba00747e01410eaf765c4e6f4c53cdd6e0198861e2bb24848428f05c44e9880ce89a578a0b5e180d4c7740519e2425149392cb6724805d4ec3a066c0d429e90057a062a74e2c4f8fabc02366593b576586029275277acc832319cd1a7628ba948e63a3a3d35001ae27a70fa8199adebe86c3750147e3119160aa233cc02b1e706697913328986d012b0454075272ae7ca2a28e8820135c6033da154a5608fc704f0b (by decide +kernel))) (s 134 (k 7 9 23 0xb8ec006190cf1464acd522a245eab0520cbb2dd2040c2e412e8669966471b6d0e297be151c108a86a94599485cc31492c1ec619842a95d9c59385c430c922d9655402c068b44528f632d49d582676d960e7a98a3d432cb5528b3cd970a6d20be8cb90b942597318b0ea889c39a0c4e75485aff27565d1a27408fbab6c9d50281cd383452173c5e98bcfc945677161172b0ccdc5c327c5acd5615369543abae084805c323d08a5a042c4208327175b50bd15ee62173c805258260a06d208a4aa0891bcd02baea9104eeeccb2bcb30cbaa0b3965c58708bb1824e85920c8730249e4c121c51403d17ab32c3c597bf4e7999165c471b40acbd332bdd67040330c88d7aba0629239c916d32afd4495d33cba322099d173ccd9713c3336d821d55f85945e2996c422ba0a0735a6195267c5d1832f1c9055e4aa985d529064328835b402ea85065aec2d1c2a2f7403a8c0107322f9642172174c42e67289d4b5b93 (by decide +kernel)) (s 94 (k 7 9 20 0x294c857b98008ba8c82b8891f9f2611127368190c02ef34a0c4e703bc07900b1c8891e08da9b74bdd1920b692465833038d91e48bc0b42717633a2d154a607d213c843801591d70337fe08afc8bd5740420cac99d138c404973b5ea12b064e19d65d9c0d68128030c94c02c449633412551cef7e6b7b3030dbf5a575902b2193cca833f840da03109a5319b4c51b4dcab5ae66a17ea02e12362e06b8e2858a42704220e47383adf26d388b49c2e7f019a2992d6a78abb3aab32bcefacc4a50b81cb0e5038e3a528b561d9240cca9a1759524091c29493650706925c590ef7a1c42112b208f490237480e21730657d0e12739ab2c0883c71d255de961591cc61d60c1975d8de271b4410849a3c458908422b0e9948101cf88a9a303fad7294a1b850712564338242e545170800de2c271048ada81892578b6246aa41580179816c379b85a763e2849589b647614330ca4a880cc08c1f061470ab45b190e456c455813805b93 (by decide +kernel)) (k 7 9 27 0x17932752e84f4e08c390f486d42604ba206431e2dd18c391016e4908d872ee0108b186416103a33a170a413abeb252a101651437403e33a86be9098b10602bb8b07521c8a4cc6e31c3d05045774289cc3a133aba205340b90295e3d01bc9f5f938c36cb81d7f9ce07049c8f36e98b29b8310b91a01c8426a4f150bb10e804e7118bd5fd6c395116b7280f8637372731481411a479492aa442b1e2d861e0de028fe502c430f97c8234126d8386516dcd2b75a4460684607cc050e485abc4a68f0765a9c92b02ed4497814cc9ba6f77d79169d8846088419052278831f4e9fa2210c30a721d43bab3080b82771df52a75d84fca2910a8692e8e673086b63a8fab1e959a8495f282c860371088dff5b0cc81cd09c57a96a614cc7af1bc8084ade8c39316e727fd0118986b91ea76b17d94bde9c9f5c2d41cfa0a082dac5bd75664ee8c9f2181163639748bd86db369e8ebc91c66516a188083c5619059c44a6e4844f63c93d576021d18165939045a97a725b1862e491982221f5a137c9ed72302e71153f4e0de97599659525f0096b146043d02579e4022578608c0c5e2c538895c4113d243737219307438721007428d0e487a1137158e321b4e0f8b71c8216b060575eaa139c01d0de0575ca1cc2481bc05d0177321d9203deeb98fc96410085a58281df1c6ac6e704cab (by decide +kernel))))) (s 133 (s 102 (s 119 (k 7 9 21 0x18a3544bc023b1ab400963149f01f22ca28a3b2c5a4c8bc8a2d684c45caf129e0f15c99b833293b57be5128347212f4611296d16c4bb0b85d60db30c8a214403d0346add6a516a089f610d1f8e4c94079c59fcd1146ac2fae0c5853d489f1432513e44fda5145a129d0dc1d3464d4bb20894e890bb20d0aed2e849d88434428a4b32cc6c1094106b6d1de541a9670548b38393070c21f5231ce4d9a62e6575e556dc3adf9c0678323a9aca09744036e96f826510b29b699799c9000c925601929ab02cccb81d4d10919dac10b007813d0b4457f4c3aeed83a8bf006798406b8be8a8e4d8a6b97c62c2dab5928b1c864c56a670f5e090f32944c06a2b25a34242ced3a358301a0d36a6d8a516a8c215c6afa1bda53cae347e4ed5e67920c56400b5b2d7efcba7e25aec834ca61623 (by decide +kernel)) (k 7 9 21 0x931c92200cb13b48abf190b98069b69562c11e6dcdae40c1a02e57a292a08b4c06b87ada2bc349514d5e676894ca454930f9669c980d1206e608086034a9e611c0915997a91aba2184e5799ab25a6adc814c73140cf16186518945a1614398a1c9932260a90af44b98a186103dae697334226024f7a80a0b229c839a251e3c5f135dd417eb2108ef322f0c26d0134b4d85d3136512fa1e402a46528e5006978640a495ac93d097c5813449506956a834e5795199623466591aea86197ed9a13c5817e82a1512469d485b0109916306200c1d5c396180182d75096b4fc6617295e0f200411258e40402a7af1a0093443eba84193c5c8411f40821ab457209785599238634838516317220e1417310c43135f0d2bc1824b7d862281a54e87a013e0230775b1759c17196b32628b075317a9e064ea82051ab55e0549a6a7276c29ac364b0120a65e456ae5800da54c6ae8f3759c1a76c250a0306a08f574d58a6cd31484bc4a255a00d8982d1291303162eb82e36993299c0aaa0959e30b5f8fa2b1eb44bcc262c09a0d612ac2a82c62e268d185a643c45904b02515f5d4604683 (by decide +kernel))) (s 92 (k 7 9 21 0x22048c6ce1d0bfd70481a8ce2cbe38438f7423369161cc994d102cd065bd62e2d608e62a89f9969d1dd5120e40f75081462cbf59ccb4e5e74de885cd420f67ae6234441e8f8735d9224435181ae6480ac369106d9adeac91ea010f7da1a61393d08213d5971615f92ef7797984c58a852320421535d93732ac550051b6a11b6853888955060cf2b55fad548774736eb69b884548c906b7410aa64bfca0a688402828c4828b35fa05116226bf48de27d84fa16ee665ec46a55cde34f52cbab2cb984659edd3c30cb857d264c8298280b4aa431a617ae8d7865c5a2656341de4c994c23da658e700b21894d09c562976607a015d48b5829a916c1180d2a9045602a328cfd2e58d1d70b6c8d30a5974416780b69a80aa6695e72eeb852094b3c0795150470aaa43d065f174361914922bf0200aa2323aa142f4965904b4065e100d929a11b17e3 (by decide +kernel)) (s 77 (k 7 9 23 0x72c2b1623abb6f50178f03221dac1305014627065cc85856185399e951d5d6629af8a3900b4ad524b68ad7116e464941424b0f87308683a5ac95e5a80872a6a21e83204901adc37ac936560b6f021ad0abf344b51455ec194842c8a86e57b3d6ba8ac2d33189d504418a39735e96088cb41e29299fa0a80ccab0004cb1e8288ca41139388af4168cc73d427d13048e26044232572e001c11e80836acb904bc668aa13b18b69d865a74ca22255ae76dd0e4f894708610918802fc7ea0e8e286100a7cae77a61c08088e15623428c1c887159e32d1f3f03041401775cac88a5a156add60d0f220aca1c9d250518312028317454e4aa14e64021a0dc6915d19e3522b2159508ef30c2007d14ae5c545e3508c95968a43304d246557405c13458e145a99a218e147201c5fe95a40e146f4ecbaf9b8c50c597e0dc005758471901a0670e4007c3049d215d7a7079425b0c4168938325bad866a2b408e84b51832823f18ac8f53753420a20965c543482f71a28b27220b08db5f80df29820ac665a13 (by decide +kernel)) (s 87 (k 7 9 20 0x352dcda43e4400469198a76847c3940b4729845137c0a0906a9e200650ac5ea7890b1074ead49d3abb2158802e4813f505c4834ad7214151a8aca9d506c9511780d1c5ca80b82609908c510059c5b58990141ae220357d74b1ce3f8415ae8d44570a49b028d414b058c2a6648ac56e8ca377c0813235996a29786e331bc7c445721915b2e5f94512118658e4486994c08301a13c74f8c10a35885e53a702c59c73280006a0aeb5491251ed1ae8520be38c8beb6da14d0a0471501763744170a07c5700870b0249698c8bc0fda04c10a91442416d53046b4db42b250a00b08044ad4286056508ba327adae580a65340058321099cd06e65a57167489a000928ea00c8158a7eb1854c1a025bafd28c4a70cd508cbc4a50c8c48ae2cc055f0dba02a609170e9242362eb26432825a684248752af446575210bf532d1ac0174c441faf55304b590525c442ba2e114811b0c9487e3 (by decide +kernel)) (k 7 9 20 0x92c1b839128ad0dc22f592c4224e9f4204bc6c119b2c12e840afbad1923212cafb4822d21329b749a4220a34082a2ba89f6605884adacc8278ab5e68e840e6f513eec9aa4aae86fe84b415347421c4e59cdea128a618244511084be8cba6dece8fa016f5c53ab1456a42805f8f5568c3066413f4cd3ce25046a6e03185d7e9f4bd416056106835478123c8063ad7d0740479d037faa1d016574a6648af5446c48116d825fad684f068b44288a6da0c5699e2e24e1d864e2688e6f8006d653d0290c5074f181609f48b306b0a8c3c761a94095d787d8ad4c10a809400ee8c9d3446410645c0d33c084530b4a25aa1974e0c188a9c961b5cbeb68844fabb50d42a26d2bb5d0a9c07a7a9921317792ae85a328c3221490fc67980ea5c61e0826035aac31029882370ab9061fdfc256bb61e41573a12d195c15621d70fa54f53470fa6205330dc4da0c160eaec2795361a14570a404fd1b462427ad5210cd512f96084f20e50c9a92d08a99963914ad15761c82521f8d09829722ff179427a11106daf48220032e688be18f4c5db48ab8c5e3be7c00b51b14c64d3d0d59008eb821336990319ba124808884b4abc9147208ccb205702004844db34f5d5800a025411d0511096d5badf074146582cbb108a0ac73b619c08a098759c064c5a0e8b (by decide +kernel)))))) (s 127 (k 7 8 19 0x146a51c7afd097eadccab5599e30c8640934cc05566845ec02bb9e0f5983cb5d7f81855e50b357c685865f385429843868459b2422ae36b0bdf89055979083312be07c9091a178d8b45527d50dcafc0338556894a1ed9af61918842c20e361a95ec9559585e19203535e16c505bde6a621316cb8248c3aa527ab6995441a9983dec6d0df8a3628348c6e38be5816f824894e47d603456b8aafa666c9c66b49afc4a38c4b212a2563bb90927c3654e59e0a38e0dcb08c0da95e832a730704258a66ac59ec2d2fc317a9cb3d979d3812d86f9fa2124e2b54b00dba2c372d6cf30e2b15a3ce19001d0d852be12b3430ec21550536bb86abf1a13 (by decide +kernel)) (s 132 (k 7 9 23 0x26d9a7622787d0978d85a51385059c723310ea46271a11281743a8c0dc8ade820d5b8f41a1003163e484de23eb040f1980af1c26ada50dc00ac06e9ea4831c29a9990349b2583fcb940f0a3489e9be54106a6239370eb88cc5a11216a3519cd70b59b9932acd7ab15ee4b20b81562dbb58583ba09dc2cd62e14ef0100a91b54e74258184774e1f459d38500f1f50398344386867923db6b2ba3ae1f4c3c4a82475d4a3b690fe949a0eabc4825146282c8d4066b03ba7c0d2a05842ebed37152dc49ae4719dfc3584157eaac08837c603698834c92e82c3a821045989ae0692ebae24cf8d5ba8d76313888c925d20d7618e1812e9c5237478c8b3c8af178d18049b799c6a9ea3b36c8d6a4e290b6e913640309c70fc4061e0e547b8b1b86b500d0d1c99ab324961b89c82c30e4e3f1f5a13 (by decide +kernel)) (s 102 (k 7 9 24 0x148a5c999192ccc5cb45e614126de2c210a094e584e5f29788b7c1ae25e193fe4568b53943c68a8b05158d0f17803f1b65e11365c55412c1b3c21983563c51e256158727834279c01aaac24864c46235b505c28d40344f128d0064b188f1e2e913895c88c97b5d9b6d01e4d9a7001ab1a16028b6f3692283c9a763500466a91601305e86bc1e8d167d68901e72ad657c1e0214c1953e8684684f3285e09a35693441c8eca1e311f485983ccd357568ac04ae379c7801086be8c22d6608ead0615d6db611253de22f38ed604b8db450e5e31e56d827a34b9c419a94c44d66b596e71861b29160eebbda8554e22cd042726832acb2cc9a4d7abd12bf98415c4173f3b0c4816df00109bd56d0af08d25c118b3f4d80a40217864cb6f0f3804023f25b4067321ca34e9045dd58d55cd103baf06ad0873d2eff9af40a026238935c65008e21932afeaf2e7b20055c2cf264b864d13645c11d815b14165704ac5d0e6f1042f309d90875d78345a9b700d551a82bead8b44e03209f99c67032417d7a21ba3d0284fce422cae415f20257d6c5950cd2be9961e6809a8a7c420e7b2ccc020d4021e25e0032784792ac025695725fe0f00189b0ce9098cd639d10127a662ebc1b84842af54a5b0df8ac212c305048863ff754e1d617842e9962645be8c164064387d50b54081a958385963c014371a5cc2ca66679504002f32be90bc6d0acb90fd11354d18d0f5f519354ab74a2a59fc4a1325456571461775a0eab (by decide +kernel)) (s 92 (k 7 7 16 0x72ea487321e60504b5a5d70566168f566f844108f4e2c869832f6341864c2578219088410d321122e11108e2fc61594d7a29b358a469830b69eac82b8b464247dc01535d94537355463b2e9cbc655fa97045d61f4108478202a6fb22af0bc6f12f268a8a695f0c4064a0e45ce86c0c2c478d8b (by decide +kernel)) (k 7 9 24 0x4a6e8c2d033a2c78c6eb62c56e8e22e5138904fa11c53ae2b9f09654482c782b64afdb40a0f2d8aca1c50841c65f96535a3c5d41097ee5236e8d6b108eb6d7e3a11e129ab342729aa39b61a6a09f4703cb241b70e6f54d085cd6cd5079c51041993b2ed70eb2f1660faf155a2a8ecc96a8827d216d9fa208742f1044dbe2ab4db04d18b4c06551d96bbc68514410988d13209382ad4465b295bb7d57804156d43c50f35e835a687957b520eeb22cd5c9889ed06b0ba5a7042bec1e44e15c235a411d487aad150e2eb860e4274485e88c42167151208ca202fba60cbae1ac45624d81ad2c82f920620ba350608baaafc759dbfccce2b3cf4c1cc4e255fb49c8ab0c0c232870d46ad0ab21de835b4610a08e514e3ab12fd26184959f598e38552b18b4cd862e1f35c9659c2bea969dcf42bb84ad06085e818854c2aa09c8d5630daf3a8b48ad763178c46797a1a001adae1a13c7455e8c66411683d926b02adeaebc1e17ea84793cdd70466a0a68f18885e5157d560f2ac80214766d72b1410f38510b0ac96cf1d5570fd1543c382326b3f5e06aab51a1427d04e2ec1285623f4d12e7edb599b12c02b102b326c942bad073b79925808f39f86100f5d183008774f359ba1653011556028d383f19a7ab62e1838b0197514c97e25389b43597c570cd481ad41fcd638016b8450aafc76935638f38208f1148b47bbf04788a8222feb91ac56044102834acd1a951fedfa7618c2da1ae1dd7a80d11a5aebab5e99100500557e34a60d09af3 (by decide +kernel)))))))) (s 133 (s 73 (s 99 (k 7 7 19 0x2a44434b93447c1044dabb55ac5450847028cdd7b9114807340cd0c5d191f1cb0236408158102548a89710ae10d1ac88e4045074cd274323481154d654454f32ea33c5150ef50e037c85604bcf8b44e951089152213487df1cbc8ab54b92802e93f472e60135da941599373 (by decide +kernel)) (s 87 (k 7 9 20 0x14916d28016911ad051829292d257d938820c828a1488cd19005a2dd21631ea430b402b139e06463a80bcac717d932231162c68b40341a65a90a037168a543458544f8568168e7685310c592ed376d7119f52d729525218002118a90a0166525aa62802e7e0b529724460fad8b4db8ceaca31c5e500a33a44faf7796834af163ce87b70844145219127088382cc9d9017ba578733601402112934b3dab41422e6880abe0108949a5acd225a15c49618510723eb25a14c9d6028469f3b4c9b1e800b218ad25d60570e698812bd3f7e8fdb540242d28aec4972ed7435d88c326183e807b4e3202098fd465f494f32a5f42362f36eaa93334aacc832027d004a614e2e54a8a7a9089cc358af81001a648cbb0c30d0082a624c60eb26247f5c67692463ab04330882001ad684e33250c3e150510111d12b58d435a9464a66d05181d0ae96112081ca4922c6063958e08861548023a62348a395ccbf190c9004dcc888ce1825a9692ac89c086005685001d28df69d73a61bcb1645a712537155035157061401951032f92075054a4eeb (by decide +kernel)) (k 7 9 21 0x1d6854521083489614ba75dad3b504bebd7880611a884ee8460ce6dd056164b54695714241564b12304ea756c35d3c8aa2ac2802d88c26843b25a2de90eda12dbfda30e8a073e5a56de585b85965ad1512d2cad0862c2a9a7168384d9e7490b4438010094524cf21c009b9dd645fe4c8296048c2d7d3e486d0d293ccd1e64c2816aa149de409b65408ef2b3447c39bc69148cc07244f50046e1823c0065960f2fd740d4385993f335c0c60f5841980c8e584b42208076425a9344b5e348cb2d004e17a8c11258e5a0aacb0a2840081dadce5be3a700218ace91821d9796a106eb40f67901a962852e2ab4521059aa046640279197496e7c9f2b2d2481041b9c3d524cd00224d31a6e15775d13358ad1341450c47362928b5da43f283db64b0949da82bf396d35acf9a3445a4b0828adb616824216b0a028a91d30e6880a06cf182144419543810fb5246484ba5af7fbcda541421088389c5ea504b2cb515b56b526b36282b810fa848d40502cfa20a44ae7c3084ed35f92be97ea05a0a2d36d9e7c510983fd1f18b07eab395f4ec11a6487ba755f069c5dffcc9a5649412d4513f2d2b (by decide +kernel)))) (s 99 (k 7 8 20 0x690202115d4ed8a10e22119a7988776216d0116922e853b582479e294756811be48005cc8f1d6dc065e8ea8afa6ccf4966a959760fca22890946aec65b9cc045fc03a802f6a4010c82b79abca228b2e438472aa2eb68e10bd1480a225af12634252d29214822d54a02c80268845448435c576331bbdd79ac6a038136a4284a3a19c29b4e26a911d12828ebca033a108435c56c0abcb (by decide +kernel)) (s 141 (k 7 8 20 0xf37d778852105d0830fcf46a850d311aa4d5cab48a42312892b1a2e688543450158088192466bce2b48562896b4c0973d30c4426eccc6f9c0395915e3e53766714d7559f69bb1302131192d51ab40a00d5914d48ce6b1198b4a60d1784402283bda84b70620d68117855c27c710117834508325afc1a2f0899c2a22620840c3bae0b0da75c228c11be3204739a3d799c86312eb2225da05e835a6a784511bb2d7efb4d034222f0c7f229c30d046d42c02342763 (by decide +kernel)) (k 7 9 22 0xbfeed23012c7c921233684b84b1f150952026a911443acb949862428ab5ea6ab8d597adc9e0891425a8a6705827488c724520423521d4359943a32ff3b02b527a9f12c73e19a4b2100007c8ec70bc106ad2ff0effe9f1064e9916cc253114ee0528b58fde3be111bf9593936791aa8199645a6840a028d20bc75291148118461c57f34c5728828d414806ae8423378fde76b3301a57a5d5010b26499a92cbe70328bf6b13c07761129a84f2a20048c75c1a4830490408c66593e4c9012d3019cd99ac3c260920211b16081613ca28e809c2eb6b98a2d3c10248e03bae969ea5c650080835751c1ca00248baacc8ba0a01239f968cb2e84f8b0c9821fbf276f531d1ce15487a31e5b3392c5a1014733a6bcd06a5fe9c0a5a03264049611119b91405108a41b4ed61254421802efd0f505c724705aeb98ad0e41a14d3a13f408722d239e96b9de0deecf109e55e3e9c12d1c9ea20688785261992dae04009e89ad998e50a4a8b69a5a3544eda3f3905b4506590de2ce690488759307c91a013b7e9d08d19e6703b3cea095eb0af57079e2b22b1c252f52e5f19013b831a636c69635f4b290d9ca032c9a4b4c812b8adebe6e8205ba291524e4fa1d1d629249598d99e5d13 (by decide +kernel))))) (s 99 (k 7 8 16 0xf9f054273005592a021e396898b0a5fc4043812cda259f88147af546b65aedc410a5c8daeca490146a4011e2ab2a8cf53cdb03cb7ceb48bd51e5eed97ab4e68895c6f12249058349038ea5ad86035c8308b14192402f548691e074a560f1480b12ca8294ac981bf355c68ae4b88301b0dd52a8a89ac43e80a213b28681dd8ac02d42e5e8c4ce112d2b200f0ab1ae2b (by decide +kernel)) (s 123 (k 7 8 18 0xdca12b7d3d739cee1d55e5416204ae14a90149060e5bae3fe48b35295d416851c0aadc91941257dde1579d301e32023bfeb80042af05b27e106552a2f003b0eda6166247557e648393d2d096b84ef2d5f9637840074a5b9e988741e6d1104f227258ec9d033569d593bdd55c947331ea884061f9246aa410bcbdd970d428634890389c825e963439b391029e356b4a4f2203203509635698c5b746988742ee448063072d691d20d2b8acc6b33 (by decide +kernel)) (s 141 (k 7 9 19 0x2523c92a25e31391944e75e0b6887e688684a2821fb8d3c00eabfcae76819a85e392eb94b918816ca7283aa8417e659d4fcd49fe7875589ed9412278baee8c74057fa6280cb27813e8b84c91488aa421f8c78381e754b21a62fd57bbf068c38f226d08ba5556f659ae060436a078dc21d7e65908eebc6797a9618d6a634a403aac1727a5c8e5caaa7e3d2f14bae4b6d7ea290e56425f8cf344033c89f6fdb2c2742f0c5a2c33a0245660f27c21479d172aa400e1eaf5550cd3e5500e18d6c3466d968bc89540354c1f319bd025cb2f190953e3d002e7562586df230eb2e4d0684c17ab591e3ea21a0029e1c69d38a2eb32312e13e37ceece845590d0cdc66025d75c4d8a71828b11d52114f8834230d14f96584c175f9215c4b528511f9c690925218b8483140d24dc279ce998db2cf86aa4e1483403aad2b (by decide +kernel)) (k 7 9 19 0x1e72f7e4a5f903c270078c820235be412d3c950998cc6b3331abb78a4858646109c5720f207a70415550d0e83f9c8f52a07f508957042ab32bdfe7239c0d4b003caa576955e972036d9338fc915484d59a6478792adc1a83cfa11757f924156e478650911d414b03c166de84fd64013308643746ab501328a8cad40823e1c5e13142b5d62a80880278b09c311b5f8d8b59a64a5c2b28149a8c92bba2054631cd1115d11768af2a5cc9808caeabc58ff1c805e61158d122067932a2ba30cc2ad57cf4a43ba02d54ca8a4b69aac44e5312b69a4cca2524958ca8f362c9a081911e5c9155d66484b137f0188481613944c34180c1234a4c40146b1fe922526970087c4aa34ca03ca85347813158b4d1296c39023c6fb7886ab6912929963a51e69fc4fc619520c96e924b2e75a50c200431e9c062c5be442bc30b86564f38998e0de84c362f28ebb4bdc832242715af3 (by decide +kernel)))))))))))))

end OMA.W315R1H2R1H3R1H2R1H3R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.W315R1H2R1H3R1H2R1H3R1H3.closed_to_case OMA.W315R1H2R1H3R1H2R1H3R1H3.closed_root
