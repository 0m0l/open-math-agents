import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H3` -/

namespace OMA.W315R2H2R2H2R9H1R9H3R9H3R9H3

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
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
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
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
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
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
        let cut := Nat.mul 512 f.size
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
        let cut := Nat.mul 512 f.size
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
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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



def initR : Nat := 0x8002100000200000000000000000000
def initB : Nat := 0x228242208000000000000000000000

def palCh0 : Nat := 0xa9b3b9b199284526a3afaa25ab1e1f33a8adaca7642d2e24802c905e2aa2a49e7031657aa6322b3d37986c779c8b495a607350a036a167769d9b79834a6e3c7e626a585348842f3b4d5939525b565493477c30448d9a924f4b38974c958578868c41914e46409687817d3494883e828a8f423f43
def palNc0 : Nat := 0xacab9f2422aa4526a9af1f28ada4a3a72ca8333d702e312d6c2b9e2aa05a8b9060377665329c399d367aa1a29a809ba65e67305b8d62732f7e798398775864389350594a6a85493c56534f34963b7c47954d4b97924081944c4841526e448c84783e889154467d3f424e878682438f8a

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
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

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h87 h81 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 81 ∨ i.val = 104 ∨ i.val = 109 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
    · exact h81
    · exact h104
    · exact h109
    · exact h123
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 87 ∨ i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨
        i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h87
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 90 (s 106 (k 6 9 26 0x1aae14adb22c2cae9cb1602d5d1052fa1180d53804671698985d2928e82e768a99b5c4f6d848a2470922a83e0463d32787d78c1eabba85b0b65ba104e54a04b72a198e56ad32ad15294b3866b81a54a16919349cf04ae53ebbaa5ae380526923ea0e548cbac0c4e5c337c71399492091e756af312ba21d558cf2a581c59e54fcb26170a9a25b950f4788901e659fe94271a9084935b6d8268e1a94374105567a872e13475b6cf425d550d1612231a2528618170dcd2a1209641b0973003513dc6cd2005c3b4cb37185cbfcb59c11034e72a61088c1513c008eabeb4a35aac670c28e2106894e1929405d0cc6df26855649107a0c4e5a0e1334874490b248ca30d13f9961c8855093d18e6c882e805825e988060af56d8c5ad1292b9cc18948498128c799ad4ee892a81cc2007a1e3e4de7994782553268f04222e6a67b4caa04add75208b56443d1f27eb04cdf26ae0a5f27fbe51aa86e1b28c122e6c97b8bcc48741c096630a073 (by decide +kernel)) (s 88 (k 6 7 16 0x59af5589808469729aed955d6981093cd80840494a2482b8742d5091222982525c3281c9085c0b50a5dad5ac3e95cbc8858716b83138a096d73ea54076c0e2802d8679f22d157e0e5f40132a00b0ac7e848c44e6790bc0869fe51814958ad4605254d793e8e49cbdab5a16a99ac27242e0a4b341bff3096bea860b7a8c5840af4683 (by decide +kernel)) (s 70 (k 6 8 17 0x8564a5ef4a1c010c76048ab647025d4041e62a0411a361ab4cf295650216e853ad805b0d36f6c1188960544cd20c0271a96634d528c6a5150e8d545ff3b1bf4f4a99acc6a578fd315568c2b59ab4622cdd1c712819e8d31b34c4b7502d0789d1081c5a6224ee8cec43b768b454d93176c3dbf5339e88bd540026267046a106142a97dd3189c1ca704016c48142d7e37da34f1801295aa5680b50c3 (by decide +kernel)) (s 64 (k 6 8 20 0x212e119a7ba7802611cf5117d944b20071142a8afb0700b81b8980c4ea8098253d380aae64a1c8e7740385a075afe406dac4aa3601ee885c2d10a41242d1f258a41555380b642ec2fb0700b5a6893aec48e38a62e61165c95cc1ce499606a25bf24976b18857c0d424d04b0542026bcca6e0f00157c015f10839bb0e9b31219a1cf870a579313eb99257598d32e30809731aa339925342a35aae98cae34317f5f248fe33aa9ea88004e548d30093388492e6124718b46a02b41b24e867b20642d901c5ab0c030a4109c2365a684d918880d04b19a433977a58a18807a335623a305a6f740058f3 (by decide +kernel)) (k 6 9 24 0x10e972a920e62a5d02ad9358467ae790f1837306e0f2b15c611cc069b1c22dd15016af1c5d153498f0c6c253e1282a52556394951c6335c2d079833bcae65a31c0975e4e2b9cd3e05b648480974dc43c38d9703425965512969c0d05b3f2e8c6b9b250067f18289379a74e094916879fe42928cff94e5be2a6ad182d5a1e382a4730083a2c1347a93923b82b0889ac05a041dfc0ca83c319a6e8a8a8948c9128085cc2878334780b343bb8949778b9a802d19d3456a6cc02a2ef6525742431814a7c624696e0177389443ba389c420af2786a41b8d3004d43cc19b6540f186d944d3ccb675364089534fe874e48b9a29c91258147930eb9d93d4b7792791734242880d2435404e0f7026efe46cd76127d20d73517cb4897402e1c349b365563d7101217021e85013d2e6c440c1254e1020f331c645ba9cb054e64d72cb20538fcad76e774d5e1b38483f52e0b1018926a021e60cc16d85cedf1ea4a42d387cb479d9316c7189c76acc6cd1eac40718157305a3ce61a5e8840d201e4010d2b9ad7861d56a37aa4a0151775cc07f54a839b206809a42e6b872556aa8946c31b4781388e383871736636e2e5698ba507028160eb9bf9c28814c423f1ae45819206c4ccb12a06e485ad3a1a1c33906e4ad425a7c7020975b4d8e55def825337c1b08392d21e1c5a6c3455cc01a97205df9e4a223085316933e74211cd384e62ae2afa62a58bfad2a15c5131ee5e205f98e589dfe38d08c415a0c8b (by decide +kernel)))))) (s 92 (k 6 9 21 0x2dadb5b7c647dd72b0fa0a11f84a5741ca6317010a52db51bf140cae89c52589c5454ca260b0421578ac7a54128fa53200338ad96c0de22a124ac11c0675dd520b3d88c7afa1005780cd2986a5455cf400d9545506905a3b954b5241cfdff48e037cda9442a9f8342ac8bd4b302895955442037c261a0eefb6385bbd63304a58981d04642b472792a4c95168521cb10076146341da232cc14803b50e907afd01f79547423f562518d3c6ece1344aa0e210102ca4d774e11807440ea358b00526bd1a03a359a36111d07702718252e08ac6c4a38aeca90d0e9c02c5fa104b1eb094cdb689166a1108074c56ff52141d2081833dad46fd0d0ebc06696d5e0c7e1d53195e8440feb508e9fc073ae7172b5f85ce4e1148b52ca602607f5c10e71925c703e0c3ce94a29f92c0e6a0ab6b0a06afa25202f04198a0a22687e073515cbadd2fc36e548956075127d3d41e0959871478c8b65bf7e7309f6812d616d7b322e69412c926d1541699ca0928f3397ed2c8482a494603a5296451107365ea0ae080b8a3c2d1540dc663 (by decide +kernel)) (s 96 (s 130 (k 6 9 20 0x3ac17f178cc6a10040971abb9e5f11d7e801966a942128b910a2a919ba881228419d7a904fd012f14840150883d7d211898884a5625ad567c4b1294875be72b352e0f7fe2916bcbdad151e4d43c753a604d488e2f2dc08dcc21e192968bf5216994b8b5a37a118555f2c8510752126e1d65b68823cf0261657c5fe5b8940216d82497940108c5ec8148a75f2a4a09c92b104582d9a2f10255787a130daa21a30a8a09abf2f0cb6a83988948017823c41712965775da7eb2b6a0808e5134e9020b29d489ec7a506bb40472ea939032ad35df321ed6c52aa02650c6ba11d17fcdb3744a7d5372a9a2cdfad1b32b2a3c15797949569d4a1244d427442312f1a6686a32e2eb9505453a0eb5e5a51d623558044cff7328e7963441957447eb422518d52ba3d7d2c9c581f421908e2b460873b0595f4d925d20839c466e6c5a5e7978ab169ca092b0acd54947d6aa811e384bd6316f503c426d74a8b7c66454d5a14981743 (by decide +kernel)) (k 6 9 23 0x2370308beaac7f30b442dad15853d92d42b4e784d374e6aa4c1a10c6913711bc0d42112937a0af168876b096784a38ac49aa344a0a02cb854e422df117972ef81bb48e45ec5d284116042469e1dc90c5c41d349942494c301b4dee5132833d4a22d69194d8b4bca25174345b35ebccad295728e9c84645d2e5e202f5144e49cbaf08f365a08241dcc242f10824c5d28a9ba68bce14048413c805b442405232b4aa1fafd08a22af84b5a341e29b2883401140449b140bbd9604cce02b1234210660adee651c8efba822af9415c1005afd7a3074e648248e98273f5d00517c12c11cd7ea0428163415a15d0fd4b9b2c119ba83afcb1e6ea05446163289443c384b6118c7b95910866d0e068ef2bc122d49f19a1a3614a95b2743104783204a45f88942a6bc061412c22410938c24b050ba804bc6a09e3dac1516956cb5a6fe0161613a89cb1016918428704d1c64008d4709ca6e2f0b88c4768b424b210aa614401872d64978c1476b95000a38a562a95df966280c476358895f8df2d4f788c0c53432c0c549de2fba585ac52bca91046572aae8b51895c3fa5a051bad2548aedf4ccc143d1c25aac9a72104660f3f2f6b (by decide +kernel))) (s 98 (s 84 (k 6 7 24 0x76400900886af0892808812448484404a32ad684936092f009a4a60505b232096800934e9c05b8ccc767670ab275af3063c5a60441abb6ecde9c2da4368dc3a5a774496a05698b079d2d96311d00352700b066037492b55c2daec64d27199a548dd40023402d12216aeb99cab4b21210e087c5a3dac16f113304c25a38dafcb (by decide +kernel)) (k 6 9 23 0x18ed2030247a06f82454d7a71e475f69ab21a6b5a9cfc008c499d4424d188351104cdcc70b548418011a8340f73c80e2bb5bc4ee0b16a4571862b538d476486114999ac3daa400f46d643f574e07389019c35cda6aeab557dbe482a20117bd10338a22c86884e3702f554a0620c16f95577008dc6abe18f44550f95182186a7071156301860cea6ad01984942b52845120dd95c31e9826aae0b6d1eac5709c03432627054f50c178494e941817aa2780f40c3a19e6cbe1f4dfd81cbe377da55803cf4452af114ec271b03ac93b46c32f27cc505660d65934d5c2bb9a4a2d489ea3bb08738f0655cac20205a68700321d9623705ce4ab2f585ac49c222a85b879d51270896b0a51c87660c2db24b6eb5484a82744491ed4382e681df4414aa0cdc759c0bcc8a6b4a6ca8c063575a0af5a1a84e01494f69b535d112b728a6f3a6e71268f1921d2d4eb365148dad52eeecdac2e6f5a70ac7e30292a68e987c1705a53daa5d29825e4c2a2918895a2518538c89075b518822b95ca2d0908a26ed6518be0c2f44a76848ccc28e092d103572ac51c10158242a47e9aa491b048a4229502115d048bce1dabae56e7352918bc1029082242d2389483066033cb83ae34d10885a63a3a3d570755a7d2d9a2552969a18a99f0a3d5497924905a9391c9d26d7821a0936b6573891682818996a3d280a102400c5c50d1290605853 (by decide +kernel))) (s 89 (k 6 9 23 0x3659874049205005846c0500127c6b4d18b9406b64a99f5b95940a54014ec027444d2ac42b3d7d841495820e95475b90acd0ee16c5dfb86514e443c2979761d9a311274d9a60cd5025c0020161b99ad80a5faa0c79b8e69b9b2aa2004e27aa0e89ce253435b1d2d5101a354d2891cc62b04935e344d8e79a42dca26a433448e9894e8973f2c79ee4576e59992d8abe38cb6a82e7f0e84949c07378fcf3180dd02aa5a3841060b99add0c20f1b192d10b9c1ed0c78d69d0e26b9e6961dbe1031f6db0e8ec35b245cff69d77af29251b50f33ca10c884d108f24019a0c11249210375181d80384e1e0b35a12d79266838cebb518cd6da8d0d9d84278eeb9db44021d12604d6b4ba2ae0b4a489214371b64153a605143200c9271b278286e58f9608e474410e02e8176502af23cd2074f08e5db5ea0735824eac00725a7990258448916ac512b286e40b0311a65280288b97ade0011a8fc645f0dae79f6c7da94f588b6cc202d18db71d62d6b4418f2f22007537ca48e93b9ad1e74146c3 (by decide +kernel)) (k 6 8 20 0x215ef055c9a15e254292e10fc46be69c0881cae50c1758130f23cea68ac904815c72429ad180102d3b18942400712a0b9b211e738881b49bc484b66f02d1434084b4f17a51058cd75148419471118bdf46b44a5278ba7354a0f6b74a0503483d0f2618ac1259949c70a484b90228d1846ad44245624954208467dff450a44e20f6a08068b21a994c0aca104964109369478c16f8e601058a0e814e2c6c3a6bd730859417ae6594e45351b2269d3167aa964b5b9a2ef310b9c0d41faa0522e596f95e3130ad9f52434e6456520b25261aa766e5350c40950a4a4622e313d0031e775833 (by decide +kernel))))))) (s 92 (s 110 (s 79 (k 6 8 22 0x1e90e18020661efc8e11312b8742b588b4ea59ab5a010c3f49974943c91907114e8c8b4df2449242070c9b805d242bae3531c894b3d2206861d95cc2cea3849460130b49883d998dde0975d48029f988dc2d2752b9d52099041cd108f06610168236d73480969b0c13b460082ba8cbfadf6933b96cc2c628813369040c8914d12ae1bb5856384f421ca02816c8cac586376573d2624864ec825a76381b658c98919d2792a6e909645a6543b33a5a78e1227c60a58a4bb1dcb23a98e77993b83dac4516998d9279509da20c39b4934f5956106a32c2d342f122446110092cea4704f62eb28c68b545a40be93b853883535aae739210463865092c6325eedd23d4d0f663d8528a2d57362603 (by decide +kernel)) (s 119 (k 6 8 21 0x1f27cc389158079043680b5203c30c62b7e11dd303acdae5663082300fe048e5f52016c1386de2c223a80ac3181455b37afd768422a9ef58c66654820e01faf4807e952aa7908a29f863bac95c6bb3fe41014c6047cd3de6e534a0927893912e90f58c822184075a3670aa90492603a5299d6463dac13a61159975970a7910524599303dbe041d67c7221235a983348cc64ce221512762c761336d8e99d21182584719f36b91a45fc8a0a6a3 (by decide +kernel)) (s 135 (k 6 8 19 0xadabc52baaa2d0b368c874f464e9c02ce1846210d3214d2820118ae453c007db078a191d0a486026bdc90627b525d8f5523a43eb80b07c03420c406633446d73720598e5d47ad8915ba408c68c96d6e38cad6d4149190508c56cd73270ea9491e9270e79d230c98b30b9f1cc9064744002334bda05a23ab576b498905b70299f3c5b1dbc6293cc96cb040c75fb45c9cad08e0133 (by decide +kernel)) (s 63 (k 6 8 18 0xa6f56d7c58b82c5caaa1b296bd1b9916b029ed4d33840c6993188001d57246d34b924b42671b449848a586e109ad28ae194e0b3e006674b60d40a4d5f77291bd6fb45844305c738930bc0e6d2426a9242962cb8242522552490ac6911283b47702d638fc6330cd80afa6a7896e6f445d25a6c96012ab8b47a0a60ab443d298a46280d612ec66f424e075956c9228e303a11b23324b98fea20059cd7a5969005a5b8c18e201cc5cb23a12dae10a8ad938505e591424318afd0ce16f2c1262528b9b5b51e84629df05d5aca5ae7735e9587cd8b01833 (by decide +kernel)) (k 6 9 23 0x73707512768abcab658b3f84891b95147162f362b834c2b6011688dc4b2b80b0ab73b5a5231dab4523ad70c2371af04b1192ae39f2c89a72b449946ce1b5cad408cfa7e2578d2f0990f925cb6e495ae830b18493638cab1a090c991325aec47818a5742dca88e4c1c9d5532a53947cc2ce6b0e491b4cbb0b415f23124847f56f245444aa6d203a1a195871d96e930043611e4864523a321a3d4a5001cc01191f372f96e9c6dec432033e69d65050f97485390a309a6a5d31309933c53a0a4264ec5d65317237a7d96005cc5da9b4683b8cb623d6153321b74167551169a88434b63a569c752b1a804f59744315562d455d133fbdb2ec8a9a004c34dd3d30b4875b4263537a5611c280b548da6342628a8a38b2c2b39a4a4c31c50cb688e47d22f9963b4ba48ecc9a05392a5f514cc7a5b37ac94488b98a4148a1a64c32623d4bd082915f4c707c06190ed323e1001d6dca31ba88fcf8349114a46575234c7237b81401b971b41b1cd4062f3151a6115451b77182db0730103008647cf8113cd202228684cba66551cf85c32b6da04220a615f640fe318e073ac1687b402967c32fb2c3b203927822848949792442dac2775e56a448b36e9800c19e9759e06c32262d058e25395f2e91176321ba78d1a8e9b2cc42cd6a09085661c6af2c529f172c424e30670d89229157c0075ce0b (by decide +kernel)))))) (s 90 (s 79 (k 6 8 21 0x3d32ccc810aab85cd27a0518d00e643ed5a72cda7da5c7e712d210518c56a0ebb68a2dc0a2f223a4d9a24109955cd22605012b278b5e2c11eab82de940b5a7b5436d88b439cc9668c51570c72f442b7dbcc1c26bba74852d1b331ba769ef266520cd2c386d4d68febe5eaba71b99cad80730231293f4e2520219f6b581c90214626288728dad6086264206d92a0271fa824ea21692268d6ab980f9569d522880e148008416b960f7cfbe8843889cccaba0e18c69e305a45ca770468fe3913700bb804da5a15763 (by decide +kernel)) (k 6 9 25 0x5e5c077624240c42a55b45698a123180da62f095ac14d70886246e366b82f2a84b889d4f4681492a8bc6e3d631dfa7a4218e044b620cafd262d21e972c301181248d64530da6278bb5ac11a8c994c81b2497f2045f3aa0f25ccb60129d2b12dc73893496cb3e45d654a5d2965e903b1a447db0ca3d4acb9a13245d645958edae6b7223d18552cf502aa12949048accbd532f921c9a45ee2401ed6365a3cacdb74c6112382dd416dbe70ae1ea184ca63d04764f37ab9ac164824c345a54c341a5e9a841c0c19eafdf7402ce573096059d4818390d365a820488e58ae6380588207d2b915a4daed04427a3937239d441b5ad2ad2da45c2b9546e1132adc3ed36e047e0932b2ad653a9d4038a0ad1f835bda14a4d0013666815630208c99aa8189b525aed14de9366e351c281e807805916ce202d01a41cb2df84c31b0d56121795cf95c8e53424f6ef5ef22315c67de1ce2be4cd30b6b5175d2dbaeac0536e846c311591c3206a0146b0525371c48baf02da8b261a8904985d4568d1008e302623a28a2b16ca1070bd158539a6c829c82077454a36b066e951e08a128ca64511290970a209fa9418c9546d6c3d294e90ad075c1a643 (by decide +kernel))) (s 100 (s 106 (k 6 7 15 0x1c95ae2490c941a5008a025db145388f80b691e8b992c5a0968cabac165ca5eaabfad26972cb380b67b421252535115092296451812850188c480ba2675102a1351a4bde465b5d5c8217b80f096691096a10703 (by decide +kernel)) (k 6 9 25 0x1ea95f48088f52c2d1820fd9b85f5071ac7465d5c2639c404c0237a0b2ca568b485b8903078a62aa12ae1d756e4148f6d25117142525bc05ef05da52a0e55a6dd291a4db1dacc649471e692ff2b8b0aaa49b8c4e42110c62b354516674c5f5e074d90b24b4b51c92a927ae9445cc3a8040491e2771e92471d7361aed53d8113d558f4b221f10670bb96509066181691951417ebb4ca11fd4293d48fea047f48ba4f596dbe3d3819f37489de8a9c4934a4391a82c8668428252250497580d135c802c521b791cc3a2a6db0790e3923719244a584a0733720f555c9248e2ec8cb9305d5eb7e976a961517035cf334b507cc33242406cbe282525528ae5d66324994101d08a076b51086209dc52492eb1264a20424842003515461b67c805cc55ea0ea99cc5e0ad56551530218a4db8a579953082d720ab3b4ed323fbac8d73f44ccb68978a221c74f455ea4f8a38191683d513bd392432d83af3ae41193cd5ee14d0604b2a0f34e568ea21c91f2bdc4bc03a3ab90dc659601684272a6345a142020885cda7508fef47a90dc2a01c0dc66983e48a8734c81cdefb768752447f2a7a91072014aad2019640e2494d4d23042478d1619070218d202c8bb4eff083510a981483d12f88af5f5e91841aa91e390c2e31490eb4816d9705a389f6ea68b6991fde85374b2640cf9ad3 (by decide +kernel))) (s 115 (k 6 9 26 0x47dc14a41c2872df895c4804faf0b362bd284f5e64a1e909325115b1e1748431e525c11e3463b95ee344a802cd9f445a0d942b28839209c88fb119822045f419eaed4361d05714c40c90c6611d60b6e752d6bb58ea46c9e20ec8ab45ab584a49220e2c64105220023508b52b1759244453a5079465865a8444201714804fa84c5789a3208ec5578d8bc856a37668b56a7955042419a47faa11052cdd8a40cf0f1829af8f46c257f50266702e657104409082abbcc96928c8bb214a91c79d126504945c6228523f38ab2f510dcb1dd66369ae7210b31c98664497677452b13b5c8ef525e7d983feaf2c3eae3307c014b5320b457e2d8aad16e4930722532cb9645ad371b5d8490459a8423090774b36eb46293228d28bdeaaa6e97d289245b04e46590962d0904bd25e64ba8f420eb33a465530c8f4c0c44129be5a9a87021b9f4f9aad1394e465caf124980db825c765817aadc9ad3892aafbb7412c26e5532b898caa02d458cc2274f745a2e108249230c4b3726411ded4a861896230825350fcf6b14fd1942e93872c08ec90648da2fb59444a62b2ee866971ebea42846537c01595d0f682d44edda929cfd017a4a349e0cc2085d24a307120c8e58b7482da6ad208e20645ced10dc9cd8e206146c4e5f5d59f3 (by decide +kernel)) (s 120 (k 6 9 25 0x116df1e9000424025186a4505b74aab8b45a6565d5895aa61920465911efbe0384a01fa986e41424426349da004984461658944e12dc3ad231f070a9e156e3679a582586928c53699189ea5a21301a0aad56a886082abac6823d71a2545b8024f2e9cb31a412bd532a1701a80e645f2b1298e4e1f23b5c9eb10a1870b9281a11f5c283202342ac8b7220c14384575c57391ec55020b29e88e525068b53464c03274429a27e416a36abe2c52a4cae271c423d844a283212708a3af56251b98240948a048dc01c0090755ae0c9956e41c22df21ccbd4291c15611c88b0946d577598c5234406463503d4d511910f0b97005965117c02b6a8818829c94905aa8112b81708f3aeac2e3923d8b2bc840df2553415c503e9895b8d1eb39290ae2c260b23323d384811abef228c12a90cb9ccd18b8a082869c6449c46c60a472c2bac47792124c5c4300ad2518adcab0f7f10242a46a19609460b023aadd9b299348288728026a0d0d2a1d9c073513120f1a495137215a218708280941551b97570bc5c172d450c5a41cc76dd1494505b90560e1408c053d365a64e2e0e2732c4015c20ba9ca6862c76cb80e8524380f58ed65a61c708014f4d29e305375a8019f3 (by decide +kernel)) (s 130 (k 6 9 25 0x292ecd2023223d252b8140eeab2438651edaa1081d16a409dd12d10958eab0456e5190919089c5b87e12a0b13539da697d01650cb8ee403dafaac9f30a1cd2328216759e22b084f781d5ed06db27101468019f365b19c4d1059a404b2c3843859a3114bdabae144e347da648025c5bf0d40efc0ef05636b349b7bafaaabc2e2bd26c6e0d0c9caebd26c326e5d613d9aa402be75395d2051ca9b3808d8449b5443670c2644d28c9ab236e10d27805b54a64c4025708960d9b31c417641b4086c5024c27e1ed002476f544a02e02c404b2554719176348a8858a06739c08ec3ae067b64998a481c7d7384100974b42229b25c00b9cb655985a4ee5f28919c340049e7e9baa20212b1d56559ed33eaba90eb3264ccf134a694b75a6e28827ee2ca2c2760a6df61148947e60ea394f3448b69bdd9247e197625408c86bf2cb124a2c9ba38a7e390e807c5ee72fc1d344294171576ea104a4f3b1c321bb469823919689ca51ae4d03db20fcc76810dbd910e5bb595c55e4086580eb869429bc071392c7c2ebe4aade044e52653481f78b38224f065b0465c72008d82e08c51a50067ce525cd13ce0344a514d0e813c386dde94d24241385da1b2eb4bea96a139aec2aa912b88625cab065c8d240553cc59bed4ae546ce2280daa5345084e2695d60344d9a932e2c08a482ea2b71bd3 (by decide +kernel)) (s 125 (k 6 9 21 0x55a945e436c32219908829e34f8a75648d53fd316ab7eac72b2c5569b646a270a8aeb57089e9179c59d2248bb015ba8ed321f2eaab5449a8c41dcc894754cea21ca4db9a26e8877176346ecd5548f8f35890a433a802dc48c8e3f54bd09a4ab9c821976628720ad271d57d116839db07aaa2252f02bb971765825144e7e996bf0e87b211840ea8ab22f402452452252eb4dbb44234af20191c9e874a58ae404b144432aedba15a4a30618759465aae9052ad821a15d7aaf48577d5647049e3f5d8ec6556ecc769add10cc965d7af6603ab0da1dba312804147a67cc0749ba165f361c9795c3a6040a6d822da9db3957a025702bb9e3204d286292f08b3a200bd18655964f98a61865e79619804c2ca825276e753936011f332c935cb49d1ad73619158aad69c6669ea1bd76b1d44624670b58eb6d5d9477582ab2a16c7218c4ba4df5daa9699f016a1744a8838db1d74126318885a80a2f3aa72b80a5519611410a4a17359f00becbb2eac703e6518d714544a6692ab8577c4b45b54fcf46099357425ee85ea9747c4a7b9366165407a091abe81ec89a219108640495f4a1f9cd20d96a91f0cf4a630a988a216f00efa2e989335e9a47c70a34a0edb175357b80beae823218244c4b07cca22ee904b82f1ca621558ec64a66b49a3aadd4af0e28aabcf0b6e3daa84694fa8180f6b (by decide +kernel)) (k 6 8 20 0x8d1cc95810949f9622a0f45ae3d41ce92b0107211e6c01d29024bf06842a88b4186d9eebc328aea22dcdd59492aac6b37a9c97594c0033a766cb5ce6a41c986a5257ca2aee24038146daa4d1cf07820aaa20fc7211ec107890ab0005b82bd623629b9252c626e481d9828c8a124a312a90129b2ff0be327b49281b59a90815dc08c80992e3eb7872b91cea4e50633588c963b40e45988d5aebbe51c823a8067cec1edb1a53382ae8f58ae424fc83c42d6807239ae73920f791e6263962589a5a0a1180dd9f660410f97984fa7363d5d192a4327002ebbb81298e4ab18c4e4464e518c4e6b4806836bc2d46b4 (by decide +kernel))))))))) (s 112 (s 78 (k 6 8 21 0x8ab5c384437b80250e5e4a3528ca29c43a08fe5db2059e244400a9c849a758189c96be9345119927d659452a4c919449be4fa184b41adf294d6512a9158b5aecc01d67cbeac1ea4a3e648d83dbe9c593a839a247a916fc433fab47970276e1f26c04a50f2166a361a03223e6892e1b318347adda9c1a3d328d592d1481cd104fbed3785dd3cd5e5b2ab2a6a54d9b925457cb247c4ab6016036e9e946392bc7355f97e2a52057e51abd009a4aacf91cc2f540b8a50038a639224a29ca3d9e58036b52e8aa0b3a091b2c43ee24f2322e150b37caf1b39453948e8bcbae283cd16f10b79db07d90f980c46a5218942454c1532388955130532389c12493e61d61191001d97cb72bc882f14a553894c48943589033 (by decide +kernel)) (s 71 (k 6 9 22 0x42d4e11214558a2024a0015e554892e61f4208b46c6a5822f2790d7754b649c22cda4520dbb3216859622664de1494f4214938c19bb0c8d694c331a829758910db3d1e04d00c1aa190d36e1400628bd822e33446c0ae24f460c9ab8eb4d499a6c0a2d29090022e1694e925646a89c831456172d4f450d69f57c489a2629bd2829a0174bc733215a102b9d178e35a15fd98a0005c1abe21221b14a7ea0e0b1a96815f8b0bd4af3cb94aab54933088e3e2066399bea6a930e185045d30f4024deb9822d36a4a5185dd7910d9a5a4130818e3355e7432a6aaec455bf00d4889bc5072a051afa02962601ae449302ed408178158635ba95520cc526bcee6b5f106d067a16985ced0a756045bc4ccd540a0899662b018b49185b8d5e6d58f3c485701b3402d4b92902b42ba51721e6870b9ac83d12f9b5e04cad4c128f90bc440af9d0e66e548c2e52ede40142f5302531ac36bd349843c29d020869a21ccd735f4aa854f003371c2d41a9a0aea7a25162730a882f7a20e038045a32d4a654ccb2daa41b7a88b8c2894cc91ce2702895ccb49086b1da405bc3039a5826969280a318b7bbd02b51fe5abcd052d3d733518a4f4ccd1716b95612e6a7a06dd2cad89a35e86f40f038c36d13080865833019f3 (by decide +kernel)) (s 64 (k 6 9 20 0xeab4f20a61b44321ef2342e3e14c8d9220590102aa9c68df3cf5a00b23605237ca20126920d954e31aef26dea84869c4022f12e7122171595d6ec255623303845b34555103d292c5b84d0a5e19792237ad30792168c72f73fc855a02dcbe9b395b9e1b561b482d0cb0b25ca8143f20e7eb2c21b945a624b10a6816df7764b1082b6af46e112bdd610d06b205986252ef6f108070a218019ad006e85a79765e4dc2a1a48cd03c5a5d1b706056548cf9b65e969a207935490f7420a9499764034c8f9e248451f08b35b25c08aca8b42648a89f52301f302ef2f507aa12228a01f5783742d00b2a890a043e3d387e40c4a0780d5d1b781258b781ab4b601586d0a41a9a0a03b52554d9abe35281bd2442a814628aa9670cd995789abee8db813130391e24031696b09755fab441e0298862d3c9ba302796b0e99f1b20c92040703eae06813160b6492d341f1b69f073ed5b871b6f9ef6afa2871247cd1891abacd98e6aa68838d2adc681049a386030e71b42b40f2e8180434a65b3a856ad003d152a9f0010cd408830071f2c97ee10e71e5bd311a6c623d0f00683381c3a0d6eb6a864b47525801aa06f30e765c53 (by decide +kernel)) (s 83 (l0 0 (by decide +kernel)) (s 57 (k 6 9 27 0x1769f0a9091fde8a3809452fc562ea81295378446c23fc0b7d9c32fc42f88974a7f5028aa2362832f492a7c555957952971245e70b05c1a0ae75e495383fde4de256da815fc1e86894b4f2874554515f2575953ecd0923e68cdd469684b408c8d9c72bca7226c8b51c5235396cb4538c6bd56a2d7a210f2cc9e536419f1494a5c6e68605b930ec7af2c19c454c59d0daa8ae9a01aac9547a0171058848a2aee41444b4a9b543598dcb50c69731245182af0c0aaa70f2cc9f140ca05a15a4cae1a2e9af7099fa326021746404e435ea6866b02e969e59f30e76ad5e88588cd2300c4254cce623911129c5243c221a3e6741412816246cb759c109afaa115a8022a48104a890be15401a02a9e54912a00cf69c0f9429c288e87985a066d0eeaab05ba709a85a38185a674fab (by decide +kernel)) (k 6 9 25 0x1297124f20a4a02859a23f81012f86457fae80291c214149a7271ae7e20a48c4835b8d0af2cc990920642c10025224a9e96ccab0d9c658ed211fe8834b6496555717e5457b609f5758b331a049a4671604a5a2b2e9cb0da47b091c86233a944b5ebb5d226e8e804b471e5793d7eaacaeda1458e6cc9556940cba94fd7238a653666fd0506b06232ea8864535cf6ac1ba16710324a47b9f2cf98329026d5448bd3b068a70ce0a19238bdec7d9926a3b0681964f2cd6b5495519625d5d2593cc02052898489b068a188e31ac26c70c6502a59e599785f20eeeab4f20a654c19cbc1a8caeb71b14002bc97f95615ff9e1d9122d0a80059ab1abe614e81a242285a2de4b87a2ab85be445ed874fb325178539f36e11e9c3b045749374b2bf2d0b40e714c26b9f12647a19645c23995140a0efcc29c0b6c91c7a40fd5083be84a29de5830f9e64e97514ccb57247c649140c86ad114720052ebe8258555f57b9d576053d2812e640475c0a028a9c6629644a761d7b3d8c1e19329a96984f2c8984d220115cb373ac74528fa055de224a180064eea92b4318128d6985a453065d7d000b3462b2d7411556c9065d28c2195908816582547b55b308cac8448cd2b01532acf889c16411d7465259a5afb2114508b9d0f9f35a9a0a845c8808004859f481c96262bbb028d4d0030b1265897d2abeae69973 (by decide +kernel))))))) (s 122 (s 100 (s 94 (k 6 8 20 0x337c09c8e745c52ca6a054a43268f5fa88b008d1a525b3055090c36e9487ba576008583c5a7078a2a0d5e9113e25db14420592f94d461073b440b32861ebf551ea586d99c948600d2c70317e33cbd7d2a6290a9e5d5ccc05cecba5a09cf21dc0475fab3e6854a1d4d5e44322e2a1be4d7803ad231eb5c97c3a42c89fe4d85ca1c46bc67131e9c4ccf929c22372871082254916908eafc70341a3c32351e252e90c01c40464e4f73e50339a4f46341006898bc60fab6a3a7f9bda850cd25e6b96a5005b414a069683c65357bc948c0d4d4e234a97a1e840a8035552ee5f00940732f74e0f334a7008c1575232e0b (by decide +kernel)) (s 90 (k 6 8 22 0xb344b47f1486172e43024a63739994bb69923a8459113122a5edb1e0a8c10d4816c1cc6d91e9250c1060098cd2a764a5c554d09d2db4d80536198bc749a1a559e7ab11645cc96c7218bcc0d54c1220a59525996d11c5a5d599c0c423a85225cc7932e6d900e238bca6351052ca935d289702d04287a35c8bca208b6532c9e423e49cc2005fa876b9058c54af442feb06a8a9e92e40bc9080b3494a860d8636e85a51b5aaa9e943ebf268d06eb68f90a7f5430c68041a24b2dcf2ba90b0b98f3 (by decide +kernel)) (k 6 9 24 0x666088466037339a22a8851410303b0e3400d90b9936f8e06908d9649212d2ec3e484939c684a0645e6413e2c8a7370f30cace8d294ce075904a900879a049990ce0baad5d023141fb05904430ca03a743f4c31aae6c003fab98345c61bd401b9638e116a4f212d08e0e20ee524a62b94a2b339e5e883b352958eacd24505f94d6e314ec93c949ce8166d97d491480b35b1d0f52a481f5b4de7b2e8748e492c969f2ba48822e68667b54513472ac910cec84b7aa0b465c71c6738ac365d243d00c7985349b9c9154f4ac3655742ea41201dab880be5dc9ae4829405c861a95e811b9d3957a16606aacbd0b2a9c163cd968644234485b51be9d3805a50c3040ab65a935588429d3410f4dc0117b9082ec69b66926e92ad821a316083105f11868f2a8e8c657ccb1253105ccf267a6d22f4301a759031a048420fab35a6c7a591a6a738967da51765d9629109b42cde270c197e93cc9368a8084b9e8658b6aa1d6d368f80f42db54dac863bd2a025d0819e943cd125017a28765953e2 (by decide +kernel)))) (s 128 (k 6 9 19 0x2d548c2694abb3d014991c4e0d63c0e3ac334217925539878d674c4564ef3a1054c700671ea542887f66cf6d79cc1b57134b9642192d45dd39a16b050f935db0177ce7b2c7b463152200b02b040a586afdae10fc05cc00b3c4a94acb721ad868d09ecf6a266d9054ac864adc88cc12d93838b720ef02ca57684948006b08c411f8cc992d7226553307819aa1e2719874e18d1df4bcb9c925629313511078e3720a7195232ce467c6c5934cac1d0d64c7222e9588eb52d4d10c30a4d136fb79339c8d41099fa7e37c88d0c4acaa3a2e74344aaa8e8788932b2a1b0fab19b049e7a74311d30e6aaba8e90539de7d12ad32b18905457da68b998d8538044ad4b3814f08b32d142d51ba73a8ebc9abcf270dac860dab19b1c325aa10eb28d537973d1b4632a789626cb97d599b2e08297340bfc9d1859413574a25b04df37360b6b02e874932752104f59366df4702c01335cc100fe57632412970e05a12706b24f90a989e0d7c119663eda741dd469d4ce2222396a9da82ec98755a9d286c1664b21aea6104cb21cc1fad320df44e54076ab0a6b53c1f508d16ab76164c1aa441ccc965d45cf1825d098f4e4465c74401f04ea31603f19f3 (by decide +kernel)) (s 79 (k 6 9 21 0x920445a35e9a1cf7c3633089ab0e4128d20015242e33b36a6b02f4bb247e931c158d802c0c3c8a488424d437b8d080e9f1133c5064cd043d01296d06de02df6839ac2480e2d660dabccad17095b847bd14a54ebca2938ac0b389a24543a0e6638dab5679a90043d38126d59ce86bf04c09a2a3db8716447464c9b1a1f1961b442a02f46d67962a1d90262645ec883b5a4d9ea1a5a0820801e391993551e413f9a4044b5188301ab40404d8232ce21710551831fa40420579a64b22d768d5ab1ca82cc0113c5ad41c73857394c5809d14883abf1490d9858130a16346b921d242163ab8b7f1c5c75a8585f79268806ce1ae2c510b71bda176d5119eb3864b6249a2c92325fa0b746493420d32432ac9649ac16c424b8daddfc71d6a4809c444d0b5cff0c9242a093421308d3dc2124b0aa6cf08afe26cc9734fc07155aac80432497136497513d5867a01386a598e29c22b85b5452834da21184c1999cd99cc43cfac28a350cbc30ecd148d2304c9a50811461c4f2992dc20ae25e1a88360edc55f19508ba02fd32e37a4b08eb6055d2499e042110e93844049a8b9007941566a0e5cc124a03cc28a6f9fa31827543c6b59650b0514d1f2cca21e68c284eb9188fcc8a2d02308c7e006c5305a200b46917032cc3a718463a191341b745ac542e82b3c4e4efc201a247b5190798405981afab (by decide +kernel)) (s 72 (k 6 9 20 0x10d21a059431f03a061805b56ca3d8d60f1d4672e5e9c2726b6bd81d6b9ea2518c05967435a63088fe0b8a43c07f239b82f0699844dc8e875ae618e462104c151ac8bf1bbcf163017198608ba9300cb52c90c62a212eec712430a474e87d5ea4e88459c20b158c42eee53c02401b50b6af96cf673875093952d0f8bcb07997a50861d000480c486900561167485e514a469b54888ea813324aad120110881a83845cadb2eaf0086cbe073ca5921a9e5287e3a53a56f6487bad93120980478e69036db9c45f58c4c2e4c9a105ccc62b7fb08a4c58b54973988c90cd09a1ddc3322f85f32a5818b91b9325cb8f2608f169129840c1537238bdd01ad2a12d4acbd57212e174d3c446579049a31bb039ed664dd6e543180abd6223ba5173150130c5a6829138624191cbc759302c2e6d302641325b793a30826f59d7d425a6c1619d722c1a2600fd2c20879e53f229a5cda0e3179c58eb78ae9649c80e4e5c7c98f81d038f93a193883823c6f4d96f5390e8094a31b4e5fa439c1356f972dbd88e9d42c2e08d0e7e5a16eb72a819079c0a82a6dcb34c1ac084ca163563c226c0b3e78227300b0a83c3074f15984c90620b81a9c301ceb26026e53eacb18665d6e85e608a9b5e0d51e6f5a5016236833179ec3a69070b822f204ea2c021703943e21104ea438771704017978325a87ef1099cc26a816337cb88e4ea43f4b7cf90107b19107e3ccc100c1459049c1ad146681088c9e4830105a44cda99f3 (by decide +kernel)) (s 156 (k 6 9 24 0x39488406ac565cea4c0ebe5607421ca883da99537078f169331a22dd68d2d3529188b8496c913b05c2aeca87336a83c02f1e4c9726e1decbdc401c561de6c2aec9c6ca57864afa2350f636113e2c13e0d9e7811d8842e12e665b395c79d9875d8a1ae52b4a99992be464c61a1c42681e472c0f6a23550a6407a1b38b40a4596e09ed5c4220590d797b584d1224d1278d4e540e969121aed9e0dce373ab4804841e08bc33ca103022f14b536c7a76411025003a65591664d46e0320f6b2f21cee1724c36ff48124918c376918d5d979303ae09b6b82e15f679aa78942059850587908ca1e29d2dbc102c7348ea46f0e8818157248c22ca9ea686b1a88889b5872e001a807940bcea474b2e78e94840eab2c8416110082f92e5c505596040e9045c52a1aa74f726ac5ca861c0b29a2209dad940d202292304315ce7241f8f52bc00741b5d85cc2d3835de7ab48b6b1e039350d315082c99952d99f3 (by decide +kernel)) (s 149 (s 65 (k 6 9 19 0xc5c21e294df079650b00b001d311b206996c92d37b148046736551850c78c503a5b34994c8175416003aec9819022e56f95765bd49a56a24043af8441fb2122404a4a075efbad565a38a4f20e6a5970c62ab4e3c6e9675ec9c8885cb1010b1e4534c91617d0062600e3d393f400090f60b8c204333ad5464101edf391a5e9c2c61c42e13aba5d14310010080d4a936ee00354d78b1cfe091d350d674c29ed424550875aa1c667f4de0129390db5480715a60a0110d96432dfeb484020154d0bb02ac45cc96fd7d15969804df3c55a84d4636241b2508b3400b4cf94108172e8147658d86312e89c76489ad0ac7b59939cce4e9fc9bc49f50cd76d9048e8c18a3bfd3ea78448324913b20980db0ccf65aed7143a01661b687048c45cc0153 (by decide +kernel)) (k 6 9 24 0x96ad21119c401d82cf67a4891893608200ac50f06f93ef03a9154ac71032723b4c10b88c107c8c972d300c36db6360500e0a2c92112136b8ac6c04217498c91216c3e80b1ad3284079f72a715a5781cda025271193249500965c41c7a19036c16d79541c88cb198e97e869c9aac874234817135d105ed0185d2e94020ab01c9e844aa6c10be481119a567846090c3a8e875c2d63d59fcc12c02cf9f8c3293441700390110213aa42618e444408c5a0a7a9522d02ad2300971b2e20fe210f9864420c28e663672a5b90136df1e1582e2d18c32f43a39118b5d563f44c39619522d2308623568e8d5e645b10c08bd0810ef8ac685c53b5a212b07504b922d1d6483a61da4f274e0583aa3b0e00332d475c462873c035c80a7b5e91a11d45cc1e765c201a369f1e60370b78cc6143e9078da02f57ceb43c2e21028005845059f379a2581c854787cb2c142274af4d0ac8eb7aaf285c1b80461f5a43c3e6e176f002394831aed903c52e07a93e517f0092c0085a41460e38eb5e5d56484a300110b268288444c48e9c5351b743afe29e3404a5e42cd8218424f1062a5cc56c7b4cbf425a3b5346639c288599334f923368b98a7c4e690002301cfa8a9df3 (by decide +kernel))) (k 6 9 22 0x43458920bcfa12f045d82c8d0140c96a12c8841587143acd109ee712294355d48635111208241a13cb9e329bf583d8a405ea57bb80e64ae0b94379ecf13cd56b3431cde006ed73c76796c9c1ec020708f760f3428d664d36b51b45c90e173a1f0b1993464678309cb5614ad21f061b5ea63801093c9a3b04aa8c08b850921193ca1953050934be39158f5daaa86916c39908643a70943d762a070b947aed4202d487352f46c961820805cc6b8a2326443ae59601cda68918550890322c96ae507d774713c21628714da6bb06a84d0160aa70c2352a35016082d4aca48d501114d9a2e3100c08c68f77620e034c088d6392102911309ab4c0302627ace087952c3e5508c47a0071915075b222982589f40580d5cf0e2963687630e3086799fa090b98345b0cbf71c8090176f73049415a4890346011c73c34d8c38ab596c7640e70e97812e0b1a9039b43592dbe7286233029591e81c61a168b74c2f2224776e01332c98bdc1e4578600d06e13578b42c8cc6e38ce9853 (by decide +kernel)))))))) (s 132 (s 106 (s 143 (k 6 7 22 0x1321f1c90414b22a725c905ab04426e513c4506904d051c964c3ead9bd73982b164dcb5ea19d0153721978912fbec508a4d4650702a64a45e0310c9d567b49bd9003d2ab0066e9d130a45ef64f0cc064ca894e46995d761d97e20228a9054c36e8326a38ca12e941b8c4b3e3335679534a11ed7059e65f10d033 (by decide +kernel)) (k 6 9 23 0x478833455d8cb0004a63c52ca40fdec1818e8e680010b286b1db875a4ae7cd26988390823e2ed09a7cc28194e21601a26784644a61952123105364f61564c5be727c1ae724c1a2a253c26e5a6d523e31105bc98e01864734c818144184d122055bcb3d80c8a80c4a765a4dfa628ae60f8191e43152444debb251107814d2999393151a26556097a0f02b84dd23e664a3c51a2a065965391178300a694313834123f32a1e2b01472784c76e5390f88018143c89328c8c711f06a6b14bf2c22d31a11f2d770e49f307ecc89f26e72d60d327e5e4f98d60c0a602a31679de4ad42d2c2763aff1b05f19720fc60e43e28eb281b9840a6292026bca51f1425c98a1271f06140a9a97895bdc206482f8fcf29c9aadce2ca7e29112c80053b3e14ac9ab3e7059ede2c2e1f9be49281b068c093073bf08157f555bd75b429f7a53022bf1eb720ed32efc92ca72450289414b8525deb1decc0f5830898a758359525f49a724aa560e3140ab0da0cd290314ecdc195189a3eb168d29654939181960c7a62c76a05661108c72bd6643b4afc25541630819a90935491c8299082c948a4a6b893bab3ef9c937d2f60c879659b68f14864e273acd92d58c4e6b072a34ac2a4e3d64bf7c13d317f99233f80322863e51232e5c17f8c9bd5842ed5b8fdf805108c8acc3a72698b4642ab2cacd4ef741ab1a64d89ed15315d48fce23dbc332323310b41a24bfc57a533834e24980320886a32cd9ebe600db9524e47220c208cb04a9004a6299bdf89442d0a33e723 (by decide +kernel))) (s 94 (s 100 (k 6 8 21 0x372c349383cdcf71ab6272eeb7297834a4842ce122ecdc58f56c4516080a9a38a2f0135282cd1435613086abc442b0c84d03401885854563570a936833322160d046ef719c85fd696810c503eac1438d0540d239aac5280010f80b294f4bab35f035a580048c76cd60564ad0aca00845621d08cf6ad56062cc26dd14844f085f52cd0604725ee4a8441650a291c5c0d5ef59429a41f0487a1045e8dc2195b8fcb89003859e78a86a4035c1960374845061d24574430690198aaccc1e9113a1a94ca9c1609f1ab05e28b5482b53c04cce691029ea19d435820bc50ecb (by decide +kernel)) (s 72 (k 6 8 22 0x13b788a8d7bf03f524a863ab61247b64614358ba49c7268ad7db380d1b717f8b3538015cafc434844272251c08c068b10a4ff633268f5ea84f0e5fe5871634e47a6eac401b490e1c83422f340898fe19ddc8947a6bdd6a91284006a056aad79131f2355f20d62a35f647e1128c69066b7833301842f4a722105036fc0c78c899292bd32a3dfea941a6242f26134ead52d5f5e7420f19814c087939345220b33a62afc3a110d4d7070296a28caa10ad4a2e20829352c5365f3a28c2c66550e1e44b45f494615021e49cff84463c7db74a6f00fc30ac42c58540c80226187385af01a9cd5f1984ad2f54ad2c29a62c3a6a293e77a3f149e4f2e2c2920f1860af3668d5b82a6291ae0b (by decide +kernel)) (s 121 (k 6 7 15 0x106d250883fa4a2a788c78e96c6a1d4935e030594e78cf2745a0bd333dca92c31b0858586b3c9cc1ddf7c705bd68360a26a06aed879c1ec4a15386450b826863c699fafab0db1404f0fe980b34ccd412a973bea49c4bc30f4c30152cb (by decide +kernel)) (s 128 (k 6 8 16 0x329044998d151860d927a33078a4142054856107be48983b24a10c5439cd95d661aac4c0d9649cf14064ced6fbdab31c92565014b1af79c384820518f5495153c3ba5a7850d4621090bbc825935f699a6917d4200133ac8f14a83f1c210048ed6b518f663f1b9406b41c2a45b78511162388e6889181b9c2f4e27e576b2fb706b42cb2aaaaaceaf8081ac08b0cb4a8b49d34e782f9b8f1ea529161a198cc17ddcec1f80325bcb7039d4643669b7a8c8c10ba9769a2dc116a3646541594070c28717e3 (by decide +kernel)) (k 6 9 24 0x46c308750516953c415de78b07641b4a98417e8b2362d6930c02c52a1a2f1e9c2cb920e59e3a4f50d6bb58916d77840c5f4232664a218bebd8b417d66841e20a8b5f463d23cab10ba56a710843feb486b6139160842fa4079528262e4623478e49c62600a44c38a0bc1a2e95a6d60b7220fcc884b60b4a58d4df275f8f03d6b96a584c18bf1fe66839543114d25e053d965fe704d2d0d0a70310596540b2071e373ca83516b012bd34ccd6a4d4b01ad7e1331a9bc0af2ba3148d2c1654af4c25a62c165a5200705fd12c14f14ae76318ffe4d0b242d0d20e26ad608a002290c38779f40021498c33b091e4d462257a793306b42d5283e82888a940a4dee15a4e4e95030826a764e54152c4a0f4b0ca94272d8bf1df37acb33357934227e41ef5d278073d18b140a7927716620b3052c90540a6ab3311ba3d55ad4688960d2d2678858e46125218888a835c1396cfc82abb62342a92e58139ff258206b10e7f06859e5faa96b4d4d4984d32710af926df2aa6f59ad0e72ad5f46f1f82395f2620a58e1678adcebc281cc582f88479692d685be468c93382a584ba09d41473b32e959c2b1dbcb4c9c160f381afcf76a771ac2b4d33f1608267d26b38c4b5a642967b099c4e293603b46899bcce316177384c1a72da9a0e1690be487ef0f93e7296cf221b971292a48b6a7eb6f33de858cc25254df362fc6a3 (by decide +kernel)))))) (s 98 (k 6 8 20 0xe468b7dacd273012c1e00df25a10002992a6d0e08a1e8c73ecc3f1251d004566a0cf11253218345a0aea701b64b415806aa1b15dc5e4d1a85788aa1163b5a869a0393cb24ee95990e089e592f344d70d14d254f2cbc949d0cc8d6cf0e8358a21af34e52dd021c611aa9362a188d221d2c949d4d5141462d03cc19c164b66868c4aca8f43125085251f8635404e08354715b2916e9b3c8ea38aa8e8e198440cd87099e2ad626ac48fc59ac451ad7aa708b10035abf89c6a52682d0d2c842500935d65329cc428ea84a4267f98dde895f5e55dae70871c5029a4dda2b188b234aa32d8595ac52c8f34c32d89f925080660acc622a50345a8ad060bc2a8946aa34cb471350f3de663 (by decide +kernel)) (s 90 (k 6 9 26 0xd42b87149591c0f735629250240a0a35ee12869d535831d659b246b09a2c2638b2ed224c480f565c42c060d00d32cb6434ac2bd2b10134060c52789857269031092c1135e0121a6a9af3a9b8a4246b4c9d5158318a2aadb589bc4848b5cb63c849448e144846eb4419deb21f14a890406dca1a3d297c329bd45bc43d3964a4472a4b959357c9fac03adc0dcd2b2c2490d59555c2c635a16e9c67965078144e2d5332b4130680ca08b69aac99240c15ddb196881cc64318a56c339594318b0088a7af06f332b49aa04e1a243aac980c01828d08648ea63406084ad430cd37b559b4264810a5aca639248288b72b22c8d10847a701ba45764e581b6daab66a6710e2fe21cd22ed364a1f289267292e8842605355a844c8d3132639749ca42393b26ae938ca114995661e9bc2a43d6207204bfcac10c555933eb6572218ddea956908157faab86088a2600c5685130425669eaa19489d2a9a8aa494b3402742d2e46a1e6a0860cd066b5b9c1c192f965453346f1c9539190420d6a2be4e0dca10b5d0dd6e8870a853a2d61c2bed823288bc5efc6257949593823cb7cae0446351a47b9229d5898cd09e2516b893fc8f54542d68bab22ec5f0d3452ca194e1f15566b58393df790acdae3eaecb2869e28d21981458a047e2067e3 (by decide +kernel)) (s 88 (k 6 8 22 0x8ae4245a0eeb73289821c81c90bcd17878ed34a76e0da3371ac0cc95ca461c619ad1a3d2a8e8a186c50373a2a54673609e857d912955231a33385eee20025592439699da311977395ed504e524e453a10b2a2c857af1c8cbc967298dc721b24621137982ba43006dc80d54099da4e894a97261596deaa2a0735889474da393eb2a022d722f30260cc8bb2419ad2a5607129a32a0816a12160bfa0e3d0e98112f7a13696d82bc86924ccda9c759e124a77a5507187ab60f9273b562a93400ce4590f3 (by decide +kernel)) (s 100 (k 6 7 16 0x96955525136d84240dc05a898e362aaee0d74be78f7d143f144eb4c431889824fa10bdfc01dd3a42483f89244da845660a2631c091b885fd181ae80333858e411f50ca10a9c5619693499a0c8b (by decide +kernel)) (k 6 9 25 0xe4910a812bdc86b9a191cd66e24d65b30b44f2afb292f2106401c826a51145894c6089054a4f28613199f032d04b600d2500764a5b0ec30d81e4343243a77b210c76ab1a032b5e7811aaa8c743a284a9670af6e0b218c485d0a2958db7c7795610a614d9ac4228e708b49cdb8a30a723ad4ee24e5f523068a19ac504cd072b3c5bcb6a114814e4c01918ef34201d7b210d2b1e0993b558c3e896e91cec3eac317a484c1d64b20157d5545689b3ebd3088e77235148ac118289f485981ac8b458ae39955553c62f4d127627a8a4e2a64f72263904253c6c305d26d044b1445fe732727510a442768a2a8479cca12e487fd1448dd539941591683c5fab2d179d128a2c39109a2465050f3444392b0c8995595a4825e0ad7222b563c070ab25ae5a851aa1cbe9abdca10d905917e5ea24c55814444ad08482d26890ca2942935a29a535eb0e5b21894232bc74331e3f4a450e5090e70ae427a9fe5432aa8c8c635bf399b64534c840d2cbc7c0542ba96b7325cc5e54f71f976079a100a54221ed429a43840b22be2b4a0d709b10fb20e0ad5678cce3ca5b252872c86935a10786732f79cb543cd1c3a281c5a2489345e194064fd2a855d4dea12f188652672a210ff159ea7073e907331a2241c7261a55f073a29b762b1e09588e3a208f889835c2910583540292bd5942aff51695e0af1a114098a503b20662986b9c6ba0c34998966483e59e645993 (by decide +kernel)))))))) (s 82 (s 157 (s 71 (k 6 8 26 0x4b54f248023144d5171b2aa238da6a43a5492e9e6c08408f3559dd0480cee806e94a1add6cb08ca1bd692bd8e78ec0afe0e6b1d28326cce8d5942bfcd25a6a24e605e78ab497897855c881ca784f369cb0c9839ab5899c9894cd37587b28fb86de0304aca8ae56b71d8553ce860aeccab1bf354b31b9948b6f9ee538859a4eb881a37139458ad5a302f9b8f78b1583b9af2640cf242186544164f311aac83d3080333e679a02b5a915b01042787c92120532b0c019953 (by decide +kernel)) (s 101 (k 6 7 23 0x316c85a5624db11901fa64662125d4443b847268f4947e483a2a4191746292cdd61f198a5240c90a36ac8532533ca60bfc8921e819141211a4d01b451144676411acae63533aa144fc2c8205d0b9aca8a7cb48033419d3 (by decide +kernel)) (s 77 (k 6 8 19 0xe4694c661ed2a23ccd26496c48c39acc2a8a39a20e829258bed47f3568c0855a7c320866723536bf0048c0823c60aede288c8abe0d21f094ee86b6b2489450524a1123649516834f9a0c898e647e50456d051298d008491dea1f6813e3125173c7eee0ab2608f4c577103162ed250d315b14214714e06934668d38671f80417ccc4da2fa6b1dc83b0d7b0fc8930a1825fb9045007cfc708f6a0c2e829606b9e1d3 (by decide +kernel)) (k 6 9 24 0x94c51527867c1f95ab07b48455d010caf82431b8a1a6d067b931b9667c2286b8a20d2003fc8521a1890d00444b8f14d0683341c654e251423ab106f81226505e514d0c986d818aa819a0316f0c82351895294d1334700201939c89191e40b953663f1a90018834dafc01e3ec8312bd8faaecec4a122041a8c9cd5153862401cd6d644e46437859c085b4084361d99e1812aac1448aa15ed48800818d4af5914fc3abf341bb0e9e2c5776251992a63868950cc7e383a4190d41b3c31c3ada84602515ce9f8831664cda45824577e21ceac1ed01bb27863d335c8e070a254158ea8790a074149193373b7930b9626929a94235c511295442618cb6ed111b9f4820d552f88817ce3b308357ca0e7526a664cb60332a8e717c404b2c991d6fc7501f50493b2dbed610e51d16893341a0d824f3f9a44b1d5547a92f06a89e3326ab2a0ccb955612b8906698d13db45895520e288304497049ec9e654cabd52e002a22e6013c460c8325431868c9968b48fcf1629813e025558908f56d121a51029ab7c9145a4ca7ee24e018140274c058a62364b55105298a365610c7615283e0972d3088a22985016395d90e9450536492b6299891cb106cb1408c19c0e46dd60938b12b92449443441ad18c58ac5446083154409b3019d1930e20662454e4b (by decide +kernel))))) (s 128 (l0 0 (by decide +kernel)) (s 147 (s 119 (k 6 6 14 0x1cd5631591c5204d9a7a2a2b0598876fe9120504ac605aaa9a1003950a95327210245403f1e374548af11242cac490565de22684a28e4d33028f3e663 (by decide +kernel)) (k 6 9 23 0x7b738ac1a1a55ff90ac0c5bc7641006ad86c26722937ef0c6347c05760306b17e24858a539658fbdd02915557366b42124a4191316e9b42a2bc3de39ce2b0ebb032b1005986628741515659ef42166ed566648319b8068c0a98adc0c5ca4ca08d4408cf095badf2590c25318a9539e655932c68905003d14d8a41caf5808199013e06980e9931cb9cd9ec0e3970386a0d0570ceaac5f310a8a832cf1d38a748d0c31556acc03544c8673a6f2c932a781a18abe4ba5a578ee3653212bea81945cd1890867a0cc5a2221574c92e064ae081956d7144d8b3875e4a01f31c95e8c15b5dbd91439aed55f516bce19d8a79ca42834c25980730032133eafc6f505228356590f46784da94fc8a050ea884992c5a0e7fa148e6d6024683322f391aea7a0a3002281350f004c60aaf4e001d3f106ab7c655e642bd88e4b0a9d5c4346019c0eebf31419a2c1adaba208306482b6da639bf124cc86cf3aae4773785d0d36bb4d23caca223d4cae1443514ca8e930dc21c4647c4a800cc6925ca58094b380d0e6ce00abff6e720643ab7205050a328ada3a06731a925b91337ad5af4edd397414ea85989188cf6bb7000c4cb724030c6934c92b4806d5021a00a117466648f003675512782462282a0cde8460a9cd24c95e8bc26aebb1ccd5a449aea4b0dbde59a4249a7a0666324d01ce308987b6975f98c4159ed60d4ed4eb98c44019a0ce9b93 (by decide +kernel))) (k 6 9 24 0x3ad621a150569076660e8534cbe5072057ea3a210460730806788320982358bc2a663938a42c5d34c36624343a3a0a55875c41aca82b539e42a1b73a060920d08c756e9da9009519cc4091310b1ce1173a204acc9870cbaca806e9c8a8e21f808420e6d3b026a02a272f9cb15f567441867346942d5b341cbb70c6a5755002b5a6ca8d07436f92454ac325bfd6944a48112828821d356497208504cff6b72ef0d04256637e6a36865397b2c4c45724560ce1ae4c369031406e655e5af61436af98a5b81c1a69a409964fa456090ad478b0da42ca69a44eab367aa3515a5d48602588837019884ae29c2f11e8c9c91c42c700b32a6a552ac7390813328486a288ceeba8598f6ac7b992822ada554d05e899a8a7797afa41f5534752379ae5d6946597280a099fe4e9f8d4fb3551c4232252b2e9cac728dfa7b493b1124c81588463842f223aa266ecf95a8a844b1da5d4a098835c9a33126152eb9a31a0d32b4af78a104e491f242eb3a3241f103381afcb180dd468e4f4a232e414237ee24348909a815923d24a304c7204ab3a4539ab5721a454701862c008c805ad81d5d1024989aba763524472180252ec6a43002d623edbc43a5bec00267d5eac8204c124a7250340a430353af23d4a2ff22470039635bc119933da140186f2186329a8ca68a839f8d162a6ba968b8645c8826679324d6948720afd5c842d75e7462a1c434f1bb72a4f3 (by decide +kernel))))) (s 77 (s 128 (l0 0 (by decide +kernel)) (s 152 (s 106 (k 6 7 22 0x34c9aa0a8708a601412dcd061e5dadb248ecaa6842a200d56268c232093a1ac29b9324c9c6980f3c389006904a3f0313d2b5e0c34a0a07960ab55d846082d4e677d2100d1bf399a14ecf9388afa2c99e068f3c3cb0ce946df2f8130cb326ab7c8a30737488e558038c45387b532d8c40a632f8e49a2f7b1eadd241e419ea689a50b21564c12e0453 (by decide +kernel)) (k 6 9 21 0x19d24a9e793f782720ad0a7193ab224f923965ac0521624e8069414d17e78722546d46215882924a1a053e18d6f950b441a8143dc44d59253a99721d464747a76f656920e44e59194975a420f35266a343ab239b3c1a0cd0aea26493d1649cd2a54e8489904a16b41f804ff0cb85683a1ed6cc26a827260d3243c15ad519d14d8621128431b07b412d78df9d918e866a80435129d90240d6a8d611d79014df3250ab5be5d93c927d5f875ba41221e00764c3a5a35246cd233a9e9c225b0969d6953c55b643a086a1d50f72a5d4ff1be3e2f89d16bcef484d0ecc687864f8b2dba003666a0b667959229862a958f00141821c4d1e331868e66bd57a899a26bc4166cdf33ce86090ab0640178c5e7f2210adf219e47aea5b0b2e9649e7d01e285bde9d345e4c2762920d1581b1d9d5641aeb2e5fe88560c6c37400ce990d40eb42879d929257acd1312b40890030a775e300abd98c4e3d288a8200dcba4e988923a466db7c9638450af910e78ab5a8634550ed629eb3282ed6c13e8cad68a28283c6a68b29e0adc2e9585600d6787465359afd12a48ea2ac8c63b406259b9d714d451a0f9274b651cc8030ca99174383c4a13f0b84a708789525e5a5c2838679e628f342080a22b3565a2453bb83b959ece01c2aee8794590c1517bd9384462d28f86841a34cb230d2829c29aa50eefa30261cd51a0ed6c529ee8292a79e3a1c53 (by decide +kernel))) (k 6 9 22 0xf58af1c4cbb4008e14baf81945068f4ccb1b2515d403679d574e492667642b6b9eb48c80b74c5c578c6698428a00e90054f00e6466b686168f6bb4bcdb233c684a2874142a326137a418ad429233e8b67500ba209408032466f40bb7b33c48c4644ff2ccf0038899141ab14ac029b2ab1d2231a260244311f324c972afc5e0ab6a62a5490a4a235b236ba0cc0a2902f93cfa079b4bc4da3ca2417c7e296cce07ceeb91a7922617928a002303b32ca1c087dc68d9b0b23af495491d59124f86106c0a9996134cb85bec220d9a1502b46eeb179f3d9347608d886984d46413d3c0c7a5d936784273c6034156bd80d119a58fb1494d6221278630a1a7b3c3e88deb7a68370b802de0c30afc50980db6344d0d4515ee199933c1d619c74ad8f58ce3e6caa5b295344578dac2690a2f6213d6d61741a7cdae84426bd823ea6a1a70301b45043e69f2346f01cf1d69f34fb1c01588dec19088631a0a80d1e0425529a8ad5f3341f3b0143a628af276750d153724400f4e4f0056e909a55e4b4e452e786069e3ccd86e10cc62b109e029d2049e35e8c12962138110c66a55c8999f143ccb8cab5da4aa44651411d87c42f2d981404953e6831dd7d93035a0ce9cad4db4028f57370796b43cdc9d9725042760d4502becf1e5646b527b9007e99af3d13ae120f9a1226ed3de858c72663104bc474624fb2d1873 (by decide +kernel)))) (s 119 (k 6 7 16 0xa43440500e27e76a54ed6bf149a941c83df2846d66b78096de55c29c652918c6bc6aab0b82c521efe2e92c10341372bdd35697300d473e22a6edb0c8580c32ca031a0aff39cdbc0834747e0f02858633e7ea622b (by decide +kernel)) (k 6 9 24 0xfcc9f634a882595e018e429c093bd486acb8a3dae9219d067aa87c44352ad32cb2c2f8128c7e1d47862464a24852189290664c184348e5c6269b0c2185d8a55d9456584814c7b3106758aa91050ca9aad73f10d18b879c2a4800c0f0a869921678970d7f07e512ad9a4a52050b35498c6a1a2e0d7b16833e739c29a09230a8940c7e606cf812b1408090c8001923dac89ecd22f94a48ad41a308a1cd9f243466157426025e2286a89d8ea21cd316b8005c42f2dab4b314b29b544cc9a2988cb501825b5aa95086f801b59939184de1e4bcdae23174e94380127e183da25b590cc95b5c9acf289988e96ef3aa672cf7caa19cda630ed58ef4440a1af6b88b68016081a1a16405170a1276bc899f3b143579e7931f9e001d15ea4ca3c7a8a76e35a6ba971653ddaf8193c51e29054d068690c93e817388198cd62761f395d92475393188d9045cf983107c4094a1000c5d49c6904063d6d6c0a9e3d5fd8f4671e20f2064058ec1b590d3049338062ca43068ecc1b595349a846221c68207698c198d596f4c668938b53a3ce0a219ca9913ca6034c9d60d10ca71440499da839b29e30a88e8cbcf2d769f990ca1a2272369aec263034a00a3a1ae4b0632669407b88659a2ae63529e6121782600d1a152830c6babaaff373549837863626538917cb060d1f057297ce2001b7c880b796650c995128183455f81542f0c304df3c1c9f3f291a63c9a8ac1afab21a8443558c444a62100e19db7c3d795f018348c0adc99d3 (by decide +kernel))))))))))

end OMA.W315R2H2R2H2R9H1R9H3R9H3R9H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H3 :=
  OMA.W315R2H2R2H2R9H1R9H3R9H3R9H3.closed_to_case OMA.W315R2H2R2H2R9H1R9H3R9H3R9H3.closed_root
