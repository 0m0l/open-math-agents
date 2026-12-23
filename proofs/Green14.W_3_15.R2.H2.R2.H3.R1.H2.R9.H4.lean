import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9.H4` -/

namespace OMA.W315R2H2R2H3R1H2R9H4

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



def initR1 : Nat := 0x801000000000000000000000000
def initB1 : Nat := 0x5517d140000000000000000000000000
def initR2 : Nat := 0x10801000000000000000000000000
def initB2 : Nat := 0x5516d140000000000000000000000000
def initR3 : Nat := 0x40002801000000000000000000000000
def initB3 : Nat := 0x15069140000000000000000000000000
def initR4 : Nat := 0x10000805000000000000000000000000
def initB4 : Nat := 0x5029140000000000000000000000000

def palCh1 : Nat := 0x20aa79b5b4adb0332a2f626430a12d31abaf2eac65ae7b8669a9a8a340b6737f3a34823836a483848795a68d98a035475d773da23c9b3932435461675f48638a5c9f979ca56d3e8ea7819d373b52925e89419a888f9e3f4290597d5094538b4b575a999693584e858c5b494a51444f91454d4c46
def palNc1 : Nat := 0xaa26b079af2a2c86acb62e6931a973a065a8ae2d353062a240a4a33aaba1345d7f83a6826438617b32369f473c77a79598a539489c3d84875f549d3b8e3f6388975e418f9b3e5c81679e7d378a928d425943996d50968b528c935b9a4b588953444e4f5791459490495a4c4d854a4651
def palCh2 : Nat := 0x29b9adba35b27d262d823024b7272eb631a8622f777936a18ea9b0aa398aa448b4643aa369ae6a9c8738ab93989fa6633273a53f83a76d8b3e3d3b5e9d3ca29b9a41435f544c65375d56819547675a97a059925b7f409e8f88445c6184918c94424a45525749858d99964d895346584b4e90514f
def palNc2 : Nat := 0xb22e262fb430827db53331a17779342d35a88eaa8a3aa9aeb038a4a32c36a29c64a7629832397383a6a5483fab546a699f8b3b4341375f3d5e6367939d473e4c9aa056923c459e9b997f596165818f97445b5a88409487845242855d95915c8c4d57968d6d49464b894a58904f534e51
def palCh3 : Nat := 0x622120281f332a2eb1363cb6a6a827adae2c2babaa35a7b0ac29a3803d96a22f6e9f4838a530b275a17b9d706389856a64a956524e459e435b8374959034a05a3b50a4619a8c7382844d657937973f883e8e4c7f324a5f397d3a98938a5e54815940418b8d4999519b8646929457474f44774b87
def palNc3 : Nat := 0xadae362a2ea8b2aba62dafb0272c332f2b7b31aaa9a3a7ac6e297530803c359f74a57038a2965ba148a4738537649da03f5a343d636a59439a654e3e9e5679953b90976132778889397d8c4d507f45823a8a98405299865f4f9b5e44548e5784934c4a8d834794518b464981414b9287
def palCh4 : Nat := 0xac2721af22ad75b470ae2bb53a2026b038aa332a72291faba3305fb7a93477a49a7d80848a837ba72f359c2ea19f672d32a2a031a5a6879d813d7e547f3b6d4f425736798588976a944b90928682399343515d379e913f3c3e58654d4a8b9b538e9940568f638c475250954e45415b89494c465c
def palNc4 : Nat := 0x72262c2a2e75acadb6b0b72b7daab530332f70aea93aa39a6d34a18027a47ba077a283a529a731795fab9c87382da66a32369f853d843c8a92679d81355497888642584f7f7e37439039829e93538b575b408f3b4b945d3e653f9b4a8c479163994d5c5052458995464c51418e56494e

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k1 (d g height code : Nat) {st : State}
    (h : reject4 palCh1 palNc1 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private theorem k2 (d g height code : Nat) {st : State}
    (h : reject4 palCh2 palNc2 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private theorem k3 (d g height code : Nat) {st : State}
    (h : reject4 palCh3 palNc3 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private theorem k4 (d g height code : Nat) {st : State}
    (h : reject4 palCh4 palNc4 d g 6 4 height code st = true) : Impossible st :=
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

private lemma closed_to_case
    (hclosed : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) ∧ Impossible (initR3, initB3) ∧ Impossible (initR4, initB4)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9.H4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h112 noRed noBlue
    apply hclosed.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR1.testBit i.val = true → i.val = 96 ∨ i.val = 107 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
      · exact h96
      · exact h107
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB1.testBit i.val = true → i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 122 ∨ i.val = 124 ∨ i.val = 126 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h108
      · exact h110
      · exact h111
      · exact h112
      · exact h113
      · exact h114
      · exact h116
      · exact h120
      · exact h122
      · exact h124
      · exact h126
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h112 noRed noBlue
    apply hclosed.2.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR2.testBit i.val = true → i.val = 96 ∨ i.val = 107 ∨ i.val = 112 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
      · exact h96
      · exact h107
      · exact h112
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB2.testBit i.val = true → i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 122 ∨ i.val = 124 ∨ i.val = 126 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h108
      · exact h110
      · exact h111
      · exact h113
      · exact h114
      · exact h116
      · exact h120
      · exact h122
      · exact h124
      · exact h126
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h109 noRed noBlue
    apply hclosed.2.2.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR3.testBit i.val = true → i.val = 96 ∨ i.val = 107 ∨ i.val = 109 ∨ i.val = 126 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h96
      · exact h107
      · exact h109
      · exact h126
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB3.testBit i.val = true → i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 120 ∨ i.val = 122 ∨ i.val = 124 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h108
      · exact h111
      · exact h113
      · exact h114
      · exact h120
      · exact h122
      · exact h124
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h98 noRed noBlue
    apply hclosed.2.2.2 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR4.testBit i.val = true → i.val = 96 ∨ i.val = 98 ∨ i.val = 107 ∨ i.val = 124 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h96
      · exact h98
      · exact h107
      · exact h124
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB4.testBit i.val = true → i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 122 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h108
      · exact h111
      · exact h113
      · exact h120
      · exact h122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) ∧ Impossible (initR3, initB3) ∧ Impossible (initR4, initB4) :=
  ⟨(s 106 (s 117 (s 134 (s 90 (k1 6 9 20 0xc629d6d16641c7bd497927c04a3e0bc994bbdcdb5c75d88a02253418ed321215e266137294508b9152e9931065fad5286b4674b0473c63ec0b00803e2fd6930a98bc5856008438ef961275427129e8faf32b502412354d1cf088ea65a7914444723534e22d36f553cd2da2acc42a84a6a4fc6cd8dbc5f9fa876d7129e0d0c94bf4272429301da628a899a419ea6af3d38cb85f73a3e56d93984c72e2dd6c54adf269f15f4ec804eaa4b53c1b278ac8c8c855a364a93d4f9711775658aac1a9c30acb004d7385c520dc2d065a53418960a8520930e64089228089ccaebd085432d1f844a91291524642441fadd1ccb6651913006c4d6689c1408c98e711b3a11494c1acc73af6a612132962284b64b933accb4e8b54855f839a04224e1462fce56076f56a4508b61841846bb4458ea6c9f269b42cda5d0ebaa79dad0c32c4ba4738a28cb6b86fd3aac694fc603bac54c80441b9e27af233d514774bcac644324a6ebe4ed52844521530d1502157e4315cc2b6544e0f2267c4642586191298aa0cc04d405fbc9897094054845a7d1e6b510995dd2402c11575a51750af42679f91ebc74b07f52eb4352e8049075b9375af55486e89362576a5090e4221d709548266c367847d8e2128ad718fe1d29388d991f639d47afc9e372e12679329899ad525865f2582a78cb24c2a627927980c0b (by decide +kernel)) (s 125 (s 103 (k1 6 8 20 0x315a80b81085e28d2e210881cda39a8475111c020d3d1e5a5d4d35298505a485a73b4f2668a42c918900843b2c98c9b9a5427da31c8d1492444da762f74226531c017045db144c522a0115615a285108d4939b1cf3c5e0106ba534455319305d4832a31315866d22ab29914f92e67405e1411c9a2a1417860b3cb5687098a5e4c34b81c91943a1a684842a02ce6906426a2821e504344268c17a9d2d5a10816d20a5bb329b433646d0a86df4bcb6a20c4b (by decide +kernel)) (k1 6 9 22 0x3168f5259e43d6e22190b208284fca042bd1194128f2220541354a57a67715817f50b0894405a4d9e0b2c9d8246493e20204854c066ad59505aa7c0a29127e8f5259e06008212d1215e8b0bc84acf354b238a48276aa29875044cf25ee848e48dee2124a08a482a2c0bb1b135548148233d2567a92e412826057992a3c292ce80b306e905710040329a74200889b8fd2143246392c932b42610c2802ad114650ab48f1964a6434c94b8658b62b6a4a72b54b696108d405c398464a026f978b5486471a0f12e4a48513884a5236a72b709b6805238e292a090833e14b3ac72399e4520ce828998970932828497069aa04d799b71fd4058c982162109ea94a771c9f576bdc93bb098bdda82b7cb8c0ba4a51c8bc2a21228b884abe2d6c8d96c9fcbb2d2cd3224e60d1ce0059ce4f9cc001504941a1ad41813627a3ccf919e220d0494028e37db9d2c95c40247a69c66f911333c144e6f9f21a11087e0289c01709d24f6780ac250102b66d72796042f101330806e48268a14eb39fa2a8531fc5fb09289cc41300605048299a2993489907dd148046a590a72cd3a4e6852c2cabea9514b48e9b46549c4a7332724091c4a6a585a0c69b342834326879a80689cc06db5019219a4e312cab (by decide +kernel))) (s 130 (k1 6 9 22 0x434e69509189880411e1dca79cc06780330f595fb5cad747d486655536543a10bb9d324f699314f0c80413d33aa090653b06a9ba506d0891a5dcea99a2a10397580dd728d48a0e210c88b5920d1a56ea14fc88fd79875e1c18c554875e431d7ba9965775a4dfa6b214a72c21d08fa80f0a827900a8f496e7454e3074ce87ea044a0b2f31d35208d5c8bbd83a30d48279b54fab12de6bd180e59227a9f4bcd0c5273343cd408c421525e2597365ad5ff69f2c20ccb43a7c862c3d30e9432d16b8c9e6df293c8625236543b85dbb4824871847af1b1a3f1da6cba904716341d63980444ab1b54de287360c65475875202e8f2ba2dd38b67a3d386a6a14f03a5072cc4bea653a9939995048209da728ea0846734c90802e69d0c907f9718a8932929d5b1385187b4e9c6149071ebfdb4a5452053d505e78345b875265663a4a97da13e3220c2110bf052d2744049847003caa66a38cc5252ed823b30606800b7a995652523b1a36fb2a0bc68c245233c98e5ca187b54ff21b3c6f584dd0d4f10cca7a82aa38e96a5119ddfa8392bed74958c09aaa90e855b7a51280884908c3af15a7d3ca890032e9c2ae24482e79cce422616792179aac120c028da82be4a2ba623e528b98ed0a026f99044a215db8acc87063f1e52acad02720ebeac0b (by decide +kernel)) (s 135 (k1 6 8 23 0xe9a7c3cb52caff6d50c2769d3e98a541ead3a7a959093ab11759cf234a24d2fc4fa78e494512424add49f02c504c23d869d74c82742b3853c0194d324ca1e748ca31288401da706f5234e74b698156485a540982362d57c00a27a4a314162d2528a4466cb5eb690925dd693a732ad86f812ebcf973886ad2a782173dee2cd202473b9152eb29280ac5823a5a42d7056d78eae823a541390186f56033abdb87d966523bafc6a9095d6b9d02ca4e8897971253d4c9eeb164f9cb1c1780b3cc4232676365b7ca069446901d425c2589e846dbeb1cf5145ceace899a56ab6283ad8bac0b (by decide +kernel)) (k1 6 9 23 0x7a9add614237400402a03c694d570357347840cb81010fd38462cb0a7ce8b1ca40391ae4098e5a96794413a48d7400c8daa1799c29e893732322520ad8b06ab5c525200d94068f16c7b4c5201b520baf7379919276a42315ef64bc27164cc33a4a299043da4cd1e4a6397ab5c0a65e2b812986709d96994a21fe1030dee0b3c9830214df2e042fd40c8c38f43169352aeb1cda499b5811280394a045e82884b41238d1d1c10f6a9359a484e008994cf23962ae3d6e88220d5617e4a78d104ba1fc9cdc9ab8db047ad1a42a3472ee92bd5be129a1084895d5f098ae66e929c872560176588da3d38944b7f8a48a56016cb428e7d2d574f3e0f7d4639d022e116d216190e35fa0a8ecc2a251eb742b12a88b9a1416190252c33759488ad375a31af767113312d568ab803e0975b5e4b1a0df201e89514331c0e533c4a1dba5d00581639492158047202e084c15e3e52a5216985f8aa39012eb01a26d225a95e6ebe2dda1276215310173f5a4515a9400671662929504f73879f201890a4b4d0e326317d59d6c4 (by decide +kernel)))))) (s 130 (s 140 (k1 6 8 24 0x6e6899494c28a6d454a814171214f1d185cda10c54cc7b351e978c12819120e61e8c6206687a500b4c80b4a305a604ba6c35831fc0d20e0ca92b8e233e929935197527b8b1b4e493248a1b8b5f59e36bcac2cc704294a2e6b3cedcdada4961009819780f93ce9ce6533abef30326df3f0d80f682954aa270aac82a239b1c8a3a193802e4b0995cf3b2c11202e670da427a94a2f24a26e1fe762022f2e985b465324775d5ae33bc20d24a61270a09e944134373879503 (by decide +kernel)) (s 98 (k1 6 9 20 0x92adedba728a926424245a50e42385503324b51399527a862d76ed7d5d4b14f038b2b253a49084472ea50058304b02537ce257d70d9d4001904402c565570b7c8c4614644f4e55b722590724bc2e730dfaf0065c29793cf179bd6b80a0a2501954f5b144941850333988edbd8da0053c5ae2db99d47665959a2cccbe0624a812fb4041356ae989068c4249779911ef91fe8600979e32b52c76f8021eef3314f820fdadeaf195990864a9c9e625d4b2c7baa447513c24fd30e65cd1c4d9611788401a00a63d140f513c12a5c1a53bca2d16b5847251c911c6de18338482d09044cd0ad60f65e592d60c9287b7c84b25e0900ca8bbb285094f31865e52567cf36b10cf61dcbd68b7cd853c0bf8470e257eb84e6352a8954157abaa1266df221029c61047c019fe43814ab048592d08bc9014a5b1779ca017355965ae8e99527bec5c426b342b3179425d4961c4ac2c999cd120018fb50934f2dbbd0f8cb52a48cb8932dbcca3354e3d3e995dc75d904a0b43e60a8c7a1b12a461646bacb5a97ace5a9c4aea9e1f0b81ce9239522d209a500ad690a003bce9265af8703 (by decide +kernel)) (s 92 (k1 6 8 21 0x45c01426404a92eabbde9a8137a882735bf8da309192bd25e9470470221af44e40f0a49818d4f11b85840a01f5faa8fac827ac30b867c2827801a12b35bd505e0c3d30cafa57d00a60ea31212805c959765d36494536829449452789e1cd4e15ed1d5855cf0243610eef7a286255ea626f43dd252e64b499c8c22394e60630ca11c59611e85384949c2091ebaa82623 (by decide +kernel)) (s 80 (k1 6 9 24 0x10a518925e79911611bdc84244315811a4598989b9bbfcf22cc4b5e041bcfc2cc422d40d894e09e98bc7bcf0310507cdb9a354fb7d242314386c5390f0b12d33d62f3ea7e1e598cd2e0c8e594e6f0cf23cdf2c1943ab06287212ae6f65c97f045d336851381dae8e5d424104309a518284129c0e6eaa0224a1979728a41f9775a8052919501cf2d8982d7aa1f4c5e1c6a73814aa116b8fe032031b8399c285e221c2188c1b62e8a9c5c6608c40cae2cbf2cf9e162516cb412598cb98a4b28420c0565a8922cf84a69b58195a6c3d248f9c32e29116c5354844a72dfe070c804a2d9a64af7205af405f0cb2552420d540252c860b6d283b1d4148c955831f2d9cc457d39071e9d450c4f1264ea3d347e96a233f9249932a1d56042f347d4863a6c4913fcc704220eeb050aaa7a21192f441982a65d16108d4323d2dbc96e3858a15267c253348bfe83842605f9723c4db0cf6b4b975e27d8e90a4377271e5950170af4dc2a4ac24170ce6d83a012f24703 (by decide +kernel)) (s 68 (k1 6 9 21 0x21327113cda39b940aaa00ea61630385deb770c2257896e213093df8483252993810f126587b842593474a94e94388055c270ab5649fcbaad6699112c8e03977b71e8c3a74050c9b94923a53628649f874349a078202092261940a9c9a2dcbcfea20d862b61c626c382ad0ba5195d0c724e92c2184ca18a2a4e8a1d48648c86e8162139e58324a605fad320ab261a36132f2006e58a2597c0391b6cb098c4608d821330c92bee824c66299623786b4100a0b27051638993de46dd4115150c849c08704e3681e2316df3d288f5fd37101518d2b84e9a188c14133831739d1556b9585c16f446c400376e1634eb3b1c5df0821859e04f73848e190874803250246e10d4b4a6636e96b829d5e94014c62562c79b07dd2394089d8f238a23209a81c192640fc61310191d38c32d1b8a296625b0d2ace383a166e882c630a95865c8c42a9505f741cd15d394b9ed052c6aa44d9595182105042173ca2560b0a0f9616bbb999775ca99501629416b318e067b40c82883aa17eba85ae0ab39a8cb0449064e00b31c262eb210aa172121525664085146e91155ea5408ba58ea95ca152572ca2d950962a8ca880b827e59f3 (by decide +kernel)) (k1 6 9 24 0x14b5495648f50385bc795b4d79979758599f431099a73082aaaf58143c77a4e050d2e3025a6459e689f09821ea89c7a0a7658974870a753d2a841b470c0bcb91b70f6a8d0c4babcf95d0710864bcc5cf68046e7085a03a9e89328e49d36b7b88edb84db6ef5e5ba473e65db9c365ac40015f42c8a156176d426ac0e723e5b8ce10fd0a34242994c104ea5e673eb68215914e47096a3b22bf0626a5092a2a011b0d3f50309d38404f48cd79b2c100b820cc64ce922bf2a2a057d038995a491478c65266f4450193922544c892cb6f43211c2e18968a7ba704e33bcba5f67dafb706e45455becc2df49416232fb0970b5286405952f304bb950aa094008ca09061c89a65e4e3a98918f4cc6594a210c942cd6a2f3686423d607008c4e154f82bae16a94a628be182dba30044a517164ad31aca0540494b193509d576a51792f2c38bc91e2644050c44a525540c454a094462f0c6046e67cc46d2681a4031096d1f04e00b1cd88d8268625e75c50a2325569ccb9f025a647ca3f2689dc42ea50907f0b3284d9e8190112985018acaaf144b7da0cf2151c3d0172364d5e2c13c0311b9d9643 (by decide +kernel))))))) (s 132 (s 98 (k1 6 7 15 0x17e82b8e018fa1740aa7a568b4886be15d506200aa24d600baa1c305a04d54239f4a59d72cb6621587b1208ea07ca62c326b45946c6a092c9c925d540085d282983b1b910cd697308ea85501988e3322802a4449043a3d0baf233741585832ab (by decide +kernel)) (s 140 (k1 6 8 19 0xcbb156e9fbc7055ac1a782fc0772c2d76fd2979501102827908f92a1748b5cb0888333cdab184bac4700f32563c1d3c81429f61d12b89a0c1a683a4124bebe1e4d565d5ae69b6b92b8e1e7eb52ed2a427865e869f5b10736ae16e023e498bb80cc2baec9105237524da623806b7ebea70849c979cd32a48e216c70182370b71a5bedde28da8e61391108dd9c4dc6e20a894c2960ac1d3e9c697e019b35b95cd3fc7730be1f2b57d12b938589ec41cc3367ac7471d91434cd335ae3a9b9033c9d3eb52cc70bb5cf2c5bcc26a386e3942d06371839696fb4017e8e58e8a6f1cbeb6b48468014070c49d9b4d6e5ae10a588d600c2237046ad3b895d7a1166c51585fb704412f18196a06173d9f59a7e92baff3b86e00cd58b401cf8b (by decide +kernel)) (s 92 (k1 6 7 22 0x196231001a0a74f5a44dbad418f029e25174614bc668419a14ee28765564a04c400c329a9463a8894b48f6e33894ab9bb1f6e1279f47669e32f5c4ec6afa0d3a0602b34e3782ea4c1a5f8935970a4929349d8249e19e71f938695654a099227d58b215280d1486321fac91178ae350c8541260dc3b508ac64482e55cb48bc18d8b19bcac5f819aecd19862623 (by decide +kernel)) (s 146 (k1 6 8 21 0x15f48ed4aa9a631d234e16762e8a03d113962b1e0805e4041497228bc2385556d95114c67b5cba008098c2252f2b1b56445da225402b36b912068f25271c117804f9826f2d969b2ff051c93ca6963c67165348f00e76ef3340889af37285c19c4acc2ccf9763bc9136ac11f83958a029e4bc02f663329a44faef369fc014518dfd88440dcf25e316c246e377885f802fadf6f276701191302a48010bc7679556c189fae107278808f2a1a6d112d334d2d4a05d629c669313c8732c63e39b5845423e9010320191b8bce69535c081a371958793d4f3080b724503d2dd38451829872a6e1a5b98c0219eae4813f90115179f021a3395060fe504b4284f869c178dcdb334f2e38165146718701cae90663 (by decide +kernel)) (k1 6 9 22 0xa850694196486c70340a50a2d56d91b304db25502280aaac011d8d5f11825025b36869e332cc5388a8c02b53692acf3539310c32b52062c190b7d9ebd9babc49461e98b6be9a05a39796239a0913f4a8bf05092b93cce5d394900bcf6241094861e3218be8abcfc6ec4b2ea535189886931c369a81444e595b8f6b5188c63311caff004822c246dd8904c322fd6b2800ab1ed08d4ac880b507160b5e8886352e16a062512485539d0d4559c926378220aa7670bc5678b3c52702187a72f263369b2a0124f0a86c82f42131f978d11b04881cf2730c422e96f1254e7d844a2a8aa09b65892a8b8ace8376623857340418414b508208bb67f4a506557142544f978234a766bb4c150cf17e7a4f218e66cd0499cfc4940386dce16a31095474b0ca81c8d88411b2ed25324472cc32844027e2c894a04962edf195206e18d4b219f3 (by decide +kernel)))))) (s 125 (k1 6 9 21 0x3d365ac467a54ba24671800811289c21069270e227c4908e14943ab2f3c006baa43c60b7619444069912c77658172b4d8bc9e30b6224585434fcf59222b028dc6afac61b20a438d2df68b69a5d039a4ca81c37321d9eeaa5896a932113cf94ab2c9022899434f15546ba101084014b26437cd1093e6cbd9695c1331b6c6e257a2cafa456a0ab7d146c4a0d0059f95f992f460af48a0a0e70470c4e3394a94ad533cd25aa52af0b44e9d181412270a909448482787ca02a2b79bb2c4929ba891f1aa82f1a6e10096a48290acb1a639d20e0d3288775821ca1d42ad3aab6d3208d1b0cc9b7ea305a096c49241ba5689b66944367a4e961a16883a1047055e702d174313e8cf751a847538063a40ba0816b74b82a414b5950596e3c634fcb (by decide +kernel)) (k1 6 9 27 0x7297fc66ddeb5b7118235a918a58dc58dcb04421f2e56ca5cbfce4f4856f9686895678731bb70c9b3d4e14ba0220815a2dd086e484a639d3c2b6b83942c0afca56440ca31eb4ff034ebc89bc0a12e442c3a0b4d9aca50b97472f788cca5a1a5d765ea6c37306d04f3573eebbfed0523040d7f8d6839de5291452cebac85593abd0d3c8c9d446835345c13609454e372211f9df796148a929bb645911182d7f960a475f90d2eb92f4693e820e1969304541830c6870c98b47e44405ba18b48d8ac32163920f487188ebf2d5c3c286436652d0d31b910ebcbd24474d4814b91b8cf245d44e51eac16550c69081f4c88e4d9c2404e296641c8636b9d28eb324021a5f943a2b730c4b34d124f12523e78c4ed3f214c2191884bc6961942363d314978cc66a125291d68209bd339b61c410686415941c6ac2223c8730b19d66a894ba12b6e4584a59138ad3420a19449c72b3ca86445e7b4ad68594c329ec06c8d2079309a5f748597205985bd352f5fc94b412598d69ba7e52d0d092e303206bc9f1530f31ba45cbab18494ecb39bf445a338da9c112461c20c60b4349a114961c523acc7f9925a1a402490812444c9728890402124a58ed1605752d291d6059ed2e453e888e6882e18467a7dd2ae500b6cc174a2d1e7c869814970912e638a2066819b8482927159e32a24a2de800b6ad502ba3e7934c772e8cb387c4a4d384db79a205a4976324f5e95cc805a81cc8818bba87ce9cf2f41ab1f95b0c570bc83147952c000a4a2de4349b9b13 (by decide +kernel)))))) (s 121 (s 132 (s 98 (k1 6 8 18 0xc5ae348a6b8fe115724854d2c2c26b80a926570483b31401042519aa2acbb508785837cca9512bd229a07414463038c2c19154b4404a1c7d3960e26c4d3686e166414e3eb08e43b4ca899598820a50dfa126161306233ad550f958c568c0843a58f4229e8bb4b47180f66cb7addd3746d540c6d510129e0ceab8429d425c292f97e7d210c51033b52fcc5a96c48a9cd8a220c80a311e684e240485ceb07f9d135c28b0b5e67e5f60e1d09616e4f148f61a863afa5a74e4aa24d5c062968d0386da414a0b48c450eb6a43910943438e3c2d1252ae8b44985218a588250a9ad2e05f9443029b42471a29908928e921d4888b109a7114680944920bf38c474debf4a46d78580cd4cb9b09759338e1038d7043c18f3 (by decide +kernel)) (s 134 (s 140 (k1 6 8 21 0xbce972c71d2588c6e426b9fde0369c83385d7a070c4a5f4d3519b8db259f7e9c86b3a6160b4e001e295334891c68259896201c4065caada25350a0d3a9038f07942e425b5679bcca18097df7391801cb6ad70f22b058195143c12c2eebd49d3084573b03472d2f4e2080868280cf28ac12c62b1bd0f9e34e80581a825e4c4d5ea54b0db63d874427137aa12f43cca82d0c304528db2da3351b93a3bde6c371eacb6c303fecc26c46b17d8e70ecc48528496674fae6b (by decide +kernel)) (k1 6 9 23 0x2d39942e032e355550250a69db8142370699a084d3e682a1414f1b70073590e52a3f258dc0ad4d9ff9418170798380db13d27425a185081ae12b02b06d3d2e7b01ffdad4ca424d649b45b7401459ec06b8027e6d677b5c84fe2b0e829421d2cf6f41aec64af90600c101b35c2bac9fa35800016c359a036cf6152189c075888c5e190045052cd0a5e50ecf6201ce240a4560d162be8280b6e74b70a96a8f052dca564d3d48d62e0317ece86a418bc7ab8d59ea6a6c9a6271ab2c76738ab3d8f322c48d479a2aa0836ab029b65c92a45be5610ee40603c826e6080d86dc3e03ad4ccc31a8c31e10c192b915304f1b8519a84ad4218d6143524fc080cc36a735c1af45516768298f3b98960c10f2800cc880a5128b3d0c1dd6897232596fe0520265811229918090506b726ae4370046d322928a28280b49043060588d120dae41ca5ee64585852a9c6b366ad741681c927dcb01161e149a826189189a0dc690df19440459ec534720a58de8c335822e99803b2056786774441f2428722abf5520087725a10a0a04373d1ae3620d3 (by decide +kernel))) (s 128 (k1 6 9 23 0xd4c578415460d2d535f566bb16895531a1cdd835916950381d70be11335c3ba5403ac76d1033863cf32f43241354b034fe000cbe9348239b9db9b664183226e8535a2668641ef620011ea4782102f33c8f1efd08b506c447c0f3420624d30ee24c3a5060d42c51d581a3a410938aa50d3e69b9990d34000775e191861356b8f385d2219a40e8078c40da8cb39d452062d469841408623c1a39c325f7dc1d2cf492d641095baae3d1162371b03e91521796b1482c7b4c3b5b5818287608f8a9a6e6196a8079e179b7da7ee40e1a582ea8645996d1d77985900006bd12a420dabb62b1d76b85da408c3a1908b1e7858a8ae160feb809016e4bf7d0d7ad9eda0a0222deb4c927e00f0c9e9bac0e04ff40424b3d80cd2437488080a5733ae659d22230fc3468d2f0c88886c1e8c755735a83b9f25983437179ea00870ec8d10f1893d5eb22fd783d18c4680d02334d10d7d05200a52b3ae878cfb68722826ab107e296dd3d30fe132b4c27ae2bd48f9a461f30b85f7d06e046f9becd4bdc8f320e4d22a811e33c4b15576bd48280775e18802950f4238027878d0116c3eceaed78d629a78c0e6bc85b6f843f229b54563b289453419e143f7bf1298b7672b032551679a8ce80e96b9888b3afcb (by decide +kernel)) (s 140 (k1 6 9 20 0xa58701e0314fc602da20dfc0a9e5e64060f0a13d43c71fac0b3d6392bc70418cd555201f90ed1571e32a8198aa2781cc1f901769c101b819c281d5b871abc418970a11c40b485019158caae18f3cac580dc5e316d5fae53d068d68e3c40bc3a3572aa4d40484c2b69d9f91147c0152ad40e052131a78bb41503d2ccee6f357387af2a0970d964279dc9c055a5c2fdd5008b8057e5d2f928c559ae4a0d4c24b36a0e791178c7900d6b91d9d5bad8195e1775c2d0a5be40e21719434e0e8cd53a393ef844b710b40f2fdf9709e0e48117bd6840a1e06d4af331442111d3590705c1d23ba80ae121caa3931e42e04bc188df22fce1e84a948b06e970806879e16aaf584aa3cd54698306663b5e506784c5f5e34a98f73aae829638a300cc6b16740ac61176b437935d54a882e8688bc65ff5e849458c06314510616ecf4f49b87e3028aaab7583c642d063175f63908e00674dce1c2b22e49a90a72ba7084d4f820c3584e5958d37c9d0a37728310508f3249a51883490c9d9cd31182d5c2bc02d5fc50c8fb4bd03078c049f2648461443c7adefe37e089a6a5be408d36229bcb5d140599c66840a3a116e34485fbe88228c30be1937759a018ec11d7f07272fd70add6d17d0162b85f8d8a3a5eea2753f3e9a98f0ac25512f4bf2e6b (by decide +kernel)) (k1 6 9 22 0x316af59afc2fc94658ba52cc4b0e11365b23cc68ec626ab6ce2305a14abcd2e30b68bff156788a087998cb2c4e475ac4499ce6b7f8e4122d2aab861eb1997e4023e1ab140a1062ead446512bb81462ea6988dc7f95c76650c351d3f4856fca21a6a5c290d52c63d11580acd6e8b2cfc40a7d1269c0962b7481f8e1ab62b55a187e5862727e5c2daa1aee4f22a203a4271981c208065d2a32a98879b453d56a9f156342559e1e00e1f9224bf60c6196d5db088562908ac1e11e82a84836b71d9c516bf07248d66b92a9a958804679f3dd8e5da9b914458ca552e55c05358207986d9e5a9d2288c726208a460cc7a919b65bda40e79a42881e634636ce6156cf3aa0a0393c1b13219f3c5c845b34cf6b0463c448d2fb1f2a9c80a499e88309d66851f1c9b8e6b5a3ad1a68c6550161b58f8e023ccb4605010be27cdd8b37c6d0f1c815d56234eebb542e040038ece55e3b169cb8300c58d189bad0e637aa1e6118f2b (by decide +kernel)))))) (s 128 (s 129 (s 140 (k1 6 8 22 0x58da2621189a6bdf68195aae328a2eb2514776bc1273abda88417df160d3569742f6c8f1b23575199cdd29684216e26b7934e545be52c740ecbac9d0c752585c0631605ce096313801ea8d4b22989856b0ee69f75bda8095659e4d2244a3639201e68892869257100f87a9e2d24a461af8e114bdcf5397a3a63cf631714d62322c36f1232eb405a6b9b7e81c18dc62d3d2b8af68308b466f435a344673427255eb24a16fb539649575036663c7668926f0e2869c6915af5d2d2a06c4ab6d33d250250625f972b56ac82dc699894096134ba6a197c5096af578bb845873 (by decide +kernel)) (k1 6 9 22 0x3219b2eb28c3200c422e06a6d538941268fc02d71f07a556a39aa3b22500e73a299b42bc8ce24a3100c083c4f118b812bd34f5dc9760da563171206ac6b0c9503283e1eac5b1012e2eb4f01bd0af9701258ecab9bc4f5dd605188ec6d9967b129e812678ad52b495d2803d2070a03d81ce14048cf322d5aa42b2cb4a3ca5232b7eace2717822f6b21a5c46573884bc78de08c4a088aeacb6a5240b3a68de8e68f02b389eb25e1a583aaf2a1396c2a2d04603b18e455aa4596015895c4b9317db893422c06ad3885c6a572096b4fc403126b4af6948bcc2ccb983b1a0d874bc10b49c3559faae24667b512b23525603b6d334e6056c8f5ad0d601ca8ca30e4d5b8dd3b56061800e66b8185d2cfc94ac944a99a7c6fb2575627006d5cd68bb3485b9d31322d381516848a12988db3dc7031c0f19ba76b8a49626a1786d2f24902cb8511d73c1272a6f9062a9a2f85a089af94bc1240b3c87ae2fc28680dab3d8de2e02d11679e2319e668243a70727a92180e6a31c89c8f32712e779026a529c5612ff3720e683f4d9cc994e28ae490b4c90388c6c334d93a6c8f594c0011f69ab77c50172e569ac75920480e651070ad39031e8c6d4958f351b612bf736a2823688c4a55be2c834cc7abaec38f3201412b33fca094c0bc60850322d7313599c569989883c42918adda703c16f030045c4e56e9cb41a84735b73 (by decide +kernel))) (s 123 (k1 6 8 24 0x2a6ce1c45bc1460534cc54d706847f3830c86810f05be650b6ac8ac665120e2886aa7af66393e9c00195718604d43c16ee0568100d827219186838acad1c0d5554e9a9cf2a7667148727a4dceda852104d6530f89b2dfad01514b27adae6a72e0c366005550e4d6a468f0c84a54c48cc8ac9364d2a660cd725c8ae4cb1c7041fa7419087812223d8a9fce034879a062d622c789e232b1149a09a4039152cda8182559b932511fc560d15780d90ef152c25fafa4d7565e6e2b1b9389491ae937dbd9742a39119c5f579844d68981a0d87e5e24b90fb1afb1d1388a374fc3d71cbc10eae001b9ae4f922286ab4916380e4e698b (by decide +kernel)) (s 141 (s 94 (k1 6 8 23 0xd4a51040d4a0f4a1d89af1ad1516d962ef67bd6d2d8a311c0b1c8dba6de99b1d9f5df00a8d1825e986a697f039d580dadcfcda1a2e7d59f892c4aca15e418970029875962a2da309956f67aeab8f443c6537b883169ba8c5f5658a66b15a15d690dfc59e602b61ba8ae193c5e8505102336ae719743728632e701c9fa7470255a14b5348c9c16882b119d5a534db65d482565b2e934e460b48b7584fb868311395ad23a2b36a58640628eabc6c6bb38017ab6b84200a50d1bd59f5df07cdb4c87e034a1e84b0ae4d0fe39304b1700eb (by decide +kernel)) (s 140 (k1 6 7 16 0x139663f3048e2fac2edacdf206beafbb35d4ba51245a64e597fce4c726a437378ece69833f59ae2a2daeb5f5bc69b749a766a3c68872a0dca241fa34460d134421421689609ce6bd97c129e1778b33449aee4466d534ec1a62cc6ead97f5659d903 (by decide +kernel)) (k1 6 9 26 0x1f9f09951d5199604808c9cba15d2531348f65e14e7e2b0e9d5189b680dabaa68c9b9c0dda70516158f7871aa54539dec7e129b15d0d688f3d496d76552d3c75e95d89c865a372202299958b510aaf308c1612d6a053f9e18679726154c02db8096e42a536f0ccb2c64032dcdc9f565bd6690af54bcd06cca09ad48ce0846345a663cce6b71c95469964d3451e3d1a46b109c1677b779579027c69726dca1a0e0b048902f408574aed31b28879d0ac9a43973acf687e0b7fa1a32518328a03936642ccea0a43a4259cd0a783201daa32b759ea668c7974159ac44d7aac49ba5b8a1d820806da3f5814c702663f3ea69d26d5ab46f4247e58b5a380c7989eac4f0c8695de4b9b44029a0cf6aea951e533300cc8bb54dac5c8a299b164af4827394e405e3a9cc01a7357e9c8f935a5334812f1059661a28272f3057c498d29035ae46d13d07029a6d2bb3501c24cd7060951410d272cb86991c320d010716843a521f54ce27d98e071e86a58c5fa778b44ae1cfa8e4b2076334857a60d1b1010ec8b0f88c1a31eab163cc86d50d8c4941ad485139548212d2ecf9adcad1b68536144d20a11e305678841fa519673a18967d4d7136e789bcab306ff46392dce2703162dc9e0c36d30ca8685406256196d735a9a623388e4f8b (by decide +kernel)))) (s 138 (k1 6 9 23 0x12492f5a000970ca4ac2a86830b6b302992493434a75c1af1c3d72b10492e22df1c0f2d870c0ca658fd464e00b8782a629ae61b44017841e9cd688c3f2b501c096b4a61b7a973ecc199f134d860424e1eb868af35969afc39bf8638870b5e58240a1800ab891a9c033ace77bed95e4276bfa98bb1dcf649a7f2e72180424e1e35a1007eae55ae1e00b46b9faf5638908b32f51189387ac12d404b5e5ca4b939d6e9400b5be4bbe85e6696a00e21b88d53c2fb669d014f4d2a6084e6e346a5945f4e138f494f1d0f1996dca106796dca0163e4f9425782cd1bdccf3e173ea86acff26482762f207e9add60b80cd89c998d72597033c9259d4e2d207e00f29abb5ca03a563c702cd542ca4a121cd01b16434f8adc08e815dcfc8d78b24a3504ed5b0e26eb786883d368722964146a1e2d60cf12812b9568cf514d732dab8317975596d465121c68092878b58cfa15b24616b646651571c0d354d34e6ae30e82cb0c207f4ecfd4a57163386a90a61c435aa98c22da90daa738b00500fa387ac786af4c588cb31c25ae0d5139271ab02600d51c21fe1850c190389b7307c0f329af7642de201856055a01c3f152c76611624f5d5766895464b9a26308f6ad2982e87e3b1ca2935f5556de643ecb1d3c0458336ccd38938d7dd1d8c5c224b2ca765966281d9766bb93ea019e5c765ae2275bf444202ac943065906759a22cd0e59bdf01d1ab62f2ceb (by decide +kernel)) (k1 6 7 17 0x62d04b5007004b5d9eb88ad271b2d4cebb0c4829e2373958e386a6a57048443cca6b939cb3007514d72694f54a6fd091388564e1a8e99d68b5c9c0e9d6f96cc05126a97233038b5997434384523eb86f032d567f10c6fd1f3881474db9f932df20e30727abc3c8eb55ae7d706a1e663 (by decide +kernel)))))) (s 134 (s 123 (k1 6 9 21 0x16dc3f8ca95b6903e8f23e4120d094c314580d72b51d64f92199c0d4659eba45210bbfe607c5200b51a740a429abcd322f3e2b38b13b5eadca1538859778f82484c2916e89e110a90e22a7d42470a32e73913ee668f8458548f2a03adf0536d74521028b9faa30ebf8720d48e6a018d14bb9148f135a7a249311f56c822a242c2cc9a146831e6880da21a6a38dba604833015942a048534da3a085e7cdb4d8445e51825e21e61e608ae9ea35cd0120e46c31a26dce381ddd4c407d2d4e0d83500d4cf73eb8a6807a4c0b3a7cebf498b07f376bc5be0aee00dee1d02a798d7d711002c8b04a1e15dc364d331d34440d805f4d6aee4d0521306c0c69b796b74d053300bb9c0cd47f3d0c13e9a660d091549f090d5110ed68d1002c69b73 (by decide +kernel)) (s 129 (k1 6 9 24 0xad9e624034c586572069deacb057847d5400664dcab2f244c4034159008446203ae430e06d84256e6a03b7315526e51726439688a524e57158dc9ae83420ae56641e62b5c854cbde9048d3bd2844fc2fd218b4fea521ced6114946e481accc078a7797e227261b701469f168a1ce2723ad4afc5218794342fdf906191b83ccc7b365981a945a4c477d6e7e35f6c5634dadcdc01aa77e5634c2700103b52940b1db477baad1a9e2e82424fa0c6845c5e640ee55c7a714062b240e4f5e23afd4931dee4cefc4ac3a19045b082264418f391e26d7786a0da335ca38843af8b6919fe46bc470797472663d1a645639168a544439987d0fca1b8f160848cc43f060d564f06f82e6273002e5e840e4168d8639ba210ef5e146aa431c88309d40d7297e51a94e878dd5294147560320d4e53bd68f4add22c627aba2210374e863e25c402003b0e4cd449450185e4cf2872120d2ab508e0101666c8a303ceeb45c231431d6a5720343a51fab84047d20db526fd3202dcd8831e72345b95e362110f15796bcd80c4218f89b9e9639500c35da2bca1f82a343cf1a40140b33add742138dd29640caf75fc494f5438bc9617781f442725a18e9b03af9a37129b56068c9a2c859926f55af5c6e71683123f5e668508b7e89cc68eb1c9d35341b0c4b91bb4b36e9c07289198aa1038e2894694356ac03cc86d73409040f7a253fe40e8345ce62a2b6f43918d2143c581c50ec26e8046ea10f7250c968efc2a09144165675d33 (by decide +kernel)) (s 141 (s 98 (k1 6 7 14 0x89fa01b0580d83cc0a80d126e8ba5d2136940156ea509a9dc46d04981293930955a2a8acb521739ea6a4608766d00f00f3e22e78a211e242f2a46f5f4772090f1060d72a52c4272aa02ceb (by decide +kernel)) (s 83 (k1 6 8 17 0x3b2872a2a50e432a06f4140033547852db2821166d900149452dd23583424ade2e88bbb0f66d001b368908800a05ceabacdd34057f2cf17742352c516d389c9ba542f0f3acea6c13381869469745f35d857b4296077450808595d5b0a5f24a212c73d573ef1adca8a0ba4cd0d3286cfab1d29121ac8b8b01f37998483ad3f23442d660912d800c19d7b3488a6910cdb5c156f9c929ff059a10269b16902a814ce1521508e874345faa8b412dc8140307bb568a1c90029c8011191086884e2c8373 (by decide +kernel)) (k1 6 9 20 0x26d1a3ac4f30f91c161a60947330330ebb2f73b9b9c2cc387c81baed1ef75da60dc9faa0d2ea04bd63cc12dc764b0bbca5b93c3acf89b4b3b54c2588475d85cf31b9d969365bd8b62512a387c6a62dd4f83cc3685735f286d1605296d434aa2c8f3696588acf7d311f3b02b5c900d226e568f53f4a4033ade69d37375adc7bc123b6d7f5b9385cd87f91e63431be656b130c54bf39330d994352b4071c22721d6f9a25220a1b98d38bf1c6df3bd6935013545dda961c89b50ae9a0f9285fcc100545880bbb5187c494ea6a5304397e5a5510bc0d350f95441b9e29f200d027c20e24a1776a30ef27c6e6e450632cf13d02483738034d128961d510f29a853555f45946674761f3c27aa9eb3b5542441ce407a59d625e28dda9980a0258ccdab2cefc1a876bcef84896550c1ac6a16e77872cb05ae61038a04a0635fe439a2c093930a4da87fa0e09e5fa8998228630c0e7de34d12876617e20858565556eb44829295952fa00f010675a2401c948ebb0eb03d0c37cb917eca874640483ceeb (by decide +kernel)))) (s 138 (s 100 (k1 6 7 19 0x13469e856ee4fbc0227a58866e43cd9b4048c4958305566138b5eea43539aaa0e4d4c29c2271e0071d2a6d0a16e5f97245d890755424018647967aa9386c325120df224a1b8f1ee6abce841a6e489ca3815f48427c2dcf9c0b10de46125349eee4fa4583a051a864f06e00b (by decide +kernel)) (k1 6 9 24 0x39ba781c6994240afca124116d126991a8934c80139e31219ad4acc8c0b52c6b49b41e860e995f484a5e6ea9a21231e31059d627e796832414f02bfd72dba0b0880b110a2de8a0988c95c4e0578f290874c1264cac264a6430442013261341973d48ae5193062029f2a58a6b80c1a00232bc7d2102bd874f09236184d10945dda6a1028bb9f0e9b4d0ac2761268b749b4c4a62cf874bcb518d0815238581958f3bca50c6d0595b85284d535bb459e8546e2cf090b168ee2536ac28b3b35c4f421043509c1cd0a2579c460394b89e086a510d3ca3e76226d01562ecf42dd30c40f029d2ecd65373e4e58b69928d30a7cd9e4a60311b95810281eb775352835311d0c20020a71c8c9440d39944c5e5d560b212815c4a1394c32cb87a42094802c56d53042012e5d28cc4a8211b3c7d00a30c0a268175252ab8e60371ae7baa620fbec2538972f407a2466843562e2b2c2089e66500977484ca61d8f5e85bd11d1c712132a36d871d4d600c0bc1a4d047945f405877219a85748289cfe5ab4085bd160f39d9eca7a3c351e533c5be9e57316e81523c0155fae5605a349bf4d4802df8b35c1c494d138259c24b9c484f165b8f3d65bdaea651389a794e5c4c58ed11e5e3000623cb930907410c49c00942dac583d2c76b9d8805e6fbf344ee39b6844c583cad129c5e2527839dd660e4217436af73f42a79e9954c43c12c14186902a11a8078c000c4d7cb0e88471928948c0b35c6000b4ce9eaba78174c6a2160cceb (by decide +kernel))) (k1 6 7 16 0x43794069e7c121d7ca94c2882106827b32826652d5b917be91cdb2dc6d21166acd6af6ac8eb02f10a96ef412427d2cd720d11907c1a7d080d373849d605bad320107029c6f91e663 (by decide +kernel)))))) (k1 6 9 22 0xa5a041406251e815278251a848a6137c816a4e864590e20b3c67de63115e102a5321dc76cf7d3e509a30c42b145779324af22283985a3803963919743117e1312d6236c73b04233807188c6270b2184d03eb73132e6596601031455042508ff4c2765ad0268872066842fe18852804b0610c8e3529a10092f2d9a708bf14629ae554f14f185c6da210e10882c0b038c56b2c46290b038b4c64f304567362b6a55461cc2d89eae27864bcc85f189402cb9d33bc988be281caac4b161f0800b27bcd629626a34c5ad7a966d61199638b0b4a0ad60f42792314d723cac16c70e85c42e936e81c62ec33016d1016dc6ba6116f12a62b35cb53992ca66114f12c094f56b1722369932b2c99710b1080cda08ce6ef786fa1c0505265e362c1e5cd67cd13c9426c4b4b9305ce4ddfc484d8bcbe5c00b4e98129c54ad318656f109cf7249f30867b3019812bc558da2213f2e6b0e2a5d93c1205502c3084da12f2d694ca1fc2e56545825b2e985c0e72333b67e12eb2f2fb7d3f8a3794ccaf0b3ae5556b1228cdde8e028bc8251bcf081c21aa5081183a251a9c4ec5bd499989630f9b0c9bfdd58c368f81df2b4dbfc821250bc01a05a6d0609357121860a386ec5a651d703 (by decide +kernel))))) (s 119 (s 134 (s 129 (k1 6 9 24 0x45d167c24420cd28082d24333eab3d675db1cd282b250b3ce9945caadc876e5473cafbf6b94111d704dd7547e5630230f96e06e2e5b819858e46d1c80844dcfc6db040248baacf455b045ae4667453b0b380cb6e124330891cac9128332cb7e3de59a14434cc80a35156404d18ed6e6e9a22219241d7d1655455d254090c9406914e4f1c8aacb61850e5d82b587175404726591a2dbd4346b441968d43035b842aec60b69ad8ac221aba286a0aa0fcdc85902603f1ca5163b5152a8b9e06883cacc94fccf21203610805466781b2eb66a011333ea6a8a01b1309a57c668f125d664c56172272bacd5440afc72a26ada92ccb4b6ef2b74f3ad689364fb26a783a726a2f68b0b874eb4e9ab6059c55932bc68c409ba3421aaade6810c0b77215e835a9a8fcd9538b46a397a10940a91393c945159db3633b956d0c77b5a9f999371b9dcce247e390d6c341c0d0235279b4499ca2ac193916887aa411114230dc6bd0f5825395451cae47574d62910f32671c9e1468dd6f29d1c9b4cab7541b3c518461e94d1f980c4b353a0b04a4f248cabd89c51c80e9e2a2727144b9440455f24a207112c3138a32959d47492e22a6072bd4563224a48491a855ae76595e6727340251f1cadcea8571c928acada01d5655987e53335a4345119e50557b50b85906567ad1f977d6a0df2cd054fe45530848f61940dc9432cb12524fa830e0390a8cced6d7e7785108db24238a1bc02074e4f3369a04f30934f608b1831580eeb (by decide +kernel)) (s 135 (k1 6 8 20 0x1595210a2cf8be68691728f84184711d7b24d157bffd28d22bb1a2cd3908a055c73c6dce93ab20456e58450d06ad758c0674ab6ef5027c2400d52b620d5574a87b0461d00d90dc3a190d1535f940a3a2db047474d221c41809783f14a7c924637203a94d4a38c9d6106bc1c366b527ad3274246421c0f4dbcfb7ca919f2c740a6674a58e6c4d65303a32b2e2dd6c832f180d8b01a4066b9ed464422ae2d88e9b1c64dc8074948c523ca8badc972426278d0648cea075794642ce1327b1cac6e1d55605f264051909ec771ea40201b33 (by decide +kernel)) (s 123 (k1 6 7 16 0xc949b9cea09a34242a69fc587f0dccb6c1286ad3a09af0c362ee99209c2392698b6380c29d25401098264e8f4896090a6befb5c4a04d07080d86342564991b2880b30dcd99c2a660a28cf513573563d6a828a9aead12d7a1e68d994c5950168560379325a305240a88534ac919b04865391a21410b187d6ccc56f662809b500eab (by decide +kernel)) (s 130 (k1 5 4 14 0x7a9502bd17d013b24470ce2400494c (by decide +kernel)) (s 141 (k1 6 9 26 0x3666971bc790104193014dea3a1b1390049142c08c3454ac80c949f26bcad730c1604484a36a8af22c2aa242fadabc0292aba81b2e52e8345084259d66b480949053cf1a51225486fbad458d16c19f28551cb2d01b8812079080c0373944c00877db145d0e9534a859ea9f320634ac5024128ba0b113221e00b2ab1d978b0c517df8e6105964824aa0548e8fce09b0540c2005fd759b381388a85503752a4ad212deb759e4d14095002ba80d4c3e4075cf0a2924db4d6c52a0447c63dd74c0278132d464a5740495ba5a68131c453306a404d5a5405e68808baec603648b197000329ad5a24839f1094f34e99af18d763a1c48b8dd2321575ed425ae7e9aad301cc9e361b2801679ff8c9f2d20055804b3ad8bd4ea92b16a2eb099d02b05a3f85b8d02894a3076409037512ec0cd203407a8c08f10d13959fac818c76a55a6b3c87d4971406de6d0e2fe01e81cbea0368818502a50571aaa6812deb04c93b0d861294a82842a53e1129173461306c5b73548973e0a6b72b3cb52021559ce85ca02a41982812c449cd75202797d7095243fd6205d6e2ab5adfd93aac760f4f964ec0a604034af16ce04bbd67ad3691c4da5cfae48aac7b430abaeab (by decide +kernel)) (k1 6 8 23 0xeaa429d9cb251750d143376eec02a801e9c721200357b5e9c82bfd010098fd91a2866edccd26902dc8eb2a0ad03e4012c62463a662a15081343a916a7c32293c86baa4b0484a49aec2ef9564647c52639d486ad8b1c9f3ef8054848253834f3ca8eb949f24296d5aa59879b290f59504819eacb18841de64922da64ea2ef0328ea8086195212560cc7a9c134c2e74317415a24ef90f9828004ccd3919901501eb84f13160bd59e4afcc94862f065409924a49bc5839464c1dd00d4ac78ad785150e9990952b2ccc31995a832f35cd3acc9941524a5637cb3212c5c8c72558ad4aed558cc7e610a981d126a5615a9326a93d83a8e29603aae6b (by decide +kernel))))))) (s 128 (s 129 (s 133 (k1 6 8 19 0x53447b37bd2b54d0b98b1182b4aa41d6ea8c3a5e489c37b992fb792d29009ecca21d6642843a15d6308825916db44531686a5329609cea516cde6e59012e5423afc39643b0690883704b41c524bbcbadfe21c55ba2844463316b4f25ddd3b7e195034593cb6a8d11a81bac1114b22a0602aba42a4a170ec94332527bbed5b3790464d678f29020aa5809d3e81b288a8a20b98849c800c961d68394a8ca224e09d99ca74a067059b49c52f6404a8e1e2877b629ca0271eb12049b2eb17287541330af63dde8b422ae4f51b0abcb3ca71468c1146d6126ee271cb41b0ecb (by decide +kernel)) (k1 6 9 23 0x1d485a66e5b176996eae42de28acdab2baf292d52eaebaa8525b12c859e500193464489bc554b4dacf0ddceac88855ee6380432164089ac4326a6e675645b4400321d71640b242226ccee856ad7a2da3270320611329a94691f86d268d52c3af22ada69d18914b6452b1a80755c8c72a9027ea844422aef949cb3cb854c9da466022211109659bdd94da10a006759a89155f63a6bf6809359a48ff64914093075d5ee54c31b9ecd630e5a24bad632e82045ecb2e862ce078cca68b11834410a2b4e552a449cd11113967ad1024c0d49b12726c651608d43710982d405268d18ccf00e6bb910b0a7eccb5c55148b569009ba9c21e32968411146ac922a6f58aa88619e4282c05494f5609a0ad42fe2b186d4c4da69d7b2aee9ccaa55b8a01834c44660426a21965d46859fa6af35a35a724b6e36d468bf0c309b5b9b22dfa98655897495233182ad66156b503419a6cf25d24b480a99291fa6d31576a46fa78ff7478a649168aab735085a482e5b085572abb7e9698eb4bc64049011539cc52085ad99bb33cd9eac925a6512e61c8d2ae748c76e644fd965b2cb1a226db25a332091b6cb2d8c3197796a990304cffa04853998c386a355b6cb254a30ebc32b9e7228a74032bac0763 (by decide +kernel))) (s 141 (k1 6 9 22 0x1d92e7ac710acb9581fa8d393b3cbd7c8d9990e9b2d1050af391055ad5ed7ebe5c168228ad7650e840150c11bed6f28ad9948165c256a4bb1a28120be929bba85a4aa861c09510c129f85b56acf432888ecc15f82535f8d1de4960cce5781bcaf227288013385491ac4a4e08d76a729324d0730af28ec689fa4928070694dccb6c002d3f025f2cb6a8d12a3a86c56271b8e5b0ecb959a762892c08f0e6f226bd968d9d58fcfab5b2302796ab78bea0675bd6249cc70e8d9348542069dfb48cd58c09a3049d0c840480922734db44e25e44068c93409d05cca324d79573b1e0d76ed4d352825860d2891cc8053dcae678a22271c79a41b9812cbf582aa2d1afe23cad08f154e251810eb7ad8bd4a86540a12b0a01193348097c0df135642144912ec074d86b9fa326ab20409e03ae55d977a8bc9157d48c72c06a0127825644f9559644a5a00d92b610324223c1dd066b76d10a68c80b9874b402603799ac023a3280b5d8c0619156084144aeae81b3b2fc01c0d9007fa2afb2fc4a4e26dd2a26e0965505cd7a5a29ba761d7d6550379855fb22268ab01ad7d9ca56e9a13e25487360300b26b732954360168c6a5243b2f9204141a3ab1d22cf11a0070803ada425a604f940b28acb3c85a6a3a15e7e3256beb4a0cab3ebab2af2eab (by decide +kernel)) (s 123 (k1 6 8 19 0x2ad2e7d5947108d6a1ccbe5923a7c93e5b7e3d0a68a99242026b4496134767964502c6d992791f2e765059676af96b264b4d9564048e59750b5e5000b0044c1038103c3ca4281d98a112d62935ab5993cb9ac1219464b3d6396818a943c179602522056291c5600d859fe9ba4e101659e7c12ca5ab66a992f2c09b264ae8b8ec9a12b1c0012d194d7b5f621e49d9e5d8d0a6b2235557809345c2ced36ce071641095b089b981c8098282914042c48a764dc1fa6cf0007c5dcf7d8dc72da6af96c7048744661dd6d8222ee35000644cf36742fa22c135a2813546b6a4d04d33d676a4620dc896b33f2d8b (by decide +kernel)) (k1 6 9 25 0x7ad9dca8452ca336b48b79c52c71f28964632db832869698064a9f44e08cd6891520e4acfbecba2b00bef8a0de6580a9e5ca53823ca696475d8e74eb44193559013a9d6995901019eacd3cbb1b3394a5efcf2b21ac40e85e58138272a6afa8d5a95c8252604e0904f45d50b7e86b022b249944fe5e558c12ac727091bc2801af92cab3d11f8e4a075b160b44ac95222e8af30ee4d356e55a2ce94eb635c96332cd4b9dc06011509125dbc9772c674d5dab515253179755cd62c0cc53a801562d5aee652692fde6d2f71539204884a00676a287c1615356d386403229c1ee4598d7ad9e6aecb7560e42af2cc6f796d7258952acaa10375b05c806534d4038b14b0013404ee3a291075eeb5022c04d5880416ba4f9dcbe4d23e49d944a1cb55af5a9112a3a5cb816c0c965cd58d021d7e5b3312227c11fc8afe00c1aebc9275e4ccd1446d00ba856193500eab8481076b31a806a50928720821fe09449a55495238604f2755acabe4952496892404233f1bbc3e5124a4028c9074b45ce6bc9abc1eaed2d271a823d8748e09280d62b6a82386f8f011ca72e701158eadcb49cf608826a51a66096a43570e6869ebf482f4438785a0afd497d533216cd49674f2809add6309bc3698dfc4aad63534d5ba9d70258adc034e9abe2c06c5913 (by decide +kernel))))) (s 153 (l0 0 (by decide +kernel)) (s 130 (s 129 (k1 6 9 22 0x236eb49c4904dc7640a184512b5433ed0452802e3e6dbbd110071452e8ace1c8c0984a5c235750b4876600627092004129e08b4cbc6a6202d9615923bae4b9afdb04e43454628a83d20e02582a8a2cb84f54f0584369eb7bb3316065c44f1e9463353cf2c4c841986a089bcc291989965ce54cb95f24c2190d111e94430009752477b4c9eb421089c5f8f9472b4c19698b9db4c9085c33c5411e7f54b1685575cadd40c736543c12a03256e4d49208684b3ad669579e590263d04236a717924ce0134197d615747062821b74f113746ec4659d39b342b810ea96e55c32af2488e141385525f1287e4aad6832f799d90301d3335c0c1e8d48845b19aca6ec19974c47ad5a54544618cb98364a4ea432a98068a9e1e940006e9e88645b592322ef1675032b (by decide +kernel)) (k1 6 9 22 0x2b44a54eb5863a60ad3163c928c6f9257d3d58026658a0663d638cd0a462caa16f5057133187074e31f8a58801a542d319f385967773498e6664958453c46168566033cbc1016b25a2309ef67e077898157d77a3e5970d13f4c02349a14f454cc62c1e59d6c9e640e2100712c14ccd2558b166072ec461d6d1813857a65700948a9098301032b9ad68b98a5aff2a82972729204b19a84db636da2384892513c12c6e5499f1d4109cbdd8186559f026b895325d8c73b4bc89c4933e7f2f8483e6099ee43abcbc1570253efbcaddb48c2e722cb7dadc1291e453b859496637afd7aa32c069eb29c67a135c9ca0b20bf901192140d107bf860a04e3f2923cea4411787248c01a3400f4cd8b59b276e292080f000423b09ac5be79d240101024d70a2c8250dc25c04b164528e210ab8b008bde04a4e10088402caa800b2fc76aa13823ca8bab8f9510e37cb3ee9c8063b1b4504bc921d368220009ad6b4553ec84656ccc89c656a8b94f8b53567ac832404d492168875755e572c08cf9e2338876e27209c88778b26880b5dede28a69e0656b9814cfa98bb5b5434034b8804639e1ad31f740384a4d9064c0409193e7c718b46a902083e7e3bdb09a259ea00b62ea21b26000f53e7a8921f0178735e1b9016ba9a6422cc9325510c02d40cad99b13 (by decide +kernel))) (s 123 (k1 6 8 24 0x35b05140aa22b0692229694c03ef7bdcb4d64d1dd305a12d24666568538488c11bdc1230f4495e77bbe06add74a259f4ba3ca5a4655644018273b9b028a42044d1a54b1aa6af925a7261a301b6cb1244dd1216cb422de75a61aa5681648475580d8bf21491ee7581a6566da2190af751136be90041f34312d60a40895407d06430dcea021a78c9205043429c2be3f2ff32501869ca9a48a5c9157c0451a373ca02f32e584225802ba01d96cccd601f30868234f86ab503a86857828ccfb8251b7cb4f1a2d15e11cc5a0949605636db057422c6585e75a44af1682cf2f430eb3fc2039b62b34fd02279258d3b2ac005782885144b23ba1a30b2f76cf169042182f069cb67ad3c7e5d5683 (by decide +kernel)) (s 129 (k1 6 8 20 0x49bac0c20b41a7e4ea87d340f35fab09546a0c2db9cd99ca8068c9a1cbb2c5599e58cdce190a826b041952cf20b463f18542d8e5d62aabc1501528b4bc2e62126058c30500ac9618052e4b3418f261ef0eb9167c06e72646910f32097256370cb0935021274c341bcdd0f58092c4bfe0254fd22a3aaaf013748b6d17861d97472db97a113e867863951cb96396202d6ccc4b14689c2e4b22ab778e5c0d746675489280a442cbfe5ef6c2116948c8eb01dd679b2161e5689faa591119c6568544401b290860d168482b43060e482d2f32d5a65292567f00755d33 (by decide +kernel)) (k1 6 9 23 0x59a530cf8b4c10074144dcadd09b5cf5d089b81ab7452e9336b70d2cf20e9b944f7903469710885081d90659f6c6f595879ca01002c16d7e846cc3d00162994ba2e71c61d9629c034e6215d59f6cff2c10acf99b67f5a03300d28962b71f33ada52f194c31e2a117813418c34150d2092807910b2fb3a182575e5599ebc062582fb4068434b3d3247ae0503328a59b29982903e2d21c2aebaae2be5adc9c413412f28be0497e56b6849b1a6d8a312978c85ab58305802524f783305f3b33a618d96b7012b3cf4c065cda65d59e94636925a5d7a104b90c4cc5aca0418249e3005c21505229399cecf22de7da2d124694cf294b44854d316b28425603aae6b54b11d27048af060e689084703d823328e9698999aa43377f60201967916ca91e30a4de0d702925241a5330cdd6902580c6a9409686acf48ebef28b679f168b834b3e0ea98b1ce714bce404bf2358ca202ecf456222123e6495a6f0eb1a029f329698a7291d2d24b7ae52c14864249914823c6d9b3ca4929a33d02c2111805b333191332 (by decide +kernel)))))))) (s 115 (s 128 (s 129 (s 94 (k1 6 8 18 0xe36e975b5934434ed95064320be01d043969f488229534b07438cbcd5a225fff48488b326ae5c267ac95110b04a4c32d3d7311e3806ac497ad73123acc3d6891eb4d5420d4320862f332454c4c06a32a3dd2f45a58fc28cc8d4a4f5ee5e06b868b5e8a72f1a864c0642321a676a78d21043826e9c0c5024979a5c356b24ee8b28233c545e782210ed6b0cab (by decide +kernel)) (s 142 (k1 6 9 25 0x42d1693668a098650ff16c7a54dd78261d507ace473b27bb5ea48b7a8ca421eea4fcab2cb8d3acd273505b6cb8d5737204f062e868dab01a843c5aa650521b146910c196628e44fa689454ca43f48999c36195b1450552a1d5b288c8c74dd3b85024721e6f5aadb28bc0edf0249a10b670c76d128e09aac8925b329418321e10c1ad304f042d244c0f0c9c77fd6a11251315314ff8f47aeea72744ae014dcfe7b238f4a1eaa72ca44d1522ce93c0bf3513229c1381e2620929822a6aac473b26ab54a4d4d93f5a1c1096ba91473824d2d70d0b86d021b57ab1cb02cb2425a8195649861274ba12a51b49096ae94993607d5e8197637d954ece6fab744ceeb115d0eb2da6cd3a14316b4b038aa1e3a8f622a1c10ab3a00c36ca8d35335be71a92d25ace5d19e74019e48b46f81a8047b53a186d0db02598286846325e67b7561308b773592dc8b3947a2aa41212d156c3 (by decide +kernel)) (s 158 (k1 6 9 20 0x640935604f8b6e879c16948c0c609d3d4824c000ef1582501208cd56ba4bdf43cf34c342d5d3e380491e182284e23875ad076d3934c176a564f4a318514d9638ccca4aa48a2862463c58f0c2e113b90471c332d56ccd462d50422ab2d34ec777246eb26969b3ae6b99c66890b02d6f7ca9a09f99497085c36bdd44a09092b55c0a4960d31faa9564e05425445189f3d67b6b8e16842370249254801dd697734c9d4a9ab92b6486586510e6de0d68f1a550cb3a39df1d13df748b64fe10a86c322d1267a0548dc69a7d7d65a661d5ca9390442c8846c11c1ed71ace48ab2b354aca725a3bf83890c7c71850dcbd78a9072e32ac890b4b81da9578a3c49ca4b81062dae52412e669685aa9cc1a7dd179032b0684166608c684a394a5643 (by decide +kernel)) (s 166 (k1 6 9 21 0xc37031f754343d12fb0a37308690910b800c49b847c2cd71ee44bcff049ecba58e161d2b75d37078d35a8e8dc4af724cc8bb1967d6594ccb24fb699412170ab0199f6197da51daae88b8a32d8db2dc4acd38157683ccaa38630cda6b3ca049ec3044e475989a2379c001108ae9ece3914a55adefab1cc9a032664489a855912769b466c356b8095a45a22281166e1538e12421d4dce10aa511cc79c962a5c221577005d2e68052593237b26841a990c0abcb5e02c824a1bd09c487b62d24de38380abceb8525d00de968ab4b22e6b248b258d4a4c0bc126ae842b2482127029a4b494705aa677434a8e03c31e65e8332049b7141576a8a61b68ee474b0a471244c12501514bae9478dc5a01d6693251c82696442ae06aaf545545dee9247b5c1b3450961502b16bd71cef324f447c851140a22649dc0f5b4945470b569bf4dd58d102cd092ab3b5c85a9ae51dd3d2a088dc2a593376a591cbdc4ce488b01e66cf113b8890655226a21775de1d8922d366f72101db9a5a330a4a2640ceb (by decide +kernel)) (k1 6 9 23 0x116d3084504e095121e802296080b12b861932357ad20aa0e2e968b9b0e52ab0f49504004cc80e5eac6e5615e1872bd15410078266db5a9c127c5d0560ad7862d55b8e474baf02c7a6025dd7581d49ee858743201e97b4f935ba29a3b88ce4c96c00050ed3134d1ac24ee460e96369df626639714475e2c349e801d130d683d052908686e353d0eafb695f0c8b64cd772d5b7d85bfb38695cac97a0a004c3a3569c72ee6d711ca4c8f55b898091251d48b54cf144c2946a46c11c5d5d601de75e8c5e97b4dd5a95b899aa218516d3e191735e8d2a904c01b475639a88f510b6258fb6e934167f34ebd92535044ad45f6e07ab249169b0f1cba16307a33e50ad337a20d61948e5d391000aa042a0b188b82424725a6e30008cde90b1c027716b7855e96cbe97a74ce1a2906d252152e8004da0dc5a1001e90262db3241a24d272ae307a5a27085168bbcdbc019702662305c39130e86229ea74ee460497bbd64d4aea3d1b9b0d1a25e1e9858d0a62c0b5a2d70b575e007a59ad1fc35d4ac0a4653095e8ddf36926d2562d66a3c61c8f56c112b72e1fe7c389049c00229bcfd853d5aca26192b9a0d8a400c280f30214d315b858e24fd1be0bf106cac041a92b62cd38078c543682b1191649704aacb1b5a7930abbad00ac946ef415b5ec22e493823e64aef7a6735db3 (by decide +kernel)))))) (s 109 (k1 6 9 21 0x55751095a5e509a1e71abd57087c65ab4b8704de955794493cc84563bc35292a86b15d1a75a1afba58d2b076b669c4ec0ef94eda0708ff3a90974b4e3924aa906d8e4bf10a6fc42e67aa21c9c845c47580dd4aff201be38eacd221e5436bc6895a9abf91d0830f5c0d6acafee47f918f1c4bc504be78712aa854caa07598d9cd114efa587acc82304c51c0532a827f97a6e6870096e287ad1241c7114c26b5242f70a0f209e9c10b4c1c3195625d8096a2d159a5550ebc9a74646c95347f2f75b02b5622a30e89592d3a14e4cc11f3e9bd58c4783255c973c7d04608373f526812232c61cd55625645f6705d6d11cb3f1730481c2ac112cae66b14692b76a0e1d6032668ae43e491d1154787267209a3d44238f5a240c92412019476998e56b99378b5e2c0d4285583a490b08b9a4582ea465c180759ad335b88531a835bb3d2c76e0723d780089d069e807876e1443f5aa350837098e5e069e9146b487b50019249802e3471c6459a6a87452254d62374b0d9163309454dc5a0ce93d058a0c3d601a81221b847a8724d78f86d9817b45bb83a18b08cc2916b83ada0e7dc8297188979c34b73ac23e495ba6b2e357ab35c08f2e1d56e03ba986aee7d3d695d96eb3524b4d2ea351c6a548ebe18d5c321e95653826b50135492d2df243c1ad46481f3494606a61a27720b246b0cf10ed230359d2d3d7e5913 (by decide +kernel)) (k1 6 9 20 0xa9a6574ec3ab5723a266c37688f3251f43aa387207ab472a5d56e8a11f94fa3a1219257b37989c91a746bc8f01e072767b941af3adb2e432c76c71b83c3a0381382ab51ef436ca501673064cfe6bb20ec356846304047cf2fa8a606191765737e968c9c508a356e4adc44d16fd1d1b29cfa1a13f92d1d3566b82c85bfd7b3d77bf96c39214f1091d12b8ce670387a093c868088b7da40cb84911d6544cf5638f445a2732b26a023a75b852244ac89d8debf5e1b80ca8e3cd9694cb810c1aa2c2a0d452cb22d38e4acb0a06474b23e1081e4f5c8d5144ac89bd1ef31caa80dbd44cde8cbac023a5e1376ac490731b7d9c9c2f37e5084848a1c8958a728cb5c28326cbb77a2832b1ff35e2513321b66859ed4f0b47a09314e7850e332d5bf0ebcc81365aad800c838a2c663c6a9969e6b5c70ceb266ea744a9ac3224d275ae1911090884cc12e307d2b382c6244e4d623723d62904b97570c402431494eb4cf5c04193c699327ab280f429ca3a56a121d651d82d2b4fdf755904bcfc3291d78538c8230e465af3119e1033ac99b64aa3877b0de3c91de22c7ac9ad95c9f9704cd69947752a1d3726345b08496641c0a3da045535f96e2ab (by decide +kernel)))) (s 132 (s 140 (k1 6 9 28 0x3da0b943c95d201c5644149104650f20bbd6d18df32ae1eb788c8e18c3934e4da876e12c48db5fd8df3b911456a403c165d524ac0d4f21db431e5afc965807c0a3ca0457632aeb1daf582e878d5ca896cbcc70e4ba9e79285e0d06ac4b7ca83871c84223482aa75fe24827ff283917e9a38c20704653654879953569376a6b253251b00ca4b4bca251a35624c4bb08848e34f80a514ca1e60382633548337593c22e1032e6576dca81b47264af4544a54e352097ab35ab34f48ccab14b8ece2a283ccc78598d49ae0796f91827d0ee450428ca32823adee36d2aa1fc96794031a0712689fe32829ab52c2cc6667965c6f2a33ca3818d5f3e918a1834069c1c904e89e5d5799cc85006f4e279e544849730fd0f5e1abc583f8c3ed7e80763f23c5021c8a8035704c88691a2a505244d7054528a2e1e48b2bc3f0654443198d8a1e7caa8e4cb96088d5c586d2252696069ae43cd18484d5715c4d5bd512e6b8c0a4bacd47c52a2610cb89c803fa9ad8b (by decide +kernel)) (s 92 (k1 6 7 20 0x3e6a8151719cb970d74e3cabf01f24b48886bc5bd1c6c5a51138dabdc6a97a524458bb41a7d4348d19e2a6011e171929ee01a08f49ceb48ac3eeb0738c7b97b0f421aa4a1c822c49fe30baa5cfd40b4f8ea20c8c0174e54404a5af1d94425b4429ce4231211069c130cc51511cb93c0e6d61c086bd468a9eb349ed62c78fcea836d920305a5d61663 (by decide +kernel)) (k1 6 9 23 0x81bb4044f9eb03881e41b7b2a42089e99536a09aad4af27cdc64a52d5688dab2c98cd6c3d1a4ab1e717aa54222b25941c815205355f90805e940f196ab5dac7b9382694eb5b8eb6d8a4bce28f6d935864ea824ac1143ccc6457b558f7c822300a7232d13f0c8c3eaea2a8e23b20953f372413d57ac89e5c24d44eec12d1848a3f364c722814a083b04f22fb2ed7bcabcb726c5f6d325f65219ee80a29a1593495aad2258fe7708bf19f33c9e51ba92283c8a31cabde1b7a897f698c887078a8e19cb9a1c985529802aacb361845194127314fde06970a6c72151ed00fc1212762a9e8870a5c822f3459e14e2e2b22a298301a6792d10a159a0b957c5393571471d4f504853223e0ec0f37a317a97a5a62e0f2d9140029096bf2961d904c4845eedf6085035e4cb729b51c2beb8208609ea5cdbfd14d4d01aea20acf68a9ece1f2896d4d79337d8c5b45c5e0012724134504907a01d51b446a1cb87e58ac0079096e354802f3ddbbc81c04bc94ac3d0aa09b567b6d8e34f5291e457f326b551054120d11e65c106d87180288f12a532da9a95d76b879a17238e3852e6d8e6f148b49aba322a897a5eac722934b4c43e08cca8f6c5149e9c3938f80f6993723db80a7153d38ce0809ab471c147a5a0d32191d283810d4431e663c2e4b (by decide +kernel)))) (s 130 (k1 6 9 25 0x393f5c42cda613c8c82b52c029ead5e986d27bf300828067cc1b2ea001582d8b586699be58803b0eb4503dd824b492ca62f5f05a5225f21c329504864ec119de8915f29171f082f34c1687344820227248a0a8432e12b7eca05f8c724392859195bd684ed50b8959229c415806497e4a010a95799485423cba9a85f828f9c2884a50b5e2ad0078b1c34547dd3815c166f865a0389198548c870bd5e4552b448f42a827c028b925f26419e548977324846293c41153031e574c62c89ba728a9164a57c090bba5fc54cf2a09853246b479f010b3da92b15f030549ccb98224b651cf128d18d5330cb0319cc104cad8b8cb26698b5a00d334482fe785657aad5132a698b0075c568c1299233975247b529794c2e3062e6bf2d493d943895b435f90e0912a09d33fc9d715acd84902a3ee44e296697228d925e264a2b2b3a31c0c32557451fb7a846b830a0b9dd00989c2752e9636d36d04639122acc78f1243b2c93c0c8cf7507ea072c8423417945b5e57422dfb48824123210d76bd09794244ad36d4e4623743810a138bc2e725d2ded5e5d29282712a3284226a272444aae754f2eb42338e214093b0c9c8d308cc024b4cb99ed1a12c1195a64491a2b42527a540e99aa400ae0825372a005ccd7596a2086459a92361892ee63e5620055ac81e578f517841a09423e2484b9c477828267b4ab7a47064a25ad1266a46b0400f56f1c83009a819e72b3af0b (by decide +kernel)) (s 129 (k1 6 9 25 0xc4dd64200641a086a4aaa900b9d2804df74c58950d3a82081118ff8b5a93e4056e1ecc0390126b035aa2fca48251696a41cf3c02db05e34070010cab4245224a0a8260004789817588d70200484a922ed96232c758ba8a001581b0bff29223b9b425914a5c84af1966efea1180005484a625ac69a2912e9678494a784b34da129e296f30e1535f2204b2b758e6063b2f5387522d109ebc69fa001a8d7d155953054917890c2e8a463caea6cf3bbcd1cac9eb4f4ac25d14bf2f484e504ff257af1596deca46d95ae56c023eab790cceea575cd0e486896c1686909eadbe9f74cab1a44dcca0e799ba40ca0e5974a84a598f46a729324da10f44a7430cad7934b42392c7304251447a1596924291f552c118ed35e6411134fca9282662c112ed4ae581521b25c46e54924a0a8a4b2288974baf796586dc05484452c7dba7fd3c0d2580209857aa13e46980bac39fe6c7456d450c4b3f2fc0a4a1a724a59d66b67ba15299269c6a45a3114dfafa4844464b269ab422c887d54345a25d484db46b4b6294950d3abc3141369a20eb6869e168ab40710a86d5be729496834420312d094892d95f2a78726acb462344b250e11627c24a06790a0864d2103ceabf5825e55974b2cf695342971495d33 (by decide +kernel)) (k1 6 7 18 0x10bfc811465a640c21708beab77f18bb35ba0413124269b75697209e88ca911316d7cd6b347884220b803a8ac2913ac425a08060875f454902484f48c68d710a9a669595073d375b4a60d70da080d4895e966469af4ad5b09567bf3cf214b682401a118b9aeab32 (by decide +kernel)))))) (s 130 (k1 6 9 23 0x79b201b08363f90e608b8870547560089048a29b6b80491977b4d9541ada9293dd3e269378b9f3a898378e5f84c5cbb03960f9a0d8ee126c80508db7ebf520cc8f9a8d078b3221173699d87c32f8980d5214b250d11e8fc64b78f7015d095349bf1142730846649ce71083db0b820c0f05e4d4a21eec12d14f69903515dd801b689e41f32678321b6d2e5511e04d2e66bcea4207c70fc8a7e4b903cd41093c8c8236a22470e40823260d733464800e0fcb820e037cbade1039882601cd53d5ccb580d64aa00c870d186781183019cf0c61540f856182fd1913980e10e72c6999f24c3f038657ba8900484ff1a8c9b3e390e25a43bc6bc51ca436880864e3992585341f96b582fd2449287664dda70b4ccb155e086f5792215445b47932a94497100814d868ccf1e68f826a9923228e200ccb5212632bc9e51ec148b583f06315ec50c898845ae48f7629d9771e17a4c9484c3673915d24f4e67913c49a361138926b8f0896c93c1aaa920988f2b61a843280ec120de8a5064e2290dba8d5155e36b88a4eacb26dd79c50059b585c51728a93e8b4eac8130d904c1989c3f4f1cb9c20bbc90088c424aacd11c972a216b8b0bf2b5035190d11a752231f9350136e112688ed71971604421330182430a029d484c729a1aaaea41d33 (by decide +kernel)) (s 128 (k1 6 9 23 0x84c92989c828109b668e2e28394a04b25e1924983407a056dcd8a3d059fd412170891924983c1b81468344958879255028ccf2e53a78f6326b249146659f4c69a1cf84a92da2cc9acce3510f6466553cb5adb25b569585c9a7665497bb46f12efa14e324d65fa7003482888999e0d52206a60267eba08fa2521edc04335e0642a2b30b6905720969a8d32350e0fcb11d8d929dfc96a08f9396afe38284c810075799cee1482c0b591649b034cdc0973db13424c1a2d8e1a9a23c06238c91289a2601d6a999135da2c0e02e1688aea1a42d56fd69e341ca9ba7cad80540a7f44f86acbe220d27d84b4265811e0e6973c48184b40cd6ccf66ab22985816813c10b5967e21126829aed23e6b884c1180db9d66328132442e59604e335901048350b5648563a1a010bb345f05a439124759a2a21f256a376ada6d32ca8974b26578faf6a4370398264f6a0704f33d0534871044f2eab (by decide +kernel)) (s 134 (k1 6 9 21 0xc9165375269c26a0d29c579af3664386b54f9847014d06099291268871eadc2e090b74f8fa3b043521269469d18a4cacb695218645e284208d2522090e156853bced49cf9f48328419773d424d60309a874e38f2c13140732352c945e504035ab067c15a00d6d375645b8d23e68499587cc80f89548fd656ef188ff30c5201ce93504e2b4d444c82a6644e1614c82914998aeafce35b37b531b449ac8d410843595839cd5271e84360947302bf56842a68d732c5a4d2d25ff0a711173cec99764f3f562deafa79d382301bcd724e4d750742ce9e7c1105d4a038e44cc26e64298d0ae08e3577b6322cc5cd573b8ab9b9616029264d2e2864285301d5c8db6f50684411f136813f815c6b0b39444fbe9d270b88039757e341b0d36cd2f0c6110aa985cd320a4579ca9d44c80441bdd2e79a5e216ccf95411e65e346c9e28e3f22ae70574738d3409c585f4d445d56ed421f0088c32fc7d4a401b4d2e6d188135737e9738899dd49598198516a99ce4708f17ec238cd8992fffd1a8e9d451a927235912e748f4bc1b73 (by decide +kernel)) (s 132 (k1 6 8 27 0x555834a6005e1f243b25688a1a828bcf21a0092d66ce7879c3da3434c06c308b38a49201a001a84224183f2119ede2a60720808ab446506a0869c732a3227ca01acd1211650009c3983f22278371283800c696a25352069c08181ecbc3e651d9621c880c1ab2210c38e5b23869e444268b238018f6beeaf0698892db689f443200e0a178229982a92f3650e8f5c4f23f9ec6ac221039a7d2ce2800ec310595f95563b5f8ac221890801204f96a32181c30830528139821c90e59322fc3f88888847e4872018e67835c0d2d449704b370b4e1cf0899e03cafc986d9e044038d373 (by decide +kernel)) (k1 6 9 21 0x62db9c6441646b5cf8114642c0e78b7089f0d10e32789272139a5e44b24b21520b29a8239343eeb912d07cc2723d320a9f545e4ccc6691e182b56bd5ba3296868235a090234f2e4bb18280d13c8a63d34bf5a2ca19a24b4ca3e72139a4d58cd4dba4f4ea825ad3803568e7805a9035d799598667aa4500c6cd2f2e3eacb04503c8848b2c48f492c89dad13d81edcc127d0387dd3834323379255056e26088481a765e0d26e7392dbe5b4e46584418d266a8cc22df482f279a835adb9893ee3795169c54a45838a9fe7d38b01c113e0660d7e485e6151116f2b62d107e3b5c2d3f80195b0c16e8a2324f16999b3b54852232299801b24078cb00661412415108da69165a7718fb41271a0a3515cda2a261369b5cc5ad1259041a6d16f718c6d3510d5220820a56649e32122cbeda8084960a1c4e489ac69824cf052c8b42436110a84901900ee64d2a22d04533d5b4420a694691ccd19882cac933c5a414d091043aa64a495cfe0d3f2eab (by decide +kernel)))))))))) (s 98 (s 115 (s 129 (k1 6 9 27 0x1a44344e4019b4a05e0f21d6ab41698069e41e7c919b14aab8decf2270494b610378036d9d295351dfbcb8c23dcdc60a1e4051af3cc81108cf5089a43404edc0841e815bc42d29f29404542e21f3441dbc0dad8272d9ecd4dd69ec04bf555c03ceb824c1384046aba42a2168ae30a13b72bea6df152e9c4b0e9a5880a76ec02681352d46a4cf6892dbd71850214789c7bd65480435a0e980967b4b834c592d3a714148a6923a14892f2d9ef16ba2ef0a3406282696c1d4c20d363ae20c079d704a096dc4645be54827224b0aa01064d8815791348404b04868c68081289c197d239a65cab820d0885420a3c5c1d056820059e628041a21a404b461a9723a9b0502735c3a62b6fb430d42722f7262c90c822d00869a2aab81474c40ed18f641219a18ab845c903a763f48620804c009a979586d20de43a0d30ca15a15cea603dfc85491ba4a877bd048e196d0d28f6c67ab1e7e442cf2c013a7900a8868791a0f20a18ecf294bd60528c870f954e4474c42a749434f32a7ea1a1d0106601509184e478a3f25bec870ee6dd57348a89c16eacb6f54ec0a961d0680b00d12b1408aa09e962dab8a1240996c1078a381b2d0a1e0130e4739e015398264b74e94c5967491bc89db6462b64920980f914d17a6c20795873 (by decide +kernel)) (k1 6 9 19 0x36f1dc864403834026f049f879d2ce27008c0d8254a94e94d8e0eb3834c76b914895bf2f9d8d94951d0d2a82980f0870c4bc9bad4a021b354a894ec1d40daa0221e7434e09b2ce78ea4023f1290694e3667286d5b2d43c486bc4b938e340241362d1780839a4042514e19a9540e9d9a1e794576f7dad73d0a759652f58a30239209f663340090f6103720cd322d04b45f9df30ad50a3a04d9af63916968fc466950718d066c3d28481a29391d0d4647f25065d9b932f1aa085dad113451c1344a9790b5049a2ada69714050ed4a9228d347a05328d08c8b90f9727c362c89a2853081cb3429c9c3db344a92024e10022d3051a537da3b7995486053e439a8e680834c2690620f921ac51a2ce4a9c20ea3861d050739a020e458d4838102a6832d42e2d00934c3726199a0a11e8f16bf12864104011ad56c314170969883c2b92c051979248935f169a9735a312f49ca4d8244b43bc92928f86919508a805f2666c96d55170cb82d28d0a8729218b8ea72e186db0400a05f653a1550731a620f3479272f041c1a7529116e4383442c4b19009b32a2d465c9bad9a4842e1b4d3a420e65594f5e887e72d8b41c90e46572e03451c13c5e0e520bf071c86c71b16ebb (by decide +kernel))) (s 121 (s 130 (k1 6 8 21 0xe5b24ed120f3a828eaf8e2c8c0c70dd76bac9d0c729977c1248f04a40b2b24b8e17c0226d52d46d6d22e0058f2a90b45be393812e96ab22a56873024e6f3afb5e8ac31428985b336733225a4e103e296a30665b569c4422f75b5bbc9208d126418a73a569a33a8ad721c529aed982ddacab6f677074c40222a9e7515a8f16ab62d929b4b80452dd9556ba4be605206094d7b46129f25f37ccac5b3cec22da3e58c382475dfd12d109cd01c32715a6caecdded1745404c3482a24ca53fd0169180b3a5a5410ce85d390128d230ca027234e9f59b61ba163cc19738af94891b245e5cd89f13 (by decide +kernel)) (s 134 (k1 6 9 22 0x7aaf380012ca6bf5214b6e04ba057d111d05fb340200d47a92bf2b429114d70fa0a1d21c3df9f4147003659a23e0c2899a3c0402db30769a4f342a8e5135408a8196cb1b4340e6154b74a214d0a5d039a902c1090d32839b567fba020a290130a8ac58a370031780970e825854d755b1012e201a70d054022f9139209569713485e045fa0e033021e34c00935765d10404fb2ea042c69c03917c8aad3355349415154455d39001b104f8068634e9236a681c51b340e413517288e5b4232025933cdaa7c1624b907803542e01c1024da697240938b75de2fd716d224a884340e65c8ac15480998d16455d088985c3a313700b5d7550bf7509f216de1c09a63ebe56a10b148c81c41807185a8c79da6c8c43a0513723c0908f008b491e55a6c48fada131169020d432905d08f4e5b256e1133681ce0bbe28cb6c12304044e0739a12d861b44e3432224294554b230c08160c4c9bb546390c06a548201cabc14bf10a23802017c9618664f65b0a2b13056326625e93 (by decide +kernel)) (s 142 (k1 6 9 22 0x9510c136df1468b4859eadc00e8a534926ded4fce5e1933f9ab4fcbe4d2287426e8b4480189e0423ac06856573b668c6a91326879ad76d525aa164d2e39b4c041e684acc69d56a8f7d5d27b534a5d2f45d49cca2a42fa1e609aeaa56f824626865c0d2cfd2150127b459da024084345ae53836a8ad2b45ab809e880a56a7240b1d914129a1d6ead45522888b830dd408871fb8e28a4296c3548127c5f869159170626569344ea396dc98a45b6462e8d8e947c5115a1113523d790e22d648275e804ab20931a2021c31e7859ac5f45c10b2a06c52158da5ae8894ebd8a0b2461351d70809ac7385a118e3b3a2c8d4422fa21d1334a427e0f3a9b149a420a1e250b36aab62ca7ba700e2c8648df80132d32e01460094bc588041431a2b8aa04a0c193d04bd2689caa0044e28e0c315e02a8495a464a382330a29fa224eab64d113068e1098b6b35721af3461a6053d4145af094939a4e0486401f96cd4ec55cd57e29197d3812d08eb0cf5f4a432627076b10cf271d74d0516be1810806931c6025584930baf8bea8c2240954602854dc28c79833 (by decide +kernel)) (s 150 (k1 6 9 27 0x6dbaf990e982d1024e100a0428982d3d386daa62f972841806d4d048f42144d4bf3b04dc93a30b81d65cc0d90a3ac23aff5a740552311924d9a24b94624c81c842500b48e6b8125040c5a445b000e101cc30025a21da47bed11781b1cb498d339ba1f9a5d82d72c1511e8fc6a75d7c7184e43426e0c07401ceb3074c1468ebbeb5cf00591c006fc1a316ebd70cb5c00122b3888b4930b7da0cc79927b97ba896f9872baedf815916a33e40d53906154eb5b8d9153584c2d25460426aeb63cd127c557457881534843a8f2880c46ed515cd553161404c526581287342905900915bae4408628869aa3cc0b1d202e1e16a3669906db27229a72b201292618aab5553d72a87983342cc6a15f30497760b268369530653664c6db24638f09bed10bd274e472362bc2dd2e028fcd25a132a98b35bd4fc02090cbd9028e443469f5cd81472518a5410dc7ae972342878d5f4e4c30b698a2f30f4e59a1333e0a580139260cc4b (by decide +kernel)) (k1 6 8 17 0x4986310069c868d28752176c69bf42c20259d16419f441db89e04d2ef204427e6d34430298935ed8edee313047c3f3040c325b3ead201082b862b2c26735536193594edd88a382d6c97282a2600a43544a43e080011ab2a5a528c385193079c37d8c1ab80a1a9d662d99ad009470946386b54b4c94637ce19334735a4d92c346f922d32741f4949a75e95186072cadf8c4b1da588150b102899ed70e9c069091c6569335d39505383113775c6ac24f736df133c2e6b00f3dc98da0ac0d63a0a06f00a5bed3ad4d649d3c130be60e0c4e5354b20509f7d0f0e84c00ebb91a9161710a6b0656167588c8b (by decide +kernel)))))) (s 119 (k1 6 9 23 0x2869b38b9844c546f37c948fae24b329558b2c691490b30bb4d5e448262a4cf6553678305a226408694e7221a5475d901a1568aa1a12cc78a3789430a808c22fdacdaa7c5f34878d098036484baad680f5b40840e917a1f04df98e4c250e7e8982c300d5f1cde30460121985d0ccb1c2aa257646fd27e2d12949609f2166c04a53f26ac8045a43069a0d5ad809312f98e506852c6ebbdcad0699446fa24a814e611793218a7bcd02fb5bae14d924840c9a5b4fc5266483927148c321aa2d864d22023cdba45c8660a85aec603badd7a044a64cd00d8943768d9c068049039b2237d3cc99caa281117d1024ce094b1aeb6a0d02154d58be7570a35a3c4dad24e50ca9a4ae0039c95e85d7d8be0d6708f0256d3a11f444a02102600c466a3425913a1afca26f2c064b91cda9ad48d9396bd5843f8a79629f6c2a652bd942272331bc5e449013aae548b93388b3278611130680455b144c1a02813466a452c15a8d90c222215e8e5932845a09276c813355a7ac41a6caa7e5011f0126b5b178950b0ca41646b0255016112d6e8f85f3310424ed101212de20e4b9f5632acd4caea8be94854404b75da35b64b460d4aa0d118d11780fc01d53298425a8225719521f346b902688e0d6d110f935b16e4c56a92944d04d1a00dd1b278b8d6a349f9e93 (by decide +kernel)) (s 139 (l0 0 (by decide +kernel)) (s 117 (s 109 (k1 6 9 22 0x16b48869a4337f3390134527d62c8a8671232eca200e28270344e644f06e1f448a0a41550af8275227a829c3c70a084995079bcd28c9c9a5108ba74ecea9ac5ad470b15c3e9494368695571048d39917aa35629d6f212a6720814724e108a53d335412511c8a915c4d470f539050a85c3a5292c7984d4e4853f59545ad0be4e11d1aa023eb0c85ce0bce24128ddbc309889ede164121f0585cb3d11368b11844cab42a9b95ae4285ce4913f6437a27d4b0068b5038d128594a1c849643ac8b11f2609409e18836d814b2451543208802a326352960c12372645117e260c19a14e228e9508f0434267145b4a8a348b2908a486b768145fb2983338a5eb288202843a90434518f312d06fd2b059b423418a4c7ab08d8e044370a146a23b10a4a0a020de8b58cd1206210b138d475bcde64d0980c80b7bcde1f50d21104df8a481416711d9948ada12c1de11491c9a8143a2a2d452163cc39ba89ca861c0344b78b3a88a2801c030df2b3a8124b669979b71a291487ed03100f14b71455356844e488d48f6e56b5ba488f3505163c728efc392cf69d2488b026cea40e565af20322ca5b2c065a74adc0088a58932dacb609f500fc80d66216b3522e1474e351b93 (by decide +kernel)) (k1 6 9 22 0x33580819a441e6173b40872a1c88f049c61f1341af442c0e019a3c5de84fda2b215ece2d0b967fa0a7286ef4be22e0d1429d4d43a5a38c19b93001b4296b83d176c31cbeab3649204db1c2c29dec53c0921d132cf0730b1e743a48120709c2e2a9728780d42bf3ccb2205143a21e1b156ef1edb1d1093e26e4cab2daa11f649652129783dfbf6aaf56197b039e2c142996070841ce860a4c2dbac0390123b3a9546c710108448c160380242aa901ce73c9c1e57e619d6d962f0c809c5842dc985225480425f13a1a8a9c1252eab5c00a723a15a6cae27633c85490904d4e6b0d8a4e210e322c8164261b002d5ad22106c5a50c79c8df2050c80e10969d77395e08a80567a289c56614a4cf20139c4ea84839e16ab6d338edb94919892e2f243ad2fa5a75125056f4585c41efa4b4534dba730e6fb4290803911634eeb (by decide +kernel))) (k1 6 8 16 0x3d387b51deb52792568ec1211b567a572a51ae18b40a2322734b931b6cda96b3257fe2be352128119d645ae4f9fc5a752213ad497351404c16931ebbb2688159b4c37d9d9e66a15d24bb3b563c2a9bb4d59d61ccd5f8ec2e117171301b19920d0458266f0ebeb5a31bc5e4a48b4743402623468cf61f4494ef2c5d208e834caface85448e828d583046e532b6b0e755ce7280e08d70c125c03f134651d1a0e710820c14e1d217f9d1450422e2e2ff91208dd37dca86c74850d9c5f0d6947537d8834e4faeae9441c1a64d8daef955b93 (by decide +kernel))))))) (s 130 (s 117 (s 128 (k1 6 9 22 0x23241c63f154bc1253555075898a0a2f2c4961444d43cd560cf12995a3876e85241b48757339ac43caa09e8d802d8a5925c290aa0f240c8e073519aa37355ad6ea56cc2a4a18e310012782bc0b4c38c28399cd4085d0cf20b505d472c7d46c0ad20041a6c71d5679702590ed6082b001153e1054d52d4ba53158591fd24889b42c7aca9141c6cb9327a9e464b9573a0541210d0855060cd86f36485bc514af904144b5e9a7404901e40a50e06f379639af16819e4d12b61061a4164ed8657329cb63d19b3c12d20c40ab5a4a6bb64940b1294414c5f0f86e06722a1120be8e887ea94e0d5428874cd1407ad89746cd5455ead869a0c35e10d0ab154e0d9f8f769f2487b429b08854c35221a6dfa2a2a2a95052ca48c05296b0d9ad79b429694179810b91ba6668114a06d20f970113ebb25560caafd1b13978ff68ad1690281cfa843f4fd0b03baf3d3d4d49468af450c48b97d5d45afd2c503021715f2a648a01f083670d8bc53c32830aa418a8530aa2182ed62678a74071b13c9f50c15b11415cc61494aa5ac19f675347d55acb70a253227290f06341a86dbd442d21071c11e4dbd525208fbc523d4d49334102b70a0e655a25e96f828144b5cab8147a10cc626721c7a28e0a4a0051cdaac2945d5d0c4d5f4415e3d1f0fcb (by decide +kernel)) (s 86 (k1 6 9 24 0x62a10cac97cd3d5308a774db21914e0ac2aa01369c681c92879da44f02a14efa40863903279b5847cc99b27686c26615734e81c5570a91c4900410b0d281122c9605346736f85c72ca7a14da71a0d0a2014c434ae36c169d48eaa4f4e30c8114906e4995201018e494c99d96d92ee641474040e12d43b8f2ec6d965a3a6a1b0bb81039c2a995f67bc05a0e4521d68e4140a47e8e48744cc822487d34ea4be7061b25921c8a43dbef2ef80a5c4220819d05556c9e08424a4a374fc24be88bc5e115f41c92521d0cb99aa45dd083824522f38512eb82d9290cb41b2636dd370843ad2b052a465ca071c3a02064d924cae4ce36f00ad29e0d3ee9421c1083985dd71b78410b2120c0a1d693d394edac17c002b7580e9c66a6a7454dd7d9549efc148e3ba050e2d1d292070d1b8d72e574f74e494c99b24cf03a5304ed02194570d1a9186c4e80aa90cf1645368448a11b6fa08885980fb9cd20c844533549280cd3840b9c97c9f181030eb394c1a3eac9e973a898b7544da705342ae90819e59733a4ae962a4adf7020fb5498720a445a502d923d4f07ba33904160c4929e27b89415d0fa16814b541c457964ce12e12858645ca09c29d80fb9d5968a7a628b301724b81c38c911ff47c3d5003342a5604ce1e079b5e1663 (by decide +kernel)) (s 78 (k1 6 9 22 0x6ba0c06766853cf8063aa90578b0b26790eb2412d0aa89895c8e68c78039506b915028a747038444175f9189057cdf3940e5928a4184ac2cf982dbaada15a5403ca5693a2f23ed718035e63830809bdd212948499c3453c00c3f4dde95983e709924fa431258f281b32c96740e61e9242a73864c051e955e4f2d66853d12b482491e5a3c97ccf9872b69f71e3d0c8848e0b2c8382492ccb0ce06a22909e628310fbb2b8a080484ce0b99a4dd08c42c7174a2921103927e618a49169239366e9e43291b2a12eba493128c67cf0b21d2478a40619f0554a03b70818e0368056292859358e424b1544cbae0906941569b58123361563b708aa18c4a094c321c627a32db2ed889921b28a4bea31ad7f370f0a253c9c34af1b00f8a51ca79a12b0bb25d66189055b52a012d00a69c497598651241e465a212bac984a6306616bcce6855de4c3164c4062d6e0eb (by decide +kernel)) (s 94 (k1 6 8 19 0x1ee9b01969b4b50af66cf19f7427cb52b6b52a82881b3223d16b15467d1b2a8d5c96902ab6eb5c9729aa4132da1a0186c21c3d436eb5e6d82c1b2d52b24225aa3d8f4907dd6b8aaa3a56f9e604541a842465e4a945d691c9614d46e891334d8e0cf819cc2e4e165208d8142fc491edf45a23351a94cd4ad96c89cb7cb486651865372983d07cfc663dcc1192f7864f3c8e0d8c057c8679c1b0c224a330c87cc15523a30207cea929aa0710f8504ca679c4f087259303215ccf792861052f72e75385aeeb05b14f40a69c8e84b567b13 (by decide +kernel)) (k1 6 9 22 0x1124554a0ecfa490c924a482268778a161708a882d9286440db448387ce11211ba49e765f8c73690607088b905441631ea96bd16b24924e9d383309298889c9028b4d0cc492f33ad4a32db6180e34624c067b58649239511660a4a87d494c2badd2c7a53081941f6b512b08281bb8d04031aa418c4c4d6b42e76a12f927852e76d773f86c320ee44a5ca55a105122bd8a7e148554e510d8c14b0a092bc0735a5d7cab5c387dfc3130ced32dd30f0a586d367d7657a4a3607360bc92d1863e529a3c96700aa1504b760442a7a7b2e8235e895a973c05b845484ada81875b70906d2561ce40964b5ea08386421a5480c8b8634a8098504fba25bb4579038d2b62326b6e905825ad202a01290085caf38eab25af9cae0c2252854beb9da14c54014a2d2b41b3c2ae171f904be66b169b3449462669403c70ca951449979ac920dec88c64ce73e43e2d14894222a827177930d8f46b738a44206491c1b0c74384a9a04800a83bbf5c93a94be2d3f08279cc12f595b4484542eb61d9643 (by decide +kernel)))))) (s 119 (s 129 (k1 6 9 22 0x1d5049231d5d20cc6bc90c7e4f139e5b08469ca862c8cc2308607c28d3d3056330ef8a0b0f864627298077c10d10adb8b235aeeb09ac1736bb01b2eaeb1814e83054225900914babad55e5964c9233e7e38da6412fd259ca39755f3445108cc28d7491dd18a5d08c625f198a462f374c4060d19eb5c63c943ab3e7793104e4cdef80cea2cf9f010647d2af43122d6ab78f2218ada82e88c30a5c0f1a13a46904109285f0b28416170c42a150c0f664109092f82b44964d1a2242af136330a905e4e40c30835e73c99ac069cab8b4302b7eb8ce16c1dba8e4a204f0cf7a3c675f0c97071010831d03141911322e54f62288e6d3c6c399ba008ec6279eaa491764710f0b8b4a8a5f8c0b4da55758910c72bdc48c27859664941d4918445c6218327cce4e06866ece9b2c1da246025a2f8825862eb6a500f9f0c46d0fe4942c0ed348db4fd03e73b6a9997ca17467fd12cb6e448123a5a45b27821d18a5a17c4d86b0d1ac5ca78058ad12d0e4ac52e1f891baf015aa5c712c0ac267c5c4d7ad3ed710e909c85448e4ccf05f189d0d2ee753ce05364f9629715f7508451dd4a464cc95070028198e5237cb2fbd55d6adb (by decide +kernel)) (s 123 (k1 6 8 19 0x7542c1545a61a733c4f8d91c61ac15b5d22f0ea504c61a362f92656b94ec8254b64aa64d80c2c7262e1ad7570a6cfe69b756fa861792a216441ae52add31e0ef983254193cc06c02d106e6c2e430c868480aab726c505425a3b8af2b7cf8c14805d4042664b27a20170a406aacb3c4f47a4c92653c03cc91b46af728224320a036d193cb60adacf7c25b01a85389b8af179230d5b316add0630825a800a7491f4ada003248c0eb3e5e689c4cc6f58a60a03a3da72b5cc5b2f967c8e01474199b086c16932621804242524c3bb46296db2380744c72d5b6addb3c025261d1e498adbe2e08d84b487f0a8e4b5df38775d864029c7c2e2b6f1c05b910c6a856c6416e4481c598a499e863508864857cf89b33 (by decide +kernel)) (s 135 (k1 6 8 18 0xcae407894061a820659e89efe48b773d2b8b49faab62e0951106a0e095d0be68b677ae1b4648456c5c0a93e5586944ca0c5ccd5a153971ea94a041492a2392b7c0959466514b91a0d23830cf212013d4ad50290b904395114be685c305aa0b8a40201765d6646538b898a42b926860c2490e1a0e4c3adae4a425bef44e46378b804168e9a2f8025a32f8701b6674b815b012d4acf15b1093d803288056319e89297da92e03514e822a9791b58b64847d6430188501acb44dad9210d6b878a449ce6215f2abb664030588565f27792492e02b6d9982d2e50238e7384c2fd3dfcb7dbe0695b70203293d663 (by decide +kernel)) (k1 6 9 22 0x286daf17018b8cdca6fd407d5b1f3c9924a6f97663f203755acdb1d608690e272405abc6b868916f5bae962afe2fa960d2b6cc7b932b3f89281345e45a3a41683195092f8a94a417c12c8fcbc55482323142f12df04359240f5658eaa3f1cb882819e0f2c33f45433e81b0082853e4eb6c15033d998ad159e6384a072127509033f5a558ade25c8903372a07582d72aa3a4c5d50e27202ca96be18a711499ed0cdeaaf8b5f869505742465aa4ebcb89710529340d6f462d6cfb2055003c4b89ea179a5dcd235a973cf2e2318330c8e6df40a3a906b418e0b06adb267e11ec9d684b0ccae4926d60cc56d0435d350914121520f8c83228f1e48599997c3e2c73024b14c8fb4af510690192cb5004f86a1e89140649108678d50e2e78e35080c56d0cc0b45b3f1a271755e402133f493ff8ba32c4510920c85ce12aadbaa1a44952f8f48016c13d5f15b63524946b46a4aaa8bea187cbe257138c9938908bcaa471820f20306a4904cce19960b6cf23bad116b85339a78004046620060d2b6c998962986153ca0a4959c7d92311f19c3ef0c660d010ad520110ec6b9525141980457d1a66492190427a92870e578825a00987cba7e3f9019e599629365522852f9d52159244cc3702d439503670fd314e3ec59652365f1870380de93 (by decide +kernel))))) (s 146 (l0 0 (by decide +kernel)) (s 139 (l0 0 (by decide +kernel)) (s 121 (s 134 (k1 6 8 20 0xb1e8f15b210f944aa33f56d2b154095b0adf256c35f798e034074695b7890ace2f3689f44861f203210c1e4c944e2d5bae3c7ef4218de2c0b52f4988d23f482b619a4da165e479b463a2173b3ed6ea219ee94796d0f305540e95021fe15b596e063798ad90350c9e3cb3ad959345c87e583368d30d42a4eb8d0f106d21701b8ae52647a3bc13e30190d863bc98bbc03485dc26b9ef92380cfcee4a7c8c88c3ac08634d901a2be275b3ddcc101b6a0605c291de89428adb6666b01dfa22cc12c0ea6df36fb222912cfa723ad86c4dd58ead848e2959981b6f56c77911e4f9ab189d0c5d2171956b91d5b214a55b30e82870acd5ba7c2ac1c8d9613a8a766d7a42274d01ac0ad9c7050acd19c5a6d56c850cbac72b9b6f032e5d1f1989b7891998e523cf0b (by decide +kernel)) (s 86 (k1 6 9 22 0x1668bc326946b862692cbdcd51898bc50555164082b68cb9a91c27b37cf232eaa44a801e126665177e58d1a821e194314819e2d860318b9af695589899f32cca99596fa429af48c4120251b29063f26b620d796cc3ac569de241e0d004174e0490f864f38293acf0c628dc0f56330c2d31a05a07e0ee988787cf0b81ac48a91035e99a568587439da8a8242a18938b30cddc3a9f196bf368b5b4ac91dd4ae524450c755c0d5408fc8a82b536fc028fc8a1e39096c4c51e5be31cf013147427ba8029a00cb1a6276ac107b14a2868c6f5c291e2aa8e96b05d5089b44522291c0f96a171e56eb101f815f4ac9044a7ad391d527073c066891bc199b6878029690d102be84018c43a4f75286017fb569c703cb85464b006dd4b3488c560f1c7f312c1a4541006d71239aba29b20c7c0f9c2ed0780069c6d1d785933 (by decide +kernel)) (s 94 (k1 6 8 19 0x22036073b4abb111620178df180d322d68c2e72a24b24d32988ad880c14cd18ee053a5b795e017e97a41445414c878099f15978e93282370b1ada955e5df34b7ad3484cdf2828934fc3cdd61605e071a07e13f3aa156984fc625af00333e72951c0180950e2a848993660c29ab5c694091f8f514bc62734b5a268ec46a71348a88c461ced8afa70a368298913684f288b450c380aa54657c42557e33cd10d9f5544cb2ea35a4ce3e0dc25af050e56d95033d3ce1eace13029af79a01a67b9684d616c4226a634a98a22a2e7cfada1e70bf181675e28348e0c151f353618bd5690a9f99a58b6bc00afcaaa18a756565fca19615f5d931e9019f2e90c652cf205503e94bd7ab840614782403485c5701b (by decide +kernel)) (k1 6 9 25 0x18b8b03e8e8c0d113de290203380de2c5f3439b0bdc0f1200925b75ae8088ef1e61701d2ae3caa62c06b04165b845c5ad2afa4a13464807581f8b8725ac19a16cb14762d7d493079556ac474065842317b5c145543887954b4ed337a8d23f765b945a5abd0e863b00cd4b907ccd23c7a58c0c63494ac1680a073b598040c51ab4dd9b67490185b14b80d98dca1d0a90bb10a498cc15a65b13fa9a15ab7a338a035293109748c522ac59f5948ac96c9d8bcd18d4698fa26f0188bb59a7a650c7177349a8d1619f54b59402e5aaa04ca2427005a4c29169d329b4c4165260983309f290d406fae28b3143ccc6040676590dd6f8616f527059b3e951d3f35630dafa80db2dac52d1885dc533c722a1260ccbe41133b2e1609f934f4a5aa9a91a4d887cc06983ee4980db37853efb555c2933610321965c2a9300647a2610c0255320a503104b58332c91fa86f200af3c7227cfc86137aa457128603cbe214a5791440354501b0a62cd6d0e21a703c0642a0be0d337a2c716018f1c0d1fd5c722a10c0b1e283e684c116b9210a849a1c0d066cc03d0092f824c3990f31980cba1242e7875e17c3 (by decide +kernel))))) (k1 6 9 21 0x5a4c958140e5a4876082320316b80d6b0108f40a0b23901b89d0dc2eaea50d28c4b94b910c9ac4e7519e31c100519abab8c19c4bdab4820a6cce5215cf8e4242aefc520313263d04ddb3c69f81c9a3eed9ac87380dde4099c727e11228682901b89b334ca9780c0cb501c1012ab5c91089c3f173340c1a5268b3c38440193321d110daa86550a6d10198564325d39ec1ad53c32fb8d6b5e06dab46cbe3d22ae90188713f0886475b15b899bd701db0ac9a06471a9f963b488aa841211c9815c8803f2a25dbc5d415f69c80e3554662d64fd8aee0d515541073c96a037c344cd791908a480c04ad3a999899a2a432368d115960351c346fae47289c8fbf970fc679ebc26bb1c88914d4db322ca127cda33dc73078c09c4d724ab4e2b6472470404ba08da2d00433da81c3189c2cf98ad2a5640664d0f46798220538990d863b678f3489f433ccc423655551ab80cafb6432c9a74049aa260e00056525c9d86c6ae62482c8e4133371a8df1b4fc823a5e12b8e26cb459492a611d453825aaad16fd20aa8c3d1f08582b004f1c06b05b64526adb (by decide +kernel))))))) (s 94 (s 117 (s 146 (k1 6 9 21 0x3254889d2e0ab43d1b34863f57ac6729e087718cd022c72b8c36187ab1b53354bfaf081741559111e9f4bde4e5379bf2db2b191386a4996a416337a362e6cf116f0d99cb3c92c8089439b6752fada80cce6ed5aefe357121c16cb7a3d29456e592d7a7169ea124507b0a8510979b8d7a31f52436723ecb9452ab09083bc89235128a9fa4a413031bed4a58c1992f7a82861e8e58c3616449a3a20e70f122753d2edd165dd4833a12b266f00e6a94220d24b1c5643dc911113254bde490c5ae3bd63381c299eecf56139382a2119e919010a499c228d4368cf70deae88470c15688291b343e0d700451246a2951506afa2a4b0d86386e72c60ce2866aedc6032867410e016d00a7f08944a7529c810984482c420f068a748222387ad8b (by decide +kernel)) (k1 6 9 24 0x3e699052df8215ead739053145fb46a0109409634091ca480cc99c20b64e84528443a3d0c62cb18cfdb17d85a360334b34a304854d658d05451a0b813321e6568a24e943e2a4581523ea2b1dba0080cd86e15c7c4552470e48c33cfd05353518b736523923e6162985994150067c10b349e7f8834cc0eaf18720e4c360e743241af334df3aac6f50e9ca44f894a01920dc493321414ea130af9272f836111eb21d24898cf151d4ea725db61c906c4be381a6f953ad2c45028f446353091b8c465736a2938626edb6f008338522610fc68db6c913375f922f3aa21723cda8540af0de320a2f7ebe8a19e20989a7f21572b5092b9e376e37a2d28e5499024f1a321b102a66818e17e9c511133241f0fd5c4170a0a389a814f9f260465ad415e320c17255cc82ac929632561c085040e50d8ce9f5f2f8360d3862a5e1841253880864832063b550bdfc23a48e59357d18c99bb508d8802975e1904e09963d183322dc688847b14610e5eae37eac7f3326231456241572400cc59c20b90b58aa7c1b393c215d4a8aa986d8320aff4419a955e059a324dd715a274e24a00ccb224a3c9339503620e190fd6ea2f3a6102c51961415015c144650541abaa0668831898865854386f442e9374d46196b4dfaf0312926462eb41b391dd10aa6a1caf7a0b0c693c215d6032624562bf4640cd9445f293943051a820d89c361873 (by decide +kernel))) (s 123 (k1 6 8 20 0x6993b1e04c24ae04e1f9e40a19b15c0d20b0cab6f138b95086bc00b4abf11a8cbe80b7a3481602625319a0dfc08ba29a74ba0b219c088a4ec12ed0d219abf5a7b5149c81183952035f1113bc9243088f58e7b2a473e7089d6e116083d71099b1645dad8066026ffc4205e2c20ac1c4f055df8eb65f58163360b855457862e6bd199b2132f82cba9a212b69aa90f9a3612469b8d12fcda525811359c2035f8041628694980df1e0db3b4f5873 (by decide +kernel)) (s 121 (k1 6 9 22 0x89a7ce10c81e3ebb274266930a0596fd44152f9ea837034f4d482dd2838137c1b95f8bf684cfae2ae784093a16050c633069f036a28d163500815b0d55a90540483406fd5c10b81ac414f4043c994d2cfc23a310d7d051e589a8147ce2b85fa6a61452516f2a0178a2067a921d409f590480dd0b21ae4f9d44223dbf6ea82b20674620ac523da4caea067c0a62367f50b45874b15dc6968c41dc2e6c384a30434210091278b0c5c3655b98813bc7a56e32b7dd8da71f58570f05a8562150cd2886d060940226e41a9e0cbeb94812f38052a9400864c3487e1a854ed2943a6a327a690c60cc8b24e9b3c18d2082a1a6061d9dcc3044d189eacb253d2602a0a1a297179128db2c736284843d2150d099929508163d0d712023e1659238b0e9a4548b22690bedfd2b1870c421a40f89824a844554045519052334843d287faf56801629f059c4499a8867414958066b17aa75f5a1457ca85408b5587f10886c58388286965d81aa7d4288b1a788a3e40faf898a6f8b53b7a8d4ae551d2196108086acb6742c7cb0402325461d2b8740503eb7e6aa0484d4a0648c5a4c957ae0d3f1e965a421a56a5ab0af5f041096809135c1ae084428765f5833b481e290a6958ce6b (by decide +kernel)) (k1 6 9 25 0x91b65818f527c8ba25a74e05790afb952a9685595f69e9a913e248c37885c057a43b7849949e346545a58c1915e9276ab0a84de3365d5a4912899740402f0c3587658274ad9bce2b0611108d6a103088c34467d9bcece4c02616e59902d5dabb5aa4b965d0b186c5e5444425da74cc6a376a4ff678def2a05ec31d10130b41ee78925a44ca22a4a163f379d48bc88f5d0dae3f74a5e705202578a411e28d61133460b4a9e932196756686dc184c528afeba1a392252ce913c41aea9b2950583ea74e949fd4fe052ea0b8837950a722b482b3fa8539ebd54a26297aa3d0d60e2bf1796ada1145e3388719b83856bf6919e06b20f444d8b15565773e60b651cca296038340a955258ce1b0c2508da1ac8a351976ae59c7a11e15bf2f9bed1187325625116726440d9c8de8fc7acd269c1b1703779751dd2a4a8e0c01be87860147e5f3ecd87e253d2f8f5faf131735a0d1017a524829aaf4fa51242247058b13f3bee54e44329397ac898a4aab73b2a84553c2d0ca58d58028c75029d15183663b7aa2bf50690b545921951b33caf39291ee5582081892ea1aae19ea3f0de8c585e3b42c3a53f08a6950af2930a6b222e7a9ac9a4a6a8a3962e92861e39222358d032e4d4bdd688f9a50fb4a94497641ce1c0cd3a144135e2b341c61a513106930d835856cb449644aa015c86f8dd3a7360d507a189270c86cb66f919481d3546036f9be7889841ba841ebc21aae7a4f19b8 (by decide +kernel))))) (s 134 (s 121 (k1 6 9 25 0x2e62b69aaa8040ca2e350b92f77184000ad3c54128ab064d60b6c94bace938b69a9284a2a8be10cd629db643cee01510a6805511590048699e42ac9585583179cd6ece768f3ea848df22288612859c4a5495ef8a14943c70037c8165535916637695954b9d5b271b5c56008c4881e930a4afa02066a992871abaaa1e0d37a2a5cfd00d4027c183a152869946002a01715910cd16e7466e6aa31e5101453136cd94056596a522622659995000b3f49135e1495659c7146378bb165d16ea5814d74ba40a582a7c8d72a127b4053b46bf45d4f5c06880a9c6bc8a2660a80048e22aba1e2b2f36145e6d3032cb64495c017eb9d746ad444acc787ce106231a80b4b4dba4f66d297a6d359e0206257919158a546481e64cf0b21e025a670a9055dcfe692857189344cbe6574e97db4bf843008b558d554c202271c80310828c946bfdaa1697ce1b0d4a09f3459adcac2c95138ac22dd88198d1660348bff5a0eca76f0005545e2f0ada486262804185d2d27d6baab39678e9657cda4d7b94a052b0728307a4c226623f562052820bc26f5993d82a40638b0b31a14bc02c0357c416535916c355fadab03c5e00622a5502da3d70687fad420058f086d928f7d907880dca2b22dcc80db038a0260c4d57000baee581aaa0f00901a8d0c012978b69acb21ca83c02ba81916174b7080506114ccebcb2235c5511e28d4346f64431a06020cb2c2554541e6042b70a0e4f80ac919f4d41a16ec1528c0480b9d74acfae869514839ad0b (by decide +kernel)) (k1 6 9 22 0x1a541333853b0b0027ab3985c300b10b8a688b8a0cd81cc70a9a5c882ce686352ad5984405ca4bfa12c68a97ccc295ed52267d1822cf27931d0f185b12968d682a316236c111890e55e146b1154b1884456582281a45a4263129764cc85682e933148c4259509365aaf52f50832c59e1a1631065eba0551581365167f14808688818f480d39cd034bb4cf1b25994b3c7df480b2ab1dd4cd2a965a6c5020221f4bba2231fb0998590f00291081ac57e131588c9651059024bf165f4c4348110b1c43515ae46a39c6488861623728559c125167a2f924634dda35352eb2892c2eca96f8540574a52cc3ecb035f6c88c74b69a2fa5a0a3f8a44585fd1a7488c4599b13026c30c832c51296d56e44495a240e4351c223f2eb28c4be7b9d57e0d6c582d035b4422a88b6fba93a0044089f531008ccfb6b541ce8ede4acf6b9891cc50271983f0ca5d5f2580452319161685a53 (by decide +kernel))) (s 90 (s 119 (k1 6 8 20 0xcb30486c83fd5b08011395b6a8fc8ac205afc8391653e8c80bacc53ae365f6be6012c2324192dbabe290591435810328775d742c521260202d8ab2c87a5da81288412bd89cb491d01b38a7e08ed4d97db16aaa7d18321abe75b6a994ae0d0b3e8c557b2c63305cda63f661623876916715660eac460832b24e5138bc9bae841b9b0f963f5b67caa1285220b00deea06440b616911491cc86634566203628060d59e85e4c2026c99a405cf90d994a9b1ce6863bcd650bc805dd7b2c71594dbaf6232f8acb1074e0b0c6a334907aa08ca7ad1aa06008e9c56047e7e9d174044fa1745d0906b0619137020b2c44d72f66d3aeed4096585285c57f5a96c4 (by decide +kernel)) (k1 6 9 26 0x65afcd2f744a240a4d69716754631608a748362edb29a906cd27738396a4415b2cde6cbaca48aac68c7d50cb2144430296651491410f1a5ea8c0550d2b2c98f48d62fc49acf121b7109c5e4d10d9a52653b26d517940a7016d4d27a3259db3352bb061e86cc52353b606fcc88f580d5e0a5480924f48ce16fa1129403ae6460a9e86cc58bc918a45203920a448e5d0ae181a11c3c2e722752f42881d90751aba8c00412b2c5a242a690874b05f11476b9cde83908e1b27e905a7226d690ca48cb6cb6a59f5dc6a8a17ea2a04099834895ebe8d236644c66d9318b1eb5e10d6a7044d96d4959e9164c0a47ae29a050776a7d72441a435cb8caf1068ec68af4d22977a4183545082d1f0c6c88563868120ae2ea68968c198c1996d0209c58ea2c3023860b25678584bc31c99c2ae85804841995352e96ea48015665015189227edd1910caf62c45d2402ae5f0c1649e82451e2cf0330e785baed46d8165f3078425c91deab83545ceae9b4c242119110db23266eacc6057d30dd610ea8238729e00cd869536d26f150582d93b4e98c0a592b34b42a1c0d1a227acf28bb91079367a5e92462c3c9802e2e1c5216170a6cae2b0a9434f1da1464048a564d3f3485421a31436558f40afac2e1e2f4e02485810a7a828253583066a5f93 (by decide +kernel))) (s 119 (l0 0 (by decide +kernel)) (s 138 (k1 6 9 25 0xaa34cddc856d51cb051152b8bdda9a04e2b40784fb162c3681d3944e41419accc0ba979ed68bc4070a6aee20d10ccee30f009f9e163340a95a6aae1518b89c808eb26f716ae9d9a1b328af8543a62010a4ebea0634fcc53745a5491d6999d08603322f264360bc0728e4c7a7d19492c08f4f53d2c381a754befb9b20af14735ae016f432aa5892d277b6f947363d1d5caf8b5e28ef481d8666fb44843c0b70e38b0346641e595592d1c9486b0c859c90ad500e246ca2c5da4de93b7a8e5a37979a277cc782b64f0e0d2abb0958ad026596688e62b64b4a7a0ede6752ab1023a3b37a4933128800f486b4a8795c24ff8361677a84007a4daf0b355ee344b486b259a3aacf7e09078f40a6834890cbe750d3b1e18b35b189b042a9850c66755e189a045320aecd1100a201e513b0c485c15137ba6e428294355aad5996598ac714accfa5610d72e4acee0d4b31b950e814590a565137e20faa1c0e1122b208409397870543cb5a2007886d0144cd9d8f4b551fc0938be7149586d04aac9df01a190f00b50f0071424c2d548295150220aed7a289510d78514c404800ec03e362fb24564e2805079d90a1504aa80a80eda0cce39aadba587a1d78220a421e4e6b88cfad4b0db85833f27c3 (by decide +kernel)) (k1 6 8 24 0x266ed7d052e70d70ba7e0e739447e6d4569106ae068d70162d08226660b709d944aaf338cd04af52eb80a210ba71b27ed084e265cfb583589c51a0da1e90f2eb18acc6b953b68b2ea2944120f3d91509d0a76d5052eb4434878d5b173451ba2ca8b4a06336c697de14764516a2b6acaab8cc325a5439821cb8785ce415c68359409355e89168645a4d5a2e5f5638b0888ca4bb4cb7620569eab066ebb4a02 (by decide +kernel)))))))))),
   (s 123 (s 130 (s 129 (s 86 (k2 6 8 16 0x376a722ab6ef313f490880a32157646036c1790c346ad9b1691b6d37d1a1cba6176d9075b7c001258912402c52056da9983253a421031800057c4d12048228196e6f355981b78b43e4ed827940423ee3ed40240200158315f4800b0745d0d43c85a1f2d93b54205e6a368692eb3d2b7616b60d4135503c68c4244c424aa7f5a8dd215010d4918946d53ebee65685fe6d97583961d240fb870a9c16b12b5e870498acbc08253648008382451829a6dde40c17c620adab (by decide +kernel)) (k2 6 9 22 0xa946d9436498483ae08df6ad57047947119f4432b854e7d588aeee49d22d4f1191790b6155d362ae12480a44974cabc854b641310c34f8441bfeac532d7095500a9858fb6915b1216b991a4b055e4c4255c0748004be8f58564430dbc00050ab09045399a2ccae260810486bbd1f28b89ad588726c389b54f2cbd05d650ddc06af299c4da322a283a8a517c2cac9afa9b6d147acd345c8f13f415fc515514db2f2c21a5512f8e89b9ba601978f29db64ac25c47d93c59ee8be8c3d68d15beb2323ad5618c8623854103154116c5afa6ac0b448d1166db0040e16c48cb291a855819c31493389780e3d2c80604c324ba4d1825b5b47a010589c076805e3b0aa2325af4f0040322e272b01c9a6d022e19f6ace340c8b607187a504f1808c336580c680b00e05389ae5d002058a62b116cf1b5693780508b567caac8c10dd9a6d1a8a3220049b409ab0502f3b607d3031c088421b4a2db6e12a9893840eaa91c01f5f6bd8146af2bec991b016d825b4e25822dd1745a987cb7cac8d4aa206287ad17148311f29940da51fa4e22d3e552e4d8b1aa656d5c8c2b (by decide +kernel))) (s 109 (k2 6 9 25 0x62d12032e5b44d474a98af81a007318395ac639056d5413f2919d71734c9315ec8b55c42f27ac5315745ef6caaae5144d6af1449c21696aba2c9748b455c02863d3830265441a049103835689fa802442f2b32251260b2d22d156baeb9a3d54ed2bde451a693ce199413aa1e4ca2acb48245a217c5b0f869934d3242c51f06812af045ada557b30a6576378350cef495acfa005aaa1936955d93e43288d5995b3e261e2d3afd234a61a77cad86c0e6b48a1a6a19c8b5317d577b788f4d432224ae1f2d7a63cd16b8aa849928c8eb694391856aa9b4682964950049595cb63d00c8b89f9563d712b814039163345a04ac8a2012067ea296f90571ab882401ce789005780962845b178a67228add9e2bd111b7c574a93c3d7547e308ada940cb12d463812f26483a3d5006ae540d4ca8ac2b11ce5abe938fb4101c59a21878e05cdee61068496dc08f8c539a620e050e768120f648802028061932702af2028a8491459fa620212cd3bb4b2c0aa83026a763d8a221a4a2255048d45a4e5e9fd48a1c00155c5c6d32f0af463566d088078062a870af368f49147021260304f800560d1e56c174183c3d19623a2cf2e441ec32050145e00b4cdd0cb04d3d98cc976820c880c82b6afab (by decide +kernel)) (s 89 (k2 6 7 21 0xc6e12ae72049e685c20fcd667b64e04226f5bb54954f2a20df8349f4f46385fc916d240de6cc2801464de6082f8a335cba212cb3e5a60055930d2ec47226d63f55d35c8571625c4dba45049d5c4b4905b60b495c0a4da230212e8b8aed237f60b90a63813a2e9bf5a4a28ab28044ac41d5c590a1c67882936d5189c484c76a0a2240d9a044d5d58970e0d8b (by decide +kernel)) (s 93 (k2 5 5 16 0x69e2e3c9ce9008eac50acaf3636459b14563b54580 (by decide +kernel)) (s 119 (k2 6 7 20 0xa4a96a6991b528460813e11004197a0e5304b12064481931bd30e1973b4bd1863e68a008eadf4f028342410030ae26648a0480662fc608cd507644615e2c70a32090d8635e808c9f51431fa880240c0d9e391d5c66b9c51c127500e8b (by decide +kernel)) (k2 6 9 23 0x2d4521c11e37e0075be4240e7150f8b992368508e152462571cbf92738908451cabb291a25448a21597151e0909828778ad96e075a4fbafe20ade6a26000b27804745ca5c80378e55b51d083262140a33ce909bf001aea4299f3a920e9463f4281dcf8b4a2213e649b0de2f8996d41a43211369c4c37f9c44b90bd64bdf2df7912b89c3ae100a6d9e3b532acd61e3dc9f432e3ed081568ce76aad5eec4b7c55f76a5715b0c8999563dd4a91ad3035702b11ea21182ce861b50a0a2bb21ad36f151dd800f96462c2f9a74c4aa650c0e74c112a64240e2b0450f89ae436af07f132c7e53ae761530818dc2e2417bb76e170cf90873e27654386088c901ddd9c5e9964031acf204115cf280f5f5c52ad72f15048cf183880ac8c52a051505e0d904c1d5a4dfae4516a35680504a2214a872c907135007785c8f40447ae41047950f16af20214ef1158d6b991c5a13318345d071e141a823208ae6a5871c4183a0e36678e441dcbfc53a984036dd102d38f619aad2d38a414e0ae8655c5435c6209410872eb34c8656505e09071633678bcfa1ede1e9c7a166aa0f95cfcd70f995f1210840c48ad8e8982e20135ed805b112f4c92ad4205c7a277b24aa1a2579e994d95a415c21432e07335a3c56d962c2b42641d523548321b0b917952088d1edbc8622a657d07746084b10e4d86fd25317b20a2907168455818f4a02084f200b35307de88811326266c0201366d8c43600c195057458d3 (by decide +kernel))))))) (s 138 (s 94 (k2 6 9 20 0x7584405b7998bea0bc9850a9afa0d443d0600e62e05a20d6047d2a95451d5a27c2369e4a4be10df982d1159828556306235883126c0c3848d06254a0c0c0d21341a4f8c050411d0961f9bd6b37c51dc16da2c72b90668cb8d44e54648f00d3cee9be2524e74406b9e0966154a7651d09f6567da206b4a715e2ada622de63059556e013b4c74145b562be7aa61bb434631cd1c2875550019fab52c97c3af21afb4144a5240aa4164c39ced25253427c5e2610994bcc244a063484b2ca5842f1f62b068614857b0fce2551609f2c983c7fd650ab88ecfd097d0976d168c69b046145074634a895094276bacf22a5812e4b29f5e36ae69ae46989940a4f068a75ace606a81beca28e1532a4bf2744b848936d794684ad7d1506909e53c75fdc5f094a40a58e8593532903066bb6f3a4aa31447c719424afdc90d10c0b (by decide +kernel)) (s 98 (k2 6 7 19 0x356a06d1acb8692a3536906c4740e287b5641c875f9061d088a02f683215e53808b8c6a0ada80049480079c2225302c03c395372858c2d98cfa0e05064c6b4d5c9659e3d084f023125590e4718b0928b38072659c821a62293298169ad61013118e05670928940b01b5763 (by decide +kernel)) (s 140 (k2 6 8 20 0xdb6286be0361733845259401f562960829804acee32884a9a643638016069c85a25b41786c24de10f535482806ab249035f434e4b066491ae62a86a842a7b028eacb28806ac1891158074eb0b8150730142cade4a14d000c6bc50d3afe566b7ca460865b429078ee40af037325063eb92e12342c51e3eb800a510295647f5c36adea17e2509112d7845a832829cbe18f4427d69415158015be1688a55c7d2aba1ca418d790323f1451116057e0ed6bd400563f2a9bd7d68ab1f9013345fe81b986ad121ad6835e8cb686c064022fe50566b458b856e908b7e353e5e95500b96f8ab308392e33940a8a1641250d623 (by decide +kernel)) (k2 6 9 25 0xa54a3ec202a1a00891a2200b24261b5a9f41a23bf3365509f86e608356485d136501a7e675c18b69d3e24e791629109049cd26d00172d821b8fcdab61df7401109264d2ec4ca6115410d004269c252247098346119f07bf72ac2bd630954608801681954e4891ed41e7d536a789ce0018929d83ad862b4eb8553f3422522567086908e3e81923c9a0d62aaca2d3ca46d616035a57aa689692c629ca0d7f9c1c571c7e7d463b5795f24b6a17005c222ac05b50bc979c1a06e75fad0a2f54e351487cd8895e94a71b0c885c69e035126221792c6b3823aac6c67b72a01b01857ac828c4266506924559cc5a258fd20dd8755c06a4660f265ac20744cd214e0a1e6c82955c04a898d700540850c9897994f20efc188db6a988ab124194d417ca3d8ac859945cc57db703d18b0b9da142ac4a4b84c50812da4f319e39369459d19050d80339f646bb00480836290a84b6955f64062c1af129c1c2a10f6796c1a2e45fc376ad9259176a8a3470d9b118f582b58edc29d9441c332549d7c34400ec6d58574a17d915ef034441251810812a10996972860069e33d608359cc8973858cf38e639034014bb67884a006d7d8d73cbd4da4159a0aa8c5e01aaac147f0d1c0ff6005109804a60dd142326a3123344d4d2113c213e43bd938cf215e10a898d361a1dff894db5899678780886b249141339fada891922b686417b5763048d0d3c8295849aa955c8f8b (by decide +kernel))))) (s 142 (s 98 (k2 6 8 26 0x46d5af3f17108c0a05380064a9a2cb7cb4f380c0e0c8d420281435c5725a889ac3e5d0493420b470a4c039022e786bdea084c525d7d68c0acae82d24dc43d014801c0551a12413c8a974210fc4cc7d9d5a6496e818834d412caf070c5a903c9b208c8845cf2986528071434d13742c0a2e3904fa9be73e1816016ab00a81de9805750433bd053c1382cf89c970f1380022eb3e762ea7c81e34037cdd01f84646410b50330190a4e6b149b45c00a389c2d2e2060276232ac8d3025a0a44ca0171102fc6031b5763 (by decide +kernel)) (s 106 (k2 6 7 23 0x92c762f80a80844e43502110302b01c4d93e257a3c286ce0697200c887895981a7c98da34d1e6860c8492dee975036929141e694a42e00c4a5314a4b373b4c3cad53018a086702195d05725b9389ea568c5cd985758089e92240422ae29c31cc26d0a12781a4201d280bae26444cd541824ea010039114682b05a3c2803b235c9621ab (by decide +kernel)) (s 90 (k2 6 9 21 0x1d9fcb83e00e22249998e8955542884326d33e25381e68990643cf16325aaa142a1dd9892d53f515c012b7a93c7536aab14905a1e7638b95b54e9a2600595f9295719a0db085ed79028b0280014583400b9156352d88d60e009857944af893c29991aa936a48cbce34d1458143645007893ea928460583340047ca092720b6f55255491106b80e238aca3c0c313262d6a9220f029c7362e48e65bd478a9ab45496e6cca1fdc2aa886985248099e76a887320d1ee3da281462cac01b249f99ad924429e5e6494a069e10b1ce97329038e3c122009b1581c9258ad0a710c156001245c966a5e2d18c6c20c1cf0bb601701824a447699508d526d00146c28fdeaa59b93a82361fac73854d32781afd569f48388e7e0c4091114858123009998f3683368a4367575bc41920557ea6427d5356f03cc7e2002d565288c08ec699eae3990aa800a7020403196ff061052c12050080042767c754b3483146023188c5383eca110f24835427e029c97d58eda3f800ca2104181a2114b4a9a54c465c080d344b1702a31558ad2e41f584007130200a15702da65f89c0282cd10a0133c81170c725ba7885c10042cacf04a01f2d1a0231d8c2b (by decide +kernel)) (s 86 (s 100 (k2 6 8 21 0x4adc0825900845210e4808c522c864f1eac556034905bf0b02918a8b42acc8dee4f186e03638e2b09290587208d08ab795f5ee5480208c847aa54d1de8d8a4a5aa42af1389f262447a28c82792d8b024d92411b2c79712ba6a70ca2d13f50c2af2f74249485d2b160921e3512b89b0f1823d6d3a805c5fe8f80c929a353c8198db7599200310792c684c12c04c93c5be1f2e05d452183208d3699e18f583a2d08cb (by decide +kernel)) (k2 6 9 20 0x11b58f474a116e479e301924bb659c4e080502943d63089b32cb198aa19a3ce06e9fa49312d30056929852134540c44440a8554029b214804b31cb0caa300b4cb224a912a81944c5c582daafe1802d8a1502bee684df6a006111332c8830d43281840014955e110ca783596568031cca4b61a64831e71328dc2428b347f01412b18892b1b45157c8e51c878f555b342a2a711abacd52e87cb78bc0531e601b3c5c0650aa56983bb19a21b3c4fc151950cc60d5684cc959e2565c7104614b0944066f10aaabbd191c3574a1e615033c950538e245530ce4cc0bdc850100d22211294f0cb12172ca29a0559385a95009f0ad622ac148a4a2bc94d26895d6ca628a965d1564ab2e5485e26c056c31cc112aeb391d4a926a13a2e201252d5d652f00670f0e4558d8b9548635174a0af8b15a49f7a28dd4025a85bd41282c4d14010fc0c32206011600a13e22cf7956ca2eda296f95d4bad945a5242e0849be78ca2d0163cca3ad5e865289680f8084c155a2d3e313a9fcb7d679abd332914b407c12c779e5ca58e69002b866bb4892bcd1d6c9631768c6364d2c615c300909419723 (by decide +kernel))) (k2 6 8 23 0x45e2213ac1289c7d4028c671085ccfb81efba6d4738998da388200c815582c3f36db2126fd41308a92fbe6579181a0d652a90829bc9b82a6992f844c1ac31452370a48154459eb8e1ac11920032ab0584a7e72cd860b52c7173e613882116aa79a2087e3e873004b28e3f6d1e8aa9c7e6ab09942195e3154fc0822cf592a8aae347e4136a29e0c8198169370bd854a7f3ff994b522ea5905d8ac90b48384be7884aa52c83a3d8af5d5f2a853ea40c2242fd7cfcb6ea0beb08c64346ed40320660582f814cb494f8b (by decide +kernel)))))) (s 146 (s 94 (k2 6 9 22 0x3a5a8418e893f81a191c3249b0cdad02e4c853a0cd18344a6eb51849500b58ab35b7c4b40e32a9254b4864f109aa4c95500567244339b109d51916a888babbedb73a5adc579b2c51389514d2c461138a285a8c5ada253819452876389f2d937109d552596df01851979b414fb0d52644186af8dc3e43774cb73e24d22ecb52eac4b91f0d50418a824653cc3d48969b06909658d028eb54857848e358840a0d1516ac590d0c819b5685e0f29a5a44b2b168e8295fd2a704279840647b44f2bc4ff6a292f6c85103a1bac32cabb521a435afdf475e4445271829095e189645a8d1ae2791b141e49740d53df149659978f6a1344405565ac81ce6ea02b368c684eb6e1307052310e65a3c99159ed5507ba815904d40c81908cab2409188c62b476c8d69ab68840b2eab1ce051b5c7b24a520d1aa33071ed041a02832eb31ab4546a665a4b2f18f74530e6ea5107daaaec779be2d30d1cc51a39815904345a521978f6aa80b47b190308a0641d6c9f8824827d2b0ca018e8b09a0c8a49ce812c49462c806a5272e948ab1a427544016f90f641c4c49fb46b55285a81d0c0b (by decide +kernel)) (k2 6 9 23 0x4aa2020fa6e595f62a14ad12a01738644aa95f0309e4019f51c0a41ca4ccc0e42b8991317e4ea34557d84bebf9f952d1964b9b18d272826814340209396d14802550296a5865a2671a7d12a01255639c082a915e41d008024b1f0ec80b0e06618244175f544b2712c460529210928069f2980a5cc9c090395127558258f9500068901992b71481994002bb1b16d5c287201012b56a0a251e4ca4e396ac184069f91e5065cdac6403a2bfc7f5081383a0a6a0a257919059f434b2c01cda0191225882833e4630da6206a342a28c7c1039e4030da6c22f68eac6ecef202324cea0df2481f444a585285925263e82829a3c99f4847065b8db8fb1ccafb5664a550b06f93c72288287649ce36a10d964a0250dd298c5e493e856c1191800847657e93d972ceb3b0143520ea092df2527894b4c23e6529671c45693658a50c33ab0e90bdcda059a0e0a319d28833ae2655c922c36910091c8dc6d9184b25a3c94072c2480aa3509674e0499ce56cf2261254c74288c91c05b273da64e28d51c81404baac9249c1df51b80273546542ca067b5a80218ec225948c48885ed5d8d8bc029d8e126ea55200a739aad7e823195109436bf152e84ac6db68b19a6049b6c779661465926415713f22452feeb514b182c72cf5aaac4a872a6503e8ce4455d29cdc93a08142abc1ac34af82d2740154bfab1f0c96c0265550425d092db2ad13e484c3225a7cd09f4e2e8481544d8b02fab (by decide +kernel))) (k2 6 9 23 0x6a466b027c452326565abf4e92ef53080026114cd82e16c1107335c4909874442cc1f13bcb51c0565002a6e9b927e2203af190e5be1018e4ff269b75e441c657f1337c9c0966a55c50d344b905fa406fa4c7e00357c4acd13f20ab1816a3738e104ac1410c97db28c5c51122589af0a1158d0b84851b9007693322823ed8278b395168e886912bbac6e8d834b48970561afb2222622a5685aad1382882c4b9bc81af4041003f100c724448c961f7b5a8a049a6b5358a07b674630f42f281c29893d0a0a2bc928b9d8c0bfaeb38423b1205d2541051fbf822c1450b68f3a0a2136a9ca176ab263827b8830974340a72988222213116292446af2b42e693c07c217b020536485f39e0892ac14edb68d16841d37329049582c3e6287445f814c1f399530552607aebc6875e0c955460cdd6d1c47830c4c515a8f5906f0ddc88a9f203381e728ba9b04ba8230202894eb6aac9892a0b1fb14a4d49262a2cc6c559416538190d76989a63b4d6cd7b041a380caa757a5283a322014053cd8b224da5491978dab02c79a6d019c46882a479793129a8b3271e11131a8d203688c00ce9d539259ed338f3c4973d98d803de94dab2be2749865521fa8a9276644d485a33 (by decide +kernel)))))) (s 125 (s 134 (s 133 (k2 6 8 20 0x6ae265845f172f32874a434da74c4d07a40ee70c1ae61d6436689f730e9460b5e8b47a5e22dd352961ad522a5061e2a8cc7ead90e6d2b329e9bc9e4b2864cc324f8b9950148c49bc8b48d66ae9c4a0c75f94a52cbada0628daffbd2c8986148c3a1b13665824226d3d43760a2a698c799aa883a92934c52507a1308b9c96d0a50c68c131299d68381b142219fc4414862828cadcbd133520522a185947420a45034d9fe430c64c3af99a3 (by decide +kernel)) (s 98 (s 129 (k2 6 9 21 0x2b697039e3857e4e1a91702a789a610879974ee2f742bbcc48aec344381d9e3d06aef73169847cba2f362680e7c3251a5e20bae0575b42574371a8cc669e2435abb5e3518f3309e80885a278a30090e4079cdd7c0270b1ad180884b87fb439b7812f7d12c62a186706b80e1d1010825984a5db34256e580d65bacf84453873494f75226f1896cf0314cd725ee1c6253f01f3409109c7ccc9a843479020d073720194d0a6a19012580032a3c3509f005a56ee601179cd606220cc793408d4105c20447da9cb60d292108cac105c809218173220d28fd394a7e842221f3038e92e340573329b2c5005342435ccd18054c313418b35dbd5e1b9b4ca9621c083b965b8048b1775e128d870838c4318b0016dd2be2d75373c404ac429624099e254934763 (by decide +kernel)) (k2 6 9 25 0x18a445a196b3ceca4be0088bb0d6352dfe81790c1262d68037da045c0cc9fb87594c2b87eb787ad1fc65c20bfe40e69b205a20a76c1ce905ac9af14e84cd2dc0b36c893086b28acbec4c866f19649fa5070f17594261d7e92229386522921000cf6973984c007b499d4d4d97aa0664c598c8910a02087075a7bad642d20c05c9d0836b0a020cd52665d4d12ba3ae1b2e1028a301493098bf511e38116e582a9c482268866499949181c18f4a1129a09299b4d2205c10997025e4acc25042074371a25e98c09f7909613c52dd17298c4c22d207635cd833cd977895299490442d12c49b9629ba30e4337a804d52268c99b2c0c96d6e122248f964e41e8086c71bbcc2702503d2a180fd23584a4e1cf264d6ab950db8c9b2c8b04bd218c5c88dcce611f04845820a1004cfa2718097c342c39ebd474a085acb34fd641e344c73d948acb51357b70875a7b9e3fdc25278f76dfeb60140e6ac775e295044d7084e980b365a05a30ab6a94516b82b0e9430a66e5b27496a405083a126126ac65cf3221682a0e458c722e1071ae78091685cd255b6c5e1012e444fb58e58ff4385785408f5e179b5c8ea55ea616c90f503b180f12803ba81a3a72708042e790a9e044d1d258c7213cb490d2ec938b4e934cb07c21d4b4cb6c28dae45a746a3539d44b7deeb68ea0e6434b3a011968a136cb0045f240af8c42e47045a4e842b0d99292e8e011e918434b8499616b81d0d2b (by decide +kernel))) (s 103 (k2 6 9 21 0x10b7439200628a161c3282cd64c7a21eb43a222757c97bef37f0cf9a0316aefe4a9741c23305a064f52386492a113160fc4afd4e61978fd44f3ac5499e270894402b2369f8c79a7320bc6e0b27c62410535b53e59a730f2c28b45e64d7050372f59a417d3920c0a46734599a453c3d4b109c4148dc809b35cb68cf6e1b26bc875e2953f8d4a2f20ce1191763d9ae6207e3112a57e499f77f31cb7e30f941864a4807b7c9acd107bf268a75d620ebd2ed204d2ba3a49bb4d5e0391d30f87830e1aed1f8a099626973056029389481f0dcf111382afaa64750a3196a54305a53b7bb969593f33363bcb929fe5744041ea8a76d1396832df981c68b4311d292f54d0cf028163418017c9c3684cd61720b701374f2c41639c582a13200ad9a50e42977b6080b84d2e6c83465d405c139345c21a3519d6034bbb8a2a08cef6a7088e48a65cd7021a74bc9a2e745885614edba460832f822a3129d0c9438e209f9b0d2b0508289c41d4874011f0470d850844b42aefb6edc3e090d0a569c883d1804665ed26693a0c0714b10876552b19f215c629d0a33ac125c0a18c0e1e81ccaba12dd6a3989a4c812048626965cbaeffa9c0a57eb1ca04fc0355fdd2e8956e732262f9093d3d5b57a61cd06f358b90a2809c403495b0f972f9a453733952c9f013425110f981c60b1300d39251828d199ab9133146035b2deefa341cce4b (by decide +kernel)) (s 93 (k2 6 9 22 0xb9a40cb4f85eaa14be913e82c1a295f278171325dfa949a5344109e2f331409240c9a0d0129210510c2233e49d028352433b3204cd4f10f1ae6716259534499bc5a4908296711569a74e0d20bbe48a048cb9ca9f2402214d6136ef1283db2406aef02ea84a962483700925fc1c49463cee6b17ccb2f134816f21874fe5cd8a2514659d066d64c32d4a1a6fd78116a28036b8b55d6010d005074921292130ebdc81f4a6859b3d34b1a034a49c968b5c97405344ad1984d9015e4bf969211484c4165cce873b4c82bce5c0917328ab612f843a06956609f4c1795e3acc904a19146ef2c022d4e668a16bc196b9da7b7f2671ef0221845ae67404602c6a083ce8204b98e00293822a936b560f5e207a65684e4b7307b93892bdda8483e48c5aa97ed288020f52710931491e9c0af6a5e8d10acb24a290cb828ceb14b930a0f32f3b84a0011aac3a70536e9a34e2570352ae804962a0248bba168cdcb05a237421e05641202dcac0905a52922df228d1c418005a3dc08c4838b9c81280f202b085d29680f1295a3364f9041084b8404671efba615cce8b (by decide +kernel)) (s 88 (k2 6 9 26 0xeba75e6d204a03098e440f9c5148db4474e23daa4d9ca51e6a013080320929a0d8609312ba91d45be20a9e44a40dc8ebe62e78832e426093f232fd5978bc5cb9199b1209943d44b14d6e20441a3e186e294d31efb7568e252624fd54b8b295692f164461c0c46c528843c9292c7aa14b74eb65b0dc97304e465a132db94a3b931f8601c6977f07c262cd605ca1030632449910023342f32693e6f1c56e566d606e6619b1ed3041520213f980dd1af3988048eb1e08d603da5baf1c97980919da99d79020f3bd1e025b2d116a65f872eebc5cae60a82079b5a398e5e711af48202a2e6b1ea900326493c1a2d3ef4c6dba046d1d0100ce781a72df275b405ac7107cd5001636db07a928231b203b2c46ed407a4a3970e28a5034a5228e5c37343618091aacea3e3d298845250d3e7201d623600ad9a392b078bca1a3352d2b55a5b43bdede0bc427a965d6f4395d67b4a3404a4a077b5edf6901c52f00cd316c4202255e6524175b61ab0004d53d0f804b41d6eb84143ab62f306f0ce392a016892e44c0194e6730ca1290d13ec48e5a502149ca529173800346613642b2ebbe40a49e841cce4b (by decide +kernel)) (s 83 (k2 6 9 27 0x2738c6eec455a8a05030f5994ace1f0888565013804cc812eb2e0949218ddd68008e136c41c5e42470a4943ce976b4caf7d1c038c4044e6f0a83344b55a610725a8dca1d28ee43374f30d9d2ebc092cb29ac0392214d2b2a1d2f0d0ba4f0964d10dda063881b35a53850962969c4ad8ba68d4b0f824a62b3b88539eab4d3158bcc694bbab6704a8606b166392d860ac91a21a84a1ac0a0d6718392969c4ae4939a18ad2b298bdc489c12df324fa6c93468ac798e4b3ac46f2810d3900525d74b4c1e5d0a8c069160e79d72d0d4b4e256c5948cc469f1c25314921266814125f24c4243594f21531384426a472cb3f4920138d3e09592d78ea4215ef188c7143a59a826a65368c665e244416862d4b1faad824d13cd488cc496a446733 (by decide +kernel)) (k2 6 9 23 0x1ad1271751b2c42daf4b572d2975ae579bc5a7f7ee1f3d56a2f7b9c7c1272442dd5d57987188673e6900250187f8d40545e613589f0e4b55da1cde5d54973fe923c85c2a2f39a5aef990c4a2121f36ba9872d37fab72f73e0702b78024b4a256c7d1b903a026301232a56995efddd291689038835a38d00c0125f11d7c951ba3080734e5fa3ed71b922853c5af7b00a3600e4be4c0363dfc415834d8c303950ea6895a3331a6c7a170c4040bc620924217120e5811b47c82e257247c8d0730a4925a347feee04b0a494b4454725a410f2133400e81c3024d09a2d81348b4f81c4a50c78958a4392427c00368072a6404acf86273d78d008060f88d0e48bce4b61d2a50b94b449a05a80a445b01494003112b51b841c43856892cebdc95ed1342e2edda49583ae42a830a85c022d30c5b1c0eb2594adc667c8c3a1c282d0a5aca503abe639b19a4d981099664989ea15436198fd65847928418d80c0a2cfd0abb8ca6d14914be03187a7fab04e18d3d4884f94e82a4bc5418c4e4f1892799601bde3f53063618fcfc63286e5b6d72adad4b2ea790c033294187a242a832c3929008fc3af1803bac47cc (by decide +kernel)))))))) (s 130 (s 129 (k2 6 9 22 0xa5ae410400f0cf56fb586a9e19c54f02a6941391d7db6463edc23909639dcc2fb7303f32e358433805d5ea880ae499164b0b0af46aa023818ad472b610a4d178208f36e06ae49816935c352b068852d62024121a829c2c5045ac17e05168093834444183ead823186f5efb6d9882cee8d842da6c68625afe6830ac59d24b3c08288e61373a978245364bd3178d467e0442c1249b25c88e5bc129e759b063504edb429d05750e44808353cf470a87f06a0a06bf3313854b9af4e09db315af4ea82fe0389c1264c0d21667c20341525c0b0db04165665e095b2db0560f1a186f91cb4566ba0130b1a0241bb365a43b884ab8b6a98c4290dcd54c126a62114d22f02c8e76b4c1639788db8c31d13c1a30084016856763863206be3022d74b409080823766ab5bb8f6fa4f2880253e931915322b813076c7dab583c30e2ca14cc28af89a47295bd198a48f165d772457c4da04641eb51a24a284f07b77298ac9189b5485056eb4d571fb647782719d1bdcd28a7295ae44910bcda2cf1603805f56a34e8cc2a61eac3aee395b3b68969331cb82b08760f6918cb5ef6a0a32684778104ce6c0f09c7a1128b0f4c3e5042d46e414b83a3330f72770096c21b0dee3d1d2d88c8a0b371bbc73e8585a43dc82c11b0f2b (by decide +kernel)) (k2 6 9 26 0x71b8394963a88aa982c95e19cd6276ef4228b06e415c084d10af07ab49261f4cee58e4265e250c84e93cb48488c110c2aec90f66050b093c0021306e461911ab56062bec8e40444545bc01b119bca941c8d84464230ae22cf1597800f405a048262323a31e8d53a5aaab458b70085396fa2c1f8d7921159a08b50f5b566781b0e6a8c488400c3caf960b8b7da227e716cbc3885bb1000ae86e9fe99a0570e6ae6f0d024c4033ce856e008b767833a70a49acdd78568223ae3ed82421e80b0ee41661c6cc6d0a51f1900c75e74d599cc816f49c11e8825084cab99ba5655bf2a2272e188b7f0d7f524d6231f000a0e6ad7d04396440db7f8ba89964758960c38ecd068ba472a2212bc1b80580ca4ce109d89eb8e62b435e241911ea13320451662282401c3ab71ba4e5650c40018689894a83165b908d2127070ecf39dac91c900871a048ec016563 (by decide +kernel))) (s 142 (s 98 (k2 6 9 23 0x38dc648b4e9974c4eb4c91e544863132d1003128252752ae1b0d92214b6998737862ccdb74bc926068e0531e63d18322b9b8410c241316fe4e9e5cf1eb4a7173873444cb22688807833a6e20426588a634d80428ca00610984286c5ac4ac268f673ca31d046126b06cc8089104d025be20c44bee80132866b93486b2f9a5f6a449a0027c4c10cc718372f4b7582d6311cd710962f0760cc7099a223a04d8235256b584d26009661c4825a0d9749241ad26a53dc8ca59eb3c9aa023b4adfe5a3096911cd02d0c289406a12bb19674a0e2dc8b6854882df0113872c86ed58f1966384364b134580a20c920c3157194057598cb3c385da0a2188530c5ba8d22752a91c32718329887450c068c6c93044d3c4b87e1abd4853d0815a44619646ba10b23339e68655d3538624033c9534f64d03a1080c4c364ed754d69352d780e0896b65138528b1a56c3416ac8273a9eaf25c2177978ccd074001c6a28d4c8208f0687259837498d50dc2d44ba31352d9553ac27d60c3d32034a504620572929a63c1a0e4b (by decide +kernel)) (s 106 (k2 6 8 19 0xce88216291172e8521e6a43ce822e5021516889e816b519729667a0e9c009ba1ab8879e0d140fadcc545744a30c480521e711d34acb3ab52c64912d09e526373952078d4bd18bad95aedba1e35353c42d92ec47a791104904caaa350c70146bb6e994684894b57424f5f8018160934ad47368082ccad298783409892c9a46632e3060118090b35a22ba0ae4b (by decide +kernel)) (s 90 (k2 6 8 22 0xacd85a954ab10c1e667d128208d80a41a3194baca7a7058a0490ac988c36dd331c19c05880b440d56ac0f3e2e176a88841ee2cb02a94fc8a7504800d6a927a96b529804288460583341c985661d3363865324ac06c5241c021e897d3c2aa503086650244962c94c015be04f25e558fab022edca390c213c29331880943e4ae895c08782d42904365a93201107825834a424958525190d727e7019bd4fc85aa58d49760925c4ac5988d5243e08535490ff125d64c25393ea08d870a25841240008410c75a206053f43cb0d48882dc82d496894deabe302219c5b8328939258d192d58c2b (by decide +kernel)) (k2 6 9 23 0x196c8550a65c8dcadef9ca5086daa7ad6508b263b715a0659332c73342ad24f06046543302e15410155243ee980148012d2560cf8b5580a10f6f8572f1272e27e2908121a7c94aeb42e14e5d6127daf422e91ccae4b79a675af17451828e3449471cdac18e54f04cb7badc4142ad2b61f2e8229ca8d0f71807204a12b0c8021a3098948a14a0956c155732504c4cbf2c8a50c167172a64a2e9d4498861a167901c1e6f0167a30635c125686d1e433e2150190849968c16bed5a410b3263656b488b1e28c1d2a9e55e575839a2382c3678dc910afd02c32ca83c50f905b64c38e47e4861a56e0e9e8dc60536d20da58c05220a75b7c3605129a8c61950d68a34114758b12b270ae4e36d01e1b2090be0527a162531cc9f9a0f1daf47c0a630da3d30993cf1c44f9c2880a5824440364528e4f8af78d60b3012b7ca09648200a0440bbeb01fc6c8250220533baec6a98a314727214b5639ca8f2904e53935742c9a2d4a4286083216e50600470d85a0aec992bf09f2ed8e4528e4f809f975bc4aedee050b302b1ccd820520f062814665aa54fc1145dbbc9251028a789004e21597823904789a221cd47bc4f1c5a1ce99f59b4fa29e2cb26fce46b93496a419056c392fab (by decide +kernel))))) (s 106 (k2 6 8 20 0x26d6e68710b72f32ee59130295901c5b6061167b4e828cbb9a1d98f1369334e0c1e2576b4a900d83cf00bdec00656d525b2892098813638130c16333625a1968ce6442bc40ca209b64e08b1e6eb4340ab969fca183cd2bb3ec9780a790956f96ab32d2eb38521e62e751e3392c62d1b0d121501bc84e58e10a368938d5dd4b755adcee2d7a2f2e5ddd69382079e5615258172aa048b46e10e3fc9a8cb43a81637912f0148926989590620b1a6cd508861b30351817e544110c603cf12dc2024256261913b31481d68e1b805a792d0b (by decide +kernel)) (s 98 (k2 6 9 29 0x34c86ef2ca0b4749c8db2c661128270890153c3e13a15038a5b27849783a5665bc08e00c9919802c28d1c6192d5008f52500c680eb0791dfe13009a9caec8bcee464875373b814bc93c9971be1a51a296d94fa52a1558fe18025902b41e8cb2a44474ce7568e2d16893cace9c824009123800f43e412cf75a339bc7854142618b5648362ca0960e86c972a52db1b31c1d1294f71ac58d22873ba8e2085ab4c4a229e6b5c888018f0813983455e49245f16b89782a06d62393d482a5f63188f2b92c0b31a53856bd3708656b9d1a655842a94cb2a188b55262a0240192d918a392cc1640902a70828e790934ad4ab1051b2b61912282d16780ce0c60e445f400c789033c58583e8c20b6c9566b668ab4e4565a0ef3c24e5420a3053058e53c9a8cc52382ceac9749c0833c9012499590c7a28d0239546aec7893c844d00c84ac7049c3226e207510e5e578df770c565344495c3d2e582c788964f3c81d6f9472222d2cb1200f479cc4976c08248d3b0ca35a352cc48d369748445a37019e0a77b347949aa5d094a5a8d956905e54a345794b8c9291346f56580dcaa6b822170ce95e9f00c0195166dd292cd2a7e1c396b360735a732a023b1cad9229e34f4129643fcf00248f4c009f49044c9c2ec5e7781530a984be3861517a6754536a1da7c91c298d4c36e32b57f0696980588352f2b0292d0b (by decide +kernel)) (s 146 (k2 6 9 23 0x3ad951400600d1a3a591112be542624e4e9d6b28180c7207441255369b748aeac819487ba0506133f4a901006a941c0895d102b858d80b3012922037ca6669ea4ca6360b44325b0173e382e4c7620092902700958b26630d0b5190d818cd1754adc160268b262532a5e6712fada557c9cc0421d14605aa8b74e00b23cc5301b0ca8b606b5c2d194528709e0254555c7b0908e6445b92ea63d234d61d2c119704e655f24598256af3195022d40d6bc660252841f3619452eb07af075b266380a51156c33cc9c800c599931022803c28f39a163921ac7e5614eb82c9b845f902d0a63e0bcae80ac3167335794b4495e538dc9379a609c70744267b49bcd792708b82090abc9a6c601cc1601c51a0c12bc3227c020281268a5a200c5d8fabe5ca30d4bab0948a4310f029a127afb05c6a71b2c5a18f955861292cc2e1a1fb4db529a5c0b8e44ac49aa0cb164810934da1dbb47501c9744a25624a1957095a28dc2305589528918d63938baec9e6893a8c38cd114b09a055b56ba9c855b845029a2514b4ac86c9a1b57407e324294276fba5291e3a80f4ac16a941ee128e6d120dca821645ae501cd417424059d3070a9574a5794a14a0d07cc2f04acb1879ec194d0508064f92c8182d0ec69525940688bb2d490b518f3 (by decide +kernel)) (k2 6 9 20 0x21a7b4c762ca72e209458b252a215639822ee7c4abaa245b07baa20662cd186cb3865740de69a5c2dc12655918d410eb69d14855c291b3a251b240e29f20e945752588c0ff5c62932844b223801180cff4906c1658eae46970048318c11d05bdd19155895fee8302e38159edcbec151d391f6bdf3c1a86ee32f4ab085a86a9a4b2f2e115aa859e7492213da84e9213d414d2b2bc492493618f4b0740afb42482caee82691e245a430f961d64f961543128f954c76d1e09b8ea9504435dbe08b3ae5509215961ab52e175412cca82dc5160d33079d038bc9e590d362c86b01ab3e2970a0a43c4934165d02a5182d7065a36e87b39504a92324164f468ad14314b9c8d2167128c941562b0c9262b94fe15431c195d6dce1ca4f2e9c153777ac46058f3 (by decide +kernel)))))))) (s 121 (s 138 (s 134 (s 100 (k2 6 8 21 0x52f1d93016ab7fe3408534e026cd1c593490424b9c3d6434a22e91246b19246d0b8558e8038083488a42a20cad23210cd4c6a53361124586e740464c59a4c90340104e089aaac923210ceb21a7481c9344c0e18d5a361103b8d211d0af791ea09a8ac10e9f125e78d39654cf6e547269346c220d0e8c680e41295350d82287a59a4e80b4f8e0890239e7c945745a0dd228c80883dcaf2126938dc5665e024a2886c3 (by decide +kernel)) (s 95 (k2 6 7 16 0xcbc1383b6f9a00764bbed7d87491e0c00b52a300229d9d90869d65cd521c8a8074e34a12de3d07a19394538f3d6900a990aa4353c004a7894258e7c9f069470c88741da840eee54352fd380f955f5c72212af1c7d50fcbb9216c344a02a3263992e83b58e74094e064091d0c2b (by decide +kernel)) (s 105 (k2 6 8 21 0xd572b203ee95f8f98caddd43a2d48154094c76b918539900f90a50fd191ca83912988c54a6892d7d75303d66ad4929681a6dffe6a18251563979959d7eb4486abf69e81d033214968c290ebda0182b4e485b27cf91b4dcecd0128a72f1e7a00094f55ca880071e904a5e380ab2bccf85250d27a39020342d87d90626726fd1706bc320b0994543261c36147709e7b930c52f525e781450d15415117106235aedb34c2203251dc8eb34877ca820185669d00f5e09062c1ea41a9ae4813aa064a1845643 (by decide +kernel)) (k2 6 9 23 0x4acadc2d73a88abcab741761c29f09b21910adca1c0042dc915954be7c52800750ddfc14234087148cc89049360b2be58a7165e7c10562bc0050b3fc310b11b14ab68411f302d387e7bade75c191e802c9f9e94c16abc1ad1ae1d9f7ce69066741a01b852c16c35380568d852502a557a469e87c5a592c4d387db5870c42e46e42596419d4323bc793431b43421af14f42a27aad534596493291b9d4da7aaaa160c7aa2b9cda9ec30ec9aa1e3c59a760570c76a6d524e5beba1a31e525f0b1a4a4a0ec0194daa44955031a8062b2f32ea0f086856b682b08e1423156190550f24d391b0eb54d0ea6de6390897a07249635cb14c72149a8ccfbacf22d0f308779b3ca494505aab91032775ded5398d325160c6231221590c3af0629a0a4c1ec13d81e424c960c7090efa4431a66aec0aea23285ad3220cb5a7d019b34219d7207262c8e474a3e1eaad7d183258223918d3ac1840065ce94c1de5b6ca0a283955f015be09748b1e46582b0b442e38a3cdb7c3141ef3a01ba50959b56248a41e41709ac53bcb1d1581688c8679eb467d24c64fa13eb1eb6918b40cbac0700ad135f9400a2dc6cd5be24cd0f2aa0ba5de69f15d90021c0c0b (by decide +kernel))))) (s 140 (k2 6 9 21 0xa9b0a1bb9300050aa90a900d2d132b24c706c819c5a1a6cc067f9d382d35f031b7197d9291d68fafec6e759b0a11283249261a6b40ccd688995560040e015b56f473449945c6a06fc3d20de09ab80d150d3daaa22d062de57d100ce6a97bfc7019b44359dec9ef019d35496a0d42a2a83304959120e092494515e0038d21e5683303992ecdb7c07f5f468ce326c2e4d1d0d7daf4ad783aba9ab192d5060059496ecd150ac2d2c8379722b3899bbd09aa8a4bf566173c4d18e0b542323931f000ecc2a89c8c56b3069094316cd24b50fcd5b23d8846a00e4540bfc29158f9ba66e1449f20c0cd43f08b72361865159dd08ec1a07196d66f62e628380ce08b92bc4269bb24b5ad12a47a3660c5ccdd681559d20d2d2cf02ec3ad9864e682b58935e0ef6655416aa45be8ec19a57a4f1bc25e485045cd08a4a0fc2063438619980c167967ac735331f8e3fad06b53264b504bffcaf249e41c93f2b1a75aeb4836f534d3eb263720ac12e6d1e9f8037cf8a1a246a0aabc5aa721a4628306ce94c965ceb4fa2513586d21450700fc6a71bac5410938a21a666244188f324bfaa36590910f0a74e3dab04b6cb4868aa860a8eb6a1284d353c481a48d82fd91b6cb6bf49519824245a552eb6ac906b91a58d06a1f6280d5910352c9c6cb65fc5e431475b64b690289a6a790c7b28b7ac92d4afc5c221522a497315641a112eb39c1caf287284a8b1e3066eb6789315e25a4b7d64f486df69347d5fee2ab3406b8978de45332b2f5d104657b4241a218f3 (by decide +kernel)) (k2 6 9 24 0x729cf3fef5a9161f9a0159284cb6d667e6f3599bcdc2484218118f32623e4e086ae010cdc394140d310a898e168851566d1988d5af04e228498a81e44ab3373079496d6f5c34830b61e567c468b4a9c7d28f2c0cc451d5a2235f6cf275060f6826a6e5b279c31d489059df06ccd084c42d1b0d49aa154648f79af2a085c336a40723854c489c1ea9b1e9e923683de88d2c5d0260d37e6c3dce890010b90d92d134fcec2e6684381a1e64938437ee0fa72b6b7e6806828d09b3079a309499a3847bd4410f6b51299d4736a17c868207988da5323a72aa2a7bb52ba922b28680089354078278e69609928ab2004331a2441e4afd95150c0145bf3e10ad47a926250b600526664a4cd86e4d1865d16b84165672cbc838e2ea281d02066df2b310511cbcc60692595314a9d2e824faf2324120d82c1b5951cd18931673b221b3cf11cbcd942073b544b2322d36262699b2485aafc6700c1c6798adab72328711982574792135119c33cc518cd3229224bc223d32b0387230c07ca75cf2745435917067ed5a42a1d283346c72f9a179740e0d6e40197295c8b474e31a64cf9380e904ce0acd382dad7c5390b874f474d2cc64394b8eb97af149e834d46a5631673e1ea99c89238031c7a69e0c50d59092d99bb344b8052e352c707123a4829973c612b589649da358714bc84aca4b5caf24094566bc3626adc99374f3e390cd0660b247c8af248c0564cbbe64a2906eb4c86c72b1b65436180119ad90060446ad09a2b922a01dfc1a9284cc2b (by decide +kernel)))) (s 134 (s 105 (k2 6 8 25 0xfcbd308e84943a92098ff42475e97a74a74fb3f43c5a9140ea68041534a40e1902f90b815991fc14b57ccf6e12887f2d3d19382cc0adeae0349b043c30f4a4a243b0eeb11fe6180cba32446f92e195f1ea0f3639182668f54e8f984e4353525bed807c4a2cd0a7aa2ee98edc3a41c56434c9b41350131b9d084996a5d913cd0f2829152d41e18ce8c3acc53d0988017a41675956c963a160a642e513956e4084494064da0e3943392e4992048d3c92151391972b412bd9149e8c1d0104f937a3941216c3f514c2002b0cf7c805c04a53d3b0924075a8e06c93770055a03d503065d92a7e18d387100011ed2881b978260b5493e1a41a2457e864fa0a622e62435259d60e90cffc8e541128344c96018643 (by decide +kernel)) (s 129 (k2 6 9 22 0x1e3628c885d9002334a131c6f6d12600a3b4d8500009cb7423ab08b97c2a5842c29d9e0dbac6565e48547322223b1b15d834850d110096485c07387a900dd9dabd78f29aaaa28a51c234429184567d5851d96ee64828854a046001727d09dcb84aa1d4968ac3210d41d76b6a60e94683c90872043a01e923335a085b4c238db1a70028da81ba14182bfe94848a885c375c28add997302cd215a4ac06012c91b997a418643ad0ac51df314042dbe5243e0a7cb2b327b9120a3be89076046f901acdea6d12e22156722b2ae833409d10726588907544a3eda3dd8ba929442a65a940d1a59ece5d070d6e8c4941d7f4008789f1588cbed8481b84927923240730114c3818a58fa0e957486a686887ecad597438930e87d5891a0e8f8004645d5a8a5131fe8896068f9b2621b18e246401973f205d4f9923d31f40d06bb8b56590e450e00348e75a960349f1104fd4034924200136b0ac9b0ec7683a439f22b87fbdd6353a52e298e55bf3 (by decide +kernel)) (k2 6 9 20 0x18d8a26e48ea1bbd020c0c361f133f344b62011508d48b26cbbd29414899b25221a83acd4769568cd840c68569f0c9ab4363d2b86258c27920fc12801b875bf375639d5853f2d1cc25209b8442ade89992d13f016a5240f36004dca33d4a5168b34efea02d069df44047e6743cd1186334efeaaaf244bd0c874326193379a3dc0864060137d63518619f094466f5956004b1489dddf344bee80c874000b3e584478944025b072c5f630b0e003f311e280da3280caddc0ba3313dc8180b7464f0d446e61ca45a81780c34a1d133a2078396d724680ce075b2985e3d119816a3b5620a44a930f1282e1d969a632e68e2e519168545cc098168f0f4f1fa8c00723a96fb474fd641b0b8a5cc38d36e030268fd049487c5ae0646a64cd130415b4c92bc60afbb4e40401d82e7a5bb3c1da5000f5c2a1bcc0e2062b468614e0114660696709181e195a42778b411d8e9addccba8c50b0b4ce28e07759ac137703dc656c1c99360023ab37970c802194385d64391a1f9c2995d6b0c23772e044b1e32a1708f8441a25b65547cc22250f26e4c3266eaf45a2670a512267d6e4f35126105062c8682543e0c3b1be1294720a4d2466a58ad2a752f8c2c2d0c853650585c10680d2104284d702e605d28d772eaf14be0078154cb19b87f035c3266ecd0b (by decide +kernel)))) (s 98 (k2 6 9 21 0x1da745e586a6a7ea1997f5772d8d5a28cd27cc32b12392b319f8130187466625a18f5a79267ef757a68c1919f2728678b2ca80b39ba49c29a7482e446af2f25ba3b5f1819628b8d5f2ed70ea20cced9c6668b8c433ed019e29598671221ea74f6c0a214a59e1b5465cbc6400995ed7ab5d5a8f595b31196ca0438e0435020d1785dcf6c50bbb57d53463b251e4d5619c84d78c1f5bac5f65e70ac2501a76d6bda8a9b6312c829af52de8c80859f164ac6a57efa6bc098515d0ba31d8ed6f860a6e2d833d01dde30b919b0afa67e05cc800c0b92e95c313c5f2480e5465e1e0eabab4c918b22a7004490a5467e0245492cc96a54126138214069822482b197302f3883487860046af97892d987e964d559e4900849a995e03d6dbacaa56e3712764a46b1c02010d3d1aa892efd27180cbd481757a4815ed22201ec1514b46552aa30295b315ea2a6e101a6a6fba8b05c31a0db1230490c2020d0b84461e5725b28115048b99c1a10566ab930f86d5d24f3d521ea801cc6b9a1632ae02ba96037b10b805847a01fa7876b431a64cd0b (by decide +kernel)) (s 106 (k2 6 8 23 0x31360df27b3782710b0208c77a0a2678514d4008681574d02aed48804519de479ecf3d05510d099542a2219a507e03ccaffa718365f103783504528ab2415798e1aaa464b23afb2d580a5b598d8cc8ca0c03d681e1cdaa9a623044190055507a75a7460bbd5110c8f59cc12eebcdd7c0f0d80cc18aec94725ca80121708605d240033c5059a3c216b42486861462a006b904cbae96c978100cb650b3ca755d3a0c6a432f5208741a82ce6f506b81913370559ac0b630d490b (by decide +kernel)) (k2 6 9 26 0x1d6ab0aa680fd13eaa11c8523243ec608a01ba9327518265a9308337008836aab7114aa71b61f66742d8cf9c71640a6564e1886990ec12d120264e0a4dde42b201777a4b0196525901a28f53540269278d6ad064d00921449f44e1375f583fdceaeb5924faa0220c12e3118173360a06d3c7534b80d1031cb8f597c32c88e8443e682559acd0be66b7141258d43086c5650a878543c13863318a2bb0e00b353e3d2cac355ad0d5e515b6b245687ccf87a23b3159234ac86911ef306576141ac005aa72ca1e41593e82120a039108aecb62716990acee3d071c6e0eb6d6da265787dad08991db156da8bf9f5431e6c0b6cd5a0cd5a8c50519270e23c0d1e941d168bc90420b70558170bd20848358d51115863c50060d146b4b0e3eac80f85c1cdcaf81f3ab42f463cc2872cde2992218e84f404db1237c28dc0166b028f5454a22245348468b7d820a1884cdc56a86a45a9564b8d1239fcfe8cac2892c0b058a45639c252208253f45d1931456005522d18f744005a0ab5582a22000af1a98d4684d5257b1004a7d588a266e3ab6da47264000c41c88ec60703909aa514e0867cc159624132f7064e514a4a375127a3310fea0f046c3c47887a95ac708e652009e042892ec4aa8266d58521a6e00be4b80660049122848aa4f11991cd11f493dc610915002120a07021856d5db3 (by decide +kernel)))))) (s 119 (s 130 (s 129 (k2 6 9 24 0xf36c9c8a825ec2a29afc8a653506b55c13f92a6b971a06c4dafd4c01b9096811f94711995dcd00bdc4517977255cb0f0a21e242ca2200454b5603407dca5aeb6b9348520078da6d434f4b13f547bd6d0a9c998878908da6dd228431233cad86a9d2a21a49dd254f0e4cc2a87e859141c2ad2d9254a6781a0e10ff3459d5e7c45394f2893b8d3effcc5610720854836e699f1a542cf219005bec3695451f8e4992a66490b5b4cc3d62324f92082127c8068cf575865217bc4d827f4b4d58178b34008b69e9d20209c0684316b0818c5a00046ac8b2b9502ff46045cc8893192582533315b8ba5df3e8c2a9ab721192f52b4f0a705a7a0cb90d9b4d21618a2d8b5245e8918560a57ac8c6b248c90a116d4c5ae43434112006a35051705e98b35220d9f41401b11d43f494e4002b8ad2d3384722e080a62c5f4d2cb2200634218a8570240fa48c639171942801008fa0bd8b4b6af328146acf0a8632a221a665448b2c069f145939685bb3a5ab4d53ddd9952104662945a5648239a397a5313b2df5d73cf7340f5ccd923b0f22cec972b54515b2957435796f969479511520d0b94cf7627e67912c22a4a5cd1272c9947515a00acd68a52fcd13f5e59454e44074c830d5817d5a645ba0563f04bcabd34a8a4ca0f4fd0448c2bee076e2569071c958ecd38e348b0da9c41a0ab64c5604da6bcd8a2a566ab44834d55e9a4b4fe1914017500d29a6bf14780ef156441f4da25d1eb46437da5404003881c9a3cb7c9105686225462b095588c4a8ad0f59537e5170db (by decide +kernel)) (k2 6 9 21 0x299bc568bc5a290a219916aa8a20820e9d855acd360128603449b15a4d72e202d0a368b3c815373600c68e3e149b21a4d78a8d7bc0b2f32f2b241c515e8b186403318b4208e7102d9706675645ccdd1f49cb7d643537a266b3224e058c698b90d1c6ecce6b8765a5833286f16a1d8eb409447a21e97af2d28630d43b139a0e1b0d24de5c585969075eec22dd30ce0a0293454d0ec1a655a162a026f208b84be01d19ac8332b77c096b8206ac1ab8b17a563f3a9221b735a4652ae421b09c09226b69a82bfc9974e48e2d18535e148342451b14b0643e09f8a431697d5d1715b29d268d82751e4cc018a41069406600f5a2370ecd1344e3ab356645e00e8159240711d26a1b6458aeb0c9191c418b0e1466918117178a046281a3510323b3c74bbd0a7f60d4c825a36a6a8be01592d9a61a17c8ea089ad1147e7151799a28ad025f5655a576b34cc5054e1269d1c8033308a84639121a797e3f4838567fc886d9caad4aa01508353c263b8d205129a2a664811e84665664f59d32528e952949c13c710591070744590d82f270e4ca7a1d69f800d1834b5d5c63506923122a283a9add9ca8b086df34541a1d1165fedccbe904f056a268faa2a70014855151173400477981298a2a4e7a5d29c09350d255c11556835288a8b11a24615c672f39a00689c223638321255b05378c6ca6651391fe514286c523338a00d424299ac4605d73 (by decide +kernel))) (s 134 (s 100 (k2 6 8 21 0x48d7a6938e2321718fd06c3ac67084af04e54f2be714df6521c9c58e5aaf8217caabc0efd2eacdadcea7a695d4307860e8c37a2adcb54af7a350c9f44b50303e2f2eb121a38721198d3bf19846a0337fe4736545040716ac675d5b652bed2d1935860ea6f1115a4c37a2238721678345fcf522fd145924e90319226b4ac92d4d214e137a31ce88f2032ea0cc25d6e886c3a408b3cb207311825c13c87afa4e70cb1c9f535e865023e31780d64915e4254534c72ac13a7ed473d82487900c7afa702ce4b (by decide +kernel)) (s 135 (k2 6 8 23 0x2f3e30b42093c79c57971bd11543b14829181cc36a7278047242434bd127c280de869e2d004065d39de882b9fc00a08b2e621cf35b7901b0c39d319a226b8089ba50eb23c409ca4346687649f80e80355108b556e9f95721894baea51a0013589619023d684e09042104d14b9775b405751d09381d3894bc0ecd2b1cd9ae66942020a1ddd5a583471f33a149a5bcc1ac81991d82a3c72eeb9c852d3aa43b75a223010f5c05718645a1121eab980f5221c6690640d021d639d10c72571e8bbdd08c29d7ab9cc8ce8008bb1aaa9682add470145666478945a7aae012f7326811b928dae29d5698e129f71eba8c387b9a349823314a10902801497b8e78b461a6c05014557321a45c8e8b (by decide +kernel)) (s 140 (k2 6 9 28 0x76982acac864fbcfdf8305a25d137711d885eac0b7d222561025aa3bc891092321851343cc0809130ff7d914a490590908e067b60a46552bac905c3045c1d60e638100628ec39197b40b7eace1c4e153c9128323c4193694177164a442883f67fba73ebc8b9c32eb12948959e725a7001e1d4885e6bf0b3c938e41ccbf1cc8b369a03824c212b217341829051a0dde7d2d1400ff25575c9675a6dd100859e2c41f95629358f57c06193cbc0f34194555416aa0b3c45dd6e90107e0f85e5418aa25566b1419ea43ae182a404181e735991e70cab2551c00454d55190976b99e0aa02070bacebb18a402d0a4b9fd09ec5162901c0efaaa272eb9fac8aee7514040e202a3153313a329be55f9695dfb860390b6452926138a396970620255689b3c0432390299051464a2cf84964a2c93e53836220033cb95168cc96f0eab21d3 (by decide +kernel)) (k2 6 9 18 0x1298ae0a1d82aec323100d13e19208c85ba88dac524b4be4300eecd96d6dd6038bc1ee56924a0933a993d14370a967b564338bc22e8561d08b3de066f0ed6dbfe7163d345f006a5c557345fbd8bf2e059f12277d53161f88829211e5c705a0d9271f5c5541ceb365dad0610b5bd43c92b2e16e1f1265a505ddf4c0aea927075b171156ea77d56304629b7ba08c2193b3f4d53d3e20780042ed680ae66b7183cc2124244eec0085a96c58d50b039f558f126489ac4ac866b37988b4890f8ac026b046d315027108c1c11adaee1c8a62c48455d1924be219bb58cd615ea2b9c38b0709c38b3f1da41875c4a5a7b4990eac93c36111d8424b3561a0d86092471316032cc2501d78cea16ed9d38924be8b4ecc46e44fc5292a793b302735da58150898c1e70aa10a1ead74573b189703 (by decide +kernel))))) (s 138 (s 140 (k2 6 9 21 0x2f2345a39ca984404ad4485599cd15714034693be012164e75844800306e14599182f0da662d634204b448e0d19975c968b448d15882cc7b242ad510b2c4972344b02e86a88c17059e12e4c0d14725a5266939584bccc49f6115383421455545f46a991a38655b56f5ea0dc164835ec45aa30112f9002b86b9296d0d111eb019951127c6624be0aaa5854527b33142b2fe195689324ae123d08cfd4696f45aaa9c57e92510d7d78b641514627c7d14116c6945db85915a54504534342cde95709cb4ca70c8b37e844aa11616001a0666eb55995f401b9481998d28bfada6aa59840c9b92875a2161072fcdf1ab0182d5614d332888312e4bbcdee40bddc904de22dfbe0857a19bcc19cd5e106e42c134356e3444b9ab2c93f40aaa402e66d2e2070ccfef9a4ae174d11121e4bd099c127e9f0cf15901b955b866735992a0565588c769093c15408823055d95a911408ca72c1893148430d32044324995a738282bdca4928d9e31dbc4bc1a928612f01084a3c1578ad1c1d10b2c8b95b2e29aeb3043412250328b75c241383529430af55b2e8816a5624b18f3 (by decide +kernel)) (k2 6 9 25 0xbc9b0005f541e71365d9d9f9469e27629027c9c5df8582b2ac13f4941e58eb3a239c318448263c02b19a57cdee22b82d3b3b069b20f345f232767ab103729a0de783cd4157c58ab07bd69c215efe159f92ce9044500aa8c3a5a9a301a3262e055f17fb4b925642149ca3571b841188076318b4ecc936380572312ed6913907945e196e920d1e4091ef3cb6cdc10c359a651c41a0a6acd61fca24e40bcd75b0b1052f4025298f3467166aa0eb4191d998d3be4e238680acab4ad1449c799083044921eedcb00992c3b325a6c9a01a178b8b84e01b982af8f19b7cfa318c2ad216b001e4f5265ea4944a14d074350a656ac821e681eb5cbe5a80c3a2b38aaf28c9414b21b06879b0e8ad488498c3938aa210ccbd0b1cb9417d2d0f601f911a018392d21779903d70411caaa44f824183ad3d449624e1d9b333570559545c0eaa9216b8f2522cb495453c1e371862ab520588046b70c6af055b85492acc57c50500657e5a51cd868b71dfe5920accb4cc16157c78331104c468520689c68d48e6b0d857829f5459800b521408d9262e1e4e5c2f8b255f0a03b145c5a17ca546c6241b42b204a4f4ab201b2fd715f2c854a4b25a33b96d0062c2124ab1bb3b5a4bb0acf3cad4f184816625452792b062c2466093d4997f03ac511b8d055a2b46585ea75a04157630adab (by decide +kernel))) (s 132 (k2 6 9 23 0x3d758d432e2dc49d4e1a49537c89582d2a2f55c6737a8c555914290225ce305b902231290b661031a65c23502894161861c24603f596f152a24327480b222d99926caa804d6a30cce7a8a465d5a55870cb2455aa1efaccddca3657e0c86ac3f014f97565243a033c2529dcb83a90c86b84ab222ec0d016499252123f38581a30feba4dab04a5abf7b1c13875bafc0c69444963814b0b9c12963425655caba783335cc938090680caa016a3955e608659395803d4a56c3968624ad9845f163cc548552d0315807d6e451ab0ab5c551d60bb055ca64f82d5bbe4828276232a2ea976c9593119702afabd1aa55923a8d6b0c090028e1980f8c61959053a8c8944365fef71ab341eaf62327034a2ea55a34218102954caf126a6c896c32cb000c80b3552be586c124151e405861cb8601db6366590051f16d5e678116263093834ea3215765619678c5bb74a790ce2f28294dd1920bef623a60ec8070b64c467f5b26275c0e0c70321b042e0934ec4c007636ac125c03cd28b39ab03215695bb3 (by decide +kernel)) (k2 6 9 25 0x2564fc0597e65e24720f129ab3a69e59156a9460cc2bc58030e496acbc922ce4b125908252332211a444b50117568c4bf8b85c30c0a5d527b37b0991a2324f66587248d1a674ee4c0009153aa4f1a357c4299a0e32b575582acc8959d1d9e67122514a2eb41c1e71ea599011f315e1c9299aaf4830796705aaebcd21155873070872089c4adc356a9aa0d082839a449a5103ab55c21136b8400659c68a079e2a8f3d51ad32042955e080c22328a6958c389c51d5b2dd186a09033a88b2f8cf0b182d80a31e7838294d50aa5756cc41b8e2f144a185422717051558e29908020b1e846bd030a8a3f1e0c97692b46655890934cc02df69c6507216a83855dd3ada3dcb03a5c39071abba7cf5050930432ba0a55086449c24e1593560eef448cd5351fd63cc46cafd253d76470752ae9754e60624d811c1b14a8819b25eb11801dad7b0dba1265fa228f4e420b379a682107a582f974db7d7c6bd3804522e40aa5d0d09019a0900316708377a4a021914dde0900150b3ca2948c929798cdacd041201c281b408206378c780ddeb2b51a3392c0b (by decide +kernel)))))) (s 127 (s 134 (s 105 (s 133 (k2 6 7 16 0x33384c45b44a0a68c31fb8445b699e7b920a6a1875f8d5174521e6c4830daa494263d727cb1e5561373461b498650534c4c2ae653479c962fe6c2aa569def50cd23155a34dbe540986415a30ab9dd6236698904a1f85b62ba815f8ac0e6308babcb4192dd3d827cb730dc7e68f8b (by decide +kernel)) (k2 6 9 21 0x6e436cf20987cbf5759a6b1eeb50d89a5e11d176807cb11e8e5fcd24ad1438242f8846c1ec46cc2a6716373a08d6bd33a7168f97e6a73fae64f3cfbada24bf51e7b0980b44a6bc30f890b05bc4c41ce2b847bb00af669f84f0c5f41c45c878c95a70871b3b5c574345f2e755c255630020d399ad72d2ea01aa00c9e382da6d0c631311e07517eb05e2e19b544a07459d9a0f73679088651281872618e54944ba6d613e1b40c3d6336878e5d906789918037daf1804a639da32d477592b00a110082954eb01b963830dbe8c2f25a0edf19300a86b3718a7e8011c32e3c0947b931aae0ab5dec3027ac521c321e45551870f4947e37187d61624a75d62304993908884040246a9014d7d433cae339046f37c483202f88bd87acd5b8d3c3239181e6f5c16536f75cede63200879744a39086cd78b07d7e42ba456b4d89d73d9a27b8f2a5d645098b47452cd6cb735be5f31174878147a62225508e6792d2e990d51e4a5e8d174f9a1df759b83c62e24194d7c94d5e63c41e86292f1522d1d0993c3af1b94be470cf27aae62a94838b56ad790ac1297d5a168b075aebf54ab6107f253eca90af14ef18f7f20aec950e889f275052969675e26280cc26af832674ea118ed9a291586465c26953da0f710747451d031aa283d1d189cbbac8b (by decide +kernel))) (s 129 (k2 6 9 23 0x44d0cd71d9a85255a4009a92075f9669d76532ebd0f960044709c946ecd52a011879f75a33d5a39910ba9d9136297be8b1de62814429a51d50e7428724d3b00809c2c062a2395ebc6040ade0b26aa88ad68d168a5ca87dd3ca6ab98af939279d4c1d97580c4b25ab402dcf9f5cdd90b54ba4dce5ee64724b00fe16b9b340528b175a56ca8cae79f75bb2446414a3aaeb71b148ef3e02b09db90356186d7219012f356e2205182101254e7c2518004664147a48b4c793a833244ef14ec42f1e905346f246cd0e8c032ef225ad30b585a28603444630cab8dc0a6134886b4ca6dde52afd2442ba8a89aec0251f52a1d83c22e982c2a924adceb262c30bc68a8ea1e11775c5273d1234a98b41ea7e9869103e3b2989c49b4cc2d1a8924538c36dfe023b298f495ab4f0a7a7311a04767d016c4035e8dc1678d1a158e06035d235b00e5cd7a720045d4b4658af4b851bb1273e9c9a26a1d0dcfa628e5d323d84ad7a4e79ef460041584e5158137dbbc0aa24f00a6a28c4add1fd393b3e530a04017d27aea01aac62fa3e090700b0a21f33cdab44392d317587308f8acd5bbc083416273902705003b5c9c8c97269602d3a7d88a5f0693400c2f311d50cd2a18c22f72a621a21813e6e1091e7e6b97f341ed71a9e3d6c345b83520d91454cca1d5914164872001198d5020d202b1c0d11006dd316433af44a986389c78f555fb6c00138f1e9c55105e7a2b9e2f5456107399bf3 (by decide +kernel)) (s 135 (k2 6 9 22 0x3f2ece21a53e92b4bad18cb6bf7d0774e7157365a1490f421c1d0842dd9b5cd66f453b4872047641f758a73d1010e57592dd70a57099a7a51c604a0cb55118f891ed730e9492bc64da4639696aa94d450c86a33b9ac4241b442086966ed2d145029d75c2d83e989c71810f322f5540f2df290289c73fa8d5338b41664216120b4551dd78a1010d3d3d6f9f74539cfbc7a1d069485442d4eb30232c95eab88420e8043cc2845a6d0252f3eb8134a7ff57ffadcf48e190d3d78a64b2eb0221228d73179843cfe21295738be9bf5dc963d1695c6ca96849ce86aaf48b40a46fc0a606c1dbd5c58ed027152a16c206d93a57301d8c55041730086b60ab9b4f1ee7ce4452201045de60ab8941e08ea89afce5843c5bdaec0214e91bf059d5b9dbeb84371c4d3bd48441494c66cd0628c79b78889b8c224a753c08023a1a7659d5e399c5c8e87a952425457009ab548048a113b32be81187b5c256894220cd739180d0a6b (by decide +kernel)) (k2 6 9 21 0xd93cf11567cbfc69b27138cd6a84016c2b72ad003c7a7820448212c54ef1eca4c0d9a4d4c65551d28aaf58045d993325a02ab89f9cd3a618e4d13457c55823cc003e065e90464f035c297c458202f24a116e93a309a53d28040312cb363b48af365d005e4011143b13bdc6ba38de9c4036c659c27a15f0f95568bc4a3c88bb5a6cc63001c1096c4152147bcd57e04ac0170334855df14442c9959c084bc0d3d2724a55065b8ecb3e9552508b6ca50593c73910148d2f00326613498c31c2da604cd2bbcefb1b91f355c312ef1ee44aadd2f4019a88039526b7e75cf932c31be7b1c44e2dc801011c9a656e20fcc200358a880250014be4814941100820c84b754a6120fa00142227c906b8b91d2d5e148e2b169a4648dd284cc8b760660e22b729f93558534b9245bcd01d8ed2acbe012294c038f22a6b42fd4ea8e011526b039d86e55087e40123e733 (by decide +kernel))))) (s 138 (s 94 (k2 6 8 19 0x12b24436fb0a1aa44ae9050e861cb02d2694b8820fcce6a313982c1cd93c8ac602a7a3948a78c5020ac98c2ab00bf34668d2c36c9053469114d58408cc074d96a09e591990534437ac55a81bcadf23359b03134261a178563902aaae1aa623308250a50b0929a8c39ac164126da1f70a2514f0440ab3341289483f192c1315e6b21f7401348330ea69b822de6a52861251158f8bc48d1c63b46069a5fd4d76dac4367801b55b903301bf4549125e7da01b15f40cdaaaf5935dab3a09b01eb48eac77fdd21f1935fbde10c0b (by decide +kernel)) (s 98 (k2 6 8 19 0xc56141eb92610784c45792b0de0cd918c1af832085b4c403661e4e9c52274221904186a6cd0a61158c93dc6402069a14d78f8c24a3a73116462a44f0dc418c32b8cb514e1ab124285a82fde28708ef368873405a6d906c667259ab14f0e905c44c22da6a05e607100c21737526571c4a12bc579c584c0d8d5cb6c0f6856411308065b40257168c2f1b564bb42b63835e8f1463c20c24a519d11133cc9523894838ffa8a429255364505356458b7ca6b33230181763 (by decide +kernel)) (s 140 (k2 6 9 23 0x1ed5a22453d292805152010138d6c5ce8454906af04d32c25c3d2b089b69127268c600188dabebaad28a994c8d68718884e328c90acd3bd792d0c9c62440b2f42036d566441cf43afd158892a419bd551566942e28e109ac69f24c332894779b442669ea2e7188007226a71e14178129521fc13b555693516db60e6b482c213b5213b1ead308c456597a6269e2751b5c535a0da6a0df6110516863492bca6a95c60047b368b87128e9b9236500158aed20c23bfb22b5cb055280e4930b78b484c46aca5225a66fa4f22d240500c06954881833d52231ecde2d1cd00fc11bd2b086e90a09f6a384a2c0192c0f669569489afe3504be0c68b4073086d5c970fd7e7a8b50545cb6dcec282418338a3bdeaa908368b706fe45241fd860541b80fc5535763 (by decide +kernel)) (k2 6 9 23 0x2a6c904c4c0e45b64909809a856e20bbef85504c49ab0547e627da66133728c661314732475955a84dafb234c25026211299528aa3d1ed8245492174e1055a4493f0310e9543135d9b19acd00df9f31136ed588d87b9e63d616faaca0b0749a31b006941ca2a08011082d152324a52d5cf77183329af43461a7d55083cd22681067cd510784c3b343eaeb3a55213c5aaaa146d003b08a24db952eb0ac68b54aadab11f27434d604c52d3daa79bd20d316398c099a7ba51814d9a45cd6041b80ef26660e9ca499a1ab7278bd1d1784c8ae4789ad6aecf8341955809a4489da989691342465484d8985629f085278e46542168e69f35584c44494794a729be000ef41888a46e94506e94df9a366426a8c44ae40c331f9359f314c2895179e48d968557ed1c52ed06e14c47e4d674c868029cb45497c28b75044a54099bf01718c4aa3e009e79608af0d358f9e455c642066d36084cd1b57638c909a6205f04f27ca918bd849929a0f8b (by decide +kernel))))) (s 130 (k2 6 9 23 0x10d460e4090b8d61311d2c73a00734048f6828dceae3da6811abc2309834915405e8c1da6a9c7e35aadb6d397a2216065a82af1a473aa69abc1002e4b21b739689c82f285860d7834eb08acf002049f63a8387402d36d6ef105c698b45b6ba2f30b2cc73a97927b8ed33cc23d10d09d28c6661e842a16e2c71645c93a48928fa4bc89a901889c71ca14254ce3f6909c4dec40422060f44646f55faebd79c5b8d0ab709c056ca04d961b3cd1857f37174118342b1b2db67c9b368406feaee8e3748b4414c5e386ab3a704940d393444471a82b324523ab5610809cc489daa96f56a084931202e4b166e981c5a9fad236552217845b54642feab2111d1699b10684e868d3a442330a42f3888bb0859a5a85920688af3d7c8ba355578a547a6916861aae9631a20d9bc288aab7823c1a2d407421837c941061dd6c5aa350e7cb1b1b1a84641401723748d46911a35a90c02b1c813cd42c251a1c840e88391abf4e3d8c2428affab384e982d0e984a1088a29ca5abeae4b8ac36884aea30840b798e944620171526290beac2a4fd710525763717b749697a623d20684228689217d20da6a4d6e51b7c6fb64ff537a1315cd71a365ea622140c07836c9e6b778a22060d0ace45a2b1550e9b522286b6dae9f71cb8d51116d11066bb7c8acf9d08024ad9015e8fa955408de4ad60d5910df210bfce03e07101cd01b5224bd138579aab570bd04b08f81c5efa46a5631002181725bb3 (by decide +kernel)) (s 146 (k2 6 9 26 0x11acb41b8f20885515607d6e8a9a49ac20e4c4a51287b3ce441a29c8353cd6a121afb2bc617faaf32312debf3f1a8e6a0f086898ec2576313f1a9283c1a6142aed6cd60aa5341401141901a2a9ab4a52c01aaddac0a29037603cec6ca04dc3250a54aa106145734eaea036667b64e02af4a233fca95d7e887c13fb377b376a0526a80afb281f2ef12d0756342a579f00b1e619b1bb08b42c9408d5290134cc049f16809349a0045bb04bb04b55844ebc688cf0736f6e900789a66493767a48c03e59d19e059ccd26330ab221265a046aaac76cd0af330e88fd209388cd880a31e605dd22b068353883189450caec5af014941ae813943007495d2917590333ea28ec51d7cd7b912ba85add7475e49c126e7aff26a8257bad2380ccead43b08bb9a55bd98c8a290d6d01e696ab70542956941291f0174a8e02e9829453e98bead1526ae14aa08f8a47582529d8ef6c13ce579b2b314eb0837301c9050ee69f2b75372a410aed5d624458f37095c2a0062fd50c9afcc5acde444041541484f8d954d0600140552418a0640b543140c80b51f570ed55787aff524c94acea5242f69160ad255a9017334ab6828a534c8bba1b2d29443d0c53b22840d321a50066a50376a840d2ad4a0016a31e64a14325e3f1481514079c500025ab61a13 (by decide +kernel)) (k2 6 9 23 0x6ad70e5d0884a106a0dbfdef0e8358443c90bec51a4de404a208b6c9758f984436946924b3a297ab2379549c264142a138ac150194d7c24ad238b182c88a000269fd4a24fb184e05982e92cf57e8549e3822618d0ab1b8b5ec10a992ff61c71d4c20205213aa2ac0b754a421a9e4d043536d1245662d20289a586a2125e04a25a4b48b4e3106b021605dd115c90574a4a70f8952524fa5242daa690a85c3885b503c8cc82b16360784e0d609a518af9280d11f0246f36826a8d24092c1707622ba59659026d8a00c7a7846b4e9a977990a1b8e345b608a6bf80c43cab45aaeaa8b34e408c1335e2bce3480a36ad2691556f1c293150d70a5546292e088605e8c799ac520fbf6846c91c552243e898620057e34749903ca22d0a80217192087852f046bd028011ed46986753455eb4fa6a8ac598312700a8a3856bd3a68d39f4e08b01ba4c0d43219011e806c1347e4a392719f0e5a45a1ad5e7f515c970904ad549814d43b60e3521ab68799ad0da1a669da6635610510aadc42e9438d2083c5a352f392cab02d19d652a6b01d2171817bc15d331abfbef24c91a54cc8a38e6a439347f910e00094d22e9fc995e9d5075a00c49c96bc431122e6999833a529f1e9a7f2b3b84af5380c2883c51d2282b408078a566a6c6a169abfbe6826a8c28a330e6f822009404dc9a6c9ce984d008028682c726ae32dc30c5bcaa4d1110c86b8f4725817ca57d9309d5b854be5064b120d1d6e92d881944cb7be3168ec6453485bb3 (by decide +kernel)))))) (s 129 (s 98 (k2 6 9 20 0x15027a6a17041b3a8b69ad62530a766c3a78b0066e4044cf5054e6b849b98940cea5614e5afd798998e2d5f36b61c021f2ea42bb935e9ca6744baae2662863a8e8a5a0b5963d45341d0c20eac1c335ca6db7967956ad40a129514b10c309b4a2dd2beb29894b8e10c6be52552d8bb80494b5e9cb66619324c3d3107d4c4ed3ec4e231968d60d1c865621d1196ce974230e95921eab99a7a86919ccccf3352b71b2629a1334cc493cc17420a695e90043a396f2ff703418747243cb3eaa4c86a5173a5d19dc68a7ccaa6ea51c1a9e10c0bd2f112ae10026f752c22260dab1ae5547a56531962877a3710e4242e642801f6c72528100f620aec69a682d604c2d4b020d36a556ec0e5e48035898e2b1b8b7c8d605013eab4953096f226136979a32887ccc8b (by decide +kernel)) (s 138 (k2 6 8 20 0xc4833e985c4ef44ae2b434abfab4c4f84708110a90b1cd66faaa2e5d27741a398e9a22a170c626eb0407a1008df2f4c14a8f4bbc01d119bd7048da349def8442a22de6560303dc13798e8f462c22ade654aa87ac1a51868208e4cf6cd30e77a5296af377154e9fbe41122d52d654c27492e073051697df852082d2b34cb928bad16872f9a4b45495ba87141462e0373e6155181dabc28da5f7cd3f62a5a814c2aaf610c06f975322510709cdcb0869888311aedd1c166a830e55432f66d491c79615d6eae141b0280dd0788cd152e7030611f01980e423324d5351ce24347c41c30b02b268740c203cc0b (by decide +kernel)) (s 130 (k2 6 8 18 0x35d2d4852885844da21a4c3b64a544f3cb81065b3cee30c6b9dac45494fb52905b18986e4e0949e13df0b045328f6e12b08473d522855ad877710f5ccdc22197c913982ab490beaf15b8f5c0085c1044c302021a4b546ac59a54ed410e8aac235629730a98dc9e20826e4f015615d2485b672757a49688a301bc296b7322ca68706bab0ab490e49ccd82233b82b67b061c3e06d5ac2e8814d369985c009b41c21e56034596fac7566ee690d07083d1c9e415490205552109dc96d9070d132ac0b (by decide +kernel)) (k2 6 9 24 0x12b63994993a90178042fa5262d43ab539f84708befcbe14aa78a5748b779909214c034a33ae10aa47b4ef72aaba50232b22d1413844500f9c2ff5f32b503443fac0b1e7411646a165621ef02624aa9ff57597c71098743696b9dc8044268073615068599116d2a5f1333cc4f80ab6ebaa94c4c100c55482a857db8242111702a8c6915742843cacc9a6d229e10f1bf7a1472001720065b4397cde2505058c52b6ab090307d721c754d36c1269a429c4b87731089a52971f04213ec1142a2232e1696a50caeb480a7495abaf1a95cd2f802294912602ada1016007e623478152120194502b4261f568f5ff927cfc1cea9634c316e9b5686aa997a14d3b6adec1c8825235a96644385ba0ce2c3645028e71a53ca994854916694b7bade439b290ba8c3021508d1c21974ce04c8d62423e0e92ad888a147a5d07200d290b30adabb66990a802df09a8a88ad45bead4ae44be6d2d030091c21b75bc7a030092c7ae0995ea68e15c02cc1341b12806d52911a288d455915b35085634f89577e0423209f84edf2436dad8bc1e48e19d1570e831a58109e859e23c52c48b34b0197da72e06ccaed5ca86d65e3c75a55d281b88d064588d8180bbb93d0101805555f0b531430a28e14080e56176a3908d7983629d29f34b909368255f2ebb25ddc295d790b3067790ac0605a33 (by decide +kernel))))) (k2 6 9 31 0x1a4a8c2b8f4a1a44234daa92b35d2796d88903af7a16744c3b0ae39340500c862d5870cc5614215cd14109ce76a894688a694df5c8a622330949c29884d4e202e5f9a046aadc2432ae1061a48cd16392ba6450165612d2885951a119c5b10aba1a8cd212f1404e3652a5a311c570b6b85230d282b890986d2670cbdd96baac059a8765a4a979fb65516f22f8bc19d3e5d09788028db87d5ae0863e8a3b8c095909acf8634a3255b3688573898e0545a8d515cc0c340994c9a0f5b9388d214da91b4875c31c4d7a89a432be2ea10c3e52015a133546351c90c05bc008f420861572d8b58111635fa9d41086a11561603e5144dc085d09b6951cb4bc26e627a2016145b70155101ef5967090af3511432d7226510b38b0022b8c38dba56cc3ea9d299cdf8811a9d5036015e6a511e961445bb341b6d7be4e0d776244dc24270540588daa13e21f40734188234630c178b4af200eb93ee2807c42d89c3ab8c9065cafa60c411800aeab (by decide +kernel)))))))),
   (s 93 (s 110 (s 106 (k3 6 8 18 0xbcc73a8adf00734feb74624f8314eec1a88109e162acf1814b94b12b7f0a584e38a19a04f11433408d4d401e16002f12a7ea70c1570017e10b1675529154129f07cc14cd484983a952f001703bce1457b146d08dc06dc932f0a361254121009c30e42cdf181c308e5a811abea4520c25e0734615aa9128404a1342959a97630916a891e42c222b711a15ae5a9e10168c04ea5c919e464acdc7ca67220a8ac6be2 (by decide +kernel)) (s 112 (k3 6 8 23 0xeca4d7144e3eeb288196d14943d7d90e086e51d494316e460ab5cf1d514c445a27c8519f9b422424510262939394a33708a2aeaa9748dae3f24228e4615e951728dc7e105e4118024a726189721e11603e53064be308241c0d98ab544611294518625d1f8d585c98a30d584934db8f301e2f139704a429ae401298982d079c48359b4c024a15bf4c1c9747202a1906628ae5bc46e011f8c20872c585046cc0806a3167aa0404dbdb08804ee4090d4f73ec9220f724588dba138b02835f51a10d6b340880092978ab506df416837bd390092ba8caa08b61b302b (by decide +kernel)) (k3 6 9 21 0x62d738b081e2471cae980086ddab4abcf1168e088a49ad0807884d8e53541669bdad8159a29c066dc9308f49768526944a1a5e098e372010b31ceb8ba0168ff30722cb26043802457c80ec010ab8d4735d2a922bc14623ccb4095bb50b389bf4e5a30549e4e00a6be2c8698b679087977115eb982de8050a377388f8b34c211c68d8b7af72a99962830d3103e2467f58132d1103449f145013161571a8df3244e0f6021bc5fa9cbbd88442cef2d4dce2ba2261077a7cf46cb704e6eb20230a2b362e470e10ed31144029c9098b308522ea80b172b4c8caa63b169ad2f07c9d1a7d3148a17844a1be50845bc914cc2202363adaad8b31689e1a3ce76d8ed675118c472c094847f13531634871a99b81714d78813df7962f8b4723f5422275553164af2b25ba5d2862c62872f8602cd9809f18184d63b5496283172bf34a833182138ac0025b6e002212a88c7e72409ad4c4034a46ab507962dc2aa9a6f31860a9e4e84ca79309ac47995260fab0626bcf2661011b954e3bdadc816b62eb3e1093b0aaee7168daa85e40d09c6314a4b3d75800386e21059ab7b5cac46dd3c2b502e45952282ad06ac41b055c60f2e6b356e3500b56668c2b02e0b (by decide +kernel)))) (s 115 (s 106 (k3 6 8 21 0x62d33ab849c0982d7edfa8270bc1da15bb70eb4d4a4689905bf0f2d6809c05c98b037b33e8818d8be0b1354fe293124ec405839462f6403e610c0170f4773518252308a2668169c9cc83e288ac1925a4670e020784e1916d5e2a30f847aea471dc84bb4d2399650112f24ea11190ca4b86050b7c0138c99b3193d423c395064224920ea116c007b206eb036f51ec4e3823ca331661c08682d5b71884883017b1c18c6ba5f014e500039088a595c48f9d5d4601c70c4b5d566345839ca60620752d32a36fa17245c80712055e4dc123e5d297558245b502a980161b4c847ae90938f46e35292468e1c2e31887c449302b8a25d1f56a56b71c73 (by decide +kernel)) (s 148 (k3 6 9 20 0x8edefc33812f08ba623847b4ea12db0d6b96bf8645fd3ad53d12764b480505c722b1669c4e4fab1b3492d2607e413722b44811c0eed24e393c87cf6b649cd025d6f411cd7235f33794da6684447bcc1b1f9f0226242413936507140f6791b21cae490ab6909da682502920f4664d623166eb668c4f491edf9a50c1dc6446297223d2694d0868d693d08f6f5b8dd28486f792d7e29101658366b92a11d331ca124f1641117894e1b06b31614c77bb4c5a589106239b42cf1458e4362778a116254d89dd99cd7a99a38b1151c5396d31ccd6218164d6335aa99b58d709926b384b699759f0447192e32be8c491b35e5be540d7e360bc9b4c5a73b1c362db66008a648d7282020870a38a6623c5b676b8a2a05d653428c4aed11406a531eb7cb1705cacc0a11a3c596d7bd084c71a50956c41502ebd278ba4e1a8445b515d12d3071aa084127429ef160a64212633593954cd89c58f305b6bc4f4d2d48a1c6e17d08f43c71b358305b564a4ce0a08a39cabd29884c411817a3 (by decide +kernel)) (s 78 (k3 6 8 21 0x3b5193579a0a574bb0c5fdc873a1a25d8b2d16fbecf43c2a829a118a5a8e41270d3d48e9daa1a9c6055b158420e4170118161409a00439124c55149a4fa01a560668170a33f98c40a492221862119561c5a75d00469ea1b2ea4909684761ca0b7e61922c45ab0178fc5064fa225a69208325230424c8fe804432091c6b58cd36795d1978d3645581eeb5699c6e58b6046a42afb6f5f73d5a42f4097134cb7b953026215822e1c73 (by decide +kernel)) (s 127 (k3 6 8 18 0xd932317c790152b5da92932606a593a8c5b8202f1501cb2b05a14621cba7286b26193a8c5a362d0413779348cda0cb9156c20a01168951620213288832c5b5cc5430c9031995f47c36af96e3b3404d1ad2d309f2b7a87c9a2ae0bd7cbe53e3a62b327a74315812684b5bf395bfcf212b10405aadb1042b607e484293252233ca6b724231699b1501ef321f1fbe9182d6297a61d482008c85f2ff80404e185047296a8a8232464df0108ea8c5ad56c0758195f86c14717501156ea69084754c16ad605000988c72c0aab (by decide +kernel)) (k3 6 9 24 0x10d327116ff0a4c5a0a5758d7813995cb9a37f61a49a0a27046a4f48168872e0752ed812b45f4b22797902904e324c105182908d82627520222d72a8426782aeab872f7e095802425ebd3f276a3bb5352b9c4f051aa9a589aa07329a80b0262769caa962ab10c34552fa5d4e356ab722ae46872198482aab9d6009c32ca96537044df8c22c59aa20c51a89b435b1629aa4a40a2ac894bd4642268c76f540f1389aae182046d521088ab8da44eaaa62d92f501347c332eeb018c3369c9796e0df61c2f04157097a6a224e426890421a888d34889c8a22ccb6e053e18905c980935794e2121c4257702f4619b0ccda1059ca7aee2082d2025866fc3d0418b61b428f9d50f54070042241196c16b62dd2f4d2420a7bea8723455c09503e0ba955018629ea79553d464c316c89a98be011346d7c3b5a25a74611148e42a8242dad2581481ec5c34e24d5f95e74889c42301c7e6395adb6d8e3891b208084421f464b4ead6c5baa7737ce5311a58b2d02dd52af6b62aaf96afee0118090f06b34a9405e7102d1a0e6d6c4b7a2e94d05156fcfd2278631c0bfdb0a040957b2689c2211e6205557b59f387ccdb3b51537a920888e414591a1dd05b554d29bf130cfaaaf5223226a5c9b0f97f2c31abcd12a9c3dcd8d0889a317e8febfda2df010f9c712d24158fa10444262ddd66b796683dbaada4c9882d3935a974d5414300b61bad71346c7bd1304471b5c139682ae15a2258b64b75a3e191783 (by decide +kernel)))))) (s 95 (k3 6 8 20 0x64d2a42dd0133eb2889a532d509585e0910ecb5595b0cc989a3a505729de532af8e65682da05cd77346ba828d8bc61055534b590d264d7edf2439930b2ba8c01287ea44aa5862c95a4d6a79092984b87f58f0f487ea167c3f4dc620a7c57d2d24191ef4241252f366f919f113688b651efb061c80816914d583282d2859c661814c993e508393d7d29cc0b049af16b7e6e194d84574178d4cd708af5bf28ee41a446ad91444ff294c39cdd633e8c90494158ad6e3049ac44e290d5a9b07ac422c16a30a7ab34c21ae11344bb9086278fa7185c20946c16b76654 (by decide +kernel)) (s 80 (s 82 (k3 6 7 16 0x2cdd232ee198c296a919ff4fdf8a48d55505a98e095d37183502dd30200e82536dcc40d023938bd2db32cf93ecbe185174e46f96a2130451cdda08d16c91b464c8e7c9a5860e24b (by decide +kernel)) (s 130 (k3 6 8 21 0x6d7163c8f5830a289265b585ac9bc62de41c6bc926483a9630b653166bdc08f2c01cbcdf0c489692df2e185272c4d2fe50f2e2d16a9d892cd27a08e2a472b50805c1548f3c4002774ca853e3898017d2c96f0d120782345aafa790f1f4030b54950802fbb40be9725e002dd374920a60be716946d426b38ac373c7248909a59562b434a9aba88308cb92c0c38aaacb6c902dd20e0522b5cff2483cf0a42bc46f5b96a09313c60dc885269c0e0168b5cde7f1a80424830b04977039c5bf3 (by decide +kernel)) (k3 6 9 25 0x44d21e4347c311424fda6ccaeab6b737194fc1c421fbb802aa15a01a9f247b08626820cb404554a91e29f74b00b12b881e8a411816a5c6a345d2fb464e2752f168dcae696f039400f55c5c8f29eb956a1118f509c535e51a16af265709d1acdf184d4daead2090700e05acd1be28c9f4e4de6de85f2873556c305b94246c84c73c6976214e0cdaa60d004d3e016d64dd1c9622f3e37e6099252381530fdec6052309bc4649045958a4ce2a12bc44c7aec88422d2da984b5ef36412b0fcd53b54dec4cdb1800b22c2b6d1cfd6a052fe49d8470799434a86a7f1b805d93f36311c26f823eb09ab019aa21b50604e794a5c70c1aa77529679094d1438c16a90c3f70502324623a5bad19962b4824d01811825e2e9e4e45e0129353ad20d2332ca75b6471bd78b236b8e36d93a13280423aad26dd490f14804c9eac236790f35205ed7a22b2ac96d8f6e4b44587af6a29115474b40a4c296193dbe28abe1b7799f56e9c1935009f384d31c3df2428db400d882860d03064c28ad8b62481ac248cc44936f6146f250e28f90902ee5b0c863b109d59003b0041cf47c3 (by decide +kernel)))) (s 130 (k3 6 9 26 0x35c174c24194e3288dd3b821a9e80b0491651c3b10933b5e8249c6062c2213dc5daa4f15cbaaa352e7770c839c30654518d00548c96b021e7e1419973809a7fed718a5e9745200e49162b6851bc3131c2bc005e8dd85b74f3e292c8ec414a80d863a01429524920b2751183ddaf7630f8f0345285fc9ab0da2cd2d3992dc12424542a71b264102a5d3c795becbf6892c70aca859800b22e72408b944e2911c49de282a02d69682c48c29a3408f92c272be5534f8ae21ce0a0cc8ae2923102735b768a808c471c958c224817808b61b1645ebc82a04b3d9246a126211145d307145053252a6b5aa145a41d578a016f02c2f169478d5a0a64c95b858148c43e33078cfa6bbb115eaab4ac7d0b2e9a9422b2224893105b8f206066551b00b31a2dc0099ed4427eac52219646a7a2304949242316eeba4ec1e35029a7335bc5bf3 (by decide +kernel)) (s 140 (k3 6 8 22 0x10f9529065e11612da9262203250154201785c228abe265aa7c26a2316825d0152d6c5876a86cfb2f8e4e2d3cab05e91b7c8c8040da33e6238c4b052b8e097f57857440b598e1025a12c05e5d614b75a38e490b82d0aee45e130c70228e63d7ef1b954724d1cbe4db1784ce1d7dd32ac46fd055ce6a4ad625ae848e080a3102e9e1097cba574fa5ace6ad2520c578492f1ef4004528e656c365bd7c03e3532832e7fa6af25aeac20231953 (by decide +kernel)) (k3 6 9 23 0x848a95ea7873280b8e16d36e159404944c91c8d6aca023d70e331461c9f46c5e65760b5f801487665349b61787bd0895734c2112b79dc266de21c80412166bc6488eaa082f22481410087ac2978e4d1f13f362c29a095c4bcb195016e50131693c59b5412897285984834ec598bc47f2e5afeaae0908b1aa33a92bc2a511853a0ecd97b96463c83587ef1c5e13774906eafa52e54afa12b1851c3e0174228c9a35cd90c995430bc8f79b17814d53ea25b54b950c2b647350459574ac5a1849fca3e4d9a004a812efcd6b04a528b04c15c23e1570146a0625ad8b70eb6f00e390d884ca6a760138ba5e22a62b64e83e6e9c098b49dc317c9caf838dd23d393569ea44184a0d9c2d724bdf844ecd9443b14825d4fc72b22105b9b06bd6af0d845d85488f184b4e1957134483934ea14ed6137eb416297e847515217b9cfcd6bfca3752651533192da6765c9b91cf154883702898d51ddc8b24c0a72b6117007985152041dfc39656292095a38fe1837e84604ecf3280704a1688e0473280bba7d992164498b082998e0d94611f85f4245a0512b02155037f0310046b4ecd8603 (by decide +kernel)))))))) (s 98 (s 82 (k3 6 9 23 0x44daac51a681448dbafb4c2aa40a006db619c24f741252284093702074a0a01cc15cc20194524576900a149c3717482e52a068f8e4754b15b49674005d2ab31aedfa4124f6c02413934d5a3941e195c3a67d7c623e7d784cad4de0d0b3838c567ca4e45c4a91eaae6b9f4622e013ebc267d55833ba5adba68ae29049899f190d608e50dcc1945e0dec09290eb1a7aa74a34165b4dc3b54139008da0e720888f4647a727024932834f13c73a7c89fac62112092869dd3c240a0872a9b7e9c353eaa281bc146752ad40e39e48e9521270474834da2ca0d482c21a65fac4d12a8c6248396600821708324a1be1d1f21be4564002d3a1ec8275aa22a8189512b250534e8b99f24819dd08556c34cbcb48696c847bf614943397cb6456c350600848e10174924510349b0f9f0e6b051db24c4750cfa8869b380d456e014d94cf64524684d3ae2b7034349a6a794d42c4c50d8e387d1f30601169f3a807021a2cb33183d5e228ca5854e0a37ce5209e142921e64d4bd59ed42306d7d05b588c934a068a9159d699c638a1a2d8292f0a44341ab3 (by decide +kernel)) (s 76 (s 115 (k3 6 8 23 0xa6e51d06859e24ad60aca99b7d8aaa02c9cd85e6548bfc82441f4d41b4d47c3194dd2b292f222d9235cac1d81aaa8e5d6c4b58e3106f31fa539658436f17c979188c192c1a9b762c2792c19219e822fafca3399059462585e6833ac022c734b7935f4092d8a788daa196908c3c1166df486e58eb1c72d7c01149dd719f3c6549407f08c3c734aeb319aedf82aaa81c1134a045a18a2f159a60b03baeb3cd52841328c683667f9ca5cec25958bbd0453119188351c2221a8 (by decide +kernel)) (s 80 (k3 6 8 23 0x89ba28805404e0a084d7a91b9f9bbe29ddda884d16d95df40010d29291a4d3a922e1000d7ef3d4946fa839538c88e400008c41d99410948f7fd4514634a842faee72418dad389b77b8926e41e2802910aa916f9ed8f4205ddd548a24aeb321366a5c64268353bce469531179521520bca74b9b5aff20010519c7723994ca0281990e90698d044dbc9947042092b103a175e8d66900e5c6400484dae3307423524d410a480b649940308cf107b577b47b211535083cb (by decide +kernel)) (k3 6 9 24 0x1d92e0bea293d12c388e501da746281523924e0b2969810d9006e06b074bc6c970243258a230a4965254925e0b86169b500648734a8581be465406c0b20704d4da6f90110ce78d4c575e437c2100d327c9183706335aa02086a925a58bacf21cde79088e3510ff029e04b641124e928c033ce6aeb092d4046a70562eb66654c5ae0f8b364945a2a90b887120e9c2d5440210f567ae3012df4ad85a95bd1725354162960e4804b4ec0299c3f170088ce79c33c93a281762aa171f9172cb55b25caa5fe043719779c4df2aa2a70eb2a91962470c965c21acd02f0f490e2480779d0013519fd20b81fd6cad585a554b4c1892e6c51962faa200845cf1c383c948d575a2713a3018b2373c7e4a4666b93e492cd67d245caac4c64e8a5f5c95beeeb65aafe19e785c01e381de4cf1477972d90b4cae3ad4dcaadac0497e5b844044acb9034221f2ede5cd10a7c2e002255290c62ba404c2219a4e90b1af2bedb2577bd4f700ca2208c843f23cc540c24f7ca3c98c049101ad0946537ea8a4e75ca93c1db420b35c23085bed93e0e1cce332190a759919f125c41551705874c15c153e942160ce172fb2c01034b16b2eb88642e1d7c638f267ee13c9c333aa2852683 (by decide +kernel)))) (s 106 (k3 6 9 19 0x18b44bc4180c96ae280cd9260caaa7115d8d32ce7f149618981c20d59a255225758249e2abe90604778029a44ade83812513500888d37e84994f0adc490a080aebc2402cda6d51f0ebe9e8036863528331ee927753e08c5d735b33205b64a7bb51eb2bb54936986c93800d5cb6913049031c2d38e2802cd8892174122800f489c249c8492e9a38a78933fd10025a280629b2815d208d3ecca4d258a3da92924ab32497464b3f2b413cc8b953a029ef6460010caaaf172f7a3510925af04d4d11454910d92304c5fe586daae6b81c2566c9106a6551fb4d2014ba1a9a4e5946006d312134e76909b3cd8886b1556a4b0f594400457136a9199563088bed7938e2681709b1e1c9429189c7a6ab41658accd3e6545664c415ca490118bc28ed4c6acc6b (by decide +kernel)) (s 130 (k3 6 9 25 0x6b5f65f47da22c0d28bab145270802b0868e53a6a4662834ab08057662a606a289b5714c46d92cd405b6cb564268901d304a89e2f3f2c26c5f24134e9b56459e5c7d109358ed96e3374bc634920040d28c62312896e340642b130600869456811d29633203aeb2b9cc0af8cb3df46119fc664515bb3e2002020c474944b944cf82998660ed2074245c81a2870820ecbcc8d106650116cb86047d7cc927cf80a5c225828d8022d1902c99683bfe9fc8a9633e300c2e21f288800d083163b501d79674e47c34f3032e0d2e8404050e9735786bf5c4b2114d484f29ad369f2cbe868ac9e5d0ef61b3c3e516a08317559e738e007910f0db74b0aabea8888d845d66acdb1c4009e129301d674e836dc1957400797a5e60efe5d3c754218b83e9c26e983476b485d1a801b26b45470345aa991bd509bf2b53e4a4f0f43195830184ccc0b (by decide +kernel)) (s 136 (k3 6 9 21 0x4171e4a2c88bbcc51f138847292106d3f96d1d3d5228ab9a9c2391351ec9aef36524c4731469233f6e9a78300b700992170f965c0da68d00402089f2cb2e126f85c71dd0925cba292401735e334235a88a48248a6a6d79297845cf4c071e3658531db74806048b847b2707802fcf3cc55de02e85c23c932d375a40931d557243a6f58bf7d90c1247008cfac81b91149419bc3f47c653a76b48b2e1d76aa574d4f024ecb12881c7a72b20164121d3a08206a016c886a16a2800d5e511598538535b346a4f158a46ad2c1759a89351076b1501a805a5642e78ee8443a4d66cca6dd33759a1ca233e0a2d7ea487db14a5d4221f2eaab3a6778928942e408ac526120f000933d4867c47eac13c4f2ab2e10d8b9cc9216d15847a87199d27124864ab86e616911703d844f6849494c98126049a5cc028cb474ed4d78554a5d2b8cb98b668634115501049b45cb2c469df67a9146002deba1ab3481b8540c11350a40a0726f8ccde2442f5686d2e64456245674a14125966cc86970d975dc456902d11b2cb502aa7c91832c104f1399075ab362c6b (by decide +kernel)) (s 148 (k3 6 9 22 0x8c981bd9937a06a11680194ccd201f1a8606ff24d7e014d69d11232296999865e35267c84ea5cecb066491bc28a729a7c30441bfe8411050eb662b3cc9d029e60613c2d322dcd1d301f9d004bdc8840224d3ec28412c05ba1202a7f17c021a116236a79c0e14400d53e2127321898507574410172cb056a1f341002e6b158a2103b335ed17229e414ff26c810c52428d0b84007911324c898a3e0300a786201d674cf23f8cac5dec4c22b7be0108a4b48b8042214e1168a21614800a69d2b3227a9924eee0b8200ac8c4d0028e14855110931adeb948dff58c325067cbcb499090b837db64a666806e82cb00536568614d4b124ac5041806ff21d7a17919c02109742cb645199ab3b4c5452eb016746b511109f771cc23568e787069e5cc85ae339b9ce218caf80c5b7991278b0dee67005164584821b1ae79a2d8bd896c56e69aa6e5962df110801ae24f544942296c12d05110f156f778300202e1a6ef622b72e032a9c6ed77afab17514add06758d1f2537686802d8acea88674d8b (by decide +kernel)) (k3 6 8 21 0x9363924002342374528a0a1163a45311b85340364b41d4d29356008b01bf4f0cca180001639d152144fc2cd80048a6d30818802b81189ab23a2d3aaef364844006ad841e16977c9092f8acd936515558d6035088f3ab28e5056764ebc7292519c7842c02b059c51416519d4656403c5d328a53580d92008a4d053649d40d1a232385cf184200861e9c1978a858919fb744014421259602f69835a458c357e1ea2824566359b33c9d0de448a2b70a66548c450e9e1516abd0df146668162cd5223e2874e89ab065270a59759912201ad9874aad8b (by decide +kernel)))))))) (s 103 (s 90 (s 74 (k3 6 7 14 0x2523cc31ed6e9984785450abee12dd350c8856004940e1a024a201e8850583924487093832dc858ecd268e4cb30952485936e8b265c92570c832f5191132c2263248f915c36222f2bfc87028483412b6e62c3a44864818a452f4d198128c829a92ce123c10b4766ca14d23d3c60821206723 (by decide +kernel)) (s 86 (k3 6 8 21 0xa3401174aca251e976b28b02691624aa227d549daca16c24924303839879944a71b87e54806433cae894ea8c9d4dba46053b706690d32b68f68861cd9505b555bd6f9fa863a64aab8226c2288d4ec6190df3f49caa24db4ecca316b3519a43411ef95df8c00398c961288b160cd019ddef4a3db6003b128875d393125542956001160c53227591cd258c36396a44895c51864b6c923d22a0c69a4f97a904595b17035cae647549594b9761036e499b6e136aa878f5a57e5c9fe5c839a29913351ccf589527891a47a6124d0e413d20dd9ea41995b17cb144afa1e30ceb (by decide +kernel)) (k3 6 9 24 0x52579d4c7c9ef6f507208c7e5654679209bc78a4a528d4362d65400ce14843c14a023b1e3c61b8404398a896f8d038e18a538e42cc926c2ac240a4712ccdb55ad600cf2b4c80a120cdcae90b0adad2b606b4b6c7d6a471e10554a7c752c304e0f0001291c256bc32425520a470aa0b6d5e89b2082d79b47941dc8aba91801221d5634dd264d4475e609a400aca9c9aad8618da23cd2c3081799dba10d028584a4b5cda9a49202dc9145e86dc790391a04555c9b46c92239110ac800171440e5d4853612dd7ea062d72309a41948444115b5022995a56bc1c8fef23d07763f28cac36b28723b9c8f4818316436dbf78fe5562120ad6b34ad04ae982ab1703aac49f665be0e3bd490012325e1f3962f21b9433949e520affa1fd759f2186eb49a31bc8a470c4f43262cc4999ed1d5d48f1f2caeb86240368158d2d833d602402225b328481be2497116fab63132b4bd49965413012b2dc6837a4a935696c41a0960d56c9613518608b5bef21e654178b50e490f019896160148c9ca53c790891a87995d5ee7825307e11829d2520af1859801534023186a44ad544ae84895fc8220c8709aa136d63d00b95d588c657e4c02ae9a2506555649a485724c37c20f2bc8038024ac97a470221ac2ab1a643608b452c03c126d3252aab2bd2ec40c8b (by decide +kernel)))) (s 86 (s 125 (k3 6 8 18 0x65c6ff544ab77d1e2cc65706819227a84d570589ca3271b6129caebda504a70b5295494c351dd3060e549681bd0009358942d8a0c8ecd16e1233abcb4a2cf5613dee48c33d280656cae4010555a2d52620e6a9286889380ced9892a5e390d085198d8a0700723218e628c2094824ecbe67018e9820a6476442396314fc4dbefe5932ad737049c985a75c9344ad123a844a1d99968a97d11eaaa082595d5b8baf082bc5325e6c4a33cb6a052d256546d3a12d27324683 (by decide +kernel)) (s 146 (k3 6 8 22 0x6a44aebbb345731709192ce60d39671a8556a1580abc78c322ee0a678ea5516ba81cde4b9c21bc0704edcab4a41a608a8d4aa0bcae9d5643acd8927044f27d615de8c7ac624dd67113961294722d56be92b58758415ccdf0e76a4929110c84a44324b381d4d4e09088a3e8066a2c09aa5f56d118e4fac25db4245336800890249c9f48c86286592fa52c9a35fc727d0f249f85185f93b321b92533dad5c789cf61ab12694147b5a3146b96216ca83 (by decide +kernel)) (k3 6 9 29 0xa34b22c760d0cb06259584a404c91b1cae9e12fca12c5838d1eeb5408a696dbc28cd97c3ada1a31396162aa019b594c521c8cb4a6aa6ca1e0895488d9758ad51a178e84c8f32a428e899549955c32fe6d6d181b0860371a8951b11102d6a037c60930eab8709482434c1e9f839163151253f7901c31b21f8dc726242794031cfe488340ce488248031d0bb50c690ca7b000970d0be5b3d8824794c55590d86fa4443f8586442e6c7aa60ad7beeb23b132d565233e88834c52402c5174066dd3c5248e82d86cb174f0644af2b082b64610f038f575d06251a5381b09362d20c2789064e484e98e41624d4a711882b6420724274298a342c4982729ef32451486c6552301a7a56dca862301864e462491909b1b08f4306e48d268b3278d409584094e952be519188eaa34bcf6109dab910bbcc14b121cc81a0920eabb51620f0a4d1827e9886cce2162b438c4e58096e50d0d8479a510b2b839d19434aa518f14b01a73d4e33685563bc945872f080069416492ace050d309888214936138a36e6505612024ad0d24882ab82e41a58f7255902c62ca72bae0ff49c34ba8709b0d2eb72251b18a0969c947895a1a05bb595b45a726240fe8a93943d2255aa19c31ae481b951694ed369d1072a24b5168c78290a37e6800684e3 (by decide +kernel)))) (s 74 (k3 6 8 21 0x10b874e0b068289295e547046120525a6df350870d14fc20ca8f72f4920d6d70c184cc61990a6b31a994a0c6cae435f094a3ce0c33218ca6a40c58b96a0e6b6e44a7e1470c2ac0c88641610c6fbc0c81cc16b130e0d792582565b6c6e10603a4d302fa125a5611680ca45ac2ea99b5f82b29c0afa50eae5dd3f38af0ad385e0589c0a0e20719d0ed3a4e3502a72147562468047058a68f50c1d548d7c722bd3281260e081cb11694c52072462443650e08ca7060d45245f6f80503233355462a87442c1acd24185d6753910c0e689704e577d2ba6e72e647047175bb394c1033c20ad9729af718e37721160aba821062321d48d076598d221832c02c04b505904843115f6da2e1361c7548bace941910b (by decide +kernel)) (s 82 (s 116 (k3 6 7 20 0x648e6a1f4248b70a8f456973bd41fa94960ebe943d34a62b69f115c16491a6daf5208725088a05824ff3179f218441a514580c73239989e600a0e3b14a07a15424d4854e961ec7a360d755b04fa92a59a971341ae55e3ae58fa19b459c8600d491598e562834c1f414a193830be69881c401d32a9934c1e28c4990d1461984f65051ed29259810b (by decide +kernel)) (k3 6 9 22 0x7e50024cbc0031d15d2669f228038c24055ca832e962cb0900031eddea65be8a597d3d38c6985030ce1e1404de398dc7b1ca288e7019b4fbe2814830786cfd0b0183c10e0c7ec4a76b4259e0c3842c739cebc2bd924825803c38c5962031d56cb5133d140360570d838d23912dfa428d72ae20557046120c084d0929cac04603537073447f007e10a580d9314528084220f142b91924060fa4072c5225892018069a00aaaf6b4ac8690a16c2a32a65139200625796529896057871f96a8073ccad352980649c86e0290597d4b9a7c5039bec844095d2b0159c282284a2aa5018520b2c95038e4b0556c351961c60fbc89040202646881851acd2ad5528830a11b93b1a1424e4424ce0d1c083b1aa848149b96132b70c8f8e58414a441659cd5003711cd26a8402b4503e9b525f818b1a620496d70514c21a0f0ecdc810e530780c45a0c92e6129a142b530693650a47b1973b4b3252d48439612f54001e30509648391b2d925200b045929d4c1e57284a280431a7f5c14393b3120a4cb0db17480c408734a426a56a8424d34b0006bb9258a02929c8d008d86b012c2c0a4b0e1c8e6a801c7349b82498867b4087f7c100786574833b272a083ba526ca2f80c08090566a944bfd9e14755893 (by decide +kernel))) (s 94 (k3 6 8 21 0x225682ded847bd3945273193ca72ef5180f83ce134ba784fc5cb11b058248c19d147221a08aa1c0dc630abd499c223326977926be02048b5f8c2884316db5c81e11635a4d620200e112e1079470d8038e090e46d63c440b6b0a69058560bd1d22cbae0c8a8222b0e166df1992416453801b5d973932590032e512b044a124e4dc0035af05894cf201c6b509385a75089a91c00e415b0f18622d1e08011c1272360d6bc21d162b4d8e4f5e48a2f319a58543687cb24063 (by decide +kernel)) (k3 6 9 31 0x65721210d94a42e0a95720cee3d146a250d4b2d0b830d4094c6b1c9d587ef7402a2e064c5b035c8b410371a8c7a6a6d0f0eb488835d1488f483ea04893e063d4d84659008231f7a0da11f6284d8c7924835f39b4363139ec493f724d8ba25683832b9c8136e11cd936082011813a5aa86a50471ce08a05de479a001ee703f7e024da6a6f9721cd0d4f828b6872437d8bc8a391c885178069f01c892920eabacc12c350787346bd16fdd66e01ae82ab0219ba59c1e200222e0b81f2db2e9c238483c69019a94ad952b8f37276a2482d8a08bf1436512e3070632923bf84262df01cda4adc0072be42e72f8e4fcd72e4b94aef955a2ed3931624cf31c062904b148b146a24736fbafc0f056c1601d3441255410f1f8e5f66081b8947128008745a2d718481d8fcbcb80081d8fcf671b709b7a062dd7a814084eab06e93a804d403c553734ad682b688b4124e3910607a200079966c814800f065c16458560989a836f526147376265f9d1c2917262b0844231ec0c215a3cc0b96e82b421183103a548e2000b0fc720479c7305b447e390905f55893d4b5672c84facd9742f1cdac78458d6c3ca (by decide +kernel))))))) (s 123 (s 140 (s 94 (k3 6 8 20 0xeb6c1a7200b5cb77b1018439a6201c968b9fe61963b8392efb60569b5293bd023fc8c4391afe976f509ea8c5ca27aa49781a614dd2f7d90c842120bc1045f2eab27523844e42e735ad6ad4e6108411170d46235b323de5deeaca6c916f035d401ca66f54de0189c869e9ca6cb5a51fa487315e5b864c6116b5e93e6c4c82edb1dd4e51c5a067e93220bc6044a5baf8bc973e87cfa627a400456d1252ce9d1639620db7c5242696f3aa8bc254700bc5e972c3b843104a2524479f0079180eecaee7d08a2c869924840165094d674f56853c4e9f3443aeb08a3e842f239c326669c6f749dc88a795ea5e783682bf03a42db19505e14f35ad54d5c9d73e6353545e8d26c951ce0a06968d46bc793df35d110f8b (by decide +kernel)) (s 136 (k3 6 7 19 0x7590c4ddc553824328229ec564f5af20ab31cb49365e3ad0ae49a6f15d780a734eb390a78e6b6b6e7b36694494aed633e804117841b9d92c8c5d4064d906b7af93341c0a59416c375ab5f4baf220d12a14009252608783920652696b1e94250421996ea0ca2121211d4bafe991d02984e6caa545f8db3359d3 (by decide +kernel)) (k3 6 9 24 0x1cbde0b44092930d172e24e5149e2824bc0a6d9a2ea5b62e2942bad3acb945c2468c9d8511704b3a68bd4f4475205ae40c1dcbc81981c8d744c794881aa4896bc0a7c2734129c86997c8240611cf2955c00a547818d5130cf69f3c81825deb83e5c983d704ae62864156b839a4b5acd22540e8692bb1305e3e5e88305e2d61b5792482c29f3351be6697c220dfb451a4fe50b649ef3adaa02494e8a08732f054eb585c32ea37216a130c897b35789c82d86c97be33f45df6bb8f525c33a7c9d291b7ca2cc5278670c48c16f5783183803017386247ccd6b9ad7274afe993be5ce7244ebb7145d0d016f34aefb58969e534fb49b29650b9b4479d3426b5796295a0c41a025e78fab262b22537bd080a95d949b70e8a6a01d3d1a95d4091cb10794dbc33a032696beacd3e44a7c8dfb4f78e64a9c83149a98b0a6bcecf7173c3bdaf5891868f6ce40db7fc308b85126c59d36c830e8e934b5c8cd2845ac5b6c6100f8c797288e98812e56ef04845de439646e5cbcdc47978d162118335ae4b5e93a665a26c88b82c2b0c88451cd149a1a7be8996b50b6da31695274520640482f12c4a7a222033124312d7814c86a5017102dda32710910d92bccd335d11d305a34d5e91a42f25984522f946ea715001ecb2520a6201a0cfc0d097eaf43a4d0538a0b619a896b1e8e992be30a20e3d26bc8e9eed93b1028b9426aef6504ab9e565da46a6a4ec14bc5bf5a54527929a82f264c33e2c18b58d3 (by decide +kernel)))) (s 110 (s 87 (k3 6 8 17 0x39a67ef179e045deaa210a8eb600d7529072f6d72a874f21a2a49c09e35da74aa49e0987f2c8b4f0236e0161b578eb52854ef34b644474d07c91f0ef2c3118a9f7da8acb42324e04f1a56ea3c908374213dcbd7891a049883a0aa70a824b6e6425da205d06485d4333e22481d08be1e0c5506d07ac88c8a0e6a802dcc8cd7497c118a9531ae000d1672747670b343bc0502251824704942cb2f316874d0342491b0b2dcb (by decide +kernel)) (s 101 (k3 6 7 18 0xea63590426ff5028429b147e114268ae32d002207e308790a66c4e672339c4e1901847060674d8b9386d13e86e3960f12459ae40c983ddbac249672f9e0c030336272801705ae4483582dda6264801e40cd834e54a9ccc8144a6a942f1c72b20a4106446c3 (by decide +kernel)) (k3 6 9 24 0x5538ec73c01518fc629251102a5e38704c28f8e3d54d5e0b08948eb052e114d3002d4a3b0f6f96dc027525408f523060f248895b4c21178c782d76091e9782c92e1913072b25ac11dad4a6ab2eafe6b12940f6f0d610c06693ee3ca0bca27f0400920639703c60ea4bc4e100625029b03dac3c112d7b4c6e5d71d4a38c2c9d79f0411306a3443d00b9da9492f58d993c718250080749c124e593351b143619e88571de5c220a60a00c2dbe1c849b4bc8a516ac9f2905e444e398c5238a475a5016888924835a882f007c381a33fad46903ac2771292927f272b9b1411c1325efd105c347b9c728c9416391880a4e5982606aecca354110c07e45b4c9093412fe400478d1178c2cf9211d43c72e069c9c9d233a839e439212795ae2335e712cb354606d9282dc9808c29a8d2c9872710abc8c0ec48455be5b081ba472115ed0a007a49e89418596e59175d89c4270f5a1476e3c6188c6b51da9978ba1ef73a871eca380449dd3a728103a2236730422993c961b24de8293be1b3c00d52214387852ff44475b2d3a017a1eb1a91f970d1249e723cc36d900938f58d253349971daf8a2f049b9aa2d081f3c79089231a2cd09220340383b6629e4baa127a2e1687967454d1781b24ed45921e5af1578404e110d884e6e454087100b82e6b (by decide +kernel)))) (s 100 (k3 6 9 24 0x391c8e72b81a7072014815f9424dbc1d388857c0b874c53b4e9027a5e200320bcf02ca2da6445c07b93612791e6c9c5c1eb84f90911092c1535a7c9b5e200f5af0f202f9b435b00c9b0c582a795041cf54681443ea4e0c52c5aa40c46173019796b5cd6ea004a4ec169d88c500c45a6a03d2467852d122093899c605c4e3d0b6a3112240d801306691d3827205197cba22eb5ca2400a3d2529261c5a3438b2b0c9a4029e02d670eb6a87d20835a5a4e4f648409c474a0c84918a4b5d5e5b93055e25104e41df2bb2c29ca42854e7d278292822c594c14ed1d0b028b5a40e62b40e197bcb2466f95a587c936027e5a34887c003c92238b201d703a76b819e854c160055885b639307a3c7a702a9279c027f952a6737f2d6b9480a014a3922cfd4ab3cc9282d6e5a1341b89531f16db6c8b0e9799d31cd91105395021905746f924f035c8ba8b96ce21d3ba2a50e103518ab7c602c82b1270a0c7a711244bf05192db0897ce4a8db6d0c69d2fb0c6b5c8c46c03047f12475eea48dca0a06b95016eb49b56d26dd5f863ea953b5f00c22b611e29b500eb81d314a975f23c913e35014f2b4ad56d90a855e903810b1c9071a7a130a8523480155932573382c3e11202e78b01b116bb123148a4e88baffa2913359d9230cbcb04e9890ca15b5c8340aa1031a90f4261506d0e3642948abcb6b62585af0683458f41a2a39a5564741503ca0864b5897eae5c73 (by decide +kernel)) (s 130 (k3 6 9 24 0x24e026712d42b724e420426d6d8a944bc72ca1d324f51c84bca0fc44e224c06015d056f405af48db24847a31e34dd778bc4e0026d4454c2fe57c40a3a6d580d5ae2b276651a6dd788201794e5d4c409c424ef118402b821532acf004c9cc9fc31e35c16ef03995ce58f0acb9943a60b5c82710e854da4e6549e4b8b01b6db8bce8c848500ec949c3e4f0607502a904e24932b46d77626f32f52012c8c3d0382ce580045034fc605b57a3bda35e08c445e96b4fcc461b3d9f46e41009b6db2f280695326c13c1d1e69d191e8bc215cfabaf09c92e2d085491b4d2127f1e5c36aec94a07f2fa30922a4809794abe302e6b2aacbd34313949028ea4e05fa81c60ecca69a5c209c4da2c9aca5e6dab39a65046be68a9d4688caccd19356db439c134a4769a0c7cd54d16511d75c20b45b58a828fcb25ac32bb2f56a821bf59464ae5d786be13f41ce4725838b0a6ab4b6aede271053f2c38492ae618dbab8c55b414a2714f84d3a4cf316359644b2480a2eac6957adbaf46f34c9481c5a96fc4d67158dd619292e94735fd300eb546ad6233d36746f74544c827c086c414b104918bb609cc4628c53ccfa7d232ea09c582a8e0d44cde9c8c96c1319c099f5f88c4148b1470604302e0046f30e853239230a0f4c53543afab1d44f181623 (by decide +kernel)) (s 125 (s 136 (k3 6 8 20 0x18ba54bb1d77946463134e895202fa2a9d3125111802a22af1b5425311137332eafd3695e1168e470391bc9827d7529512d7da9acabe498a0c0968b66102c71165455c49c952ebec741310e48e80934635bab71af901c72fcb36b0027241aa5c4322e3668b6ad785447a6d02e1a3bcc0523add6f304848542a029aec6b03e350542f052ce92b3a61b628a2f3a45b90e798a4f4a2686b94d8e8271511568a89a1a361939070aa475b439cc60a1b895853 (by decide +kernel)) (s 148 (k3 6 9 24 0x83552a37c91090d3ad2a3d2d73239785104d2a075a3166d0140e46b91ea80291fc0d3d3e69d50fad534146e4c4b0e37a84f632f8756b49718f76e304f12e62395f0e8c0b3eb514597119ad6eba36ff212220668655c62146d2f2d25a6dc91b8535caf1ea0e955c151666447caa8c4f169f5e671c82986649848dba44386285db5cdbdc8f4d0a3ea865c5ac69b2b902915f23977b12028d1d2e972e2d615e2046c4bdb9347a10178b06a3969be501aba0222d5ac46462113702bdae16ad7168a1a29889b8c4b4daf1c8299566b738bc227a171b244149a517295e610483960eb35a6dce8668909047a381102d1ea40381117169817d78aa52a18456f98814219733834c160ee790ae6702bb4cd0288a28f4559d365a8cb0345a088e68051ac29efe13368b6b8fa07c1bf6902387454eb3d560368b38f21df011a125af1c1145d0d021142c40d7ada7e4a32ad121c7c8c9d5165c0a5ae6b (by decide +kernel)) (k3 6 8 22 0x19b4a9c46bde85c25ad4a452ea2312bd232a52a762d70ae64d01e145aa237095682944c1d63a6b68a8d7f30a92949d9119e3bc89028190a29ce82bc02b14851bbf568c766238e1ad53b52d0e8349af4af0e8142ac8b36d73a8a501091cecd3029c4fa5d25623ab4619796bb438b46ad0f46e19151cb556e051501fd43a50d2e1908d6a28ea54160d69e88d5bab96699c981a163b38a1d118a36d8a5bcd38b34854b485291d36ac8bf201ad7a91460205be48cea291915644dc852a6b535fa440de39aa08a26dc0a6192a0a255ae4ac0587503ae196634eae775150c6e8ea2a1568c6e2971cc4b (by decide +kernel)))) (s 90 (s 165 (k3 6 8 19 0x35dad095a47c3383183a66f61a0f9e98a70fa11d6429f495e90af4870d0881cc2490968c61f2ffae49389757d30e023fce826c5527c1c2492b21f16e97499c0b65e02ba46bc522a465ea8854906cf19c33a92330203116dce026738e24a5e16b5741b2460535bb0eb9500c08bf4da65a92550a3a48b52682268377805f6408c422c6434ee5e629359360a116891a0d900537e8e18cd767d9e3e4ee46497d9048d4c847a560aba2f15e091efa2c21f22927ee013299110124fa4c7b01a7898fac20900a4f35fa799c345526f2536fa297cc2493425ec47a121123b2510ab76133 (by decide +kernel)) (k3 6 9 25 0x24e055e049ba8c702085c261d392d7d3f962342ad04c80837070d6a6becf50b9a72a794656b95e1c80548cf0d6a6b46013d26c91f870ef14dab25100b2b925c91e319cd2c231ebc26d941e5cf4c017861eac24dbeb922a7f9226124a0e54e1a721394d22a5165c6cd1301e5f0b8e4159290d21f973089c0a22e28059463dd8a358739f3f0f478b90abe8b5b13431e1685c92e7cb9be0a9f0d6a6b6af269110d6bc480c5a2a260d30e0484ad3e9c93a5bd4ae2f32f4e6060a0203036a33b6c544784d3015c35aafed654bb4c1ca67524643948f30691cbeca9f4c02d2bb5d12792d2411768ee7630a24902e90549233490cc190ed7c623350215070d6d3100e21047390e78d4ba33d53979d327d3763a6e74d2d70de302a19138a44345be36bc185b439c206a70288b2a067978324c1e199c2e1d3651844b4c02b255a6034e6695695c2894101981d4bc4a96b57045221bad2aa6050e9380a9c323128b0678f2b55ba47afa732db09012d72d7de5a60fc462050d346548d68a9d8f34c2734874142372ccb3512e2491928f027e4c877b5cd06c9af4869950374d12b3ac6ad8133e4ba742d6b0c92869c96d054d0ee252a6d7951cd39bd48cb9d0c4e0d2dff83dcd7209a520d4bc4844fad134b4a26f383d351b10691092696944e67644793b52c2923adad45412861a8d3acf5431168923122a606d4f316f80bb5e4d31383ba196fb6beb99590cb284e65124e8dfb307b2070a809b9603 (by decide +kernel))) (s 135 (k3 6 9 27 0x213a14131695307506338b46368b9ae86a9318a4f9425d9938f09884dd824d382a14f72b49bd8ad489a36e35e6b449c2e69239e92518e2c08d6b1012712b13b443e15652b3279aec6118096d16f22101462926a7ce4cd39be96124d8929465b62824e0b464cee43a6f31b7cd2a8b3e71769fafce7331d2e3232c5c8deae2c2452c944c628624a2ae33acbc91361aaed4d70c99bd30a35bd495234ab11ac3f4d10aab91c93f565038b5bb04b7254d95682c0a504cc58b93893b049d2d70589ccb6a9c884b7a849a714a6a4e4ac22904da7a3b3f1ac0d86492e5588d5506a861b43481a0da015e28b1c266558a7eac8c7bd116d301674a438c5081358170a642a5a9a31834c310141ec15153a1f90e0cec061eb6859f0d46e9cb690d7a16304e1f346d5c2da6d1445527b230f5cae39d2ade4cd055274aed255c1c8249a51d41cb023e2c87791e48dbc96cdea37698829b2d61bd655c146f1e04e1b979165185425dbba40b2230f868e15afd23161c8437090359c452da6bf4a6fa27161455c21245000b2a6aaa7226d0535fa75ae55b2a5979560f4873741822500a525bcaa46051cea6d030c5445bd87662bc0202c627a9a05246a11860451d2d8d62a114e696393681186158cd026d41399270e753de0b42804da61d14d6e90a195118a28e4b4c84905588c6b25a25d52546be39a494ca541491f16634a33d49d481461445a732c3d70e4011811cb (by decide +kernel)) (k3 6 7 14 0x9539e705ad7f1038c3439f46a2a11ce7c72391be41b46a0e741454d68ab076a0412e541b7986b7992352e568540823de845ac2c548c9388c4b91a0c5025e16b5e2452e94ebc730870f2b (by decide +kernel))))))))) (s 128 (s 106 (k3 6 9 27 0x353274ad1642af26a26753aa972b220e15ea94caa528c924df94145555b8dca33a4faa6401580a5d542bd32014e40394f9ec0f8dc26411aa324369e5079a69273eba94a54f815c3098758372c204c65cb584c4a6a4dc9e27012e4a4f7b673894d682b7189014a54b3824e52ae30245ca96ef21c14b0add3aaa4e341a1769f2dac25e1570b690be05bee95e9c3081a993108791937899a25a5271a0c94829430abc4a9cb925560cd36b30aa17d33cd080784291497019c919955d8d861f0e9e6c9fe907d6712799710b0b2b86e36b32faa2a72cd43937e52320e54cc427271a92553824a275e279c2a7212d059639b3e569557cd9a4de47af90c12612098c5ae00a7cc08a948a5b108131d3c111229e64aae130e5fd40effb7db2ad3304232120acc6ed4569ef36697cf80ac114b34b073ea8098864e1f5a0f9a1130a872bcaa2ad11464621f16bf815b8e52a7872564bb8e36f546d3e1a741f348a246f4c840e969903927aa666158c51b9545414a79872c06ab48aa9a42a7cb308758d1c45a860515237509c42f490122571e332e33d15296259922dfa8bd98847350b5864a5d80e79679f628f490862d3114b2af2aadb68b0ef50c4212bfcb3d6daaa070cf485602460b35e7d93f9c446ea0c975a2c1141004280919570d12a40c862297968e1032a54a9094a89480e7934e45056b4e341ab3 (by decide +kernel)) (s 82 (k3 6 9 25 0x5a8372e50b184a4109341b8ae977c104a65cc5ad20a332e6b72e234fe5e981ea0101618a241c11cb0ac3a48fb8cce5b1ea28ca805293051620f0b546fc1cb3252187d60f233e5b961033e2a4f561f4bf4f1e44500ca2328c9910e7aea0190340145c71a5304a9193d24f84db779d58a439bc6e7d2d2df4d7012753032d2ea80a098667c20e5241a170481992e9f041271f1556d9707c33a23452c2ab215036da2184015a252e9835f4154d7166b591649ed87c0e0d30721ce01a457014b30db59687247044aa512194d3d756350046399da1ce69053295008e438df9970061969a21683dde6c8ea906256ab4d0f56c3e1b26aa9d70ea26879e58555c31206777d33de8dc82551c8f834fcc0024c98012a49534c1235d415455424aa2cc19b8d0b0ca901ceba92b44d2f0a8121857949c95c6e50ae739bf53555b96df0a95e4382a16625134c8ebe8b98335220b2e148874858a8514b24a703186d121555208d4de5521d4a19b2df239022049490bc81c9aea2089841f41c0115bf306c9c3520e24324518524b0291690d29e2a0aaf8220a255483ea866c35f882a894c90397c1c28c69a6b906479cb0f9d0e76d1fcf43e934ba817e838e45495da8dc139f2c6f92a2229fa36e307369a988019e6fb58ce086e00327a29361aa465040541896aa64e3fe86a8ea39263da1f1c61b7a9c11eee10521f386e9439f1475181a42c59ab3 (by decide +kernel)) (s 94 (k3 6 9 20 0xa4ab2a9134228d8c70aec1724889ada4772266654c909416689ab9059b0d9ac2ab33850cdaa2194c1450c6be5a6387080b21bdcbc82c4af69aa9a82b478e45014c3a2ed42f7a252f2d56577802197283de196a56e0c4a63a5328b9825355b97c08b3c913d43840c96601667c44c8b867223c9886554e489820c21a65ccaa1c654803885b982e1b7b6116570a2c6b8cdf1c8f5452ba44ac094aab2f437287991615ed68b496332432221635243f301b912bd14864308285975b6888c6024447c00c4720bc98acf88b9a385498560495995c400cb736470444432402cd493248a2eb69b60873966f9584a3ea876b548d45ceb6a1de8a5f4add49a5c5bd714534d786e2a816ab0a4560f7aa02e1526560aae2f6b4db65b0dd2e252ccd297006d4a660993f01256f6332b2aa89a3c19ae0f9f15162335c19579a6764e0934f8e393758301f5e64401385e02647f4b19968e6b (by decide +kernel)) (s 70 (s 154 (k3 6 8 19 0x66d229e6b38390330b49b6b328ac38d1599d4d4e2c1eef279c5d4a4f58e5c99a86551f8e53c41e16ed46405637208e3e1a54371b0402b2ea47da8c1a714d616234b57484c8a56f0766210d2071f2599f4e4a243141d1320031ab4b09cb1668ad4a6017569265cb294fce5311924ea3d2038d2b6c8ae1799a229762754051acb1d044608dcb4976d8e8251faafba883d128b86913276e937382708f514415b8ccb1db7cfa0a79bc43272e32a3c8dc02863d0683314e422fa8610260b36a5678403 (by decide +kernel)) (k3 6 9 25 0x5ed3e55ee3042912d0598252becf5fa4a255f6562f20c2220df4bdae7965958c2066d72aa3e955a0b279952665ce8c867d0336f21bc5a2979901cc7cfd54d066d64039d1756dced79834a2da3e37752204afd5c915f484add56ed05e340cce94f22ed511733a944eadcb0c870c881f8d4d29e3ede93d4acfa5205f2cc7dbc0e8a19c4856fbbbcd3c5450c419089adddc62e0cf315c46c709df093240e8cfb4ce1880cf6b1afe8c367881a895ea5a8644577904a5a2e68613506b00a58edc263281f2f8e0c8d443e1875f5442404d9097eaeb6a5170e9344e2d31162aa217b8445124067c4241af4729b9cc4464a50733788c32f039795ced02b4dd5935817d5580222de93eb8d2508c95094955a90672cf4a963b5387cd9b073abaf04d3f24841c68b3f48161ea85835bd7e96e4131519f4d76a320971b55b54e0cacb2da94c08320342329a748caa4114f6a56f840c2c832cbcc90c2a232dcbf50afcab7c2b20aa1e032153e4574da035990088217498067d8c074811845d168c4b (by decide +kernel))) (s 74 (k3 6 9 24 0x1c9018c91c8c40d7235f2d120d4d7d90620ba217181314da1d41f884c1a5666414458d726900d172cba2764c8d4b2c6126161722a26a9590d614410be4e1ccb488078a46ae456a5932033b040290bc1b004e3563ace64bc0a85ac402108a240231698c8cca676149a669904260538d5982442b721ca4c0bcea323378613028b885ea43e201f662843978d45258e66052300202e596992282400a00753ce470b599449e128372e4f09378b81cb29a6dc0ac7115b7931cb17a8c92c018c2e05108a42e29a2542778a2e4022d321c9002c848e57cda2e381af2b7ac14c8f43e6a910f8832ab8cc3a32067c4a4010a14747c52201064b2c9494e898f5a83e1910b4db141502eac46de200a44e7d6d73592c5318454486717924e44a07cc6a96047d191c1f2eb567c3 (by decide +kernel)) (k3 6 9 20 0x3583da62e213e59844e2c1346cea8d5c00ea218ae5e05cc0c880aa081106b9a4a7f96a7a4b79200cda9417ab10650ed92217d2aa59606b0290183c867b5f0cb27484598a2143866d2919e5c26606a5526dc101482a04e1180cb2bce0d49626bda4a799db1f4cdb8370049b7520368cb3e5e7d8d4d79cce56c00703cf8779b2520071c017f88c521958f6f35905db6208e0b81501180079c8deb45b71b498184b8f76ae0a45bb88437ed70b793b404a4b134203dcd9d904dbbc00d3b8a06b9ae79e92034d404ab7d1aadc80d4d1f8d4f7243eb2822cfe34d83cca353b232e29ac32359c8426fca216e4f589679b0a4a27a832c9c7914216008fa00c270f87440d8a4504d904f3152075b78df0099e493bad9310acf8653436913b2dbc4466eb38f5ee48be9b73b89718c8ba47cbe590634d684f5f728bd680c21135810f0617012c431c5bc6e277a2db34309a75ed62413541056e0ceac0242389cb1acc82b5439f178250f141b0075901836a096e64191a9c12846d95c886a60321d7c401420dd60861178919d856f45804928562aa9c4743cf1eac18e5c0d298b3 (by decide +kernel))))))) (s 133 (s 116 (s 87 (k3 6 8 18 0xb562e566304a3a72d528435aad0f0832ac1175e2a57621a7679012c7f7369749dd2879148ad1c6d3651453445e559edce2131128c9441926d9c33eb895779928b689cce8030d5449838495cab79a2d6d130ce99167b4a80392f28071d8c415fb979e210b8c54096a20345401880a88462b84c4a26f1cb61ead4ca578c56505ae73392256695a305ae1c82bde589c68e82d416a3 (by decide +kernel)) (s 129 (k3 6 8 21 0xa545821663ca6e9dcb307a548a1ab05334f065864cf0e14662f22a30206f2d7145684aa266659d6252452d9e0774a1a78f736a447a728ae768f776353de95f43a665924793c1a34b12f843a28b79d299e8a2119d7596bd294b59c4a284f0cb92a5452047259264690b32139432ca908666c9ae2e740d750393cfe531af3024ae08167458505458a301e29670103a387ad2978a2287b9ad51356c91ee42b9d5117861298ed3144a241d0b3437c78cb7c8430642ce0bb4f73d845d87882700ef1c330cea58cb64d505e3d76fd6a4a20a35ad0b (by decide +kernel)) (s 94 (k3 6 8 23 0x666d324d60d617113168f9997ad00a4919750d2b3068ad59c02221378aa23a0d4b3d53da4dc6968c58223ef15acd5865e3756a421f2db250802c613732514158edad484a20a725d6a8457104db7fc93297451b08434dca68224ac66ad31a6783e4e8b64314b07575c8ce0e2da45013186ca292ce990eefadc8a31a6028ab45915a9d36ae57c6f069874d03fa9bc3216d321d35a32da10e8013f59aae4539008611e610fe69850a2c4603 (by decide +kernel)) (k3 6 9 23 0x8cd73b6e127b82853966637d4f99945216835b84e482e27e32db8c0e4f77a6504bc584a1114629a441205364ad7058962c86fb5d84482a12404c219616d085d7b98a1ac560b19a0131f044cd82a9826e94a08504b47cc49b41bed32089bad1908714032da95f7835cb47b8b187b346928143ae2613c2dadc1181064c8e90883a88755a685e3021e6f58cd7be2b478b4492cf002d874f168a98ed9a308fba6405b149450d1c4f5ad6bb5334ce8998b4f5fcd628000b722b99c43a32c0847110752187503cf080873408658421401001678e0b9ac336f858b5e298a7b10c9198a31a84485354c84310890829833ad54781c5ac2013429eccc02a4c10c86a12b9e527873090c53fc6308ee114e8445e0114b1b8d493001933566691260e46ace11d782c26e354df086474e282d00d60ac865374aa0b484c600d4a4a2a9d05941692887acc3334845094e54058b4479a196e14bf48b35baa91f451192d93474ec70d2b0fbd4d3e4d09bd8ea25a3accbc67b45874acba5a92e56558380e313d2d0920947cb6d8250c5a4d30834c7af1287481b6a843e6bc70c332133018d3 (by decide +kernel))))) (s 110 (s 129 (k3 6 6 13 0x1899adcef109441251709acacd6f9e43007001d24847aa41d82c1a68a23aea35a80029b66982086dd51453b000b31a601adab29abc50e02b9d00510688b4a (by decide +kernel)) (k3 6 9 27 0x5cd923a1e68660512834f95e490ca490fa2ba30edef3513b367f8423291a51d70a2506ad2bc8ab3e4b58440279211531e1b32620dd12dc09c46397c35e63039072c9869f07698c48f5ea81e59e5824b687c5e1108b3a719a2020ffd889469a2d12cc013354b94960a03c3c9125980e83cd0e4f5af28b8829e5789d7e3f5191b1c0b046cd5a193531148496c21a1ef6e48fc95204e22e657040b30a99a7c929da481d0d7035e8c8cc22224c91579f222f2b43d70314349b047b798442665ca23245703e6d93144848a221a3ae598f26b0cd8e255219342c0a30823a70aad543b5918cbacda840e372479ee71f3702c92041219d053a05c051611301542ed4040e31ce9cb25e9069a31ce847a06b7663c1a66b73835e42c3004061bcd00934498ca9763a0ac012ebd1036c7fe701c410e463666aa34f942984a0021904646044304329abc3e4d3ad420a611b934d4f61b4189c8b6e8e0ac5d6499a10319d6f9daca0d180242e0c31707e1cfa290f2b854c610d6bf18e0ca59809205af0212793e699f2dbed79db640092c86f593356719eab2a06b94d4ea1e5702bdff7884cc074b468bc76023f88321248896c0a7622909892ba886d9ca1e153afa61f24b937223a9665348809c575971523c2a7045de77088794c9ae05453ec10cb9d433583664213966391c8d776ed40e357bc2a0e4b9f50f3680351b158d6a3 (by decide +kernel))) (s 115 (s 146 (k3 6 8 21 0x1435c875042dc3814e524b7bd364ab1e2a4981422ef5054b4f8b5cabda07c6d4969d49b9f4b8c55c36ae95e9c268987559f1745462d84c4e566bbe0927a5b09824cebcb4a72a0087f1b863c07772491258afb0d2efc66b248012df0743cc124a5b11123cfa78266f5a814c5551b894a1b7b170502ce1685672d860992485817437d8f4da22c61c84185b9556499605bdb0c15109ad412cd5842661d4b1a8170604dc52e0818899c6153d33a68c16e073e98c4c1bd45a3709bed305b229ef42191459072810ebfab4700039828712cf20c12d58308779300153d30a723 (by decide +kernel)) (k3 6 9 23 0x1cd32b1df4d08482724698e5f0b7d2c7155b06965c9e5981004d93a1216bd24e842ace82a2b8657a810ca2882084d0f015953ace50a8141409e50883cb12c7acf8998a166010603a6b4c09274626664eea7d294a9b90179660751aae3812d60176a5963e37a48d69068e12d4602454e3c3700bad60411414d69eed826e0171e5522af73d1c02dd2017d6f4c70a5e0f59804b5dfcbfde3318b2cc73fc5a71e1b80341aa14716c1a3d189830e70942126a81cc0b5c9521153068706874e556b3c812ad00bed9d8662aaf2d803c4d2f864266191e19e5401a40289beb4c0960397582d05ab034cc68d0f2c8c6f59ad8424b285d0128c7698d2a39330ab298ed86316d1d72b3218849187139a9e892a0a2a58665974b4c984b0a0950b2142e8892515f67f817910c92cb1cf43074cc24b331864003c961337bd4551080bf50a020ef6698a2961467ca075aa335a9cd550c87c5175f0d1ba8a661d3d1ee7812c9130954b0db4cb4dc32afa6a10026ecc2aa5ba4ee040303302b8af5dbc88a2d87cba01258387a34498000486192099bdb188a192844cc1219534cb909834051234ea880868bd6d0abc878e46180f974159d322c2691661b4b4542a7524432f9af1b520d8844e7643c5535827ac8b56c82ae2be5e5aa0d0078b630c6351eb3a614dab (by decide +kernel))) (s 117 (k3 6 8 21 0x113e0cf841abeed52e70935301d210e8dc5a737db61e00d0a7a01780501257253a7a208cb0b0552e3a1106b06e20d2e0520e1a10cbca02f5d61f72bda88012759728051d42b82e134dd8bd66fd1941ceac288172c41c1e187be8b28eb0a3a6d582984daf59102981f20be3ae203a0525243b389ca3c995c3a203a7a694c36b5210d506a0987c2a82e56f5293110571a99a9933984223d051a999d4742a9a6a197e933c082b11a0d5a2aca4afb35c0a1948f04c456a6a7978c23db206bc88b0da64c2b6502e3d7eac1e859cd6a9221bda9802b6591a08995b29cd30d44259e86630429256b3c64401b34724328080e25052d49d2865a0d0b (by decide +kernel)) (k3 6 9 26 0xa58a5d2118fec1cf853ed1d338c0288b7b1896bd53a30a3cab151ae37b9313d14511a414c97721b918b2a0c146c4b59d04989fd4e9324c5a679a292a05c34f245964a3860de031a64b46f3acace9aa236c611f762191d3c25950d2156398a5390eeac007824586453960baf16e7755df65a24e98add10c2b2dbc00e1c3a20f46a9b2e04a5cc2e0b5be439dcf637329c0168304c871aa4bb9351817330f9c610d0053e4b9698f9dc8a70e296b31b144a85a07261a35182548f94a7c5a200278eaa60934afd4e0b793340b34ae947f2150b3c4981c8986c2e151ed39aa7dceb1d77b8d3f959615a094e0d3b004cd0b94140535e3589398033cb5fd4120bd0a845613d3079416459a8d3062452fa17434822989299b01709c20800895e0b44d03ae48082a05515ae4c9391bcd8c34ccae04a6e4828ae8056135858921d30dad5ebb5d649241b4982a984120d13905e423d16354f7a59762ebb1b945194dd094b05525d0c2218660906f596468241bd2bcacf624a4124d7245226dd6ba0f4130e98b36db15d36d86c7a31d0b45ef1645612534159a0438829f03d104d0060b7a825e483041645853 (by decide +kernel)))))) (s 138 (s 73 (s 116 (k3 6 8 18 0x9b5125c8142a984567162c655a09502e19257aa82c2d0814cf7a41213b188eb456452f3234420b8b1083e48102969384c1a18101cf02cf51a7d0b0c4a4296b44a00a0a694d126515d4bb42b2e2169b449d53b47be87608ea6231c2b9e64a8069a5cc6e8ea705b8fb2d4dc938d40b2071d84a14befacd4ab393872ef6a7abb2092966bd494a331a75261892233c17169b2db8c23a21add2073b2765188425b8f26c1603 (by decide +kernel)) (k3 6 9 22 0x1ad5a166132d904a8994e3c858ca14b6d23b2d06f959058c2cf5afa4164b75150a44143c4e012db1b24fc46a63509f1186ac2688f0806a982f1703c36310b06b7678ee506e5eb5a224135f0a343c6bfea47a31656569ea09af166e64614cb314d5b23b23011ab351a018e8d92161794876370c1d6512bb6c23720c363d2b38a2838b58d0b0d426f925633478347201242b30a694d1749d454f2252e1522848e2c083669b72f3645026953b0216986d7a7500964c4eaa258066137128b8ec2a1164b60d241a0e8544e2282866bb34a8a6248522c4524432d22d24ac26d8c10c5f5031666c3cb13a909c46df98218a2829c8cf384bc8124b02388992902106ca0be120099b0c581b4cf1114dc0149b2ea10c5230a694f97d4c11288b2dc93d962059c508812e200aba22400e7945773a4c91161e4525187a310231f291423746ecc6b9e7ca1c7aa1bc3037f115711ea5c1a61183e404125140ddd60b61c2973890a882b0bc8ab9812749a4b77324a619fa1ec398f22df40c5893c894bc9186d02711941614e56d7013a86bc327a8199716b4da616869e7267520922aeab (by decide +kernel))) (s 63 (s 115 (k3 6 8 22 0xe5ca6d69dc86c3205ff4bc661d550682a379516841e72940a9888ae8468d10e4bbf696b46158aaf0a98217d60862d08165d6866641f68d2d3d596b041d6abe2ca80846008a3a9a0d39252ed403855ad4f91bd6909af05987b200e2c7640418cd5f2c329086279f2dd50d12753f28c2c995053decbda4672e8b3c8801c2324f64f260b52b489869079d8e12843a3142749e4458ad126b5a039e249be3c461571af24506847d060b4aa2561c8f504b5a330a9b127a06c60248cd546153f25ab2dab155bd84862d0237c9108fa1e5899e6f4c042d5570325a4b74f80411268c0d90316182a5a35120d694c5221820cc3a0d23303f3357e384a50c004df6b149482aaaf8b (by decide +kernel)) (k3 6 9 28 0x18d4e171c82b640324b08e98d0cd02072c984fdc68069b408d4005985647efe505964a9bcdb2d55fbb51724881d0cd4af252b2487eec474ca8aa747e030a894c46e13f70e15098c00755640374aa9c6c969032a9eb93892100db184cc262115304eb89253a4972498633508196541d2c0065c9255e262771c8dc123a06253aa1500c0c2135ad69fd62344be2bc4aabc79820964a2d00dce989087e3b0d68889d98044f3b59054d2da434474e0b54bb04a89a81ba1769424a623598f424d09cd46b1cd944c47a625ab49b7127a4a654d2c599f4f424d0cba404105461cf315ba5e505c071aae815b77a8839548cfe6b12dfa372c352c982585a92a6031da6c620718e85e794494e214e5d1d514f1127780fe6b347234db74c4c16b4416a93a826d12919895961590d92c0fcb02484250208e2767541370828b98388fc025543838acac091d382d16c8b4466f2a8382524940375a6cc1250043d710b1e6c91d3f57e62494e93a564250474a4b5e94b16445890110fcf13446240a1824ac0082556c31a64b7032448e14819dcf4eb0edc1a900401a5aa44834316db499825e5659e5af2a694c5b21b288e82896b569442018a64a01494fa667524e5cb2c1509c0938a4e5c0273cf2b8449685821d922c435446093810ec91145ab0f4d178b546b9cd09173ac995a580d936009238a0bc70101630ca06d5a020334bc48698894d1549964bea894808c16819d0e2aacab (by decide +kernel))) (s 68 (s 153 (k3 6 9 24 0x386fd0b067a0caa4249604e6815b550c72610d6c58e18643529bb229129c550115a5d4d63d0c69cd2d6dd4536a782b4c83824d19445d088bba0ca49ab29862474e8b5ccf18b15aac1a1255b96587a5a3f41f8c869459524032670984ed30a2f4984eb47a0fa98959f4a36794158f454d2c25d679aa7ac0542a94e05a41159a8d7a42c19a515b33acb003d56e52b47d01dd9952c968fb6db197f026bedb2c7f6b3703b438b42259340b378e0063c5660cea51b840635fa278c492cb7b7dae77f3688686a21b679a9ebde0f15bf50d24ec0d7c30ea71bc1e153d2e066b51a18cfaea1e371ebc287a90983083964dabaaaa0946981e4c0049eeecd9992d716456f0cc27e69550d504a51791d8c5d2589646494062b4032c92ba1a584eaadfaaab2ae16a127e66729088cc46e90a7e9c9844e75557a46a1206619fa9afca02683445939bb361856834d6a5308c9d90953082b8c818bc4e7646c21b2669e009ac40943c4a3b2f984067e6cb81d1527a8f6850498312540b2c2b648715bc2855f1889459418d05bf23ca64eb389a43416033c27a656a366ec8aceb (by decide +kernel)) (s 125 (k3 6 8 20 0x190615825412864be200cb0f00cc2122e6851b6e8b8349412424e20a2d268903199b2df706e4287f376ed092eb8661205cdf345d19e949e21f8804f0acc4956cd1896912700cb7dff2eafb8118615aed7a58022ac178ea80812cf55119a01254b06aaa0205e342a628132b41b5aad125eede5de17f903154aa64e32aeb4b44f2ed105d5ce71a2475415893aef2f76958701cf2aaa1ab381a64a8d595638931464c27d5ce1abe0120ec4a2aa70ca9a422aabf94f12af8c441d4d405cf08926425927280840692a03d0a80cceb (by decide +kernel)) (k3 6 9 25 0x4ed6e693d490d091d8b48608ca0f63b8923cac1b07c227285ce42b080ea18415ba55161250a9891edd27bc29a8d4ad19ad76156eb59903628e4862b7bac2a20625153fa36664c9689494421663b5d8158534064c511b058940dca960b68515999156fb6c72b028c8768b028a9d8546067a0e9237931985494144bab6cb7db33ab4c9d151af9e07058ec361026196c4c18a6afca360b2c212b0cbc6090aa0ec01dab1028f4c65d7f006969ce17db81bda00dc0a5dba7e578425144295ac4fe41c1344ccec610b0a9bed767a90a40243c61893426eb529f894038309bbd1b2b375f403ab292b89026e9317d98269482ac26953f5d3ec0311924c312847f491375664315a8446201206333448755198448ad3e490805805a8c9065c12a2f32430ae8492be6505d0900c22acb9a2d4c88f7c3231689219c75a2cc9346185609016b707d6308716407e41b5cbe510136d064546bc489492cd7058d5988dd0b42218ca82090336202d2a554975250332886ef2a81944c1e97033a62a74d0b45618848100787645153eaa885e90a41aa10e22201246170c8e9d16ab5f86afdd06542a4a667990e10ff6924dc122a304c813596faebece0c999a993f76e4ad02609aa5ad13f2420735a1a83385b23c00d2cf6ad2478008c4ac2b55a832839a4045a0ad46091d3acef39824c4fdf28092454f282dd4873036f81bc180024fdfa80924dc90844aca2a2d129bcdb3f8017dca8ace06e3 (by decide +kernel)))) (k3 6 9 23 0x456a6000a99681098349ee1412b2425a108a3c5220c844c61ab0a86b4a867bdb602612549592c8a992d5e80a6f04969df77e90ba81be9085a76798c79509d59ced42206a0ae55620b35b40e889449da543a225810b4fad0bf24c3aa03434d0681080d14f227640965e38b41be0c89998566034c1d390431192073ce47590da64767642388e9096929557650c0510103681078a475d504c5f5a241804c2aa310d14698c04820c441035cf30da0942066cb4c922db59008f4acd28491549d646045a614ca929cedf01c610148996282adc1547caf199a043910beac5121fc38d80b5d2b41300674c26a131099c4c1a4a5c8cd698a2720d16b4b41d7263156679fe4c0836193b098c3c9a07d6195d5015fa32ea6d27186c44a66352885b8c1e231048748425da973ef32eae5274848a846289b158022aef2095483a1751802315d1d0c89c3a4a640d6a50e880d152c48c721d0881989180d266234284cf0e7d0cc2074240025ab3c9a81a9e83864c0968d78258e625110751c705bf3 (by decide +kernel))))) (s 78 (s 148 (s 129 (k3 6 8 22 0x62a128d0aeccd268ee3cd62ea874f474ca928999ca15051746159f81a154d7c0d6d1cea558885c13176765ad4932da20e1d5a50ba5108e96b9aecd4d314454b5630e2901fcb0490ed7be890b35ba44679fa0c8eb3a6f350b0f05bf301ab41ac2cb403707c006952177a51693af441ac2cecc79c26806036c721732f8806e9d6acb6adb24781e01478c4446139c129b301661d2de148ad085b57e64f86182cf0d22f0d875a118dd22f10998033a7c4e356fb2d2b79ae2ff291931209d40310730311c4d411f985273f475e4bfbdd29283262430c3cd326218e0a485bcd50c47a291d6acde6992959623 (by decide +kernel)) (s 147 (k3 6 9 24 0x79be440eb13a30103ad2d0878037443188ea5bf0b2325244ca07ac540e29af81d696b4b4e26c12a598991a38ec41232cb32007b60b4b5a0e63b6041fbcb6dac2a1d25569b9766a0076304b109ab74e165af23236310ed3619215acd039819c874345669416b51593176b55b66a5c753bdd156458d834561907128b484b4f2426993e108134ac7a0d2d2e45afa20e42184c5600fc8e9e6518a58ed42856b71bf30c851103a9233a4a9691cd525aed41fc3c2a70d203f9014140c98d5f5a0d54b82074326d4e4360e75a808d9c921bd73592d6e2314802d20e3c86715708382636568941a62220a1b1c31332567837d4f999297e4d86420a5444c5600c68698cd00a404e0a885d6508983407bf1a8eb9e68adfa2a9a7b32c05143f1aba93a910572a4db9c12fc1c712d694d0a5863468847c3a8da6204b3b2e23a7eb454c426a7338087d293cd2b (by decide +kernel)) (s 84 (k3 6 7 19 0x18b75b4ac9087b6685c42327bd094a35b88c1127324ee59189a3d735a66ced4b2d1912d302ec97109efa041a689b1e749d9a34211664e899c4842a6c5c0399e5098b81d356b47370502a2675024ce28a224d6748c4c9d4b311b64d874208be59a2daf44d3908bd4b3ece8b17070061b372111d1538438c5cf3 (by decide +kernel)) (s 75 (k3 6 8 18 0x234eba842b3c18d43c03d69f8f35b8fdc0b8ad31d133456984627b53c91925faf12d371ba07822787453d41924fa1aa9d2353425034067c5834687c14d052d4212702965a567935a4c5a31a4ca21dc3fb8b4cad157714704ec7999e19d38635a8ef52fc6b93e88a79dc9ac4f932a1061270266c9a2750ee3ae615b9d13169a8d5c5a13edd29bda80cf0759b28aeae556654e11942865775618d39f9e5af5ca811c8adc8a0bb8334e9b170c2a7e7864cd32b5dc457e7ea4592b2a6251bedf2fa4c5a4dcc86c727a28183e2b74a762d71603 (by decide +kernel)) (s 57 (k3 6 9 21 0x525583cdcc14f3d26ac740935081a32b11534b562d1f80344f024a9e496a34c25189583451c39528fce52a398958871bd395a24d420e958344ca8e2be20cd329bd58a0a80680dea6a65413605512855a52b4cb1135aa66f51ab1c72cd978a8904ea7381091d03068d422182756b1b8e7b6c04d420a9c535c3d4e7023a4a2a084a74b2781258978d0a8237e829a18a09d43450e39e65910948588d7da4c4e2175411c67404cc5668bccee27108a92f42370a90412b2d4b15a9c2615717246874d4e0c43c663d01874c472539a420e8a929f2598743482c768adf611184a4d7f4e48ae0d962cd8734d834f8a798ed2a3516bf08a3a026e71349e90c1d989c3ae20e60b8af4c0982d52f9cc7af0c529211ab3d5d0ade9894529af542770e88be89b150c685a6d52a237221783 (by decide +kernel)) (s 48 (k3 6 9 23 0x42e7860be0e158925ea8f26fd53a4d0d32a560801a11d132590bf55921c632627109ced5049b50819e925495a48875ca9046286d4d00da22d382116848d86289d851b4a83a1273a6fd21184e13301ff36490e23c4432fad29639d0ab20cd190f5154b1092b64c1cc210330754c56f31cf64d4fb5092b1117e6768a3e8c3a4940f3247b32208b4541c09458ce690a96ed7719b9338211cd11ad7d76946e54e664e3a2731dae42242a2da273f894b5c2870b54d2111301a9699b3ca9f8634c21151ad4e6e3653a42a2825a92c5617eb9ef694a6444e182a850a411b3d8543c10d544449ad096806a33cf14f296805018e38202426ca70a98b1bed33342c254d0899842ac991568025163726769727d130a886d0da65c5a5190d1a505af5fbd888865a27347f11562a34fd7e946acc66a580f5498b48583f5a512a2e08b844a1eba5e670e75e650b05424ae598ad5296230c818235069b07935ed16a8f24797bc8b8312d696e305338334866a933079a4acf06034c70e28489d0829e67b60b68a30d369c541eb3239a69353dc8998e0e45a99a75c972509b790a316f44998a25a62f56868cb7b473210e19ca30180d6a4209399a4b5c14624d801b34ae076fb (by decide +kernel)) (k3 6 8 21 0x1640f4294910f0989ce215211f00895ad1f9c93a09e04953c4292e93c499e034624e11168185cf48872b3e8f6cdf8b90ebbf34aa5ba55411c0dc6997e2b2a869627270ea460f1697c839b1986108993cf8b728534d5e65987dec75fe26711d550478321af4c45c10518a9c15695079a4518c6e7b8d5d4e442091526b110889e4d0d301b4b446ace06fb669002685168c847a09a8e9b41a63b4880456660a85339a06169df702089af8b4215ab41a15257026603 (by decide +kernel)))))))) (s 116 (k3 6 8 19 0x34d20812f620dba5294250958d252230719551a517a5d5b43aec4e3c24a635a0f6cd2304fe4c4a3f08c836f37624a51146871f845c5c094d4ed244034a7578a6582811102b3cc801a464c899d0dae4106a8202145a86e4d109ced260d50d661193565586559801243f1a10e66b03e3842d6b0cb9dd588d5806b0a4b04fa9d34a39ccbc35373027354cf169fc02dac21a5bfe299507e0f83403207b582d3130a9980a6873eadd9c4df236085af53e2700085668c660656a0514909b08d566d4421130ef2f79b185145089ad148828e13894d54c6ab3c197144d8322342c4b (by decide +kernel)) (k3 6 9 24 0x4b7c401a39e0864256d80b80d2a5185d9565081ba56016b93010093a429da6b9c47414b6c1cd2bb92897996854db449778d10502480a9a4de1ad664cacba846d942661f0e969c834050a33098450069a5cb12b854cab70620f8b4b0ba9c255b64af8b4c33f080854e79f973b679008a88c9e8d9326af7facf4120230ab0f44a068816819809caaad0331a232c80096eaf45a7e1ab7488f4833482472090821870a959d08f1133c304bcab92124d3d1504853c04846d474c55811040726f55e24ae01d253a4f851a0a8858a68f1ab9da1eb68cc80cb34d484d0546e03312b2cf69d20592b2471e6d40301ba0a8453545b485d90188655035a368e9d5a484e3921a4f3f49d116918b41559093252bb3099a169a454bd553aaca09e04be1434ab11ab302d26b01272011572b0fa2a5ae0040323fe409b89c32a2726deb4f40ba312e50a702cb2cf03a64dd503cc28ae51a65349b2718941d6402b8a48b4a7b99226104bfd5983565c41c329275786005859ede2826802321a60ca6e8a250643471e4d6a92e42946b01b2de04435a1923cd82520e79bb3 (by decide +kernel)))) (s 110 (k3 6 8 20 0x63a22b695c03f91d5579236c15003c95540d08b92c028cc119488c8dcb2c8fa5cd163c4f523108dce64d0892d522472553b08b11a252d078ec11e89e21d0454da6384f46691e093b7d80e0e836aa5bbb099ee6ab5304de86423cc4cb4d83cae416258f42721a7463c54d71d9bd301b25e9e964e4326aa67d2145614e498ad82e25879b94748a45047414f26e596f9da610a30526844975c9611f58a4b69647414d16381d1215d68aa7991b96792d8208b2718570af7c0d3631093b05bdc2632e9ef6e52529e9aca6005611e3a022a6149ce24511779364d6796e0adb1548410dc92c2990d15093445c3b80b747e55579016454c6b (by decide +kernel)) (s 74 (k3 6 8 18 0x64f1089c85099ace163402370b3810c5c515c28d34090028fcf801070a8030ced008e82a04121225e20b7979af814192a273300cecb0cbf04203ac50ac282a02ca06c37d5e9906c2203a0a3e3a46bf051b2498e1640462c1ae4b0e94bea0586bc40168a41f222a20b141c793ea29ab369a256989814ca6a412b2ca2aea7314ae3b22ac7381064158cde27024d5c6a41153c7998ab0832501a16234b254020e7006799e21004d471f89c8d0101568a80cecb7cf1071c5920ca6cb200f00b84958e021315bf8b1fe44572c611001006235f2b480eaeac6fce6b (by decide +kernel)) (k3 6 9 29 0x251a71185e01350692b54688311611f034990d2db1a40743cae9c20c5408c119cd8a0272082ef4c3220c24b31e4d75902751900527a70208b557652a82c8c7772ae29bd320c9bc498570ccc1c3b58c6170c21510c762935a26737562090c126638615c4b5fd6185c32a2c67b2d7230186303a27b7109d00aea85a0dc0990641c3886b2aaac0a170895cf94480e90ac9a862589592d9a0a5e0f22904002019534da498c4b00150aed0c10e249170120cc2a5895c16acac9002125dd988f88132443c4045049211828c0ce5897894ac5400a21e0c4b2ab47c0818c031260a5dcc85440601448863cf2b2d54075152cf8af8026bf4c51d4171587c98c152b7ac2210cd4263128020052145106c9421a10df9ad67b51224f25821de26b11b6369b918b94286bd81cf00c7e19556299a5662dd49f63c571296540f2d554f4e96d52af70d482595dec40cdeb6e695cb5aad3388258e219b41c8e20894d59c97ad2355bf482052f1445e38566031e68406083dbcac5b670fcea0671207a9a71b25608f1d7d597842e36c51163614d92c86b5b6d75823d0ef1e0f620cd534941220c2880640fec620c90b2dd988c56925f880eb697494464138baa42151ed06317ca09823d2c011599510b2f94932f3f9e5a3604705853 (by decide +kernel)))))))))))),
   (s 105 (s 115 (s 79 (k4 6 7 20 0x3931554c3469887915192e77361548ce1a0043a73f02ad9794f5d4ac55170d71857a945424b941cbc2aa3a745ca70b019316a97189855455d66305c23210c414d649745497559ed409c2e644c4031db2c2261d5b5ae6af25d8c1e60220230ba91a5c327e0f318e44e370445e44cb4c2210242481f2ed76362d2cd500fe6e3954d32f6af6e16e3 (by decide +kernel)) (k4 6 9 20 0x266ea60292a8e9ca5294361672631324ce8119343e31d284c3a053f26daa456301aa167b2d5821d14bd9301b36901509767caa844b2daba614cc847592efe3b82253ec63b87a3b3c3f246100ce889ca46e978402c7ee241dbe0387547c8dd900568d63364610f22cee0ce405c01b950c458da685090983b5f8c311b414d6b5da8302d32469000c96ab3996482abda0da1341b2765561354be160371b7152b5f4224e2aa91c1de1444f4f36e12012087ca06e55457a325a06a34ec0e64b8580c86a906828409088f9b5d8d3341f91922dc907b328384b847ce1681288ca68a440358772d2ea9c4a9f7b22e2ad77705c0e61421d9a006c34af576896b91543b5f83afabd541841c0147ea98aad4bcedb29147a64d914a40618c79ea04eeb55b262792b0cf34421e1f347537c991125faaf41dfa5597d4d2d13848481cf6cd540c0dc121d33ce939eb5a5166c832ecb774272eaa863c2221b944494221646889d49155e10963dd5aca52077952a4e20cc9292a25ab214fbb94d0ca8629ba4d1381445c48c4f5428d903a980ec63b5522b83894d60922b2b0528a4f92558ed05296269bc52f550312c467b6a9b8e7a51691909d08899f47aea58f1b6892aacbeae4b (by decide +kernel))) (s 79 (k4 6 9 23 0x6aa269e584146c4a546322a3cd8a2a7928b29b2541798f5412811493d37165bed0aca92b3ce961d5c644e368784a0ca5489f852d9418a4bcaa3ad528b75a06437d1f8474fe833540326859633940c7092a69c7005ea48b9cd623a52f2517f93a1bf3820a351f344e1d3fa7e529e01837e7286119110c66adc71b96896668c4e169b050644465a242a01755e265c2813606b9bd57c4906889c51ab822622e09301cad502189c800922f86590b354199cdd500248a1158ca8bcd511b128d502703d2f525544d4f2628185fcf43f364200925e244024568d8b2c24d146f01815aaf9cb914b9ce4319a46979bca27a57ef2819cdf394450c3169bcfa2451c153aafad53f97a7df0244d7b4837299c8ada81e7b0522a75444bad2857232b1b8455182e7079736e8aa8bfad28004f32d49645ec00954250169f2447b7e984821109531c733c70a15028b0a26b8e828ea8c889b9765caeb94c072c25ab3e9675ea4596180f36b4f6265ae3c1bf3 (by decide +kernel)) (s 88 (k4 6 8 22 0x19ac58502480bfd149c88b54cfe3bf00941e40828c269f82cf562bc401a9a7e491d3e80983189f52728f1d85310a2bce0b10331920c2a1f76618ccb96c08b0b65a5cc0aca94c8091574ccdf27255f66f8c8865f0dc31314eb00a3987870c9f99d6391e0108894521d1f8e5f5e5ce7c9e8842902553802fd7d5999163a553159f1405e15255e22bf939feb0a15339a0de6bec991513909701454f42a192cb39ba4328bd33e32a7d7db509cb59a0c32017d4c782324da622b22a5519201260156bdc49be6a96b09b23c2d110b36b (by decide +kernel)) (k4 6 9 25 0x2a0d800485b4e848041ce1390104927d1743e94a638cc724f62a184037195e094c5281065a668b969960c4092a8039112f3949d3f3655e00160101224c12a238c4245e0d6fcd2e9656d080a04b92324c89e59d3e473c50c3da914e49ace017c104960cb6815324fe1d227e1f9482abebd2317ca19c0a24da671d45f0568f0db8149715a90eb79a9c6a22f0f1f4aca04464ec80e0808819e57393bf0800574292562939ca2f01a66556a04bd23211d250be8aa88890a692f882a88ba57d695060a4ce4ed4a8aceb7cb65e6a9228eba2c52953503026f90a2a1e09012d20c182406fcdd8834ab8e6c5108150422a93cd85ce56ae446da0ccd9c3419c761d6f36eb9b71a026493627142100d54a8299c7636d1be6b38ec2cf04a1d0993400469106f02dd88089a9e572b549a270e974c46bb488b9c306cb40ba71d835808aa8012538442332f52141c50f4a23a7e62903dc8524401543b9e8441c1103767d22b9016735e6c4dd2016ad38404f6b14912b38f346cba08d004434c9a5024b12763 (by decide +kernel))))) (s 115 (s 117 (s 83 (k4 6 9 19 0x6c1800d7dcf5b9e4d7d1686100b2d7bd3d02aebea121ac8b93642be583452d0028f61ca2700c3a8160028512c6f41575a28555189ec72a3ec30b25d18c49e264eac41fd94657472e935c25363704a8b1185b0d51678a20aa4b5770458c018bad152845c290f65813911951fd5e88ac73428bcd1581c46ea913f4608a5611350a558d5a1cb14dae872c4745a2d60d40320614992d8a6306a592aac5223796115131e3512d158e7e0b82aa4a1c54014d8721e2d1483f9e849b1346f3028ca387c7ab0e4a456745aaa93a850e980d22bc7752c0a6a7572566a41218c56858624b168a40a6a01e224ab4ab004391a2d9147524aea521f72230c2369d084d30a2949eb6491a010e59a688a493c01ad2104565dbaa8ca4c3a888c0d09312d7307c2a248eab2eb3604a9825c88c9269940f0a2a412a9301e2a5a7e8eab (by decide +kernel)) (k4 6 9 26 0x292651963e099c609c01a51cbca56489423da2ea46722ae88930dcedba45e5e48e564a24134b084b0a61c3cf9391061489643b590c2cf6e116051ad562d251674fa04d80e4807b18f482987309089539446085d5d82119c211e0cd28e2e7494941c9291c0a61cc286820dcaaa21de920c211635ce12ab78c3ab12cebc5ba0a070022915571038e43df0b40a98122b8246258fabd68972e190324570284f7211b8443c001b0c15a8c6b9eeb498090d114a849e0c38428719c387086735e6f374f44c292692c811ac4ec0f96b2c0a7a2f298c3699e1a849741e0559116ce490684fe474649163a271c7a33e60d16e30d2ae5117954246ac72f7222d249e1167096dd5578461a3b1e24359b3c16d6597912a459a412292f3ba0a6e9244154c06948237daa5ea95315e16034af933785230abc1ab0d28161284531544f362f18fe402c18c49c11a8336cf4a03bcd0060cf61f5586242e485618943e4f550c0231ac7683211275596c40e42e66cb6a08de6b7079c4801c32120608a1d56fb548c58222e033f2e485d56212c32212e3909304f4e082223d43352e585e723870381398d1250e586149bd6792e412a8bc0e757e6813102109d7879621912a108f08e33ce52022dcbc0798e070174b69246a2224d0173ae58d7283cd10172e84cd221e235b990aa82070464b67a189629120f24879721ac46a534baa13ca648a4ce08422271e8e0b (by decide +kernel))) (s 129 (s 93 (k4 6 8 17 0xb4c91131117d394574c349498ad39ef44525cb3c2e655d0530c96f82271f2c9513b6296c9222902a55d8a49cda18c02205d74b4a3309e6f360082e1b752557f360171687f45491162922303da22bba91b1c20d1beeec806c8aa1af301d2768ccc1dc92605c7daa56c2e2d7764730a8a36e29a26f24aa949aab816532891cc2270e81c9282f462b44bbc85916814448a4f056885cbbc79af36b (by decide +kernel)) (s 69 (k4 6 8 20 0x336e9e0b6a8859060c95e0d028c0868d34b21ca9c8a495567379ca4c1e744eb04bc615575e2d1589e696e5d731497306dd7bc1a31348fb9065767835085bddf1993eab903582b910b48f3758b038bceb2a4423e5b3c1107226c970301eaa1690d2cd902179b10b88d508311e48148af174cbe06b0e7176c520ad90e470a4f1ab7589416d3748690a1421e704459cbaf4bb2d8446cf1a91eb9498f1c55420a410c48ace44d727ae4b52f920b416972499cb39f310eac48e0718106dc7177c954e7911131099925004fbe38cae4b32c9871621eb85b041fde0720b4505a25df08679102caa39072086f5d22af8bccab (by decide +kernel)) (k4 6 9 22 0x3d2e1282b05e9afcc474e2f4bd644e14bb6e870f9546c22d180df08c3e18620a115f0062b7c6a1572b7d3242dc6b8a62683526d0926d522d298156caa3c80e56d51b34948f4a5d814b8aa7a0a312f855e8da04e882629a617ce552257625ab2be30da7261cfb3e9bdd17d12ab0a09a45fa5c58267b43dc5254c36a460e00a625a46296900a6556d30bacb9fe4e815ec260d68b7196794905c90e3720f625ad16005d6d03b4d4d0bc1556b49895eeb4855caf855e2af71a71065b99505a96b56b407611e3ef905e4d4ba42d1d676b1e72b587e959b950455a24e88534d28ccd2ab4ae3374a0b12f9247a0f6e397616936f510d20e096d759c035a4c4b4e9ea44a557a392e06090a16df04484b90895575851c29719927a0a714b0ab3caf3a98a488760b6ddfc4f06395208079196222e2dc213d2f007036094a42ed72760f10a086aeb3615230555e8f3988f9738694a13304b34aeb287bb0725909f9c0db60998c0218000b65cd3011af39504ebf9012d361940205975911d6a82c206c2e38c1fe506d52c668b211f1079b26a834f3446c48be4a59444233965f8dd6d91185c563b005d59fe4c3e2c3697185870b5cf3 (by decide +kernel)))) (s 93 (k4 6 9 25 0x522c822d37944808f6e790d4aef248270a67c51b441461ad7afd3c8e925e2b52443c0a9020f3c51028630a090254cee0e8e5ad3b3a48d5d0545f243a4f016e119cf874767a38db658985ce205410592433c72c2094411e1dc829640e612d764b82cce496bc04b91482887b5bcd92c20a1e0d728b0f81cc2aa1a5e38c73ddc5b28dc1c1078352b5688900d7e7061c9e6112671fae708a79ec266158de9aa9155491722979991ef3c5e05799cbcd835e36238bc0a8ab2ce60305b84443525e76ad16c0f77205f639f8ca1c016cb1e3cbdd64b224400d105e58ce7b591305a15150f9188e980287cf1e5c20a45086240f5e69dcdc51eb9aee4421da8518dcbcc8cef1553c0e1159e8f463b0731ccaaa4124fa1861acdc2718e68f4a270c0a6ab7608f467b46718c0c51444e02f05b6ca0c460690754ec95765d0460375a34216945d818dad499ad8eb292766d265e985401c39161c5e31ec7a946c25abab03c25ad545558d3003c2e5b7355b89c1e6d6f9726e52609caab4a0d68c47030da4425b597a30f689c2240dd83461368f39e68adcb16a02c9d83c6192a9095284590118d166c95728d58f2922c522911146ca3b3c2e782a7c012585071e3b1f9b5f8f4b (by decide +kernel)) (s 135 (k4 6 7 19 0x721563ce63582b75924de1866667b90c6b8aaa1ae6bbe918c014942220d324a99fa0531aeaea83843b002c0f095ec6635860851c9d74412aaeb5860845f236af988e1d0202b8739648d422058dc105af1b154e0850cd443ac5503a69790812c56f941cc0d353966a43da92cebc282 (by decide +kernel)) (k4 6 9 25 0x6995e3e6b33c18e5044469725aed3cbc5b32498065eba180dba0e111317874ea73f9605b248d9d4ec6165f96cd0e0d48c1a31182af019b5da9edf271c5fa811c1cd2e2935368e02b8f4280f565cd784242a040e18f084254320e4da764a8124920b83c70416b9e60952ce2e42ba4a10d1c9b820b7fa8574287884a4b20e19443928d9531b521053704287e33aef32711d5608650b02a6fc24a091abf1b96192f94e4d00086a32c80ad0c4b8bf1ed1ab85ac16f558c54002c7162c0a4de940a84a32cb8fea5ae489548c40d6500a7ac5456f804e6451b029782340e79ad9e93c0b9c1565c17b46b7dc02d6d332c491a853520b6ac3d6eb3ccd6c6041c5f8f399a91de81471d515bc4009758a92a1df3ce558933046931c2326602f7728d804999e40a7d4e1f965ed1d7e36c1001eb14e5b54cd70f40a85a4b1c2345a5cb2e6b1590f98a809c91c7b10d08b0030062a2c8ae275e3e460c7a743ccbe4fb80f0111052a3d9e92d780a95fa8984482cb0494a833c7a441a092e7948068190473c66f502c13884efc2e2530649597ab437a705b132264a236cb024df848a200844534d95781309a93814e2c69438a060a4081c814792d06a9711b6d172c95159604d10382d78098037913cee41e2935fcb6579427a355ac0ec08cc3b38cd56250a4423cf551c8acebda59a346ce3c58cc5bd82f1e8182ac38a68d4b0f4e21836e2ca1a02ad4cd73cf4b (by decide +kernel)))))) (s 125 (s 129 (s 109 (k4 6 9 23 0x5c9800a4841e113cfa441c436532e9a0458c50386175c2880051fadf03786b8600a7ae12e41c2a6a5e7f9d85a45009740a2c5a285abbe68421f34b00294e942d0852e8bd019951678cc5d0014b2278f02c8872ed3e3280b5a22f56007a0c6a4d5357e892453c7f1d89b70687206540cdc005c51c945ff3c2968c020291dc2100858d342a2804a2d19e06ba5afdc4d137dde721b0abc0f30ca9ee4f02c6a050cd401c116361e547e8008ba18592d055965608aaf988cbac86a306bcf444347f2d592a6aa8b7be5359cc16110d28cd9e50cd25bdce4d60b1184441947c3c68b1c5583e575913456ac95923659c30373c8028450e711065c02e9488a94df83165172caeb592351982c9141a229adc8a5dcd522248e20f06b2acbc663e2d06eb0d8e2491491b14915565b0224b1d6b00ee43a5845647ce1ad110ee439850d6915986cd5206ac564031cd91046bce52cb147084f47c2e5d2001b4d7a257aa04474e548bf8d85d22b2b046674ec202149a96034ce5caae5bad81d386a118ba7a960f3d18d3 (by decide +kernel)) (k4 6 9 23 0x5b4695ce0ec4675411d34d4af045c9a2a22478f51a9700a853658a4b42a0175d1eaae940072a82164de148cae5a6a2c6869a0a68d651583481a2ebaad49cab492a622dd6451190259e2995fb823c5bd40d22d4b59a1444f5c4a2e8060b5574f415034663c549e25924b43acbef69d39e4505b0d36280cd328f8a0f22b04eb29823012cb1dd3438d1e65e2c9142e8a45084d785b659c40a4a04c416ab6bf452d28f45ca6031c0d0a4c78bc354a2aa66f5a22300b28f53fc96884d0c194dbf8960f3304156e812e47c2a2d22883477322018a8f0c2f31a7d4f9688794c365e6207c1a5a2a805342a3215d5fae28d6524fb4e59231d338a0ae2e568a4a28150078550357944a4deb52d06f8e3d8350ce74d1ff325b4cf123b803578149040f979828690b28a5f33411324af00b (by decide +kernel))) (s 117 (k4 6 9 23 0x65910474032acfa2cbc896c9f8006a4f6e2f3866496c7a20b55d270caa8c545a4718809a933783318979874a58fa8ebf3059730ac7394a45de4fe0e470c40c4a6546382eea40628eb364aab9ce40648253ad97890584d22e047826f0666a3b1d4d50cc9cf0fab8aeb28b541c3e290b10292ea8b251ae049edc20e19823786cb544440ebe50e0e647058d331a95841a782a11ec90661109c9860066e2d3101cf4221133eaa5a3421fb32075385a7e5dd55028e27cb2a173e1e128124ba47e6e86920b9cd0c806a963cc7830cb702f21c8ca1e5c781a146082deb09b75896580959539750263aa00e5cb008565b16597910707465aa5538cfc2d1c82c6af2595864cab9d7e801d9ea89a4198a8b2da634270030680e3d6094054ca427214994da06ad436050e52b82314bd27752972f41082d9285a3d8140089514e84faaf2f59044d9deacbab8609082c19d27c02006b46492eb14c6237d402328bb2150868faf1347b308603003448fd2acaaed69377042cb1a623 (by decide +kernel)) (s 114 (k4 6 9 21 0x4b7ca99e0cb6a4f2ca8c96f824c6c5a41e1b546e324f64c28c96a30e84514d783378ee791541ec519680c500505f9757809787930220db640c60a455acdd0797e3ab8c853810d32c307a03347a1eacc01b568a41a8e400a325a71f528e79d64d3e5a0d9b85bc9341c10c3cd2475794d719dae1baa3e1faa26a0c38a3538f4a29a68b4b96c0c55039934392771a03ac0b59a556573a5715cbc1237616778615bbb0186c0ae0b31a8059e7fe4a901df658cb0548fbe51de43050dc23808988efeae105d928da3b80a10a2f206759d0ecf6bc7eb543a0fe2a6e39d805342032c53dbea44c69c7e4d044394e4d02883323ad8ac8182d47c5b2e9d8b838da4546aca2ec992292b54cb299b4a5825cbf5a81b8e2028c105bd603512c2876444cd1cb91029828d26996f4852b354a0d053bbcd08265c67442864ad8e1096b4481d3cba48d4b32844dcbc099f10401b01cad904f590e31a6084f4c1586f8d282a571f352993431359b14baca1113b2c968501579143cce6e0d521a15d62b25148c5116c0a3ea0a251136db4c5daa495e31e18f6b552276481a518b5e835e24252d60f4623 (by decide +kernel)) (s 135 (k4 6 9 22 0x367cbe99b965c9001015c8a3912b32705239609c40bbd47a1ac79f0098107a9c0e3c417d28debfcc939131e9191469f49d40f1a2d5a4a000c41af056462ab4a355e22d0b2eb752f229e992d0f5d56003b0894b912be22935c508feb858908a8870f292ca8a1a3a746e901a509fc7cd4af2929003c3d66307aa4b8572cb657bae56993b66cb2b408430051d99b5c875d0cd2cbb405f925d8fe91d0d666b59a62b982a34812d2b08013c1e7e1a658f8088f7ad00b014e074839c909ce5159f54d197024f9689beed4324a0d5105369b5441bc3af220f442b181a680d6b359a7d071ca0270e85432426ea34e092bc62e2500194435242233ab462d111315032ea5a3ac8988c72e442ba31543e6adaa051280c30834e59fa9123926e83eb0230cb267f85ac933421804cb03e1d085d282d553079923db2a8fc9a806168c9038d966828b441c551099469c150890980d02351cf3 (by decide +kernel)) (s 138 (s 109 (k4 6 8 21 0xaa4c45da42c3f314a854815591f3b195c5fe6c8046589c795b5c788da2302db8ac801f009e5c37a32fc6bc0713f43c466519ee226d02ad1c58b3aa4cad35e6a931794c33e85f17699e55c41fc43af86c1678ca5ab4c4735de6c004dbe02859e2a7369c8009d984b64ab7eac886147a0d30a5a6737c21009ce48e45295a58ceb5add482f232bb483490798c0e48ead08058aa0a1d15205af92eb473ac7f0517066f96b4237e8010764190ad08009af38b81a8179c302c77a67dd0c0115270806d21c1c699e2dd669010a26eb109816d0091accd222ed6acb38f6206921c58b362ed281fb8e4d88c21c5d90d6d752a50332f9a43231b4e33acd24133c38988045c40e3027891a20e72623e0a88b6b01a046a3 (by decide +kernel)) (k4 6 9 24 0x596a40820485735149359980098c41d4b7c81a7e98a40440f33cf0414cc8a3ae3204f8bda39b45f515b4012b455af5404da4bcab88162a04165c0a7acd26a80f84c9a002cee0c88b9fa741f008f5b8d80840e6d39cf8046600e2d4623487d5f6c0e4521540a55421c19f64fc21c5826b021d75465f8431364acd0f642146f200ca59717c0a6d921099e0a2f424dfbd4b0680045d9e45e8694f33f9804eafc669b1e780351520b6c532964308c7a9a1052f56d97aa159517aafc9a309c3aa16356fd76445c268f91bd3c1540ba382d788b0199c238348cfa5e131c05110067fb1282df42f089f80482b1f502847c00047ae328414c06358bea4838148084d11a4228d651403d023c53280f804718245a131bfc6a5c32815480d980f8b5188d5e02cdff52c30d4f1154700bcd4850d006251d8fa986f82e48bdb2259478e757e51ba0fc0726b05bfd4728c14eac61938a25d1248a0d17146bc5cc948f201f1605b13 (by decide +kernel))) (k4 6 9 24 0xe93be84d49194159fc8023315d4ef322d6334389c326d1df3402a8ecb2e2c369dea3e0bc94d538fda324cf1552c8c681400c1f299c09cf38a2cc132c0ba2001c6d28910404e2f947bdd6d0124401a6944ac5e5020ff4813433146f5ae4c59147c7b384af506fd4dc5a1091e5d5025096fa0f4aa42007a155e22bcfae6bec9092a0c108a9e82bc5d6d005182fb3cae8825623457a9a32254d14b3e24de3c89063d5ed55283ad52693a7919111b2e84712f145e42bb2de8d2a018bc0afaeaa0bb67a981bd7bf0d804a2c1a93194a1f8ea97903676ad7527189c280d0aa1704051f9833e011460af414f0a7f299f47795e4528a43d2f3e1ce80d985053eb82d26d302a28045ca94132f8cc6840005a6d822d159cc2a04a9733a8a9f91482650e200005d17e1d2a7d140e61579450c6849ad89ae405b348341ef74a5044548f9eb458362478f627a9c9f3e065f8eab3323c626abacc50c62bb47e78a2fa68570b2c7cfaf97e94b9acd3e21263420155e4e0f6fd6845ac13231e98e28554d70004a9c61eb34b432822f7aa312071e0c0b25062536bc273e8c532680554a509f423d5a1b4471c60047cc1d298daccf1370470b768c013fa71a8e79953 (by decide +kernel))))))) (s 95 (s 117 (k4 6 9 23 0x21b5524c3e42939387b5fa414c6ad659a520c89587cd386210f81ab5e641c120aecc40e06982d05a040b4080509a6c4d585761971574802edaa56214062ca84b610a20aa1708356ccaa1a624a325a846464d7128014313eb0225aa186b137cdf128a018aa34c4d48842cd8b9049a4a1f95eb3dd0f1e653852cf304066500f49569d1c0d6957efad0613728c780e30989a86aec75b5c929d596dc24a50fbe0394cd5385390d00764f5d8d7a0deac0a6a74a7089892886cd2d0190246e40053082b4a5025a3c2685805c2e1fa40c9ae0a99a5d3d1c3d7658f364da89292461e0cb5ca251938e79aa990091b65bd654d16bd19e7cbe2509ed4a93005a861a6638e705715434ddf0b2e655909564c291809151599434e87838532011570513fea98dc4084d494043df282fd222a4e5177401c326a148c4b1d082f731dda88858ac804b3465cd8ea851cb202a52a722d306559097aa8565c39e70079f24c590c805d7902a7490a131cac50d36310d3120696619287423e5d1c4001b0dc6a8e1a188d3e492cfc002050410932a8a3520d354954d40e38e589470b00030c9214543deea01539526332687cca425480e0f855c8a19ad518526f5893 (by decide +kernel)) (s 121 (k4 6 8 24 0x2c03002c844cd4e0500591f23881c98a5398c90802804e21900b82b5a593b53d071029fe864e1056ac404f41cc200d4c08858adca294041a610938a50328a3020145644f526493902afa622e52a110667131550deedae481d9e2a84fa010772714500a2889b013850f88358829651402c1f0414a04d4788cda26e5d10989038c08c88cd10693864029820b2a76a840e51002004c5e922716c7a6246854644a6905008010b82699fa7241fc44029073215600054c3237b10158dd6985600320ad7a19009b912b164bd00c4e4d580d6230058361c33953e013a8a829c02d02f7287e1004285522b4d14e06361de4cf80f8044222c00f4514dc957034054c926c0a50c515893 (by decide +kernel)) (s 109 (s 129 (k4 6 9 26 0x92340112e0ce474707c1088a16f42bc535f82100ed59804420d1569353a1ba91c9984f234d96351a90b424a4f224551cc33c7220a10c0d344b008c42de622158a3b880cd5189ab69c793386021836588cae350c8542588a085bced3674d530b5ce52d9dee2c5a0afa918e452d950990de2096028c210580e5e625b2b0a4e4c290807880717ca1614aab0f35e55ad344b955731144212c62b6238b4641a0085dd69b72abb80250a2d132b822c212d0ab0c9914bd2c978f2181a8c425c5db909c658e72193bcb7772425aeb423c653638b56106ac0b29bd7d90410b001c15ea96af9844d36d918d201bc302d5d6965301195a6a018040ade1e6dc20b2e96087005ae2dc157b58f329a7b500931085a42e9446d223cd19748403aca9192f24c8ee218abf6d0f3d2d870bb5f7375444a4270b57cb00be1bc0f8c00ae972d7912c75132985756cd5a726a5ed153 (by decide +kernel)) (k4 6 9 23 0x22db194996334dce2a1390a0c48585189592353649f2a9879a0d0102a6858d4c9c3aa7ab421a92017ea352a8407a94d0f391b50b691fa8c6d7fcfe8d6a80b58d94a727e0e4b9a405883485941742eaa849cc823023111309b24aa0a026061d2753518027268612fe1c5032a6e2a912737f94818553589c0864cd913528c11cc8098426c6f426527ea03026652d3067ac2a5296d42e5596d331698f3c18d3b3a53212d6632e681092d35cad732501ee8c2a064d308c0d01e5c39a95eb032649af0751d7ae2320d204d417aa01391e97a95a0f25804f9848336b4824e32868e5d0846056a049a966eceaaf68cd70749ac1813a9084e64ed2049a870b0e84d5f4eccd8c415a0154a750105043642804ee7a1563a8807bd302e76598c14bc2c1c8ca9d2d43b5f0911929112922948721cc88356b36e8b7a526841c84704d15c854042a64e495b404c9449c984c5c82da8426197d0043b1356493262c1aedc276484292205be14cb0cc892092500dc846c311a87b500f4ddaf47a827543123c9a1c7220844411d0ef6be588c80e24b5b405834cf913863ab4213c0dfa35b146ac2b5ce1d08286b56bf112a28d5c8ca9a93 (by decide +kernel))) (k4 6 8 18 0x36b843f0452931a3ad11591738b851629352aed704272a15ae142170c7b92d1ac020896420e054892bb8e0a3828ac96b9e15dc60859a1ab27211c5ba489eb214312785044aada744a508a25b35f54a9ca1972729c02606368011d169953751e1736a922cc8988e06870f90cada54dae88c7d06d9a3064b5f584a4105460159ac118290a9234acd307d8527d1111523261bd05239de9913e982578b7569a092c3cad695659815772fa3582227e9728aa04228a4c4664ed980 (by decide +kernel))))) (s 135 (s 109 (s 132 (k4 6 8 21 0x102091d031e9200bc92908c7110853848bfc8801a2f97dfc3bced10fc25510213d449001029a500e045e5393e7929756b5ba529af90d47aaae53423923c9a6a5e340181752d33045ad57970e52fc94ad0c35734a371da42bc5e683c8aae145da80eec81a74c0894eb534954341874cca0b46434123a7011a0454123a2c548742a36e272868128a28233a83d2cd60c40b991e970acc0225caf24a3a8eef4d58336bc450c783 (by decide +kernel)) (s 153 (k4 6 8 20 0x214274e2f4eaf120c224e58feb3da440a09241644922c6ea2490f5e974a87d0aa1e44b2182ab34818346364b5229461181181d3f2019251b86ac560cb092b1a6a5bb9891e4247aed6882cdf00bf2e192408b3c7108584dca4a010c150e6c2aa50c877b4f8f5741239a85e142ed10df8646146e3c4ed1f000170cbe8091291b901ab1836810b00c82003256516c90a313d250df40c6bf38591e960b94d1b463c19ed1218a29cdfef76d8a01c12ca5118da2adf9a90e097d40da9a973e06a10a235b03eb30acc76c86a401a10c2051ffdf0c9a98524701c11e001e2b905053051183ad6b (by decide +kernel)) (k4 6 9 21 0x4a52b04978da95f5a9fe534ec1234dd2028a48ee6b9076b73c8848cf86fd63b7a8844262d951974d1e595942a4255b65b29547cf69f090ec6ac568979ca11a8aa6a868518ad91ee6a319357d5f18908f4831adf6bb750acd1811920a846635699508004f0cb1dc28013a578df76e1d1922559f434c5c5340051c0ed324ea21028012a149b80a2022d21617926c571bbe105093558e5a1a740938b1c1461a8eb34d83a1969188a2138607ad064a44b4701b748a8014df2702621151d01693304b61a2748c09eea84e861992e8402da5aea849da4083875448312248c26eb5440342042d28995aca4bca86b5482d0b0a9a8c8eb42a188da991046ad5b2c601bc05d265ef4a02450a6d5966c5b1c68fa422d068fc7ab1da1d12629602236d019e78587398d026179205af05170a87911f843c48b0ead2843a61fd61588d1a2d10f3d7234c1d1215b875b2906ae4609913300045ba3931795f16b95f2e80ea724432f21ad1fe780503834b55cf2bc5becb3dd3c9c828ab4aa88eb06bb5c938b5d0d06d0b0e4432cb92de4c3242c476ba44405f9901ab5fe254d4506ae685308cc4a32a2d12f45a4afac968b0f34b1f499862101834c5a2469b823d2ce6b8c030e16c00a220170285a0462e140b68eba5423578a2444663726823d0010b51c13 (by decide +kernel)))) (s 117 (k4 6 9 26 0xdc8d39e0f925cbf3eaa8c164480091f925ca78e1cd1b1422ae4a50e4cc01c4a1109656424b7a2ad6a0641664f46c70f9258158740c12457631485185d150c05e8ccbc12743ee83216a293024f87d5c824f53012186c891c78118a305a0dc2a75491e64967518a669e0c2d122c747242d26a937aa20d25fe547073a00a15320b9c2f25510606012749a16ee287d66b6e74a60664b2cadf45d3d22b012a743c93229e8aca2c849019d8f3225a2a9c41783d46e4a9e084d060a1c90bca4b4262344eaad0998c2aaa82eac241c9e404698dae5518967c3c49150aa200076b1c76b8ea8140144cc6128d1628a843060942e24e0e4c429dba421149138418299051b8330f922c3e509243072f242400351b8c6a9045146a1c620667414d188c69fa9ad8afaea6988209417222698a26e214882210466b25ca857df74610909e593701abe4f4d24928287e61240d411b994c453649a1cbca46525310d5cecc54d6213a8c2ca4a5a6c2591c719f2f2cc5655fe5fc1a8a1adaa31aac7054da94598c1b644554a71bd124bbae11424deb (by decide +kernel)) (k4 6 9 23 0x3e5a902969388214cb7d28e05011ebead54a6872410d5071d4044047aa7c70f58085104947534d160d0c7bc6a1a76bd024c36c05a3b04b45e74a884181aea30aa123d5a25242de69c1d0a9445a13a0a531a00200af3d50ac97a41261bb501d86086ed657e755ba61ef2a8145ba26072588c576b87696220032a5395746069890e5c899557401eba1c509329a14ac21bb455e0010b15912785c7d06b7455e0047030ce84511e1117fe101ae2864fead9b2c71ef7e6caa505e0cbc894e096f07d23db80078d45afd69b6bbc8deb71a0c8ac20a039d099e4a31f024501cdac27190a24520e1340f0422c288a7a2649101acc16d0bfc6142543a7811a2a9587adab258e0ee4a412e9a4c2d0fc8a15082892aa8a7ca1e88b5b5e75a0528067f5da95103d0af8608048e85411c8ed9a5769b49d0836df1993d2e50a8ae81e4c688221f58b65a2835ac1218ba6125ebac92f5aaee880932b8ad196b141a73903276cf720c21dc79cc704ba26e518c3c908090664a90e2cd4a10681e313c8193f3eacd2e0a9a48c318147202683959d1d68885d0720cc07390f15c944974ac441c96bf571bf5c11c88490248392d615caf5091d0a881096b4450c9ea90bac6c8a49412aa58acba8aedb88e568b2998e089e22885d1cd73e92968c9c4881cb1062d37514a47dcc5060a2d2a7665548fae5822f2ac1a125549f7441cb59adcd1db31a60a6b5d22464f490e3faca9748544daceb (by decide +kernel)))) (s 130 (s 129 (s 146 (k4 6 8 18 0xb50a6c073d1416ca9cd62508a01c8107e56b95645ea4cb65ed30151e9cd0158655b8509e64c052e52590b798eb1b6f2eae3650ab6c8570152d5c072354bcaec6194e231c9ac01d371b9505596461b3c4af82e03d6aa47e113864924a16742960d4026699581ca0350064069929d726184200da045b2a171a722a30e360f7ad12432c5c4864d70c1a10329c1a71b051daa91b2d58b2a09ac14f344a250e745a4d6a7bc581cf60841c35a01c20098d7a700b856e74d31a4dc010c3669c2626d62ae00a3d38d5d8f1ea15e9c41a05c3098d52c6a66ad4024007722a151a6367f16d97a25d65d40222d44019538eeb46cb6c84f264d38008913c050f55389401b2340a12c0aeb2b21cf3 (by decide +kernel)) (k4 6 9 25 0x4dbb4365d69cc87403403a9d08d1a2d92201cbe975a39e6b4d5cad1752827269351891e25cb28166a5bdde462921389c5b244664c9b6043d6b42b5888412ea70e08ab560b37374034e4c3a103a15a008360221a5a56bdd416968dab7509b742505a35a81ab093c481690822091837910ab6a6c35195ca3ca9480b84ed5a7aae08965974628cc5d227028a3f4b75b5a65fecd82056a138afb6d0fbb8308ae0c5fecd85cf96c312a794464dcf716b11a354f52e8eb7da8c348050f54c0a5db9423e2b26558d60b7112f886f526a161895ea69171463391ab056a3003575a81b0c54d834a1009baa89ea977899d42c02325b3851389a929eed4a6ede216675a360a06d4057986eb8a6bbca33186206034872d203174ab26ac095973bcaf72a5d4bcc801b35dcec5837ee5828e0611802d8d5ab0d8831521a22ce51d11c3075de529ab2808ce2d431345b6637dd22a82266c8dac14686acabf4d9ed82c00a3418a281793af6c6acd8abc5ab02b45ae547d0e0148b4c6244193b40201ab16b92c54685547d12d2414b22565a9542a61cb543d7300306278ac4822ac5ac5c045d254b318034265779908400ab68a98442af12e417512b46e35a81ae40251d18020a427a811f2e926913093401b071d902a1bcc4a75ce1791074b2d94b5e6803a2e79b5654d169031742cea51b75631be56eb112e9596ce2b (by decide +kernel))) (s 117 (s 87 (k4 6 8 20 0x7304ee0d10e01956e3df02db3c1c84624eb25bcead09a4e913e989c19dc0c6e2559f0860d1b9e8051a2a6a5103153228ae70111211cb8314056715924c9c8b8adc6883168a19add034c4d06c1d89898b2324a7081560a6420c4b5f48641595371fede03c0a1a42e457443c860e8136854d6a2b7ba667e413ec7a4544a1c9d3492988f5e0c66b1248a96377323098f6ccc8566e43034fa8520c86190aac74adde481844e42341ce62f02eab9d99ae6f429a00c56fa423621505488c0f7a8d7434e3598b44e07159bc1055e8a2fa0adc69862ed911e940f2b (by decide +kernel)) (k4 6 9 24 0x3120c4004c4c54ab200b3a124b05ac3ef3ee0c20199281a8d36dce0ab3a1008942a04f04946c582787ed620d5979218c210ad86b01262196505201a92c0a93c34270b552c3f1b438531078220ba593415353c373bb8a73a31503235387953cdd283419332c9ce95c29822522ef1c40c40562ee4930bbf2ea8f1c9202dc809d3930e895bad4005c3b1c35f868784c9a53f04adce1f658518051a6e1f383500674f59a4adccd350aacb42d37196d9a4a62ca0a6a0331c930c513105f2198258662ff500c4c02b32deb35b99b2785fb224a40c918a02564e6b55b9ec0c269c624a5013c82b3c4e801758e67825231a783eadcb51cb8d32695e94216286a37d8d490a36e920abb6eed269a4c0ddc505793300c32da3dc6886c0c1855a244561346999a0c464348ac195324f55908597e4566c2b084d5468aa212c1815f640a2828d3c0596008999092c9299ba00ee30ca83492419a7880c9bd86d30296bd9febb3d58f6ecb846588680e34d54a86078148920faafd0f6ee9c26bd10a34325972582d4af2b11f8da63918849eab2d5688fd6ce414080673b68942c2d01923c5d0548123a6d3107240960e2f824c45425df5a146e970c3e986d961ef83202b32181c84715aabf15be8fa1e1502b05408527e48fa4aceb (by decide +kernel))) (s 121 (k4 6 9 24 0x3902d139064082230089abc0a73a619d1725475d435eb90afd4c8acd1283136474c38a0ab44d725dae84a66b6480f8e4338410df88373a8291990d40394732b81d494140cd6b0e2957ae96c660122c82296fcc3caf654b304c1ec34057303cad008f13c21698114328c45b293809d608cbc99620705cd6cb6a30e78a38a3ca636597e162832610d8628ce8aa4b5cd51813286d1f87a595c1629781d1a64d810f58cc81573794d4e0d059c565f2900d9d0d28d5e962a406f4e0826114d1aa94387c0621058d5d184c56705125c1c3bd1904394110260d694a53ad369d0b328a46c7480c3931e9129c82ceac998212335a45a5b5f00ad51a32635789d07503a185634086d4682114337582c86bd40ea9be08cb3a250e1d6a88fa80b1ca0c3a8c992591349b8aa20699cad8700241190014345af73a84f34709bfd69979a8904c2a29203e883c80a410c1e98fc2ac87051830cc16817833aa593c91d20ae1b28f30c59484e02a649cc01534562e56be9e19849aae311d3828422b1c7d4420705953 (by decide +kernel)) (k4 6 9 23 0x2af08a8db420fe0038a58273a4a2a649bab044260174ae4012869c4fb52882bf187a6a8143c4e929e8a9c8d8be9d94a2c963ac1ec1ab08e8a12b2a8678b60084a4af344025afa7a6af40a9674c9838d3e6b503203cc1850a58510e8a373638583c87afe92b05b842c944378252a1c4d9d2e94898adb2839912a080ba9815305b8e4e5d87d4561475bf38c98de63476194e4cea54796432680a858d913df0e9e8683dee736472254c4a32ca283618c18b068554250f3748d0cb5875bb37e48d55a8c959d0d1ea6a47a585036441af44ad3f2595f928c90824a42b498b43564c89ea4664a3f0801444f72c534ece3f197c666132a564c3a5ae0ca045434324db75a7e2ce96b85801ae3b2b4d265712c2abcc2cce8869836fc49c22fad1c4763157e6af09a8c798254014fa4040b87e6509316d95ad2bac19243337d461aba4628dab06eb28eb61c3384ad1d715a54fc38a19c1c08c6a056383a611d2d7002326158711596180c92f3a02e0b903c134607669749c3a653063312e3866a310d5b65956bd1e059d2d48ca9cf3 (by decide +kernel))))) (s 140 (s 117 (s 80 (k4 6 8 21 0x767cfec62190031287bd0325ce253c0a411d0977b069f6d528265011f30b1124096265201a083230e1648420f66158eb6d1f893a20dc1392d46a06431c655d4f28fd1e6d14c12038c2789034e18c2788c7a60af78b2790c51a2347a582dd380f6010f344b084d1493d6053c31a2804a186016b13d31269ab8773d882d688ec9ccd2625785631fdbe52b499245898047400233e7a8d14fe47cca02124a320530fb227c262458618865c11f0b2cdd0083a4d65096eb5692100961763f260a80125204a081ee0d3a1d8d1a1d7a5c1704aa89422c643 (by decide +kernel)) (k4 6 9 20 0x55aa96e812123de650c6a021a00d326486471b827b1283d58f33148540c80f4ab39e5a8e9d58d046ea03a929b2d5bd3932c2a723730b89046ac5e202bab61e475f0cf2278976a620d2e874ea23f2faa0438ca13e8050b501602ad4ab126d91236418222b721d6a3a4c314092831248e96e4304be4d9c683394597058024c4393172d0b20c5a20bc4398474c42cfa72091458d10c415fea868ee211e6838c24178b5617d4961358500a033094684eb2d585f58c10f493e089959c2f21d0028c69e66282c7a21e535680cf211ccbad8f91f22f7a745c2046c16fa8c23a23068e26b2a8823eb29b25e30819ca6c064d288ac6863eac76d530b49e820c0571a7d6862513ce72c40a4d20d9e25724d7b25e894d0003954ee21491908d9699312828c4992235ab86031409503acd32c6265e2c1235160918112589324eb947348190c504cf6315051bec66257832f213047d288ad96e531382ec683 (by decide +kernel))) (s 109 (s 129 (k4 6 8 21 0x4a6c2034c5422d789302c29a4c205575e2952c408434d2c06e07a502b5063470793a28ba65d2c465156797a10e4e3e9e5a3b274325c48948c63a5061c7a42c98e3f9f4c5ac42581e9071696c30589acca1a353822799d61b4415e9297cdb2e8c51a4a455c874cb2eb1884da695726b3cbd2303383f7a4040494918d4424a6c1460dd2cd982a14869a4d9a1a0b365bcc2271b5a9a7d64388442d18e3018d1b14da58e462ded4f2ae1b3dac79a3a58ad5d43d5d14859956c6ae651762210ab93945404a2ef3812858f5a59f345a24b7e53511331e3 (by decide +kernel)) (k4 6 9 19 0x21a553521d499f420658340790236f346a21868cb2c1094808f3401964c098c91d24c98ad50430c3850eb476483071874291b578c130246dd47fcfe9882a4cc62124e9595a043131146d6679447acc649caa66ed62cf170f79c2881c8ea41685814461b3da5075b51132ca509473580c9630d308cb26a4ab1e6d789b7d61dfc49523f10bd282bd189482611d3b29528cacf0946307a2ad625533848105824b494601994f1c8d92144a46180cb911965a99ed783d491309298910696246749483d2e13f55c8261100206692528f00a579673501ad0a68412ccc861880a1052095c2015ce7418203c0a9ae36a5144e6b8b5f8c09d8fcf1c886494a1b35c5074fa4a1841b570a9e096039a1d36348c20c9672c3466510f25aceb46b2f4d1878d0b3c1438c799ed320a408208dd2f0f3a6a62904066d349e967ad717335c7e38dad45cda4ab1b65459706e209abaf07cfa40d3e48c3c1c33 (by decide +kernel))) (s 121 (k4 6 9 19 0x31519c010a38116a2006f483c0736134cb3d14e06844f56120df22c7a104c218325a3c91d7e365f06455f0e4d1eaf88b240c9342c8123066882f1f185d474eb1cc241753aeb28f2300e34485810030605be40b49c41c1fc342e75491af12083c01f1a9c7001718351834700f50b13d4072714126b84910182c010402e08d6c68130d46b34146804d01c105c9ad13748e1d017854b4b95ff06210d39708b8d5a8c469d129e20b41e9679ae470b8c31be7949e83e0abe0a976b90c471ef0e103a026db8c720b3c180a82d168121cc49745933e5f582c807180d386e13980534c0a907d5c2e066b9069042c6083922a518937db040c46582202913eb4b0584639343b5632071e6b433c562f81cc2ca78c4874f260a9bddf462d70988e8690463c62441e035af401f0c76806ae261808814ba312002d0a345b2ccd72c411975065a414d58580090725c33 (by decide +kernel)) (k4 6 9 22 0x470300a7b0f804162ac220320c8184416b52e571c8dd9154101d6d5ca8228ef6a021939a879814518049b2f9471121e7ba327e9a06ab5a9383beca473509360521f58746561e5237043809325b1cf46124249ad2310cc7696507418e39840936d93891c67420a3e2d9676b9512812784f59cdfa29180e256596a32e8317d2e72a02f399331fce0367c027c712d381404ea34996525d4759aa1c06b8c2a00141665c89cd12cd7f75c95496a80a0f524b4c8989d738c3229783025c44066a55f09965ac2a22e8c5a71ed1d723b4909283d0986d00b16ac4c02f9a0db033095a8910ccd608f8c5c0e8c9ab8872830e8b05ba0704fb414251c93e19c394588c1a28d0b34f908da21f1227aaa835f8bc18cd7b8a46c2a3123886820066a74828aadacb78b821100c653c70a34e2da46632828dc6f48b516ad3ca867043e6a2854589404b37a80b292a4be0a20b885788aba2cd3403905b450e36c9d1c96825b4c60711ee292149582e45154d0528c0609864528f000c66a84724a52010509a2721a50012580d3a28d19a0c49db3 (by decide +kernel))))) (s 145 (s 80 (k4 6 9 21 0xe60656d303261191865b7514c033222900909181d6238b7e16506f20172498710edda7076517f240d06001002866f98639cc6f0800908c2d3270f5905182d101644d898aa5750c259354cc53ac252f81578000454c36c5e818b28c8959cd3624d0a0922b9a825d031a9e28fc22adb23e40011322b459189079c91d6ff3ada9404c324b519854dd6926c973a06d0a825b560db381600c643a9be61bbf109d45202b4b51b1e8a942adb3f8f01c0b8f4d49051ad2542e84ab1c335255ad465cc4880fc20a059d4d26b37aa7100b2eeaa0868ab58931e70b84ddf2b80f7a2294d197ba3282011e9451b55865b45aef431f8e966be8d4bd36cc728b1239d87b9529a412381d09229545a61e0d96a6405b4e243143b2cbb9fc3e502500d687988d506c564d3d786a06092518ca9cf3 (by decide +kernel)) (s 70 (s 117 (k4 6 8 18 0x3f364f906203dae4036095a0d2226e65d5e454001c11ce4a8436e667ca32400793a9512b60d5cd70e13ab9d14fc2a164cf9a70203f9ab8e28e1511c7ac72278fe02265912870c47371a05d584d4e10e923f84453d6eb5857ea63528c49b8d31f539327e3ed127f3c8c8b69d2a3333eb8198d16092a31921fe5e3451641b7498f232e512d3323a286686e6827261cba4c33c692c8dc3a3233103edf104f2c2150c35605f92a667d724e1b6449f880b80cb2430a824f26e317534c847d2510e0b (by decide +kernel)) (k4 6 9 21 0x5a902a02a5f1cd3a5ea0bc4d25491d9ed1b15554d9ed251a52987230dbe1e9d535158cd81a2441f8403483f24016c5f937b9c9b5c309ab7f0664542f7308d5f515e20bda01b87890814f961203e10eae401675927e82cf2662de5941f4032b69019865b5726c80801070626a02e79aa88016de79979131484ae936dd0472487c82f0034ef7a2e3f3220218d326a0084afc049a9e78bc139b46a3da04024e5aa17e380c4cb6c03a1625456a32274bc76e209a0e4832ff4946189d999409c3e7053aaa02e282135e2120cd2713870581313848133382d404a51f93e6517228dc40c44491e0d8d5cf32a7b90215269d9a75ac258e3e7bf2deea8d44164d1135255e504f4db6990aa0f02213dca002c049186d70dd6f076106e02d1fc1c621729487c00992f8a3c0184e106e151d902b9c169aba5a54123ae490a84a0bda5186d809c82f240434c586ada5a4932b1ee403695324b0d2b867c9b4f9822727c7b401871dd5ab41527ba57c98ad06184203da7af1769496b46cd5a9ee436a38cc10a43cc1688522a2a701845717493ae49d373459117f1c16896a789e105224ad45780021d9865382f9d90c41a48e3270827a710716d43cf680bb562208242b640d2a62fcc83a06a2a6035876a548af1fa27b5713d6910302e4f780014879aadb36b51893 (by decide +kernel))) (k4 6 8 22 0x316b11f20b825215afa483508cf865f144909b4012b50c56cdf809e21ce1e25e44cc9a4c0e28b3ed1888848b887f0f2b66608982b07a612a844e5058a9ce2c9825fcceb74a509703e292116689abc10e592d4c86d7800d589282ab6624dd2c4e484000ac423b6ff59a7ea43050743b4ea43b1c8232a60a7923a528927f36ca107b989a625044df90b72ba885d4285e5830c975d827557009c33d4ad3286269a9e305167d68be5d5f454e166752b1d227873290f49a63200079c3c59404ecc49cf3 (by decide +kernel)))) (k4 6 9 25 0x6acddc9b58b14a3416477827b2acd21093a8e6a84120c593f0324077cd62e5432ca1e1a0127b5c58e7471792012f84657461ebfe623d264a6e2465cc603cacd31aa48b995a0853266e60030929a6a847924321251a8d30c0c84a4680698a6f2c0888030c99d337926ab5becafccddab0a8ec248ca4734091efcc8bc49a0b1d26c6945f24a5b45bc9a5a11e8380a123859da84c048ba093052a68b48623b244a70e8e0c94e604bcb2929e0445f2c924d0e6881864e928c8a126999dbbc81c92087c5261237afa9a35428c94f26559351c86c1251e049216d36331280404210de89964d9c45a35088490c7ca8c6d030670a5a00082515699717e50c364d011032d5047998ac1af7c8c8f69a1211e7ac76a91b0087447b08ca871703a2ca982b9084075b03a983c26916198314153318ed3285b7402ea5142472692c8614ed4a511aa9929ecb2a86c31da450c4a58c862759a89008184316090cf8b5533df824323565713d6e98383386834b626934c35f0349e9e00ba908848692e94e214b6b47c9847a3051a1e8084209afa98a94362c9a5c07cf0ca86ec0069131e84017507ba978ed3e289456788a034529aed30c4199384f90d0e928b5cb5c513f8c3cce92969176b101825ccea3af33a87ce8ba1c288d26910d048c06ad2866092334b2ab220b825f4d26194da62d003610c0d619824a5a5b4f1b511fdab545a0dab4f0d1f2a160863cc49cf3 (by decide +kernel))))))))))⟩

end OMA.W315R2H2R2H3R1H2R9H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9.H4 :=
  OMA.W315R2H2R2H3R1H2R9H4.closed_to_case OMA.W315R2H2R2H3R1H2R9H4.closed_root
