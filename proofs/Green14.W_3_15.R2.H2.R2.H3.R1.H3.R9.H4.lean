import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H3.R1.H3.R9.H4` -/

namespace OMA.W315R2H2R2H3R1H3R9H4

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



def initR1 : Nat := 0x1880000000000000000000000000
def initB1 : Nat := 0x3028142082000000000000000000000
def initR2 : Nat := 0x1802000000000000000000000000
def initB2 : Nat := 0xf028140002000000000000000000000
def initR3 : Nat := 0x4001802000000000000000000000000
def initB3 : Nat := 0xb028140002000000000000000000000
def initR4 : Nat := 0x101800002000000000000000000000
def initB4 : Nat := 0x43028140000000000000000000000000

def palCh1 : Nat := 0xa4b0acb5a7212fa619232a33aba29d2d2b3651a83b5da3308f9f60a99c34295a35982e5f5c495731377556a5965e4d9b539e747339893a4845417fa04b4432386ea181437e3c3f7a647c8a9958777d3d809795934f5470724e76948542529a3e7b5087478284838d4c91888b4090464a8e928c86
def palNc1 : Nat := 0xa651b0a32aac5d272fa8a42b30a7a22d35602936573475339f8f2ea99d3b499c3aa59e5f3264985a37745e53a0737d3181445c3f7b4b564d96389b99399747a185483c768770587294434f938d958b417f77837e3d507a7c8a3e6e458954429a9180404e52849082924c8c8e4688864a
def palCh2 : Nat := 0xb5aa27ab202b3430a32da7a935ad7231afa1732fac65642ea4b07cb7a83339a5638370a29d433aa0a67d327f62996737813b369c6e7e4f69605e8e3d844859965b49983885419e3e973c80928754508b9f5f82913f5d448f539b898c8a93868d40885142955a94904c5845525c464b4e9a4a474d
def palNc2 : Nat := 0xb0af302b2f34732765ad7264a928a3ac2d35a17ca53181a4a72ea8a27d636233373aa07ea6849d36327f5b7043394180999c833e3b60673d5e693f8e9749599e6e3c8f969b38859f92878a9850905a894844539342864f5d405f54824e959a888b519194458d8c584c464b5c4a47524d
def palCh3 : Nat := 0xb223afbba2202c2b342facb5abad3026aa2d358432b0873b362ea6a96331b6373aa5339d286772a35fa19976a73d8249b792a4a04483809e384f3f3c7c3e43416e7d749b62398d975d9f9c8a869685597e704b42515465908f9564a88e587f6945985b946046918c4c5a4e8b5052539a474d4a40
def palNc3 : Nat := 0xaab2a2b5b6b42baf3230adac2d2fa38435a1ab87b02728723bb7337431a72e63a93ea4363a627641a837a55f69a09d43a6993d3997656792989e9f519c3c5964834f497f7d9b38805b6e3f537c448296957e45705a8f42865d858d588a8c945447608e4b90464d9a404c914a4e50528b
def palCh4 : Nat := 0xb61cb2b1b01e277324c0b431289d29202b32a63aaa519e75acab43aead722a5eafa9566334a2376e7ba35ba794a4654f5d767f613c98a53982995469a0807a9b877733309c38a8a13d9f495f488f8d898b8a3b504159534c4b47578497678c464086589542914590964d4e5c5244929a888e5a4a
def palNc4 : Nat := 0x7328b727b6b4b0b12a352fac2e32ad9daeafa6aaab317ba365337f34a99e373aa45175a230a7a86343a53b537a805b823da15f3876a09f9c87945d779b398a994f614098494d6797698f7248893c508b6e9a568457545e968d5992864195428c4c47914e88589046444b455c5a524a8e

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9.H4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 noRed noBlue
    apply hclosed.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR1.testBit i.val = true → i.val = 103 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
      · exact h103
      · exact h107
      · exact h108
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB1.testBit i.val = true → i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h85
      · exact h91
      · exact h97
      · exact h102
      · exact h104
      · exact h111
      · exact h113
      · exact h120
      · exact h121
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122 noRed noBlue
    apply hclosed.2.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR2.testBit i.val = true → i.val = 97 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
      · exact h97
      · exact h107
      · exact h108
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB2.testBit i.val = true → i.val = 85 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h85
      · exact h102
      · exact h104
      · exact h111
      · exact h113
      · exact h120
      · exact h121
      · exact h122
      · exact h123
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122 noRed noBlue
    apply hclosed.2.2.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR3.testBit i.val = true → i.val = 97 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 122 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h97
      · exact h107
      · exact h108
      · exact h122
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB3.testBit i.val = true → i.val = 85 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 123 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h85
      · exact h102
      · exact h104
      · exact h111
      · exact h113
      · exact h120
      · exact h121
      · exact h123
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 h116 noRed noBlue
    apply hclosed.2.2.2 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR4.testBit i.val = true → i.val = 85 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 116 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h85
      · exact h107
      · exact h108
      · exact h116
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB4.testBit i.val = true → i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 126 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h102
      · exact h104
      · exact h111
      · exact h113
      · exact h120
      · exact h121
      · exact h126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) ∧ Impossible (initR3, initB3) ∧ Impossible (initR4, initB4) :=
  ⟨(s 89 (s 141 (s 118 (s 80 (k1 6 8 29 0x78d5e1921288240a493a964b2e9d2d38a162035d226486661015258834b259797e65114619166141ad46ed2efeb7a10285417d6e125d7b180de44167f268a1062b4e2b6baaf16b6783ca24d108041600d0ac288b7abdb6f2b017d736baa81a25399926ec4ae0107864016f61a2c86b80f5d09f4aac4590f95b681e224165ae1ad9815b9173c47975236ffa11096b99205685c990d361600e441af1a81b68d1ebf832e8288cb979848af69d95651244e396332c9ebdd69788f168756ba2bc6159096234c8ec5e40f1cc1e48d1aea9c28dab (by decide +kernel)) (k1 6 9 24 0x53a3da6cdf9cc91a849044d2b183143cadd25a40594902cc18a42b05b44da6a65d040253b30e816b8fcf902026c84140430cd5811190892047d3dc9d0804b865c812fd609446635489e6d1d59e34534c84987aa74c99aad61e50115d86424c7f882405e3090e345ae4e199e80aed4891474e09fa7565a0284ab21cdab72aaeed41357c01096742301b532cedf17915b4c0768cea239e40e9f851b75a56b4e84099b334982a8b9baaa5d803b074d142cb49ab4c8ce24c0752588182b90109292c1b329a2caa2e5af30d90402ceb38b9c01c16e3474a4fa7872ec690fa783a520e46b933e883023609623bdb60d8d553458bc22e123bfaaf4e53579b45cc1c6d4da9c6ae86d103a64b4a69736acb3a2f3384cd46fd7b02c521b04b51b13e4c8c651085d2f0393410146039aac81431148c36b8a49a22c4f0805512681c0278d32e1c02166146502ea4bab0834898500b6b8265206ab46a4313e84b6ab60ed6851e8cca25d30e36ad7fe012819ccc28d876a4b1888b598034065c922227d3b5be198c31a11d872ec68b10220246643425b2daa427bb8f1b9b100f6432d51ae45a0590c938b7e0cd88b7e8e563d5f09c8003cb21a04b5fe944f1b445a3c4598ed76b847861c8df01493a0663072b1acc40230add7cb419057d0890784e0965ccab (by decide +kernel))) (s 119 (s 90 (k1 6 8 17 0x1d408e8a44c6a7d173f45208e59238581da07d8d12c0115c2387c3ad2ef23c5db552046e2c4b0eb4873a3a9c350ea00a8405730e899fd629d0136ce159330954a461b550411c0174086e3f2eb7f4ed6f307bf2447a02a36d10d7d156ac26553e598742a0e6c321dad0a07068a41154936ab09e009aac3a32ec089d48b84f2cb09aa563e98b37cd6e3da4cc0ece369d1f2cb5e63483c5f86c70644cb6280ef5952de01f4b02b2c0ce327a90ef65a9226b861653c91445b6f720f7959f6751028b1c3ac88fe9a2408aac8f8f451a426382e7e3 (by decide +kernel)) (k1 6 9 23 0x7671f1eca26928f25afbc6b11e6a4c2d11e3adfbe2bc8998d1d63b45b8d492ea87c08699332840a48121d1879451330a5a7a966902dfc0529068f883b1e81db041e31f065293a8928845a75e0f3eb91ca24accac2ea423d640146b0f4e8a3c00b5c49206a08bceeb4584cb93312311b30293c88be80fd06a087c618163963baa96f376920f8ec02cc86906a348f52b2f2222ed2661460658990502b1afa1f03315a924685396c72288a5964a47aebcbac298bb1a6d02512294809527d0068aec825901293cb36112ed1a63c727ce2ac6bb48986431ce123904b1c3c3a76565e9249e292d70a41e4e3121728829d4aa20cb55a2add8d1757f24332581400808ee8b9f4cf2bc108452c22b2c2935589a0571bd8cc11bd18715e32ad76c570525050add4a151b74ecb3e288b5903344f605635436000999114dc20b048a4a48a6014763d3942834a449afc1a71e5d0c48b855a2d65c645a455efa44581d1696d2045bc1170064ce9144cd582354f922916f963d108f22192a899630c932c63229c0570c706906c5b53 (by decide +kernel))) (s 123 (k1 6 9 25 0x9ba159d4144472eab429a99af50d1a8fc56080a4055a2a5ea8d2d61e548000a4cbd11c9a0881c8a592d2b09305dd9e415c907bb04d3d85605273f103bceb762c53879f103170c85e6ca480a6cc1a229a45a2631352cb29ed08ccb05fa69202228c2b55023efb5c44c252de02200cefa838fdf42d39335560920e0cc36157f95676de2397da024e70d2d200da988d122d342962358b4ad7493eb794411b84daff3f7bb204970dbf0815d8c8b550235a191ad6133b1c1065340fea22705a2064e5ec2add7d35362f5447b901c13be1629fa163728999c10fa14b79b9444dd664149b729980423921af20a5bbeb038d441f0f055b0c9709324cc3e00002e58ab6c679d2d19aa91b329596326b32ef2d1101615aefe0b36a47d6f340845f56403f19940cbd7daf26b3bad0681f94b1f42620cabe5838d6113182ad41ade6b4029652efa20a3e72e96540f808b5d836a7c102cea7e9c7d5bad70b158804944059299657ea69081601510052d1fd6e4fc6f91abd303c26913140a607b34898a00b3e78dc6f91080140841dd84d0000b79ad9816b869d865cc0982902600339bd32220abc04200272152add55eb1f586558c3eb49e33e619ba7145f78f921a7b6d609820c9e0d19c84f042ab5668d61825405bc61c1983c40e5c82d745f2bb2e6d558d192e836681930741c360dc7c90c985449226638d02f69808c2b5524fd92f86c0a926e2ad92c8684c3a7a0426406837e967c90d1b9147e7e746c37cbe5c82cda41850804c8834843de11625b13 (by decide +kernel)) (s 116 (k1 6 9 23 0x7e71823a879e4149b3ef1e20ceb55c9e4341266092828caf3e1f251489b075e855ac029cb88d932c4596136c68dc72f943654dc26d1128111b14b1ae16106d5a4dba01a0d9e47342ff23228bab188148d0a688d6e3596b6c036bbac479157d42c9d556fa1184eaa0a96a59fd3caa9c9b16db718ec3a128a21a2d159c768b1869344965556f8c82c7263405a2fd2b9e457a9e7445b445668b557b4c9fd3cfcb17cb34e4cdb8d84220d2ebe98cc1ae4ce6d1eeb19d5a968f0739d4997aa655f309e2a80be8dca28aec7f90a710492a2023a100182f57b5be58346e98adbce9442dc8a75bd4e8904faec7ca059022d2690365f2a99402c5136b2805e1499ed0a3da45d4d9a276112b9e4ca156a584d0beb9234b337289246422c8963e51a4ab8d6630c9b66d7791e9c1487964961d2b9865888b2200d16ea8b02ab76b32809d088e22802e947d7a3476821d82c0af23500366b2c197224532b41be4d01444d4d9f2456d9baf26b31a7835e703 (by decide +kernel)) (k1 6 8 26 0x4ac50b30e817b92606b7223af202b21f3b20435c9fa64cf43536668dba0205f291a0461ec02ea899c0726490ce92a80994b1a7a9fa8e15874a5a745e587af4483fa20018988cab9ee50860f2fa2aed6e5101054ab6158a4a30a322f28b29f503a566e0044f0ea05d7d012add2fae5aaf265d8244b2bcf3c855ab147eb6b73538fc6c92a872bba22fa40022049a4c21b934dac5c400d114474aa62f54f1e5034db64ea5100d2aacc5c862358bb2ed113f14b552ad86034c8e8bc62290e6811c7506986accf681288288b48a8948c365aa2108814167d33258f864921c03343ef6603c36945066053327d06978ec2af49d6a92a8f68d6d58cf6a7159c0d3244aa6a41c126cb048042220aa21b9362f0b (by decide +kernel)))))) (s 129 (s 92 (k1 6 7 20 0xcb04d0cbfc143d957b49e8c5eaa18ac1cfd605555eac20924ac704aa41c3328436489e942c8832ffcaaa19e206ac2e7b4b50369507b47160148709317da6558f221a5324f306944f009884561cf2ac33a79ed1017ad073caa84aeb0427af01a88094d154404af341a2ad8b (by decide +kernel)) (s 134 (k1 6 9 22 0x625c493904a52256bb29c4957edabb330a72a4866147147b579f52674a57ce528c9a9b2efd649a8d5f0d56aaadc0991c726a38d0673578c0c9896baeb75197fa9ba619585f081bb40a65fb96acf1b8d8651ea4fa110928872f90a4f11c2bda844244c7605727981c32512889bf4c983487aa626e5e6597f6ba1844253340b284555b660cdb6caccaaa51b91c0517321966ab6981f2c5f0617043a253a856564c55ab4646afe028a999231c8979212b5c5cff2a1985df8789a393facb2ac6a6d31679f243106d0099282ea7205fd31ca03ce501f8c32f6f21b9b9266dada2e67716a4653ba64c779e597689019772457ec66536e6e48a5e4ab2989f7a09e496c364b922865f54bb4c6193776a6564cdc6890bfe8d47643141d0324ccb2e443a281cb2fa520131304bad13f20730945f4021a52097e35c825b492904bf5a822c87393ad0d42125741c13ebb5070d582d26477866d143b1920590ba62d29dad28da1f9219438fc62fa9e7d2e94805831a29bf426795412b92891974d1a80f6b499d06a7a5bad6a1708a4b29120d6c5251e4577bc3b0098bc315843d2c58bd56532efea66a0866b24929e1c703 (by decide +kernel)) (s 78 (k1 6 9 22 0x14a387d841d52e80684ca84232b0812bc4a8b0598ab754097e27c271463189e4558254004bd069392281253c5cb6928a0c8fc627034ab0264ce81651334ca1654603c7b52c9cb0c3f6906acb1140a55e4c4adec95de3d89b1569e121caa69258f4cad07d3fcb1187b522c256437c28a3bb0a8094a4689612cb34656acb00129aed0e613e96b46939d7f72bc8a6b0fe9d42ada6817f2a00483a84435d29a16e3a54afd4f0635c7b561923494c64b1821cc6b8eab52d965be226621ec28d10e2708699307180f1e1659967891035c58aad75e4f064e1282a954c5f4b4adab64c88af1034abdbdd6558f125fa52904f72e4d086d0025510750c86945e64bbc9763c38e07cb55987b30f62eeb87f8f6b4008a1db636fa0a451aa34eccbbec3931341a495d54ed4175036828d6ff155629743b0a320ca8229db281c65ceaba15a77e14671756b9b29caac15a7fad93a7f1e558d2400495c0fc6a8012284d1d42a085192fb1e3228db47ea812924b51e1b2f4327b36bc38e69031a11b9451bc809d8cc2261622b2ad9776b4890f15f35f8cb987d75e4449767b00257b5e355956d57539a00714b0e3722ca8fe92982a28d6449471f49a282ade6a53ad457894cabe6a1645d110d96330e944c7aa567d6e4f1d2d1294ba1da941a51a0fa051a370f6c108b2bd179761025771b2e99b35c69f50441a5c0d8b (by decide +kernel)) (k1 6 9 22 0xa571e48a2045f4fcf5724a69703220e00683d357d1011d08be97800140a68fcd2ca98992dc3d9712d28cd474d2626ec2a12ed4090282acae53f4b7c104d50c5952b364a5eac0cb1342c5c55ea2a1399141cfc3eb4a7b94a39f80d3b2094269a9e134cab1d428a2b7ca120d468d4501655b0d3204fc3a408a744178b54595214590d02b02e6d4d7395f7c5157e4b9beee4c99aaa2cd049a97f9c928e34caf2caaf483205004a6afc779ee18d1252ee4b3739d18be5014042b5727c8140513cfaeafe769fa60bc6a32c9b256193a405668b08aa29e789a28d826e7851699a7d38630625ad12dcac2b1c655da74887d752b2c000502213d1d8e7a28225339a34b4ac7a28d181b17a36523b32494adb271039f498bb260be9e9e2196481d2b5e4038e3e98317ca5094dc908158bc05161c90cc2fd64317f2a0e21e53268c399c62f4308d6c7950ed1c94390cbfa7f48b6d9001357504b9c4051ac31365dc32c98af3e98bf93918695fafd6d191068aa15525f34099943c938d47273bb3b9d4c36a566935973b3e8258d5770c8a45e590869912f5e0652fd29a753736a7f5b502c6935976b2c40d24a01b17a922eb121192f9f5ccda55c2ec8e40165c5049c6a1392871a85b5e30aa92c326250cf5295f6997789024c3e4b9765ca14ac395adb24a7a499b0c5f964b9c3212d252e9a24c3626eb9c4caaa871859d2062684e4c219791276b0e64ceeb (by decide +kernel))))) (s 133 (s 123 (s 90 (k1 6 7 18 0xd50af097b90b0324423c5ebd7612bbc2ac6924dd18f2412e0c73ba240f2d708dc7092205560f13920896b06258922921a12d1d83592906cdb6db6da41c2b10d59e5d4d815441cd8d09a20b320e5986ca0201023a0d14a8480230ecb5a65df26ef3a4268f5114c18532428464cd9377b95040740a662ad502ccd8c90a75ae74d126442cc4643 (by decide +kernel)) (k1 6 9 21 0x72658ab43be4e16facaaf46c513817dd5bed0e4d974296b42bda225092ada200f40e50956ab359e59566c8245a146cb1d7312252002d2161296392679f15c5820896caa54bf077756872744b2e48f0e9441dc01a9558484cb94bdcae42b82c49e736583893a6991c9a254b6a0f04ac728d6d49452c8c824d4f2d5b2924ad976eb487792d12eb01c6a1336c8d0b105915699c3854b007edc3c1e355d88824dcd1931a9618bf5a2400ac71ba326350470d11104803934311b1168561370464332c8695401e5d192b736511972938d02526a1d09984dca7241695edd228d5455020bc6b95a820e2b00b35a57b85202456905b934783a182478e12800ae79a65424b448dc3a57d58902ddf04335aa89e5835ad0e4f72fc1226e00b35db4a4b441006d204ada98a459a2bbc15114b49a8414009880726444008404dcde0fe6a077720b39254d97542c434f6751925007e4121073a268f92cc2659005d6f36e309371f964a0341643e58c12f19075f9b4436d96462c582405a132483e34841dc58243470e4d1d8c1956a900833814e360b46244dbd4ccc08afae20d02122a00b504d4c46c341a6cabfb9fa9401710824a415ed489325ac0a5b50822d4ab0a2436d5658a0a292b54451a3f290dcdb699790f000d16a02575704c4e052da8db487b59a8f30ea4025688b5cc879c5cd9a32963350e60d1b24d215621a9876a20582bf6aa205705aa538d43caac6494a503c872a56dc59de692c35a1190d820aede6e64a40f0425051530d4b0789c0a5020b46e4c8b (by decide +kernel))) (s 135 (k1 6 8 21 0xab25c1d458cbf204455a1f0450e189612901024d8279acb9b9a72035393418014019b030b16762f3d4241260a9bad0829a386089c3a3330659726c5bcd8a59095b085863cd99ae1cea09ec3670f0a4cb4414da20c24e4114f3a08d20eb9209e845e3ab8528755d68f070345c2227b2e93804cacf24492a00a6cbedf812286620567f9706c40cc41a74da37288290d14570365ac029d4cc2ae1e122dba22caf2160524b90a2c64c20b4ed68297528ca623cdebeab117b742752265133800209788f949293a607cbe16a8907045a79914f83255602827b340cbb35b94dc7a11e32111c6e902b3af033a300c5e0d2b (by decide +kernel)) (s 87 (k1 6 7 17 0xace1112f96003d755814008122792961763862444a9ecc0220c042b1a8859339509f905600e04a0133c088f58524200c05904a1346b3528a9210c4c8968298303798cbbf045034ac53a00e6c5a8034c5a4d861127a77a01492840adc81d131724cb1a5341b85814b44aed225d6d1b834c60b28f0260ca332559a8d22c16381ad3 (by decide +kernel)) (s 93 (k1 6 9 21 0x6b5c65e74e1d4400ebc1249ac4d9578c426739f0c41a0a012130d26912ad56797020926c9781dac56465d443c156e4800362265c50263716f52cc6ad09b85081131416e59741373901cc2563670989b0d4685088835400580f4265978a2f25a6c4c189ca75028bc133c96bb1307a311b9d8eeb74bd0ab80d392ca002f950fc851bbc103841cbe149a0acdc8b4c158865c284ccb6af0531540ab805b578c3723162ceb2e7f5352d1c94a650342e5223d07f792d051cf8002896bd02ae956b991d0a34d22805102c0c2854c5e8e06a1150f349c6c12538d4a5acae0312558969a301e6d5e153905814ea260f20113c4a11d208880708248d0c9f1d52248955994d43cd29ba5cf4a6a626c311ead125e2570a0d28849e54088a8c68800e7f8e0e204b282d34dba4c59b3 (by decide +kernel)) (k1 6 9 21 0x251180296c7239d1324218e84d59d2b0a88284a1b0a3bd560e9834103ce82ada8202839c164ac163933631619f290c7c2c488409c90c7c19d751b148968515e958346ace1aa1380482499895c08958a966cbda1b9785962e49488855852c663486b4c1702ad1655e3a2c88263300978c790522ad0b9562e1e30b6232b11a8002fe174b902f252ca70556099c5503cb9762c1ca78b3ccbb4acd88a43f8e415ae958004f4ef7783ce52b098944286b4f1215852c33d5907db0890c2569814b30e4491c179fcd9610e0acca54b2e01b07da48f18321b95d120898416988d6601381a12555120849d234c321b356a888357993342d97a14aaf1012b2ac1128281440a6310f5cc1512032e8609c029e006c04256d4d134303882aabcf52f0784089db3284929a4d65c14d1552cd2e3b2f738073a557819be0430d2b5c933126261ce8b (by decide +kernel)))))) (s 101 (s 135 (k1 6 8 22 0x44a9e6b04813983207b72b5e588389182d762131401350ed32da59ea06493e08393c16235ff9e513a876d1219893bbc2906b802e22eac40ef2744e07058a34380c5725fc304b0216093419734521744c21b9c0ac2b566011d306344c4e76a9c0e293384c4189424435362c320782ca0e12b0d8ac68119771620f94c1060d2b35020275192815f84c44c3a44f579316654ba8999d5d633672c208d42b81d464a05588d290b (by decide +kernel)) (s 123 (k1 6 9 25 0x34da2e2117e79d58751b04a2364802b1e73284b9e46f82a06ce1a216a921be4212032fc9760de82b845840a4138166c2c0cdb22df646c420cd0a592d513e8fcec28f4397a5981422827015f16a5b4d325d331aac1372255be445ac4e286a62f8682cb09e68921be441147172a03c40704ac76896520d12f6bb4ba10296524b464ca0188da9825c422781149d8044c43ec60514523097590d329e27078e149a6dd6d340f7e60e13e41e4330ea32cc32896361c58de14dcd520b0280a7f289850e72c02ae7b0daebac4bd1a25e8b11f0752212b0a5c1065592a10058600414fd0280301ae136d912b5ecda9c0de6542eb1cc91b1c3557ece58121a860b41ba851c01110914d6005c5824c8845a1a4188f83ab9014250517b340096436268d77de9450442ca32e56a58fa6568627914f441e190075a005b99725c339e80a43a890cd6a8b9c81327ee5000a91c96c503 (by decide +kernel)) (k1 6 9 22 0x81aa563330c4e381e3d7afc14b1c39a0a4afc7486192c517075a64c6a0934986991969d61434d00b7094f6a59041d050869e54ca9c11a753cfdb810514743e2ed68ce25a645562290486713802c19b20e4c40d462cd6188bd5e5439b850582460436b9956c344ab9145243178d4d12c50342f16cbd1a9d851b27bf386d2074787229782360924bc3a7a357d2d2f360d149402a9550880d4bcbb34759f28a1a7a430e864d5ec1b2011697ca4b60baa86112f04bb881a1c262e70625c7875ace072c3038b4648185e2dba1ae1440b4bc66430d8ec80742351f1624a9c242c112861d1035736004264c0d8b6aef6f17372db44ca711cc3b26c624e186435a16381930b0297c953f51d0f04fa97165433252af0c965f421b13dcd8018943d8aead8822b0a6104bad0708f266e5e8c4a064da9838286aa4c963a8808e8284ef9d1e0626f452fa70c5e78dcb (by decide +kernel)))) (s 137 (s 93 (k1 6 8 26 0x74a88a47178c5d495963f2e126b01a08a189098b4d545814e046d22ac16431840d60155c561b02990a18926d8e0d22936908034c66d30a32edb54a1825eabd287cbe0d8a3c26af8b35bd465147460c4206cca1082bf01028e590dd2206a8a021261d44dc47a76b20ace50a411c94abc52ea26640ab9581a16aa244e587e0b02903338f72c21a6734be8c20f42121014261a769409229e4bc2dad374f11f921133726ab5f90113e5632ad8b (by decide +kernel)) (s 81 (k1 6 9 25 0xd384b4b1950109881428ad3d84e5d65513b354d85a1d32625273a504a2ba8390720e302e02d01c414a44208142ac1607161fee948d4df2148231305a4ce17e1026411a945e8fc20ae24a7ea69022a92690fed1a00a5d3139331a64bda3c6a690557e94c5288105f001a9cd39067e373c8052cc382b73184cc2929ee4c814e4d8945de48311451e8ef7a2d239302173b5dad6d424161a50aa994c92acad2eb4e0f720a2db94804b83978d488b913012c4bcb1389b9d81e0d098a1038e9498b4cc6b577cf32e362b485f5710f9e1d0f10311c70d1191ab26288db8783e71992180f008ab85d2d3c9b47621ab57c5aade3d28194a38e8ee5ad7658354864e5bd507321561d83516bbc89300a32151968ec98b7a6ab414e9bc12f490fa49d2a4c9c815045475d4d4ae1910b1e707a73c1622140099a43c10542c323171cebfb0740242174259cb0c043ed70d53c2024120a71759c22014dc6022368b0832dd230a3ed76142ada9c42442d06ddebee14644cf1052d65ce4b (by decide +kernel)) (s 61 (k1 6 9 24 0x12ba57585245ee04f4e561f8791579c21ae4ff2b5c98e4c252d892b87c2f0e1d7980d32c380e040b24c216b986040a156d472311d545afd2987395410432270e94887c03628711b68f9e47028047074a4262050b4e564216129e14262909fa65e88140e60db387621d3c82b1004c38bc5390c1d0938a1e9c738b0f5bd8e71050a8d9b504317b5a4d3621103d201d257fcf9071822794389c01aa5a38188c1ad3e5267f9a3ce87321208c8a5e501aa576baa04160f421759da0a41c982238c469be57c32e1442356418717f9c27e130386b3c411ce2c1de586c5d7371ac7930478d522649391c6878f1478d63d07565ac7b2721560b406852e09c775f2b160826a20ef20482e2615de218866fa40b4986d1ad1e012e8094f53a155187a4abdae26f4d8b0600380cf189c99a931060821015f16437a82938e5e08c2d7e4311aa56459af700e3daf71c032830a104189973 (by decide +kernel)) (k1 6 8 23 0x306df2057785c8d493cb998dd2728e03a4d42e5851e189ea8b244a4971c71b91333670f5504381c95e473d4497fb5a789b23be922a0492d758e50e42e5131744ed38099752462477b1d149202dcf0328a40a2520161354951b1b8c483588948e724a502b9e939053f532591ed5a753f20000ae64dac39facd1ca19a390b169c18928a4819584c97451e9d2d415fb0bc510ca449ad52c8391a8c4c2e804ba4e9702d2428b89b21a893718a38454841d127308f3010b4a6932d86f14d25112ec262133c2f2465a850d7792694be764f4d12857c2c89e01d8c02b8f3ae0c43cc2dad52d46225348bcc2f6424f4a39b2d51a5954481284c1c9940dd1e1da984ec839b5604 (by decide +kernel))))) (s 126 (k1 6 7 15 0x3540b488212a49874b3d78e42c95ba4004b4e28b6c1057d375be5600b564914dcc800cd6d9fcab83920035140d9a5354933e8fc94a734915635e1577b5791420ab49330dfc982f099b93 (by decide +kernel)) (s 145 (s 123 (k1 6 8 22 0x10d1c78ec016319048025b4e46c2cd1dd8d503820362adf24a862b309a8d7d881b40575c32b09b93d302625585547da021b249c435a946c2a02da1628826db72906a8160460158649733142012f06bd392cd498cca2c658f6551661e1b2038a04344a0567e680100ea64e1dcb896474b6624b4ec436b4009c80671b8558cc2be02c348f3484b8612053d12432b01607360ca73d41cc9760fe992ed167482809596543402c204cebba956b7480bc9c744b46a1221c0385b76b61913 (by decide +kernel)) (k1 6 9 25 0x448022edb7ca08ec14f94b2c8243c021b002d3d2e5ea0589d861f3305e66825ea11d862471e95cd42a8172638746263cc245a148a711c522d046f4b1f4d56992960523d269f5d8728b303d1699b08717752469ca4e411010bac0c7a9a244e7150b592e20e00367994104a45e655120f83c29cdfec023044bba5a64c14c1654914881c492d76187bcb102bdfe11f312bdae97408e3d440821a70354a472ea16c97041cabfce4c942a940cd3260ec6d882252038d1d93d3e1f4cd98b5805004259490402d0a6afe46584a582c113aae3f169959513292bfaeac3609351b010650112b321c8e5700904203ce3e936169f53312a820c211c08996538e363800d8b492f08471f238097b5e4dbad6e02c29208179ca405203d06238db2ea07a73913c73bad6695f0365176ac4609445814139e505c5c3a3d592e3e83ac886573b925154389c257759a7aa028566345ce7490c80c44ac460d86240a1c7d7141b3e1ccdab05aa45a00b1f5cc80a5612d6e160a2d7824e222704a51c7a011cb (by decide +kernel))) (s 149 (k1 6 9 26 0x55e6fe9be3928b2a2b44095dd6be308974a481d5e35b802ba92e8d8433275d5d0805f29796fd920f1c57e4e10f2a2e80b16bc0c48f2cc2ab8e995732847d423413a011414c49d404266420217cac42a324e4292450b5d88c3076b9414516d80846a44af6ba534a12563355b5544964509189a56182d3284b076b9484b4badc6d042e6779dae264c0e93c5a5876a5d31206b31a60d7621b7a2e95140dc95360e2424c2603cd581a4755f84694f330424c15b49412563136a02f4a4daebbd6fad4469c7a73355425daf4bdcddceb5842096fbd9e444c0824a9c1ed6d4d21e71603a9b8c82483aa08544830aaba2356949063369d50f2bf71ee4c1a26a6cb799450365b430939a5d8d8a0a5520e6313b1b85814b29c9a4d21e25371aed125d4508a1b41281b62050aae2f4b112d27094cd9b578a1529316aa938f4cce0c79c7d116569b938478a7db610e4a281d826ebf348244e0540c4e9e98f38f62669b014f41e353fa763528e6a12bb6d168874a41bec563114614e8b9739a4da1521dc6d565576421168560b74a02ff39deeb1e38cd98e54e44f0aa2b6d55b664e746f78228fa8f224454401543cdd6832a8af689f4504aa4199cafe98e743813c0baa8986b455b107686429b531e08f19261ec6ad341e7409652b16955bbadcbb52dbb440772e23c4799b1ab021a8835bbc4482353a911c154f142d0460414a70090b07c5ce588dcc0c34027c94ac5b7d40960575ea6865280a367b5b2648b4452348969a8a7029c9908e09dd5b74d8e2d70881b739a96008f4a2dab81973 (by decide +kernel)) (k1 6 7 15 0x156a572a45a15f8a194355a44119b1b6e12f0400b0b4dcf35a85c7857202c363802256d70804aa24245b454346a13688d0e63189acf8fca42a1449575a3050c72eacda426208d93146cdab (by decide +kernel)))))))))) (s 81 (s 90 (s 119 (s 141 (k1 6 9 20 0x4b75899337cf6d854996d8eb6648d667dc484b75899241e091eb8a1605394982afc50cccac2e92e32aa180dd115adf86734833700257f02cd3a8660260841f4afbc12651402d2cccc525578f2b11e2802a35ca5ce9e7509955239815432e04daa11ae6c9eba12451ec002e08badb31734a5cc272415accf1aade6253127c5b292d02aadc11e941146d220055ba403778208f83a7c4110ba9258234a8cbf9a31ce579c06abfc80eeb64315a47704ddce55379546411984cdf0c70c0f997ae09c2ad0456460e9c29c4a373b83cce7052d868bfc521a4eec2ab00d0426d12e022e7f84eaf4e48948b3483a51ec33157876ddb7c0423167a36796461811293891eb5c33241d0f992d9154599818118d253edb73fe0f5f2b0aa1a08926b9b20e60302208678ae00e29360a40b42fc0a474f404304ce369f3a874fc683 (by decide +kernel)) (k1 6 9 24 0x41af419d8b20498572cea28b346e0cb28f287ba30ca51bc7e032d1c96cbb7566281e7900b013215063020e99fe5c69d28c2cb05302bc10d747822240895e689479b0978115370b6cd1c675e3a571e92ab141c0cd1fd6ce64930671b7c1334809212983419f359b591e78fd20c224a30167841f0c26f00014aa26532491a6e7c350a25000d7e319d5180b0866ae3a8cbdaa31045260ba5167534e4d52b71121f36953c84ceace05197f2048e85451987f38b1e550933da8399643592f50292cb07152bf1f06885337523a1c73d484238b0098602cd958f0c56ee2121d051d36484d03c001545242ce8900920571150f214c106dccea2698d97755e311a2513d41ae0bd0e1c4a34e8f93c1e28448f24963898206b29b3df791563a682c21f3315538171454177e50051ee4c0610e96e5240b198fdf2948c0188392d4681325c1848c132a202101174b952781080cd0075f0eca891248319a23e4f03037a46e8cab2cc2798254804d098c3001083e6f9b226295560a6e6d04289ee83f1b2edeb (by decide +kernel))) (s 129 (s 112 (k1 6 8 16 0x799a20832a16caebc61e334eb8dbcc8e784190ca32d4eca4b70e64a360f5fc65ca35d6f35c1055125207a97e786649651d7744b4c84aab5d112d3041a96536692bc17892c25cd5347893e060304a8f140861f440483862a04be1662a0314ef44002026659e0c9d024bae194a335b1749ceac38535132464accba55b00181c4273009c566bc32bc6812b (by decide +kernel)) (s 122 (k1 6 8 18 0x21e1b794e604c55a962428eb244a4cbdd1c88e1700b8296665ed6ed3c8f672ca2dc43444cc2113451dd623408ec86b769ce8a4028b92ba64e33310447b923beecd246b3a82381fa7150860cb84b7ba58da8210739760e7e4a382101d12c0cda5cbaed5b994d411a0e145ae548dc52b2ec8d826a454cbb47c2e946d9afee0eabc546442370f3752ccb9dc92d193309038fc72b54b28ef2a15409a49724b358ca308302e2a842a727a5975d152968d4721eb (by decide +kernel)) (s 114 (k1 6 8 21 0x3f6db75e8e86425ad04d2bcb355258dcc0e4ba875834e19615652913864a4c04b3083fda27b6c8329380481f0264e638021aa203a57ef84e4995dd32aad15586bf51c15604e07821d075d043d90916824121e03b0898556d1ec52ec12d1a58d040e9bac10d20874727cd663821e02acc7e669e27843864c02e1965d0f2630cc1045d138a4ec8180dee2010671270dcbaea8eb785564e371f8a4418168d00b322a6a71a3b54174bab18304b080af2655086a3 (by decide +kernel)) (k1 6 9 22 0x47170104867e900a584c23f8c134eb60c0304fb25a22e3b89be49eabf4383ba41ce67335ad131efea47284334832adb31c021aea3332983885f2f7b8a974720d3841b2f46a08c824f5fcdc657fee998e4d0a08623c4572b40d752b081948196a364ccdca5d3280b30f46a024b11aaccd02c05157e4e5882f00440e381cad01e098473a925060e739b942cbb34f657b48b525188d525aa26a071f974b0e38184d52b2b19454ea7a70db21a9260dd980b44aebf083e566681a8af60cdabd4595e2cb79ca02e982626d127347656169c703c1fadd5b6dbf8a328cb1947c93f1c2081e325e4e682ba792e0cc12416a0482e9ef1c78f524557e52d4e6a9f8a32188e9986489d8a594419bd28d763c72d041d16055a124c055c004bd34e016a0ec2c154ad21a055d035e38d4b000a88b3a71b2d08a1a483a0230d441c3856a66404140f693003306a85d78c89e4dfe3e10b04a3d4843c4838de6966a1c1f2637e3b206009bedeb77520bb7329c1c68e966fca41306574b66fa2260d10c0b11a53 (by decide +kernel))))) (s 117 (k1 6 9 25 0xacba4c015d109a3a61aa4e0d204b49cb2d05f0051c1091a47bf9a8e06c9a015747495e8c986b802bdd4138213547a201b61564f31657579210d76c0f402017b427ec5634d4703c5c58ae3895d56d920c993c591504e3aa1883fed83a5734019cda3e69e386cb2435d05d089386952e694e432b10ae4c70f342bff1c204e01774f37055ef2572697dbf882e86b94631b00493169c6052f2884d50d14add3d483b32684555579b91c60e138098da2cc79e32135c3b5fe6510aa3503f294b838c666a2d8c4b2c55098c3f9951c2144cb9e172b61614ea0894db2b5e8f28994ba7f2e37d52572647214eb2f262016734601b74f5480ea6bc634e46f0ba4ed0a6180d20dace16b8030704bff521f11312bc556c36d749691c4141df2420aa8ebc76be239ac4a7a3a2e36eb1d905451c9a71e05746442e8ab95a2c100fba7db553475e32104698e7a351d282b920ae9c7380d429d6246b85b04f615e3d49460a9a50e2f29925c2a6536bd6eabd244453459a5028ea6942974b830ca393586d72030ca09470a75e3e1a33188f97d965c415949c05a4c0064808689d10e638885908d55c510d1864d5004f0f49e20ce8d58009a8e3b2a9c8644711f0e284b (by decide +kernel)) (s 123 (k1 6 8 23 0x6da24206dba1ae6525aa8b0c0d67471a2c0a10a3dc4726b550da6413907a82d19806abf00482d6606b04805712d2ad17e26b01a09cb0408499a6584e225c0564b5865cf25981bf0bf4993502ec3055249ac8b4cc820a47426713559783124163d01316951d1c48bbc37d562243f05173db225fc91a8c088c08c17110459d098436cc84014f5ba6397decb8b050215b24dc78e6b75b21084435cb3271d8e00181e582619294d02468c08829f82c1da640c761811a0de806bb25728cb004c3a10d976258af0404cd02389f223882b41a271e012d54493e145f855aa156c8c099924aa23e212eab (by decide +kernel)) (s 122 (k1 6 6 15 0x5514ea06d3819d6996c38c2ec9aba0a35347ed0540682c596111450ab023f29b2d4ecd1bd6cbbd2aa (by decide +kernel)) (s 127 (k1 6 8 23 0x1369065a4e0d294d27804913407409b46a4904524d0aa780451a34c2e03c0a7780c5251cd625be549043520132bc312eab5ac2481324010d093092424d60351a586d8e2ad921640aa5de4220826049ee1c923e601cd52106920629116d3f280ae8a84855064c826735a89804de9e34011271ce12276b509186626743b012134690780326a31ef06b9084e1e54ed11837ba58059441c13b1a2437c1032c750061a32b810f99b2bd1978400e3f06ba11d804cd4e6c7079c3c0c0b6a9032a88401e972ba4b6ca434f00186568049d0ab1500dc3a0d0830e1896649af0b89a27e13786148f5c196c7cdb1469755b96b977a1930b4211629ea0a424d49eab3515083004c54e212af4d29eab190415010c68c982a20e806cbb (by decide +kernel)) (k1 6 9 23 0x6481c2841d4d28d042bcd41102a3ad1a7286823824c9ace965981358f3c64db1c0b48b98a752d20649093807535a7262ab32e878038ad56691c4044291ac399009d40ce613082d0f147a4234041239a7229af0b650a9201447439f0630533ad20e660ac1f8cc22b20679104d62375300148286a4813478a0aac685206594d6442590741944200f55b576b558794be32a9be426d1019c6f34c0a842d72ba563447184d428b311e0c635f0e1676fb26fe668c8ac6937aaf169126d12d55995444030b3a2a10d5b2441d2103387c54f0540e755445accd7050425b2c888c905871fedc67eddae14e006d480c8884735c0d1539e009ebc72ca48042084950a10c3e435238b5b27c96784a491c11a085d8093ad3b72c30a0734c62cc7821035733aa22e1a53 (by decide +kernel)))))))) (s 95 (s 129 (k1 6 9 22 0x1f9ce0733223487e041378054154a23c1501072060f829728507109e16d43cc002622ae5adcc1252cc49546a07006eb7b987621003658942083551298732645fe44fa19c4a09b0b419933b4da75854233825c032e0a86bb18b08a908c8070b778c505072a23f481c1ae03a96691e32f0755da46957bd1372a6a2cd2a01aad322941008054658885b254c5c9978375aa129881322e9f702907a7a9addcf355440f5258c838d7bca8e5448814331298b118322c56a172cde1c4e28438ad32f0be08f04a31779fe08c4b7e60aec51cb412a0197791184d26de407b529fa800240414543e44daa845cd2065973c71aaab5a9968bd3d077136a229272a86422fa92b19ae0008f063b7cb0f7c6e09003204c7326994909f99d20730741c6010b7a2055e8ca6f01a794150d26eece1a04a0795f39a8bf125505f94a6e4108817cccba660b49d567f9a9190d7044da46a894bba3504606adeb970b84d7439596e5c450408a629dafcaa5f2e9bd7892ad1f09551a30fe054d4629ad168404064524bcb3ba3b90c22d6c2af1255bcf07cb66a02026c6402e9c0464598cc6971e816b31eb077cc5f6f9430c92981033347ac3a042c8157f9d047d31b98711536f8f5bad23ca50ceade73105f2e9a560d54ed2a1183e035f920041135b16c3 (by decide +kernel)) (s 117 (k1 6 8 15 0x720cba4082c167daa2528c3e8ed37425a339e271118946dd174b5824024e342c66e526a010ccbf56a054298df3ac12c46022cd70f904044299c40330fd6200ce108d62110aac998267d0640488abc6a6839e0e864b8101375b860889465a3c01c76e0d564173b974642588d873b4c29e4c75f6180260d0f1be08446b743c3a29b25135c78328d9c5222819aa50148504422a190050618260de5c229a096cb4269214181282aaef8c188f8b (by decide +kernel)) (s 141 (k1 6 9 24 0x31d251018046e1918d2225ae5a9db44aa670886006554423f26b44a2a8c0422c0dab5a6d420344b0754dd11187090b4deb7cc023c80260f6b969c2ab60a90e130c90e40465cc5568b2c146b5e205815034b2003e117970d68f38bb5e404702e022c25c7496601dab41c0217302f5303799dc28c9800eab1c803a11192d143f7ba04e65a865bcaa0ad862b4ab79a64f514fdc568155056f08b31896c5cadc54a7900cb4c990a98bb9549611753480832cce01055c389913d5ce238281dc25f2c0c04401e234102c4a280a09f80a88b7e65b5fbdd284441023c65dd2813205a8d71047b0602ab39a9c525034ba5ab8ba32ca946871c355b611832ca70a883801e8c5680102c62813cdc81490f16bb305820070ba8ac68b2042c1a28c553ce1a3142888b4814ba198d00dc2a10c5c059c5c16a92d69700aef85cdcbd70de0964598f0b (by decide +kernel)) (k1 6 9 24 0x372a4b47123422788997504fcf1c04da01e8b483c6289780a1e915d171eb4e094a962e81ade01de459eabc74808239256b743a48e0540346b58dea98598d4027916e3e85d1298a02d08dab25f1b990a5c5e8822201c8205a2a99ecc4a4e02779a5c4a5cac95010c4675a266aa0382e185a6483b2e8cfde5530f660051c18129d0851c5a2bf7de31625bd659a04c11e502e8c0d3a404228107ace90b64c83a7a71153cf53a2cf16f51525c2097a5031d5210b53c871fc086b860558a966b60503914247a02410442a38183d1ba95133051e7487bd2add22e624e65a8a852ebee05492887927bd19274c10b1c8f1848de8460c54e6910f8b95a24164f303160331a81e8a8e9c090143c80551e6af5233a1e2a812d33006ab6f49e7c5d4d2a120537018849e3168349692ee4f0e053117312ed2a1285c92137816b8352348500c86813d33207082d2190775b013c143852c725c0e60c4426911a8e025bf3a9b245100cf0a02f57ad20512f6db403a7a9014a5f162381550b485173c843d012060f471b6d30279cb0c0104238be14399970c68a142c510492050aa05026184262b04fc3240513c10cc8bedf172554a03d196d920c39a59c5f68f5c29d4428089e17108a056a963ce2d6bc2c6baa22 (by decide +kernel))))) (s 93 (s 110 (k1 6 8 21 0x152c4ab480b3cb2a0a69298527883172d4b5325a3c9f90437cd0411192d58f18880521769623e204ae7301484952c5a395809563b4900e08e5b084dcf14897e3568b3c6b169204094b0831580ad1e7371f2a00608ba8187c92542c0149071a0551a80dcb521a3118583128f99656a19e4a4952435899a52419072ccb55c4dd6d6166f0a96f55dfe4fc42fc34d32f1d98788cba6885dd0b096c80a72f82d346a588a1ca81332eb4f0a895e07921298be4d7c1128410b50d3429f9e484410b94675a34ba8291fca3e9c02529761cb51a3ca20d219b35a9283c42d47812c13a7dae82408f8b (by decide +kernel)) (s 115 (k1 6 9 23 0x1d983b033f87059ea211f8d48080d0cf42610cd220d61c1b89c33d09c5d3a1958890a9054425a4412412d0d0c70cb50a517221d69c590c32d094bc2e52246e691c4df046b60fa1b01a969230874d06a9df6e10e98a3bf0d68e097b7c72ccbd1d8cb27c9a203470a444b1a25468a57465b330fce011a90865d7aa583a097160a7c9e554423cd1a110c6426b62d937caa583a110c4de7c8180e15c1d01054337e1684e489725a69ec7641ce59025c2e53c2a56ac745e449be0af73561c01f16a99be2f25a656349c00aa1d26f62e993c446bf1eecd61d21934a638d2caa18e78a15b99072f369de01c727d8a90035ecaeb6e640f9d2d1af6565d023ad24134849cd10b267299a801587993a9028da4c3f280a180108178b12d6a13ef4c5ad235100a714b06bf51d0168b04b55123a75146d2f212f4cbad109adcb05bd4628216ab37d310ae8f80326623 (by decide +kernel)) (s 130 (k1 6 7 15 0x95a2299a790d4b4351a30a790963162f45aaa3b0b358ca25bddfd8a5c57092221219a02a162ac61c060832f0be50282053b80c1532828550d5d8aa6179cf25a08e2d2852c4f94a0e030cb100914d50c08d62578534c5158ac9f84426a40268bc4926b58b375884f41852c471603 (by decide +kernel)) (k1 6 9 28 0x1bb689d53492f25a70409bd84cf9101df937b0e1680884f8806913c89bad1d133ec22314d093c89be542d8e178bf218c56f550625a26f04d35e9d8f4021e4d0d7530d326b44de0bc8c64396cd58c3859b518530150638349d3a8803133d4a7ea4b1a9e8a6b519eccf1cad300884afc35d39d45180932cc79a9ce26043af1f166326789e064024074662833bf0a9bcb18ad821e1d1664a2a10ea22117c08ecde381a5a79f2bc4a0e1e2ebb171530f8679d280d0abef187859a4d2630db8782793a4c2fa6e10e9044219f1534c5e73aa52f5146299253464b2e2ec7432947a386096954ceeb5c46a65c41982677326097cd44d9e5f0731161ae9cb0c079c598f79e301967669247c6a9ab20e791d013d71653a8075e1e2232998d5c28500e2fc625acd11d54726e03841656171303a2162addd690bd1c4836e9653d6e7b50ac1348b3ec0540695be584af03e789ac190c824ccd753b02a1884c7f8608b7c2174a860132442a2d3b6ad7d65d0c20dd8b465e646845f33f811012dc31ad42406c37af0bd5a675a20c01f8c056d179a32f47c364ba728a4016134f34a7ba1e42c2b9e24d18512d9a96030284bacbaad2d2164b82303cc0784f5a5011c02912145479a8c2c86dd43019a0284ba26af8b94810eb5904d37088099432819aadb6150ea8694132ee27af83842d4b (by decide +kernel))))) (s 88 (s 114 (k1 6 8 20 0x14c1e442cd634686f76746ef166db3c25f1668b06969b442775d44ce8704606312f3c2c73c111a84e3c8572a3812381b5c3d06faa42e96684690afce3d49811e03e6d44cd299ed1be488934b5e06c36bf39753549f0564f43e5308999de032c9a888e40b728447a0d097f15432e4d74a54223d789a62d1d8d444a3e1ca6ad718c49a082895473e411a8c7a329ab5b0dd104946725ce1d8e5d4a4c96d126f3e385a764125186a5aadaa412cbe10060b044135094a91385121a61c00606f1c13009a98221d41249377110208a51cb4a0ca093a90420c70b1c11246346947cc58a4cab (by decide +kernel)) (k1 6 9 22 0x22d376a121f1168104894e076548244af268106f2609128a43e156b346859809cb7c2ccd463aa7958ce2cd5a7a05ae08770f9cab2e42ccb220e54ff250677e0cd5a6ad660d69c1e5969ce19e14b4b55a7107a10d4918323502bab06745411a2b5e5c5232ed2bb054032210a884274e0a7019290ae0b0fc5291059d45604a677952b0cb24a0382068cbf5a3a5231ea4c3560d1ba1967cd2b15a0474b5e46d214a85cd86c2d7641609251e04718dea442f56c2d3aea29412d38c56c712f213404425a8230a4c680cd0eb56fed424d40fd64af9b4f1b8d0881967ccabd18cd4a493516b0e757c6054b0292084994bdaa36d37ead26a2e28e0b161ad425f129997eab5d59cbe030a8b4d2166290c07dc08b442162533cf53a9696080b2f865933d5a0cc5b594095a5084ed20859964c3ee55d562b4cf16452d0ef910a8095038c8b1f78a1662d66694774942085e878a94a2292a88216b41b7ce2c3be490883d64cf00add1d24a81421342b55e3702b1464ead6e426f4a64b498449a3253a52a8b4dc71836023452cdd1974d05860294c523d036b9cfb8831a38aa0f4a3024adc12101303688c28f4042e78d82560891b38c4161f8244a7bc4603e64411a778b029558cfecb8d04875a67f9d02d08cd486f364033a903d113e6cb2880c504046b4a4e6b6055b966b5a81b5c3529875cac80215de590510597ff8e789dea44d70d8610a646a6094cf9b2e14b031b35974701ec8d61fcdcea9c7558cb2e67b580f0c8ddecbb38dfd458e31e1962b5bba930844d0b2ac4b (by decide +kernel))) (s 96 (s 115 (k1 6 9 24 0x566c137158ab10390809503b2e998744c70f5d082450e585d67c011d0e6a8f8100ce53a8c00ee7a23a286a7020c5a94303a1691a6a625141736c5041080cc99a25420e45814b51cea0c303a0131f0472d21a41e28294805a4503c19f3848222ddd874aa4211033869cb08228e6c285ff085840c381f3c3e8853558c404099e0a1c36ab6867c157a89010b174a70270e571a9136991092cd040e8ec022900703a66fb419d4245a216c4c9072f48a426f09f71609300d58ce80014fbe8d807242ad2034a4c0c2051881131c67df0b1e1e786dc6b3a110691032d84a4ce40e99aa9355aad25f1484ce92a440c15683103071e168ab4652c2134663b2f8a4610960ddcc8c116e006c5a24eba91f069c585276688c12d7385ab01c0e6b (by decide +kernel)) (k1 6 9 23 0xdce9c69b987f5707ded72d18b13a6b4fcce966a06a90f972de4b1b915913aa5748b27cc8b322e58f394a5c1a22117f012d1aa124e7e96b38e52b9ed5a444922e68c0a98196a7a922e264f9b24ca394ce68465364a987c02e05cc2c56937e0020af8e7ad06889254296d8848ac65377a9da657cc6111cb6aa5d2c4680b8d99ab6e3cc6530400c6c888f43534f4ae170c9c0cbc409b89cba3230f0bf198d5409c129d49827e1e373e388372e7b64b823e0c3d616c80e5d1718662c616806ba535422774ae8887075d29211a0c4cf02605ce140c74be49c3a70c40c6e3f1eb422638cbb48c68990950482aac6a33e654d0ad320ef0616673e18d4b42e2026e94c314f8a076a1db8f7f0820618ca98d30b8947c61acd16ed47c42f0b52ed357aad3771a909be8227a756e00422281f4b2238221192d71611ca3520f65762a6b0b33f2c130b9cd38316293afb2b3688487cc5aade84cd66d52d03149c0485c029a1f2bfa7de690442022e2d08c06b3538e34695b53f53aedcf51a4e21554a917a356b6e416b3608094b1db85e70a98b054de69887957b714858348575347a4cbd1aad3764abd5120d211f04252828ac89cab405eba13c82a6027cc8b31ca9d4d2c731013841fb99a71e73a888b34f845d8d16e260b1a4314a68d6a90f2c252cd4a3e2d116f8456ec35ad41be987c5264b37bd76bf04320a9803508a420c1f35a22c0703 (by decide +kernel))) (k1 6 9 24 0x2e699a5a1f2894cb7006740281a83182d5611563b4088b69d0154164b78954607b5f83460e0cb89a300a37169916671220bde5574cc1cac56901d4415075c2e470749918694a850b9c59168d4b42651e011d3c82ba8141d4744304b9f7c9266171fbdb0e804a4a6096ab25340aea2e617c402c665f9a4010b7da85a469ebc2a7849baaf1da58d29a04cf8a527b1994cf19f71e35690588b55500d2013168a277a691abc92b2e266af282e3d70b44d7bd299e4344374998f5c28385d300819aad465ce2d08c7597143a8b92195efe2dcfc0693120a9143cea16172198586448d584e0a6810c967f73c9530cc28c3777a8a1667ce242d4b15a5c2a483a71ea43e793110c27141043e4f4a43e21625545593309ba70e08de411516685926a4ac4c908c89b237d310b318cd24d40a83955da8ee2cc224b66c92910ba62cd423af5595373060b4c4d289a92b0410d212c6698a822506fa5451664299890f8790a3a48149d62b1e94c8482e4d6840d92d583a2a3cb8d9725211d0f9c3353c92061528e74d612851f3429a52e0e99d56b347897da701f77a514ed4ac8934a4cb8091008569d01152c69d0d6140814d74c1a62b6db0515246534a90a23d2f8b01a2d2a3f70a63e44978ee5929000e6c8554b8ee121f322253422cf8aa3f29321eb106348f000649780e18d061d456052044d7c5d3315668338b6617312c99b53 (by decide +kernel))))))) (s 101 (s 90 (s 119 (k1 6 9 24 0x72dbe49d9994e2498e84527db95a0c4900de91c41a8c7a8cc705894f5637a070b6e91866912296008b44487c24ce083300900f0671d0c653ed3e101a07067183a11ff469d1e530c33a5c84d3469802cad080309a09cad1a970592f04a7ab20a7d1724a8acfa22bf4f288c81492784349125001278185f1e9cca54e1d013d28c8c8b1449325d15bedca25d60e90804b241be5d844ddec834662050437a3d22e5e074bc8284084b259612460b1f5c16fb4e80118c750fcb27a2033fc4d0917c4e1d18ea1f882cbeb3a549d0031a10398a599f7d14e44607a41f512688871b608494542c8cf521da64024d072cb0883c1ba325b4505a1096249418d39a31e87cc1988d53b52486c2ee03b36381b246836cf40eb9dbcc907423e5c6011b28e951c12fcb4792306c96331d9624981097e8b9c37c9b2af0128a4a41f3ecc81cc64dc30fce173b682341928713ba00a097a3a32380232a0b9fc9014f592623e2c922368ac77079ac51d81c027251349822ef7d48a2925e1f32195324bad0067e2367849589fa31c0d9a3348f306e94dbec21cdce9860ea49a047e3 (by decide +kernel)) (s 84 (k1 6 7 16 0xec9d036c6aee65762548b68404d65d1907468cdd87020a43580fa3e62cc2d56bf068744047523a3eecabb4a9348e3f187841f0d106453f800cefc11f2d0a4701bf83125dcb66917995d337a1da74327f0296c6a1855d6015b731c347c35f80341b0c08e923427e1d91210e93734d92217a70e49981563608330535009e88089c0a10cac19973 (by decide +kernel)) (s 114 (k1 6 9 24 0x3b57442c16db221d1c4ad1957b5baea211505fe445d03048bc412c39b14c669ee9050d06774b1a5130d7d9d44c52cd56b69070f0fcb15df09246429526a50992d2033a2fb9e4d322ee95a766012ef6ac5602268ca88bbf02a5249502194d20d4645dd2948044186d7a72689542a101be86d5c5f243bacda29aba8260aa00103583b5a02e6291209a4920b6a818ef712643bb8b4602f855eca6bc634f937c0e13356296414922a69ce1419254a2cc6301e089a8a010071fc39469c0ca2965b535030620d924d177418d7aa026bc664f123b566a500c38355cec9f341f3631094a4220e033f1cc426ca20338a54020106d51e8eeb6614dbac66d78b2022e1ed5190f95db9e54642dbbac11c0cf209d2e8c3b5e23f760bc82f164a1a94b41e2c0c6ab28ee8b265cde586b6492708afe514b12ae8c819ed2132a60b19f3ecc73c051a938a7406400d711a69c01030da5dc16af5372e416d0b146b268d53503527ed46a975a066303e68f5510506bc6232c9f20a2f01bfc96300220c36ed013c695c287069b5055c0db5cda24c1c1a40fc08e198ca6a8910148581495a1441416b6a89068110824e5c1059730787abc240d400e75cdd6f678270c904c311a62e9440d1e64592443352a4268e178aafc04e07dec60cc9faa2690f1249d908da6c80064159204af16a2433162498950e20b02050b9f254a4942028da9a7ed11f03e654feb (by decide +kernel)) (s 129 (k1 6 9 23 0x41dcbdf8c09962485403f050c5c087acd09e6527689e7977be0cc920edc083ca02c6bf0d26151ce74c03b4189c82cae04baafd645481965062329478342af92441e139639823400332a51679d3dd1dbff32a86bb20974bab2ca51c1c9888260ac828a3673b8ec3640c013101e72bba08c769538663a67f4f5e923e09c99651c7a4ca4497054503cda8de8a4978f4a0474a55a28330090512402017d6889e26a274364951765032a44d9244188d73906a286cd920edc26330a809fd761102592c0d1b3818ca9973e488a27610e5abbdc4803a0816282397c5270c66586eb64c3faf464709ca2be08fa5e1260172086301b662a89418c268d92644277364492c60cd1679b4638526e84270aa797cca06790c68d95018c25806516a4c929c28cec83a05da02eb2c87695bc2ab6d7d7a37ce80e052f0c760a9e3a420d6574e12df435369eac213d78681328541169a4fc67b2090390a322d2b (by decide +kernel)) (k1 6 9 22 0x26cb0ca28134c61cc107614dc48d4c96e212bb855f0d8c3983368730aa68480cdb6f303863e2f87d0ab276a07561ce95d8c83bdaf56f20b4e3b2c18425730aa48334ac564bea985cf02a1c6e30cca125c0667415ccb5f0a02af86432749d5f39904e157bc7d61cdda5c12070c654de9085b6d90435d2be8abd69983bbec820edb70e41389a493f1eaa029830c9b26c51ac0a1778207205ac9257e387d660a99e44965c4d4ad0732a2934268c4641d1ae84ca139d00f6a05008e055a98358341004fdab7a12b925c0c93534a8f59c6e77169aaa8234506737a2570a8f4a45a21956d96a29a4930c96ad841614123d08c66891d8841a30dcaa2adad505890282321973959289bcc5be1344d0079528839b50d34e06dd06c3aa2526a5bc3864cf6d11720ab884cd4a8d55c121720a5628e80c8a073360f13863e2f76c92f29284a6e14a3c46d93adb2d5b676bf4bd7aaa4f6606a107b6a81413e02a4f28b71e364c87114600419a4b9eb9990ed5303ca2717cae6bc8ad92148a2ed8e33209cc12767db224f85193c6cb56b99b4f485c4925eab806731a915fd69580c56adf658e88092a961b33492f647404fcad050a9624e2049e97a54db125e4764541228e92ec0063466d96af8b848549d0962a6e08ad80ac96011b5f0f499183d6d495c250212c30d2a28d38c376a08c6a534e004a661b4b225c0b00047a9a5a4218ee191e85cc8b (by decide +kernel)))))) (s 88 (s 110 (k1 6 9 27 0x6abd0b08f1300b8d2d7d6014f37ae605a6629246076500742c8e0334597d2135628282c9e3300b99a90460a62395ddeb4428335232a7194c7e55dc93b3c526e3e9eba6af109140ce3875d812d527427d27901169e95deab3da477137c1554917223c1603315940e58aac1d4a471033e68b6554a44513c040dab292b6413d6245a7498cc700a46c36b9a16b0512f22b5236704f2f91c5aa24178dade80f33419a2abb5abc8c327501180032b1873a40843c81eab456448f4ee38f6921422af3400cc5698da2931be817333e695d268a39b5253c60b47a1a91a4ba4ad8b4e20632380c40a3421318124f4842262361aa08b772c02674192e02473cbd3f7a08e1137a61a8c8e010198968a551191c6120297560608c3e65cdd33c7a20da6a8a491ab5086620dac67975101272422e8c8a2dbe7c040f5153cbe47168c293aa91b65d55501f84c522e0d3b9145a82322ad122ba9339d4cdd2a2bea44091ae30667ce540791012e2045e79243425fa68900e24e3abc919f2648f9c54cd8a1e412510ea22033e679b6bf0e63025cbbf5191694827766512a4353d204d293012a39b5c9212dbac2bb385a52420d715e55cd0b (by decide +kernel)) (s 122 (k1 6 9 23 0xa5ad49e49670e866980e40227640c0ae66af81a19f23895dc8b9930226019230457a3ccf336a98f445c1814a46085acd8a92e39f1b2d323d22b896f79a28a4ea301ee34f5da125d530e8468ab40df06dcd19d154d4e17096b980b84b8191c5e193a621349144814f5141c99186c50f3fe08e89836b95faf18288b22365aee15b4f2580648c0f48c5e3d29915c0e0bc5a26d00a28343da85f54583fa0b4630ae6b4644da758cd5a2213194500469cd5aeeb4f51587331eabd3579f6460c85c5da5c0ada980c46b8fa2e22d00a38503386f613ab00337ae63072e32158cba03eaf96c1418c220d5a4b80eb44c7a114046bf10809f4b5255db1914e2412e21cc3e66d971746490228752896793046c5de84e0490033b470a0c4568cc19e03e66a04a56ac107cf240ce425b0eb490b40600a233615cc194919ca098d5d96b0b082e8c8a304174cc94478ebc53d7c0c16a6a2132cccd9587e750975b33211bc5d8707e0c987ceab (by decide +kernel)) (k1 6 9 22 0x19448694955b4b5eb8d4a94582b6751962c519091f32253370cb5442f69b22965548cdcbae2d1a8ebb3ae6888877e945178d4f4835abb07e5821d400d844f230bc64903e471e8c2d8448a123d2d733a23965c267cb298ae66a4aa42f454dc25104968a40ac15c05868755178ae7e36816d5a0933a4238226247c526d67b547540c25b2c215797033047108522b96b80e6fc828e2d03359aec6a83c482974e2ab7ac1a6d521d4f3994c3e132b2ec9a8a90e399e2b8a402c59a02aad0515a5b733dad55c3180d19e64487c94a0fe594100670f84c2e71474a46a623a9beae0f98f31616c1533ea3da7cc418c3899921af14c1381136d032d3e0924d45a033c18a913edb824f82edb240c5af115a90f244da5218ba3559316b88ce8b4ba5a14ddd68288de2948098ea6d70c925912999e7d81544224a338c927a1f32e60345b4de28045c0e76d9144da828a226958e705cd58af21d4d2486897573e600e8217d90a0a569b6d8232220cd9022f8445200e8026c0306f773074cd968b268d5f4e2c885d5703 (by decide +kernel)))) (s 86 (s 79 (k1 6 8 20 0xa36460d7a3977cb67d290384a0e7fa78b21a52be43a01d5c7d0e5d2c4883f10ba337a4d684799084a5cbf5952d5b1950808f43a00b48ceb98a5e88564d9b2153121515b75afaf8803aaf9c98a210975a061980ea46654c52c1a86393c4acd00a25087084f0430f254d19a1295334cf500207499eab1e13f0abc54d265e864ce6118f5308122ac1d3aa460081d353d4a569940a595211f3 (by decide +kernel)) (s 75 (s 129 (k1 6 7 19 0x4a7464c534fbde8ec46501a8490d06acb3c09350cbea469f292e266cb19a520f07a97e351cb0a879dc17196c83874dc66289a017d64adc52093f069c20e32ecf12584a08623f573b1751d0a9e74bca29a568f8b2ef24bbaaa824498f6a30c79c01f8d20041c761cdf1a8a05cc2eebf5b1ee402d2814cb0c092332502dc17281b36ca31290b (by decide +kernel)) (k1 6 9 22 0x33b930440e4904985177d225d212e3931d414d6919ead33a503fa8483c3014d2621ad6690d2f1c24bb9d7d7093278c611e2691cc1b0bbe73a9e293e34b11a3719cd42db4c13c8b0b495a2d301c5a19d34e2f57c94554d3c8316038441801e41beebe817ef744b619d3141d1566dd3c4f0c0a2831a339221b7c33995dea521c72c841de478418ca430c95bb8b7c5bbb50a3556119b0865cc4b65d3f6fa174c90165f5a5f346e49068816757eb62c940808b3eb63f6d21a8522e6d9d6500a0df1c9a29d82701c9ba5241ad7975e301c5d8c2dd3b78df8b82a20cc43cb2866690037c802593ac90f08383acc890d0eac9c33166e9fbdd88292579d0d6eb62b9d6b2af6d73451beb0412323a8674cc4468d78a714837d5e71f427b927341661cd66cd368e690662376a494d368b6c9028b989374a5051d5d0c166da629254b105382e70cc9fa400979d42c12f40ea09eb5481c165d2801e80e829b5fd3506b11a17ea673a380a74d8da982f374c39d2c5976dc00131bca73aaf214b2714c650c4003a12f0973a714483a4660464d8e21de502825fe02c2843cd0753757e081a6002da824e69f58734506853b15b6c955b186ca3880a12e616a389b6ab1b24b0222432e639a392eb14c211c36082cf812cbf5622511d83099b114a18c12b228c81d2334e43344d983eb0a8802542237a78dcb (by decide +kernel))) (s 73 (k1 6 9 23 0x29589c4c500debc52b0b066c11a8de89e8c3d1a945d1295614409541f68e4e93835a17841cf6f29aa28293ad6a6118c4e05bfc1b18a2884c2ce184db1cba46ec10b01ed664ec952238b964e1446e4bb5a5612252a81572cdd2d5b5641605772a9435c8c6b5aa3c7e052d384dccabba106003503bd8a4f06ff00b12846682cbe67990a5021e49c0a1254ed04450b70a217290ee75811bd0426a744e94a8cdf3a1b5412521b0066334e12974cdd6ef34a00e7896250f59a6460e815ee4d920ed8325e59228339cb2da27da3035740a01bd10a86b03041b01904b6a68d9631858e2c252c1c6580043a1aab579c594861540a3aed1f8518c2f22988d4a1b0fcda292f0872d1820e5f959252070ade9cb21c793a47804430a12d19973 (by decide +kernel)) (k1 6 9 23 0x6a6f985c5749ca02c7a070498f14c5a2338c2fbf53961252918f52345a6060060b0422c980a7154f24e7d1003e8d31ec66107a2f3a83be12821186cf009a16c4a21681036211f346643508abb2f5295a5e0488404a252554e373c29616bb708cbd30671466e096c7f242427c886a1ff5745a521afa98b5294040e17331d814dd6a4c83424d4a521712f0e864ccb87e61cd19aa9d716cd42356d07742f079482acd264aa2ed120d11e0246f2b47885973883998c075cf1c3cd05587a65b25e455d45b68b6255f2d3d81f3d5a66031cede2300534b886acb0bdc955700e6584f261d9d2d0b8c99fa4b62090018e25b2dc3fc231e9970bd31097deb825a500b231a931ca12c09094298883d7d666c8e5aab97118fac18583c54c9a3f1c83bbd1910bead86af169eaeb0190d349eaee053d399e485c8b055b8d27215b34e5c41de9814d4c16dd0932177a95ae41cd68c60355b4f33b2192cb34cf2872ccd62e2167840a42d0390885a63b27ab040b9913 (by decide +kernel))))) (s 92 (s 118 (k1 6 8 26 0x56d32e8977100934c0a7e9688a2d411785c9a83d4db18278bcf1902a02a6d53ed0c2d04845a0c55a30026bcb9be7052e1a94530c2d049408b52c39ca454048d56cf0a38983dc9d395f8241e5100f72341c3a45236c0d696c50fc31e0ae715d94640ea195694501c60c47536c9a11bc9205a45389445c0656d922a6f49a7865040153c1a3e1e80a43998f446734a23ccd26828f4a19714b72d1f117d8ef25a4e192c0d08a0964c4d7812984010201a634e0cda2f00edd62d311d7130904d58b2060d30e8a207a541d60a77817b93af28bdc8c8d534f4d198ae882f3a720fc4225ab134a55272e7808046654eab (by decide +kernel)) (k1 6 9 22 0x9ea7c98c6bc87de8a68182c1e62a84da24008bd2d69d9ea2d288bcf10c53e410ecc30a9b960a408a402d9377666b145b0181521cb466d5d9922ef55ebc14f76783e282181cb41d9cb3e068ce8c91d519d2d324172446169087c71a7f311980c47401b2aa7212eb4e280ad13d0c5c457f47c02dae1028bc169070bc0212c562ba8780c1afe840241cb07e8b9a33b1a247de491c865df64214101e469fc61bc47a59eab7951590839742b9ac7a105ce0946c5c65b9c42a4b7b23e664cb6ad22245a9b040369a7c22ec8c7ea142c0a5119128f24968bce6681669f75a205e1538662b360a68b86362f5510524b29a4538624120f99176325be2983b74a4b9007ae6abe24233480e23a1d9625a32d8cd30c90cc061b46ba93f20ac181502f496464e2694d18a7688b292231c1577e1f39a22f068a191e10860b1d2f43e43119c96974036e648b01150074068034ca8a6b060c51118e99d5703 (by decide +kernel))) (s 93 (s 82 (k1 6 9 28 0x1b2350cc483315f184b169738288c9a11625a4e945d246721cbb21db25b4fae251112048027260978d4a569eac1f7c603348869cbab018932de48d6164b84458109156995044723e0d2972b58385a0af17f9e2b2da6b17ab34ba2d1888b04a5ea242062607cd146f248313f59f1cbfcc5732d212db9dd64a2c964f3588dcc28f26149091e814be45179c340917f927885e2924da88ff04ac0482cda6a92e29e391132594cf3f8d5948a2333e6340a53628c0484585d6d508ddc303e765cd6ab752b46b5d105a28c59c990a454227059bd4141620d83e2b09a45c86af035859292e97f48cd69036c953b863a80651aba8342420248a2461e93ca20a19282035c3165d12ad3704912122332adc9523454127d11774b2228b1b940210ba163d0af1a12524af1ac2cba51e1661ca52e368064901ac8045b4b4d8b0db0461398cb2451ac8896c74104842c8680152335a4670941116964c5c2bd06ac918d5f17a354f09e0046ec447a17acb9e44f0244b44a09545a1001b14333562d523d4b458f78b91a0fa24c860444344d168c481cb94ad08209e7058d595774ca4b6a47883dd1066317d0d3091b949e11f7462dc80d87d25624e47cdeb (by decide +kernel)) (k1 6 9 27 0x4a31aa43b00b4ec00f356b2de29d505b9220e23006631dacb5cb483288b34b31611196ad5120aadc24938a0894cc28c80463a0cb7c41386a46189a915946f2048d4a08b8bd686415660abd6d4032212d8e0a3a51b04fdc6685722ea8661c010168501861423372c06b306f3a6a05ae088ec90046a1e685f16cb7a978341a9238fa1e5d5b7409a783c8e8237412a8019c591094288375006aa0343e64b48ac861b2240a773a044dad38ed1a38220006685957f929abdf8a192308b564c0113e46b89866215a1124217f24b8d1cacbb550aed8cc51a112184525dab1855b001696ae2c669cd921dc440a40caa1844e434f4f89a3b088d507e2721a63332cc68e93c435236e718d7b85003d0560714578e6b252a764d010d3a853eb018a3c8a8211b150484fa91a381982216785a96594084055cc244b370199d4969207681e14e1008ba21a45200faa053a769e5e01682dbaea9e4452cc00518d198285294646f8a0333e792ed06e45838141bf36a08e192484386acb204767f22979236b8678b57a5bf92f2f9c4229a62a375e5170e4938975d0e11723da2268d0b5a156404bb2 (by decide +kernel))) (s 87 (s 78 (k1 6 8 20 0xd28c83f5270c2d298345107a913239deae583404d450b434301ccd24412166f0640e7546d31c27a8c696648b74897ab52c0ee354c2a661d74bab01b07da9e45752d145320bd188cd42837813e9324ba3925f5436b24f8fd46883494787e41664954e17089046b64a08444e0153208b9f4a3f063250220e2b1a3494e20c9386adc5a70311a94d520a6c0e8782af3304b5048afa5a6662868a149a3f531e9297859249327967e4fc32750d0c989146fe2af5320fb6491d7321a40d6955ea65859887383232112292405e4342ce9a549d5f70692c0ee69d2a6117e0b92322968c9385a4b4a61955603fca314a9844150efc425c749044d160b9a2daa8a2a5a6004b (by decide +kernel)) (s 82 (k1 6 7 18 0x30d75d5023d1c651878256e735896a50b638fc925224ce1e937f95564a053492aae229353f2c96dc08a9328a92959a493b621322f1303e98b8940ed167c0977515322efd0b388552106cd14712485c2a117c20b3da675da45b0c2eb6e72f8042221ff5490c72af3ea884909faa336939c2d782d2469162e6c599211f2134a8b4e285c5123ebf51ef917031c17a3 (by decide +kernel)) (k1 6 9 24 0x624404a2626e4121013737cb60230b9a5ce9216ab708f465aef0748a1a81faa9d86b770e7d551d0d455de1b439a35a66485c1822b01a1e694011f8c2cc7693241211c20be3141387d3a9138b2a2e1d7a90e08cfad21196d9e195d3cb428d024d5135590b30f24b58a06b01ac4ec13c97d686562f25ae004a6689e51552112beac09b3046e5d04f44049af2421738231c880d4ed3a2128c02410d2d28a2f2a190885c456a42f8b5cf8821a7e157209fa495eec334b0f063d219a2460d5a4845c35a348a0228d2fa0a55290b8c059d9722e06b6bbbc5d0b9260a0d7881cede1996634785a960f050195a78cbad265b4bf08b095554d1e0cb52b4870c8b265fc6a10c0b9f0c58f3a6645382d3f063c2e45e4d6e3e45ce1b31867435bb911c0b9f8318aa955791d2421655897aac1a94bc32a2916d4f2ab4f1e32af7319d233a25a12f7c1907864cc1ecfc46fa4423298c4b11c2bed424522d13916f5579c126519e29844ce7a32239a75a5b5e00917dd171184435a4598df87b48b490bea4c5120b52ea9033da9c83e9ce8833045acd0d451118ea9189b7cb48843025b17995db341ed6442cc8c2d14bca0aa9f9218881568a87d16931077664978aa90c95241f6a09a9d3fea08341edb4d64f119a71c311968d825619905c22f242ce217822a71603 (by decide +kernel)))) (k1 6 9 26 0xd6f2d911fc4225178d103aa06c83c83b30cb0230b6f84609ce6e30ea1903a2d2d68035ceac0aab201a05a2862d66b0a265e210d163d0289c22311171346c36bc07960816b6f0631153257660464904915e105a64151801d38830016e246d509e29c271060065171940c59f35095a0d024d0374b4d19ab020749202110a98120dbc380a3b6d964d18ce4ca1433aa5e150f90350eab4014bc2e33a47b6cb4414b218620674c407408a5297081cbc0292494a4fd50b8908874a7d5345f228c46209286f30320663352a19e17197a29177c17c8cd131bc0dce9cbc4e0466882aae16c14d0489499c1b9e044f6bc4e0e2117526ae1989aeca55dd5a6c4f47aed698a4dc3a908ce92c4d44ac1c47a72c8b65715424c0dc90b916f83ef86257b9410218a0b9f0aca3385a74149025ef9f7c2d46734a22292312243e0e595304f29920bae6b80cd2253d8b4b7254fa41a4fb4c6a3f521c150557abf3109358cce0748ccc819da99510376a2563b58896f5087031b8c36bc290a895b50c8c60d1dc813724256a5ca5cc0a760640cdeb3e763 (by decide +kernel)))))))) (s 93 (s 86 (s 129 (k1 6 9 26 0x126b0720295183130b02f42cbb6b808c6daeb4c252cd89b4737c8078ec38d931cba7959ef2257729a28b1a4c5d2d86ec45194e3c3564a544b74a5b90e946a5c859918252c8a18dc6f8900349a01c311c834faca6034811460d65697424596c3728833f068b562c8ac904a0304d06630024b1880495fea6994f2610d20c74b9165b739ac800dcad29a1dfb7189d4606bc6e1696d78fa9c8163bf326c78ce5f20c856cb0905d36215726fcc72f90e31a2a6eac48a1815fe392565603055064611374726350ccc6ad739c21a72596a70bc8643454e72038610c468a65598a827bca13482e6c55f2c958250c51a14e52f20ecdad33b4958901b1375a2fd40b45ecbca863edca8ab22150ea3a6f149790cc2dc9bd6595164947243745863111c07e54b64eb4c9c31e8018d14e900deccac80e6acaebeb57c28ce592091d8eb6bf2c8efba0da042cc47b0944965912b9d771f8b4e38446080d03d657b95a7615769a639ab0c4d2cd9a652b0804a5c10620ad2a0d7f5212949769916748b3641cfc4ceacf2b51c310ab34017095f908b31d5021e50ae53891640234d30034ad14a32a0d400cfc95e65764c2dc9cb3520495ea8ae04b2504ac97bf564b2c2d8914089cb20a3a50aa14d914249f5352177370abfa0442c86018855a652ba8e81449c847565d695538510c04847924375d92500d2cadd6c958550c6a12250031f26a842bf502bdc3cd565d28091c49392bad242d19833 (by decide +kernel)) (s 73 (k1 6 9 23 0x3a505d011cf1ee34f02c844051d364c6824bb4e959a6495c77bd7a3ad0b4662b4ca8356314b2cd0de2f16a08e7b120422ac56c852066f178438f708340fa66536b7350136f42dd282e86f020ad52c7b871cb4ac543e8632882b6b97445aa960eb186c112354f1f74365907969764539643b96029ba7f942e9a4636a4a466434ea49b83c13d1ba0a0ab2455a1c71cbc294a0a113485006757bca49ab690b4a2ac86990b0d9291e2d195108ec894e59d252b9934ac8c08711ede2f3c152507176c506b31b8421ab0668d7af54af13e806d0211e6a6e31281a793d2b3adbf92184066e9a03c11bd6d11efcb86ad0b46765f287372559b1269d14838c28f1cba29a3df8b0a829ef5b96e92124da31212e82306c2535a66920812a95851310f2e9f9b2e0ce5688f72f5a16cb736a83b868c7c8521506e858d69c4a6a95116c62924503036901adebc2dc9bcd63d0969435398ca20272164974cf0236e88b393b226c8d176ac98b3a22e88c946b96622c85a337a8ca52d0d050730a552b09e9888717134e8347a6242dc9aa9d6d571e92423fcb3096b182cb1b77b5e24c584f350b6e60c2acd3b3467390779e5511bd131ae0c4e00dc231bb4c5eaa56b35181dc8f3539110479ccc603 (by decide +kernel)) (s 145 (k1 6 9 19 0xae9196a4c2f269c1a668288c1a644c94d971ae934c46c95ee18312c8a843920666a99747414901c11a377a64fd3d5132f72e54eae9bd7b0d89abec10634af76a5312cc7e63460c432f542a44d46f65e248313d8156423757ac5688226d945bd434cd89c31f16034c8526f9208b3db85b46aebc938dc61952932d3bc0330780a35ec1198d1bb678f91ca54b4dab9592da5222081ae3d68f58965b4c1d10f21a05ab5e06688434795fa88e33a8a6a0040a97bd15eada74c21206846a119aa6cf556ae4941418d8aebcb2326d0eea044ca9e5c5ba99282afa9e2f7834d461eb5668b6a8614022cabcb4fbd2b5245aa5c5cd22d30a0e8349ab3d24eb8ca044e3e4878ec91d45a3811b570accabc843394d10d534cc33aa44313a165f2508a46721c2c2271b403138980d1537af0b (by decide +kernel)) (s 137 (k1 6 9 23 0x166c1049d443e98b2968bcdc89169f5d59454ff2c4604531e886d860eac4ca9d41b5e869d50c513171603402b2c8a7601489e09e089c25a618b81b7cda7ad4b4f6a5a532068890f41c32f5c63a82ac27942cf1e8414754819833544d475e41ce286315105b429bd3108d0e052ea2855b5597c58974b4c34c727974f4042a625152b043a20022a7d15661d78f10404f1e18a0cb678a32a32df22a316f4abf5a335672b151c720841a0dd80821cd6931126f105b8928a793415c83d3921b546c18b6a11c5d885bae54924362f6148d254debc2f726700c3069b003131004d4b70c613c949e8674d23334e918151e624a78062210b4c453d159240208d2143823100e22ad812d0062298462620d224823d103ac2013d243eb0a60d9e734236933cb7cfcf76dbe0195c8d1983374d140d3bf4adf2d2088c75b435675724bad11de5d90c0171c1cbf00310875d413191c5e5110ec7b1c92716818819aaa37d25ae2a0c4366bb43249218f31a2011c65396dd68eb8989eb2a6e590d6163d7a45233dad4af0ab7552f56c8a9dcd965031a7f510c201c48a897145f2908a4e093f29e24d24d64dc925d18a1bd0ab49b27b2f24cd0a6bcd2ba066410e08498a824f139ede48e325baa04bffa3ad1983355c26a7af73423924b2410a306d6074ae457518fa925d34a805119d14ad01c5d5b588d0b (by decide +kernel)) (s 57 (k1 6 9 22 0x2e92a8b089b92c952c4445522152738bf261b484d5eadb1588525e29eba5567921610562b7aba03772dc6ca90dca604169ed6bb583f1c844566d28de3d7136ab71ee2e868c4d2ea0131087a95be4834988c6c1d22168430239735ba54ed4675a4820e086b8a0eb7a914cab22d0ce000cc89490043b25498ca429a2f32ac19a3555e7a7e156d28a0804a68280442402bd49046d3aa8282cc0dea91472d89fd74a42c98bc8566540d128a21b5a14ed0a10a0e4e9982d63fd1510dda01fa55c1e18c96af5909630efeaf2da49046ddfe56fa49d5b42c7a8be0895d30069122964e962ec7afc243aae7545247e5c58ad0a1b318339c49e2be88603153a7a1a10fa22453a85515e8801624c4149cfd60311820c19ce0288b419c7c93b3d15d46006b0b25e316a11649f5865eb5674ad414f2107481cc9434be8476dd4a92e400915fa480101dd875af0320731b4cca01445822f0c50200cfc8ab95e26ee6472010eab8bc21e9a6456e342e168037a2713482083021b2c600de88237ab88764b3c9ea6b848603a4e301bd13887405a0702b25061c5246691174f2097920b22946101b900a6e5a33 (by decide +kernel)) (s 153 (k1 6 9 27 0x934c0945189bc906c4a056a4e9418988e028139c1a4b0e964dcf21b4193a0523189c050809e3241eb90acdb3e420e02a694cda6209e299537202e52198f46010aefc223d4825aa4b1cba5c24144219914f4bc2085a5756c5f95a64b7ab09e9cf202b557af467230b7844566e9027e101e2378a61595ce682561453d482a7260cc14adbc0f4c914ae791e1e6d352d299d4696ac2d29884a412db275380a0190421deb73af12b238d2480a00b42023152516693d26a7ac89b1128e43a02c8e2f27a54312d38a43922bf5592eb621adba7df4534629c99e86e79b34a35acca2724524053efdaf23a5070b934b59a94e00217a95a6d6d109b834721b38b2023dced50ea2029a21b00bc969b91eb2a688949f8fd246e135c50c95abd56ade3d74c4a0dad49401881b4071623149130b15b5b84ba835e5483308f0900d53e4d4e346e040c81129a1765a13 (by decide +kernel)) (k1 6 9 25 0x3691109cf7248abc94194bf6bb163d8a9a507257e0240f5e272f6218d7222152100fa9b254163d5939391295620da1f90010b4febcc9b28ee45ab2014495035f923a9c894e25a08c36e5500a223f0e9d56485d339ced7428239eebaaca88276657ee4d0e78f48344958545971d06276596d74b5e9d8a3cdb14a2497d48e950a29c98a3304614c1fab6cbc2a52ea721b1996bf164568ccd68003d78145a23c6b53874d240b4c59ad324e05387e0d2092495f6948ab8b622edb014f2200165c835afc56009099dae29eb14c9e7340433242969385e754508990d4e3b15b884aec4f25891a4cc7ab2d19cd663479048646e7a8727de134880c62f6b54886475b0e78d048886414c530a918ab9e343be48a5a4a1288995b9119a2dd26f28a28b36df1046e0cf690b04b128225922559b440d8b4d968d22984a2cb69882921cb8ba63121481465220dc432d2e250b1b588e2a8a424d5c585313909395903a28327a40b47804ccb0749663249f5a9fa4a312866351d288accc692275204bb2d12a739960b2471596926541533668ce06d979650f28b09c92b34f730a6894d28a6631377a242d09813 (by decide +kernel)))))))) (s 90 (s 76 (k1 6 9 22 0x5524ce46aee18d46197b9a94166823c139661d9d2ab29be93935251c70853c0d2d3d51e98d52941af41441d0d10585a97f35cf7a948b30b23980198d5a90edc689c949f1292ca0edc83576826a900082730b39a2464ee16d0ae2cfb3878336a7a29a425834c3f6919e26b567237efda9e109af023409eb44a708253ea08c6961354804872c79ca5d9e0f92269e9a907c345f137b539412a4c9208413d2a68aca0b0b58d580f8b549159472455e16e47b6d41b9c2e826bb381f3c61280f9c54923079d90e232288740c533e4b9328282599ee38160511bcd36a981de8969f69f301a5305b44d435dc9093094f1440382e2ef6bd20fe18fa3e42a01bce9e28a91603c48f420b72c478b416cb75a9271b65d4d3963eb3e5d124f9b483cdb67befc3e4af87cf182d0e0f2c50bbf8853c5e22b4021e81e11563eb6ad2b (by decide +kernel)) (k1 6 9 24 0x7646a487ba1f90b870c849b7815c12d510794c39b34f5bed6e6f28847a08295472e13247c11b41e128f1eb4aff3c567b7248d4d8f45b669420e2c8b34d33838b3cc1d026df1c1b1c9ea32f4dcd2c071116158974ba4e5c3415717a4d26ce05439b463422c96b6d82c8940922540968c76c1716d5a97f9ca3075393eeac2aa25909213ef3791694de8566f2a7a0b258e93a15107a116e5d338a092ac7d93219212ca982001b7a194db74a05939048f5b8de21ae0346b370889100f5ad63b8a9d0dde1cd9a3e616e376d1040b208c3972976533a4d122fde5f16a284ba48f94529fa80e34acd4673ad2ac2fbd59a36c2cce7d29f725d8f16b2b8095897248fbc0a728ce01b179a5a4db23f719bf7bb2068eb6d90cfbe2b16bada444da899c01e37c20fdb32b21982a6992aa64a6950f02438da8a9f980b5d282371cae94529f70a9175198a5a9ac78d4a2045344bd7700a000e9995c234827294b72d8b4e7912cda9f340abd1c2628668cd1a734d5f16a592f655b88c3c7314644e9106974c8cf1765ca9b79a2ae0e5d796de5487e2c59bc083357d635b8dfac3dea4b59bc3ab24b1a883390d48d2461f311a557cf46c98a7a02e3202c0239e0db3ebb9eb408efde1f3b855a33d244a70ea581ca6795926280069439fe4466d00b76a37e2d1e0f5e234a38ae8d8d5d30c625833 (by decide +kernel))) (s 82 (s 116 (k1 6 9 23 0x11fa7094e06366b31b34f4409cda6bc591c0292156335efe2c36a53126591184abd09059a37a88b6094fe734ab4466413ca2854e2cd5282cf10cda2af12f4c056f172301b1327c3b1794c1a872814442cca6a2d32c06aa8a2010c9638c288a07c42445b948a11ec0e815f7c31d235b176ac549d2f2504864860c575a86acd3e9ea4eee3c4b206bc62e0f98e493b82461c4c435cd78edf3420caa31a6a9a80f5ab3dc8248b873c69b2b2219b5c329ac5b8e22ade84b1da04b1c9df08f40a4b22994f0c11ae5918002a6ebe1469ce90488a417f78d091f39490f4921a32753085ac08a6b6ad2a180939aa580f3d768042686848c424f5e161350bf0863d7141639405ecb279097fe1d05328f4629e487a9a51e26cfe7de4486704a6bb426e87187adbaf08f23d04008824f32f423d35c2803679410d317c50c2adcb (by decide +kernel)) (s 76 (k1 6 8 25 0x4ccac957089ecd1890cda2765f3c0d6d690cd7390721a62d1bd354d756170c66ab729baa44766c7d56f123478474c56cd1938e44d5d96ee95c873d316cb6c845d3489d5fb0d7a9e9aa0be2f538580e56cb8b21488bcebc00ce223e250299c02860d1d386830fda465d38f4af218446e05056b9745a5c5a969962fab223cb385b91267804c5043e6d34de221d04a580d2b (by decide +kernel)) (k1 6 9 24 0x16748fbbd25011b967c53d22472966925370833d1170b6f8338a9d254402ad3b312a0b8646543246be84924d76d90d4d6f49474f33a1793563a2889cf7184b2d274af2d894e579214d19a34534707de066cc9295c26866e50f90c125d331cfb24afa467298abbc8f0d3e598411bcd70c2add3148134d074453494c062b34804ba9c9970b4b9918849d41bd80c5a3722ae53a5c76b2c1f68e4f41ad2655b8125e4df945432cd2f5446258c3433c5bcdc8473b0c51178a342914cc6ef1cbf3659eb8b29a4ccdab6fe0837c0c99126b2a297cafb42985bdd582388b23cf54422450e9c337302a86373a4f2a0b2583955aa0ff26aec2bc86e5ca483b10012533873606c59b34a0ad26a6d56313541689acf8da62b282e18347ce1f6516fd65396cbd5654c3e725a8f835e52045ae7913d70c518ad866d410d38a6204a70ccb0db0424d187b8727cab0e69df0a437aecc170e43970c6a46719dac66f08625301c2d10a9db458498c83c92120d11014c9e834f5e1774e923f58a1f8f4f4320d2f2405110ef72e996a3514050ce094b19ba286c5764e2d5293441a94450f028c59d2f372ec22fb28cd63d069795b66805a0abef08978c5c872d01b324b30e938ec62dcdb30865d44797915d978d2ec8908865f594e599ca46112196403627ae2895dd3 (by decide +kernel)))) (s 80 (s 118 (k1 6 8 21 0x46689d6f96522b41a509d21ad414d81e12246b8578d279be2874bc422163964418e8510e02ae6911237ba651e610d6595adac88e361a11e9d2a0c5aa03ac20276dc165202386198802b50a98000c2d200675c1afc48d23fc4508884e6b69a0c9a1e56598f4957447806cb74211e7aa224d0cfc00e842bd06bc4041194a7a0f203841b4e146bc381e0974951c576b6a3c5a227ac0934a0726329341bf06785d2ad38a2da42dab69a2cda0609f04b44a03b63df140a1d51011290a77d109019b4da1e273c1a99712065100dab650cbd2130640e814d9258e1668825014e9420fee211ed22f18050b1e80c15a642c127348c16b0cb4301ae86e008e5ad3 (by decide +kernel)) (k1 6 9 23 0x199023e4111432983b4190cd1e169bd7650a180bf4a059c105337abae65696acc609ba5aa121f929ca76411394088927c809cece56030668415a04064520bc3934d0621eecd9b2c9a2d394130d380332ba6c96e4316b68340391093447c0391138801982628eb2bc3d6d588d32da1d5d012401d69be68a499680f6bc1f0c6959ad12691172d721a619cd504976593c0d40d6bb502dee7831e8df29b4680485fd1f1414dca61a5ad046e940e83a9f200b16acbc5049ab29060ac179ddd68c60cd86db1c9c0968f008c450170640f1b5c055581529e92825a60045590ca06c0f98a992d183840241ac5742f10bda913f1cd6a3458e4f07c661832eca13ea4b5914cc30838034c360481a00fae0c3c3d1c86a6b8229bc244d34d2231f2b84d201a121e6eb9424d0357bbc701ab9cd065fa32e522c9daec927212f64c496a194a2c4264483b1b64818d2d37af0b6520f91088e9049641dc8c125c41ee84995d9a0148cc76bd228e280d4de24c2c54898565a0503a51637d3d93c900f208fc42d29ab024502517d0f31943c90f4a8174752dd16db32b29b844b8490ca117d1529800c9718cfc90f407cc89ab85cae888246a45b0722f24673583311b0790d435b424360cd1a761121907a1b886488874220aaed9485a1b9624b4cab (by decide +kernel))) (s 84 (s 110 (k1 6 9 19 0x95c8c9e8142270126d2306b8806375c9f256111d104b3363e48b46db4043385b211d4a21100e2df260386c403400d43b883154f242e1488c71615b562bd48600ca958659111d107f47deea72ec0a3d068116011e997c3243b1c601cb4db448bc8aca8806a73cb4f0cb2a4f92b70d2f371a164ad44504006268f9395e432548a45d777dabd5fa5bb85e0b2c86beb023ae7200c591f3c886b325b8132ac9c685f0467490e0f106732943745b328bcc08eb578220864611ba09ad439003edb21aa24134d5f160ce320def9b4bce211590845b644405f90508dd0cc1ac3c928c0a337aa19750d9a06a1944c2bc8c6435d365891e6bb0298a9cfc86b451257eb200f222a23e7c920c44026d5d09026a739a7968d0b62ebfb64b272450390c920a2890e3c02679135ee434cca48337cc86620b2fac09c2b3004341867fa7c9cb02cad14e2069a8088c8039605c5ad3 (by decide +kernel)) (k1 6 9 19 0x1a6b9efc22a20245b8b3636daae848a4302f10c5fd42c2f006ef50c3a1f29844acf48b3a55c0262db9b504db3d4653e5828567491e193009a1c02596c5fa43967cb38b05f2a1c8088b891f324808b567e44218ca45e401716b4e55fbf1f749cd2e07c76483a1b325ad7b1705a3e58fdafa22693c0891641fdc45a6530c0694dd497212577a35afddb9546034db4f9ba80d098b51a0c6b8a61ad5043dee01fe3d1f3ba22c6a16b51155188c819a646bc70d0896e500f0b01a85c2f4216491887803406946e4692f02916d820cb22c68d68710a4819ee6e858f53cb233c692088a330f16991cf0fc6084da0a103401f16e4c96f12846e049434a10136dfa24f0c8b72609e2365970c15b0c66fc38807b9f205a941669ed4ecf2366e4850ce20af2913a483680489728600d004f986000219da14718b4618d5ca8500e2c1982dca062101113938ad339e1e1e9c8234e31017100d8663 (by decide +kernel))) (s 88 (k1 6 9 23 0x2d295290468e7d22cd9dc8b5d178ab89161167192e5e0576472c2d41ad0a32116860874e7a1230080cfc959e4d800341b8933980d5e695d4435cf044a1a23322c559b0c1530e6ad2bcc904ea85f9b5042bde8e442d0504a7a65024d2530bd5b641e0103843c3d4056ed483aad70bf2aca37fa7a214c32d2ae9d2ecd0241f256ce102126c2ee6ad81ab795b6e55e8c06d92e84038f5b40b8ec7b05f50356f144a32fc969d6648b321f4c7aadae0a8a985fa4b698d21466a1a233567a9ee15fa7a0ac40f4e583322603539e564738112b80d83d1b85097205a72ca8f40cee18d921a2a377024d3902e3ee01031699ad49aec82c296b780cc2d29c8c385ccdd70a7054222535a021e5308373156b690b7a5a764c014d1502895c16ad37a160a8508453978a149a824ad3ad00c7a023618d369f028d5a331186d1ee61cabb3a6684fac1e0710bb8413895c6818c35a5a6162b692445a42073b28be36ac59b4f48a646bf282cfe08dc9965c27059e992b5c24fa066734ca58140c6bf6a2a7904f5812335a628f73e0ad466e4b454fb2034f88cef94525d9921a4522bc6845ada31a570a835c25f74c18f5840992539daa6969acd5ae07d9b29ada02d8212eb2426d083e4d2339482d1a180e0108d64562c3289a65e4437885f505d921e4d5a33449f2440a24ac1988d72812b058115088dc9a5a77364838b595603 (by decide +kernel)) (k1 6 8 24 0x12a416a9835022b8308a61f348cea42f2b4c1cc826cb3c41d0b0b31da4691486193f72a1adc2821ee997a305ba02974406929d7cd0130d95aa4b461e8c8119a2f4dc898b69a84734630180d1ae184d7950396a34e080150704a72b85a14668b81e81104774f8916a538986c73e889e5a38884306806c5a2d4ae5431d46932494d3af300361acd1a7086eb4946afaaa4d1074e864bb66910a4d0d3e2226350cd1c28ed221d2060e86acc689389ac59ab72882c9044e2c072bac9e49080095f8153080986b4d59b0d96ffc9ae0bc8a19fc0734888e8835f3a9f834d3fe4c7835b6bd4675a68e19cd08e4464c41dd90df343b129890e968198bd9854be55168c5f11100cd9d77 (by decide +kernel)))))))) (s 117 (s 86 (s 73 (k1 6 8 19 0xea2455f7800eb3344e51484848502a286b0024d4f1315ac5174cd344247c4a00746365b69a272303c5a12d0d59f906d42e4450e5146452073167eb4420ce4b564aa8a00d5f096983b4d94501287a8b094d0698c829004ad221062e51108a3087e0723a7db9c2e1d09664349d2372e255d0c00da983354c52ca522454cc464795442dac2b480ee9a504729327911f894584202b46e191f2896068a3d6805191c887ea64a2b0dce2ca9ba4280253aca72b29c0a6b4ba00319b3 (by decide +kernel)) (s 77 (k1 6 8 23 0x565028a1e55cb1c485fd78864fd314fbd288cd54a10ef2a14b0ba84b8b8c9939ad7217a8c2f26062a8fc2a097be2d7285efc30544276432096a78b066691212f84016b068dd1810dae23cb304875d5e4e3ee9954079f545ac4a8cb83aaa2085a241cb6a61ccd2acf531b490832b0a860a8971d65cba52e55eea72166a40e7b51930a49e0b28283a470bf5529e38e3241a8a4a29e39735e2d4e212c1f8e92823205c8618aa04b90f69280b9c33dd7ea15a29bd699595084e51bc8dd4a375771f8cc6f1623 (by decide +kernel)) (s 82 (l0 0 (by decide +kernel)) (s 57 (k1 6 9 23 0x2b6a11890be443402403406523069a840f982b4410b05c2a1838b25a9cd62d6150e3f2b3335442443ada638f7037bd3291943c90bb498a3cf983321b22768f726d7c3155800803d68acd106251660195f6528a30d0eb28009353a1ad491abd47e61630ef5a2b335ac34da61b68d01e14fd875eb6a8e356ea0f9431089926652a8620f8a32bf1d6588947c9238da1ad11c27c9650fb2044acad06834792446e8471a3c462550e922321a6514567d38d26b8aa790918ea01b952990d1a9a170b7680f56f44653460a0698ac169d95f9028b26d1f362029b0b3797519232a80c7e3072c49e68f2894637aa6d616ea8592544d0e6d11920624d30bc75b558b406090931190f76a131cd8013863a94465d94534da1aadc24426b56912c6792b3a9385c1bc48a206e17508d1a1c93e2ca9c51a6737c5000a99cd03e8e238bb3457c1a0021b1342ecb84a0ac6ef442c12401a94e3797ca1f1765eb9922b3a6a68972e74d69b48ef4ca270ea681455a1a12a9f3726db5a874c4f571fde69b5d578867c0c980a3250e2a1f20151e2a6b85a0056414648541c463afcecf25ce7211f8f56dbe121a6d08ef4ca9a32184211a14c53a1e307e01e43050bacb9624cf924841c63d1c050f1c819044e4933a8add2e77204c50566db680159e119522bf1d7e346755a2eb94a90242f8806d930ca51d5a33408e5e54d14aaadb6f50ce129ada2a42689e9142c027542da2152810ea9aa4594404e2d89a93 (by decide +kernel)) (k1 6 8 18 0x32d561b0f334c272d49c424d7029b51535aa0a17155f919d641bd905492691bd106d92217b404d099271588159547fae2455730b4e1ed31c4420f369447b688c1b3822b340db68a6855e69cb24f5051cbdd1a8ea61cb951a9c5ecf0712b885e0d28c14a403f0755158d3da14c4826b4afc63fa8582397194a0f338c18807e3f52cc973957e01bc5c67e9c88654c4635ce4c9879c950c9e40783395bd4043675fda2c240c3c8c689d3875840c2a78afcfa627b4436a1f3 (by decide +kernel)))))) (s 96 (s 134 (k1 6 9 23 0x44a045a742250653434814bd731a3ec8890b2888a14b80ae417b59b08329179a3a2973634d22e8421f0dabce3d449558b2130c82baaace172b980898f15982d03d525851b09a3a92b01f02b2b508cf1354aa4017d90673805b7cb649680bee869d1e443340aca08179111350a5e333484f1d55cf17e940d657a366abbd90308ae6e551f655c2265b222b2113526033644d47287dd097b8d1141293faca24f8a2aaf0703d4df001d38904446b6879ebf302e401e4108959d5e64dc0ca80661077b2752081958d42669b42cf241f4b6d9b01a35bb4043515048670b628ecda0d78e857331ae41987803504c2219b7781c5a9aaa92855e49713c113c542679aa9668b2484ade216d0d470f8148ce000d9569fcaa50da283d566414b440d9b93051cffde79b2ba36203231d520fbe6cd03d8e508228b5c91162a1361bb435151ca2e44b56c515cdc86859b220a176b8064d2eda3f28ec50b59149497aa40df6cd590d78d14182d5105b32b52749364d303043acb08451472aae910d1028366edee41f24448431b002cb6e2d1643a4a6a0ff5a379b246caa689a4d09119f5495190c55c81537b0b215d5fb883fd82e4bc755b13 (by decide +kernel)) (s 94 (k1 6 8 17 0x2691fe11519c00f6c408543ca0b248d3d80500c2d03bdeda115e0bbccd183a62a1dc8b09c3aadf219eaca2f2dba81c70742662ede1a3069d0450ef80f33543839f2ba919ad1cb5262a2c1a46077b660b1c219d28b3192415a305d3b09204d1e20fdaec107cdd50422526ceca01cf4606a7aa41ce8ced2f4ba1db6cae20ba24d424b84857822c85e555f5058066b2d5e68246e0c69b8da6873039fd95f88b190b25d765ee15aae16a19a20b5a6a3428141cf28480f244110126f2315c9ae19c381913 (by decide +kernel)) (s 114 (k1 6 8 23 0x2b9781577669e356906aadac66553f834dd8c5fcb28d64790521204adc3055ea1a1f1d9a0c5d4062e64b0031506fdc320d1f885e14b3a5570b73847e12a97824f013738008b4f05a084db3c41e688108c7c14ab9be71b1e47caa92e10352d59a52c607036068ce8dc1a6ab008b19a74a52ec9158d463c455272d49a0d4a22d4e54168ba306b60ad95d8889b570792146e3eb5207387289018803885b8d21ea91eb5941c7cb71680656d1d09b114d495961149f88191305cef2128c68d0e80149baaed42e64642218b18330e433 (by decide +kernel)) (s 122 (k1 6 8 25 0x66d03a91c892070a5227280e50b227c97e125c90949c4ebbe14bc22c1429d485c4940088b85391431229c949e2a9178be724015a62a52e4903fb02002ce0b8668c1315653460a1d6bd209210680e0e64a149b95cd3a190b1c8c4c3982992d1148765842430f9a05db04e49387285514885fc1e653b20ee4649b4c838c43e7d62960a529627f49b5199922b71bd41c621732aa858830671950c4abe0fe541648a5822633578a4e422f36a10b2ca6969b651194d1045656c18914720e73b67984cbdcba972572806ba32af6c1c94982bf182129592f1c88bb07ce1983 (by decide +kernel)) (k1 6 9 24 0x3b3742c8ac1d935aae181c1db15453557851b335a643da44f422a9782feaafb662813aa59a1b86c42f948a2920a18458d36d6e1f3b1b6d1a68b219289487414c51f860e864fa82eaf5e372169d232d4d15fa18bcfa0e66422c69488884b9a268ca30a46aa5f461d845c52c43233e2792584963b2af8cc32bb0d730ecda22cd99f3c1ce484955e2c5e588657088d34690a84d044d09a6e8ae61c71b65d8db746d219d71b915924596902674da8a82064330426c53ec1f30e116d354baae6e50d31e58b4d72af591158da9e4943089a9301c0dcaf207b9e59ec464d229986cabdb8a4c0e83547825136d71a752e61b2b4d40241196bb7b440c9025b69242576aa206a38ec7be00a48d9b2a9755b640703c5218356a28e1d86cfc70cf6d9293b7fa6cf8fe10ba1a82580257639bf56da88d9a8c9bb57a95800d461cab5ecd164020ed4618371965171f8b8ec0f8330820cf9b2a70f98248ab8155391524a5658280f3aac5994e5b13 (by decide +kernel)))))) (s 116 (k1 6 9 25 0x356484eb5413982bba35828b483b728677e7803c398017eb8af148b0501a62d14d1118eab65bb54535c03867c0238182957aa9ac7079dd8042260c1e2930f94fd096a81113aa064cda25a760f24abb470197514a311b2d76ea57e925adaf20105030c91c2db822b0a0135879f20230b045c19145b549e160c54f106b33015009b580fd307a9c19e41454aad2b19a53557184db280c9a00206b0b5268419aec9a2250c142fd65850334c3716f1669f293402b9c567b60fca152ab81e56b9f0c259f4b9162e7403248a9ed0130f61958edabcd9da9b04f5444c306091f861ec3e84b726f945b95c00bd8e10e9a1141ac4924435ccd306e11000f38e2485220f38fd423ba8a040bd83ca1e20544ca61ec3622d006c7659f458e3922e6a486a878ec4044e18e5c517027e70118660f7e191d14844a1953f1b6db18535c7eaca151e27287a91a38665101106d92210e9429046638821610367d68b64847d22d71dd715b5e2eb68863a96b28d9f5af1539444ea5aaa60641184d123608218ed13ea8d44ff3b0f86335d967f1bd7c2af826a48899796d92da5f0d9e7aae86e4db23547baa22ae227934048a1a1900cbc16286907cd573ccc50773a4118aacf34555630401d0691594aee1599aac5439e8c10cf54872f26b034d82aaf336322cf275f2b6900d7b269a148305b7be4d18e14ce45b29d0a9b8526080aa6c85009b7e526bc842b99ed9224db30054ec1edc6152c413702be9b8482d3c3069830db82c61209784591381ab3 (by decide +kernel)) (s 136 (s 92 (k1 6 7 18 0x2a732b7d5f0c81ed111ed5485219b262ac8e5f4e20aaf527640864f4b9072880656a4222a6b5ab350d3403f066d5ebc9a0d2d7438bb523c4a68d48aa8b824e5f40cec77b60800d084a037d3eedbe0ae23c14491a09cf815402854d6b7e3edde39590b9d515737a8fba307b50faa22e41714008a14faa20e65b493447cd6bf155b13d4850c9b9f45456e1348989d73 (by decide +kernel)) (s 90 (k1 6 9 20 0x63539c2001711d1d8e419c212003c45a271e5404dba386ec54db1b8347472c399a666c96d124f9c538dd80b641afdc73b0c7962eb45c242390668b08eb38255c01864c8e8c348b816169d9b2d5f61095ce1cd7a98e5b2020a2823a390f6b93af39bd7c165c2292aae93e288a9c4d224107d577248489307c945269c9d7186136146a685c2a6d069d561e20721edaaa2cb69f26beb5ac475dd02ca92762002e7cabfd27c0a1531a3a28fb39cc21e20ca2e2e7299945de66b8e748a426c34396431a045c73cd1519985fcf8b8505c85655569aa16492418d37c9532b0f3a3a324f98d7d773d4029519d34496a743b3ca72d1418b4a9b91c8b6b955efadb2b484e669f72e0728a68492555b66af765b108e59588dd78b284077d20d706669f36a4d4549112137606d5e65396f347be53ed728a0d210484423d1f580ef69253894d26f14824cd4e8a38203e77c018b88a463b25bb7181461195c4740e625833 (by decide +kernel)) (k1 6 8 22 0x48904edc0bc28848b544412391cb2b25a84270a011d8d48c8d510a8a4c21a3084a124bc39761a8c72f14ec9272520d02b3dae5f5e0a9b8d6ee25d248988f2bae7500ec3add0d1400e2e18234491bb91ce3928d0b06a0111670067419a47b91707b511cf8534ca1a70039b2d46e64803c7275351e68f00b9f2abd52e2f328e45cad190a9b9fa878c3bac92e4aa1c917d00e388015b915645cb506ba9ca3815bb39aed7688b09c834a4ae70cf6e531c890924241ee24cb34a5eaad3170a695379a541e5100bae2e7c651507844d7225a3361b579192534448592e28e382e05e44b555f2d2e692bf55eb214c64178d096e4d7244b97241573335fb2854cca1489ad70311ab3 (by decide +kernel)))) (s 141 (k1 6 9 27 0xd9b847dab485d80ce450a7046ff534724e51612af2d073627bb55985d584fa601dd0657037094674c1a1df0e656412c1aa5c5d8d060d980dcabcf0f201d0c218120bd41b3c68c9392506faa8a8cdd00b025c8b9cc1c32243ac26b042b7d194c28aa2ea0bd865550d309a24d605fa2e9870c212e3374e5ce40858e4a30e6f9a155947264811d00387256ec351e3526891061802987498460f3ca0985c325b2b7c8dfe8c08e12a5c930049228370035324c028c0129970c056acc89d663880482a206be14a342ca2220970548b386170360e4424824b89058230e60bf0c70a1579b03bc97d72897022c121dce84785356528adca3602dba4aa32118012d68c127c552972444c2b1c89fc71e790150f3ab7925a8a6022ba022930dc982a5c22bea8573 (by decide +kernel)) (k1 6 9 24 0x1a7c9460a1848951847a2f287d0d67c056a03a44035c589704d34008a225aa44d0a4900851869d5787839d09125f23c1a2cca545f555a207630c872af163f0002c122b46f44c9abc5c1e010a9033a11c59b34433f54420fbc53ad3607306d04012832aadf20381a2fd610d1f283b04327030e645d9ecf86d0440c93abca209ece6f20fb2165b2587b4d8948e171194248482c11c2408ec42605b92734619e09c12df6e8125900c06bf7b9f24b500a9b537da8c5e408ab5e07cd284b487470972f14fb2c064dcd105e72c6c4c36a9f5c8a86071594a24c4ec34dc2da68d073685bad452a902b76540c4dc9c365ae4c1de72adbdf3c452291039c312b5ccb2460252a7128bdba06ee4d809944a2728851d1a431481de895c5a32cf2343279416443b6b803659e4816f0c41c74246632812fd09046cbc0b99135660cc4c642bd805c4a23e685a0eef401fa48770aa4f02bb94497a082cb68de7ce4ad09c79b5c13804a24a4105953ae22c9005a7282f0a5b1365e3c90d4246b47dffcf2453d974232cfde958118bf10edf0a5910c80f979c08840c1c85389a89ce1e4458d096e4dc6c3 (by decide +kernel))))))) (s 77 (s 125 (s 94 (k1 6 9 23 0x18d7a49288e3d051768d76013579dc067c9aaec3700150932dbe597d91c815c0cac56d24d6ccbc284ba93850720104b443055a62fc7a54792d3d1091c9e26eef404f20619093e4bd3f4890c968399332a6392a2d131d2237a84c8c1f943e594bcba7a8490d811086a2af6b05f054b98a7d6d10e0c57c9e2d74bc443b9c1068778618d861012c7b1811fd6d3134d1009578c3094faf00361c26fbed090c039dca8ddf49937e83980fc899d7305a01496aa42acc5a804a647b909994b55cacf8de8e4035e878a1843e414dc7e5f365addd780c81c242869e5540375f014b4390189253a5202157cb19402988d020110f12365b032af1482d70c168e5d9c973a702c30b93033806e5b9039cd62b40097620a7820740481d6a6bba6a9c00c152ae1002bfcf020441454ef68e66b89cedccabc8c709cf081c24a828a9a8426236140f81387462e45001a6b35c5fd28dd334c58b7f8fcc5ed9713197b82995305bc781556301588d06b7713fcacae6993f01b8b0e965c42a6bcd2053b1395439aa0190c4982431994e02c729be457eb3db48a17604c5ab3d6bb6a1354430278be463288348f7f81bd7e42767ad824ff38c4db8c914141300b055ad15da8790563099a4e2553910feb0e78adc30b417e88a09796065ac34c97862e9c203f019ad073867c930041cb012020b3949505017061a394db70a55e4245143aa121874f2d0bc7e6330e78326eb1c87804a26bf1973 (by decide +kernel)) (k1 6 9 24 0xb4c80a7ac0549af1c2d36c425e483702f1e6050c59d68751e28e9a1c5e1e4b98332a313d71625aa57244ec25a27eae430ed2fc0218f057372a5a14ca1908ae452a8b9095e94cc501de0a4b9d17228437a9f955c9211944e854199f9c5bb525344bbc08eb98adf24043f06bb6d9c4c0273a5025a1069b56e5ea95020855cc81c855e12e1e126ee171bb897545798bcbd4104e6492022540c18338da1dd6a0b15b8f45b7f964b4458c90463a9f935eb7c6f4238db05d4dca4ed4d753c0737221957dca019a0e7abd3cdaf12043d256c3cad73633c8700f9cb6210150ec7e31194f30e25edf29521502548e4243a7e590d0289412ce685556665571e20e8c07701cd64ab50c0257341ae001de540491e721a00aadf1737a216d21246c2d12f594a4268597296c752d1708396a0f6bd10ea12fb45c4a5a11953accd26d20d411f901ef34029b7903a42d455073cac99aadd6251d29257460c9a3c0a5aea4908a69e9e9032074033cfb148784c7a657a4db034aee8ea46c42b5c8d5e938286d32b9139dac28790156b0ae55180a1cc0c76d705619c001ccd426d55393d2dd30c2da84c0f77cd38d5e211b80721c0e205173e02391b0c1ce000e411812181d2618d46a22b9a6d2205ad404e221089a8030a26525b82c0a39047490a43307b5a5643821799b015541c6a2d4d0a828935a2ae9b5c5be0ef3591170462a4dc887fb340cb1ad1d70b05243259c8316e5dd3 (by decide +kernel))) (s 87 (k1 6 8 24 0x248285e4d0aaf04625496ac58897049b5eba32084acd26b537ce512923c7aa9cf18442eb48a451aa867cd42af732b57a4d48d1d569088060c1d4b86d35079e114074214879e38616f9a0d45242cc66bc16bf82e2135159dd3954be296fb84700a4650b8c47440296b4a400995f0c2ea929354be99a6e651a98a49a1706a2b3bca51cfd41411c92d6ca39968ceca84acc95a993344894820b49ad04c6256084a28d90ac6a6c3 (by decide +kernel)) (s 86 (k1 6 8 21 0x56d9af1a982012d7d23a126a0b249284251c5e48084175ba82c00043c72fce64c18ca02c7096136f15af4dc986d510f0004b232b27242964b6624ac05010eab00c512049699e526d90c90849a83ce4f576cc72044390961594049c59019ea6298072c499538549ac1f84b8809082a24dea102ae47980de7e10ed25955095b31260b9dd01960a2cbe85285146f256755a4302b46710e8a010a98978cb9ba4eaa9925c94f963f82bc6fc624a4291a75e0283dd028cbca319501235b579689b050027159a0d70010b84ab7908472ca9b2ed12f9a5a1d48b661eeb140a3d10baab4c900671116011085cb3cf5ab32ad1280a3192110bd50a08c5346627028b4567b5aed6a124e010043a46a7e41178012b43d58b95a61140da0372da9873 (by decide +kernel)) (s 94 (k1 6 8 21 0x1966b03d5015ab9b6502bf03924969dd3ce8563d8a60b64163916251a8e5830c998d6a091560216c5740a390cd5a214becf00ad0213caf23cca94c84d624da5a61ce93024651d385d7062260b005729b62d7295af75fc421e0b28654c56c9dc9b9818521b1da383970c890a92141167055a50d76bd5be452e9e8a36297c2a6eb54b6153b964324520b4a58ea8c2d3004590daa008078c414450b56829147e0f018e403c8490051536a618a65a4c101eb4213ca15e85841ab47900126e4c123444a8d630c0ff9096ea05bd20a055ca4ab992c6e36cf0d2896bc50018b1e42caee8108150c480aee981ea85298f2aa0e01004820c3f1973 (by decide +kernel)) (k1 6 9 24 0x174928c98ad48abb15308f48241af423e489b0300093c2d16290b4804a2401cd55173c04a00ab89792193041397695e4d48f17901a108d428c4085687a0a7061b5108ab2c831a88584c189704e4c38095c8774241751e483f1492a075190e9eaf3d41ccc0d34a35741cbf36ca125e0ea0934d5021409893cb0f1480aacc6c91e9f875604bc1a65b2db73057802efe43f9690894b140e8f360a9b97eacae330334c06db6624c46b4ed2e7c60f30e273ac20479b4dc4aea816e0916305b636a6b416daa126e41b56a13dcb24d2d3c17039b92f301de44fd462c392032ee9d254853d441768de3182d89475d4558977a1533230d43de9349489addc9315fa5ac20749412df96a343114a094c2ea8398338db5dac840012f4ad4115e2069c4d4946b9093de94a210940c3260930fc004028955b5e81442fa8afb9afcaae425039b0f2b (by decide +kernel)))))) (s 116 (l0 0 (by decide +kernel)) (s 73 (s 129 (s 96 (k1 6 8 23 0x39294d491d40c3a62babcc05bd097cf1443a6d494b08807abc159a97724270f2e38407484240235230b201cbc716bd5290919ab1c6a3228018c199331515be745eeac78346965ce965d4c002d1852ed40f8f8ba9075d7996df0142b149d27c28f5a02431d9099bed0e31393b5ba42610b5c987a1130c969418e8296f5da538e47ee15c94e38d889b988222b0296282e5b261b6055644b4c12bd1b901ab306391a7a717405024352f20c9601400194dd3c838521578cef2480e65543a6270d4f57c23001d18c9982a24cd82b345280071c988f10a0088108f40a406967040aa335240ce8151964048203b115aa294565a0025362c72cc121947341d3aa49f80014c681d8459b3 (by decide +kernel)) (k1 6 9 23 0x75d00dc8896e84bd461c5419b06aca8f4036c80297b181c999b057c07268067791a464881e138a0188bde87b1f9390b6c95f1b20ce0aabbc8964330e34018e004f159a0e041051e0abccc9753930ba50183f2d0d5e2a5c48c2c00c0e06f7a549538587aea71db0372616c5ab3c4bb811e54894c76ed6928464100b3d537068b5ebb504acf322bd4a2314bd01a32de1902b8a091080c1a156e421982c80a2d0404edc8cd8022b352c5b81582c102ace9ab3cd88a45024674555947669ee2b6d9f009284a65348ea1a8ab84e04ae61c6801b91594b46a8a2f503b5c719bad040d8b367435e901062e48426618000c94e6568b317019c95650030819283d655ae4a88f751462123431e5a131233ccb15915e607262a93965834b6a70a92bde9834aa8c23306838c70793896719b2ef894c5406aa8cf22a2e66cf13a4a59f2460a8644a31a745563d0ee3bd1199301e377c80ef2b1dd449331194046545cf12748462b2a015a12a538235988514b2c182630c808845ced203c1b5304e9f40b321ca6b8f0e94a5822b8186c959e2501864365522b5e7454040c3655473c2714425e6a9e4c2f998a1a3bfc21d197c549aa8a39e45cd26f960c2c32030f4a65c19903a42cc3d496c344490d8f4410303054c36bd55e366292fe499c36193316cdd4a8d865ca88932f1cc3804fd44486af99ce55ec4d9300c3f23666529e4430531866418a07497901a42e15668cdc9933 (by decide +kernel))) (s 87 (k1 6 8 20 0x1d6458c169b4a5722c5d3d5bad2ac8d36be78340b60690d1718b060e7574e460366596bd86d0b24804f910045cf04f06b950c6cd61542c2e35316d97e381dd7563b974d095992891f86dc32d4be59349f985c4674fb4e859e1381ceaf6e7ad91d35dbf965b68e248a34b99161a6c40b46863425664cc946b562bc57e9e0504762ebab30710100dc0dc0a1a4c64ccea5689141de7874c5ca8d72ac19074c4144ac07f963f490981821a3bb48e8868eebabe7497a0d661121e5a4cc03dc491657860465cc99d86ce7241d080a550c137de1100c4b (by decide +kernel)) (s 96 (k1 6 7 17 0x2922c6a000c0a4a85201d13246354bc1e8c1d106a06217892afdc12f64063569ec0e846c409b304560a278256544814e0d89d2a4764811e84af6bb53185c0854120e60fa4ec21751c91e8e1cb624e1430031ad63142144dd29808cb982a34077785780dae2af81ab3 (by decide +kernel)) (k1 6 9 28 0x251aea22985503301517315b4b401af520321e21211ef01de825229af22c0583b06a158e44e3c5ef153caa6e152504b548540d53a0a80238a31951c826e94b0c053a40bdbc465128a0e8809e89d1a9d090d61441cb04eb48c6882a2e0c322d384a00dc899e2207400c962ab6a80e912be42d726d634d515b166cd538076b93838e82a441b0a8a0aa8425cb21d65c980a3289ef14125e0e458c0a9dc77f83c21653cba3a4e29c0ac450e8c028f203163936b55c015ceb80b3a954e5b1660f220a8873336f81416908c553560cdc830730c9355b019c50a955e811a602f2a68c1b00da22455350946aebf1c2537b8772108f0b08705451bb857aa2a10ff3c139a178c312cf21400a8b59735665b42b0050c01f397c75026722981e829c9ee62828743c306cfc81506159fe44371546f3b0c9549e0535395b6451b379ba5f93678312f6f99b54107441b4a41d300a7c0891a4043a72e8554909775e3e836d3aa5fe010e90858f42049b96fb58b5a30acd332557bd4274407924610b563932a6db528aa4e1462317953b11052aad7304b6d5da48c289039002c20d4dc396034b68b307495ee8e610d95464cc1502847e5b9504198b9302321bc78f2414d6e3548d2c2972433662583089edc2a48cd97564f14143518847371839f961b7144abb39f1400434d81584b6d8531c805a6aaac86accb9933 (by decide +kernel))))) (s 86 (l0 0 (by decide +kernel)) (s 69 (s 129 (s 95 (k1 6 9 24 0xf4c900aa4f1786c6dabc6a310c7c0a856cd198d4464f2332494c4bfa44f000548006e000bcd12942a7e60f036556a4f92ad1cf31c3a10ca83174e0036796712b4212f3166790d386385d7e0481603a42c02304b75ba7ce7900c0a5b8c19a28c01a27e010e12997002b73662510024acaec6c1a775e280d13d492ba99b1065b54ae8009fc922db400fcaada2e84f30a49434d0b6aff2a2b33525c1985435fd6bf5b1180dd59fa9b3aae8864c5b83432063531750bb42f56ed4066903132e79341b80b2e11c7aaa5d4d42831185896432ce0b3daaa8184d8c6dd504670c0633a62bcea2708373825118f4217693696087a7641daa39d4dc324ad480186266cba613400a80e0c4c41e7ef3024009334620846a494e113bb3ca09149ce1eb7f82443f94f1a9042e7b5340209748355178e74027a16f440ab1501a2376b439eab7d661e989884ad86abdc1bc806bef3a9c0c404e22c12bf65278f4c104e7fa41c06b883a253958a024051d0271d567628e02018a02e043eda0c3a2b19bfd35105650185188e094ef3c04010312bcd1c00dabccc9a39d0b2ac4bba251b18b (by decide +kernel)) (s 92 (k1 6 8 21 0x4640a79948a249940d59578500351a450e6c9232382159559770271bd037da25beb022b2957850b62a0335a460053736ac70901ab116af522decc0a81b449e0e689e493a8b2d3cb29ad1993f2c396242ac86605643b042d3f301cd029079b6cec81c172608c4d61c008ec9a5b84174c3373ac652a8e914062076221481cb46a9191455fd3851b0d5e54467b5f482e9440e13d414634f3a3801ab18b51ba45435c085ddab (by decide +kernel)) (s 96 (k1 6 8 19 0x953e2c07094ea01a0254095f0b5be1461cd7434962d594a6cf32cc62ab0c00f831394d9cc90b00d14b39a84e08c90e40423c49d104201390856315831c126e1790d0969062fe554d0c5d5e0351ae4109e4fcb0c5030676459b398421a29674aae950a58dcc1a30a686a1cb240d44ae89c0404d6ca53bca57c04213bcbd2255865a3c4bd1920426a314a84aef494b474c0205295d0a68940346d962a883c8744aef50362ed2420b4167a9b4f5039a026293cad0052a122ebe089cd9ac87797ac140ac846081484adcb05bc9f9aec9a59413c3b1208a4acc6e130e4108c474f520c32d55e873405bcf36580f9387c23220c519ba0281d524b780c47a5a93 (by decide +kernel)) (k1 6 9 21 0x86a042f14856b44f2600308b85434d7851daae65e404819834b057af04b06e64bc87106506ba8e0615295ca8c8058ea14a570241147a49e651ea13a2712b997501385ed46601682b6a2935e4d78ae0bbc5332091fa1055c955ef5a179b4dc0169526244314c05e10c1044e590929dc70f9a35d4bd85cdb19988f2a2097009aa34a6c5ee52bd90108173121140decb88642acc357eb22aff65ae8ab9ba7d22962401d7f9749587d4af1df48844e288a4a948928492574a9672339b4247011ecb5d5ba4812398480bd9c041534617301e9be5b0a3452a979e94e3b34f60732f12bafc943240c19fac0d2fa04e8ea4e00d4aee5d8d28cf0fe819aa58191dbf6d1a191c808833252e336b9cbeb09c2393c51aa64797e0048ad265278f4e54b6c397501382300405a0ad49c517935f6d92809440a1e6cd7d70f12aef5345de09024a12a1ea83b332df2a09558a4ce9e2893c9655fa028456b24f53940512555a27a8245262375b545bc481aa1d048a9c12b1800c322724e506914323a033b0137aa3957b29549acc8a0ab2198d108112e7758dceb5c95e2c124b0595d1712a47a6d84bf9241254841e97e92ef20a886d5b13 (by decide +kernel))))) (s 65 (k1 6 8 22 0x6e812ef461c339e5b47b4af1610d88c004c99683aba1114ac13e9244556ac618024c02aeacf5aac010cc313a488b502be45290860dcc7ab1600d9a8d360309241cfda36792ea2a78c4d2916cec5e06da65e48a1186dfa81a1185624d01dd361bd7a642b02549cc71311af42e714d590d8e2f188c2b292236bd08121dc13a336310814e8a0a0c60901c0e8acee9d73 (by decide +kernel)) (s 153 (k1 6 9 21 0x9661d3f2c75597aa3d5837c05439aa048a84b59962d9951d3aacc6a5162d2ba101368c3d5104105260316d980c357ea00e6b84a02695575006198d48533349817043a52ba933a5122935bd24df6e35d9874e2e4831800c402b076156a0878a1cb0f46ad898a87762ea4072a12f4b33eae9c1d10e522b731d346f151484b4929f8035e0d3ae7034e89443d2ab34905269017a871087400a4a26c5bf096ab038c441b23420fa9503a15600e4913854e26db179d58100066aaf5a404744e392f0c24db06149b50566cc52c1f954a4c43a45015cd964adf92339aa138d420779d12ac8c42a64c0808d0bab710358840d0c600a6a00ce6d6546e10959dd334fd4702835ce8abd4825d1d491c47280d7906cf4301cb71a851978fc764d62ab0c1b00f20d450c5de776c708734aa6cba1c80f44734b11bd1d12803a1809a61f8a30530c0466b543200fc306cdeb8b12ee923748c000e36d7a23cd0566364805c7bd68000cee80a508b713592cde5b0c1d186c4ef201292b1c1aecc3292de1d189a14e224716f574c1a2847095d64552b0521cd7bd716a5b93 (by decide +kernel)) (k1 6 9 23 0x7562e618ae90952ce10b21b394ee60eacc7dcd7f91a357318a3cbaaa101a4d60627043617304c939151d591081543a3d3174230c4aa27a8aab249168a8bbd918b0ace52acb21258f2e6f440d99534c89eb4696267574209942b7d34c334a56f5ea64d4f534a58ae9ef5aac4e2ce881b37272b71304d8abb1d1504bd7389c92690670e6d252ba18e23675cf178979f4c789ef52a01e959a2c7d07a2e1b3626a4c0262ba82f627a9e3d5862c1b39ae86cde94a4e14e8d5a7af3e97215f495d0dbaabcd4bc6e700a3054fab1b12b2e984d19fb57b2e275050c02d2ace18526b950f454d72144720c256a140da24439a3a7d17019b1374b81250c7bd0314b177262ab7a9acb80372159b34a15ba46a29188dbc46e3d189afead4e864c5a5a5212b2e9c2a1104a6acd2e0a89404c4d4621095a615260045ec5909e7b4f4e4c09a137a420b30282c1afc32935952e8c0a9c6950596ce3fe8abd55863ba4894f16903725ead7d481a774c1851b34a94dd760f5c5b420abb8de0a0299460d557b70e854026b626634eac8b893658c7a13f2c73108307a2a6a34976dfaad5c52f128f40f0d0347125c973d1d4d641c9897b94a926dfab447a5beab482c72a5b64d6287ad25d2a80998d13cf415a4d1749278bc5c029cd6a4c125c3a1524d421a69413442b0c90ae9af2b698c4bf2ec42e2d2618a92e4cc892fc08627a978c5f5ea5e92caa45725db0e568d3360900eb9873 (by decide +kernel))))) (s 87 (k1 6 8 22 0x4cd62f57b6bc9585485594db17a13d3abdb45c6e082a561a88c2170c6ca05d47d3d34a4e63f263c409023abdb96fd7a4560d0bc946ab31a6d5d8006ab4978d1abf289600f2335da25d4420651cf618e1753c1a5242c12346462f398aaa1e1d0d4f0066046b9f2b05456774c0a56bb0a6d8eb1a3da8bca8240db8349f84046b927ec563575ea9800679ee2df542c1206d3a09a034a6acd8b (by decide +kernel)) (s 131 (k1 6 7 16 0x228524f0ac47c1512e9ef4a1e0428626ac70c50b175138ac3a367c4ff2e04781ccb12b0e032bac9b362b064cfba242d48381c9563c5a9192d615bbeff218503c8023e2627a173 (by decide +kernel)) (k1 6 9 24 0x84e968025f2c59255bf7687954f5bf5e047e5a5959976539870e25ee5a449b3823d2ec4a91a514c4eabe25226d2cd0f0013ea440daa73cf9c56d2b34db81e83411c46c50437052e01184b1d95a9311cb05d2e535f8c94915d9f72d629469589726267cfb2a34089c806c0095e43e153e22e7391094f2567a822879216c388c983361b147a5a0e590abed01d496cf6025b8016ac124ab872a8199563451093ee29cdbc4ecd2b2c7c619903007a62b8722680f458a164cad459264fbad654e6695082e5b3e94453156baad898a6cb9f7003ce23a157c53ee642e5566ccb6b9e855562eb69e8586cfaf2c51afbf88d56b14e87cc3962abe9cb5054d5990c52a0abfd7104d96fa5943aaa0e622d404685a1e1806580155971d780821e4006a886928de49ce0042074510053c79f06bfa2a61348011570a1a0b3cb6b566ec4a62c52a7ace072cd885a49962e26871bbe97f1cf11dab10e996dc0b5a766212567dc92741ccc5ce928419f96026a91b004883ed470e8f295c69f95462d28f99af52102bd92c7e296570d53fdf1c523a30004383135a6272df6b1720c6c0129f187ea28c1441323c01e56233c8b71097e5e410b24c73c29df9c068c8e8a3407d10425a65ea224bbead154f2cadcbda56654cc6e74ea474c06c1014b56aa7e0a46c00aae59d34ad58ba5ba50046935ce402801812333c1d4f3a5aa762b054a07423c2567ccc879fa05b127819d197168175aea48f6904fa4acc316240310c8c381b0e8c460281486232e755dd3 (by decide +kernel)))))))))))))),
   (s 116 (s 129 (s 130 (s 82 (k2 6 9 21 0x58d7104b3f90fee04aa355e15ddbadb0621816799d1a55f8756236e735183a0d30bc485346eb15bcb06380f36b5ca800c5c7834ca2e30d3f0b7d05bc5e7837cb97065beca6167e089e600c68137ab42d30e0e0e6d8ee552f9e00fea7a600472cc42031666b4c5f7063d357081fb921c8832e6c096839a2cd0031a673c9a574307699dd851053ab79915bcbbe44d51339950c6ef3062fbcaf10443589447a913584c074165df43f4ed0c313576bb528aa6335458cad58136bb4f19962b900c310598ed83e6934e4c3dac86a9eae1f7d8f409af21c542f27262b616b2b60ac9ac86fd3d0c8ac3059d2ef45d8703b4ad22b434f27f98205081d12be9817ca60f42a63c250bd40f0c68621a0168381be7d9a42d700b3c74ce4f286a2f3aa169a9ebb80b1718c5c5135e8c0b83a2e3576d5ee5feaa252b2af5800bcde4b3a073405c7f56a526779a800845ca02c96615e3a7da6f2c7e54c1fe4030bef5d8a8dcabcecfabb1edaef2566275f0257915079a302bdaec82e8096c980c208142a101292600084a209aa32a2eb15183d41350563c91daf2d8c177af72247f5f208a7570801609662cd72c5fcac6b0c093930cd6697841cac2b355fa09210f247b5ad3 (by decide +kernel)) (s 94 (k2 6 8 18 0x7916ec7ed2c2f0039181e7b923c9f482ea8a30b5d82d0a68133e2875585e7d0516d01fb376ec914c92f941060d095b8d73d8fee5d60d0d5e260994aad7479719065e1840a390995a302dc19be5698085d00c0bc6c6130f7234c93d1201900e03271a01982da3a572cf4b11a2c8a191ce252229021628320be90a7814e16ad35112b4618425c518c7fae0cb9824c44600c01c3e368046049805d0b72210c16a724884fc220b17bee48659801890a381d6d721d306121111829d89d56920da40cea51e921e4e5a566b549d8a18f44e12d0e81523c0e46aeb6b0f2b1e431aa62974b4a2d5894309a279e112e93f1cbabb5ea6a2d301953 (by decide +kernel)) (s 74 (k2 6 8 19 0x72d52800b5f874bac08148ab84d20c4a3ef81cd32bf187f4c36dd2941d89b254be9c6a97124a265286e2e6df25652840c5e0d154392ac54808288e461a0122cf828d5a10485e1785d5a5ae1dad47a2ace4b5fa131113a0ebc3eacb9d2e914dd26a1567e7d03052dc0a7a25746d353e90656c26b0254a052ba2514d7a77580815778e83c9f8c32e54da04303062654ed6e8da9e057a1c411ad49a5e730860cea2551c0c4b2da34620a49149cbe4b505b0b2495343f384232ebc6014499440ca8141da45f13dd9e414abcc37c9c9d5dae150a26b4e2803 (by decide +kernel)) (s 90 (k2 6 8 21 0xedba11c59a3cf85a0472dc91d6b16c653c0f47280c4e6b85ac5e89ac42d3d76221076653966419b8d11668de694920b0691cc8a8c5e54851b29526b875dd81a3a8b4655a50c0655d02b03441a66d3b75b4824ab6f81329e2da0800bd21518c83b844a2ec46e2d244d7aa945a1a54d6e01d89ed40cc9eaeaf252b65a2e64d29c10ac84a00645a73b6001782c4966a240daf4a40ed6265643648120d866a9783310200d4491b6ed31e1560cae9c607fe4cbef00ee0876d7ae7490b4a36103fdb75a1592202820ce454d4b (by decide +kernel)) (k2 6 9 25 0x4dba2ac418c8e329e168826fc2752462a67c9d981ab5024bc01c354468d0e955a464de8830234990929f82051b45ff8404988c8e8145e550096b53c122557adf3deb57442aaca6e6d2f09b350b208e9a4c4e06e3598294f444a00de86a92d006cd629a11e4a754b1cb2266d1ae94b451a035adabe4b9ef5f863b58b28c9e8c352b5a010d076cf018f5c2b41ee546bb0084063e092195a8d01d13d2621cd51410720094e40aebb7a52a2bb9580044a1855b50f82d221ad189cd6fb5ab8103238f56a8147e1000b4163de83706912af707600cb328202a820bc102ee45969bd3757a324a2d18809d8599f843429aa729f843326ea2485a56a740ad5a2444ae50c07356a85055c3a6d690b1476bb7cf0011068040a659eada517c32ce1500808f5e26969b1381fd62348fa0c8069165ef2cda5bcaa2049968b99e48bc14537dba545d284146db6db513d255beba0134062c6a82de694518986d2ac7434a5416119357d5509b3d714e1626b720db238894e3f925f54811482589af4a500f36a53910e3c1205532be988d82ea4ca5784a402058de5062654dd253af82cf24bc890026ab3b9e57c4bc8903e9b57a74b0959049a1772ad626fba357930dd24ad554744d06c3 (by decide +kernel)))))) (s 110 (s 136 (k2 6 9 20 0x2e401824926eb0a30fb42a89694006d5da80ce616d198a562121fcd366958a9b2aa85ac1295ce6e4f2ea1e1bc71b5dbff40b3ec8f2cb78aa1a2814c80aba7ae0a1c0b3c2dd528c4499d528f5d5316a8cd865ea8b18191983c36187e2124daa5190c123dcc8a565bc485a70354971398a47d0478881409a43289caa4d18ba91f186646acf2c44416317922e191f0855191466cb0db588c8b477f0c729cf004965821c0d895a0c525c320941eab391b1f3ccaa190532d50c94321e4cb94221f16980d012428520412223102ba98f2028fc6edeec0267318016961986c41e336cd72185257c096e8baf06585c4aecb96611d4a86318b049f08656b4ee70dcefe319b594b4a147856e38aed68d1438aa20d0a33092645e650b305368746c921a7e087aa614191c6f0f374503470cc82fbce094c0eb6dbc771143c502c31a36c76d2796321ed78b161e2c21ea95990b8434a7302278cd88335ea330eb2819b921d87a0034600f3069618013f14b608ec0882ce678120ae875ddc2b5aa02973a78e02b15b7c14e025f8dcada356d6c2d4f9e2970a710a1e35a623 (by decide +kernel)) (s 127 (k2 6 7 18 0x3aa08db842a101e7e31162d20c2193af2001d42f3250d16c70b2805fe3327270010a1ef6ae24b910e8f419a15c0c8296c34ab050022c8368655f128c989b1b05003c8eb2a1945427d3e4d81d35192bb49206cb8a8c451306a1e723 (by decide +kernel)) (k2 6 9 25 0x4d964e306a9e20e0a7dd55496ac8dc8bb64e6109242304b10c513524818b408f32242b16791ef23aad1baa209118524f6a68f600cf902890904db44aea49856a60050d8ba481259077271a7540f82391aab505382870dc13830c151c9bb31dae49422589a8a1124c43c3e266c00a5420892ba858a7a5083fa6d5a059f72925cb5cdc626955e4e495d719ac4baecce40045aa9ab190c182f27ba114534830b0cb003f032f9321c8044df21128a683c8a7e252c5bfc877fd8262aa171882cc48ca86158ad50ab58925e50ea43991de17c56349f2daec25732748579313d8c40c664d50c845e647a0a413f8e45271b8d4ae64a52482c003a07c81922a86442608287bb71e25d456602880e8862be433c5904c79aa429b4949e3324ba72a6805015d71c6f56699e50fd2e9823f146099e572ff00eeb74e126aab74d0ea91e3c470c7f50d355956765776b694edacc9b8f42acd3789dd62a2ca0f4dc9190e07534f9544a667d20963b36086b312ae962a9c4c862996755df882db075d132bd10e47b5fa9568177b0977c97930ea41e3d54311e566a0916103290e961af02bc5c6434880c30dc0aea36457a3789dcfe7b34030c81429d148239da984836127e8c40a21c04b047360b12b1e75b6b9a3a8ce040a4d19220c7390d0a73575c881d4d89a795e14e167b79d66c2217094b96128d995e483c9a849a7265172df59d82a98c281b4dbc88e4166f4c443c739a2e31d1831211c86c1a50c47e3 (by decide +kernel)))) (s 94 (k2 6 9 27 0x2f6f10ab14e360b08942c006a3ca0318128015088d44c985e6950010133042a6440af13acfc8d9a3b4c91532f1060f99c8a7f3010ec25a213512950ed0aed760b5a90413955a4955fed71914a8a4869c5d2c9ef75d9ecbf18d453b51b259442294505803221b395a953940c727535003e6443648d4729610884ad52a3b00114cbc01dcc0011018a2478a571dc22affb7e000a563111d9064f7daf06816e0984ae8795a2c060e097250b71dd476e48f18af91cf30cb758a4a006b4f1f26208d64965005a74953a5b79824a8f39f1059dc02f9241b8817c8622278d9483396938017b45853988e146059590cd915ae582d7b0ab500bd4969a1937c4233369e18b095709c8e3c82443a40150d4a12040a51e43acb96812b81043ab1a05ac4a783a4eebc7cc8f188155642657872ec655824c98dd31783a8e933800b29ab4c0709f2051cef47e0a509f401a525019927a8a7680009f70a14e02c594aa4b50732792023e56a3f9ba0d99970a6ad5220155036333249b0cae844060031150b58b25bdcd5e8d06a513840c903560d5459804a04f24a40314e654195431108034cd57dd93cc2f1203321cb4986d582d455a4880192b0d48146558262f2a2093c4876809188c2bf2956e272df250c81b95211a94ff23c88a18254f2b0228b3c90ea15042f246e4cf2a046855a2751256343812a216679d291b24cb7c98716044951d95410dd70609d13cc23ac0775f33 (by decide +kernel)) (s 126 (k2 6 7 19 0x11458551463e29e586a2ab692d37535823b2808ca7b74f40a12c1a91e748b814ba31f58f4325d38902c3c850588731046ca023f1801a6a3612c79ac236492ebaa469157093e55ec22ad04ea0bd88d883ea1963dd7a1f1d9e00695d0ed1231867a983ca4835049d15e449aba0a91289ab0015b0d76d965271d2693233991db6833c8d883c686b411f33 (by decide +kernel)) (s 134 (k2 6 8 16 0x19649558960f24d3906a5a6e4bb4959bb7379a301b4062871b032005b865b01a944367a489c129a80329536a1b186cae088e5aaa088d403030e16c7cce56c053b8d4e5cdfa88251106998cd4ab839404a27f1885cba157c19b18e1b747560da93d094309c6b99e7003a0d0a62e635041d33cfa01d68121524319070a32b2262d5a206460c8545a70355a9a03aeed560a4af727c32fbc02052d28f1ee695763618cd729a5418b9b316d76507cc298643680540d92458c86975b524cd27c5a770d864045661580a60e302e2b (by decide +kernel)) (s 114 (k2 6 8 18 0xa7a5c018042d0080ad0d6b8d040d11993028df2b7dfc31b7e82222936ea404e18dbd8980726ee05c5789108884195804500256a276a2181740f203aa59835e26689d9dc22053c8c86911e002634d97cee4a0001030cb1562164f2487cf213bd577eab4011e9230da255529fa48d1357e870d48a2e10650a197b9162f1a829e8a8c9c999a25923f1aedd049d06049996348c8bc32dad92cc3a5e3931334c0625f2ab42f0f9e31791de80506a3238c0b044abb01eec2a2adcaaefe52a9448cca89d583b5fc990019016746a825a6c3 (by decide +kernel)) (k2 6 9 20 0x7c9d3e93ca182d7b8ac72a195ee4e9b7e001c4a0c7ead1ae428a0c10a0e525443bd31740a35573f2539aa490743c66c84817926e576921b00b5cb13cb4412098ed58301d434f1a0c7aed55a8b048df20c7e42f5c49221cd79589e33779be3027a6261dae480373e67596a151b9f43e2081be77a75425400ca60f40ae4370468932822cd34a15698c0111e6af0cf20870334992082a2f61834c150d064f73b46469ae653dc802a66b489c34197d142b06b40d8723061b68bc654f101550c2ac894f24815ca52a0001a7295639282101a8c5cf805d159900c490c854dcf6b02d1603b08e94d0d4c264d0eb3c0880c51602b05a00c8f8ac5e333e8c4ca2706796513864e0ab6ba195ba6a6d13b12894ca43300cdac89834831610d00b98a2a1f8c168a740d3c6a32906691665f204e65b9a103306a432fce78a167dabc2589b0b46c4c09830da3432f274c8daf221c2830a9b9a129e5cb6403309b9e0879576224d302601f23400230689055e5943272b7dfe6f00f995a2d31572d509481346a5bec0dcc218dad8981775c56b4 (by decide +kernel)))))))) (s 127 (s 141 (s 84 (k2 6 7 18 0xab518e1873755ae39508c312f243cf9603d137e88cfaa38c2d665902d61b22b3134c9806b4c73341324b76d9ad7ad52e30e8ff165b7365808032b8d620ceccc9358d96ec88f99b93c5a24fe451eb49890009cefc72b9ad5a780c4021e6ed82a322c267c5e2f460d565b4131dbf450249c404f374f60049200d02455e0571b70bc62336a1e723 (by decide +kernel)) (s 94 (k2 6 8 20 0xdce51f9049199a270f402fbd93cce42305b80e2865a93639de9a1f954f648be6a7a9545bdf8d9cad1200b86817d684464133188135969b520422f880a468420aeb02cc0715a0ac9532861131c5c90c86cb487049c4e7a0ea421b2d260b840a9a508b4cdb10193889432fc6a32dbddeb5cb98a92325ca53466d329d8c51960caf470b772158319149446605234af532be0482befe63908808b25491f90b3c59a013f3efbc89755108b7242d963aca0ab6602a48c9255e087c72e676311bedbee1df7041f6a52a87c0e78bef9cc2faf1408fb659dcd0af0b4745243bd720801cccb6c8d18d5a2931f8ca4c2a3f02b36324d927e9e840231179100f299788d9143a46e5403a5246d972649d30e490448c6ad0b (by decide +kernel)) (k2 6 9 27 0x32bd099c0452d9f87d7c5d35c5775aaa25349c98ed35ae4d2847f1577aa383291b4d53271f34a75b6aa38b6e418b8119711522bd9b543a11e241185695bcd70f584e9c0c22c6420017b6dc447890ea94c689688a0accb8bebccfd1e58f049ade874e0419393f194de601217d902e3f2a45adc19427da126b8418b894e095a0c71456edb92d95a98ecad400c65350b23e8b560e01db6e42358395773e6865b5441c138fe0588c2572aa180121ab71f5c945384e0b6e14082fcce8c24855d9681e06e3e6d102af215e343559eae674c2bee24842322d3274ca3d055773e681610aa35712d78648b38fc5d441a100b29180f17b3b55776cad6f4432b720588f94288f38ed4c7280f2a07f5c8de4e0ea9000a06813e90056ca75dc572c00d1488102e15811842f950a7874c12595c5653488e9a38f6ddd5b0c302457009865eb3 (by decide +kernel)))) (s 99 (k2 6 8 20 0x1e407012753b6aee54f4caa52cc2d66043e352161403b6dc24d003ced8cb818e0359ea95552c4121388004d559b649016072415831c2df3c90aa96000f3e2d47a9603374416f444b0252379a27d8639d1a94480200da609ad5337aa7ab86d520116f0a06074faa797b519aa44eaf5ce36464066b3485f16d491a30dbc417f921625c39300636699423c5ce225313098eb484026b90259172bc94a3504f22412f80e8e0a430f8a5448f4c369d248249045b65ab0dbe5034c8c1684bc5d6117978ba0128ea90d5c10f365a27eb196ad113409386d483704ae554012449a240ae241b86a9afeb (by decide +kernel)) (s 93 (k2 6 9 19 0x9259ca13ed388c356a487572c1324f36713d182ae03b6e52046a60ca90e4d73c1c888f372a0e81466752cb38328c1b0ab151355970240390f35136096843182e7722af8b870883d983b6b13049e8471ee64b8166479b9400cefc9194510352e2b1572e03cb084fabc671201241165378bc88350100ab28c30bc3a366501dcad60828647291830429cc47107f23271761460983255ef2106c90e4534d983c8f994d30540a9648f212f99a64d822b967f6793520682cf7746ec4f271a4d36656824b2fb338bcd19991477932156f2f26958123618dd608e46b459e45536625a598649b10980f539c323d1f87c0194558d923c88715ae5c84aa9e40402b0f912b007aa79716e410458f34cf2b81e4d1c84bf2c08b9414e0788c0232e909119e4f4f61d00dcb476396bd1a9b461cf11f90adbc0184023e825ea8b196b82ae0b854e82090864c4d76827211e568ae7a030ac0cc06a387212302cc201e8e2b7c89200701c21daacc4bf1a84038708963bd22454566834645eb3 (by decide +kernel)) (s 153 (k2 6 9 23 0x1137b9e033ec40f5ce908f404e1815e65e13a5cb9d36a6b1103788e9360eeef9a226d53cb061181201c578b904677216cc01b7cb03d16a5483d388219685a52e6807b40ad390a804752360874e24001a4d4d66690231cd097f5f3214006dda61e5f5952494bc5cab9313fd415adc9b8d4ca6301ba52bc798d6848f4dc72b1ee33b68189447f2100986e328b9c56a5bb7669c874f9126e185288cabe544ab6b92be793523255a9f7ed100ca021cd4923902a599509e8cd195ced6a306a317c467b0e96be6cb785e9a30ea4bca018f35184d6395f0b8e52e26b3a72fb524f976f658e9c425db857b530495565e29513b6c0bb686408ebc21248d865d664b9995e3ce16bb01382bd8860d9e4e4aad34c39be57811b2da3ce83825f26873c05094f18016a457a00a31159ace1225d582d3011292d77aec27e2661a894c1ae208abc005acf08d97370906b26b28f40ac47710e23cc1ce94ca84a3de4947ca83c1b1b93455f17b9da6d3b300724f76d80d360f0d38308d9c4824b420ac2d61b5ad01669603df815352e2b31a875ae3a53a99404a394a8848ae684cacf54ad73aa4d2575ba9053d129c12d28a271ee4e814e425c0b5be12811cd5ad7086d3909d5865e3e4f8f26a190ab18da23608c29ca636f8a3a86c1180fd8c079fd763 (by decide +kernel)) (s 133 (k2 6 6 12 0x2b42a40f705d843ea68a861c9c10845301b5dba61185cca9b4f6208ae4b64856d351c88c5e2492ff88d801eb3 (by decide +kernel)) (s 159 (k2 6 8 22 0x52bb652fada70492a8a92564d38215ce0fc06c4ab5c00d3804853641d6e405f7e2d80c330e042d1549125e84433fda026a7116a2b89bf5358970aa51444e1244958da48edd33a5091c40e2e4896913c191845622976a0901d12ad6155cd674b20abd1f321fbcb36f987d4e3ed169023078e0b3e5639b81c02601211c943f4e413f4af88c829aed4872d456035845e5366b2ac669872fc535ccec7735284456b0883bae68124137224a4e8435735150401ed1cdb6428b0ea6a4113aee3b8d9620b65a746c116066fd29588a01fed22010128900f395d83c6a66c923a4b39ab606478c470edd120f1c7162b4e96c1e51016b32ad76d89a2a8a0044c04422462b4590494ad4d3071a5bb1c9896a3 (by decide +kernel)) (k2 6 9 23 0x89d6fbc0236412af54978a44a7af3c12d2104bcb03fb8800c8c7e615380e26895cb18a4ea41caf854325853f69db306e25517171596d23db8e306d1304f425f094994440f5c7db6b611ee43a4260f1b65c3b67a2966376e932410eb174e6372d73928b8f3a2ae12aa604b2ae608d16c0fbe29c151d10455556191864401ae2000025b02a89d8246a7d6ca2186d456554aa4744c32c4b358061c9c15088ad9bf44afc990532616601d352e9b0ce6c57d00f47acf16f825a5cd3d84040a8648ae1320472586d267d3697b889eb836803d6e0f1f7bb68a5b51e62a4673645f1d98368469d6d268858e0b3521dc163720848b983d8dace9d2ed8b33d7f23ab1a5cd2af5794d0f006599a91956010197af2c764d488cbb630e0ab4b726258cdabc1c32b079018cd10040e753548e9588610083a2ae4b51d73 (by decide +kernel)))))))) (s 131 (s 99 (k2 6 8 21 0x49329a0018ee01824d09c9dedbe257978b1824f43d2559525580a1e41b6428bdc43a8257a31e60a2871af7400147e251d6093a3b38096000dc61c829be3d27a30058b2248a100f371f5da913c8e8d4c00012ad3ad28d13848de781c50dcb62560d1e56246cb52918875a91f5bb6e32c3e96819e9b5f8f007020ed9f8e4ddba3c80144ad2063f0e8c5817248714d41a22fa7815d7854e58e153c004b244d68946f449a8183397d864d201bb421d7c303ce6a88a52c800c7e6ccd52a9b9d813b1981df8610f20b31a42021700650d9528a38032698f0afdc42ead1fa4862e93d100a20c09c7a44ff105848ca1030034c8b (by decide +kernel)) (s 105 (k2 6 8 18 0x1cb4340ffa654d45659b64d00957dcd82ce4d30093702344da682a002ab7065b4d15cc01c2abe2d57084422a68ca2322f4351162b2fce4966374ab26fba231c2a9d0c7d7142b6a8e9e4ba59cc392304644bb6e985911d343f1826e9f4e3c06701321f3e217c20e8093119570bc594961f00aa8569934153e382526e52502955c5e1c6a71eb2fc2a16580bc370ebfad6af3542263f89a94308f9e0c70325f0142af96e9f08f8acca8401572529f1800b8ad4b (by decide +kernel)) (s 141 (k2 6 9 21 0x372259cf1840b728aadba8df0f4a70ca2634dea2659602709629723e276de10494a2480e102a8f73084f4e411a271994dc1c4744a4f319e3e1f5a0d9a6578e22bf0208a7a9124a503e8ea9707edc1d5f515232ac78c1e665c25c8ed8332400c619aaf11594d3a4802494514de0cde5935b4123b104518c3c4b89db655c2db100924391134465c4ec8a92f024c6202ac798e6cfa2424f878210f892c47cccb6c805a9514a592d8061db69340e8c661118a78804130b9e079c67b885e8c0689386222d21852c11cf3440f392d32c2416fa1010335a2195bee1e114b0549db5b1889bb81266192312b0819a2db182d20260adc0646083d86348f10e26c8441949598d6610c2eab7d8047631e7ab62290067088119e89a42c8b (by decide +kernel)) (s 93 (k2 6 8 20 0x47d4027fbed6f722b916b4838d1c9e2d17268ad4fbf8a4b31c29df4ab554e4419563b51294f211e72647d62f080806822ca68148925a309374053d934d25a31f5b53c956bb6d007f2ca227cb1721c983e4ad486a156158502c195c56e4218f34740a74f54e38ac391464c1513c570bb7dccdf3c464e63d0105139a092ac0005a0a824922709875b7373dc2a18e0fe9821001a0474c228c79d8faed48f5f3019dcb09d4047184cc6da1cd03cd8f22e526398256302076fa2cdc4b98e1001645d3646508901538caddba4444f2651f18919a38ad4b (by decide +kernel)) (s 69 (k2 6 8 23 0x1a95711013d86b89a7d72e10e2070409702c0dce4b92d80445ab3abc9f9fced32e030008e672a410290303255927e882960a24005558205c5b33c9a43b8536a8eb9105e164a0394030c1f1e2338c37c3a78b0681c980daad347a7326a4f70e490cc91b808f5f04f5465e3b5d24fac06a240556e232726c0a8b6a0c79a2f05ace751d10458ac0741e7cc60ac8c9df0480a6cb2ab410f199c5982af92642a6a750725385a726a09292376dc6d7a31f48229dbf244b17bd7d2d52d967a91816a59f324f8263072209e18e5423f2792176a524b51f596de52a108acc2052f2b (by decide +kernel)) (k2 6 9 22 0x43a4d44be0975d4fd3d536ba021356c0612d8bdd609f59d14faa12051db39056e0066108bcacb6f102d23c6445b812f06ed72e4d0006257546419c454ec12f2c3022c74548d5202ed267020a251903111e6458965976f83003149717503f7831c9c57bf604049a2c5558380bc0ec5da671e2266b4a25c0c22c4fce6168976fb8e67295ee188808aaaa61491b244bb063a6cb29eec021d7d3708793f2a84067aa68eb888087e793b6c067cd969811046101c7dfa1db5aa0fbf43b672250f347e8743222e53a04a897b70f4973a752fb11607043f06454b3b5cd9d054d4bb54067dafd7a245974b6872cb413b5d2371825542a6a59f3cad47e19839823e173e9a196b510f7410e16897069ff447842b1c45603648e425efd75391663f06374625a34ae0c4d09723992580458a4e489ae6006055f2b67ebdd30b727801a44945431094e10fa551500401211110c616cce1bee14205cce6304b76a8cc8f9c38146259897a840c5910b825a38799a97c3 (by decide +kernel))))))) (s 133 (s 105 (k2 6 8 22 0x44fdf5d8f9610bdd78e2193730097a588b8dc4157aa85215c4bea33993b6a281c943d4a7c322086445a8dc8aaeda0313813cce24fc993978af1cd7eb81e982b70c9d2888b353698e752249eaea4854e86b353b4ba02a29040a925fc42eb2ea4152863b64aa94b1ce0e2b44e8ecc0c048c6a12b64a0a1add4bc0929369aab07139b522f2e579ee5a6b08c0292675aaa70bbc2b15d490c985118ac660e64b69cb52e14c771d9097a1233aa86edba22ad26b11d624ea8ba8f41421b81643b5ea42ab69884b4ae09e99a553c8877a72e7c62a144e5236bc66a8c90f4c25860839625d9e2892c30f4b4828091c9ed6b3022a71b402920c49623 (by decide +kernel)) (s 141 (k2 6 9 25 0x1a94000406dbaea922945735fc34f522cca2ae5b3aa463920e517f52964b4aa2f9a2163ab697525c6446edbd5b81c5d69d19d44040f77a24b902db6753b6dc212240f02e6f54912b2e5101880982079856c34b9448bd090553d59f70050f730c1c9e84608f1ea4874bed03755e00800cd976f127ace950903d406632bd21202a60c11c3d03352c76bd20814453f6a682faab67976daa5f1c9c0b79a39a9441cac74981556c466f423f19168367b80266a6d9a122b89aeac38e4dc6a25c665f2ab19f0753b602125d5140d6a49004dd4ea45990ef8239a4caf3c09d4ac6cac4c4715c1039e22509bd8c58edd026231a2e0b67f74660ce432f9791680a8a48a914ab49329050b7823f0b9cd3b767b854a8531621685bb806642a88c852a30d2f62f14abbc50158c07f5a6509ecb0f5556c23fabc9c8ab17aa8a419991e88b721d38e966b4165d0115452419b3471626839ab6ab64b3464767d58c726558cd70a51554047495aa8f792ccb (by decide +kernel)) (s 93 (k2 6 8 20 0x64c9e7402766d327883fa8adf7d001124674e4824802addb781c88ae5cd5c25039ed133c8c473528c4c24df15d4704322d26cf0a70736f0db94321568391311c898048492f221e0720f38741de27acd54920d290b50070c00210372e1ae4880702109c56548b23d67295503d511855900cd80638acd4a8e884ca8134c2d41e29cb42b077a840e6c971b1e45b914b (by decide +kernel)) (s 147 (k2 6 9 24 0x96b881821aa7883b93804b8e128799a44bc2508c56f509959762930ddb0f083408612025ad2f0782341c6d622104e3c300cc8bf5c03c7e3b6f10480e1c9844d029a2d492118384618f0234512b1cbc062b3fcb8aef7b919b5e4d46210f16da68808834b07924235a5e20feb2a8605aa930c03881bc44610c1eada6d60e2b19af44c063910151971347bcd1520d32067b7871923376bb1c54c075b64c10f428419e8ebd9d46258ec04415a5eb53b44914d48014ca0331e1516d325ab10488cb3ddd51259acc66c9683b5c1d4f27223195c8c440d481a5cc163988648ace6b97e43cca714f49b7510bd9f779b4120045a304f034b8dc128af1fa460081eb321ba76adf094f2e76249855a3058ee0bdae3523ee8eb59b90569a67963ab8144a0e100a22dc87454d4b51b0dd0e78be6b968819e4d48bdcec0a84cf1fcfac49fb4ab05178741223226a56d642e900f30cab296c709f24a48c4acaad374199215692312b0a0f376db8d26180bdc3938ce0fd2c431b5078a2675396b7f4f541fc83ce95eb147854fc8c1aed34ac36cd7791e41158e215a724d60cf268710ee25863428a5f8cc6f8ea83f92b0566b0610f76f71a4a0c80cb1c9589645a53 (by decide +kernel)) (k2 6 8 20 0x5e5d9058344518bc987a008a6ae5442190e83cc4564eb76a31072209b261abc0961508daf0057491e3b6c125ca9514d7a0a2ad120c2307255b5e08094e4841d56749e88f92e4c0d07ace15c9acc12201107752c7317d675bdd6d08e04d46443f0c49643f5104079a00be925ed44955bc4e3b7ed8e4322a41c874901e3d04f426d6bb7688e0c0a273a855a11b9d3cb1ce40e41315ae43a8054d4bc04c45698213ef2a028c91e8938ac76fe0d66d669f1db3960aea7980399aab3ea6bf2ecfa7276c61aedbfca12d945e36b8ce0ccb3533c99c8b19f3 (by decide +kernel)))))) (s 137 (s 126 (k2 6 7 16 0x12831db215aa23c0e3b1db6a369a1c427a9a05b9dc49e1f21cea8eb7c93039431db8dc4b83229c8c76a2a1e438f1bb61a6ea17ad10d9af211c8e2be7d68b19a1bb75694087e0726898d483560f286e50784c101c5c98c3e889c6a0e50c198edb50661489adc0f2299163354b (by decide +kernel)) (s 130 (k2 6 9 20 0x3f6889a0a071f980128785788108b8da376b3a613b248c59ae8118069a2d223908e3b13e9a918344e5f35629d5c884561e34e2c2822c7e3348710952c5d1153b58405418a76a0d7909532670d171a3558285492553079038a976da1ef6014ea2f3a210d54ef0c61460ac64c9112403985b160364944263f039432e7036a52e40ad60a414e3871069d0382c53c369928920e849bcca3c10d52848daca8fc21c57e97e50548972af7a23051f80a18dab86354740a2d301210e07abb7f50d1f2493a350936bce50c38a0562919741618f1636f0e0d08623c429c755c20a7aea51cd312236a41eb346af68da1244926262f0c74d24ce5c8122e50c93a2dcce09e277038b42370d4b921a178bb7d1c4e9c0a7b186958cd362af3e7690bb2edae0e6df804b90a31e7f9113523381c1ded51464c89aac7a763917246d094528a581bcc5bb173b5aa40b70cd96baa20900939b424e1ab96475585ed1883943067cb4c314254d0828e0e6b8e0c42484fc0a1054d50288cea4e091470364b1e737a9868535de42f620668348327ab0938a31e6d4336bbb349ab6d85873e8182491c53 (by decide +kernel)) (k2 6 8 22 0x35d9f5f5de924ac6ab5b5cea214249077a617d3e6c60e8115c935397f14b904cbca8e67168ae13019b2b11e957901d0305bff3396206e111188998cca48d4f43ca1be20526ac79ea9d383e6b1d935f469923a155120f3cd0322b8a2105f4193454019adc99cc7615f5ddd6f69d52f47658bf00c8afe80b84ccd927df3554435e200615501192b8064a4981ca26806152808d48499ae8da50cc3e5cd3ef9c0620605c220b2c7296a42e28190e6d092863cd09e0 (by decide +kernel)))) (k2 6 9 23 0x17b49864ac6a69bd434c61d18d390565519644b346d0130a8763e84c52c55134732261001d81e60c751e36d52f94e8a068c38ae9b6e7108880079d506d92406466112a859aa2cea66032b981091592963ff3a8f4b96621150f302123163452f464036993b2d8399a70ec12072d9f4cdc1974c5a367e12cb61f3753a120d3f1a13c0246a6acc1e62434c1aad4acaafa3512c68a582c368b0f99aeca20aed5c18eaa211956431c2356a26657d82a42d5448087508c799a99715d09231c0710ac0f752e86496a624d0088ca4f02e1841990916d3bec194d6e07839c448ec3143122afd4785562f999bc9f048c57cec74d0910a188fc60c727cbc7fac4d1ebb4f0839373a846149034348d2a99b851a85c724a52686134a821c85374a6b4040292aa312cc68b7550016aab1cbf8604808844617363fab75b1a82893476d859301dae283a031d8a1b5296294541d5b51aad4c8ed972cceac24230d59941228f34b7460988580ec38a1afc1dc1c6a404339d544e22254dc08e86a0798308b (by decide +kernel))))))) (s 118 (s 131 (s 99 (k2 6 9 21 0xc9aabd5747447b0217d627d2230a932647a13a510d279693585f3cf821d2c5ab5140d5865be554834ac0214ed961d2511e42fbec5162b925264f9bd79623066905716695494c1cae9a11561cd66ee5455508ee812b0a00065a5e944026050d4fad821729d3d1560a2a81e74a1e8f444c460952fa4b5a4f12f4fc2ac85744a053a9a7b02acc619bafbd0101038a40a2569c8692252bb9a7c272126671ec9fa2902894b491ad35147936e89543d18e17a639716ae8ab4576392e88011825a75a91520fd46b8e639e2b8d71d5e6f451a9441cbc8f4b658ba715ed211cba2aff9316c9a188d96a660877f11d1e8877046606bfaf49c309a534e82562869f94a079b042e11b7efba1a7ae2620e78ae9eb28c60c118e5f984e4d26a425bc1dbf25280b63d52f7d0aa10eca248c1649c1795d87941c9c4df2e00b3b6cbc2e025e8a0a4cc6d090193a5021e568322c145487491e9487cb26a05245b018bcf88a8169285359ac52c2a066908a8bc8f888fa3c52550ab85d664d131c502aa4e8550a919826480c2e55382de54d4d219346b52e32cda0b4b2fad7c5239c8ce23b10a818a494f670aeb790f3aa293aa4894622335175824eb816aa863eebea5248a271117a5ea7098252a9d4a342d3b91c24e54710aef52c4911191cd075c0a4117434bd48e586743c0af49919447956120d740410d1b4993520d2970d07636e91c2a66e3ffd1a5d0a52a3e4b0d196a43a859ea4c57ab0982162b04611df28c1a5a0a6a18baa9db3c8e3706a5844d2467164bc54322cc703 (by decide +kernel)) (s 134 (k2 6 9 22 0xec8f14882954e54ac4507d45195118e1b3324c73f9a67aafd7518307881a9e7036dcfd6842080bbc022d2a9ca29a8a30da641aeabae3ab0183c8065ba669ec7aa1aa344815d20aa7ae18ac0feba241a1dfea5234659aef0d669877214a4d8860aaca440659558d2e5feb5d8c9601288d441850351a267800999c218bd3bc0ba944a44065a570e46a3546bd128c880c150f09b780cb13f5bc8034949e2f338f5d494b4e1e8cf9b28910329f7cac36f339545188226a8401c7a819f36a48db6d158e408c652a40f567b3ee4412d19270f821d47342c8b92673a8a32560de1b745d228c92b74ba639c82ac4699efc228bfd609a03853d3212822306b0a173a81d26a7e932aa7d4103bfd24233ab0b81acd18d222848ab51e0f4cb94cf22baa212d16cb3ab0bc9f34effac688999b2fd79e071286a39f4d2a7a2e2568f86234970f8ef94cc12225610d14613342d8b11a074a4b103648769ea70115ab149c94e1d188e6859ba2e87cd23a966a41e190d62acdf41f1a8eb629a87c12c1843da4c8aa8a6104c06ac64915de8e45613096e8c3e5ab5356217031c8120914cdc48174f3003c5ba2afa510b85027238a3adba7dd58cabb2ea6e9159655594880d6d36328a38a4c27946b1484546314b30999475d4837fb316c68c24ae59148445ee48e9ce65930a2d06769bb9d0c401b02e4135603a16b2959dc82217c93000ab81fe7af125d589618004346fd1d7917404318c26745cdd29f2dc3ae0452482262a28e61346948820002268f8743 (by decide +kernel)) (s 124 (k2 6 8 28 0x4a4094404d45a11748ad0d29dc6a2ad3e2f0667afe2abd8c7659e216fb039772bdc05020a58553cb6733555670bbc49698099d5f5d4d6660e1f5d5a33e65910cc313463409d9d502bb67399bc6670c66a52d20b48eb78a395bbc08ab8e6172964b530808c6248247071e25a1a84cfadf357aa8556389977c7329a905a26b42f54890040f208b2e5235dbd15de143e6931e3e609a8245a7a13079f588d19cd28b6ad47128f8b3787aa7cb66709894f44932ce842fd479f404dd2ac2a6e4720b06c598d0241ccac164c08c9855137ca0e65607919fe69c7a08218d71212a6eb611d259558a8ceac2c9175615210d1011e0ecb (by decide +kernel)) (s 94 (k2 6 8 21 0x6a46f327d00f63304680aafa81f91527314e9c58b85a2c70c939a449aacf584839d271c9c8a41acc80902088a802455b4d1034f4440382765e52502d52410e8696b14ea2b11a37ebc55269013280ae574825516f26c1433de8399ce47cc31bf45aa21cdafd2f3a2d2476b4289c9a1975792539352616534c6c8d489ccaa19260827b7dea9c7a01a93d5c94835d97c95a19fc9e6714042aec6b3642716894e40caae6485e8b37b2c7fd7fd5eec62d39105a00cb3b606ff6183a227a43a5393a4fb3ca43d0292406191c928b3fcaa024a0e0124633ab41f106a4d46b2d13d27994f21a724a52456891ebe483a266ae51545c09298bcada689156a345a9c04c1e2ac96b9cc1c860013e4b4b283bd696e451ba7bb26924122ad0b (by decide +kernel)) (s 89 (k2 6 8 16 0x160f317467d2a916b05e70f2324755052a64aa23c77850c42f43aa51bd8129a5c10d665d13fca9138638b86d229a820de1432f0b44b51c9c6d565191d7c475a67aa20c03add2e619e09c982c0190d70013ab7c37c916b74c14104b05418bbd50052c70048b21c69a824715bcf0b51aaa5232f421ca014eaa15601954660a6d52e95d8c904ac13c26c15832e2228c1d7290e5d22929e0d56b688ba1118806b6588c29d7c80a366745fd499295a29d349aee8ac9da53d2221d747a221d339932eb12c6b44916cd22aaa26cdd29015544515096610765d9f6af32e95b15874ce767e93a6d846fc5ecb18630b4ad143 (by decide +kernel)) (k2 6 9 23 0x566f0a02e965353ba3028c2e906e5a94e18d3367f110eaa925d366f6c5a62bb26f8a72465adca0916b4b3bcb31869a8c3134a46035b4d8210ee134a22a94c62ddaa696835a58cc68111609f40a3d65233c2f82d829a5a0d81d405a5a2163924dd7f7620e71c26a176414608c308380358bc7801c022d38e6b366f5bdcb493ba5726d6e1fa9c9070424bae1eacd07f290b865e074b03488c6063a1ba48464819eb45ac2e96e86a52dba22aa7afae2a9548ec3a7a19fa23883e19ac51155397b0ebd748941ad272794a3d5054025ce9440467e1f64845e7302316b349943b5b235d6dd2d01012db300a765dedf21708f5500815a95d9c94405f5d514edd12edce845e73a0c5e512d1391a82d96aaae94994637a8b54554a5f298456e929ac4e261ecca9ad06044bf445c99f4219423b1a279505d19e7cd46c508a27a8e0120e2f9789067168f46a7ca47f1473e836956d2755c6da2022219e5ccee046a317a2870c37b2c7a22d81fdc4341c5a00c96cd1d30ea21c47b349c982c66cb11a4fa6a451167762d46c5313332b51a2dd094ee027864b879461451d0061e0716960ad794c9ca5a6bb60fe42976110aeca6135f2d5112cb885b6510e6a4564342cc70401ab3743702964a90e051294824627271556de9ad7e549c4b542ab9bee900e805ea67e128f269344e707fa585109f285647c7afa3886a7237a56160ee6bd54aa1dd6a37ab42ac57534bc3b12d4a8d799b3f0614331b0de6088a42a5b1d001aa40a60c1d43470d8027c9a0c6832ac4b (by decide +kernel))))))) (s 126 (s 92 (k2 6 9 22 0x21b3b1413821156009b45a4c4b0202b5bb087d8f43cf7979aa0f019e2cc02066f2c4b04b83e520c4a8a570389ccad4639444878a7aa421195e1664c586a7b35bd50a833260f1e980882d52c405916d9e115deaa8a8983c6cbd101e412693454a3f5c2139f35b931168b019ae4f984a0a879b082e472931547dc8a412cd1802261105354542cf64d19c6b87058ae569432c1441cd1e6c0aa8e0534937af21692e012e3014b184d211518a18960ce67191060069d04554d65129d4d056bcf36f930c70f47e26184b601611133a0133204da61074610a2844ce02cd6124dca31be48bfe6040e62d32eeb05605422aa6a86952802e24aa0668505f266859aa9a16668558cb8d6951306685e549aa8a6d3749287795013d3726865543cf86a3706fab7f9d581462359c8c66d8e520d4d153670014d1890dce52acaad76914882f29a1a1182f12e87c4a452c0b147abd0b0c60cc4bb2db2a702f23a42604709a74a402e182917e0bf010b931957eaa7623a54f69dc3d9645d922a1da76cb51319233a0d6490aa0dcfa70f28269d182ac46b369b7565fc46770c8892be523844464c5c10dee92ac9237811d7b0418ca227a518f3a9a6308884551063f97c9341a7a3015c3d5a1a573346b8acf8da84438a879445556ac4ca3ab23005c2c5c8de2ba0533328c12a717be13825d10a2e29c73 (by decide +kernel)) (s 80 (k2 6 9 19 0x54cb30886f323945e54aef382920b2aabc4a1e1b7c9e8697844df875bc51caf96e6c74108682315a67b50d73afa29189a8b7f11158503929d95d42921c94ec2812d2b9ced16924ca4628d15d220b7af60c29d6a85e64f74e354905c70ca1c387148258555655dadca1181f247d7ae6118fc521d1713905e56051c3a4538030dcee14f4d427d809bd4619980221ad5428aa4432d54c621187523069cc5e91824caecbbc96678d4ea4a2248bba1260009cccdd670c765f672b4aa183349b75d423e55ede0931154b5dd89c1a332e9136c4262aef0414db0cbcaf7265ea42c0d19eaa083932ed432c4bb2da6ead80a1f198856534eab0823e6688f99462c1d050a842162f46082d4d088041a6b4d55f84029c0cff4bf088c58adb2c6b55de705d93 (by decide +kernel)) (k2 6 9 23 0x5adb24cde035cd138779112df2b20d0e875a442aa7ad480b715288c7e693d65a6b20826282cf0c68c8abdc9f2c868856432827da94126bec256528ca18d9a7125078f444b3d99ccc0e9308ba00cec87435e90b3658099c287f72af4bbbdb294b4e0f7c2dce5826f2b459d2528d6eab48a29be73b9134f7a83f53438a0331ad0913a28e034d5144a061cd00944141678675da48bd915f02f3de08ed2271506739623a2ac37800a270896928f961ea546f4e355d11504a06685a5d50f341a8c69b6790a0bdb381f18b092b06b4f96e673c975a406232878ab4e28356a3c0e4edbadc239adf07791ae837228b4b5a64b5e9655c8ed58a29040e129239911314012cda0444c5095faa8066db5480de28344a12b2794738413169e0b42864f44acae10539ca4ab27f36295ad783118f5dd6b360f01d4b46bda88c066ae9e418918946227099814197459d0d6c256e0c27927839919ccb223ee6c9fc3acb2840ce660b2a9a75d130259a7cbade717541031b9ccb5b43ca14e5facc282a043a2c465914b52337961081943b49df65826091843027cbc0441291a6a91472a04a432d18096195663 (by decide +kernel)))) (s 101 (k2 6 9 22 0xbd4c404ac8be68521cb645ef405f593242e62b06a92d7556b80b407019eb23224c7d805ad44c91e2d86aadf6052020332e29335b7d15c5b4158128f5428732cb7f932af75070b9c2877952e936a045c52d5921d6a0d6734c5917aa4c502cb260b43921825264e83bed4f0877d01b8920c968df0452d1566b1c93275a3eaa82cef345795a52faa2fba51889a6cf50843fd4929f4895b166922ee5bfd048d0a7c9754d1afd51494d68ee2941068b80cf1688c38d90bce948048924ae8795925a938f5e5548119349422c81901ae555222bba55ad5bd4d5919260092b1185c2230f0e202261820f02aaa4b55b2fb61f8a34741ce79a2c748d92b44992ea82b0f52d2bc9c3ca6cdd080e65401522e1f45b518a069b9872e90296b965b21c928a7827922bfa2d5d35552a846b39ad5522e01044d256c5c2d0e392771beaa548839addab1cf1168c37009adfe892a452fc944c18b8683519adc4734d37cb02921d6809c05bcd257438e70a610450bf428c0c4d68c95a94d24540c66ac4adae757929a9c163153502ab45339909335a5497c3ca31b1788e18216148b9a4acd7498b9d131e8c300831c0faaaa1ad3 (by decide +kernel)) (s 91 (s 133 (k2 6 8 21 0xdda641ceada01512cfa3b839b44c90e0968239a2702894d262906fbe096835c4d006481cb96adec0fbd022ea8bdeaf34138d992c6bb1a976924cb106f40427d28ad678b5e96802cb16d92706bd208b27a9ca75572ab28d2e6f49c9aed66fba588ca3139ac52418e468278125249562982974138e5a2459a45a59593257a028aa1004655c2b9152094d577268cb4cfd3714868b9c5acba08f2120ef9b6d9c45c162d00a28a52d272fa92e931961ec521a76c32de9f2505d313e8d54b9a22d2b6ca71780348348b553446273ebe1be42e4124a6ba3e2d3a191ca484070b6d810b5b5ceda0241c3a394810f5ac1ae16a71e8aa690765833 (by decide +kernel)) (k2 6 9 26 0x1aa5b7686b4669296f1e0fc58a23b04e5738007242aa523d204658d4b6a2482a0e8e656555acd32f42cb93d40a0a41ac19e347010424b7d9ea49acd40944f645252ab5bb9001ca52c74913f08ad52e77118a5db1a9060d2e7043d56b3a1cd0311ba1a0a250ca28b6c90de84a5d50107360421c0a2806b39a81b83af0e4929711d115a9aca248dd6350b1c9e86b557a41cd0965b538941a9a014306765aad246b9ab3c09546a860deaf416459e400895959ada6c0fbfc9e8c82411ac1ac17029765f09ca152de1e0b149c1c108472b778d705d93c51ad60895bacab4ac5a55217239920da4524e5a3301958e166b89e6d608cfa9a2e72b45f5d7e10738895d731cd970a805519a3f58546492d96cb4235b22a9c80d0a2b6918656370b6a4b80a59f394850698205e2af97d3515497e01285cba4d39f64227d16db388daab9f0eefb84bb5ea4b9822c67cd16cff4caecd2496b2c9cd52b9e649a7a6a41ac1100abb2e53649a42c4b05b2225546dc1642aedb9149416491bee69155623e8d457704bc4875f22a6928f523e06b50649abc02ab4acd6abb6a04a35693091a30abeca5155521f59c0faa1ad3 (by decide +kernel))) (s 81 (s 127 (k2 6 9 19 0xad8276666593447c812716a90a6efa7aa60124b0086a614fa028c84ba28134d4e3279c1df5820883624814555a270758eaa8a1aea78502c0aa111523a292f1027d4904dc24254c568fe904052e0a587ce57ea8895d7d9eaef54c201a741567a5945f51cc99649db8b607d49116756499b5dac70575767a8a76e29d693555e26454972c91e8cd52a8f9235faaac2b0224d7eac95cd7975d45a749964faa201c04252cf99a9528811dccb5b8513294568b4691aa4b5e48e14c12467e6563023d117f5f37f8f45525a4807cec8259d33ca678b413089818df6e90691c4a7dac0999c7a6904b418e8b81344b64f73e03d5a63a6a9ad247341574bccd11c2241e20168af8a4946569e9e494004249a88914badaf2334ba4ea686a2ae0085e793612359ba4aa40146181f06845a515e07d743 (by decide +kernel)) (s 125 (k2 6 9 21 0x199fa62da4934ee34d70f92337c1c149425d57648dadb46bd90a8e883187a412ca2c2c2af685e04ca490c95586b032d176114fa6d3e999e644999b422d8b4e296f9627663340a42b42527229b6dc2d0c55c41c8f183ea80067f94b628a4947524e2abc4b820ac66450dbec6116064d56437184414a5a2b5f439b547a3a8a695352385b8f40a766b743c9129eb4934a4c73242c8065cf2398e8429d07a49a7dbc53404ba18cabc2db3f414a404910aa5f5c8f14ca7a04224ad8bbac53992e5dec04157d4175cc08b45a35bb148d16a81515942e292493502400a22a92c9688643080a8eb6929b6eb50fe222710674897207859270f9e6d3ea268022185034cab449703602d5d0d06be8c5a961cd1c16ca29e07349845185220904930c093a3a20114d48d5f3231a2915605e2886a320d373d469e94b9af57a101084635cdd2904b0181055c503375dc4a257834c8222b5bead8a72a053c5218e69322420abb1a83c92bbadb1511e6eb890172f492914587b129344f14b8a32d1044014944c4634a9af2743 (by decide +kernel)) (k2 6 8 21 0x5e867ebc298b44845ae56002d51c0aaa06b309b443480d5c4d3de4ef62c659845cc09028856813a85883b061850f07d14be5656a910c09ab185b15510a1917ca9346ad9d5906a5932a0540146b5580690359b13250b3264c5a919469a97e97a214d6935861f34241c26213150d95484c02f97e845560e4a8d06008871a0d2d088005accd5eab8259cc27d258c5614b0ccb1485c8042698a8645867a9889864c37068b1ac0bea994b8658069b15d764f168d18b00b254cb265de55c169514 (by decide +kernel)))) (s 136 (k2 6 9 23 0x14991679a54f5da8aaf25280b2799782bc024f2ea4596b5924e91be5d6aa73d38758404bad29165a9092fc52512df0fd217d9126228eaa39b563421af7b91923013216bb4b96b1a9606942419429910f2b4ac1234067148068f5409aa1a4538e61350be98aea4556b2cbb491496e75964f26ca8f4bbbc66af0c94523612b628dccbe38a5e268799dbc88a5148e6a418fc665950c326577d150cacc6b5966d9cc22a0c3d87c74e5fcc99a04bbd67b30398402399648bbaf72670145ee4c964121f14b01af4598c8558898a0a4655ddc9d0799672ac9b0348730981f208494522e94bfac870359ab34f9a5a9ed44479334091c3afeb0ce5eb5ec22ddcbe230cf62752389c72c9382d64b050f2fae72e797239c060b35b3433e4052c062a0b459245074a4f610cad2b75bf34492adb872a98948d4dd692d51f5d139473cad60a4f8a598e2b85900f335925439262df2ec343116b14a307beb24989744347a9430300c8a6948dd0d742aac4348e85f7d97ccb26094abac6492a8e94500c0709528d6908a6856ccb355e72fcc64121281e6d9b7dc5f7e0b6632055515d288a6941c620d37da85238e70b2446514082a56e2531248abb60e8c3d863a1ac21e56239cc552b0528a1164a9c2262457823230a48a528e695d9624233b083c8ca395862452ac508fb2e4c0ab3d45244714bcac66b15b1809ee56d9a816a141755cc04c1e3dc8b2922982912419c508b45aaa1142c52f5be494b6e8b23228a71cc89a0fd60aef74e52d3f14614b7cb0ef2650597b148cab (by decide +kernel)) (s 141 (s 66 (k2 6 9 24 0x11a212a52004254d7a493de98401a0a798d5e56000d1c8ce291a4d694c1a9e806d3a431c0c66b8e6cc7c90e20fc0641cb3004af6793968b04c33b0558205e034306a429ac8b35a671ccd7a51939a253400ab266212b45a9376269f34f21ee347a425ca30ce344206a4b13519d2001ab3c19da6008d16692b22e1d084340be48808caeeb056a9a2602f47ab135ccd289688e2411e9949be283433469e9202d35230ba4c889ad0996e6a42607239a8d76681e271c839d50296b32d97525b0cae8b54eb106c9f54f6173ca002aa458b8fc6e0b22841b72ce8468b8c9e3d32bd0738829eadaabc1c7a9e11674cc8a60f11395544cc8169d2808cc79b56594e0734b6a6bb1ae519f63d6d1d08d2b6db6b55d9086db71adb37329cb2ae33540095034aa4b59958e6581c34cb32b004583391d0da24e22d40349383cc19354b349c8c91755a4b368b31e502d8ab212070b9344c55ce632d82cb212e200c1bcd54ba964d6918d0e3336acbd045f243847d94d473ec8b2e8809f49346376cf1d98d65725fd64b5ca689c3ac48945200251d033522e4ce5c3a008509d356f4a41a20d4ac79aaf50d2f82c4ac24efdc2cc75d966217f08bb240b83c42aa622261326390b0c70515ea4c3024d545304639188e655ccd2233e524277610911815489e091ab34c8aa2e115910d068ee26ddcaa633491b970a819c0d4b (by decide +kernel)) (k2 6 9 23 0xb492e73f886119a962300220c99a42dae494c1690494a4a52712939d66444190724b9e61de449472854a7969ca21e65b52bb155697f218dab0019e227068d7d8523edc23ed62461176107946358a8b51b945985964c35b9568a112c51396fb6c898c4bce96e9792968d04bca5e18df698fae0800d769fa14bb26922c948296a0016231889c520f3cab1f435f27b6e100944a426695dac7097156264cd1aec7905965f484633a828ac36b7038b47db0d90b792661d0f22bd8c585d1091185c425a113b5b147a0a662d2780108b9951549ca467f08b98cc31d569354f03a522b32448c31893c86beb81c8d62966d351496495fc81b50b603421ec5ed4358498391312bdcc5e347a257dc91010e8cf210b1a92e0935b2cd4123b80a4803af0495f4c44ceb75e308a18624b2692b6b22d97ea88e8c31229c8ebc14d4979423 (by decide +kernel))) (k2 6 9 22 0x52f4aad629cab5b069610886cd08ed7388404b4d34ec63c4116eb66828e82522a8438d2e41110562db20d7d6941dd6d92598c80d580da297c99a22022912b90c592633552358d5b67e9eb8b192079c660b28231a70a6953c471156aa4640d97cb3a0236dc65ed62eff6724714e15c913d6320f628a6d0929190ab554881957759e4031a4d2171cdf6eb13860830e649445cf3d1845691fffd0d732d54c8890695af348010b174bcac9c5b48069d28c2cc63c52201ba43cec85586873b5c444736af68c31eb18b8db64e22adac5a2291b4d912f526342d66d8e0e4805d636d5218ce9464514e06035bb9d5519c4ffa920e6c11653e92a4b82328d58324a4e3d5939aef3b50f1410714659d2ad944a9a62e13ae746453c11f8f4e22d7d25070ab4538cd10c9948a12d504474922cd8d311e5708f08b28f9f4a508116aa9991e7f4faaac11421bf445b560053e4c222464148d62ea23000d0b3072f23b9d1a72b3e28f169834ad4813e4a269d15632453cad4aab127ae9792f0e83dfeb81be468c40a4a20e9a14b7ca4c4f33fd009acd6c958a211f22f71d470abb033e4d5cd460f0091cc074630e4108ecb (by decide +kernel))))))))) (s 114 (s 127 (s 126 (k2 6 9 32 0x1ed32229488c3d56223a6509705846a165ef3a139522ad3510943b3026056b43955809c47ca1ab404639b9500d124b00b2947c3f244b2fc4a07865896e9d3e5b81556e2024170cf1aac7784d538f33013479d422d2844e44bde6fe600a3ac27512aab11782a683fcf32c91904d4f7a10a80e14108ab2c99f64d45409466a003d1106b446f6a6273388b82c7ad9af4a3b56e6571bcb8b5ec7ae2f2b1a51e6863de7244aa0d0098168284683e5622312868035868700b46254d39cfd389a904f4d032df610e6f0434c04cfa6a687128be155962331ded82c027d24a1a191530e8bfcc35584b95b2fc23388f994347c8d20be5f6197aa8352c26ea5798422de475996aab344d84aa3c5841b838321d0895be57308cb62852a6006a965a47310602190b319e14463f3a84088a4f59ed525143879006bee3610eb553e055000b4143a6963592de5c17c0aa2c2357a47b40fa238da271515302bab7a76480b0f943e1917729e4c4c1a427f51e843092c4a22ca9c8d82503e2d790de058953e27105e51e52969ef3ac07449a7402d73632869eaf2636cbd0d1851f2b8f2772e9c3d53a7e6558ca625de786810566439d97aa1c0ac1942143a2f9568e988d6504a8b82c471b43209e1e1c2a9984825a9a1d6643b608e845a0feb (by decide +kernel)) (s 96 (s 110 (k2 6 8 22 0x6ce03a2d502025fc75289083c8a594075623d35391d2d20323b1291dec44d0a20ca1920878245a4a3d04b2cb93738b0f8a3578b28ee9402b0ca246bd070aad16286fb6c590976cc59b2b54f36bd932da6e7ce3c012dd7450d9681d60ae6158ad024219722212a65f09a4f524a251092e98508d3a5012f5484022ac74e5da5cf1e7650b7871049a4a08ef503619ed3da2451c295c0cadb2e781b7c4a6ae0027f84b90865d0455551114015b407f11602708461f0d598e7745d179c75a623f0b861405329298f14aa67601504c1a25c0b86e3ea0adf1b947c62595ad0f07033db4141a54093ea7ad563cc33b4dad3a8a65802c1a440a533a8fc516425d6448fc0aa191603 (by decide +kernel)) (k2 6 9 20 0xdc89dca14ab790066b40576819edf61064a38edbadcc230f55e8951c34f1d2b44710ac987a47b681f39971b0016892966918e8b561152e53a8e43ceced41e0563c45596ae1288087939026e50ed98b3d573dc6d2cb55cf8ac40568b14bccac26d965508a4a22d0acc66c1692f212dcb2425005dedf16422c17282b2a88b9ca139ef53411602b61f29872707c0a8ac70ba530f9342e83ce9558c442e3ce9b495a7b6d600a4839bdc74b2a191603426735c97874ac0aa5f2b6d55a38419bbed5f682aa31b830a7292c1364acaa7a571bbf8322134c9d71f9be55839b543a0e59571cb494694b9923a39592822372dbf1589387f2f562db35217d78e716b424aac45a0e97688318ca352b05695c60e8dc98d8783bcb5093807b4396bac76df4517b50168d83ae896e092c4b37a63c91a73862b9d54dd0803d164c963ab30e2022d4b (by decide +kernel))) (s 136 (k2 6 9 24 0x2d689d46974d122f1455646457641c6200db2320139002c50d4b58f3d5b6f4c425ac52af56af614538adf5b7508454c3c063560cd5127f8e0acb20cd766d6051e2c86590db231398d4f47dc396b6d3071a98f341250ecb09d2a961a8e2c794592fb38978f4d7f372a7294c563c948f147c2555844b7c3c32c4bd58495456091e19705c332201a7dc9942b680b2f578ad9ccd452a81a63c349f76a8a1e580559ece45109c7164ca105b8dce1d3a839476e6d1174a1c823a1113216dd38e1cb20055a81e19684cb2e444ac6e732d718dc921158edb2e7ed0f2aded75a6e29a7377a504425e172983e780382b20556e6e444ca662b01584c32f72ac81b7bf116edf015865870f9c50b3e10b2a2ffced0385591767c40c69a9759a2f2e22304f5447bab48c92af90c6a565cd83ec9b8d5d5f9325061ab69c5089cf096c5ec0f6cf0f9d4233dbc35658ecfbc564c4224512b894af5e461c408a22c0703981b5f0cf9f6429d96425c8862999100d14eb872f214341e2b348c91d2019c1e40e56a8e902a9c3a2ee6e7289d81465d5ba5d3838b3845038705d0ef3c50dcf87b768e82bc5c4f28a506e0029d9f0476013245779d2cca116ef5e56d94027c69e2208f444e078a140b9186a1128cc85619f0f556ac2e7814ee2b02356625beda0b42bb44282d370460298acaa21b4caaa103cafeb (by decide +kernel)) (s 91 (k2 6 9 20 0x9563cab1eab024912e9fec6a004180954c93aec84982e94ae0dceaf65112c9dad071c37c562652a924f435cc919c5997a5e196958d2b969ad74850e9941ae067369941b994c023a2d969867952f04650e825c2b50d056081475e6968a632554462591683c1a779520c9b60a908c6af069a33f801ebb2645e1d0cbd4ed32a2be224e80a23d0b767834e3f1171eb4bda6530f06736c70322f0e94c6003f8e375207cda652117086b1228ab83519710900719474e074a1c5daf4b40420cbcb51ad18844ad414d3e0611e96918c4f0be4a3229c21377c1a322d4b64c2b013c51959f41f38513d90fb80dd44293000635cec2f700d1a167343be574a8447ea4038f54b88401c08e8684f1a2426125f65eca000e98a77f1fd8412a8b290764c5f2e38b187c93a163d30f44024ab117845828006df3f5706e664cc9d3cab27ab57838f4e200a0646a652135da64a26d328e8a59ad1008458030f222c6bbce06e70a3ed340ebca12f9421b2c22ef23475e595c10988ed21474f4a5710b81cc569d28797f3866996696822f13b45acab044a5821c6c872879484dc6793e6d3a8776555714d388e0824d13f6bab88838ca01096a2155db32e228d0020c43a60990d10a1c0feb (by decide +kernel)) (s 141 (k2 6 9 25 0x434c934ca6893f89e8f364640168a8799e6db49f5cd1c401c61b48b4469f8d45a618b03ca2a6cc0c575e02ced9f0db3d6494f084b501c681a65404cc7b3456d97168d2fd602158aa17157694cb2ae211d10d2b82a78595722bd0c932c2b44b98a4555a049c31a655948375320f38a4f123b341530d7aaae198cd7a20208db78660d14a006a5a39a0028171a51a9d99172a63a8f81cb8d55f109208569d3253e2d3573a0f38849a5a3aa2c6255710934af9a2cad98d072033281e57d6235a9882c2e2f008fcfa1154b08595c2bd84bd4f2bcc08d6d4cf201cf403dcb37b041892e181d532d22cdc25f26a8668b0c32fad02edfa003dda9aadf2165f761f5559477ca4b3cc0cc2d66abc89a941671685e1563425ff8f5d4b48d1cfc000c3d7d08cb69959fc697584bd558cae61870386ca036b91402c81f25ae00f792ca936a10025aa1310802d7f4937890b016d618d386334abd5fa4a31109a8aa0624f4ba2e952f827d590b109aa0ad8aa0216b96f41ad16bb321afc3afc44c426afa0e117035eaa8472960278670f722726590d066b9eecf230dcc390c61a2cb2c0c3c8222b6eb12083874febf5b81bc8400b1a85e8db2ec6e005e216ad90d302799b6cdc1a1e41250d0ab71a13 (by decide +kernel)) (k2 6 9 22 0x10da42974426a3e59414332a852e257152e56f455022844a588db1ea2f535112f2b9811471494af22acb49b5c9665f1cba211d009a342688ad4255206545304a62365915004256528c9698d28a62b46ae9c4148034febfdbc7c16d51472d5c90a052995704a89040d1b5381b60c875047cc3c07252c160a769909fa5cb70c810aa06594272e651624d1224fe556ac856d2d51193aaab3b219a252b6b893ca21162bb8d334d567609725e2d8eaa5891a15cb10909559d924045299b014f6a38965882b612d51f5d58d322d9264c27d4022126d41556c2a29252c019438882a20239401a70caae36910170ae27614748f3a2a9620d16995976e053ab94d7ba49193c1d65046eb0374f149e5822c4001ad0982d97aaa2e140bd134b8802668b70ec221268b76a08c854bc507cb4e8012677ccdd3e48f84c71a138a176802f0488baaa252c56df2b8442e009a0d2a986900ae660ca5a8d655b89076481f268845d73ec65712f45853b392ab4038cb2e01ce68d48f9d121311b1c207c1a08d01c0d872b583b289d2142060b3301be88731569a080084ea89541f34f2164be772a92855a6883a8b3170440feb3a7c3 (by decide +kernel))))))) (s 125 (s 96 (k2 6 9 22 0x7a5197491a329d58114536c91e99eeda18714221c72dd69d7ab9384253187a9361cd84e441a46a56352b9022d470e8be17059f4958ad3246d11f64038adb2e5080d722939a39265ebc55b690e422d2b5a41a10cd72f47a67d2aaf6c8fb699307f108b50524e4e7a2915972a2fa20d05841e7e3010a50f1c7a811d981f824024b856e1872f5920e6a5e66cb0297a87391a935cbf299a4dc4a41acc6e694921325be4fc0a1d2ade20198ec98e5e9c9229941042dce27220fa9105035af42dd2a69e131cede821540f1c80256062e4071c941f9c2dc2be28fa01579005322daba5d14ca0a072eb629d94575658e62b4a4bc60d0e288dd1d6561c61e9c04598fd2ccee79eaf0e7a48bb2010358ac839872aeff70157839808795fd62ae3f8740a78ba63e89c9128a18ae11d0b2b0164c2721ca114b4d4bca2f14b92c5cf72b9858c2ce90ec9b9c268739f1c4e24b431039a9352e064b548490e41972e8401a0491b93ac0c23921187e300cb7cf50c007a7cf83b894ccabc05c4805b60e3724bf532f34b1a941cd3dc98723f49669065ce99200e986a5a931cd072488a3ed7261334d0bdaa5e02591a0a625453472a6790a4c0299022e1ba8a1044e8c980b27c3250e392287402c6825d9d90a6e0c384582859599d1a1e2c98fe001c88bd21656d961ee5807366213253a596049076f0580c9c8df698ac91593161c6ce3208734f0a7e1c01b2791073009795f01520d64c4a25312af3415b642513936cc8d0623 (by decide +kernel)) (s 126 (k2 6 9 22 0x1597398e1e2088a554fe02949b65eb4a1bdaf0584822acc84ac79e5216e70f1b5993ca6610cbc7165250f3c46fb4ca8df414a8984e06585f1113466521064c83265c2d94cc651306ab42b9ce5716a35260354bf93530487a75bd46e3128c8b41ba4b30518771f9c48c2e44d29d74598cba032b7cfc301dd4b764a986200657565a971295b3ff98c82da656336465582428af6e20c46f4af6011afc219217a5091924a09414ab54655824867318a4b7966827279c318a43598c589a57120d49d166a95bc21c0b9873be5654e835f9e58a40089c60d930de945f5ce5e89370422a3a4100f52a1628823a0136c812d50a120c5c0e2178f86a87009433a76779027b74ab8ea11d7c307791a3a705f5c8d5627f7301c0a419a85e8523cea94122c839d04274423 (by decide +kernel)) (s 101 (k2 6 8 28 0x7aa928c3b1056cae90ba666837dd65683a91af1f8a4a4cf6d0522120f6f0a0424390d70b9256fc22dd786ac16d350297cd2a61d083051924b89f8dc30a74af0a4c964515a4c4114fe4e1c4f077b04a5265b6411635b565cadbecb7cc0834d08e95f46139d33c36dae4a7ba909ccac5229ca02487251d308b8aed2e70a20fc9178842cdecd262555934cd512aca412d4ca1128142e184630dc78d06b9f94e2c992c38a0fe0a34640d4a60ba0eefca65925516d2053a30c296a4e73599e252a919649404eb3c5d15932ac13e454c20bf4d92e1e29568f063cac9a8256a620d382223028614117a90bc099c3522f048ce6a5f64fc3a65623 (by decide +kernel)) (s 81 (k2 6 9 23 0x2b2550cc633307d40c5074557b670f026d631d38382db2870a9630b641451d6c336bc3e8929087b4a9c9811652890865e8e15cb8a5845000be2448a116f909b0655e593898516ab4b8e4253caa60838a19f8df217fd31ca7178f074b2aa369170c02513244a78035861604527233583c31c79dca4a432a5171c8c386134da22d4b64e51082dc819101916d0add922a976e138a28a5347552e2d190a2aacc97207e3f5fa20f5e500a72112814d1ea8432d2a98006f3480c102882b285592d1bcaa19d9364e02145e79014d46e42636a168c82551296a4eeb4c9540aa4145e790396080efe2b5d3ca2c1a678b1884a5fb3e32a65aad8056735c94b80654054ab54b0c81247eb55949ea00061e164aa5444be3427adf24314999695a3c7eb75fa0bec6ed0b775a85e8d811699fa3034746be71a76b4e8e98c73f0717d21380ac01521184811d0cb32541c895abc10560a4246e924e164972e890bc7d96e5d492d35214c835b004e3742012478376a8054195dc5a6eebd6811289c2e71722494b0dae10874f1f4a034e52181d6a4e528440a449822255eda426d215d87492517124050120943526941481a3c687d61b4096c2e3b24213e9d46a48820567eb0ac9287804943c0a2684705c0a66bb442502e40d19169970608f3a42170aa57080943192311873 (by decide +kernel)) (s 76 (k2 6 9 23 0x33558e8326482224e0f30f22619622252396d90aca826bb0c855e342a0eec1a7a320f0ab0bb49800e495e8d948b459057d70b6350bc592132a11bad920219078d40aac97004529983981952e641e61644ca986d928c96a732b01b1429c00c85c2a04c85c2afa66b4c791df14e209aec2a8035e0c2f16a35f00b8a4307400879b7c94530c25764c140904034783464510404766170c512bd18cdb2ca963d69413b028f6a9fe5a34a85940febbae168551afd054799e2512d0a39265ab62cf3f5659525325129a41153d173c9d689490e884963b34ac928579932285c2222185077a74b253c8a4a0669126cd51884452e4ac9abb55220fc5e9414b252396a3c9a14323535008444b48ffae14c2d05148e5950d3152ac85e4b01811badd15429c646a651dda7a7029a0c8a335a476a0a291cb1085873 (by decide +kernel)) (k2 6 9 21 0x15a2b1d8476553d1d0130e0e90525f04340f33c224f8c7982e96578851bd2b09546ac2908e8c5933c80310811b8a71a59077ca1224d929c2bf115bd29361b540a84a9fa1e053a678e13a795631c4c7c52c9cad128a5952f8c2b95b152aa4bb479805b6155c5182956feff5e560afc4e5507964c1b95d900d52049ce57f3732563b49f945c5b4a58f146a4e064ae4d78032252ad48c12e81a32818223455e4030c3e896c370a92d4bc66a491181094440cd5eb22c16ca7994603c4a460042d4a1002ad49b2d32a200d5e429551e57817b052f19ab001598afe909a88bf5a97c11282c3083f6a13c0714b6804f2c619169c97835bd21293eca962818233c61c22e858c042aab0529cc34908b803eb81965086b4677308bc05c302dd8005cc911e1c91c2c10c3116869d908c8743 (by decide +kernel))))))) (s 129 (s 95 (k2 6 9 22 0xd34eb13a509b1833a8ab05b09c2765f3b075a12b30c93af2ea6003c74818cc6103bdefd36829e71a502a3dce84980b206448ec13ea897b693ac28fc3e751380381b0d60c5f447dd6052a286090b6f8d08378005a984407582a8c40e864399b15b5455529766a4db7e86f0084eb3550c126052a26182c53090a439c0a4dcb20012675ca49b13740a112d416c1434dc3077e0c04301669a796d5da35a1d9b33c1d624d96e9eec427822d943a1bca84964eebb6ee11b8f5d98a49993fd0dfe4cc11fe288a986c9feb08a461870c124ac8ea30c148eb4250f86cb6cbd56d3d6a1023b08b2da6430f5e868415a2b6c9d8d6e516c00750576df2c27d6841bf878cd2ef6e27129a7a1256b71855622fa780ad3d08ec4ac79ca810b22476593f1f342b42156a42a3dc88c20dc982448cbb0c16457826412827a0a18220a61a5f97d1268e8b4ebb5ba5800e4a5b02bc568d369a43c61035ae2812849a550977ed25d54b182e4c14457d415a62ef854417d76aa5c0c8759723bd860226ccf7c2f12331599af21c8c012cc2424cd20142965585192cc0a92027efd02c9185dde55b43c84140b36bc1898290e4f1c33e1817c9f5c23d3aa7672e83a326841def514e4e5861d9192dc024cd023714b99f56d392740412644c36efb272b5877282131afd4890837a56258642c008aca6e914d91a3c639127eb60001651d0aabda0492ac9c336da15c0aa8f48ad05c4e0021cbcbb5af720a5c0fd3543e7d36843832f8fd600937250dfe3908b41ab3 (by decide +kernel)) (s 130 (k2 6 9 25 0x19a7475a14e09454ea6d55b69605043d165c9a2a29936668a1c072a50a1a40703a4b04709e0ec8bdc8bc71ad40d510ea0279b4ccd1e28694eb15e45e402ade08614c054c0998c0986a561379d401a193436af0e58b15e62e70703420d40198edf41d28e233c8f315adb4c693f3450e06636c324e8bce84260b809086142a6a9cee0c5164cc63ec70d15415534a885e3dbe46bb279396670ee19041d30b6b0a09605fd6acc5d3e86851e99a69e4b483d641ba8e5f4291920dd2bc30966f3e1c976617c4814aede7f3340373a1e529d8e40a4b0e9859056635cae9e0c728aca6a8f6e4b5c92ce074faddbc6dc0ac7ac476b76afb707a32ea37987b2cbc02d3381896f80a7d1a9eb526e659d581ea830c4820a9c8e94c6f081d1d92dcc0741bd93a4b4bc4686d1d312c1035665b701d22bd9bcd32fddc017d26ef222b058dde50b1c20b030ca8a56096d183a654dd68aaf0e8d5a170561258662df60c9a4369838c0749240f0923602531fb53c91159299302d4bb5c0636b40880a4192e61e19e67e12ac2b3ca723c92eaa170478b188958a2fe1eb87b348b830b8230fd161599e72b0982aa06e56847615815e087f9ead2a8764d36b965849af8128281559e8153014c42352de64b7aac100a650405592b00bb2dc2752cb465257d7f93aea595344b51093e07bc486308894af2527d42a0872683 (by decide +kernel)) (s 110 (k2 6 9 27 0xc68f5408d707020c391b8d461b8c11204a08723cb7c15d0f99db76eb2111309b95c1e43199246a1deb43345817b06bf4052286939927cb8230798679306668da1e0d059410b8501285dc9dd38d142eec90e5d06d5011f8c72e40db65446e0d277428abafa8484128891e563b4e841a94b45400475d53ac188e1571982594c47783003b3a2bafd84952010c96512d3011bcfcb3374dc00447e7961332e28984728221d2c8e3d141296c40cca49bd567b0995e47792d6241309e4f40635012af6c47441953dc90d7a7012767718432499e0451704c543127ab44d7c15d76528e9d4ec72fab44805de60e8d5b92106bf5767872f9423e491e08448635106821e764c144b4202e08ea07c3b0286810a7933099c37e60dba6d78c799d957306f5388a2b855acb2b95a2ddea656141a0190eeb30634f20386d7d42431b4425d78a5953148a5c0b049e8f10a0a2e34234b2b1a7550e06db70bb36db6b52723aba95375eae2c3a214534f09c8ac18c15541011aadb6ba31139e179bdf6f10430998c2a4725b967a95c9228b0fb7dcc52c988bdc24e1f6facf62543204b61bc845712cc2ce057b5f0c468d140532b187cb9ce098257ddbaca3e432ddaa8b0b660d14bb2eda6282514422ddc62386d63365849b094690a7c6732cd394e6178da28a2ce9414ad3e5fa820c42c329c7e36b21c0c5341e8287574cc7213790db58401a50919cc2cf9e0929c0bee8f9843411e0878cb048187c9157bc3336b82c0b (by decide +kernel)) (s 140 (k2 6 9 19 0x26e9150b9600193d743f1c82bc58560d3f51be924d869e9d401b951456534985583029590a0a08d7264cdade28dd69aef2bb693479f8bac48845bbcb6c14925d0c823c70c0141c99a9f22b4083ab2c4a543208c3fad962034948372724b4ee1f41f2eb127e590d50ac1db8304f37f18379e7b908ce82a23ca95293b9361054cef1262bb5554318e544208fa2540502a63cd534002b1e8aba0d20036a878d055fcbba6f14981395ea550adc0d7f81054ca8c6ad3f228aaeb0a6821110c77af1d2d2568ab1024f79be6871b4f9ecf206150aa884bff2839382e922577828f9b40ca1878a890998163b79bf5787214d26153cec3ba0586724ebf50aa8b6b934454c9b508630c2b52c482951073301d4a1140140a82e6fbc4aea7a68b6a888a34190ab68a801870c1183b48668bcaf154be28f41a5dd62d72e8494fe4e4c2289568429e2bca36dd785d274675d2b952f9751d64c0188534f8261882a624c76e6717a84426253d1e80430c9a928c76a530f13f9d05432ec368e99a81761a40080550e2b5270b45b9053f91539822ebe09f20662b860821b58596742899817c3 (by decide +kernel)) (s 105 (k2 6 8 19 0x48d4aeaf04b4799049b9d54421558d6526d61d9a20821b71f894e049e825a57a970240415588752962340107e771015357555514121304ab2894d5dcea55b64dcc212607c8934b82806b489d4bcb2c231b8c16cbe141766c824e9728481590eeb5dbd4245a422950a215b74c3705d5f6007564fc050d63c422222678241452a0a5c4995e06f41f642846e4fd395d437a5086a95b7561c086e01360234cb866e84995a107a45c709cc15a9c08b2370b903566c942f74d58252220b0cbb0440c0b (by decide +kernel)) (s 115 (k2 6 9 24 0x5361874a0ac922061a24c9482822377c21900be59631430aadbbe0d384d0841501e040db43b500a4a3b9331f2b3259641246d00e431f0e5347b24b0040d588a8b65e3384a703974749595c760950ce824f4352020e8bf5fe39d41578a7a4d0780066bd7a2568134093cf8a866140a8ca051e866f97a581529d11d68a72b000168a53e6d01554d34193e18ed6242d03b706e2281680c1c258bc02cc62b15897a1f36b470cefea02dd03ccc20e12ec63f433280004e963c4103badd4c8c0f854f231990bdc9f9ff2f5b7910190c01a0c556d4a5f3f072031a8e74db640ad00ed414a0c3222034e6f43ceebd53ee44c600d1b4ac7203b4c58501684da69041879e324c315d6ebfc5e4561e60850fb373a695c52097200a040114f599666436b07a3877b6a9c005674a85fcaada162b7262ad8a50c44c965d66333b5455c4e1d68da0970ca50ff243410369b9c600d130c2e79b44118becf667562a8051b457f10870dd749396d9449018423693381816a5e8dabd836900ad021a585d0f8c4847221e25482423e04074ca9c3294539cae10ca89cbe580670664cd0aeeb348a46846d5568a52c5bac05cd2fe7cd72c69c081676fbc58b0515d133a1caa9313add31403e581043b7fa4d2660cda1202e0b (by decide +kernel)) (k2 6 9 23 0x26d15a890a4e0b00214041b575f0eb34424521080a98657b86786c544844a1aacd11ebd14ad319570c15aa48315b443423de64b4abc2d30850cd8929220f345b031005f2c30c40a3e76890af2a252b2d499d5b5bcee153d71fd6e9110c6dcf540b4498ca13206a5a29d0895d878ac766d0d26d521a560f08984c66a82a291102ab9f5213618e5ea888486e0c11e7a940ec91dc819a201d20021658093ac8f268a4565109149c818dcca9f67c05011110750594708be5e80ab268441991ac9449a96f384485690a2c16882147d6da266013c1f67008a2097668955909e5f80220f32a5b93dc80b0448286183481029d88206237796d98859456200cdb6d032be4d1624070c127e5dd73356889830bb33cfe02d1054c3f984ebb18c569f2586199038601765a2da2f1a0b30ca2de6acba1e1ab706af30086291583b6eb5e612d14982c7e416ec31b853caefa1d8bcada2084f7ee787e50d5945c015ca3bc57420edf370980c1562b22a705440054ab440dc432eb127b975623ae817804b2fe515d3b3351adaf3831580045118dd1b1750560900549dc40f38234e802e3ceaa3a8b252684f330c6235aac04a22f1c61ca982f10832b356e8b2618104bd16593a15097266881ff108a5ca72824f1b0048884cb239a4333e5396f965188e5b775e09159458f0c8bb4790328069c298bf96f9a6d80a000c51950cb2ca7be56f9883c326d775bad60e5955df1e080a426f9622256d56694f95638d6e40f825516d7fc52c32c565a0b02e2b (by decide +kernel)))))))) (s 124 (s 135 (k2 6 8 22 0x4a60090ca52142203842196d7596a12861910d9629f6429298897e026990c4d1c090198dfd9020ae2aac558f0148781d0a6102ff064f2c1c4016a6843162b8d10a2c0befa1a6311b9315a04d00524e95dbb4a492bac2586d220aea48dc027ed497a289f5caf8aedfc4e7dfa28b1ae1394645a20448cd2d9817de2347d588bc1adc0081bd1566400dedce2022a32426ace56797c3e68b61002f889c523c3e7055c06686621312153a1b44f2291d69de14f1d37c38d540785e79f7402cad0ace19b92a964c1d76c72d490cb2a311ea4ab4cd7109ef3 (by decide +kernel)) (k2 6 9 20 0x54972c082ad5b04865812e89c8cbb3f4324a70e5796884b72da3e5805053e654845679b55954421099666a0b98387d582d7cfd02dd7c36212ac8908567591024622a6e34c71017a355104385ca1949123a752936b0f06312f3e4c531a451a728615353288abc2c2035c3e66336011f045069f8458ed112caac84e4f1275f8eca35fd24a524480745cba465a9100b42c2df8d97a103c420a2e393e513a107884431a7c912511d2b87c2ac344739a74da123e0d2127c8a050c1a48623060170c448b07d04f0219c345bd5ebc108c0a8d0bfc862386393de7d749f047be41d98e434b055b50c28eb2d12390abc4b9293b525f422eafb36c1d70a7a5bd391d790d644e199705bed1ee2200d091894a70988430208256072e2ff90f13842562f0ab8d2175a8024e4459f15254450195d8845662069b2bb0e952a1f90721d66d8cb05b5c500be4b1fd494598271792d4d00882508d390c727ca274a2f2d68884b675581ac02710b53d4e08327188006903567f5ef32b (by decide +kernel))) (s 126 (s 133 (k2 6 8 21 0x4b50082067462905b73189cb6165e8494460014b018115dc2b79d5891aaf08073c78916c50183c0abafa8388a4b65839a90084bb2e5539e424a229742092530d1197069d6dba0a0a14ef2271cf420bf8951352806591ad6955d894e72ae34acb105030075584a1ac5824acd0906235e3a8d7f825ad426128c5a2e6cc12de20fa41623fac36f5e41080228963b5c51003b3fbc798a3c3140a984567e7096c5a51f435f5128420c8b (by decide +kernel)) (s 137 (k2 6 8 28 0x7da8417fb3c90b89fef322a2a48ecf6449385c1a65564c0d753e59de8b11ec4596e547c3af769f0780c2a7233519ac28b32c49a90ad32e872162536c5aa3d7bd5ece596aed2ca2090713840eae9f241f2bdf88f887427f3a2502a38120ac4965f8c663e0f8241bc49a90ef56a3cd09c0d3cc870780cf5547812050f3148bf1d0640cb527a3588392c46ab58624623a56b818a32648fab54b91496283ab04152247ca1c72054e19f58cd1a6eb5851fc15e141a0f087d1960598d1a02ec4048d5eb2fa150cb4a66f05aa1d41035fd63ca1af5e3a8378891ce6d7f39e2c2170cab9c029d80a7e3de2a242e095e70bc8c012c751701999293ea150420c8b (by decide +kernel)) (s 135 (k2 6 9 21 0xfb5a8eb494a98f1002e144331183452a1d48e16dde4c2591d811e361a7cbab61093c3136a80054b0218516dc1260a85d69460522a05aa27ba0cd7eb9483141295141d03179a4d716228ec50540c9e60b5584420148a00c768309944d425fc556fc9f3522114a123ae69ced59b9ad6a113e869078c18896bfa944f460ea55832520cb3ca04bc1ca9d453c08c1688761328f8a284daa04b04952d51e94ce613ea02cc7d91da77df288980cb60f14987649884060d763b21460755c561572b6b80aaf556529662e51aad12a950a9eae9d0d1a83e898f5443534c4723c68b030d865d057d353c70d86228138f129a4550c3302f17aa445f88e0a8f4d795596526258731daa1ea835e00a9d8793248625037af1015433066136b774da630759f3856e3a201b455b7890765dc250e47378a633cc205058c51442e345ac02449419031e311813b506e610293f6e04da818180e29012421286004816a33382412ca19218c28f3c02fc2b0ab5065dcd138d692900ae6bd1575a320a8d64611997d63c28e91145b0c9efde290a9d4108305a271ad202c5ec572a570c8f5e44a011a9a5441afac78a4cce866a0f328f7a90a823a88312c8b (by decide +kernel)) (k2 6 9 22 0x10d2205098d79720960d40b86c479ae15629b1c7cee5e506148c4640cac68b081f0c8a84b4da841e073c014ed02119d129f96a867811458c425730cf8c02048acaef45201581dea7e1e8849e0470c58c4144962101404dd6a0715d98856df60c8b66781d000cae0823caa18a4c4291200c084b5f4b1233a510106705158eb5cac0607312cc9a6990330bf363a4d10976064bc450ac0b867cfabf50037a9291083384ba5a91a465f5d441811528899335c5c67612e148f08a57976556b6754802ed6f9d424c22a64b45931ab74ddf04212048a4a4ccf54d088082838428984812153a4f935690d212f3a98c22f23e926d563ad0603870b1c08f412055e568075297bc816a7bd0f3024daac041e35516ecbcd14d0080923120513340559a8b33377858edf09abf825678788118448402476f816fb3557107578445ad424a2c4743 (by decide +kernel))))) (s 128 (s 133 (k2 6 9 19 0x10d6e484a133888c3165f4850a9fc8697585066a9d38bca034b2720117816496278c2309aedc00749cb7003002c46d9a3815d624b8a39c86789a3e5fac1261488b4396aa034c9734291128e2b01bb7c91814e52e268aa0042cb2a71a002af52c782987246770aa87794e053b965b652b8d7928e280cf52147401a8515de7eb7da403bd85188dc6b9b2d117b65c0373a603592587d256fc011344655cbc474d174ec35667d0d00725e1160b64291c9e981508000565a7147bcdb3478a5d28150a4a39e835400e44e4c98f019af3942b88964beb0864ba927cba3097544a1a945639d7aca610e9d49014bc41a100d908771cbc79937a31134064982fe611b95c8a40d7e0714660870b0c4654d36a31075212e50bb9d900d9a140ef20596004910d765766260008b42fae96cace0732202a608de0ccaaf3f7951071013d61248c004e5180080131721b3a083383a6dc2a4211ab3 (by decide +kernel)) (s 115 (k2 6 8 19 0x936143d4110b9a385a61385cda10ba75082a2cb908b1a66d85388924620a191b8d4210b0e6e731a435b9d242b522245e4985e38e40119b9061b445d2a4764892550733e7e3abc39107c521a1ced290d7d40d0a22dc7881a23ea261d382d1680849962c21abc0a4e48e26034c85cd4b47c339a0c3eebb6a99b9500b2c46a5100de8c061a88dc157a4585c42f54c807a3566693022c9a68124b6bc4815ae38b191c1905e814b3365bc10ab8937b8fcb6dd4dcb26628322b2b823419530cba488c5d9e1034d3dbeb040869915350320b75523738e9c0e3a789f9579b88a439e2b2c6d4c58c90efe242c187cec80b (by decide +kernel)) (k2 6 9 20 0x6ca97145e21a8f92443e296212e368bcabc44a5c5f5a1924cfa9f6a8fad0657c3e073e1d2c8f28a7d186af3a97155e34a920aee0cbce13445354b1645953c7cec4a5c42cabc895e0710e4348694e7c526eb14402b380aa52179d4d404061d1461c63df845ef331bc43544447e02ddbc7835441cd188c57041a35de66bb8d125c0e08c8ba1a27d512ccabda160c2dba081e447d2168a128f698b7511f7c938b69a8187cdd6bf152d4c5c30aa407286a96a50bce05b542301923d0a4d28a6eafc42d117b5425c682ae40d311a2374f63a97d1d7ca433e3929560c32c0b0cd4df245abf9e435982a526d941d95dd52ba1a39300a21bc6af4325b864a0ec566e3fc9574b742abe7d301aa592463066fa159b9109481792faf6557930b3df346f381ac28623f1e2744f188022841c9cf54bb46fa1a0128c2ac06f31c87247119382a566a4d5543b082f1f6b5e22d8c22a86b5290b75e5710640a98d1284aa55da28699be820ace95296dd48017967d82bbc0c0278a50a030b33a88ff98d6ab58713f2299ba514bd02a9452ae2917829d0a4f01c56081ad07bce94a9a0980c325608cce801d0c8bfc991086280c116c2a019f785a55a3515b5c3014ab32a325da1579ce67583199ef3f3fc8ac2581000c9296ff749574302ecb (by decide +kernel)))) (k2 6 9 21 0x46d021ad11bbdb2abab56f095670c27243f5f230854ce8cdeaf100295ea548070a41cb06b82aacb567e07357948c34a49ca4610854b5010395cebf0411f957882b256b965a0ca9ce5d864e210059a881ab040e9ed09799b3c69e9920114957f2e2932d5fcb8a5b5544cf020e9f0c56cb01a669f5889cb1087a7520e41534516ea18f0601705baa22341ad4348c0c401333ab0144f328284085c72ca9035508c3908d060499d9a43685989d986489e1d420c044619581a4ca24088c166f411856ca54700466093161374a0725ea0356d6cc9201ba4b8c7418a438773022713f835d52c3874e1233c1ad44300acfeb09ad4b5610b8407043584920ed5dc525802c1465a9d038790185a12317804022273b5088331230b802cb58702402fad59a9651d7671158f44c0261c188012bd7531022de74c2cf24cc6b550aa239f5557a4840e8042a08e4743 (by decide +kernel)))))))) (s 115 (s 126 (s 74 (s 134 (k2 6 7 21 0x1d7083b90221319ba5238b4957a6238faa6603719841ca2a60504b75625f1ea87b364984045005f0dea5f34986d7a0b00bcac4c4a1a5aae931059a97a5138a86e3e5ae5130cab19a14a138235e82ac7e4702a04c425aabd2812b5f85e640583ea998330552fc5641502fea56b8c5587c3 (by decide +kernel)) (s 141 (k2 6 8 21 0x74ad1b2d9e77e00a655645c245f1e32eb6a3e498cc9af4de8bea05986ca62d632efaa057661ca2321e60bd0d2021fcbdcb5fc632a9bb9d22b1630e869d9bae72b9e0c838800108cd81ada78322184c4ecc8b12e127b51845e269deee2949920aad2c12c0b19af471e7fa9a5a7abd172c311f854e269694cef20425e0df2ccb3d6cc63f00195de8cb23e58051e112000d43412c98159edf15cfa94f70989cea1e1730e1175f8742f9afe167858c5cb8445b759f3c764b48c957d404fb20402b0c44dc898cea1e7d1970922e2b2ea5a1b339be49bca9c011d0f376bb7b4816e7bcf8bab3d7180aa88bbcad2a879b5625a53b4ad0de5cf25f3668b1724c02f187387d401d703d289c068ab1e293 (by decide +kernel)) (s 149 (k2 6 8 19 0x721dcf8c40b488658b3ab1760b1739ccebf4a9273c4c079e319fddab01ac54c0a5d781608c86e37c0a8b0694cea11613479a2408759ed2a362931ae1264f4542c0bd6a983c1aecb0321615633a949aa788194c22d07bb6982c5516216a15583d0b0b801421191133db8564aa842c0a65c6054ca9c6eda61135e65197a0d6a2c10f069b72330c3bb26955bf8416b4b0b8988c8aac7a7c62a6030c968a9060588d42b5c1c6014200b77b02325e201479071a001a3ce3245828f10611560ecf152ae14ea30e23e04d2a072d9c47c50235a4064aa55a1016934d9ad3 (by decide +kernel)) (k2 6 9 21 0xa9b235708cd90d85cf190054a770b9d79e4abd55917b970092b78623c642b9de7ceb4055a9e20e3e927018894e173816db21ab2033c75cee9c24dbe0b2f495271086435ba569bcd765578f238420f351a1484bafaba70e724782847ab4789421d8d1365d80707822f7ab4d05e7afc18ad40a270d9f8d0b3e729aa57676386e5820a49e554a90b6215172919a22c6aae3c99c0e1f1080cc468d3861755d5ecd4262266665955c4a40a1660c355ee7caae1d875aecbaf25afaaa21f8c7254e210888b1be6a9d78372a51be40201a23c44e1cad842cd9b33551a3223928b129608e4b347ce1990560cf3daeabc031999c65f6029219317935487dc680cb1c002b1984ccb3e95690d0a87cb3c0b39ab85a160e56a500864018ba2c8952cc45c27e7abd2ca23e5ae7e590e57b8104173098909d98cd7a22b1108982c4a580678c2b7cf0705c1082f71ab862b2d088b19af4227044da61333066402eb74b80165fa83c9608424177967400e408a4dc63129833674cf56d371a6219a64830b07d01054f0a8d4ab0823e98b6c8124ba0c1c404f9021702b11c345a2101b10bf1aa5a9c73 (by decide +kernel))))) (s 94 (k2 6 8 21 0x59afc5155657c6bcb8421ba0d1bc16a8d8170420f3688dba470ea811ca8b482f8232ac9bd44cacb8c8f7908b3daa8c19a12a5a9c47cbe2d2815186e948d46f52914f3c3e5f2abcb61746ac86bf088f40c20c4030e68c11a8c2e3d64dba5317ba3089e1a929c4f40cd4f21b1cf04453c68495484e126ce2f2d22e472811219901505abcd66f8ea060a9139e60bd5ecd23a061b32e20f36d5eb5dd47c2034411c94d550e469ccf2b44e60ea0dec16bc906be642d7c4d7b05a697ec70134e8404ed5834a19a3d4379b0688349b1b1eb5a597b0428419160b54f217139e444716c69b05d68283214f44663413638b49015a5a10ab4040cb (by decide +kernel)) (s 89 (k2 6 8 21 0x426cef48402aaf5739535500d47a9ae9979027bda8a5e6d4e1df942241b2db39f76a2655eba5b03814c41b66f2a7aba00d202262258b0829a920089924cebe4bd2c8a5f29f2e855bd8555ccda9c3ad06b5d65ce41828b31d2d4885ad474b480894962ee4de8452412269873d48510212cf15c02b205d0132453305c28d49e5ce7c486271bfb5c6928d492112c4c2da31625be5c31332d72f7013b44bfd09645d7a963d098d5e2474cc8bf4cde25e4613e8294a9bf5253c070f884466a48849a4d45aeab3b8ed8658d65b752f59ed0a2a4267b516d9e0835e5ad1d7440b4dfa8e90623 (by decide +kernel)) (s 84 (k2 6 8 20 0x2b85590ae2f4956906539b2443168983582e11d50f17bba83638910dd0835e3689421be96144cb1ea4b9600426802a1210c9d1232c4d007e5921b824c7a704cd68728ea94a473d2c129459b426ba2918e96640bb23090a5826386cf1206a6906b5a730540242e291d6931ebc30f12e39aa3a1326df06909351cec824a354b168705f19d48cd48b3422909803c5da0d4d52d5bd79a5b8b24ad7a4adf035352048a46ce19a4d4276332cd508f4342324990b3aaaf5e19702ca2d28a69ab12d3641d59ed91cd2e3243f6ad28816bacf5328147a5a8e0b0e6ad052820c47c3 (by decide +kernel)) (s 124 (k2 6 7 19 0x155088b1274b444d5e94377a22d427dd693530ba88f7a1d2256bade1421c34e58329aca83b413bff9e5a9026916a5c9024d4d1496874d5a2549e9e01b1f0e929c0afa14f8fa12d196c5232c6bc49528bd46ae8a80a54f2c09cd112250ab82cfbf8623 (by decide +kernel)) (k2 6 9 26 0x1321099c1a3612685d153c9c3467d2116d46012b964442a2d62a33ea68fbdd0910d0ad48f201ce14311aa566e10b2e84b96fd2cdbe444c98ea54c83577c1da9cda13239406bb0aac48268b8b48440478a85345c4149e21710101a11f0ceb249062ba2a2013ba951ab3ac649672261092d0e84ea44035f2502904fc2331d884fac52ccf452583ccf3b823a2e33196ac86920fa2a30daec543a9a11dd63b66ae9d8eb46b24d0d5aa1a09a420d1acd172087588c09f96ea148e35f55a43600249f0488432001ac075970946a6b7a584e6aaccb2b7df7892f92c04893d167e4774274a7f31fe0d6a42a7e7c894624285b45fea58c4e733c2163b7d82e86a6b4e02a704814545a60ea74c135b564ba5e2c860843b6408c8b20c8b054e69292691516e875e01a41b516d424d04f442a441a418b365a740a511b3ef10c0122cc0a49a1ac879b44ee1164e843ac99c67925cd060a3da969f0c15d6e9a49a5de14841bd68c545c379b85406ace0b8404ba7a61dc2d2d1d6c116930a86c4e6b8cb17e08332e99f2bd691ed0174664d0695c2cc74b96af4939ebd44a786221a46ce1a861aa9567a73911887b5ab510cdf28c2ac84345077b731e1a0eb3f4add39dc2659d896b146975c58a44277268c2f20093d464f1c31a35675a33494201ad4b (by decide +kernel))))))) (s 130 (s 141 (s 94 (k2 6 8 19 0xd489510d949da8290244dd688c1a7108fa95aea366836284888c188e5d43611e6854ec0d60a94122a492d72229431c6f3568b926172f9ec30c481d250b700375fbc5b92a0ba20da52205f32dafc60b442dd56894ed66954012099c22df49c2d133232a754d5aa805bd73c43161f814342e7b376f3b4e86cda8e091324496f48018620d4678860d744e23d17189244311a3798922a623 (by decide +kernel)) (k2 6 9 26 0x46c1168584286b8ef3a42c4a10806c8be69c3a1b140483267e6958489aef8842c2cdd11168eb445a11248cbebbbdc32dac14908064ce9b779eadf5d151c30c3c984208465b516c1153f241cbfa1ac140bad1ca18d5a0d2644d2610cca6b8cc1733df8a452dafcae34aea00b3426a9dab4155c925a603859bef88c330570b56da4806236274cc94b899d2aa8ad682c5ce9eb4849b60b68499d8e5c5eb42a7d38c988b4b34cea8d8b48bf86f37e96847ba8c8e4e1326ce184c3a9c011e6a93322d22b4cbd693004cb810b8d05b4e40452febc6e9fc2cf3892d59babf3a8a424b96c0a9a306b75b2218e0926cda264130d36b8eae6b349026037595236967eefab5f68e995247392ccc381b168a9e3eaa4fe4d9e264763640965492c4763e5aa4e4e1d2f369864c48c21ae4a9a0eaa16e1130c8c1d4886c3212dbe1a86389232ca963fa464d60459608cea16157709de88b425c395226129374ae15ad1f84341ab46212cd834819674670de80c2a8e544b225c3f8d954fc2232f971663517bd13006eb0cf212e5226753c8893434437cfe425de454ed805d692439eada5a67e712905e4cc2f2a672d543360f91a625b96280dab35a4b848d8d53444e2b54af34d4b44054dca88f36c39232d3c5611805aaa30a86c5a6e30085f2df2200d57d197c5639695c2db34b1dfcb667b549578028d32c2fc895cbf63a5e9ec61e40099fd55513f9b05d464faba5271aa402d2a8d9f0c16a54c0d92d8a69e88995172c386404663 (by decide +kernel))) (s 129 (s 136 (k2 6 8 21 0x35ac0a9c1a87470a4bdd2cb7d9c84b17bddc1c4b0c73c34e2487343388bae48e341805c4f232562da355923c206b42a6420de504125a112416660237582e9406685f5ba6f8a239210a4849801158345a921871a64700bf3398432061062c6915a960b649824acaa9b4a4856a79190c6a2af02d2024c58d158c1064bc4ee393d424370eaa482b7c64b1c1214e99c8487621617cc2422cdb588c26b95871042154c9868159c33 (by decide +kernel)) (k2 6 9 25 0x625de4b6ac450a76a49008c32c324f882520d60b4b934e9162d0d053116a4c0a200202c8daf09b0dc29226bb0004680ba0ded41e790d1c6d4560b1417853d201a9c0c52341201b52248925c312cc4643557c994f00111c177b1f5bacd268cf1ac5406d1918f32673248804ce17a12023588f8775ca99316d1ae4daedd90086b85d5096db6ff216d3548c9784b7926d2005ab4f5c09252c53a5b4855a7b5243caa80020d7c0ca0455105325a96736ff3140062abd49310908daa46dcf12e70208d4a456bcccc670fbbcd411a038291af5b53131ad020d3241b77acf11006e2c033352e08eeb5670a5049242369884fb7d3c39b0b559f0aa28424e58d54226cc384edf9c0a091cb551bc23d954f2dae0a1284c42aa724e55ffc9e0c604c96af5b64182b1e2942c241b5c138b2122d07275e484b6afac55fbb80a21203511c29d1ab088b1385a25c2d5a8c4d2d38d435c2d1df99f26dd6b4c539392c7ad2c79880adb6df2c19c8884e04201a6694a1aed10c29c2c384256775aa441afd30c05cc56c3d0dee40cda8f3e040f391953 (by decide +kernel))) (s 89 (k2 6 6 16 0x1f900cdee80828193201726016013d99556fa09a2bd2b7ee551300ac7678a4aba901091b0028f6b368fe1bedb014070ade0967f2971438ebee8c5a53 (by decide +kernel)) (s 94 (k2 6 8 18 0x5b6c8218fb0349e0085d2fab2f6a16d81a01109f459426d04a496991272d45c8e216109496d08f17e9a924f5391a5e008e2d2108f040badc755db538e459a395920ca370b3569b8dda4609e1282523682b5a3881a1229454ed612d0d2b412c59c7246935629ba18da34dd2175093d954ccc5b8724a7885e39204654e46c075b0208700816583220605a5b752f155395aaac0258d3a1b0cc2272d8859b3 (by decide +kernel)) (k2 6 9 24 0x52d24384413e88848be18f4034221b5cd580850384481a64524d028a371a8d22e298e70106720908d917af02934e1aa5e9846b5c2b207f9da867c4343491c46547490d21ba6386ce3254dc8d227b93d5f002b31aec99ad4a3f140863ed6cb45921a7191ed342e08328a11a21a68510b624a1917039fd38ef9556b07b1e41288a804ba9890b7ca0510c52315558f48765817096db578b96bb39b421741a709aa02c01c82f6846a53cc91c5bb955eb5d7bb6b0b88a00a399a40989e7927242d688a14613402b60b7fa92613f3ab89e910b45220b2c39935281cc2c1255524ea1a66a2146cd780f47a10c3e981491472b245a21625953b9bb36abc84baa9d7932e84029e95094ecbb7c8a82a8941cc9309c12e2e000a6278d3f11c1db4a016869f4d00e04b662166cef3543b6aa881cf1b374a100a7a5a9b5810100cd92eb39bf53c9ae40a9a839a23aa8e6b4f1a05a2ddea302907198055796955058e400d082034ba8266670d9f0cc623549590cc127f5e156402067c640724073d5e0abc19eab2eb3c3548a7d9722a8d9b3302058a36e43696920287324b49a429054c3274da5a01669abd65352522a916c8da2188c26c0d7286fec922d153e9c620b6e9f27b0da481af695989779e3ed22559ad14a41941763 (by decide +kernel)))))) (s 134 (s 141 (k2 6 9 25 0xb933992e40b4803d4ba548b5bd22d0e713e98887a46c3380910340b90107d229028e83592e274b6698f6939b93a4068c5be187289cd78645c89a9caa630068c71956bb60233183c5bf48b922184600727190f55bcc9754422106e49272a9200b6899b5653d010aed5218402cf0b3ca080a4e2073906cf58be435201a52183610f1416f809e6c95d2d5be0e1728949997c3656da3bb8623503d3147002b369f901c3c9a71a8d9ab440017891990b06a5c64e38923ab2c3c73f6b59b8ce0556263eb1676fbd0eb60c8a4551ae46248316621fc85bdc29068060a3c7219a646a310d1b8a4403404dd689600d863561a986a05d26e306a2a3064a55e48962002d482cf860bc0974978c46af1824ac2da634900cd91890b381e16d35d5e8c0c6c52208af6da478188dc2baa292aa094820d5d282b0cd8e0ef12152939648d8a431f0c9990f5e879f400b96056b086580221e27b8ddee30df9c005c02d0acd1900494d0bb6480859f0ff3dc2e701a021fc64724e4118933b4c371ead11b86c82ba904188484924cae00b26665d33b2ea (by decide +kernel)) (s 131 (k2 6 9 22 0x1cc1ee80a2a189c5249053954863f48907982aa59b412c92a4d2000e333eab00cf5a5c5220850a157294e7223bf52b2c673871b7d365a4b91e2e8061e1b6cbb27d135006161ce86f10c5d633b844b0ac4da5c018444567175425a6d021e4951486a633c002607346cc42d1380b814da2d7f09c12c21a6400699ce8579110be95842d6e9f56f90868ac3a02ad703b2fb2f4ba32520012f5533708d46044ce5d1c19e02b2974923860c01f94e5832f0787e4d41871e1d7b5c249c8134db14099e02b3062432c2f94197b929778ceac8001f98cf76c9312f46d9e0b499f0561968cd6e8191b53b813523aaa5c30c26f99a55305055e90c74368b45d00d270d580aa2ab8455d2b00188487037cdfe4154be0de864518e2220218f56364f0f48ac32d99d33 (by decide +kernel)) (s 136 (k2 6 8 20 0x165daac1df4901d6dd70f0f8ee420869096d8efc306291596212a609b544d0c8c1c759a2da20324d148c347615824858d0841717d4436580b4aa0bba87afd042d60b1a5939262d9641903049c496aad7604692f0d38e30f2059b5c644c12b1c17e1248c99471631a4564ad7c1001568c2b1b1c2a32e19c6d8054142970c149c3861aed190a70f5270c8156c16a910898e258556331d33 (by decide +kernel)) (k2 6 9 28 0x2d63bd6656fd1306b1501b176413648cbe86f01ab6c84806d052aa074ce940537b20d30438644cb1cad06585229e144a7800c98bb265924e19412c19018bc44e9a8c00e998253a0964a5d10392522161b488cb8952496d48ef85c1032c9954fa47231740a477b1c64c580a5b0567ad36864d4b1a2d69b601809cb6d850ab222cd00e56219a86a312910b0e6e3d1af554c7a906acf3320ac12469bbf138825a74ac5b4020561ee340967a490917bd5d6e2511005406a78b93338b525ed00a43bf8882706b911cc5469e26c405e1177280178418ab2d0d31fc46481b469aadb944f9a25155b5029996658b4fa86975d3bd09c562b74883a8ab2d58fac52b4ae556aa2ab2674d92071278c1a84260562b70fda856a583444d003d5b5c01879932b510859a0899ed0574ccf6cb20ee048b42b59955a4f0e0c877f14572b4c634c58d05500d3c132c8a4eebe1aedd39afd3d408659e8425ed1368d1e8c875f6a497427e8aab27eb5cec79521321a34f475b41c8d2c9a10eb82b1f550c1a5d7058355674055679916d62c18ccc132421086350d337ca609571c095126d033d1ba4c402b2b465f01bd0992b4b212026d6155457b40dae392c5c1835906a81b734da00d6b803aed8ac49dc320d0310197240ae4eb4835a06a2103bae99ab3 (by decide +kernel))))) (s 110 (s 124 (k2 6 8 19 0x8b8b0554ec190d02d37e26a1902de2f06503698bb00136850d5814c9ed4019910f1441938a7699f3435d83dba049344c01f0d0aebb205a0b4c6ebc5a3c31313a8f96424b481aadd6aed451c01bec01dd7503189ce147c11c2e713e93113864945a8668405da99110f86b578744e716802eab2727a42d68788dbea6e4cd1b6f94596840347475052f8b44213a716868ca199b311ab9baee736105aef939be370d83580d9a0028c9d37c0a0035f0d142116da320125a4d55a49048280193a5ce84fa3941635d8eb2d4821169bc0b87105961c90b5c9de401889f2fa5d1361216017e1056311ab3 (by decide +kernel)) (s 129 (k2 6 9 27 0x64fe9cae44aa6d552722a6ac67364ed46aa22cd54d29af54a6536829e527c2372062445a234501b42cd2091e82b14f83e3306a4ec48a9a6a10eeb3024ca020960e90534c0d2cc2e005a0b1eab865a4723a70c2f5a74c3312ba19b55157544d212786a6231f282923216e94b0350a64b5a16239bbd8c0becf1d6dcb0b4a35998cb0dcd2689324847c391d0d72d7bd26a8904334eb431624ba3e78fa38d169704ee10982a08140c69f18e0c92058a06702e09109a00aee85449740c42a5a85c04884e031624a91e0cd50f4945a6acb844e0aa43418893655a74b78ed4802879254391953f513953e8648515a46a50c2817554db679857494d074a0541270ba10adf40ba7668056d549138cde78844c3bc29c72200b10c2572c67716928a029e21844b035824481c098dc851ab1d00e886c9a188e46246cf337424b4264f1e82f04c8e93273e556aa0a60c46099c30602d018e5b9b4642cc4f8934eb21e0d4a24d5043d2360031ad2062b5b9e018036b96d03233b922d3be8a03970c0057159e5bba8b1e8aeda1498d4591f2c10d68001823458a00f48b7731e9194331db008183ad5f5e218202cde9408c186b7d40653bc8445094126512a18318b21ee1208ca08a1eac1d219b8c0b (by decide +kernel)) (k2 6 8 22 0x224482452702952548aba02f49c0d23e792666114603600e10c5a1da87b0104470a9465500c2a18510a1a2386058d2e59680e6989a998ce8b3459ab4386c2a7d4d279b63053ada3a72d8c7320d9a2a17e342655dc2bdd74103fb4a280712c59fc980a70a583e741699e5e8d98d5682182226d801c4062aab19092a96ba3dac123974b054c54f86c32ba38d69e9034a0341b31255056d0b1a90892f4c0a9a131e7ea24362b30409540aa959833 (by decide +kernel)))) (s 94 (k2 6 9 22 0x1a921c7c9683a2ae6ca104652368b010a1846de28a8d4caf484d523a666226c53010c5048c5be88428f0b90a9976aca9a6d823915024c69ab7930492801ab803bdb0b7884a22c56d29086498c74345923e5aefa49e2869e1946b9d18e189b747759a7430c233cf049650b679e269b41467823d08a2c5705d62b8203d3032f232a74cc3908d08004da617204b0dc21d0f6973428faa470ced4ca65e4654d69d56e1d406b560c04db9522f756ac196404f5249a0510f3628f5ae2ceab22a60c65f19cb2060d290d9e663983c410308964c4e33182d2064f4c6587cb00c122f391bcd00f464358831c68a67890a65931490f923125d66b5ca1727aaa2d6179704947e21a1b018836a689b635009c78aad7220d791033f1ffc54f5196d001005004368a40270ccd98a6785c33e941411c19424f8d443150653336587501c2668673200360d3862e4c80797501363d09340d34b86581ac86c1218f51c0047ea1a11dd764cb2ccb262e3d336c2241008d400bc3282621271b5d914c56c6a1ed32162e6c634dad56990306835836055eaaac1945350d3251cd262c36ed589180a66db6c08da3e60d963421dd749a5527b0aaf9e101f31203a514d4bbc494cea968236e9a4f4327b0e9caa8a9ebc28eac2201a6846cc522c9c957eb869167a4433dbd424b1a78b138a0d9206be1bc426da560c8c3850bf18c5b4d2ba4171093a8d837d5170c834dd6f2237a6085f2448e5b494aa60641167911cba2140d16356b4ca9a13 (by decide +kernel)) (s 98 (k2 6 9 24 0x18a2089ea677202edc827a40c16f03d4922875c6285b2c6005c06b718216a1c659a18a443cdf3ab8865fc82a190b215e212c1345c9a025b9c01915605bd1698d3ab10b0e86a38140b77d532585f068686c323afc65484f97ce550a94abd646cec639124936b48445660a135017512367924258400dbc2e801436a126c430eb406926f1054b900542209694aa47ae2370480093c8867432a1f2dc28afe192d6928b45d78bfcba02eaa6582569620b4552395bedaba5a496aceab15a53d2e451951091c6e9d16504acd164aefb7c54848149058c121b3427e3701b012185129622956ad38d15aa92740392dea95c01295c989d836416547950b7aa91310e29502d282198c1203b97c06f95515a51d6cef45599605d33854489209ab62b488c68b8656b4dfc12ec4a10494dfc310d7f04600c88789a49d663d7c2f0c9893a02e00c38cabcdb648402c187388d46c71b8658167b6723459005930945a005ac099564451b6434bc82223f014862351b64859b32ae8075b2a74840a217e5cdf74320b053e43dbd66ba1e2d804967b6b99071ae4c905993a5198b05b9ec63dd3208e9688d00bc36772f86402775b35686c72421669ba116844c01d799aecbdcb31d372eb49631ad59d93 (by decide +kernel)) (s 90 (k2 6 9 21 0x11350aa204586421c980950704c0a2af8b2595ea31e9c001404638cc64ea08c6938a00170cabaac6952a0d98f16c41c6a72bd915a15c10177bd0157d8ece5002b3aed02abe818d0497d9e3f0096b4c184abb76f762d28889443608c0bb9f2a21d8a4a2a3c8db25a7d305767a02dcd59caa50ca01b32a4d66b7c3334944a464c73c556f22d349828812b4619536db85fb686004b48bb4aba983367aac0886c2075000592d00b816630da35eaa475bb4d236614b4fcdae50fce04c0aa06368385a3e29382e6bb4a71294752fcae0039745e205c968e0cba51624bc94df04818a30808c068d9eadd18bc86805b50420c49c2c0f18018a25743b26b3075a475fe166ea4d24b28c942261f18ac697511707c223118ff924599b9e91a986d321da748278158d002b1c2ae00a9e6169605facdf245e22d921d3802c49fe5269b3a5a24018d775d3334e73a869619874606002d38ec4bccf38f3a8e00bad2e035c8a9a4159b1e680263cdb1b120127258ed0e236742d11c02d269b3623a9d3334591b0d4d834f49926c1aeeb35da92a24a1b2a8a82cba127e379a2008142baa222a85015960019e25494ab00393032682a016c4fc8b1c70d2fa4c402a5a0c5600329a0556080614e2e209e1d7a415dd70a8464e1a80341b71622b83a513de8818646c5600d17590dd0e0001624e99a13 (by decide +kernel)) (k2 6 9 22 0x35a144c92414dc157be90abc99944e7fa8d77e75592b004d764c52852421046cb2edc9493101b18a4b71a549e5d1b3c60ce5e04c55561d4910dc0071b34ae654a6684fb3856faab69185a6d14decb6a870812d4d30d36624eae5b3f8fa05311882f2122130e30d02a6f6456e0d9c5bd978e48e5314cf861c04e8249a1a39473c18022672dd0b72670c38b475ed6dc9cf8e251eac785012d55e90c482288e600680c80a02f0c1b900c3d70c408b2e5347402f1635dac4e92ec31ed74cfc6c72eb1f1899bb97178b2025659321da930ce00aa4417e6ab01372ead749b5a00a682a101bb30b2c980abfc0474f144432652daaceca4b56d373b1d23a67d41ca1ded8e1d00808bb518600b0b79bb5057bd426570afe0091631db44842c0218e380525aadaea0f4d4ddc0a99d9169d5627 (by decide +kernel))))))))) (s 110 (s 140 (l0 0 (by decide +kernel)) (s 124 (s 131 (s 88 (k2 6 8 22 0x2cd1263debc0de9c4ae934692847aaf02fd78eee159a18be182c90f8b358bd48d412e9887ddf8036c84d003c702524c428d92c154107cf2b51c214b262e03fd023e5b34653cb4f0a232082007692ac9ce20a657b912713734aea48a4acdc6e10e8f4bdde86272c58587bad349201156c89584342c1508147861c493d1ab24329cbd0410e090901ac074cfa6b1f749cf4f8c60800c50442c56e1097f041d5d28f0e647ab4970c8f4f47094c527c15aa33269eac52f52fcf1758c8e77141d273a73ac229372eb8adf314128f18c226ac10e06b05e1ee741f33905e1698d3 (by decide +kernel)) (k2 6 9 23 0x469867ba2d1c8e359842c293b3d8198266316822dd4b472c52cca638e19d2deac18cd1e595dc0a5e9ad12f820d08b32d22d63010a53c805d2e8eb1ac46ef3c5be5a27085d02895c8fbdce24379ac1a035abe11139c3b5c2c034fd529736cf3e2d6538ec609f7323bd79f422a4af3041105a383eff4b191138d93af5ea38f22094d6b9274c69a4d9aca2720ad70656b5e2108b8acb0757ebe8c0e328ebdca1089c257b6256c58d6ace288bb3d9a0890867e3fe785862822aa538226280dae4e060eb45a8c623bdcb41125249bd5a7c437e1693bd88b5f136d3a2100925c9995606935cc644c372a4ac8736e64b06f4de88639d12000a59391e9ebc2749c962c8e8f4b5cabd7b1a0087422e4914e6bea217a985927e4f424e25a29272cfa08b2a16d394fc7a5ae29e0310aa31e70b679625617070bc54bd198e54cde385a823d4e50884b575e0b2a26e0727a5d24bb1b2d93cc28ff204f4625a4ae57aa39e4e5a0552b8270ceb4491f37cb0b9c5044b58b6cc931473871069a0dba051cad905043e71657eb7cfe2b07c508567fad4acb9c00714cb3b4e22863dc9c44535e006f8d266106fd106ed3b25a0174b3f05045e356ca993cf19c511ce4b49b05c5837daf5e239f42229b241a7bb598f5c5ca811f06b971989544e2bdcc5e564371a347265603ee8972633059de86805ef6f5393070d465716245a7698e665ce0109b9353e4147aec6f1722e84724679387a41215469475be6080388e168e47ac00ad0ebe1ad0d623 (by decide +kernel))) (s 101 (k2 6 9 21 0x25be4e3e92918dc3f47f95a93df827060b2041602782b5e95cf24a013aaaf69371c8d4e3ad3454af198d02721708f7509d12fc56689720a28e54e8b9c326403e6694a02063929382665733701d092ce64f55af2b40139e1ba335e2f9f250a7cd1814133c330c699702cf0b445b56f401a675aa2ba411abc11492909158e4b9aac9ac1982bc99b5c8292a222f6e15b5b93a6f11f20a5983f4890a6dd300b4ecf95690124146aead00cca225af724459021df8329b94435188c1f15c4666a96012012f3f5ccaf3084980899ecb618c32f5da5c6f412ee6ed653718904f23a20f4018b381d97ca67dced09347926bea854413c1138dd124d49ac48e21608c489a43c644ab7870cdabe1aec9211702aec104b6a79e4844ad002cb280a4b46d9deb28c5978ceb34dde04e1e96bc425c9d96510c56f568f0ebe50cf296988d96af04824c402387a0271ab47bc44d20d21857e146e56e364880908842e4ef3e35111c0fe8211650410f25d60381d33 (by decide +kernel)) (s 91 (k2 6 9 23 0x352b57c138d1f7c069ae1f71609fcb326959e96d9e6b96f9a500ea6bc9a9ebe4b58d00e16aa8ceec76d1cd4a772bbad700abae4b474c401097a38689d0036889ec3aaee65e646f80051922392008c69a240bc61296004f9d506879ba311565e0b7062d3f0771126a148b04011ca956321df35250042285495d6c2428126989b9116358012c3274e7421904845250de54f815c5da9845a725aeca110d6995af2233b37cea7e603a9a10ba605c6a4ad711210469cb1d9775c36069d3b65a53245c48c86b70c58b734e29d700c9889c9ab53e19392d1d06b1a62348f116081a49a8619271326435f0e86fb3a908e5b5db46f692f712603a604b4e77e192481682dea3e7248d5edf84533448839c89092565d270623ca6908689673082888a6d5eb2eae9c227074a36482b4be27f445cb2b9d2d635d8e0b84a660b127e4916569a0496fe20ac18a14849a72124a2708a486b81ec026cc9013908c69f572b9e5480081cd764c87c01c5a24849c86b84db7460108e1448896bb2c86b9ec7a34ea5bf882a041609ad1c0e42305ae34415f257c5f17865a105b92db25a108480439a721ac031795ce429c877f0e2567382422950a2282c8737f50322c9c9dff4aa1d179f5708194db2c2c3f108d0b (by decide +kernel)) (s 126 (k2 6 9 23 0xe6a51013a7109a80ae70012c9a9c8ca53c1912a299f30b396108e825d5f67f8a5800a57f805d9bdae6ad0b13a3373e717a7cf8ae842c7a3e2d0d1d269459011f88dba53466e45e319f1a46ac40ded932410080aa04783029a2909765dedc137af01165d17964aa0118f5d28a0eb4b7035f6429e0a7e44fc8a70452c53045044e68923d0bb2ec92e9dc0522cc4d0b8b442080423cafd61bad25451e80814e82b03538b0af894422974e324b898a42c6a011177a206389bb41a222d533f6ccda20ac64f1d805f84aca12e06852575623d25a6e366f525e18c6cf7e283a9aea1ac5ba8cc2dcdf058145ccc1d29ce6dd2af7558d6bfaad0d78902c53a4d1f853b2a6b89b60b9c5339a7dc68a2992c3a59310d10c4663609e0bb8104a6f26271490b82f46a10901412c10fe49396186054e886274e1320be2c0a4235c4d4511f29ae741283e89a342ac771757804794d25a7c3f5af5d29a7bb08b3851a4022206dfe29e14ecf2320d014841629024a253a8519308e837f560299f0ccb (by decide +kernel)) (s 136 (k2 6 9 18 0x149b9be2886994c4a4b595634d1615d6525bc88418908c7058bc594c42ac2348780459c4c4658316b28c7a4ce86699138a36bb312ebb47cb389eb0bcc8bddc68443566f128d263101d29d50415e85e7c301a17af7aac935e8e95587855b4221c2f8122ac45cf995b9b3f08f815e10809c7966b62a4ab64331c0e132310653925945ace8403699e1718d1ab820cb1751112969c38668962aa2d26d4614eb1d84c5e315b03471f03e165cfe0ef7e6d6947b673a3f0947c554aba615d5b93a2cde1884889629663341131a497047b6084401c38a6991af0cb3ed0b87dc88c44373bed24957080596dadc533e221a55abb0f6e211168594c92b2cf6f01e2d55e25b65248c3a1a71ce178a065629e2f190cf6a6d3e615337699cc63b3c1f36a181425817b52e053b2bb78c4f9c52399505f510de3e38f5d443638e3e1c05a623 (by decide +kernel)) (k2 6 9 22 0x25b8a346343330f4a92f494b86c126a0450d355a4b127553354b31382a449cb7dcd2c63e1a11f436dc6050914b0b05da7db80b963d1d588d522e1032c9905d2d0024d29a4581c7169a6dba350508d22626da29a2e1934818ab4074ce336369a8a582d973519e4ba5ae09b616ad8148a000660f9e34b16ce211d73266568b4682c82cf6ede2422713a80294160f4b1058344e2306b81ae403b18fcbf0a26e541ec624520cdd835972a90ca667465866052d6aea4558681606218b09b87dbe16f7fa0885839298463fc69b496f886e53b2e5734801565e0d10deaeb50c3af0024f5e615d1e84664f94a6d0d40e99fadd3de89b166b07b42f862d04d50c5c28d311a706856b32cb191e86a066505c2d8f255c0cc22f1c535e9178436e8bc62c1c5b4f4231a3209b57bcaa9c43503cac86034289cd2433e8a7db30013460d86213534ad1b87b1f0c4469e04dad4f41cdaa19705ba594b34d0d6204bd68290c989464cc62c56b51c0b71fd54323e04d21c50060b0ce99f0eebb2 (by decide +kernel))))))) (s 94 (k2 6 9 21 0x79b4913098f51f8b50245e1480f422cb01091a6fb70acb068a6350081b689808b855a1a0520885e447bedcafc69593eda60d2ca08031043bac36b100b491e068152bc23c4423db9821834be7908db3554575250cb2ecad35be03574314b33030dba61b74c58508ba58155d3056282a95a3e4a74211c96d4b23664a80425380a25bdfd8e363910fc917296fd245f0c21881aa09c04c993086a23c982d64420a335604b03f28a4e673c490c2011815683ad3543129d979b4d897bab116bc928d58885a2aacae0a2984dd2410420f982080ac26c51a9a4942b04c610c066c850225e220828890ce2bca99a66a9843168462d50535739b7d4ce23f203d130074315aac55a7170d0eeb4c1640312ee4568026f1008aa1143a9cc910d188e05a005188c15a392de5cb4b910f4acf71655aa9073924ac69a660942f88c0a6a5532807ee794e486d055081a51a9e8330cc128c11a1605f2d0f2a64394b401f72172fae011c1b1285c82c29562c894c51f839ad9b4b327955bd0d3b2a6057a0c4ab68552d34a488989fbe500f968994f44aeb421ce62aaa4bd40abb55eaab245e9e5644397e11612d30a28e060b95b1e9a58c5af205f925865185c7a715514ef25d22e5e5a66e8a71724b1a7090e00dac5f1958cb65aef28a7b9124a6c5b2d7e6a7cb0a28e130992c48d94cd2b7552ea7922940885591847d9373d4888c7102294cb272aa4a25a090e61422fd589416b44128ae8b4c06d5953 (by decide +kernel)) (s 99 (k2 6 9 22 0xf3609b4e4fc2380f279aa4f53460e4bc1241d64e8bc3119b4a726f220d2f0eb7a3937a3678d69696a61047452c39531dab5e209da61c9003a025f991ca6cd3573cd2254a9bd784472fb584764914d9e0b087a168393a411c9408ea0684b42d0c690aa7a3d511d984959b3418291168bcd14046f93031fe2ea4b44b0050470b5a2535654c8b3dba3c2511ee52461c86992724ab23620e080be5621d2d2a85294f06314d3199430a6bc2511655c95b6af7729202c8b010e32e4f49a8d62d135c5828ae301760840573a460c422643a86329bf5c0bc212a9405bcd711784b34722f7ca4d10d2b19a6a28524a2d322dc6a99e1285ebc01a5a42a10e164a0d69c25647b4dd22e1d61f3c4a4202cf2dce3cc9348422aa5a6cb50d5e9caab0aa1c6d4a68d69f0d17e2151c46e820d35e1c2d0b3c98f0646f80a666510da85925a123324b54c42313f0e680219b10a8645d93ab1e5c6e597d301b208250b5e538d93c829a4af55aa21b06b29c53c9a21f8de6a89e6150be11007b7ba4a3cb0f21906325000a429ac8bc582517c1c9a235cab172cf18e13c008354704a29c857413e0846905af1b935a4305c0850cd9a2eb5711ede51e6971468575c5a647f78362130ba0504d4231d96a95017ce469c970b9581623 (by decide +kernel)) (s 79 (k2 6 8 17 0x22ef0a6dd11f54d3c988b62b7a080ade38c2cd4a7496f31ba12c5091594f581704bc7a44a622542846f1c28e1458a3cb01577621c4382045b174a8041af94969040b3c71b4ef209c02e24814b11649605a3bdc488ba66990a0e4902ba87320458029b80e9c5550c9202ca7a55dc53108745a85c3f29297fadf233c2d314e839817158a704908c69d66a8e92cba11c979aa1c8f54c0a6c132c0d9a371345cf72a85c1a2963b4c6c37f236553905814c526cd18520d96f90b25729c9ef4847208c8b01a64d0c14f225a76691083b6ab10b4c3344b40a2e065e6f910ce8321455b4b4553956be576f29649551d3920f0b4db8d763a4e794b1064a43a66536882929817c3 (by decide +kernel)) (s 129 (k2 6 9 23 0xf294822010841436624296ae5dcba32051abd28221042d150d9a4e93a2a9af7a310b86c86208a8414ebc23d1c397daa17415c914dbad2609239d0690397da1190db2de0b2ea07e354ad3921904458645393ce8ba45992954bca24e206245400a85c4b39e62cc12e544670a05273b341a8f5e584dad233dd1d273864376bc3702a2b1cef380542459c0d56f0aec2dd9823b1acac4d0785e35362a002778504685b5c4d9a1e488218051d6e441d970a0a3e01d78353a8679638b9e30ad96df794b37cdfe4104ccf1c2eb3602c5db820b863c1b24b21e2ccf283b904157442051159b099816094e0b0129c1618d861f24de024c85c4e25386d35f9358d56d6a6a31731378138d221932780b0b4cbbd1e8930d0b3739e4a993379c026a80bde8fc622ee4381a2d7e6f1410468e5cc6846808b (by decide +kernel)) (s 74 (k2 6 9 23 0x52d3a40108a6ce1ad1cd9a9e4d0abd0de1930468d1a10df344922d67000a9506b261b34da9b50bb6cec1a5a49884230aa1916f3636f96103815b58e0edb082165bcd2014210b44588b87e0f8777dc22635e23d459c32143ca02e55b85c82725dae3cad0844455d76ad766113d386cb945ddf89cde6e4d54223eca2b882a86d9c26652f062f450260eda0742283f06a490298485d91b334eaddab7db029be9225a05513d70d098617bb60aef6892da0e6151057728605a9629d0d7c2ed770ea8e078d631888a55b8078d552af31113ad0e06f4e5224908f4450b3363ad080f424dc40a10391195c563069b658946c1ec8d98513169369d1b317a84cc2c0be57262146795ac526050880b0a1085865b92c3679356b810e4d5b43d26265b24a02cc8becb50885b866aad9828889987585f8d0aa01cc0b81a44f49ac3dab8546d7a5a3235303af0cb6da5c403de83b58156e22d0100b6da445d0d69f0c4ba5c40834f44a6bdd98471205de2e700d15183571419c239309a23d5b6f80f09a84d20d3912990ecbace0aa8024eab5442dd8106adc88cf0b88c16e23a19b032d7bb24908e4c1e935145c5a706c1fed0becf48460a414e4db255d699e7b8231a7c9b51fc2dc3903728ae536615ebe421cf4ada6cde813e492a2026d55e44157481813510c4217e3 (by decide +kernel)) (k2 6 8 21 0x2e4850821a6958e4269b88d34a4d212d35e358be78be4282213c11b931db69aeac7493935e8a304605aa6cfa054b7d1503448924e454a10a15a4762d309ac53c424c53a6882720755b4d73a162e08a51a149a3908b43138f49c360d995aa22e1b7189cbc2c7090571fa34ab8542242d16b8ba0a0296616c3c3aa8ca8ae2f0c5b2489a5452deb8c41555e287881552d3c650d3818284b4a03ba6d92daf85de2d0d70563d2665f0c22093516804a71a1a456ea6c00c2eb48f4ae1004a8c30f445aaa5a6c5c3a9b3c3602a862f8527e83440d5bcb2160538496f9f0c4cce17415558172af2a82a87033ad4b (by decide +kernel))))))))) (s 126 (s 74 (s 95 (k2 6 7 16 0x1aac5808793a689e7cb2d76d159288e7042a14239f019dcbe3f3c995e4d82aa0bdf9940ca18a832c87982432056322c0b40887056e6c804dc4e1714b1647188e3c0b900dc02a392eb1c35055a2fc3e3718967f25f146a7c8458abf67925066f845d294071b259bd9349af2f105f2df045bc92940f86cf8683 (by decide +kernel)) (k2 6 9 26 0x149aa15bbea9062a0dd19d42a0de2a83713b588e0181c8a65c1560e099c382f3204ec8a31f2c665728839ca02414412df6f861e403339584e2b8240019e7107574cf136c83c0655d78120e50e1294ce090520a2bdb0998494f49ca9aa3adbe494bbeaad8c4241c41f085bc04bc50cd9eed0e310094483cf9942414f0a44be189d489a6e5c6e070898526b43b884f56646ff16caa9af6550e883882d8286aed598091dd7c518cfc028e44b501cf8603d3e7914d0f9bb4ea81f06913e20d470f554072d9d5055424c4b0c028890e7d39adc0036634ca9e6b66ab412976dbe2126b99118b505e535a520dc010008d018342895457dbc94484d5e1a6057dd4a015788a9995326356596a7a5d4d25002e28fb2053c2a107cb8014984eda20277268456a14fc835690a372f8a41c419b3a4854d28f86ab7d29c7043b45a04c4708c00bca1e502140e312308b2de359571cd13432a382c0e053c2117bd10d981b8255357ba13c130d84583a9b10d6f822f2d4955b8fc1220aa3d8eaf814fca6b0243c65c614d28f3a25c84f1747c4e0b2d2358d20690f159265555307870a4cccf949f1e4140261bce121ce38bcd73e02914b255028b02834dc0e5fbe150d5e781bc89d51c0526ba48b3c5510f2d801096d582bf70a2d270697cb6095a87302228a791c3001ea683f2c59352c4aac26e27073b35e6b021ec4596b2571a82aecb (by decide +kernel))) (s 94 (k2 6 7 20 0x53a2a551b0a942a7c4777671307a2aae6b34aac94214d1a6a88ef146ac39aad6bcabfbd5091b0b83482fcaf20474c195e0e98024a9a8d69558ae7a49de79928966cb3cb9744a3dbe208379b01255a5167294885d1b129471ccd68720bc09164d98d341832b36128c4a166dd0596462ca02a2271694f2ac1844c59a25102220ccb (by decide +kernel)) (s 78 (k2 6 8 22 0x196d2d2253248d7c7256d159f8c8e50566920f71b34cab5e7a5c14f0c90f25efa5c373a436493627e57bbd2570d23a0afc21395a0462512f1669566afb6ad230d96483e800c54259139810abc49b02875639ad56aad8a68354bc095d0d855c73c929886b486ad2b26bf991098bdc841fc2b6c66df332897484d72df0d32105f0a674106d960abd40afd221c239a92cde1d5e04b4a0205683ccb6d7620020717ba8dc41eacba0333ca33b8147c80d251837b28a2d27387a72ac6c2380b499642455ba4fc0be89d5a509473f2a1f9340642d7e504acd9a0c8b (by decide +kernel)) (k2 6 9 29 0x25ba46560c86c2a17189448459d0a2314f425677967ea4cbaac06d04262617123e59516053ef2d4a3b3c5a1359b646c53c4a0be032d79957336af7a233c41e0138941407c70d56d84aea3663982e044aac40cb9ac0681210b1a888b3789d29caad95179b1232fc521236052cf32f24aaad06f37aa88240e7125e793604de06b629853aad359173b4cf828e3119947fa5562bc39941a11106ae1e5a4a028eac945b9f1751c50444eec454d13cd563f0298a49a879b14c73430e6798eed4b164e1ee7c690d847be2a6c1b229910726c2bc82150e0b3ca5352c5b3c657e7c4932baac9d51b08ba4e70b89df2802f188fca3a51ad7e23a5c178fc21dd8c88a0cb9af126c4a0a5132801180d846597c15676b0b3e86ab6398004c1656240465d914b849f038fc22ca424c483db87b548286cfd72b2cd27c29091d744b5121b1590792890d9549c8a7e26b55608c2aecbb1ee515e04d42529ee70d19e51cc87b04ac3659d888cf20b0aff220b37861450658a8b238650956554d6c29304d59308b41ad60c (by decide +kernel))))) (s 125 (s 94 (k2 6 9 22 0x3cc8b24ae000694e4e0124acbf72283985212f1a6752b58885831591d7a625738bc9a99ac974b23b295664149200abad4462616a3a491136c84a28d180358432459759d004a61851e515c2a9d06f47b50284ae72645581635a94241a604909e00837807a621d2d631c9088604558ae7a57438509a29ee65233c50ba76490d3f281816652b85858fca9285b2c62de04763334166625d703024a3a51c105729899943c68f24a8af72ccc629f64760712ac868ab3664b5c941924e8364e05645e7694a93c578a01100d4d1800b8af869e2b2dab8a7a62649b4a37a0701d01792c8c74053c515858038fc36506a01284aeeba6626e9b8d492a6500a2ad321716b25506383be7e825e2cb8869941925ac4839b90a99288636af36d31471256a5953 (by decide +kernel)) (s 134 (k2 6 9 26 0x75d25a1a711771266204ae1846a1572d4811811ccbc8e0382cbe0edde1b2cba666401b1196f8a8408f6143d4d8e9a27039952543c1b70a1a7bb69844b236e540a51c0fd3a3c4242844c1658b0c8a28855dab84850ab8110de693c48faad82595cbad1441ca4d1332e840e83834c9690161532e0070d47ce83c8b1d384ccee98b5c850cf2a3530271a43d162551109e3832e87036e9e9e93a65e409a9e97404a9b0d921c254a166ee255505854de8d451ad70cc6590e590ef22309ce24a6bd08b8646c04b872b2211b0bb90f7c8945154c6b81c6a6b46798d852de2a0e4f46095a0e1c33bae9b7ae350b143e54f24fc2adb55cd2231ab79870682b63877ec12964e1ae569c93204b45ce1ef28655d4d41db5e9a9c839bc7a057815c2c6689a5320fe0d9c8d23e0ee543d218ea68524a986c72a9a8cc6181635695c38cda320d38980a3bf47064c01ce08abb0de230ebc53625430529414367a749907a18ec9c355ba28f64c19b5283ba3204905286f38569c801b32ac6b (by decide +kernel)) (k2 6 9 23 0x4932c85884c470b5aad4a2d04c4250623a06d66402a28cc75990f4321b098a12b2a3503d43a856842a5e1138ba67a408a9c0d6ed004a4861472a0145724d48312f4265de153484508232fc5c96641b50d1084c50c34ad172f2490a927af076ef25874dbf428364931684d551bdf08a8054cf1363278e94fc1a281619720c4c722a4974c4192d124ae8c003425a54262ad616b84adf150840c59b92e7d843a97cfa2c7797b5d542134c0b99038f461c3e50a41a128663651a1ad006cf25005ca9f0b2699a6ecafc0a017d22a60172426814e1fa6696fb0969468a2e043676bdc6eef41c7a396aa305801f864f272027434219f8a4665c31108b41b518c4a3cb08c9237e20d2650c56c955968d9a563591749b6d5d8d92ad434cf2096b0390d6f461c73a351a7a0fe61c76223312c4025a6a0b3a1bf2c8f23474f451a10c66ae485c128b4fc03cd4d42ba1d91b299e2c5ee48301abd78f22d05390d70e32fcf0c386f3d49925286d495d4d72621b2c86ac99ada0d5c5c33 (by decide +kernel)))) (k2 6 9 22 0x3276f3292b24af39a66f2b9024bc8a8346210c1b3c18e9707cca925d69560aab6cd1c2f712ae3728a8967a5656f3e0c9f9be0ab39698cb81d101a62ac966153be6108b4a6cb30aacb366a59ad2ab00c56632b6d134b8632d366ddcbc417166508b5c1295b9514b2912ac4a132df0951772b0ec427e52a09c24ba666b82575412f88c06288a6ab33d004cb39cd00dd09b17246cc8b1aff2c4d09524296a589e75333c09338a08b6cab38581a82d48552843fb49d6d482550d3ebe4e32c914d6a580b2479d51212c290d6acecbbaca9cb70f8ecba22e094a46cdd52836e8c61b74a58da564d6d9526638d09923a93882f8665c330db25c435e0413f2c213506608195186468256028420b7e59530a9b943052e4848292a60a80b4c559484721a694401695197234809311529f65c30d98f3 (by decide +kernel))))))))),
   (s 129 (s 130 (s 96 (k3 6 9 24 0x232732497918805d2804dc62ac1538142a71e8c3231bb53cb66b03904cf255f25b6936be609e65492968cfa097434eba90eb525aa42792c92eab2002a733049516a4b89b01a70cec22bd75793c1aed2d2479c185423cf4a2eb1fa4d0caeb4b5aca2261ccc8b73259146902d6124a780505584d28186609e229c92ad79fc0e67ce96c9230045189d2b5e452d4424380943b0c4530862f4d4b452425c7eeb3cc8cab1a61974db16b694a6975a5d8dc98a9d4911090062b05434f1664a50b2038636c090712b826890e157a38cc644b79c30aa44128440145e54712f8cd800838270922ca1285126c241570a5072cfa0a801902897e3c42894c1280343244b4e71765e4d5035fc1538877b2c1281bd695899b749ca3e39e0398a4e9a81859a458ead825e49b0eaf7d8eaf020d0bd581ae41dc249610363a609e560a2c4752e4768910864d5c8d737d9685be026796d1170512cc8a8e95a118309644212e21a5d196971b789eb71a34b1cfc5e6d1176201824d8fcda5a410c8abf19a6c1532b4a06ff18090abf04962d26252cb480e4b451654d52d320228644daff724f50362857d91506989033c6c6911ece1364e481a024c84cf07b60e1c7e1527097739bec94b25886609ca90b4d12441a28c77673528841a7100fa90663 (by decide +kernel)) (s 116 (k3 6 7 18 0x35b440cf60cdda7bc82404af944a2c9a4905258340641128a912a7a615aa8c3222ffc0e282a0ad5a675481a6e4c57c09104941286434235ea3a0cad0850ea367e2965840ebab79542309b2309e0886dd07a50434a91104a7ba0c18308b (by decide +kernel)) (s 101 (k3 6 8 17 0x42d5d28c252c56488bce2b29269b67d0f4347274af4d462f2ee8cf45b6d922a025d2d108281989332e4aec8534b2004da031508aa2824a322782658c18658b6b87c4a6345ad142b0b19428577343b3da208095d14896431e2ca060ccc53122658c4763dc2680a91aab4845a051b1722334c8d08993cc93842a108387395415a46355d0248422e9093c60140cc8b (by decide +kernel)) (k3 6 9 25 0x236880a42d3a6d808cb1e28cdb242755031889628c16c4ad84a1adca7af8b0af6211954d19a43da31584489352f0cabb694d2f163ee56a6ac6f80e6861f25ebcad280c1179ea1271e648c34e8f190f1466134841167ceeb151edd42dd796028673e60025965fa2369822e3699daa0ff930dc918508609d06429b24a41d682865a5d85cb50d018446361ae6c89cc0f597d1f20c912b59d08c5839d72559a118658d106cb02874dc9190c946962ca695499f98a7039045f8f1ea23d8a1a45f247b796704894d56138230622a31696432391082423d8116909a59aa869a308b31dd644fd3450980a1118271e8e4c5b964b375cf179e5faa237b9412b58a50c34dde1252006cd68b5dcdd272eb7bf2fb096d2f200b75a18d03161367be930a063ca881681d230c511b315ba32c25019bace4623b829543ada366ca6c6a3adafe01245c7f0979906c6a0e40c882cdd42b7269b5d22cdb80472e6483219672fdcc886eb21a935ce918da00fc8082c60a2dd8583045a6d5209356ab3a329c8d348e988ca28c9a2d76c5086e4d12c700742c0a120d1888907aa24902b14460558c68656921f96a364ad3d2405182023c3c542a8c9b9b476f0378427ba022cc0adf7da9a1078ee58c468aa1489c91671cc800a0c9084361948a6561e94a8305a291d50645d97ea04259e291e7c9e9690c8a2012218a4458d2b6531143cb1761860ccab (by decide +kernel))))) (s 116 (k3 6 9 23 0x12f508c1a9480fd429eae842a32ed6eb126a9908e26aa1810a418741e772e305295a91717244a95600a010e3354d5eb54a2aa2a118a4cb8ab854400bc14312f5283985414f12f8e35c9434195e3362e54885de3cfa3a092006790565413656bd1b3546988a4808294411b66fb07068450f4b2a6cd11293b4808c1815e291e8599688f720f4ee4ed1a09c782c0af97c8e804032ab0299194844a402bb025f16b5f28305855692aa18d6a8934b882494050e755d295032e442d8e2c86854ae1089b112c2f20e34f402cf20c0122178b22fe949e66d6d3000886030a42f1ff42cc3b65f824e00443878fd4c3289843630c896b3e6891e7c5a92fe70ea32f0ea1968cb085c290d4a52a242ef0694494e998d525c827ae38f0885941372a890a284daebe6c16254896e81769d299007944f088a55a33e88ba1ae40221d0d4669c2e44120a1a23a101706db44703ca1e715ae0a7e8dd84012d6070ab0a11a73 (by decide +kernel)) (s 95 (s 126 (k3 6 8 21 0x7e51459b435f5402b19a2c807c12609014258407dd0eda1bd34799c9a0b23aaeb29e159d931f61f0cb3cf1684149c41643cf69870afca62d109e3cb6a460a165846403e90253aca518e0580c86058244445e2a530bcb60f72af46195a030c9a95e6169d59d7069692ac07136a0653459cc43b53d3e9ea3a193326e7cb600b3c8a6a0e861590d56ba9cd4a772010c2bc0234870961ef96455c5a1013 (by decide +kernel)) (s 141 (k3 6 7 19 0x1aa1c0aabdc6830c200435bac618b38a0d03136db087644eadc5a59759161128f1123022b25103d192507702f4645219a4490611604c72ac6143183534824d1cab9722061f2076403bdba7b2304555e2123dc38c319aa38af22546bb9648917a58519759800dd0ac94bc1af42194512214afd640f7619178121e44bcb16869a81100b2f8b (by decide +kernel)) (k3 6 9 23 0xedafc46428086d231470e080a7a8eab0618716d350b4da4c52d6252cb472a347479abc42d2f691815e0d5a0232e8ecb76937b0a5653520c609320275b54d0d564145a327198deac064d49c80158256828794235056919600486361d6d33e182c716168b7b24fbcb0c825d4d5eb206a6ba9c9fae9e84325536858026f319d013a754d60d190cd338dbdda4e366b1a3a06d4184ee683065b2c8c8bf191335b0de40321cb890f02b42acbf32216e7341bd04252f0868d69f79e652f7b60086b283cc88c717ea8ce25eef0344404d0fc5cf8608c06111f301aa488c6e0e8185c952dd9ea3caa2b74e252f7583556fa4e4bdc036044cc7359e7a946ab43d8a14fca4b06801e4890bc1f75550a7dfeb3de089ab31ca105233654a023adce38c0bcb1aa6ad78ca048445d4c16e575486a223efe543d2ccbbaf46dd0100ac97b6590c4a3f7d6fe422b242e60f3468e55927086e9cc780981c443895d38040afd884a5dee41bd4b264c31835258847201752fb932ebaa9687085b3a9e098c1ab24bb742f4634ea947211039a7422608d0277415a333a3285e2de188c221178dbd492884ba6a3a5900c16f5600e34db2c2200c5a253f039814a41d345b3ac9f30553ba4a0e47885748139a8feb (by decide +kernel)))) (s 88 (s 131 (k3 6 7 19 0x179aa62b4aa5d7205980f369c1d434644a82204a6741e0132a425503bd1ed422d0c96c438518b91826afbac7d8e084402dac36a9584ce8c8964c46d8db62136af854e27759b4f8149a0263f4090eae94b74e0aa252e8c8f47564e124cca94639ea3a4a2d1d0a940d49ecb (by decide +kernel)) (s 141 (k3 6 7 16 0x1034c8f44319034e65c4a419eeea43c348f10e24ba520262f1789498196b5865481840894425f2c002165d999f4424166a79955e7ca20bc81440401b0d2e961280eaaba285300a02e819558b3b4c001aa2c8a0d3e2d46c358f02b6613e8342dc8944a7a5765b00804b481ed60a6456ea34e6103005f679ccbb4c1c186c50035279b4c1eebc12e2ecb (by decide +kernel)) (k3 6 9 24 0x3289083a60a7d5232a92c3cc9d8033a98884d71059c26c9b293690243aa25011a58adca9af186d32e2d5328489734631a6ad23da43481811572f4a60b7e0a2064103204f470913c7901803c7bd4320033068c6962cbe9b3c065d1666e026460247a6b4436cba17a4409602ea868ed01ad703c60cd6900f083e489e241a687ab2cf9f0eb6a15318f710068484016dfc5395e40026c36283cb2324f9c03268d26f063c5040936849c59126a0d725580b5adb6cd318f564b00042d3d0c8468939e460c15a8311a2461d960b4b37e4e894803cb20041c8c49b91eaa12605437da140631206005b439427e1964316d3d2c055d50f0055ccc654e1ba0a6ac1028d97ace1b05711ee6654104847e5aec33c41b12848b58adcaea100c0a735b40445160967ce19f24e8a8c100134d52b228d686a14e2f3599020464b4340ae080a32c9a4816f0a4d4b3c6f4e11675590d6af0c9d4a61d5971e409af1812a45badec1b9816935440ad92d9f18d2cbd50141351a3c5b69304585acd7438c1c11791b4a88e9016ff744508432d32034c933b164f54cbaaaa44102854c1e018258112f9ca847a6a680407262d0c6d93dacc70e041b834f2020cb5e1270480da94425104196b4318ad2a68ef264aa2b3010f606d81a599ebca5a034663c765913 (by decide +kernel)))) (s 81 (s 110 (k3 6 7 15 0xf9b1ca5fab122099513356e1507658faf639c174b2a2531a8dc89600f750e128cac38295aad0f039e8f4a946bae02275acae0620096eb1c2af8b354099da557840a064f8424655beb2a6b (by decide +kernel)) (s 100 (k3 6 8 18 0x2d4441236b17444b50799158205724ab70b0967a28a5f7d51500f56af738f30be8e9e4a4a3a194d9ae00bb1805088202bacf082767d03993c86c56efc7afab65a6028cabd1aa74e0088a500e98047072f339962c782a83098b78a3adc27d6a4e41ce085836cd38d2112529283c613400a4d575e00db21808706c51824a1a3c44b30e655d9a86283a61499a1411bc20dc4144bce19e4e854002383964b047124015b9b10282af8b (by decide +kernel)) (k3 6 9 23 0x372759495c7910f227b3da5955c0ad8a728760396e556b3abcbe9861150982319bc4d4c73c5f405a8cc6e12054d038d04dae13371e11565311285152468de254332ab8e7621db7ca2d006788a42c624a02d4743b1b0118941981844c6a0e78a44caac70b5ba71b358bc13372814324b28919d5e26ba4853d29733166858f4241cc2860166fe1f17a5fd5e4a8d8d4a0aa5594c5ba337b534012964fd613ce19941f164c51c8d1a0a6a2ae0e590f1d2924ae75554722011338154ad2a3d79e782a1181da921081a120fb89d82110cae2f9380987ccce12ebe9195df2f02a1910834d95bfc1af623148a84b71b7c41e938e1d22208c2b552af2f04c0024a43de1aaf5a638987e30132c6aac3cb2b878c7301330bf52193f4ab0918ecbe55797809aa58425b8f470a74f63f05be942bd1eb58fcf21d15603eb3395f01d05b808a70fa35c1612aa86b46113351b16b5c2d73e8d4c725c615a2788620799b670fa51c290b3ca7d20bca6af0a8ac924a51233a9c8498bc4c588a397940df2c7f0e174a042d120aa1b50460325707c56794138227d844827901107a68be760e2a909e4639af6b (by decide +kernel)))) (s 144 (k3 6 9 21 0x2b66f2631684600aca53e9eb4b8ad6c94b58bca26683ae251e0c89b90a5147c24c414ce023022501ed6734cf5c420212ca886c92940d1e95a1d367c8d345a10ea6b444fc5cae3358f5a3b673c42c7684a4b49009c0a88ab258252d0e68d894beb256e403afa022269cdb6b1c3215c492863932888a463f586e8c22300a7208e780575e2a4638918ab54b49dc4a28804ce231aa758c7a3a28267118b67c300a912310dd69e6c3a523a0002264d644cd2445231040074267d60a5594d5226690564b2a643a3d412d9f1c0057d38d5a404229c2804d0abd190d3217a570aed79aa924a625abe3005fc5e2f130010672a28f5c3a5afdd29c4141cdb3643a0afac030d91adc095b85033e91899ba7628cabd193066ea5684cf13c365b7e185290095b248f1814a5719979d26815fd7ca8cd025f4a02948ab62d6b4c8314899378004e540f8153edca3a82132a8a8068ecb (by decide +kernel)) (s 74 (k3 6 9 27 0x3c8102f8c9976a3a91a5ed591c0069ab4f430dc34de9be27047e35482d9752150a3f0db90fc80b49c5a118da39a142572190d80c21a9011801824c21030082b11b81d8e12690ce885400818c5b964ae2479030c2ae9f9c36013900f88d78fd2b6731080cfa110596584c2f2426398519276b45360b09b2d749706c116796b6f060ad000c0a19211c631e8a30ae1365f93252e2f20630c099176a90bb5308ca81ee9461496b920a7c833e51a706cf1b1655e655215b1e4410a931e40c024d6f94a303c625e0103076d9e02603354e153646badfd494c5ba903a0e277318422815016a3fac925564600018643b61884ce39cc7b4c5a0e7b22571a2ab1a4caac03ccc352d6d96023f4b910d6a720d111c8460e81802d36e301b9915004a9ce96307f5f24aa818dc4238f231fa6c86093146e187260c0017e18b2a6090ced0d003921437d9cb883894c33e3a8ab397423911d3321c5f0d80c326ab2e78850361e6548980a558098adf79c5a89e6d0d3d2a4a0062384e06e08d2f2320af1603328465813a4bf3eb9321c1300844f926452d4180135a288d2c8d6fc5209a7c423228c05166354801d3eb1aa601ab20f330b5b17c3 (by decide +kernel)) (s 67 (k3 6 9 22 0x56ab2b6b6980286321426e9082b02b32db44142cdf4c583ca87040457c8cad69d253c51e253c6a327a69ce08dc06607c9d30a6929a50412c0d58b66a08e595818b49bd76e790130550c7854e29395172c8237301d597c31cef1e9446c4beeff2065a54fd4d3810498948f3a42497c0cabdaa01581148f1b09934c415f5646ac86cd590298a0990c73214704e314d097e499b4549a719004c9a84a83e648c8877598fb68709b212b0cf006cf5be01ccaaa427129b1e9644cdbe150a6c9cc59287e5e7210a41c6fcf056797eb1242ef6e2adcd539c53e516769866513bf9655e8e32243dc390be55c0e7d656abe5f5e138e375f0e72185609f27a6031b85c34a470912c14308132308ab46034959fd0131cc2247ceaa146b29c3018a015bed092821a35e4434b2acc6c31687450a5f5b16b5ea4c127945980c669c4b66e96d50ca026a46aa58c0e011594343162b40c2718655c94d3290f542c2a1c648e24d4638cc7328e9f8d40cb2775da788c56442dac1a35d41dd836995b4f4d934330734869ecbd2d3a518d3fadb26782215ed226846151ae1652915eacc09d242f80070e5b306d7ca004b72c0b (by decide +kernel)) (k3 6 9 23 0xf81e71673c94cb607169a138c534673a87a9e925a4545a510e68f34b880152b24472ecb6a16d2a6946daa7218f72a5a414d5d0cc6e9c798ae5d169491113988c19037c93259a4978b44a6aa1a700ba1b04325b2186c8a1f0996472ea4a0638a5478259bc0734e234e7e565240ce18cdb29044066bbd24150ab494338784990acc68f144aa53eb225500c988aa293c3aa52d262d6b99a945a321806510004b33d0d3753726bc7b970ab5eb8b621a2603236b524d7afa716e02846935882b8887b920030489381aa1644cf1b961900ec82e5b5c9a8c1bbc723938ce6f9c49c2d60991c79120985a40046dc9a4562067c365aa0c806a5508e33441e7b0c8a58ce26198f10db3280491912f1f58632979e30842646172b749aca1ab584edd86dc06101e7a31225350630f978a89b9e30add4c0f7527a0a504b6a819b1655bab7301812627573833296859a78d4b415cd42a83a69388c089991fd6436716900e6b07a8fe29d3cc044e23091bc9a06056232a66ac099d4d38f30940d4a900af15e00da849502cb2218e385a431d447a62739ac0113e235115cd2dae56182489dcda6a52a63d018159572ae34b06108935ca15830a9cab84ee0c5e0259b008218ad48f464c01c3fc92dfabfd79b137d179c0e9d7148a80e14e5c24a8ea6b87d4abd1c577c2b9548ab0786b5d062c69853ba (by decide +kernel)))))))))) (s 135 (s 99 (k3 6 9 22 0x89ded49c8e2108e8d1188e9666e06837c508d621a60c8b2aeb91f9b565d49c31c849b2cea417c852b4e2b016acc08c543ba118a1644958ca2262239d74b210229903305a0de84901709ca32f045c248335e5b6e3381e58f181732408e66e9e734476390d92008f9d374100b6d90504430062350106862732a2ba2d2b2af94b961002644578427048033ca1da14319462451f8a515841e682a3a51e688b11b6089d7e02054c5a340e8858da9aca1cdcac0bfac729447403b788a8d805f0879134aacf05086839604b068823711a94da7300753d704c5d1675091a42e8300164b40e4b685762a4668ccbb30a8b89b478135615f32e70e0eac481e8b82c20a7594188dcb556e36642332a008115e8c20a2196ab359e64e54aa80cb8a3122b01b7cc0144a4e48a616d8e39dc8868e6926e91f8f4f43e1774bdc8c1642874e620d8b01b59b08ddea66956959642883211c8ae8b21e85717cd7f5626fb851afaa10db047fc1bd3f4d37724e15254d24d8e745c67c689c2bee641491c38a9731bb95480e1976068010688534390f84da6ac27756609da1df02314a478469b3d35a34b6865c56230406d47045d0871b1b864e9328625e14ead091941fa6f9e9aa674f4b842256638245888415367f5e04183a3d6d4a50fe34197831a117c3 (by decide +kernel)) (s 84 (s 101 (k3 6 7 18 0x1cb4c22494101c6b4617136d5a557d551811147ca1c43cc7119282e75346a6f10c1c8050a522390130316610739fa324d2c7695f740392a5ade8b9b545826a533524e4162840c5d8c558f2043a74530caa9eb89b90259b8251add584d2cd2dea987d19239430c89e71cc6200c0c8c5e83d18c8b (by decide +kernel)) (s 91 (k3 6 8 15 0x16d603c5064a206066bbcd4939fd5c96808224879913099834cd72a95c9b55ad320b2a9a819bedc2a66527198c5258eda249511d4d65b70a69a8c684c554969c5a1ebb8dbefc4c4dd2c16b79af5045423f5ba29373a91820c642c7c9ca6bc738543e628db1846346ea1d3854ccaa001417388ab206b4c102e61071089cd21ae29a32d49dcd52e1b5e8238e8b3556db4f9a0ca5699537a1b875a49f706423627d4f4034c55008b410f40ce06b8ca9aa2c8b (by decide +kernel)) (k3 6 9 22 0xa77a995a766106e2414a418b022aa111f798e352116841b46899172a948c581016b1fbcca20c8008e4c79c658b82d3ae334c3a91c2c4a2d99614608f10110244ccfd480130662248d795694aec2e7d4c59a4c85474a391a4089342ad18e66b1ca8b1ca6e3337c29ce15c69a5f67e4d61b479047cec68cafeb2caed403594031dae38b0cd9ea6fb4203ddc500208d1fa5186401ea8943a98882886b1380c800d231ea8baa59b16e58eda2407a6f34ea419311953e06a31390e6c4a27d6575ce82ad425167d6e500662d825a4e3932909882af4fb4f4ab80f884a107a63d196ab63f166d1773a1d4152b25066169485580fd681777ce57726d20504e20e76a93c1c58f365de403250ea04ef1066054973d5ad46207aaaf7864ea65d10484fa1707315fd461ab3aca683686d3518627d7818b65a64eaaec74e44e29e43288dc6a128983056b0033fac2cd30a128a8753b39cde58b990885ca27a767d42b551c3275370e879e5301b2107503315c1fd116cae3e8a6e0d1c27a8c94403ccf5576faba41612160ae28de814afe2ec60952b0896acc98368e9e904d6c3 (by decide +kernel)))) (s 89 (k3 6 9 21 0x1a9d134d782d4a91a05a256aba19038a4865149205aaad990ff1d9747ee01eab2bc1af62af6e45734648970cfc0236bb231455457e360b5381c070419734f415341ae12f10cc261b08beb1dedb1c0ce324b729c5465aac29d24d464718305013544717b4a715073655ab9b0ef6d8ba0f206856ec1932cb65d2cf92aaa252fac20e23339a1b515ab6648eab2c84d7163d64b5c51001108570cb45a45d45cce3ad10b8e43238ae61c2a775c8daa2a6a703f1a8b99a8d345ce5519149a072cc70a046e24748500d093d1f3852e7c7857a0b2b235348e2333a286054e933491a2cea26690f86c6083fac53546e191ab52f4c39062eb2cb9685f292e141683e0f006f4cc3afa982c28bf28e4a5a805b0c03e17002021c23b092025a8d77661588ad0975c728b154bc4bd5104a1415925a71993551bb959e36050c7a355151061e92b66633d9047dd085ae5b0cd2491a6c20a18e2b2ca5ec443f720b4051c9a9922364a4d19cb434e08286301d5629423822e8a74cb88208803bc638830f9e15cb221a081af078aa21007332cab (by decide +kernel)) (s 114 (k3 6 9 21 0x5ab1d38a405b475a10e56f34c2aec64197e28ba153d3b07962cb9a44b166304e0aad4a31c8a954d13484523a3f005d1530ff3400f074e60d0e706b962eacb0938c34cd31f80a242dcc8e3ba62d04d18c181745484b24bd1354c42a421068097c7187f92a41ab0327c12d0bc7273c71060f8745bcdaa2863e8594912dd22534aaaef63ec898443196d36312b9410ac2b2cbf21951748522cabb761d3611974e2c242d0acea996de24a1f74c933b199519936192d33d4712910571554317835adf2a0685cb1244b6fb9909600a395004d1e59928b9c900d9180c8a9b8e323450c0aba72564166beee4a0b4321e61432ebaa31abc8034c21e396630da54d501c92640684e7158e87a80d07492c22a2b30173f586f87af1286b838922a197e3b56a3225a02e8a2a948c829c3a780a5fc4e58c86d09282c48ab7562502a7cb8dd68152b268a9e389be7263850a48cc1a0c462b8736183a0d109c564a3aa93a246005b2ea003465ccdd0c5f9d411310e9005ca296625f8e315ba7bf1298b4324e9ab3c6a076bd48010cce755adb0834aa2e2d1010c705c82de217c364e83074e251654389af45989b505ac4688c1a8e08e44263baf121ce2e8c988f69b158a1298621124450c7a941190841ea5e699007c4802945ba55860f86c51232ac8b (by decide +kernel)) (s 124 (k3 6 9 24 0x7a60a6929ba6793a3f7ada141ed8128c70423e532e741a411168475236068d5a2128a420d58e496252cd52560d35601d2874a420047a82845c8a4a3756308a1af9b568749dac490f45e1363a3f31a82e1d1801184d9174f2452b0caa80357e309a137400a2da8c87200c846e3acbcd1a6018b78c4518a4eb24d8c0d507e83a0013cad8d074a2c8b8ba4a134232b8a489f300a110243207d116d4859ada6384a00d701dce945a7076a082d26e541e8434423823f408c19a6abc3301d0c803b1ab2063e1ee4c93961a92c9d48b9552212e6c8327190cd6460e6034f7f933864ac8a45b8434d5803a1182d6bcd64615100f239d468a8432cd6fe5ab3645ef59118eebd4b1d168357f33395c50746087e180ba6a4951719ce283a37002b3a81ce256c3562a00c762986d378499c69614e26ad56b082ba751969ea3898311bae70292106b1109e8647190d4be727c1a82aad0645953 (by decide +kernel)) (s 74 (k3 6 9 22 0x9ce4738e342a354a47b2518563b028b455f1f29b213c02e28fa070afb5e2ce6d645bf80a12ef0150c7a44c8ac543820c050c85c95222e49256578d6026333f4b82a5761e053eba8cea1982b56f32290b8a0ab62e56c1ec7d039f94c88f0874ca048ae18d58de03474459978f5059c18b74b33155a731c41330e9469170e7d412cd627a70ca6ab1794047e37e6e52b6a34e610c780b142d69951f445f54570fd3734cb16e4631544b1e294592f09944e2011082a60b152922ec55fc314b802454d3068b64111d7eb21c10ec0149a1504fc0c397c58af71d8c730dc1eeed2808dc1158c4c8a2fa666b36f3457911a4fc85c5670c84021bd4cf941d845159e5d85c22aa62cab7ad06f9dc510ad8e7a7e570c3508f3a8227c4b34e9eb03820ca83ac6b13a79967b7390441a8c6c5c365a1a4d2cad72a6cabc6b9d328f9736cba10464459a4c907a2c158f4178dc34c034db90e206564459d77921440ac4abce865c371e2808ce6c062cab49a34d42098e3394b45953bc8d5069a34d7d13894c0aace846e580d3295c1d8e180202afc004d99428f21b1793002f198b5daa3098fc71b41a3a3b18010f269979b5e30742c31659a10457ad71056a967113847ada5a4acd9930e86995e8ec82020d7155e75c3c03b628644a366d61cebeb22d0b (by decide +kernel)) (k3 6 9 22 0x52c8626e57961d2e5c4cc606305a4ccf68d177b054346cc7039a30270e8b4ce1ee8986b7152496f189759b186b582d21d9cfa32471b84ce0f462480c9b0c6b419c19176ac411a2594e5c7aec55b91ed40d9559928bce0ed4bf80ad325164d988dc7a117192a36255ad5725c9555990a8b5ea4d9f9baa23214c0f1a564cea21fe488a8992a9216e6575f0fcfe44b43d70a2dcb31d2b979e48d8d4620a4971861c09b350a75f1ca4aab01b9cc5690de3106b80531180d76ced7ab22a708664368212ab0809d8d1a3d6149151a8e3e2649d3124b78f505d462bc95eec3e713d0f34a00d3ae1995d6bb6f96540c884c4d0ba1b2d4d9e3b51676ae5b15d6631a24910c84a99c46c25b6455980cc0aabab23125d6daec996a50ba82aed15b13712b488c4e2bbf98aa44723e0d71153be6035861ec9720d4109533da328d251708835dc699ba70fc62391ba0c9043b88874c77a591855e1f150bcb872c86a9209c846b882119b0e8ab2186432544248c010d4cb8d260d19309b02499c5b0d6f29a543cd3baf16d358b6654d2cdc4cc34a736e290aaaba55904d3225392ca2bbacc608e5385cea2630c6b13c5b308649d2fa576561d3f72e024d6e91d52a590c6a40827e65c2aeb3344a7eed492c063d22a4566353834ec565ad620d250b844bad99acdea6a052a8691b9d1119367905a3a2ac07aa035d83c2a15635849ce2c324cc4763a5b561a2d00936865431dded92a51c99a7ccb336ce5e04e0541a1d1322b0089162373a7092366934e4362be22630d6b42dab (by decide +kernel)))))))) (s 127 (s 141 (s 84 (k3 6 8 19 0x1aad5aab421a66065083112a4a80841b902a364a38830a176998e35ac7234a1bb8538c24e744e5eba3c8c894e4e009c2dcaf2249bbb86a2182af10fb348654a27db1c3ef25d0c49ea95040953351a27b92d4147249e0dc2b1aae4963505624dde160091c7ea94b4924b0f824bcfa122026d854301bcc125d07804d49bed8049f12bbd2aa9248251d9863298bd12ed6ef01983471b5232cb73d2ec91c0a0cc12645ae68b411e1c3e610e4f994e4c270b59a529c531c9c804c06812818a642dc61d403045ed6335c88139c67d8a7ea413522b5057e472526c3 (by decide +kernel)) (s 99 (k3 6 7 19 0x1cc88af28e6d107a08df556006e70e59240900af541cb8db503f2ec8acd6c6958d3e76927206543c907136790e147280d297b34e9a3b589311e28d330498bb5d024a0027d919a14862917200d12ba115e2c920a9924e16b8d0021c728b7cc7068d804627d36a9bcca61203655430c88f3942c143328c9ca8201210ceb29bc103127860c88b (by decide +kernel)) (s 114 (k3 6 8 22 0x156d5613862209200d3a903defb37183d209d4ebc83963b4dc63e773e90cbec8313e1273a205a512627daf835627f9f45002e8c401254d71c96109d73bcda63b8e1d9603626bd69ec72441ea8298c734c20190d422c1d09392195d05784b5bcd4afe6907b8d038e18867403584a4dd781d2d195d2ab131dac3848e168d58e0600671290744a45cc8b9ac4a65c6efb290c2203a2fe32c816401ad8b50656f415c355d005ec3b2c8b (by decide +kernel)) (k3 6 9 24 0x12b4892b80d17bb92cd9e5140cebb87b72361e5cd555288e82bdadf31c5a2cb0fc6ab776453c874c61d1f382ed703a45bb22bf5b3cfcd6511930fe5cd24a5692048b914d42154a2daf40260916ed20a25a310c789624904a0a2847d9caec48a41449790dd481532a4944698e781630502515f0e0785e5ee6a9b8bc4a610386de4b698c7f6571d914fa33041a856d40a28cf688f144a524f5c16814909c35b246b58273a27e7f039c0b521c5625051356f6e3a87048b7ed1b8ec1cab793dd431881c1198b490e04560a60285ce105147a613b04b351e40526d5aaa7751ae0486086a45c87348cc51a570758e415540e168ac175360f661d7347a0e105db038ad06cbf4a082908bb18d52b9588e4d2ea89129423fa3c6718ba929267006c16de479f068459e7c851b29580871b5a8b03545a0d1a3ad70026882720a0d79755ee606de7429ed5e7451e85239526286962050abf0b14455f74ce610d28ba80e4a471b515989315121f2ef81841453e872966890a49348b567b5768c4c484a34347124122cde6552d762948784acd56c10d791b048a4dab11ac5c78e44a5362a86952b25c206e4836a1d603 (by decide +kernel))))) (s 153 (k3 6 9 20 0x8530159ad36c0c168616a36caf7e1435bb397451653290b6521633581949a82603acb2f592d1a8a29576807dc882ac3b05204a180c35206549216a3d7598781e4439a2760592b2485b0cb980a4d941610050d42e1a609a4c15e0d70a6ca2df0e984168302e7364fc60a2f71324e027307a80075bd09324b51380149def4683494c39d3f20801422ad20f02d4845b25b307f73824d28c53a5a62287e25181a017799a1a00be3538664d6bee74102faec347e431942808584302275b0d39d8feb5cfd0106800684e7459c03482ca02930502ed32c6227148341a75a24a2e21d00c86e5ce688a4013976571b284e089499928b0740585040281ebc4a055a78bb530d385084163250190e32a3efa264d56280be48f8859aa51afb1e006b59a8500354139262a8007856e3465a4eb4c844240274912ee430e5f4008928cacb45c0021e4b91a012c2e492d961ab5ae151be74eec1a320542d4580da275ab229ab46a41982291e0cd285f465242250948807221df28875c2ec8792f5dc65470468e07d4d7e5804b9d2d5e50bf556f216b58c109c875634e7c3 (by decide +kernel)) (s 105 (k3 6 8 24 0x4aa5246d1d2075760f23874654cd3f2d310b0e78be4810bc494736892412904f1251c40218173f2097c6aa4988c32f56e2298344a6110f24e4bb997759d422453c50691c820b368923c42feb5cc1268e90b6b8705c4d82355d24a687903c4788e79103a32bac14a5d2eb09498c5232faf7294b4927c79c7168a681640b9fa44b8f12b935c9ad690acb8635bcd0e102ee9462196569d7394828bb0d5b7481a967434c4d5752e309e99a462290d6256a0442dcb59bb47515f2a9eec9afa6b14473cb6b15029f18eaa5894507341b83cb5bb30582481ab583598c526a48d1645572f377149030d59baad10dacb9b6678b4048364674246c89d0a0aa93c5a3a905b788e16846500b16f83b6bc629357d763 (by decide +kernel)) (s 99 (k3 6 7 19 0x5e4839fa0491e1912e68384a2015941c3202421489068db55324cc88869831cc8ea6a21ae447955351b007058a89c08eba83ce041cf22920968a1c75ad4344001cf11c2893cab2c168839158ad8bc2ac6f5a2d20e00a1ba466e96c926645657e46c83d29b2079b21963faea9144a29c22d8e4b87b5f0dba313 (by decide +kernel)) (s 93 (k3 6 7 17 0x34bf22b40932d207c9a3c89166927a0a3e4528eeb0a1946632439ced6009315dd0970c8906c803f73ace1143c01aa486df14d48916500883520b7af1468cb6cb52b984346ca0b1c525006db351fd6a98a12249f10f5bc845093d66524fb2ec12a62d1efd60d1cb (by decide +kernel)) (k3 6 9 28 0x726e8c171822506550424a722ca0e61002df3d454b2bacd8adfe9eba5619b7c83405dd04b76d538a04c8676501724f40462b7a88ba2f220c1a9a340bba093d70056c10f25a80059492fd43425fb4c308a81c36a28d536481cbd481f8440150f0a108a12d642851488208a7ae498d4d7a6c0d55f39b2305c4114424625c359a8248e2830a51181356a9b22081cb56783acfd5f7cbf930829f074d0a6c14d0b9004b6b6a52e4be6c84b140b1cd9da97c0a754d576b21282026965ceccd783da9e4a22e39453edd0d43e2f10b69b55441cb1ca4d9144c12f06f5e71f86b276a2d59c3685585a6a1093f54506b12f2b5a049a0a120e4802c05677235d87054d46296a570062a1e007834e17482d948357b6557030cc801c35664002ec625c9662d4892fa4a1004850ec72fd2d91cf2493b2a94071c582005b504ac86bdac59ba85059346a0a31c35a948b54442682c0a02f4e6b953476457b4695e0f1484b85a25014a4979c269a90b9592e1895a2625252486c249f088d864f1457cd2417fb781128f478544c52dc924a34d87e6071d56bc293c06a5d29084d290932936aa16692416c21f9930ea452be4d1002f5448390535246e357634cd54f7915426293514fa5b4d435faaf3d2949a083e68bb0a903873507e123c2e9ab40d76006494a11874089b086f7e70996434a472d598931cdae1301191517148d38c25e0164268cb (by decide +kernel))))))) (s 133 (s 99 (k3 6 8 19 0x32468398cd045e98c455e75272859a8a42a225e0cfca924425b650cfce5b48380e2565dea896c076150514a2b04ed552f941c5522e9150722b69a0c468e56a35e8e855b4da72423e52b11410fa42405c2dc24def45c114465b54b4ca29d07b3028622b4253160d96ed10683cb338124a663d06b252e7f029748af39567b4b97ba7253a6b0620c79c1907a54a70f2f01802ff1d3522afac8bccdf244ed0aee2f944f05cf1aa5a3d0aeda51369bb8ad3e38ea018503883acc8002376aa907e0a84b6915b2d424bc03926814085c21b11807ab68842aaaa21041a294848ac19b2d326d3ab0e54e008c93a05328c974c3802a020871e315b8cea6225f807084da20d1528e3d39cfd45232e824000821c053cfb5917c3 (by decide +kernel)) (s 141 (k3 6 9 21 0x22d2290c3b2042e68b44491cbcb64b501228398c63bd3c949aed4ae0c483312a4256d6410a0e0089583b4e7823424a87149993b2ac2e289629176a52841bad3218c19c2971828f23daac2e7b178c1ca49822525c29879e610412b2e939aa837526059d40f130b25acf2821e6e2562a79aaa052fa66ec00914b59d4918876a771a9252a0d88094963eebe9a11825fc0e2f2490078a4c0b4581f22f1a922de75c34606b22908a0b98a90f8db4a9f5e14954ecf789fe7d294734daa45a785e7d294f322e1f22a04d61dac7009248a2a2d661003342c1ec88e78158cd502653b269829d15b0d1a29d843cb2de6b81e033c5a1ac56e8bd0c30d2e4981df6188ae29d5eb34421dc22891724107c148d7a5cf0d5c14eb3d3c048f5a21c2229ab3f1966eb2b8386bc7f2d6b7f5d2cb9f640b2925e041f34f31740cc5b5431ec02415d457e5ce703ee228c4ac7da35f2e90170b741f2fb6312b0a00f2cf1a9201220ceab526033caaf968824ee1490b4d400190382a8d0103202856684e56558f7d868a863c2539316158ae3b50a11a0fd7111240482fb7f0f984420a5ae12230acb5485042732e76ab524c956f81943ce72583522d85c15a7435e740c4767658e4684480669445d13 (by decide +kernel)) (s 105 (k3 6 8 21 0xab5cf051463b2d42308e8814965e32c9832684ec816ab0dfb6cf304938a823a62b09e5552f562b8a0f4662d623c63f8c20f14e8c4c0c4129016f5a6d10aa84f28a71258d4a5d288e21e804f182df231c3e498fced149887abae2976c95fe83feb9acb6b1ce8730c9639f55024848460434a9251a4279c08b9b12eba4fb16929e02b1580957773c908e49d131cf1fcf66690b31535d4373942a0f5238a218eeb961d603ce25eaeb812402d0b (by decide +kernel)) (k3 6 9 21 0x625cf549131d6881f3a249a57005bc12a405169a5f66489b6d043706b4480a7672845b134bc744c974a28297a1a65a6908f19e78735f6749783ce1679c90b9580c7404da69d954145a38c4b1d2aaa28cb58ec4e5b831d65991404ae3b049c17742f12a4044228723d1c108015e2b900884530729260ce73f4535c84a588524267d9aa7d3d2d129c3e5d807fafe1122903f37c726d279444188cc78ca6817e44b56f80842549027e29215e1950b5665ce17a89483e8f1d9caf0045c01e93e7fbc5102b04a49e3490b526134890385017e30c5288227080986705b4368208a4815c0f89d98aff4f5d2913310e9461e5a5ca7ea02519861cbc7492a59e14f071850cd4218ed4c11e1c2a3578c53a59cd26735e249254fc69707a955e7def5e3488b64b720694b7f0808fd0cbc392685e0ce9dd04d6390729228dda8124c4e58534400b0db948ab21ffdd7f263284d0d3f5a0d17ea002d72d68535ea44d108abae4815f65122da8ac7a4908a2f15493a00c1406d0174053152085d7a5d0d23dc8d5840a12e55a43a0e4439b21367984aa70c045d034ccc7ad0eb4a55be486a53a4c401d4812a84908ba268915d45438492ba4a7235596d49afc6f9fa404c9a863160e18a048c5abaea83fef22d964b84938a42ceb (by decide +kernel))))) (s 131 (s 99 (k3 6 8 22 0x199b05cc241b47ca0ab05c16795763a0100ef335aa643938b90d39110653df4a4404832978848cf0709f24a5e4a40849a3d491fc0789d38d3a801495201696c1a29311cbcab1c5b73b8b75e5b0295436486263829814eaef74168ce12b4f0445e4d2a52895e00674cf307850ab0274a54e5734aa4ee423e165a2e40594cad679093c1b0a98bc7c91bbb189948b95d90e657177ae87843378bb158dd2240e033c15715a8df5b83cb09432210f4e8abcfe5235a06dbc80c0b54af18874e5ed6e92a8a8e49751ac1ee1f8820687782c05caa58d492b1361281c8a101aca8e9242335ea6215611134f9535b405a73 (by decide +kernel)) (s 141 (k3 6 8 19 0x5c9f259b7b503119d916ef42403d728946501e60ef2212937a64bd01e9ccebf98254967c6e1c122320bb2d19a6f220c48960936b6a5282b29233319ac5f5907b138125e5f98c36557102df07b2c3a1063c7e5b5ca419aa65da80b70a4c076ba5c43511415b2ceeba47efe48212217297a625d0400fc6bd7324312d9e58311869b21ae150444c281af5049cbab1a314b71b8424200328876a3ae2b749f3186c43d5355ccb80c18eb68108a6227909a0857465c4052479674a3 (by decide +kernel)) (s 105 (k3 6 8 22 0x1d6d9cc3a6cf83a8ae11275293c31769c074e342af5652c82b2104f59d2556fc179111590d4b52dedc160d25103a397531f0580412d9d2a2b3a7ad07a36b8144494bde95a34db0594415c0ab3a8ceb680bc5f90534c18ce1bc416e0582289b44712798ced3152420ebb3dd35a1edf38b0f8f5a51d35382f7e84b62978a3d251d0e94735eaaadf25d1739a825abcad59c687ca0f7a5456d9a0047c4a0dab474ce947a10b (by decide +kernel)) (k3 6 9 23 0x34d02d63df74c1f3701314b868310128e539de47831b04bc5268366b8ab245ca45042027aee84ad46e2d7b18172cf048c7244a11690bd5a22cf420a9500560366328d383b0880ef522c0d6a3436c975331c6220836ef302f6b7e4a578e56514fc2a3d356a3687b0488439607c026e4f95230ccea4d05714f919aa565a3364a50bf08366b8a466f96a010124473c5d345a8b49705eb485d8660d6d7831670cb08192797b8a86a594a77401964816485947339dcedf9e113850494322a5c00ec949965eb61a216923c050d07096c68adc82cd729975ba57c678bdc8594030225aec6a0902ba88251c844ca863178a512b2999a939a45664d70b2dab54f824e521659920a35381022306b4a894c88c5e2dd2c251a8c535e0c36e6d9a62d36f921e20858b64d290168963f59057b8f94213c18153c90b9219306a33a68b6ea6998f4d45c8b0d8a48c50ccca396043a8d5044c1a90883598a24774d49ae522dd49401615a2e4d401a228f6f100f43755a2221dc00e1cb9de4bdd6c8a664d6d7e3148101d99b7dd58b54a8af42842ceb (by decide +kernel))))) (s 141 (k3 6 9 22 0x54c51c8d47a3124a998c523043e9243cb153a559a4822db82119a73716f4049d6707564f9b710f2e64095f6a56541240f2c937198805b33e0bb586cd2ab1214d06628aa1261c21e524e45a61aa0668f770c472c0b5c8516881d6c59ed02281aa48578f2d6f2da855473ef078a06886d7378432909c9a804f73e5431270208c943854f3ce8b1278c339bf46062c693870557e2559dc12659e3851f08673b96534f9468406b22c16dfeb3c5c121b02f5e2e5a9d8503c4ae58222d86d77ee7505bd8eb3d64ac81d17cb71ac55f4b8c5640e08069738752088396abd4864117348944269b50468961d4fa189e6f0a8a4d4d1c7b652d6f0c10621edb0a40a7263ce0ab6d85202e07c584259612b2a28f76817ca4210fa4128f2ee0931542ea472f953215b2548458d7248971e42302ed58a840b25cb90d7082597e429782422c5303aadd6c2f08721490918a89cb4bc0f1ee6b6c0e0964e4233ac06135b90ce07b7830dc8c490b4749812fcc91699a00a0208a8b6260f68b49ea52349a37286d3b87c15e1d900dfa414d08b01ca88eab149f2e355f4554208abce18b7b5f19d6832dac9d25850b430dce1824b9671190f2cd45bad114808c8b14147e9452a80093867504e2b (by decide +kernel)) (s 99 (k3 6 7 16 0x54af008e0822da00471a59646938141c423d0401333c894084517c061ae4662106f5e1d40307b44457a5da48f3a1035340200fc644fa6bb008b422c661108d2422b1e094a5088f21142068092403e180d8e191ebce7504dc4201091786ce02a2dfcf3a35a250cf1c1530808dcb (by decide +kernel)) (k3 6 9 26 0x4cc2d16f44c38bc53023049ad10fe523538cb8c3a26793f066d1e9cc89d0c268404cb6d235c89596ce1d06a2115008c68b746790931ac1361c403185c40718892cc8024e98a4e6898ad2a22f206531091d7e35543f9250d212f1884912847c128af8605c9a021984b44120af7334c08f9b9d3ee9a40a66508a0d6aad46114040eedc6280858937ad53e42048abba7868b5884928680b5e9243faafbae404a83506b02a4b805a2e23138ae655d4915610b1262df15c9605be3169142670423ad46c35cbb5b3c5e04e970e58442e88cb40b160097856670d31b118c7f55f68aa3d490b4203822db9e4f942489280800b662162ce26b30d814ec829e30c022cf422fb1a04a0a30257579744720274ad6f198a4348f0c5712b581500498f5a660b3026110b127a925522d20f727c12f4a689405cbc1a900f8044a42d83961139973449a8d095178c26b73cf545047b93d8404908470e8637c962100989784c72c1547b1a941084829d54556f7ee016a9119d2cd12e1f252934954a21012814d41a65c25804a24d480a4566a0c7637daa460d49ef1ca041040dccd04663c8e68b73a1005c175b5ebf971d483c920a149512a680885d52405906a501ad54163813860500146828e8c08dcb12603 (by decide +kernel))))))))),
   (s 133 (s 94 (s 117 (k4 6 9 22 0x39005973ce88ac71004a679bbdb43ddea88e5640419b34f20b0f8d4c5690d3e65187a58edd6651792524c3f90f880d9da811eac8f28c5a21c75043e7d19586a65b4d9e37d90854da521a0ad1a0a2f16bab46697eb2521c96046dccab41b342b230b000a746ddebeb6a6a99a8d0a4d525fb95617f40109c2fa9906ac61156002f6ae21e62a47e2b03c0165a8f94e9c88354d6173372e442d66bfa426049105e6468e9a48c50043a8e7d39781629608387555ca4094a6c0e765807c5c95160474951ab4c0c2cc140d8234b0bfa8e6866213ac811eb06c9f7c162d35359afc90ccb66d0116aabe0d2c386c4215785d9bcab873415697d350eab86c72d8b8caf712e043e2d0d1556b41f1a9c04da3c1bcca16913d0d2c7f4620204d2db63fa296735664026f1150690b4880964343a58d8a48434b4da8cee6d5048474aef581ae3492c9888a96c8b4641e1158e3364c2e2dc663 (by decide +kernel)) (s 123 (k4 6 9 19 0x440f9002a8494806892f028b58ceb21904398904b6b0b95064853a0007201a23a9a9200a027c361c2e4279158021a5fe3aba6a41324730a67cdf6951579ad1de79316234f278c4d31624306a624737038d25e3160079de5687424e1b054c574c2f85eacc0c3eb25bb412022b03817f528da3673465a0d126f029490429d2d00844022e7241093408a4e5865ca698b24b930390771290445a4d303e0907803c5ba62545a6164425a24c1417461f5a96642f52b08368d9957a339acce0045386882ab76c1249d7b1330abb1acc63e449333f45a0117722c04364e9255d988386d5f0ab0af922475593665522f6802a05ec387f4a3cc85f3434de286dba0932811f062706386d9b59c53e1682e4274009a6d1577ce4b96614b7af72a951e175e600f35ba2e87c5a9bcc87821048d521dcf88044d68d2b196d51d4210157908c9166d1632ae36995773a2a5a3e2d04807095a15e2a79643 (by decide +kernel)) (s 135 (k4 6 8 19 0x1ad8290340235d12c900310490e616b0d9b43404ebec18462a883a1832d55186452bbd81b08c1138b46aad5f48c10eb274639807ab03534886ca74411865b67682bdd186b048868c499576a340648a3f262529641c221270afb7b5c0030f15b874b5642ae6466251c6615234a74729820b0aa838fc4a643cc95e0089a34266b8a54f89a316096cd0c59ab0ea3118a005ca58ac9235c05317b04b3ad16324e86089362cb8d48288723b516303e16ed21cdd793611259423a0a055973 (by decide +kernel)) (s 141 (k4 6 8 20 0x2680f2820259309ced4656be92e43c5b8d0855335269100127856454347acc959ea970a69706802c391936e19fa4210354052fafd58805500dc28e490d08316484cb80a34025e171ef92c12ce0973240bf86b982478724d464208734eefa4584146db75b39e5c40dee2dce4b6c1b2a804b5e182a93135129935c868fcc0a59bd78811725b870a8844a10cc94649c242e5780351701fa38966245c891ef96491f3862cf46e10b026916e3f838d08034bb8d00894007b4ab052a82c6f6a10d6b (by decide +kernel)) (k4 6 9 19 0x181ac5a3915191820143a62e5858ad71624b5307872c8e5ac4124e4e262b1c30a173356e7114dea7608a056d0a726cd3041c834d4af9c4436c82039745212deb967081090a9aaf335c52c322e15136950a9f9809285c8e9c8ce6d9210481c729a02f482b53a26907008ab2da03e0c592604d28e3925028b6602ac2c56c11c02872d8c5a092e3973a5c9d3580a6c9deac07005eec92e41fd64fe1d70e1278625c2b91801aac3a73411888924970f09472cc09b0cd69770069c24aed424f58e5588cb11c01a32a0e4294e345cbfef52c0d7096604f10a6d0cd30bcbe1f06b2855c1298155684125e6487463b5e88e509972c1e5a9b424e5823fa44de21c89351cb00845e1f076a3371de4566b120e35369090950926869475ed461eb71c362c5982817c0c579c1d482b0ace2150abaaf9a4422b06325a046045971494cde06268abe4f511332093c64286e7d0d2a525b4c3462ac9ec87cc8bb7dbb9c7f5732b9620a1204ff6936da6a412948ec821c65ceb2444a13671c38884c5444139268a8fc25a542bd549256630f822c48d14a684121210d6b (by decide +kernel)))))) (s 118 (s 93 (k4 6 8 20 0x6b588e884220cdbbdb575c18bd83cc468f7320337a3562003ddb9c52c9a7a8ccb38ab91c5a75be0862391e28cd3a1ad678a3cb2c159811885e6042d1d03321adc41442358f59ad5a10248ca221a96d910f788d619f38ed5e940bcb344e8da366b445c2b918808696900ad3a72d27100b12d4e2056d972023e11280543383578b21a8235a9a0677913d1e40171661728ce0ab46ae9c1467c6a0ad31c388429e4739dae25d04f020a862d388c701a62d9685712b041570c48d675bd7db468080564f8278738819ae59223a8f8146159c8ca685070c350eb21c25b8d7ad082a3e7061893 (by decide +kernel)) (s 105 (k4 6 8 23 0x18b231640122bda65280860a0193425fa4d387c440120c7cb9c38bc727490f1040a0e70d47a906073c8e9f10008870d38a5ad60dfae822683ad3e63cfcc8066b4e149382331be6c8d2a38a55029ad62d271cee91cd9ce182d22b281f8a27cc873f84e007e154d086a5a33e49524393a68782296981013ba5b27c5af83d41187d73ced5c88808184433a30a8a9f45e429f0410f050ea6aea358190e68025feb00c3e27094382d8289cf105d4f3e4512e0e8919f56b079cadd18040927156403279fd6c0cb (by decide +kernel)) (k4 6 9 25 0x29a1c3a094b769a60196088a82883fe1942f9e012c96bcf5aa19087380da741bce0aac0d6827ac80a5c29508b1140ea2cce179837c832a8e384562b5efb125c4548a419b354e89672cb24571cbc330cf14aa25d594432c0814fea56c9d365c4f464e5c94ad9716324643cb6cd032403e591061a0004dcf1391d712e84020cd664171cb22a223251a0ceb658292e1b933f801495b3112066d7f519146358203a6c4801814bf4b16801b9e601068c8ac8243119c14e6019ce7a9b820029ccb8c95f000188741511019a96831e70a22c35389ce64409200a9ef928a704048653cc786953983ab02bcc3075614bf5a16249a841108b4192d721f1bbb5f2acbb42cdd434a36bc070cb7162011707a0afb38340c3606971006d522ac4833c09a98cd2e24001ae4f590ebfde126bf070b452cd9d332dacb6595de57872404e982b4575d2585b603170c0be29535248c853a99d920fc603512fc0d300cfb5e358430013b2fa9e78aa4443e70020f361a3f49cca410108bc2126a144683448c31dbf5153562403325a3c63fe60e7ce1066cd6e2d24ae3186675416e42aca641906d9504d9c453501bb30a9624a3965824711b37cd8e21210d6b (by decide +kernel)))) (s 110 (k4 6 9 30 0x126894b08a90fe5043043c50c0a34d8143a29f462dc08188f21410dce611e4228e8d9362508ac8036ae2ecb545086063c83814ba096a3d12cca81804d5200544691d3c6833cd86402226e592173004e2b12c0ac192056b9651c1a15073058af872d0bb54831611469c2b228c09396053f5323304110d1f8c96e03049a52c23c40562b92c916445e5e26b8479790c1a22b251aac1272c0220da8d69b3519ad82a2482007061539296758a825083574fab2519015a0c33512f2374b9349a088e83415a901156a814a46cc41876739e62ad80258310ba1ec20d122af385490686374d0da880254bbae12e41a565f249e40485d29579118104a14fcba230f8606a5569a0b75530983336978e0f86028ea4695c68057c2a21d150126a149d6d5508ea5ba6c506057b8102b62a4989861f269a9b447526a412351aad7605030286351a646a8650a22a31c0eb2eedb38a8ba84150d46780d00d68c58931668b548855051e785d1aa2da1fd5d20706c122a66b44fc543e9388142abe202603100c10146801855013a3a00a22d9235c10490698182e68b154680868b44829b4c1797483332b7a9cba2f92c0695904e1699169f5978575e6d2930c1d0cab0caf305d2d28f040a60a3e8caa849a101031a266b8b0b830864b28a786043176b7cc054a52344b0a784391d33 (by decide +kernel)) (s 134 (k4 6 9 23 0x176f9f841010194792ba51ba56701cc3da0385f6baa1ead41c9211c014845663b2fbe1dee8094792448b185714252f8cc426040c9015d56b52364691d9e2e826f51069cecb715b8f6d6031d93b458ec82d09c06653a1b8155024636c868c0a84b6a86e109ba6092588e102084e513b0d80c14b53459358043be98e983c08d40a6d2d6b46174bb6ebcba1ca80d1ab3d65855cc6685a1df6c1a09304260c41c0e9204648b2500452659b73ba463a5d303761d28c16b328940b7f1c13566b6995c3a3265309e15026088bf11686c9034eb68d0dbd1494f18400ad27f0ea994aec5a7e344e82aa4956128ba7268f15ca23aec84968344263b4d944a65d2f96c1a670cf961f00808b4dad01952d23e210d8b47668961dd50f06193e683a225d27169197d9d8a9760d28964c109964ef225f05964e52c4a69b63874b57d9019532e9492923065ad82b2121d033d3642ddd9fa7472cfaa1e4d72b1ae4e4096835a24816a3974a167b4013b1b7da0390b30875bb2c663 (by decide +kernel)) (s 86 (k4 6 8 19 0xbb42f36e82ebef44a8a6f74c0cb848b3825da14552cd474665693778e472767e58b221d0b321a6589354a32e995a2c10db074d231e25206840788c65b9c6e237519832d024c19be5478924499fc039032b9cf8bad808302c4e6bb48867f0614b25c0ab2bc1205a0404c1934a0e82087c9ce6d00d465b751de64845f1b87554fc62ce026d06277829162eb40793e095a8f363ce96b63bcf0600ce86c1053e8498f41a6da1a1cc1f1a3060b3ba2250eab (by decide +kernel)) (s 78 (k4 6 8 20 0x3d204a64f77630ba038aa570e2f36b41674902098973e710442ad482a2803065126a329f339049a22755372ae041424cb3854c5d0f2bbaaae9609d4043446491822470819f55f4c05469aa7c3a69fe054734118a8e3585388a92aafe842825bc7e82216d204401882a1eee46a6e409a7ea214cccbcac547bd519f01c072c8c45192eb4e61b6092544342cc164436719152262b7798b0869a180f310b40e0ae0dc2d00358b1e7958a512a02974c0cb1eff4e412e06e4ebc7389432f360f71ca2d11c4227445ac2103af556984de200111c3ab202bae69d905be4e8c808699c2074dccf350619294222846755a13 (by decide +kernel)) (s 70 (k4 6 8 20 0x62912988753aed53fcb065d2298cd86346f4910eaba72f027da0027a3169448b56febfc289230c9f2fe8947875bb20bb5661073fcf461ab81114ec82f802851d71fe330a5a73acf510ca6e793122cc44ebb2d094127175f5d64298a15caf6d7041f870601218d501efe46b44949afab2bad6682d71a356b363966be1b94007747582dfa0276705a13354e5d0d2c7268866a514b11a431a2333a0a60590a693f00e84604346a68e80995ed8c5d0e494328668ac610d2d81c5e08a660b151785186402d3c3130c4aeb87d62349453dc7e5867cf4a31ce808344016bb3e4ef1d83cb60916bc89c7198eab (by decide +kernel)) (k4 6 9 23 0x66a50768d1c9f44a3b0cbb0241630c4e83291a953101aad32ae952a3c85884cb33cba628be83806624b12148468aa78d28e9b44bb60aea4b21e3e049d9041cba922d281a755108fa68861d505e16ae9c60c4e314e5486845d50f14884109d572b649f940f825c048ec2bc692cc5d865406aab34af3783464b575e1d880465b48030c8889cd0863f5e01cba760f0891c8cf0060f1d9742c2245724adb0c26dc29bf5180b3e906cb0f9c1d82c3ae87598bef3942df7e45ed4f1b816f4cfad23da3cba3261a83c833cfba760b10653855b94e22b52fd4189c02ba1e38760a6588932d797515b09242dbe0732f8bc18bcba64fd7b4c106ab08884be1d65ed4f2dae18f2866360b39c1c8092258237caa844619520c2baad6846d314f15bc522c2527bed490916b1da9c2cc0b5099cd29b9ce2524233aa65ea395120e5891b4ae5334b2fea76092e97815b02da341514042a3286e948219b4c64c2f520b29c90b33535da25a8d06134a98b7599c029a28fc29ec99162ab2ab21e7e418a347875893166ca178d2a4a838050c2552e99890b208d6b9270ef02a648c44a09091494919cd4774cb57f1252e9430e1528c329c3b2f2c8603 (by decide +kernel))))))))) (s 127 (s 93 (k4 6 9 23 0x64952a82a8bab185c39b23852a685c7e1b1ab898bd3e297c122a5374ae00cb9449c9cb558662708b027caf5d4611049a04d284be1ad79031442565c49c424a3ac16e70d9c5d4000b40457610382592729d71171468068c6990398e2753ae48e74acc9c25af304353940a0d39e835116526f10f90c514b5e992b9a3f532685e70a08475a56059a912736bab15720720a48af68d728d5d5669aca8d79b4f239e1284021e10e53eb3416d5e65bb685c21a568cc962a92a1c1d2f287882607e488f163abc7804b9d3812f3828709ce268d4100a43968d6ee0c6697a4d05e14403c100544b93a03db39845e54480b30d664811d132684b2b68f45e05660468cb99a6a8831260a5381ff9e4e7d05c4af368f6f20f21bf52f118e755a35c254e74f4ca7e0080f0a739cc57e6107e089c403586f122e62086a5d6428f9d542affe59df8e4222d0696404945c75a4369400e181b5c611a7c1a8d741a9a814118c2e76128021711d65362a8b2aef0d10f2a06da1d4046401a28506843a916f89178881f359a4c01d02e73591093 (by decide +kernel)) (s 141 (s 84 (k4 6 8 24 0xf971c2cf532468a239024d8eb8c2610b1d56c4c14be4149aea4127a03cd240b013469c9ce85812578af28754309be35c5a0dbd5099e26ad2fcd21af2c488026c12f049146e75780e74ae54e8441aee350abe520596d087d2714ae7d21a81e5f8c04301b2d9350abad3cf5e09079b4e0208fe98ad1a24284106fe02405f8d252b290ff2c4f000d08134565aa6850e864260138f484657eb5b8644197305e3cd88b5a874029060b84dfaa68f82e40e23cf21a7334cf0c1046886bc235f3b85e05202551253407360104aa4a137129a2e90d37329c5897a993f0cb5e9e048245ca180deb (by decide +kernel)) (k4 6 9 24 0xadbe7baf8f009cd881f80076f92cd5a6324868fc4e3801d882c26b158626735ce8425347a4ac9363890939404e151400297e632c7710bcafd3856511e99403054510089ce0b05b618989b2488e02be3795026acb55a5910b458623e313caf2304256a861498d556435cef434c7a8c8a34add4696301b029f85350939d075b0f46c12e1285d38c4e2c3131dac4e1ef4ad99c0cc6a28442b0d46348186afa3a755ae42999326a5c21369b6395b2b48791d3019702b4cab06a69834acb6a71a84584ca5703601662ddb4c1b117189e964a412899632bf2e44e150c08738243426acaee72305b579708452f089074064fa61ae0d86a21eb8803518de167bcbc93aa6bc0d557f4bc81bd305b075cf8625216621074155971726dfcbeb9a1015e3c5f5fc264d480a272932456410c8806ac90992832b527d40dc28cd30c1ad2f3e6882aa296a65d47f4d46325fa0a19a44dc99320c3b509c6c52146412b94bf3a8740085434272a6e9d0a72f59526969b1349b05447a3318885dc3500b2914a9cea9b9653508c3d10a57a4e1015da2e34bbc8d0883d52e12b8e7d1216c924ac864725aea2133c00a434ac6bca02e53c02b2b04f08381a11e0e6c240f61eb6daf7c0ca42c428e17a51084a5802b2c4ab243d369a4422e70ed2c3d6c4c4c2860925c04af0b805602fc0d423e829f02095893 (by decide +kernel))) (s 153 (s 91 (k4 6 7 18 0x56911b86095a84780422611079f2f511ee629e2ac2650701aa26acadb6932f8cc1a40e2126ab0f7a9d79ac4ae55491564726070c34b99c7258924ae8887ca4c7a53d86e40d618e6b (by decide +kernel)) (s 84 (k4 6 8 22 0x18c2d71041ad2430834d1050d269b14d2596824ad0bca7dbd46a0f79aec8d786a21fe7e90f2c755f652b2a290a08b9f661746c07f12ab294695904e06979ec441418602e78b356b0c128a0fe1af3d29b8e34115e34aabddbd443b2847857054307f0d39f49866d1ed94eac58a4d781fadbe7708971b882b90831fea57808603c1b2378228aaad9e78a50f7a60a1970043a75025344c6023d7e81483b19971c0ed6b92125105845c2c7902818c8b1c85250845690d7adc22c444ac2721d358c4f14006a349b9101e0b46f5c3202a2b410f3d399cd227a01ca5c0025a1f59dc7079821c8e6de28e0257c3 (by decide +kernel)) (k4 6 9 21 0x952f4194c1f3644e004af2cf29c90146af4c7e50ad066c0a31010a76469b8208691044d6a3c242448e84cb0402b4ad1214dc6a10632480915cb1449c827140b74f35d4a3ff1420b08a6cc24a311eb70b9e4853ce5c7a38ce98b14d04b4063b9e857f1ce2533780d293cba134d09599372d86db18f6451e791139aad48a162dd2081c9aeb4363d08821b9e5a8c79058345f463bd3cfaa028309b60163a0cc68b81a9b994a322c16684291f2b5ea844006cce960828f9a5b92924e14945418bcbecd07aea069b863aaed579256cc034b03cd4f5094d3de2148bcc251f2548a2c6029d0a52c056631c58999a8ea72d8695a65c2130a0548a8748e44cc23f22968879519381eb9acf244c62e669bc23eaac82a29491422333c2dccd1cbd1a7189c0c148814fc8e48ba0c3bdf8d2b84c4bcd8ab737e98495badc2f1f423e2a065c5560a401b137520fc9d2fa21124c73cb138af2f4b (by decide +kernel)))) (s 145 (k4 6 9 22 0xe5a1f44c00b5c533c6afa1082464b449e2b802ab41b54b5d09424132782103922ad7466c5ccd9a482155f5e5f672ff3fc55e056522865f50f91549a27320dc7ad5405cd4b300ad34938f4324a40988a77d492d7ec933f0a4f2ed54864421024d568389b0099210fe0c780944a48495400b7756d36b33c56c72d262c0833235204d75da5ae120100526a42b899a56c3851a15117c05047391a4a2298108554de5133383e12308b7da0324896d348b7214511853aa9cb141a480ae8400d9908620315592580910fe184475220d20fa48cdac728442e2604149aad0a297019712b4495701aa5cd28c2963cfb3bc66ed40a11f07c22a11388e8c92a00eb284d968a29e8f9e795306a88e22e6246a656a12150078db30c04898d491098186d679e292455011b91ac13481a9342fd28421835eacc0f48a91b25a80bf1a0089080523325c7a59392b96b89884720261b160a44c0ca4421d89068768d24604a6261b5d570a01280aa854d488dbeca8b001173b5c735eb26296c4e06dae21eb132dc49556225640686138535a8386c22453106955c0e158aca0690aa8a40dc8cccc6a6798f5438a0d2442643569caa1024e10b8253495bae1099679aa2824355c31b96aa6dd484c6ad566315b1c914c4f29810300ac015696bae9a66d70939006144ac0b09b842189e0a6e31f834ac5a450948694d20a451900fe5c885029a4aff3d442822d3001ed8ccb1b45a5104020b9c281d0bcfc02078249cf36b0b679ebcfa42e211030b49e28270c6a5d33 (by decide +kernel)) (k4 6 9 22 0x14eab3009e8890baa212149948fe2ca0034212009d54b61824090874357e208a910bf228094b7a61956210e9c1464cdd6c782242289a454ac5053d67c026264adb50984a06352d5a24e6d6d179f503226ced705e17288cbd5228a801498baa03d643721523088f85c2c04138a5a901f181eb8214dc1f3c825f953314c3082909e343b5296088c4a482c98440079fe401d3138ce20862c3d50b9912136a2992945243c50c3e08f3c1170090b6242587ad89cf34433c1abc193cac888c2910b75ca012444d55523852195e28093854615009aa16d709355a5dd8350908817be4981aa8111842d08898014c0d42490614556b4de986d4260320117209e31264027019527acf2cc02d445e9466ab56569442fb203769d13cf8a40d4bcc0949024aacc3d37510a5f02b1e9464ce72141c23d29dcc2008ce2207402449852cd40210e8a31db8402d75c61273971810562568e2e551451081b548aac79b65c11e534982564ccca88b468819d435397db6a90e61c12c52b1f8d91a42fcb52cf28541e8c6053ec8e46a02d1e3ed1b9742e79137052e10c28094a39088e5c003d695d331cb56104a40d132945163c2f28a06f86ae2cc6826494999148430d0b59b4cde25e05da688e4b4c054d081b5c9858f8fca29d49917d91a9682403423d6c4e6b (by decide +kernel)))))) (s 130 (s 135 (k4 6 9 25 0x5950801862572f3e434159ed61d81832e132545a4265902941704693559648477daec2b024ea44bcd1df086969694103b31cd0d1804ac53a950941a490d9e329d9bf084f119e6517084d68b0f09982a1bf0b82929d459062d1ca9845b24dc06290b7085105cd3b29768dbb0113c42f04148d931d57ea610acac41096d24d006c626a0958d1a5674e07491a527c517708bc221b0c522b2c96932b51df89b4ac1a76729566d10b0d9aa30c96d4c9b33d1a560c9c95e642a215871542208c797309250c6063c196db7098b0f45dc8ada06786262912f4b162a80f61ac528fe5ba0690cc1f8aacb84460d7000826e1308947eaa26b1668dd250ca630bc21d7da1638228438c4dc2a39e6b12823dac4dc00804ac68d2bf5f06b14be11293c5161b5289b488458590d5034ebcc934acda3f3f1fca52286552b32944d7b007b58332d19a2804cb8a1a74c1f70b9d5d0d46e9b6c90b1824836e0b2d6bb15b896118d54c3b28645eaa07ee934a84c061d28949059ed0ac22a51605a8e7812c476a74346cc16d453069000a767a049c032ab9cf80a5e030c4e1f79a1282f629306a36989baa25298d04b08a960cfd473559a543958e690546769358584527135f94219bcdd2508668f5559e0f5729a34b0e800665b6d2abee1555b5c34aca02d32d8afb9265f2b9c43a43268a769c127194d2e02169459173aba21610eeb (by decide +kernel)) (s 117 (k4 6 9 19 0x2a85451688884a98aafa10b4450106c3569e8a33844835215fc60e01b34cc1c415602195e242ff6136ce60712464fbf12c51df09602f318099873131cd3d461203535a856b0b4ac952f065d00f1143545f80273254b5812b44882be8993311a8b150117045d840e5aa72ccbc31258119a57ccc0156162c02ca9ac86b0f20852fe0586116819f008804dda9a4c9c0e4ae1b3d5d272caeab4c990f89c338ab06273d07f5b2b1f256440943215404c8b099da5a982587d66c4af478ed0530b2beb8270878a2060e419f9c3e8c84422a5bca449ac67d40d06e146ae56b667d2b0b3699af46d1932095f872c02678051454d5aa280832cc334192912bc063c23355f6237fa5005a29508f0ac509920c67227a06020e81d6b099ed61006ca1df854216b07ebbae0b (by decide +kernel)) (k4 6 9 24 0x836eff6030698b15532971ad712b183688755d674ca0282eb90bd18d10148da20e9c0c86897640c2cab179c02be94821c792830f921b96aa7c13fd5d6042c55704dde80815a1650c32a42e69607001465645cad51482cd4c01201a4bcc638f8050f68d75e04642cb337ae8104aceb81a0c3a3c8d2d18f014a08b33e5408be8a22564cdf28911408b9c73569c73b49baa42984b475ed3d684adcb327690e512cad2cce88b21544f50580217368a086959e7852739580ea8a86c6d10f0c4616baaf92c79375bd4815a0b25bde184a4da00266c34adf244aac200857b5b8a4a23eec0010266a32ca80670361a14c278a43ab4d66182399b105365684d88314e5aa1a5291cb6271940608b0f7a72a141104a5ac55896f32cac4b5530dc0115b557c646b6a0b8800cb50e9ee48dc3c0c2d6bd4a8a845829c8f5b133c8500624a8a09bad6644ac0b71a14693e25fd7831b9420994e00456f3a21672be3418667aaf09bbf30684acc872e74bfc510b7123dab5e519452160c208cc724de88aa00d59963429009c1825d0fc42f06173b688ac12020182fb933aad15238518119d45cfe43236a1ee5d481e8ab0b22e36bf30817e2042ecb5532504c99d055674ea26ec4ab64f5c24382cb34be108a87583626f9560804e840ebc9f530a06b2b830049f18830fcc2ccbbae6b (by decide +kernel)))) (s 118 (s 123 (s 137 (k4 6 8 21 0x2966310911f44e10a46d1279d4e2f04ca51185fe2327028a28c84b29a9cb208b06a7183d99574da1e2886705aa069b496ef4791821051692b8005828066070a84706a1a3ad918168121e7b0c829758ad8d005740bc69ab835a2c8d3070f2e437dac3c708fc229175d1002cc570a2424abe187be488113f041a618b4619920d73a0a8ac29cf40acac49cad4231a34844cde968a8cb43034ad401a03d52bc562d0d596f1a0441246544315a2c958193d0e80719864d039d911b465ad70cae97d48e230b714241ce620d4b (by decide +kernel)) (k4 6 9 25 0x329f785bbcc844203882d894a46cb1e178a4211b940ab4d2a2087e5d196803295b1206a6d881985484342159e7dd208a7b91a9881b728b5c398d482213acf0c8c6d46c919299349c8212bb1b2dd29a79f3c6a4094c7f5a210348002ca7ba5207ad6699795eab5928d29e954348d991604d36d80e5905617a064c40a150f355e1aac27bc51925473264ae033f2b410166fde67aaa90033f2b5550a4d4e0d991641b2ccb2c547cd233d298201e625f287381a629b82203d16b39dcd4f7209104c8f732f96c8488093c27e5c902f6ad78da70ca0892c2077e6693908b1502d6995fed720ac80e6130a00027af89a6870ca6801efca72ceb11a2936202ad53946c612349b273aae632ca8613c52a27325c0d5a5754355a989c84e1b006e37c75e84619508475912e0484812b71bf515d08c86c4a11230488a3d8bb04af2cafa4169b2f2ba50c26ac8db696e670798c4114cd749059390644201a976375262225d160801c25a84e4617fa8898341c32c47e5b885244c0e256829364c4d8bb4b97a3 (by decide +kernel))) (s 122 (k4 6 7 24 0x19a0181535628ca250c33ee96b8af05159b56c1064060b14b60c4f28d88c80ab5322348f9c3688664062b24fd53952c05394874c4c56f5455119775d24585b8eb9d113664fcc161500a2eabac46ed1011b15d4166e18297a3 (by decide +kernel)) (s 82 (l0 0 (by decide +kernel)) (s 132 (k4 6 9 22 0x1cb89b1414905f530c65df838203665250b053aae78022c080ba4057595f52314c71e9c2882f002c125675de58942cfb23971196d2b386c5551e9e6b91d733c17c2eb4aca602c07c0570463d771aa218159524c2ebed61c0a30d616239e3d522851385960a0a4700629607c2bcc43ce0e0a79e2d4c4724e6c621431c53d6e5040b64e02c2a58e2faa862676e4f189d4fb6862019b0bac4bf5d26309883c5d605120042d514540e28e26905983036b9753728807500a29cfa9f114e400f5b11c69978239bad0a127a60e2819594d95a280832a29c0d1aca9e19550e8e5c167589311b3c0a066cb7f0460e291a2df11bb73a84256b34cbca3cd109855f68eac60108a512d1619c4502a782dfabca27a603a78106544f8bb485168e8c8e9c582b9fc9182874a3e1978ba64bf2012981211d72f854f021624e669d1c750812eb40cfd245ead8e0775663289c73a2d3568328a0452d7ab14546a70cc22028e3074fb04351d2899d0933254cd16b2b95a9b1cf19e0080ca25e758d514042cc120c5af956b2b85ee752e35135400a9a5d354a8aa38f26193372c53d54089ca03d707d903296b94810ce8ce3fa8caeb82e6b1482937a25930c324df2859995d68c328c615cc65e428347416701f282c81c2200641640e582cad8875db2f3148045d10441c8140c615142cbae140b07703804808cbac74ba32ca9ad16d860a9742c4262237426304211b77b686ae8c3a804e6110b35a2011e65092bd18f3 (by decide +kernel)) (k4 6 8 22 0x4a4fb98160f72aea9e6d3d41617b0e577a229c271c4a110285120ea692c80c1a155a6cf72e0a6bd9b25d4543440299e1891de68a96a0f000a03cf460b64d4d12000d3cd16380a5959168e4caa803088f3595c51150890f7d88104324114cac26891ad19ed91823943a901500c18a588d71ae33216156503349c6d0e3324a078cab1a2890001a82ceb (by decide +kernel)))))) (s 115 (k4 6 8 21 0xae503146ab8ea916368060bafc0a68b08585435472cc10512bf002452d72ba9ad2393290168c58cebd5eaf50ab25ae95811565190f3028c20663245491e0c9a8ce45b5d402eb26025690ee145108f0f7d0c7c590e8140312e148cc72d78a1ab94d730898d40dde8e854a0c78276b0dd2e034b58b30504aceb62c82284a782c4544182563cc7a8284292f4ac518d783a0179234bd0e805ca88a0bf2f4b009116d8c38a0fe0aa524563017582c122d8c2caf045c8003c55a3c5a21e01c990e4801761826a8c3820da08c1d4416b1e25735a5312 (by decide +kernel)) (s 136 (s 123 (k4 6 9 24 0x84880885a5cb8b545b088cf71f46c2a4130a25263502af9c006a5c955f2228825783d00fd4234886c4196ae537cb639195e9eb34e00e890a1ab208d81e66a06a5c955714414b469c29e052415a53b7e8a4837845da99100d38b272628198ee69d0707f166a9a0771d10d29ecc94933469622010fcb89ae4ecc0366f10ba4990739201a4786400a3002c0bbaa00a00850453723ab915787915ceb269ae7c955204563a93784c9242cc85404dd9f0052a0179280b420c393d264d203d9352a8c3908909d9a2af14fd210b524a41210c0bd21c02720bccb3afd26569e14491c43a72ca894c8c3b11f6770a95821a9b9c1186f0e828635ce81597452d0b7da4dcea18b4146005bed0e7358661126334e929a403881e3118becd34c8ec03df602330420d250c6156d34ab89a466208a781be6480bd09966ac91e234d1a073e9084102ac49c20402e430dd6288196d96f30ae8846caa021200fd2dc2ad4bd1a57cbf46752312eb (by decide +kernel)) (k4 6 9 26 0x1b4039214a7eb92a7a1133d3c26198455422c908eb4ae11613108188ccca1f3a90c904f46b248144811986de20e52c274c2027544cf3275da4e9981c520b2a8c7710b4ac7205d0b4553139ad146e7414c491b75d8ef6465b434048245520268cab04c84190b80958f30499e49d544648005d6f36090780d0d7cd151816237ce59084cbd1d18de7e70aca95ebe8ab3015b969f048b714935656b499d25a91472e06eb258b1956af88c0d19a56c581095a7c0f05bc1594d1119686bde6adfca57b80d0b3d0633da4345507c1a7a52b07a3b1c11fd5f57cd20282b5d3b10b0e854a1d57141241ac339c56c42be112920b09a28383a3d724f97a46668c98b3a356a9aa21e56c479abc43d98f55564546579d2a22e08042405cf5cf9becad9552400a9882a4222524a027482887b2c856c98b1a0f376604ea03e9d6088bd1871d51855c0f8140a610878557b5e8f823166258e48f82b20bcc2d392170521c8f0e84c73d03e2d0b32075a577424c0686d327bdc81c02609412524623d4739be16be21775a3cb (by decide +kernel))) (s 103 (k4 6 9 23 0x5aa14d303c857df23c516f03935a48c6afc6c138031684514a0e02815aa680bd608d4d222a3fd2b1190371a3507b60bc0fa507435148be96e0a180eab45ac71ad3e11c945281ca9d9d70164a46128155003023ac58846902a3991c2b2494200a76f3c3a2a3d2a544041830b387780d8b12643f2f42a1b3ca72a441b8981155fe5247c9d0b1e90cd2f204f96955643d1ba6029fa4a3c8ca12a4e1e504653480b4d23ac070adfe42c2a190e81814c464f5a534516153b77aae0d365f3f930365080048a23ea0487ada808c42b42af54bde81abca04d619f079123d00a87e4835606e4d4458d3b55a8bde8c00889069950dc72f9c8b6881648a0a90e14b65b35c04924225cc1c29a4e543aac13e00b6a42264b6a4409ac12a51922470498425a4e8ee08bc18cd3a6a7119356892ae557c53e4b49aa0325c79eb5b43581e9e38350926b25a4b9c0a80f4e0a5a532180e99b2e52480a0381a05fadd69f268fc527006051a519c921416a033a547522334ecc500b059108bc9ad435c14c98ba6674214348e8de005110832664ca87a98e15e0c022130220948161168ed54804e02924a180b08a8351900c79a73 (by decide +kernel)) (k4 6 8 17 0x5aa215f5a3aa68e5965c351846608519766eb5c41ef85c0142838ac00b4348525c0ebe50021c90b950a6bc63b73a0962ad713d0866391d149c0eb62c49908c86de025e01052ac81203114b463cde9cb94c40aac26c872e739e411984442660973d05e6ab52c1d45400416b62689ad298e5892575a233c289e1e9348c9d2c81843d1257403852a328129309254cd62bf4a490e25335ea749299d68d2b8cd1d39dd450ad32f6455d487a42a9f14f4928094c874cc4bcb (by decide +kernel)))))))))⟩

end OMA.W315R2H2R2H3R1H3R9H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9.H4 :=
  OMA.W315R2H2R2H3R1H3R9H4.closed_to_case OMA.W315R2H2R2H3R1H3R9H4.closed_root
