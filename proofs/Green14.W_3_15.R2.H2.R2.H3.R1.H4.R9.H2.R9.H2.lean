import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H3.R1.H4.R9.H2.R9.H2` -/

namespace OMA.W315R2H2R2H3R1H4R9H2R9H2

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



def initR1 : Nat := 0x1000810004000000000000000000000
def initB1 : Nat := 0x428546040000000000000000000000
def initR2 : Nat := 0x1000880040000000000000000000000
def initB2 : Nat := 0x428544000000000000000000000000

def palCh1 : Nat := 0x2524ba4722b2aaaead2f2b4c2c9caf2e31a926337ba232a3aba82836297aac35703e9b2a74a658a7b66c39a12d5c82a438373b3a3c309484a5a060429e5f99969040833d794b524e599d534d467c9f98457792634497866d5b8e438873958f57757d8b8d7f935569914a4f65545189873f7e8149
def palNc1 : Nat := 0x2229b59cb6b22c2eae6c2a4c327aa9acaa9bafa338ab28a82b702f33392d3ba6353e60a77b30a231833ca49e4237a07436588294a55f47967e3a599da1529244465c88759953457d403d7c774e848e4b7f904a439f3f868f6d9554984d5b637387938d698965574f8b79495581979151
def palCh2 : Nat := 0xaf24aab3bc282fb1a7ae201c2d267237a3adb2a93529a6b636b02e313b3933a5327a983aab48a06482a82c5c809b3ea48e70ac8a734288754b503d6c5b61543f776d345f4055a1439c537d793846844e9e6099835d418f659f97908c927f874a577b94599a9d918b589352819544478d4c4f4551
def palNc2 : Nat := 0xb127aa20291cb2ae2aa236b62d3772a726aba93332a3a5b02e359882a648a4a88a2c319b8039706c3a3f7aac8e3ea04b9050794373389e77423ba1609c407f345588835c7d4699644e9a538475928b415d87619f5b529d8f93543d975f457b58948c6d4a91954465474f578d594c8151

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
    (hclosed : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9.H2 := by
  refine ⟨?_, ?_⟩
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h97 h100 noRed noBlue
    apply hclosed.1 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR1.testBit i.val = true →
          i.val = 86 ∨ i.val = 100 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h86
      · exact h100
      · exact h107
      · exact h120
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB1.testBit i.val = true →
          i.val = 90 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 104 ∨
          i.val = 106 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h90
      · exact h97
      · exact h98
      · exact h102
      · exact h104
      · exact h106
      · exact h111
      · exact h113
      · exact h118
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h103 noRed noBlue
    apply hclosed.2 c (not_goal216 noRed noBlue)
    constructor
    · intro x hx hrx
      have bits : ∀ i : Fin 216, initR2.testBit i.val = true →
          i.val = 90 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
      · exact h90
      · exact h103
      · exact h107
      · exact h120
    · intro x hx hbx
      have bits : ∀ i : Fin 216, initB2.testBit i.val = true →
          i.val = 98 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 106 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
      rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h98
      · exact h102
      · exact h104
      · exact h106
      · exact h111
      · exact h113
      · exact h118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) ∧ Impossible (initR2, initB2) :=
  ⟨(s 138 (s 69 (s 121 (s 115 (k1 6 7 20 0xf3c2e95bcd55f4a34d2da462930210d01b4802dd2c26658cd73f052527510ac9b5d5a04999aae6819c6de38d6f2f9c42c92c36b31099146418cc8259e22425ce8c8f1995c22900484f85dd886b4b21e244125916888cb6cc91168c4ad28cc386d5ac1885a568a40a8c82804d21255e793e25763 (by decide +kernel)) (s 124 (k1 6 8 20 0x2ffa24a10b7c94505adc81405becb4ccd0e4d20264f259e4acc266c5ac76f94d20faea066939332c768300944e2f22572481a4094c3decd20e197b5d4e4e391b3414b4fa000e4dce10e6d38ae63a407da72371a96959b9090cfea46753a6f52d3dbb95d05158e446033e1aed06e8c2ac26151249b843610e2b11833ba22d77b54b8324eac9ae1d8eb28008a02940368d00da3569051c968cb59a245a46e144163e09368713688c0664395a24548cdafcce1eb75cc1a486e005a965052d174b9a4cad112e9b8542403822f12d6d2c29320de17b1e8f1cbb9c2896359fe419d655bb72948804d41260a7a91a4d6956646255b68907b93ebf2d0b (by decide +kernel)) (s 151 (k1 6 7 15 0x6b89e4285c92664ac603419956a7eb1a85c70b1c4b5246c51a2d92b03ce12df4b45b6118e208186b78895b9365694ee067ba58f319e97299acae7d69f0c6e710ab1a919af0360d3373e71316d4e468e6a8c1c84ae92c5c1cba1eaed3 (by decide +kernel)) (k1 6 9 23 0xd9f2521159e8af0c1258d552125be063d7a5424367c88906b388c4d41cd2a0e4d86dceae47008c4a1d521a89972ceac5a7680ce26b5b648b8975a8d73dc8a43aba0122c7168b9d4442c16ed2e9485cd0936e959414117092e68c2ba0660972a095a664fc2db855eea0447a06696bb1a25efb9c94b4ccb0e45251384291685925b8db4785cb08019093e6b1b8f4d41a90b58b3f2a55ade211b815e13664fb5e45c22351a5ad15eba4e91f002042db8758342cf2ed324138adf58d090b6d9b7a16d922e1b71cbc5c55adc8dcc10accda42d2bea73cc286409d6273681440b34787c525d3d3716b0ad2b522755a8056773b124c7ab9da16b6e6f108ebcc8114967b7dc10989baf2e9be53575bcc09a5c118446c42f17b8712e87b7372e95096ffbe10dea36392d684db6d9a2d1e774091dca1a9414f82c2f4d0421e777b32f33a5699496c465d60922222410c92bb2d06e27c88cfb074ab64f0ce2506a65421908919d452f86293a6e6837681ce26ce91138b688a5c227529fe5b4bbd91196e4cd5b97484062cda1214b04a8c496bac82d0a6d359a4783348abba7ad1362c9441e68c1c563969c9e5738c909795ab2392829322222310b01a5c06f85b49241a8df8a88b445a1565a844426e304c2a4c1b401694bf2d5b6f84d4d2e828d5420934370a90b124afeb (by decide +kernel))))) (s 137 (k1 6 9 24 0x286ed2df21066c8b2bee841ef44522d6dc32f602d108815cb5ad0443ad0a2f92b8c94ac5cd0076f4a5110b0b593cadcb4977d2910b6f12769d28afb94aacb64d01119e504f169dedc2678da09039c964f76f46708cd7149c039c9371060cde835734c1e7dcda7204b5db71a4acb972337bbcf92826b36d9a09c8d1196987b95150283824c19d578b410f2631173c601214d092c486cc26cf203f004b304a6ca2888750cc830ed73e46c0c383401eca18cdc174a412aa0efa0331540798134482970abd2fe836956de15140b7d6893b955913096839e832396d36e3d75995a3dcc92305a1910ef4201b228212566479fadac2c08920c2e799af2c288cf822ed019d566c39b004a6b886c0a41c2af3260224964319aa5ecf0cd5663466050f35cc2c04e1579910cf3540ccf3a484f4602cfd11d66d904975ae3314d0334268e0959e7852e258803c1644ac586492c0b (by decide +kernel)) (s 105 (k1 6 8 18 0x18d73d09d7a1eabd787014e29284906d366679530dc2396436e625f98609506e1e7abc2f66d7204d37116b72b6d05adf82cc36dfef2adbaca639159d6e43cd844b35589c24c645aa645356401815b648a29a6ed30da54dc12f048a3619286e5bd74b248402d8683119a5c0892569ac7195a48695faed5aa1774a168337524457394209e76bb456757d709da2d1122bd236124d9c4567b08a3387ab109e819e940d29d6a1304d8d57446410884525b421da519844a34dc270d9a2c020934ac8a4ba83245b5992d1cd21816e3 (by decide +kernel)) (s 125 (k1 6 8 17 0x876f6e252d500dba5d7b731204abcc98f56076e09381ca74253710729d1944a12e10602f56dc2235be5f4340cae6950901cceb89b842a6d106de890ad20200ec8b94049b357cd11652cf092d2441599253ddcb874049a5ac39e87af1355f4799075a5341ceb29cba657f2aca73cae9d596769c85c8d6f29a4e40d000dc6d37a8b8dc862f46150304b8d20191cb5a69be40c5a87cf22c917db207d592d7733ac4814b8b524418281b6470c4aab4acca720e343e01e48b51c4a4855a9491341cd28080912dc6a3 (by decide +kernel)) (s 109 (k1 6 8 21 0x16b37c0fa6cfa46b3e7950d72a1c1e809d2977d2feb578156dc01a669687d148c5e3800980ac413414f2025d5d1b99f25699103179cf8e328dc361730523f81fef0270b2108e40b236717eb20039d490282ed121b22bc63cd46d9228a400251aa578d210f9a5a57901026d9085f00bea004d804b7ab0994be10eb7635a5c3acc035c23d7890663ced5c2b75abe7d5de2171a2b08a41efe48c224ad1a66abc91864538106a2b0845e7b23150f6b65b2f2f5904ccae84e5e554441936604feb4a72479294345be52089476a590a59128043e414f20934b44cde7c1b9873 (by decide +kernel)) (k1 6 9 22 0xd53210e7e01591b8aa07f2ea9e297d0d39f11664109ef4a35560d7d0d2eb99381738995c1844466108ab313479cd3511018d9ba2170c892b7a02f464aa1285c14ef7925617168730ce82a6157234250b146b112af2b4e4946464223628c4b833f315848255251b087e3804351914692e6458421796200f18d565f92c4a68c0b948774a68c5d61f1a805642ce6a01b1c9eba19ed720d154043ecf702268fa923da540e031c825c9865aab11519fec1ada0ae12443c5ba6d708219e81c84bc11457790a92366d905a0c52c28293487b6608a86c72472064341814f2fa727082473c10cd3ac82610cb0fa555c6aa270da825939cf8e0433628dc6c577028d4aa0cdc87b7696cc3690d0f2620c4aab34a971a566b029690184c121a1f04f157d9e222ca9c98e42a0b04865e802f16242191b242cdbafe2486a1389f00cd080b35a47f3e0f1596c324e7862c32408abbc9710abeb393c96033ca0680071cf1b7fb68651c02802445a086d647d02364c8097bbc7244a3c17c438e094801a8422060900f14da210351b8f8b (by decide +kernel))))))) (s 83 (s 109 (k1 6 8 19 0x6a882bcd86953ab0afb28a7d373021a1c91652135fa4a071eb11b59b2d48b286c4a11a3e0dca5a385099a187c92004a382c3205fe86acaeb280b438c30ac1b2606ae7aaa6306226747341c2666c45ab41db44f924fa6bd1c03885a2de07419d143faea16b3046510f8ae10464824b71fc4324c5099b739cb130ba49316804c5645de08183b6cb47135b9ed3d603e48ee25cdc8a0f74772327914c4023605146e0d499ea8df344c6e01573948765008d914e079e8a4b501ae30d6805a098e1b803bac171a141a4128ae63380895441686381381e604e1eaaae6e1400889f0cdf2ba55f9cd601688ab387189d8f74170411108b680d864a9451dc1054341c71fd723 (by decide +kernel)) (s 99 (k1 6 7 17 0x1ca4b876dd41dc41000e60d5700d7640378ed41e2132981b814adb65bf2497483e50e21103d38aa72e57044fa425b7523d0fedb923428e4023f104f0808223d58aada774db480171dc536cffaec1531246c3 (by decide +kernel)) (k1 6 9 27 0x18a346212418216a842c21a112306a4fb42534c3c5c8eb63e80764aa592831a21448e696bc017081e0f07e7d01e3943646c35a927834b11f3eb2bb00e6166c125da74423f08a4a731404221a02dcb08d98340e36daa3009c8211b2c92b34c504e4423650f0dcd0637e9bbe130e340cda7510ccb078fa04919812bc5ac5e16a158a6941971405864d8a08371499b758045229f2c40c53ca65d37098a095b843b45964b6c491128fae76e1368430232f92027387a1b714256c3dc893d7891103e5fe03d2fe024826839151cc2364930ea136e1190d426496884c796f841a927d7146cf00371b56eac4da0e213d0113e62d520e49a502b2c3e2827d07909a11c302a51a0193f5b9e237fd5913258a1c916b90df618981246c35aa50cd8d83726ae90719daf74a26b5646804b0b9cc1ef4c4397a52d16b7238818530841e7cd89cbe1b8f403902543aaed40872dc723d0310b4607a5aa68ba90b3406dcb04bac62f0dc51fd61624735bb9e70b1a9e2510d1a2e280005d267385b8f077b6694f94c704b849146637393caa1fd210b09b8f435d926b24313fae86bb4884316a40131c8c495e87064a45b588075016dcc25db21c9b9c2ab39a4bf71afce841ff5b0cabb5a3a1087d1b2c371012548cb64ab85cfa0d5d68d28856c42066df0925e3cd094211464365d58e398973a9b99a44ac25617492e5d2803c49c90211b0838f0703 (by decide +kernel)))) (s 125 (s 124 (k1 6 8 19 0x1493a8e55112ec70c44deb900682b2a402469b025fca3935b2db05535b99a10d9126149e404e6b9a22d3c6647b29f4cee655d580cd2c4247570c266d53034935e54f252f8693429e335e2c152abbdd7d088054044e1f08349166787c613580d46ea65c180df02c1505498d483f5bc4a35cf3007b4fd688220011e98a76c11eff00360804a874ab42739ae345525700381a09a54b4a0a585187c9f0e04ba512ee0514723 (by decide +kernel)) (k1 6 9 22 0x249285088a8c3100bd4f586db8c34a608606412c96d05cd30e934147ae2b072b742e13e724f18b89b9a257d874bbc3494f0b4a762eae540270a8c38c88ccb0788429129f56bd4092e5beda6e150cbd115891566a8c12a06a8c9184d12fa855a2a51d0d0134a8282308a06a46c34ac16c64956ab7372cb11bf3024db00c2a62924e01c6bf25444214914a5bd69435be4b346f610294cba86013cb069c26f6278592a2a2700693738d4b3d393c4a7d155891b0ec6ed087a1a926e20c2b251a9a909459a45758312c4a0c56cd6090216947e94e25792d00fea83900902e07c18d289a9e60827a828d4c4031afac568d05104a893f26a9007c123409c42472129ac1214715b25cbd29c0668309391ac02534d592f9674dc713680274324109f5d251a5cb789541c794d7392afc621b81c659e7557028746e08de67d6543415e2dcdbf5b515373c8d235357434b635032b8143211792578cf6953d603cca51f84c2a1a3db74942a123ad72f134441cf2b115a5380205068a3ada35dc4a1503147d7233ac96a3309b4e542c0f76ad0440b64686cd70f965ca8098333cf6950a9456eba50f290c4b5b71cbab156e5072fca0c25feb143e9f0d02369ae7fd5d4d270ab0ec48343d7399a622a03c644353e86a46dc3acd48939c4bce023c846bf14172463425d242a0b831a854c42472462562b741d288c5e4b9f2ba48e680e250897122a72ea5aba6d2428cf6b9117e6688819b560dc703 (by decide +kernel))) (s 139 (s 105 (k1 6 8 17 0x32b5369d5f94a8a6a860b30253d53246c12450131246c925cd43202f25fb4095c16e05f5909a3da0453e491425fc8865d6558ad580dc68515b8324843c8d3c04895dab41b29b22ae9b91a01297e98ad6531005316afa8e9b2a17d6358cd5a10350b7e865897b0890904ba3532c9114d4b12b65ae5b46a0664206190e754831b0c56e04bbc28d4c1999960114a425354a108819c7c0c48a3 (by decide +kernel)) (k1 6 9 25 0x3c9f0cbca1854d4fcc4a91002c64635854a7ce04146a355d10966851abce44629225cfcf621454f20011974961c6d363112e1a8a92056eb4185436455519ee45b50889c918c41a61c8e94a82924da488ad18b3c4b508842b73adca05773a78b36063936452118a48a41500e95cfa620d6143da6c53ce84b84b692cc53a35781aad62c59fa7ca04de54b9fa1e48d46c98aba68226af8ba4955a78804218153ca6b420e26488544dc682bdca507206a5009b11321c14f910828e4675aad10d525eac3f551a12a9d1ab69b2c90d057e48349ac784f77f21aba7161c4ce8d06adba4b2c8fcae2102833324027bdd354a29f3909eef56c42da0269942e60d3ebd234fa766443e6713921463483468e90c3e794d654759aa12b7f2ebeff48de1e44341ac4925cf54b9af25082f7a858f3f4a714fda4a66b2a067c58cd56f14909454da60d4e5de20a9200b40b366819f952c0d320c53c38fc72402af47f4d7315e494c0f924546cf92b02834ba50b9f2ba51031e7991a2a8f368a8a3ae674c1b244d8d81c8ace770c8e87cbbe589c0a0b0d20c0a1f38f765d04691e0a1f0837968f890352c72a7c89aee49455dfea1524944ba294c1a75c0a3106b555231a14fc9201399de649c48e012eb926cc921fe12b0a7d6d4f154f51c1035603 (by decide +kernel))) (s 132 (k1 6 9 21 0x18a354009e8b8822836fde7c4114d4d8848163a13720588afa2acd6290b822d22e0c5034162cb8d5075be5350bac3e29ca9350494c2686aca81960875b60390595b481b0681c6a6d4230dbf79d0a95384be356c332c52fcda90c43661ec0a5969132122e9a986ea6cb3dec165d3e904ca29f61ab8b40341582d0e32db2ae292336839f4f8f6e2043c4a09c0934452fe54126fd2d280d2d48c01054890100de182b5230af52a51bcb1c54917c018334630d46b6586a3782973a4d056b2b843c4c1297ae5f00ba54212eb6a0cf32287637aa1ac7b8d01eae96c41bdc1b9b386d372c6111823aaef68b1297c124142568094855c18536598d4c47671a525e6835463101e4110959d782ae4c1ad5ef649645cbe2148b23101844b4c5a302d92dc06525a95c3a20b677cadaa0cb062445f41e716b9306059ae09a121ad1238cd8620b2c844814ed416d462a1b0d2b (by decide +kernel)) (s 123 (l0 0 (by decide +kernel)) (s 55 (k1 6 9 24 0x14354817801ecc0e15550338a3ca3178748e3910da070690256de0a7048680f4029aacc91c8a7215a54a087e390f5439a4512faa50e52a520c730287059552a54d6a3685d4d0d2474bb455202bb19aa93a828f79909104ad19aa8b0d4e4152aeae00fb20824da7219605927289c53e384482052587c2a51bdc061d3920b649f424cb8550159857344c2490955ee3c92290b086d645892a8e40260335cd0dcb7af12a9a508dcc92bc1e36188250b558bdc8941f3b9835224d9a2266610cbd18922ee04d1a9040cb2ac7229c3c3702ba9ad4501da65b4a4aa391198452f15065234ac193c152fa4681023972324a9fb4d1a33166083892a620136b82d06833b9c72a2978e172e791ac326938b4ba1a0660491d57d9548d38117e4c562f245ac620da2df039552976019c0ddad0480ad86b9f20e1159c8e648a0293827071d02b4cfd15292288bca89d5e384d9ef9d424b7dc3ca229724f010217094a2a8e68ea690e0e51082529eb71150223f212cc2243dc1229ee83923a2192c685745dbe485d5e3ca3d680a0663962320eeba8a0d2184c8e6881b9b53e27329e036a300baa02674dcf0c6a0bdc904222ca157a922e00485e0d6912e86b02794d6aa4c2a22057b59d66c (by decide +kernel)) (k1 6 9 22 0x6ad42390530090a6c9158800699e093d60852e8480b89b0a347c865d582a0978e2b332f2b5b8d74521907baf04396420634150e4032e24015dadf202209e2adfaee9876a1b6eb858c1a1022bebae5d06814f20db84ba573b94942f158304ade79f5f9050878c1b4c161594ceb549eda10de6ae82888c34ac528424638131000ce0f85d1ed12fa5202a0f40332ecaeff4254c9a51e3f42541d46b6ad803723ad10e4a0356c91bb009e989dd557a1d704d116814a73e8a8c32dbf555957b94a32d13cb28e781291a9fa524f0aae98e45f9dab2523d624a5ca992e9ef32d0c0e9fe50f4a22761edfa3278c2920a8a316659a209f5874bad054f4fd0e6b9992c70ba1eb81e329ae310aa0f9174c375e2c2bc50e712292c4e4720430401e88c1015056b96f0c92af77110f38a78848030e15203016eb0724ef1420d646421ed9557372a0e0d3a648d47c935a6710708bf21e4d61475e0d3af653cc40a59624854e24175896225f5e34104320f91c4a359a14fd2e5c4de6fd454ba5208dfacae5c04a814d02b3c5b020cb9af2851a7bcc8b92385d28b6397031a665c9f900ebe51efc3950b84cb080131b442920f72172cf164852e79f574c3a5f608e2c2bbcb30c8479030df4055d111873495d2fa7a9e38141086fcccb1801c3215f8ee7d7e50f579650560716bb7d264fcbc6a3fcf90d26b3ada9b5033 (by decide +kernel))))))))) (s 123 (s 130 (k1 6 9 23 0x3edf25e30118a7dd48c080cc5e2cd83320b6ac4c64d32de982f0598347285815c845d49366a3f2781493bb028eb2a131d28311afc24d1483e493c7605291d0598ad56204a0a61bed95027bb48306a5962c462842989c7e0e60a69403fcc1f754008fc006b6a80280b0981c7acc896fd09802d3113d4304b8b115a8005050584432d38034888e02188588d5ad78836074c1b93c5b142e202095a19860c9280c2787500b2d29e0802d561cc931420cf6c61b956c10c7aae28b494a5b91cd75b3e28eb40e5e084d30a49b74b4a4f0e4c4ea759852765175350a48d422708af651295e934d45aa0a114991c5104b46591d06a5d5e34284da89d5c02986625510a61ecd4846e583d2d92a40362b819e5c319583d1038cc120ca757b10a81910a1ac08968a9e27842a8448048b30e609820ef04ea51b15d4638cd10c9336d847ad08df874ea61d052dd4691467c13a884d3dc8574a3422190b9ecb3e29469403a19c98a4dc882632dbade421cf059095211c890332f060e1d6859554028522c41f8a2e4b (by decide +kernel)) (s 122 (k1 6 9 22 0x5e5002c9c8914ed474aa31050ad53e95d351548a19a80c588256fd6f3184cb2e8a3ba12681ab06959923397db10a1548ab0b83ba509478ba5d031c566b34a085a3168b75a8425d2fb2072894e14990cdd049c7096e930b9640f07995e61e28e98b45a71f3b7900af0906a34abc0b3eac96e9b51597db0ceb5d4ab65a7f0cb607562cc9449434019265d0c111c83b6820012c8af06f5a2a092cd64292f205d36848299a6f3684803566ed92b3c652c6ad2acc940e79d901e0fc68e49269e405e60ea5af67d6d12d3a496ac16683486c1602489cda418a70961882d33038aa676a6607007d4830b11bad838d03884b474fac2726d0530d3241e746a2704984014084290151592c1e5474d2d3c55b1eba2bcc57add7461a2cb488d23e69c61b35c3874266d75912073eb82f97e9880bd91d1ea08592c91ba580dd4b3b5a1271fb8011aa31a4f3e9299455857566926182223a7bf2c8e4b28e0b0990580320a4aceb (by decide +kernel)) (s 142 (k1 6 9 21 0x1adda318701250725b61c96a8884446268a3648062e1275a2d8d2204c3aaac86c042d07582682cdead3b58497f1ceb96087c69a4cf26644219103aa145e3a540930c6cbce8204894c1cd1ca8889961191d88475f0f5b4166e9e9ac4959d68940e584b983e8b7a7650db68b2c614736ca79978892c2d25863a68d51e0c5603b008a300b24beba26b3667a368e14c9d29a130ebac8540c415057f688e49f8ab66b55a6443282b41f29178b1431921561f24c48cb229a5bb37522aa629a4d68108a3b510c5a4d00e56742cc1263f2192c44f032fa5883da5452c2e6b181c93e4c94e42190248f934d000d171362cb3a250cb0b4b13a4030a07334996494249aca41ecd9bd98744bf49242147836ae36c1e4c249d512252920a94463c1959290cbe80844f5133c3d600089a21fd901104d142690ea51930021300938532be782a101134d154bc2845f0742ce4680c43162951f4921330e75e385520f6b14905241284a68907258ada209b82433248a46772a144a3a5a21918c0002acbb5b44f21f1ab6801326bd170558e1566475a225f81243a002304c84f944b65b16e9ae703241e169cc5224f26a926148ace56670ab0e9032c3fca59a2b994c54caa01be5c82ce72643adeab22ca2684e411a96341ca14f91668444d50cb46d30938e441d17cb5cbaf6a6542a2f608b2b1a832074be511fe5d39d46379a9c12ed58c83e96908196167b56993658948212ee47e0b07f681a92bc1853 (by decide +kernel)) (k1 6 8 17 0x199226644801d85c9a52390892386ab44907a13b28b548539006c1691d68801279370b7c8aa0e43b0e9a6a8e55d8e43a100a72a14a50474802ce8b25904280b2f8e465a1483c020d56d6fd6ba883c03b05875f0d94abeae48d7e849840a1159e56864093e4a3e0845692e413e82c7a70cc8ebaad932c23d815a049629c9802b705403a33705aa70a624cd6cf140fe7e4724894b2d5a4c516434d782ce485341e0ce6d0d290036d3742c66685d88249110656bea09590c539500328022b1256cc58558a4b84c6a0c90c8844492222053b3e9053b50500ca263271814c88cb6b45c9ce60865b37e86f65280213086e4d2e4b06c3 (by decide +kernel))))) (s 108 (s 122 (k1 6 9 26 0x34dd223ee3196f2c97cda23a5e1ca203029e44602700082257a6f36a0a4824c8252f322516a519e45a23a15178c14c6cb6f2a4d4fad2548128615e332b4fd512159203a4738b0008974ce9270e9804219bbc421e070a988dca3e59697115542313894422a6d43a0130096638ac33c369aa944b4945f5a4d52085e62a47d1119157e3acb2fd69316a048bbc1167451e35f5404b49a8e99e6060b5080663d4a14820cc41a5ce85b6413e40c412623a1110b4b05891c161d088836b0095f0dd2222a5067a1b00cb6b4acf1d12b401cc2c47ca1c1ad3d951d0213a4ab2b2a411ae9d78d4ba4108018532e500c2c19a850fe6a69e6a7c12cbb9a80e0a0150e8bb769681474f241150a688b600f0456637ae32a90e60c04a704070a8a33a2f2b3f50248740a01172d40c2afa0a40cac28c644acb52d750b919ca201532b3da044e2908e1c483b50322ae9a49440e9a3653a2d3b95cd20615616036c85248ab74ec42a2332b3a006c856836546e740100ce944404c0da42d22f74a8a9665196828957462cf86a0ba6364223e83cf0b221085582f20415744e96ac1996d62203164e1b44c3242a280022b3a129336889f16e3 (by decide +kernel)) (s 146 (s 124 (k1 6 9 22 0xd699640f01a615cd5669825105e6c595040054595b578b12ade2531f867cac33f4ec2d3e4880264d5146d02dc2c42f3e20548afb7d040033dcc08c61c41ca6169536c1025c6439b8c12ae4139f9b7dd470b44046d270ab11bc49a5a1312822d923684bb1c6d16210104d31f10ede23531e084b88696319a844c5ab3c1106ca9c43ad482238f864582d5ee21cb28d44511d287340c0c1c23681243e185925c918a465bdcd06ad3a9c28e18f1866b5c1a2a9531043796346841c7c5864a919406f822a6931ec4e23851b418fd2cac730565f272be92cae3f239ade8210f20789ca824628c418f535dce9c3cba91191c6140415657f89637a769d3a132089358f21674b6ac2a99ccac8ab90d2a2cdbb49420a7b2d216dc4b1e5680b3c416d97c1105504b48e100070f00105d73526ada6e3f829003d2041104d7090e19cbbb1fd4a414e926b2bef042149e4b1aaf165e214acaa803e0744e7abbc11a5898c9483ce0b4e2b31a006b39dcde0c6d27a32bf05bc8f5804072434a06f28bcafd50a04820200619460c7cceac5e61104a72f140c4510d68169853 (by decide +kernel)) (s 82 (k1 6 8 19 0x84b10d7163a4e84196971c6b4e15e40c63fab72ffa0840f44e693acd20517129027c050d11e1a6647a35311bfdf48983431ac8e9b10e744f1c23a4c4b195f678802062a2a24c8565088823c54261b818dad35660bb4416b0f722170b0f8b0888cb275fa2f39c3a58621c4828bd6d1233c16471ca8001a5cd18534b0c56cb2ce84186e5e0d320d0c6926d4f867cd32290f6d2601c6d649743000164ae385620061a5394688843a78038a07ab506b4dab (by decide +kernel)) (s 142 (k1 6 8 27 0x12b610e3318bfe1d209d4066764a8a0742641689a78dd42ac682c90a3c918cf1a05b9338ac86481c6a429a67a22610c49d1c70c344b4e6b99e920690e32e2415de6842808c0028bf9ef33cadfb4540a4a0b1c10f429f225c051434868452de20198c668f3c00e001059568a3198f6a106e260cbd43f04b1306a68294a09c0a874002aa46005a7f41d04609f083459f840de577bcc34d4c000e82cd688d92950d7041012a0c163ae64cd1b9de08547101000e64d6b422e1334b3f02a290082d2b (by decide +kernel)) (s 112 (k1 6 8 16 0x1cd8fe6b3698a92546270a3b6b10a84ce200cab4013407f026b1693c4b340d5825ab492c5ef03a2a5a9c619588d50a4adcd405024272680095e5e0b95c4d054409c0021ab29bd5a30f257a2f3428182991198c5202205c06098881228bb2c1ecc11a9e048e5d7256c32159ebcf06acc11a8822562aa30ec504b27802da6815170b0382cf6f118ac124c967d14504708ccac26c160092a7b1012d0c601a415d6656d58b3 (by decide +kernel)) (s 152 (k1 6 7 19 0x306e0c459c12008e5801595002f7ca7cf170c25af1da6669938824340e1732a41585501f003d08150b0846631520050413a57d930e592ff245811946b448cf887007c102a5c96b8430396c41839670a4b609855c055626af8bb9b3ccbd89c13839d11c4e317214866a8e08e40046b92d2d8b52348c503166e3 (by decide +kernel)) (k1 6 9 27 0x52539028fadd85ad854624714a405324470400e57419a1cb656ec2e10473d86ab58e20e94b83af72d58056332bcf37c62509804d5c028e88039834813038f52c2c78e385f5d212dc8ca034ac80b81d7fe4b8c34225cace472088c726a0e705525d832a5502e1624884b5c5e938d95c40a6216b0b9758466365d2d259c08c23b580aa0b7183d91a5fc1202da318202908d96d9605a0b354ed615a6ea72d4802aeab4d804ee069c134aefba9c46413b22ce24f7acc131f600bbcd9ecbd5e251a4211865420960877971a5644c0a3a6e3608841716dc41e40f99a307a915306b8cac58c4cda428918a3cdb82070aa7ecc0f4709205691d344ca6a8b49ff3b4c33b204b4adc47328215216c7d58ac9179826b29c6e9b2412eb4d2b04695de5cfd4a40cd8b27082d25311d232266110b0c370ccd32629904dcb19a41899672054520cd9efa4c5fa89dc1532a0b0879032ade9d2d16d9b45b41779b214737d256ea5c01ce2ef97442b0bcd674cce39644de350a982bc00b68269bcc4e132999c72f787b7b2639981061283a69596b36ad86f99258ea2a07189d9e27a565add6985b7802094c02e15684c0a00395a6b74e1d200071ac54400e8d58b32cad14946705b5100254145e0b82368802339e64c8005bc2cd113288d5f16e3ee6c9b3fa890881c03f4a85b2c9c106105306ae9855e404db39bb1e98e5f53 (by decide +kernel))))))) (s 134 (k1 6 9 23 0x196952c5716984243ce02a0ad0242180da8512580a46c59674a4890e984bcc000859c566a25978b326ed6007955fe48117e58823407345854da916354c712904ebca85434230b1498b0540afce3380529191d1c9230003590018ac0162cc8b9619b42c72090ac9cc053169311e7382666135c94e9415c0008603680d10425a00417dce9a9aa390d50b2de511d1c8a94a1506a38a4546004136b0b667d5a3e08b45802c06f2df302aae558828688fc3da8acc1495a0520c40674da12c0ccc4634f768f16ac45017953a08c494a72c47e2875121a71c02f8309ac99180e801488b398b371aa82f0b0daf346a63b82db1aae0f93a59505c49a6600ca8871922c3e8d211cc2f05805f9352bc52c6690d28017c52e8535d69c04939a154d659106a2b398c2667e422756c37a979934cbab6ba985f0aaef2a1054d43a80134d2c9588b4d224c34145555ac71bd4d9985cae0c47cb55e403d10b10427072b67c2f2191026113333e38dab (by decide +kernel)) (k1 6 9 24 0x1376b83000a932f47825a638c912800e5226d233ab61343daac7a2107e100ce270abb1927084432781664b5798cd01db7b6ab3ee690599066ee315017deeb77349c556492db34b1e02cf06239fc7ad32e9cd198c5e045cc803d55a902caac6595640979fe7047cb22268cb1ab30a64ae57dc88942a09d2b4de0072c1bd7a941a4031865f540a878a9cbc29e96899e35465e740015449cefbfd6df55d8e56cfbce2d1519a326e8bac859596729f2a5816939a8de22f0dd141c88969eb35aa40402ccba2a5ba5df8245a19af47e502aea866915528e539dc09a585001cbd2320bb1d2d122242ef98831a29d3f94cd0e7d55d7e8fa21ae1279fc4167ad94269f5b7d95d672cbc80822d0bc78a6404aae225dac1ec7e55510c8a0084867a118d7363c5d2aaf18a0473c018ec1163c0a70a416ae9e38b47e6b766429d1390e10f065a2eb6810829b8e2b6a (by decide +kernel))))) (s 88 (s 105 (s 134 (k1 6 8 19 0xc4b066580afabab4a33ef6ad01b0a68d3ccfd3b1e88dcf265f5247e28822481663568484614835399023d14b61e960352d4a298400f5e5644944015b6414f4da8471480b6b0de69b334cd60cdb3158184eec92ef2145e351770a1566f739c984be1930c2d6c5a8a763489e40635051041928d6e342f9545ded0b5604ae9a9066672ccfabbdba28f121a2011cad3e28ea79410131234b504d58518663578696acc681029b8f6b (by decide +kernel)) (k1 6 9 20 0x1c6dd6725043c1347256843a3c48430d52a034228f22171c969976bc6093d749a67326a19a54780720a7a12c2c49695a4238f53a5697085d4c2b0ddd190c6b9627e5096a0614c9060390900d12f272053921663a4bd07f4f1d8146221ee5245145a2dd18b1e97a9ea5035c547d0dea422065883125a21c7e68325639111689203c979aa6f333749a840a2e5d352d093f0ca4bb9cd0a56a2b5ca71040528a0d1933089a16e33660fd592b0f2a485bd256c50086f412c6227144ad9284e2b20b0a51603926c1bd182d99a4b5e4bf999bcf82d8e2b3c28ace27320dc97a703bdaac3641f3cce59492ad24cf7d08a1100968c4124daa78571a86471c725f5a2de6e37ff1e9c6d21a60d8d4924b238a4125e7de6988a492386c567fce29398b3e4e12b00ef43031dd2e390c39a1ca286ffb4c6848b4692565a08105dab8602466181da846189f5e4834fa18fc7103d159c5612730af1304521b3b2616bd0364d593d36037d93cb12646cf20e30d1637e9698386382fb2a372ef3a429320de1a4a2d43780e46cb282f091a0a34a399ad9aef2a4c66d7130a18c169ef5e081c988a124a40163124b36026404bc1af2866138d4be5e55e5334e6d5833 (by decide +kernel))) (s 91 (k1 6 6 15 0x46d8e3151d16f9586a6861a525300c8a7d32c0d38c2cb2a515d790cc28e76629a94325ad4ac658628ecb45a444aa6350d6198a25331da7c08301c1a5a472c98be884e61b38b (by decide +kernel)) (s 119 (k1 6 8 19 0x1caf41be01f0c8274a07015466c5535a941acc76086d036091c20c14e8388048e0c213986ce2d730c4a5304714b3094770750721a147074acaa10c7c383a06794e2362af50dee23618c6b655a18c743d01992649c01653e2a4985a02711b3167a4eced259866d72404a5137c292d74e1b0f8d425c36b51f10baa48469f1a9ebd181059a6de60120e1c922e459b128c83a90fa21e0de26f0fa09f4b5163d3e6996a0e0d3888c820b24b4ce1329a34182bd6975020cd2b2875a2d5293cc08723a12717059cd6ab3e4a2905c42dfd70ae8327dee8d8d5e5138f4419302b (by decide +kernel)) (s 77 (k1 6 9 20 0x8b64b9920867ca616aab168c8c42472165eb118a4c704465ca7d921c06f71cd86d61960678a6cce542d2a115c980a5086a69412a8d8b43394d26d0c502cdb2e0c875c93f1de4e8c3532a179c60a436717ead7bd315efe2166d9aad2bd4d99a7445388d984e3653613e19d4456453885864d1ac7a3861a965352804c2c9c969c433829d775a01bf2d1cb8aa11c34aec6c911340121504c98c4306af96c9f4c706cf8a6b39b8b574a0119d2a19e8e281a37aaa290c0261c4b5258ad6de849595cd9c4c249698b375d2f16686b1b0683394895def860110109961f135713586a5706e84dacce0495994a06ee4246ca53f1f11d705a2dd004ac4a15b8363924d0347ac813268e819dae85e30c584e648f5a640b204c4628d33c7afc1d60cd13742c31aa5f11b1c6d4e16d118868c0088310a1c4a4bbf1244fa05ae06f744add55ad12a4b45c390374ac2ef688606c4252293f2c869540577ded27c75e9603 (by decide +kernel)) (s 70 (k1 6 8 25 0x46c8a44a1bd2c62e77b0322978f553e48c5ab10de53c0b89ab5a308608d8c871eff0bc066ea0dd7bf54b3c4535653654acea36a13d2568d871494162cf0893cc20cf4b23178a3806e44ca72ad12bb226e634908ef6221a61c6a748d6a72cb300cf8989866439bc4897129b5c4ebc4d5b8e18e358b7a490b30aec6d50374ae260a731436da634b985347318e62d0932705bf1441889a179db4b6a96c4640a65b586f712c9c220d2ab067d9fa58aa11a43ddc2c0806b8cd3e45669317d00872ac71810c337c2110b204756584a029db34acd21906fb3788b805e228e31664b5efe10420c415a315742cb50a21675a2af36fbac0585a12bca779baca49603 (by decide +kernel)) (k1 6 9 23 0x51accca1b17855c28a7dce96b445bc7c0c9959b11c02f250c604c16056b9e211b24b4d2f1f668683af11424e2712ce369f22bd659a7711b547cc3d488443809c0fd2e79630d20a8dba4ec028aaac7bb149cc2dcb889980ca6ad2596469a9ded6906a20d24bab06e4455923668cb1993b3010e2411c51875308c8ad1e29f00bbca1fb4a01bb0e26a57b211a2c8b5a4c0ebe282db3620eccf0f4927a9f147aba599068c2b3e179ca94725a22031795483b0224a182c601590d3163659cc8629d128360e0198d26b34ae4f86302955e58d0041666906e21080433f8aa3e5f0ebacb521ec3e282f5988d6aba300dc2fd13484935a8f44e41fc15038c026f8d0e5c1a84c96792b088c2cb02e2f36b9183e5930f2ca61fc9e26a4a4df94ea707c766264bc9e99c3e6171910e1a8f43e71651d985c381a8f49d699e84f1ccbad214f0962139f48d9812aa842f5a14ec8835d4d19dd9aa64603472d183394d977a71e799149ccba86691ad0a2d3855f44706019e17e910fc5e19c09c0134b8a5994c07b35e864106154c4560af43678b2ccafac8a0e43384500849dbf383f8c884eddab1dea8dc7c9ba493d218f5b01da6cf4ff1e8a0c7c03859f18a438a049c1c74b146a365d49287a30e95c300a3d3463fdd635016ad29139bd218f58331666936690d01f1e13d302ce901226e1634f08f87ac08060a248be58b43e5f3f9d9be71290d98d18013d4d743ccbd00b42d13348092caa0a763538a1bb4e059e1125aa4b49e6cd08c6805434ad4b (by decide +kernel))))))) (s 83 (s 158 (s 130 (k1 6 7 18 0x4ce31e82ad7b64c64d12a0fba816b60355d05624c91211a0d4a522588f3284bc78c7a8143d18a08d5082d46dd0f0d2cc22118cb1c8e0056280cebe9a5cc61de41284832224898e490a5c712aae1eaaa3556e7e41207aba196308056c3648f386adca43c05a002522c69b47f21c92edc087c20d8c7a40ee94172451783 (by decide +kernel)) (k1 6 9 23 0x89a2e1802800b76480aa8280586e12593ee24a32aab7a8ad1509460e03454ec4630aa1e669c3bd051d4916d62780a528024f40565b24039586e17b8ca687583468548528e4d0b6b0d2b3208d8888140a8840b67a49193b36668a04b7a301509e8099be128b0a6049e5b1a89a5bed31d6e5554b20060a240156735c07c23f5ee4a4802b0b2e68f0035498815e45982b22c93e01b5d5973c210290506662374bd0459319644c51671a83f0b16c5d4b009232e0542033ad86c9114d006e812907545632e3ed118edf4a82e39169087c263f19b88e09e5a24b0605fa4094c9a03a9651f04bd22307a1d7080a6b8f34600248e16ed1141056c34ac69a2a04609d17c9344423eab9284973c4b3008d2314d016436abef761f02b08c3ea2523ea4030d520450c00017d534d5354e144751a813412328a6a524ec44897df200f98d757758956846909f4d249d8a405a258865604929eb39f52b4aba5afcfa2a8e1f007437c8281553b34074393a9a5500d4629a2cad0812fd26160e2b6aff3e5002a2a69d4190221b14c4f005230a5ad93e7503c9a15393d5aa158e1341e351e814c3b5028a136aa59f4451d70582412c5657402f7533f281a0b85b7a8c4342be9bf978c2b008e154800540ebe87530f467056781e680224d0028add9a2aed8af2ead164be0499004ea03a0f366b79a558958c73d4c35da4d968341e755833 (by decide +kernel))) (s 153 (s 122 (k1 6 7 18 0x13b60686bd952f0610ddb8503643227ca594c585540a8063027580618a86eb01c20d33d4148109839ce179a171ef4a202951aa5280823e98b25cb902c073970b5c08947a5d3e481f32632bf74a45098c47dc6beb28ab510ff1a909f31a01ded3e251069f808c5a8c4ad44e4ab80050946382ceb (by decide +kernel)) (s 146 (k1 6 8 19 0x3a6383f981308228feba422e12e811c6040abc0f40e3008c3d00fc690f28ad63d02bdc98f1632b4508a3e6820dd2a30613258dc944f5191fc21418ceb75203c000d10395d32b8f41075cd00b82c738c3208a226ca3b6b0cbed6b56e48bd68b502c9875c174b7e84b948693c4a2034bd32665056c414e76d178319401d22733f01e782e761140016f4194bcc8f4154404437662a3c212435dd2638581e0d77a2d315fa82673791443aa49e855ce5e84ca280a59415d2c0ea453b3c5b14c2020e490f3c86b80e928980f41004fc1e0fe31e2031c8f098f48e2930cb385a09aeab (by decide +kernel)) (k1 6 9 22 0x336820618215812df07c42333be392021078d3bace63ade6b570f8474cdef8810a81f3448a9f37995a39a2f8e4430284034d0a0b1a5ac96a13a893d4f0b7835eeb396ac0c8c5f3766637cbaaab74b130027acbec6b8420229310d18e1607558a04758536490005b72a498aab648172ade607161f422274b59cee999b2688e903d61606622a965311460007ccf2a594c400a00982f0a27504253061053e58aea80831f53b385a075093e4d387521632d98129c73f275410705e204ca01aa8089a2e30804d755b57cb4cf81478d5181069b541d7ca62a8e943d01656c4040a715bedd231028c1d0a85180074a1a9fd6a7488298b5fe8b6d083f4821a9b8454093101361a49828c40421075eb366f542b60928b4123580a4b4a3989a30ea7544a4b969d9a08945942582158510928c09b564b2435e28a693455421483d31804261d281fed03a621a9a00c4644146119f4a52b7cb9b9540813186e95060eb82c06c90afc2aa203aa2627d297579052b384d0f2ab1a6b994e10d08f114e88e87fb2415b6229a9b501068637cbf780759c6a0213146c414d2b (by decide +kernel)))) (s 148 (k1 6 9 23 0x4370095ad0f872e72405089a3aa0a9915413d59f5cb8679a2e968960e42cc71999b8eb79a0175bea632ab853d388c8736bd7323282998f55005413c645e225c30213050c8031b815b418192a50f4278321a6cdd17a62607414d59e7308798874933cf6412d1000b030dcb302bb5a2661a5e88771431ba408290ab0460d80576dc145c383ca2ca026063905ce102a2c08521c053021ced221ce56012a104f53463754134cc221220a956082afc72ab4ebccaa8ac3015d8c931584f5534791584f455cd6891bb4785cf185548a057ca3b44645e3438c0a13220d64f4856b3554b198c071983faf42b661450931719bd526910e6158e60e079c2842accd2f141a3d4118c2bc542aa170c0f00675833b51e3085064502a058e4c8ccbc55af02213240c8e1734703e31d6a9447e2cb8a8488cc91b9534341dc28d23cc4112cb7ac4a120c517422293d028790331be5455200919df31410445a724940419021becba4719241a9251b91d85c0606a4c95211e0e8b749142558616a0b874107ecfba1722b1814112381a97a6022c2d05619e16c91a040d088033ac9705f318e59b38529844286a81100255029843cb4c75a28140fa627a9cc02218c78a4356b95956d9f6337822b1487954a0556b74b2550f87599e0b41ab0ab0880c2a823acc8cf44402ba9a5cc4466ddb2d5c951e4424fc4202b46de0f2372869ec2a12cc6a966490561783c5365524b19c032358c92661071da9508752266301e53 (by decide +kernel)) (s 130 (k1 6 9 24 0x18d5a9228221ab2aa70c619f410524cd530c47254bc76b68115578b3b872525cd31a87c8a2d3d29628c5433a4a43141afc18d1506911138cc8988c64bbc84641120e4212bc8e9030e6b6202342268cf4341001b354c5157909e392530c76d1ec136b8f65b2a9a461a189bf06ab894aa1075c8e06d95040d4e4a565fc514a88de9944b35252c43e6e494c32188d2d10b0954347058edba80b5543a13ba912d492e9e887b1ca49f5d5d200f228e240de63520ae531467a1a11267f00b55b87552dc839a315e340302aabf20c12d24922211fa20a2a66810f9152555f8626a535c3208a53821c8bb38a49387852dc90f165e87282c490be451899caac6bf4b322f33db385020c216cd101a50aafc685cb963cc06ea81465009e63786efca0a5270004a2bfca6d10875124e5458510d95c3172e5d0d2d750c3719190afa03318146a79580d52de6a912e4a089ae0783 (by decide +kernel)) (s 122 (k1 6 7 21 0x10f52d7912f62689206628823ad495d49188d5459161e459313d4262ad9e00614e0d71814f78309408d45a594827c233c9f1c7aba3809213319a99f41010496a013800ceb (by decide +kernel)) (k1 6 9 24 0x22800aea1876eb435f39d5aa35dcb1590db5c808b464b46261dc6c46116185385b798c8801386561afe415322014e6aab2497000ed02dc1952d619d0e54a88e86bd5662fbb25d214e40282d894bc18102ab5bb3832c863b170f060ea69ee4c42a81181290579602aba98a409d5bb5ce05c2c60b12a835d680864e30fa91ae3564ec6a488143857e0fea1750140920d8b16f87003118202818c18272ea7035c09876a5948ca30c36489c08f9c0eb66603568439171c1921d54b8b434a193008ee4ba111f8c4aa2d08ccb07a18993c341d6611cbe41d5530c29a564533483d172eaa93424c459218ca18f24324281cbe0f08944c4a3343d8dc74db38f007c218cb8dd68bb045837ccd510397c4db03d980710bd4d07266f5198d7cd3350e6535eb41e33028c580705cef318c13c028802801d715c2c81e383cc90d5476520284eeae331e805b2913504f479d4957c2025e419883c2230f5552286c1f36b54220b71010639d024978f1c18c1dadba438576304b25058e4bdd54493aa8b70458360c44364c8ebecec57454344534f5abc229540e172818fc5cdd1e643fec4c4b2e1d433d9e70ea4142691995aa4abba61a4d338f380975452410b25b1850aadcb7cf91640aab720a7ad061f24422d1346288c3b5313404a4c420b8e301a6dabc419fab422543575d4b422289b44181ae3daabd123b5b62575581511ad057198a4d6996a754b721d6534f405a00675833 (by decide +kernel))))))) (s 78 (s 130 (k1 6 8 24 0x29f3b01ef60ef99be0b961d8228bd4dd003b106916201b98e1224b467104492dc876af0784490b5a089812dbe1e48bf2319d2258a0a8fc24252f16aa9a914e9864db73979d7d39691300e50c68c7e91cd4c1a23d288f68adde0e9000dc9f246a284168d483ee979197e41e29ae968807b106ce35179033a5511d8747862c556891e1879b89af8b5a355c570b2d338a00677239bcdf883411559d796835544b7afce0c68cf2ab5059c1258aadf2f44f96b38759160ce5221e806815a44fc51a24097a8222e863595290e0d00cc725c25c96942f30eab2ccbc9f60908346b319d7670fec62303464741c9201b8d0be2 (by decide +kernel)) (s 146 (s 153 (k1 6 9 21 0x95c4a9a10063d112a9d060a23ae21192e17d0484513d68350213a686a0c8ebc3887864caf53aec1077cac3d745d4e7992e08582d7881ef449314291e80604023478b81dc7513e59928933452590ca6f1168d4f4800607a0298b03ca3a511549460d683480b6930b6b51399d60b13d382c96c0f301521c0a5037ab4981e253326294542ab175d2639414800f083316f4766aab5446a12f80c0f4ce6596aaae8475bc120a9d21170c621071715fab069ba4a625189f98cb60892781576656f44fa08c6889285a517035690c8387282178f210758002c468f189abc899c575851dc094b953b9802cafd6c0160fc88f4432fc212f7314f584ace2dcc959e10c7daad04b4a18c6ba5a5439956e5513d299dd417f146434698df5813e1bfc87960065b5f90c11144db8ac3d4041a3cc020eab (by decide +kernel)) (k1 6 9 23 0x5370281e2d196cb718401d91788c71800cf0a7434e322c5543a970ef12b0898bcb945f8c042b45286cb2a3b22f05c65d181170d80198d79d4c94cf6c20b45cf0acfb34c72632078b5a2656de9ba6c51c0826d572260f560c6024b1502a3e87a2272c9b74b4aadc2f1168f2a6af3a93d3811e0d5a452afa0645a6a7f348278d21237bd78e5fc4948d6e3f0ca54a2185346b1198d3224105450e0a68931386a9512cad6be06ba349a445431c243618af970abfc3a5a84604e4245e4a4415289bc6a61b2e5152c18e57b8b4e20d526c237ce3d36a71f16aae74ad553f48559463d52211c46412b1aedbe070c1124d227afb2e372f07d98586525664f55e080e18c5585510526a8f5d56e0062b44244157a53815ae34188a72a22946964f481a431f166a65d0328d088abc847e37a31ad4033ad0b (by decide +kernel))) (s 134 (k1 6 8 21 0xad2a31f5707c00183a1ca371e393849383000e854a83c7278e007a035be424a5978d30ea8c7d0e8400ea634e2b17588976456729995c9387db0b04e5a23363302b408c3c5314ceab2be1d4c435659263b70024bc8adcb815fe1d7e4890047ce7d3029289af0440eb4e90fd0c395a62e9185504806b0308d26d57d4c69a27840a230a59c5a28ba1a2a4e6a3380a269c918d514cf21f24888e3f4a04409da699ad1b689284a79cd1159e51384c5c2e2641e88bc688c951a62950265703151894d44d35e2e54fcbc7f151284c5a30c168a2ac55623a9b57b5dd6 (by decide +kernel)) (k1 6 9 24 0x173f41ae2760073b0d5a127928ba9d52a788cb08ea898795073c0afbe2931eae342585e22adc83301afa3772c69e7032f4d41af85909e41960b7dd61717290dcbf224d73f9804dd8bcaaf1d4f6bbacfb5798485a4605464f96481698e3343e4cd240f0eb003439125020a4b409a4c025a090e882910ef5481d090b9ea8d6397125a2e0487485f165b4a82424c17440e9ea08088007504212ab9409e4256bc04396591fc9415bacc67358fc084a2ce6a81c93ef2fa001e3f32f261364a317fc1fc82ab7da4424840034c4832f81b9c13c6a871f80abbabe7b5dd64e60b74e065698088088a2d5421749516ca4a8ea77c529da37813f2c40a2020918f06d749628e5115132c9d25563d01902f92e543e2f3990e6829007ad16c90b068b6463d40002166cb5cd571097a008c795faa968c0bb569c982eb12dbe78bac1cf8b418c038d1953e5d6d664c53380e2a17ce4b1173438e42580ca89c1874b955603210a36c8228a84a4412e022304b80637adaf0b6ae2b (by decide +kernel))))) (s 73 (s 143 (s 130 (k1 6 8 21 0xb444aa1178d08885914d91b522c527048ac30c1cbfba342ab804046d960a2dd4698ec8c1c88255511121720fd462451d69b4b955c8c14c84434a22644844aab8c75a6d6a0de34220f0c6ecfb3e28821d4c74b4201d7994ac07734ceca9c81a91d6293945e0c19b32a6d0b3db08093515345e034c2df3d8252006545190199a418640e6cc31c96aabc3256391d5549c1249a4a4894bc80243a761119085201a020aa40480306e3 (by decide +kernel)) (s 146 (k1 6 9 26 0x3932051abf9f49477c971a151f68291ea1ca43875b8cad36fd1dee0418c81ad5235653d2c939c069c5ca5c35ef41a2921894d42a296f9b225252a9c09356b17d97e51e28a4e00e76eab8e0c83412cbfc08b1b045c7872d36b8161d643f2c4520d0e89231ff15492b238167435607c5957c960414954103b78bf0241573b13a8478e3cc094d1f9a35420fc2a73b5d9d790ba2a6695b980912b705cb9b6c665116a28c649b1c58a950d08828f46656e56197f19d7234083469a49a151acd1f9d93aa1c49c547a522fad92288c26d63b19544a3118b7e772ab80592aeca1963554af5a2e890c2198d1afc46f6454e5ee52bc2955085915382e12a0db25754a3c1a70d9c89b540420eab0572d3367dacbc430cc944c6c84f603863452b2f5e58e6024e2f57e683d4420626e315a69b618dc504a34f8d88c84b4cec1c782aec8eb0190d6bc4864654bf6aa8452422010d88f452516a8de259463e9bea8ccaa798c206289c407a1139783 (by decide +kernel)) (k1 6 9 25 0x70d91478004c2568abd61d61b408832f7a4a892f9ede4491559e486320843528f215221a9f5c5f920005492c95d957a03a71ba4463307094a65592d9e404b2c635ed490a3409f444030582038948b1aa89153bcd3b40e54907598f469f209035001084d1260a8209329573c1722908439340851e5432d24d20be0b9c195497cdaada212540f9817854526201ab5cf15492d249c860526242006679cca6f032a3d943108543037d66f64e10be0e5345232a7cd5154b248067434ed361e9c3015491267660b55b7ff25834b062b804f24af29e6f4c1a4b1f6b0b29e312884809e570abc70404497acd23563368908fc3221f549526aeecc08db493552ca68e545c246f9e082c9ab8d006534014d7e38c95a903b1d6ab18795e0c29a57ea61865ff541d90a843231b5c2d8bd88976f9610a2626a333426737235bcc2ace3514bc15300076305e189a3a40b04950a8055764841a6134c9086b7095dc68ecdca8b0011101a6508056507e933248474859f2c69440b6c744e1b4c24d8c72cc884cac5814c72c5c4448a9a61181508511880559c31afc20059c5229412f00781089cc96cb3092476fe47281a4432190a4a9c8d00a4a6c9289979109b2f1d880cb6b01f676f038916a8b064b55985f12250d109b8c79a8d8a8609328c8950a94d5c86a0f35406794114b4f10892327ab8dab6a0e5c00e4173ea7ca5f440900e32182b3078940b7b86315a692e492183424c23ab8bd66d070486902538d09953d6b75d3af20952701a94544442c80675e53 (by decide +kernel)))) (k1 6 9 21 0x10aec0ee5587d14edc045f90cfe112a82766664644f21958e92a44260b02ef608a70db40883311340f854120043f41ec21e35dbe05920cf2ae08430b4e3566a441a15ee904170c2102a1229282f38532e0e4bcc2c798809a3524b1f4c46711e148145be172f87e090c655feb59034cac7448c0d22625575251580a7f3c779bfc43f0a107a473cee0799d72304850696761937c18fe6f82a7098da2d205089d963a69e35a3ae0b09b79f1994ad6675657aacc1275296d5ee7af2e55195798f1c72c37f1aad6be0a440319e7a984436ff4b0104ca2628a68ab3c7631571444157584c20b585aa569d8345cf19d65582e11265e791cf0a0df1c0aa1d6f9900502734c820e66617316fce6ca9905ccd86f2a68f331f0dba19e4b4582f08553c4122c24b2ac073b4097be135f0158246619ed48a1e32ad173171148818514e3a9b67b28c64368bc183375c002c73a640092ca8848a2c9a993560a20115ab108636542101e153d2552369a2733d8ea0acdab7c5440044006bcdf2398819401da1c3bf0a8a010112341ca239bba97392fa01b8f29824b9630bed4c21120508a2a122028bc16302123842803f4bb38582f3070b44d583315dda21f8d514541a1224832c0940cc6a9c0d5e28b6125b91b3 (by decide +kernel))) (s 130 (k1 6 7 17 0x2a64351d5e5af1e6e47b0b2483cd2e89110391b1312d347f0404416f34420c4b7282544acb14c821a2a44a328635452078395861d10dc8b097f655ccd294a49e1022c0c3cba0037268b158e1219482203a0212a94223e438b4fc9e7209486db68825c8882d1940f0674e3 (by decide +kernel)) (k1 6 9 20 0xaca987199273542e1115b990c9810d08098a0fe022a41f4189087962a07cd688ac1d9a280c69a225e00a68c303d10953484d0c15108025799d580a8020625b592a11c69ce56cb72046059632b1ce5ec0c20327ab8c06c4adde6eb3cb912abc561b4addc9a34c92c61d4dcb420531498f0ca2314b8f28085bb8d938536986fb6f8e382524e75ea99083ada7db6710c3441683123ca0ebdc85cc5c9b4bc523d711986db0de29647c2014913c618ede1e47e110808b005a6d90159952622d752104b9940e32bc867920dc78384460ccef201d18cac7f310124d29b8cf66559d08c4c08ea438c0695912ad95d110515519e0c9481c87c58aab2feaeb8b4a4dad5549c0a4a439bc1e191538a46f409a271dad95d6562cfd60ef4fa055140d4a594d24675ca68b783c623a20f574c4a1dcdf0209b58b5ae3dab9aa4426f1eaf83caae09505a0d945b1f054c9069542eb2fcca1129d922e9a9c635d62c062515a3dc901485d9307dd45319a49099818910f0ec40b508e93239219b4844a22c1f0f09932c6056e1076a9460082b2f62951207228b895d441c6032ce912883cfec5e18323a642071e891a258b39cbe44102270f5f4c403d57e0b3c923d24d2892875e53 (by decide +kernel)))))))))),
   (s 126 (s 109 (s 122 (k2 6 9 22 0xc6e1f7025797949cba3cb0aacaf3a7306f8bacc5e5c93f2e8990da6b51c36d8c7aab13f3ce3cc0cc69b808fc209fdc5a108e22daa8a10c0c3f2cc6db2e9a5749cf2ba9b77b075d21b6947138456ce0a3daf55298455837380a8f971bced9c2df9db3320013a595c9d3990a5923e273860cc86dbe3c8d29b8d0cf4873904faa3b1a6c8fada83441e8b45439210dbd91cc23d705ff33c8d156a9015a4307f3d2bda34b43ad8a0b1663929a9ce184d4b5c75d57d2831b0d8a0d3ef625a72de034fad231b90691aaf146843cad952b294879a4ab61b7b2d6fb2fb1f2088b7cbce414335a0178e70f014d3929f24e78c2c8bb9c86d05c32a1bb64e0a5e90530bc30d7a7232c8521ba14adde560dcf8d69244301c5629b7d5f98bce1ce20ad161d0ed0154c14bc6a0f9e0c678543c5144e07dd8a4b034d0a0086e42ff49310b3c715e1427c60d293a92f36127386c23 (by decide +kernel)) (s 140 (k2 6 9 24 0x10d906140010b357805f489331250c8612f120662b6869340ae24ee10519908cca512f963f1d3dc9a376904146656b5808e39a9739afc245a31151452a9ac2cf057526ec6018ddd83d890bcd3b8c16969e3477495c63220a603168038a0572004d2baabe0ed3bc5989166debf3915628e5c56d3128c52fc6232e1b489e0299a85497e961945206f124929b0c4eb04a5d6e2532ab0a62b628595460a10030e8862b6a85924c588fc6cb699041149846242f540229030ce26a4dee302c620639288a727ec0e24d41a642cf9b9d694937d9c46210873ada61acd4bc395444c24d1d2022e56a521bc360e42d9e404a21c48443421f44ce089462d2947434121030c3cafcb748c64a1139146949ee31e45805c4f4a8079b7c5faeb09f492a02f331e49065a73 (by decide +kernel)) (s 134 (k2 6 8 21 0xe965a6c0e69ee370b6134944bcc87ce697a800eebc8af68f86c10a5c8d53047e0831b75178f2008d2cf804cd27462d86cae4010a4cd6bd099499a3a51b2c1290392495b66cfb9d9a47364959d4560a75359435aaa31cb2bd973acf1190cd6b9110efb9c4c7e22a0eb2fcb9ce4366db669f4439f959927e28c6845b6528c3f2a804145785f64a8886c46290a69508bb0c26f04b4c6cf0397b241b646879041c52108aceab3950c22fcb (by decide +kernel)) (k2 6 9 22 0x2d4ca479fa4fcb534c574a30d4ab2e396cb4c4349a4879187096f9ee8d8a47e1a56820c829e7b948f4b6b921334e4cd825de34b373102cbc5d4502883da449543069f9c91d2a139daa1db2043a82adc21cbdac4084469820200cab272fc619161126a49dbf4cbd964e7d52e689192f0f954067b5db70ea5646480469ce472ccf69f0c87b90baf1fb6e88451c2439fc963130aaca3211d2b0da3608327773e3f2b864557544d16d924063902e9e642ab21060631a70891983c7e18da2332790900c2bf5de665107924c09a25c9c844c1f914202ba704965798a9e3c560a555e1421c69b529426539645146cb4bb32bb8c3c1934828804785c2bf0f68f3b2ac9d3f0d9e2d89c819ed8a52f02332d2998d7da636bf7e30ae3ca227266817da3179898fc667bb598548af09c32e1768aa09c8d82087830489fcecc3618ae1f2ca1bae4c061b1c68fe1e157f2605abe1304660cb65b94c17855c983c6610c6b92d12a0e88889aaccb280a107c996e636ad9244c90634986565c0b1a35ee7e6454c37de4b0800267206bc6e586503f2cb2a13940b6429764fcf10ceb2949094a38ac332de4ab2a1810e408f544205e34d160d4370e60f0194a8ae1c527822161331004c07a9d22d42782cb545987219eb80aa29880123048d78024821f96ddb (by decide +kernel))))) (s 129 (s 130 (k2 6 8 18 0xdce118ad749c5af399b3605b730c00092f32d0ed0025cb6abc9340a77564bc5a8a48f96b5140d05257a6834a609662a86ac987164cd3887be6d6a94335e0a825eb4834c694a6bc6b5098000b6f11c96a19cd070e89bf3029892f3270f6d12287b58010c83caa0a45129e162b4c3d40ec8d2e6020a65106998c2c0b92aeb7777f7052c2ef1e73314dde64c0e2a98133e2e4bbcde6a24d76d123d70260db6c01638ee011aad70d1338b81b85af3f1c0a592f218e79f1eb36d30334c5acdda7115a1ad0b9a91cb3 (by decide +kernel)) (s 95 (k2 6 8 19 0x292a3586c5043c5a915b9468f1d905835632d2ae27b149fc168a697e3237333dc410323ba5e69de1bae524ac9a46f3ce2426ce0908cea6e00400a6cecbe039c12cc156918d515e58ddee99695796f25be5f22c3e72445959c8c58260027b916b2c1f8cb32c6222dc456f2509b2c7881d6ad20826212373901992ca7ab3c39c5e2a3003d20c1a73c50087a65cdc9b21788cf56b771210130728e3b881398ab562583321b2a0928be1b1b018849c762a46b8f269ea1b5969421a35c19c5924d8c43c86cbddb88732ed53834760f368c902d0071230521a01cba85864ac3e6d3d6249338007c419534a02ad389a3b0048fc6a5ba5289cde3510cbd0470f3e3badec0e71cf30db4602a31c8184ce26b556efcb (by decide +kernel)) (s 74 (k2 6 9 20 0x3b25b5ca288b74986d2cd2eeb1334860be8d4e2d6940909b870a861a43ad30cdc0e0d0195c85918532596e43b2e56ad2319354912cff6c8e20135200d7a95a54020960215a28d59fadf60275f4cae48de02ef0a919652580dda63b15a65257fdc1ad2e68c2664366803298918e159b2d5189592cc29f4d5a89b34012c0a62415bbc4228fa23069bad300c918ad51f4eaeb3f4b3c840101e9284959e97e30cc562a520ca90b48c9b6d9004a0659d31b69501258acfc7597afe7ba8671565080c32e06a330827b00a252d5d11699180538ad71821d5ed20c3903619c55fadb872d309e85933667db4f8436e9b4b7e50c3d2023b7379b941278d428d562d5e62a787a5d70354651580432760a78855c534426d07158f4a34b91a73baee57c5964c569a890c8a49e956ad768f9b931071484cfc273cb (by decide +kernel)) (s 81 (k2 6 9 24 0x189067e62be9b521b41eb4238120553855f08494339916a47852b6a85c66357022d0a8e6b7686dc0a9d2c115594b3c4322909ca47aacc86d2494c29b776124ccdaa49615e661f1588c867697a5df69a68b492027e49b4993c7a70d96951f0584ca6702bc45956cf746552d058acfc6e37d88cb2ae614d12043215e3044c9a64022f2ab28b9be5191cb242ea86d01bb15ecbdcbc49532f2fdcd0325fa694ccafabcd2aace665ce6680c4612436a957324f52b97c2a7395a79700270590ed788413bf8526ef74d9720e21436f54789c86c0456785aad9e5b5d99cf18b1969d45017c286c545caa744ccddee2394578bade5b0dcdadc2ae14c4a553562739189683709390dbc956f0c9294024978e1bbe52cf1c139244324f846436f28a4e48c49ba4730d908f8395e77585f90e6692cf193009c3b294e86b33c7024bb3cba9e0a99854d595b509ca4a78bcba56253ae05327eb76f2b5d15c10a6bb534af7a2c2ac862b499a503c213e596a5f5bbc8f9a178b22a4a2b139ab659896e3568d42aafd03c95914ca51ba9592cf1148457a19b905391a8ed65815d98b439d3c8b1469e3762a57136a968b5489cd99e46582df2aa2513199cc42026aab49c6ef25e3556ee04a586de170354ff3f970c85cd4a32a336e612143754fe6615965b787974b6c2da2c42553f1c52724683 (by decide +kernel)) (s 144 (k2 6 9 20 0xac92b8fa29633d21d14675a7043eda8585e178c3804a840cc22f169c707bf38550292d42a214df0f18dc6d569921e09867c3c5cdae154619cdf2b24e2305864c3538ccf2e2eaa0789084d06c9b5c2fd5c79469e62acf99c7385f724d12c8c93984bcc96f30196599e2f813351a0b6584ce2a20b2cbcce173979b643c21a736e63b4b82c23a961271324cca5b0594c4cf322a988cca165b2ef10d4959f8d72ecc21e404252509dc818a96902914802ce929c0645533fe157d391896fb4980480f4f3a721b70860f89ad4544cafc1431ab786c8c92b221be615261100a54864f23812d2b69999b055a8d8240452e0766b364553cfc9444e7c5b6d0a1116884c596d953139da5694bfa723251a408aeae3f726de1b785dd65b508ead2ec9a6b427cf2139aac928a29153e2e04c42761edf185c38a79cd373b7a1550ab5a82c93f44bda8848c613461a148a2afcba9018f5469d5c1592cc227206a3 (by decide +kernel)) (k2 6 9 22 0x110a18516790bccc58b7242129967c70d98738193cd90ab4af605cd2ce0908b554b1a8c9c2b240532da8c2a501433db2a8ddc08acc50a2b24643f1d8d43daa0b4839e158cce94f3c7f1e1039e5b776cfaa071b90d95887ed173ca12830be91581c624e6eb538dce186d7102cf35732797415d0842f80a84da522af7c5a21a56c32c26e96d20624ac59c784857567e341b2c99b8436408292d59c2f22c75b9504b42c80c5295e0108b7c4ef365c8d1ab4312082d3832d398e54968cae93ba086216190225106917d29990635169016aea5814c56a8cbe18299cca474b459cc424e2b3f1d3335b5c1ca9086dce2da438ed9ac231394b21885873868de3ab3abf8e4b4b4a318384a6b5a440c855682bbb2a8c1945247e3d54a0517864b4837f96facfd28a2d2f009e106ccc52c5e3081c3ce568cf2c999938a (by decide +kernel))))))) (s 121 (k2 6 9 19 0x17692d4ae4cc2bd1228ab6995cd384252a0b94c2ada5582796438b5dadc93a738873c4a1184351a518b8542a7a604e577c70ac6d7e5074d583c9c91ce2c99c2d16470195941c91380bb44cfe3734648c4b69b824a48dce3da6f1008e13306086b619f335bb5840aa4c165c70f9207b9646955c8ecce7708b889cfc17335a876e59ff44e01f89b2a4e2c0c47c555abe609189685c025e3c69a97803cb32c146b52e7330d7443f69402d8e724a7f0d8693792ba8e273c3f79210f290778254885adb2e73e64875a70c84a15ee76f14b493953645afe49b1625be4ef4e56e01a164b4efa6270870c69bbb81391c92591ed91f978c506c50015694c1a4a40a92cbb60d3042d57c8f4e2326ab7d4cb619348f9c3b9ef9272e9247c51a0cc74370a4166d499dcec1a425be789748182e72534947d95e5e6b272026c9c8a4a4e6b559bed9840305a5435ed471185b585523253c4c56c42fb94a30c99964cfe1a5a42169612465645ce2e42918326a1f320849551ad4aaa66309cb48b551031a4e0a4ab4830f49c980e868124a89a58374b738b0351e8c73035a0e1e2ae48154154e4afc7cea9838006a465646bcadb6971836dd1b5cee28d87f3426d25266cf022931ae00d528acb84db34e098a4096a5eed3cc1593284b3271859170db (by decide +kernel)) (s 117 (k2 6 9 21 0xa5da7e383ae3d7985e7a71b92524b658d5e490d49106e348abbc309894f201b2e7069b4d4cab671491ed4ab7c75739c82c526383921ac4cb761240341d8d4a4613089f303cee2689cfa224a41a6539553481c351ac3f9f5558b8c1ad409a796c5996ac1daac1232fc42dee71d3cd122d593289565c44def360f85e5484ded3a05d4bd840e982b3e00379a4b7e9f974c482c88bb9deb64acad81c827665552d10e7e5d60c16cbc878441ce0034e74c1c9324991306e6db02bd9e073ac3885256786bc6a977364e646420d406bf35069877790fdae4f129152fb47219e34a8c3465532bf1a359475f970db55ae4b62b70e1970e2b215abc5271e4c41c1e2506d76ec38532d9cd32525f2e14eb840a8955ba7369b24adc386565952219e386ead78cbfcbc18e6a969c5cef292609aa02fcc0ae658463688a4947054a0796c3ac707930a89cc92eb9c8ecc0d7240d30d05bb2f9859049b4c9192db5d05ce8821533c6accf6d30c3251c5548be78f232e180e2b (by decide +kernel)) (s 125 (k2 6 9 25 0xe1be7a8f5fe092d2999c7220cf68d1130e1be589e7b7cac6b7672556708b6083a51af38244f813491e5b166582b91ebf8944aa4a30a1bc0e61a5599a5b9b933295f8d46a4d7620c13c52bed237e96b99c0e2013cbfd6d6e1a261525290b38213df265dae5ebc22c546b884c40bccbd87e5ecdb2f6405ac2f0bc22cbc4fba50092afa1a61e4834e67cfb294aa072088982570050e497024c1f2b4a4e74c2276b05c98154c027a95d1f21c22ec8122482701ae261e570dbf57a400add8a943d5b79a7551b6d895c2568d296f131256148fa37059fde0be0a34039e041589c7acf9d2c8f0e7a00dbe5ad184a48b732008fcd225c9c82d476a45e4f5e0c96a9101ae2b29aac4a0ae3517a738a73894a7006885701482f138e50d9b9010999649f3d0f34ea61911ab (by decide +kernel)) (s 101 (k2 6 9 23 0x1636eb7511645b34ce057d276097ab24dd9f8947229107849b539f901f88f6f8919434eaf2c192d9a61d8be1098a1adc24b3791443ce829d9e43d1a650ab8b783c328a616db7af75a2dd22d2ce26eb6cb62ae3766ae0e5b25aad995b4dd3eb775611a8c8831678c17eae8699c8a627aab7613d81c0a6d48e1c87673e83462f8610331c8d15985f575c139f8d562653895e51d264c883f2cc64b6e8d6df692b7d741a4b239a441a3138ac75b258118874e033b9a0305d309955fbcf85c45475d5f03e6fb41c2d187c70637a994bcc67f11f014aea62e2c2d065de1b60e55ad6d7619616837e54d765cefa5e0043b91580cf8629f743a1492f381ad567001a7341a57a093887a31a869945e2b01829fa6a4af12ecb4e992d5e6c1f004cf08b7338592700683f2c89be5097b5d8e3e803e64677c308983140d0269d61271cbdca930eb584d5636e761232cf86390c6749c41c93 (by decide +kernel)) (s 141 (s 89 (k2 6 7 23 0x6b540d06ad5bb23240ad1ae8c327b9900365b831a6a04c573a86e42584de2954f98d757e3d5f5e619099dce1aa600666596a1a521ee536b748a2413d8141a0b3e94ae75b06b0b800ce2160cff2dc4e76b8527b52715749147cb23a16129560ed78beac18e49264b3c26edd8829198a5c5c1a95688641e436c06b97b9df46461a73cb (by decide +kernel)) (k2 6 9 26 0x43dee253769a00d6a1535ac041c7944d5a9a7702841c2edbbd3c2fd4c06e5cf24e784a16113904bb52ef84962d033c93895836edc1b87cd327cb6fa472250d2917786db64bbb8f26e254562be4e423e69234872d384ac1f02264924a53703902106055c7f03e6cbe7b95509428a1b6a719834d87e4c89ba70f8eced9f04a9a68364f4e11233c13249c2d2292491f08814f0dc8628adab4a009941e05093490998adca450792491ead33db8734a98f388c3aeb6e770d9b843c6f9c5745dc56b33067949099da8572154060f136a73be791949246d4c330c922510edd6b2b0b2e1b2ed8ac18d5d2babc1fd7692ee0c1e294b7ea7949d935c4e153cb0724dd856e72b8f5ccb13293f0673d9d5f96130c16a55a97706214908bc792730743619e3c94a489c91b76c2e07cdb969912415c6acf35b79a09e5e9096494b21ec72f8f4219adbad213ed8c24b0b2ef0dba5b22addb8465e080b06b9925a9246385a523090db6e794564aa40af3cea572cf2c98682437c5994a5c9102ee0cc227386174f97cc17d8ea3944fa02f0dfea5937620b361bf80182c2648d26e0efa0670d39e59130198d524e71e439867f0063765dbfc16613c0d49ea48afcb1267156e2eecbe5f0c2436db8c1ab (by decide +kernel))) (k2 6 8 21 0xab9442f26632419e4941413cc6dd068bba71980c21e4dd8c765810f6e08a191c2d2f2d884d5902922462b3ab4e0970b42983cae85cb60d08ba9bb4b3f9f03e70d806ad3760a2f0fbb961ea6413838d02670c9c35068ec1ae1b63c4e21bbe5dd27317e4f22944ba5678386ead2f38597aa00e2b79b17c3692e0595a5e251149704e644f54fbf5e44d4dd57004560ce17bd9e5504f7a3efd7b909380aa73c0d04f24fd66069e89227bd0021c56ace1b62932148627bd2138192c9819436f2c1681e2994fb61b0d1c7c4615685387d3cb386444f7c2f0f23ac89f84219312a467ba86c635b88c0e71794117843ae84f6ecf515e642b8f03917a72cbb84c326ede006e5c2483318436220c9918383ae043c00fab4adab9228 (by decide +kernel))))))))) (s 134 (s 136 (s 84 (k2 6 9 20 0x44b8ecaa363099a3596d623aca13cd97caa5a18ca6b04205006a51360f346c00a4e3ada5cbe050269b0e986b902bbe097420f69521e6aac3e043548c8e385e0c17b932157bf2d72eb11e524d557d23209fcdbe21133026e37b8c40a6034a67b5924534ed264f85957076d706941d8479b041f179da669a89cb104d1ba087db42c906bc5264e545f04cf80315fbf08b4128619112237a11b946ac002e0d9daf0ea62e748c3185654c731565d5947540f969a0a445931c68d0bf6526af83589e8460e38b3da47867108d5a865f09804cd983a4ed4d1305b7e6814601ad6a48b68671b12827d5191ebf2e42e5f05be4c01852f3c53ef8c24dbc22b3df4e26814e8882268061424a5e091a25c20d267043ea42bfa3505bb64c0ef56932752fb851c79360694d168120e34f4841e0bf5c7d783c0edf705b3c4c1141c81403aa6a85bf423195535b4c166840501f6879945a0d1c297839539c8c0b (by decide +kernel)) (s 91 (k2 6 8 21 0x7a6ce3c720ae25d272ace41092315f5a30b2b460a4fa047578d289cc14302beb2f804f424c2952a321326f3db95f4d1a2208de926bd11088693bdf10723018d1d78ff45180854d4a83a9a1af582fa720f0097cca01aa6a8691823360334566d0972352e57290283cd7e8213d45d0d99d226e874e20847351493512262208060bb5359474234749d0ac9ada1af26e9c6a0a02a72869b802c870b559606f65314d3d7d05741275227166aa7283412fa93a735210d523794157b003658ac8649a627cd9a3819184c11c9ef254c09ea46f49ef8ac0055d474230b05b2ca2a35b60462b62bd95b9c28ca9acd6a72c958f581783 (by decide +kernel)) (s 119 (k2 6 8 20 0x2261918c8c1fd6b9ae4861a343b10ed61378529455be3a7cb2c0d4986d5515f7e9821f35ff382f5224b240449d6c352e491bf475c5035241829d09148093210e02edc1c4e365aa30e6bb19ede2dc8f3908bd237ba10d87a42955a921e4977dce590e82b319e476cd6cb83918e300974a5c622660e41ee553746043318e68841481c4e483e4d016f902c0477ae56488e04750311ca8157249f4da7a53c3900c9ca64266d352c2e4e9683c2cc8e4ac8484643b58a0e410e986d5de499fc324970e5c1c5c11b2d8c89c939c0cbc3083dd28c2dfae670c311e260118702a3e589e56d29be619c039848e3e40b5273920699a76e604a46a5ccd21819488395464c2013e638e4e469cd0603 (by decide +kernel)) (s 140 (k2 6 9 21 0x236891102e4027a921c55de9699c1a6a7284f23c341564e5426b4027c5be489091434627a1a0a700114af2a69c8908d5f5341a0a09b6b8dba11100d8809c8c49c94a422bcd4a8a46aec2254845af10b986523d078d0c29268c4862f29254e820db222626edad187e9722b3687515956561784555c36148bcaa3a5641109e69d2140aa22dda916dd80614fb2606f51f4f4246ae4fa8a9ab3fa05200ea9d3b79d2908ba48910291122de80186b54e416d1e9c9856a59e5c84b9514e4be2b007bce2dcc52b18869b421e8c0d6998ab07422f8e4ca7ad182b97ca0aeb3410a02f0eae9049595608b25458e2822620ab1c5bed7229028632664371b34342a42e03448a5e461a2c2d42e74439498191a8eceabfa7af552720549d73b952f2116020823dc170aac76e9c9a4155603d1b9c2fdb504554129cb56895dbb1d085e1169115357c766e381c981eb6b8d41a6a126ab16990c0b (by decide +kernel)) (s 147 (k2 6 8 23 0x1536f83b88470383424a407e2442b43d005206382aa252ae40564be5090875600a12ee6d0bca520c2b28484803c51ac47a90a43159c5d46056b504959836c80a0acea9a188221d8aa81c3004f60950827c1df4acb195832da5481486b05b5ca561809112a6039acd668d5098d391c681069c9941c52504e6448533579c4c3c5b195416843d1dcf5c0d51242179a222401a8d12914452cc2297104518a034436161ab9db0c105590abe8038a2fd8c8d18adc1e3f4026b2070e1388a0e5f286501cbf417d0d5560560ad4255772d2a0385fab7e8403a1a374b083c14ab0735da6861d780206ecc0b (by decide +kernel)) (k2 6 9 22 0x1c936f24c4263d2b0b9c5818fa3a70d6c338b6bd5386c8054c12430c5e8b1851ed5e255dea06008dda8922193993891bb4314b6ee9b008998343021e2b0c0bce2d073986f5cecc101f078d52e46bca4800229308a81a0863b58588a81a0860e2f2b0495344de940988ac8a83e48b6b4656142372445c03d5057f75a20d524c114029abf4b50c834d6384e68b4456502578222c84c07b7688b07310ecc0b06a9459352f434cc0913f768482b52e4f0a572ac0aa2515a32af807706c2e156d48e922048a2009684ae84c08a1138145c403b4466246ecd550a4855a24ec12854fd29c2e6d11157d6f3c2cb6d1178f5242650103485336e74dfb4602846d3757211406a309cc130c283906906c4d54ab58052744950160d797cd1c35032d405182b3020d93403415321fa53bc5302a72171a954c62a4c422e18939268a6187890894878a2091b6808cad0f50179bb3554ca0be6a18252075351aa0fe2822c9479a382153e2ecb (by decide +kernel))))))) (s 121 (s 140 (k2 6 8 19 0x14b540903967b8fba00158bd5e46f4327ca9238834aa854350aee84edb74aea066a692a610403da518532cdd23be51ad8221789d11dcc359557cada08db3c50415fa6d81445b534e94165bed24c4b8bf157daca2d04968c33b149a8d4ba5da411436d6eefa78b94d51c415d1a8caf988ef691194d40cc3055da28ecb21e21421b743b42bcd2f185d10daa3b20b51daf685570a2a11b8724a6071cf280b6db5fb08458c19102a6d702071290f726d11266c85f9285422044bda84021346e471032b44ed7220251f9304cadc815a73 (by decide +kernel)) (s 91 (k2 6 7 19 0x649900fdc826254b1096d982c19c715bac9b47c1ac48d01f92d4f4ac99c7083625dba5f4aa8212fa879f65294965ea996812489cce0de1e5d74a9a7250603623cd506f192a9c95f84b42df3b44ab3a0b2ca0285f567189c4166d2ca5f948505d5096232c91f0829a524aa02710509d5b744cf06a9eae068ed49f38ec8245f9b4052bb564a482fab06a3 (by decide +kernel)) (s 84 (k2 6 8 21 0x166a7109c807e06292151aca6b020d590d0a11944bd523d2468507759129951c7666b90cc9a582a917083cca423e270b254ce11e52dc92341aad022f0728c7a69300205178e44a64bd3255699b248d55857ea22054dc60a180c570b3da07c2c1d92e0821e96244e1598d1497171e8071e257ca1f252142138dc31c2dcabe1f2ab7041f6fd0099c5a0521328dcf25f1f854d15b957b8c2e523c4e7501306ab7cc12312e66e5308f6953e242e6ae30bd0aabb2143e70b68f44ea02273074b640a2273b5008bcee7501703 (by decide +kernel)) (s 154 (k2 6 9 23 0x5564b82e490d0f203277889eaba1e3d30e75cb4d91c197ba45b741c305de4b2a7223eaa0b471040305222ae4788b572c8b482519a856ab5b92494617435d1614d1695ee2eac5a7468c8e13bdd68e2f34af4f2882bf94a9eb378b49a18dc697c99c850906968242391a49f62bab278d424d09490a9ad0b980dda4101f0056d5914614c268d4d16964e498ed30427d1aa708c5b481461424a5c8f26b02a40264255e0172129cd79f50289f4a5c43c08265315d0a31333c916a1c18d28d83b22664410c11f686d58ca28ec9a3f4eb178c3d2e16e9cc3f2099c605cca386aeaca2285a25a114bf49159301706be2c7682dd21089298b39c2493693724ac655ced06136e5510934a85d5564adc0188e53bc0a3121776555d7540d16df379c485d69d55c54e9fd403454bba9522423504b6898148246c4a3350e490c8ec71de6471295d2d2490e2252a5210e03255a28cb9e1729da3113026a9304a608c9a3018be6236a30e9a579a9645a29300f3ae0258a572854840a3054d4968a301b537aa69bd1f3d50415a835cad1d726b040c56a7300d643 (by decide +kernel)) (k2 6 8 21 0xddd92724003e185c710960a0299874a5712ae296eb943cd0535c170494b91a300a82dd500452705249c604341a4c4be888a16bb10ba862dc651ad6e426a093f1b8446926781c88bb5e4ba40a195b8b8dde648a86358af7625c364989460cc36dfe116c07227caa25a212418a1a3466c91195400e83445d280734605223985426df3718a4af3071337989974a1f5054934db418b8969ace244aa585152313996dca264925392eb1003b66010aa30827e49057ab6029f29c9243c2e210171972714821a3865e655c96470152392704f4b (by decide +kernel)))))) (s 130 (s 91 (k2 6 7 19 0x469df15244b8309e8c452131064505b980e799229c11269520384bd7a14b52e46e091088938c4440294fd772584c622b26b0562380174f5c8ec6eb097a60a15856ec5d45e65e61153f249201a30d2a4960dd46b52e9b043405b45077b1432c211678979ac07099548620e4623 (by decide +kernel)) (k2 6 9 23 0xc5e2ba4939ec40d1219746273ec6d4755024da7141e40718a48461579129511b902b4689ba51d5589cbda390544921b8846a3062b1cd68a352cfa6e05431c9608aa9842364f520643980f96412a9eb74d6e0335442b0236a2212699962902933b4c88b8cb6396b8884adf391f28ca1b961c81de6e963ab9cc72a899a539d2433c1279212065883992d11c9c83571989e28886750d55711a63a9930c12eb77c942c9909b0338a912a04bd11358635fdd6954bcf8b74b8c2e16b75841a85b9372c4c051a1802884cc468d6c4a4d07658317ab204deb46a0aea2db5461c835d56bb08ab6ac44c0a70cd480961d5844a50dd2ec98984d3154a7c70ab4980489c91a0df2e78043b805eb48d52762756eb768847082a8e48190d127638268bfc8e3908ab7f2c6e05412a9a9ba4d052c68d520a38aab1f7824382372266d81c6143468f1356f9a2372d32331fa6e97386b1e68356611ab0fe382617128041dd797c4222b0036098f8097e9349965b4220a6acb0c4ed5495685d3f8d5b9baaa11c2d51a30e6452311a1dc28984b81b8e4262120ec2b089c61603251a61b204b13c11d67204ecb49d74a47c53592c24cc684e85a322256ac4988d0e133150704b37ef01f4b1b511756f90eedc92b27015c8ba9a9796255c9b47165a444bcea34c975053626090e4969edcb3ec2f347168be6ebea34d8aa293684c12c1b8c2d86ad02bb7152c3447630605c0ceb852e490561712128d5213d8924645216168126a36cbeaeb971a8ef429274c110945e4b8ac6348191113 (by decide +kernel))) (s 142 (s 101 (k2 6 9 30 0x93c555449cce5e944124a65cc4fd5d754ec7480f80137cbe4b8e32ac9043034326ec0a51c7c6d62661886de6820723954e1ab1e8e9b6652517964de1867a653aa0144d2c97a94bae3f07297a11072480bc13b16b04986a13188b5c3a8216975d022124b87d05e016b0696197a2600dfa4205649260957006bcccbc1aa0496826a8720cc15ced88ace0549447a1410934485940212436b8d675cc99cd309add968610f4016caab87069f442621199321ea30cac9cec55f814c6d44494b982c2bca9da3462fa0b61e414d6a925fbd6909171e80325e99e4583904b4548500503c21df4345a186cab0643d48ed2267461142bb85c42ea34b3e1a54252139503e1d1ab80ac999443e53020f8ab487a52465e25c8b9a4e2536440aab8e02bbadf6b8b104f45a05ab442b975ac26654c1c8d15d2f535c32c0785ca7ea46c172449b0b2841681b22fc4bb288c2094920e3d771917c488e9bf543831f94ca21a2d24da5ea5aac844499a83c71bb1e869d500d00e49a3d728c3cd3f8107da0bb2c9a58e529b8ccb54d02a5a3532809258b506bd95d2d0c33d0398572a0cae5fa7620f6215724ac981252d4f0b49ab5ea90f64cafa01a15c2d6a70432f0605c2689e9a407fe4c7d75359551c040bf5b41c8041695d60fd656618a985c8d12e2dd786090e7a3 (by decide +kernel)) (s 91 (k2 6 8 18 0x5a6d3210097d6840ac400ac7ac6815e95844c16817d202fa8a2a7afd20623b34a20db4469df44e44c325b3bce1de864024ac46dd3dba93d2a8e44180dc624a91c2044560d146092b1bad6eaa92fac054cae6b04aad0eebc5670a202f53544354f2a7a7a6b006d47610db1ae5a8db50bcae26a53d20e47a3b9ed8460824d0340497d56568143d6d6591237100f1084a48cbbd3d5a8642af5955d2002f36c157e05a248504dc4055237a00c7227de54880060562468100ab9ac2a82c72ec2a1a015d3d783a5af9463d2e74b2b747741804adf6f36b9c2e949a14968dc6c70bf295e44fca25605a106d210d623 (by decide +kernel)) (s 96 (k2 6 7 20 0x43c78a72617244ea425ca47824ec52751e60ca935ca56855ec022b10a521cba13c5413842566164006896150e0414b01a2d91a7871480b809c5685810acdab45a448141530f9034534688b6942d8e451272a5d21251d704e20e28d5004a5a4d03f87a3 (by decide +kernel)) (k2 6 9 28 0x1252f1a322aa0d7e0ba2805a34a7d958a251b5a1725c7160827ac26ba88cc8d2c47ad72639a6cb95b044d6d0d65b58a6b0814ca65a417d8bcb10e8c80b9a651ac46e392f422dbe5014ab61092b2e68c2ecdd60e22293d1710b461573a5b7e8108d0a2b426d625a6962304bf375fc9c55f6f09c28168c29511d0d7314e45c108435fe5870b3a528aa2ac2a0c36f69d739e1d52114d7a2e6462444f4645fa91453918c02440683207e08a79a4325da12292cd6a5e13cd1e29ea1bb3288f592729aa358224e05d53d3461cc07896219ee41223c541eed5eafa0a4844a5137967b9c4e2c94979233867ce74b3ae576e44d9547852a95bab8627f5953d1701360c9898404d86e10dd9837038205573b10e597896e6907188e94bc212c46535f2555c7a5e6a230203dc2f29a1cce711480588e14a500270c4cb8d58ad60b40ad225bae1c125094a5f2dde28021376ed40a68d14809408719551bb370c9fa88c1bed90f41590ee8c6d9a084b2292684b80874b4522a6ac6a8545cf6ad408741ce25d047d9ca1d11d85d18c6bb4b50ab00d48d91a5f840d392a94b6a48d8724460aad202f460b48210694f7a693ed2a0d693d1f6997542a04bd0573865e910251ac458818ce692963574c7982d7a382212fc94858f41ad53896f94b4da641cbad2127a616ab4861016342304a5009d8f475d2d478986a292a8a6dd01e4097709922155a585ae6c7892fccf1ad89dac9557c609a31269934838b3529e854c860465cec16870842e2b76b1681c8e4d30b266345cc0683 (by decide +kernel))))) (s 154 (s 115 (k2 6 8 21 0xa3652d4c4befb6e343ddc1521e73824a6846a562b6953156efa4222d4380d01a871a64472351c6e57405b56f584603327b252f8adc984648499ebceac699adca4ff84c7e1114d0a072a9a425ee15d192895ce48a8a5397a0702ba93abd34ab865a5375aeb745544eab61a5583d5abc722aeeb6abc15cbaffb1d69330af1c1e7cd725d08bad0cbd947dbea26900bc2454b918d20c072bd431746469ebcc8e90aa89943005304a1732b3dd350c0731389d2b198d41dd0700785ee63247b1a126c28da1ca08789a75cd38ea97264aac181703 (by decide +kernel)) (s 109 (k2 6 9 18 0xd91af434863efaad3f02118025c955a43405aadb22840ecd224a53055e11748b4a57239398e6960b412a16a85a3d039f002e47390e6034fd3f914a78915690abc8f0b0192a514455e6eb87538a469635eba581e909220f0698494c0b61b9514142435c028d1ae05f84846a078a589354801224c3c508c108e38bcae29f27523d21681d695c1a5549f49e982e8aa880b5af1234634a4b178bb0a4a374ac454930ae62b01a60495ef1f2e45230d40adab0a37abc95772be0a421ac06b8f71aa4c055288a483220242c9778bc0a83c6b0376e28c9d4b288140525f2d125982e701551062321daf5cf2a32416d0812e3c2aa800263801f294e2d2e881c9235a1ce2ae2f0aaebc2d32b40a2a923aa144da1acb3b1c20ab6fd2b9c4d45e64345b949a6d168a8933e4aab983aa1e00d5afa765551643801703 (by decide +kernel)) (k2 6 9 23 0x54ff75aeaa18bdeb403c6b2b6488de1b41c80435a0ca8246afd748c729023a43d9e52416126826cd1823c54b5a4059c824acd234a7ad490910bc231b74bc5abe570848e063a83384c0c756710644a3c1ec15d494b26f3034d4c4c06936aa0e22821610f2210e8352824715fad3757699a965f1d90309ba7d70e8c28ea4a481ee13449b2501d2821cd3267246b60310369524848c4d2e73bccafa82a107ea10dcba11b25c812616235e89884a48dbf504e206a36843c1a97ac724edc921e408cf550e1223865c2dc0a4c12a168d482fa301e3d1899ac873eb708619489ce69ec32ab7372e9926445286220d336c722659eb24051d5dcd462137043124b0a7a99094d4320894f56d97e20d838c2d722368d5c32a82109266b6dd240645278207d4ca4cd410cd6f0ca6e210914b01b2dd1c9b99424da51480cb736834e1be6dc26d2e909f7d000c4ee6bb368fc51a142528a4da29206250fe00427ac15a511b68757004cbd2c76dd2aa8392862f5626e614c556ae8c90434504381917297a6274a330220864a7eb231cc330aea8ba4c52186e120464534e307cbd155297049a84dcb2112aa6a460927de9ad7436c8a1093555801453a82395d305520fa8cb54fd672124c146a6e484aa9a5ad2a2d883ce3284c4515cc0f421dcd263f32bf904da21504dbc10898a535b5601da34c49fe52bd50a913a88148212b82e369e16c41e0249b96ed2cf50b238ea8cbe040336784849b58642175554384128b81817630a (by decide +kernel)))) (s 100 (k2 6 8 21 0x1097064155a577523254d864813d0695604ac38ec3ae480fd53441a8a0ca2780eade41f3897c831b24392c323726807024bea92823f5f582ea5bd498111094464947005f58ed71a504ec10a26bda55843ab880e88905f4e00bf52a7b91a387619305b35e090bc2d76012d37da044220f79743b64bc1c0e72828bd14918d16527c222601413883fd7518d31a554833ad182b0752c211184215d6693f28b32326b74b1c87444e5258441d032c129584a243ad603b1a3135598742ea5005f5980db40e90f04038ad1240122ea8c18d8611e1c92316ca06a07c4894754ac8ad80288d08a8eb44e504b3885234c456569941d5113d183402b (by decide +kernel)) (s 160 (k2 6 9 19 0x296e75510b9341e6c71eb3195b12d2835bc91a6d4937397388895a83083a5aac25b3fa052388222212b006349aff3f981b85079315467cd30153b1c28a1d50d6a9482a71606124aac2a9c6254aa7a609600ccb1c90e22ca9081514b4a226832cd50125fb88c95434876e19654233543cb044d65cc12f539e2c0648198159a32151d325800661a9e90948f9da0140f4b99b24e4c7101e0025267c04d125823084cd0e848b97ed00f4230092a492118827d5beda229389b4a203f145bf25c580a904e060b822ccbf505d92732c1f799133d40158f5b96595e2910898f788c13556482ce3b1c5101e19fa7104a0864c81aad022f00f324807e9a904512080531a1324a6b5aeb6c10045c067a9048440586d7180c00826e4b3888707fa05ba920348e68492e29135be789a8452c1ef246b4285421256c2e781284632504319e6c96c81a0c89d8c73c574908319ad73052581d9203bd10d2c6a2b5612d11d8a567724d0d2b0c6a92a9441cb9c6b6ab383483e4e732b428ad6b6cd7ef164902b146e121895e35298713d552132b8222ed8d952712d206ed4a816c41d8c898e5a84c90823967847a354c91172a51402b (by decide +kernel)) (s 166 (k2 6 9 25 0x18ab5de86f9a121292c10f301e26ebe8ac5a7a5024824d6e64e2401d8cd46978871efc7dd3cd1e48f4659d12047c99a32187afc8f0c0891241c019732490e0acd68d09daa6801135315a85c7a10b4bc5cc8c3697202e4886543810ebdcc1888b7db2388c3d1d70267049a7f910d7dd0c872635a452e7148327adbbb75bca21a40cc9a89ac4ab348b24c1e18c8968d2c20b9003b1dedbafc9e09e6cd743280efb40ef5055422ca5a566d0d7159ad5a9043a694953bc7a0f0ab4ae750a22610eb2e35c9cada9008b822cd4a1a6a2b22b7a11a3072f3d5970ac864a757441e980d555cf729cf5ad1243d8acb9c1c9a3f1e889bcd4a80f5c325e8d3f9a5d4b60d507087512440d21c824901e07d10ea2565ce12f5f4fda510f0810d61a5f91e4d31007091e513b00903eaa2eaf28ab8a480438cb16b1e91b487d501d8b5c17937450d67032fa80a34836bd3aac06bb208a55dde8ab5a842f9a91a63c605c55a3c32eff674e3f4b83a3205046e9689fa29ba4da41006e2b844c16814deadc6bd2065364b32e94984407a0c4566d18a36a8127c34a6e9b4993385c227d2f0bf00dc3d7e618d7dd3e9d4aa50ec5a0da008b90a2d1bd593a5a164fa6700e5b5ebfa32e47630da446b6a889c089c7d709d2e04038d5d960bfaa1358ad622b283b0b841eb74c13524bea55e8874346e940642a3421b5779f23f2a9379adaaeab19124db9c54fca2220e68e33241c8648627520c16df086891ab439f0a180ee7bf4f36868e6b2b8ac0b (by decide +kernel)) (k2 6 8 19 0x5368842ce59721736a455a1ae8704243857afd31d1b032671e90ace5c4a0e05328f3811d43f20bfcbd1d393f029ab54817e0ddbb3c06905021fe429c196dc0191683715e78e967575c313e1307982b894baa27670a65b9ce4c04431ac401c90deb7410c6933b19546dbaadd54021bc57c2820d32fc7da847042c9dcc08973c1aabdda158ccb8a0a82e4b80ad05554c22ae8eb050a24fd175c806da4cc2b598086942272923d55d386a9b399188acaa73e281521a41b88c99155538dad6b22fd50ae948794ad42e7049a0da022b101cc0b (by decide +kernel)))))))))) (s 110 (s 136 (s 129 (k2 6 9 23 0xb7ef1070c9478aea40d93e7a3d51985d398cbcd0c92d15055fce2320728f1483d6de64e1f3d0cb53914c60092ca99658919c6283e431891cf15263611a039e0d7b7b5ee332a39e2d02e86237d40bc6629c524ade2318835f1365187ce4b86a8589c2a4668ceb55e63965384a03fd87c160a8d6c5a24f2445d64ed153d043e49842291f0c95441438b55e293ee7551050166062765cab03e383255302095c1d5d066659a082ca480812f5a399418e68b019133cb84e3d301be11a3d21128290cd1e5ea1b280391c051bfb3941c30dac82c6450c8f40139a3167ccea889d09c6a5d663d82802eefb74bfd6fae75ee8ee9575949f0ef29ddd549fae821c5fac31028d00ececbb094a99a353009a51849781490e309a05b58228646a31e9480860089ded3db071260a47a8a317744aa5ba5e6b9d6f8020e14e2528f86cb60908a4609ca2c139904edfc309bd18aa52030abd02b05625502736909f4ea822aa29a7a3010c53b54d4761266051828e2c603e00d99933 (by decide +kernel)) (s 109 (k2 6 9 20 0x48daa93873d409f0a2c5a075dad65c1c724899dc1a7de641aac9d098e36b8141a3a166edd2934824275360aab1e6b93e5d0e946d0b76a2a6f757eba391cb818cab01a741242113cca0b1ea24b40ce56830664f52aaaccd92d33220ca3a7c1a8b5aa59b912810e3055c5e385d109863b4c907b050d4a160c31e8a52b785a61a94444e0964758e4991c3209153938501a30e5faf84a8a33ff0ea83904968358a2cd08831da35ab158c3a46590966186564349a9c42e2aa0271a0440c6f8922ae04d0b897141211862ec666c98f4a12fe211478b6bbc285a432cf4a0a0110769c5f825b52096b8456c3238148a594f0809faa142a8621330e4d46385d38942c42496b449b955fa86759ed1dac36689795acd69b1cec907c33662b75be0321d72a54dc619140930ae42acea7e35e2360c883181c1628e1b2dfab18c28d8476e4432250b16845234c9747a28c444e6ac0e48c32a0d88087f9724e7841b95ab3728df29f89ca19ad8e09851603 (by decide +kernel)) (k2 6 9 26 0x1b234a0e9468b779b1426489a2d3a949ab00e5bcd26753d7d2d41293e53986d91b816f94c5b5d29ed7248aa7055d4942cfd5c95f9c15003a4f3c1d69941ccd4eea42a2d66cc56bb3e908f42dd7a4014c48f6f11269521653d2062365244b5acf69b7fa3ac0980caecf098eb658040c4c172bce9c62dbd99caf802fbe68f4b94e156742b728090ba820346cf191649c6600e8783a2e059a094a427f0db3edf551f944928e50b0acdbfa80beba21ae079725a15508a706a0ad12e886b86d9ecb4490152d7837ac3235c941d14e46f7e7d096d59d456cad781602a5a5a68e778d3668e4ce19b344d8e18fa24689c657636b61c65391c5a01ee834add4470d462fa43c1251eda2e18c32293cb07cca5200d58d30397d4d90da143550557b869650c9e674aad56a3e794594e60c927cb24e00dcb3240fb214a2fae0f5e33dc990eba518904a2aa79ac43af28697205d3855d42d30659124ae49b3ca7a06297f5b9461318b80f73dcae19078551402710d30cd6d7755fae2ca0a50d045229a69d052286b1a5110e26a012b0b43afa50f5958e500e29870e150ec4cccc68a52d1a90ac183a5a2c911e4858cebef5a1d0c25017041aa7039da9b798424aa0f5824c8258b309bf0b4cf1384de8b3e20d8415801913 (by decide +kernel)))) (s 112 (k2 6 9 31 0x924cc2190169f069c496bc1203f114d2aa03434e0830218f503c5108f4e218491a313822c15c1d0d6c807025d450870262d2169de9a9c11644c1685569dc286a3115d17c95232ba584a3e2144d5142c10f03f2ebc3d0cd72153531ae352b70949f8108f8fc82f82d7a7a5b22812ba7e69cd3952c9e2f1e80442df193f12ac875e698048f954a5431ae0035635396ea1cee1d74a757143b801d887fae08aa9702b00730c71553681d1d4a908d48272462162b5300d149688321d57835a3cebbf159c007a30668851eda3d5965144cf5a3dc92918acca4b219f066991c9a7aaba16283e2b01869d004f35eb517515933d68b5af11e286a41ed7b952b0e0c8fbd0f5a15044a703c7e0af7008cbe54a43f1097f590a21a04b8e62521d780403e16a7ddc5130dd4aaca0f4115c2b9586afab19b43013138f94e0969402ba3db45d2df2c3571c0a121caa4ad500a699cb7d4ce1a951031c7a313549e5e6385471a50800ce9807915998e1f311647288380426779aa76b43d09cd07198252ccc27ce287874a14425e032dc905004c38e74a0334819231460b1fb007eb1495f5623 (by decide +kernel)) (s 88 (k2 6 9 21 0x4d10a186d02ea60b1874565d75ec4447aff2d59ed5225580a2222e64c36b24e51d2e783b2c78b64f61813983336e6db1990589c32d482371924880348f151d247535f81482c11992821c2a893ceb01959453b883d50834b232411411e8f19067c12860494a73cf6f00666555a384eb1094492907b4e9fb0821c2a6844c949310ba156e505051aaa412af38e05193ac0e25289a484a78e30987cda4832ec6f3429b4c623019a93d4387c71a61942b085f6d3988c06aa33559ccb3b110b83f24206cb52ea2b2a35a9443a09597454d400e5911eb50aa74522b166c16436b01bb5c328e8940066ff1f9836a0b73eab46b5aadc2215b32996f5720f6d0c803353540362990ee00041bc71c720cb1ca6681970ca25f3ad7324a2f1d8038a396d982720a6d754a9162d72a1a033d18e5290449b04ad860d005d10c0e1059fc057013368e555dc90400290cbb1b4dba0215101a1920af6ed1c6d96a40a70ce98019b2af238b49e49311c0d1b96a43e14b64881969cc47034db21a814520d502049a390da6183105a4019649538d00423a4716b467b41954914ba244d2c386e1f74a104e32d0a10d62724b3ad320a0ce49720c865c27297b997ac12572b74554c8efb492d39c3119b3 (by decide +kernel)) (s 76 (s 109 (k2 6 8 18 0xcc6d82006c0abe6d0ab4a02767b26582a1490d413e7496cd6b27e850e8ca815116e79b019e356266085404f1934681800af32628a1ca9009faad116e5f0c06c90d0896487466c21020ed2a9e2f009ac0a302a66527c8524379828a3905212031153012bcc8e6a51404e188c1406a106ab8210e4ce1668a2c190d0d0a908808b34d8f6088a8522e1cb0a6c9453032e39b2c55ce404c426db542246000a2d689a198961978e8b (by decide +kernel)) (k2 6 9 21 0x2418b4db4e9475186c3ab247d7136b6e0a09ce280cb067a83240c68f69d02f5112968dbe14d25da950ccb323001bede1678d0f18eb50100ed71c04a81900301e0d1966cc9305d65ab6ccd06f36d62b3d645543c60f842a1638a39e8c01b6b86ffd5b8839a68495114855078a292b188c80c6af19bcdb63710295904d83aad120cf2340a1e18683aa990f1069cc7341d6c0a065ab2c6e582e5050d711b9c9ba41e1aacba2350c8b00353058ca40c69325784f00dc626a20ccb21ec1200bec35003570d580cd1438f3284ce4d30e98b005188741e131b99b331aa4f2836fc1f03a6513c6b3115a653bab04689391581c5a2778203b50330a856235056d644e93490127eb0a9c28d5130710111ba9259407385fc66042966b281533af334108c0ea4fa4c560466a432ec6d8aa0d1c600a52306a226f96aa501fd188c9a8ab4ca58144a5250516361151df86494a2a42116960932498a49640da3205a347212dd6937eabbd23d8a483326a15249623a4852366dcb1b41592497082ca0d42464a59500c1821293f160afb9b33a1aee6a08e652922bc165ced7a0b76e4b2c6d30064f65991e6e51e864c191750471486b1a2270e848242528e07248694959c12228f284bece20fb49581b9d247f206e0d765ced03ed651c7ab85260d1303facfc0358b32a76a64b0a4b5b12c6e470a991eaa314cd723aa195241c8e0b1101c0f860dbf76ad961c0d268830e290898a46fea15e526a525b82798cd6686c13f6ba864d82aad7d619006e0cb4e623 (by decide +kernel))) (s 82 (k2 6 9 20 0x2dea70a413c523dd0e7484a3d44babfa7d6340ac91bd49f49023c609111ab65a2158a360f25d15f71abc7d624cb7aff3dc1a0e43228269f331a2b91088b46d93a02f56ac7bc788dd07328e8a36b220306b12e4965d0900d3a0f20b73f46b580d4c9d09d4116e5b9e77da82d8f6440593216539e2429c313925883c6e76431c85a32b48cd3ab2051c5aa731e056b52216d01e4f141d2295932628eee4861d10809c8f09c3e625a35505c016c9450287ce48925140538722eaa847b444b5a33661906371927c56fe3463256ac80c23d5c226e3131e0579cdf1826d4aec4c9295e58c5db97cf9b2454c47c935119139373a8799961c19e86539f33c19ed4ac0e325c909463329ae5a3225e528ac72220b136b511168e542cb465e45905f4aa1113988e4603 (by decide +kernel)) (s 142 (k2 6 8 20 0xda6c2aee5044a5c77184442f71d2200c52c41a3d372296b712315725a3d717cb0406390d1abe964223d46d7a7101c989e316a8a41d3049173ac563e809e3db69d865ec573a865952d0d5f8e5444494bcca4163ea4846d57d78060b3e065036139b15475c1024dda92e065e01966cf1327ce4d046b955e5432d4464c8a3e920d86474cd6997873c890a248751b59b306b5813 (by decide +kernel)) (k2 6 9 25 0x85c1145259c88f7929d76a6d7f9063935660c691370c6c83a60334e54920057e1d3c06cc9493732eac1322982180b2581c66016e81803c5621a412467d084abb54261aa567312e96a91cc5d738c907c3ba3669b49974a4c472ae3a924f4325d4805faca928a15753d05212e98889cb878207f911b41567601352b2a998988819b4fc8e502cb509f89648609c056fccaba22e19b38a410a3427725afa82496c4c369163142b6b9f82069b4d9b0b5bae645756012849e65d3716b1914ace8852e5996a1f300940ed46b8503e20c326314ad1531068f8fc56726b8b474dc722b28b01b00cede806a892a866d1a82fae0b4fc5600f5282c7cc61d5cf30da8470d58c06f0cf1b418acac354d2441c6a56c1551906802d6e5c51f2148913257158b5d06adad81b0191f5c901f43470658cd5a30e8958136c86987d70a256457d5c739570c1598c306cca16033144f33ec8abe9c415d6320e6ceab596012892abf1861857154930e4b4359260a132c22ca8273e2ab88c7e255561059c158b5a24e86cd868c46a11d3a893d46494f992c59afdfa959fed564128b01c97e31e057 (by decide +kernel)))))))) (s 142 (s 74 (s 121 (k2 6 8 20 0x25b7380964bb7cb799de8b100205cf04de6b89a5fad13dd694355b56b32d5d17454eb68023ad74a3b0084dd12becb8bf1d920046598dd0a279c7f8d2f9419657454e86eab5397da24b41a4043dda400b32e5a1e311d1740bc1909dd60b2bbee8118bb1b8413a0c19e64cb4591338bcb92f9265432f49b845a41a8dac36a89a410f169a447f27af909be9e7ce2d1419718f9b405e246ea65b73 (by decide +kernel)) (s 129 (k2 6 9 29 0x7cd7bc0ff0759428c25c99bc1834da5a72498e2d9a4449a0304bb521c64e7163d6fb4a92c0e5e6f0c42c1a61156a087a056b31c1adbcd6cb9d8587aa875e7905ce637369984421e909f7405292fc742aba2a0a6a9a540a9b96086ec7ad86e8d062b49bc50d254b1c1d0565825986517585643346ae998e0c8e6f8e5bc229aa10c99e2dcd0788b6bac24478d42387318a0b8e05f3b3c155d6aab30b9e72580ed202eb0fe221b46bc5a329200941334bc4895d1530bc33312655d28f9263a15248ef026d192cb132765f1bb0061661d25fdb27941e9854cca3cdf621282a7646b742a7160ebfdae2800121a05113218e419a0c96404421ce8aab080eb2261016ea25846b76ab7733696cafd340a723a42f189746b6f08e0422de099c8de2fd361e851ad2eccab29653491e963350a68d48da472672008cb81c6d6a6120b691979f05a05a938b102153b0ca461c6662a9288eb55bc2276404c67865892f2ecd0742ada123119333267e580ddaaa91abd926723690a06dc2c811316847c6592342ba9db5c917404debd29cde6ca57e703439d2edba404567e3c1a473274f8f5955e4bad5b75f4f20264cfe68135834ecf1d2408c765537325a05e4625bcd96111b84aaddf69336e0d5d2d301d2c5391d2b7814c25d60fe44f9250ced21dc57b4571698d317b42425aee319688cde3d0108fac760964ba40451c168d70a973d1e2137349e99168dbacc2ee81a22b7f66d094979209601346e80883ca59232ad6b (by decide +kernel)) (s 81 (k2 6 8 21 0x8946bcd60859ebcd332bd98c328aa2f236639e4419b7425a10849a599b23293f8818332db1524c66dd3f1c306a1710f3435cb7f4890883995e318e7c931690b2d2067a92a6dae7870eb4734c2f7217290a4127715cba6622487e5345c2264cc16da9d2ebc1336639f14c374866d979793f4fd5d6159137d22fd83392529710f3435c9729f024507415b37c521110e8cc9264315a5370aba94dd116e0f240cfca86597a253915e14441e385a330493b600708b4578720c9570ad2e47cba404e5a1c52d171cb0b25857a72c568b200905033f0435665b748294092ce5515f9d241b73 (by decide +kernel)) (s 89 (k2 6 8 18 0x2968157e7ef4a5a15226866685430d22c9fb059a3a024a0d55825052089ec21957971419a0618eba86a2355654018c1a8a0a968295a492498155062c323589409986b29e503a287663ce5469c8396579bcb41b6d62ca41fb658442a225547222b3c3f362f221941590f7eac6514690321d278049219c2483420676a74e220a348a853481f0aacaea08b3648c16f643291cb392c559b9703 (by decide +kernel)) (k2 6 9 30 0x1f9c228a09b50a82863c864b42f7182d90e7ad775f9616c4a1292453714173c8523dfcbc3b7baa1a0c33842245255895022a9a1f3cbc2d455b1062a55402bba2c871695b8e55995e5fe52b12c328475204dfd9e5ea8329804ace2ae84905caa8f6b053a782e286a6a5888bd5783a286e6048a357e6e45b5c9f9b5212a28e940cbca1ccaab37e506222e4b4432fcb85ca123a4d140169152d735e25dbfb00b0929c9f68d31f652b4c31510b9161a32192d2cbf105201250ecd8564cb28490353f67248b3061ab4d9905d67885b957e5cb34bc4e4ab49a80c7628d1e6993ae24061bcb3a44db38b0494624dd66f3a282576e34ba2a2d3ace5254d0696c12eb280abd219bb505ad7a319a55279462a2a4eb9725686505392b321e851a749ee618a80b469c032682a090112810cabcb760ad824da07916d2ba2a0d319ae79501301a652575b58e568257988b150848f2f12b41282c65d25065b9b563566b5bd6992a0e5d9cd072edd09634a33c38eb4a97fab76a58f0e1532b2ad1f8c5a3c0e1021d73b95de0720af313716f4c3e6e7e12d84ba2e8a8c9047c7ab09364b42066d9b2924a1d05735299e213e80a49c8252268154a4df0845e32ac03028f9aa6c68ed9b58a589d6a97b848eb16fcb6cd29d6fd0318ac6f9cac89bafd13108e7ae48ee7ed58f2aa8fcf16c06051f74a0a74629c2e6b94a81cca35110ab124c18fc7aca226aced20cfa5014edf2a8703 (by decide +kernel)))))) (s 122 (s 114 (k2 6 7 23 0x2a44b99044a0032117aa5a2a3ce5e49b19d1e8a82b252ad1e2d875018cd5a486a2a4501ca828874c122d03349a97d6d12332c674aa5a72f14a529199d9b47ba5b0a9055b82819cd08e1c1a3ad1c2c2524b30e813ac8c49aaf802d246c35068435ac478c8a64b266f0c5955a16895683875e5f2808e1308e4991d539703 (by decide +kernel)) (k2 6 9 24 0x9500b46aace5565ea48c534bb5b9e280b018cc01e51d09715872072dd41e48ca5cba7950e28c73b45bd533241d09ea0531c2a62e3a262086f23931425078f401a4042cceb0a4b1575e1e33c026154ccf8bdc6253ac49b67c31552d8ec16e290a6e7895523169b45954dcb870902cea07ebbcba4a84ef14550389584eb231a6a37082171344dd49492aa40ae140aa492aa471312f562b6ac25317093f498879dade570c9a505c05db5582ecda91826481749523d9c4f59ad6234daf4316108c7c51d05653f248b912260b27690d181c9a926108e541994494608c96c90b9f44475603980cc6cdf4ac55baa8794a2588e2a08b5a285350ea099504fc21c016beae956b1f9474cbe41590d1588e92b145b75f131e01703227593a0a25d6e3ce1444a70b3a35a3cbaf074c6681779a095ac7e530288b4ae3f84547a7eb4ebcf522211152301ea6ab896922d745412ca017d228d2384817e2068afcda50897e555d625a5b36f3015862aa4b2009f688bca46b5e8c3295f9a1952acc16531c806c475a08b01a55b42475ca9f447f4d97522272712df3d0022e540c72f61a9d657b059ed48fcb7cbd3c0b722032c330476902f948486728c40c12caf2aa026a2474415bf4b64813971b862c0b71e22f958ba2266a0cc86091723953d732793b2455390170385da3a91b5401cbe4b13783b9e8d416f3c7004648044b177d537366c0aa7b14ad84c520f00372f310bbc2dc89554412c46b59f3 (by decide +kernel))) (s 128 (s 129 (k2 6 9 20 0x94f01542291abc2da963b18a94999d3297fce92cb04006b46b46825f692c19a408b316ca0299942662a159f1b6e2e007a816b47c3aec530b20560ef12192d974a226744e06793e0227dd1896bc4804a266d1d09316689b3d095f8987c5134a36cf02bcd679185932fc7af0d2b5a6da24e095edcb24cf0875dcd315fae835a4b46485ba9953059dcd2a77200b1694181ae48b3496899208b6a462cd9a2242064449032d41506a66a52bf6970165d119634eb85afc8cadc2c2653302a2b2e06d9f6c96230169332258e96c70f1b40bc5989121272b6c01a852dd549195bbc6931081862a36d4202523a0d6b582d12da112bf191294c0709e16b93232e042348874b1ad28aa75ee297136b701292d2306bc262e4b3c89250b296458adcc475a34cd56e840c48b0e11bcaa57540be98c4b9320f182100106202ccba5a6692c6100510f9da77d9e2894cb60b14971f3e165c1d07800c1032c99bad467106b1ca53101e7c55a5474623a26603488242c018d2d683 (by decide +kernel)) (k2 6 9 23 0x257849e944c9174537f11d1a956b10985b54716555c4a2657ba824c458e9fa801a1e2d2c4d0866ce93b58a404d29ba66e70b26bb7c4340a89a8eb65bdc47ca64fc0e840078b91286b366234e888d8f47445b84024a0615a4d320d40d203537853134a3a21172566f2e211082a0643602d491d068d9b1665f2d318858a1d85c34932a8c560b99481ad03066d8163119ec4a6091336941b3a4b908aa894eb4a8258554c4d69bc3d032986ce26d28d2a792440ce8658b1067cd96b9142521d88ea2bcc97289892ac535597017fb28988f225749ad182627ac8b21caa12d6c374808f825b7b11d03109c5ed821deb5f4438c9b434060b31dbf44118c7d8e06cb670aa2019e458e18bfde64da2c812d193d8e1d9033a3d0cd90c4fa12f36926d2616c20f455aec90250355ae1899d0068322733488c567a5629252b158b22d3e8a8eba6280a818d24d1a2648252034caa58b2cbe4b166ce28f32c7255248c9b6deefa9e3d189455099a5531269d02b7c9f3651ad0663 (by decide +kernel))) (s 146 (s 84 (k2 6 9 23 0x23acd0c2a809c40d6208df2a247008c4f3f4810118eb350e6c12ea8c7d0f37a7cbb2d3b5fa999b689e1068d885f0a06a47f1edf4499eb386c525e7971494c4c4e50f12b09747a4f2525fba6213d945c460321a9424f46cf2f114c44418e58a24d6237184d23fa17063d18f0ecca79078e356a80c22726d69688f0438c2d26f736ac9843c14c8ae302e0694e588e94a67992d13e2b69693c6beb9548b1544e54414d3c12d5c31fd0f37a71a29360550105fb4b4240df2148a2c4ae114ec363314989a4dc7c5e28d0835251a9a9360f7c0ba00db94a027a12a846d43f86888fe9a10ed2028aebee535f43cd79aab05a1bc29d6a126803d18427c2626c1bfe928890bf18aa15e6d2785a6a0df610837da609e64c2380189ca69938397f5a940e34954b143c056c4ca9d281c15af58347a8005d892b47b99313c0a804aa10ef2a2018d1e9799d3 (by decide +kernel)) (s 114 (k2 6 7 17 0x116a1252d132524901d52f3c92bf5049d72eb3227f28228800a954255c08d40335529405654fe8878b635692ac651861a30db00c98035b015817449509d69ca2aa90b4c8c2df516bcdc46528401dc0d08b7861a942b8114433a70984ad0d15704c0c8e00b (by decide +kernel)) (s 154 (k2 6 9 28 0x6ced06d626a424011d52861a00f3024cc759a35181af01410e33c06a0909d2aaf2f47bd28a252ae5ce24d13cb7c0046a386059845d2a2ee1e864bac2cd894e58cb599f462084345899b0154c1a66c41cb519441fcbdc7fac188c72d1a7758de546a74c48c4037a10c3056d411805043a9ae2b94069859add12e6a4d4d101500167b25975b0311c79855427b1f4444348e8472f83132a70b01ebbd2f7312358804030f5a34954b613325a25a9732eb96c801d8f5de8c89402f8eb9a6305a367cd12ba4a7097a2a3600ae1506bb23d0c5160360f0ab228d1ab416cf4d61504b7ac480e03e5f264e88786321a242b7500014801d22d201ac992c13b31899d345a67fab0ccc20533b960a675e5d38424ab0f59946584208dcaf385e8131192c13ed393d55299993228a14b93d12d263d7d049042451ab84fd7a16146ae41090f086234528c818fb564366358280d067154128e909b261cbb4a0e6293534945d2d30a008f336b44794e5e5bd68f8b (by decide +kernel)) (k2 6 9 25 0x426c055900f30198a4a9a3620a6726b720c4e801674cb0b4235047922ed72ae389adac2f957203c39309e70495bad8995314b928f16c8aba11346ce3982e2521404572810ae50128c6440cb3362694c321b669a92b28478e89e961742463868d516981510ce996d40146080328ee58b15c0d16611549266ddfa588c9384ccf27ad1f1609a489140cb1c4e8829895505e4c40b66687cf80cf12280b8d31339ad5e049a28b3c70fc8066093eb8981694f4a978790f189aa1b46f320d108d41fd340ab054272221b33cb9598e5c12904627c4ca99cd1a2d017f0bc453061bc2d10d1ce590abcae8040312a15e28802ea4b40ad1ad70c06d8b24d404049888e04836c118361267023c75cbcc545e1a86d11b9313cc9509d81133087e5c9848973de92a56129bc816402ef6d801f2e8d5263e1f13a23a64b496d1d986384c4564953e7bc0a2795840242abcccba44dc6ae362319ac387d404a84d6eb8fde65a4011c3e5b31eb47c5eb3aca517308f20dceb08b94731ad0a50e74b5c26b69280a2b19bc4064913324fa3a02e5500569584c422739200a0306ec416ec176811311844c19a9a402167e19d4240f1e150480692d60e162339a24b4c445a63f8255521007819a632b8f0242072b6d530e3d9804245a62d2b034a52b030570d12a3aff451bc771bc2d1bd3 (by decide +kernel))))) (s 140 (s 101 (k2 6 8 20 0x25b47dab0b9020e1309769043a07099c545d8aa3d32b95b2256b90e5df292ffc85e7660b393c5af59b8de3ea8a825bb096d1168279d332ea0957b8106f696704fc4c3192e809acc062abcba7a7db5098494f8bbdf482f27a65674c415ae42886b71a785064ba02c475b40017a4a274e4a2d6e828bf6c4a4c8661dd2cc6ca61b298bc0b73c8ed0074543cfd3d0a804c59f891a4d9a350693c02d46e97a315ba5269268274a05d874d0e5be6d93452e15e96339caf720ece230b4fb579343aa64f72afc47412fc9f53923b8c08f22329a9a7067d3d00c60550f3c5bb40405017a4f12325d2ccb (by decide +kernel)) (k2 6 9 24 0x5acde7415795ab1e31f2748b60a400f884943d9a36a5ccd1d750c4aa8ce559169a5f4b7f11978cedae46cade2583dd2650700674c77a07519e78885f168dcb35ba0503305a2c02015d452de84a054c048d494e20da94ba12191d3e5b0a4044ca1a4aa0e5d147b5aacf20f21ba5ca9d511173758a99b98650840c90a4c44a74ba7813d3949504dbad56881cba4a7e991bd0e879e663148a8bcc0887293347173b47f4d5803a1268c4bdfc29653680aab1275c32c5b9425633807dad0a4e039a44b34d4d270657b5c077f11c322a7a4c0973275e12a8c6297595034a5ba4ce99082d1001c226a91be9d072c3b006fb40b7da65ceb4a40968eab5ac47895216791410224f04f552af783362093d0c61340589aa155c467951a98eb20c420140e8899e5b2c460743074640ca035950050cac415f2d80174125931282667983d450aa3202c474bcc13d55042c670a6489c9c94028abfa4ce1129c8445acc24d2201196a9f6281282112800f47e592d9a4d2131396c11622d29aa22065c0d31acdba5d1d01289a311290bca86d90ad2429a259e195e6023ae8913123c2107148e947a374f8a11cba0269766469443733e38b872e8b48590d5a2195dbe21becba0b0eb74e9304a28c2e95c17c9b3d6fbc267e8b491a4b55f805d1a882126b2b16504a3a2a633449101a126855d658e133681c4248e69a302aac26d529e379c15211a8ec94a9096a1f36fb28c335028e8e8a347c59adbcde36855eab48825008cb119b3 (by decide +kernel))) (s 92 (k2 6 9 22 0x1ad8714c0a6a1b75a455285295d694528daf521524a0a3ca97cb4b32a3dace9084685490f86cd96a8140c81896bb6816419d6d41967cb0ab5613c0a2af3b669653c26510b9a5d1cd998f33156fabf39583ee941424748d6caccf21ab7ed32bf7d0d87dd40d0b325a6c1bd4597433542072e974c54c1a5e6920d3310bcc9f71a0a43c096659124b03864c512816258c038b4d16da50845a69d9e791a091c3d49059e96e931a4ccfc89988f13ac128271b8445bdb9919975a2aeda14c36774825955fd525326cf66c30583a8aa110fd0f2a98bd2eb26b243e6d1b3412c52deb47134288eecada742c13a5097633215f5a2ea66824943ccc687356a7e311f7223aa24a0a42f6e2bf4b4ba59216857d1288e94318a68b299c16506ad1020b0890a89a8474a3d64cfcba542726d353472415127a15229209073e80ca2c2b23e19345d66bf4ee0d1e8bc421e1d652b860f2e0bf0d0e92b2825910a85744435db4028879664c845d163d249a588d2976e52c643909aed703b5c500ac19f5c0c8992cf028456468211687eccd5a899d71125ca4d7ad3455220453f4a789474c4ede690e598d1a3a54b1cb6a785c21df5d71075945723536a88e8642a693f271a2bdfea4693d2e7888e5006482be99fe8bf2124057a5b881ca5885cb2f4780e4dafa211c224784559ce3b329a4f4ae0f73a152050cd285b812e533c33a50d40ca211c0566cccb (by decide +kernel)) (s 152 (k2 6 8 20 0x15579ec262a5f84c5ad84243b073a5b04a4d4c0c0929722cf480c4c78e3608997460334c1a606199c0b2cd2a1ca6a0007afc98c06896430dbe3d572f210e7e21c1807da5a80f4e0cb09bec73ea9940c0a2e503ef34334f82cda2cb958ca81f8b573d6bd1965b3ec83b96631dae2cf5b1a85889dda7ded82c4180d0957460dc8a682889ccde6132a98fa54b4a2988c8ec2ae63d355a0e0597c95e28b5d1c2e51886aeb494c70a425dabb35ae13a56c4ab0645204c58b620d88288988e48ab4c4212592edbadd999062028f91672d2f1982d480270a226226f89b4f16c4fd28f8d290b630d4ae2d0f32a19723 (by decide +kernel)) (k2 6 9 23 0x79525504efc06726e9200b42545596cc21aa4f2c96c51974444597e1d166d4f86cdf9e5da76cad4286a46aa3554c4fc08d99158af7027209791866516b3744044e8823d2f3226643647a126a11e5b88a32e87993ee65651b448e6b108c292989a29917b986ab282a2f1441d2f26a881a18d20928864444c557842c22985a7794222666b4735688bc900175e1ad9e331d8bc40f4cc83cd19cd3651ee849882c31d4a222d90c10fcacbb5722f18356de7ced5984524d1aec02adda1c955198191092878ced20169e9c0a890f206658ed4a9a283639281d1e4e85bd8c58ae8f82cb2f3344b3f59a59e5d835b4b588d5274935888b791930859756586733491c9f4d4a2d6f6419dae693480f8b58ed625a7a4ad2f4629b2920f28bc896c27eb7964434a074331dae66a86863eb4466076209e0884943c675910d43dcd7cb8e0234fa1ef8f7448801e5af321ba1ebe9c8e4ec8e1169660cb450ada31854a24bcc271dd193b284b63d077b2760f17829fac08cb520b419a2088b66424dc0d328c2e5ad167c625e6680acf6423bcd9040b288d973dfee803301a201326545c901128174234a5acb6d536a02e5084908d40019a522d400d46208c8c41c156212d665cb1341190cf280400c8c2ce651173005851f23cd344135573780400056fdafd74a0d494e1e859accf9a2946a3ccbb8de591391933 (by decide +kernel))))))))) (s 158 (s 130 (s 119 (k2 6 8 18 0x51b0464c243e597b529f574fc7075c9071d374764101d8614510f748b329551442303ac39e5a39ad4a30b954f4edc2a9975242dd842d5ba4781456f2cc0bc74a1ed4648e073ca4603a1de78b0b4532944654af25a92d80912f94763d430c713a6ea4ee378b81b6daace412d68584d60004a8eb5e588e1229bd9804d5690a0716821a982cd02d605244df5ba83538fcb3a09aeca1a1088424e2691590c9a4bc84b577648e680537ad7088319a42879045e21791d729d2b7027caadfe9788504f2ba1e48c060902ebc6e32db178dc31f5858284fa3aba918addff484e2e0763 (by decide +kernel)) (s 91 (k2 6 6 16 0x67c0928a280a0b11b37a43eea4e99aace151d35668c56aa76e9013cdbef6f8ab821e3d7f2c1af2768506825fc7a324510fb0d350775e52304af219278f0683934ac3a623 (by decide +kernel)) (s 112 (k2 6 7 18 0x132140e57ec05cf272510e4380cf20199da8482b9cba6a50243a0a70a79a5d9520930b07e4037a64a318796934db4d34c2c1f56bfebfc9c8c45598d07058b5095484c4f2e2123540db6e75e463b1da508e482b1b44844a09554100e588cd28cbd0e807960d049c5140af46eac41decf097302300824049850b43a71683421495e240182c79623 (by decide +kernel)) (s 70 (k2 6 9 19 0x354090541c48f4edd12148f91d824d4583660b241424240184d520928908b980e86899a277283d27bb836ff4e901b53107965b0c33c785028e959e0389b7020d1b4db169940671e14418f3a204ad0794415eeb0695f814e245c06717043668c32ebea0a68346a6a5a9237a8837e597941e6a738347a5a5d05381a3dcce3d2887803068ec5caa068c59424dc8cc6d3632c4742c428a2b396225c2900200a129660c48099efd4bafda672ac082c5e091b796395e40977e07640d06916960f345aba8641e153b27967e0127c5f2a003e5093f75b903b521049c8c46f36292cc02446a856c10f7303923c046224d61a98146c0d9cb226b8d1a01186b42ab20f1c849e2cd0aa0b0e3c89bf58940deb8bb5eb10b10210394fa1a2b20126edfbc424e47a3 (by decide +kernel)) (s 147 (k2 6 8 21 0x13689208e88d178366d57366b86bf58b5cd46dd96d6eb11c3a354f1c8b9e30acb3183d5fcaa56617d0e7f9856b806c80e57e2bd8ad72812c23660306a34a695ec98a2b3f944e404c288cc38742e4f308c64a3c8a30423800d5d0e56b103944b8c8cd5712571f8a2b3524b232bcca427c8945a7bc9af061a80a295504a902aab134c33a76a9413ec6b008297523e9a00aa049231d3007814e46e779e32804c97b94b005e0d1e617048881168c301b0307638b118cd0209dc94c022260a1a8dc4282b1f5d4637249809d4615220e9e0ba9e5881e3369a3c2bf59bc0261ce8bc29b2304c52abeac7170912426390514e2d5925e1198ad13fed3a2120af75d3c1b3b0ac54f8b0acb3dc4b4d87a3 (by decide +kernel)) (k2 6 9 20 0xd5a15e58a41200c2c3d2dc9bbcfa91412680055e52c5e1d31e1ac13d005c8d72c22b23918d1b910a4e0945b4d70d48a0c6ad0f4e4720a59a04d445779c9eb449e3caa866f4e13c89c0b2272d127d1609aa7004c0d985a53754af80887b9e709ac2e350511796db5cbcad84545c72582491c287b1e0c721b771356256a1f2cb023854408a60521d078c348ad91c6a421d2f9e2b1112f066a8c06108c3d13cd0609127c5fa5c30c622d0203f10e643f3c8c76b980517096a9241b3256ac2684d7a72fc7931492e578047a091886908e0b8d5c58b3a1a24cef404bc8a3862f2121b398d579c67a192c3b183835ca98c463a3b5612568900a298cc76f1037ba4968c9449a5d79e47560c4e1a8b93ca2d884a742bcb901a978c1c71784535c00b7fdd2f7302e3571149d9683588551c465d2ca1a2ee7382e7929209a0c66c802b0e43dfc713caea38835a69ab01e5f0e9cf30945d8d405cd21530e2e4b963a9d2d7293c07316ea28e10fe41c92f68ac960b311ad3 (by decide +kernel))))))) (s 136 (s 68 (k2 6 5 9 0x166bd73368294404434f8a16b45a8785513921979e223003550ec113 (by decide +kernel)) (s 122 (k2 6 7 17 0x232e026d13680b082698f99ea143a3ae0f2690cab462cc0691dc9550c123801b4f547bbee5355842207cee7a63561843f2aa00334811810ec2168d99fa56b9aa58257396e89494de85944be4530017465768c48c9aea8c05616d368f8414628b354aa221913 (by decide +kernel)) (k2 6 9 26 0x62cd0b168f88930d4c26ac056d1967367bb17d02428c748a4116a1964734930126a08b585b4dc286233133dd183402735b48b548059978339ad4734c7a143b18209ab0150dbe62c2292d71121cf8d4e36c73540899b38bfc88026d2924184f70014c0a3914a2eb56816011967358ae8553dd818e092b75be2bb7d167ff16a6a8bea528b019ccd0e2df30667143e7667b857ca2d06868b5a0786412a2e80cf8618088cc1068cc7a6accb3a784ea6414da6f730748630d7a301424337035de9acab2161833e79a80a4530262668b42aa014d3b11a81b75814c6cbfac25a28dad0ac302e3338260fd3620851b03918185aff5346961c3fe0a48a0ac357538f2751082428c5c60ccc54cb69a7cc0c2722d183d25514305b5e9a859b05a74a47fa9a8a70c26cd1a85c2a42386662ba186032e79f170fd59ec1d77b0339323552eb1872a3f471289c581b36470c28b0b61a6118d4bc823ad9003812230e9821c2ecb5a629224a9a8e69dc8f2c2df091795f80858a2382331c3954225653d21091b37dbe92b005e638a8032c2168d99825268515e7ac045ccd7e41119b50162813aed506af44d0f314a3129a999b187b9a71ea60805da98012f006cb6885933405d6affa312859c00b11997599ee60780880271cba437c191d9e313bcd59ba09239c342b289bfdee820b8628b3c9711804630b22694e4b (by decide +kernel)))) (s 112 (k2 6 8 21 0xa5a07c21231111b2d514fad293ee738b6110385cb593c888c5141a8c20e8b5a51ae1a8f7c4d43f0d182d166950b08cc034620a6a49e634a5ad0e21e8acf58a127bf0eb910f80362033852875ec286db1c4ad882a7cf06d6ac6c81da8a0e908568d1c78a187e2d211b40d40ac1d3504348f88b47255da60e351c051818d2a2e7608b6978c180d062ac0fb9aea72b92f6b2db943e15586aef34594bee143ae5ce5a3a01a3508664034a4fb5ba0a3e073c530b8a35507831c8d3397415945ce2e0873293200ceb8ac663eae1f0b42cd1557c4a0738f89d302e6231d383a2470528c0e1f7a2584a55290491c567c423 (by decide +kernel)) (s 154 (s 68 (k2 6 5 13 0x3240f4a188e6a81791009322c51a887c965d6ad100d6e43 (by decide +kernel)) (s 76 (k2 6 8 20 0x232dca00c41190a7074f269460a4f2d3513041d4310f34ccae39d50422ce872ce9fa48982811b7dc098693d14373faa13c42c53a721a16311b8ca7c06613491823c1967408610c160c6a3074f037035880a0ec0d8f5bb446e4a0889264bef945e0520ec0927c11a83a6e63c428a60b4f223725174aa47276953d2b9e73a1391373a055dba18e3c13c5b1682936192c8345ace9d178ae4c50bd30281e2120366596a839b2c894841a420672906255d06884b4727ad18ad13d685cd112adf0b2e94018e2d9acd56e81a570bf3d5d68cfe56d7a50b4ba5e68d2c47c5c972c (by decide +kernel)) (s 92 (k2 6 7 21 0x16d8cd8766448444c498362061d51ca26a9a52509d43cd452509290750f1c3509385c1b0e9aac864f425d7b90ed7a82aaba7a771abeb380ced2e209e8a3402a4274d422d079549514406203d09224cb9a781404d822bc5fbe97588ed3040dc4960a699401182b96f5a392f4b (by decide +kernel)) (k2 6 9 27 0x11aa484c9e828c150093c4845b86b49b44781dc07da155a1035d1e7c8c90e31e2c849a4fde674fd5841e09165228819829a67d15c65224d93cc3f2e311090f1490c7a6dcd89bc05b478b0a9e96be6ad11303650d26f705b45c9674e79ea9b148f4d4445c6275232f45ade775a0d3e3727b8093c492cc196dd533c880c4615126e80a8d21a4db268b9d169549a2b134a1e814d5b4e3078faa86b903368ebf2833096c165d0011c8d51b170d72219afa242604465c978a3470447e7ab279a5f9345025c3360934a615d15caa94457ea30d127926eb457befac8134a148241e37362425ef139714092079e083ba3c8667c6234d2a7a1ed74247e783c4c1d409f4752f37bb082c6151d319b8c01eed4afadaea86ef5ee683762bffd88154b6532390c3a7221e09d4dc7232ce81344eec60e700a0e9a048e5c3248b200f296996747e694eb34cca15a095707ad1bb246c0d23d1738a284a727f824c3913b9009aea226e6b5695e5f318c3e6ef2ea4fd1b51d3a2c0b64dd0cf3ae27ab91c8c0f3f87504000b6fb606a2de98905545562d0a3e09fce0a00764f52aaa6236ff434b24533246d8a01649d1c0dcd1fe049a2f5014ea6b96b91d5107b08db803a5d5a0cec9d5e1b90332d298c75b9645a4d02bf9e8864c500e7a575384065893078a6519c0d2c02526d0b200f7e0246e683449837e6c4d2c14490471f495ceb86d8ca83f51d0b088b8244aee5d252bb730169d839712bd1609fa5ab03de38fcf0b (by decide +kernel))))) (s 148 (k2 6 9 21 0xe975fa9ef757c75a24e387582c5028025889222afa01457c6e7751c5acd2dcaefacba34b9ef4d5627688c877ce1c65e81943781c4a76b745d01bed52d03c808e98299da649e7848901838e226a9839006a326803d092981256853864ad0194d62d1c0d3a981d332d32d422a6632ea194361905a3a2da367534dc0c2c55ab4517cfa4105080012c19d336a8122aea6d3a28e08d6b4cb551180a823602da64d056d030d98185945434a64e72883698017ddc829a4f582ca4c12d00759ef0514367d129d560ba7a623e502013d003813a57867a5b6dd27d471ab49280c306ce62502d2ddbd698b361e6cf0339a728653129d58a922c4a50434bda623b5a8ae4c581b860a5c82bc7189298658886d3d1e338725c0db07de552983af50004f3502c8c42cd2f19a25406c8b9a04430e4704f030a8baba6114d1d76350b19a3333de455004dae2ab592399a30138ca28e0535843ac8d3728b19627bb26c254979354350010e39200b5cb5001909fb948183d2c4734b5ab3 (by decide +kernel)) (k2 6 9 23 0xb3a406010a9a8c32e8162b301a7c06fc59124f52028328b32a5b1cc22d074e23a3e70e59e911cdfa80c56e19306cea82407a28dc5916fc9f342b75e71515f369ab4e4834d8c4a224dbad523108906a03671771879c7293a7127d419ea4ae3c6e1d4ae8afd819c8e84667caa575a86699d3d2bf019b71b6c11b01bd8861d08f8b92dd6d0c015e2925f9d043a2566835b971a47a5a3325823a4045e01d0d5cbda162e428a40e4a5abab9a2cb73221a548e443aaa864dc3a309aa2ed687369824fa211973d4d091b7ce6ec4740a485663c221950d0e1d04fb4163cd40f41cda39725cd29016bd3b089f4a3150e515f034973402b9292243756639208cf16a936e74b6e8e87cdbce8037296996fccc6e1686411a69d219b5a399ed24f9075347ce1d8d36e37455e6060219f8cba04ab3999d24b251c913d03c32e6e7ce329b5e8a4faae8e87c7e719aee35543a3939058a4e18332c9d7062316a0606e66785f34a3b83118279da84e1048169ab9479f2eb03a3cd2e668cd188d164339be0e4b906cc0ba4972c4d10daea60f374f9a23c75ac01e1fea8936c9e0afce5967a2b4e71d6eb0699cb01573a8a87f494840cd46c1192690412ae472a99400b1b8a24b906ccc683638b350251b889ca8e2110928199d49665ad14dba6e3658a388451c46dc18c2d6b94711865c972101f314d89491155d04819c4bab6204ae4389cb3aa4f151727cb0d345349420ace468d66a322895c1bc31869470b8874dbcc2e516ace2901444f0b (by decide +kernel))))))) (s 122 (s 70 (s 166 (k2 6 8 25 0x15c2523d7203c9a9243b7b83aca759ae80ab56ec24d1433c8fc3a720af844086b50af6700b5a5f1687355c801c56f4c366b9448ea6806428969288998d0a81c2c90180b00aea20c4d9698d4cbc78185f14ab68884f7aabe00fc70b99a1c20033292807231da149a79dd8e5244a1dab4f5d4952a70ade7042752aa6814c892492db2442a3a2135e28b02c4703649212a2ac0e5282bc801ee7c49247081ca85ef5e43522b2843319e4425142926a28141b44251c844a16fd06735c31e3ad75038d0c10d64964515e51281eb34c224d6b0d3b5352caa6b5a50c413131ac2a4124925d17198a2214c0d69f9e8c36c08a55a042a45496a4852ad12ca2fc633 (by decide +kernel)) (k2 6 9 20 0x1aa0ce6e14e10c61a94e543c688633386934a44dbefc5f2496f8c15b1b49535e3f4bf3e0997243268c4954c9ada72d1a5f8600e6b590daadad1cde862dc9af4d14b302f1db6f90c966d51fe188dcda68b65845eab050c203b178d0fcefb645aed022273f1943489c839c3beed0dc2ee3a8cfc3f381f2e0d2e8dd3245f58ca0cce172854448df6928059cd6a227a12461d053f334855becaa3814aa8fa6a22ca8ace810a16215672934a251000484a01623f1ce7051fc51209752c0e493eac55aa85502bab68c4750c9a3cc575088dc9a23e937e567a844301935157df82690d42bbb3e825357c45a61ba97cd24f3019ad318bf6ef047a4ca0a45629a808af5ecffa4f6863053c1f8d928c1621396d455120959f3b95f08513072b4842b1533c66afce897db226666b00ab26e1c466141a5eba1532e9d4a206510c3590070b5d8e1a94c0144c3e93c2c76bd76a4d2886350d0605313e35494c2a2227ea2229047afe4d571d551633fcbde846a6d0ad6a7930a6874446e2102846c344693c1816d906f34754362f4a4011870882b85168ff3a284cd2a09c8a8388268bae2a1924e4b (by decide +kernel))) (s 78 (k2 6 9 27 0x2da44d0fc0e18dc8334439c153dc957938d387e6316b1222e534750aad1415501a45e226b4153f4c04285d2675ea5eb190342d660868cf056608880ceaf488bef96d61047afa6ad1ccc880c92f46ad6921bbf365a428b84287dfd93dd534b749a226405235ce8005046c399a538605de7aa4250317c0901c45826368acaeae769f349d501158a6a817069a90905002829a281fa9a94b2a62cd1549f94a0427759e095ae4a81917571534758e5068152cd611c925eb31b645c3f4cd6d1289fc92bd8b4c97db21a204aa321d0298cd91548c0192870011e2fc55e015aa0530003a016235afc669d1f580d32ab40a295914844d4e7a518170eb4780e6038502e340a82b0a4e0d36169491804043e61b5c2935652a87df1b583a4a422202f1bf3abc4815718a8253a9c7717d918a4c024d5263af5a223ef8a45c3c5af4e585086ccd56b523009eaa88b4b88c52be49ee41be9121080e031c94815d95868cbe171c2915330c5b6f8e089acdd12c8a6672008076bdbcd543a5f6963373a92a3b8823d756cae0c88c821a977460538c8724719f10402e070ad4448221491ac9e85459d33049a656874e479d08520e858f423ea652fc6190a59204f1583a8ab8542f01c22c182146c127816699a466b5c93 (by decide +kernel)) (s 62 (k2 6 9 22 0x59ba24bb56377cb7e63316887e6852d55ca1ba31c07149470ac1e7b72996c92924ad02ec49245d08c926f48a602dae30b5db873a29796800d4058b35a6bb745e48b801594697e7d98a1ad842c2f16ed2464bd4aa61a10801d00bf2c89acdca8a6d6175e847a6264b0c2b8d15acd5202c26239727e81ce82a92417b1798a9e5bf043330729cb18a4110a4424fc126cde6bf2071a320718187ada53e79598bf79545a05687a224500bf2f8649705535243a75f2ca12752d06806b0ea6af566f163548a2868b86b401bd4568340bcf00ed5145af4b03406ccf786304c80c7e40d125402aa252904814c342986a336154eaccf8ca68900b3ae16cf610594c6a41a033ab8c94240e70d76b3311eac8a2c22bc968f2996c22a21124be48dcc951331f8f4100580c06bf00a07a31cc9721ba22b86450329d20c3a0f228eb29893501f9b65081c124d08a2d669802fc2c250568c1a640a4ad12321b250bf219a0de0076014c0b870ba2f2c89c73 (by decide +kernel)) (s 166 (k2 6 9 21 0x54e506a49e4541cb37163d775b87811eb9268663cfe6cb28a486203d30a2988d7a49088489e4b42389d1683a70a634795e6beec475a441c2aed3698e4d045c331f90e0d1168f49170ef377dd89c4c863360f6aa1bc5a7d4d203b0abb2e219d146589d421a69d38645be513f1c4964ca7e3d37202d56c57f1f29171ce68d12d3186dd1e2f0df990856044741cbdb84da724d1d1140cd2c201d58eae73e5d162004eb5f8da6f1d46922fa1a2075796f0abba38e74cc6cd382fdd5bcb21d78a4d202d7cae7815c623a3d168411302c29e2142a2ada61d3a89ec45f0c9a2d6cc22f1e3311bd4e4b4224884c3ea9a8487340013304b7a9cb192423c490abb518023114b3592167085c255e0cc066500c6986e8fa8c353f3101356927871ce6202d0ed61d4d454d89822c5282450ad14de3108d545896a7d278b41af1b421963a8400d08c0a9f8c299cd8231010c61e247a61b46fb04421ead58f3910078c125666a8bd50e2570c679655d60a5a3c5a0a4164933a6396a30496a22c8dd8078e2be5d8bcddf762124451759100c9ef35f47460d3c3a2c5ad4fad0b5f8c878a1cb183728eb23f1797318d42cf18f3c977d0ade1516b6b19a3cbecd17e91a45212a8f56fa0820d459c9391eb3 (by decide +kernel)) (k2 6 8 21 0x166bf0385c14ff77265056d186ba5ad13d6854470a3052eaed68d3505181d1c888c4f571d8af4497597084023d088c04822c22d8a1983a70e578f94c1e8d5814863aa08fcd99c2b0ea2af85b7246667bb17a23734080a2cd629a958280b5b17d04492f686ba18936ff7b1873126130d2a314103bc8e49e289013b30c0a67cece0fb2d45452707c7e1d3c55a9c9d1a83bc91133e1e7d874d1b6549c351118985102b21b64a8e02934e085f400c356d3d3676ae9601377f62f46d93e777db04415c8fcb (by decide +kernel)))))) (s 146 (s 70 (s 74 (k2 6 8 21 0x3adf048009cb8a388a98b44881b9857e5f9daf802b1c4e7d50c8fc364920f15f36c85476fd9019b086d28e68a34b9aed209544e211d0cd72929f9140c1242f3e817eb3328841534542c829e1938b81a456ccab107da4a4232196b41b7699804c86e873ca8a3056d5021aed02433c764369962fbe2a59a010a37d0a9121f168326232a0ed714201568852a09a91423c2c69aa4cb8de5124b21738a8150a9c2a4d441932e15248f5b318227e82f8d8e0ab56a364b004d415301f2a81fc25f5a2758ca4e5216548803a72c640c63b24de1860a2d35da64e20af1fa1d45714f711a8db20a17354987e48945a7128cc6199e06d8aa6654223a02706cb23a4a80418c03c2fab (by decide +kernel)) (s 92 (k2 6 7 18 0xb68d1e8e699091b0c701920350792c65c1211cad33dc9b8f485150141708b06467819f75058d9c49e818a544dc31880ac86d25a986f4cbd797283d18e2695731b90318ed1266a145389e904724cafa6c76185a4f07bf0a4d7e0ada3147c91192ae5bf0c6f0d46637534382c249381904a0684aa5412302a148b08634ea6c5290b069c046f5a3 (by decide +kernel)) (s 62 (k2 6 9 20 0xa3b629045046244db679e98819b3029d3857c023310a8b7e4281f0215f9c9239c12933444a3dd419a0fcd159057a29681050714493a5a042a9208d86c900936e318905d2d9074a7a6638a2c5716cfe190091cb7c319284665d13ee779161873d2986d1b14ee01869c1be3b0041cb239e64227a6c51088fccd9032e3ac1ce98940122924dd2058545f2c50d865c3459cf7f3f9048bca26102daa00242ac2506402c4743552e5f3c63229d9346402e50e7a81724d1846481ae5a807a102844d19e6452c271b0c4e89218c6983b4a226c16d0965b548ab93f42b80da9c2d068c3805b60283ab201b900f4a4cc0acc664126101628941d822418038a7065d0d35b615101862231140a8259779821921333c67435d254a2597c48e782adcbd670aa29e144d003fa2867e101623eaf57331ded8e94ae28043034f16c54d0937203d004a39cce429a4cc0086470099962a657e8605e04ea031278c47c3 (by decide +kernel)) (k2 6 9 20 0xe9a35c630249ff39123319bae26680630d9e4b222ea8aa210e34232c17a6cf22967e33ab46490c6ca2c3628a9a85fccaaa6951d2a446d46cce6e4eac2c5e13421c944d9b15e2998100d93610111969d0b308234a72057aa2cc236117247a70a9507aaa12b226573d7c7058954519b2cc64fd2a126aebf81d394d4562972a26af1c14633249138c99d4f8c4afa2203286aadcd55282dc32d33c579209d8e359c2ca8988c069b459e1ca2ad343c2510b35da545d36bf536645e2d8a103641e0ca9a341253fd0f268f5d49521830c7594aa05185881c3d2921006cd21d9e6b4ccada6255ad46ce620caa601219c31657e4278d18230ad920c2e19d06970eb4915913154f793a2e74385224d719d27811c93148884d1054120b8ca50854da479a8da4a1144fb9d2d0d72a584c0c21069aaf50401209c3d1953 (by decide +kernel))))) (s 78 (s 140 (k2 6 8 17 0x46fd1f700249db942afbc0a70a2086746c98baef118a392ac2881588c88d229301402b9c0c33b534d410c4a57c5191d88943a4640430abaa5faa535c8804c8d595311d3d5b030a765e262ba9ac01eb8cd615314b140b1c5d2b99d4de69011a0923894c8a2814c46c5105cb50011ee42f860031a97e365ccc10d73a43236a53702309a040a2d310e905ad8e530288bb90385a640a201fd113d481ca9a9bc360d12b8d30c0b (by decide +kernel)) (s 119 (k2 6 7 14 0x2db47a10542832b86ba05529b551605a94aad7730bbd21388a76600d3bdb80b8d41ca1a9493a58afa82605c6208426cb51881b5283fa808cb983c2cd34415a280a5aa8055159643 (by decide +kernel)) (s 91 (k2 6 7 18 0x8be49a365821a6cd60df608bc8540371b1c6a09f744a7e1b06fd1c6da658f275453108a49a97d287a8da640a09c8a1606338db5cd18d1d3c275d4801a360979009d2a0c245757d5815b2dcd92401e1783 (by decide +kernel)) (s 56 (k2 6 9 21 0x16b4d8c46a2e6f301ab520908b834d5f434167cbca44e42ce8a088ae5445b508d814d8765a8198d6cac28996f8c66b02945c46023d190f76a302f1a111f1ebb13c8334af506a9af277044f00fb43f868834698b1cda82b459a7a62820a7ea90c22cda3fa9b911731a0d74585764a10d7a06c6a85a8610834fa57ec9a5fbc430514dd692ffb85fa2861ab1ae551815f2b534623016b7d6f9c18f435d8b6686a00a2c8856e8728aeab219d09f4a32c8d6f73631321d97ab7331b46bb1d90ae030a31cd6d32f5fb4846a9a61d2d86032d895f5e36b8a4832d87505bd0d7aa75c41580118a40ba1410a48e34d863150c7a00a2a847a352c32a5d5f4346206172323484a906ff3ab6231a0e099267627163c58278a2b0c149ab0563a32cf021f0583579123be8a866cd46fad16a5d44659e2cee4d6598e51526c2114686180185fc5e7c4310ad9dc6541c14d0d70970eb094543e9a841ca268cb2d9689e5c52311c864d0016623dc89ef980e8b44ca8eee7cc08419a359b3fa4552824a30a2283e00caa8431c6a90d3d1c93 (by decide +kernel)) (k2 6 8 23 0x469b7728a120d1568d3100aa87738f623d3587469a04dd25414d16d0420c651d47cb209452788c2a02053ea39c9304a106a29a8e8e00b1da94458704c17f4c3aa2b0b748c62e0114b85f4a9450102847d44315b83190f10692b9560d1e51a80f310b740d0c6319234258c30343a604ea68141c486a1692f47f691e9f7018032a1a60d7afb45f8686855836a0a783745718824553cd52e04980ac5146b200a0243b4015794c1e16e982596128603430a58a89302daa59874e8151a231c954ea3e20c0642e40e49f16c99e15390558320d28f581a321ad3 (by decide +kernel)))))) (s 62 (s 166 (k2 6 9 27 0x6681e29f5c4f441b4249e10d3a5736f9a8e869c60ac476ebc13dc0111e01853e5d6213ca978b090834e0556c22a659f146951a0daf95ab2e30d0a311ce3c3a9add6c794d490b994b356914e1034b9e31e5966cc96c54928e5cb205666eb4580d8702d7c31293ac1ad4407a45195ea01d18bd1412ca2924ca6f97d31e56b314b8015aa6c23148b8ec66e3fdb00caaa9a4b98670a8a9a31d814c0663d592612e3232180c7114c25db6f868b6cf38a15375a3d4b93d55b8b98580bc78565ced03ecf51fb96278475e6408c50c8a05f719e90c52a94007a01206ed6248678d2a975619dc6bcc05f0c46bb540053d184b60857a9713f12986af16b37a33325b448c7a081a2522b1795141387002994d5261e585c295f4d40a660d100914401e5937984f402f46bb443317688ca40cc026d9024045f27218fa9a4184e8ba54643148c796170a44fc626234c08faf225a04f52f4e78c80c0be1913cdad444664d3d3881a4395584d0f342385e4334e0d98d7f4b9caebe69cae84422d72d4c430537f6f03a82233cb36688d1d847b28847a70230ac469976a2d1c30b5f0a5aabd233eac9a8e029af3af9ad572c880ca2e5e56af2a172986bc467976bb4162adf1a304603b4f013e50e9433861d8a4443340764d495fd558794103cf468b5f41183c25b67a8ba8796c063d298bc01b82225ba3f23270b81f2fdf5373821a8f7bb1c66cd155036e965d78fed0e5459cfcd08ab238f2de80a1fa29caaab8230180d8ae348cd377638fb90302ccb (by decide +kernel)) (s 182 (k2 6 9 28 0xa7a846c01a32f408dfe7706b4013919e61848a591f62a0849d84901e0de46632842006ec1a671e9a3805c9efd914c74fa514454c1d81445766f1682ca4889a401a0268c065cf302c4904f48900120b1082bcf0afa87b862010d0cb52fc65b67bb0225330ea28a08c945513cd480b4409829454134785e26e904027552e084faff2d5987a64b970a024ca2251411880364a5e1583401bb96d516170d1b33c674df034505c30c740cc23f80e240659ed890869c040cd2e0d04835f9d19499a7280c9fe030882c9a427211c006c5b4dcc29d8d7a0119e00cda0a95a74fc6ccf5518dca26170c16091a0cf1857f72e2d1c8f5e150e0328ebb843df0146e08c28cb3a0cd8000a328d145a4dea1d3870d0828183ab65ebd0a111e1605d969b44b423236a376e310b3a28ca334ed4c4e00baa09a2e060ae3474b0a014cee55f82beae8e04582a6b4d0a4c1a80babcf4ca222b979c0a98c585f1232cb09a618bd88bc46e15150f45933322493 (by decide +kernel)) (k2 6 9 24 0x306b862422960228a1574202105c1a0b7c64361c293160aa21396513354da40366097102098b0c3572a145390002ccbc1ac12808cf10c4bcc8444c569b36be1269e8868b006b9dab044bcc15d177082cd1b666fbcc45ca9b04456d116802f8629f3de8d484e56c6e75525c937ad0c35b3d2200bea188502ce39188072ab6751807469b48b6ba9c96c406cc19634d802df316d77a032296780902908e79f0c5207f5209f8d668d5a60cd318908684606cab8d16699645bb4070cb815f443c7a2410b8bcdc6f16a3488b844c8ef9e34ea197c14b49b4c826d5a6a2053960ea0ae81a32c4874e005d9739cbc4f825a0128f3c126cd03aa86e7a9ee29384215033d5c2d0483951cb74850a8a9dc52f0c046695023abc2d558171a80bcfc42b034413a88b0bb3d36da6bcc2b131054f174085a70c2e0b3bcc52e8210889c93ccd8f3c0a49c1f96bc08ff3ce81583105b026e565cf4b97ca635db61e817c5071b2e47a5b00849cb405c4a0600c57f9140a7412ce15170c7cae4d59962507d58226a70a4c15589f6d6218c05cc07d5b33 (by decide +kernel)))) (s 166 (s 46 (k2 6 9 26 0x56096bc99815d48e6d14d593c9418f0142192de5a63509e849a82cc45314c1fca28439cc2f341963b5ea08c611a5ce60969f2192ca2d1240aea61b5053156187eb14b850678b1404f0a6358c1a834e8a6b4116af517369aa3219af51102bd451b3c432c3f0e6bf386e50bb4146143950fa976cd7022653f08b0a6c4fb3946a07e6a32fcb72985c0d8641ec05c4b8a3f21698073608df20fe0a9ae3461c648b71af341970857ea35730092431b0c8a492f844d545ae42827f3c334a2df919c6592f189c6d0e9f895346362a830f4356f3cb32e15af9a60cc81a27a1002d04fdcfa4d39693ce9404f780a27f3d17a08886aa042e73b6cbcefc3cb8da3f02855e5972490c663131aca98f194c8e4c5c084360b086c0678e2829f0044474e5d455f9319b2c9e6456c8446acd8cc30b43b48a290324f8606347c95da7c7195033c451eb155be08eac84461437cfc38a4d6c5ea833a988131e4905408b534f4a596d1a3530d0478601192c1d9e3967f9da705c6671441ba9b2c8ec9a8a41e00784202a80f040683c31b3313057b380181514999a351b4d22d07c622af24a9bca678cf842cb3a1a15e31b7c52228a68df2f87036c84310b845242260b6786fa6253d24954ebc1863489e87266625eab28d73563809f268df05a3663f2c843649a04113a2fd23427ad3b068e108c9360b10845b0f385744c5721b60478a2fcb81a3dca6eb007a0c211c33332ce992685e663d018caea514414b463e2c17be8d996b7d2c77229ad5f96cc32f8b (by decide +kernel)) (k2 6 9 23 0x44aaed0322ac1f0010de84544cc449002c96edffcc6088c857f3c66cac10e32258d0f7283702d8ab18ccc0743669039033c2d11ccaca8bc8fc87af063f189c96b19b4cce168f048b534a58d70805ee3547b30594148e6b139271b7c1933168015e60734d915e41424c55e8e92578f34f63aa28bf2979379647a80d453489446c1003acade3c2a01dc3630118ca2ea82c0b3a7f4a925c4b5f9bc6a11095e715465bc326068611229b3237e39242cde11ec158ad6a1ad898531a50df3d86a7d51208c42e6f71a125a800c173cb1882c8196199d110c43b7c8219e24661d3a84166f518bc65c9229654c16833e9e8b854310bd9418b0e8b8e4f4318a87cc16953cb09b49f2ec20b84c6f415e853d558172c3d1918d0cccb300b934bdec10f8b (by decide +kernel))) (k2 6 9 23 0x996efd4cce1380310847408f39f2cb81b488cb0ed4fa0679351708e141a78f105a499d8f7a10d9a30674faea0500b84c7508926991a171f6f80ccd5322ac30626ef43a8431a43a1a8b99c0a21313a605d9704d1b24f49924c193a8547e1277bc1000a2a2ae1b77b802a3a73dcb824f1d7369b11d480d049686049e7920b15234202524d27e5aa550cd24930604e8bb04b06cf3d0780295b35a3c3511e56f52d069c6042ab59d315fa22d047328224c1405be3926ab14cd30c40d8c02b82493cb2a6a5ce60825d5ce85c12066038da024fe08d0ba8432cad016e8c76b89ee7cd4985e196d4c02b124130797c596d8211df8654b4146f52ef799e2a165b0f3e8924a6067a855a843223137a153fc852d1802d5a1ae5429dc829264b6c490c6bb5c97864e088030db04c0cb8a48034674f102e26f53d3ef01a640a6a304268cb94b946115474160b863d56a170a8ec327003c1b33 (by decide +kernel)))))) (s 130 (s 128 (k2 6 7 23 0x1abf487f906934c1c8c41cead9a1358874ba3d756247e312d0a5cacf1679389abe86954c6014d612f244e06b3448f534b44496763bcf8f2771c93435aa79b1d0d3adc834635a366c912457aa67c6697c24afea1ddc800188504f1aa671263349b134b5a419138dc20a1f3 (by decide +kernel)) (s 152 (k2 6 8 23 0xb33475c498cbef7b68e0c42723f71107e3d6a55c031aac908d5cf064d6ab9e230ad103222adde51218c4b5c8e8a2966b520858f4e3e96a4ed429a665148cec2c9c58f22bab74df765a0ca05c11eb042e0922bb291c73d2d5569c65097153509110abbd24fd4a4662f2d78bc22525c7422013ea0ea514b58b15d595712072f9acdf2333088b5f1ea73e5c29a802cecc2aea8a15e211ae50be678339b852179d9112049ca83042d6848342bc393033b812071aa8ef5d5ea5a9d204e4767e8a9af02903bedb240bc64c96b63c283cd716894648c491ceeb (by decide +kernel)) (k2 6 9 22 0x31b4722214f2c978597a7e51c88c9b63d3931596c9a0619244fc72489a2acd8f583bac79e51c448138bde7c8c6cf2cb667171e18dda1d37922c913a1093c7a71ce864b61c29e587a67451b4c147854051ae8bc30caa518872d1873cb2fab4a68b156a09bcd3c2e45292fbd269365ed189e97db639a25459f1c05c024b3f13b1cf4bc2023f3a1aa9930a786dec3d112022448c15585862325d244f0d9c569685f658613d292ad1ca6b0b2f4bb13ceacf9a4d737cf00504ecc3b507853408c01d2ea4f278c1d17120f08591e4116a8a4fe4f10322e4a0625a82697bede0f86cfc916c7039e5e2ea86e062453f0088c6af1201ee3558faca4514aeb2a7ab45230918046b4a8fc72e20a8e60b1cfa522ae8575d97cad4233884815f88ae9c3069a647081098344bb2051b365b6f88a935fbaa4ad510af6d9002a717c419292630de0d98105349e0f4b04af06826914538cc1a4791c325500823540f0098301f9333a1ae4d902e996812029000a63209a5c892bc7372a5840e20eea96dd15e01aa8fcc461b3c7f32a7eb01eae8ce44e1832df139b3ec788205349e0f4b05a962c90eaa74a3d8b5de56504e6170c72ad5b3384bf3c450d9875afabf48834db10bb5183e58ba81e2a528a1345d3e29008fca20aa180f0ba634c58820a25381ee449ab18e28a8fa4f76808a3f342d674c89c33 (by decide +kernel)))) (s 114 (k2 6 9 28 0x1b344989da1f9c388bd5e5e93b30579b8ba93cf75312201d596d3ca8b216a499801483e25711782480a489f2430704ab932d03b328342a825eec14b89f970cce9ce4d2b565a9292895c4607178ccdcb28b22be944457ddea6983c7e4a20734b65da1909059e79e72cd16a2d5a9642dd62524f14be75710c64f45269e143e69369a749e22fd0d2a989ca8385a3a11354575c525d6696a8beefd23a10ecb64bd2031db529f172be8520a9b9573a69010aaeb01c4f2b483967cc50e15e29d29bc283bad679d211f2c257d1175775b339c909c9039bececf250461b54894b633313656821b47db1490410fb411c5713f1f2b15921f0741039d484c952aacaeefb437a1658058451c4822356198a59488aaaea225842fa16117e5f0f54e869b36b7157a6f44025201ff967b1603a5ae12c1a8be53e311fd03372842c3114324602343a7d2902849c35288c9a5ce16182a21393161228a420641424d2f49d73520cc278ba2153029ca280b48453abd3f89d8c66a128945236b967b3c8293878a201851d40f5783934fe2e3474d620e73841259d2a88a446257c0808b3e373 (by decide +kernel)) (s 166 (k2 6 8 19 0x6ab1198948306e063e290139f69b482440c4eaa1d1110269728e347269169851296d6aff181b29343d26d2d391486b9cfada3ad6577cf525aeae79dd3d0f9da9d25184002c96c01251356de44e19a2dd20a55d18cd15c2051120e01f112843a0d229e90596860949af2c89ea62a69e8c353929f0214f8c08b0b6602d60cc221cd2a1f35135a229e5d0cd224ba1aed544311915e4c3599f4736eb461f3224a757c5f282042a662520fa886816919eb58925668f8447540288988d4a061d00ec48731cae10885967b2cd0c94ff6111f302a18b7c3e71057346cc53142239ae495b57c948939cc5374f167c5a519968e5267bae8e12743e66207c3 (by decide +kernel)) (k2 6 9 23 0x8d81ec6e602af44667835a05d589d748530271c7c1c502cb14a9301d0cbc62351894a4f0c4242e68666ea845ca27286e5b4581434d0a0a362748814f0015970466024b8e432f196d6e7135010e824c66e881e934a72cdc8151198a4692e0926b0b364e44889b4f4d4e1d3a199c0c2e2dd284e4b5344496032001333b32ac37a1a2ac4ebd3c18da9290fd4b47c749d008d9c0d27c3bafb3a009e8cc1e6e962331d2c46671321bb4649a6521312cf661cd62a218ef87348b8b913b5661cde2704d1953e3bae179140541e140b09070a0424c269d05756c945bc302423670a45b7315b267218d4a4a044874239090aa022409846cccbb24c03201a9b30ae28e6d872251ac32c6d21701281891961989f6044c56781109186cf47c5ba42bf3c444dc5a0da050c42a2759125054f2511b824c699a549c4a35417049ce40a0e24a274381a8444e98015659cda1b7212ab3e08d9f2a8661537115054f8bd4c3151051331f5783d2d540a1be03aec4c266572922a659d19260d8159568c0cce2ec8f304c067a9728b3022a86e75ef3313d24415d455838b661a989a422276494fcb (by decide +kernel))))))))))))⟩

end OMA.W315R2H2R2H3R1H4R9H2R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H2_R9.H2 :=
  OMA.W315R2H2R2H3R1H4R9H2R9H2.closed_to_case OMA.W315R2H2R2H3R1H4R9H2R9H2.closed_root
