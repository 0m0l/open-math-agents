import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H3.R9.H2` -/

namespace OMA.W315R2H2R2H2R9H1R9H1R9H3R9H2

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



def initR : Nat := 0x80100008000000000000000000000
def initB : Nat := 0x22822a248200000000000000000000000

def palCh0 : Nat := 0xb72d30b0ae37b1278db455a02b59a62fa8ac3470aaa4ada2892c4d2e28954b977836313938a7329e336cab9f6ba96e993c9153439ba551849d3f3a837f9667a35b605f3d548b7c989c72585c87934a88773564623e4f42416a4745808c92a1507690409a94747a498644568a4c485a8e4e825e52
def palNc0 : Nat := 0xb3b12f55a7a4ae2da08da2aaac59302c33ada83728974bab704d34313632a99f959d896b382e51a343a6917839993c6e5f7f833a8b3f849ea59b35774f5c6c53a1889c9a9842727a67603d3e405b5862419293647c4796494587545a9444808c744a6a76908e5686484c504e5e8a8252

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h109 h125 h115 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 87 ∨ i.val = 104 ∨ i.val = 115 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h87
    · exact h104
    · exact h115
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 111 ∨
        i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 125 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h99
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117
    · exact h123
    · exact h125
    · exact h129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 133 (s 89 (s 120 (s 131 (k 6 8 21 0x44dc14bb58515588f94926d8179b0aa429582c15520eb71a2f5170286900508b3cb1204e72a140aca6260ee5ab37d19cd0ad5f839821a013abea1e48685e3bda84c30031988e840b4bec8435ef08e99faeaea670286b85c11ac8cac33d46e753d4802de264b8ccc07a1092b76744c182418794a898523500532a04e734205a805944c3d8414be38c97b87a0858f5c417785122a5a69172081923a957a8b80341237ab48088208c753496c82a465963171b62dd9e84aea6a5e2b0028548343062c2fb8a159c262ffe7342844e3c24aea8275399a4621da61892423df6ead211316716894ac8123d1b58f3a4dd1a59989802093674b951cb3824163 (by decide +kernel)) (s 106 (k 6 9 19 0x4bd2146f00040404c307a256a303b31db8180f7a503444c8698023178c76d10640bc0150a35c58dd18bed9ed4145a4a360634c3d2800c4f4e89d2a3188a90a5b8f3e49d6d56b54bb19658a426669f84c8d2d005158761d216a54a8435610645fad85db8cc0f5aedc9c3c0214d564def54555a0db6811176a6264ec6478c45e5e90907e7dc8a312af466c30643251984d5dcc78bcfd4eba533910d6300b80a2908302b3191c4fcc158914ba68c52c17ce02c21f1f388b08c619ae124412f35cc810c10232e8a5fd665aedea69137deb288ad576f51e94980d617611257ac941498493a805a0f0166c971958b49049928b98c5e035c16ed4cbd8a42b289bd5ab8d7a1e49069e9d9106d4ecc16c1706b96593444d4a8bf29960b538bc60d582a3088f40100d30ac558828092b04dfab15d864ddc62557069649bc9f2920f12f52cc2d2c09b33 (by decide +kernel)) (k 6 9 23 0x18b40cea1d68e64bc6a116d95a164288c22cf54435c514520218dd6c50099c2bc8186bcc2cd6c71052f00b2b5db64aaa9bc4a43dbb05c23c340576e64c2001603e57a0004941449d2d59b5832530655c0620a0c3291335cdc060e531333055e63b7386543077b545fff483df29f8442229a65b6d039106b489994448c40ccfd447f5c8e59ea23166f26cb41074144795371188592d467ae967484c39cbd3525704dec1aa43330ca530d23a23321a8c1198ecb01bd58444a49cae2f1b854752ae303b0460d1a8ab02ab0d4c0889c2a08f7a2a603b549e8e98333a916c0125980c0a06d92211fea0111304332461b40a5586444cb1137d847ea596c232de5801a0cc6813d11904ec0234d6bce809cc623b106235814866609d0f2420da0669922ed6bb2c64b668c18827c6751300880680ac1966359b2b66b90a049166fbee8f6de84b489d489b2152919774c09420ec224eaa9b90a0b5eb021576ab3a21a64a5cb39cbd3a8e80b2cd71120cd029581cbd7323a4047b6e2f19980e87e3 (by decide +kernel)))) (s 132 (k 6 9 24 0x35b7bb984db18654b68b992530f113716fb66dee226bc596fac988f9d873efba74e08a68dc1200bc4664fe393cca6c8911631b845a7994641ee80d19614b73cabf6a531150f6463b3285264a045c8e3687198672a3a1f33965856d9420e112d028045e1f128e4c46b6978e43e004a556d93000137c32bbd29f414625a180027b2e333528da1c33a515283e59785c24b8b4e20569c463c684e6df0d0382c73ec3cdb2a1c8319d3f1bcd43ee80954cc1aa57045d00515a1354b72c073913ec5049958b9106806fde65a96ca040372dd6d09a390931119073c663ca94990eac9a6a510fa820125056b515e7042c30d39ae730420d45435ee4c9c2314bb566723a211f27d68af8c63d4b1b974d2d4bb2317299c85f2c88882bdb440e8950422cf9e269bad3204dda72ee37040539e43e1288b42d1374c4823565588efcc62223485e85e286412806d91a4a0074b139b0232afb6bb70bd2884ad148d190aa3bc10e90bba11c8e56c80177d90a8b308c404cf6e939817e53d0062d2d48833315a2ba48845c62297254be9e85cb4c158239bcb49eac84913db333a5aa1292b189b34894919641a422e056697a72cf9902a05c2d22e10f1ecdb5b4ccc0add9c2d8e76d9108c864a36c73cecd83a6400bbcb9068b8c4324ad07a3 (by decide +kernel)) (s 108 (k 6 9 25 0x980456187363aba96180647b54a69b7cf70b43da81987c7630ec12d5a39184801f2bd79064ace5b8d4521ab7618c46c2641514d01b025b44de691299ac87a0066751ab1a762864b5efa2c532472c116559414d17e5964ab4ce7b5f61c971982d32bb244a583839c4cc6bc79f50431b2c82e26650d69e5c0c2b856155e7b0954487cae22120940631ef26d44f60f179618d4c95f92ac1090bcca72de9d2c8a25064b143da14bd2b348b423817b14bc0e541558f8a06eae5c48950025d2079812ed5e31d48f982e91c952397a2d1480643f18d3055161b79e5091a629cae24ad76ed23658178855e48e6835f89c88761140e7d9dea8a68aa85a61a797140dd9aa5499814f06490a38de2d0a76a8e4b069accd486a83960aa40209c18421af6942b26e05372404bd4433b80b633663cc46fb0687bc1375b0141a2ad269178c147ba50dbdab0b0d83c64305f1b638828289ce89288151965b46978ecb560e0a94009a5fefcef4295a05597b94e30ca00a58235dd814a199d135623 (by decide +kernel)) (s 114 (s 130 (k 6 7 20 0x2ae245925f4106cf2c96c36e431db4154af4d2c9f5f1111480b1ae536d33308a415596b0da49505f01b77640e76f10e489bc7e7d6cc2ac06acc4a58685c0549598d716485a465ec3672c66cc29b0de22a8a4880f41acc9a95406810c9ab494689512148c8ab09a447e197b0af355975290c34cc572231de89b35244a4299115217a3 (by decide +kernel)) (s 81 (k 6 7 18 0x526ca469cd9046e0920551ecc4d13cd3282cbb930dc3aa500cc948158eb951b11662b854d18ef401a90962ea0a16fa58345e8c534228c79a591420d4994f345b85e29053c192c72c8a102f289b2c3b2520185dad12f25290cb9cdc5adbab600e270ecd95e98d3 (by decide +kernel)) (k 6 9 22 0x3d2749c21430aea527405ae6a2030c03134d4af7fa00d31076b128a034fc32da92a6685001164346a35451353f71a510568941950dc40e2b5a44c26e91c4063cf38bd38c1222cee55e5e80ac158e64f4bd5d380453cc2fb800093305bc91d7a539e40e6c0c1a2d2d3c09094e9d291a7819cf98400b2dbe5e0c76bf20bb839a25bc3aef400053c0a2537525a1ab02b0f84149e0f3366bced60794801db7460b8c8d39505695852a558939186855a39b0fc68d2fb2f00699223d452d681d37a2131605d598d0085ea04759106923d6038c862378988c0d6cb8b0b1a426db31370036401b05bd92695fa39916890959024e0718f30da49c14089968d605659ab115511d7ee20c0940a34fcb0019bece404e2008482bf6174897bd4a1e77288d442ea74133e5a2569a44d90bb855e0ebfa05c43cb7cc02bc5a35e8c269050e008738301236cf160f5beddb000512c26459661b10e4077434c12e5e445a414992a018702d2b46290a7a1002ba248f2cb611061a0c736598bb717814cd9a53f48247b80adab7660c00580174d03df8446441e8d48f2ac1ae2f27e412e72928de2a0fc366d58ae361894366fc6a72b2d01d3c4c946bd41d2bcb15b04fa9a6918d24e9928ae1d6c354610935702b4b0499516c304a0cb354f484bca201e8d3375b8929dbc1089d4148565a91ade6a2ae13e9200b2250572b3888874f0763 (by decide +kernel)))) (k 6 8 22 0x12dd3980e003a385e580bfa9dca04293401baf2d49c98592d00e0494a93341200e14beb202306c8bc0e39fe4f4820d389075dc8ca004763c66a6b1cd19505fb5340bc4945cda2ac4c512987a73a06d31e17e1530520c388a3d076d0de7143079e915283a58f18341bbdd9960883c86e341444692a0b46542325f39911825ab616844b5aa5a16cc3027a2604acc339f10b4adb072297d92996e93314b2af18594df2e95d8e0a938abe149999958c1ca608046474c150a09d58730d444208864fc720d0168c8765c0 (by decide +kernel)))))) (s 81 (s 119 (s 120 (k 6 8 18 0x5a6c8cb68549b3850838bf120e689e34aada7e689e908789134a1cdf4904c966543c229b732a3c88eca1345045d9481182f89a2e569a7e16e91a4d0a8a009416995a0619cd926a213840bc4a61c2d2a1e8ab8559723473b709850dadda9449f406cc86ac826302ae14aac3e9d96d342b08850566e017495cd146b882adc8a59f418805ccd210861534099a21a20acccb158a037b2d2e12598c73dc21c7e51377658657a6165f5a117430160901670cb71b59a6e6e169361956419626144c4ad96ed2b945a0c808998a345241e3749261a37187439003 (by decide +kernel)) (s 138 (k 6 8 23 0x54d4ae210008fda0d3c0ad8521a9061280cf56a56001bb718028bbcfb9328052c68a2cb021499cd70fc0686547cb0d4c80635ea041a0232106335ea02c268ecb07a82f9392c5e12e0e01147033f68a9f27006685798a12e6845c734b6b452a1bdd286918bf730752d9a4542cf354a0cc0d3ada35c6bf4c3389780af249c6034685b87391943cef36cbefa892accad7a8a9231c5426b4e650d345060a075083aa2bf3c0c64595e4f1235c13c5efa71738ca90abdc3e18e146b72d42337c9694eb244e1018017b6ff5de314307488523da64ce968944855a18b95835aad22250706baa288a8793478907a01395bb3 (by decide +kernel)) (k 6 9 23 0x3a6e371695896455276f1140aba0c24d0591525e48e7eb6595cf02dce979e5e2b4958259244f9668f1a4033c806024448a21cd480307088f3c2c6b56a95130ae073c790022f8068c7e43955b472f2ae78300339814633b0d34b962b84d80983d69cd4d68bc3f073378b0f31a8f035d599722cb7623e4e256972b8c1d897d8ea904af5c504ea6134da7830a55b1cb5dc87756d495dff8a69e4f3d4117ab768c00743067d90a272683809e0826f8ac2d32224a2b6828522169404b0e1174a23e976b8dae4a15ced7e1687b5ea4ab945a58d10557c0c6a950a4e523e1a0452c2da3911e4d9c73040d05485571aa5f324838a97a9232e1b831d9633719c1cf858a2208c8bc854b8a5a4c324dbb8e7d15d20960b815d2dafc95cc3080cbd9b74f263348053cda77ddda16dda29733a1c80193304a92f3c9146a4512709b8048679309f5e0ce12c2602911ca6ff2f14204b9a2e54b8210169c68d3553416566b91425c1c9e550963cc98137ef7630b005152b500cd61c5473d5b4555f0d22d55abc5eaa2a29cd0884bada4cc15cfab74c934b0a6f37efac888ef2cae13059cd13215e6955c971b6a9c707aea6c52d1b9cb2c3a9a0aa2f22209654265674496033c9d006020c869c012cd1a6033786e066c10cbcb873889755097f5de4c69106ad4492875bb31a4270b32a2e5646f0080c10a352b2f2b (by decide +kernel)))) (s 131 (s 120 (k 6 8 22 0x1685052c348bfd95c0425f24fa8ce2efa524bc8a198af7c93b9bc5221f3126fd296706ba27ea95c992c103e65b74f9c5fd3df8bb17008b6e802175fce085a0160a27cc620b3926d3bfea913e92312f761eee050f37aeacb003779f41e11cb82303ad2dbd4a901e132af3f45a091f495bb374fd0f740adc380b1636ce2c470ea6d37646739840a56da2ce30d954ab6e96c5a0c5fad2b218a85a0d18b76a0318d785966880f64a06980500844734097c31f0b9bc15923452e3de1cc33831510638292b178a2e9e924741c26c73578c4624027791627c1c50ac5e60db30355620024941451845cdeb448b4809fd32cdf0488bb98389f073b6dd6ea751f008ecd79f4a43cf6b (by decide +kernel)) (k 6 9 23 0x76d35a4521282925c5ce949c9450c084e0b010630b07c30503c0251c4390960cd6c95c51c7f296612e9e401478672d2e5f686781aa2ed6bdf47813063340984dbdb98ba6f0e18cc6813c91204a27a79f0894e535a891cabd0031e4aa21445048060d4b218502c5792d1d894e044294e17339e5040cc906b872c051ca8615e2a407507ce014adb0c2e50c5ce5de5cf81e0c26b940b1a4da64f54050f9439da143cd269d3d452962331a7c61874e09281a073d5870cd2d472c5c03c21148ac94dc1ed6aa608a868347827c0ecc860cf4815e9a5150cb0c454c74ac7528c2690023ad28a72b103c7efc26297afe585779589544c270916146d73c8f4bbc93709fd749c27910f419dd20a2f1d5c1cb0463d5c8b0a3054a20753c862b2c3940deb6ce9453b08394920b094b96004e5245081c7092f26736c3940c59baf0d20c4492e6b44185d81019ea21c143158a1f2cf33a52f2b (by decide +kernel))) (s 137 (k 6 9 23 0x54b95091b51916ce56c7a5f6a2093de042291e302d0098dbc58d609a1d5a3454309a299e284972498062c0a284522e06a5ef4af01a88726f944f923cc5809091e0d160004400add738c3ab067a48f963a7ec80c9668c6a3ab2e3123c44984bb9f488b3d5a00c1f1e926890b7fad200340e6c4fd37402f690d448c4619f23124b81adb2cce803323c48a41f006c5d99a5f6b0f4923a623568c2b266ab4b3ccb22e253e510943dc1f249109c556931253ba2e0b3d4d55d4d31db6c72b00577b8d49af5f59517954a3096581344812e904df345a30d201c40b062fd2bc02712d3c88146d35b964c0282de685ca3cd43b810b9f582d2e311691481857d5c20434c5e9e11c51c09145d443cacd6e05a070ea4900268a4b870ea03a4a8043a50b9106301f3f5faafc349a68992d699cd17cf41c11ea20383cf6baafb36b48b953a62f168b7815cfa505ccaf0096eab4a06b5e8ef40a34689304f947092d1334c47cc8653408c04e75452cbcd10b72e01178a0288bb5afcc42e61281d285a656495db84166bc2e3d2865af404f462bc00b98cc6f110a1459eabd6a2460a2de8f10603921e9a84b0765a2bd762b212b2491d5e558d4d349823a90158954ac544c92d5cae540eac39f4d926a623afeafba5cc59de44972f42e77ba01f301a93 (by decide +kernel)) (s 95 (k 6 8 18 0x10a54c6080205ca48a382e58780484681a02218502494ce010a48a3ab4402862d76b2a12872e60d3fa9208c974e74dc2296709e6972cdc75c15ec2e0c52c8e6a5d9093cd412ce04db48c09391500615933802a297bf68cf643a50c1087965c3062b2c756a318560ccb34540cf2b5ebea8b464580974690822a27adac544be039da213534f2bb50368c5891170c04344957222c817842c482b0596cb03d44a03d6eac58644a05f31da4269c79f85b009aa050dd42b01a93 (by decide +kernel)) (s 83 (k 6 9 20 0x950a091725963cb809e5e7d4e6cb05b279617398b4b239bf7a95d70b231b8dbadd404e2cbd3c351aace0f4a48379ba5e8d14ae65d5005d255297376e28127adc526280b52b38b41a26d3c52d2e4623151065c98e2b1186350c515e956092169450f248e380d3c2c9996d618971b42aecf2878d869046433c8518228b164ce3365a104f0c051819774f86f31488843a9049ca71818e4280a12c192a812b3c839e234aea784c79ae0c86f724ab1c00bcb0292ab73859615a2b9e5cd2ba68a6921d5b9282e026cbc2f2bc54695274a6bc23d0d5448c238d20242111ce0b9d7a889e6909724840ac5d64206391222c0c585036a5559404b2b019789c0045ccb3a5f5de9455fc048a68d050b0cf2305978bb40561c5d76b44e271a780acfb9baad36ac8cb359c62652540eac9ddd70493ea144d588b157168ac42da634f137589b3eea7217a8caba40bada1ac7db8927a4eb61f0270c42cb174d912c10046d6a156ad08b1a2e7f5a93 (by decide +kernel)) (k 6 9 21 0x12e1f8289459ec5ca3dd59c54039b247a0119f740640bbdb56fa890cd73d427a0e12257690273b5f0720190d1efd59417a936984e36580c1a31bcdd1c294da6d6160ecb2e7636ebfa7490453140522b219695e40629a75a25270c8aba724c53b5b42bd02bf34d21b48a50e574de96f8b9ca594069652933ae96285452502447559a026213e52d060488e230a3cf17072e67d028c50089609bad06314f23726918244da2bac90319ed511430c5e16a9bdc0208799ab25175c50969006f33adac4fac464ce003bc4025e5d501d506733481ec9a48a3496438036a103180dda2979f4814e093051288751701408c19b2d55d4520f2a4a89e208a62c2ec69314829542423cad10a093adf2881814034121412485090d4b2f804dea6570a1650c56510775144c183ab369fd3aa8b5dc4b42e6a4deb1a6ab78496d2ad624032b7ca44e02d23de2619a949384180b59ba41858806027c43a5b86cc96560c13ddfef1904cb8b3585d28dba90e3470016c826e15c94e03321a2008f012700910ba62cac72654462e047ea152ef55ae5011550974ac440ced402b2655d6a4fb9de40aa93843498a8a499628c0ab151182a7c006e914947012928aca202319aa42525149c2e0564ced2a49c2245ca11ed200660b6b804a4c1e9444316d71735cf0a0f467bbc48eb5124a4c69cd3 (by decide +kernel))))))) (s 73 (s 120 (s 131 (k 6 8 21 0x1d6698888061fc303f12996698a59012a482bc4c4dbc2ba8970b80c40cc6614c175b64af159c38bda7e4251e76f3ef8329c7ebb7833ce6035545606c369f8ed52bd4574839a098912bebad36bca0608e5439c1048c0212894d647c18839b790f2bf6f16dec42dc28acfe94b14865251731e62b4480282a418a4828c1930c6014220e08c9bb05842a60c5a3daec77b74824527a1aa276a01880560192368808c0c9fa92b62565b7796188e5cea0a7d08c0195a4125744f974688a2f40d1268d20bf0abd462eadafe879bb3 (by decide +kernel)) (k 6 9 24 0xc1a246ca538ca6157c92b8bc00ecd86aad1630ae10613b87e55603eb20a34d3f5b526519b8e00192d440476236e9f0587817022406bc28110ef58f032da0580cd44b3e719a04400812d802e1a596d567d70c3c8015861c8127b4df27c02823ae5eadbda82a435288c4543e3b3d99ed8258c499044601302919390aa65c8084105950b23b88b13616389645097631a87cc66bb722eabe5629144261531940f99444ecfad769513e4e7b14b68d475b96e6775e6c1d294dcb0c580f46a354a155af593e521a1a6742a45d2818e2b69109324891814faae30126a76390c9da202312619103ca4f0a1f4195670289aad1a6ab4e9ab767258e5cf07e97080d9ae512048d86ad20290104b811681564a88c54101120353674b85a621cd47797189440e3d4a4f90cc69aadf6511d3f355b1b46845ea9524f25b080c541d990dd768391a6ecb04370ab83402eac97aa4fcf6a12145c8a0d9916ddc703a6ac07e35480da20c41e0112a408c14126f8ce86becdc05dd4f220b3528cd2ce416d08027e3eb2cb5414aef1286b44148d23a22633548e84779823af1bf30c8f761b95f5247e010d5016ef443bc515ad62007e014172098b9f00ab0697f87b81416437c70f89d138ca70e839954454f49d9caf5e15804433684c3497069f80bf2878028a99f34cbf30943ea188b85a00096138a5913609f7d0ceb69e009926844d161528ec426717d7c368d5e0f9e2f51330933647a0078cdb84f124a2d4b22ecb (by decide +kernel))) (s 114 (s 131 (k 6 9 28 0x1ea54d2250177236d2628e5c82a02d22525305827a92ce860805b81028e5dcc094e08943cd3334d45226c25a49e417110031cfa2de011712bd9287ac120b48040c4ae5428a4e7fd1712b9e54be92b820f3e1b17af9f6c64bd796111314f1f9d4e5acd404339b03754ae2bd4f7087d3e4385cb60500b4aeac01ac28fb2d0cb8c05ab68ec2d3712500a19f5905a6ad0282d8a29c9c9d5866d8e415ca695793824add99a74800d42800e9fe5b8e1800023d47364e100387a1e791837346b1053418244fc767d1700988296dfa2d66c15ae4acd29cea7e108234f93d1b047e1d3a1e317993400726034583cf2391d0120763c5ea10de29257457e62b5c4dafcd2011c5a642cac6037e9ebc97faf6e93b32a82256537ef2aa4ef1f9ee609f700a87a4158a0259f4961a0b9d1712a0623 (by decide +kernel)) (k 6 9 23 0x59ba51c53e8a47092fcb8d20ae131587b52c60ba2529e7404ea81022a03247079bc72a0335740d502260565ab14f4c8d253143252045454c6254d68cefe4e1c549755e99a2b20875ec70941556c704339bc4cb3cea8004d6ae89bf389a5ce60283c8744e254f04a09d5692ad26683a6f079e2d2e41129b2e911e0a4d6f00a6be00268529502b2d668100f86cb340cd0734ebcf18254732a002e457eb3cb7d63faf52e4ace22edde1d3517129902cd55dec040b963b7c2dcd25cb3c005f4087a44bc89985f0c933cc260404801722bf4d5753f37260b90971d46f33e9c0a9468b74a5e0d7d2b32e39091022709b61330393cd0615004f3c981068219722baa153a60f23051a2aacdf8d9eac054fadc9c3466a0445c3c925b956780d49f7380b410ec624e532781372a4c24407cc13aac724c21890094d8b7d6c200540790489b6287d67912220d3f7fad4a90f37276588c16489173c8c1c97cc406d265175a31048adfeb451660f562c2261d0d69178a53f2db35f8868c0302e08aaf523524dcf1310b8dc9a7261d5ae7800b16a65fab3aae769fd49d7b17355f1681a4ada956e8923ad23c2ce58459e7a96cce58e22e4802c06971c980d6a5a7162d727e449a5cfac4765bb3 (by decide +kernel))) (s 108 (k 6 9 23 0xd26c9bc2fb23a0d7884f1514252b82c36ed36bc79f23e4c88205fe1aa76d83a6038a618ca64bab6960c965e5f2df26a482fea756d6d0486c76116353b46b692361e9361724357530da00f97aa3801abc74309be7b5233887b32b579a751c8f564fc4651581ecec6aa1d29169b7ce235d9c52500d80aaf0085580932e7579da9cad4dbf51d77260d4ece4643c5f3c2f1a607c72f0d781108a349d4115869b015fd1b08becd57d4179e95ed2072b5e948cba2fb1a8cb8aef0c7aa3e7d9eaa2d245292f029a2713d7d8620e1cf821d1d864ecb14a0525e2b3f30440d590da48cd7c70cd3caec0e4108f78c01e0e26bd380a2a015414809368838e0f8f4e48180294a45b0e09b406d5ca769ad7a9ae4fa3f2879cb6ed394b918961b89d990ff304e3214c60546428f5a7079e3499c4eccb6d1cbbc32c3713cdfa4a3f352e46a93021c77135400393c16596d1e14db1e02dac48095c1128136292504a0dc0a619826d336623 (by decide +kernel)) (s 134 (l0 0 (by decide +kernel)) (s 132 (k 6 9 23 0x159c207085511e7c71b561cf61a345e450a487c14f23c2824c7814ec3481cb9cc5a05eecb2d52f58b776f914bc886479570127e3a58ae0404bbb07925b92331447d1010d354947cdd8691e6f90ae3264dc8e1469175070c85cd4c11a82b72596198e791d232aac8390cec8d008a445f8e3294451525bcdfa70ecf2d3e28c368b005c62f0b65a453c00178224d89c80bb3f123f4b891b4561d52dda51009cd2aac7258a89b2d475c90f9f2429048727e072ac1ab1b5fd62d91f529c2fc6d3b3d5ac440ac1aaa4aec6af397d844955404cf904c868d12a4051527ad7862281513466b4f8a544b2f1369f3cc32caaa69c644f1fd6d2084b1dc8835293238a2f9840944803d268a4527d900da45039fe60b8f00591f1a8803d42278e8693788e00bc95b2c35bebdc35499a390d5aed7a4923a1a7536280465ba2e3601d9e376c30d693384486510aad92403ebfdbf7c13a4cb228e40049c8f9619a395af2e6d629bdd2439868eb6a80f7f9b40ea89d8e392852688955247560b805a5c8b2c96cf8cc52b89c1ad20e09455f248ecc484372623 (by decide +kernel)) (k 6 8 18 0x395cf6a516274ad30648ba53ab0e3835face572085cd4d0cf9a8d3e1726fb251c3845e17b36fb11073cb903405db644a4f9cdcb9600252864454b891630645e3b53e052f7111a9290c825a6c52222617600846aa94c611464f6d166ca095c8bcf2501955e52bb861f8c2f420df3a0d227822b650d069134a1894a5aa746c91ed6043983ed9b5e056d92c9bca854f46491bb31cd17ee687160039311aa882ab10c8ea78c26ef3a81c2a90ecf06430a (by decide +kernel))))))) (s 77 (s 137 (k 6 8 18 0x25712acf291c500d4a6290e5b440ea555b90a26d5a3450487163c63fd8e11090854894110eebe8790209a5521c4164c121024ee31383dae98b2a086522eabcad1c39d13815d594c7ba101b7078c3699ee8982450457c918336c8ffd162aaeb82b57c33eb20d96ac034d9567ab466bd6d7457cfe8b8f962c167913346b6071fd150b995a91a010771508baaceb4624c9c2100a6046d77079b64c406af46ad0450a278963e810fc6a4df29df411f6384804c849a241a852859a891e169c3e3410e89827478f2431aba5510b1417c244674414d4b2c81caa12191c7ea95a386d092c699b23886b825d57022fe949bf0268971a60823a6270293d552413adf0e9bf068436a100ce4b (by decide +kernel)) (s 145 (k 6 8 24 0x27dda410465758148046103ef212509817c20e474653c226125dcd49c90c95629e20c1a049dad9e6823cf329fa22df8a4fc8d280cbc706ae9860f232d9384a5dcbcb019e8cc89fadd65231cca2291b061afcce1323995a37cfd392c8fb7c898f5c97c36491350ac17d0d293ea3a3936913556f0a3bf78601293da28dfaba2270e426674d1cf3c813d404c4448cae7958641b46cb0c4894657a3c024ec6bb5d69d10266242c8d1696b448c995988496469e4b426703288b52c36c73d9dc26efc122edfa0a32f958ae720725e03489305f248c3fc81133890250338acd6e9cef82796ed63833fa1f3 (by decide +kernel)) (s 161 (k 6 8 21 0xddbc563b94352e41c1014dae19270d8b2cc492a52ace583e08fc95288a0a70f20d580a4e704ca6a3771e0f854b00a9dec250d389105c4755f651962822234ab5b01505cb89cc4b2670301255254e3c48a232c1b09ae114d3447b913c130670e115417627291c04b964f222a55315644b82e9ce4995fe755b97cb26978f89f982f3f060a46afcd39e55a60a892a5c321194952056b520b0a48c7a2099e72bf264822213b0623cc93046739ea2d06a088845f34bc704c189cc5853776a9136160d0f9a0ca725cf6ba265493c408196287738a028d1bd938e944d185240b0a8fceab5270c8cbf93620fa10395f943872d7aca863f3a56512eabde3463d19e586a4eeb (by decide +kernel)) (k 6 9 24 0x118afa60ac88b2d63b8594648067051ce1384747163c7b38593030461a830f915e4523262b462132c18b078ef9ead02ba656862c15cf645e7490e2c770452d8bdc694708f62f18a4f9a97b421a6dda7d36879dc62bae26e12a469a904d222c252185a664b35045e04ba8e6958f2cb959ba6cb5746307ef35c4ba526540268d93b4a97e6a5ee816a00678009e3e1b445f21ed3292c186312a608e68f1f0fcb11852fe40cc1b4c49b647b250907854da44d5a302a70c0204b1a28dace8ead0197b1c2962b408a5876b2e4d5812d03930e1e58b266f9a282e05b4484cda75043923c186d625cd07019be44b40108cacc9a6830782461e4b2414d70f5e0c3cb21a548e68ed2234cf05223d8a6808c23983c679323a68bc60ed234c4050517f9348c0d37e44d8e651909392f684369b94c434bae19a7321b60a88384044b24f3079fca2a1bc241824fb7cfe4fcdc824556c9d189a7eac26ae1e0862573ba2759f2324a824ae171886964922978e6568ef9a31dd45169231c58910de1ba0d24450337c833c4a893c7012d49aaaae0ee29f9cae56f34484c1202466d0322f7163c2ae929347d321c960b4c9ec5121fb81202976279032e8647cecdf3498505ccb89fba978e400278feb8d09955a65c8c5c2ebc3752032e7b7410424b0e5572589ece47e52b3844a23d3048b1a2a8c8498258b6bb2214983069f662bc3d256ff7a3c89c12f60440827b4deb (by decide +kernel))))) (s 137 (k 6 9 22 0xafcd54af05d83a165e849336838ec00d94c845ca8118f47ad163d5522439f11c50c1f67b8e58029611705d78d43860d40a14f23a1602f1752ad121d10aaea7ac0662088acb44f9253501d29d4150106b5430c704219275ccdea0a6a2a1172583309b337aaeac60c22602080274a0868d723344b15e91ed390902a8a55f7cf571c714f3494c902a145fb35e2a5c004aebb58e0196598494925108a0a3703cda859ca688a720b92a7529ca806e23874f5d97e3629782c027af52167b85a11596120a2061d5a90e39052cb205a709aeaf2b0d92cb038bca3c4941522e326a28d47024f58538b10596115a53a4a81255ec3ca2baf3cd505208b8958260a2b8304a0a50b18f33679592916e488c875b0e06b2c3a1eefc7a018243383b5a0fca2fb4c7a2f4411855a54eccb1b81543183ce0806744565a342ca8ffa12e0a18007a71e31def0604460584a6028c089c088499d49613705cd4074c184a2c3705ea47f71959c4e51ff48384168924bf97415613aba987b99b58f3366a4c141a00c775c933b9ca942ed22b1f494ea0a01d9729c3f83912bcbca44d1385a407e464621d68df234d1c112543ad281525933 (by decide +kernel)) (s 65 (k 6 9 20 0x20dee59c7b0d08814261f056ee4cb0864ae28dae6b76f57298f0803876fa1d92e126127900cab184ce9395c522a098e00037ca1043f5b8041955fec6a00a4d4b51bc59c4e5d791510004dc4819da605395705db94032cdd6a4f478a871c004510ba0449c60d6268daf04418cd46e45c181b7463331dd1338cfd20ce1d20f302bdbe6d1309300f1405f2eb527e304e33294814461d5a4992cd0a73a30e0002d5c4ba937cbf08655630417203306f84cdf3b5b28012ea4e53b5b42610d94c95795623dca320287088012ea4cf3e4544ce8bc7b9c60af4015103abe1336521e0c3812ea4f8725aadb0fc19aa1269082624fca2633950a12e0fcb60534aba852b8ad9a13a7380538a1241959b364831a815cb2f32da6ac1a9312d574c3fc9f3405981238000d7a80de0d156d540cb7c93e6a47000ae4e34d8209048384f8c859e57aa02fb256f04a4b0f219e5aa68c60526f93216070eb18244cc8988d126d36bc8860863558c8681f788c7014c3df98c0a06092cdc1cad0d0d45267cd943be7056a90a8a5e89c906ae2da4162b672d5e59b909346549608e28e7243869015b34d7d027d54fcf69f504066a401b2bcd21df115046e30ab6160cab2dbb432bdd04a06971f589071e6a8c9988d92436c02d364508664e4e018836efb064a4a180c68106388a60f86c5318a431f8ecb (by decide +kernel)) (k 6 9 26 0xe49ab97d674b3477f14da82b9d441b7ca82508cad48563bf7034fe8ca1b3e292a96d3397b00b4949e230234a8ada0660a8f6300a150ab46e7408e2b2bbeea56d69180d54d11f110df9a97a922262515514168ca206475f4fc53dc987395f823c2295071045f6292a423cacd9b4d29a7cdc9494af1dc228a0f631447c0e204a70f288ea326558c53c387c8af1a09bc10323274d50c5183602a1480a20aaf0e1d70527b5c24be353dc9a306530401c95029628716340815f1c02af6655d306d14f607c86643ddb1c6e3f07711ef0a916f8c23df598823ae51a36d12051c1908f9bcab884661f6953560ce82be315a2d4b0cb6d6a1d257ba090860c8e13028f9d974b75f288a1a226db6baf020c236340720a19d0218572db1ca39d4c02bc120350e15208af721453c39cce1e571923c0584d278410534747cd19562f8fcee5a54fb07ce1f5a9336724cb254bc2a2812c0634e94be8e399414607b58e74bcebd8865cc112578d53a2a180e6159565da4c9c969b5b42a2bde1488c06327047019e1f84368648c12cea4baae5f1ca20390dc86142b7009586125a05bbf146b0923a0b7626d02983eb4a527154306fd505e62c04859f0cacd9a227956850790a556c37300688c726e4178d014304525fe4e9f86cdc9a73 (by decide +kernel)))))))) (s 141 (s 97 (s 95 (k 6 8 23 0x2566b880867509951646611d0669b211f484b85850238c76bb28351536600d117e81108a71b329e9571dd89b19b14be4cd18508c032675a59ad7a2a264c5cd4227dbc626ec0240c438e0b19a45c77408dae4f4bfd404157c21b1d8a08f10c0e74849e226b88c9a505547c2e1e2408636da07e035e49e1850222b25b40bbbb388478771502a11c2d453b009b9a0c99bcd265915914f6011b332e44c02561b3144886235cf142339a3b84808743a10c3319508d02f609ca889e4c387893db44257c362d6214fb233036ed1b16f8a17083adb04684e30da75c5437e550cd3a361061a138cbd2326868fdcb6c0d6f411c53e09e1582b568ac29c54a20700da842db023acb2c010d6133668ad4a05b7b0e8a999d270e2e39404705833 (by decide +kernel)) (s 83 (k 6 9 24 0x11654888c62728a4d330b991f447a9c20db84c5e305323881dd33249b8c12e1e199a554ece54e961090229f9bed03e119835c0192a8349a4bf465d4e50156009598e43ed4625ec434fdfc12f66b2a70b49329f3799d89b81376a0111d92319a479ea98a4842083e1594e6a24991f518ecdab3d46909193557e695574aa08bb32c25501a62e5506446193f30949a288e44cd8a80cc629141c6f54040a48a9266ccb9a649b3b204531611d6460c42f8b51a258742793f213c952128a8612e5a207e1536e0333af0116f1d57c71475c99a64c8ec33a86270eb231244d53875a64527054f060149d2a2854c2bc559086412f00061fb5e9ac42066099149084cc5693146db41bf32e90ac8fc1ac101c66acc263f088a04949d28d181292c04a25d991b9e974a343cc19c32526b34a0309188feb11b57d92296242921dc6ce5a965e0e25d019c3c785331dda2e3142df54b084f2225e71964fce1e4e168843441b875c19dcd8087b23493e80cc5a7618fc5a9056405a66389186d762d1937006a4ee6ff3e92955a4ec222280e2ab8f47daa7b33859f69990d231a118899b0d4248c1004605beda56043d293a8b024e2580c81144a85e2949894ea5e6b63b1850d146aea086c43dc693091c011a646b37201976114c585fa50794090e056cb1c12e80a5fab4bf18515c30655b6de2690c152388c13f578e0db5c6737888524717440d88dd69325790b892caa00ecd54a8e078a1d9550046aae4e3c6a4e2a0b (by decide +kernel)) (s 131 (k 6 9 22 0x21263129309842e32a9e4324c18949994bc49c80647e1d410b32c7167c728a08232e217249e10cc8c12d626024544276e914b7340c70e78ccadb87f5330c00e3d88aa7894c088133808345a3420c8c944f63825b25c2f9ec8e344655c2ef36be99802f7253b78208527c3070aa1888491561fe05fa853c02818e6388c2125ec8638ae1e1cab403c51b84bd804cd60d20f833296a8c9c1c6596e45216200b9da64b20eea1d5434410539d30426019925e2d42320d701a61e28c10406e588560a2008e81560ce1a19c05b66d2802ce2d2c25401053bbcad0d385bea0a5aaa51d5832c10b0b4b74bbdc95ecdd98852715058e7ce074621300e4474bc3913ca5b05a299a2fd605813c0e5590500524a55145e4d2c124e1c26505cf0a76e2eb (by decide +kernel)) (s 137 (k 6 8 20 0x2d2a21197bda201993086f0d7227c20219a02cfc1ed19609e0236bf235c0411099b091b1410e64b6954abb110d45832852a01c198e4c843a8d48f06095be4e75cac58032f20882d49c2e10823de20528821e2a369a8c4a4894c27d54aa55b141f6b08479460d56e10d1e834d444322a4e56bd3c40082e144790e9039de83fd920d695710502218f215321a93dc89211b90c9fe38f4aa2524164344190c80663d7868019fadd25bec284a2550f2420920da16cf3a10c844502332cccd18c2c06a84a5308692de22554197630765bd6cc (by decide +kernel)) (k 6 9 23 0x52b66e31534fe1e4311580d41e1ee24355026e0c82c55a2050621401720ac5b1a819e206b4a4c950bcea4e0a12bcac017afd28b8a415742f3992784382448b70f3c940a2f491e42d3894500ce28460e904e55e690b688f60cb1d4883282ec96a195da2a6435268a1382d1080ca95db885f5fc2a5100468a93400ce2a78fceb28b419ca6cb0675c16201b5cb8cac1a31248afc87b6cbc2e09d4e984344c5276b6b42cb0226456291228c9938385d6b10cbbd69b48e581004a03311e2d48501087b5eb0473810ae182e35033f5b2fc012ded98a7904a2f204de7985c15ef70a8030aba10ee06c7e169d6b33839647700d667e282151099a936541a053c4221c112d61c1c1900bc9a819c508c69b289c8e64dcb1894d44058f96abc0cb989bbc3465ad0882e195da2a6435274a8cae0044f1e0eb3eae074f06a2e97e1f5405ae32bb6c00ec9c47195a8818e8401183375325f3595c9aa20124748580238ae78fcd4bba (by decide +kernel)))))) (s 81 (s 120 (s 103 (k 6 7 21 0x43748a867c0c5f475a046380b3108013ae38d073613892caa262812053ae3ad05945c480240073116e183101607267b501ede1c64c21373e3c0b49c0134cc1c09c19d44d3 (by decide +kernel)) (s 118 (k 6 7 17 0x3931444172b992d2aacc0081d9064b8255fa882825b98036b5ae9b5f8abb88c851c96f02d4093add2dc8c54b5e954aa0426a72f825ff1c9a67eac8f423d54f5c968b2cd2a0c1c3d144d2dfaa25d155689a6ecf128404500961a52c0189b7ffd6035c845ac94717c0e8a99adba4ede2012e86302c10473389635143d7c404f0621662485259b3 (by decide +kernel)) (k 6 9 22 0x6289378e47a1eda141e58804f5f44594692042aad590049d5878b6788c06d0708039453b4c092af5251c2c899a2b5a53e5c4b1cfce30a24a367d970a49b58505a9a691b1c01311b6d3ee8143d4d0d529069013c2f19635038842412df2e3449635802da4431015940b9a36808726eac4616a8716ddc14460e6260f5eb61554ba34b0a2874c7d530a07cf52344cda91552463f7823126145bee2cd9f658214904fb27423e626876cdd9ea5b301b2954189c26a5841ba87403b6641d265568e2dc995355038d3049a6941e9368c67c55d1b900b0491e8da4cfeea3408de111e97c23d2bc0d9ab0c0b3c580435c2309755696f20271888af825b9392d1a022423c4b5893065aad36d70449734d5741130a6faa63ec94706ccd14959c46c31a65c30e32dc42ed5690b89c8e1801604f9681c8882b695792a20218f1768c1128ff045b9340ac90ab81109c844d123adbe38ab6df69044e48082cc2fa0d3b36b79435609321eaf5590f8049a7644f52b20128a8e1c51345acd847b0e1205438e2e6ad1b7e191332ac1ade3d77576604da225021cad7ae2cc62a1c5bd69f5f902211b311b2bde235d854e4225c9238a80930201833 (by decide +kernel)))) (s 108 (k 6 9 21 0x15b6438f20d11cc21012d78d57eaad6252a6b72e36b3c925a423e4181a5043a1c005016ac282b04983c016f0b678ad06947d28093358a152290a09ade8f2531ad00496098ba02f0643468a0039304a476f1250c1d9bce146b4649d46084c0a28625c95083834a18189da8b540d74049c9643366cbac9a40a09f4530e0e1578fc552d56b840cf15c53534e48388bd43da03d65c1a66b79e0d7ab389cbbdaa08b890a067cf142288a3522fa04272c974698d084ba887c5ab588e7e1aeda3f03af21178911d71068038c99c890903d005123767abace00242301ebdef92dc1b374c5304e070968b4212e244930ce846a3002093b10b87340a67f2513545c48483c4891076633454d2513b10f3db2c31f91450c79c2d6b501459e5b4628b3a0e645ae5a8c1c0f03954e91240f580c1762128aa918935ad16d5090cde1a811a27a02d19d96c5624a24aaa08c4e527df8f34bacdb341e2508514d591b2e948468b331c938c16a151f654b548b7eb765d1b0818e86cb447514f7ea5a86824a580dd4f964512534bcd7c3a20ec22e96692914dca25a81f91ae20500be8d9873659aa2025d35038ec3a9db27dd60d8229d791179a30822d288d9838689449d7100a8be00372623 (by decide +kernel)) (s 118 (k 6 7 15 0x1d685108061ec24839f7bad0259f49f4d553d6ca1cc1725bd47124664ecf6be6a1291164e526289c20f4f1747545a85cc85001c8a9b054ae658a1eb923071259b311a2ddd804d002c39d9439d25eb382587b0ebec0032c13e5540491893 (by decide +kernel)) (s 138 (k 6 9 27 0x3e66f00a04ad844846a30de493e5c804f3fc61733645e61a690f925336b921eb4543d30c2026aa459415760e049ad6091070ab501ae846035242c35923660a8492bccecd95e8ab077920200f2726aac0c69038e402c466a1cd182b11595cd1c484058b42e8e1e8ac024a5af5e8c4a1e52c9e57040e6cbe2fe15712878925e87aee972b78892126cb10e8c5716f104ba2bbaa1a269e2c06221016802634c06f102b57119d469226800f4211538cd16938d134e78db6380a5142b30b9e316047cd76e3eba010f1e88910010c4ff344b6355d3f9c4028a2015ea7a0027dfdf897996f8a08026a1661cf101c4420213e6e428104723bcee8cf888126b894206e5e60ffcb648c02dfb404c5bb3edbc1d6492279c5d0d222da2703c4a61660d9dedf212f2385174e5000904f00934c59e073c9c9a847c56ac9225eae5ca035a3acb862dc9eac5110388cc1ef913672f09929aaef7cbed47cf3884d8398108b54f11c8247caa41ba4a7295109712f887f97908fc6553892a1fe6aa8fe50cc64f70269207084e15b847bd2314550d48f33a5c4a36a1c9b38c650c0a792006abe470345a226d0aff7f26d17335a2ca18d4918c49933 (by decide +kernel)) (k 6 9 25 0x15912f2f24900b1a1c56171298224dcfabccc44a3b038145211cad1ab6d67dda4214e817403116e7515c5cd1d9c94f16bd5b53749b5fcf271600c2dff56046115734c54f39236759d0e5d43af1bc12acc968766f3c097565c044889d8f2093ecc91b278ab7d84992b171b509149e189a6850c5c97be43918a79a25558a278046c7268423127365afda40044a108b5e0b9a28314f00b533c5a505a1242093ead29c0418a8971a37008544785a2020c5c3fe80a04862c46ab20114de735680a28a45480c4838da44224670d8689202b34b31813156a9a0127907da4a781211186c0fcdc68a00f9985e81572e1c27cf427a51496908045046ea245bd5985c4034688b08d99cd0e6638ac6687118a515534f52251ca28a1a6044cdae27c048554024d069a4702315700228610011b31570242772775933448805b3b24a6cc78a56aec26216870e45024c136c802c098071adc9141c94091b71ecaa64a13941d9b5164963874d4e18979280200e4eeb92119a68a80f1a911530b9a16cbccecd2859dd7194e01282a303004cf924f4016b354e5519f40938571e4a1c824c2158113c2ecb (by decide +kernel)))))) (s 145 (l0 0 (by decide +kernel)) (s 85 (s 108 (s 119 (k 6 7 17 0xa9e0e470a1820426046689ba9228946b8002a8a60844ac053bfacea5694e6a06df221ec2a193e803e08181d55273a5221162a820082952a0b8350cb0200629098129aacbeb166f5c248bb0a1ab7f05054d44c4278136d7e7e10df69000c110a287084c8a8694eceb255ac71c10b94f54f22e333505a0f002b27cc0816ba5a3bd4570404cd0b (by decide +kernel)) (k 6 9 26 0x2f34b5a8ab09c3075217e9122a00e7e04540b864273a45753a811d38293fadd64b82c720216278a8c803a60c91821e948a6e18e0b5bf3e5260821bd53503fc85009ab8297545210ebfb16ac91508c9028695052018e2e2a091ce4f06e2115213a0237e7437c7052704c3142b6d01fdf44f909aa694806551c811427758a5afa900d37ad14aab3595a32684c39c99a1253e081c2a3d18e184a334249229481c22df6a94711bf94260154d3d1368608fd81c82d0704510548208896221602ac53f60896260aafebbaf1cd346f91414d601592870c0eb86254944271c21aaa13964816b261a63827ad180a4528e0c2c8b69aa169c42623649547069147bc494ff0a1030a542c99033e60bd715d4120f06ae414ba22a10374b872864530e02bc18904e33f5d4887c9c61d101e00ee8468becba266947279960010f40db5c30a3e7059f07278dc2405a6e20523d647d4e1115208eba0baf205b6423263ed9a394d0d7941192578ea6e18228a61c0d529ca018f28a22e084d06cdb6d0109e514818705aff9c9345bc3c411100261939294cae858f4e49270cc568fe7f05161ba962d9d569806a8426448cc538615348fbcce2518803321880ea84c468802a50e2830526c9202929c459aa100c56cb31c16b7e68805245706054fb4c4082f73141105741bd259110df09472675bb3 (by decide +kernel))) (s 96 (k 6 9 23 0x436808da2ad134b4e0d28422fc427f3a46a2a4261c85384c31f8a522d4867be13859d147b5711e004d7912ef661c5c8b3066849387cd48569561eb469322826c23f14a444e00deb2a73b709a8a9488cd04a4cbcda1e8a8cb88d6bc1a4a866bd63d806e946710d947b9210e9e5a410b94229645a164332d522122a792d4270f5a728491385a356148d2fccd823326cb042e08a55a1ed44a58cdd67558bff90fa9a1a1521f44a0d9e6518242398a3886a136085b088440ad784dd9d0e15aa253c48d4653a4b148a7b50e8a765919a25bb332cb30922fb561dbf8364af93b725c54a18d1284b26ecd6b41cdf6d52e9e1d8345a3510dcf179787810d72ded16f90e650c9b015a810d1ab76153963988c56f14295006b5bd70591f5a8461fb4749489caa8b197bbc2d03bcb0146af2b4d43a96b69eb1e0d3c1ac40cb5238c142100383a7a421a6108d1bfd25c8004e5042f5a1c127afc66ce12b4e505e0e8af2958220cdfa32f330c0040584f9a9eb1270b4a800eb86a9fc050ab009a523d6caa42ad4c2a0001b6148436b7844b6473dbb0d8e7f1eb3ae87f92a5fea6352d38f129424c95e826f14712853ffa7a520b04bd61966af424e9f6356309f14e32eb424a3049d150cb957e08bb4c2a0fe27c2cf6291284f9a5a82c39bb3c182b704f83c984a03f3915872059a11fcd1a5042c39102a1f4cd11c7005e002811824d698a28b026e2d679266eceeb (by decide +kernel)) (s 118 (k 6 6 14 0x3526557c12eb40085b0c9a12bad003803b5907270d6d322a7d693746d3d69485d46cc76fd313724136b8ce8cb9811bc37480e4ba274c926941c61153c30814d87a1d9a0 (by decide +kernel)) (k 6 9 25 0x91b240340916bf2758a6400b540eb40949093e939850d9d532f016eecaa2239029e494db6867a9b915d86229763568e86465322d407252ce8a7709bac06bb3ab08a9c90bcd08da710b684136b4619523ad1b445a4dd044509b6c6f12d50426a6822c16087cca80929a0e062554c3261f00432a0d2a2314b31c7316c016d39190696900dbd310a39d455a38ae56dce5115c541068f01cb1ba048c834628630a80b49246cc66d51d373553c7bca72533c9d705242cf9d647854a1c203e073c5509341b346af292123937cc9f5fa2b43e7c6b4ecc873b6996c4a1569cea684e820785002eb266ca65de94ab9c7c49b38f25d33c1e5a9345a657eea59b08b8dbf4f43269faa6bc112515490dbd0315424b47961a0e76c07208d851261ad7121c412bd2738755c9c6706a5273cd5f13854a0039dafc12214d08955f43a61a33e7f973cd69139345211a83fa703188dd24072224909705a848b570040e1e38c9304097800a591643755a549d152545b991886dd6a4ae6ad49110499ed122a0232756d1b732922bce4d39c338c8d0b7b1b495cab4ce0d1d1a85ba50930da538f99e669e6d12173690195d00393fad100c480eb9cda2a117571f24d4b5cad0ab389480a90342e44661d37c121d3727cae2012f054c064169eb75038929f8492f6091068a6624bfe095446cf15ad0b09a294a1a50446a329a08d06345c1290b4613443d105a18e02d0cdb0650006ece0b0a6204844c652001bba092052e68500682a7d6e108986ce8786175a93 (by decide +kernel))))) (k 6 9 25 0x22dc3f79c4f40e193f23507c55501338145acd6c8d21189313c962fd479aa22cf887d30c6d1942cd5e6da2a7184c59e4409700e7c9166d315124b1ad4409cf56d0d688afc13361199a93e90a98f4081a2ab5106da6a1f0a9c2948bd060402ad6e9aa92c6b85b7422ed4e5c4710b66b40944a4b85a540b0c5a26c704e14eb9a45f0869c55663d02253a56c7a7e79881aba9e8e5881a512d705a9354ed409219f5646a1535c71a85c966b556ff288661c5bcea88c5b67aa2bf05b5aba9a389b0169e92b036ba84443c669d68de87482cd699892a647d60e38063c4f843ed499a37a1d281822f12f4a0e761259a9890f464a012f1852cb4da355e3450b4cd440e3b5ea2d7f1e9a0c20aa35550d1f94a34225510ba045b16a4c86a95020a91b5094153123039f523cce938467b187550a95643a92f96d01a58c16c3908fe7d197a306f9c020369950c0ead4a4106341e39cf1391d3a9938bd42179a856a0b1da21f6c01064ce88b7498e4b94913597c42e558e877289a524e4442a30cb9263ad621392dd68f69aaa73910c6c374e6d92e64d1603971098db6e30d1c0eee0b5a17437d884c375fa4a6a16e4c1278e063918332513a163c48cd3cf6c0512361a345023267620aeb (by decide +kernel)))))) (s 137 (s 85 (s 120 (k 6 9 26 0x9592362d08de1fe6f9c3c330d845da5a9e26f30cdd819340a5c88465a0a89b9b341ae438f4e47001b9e38112d10dc23d3f12acf72071aba00e128406a226f1b9c0ab9a68d5aaa0719bdad52c36f0d9d07cd0226f248c141568e69e1062b450285acd20a1e331a2d7c0b18ef4f9a1e8d531ad224e9e13b5b6c2144d750886096c37dae0317ca2666b34ca9c0d1024d04b60709a5a22de896d0a3de84acb36153910b21ab52c720295e2c4a7201914648f8085a82a1892c86eb4585412b0f82b42c81e49d5886676911d9303cc68d98a8291190100cc5973444a17094d1e447ce0039a68e326c60442a01cb983ae823fce69258562b5c81554546aae49efc13f87823d18f454a1c2530a541c2dc9a202c662f089070f0632ca1310caf98c2a2a28e013428c8a178846380f301833ccf539251707bd8bcb95beb095546e7948435294a6dbc0c86b5ab0334e8c725f2d42aa09a1dce908c879d304f6359d574d55e3d1d2d0c7e39ce54d070d814e495847ab2f954edce045cc51204a42d1fe6a8b8d565a178754a6c42fd6cd19248e9409153800382f06ad0f7c241024289b5a90c322a0ee12deaa8eb849744e93a32ecc4a3144b94a72c205005a82dea92c1cf30540289e87465c2fd7d0e9787c0a6aecbc5c70b553d9e558030708380119695b5a354a5e14c2ecc0c80d205597814a2e195b598d4124ea17329cb1e6c932c68d9e2d0a93f44d20a29a783 (by decide +kernel)) (s 132 (k 6 9 21 0x62e4160122ed393d3929863ca2a7c80c8826c5e6470e423c92035a7cad10426e4dcf14663229038f3a45028ac93957d816f168b15b8c2f521c43f0225ad080b5690864848b43914e588e18a70421b0cb6968c6893e00d16e5665c8d443cc83332b4e30c209cbd6a22b009b50b1024d99aa4c91421295264426f9ea424a9a1160cc5b6dc22945d764e9455664caf729472771d0a1100e074840c72357e5b290c4811d093e8b8031a0c830c88b0e16449b41c13d1317eaf25a21319e8f74e0979a13c8e6344005765b2b317884754c2a8bcc8198cba0123406104aabcae8a809078b0365a63331419970e9284b43998fc62b6368d7b238046cfab991795590095a1c6635e948a7a322a138095be3bad36870d9d400860c0d96f04601752c881d2a4ea69544b8c0ee754798b21cdf0e2c46a6d3ad0b94d1f1431c0b9a07480c2bd1ca966bf0f3363d628d3d3424dd0009f091d0920313cda9c6a428054a3439321a2f10b0111c3298b50019c27501b865c64aa683fda621068d57fa01915e2a770eb0ae4b (by decide +kernel)) (s 114 (k 6 9 21 0xdcb530e144b87b1842a21239d54c0a645748059b3408934ca1acc1d882c554413d4d2549f411d0060fa62c05b35eca3c488f65a6495b634220ce8f984000b5f2959d082ad40f304871e6a03e0f7020614d24d84e0b8768e94309523bb6a8bba5080ab4a7e5d6448a8243a9a28618a82428e28b0489457aa23d037f814ecc0a20ad4756c113825802f3c590ca9d27838202146072ba02c13750b75458f309b61c9061e58451401c288404510c1824d9982d7140729894c006e4eb891a8860b609b114d4700033351638e5a2e68886b02650a47096a70a8390a25d553079f5b0a4a17f00800b31202890abc809462315a53639bcd01b295533cfc1a2c960f07b1100e8b3e057ca64157c3aa26662870a9d3002cd1af2e5b4cb1893a4a1057139752c3560a4068cbbe5a86a98c3d857938d4a2cabc1bcd0520444a12e4689e449acabad422731684faa84f7aa1acae3558c1fab5110828c0a0bb2e125404e0cb0e446a541405aa18190aa2b0211e2d81f522a0c4f915c588d96613d8228f81544184519101f0a9f001881749e0808a8a69857a3 (by decide +kernel)) (s 108 (k 6 9 23 0xb50803b2143a1e617e015a8722492e9ca99b4143a3e604a760488983ce9199cdae6605ae16c51af3a0dae4434ad62173241c34ab15191d58e18900271866113779d151b8a2018a08449a43f516217935f540281031c0896b2513c733d12f0e5814cc98c00569b6809366729a61085a14cc10e424252a33368ab6b16b31a6d32ea5bd2914c8236a09f0ad3539585185416f94266584aae1d028a95427dcdaa1ddf5e4941427cd33a85c9b508b2a85a41862912432c1d04f84d10c8d5f50c12471eb41b79e2a045f5ad2829a8443059d3006f94ab01427b2cd33a94c32f8079a471088153d799ea8eec0c90c125851a1392e522c7c9974c3adab0e95e092c0bf448856008a8f580db89371893448259d6d18dd3b4bc3a3a09002d11767d86150b855a1c0e494e36075636a26b5ecc861131827d658ea518910986d056f11434ab01505d97cb644502980b7269044500c08c49e3 (by decide +kernel)) (k 6 9 23 0x16a52db550e82f11406828ddc57a55a6f007424eb401535e66449b331be8b7aa0ad5a6f059d1524b11ae70bc895cda962719914bc00240a20d1a4d5a124d385b024996284f850086b57fd3a603c66a24d54cc3e1695007a11812d32de401550f0fda721a49bc5e046040db28eb5c170873441057834418d95c840d005c8812823a1edd8c5ea391920f30e005578d0a717d2c0933a92533a484d8e09655c295451c017c7ac93d41a5ae24a6af078b6a83baf97494deef95ae8151d373478e4aa8f6a0acf8b4236b3265428f1ede32ca8c4803a50a8570645e3316f09a44e6090567412516458709658c1a83820a849a32c9570e6d4d029d040d6d0966304bd78d5a621330f8cb845af054f8b05c653048771d3d1656ac19725b2a4da25b63a5176308ab955a6639de8136c727af037a55ae32ec09301b744a0d0b6ad3d0e5b4847ce26af07cb140e2330f6a025035a346b880847a346f511280e2d6742cb501c883815c160a37de6c23d38c3d80551bdd8e942ac2c0b699768a9408d958155010440af7254125f0092874d0990ecbf2 (by decide +kernel)))))) (s 77 (s 120 (s 106 (k 6 8 23 0x35264fbc2fc01c24d51d387b5694e505da973b8347e18025aeaa650550c0446a51b4f4f66adce6a0021a770abe81943cb8824bc0d6f450d990e3a90352c5be2a770b905864b905f9fa2a1f26692682d69856c95605e9583aacb6f13f88423d84c1a0ef5454c95ae5601219e53242b121ed2af104a1e8271a7e74aa1f821521481f8336abafd825197cb8cfc723a1a82ce6893a5a24a1624b54d82a3f287f31e6c94e073f8dc6087952304ea009f4df36faa8f992c083f95cd455333b4f518829f9630356434c87138442b7bab88c627e51745fa691079f4d5e25c92af822c151d41765dce255003e6f1a41e3340540eb5599970e9835c886a155f3491882484485e53 (by decide +kernel)) (s 91 (k 6 8 19 0xad16e2169eb8ec5008af224942258e2a96af9c3555843181cbe23139991ed7c103cdab8164cb1662a24e18ffa196ab1ea383d2d68cba705a67e84a45e58051183432e2503fa0655bcb04104ce375a7058562b4d4412487e0c6e4447b569bb8d2460ccd7e9c093292d57b18b5175c122cc39a59256bd0faaa19381bc31a60e66e334877271d3030b0636552e35a82e8127418c169c5548d56bb926b14302d70d556f6212a0e21a02464cb6d56458910b (by decide +kernel)) (k 6 9 22 0x996351f30eb5b4540205252c7a8daa064b41c3ac3993067075fe350828a26542da24fd390b0caf7193a2aa63c4053070e1f0a722c02372a8a843842b0cd539c28880ccc6490a18e1d5364a28b0cbf0508c9aca371cb2ce1c93a7443819c6d0a7c186197a22e2b748096b80b3eb07085719067335c4d3d152a842d41699e4830ca0f265060dc10d54cd2faceb29bac10e7e9b51d2d3aed196e96a066ea54ea886630cc1f8bdb06b4b26b9f75d68cbc3a51cd4ad27e500ae7274341932f35b0d512556f404fe695ea6ef4d4ca4d41c39d4b5795abe41dc8cbaa82d5347d53569116eb5ca2f8932da9f87b5e859c5c769defc865f0cb22aaaa64362d93a5c464d7308e26976e136b617bbd98adae0816386a151b281c1160c1255729ae0ab1e2c02aa6c087791a064d0ad20fe17924d084105ad6d970d45a0612e0e84932980a88c8653e085c8e93b4e28819c0570b8301a02f459484198acb381504056d44cc354f076bd93bd280ef4cb0aaa2198c948ee97a13d55b49cd2f2b0f8425d4ab2cfa7194442404c53a445942569222155a0d8b6666ba474401cca0aa0e085eae95f6aac3e58f402b1b495211b6efc11c17021600a20c60cf56d7f8c93b710f13b04142033133228212062c87e3 (by decide +kernel)))) (s 108 (k 6 8 18 0x7c931cb0085a2ac7058baed294578eb045e15c016d5bb90c89022d22b141cb453a702a416b127566366665892620ca5d607a714209d5f9134cf6a7ae85df446609c49d5b47431f8c36a299372c1195af1666525390f307d657e1e2eb3aa4851d2018e468d02194648c823deeb621117abd5c0d7ab28397e4b5f884a1601a786bd2bd6805113c10f28476049099ef9e13864b1e59474d8629fafa0d288eb88281b499f46a3261485fd568e87b7e84391cd10d0a21bf5b940248f6817466625cb012898142cfc18e53e4741ab025797a4e792d6e5e20b1da6087456b71a12f0656b033a117eae029134ebe884d096bf895aa14cc22210eebe11786a822188e4b (by decide +kernel)) (s 114 (k 6 8 21 0x26ad2884229470b10b43597c2a7d22997c228e9b5400245a042268a90fa61323974c5d92be9935eaa38e0e54055d6041d56ab5e6d5692b0aabf05782c1d32bf09a2a30e1da820aa62822e2bcb35af46575e5a54c13a8123920c07421d41b4283d944d7ebea41c941d32981187234c900bccb0086391424b9a7e1ec589311a3220222b667c9f2722a3af891181131e691ee182d15b880ac545ba1e74c02823482f6a31604a5194c72746a704c50943420485421ea89d030d2b0e00b05d7a3 (by decide +kernel)) (k 6 9 28 0x292b59912316eb45643a91a543a8af28258b16146672352826ed717dad516f120821f8e86d52b25999c2a02348c1925903aa1d04925ccd02809577f009a8320445b5684116e9e44400bab0accf7c24cdee36efd2db88c22d48520d8b1dab42ab0d9c838d11052a998834916ad0c9f5b1e2414d11523834bbf54a864ebda8683dc86045ac73a7f04205f9921eb0c6a9d60d2efa6111011c8e5639b59422fa10a91e6d4cc1bf963957b3242515355d7e5ea7f97b848a1ef2bc14c515c65b3c0798ac062fd52a236a39d49439b1a8adf29de6ae37010e07bbd08721d4cb5498c06f12d1122213318a42335884e98402b92c7224c2b094ab598e10e6b457a20c26c5e6207e3c78070aa28c0df34a9baf268de94a946353d5d75fdfefd4e65e6ca2d07bb510c47a94cab742591031210708859cd7d22db4d222a6bd903c1b64aa19102148ca753408868c8703d833b3606c45670a84f16c8f41a214b329a284ca5d64079e37198a689629886fea2a4d40c85ef7ab142ca6549a92e2dab0af464cd860 (by decide +kernel))))) (s 81 (s 120 (s 157 (k 6 8 24 0x3d4c6d6b3aa801fccb2e91286831d56cfa2a6736199c1164c45e5a445801972d2c4ce112c68b2d4e56801a2d014d01be6be0f4b44cce183516fd9927a39cf5655001a0d780c49b557bac7f380b7e215e17c7c72685ce969c92ebcc1816c3d2e48806cb5a45e26c2d2c926d02198f438d24d648088498700f53a3857eb0e461d8316e278a9b151375f0a3860360f304c01270c48f2d92b82444892212baffcef70b7a266c0ac120cc77b55a41451a383d60e4b (by decide +kernel)) (s 69 (k 6 8 24 0x1196e69071c4895d145e501090d86a2329874d070015e54d169b7835e059522800122166206c30b6f850443d9c984d064c0c15e5e58b5dc06bcd4007128c7085013524afd23a0343e036baa9c98f32a643b5e22f18ac2ac031f4edf0f3286346babc0b5c21ab0aff224c0015eca11e110154c4965288798334db25daf563d1b0f205e9092f189b3647aaa92f298324a548c19471c34f00722c7a31b1013 (by decide +kernel)) (k 6 9 26 0x187b652c6a3108000c121deb1308a40c24000d885c261ab5e1ad1278254d965a5c08988600377fbd4685a201c3cea58863a10348eb58002c52c003178232c5800090d5af403134b7a564968dae22a1240c5a01a049be5590c5bea847c2d079c2d61124806ad635ea42be9b25f89a2cb06d5eac041dc0238223130dc1eba4b524ebf7d59b7f202c9a4e103110e5215b643844e2651598361ae559d44457b85909249886b32c172c2e05c316484ac0a25d2ca0920e045e93618c07d6ddeffb6a47f8965b30ee192e1b0c7992e0930ed87bf4032a66b58186a3862d87b84a961b8238ae70d9a1060c309b5865385a5618400c0189315818434c2c814d9c3508c62d047311950c5a1b3a5e0fa819258f31670368310cb287cc20300829a0b40472613286ad38444256b97e131da861e8890684ea2281900feb6e7d9d21dd6facb401ef7ba5643908c100586cb526185e7d0d309c94055b31ee5cc46d105bb024c3d8c5b7d2b2570c839953a4b2851195c31a059a20040d1eb92cd4c0b049e9c77073b204940134572e2287ad1e1c8839205d16bb885cbdc85a6df04f9e9000c1824eab (by decide +kernel)))) (s 132 (s 69 (k 6 8 19 0xd4a657901029890698ebfbe4b4e423c12c595be72854019240093c9eb292315ca3e39142cd6a86391c1951723282324b545150c735f64093791e8419a345e011ea6f91a84495e8ad16c862c96283844c463ca0d79350824e168d450c5698af54ab98c022508851caab2490af387231497e2068372b49c59707ac20638426b88e11844c5205bccdb1cc1ae0842a6aa0380f345ac462b5cbc0121ab0acf6e2559747af286b3522bd5e1a40404f29a3 (by decide +kernel)) (s 61 (k 6 8 22 0x854310d0947be50568623202aa1e4731151f144183093940c2550b43988b12b172c6a590f332ae07059fa6a974d13427a5804f8b721f2578f8a4de8c025a4b2cb18846270d9c62d246aab58885100385c60900ca40e07bd538f21b7322ec9f469edc465700090704666f823418ae10d947b89d6bc9c99e50e49b18e4c2497026ca00f9a82a79b6bb80b2230c69471894030c9c8e1ea4b8502391e996d11167a500c919948d53f1228c3ff01ca27a7220f550383e3d514918c0093 (by decide +kernel)) (k 6 9 21 0x31e25a40fa1206125698a2ab2c46119142202625d5b4da1bfdfc08a26250087cc8ce2d4b2e1032804f8f0e4526d46211a964bbc28c47c064ac32057ef0b400210885d2b522b61c2ac52100136e799a243832292bc3008e41263cebfac545a0d879aa11d0baae9c8da29bd19010f3db8c26cc4b4e35199306c41d291080203169a8e1470f32e3282342bafd75a58f34cdd622405a360f72bc1c8a32eb3e4b470c4424862b2ead30a061481a6cb24261351c0d6e50a23cdb6521578601c090505203c552ea064a01076b37894070807bd5087c5b734db5fa4270d9745dc926cb2517524d940350c7029a944e61cc5354fe124d8e41efa2a9c590ca9ea686d13e6195d05f0caceb7f02073a1c2a59000bf46d4ba6dac5bd302d5399f065b886171944ee381120212b1c9c2dd104ae20add691e5c5084b22de1409127ac28ae3695168031ca518e72540ae257081734774dabcda2f82f115f8e6a508a2664c50c3ce10ed92116a34b08c5c0c03079c97abaa8c964922b4a365963941cd091992cc63a4844a0600d388b97c5f648b941ce5241690b4224d7064033174c498b3 (by decide +kernel)))) (s 114 (k 6 9 23 0x8d164dec484c26c85108f883ca02726d528d1b43cf150c5a087847196dea0a9541c5680a6962366900b7e26130bc9796ae10bba5145dad9c81085d11244d634bcd2652075c52c9c32d71a522882834239c8e6b23ac2511f1e9c4530b726235ba0a252d2145b89e29ce2283dc6b8aac910ad5384df1449bb6381501bd0cb482bac853a99401756c603de0430c9e9a423fadb9cae051a7c0ea2ee6443f81cd53600074a881cc2510ceaf05d272d7a83186716431668354456140d12aa18756759531da84754b58e75232ba12c8062e57d3d0a44d68d594b7421188f469b798b9f44ae62b109c5f57758b14b2d71a5935234ee3996cba2185659625f6b6dc444fad0f594518038034fd59001b8c3a877db014a713d32188c0bacb0fcc6c50f711c2640f7a1d4401935eadb35914a001b300120eb334342c1efa4850990d55614e93a4bc920022061f1d204d427304ad00ba11268af2d1893 (by decide +kernel)) (k 6 9 25 0x52e93d080d2354e2c28b4034080e494a7281dd880492df61cbeb33e188091912aaa0c575e165366f4e093a877aa093d30a14dfe0d6002bfc8d68d5325c4b14d90cf2685347d731e9dae118b365ac585a01b5d559462c9ba30acc2f21c2362b2bf45679d202675c295605b85139d4ac3024c5747d4521b1e1583cc0af6812d11333747a010b78670ab288086ba08911a3bad086ae258617837e53091ca0138f10bcd1800acc68be12ca1e429941edd8d5e2a5b87e8dc8400902ddabc19a8965108142735ab916e7c96492a848bcca011c984143ccd5092581e9bd2202af7a5184d52434d39dd3469f2a895947ac38911497aa30f8047adefd594f1430bece51c9d4f4ae230880866a2469e5049235ac76c979e8650881758b5980211cd7eb44fa5b1b8049ce044aa6326a822d6b65b2057c63dc46841ac7371a8073298b40ab2f0081c7a712c6a920af068c876594d01be371a3c721cf0724ae1983f56a37141893d809086e35f284043ae0e490038b921a2a8b72bc9c620d1ab0523cc3d2410d6b45a455fae328b20f068c46bed8f48182d96586084e52a5d70e3ec90874635a2cd52aa40f62ae03a4c97a9a4d926879a12f1ab0590535a86990cb32cb2d248461631649e9445ab040c7420615a2629679b20397833e07212b0e612cb25d5f1eb8715449b40725493194121a2f0e916ad285e009271fe5ebbe253c544f73c2e62995e3be4ba53be8643a4e5289cba8925e311ab11833 (by decide +kernel))))) (s 89 (s 61 (s 98 (k 6 8 22 0xd523f8894d0792276069c08d6a192ca4391106ad641032590496b4511e66060cee8d6a1387284c0d575844e0af610a9080874d06562fd22d8c1cc2dab8bcc21d3042ad0d1b3afd6562d7c78a168c008e52e6e965ca5a6920d78043c9b07b230b885b855422e00e89bae08a091b00080ef7c2a708c400e81bda4e118795a418b33a1a7a7e8695dc4919b4e0944763c40ea36216c35065490440027ca2dc085cc79a93 (by decide +kernel)) (s 84 (k 6 8 24 0xc361d3c8128a210cb0a792a80021cf10d0566cd175eb688035246e960c16d704b4ac93849c3620c4798908d90041544c863ddae3d191a9ecc3856905109851404813f5c235742cf381337c1cd8c51a08369c8a191a8835caf1eb087b110288228a04b4a6234087814125174e3756240ac120a2700524d9dae8ccbcac180656549ca4259057e27385036b464a6b4488894cc8008c99c2456c0ec6108270294370efcda8e7574d01c8b03442286cd16f100f0230678362927a08789030c80961000d1bb5a404c24aa1e365a87bd07bb630351087883d1a93 (by decide +kernel)) (k 6 9 23 0xbc80aa05e23c11ec273e924c24e2068221ece358e012baa19056218b2b15ba42ca461905f540a390d080676993a30b844b2d52e1910b47540bdc8413359ae0884966d8226a13e2bc610649d24ee8d0b9c88a10006a4d96e07a24c9cf5ca90358774534bb4d84ce5f35e306a305a64b2c0146cdd656e3d52206604470f48b8db36468dcbca295426e746a48d228a0f1c0532bc00c41f2c2468883802438425b12994d1a090f624c82c5910d015da852a82362cbe0785abce5110291410d36e954218ab82524c0315463891c25063cc998df4c6b7717786da0b5000986d20241446185aba41997494e4d7822400cdb9f160e30c9d441a0240d30e71051c4932fc3a13a6e8843231e462d16969ebf553c8c8037179c56e66441dd2165f3509ca0120198565b5c5afc15174e029a03997f72920cd092988dc6cd5d78b23a063872104029037c28ee089cad18974d8aea499335a3a48dd21644dea7836757d196e10f9b503d0d9c474a0d25e610c489a71c42ade0f1ca005900e594cb707a58130632da224d842617002d216a4c0b (by decide +kernel)))) (s 69 (k 6 8 18 0x54c68aae9c1a55d3a72c9c032685321092b88c94478310c266b47402e12e0f2c30bf16d36f0418d3c00bc9488d6c859a10aeea9b56b99502696081997ae8fd3a5a0ca738404d04cf00ca262bb2adb3826a4f849c8a4b0008f165a20b5242db265216aa5501a7074520add3f148a256351c293066114e650334518649a6e131c01321b65408fe85817eac7a2265800c5f88c929a008fb715c9208fa3c0ab46b42cab15b2f4cd69cd0790008134252795059b3 (by decide +kernel)) (s 53 (s 98 (k 6 8 22 0x18a3349c452d5a880d9f88469c24d1a3211e3325d24400678046a0cac76873e8c93880e9c38447c1378558f2ca3a27166dd7b07b63849ab83cd0bb2f442d7ae64b422df4d204488c01dd030e0084bc8700d38d192345727064aa0330206bc7d343bfd3106808b941a325885a33cd1637ecba59651733b53421697aa2545a9ee1b3ba2ad7e12eaf4e86e0f6eab05cd613636452f9d29b346968c42c08619566af301a36b6d3373ce020c108c3123f0e34746920c79a93 (by decide +kernel)) (k 6 9 30 0x396c9c596ea080a433abc11ec076d968aa1920d71645a1d39cbd2a82362caed362c82f86052a864e4342b668c387a08c19ce73844b2810abcd1f8f2729cc81ee232662b646345ff576dd36a5172e310d80c42ef20385d2ca6a2d106a4fd728f2658fe0e0f73a551e8493a7a43899d18f7c7b8d1330db6f903165760d9866c791d2162cacc57e1da14aa033b4c9cc05053d44c90b56582e16bc76086907a68e14c96ca618708049c968d98f3b5108ca6312d5036f6414c0eef2ff10d19d036c022433a8c4b40ca655332db9f16492491d540592d37d05fb4d4023928610cd198a179a044d28289b508397cc1a93f2b8ee04af21acac19a93044d6651e72b5894608964f4c2ff04cef2c17983493997e2e18b78439a81afc0e7d08fd261eb85fdcbe3978266b494ef2bc52e746260b49c05bac1e3cccd5961b66b8abf0d6f02fc0a3b8a9359a1ffbd3da7e2f149e8ccbcbea9358c401b8282500d32756b0190ca19598a27e96095a7a60d60300c4a7746cc0b45a016f100dec894bac2ca859218de7d012d0650116f168b4e4a4c47ed8094225bc872375ac7e2ea48220be189b6c91491c4340019d850142661797090e25af1c3c5e5240bd76833288b090bb2f57497924b20a549ec22c242f47e90a190d311688402c2f4b002422f02bd154dab (by decide +kernel))) (k 6 9 20 0x6b5c2061c8c4e634c520739a21a81875be5241514d00c55496fa6b88c6b363807304a1c22c94676100e1ca610d2135ad20f078df6872d2004314d290a9e9bde57ac83b4d91c562518bc838832a99c8f570a432a90af18e090690fe0f9bd388c2620d12db81cecb64936b2c13795741481b14bc1609ad0655a371aa5d0f8009743b4c8ac4e51e57811180cc4816d51ab61a0d36ec2a839afc342129e932683e513cad56a0beecb6a9e3426b88d990e974511abd49077c17289cacd080ad0d5df7559a41446cd49f2da709cbc042468f6c04319428ac8a5f281855237db4426485ac1e36dab44366b15c60532a8bd8a4d85976910344402e9835154ae082327a306479c28450ca488d58e4b5801bee4869dc96b73232e03088998660b2b0caadb34181c969499b31e685f17 (by decide +kernel))))) (s 120 (k 6 9 26 0x5a444843cc28922f28bc0ee5ee32b4ab1efc17bfb04425017bf32ce6c072b4ab08944df9906a19b6b80326f77315903796baab8836393f36262a1b815272e4b2cb10a31e500c007b119311ed82e9457c04d7188019246246b7c7058928998d5660aa3572443b166ebd4e4b46c7ef4048291ad5982f7e3b5598076970a95c314100973e0d08778812b10b01f0095424e0bff8b7aa1f0694c420210efeb1bc364125a58920aa206186a60822266370591098aa821a8b4823e6577bba27e2ab0cd900a62b36ad757e7ae04851cb92137386066c3e221834c335a84344c449001d9780d6ed210cd01c330101248fc1ad16213ad160ee422e48fc3d41744effa246af89b0d438d6503997060041794091ad619380107b06a72f93a4e1a6d5ea1abd4077f859997d65429309421a9ac500049c4d1a0055c484391da47b0802ec76e600121d285a8b2e17a4d315023c00642f47282cc78e1406ff045020640c8649181505991e92c79be45860072586e1137b7a878c56f9a82b91a8e4f264763060c39ab4678d188843caa82c17c6aa07b216ef4541a4967c64c930b622f4626546cceb (by decide +kernel)) (s 114 (k 6 8 20 0x94c6649c515deac250e884008b5061b58b0216655ea8401350500eb09a75234e9eb034b2618d11459571ca64d6ad318804240190d82ae5a7e288462c089c024e00120eab1491e27c2c2a7de3bb4866f0021d1573902f16b5629026a4a32104049b0f14c9d6eb2137c247bc933884022a106180126d425c002a7495186e93ace99cd827014bcf200d424da02c1ae4684875c07a8060b4ba819011c8f92270ceb079c4d5e5ab3011f572e2c37148c114f12246e154579084231ac04d066aab9d484c053fcd6717d00f27e093c5e20b7aa420274cb074ecb (by decide +kernel)) (k 6 9 19 0x18a630fc122f3b25f50cdab6809f254a22bcd42d6a922ab1831acd6b08670560b73a659c0c47a4a713542950411e4244d90272aea60c4564531ad5508a9d5438492dfeb456f9292979ff1430b9ac2a069b049206877ae54556f9a25f1299d321a0df26a11150a6786e0c024448fd3a5e514c454e140890dc8a635fcdf15419f097a862c2f3235d7ab08e1523ac8062097a61d78a5c2cc735ba5d2d4aadcae9431151005a5cfe61fc3cb459191e41925c02d81a035a7e4a96c022d723f103267f37060d3aef97982f22afaf0d4234aa0bea4bc9809da89914c6b149b3c16da198f26da1463c417826b44d0d6262fd6d780ab4d912105e2e0bcb4a7096044b1e644943f06885e98044af63c08dfa0253182d5d088632aeacd488f4536883492e0abf10ce9c37b482133a63990136069ecaac134e24b2a1da152cf293ca9c4170331ae57404943560998115a72dcbf1ca0aab3670332e4c36a41833 (by decide +kernel)))))))) (s 85 (k 6 9 26 0xcc933803714f510e0b2b96a97b11c26657042151f7fa82ee05774eb0465b1192e7a9e4a24caa7a8f2d800409c3e66a15d5e798c179465118c2c1149c2a414cbdd897d6eb6980ddcbc70a33c597042da391242fe5c102e17d42b66a98222919458ce003ef53d388081af0321f3820ad156b2e7dc868411d302cd0199694c668129f3c822127397ce5b9445a1007c21a52769b5c04c44a10e78a7c1108e5a031b149e15696473083ca61d42d27cbc8a49308053ce114a5d658709d5320f24c539943d984029a5a53d38548401a04666638a7f0c19f9775cb0504be5301bdb3ab09ca04502d52751735af1a0d6a0440d1832ed26405e4643ae5c4a7204092bd827c54118cd7da5431d12302b07c61310584352ecb7e7e940844a21b14a2462f2cf6af032d5aebf0e4c02da32c36b841044216592bc413555bd18d9aba708a52fcb2482a96a4d86fd312c2321b5c14bcfa425883447a48207b9d632c0027ca5a821d97e1f9b3049ba61943002d025e4a95704121210c16950052a6100a85aa5e16815c7954a8f68e10e7963569a974a1099240a7895b425e0c694c9992d463d21c4bc2f04372e8488a602bc4c053f35278f105bb1128eaebc02d52327e7059b3 (by decide +kernel)) (s 97 (s 149 (s 120 (k 6 9 21 0x25468b864018699233a82bdc9d350464008c6a31038d2c2bad15ab5817c114583a4aa1ce941970358903104a8444065043af0156b19b4b60f6e5b0a8ac1e6f46240f0ac1d0c6ab2ef101a32ed446a5b96ea736c8612a82f714a336a221502b649d0535158b465da8f77a014e6a990d14085be900c36c1351c1965368696801011c8c16d3016725861282f6a1108004550e4357444b4c2374811c958092a02617d4b4a445c042a7802a50d4919a4a7bab5585632c8646e0025c04cc665d960bd56cc255a857d8a6dfebe27288a04991ee846b37aa07e3250618625a9188d7b99034d44a8023c645b2092a804990ed50396734819d090391edd2209c50d4122a816c4065f16734c8b4e42206e1781a91a61888623e9a2d5179e040edba41d2bc084e633421a8268a23798b12d06bb1a2c01aaaeb4ea7574d411b9197059b3 (by decide +kernel)) (s 108 (k 6 8 18 0x1182e21da3b4cbb0a5fe5a869b27895895f4b124650381a420b88ab59ea80e0a7b5e343442552b193438bcb74d0560d59724b5a2d1533a9414fe054941a1a469acea919dce737a550c413a62beac3003251652d755078a5c0d81996231cb50f2829f03c6e952a250747c85ea984f8f88c3ac5e3d83a0114b9028a80d4558782346297993a61f9769da5a0af283e2b97aaa8643c01926065026c604350b4c4a7945654e216a8a9453128237ae4b30db4c015850b4394e5811b2d02e230b4a1188d0b0c2352ecb049f38186bec5b3aa078ce9c334743550740db43c68d0476401c960a6a7434ce864074100ab75319ed0be01d284252b20136d35b3686ba8c583a70f19ad25c012881925047059b3 (by decide +kernel)) (k 6 9 25 0x8dc3c4797d586424a882276008a9168d72b444b848c29e550993801213b958b6183a615ead80054f26a105575f2dd3501e8190918f20bd1324aa18582cd6356a24f1e4d020d0114df0858c0252d42716b1c8565108349c852a18021252c4643e54a6f138ac42653e8a816eb3823490b535a1f41274cb19a529d4d427115197e5a2dd0a8b88bb555ccb4ab67540f0f31a429834ebc09a9289cb242177b1aa7dd68d729e6b332cd315d8ca1f316806a8ace3921fb225f291434fcb562aa12c8f9d942497d553cb559e4d190bba53acb0cee55dc7a59497e509cf15865d81acd4a8045591899c1a5a75351f2c213ca4a0615dab012eabda6a659d7550e2aa62de5304e47564042fda32f48d23c82de257f2f8629225524852c7c16156304f9bcda6401249f8f1213cbc638544209187159d3e5213c022db01685374b696804821d74a1a154f00929d8ba358a53ca88619e025c0b8b6a290ba9401afcbdc85f74f97c957ac021ac848dc695e95d16e50ab31db9c4694ae212e40115056caa7e5108868a85239844a035dd5970b50a382c1e450dfe97025c86052588f2b (by decide +kernel)))) (s 157 (k 6 9 22 0x3b37477a0d1ab0c95d43c007cb194c2f55ad5602fda02520d24893f59337da34ba6724bebe90364b17f3b93c02b4b8b00a0ce948704e4237521c404209680caa327dda8aa89eb2b421320832192a02f95c8d88b6e50492974ee2b1154b6ab2c2bc9af5e20e225323cee443a5ca82d15c8008ca93f164db2dd6a91f766615dd2932e7e9002cbc816947c8afc88e0b6a81cde29a70256001f16810bc88342392f0a4fe6e50531201a4562a2284786ae4899893c9a05faad74f20a4b5305b593f75aa17139b555ab3559817c0ba566d27009c22c4e653fafe685606a02a4dc6ed2b0aa08e6d8a0a4feb4a10d62d202da2a50c12a82920bab8a4024ccb248904150a76b99870a5a822e565a8231cbaf81094e60d1c68f07aee9131500abb58105a5759b2463538052d413a80b6430466583309bc9439906a80933aaa029718a478dea2d2a834fa32023196d1200c2bf08833d54064317592d328ae7255c0266ab468044e132d305190f91502186e644b4ca29c9690dc68c4aac19ad6611efae2c2ad8781c100b846a08948aa5a17514d4324e700ab6274b31c0916d62332080cc993500298a44973cb58619351ca04168086f9ba6b11798a58392a483060eedb303eeacba51316e99b6cc0831401a37048e4f48189ba980647e381a65aaeb0ca03aab3078b442e10c06f12909396ccdf267e0fc478b546eff4a52acc82b4ca0b72bad499b3 (by decide +kernel)) (s 153 (s 131 (k 6 8 22 0xdc8e42ba96288c0938ae9d6e0d61d17849d6690e9e494c379842ccb974c869ce4a1c168247b82d3bcf95d431684842eb8e6ca2911e3241956174b6d7055d0ad6a280175ee88723b1acc121f00192e96873ac6a1d3cad8e4ac5a81ab4f2729e62ceebc92711598e00285a6a5d011d684c93c7df74e895e00920c90cbae24eb2808789e663267050fa8802ce9c9a613e32711c90961168125450efaa01889a66496cb529e9b8144a659cb1a40a104380955957993a083214f958508c6a192d192c3705833 (by decide +kernel)) (k 6 9 21 0x14f01a331490997ad71350134d43f27cf3ee35f672f53d9954778d355a00c92c2bb4e11f285d4f3c8a949a869b405244ced3a4f142cb2987b24a84373885e6a080310b353d39f79f02b5a204b56bd9d952fac226e69326570555b10d335bb484aa716f1865f89224d79f7c5194d278b2304ccc942d34c210555d59437f69530026acafcb25a02afb2c2ba55aee997329bb4420981503157c605ef98b152c26233925523659c2881905a8f2fc303e775f26aab023d97d90f1aff00c52cefbe43458481a857a8424178aac69acdbafe0ef104cb9c4793962948f1df24063d725b25ea098901041a50e53d55583840f1468d1a93854207943cacb6d33b2c5354c92dad21e64492e24f5046da54d444f0604653267f59d314d5f897252daa12e775f7905ac1c982faaa5314b29dae7a1dc050c69a743ae48cb45bbcda10c0480a18614f1a2a4a4ca326ff590a5a7002de24ab5474deac6640e05d454e179204912630aed7a046423f043948ad9aabd08f801ea28585cf042f10d62e8a827127b948bcb90110002aa19f0e9a52285f05f5a4c484da73d2a8196048a94447ab3f58cca2fa2e4519015011e578a40eb2b0a11ee74d484430693e5a218a34210875d086bfe74e25aa22d18842abb7ca5b975b72a68806d220802397c354f7aabc8f7d64b54723d5e2177b094d44e1d2e8f41b443d10ed4e96179a44a0aecbac8f18ba908e24211d74a92d1409a49c9e0f3a9889520c78c99893 (by decide +kernel))) (k 6 9 22 0x939364a79f5fc3664c74e57922192d9e18fe2f0f824ecfa74da06552786586d526579266172f7e4b42f626b00190184df041657d49292899012157608e8f5b585fdfb25cf284249f2b45e71208b994643a4880f554ca493562cee9b26c6ff316f2b65e5dc2e66419ba413a801ab1b5f7dd198a4f7263caff41099cf0e804c324dc858d71635a899e00630321069bf4c1a8b9dfeaa0b33a1f3867aad0310964dcc573d49b52cd213c326258aa132068b45be5e8c63931496900559482dd1840a8caea476155c192cb0ac86a9088558c8829794eb3259a569dc90e0288fb5f40376a0bcf4a2272b8fad4a558abf86f1a8c8e1c8c86b0015e57834c802094ac0b3a96b12478a9438126296410b100002ed432d2b168040e790d499d0498f3452640b0e348456f4614f5e15213ed82130c8e902c6e629958580e86565b510d6a3a19553cda3c52f29b30d2cc9a1679fab1415b50e5a99515e585a4544cf0030c874607ce86b9110af587a1c8d10a49c82fa0e052473a6f5958a42f8252637df64f1a9619084300b7aa1ee65893f5a5b947abdeef08758d49cf026802a8e05f1574c960cc0678289b24aab2620a798281ac521383d4f2ebbdd9966cceb (by decide +kernel))))) (s 149 (s 108 (k 6 8 20 0xaa9494ea01e4d435e7394c7f2819a728c053d5de51d800022ad67a9ba55b25232d80029bdc86111f0f6c82bca5802ee346ad6b61b2702b00149e2910240cbd6313c78bacb6d02ebc828a4ea5de422721400b1815552c35d790f302fa85927b139779e8a7a12c829ac6ae530c31e059d4b6de494c56b09a155d516a910aa094bcb34812a8066588ed4a6a13112823f251b748543454a0d193287681239e4341480233e156e40a955513c0d3e94a07322d6b334a10d06a0396550d147903cba54a7b5059b3 (by decide +kernel)) (s 120 (k 6 9 20 0x2b2c01016852f4a05400c10eeb40d014a911058fa8abad7c53493863479851822448ad7349565f249732d4615555b07baf391e8ba6ce14ad171a555d7bca1f5e30cd95de7a71671afba6482b56d78ec8084311973c5021ad820062092031b6401ab6a5eef143b56241752b0cd4a3c08c16fb11751188058e417f3089a712f03563ea3a60cb2681c72705c0db34418910fcab3903ce29117ca24d3f817814ad4186d80e481a8795fb9955f59ed9a93a0961d69e9707f744004b4244b80705f10b395206abdf47c433803da838004cb239b0e44348e86958c32a003941e9e05ab11060d5e0452a6813d18d1406c90200406906e0ebc77599769821704050090188947404ddf649ca6292101105cd0a5b3c00b22d1d6b7bbe86cd2d1d39050690bb9b6c0a02680e8dcf8b451a43c2864b93bdb8bc03a3340d5d6049080abeca0a62939517fa1d2f254147dfc6b399ae5add8ac62932c06dd69dcb73d5e0066168799e588042958d6a98ed8830b4ccd590d5e468887b156b35a3a200268f5590d6d7059b3 (by decide +kernel)) (k 6 9 22 0x5aba5d28148a7511d233d3897930d1ac2815ad28ddaa9ae0e84aeb20b43423c2a48d48a671f604ee4c5e500d9cd212d49561005f84d4962d08148529705864d8873a10bc148882fc7993511aa6aba94953a7b0d1850a82bf0236f8e4229855a6f0ad0e0e94505e640ac22447078521056b501664f69116f10e505c2d5814d68442d800d360b26b0b58631cc13256845340423d190ecb04169036743729405cdbcd1abe8290331b0109e58d08dd6104a21611531f36e100c73792273204d1e9e8fc9d2e5a18014834b8d0111289151040143673cd06dd3cabf2935615d8dfae239af4624228d102d7ca815f0445cceaedb3cf4553224d209c25e814d59ac728f44a0141e7b862f4e8a1a83e6444a6634a82ff21a9a411972b4698acaa86c41b65541444403505d8ce99a99f1c45b1cf3e8253b0cb1cce257a61179e44b075dd6c330e649339340a6832c2beda947a1d11532c190b38b40d7ca64d5b2829936941369e7c42cc532e68578860b812752bdc71050036657a69758108f2b (by decide +kernel)))) (s 120 (k 6 9 21 0x286b912ed2ae1d310ab18a4c52782318a67f5753987485249a05e54634743528e9b9dc2175d0d63cd3149e0b0b418ba5a40356a62556905e74ee7a698db42808c33a0e19700599131c810b6bd18e0b02d06518179091c29328055b3887bc10e86805fc72ee979dcd5a51e258eb498fd4e611414290c2e650309b7089b7318683056afa42608252647504c42cc0617d8ca6af16a0290d0d6dbe061287258bca232d2ba16056420717e9b0659500805e4357857adf3d1a8b4813923c06571641cb6e76bd0203a4bc520238c12285136a0bd69ca0016b9308cb02b1a030d4869941ea6c0b7522bc74340bda9a36db40699480af012658492d817ed15e6a28d1c8d72e05d734d99b264050310b96c81a4a0672dfe6f5d999ad80957bf3bd8907d0b388cac7813285875235a830210560b7580c80dcd66e8c120ab6242d1095b169029126d8b4bcc06b158da84a7555b59e43882e9cb82c799b3 (by decide +kernel)) (s 132 (k 6 9 24 0xa68d4036f744a67963105ebc5250b4d97004d9983082cd3390516592d06192a934a417a01a3842ba9194df619696912b8d21e5914ba42025efc868dd7ea45efd52ccc16fb168841fa19a0798adb253369680c3175c4cd264ca4a620bc80f168f4c68d5da42f5abce312878802f0190065904d5a3a0f68a23247ca342dcf8a44f82f9a4ad198d43c08a4ccca8516203a00c96b168c85a1c42d2e21a623d26b4617fd6190bc5ba129316203ca5a4295e324d48aa05e95a3f26acb3a7ea055264b194b4420035d57bbe2dc5d6dcfb2f445b6460096053d4846ab232712c0d314c8e241e284ea6aa00188ccc299459b2c62dff74854c1a3559f1423e720d69d7d5d492a999e8c2b02cb3c48a2110a9888f3c68403660c908312643892317804c408e45ad9992d26c8cd22d20097493710570b77a27c9c822933711bfc42d06e9526e1f1080617a568fa6b9372a80f4c32113afd392f311b24aa9633316e34524017a148c959bdf108c9a0c6c8eebb1e53cd54f880927c01864f8143af2f45d156ab750b22e8e9640da2cea98d367c8187cec58d43f8936d8a2a65befa0ce9755c59e2c4345242961f30be06f105e432a3da9c0bcaaebd1ae5729c9668dc8c5948f111193969639aa4de179a5c5f02faa1a0d6b213622c231f9371060c46068b4a7083902bbac4999cd3 (by decide +kernel)) (k 6 9 23 0x167d7205c996548c88dc6b47e4140bf696b08d849fe506a58c25222391d20b69a696605f841cb2186a20ba6749a7b90a0937026e15d18150502b5a31a6198252128281ce26ad86a503b8114a0b440f2205f5d615504a5530e1d3b1e4646acabdd89c4660b0c63cf21cc168c2b25320a125a41e843a2ac061cb0b21d978cf7c44a69952e60bf3e805146f9e44667d1360a4d206834c9cf3a7a4f10834a36d9a2687c81ce6526494aa733508800151f31ae221d83a60469b2c3e727363a914683c409c7295b2c349ce619380a5bcf95ebe0d684b54b4a699530ef204540341a3d948f80b12b8bc3a70344994903332a94f547001d630c6c0caa46453ce52547c25ba464d5f4358d3cb61a01eb81fa4221e62a500a79d37aa69c547e91d3562ce36910500a491de56911d00b2517a5214999833c3a3e7a30af170f852525a853cc683b40b0a152f129990e6c615d08095fb47b94dd0838900abda81a95e4805e0c769f0933114901250b2a6dac5c1663599d57bf3bdc2024b1152f079b72eb36795baf5001a106bf8a0869e8e564594a58005504f4902b508f96328022483255863192d4a6bca8f88c61a0d15a1093950a52b28884186c902151f06874b42279703b21566f446442b22aca0a615ee50e17ed450283503b38366428b3490c5a0d40d601749a3e558cd9833 (by decide +kernel))))))))))

end OMA.W315R2H2R2H2R9H1R9H1R9H3R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9.H2 :=
  OMA.W315R2H2R2H2R9H1R9H1R9H3R9H2.closed_to_case OMA.W315R2H2R2H2R9H1R9H1R9H3R9H2.closed_root
