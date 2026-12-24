import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9
import Mathlib

-- Step Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H2: hypothesis H2 of reduction Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9
-- Credit: @Nyovelt
-- Source of the checker: https://github.com/lefttosolve2/open-math-agents/blob/e526f25691f195f19a8a9668c37ea04ac7caf467/proofs/Green14.W_3_15.R2.H2.R2.H3.R1.H4.R9.H4.lean
-- The bit-parallel lane checker and its soundness lemmas (Goal through splitAt) are reused from that merged proof.
-- The initial masks, the palettes and the search certificate are new and solve this case.

namespace OMA.W315R2H2R2H2R9H1R9H1R9H2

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

def initR1 : Nat := 0x100000200000000000000000000
def initB1 : Nat := 0x208228248208000000000000000000000

def palCh1 : Nat := 0xaa2baf2e272d31b3abac32a736a9ad902f33a4a2a0a89937a338723ca1a6a59e9f6c79346d3b353d7e746b45709887413958974a95487d76654c9b9d47778940884b56499c839343428b3e8d61446e3f929164539a844d5a6285808c546750948659965f7c8f7a608a4f5c6a8246558e5e4e5b52
def palNc1 : Nat := 0x2ba036b3a62d903272af27383ca9379ea7a1ab33a374a2a46d6ca84c2fad4a983d3b7e7034456b4179569f583e6492477d9787957765a554354b9943886e9c40398b508c8683427660489194445a9b4989853f677c9a59618d534d6293965f849d8f464f8a5c807a5e554e6a8e825b52

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k1 (d g height code : Nat) {st : State}
    (h : reject4 palCh1 palNc1 d g 6 4 height code st = true) : Impossible st :=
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
    (hclosed : Impossible (initR1, initB1)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR1.testBit i.val = true → i.val = 81 ∨ i.val = 104 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · exact h81
    · exact h104
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB1.testBit i.val = true → i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h87
    · exact h93
    · exact h99
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117
    · exact h123
    · exact h129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR1, initB1) :=
  (s 115 (s 120 (s 133 (s 82 (s 95 (k1 6 8 13 0x11340f95967b902fe3d4d52cf04d26e16d70ebbbe753f334cbadee3d72b2a37ac76557366ff55eed5bd649b4c813ad7ae6f118ad94c501794c137afc62582d11beaf5d7394ca619ca68704e17cf59be751acd85065902e6b02693557c6543ccc6836069e49b498ee9926558bc3226c8e12e66375e57a42c4d11e6631bddf349b61f85be649d2e162f0a3cefba0d1e69637bf194d4a3646b7c9c205c29ae09aa5fbcdea12b6565bedf84e6f58b394877fcba0d1cfcae9396622e6b1187596241b2dd46936d374e6b25dda5af4ae2b749af6271b6efd2ea78db35eb7c9ad592ed96ed7b4dd394c564bd6bd2be971b7183c62c6f7e36cb660ed7f965c2aceb9da31ac827815a50754ba754af2018936fbbd79643689e32385514bdcc1f6b967498be9375c3f190d65b7b9ebe51ab69a6b64eeff3588c6b (by decide +kernel))
 (s 89 (k1 6 9 16 0x59c3e0dbefb9fafc362c67434b38399a45b1b8918b858b8637864553079fb1bd90f406de625d8918fc4e0d09ab497f8dd966f9a14ee8692fefb82947caba1b81eb8a74370b0fdc35b7878df138371b8dd8b1bddbec1688de388da2fc7ced94ef737de86bd714f566ba8d20bc42f35b137395b8de56893e3ee70785eb315bc7628785500b49d2c1d732dda805c8f73c74706f5d9395b3451088e15b79bbee24dca225bd7ab35e52fcdc6c3f58f3f1e0de6fdef35ce5590d126a951d92afc684f57549205e2b02d969666998cb37dfb057aa532258f3f1b176cc46aae5fb4e1e3f0af982d06f0df7d2f064ddd238d055202e2d89b162ce9694a7629a279417c54b3155c36b120d9768cba7f1ae47bee3922e40bc12b324daa6c58338a7737698751abdd09cdf34f5aaf98055e65941b16dcc6b35d3ad286f9e46e786a34c3785a4daafb926ec138a72b6e9ccd91c362e56e9e95bbee60f548a663059185cd6eb4a638af840b835a68f30278f8b519b3 (by decide +kernel))
 (k1 6 9 15 0x8b546f1cb8e395aa797792fb2f5f8eb9821b0b9893ec8f75e3ad7a6d305bb4d2d66d071db7b24dc6af3641879f0c16f6686e20949ba22dc9d8914b2e6d5c2da74916f0fc7d9bffdcd24d9b2ebf9e5c126a346b427996a224a7f143670b1355badc9b73ae1c29addf3354f496adc64bb8512774d09a2d52e8d7aaa132ade6b51df099ea9b9d166a0b9b7c7128331c96b9822e40f51dd65ce79bcdccb57d26af33b7b5f097af73696dd60579dbff8976dd52f5c6b1e6f5c274bc19b086c37ccde7e6bc38f745b3dcab84c24eb0595be7c2cd9d4db1d65c09d6896eb4c6d61606c6b7a7c30554fd62dca6bd09f60a6b04c8f24998e699ae9e76c812c06fd2fb77296d5349a05c16fd361c90c73597311ccd9a49a9dde6cd0f3d2d5260166b2e78b7069751b23549ed3bcc65cd09c9e5965f38f3d3c14b988d1e69e5c866cb74bb5016c69786127e93a5e1923c7e5aa4c173426598a75a85f56c35651b0dad494cabd5f38b7ccc5fa4bcf53cdc1988d16fa797296a8d1ae2baa6c4dc65951a3cf4f2e12964b2e079e965c8678b4184986e63de32d11b6cc6a4684ed227f9d7307820b3d3cb98916eb35ab8d715b13bad8b (by decide +kernel))))
 (s 92 (k1 6 9 16 0x8583d3bf266b93e530cf66c1028b7acc1e39b79b591cdcad94dd7f4f27649b94ca4a9a56a6eab3ec3f198dbbdaf9a36709e5de70a6217eb8970cc47bb4aba94f2d6d7744a97e3949b3c3e67b33cc2a0bd4d2dd62788ca36634bbec70582de6e9f746364f34c9d926d126347330fc70ac744e0f0b9b36e64385239a9d3289f0cd1699d4703d584e30478f06df381bab0cf953990c26c9e6a525ddabd9e0d2aea3ee7c965baf92a2ab2ae22115c9598f79c93e593f6b96a87bae619b5a79d703d495761b5dc7937a57bcd29eaa9717c5cae03272f45b796aef334df9c1379a64f344654aad16e5e6786d5ef9de69cae1d08a34ad105b9c3a6af5669ae49b2e7c6a3d2dc6cbdde2698ef6fe253c4d878f4ae090b2745bc3d220fea42fea6a752f89ea6cf11a27a73d4dd2d321d278f49826334abd574949b61f92097a5c33a5a5bc5a2d4787e3dca5ee9daf818f95a85bbd7bcf0b (by decide +kernel))
 (s 122 (s 100 (k1 6 7 11 0x1a99e1295762c6688ee695763dc64a29939912df7e4e659db29daa7784a25dc6d2b94a5e158bb4d19bfc7294bfcbd51e2cd82615736e89374b92d8bf1a85c0bc8d63e19dcdaafa371b73e5829a0489fa70a5495799b15c19b8d8bb2f16dafcd2919ac952f51ae362cab (by decide +kernel))
 (k1 6 9 16 0x39255c5255cd829c18a748bb643dca9f7384d9486e906e630268b656f86a517134abca41998f463346683189ba8cd62cc708179260c52a702f6bd9271b478034598d31e83b2f3205d86a0cc69767502724cabe499d3277fad3bfb9bf3e48b72c8139269659300a041668a35b16dcc2b94817b9ba3cdba089de40ba009ba3eae13bdfdbc93c5c107994d7864fb79a1fda0d22ed7cd30d93359b7a9e6d22724db98cd35927b732d166bb2f769b1f867e4f413a792597bcd9779acab11c3594194d53a2d21b2a9c79e8e159aa40421a31ca0c72434e3941e1ec7b64a7b77bc9363cab92912492344937f409795b25feb32ca763373ba1c976bc949019bd0cd06e82463372f5029c1a3b2dd26dd946b259203361aa741a738a6cacbb4d0937a28295792e48c5966dba29b332db9a570837aa19c0bca4cf0c5124c26b1396f9429598e1cdb24e46830599bd46792c166f2ef8e4cfecd06dcd14bbfcac4f087f668358f43a8c49acdc583cb3aa752c098ac9cc20d16a0ee72d5e0c2cd66cc724d39dd7996af4a9781759bac36db703efb7bb6af851ae89c2a5f87854278a54b3e2a9fa5e2d4aecb09a14842ae15498e24d46e375be2b13a5256efacdc68f6c368b3b648d738914dae6abef4cd99961b7e8a876c8bed88a499df96279c377c255eef426a5b574b85d16c130628d51b65e66474b04366836f9c28819baee4d9c359a0c1aed774a59a2efb604d1682a1f4899966e88b4a9a0c268b6a984daa52f51b309833aaf13b942e04ca68f6d52638576d141859b39b902d46a5b16e3 (by decide +kernel)))
 (s 132 (k1 6 9 16 0xe505bad28b4d1bc2ebf6408bce4eeac45cccf25a22993c401309ac78805ecc9e8b4af47ca57bd253de74949a5788eea1bbad2a95a24f13c96e64db31a848262148932a2ede17302ad7b2af20b624e72586d9be78c4934461344e8358f127758a6aba57a3e4810aba52d32182f1dea4fa51182d6499f8775ca46ff6e29d1fcde3d4695d289cc68a91fd4615d96290a14e3314850a4283f787b466f5164f15abf5bc7f03ad1f6e67a86aecc9d09b15b3ec8170da97e8c40d655f660bd86293ee873a006cd6c49589369bedc52db6ffe47bb304ca9c974a85eeb0db7537a8624ad72c7e533d853813e5a4bfb25e41615a7341e284d74df31666370e84b678a97dd0d70a97e1f9509a2926c76584dbcc57e2d084c28ab0cdde55d809351a2d01a54c26e5e2345bedf769b1f9957cab43665e24ccbb49b75a5575e11fb2471241a653379f6dbb4fb9bf325865e7c76ed3423276824cc6957424f74e775f67b2f5b2955e642173b1b568a41d691ec01371a24610f62ab4a0adc4817cab201a3b68b927c79a7391bad161b3cbd510f89aa713e2e922c2e6a5b16e3 (by decide +kernel))
 (s 137 (k1 6 8 11 0x41bc97af25bae138fb38765166cb2dc93fd43595321a8a35c3c095a2830490a2fd3878cc2688f729352bda4c6830ae14bda814b9db3460b8fe21a41fe027c66d48a0dc2b1acab94a8c3a5ea36538345b2fca35f0c166f43b82e623757549bc4864d6833594b5782e83167b9d59bd063585765bab5f0971b2f25ab92e17ee8721a24c6a1451ae1e33d5b6ebc24d0f8f0695bab84a24fcadf1e1e56927fc61c59eae1fa86b2a6436192561d68261e67e46341b2e9f679251b63f2a10e16af61d01afc06764e12c4e1b2d062cd9515a9a2d9fd58d615a73 (by decide +kernel))
 (k1 6 9 15 0x26a1c2684d4194ec26d9145d309b75d88fdec4f759a39aa98b71b6d23c9d886575c6d23b2ad36db82fbb1224b98b3ecdd0d654e96cbb53782995a65951164771b448e507bc6e71b44f45de0b3367165932badd7783941e1695d2bd7424d27b9509263505569462dce83516fd4d1968b05ece0943cd65cc461350f37b10a5ce81d5468b37b10deef9c37dfc6eae72ca0c99fafaf8ceb0afb2a56053a75a10e369b7e3f79a57d9149d21f148715a8d73b1e9523450897c285ca9856d643515eb89e0935b6436907796a13866a5b9d8bbcde419b8d5e695f0c6bb2dd529ab94a884dd52f62c5697314c373243ee76b14c8d4ad0f2384cf86553266e962c5aa629aa8bcb99d78c3792abd298b8fc46cfb294b5c0c13d17e3826fc32c9a1f14cfdae94431437aa78d9e5cfb2d973ad06b6c9b7cc963c6f6d4b4c2cad86b646fed4c5b9e19a8d326a63dce3b7368179ac2ba511a0db2154a2392ceb4499ec72af72e28da3ec517e5f2ea990cd9c13c5ac46da54f12af04d1aa456aee762c52878ae95c8c52292a7eb5d42bc58b8af16481bdf3dadb6e128d9e10d82735b65098ff31ad4dcec5a24b371f44b735e60b9dd442e341a57c31acab (by decide +kernel)))))))
 (s 141 (s 103 (k1 6 9 16 0x26b5fc4a70bd16eb15a3b76b6cc2a5b5e44d1a5b2f0c9568c17392ef267ae54f179915014b9a13718e6d5028ee806957ccf0d73a5fedc219cb9c978a4df81a63f53ca98297371a73ccb6426d9d46800b0bc26d9c81824957b5b67522e605b8ecb85d3aa75823707a4f186ecb34d9867e3759a02d974bcd36619f9c79e97eb2575a50a44fd46ff51bf86a9ddbe3d2f06235af8bf76d9253cfa5f9684e5682dd3802cb984d25fccd25fcb3aced04d09b2cc26cb7b1d817ea63fac1486d7aa331ac73f7d9d2bda779e015be7b2dc1816ca45d19b5f8c2b01da612d5e2bf5ca4adf2e2bd608b9f3cc774ccbc40f212b7ca2b1cedf74c2b99a07a1a646ccd40a2ba2d23dd3b2f4bd4d9fa9b3f781b62915b7a4d53f4bc7d98ef1b3c66edfbcf29dff4b319cd74f36764ea45f6fde6d4ca9a16f953a9e05d29bdd00003c14860ed6eaa7c219a2b76fca227bce36faf94560342c16ce42d6d9f8b859e9402d7241b8e6cd92bc05218ad01c202c7b5b8cab0ca37d27aa9ccbf519a43747b7ef3227ead5cd689c526519faa17f3f4980d0f6cd774073354e0379ae40b8654f02fbcd328302d330ddf2032182d791012a467b58570a9e8705e9b84f79ae77be9639d08702cc68051b17dd382e74b4668c8775b64c8cfc1184bc37692d1353d198aa9f4182e6058e6ce4aa7a33d2f3399ea7a44a0a13ea2332182c9d18ad02e940dad5d640ba50069364e8d4b7ceadb1a4c6b2551b1780c89ed725b33 (by decide +kernel))
 (s 118 (k1 6 9 14 0x4ad82e60ebede87f650bf9c8e99367c50969a6dc468b4cb5cd1d8ef9ece56b7aacd77946e0342d09ed774fb237c246f739562b7ff1ac46bed342f8fa629f1e943a685be487a779d0f6f2a663518f901b7adf43823e7eba36790d12a59e02d687b58d7c30dae3ce8b506c1311a363897e8a24cfeb0db2b568d5b1ca9e3a192b654bdae85f7267d67cd9a17a5c24018db200e385b8745af5f8743b55af4ab5dd5c76592daad7755bd29b8cab4cad16f876b46e428654eb2b5d6f11a35b5a6769b5f13533b4c6b6f3a7eaf9f26679b342db26083676b3afea95f86cb769c306636864dba7837ab354670ed70680f6b366237adf20705bc73a01f6bbcee084f0f4b31a41f04b73cda61a6acbd3c46cd74d06603366c9dbeff21744cff040e98354f916fa59b342df3d9dad95aa1b89d69a5a53477bc26124cf800f1683703d51b37cae5735cf1ff83854f4262354b86d5a586dd2ed575c68d681c4643a1b33 (by decide +kernel))
 (s 138 (s 107 (k1 6 7 12 0x87b24deb9459802f0e1e1c3dd74a23155385683a5a593ed2b4dab5094c0f4455094ea5d6d9c91710d4a14b01eaad1af5094f4b15d2f39519475b85d9112fda7f16a9a960b44e0b44e25bfa649518e4290bcf6ac069366f5a2e5af01a84a7b5ce54f5ce932a6515a03ba0a420285b566b689a5c04643 (by decide +kernel))
 (k1 6 9 15 0x128931b247fe274a61359769a11af71b2ddf0b1f49177be07e615a24468c30c0ad29b676ba1294c7f8bb5d08d597146d932dc78a25c31a2c342b4a703faf12ee0b27b82eec3c426c1654d966f99b8100175198dc3ef20b0ac268d2d5ab0592dc150268171cd73b531bc82c2b7ac15c40d39dac9211bf8b49f256f400b6499736c9130bed416f0f615731d8de0b78b45ebd68b9e674b9702f9a6e34531a826b05af5d8934cf6faeb76a3d66588ecb1ca17ecddee31427c38570b45cfb2c42efa0dfadaf9209a85daf71b0fd70fbc7afeac4d944ff1be7c3ed6134c73582bd709ac4e6988fd7d6b9acd823d18c17171177a54c37f1ef3f58034c37eb4a6535b2d586df6273bb82d12cc69395b6a632e70582d01a0b649b576a49d2c16eb81a4d66b1c785cd460b04f50231f5b6549aff5bcf88e56b28eefd589913f184dfa1aed53bc244bfb5bd735856036ca9dce0b25f14004d4a55afb56bcbb98cd66fde603b481ef953be406b5ca40fb5a530ae96e6b570ac14b9e2a57da74a74b7d8a5cb666594d3134c4655faa662becbd7d9dbd2b9538526ed7ea40af8ad33bdd68f5ed36bd1dbdb2299aff532e2becb5e95f6f2a61902809903fd1c26529ed6f59d3b531ff1e0edf15dab99356d90395717e3179262f3a78dfeca9e921305a45e09c28d2a5182d31a64802d01ef38481fd4af51a530ad0b (by decide +kernel)))
 (s 108 (k1 6 7 9 0x4e51ba284074cc96677ad0689c0e8cd2ed5f36aa5a174169a95ab5aade5f39e23f752dc60a272bd86e9c36c5749afcea8c6cce4bdacd6b3793d56a33459bc9fdc9af11bca8a685ef5a12d6aa844a2199e974b4b3cc16d92f10bd48f7c7862315b6ff6be844d42156892cd6b4d1e60c46ccc0643 (by decide +kernel))
 (s 83 (k1 6 9 12 0x9a2761a15ca44fa90aecb6db43c6526cde6f945ba5cad7ac86859282f972436eccf155a04e78a94a78b50fdafa30596f3444c15c17335c4d84289ce74b52e06d96ef04a1ea808596f7f648e05b67152c840fd5b234d79ea44926aa34ba25ea643667c395e27498d788b24c26c178395109c66dd26b9f2f49b8a63a00a8af30da74ee6cce4b19bbcdd2449662a5c0f6b25448ffc2929a2741298d7294d79ca9809b0444e50d3ba52dc605aa8528d3a6ab6812a1739422ad839d3050afb9cd68b74901b6da6cd6f731a78bf7f650b9cb5e2199dd643c270b82af2b60f9af6f8e5623353da05a2dd3a285621ebb2ed7195a2336f04ed4c78e215e6d45d1d2b8c460595693436f130db95a375cb8fb2436ce803f8916bd7bcd0b6ca374779ae5fbdde6b4468349a890ec72f5c974a8de4f474fbcc169d3820c0b8521b3386944e85a3708f726f1a3d6ab468432513d9f394a7a5c0e8b (by decide +kernel))
 (k1 6 9 15 0x116dba4a5a248e6bbce02ad23fb395aa921e8ebb72a890d5304d532b408775e1346eb14400c1c3a3658d7001a10b43a9b33238960b40f8b493f64a98bed7c8f5de6c880711ca91d52b5cad23af2cb80e4bc5a2374b23b2c92d7430556c9694f6b29ab7c0dbd15680b452ba03ae0fd394edeb5bd6a9f4b28d72a61453446f5f656f04c3f5366b13ec96914c768d31ac87a90be56bdfa5b4e56f0cb96a55ed42b854484d5a654c16e90b8158169cd1752b4ecb59b3cd495393ca6bdef5c15ef2e62361ad9d2c2b81aa77bc2508b4d0ba2e0b853384dba54dbbdeb5cc6d06ee9966634668aab54f01f166cc26ce741841dc9ad73c555b0d839809a84e32566e83bac56bd3e54f31a5c2b65b3c2e60302d720b519ad649dee235c40ed51988d042ff3e2b33de78be7e281761c0e72e352f4b74ce6eb36f2b71c270026cd5522b37bad1984d9aba7ac0b05a89466b594d9246e4b27b881e9745e2d05536e8a05dd6a95cae58703254a49199e96535533cd33b7856b5be40f4c90fe1243f5af6b84f9f4bc74b971093cee6af1ebb4d0ad862374f558af71f554a7b3dad9980f86a3 (by decide +kernel)))))))
 (s 137 (s 118 (s 135 (k1 6 8 11 0x28da10a3dda80391b8f8c7f235e9b50ab4ce574cf93d4d6d262372ada9a163912e23546a3726685e4d61af4e86335ebe771eefc3535d66d4d4c46cce148b88c1a8c7c81e182716dd86d11ee8b33acbd7a5acce15af103cf2374b478d5d59330738d4ba13a37857eef5ee9f0d868a1f498699c5bcadfa55774d932cba69e15a823f5bc72ad19937f5b61f43828b7ba6e36524701a3438db65d6d19bd5f11568ce29c2b5c16ebbae4916fa5a22441f8d2b (by decide +kernel))
 (k1 6 9 15 0x8a274d1c1f28e42bc06b44e6b489d8f16a6835d84723b490c4bc521f8e5944795daedf9e2cad0bd2b7eeab4eb8f3f1a2178b7ec3ec355b5ba6d7d0dc1a349a2520a6ad7c5953e507177988d0bf99c295f7963daf14c7fe4432ae1e58a61fd1e7cbcb6fb47eb32d14a8c9d1911f365c46f9dbe56a5f744304a316bba7c30499d6f95ad9467b7c82af52cdfd52988f5244c2bd546e97dd4b3166f2260cde6b4a61b827e7a3477ff5ab6cec83cc4783851b8260964d6f3591a3de8627c1aabd21538550b432a73b6efbb4d0b5a7abc2ef8dba5c8d86ea5194342d48f77e44d6a623666d59337555be5bccac769d1ab156a337e5f24a639e2de6159242fc19ad6af13446ab74a19c6d10032a998ed6beeb824898edc6d95c5ef32481c4e839190f499c14685e43f261678744fcaa69502fd1790be0ad6d14d644f1784e72b6af7990d1cbc94470c92a344783552af4b839cd731daf421fa3c331a8d666d5ad62cdd3740dd7664b36a1ad03dd08f16ebb32160b917fb9d5b521287b374678be590d3254451835ec58ec5bae0796764d32c1d4c7ef97a780a9e7350d97ce29d31fde86a7b5d2b377cb372663dd5689d08291bb53a54aeb42ad949baadfae8df86c35ac6b (by decide +kernel)))
 (s 78 (k1 6 9 16 0xf1a07c923729a534d9ea5328cc0bb1a2d43e4aafb1bcc76853aef742d2a070b746bca8b9227295544df6b8509b837542cd998f977bf2c0df26dd2fdeec91e4512f81ca4dbb372a92cc7a37c84d314724a57bcc26d9e0a6dd39d8cb2d7a2d1ad16dd7c52e663e5a2e0724e7207d075a242aa125ce616916e182b2598e76ed71a9a237259a497b5e250a725ccaa7685f65a379cb5760034b99809a9ceebb1ad7cba575956d68f75bdaf530a63866e92bccf25d2d1ef8274b05bad3234c92a6c942eab81c2f724f80b30309a63d4c809b5dc2bb2ec6e301a0a2cf8ff3e65a9a652f2a7ad1bda9badb71678f125499a2d324cc6956e28938ff1d10b34660584d0abbc94a92b81c2ba4928ccae5cbad9995093a12b366831db8a168dd5d4eba176a1595694d3309aa56d4672cdf2b7dd32e08d33d6d466cdf1619b34ca706b056be5bdd186f29572dc93ca55f8ed99b3d46b9182cd315e5b536353613b4d9e389ab5a4f8bc515b666cc5367162a35b566b4b984d0bd08abb188d02c5cac46cdeb43dd2fd1e2c77ae2a1588d66f83d26d3506dd6e1d64a83330a55be46a62f9685b576a84d47e17316603 (by decide +kernel))
 (s 108 (k1 6 7 13 0xd488d489f4219a660b4728b1fbc572a69ac3b26eb4d5868666ab459b5392d698b97c96deeb56f4a219291e184b0c33f52d5a6478c34cb756aed99645987ef152f2394d5a6958c87625f66ceb4ebb5a38ddd6b5643ce78aeb568d5e28b36a6e309ab7a30d699c866a13795fbcb7e38b331d93edb8c2e0ad6ac268b36a74a279cb56e745cfa5c262f43d46c5e231ce312b2189603 (by decide +kernel))
 (s 83 (k1 6 9 13 0x1092e72d4a2e61355b693ae5c42e8b55b39b197735b8f928b93b4bbf921f45ce6c714df9a3558a5cb1badaec26aa68bc52e58e29957cb57d8fe73ac4c98ee5bf11d3c6f2b70920c7e05dab9cca4ab31f85654d568240f800cd56c96aab500bbcad9be5697706687a294a1c537e7c9b3f13046399992f6cf09b47ad3338a6534496bb6a78b07aa473e4d289768454c59cad33d548d502954ae8ba9a45c458e36f6739dd4ed966549ccb702eccfd4b3e0350f5a6bc25e89dabb33da6d5ba7b6b8d12f1b6cbd1a2e3089a57db52f92d391215ab6666acddaf11f0f55126302f249586e94d2695e8375ba0805b3956e30ac95686a87ef301ac3446476665cc99a2a2a644f0ce5295d0496635b325b6779fb3c26d99228d85f6683456af750cc1295d4688e4b31a664be56f771ad5c0698e122f129c97b5e240ba510f5a7ca47353104e56af51a63067899219f1284431666b2309a959df26937238169912353c263b48e53506d5c72474005ce60b94d4af79d17a355422ee94fde7254c268ed02cabc495353719b3 (by decide +kernel))
 (s 128 (k1 6 9 14 0x1e245ba345bc7d4d1a3621156f4c922dc68196fa7a9a35f0d33cba325d666cc69c6d75ad41af7280d9f2e8e22a7a9b0b5d46df77194d4cb5301a178cf76b37018af3b254f1caf75a8d93f196663bc4d8d4d18d70a87555a6eae3e2f06aa030f15d56b095c6e75f045385a25873f0c6b44976e5c24021a354e5e07dacd98289510d808fee1838bf07ebc18b311a2d81bb4d92080c76359ad1a6085c3dd3c66bea35cb0d9e8db235fd7805655b2d77d3f8d1cffaeae97f4c0644cd6d17a8d715ca6ea98018b345b15c16cf244015062cc9449145b98d13b5836f2760b5dc801c89a2d03a16239ada6b01c953f511d4d2af8cc7249f6a15711c307325dfd175aabf1a823552a783f56a717a88c2b82d12600bcad46070a63d192a720eab7916745bce49f6712542c1db744ccc69946eae9f08192b7311a6cbae342286a3682d0abcad1af610b4e643ecd9eb2f5d881599666637433711dd6831da3c1db74dd76bd4ea4a9a739531a2712eb2d4eeb2778a34d5d2d46eedac9d302ec759baef370b07acd8d0b71a2d66eeb6efa5a07f8e66f72ef89be046cce52858f3c5b6ecdd56aadf1f9781f9b4d0a2ada6cb7023622358cd7a0513361e2c4a5da11e0d1ee85a2d429241b17dd6ccda980dab (by decide +kernel))
 (s 73 (k1 6 8 14 0x62de756f1503907d56de6e59b563b7463b489dcd35bbd69ab11a2f94299d8f034499d6bc5c0b4c58af045a318edde643167eab7aad2e611f367ed62a545a6431aeb217b3111e78abc09a0584d03e29b0e56d6569b5e490af01539c8562f650f09ad40ac0bac85f95c53c5c502d87595afbc549d3da35f809215953166a34b90ad4ecb0d6b23a337a234e0635cacb785da6d78ed11c325bbd9b94d2388f068ab5002b26745a213526e29d32ef14df9a25dd125dc0f3a6c395aca44f88a9a2556976dafc0d5faad78b4511a38a21f9a214d4cb98b31db878505a9b0667eb8a54d298d6ab7171749b50d70acdd94a991331b8744a00ac464cc1860130e9435ad5892ef8ef46b6ae5cd0b6139b24e1535a763 (by decide +kernel))
 (k1 6 9 14 0x335c56587595ae85ce599e38ad742f16fb78cc668de158f31aba240f1cd8e5abc90bb6c34eea931ab4baf0eccfb2e742eb9e25cfa94127b3355a15e2b442c0982fd2106546c970c66623651eea35e9b2a2df1a2d6a6c4d06def4bbfd9c1dd724ccfb2a3539a2d46550ab42d8695057d9e3cad02d86039db77a64464b8aab5ccbb604cc82957ab43b211c332392a5ed96c8d029b3866c3746238182dde05d8ea9b531b5db9929b75e182ac476933cb74cb534a725be65bd7198334a99b7a21da4caef8a04c878ba0a929ef31ca5e1359bdd6534470a204f02e12278194d020855a278170059a3841ac2699d5227aed84d09afce17e9e13366833595a9cebbef90656d061b31adae36d9749bb4c94aba9916dcd8eea6c0a9ab58b3a9bb5d3297f5322d0b60bd8ecd998c1480e44597b9e58190fa6f9238b31a12c078966e87bbed5948ba0f36917c52e6871cdce4bbef71ca0cbb75cd952f42aae161779aa42f41c3215049604d94a3a5564b34cf03866e34cf25f8db3f36d77ec8d9e6d02d0623c56a15113a4f14aba586e996af25a011a5384b5766f27e24db9172a4ada6a2d46551ab42c269d7a9be04f4e697ea8cc2b55a3ddc3b304b55aa9b66346cdaf5566d77dfb9511e4964e122c45366d4cc62301d8e6b (by decide +kernel))))))))
 (s 135 (s 101 (k1 6 8 14 0x12b4b50b6c81e3353bd0d4bf4703a04a8442db6f9ef32ae702f7969beca1f02c6aa4bf95f1e978c1eeb6ae46ab5df95b47c264a97ef7adb25a26e99499bcc8b61349509a2e0ec7663cc91d160576d3b8cdca35de7248309ce45607a391b660e1377ba17639af9695ee703d08952f25fdaa162cc7287e2f5da855d5665a65268d7d39552ca699fc0c739cef7463ff269599cce365fd017993dad5e881cad6a2162cca691fc6f1c8e5a9a16a35ce55d57a94a29b83f1b172ad434ab97c90a68211555f03b0e39caab57a05360ab4a72a834ca3703c66d9d0ba2e946f9c8d35f39d1f1170599250fe35525e3f3314d2bba6cb1774d9287e9cb8c9622aeab318a4afe562b2c46a16c0539ddd343c1b9f96cf2a8551ac5a17a314c014c04e6494becbe5ac7956a358f42c09a96a3 (by decide +kernel))
 (k1 6 9 16 0xca2fa6f510f0f338dd8b45c60999639e3cde4aa354fde2466196fcc72c912634d4d93a714a9fa047d68b33459bdd06b1e71b48ba2f40489c79a2fcd998a452d4d6692a8d1646c43cc6b8a68aa52b4069310ab77bae70903d192986c2e97998493d88553f0b9af538ca5c67536a2cdd264462e3683d5c0ba97a5c10707337a807427a351f8d1927895b45cdf8a8c46c9c86e5ee06c9df385c531e75349b8374670d6692d3119caf9ea88c126c59566a0a8c3a3376a6c9b48f77cb53667b9ecd1e411997326769bac2d28da3c666c314a3714970af6a5aed3369ba68e5714a37f2d99c347a372e64ceab8da57a23dc53b991f962993cae97900cda9b33e5b8dc7b86dace9735918f36a7a5f8d0b4c9128e0cb78a6a340ea347fe5588e147bb0e729924c57e1a56a349b8ce395e274232e8682a8cafe388d44b802d0b4bc5acb74bd2e9703e331278cd62be372ad2b62d79e25cf5666079cf0665d70b0a84c0e5539ba2e66344ef916f2c92d129deeb66763ccd9703c57456242c3382fb4ccd56a154d7cb5392e729cbacb9de76f21036ef4a10cdd072385862a6cbed792c16cb80fd6c9e0cca6c37050189ee9b2a9004392ea9c8d66e055dfc218d2e18d07c39ad56c9753497e6728ab9cda8ab75f0c1b23af9e468a6ebbf2347f64046f942c66833b375919d97ce50d99e16aa8de2b9669681e82334add5727440b9b1c8cb274aa6d709258af0a34d58bec962ba50b3466ccdf2a9d1828b766eab7460a8dcab9663bd7cc537593c0bad199953e52b1ae96d502a3331a8352f860a0dea8eb24cdf131a0c10592c142d1997351cf3 (by decide +kernel)))
 (s 147 (k1 6 9 17 0x55a1b668c4d946ea70ac06fb36f53fac2c8c06ccfc659b5b39648714c7b82daad70163ec90da9973059390e59623008529799f6b5593ad08774e16ae6b370f3351a57d021baed7eb59f75dbd29817e375c0b483e7699d8b04817655a10d72ca85ef2c4d8f96709eadc605d28d066b57b19ab8bae47c9b2e6763c16590a8ce465902e6b0581774cb9953e5edad4ccf540eb35545fb0351bd0d999520b855546785acd9a6ab709d49739ad18e6b21a65f3a5c43d72a8ae035cd8d555599952375ae46be66992b28f6d98a34af6b11a0a2cf280d1c16eb856666a54e0b7502e679ad56e855c692d4c762accd952bae78aadbad2809a8c0be1a8d85b3cd60d15882e53c755a9dd4f77d8d6b0593dc226cf35a260b6593d6f05b1c006e146059739e60983a9c140e2b5062b5c755d2f45e20dae7d215357f1032a6c581eb34e937b64aba8cd6e09a6a367875d94a9e16a374bdb7e56a680e29c5215579533a6529b9e48a9b17b5a2a811aab479e0e5417092dda88362f13af671483356e995e296665c01a178a17c739ccd52c7b2df5b7db160fc6b9ecb802d0915cec795689a1cb3c50be2596b9d099d3c40b97985c31de71325ed761b063532a723aadf2cde894f0b712af11dfb57621252b2a8ad12ccd8b03d46b9d8fc58f2bd46b9d8f427f349205e68c5a57158a614e9c13a4eb99e4b05abd8a4f4a056af75a0d99828a72bb051bd97055e57bdddaebadf33872344b1f5414b8e6f238bd12c781e0bccd99f2ca52f14b33b5dd8f7397bf25cee978a5a9daecab066bb31098bf1e30e159bbcd4afc7c321af3 (by decide +kernel))
 (s 153 (s 131 (k1 6 8 14 0x955ccd30ef952a2f59b864b2b78b22317e35ccd30b0f2b48823863962c99be42f14c135cb9c93bcc94954b1127ad119816c34430a1c36df53c449eccd79ae5687294dc76668d5c71daf91e2a349bc7e17436ce9f14ad3a96e9226ab25f4166c38cb9c0ca9b2d45a84abc33c40f38a6cb7c6392a78a8aca82184e14fd278e132748e7c23a7c59aa33c30d1a13440e42186e9a4c89031566f238fc2ef3c7ae78fd26e30ac76ccd1c85664434a9d96b920bce66e883be58ef96a785b3362d96c364b4b3b256bd6646fcc36927dce424e3ce29c2e24eb42a65cd0b (by decide +kernel))
 (s 139 (k1 6 8 13 0x14ac4b54be742f4b8391a2b37448f766e8765acb7ef0ae16965b80d9998e46b4bcc269ad2e229d0b964e5990da3e7309b4719fae7c6a3eca1733836766775c2a1733c2893bafc7ecca4937d425cb990e159ba1701acdce9b66efed7a1732850bfd092c9b66a6a0d99f0d56d035bac112f8b54f63b7197302e79ca493f278a958ae65c365da8e8c50aa7b5e4b07258af74de7ddea681cc674e46b4cce18406e0862bdc1dee0ce46158281e6aa81903d924bb3af2903ea9bf394dd759b15cb24781bcba6fcd56d17903cc99820ae375a9bdde07238da439e65cd0b (by decide +kernel))
 (k1 6 9 16 0x29deeab64b33d4f202966197160a1e49be70be4c2f8533b3391829775509a85b3026a110fc7bb9778184d667631c8e47f655db6b3315adb59b9d364917aeea01daa5f177cd09c2a5f8f9123de78cde5748442a77cf06eaa475d19134d6b8e79ce61f2e24ca997331c8db6c9e6fc5b6e8ccb1dbc7a8c76a3626f55a3b607ca8cd4fe251df3c1924abb2d9e3333a7cbe0948897b531c95362c0baad56be6150ba54f35e3e6af21ae14bc54f4678c1c2a67438553d0ebde154e87e5c2e79b3309b47254ad554ee39ef03851566e74e5329b279c96ea2e906aa8ce7ba23dfcbaad1af8c31f803aac6eb52d79a25aae8a5c45c44d0dd5059654cc723b5ba35fa3b25ced6d4e9a3286136ca021ea6ade670cddf0b7796b338930501757cee9f668f0156092c31a339e68d9e39108cb0c6d344fe301b289e86bcc862946c368833464ada9bbddb9cad5a10e13d92e6b5b2b5e44418e529da9760225006c50b9b8ca988d4aeb42350643950e02e3eb50e26d15bc92c911dc6c09e26ebad10f125ccc60a849392971460a65b8e79817c3 (by decide +kernel))))
 (s 165 (s 145 (k1 6 9 16 0x7cf932d53d96e9d0f4677dd0be095a87b17a3452cccaf0489d8d92aa54d2853cc6ce334d4bd266b518f354b7cdd3d1b2d42ec57dc52a79d32ad928962efbd4dbae74fb267df723daada9b74f8991331b252f66ef94bd9b982ae55b6be6c9e8aef98ee982927eeb913e1c8d146ec9c03b47ba9ccaf9a37a2d935c1da67df342e2fd1e4129e44c18ed75accdb6dd33a723e546f6352f55b6359895e8f9610263b50bd26a58304226935f3e5cb4b38cc496cd2bb4a1655b17b9464b7059bd56a8ee98295e0a05ebb5d345aefd4d31cd7887fc73acccb9e7734afc4dd32a7c302de690d1e697966a6a12d35e196ab67315ccf64c572a6c9c5bacd99a963b656e1734ba674e36df71db3457912c68903d298a1f74f4be2d1e156d9227ca07a511be8e4684df314a9aeb47bc1296ccf1254f06f996f89b9a55a2b44ad5225ca9dd3e1ed6f35f327b862d92ab41ba68c44a99f3444f860aa409a9fa5c196e5996013059965f11b2353c19663cda9a321ad4226c5a5623449858962d4f2a7a5cad1ca92b0c1d19e3076658d0b93e9173 (by decide +kernel))
 (k1 6 9 15 0x42596c2b370a6ae470966f34c3695f2762c52b463f4a33ca56f4a02c5245c52e72bc0ff5a1cb3f1ae52bc0b3f0d2ca9acdb3d92b4df32de16e9d4d85ba771b8dab598ee6d579be4fa1298db1b6f374c6ac464b078282926e6bbad9991f55b2ccd25cd123566ed7e9311daa533781a3da6d983dae77b5d228cc774e54104460c46333312cf6bd1b028f5345629a51c00f1b182b32d35d705f12cd2b09b473525aef98d99dd7231c92a5fadccb85052e029131cdd4968f598289caf81a47666093024ec9cd6c9b596774d3dadae3156e333f637bc6a6dcec168ee2bb764cabb52e6a36c81dce6b44ccd12e2ad96eab4a768a55e534cb32e990ed938b6e71addeb574d999a82e07e4b7055bf36ac0b79af996e67e5e4dd6ccf86aa998ae038da9582e12b0b94a54d335a57a958f6b04c6d3382599a5019c302c36b24e9da76e9569572dd68e59c2927eeb913e1e2645575cebe2ab6ebe1b56c9a12a02c38e966fb1ad5dd65ce47e5cf355ad4896aec5a3703d56b5763d56dd6a799e47b5cba703d9927a254f91cd156f33d2c1414ebe8fb3b444d56aad61ce612cce29a54e752d794d53e8d998f352e4eab528cf27d29a7e5af3 (by decide +kernel)))
 (k1 6 9 13 0x1726793f0d8af8be363d32e7c5f39520e47c5e2f9e173956c7ed6b9738ac23cfcb837c2f8f14e57b1ae51bdd752ba129f6314e5743e871654efbb2753d9681f6bde71fe75e7a5bcd6214df793957a52b6c4d3184a8e4615ea668c3714d6cb32ae46bcc86aa50f2abe42a1e5ce46eb8457dbf50ba57e39e7e58edecd833c0b059ef35f6b65a63ff2e55c76fa9973ce46495a1dbb5d9fd4afc4ce54ff2f8cca98e67b8cd9efacd99c8ce988dd3db6a86da67df302df3cbc5ad2667b9536bb1ea554abed785da7cf2be7d265487f2df2e9454e8695ea7066b8636cd75cc1259cad0ab5182e17fcc7249f4633108cb9e7234262347bc9d9b88d66e3dd2b44874f35cf10f793aaa9e6887f0437b12153c1ae59bf0d54e9342d06a124d2c813661240bdeed53a4d269134ae72ab76f0291b234ad56a1ea94af498f3f194d54a7329b63b29be38591b4a7c1d129449ae3d27101624e66910b23bb54f9342ca9be656f9f9bc8e541ba0d54668b6559b29a8dea98176903d0b0553edeb362ba9f076ca5e03e55ee832ce5605b8cab62eab (by decide +kernel)))))))))
 (s 114 (s 141 (s 138 (k1 6 9 14 0x51381e13804eccc15cb9c864460782de75c9b31133b3289e963b4290a73392a62b42b02c3217e1772739ba667c5dade3ca68013e4d43c8680f8beca9e210faeec0dfac0744fc78b45f6845ec7b85c2feca17c5c27ce74c2fdc11817c381bc7d67801f454a878215d13f1d67168bf0e1599b53c581bc5e2d13eadeb21c248bbde55c1acaad51806acd7e80f51b5ddeb8599f160b5f34226c352b802ac2b1deca4a98500f31b9b6c44a552df6f1649b42d5254735a9eba1779c0090ad9988cf9fe508ac43c2846b640057b4c1a2e670e4e64b804a292f76085216d32263b5cb150ee94a225a948649325a15058240b94d2efc374a699a5b1da149332fc6e5e014988c16a1fa911d67af86364060d67ab82c2b727034cb57ea03d4bea5ef1da1de060c066775a660e0a0983fd6b97aca80982d41d64890cd3f93d7816e4d52a919dcac4d72f8bbe492fc0fb1d9579301856a94daa5c55c84bbb1daa6095265a6debe48a99ae031e7f592d39a63f72016558254b9f739a05b3311973 (by decide +kernel))
 (s 118 (k1 6 8 12 0xa5a5018eddbd12e66373d1a03b592cce853364d02a2ad1da85f331db42ef56517e3adb39e67b58ed1da07f1aab33e2c5239e3dd2eb1cb57ea0e7eb50fa1c5bd64305b77d0f4fd32971eb6184d2bc46c346833d7e356134e80711b337db4791f8836bed6ac89c449b856bc69adc9309bcff336b88936f4fc998d7ae75f808d0b3e6235809d1826497ac537788de3ee8a9db74c18d2e4131180c16f8a5fbd1b8ab5fe32a66a0a37bb1ffa83066837318ac13fad16b17f188e870949aa58a91319ba5e68a38ba3ee4948b7c0723c52711b37db83bcbf2090c6ac46ccf4b (by decide +kernel))
 (s 130 (k1 6 9 15 0x4dbf7a35db54b94168be7a3fa40be39976b458a579eae1456eb099e535362c769edd61ed0209cf689c736fcc0f1dae5c168f9d0f6602da27399c956e322287c59ed020e4bb615c4f3982c0b32c9239726391cd8ed4efadc9239b19daad53f801e6cfb6e526508731136a78af795225998e5c9f56c5e139c8cfda84b447078cd0af471cd33cda0588de2c669b1a977bd665aa78a15fbd961deb9cb77e219daa5954f7acd9aa789a9b174582d6a02da254e1332d36c9216deb972fa5e4dcaedb5db2642c2e53c06cf26f56f5b169b74f72d86a914d6ae29fbc68aa0089d130439bd6b9c5fbc0e4ce6639aee4aa5d17e3559c9339caaed31a71368be6977f0991302f8735ae59baadeae1317e9e67d4b3311b242bc70bd5098bc473965d20afc781b19a87d00456f80a7a42341a0766e27a11b7cfea2342edf7959277c2ad148defeb55b75d04cf86a216fb78eaafb599e9623267192a157ac2f10837ce27a1928726f4c9f007ea54d5d8b42c89cd3ecf9e8f6b633b5e7a1a64c8f805ea5c988d32997acf6e9ef4e4d8bc5bb7b24b36d3d67c0db197a75b76b64cd7c342c33e2bbe6d16fbd07311a03bafd911ba352c46d777277903b4d26fa588d99a93 (by decide +kernel))
 (s 122 (k1 6 9 15 0x156eb789b6de4b1ae1454da7fbd110b45accc06737d649a2a494ccb6caadd1ae7098e50f9ad73a7f370c8734dbcdc3995a6d0ef5db55c1dadcc866c67f203b6d9911edf80cd46ab74e0029ab4021f95a4d7a0e576c3692b3342226a4c59aa4e6c1019e74a6ab0406297234cf8ca939a501cf874abdc1a202bde1649833c267b47bd17527b9f10985bae27fb1d977fad870ad7dd76c85752fbc88041c1c8324fa175b3db45cdb86dfbd19ee76b913c759b9aff3f7834351d7748945db2058330995372dd269566e934ab3f668a91cfc1f9905347db9a429e5653541a55b996535ebaafb73104aa426ab4cb9ac975bab02f83e72a319b97bedfaccb7e68fdfedc0f83c95468a933dbeb40b7232c2993319a15e68d2adcd335fe429e0ecd3399ac2865aa92c902b8cd26773e1c4d3a713769c4d566fcc1992ce60f2532df9b2581500b92f58532274a4a05a371107aa73371705b6cd49f25e91b99634e8b (by decide +kernel))
 (k1 6 9 15 0x2b6fde540cd711a20c4489d0cf6f64a99ed93d32a4d8b7269b7ef060b77cb96294daa39a7168925ec3f5b978a226998f4b148a497654b9c2f03447fc4320660a30cb0bf01a60e179a22725a24d8c00f4305bd7cdea26909105982e4c269353bb577bcaa8b0ac968f55a3ec726dc2f45f5c160fde6934eb3fbc99cd311928dfec7e54270c801c956c5ca5ab2888c7c0da21a6ccd4981699549adc2316d6858a4289b78b845337a666999c2987365562658bfbe7251fcae19a3171605a6d43d0b9ed32c26e4fb50f7daa4caf62f6b8ad26a10245315fd6094ca8f2b14f1609e3c39ed056089cce93548273667368f2bde6e29566372073148a72b1a0244ec54b41536a77b6d99613b1d92ef15e688febf48502548c595605973b5aa787724ed687ae70bdbee6ee4492be26d0c06d7e3c1af378f5243f36f775a1561ce09f0ce6cd212735e9a2dbdc63ff498fcaba57aefcccb42e942bbdea6788a695e6405b276bca74a17e0c32045cd8b7ad79ae5ef0254aa5537db54926e17c9db5fba771cd96d4debb4a6d2201fc5e4d52add5263c9926c421745c160ba901c7d76d542f0cfd78af5aa48f333066a9e1de40fc5e2aeff93c542d6f958b0942f5be579324de2eb7ca6a745a8c13a4097add683755bf4d26a6dd66937e9e13dac73419b8e493529267afe4d0b9da35c73f036d98672fd0cdf5988c0b526aad7e0fbd5299a2f4e15de40e05b409e2d99c64012408936a953e3345aa7bb82a5876d52a7aa68b24df9342e699f3 (by decide +kernel))))))
 (s 135 (s 133 (k1 6 8 15 0x60db0f9578ce5737ba72784b283e1f2f2a333da44e1a2bde8f4043e54622a5fc3c2d12e663454bc3ff89426c114a0db7c4bc412efc092bb62a0ba1068a51338c8013a5576feb39a8a2304a093a5795ca6c31668b09ac34044c0b09ac454726a946ec992ee952bdd9324c47ca84c66a6479fe4c715576e2ba5ea3852ee0dd15361c0c468912f4cb04ca174ac7b71913c254e5485d79546695cac9794d862a6bcd574c9d79e309a0c86a5e1446781b6489c86a374ac99fd6eb7dbd51cd018525343544d00ca9be60e49beef99ad79aa6410d2bcad923b5ab5c80c055e6b22743 (by decide +kernel))
 (s 101 (k1 6 8 14 0x55ef457bf9473c5e8f83e1cd6994232c73b7f03da842ccf6e91319305ee9a56a706f5b16a9b137ea5465cd36931369307b69b508d5f5e50cd4da9b7472416665fac250f61d8d124b27fd64b27a8d36f0d43f46c319a94f3d50cd4a5d3dad8b81aa977c8fd9726aa9dd68dcd545bc347be69b7c6aa8714d0726f5e0e5347556e6475541d668fe95a6e4d870914b934db478126da3c7b64cf296ba28d703fef92f5301af4596e0902e6ba18134da999ad400dc0acf3b574784cf1a1ed09a9cd435685c93148d3e8887b4881de06e91cad37260922e63f1cb53c05352b7af461b6a897bf57dd0ae99ab91eb99aaaf4c047bb4f371afcb95dd3f1aa49bf2fd6a3409cbe7c1b74febdadf6b0c928362d147385c4a8735aace5c884f028c0723 (by decide +kernel))
 (s 121 (k1 6 8 13 0x9365b824722fe311a8582d04857ba1e64dfc464abb1b40732df86aa15eeb09e0d2efe5f470af754588d26a9e87f38e78ba128fb2f1233479bf3cf434accb85a5dc36f1c06c9f3e5ec926614d0f252acbd2b51aa92fc9497e4cda9a955e1f8ca836c650b8f72eec97ac99b27c65485a676fbcd0fd799e7e3ed3c4b5726eaa2771bb7913f1954b34ad26a4dc279b68f4597761a93e1ad409bbc9bf852e178b11aa539e2f87eba5b10923de154f8a18fdf9b50cb949177ee8a4cfd6bbfadd174f95b0d7bf6f227e34ac72f4879ed33f8e9376f1cd3333e59a934a2ad8b (by decide +kernel))
 (k1 6 9 15 0x42cca1e0964ba95d14ba6546f953a9ec5c0d55f3f78931314ca80b85b0956ccd96d1d7283bafe39184d052ee1b543336a69b4bb86d7e5cee3267bf2e9a2134f6857d6665da64e434e5c4263cc99c6d83b376184d6a06d7c8f783b2d91b3339aa3f374919732670c1e407709b6b82693346655d565966e39a241f13e7b524674cb254cce059f2ee9f8d0b2533dd554cb5264a67faa9319b5d9470324a9ea7f3e9f083e33a64b85d8a7168391be7c0274e4dc1314f56141a364a8e2fc7235555a274443c2cb32574d4e5d3971c8092249f74d4d569984551a1ad1f2bba6fce2984d7a0f71ff92a5e6ae41e64b09949774d4c976ab753784da3a8cc9f9933851e6576a22e9d2b23a2c9f0e91250695a2dd723f1b332c9021b47a285b47ba775aad6aeea3dda9e33a60aa783a3342ec6ede75f02276f1afcb958e64fba4522e95bf38a633408a1186a8395662e6bba328941650695bf304a6d418f3266b9d2fccc28581fa47770ba91ddf53d4c0c19250f278095f8cd7960e8ccab62e73e953d12e4d86c9f75a395857a6c46ac72848b25ae6ebdd735c8f5327a8f86b30160e3dd9925ca57243803dd8975b17d9fa220e4b999bf4db341a8563526f9ace9747acd9c846d91dd785b0deb (by decide +kernel)))))
 (s 153 (s 125 (s 138 (k1 6 7 9 0x5af0793c5092e6836672a1b40777b281005a654db225e00e50e25f8708250297c583c4a134af9697396972c36a7dcdf7c86913dc8361b52d86ab5380de8b55a01af859b80859b8a80c19f17c90659002e6830ae1364cb6fbb2f8d0e030490d6184d62fd5094e68366623 (by decide +kernel))
 (k1 6 9 16 0x76a53977da97c4d0a605c64aba540e55cf5c9adddaa7a9c2b0661b6694844c0baad36bad21a6d24ff5696aa94aa54c48cc851a18edfad996fbcae3207e2fd715ca07c012331099ad03f147bcd34b51b2ea70e95b3028450c99a4d4da3c51cd055cbb960cf99d8dd1b7dbc08d11d0c8e89ada67b953fc747918e6af6ced0478c7275c8605f0d26d0ba348535242ed3548379522674daf8cb0d06f4321b75e0e3239badaf068f75832a60366f001350e749bc050ee999bcdd6e25fb6911154b7a70ef2a451ddcd33b546a4067834ad9504126d05ab651cb0d04d723359a783546aab991f330bdc8e59b8e539f138583ecb45066d086917ca3a6fce8b0adebaca6d4dba7a550f96cfacd0eeb65dbe55a78b75f82f136e9eeb6eb6eb6ebaedfd6085e948b97a2d568055b93b10948355aadc125cd281227dbef95e680ebb743cad549b2207b3156e1f4382c86e9eab6eb35b27c201b5644c76e9f74b99a26d4a28f0a869b5952f11a1580d4ed9aef88dc2e876fb6ca6d5eff4de6aa852528d4ba678afdf4f274da97a8e1745314826bf3938297a8edb60b4ebaadaaf09aab330b41833e2c16917fabbc28c341b901c816cb47ba25c10c22e54d29cb9ac9347fbd575bfd1a9132a621961244e8e2183960b4188aa8506f69342f7ac49ace32cb75c6493758cec76dde49bfae337444e8b82f9795f9d87f9819baf04d738b41ba1f87c5b2dde94e5e161340f54e9eda74d998354cc92c1619ed28ff1f57b28afc1bb2f9feb01856caf7ee78b4ad4663 (by decide +kernel)))
 (s 133 (k1 6 9 15 0x1868712fb1eaac1ff5927f53e32a68a97d7760611531272a3dfe24bccb2c996908f12e4d3f86bd24f69b437ac42aaa82d467e1e995341b1b539070ae54f69ea456e908d36c9d560654d59b56aba7aa8f7c6b02493e8c55badaa8f6c79a71ebd488d52e45af751b489432a673789479cdd4c8c226643419d0d57418fd5649bdf87a8d2bc1ea4b2600ad24bfb4fd70a24e0654cd4c0168d39a55b81a5684d52c5f978fd9ac009a58ad4bc129c454aefb6ca952cd140bf56f590ff395ca4cc5419df71dac73da84c54cf89b2ad8ed63df705b15c6de20651bb0d40a6e1549f79cd427590eec32add76d93f7d77419c9eeac5f1284cc949d641bdd604e06c58ad33977cf6b978174d5225ca778350ef59289783e250ee4e36f53d6a4c32ea9cd0e0c0eeb8406b1e000b54c96036eb8492fef909faef3fb419893a1953dc8f77500cb4880ca198d549347a2fac0b11973 (by decide +kernel))
 (s 137 (k1 6 9 16 0x9b4e6d3339b43c546e73493f14d56a9d0f6a745b0d0bff23b78b538a6166f0a730ad862b6ff53f8fa1e17a5baa1eb966e4492d72cdf284681c89d0f13a05bf897e695c66990accd2b2b95cbd8c7f76961b59bbd734361b4d2a649b1db6dfcbc2b37f2fc7391e0e50f862735cc310f666d4c554fcab0a7555561a1166d1284eac3f2e9cee874dabfcc65afbeddd70659a8d66ef36e3e3b449a9f950742fb624a5f0d547ba7196ddf0bc3666ea02e812250ca9ced24fa281ebbf8dd5cb927f1f7f952e1a578311aa7b4df3ee489e7ca706c34586e537b98ae968b63ba6a6ccc1281fba5615c8c66a5149f91ec4dd724a1cfeb0601389bc7148a49bbf32a796c96231c566b4d6a93acf8ad06e63c502e3c14a1775c39ee77287da70f674dca1ed5dbef9408a4a66a5ce529c9a8d93c77ee1349771dfbb25a879a16c9e1812b4da9b54654e8789842b1aea71368f3c1ee74ecae4d8b8cda759c461b5dbfaf86da68a0660a910f22761ab618a4abbd02684d0afe4c79c6549b962e338afdd8b24de2857c57eec5a33ba6eb292262992dd5a9e02b4e6cb52ba2e070b4324dfc5a528a9fd62924f8a6e853d58a499bf39c811a9f292fd46a1654e2b85b75f94ebbf7fc933759641e8454c9366b756a770e6d4fc516ea3992cab8edfbe9539d595d80ac721dc4b8a74e9cd9497f5dc94bb6c90e6e4d2b41b2a5e13486c530adfbc270f2a7797ee4c4dba9e276c2a77db21a55d26856ca95f8e86d36d3e1a9d4746aebbbf790d226d35153bb53b1856190bc3245fcb62e5245e587b41393b960d6dd486a906b704c46f7794de7ef9a6dc7d8f384ca5cbb564efc35139e0d8643 (by decide +kernel))
 (k1 6 9 14 0x2ac3a7250601673489c30873727033da24810b599aa92410ae95482341f8cd6ca42b727235486d15be42cfbf304e9d4f407985f0c559cb9c8c1bae4de16dd70ef03b1b75c9b9772186deda8466e74d92fdc784dcb9ee42b91f96f97ef75c731433ee65bdd12b8720605aa5f913426f77867b909aa7b18f35502a63f38a71b41a6e5cc99d6d96fc58354bf1c8ff3f517d4dfcb53426c34bb89d86c574499f83a68937ba74321f0d0b85cb8126d53a00e26d02d36a9d0071368162db1ce2b93554582d94294773b2e11ee46aa67eda2df19b4cc66d37a181125d2aa2dbe6297e39192793f5d912605d8d8a42c06c50e61cd37fa76006cb75c121a95df6f12d5e3a190f871b608034059743d133789309a448181779d386dc1642262943dd608499731cf16430db074da9b6ef7f584d03e14bbc0e534772624d099685ec5dd47be0fc723f2e9748414f2258de2c73c4034b9c13ecc2a780cb805c2f2ee7e82bd1c2b56a78a91301b7797381e2d777ef353290b4c09b02cad76565b034ad46e4eb239f29ac66f1dab93a6d805c51c254f2e24de2f0ba1e9654d8685f8bc7f977943d4fe285f9b5386c9d1aa7911182aa706e44e2c2b85b39f2cb9816492ef397eed41ccde17f8f86437cc5793d48079edbbe067b55492a3f1856cb5524ce2811ee04e808d5217a9187a5af3 (by decide +kernel)))))
 (s 159 (s 133 (s 92 (k1 6 8 13 0x3db8779a81798cc2699d879b56825f2f849132a64b44b8cdc18c25a5dd6824ca9e24f6e0c66b17124ae578cd2b9678378892e4e01241b81709c1b992fc97278cf36ad32fada5dd680cc49953dcb9726ff3754837e2f5329fbda8485ccc6c324db0d325c91e6824d869910d0a1108f34127c3a5b7fa0d1ed83739bf5e0eb379f1ec0df73f591096af34b2bc678341b8e5afd2d8783413ccb1db5fb91ef0304d66e648c16b3037c2ca9f8cb239dfae47dced7e32cc0c0972470284e51a913d3c19e3e2f564f0792f558a97720734999405d2f8f99c6788bbc819b9785721967c7594af66170a017ca14dcb5fece0745b4d1e41f85c979bf5cc87b6034cfd664cc6681f929cc19f261844cc623 (by decide +kernel))
 (k1 6 9 14 0x228334b8f75e212f46a5ecb64e54c54f9f3324f2a8f06f120cb214621054daf862b778e4cff59a00ca846091ce9fb5a04ad322704ca76b40a12b5e7cbc743bcdc04584ba5fb5e1789438e50e8a0362d822cd0c801508cb998c26c9e9932e3a9304fb825cd1419f7a291392ca99a897fa504a53f2cb73a2ce6a83ef837b264a4bcd9cd29fb7083723878b41a5709022640ba0d93973eba2c73c513646831184d93de6c1177118283088b42a6c302cf6c25cccbd6af7524fd174abcd4984d0245f75c3b799f13558e68b07ef0245f759530506fb90e576ce6828330e0f339a3c1efa8f72735bb926e8b4af564baf0e6fdf25d79158cd0e40de3c0d31833dad92337f9c419b1b429a57d63ccc6e6dbe7f45cd93f7957b78da9c2a0a604e8b11c0f3699f985dd154b99ee9e60254997362d537583384c57e0902ea32b222d72a66b89d049f1f5d162922f891ec4dec08d22649bd4ba47b72914e8db9f17d7b5b27184974c8d8b41e0d1efd775fbb29f3e2d4695b93 (by decide +kernel)))
 (s 125 (k1 6 9 14 0x59c56ee7493b931c9ad52393ae69b7dbc920bf593dadae60590d918b4303797831e69d755b35f08eb90f4adf7eb8487b3136edf55e9417ccd56aac5216d7ce6810e72a5f6b9ae934851f16d066785ee5cba26e99be2b939678b7c723f2c7275d5545bee98085e94a78241dbf6bbe6b54b11a75c8734f9717c73359988dc61d7dbd0b11a814f74c1f0424fdbf7c78ce8785f169b788937db4db0259aad21fd7315ab827e6f372f22571369120bb2c9315c943eebcbdcd570ff74bd36d5e5415a6d93ee999c28e53bc3269a8c242df9f2926bb6a78582ecb24dfad0dd5caf8b3afe3a2eb69ac839a44e1d1cb32ce92970f172be7af084b72c90d7ef65e7a1a97537e9942374b06716158cd83eaa5bda60faa24d927c74704d9e059535cc05caf7218171217c374c525e43529eac00615d4d6be2f0a52ba5537db24d8ad9665cd0b3543daf614575c27cf030a7294c5426a8c0654d56a956ddbd87175b76f6044f4bf5fa5108bf15a499e0aa09ba40b84ddeccd0763 (by decide +kernel))
 (k1 6 8 14 0xb91391e96ef23f972a7b6589b519c8df34c0293f0dd60e2962fecaafed48e86f648f70956070493ece494393f0c954f159a24a8c06f97272715b22480cf6d77e0d7d0f0bd2fc654c124dc5205e954655be4afa3d2b0495375e0c4058ada087f2b9763ca9ed70755b6f879c136927e8fa081140fe1ae4e59a30998ad06e2941aacd148231487119956aaf9a2f6906953f186906c53c3a9a0fc68b0d140c14005a648943adac7faa0f6744852bf52205789f6f43649d0dc995391d56f90a9c97303f176b04c04c87339a2b7e857b17b5d578be588d11a279a7a5ae447a83126e56859aa5e25d09f98a4bb8a40ba8fa70c577e7c3798fcb296fb5a282fd39ca30cecbb5f82e50a6482893fd444e2990cab05bdeaaf37967b58248bd6d52789a3a5f34c87e3e1af3 (by decide +kernel))))
 (s 165 (s 133 (k1 6 9 17 0x86a328815b805fae1fccfd504d1bbdd02e176361a3df0543d0c2d328795a00de49d6d5263fb71b84437c6fdf599a8fe351fc44c86bf755c3c977ace68a921bc4e540b5be0ee57e9a93126a9b26cd0c6f10d12f15f5acccbc4e1e03cef46201ab730a0324886312e26e1ef7f3364a1d15b98178cf860aa4fc98029bf899cd0552713a2d96c977bcc4a7e9c9ed69b47b5c7e2984a394e9f0b0bf58f6e66058906743c1aab93052d173115db80395d6e548df47379912c5751e2d6e397804b45c0b52684e334721b47bac7ba6dbaa1a5c2b2da1ca83acf06927e86f4eb253f0cbd624cb983747362f39aa9f2e29893426c35552f34fa79b1588d3e6960cf690dc6697e0de4d1f0f800cedf6a9b27c38cf3780ab34520165cc468bc40cdb6f55cbc0ba72b75d09e2d72e6582d1bce5e520306e3df15d6663493e63519d97fac79a6dbae85c568777245732e9455b90311b272e21c061b436f970350e5cf49c98f34533f73b91eddc6e29ab6ffeca17b66dccab5261b60e1b44f83a934a61943d159775009cb2e3ccc9ef048e63068b8aa101986d1ef6381dd779bce3352e7b7068a27833465943a6d8bd009f71b1edcac521104a83315a2b44f605c53d5b2bc5e8b4260d4602d21c841b734ad8b (by decide +kernel))
 (s 137 (s 103 (k1 6 9 14 0x3e406b061ac70ed82457024c7ec155ae8289926c862b45e36af28b81827dbb248bdde1c92723852eef9d188d226f34099678845f46b78aee6b0f4b054ffcd1e3362bf345fd6634c6d30b9a8fd214c381b26eb8cda2fbd8153412309a49f4626dd6e49f8afef09aa39485f7347b6c3d2f99c25dc06a8b1bcc2e7a5d6478c0bb8ad15c0b84faf944762b759db6ec6f1f4a29f9a275409e2a8ccb81a6db4b1d05b6e95320913d39de6f16ebcb7e79b6c6b3009f6493fd9f1a0ccb918331553cbba6daa1540a5c8df2d931d53668b7c956092e7035cd17a204d93bec39d3e59a2d17eac8763451cd334cb73c6fca24d86e335205c337a9cac4691349b67a67ef2253309adcf968b84da2fc3da093455ae8ba355aa332f0f637b5cd66fb719d0ab5468cc12c259824bbd8c8964ce6a37acd37527d63b4ca4fcdaa4c09e6d5a2718634c334dc32c3869be9311bd444e06c9e41c986616085d8d61259738500f1f82b2cf947bf2ed183f332f1f50aa9c26d168cf47acc0b (by decide +kernel))
 (k1 6 9 15 0x15709d50eb5c734382cc81aa7cd8d0b51aa1d486d170fdbcdb7d8f3bce832d2b69b5dca6e82cd07263cc96aaa8ebbdadbaa15c93ea54fae6163ceb37459a1c1654cb2e5f9244f52a14925ba92c8eeb6669b495c95cc86a90a6a8f4390876434a694d53e9352c86e8cb2e4c79a5783456af27d4e16eb453eb942d4639d08284d09547cbcaa3b2e2fb8a6b99185f961db6685f10ed1cd325a57e0db3f536352d475ccf6a72c10d53b57463cdba7a4ef374b6ea37078c7c94d4e353d67a361af95e700120c12918260f6372705a6debe08436cfb5996159a90d5249e01024da31f207caf5f74d56a53cd0adb307cd21e660565ca9972cf46ea97ba8bee542b0583837464b30ce31082b9729e68d3b2fd265dd32acd4abcb72cdc7eebeb7b5aa4b27e464dde5496649b6a3264bc9d9303067295212e308e658175378bed7ad41d8c89f0de6d11cd8262fd7af5cd5519d4f5df234c799aca68016ccd55eb8926fd5b6149e2ddcf0c4bd678f8cd468590d53bcd04a8e1b2f2c17dc53d4e1064f8a39a5730ad46e9e148ecce55528cc93b437551ba81f0009a1665973 (by decide +kernel)))
 (s 125 (k1 6 8 14 0x3aa9c26d1f67526ca8d1ea56384c714d96725cece62b9c644fe49176cb931005aad9cc939ca9721aa8122a5f0a47b355b69b6f9263cd57368168ed705f3355b75c0f4489b5f2a8d26f330b319d3c49d7f0b982a3897cc462fb1e96f3426d8c36a975087dbec86d1f53addd7077140ad86c9ec3686ccdb3dde6f79a03b0858f33da244da85d0b55b2fa9bac1b3399a19d1b902b82fcb35e6fa9d6f644202ed287c0b4a1efcde6f33940bb2e5994f55769c32ddd5416659856832af15d67337a900bda64a856b8bbf3454a12938296644d530c106fa7375981685973e4ea7536fb54d1d32831a6a4c47c3 (by decide +kernel))
 (k1 6 9 15 0x35dafea4373239669b419272721e58a50f14d37727279cc924fcccb205d4da2e67e611f9249d462174de46c904c8e733797302f872b83532e4f672301a3c12609bd338cae1964705534314896701cb391f0c1812dc1bb25894b64b11138429859dc9e97e32a6f95141f3404b4db671eeab75d48a3876b54f03c38c5c0d32744db5cd56e9e76e9056741e6236e82340a59f0c129b5d6b805a0d8b918263347f334cd2e53a2b1a3edc0ba5d2f436b83be75be2b53752e61b7738574d1e8db6fdd0ab55a14e4f72cb41be53a18368b2e7ecd46a8a2a274a2912e73683d32e724e468584d54a9d36a9ec689a651690131703451cf9e8609a159973e342c9649c95004ca7454206b903a002fb205e8bb283759afd6821f05aaa1e3cd439391953aad2697731e943fd39dbea8226d4ad198a4bb90d92c972747ed69b4bbbcd1eec497c002f6aab959a32dc2eb9c2f0302d36d1fb5f9613706be44b99032553c88635ca9d495dce6d96e9be0d8a4b35bc5605b16a9525d2500da0239a7a5af3 (by decide +kernel)))))
 (s 133 (k1 6 9 16 0xedc39cdc3ed32cb172abcaa05f1893949524929eb09b474ee7c801358f7265963e00a52f31957cbcb44ccf178a6ab1263b768d78edc1b178eb3872ae94f591384f1f4206e2549c809a27a2e07295a31393655aeca95bd795a2b2a5ef5b9213092cdd11571143e66892d817dc17cec5a56292bc53e739ac7c5624c56a976cba56995311a54234550848706e962d2bc0d82e952609bafb112b4511d76f2b14a2b1f15f1e1366f8bcc62914d6652eab8c957e0e8c8e36973a2c89816f9f3d1df205b91133dd7c1e826e9da53b8011ddf37cf8dd3a7a37be64ddbcf895158932ca5ec78a72b9514ed644cabacd8262bcad29dc4777dc13d4e272f0114a318a4898a603f7cacab01b945e79093c264b4523df6bd1abc3e79e86991ee7dcb86314977727ccd96aa9736be17070b0b23c3953251edc4ab37a90921c51e0d2b7ac198adbeee9bee0312153a4fb9cd105cc0b725646f090abc8528a93aae060922f0a734bd12a6d1ab1db0a5707c19cd02004a317e365f5c395379b02d7e4341244c14e7e3870b0695bd763 (by decide +kernel))
 (s 137 (k1 6 9 18 0x3509b15dd6997458ed72f2311b8df0be5e3cb934c86c821a6b629993512d84953a38eddac86b0f4b64b50f4ca57092a71b5876fb959043586e9dac3b72cc92c972649726b31dac93a78cc11eea4c18cdba02ef340729e1a54f0b6afc62b87e9f01198d349a679afa528cb525168b858252828923b5c9d0e4795a8d23c033ff26aa4cd60ba2fd480a927f969bc53530e734f9546f8a3f89824eb95146873dadc6f9c0f4391ccd8608d4e747415961e1644cb287ac8051c668b0be554e8592d8487057812b1dad931f8560c9dab2e50d164feb85f2d1793b2cfae16435288309e06c76d1c76d1d84aed36ac5519e3065c1a7cccd66bc809b459acd790134a89545be4d669c8e552e94c2781b2c9ae1309b45d76f2b65155a1addadf35dbc26a5df36594b87084d34da75e463b7c232bb51634fd6a8e98452e9b647ea14e552ed932fc6c34cff9b05b53a2c898160b07fc97755a05cc3ef84d49c2493ed4f524fc53f0bdf96ab94cb81d164b669825084698fd55f9e0da242ca8d58264b917e21da7dd92ccc9546e37526a12b72674c46d1effbe74ae16826dd2e8854f07537ca13ddd078e8b92e4c2b9183315bbc2956b5742c46c9dd2873e6934021466ebacd9000ac87c59a9ae33aa4a4ad1693768a3719a5e140c04953dacd5063b5af21a15b0c89b25a80692d4a6039681700830acab85490c5384cbc5f381003578baa81425675e473b5aa098e802f4221b9384b1c96a4dc5f9f2b98af5e74c2b1535aa395a2d0b2e763 (by decide +kernel))
 (k1 6 9 14 0xc593ce46bc9e73270660c9c0b4da8de4e0926860df0b21a17b1f6ac74370050f73293d0d750af0b7583fac8d8bf2fc654e7315ccfcbcb34c46b17c581f894bc13e70af6b05f3e978b68f9a796bcc170f66eb9f2e17837e2b1e32cb5f979811a89778a7ca84fe7892aeab4460a0a49fbedcb0bba16d5d8e2bf5c2f4aadcae466046da7e09cc12854aa388d0241c8fd486f280e8734f8b3a62b3951432bc5c3e7245e69897c9a385f892a787ce66988da3b9028e6f37f6e85c8c19a285e6781b9befa16994385fe3b1f967cc768962d1fa94be698ad03fce390e7a7e9b5956c5af354ee5469b7d52f526a2c60903d4fe56ae54726ea0953c0be5dacab62e078947162bbf3666eb45d36fb30be54098b2af73a700a74017a0d43b17e351a85ff209a269b41bfb30ad0b1cede83d3cdf17c7437542d554ff2b10314e57da03a650605ce58f14832b37393a7ea44829a0adc995391aa669848be5fd799d8c9335f0936a2f73da03e4674fd79be1eab79bce4eb8172385e6f634268a0dfdbd1353e40df0b9ce1feba39a699f2f087b18567ceab (by decide +kernel)))))))))
 (s 108 (s 141 (s 107 (k1 6 8 14 0x1c8e57987739a34b403d1984de2e275a40d7a92f4808c7f901b85cc727e90a86d2ef86539a935a42f93cf60033e76339aa7a9f52a5e4b3efb58375f7dbfcc16a9650cfbd2b12110f31a4901d0ef38382a8e6eac1335ab56623d2f0b557dbd7c904f958cd33f32a96bcbb785dd44b14a730af5343cc977eeb867b36b6b1e35d81493746c744e36dbf6c27711e9799c3e67e9385d8466392c869304fd3c73bf7c9ea462cf6f9295d689d244a918beda37eaf9297d775876f520a341b499dd7e37db6ff1a0bc8ba4bf2ed75f5689cbda9dad0bce90ad4e17070ba4acc47a331ad36eba02052d36eba0211446b18d98d7a34dbae85ade608cbb77bb2551ad5e65afa1b4de388e6b0db94d34974b69a6305bafcc30d92e564cd1b18d4961b64f24d9f48c5d743a6a0d24dd011e0c0643 (by decide +kernel))
 (s 82 (k1 6 9 13 0x1995ee74b51bf8ef5acfb24b780f3b530bc5a3d359af47c704b686c4dabb535b1ddadd7f1dae50d51bad3d3f21ad09bad28f95e0a57e3384c253259b31d291ff8f22597095a3eef5f90af999afa21f0d79bd3d49a9f0ab71f659af03e2f3b5206b74f48c684d0b34f11250bad4576a6a84f862370e0af439ac4dab35fbfc6262490a1b842427a5cf34c9ae1cd70acb5e0df6b6abe47c3e2bcc799570eb2bddeb94d5efc3c41bade74deb653db871e6cac4f4b11fe55857fe786f4bdd96e999c3c5685ed6982ac868926fe1e6a1843480f3057cf96164109e96c5f65d5c313ecaa7bb98de9dac5e37a1375b1fe2636582e634b5a6555706302e7994d5e1873c1698d2e33d9b19802d8b34d5016363fb2d53f7b9f078fe60bbd0535e7f973cd26930ddbec895989ae43cec66311973 (by decide +kernel))
 (s 142 (k1 6 8 16 0x535403d1215c39c5e297ad7ba240f8be16ee5cf15e2f0a64a1fc4e99a654e17a12967b4aa4bdaf16142e130c55a26b3f15c6f02fc919ee76fdcf13c52a4252f1508a919a25525a244fd9922aec6f5ad62914a162b6eba9afc6243f6b9c98e6a3d629aaf5356f62daed6a6b16d6f5b8d54a91b8a74ba328bed3d725bed465d796fb7a8d43c950f32df6b502b44f6b8f415715bd05321c2db0290a7ad3b9a92b16e096a98e82185639c2f5fe38c4765a247a19a882223f44423e8d0bd2d32440afa92a4ca734c8531190de2f4354a651bad6a94ce90108eb39de8bd565aec6e3b1ec5e2c15ac78d709167de35b95bdeb4e7431b39a7eb1395725973 (by decide +kernel))
 (s 97 (k1 6 8 14 0x2542f87d8dbae15d33d7ed6a719ae35ad72ab8586680533e743636d37823d7e1a118b0fd3e53b7f92155214c8685259c675b8563858cfc98cec36d8ec3fab3e62b3c53f6f7ca9dd58433c2f72f9ce7d3144b1aca9c7b90bd48168d7792ac29ad79925b7bb54e5729c7cfae6b3371fb5c6e53bdacc6e8ee67b7fb986739edd1c57f378f8dd8b93fcf3e32f4c2b71a7b5c684ec7643b2ed60692d2ef8969c4c92d1bf336bb2ed9edbcff3c662952dc6c94268c86b95bc369edbedfdf19e66cba96c92a1190c5234b98261cc29af3 (by decide +kernel))
 (k1 6 9 16 0x1d6ccd5a63ded4b98cddcb130ae32417b88d948e4b48ebc5a13341a471ad1aac134977889ab7b10d72784d621049f4238f07134bbadeb4ec78a136bb4d0ac5441285755b09ab7f774ef67b5b551ed64b53bc2c33d0437562f0c0a41a236214d2ad67cae66a636ce2ced6e989dc6dc783b51bc521b6d4a3f642cda3371a0d7a3e10d79fd6059acf735354265c62c2685735c25ad0b9a9aa132e3173c71a0d11be76f9dae7b1adf1975aafda6c76c4e3324c8615c644388c86d71880af1c65839cc36d3508e7cad1350a38feb8c85080db63bc04df209a15a364ec7e4923d73fadc7638ca88cd8fea32402b106a8d8dd6a33718d605f67b265b1ecb58f71fa9f77573e2dae237520a6b5a8d8bd46e937522357b1d90c2b69a6b616f0adce6b6b6d9f48bbd8ef0b11bd7659a9aff335024264372fccd8d6f5a6a93da435e66af9b0b4d49e26b25f33616f71b13c4fbbe5ef0af8ed7616b51a43b2c2b05ab7e29718984d7ee93409ebfbad6e7b2ed64f355bdc6934bb8535e6232ad5319fbdeb153f6f966c73e71910bce95cf8ccb73e6134894df4f9e6f9d3c4785bed0af67e64abf24e3071916213046589b0d974f9e7eb8b0b2c36c37ccc9783c42955b8caf3467a9bcb2e96e37db4abcc2988c8743 (by decide +kernel))))))
 (s 147 (s 125 (k1 6 9 15 0x10beb624b44a97d9dbc28a4fd649fadd606dab4dd327020a4e64e04a5af371ce5d599e16fb626cdeccea859665d6b98592554bdc73912053566bcc87d97389e1403d568af73ecd53b1aad6db832180d56cb7d24e592ca56a5b9f14bd0808299270b6daa780d9e4960df6bfdb1963c8d99cb54f11ae3350f0a78a56bcc36d77fcb119dbad9085da74ecceeb21cb36da07bed03d49c7b9e3f281614c10559f1fe58596599cb678297e0ea99ad6571c950d01a5ebcc1207b90387e66335880b30a7013560d1f19ab381acdfcbbac87cb4de28a68063f7306efeca5f15ead1754ec6595a330eba266f39a95f2853067b5f8e170f1525bbec77679edd3ddeccc66a1e94bcc864ab43af1953e4819ed7d5d28310f35a9585735b85bde0c962e17e5e21402d56f245917c25eb04a1e0b0f86bcf5648051177c5436d9e85b8ec6d9e0903d99e8eeb21c0d60436999aa17ecb57159ae97b3d99dcec78ab419b23661d72aed87e28a7c9033dad6b (by decide +kernel))
 (s 133 (k1 6 8 13 0x394788bdee713f6819a642b880e6881c66e1f8f75e2e28aed68c5a278e0c9453ce42d5a695a33a505af7ac5681ea7b9c5698c0e0b7820d039548c2988f162e5517a6787aa8c7ad8b86802dc6d5285d1bad715a07b8c155519c96dcf192bad2b5e75b6cb8fb40b65c7eef75f28a58b9542a5717c8da6aa8f3149565996eddf1bad2be1824535dffa61962ea5bd6bccc6bd7ede55e70ae1f680cc7158a76baa70aeb7d4c725e2a11bb8ad96e0514c36d9f7594d15f8175262dc60abc70a9cac298a58f3c0daf41b44f4ac577040346643f5ca23763aa893d711f1de93388ff5f214eeb07430af0b (by decide +kernel))
 (k1 6 9 15 0x5c80262a9d72ad5714ab118a6eb833c7eb8dc5fbe7f51e7838cede3dc2b5acb315f2baad0af2d56c28de46f95bc13390d598259520adf3600eb4090d99f97e3f50bd6f55b08f70ae4755a16295a5a077aa0a56f20cdd199ad57856f14c90868ce15bd698a5683bc8f73ea43546b7aa8a5a82b70ac7b1335b6524c86ccff2a4ab7c85295cb3c54eb5ccd4a11c8e298f3149705314e173b175bc19e2a746ef9738335bc52d3552e74aeb990ecbe55a62931af4fe6b1e959ad9678a05f192fb5e2a35af94d68545319bc311c8cab2cb33b36b236bde98a6c852ccc8e6a143af8a2391aad3a765ebb11ab55ac59ae9d4337b20ad6bca62966e4735da96f2305ebb5eab58b84856b5f97d95cad7a262962619a2ec45aecc5acb9b0deba1a97be4e6a3793c0f90aa8dc86ccf968f63deb44b863cb98f314b172481ec7a576371329e240afcc65a099fa8aa3cd2b21f0fa6aa8f365a070219e4b84a13a849cbc89c270c7990d99f8df2f9b5dbe5cef58344919c3b1b8c97d90198e468a24c7cab42029f2c2b36d76acf17a2b6d76f425a330e68c9e1b52f24a37b0cf98ad8b718161b466e5fc79aadae6d5ca8ade0b63f01a252b2ad929892673e1bed962d39d48094ac56b9c0bce316432ad5373f05af161af148b5db132cad249121b406436670a370ee1b6d7f8807af8bbd5caefb6d763cc87c344dad8e33c9f081dc7237ce571eee73005aa8575a460732e60bd76bdf21cc56b2e6f5b0d798227c38227eab2c133956f933e04af8e4705070764b4044fd992cab651dfa640233655afa4d2be3ad60b2782b8fb3d94e76785e3d9c0a4b5acb9cf3 (by decide +kernel))))
 (s 153 (s 142 (k1 6 8 15 0x1f334d5d4feda3dc5ffe4d556bbac538c7285c073cdd6ea967275c1bad09cf3f2df3c4f9e3cf78ad144cf3061543aac7347b01469aa7b1c7f763658b924f88ba62a1cf87f90adeb93a22b679f923558ff572b944df6d871b62be18aa9e89d1b16f5ad60b1c934356eeb1b5c6f992f44f30679e5aaf2a7313c95289c066b4c7353464b77d53cb14ad6f590c5267c4dbaa075e4eb485d39d793c96ccd55f8d4eca1017a715c922079b0c3baadc5f8efd56c533dacc60a7e25580716aa231e7234512b46582b484d544e3cc87c35e6aaaa274ad1558ac27c90d2bc1e294c590d1591c2da4073c628ae36e146db7fc8d2b4271923d9e6b430adcb44b204bcf193814f3c5c562ea913fd6248ad173d16eb48b83286e5973 (by decide +kernel))
 (s 107 (k1 6 7 12 0xa469f4a792dd6e345264dc0f05a0246a357bc6d523e61cd521c5ee0b54f2e2deb4d1984d52e7dc36b093ad04dba3e603b57bcf8b4ec688a6f76d5f16b574479f8d0f14a8d0adeb1513bde8a16b59274f1cd8d73c798df2e1ce867cf0b (by decide +kernel))
 (s 137 (k1 6 7 11 0x72971d6ef70c5a3d5a96a6470aeb384c48a77005cc968fee562c96b574a23856aa27c3d171973b2eb9ea4f85345456d97c3a9b1952d8b2e2d60ce9496ad71d86a9c4ff28f21aa3d2d86ff28faca8d82d6c5ad38572e721438c91710f5d86d358e3fb35d175ff244c72f5d8ea58a8d0547f623e18ad9f414fc54f0661c753e78d9e9585723 (by decide +kernel))
 (k1 6 9 17 0x1d5cf1bc4b8d367126ea272eee7cf0f8db4f94cfeb09b65dcf41a14c3dcf4ace6e1e7c5a9e684cd27c61f0d73f964fc32cd8673d2fd2d961fbd099267986d619f3f196578a7704b62f21ba5d355fc1c80a6eb641657863f73a33fdabc21967ef73cf814c2685086573da15dd690e2bc0de56cabc7cc9c96af371ba6ab480a689674ea5b9d9578432cfde14f2bc40bb075ae70a0178ca8f2b44b214cb2c95e6e3faf168fc409b0c5a3e3204e32a3caf3f637b358cb8b2c079c4809f39a893cacd6b8e9aad9ad56ae5972026b25c64179fd76ce3240d6e364b6b9ba6bbd96b47cd87e29cf234579eb32664adb40be5325a6b3cdb6a1325a13679fd74cdb69f28b2593c36e9dc67dd8634c269f7c496e0c55cf239e76b7bbd5010a61d681ccfbe22942715445cdcbb1817d90eff991965199a54f2eebc24df724f8d7234454fbe7a9f1897cb4a6e514dcaea6234672371926fb885ee1dc29d2a941373e3e3c721ccfbae41b87046933eb16ab789bee0cd19b9785a355b191f1ff6c5fe353c7fed908cef9b96cb0b870ae79fb642e78f24d3302bed926e76e9f75e33e74a493ee4924d33e1926d194a235e643a1e28f7c3e2be9f0a0575da68f399a643c25db4db1df911d73a5c471d6bc51e06d6ae8f1144335d56d96e1e0ce29b0d8ae3cf1e9765ea40f65be7e3c3814c36c57d3c5477ed362992a17103cf86435e708fe33fc6805c85399ae37afdb4cbe1e30b8c749f1d4b11a6b434f3a6ab19a67adc69c3e2f1e3ae5cedb487e3d1a13a5d4e8c8e4919b55ae45f70c29ee6c71ec36af52dc615c8d0b (by decide +kernel)))))
 (s 159 (s 138 (k1 6 7 12 0x173e439d2fd64e8555a354679c8e7cfa7ff3a2c1f3a169ea9e2caa940f2e604d84f385f0c703926798856c00b8ca648965a178bf3419a525dd3333e7b95a04d6181e0bacd639f729a05fb225d865cc0bc52ee8b77bee24e261368bd1a07121776198dcb (by decide +kernel))
 (s 132 (k1 6 9 16 0x52cf75e4661849219f35c808669c4556b354f738214e141789e2587444372c95cfc5d56ddfc5e9695cb71850878aa9a66b21ce4d409ba5c614e199a59496d56eb72992dbbd191581325a0abce86db78e493e6c301986dd2f9939a4c62abcdb6b6d8c99dcbb2db680c476c99ee0ae5af09777cdf347ed59e8a7345ca87e325a0a59b0dd14f3e55e624c157885ea7d6ab3e333c429c5c0685786719300325a0ae590fb24a4325a47155af755452dc6f95ae2a630a64b76b2ad98d0ae5915b2d8adaae438552dd6a337182a9e8c5a73934c5e04d95084764ab6a5436da5dd860312cc364cfd579eadb519e97c0176aab35c0bde794a7cc96d564b679a7f025b55d76e99ea57bcf2abd74a0b81f355abcf5d2f812a95575dbd4ed725b74fd4f8a5b6d2e64cc4b152eeab74b5ee134cf3cdb6ea5999f392c699a4b86b4f9da579f65b6d516579b8d19bada58bcf9bad72c866ae79f0299659875c93a59f7daf2b (by decide +kernel))
 (k1 6 9 16 0x14f478ccd3fd56f0591d560dd733f1e4eb368bd119eebf910c721de8e858904df7c493e24cb3789c1dc331d0dbee0a49f46093a3933b6eed1578bf1e973ce1689d6fd3e16a9e99146791c2dd3c398274fe0435e64963927c607a51cd333522e5ce2a512654491a10d0e113a6769f5bedc1324dd0db3f0fe3fc743060849f5a35dced62370fdae2ecb5caf342f53fc0ee495cf10561378893fe28785da486b953ad17325ed6cccf98af1e4b473a5d0c551a1877da8262375b84df00048c3e54408a2cb09af414b8ee92849e261f5055c5744436ab1664b4407a9e5d3c99910874331b96ab4133c9eab8db47d3f811e95c51e1738adf2d20198e473cc164f0a07755a2ba9a670b62b31c8c46f1c86bcc57ce07c53259e1c15f382127cd78fe3a1d291d7ba17eb85eb856fbbcb5f0df6a6685f85c16cccf990d82ec703f2f2b001c25598cb32c3511c1373275e78c7327474f2198e86e5f33 (by decide +kernel))))
 (s 165 (s 132 (k1 6 9 15 0x172b7e241fddbb4dd689d2ed1f344c86e5ba446e96b34975984d6af873cfd74fbaf5a19edd6e3782bfcb9e959f3b5dbf956f0a64b426e9f134c3f9587b09bc7621a763bd4a2b5ea5185ceb9b8f46db1cf3e3d2aa22bbda7fb689eaf1e7990ecb5cd9c28078da698bd4b5cd4d53e79baa959674f49335786dd52cdcf772d19b8e46095249e4a4bc36221bde6b748f9b330da8a7309a24d981347bb06602d11fd6882d2e634c1905dfd4ea5abd4eb351a33ac82dd182dda629463df44c861341688c16b97eb7984315b04f5bccc36b1e9915e5d5297ab477e2583970f234617bf69e9166f944fb2d19b8d79ae4969561b688e59cd6666909aeb6eb7b4a2cd284ce6a8d8b7cdf3f32597755af48dd79ae4280b519d872d86b4ea6d9357f2e53af2735ba582d792eb3baf396bf46a7eb967c39e7cb75e4eb9accb45af6fa155f2c5753d1955caa7d53cb474b5e74ac28932940d6646fcb75c8c53add2f5e715b9663 (by decide +kernel))
 (s 138 (k1 6 9 15 0xb4f819da654e952f5223d4bde5cc169872c26d15a89c52a5971c809d0ddacd2c309b45a91382d52cb8e404d7214846971ed60b5cf61dbec6f60a7c9e764b2e3d2aa3d64b50b6acd6a9fa9b5026c0460ae5aad2e60b54fd488c169730572edf66b749392acb85344634c16a112d666d582b3096a169374b15a33119bd775bce60b64e0b56982d72a234b0cc64b59982d7203a104d7bcf8ccf59aad3efa933b97d9aafa4f5b56ab4fb8a81e0bea4c6e59ad162b9ecf6601355ab4dac2683761bd775bf5abcf8136a9a4f582bd396b9d488c1697305a61cb03d84d14d17a913a9171c80990d2ada29396d60b5cf618def14fb82b962a145a38000ddeb6aec76d4c569a4f84b40704c96c842e967bd53918c96b335c8cd3e65c55a473e553461a74b7ac4b74bd14d7bc86908ed2cdeb2cc5a2def597325be7c55a3d62b48e6372eeb (by decide +kernel))
 (k1 6 9 15 0x2ad55a159d07ba4d31c35bc164769e1ea624685d5ec9a06793ed46d0399e4f3959a6321f0fc81baf89a2f75e99c6d8acce5370fc64649d114a1c22643a1e973ced2899c36a8667a5af39cc5fa356874c3bb6da3bad42cd70999f965943e5b973867cc86a5e8df5343152a44a26c76245a50c3bed41355c3c836d0a618b5367bd0d85bec5285d12958972a85a2715c8cc6e592d66f8792d5ae292e057453bc96bcc39e2ed71b7f255b25c58f8ac5229be655b52c66ae6cfa0e3866291481305d1d65c725d2b5fa963fc7094e35301c8d14a75a87aade7d550b667ead3686cdf69b568a378aeabb5e48cde418baf86692a9481dc4313239be512793bd4ea6ebaa4b346316437adb691e8edb5ce4b6eb6da85d4257ab3dc8ee286b97492edcf693e10d0b5cbd7239cb9c16b9e460b426f2b16f78530e6aa84435e643486ed699d4b567dc86ccd126901aad5e74e4e0b62a4e297bc39af33490f18c956e9bb6d21b6d239a6ef91c9659855084a66db62b35a180f4b31f33 (by decide +kernel))))
 (s 138 (k1 6 7 13 0x2d33ded2b92e2ade67f952827159f36db17ed49cf9558ad09b1798c569f705fbcaa2f2e605b97eab5d2f54ade535cfb7c8f888859e3c7f6594bd3225f329388f199d334ce7c627dd76546b33da7d99074dab55a05ca6ed6d5d810d2271923e128db3dc7c5964188c2ac2bc72805d52e545aa716f99d1865cdeb (by decide +kernel))
 (s 132 (k1 6 9 13 0x1b6f9e135eb5cb9f6aab2caf349b6f964b54faaed69d7c5a5cdeb12f52bdcb21c3ae7cc96cf2ab7c9777ae4b34971d3e4bcdd27ccd3277382d5a68cc56a7343292579b8c861351841ef3e22e5853d4cf77a35a7cf6bcac928c302b6ef860280c5691ed35577a96e33499f0480a655b75accc647cdfd6ab2cb31198ab9f1798e4b74ed0ad3184dbbdcfb4a582dc643968cd460be7d3dd6f96f97acd6af73e7aa31eb14c5246df55c9634dd395dd3159a64ee734ad34660b5f2e5be6ab0a62b6ab5a728f9a1a0d8acb3643d496679bd7ad66e75cf9ed795e06c93ebc7c51f3f513e7bdd7f1a5964072d77466e77cd92d24053456fdaf1314437ac1138ad93b9d4b5cc9cf9c5d561362f5a0214c94481b406618533cfaeef104314f9de8b224c121358661b5caf730074ca2c4d08438644d2ee6356c8d19fd65953cb28cf2b71b975db (by decide +kernel))
 (k1 6 9 15 0x396af678a5999af968924f897420ef89d1a43bb512e59b319291369e3f29e70c9e1e2cebb0d61e5af33566e17c6d8dad5df156c9e5ce2b9cb30e988d3afc5927cfd9a1a17967cd136ffa3f912dbae1cfd38aa7d25d3c5a3913d2f527c66fb5d56992cf163993d87c286abcf59b2d6a08fcaf74ae32bdd9327118e40f25274ace9e3325a6b2dd7ba16735999a88d5e7b4c96af710c0e9b56335c49e148615e28773ee5cdeb2cf910de2c9688654ae86aa99b5b79ffac192bcf913e512e555db8ae4eca1b704f315ac5e971b44ec78a038e40f43fbca8b998d06886bcb8f5b966b474204d68f77b31dd7d3e7b88d93f9692f3d50a6d226162f0198e4f55ce5886b50f5e66b48e87c8f521df930dcc7f0ad4c87b584cccf9964b2c096b338caf7da6d59642b25a5cdebe5656251b02c9652ff1d0c16bd8f192ee237ad06a11284bfac9e55c284d7a6180ff3740713e46c96a0c37e40e279130650cc6e5f33 (by decide +kernel)))))))))
 (s 96 (s 138 (s 82 (s 133 (k1 6 7 11 0x935e913e75984973849f329dd274f2e31e3cc2684d02e152daf655392d6ae79b28f7d4b2c56d588c1688daae2cd2d66e05a17362d89acdd2ea7858b62fc93bf1ba738449953840bc365acd53d91ae0eb9d270a0954653e60ccc69d2cd5670e0c72c5e198dd66e93f2cc615e274f3e1aee607a7b164349698c0a7992f61223ff1acd821ac2ba48f20e40d6abe1654e769b204ed02cb9a13 (by decide +kernel))
 (k1 6 9 16 0x2a2ffb4b5109c2440f3e396488c7d2d46b3384c2fccd479a2d8a06d50d4ca365ccb2cdc52fc864e3ccb9d561b726c9c79f1d1d2c56b33f1a1e6ba41bc36b1113b5e3da9b3e2c8686d62e557205a8cb9ccd73d673394e4ec5d660bc242e3378a4e04a3aae10553c9c80d629502951c59ac81af4986d93913f1953ccf1c724168c376a37be44f1bd6f0db4ce3d2e536516605973519645b91156a17d2705c3e7c3829245bc8cd884d66dc65bc6f8220d02cb9da56883330529df7891999441b59ca70a9e8b7874cfc7a5b573cc55ab889244b2ad2d3875194d5a3165cc0b8499e0fd93154f72136abf54f0bd2f33c799bc58b80b9a8e08268ac56c5f02d1ab5ae6682c135457a4888dc1ad199c355ab4ecb318bb51bd6bc17c590ceb458e8a0d72b7e2ade55be3c542f55b83d275953c0fa5b7df5cf1724b597351dae97c4a10517319b545a119130bc5350bf4998d227059aaa566e931af2691f8bd5b274ee44c54e8b9b168acdc2956e1c599b2739402e8141a88428a7d92cb101299a819b2741f8c79f6429f99a8110211ab336a6ca9342989ad19875d4de3bd717fc9d130a7019bd7b26b96276a0dd69b0dab7ad14452d2e68a35da957d944799c39730da0c5a06d0260cc36d37498cc511ff3c2d66acdf1eaad6b37ceb455bc7e82ab5d6d81ab5956c5749f16336aff20e226994912f08b5973519a81e6ab58cdec90fb247d27c598d4211382db684db0f8ad02d86837eb157acb2b442c736921db3355ab4c10cf754b0da98ab572efc95248f83118af9553b275ad635d0db6faadc023b4aa7b9d50b2831ad155bf67878ce2fc6d59f3 (by decide +kernel)))
 (s 107 (k1 6 8 14 0xd25a741cd6ab25d8f8b7828136da05c6f1067055bd06b5f047dc0b053e4f28b049d65db21c33c4d25b987705a4b732ec433564c572a634e01392c122d8c7250bad6295bc53c9fe7459d176e1309c4ff3a2c96a13653adb9927a86413446bd66a75b1749c391f13c4e49ab026b4e93445dea90026937aa84f8d0f0c97726efdfc6890085dd0b24977c9251bc1c260b7ac069475af82f01f341a51fc3e971bc069b73e3571344bdf67489712cb9cf35ad46091af1a5cc26cdfe2798244ef7f11d647873337d9287af56d9289e7231cd65fb9732c85f592e6239be525df4e356a0d542720b3e683 (by decide +kernel))
 (s 97 (k1 6 9 15 0x495aeb7f648677ba7b277c576a9355b966b2b55a6758e7cb8a66590db3e12b7ad31591d25b6cb32ca96d7daf1684ed2fdc5ba3697e7e33a32f72b5daf1049102cea879f0d16d24b26ddab52fb247c466a8e46359af656be2fb244ca99a9b7f3c2b5e41b188599aa17623afb247e2f9277ad72260b0dca6e1e9cc47a58e58f64b56cb5af1daa7daad7c2d8b54a90a9b345a437ab53d8bd5a67b578fb31de64ebb247f1b3ec892d46b88098e71263b4e6c5d644fed5e53ecb5e55da9e675859ec91311c3b9a67902a2bdcd69b56f4debec9171a36d11f1db6f1d598cc86c3d9c2cab78cf38b4270c20cecb8cd53c8e12efb71c68135a6d59f3b5c20a06d71ba6d7ab74c1ef37a9aadc24f9a8e96e9f0c21a14c76b1ee305b47e1e7c0cb9c0b05b639194bc5c16f560cd6b51d961b61bc4d92ea31584c374228dc7230da2a24140dac30b4e61b61986d6bcc9c76b45e493cabf468f706e4de78541676af5a8cd986d1db54f4c5990ede2e2ddab54977d6fb5c2eb24b48ff0cc09a8d69973 (by decide +kernel))
 (s 122 (k1 6 8 13 0x3db25c3b8acde7b649e16c9338175bf940b977c49ca47be8ad6676e7259a62f3a33d94336584e1e096f2ed84d062df87e4e65c986630276bb972ed4b9c9325a743a2efadeb34abe160b25f7385b960b56f2e76584d19ae584d7261acdc3ff6c932a624d4749b219c54d9d97279223149735af93f7ade89d729fae59d73c39b0cbb749424244f29c4f91039ad30db9e29f1e98ec41b58ec4e59a6d41bb165cc401334a23cc685cfaf4906f85a2d6aada15dcb2c927e46ad66c2e729e2f0962e14c4789bada3b4dbd130cad7091190d7bce8b9865cb2ad90d639139269cc168a6d54ec5a4b5d8edc2e14a62aac6b21a434eb63c3579532e68b40bc8d6592db9ba7ebc930221a25e46f2933c25930dad5849cc19b96036b2e4d7b0d97e877e9c3ac46e3 (by decide +kernel))
 (k1 6 9 16 0xb553c68abd2c3c75ae9646391cf8f4b9e61953f66c710ea9a7b961348f20bbe87b50275177c2925a2f5e43649a2957c09b8cd2c5d16d30b99a58bb16592a6a304f2586b370f51f24d2c5a50135a78b920d3e754eca0d49bd78e7e9ad365ac7bef091ecc79acd9e978a675a39785e2cb78869af63b10841c8c546b8815ebcc378784d1205017c263a8e1c498ef968d7d9e2e92a16b97362cb2b482fb3c441bf5a8dc9375396764b6e11653d86d5ad69cdebe4e031a4d9940bb2c332edc968006b2c3721a00a61904870fbbe70e1dd48b981324cd667ce7cd07b944e1c6b44947f0e5cd6b51c2c95004e18e301ab481c06d6a73c6856930068d745ebb5933eeb463c588538dd142b02ea3627c96ee5d98e197bd6f62c3697763dc6b4c36b9c16f10d0841c8d39d299e53830ca9ef780d72d6991c168deb5d654f9e21e47d926ec016b1183972950a7b915394e670f2188a39e65cc498176a5931de2594188fb347e10648553d3e1f3fd137dce1c599f372dc69a409b1eb5c2689fc4db4bbad6a30a36d2efd5c4a7249d5d74bbb96c5b8f14fbb9e210605b6d627381e8b37c14f754f171ceb219254e178a4b9f660b0b1547c33be954f053cd6b85ce55e468acb6ac38cff3c2c36a1d17068a239ad1596e1d86cb8c7184dc18c0a926d367b8501351828648b6814f43569c167cc6b650231e33453d798fc323597116917eff167e92a5f16b5a8c13c95ac26b7309a04d8f5a70c970a76b218f719a44277e64324bcda3a356b90cf94580d5a00d4e754c32a7b2f0409fa2735af0bc5622af8de2972cb38423352e6837aecb (by decide +kernel))))))
 (s 135 (s 118 (k1 6 9 15 0x59e3da89fa588d007788d53ecaa680e79e27829f4ac401ad7ca0dc4bd5395f202c368386e598c2689f733cea9d363ba4e9f638c68371ba127b9ab977cc97fcae7c241869dcd372e661bd5315930fd332273cc499a6e897ae48ba774a9efa5b6d53cd52f72f87e3a18e436d8fd9363f118e74fe023c6758e4bb897a533fce23c616910186a23bbe70b489aa0cfc60350e24d2b72e06ca85dcf555a5581ab59739e635825abf9c1bc260e0de93e4db683753ee835c342749c4cf385c037c41b98ed4fa48d1b6cde0cf4684d72acca79c79e974aadfce3bd53f8e39ba6759978926fb97ef1b41220799331674ad423ae7e3ba1395d3b94ed093ccb9a17cba796f6bcba36aba65cb5acbd74a7e60971a97837ce0a8bccf099ae11194973fa68ccd68b45a4de6e92aa35ba48f3ba76bc5e9bce547d58254f4102570913b127352df3a253c1eba1173959bc46d37af4a148f3b3d9285a2f5d39a963db056f33a311c491cb9d170c01ee940971a9661b26659a3b025e2e136861353b8f7618c6c26d56334efe3a354d2b074983a779ac699ad1d009d8b26b14536a7a47b9777a13752651eef4bae8ce1b0c6b6507f99df89ac88d2a868344bcaa7300c34044deb (by decide +kernel))
 (s 78 (k1 6 9 16 0x16abaada0aa039182b85aed4164a1e7463b52e06f2db1dd2da265cff255d29cb818264e09c2eab67ba972741aa673230a6b9d0e0001e5df134012e742d99234664bc75bcc78f0621da03554072cdab45c78b8528be948d56b16a5d297319a97b970394c9d694f55b27466b9962de63c6d4c72974af91665cc46b97031edda82daed3b5ba7a3fce17a204b374665cc1603961903e0eb48a07f2b31f9991281ee391a9661b267197007977d49700faa2f3fc82b44661404b8db681ecc5cbd68391a26954b33ad7f92e392e64eb962d66b9744cb2a474e060b55d72e743d7264f58cd43b3391ae56b34e25dc46b9744d56ce4c7674e063dbc40f2ee8a07d517982e01beeb3341c8d72675af12ee2931fa9f8973fcb9744c52638e9c0cc360cc120b566f0d798ed03871181454e57a253dc6ab507238dbc1d284e306abf2cf7e198d6b19b14a2ee7b13301fae136ff1314b7bd8629309c02ee3f34cfcd1706629d6724c06e972e00ca9c0c6b (by decide +kernel))
 (k1 6 9 15 0x2285126b7008a68cda1c335592e92839cce6099281689a1d8fd5739e1330c344942c82990c669df0dd38336930dc86259819bc5df88785305b75dc261409abdd8e7425a0e07996084e3e267b973ec91e8f998195354977454bc26cf1280bb2d51c89e83d592c294321d26809c76a776186d10aa25d2b41c0e6b72d86838a736230e06a1d99b906d42f12e703e725ce72e7e192d67461741b339e72a9deb347a110becd0ca9aad429cff304ab838374685a139534c379234c37c26b421d0cd2073489e0792d13395a63b4ebdaad30190c7ba25249c81b0c46df758e94e58adb653f4e1415e6f84deb418f39cd1e15d12140da87b33464305a75c697db4e136012cf7666f584c28839ae472b2414f4e1702ec378877a1086aa8426e4423ad331a4dca3e4785a1dd7bae60604c29a17091ec340621e15e4986d26e3401a0dc49cae5109092ae5926745cadd206c1d4be23ad0b719a466d0c72495e72a0dc88e5893e5a6b43b211a320b2f5c0d839d6ccd0665dad2bd15086c941b75c8ff542a6e781a37a7381c2d83d2af399b036064a3dfa9bd6e594c76a969c7691d69c902dacfa938ed53805aab485b9ca694d348935a6534bbf8cd1ce5c643e2789a6cf6610c09d160b4ceb782d9499ea34a9a16b930fb5e4dc68ccc8675dcd9ce92275395c87e94ef037ac798301ef6268921e94ef032a6c3ccd664f0981caf0d93c0066c4deb29b2abc7a12665ae70840e999a0d8b (by decide +kernel))))
 (s 141 (s 118 (k1 6 9 19 0xabd28d53f6bb11d1ef5ac12aee5b26738cc560e01ab058b063221b427a5fa53bd0dfae4b8cd524e35e8461ea4b89dc470719ad7a118f596bf1823a184d09b8db21fc23c42e5cdcb5761b09a54c6603626134691b9f257ce84292e0ded584ce483001804bbb1d8ed7a2108be29b1df8c95490bd5a020576d1f3933d66884db1da2858d3b553a306692ad2310be27336a903b4adf59faa00febd2c46837fa2af8df1dc80d09b96090db75c6fae68365284ec764309ac953d6f62cd4d4e9b1573951aec4637aecb152afadf4cf4d7775b8d1eb34901aecb359e04d7a353e41ba1361d0f32a7bde7cb1ad3407eb455d31a968cd2c9691fc6af7e54a6e4342ed46f14acd7a631b14d564bfde87a56b2a669aa3e56b066035a66a7df851d0689ca903edba790a39a89e12a703a5a3ea65bad15781d8ec976b34c01e1a1d289e07f5be56ba835b2cd2db486031db031ae66dd702e034a9ad750f9d3d6885966b334a9b100e1c446095381bd783 (by decide +kernel))
 (s 122 (k1 6 8 14 0x5b889d8984d35aa7a16890ee5dc46bcd121dd121b3355b59a3281c2968a44cb813556e1cc729e0bb5fd6e07c192cf15e11e7e7e6df796a5b56ab4b9fd76a6394fc54968b9986d462ce112f9aa7f3369a14207220cb9a21c0d81a65c4dc24d6135461cf165223b2e52a3073986e474707efc0e6891d1c2e1cccb50ccf86a34b9ab44d1739ae44f94c13c432a70bd060cecbcca17118f95a50bed356153cccb7dcf9c3235a8c2b3184da53da3366b2e623c5acb7c615af31da7b5668d70de0b9a51a4bb73e31a61b9f38d15351e0dcb (by decide +kernel))
 (k1 6 9 13 0x43390a67dd559285af30ee0abdf13480ccfa59f2a9c28799ebdcd229c27440867eb5197334d1177466b98ae690709af3448b14e7ccc70824b9853cca9f8f5cd1ef594d5147f03e68302fb2bc86e87805592c4f14b9f92f7ad3a3e739901424b9cad351a336530f82d4621307d6a7acd093d564f51ce5af1065d1753416c31195ce15a724c598d6bd540bc442882cb470b8cd0ac668972553438d78841aa746ccd1347252a4f006aabcdb68df421255d0b5a68ab41bda6e07ae6acb25c3e656ba30161b88e864a39c6e55d69a167b7af2541ad2cba2e0ba52a2cd33ea7858ed6803ccd8e5a50c76fde3b7ef02df2536c7ebce18d7058ed108445b2f334a84f1c6447439adcb460816a1c4f658cdf3a1ca6a1c47430db6414706705bc295c74a14d798e569a16335f688cd692559d168fb79270d99996eb7050d86fa178c360b421169a16f903ef3187c92d40546784e96bdebcccab38faa2d3312cc060b56f3da37f16ca37896e72f44c1a6a4cec97afeb0da6342b1ae8b9ab2d14080146ab347d90cb53478bb0745776e99ede2fb205d46810bb68c00d7ecfb249d1e97992ec4b5cc018d99b1643 (by decide +kernel))))
 (s 147 (k1 6 9 15 0x119805340815d56e8c86db6014df3883e68329ac75bdb6929298d6999fd67936a9d910c56db7cfbe0db6f9f731c9e2b4fb94d7ac1448f6fb38660b2582d25accd08a8b4c8689f741d1705aac1fb3ddd7905c86aa4db95e3a29f3b2d8ede38285741468b109d87f72bc8af09a2fd503ef45a2af033030529f8f194a994d0afb284c8705caa24120a04c29bad1268c874a7c33b2d807cfab2d78839adcb3da8415424d66793ff6853d38ad53ed253587836c350e28c603468f15aa7c0bcf8513bb0e725442689e6f025729b1d13458f371a29dc96bb759acb0d287bb8cc6f1e8c10f13b8a89fd0935c9663acd90f704cd614d072311a59739530503c081b63f21b965903b9e1923ad3d6c3d54e01dc157a572e56524361e26a4dbb2fcd013ca75dd41ab412d46936c8eab64f9af11531c8c543208102b42397d92a784e2b34ad35357a9688eb4c1684d52dc76af7db076b8e4ba2c950bc9c2f73d791366f463d68362ed6084688d2a73c01caa25abf88059466e3a5b8455bb5d09ef466b5ea86dd181f06d56e07df142f59a472598ec3659078bd53e8b3c1c625852943bd2ad6b971c0db6bd2ad5bf878c9dcb46794c16e177c981664b56f0e0a81cfb98f87393381d06b1dc723fcba7954b71be4abe8340980dcb8ac956956d6db67de4f31a2549c614a2f95cf150af0355abccaba1b436b9facecf6a6cb6417cf3c67cd06a3 (by decide +kernel))
 (s 153 (s 84 (k1 6 6 10 0x63436bf20a4e0305aa4e5040781d8d31f78539caf72ef8282e1301850128891cf9ae098b46aab4c861b60f461865b10ab5f8096af3eb951264b599cd683 (by decide +kernel))
 (s 75 (k1 6 6 10 0x116eb971138755ad78edc1f0e0b5cca4c727e9e5455086301a2c71db95d129dd8744d5b8dd2493e7c107234501a87b8ccb74825eb53c16af38b04af3102fc72a65cd8b (by decide +kernel))
 (s 156 (s 57 (k1 6 8 13 0x4a0a285fecdd6e092e0b29a65a2f1e1364b0dba362f1496dd6d0f35da9665749a978a0e2dcb1381b6a13d1dab82e6a3042f83ccab2c5f2dd385e3b58b4502f5cc1ca973518dec109b03b485ec483259a93e2659251746c5956c9692dda6f9e5c7ded3068bc7a90564bc4c5ca9735184d93da588b8bcc268f0f93c6662901a5c65ba7722e07ec06a10ab6a3c1c976cc93a18f459bed58b2ada2cdf6ac5a2cdf6ac5956e4b25a5c2ce25cd1984d73f562953db69735ad4764c920a9e53a325a6392e9606297bc26a9fe596786e3fc85375bc34f9a0dab (by decide +kernel))
 (k1 6 9 14 0x9556e9701b25f570dbece0bec95602e8b6599789f6e09d26fc62ed4b36ba4d4bc796a0f8bc572f138109a39c8172e6a39502ec38882540bf1105d6d14cf624533d8aeb76580d14e8d574b812eb6037456453a312da2d1f22cba673358f2adeadd2fa14f725c947c150013e2d66b9cb9a8fa9d67400d14e8c4b6034c7e03749e801b95cb9a8ed395e8996a0e94c98a09e575b64b148a662931fe27068f15cbc4b9a8ecb09a134498534dd260d4f894d41996c358b2ade1ec6f6cb40bc674996789c66b3030080949b5141117cbc3de36c95380e93e256756e8c63649e104c7cb2531f8f349c426625ba660ad746e14c4040d5507ecd5557c64ab47ac26f64a98932566725c6719cad68cf18182813128d80c0696641a8dab250399e7339e26014f4638c3303c429e2a7bdf3c7280ab5799f106490a022941e8c92144563f4775b01a29d1d3334b2d43f16f92e6a309b95f1a2c06a0c068ad86e8806a0eeb603453a3a668a63fd232e8df395cb9a8f0f649ac85309a8ac5e8d5402378cc0f158907ecc954f14b968bc5caa30b99242fece0df25cc6f6a3b67d4f13c4aa3809ac7d33459bfb2e18b2adbe5f3a7ba6a58972e32e0b9e25cf7c97321da2aadd1a375ac7ab2ada8c52e7887c973c499ec358b2adb2dae93baf69d252c52e5caa30b9ea74ea78a5cb954617321dbe74975c52e5967494b95461732ada8ed9ca80d60e39c8532cbd77771a70a20dab26661b (by decide +kernel)))
 (k1 6 9 14 0x941436b970598d32dd6e0656572e0b31a658281cd28df46c5986dd682b2b970598d32eb39b50b81f40e6d8bc260b0028eb50735c666f8621c36be4bbf06acd3edd1bc160345f3a288c56f072467a39188d5a11ab423569ab15d965988cc069664f2cf1301c0c28cb209689ea4bcdc6db54f1225adb754f9f9319dbadf19a64e8cd064b696e9b9587ed40f159475787c4198d46ab444e546b3332fb213599a1384d686f7b3306ab50bb1438312663741289f54c1059a78954450a156f56e812e6b7cbd29ee5d902fd94265cd8b45463e4ab6f9d3dd3b4e93f1c2978972e33897197351d930503bad9bc732909e830a3adc0e30453ec7ea01bc4d6982d05a031206d42d99a36acd387e18973c5e105c6504d78b897332d95ce5dd9746c5daa916449a9c1e8dc9d680d81850b9a8cb2ccda7ad53e0c1745d774a96202bd4a9ee4c5aad42f8996db54ec5832e76cd1d1c79be9704166934950b9b173354fb5d18a5cb0428eb5c65ced74e2972c33070a1730cdd874bb964125cd19e24a635add6f5655b51d93a55a3e167e1b8fb94f0f983c4bbc8c96af305808199b57f5933 (by decide +kernel)))))
 (s 159 (k1 6 8 14 0x4b7525cdd6a29173e705ba4cba3d73e58f94f3c51319d3c979c668fd38ed01b25c6491083aad14f9c8c9255fcf15b272ce932271556c58ab579521d58edf1b6dc4f88e16ca50929143906673ced4a9dd36da079399d012dc210f8b8ca9e6a7b973e18657261468a97dd1d6a9ef987fc97761df1f2893350025e2f35a2c96d70c2f2b2a5479891a0ebb72aeb4c20d3bf64c00c56c1d9243e54189325e8af8f944993330d8244f3127c09511a7cd061983b26f824a53e78d062bb0433039511a7cd0661b067ab4161a0d8203d0d924b5af62683227cb875e483127b264f861809aa5b8db69664b0a63b40e1c81bad15a638cd1ecb7c913f561371ba26b75bd782af2bb126e8b21e3f588cf2ce3e4acf883fadcb (by decide +kernel))
 (s 165 (k1 6 9 18 0x1d6bad0ac4b9bd6db4fbdd7526573973c57bd7baad462b4555bb5df9d93d67ce0bc5ef2ee65d160a07d1be5d1974c547b911b6bf1ab03f26af7a05ad5a0c36d70c9123ccd6b56e3e4d5fe58af7d2f970e14f5e8d4b7c81d92a7a31c65ce466b57b8247ba1024a9a9f55c0da20a49b44ccc5493f04ae5ae13ec91e8b2e6444545d1b855ba41e51eb4d1515f9b37519660e2b689c6235069cd4b7ad8b05a8acde79ce4f9da951159bcf30482320681d692aa35af49b6d7ca8d6fd1dd30dac1abca90ead1588cb5bb6d7e69357e3059521d59ab5304cfe3da66b74c899ad52c9ef29a847ccd5fbd51b691ec98d26b32119651bf668fec996abec23cd76a05fb21cc028deb2ca1e7cf10a29d5691e6b9e65cf8769c1e71208dc505000f5891ab2523b865a83b3f9217a73155380ca692de5be7cbc36211df8c12948aeb42f554aef9f2f8c3f70dd79ee9484c9772a940d86a39ad16237879517e4fb30bd96b16830fd8a6cf14a7743906d160513950bd8bd9c570c1c2f651e6c37ae52c732e4a2c1289e684d178f37a5624f59e3070db27255e6834ee0bd921bad41d0ee6947c784b896f8c5214f580cb33dccac859b6685d2849986c3681c2900142ec018650c86eb50644ed6cf1935c6db29a2d200f67aced80903dcaa8ecb8518e0287c2183649f02689d8879af3848f763d178e95f2cf391b2528f863fadcb (by decide +kernel))
 (k1 6 9 14 0xd78f1dbe5f648e135c6f582d2eedb74f7a5e625cc198e5ef8aeeb7c65432cd45579c1745fa496fd72782da3c29e9dd68f783bad3e411173180e1bee5c84c360909aa730d8339cb2da2c69b26fb973eb7192b37abc13747ac16986c46bde493e7699e7699eecb7a9986c1992df385f697abe7f592d25ace82ada325d57e434d0723e1aa799f889254c92442afe5ae78bce49f39d35e6cb5a81b64f2ba4d0b2a165186146a0f8b22556c5c2e7f253ea826df7e0a4e8cc56e0da3118c568dfc1263683b58bf19ad9e030ef5f2c560426d076c5ec58930db45e77a4ee0be195eb01a2e9e4fcabcc49986e146e5dd03290ebb8a50f230c9ac011b12f331a4715a03354198febaedbe4161c55149e0915abccb8e3fcc5f03f5ac4834545a18660e24c9688d4260330da227984649f8a37128192d7a9e20feb0663b508070a40468e0b15c6dece13a2c86eb612c4d0644dcb (by decide +kernel)))))))))
 (s 135 (s 133 (k1 6 9 13 0xfb60baa685d3549d6091da27b04ab8ed62c13412bda6092aa99695a134662a07725279519bed43c1302ea9b8dbef0b40f8a697a37649519c05023d5386bcf56eb83076d1e2b4b94db283018d69914a57d68df2bea837e51215233a2e36a9e29cae95f7a3341816e494817602af5f18032ae8a8a05e2d1ad2ba1c8f1274d46b35951ac1287896da14d548663c4c11f203b0e4c72aa259039b04cd5a8995e704d523988a735e4d9bca7ac7267f782cde44e939580e9334a0405302cb9e371f2503c534bc96124bfce745c96a992b806654d92bddc09f7327b4b644b32d2b02f8e1e1efe34340714d894794ff304c9a033db7dff20a7298f32c81d09f1da6ca6c7d60cd0932e62902e1c0da0314fdf7db2a6c38706acde94cd40e54c7ba05f566f01b0e86cb7ef2ae39ed9bdc17361895fe1f6fd7955df94850011364d52b026e9e6b000cca99d703 (by decide +kernel))
 (s 128 (k1 6 9 16 0x1ad80344a3dd99e259829059b8f31ae29825724c1674406f9b4c72add1a0f4bc60b8f6e09c54744cab84b37c189d3e1025d3d2ec9d19112b357233701a0df4903168a2a5e43d51a662a769000d8b7566ee4e29a28eed4a9faae4d99ea44795d53a962f06080dd3f4ba97eb2dc736a65bdb332d1a57e31e6a94ee3df0faa9dcc98b69b14b5de5d998254f667ae822453b5aa56365be8e5244fc695bf3457aeeb8799a3db1e69de103a57b94115fd536833416301ba5b336a76341bc3e0e9a5e55ea5af31a23c1a34f2bc234f276b6a9de898b01ba0854f4efa5e0c7bc274409dc4967456b848f3c88c244f02774f4b1ccdf33546037a7e921b4c560ebfa54690d46d8f4b148d211e7b40b92c60cf1341e93483666c37ac9541cd99ba3a6603740f7d48172cdb0c558b3205d2f5678ce6d3761e5e22dd4fa5a35d1605c25886fd50a552d5d351aa37498ae9fccc5295a852ed54be8a6f6ac325020d62a5ce068b29b2ea4e12e302d39e2eba5d0bd17f6024bb61b719ca7f9a93860ef5a32af952805c06a1006cd6c3a1daf467f995a23b86225d8a7ef1a61da4b84bfb1bf5da61f3c976c06b151a62b63580d6f4c59aa4a85235d562960f5ccd53a532d6a685c69335b34cd481b740f3c67334885499220f6e86a537a7e301953 (by decide +kernel))
 (s 138 (k1 6 8 15 0x14890deb5895e2a2cce6a53c70709aa783ca5a845e12e62ce12be5528d5c89f8c0654d328a8be366703476a73d498e6b23e678eb580dce2291315aa68b3591f32b59739e6d34a86accd800d4065a295182939522f6b004709639739ac76950ed62d168faa2cd5acc3e8ac089b56992a4d68a55895331b899ad879ccd59b95180aa93b5a3e12c39ac06a032da9d8ec13b4b36f331f39fac2586d4fd5954bb16e40bb579cce6b53f5c4b1f6b398a952685549b53c2d8eee33b58961c258ed4c89dad1fb589625230ec9cb304a8d0afca658440fdf66a80bb61d6dca20c8e9b52bed4a4cec38189799fae61c90709a2a519330c4e674ea8b5a8deb (by decide +kernel))
 (s 103 (k1 6 8 14 0x5acb41bf9d2f01edf593dba5fafd1960b7c4512b02f53f7b8d01a7d4a96e4e5a8cacfdd3667ca07025e799039531c9dec313bd82962a27ed69b6f3e2ff12576d72b91e639dbf33b78f38a6544af9706a9d3801cfd4d26fe98a7f4cf69963dd56ea47bb33e9b0f29bd6431da64943b61254adeb4e60b449d248ec931bdee4d6ba51efe7e5967a71a5ee4baaddd39b9267e1529de99813ada75c184be3dac7bf2e9f6f7e7e9864d0f761bd77923ff9016f977db296e72cdabb52cc94e57aee6a53ebd1f291fc6b2a703 (by decide +kernel))
 (k1 6 9 16 0x257c157aade51a93e3a2e5bcb6a9bf086f5825c052e377aa156bcdd6f9d15ef4ccb75e714d2b4523bdf2a40886a1cceb6664a6a3d80654c14bb8271214f696b44a95224f139dc6b81a07966d547b6b374bd566bd3da64a741cd9990e799a9a80cd6860bdf03b5c1a3b4b9f58161b407b97be0659bcc84d1182d1a63df3284d799a89c12272a1cde8d679b3361a6d95457ad2b952a72accdd698efa83faea927ceb2ad55ef8aeb95efe34aca88b05ce88eccf86ab15d176f826745423e3ea94cabda60bab12bcb7354a3336cb820233ae07194a5e784d568e52f7aca847456b54cb722ea5414695f19726235e7459978c1f733df5bb6dfac0f2eebc7cba7ef738160c57aa74f9306e631da1ce06d35efc5ef4ae78b58b34ca5ebdd36e9eb34e8b961bd6b5d160a5dd547bf1460bcec6f9f3314d99998a01f4987034c928f6fd7f2639e70931c08f3d5522e6c35af86a304f9f4ff583f0cb83de968fa5dacabf56e7ad312805b2f8fd65bb2cae5312e298f7acd676b40d4ed72bd3751a47c5bb4f6b2adebadaf7b2fd7c7adba5d6d7a75b5ef2e72a659afd794996559d69b74f42f991ee5ccf6c1c26b933acf68d26f1ef88177a6f5b0c26954f3b5f5b1f987febd5eb5bcabb5b5ba5f984301c29c6bd086b84e8b33994e76bf5fa913b269402cd48b9dea097bf5993ae03427ab05f4969874347f79e934876920c26bc429e1381953b5a35c00ad67c38e4167c20e4ad37d98d78aeacd2219de0dadc26b9a2c8ef5cf199a93 (by decide +kernel))))))
 (s 147 (s 103 (k1 6 8 14 0x3b25923dfaf55f371ac2890165eb654eeb79d7c329edb7712773cea12bcf82132cd12073c16e1c81d61582878af146b62bc0cb315c7bbd60983be4151915d072372cd6be6fbc53735e6958aea817cae3dc56b535e7037efece2eeb3674661d6944dd6ad3d9be6281aad98ceb2e789318c250bfa86df2f49a5381f641b1c673acb9ae602132b82dbbfa0f68168b7cb9fe3eb155c851c653400b76b0182d6a52f8d39c8ca9be6dbf15c7bbe586f78ad7bd149322a331e70340bb535e6b9a2ff9f668c2531977dda8dc8675b33 (by decide +kernel))
 (s 128 (k1 6 9 16 0xe69cd13ee36e74a59744fb0e4cd6ff775a85fd9ab0298fb71640f6a8b75b298226f758a998e5254654ad4b15338ed5e39399e467b0dae62b75ca60a077055f6b967294a01b79f704e51d586f5c6633479f3e572ea819fa89770d9b638a2ca986d4bd79b530da0735aa3a5c6f4b831e66b4fbb0fd4e8159ad03a921294f16d9d884967d28e32a7e355a693e0178ac968d701a14e8b35a7df6b84b0c47d9305c55a94bce972b81e972bc5256e5a33c50034f488cda55edee149aad91b88134ac029ffb6b2ab7d9d5603102e9598dd6a5e8ceb2e4ac9576351bafa496d8c8360d842659d6ae2029b578ed28d31fb173ec53d8c6888173380c1cbf396b40985305b8de86f0f16b90562374f834ac79c28cacd8edbf75d3ee093eef5ecf6b25a3f8ebf00ac5c9f89ed568ffcebbaf0cd202082bea669b6e348af54236c684cc60344b9ed2cfb0c29cd683 (by decide +kernel))
 (k1 6 9 16 0x6cc1c12bc3e6d98268b8bad70607372cc15495917e13c526d80d14fb8536da7ddb69734ca1cfb970898a9de5dc9774ae70da4b4b89dda9b0cb37f94ee4b4478b514f9d24b9cf3c1dafe4ab89363ad31dab4db4f9a536dbe9c1886676325b83faa12d9ef83f6da135e93df07659b31a219d673df8954667491da1441a2966cfb8277973fca071a4b40988cd4388186ccec60a29f34504ab966cfb98c36af372e6b155bc727dcc703473e0a7cc26cf3c1dd50d4ef75b2c41937fdb937496db3aa00c157935b970963cf0fb85424fba102bdbbad9ac1695069a33c0a5aedb66a0b76bb67458adaac779774dab402927dd3b947c682309b3cf064b678547ae844a61353b95169d8e0b09bcb6c99f733da8001a55fa4d005693989ee29c6619e0d95ef5bdebe248fad5c67067cfb3d9a498c1d8cb9b0db3c42afadf6a55dcd31ad7a5331a0bd3c19f305ab1961f3a75b0f9d032c9830cca1d59f065ce79baaaa8d01966cceb4c4fb70094f181d2b6db1e2d03f035a07b1966cceb42e654f1bee85c28d27df060e32fb8534d3ef8301a0136817c1846e2992d8ec8b33a695f2b094a535119a3f9baca556737d52526d2ef63026ccd4613596daa1310bcfd20bd71184d7af3cf06997c95f3cdd5eb8284c36c0ca9a5344fb8657955929d385e55be976ae9304211362ac65cfd9fa92f77c2229f7dae5993770bf5709e0239ad1729a915b9b07cd128b09897b7d1b434d99a93 (by decide +kernel))))
 (s 141 (s 138 (k1 6 8 16 0x3520709a35c97f63b45ab910689dcd680deb09a2929dc3054cd858fc134dd83d7f583ec2ae20abe4857de555915b83856d8efeb2ac265dc56fdfa5e2fde547ce069d2c3bd7b5f15df74f6d37a25566be2bb1d8b0bb92ef14fb8a60ac7ff7a255973b266309a39d6bdc8b8c309ac5952d30db8cb3722ae7b4cf2a11a254b59f1298ad6aec794fe285de127cd3bb6d2eef40a01ea6125cf14a7f14b1d92ef145253ba51e7e30da141358f29d84da5f18f33e7d7598641e636bb831ebb5759522861c215e2ade9dd8b7af06735f6d1ed59f7f1b0d16a5c3953529c0c56b5e7df83d10d1f272ea34e8b44707f17f730e70ad00bd179e5ad02ea4166a5b2c5f83f445998cb9b33 (by decide +kernel))
 (k1 6 9 17 0x5ff768f9566d9c67b756e134cbc26fb528fb599cf2d4f863a2c26b96c3599c355af7aad46e430505bb5f46e4525ad95985cd8ba5a3c06997a9c3f05274acde6b4dab7e4d2e6c5b2d1ee4ab7869b56f81b942e6c58dec5753192a73ca6ec2974f666a3a55bd49d2b379ac16e9dc8b79718bb2609626529d84d71e186734c98999ab3fcb3725abcd5b86556af0f8ace08fcc16af701d2d16974a8dd4bb2d16b585036ade035c17362d925c2cc0b494b9af339a8108c3439b339adab06673588522920ded314e96ab54bcf304c0d55aa4c837a4ab608ca79e1edd6977a272656629365fbc26b3362ed98a57894fbc76a976232f19534d52ec4ccd5984d9eec4f920c697da2309ac5fb35e6b40dbf795711f8e129bedc22976dbc339a8dd8b666d5a299ec9a2c5384c96e1d66b33527340b314baad32d86b16ab556d5370a5d56996c962f0f637b7c94efbdf2538e9e32a64a9762666acfb2fb44312f3c529bad33d8999b560cf2b2565d3db3c382db33c01a8b2dc128cf46ccccb6c86d46fa7a9bb5b33526ab783d02d5e76b703deb5aad56e8dc2860b9b160b7d6c1c26e1332df3a1c12d0054b9667b5e345aadaac94c26a4db26b2dcb8ccf86ab4c26dead794a545ad728dc285cd8b2668acdc168abdfc382c5678b376f666a4c94bbb3732c1692a71c8b5d65984a9c11d99382e6c58331a63b7eff055047e02cb7952184c061405980b17af772e6b052aefb68be1f79a8eda2deb82d159b89c26b37d1827bbed6117894ccb0dba755bddd39a0206b508bdcf984e1b5a9339acde5bc50196fb7bd64156aad966d4c2e672e6c5913 (by decide +kernel)))
 (s 153 (s 107 (k1 6 7 11 0x1b9d3c9d368f72669b5a969619d793b2d6a1737ae1652e316f942ea4e161c57c5b57ea9ed51a934b5c971725c06613587d79535b2c576034c79af3f4b522cd64b478244bd541a9374e920267dfdb4ebd5e0cd4673416d1fcb506c14b8488cb9633e71b43bd51add6ed5e58254bc25467ce133a90b9cf3 (by decide +kernel))
 (s 57 (k1 6 8 14 0xb494eb4b0f8e156ac5d2ade0b0151584c162fb2a70941e2d933e663b49573e12d6ad5ba359f7ccb7ba18f878b9018409eb75653725ad5966d96d930ae464b496a13be1a748f8693e356acc36b9eb4c5a53c51df8ae9e3cdf6c9e12a30bcf9af385ef63cf1eb965ef05af4118f342023dd86bd61594f699a7626db4dd4695a6d9e41ed5599e29345b5318f1b68557361b6009a8cf9e0c52e782a9cf9e3c9860fb2729a0e792ecc78c8ca9c34dccf0e0e79973 (by decide +kernel))
 (k1 6 9 16 0x6975a947502e4b506e4db9e2f2e0d96d8eb5cb598330da44c13079f71a7735009ca8caf4656e70c72ec69ccd2bca53afadc199a50ba02264b469a25c3ee8ae5d8c07cba473541f36cf2a37d23e3936e66a8116c745c29cb23c38ed5a69ce1c3d0f14fbd2fa4e9c1a8068572301ab4da6b52118929d8ec72aa45c43617af36da736b20cb0a33e78311df8d36d033cd6c9eaf71ae5a562922fe036c9c8bd561b58856b56e59534da295e654d2db6950d262c017a17ccb992ec94280902ea4b1a07c957ed6ce9cdc9a6d45ee6a4b5e40386862a35d46882268b6314ade291a68b95c6489a2b92101d8eb9c653badeaa2a9dd6bbed9cd0167ae70f21f3755be2b06783e4a2e92cf44c5a2a8e140c78a54f61b93a0b4d1e609f479ad52dd5068b4345753aec770a580dd412ea8352dc9c8f92a07f6055e1b12537ac1682837b9b8089c2595cb65227633e6591cd5e95ccb4ae96127cd2be09e65956e8439b74ed5ead7879b753edc5760dcb3edf2b2c8d3966fb5eb494b6aef361cb2a60b436837c3a5206d97bd6b5e316697c8d2c5a8d2c12e31829cd71c8dc6896ba00d12fb16b4ca9aac23bfb2e63c13ccb9893 (by decide +kernel))))
 (s 159 (k1 6 9 17 0xb2de4e0af926e67919ed052e654b5f0fd64e45ce6e3793917d2c152bc9e5bf0fc70910445aa3c7222a85cb19a8259903f2d5695e6a44e1010e93fbd3262cba50d599dcedb3e355b94e59aad061ae5644ba66bedc166b66e5cf873ccb3e5c7215be4b980d9be168f393be549c2d7cc5362d99f2c2599cb793f96f9e55cb3346e398a31c8d56c57c5f1d17a5af31ca652bd9db6d176dbba364afe3cf75ace6a37f6f47929118b5e6f9ba12cd15699f221d18ccd56951d3e52a5e639a52aca9c8eab748adc26d9dbf12d9dae29aadae60dfeb576a2bcedb6d8e6dbfc4dc2931cba7ebecf12db35e24e0ba2f06fac15572309ad50589a3d26a96d7c2448e6d1644f4baab1867b3e7948972cfd7a339be7a22044f150e55cb3ec973e19f3fcdf794a5e24e2f601358f2a604bc564b5b68171e40e8bacdcd1267dd060cc127df0e2addc088169a5026ba6fb8a98b2f8049c57b983ee4f9d168359d8dc6b8dbe6d983f6647c4a2c46d0f727dcb8f5cb254d863b5af3ee83226eb5c8ea0375b2049a6d25fe6d1279b44bf138adb6897e26295e24fe7458294a19657ba0f2b15a1366f6229db08db1797731c668ba54f0fbe0f721c849f34a62a09ba153060282ff341c8c96952f3fadcb (by decide +kernel))
 (s 171 (k1 6 9 15 0x4c8f499dc0124e034cf274a62993ad3f1832722fa582597c77359294fcb9e6096c917f51e2d14f63cc7e3c5b8b6db645c5344e522fb5f33049739245c72c5c8cc674f9549a9c5dae8b65b55b68d6a5723f2d79aa917e51a7ca14e2a3275f99c9db3098242e2ad79738aec67cd569d765d4857458e4441d5685e7cec6c94bca97c42ecb52fc1f289715a97956cb4c7fdb579b2479ac4ad999d365a07a037ffac54e640a2fac83ccab5caf7a21eeccc2b91a8d55aa78f3f5d2e442a703d546fa8f352d469135e6c5d56ab5549bf375e6ca9409b37b334565dad812d60cceb9a93e4daed3b506eeb4899d71caf766057ecf93870a06e44d2e8be504b33c3e28289e409dac2b4dbaca226df6f95aaed0d3221d391dad6a4db274eeccda22b7a6d91fb33a70990cc0acd68be0c559b9d72e7637adb6964a9a50ed6aed37c9382044a7d961e2dbe25684e32c74268d8a29d2bc1e8da3e0f212fdcd1fb941c9ca994f64f8b4cb2a25456c5ee7ca53f7bd573071750e3689e0b519e537cba99ef9f5954565cdcb (by decide +kernel))
 (s 63 (k1 6 8 12 0x1d92efe31295f4b75fa66e742e79e1370e9984af5ad29b0da3e0e5c7521b33e1cf309b17964e9e24a9b21422e77890a1163be19f305939651bf8f4f65ac79d309ac755a3cfcb5e74b95c96d77f22cf0d0619bafe5198a267ef7e7c3a2d142b907e33c7b144f17c7d090abd9966ebaf0c715b974ab7d13492697089a2c3246d9de9dabd761b160ed3ede8f0be1ebd8b5e6ca2052bdc199f3526a4bfb1b53d4af7202953c45334da4043ecbf7966f69bf3666c34cf45b1b3734d861aad55a3cd8b5a68aa7b1eb9966eb7dbd2d13d2f1ea42f152a70da9c8deb (by decide +kernel))
 (s 75 (k1 6 7 13 0x169c397352137cb1da846074e2982dc39d2b980d302accc26e9c94eba0e4735bae330416ca7c5e02d6660b586135d22fb82ae4f3526e942ee95e1d32e196e9ac84da6e04d56fb7a2d268f76630deb62d932cb4aaaaddac1d3881eecc61cb314adfb4d56e5739ac32e6f59648b970a9a25c3e7c3 (by decide +kernel))
 (s 51 (k1 6 8 14 0x34698d6e28d9a01dadd206f2139bd629d206d72dc8db4b989309b547c9e3330daa5f1416f9173e0a32ac769ad9e72d562b5cb25da3078eda6f0c60a371a17cd64a9de9bb718316f5b6d1daa31daa4d36c174a3bf62c4992cd292d24b4e98f3252e70ed354bc62d99eb36da0b45f73374edb4b9f0c55cb09ae41367b897906b3dd9992883572cc7c39adb6b9e4adb66b6da03e1a9374cd59d48e9c1dba6b98ab96ab700861c31e7eb51e1c173340ba70268379144ec6b0d2d789b6abe572d8bfac76c1e7366b14f572911827852fa88d1d2a0e6b81aeb76b5268b6df7e3172cdb6950d2c5ba44565a9a93f552e826bb1913 (by decide +kernel))
 (k1 6 9 16 0xca3c1572f829cd395d829359a17c16134cbe5afc53a0ca3062e332752311cd627bdcb6984dd2d56a979e7959a78e145c82d5a07d2526c9e014aa5ce6b1562c89a24496ee93a63b6792df8f8cc97b219815d0d7bea9c98b34a9016b164b60bc19a67805db6e1d68cc519a5865cec66955aa4d8a0b938701a5cf12c58eed940697305ac5e53e4b130e52ab6a8e149e2970cb55a678f7cae05cb28362f2ba5a1b05a2ca789a93c52e1968ac5913e4e1d9215b6dcaee7973a1b634b3f2309b0c524160db6b33e1d8d4ee24e5c19652f8ce9f94cd25cccb62febc3dbade57ac96d561149a6d25a639e02dc4af0e98becd69f7ae78a6016ed31e769aa5264b71245c1688c96b93ccd82d0bdf9c16ab4866d5e665d16db6a8f98af582d5a173b1ba59bd0d2a77dd56aadd383a4d4b223a47bb930af138b478cdd923c4ad798e4a9f29f33a7695ee7c2e7231575af931cf2fbb2ed3a2f1507cb7df957bf2c8c2b2e456e59a7cfc9be781bd8e7eb2573a0f6fa46903d01bf9a7eb31e28905f723349a67905a90d2a3c1b24abad364917724a66b546ac996fa32217279b33e1d65cbe85bc768aa374e573062d34a6a53ba9f4dd848d14b84199bdf548a2b688ccce80b769d65147bb37d19ad8bf49a967b5011315a5cd79a2e262bb679579b738ad8396c5eb3 (by decide +kernel)))))))))))))))
 (s 107 (s 120 (s 121 (s 143 (s 141 (k1 6 8 14 0x61adbd4d0e8cebbbd5d82a8d3c2fd3e7448d7c1be3d53a694d12c7dd42c13d5bbeb9e0df4d67eef827e341ecdb4f8d745c095aa990cd51dd70911140b98d7e641b79a45ed6f53b2c73d5d39b1633466e56334668bed470ba365f4dd76b42b41c1352dd99e74fb364f1551c921eae792edf8d1a96aa208b0b44917a681e6cbea72993c89b9a533ce53c1e4e988dc2d2879acff852c07b598d928bd8f31c1963c69e658f0a6da34ec4ad39a3436535afcc4f96e34030c8a91759f1a3260342f606386863493e2366f62c21a7cb744581b31a6385234eb36dcfd205e4f63d39fa4f217b17d94aecb6576e2286236ef69d72b9b8de0ce803ea643 (by decide +kernel))
 (k1 6 9 16 0xa5b40fb592916a6fb6db44775f0561a073ce8f6b96764c944e47470f5a12917b5e732491124cbc73055c81db68e7a98e60bd1ed72cfd7d4abf59e623bae153d0f0e1727d2b553d4e0b9405d2925d4d05bad7260963992ad6a30194db5853a60322f6b066b92187ed58e21a808673f5e3d47cced54f23a00ce160953f889249bf54c90e59b0d0552f896b0183b7da8d0aad67b8d34f2cc152c8682eb2cdaad366a9eb403daf09025659b5da66b2ced7d52b60a5a5321b29dacc68a4073dc8623c5c5d66f4c5c19adca5adeaf9421b664f94dacab353265b594c843da6191625c281cced913d1847a3c47465a8dc544b0af0bd2db247be54f0b5db4182c7b1acb74bd50185754990be80d3c2f151234d331401a26ab6db6dccaeb31c8f1556c76d46cad3c5a0a32481753db6ca409925b998e14a725ccd65b7cfc12966ebb1de2a8e1c2cd68f753d29ad54d83e45df8a3dc08a33180cd694d4ae00468feebb62b845a645ed783469044ced316035193cc7693220eeb29a618e2378fc262a8ac922f8bacdad6ecc599e501881a47ad6bb56f7cadec37ad736bff4e57e67a6f76b9b5d957e1848fb28dc48b6aadd6f0bd2e17cec9a064f970be14f30489b6b524b656af4305b6388b16dd2775b24cb8a4abb5d273128d4ee7647b5511b87b7ddaf9ff9b6db2e63568f352ba19ced6d7fe2f6c337a066b0a86d4f69f53c9b2358fb5f95709c0b7f8f958bc65279c56cb778f794ddf0b6a3cccb65ea50cc983b5d88ab1a703513f4ec7bd4d26e57a66646190c6b (by decide +kernel)))
 (s 98 (s 141 (k1 6 8 13 0x1f32711bb5aa4491945eaf8dbcf8a5d66a8461de681270bb6f3746e9428553df383aabc1ba676997ead8b6e64361bd7c28ad62db98a62846f736ef8a19be714fdeb364bb14f5e197ef77b8d62eb9865fbc1032c5d66cbb64b54b35ac579c1d5683476f90bb480a5e88f6cfab05bdcaa2cb170412c5227f1e16c36cf61b67a3679acd7ecc564433d0937d5abb17e36e7396ee2714e8d52fcf2b4a78b82dfe59eef14c38f3165658bc9b9b59446d43e70ad5d1843d9bb5be449f243d9ba04f1ca52bb61b7d9ed7e36e71364e4366ed66b7c84276ed7e389a179d04f3ee4289bd389aa47de2696dea45096439a603 (by decide +kernel))
 (s 147 (k1 6 8 14 0xbcda9f76e62785daea36dfe7ce0b853efe7da4fbda769c736c88d2f46d796d83ed2a9d2327a35cae7474407c172cd56f9f3c0b896bd5d2d8684e150929a785b54597af1c3e705f6d24bd473b6e0b6d7cbfa6c33a62351be9e8e82db05f168eaa1ccbc16a372ba91842dbfc96aeb932784d72d5cc825e8c0b62f528e128b49a07f250a09a5a96d372a1615ebec81705a0c95471f0be5c2c1ef5dadc2e05ad6889f3451bd36e94b324164304d37820a90ec4f2513da9e178325b1378b2490de3de9f8ed496d96fcf51b87f16a36c8f9c1b53d6420b866982493e2389ea46902d2189603 (by decide +kernel))
 (k1 6 9 15 0x18bb7fad3562eabb546e642dbb4c29eb04f1fb4ca37fd65577cfd4f96a25cc81447de2ed7c1f837ae2bd5d6fdb755198164b54fd1a27ae4f980f5641f392ecd0629b5b233e616b5c592518e912fc6d674cd6d52e6cbfd58a617eff446ed5f8e68c34d6c51e9be5e9a99ad96e3dd8b5bb560f15f2dcc53a3c562fa780c9897a58251b9247ba9e09467a391b85be42f5af52a782569daa1643752a5dcefab5480aa5dab58f7b542d52b4e89aa44e3dd0ad6fd3853ef45ba507a925d3c79d730b35ba34f4a73b5b2dcd38f3d9a94dae1287b8d24dce4467cc0625c263b9f713c0eb534fcb14d7715d2f14d73840659c57c932d947be9ec9dbc4681c4fd503e172349a800b3a70a4df028a32327c5ced04cbed315d66af9cc76c360f9cbf76aebb9930af57b2b7ccdea70be77e707c5783c5b5da78620f3e4c500fc5a2b428c9f1390fcd131dc28c7ed9d667cc182b4cc33a6f5e27d62bb1de998d63890cb59b4d63b4d923e71ccebaa75bf97c499362eb3aadcd8bbd186ccdb5d17f5382cd74bb13abb16f3446c3311b233a10dacc42a6fae5ed884f6e6f4359a77cc79e0eabb66cbc370bd5c38f752ca6c1fe1b225cd119dad1eea7891ad83ed6898923302c53a4a79ad83eef5dac5b274facf2f82ab418a7484bea6c7785ead542b2d467a5d8f7564709c0c4cf980d76ad7c5c2d971366cf324676a65c8696d82eb5e576cc9355e324a9e01d3843a25312f6b151585b141e705c2812d3b289ea6db6d2b37241acf98ef52044df5359b6e615fa8ae9674c4bb59a7e58b3 (by decide +kernel))))
 (s 108 (k1 6 8 13 0x292a7a81ce56435397917c2c16be46fd2df3bb4ebf7389a75fc89dd8b9398f069293384c5e75be58f6a1ac8603bcbb753ad30ebb72f50c59ab1ee35af6279923b5ec5c4c0695c308fed0884c0c69f348860f0f0505521a31df8d3391301d0c539dda82953e4b903aed229523ac838d26f9c6a69785eadb5cad26e961643479913da97d8531ce4e6741ad7b1664eb06430188c104c70926e5b4b6f331ab264a21a9828df08ca9ccb698c16993467590e4b (by decide +kernel))
 (s 103 (k1 6 9 14 0x8903ecba4785d38823df3aaf92bb48689d39100be4c9e72dc82767c59d30cf289fa7abc86b9f38e42b1039aad96e9c4e15c5e17a5ae44f5c854172733e0ddae16a264fe3e2cd6d62f6e09e4a070a82f164b2bdacc9e2e1fc792e9229b7993d2d164f0e5fb5a292c17510eebd5dbef2627b90c47ea07e5e6bd5c9755db3e496d8286e8ebf8eb2a70025ed6d913e48b6ddf0796dbbc4b41816b354f4a79c0e2376a4b24f570bd4688f0bd2c59a25bbc154d128285128231c8c86e9689ee65f0a25a1c0b54b6db2d77c16089c140e9598d05b9dd625aa74e9796df6fa7bae13a79ee2392eac8635c0d2beef4a43c2c93b37cd77df3ecc0f0366a4bdadf281dbd640fb5ca40e43e5c3f150f0c767b5535768565b46f03a560dd6436e625a24290e042b428192d26e9c4608978b248e16b901f8f6b21a8b79bacc944c89e497317a57e3454a5137668996e2114ae2582179281d2b5cbb24b1144c879580dd0a78d4e50f9b50aeb4754d1847eaceb (by decide +kernel))
 (s 118 (k1 6 8 14 0x1696d0add37cf154ba81b267289e8d1ee9782179f312fcbb489daf46860c33e0b6f9377b4bf7b2dfd3009615e96bb7d67681f8b42c46dcd82e87eb87d5b26159d3c1bea64c2ff5aabe6cb07e508da222ef5d55df72f0bfcfc5e97ea0c9c8217eaa791196c101e4fc58564983e8674ed9dad0388a0ec74aa9d731a3e5c8d5716f976c35be3dac92879adf3b2c1743651196d13f68468f76064467aa07653ef95f1615e962cd2691f9305f4b5ae0b40fe96bdefee6caf7c131546e85ef22583d2d0bd4dbfd8bea401f36bcc6e9faa03c188c46c308fef5345fc213054436ce898382e8635ce74688c726a0343d952b71a4b6f99a81efbe0c46258235391a6e684f54bd8bce509df3553a7e30da944b6fbb5e23eaceb (by decide +kernel))
 (k1 6 9 14 0x3327dc921582945a68a24cd96ef1ac86a905b80168dfc474eeb2485683f57651eea1215a2f570903e56df6cd7282d4e9d9e2e2e566b60bdaf154fe3f6fd2fc6d9c0c133d5f6f01a1f5b47f1d70cb57bb417a70583bad26bb74a24d76e83f50185625e650828fb81ccf256984f5ef5696bd88f5c59f30241d16a3e4a1c0f45ea49a259de6b56fe2dd9a305d912f6b54a093d08465e0b50f752423ab6bf3342483285a139ce5f0b0596d43e4bab3a784e150e8c9fa08fd5c151665a8da4bb79ac16ad0e8bb336edf136283dda8c603ccb5e83e576e998498c078ad7a0d4799451eda2d76e15d9c28f645f670aece6b8543d247b7a8fef66036adb9f8e174fc5e18edd186e436c8f715424d647c516f7c1a318e6282c9bcd682976f44a74e5db063cfa9d2da9b45d2847da1e7cbc7ed106adb980c4b19b246b6a85874248d27b99ad52ed980f6fe5d3f2c93554a6ecf06ba54f2660c9f2dc944675ea8d64394e8c23b2111ad7e0d2b069335d4d6af06c3c5db387c615a0f2b068e4a47416dc946fc7ddd787876883b28ecb469b4072159d3db73241dd674c11bfb56a68808962cd73b4090c9283b6615c1723 (by decide +kernel)))))))
 (s 109 (s 135 (k1 6 9 15 0xb3576f969c408a1da9a243f4175acd6a566eb93d06a0dab3545070aecf96e90ed5c8e9244a481ec08d2a1277d0f0ba489d2699eeb038ad24cc5c4f0cfd5ab9d73a0576725b16b9d22cdf281a8311a25d998d02e01ab461bd276f01aed86ebb52f10839ae474903a52e647150f0b8512d59902ed5291aedb3a9096acd8b609e5aedb0a52316603539a8c16be452db590ecd76a575ab1a8e17cc37119aa37a1e1744de9d264ea30a1c28a7494bc461ed5d254f6bc86aa519ed08eb26a05fafa7099d725b16bb52f9383e7892cea384a1ea373823c2c191a24c95ab5db84394662381a8de4b62e8982b35ab5da276a91f2d016ea3849dea292232481c936db49ba830e944d0bc2c069d10dda11ae76f92d8bf1e568a2be573bc19f13cbf7e72cb7e1062ced6a304428dd2bc2c969223b7ee9eeb23be4cef921c96c5f57eb53416ebb1c2c2c3359a7403252ef85eab9d11ea691d4973f4f6b3125a2442e7461364f4e75df5cc5e09bbcb9e13858be185c31a0e6bc0eddf4913dd433949d09eeb6f51b746301e24e8184a0b15e19f523392d8b35ca350c6e73baff29d62751aa35199d50f0bb57ce8c172bd54b3e59201a0314c1347241ad54b9ba64f74dd633477e64a1c252b52c26d5e1350eb58a517e92ccb863064f4a05bac66d0d4b166b9b0034c6755444971069cd47c3 (by decide +kernel))
 (s 125 (k1 6 8 13 0x1523494ba85a089123002e5614677d50ad78d68902e8b51c2aed1bf06e943c9e43dcacb9da45839b670a2de29768d783451bd0f2e705aedc1795582cb9a8f76a209ee28bae14b98b395eefe2f6ed72e21d4b84442a0d6be488eefab4441d1635b65dbb65ebdd3c51741a2caed32e133f2dabb1ea81e8724cfc9f2f9274eebbcc2a13b7cbb54f417cd14e9c2d1375bbc4b1668aadc7eebb0881f6b0541db391fa9d7b603b5a5c6bcce1ef3b4636c637baa4d1df8d7e5b576930fff0e988ed22df523af07d0f0b (by decide +kernel))
 (s 119 (k1 6 8 13 0x42fa70865d9744fd38b0eaea498b45e9e7d1743d8c56d2cde2ccc699ec4758307060e4ce561838b3aad0ba4b03381e87abc2eb918a7aa4f33817d913f397529a1b4dbbe80d7089556ab75c3b3ad6eba3445013ccf8562eab5da252095532592f5f75b17e5ba4cf25b2f35c265375fb26b35a98149740c6b1f6370bcd775f0c530bc924fdf6e156bb1ca65202e9ca6590340b92e818d63e6aebe1db3f4c2f1e6b825532c32ec0cdd6c58d643 (by decide +kernel))
 (k1 6 9 15 0x1102e85add142b7d8e6cbf6745978e70592cd726c765e3bbaeb332ceb8e76baedb7dd9e0f7543e819684c6faf92bc884344764d5264a12839a192ed28baf5990d21a23222a5695921e8e39f0cb377a55cfcb2598a66442fd44ec4f55b303b3ea88a185ed38593c243692fc2ef9aa9a8efcd492fce39f5dd66b77dedd3a563bf24924cf93bbbfeb19dd6d46e812ff54175c28033c2a0c9360f161fbe1b570a89f3b7782448ffc09035cc9f88668ffc0903b8d80d958a08ee929ecdd9cac9e05864025e4b236198011c26c8052582c90089ba3bac86c5a25b275e074bfde96cbb545341c2c2d13810b6fb42f093743e0e74e16171363ff4409f0e462905e1837852bc36ff44c1f69b560bf5f86888dbac0ec5d5344e971fd2a85a9fc40344674f6b01a89ee7639365c7ff75ce61bad09966efb7feaf2c0f69b572b25c56fd792f2b25f1363fb44dd377ae6236001362dd98b3048b14f8464836c8643fb21bb7ad78e675e96d2dfacb691ef6be8d626d5a2c7aa85856eec5d857384f9e00137668935b0302eb68add796f0395baf65b21b1635c2a16b721b1dff9967685992c1d1307b2efcf59391fd99675e5373db7fcdea059c377ff39c99684e1497f73f21b7cc9ba2594af1dcfedffeb87c8be6c4dab61aede4976a3047e1f247649d2a6e8f6b12c8691fab62ceb (by decide +kernel)))))
 (s 125 (s 118 (s 91 (k1 6 9 14 0x1696ee0b7ca09c3799bbdc069361be2b2d366d4cc690fcab3998dfa183a0b706bbe08f3367bcf46c3721e8f1d7cb26e559cf14954f6ada9c4d16ffdcd6ea4d98f3256af79b73f18e4734ce09834aa1b98d96cb65948570935bc4cc3b0c9205643b2a01da70f4b40f49fe608f33a7d4f56e89490fe399d7f1ad5f27a8535857f37064a446adb989769d4ed375d2f286e15eadc7fcf160d60ea6da44b49bbce16cb7de41786e15c2d1ac19d382c46b5fe5c16f1743dad7a22e1863bb5c2fc443d263bb108bb5bcde37a9f3219bd341a5df864d526df11643f82a4a9e0b6bb9d1336afcbeadc6e777516e09b3de6d377bb50a368b5169d312749da526d7f6a63bae65370698ee08e9c93cced791a37daee96dadb3ed0d6755ce16f1f997ae53298e60897d4759d3ee72b4dba2ddef2b4abd659e3ede9bae73796b8abc9a2d6a7e391bc9de63fdae0f04b1fe90fc4fce0d7091e1b33af2f2b (by decide +kernel))
 (k1 6 9 14 0x2354a08d69adb6707e27c6b4d144bb66cffa6647f675e0bb489f83e4e9735b07b2e56f5ad30c9b7619168b79be5f2b407794a6a37ebed7169faa35f8b924999e416f176cd46e5ea4359d382e9689eea2dc6a69fa4995b46b3a78375d21bd4f45d2ebe695ccf217ac3e0a0dda6a0d17488368a61f4e6a5f8d86337e9a9fbe1f46ff6b35c08d5c163373bb0c043de2e0ddd9058d779438f78409d1066b0eacd9f9615ae6afc3c4dc4f97872db24db2fdc49e36e6635866712d7d8d949bf16039a71b7cf541b666d9f882bf3d5696cb0929c15937f2eb3c7912d207d260e972213716dccdddbbdd39da619a9674e0ba182dbe16d0becfa5c4d96e27bdf3b6f305f1674d95d86411a07e3e1dace993399a14d409fbc99964ab0ca777512cd6d931551a97234a348d31df77f5d2fe3cac6b1521fe534d42f99fe60ce915c12c2b9b5096eb94cad5e5c0734ceb7595a64dd4c9e7cacd6827f9f566cd0b (by decide +kernel)))
 (s 106 (s 98 (k1 6 8 14 0x22d044f7af54697405ea81f9375f162362fb384d7ae17a84ad6f73e289b631673926e05c5aa136e9f72c635c4d6ef45faf5cce407d344625c03ad469914bce6ce8b0cb4d63a9fe336f0b60fb1bd5d1ef5c4d1be269d38e32e17dda37f737acd6b13e2e76cedca152ef05db3651bd0f048de2cae744d46c2723e5dbc59aeb36bb07e3b1ad799e3fbbd24695b639a0dd66c33ae6b6c715e44a01d72a537eb4e12654480b7a79435e0c1682708279d65ceab5cc2bb794d97731ac11beaacf0d9d4b3add511ad1b39d7958ae01be1cae13676e7e35c925dbdbec87e09a21de6cfe7135d8d5f5749f6fdde8f8182714b8fcfbbdd5813e2b8d6ac078b82df02629dd7611e75ce540ed58d6eaa7e8d7efddec21e23aa84df69daa7c735cb77a2e0ca21180ceb12fcb (by decide +kernel))
 (k1 6 9 14 0x1ad09a43bc52cdea967c6bc5cce0c999ad266289e35817992671633466e0c48d961ce42ad6a2df1bd361a5dabbce54b9cd57d5c009a4c7489e3581565a82fe2e0ba2d4688deedfcf81b55a2edfcfb6656bb414bb78a1350b4e7d5b291700ca5dfbac2af3bc5cbbfec052ef690ac9b62312d145a6726d82bb38b936827135d944db354b584fc78af5f2833e7bb32a65bbef6d77ebd0b2e6a3cdab7ead1627bca1688908ba528a72b5f8d06f9db274d926744e16f9e144b6e643d5077c3e3c512f2bbc89fabf2dab04bde4dc13877bc5986dac825eb8e60c135def6f8c2b1ac3682d8e222cc124cf07159720bb1c2a79d4235f9f0b4976f358aa8ce9a2493e2026889ac554755830a2fb31a27c1d4d46a530513a26e9d9cd60a576acb3a0493c2ae946e905bbc10cdf7331a85d4c14a68b57de3a445d735a3698beeb6adb9f8ed2c37c79e15ca6abc84795924ebf835a4cd7682689baf8c6b09a6746eb8f8531fa9170c674ed9c1723 (by decide +kernel)))
 (k1 6 9 14 0x432b45966124c83cd39272994ed63bd60a5cad8291cd132a5bc8145e8fd64fc9da89a4ca3e073369344e6a9244e127784deee4ce8b15bddc9bd7312c8b656aa4a97098ee77c0e69c249b89e14986cba7a57b612233aec6030416ef78049018d416098af3b7c3d385b750581e47d9a3c3205aad248980ec663a4d9da6c7257599d7e488d166a704c1cebc19168b5e0c8c56ceedd46dc75462b3a0ad04e993389b54bb6c6359ad5da74166595db631afc7091167b6705d25a80432cf0331c4db3c2a50508914fcaeceecd76f673bb2e5413b751d8eb6edf137ebd8f3b82a322fc6ca778876412ed96f393adabb3d6ddbe26cb3e96344e9cefeef4591703f2d299249b81f930a2cc0ea3bcd1eea69b583798201b9c6ad0bbcf9daf4a7aad781c46e340f690beeb81e0be48650bc0a3baec7c963db73ae07b2bde6b689f17c94a177c008e4e01175d8e96e9e2b4ebdb383ef241f856e7b9bbc07e3159a7b5a2de4e96740bd16a2dd2d52a0e9b0d169d3b9b579d188d4b22d6b (by decide +kernel))))
 (s 137 (s 118 (s 143 (k1 6 8 13 0xa6e906f2243701ac7d20df636c7e75a32202e1dd9ad304e9a5c546b220ada4d8fcdd98562a14eab58a9b3e4b56f9d231c6b7cc836113b4c9711b05dafdf6b35c3761fa51b98c1bb3a1b2a0225a6e9b2bb34ac46b504b88d6a41749c1da4c9d2b4c9b9d3f3a48e61dd82dbca6b244d46e73fa76991a4dbea26e74fcd8645da58e8b429f9da49bbf7058775b31b67adba5c48b5a2d7ef6961d8ef39b0db4b0c4bb5b5c0da3784928bedd98a855976a1671b580d6cb5f2f4ca219b36a6934d43f64df9401b349b95da80bd3619d623 (by decide +kernel))
 (k1 6 9 13 0x76dea76d6a6c36d9a275ea45b89f0583e4ba91710a348b912963f6d6a6ecc598568b57fef035db884689bd3462b9e440b3eacd9ce468c474c1f6912f076932e15ba6722117a68f57e336679ea62e9efccb6a0d0ad3da98b3050f1075ceb9ce2d11a2f9c4ef4e73293bc47d59b3bbd90ef9347da3a7ca0b06236b8f36bba2f962cc2b05abd2d05f1f566ccd685faa7569538560be7366ece73c9c1ca42b0ccd191b3227ab4b44f9a00d468b73a0c9b38662316db0d3278e4d1d0b0056291751a233a62ccd69d66365ba28cb3f3bd347ab36643bb0dcede4aabf3f2e73048a1689ae8f5601b9c91ef69c25ab897a5a23451445b7e37a6c943f9447d59b384ced45166c30cd7701aa39a42e96b1e76cdf0c7e6235bbcd1a988d1adb95fc6977b5a8cbbf3cb82c2b95a438d7cf65b6921dbd3b4ba74b6e625ead13a486e9d2df265e8b9a897e5c1783267399c997da66bbcda550d10fc4ad2d22432c8b41a233a69375245c8b35bd5ea89407a912e44d0ba5ba7f925749da7249991fe134462623c19e44bf2ddaee9126c921e25abd203c4b5113f1a166b4efea356af44c9bb2cf188cd99ad83d0866e9f2df076932e7983fc7d4dc689f06660b6a6bb74a13e5cad65d2cf274ed9c24d9bf30af2b (by decide +kernel)))
 (s 106 (k1 6 9 15 0x9ae951b559ed217d24e9c8d16bb745aedd468b5abb3c259f45ad7a821df1e8b5d9c8f12d7a27445b7789dd9358287b5723c5852cfb5789c5ee64dba4dd167c8735f15916dcfc6d96ee6794d6cb7322db26b4cb16e6b5bb916eccd6d9f7237de6a2e53296e675c5981625c0d5bc290ad50f9ca8d11e1332d193d15ac4689cc941d31c8850c34cbaaec6e9c39ae11d925da42ba49d7a4db3a4f8c47235dbec65b188d76e279ad26f96a36d8275ad523dc4ec34cbaac8bcac26d64d9ad5a811d9de44ed5ba458e9a2dd3391660353bd8d6b15aee04c48ad73020b3766a361b27ba6eb45afdd0b45a8b4eb119969345b9ad66e171274d86ad78921d7345b235866a75b249b9d1777e62335a6caac8beac137923e8a9984d6a53dd58c124409a6679152e763219ad77c53a58f14576874e8b02d86e2f8e466b6ff06e87bbf2d99ab578523db5649a3d6f0acf247a2c3c268f0ae2b2678b2709b0a152331badd6ed918a81674d9454e99716b166a98746cb9cd948ba9dad1e40998f7c5922d42d900545ced5becbe24436a6335948f2199365a078fe2e5a967299902b618d705ba706e4d366c9aac4ecb0a6dc4714c799e6afb5c391e5c85b3896a81623b5d84d09b6bf119b35db94c3c25dc8aab84c26e9e9cb8ec24e917e5d6d12f644769a5360ba2cf24784f9781b350494d218966b84cc126c464cdf9c0d1390c5139d33ad12290b50aece15dbc2ad62cc730aecc884bc288cd9aedc3883afc6898df602f5d2985416a93a36e3563d13d25d985689df25ea89e92ecd29cd76a1792c96a391bd5f4f05898eefcead86c3354e11b304ed7f0c24bb3ac2dcd703692fced73bfd365b1a7322d87c3 (by decide +kernel))
 (s 124 (k1 6 9 14 0x5e617c68421a6dde0385afdecbb536af3b43a10d1cbca689e19bb344578e2776f0cc058e6b8523ed18d7675340e67da31aecc837cb70bad709aeca18215dd7539cc281cc7d903c546b65bbc413321d166b6ea144307670dc26a1e2a6386f0576694d69ce6cb9ad6a709bac076382d46a128d2027d1a8d45bc776627866c36092bad332e72088e69c26b3c79a00c561bbb3ccf1c0fb58ab55e50f2e6f346fdac570371e946bf5b8742602cdd9d293721ef0167b4034660983c498b07a53e49d393c7972aba5e9a2cddbf8f078ad7973125ddab2bc4977ead0b050928c3b1a8fd29de0fca54c1f95a4cc6d281fa5db9a383eeb86525db83db815d660f9a91afceac2f45bd7ad342c46f912aa4e9f082e0681f95992ed6ef0c5015a5391b97de499c2f25a80bc58a64b07cd294b9d5fa81f959337e64b07cd329a988df38df8523e1c2899c1e1349bcd349b6373b5f4dd2e8cf86030cc2d9a65b6d35b703ed237da46f02ed35923d9330acd68d01e5ce0b7cbb126809a70d93ab0cad7da91bd9b268cdd841bdca8dce59119da5d9f53e1b0c8b (by decide +kernel))
 (k1 6 9 18 0x149e3cdf99cc9d39a7db5974835bcd7665ca1f2668006b92ecc2bacf240b91b05f929cf9205e8d95f235e5c8d46f55ca4790464db9da78e0322d5596139569bdb6463b29af4e36e11d995f0e6b99af5f2a4779ea32c178f815251878c056458a1db31a82e19de5e6976ef3d5341201392d52634a3645ca76f7efbb66f318a98ffc6b558e53b7c8de9ca6cf29dbe47959ad3134c0679ca51b872e41734e5548e6b2df2cb3e5c2667c8229a606c269148ee7a31184d92516e6400c12006b3ccad9274509f6fe73cdc7fe9ede03166eaa745a4dd69c9256e8d16f264f61b45a4cc0663ece8ec81e344cec99745f6518251b07c5ed580ec7097af0982c0fc9d1c8c973275c0734c339c9a9a324113dfbdb779a073ac87777bd9bd7d2669966d1697146c1f83266197c8dec34c96ce0b02c8b21a1659bcb0d82c8bb6e342b0791fb7c81a3a62bb7fa933e1b4dcac9bb5c336659b7f9e42b5da79dbc937c365d3f5247bb311bb58b35db1362bd109635f96a35b83c93baa8c1ca1d7938960db73af277516eece0b84dbf923b5f0cc6bb4c9991123cc88b482c96ecf8737aedc16c2db8486f4ab4e6680c6b82f920364b4619996c9c06b487eca43f8a615b28f7f1b7761addf6bba666e0e8bf9753e1d289e058b81ab8d7d9c393382c8b21a53 (by decide +kernel)))))
 (s 119 (k1 6 9 15 0xa592439e6c2d6793ce1fc6f6096e09e47eb321826809f9c23c367a0b58d61981091e87838f33c9e739a8e19b30c99c5360f205ad799123d00688ecf6bb78a9114ed7af8174e547993719e96477457532afcbb4b50abaf5da62066cc524701a8b74744c5691edbc16e3456e56b7f26ce4312c15154bcf30eced26cc06d9d4ec445d9b5b67a0ecfe348bbad9e6b36b582e0d41e0d22f9363ddb4590fab25a3c0f7c8249990dd481b3819937cea937b1c374c9467620f6983932d3072ac59ea8d72306cbc82235b27221e64b77ca80d8b95ecd97ecd97f664b94ddfabeb312ccb85b2ff5f6ac9ea64dd9255b012c6b21a645b9a96deae146e0c819966ceab42cf324d501f951180cd1e600b79aa7e9e4861d9d291ec70499e0922c4629ba221514d933cb16b3118a44e6375bbc522322f2dd98260fc18f4b6981dd729cae125aed89b559d32fa2e4b578371ee653503e02391a0ceb (by decide +kernel))
 (s 131 (s 97 (k1 6 9 15 0x266c1ea781c8f54a86399705498e2ce077903c281ee9abc34586c61e8e061b7929dd4f01916ca7413c0f2711b4981b2d61870db15eb3659e667412c8b4a755b2d51e75b8570eb71efe3149e478159932583cd02c5824b03ea5186d01b34e9a322d86cac557dbf48f42e1962d867942e37f3ca173cbf3d66159d7e58ab14d36f45ac534766e98ae8b7cfb7c3e752f4996d1a148b346645ad6791ee29a6faaa58d7aac7b0c95f2459b1d419a6359932522465879b047442f0b6cc5b55e0c286b65a6cfc61953c8f8ae43f79b9b74bcdf8b15fc4d2cb22ff992ccdcbc06c59d643c546e885f6316e193668b452433ac55e69d76b5e6e53ae193d523c85568b58bc68b7ce236ebe4790aef9d68b5db91193eda293ac5247db3bddd244777b21d8648fd5d2e070ca371222f236234ef219ad5e6c3cf973c85646eb30b314f9dbbcd3a8eb0bdbaa73548bf511643bb0db8d9a51b05d1eeba2583245b227aa751de6f45ad5cebcf3353b89644fa88ba489eb245f227a35582ea51a96e98ae4914a33748d0285986dd38d7335ab9b3f18e769c68046617eed461aff7b7f8b072c5d1336664dd23451ba5fce6ccebcaf0b (by decide +kernel))
 (s 141 (k1 6 9 14 0x13b78e153b78f439bd94c8840db9cdd2ddeb6c77bcdcd72a019508646e745916f34f2cba2074b3792cd301c25fbe003d0ef372374e455b70689a7d4c468b5c688dcacb359a078323d9597cf639bf56465b5f92963e5311a24ddf064590cb309c3aed9391373f1c3237068ca25a9b836e6458964b27c5c115e411703f2d29de7cf3402e39db8c23d59a4adee724dd798f3499fad66f56691b72bfa6035dabb436911af6e7e394e825ee56bb766916dcc4b4a77b74eebf5e8bf8cac97ab52fd5139781fb9fadad46724d526e89cac07f4f6691e27a53c5bf5df32dd1314f2bea52eab7cb8d4a42dd6d1896478375faa58e8b31a89227ef80bbe190269cef295ecbcca25d9b644fea22db99e5e69e4cbb73ca7135bbb8d24ee54d625acddafe9ae4688b06030c825a935e4b71a27f55d75368b81fa92b0cf57b3c47a321b16cbc21bf575a3a44fe187655a75b58fc129f04a646a136f87ab3b786f4fa98645de668f36db6091e124cd19f4dca91b1f536db3a61334d89c814f57467834ae76f1d8f69ea37381acd3c1d0c130dd948bf972ddffe8c58973b5726dd73d4635e9b0eb69b70cb0eeb64cca7c30cf4d656260335d1cd3a58db6dbeba91b3960ae57fa22d86f75b5ca5e8de184cd8bf188f0b (by decide +kernel))
 (k1 6 8 13 0x85f334f0ebb49b5a687626f4a6f354e2587c2c153dc68f1f8d590d0391321a4346eb95e775c3e69929b08e6b630ba27a4c868d08dea80a590d226c349be8d19b170b7cfd3cac3300c79acd485cf674b9109990c2e86a9d38883b1f25eaf6639c782e16bf04f012523d50124c58e65839204c12d6985a84a74bf5cc89341b89e1b64f0314e1ec6f629b6fd28de21ab434fe98b3bdbc7844b06cacbe4f0ba55ae97009e43adb15cc7f5b509cab7306c5db314cae0c53ab831cdc225f4c6bb5c9a39b95fa66436645a3ac6ce11b379ab7a509379d1937c2f06cbc74486e973513f4783ea72b74bc21fb0ffcea6c5d977b8f3f1929ad17d263946664d8b4aeab (by decide +kernel))))
 (s 97 (k1 6 9 13 0x2281d166b4cf9e4b7790d76d65063cd46ae7cbdef036890735c8e528775da01b166a75db240eb81b1792c8d06ec22c5229d2fc5ed65706cbfc7ed3531cbb28940c9e16434ef74b1e795bf099a8e6abb1ba772c5ba749c258919ba7122db7e19785993058f3cd8f2d76ad62921b24a3fb5ed449f64010ed41bb1665f0ba27ebe7a2cdea2c68ab445ba8ad8260d56922b6b62d769975dbb5c5a4f72eca5bc5d13c2fc79588db9fb1e7916315133cdbfd881459c574932e15688b085ba2c0d8bd0fe3b2f8318b32e2c86b0d1cdb31cf8d06c79e70ad70bf9dae10b335c262e89c244c37c30db668720c5c564a4afce06db3439290dd86b6ceb5558599664c86b57aa7499733d520c3aaa62ed98a48f8544d19f570e17bbcb6b17eac7d832f1b40ebb54b63ec78d7680d53dd6a7a51d768062cfcb85326cf9e2dec793546d67c99b0f0c598e14ef93b110ed22dcb68b244972149f2ccb2cdd21bbc015609172348f33f46c5d5703 (by decide +kernel))
 (k1 6 9 15 0x2534ad585c2648711bd585f970e5f87fad10648754c86d1721bd5c04677992c4f5663f21a44e554016701bde64b8ef6a65e8d06c5c3c74392c1d8b9554a968953ee9a4c5244d29d031bbdc0a0fd4c7faf962335b0421a8cf73e7b73c76a805264c86a33eacd52875c1983706e1ec940b94e27e53f4d46838196de19168b851dc7b9912b4d1e6d3639c391b1df4e65bf3a59bcc8499ae9c12bc1403ce6bbce84393732c464368bf046060349447d68b132503ccf1e64cc947b99325def2b449956536abef751e362d2baae5576c091ca8022c948f83a53c25db024fe7964b274d29b27c92f84bd3850f0b7e6ab2095b957e8daa9aa5a2c0645a265305d4f9501b8d83d5645a0cf32923f0c36ded9ac8f81a530caaf8e1e16c335a64454a67c822bcd83a73222ea6e99382da64bd10732dd245a539526dcad535a37649e5781972a09caf2b6dff2f46935d9c2e1322d074a09f22593da6f1a562378e03c2c470378b0f5da4535d51264b4c81fabc2489c12ab6b844692499d537bd76f26e13e9aa7a8d1382dccae95d66d16ae95e3c2d129c023cb70c98359fea643e1fad5e890d1f5bbca7d525785ecdfa16dacf90f86f976438446f5582946b44703629a385eab21d135dbb5e7f2d57091045b7e17e3caeb2f9b6da4d4651f5db256a4e29e228faac268704e9cf29cd15db46b378daad92d67c0995e1321b27871231f25df9a11b8d22f0b45ab39544618fab62ceb (by decide +kernel)))))))))
 (s 108 (s 121 (s 130 (s 147 (k1 6 8 13 0x352c4a3ded6209cb295c0c322747afa0ecd1c2f2b3da5dfc3aed2afc93a55bddb813bbc068d086bb189e1d0a870cdf6ff7a2a4e53fbc56637065b56aaa4b996bb64bab73bc334588c8bac8a6af0e37384c37a4e56cb63bba7c69ccbb709c2ecb4bbe634e013c3de4bbe0a04c47aa6006a7352725c27ceb50b4069aaeae9759122ec6392d95952be60ae65be7651eeadceb8e6ca7cd8980df6ddf3b55bd56fb44ec5a0d25b8739aacf49d174aadce6a0d6beeb2da233ae96ef39a5b548235674962e2be27cb796e53548adb7fdd6d7f03268c9e5b62fd2f0c25ac4eebc1fd7592dac7f500118a4ef3e16d11c8df1c9699d230c4bac098284440a65df6997d4d80d012cc73b84f1c9684f462b5e8f8adf0224f35449b464ff1a45f739ac69c976fa08f5acaba049daadd89be48f10f4c06c3 (by decide +kernel))
 (k1 6 9 15 0x1e9b56ae0b57d6576c6915c2c916db7da668bb52a3e457f5dafe4f2035a30d8247d76c68c301ac5834e6b4c995ba746993acc9e34cb6fdf17d0caf036b986e442a75c1315e8ebb605a2e93216da2cb69f22bfac9222868b0f99ea44e6b7488b33a2a5446b5875596db1b14a232f7cc158f7a3e4560ba715d6e459d302cd6b529e4378b14c5e65f4847cccf207a3721bc59d73cf2dd7176fd8bc4e4463326f4ecc9992d8bf8b9e509e240e47b0c168ad4202daa61a960d2a9f4582a1329a014f61986ebb61b41691ec3266990dac14b1a67914d974e68c14958e459333ca375a3474e2a4593330da664f05d18d3554efa32b02c36a244fc2d2ea59502892679423e66ab0dc885fe9c1586f0ba32517fa70c375db052517faaa737ac9992b2d1e198d355cadd9ab319a5986659d1dde4ac5a28d67d39d5a323468ab7a097b13cad9726f779acb691fa24b9288cf30c8bf07758ad62d19513e1747ab9bd5998dd1872511dd68956fd5c164f05d1c56c5ca586815318a9160330df4d29b15b1eab7c563ed7db7cb9df535dab92523fdd6dd9dcd76ab38ac13e744c96c93068253288d89e576fb15a8442c9a1b50959e8c86ce649ab8592d1a97a3689c5ca68e3372f4ad06e9eeb7664a6763e2f14825af3277cd13010877ad7aed5da63920f3326acc473b5097c15d6e74e1317e0d1d9b21868d128b0bd50f6d176e4b44e4186d599164cceb (by decide +kernel)))
 (s 90 (k1 6 9 15 0x88ae5797209bba46b53c0fecc2aa7efd388e52c3c261cd86b1c368d347eb1a446fa2c522726e34a4c0f549d77afa4203919eda4b17294e08fb2c3bdbf7a130ec0bb61b53ba9361ac5cbb4d06dd5a84e2d3980f529cc23d5370201a30e6258327ccd129f32a75260582c713f559455b9ad31662ab5fc68012c6b0e68ced327748803f48523781e8e9604e8b15a37de5f9ba49b8d3163403f335782447a5a93c1b036479913e8fd2c0703c9bab45c2a5e66ba4cbb0d09a384a9183244604c568adb661b696b560f52c5933faf53c5558765fe6d50a2ccc8b69d3163592d5e041a605ba4a3f89b4bd27abfdea2ebf9ba5ef7e7b468bb623d2ade66d56c3026f9ba01c8c542696daade13998104d32f17d50162d63896acdf6fa70981d467b5f8a2f326ab8485e2e285b0ad30df0c5992891145fe0a953554aacd86358a4bbfed52e2f14c5ff5830b244c68eb0e663 (by decide +kernel))
 (s 85 (k1 6 8 13 0x5ce1ea99be06a953f4e44c261bf91a7f95afd27cc16f97d37670cc86ded863b3519243be1ed34c603cc877b4917fb8ecf0fcc877fc98cc68de1df0b762d324d24bbc8ccf8403a184de2f37ca70ba4f09be390365b1c56ed36bb5be2e65916e35c33380c475b5dbcdfd961b45ba4c607aa54f89a6328c0b1deaf7e723d1bed7bd269d6fb513be0998ddbcaeaa979928cfc31d5f239267b4c3fa715b24c946a3bd573364b8377e67b5db9ed926a35dbf1781a7ceaa92d4fa65db06e9de05a39ac39eaa9e39ee6837882ddd2758d18e4ec343689e44c1414eb61aadc4b066835e83587301f6493f57937dcc5fc98bc99bb354ee4399ad26f5b419f962cff219e2f0c8addbad296d6dc135e7017a6a305bf43e59781af7ccdf2d474b40b46ab39e8c6b5ac8b (by decide +kernel))
 (k1 6 9 13 0xa4ea811d40c4e0b5401eebfc8109e2b575bff153f5d16a91ef872c996a305440b0e1d645d64cb82f83275305be7b2d2a0ce8b31b14ede05de85f5825487a13fc81255d10da1d5634cf24355307526a39503f4a8b9513e9e48edceb2daf409d389c1265d8f527072202ed27577a52a56fcbed48bb5227de04ada77f13d188dd9c57ab07227a3c8a68bd2ce6c1d8f02eabeacb287a17cc87755ba1be46c4e144869ea8d70eeb902d5235d19ad309a073bd8bea8d35516e091afceaa4cf4bc2e1466561e8fe51aac1ce2775e8dd986d4ee1b436df39181d8bd25f975550a638533ba54b9186d16e356fd3ac39e8c8be2ff20b7cbd21ce49d05501b240e5d6858e41e63b099f9e09d76a02eb81b0d3bc8949d3e678980c169d3a549941b8b73a01f16393bc3998d24c77e2f05fa50b76743c2ff3f9c26a9fbd69e9d08124bf78732249387721ded54b81c4c06459f3 (by decide +kernel)))))
 (s 125 (k1 6 9 15 0x85ce0576dd18e60fdbceb9e58e73789e80670aecd598cdfe02d5e2ff78500d5f931592e0345f6ceb5dbebbddd995aedb18278b91306e972ecc99ded0afe00d00d59d70344de4983374eacc1d175da68e49566ecd720d12497db3ad0b25d20c9d6a4fd55be91d5d52407a9a480f3315eab06d9eaacf4813ad0b5278346b9e46b046f3ad870321e64eba14e74f01aa952518dea91bd8674c2b548dec453c285ba80eebec807535a35b0c8f2e6b5fabf7d5b9525e168d433d4ea7c649d2fa2abcc993cb51c1609f9bb7c935cc3394e6639f9ea3c1aed53d730cc92ec51b0dd45875e95a2816d61b2dafdc130c202d8e9c8df2c99d2542d14b28ee96f75a4cddef69b1c2619ccd51856636efe6b5443099e737585bf4daf09b55ea6cbfe5c2d24a9674f89c1749f2bbd4b70e77a97e97dafcd69b0f12236cf9cf13e5f331cf13e3b3a73c4a96d28d49da589b9a271a1cc899cd1afd21dcb9d27130962634527c9c06b68849933e2c0743bae877fcf109f0f333a649b1a592799bdf6f3ae4cc93ebc9ae717bcf993b6fb6d71e0cc921cc93634b550e3d064cbd8dd9ab30418ecdaeeb44fd72f0dbb7a93d2c6b15bafe66ef3502c7bafd73fe64b47d77d2ceb42f0b (by decide +kernel))
 (s 119 (k1 6 7 10 0x4a4b598c5eec94c49ec5c9c15a2b7fc8f71ac8f5af558f1513e1ec4ecd7691e2a478df55ad6f59e74eea07a5d3916c32563f9496042aecc922b438624b852533c9723763175b58e8378b13bb7c2ceb (by decide +kernel))
 (k1 6 9 15 0x39c3d8b545387f1e2cc5229818d7e3fda430fc58040d4094585c234c3f49d1314c1e11a425389b75785a33a064c52fc251e7579a99159e2d50b3f5d3bf2af8afe9ca35d18035d380a266b0ccc986d1bc8f55a731bd58e72b441c2bf1d531485e09ca3a895dec7817dedd3bf2ab8a6f953c2c7d1433bc8dff4c482faa75daeadeb68d64332639e2761cd12c9244b16cf155be2d0bda9e28f31678bd4c51e635f8f0b42e26e9eaf763a89ef2c4ecc86e99c96d6bfcfaaf02321c0e138793c66e51ae8c2f42c16af05eac94ce159cdd3c30010d8baa68e9f8f9ca0dd023e2aaeae12c5f0f47420caadcefab9cdcaead04cd958988c87859d78b8a2dce83bd2486859a8afe4937f9f1ab3d50ee75b164933bed7dbc5873b2eab721a1e49f387785f1a7c55198c8316ecc9656f56c792a119dd9fa89c11124c39c88dbfe6a0d93c79b0e398adf55662715a634e34e2e85b56637123463e8c140687faab76a12c960047c331a021616ddf995271cc0691fea94bdd7562b5d804ac1a11e8d8b21d5319aa12f521ad1a7548b5e893762f8b86ef10fc1287a77a3a813ec370e564b77bce49f2e0f100aa762c9985688aa9d1bfd2c05754b5ce4694a2953c47418627c2c7aaad1410ed1caf8b461947b499783d47ab54fde30d9ab4fd799fbe694b7512e1c3369b4a29167f5ae46b51b0c2b767c9a3a12abb7b1b4d1b139a2eecf868b17536e821578fb5a23b1db3c584c1ebb50b110c0143da29aab0cc030d59ce672211a114c798a46685664ff2ab0cc030c6b41a27602a8e96c59d643c2deb (by decide +kernel)))))
 (s 114 (s 125 (s 118 (k1 6 9 14 0x21943eaf9fea74c06fce168b14a1cad140e4412f06b989b29fbc88ecc93f7d841f56c311ba474bc8d0ebf9133f5ba7c3c79d3b660991aa34dbd5ca6f2dcc06ace0becd1faaa5dfbb8d20d25f8bdf652f833acd6f678875c49fa7f875c731deaad9c16497e0e449ab7c5ba5f2419f8f6bacdde226ad92f34a5964ef0609ea4f520dc58e906f1dd59c17a924d73aafbc89d5b0c8bf4bf7751a1110e24e76bf7c03903e9345126c34ebb2a97aafa98966b75244c9275ea819ba6c78be794f74f1efe97221d3267c36af1c9d3166493afeb55ccd75e272cc72eb44cd689649bb48e69875eab8e7091efc2689a434e1244fc6ace0ba1ba4e84976e8b612acd068a4c74b2d3a6acde9f8d14983943bdeacf469d2fbfa34e9e4ceb7da8a7474fa9e8da3eab1dfe9f2e77f73cdb4776623426a2d56745a0db9897e9221ae0cc875e136732eea65cb9a28d7221d3b667b6a872f5fa489e7daed68e4876a5c5c24896356705badbfd4e8b7ce0cdac920775cee44d066a43f6a4da259d795a1609f3e46e5e27f51d68b5148bb73c63dd39a44c4b24a1f2b01b8d86fd5ade96ede6b7c8ebcae09f268e4936fe7dad97c84f3af4ba5a873a45caa262a2dd08c95dc1363ff2c4b152ef692662c82eb251f439d5f7eaf7685e0916ed5aaa1cd9f8ec623 (by decide +kernel))
 (s 106 (k1 6 8 14 0x249d785fbe14898b34db47dbed6f16acc542fa251ba40f20fb516bd3f19a8976921d5f27548187265cbcfd772fb7810b31eec1f45d0ef2c5fb9ab2504d945b9d557b790bc816235266b5eff49d73acf68d0ef56556e9b6eac74ab0983db9c93774db701a1574acc19eb3748d3c493745a34db9f8dd2077eee97ee24f3d0ed2070776b175275588f2b05b0b0aacf8b8685d2b7ddb5db2f060b3aae0b91ce51a3ebb9d73b6d8acaace6a245f4449b57bb4e6b52b32c89cd9bd3f1ce48b9722b8b215e9c2b73467221b9b5789cee275262584d11dddf6f8c80adf622c4d06b5e25f97958a85f59bee0c5208fab09a7355609f117721bd72d0befbd564c748e412d5d730c89cb98b335c5b5b472e644aad59c1763 (by decide +kernel))
 (k1 6 9 15 0x96f6ab3b7eaed75cacd9fa91eaa0dec6acfc6ea6b79961498aecd526e9e2d191625e0d23ec3ed004dcebc3c5f4457861d745c0ce6ba48ff53af6c91a6b44b3ad49bd339ae922e130dc0bd8e065b68f3af0a39b1f96136cf6ce0b319ad56f3905572fea3bc46d5aaa2c3262b20bb1eed3a1d21f79b06b72fbcb567588e468d1e0912c08ebe906d44e9f30091d2b1db304d0ec977d074f4959eaa1f7dfea0caa81656233ad4990ed22c5603715c141568b51d2616864eb31de6d8778162344b6b54e701b864eb91aa168858e58b9de23c262a6b76f3143f5a0231668b5b9e725fafd931b4fcc4b5483782d069dfe7c0e8b52609f49d34cb0d52677d57e97dbe5c40cd76b73f1aae8f64e7b9396ae6b36a937a608b28e8529a2feccda43bdcff34459a939c881e7d4c4bf4bf7124a40efdf0057eac5c0f5423cac16f90377641723f5f5b668e51d73af7315e920de2b89ee54120dfc65db8295f05df0483782fd9ab3bcea89fd4fbc976ceb9ad730434c16bbae60f05cdd53490666354d2419936e2982d77953bd1dae29e9305867a5d2ddbe57d44bc53bf4beb61bfc139dfabb5e575dbe4b1c69f6d3bd86f6dd19de159701209ae704acc19d5645b93 (by decide +kernel))))
 (s 137 (s 118 (k1 6 9 14 0xa6d2adec417a796d557e6ece727788d56f431ae194396d7e50c2b11a75e8e6b42b91da60f0be8fa58978355927aad86a8c5f3d0ce8524dd2f11aadc8a831355f388d3ac69eedeafe76a00d03d07e615c8fd33b433e58a7c64ce13ae9785656ecf8bd4c57e0c90a39b433a6796ae64f4a055d2d5503b3f1ea7855624dd327d572eaddd9a160342f221c91228568ba74ae47ca7789e59e1f2f8dd9b166cfd68906927431780eb4bd16817da038569b7db9de85dadc9c6b44949e3a166cf9275fb21485d9da9c2d24b102ac7398272f49e2d36bb31a7e3a190d5576913af36e15b28f73cb178b05b0d8ef6476117564a47b1f69760a5d845f577b7c82f82c2f64cc72f5d16bd71e7054719a8b5cb973f8f5e0a865922777b1ca111726864cc5b679a0eb2942e10ade9aa85f059475dbf11108bab52f54d81350b09b43526c3 (by decide +kernel))
 (k1 6 9 15 0xcd507016eb45aa4c926c2e68b78e44670e4e4dbf2eae1332dc9de7974fd42344bc9689c266588d0ac5f3dfbc17566ce1a0ef6927c66c15aa7927ce83f2c7327f9e0913945da0a534452c4b7270b2537a9e2354fe1c2d61a5db24c9fc2b9b7361a2a25a2a826fc5c1663bdbaa4922fc61cd8b7674a4df17d2151362b025b315bc475873a526febc961d57c906e6ca53ae8b11a642b1dddbc4d3a097c47587362dd26cd3ba4d9a752f15845e6c7678aa78689bd75dbf41cc968056578b05f168374e17a2b4fe881bc5ae78f15aae1639b7878bf1bd35574d1724e8f1857958277685f55aaaae9200af8b82c57c45f541ce96e1d89769b3748af8d598a4398a07fe6778276b39ac34799950dd377f4491166c52ac16296e9526c33a625b939188db4933fac5caddba24b9a14e556e8b9d8e6ff585a83a29cd52c705aed3a097f282e4ab72e58727036c4a50f45a31a21665d2404a6181580d92f1227e5e75e862b747272b0be8e2f9357b9341a6da48576719bc5e80d342e72e5d13a3e9b278f38261c8e73eddafd0a4fb4ea3bd26d6f57567e35c9b3727396be1345c34754d16d1cb9a930497713f572777982fbd76cdebb5b9c130e39aede3824e6b0c4b9670a5dfaba5b5a8761f99bd4954c54bb8a977e2aa793b96126c54950e9792a93aa7d5ab3a585b2cba5d2569ea980de3bb3366635bbd529729d5bbe55f6e39fa7d2dccb39589eb9e19b394f5675b1643 (by decide +kernel)))
 (s 119 (k1 6 9 14 0x9535a3dd884f21ba873922713c38889e1c0190d599cdfc90edf21c1e66cc15d40bc1fcf21a1ccc9d2c9eab21bf7a4d36f95f2516d0f9283b5a1de2bb18a44fa51efab33655643a504ab30488da84704e11b38502916982f746cc59d29371ee542de169b393bed3610eabd1be55b9b03be26dfe43f39aea84c79b140f575486ac36556c342d9680ac976915a18ac96eceb68f763e093d065fce52aa2beac9c3bfa62bd5f273640c79b0c8b7262aedf83a5d224c31576645e17aae9dcd66c54e9e8c564a8b9ad12dc9a0d0efc2178fbcd5744d0609b08993a0ccbbc826ab87dfa392067e996b0dc99172ac5f2a820250e6a4c57b800560bbb3c2c46735b9aa8cc6b8cd23d481dd874a1c92cc689c3bb1e97d34a44c39c96ecce6d9c73c70ef25ae7cfacad039fe4418fab8bf880b62ceb (by decide +kernel))
 (s 131 (k1 6 8 16 0x21a25d570f11be54ec5be76fa10b1f6c32649d187c3d8899d6da65d119e78dff0fe736c9b1f8a45c884fc2c7239527018fc583c38790522639a6625e176cc722072a4d962b91f0363cf6b1e790ae0ee4c52195015e162cc523963ea9e4d918e72bf5ef4c2cd9b0eab11a336dbe25b509e4e4a4a2393a93748b2c41ed6ba606c3715866a9c7608c978f2183f1c8dc98ab7056d38312f86ae1d2b748d7c3917516f5313c73d5b0c8b3556e0a6ceb6f9c8e6ba3e1da44b1cfd7827175623c2d7264249b7d3e162374f8790d0129aef8335bda49bfd6436b355089e8c4bea75b74f879aba6a9c8c212f1546c77c5d664cec10d227e36e6434e690cb2591e7b370f36673487a374bf0d5d992f9dcb9091857959cd53ce6a9e4db39a4df53e89c30728dc92d4234ac2fab62ceb (by decide +kernel))
 (s 97 (k1 6 8 13 0x9b5a3fb4da1ddb9d272ba4f0f6a069d7f5f5c4de93749d18f9264b75ba8d106a3615369d76ff160ad3bfc316dcc4ba48d7f498ec523b9b9e57356a7c34cb015aae36f9266e531ae737cb89fe9c2c56e8c899d67963d9f12c73ae44d36d108ad3f7595c69f8c39c8e1d3e70af60c7dd0a45b9173cb137314e5627a4d859187349bf7a9fc33acf38443689e5fc0868733262922e29cad26dd22b93698bd18a5862912e03686931a7e37674a77f9292accc8a904898560aea65dd7f9dbeff367f1543ccf305c07e48bd8c59ca438478cd9a726ec62d870f9ea5cf3578ffd495b40998c52f99159b2ef811f22deab72629722774da63f4c9dd9873ce679f6e399ac00b75db75f0efc3a5abe4708f619a34f2992a716eeccb357a3362f4703 (by decide +kernel))
 (k1 6 9 13 0x43486bf0e99aaaaabb3c2c472ac58644f8447fcbe459be76ac6e5d102e83698f91ed933fca33ebb0791a6c5c0c7325ceba2f5ee88321a4b9463e068cfd2792cda9039c8d170886893453552623fcc2daa6472551b50311a8791b1695d564348b967cf43ca40fe992ebbb97f9c4a8727726c93afe9a1e16fcfd3579ed220b3763a44f048b8d3c6790e72340735cbc9c87aa49f48779191785b0ed287c2e45039586a57d66ae44db5dbaa4519a434ae06a1f1745bec079582e422723f9ad5ec1cf9cf6c97d1f52562a335068caef24301e162374f0c25d7c221a4374e45d121a45b1cf536e625f021ba721ba04644791385795a2580126f01a2cf8a5287e1873766996a2572e1e49a3fa9f0c66d77f5b9cd56e34d36913f3ba728d44a12db9eae07ebb7df296a1d72276b486ab31a61cd36912488b25d2b224daa4d14bbefc0226d1ee030acf2a5c69d290fae8c12d1e572362ceb (by decide +kernel)))))))
 (s 126 (s 121 (s 143 (s 141 (k1 6 8 13 0x864b865065b44fd41ce522a2a34e6724d26b1f9469e1639e6e2989b5cc57d21592ec54bb744d06258a9d26fa2f29a2e04f1746094a83a724d4f0cddff569e5f9e0c39fa5fbd7154976199bec7f45d4f15acd976c08838ac46a25abf4996c42a296e72422c3b9e70b21b5cb5b73babc5728d3f18ae1f0a35c09f7341f172994fb3227db59fc2f24c566f94fb321b24f99c2c50d0cf22e2ef38b97cdf6fbc563ebb68963c336fa6b1a744c87f9e64510c5cbcb3dcaefab37e62b4292b89bfdf1364d31fbedf611753b9db8d6aefc8aef215b165b7a6a56ac55aaf85fcafde2bc5c57e622df795a28d7358a6f391beced74b64b25d590839ac69a53 (by decide +kernel))
 (k1 6 9 14 0x8afdd802a371a792a8738a6642da17b0ee4a7dbede2364634d29de76905ce6cd95afe28640aed76f4034c66ad277ee5ad5a4ee61b05d9a64ee6195ab0db49cc199e70f4137913448d3618979b6e73664ab3e3bf4a6a6d96ce66cb365957b90ee9c148d36cfa50e947e7e9b2cabc4970f3c5eca3b89d398d18714e2b45c3ff578a45a01596d0bf1337f72f6e04e6c394b1d966fea7d4aa8b0e8baac1e44b5a7330daa852217d179af0b2bb7d96dc2e7931e2b00e67942bcc1e45d4d6baed8aad20aee24c15362bb162a6368bd0f0b11a54aaabd4c17069350ff599344b0e6b1a64314f316ad7cb550e7834566f5af2fd3234cca586640aeab6399bd8e2bccc556b21b67b1e476bb58970b837cfb3e2bb0f66a57c5d694af99b32c1b15fcfb2cab8af150e44673c8733c96d31ecd41dd68a57b17b36cbf97ecdbbe820c56a518116b5f162cc46aa91cc9b65b34ccb257a0e83668ed962f1ded43993da647b24a9db34314f1e43ce8365b7faa91cd4c776b47e2ff9dcedb34ded71ad978db347327b4fa9a324850268c8fd52449b2caf0d1d6b4a6c935b2f26e4fdb2c5e2ecab51acba08fd49419df2f17b523d97d4fc715f26ef20871ee4350fcdf8f64a1d97a94321993355ad3a1e140995634cb68d3bba29dcb6a779ac68acd563b8d2d7e6a64e09a2d99ad4127ef24946f0116b5b0c6b (by decide +kernel)))
 (s 103 (k1 6 9 13 0x3d4b28711a94f6fe666a637c89fc94afcdf6b45448d7f3b7382e2c59d8d42e046ca8d12874521f330da824e40c68a8b2dc86a1c4b6e68b05f164cd144f2efc96ca5e27e56fdcf29447fea715eaedf8ab7fa44f466fcd1516898913385c6a0e4f8529f8d59bd708d116e4168f8f854503c4b15a1cc866a83c6cf34622543804e4b952cd87d0992c1fc7bd5332503caf41b27e2e046a6499e71582d51a531ad86c5f1dd0e33500562b518437cbf7a6ef9c0cdccd51bd9694eb28761a8dd86c8d29829250727be56b9178dacfc9694db9f8c86e77c3b66cfb5b359371a3f344cdfc4537e844ca69d729a35a53d1c8d7ee871ce8d723492653529e564926f27a2469ced0afd679855ce660b45cb8db708e9a32435f5344ce422b44fd713b6dfaf81acb4694db98974b6fb8d666e77d5dc6987d16ef958d1122b93ef3796ef24fa62b5f9a5331b7de38fb5bb88c2b15be71a61cceb (by decide +kernel))
 (s 118 (k1 6 9 14 0x6af7209c782dbf54fc9a1aa8d764a5683e2ce9c217a2e5e79eacf2259737ac322a2a9cc4bd5c57e7dce1ebc668650625a57e5fe75496873ee634820b3d54a504681f7f3c38aa21eb551a7dcd548e1dc4b543bd334104c6b15c531eab6646c377217d0ee76342fa09ccf9f966a1579bcf731a4774a68a2bf5e6b7212de6e8bf4ecb7d59a812c6f51a997fa416c3a04b63bb65a982f5683a26aa42f6a53f1a25b42f51f2a0fa68f73c85416c312deb44098a84cf6946fef0dc895b494862394c370af268379beb3ec22645b0cb69f7cce7721d0c39ab38489d26917e90db65b9129a4d23c26e0eef0411b648982fb924e9a5625a4db4f8d0872bd1e5bbf2e57234a7ca5df3afcb7cf8bf1f67b369bcefc4447da337d9c1725ac26b11bed4acc6cd7110a1b2488c5c73d5a4d1be6f25b37913619161cceb (by decide +kernel))
 (s 98 (k1 6 9 18 0x1f6fd1d2127b9ed0c9939bcef11aa49bc2d966a916737b0f92852916e17c960d86b28b71cab31a9ad877930ec5ec22bcdf756fb222397cdecbf7dd62cc3394cac26f32e2afccc376ff15f6e44d598664a52c31adb987324987df6d17fafaf151be6b650cc17c4cca1394e1ceb28de650bfe6588475bedf6ff97e7994ef35b0db990fd5806585e42b842f60ace6bc5af78662b9d7790e749165265998c804d13d431c16ddfc2b9ac920a64f92f5937fc9d6fce09d2656d3137226d67de56bb1102b0cf178a3419fac39867ef5063f1bd7fe78988de20e1d643bae499264bbf046b7349b25e92addf9f56c362ff19449bbf32f504fab61a41805566c97799c5cac54ef8192df188d8a66459c176560aced7749c5cac96f8c93997be09f575ccbb7996e79ed2ac3a62e25c2612fcc49d5ddefb44ff6f9983cd6c39e78ad4dbf88cbb2c5ef596daee3c8271e2cf56990ce2ad5fc753d6acc5493d58d705a0e18592e0b4178988f326b459f17d582d26e8b85faf1ac86499efd7f4d4ee7b4cbfb3a2e136cb705e65f6c5fc42cc39b0cf6d101bc1e0b41bf563341b873b48f7feacb41f69c2f5ceac99856b5d268b880ca176a30f55ef0da65c8b8731265b5002d3a60b7d6ef3734169da3a7dcff22ce0b35bc7bd5e4eb35bb932fb58ad32e1cd06d935bde449191cc3215bd72be2f6b513329b6fb3ad59bf305bf9167a37efca3ac546b05baa1dc599ad13fe92b6ff0e675c5329af7837460e1cd59cd78a65c469d3bcbde75f15efda0e1935661b689e79d0598a8abed16457058d6b5a53 (by decide +kernel))
 (s 128 (k1 6 9 15 0x3937799e168bb66142b81f97c9f2c38ad9db2cc2b7af1682a99ed6a73cb8eeaa679678bdce6b45e3d5369bf56da638a634d96a2a2c0ccb4ac66cac120eeb3a6135136df339d3adb0039e59adf3d2bfe42bee689b6f99cebf7069e2eaf11d305448733e7758b3c5a03343b85f0b72929d6db7f9291311de52bde44fbc8730afb9cd7f90be2f19b3c026ac1f29299d34ae542f9233caa0cc6c90e69be8c39dd60351406c5321db6d4a0b319bca94c79b660f94659d7bc9801a83950e45365166d52a75ccb8aef3e0944b0e5731a675fe50929a76cc77f08344fe64fb4de1d2b25555193b33a2439f24fba0eeb1ae46c1077bdb178771286e2363fe79287bacf98a896e63b88c20736a8245cbf2793c4e866dfe724f2ba4c1d46f9ca46070b1de54461ce1108c82f47c9a2f4981a0c2b45c89b506560ae5e06c374e44a0396ae6839c978a44fcd0ed2751dd182006a57a3fcbf761ad5aafe60735c9689f0a3cc82de65138089f1a0d29ab3 (by decide +kernel))
 (k1 6 8 14 0x42b64f96a65fcbb5e2fab49ab4f4b5855ab276bace156adf661bc5821250f24bac26ad6f9c583f6bb5e2e14f9e2a24b9f964ce15b2b5f57b5bbe0bb7dfd6336682fcac4b25bb7a28df77a0d553a6b5f17e349a178cdbae068b77d24422c55d7d5a28ad68b75f1613678035061344e03507dce9275d17b9e9c6980d13dd725cac9f2b27f73f53ae89ee634fb2196ace8b5a53f509af5d6df249fdc9502e81af4ac3287bafcbfced72e1d006c9e0364fee6995ad125575f962ce7285ec3e49a668b5e848af93430c91ffcf51b14f5f2dd11fdb6ed78ae1469f16831adb3e73ae136f9b6746f561348f64cf95097def274e2b46fba10b833795299d36273b6ff2172e5cd9ca13a1790c98fec804d0674c699d784ccb (by decide +kernel)))))))
 (s 109 (s 135 (k1 6 9 13 0x3956b94c309689d6e6340b986fc6f5c1416a9b9026c316beaf2912897a795e7c5a5dc39a2443d7caf3d8d401cdabb5e51230f1e528ec7f9bbcc689dc9c8d1487ed44715b37ab209d798e532963c5321fa28976ac39e678a09945b61265e29926cbbf4ce86059f5709c2f894a308a665c36a0ebd28a9618b30e7e992f0a4db7fed625d69e246843fccd87ff994f6282cd87e35ac8b41b2491bd598d5cc37fe7f99ad862374f3aed61b9256fead062373b8b3fbad70c9d2022685fa50e25e48b419a75b99bd6906230cc5087e5b56fb0ec53fe76a2cd86458666f510f5f090ee29a2f5f499a51a3167490220ebc9546d5a5785bac3057088b92b9ec50b7b58bd3b92b13f1d6589d44a3e45ba27c7b598dd23adb2b48972715b7312e46c564d026a113543aed76f7c9a9368afefb5dad46534da75896893ab5e26a3964809f8f2b3cc171531b25c17727841cd8b (by decide +kernel))
 (k1 6 9 15 0x896bd082b55bf2eaab3c2665c268b91c15f6f8d29d8f56ef23de44f0dbe35ae94d8b1491ef3a70231eb5d29c325b933c8a5d466b1645b0e1205c06a570ca409e1333c8936812c655dfc81362e4b01b85e425f0364f9045358e48f84c976394b1c8f01b25b1694e066bc4f93bc06f5fc5acdd39de434ac9245e16d9506a946afcf04d992f3b9344a52073362895f33a5d198b7ab15f1ad6458cd61aa45c8f4a6e491a260913e3d51513fcb154afe3aa6d983d187983f8b5adb29b54eeb65d8725c0d12c5f92d981b0fb307e5725c9a252bc0ecb6236c635a27c18d96e27d533ad8b0c91ef919a8dd598d427ce7590e92293bd810ef2b8badac7420cb10ef6023149de9589785e96336b9d7e1017158448afe64bb1e122552c30ee1943f25864322d5990de3c59c251395a2c95de89d3e50ab7362c4b44c0c5649836ef41e17570bd7baa1e4b167e5c2d19bd790c9b936c36ea4ccd40b61917aa290e7d575c30be788a18bc1fe58f61fe68bd9ff2c581392c6b19bd5e9056ee27b16c321bd7b011fe58fe2eabacf2c901b37c561dec7aa935bbdad6ef15e1039b17259d65ce144e570545cb6873b3fe6ef919a9ad63873848ad171afcf306b439a0c8b6cd9e96eded941e5a2a2c9301661ce12342c3191703464ee4ec6865d50644dc6f1792b743da66aef7e50e43b56ec322cd690fdabcf75166ea35a1c47859f3 (by decide +kernel)))
 (s 125 (k1 6 9 16 0x32ac23cb244793664047c951f991e255b8776391685c288caa5b45c4fd5da68f742039b289285d79e84d5a89c8882ecf0b7cf3a6541517a4ab039c8c336b7af2ed82d1735a0cfafbcde7b9cdf742588c160b1cb0159bcd9ce582b30e645a0c0682a162a1dfcad2d5c9e94ecf4992028cd0e685d27afb3a2c26b0ef29164b763ba870eb31a5344db9d18ccc5712a2fe5beda4c538531e71661cd0645c0c46e9f27f26866b4ef35afde8e6b793e58578bdfee832f11a2811cafb9cd66b42ffcfb218c372ba1c90d361a75fc82f45b6dabe77e7439256723726b982eae4eadead060b7af75d2f1ad3f4f9f008d82d5ba1d695b45bf54111721d77fd491745b45f488b589d24b990e9aec36c322c9203487ea4add29f5e190ef0f8e0849b2ff5e1cf16311ba5ad3d4d83a31a3cf4916c3cdb0c1ae537d995634191342c7287bedd3f96390ce9e99a136519b05a8c9325c66e0ceb82deee85bed7efe5a0eb3d7f95a60a9689410e7ab16dddee121d837af4a644b0dd2d12821cf56a5b0c2b89a75ca3e6a334d6df7959ad1ac4b65aee740e7a35eb924d66bbcc9312cd698fdf937e5f6039f1369b5dc68b8636ce6cd87f93a51be7aef9b3fcf97693accf91d4d7dce469d75e23693ecf2889d8e93cb4a3373a4cdfc5d5c134188d26925e8db90eec34e54688e1224c99a8d452ad9114b65a4892df21693447ab44ba1c46f57866dcc4b1c8e6c362350eadc7fe39b0dfa73b912ef643b0e6eb0d337541a9e6b459ea9ad6a66b4c99ae9f63cb266eb65f5c9d76a66b4d73373bf2e3998d511dd088a8a3fb45aedb57e356705d0f0b (by decide +kernel))
 (s 137 (s 118 (s 85 (k1 6 8 12 0xa5be1d50786cab7fa7059e68b9a986ebb113ab3c8660956cb3ccd661bacf8df620c898d04bd509a758e756dbe167566ccd7555bea9b341b6569be52bbe52b986ec28c5b761b09a3dcf29dcf335b17d9503dd16f8c268f712de9e286f42f167d598d16c9422cca2acd1f2d8b7db05c2b82c99b6586a08650cc6957e5b84d3635330ea5751a2df18e6a9e97e625bd3d5acb165ca1d9624a70857059ac1fac2e1b2d50b875bead84599b34a6d931a44e52a30afab52f06dcdcef04e06c4d826fcec7a56fe60d3ada6e9bed1fd9334a6b97eeab37f9ec6d933d53900a53437436bbeb55eae61fb29ad4b5acd9fa498ac7ef39f3d8df6a1f54d86873c9a37c2d1a2b382643cc8d2d3ace5261fb7fda4998d1f98e44e6350baa6636c323cce44e6c341087e565897c3 (by decide +kernel))
 (k1 6 9 15 0x4533d669110b61a8741bcc3ac4695393bc468738bc328634fd229f3b171a636e9342936322d5e5d184dead064ce1f4a1e3358b88cebe5acf563913b1341e57c5eaab12fb4f019bf9ca6acc098cd655a6478a52b0cfde4dcd6b13119d6ea3ff9cdded5ba0d11bab11a9ad197abf1ed693365626348674321fa5cbddfd0ff2f4a1e22dfa67b249ba9ecb73424fc7d356ba9e73d5d88838e7e9f48b6d15475e24a5fa47f08d9a1a43b0d3ae39e5674f33d4da0d155cb902665b7f95c85a2cf2f7dafb7a9ed0686be44ce0ba268a27454ae80978351b6b6b7bb18da8d43c4176d4689e6b23d13485cfdd6a9cc1ada789f3a2f964cfa98d386c372f91bd5d6b81391bc426f89f1f5751f289fe9f19d6c5a53bcb9764e5f25d2ba08a2df5245cad555529aac8d4a02683f1893c9b2922fe366b89fd1d6e373bc3286a34c7fb5e9449bac8e5e2fc68311da89757b5eaef2b562f39ded7abc8d976ed50e190279c4864a3b2dc341c9a17934f294dc12cb3cbd4d11eefccaedcf8603500f746126256fcd155bc295f8f95f995c4fe5f19d795b166cd96d3059973513f975efcf54cb9a897b216e737e7c9ea19765826a74b0461f7e69ce87c965fbec83360b3268b4c7f246a7abc7f29cc9188324dfcb56629366fcd0629b4c16d4adbdc43c66c1383cc9a8c2b (by decide +kernel)))
 (k1 6 9 15 0xaa6dd6f85bc7b005e810c4eea47a3a2d51a166b45bd2786337afbbf0867a3d7adf63e2fa69971a46944ed5630c89ccb47af22c9990e14e825f052d25a937ca409759962392e1ebe948fb5ccfb522c466cd066a8a47e19a8964dff3279d6c5a29a9b711c94128a54389e4944158f924c9da1982ca64702d16fe487c322cf305ed46b5611dc697652056ee2312ed4686bbafd0ffc4705dae0d13ab344eb0e6c5b0c46ade8b52ba8e14ae679c80dfa603505a8d8bd809e6b219a8ac3313f6542535af874ac753a57450a14a74be753b0d6b6c8ad11a13021d8d7263446c7bca5319bd94a7c731adcc55413782cc6d96cb67a9f0fb295e0b754a4af95ad6e36928b7219b2a125169f0c561bb65698d417394acac86c5d5355ece9ea7a536592e7339da7c942f489fe3567e913ce9de5684f6a859b39cfe51eaf699aa1fe4acf546b55599d3c2665e29ad13e878a9452f2f45a2a1c0ae19f242f3620c46e1c49a42a34fa689e1c7e725c8db397a8adbc90668744a128c56142ee77d58ad96ea30f0e1d2b8b3a9b0e0da8ebada47adaa74a6ace163c2858ad119b3f1d8fd277d172249e894a68b2364b44d67cbb75950a5a2506c9ea34a68944a5310dcc4b8478a950fcd1393529b0d53ce9ca48675a28f1155ba29337e62b54f455074ceb12eb28793d29e3cac544f0e5e2a435ae94df6b1c2b82c5676df63be39b0d8bcef31ac311a25009fe30e6c5b93 (by decide +kernel)))
 (s 141 (k1 6 9 16 0x9593c319a45f2e9e47699240dcaf419fe922c3b9842f9586e9f0bc9fd32465c0d22c39984a7690ef85ccfe0399bd8e1dc8b6c87735b84e46836c9aa5762ea9da6574203a7391a7f96388567273552452ce57e31cf9ed444a576e7e35291de18459936e465625a262beac8c39b16e4cf3e4c7ada1df84811d29121e34d1f08d77ef244c39ce65223e1ab364e9df8334b397a5324a1fab7ca0fad188d2b7cc8cbc4f0e2e606ab039f0d8bc2cb295cf30b44a4e94cc7398529de52b989db44bca962790d8baa75b7cf67754aff43679e475b52924a7906cc9225ab9b7cafc6c5b938489fc97287fa58573f212d66a9ecac27234eb9f0c369b71a21f09fe69d5bf085bc5e81b311b4d36fe917fca639f0d862b0b51ba5362fc785e966b596d8e135baf9e65bab1e4845fe7c98e8b648440efe4c722d168cde2ff3c18623c2d13f9c3e4bf245b0d130c9f4a45b0ce98ad065616792c9703f2ebf2d169e4c71d7ee70a67c556dba3660b45e6f92fcba51e61e44d347b9ade1cd6c311a0c66dd7152cde1de1b8cd13e109f2910d4fa0907322d87e9e3897921dc698e52c78ef7b48bd863b539498fcc6cd3730208c39c96c5973 (by decide +kernel))
 (k1 6 9 15 0xd935be467a0ea8c943b252875df9864e99b5f8d4f1a1c49eae50721932d07404785a6db3b2e5702f0db6d270a33a185e967915754260bc2bb77931c42bc3d1e1629aa0a9ad33c2c6b3cd8d1a58cbf8616eae4a50be998a6bc3ca7858d664d72c75a63c57eb8a91e94e06290bc52a3e9b93a50cf00ac57e98aa9e741546625d2b1f8bc2c59fe6f2d96ad400ddbd8b453aedde47e3fc8d20bde6c6195accf99be77c89723439b16d9cbd26f56a31669b7f217b170b9785cbdaecab1499dabc2f964cf52a18aebba8f36192d176ee8b59b7204e1439e73148aeb3ca1a49345226c915ea9211694fc69b76926e174199e9b547e90ee4599381dab10a4abb56ae4cf26d2ab7b5fd2ed3ba7f91e6c3d4aaf1eb7c3978f714bf3d2f29dade2b3aaf12d6aa4dd61c3a3ead2da9d2db5b7c0670d96de4eb833e2d59f8c935df0608d1cd00e7ecf73f9fac69b8debe8ba9e7424aa91e89f8d54181cec6aa47556e62bfc5145fab6c80d0666b44f2bd2cc688d6e67b61bc8d31f890cbead9395ad664f0b3670b6d48071d712b5e166cd9287206ce3e168fd69e493859333ca8e3f2dc490c971ad9f09f99966cfab28ec7724937c39d644bf57f91e60aebe36c1270b8e7d5c051d2ab7fcf1cd989722d860baab5a658fba85367a3856ff3ed69bf4d21a4cd07c5da54f53dae166cfab1665cd0b (by decide +kernel)))))))
 (s 96 (s 121 (k1 6 9 15 0x43bf4d6efa7a3c38458345c4f0e1f771b2dc2b23fa687792cc6790bf1788f217f8de9fa78feefc341c9c6685e478a453a31c91e15acd92db99e6480e823d894bada47b8d62d062592512e348b927d3dcc9eaa158cdf034d4ba9b5b6b6a9497c5e341f0c068d763c0f29fbc5337a97c525ae44befb7fca6480cc6685e44c8b0e7b5e2f1c66c50308bdbc10cc9323c3984d4380abc66c20319a608f41857252381d4d30f8d3d3dcf489635cac971be1be6d92e83ccf17ccd0c068fb249c7ccb506688c39e8d32209438cb94c6b9acc6b8de2e0371ba36ae468913c9276df76bc069d3f4f0d0665a32356695735a325b7ff30c4f25bb73cce67d9e662f9e7c394c316863679fb03992cf7f61830f8d3ab62d72b9a581f5dbec9913657098d7996ef2b79ba5fbedff2aadc99f53966334b6872b3f444b24edf7f782499d2a9e190e1931ac4bd519bf4c3379fa5fbfa9d17c55db22c867b7af23c53d7c972a2b58fc045d258f93f3245b730e70b1f073db47ee736fde238afaf22d6b44b1f07026c901be9a4f56b4d8b65ae32e13e21edd5b871ae8b653ac8b21ca64f510b48b16ee98a51b56bd05a4ce8b62fd64f63fd5ab8244645b733546933cc8beae93f7d266b073c06e2b46b0e7ea19538d02885aa6ee95bf6b85a178a6ab3e5164b70f15fd6458a62f4409fca2c8705e8c92454b48f249254a2b1cba746acd8b7a0e7335caad1b1e44dcc4b41a14e974d96d8bc5e2fe912c59c8819afde47f10d2b3991ee794e6b582de225a093ef158d71cf4705a0c0b (by decide +kernel))
 (k1 6 9 15 0x6370ea209c6c304dc71aacc59c305ab40edcc6b6ac32478668f5392827ab22cf98174a8741a81e8078658c1204da5aec5ba9290c9569a2b77d3f0d1439a0d03fac937a7ab50883ab22e12c5debb0d43f56a336689b7acd648bb490fca9abb1b6d84cf7e083557aea53dc9687374f025a9dc39a0ec67944b1609aa3611f3cd12bf85a74f61d36385315e130e6833ae47ab3dc6bc3d96eed7a812c387cd1aca1cc9d2f7bf751a17d5f643287cf14709326da25dd5f9f5ea341c367ec86546a5fe709cf722cd9ad6db6885327eab77a5d1cf722c3992db3ad725a45ad605f8d9efc7c2e79b3c051ec9daf3ca189608a769917e48a79ad3649109c06b16f79f0978f37d8da5ca724c5e67ef421173cc0b47b3a3a90ba5d14a45eae86ae799b32197305e380d4480ec73de940fb7e281cc6c5e9f0f1ef78367da7bc521951cf3366b5b6de382d5a316c90cd2f54f362cd9b27b3a9d1ae7abe9c4b0da61f9efa7ead8b3af9251fe4cf702667920149ceedde9234e1f531f04b4ec643aa6c946ab439b709b2912860a4062355bea99363d3980d4e0a5079cc368a506a3ab36685b8dabe4f05367a9219a96414cb506cd0b84a1e590a3cf56231cf9e6dcb9a0cebb5fc9b0090647d24184a730ee85d673383bb481dab2207cf51ad7633e703 (by decide +kernel)))
 (s 132 (s 121 (s 103 (k1 6 8 15 0xf92ecc373ba535c8977e20c36e779a4e29309a4dd5859d94cf3ef85a3cc7376db6dbf784d51a0b660b5f9a2d97eafa5aa5993d1fae668b1cb5741b735cd2568432cc2539db7fb88374a97dbc83a76f41db36c82dfae9b9abf1a99923a9710c9c57b5998eed44189795d243690f56eaf50771937e45fe9a2cd72f051a675a93bc91c09f561351b9d76c90f4d1664e968249b8308bb2e88eab35cae6b158ad2c99133d5b6f994f3a2c6b81b2d2da660370ea78d5161368bd384ed80bb5c598d1978afd317970ce75873 (by decide +kernel))
 (k1 6 9 14 0x9af9267d62dfa896061344e83bb8d036b6d3a7559ada4cf26bcce64e9a56d91a784c723497a12fbcaf51d3a2ccb09a2c9a1ce1099a7258a63cd7287dbedbb250bb974a09795ca44e0435a6b74e3cda929c0e461343bb8dd13cdc69d2f2e4dc6cf361796ee2304c1c39addc6fd7aae40da27873caf462addf36eb01b8d077d1cd72a0dfe6866b9f8d06fea65f036d5fd69b69294f2b7e6ace146f1c56e1b49bb9371b001439b0c1446c3654e9a533dadde00260e0cc13070e0d78a848abee9d7b595e8f32dddf2ddc399451b7e60eab4568dcddb95c0d3b9036b73284f251ee27c0d29b6733a313cc073d2c8b35a746b499866fb8643884c739474ef385cc1736da2b7cb0cdf3a4d646b4260367874cd60173ee735cae67d506571ccebd2d801ceafd5db7546bcad09eeda5a359467e60eab2cfadb9c27d7301a3df0f6cc969d047e0370f6cc59d2d6db458d7a5fa9979da354b4cbed3426037698325f5b66cb3cbed1dc945ba3312c06e9e060bd59d30da04c2e5cc69fa52bc570da3c22e4a34c59be7d446dcc73ec1ce8c80e6f7e391a6d31a12cc0ad15a2016b2dea64d819fd634c261cc12d7f4d84933fac123dda86bf9a2111efa5913d5d38d3819075aff6e04fbf55aff6e34fab7ce9edbe8a4b60e8059f73b1b4b62b402580d61b94cf21b74793fa67994610fc91675e134604af72b36836bcad59a93 (by decide +kernel)))
 (k1 6 9 14 0x212cbfc3bf53f9a2e7bfd72344f7afe90e6c322d172f04f56e9b6cfca3ef28312d49ba4068371a61a25bd384cf7ead46294af4a474a30eaf1cf9f85f692b9d79963d5ec7c4ddbd2aaf89be79d694f4b752552e44ebddc8aab4a749fcd1689ad61916433e799b2fb1e7963d29b64e98707274291aeaf12a2df6e668f52e2bfc22ce9c571552283ae2cf521c20d59f385a1ca490d2913506a775145c2deefb5c24eb5268faf1e39fa9d3566b58bd1f973ce06db7f2c7f252f3de1727a5b25b6f1cd9928acdea4e1a3f7a28361637ac8754ff36772eb975ebfcb305b70bc0db1e0f4c61cd8bfcb1e293bff2c37267372805e84a5bbe508fa5527f962d86437add5c6ab03bb1c8ffcc5ea4c87f9639e469b933e66aa0543b9022c15499e43b9035524738262a478d32553e07e7b87dcc799e39110e6ba480d3a66a6a45a8c1aa89e63b4f15375cf11d6a4ec75931c35ccbb1cd6f9e2c7c993a661946e6b787aa035198306bca61953f88eb62e79973 (by decide +kernel)))
 (k1 6 8 13 0x61bc7f50b01549fa43267d2c8b85490ec355b9d712e468b3dd1616365bcf3450ef7a2937f0bded4e73cec735a2877bce8cb4dad344ec1eb4dac73ad49b6d6dbb582439636db599eedb6c735bed13f694990f4baa7eb41bb2d523558dc9693e22b1eab919cd0ee79b0fa903b8f394ca7d998a1c394a1c4fab63786c37ac9456a9bed7db5db9620ff243f45e1b558c548b9e6432e6136bbff91ac8829066394daa4db2c59cd22e290ef5dbe6156cf295cf2e4d8b39d8ecb3c0f2b362b8b149b934a12a3018c589679d0b35c9a8ed39933eab84cbb16959e7520dc8f1523c39baf9694f5247b933e6d949b85e982495c89b6418e5df9fa6e845b97ef272da0dc8b726737d33791694d866a6a65b674bf2479ac8be00e174da25ee74723119d703 (by decide +kernel))))))))
 (s 119 (s 120 (s 97 (s 135 (k1 6 9 14 0xf20176f9ea5d140d0aec9dafe4ecd6b2522eb433c8689a8240bda54ea59937232ed9824ce144572e15d6bbdd5cedd56fa268b77a130a51826ab66a1c80b38cd1e8725219333535854bb1c2144553db3a2cc9c6492a78cd67cc5b341b9665ba63bcd21d76b7721f6526bb35ac8bead768362eb5663264ba7be459c9f524590cc06db0a37245a3271e69912e2ce147baa332eab51a5df229bc32a79978ca8ba77596d82f2919a14ea8c68349a61935583372e06335d68b539adde336c70aa38afb317b9e47b55af45b5f0b00d779a09ac06d1ea3b27a454ed73bd67d975c6d8da47bf2fb375ed4198931db05d33ec412ab454ed98edc9d74e551609ad033b260dd604fb3765df2330ec90081b466a73ce6bb5338dec9f6476a13ce72cc368cdb6f6b74d39dd76381aaaa5d9d975224e8b7482d17fb44bf5e84b1d731da4390bd974c8de24c59c8dc1e52350bd93dcee6eb624dcb99a59aabf6ba5ee992a136da85caa09b56a3a5ad5b9160eeccbee6af6aae09761dad773e78943ba419b9645a4d7bea816c397d57697aaa7e64cf7305cab85c6e4781a0df1bad70aa7813cb75c263ff668f7d33a4ee775599374dd437483b5aa066e5996e3 (by decide +kernel))
 (s 147 (k1 6 9 17 0x15207b9a0ad690960816e359b55b0e61d33c2a2d321c4d6aeb7bdf295a21a0c15ebc8140bd20507672bea81a8771ad6caa5d95bc299824f5fc9ee3dfe4b5a0e8b51c2e92e4c016db6af5af132f898f932dd6990ed5e80bb2b790f0982930d4ab54cf3a2ccbc712cdde5c00a16ad44e7831db6ae33182ad5ab9ed768ab55cc5406b4f3691743ea408f959f64b3acbb16ba1a65c87feceadc759c389e2b4f86351b8cca681e1580ed4327ced7127ce598ed0c89f9b6599f3b26195bda6d5f8c21b53a1a65ca8195a3e605ad382d944f305b432630505c3cb305eacf982b5a0d1429cd6bb7aff6597ba43852e6fde1931b8cd49bdad56b4ccb25a093ee0902e79f6406f567dc0bcb0cbb0768166364c26eb9f20bece57035c75974d1752b2cc756b5a8ec60bd7b5764982ad76be4bbf95cc10ca98b78ca28ce1dad4dd9e3d7e32dd96b5359b71bc1e38c57566321d56f93381f592edd7e2d77f2d0e8acb756371ad7736e68b3ebe8691783d0602e68b2f3f63af7190cc9b16e96ae640500ea833e7079ad7619d46dd7abc8625c2b433f6486eaa75a20ca9ae55267aa1adf1106ad5e438563d4f010a83f268a6a83d9d9d1648c59af17bae3680e59b8e462ba7d5ef92dac7aedb1b8df3aa059f007e5ba4003458644f7aec7bd9966e99aeaec7697672106190bc983dda9c9155a6f5967b2c712fb39cee3b875a4813da9d57aad454d66eacc990c96ee5ce19bcb8cb3664ef33354ee3c1de4102d262a25dcf9cd53d5ad35ac8b (by decide +kernel))
 (s 153 (s 142 (k1 6 8 15 0x1191ca0d52b4cd3bcc956965becc651489c66876ba00f0a2d382e33edf419f2b53283227416699eb4fa98964b095a654ee6a772532d15f243fb0da322719a1c0d15c9147bfc48a142502e8b35a336a8b563b02b1c16336e680d21da0cd44f02d19964a15d0317d5925cf24b9fd58a56bc51dbd5d401a15867c95caaec9cb314eed749564355e22ae4941b96eb2374ad625925a9cf34b17b961b3c72aac06e82cdad0cbce76362f15be7c5301a15816e335a8b693a669b2db6d34ed35491fdca2b0ab6705ba6cb9a5e9f170a71da519693a703018ed73dafb0f82e7816e914e8b2df53834953c572c57aed9dad52650f1dfa9cb8aec9c2753a23b45a0d4c49dab9cb28c81ba409644a45d4004cb37d5996eb07d4d81d4d719a60f35b0365b87e4966dc71cd699315c06d9057d5f96a3 (by decide +kernel))
 (s 130 (k1 6 8 13 0xa4cbcad2d7c563b5f205c5feb7c8998cee57cf6bcca26933498b23dae40056bb742a497abcab664a54e16078bd7b8cb36a915b6ac982fa88f7b37af46013502b327036e6c100ac734a342f2a62d11efe25b9966527c81645d8eecb474ee7cde0f77d4c5656f903ea5c745d8f40ac705e285f52e74e6c596d9bdf2dcd196350b3789332dba7a314b0222f079b53925d0e452bdde168961403850abefcb1c7a913eeb53a9b6a084668e460c262f0445b3caed365f2dae56ce0b49a936efb6669ba71b4e982daaaa625b4d74c5654f798adb1a59bcab48163ddd9a4cc088b7cb96cdba79717b57d360fb1b3cec6d5665ad3 (by decide +kernel))
 (k1 6 9 15 0x1da178edca63b6e7e1474f4fdcc570cb9ca9e9f55ba78fc78fabe46998144f5a0dd68aaa7986568a95ae14e32b5eeb79c0750bd4ea5cad81135e84fdee192240e8b8cdd13795b2b6f9c0aad4bd1b29adb2c2bba47ba704facfbd6f37487e2cef1b9e2b5759faea575c0e49cad31d2b68b8cdb32b75eefd90ae51fa2e49058cdd3f291b2de44d22db9b2d7a44a360923f89853d312e14138791a5c0c063b5af1dac7d70a3a3b5abd50ae2bb262926fb4aaf5a23bd9ae912cb3031edc21f82b32e56ef8bd3317b53126e34a309256cada276c12a2c4683c553f52a781814117208168b04f8bd485ef59e64ea7eac138593c0eab9da0782d5a473d4ea72f24de1ecafb7d9eaec6e372e2689fbdde966d9e09c397a95e4b6d314b22ec6970b0a3db3cc7751b9f794c91cad95ba3d523f44ad0ac0609e2f4dc032916598e62df6faac71b4016d8a0cef16f53dc997b2c015a96e302e36f0d73c9e29c2cf3e2ea7911244f43f658ac6e48b71d33d4dd3d6ecd769376da33b5c812ed26647b0da33a2916ef23d966f174faace464c1a2e2451c963a67b8f3c9f13458592e0471f538406fd166f0056c994f9719dc2a97191239e8e460b5cfbade703f2c16a1c89d2e314e35cf1f2cf2d7c57b34f315e25426633b0cdd0023dc247f33c336cca93b49becd8adc659b3270b4393c5c0633db1b55f178739de7a9b8f076985eb43b2648c414e1c4a1fab54d9f39b8ecb45e3cf27982ea6f5badd44db4c57c5f1ce6d5816b4d6b (by decide +kernel))))
 (s 171 (s 133 (k1 6 9 15 0x366c678f81a79b1d5cd1b55bc1925ea26816b4ff6916f3b19d324837b5a41042951e96bb9ae79241fb9d8cc9b6d8c88c06e50ef5ee4c8872dbbcc8566f998adbecea04e167994d11a3bdf2f70032da87c210e4ef3acddc756b99019c9de6f5dcdd4837518222ce0cde703ec8516f718c1fb315ec7bc02779f2473aa3223d19e62f46e980c0ba2c1229ba0a7170b55d3bd1f0f160cc53bdca9d5ccc5705a496d9332326c91197ef3b1c66ebf37acd82606ca07c2177e56817bcdd00d477926ec3cf85a2f462b58f84812eb00e302d4b35522a48064ed24ff5030a87911d97197119018f78cf24038d09ba8308bc1da56f83f1b3813bcc11100d69cadadb6315a2b6c9c9e36e2ede7828b81ea6b6b8dbbdafbed8138dbb5cf905b4ddee0310f58ed3c83314d64860853149178314a1c5245a2853b2c3247050644b4ed26577824b53924c2996db2e64c5ef3acd8968c0dcef31506e83440bb9c325dc1f7da2e5728b35bd361b4d10a9513571b6a8aec62b54f62c6689c13cc94c8d5a76425a0c29da60f7153566c7310f4c0663 (by decide +kernel))
 (k1 6 9 17 0xb6392c91ddf5246eb0e73435e6507e1ae3919339ee083dcccf27c40e8bdcccf6a8c1ed463b1c572b54355f78496645b2d1779c1359b0d97a3779a972b60f71234570004fd9aa5917e59f304c8b5339a8176383f92d467c4c2d76745e3f144a5bdf6b3b118e463b6040db4dd87cd1f3cc76b9ecf8b1663868f46e795a0ed71d8d6b02c534796686b166335a8c93d1733c467e2926e33b198532d73c14a4a9ad62982eaec643b27b9deea75a95c01419803cd959479a8c96e035a15c166b79b7bb8b5ee7881eb4a380d5d8c36937c51ef8ad5b8f160b91ee5fbc1e47f65b83154260bac873cb3463e56b6ac8b951ee33a558709d5703cc2b62fcbac952cfcc6523fb2b1ec32cc7773857e5ad6a91f207bbaf9f05d8db1ceb9cee8b225b1643d2cf2b419d4342a59caa33255ce8a2e57cf71e26302e53e5a5f6792fde26f30b3765d58251990db6ca5fb80dbad0c375bc4b36b47e7d99e773b23dc394fde798ce1ebdc43d7f25c659b86cb0ad6b32cc9dadd1156f8264a87b2f64b3569caef3c58aefde86aa7781599382e36d9703c1e574be4a3740b5a8e8be4ef7e4f5335a64ee647eca30c8b592decf570255c67335b2ce26b822ff50f9004b95de76a64a331d8d1a3cb6c071f651900065b60e8385ab404a3193d599321de6f28cd6bb256982c864d6b22deb (by decide +kernel)))
 (k1 6 9 15 0x16b678bcb36032e00b84aa68690d8b858b8f02ae624f1b5b1810a79b8a5aac6438add54f9eea9a2c328c2199664c533b5937ce478ad537816346162bf5e79bef23a9ab4ccb21d56c922808c0a2d12dbbc95b6faf9996439da25e76d8e768971045ad6f5c214b3d69095ae20977b9966b6abe0cb3d69d5f677977fd9b47c56f4e89b24ebf1ffb78bd971457b9b3e09fedc1ff17048fb2e2fe235b870569d8c0be1af589649b0040b5af227a609e275aee0c8273b566a9fc5d101715ba82dbadb12662f6023f6da3fb6ad73544589354ad79065b8d18a65a67a8d43e317991d3a2e468d5ec90608a2f79c0dcbdcbb00699eb4d76a8b284ad3cad15cf2da07d8d52dc722da47aad8b65b26eee97aa620d1aaca74b73d194d7ce1df365b730191625d8d43912a4831ea932cf2a932d88b3664d154f6df3505a8312dd965dab911eb4fabd55ae0e0d53635cb289ea952e8bb0a3b9aeab4ccbb9b678300aa8d5720caa01664d8b74d72ab0adaeeb4dd3d79ad24dd96eaa924daa659e27ab5dab5993d9b57ad03322cf2798e6a79001ae9e23a746bb5d64b813a9cb3bad64dd5460a72ebbe70aa7b005c8dc609b079622cd86d03e291176c7364ce20ba4e7ddc66bb35481785926e3c409d36c9c264b810b36a3e1b0bb2398e54233d1c8d11efddfdba7144970da75c2806896519e8f79c0fcb (by decide +kernel))))))
 (s 109 (s 142 (k1 6 9 16 0x1e91a12ea2692a14412a1441d5ba4cf6271a750325e39570cd526df8ea9e12981b16694c8b35c9d734c06237c81ff7f644b80b2de254fb9b6396c5d5f2792c49cca856d97350263c6b12654ed3618885248b831cb81ee40f04abace0b55a625d9389519562cf136132249af12a33664b6d48f75b8dad4ed4dba8e368a4a9a641981635f0e92994cd9705476cd72073adcb9a72598d5af07957949572edd260f31b07cd1531da7507916cd78e5db5af1274153ae4f6e6f3442651ee790b379a359d354f7745b25e5a327619d603a1d2400501627e9012345a6368749b0ddc02ec6aa31956c9e737205fa6c7e2cfd255d53e4f2967d475fa6c7f1cc9305d17cbc72c624d531400a9b18d705aeda28c8de24cb6ead5e2cc68aba0658ad20534a6e734cf96ecc08a6d0d42f63b41ae7fd66913c08abb660d87e3bf555729a1dffdb548e6eccb681635aa4401ceb62dd275c5b8275a66c9d9ba532c5ed9a275b9734d9259f2be1343ccd9701e1f4e86a8695e0186f5799b8ce8633b966c358bab557eeab55d899b55c066cd46e3 (by decide +kernel))
 (k1 6 9 14 0x2134d8edcf67831d4c8c9da4c88b0b8ecb1665b48f6cc964f9bdd5cea336699623cd621a483d3c1acd94ca5eba8f866cde688cd2404f878775bcdaef09d6c5ec8a69f359a4384d9b8c070adea35468e4fc49b7324d22817d0a33562ec5dd6eaedc52433638d16f6d9d43abb78ef34c931c20c5b8ecb755a2109b326e89f4aa362bacd4d8e3018d7ab05dcf3605745a8b6998d59cd214c074973cd815e06a9e4bc258689e4ad3ee637d8d6b86ce8e72cf82ee59b1d2a71291b8e1377e67768d3573454d93639936a2cc49d3764df3b51aee990e876b596241aa77a7c195850c400e530dd958fd1865cf25e1b11908d94a3e028643c4f1e80347993108c29c4d5203b28b7e0a7b1b0a330a713792a3b1ad79914c7296fb68cc2e64e95afaca320bc1acd73e6f3664392f322930f82a3f2e8a97728db3badb1f0c00e5a0db263e26b965b46fe8372ba2c29e66c8d255e06b1f54cc99b0866b4a69d6c7f27d26594d3bd8bbadc365e9ba91f9f14cb30bf36e20d72c065358f41b1dfa98fd1b706b52f768d24dc22882ae59709befdd01275825b8e454ef6a26db95674cc9ae5fbf9ec942e9c8e5295674e476371816837cf753a72c0ea9c04364d1fe51b7cf8dae5b26ab7658240819a678f63db2f4b4405ee4af12dcbb671b5cf044b439f34d16cf32ceb11c4d612786c1677bbc3002891c9321437520196bcef72e9209ce316a21755dbe58131763bb2cd6d9ddbd246ff478254812d7b15d6cbb605993a552a514a81bdd1607dcd63c0a26c1372c19d2da5a8cac986df3ed2d599016eaa354d84c9d7f2f85b375e268548d3166e9c2ee90668a3f5d1675c8dc703 (by decide +kernel)))
 (s 103 (s 141 (k1 6 8 14 0x22ecb4a1c42ed71d9eb5ea89d1aadd9e897187c6cbde696034574b8e4ef361963f76e145bd46ad3b79083225db616f71d97ab27018d6c96ae8c902b5cb8cad6194388cc689d69c6c992e1911da9d21bba6c6e32ade6a2e315a226bb872c066346cf53dcfc9038648fd183f587b271a9fe5c66f3d56de06f0c8fd1803db07a9f61c745ae4ab1fbc1bd93c6ceb923dc7d783c6cb5ad1289ead1254d72194ef25807198c0b (by decide +kernel))
 (k1 6 9 16 0x85d295a2383d0db1c37f83a82cc3830045d646fed5e4f07bac6b158e5f2c80f5cdf239032a32f734849f0c7771d5fa7c1f12475a02c99e248e992398f1377d641bb8eafd3e07c91ae095a311582c9f8b5c7c3d202c59e35cc04754c1ea992d52e331e30172e7cae05ceda591e20598cc9ecd7399e4e42e98282b5351073583dd60a4789a74acf97c1ecdd53a60decbd2dc6cb2cba644bba91b8eab1aca9e227b3d1b3f538779ae2cbaad80d113ec68dbaf45e34b1b6c98cda24d04b118248813a9b279c71a8d0489623aadd96f344b6529f8b17d5ea7a7f0d1ee65d57c28a463341bac884f19b638cdf7bae27a2f79dedfa1ee93589f57d3f1d1a23a2e5699e23860ce068d2e05cc8cf3bcce9c0de3d533ca969d6a5549c60cc0b8593a9f6b4884097b348b6688c4fe1ae54e0ddce536409fbcdce53ba08e8b07bb99773c6d53b9e36ef711d17638541ae365bbe49c0dee5405de035b802f9f525831dfe9c764f153e1409997b93ca0d71c8d33bccd6b172ab2c46058ad000dcd4ee02f9aa7eb92e96290681d9365dd31198ed9e22432b7e88d8ba289ecb71b67a397acd71a334d8bd56cc8038544a0d11e568adfa31409f57892a7b9dcd9e1580718164b2b456d67f7bf9762eb75039092d33a906747f9057a9f2c5f3ecb91aa2ce6b6cb029e8baad99173540cdc7030592e912eb3448cbc5f2d4bc4e4e01b8f1283120ce4b49a87ba37731a3d98b89336957d5ea95e0056893dcd96e329ae7924c80e6988cc62cdcb (by decide +kernel)))
 (s 91 (s 133 (k1 6 9 16 0xd6893491ae3a529ae323ff6a0d9ac18cd13ecb9a7aa8706f49739b3dccd7b99a655e3873650e09c0dd4897036b9d9f80a6916173c8960cf73831b3a8d21ea6c7e25d962ce14e80cc0eb9dc4acbb66f5a642bd1e793cef28bd192d1e4a24c8f31b2414d6b31a240431a536d9c1e445db95a8b449955905353d986656d97e1eaf9f442cca6db3a5367a321acdb29137b8d13c8b01966f2a50a4336667e28afde759ed29b75bb6705ee74f9424dcd96b449dcab3ec65340645b8c0b8db1924ddcdee747bcd359ac13eddc11f55bb2c669d04fabe88120921deab5302b2f123e26e5fef3f35d9306609f6e09027a01245ef32ca1e52f5c0e5dfd9b63f03a012e56a9fa3f2ca6a9e5941b0de6cd09ecb6365827ddd4a49ee6aa5681ecac5d3bef2b7cbf0c5d2b6c5d7be7f5c2da5ca75455d16ca3dda3e471b4f695753066e33af558807ba0c825f96341b75850cb04826ef7dc13c0f619429cd3c40f67e503a322c56e1e452d15e7c19cd76ce9280186782078308ba4db7f4e148daa7904184e6b367034485317ab31b040a5d7459a8bfb9896e9b3fb6d0e0f61aab55996e3759200149a6a371b1a8daaf1b3e355bf30a0249ffbc480caa62507c781a8019039acd9827b64bd0eebf94a62be1b95c132482e0cbe667e4dba79454162b1519baf75b4c9102984e6b81a6746bf34cd00a667f0dfbe0b71dd7428eae34cc97e3533292ecf4fb9b4dba0a8f39a926039a6758e60f0c152a91ac2cb41c9065ce99d1a2a664b9afb9a2d7e2ac173444a09aec63366f259ae4b249ac0beba0199be685585341a27f7725a2adce323587903d5e1cd74362acbca64bf704b19b75ceb9a603b6663 (by decide +kernel))
 (k1 6 9 16 0xdcef20e7912e6cf7247937dc987eeedc59c6d1e65fd5e9c38a8b0c6bb533242a0331867466cf86c3717ee2cccea9ce39dfbe2637495fa336665b0d6a14db670594dc5a4cc18ae9cd9916430caed44e25d9ed305baf735d9de6ee6853e1b0d62e2dd326cccb15f48b382e1682cb7c739b5059cd31545a24f101916b594debca68972a0dc5965f730718fdb391b746cf86c36541b982ae5657176d4ccb82858a3f761b9c13b5a965933857ef796a62cd469b322d06f59e712535d9c4d16d1f638275008b68f12645bdf63d00542c3671e6f05a2482cc6838ca045b1e225c5bc168b44b81e45ad67cc133f26064b0779b60c6ab2a45cd06f6f341647f5d8efa6c9c7baa9977ccc699cf8934cb2acf34294cf9a1565378e8df1c4ebdc6c1d8deb35a67857c6c605a25c5114d83dcf6365b75c8bf14079a6635ad338baed375ca7dc94ad59f63f061d345b45bd65983d925580319e4541b988c8378cc1e63a2deb3c9b335b44067a40517352381a0ceb (by decide +kernel)))
 (s 101 (k1 6 8 14 0xecc2c8ce95c1bfb34780a9b1ced9db75e47c26b2cd706f82cc9caf664f43aaf526c72fb389cc81e64d868b45983651e48e563bfd0289316f3b4e8ab558d705e254f67653a3651e09e26ef656a53f76c176302f127507a6448a3abd52a7ba5462b4ead905d8cc749d3ef6b4d42614c3531df062451c2a9ed5e274f3a82e06e5b8d52b5fd22433d664f5a016c354b91af1e0be245b9d18e93893a6d3448e581705b8d6b34bad773a58f6cf07a2d51b9eab2a1acd307a892ec02fa4c1e33546e32a7593dc2cdb38d624cc66934c73aa1a39e0683 (by decide +kernel))
 (k1 6 9 17 0x71ad7c10de47b93ac1068f3872c9d73ce0ec605a2d49b94cb274ca691f9982f07032c9640659ee70454c4d03fc9f558cc72b47cd2548b7ad86d7055f9e9c18f3070e0b49c1d9637c167cc14eb89ec92202c86b9e3e8a0b9e63237bb2355501805da68a06f499b2f20a6bdf05aa6bbd97d2063bd978a32be7a97ad9255bf349a0df4b062ccd84bd29afdc0b82907fcf8a01df36495675b96e34cbf1cfe7e03cf9ed7b0d5359b2ac91f833260b64c306cfc035c160c1eeb8dca6c17c9b39100fcbb5a37bcd221be298260b69a37e0fc7b9e6c7eea4435c17e5e0c1c40ea30535a35828d7976331a37cd3048b619d6f36d2caa7baec78d8c53b816008b3e749c6c7e77d0ca85676831c66c8cb83ac0b7a72d6b4c9adb3ece2b0567b3dd98275fca4635964c67936429d789a2c8af2e4703752a15f3ecfbcc129c06358aa9fd30595165d44b0198cf9b4d32cc92d53dcd22eb9e0d1680a3ebbced1ad864b46f539130a4e1de865059d3b553d1f3b40117e5bd719b3e8bda6c7e25e267957ab6794d7efe78b37aca683442b4af3ac4b31d0d5044f48bd16bf7ba6ee65828b0d905ee8b324a5b4580fcb81b9683 (by decide +kernel)))))))
 (s 114 (s 97 (s 135 (k1 6 9 14 0x4a419afae15258c96d9e4692d1edd9d4645831feb9e15cd60bdd1134da692a10ec6d58e744395baa9f598f749a65cf9f9b3e7725b05f463cc96d9c2b6aff3678380dcaf3b8ed1ef8ed03fd67340f95e8d0992d22e3dcf6e771da3dffad1a13349f1ab1db5dc768b30ac8f7e5bacd11752768f726f542b613e59933da440db9cc3685372c39c25ca96af78db8772e2b65a4ddc8d3a3f2e0608e74639b3b563993e2d8e6ba5bacfa4db9dc058d4654ec9c657b90d766f921b95cd10d76e45896691c99c83b38cfd24dcac88bcdf69f750399ad07c38ca842e399add3e4ecce691392f381d2e50af1cdaec990b6b90b78755b8dcace0af962b678ad32ea9dc8a2b75f2dab4556fc332783dadaadd16b9ca62b29dbadd7c7223b8bcc9c255b961cc49c2cadd7a3a0b1928b76ee4a63868a1cf2b0bbcd1d49b2dd3fb7fbc8b11b0dfbf3b9a40b8531ce8c947b937b4993754144e587335b5fbdee48ae7896ea828839f534dbf9b3d934da3db01a15829a439853d103357bc66e9c2bd9cd46dbeef447b182d2bdd693335b5ffe7cb32704c66aa68b28e81f0421853caccb (by decide +kernel))
 (s 153 (k1 6 8 13 0x1d68f7df85befbd3f1b37d1c168f67e4e4ec9376354f1daecaae39f96642914d66c76dad62d49ddeab8acc69cdcae8e80472a57e24a9b9f0c267a663926fe12841c2058ed01752385aadced7265520c52a22b72f8b4574f778ad15d3158ed42e83cbc9df26290ed4ef315f4c94188c87a375b87d1d92837a45f2ddb8adabdcbd9c9609d54755f2afe5c8d3692f77a2c13636574f45f9755b1db438bb4c56058a48bc5e3b62ffaef2831da45d16c6c9cae86430ad52ea75c40204f547e5f6cc182caa260a25baaabd3bcd1e8cba8ae16d1e65c0dcb3db61146d9e56ea9df2a8e2782ef307d1c4e8c57c321853 (by decide +kernel))
 (s 159 (k1 6 9 15 0x118cbd7c117e7014d5e158a4afabe26e8c651e64c29e242bbd70344cbe244557f9e157f16990aff961897327add9fe4cfe488ccbbd05e2b4499becc3b987a0a60596d63cb6f0c1696db276cce6b15f7ccb8a6ab8aef3c913dcb0cb39a8b979978b0599704997525562321ccd12f2b47a011c287851cdf6e38228be2dd284faa3ce689e8709bcde47b665a0e95a949159cd42ff517a039b17e4e24de263982d1d008f3982d1ff4804fa321c2dc67e4c9f9e676f946eb5e849d32e16a92f357c1623a1babd705fae5b6ef624e36ed72602926ccba1a73499baa97aac4745b4de2e1b43b8fffa8f4faeeba1dec6098641c0b2b8ac299e7a849d85ab43c9174e71cd081ceb2a72a6395211354a68bcb3fc9379bd3bca6a9ca68b9171cecbb25daf5218d22e336ddd21c8ae6b24dbd361b96796ef3b60b15a54d15cfe049b15cdd5cfe115a2b9fc1d78ab9d2c572cd36ca6fbee7b0e9869b3a0c929b40b4da07f14b3ae603649679bc8a9549c5649b34d9d0f2943c261934c354d166943b09675cce691e940b34a0b1c571cde9c647314e782756cb3ae67370b2b21aa42241744c9347c3c8873e48e3d10df6f34e4dcb12e52e7953bdbcc20f78170f93f443d72124784c110715d8c499f3 (by decide +kernel))
 (s 171 (k1 6 9 17 0x2ae92019764bd68ac1cb2cc64cb22349979316336cbb1e644579daa02d720a0551735927d17dbca769ad253439224d22f39b2592e7ed364b112b726bf66ab3799493bac7b64cc06c0b4b25eb219f252f5cc9ef0606e5e578a79623cd67cc397159a68b9805ce60b42b053e743148e7e8b1b91e52e7e11f3419e7cf34bd361913ece823851cda1a10d2f5d878a3b6c99928c16c8a523b96d364cd34d6190d90832cca44f72e87ecc548b69ac79263db348268e43553e795f3386101c13158317f9b2f853a5820a91c2806c44b65f0a75db148a4ce5db0e45f40f2f5cbbfa18644c5692a826f4585e2b5cf42fe3686433e2a91e36b9f45853cac0b34b1e6934bd314957020e796c33cc849a059974da2447bd61582c80502d5260a8140a39cd7ddd52a5f0a099670aeb3e6a904bd0152af30e614c19f248fc056c9719b45b00af2056df749bc50775185e1402c542bcf1da3b60bb26658b65da9aaf2506232199305839174d6f7351b47e4a0ec99910deb45462b05a6451b74d15084cce6c578ccf3871eee0baed5830712f2cc68285da99b4b3ea524dabcdaa4d46a3146c57ba077528ad3689645c8d210b5484b9ade9b0c579251b23cabd18ec52a04628b027fb6530782ba6a4c136ff04ed3fcb0c5379aab46d81988ae4985372cd2d782b95f76ebbd30f55cf4182df7493f1c33b9715bd39da677be2a76a1daf4239764f92d7d6df6f6fa141c13a9b61f84a0c579215df6cc7e5ee60fa3f2506233e763 (by decide +kernel))
 (s 51 (k1 6 7 12 0xeae7c5e2b47be8e9e8fa09348e7c419133ca2890f3982d0ac28f4f148ad2c5b7312cd6af84fbe8f2ca9967cf05a15836009cf0a70319bc42b5159284fd9c90860354f0d132da458573b4d699f5cb0da9dd3e5eb9459a54ea48ac29873 (by decide +kernel))
 (k1 6 9 15 0x34b1ee9cdb85aa7d9249ad49f922cd2a4228ade9ca78e0b7149372a152cd8b1da3dbe828b69523b8f742627bcdbddc93e3dde9f96692211fe5c9e8d429c332dd3e5e2966f90cf0da41f81ed305a74cbc67d288d93e4e962ba268d5fa769ac375838539270c505e7c15ac358ff2d8645f0d8a69a203bd7305a791186d9bc8ff2c79fe4cbbd1960b5d2b363bbd7e5b16091ef25e52c722c5317b1c281cf12c4c70a40dcb95f3d46f164340772087cfd6c90e6c5664435db743489614f8787b1bd8a8ac0ca8b350bf932d11992cd9bcc889e98f6c96c6513e79cd1abcf9a305a15e564b7cf8c9978c8f769a1461d561cc5264438c87795638333c896e5fd68d5e7362b3e1a62fc4f96c33515b070e614c968576339a7c0a217c12b37b1c76e8f00ed8084c543bc042e27bf2cd31973e2b34b1fcb7a6f932f56a9725bc5c8b1187ec53218e09f3f3c869151381f0521481bd72bccc4c1e52f4d8e1412dcb46ebe551764f1dd98ada2ec99262590cf23373b90c568a48ff2d86147341bd15d6a5a274b07a57662524c2987319ac028869f78273b5ebfcf9e15f90a703b18deedf64b70a321dd49ba43bb1c8b1daa415b7f90ee554e44e5b17e42bb1113df2b478518557e4f5692746141523c4b2523d8e73429873ae624d554bbaf17a3c8b11aae5f7943d0c5dfd682396d0ad96997c1a1b6c367b68b72c299967912e73466916f4d8e0fb763ef20795026a3220acb244797a02e18a91e25e2d8d76f55c0f47e5eb3 (by decide +kernel)))))))
 (s 103 (s 141 (k1 6 8 13 0x1e9a23a70b4b441873689bcd165104eeccab51a179e44f1ccd311b8d0c916436b3e45ec08f4b0c89dcb4490d8ee45d1faec697194ee279272c0688644ee5c217bb32acc7e976e890a19f4b7ad13e79e5b81dcf30595076dd72246634ff2242344c5fe4e5e2c77e2cac5caa269342f2a60b48b99e1d6fc586d820322fe2b1f57a5b9304329dc69ae4d21cfeb0cd8f4e9ea7cb06f3747a372f9a51fa7d4f960eab6159ed6e59ec7f342a7a70e793a653717e0d5322318577b518ac060d0d21dc89c96b9316543406d8fc6f6736ce2c05b1d92ee96c73727e91055f5715bcd02e0076b96a7c3d7a9ee4e4f8bfcfa40f25fe414143980c4614c0b (by decide +kernel))
 (s 137 (k1 6 8 16 0x2a49906a7531cefb649caf2cd73a7e2ef52447ef74c951b99f5c79a23fea69704f52c7954eefdd53a3d48137302683ab21a432bfa42b144f24d90d4674c026c913c8f45b2b1725c0c5c737599acd3a04f66923fc7703ec77b7de972a34d862a6a49b154678973c875683bac95f3a71e6f3788f354b65ea465330264bd5edfae5a8e36d0d1bfe9753495198d361fe71227926d186912fd5a0e4b2595e2e17d169b64f519292b73d6f07dc8961fe9837f61b2b1cedf7a5ca8d3619166b02e3adcdcd338cd1604ec6f5e3dd0a724a33541ea469e9726c35278afdca83247c226e0c02719b1b27f16a3350a266b867f905745924193c4b7630dc5ebeb9f910d062cc324dd14c9a254e19ae110cbc9e83126990c8137cb0c699ab95300ba844bb0a690d0665ab3 (by decide +kernel))
 (k1 6 9 15 0x3f2e5ff2ecf3cf68dffabe9703fca24372eacc5457eb83db3cf355aee5e00256b80d1ae74c5473e4d96bb7302d36c871a62cea2c76966b454c60b25d29ad13733a2d302ed9a6d939ad3005ab332699d4ad7727a9bab1a1de4b81a260eaceab7562e147b64b0398b49ed5a6e4c8e7b42f44c0c9205faf0a727a58ad23da42b0592c0b16654ce691723871d3c093a5870066ba489cd1045c862cce68832e5b439ab331be4369cd51f33b61cd53f3739a8cc59826af321378cd50ad326acc39c0f147915d12890ae67c44cff327852373db27c215f33e226fa5de54e041c8b30491ff23931c56acf66d328af377a398e6f99af5f003824c9999302d79ba89eb2c7b380f72272ad15bb89d33d5c654be264b9a6541668bf48a44c4bfe780975270f5f6445eada241b64c331a1dfa906235660ed7249338ca8d1a5fbe4b02795c768528b0c89d8689fbd5b91fd06c9fadc58734f69124b56624d32c1f6946bc936feb11c560580d56ea44c817ba54a9d49c5fd5baeacd7024c817fa8add55ba64c6f13fa2674588c29ee773aa0731f5e5385ba34480cd126028b3fae2b92f46fd7d28db7dc4767258ee27066736cfa79ed06c605e592c51891dd96b13eb1193361c0c068372501bd58b3c4ab30515b6cfaf1581a93c4a8ebff36cd3d8645924b3a9dc19910721ded363b1bda292ec56a9d06b74522624df2835b9be60789c1c64ac0e7f5c96e4dcb (by decide +kernel))))
 (s 101 (k1 6 9 14 0x2b3479137ca40e0933df7e87677503dcbb6659729bcd9bcd03ca63b9f794e9654159865f3ed24dcd2acc499f7a1ba9066a6c78374c17d3fca0b0aec69ac13abceb0e6b1dccbab096f973ae0b1a7a919df5e938369a24b3b97a985be59d533adba98660e099a4d2acce8c6c3a1e16ea552509f7b3fd2536c603e4f1c720772e4b31b4da1a34eb207a6769a4d32462aecdcb0bc5f3f168d75cbd361dcdb1de936e4bb7490fed27decea5fa7871cf066956e6993c598939af127dceb8ad9ccee5b56d3496bad773ee2cc49966d8bb7c8758d382e868315d3f0f1501ac34b72c32e792b001d552706967dcf06ec3d2dd38549a2c69c162a6912fd5e9ea3156a15c1693ef3581e46ca05d86167b505a7ef8668b67eae0b0afd349f2f48861e6b7535dce9c59b21f2f9235cc82b4b60bfa755c8ed22b3504a2ab93f242f362778595ab82827a5d670ab3cca5b04e6b6a8221d8f127def6bd7356bd3be962461ea60facdf7b3e0c499cdcba1b93 (by decide +kernel))
 (s 95 (k1 6 9 14 0xd347bea6df72baccd68ee47aeacf5221e86ccb2c9fbc099e5b9c1c03cd2acb283156bf5305d9c566b560b35b1374757c1ef275c4e25da74f79b1e72371b0579c1e4d13b8d13d57f5fad46f9966c76c322dc99d6ab1de0f60898039240fa5fa934b4c1743c2ed367b495779bcc77751a705d0c86f5fe98eff50598d07498ef69faca6e53a44b6ad59aed31ded3f5c1723b4837c2d9587d116e4cf9f2793a5d9c96e30d6b53f384050c1fa6132fa58051b4382e16aaefe41982d2d8785f26ce19d3f0b648b0d804a2ce996a6b520ba1bad77e4f270b94c27ab22f4b61b930cd9c8be0951bd7aefe4d37cb0fb4996eced26790d06f5aa414165b809955727c976eaa43418289f9283c2665da6f688fd203358eea92023a19292b934065ca92d66dbd53061cd47458e752c047d7598af5961ead4ee07c06e61cc16e2d0eff7817b9a263c0f46ca5369305ea707f98ad3f47f5fe61be8fcdbe264d6c372645c27af43b4daeed4c3f4ab782ca9f6a2dc5dbed8ee6c3e6fb43bbed0ee3ce96bd713e08f998c93f922ff32f245fe635704dce16cd704c06393609efb439fe40f4cef249f0ee07ea0268f4dea82d2d86e4d16cde0a0b689da7efa20b3dcdb382e8785af3 (by decide +kernel))
 (s 133 (k1 6 9 13 0x750a1cd8cc176cc123f9232add8f07a733e51339b670af34e93a42afcc54068bd78ad8afacd5bba43287d6655bcd3e50c19eafe739f24f9f2487598af470a77b6c849078334d87592a45b2fabb1f24cacf79ac1000de692d86f05d0c899281ed6dd60cd66c324a14c59aa8ac6d12c66d56758f39a60926fd9e4594dcdb24f8070a6936e32f4fa8cb550e59656eab55ead946d2db65b0e466cb072f9ab361c17f598ce69f715218ae9c87248fa4e687b792bcfd9ab379bd7f11cd3e7c921d8ef37902f41499266980cf6d044817d15ddfaca01cd3553e627e9870585302ce6817855ef243aef6ded267479d010f209921d64cfacf69b3d1bcdfbf120ccf31582bdfc8eb92c66d5ef344b2525fac8f524570b25e268171349b9d24b8333afab75faf35c0806a640b90ed49159ed5e429d03924ceb54f1c4bde47bdd356d9fe9c93a1ba9ed1222f151b6ab5667b48b9cdaaceb19bab68839e2f24d49d29964ce8b0a64a246c0cb8d2ccc5eeb936c9479cd33db1c8af7482ef6977d3925f36fdfa322d8703 (by decide +kernel))
 (k1 6 9 16 0x256b6c164a4de0efb4d8e4c8b9a02db77b9a7abc12eb4414e0b19bf7996198efc5d49865bbfa5dba7249ba7d37dd86337ebd1917038c98ffb945600b5552f2107a9d48966c33ea53bc1e278d7d583e68c3a1e170353bd17f48a8d0477e5ceb897ab85cade50756a4ca690dcafaf920cc50c6fa6498f361fa64bb8daac7bfd6459644b528991a264ff5d5759d202e2e0b72675a2d0399c3200dbfdec1c9d0950523d0e92c1c8492143c2c148e0545c17f9550ae9b6334322dfd3d4864dbe06061102998f41964bf5cea0fe9319ed0250d2c540f491ee0731873f4c502f1605cd345b4a4b15f81d74507e26cb49baa4c992b91d86c023afebd4c97d4e8e0e0aadc1be9ee4c9609a405b0c8b04125f951b30204e91b20fc4d468972a027791af9b429d0d49af3450235a7789ee4d36d04da08deef9a6da11ce92872af0b7543a6da09b685b3cad1514af3181393ab01a872bdc6fb71aebb72ba1a677205d0f43318170d49fa58ee5c8b29a8b4a35ec277f48532ba1d672af97923853a38b37502f4e1e9df2a8619abe083472675c7375d6f8bf127059f3 (by decide +kernel)))))))
 (s 108 (s 109 (s 147 (k1 6 8 14 0x52917a5cf4aa792caba0034162b8db45b265639a3aaf1b3c063678062603639a3e2c86d9f03abd563eafadabce0f936298de85244fb1b257b9cd53b170331c97a5924afd573dd0171ae535861dbc4ebd3f5cab0e39a678f608ce17ab767f962f4953f07034cbae606d86ce989af335bd5f961824dc1519f5f53e5ce0b590e7258130500e3f28cfa98794d95850f1c638c3eaa2c4bf4c9e6704cec3a075c581643615d98347c3dd9c58240beca90138321b65b02aa9339a09c1e4ee39d8f7ebd9eb41553e1377d1783f27633e66340f76e5b53bd5765862b75c0eb43e763bbe54055e7c950004c322c55f225ab006d93ba150075bac5e8ca5539561cdd6c5f542b4ce8c15a67126c50301a5c2a31d6f732cefdeeb6b342d13026c06feeb4a36259f00b92d6b (by decide +kernel))
 (k1 6 9 16 0x149d0eb2590d39a34a4c9763d2c9387da639bb7ebbbec67cd13a4b5fe689d5d915837792b8d0990d44bb039a8cab2cdcd1661f6912277c3dc6304ec67cd95c926e97624ba1d656f5cb8cd369ae769c242a7b8cc9b13c4a9e51d53a3335bddd3bd8f07b351baf3048fb4f071b1c558b8aaf32dac5ed2bce97536ccb6b5783fae4ba573d76cd6b9ff265d95c30e8497634cdb7cae1dccbfe69bd1697634cbe324bcfcb1a625ae468278a977d4fb181d925475dcb2bae7cfa6669567ab659094ca02ccf6a9e75b8f8ba5a1b6d9d2ba8b375b0fd32d9bd3753dbe4c5b8937db07a655bdb0e9824598d33e605aed63df6b24eb11b248b1489cf691f558d301bf5a7a55ee9cc4e7b44fa722faba503ed48fb1bad2502c948f91f974bf781f6cd1aaa58aceb61aa9d6afd3d3c56b1fe465dcb03babab97595ee05a936514950901989fa4eb4480b15bf7ee44b2da9cec6b5c9703b4b0b3ea6c4562a45c19934b6b0e2869da6e9f93266b6e8899311ddf3a5b1ca9ca76a8c97a9eaf16bf12a41634cc98adea72febc4cbf51a64b2ac4b462f32f08d2ab3c9e44bc56e405d582e7e205e3c5dd9f16aa004f8801a639ec803cad76302e3893618a5cf85cf2aa01ce12aa01df99a8db8fb17e5cfd24efc04b813d4f7286c2c793580d702e4b567d362b72e7c323aace68822ead3361680a4b24d374cc56edcf2998bdc723b4e50cbf101634c59e24500720375767d7f3f56f6c5707bd310c33cd9e694e1edd391703eae5506c1c4bfcd576bf5830d21c22608a539b5784cded4b1f92eed683413bf7351ba94ef05d56e398afd2e6c5707ba66bfaec7259d663 (by decide +kernel)))
 (s 103 (s 141 (k1 6 8 14 0xeab7daa24c7a5e2c97b3c919ef20ab525af311e672b3317e1d6feced70e6a35091798e4f0a58c15ce1785172b95be8be90ad318d6cb70e62c725fd6058cd46f2013a5e2140bd6b8ce2d17a7e2178516b7ae331971ae46bc6c6058a88842815be7ef0bc28e331d96734e6c65c744f15ef22499cd250acc719b5b3e442630accb21a9342f71a4d5ee14c465590d8510c3548d1834e1e459e26a21ccc69cdd699c3b82c8e6b92d15202b9799738802d52634b0a603 (by decide +kernel))
 (s 137 (k1 6 8 14 0x17bd2be15cf63d0273f970b85ad59e49bbc9748fcea38c1f22724b5e6a924dd724b4c99dafa589ae64f76092f35da35eef5cb8c2acb34b1706e8d73106765a227af3566b993d7bae44a5baf726e3ce557be14656b326b37a98b9563590d5a4ee65c336b8afb5bbc19866a864d89926ef24d674b027185596b375539a314322b32492b8e32a4e486b5e74cc09eae2816eb44f8c817f5c640f0260d5773f8f950aeb214d66997060138cca857f58b3b5bbdd68132bc6ba2cd3f78338f34e9e14cd225cc93267833ca5667353bda8eef14cf91ac5c499563590debcd3a38f7186576f17890a6a4cf68ffd76e33b3c2b39b59ec8935afabe2728e5c964cd460a9248113db175a2ed13c1565f646982c5e540596230559820dac96a423db175a5ae07f8976ad4771a5d7658d6c3 (by decide +kernel))
 (k1 6 9 14 0x30a37c9e060ab78a81e10586b4c5699f326701c960582c9f032c99dd616f9703ba769ec99f8f7668370f0be0fa5f67a8f6ad733f1615d95be26c5e6392c0b167d9ba1bf0f29b1c1be131bb390891bd8f27d5a64300aa71bc2bd502ea24bd2e07559537c95e3792513030da6391b2d3239c018ccf555f990a622eb3265c146fcc26725c0f4b8c8de5782f30130a37327192ac6b01873f1a22ea0e034cbb9c6b897e910b47666742662f1a6e3e2fd249a9bc4f6681316d178d665e1acd56e2fd6e1b469fd09f03d285c0e24fa4664ce4b02d79c644e88770ae2b6301fe454ab998ac558c564e3912f17873c4f33051225e2b4230b1ab345188d569c0f54c36d8c5998cf6ed7b382728eb9595d5bddec49ba937f2ca69378cd17199bc0ec311e37c23fb5fac62e99fbed9a31930fe502d8c49ab38c9332b102e02c62ce2b02ed363bef93f7223461aede28653bc908c19ab3b485fb356f2c80e4b04129cd782bbb7eb626232675dd563ad91696264cc0b4489e0df5205c2f1165c66e8f6c97194ee05d8b88ed9e262ffdb17b174ee8912c2804d1284d59d8dd74f0af756bf7892e6fde24ca60b74dc12f15c966b74ea74c8130ac59c0dcb (by decide +kernel))))
 (s 101 (k1 6 8 11 0x125a07ad3b3baad7c4d9e4b7593c066305fa49f49aae06bb594f69a55b89361ad303cb69d31e92c712f13079d31eab5af89b4d5293c4b0e4b31da41449c9e070593d49d274ec381ad7a903f1f491a62e7cf527c30b4d06e1cfb81c1c38d702eb86afd3dca0e15aedabf5305e5237a8dd539e1c2b044bad7b49d0b1d68b8d7833e743348d5912db2cc9f7ce669867430573c066981b0f0b (by decide +kernel))
 (s 95 (k1 6 8 15 0x1d40f3bd52ec7ad320933d9e45a668053dc92d96ea04a25669902e2ba3acf773049f611dee82924ceb81b960368a565409b96334164907d185226f949759d10722cebccfd1de07ba46f5169facef81e0f56ba46ff251c31db852cf751bed363f8eee582bd7c9f3ed3f7d8b1dbd42147491ffcb46359d70361ad60b5c41af7a7364d25f9d5ea93bc4655ba99ef2233bdebd27ce87597a03f5277ea40f7aef6bd1f3b2d86f973bcf943f2dd47bb1e086fb3d92fcabc415677ced03cf9d64c56589c365bd6b5d25e816a8458765a255b0d03d5225de4299805d4ab7d4bf38ef598ef07d275b987638acdf988ecbc163a1b96e3a5aea35e1e8e7ded36916ea36107d1a2df0f4372dd53b89d146b9a776262aadc58637af0b (by decide +kernel))
 (s 141 (k1 6 9 16 0x7b75985ac91922d8f7e04bf7d90e71b190d7a6c5eab719c241bc5af372f4854563b93330fe55cd1ef1519aafaf1cbfad6b8ca256b15abddd9e20de320c5e764e5da85724d956bb57b857a19249264f48f21cd13b90a6b5927564b0448954b0a71917d5b42b916dd9d642bad6bcdeb248523395925f36dfef92cd2c5c29933b54eee19499c9f8f1614b18163341224b5aed5e65374f41a9cc8a157bea810960ffad6b8af7347a0d4ee27ad6bcaafab748cd9bc72e7b1312c15a22d86b11d6eb3fa26e690671358b9133dab7c56398ee835cffaeabd1b0cd2eb5cfee6a43da03499babad2669cf73a3d4837265ad75a0cd0693330dd66c625ad725ea4b3f8465c13838c96f19ac1cb6264aa7bb35608a48349bd16e5af30a70304af06710f325c721c762f371f5c6d61a0ccd315badaae0e6906e698aea9d985a3b1bf7917d5ee5d244e0e69fbe0e4594d71eac93f245f463dedf46daad9bccfa7136f3e1cfc986eebb6322096e580d876abde96b94de033495775d72b55e729019a49315661b4c9a6060cff244eb263f600ddca0e690ee03c71facabb1c973374ee71573c0669648f6e499676eb61697edc2ebdc8ba0772c398270b4855cf0387330ddbeff23360f85a5833a9b75fadb85b9e44ff2335882ae7badb97630a663 (by decide +kernel))
 (s 133 (k1 6 9 13 0x492ab0536c40cf255ac02dd63360c6892c946c92bcd32e302ed9a2428ea55c656f89ae302e528901927c95982998c59badc4c66496356e7b40e08931666325c481e4b050a60bd7852c703e278caf168c6689f07eae557b980a71954c564aa9eac16810531664baa47f57aabdc29933fae8bfc987c4f063a6c70b6b2c5dcf637af153e4f0a13702e16c9e14028cb17dcab375a4cc4b8194d12e556756eea070a0b37512ff527b285302c66fde54eb499a0dea0a0978c956ace0715b0dd195d7b2c1cc59e1681614e8b0272ad4ca318e0f06af3a1fe7f375bacc07fcbd78bd94d97df5db41a070a4d11389b24440ce065b6bbfaa63a1cce36f977a13ccf197a81e365d8e522b74ec4ca68289f153581ebb7e36cac605babd013a83207697bd96f9ef5038cbdfcce574ee00b5e659d13e680ea962ee3b2c99ea8375e20d02f728971632231730e91e59b31bad7afaa3d97b8e4ce59b9ac126749a2591794957c16b53b1b1301ca40f439481dd58bb8ecb566c3 (by decide +kernel))
 (k1 6 8 16 0xb55dbc912eb599d59ea81f4b678b1d9bedd50a19702fd2c5d55858fc5449ab37661cc134055d9bed33864c989f03c2dd34b429c64164f0a53302719a2e949b94d566c35adeb2c96d0e65b4562b8ae160994927c68c31e7037ad5587d7e3c65ef0e72b23e67ab8f1665c0b648777bc56e9ee37431e89123ddbbfd7048f7d1c532532deb81fad924573255d2c39ccc93e4737440d96b1ce6d0deb7660913c1227966fcbd204a14464fb6df73dbe5e0ec958f5cd12658164cc168912340640c9af582d7670b64f02c09832733aed7ac098719a1ab34cfde892bc1a67f7a246804e4e6315a5796d1e133c7132581302f1b3f8f0a50c59af3 (by decide +kernel))))))))
 (s 126 (s 97 (s 135 (s 83 (k1 6 7 10 0xea335c2d642f34740a1ebbcd1ef2e775daf24d06a2abc4d5f3b5eb722cf1355daee8f8967449de6bbaf7c5da8cab855521c2b9c83d71949afcd79fe4b3e57e3fc66f97e1c8d9229cd68719cbdf6e8d07d4eab2676a87b552e8689039a4d7eff45bef38dce6e73a3a021ed34ca4d21d8d5bf1686e34592755966affcb8c42bb1b45c19d5d8ec685752d7e5993 (by decide +kernel))
 (k1 6 9 16 0x188ed9248d71e364c6bec950a91d69ea7977becd06e077ca715cc49c2917c54498771571c0f2c9518661dc66d5e83cc87795f2f121df1f2eeb6ae46cb65f48406d45eac498e5b81dfa83225dc6e922da40ca1f0066cb12643b5545a025c4762fbae6db44f701b7ab16759a3e1c36d9625cc6a1e46d0c47c3550ab26918da3a0118f3c6ef5ac5d6dde1ddc0d764d17f2e28624dabc2ed2191186477e65e32558934c89e3257893ca77923de43bc02da7c8eee312f9ce121de0053a1ced5af4b67abcb68335af1cc4bb0c06ad25539aa747a932fa730db6d0ee5422e837b51ac9247f2af9161258dc6eb03ce63b679a424cad09a93d4e1eb4ddf12e321b8933c679e7795ead09e241ba355e21cb18e64904f13d785385ad061b43685ed2dd6e099ab7b73d84341b82837e3d579cd6989361916eb4a8eb7ab30ebe4998ed9e033c5eab1b8e17164992d42ed4e3b55e49036b8ed57849bbe46d8cb6ad6e321dd2d73d5764c6b2542f8e775a59dab250ab5b530dc8db1e0f1b3b5647b752aeeb9df460f1cef676aec9f963b47b8b276e1d8e15b6d73a13d2e334016d9faf5af1952230d90dcae554b96d1bc3bc04e763ce619b3af0969cd25b63eadb69f3afa1a618ab7192d25b6721de578fbcca908ac75e19b39f77192d21a43bcac4775cd32ea4db70eb034ce56d5e30343ae729b8370221bc5ae418e04ad344d6beac5982db3d77c3f26c2d1ad269f39db6bfca2f30e6197bc6ace634c9317395c6f326b5f0d1506f61a9d57c3126a3 (by decide +kernel)))
 (s 147 (k1 6 9 14 0x42ba6996f8b20ac5957ca615fe78053c4dbfcf285f00f3850a3571912fc31dba40347225952af7a23db16c31da8475ac31da7c423ad61d86f14f88475ac3a6633b8c85464287768484b109e47d7a70f16bd2f039b0e33478ca9c776734e6e73fc853426d348fc78548c4e348b0e6c3b0d9e7405066990522ce18279b48b0ac77e84650eec341b531dac7dd53286d86219a853d4f119d4e15c2d873d291d970b7ae32bcc526b6fba65d72a6c3466e942e7973a0d930b71a665b729a1305a1b6d2241e3314d0daa32d4814d9714390da1e2a3aac86d1cf3044971a8cc9857abd9c3ec3107374d9ca6e16e384b9db865f269975e0937a70d86b5b27122e26dcd12785de6f224d4bde44ba97b9bddccba6604d93834abf94a4dd2458ed2cef775e6334c9cd2a755e531da7c2dae93e18fb9d3342789a6ed3787d36983cda6f1d6ba930dbc75ae45b0c736ffe62d59e16178765f7db89baccbd8ccb2498b228d671cdd789b25af0bb5a51aceeb56b22d074b6af0a58d5e591696932e62cbad289ea4280cf39fe4c6500ba5b00b57a13750ac1699c2e72cbba45b982cda0f8bd515e385375420502d3341c5ae508b5f122cb165d56b5a8fab (by decide +kernel))
 (s 153 (k1 6 8 16 0x193e7e93a749b6937aaf3f4a99a13d4c71a97911d0d023d449a4cfd6f9e6299b26e8eb8a7cb41a28445064321a49a6e04c76f9721b4cef255fce58fd58a5e39ca8f7f488cd09e3e420c906cba9d2ee7322cd837923e69be976a716a3aaf4769b7c441c8ceda70daf9e83ea76af56aa7f2c99c30f532662b7c2d5bfcba67c912e21d69832d07c5b26c6a138575afcccf4190d14d60bb6d4220b551d33b2c93e7d375a66b09ad3364a0f8b31d57d5b24cbb6d44c991ee94cf75aa41193344cba9b278e8d8f4a948755853d4f91288ef3a7e16e973b2dd3c90cbd274d3730cb5a8b3fa7c0e392796a39533c97e1a672cd57cb3e3cf2dc6c921e2f4aee22b3a5e174319bd7925c649abca9b2de3e5bf51960b7bb90118ed53d8fb155e5a0c2b (by decide +kernel))
 (s 159 (k1 6 8 14 0x1f93ee4b476b563b70f220ac55affce11f782c8691177c96c162a54eb9893452646556d50643c66ab0785665e250e3ff33dd68f1c0be0b1199325a1565f0612db2fe1e2aa4de9ee56b8a579bad29d87b179325a4b4399e43b83325b65bae624c86d1f928311864816d5bd86f56870accb7ac55b6a91b6c1647b18a9022f562bb07bd571b91c2876d7761993c2f4be9a4c05b3b6d7a947659aaf3619a9e4677561105a7656343b905e67cdd69f775a7deb9bd3dc9adcec9865ccb2dabc2608f86ebdddd5c6143b58b051e61e2ab5d49913d3a58cc1e793ce93e1ad31da79d27c7b2cf2d4e3b179329bc77bee6d8d225a61cd5583531da3b4f905fd3ae624ce69108c66bdeeb030da437ab557bcf34ccb3664ecba25c2cb99a475a639c3fb6dae74de830d0bd066332eab (by decide +kernel))
 (k1 6 9 16 0xb95490ccf556bdd48e1c32d96ba99623be6436ce336cba9f0948642a45873b5bab3d33b53c87302eb9ba85ee7fcd771278b47823fc85e8432ee6c932bf1ebcff35dcf2233e674d10cbf75ee65864d4cfb7ddf3b562eca4d5e785f9359b67c3e15aecbe43569c71932f83419e00e75cdeb05be5ff385214ea417f82d61405f7938a6c425c16dbff1fe54c4e6f560b71f76343960a9d9305a2bedc79e1e5952644f4eb9aa9108cb284a9a203f7d9a6e5941eb37573872ca32b4e45becd4b3a771aad4dea41c93b2665d562badde914f9aaa0fcad21339a2a59a46790eeb584b4c86ad597acfb2d40efd9c2d69abb549b02abf2624e3275eb865ec6d975e190ceb3ae659f27559966b6ff11f0c9692db3e2e2c93aaf196e63639e2d8ff27deeb6ae476fd0ceaeb3b27b7aaf16c7d9eabaccbc9b6a84e812f1da96bb0d49b6debf73603355ad20cb68775bf570eb4aad8645e2f658ef592dbfc5759d90564991556c5be69833628cb1dc928cf49d570b60f9f644bb54cdc1b0f0fa53759e259f6ac2bb523d936a845a765c3b9a5996ac7d5a8fcb (by decide +kernel))))))
 (s 103 (s 141 (k1 6 8 13 0x6a5d6e97e469ad63913c8ba04d59670e26bcc478a9f8b875a2d6ca1cc9545a8b24456638cadf95c2d428164b2a7695bda9c3081cd39816436d685e83c56a62aa4795e7885fe5a33c573ad649c3fd22179e2b5bd63b718ae158516f02f1444f1a6e34430dc691f99cca1fa99ed16228d36e625c254ed74bc31c61598ecb45cfd95e193ad11f16535ce2775ba751d0d32d511c17aad21798c90c6830afb21dc29e640affae7422d3906343b8ade3dc6737dbd126baa5e78d5f8c37422012cc634cab (by decide +kernel))
 (s 137 (k1 6 8 13 0x276ab7cc8f325bbcf2e329a231c1a3a31e7695a62d73b5066bc7e64cd17167ad11bdda2e2cf5a1332ae151bad15e8a314caf5668944a73ec8eef16275980fcd12b4213bd90f3c41ba365e25699564ce3314563f7b5bbc928ddc62099e367af166ad32ae9981321ae11225ecb078e31cf4759527f94ef4bc414126b5e3a028fcdf3195afca3224f14cb2ad471992854eeb5ba6cf44dcd7174b5882663cf1aee0cb5fe2ab3b48916fd506e23266fcef6e2b5829ad96232ad07f9fcb13d2b4d39fa428d5b9f0b2eb6f9f67c0ca6a0de4f26c77ccb2c46acff302f6ad2777cc0f076a9dd69dacadd7658d6c3 (by decide +kernel))
 (k1 6 9 15 0x1b9b3f523491b2d92e8364b8cd12d06c97518df739c7394b77948f7d398dfda98d70744da6cb44877da81de0637ea6d34df27c74f067074cc224c56c0d59e282cf154063058a4cd86d0b82a8d00ced12c10225820b1da28970378a06c13c9a8e39acd53b2ddea4a66ca37f448938ad03531aeab01a03569927cf863bb52abb2c6fdcd844b728bf970339a0356b90c568d7e3f92d60594d94c9e24e76a240f82dc6b80aa67f59274e535c78992d099cd24b9f467b639e78572912f25a8f171ae70ae49066316654dd54a0f8b104fa6e6b64fb291034cfa69b8170059f970d94255c96cf0daa049b8d1255f1b2e12ad5998c668cdb2e5324b2fe9e0cc56462c4429241dd59c0eab656ef27c8d71e30385b2f12af92439e5d6b39dd14d13dcf6b67dd74cfeb24d5fe93a66a8cf556bc5698d970299cadad9715813b56526ff7e500bfcee4c70393c28a323eb1751b57a8d6ef74f0707b2618d73cf16cf12137e67101e631fccf756667b1b637733de2b5661de0755fa5326345abf4e34f495e63e2d13190e707451ae57a2478a663567c3c9b6180f9589addd7204ca76180b62793493d5dcf65c01e72aa5cd6eb15a824b6a7e974c50eee14690b8485a67f5aa409aa546c4e79da817506a8395526834cf3da078d37195635af3 (by decide +kernel))))
 (s 109 (k1 6 9 16 0x39b0b9f0babdd6bb993fc997b3ab321bc7d81661b54be2f5c48a3366736991455f73da89769b94f0fbac0b9cd5ee83b5d127acd750e2d625eeb522cd71a8fd387c6448a9d4a7bac3387b8cd70926c509f69a268385d7a8d8f5d06e322ecb1ae145c3faf11a8d367660be4a7784d9a2d23fc260939ab30e70953b3c968b73ba2dcee0cece491648dc6a35c6896c794a0f15a51e4d40a246ad740d354714e5361dc69b966c5f75ce76e576acd9e2a745a83452cdf24872d70c966eef6c9b532f05e33e49978a2f3566e37af4522e25c2e316645bac1ea1922798d4187f562385c689d7d211bbee4d689fa44b41dad45a1a6df398337191765da54b98dfa4023fca97438ed5259d4725d2db08aa5f8b39a64dcea8e32acc7995bd16897ebd6fbac96bf7ccdd6e3c4cbe4f1e6c42e7c73c8c069d49e1b6136f4ccab527a94497615156e714c39a93f225d81d0afde2ad7c570ee24cd9ad60a3461f9d498cd99f1c68b7136f94ed3696bdc6d733679346b6190c8b02c5408ca60190963b7302073b3a299e231593dedcef27d8dc62b0ca6c30e4b451c2760b22f86a29a24a8cb448b3aac5440535274b5598c90eb19be7a1c4b45aa39b0515cb1522cfab1cc5ff41c52497e98a1ad41be5b57c93af16c128db3fd76ac6b6191703 (by decide +kernel))
 (s 101 (k1 6 9 13 0x112a5e869f1c76467b573d2dc58ee35a0e86cb68ee7c3d553284d49e303d3a9c469c7335711dc6ba1c16aa0b4154860b416b5261b6841fc95a0250527c346f0eea371893aaf334721a0a2dd4e24e55d2aa34c4990d1aff79d6ea35c16e395bef8463815c1a8b79be8624d0743609d3078de5484f33099e05a8162cc49a93f2e154fe7e139e173c2e7b2cc76be781799b02cf3ce6a0e065991b63a5b8b63d21a7978b5c3392d0a9bfcbcc99ed2e059d5683c44957e6696f97aaf33e59f3c6091def82cb4a77a5be4da83585785e26af0a5ae129dd0ee2ceeab5ef6b8f3ba9391b93f4ef1dda98590e8783b532fab1deab74c77c3d6959dabaadf77bb1c75965486cf5275a9c3ecb39a6ce0996df4deda190de3957fe824eab39b47366435d363b5b3e15967598ed3c79005c2df3d57cfb1fa6af93a0e074b555c8593aad8fcb54a972182e1e8f0d5f2781c36755abe3b9b24765a0ef68326b8acf848cea54ef876570e91241d96e95a71ce87858d6c3 (by decide +kernel))
 (s 95 (k1 6 9 15 0x869109c8696d22dc65b4a9cea37573a8d1aca354ec35c787826c37f33788ff383824e785d0f93697e7c9518b747af85c79932f05d8d86e1c66c13a3b28dfc9eee2365f2d39e168ab0683b8cd6ae0afce06e9716b486c37cbb2c8b419e64fa1d68f24dd56be4a9ecf74d0eceab2755b1873f499d5439d57c8a4e99b5faed44557e8763f2dc79933967d37decb92f99b3dc74b70674e54a37773c89e79bda47f33910392679a1a41f0e48dc755cad5e51816abf27227188d96d6d9dd4ab31b0d33e450d924459d748f32291c0fcb419d6ab69a3c822b4a8dc769c0203bc148d71d1f0b44c1b3938345d4b3720ab19b44063df8d5e6323f1c3a8f3305d968c1f7983dcf23b487782c2e86833e7c9b573e3638ef7ac46b82ecbcc8776ac6cf82e8702168778235fa02dd28781916ab547c0e39c1713ef4335b77a3c346b1ef55c0d0723fcd7741ad5c166595ebc60aaba1e16c374d71e899f2d56fbf2df6efc73fd78882cc8c132ad5648abc34d90341e1332e1451e67c25b658aa3f7c1e63d38adf62b71a38c0b249240bf498dce2b4effda675661ce877b6e7e89df07a8f2166ed31c118cb77da7788eab74b499f4a4d57e4c79c0e470963a8408ab3d536654cb53bc118d3642acc39b0d49b0df39b8e8785f244f296ee1dc832c12d70953c316f719a82d0e6c74e605e2c941bdfb9823f3920dd0f3598ecb3dac1bb87749b1dd4ee9fbecb718ad2609dd0abf3927797eeddccfa4a2d7a715f920e0645af3 (by decide +kernel))
 (s 141 (k1 6 8 16 0x64e13ad02673697b9b832e83e4dc7c86f270f0e664e956f366b919b14ec6873c3c887b90d82c73c35e66b4d8c9022f32ac57119aa59d30bbcc1f879152a96bcef3b4aa79b7e4f1763b5aecb7acb2e75ef4b4d6a3386b5b2516e0e187302dd685733d945f1adea787897e95e1ad3ef05f0bd594b0d7305d7b8535af86eaea14e536b539fb106399135050cec6f1d7bc8cac3990d65a535867c82cc9c7433c9e5cea45e62abddc69b33da15e487b99e4584ce6af70ae2b37951e7eb367c364d57d8be0b1bedc255f230e76933d16877e1a2d9bc8b81b57c8d07033da4413d48fb6af949f355329ab7d987d13f5fe489b8d5222447f596efd4c79bad4ef058d391d6de622d0e68aaa61bb7ff26cf2aa034c8825e1653456bbe61b54a77b21a6eb60e04c9b2feb22c573b8cd2ac3bc0b525b9ca1b8ec663 (by decide +kernel))
 (k1 6 9 17 0x8b4b343d5fbcdbc0c948f620b9394e732f1235d86d7721e35df286cf0b45a459ad88229b0ddd5c665c674652937589a542485a1cd49e5302673516e2fc86c33ca61ae3ce647e4a91c6c152c3345ae3c2c69f27f3ec52614e86434a6c53b4997b483332f06dcff36e270f6a5f088839b8ae7b9b2fc34c9944d2dbb4ef2537ab26647b61a37fb23131678b6268920353a5a532f72a4cab29bb5f1aae0f326acf1a3d90bfcd5fb893822dc00c99f84a47eed41266cd074b85679270fc48f1e313459bf8e4360bb2d59ca9298d81bb4d6b41c30cd771e6245d9bd3b8f6ea8b5c3c2e547bd70c6e247763db86459b361bd67340bbacdea4a5b2e1f8c76e5f9bd683650ee53487f9b1b2a9349b63818935efc1e365e17434cf778bc0b82db1c9ca9ad490b0c91ae3c2e86e9b3f151e769d1ebc4d97aa3a71dd2259e5c663418b339a45e4aa25ca839a2bd02896a8737143c2cd99f33c9e6cb85a47c0cb691e4ae0af15a7983f82b3326792674cfeb9512f2a55a97fcf080a5f29c0d33e42678f0149d33026a99daf591e5b78f6439ca56746630f227ac0959eadb2253185b4d71b81b9bc4be24c3ff49cc8b366c339b6931ae0c9e16e9c28ca931539a14c154843e1ab335acf13b232bca935ce166ce334439a4745b87de549d334cc3731f0f9235c86e73718b3a1af3 (by decide +kernel))))))))
 (s 96 (s 132 (s 94 (k1 6 8 12 0xa89d782b4f6c5e14d80ac8e3363acc3240ad1239654d16b11726dfd207860972301a83619d8e79b561b696b959734d9625fab9c92dc1b2b2d978ac6fa2c126e58645b897c1e59534cbd048997a091814d5e75625b4d3e6b930ceb4c30331a3673cd46835cf5e0170dbd79a429a16658658ba1313f4a734b175e013ca76b81ef9e2f299d64b3f59d7b354f07cca9d4b86c7492cfdee5d654f5e725c56f9754278930ff1322e80d52018241249b15b4461be2634c32840da0315a9cc76cf006c5397f5c962582a752f3f168ad62e0372ec6c3179edb662c3a52d79f1619a3fb3a741bc2cbfadd5cf29ad53cd099a50b86dbed8adcce57b2dd123375a64cb58988c0990d8b (by decide +kernel))
 (s 130 (k1 6 8 13 0x91da45e2bf6e87e27ca79ce4c698d2ed85279d8c950f2511824bbe15d97473ce3363440bc90640814e9746e5cd6ab1942ccb41a39fc559ac4d66b7762f65f5e1341bc4a2605db04e29ed62784fd9ba8172efbadd60dff5ece4b59adb70e84db6c1715b54d09d4d97862a84eaf462b6f3ee7eedbcff5371b54c39e960f78e5cbe1e268f4230eac5408e47b4082cca9ad362ff2f7b1f3cccaf763e2b34b1e6911c0d129e72ac5dcf13c57f582ddc4fe0b5c33e9ca7a79e684e5209a5b981b62f29c4e06d79fb35a665bbfa433949e624c53740a148812febd1b0c8b (by decide +kernel))
 (k1 6 9 15 0xa4d2c7cf08bccb1e7b91edcc533c23fab1db018f3dac7c9edc2a4227c0dcbaca883af3026295aeca35c79ee14d175a27b1647e8e8b951523c46e79e44f2c9a549464417c0d7993744fb3e64d28cd73279f2c6a3cda2aa459b7ae2adcc4f22e799e5cf75b639fdce8912896e7c334a30d22b756798ad72d4bc5a2ec654e16bde2b579a25cb81b160381adcd0c7bda6c13c0647ba93673c2b817d0093a0ae6582eb7580c1a68d8e5b57b9d0f7e02b5cbd3fd64588eb3679a65b3a8e4f69b8702f677ce25cbb5b8194bb7639ad1698dfbf07a14614d1385c3227b73150db4ac31266913cf9f5e8c8b9e6c9ecb1c56d9753ad0f9d8e00acdf2bacfa26e350e1d696302669d185342fb2ddc16e176ef4ccea553bb2a8e9355b0acf20b69982d6ee47d1625b2a132e173cad3058ceb81aadd898168e59a43245c0d81af38ad8b0e62912a5eaff7af18fa5d6f4bf5cf314867ef13e79a3353c968907d9a70c98ab327864bb6c7a8e078902e25278adcd01ac4e4f62d39b26268662b5ce57a212d8b5a619b3d8e0368bb2d627830cd664b0c9d457c37a84b62ca3af5d7a16d3595ebb4d12e4bccbd73e73cd47632551aa7d1830ca9f430eb34ba363d2e9cc3f17fd62395b6d2b5582bc49d06579c56c5e2745b625acd8cf9c24b84cd9cf322d6b (by decide +kernel))))
 (s 138 (s 97 (k1 6 9 14 0x31a4356986d71d643b893841aa89e80f6b8d427096ef435a61b5038f163ccacf59a27b8d3e19e3321b2dc3d418d23fc5e34d5a2b5f358ad29b94d4ee83c2f39a290756bc376af550f35dcd5a217b24504d7858ed51f133e72ae78978bfc876b83ee35da6d516c0c2b7b4cb30e0e15becbfcc9dc691fdaf5154f4b5ad3a27596bde924c52434d9da6a825e24332f89b0d8a9787bd72b0a1159b97a5b0f105ab7a8ed53ba1c36b8c86c0d5a9c5ad47089773966cc9b2496dd7c6fc4bd6a35bc812da3ea80b4696bc2ecbc4cfacd9517162dea329bc4705368a6947a994a1c469cf0b36775d7a5bd4f089742316b4fab45b0712f6b58605c3bb2d179be57682461378339595cadb4dda7d961d0f0b0cfad69ac33e68384831269939fc5b8c9243d4bdfd5c4f45a9dc6806c130e729eaeb2e3a2e9516a7381d36009751d66541964d56060c9bb01c1b36ac32934b3665cd365a2dd7dcf55219b332e49853 (by decide +kernel))
 (k1 6 9 14 0x213ee1dcb277ee70f0e1f311ee70f91199be32d590f8e43486b56a039cf3b51535c3ad00785953653eee58780d4e5666f1fdbd1061dc9689f59ace17198648d4385139cd6641cc47d9acda4f9e1654ef980d19ad7b8e4904f78466b573dd1708467cc76c38de162625e799ab16537efc6c809ee6c9062372e19efab241421b4d0beb2d7cf34194d409c5185d0f15c906e041b872a61461d119f3c3c66977c49069a68f62dc6837efc13dca83b5cbc2c8603826d340f57e37a487306aa1dfa9865919b67adff903c8ceb62cd5cfaa070eee24e835bb81c86c58cd03e2e1d88e9a5824ce1873e785953849b7c3c2919556ee535063b6c8060f0b3e6e340ba045aa358f41ad5b73d5c180c93c771659674db90d0a60daf8ccd74321aad65af1513c540f25a8c89e983246dd3bb5e44c4dcd6b9e635d656f868e9c7a61e258cd61d5a248e69a521a0f548e8770658648b45a8b6d89dfab34a777a12d03a71b98968a6df866bf7b071e16231513f0fd3c5412258ad57e1a2a234eaa2dc643356ee53611270a7346b9c7d1335e1f575943b17aefc794d4390dc6b5b16f59a4d2a7c182a761b2b9f85c27c916b5ee5ba7135ae70e6d5ad6cab557b2857a9b3f32c4d878595355fae79325adefc4cfc6af91e00ef843344fc222d532d6b3ac5700adb6e64cf227c9792eaddb64c3066036830366e588cb6c8b6066af1ad8f085f5b58789b01b27fe5878e73842fadae7ba46bfdac5e413361c93a262a1df09d2e72cdc3e94ef6c61c930668e5713cb6c562bf5deb44b02a6b5b1703 (by decide +kernel)))
 (s 141 (k1 6 9 14 0xf9aafa93e617f934e1655a2c9d8f0cb1e8cc3f4fc757cb63d6b65c3cab8ed70c5c8ecbfcad0cdc3cab8ad62e46031acb28734a21cc29d2b1c28cb42883d2691e60313f566f43c11166fa661cc47d900c7f4e1c0e7cca9e1743b5c7f29c22d6f25b80c96a6ce94d80f333c8735e78588ca685497d7c78b5bd8b7ad13f45557da8963343ba2c8d06b1d0e8989b69b19b5db0e6e5cd67b7875e0356f92cd214ccb30ea77ebdd68f74ee34e5244949862258ed8bd64c3f3434fd261a693bf566cff23d97929923130a785a2de2fb9c3c4b9bd8e695ef37e6d62765d5c9032941dac931a6458cd438b0cfb5fce67cb41da87179917abddc0f08735ee3354e08f712d6b89bedd420e47693264d8fca96b01afc33d06334a6c13ea33f737dd06d8ec8b11b9615fa44f03b549c368f2af93b8ed5cb3355b1f0b2a703 (by decide +kernel))
 (s 97 (k1 6 9 14 0x2e6a1c3bad0317f9417b7f987c76913219a987ec959127e5030dacb15e642b89349a4c2208c8f590a0974506e15c4703baea1e169291321c67541ba0e06e5cd64b4b56b86dd190c943ba0eb39dd840c55c61b74e8c0d1418f3cca17d3c0ccf080839ae477365509dac0127690ca1c296b75f71865cfbbde50312743656c9f95ae0c7b6199163439a1c2900c364cc3320333dc39a1e76df7e01dc29ea54f348738ef448183345e01df143c8c9689ee75ac6b51f646888e3508475aee339a2caa8e541bbf771f570b57bb91a78bfc83781ca44fb4b61371a2185332d72b7b2b5e25d168dacc27d157395d2f5505108c12bde46a77427e68babb261b70624dd377ab8d4656ff6009ca4d09e52658f6ec6d1f4af559a8fae77784be268f11986c99c8d60099bcc90644c12d79906d326db4dc4992d12db9b2db9ad5993ad6bec90b4498fed144be9cd5799cdb98730db9df2b86dceeb54cf5345b8ed53ba9c96cde84ccbab1af32d7e27134cf899a71364d068a3c13990250e1cc4af8c930e89ccb874cfa9b273bb8f175b37853d4b0e060cf0b (by decide +kernel))
 (k1 6 8 13 0x59a55aa870a529f356f9e17434c990ae1644bde5225d0f425341922b4c3624ca8998a92e6489322699949161093066e5c0e550128d721e32a8332cd6956f61ca8310645aae0d41e0da2d141335ca8f71ddb2d61eb37cd1186f06b0acd0c69caa77068fa1a022785bd64b4680f59222d50f0f555505b14c8681cf9bd335a382d1a6434898a8d6dcc4b452ac3defeac869f7869bd561ebcd154a08e5d1c39b270fabdef470b99e8358e45a643bd5fb98ae25c3ccf0b5e69913be486913f2dcb818566903ad4aa9dc654e52a0d4076a25e9be1f6aa3c4f1f0f65e661eb4a36541879022ecbb5d55bd474b0971e0d451a70b13a561bd3c2c0635c666f514b379678e4c30d827768961c2270877067590ef7ccd78f6353bd8de18731af0ba1cf3 (by decide +kernel))))))
 (s 132 (s 103 (s 141 (k1 6 8 15 0x39b97e65c6a7850e69a5c7d9c01ce26937c56999c1c56b5d8fd307a8fcd8fc6ff1c1adda07bb3864898ab77d034e2bc42998d7265c36db31cdb20b051c99305b18282993a27d9b67d5ba86d5a608ac14298737279934a330a2e4b3e0b49bfed29f9922b01b94158ad4278391631db79f7ca13aade517e642998c069b7cf4dacbdddc6e59a717bbf961ec6145afd23df0f670a0731dae3f2e179f248f5a76b438e306a5e660f1da88b7dd48f61cdc4572916f91e83c2998feb (by decide +kernel))
 (k1 6 9 16 0x5b4842413a64cd7b9ad327e49b9d1a9af7cc8656f2663bf00837eb9e60a54d479932fd5f1038f3b4fdefb449b96693499c0e59bcc81f1873449b132a7b926e3de13b9d21acc9966e70def5b97bea6eac8c6b8a0f39daf78b2d8e3718e7121acc9af375aebd97bc99a33c78f84933066e5e8db532fc1d68b356093a5fae3224c5f5579eaad7295e10c6b9e7e912f69b4b97f5be568471aca9813c48ed1da0ced2d78ede2c99fd70b41466e7e2679a0d03953b1daaf0cba0d13d06b5e742673cc14a98d6a3ca769c4a8425dfcd60664d95f20c32ec4f136751da7eb9e70b4ebced26eacddbc78135064d79da41baf097d383fbc9b8f3dca7783baa8cc9bd74cec7a0a9def98d705cae35da69707291bf031329fa74be66ebf94d3b967f0665899939e67b4b3ec4ca09dcb656252ad3d506e8c624ae0e9569a4db0d8d7d9566f5b0ed4116c37f918e06b17b54eeb4eeff6a00b3779fc4adff9010a104998eab664df691fc412e1bd7df72adc116647ffcab7b631711fd7d90ee0c56ef9060b3126e5c0da9bc5ab5b9b13fcf7752d2ce9b92238d620b62491093035b9813a9bc4c8f635b8d16c0a2cc1559f67afd5a4593312efb44bb8d1ad39f537da491adf68d71339ae3519f10b1596a3581325d99335b99e2edcc5bf0367685ed2c409099b5385ac5fef24b17fbc470916e0aacc49b96bce2b (by decide +kernel)))
 (s 109 (k1 6 9 15 0x6505051381cb3735d670f15c00281e6b25a6725a67b27820bb182b7705726e366fd19170b5961963f4d92b38382dd6e6fdee7c66c651bd29aeb2bddc29375b035068de4bfb1b93a1abc6209332e53797242d12665caa9364da6b2acbbd92ec1404dff5b266849d8e9981347ef1a9be66a7733967f0665abb136bc9699cb3ec49aec799cce1ec69dd49d2df7f4e9b48176650ee74a622dca69ce5329faf9234f4784dd53b90726a7ef1a68c4b3dbc91ae94867b5bbd734fb025ea5bbbd0d998c8b619677000d016369bd356b8ee424e6b1c99ecbe6706e519b2e6b83b1c17c9b53004ccba1da4cbe0b4e264f2f76765e1ee4f38372f1a0659a51be2e58a9763e2cf6cd02a93f4b91726931fd6459b3c6ce0a05c04d77360b320a675d28975be971778961e257be27064a579e57b893d660cd0689756eb35182cc06b9eb46ddeba0d5e093a58c873c1933e4ca409bd741a835798938ce0c19fd78901a6049f5838986afaca8b3709fbc48c4f5377beffcf016093c1d8ff3e4eb4e992d362d6ea0a0d5e0930c89fdab3e74b4d998ca3a24a133589335e980f0761f7532e0143aed6dbeeb5c6ca14d06be42803076712c146ea58da917f9e1fd66cf298d6a3 (by decide +kernel))
 (k1 6 9 14 0x11932e64e295c191334da4782c8f80d341b803be2b5fe5c9f24287c31d8cb691ed3489c6e54d6e5da4cbda8b756197262f3a675975eae0fb5cbccb4dadc22c95d56fa66695ee4ddb9cd675fd77355825eb2f4fadcf34d6449a9334fd4d6eaea430e357aca9790bcf122de0f06cf359f3a66ea3dccbd2d32ebce53f7db73666d12ea5fa9830b4d9f58f372f29b2e50d2e6d9d9237bbe6eaf5bac1f6ae465d2967479b94d7f59d604f1d3964f6ade59fe19475ebbab7372e6b75aeb559fa4b244ec1d7059ac1eeae5f09a6d12dc6976319eda51a7a322d86eae75aa6f42d5c9873cbac16e5d95d60b71f967b48f900bc9c3f96c982021d3b188ceb2c9e6d6b9e0dd4087788cf9ea5338432c96a8f48f3c3ae747898e476bf7ea7470b69bfde23856b0645af3060a6afbf114629b4197cca9368280caac6443ae83961582c1f096efc91accf67ecd9cd8e5ca7120cdcf94f65abb1ad6c301ac106f77b4d9cc6b5a650b8a837cca9e9864cf17d9ef3178b3126e5a933539a65ce9675ad8e737d367b2197b9a639105f9789d5ca7098af2bf2ac5a0662b4cb8662f31d8dcb71953 (by decide +kernel))))
 (k1 6 9 15 0xd37839f4952654793ef294521ca50e14dcb7534fdfc3fca9301b8d9bfef2acc6eb4f389cdbcd802a17d9cd2a22da299ea422126b5b26b37c026c192a439a9cd06437ad92a405f48b0effaff2c322dc9b8d12ee7eae54dee79e57bd33fae53aa3cca6e781305bc7d575a2789372e6ff4e8259ac8b61a4d33ff3c394877dc892d7233db378777224dbbcf5b9caff5ad645d67c9c02f93824d92ff7384f27055de668966f4e7f5b9675c0d1532e5cae2a334c1dc845e0c16cde9b4cb0572e77fd1162395470b997199492ed54ab72cf689ed70645af30ada695e6056c0cd3379a5069942ea4fcb4ca662f73e06a5f199a5ebcdea2136a4bf34c8e6ba1daf949ec3940d8654f72e5cf69d682d224a198d02eb340e835e8e4d8682f254060aeae0e3204c39da6b21dc49a0e8763352ab5038d66b4315aeb449adf6348663157a0901ce35006e71a92cc6b45827f97ae5431d8cd78e5403d0452398dcb9ad16abbad5aca9c8a4ec6ee699f5fe586b79a70faab5f9f48964bb52b9a254ccd3871075fd6d344fd5a23776a8ae1cd86e4c8b23ee9155a579a4b435e36a03a00a0a24b58add2b1b937a6eb403bacdb0e5de9e0f529b6c66975ce7354039bab97aa7b9e399e08ab15ba8d603589e37f367aa186f06f4f55cbd2d31f56b589351cf3 (by decide +kernel))))))))
 (s 103 (s 121 (s 120 (s 147 (k1 6 9 16 0x2a42905e06b7703d1982879a48cb20a05b9faa69c59a9159e858e2839e0168a44e7e3dc992e7aaf8a0c0b54a3721a8d51ae7aaf9165391956f378f727c90f55062838bd57154c0b4aef9b2b52e7f3953cef05cf2535cefc1e2dcfe3531ddb6d1dfdce32c1427135e1b2fb9c0b8f3cb5773c8d07abd4855936f21abb8c299560b8929ae0ae47934a96e702f1cae6903d4b21d536268a9c03f19af6372f0a6496e09f95d4a993b8d06559ad57c669be78b5699853b2df304023962e555c0ba4857a4cd391d266b90c0695c56899a2112916e1ecaa34cb22cd4ef1df9a479b8f19af63429a57658ef71f39b086374e58f3349a4ea2f91904ac06a370fcbcd4d987c3359a03066bd271b80dfe62441a568be903b73eabacd44b8035aa65920d5f0b22f728735b1c05fd395997b936ed5cd375d13f4cd1048dc655f0cd67214d06e17ca79c3da9e23cc09162e94435cf8f53826a7aa6cd5d1e364c0ae87980c99e207420ae8c2b1725d5bac7980f86b7742065abe331ee85e17e3c48f234488f34c11ee14dcbd2e06a922f3379aa4f340663052f710c0ae036c9928580daec9024568312cf2e2338485bcd52bbda11b80f4b44eab8d1309a5866e30a6b973dd32dea5cfd884926645e17c9e00ae341c8d66b9e96d5c764c86b8ce775fe5738042e5cee559d69932252bc0256d95a79a0351a55b8d321932d0b12e72b35c6f0fc6b8d06f5655dd64385239a916b9039e539c2a9f44dc61962e652782e1762f443271cf3c712af14af9267e2ee84699f9652e5896dcd0605993 (by decide +kernel))
 (s 132 (k1 6 8 12 0x1930791f0a4b17c1e4590e53b798ddaa7edf95ea42f82c070aa39407493625f25cf389a072da8c4a6898c1f503c0d4a7e35cd56d6940dda3276cf2b6cddfccbe29d33dba7005b529e9705a249b4d106ef8a4009f57bce9317be7dbc2e252bd1a72bb6098c46f1f6de2f35a7916e65dca2b6e6258ad3c932af3a327232bc532e49320bce9b242a2b82d06c9bee77a0d1a1933c95e940a159b32da2565db6e2c52f4b0517221c0d52cd61277a9645c5649d065d9274cd93cc0685e5b469de6af49a04d08cb64f1e6ccb6c3f563539f175cd068d70da85ae64f65f8de3ea8b2758b0ab8ad06e3 (by decide +kernel))
 (s 97 (k1 6 7 12 0xc513f6f6496d0aceb2dbea535ce42d9d2469857eb15f586bb594cd3e4e169ab95b3326659d34cbe6e766cef3bdd01ac843dd6793bc83921dc709f532e34c06ca7791e6b8d296c2469b37d54bfe675b8d09a2df3b2c132efe3c7b9013a4eed32759b4c9b752d9586983bcc98d30af26ae48fb56ff0c915b332665c563bd4ee14ca3cfcfc79a997e665b62fe5afde2b9e658fdcc98562cc926cf4b (by decide +kernel))
 (k1 6 9 14 0x31b3dc4fc723fa9072c9a87c5b6b5047bb72b992eb21f0c59f2a1e2ff49d1d3891e4bd0715bb395a74daceb95b0377bf0e56f56898fda82344b884af2b59a14719b385b6fc3069288e94699d7ca994bceba4f011d28179a09372d3235db6f32ab728bd32243a74a2ccd297d288e94699d7b592493b5c5ecb48f6304e341270cd9ae64f08578552de679aa12c2f8be5d3e1ed5de6d71468cc77b14466be3acda9898b38cc283712dad96e9eabe5eaf0a3cf8bb66b378f19a2d97abb72171f166cf4b15b8a7474e9445b7f4b77e38b321eaf1e2ce51075c5ee592518f9966e449c2c77a64c44313166834936dfbbc79f9d068f0468eecc9db3d2fd4d3870be3389b67ebe34af2b454bd395df7ca8f1297d67282b0a7c38cb8cd9c13019ac879b8952c8133c5852ac1da7b42ccb3ea2ceab79a9911a335c068c288018918bbcdb200959334ce3678feebbe890d1225d8b954d3b66e5ae5ce14f363bc5795adcd2b19a15742112cdc7db895d8ef94c688f399578954252b1a5ed4bc46033ad92192ade699e1b4072586d00836af9e19e55b8f15cd97e9c76b20030ace9acd44cf3c5e523d8d00717a2c5cd243fdef17a57c3656c5697855966a8a5e15bccabeac56f159e534ab719b3473b832cd3375e4d96e2086db40ec9dee55ed65b67807a9a4315ae5897cae78334ccadaec57a6469ed78be90a51ae3105590c5988d4bdb6f84bc46856e2cb4446857894ac060ef70bc113a564a02199444c9a99acf3badc1566cf8663 (by decide +kernel)))))
 (s 108 (s 155 (s 77 (k1 6 8 12 0x1ed03de8b687354f979e7df89d14804d530ae247a3aac11bd3be6609aa7186e006bd502760b31a60aec54db0eb79e8f8b95b592502e1558f5c0fabbc8280cef93926c363659adcca135165b9a47eb72c66ab126d37525bceb7ae730ddf688e8277973a1384c8cbd2b7db6b95c3273bcd398730a64baa606fbce81bc89fcceb39b579cdabcc36736af1a78e56f9aaff550d4aefbd542cd635813f4a1e4b658737cd49fa5c684ed6a96ed03aa5c77594e1679fd643 (by decide +kernel))
 (k1 6 9 16 0x16d95e6605f44951caeb7166496aee56cd129de57ab0ca8ccbc2f179e63582fde3bf3bfc9095119209df560fd5a246fffc518d689bcfd5111ddd4eaceb326f5fa59447f6dfe20530380dd391fa86805e66e7ebb4776091cc9c0f5215c684932e3b9a85b5cb526859a4d38c6aace9090bb7ab4c82599c143840cb8d6032da3796d1be465b487990065dcb81fa62bdb7c9399c2f958d0c98172596473e15cb6f01cf90cd4c799d3c2bc244f1a6037db20ef720aefb47716d1dc75b93508685de7e86805b8d09fed01a2cd5287d57c6b0db9c1dd99729a75b8d1df9920ed4e964fb244c0e799960ad57dea682a8d02f8bd2f26f5759ab344f026a0c9bd6a361383c5529de4bd66e59a4b6867cee58965983f33aee9ed11891cf02ed9dedbe19765b265ba12e0333f6dddbacc0d816e364fba81b962cd173c326773c32e7813f8209777cfb699dcf1265b4b6b96f5ab359aacd6038352ecbc7acd21b8f86b8d567fb70725aa64f06484f795c1f255693f07d5fc75983a9759bc7aa486e354ade9de4b35bbdf2a921b8d14ee024b1dd9ac1d4baa48ea9e2dc7e35b89de4bea664c152e536a680dc7747360eadeb264fabe1a5df7a0cd66d5285e461912cd7a6987f5825a7392dcbd5ea93e0fa7a2439e20dd6439e635b1324ead1a560aedcf30ec67564b1af8b98f33278179994eb730dc4d113dd8ac3573fa69931ace9eb44d7630c6b95a2480d605a73c4875524ceca05e9bf10d614ecb86dfed43dfd66e6d9c2671af56ab3569371acd38cc86034d2ace538e5675ead127ab5471ee56cd2eb387356e62bd6bcd5b9b9708918c6b92c0680db62b04f73c4980d11d8d6502fc59a5ab1ac2980d2b (by decide +kernel)))
 (s 147 (k1 6 9 14 0xa9e14b942bc0bd13d61b4e6a8eb2a5e8b83f56db74f4786daecaf7ac680b413a5f5755b6d020cd11d216bb5cfa095c3b7e274ce9387a1ff9c205aecdc70ccc68129899522528c69d48ccb2670da34c1486e97232b964cf4ce898980f8bd4d25419381a3dcb265de8ab01a665539d27ab2232d2dac4e925580c46bb7894de72548ce93c7d65ab0ee032da5b497f6358bd50f3d2eb6d13d703527a91cf96409e57a652d2e10a9eb3adc7890dba5c088de10265655e36aa44946604ecb849d1cfb1bf5e16d1605deb81824d6b9722921cc069585304e9e4bbcf3c72fc89e9ddeb0db61a8b574f7afac120912d3981709a4f1615cd3c5c4ba330efa913e9344c36e94295e573a4674973bd605a0d53e9805f1d3fcee4a9e2b0ee104b32684c14eb9180eb6cf77a41ae583a7f9eb6cf7027a51d86cd204070546a9d55adf3f4c09e53d552eb5a7bd533844aaa7bb240be572dea8b81c970b7bfe395fa99e75356a94af962a7e919b8eb224a4c14e0f792d3373fb9bd4c123fc9633c686933763134ae158bc29568915f89e95d2fd7d3bed526236db2cf956ba6604f52e7be7815664d4a246864ec374a5799299a1324de52f81f2b177af49b6f52e70d38745866d47b92602633ea3defb532b7a92b9e11939cc4db2febd32c3b67a97c3bcc31d23d8b368caf85709565ff3d9b85f26e37e52672332e639e1d643 (by decide +kernel))
 (k1 6 9 13 0x72aa6fb9d71993a1e61d354c81711e569902f6dd3285c598d302cc9c308eee6193844b9a996fccb6daa57b5c8fe99c6675bd699748246981e47da4b579e5577cdd275392660799332f46993a6d9b24eb4aed6e51136b99ef59d301bb93ac4fa351f1ce46ba1335a3c6baa40bd1e74232acc9ced34d1ff903857bee7588d26d1ee7d50934ad66a37444b65a27be79299d642b901efcb8def989ceb50f5ab3b1a991af45fa69bc8dc84f04ed31b82469f330da25f1b82d53cd779bb2e7609aac1689e05caf4c991098d3567f901a67fa509d37218b3450910a68857fae738dccf05bb41183347a88bde858cc899d7c344eb7f2e93729b6daae769240b6da25f8d520b6dbe0b6f762789d53c5d330260a0a45f8a9b8972bccc9205a138ca242fe650b2cf47aae5f2bdf836aba6ea9ca7c5a8f57ce3de78a9e3e9b8139c99e23589ee659e9f55cb41b0b6df6b37e39716a3e5f3b12a9d3ccc0a8bb664903e0137c5b55a3b9e2c86f1f04c9205c06262cf4b (by decide +kernel))))
 (s 114 (s 137 (k1 6 9 14 0x11512ec4af1f5325fba9cf345873acfd656b38bc7795d6ec5c32874ac499275865c32856ff7e7cbaddcb32d9597cfd404c3217f131a715ae44f96e49c0e5a4d21b75ca53bc96a4d5d391715f5c4d39b5de5805890130ce281782073804b4df880becf3351e966a87f5abd3214fc992d573255e57e2d0ca022e64ec9d734cf0df1a651ba672981311a6b2cdd8c40a6cf97fa61a8cea02655ed634cd25b60f2ccf384961976ceaa56d9626e5926cf2797e6e34f384e5864d33fdef224dcbeae2b566190cddf250a559e6f3e7c2695bed0ce13fe715d0d1ef67de4ab32f175be06cbb7e3a33ac80d2acc775634ceb1ca5ffc8bcf69104982d37058af4b651a6798bf52736bb7f5f2f9e59cbe7a2e2f226998bc698e6a6e2fd789fe15e44e2bd2a4a662b1a6dcc4be5f39178bc18bc2f1a6b365345ea96b68aa95dbfafb34df094f21b37a528bbb31a60b05e9344e8889936d1225f1716bb7f5e2489bed2bc69b73e1ae4154f08f6c9982c9ecb54cb4c6a4feb61a5517a67cbed634e069931fab06ba644bede8089f56d9f39d74661703f66ed0af6c85e252cf99b6481d1aed6835dba0e09a648ed9e27e94ae40eba26035b3c5e6b228bd92a3f4991d78942648568352fe695fcb54f12347e7ca6590de56af970fb2f94cb52d66f299645d17959b3 (by decide +kernel))
 (s 131 (k1 6 8 13 0xe50ba815a0df6f516cd13e726113e8d986de6426cecb1cf33884f15a1cc9bfe6d98a2ccc99cd42ea09b9b0c6890ef79d26ff17156365985c7813c54ae3d47abc5140a037dcb1716649aae6cf6bf180ef3536944845835df8228f1409833c534d77febc5cadb255f0249f74797ee158331667b76ffaf4c7e7ad4d1391576fc66cd06b57321cd65ba3a6ff59a54bcb0099a54b8ad22d09a4dd3b924d22d464ce0623716a9c080774f1093c5a65f5983374e564451ae9e2067ea17a10898b31cbf7a9aa0f2ddf03f87faf28176f227e33672a79cac880a8901cae8e5549d37fac6fb644278b934734b39a52013e5c5d2779a668ec698d3a508bc5eae2d464cc0b (by decide +kernel))
 (s 155 (k1 6 9 15 0x1f691723fe7cba36bf6a62deab39a80322cdacf3f5f66a930e675f2dbce2dc5aacff265add39e4febc0db642ff2566aedb675bfde736b37ea432266cd66c0d6efc5b8d72fd2ddf8f36f0f1e75ed729e5c1a9292e58735cd2f174a5790d3224837c7b5ca492d4b2de2e0c73b5d498738260359a6ddc8d4afaeef8dc973e71ce70db9072c9b7c334a8d4a367546901a2d006911896bb797ce233da6df8f7201f0db9c660b8d2320dc88342ae3305ce868030e61b48b8d24691e2b868442ad168d2cbeacc7792bdc69b028e5924db834ccc71d3235c290e69a2c4bdacd25414ddd3235dc6913e1d257304d92390ad14abacde56438c8d3d284fd24dff21246b99332e52dc23c148f2ef98d6e644cb6996390034c2b0e685e29242899b29b72a0afad169516d0ac69d4d26da46c9571342b22609aefd57f736dbc5c27836aaa9a642fdaf979955496e35193a26bb6a86dcb6cb784a9615a53c795ae6a916b973930d9b6f9808d8e47f52db6fe56d5fa688676e664fb2471a4215d530e7f92a3c852732bac8d36c8291edcc89f5605bed1605ebb4bbe4457d567906e3bf5ca733260913d33c7c49915193067aa57997566d92beab7264c59ed63bd4e62f309b9d34cd10b2ab02d468e75fb856cbe7eae235dbbf3bcf9e38d4d8982edf2902e34fd72bc9a27a9aa4feb2acd9f8d93c1b9310a46c9e67aed96d6cf50133da559ed4276fb44c283302e8425ce4482139b9703 (by decide +kernel))
 (s 143 (k1 6 8 11 0x172778e78fa2cdbaed22e9c461bd2728cb0ac3998d32748d7fac0db248990dd2adcd8271a5268ba22cc3bdad36704c066a8412e39c545b5dffaf869b72264dbca32cb6d24c855fe5326ce09fe42f45a55f8c69a170e9d284bd0d26fc11968a2acc77a27aedfd68ede8ab38cfa87372b660cc328a95c67cbab742625f1446990a16e69f2f54ea366659132da47da56e234d98d331eed10348ae0342f2bedb996798ca736495e15c6799be428acd922cc39ee558e5faacd47037f5b276fcad93b78d336703 (by decide +kernel))
 (k1 6 9 14 0x5dbee7a75d509eb939f5819d749bd5013395eb03f272b94cd9ce7d60675ef9996a9abd5989323a68b97dfe12f7fd11de40fb280659b3749d192a7406cfc9ca988c89cebf513d56adee6991d6276fb6674ef9a57f9044fb5f9d5347b2db9fed6272aff3e703fa8d0afd3a002eb9be6fbc504fa36b99d66a23789d30302ee7be36b3a60a07b299c0b8b462223539f9fac0b04a2acd28ab3da35cf688c0704e181b250692f5abf39508e57ce844bd7da55813e9a831a773b95fbd927b46bf5326739812b14df9ca817d6e35cc8abf266cc2b050a320372f33c6815a1e1ce9690fd42faa261d577ff22dce90ba00ced644dc6b56573933e724cff2579d634c0b048d013e9cbd99679eaae607cab91a799fa71295fa42b6cc1012cf122119605db364c0d23d13826ca73ab03ceb3a7192be54af1a7897485314699576cc142ae62340f03d20cca2ac478ba40db44c36c33da11744a504b9160de6cbea4222ace8e6c1e8b11873954719ed1cbf51019b6fc91198d08873b5b239218e5f345b77a655624d15bbb515e737af2bedb6094a69796634c16af4a264ebaeed5f45e2b5639a662302d59993 (by decide +kernel))))))
 (s 126 (k1 6 9 15 0x9277f1f26f1e59f4b8f2bf0fd3c71af49d704cab45bc78449b8d0e22d4228e19566335b7c33c9308f0c8d9b24ef21f0e10ad0b7db5def7a578d74aa7f9736f45f9529be7d8578df94c09a3fdc8b9273991c93a3a513d95caf1a6794ae5222ad299d70a25f94cbac95e35a8deb01bc78df493af08d77dccb45b2b85fc835a57f34486df558ba56a8138f2ac6b45a79b2fb1371b27f2d97c4d09c7d246bc8cc69956f57877da81c573cc46d37e3f5701b95a5fcb7c2c8175097e566362f0e799101597de52f842b5207382655d8d49aa75a6c419a04cbd2bccfd7e5f3e5749fae379ac13ebab30e655de64ba8f48568356f02f25a0d93c829339a3ff0eefb60b19bf7e56234e60362ac6c5fd4e1e525fe93bf8e15d96f5e2e29cd92136f87d953c843039da85437b8cbcad0bcdb25c4ea47bce69b3e54af277be944ed91af2981334871098cd33c66c92906b518cd2bc4f0c970da94c2bac95e6469426a4e2b81853c46f39b251dc6f31fa26af1bda9df732e330795be637a5699e1aacdd30736635c92e743f86ab00bae615dade57e38d93ccbf1f2bf3ce9cc0f8cd96037d9435f6fb7d676dbb26e09f091bc2ba5e159592e5e07ede4a37f16e32ad3235eeff49b1c6e91ae145269956e64340ae0715d26153b88d366ac62694393bcab41a47d9e55fce2fedb5c62fcb25e75a567cbe736624f97ce75894bcd9997cba70a15ee51dcd889b2fb9d6b1adebf498fc2bc2e46b98ff1469accabf4b905e944bfde2f121675b8d32ad59e28d192f5a646ba16759a616f3296e9acd5db92fca44e06fa4c90b5ac46a1fc5b25eff3b25cb0666ce33d4248f305a8b4c7e3cd29cbbdb679d6c97034e3cf2b790cab1af8683 (by decide +kernel))
 (s 96 (k1 6 9 13 0x314cee7ae406d73964eaf01a6f5b2d01b679964b2ddcfd4558d6439e166a8b695e844bd447fea267fb8d37ac87859646fea3f22f1e0e43219567fce2f0ce3d4431afd6964634cab051ae15fa711ae397efd5a166b05d565996833c9e5e8499e73243b2f1861102d220d10cabf52398e3c2c5dc6038412bc46d7ab84e02772d51ac09c0ca680f5b2f50194df501e96c4ec68d7066dfea4401aa06be19573ccf307f583856db6d6ed0272982c5e79f8f4bf495fb5e2bead0251351a65f0c7354301953c07333bf32a319bcdea835c3244f6bf49e5b989fe9e1c2de2e4088c7fd5d16f5e1789839a60f17997e9f3c1c2b9586e3dccb8609e221a61febdc402674aa7adecb48f81833220d3d683367c923db867c5f50be0bc5e2f0301b246b8ad52eac06a9fc401bc780e031371c0d73e5702f8a69faf558b857138ad7384739d64304ab71a35a35891c0ba832655fae207ccb8dfae4b627a5cf344e664f4e78c90de3cca6a4d1bdcfa3e1bab44e41662b1a65594dc78b8d39232fd25b7d3e36e7591ae6505fa6b365a881857e901a61f1a457e9f4896dcdf69b080d207099e3429b27d6e6186915b8d89a0c0b (by decide +kernel))
 (k1 6 8 12 0x1ebeba4c4d2b97ab41b894acc1001d278fbcad6247bf101ae7e2cd249f1980e603a534dad33faff204ed5ab8dee4a38185334a937312f5a0d1ae24f3ede03419e68f56e3599a3cf6837bc9b384998d313d2f32ddfd6dbe9e3424ccb851689715d83701b95910b69dec9befa5458d695924dbdf116856234cfccf971e7b4f5bed32f6425ea09f94978d683596b770ac6980ef26796d13c73e333f6bcda65c8bc1e037012e32f95a13b5a59f6797a5624fd3997be0bb9bf40b46b1a38c16e64c77997bdabcad39a0c0b (by decide +kernel)))))))
 (s 109 (s 135 (k1 6 9 14 0x7663b9ed627a7c3a7f57a94bcd254f57ef62fd595a78933da7597e9e692a69cc0bbc830cbc3d7c672bd2dc9aa418af3247f73ed702afd205dcfa266a64568d6c4c0654fd5402d9604ea0ba7e1e65c603d2fd56bb7715bfcdbd475657fafaa8d2cd58854b2c976f505598d1244792aca865f81e74b02d6b84af1be133f0c32c5e115625966371b1df8fa7c58980f4bc2eebc6ab82d57b2ef2a5e49c9b8dca39ae4cabccd3702f8d571bd46a9cbfd44be138e29de6a915a56834cf678114d44b934da53b85524931341b6781096dce92894e293c6e5ce6f9dcbeaad605e568340fc2b271e962ba7d9e6744a77b2f3e9e05e29cc40bed7cd51956d9b2ea9c259973a7a7330ecb75104ed7e9b5ad759ba746f63b3b7eab17fad66a8f2b526e4ca9bb3064f24c2609ee46b03e24e80833aa016e3dcb9ecbd6efca5cddea1c6038af1cef8e77506bd7b8e063b2e1b50a61912e0df128ce4bc4c9f89cac1be26a9b8c0ba4aa693e3cac16ab94d03c92c4c174983371e65520dc49ca6cb89047c301a56035c6247b1bf11a788df6a05e4f7034feb31ae71a59654ed28dfaf0caedce6081624ef3d51798d01c311d0d1382dcf8fd44bfdc6854eeb59a7429a35fca28ea7007eabb619805db630263459b7790c6b31a61facb5319b671ac0066c33bac151c1384c6f1c877646325aae6b4cbf001fa837aa1d0cbf0cac0b71956f1b (by decide +kernel))
 (s 131 (k1 6 9 14 0xc94ae47fe4c88b134a13304ba68a09eaa57dcc57aac39abe799a22aba2c098d69b70365e8344ba0df3fd60cceb736982b890d62a5405b2ea332a2578b51b8d313266b59e4ce1b60f2a31c06390512c0e42c66a4a63425294f7cec3018a8243b19299c01258bb8c0baa66a6784ce2405ad775e3490199c131a006bf5d1f17d40c2b17038d643c78f8570430ca3c5ec59663474e03c2d126f093793f26c9e431af3247b2cf6a304a4f02d6b3541a05c0689f949cebc6b119ed26f7b4c0d6c5eb3d5a932db746bcc689e0df47b912e2b7ebb0e59edb1a27813b530a362e4cc96aface37f5daf64cc9d6d202b7696badb135cbbcd1755b0489f8df56c9a8066c4f955227fdea902723546c4f072344ab3d5e8ba9bb5c2d2efccd0668c5198c6b92e0734de69e5b99e529c23b58785c2c5e474a724a8c35afb285d46109371ac744f9d18b58161b79ba320a162f978ac9e946e7e301ad951a4d619537278a17c547080d4daa7b260ccc49673429e2d91623bbaf8d06fd6c33cb1c53577cf2c72adba795198134a703e51dac3c3ea689e474a2d6b9ae2de05a272f44b6649b986d29d95f8e32a5d73b5045a6d94aca9b933afb3aab5c2ade4b4cfebeccd147935b314d6f02d73a72094a491c76b0f0b79ac4bbd29794ad6bb2d9327a272fa275993c06c9e94cac56d97ec49eebe44a6dcfc719b2ea84a6b5f7215d49bab0ca9b9329b0c1380d71ded9ae61498ada2e049b536d930669b706624b39a14c06d8c39cd62755f3c9e6cb60ccc30c54531e58e55bd58af63ce8c02694e0635bb3 (by decide +kernel))
 (s 133 (k1 6 9 15 0xd51bf72a38ca30c9b254f3399be697950c8c4e8bdc8dea194b6b13a2ce96bb4eedc46bca6740796d2381eb5dd62b58b9559620586d11cac5c06e0c66a578de8364f02d6bcc81c8f736d3d5a93f52bc8567ab11c3b437eadd118ea0ce2b05a3d1ba5799d1a2b46b3277340e0cfd5f31598ca9c97039a6e362f4af64378126669992a61b4e9f6d919e2b218edb23094ea98ad928da896ee89cae2b12d121ce152364c6c5e14e928dc86b4ca9b93ccbcd31c8cca56035c6233254cafb58926028306b62f15c96895229e2829eaa137237ed769cee7b4ab67b5095db20ec9e1b5c604e2b4a703766636d22cf1317b67c8598ad4bceb01bcd752bedf70eb335b7db912facdcf8c9035411cd32668803ade6c2d5612fd5fed12e6373b95623b66b942ee741b34c32088c36b8ecb49ae72afcb85066b833c48255933e198f738993f09db744e9d2c2e8c8e8364b35e39376238fcb02d93e4e93ae37f03e940bcb7ea066e3c483792f1295434ab15ac4c464b193195fab17b13c49914dd3a50ab64c6df2dd73ba88ad89b8e18bd8bc970909a29e25e7a564cf0fb9dd445ee71db258b381ee40f5903b9ea9a30306ef3274b0decf048f34318648e67bac162fb7acd06317327c3737515b8cab05b9b07b2e4be6d86b2eddc49b9b0de4e344b2adc665b660ed983c538a13e570fed58fb76ea90ca8ca6e1e2dad5e39dcb6816dcf1f6a99a5b3aa693629b3c33af1cbe4a94074b65e944b818334ae3367b67cbd5ec48198dbaee6e8838658b89392ee6c519715a473a319ed13caf4a693526f9315b0782eb34877343be04e59d67ab6266360bf97b2f65b8ca98d6f1b (by decide +kernel))
 (k1 6 9 15 0xed35a64cd6a5306c3e67b3d240bc2bae9207d240e63c2d5cc90d6681665fd64f2398e440e69de74fb7d95c74f31786df67719b9a50a8c7ea05e1526e8891ef2b5d29c577355855dfbd12942af8136c95756715b6699f2f64a99d68cc96f2b5d29c8fb3d91a6f95ae94f6b7278957c098d9723139ac4e455e34c36964a9b0c562959ea35dad31c962b2362f11bb586d26f2376f8a16789b1fd928b7dbd8156d06c5e9916fb5b0c7462acc468b342634d52e792a5b2cc56f5095c533c73bc0d26e05a13f1e34de588cc09a5381bb324e323c486676c82d97254a69588d1a626f351ba510f786841bf4e09e3c166a309ba56f349bbcd21db133190f94ef11ac5e1499f29d6639180d124ae38524f071a13320cb832e7794dc40754e964fb205018334ac0b54d5773a315c6d8642a7d51d8e3426bb696bb76e6bb576c7392d536793711996d90589b5e5348fa3a9ad7e82da35c846653446c8f13188c1466e26c7ff347c81329bf5c0b8d6d9166ecd2b8182aa6d92325abecb0503d0d83c134694c56b1741a3184b31b9cc0847bb7d4498b81db9f55d7e9ddbfcbe191899a90fc4b5da4245d6d9dbd470b5461b978335c8efd084dcb6d8ec5874c0b71956f1b (by decide +kernel)))))
 (s 131 (s 120 (s 97 (k1 6 9 15 0x12a47e9cd247b8dd30701ca9e494590374b8e29928331aae89ca9e5c659b3260c1d3b9ae8cf265dc9c6236883bfc6f76245e931aca7a24ddfd40f05e52e74b91e2348697a2dc675e0d76a8dea21d96bb72fa491e49434cbd67cb6e37aac8e44f472abb64bad056a32cccdc3bb32bace1f2fb221b24d29cec6e365bdae90bfd86f1923b0ee511e6b2cb9f8dd0980e69ccd99b64e66e0cd947825868ef2b5ae56b47572b2b59bd3ba96d16f0361ae5cf951e39e47bd5b034985724ef263f95cad1d2749ad4ae569d731b607a4eabd5c7fd54aa96e5b8e929dd966fd1b2d24a7342693ac98e7cd97c1a365c6c9e93a2e53999beab7fb6cb19a278de7523cca77cccd664dcb018533546581db8dd8567cebf51dac31663b53ba9f6b4a8a78508f78c1da158ed618d6f92251a49f7392cd3018331db6055e6b708f68cc6fb1a4715c4a98d755e2c576003732d4c2f6064e66b0ba7054c598ed1bef3f41a21de74bd66cebc188de2aa07cf3345f79d19827421558d63b4c837dd08e0d66ceb9196d65a1b6080ccb689e43aaf72a515c7b953cbd5e0e376af9c1ee54f1c247fb064c6b152a0b38cb9d874d32dd72bafacc54cebb2f136c2525d44ed6a9e35fad66fafdcd31486b4bb269bd8e22dc665ceaf23dc4ff2971d555f8ee14d4dc6ccdcacc98f7ecbc66cf0b (by decide +kernel))
 (k1 6 9 16 0xc91cefa576e41cbb576fca4345cfb53adc734cc6d5eb972dce14d92270cd1f6a84dc6c9c479ee54b6499322cef99acb74bd16e72a785ba566acdaac86327ba031f2f921993dac2ceb6c9151fb40921b9d9694e118a5b49b7c3472b41b47b8c29824858c4409734dcb256ae6c626adb7dc6e151346137326660f61d56eb35de6d5745b370b3ae969241c683506b9ec734dcb8264bd5f269b3c3cf3f5f40910d51b2dd3e0cbf5789b9ef32db2b6dbf9f65bcc89fd5cb6e882db9f4d8755acd6ae952b6b3e94cddecdaa2cd4afe9acdc1a3679aeeb2379f97b3596cf54e8b851dfca41995c799652b04f972e53366f2eb7ea49def6594fd7e9d66f0b3af1b17941b61fc1a536b41a4dd46d8e69d26b239d1e6e712c29c289fd5e168f74bf2b89b67e5d9b8cf284b6e7bcdcbf180c46a9fca7488134473ddf8652560371a9795129d5789df7923f4fcbb780cb6803a71d5754ca69516fc6ab0a605bcd23b668f51b65b1e08d1dd9938d7608626bb669a2f93db271e7a3de608845a45a50944166089422f79a214d87559647b8dea4e70af34ac8171e72cd3a2c8153c5298f0e1a2eabc4d8cdd7b2ea28bb188d6ccb08ab36149a09688f79a09ed9b1f8904f8270db3acf2e83729e3c78e0f7622e6f9891a98f7755b9a5755cad4a58c99e2b806317c5b2d7377b176064d06ba404960342b9a7b358bd1f55f320179a053e503ae6ef027bcea6ca76f44813de694c5982c5d29640ddeb974b5782608f30238ec9b661b2db8cbc2e9400c2b85cdae34e70d54203920a1134c12e77573889268cd3c9ac5f0557cc8a368f918130a635b9703 (by decide +kernel)))
 (s 114 (s 141 (k1 6 8 14 0x164dbf511c3297f1f85bcd6ca8cf3fcaed88d6ef6b62905b64a9e2cd3facf24b34c899e64839fad1f2eb7b0ef9feb4a754db36076a579a7d7ca4444f66c13c2d16fde93489b67afaa6d9ebc86794af204686594a9a97c5e16f5d96d979aa4db3e5bcd8a1ed4a223da4514f4ea4aa66302cd66bbcd52695a761c9e00be30ae97d6d6c118fc694ed2f439eef1b7cbd9ae5f8e46a37c25e39bacf688f4fc92a30f0b01c30e56d9cbc58e5e3ec9b1a9cb35f2a8ca99e74e39d385679d392f9c8f0af2b7cdb7449291e15f8e0bdca70f6e9d2b2a723463b9111caec72db30c8a9168a53254afd495f8cc6864f6e8d2bedbf5c7ad32a785b93 (by decide +kernel))
 (s 137 (k1 6 9 16 0x14dc6e37f59b2a49b34cb395eaedf6cbe7e572f59b25b300d3231bd9a65ba5fe56fb349a4936bb7c78166f97acecba62480086146549f24f3d4c8695349a55ecb3cbf38ee43519f28dff9759f8f474cfeb49aec89aec066c9c3dbe47b15781d564e36c1166e1f5bf8d9355c9378b07eae2b5cbe7462364fc59cd463b3a6604cc69579a650297f1e94aa60b35ce681381e2e2d8f0b51acd29b8cce68511ef57cf3205edcf9f73b2a16dc3db94ee3dffaf2c0f71de54f247ff2cc83b4c763b44f07ef19dbec7bae34a98514d31fb8d0bc79e5e1ef1b8e44f0ed31dacd06e3b609dbee5737fe5a6db00b4c6cdbec899938e637b71ae36e7705692a6bb75708c95401a0d91a3dce6956f479341b813818edea06ee348fbefd304b4e63db3c99c32a7e5721b958cd30dfa876de7dc939913b26c3fc95076f96437c70b54bc905013fce2f1008fdcc854f2c92498f31cc9359fe2619026e5c56d9fab3d38e4e4fcc5e1481b66a9e128d26911aa7375ebc8a335dbdca578c873aca9655bb48504acbe06a02703acff373e7991899afe48b52473aa759ebdfb8e7463b5ab0785b0c598ed23cab93ce5421be76ef00a94cfeb4490d951ed93321bf58edecb938ad7357c1fc6530265b576f8f96a9d5a6daef81207cb7976654d463b5d262075dd338ed31dba5735db83e0feb6cd50ce430ac65b53bb704face1fd5964a9913619b3 (by decide +kernel))
 (k1 6 9 14 0x4db7b5abf940efbcab17951e643699f8f76b97e480d668b759b6ce99f9c19ca40e1de968f296c73be74b41c2b666cf1913e4855d2e6c1fcfc03cd88a95dbe7e0818b3c531fcae0cd9fd7b91612e123e4944fd4df337f574274dcf6d37eaea32660af35d9be60759ad6d5395acd5451c52cd22fb5f8e125500dd66913abed99a8b321aa716426cc86a9eef64bb0da9b6a86b4cf81ed624d66edee9ea3f14709b3f19934aedfb645163a112689d6f4dd96f8c3c4a6d767cba781a8eab158ee47a869962ac9158e62b8cf0f637b4da61b8bb546497639009d378ad67e321aa2c73670f126398e0ac72f9b6749c4e4d6f9424eabdca9e0ad9b1b93902a2b6372f85f8ed9a6d918bf8ef578e6eb59e677248e5cafaaef932c40fc66ced30fd7aadcb9254fb5ebc7ad36cede15be6b20cd06a57b1fd30dcbe1779dca53f276fca55b16ab27009a9663528f6a721b80d06e9352980c2b7270316654e96e8602a94eabe241b9ad8e1b0cc1e6c5f61b99659333515adde6965bb331ba52f6055c5bbb77262b6df297cbf97af3cb0e52944494db267aa60cf558e1401aa5cb6f90979d8694ec62b6952919b64f6b0d4b15ad5d28172983315b194a1d38c8f74a467636cc6d8acf6b0c4b267eb0b15b66cecbf5b0ec3bf7b1dd3b5be7ef63bb774ed789b1572ecbf7b1d29d76cab6736af0134cf6fe41925d67ef92bacf6eb18b937adb6352604c59c0dcb (by decide +kernel))))
 (s 108 (k1 6 9 15 0x534a807965d98d110f72634ef1b42f7165bd74b5cf76167cee4cb497b8ccc9d67cc68731ad0b31aedf69c6d24066305c8154eea2cc69eb54988af0c01a3e2dd76babbce9e7324ddbde50f718565b4b6d974970ea74033182a2880cc992dde22cb7ae86966d38034929d78306cb1c9ded5c97ab3268590ea99ab8104b7454c32a72af193aecf31f2dd157474e143ac070b6048a681305c5766a38c94d0262358b85516bb789462cf268ed5a7f9539931afb202328a57561910470a1935ab2ceb7ae938dc294b42f9481c298331daa70bc6f226678b800da43d1993b2e1b48f4b9555e9f3205dc053f532e37d4d6a19791ba45395316615e0d93c439aae2eae9395c369932186d24a1771d24ab716832c29d9685e17834b6f37b7fba7980cd0bd38ad12e842b4cff5f2c9576c191902e02c6e5ba7a6ea832cf9115f5a367c82db94e280996d25e6eec31a8deb15ba015d995306d267b0ca3b4c57085e147660d8dcb2670b6720cee9a739b57bb3658cc9f74e3549b13350af16ab61efb7b90bf0f8a6b75a9189d66ca6a24a89564a35bbb13aad92833aae17420db238d62e5b4189cc7365b419a392cb696d5260992c2980dcb16659eaf6b6478cd4c98249919fa2df937eb817219937ad954bee72b73749cce6b176e725d6d93c1549eac95d255b365ea75580d5216d92c874b7f512fd64fbac4689f2f47c654bee68f92ec9eaa3793d466b7580dcba9a4701099eab52e6a5b74f05c2897e512e39b2dba3019675bf974aaae4b05841204fcbd560b830b0aca98d703 (by decide +kernel))
 (s 126 (s 112 (k1 6 9 14 0xec92a1e6cd16a1e21869401aa3587593ae4b85ef85cb2ce02cc33eb4205e597ef25acd422533ae72cba10f366a95ae2029da47b9377a3be4b85c8369d694fc795c24dee6937caec37bcb30dc2f5ce5e94f3253fbaf04b4a1392ceb8628b346b2bb0defb2da3794a6936d284ebbb2deeb677d2d7ae4bf1c1655ddcc9e898ac09a2546234172b93316157e5ba247bd50e6a73ce6a186c9f39b742c551204f17722ceb364a1b584549694dcb45b6437b1fc846a56237d5cbb1dfaacd1efb0da9ce672942cc1418e5a8eab81ae5961b85f04d29d25db3b9132fd0d95a64ab41dded76945b04d2bc22d254a62df6be5eca5259f2e738cad702e2bc583d49cb058565a3e54a675fd6e9b25aa50eb025ae04e9680d2af8b2598124d3ad26cb702b9a2cc6877795cc698db6dd24c69de44cc6e73fa762b36598eeb6d882f0de920c1a30c441cd8d39e0d871903d976916a73622974ace69451953 (by decide +kernel))
 (k1 6 9 17 0x216b65890716fe311a6c71a2c36017735b22cd94d9fdf036180d0536efcfa6b8d6c906c89d474d33faed6d729dabf3b5ea604ed5d26df4253a9a8c99e4d8ad10d9e94c5965dfa5155795acd9f8d9478ca9ddaf6c896dcee6c77b9a53639f9705b2d33c0f56bbb55033672b14d9b0df9e2cd86f58ae2b0b2c36b1d6988d1ad0b6ce538ef567c214e90628d626b9b2d862b1494e06d9c50bdcd5e234abe044a7031668350ba80bee6c217d9694c6b72c57ceb79005054e605929e429bb98f156b05a4311a2af588d1ad29d96e9e5ab5f19a8d13fc55fa33db61bbb0f1c68be0ed6cb0ad0b3acf6c1f952993d6854c0fac9577ae1acc9168259cd86153a4c179485ce64bca648a4c5529b2c9739bf7d92536592f994a744eb6b649989f2372e0614c935b719e8601b4c9299ded96cd97c0c32a62ad96e1299f21b9ab48a0b12ceb6ca9d80d364eb2a663b3c469b702428ed5a6a3153ae53667991b73b3820b6513cebef51958ab285654d39a2db511ad92a794c09a4d4a73951463b74e2356b152d299d7591e41f5924ad782654d8765bd66a14c32b8ed0bc4689fd5ca8c3a663b6afd385566cb957618b311a6ce96bbe44ec98d36590edca6a59cc863b49255fc576d66a97a3bdb838968abb0ceb42f0b (by decide +kernel)))
 (k1 6 9 14 0x3b7283224def1da347b4e84605da95266d563788055bca86ce06198ce5e75c2a7a31ef3db19caceb02e10cb5f95c0bee73bb0ed546f5c0dc9a0dc6f071bdf24dc0bf4d5194debe030deb0c917cdc4a0c0cfa8f384cb1ac8864c96668f71ac1227e342f33592278a05d419745be395e5bd5b0deb05a2d94a8f920de54ec63b4cf6a211994d638963943cd98af55ad575f08edd26c31ac72c70193329a192db80a9b2896c3c49b864899b37af1a2d2e197ac13a5de80799ce4d76489c8a1a4bf5d7778fa4e8b42c8675cab8d33e10b18fd441eb15a2c63b8d010c21a16b943cc02a7836dd8e6371558164aa70275726e4aa744099937532f83c65b6c84f7581b0def3664b1dc94ce05e2598ce634869f061953c869cc897a909ad342f9267d391e0356b82d0ccb71af464399a446baaf78f3d1e176582e9c171364a7b5861544b4b1ca6e8fc70590d31a3443e1b8019d754eeb (by decide +kernel))))))
 (s 120 (s 147 (s 106 (k1 6 9 16 0x126a5f936f9c1f862dc24e6a83b60715ae7076263bdc81e012be19b3a4a163892a70e13aa63b6fb901e40c131fa50f721c3318ed703b42b1dae153adfcbb502baad9b3269905ee0769b3d9a638ac3254aa6a91057a8d23ccb01aa7b578aeb96afe4936cbfe4f7315957695491fcbb793be0f30af86d5ea463fb9be5f59b9ca9c0d96816cd0228d96e0efcbc8d45a04d48c77c3b2cd6e528900808de67b369207f198f46b5776e0cc36a7066c1dc250cd2a6e9a265360ee02fe52a714c95ce84be7cb646a57c31e6334a885a242b8edce351d9a8d06e1b62bb51d00b7181352d96f9731fb27cbb5319a95e1391c8dacd93d503e06ad6dcdcf0348fa381a47dae24ca6c0deae06f0e16073906e25e33d515b24c49ab39c2fcb1425e8eb2c315a6c1265db44c0dcae880a6b84f87cb6dc8f14dbddce4198978ceb378a2d8278a2b65ca9a770da6c60159cf572b19a1633494d9ce6c9863cd4bd5e17942eb289ea6535b9a2dcac7980f11db1414a78ad12d668edacde13b5d8adc618d53f086ced9a2d81849ce378a81b67800ac4b066c92a2140c5b27aa540bdc597dcc09993 (by decide +kernel))
 (k1 6 9 16 0xd9da6cf8c553f860352854dd9ce4abe9e18435ce9f2f5c90e19170a2dd3e770251e5d912fbab9a4a4582c3311b66192708130ae07593259f6bd72b71b14c5c443e7a0db2695b281288afeb2ddb9c205fc615c0c17860341a43fb5fc0d23c06b772af65d53ec4e703aac06d9783837a53664b07860f7206311c8d86e035b9d876cbfd6634ef5055a53654a51e2b7c8c90415b6dfaad4590f6b36d1283180cc698d30d98d83a167331a5780d42c018d06ddd6c97e8c69560a85803c82a1602eb63db31aecdb305c76e1d0b0171d6a02f2b52dc689dbe438de1f28831b272dac4dc655c29901b7194f0adc68598d9398d53f86edd76c3721d264f8bc371d968340ba9c66d97854b0af732c5125de64847034ca2c4e2f3263c3d506e593ad2b01cd3959bcc6d66ce70c1eca69e8d83e03648a2e55d8749798d11e8cb6ad70a9e9c2da559adacc6b54bb2cb699e3b54f0ad0b9529fa560a57a8d8188e49ca99dd2846357375b31b84c09ae6c36b98aed5dcca9dad93da8121bd96758ed5495793f9731da2d29a15a9ea9aaf0674dc7ca6356078c385e74ca6fa98ceb01853 (by decide +kernel)))
 (s 155 (s 142 (k1 6 8 14 0x12ad983d53dcd67d0552bb7b360faa14e1b0fb9ca954e09aa6548776555c872a542efd52660ee00685c225895da25a8d66998ee8e73c3dcd364bcd0a42ba8e7cb25c66a0c67ca47f12176fab9595badd939d3a041a4b9c754d4bc5b3eaba534c909a4295e89626f352b23dc289301a673bb5751b194aedf6eb75de6f1ef3429a57acc14bdab119335cfed16e4cf252827936ab90c4689f122721d82178ed4aecbaae23713c3860683aed8edbae0c42cd994d0019be70b0b632ade681d0ba16ea9df7ba0bbdc02e24886e94c9514b42d12a79a624d328b77b84c8feebb6403265d0b32fb6cad4509dd77f72e713e69a5623b663b538f373959fc76828a5a16d94bc2a4052cbf55c8532ad6689389a00ceb (by decide +kernel))
 (k1 6 9 15 0x59b67752666c85112b6c6b3646f099baacd4bc877cb659b3026eb209bcd36c8514fcabd7cfba6a349359aa974d2b3af7294b5cbcd9acda4a5f65b13d419e294e326cc0704d469de2c95b67a21de2cb49900f76fb04982c6ad95323b4499a99664ed9ba8962e1f78ca47f1da24d39acd8a5c747b63b78bb2d4b79b27b4ef72ac2807e3dca8dc015cd9c133c82479a68b4a814d16f976a0ed36e64d0749ca3ced0968432ac9b732e54f79d66d0b0c824870d1289e0434a1535c81e06fb74e52e8c86b971d5389ba169d5c7aa75ce80614e94af6250d2bc6f6596238d4af59e3276ae12e312042a6242ce94a9bddc695e54d6f659d6c99ca9e24c36a9ee7aeeb9d4f2cdc8f1327a6447bcc7699743dc08b2d3264b3528466a24d89db335c4a772ef915939d4b3668302e06e514fbca3d66a2a97c312210a7214e7283a2c0b468fe025a28c9395a54f358980dc252c6d9f3c06ef74a197690aba7888065a64739de6942ae12d4caea36c66bdb409cd3cb6264cdd7c98be2ddecb79a8b5583385acc89ba026b358b80cc9ba81eef02e9903a17bcf16aba531673943a9f04e5ad433f86c94383735a8752cf3232064db36336703 (by decide +kernel)))
 (s 139 (k1 6 8 14 0x75402489de7eb55eeb9d6eaea2483d5e9b7595fbcc09a0d12b134cd711cd80d32e7483759a6a8b73620c0704cc69ad2fd69e1823de619c54b71b0dc4683450bd2a977ba0a5866235ca071d96b3566df33bcb68964bd4d56e6409bf0e937ba8f50e3e58ef209227b6e97b139a60331eab770571e26c29b8d9002a6276ccc9de4a6f974a02ea7b8e47aac931937e1a2df3997e1bcc172bab802a0dbad94a5b8ea9816f37a98e8b4ab0cb2b8e19a65b54f2da4db90830aef239a4b924d9a353cb2146c02665a165b4b6b13b5b7442ec3858ea78174b34b5a65d0625b652fa2ed99114d73090ad528453d2bbe78b2b509a9f8a84a2ee9966eb9d28f26e9926619897c3266994ac5d2f8b0cd32c4ee9a6666a1e85d8664c59c6d2db1b4c904ea996d53cc6dd78268336703 (by decide +kernel))
 (k1 6 9 14 0x9562e3b7cbcad83d5fe5cabce42bd5e64ed9893c51196d43d7265cb6ef32da14c0be1a2df86ba4c9db381997cacb65f4079ed81864cbc7781a65fc9a1654e5656ebfdb0701e4b638d66f93142b6665cabb5b55ed865dd4080bacd5da23b827e4d2b126934afbfc237942b95615caacd0a5fee542b6ae4982180581a5774c466ae7c4298ed32e4a3b547898efcb9902bc1342c93e5c9314f7287b6e64c0b1da537a9c553e231c0d2af8b6385b05cc7e5ee6a0abe29ae4eb85206ce6db83341993819966cd12e07ba50ed73a5596cbcb2c11d7cdd2d9b2e52038e7b9fac0bc49b480a227477b70fa4cc699774e0d09a540e1576f912b36fcb270a0ed050e29b1da4381a55dc5d2501302c7691d1334cc76cc49b64d88256c11d2436ccadb0d89157646325dca1eb378dcd6abd543ef009a500b8513fe8d9067b5f7355f2ef396d9acd059083f264cd66acdc2e83c3c8b85d48196ccd9c0ccb65a57e5e26ecb4eac9b2d31a55a6779850d9aa773bcf2f4adf04964ee69d7ab0764850c7c34ce0555db3053a064e8324897c480c299b34ac47c3 (by decide +kernel)))))
 (s 114 (s 122 (k1 6 9 15 0xa964df0c80cf46ba4c9d8d1225dd6cbba896658b364e242ba1142564cf552bc951ecb8cda6d60df572b9ad44a5019a225d164cf87390c82406fd725fe54ba9e727444953a2c29893f529bf495c2964e41ad4aff5c19b7ee68b12ccb74f08cc0d02f251b47bfdec902614c99f29ed4a16d0a655d5745a670fe95d06d57b588d59baaedcbd068ed61d8fe9b672fb0258aa0d323da84e4b7cfde3de954bc90f7426bb47bbdec3a5621540daad479962b7dca9098134a64cfcb19bc71395eb34cb39a8caef810e6a5586ed36fb51da4abb0cd9a2c792a2f0a2a1411c93a1a7b7f9890c90927b93f52a1380df2e5df323acfd10083219116fbba553527b9338b723f88d5bade4683374a33ebacda67c5d37cd67e880c12d299edf2c4993247b64ddb28c54873fc99609b7f953facf6ff70c8934215032378cb06725e24c883f8905af2acc859b271389aedeb3f5aa7d76189a936c9b3cf67126ad57d5bfd77912f79faccb19a59fef7db6cc901b916db324b195623dcdd604fb686d166ac127906deabac327b42b956233dbeb55b1b8333da84f7254e4b9a7791ec67b272ffad19b7ac957ddb67426c30da01494a6585342e2b (by decide +kernel))
 (k1 6 9 15 0x4c995113334f85245854c76c5e2b459ab2b36d9bec49f108a6ce969559577d12262b68bd8fab4cab713e9c563b9ed26fa722f626039a7898bc569d62cb4951b32a66344570bf9665e9385f86f37ef127672f3242c4427aa6895828454e2b02c76e2669d12a6957a9b34fcb16feb35eb335c93639f3cca1449f56acdebf5a592fd55b853365291c286cbbdfaf06cb671b957967ea33b4dbb7f8d59ce48995978ef406cccb45e381e2379a8575f687695210ed7268cc555841144f9a1337adb38c45924a133e1f96b912acf1e59c4d0efc711e80d4e0f6f1334c4b2675344f1668b68b8338e8b66f2a674b3487b920c26998de6b70e6d76ff205c19eb7ec9570e4d0148028733763b66959b28dbcde1e5a29cfeb3cda436a0126a4d2995bed6cc533a06d6e7c7152a61c226058a89f7b459ab1b3b5ecdf02a2dcd854d19b938add98ed024d24f3daadc29d29b31556e8a44fa3662324b01db25f967b56b9b73a8ad92f36df764b65a41969fad9244ceb45a2b4aa699ed2a759b8c95f692a71932fc685bcdf3e1410e6f344f766c906715b25e6a5194560edec259d64d5059649b64f8d59bd7392a228524b8f34aec892a033d668b51694ff88145ccc53be226d83a76e7c304a9cd3eb1525a3f86542260912ecb5bbd24e988c1e21cdaade70f6d288c1245a2812bd19b3440e14f2b02cf6f2ff3f202324f315a2d12fcb6bb1b8122b6e6258ab240689f15c961cd16b244f2191656394a1ce9d88c16995372723 (by decide +kernel)))
 (s 116 (k1 6 9 14 0x4ac32bf662b655a1d799ccad3306cd11ee5180fd3f5749b04a643660745b0cca98ad053ac12379b3718edc51bceb362d619c4876b63c5e2e0753da47807f3b0e121eb8c099b381d2d25b216566eb35df8bccb8b77ac56b2b122f52f4e5b5c60594d15b8e77fe6c4c192be5c7b464c6b85a4c5e3555e2f17be0d0108c122771a8d10f91bceb19d66ce3517b13458603319298dacc56c02ac7ea47f3c154b8375854562cd101a9dc4ea44aabfab25054e77495591190c66a77510e8c2b1ae0734d1455bf0fb365d802ccea2bb9b8ff05b34e92a7c772a68a720635d2cabdfe588d7da673c88066f5c56c34cb9114db55dab921d1d56ecbc50f53e2b1abe171426a58d783b57242e3066e36cf15b8f133adf2f9f2f3315a13474e44c39592637ccd56a331856ca8dc6f5cf1c6fb4ae78e35d86d09ae41519aa56b9832e946b3ae97cf61e23b40f72556f33342a18dbede37aac446638ac867354e143b788747360fc1472b65fbbd2854a9d66c569546735c9e7124577dbc6799aaf162f2bc4d808f269ad9637e205b90e6e248738e0604cd9c28b7cf5398c76957d1be9d68e315bb9df95e3e7d0d0ad46359e5471ca94b1443cf7ae10bf8e541aecb15be16be5f0953727b91e2204c06b8e36d77e2f22c368545f95c0d29bb3 (by decide +kernel))
 (s 112 (k1 6 9 17 0xa96d06f15b64b20ce2f32f3227c5e15ca837412b2dd46e483e6412e2b35b2a0ce3397a0ccb0cb700b857793a6cd13c19997dcbd7491bd06e5fd9eae2b46605ad68b447e5485a87ec8575666cbbdba526a1e94a356e0bf9abe46adc738b03906cd06d956fb5996894a41db36461f94186dfca0c7f615a2dc52c9959176eb36634cac07349bd9daeab45a67966cb0262a8ddd76b4a654ce6c295856b7c54ab2db3b799714fd54699f230ee8a4df6c88ed2f6ca00ae078b074591f9701a8cca9df3b9a55d8f250b0b2fa53155ae8b2315067ea94e398aed2335a7ac6b448542fce488944e8d4887508364f0da15c26ceb365dbccfa89687508b641dfb559ba4c9e593bc2bd3df6f1982dcbe049e04c16de7c7ca63ff26d7abd625e2de569953f50aca9281a53f2cc6d4dc22336490ef2a105e6fb78def359b13f66a2dc66f9c9b81baaca9ea9b7acfc0d49c64aba5779aa0e7f70db97913aca1f3284e198565954d67c08dcf18e4a7f05d06f66419795a0d46edcc4b45b22d3324db8330da0dcb37ab45db9c0d5244a4d17f1a4d33cd987392d1289f18729214b446e54c9436c9703cca37fa42f27ad32b4a715bb3 (by decide +kernel))
 (s 122 (k1 6 9 16 0x314ef943465c1315993a6eb6dc680b83a4d19e0c1275e47aa8cb5ca28cb3f414fb7ef2a7159b32cc5f0c50a405ed6a9f0cd1f29b78620d92c4acc8b644d6a4f15286f6073448232994d82f2370bc8d0708849a15c5724d52979509d08c216a9510ab5e6bb673409c5694dd9ce4e9c1d36ddd24c4483302b6fc344a128813acf29d3875da6391e4c1325740cc6fb9b0c4fd4abfaa5755db356624e168171edbee416c8eaf2db67065160aeac4f6b5662304cf6741a837abfa2db6312ef22dc861b55b85ef9faf8b65b12fbec705b94e88c6a991933f2f141b8cd91ee773637618dd4435ed4f2c4eb3627390552f74cac5e4b127192bc465912e1962e2302c16efba2244b448932dac5c4763b6649d2af897a2db77986ebb64c44e5e55c0b01ac5fbb82dd789e2e0a132a76384ce17bb344817440356890cd9e202bc67a4066acca6e0763e4c9e2fd77cc1701a8d62f19c1d66cc7f34492786dd2e1583316715dcd46e65c56b3c2b241d9593a755b32053c1aed4618c123965086b4c8a3a20a695a0d01d54a2781741a27980190eeb41bd7d67afcac06e45639bde592ac1699189e8cb22a64c2988cb240d6b20731dd60be5cb6dd683447dcce8082a8cd7e80732f20c6532cc568cef2c5c59f5def06725c3a7c612d9e04ecbc8dd3b1d964bc6746a32a2563c674ea3dce371e0dff738dc7847b255164c09d96a59ad7603196c3a702593f2e54eab04f17256196506d92e8198131185635cd3 (by decide +kernel))
 (k1 6 7 13 0xccfe7b88c1bf28498256b80d46f8349a2b44b367f581f2993d388a55a17a8ded91bd16c178a615f64af8ad1267ed4577a8a0e67b40feca162a3785ec942ecbe1f534494d123662bb7c61b45a67a2d8afeb2a653569248b52f1afb224f9508cb6c88f2b7660b40f56e25d52233da278b10f7ae5cbfeb0eb402e2bc4d93decbc3d5f53a7aa75c8d321dca6a3332635cd3 (by decide +kernel))))))))))
 (s 109 (s 135 (s 91 (k1 6 9 15 0x114fbb4d5bda681ea9d8e406487af40e7195e7549ac54826648001bed7037680fa5ea31ad60f128f69a0761d5322d32f425bfdd89b4dd2fea64d2626836958ec47a603d1a7df86d15635ea4f3ea47e93f4891f7d262765b4dd5d2f800c1da2acc7cb66f23c7dca90b453ef7df4a129df4f7a7e7e530ff2e8d3e6dcf95e9897590e7194bca933b47552e66957eb8406b7a7c3a1e16798a7a151cd03b934b4da9b68bd3c8bd456ba7ebda22e3337fd52ed6a4cab5e78939ba5bd74da0973c0f84b93327ab47e96c4e9456a9ff5d2ed655ad6eb995bccf8943b960d8e6b4554b4df1acd7ae3580c1726ea148cc67f9ed655a934cfa817ab6ac3726459f392cd269aa607fae5ea5ffb8bf6f8d5b9329a672c867fbc929372715b173ca6d63e177970e5ecf2055cbe16c4c86d9f3b40b2cd270b726f4f4b45b1ff9d146b21a6721a05e321a35d96435c9a2b522817a4c645aa696d11e990dead521ce6b126434a7e859f321a447933d96592c8b34572c0b4ac32dc24a93b522ce68648b251fd7dcf2eaa4e2b0dd8b7d1a458f315ff3a664b61b877ea5201311b27a97b522f6b2add9e640e7b686835e87ccf681f4318cf0c46c8ec00d2bbcf2f9debfae5715a2ff08f02f4f28f9de63280fbf56e5aede54182f4d5395c8fd5122b69b94dbcda0cc6aa23dc0fdb77e00c298281f6541140f1267cc105069598d010b6ffb249655f0e6bf5059a7cf5e67c6877cd2b4cdd4a6f95dc68550b5ddeb80c6b9da496e699eacc74032859f307134723d94d11ad5ceb137580cc68375bc481eeb3aa1bd3553bee92b31b37e77baf8247bacabe1e16f1b (by decide +kernel))
 (s 75 (k1 6 9 14 0x5665badf349b5329b68f62fa5af34da9b68bd3ff257c56b58258baa54b89eb80e12056baa14ff9d1eeb76b2ae3347b933e6a4f13f4c096b973502ea9d65ebaa72b05ec893ead6b22c1aae4b5bbbd0a89dd6b9ab591828a7df480fe34c8730512fd5ade458e7e69576df3eeeb74bf9ba7ca488f9e3835e99f701e27dffbedeb34c93340e7cc09956359e6cf0da397a0d78c48067dc95bbf56248fb2e16af007a598f142f27849932bfe6a134bc40582222cb31a3e685e1775da95e8589577260ae49adb22473cd397918675267bae93a7ae587f73e6e5dc7a9453e685e178a025b2586d5ae94927cc501771956836f3117f4f3e2cd41bd42fabb8b339c562b25b93f52bef284d0b5260b946a604bc49538e9245d0f8543b03ee19d2cc785a0d42bc95665f4a296b22dd9823b5c60c9739caf131ae259e7399a7dde9894a71952eb9cd92739cc76dd735c292d71895342c76a1d72e302d140f9ae464a5792d7a79c0777924b6de45857ff73e635b8f185066bf988b36a32655c8dc6eb3e685e16f1b (by decide +kernel))
 (k1 6 9 15 0xdc897338111eb7c2eaddc8baa608648b8e6db6e54bf1893338e6868585da91e79c2c86ff7b2cf3200b21ae31539106ef72e7cefd58f55bef0ffe6858652979dce16d9feed597c8e1cee0dd296371b93767f9a3ccdb9b35b521719a3e2469466a046b65a0d01916bcd14bbfa01d3b975725a37bd35192815280c8b5ae1022523ecba523c954603aa74ad4a7b9528972277de10069e3d97235cf7a12a564addde9a5893318e74f3e216eb4fb837b686aadccfbf0d0687301a3bf5a048608afd7267c73cc53d2c13e6f4c6bc2e136703b4d53b93d48111e43bcff7e0a462252f3852f41b0c54a7323db9a6d62ea5c8b2b3cc268f5391257094db99a2d4998d22f4bada37957d490d1c0bef868e35b5645c37a6b5acd1bff34355b1aa5368735480d16d4789006b35c9bd351fac57d3d3b91f7e6f9f2f62719a3d66f8de980da689ee4d49d66a95dc0fb5726459f392e13cdd73b5cac8c66a97816e4354bc0f722165679527f73ee5939b5cdab4b15bfdf9449964e681ee4ae6d5a5e570d92cd3ee59aefa5816eb27b937a7e32cdbefee2c15ae5c29f79ce1fa5b7339b894ac0f428cb93cae13cdd5966745521f711b5df4b02dc8f4c4b4da7dd36a17a5a7cd2bc98971a8a0e739ecdaedf3b509e5eeaa3526e4ca9bb354e5e89a0f4e32879538ca15069a0391de4a90b4a37f8a1bd3b1aae77ba5db44debe54e4a9ce57205c8e3255dcbc481d2f25bafd40e14a1f0e6bbc8377e64c6b733499f16c6739dd0d6f4e87c3c2d550ba572e9c59acd038dec0484b539e3556bdcb86f4f950b2b99b77a1f40a9a8de3783 (by decide +kernel))))
 (s 131 (s 108 (s 122 (k1 6 9 14 0x2d71bd263991e67a0ddbd53e06ba1b80eb11b2b2ab343eb22304c970da0322d951c6e05cf267ed64cd18affc3c99635d5634cf2034cf41a9cc88460a479e469aa506c771ace84755bad33c8f648d0a68a66210ef1bfae5efb5cf4e67b7471cc4715f57ca05f06e5e0c51834334b174bc1a18d6794bd4834df69a58ba56089f8cce50d099f30db64c0ca4411a65917403699e0a174acc6d0fd613b4c16f9f011933ac86d22d950b04a574159aa9648bf5b8dfd5abe023ac917d087b248bb6759228ee79c66270513ff28b8491e84c1a1ab3e664a45c724583474a2522d0992917c1b282d5faa731990d224e756fb63b96d323dad7b1326713489e8c467592ff775b25f8999f0932070695d2d10032a1fac527701eba3ada0f17a2e82b3f5f522f28876837af0c9164372bf515a9cf4655b84f77a63298967447588c6b21e244f1bf3247066648e63b264a45f1bb531301b429449c3cde112c9980da1ab3424e3835af3252cf8b7df690ccb8203539e85e66b4d55b8f7e66a73a2f68c634e532921c77f53a8ef335e84b4a2db8e659b31fadd5a045678dfd4f699323b56c4f57ea2fa28eebcc46eb4722df5e0e5f3ccc87f59ab5fe334bd006a73d209331a279847cf5912604d41a489435666360b85a98127aad5050982b2d92de1af3acfdea14bd65400e12f5d888352be5ea70d3302745d6dfbe872813b2ef92adfaadff4ce6431ae9556182dfe573eaba2ed4c9ab54c953844c8675e0e4b (by decide +kernel))
 (k1 6 9 13 0x96ef104725c4b32173274350847b2cf263436e8c878342d76f9380e016cb47c9e093eeb4e928344f49e2a4a73c18d64301b2820e8f8bc699608800d3eaf513d278be975d274e4586d446f0dba3126e385138de74032198c36dbfe133c8fb661b62b9adb6d599e7121d97e933d4d3390c07891e8e8912e45c418f99a234a6e7b69b93792f1a6e4dc8bfcc9e89a0e3562335526e6302d528c3cb26df7092e80240b3ca0de3c0754cc75902f27b271b9ed8e77b60b860ecb11b47c1700182f1f0f43218d6bcc06ab713c9e6aaddd9ead2165a0dbaed788338291e48eb01a253509f5e77a168e9c6808d712cf9ea221389e1937c3fd6f9c3edf95fad966de4dc12acc69c960594f6efbc916de7cc15db0ceef052b21d282506ed605ea91ef6b10c7aa97a3301c976fdf5bbe4a3bc17aa079a99c06d58d33c8d3a906d9fa7d5a8445a0d0190e94ce8344b03c962344987f3ba802b235c6e8599635ad6099e86a12cf0491f0685d00543291e864cc93e7300734d31446de2a2d0b31a5b71bc6d6264341a6923e0cf9d0d5982a1eecc1496d0ca6a173ee42d9fa5558bf8f8f218942fe10a81f35676305d609b27c747d1c7f51ede265c66caca43b31b8cd89d1c36d9e63739a3068590ceb74e9f5beadebc859f8cd0fa10925aacc635013a6f8d0d42e8b857167a16d634c33e9b3f16ab1ab18c4f8bbcab78efc3d5c272abf8cecf04d05e64311ce74f57aa8975e717399cd17b54368fa19f3acd9e090189d14719b11f30cc050c87831af0b (by decide +kernel)))
 (s 126 (s 147 (k1 6 8 13 0x2c1e86bd329a23b5dbe86a8ccbe5a2f073bf469d36b0ce376a518e448e18b98359a22b2c463b76f43f92b7d97cb09df25d177c9537267913a91291224d46c9ee4e078372e54ef61948eeadce8d972ed5acd84b13b21182851290701aa1c99969b72fada6781b5226329cc890772e55a6c9ee4e0bc1d8e86b520d73a9009d37f9bc97a6336a6194d8eed509fe78c3afe6fcdc66d4c711ce54537ece37a1b659d6658a9573aa660f0b (by decide +kernel))
 (k1 6 9 14 0x655a868bb9ed922d69970bb2ed7111ab5917200b39a75c068acb3026add70846ea23746c5f8cda80988d0ce3344b56a332ef30c9f0588dda5772a7832aee542e5b66470a57b1b9d09b9384e7744a9259d4db3ba52b983daf4e299162a75e470915b1422e1205dcb11e2943ae47d0da60136cb66c6e5b5a271ba8ccb6cda5b32ddb31cccf6fb3ccb7a9b64d2b9d3b180d3282c6f9dbe9192d7392d73956f1026e5a1381bae38dc8bf4c1fe16ba1b4cf3e0eba31f0b0ca2c7c2d6acb3cc802cf2f9c2c86d3702679f3d196086ff782c54b8d3ca643566d8e99a1325aa342e17cb0d93cb45dc21372c728dcf82a8dc8785de52ba3791a25b2e3152a6d97ce1e338a84a684f29d6da67e3b1b9305058a76b418678bcf90b973ae14df285e2929d8df205f2ba177cc5695e47aa9b64f82f63b2e837ebe2f31b97035666ae7ad3a5161e1679aef200b349cdf4916eb8dc46a1332ea9a253509f5e894d4278086ca27b81dfb289e64f12a634f0b42e136735c2df2addaa467370886c86ac468990d983febd9e478df2e7d84ae54f06d9f3f2c8a26d9ca21a34ec38d09b93056c94d82f7cd5820a6ca68be264a684f03960a0a0b878ae4b0a08d7067a2e94ec6cac9abc69b2b0c298b776abee35cf38325bcd8c4b134a7465176d09a5391c0ceb (by decide +kernel)))
 (k1 6 9 15 0x2536badcad368d6b5d531060e47345b135e0e46b8f89b198da2d29c0d9247d2ade632cf92d32a3e1307aa58d89fa957eb847d12f311b4d7db1cfefa4b936caf0884b5c9b8d83996d95a5e1f149d16c939ad5ab3d52b9d33e6aab7aa76335a0decb98255a4a6458d3c4d1f07fcd534db00f96731a379f722565c9d1705f25e8d7b9255aa562992d7241635e2419f5cb0c821d2df541af872b6351ca8e60ed514a2d36e5f5cd100e45bc5bb47c237b0e070d537a72b8b68bc5bc31553eabd734e6a4c563bbd22ba30f6b778664a35e0f49aa78b579e9322f0709ece9399b65a323e1c123886427078ae1d47c91afe722cf20b89b03a10d0f24a479a42c124b0790c0783aa659a1b943f93430a6e9200a14f137434f263e4b51370186db3d0b1a7aba344f91b1286f023d962374b0551dba742c8783c2f9205e4947450b9ca77009340eb956e8f0cc6ca35b28deaa01418c4b61b8da3ab33234c40cdc19f3555ae936880643e4f64478da68d74769b871bd0be4a1701b0434422d331853c2d94fbe1fc902edc351266321a85c2613e77a62b25c3acc90d20b01d53b1e670e238f0933871c58c133d806974e6322ea99667692d9114c1916bcd13c9c3a8f818d0c8974678b776f0eab65339f322d6b02eeb (by decide +kernel))))
 (s 91 (s 143 (k1 6 9 14 0x649825b64d14fbe0c14a5ef39b2b24e6d982a4d922ad97c62ced4c18d21b2403a18394d96359f7b1aa92a168a8a85d09aea869453ee45ad605dd6434b303d583e119c8689e47b2f3354449540e2b9c952513159075583d500baadcb4495f403b8ac8ed4ef838a8b731aad2d2bd952b8ad80d6435e734e920a0a440a4d7ab34c6b649813c166f02eabc40fe5c1a4dccc09a66b3590d2080cbb2d15131941dc6d13ca8301458e486f35c663267ea07aa6cb54c52e6cdf75c6d31fc240bb198cd297df286c2c10cf20b37cbd4aac659624c166fc61576ce148ec902cce0a0b7580d02e462cfcb9531831382c62345bc8e574eeb84f12ab839014f1389c9fdce266a91673b55204c6b31cd789c9f8b0d3041a03d00666368e2c91e0ccdd7f33634c3625d97859f321a5791fd71ce72cbaa6f4391b2cc4cdf75831932c23896638503d03255939f3058be166f0523cd3aacf8558b335a39d6abf5d68587499c67d4b5a64d78ad811c6b5e6f1b (by decide +kernel))
 (s 139 (k1 6 8 14 0xd26465e0ebc2da0791ebdc96d9f0bbac86f1740e91bccb25ae5cac5e8b6432d32694acca39ab325bea34428a62c72449968a579f11265eb33a64b536a5679520de7dd36a5714c170f01a808a06e5a260fcb6009a032f19eac1f16937e23ae3702680cb21a4ac5d79d5f126d21a568a8aea3bb60359f36add9acda02363bc0e563bd8ff69aa48fe912e0f7cdaf349a719c56c5e120d5355e3c861669d1a098e43564781a56ab5455c2dd6d5e408a1260d5d6c77aaf89813460b25c0ccb9a78b4987de6b0f9a3cd9a72dd237996937a8e7cd155d68c7c4b2ce738a29a75bafb7b3f699978cc569f09692d72e39cdf3415b148db6329b04f5bc6db3d2609e3332ce9a0d82f39ba7398a6598a6d257d4ef0201b175e5f34ad570fb059bef6cd06c281d8bd8f540f430b1acf9b56f1b (by decide +kernel))
 (k1 6 9 16 0x106fae32cf9ae535d9a0dabfaf920a3b7e59a703a1af35898530be5954bca8b372371965bcd79b8cfd6025ed5b1378ddf379b8dc56bb732d8865f09768ad9a754c32878ca1cab4a15ac4ddbba718642a4a9a703566f1d038cd2135e06f362f2399395ba35767798137cd1e3695e0d923bd8cb531378e9247f757c77859af6fa3265e332ae9307e29ae1c0523cd778c05bc770bbb34aef9e335f95d31cd4b02cd4a2a5672a956fb163a6d71999735c86c9163271be0e3e04d376715b26e80f4c817e522c54ab0b01a65bb355c62b755b7d83fef2ac76ae86957094aed71bb519734cc9af3f562e8b1df69b5e8aa5c8b07eb5ebf511f098ce178127af83b1dd6836dffab03077903b1771be5c17a783b1ca82dbfdab89b07c182c5d17cf0307639af5646ff3da7234ff7c6779be5062ebc6add6df38fb027e0f0b78dca9a50617ea808b522291f857df199a60e837ceeb44dd607b4dd6b12f9b56435c8d205959e7c6737084b01b25dcf81e0dd99f35495f4126c9379b45bcd55926aae3c2c5681112e376f3481aad260725c66c1e8b7067e355fb3f46c50339055bc6c3247adf4b68fc3a97ccb1c8b92f16a1c8f05c2c86b90d7eae5c59bb304830249cac9795a2e6b54e5f378b791e3ccc6ab03399b5aa9861632e3fdecb1af8b3185bc6cf99d3 (by decide +kernel))))
 (s 139 (s 120 (k1 6 8 14 0x674e054b65a0d12f7b6498cd6e0938994dcad452d2c8f47034be1a502d76e84a12fc162b990b69d6043592a578e6d9127036cbd7a2e6b52bc0e16c817c32ae4b91a97c1296c604593be937cb1c4bb2dad78d66a4dc1295c6b8e6d991a047668350624e070e501f7903c93603466d8f82a719b5793a5a1a59d93dab7e70924decd5275c06b5634e59ba648684b65e0e4a05933f51fca9be6641ae39956e321bc95ae94e95f30353c9335ce62546eb043ae7524e13b7c252b4cd565b46fb1e56e3a1ba4b69d78e779a4cb9df9f672b25ca1aface968ad1a1973ae399d3eca8f4bb7d238f76cde59aac69a3426c346739dd5ce59b32e94dae8a1ff95ee737c6df5327632678967c95298d36ad0b (by decide +kernel))
 (k1 6 9 15 0xd69ad32ec4df6957f4ff0e9d0df3d0258e675a538396d748dfeb47e1319e652f6aef9d24e9af3e512f6467d1a4a97d965405dedc659e2b4aa92adc06f1213b2cc67376f02dd2548da75de46ba17dad0baa68b64630b74a50d699390ea89567addd4eb96559e338acc6d918dce7ab95babaa33914cf96c456d9b0fb66999a62faa6f98ad3a5246acd09ba8b06a1327d86c4ab78645754e428df3a36af1a7d4b946584a62ce5b095ea86bdadc99cd4530c97e1319a45d0dc54b9de84d33275677b52fc2f8aa50b42f23d1d56a923cb6b9e9b709a56798ae06d57d5d270bb95f735b15fab5e7454e376a62664cf279acd910c7f99bc0b0b9cd22d79c96ea35f89097571c9013e53afcad5a0f102e858fb754c8d18d3426a91ae822beb3102e85391a684d5235f6f8afe9dbcc9b562ccd21c02dbcf2831aff6f89cb8d22dc5bed0bce718ea65dabda689325925e74e26c0db24aeaaf99d68a743b4ef8e7f9c2fd5badf7e72b91ae4cec4b3cdb85dcafbc575755bd1b14f1ab34a7037667933d9e0a85e26721a240fb244d0d79aae164a479e6734922f4755aed504485d5d24f2633c9df2321e6588bce53bf33b598e4b81cd3 (by decide +kernel)))
 (k1 6 7 17 0x994af076cad6ab64b412f881f57956aa8454a5e0deeba83126ab94abe08559338da95473ad55c2ab664969408f6abd4c9915ece6a0baaad7490a62b55493e0df19a5635bc6ca6e32455a2749c45520736a3590e8699a127e2f1a462b46f33e6649a08f01b25c0f1a190e69af3 (by decide +kernel))))))
 (s 121 (s 95 (s 120 (s 118 (k1 6 9 15 0x1a689e0bd705820339cf33e2c0681d0fa163489eb5c98e467903d3398435555e2cc2a983cbd74cc12bf99ed7ea592acce937697323476a4533a18af2956277af866b44f31b05cab460bee4c60399b4de0f33d0c1a12335b0495b47067b5f9679a3e9b9e60b927c6031cd37a19e757cfc5a17a5ead116d12e498c06b9b6f07b8a1da7d669ebd7734e5e699accb42f133fca8674cd20413df20344f463d6697bd195dd7bf8b82603aeec120f878f71d0f4b267e92ced1518f86c51eb8d10b11bc798a1a2891e0988d91b48f82180c93af46cb2d8ef3b83758d369a23a1f0cb6ed7a95669478fd45598f1dbcc41287e5f6d61ae4691ed98ec46c3013c4c4865b6cd344d1904d1fbf8e8344f04e56f1e8cf1d0cf38b72be3c46a3342f4b167cbd792456b9bd3651a7a46344ec9bc89c77653452b7acabc446e961442c16d64770cd7a7e3854f764df95c66b07a7e9fbdeb07c324c5724e961471d0cd6bde6b5efcac169d77182837e1facb769bcad5f16d36eb51e3019b3 (by decide +kernel))
 (s 106 (k1 6 9 15 0x167122ee6b2d03f1f279cf1e45db37a60b72b993f94923d0f7a7a75cd52e765bc7db354f1eec3ae4e34cf2a902ee72af1f6f491a6690a699729ad0b32e96a9f57c9042bccb0da0a57239c997e3cb6ff732263d779fee5df7e15ed366f2dafcf021600eb22c16f5e653994c174a7ade98284d40916f5e52fdd86ff32bd2b3ac18efaa07c10abd532e858b372e2b05a479e47b82d719f9cb1bdbe7bbad09ee359da81ef903c5707b9ad09ee10b6af954f03d4f97a65a9c7279daf7c101baa5cf4cf103d4b6cc57bef926399f04b22ed9ea81cd2635cb9c0b34c133ad76c889b44beec704b840bc17718162cfcb054832d5e22cf132e72e715be372d72e76cbd61905b04d0b00459b35dacb0de6acb9168b5dbda69304c8b3165865927596406cde036eb16663a9a476c911911c59ca52f8bd7699675c132acd319367e9f1ead9723deb05b53646e378f938b384d998c07c3 (by decide +kernel))
 (k1 6 9 13 0x22d73983561a2dccf224e1e4f26ccab71817a9cbccf34f9622df4b22d0b3583e8f0491c46ed7497af17f9c06bd78bfc94ee331b96235c22d21a308b7cc3e3c5b63f9bee916a8cc7c301a652bea5a6c15b3f0039c8174a196a92481debf8db26583c7f941745c222185eb2bd1a1a5305a6a6c3182ddad73ebc5c1709c0b93a68b4c6a301f0f5307fabf32a7bcd6a56979c0b45b05d0b22f79828b7dbf1dbccf05919d74903cb7762549deb9ca50227b87ac167355f32789562cc46b0d8a3d34a3adcbf533e8a723933cb705f2e23509f160391ce62fc68afb8b311a75b9674e56eede3d47401cbdc126d9a16f5a59a40ea7f38347e56936f287996e33676a779b2d5c0e5c8c76588d53a9e234ef5acd3979938e8669f3a304ed5eb050591e90b311aa7dc7cd23df6a1cdcded3749466cd2698fbc548821ebb6603e1853 (by decide +kernel))))
 (s 114 (s 118 (k1 6 9 13 0x55f49330459bb15487c9eaddaaae5d5b8d332f1ed7c9a38d756ef5ce50e936860a57d1f6b24a1e1cc1b82de6639f51cbd31a0842d101aed114356699f543fcbbd3e4d1c462cf86390efcc5555dac380cc16b1c12fddcbd03e6acd36aaed65b5cb873167e983f92f780c96d1064f804edbaadf6b72649b2fd0c99f970b58e3963ab3dccb041edf0f444c4688db66242ce2c062b6c11a0b5db7cbd3641805fc7a3b5a4dcce5b49b873fad599ed63a0ddac59b934609e05ba2acf8ee924db34db6c567b9f3be78ae3f55f58b382e87a5b4d63f29ed11957aa83748d35ab51c5facb395e9c5f8fd5af96fcaa38b7ac06237fbb7786e446546d360325b641c9f71a62159a1608e412adc935d7fc6dcc10da3961d13f5f1bd33ca3711ba58736ca1368f6b0fab5cf1e05d869f764bd68ca2d93d5a37c7b5e56e4c16ca55ba2adf6f7a7e30576ea43953e8b25aa7fd3d499fc717c3a19b3 (by decide +kernel))
 (s 98 (k1 6 9 13 0x1592614d2265374ffae558663499a9bbfeb11ca82d1c98d3bb0c56e5e2b7490cdfbb4d638ad7e735a17ab53b81f7981de4472ac33db37a16dcc399ed03e05a47875ca8f795f2cf9fa9ed3db77a515663f9b7b7d9f58177b4b3edcdcff3bc83389e6dfae0623fcfe7ef02fb6ba62fd24e033fa81b0e573bfa89d5bd1fece46a9f070e3f39a42f464a24a03b8addaf53f7d272be3ef305e692b4feb498adf9956f592c5129d797de74e94fc2ac94dbfe7d6cb7a5fd605b0d3da84f6f95d5d29edf6fa50592df6f8ccf6ea7e6c57b5bf3b2e931def6c57a4dbeff9a132f91a540cc56e97d7a3818272f03c976bf5f5e19287729bb5c56535ebab37e6d35b85df86fa3f3b4fcca6edfece0995741b8773dbb5cd685a53f536696ab7724d37edf2b0484d84a646e9d9608934d7b58adbbebd696c31ed93331a2a59fce68d8682e9ec32515df560cdf68108deee8cdad92fdc93b358737c93033ec8268d564b359b3f532e493105aa78b4e496e714e37d967e89adafc60b03dc92cd0f32528fcd573ac96daef83462cc39e97f5aa516d70b6bf059873d4a662b426a954ab3362a754d9fd68b509d16c350f0ef17f95a68b89bf42ccd6d5f355ccebe4cdf3b62f49be5992a74bd1ed795b93 (by decide +kernel))
 (k1 6 9 15 0x368e6a6a05caf31ee5ebf50215fb9c0ece868325b5af595ebb5768337ef434a66a6a95e59fa48f4725226a5a168b6df02ddbdaf96fa952f2bfc95e0be5fc2972c0660b62f49ba5f5711af4c384b6aa8a2a3284f53d5de94331aad56d644c060b46bfa5abf4f164b55b9d52d4495c9fb38596e27e27218c99a24b5c9833f2fd3d4d9d3bb2cf7ad76824e84749bcd9694e06b9e24596649bd3a5e301ea7ce8cd48b731de0dd48b33ae2db28c766bb72f4af79bc916febe021ee40bb713bc30c623a1f0e0bb4aa74b05eaef6f57aea53339067fcc17a605e576cc1d3fc6b34c6a54bd3aa54f01c0d26b4dbe75dc54982bc4ec2a06739ca4ca1033fe6f48ae55089ba4d32f398ac19f962378b4b0e7c969be315be503457aea90e4564b63ba334ff9067e5a9779b6fe2726dc39f1745ea5a6b5e6cf522ce5bb654bfce912d366934ebe2d66aaa962b4ebb7d19d2aedfd62340fa7aaff3558480de9e56aa812919fee8592db2e4b78f7a60b4046853d2c060cf86a39ce9e0a7204823263bff572fa7ea60fd039acb70a6dfcbd5cbe972ce7339d1a8c79fe76f3ae5a6cfc8abe4fde1945d1cb39cb922fd20ce54b331bf7aae5765b26daaa1c72a41dd0b1ca2c1656e4e6b7e69b7af7a0c9973aef207997164e78f761d674c068d7164a9d69b52807a676bb67e5b6504aaaa0d0809de42b88cd9e13f5f50e6f4d935967c579dbdc99d349b0703f722c85267b5a257a15b73a49b9ff1661cfcb59a8bd38c81743c46566ce8b59a05f441ef205e87497a860bc02ae1a1a53bc95f7924813a1a0ff3dde6f253bc69fe7f22ce10ee759b209c3cc0ef08f7557e62ccd8aafdceb0a685f0ccb (by decide +kernel))))
 (s 126 (s 118 (k1 6 7 11 0xb1a8096b9385820e7a5c743f4d97e0fb4b8e8e74d5556b992469e257a4dbbf89e858d785a388f86e9e398a3b93cb166197bebb82d1a60b7dbbd04228d343fd28dc16b24311d0f8619aee34a513a32864b50b92da1b93f2d598e69bc2de07c5668792d73871f6c37357ee9ce06873e20556e0cf8743c62ba1715eafd239a6e27ab33e6e4e1ebff95963bf1e9c2b1c4664fb78f471a6f59b3 (by decide +kernel))
 (s 112 (k1 6 8 12 0x23265fd3e5da62ba2df22ad16f93f3fcede15fc8c98b32dbfc457a7ab35d773225bc351bcd75dcc8d9dac14d21794d0e86ca6b9a0fcbe519b97ed684616dd0cd667e6e1065b5fb85736130cbc5ec777db15cc97cdea0b31b6445266446cbe60bcae6b8adcbe1a893be1233b46213c4abe8192ddc66b5795ed78b5e95d25eb86dcbe484b15ad79940fd3e9cbdab85a65b8ce9928dfd152b45d6f55de5b3072ade725b86d7381634d33578b30da1c1a2540dfa55675a2d42c252be6836a083b674ee36acf6c1634d59f9723 (by decide +kernel))
 (k1 6 9 15 0x133415bce5ce61fb26693a263d3aee9969a858d32da2c9cf5e4cccb34c2d9eb4f5f26af95fef57bd116935efdc98dcb567c3746c1dcba9ae7812329b8d9f5dfd66cb0730daa736c4daa7e703cac8b3ae54d36386f76b6cf03f1a1ba6071cfe6ba5c72ba32efcaa532ac59c5619c1b2b2cfa969cb85cf0e5f039caa5c7cb03f4a539ef3030edcb391865380b2dfaacb4222d52d981e5e591bffd2aba43b72dfaaf9a1133c50a4e34ceb0cad2a727f95d67af7bcf80ce565bc8cd36a4ce7339ee69c06645ab3f4c7713fd38fd93d56e303cc2662f85a348a703167e5cada5fbc2d953af09997abb964c1381b973913d26d77aa71b26af19a94e06459b374f9f143464d91d2a33db75b26c893547e36eb0edf93dcc54e4cbca4bbe942accb9c8d39672a85d58ad94997c34cffaedf5ad7749b55f2065a662baedca9516d33d0b1a675ce7fbf927233b49bd582d0ce576fb05b5dda6a65cf65fce2baed82daee0ae94e7e582d84b9453fb95715833059be0869ab35519a0de8f5cd57f9497ae2b1a428b07bc52b8659b3e19a68f7942e8ba2c294d0f12d93038616b9ef5fe540b7fcb97430db27a4a9fcbe8d3beab699826e5c0e2b250eed36721ddd3fdce903f2f84ccbfcc170dad7a578212c9039c0dcb3668b78bbf1f6a2d8ac6965c3b992fb992e834a5968bf5c0e928df344d52983299a29ad13bcc934459fa441d70596d361ed3accbbca5751d0c668b24f634cb8b7e1b634c99d6659ed31de5cc867a8d0be1853 (by decide +kernel))))
 (k1 6 9 15 0xd2e73c88c041e544f2ba4a701b25c614cd207a0834cff22f07cb4446bf32a7259a27d1665caff7abc39a9cbfef11e022dc98285ef204e2f25e96642ee7c479c8f520a85e2b7225a6706e4ca2e0bc7ef0cc560a0b0592f48bb8d027a3a2ccbd5cbc156f25c06cc123dccfa5fd645faf9f2decb2873fa7cfc26679ae1f53f7b9322c732a443925d8debe70b7c717b9754ef2999acf6a8fd7465e67c2d3a41745fa62f01ae3c6a6b5fb5e572305b17f2406b9e0b5983394c5e8b5af9af2ccb2b72d06058ad924c8b3720c95f69019160b786b9e3bdeb582d34d0c87e969b15f9c16fed72e2a1f0e470d2a976916707e490cf2aed2e58cde399ec3498534c9e9accc3457e445c0ed7cf839e60f8315a7983f9603aa6aaf5cd34782cd28781fe540b79591a655894e5c568872c9176f448732143fcc974103e18533c9522ddc090395220283323c06c9dc81c8b64913deb590dcb9e336f6bd70183722e068345471ec8a9150d34cf51c34439d0e068cd418833c66a8e0614da6b1d4f224089564a248bd3c62b45deb0183b992ec33483792e83dca8cd25404e072b2c1ee0722e0a7711d2b96d378e9dd429743c2cd9cab9e7b548845f07e9c7277f9e0b15f4b81a475211a638ac0645fa4f691e0a47d137a62b5cf062f22cf691ef4cf691edcc4b3db6791fb972e0661d248d39da47b903099ade13a0c36491a715c168302eeb (by decide +kernel)))))
 (s 91 (s 135 (s 118 (k1 6 9 15 0x1b9a38f38f4af595fca9559cd619558a1f34cf0c6998778bf1dc51d2b3c92d1bc0e4b50b5c92d1ad9469bd7c4c96e0d8cf1019c1f863347b737a204a7724dd28d3954ee03f844deb3af12f5da681c6f3e79360ecb4c7a582a358982f4deb61caa12cda2d67635ef92fcdc16d53acf9e8b1a739800089e3ab7e903067b5ae6994b35f1719bf9e274deb68f7e3a969cda6a8d620f301d0eeb05f3ede65cbe7dbd197cc8fa35e73758ad0019f304c69978fd34cd0f30ca35e87c385bb4c0ce2376ffcb0dc988da27171e87a5ef305328cfad66c2657f22adf34729bd798d2bbe7f36c8a6f5e6342a1892911abf8c067ce72097ca9619a2635e96f925af5cc86bd4b57cbfaa8bd17836b3f637986089f8deb71b1931c28d1bbbdf0ba7def0c31956d35a9644bdefb2e53c5c2bb8d4c33a1e669bd1e2c8584d6671d978f06aad66c1980f86f1b (by decide +kernel))
 (k1 6 9 16 0xe35efdbe0e007bfa9567b40f17b17b6e8ae139adcba51ee5515aaf7d172bc3d6f1deb1ef4af7957b5a93d4fde1dc0f1581917899afbed65bf1e0fb599699d3cacacd6e5e265c2d0419b1c8bbac1dbe520720e5a2614af719964ae374f84c123b8c8b78db25922cf2f52e0368814969263af57522cc1689e628bfad4982ade0ba591725b9325b0b39cac06c9e036eb818f7e27399278c3dd469f3b660e1778edb39cf131efc769a7cd468de071225663539d51795ecaf4e1a6506e0de87ce6b72d95887c4a95ccfeb3b1bc783a77ea1ee4b589a8db6e55c96a4c738f9ebaac17da4cc57c1a99a68e95fa8372be84ae5742eeb95314b07d5a3dc9e534dad4e4b49ae72bf1a1a13c6ccb0a6082f4e1ce42bb4d019f378ea57390ae2b42bb964b39a043aa70ef215ef35b787b5d2e9de364dfb2dc672fc5a15d552b72c32191cdb648e4dbe1cb369bd524f1d8679584e33a073c3cda9b619bd3f1b470af95d1665ce496cb1c849ce47be99ebfebd49f2bbf2f0c69fb395723172a92d54f6acda66c5dab49eedaa3176e6991af6dea804c07392a59a57fd7a369bcbca23fe1aaed1f3b67eb07d4b93b4edf43fa7cae4854389aaaaa574bb78969665e56a4f56a5e2a1df950bd5809381d6497ee4421ed9337dbedd32959de9340a8f25bedf49c9ed795b4daaa5567edc947be97f5aa7950899a9fcb5dfa2e7294de3645ef3 (by decide +kernel)))
 (s 143 (s 120 (k1 6 9 14 0x6ae1e7def6bd186d370f3eec06b79a37f170afbb52f32d192d3292cc679e571cd77cbd73282e4b73bb534bc2f570f3c9f772d86ac17c3c6bf4c1128d48a699d6f5f2b821b0cf7863b2cf26b34cc6ed06b89f85fa6cffaf6b34ceb35bbf14bd6a698648fbbf0b1af12523e69ef016f94373ef6b7e9a086e585c1321b0dd130ca66890672b64886c331676a3598cab34a9ea35c88797b9f36f176afea47b2f5375b3bb50d305ceb86785f264bdacd7c5ed546c1ee3cac2998dbc9974b61be17bce8659825112c57bade156c014f9a4d49b63bde7332c857c23498fd4c7ab93021dcb3bade033352cb91a6b3640c6792bf694dfd6b951334cd325ae414deb12c96e1e984b74f6521c1365b2f5aa7e3f565b238593d66c8550c62cc8690da26d34668f2473415f7385d93a1b825215d3385d93b1d965c9cf2cc15a6f93a261f759a68b92d5cd1772eb33d053c4af9a6258d6435730c5cf930a6379ad9465c7e3d59af6a14deb8cb073e099d603 (by decide +kernel))
 (s 114 (k1 6 8 14 0x24de50009c2703f5226ca47da1a7eb04d5beb431a7ccc922b68839b91e60eb34c7b58332da35cd2f4de68d729bd4fa6993724ad547b113d72bca1af9c8f78cf501437011e8634d66aa993aac79c8d1ae7b40490d71fdde7d204e84d33da2b76b22cab566d90ee40af4c81368e6d0eab3582e60af8aef384a4a39f31664b50f25b4334c0f934707c64b7f214e0719baff27c987776413cad323bd327da55c57f5f2c1de6e111e866b35d4803227f9fe417c3f96e680d12cab52634ceb (by decide +kernel))
 (k1 6 9 14 0x5a5912c735b43bf3369b4d61f28d3218e4f345d77f98f7ee46f4291d03e6337eb8cdd1d666f7ae6485ead53c669108743fc80d92216e5030a6994c8d721e64f8344225af7c8827a78bb2cb3c437d9fe942f899253234feb3acc6c2ed719bb4c67591a6434a428f1963b8b3b1aa475b8a48d78667ce8789b4c773ef659a82c33714361bed42a07c4a9ccab660f236aef6ab7a3c162b49ccdb2c773e6337ea0ea347f60a18f39af898aab2521df4ea43afd47ba17499bd4894e9f38b0eac68a8d735a9079d0cc99a62f19bf475d276ba17434b68b3bce371ae8665853767e92c8d72da35caffae9982d352af94cef4e5c56a348e3905b5db72e8b05a0dcd207226f5cd4cbf941c79b0cb682d2a8acd6286945c2b5723871c82bd0d547b9a40ef4d87ccf95cf349a789d16994cb9f5db060d00982d61ea60ffca3c5691c2bd0f1a3b0f9982d4eee7a646bd374cc5604d946bd172385286aac3766acd335782642bc69aeddae0b579aed3a6604c0695f15e361d1ee5434cb6fa5d81c1e614e86aaaa3cd862cd547b99154ab44e002f43a988d64f82aa6013a1b4d5794d68e3cfc65932f0a04c16d1740ab1a7c3728596e7291eeb35e2ed770a57f8da6954652b72e2b95a03dcf3249a7a6c31ad55120ccd72b8ee3351383ea719252bcd6cbfe608579278cf96abfdc039cda18570ee0b7899287c039b430a6ecc12db6cdab2846c1edf608512889a6529956a3bb2952578cfa83590f69e648f718b280f19b27464729b97bb7b522e12b7dd40fab7da3795f25e661324facd3f49aff6877066f5d54cb19a070625614e2b2ccdf07a065c7bca40ef4d8675cd3 (by decide +kernel))))
 (s 131 (k1 6 9 13 0x734bbee11b824c679d5fbc8f92ea9fab9fc9d3f9dc6654ff212c8b559cd0166c91ac29be68eca27c2704137ae13ab8d0d0b062cc96b91a5ebb2769e3325b45c0ed592db8fe239bc18d785bc6f93e7bc747bf9facd93879a75bed08bc6759fad6e47e160c96f97d6e9b6df356a91efadd537ddabc18b369a07338ad81cad082cb68f0580a8340bc0cd686e5a93f531b9dc8839acf8966761d660fa1e16698bc56c914d72e0494f6bfcb970261916acf79da555e36b3c5b4dc0b9ad0d55e376fdd502d578deb3be78ccb689e054dfef069b8101305ad5c0ef1b6acd2f1d021e7f7e0d96eb7548f7d6e34c18b334b2db7fb2d32e3243f96e794ace774e7df3c662b405bfccbf2bd2fbb96d5b2d65a2dfc6cb40bd0326abaaf1b92b8fd65e3490e6dcbc18d6a349bf25e908c9c65ebe37ccbd76af1699c29d51cdcb34b7108f3658644fccd57052b2221ded0a7c4e8b65acb7ce691ad0b06cb40ed59aa5f19c5b4cd53458f3c6604fe6b963751ac48e02cadf269cc29d0d59cd3 (by decide +kernel))
 (s 139 (k1 6 9 16 0xbf7b24099a7698553958bdcf22e4b519f01f7c2eeb0c8b32f4c9d496a5f96f98112ace474929a9456ef7b0f13ef43c2dd9aa4c63b5b9ef9c4084b22c16ede6792d0513cfb9500c96dd6aa77a560a524d03d08a75cc40e3cf54ef32d26b971cef99a5efd1a27e51f303b578dc61bc0f4156fba56691e3d783c2de374985b093ac48459a5499a5aafb99378e91f7b5499562b4ef21a77ed38ef2348fe69bef8ce55abbaccbe4b9037c66e4178ddf76ae17198099825b997e8d6af02972249bd789616759f3de6ca778e71bb9e24d26c1cef8491e4cef9ded6bd563be0d5207066b06a9a6f454924dcab0e8473720cf7209378cdbae0e9348806d5df332689b5d39140d66bc748b01b1daf65a07b4e81cf2c5eeb6ac323c72fbcd2f1b34eb7856ade3b6ccd3778d6c38e77ccd2691e6376a44d91a4071cd86acdeb2526f57a24c9a4d23f928f7aaceb8549a3c3bf69e3344c1ccbca9d6d599709bee79b66357955718d301b552b95f56ab84e08812e780de3695cd3 (by decide +kernel))
 (s 108 (k1 6 9 15 0x16d26af2bdebc98abdf790055bd3d5ee01c56eb5dbc7c13fda9c550eee504c57ab0a664d769a688eb8bc2d0ef39cc87d46b7579e2c299a5e3695aa7cbaac7332fab1dc06a5665ff9aaaa8575afe7156fbe555fef1dcc9d733c95e7517da95fca75bd64a77d04a32665d26aff2e57aaff0afaee9932cd40e43429b96f4d9377b2429e4fca6eac17ac9de2414ee88b60d9fa0b371ccc9824b6d96ff243e99871b19badcb4aef9e3315bda0c5749ae695498399664e92c1eb1583c7732058ba54576fbc9a65197ad530a2a7414e07136ab4118f494e6440362e6464d969de0b1723851e339695df36acb36ff1e39426df0a8ab56197a6e59640f5db85e41d61976e77dbecd60e1472cab8aedfac0d6dff4365ac3f98a9ad0dcb55b7fc67f9aa8315b978cc540ed5ded3bff36fbae52680f3722acc9864d307bdb4732709d511f99772e2b219a6ab1bfcd8ee47a67ab64beb196b9633bac16ac29a577b555e82b1ce0b058e2af5f29dedb2fead9655c4c1c62ea5933ca456e5bd6ace920bc68521b9669a632dfe5be3acd3070004f165a474e743326a91ee64a4c9d9699721dbed06bc6550a6e5a5783 (by decide +kernel))
 (k1 6 8 13 0x2b078f0563b9f36552e44c4cc99354f962f73eb37de5559c8f5643248665ff304c77ad963bb2df332790f9e16c973c0805dd6abc79d0b255af55ae7f9166a4c56c1c56a662f9ad48acd93078be54eba17cd5706e59a53b87765aadcab6542cf69d300240e460b7efa0a5f96f919c1f2ab391b936cbdfe97bd26993d53e6c932fe97afeba1a4912fc59fc4ceb7db1dec6ab77acf8c325aca7de0bb8c96a73a1e16ecf54064d53dc6079023e12e7bee0ae306e5867062f403b57cb0473ccb9481f0f230a66941a6ae58ccab3cc67abbef81eb5c9a7c99a5eb92769e3305ab5534d1701e0cf9e16f1b (by decide +kernel)))))))
 (s 131 (k1 6 8 13 0x324f94b638fbe6596e7647f3ee34ccb0b023573ccfb4c7753cd235e1d9237a1322ef2849480918650ba8ef2e799614d938dcb6e0f1c509b1c368d31665b4cfc6e697af63d73c4f703cf062a2a3ccf84b72fa2fc5864cbf846684c6b04dcfcfbf836785bc6e94fbbd725bc7c7355e3b90ad73d521453d05665b4682ce39e2db573c6f3e6f4e1204b478246b3e67b418091cf8d614c86b8a5a4b540d60378d8f3c180da521de571bc7bf9de3a3df80b1e3a3de86f0c6b3266596d2dae58d096e503096d7630f830737790afa4d96ee404b3dcee6e30dec48e5e8c8959b2486d17ce0ee78e8f33262b478e58223473e07219ad67ed40614c12e5c5859f31ad09cd3 (by decide +kernel))
 (k1 6 9 16 0x3cd03b4d1a6797bf7be30abb4bb6a581039c79a6c3066bc521769b89371e6077ade365943bc7cf27507f4a9e0387bce15c2d294ad8004d76910733cc77d380e699f321bfdeefc4ff0544bf0f323cdeb3cef7e084c8fa0bc5c1b2f7bb9f35fe6d31dd08e5e2786a3048b23edde37e167cc96e1f7ba67405725a85fd40be80055ef35270a57d25872d2adebf9a57ded31aedeebc998ee96398384ef784bb3422b33e7858d3367190c99735da78ce2932fc4380d7e05332e34e17698dc6877b0debd2833b6b96d5bed76875e336c9971a6cede758d341b0dd57e1931af437d4699d6693a11b73b1b8d0c98d614dd982debe92ede47165b7ef2db6596dfbe8733bca90706bc50b38532e35dae378a3ac8799f39279b8b154b34cc6b32743628eb0a734ea691dca3234e66490eee40ccd5b257c562ce54cbb0ddaf8ce28b6be5f9eafaa0cab1a675ef349a5b78391dbe2fc9a749de6f37785b498d7bf395a55f1634ed469c4e476f6b1507a4f13b39a7d5fa5c9f9eee2b609d2469ef34a70b4b3743443a9e94ddb491a6a7a5239fa7599d3c5b5dd4928876ee27a4dd38d32b49a39f49a04d48f354dc6bb48a69b568b3780d32f35d6b1a21378df97197ab5b9ef00a76a1431df93f28cd1196f97f282eb58414ead3394c9b1585771bc6d32f56371f137f59c345f3f1c9bf9b4aff27e504fd3c7c9b03251dfe57cac29ef334bd06429e917cf7e172bc02b817d67e4c9314197ad331790d6a7acc77898e0eef29f95d66cccb (by decide +kernel)))))
 (s 125 (s 95 (s 114 (s 139 (k1 6 9 16 0x6ceea74232cfb7a3cc724cf0cc166f5181779a77c3705226432cfad9a6592270b52698066a3f5617983d17e7b96aceb22f464924c5341855e028c13c7cd6e78f51f0de3b71fa222e5504a118e4325686d5d8d169d799a6dca99d3c74ead80ce460342e16ee54701541bbc6266a559aa99d580dd76bd099bc69ade3ba9266ac51f0d334943edb89e0b5531a55a8f9347812a7798e930d2629c73bcd0e930cd0b6aec6eaf45549a4bc682f16f37da9beabd6c7e304f0d0b05d3c13638191694c4681f36d0d552bb56b906faaf1b5da4cd59092ab1aed5da19beeebb7a9c8e6b1dbc7bb288a6bdf2345b4a8588d426acaac6a341ee7db9826fe9f5badf27ab8ed82d27ece47b924c77ea72fdac8b7262be9ba267c960acd8693286a531055a2f1f9a99af1fe6716f1d2268b75d33c5f9d161b950c60cf73335e3775e6f99a44c27649220ed0663db1da4982de873a9da41c5f8c99ded45e3fc6acd178ff39b3018e75b99033a79480fef0409d3335a6cdae89c9fa586cd68db356223df94a537dbc378ee904b6e6eb43559b2dc39332a77b55bb09a60b7c06e0b63d4b2d78d96d84777f463266ebb4d256705d0f0b (by decide +kernel))
 (k1 6 9 16 0x26d7bde6a164c6cb08eed97eec1eb94a1644de308de3c0f879e529a03cb9378ec1f2900d59e66fb2b268590d54a0c46917ae16e4c93eaacc16be08eb42fc9bd3bcbc643e10ab934503dc9c7bc74c777b84d9056a8ebbe71dd36bc6ca21b34b26436c886907d4806e47a6f59e7bba6dcbc88acdb2437b9df6c16b972612559cb37ae85d7379a4755ea41e852741e6d43e6f1e11393557e1248216aafddef4daaa438ee79cbfc685ab345e3c33e36b267858d3f4a1c592a879d779a3a11241cbc599d20e96de5ab72723f4df7423bf69cb916abc7aaed6abb44cd36d01678588d9676ed79dbe706fc580c32f7953edc3bde555dec982daa3b2cf00f4d29aedabd5bbacdf84f4fdeaf65ae764cc6fd01f642378f01bd311b37e1c324956fe382c69a0c12addf690d23c9372c4556fe3aee23410586e05c8a2fc9bd3a4946457da4396679c2404943ab3f18d342f76bac1e44674a64ad409a3f8f49df47a1705a0d555556c6d5baf8a3fa68e65dd4eb42e0b2188d78fa00398d43a171348726ce4cc468b3a1e1623e1a3447959b6361baa162aa747cf273a739d10f162a84a5c244745a0e7222736bf12e72279d3a3c32c331a8743c6b96dbae07756a50c47e3c2d11af3344f0183a5dabe9ba49ae7689eedd1cbf06aae931a674f0b35b37a234c8b7266cf93b5fc7011b02c88b11bc2930722eabddbe783ecf34a388db380c862bc96e146a670a8d8ed1bbdc138eee9fac938bffad2f0c0528fa8f9294d818d11f8cd518262a637dbb5ee82aadd2b8bf180f0b1db95b7dde8eee9fac15576bf188d63cedaa0583cc6b0f6bc7f5916e4f4b (by decide +kernel)))
 (s 108 (k1 6 8 13 0x16473a636878319eeed0fdf2f88e6733ca8f97cb9d765b9f522c29b1dce85374b1adcee5dcda4cde47e0f1b2d6bc59693a77665364b8ae8c8ba491e493372bc3b8d0baa799b3c068d7f2f3c31ced3f79d70a4b055b5eb976ed76634954fa4eaba4d52958ef922b1ddcbda06635e0d6f19ab4434fbda3475b8df976a75e1d0b81aaaadb15baa8d6859a60eaac3d5a37a9d0b067e9f4f0fd4851696adcc6927c6bcd2d0d63923a8db4c73766636c7a95cd88699f964cf522cf56ce41c28a9a349a34c7386635d0cd3e5cc1cd8cf6e9e2ceb21df859664a335478dfd74ea5e547319b1dd4f0c5ac6b81e0f0b (by decide +kernel))
 (s 120 (s 118 (k1 6 8 12 0x1536e6b4dbd774534f31d99d06b451bfcbc1e2d9c66e78cd439b3153a53f2ef20b64cc6e548cc6a4dcad2988cabe4a9f92335c63376965c76e0d39d8f53078e75cb5263bc3a73b4d304f854b71f13a56a09eebb9b649831299876cbdc7739ded9a31fa8f070ce862ad36ebccf70c7e75d4726ebe1a75f569d740a361b758f6e47a9faf47b81bf522c0fda2dbc9b7e2c06b91874c7639dbc94ef498d6a3cca17025d783349371bcd3a4ca74c4b1584cd21e768331182d3a65b64bb97c334e9feb4c82328d674dc764c07eb8d93651196db2fc7db3d2e1b8993dc81e4779bca8d29de66806eacd764f1ce78adea3c18d619ca04d77d3dc66cd0b (by decide +kernel))
 (k1 6 9 16 0xa9d081b391267829c1c3916e3a5b189160aa34a7e582791bd0b5db6791e01337b4c00d4694db22c1a01a6703a8c122dc6e5ce40fb1c99cf77c275ddef3c89ecf4a58e899661b6dc365a4d7181e2b63f11a078ee54c1a52c6a5826c5df7cf23548d002549db37cc258d4b15b3a9e19c9f3c8cc998c1698ff0ea7acc1f877bc8b870e9443c05908d8e78e1e0faeef5d8d6b1da64acb574a81aea0a8e694b3198d13cc9d9306472943e54ab0501a53b503d45af93158ef7b55344c488f7643263348fb05dcde491ed8621a99e473a45058cdc672911bd3b2dcb1daa057c3576711b39f3916b5e247f9d84ed42e7223a2e73c78ed31d7711a842369ac7421035b966cc16f805a479e7c7839dbc346b618329c3bd2cb11e64b68dfe3046fe2f3e0e7696d1ad87297bca6c8c4663d503d92a619951953bd96177ad6b9da20469b305a59fa1ac2c9a77e5c6e20ab31a671201f25eb992cb1adcbe194d1394d138e6defe205a9903d76bd735f0f96b1c11bf073b7860a171f5dc1a26aad635d16a329ad5c4ed994d96f5db3c99becb6a635b968b78809b2a44db24ce4eb86cbd901fc43bb6c936e89b289e07c3329a276af59c1bd64594deeebb6d3fd5e7277f731a774d344696d067ecfbbe6548c603919d32cea51b3636cdd7ea90426cd9a260b4ce634ce4cf86c344acf72e6b9cb66c86b29a93629c77861b30ca65c65344b6581d17095cd50329dea904e29c77bce0acc77b2e89d8d94a6db3e1a8cb6967e5207a4a73c1c294cd3ddd6689f9913e8b8a6cb1cb1d9645e3635eba5706301ae742e5204f3b2f9f2be0a7019e414eba1af5dc28ecb91f9683 (by decide +kernel)))
 (k1 6 9 15 0x657204b29d645a28244fbc811c6d44474e468a6934b5627c8e938710459b3554059f15cca0ec9de529aaa1792a89e04d445eac6b82d572f8630db2f64839ad14c8d3f487761b95b568ad3468232b9ad1159bebbab399a75c699b3bcb9eaf1a72b577912652a735ba51282af6a6e911c1635f29b0ab7e5d254f39f2d51d7c91afc92a6acfcb91bb346cba28de44a3069b59439a2b9e034cf11008cd99283671191e570e4782a795d201c8b3672a3b53bf263ba8c07635aeeb3ca1e79aaf32e7957a62133570e99cff3cb4a6479d68b63ba139fa7713922d8699f2a5b3b1cce5494d46ecea9a27b58fa5a34ac3338d7c91be8e833285f4b9a40980f07f903fe6879903aaf97f772d15f9828751b431180d4ef0769b4a0cc072b43618f6d3325dc81a14788c1a1c71be96bbbd6c3b2799a3c0e037c80ea287833674b5dd8e6dd16cdec719a8394d7751e0c36a835be44ddb38dc40d6832adb3e7e9dc634dd0998d36e34c3727a96cf5e35e3d484e9b92e9e6c6cf5f4c1ad87cb73bd974a75e83e5b67a6e8307166d1bf4929a8d0b19a81c4e46f53f1719a8317fc8dd389b7d21a61c285e399f2e63f89ad4f322cb1c64f8623b263369b9a4ab957e6bd5b60ab986dd73bc162bf9f2f8bcdf2441b8ac987dc6a9fc296df7f941e7386788de3374bccb882f2d478375a2efb49be548206724c6094694e86ecf0b (by decide +kernel)))))
 (s 101 (k1 6 9 15 0x43672585a359a6168d763c2f95b22b4ea0ba4e5ea4db2e451d5355bdae4d14cee43513d4b4bd0c9982e8da3c733acd28aa5dc5d64f6871cc6bc2dd9d274eedd0f2550750be5c6b03a0d06e4dceafbbae771a3ab131ae87858e5d96272759cdc3c6b81cd305b3ba99c07e9e480d69bcd825dbdde6b79a39adbe49dfa60305b1d0f920b70bbae7394e7f09be736773f828e7241f627a68f24c7982d82d59f27cbaadf239baa9e69fdd36ff73105a1675ef3b4c126f29ae7b92a99cd9c87339ae4c29fe4c21e15eebb50af8a77b294e71459d0b41bc6c15d54eaaea6372d298e744de4aa3a3e52a0c68394b93aef3945b1dcd7a34d9dd6c9a1735a6d7be136775fe709b3d9342d4715ce6cea79cd9d4fca9afcbde66370e878aa14ad43ec735ce455090fbce7214e66b2b042de6e4e4634cd9d28df99b1bacdf8437a1e14ef35dd4bde52bf9e3837b973973c839029e66cfb49d393751abda75a16ea4c5609742b9b6753a7239a8d34c731ae8785bb35ccd21eb57b616ccdb2f1cef9ba6eff7435d1f66de7cbcb06b42f0b78dc8dbc90c29693a78c1442c95c96b24831de46893a19a6064a77a165376f73c13e5febd9557234ebcbcb10b1af0b9a70bc766f4acd39dd4f434ae237068b1cb7262ae5e96d97e4ab3a3c73edb47262aab312785ef39cef2c4df3952763c768bb1bc724165350f9a709a3b2a16f1f7dbe7aa1bc1a3a171734c15c9e7e648557637c6536694be356e85bb34dabb6bb09735b552cdd31cd36de7df6d33f1d0f79e1634f4b (by decide +kernel))
 (s 91 (k1 6 9 16 0x1e986f27aa48debc3395c8db2867235978b4a713d589a759d073671acd88331a5b78529d7c9b7f8f06b36273a1e16cb4731b2365a3d8daf65e3d29d705a2d4ef475536484a1d6a4c2982655a6c37c3d8cb6967f022d72ff26decbcaf17c1d8e6bdda7505dad2cc779b10f37e668ba1f466378924e4614e32f5f0e37b2d179037a1dd9d29abd7e3d964b833ac33b7a28f7ecbce5378f45993c06cf0bbac16513f4fe79160c9d69a6a2d9bf06e58533cca5ebb5719b38323227af83a4b65ebb96d9a4e0c8b5dbe25305c8ce99a4ea3be09bcd6e022db2751de44ded5f972b37f51b341b4d29af5ef9de5ebb56d344f31cd341a2745e0c16f112499fabd7857af8077635ee6b3e5181b3fcbd16279d674d94eb4bd4e036785bc6e331c7ae6405c1d1ecaab77a398f30bf5e4997a1a9369a3422d53cc304363bf91268961e8321be478df176ceb3820f21b97c06bc14cbe04ef59ea60a65df9c171cc869148de265ea4de99d6ea620f52203cbc6ce6911e5e3f1cce9aaed1e8592278f96506eb7dc7b966c473a1dbedab39b6fd82c3fb47a908a3b9d311b6722c19333ce8d8ef05e8db107b4dbe1d149f24e981a88b12c1275dd707079e6c3f23bb57033afcb69ad781735c2f4a77ca82f72a4caaf2471e665c6689fb931f9743e1a3cc3c7fa65e0b31a3cf3ef2f4dab4198d43b2dbdbe5e0a1c1e434cbaedcbe3bf9747526eb179164cf92eaf5d5698ca05c16a421c2736910d32cd3355827859d7c33c99cf304726eb85c6516c6e7b9013740945f1d8f0b3272b7dcb287e18f7c19cd22f2cd9ef3 (by decide +kernel))
 (s 131 (k1 6 9 15 0xc79b8d39e736a9c3234d92a94d498530cf1cef35a6cca6e9728ee31cedb7448648d6cb7382a1ab3c2fb335c90a65b559191add9336cf3ae95586cf0bbacd33414c68e14f0d95cdeeef9d9da68500719d268cae33c5da685007d9caeb37197af940dcd874f0b78dbc74960717d0068b8f787450a1a1401833b278c64d406853badf6cb28785c65680765cd38c967d4bded3bc8b5545b5474b262369b9edf3ab33a5536765e17292583c29cedfe4d22d76f64cd68deecb2f0bbacf26b4cbfcd42f3b4d9d9785bc6cd55bb0db4ab706764c36d2f9f0f5a1ae86a1176d733a61eacecb9a634cc6b1cc69d647e0d1a50e4cd29b56905853a53aa49171ff94986e1dbf274b473674929fcb2769b31a763d72e259b6305e39b349a3912ceb8e785ba83673ae69d541a60b0a6391cc66598d7997678ff0123cc13c33660c070bb78675e1775bacaf9e458d5e66f73c29f272f1513dc637c54b872bd278e37c54ba1de5c053c4d98ac722bd05cf2686e33af0b78d92dc77cb5a1cf3086bb71bee74685c0954cd2ecb185bab9fa1d814d56a8ebaa030a60a177485321ad1afad179385967eb59f5af0b1ae560fd3d4d80435a55e3b4dea78df1ce66ba3c2ceb9a783 (by decide +kernel))
 (k1 6 9 15 0x1d901677491e77d57766b973c05da4ddcbb0ea4dc49d3a5e3875917d36c42dbda75916bb68bb2d71c8d06f1b04d8339142e9de36691e1e60bf1826c6e4e8f1b83c884b046ff6ffd61e469f0d96d9c72a7e50cdaafc365ad7912c735faed01bbb3fbc172bc146396045ab34db639245bac0cebde6635dbecd3a63917798e5d0a8d3718001bc782ce42e8fe6c775cb0fc691e499cc1da4324c8b46ace16397b7c9e9cebde6aa04ce68355acefa0eb81badad975045ea80e46933bda4aa7cd6b400eb78dcd38ca6d1efd90c7797b1ab739cbf97e09b6c91cd095dd59e17f99bcd6cd572cbd1731c3559fcf0bbacb247a1c0698e3239ecbe39def2e73aecbc2de360dd377bce110f63a51cfa9f4a04e6b0dad79d3b2d263bcb93526b922d36bedf1b7785416b5d9f0c3680caf0bde73b646f521bded566636c634f0f4daa7fcb916985345759bcc6698bc681cf1dcff3c46b1a61775cae214e1725c9d7f373e16f1b349d73cbb315ae7a6dc6e0d852db98960c315c7109959ad73e060aedcb2399bc9be63c4e1683e1ef3c19b3 (by decide +kernel))))))
 (s 118 (s 120 (k1 6 8 13 0x1d999ae9a2f0ee364c8d8ee35f5a7d9eae16e1d2ba1a654b5c92fc1d966b56bc1f43586156aede122aeceef7cba32551ae70a1ae8bc1a737ae12e712f0984997e1b0d76cad6ad3bc17e360bf0ceeb5c66f1e6b49bd8d268dea5a3147097bc6b96e776a1ade67870cf76b9f897660b5aba4babdf2cc546b6be12c776777b4e783348df2b646a53f1ed32a9e1235f65daed4d423dc338272b58ebb6eff834e615d0db24a77df3199d0b6df126df0ebc6e7432cd492f5991d23dd38e58a8add0e6dcf69b05d56ef273766b9f2277aadb5a4cd4d587a3166d348be691adc1725acfed6bb74292733ac96efe43ff54648d4e58c29ccd53e8554e6a5e3958d78301ae559ca76759d262de66be428a5b4c192252a74a609a159a271e0c6b0ad0b (by decide +kernel))
 (s 114 (k1 6 8 12 0x155540f55c276ff9ad54312649acbde02eb05d29ce8705a6d2583c78acd36e3305323d26d7a553276cce9ab6182b64c596e432eb2f7faf1ee4e1225f6f50958375d65ef75cef0c4aee4d86d949bc7c77e4bd63db26e935825019d2c108f0b73bc3129d658763bdabb6abd5e4cb3463d634e878387012ae66b6182d654a733576f08666ba5d4f74bb34e705d65874365b8dc46f0fd72be3c07097a83c587b61b800674c02e4a9c83faf01b5f279235b86f2901ed56d83d39d0d974128ae066d9aee2dd59f5c260bbdf5cacc1f0c9af1d8d86e4c2b (by decide +kernel))
 (k1 6 9 15 0x3b2d50963a17f06b050b466a87996f91ae691bcc303a71a625fa4950b1a2655799d3a1eab440321e0c561c1b2d1c5703d66b44bbdf8b8286d5c6633830a31da978a14048787caf1912fc02bc66b479c857a2ce98d7aac7c38cdfa2770015b97635573aaa53aac68e24f1ac817badd29de8705f645be4dc877647b8efde8a5a4d26ecb559e332db9405d15dd59b6769b56d9b3ccf437f995d69d263a1f0d86abb5e0f56f1dcb6c1f7c5583d59e33d5b3e4251560b6cff3e1a166bf469eaf54a37dbd7f043ceb32d369ad3329b8a16e43afb3391e7c12ba8fb34a4dc68c64a4ba4cc6987d4013b1bc0c6c13ce685ded203de6806c23cd29b9365b350cb2c16c2d6a1abbde89a85ab5a7361eaf10d773bad78610d2bd2e9e266a04c93a4d6ba89c8d433e19aa8d23dded39d0f06ca637ab3bb1dc9e670fc5794a6a742f93c5d4e0b0cd946beca47b86f8a8e09ce4d45b930d45bd97b9a35ddef069ce8615bb3ecc0b22525b264b8decb42c9685cd0a42d56b4e0ff5aade3be32cbd921634cb6f674f55aaf9e34d1c5caad256eb420a7cb0742ccc37cca73a190f0708df8783c8d53e6539e1e8719d0a7b2f2378e094e747ccd1ea3c1a1615cd3 (by decide +kernel))))
 (k1 6 9 15 0x20ddbf2fc391ce6e9f15cb5ac970e4705d86ba31a779bc8d7c09b9f0e8f0e6ba791c239d198c2b42f1569972fd04343de36f3469390adb217bcdc1b6576a162a34db2bb50b0af1764d30779b1e6f370ef346829b624e792a26815bcdc1e93155da85bcdc1f2544d1b2c4c2b2cde2945da858a8d36ca1056bb7063ceab6bb50f9c85781398af1c0f31a61f33d4885bb7c573ce6a1eece69ad72b8aa5ae70fa3c5ddaeb2952c6bc1c93acd902606e379a04f36f2e5a16b5bc6c29e2c76beb39505aadf7e4b04ae14567393672339b045af195af4cd26ab773d16c8a6604e32ea94d5b96d43cd9ed7892536e85a8ccb1505aeed9a085d27cb82ece4ac71ef55a47393be968d2b18729ace71b395c174372c2bf51be3379366a5f9467cf050857cafe4a58e42bde7ebde5c66ceb9a9315d3a71441d16850ab60372b91e395c982f478662a1484a2d61a5351d8e14ae14602a2a94c2857e9aa90ed2b48c8ac59de584505ef9faf1494f948675c640b8aa31af9a5094c6b72f06e4c16d093baf299396aa64e7bc6d920acb04a287c355c3b96ecd29de4caf295f0ee5f27cf80c92bfaa57a1e755f2e0f0aecee503151aee378fc18a8d7f266a344e66a344ef43654af92e981a7003cfcbba58f29d380eab615c8dc9ef3 (by decide +kernel))))))))))

end OMA.W315R2H2R2H2R9H1R9H1R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H2 :=
  OMA.W315R2H2R2H2R9H1R9H1R9H2.closed_to_case OMA.W315R2H2R2H2R9H1R9H1R9H2.closed_root
