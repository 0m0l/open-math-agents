import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2

def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
private def force3Bare (d r : Nat) : Nat :=
  let a := Nat.shiftRight r d
  let b := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land a b) (Nat.shiftLeft (Nat.land r b) d))
    (Nat.shiftLeft (Nat.land r a) (Nat.mul 2 d))

private theorem force3Bare_eq (M d r : Nat) (hr : r &&& M = r) :
    force3Bare d r &&& M = force3 M d r := by
  have strip (q : Nat) : Nat.land r (Nat.land q M) = Nat.land r q := by
    change r &&& (q &&& M) = r &&& q
    calc
      _ = r &&& (M &&& q) := by rw [Nat.and_comm q M]
      _ = _ := by rw [← Nat.and_assoc, hr]
  unfold force3Bare force3 shR1 shL1
  simp only
  change ((_ ||| _) ||| _) &&& M = (_ ||| _) ||| _
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  simp only [strip]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases h : M.testBit i <;> simp [h]

private theorem force3Bare_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r)
    (hclip : r &&& tiles g (low N) = r) :
    Fact N c false j (force3Bare d r) := by
  intro x hx h
  apply force3_sound hN hj hn hd hd' hmr fr x hx
  rw [← force3Bare_eq _ _ _ hclip]
  exact bit_and.mpr ⟨h, (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hx)⟩

def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3Bare_sound hN hj hn hd1 (by omega) hmr0 fr0
      (by simp [r0, M])) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
private def allClosed (M active : Nat) (s : Nat × Nat) : Bool :=
  Nat.beq (Nat.land (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)) active) active

private theorem allClosed_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} {s : Nat × Nat}
    (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : allClosed (tiles g (low N)) active s = true) : False := by
  obtain ⟨hr, hb, _, _, _, _⟩ := hs
  unfold allClosed at hc
  rw [← Nat.beq_eq.mp hc] at ha
  obtain ⟨x, hx, hxclash⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp ha).1
  have hx560 : x < 560 := by norm_num at hx; omega
  obtain ⟨hxrb, hxM⟩ := bit_and.mp hxclash
  obtain ⟨hxr, hxb⟩ := bit_and.mp hxrb
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx560).mp hxM)
  exact Bool.noConfusion ((hr x hxN hxr).symm.trans (hb x hxN hxb))

private def activeNext (g a : Nat) : Nat := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g))

private def verifyLast (e g M active : Nat) : Nat → (Nat × Nat) → Bool
  | 0, s => allClosed M active s
  | k + 1, s =>
      if allClosed M active s then true
      else verifyLast e g M active k (step e g M s)

private theorem verifyLast_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} (hn : ¬ Goal e N c)
    (ha : Bit active (560 * j)) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s)
    (hc : verifyLast e g (tiles g (low N)) active k s = true) : False := by
  induction k generalizing s with
  | zero => exact allClosed_sound hN hj ha hs hc
  | succ k ih =>
    by_cases hex : allClosed (tiles g (low N)) active s = true
    · exact allClosed_sound hN hj ha hs hex
    · exact ih _ (step_sound hN hj hn hs) (by simpa only [verifyLast, hex, Bool.false_eq_true, if_false] using hc)

private def verifyLanes (e N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => allClosed (tiles g (low N)) active s
  | [rounds], g, active, s => verifyLast e g (tiles g (low N)) active rounds s
  | rounds :: next :: rest, g, active, s =>
      let M := tiles g (low N)
      let t := advance e g M rounds s
      if allClosed M active t then true
      else verifyLanes e N (next :: rest) (g + 1) (activeNext g active) (splitLanes g M t)

private theorem verifyLanes_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (hn : ¬ Goal e N c) (schedule : List Nat) (g active j : Nat) (s : Nat × Nat)
    (hj : j < 2 ^ g) (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : verifyLanes e N schedule g active s = true) : False := by
  induction schedule generalizing g active j s with
  | nil => exact allClosed_sound hN hj ha hs hc
  | cons rounds rest ih =>
    cases rest with
    | nil => exact verifyLast_sound hN hj hn ha rounds s hs hc
    | cons next tail =>
      let t := advance e g (tiles g (low N)) rounds s
      have ht := advance_sound hN hj hn rounds s hs
      by_cases hclosed : allClosed (tiles g (low N)) active t = true
      · exact allClosed_sound hN hj ha ht hclosed
      · have ⟨j', hj', hjlt, hsp⟩ := splitLanes_sound hN hj ht ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2.1 ht.2.2.2.2.2
        refine ih (g + 1) (activeNext g active) j' _ hjlt ?_ hsp ?_
        · unfold activeNext
          rw [tiles_shift_eq]
          exact active_step hj' ha
        · simpa only [verifyLanes, t, hclosed, Bool.false_eq_true, if_false] using hc

private def rejectFast (e N g height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    verifyLanes e N [3, 2, 2, 5] g
      (Nat.land (tiles g 1) (low (Nat.mul 560 z.size)))
      (Nat.land z.red M, Nat.land z.blue M)
  else false

private theorem rejectFast_sound {N : Nat} (hN : N ≤ 279) {g height code : Nat}
    {s : Nat × Nat} (hc : rejectFast e N g height code s = true) :
    ClosedState e N s := by
  intro c hn hr hb
  unfold rejectFast at hc
  dsimp only at hc
  let z := collect (height + 1) code s
  by_cases hsize : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_true] at hc
    obtain ⟨_, j, hj, hjr, hjb⟩ := collect_cover hN (height + 1) code s hr hb
    change j < z.size at hj
    have hzg : z.size ≤ 2 ^ g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hsize
    have hjg : j < 2 ^ g := hj.trans_le hzg
    have hM := tiles_bound g (low_lt_512 hN)
    refine verifyLanes_sound hN hn _ g _ j _ hjg ?_ ?_ hc
    · apply bit_and.mpr
      refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 560)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      exact Nat.mul_lt_mul_of_pos_left hj (by decide)
    · exact ⟨fact_and_left hjr, fact_and_left hjb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hM, land_lt_of_lt hM⟩
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_false,
      Bool.false_eq_true] at hc

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e 238 g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2





set_option maxHeartbeats 8000000 in
private theorem closed0_0 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0x100020c1d00b1100000000aa0000000000000000) :=
(br 144
(k 7 14 0x16e2947a82e8cf1ea32e3d52912a252a282392954c129174af19a2f43495a2f62c452936328388cd16226c5987a93b1364a42e9824083e8f50d315e26c378bd0298e2494931942a66692914e26c6787d17a409120fe24c5e83589113642c5b8ef27e449292ac3046786797a1ac3f8ab0ad112858578912c49f)
(k 6 13 0x1293042625251f0cd19e354ae8bd4945246312527c8e84a47b0c1614448ad13617a55aa64d5330948a515e8f86092919e4989b0a38812522b45ea629284495628c24c8982bd1f3046a9292cd3f))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0x100020c1d00b11000000002a0000000000000000) :=
(br 71
(k 5 12 0x6788e19e9f8e505e95a2bc30826ccf1621843f88e1462ac890b13bd212264a42c4b3)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0x100000c1d00b11000000002a0000000000000000) :=
(br 141
(k 6 11 0xcd266514568bd23a27e2943e8f51aa9488e8c119a34c23e1eccf5dc588678931562c45995e90834d210fa3941ea6991d5dc4a424c9f8b75148e8772bc899632242926789d16213f484a08d50c6448668d52849b)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0xc1d00b11000000002a0000000000000000) :=
(br 156
(k 6 13 0x19e2cc4bc8e92928a51c7a9333042c4948a12762dc7a8669262ac598c114e908668cf11e28c598d31aa1622949b1ea51d31)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0xc1d00b11000000000a0000000000000000) :=
(br 69
(k 7 15 0x8f90b22646c9c95706519e1623b90b16ca28ad0771ea11c4a4698cf29c1dd0b13e0cd24c8595a908908b102e87947c588bd0ee1bcaf055881092908d515410254d2142c0934fcaf1aa4751b0c144c484508812263d49c8d319a3e91214e484698a515a2cc9b)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x42200c000001008000000000000000000, 0xc1d00b1100000000080000000000000000) :=
(br 65
(k 6 16 0x129102354242204a087d11e5e8991aa4a46994e19a24c6b0fe0f51266093a0cd2265b84515e2f44e8d51224489b)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x42200c000000018000000000000000000, 0xc1d00b1100001000080000000000000000) :=
(br 79
(k 5 13 0xaf1ae3d45e97d1221fc4a46f13a2045b8b109a89d1ea44d3f1de0d74a48a9334e511)
(k 7 21 0x1de234558e510b1ae988558d714e948930fe1de394631a60772bc538d31ae9c89d16e0e529c9493f13a4186b8af14e3949c8ef06d0d70d523cbd4c4a483f947126948b72c42bc5391516e0a71cc7a8490998f5304891311944797a335110b706b9825e8e52842748d93922a16e368cd1ca07111a2dc5e91b2bc6a8b61ca4fd4522c29c5e8b71ea17a45466a22408608930b10ca29c3b93915a488711ea2dc6a87d2cc12229cbd1ae33535))

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x42200c000000009000000000000000000, 0x100000c1d00b1100021010080000000000000000) :=
(br 68
(k 6 13 0x2bc318d32f48d86b8ab23a33c508af12a3bd210399151422acbd13633c3bc954442f41bc888d70d6558a114633c698d527c6688e93723e2f4668610fa34ce5)
(k 7 15 0x19a1ea46d6123a394988d516b28e24c7293d0ea27cc107796288833d2122a26c2c4538cf102a982f4669312c48f13512a39456a362a64f8d51e414a35d1128a474988678cd0cd1de19a23c4a90227d212621dc498d514e58a92027c40a76909130e512a8e91f13322647cbd304454558d32664845296113633c66a22242a4ab20d20ee2551b28a23caf))

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x42200c000000009000000000000000000, 0xc1d00b1100021010080000000000000000) :=
(br 156
(k 5 10 0x11125457812cb11aa24c9f9471132365851530466935)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x42200c001000008000000000000000000, 0xc1d00b1100021195290800000000000000) :=
(br 65
(k 4 10 0xbd07a8ad2f47289b1aa3193f0b70e65789d)
(k 7 16 0x4a5330ab0b112618d2917a1643c85789b0c6449ca09b4a46b85917aae823e8a8ab2964dc8dad651cbeaa60999127795d1ca0ab39477a621ca94ab244426c998ab14e454578578930c62dc8d9ca9c83bc5b8cd26e15e2dc77a8a2ac8908597a2bc778ab2b465c35c588ab2b55303186f4bc9b9291de2a62f4a29374ec8aac206316e448b13d415e18ce52664bc9b4841ae444858ef22a2757526644c668ab1363942ac568484a19125e89b2bd3f))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x42200c001000008000000000000000000, 0xc1d00b1100021195290000000000000000) :=
(br 59
(k 5 10 0x699112c435c5397a3941cc5895e0bd444ac8f61bc35c6a8a71ca4989d)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x42200c001000008000000000000000000, 0xc1d00b1100021195090000000000000000) :=
(br 69
(k 6 16 0x1de2dc8910a2344e88a9311ae115224bd26e4744905ba522f49b8d71263545b2362a6564859972964ec3191b0894dc0ef2864495e35d3f0d722a42c792721431624543b8a715a57a520b747c858d715a1cc830b726d21)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x42200c001000008000000000000000000, 0xc1d00b1100021191090000000000000000) :=
(br 74
(k 6 13 0x11b1aa1d4890f21fc42c18c9b96e1d48da421ec728b10578f52dc6aa721622bc8da2228a16e9c8790b726e909112363548d)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x42200c001000008000000000000000000, 0xc1d00b1100021111090000000000000000) :=
(br 79
(k 6 15 0x225131ae5c44ed110de1294ed212662dc988578f50a188d2bd3314344c85a7e0d74848994527a4cc5ba6e2668e81ec49a763d49f8e526612657877a729789993124244442c88a7e4bc498d51ea27483)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100021111090000000000000000) :=
(br 96
closed0_13
(k 7 17 0x2bc6988e93b272729110d32165e8b70498f27aa4215a9884ec528933943184997a1de5b811e3c97a5245b89b4c5432523542429891133c2f44549c8494c46a92919e0948a711e6794a2245e89d9291a6498668a515e26c8d96e4c52105e91e2dc1ec5ea3624c3d5291aa2d9160bd4842f5431aa4a89091517a24c778e51aa2dc9f))

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100021011090000000000000000) :=
(br 80
(k 6 13 0x498498a526642d212220af12a9099e4a46084d9aa1134a46a85ec3f9134a49b9331ea354c127c1ae608b10d714a0d74848f0ae3550b0ef21644d351ea5e84e8cf17a46cb7)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100021011080000000000000000) :=
(br 64
(k 7 19 0x12a23c53a424542d8ab2763bc5b87a93b1ae4d8d31ca0891a6908e52f415723e4947a9125248d8ab29a6687916e0bd35d31252498d507a9152f466a22024cb70ee908e50b127e7a87313a2ac890d329c9487289b8e51de3345b93f5646a936115216909ae0ef1363d4b71aa2744f9066083d45b85b97a9091313a090ac2a49591126b8851ca0f24447299a354a1)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100021010080000000000000000) :=
(br 72
closed0_8
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100001010080000000000000000) :=
(br 89
(k 7 19 0x8a8790932bc47cf514e1ea3f828a4843486f0f2469269482429c85b9111261e54907aa222b5470d20f29899a4a45e9621de1de2b4930ee3d4578b717a5083b88d1622922f4469ea4a4811aa0690f266a6a182444a29312b219a4547f26c2264a49313e2dc6a8fa0c11de3343046923a23628460a2a498408752c42ee69c889624f45791a1112765892126a2853913611f13628424c571064747a9823f88e8af1021dc7a89329c91)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x42200c000000008000000000000000000, 0xc1d00b1100001000080000000000000000) :=
(br 76
closed0_6
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x2800000000042200c000000000000000000000000000, 0x28080000c1d00b1100000008000000000000000000) :=
(br 162
(k 6 10 0x2dc7748c48d6529a4f41822a50b4ec0aa9ea8f93127e60a820d72622ec5287b324a0a6a0c12ca33472a464ed39)
(k 7 17 0x12311f246a493511f0ef454979770a914a3bcb70ae48c3ba662922765a444c8ab4e664a49412fa42cd54fc394ae9231235249f91126a9c8304f504ccb123e5b4f52e6aa8a0ad63bc0e65e976294c08e52624fd2102dd134c42ec6488110e354858d717a5052f2461921e45293122a19a35c98af22da67827e294648b73353b2247a8c0a922ec35c7a8bb0bb24698872a724fcab48561))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x2800000000042200c000000000000000000000000000, 0x28000000c1d00b1100000008000000000000000000) :=
(br 155
(k 5 12 0x4446b8909114c4b194f2762722a46b93b3d427690aba17669c54a6a13b4854511f4fc3d4d193b14e2dd23)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x800200000042200c000000000000000000000000000, 0x2028000000c1d00b1100000008000000000000000000) :=
(br 156
(k 5 13 0x6aaa254cb7935266226a7862ac24544c4b08a924e48c699ca4847a945)
(k 7 21 0x5a4609311926052105e46b8f2325214dcb28c527a274999151273544549e951514504888ef13a354a28e557423a4c46997a4dc9790b2263bca28a2951151584698f50584c929c698a54c49ba42a9854c69a622629790b2462a690a7e11548498898a7a14f45499aa22dc6290b4d4484998c930a42c4cc9094f5046295228a4849b8c522218a445612de4cc0bd4849e91118a604a71a64fc7782866494e334888bd112314811aa4dcb791354d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x800080000042200c000000000000000000000000000, 0x822a8a00000c1d00b1100000008000000000000000000) :=
(br 156
(k 6 12 0x898615511dc779111712de57d211ea33c47488a7a23a4c47aa921236147a8c519e524b79512265484cd211ca44d5d)
(k 7 18 0xcf89b1de3ba620cd3bc8e88b226c29110ac839b3e26cc5864b6e15949c4993123a77a6626622c778aaa625b47a8244668ab49c7a95262c50491ab235d510cdab25bcb697d2e28f8504ef2aa4c4398cf5ad21033ca1aa247d2127aa2864890a3e3146793d2229a87a81cc77136584cb88b2de5e4a192319e909135742a222d2125e47498899a4635d49))

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x800080000042200c000000000000000000000000000, 0x22a8a00000c1d00b1100000008000000000000000000) :=
(br 179
(k 6 22 0x3d49991d0a926a564bc82a51d12633c5b971162554d39bf1929996f48489834e608c919e909134e4b087a91d2729e824ec29455049a95523e44d510a8961485491212268892f)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x800080000042200c000000000000000000000000000, 0x22a8200000c1d00b1100000008000000000000000000) :=
(br 159
(k 6 13 0x11f24637844d63136272888989111de588ee5d84d911282222589460de2261cc773044c46689b2ac4c4918ae0de9ea5b498a66908d7)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x800080000042200c000000000000000000000000000, 0x20a8200000c1d00b1100000008000000000000000000) :=
(br 169
(k 6 16 0x9c8f54c4a4941222998c519a23e898d719e11d1ea608c91ae9e826cac91f44c669351ae33d5125e26a2625b4aca661351ea335bd1122623d55927ea88b6a3a35d21)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x800080000042200c000000000000000000000000000, 0x2028200000c1d00b1100000008000000000000000000) :=
(br 167
(k 5 9 0x77a3a445332de44c33c8891325e49c5b8ef5444453d)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x800800000042200c000000000000000000000000000, 0x202c280000c1d00b1100000008000000000000000000) :=
(br 85
(k 6 16 0x15ea789b14a35c42d611236642925646b8a4aa22a254933484216324a8a42b0941262444cd111192224978e524235c858a52f42a49988f933334978d517a35d530af19a2348594f3043bcbb)
(k 7 19 0x4d416233c9992f192989aa0409655448a91144c5248aa460af44cc1216b084ccb096b30488a8225e226454d54e4564608979ae2ec7a9314843045e88985789b27a4542046aab24d4770d521cbb11f33c2bcd30af1024d44d89e973254ac84546689d2c2578ae21d110c12e621cb59332624d4679615040a93246a9769c90b04f45298f4c4bb4bc2da578b088a97723e4d4814c4a1a4235d53))

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x800800000042200c000000000000000000000000000, 0x2028280000c1d00b1100000008000000000000000000) :=
(br 162
(k 7 20 0x8715642c67aa22422a4859490485535cc4494924635497890ac253c4d90b54453c8aaca1524558d09890b47d3d06a9432be9e8a911f5448aa266488f9132165045d88fab248c6985cc4d96125e3d49e88d2ec699231dcc1048523454d7)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x202eb80002c1d00b1900000008000000000000000000) :=
(br 158
(k 4 10 0x1aa9885288eaf20ef504be91126aac8c92929992f)
(k 7 21 0x1a67a997484a68e51de58c8a91d4cc1fccb9151ea5342da65ca69152d2408484cfb2e6489091f294698b683b8711a65e9151caaca660c7b2e3d5514bc88826c8ea6677a62033c69a664c5213d4b9a9204c4a4aa2978d3484b291121c8583d4cb949216908a91ca4745249888e8ef0ef4c4a490b56533504242b685d472a3e8a8c513a2a4c1825e90a624455107aa3eb182f4678a91923151f56485a6a16d4c561))

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x202eb80000c1d00b1900000008000000000000000000) :=
(br 137
(k 3 4 0xbd16235531)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x202eb80000c1d00b1100000008000000000000000000) :=
(br 107
(k 0 0 0x0)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x202ea80000c1d00b1100000008000000000000000000) :=
(br 156
(k 5 14 0x2ed131a6354558a71ae4740af44c53963274e51ea4449088a963222a4935)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x202aa80000c1d00b1100000008000000000000000000) :=
(br 162
(k 6 18 0x648a547d211de4d41152421fc6792f325312fa5ac859410979929a890ab2b994918125e7a93906a9925acd89592164753d)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0xa00000000042200c000000000000000000000000000, 0x2028a80000c1d00b1100000008000000000000000000) :=
(br 161
(k 4 8 0x32e4d4b697728a9093d1311de1fc418871ae26d13)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x804000000042200c000000000000000000000000000, 0x2228b80000c1d00b1100000008000000000000000000) :=
(br 160
(k 5 13 0x1731a621cc09550b98ad1265786d2aa60c85829e5b8bd2a460489ab2354aea4e4c442c89a5e264c1)
(k 7 19 0x11f2461792ee4bcc695129e59477a3e2869e9ca33c8a9920bd8f51de57c85b12a192f12f554b5850caa8939123bcb793113123e4d43d94354497ae621612f2ec858ad1124d4a1aa2b099223e5bc64923286262192aa844ad650c5cd235446795290842cbb1ea1614848a9431de1ca8f93d1aa64a920684c92f2544608649612ed2f22a534a193548489ace22a524898c12642f23d45e4a88a926a33c6499d1ea42c52a86525212264f559))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x804000000042200c000000000000000000000000000, 0x2228a80000c1d00b1100000008000000000000000000) :=
(br 156
(k 4 9 0x5f4ac96b16e45414e4553d2ba3d4c119e2a452535)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x223cbc0000c1d00b1100000008000000000000000000) :=
(br 174
(k 5 17 0x454a08ac856454a42444779552865854125e534a78938ef2c24bd3d2ac4f4549aa274564e5)
(k 7 16 0x18f133534ac9110b3ad63949785ac77a3e909111551ca9982f6554f547c998e529e3bd6f50449c779114f42b239663d512164cc21699ace3bcb48c9085a825542bca92d23246bade90a861ca4bc47c8e92f5449e9334c44449d0408b147424e50cacaf622ad384545ea4eb294f4c48889891d2da131694bb0af1422c51519e9185652723a4bc888e55056102055909947c54a4e44c2a2939331152669e961152266a791d4c4d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x223cb80000c1d00b1100000008000000000000000000) :=
(br 154
(k 5 10 0x12708faa2548df98944410b2865649199245521222b0941)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x222cb80000c1d00b1100000008000000000000000000) :=
(br 164
(k 6 12 0x24253ca193524629e15c53a66266b182ed2f27a4548e92326aa889991f1163bd31099a626a84545d8f532a564648cf10b19e5b45da5e445215844cc9196127a42ce5)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x222ca80000c1d00b1100000008000000000000000000) :=
(br 156
(k 6 23 0x4c46a817d594a896b29a35cc91aa2a4608b722a4e96f44c5591d1670cd4bc939230af89392f152899233246993a7288e9232fa5bcb0a92292ae9111112c29a88e99f06691d59cac9491ea255331ae3bd21)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x2228a80000c1d00b1100000008000000000000000000) :=
(br 162
closed0_37
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x2028a80000c1d00b1100000008000000000000000000) :=
(br 169
closed0_35
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x800000000042200c000000000000000000000000000, 0x2028280000c1d00b1100000008000000000000000000) :=
(br 159
closed0_29
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x8809a0000c1d00b1100001008000000000000000000) :=
(br 88
(k 6 10 0x8b252648bb12608b49c6b8cd13125215c669ca23a0e6909411366095e0d719a909635242ec669ea048d2711a4748929242d210694c4bd)
(k 7 22 0x5e8cd2520ef2b64a52124e28a5753d0cd090a4e458591022f5511732ca59c348d52ba8a99205645d0be1cc6495e32a2846686b45ccbb0ae13c89192579554542e6508af19a9883bc8922a046a425db1e948b28af26c7a95d49c858948af2a6262778f54bcc118f0ef45492935252a38252544429252b22bc98a4248ca391519a26cc952449c2b21fc72a2a484a9929305410e51de057a523bcb489149ca28f530499))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x8808a0000c1d00b1100001008000000000000000000) :=
(br 156
(k 5 14 0x1de0c148c72921121060b1e4f4489872ec2b9972a257a4e3d4a4935)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x8008a0000c1d00b1100001008000000000000000000) :=
(br 167
(k 5 11 0x48c2524c5652e693898a8a728f50a29823249197a4d42c539)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x8000a0000c1d00b1100001008000000000000000000) :=
(br 159
(k 7 16 0x9ca464bd7312522ab29920b996525e48ccb95e2744da4e6084a5232422bc4592735c49ccd2160779ae53c85927324252579762ca19a578992169889089132e609620938c9485512ca56c9e90b2f41de42cc919a2624a48a9672ee2ecb190b2c549)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x800080000c1d00b1100001008000000000000000000) :=
(br 153
(k 6 15 0x10b19ab28bd394908908f52ba0665780ce7aa4224c13a2ed272bd670ec15e2f414e515275647a8938de608811aa2c49f2922429a8908d52522793f)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x800080000c1d00b1100000008000000000000000000) :=
(br 84
(k 7 15 0x13123a3345ea423d42fa63c7aa42504648d5048477912578d51923d52949c3246a90b53c4a54703bd2928e394a28d51ea9396f29e335390252485852ed2728a246b994f19a9f89c8af2525a43f8f50948c90d22f4b9a4e90893216588988cd2ee4bc93893a4242c3d4b2a3a0c11aa939122dc4754f14f4fd33)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x2000000042200c000002000000000000000000000, 0x800000000c1d00b1100000008000000000000000000) :=
(br 155
(k 6 13 0x49c998a913330eaa96b3045b8d72529089c95124a54c9993f28a3d56513f0a924e5955123a07aa42ac8b12f24fc928c94cca397a2663d45885e8cd5844f8bb2722a2919472c647549)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1501031018000000000000000000) :=
(br 68
(k 6 10 0x56494a429395312723ea790b0711de15e8f88d2165e81b44895905946f11d6710e28cc92ec0d25952710254c3889b21651d45)
(k 7 18 0x988a1222248ad1224e90b09b24e292859290912629e9ca02b93a244871ae42c42c34a424588f8a522242c49c85a6252442c9b25435d5332412a47cb996549c42c9393d5144f4ef2ec4f81594c4c949c888d72f41ae3944d8b09291ae2f4349495dc8588a91f252a286baa6334c951c324948bb0b09924445d89b6dc06e19c6b86917a24cc92224186b8cd52481))

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1101031018000000000000000000) :=
(br 106
(k 3 5 0x91272284a490b)
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1101021018000000000000000000) :=
(br 88
(k 6 15 0x12228c4e8cd35ca389b2161926152714724ea0849cc92429c8939aa1ca4848a87121626cb48a34a43545e97623e484858bd29235d31)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1101021008000000000000000000) :=
(br 76
(k 4 9 0x544489532161022848a8913945188a92a354c9)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1101020008000000000000000000) :=
(br 84
(k 6 13 0x91925057936614508a314a9499209114654c8586b47c53c928b290b49c5196221647d290532ed3112950424e2ecc92629c843842c931392c4cd17a4a45f45890b22521)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a8000c1d00b1100020008000000000000000000) :=
(br 96
(k 6 13 0x47c2bc8f84494f15a23eac90b5045a4508834a44a4bd8af26c4c420d29136a28918bb2d29c88f8af2d626cb992325290a4e1311365cc9c923244284989ca1365489322227a46c919112f547)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x8020a0000c1d00b1100020008000000000000000000) :=
(br 151
(k 7 15 0x4e87126a2f442ca092949c9c842cc91692c49c9494c42f4a48d713a5289390b26c4844d90b33424e1928daa24a43256f19a578988cd26451c9189d26242d450bb252324988938cd15e42c9b2a41364c46d28a3bc4f973246484488bd1262bcc1)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x802080000c1d00b1100020008000000000000000000) :=
(br 153
(k 4 7 0x9e85ea9e578d52162ec19cbb94517a15d47)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x802000000c1d00b1100020008000000000000000000) :=
(br 155
(k 7 18 0x48b1a23e4452109491f36258a921314a48f9260892922a46496f29e4897a24647c5685494f26258cad87325235c9a9923545e9465144842f8930de15c4e91116d23e53d314cc5153d11f2ee58cb795b27a444a49332ec2423251f27a524948a30934cca5)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x800000042200c000002000000000000000000000, 0x802000000c1d00b1100000008000000000000000000) :=
(br 89
(k 5 10 0x4549c9212522c44dc588931364bd310a92225648a84c49b962a489b9274e4cd17a19a528d5)
closed0_60)

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x42200c000002080000000000000000000, 0x802800000c1d00b1100000008000000000000000000) :=
(br 107
(k 3 5 0x11126e29ca2885)
(k 7 23 0x4743f88d2162049aa5e02423788311c77857224af0e61a45e8d504195e3d59b031e9494117a484892bd5910217a204b109c8f5242608990fa4a45888a9292425794202e69094f2bc89142608d51222e653c4ea6242c4847d2a52702f49115e609291aa1aa2f44e95244467049cbb48488856d212226091d25217a6a84447a9829c849cf51ca2424445388d2f45da669b8262939ca284a99372423d411219c35a4e3d46f1024444545895e4d887))

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x42200c000002000080000000000000000, 0x802800000c1d00b1500001088000000000000000000) :=
(br 93
(k 4 9 0x484428e515e23c6508224e448b7)
(k 7 17 0x908574279392224e89091f11e2422746d2444c49093d21453cb389b28e2948a91b24e13642898942728498a122224e1c47792213a428a525447c778728ef51426272a4256553324184509211212462349396242ccd097951252648484a8992588544338b721648d2126aa491108f99244477aa612710a24c3f8e5324569112448108fa4214e274498b102849d1629389114a23e908d73bc2145788e1de38893847d27122778ad2423f9922dc8b))

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x42200c000002000080000000000000000, 0x802800000c1d00b1100001088000000000000000000) :=
(br 106
(k 2 3 0x4c492939)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x42200c000002000080000000000000000, 0x802800000c1d00b1100000088000000000000000000) :=
(br 84
(k 5 12 0x48c4d90b4844e8588b992147c26c9308fa9e26c93a5e10c3584d8cd1fcc91273545d889)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x42200c000002020000000000000000000, 0x802800000c1d00b1100000088080000000000000000) :=
(br 153
(k 6 13 0x3d4c12364bc4dc9309b91d0c94f454d4f1534c56509099aa4881394282284498af262b2851c23937325490138b159ca9a425482bc408e50af102a49923d488a6a165554938a5254494d5)
(k 7 16 0x6b1520d6508f52161293d4929150a11de3d53d59c578668d518235c236608649424a49a8f549c49d0b51c394548b31dea982c48591d504949310428c949cef15e44451d4911b54c6b885a6aa780e69c9122ccb1846d471261de4847f11e35cb108d9113246093a12146ca71291ea4746b8d528ea989099a9b84dc93121272304ef1662429a8951271ea2c4858af2a52f))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x8000042200c000002000000000000000000000, 0xa02800000c1d00b11000200a8080000000000000000) :=
(br 84
(k 6 12 0x9d176939210428bd11f53c7a8ce11d670bd1427783d46708e2789514f28a46d370bd1822bc1823787f11c89)
(k 7 18 0xa3a4e24c57848d27216b28aa9291762784e49095135c5d8c123e23e529de24e35c24e1d937224b486909095123e648b14c4395412f42724848f945324608579ca0d25e86092117aa0aba0b39372954523a4cc7a8d715e46c9c8988f515ea88cd0fea4828c269271761ae4dc939454c4c92523d43048913119a19a4cc8d962a489906689a3d45292917a2eca12042724845e94923e2bc48c8fa9e64a6a13a484578b109e3bc24e3bca539495))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x8000042200c000002000000000000000000000, 0xa02800000c1d00b11000000a8080000000000000000) :=
(br 89
(k 4 9 0x19a3d4c12425244c824c9c99a29c6a8bd55452929)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x8000042200c000002000000000000000000000, 0x802800000c1d00b11000000a8080000000000000000) :=
(br 169
(k 5 11 0xb125230447d471761fc57aa211f15e53cc94d45484a48f8bb48537)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x42200c000002000800000000000000000, 0x802808000c1d00b11000080a8080000000000000000) :=
(br 136
(k 5 12 0x4548f9210b30fe524778bb5444dc3354706691551c9baa64cc9c8bb2629a89a93753c2ec8d)
(k 7 16 0x912ca3343484889517aa78931aa0fe2449c8bb3bc1ca668bb1ea2cc5e85e82a931192395272361de2cc7f216489620cd49c5e8891ea4a4908bb0b99921926a9de23e598672a44c8488ad1762f4989420cd17c0a117a9aa4e29c9b8b14c4325291291290948c917a9391b11cbb8a763c4b029cc9284949371ea9c8d704b24e35c94a424587291b1ae4e48a8cd0f514e35c4ccbd2c4548bba42242324669634dd53))

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0xa828a8000c1d00b11000082a88a0000000000000000) :=
(br 163
(k 6 14 0x14a1f45492949c24c3e8a5252729672365748584c4c122235c5489899a494948f550426258ca292924e395232362947aa721ea4a4728ef23e15246c469222363f969216a482f51b155142454a49924a535)
(k 7 22 0x11d1ae0f54f43bd312520690f664a6a1ea9ca4e26a4744c8a11922b4b284c929504b18a2ab2282928609611ea2a4b2aaa16b2b23545b8a95049491d1323245287a9411aeaa8a124a394890812c430464a9a2b2224948a51ea5149aa7a27a3d490a72b3814e1ea335770bd19a398b3484a4816e7aace29d351de0ce46ca547d5b))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0xa82828000c1d00b11000082a88a0000000000000000) :=
(br 155
(k 7 20 0x15b2aa2a4589491164a48ea423942b6525211ca48852494a422348e94a35c2aa909752de58ca69493342923251f2522426baba0a11ea2f49aa4e52488a7a19a3d5470444a48a92451b2523946b43d4668b31dead9230d7252a487aab20be1ccbb24e90856491a4298aa214a554594bb28e3125741ea5d9222cca38e523a334c1089262324a90d74f54513123a1ae908669ca2e24f4a292152539)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0xa82828000c1d00b11000080a88a0000000000000000) :=
(br 81
(k 5 9 0x2943f8b719a35c2f4b124226e0fe328892a413735d3913733511)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0xa82828000c1d00b11000080a8880000000000000000) :=
(br 65
(k 7 18 0x2ee28a4f4430e613d284608334c113a8faf617a11d0b49cb79230cd1ae48c9487793549c0c13465bcef48d391552554712746c24e489311aa56cb089330a2b466849d6728e23e7792930451d1109117a35c7a85ea222b64990217a304488951ca4489e1924a48d80f9212844283497a0c9182bd91b2243bc47c8da924d43bd0b51c8b12728a2cc888b71aa4747a8d70a49113253519a4c87a8891261fca9)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0xa02828000c1d00b11000080a8880000000000000000) :=
(br 167
(k 6 15 0x2624a45293723a2dc49c9b8939374c4949ca44422a9491b1caae85e86ba36394a090b23e474669371154c54902c25158922a0dc5ea4e51c9b9230bd554c92229a8a48a4a2a4d539)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0x802828000c1d00b11000080a8880000000000000000) :=
(br 169
(k 6 9 0x989228aa3e0f546c42d1511b1ca42ccd51c6b8b18d729e9c85287f11a4d521098a223d48e8305290609ea8f8bb48537)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0x802808000c1d00b11000080a8880000000000000000) :=
(br 153
(k 7 15 0x348c78a791d594e52524442dc938668c911a2dc8ea6e1ea5e8e548419a468b7216a487292a19a11f484a4894a6e7a848912292a79520a742c2447287a8cd4848eaa20c119223952a984c4a924e4e447c7f0bd1ea42d212524445b94a28e3345392728a4a535)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0x802808000c1d00b11000080a8080000000000000000) :=
(br 71
closed0_70
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x42200c000002000000000000000000000, 0x802808000c1d00b11000000a8080000000000000000) :=
(br 87
(k 7 20 0x23e1513bc7297b30647c23e1ecc94d52705cd21022c8912a1d4668b1484779595051f24a112545390893943243d94122a9aace11b24e9494d2624e4454889394d423e46cb70c9274448d751450449d3126a4e4304548e5236a2aa2a7830458a4e4e42466348a89149c589ca24e5449caba29ea482dea7a461126091f5148d8a79114d53d1212621624d4bda9e23449c989211625e8284bb1262c447808e9098316e609125485892a99953)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b11000022a8a88000000000000000) :=
(br 82
(k 5 10 0x16605151f2524495e2cd2109d18a244c9102145484b7)
(k 7 15 0x3bca9a3e28464816e8fa361246281ec539420ca29c1b8c124c5ba520ca125492bc7a81dc3294724c1dc53d273245b849912112234304f504a538599aa9c83249312920424849c7b14e2644993a08f94e24cc135485a621670765784ccbd16634c5b9272520652464988d1a65794e14e08d124328631de474608669025b88d92723a5e91216e85a4211b28a648cd1aa2cc9104c8bd29e4c4650a63d429e6493a34c7d))

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b11000022a8a80000000000000000) :=
(br 63
(k 4 6 0x608a51aa3243046494e28a47d21)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b11000022a8280000000000000000) :=
(br 71
(k 4 10 0x192474858911aa34ca728e14e948b3)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b11000022a8080000000000000000) :=
(br 69
(k 5 11 0x225450b60c1224af11e2cc3049d14e1922947f12214e294648d31662dc3f864a5242d21)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b11000020a8080000000000000000) :=
(br 81
(k 5 10 0x24e53c898a518a1ea29c898ad1aa2cc62a521f417a9188914a23c47c9493349d21)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b1100002028080000000000000000) :=
(br 79
(k 5 19 0x18223a53cc54cc4995e1ac3f8811ea94862aa62f4478d50c12744849494e42c2f47d)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x42200c000001000020000000000000000, 0x800000000c1d00b1100002008080000000000000000) :=
(br 77
(k 6 11 0x49c9c9474a46083246a8628d31dc85ace4987f14923a304528cd2241921dcaf1ea49c3f90b28e4e88d88118242c8e8c524e2147a94e05794e648cd21627d21)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x42200c000000010020000000000000000, 0x800000000c1d00b1100003008880000000000000000) :=
(br 79
(k 4 7 0x26c6b8730b71ea3f8b28921333044e8d317a45511)
(k 7 17 0x2cc911423346b8d311f2dc778730f514e4e9290a515a4c4518a997a272454728cd524c913f1662947a8cd17a45418a598314b31a64e8d70e628c91266888728598b71ca3344e8730910b62dd31252608538b7266454528f519a888a12042dc779392521fc6b86b8ef3246988a8599220c52cc9d2a62343487f4442cc8a90a2848b02f87d14a5b8d516611546d111a64a83949a8a119a1de394812dc9f8a515a3149b))

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x42200c000000010020000000000000000, 0x800000000c1d00b1100003008080000000000000000) :=
(br 71
(k 2 2 0x648ad)
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x42200c000000000120000000000000000, 0x800000000c1d00b11000032b8080000000000000000) :=
(br 74
(k 4 14 0x1221246287512657982324678571021cc6a89d)
(k 7 19 0x24c699272bc348d711a2847282b8e54a417a484bb927182a291b11a2dc650e63544443b8b71a6528444ef2742f48d89311a34cac85946513a3545146a97a6b87f0a12940ea3544109e15c730c92442f4398b71aa8e9111ea5385091133c28211c911ae2dc4845b81fc338b719433c733248885729c1a48e8ad0ae334699ca08d8d21bcaf17a33ca11aa2748b0368ef15a608a11160f529cd31ca29434c678e627481))

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x42200c000000000120000000000000000, 0x800000000c1d00b1100003298080000000000000000) :=
(br 77
(k 5 18 0x22caf045594c90ef444468811421242bc538e615e4e85b92a34c6a8cf0c13d4528c5)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x42200c000000000120000000000000000, 0x800000000c1d00b1100003218080000000000000000) :=
(br 79
(k 5 15 0x2821ed332bc5e82f565194194550d224c2b8908933d444d11102274242444898cf1247a8d517a204a1)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x42200c000000000120000000000000000, 0x800000000c1d00b1100003018080000000000000000) :=
(br 81
(k 5 16 0xa489b14a35c978af1ca6489d1221923d8d318a2346a89f)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000032bcb90000000000000000) :=
(br 80
(k 6 15 0x5b8ae4987f2cc15e5b8a512605ba4244c8a85733cb3236948d50771aea982b8d51223bc528d70d52f45794e2423245b9ca0c517a3d4a70de234730af0af1ec5686f11a24c33c608ef14e49c6a9663949d)
(k 7 19 0x10a19c6b8c52bc15c468d51ae609261920af24c649270fe35c698e514e2344447a9214e51b19e354399221290cd3246a8f51224988d2b43145e873145252334728490e6214679925281271ec3a9332e22444ccbba8a294af324608ad01828892235539252598b08530ea294499ca33c9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000032b8b90000000000000000) :=
(br 74
(k 5 12 0x2dcb315a2f51b1aa3245285e8c52923246a8cf28418a2f4a11223251104998249c6b8791924e873)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000032b8990000000000000000) :=
(br 69
(k 7 17 0xb217a4a92913a234668690cf09e84a3143f89d1822b4a719a44c428b712a6483351b19e15e648ad11b30433c6f17a1cc6a92215a3247109089d33c6a8bd0912421fc948af19e3d446c7929c314538732424a4858cf294a1)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000032b8190000000000000000) :=
(br 71
(k 5 13 0x142444a710a24403d8a5274ef0e2648bd06b94323e4fc2d8670d27792657814a538cf12a6495a34c29cb3)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000032b8180000000000000000) :=
(br 64
(k 6 14 0x244126908ef11639494982091305110a719e2dcad0c514e116234c1252598488ad1924a8648e527406513a628cf2cc5e94a07913a598c514e22c6b87297a2dca1)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b11000030b8180000000000000000) :=
(br 81
(k 5 12 0x9095a314c911a14e5e8b701d453992b09290c935c4e8a51a64083f89d15a29247d2127ea28d5)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b1100003038180000000000000000) :=
(br 79
(k 7 16 0x1ea0854a4408d51e42f45792314e3d4266578ea24c408d21241234fc77a523d48989d4442343c8931aa3d44e8a74e41ae42cc117a18a538908c50cf10a4846b8750fe24c770c529d2909f9ae3d4999aa1233bc90a4e13535c7a8a510a2bcb711e204a1)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b1100003018180000000000000000) :=
(br 77
(k 6 19 0x13a5794715a0e511650c4891b25e5794929c394a3013caf324609263545282496e182182334649494847290233c0810e65387f0811263493f1aa24e2498233c9f01246d1026098a15a15a648488cf44495)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b1100003018080000000000000000) :=
(br 68
closed0_92
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x42200c000000000020000000000000000, 0x800000000c1d00b1100003008080000000000000000) :=
(br 76
closed0_88
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x801140100c1d00b1100002288020000000000000000) :=
(br 162
(k 6 11 0x17651c5689b16e3bc538cf0b714e2ec4da925642dc5d8ad1aa1ca9882b4e5236a88f519e0d323e2043d491a925d94f1329f88f89311e22c568f52bd29)
(k 7 17 0x1123543245d8b1544408cf11b1ea3bca592708e8ba294728810cf2b442ad22d81325897124a3d53f1b41a63246296d1aa15472aa252c36a9212522619e34c62a9e48ca496224a5e4a49025455d09b04650a521692ea6787a9132a65d813a53cb10d28f867a2624abb95e02bc4ead25d8cd4fc72a4e9884fd31236488538b719a33c7f))

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x801100100c1d00b1100002288020000000000000000) :=
(br 154
(k 5 9 0x15153c9292304ca8aa48c516928a2b44d8f50c91a6a78c50cf1fd29)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x801000100c1d00b1100002288020000000000000000) :=
(br 156
(k 6 12 0x51c9f92f24e2bc2bc9d0cf14e5086a93b11ea8828e8d99e2dd4f029ca795e23a394932c47a9510fe0c51de3f8af28423d454a419e9292329e0ef44c7294923a48c9394f2c531)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x800000100c1d00b1100002288020000000000000000) :=
(br 160
(k 4 12 0x8f81255a46d4fc3f98a2dc679494a49a8cd)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x800000000c1d00b1100002288020000000000000000) :=
(br 144
(k 7 12 0x9d8c932e474568cf28a3d4176474cf1923d45b87a91f19a56c648b71251b0b119e2b44d8ef21623626c508ad1de4488f92629c8f0ad2623247a8cd0cf15e1a933c33c8f912325774fc167124ad8f546d2f54c47423a4957318433c698b723e2389795b48c33c5d91f1422b41de5b8bb19e4749322481)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x800000000c1d00b1100002088020000000000000000) :=
(br 81
(k 6 12 0x1271ea47c89a7e14e49c4d8ad26a14229c4d94f4e42c447a42648b712934c24e44c8e9494a44898a23e324cd)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x42200c000001000080000000000000000, 0x800000000c1d00b1100002008020000000000000000) :=
(br 79
(k 5 10 0x9d2465791310a2844c42bd272263544092304ea5235440a5e5d8ad1690fe4e44e94915e28cc5)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b118400319c130000000000000000) :=
(br 72
(k 5 11 0x1465781fce51de2362744795e538d70e51ae668d51a62b4324bb)
(k 7 17 0x8f0b252454ce509b1ae28d212221ca4849482752927652c6692135cb707d2ec6a84d844c9b11e49ce52221210f69491b077a3e5454508f89327e294399de11c5d91e5783bc8f95e4443e8bb03295e2944d91b4843bc1eca5136a282944ea3e4447f29c1364d4979ca518908a735c23e15e54c4d87f12645a42568578bb1ca1fc389111de35c8506d1ca4548f91b24e24e46d2115e0ef195492dcc9))

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b118400319c030000000000000000) :=
(br 68
(k 7 16 0x15e24c126948cd2a629448873049d212bc6b8912a65383f9366484549093b14a1248e89b2c4b713a0498da484af1ae26c5ba8a3546989383989492608f09e2447b49c3889d13928c5d95e26c14a46c4d99233424453aa625226c538bb23c136648bb23a499622b4e5)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b118400319c020000000000000000) :=
(br 64
(k 7 13 0xa31211de5cc8d8f523e524b717635411e2b44e8bb29c24e4d521136354a304945d93122a5348fa4258a921de5b99208f8732462ed212c511069a422a24fca492723647ca999a2ec12728c4d8b71769082c45da42a499235489)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b118000319c020000000000000000) :=
(br 98
(k 5 13 0xfe28c49c898d30ae3551514a58a5213927e35cc914a2dc9d1111922dc810af14aa98cd)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b110000319c020000000000000000) :=
(br 103
(k 4 8 0x149076588bb28a2dc458af)
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b1100003198020000000000000000) :=
(br 74
(k 7 16 0x484728d318a0c92ec8a89b1de2b45884091b23a4ec888d74847289d9a611b2c4af54c192394679354c48d9410bb15e2dc408b1444444890892363147f2744442145d99235c578d323c6a8908a492f2ca49c242c5a3e4f4bb1de2dd45)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b1100003098020000000000000000) :=
(br 80
(k 7 14 0x9b0d629c2b8519261cc334590b114a26c5842c953324e509d0711de1fc4d8d70af1cc48992458588b708219a1de5b88b26aa48b09291162b83c88513a2947a94e4082bc9114a24c518b7162204c501e4a3122628ad35447c408b7236678908930b61fc6b8e516e35495)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b1100003088020000000000000000) :=
(br 76
(k 6 16 0x4e99a988951ca27212611c29c398933bcaf1ae22c4d8a315a2545b99206292327e2bd3922a7791b1a6335110669153bc729020c519a324429de394a1)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b1100003008020000000000000000) :=
(br 79
(k 6 17 0x9298a23c6b8d34fc90849c4e8d32863d48108999e49c6290b2942749c9271769189189135c6a829c3699e19e9f91127635c93a4258853c8b0fe3144888511e354a11ca2922bc888d53bc56899)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x42200c000000000080000000000000000, 0x800000000c1d00b1100002008020000000000000000) :=
(br 84
closed0_109
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x2080000000042200c000000000000000000000000000, 0x800000000c1d00b11000020080a0000000000000000) :=
(br 163
(k 6 12 0x8593b1ca98935246444a99291491ea4f4699291ae8d8c693727667c46ce50e55ec5493525e9c8948ef10b4d4ae8598d354d45)
(k 7 15 0x8a98d11148c8591b1292825848989a97b1f49891f1491ca8d8a48f51ae4d43d49dac24c53913125299842cc91ea304728a49651eaae8a5514b70a09311292c252c8d9ca2f6a48ee35c48cef18d2cc14947c859151dc6b8ef246575455dc33c4f8d7272978c096523657494898a222524cd5326a2362cd3f12351537))

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x2200000000042200c000000000000000000000000000, 0x888880000c1d00b11000020080a0000000000000000) :=
(br 151
(k 6 13 0x599291aa314648cd19e2ec1662ec698730fe9093926a0f54cc698bb326b39972365385e9212523bc9285e92527cd7)
(k 7 19 0x22a44c8d9410294a927c67a42524778b309285495925246d2118a5988f2761cc858ef47c242454858bb2264f8b32362ca1ed1f59c0c117634c679ea1a65bca50d314a4d55947c26a7a8a50c55a43d41827a9311ec398c50fe8f8ef1a699898862a76394598ef4e4a184ec8f9591cd0b0c91aa8a8bb9351522cd1b14909da4246cb59353d47787791f0f652a8a5384ec3fa4246cd7))

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x2200000000042200c000000000000000000000000000, 0x888080000c1d00b11000020080a0000000000000000) :=
(br 159
(k 3 6 0x5a4a1a2648494987)
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x2200000000042200c000000000000000000000000000, 0x888000000c1d00b11000020080a0000000000000000) :=
(br 155
(k 6 13 0xa89351de50d3119a1761ec7a8cd0909ea3347362c57cc38908a91514c4398cd4cd770cf19a6049884c5511ca294628ef19a998909251669cab21291922f447a426b84f8c14ec4853f)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x2200000000042200c000000000000000000000000000, 0x880000000c1d00b11000020080a0000000000000000) :=
(br 163
(k 4 11 0xb3176bb93919e1bc514d72d25ec9f87f)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x2002000000042200c000000000000000000000000000, 0xa90000000c1d00b11000020080a0000000000000000) :=
(br 178
(k 5 13 0x2824a44dc6697b2269c8d32c652c334e5141574998f508aa624a48593311e4dd3f)
(k 7 16 0x4542c24dcd728a9082dc948d34849a96306b8cd1a690b0a4f44f54510b25234caf9455853b01cc5d93e9b89b92916eb0854929514f502ee4fa6e5749a9ea3bca28cd2c6455330d72a2324698bb2ce182494678bb2c62a4699133d53f035d3b48499830a555512ba9b9ea4948989ea624d4484e550426e48cbb16e35c8985bc949de4d4908a3ac25147aa764f539))

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x2002000000042200c000000000000000000000000000, 0xa80000000c1d00b11000020080a0000000000000000) :=
(br 164
(k 5 14 0x14a245212c6564bd93319a05b8d52a5293d40d75dc5b92330e564a2a424548593f28eb0931)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x82000000000042200c000000000000000000000000000, 0xaaa800000c1d00b11000020080a0000000000000000) :=
(br 151
(k 6 16 0x9b832e7a93b484778e5304628a50d7236648cf22609f2269d91b14e3d5391371a635ccd07aa724849b93b2cc4e4bb)
(k 7 15 0x23e9d8104368f54ecaaa42494a684445089129a3346492147d1b11f19aa493d16d2aa4f4b194913a27c778d52529986a8ef2b24a4529632269c85dc9d91b4849984ecae8e51de35c89a821ae9489d8f54e4c109da16354b284995a6493d5141552a4cc92926a2dd212ba4e4484949ae093236258370e635ccd03995125235d212c64d472ab219a1cc4f8d74ec2723bcc11322946487aaa24ec6b93d51537))

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x2000080000042200c000000000000000000000000000, 0x80aae800000c1d00b11000020080a0000000000000000) :=
(br 174
(k 5 13 0x19abb8733125e49c8d74844e5411212828d8b31214a44942de5e49f14a335610b13d53b)
(k 7 17 0x132a095529a48cb29312226685b464aa26045e91b35c485391311314e41822dccd17a27c6b96148472ab219a2f48891f23635c3958558c23e988d7252444a696327a2229c94a12233435c4f91e26269c398a747c0891266093e948949312c252a762760a91024485d2525849daa22524e5b70d7129176a89772762522ecb711a17a4cc948bb2a49f3d40648e64a55114a334678d748535))

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x2000080000042200c000000000000000000000000000, 0x80aaa800000c1d00b11000020080a0000000000000000) :=
(br 162
(k 5 11 0x1ea5042ec648e6152bb9611a91ea9d8d74845948faba4cc5953d)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0x80aaa8a8000c1d00b11000020080a0000000000000000) :=
(br 162
(k 7 14 0x23e29c94a7658c8984d5492264a4b795d12339423e9d82b4a716ec499b48435c89a720f644c6b96f1aabf839a366487a91b22635c4ec5b8d7252908a0939252ae98223e504948f508f9ea33c859612b246c94a42064a4642d5f25247d4912957577)
(k 7 19 0x2768f9230f50d30304ef35c5b91f166b78cd1ea252252db94d3165d4324b58f51772de85abeb0a7619256414e5dd0b2b22dd3b4c52111f1ca8d877a7a26208f8b319a3d56f034ac2b6ea89812ea4a5614ec989232369080a888f2ea494b1584c391523e90a7658c98ad2a484ed2123644c548c912122a2365048596e8fa6a1751829d8a09291ea2363d52122a8faba0609ae242565612de2924d490a7646d5f2c644d39))

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0x80aaa888000c1d00b11000020080a0000000000000000) :=
(br 153
(k 6 12 0x14509d47c949491210bd1aa33cc58d31215dccb9493d4a714522246c3bca295547cb79972dc2ee8d8ef16e274988bba8a4a4a5)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0x80aaa880000c1d00b11000020080a0000000000000000) :=
(br 151
(k 6 13 0x1294849191b14616119e9092911b34ca726a0790c94a45191b484d712123635c4999a2765b4648698d74a47a89d15252894a261ea5349da6206a8a3242589293bc9a89091b29d39)
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0x80aaa800000c1d00b11000020080a0000000000000000) :=
(br 155
closed0_129
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0xaaa800000c1d00b11000020080a0000000000000000) :=
(br 179
closed0_127
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0xaaa000000c1d00b11000020080a0000000000000000) :=
(br 159
(k 7 18 0xf50731291ac5e84727c6687a9212cc30597044cf528a2249f58c22258cf54f41526a9292761294449093e0c13d4528912425986a92934c6684f91516658c89a8a2228d8ee0b61cc44c5846a8a32c531192444948948c95141a62f49f1463bc4a4668bd146978c94843bc698c923c8d9ae0908d6c987a89088d24a4a49a93e3bc628cd1cc1265e8ad1ae2249293925235464935152314a311b51447cbb1452cd37)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0xaa2000000c1d00b11000020080a0000000000000000) :=
(br 163
(k 7 21 0x6b8c10b08e54c48889893b5249a9294540bd9ae58ca49de2a49b8e548c889292364bc7a8a0a6a2924d477a769c88d9392b222252477ad24ec4556359c3346b98d2d24a458c3bd3b13b395391412528aaba0b08d525235d3b2c6518584948d54ecb306aa76338cf17646d3f0c91ae4ec9a87aa5248c4a55d13b4fd45)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x2000000000042200c000000000000000000000000000, 0xa82000000c1d00b11000020080a0000000000000000) :=
(br 165
(k 7 18 0x1351ca226a094909891b35c23650513216b392f26e9f846cf52165cc5d92911b1eaa082ee979eaa496726a024cf5544598bb2bac59a14dc11e6b9372929883346ba6e57ca08f556457d3f4842ec598d712544c4848892f22698889925242ac88dac60d72428da6a236a4a722264d49e84dd213d47797328e4a4b288da92a285e8cf19a23c5b8bb2620d348472890a920f529c478b719a25aee51533)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000042200c000000800000000000000000000, 0x388e088000c1d00b19000020080a0000000000000000) :=
(br 156
(k 5 9 0x15524a2aa494c38a53249e84cc8aa76445311152a2c588e88ea7661cef)
(k 7 16 0x549252224f4a0a662a234c54854a6a8f88f93d2828e82046491518f64ca686995149415e3d5212953326a4441215eca91663943993d22a3bc8597307f1ca5ccb488a93315a12c45b3e4f5a747cc3a62040a625048898234c6289994a4d41ca2f436a2a18290992494304888d302b9314d5151661ea304858a516634d211211215dc54941252ae8858d35451f1292ce544a09de1312924552161d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000042200c000000800000000000000000000, 0x288e088000c1d00b19000020080a0000000000000000) :=
(br 172
(k 6 12 0x8893123a45447430488a660a89352a4679ea32521077b4e34c628d51929d864448499b4e9891d24442c6994a8f94b)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000042200c000000800000000000000000000, 0x288a088000c1d00b19000020080a0000000000000000) :=
(br 162
(k 6 11 0x4844891d1293043bcc91292942a2594858ef23e648f552442cbe96b14a14a649870c12829d8908ef4e55505e9929e8182cf93332617327a648f514abba3e52d31)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x8288a0a8000c1d00b19000028080a0000000000000000) :=
(br 162
(k 5 14 0x8f94b1823324ec8591233d210d54549e91d2365049496b0176608cf5049e92947d59)
(k 7 16 0x899312459f1165249d8d32d25ed1f25205897a5a488a6205d8734c4af111192304578988da182b497a0b14c4a900ad6b2b26091118a59a3e1162cd3b0a90bd15247cbb19a34d0b04447a8d32b257a3e42c52a529f817a2ecb311e1694a49e9ea3351f24a33c8e95f46c2165449da6210b324448fa19e2244f88f93b27e409520f519e5cd1f46c2a5412522fa8e84c4398812525251f56521))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x8288a088000c1d00b19000028080a0000000000000000) :=
(br 153
(k 6 12 0x182615792d224a9483e98532423654521182324ba9411314a4a927a07517633c8f0e63144f4ba9214fc94ab226248549)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x288a088000c1d00b19000028080a0000000000000000) :=
(br 179
(k 6 16 0x46d21222aa93d1214ec6790b226266a088da9219233444d452962429da6a1213d46491322a474182524bb93d2265151b28233c648515214a44e84848daee514b193319e3995e0c10ea31452899174515652cd1f)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x288a088000c1d00b19000020080a0000000000000000) :=
(br 83
closed0_140
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x288a088000c1d00b11000020080a0000000000000000) :=
(br 107
(k 5 12 0xc523a4944e8b12bc50ade13e4c53f0ef11d242b793d4ec1a62ba3628a0852f45887d2de34d3b2823050b)
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x280a088000c1d00b11000020080a0000000000000000) :=
(br 167
(k 7 15 0xba847ca922227c18257931276599134fc06695e9fa3e4f46989b19e4551b0b497b4a44894d574252889311312f4c19494cc22a64941252a2827a8f8cf2cc5e93b21617a9985e9920af16661c89a2a33494a6a2164d433c8f992a2ace27e46cd7)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x280a080000c1d00b11000020080a0000000000000000) :=
(br 151
(k 7 19 0x5f51b14a33ca49662f45441f454494ad26bd331661628da42182284b68f505e8cf93b24a47d8f19e909021211ca5888513a2444c94a0b392526d212726486093d23e04d8bb2a4af32452a8a062c775ec6993b0e62ed2127a69cb29450c947ca59294c4a7069a7e29c8d92111b242a883052126cd70f50515512669093929ca79131ae4f535)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x280a000000c1d00b11000020080a0000000000000000) :=
(br 155
(k 7 14 0x9889b2924a47a95d24a3348883149e9293046b925111266668669133953f0669522c4898911292668891d1ea52539088a3e4a47a9250cf33426661c9c94932497a622224fcd726a1254c44c49fb0e33429cd75655107aaee1772a43d4468a94cd6d26a33694817a4fa668e83d57d19244466abe35c17a0fa4493515911a2c49a9524a4f519223e2cccd1291922f4d71313165dc6ba92a8a4213531a5e4ac8731352be6484a49b23e608b329d3b)
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x2808000000c1d00b11000020080a0000000000000000) :=
(br 161
(k 7 15 0x4a442c33c5bd2f2b24c4a727e4dd2109ba5226e4fc9893b594bd8b2a7a9c84fd2913642c4a49c8ef29d6906ba424dc9faba09b1615249d8d329c678ba9b74dc8596b1732d663d3f13b4e4484899290fe5a48e97b5655109d10a42c3f8d31ea3345e857c67a424e4a751417d0bd1ca6489c8a14d53b57d15)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000042200c000000000000000000000000000, 0x2800000000c1d00b11000020080a0000000000000000) :=
(br 163
(k 7 19 0x13925e4949489ca9217a9a91f19e14e26c2524549b15a2947a9114cc53c7a9372229c9351ca2cc9789a8ef47d311152365bc548a519e4cc6999a1112369c8bd35c4949a8e50bb19e17633cf558c5982ecbd18a324698ae3346ba7e1313165d8b30ae26c3d49990b22a26ca71ae2624a44d8cd1aea89592ca4e545)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x82a31848000c1d00b11000030080a0000000000000000) :=
(br 174
(k 6 18 0x4442c69193724a324938c5634b49512f6252594889361252229c9222665294519a27623e94915216244e51792d2564bd)
(k 7 15 0x499332d228c599aa2ca4ec4d9715849b89389b2664ec9291f4a4888a51651924ec9391f3344546484d94244422a50c928912856317313724ab2ab253c53d2909530a4a527125252444b4892927182444b4b0a9da7223e5c45e8334bb8d548c8f992a288a82849d96259444a7234c112949612364d82629c929266588bd2941ec7d12242ce5))

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x82a30848000c1d00b11000030080a0000000000000000) :=
(br 160
(k 6 15 0x15923e22aa28cd2de5849b92905ea2a47c49c8a922589252222229c8564b49312e24e4c1252728948a12724445e888ab2ae8f5)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a30848000c1d00b11000030080a0000000000000000) :=
(br 179
(k 5 11 0x778d723633435d4106686d1229297b29e45446c948c114a72a7223e4546b90b17aa28f5)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a20848000c1d00b11000030080a0000000000000000) :=
(br 164
(k 6 13 0x5e8b31921ae9496f2c28a91b1ea1de4c4cd0c925246c5c4888bd4cd5106496f2c28a91b23eb48324628a71a65889996e2ec48ce52361ea4dc988d52cd39)
closed0_153)

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a20048000c1d00b11000030080a0000000000000000) :=
(br 159
(k 7 15 0x334889462b44985711e32449c2b94922224cbb0b114a192518931a67284445088891e488c914a122518931ae5e8648d5222222528f519c11ccf12523647c47c589492d244531026c7a9326091111f5a4b19251276354112718250488a720cf2c44c4c14a4276888d525249ca3115099126a0929514b3)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a20008000c1d00b11000030080a0000000000000000) :=
(br 154
(k 4 7 0x11b2523bc5d94126e1de524c9)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a20008000c1d00b11000020080a0000000000000000) :=
(br 84
(k 7 16 0x13b0f50cd29292872a4e9888d8ce8b124a528699ea948334448ad1ea2f5251ca30485927564304949672ba5ac8591b51442d3513b09d16913a58a6248c8d824a4d8cf35449c679622352909b25260a7e262514b984c418a24d8d4fd2529e9d91b1ea4d429cb98919373248d94f1eaa486a9291ea48c8d8b714e244a14e442c0ef13a4dd1f1426099a24541)
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a20000000c1d00b11000020080a0000000000000000) :=
(br 151
(k 6 17 0x2844e8f549c2ca938bd324a48e54c4ae9332360d746c989824dc9491f11f1ea4c44fcc925226a4c9235143bc4c49e89b594a494f1ea4a539)
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x8000000042200c000000000000000000000000000, 0x2a00000000c1d00b11000020080a0000000000000000) :=
(br 165
(k 7 15 0x64a7249c9890b11b394888a29112364a49c9414d41634e525236394a28f5216b38a09372c242d5d11123649c9488d8cd5a4222354b123cbd8889292d2498989112c65ec4997634c6b8e185f1734449e92f1ae518cf14142d3f)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x82000000042200c000000000000000000000000000, 0x2a08000000c1d00b11000020080a0000000000000000) :=
(br 156
(k 4 9 0x13316e4d47a93f22a35cb984a4b71ae4d53b)
(k 7 18 0x4553330634c544bd8c916e34ce527e35c6789389b2e22dc6984d9521ca5a4628cf22ca284fdb732e498a893f2142667794222a0d33949fa6644c6b87299b10a2ee2dd3330633d450af22633c9f8d75bd675947a93518d4ec4d4778af27e294568bd17b2e22f4c115233c17b4a4b4a2a48cb123a13f3044d8d319e324549713544548e92319eb0a6215e2dc4996f2964c40c14a49897b454e52e24d541))

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x2000000042200c000001000000000000000000000, 0x2a89010000c1d00b11000128080a0000000000000000) :=
(br 156
(k 6 11 0x4d98f2e63d428a698cf2924ec64a4219a274498d51ea6084dc64a66488bd93309d13e35445b062664894215e28448ce51364ec7a94927e24551)
(k 7 17 0x1271270d319e24c5b91227e62828a5da4e4588f13f21644c9b0fab293b1ea4d43d4a113319e1764bc608a119233c409374a417a2bcbb12633c8f2165cc1553229390b2deb98f52524dc67a8a0b726e5bc7aa5223c93a7690858c9da6e133252908cd12a7a823a3d4bb15e9090b24a4d8545215cc58c9d91e35549))

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x2000000042200c000001000000000000000000000, 0x2a88010000c1d00b11000128080a0000000000000000) :=
(br 160
(k 4 8 0x938bd2e61294853b2262425cd391aa0bb4dc91)
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x2000000042200c000001000000000000000000000, 0x2a88000000c1d00b11000128080a0000000000000000) :=
(br 152
(k 5 11 0xb28c124227c9482b24fa4248c899635453711331e2427a8ad1aa5cc77a4e1ca266648c11de4e90b)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x2000000042200c000001000000000000000000000, 0x2a88000000c1d00b11000028080a0000000000000000) :=
(br 88
(k 5 9 0x49c3d4a493b0999126686098a33c484498cf2f53711317a12c33c3727617a3249d8cd49c8f)
closed0_163)

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x2000000042200c000001000000000000000000000, 0x2a88000000c1d00b11000020080a0000000000000000) :=
(br 83
(k 6 12 0x8509392f292252a296f1944e95e2662748592f26c16e2f458a4239451490a729d833ca288f13a578c113715e4d91216224c6284dd511aa4cc9b1122b491)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x2200000042200c000000000000000000000000000, 0x2a88100000c1d00b11000030180a0000000000000000) :=
(br 162
(k 5 10 0x2162b45ba42544b084a4ac95f26e5ac8a8949611a693a426093d)
(k 7 20 0x48416e29c5b48e98223a859752be454a6a42b79870609755848aaf21214a421690aeaac93502dc59d2922a3d466a42b7a924c449c4896f216b1823d61052b6e3d4ac9a130e949152c6354485275a42fa8a9272c24f49baba0ac91d05395eb6a520c14a4668608cd4dc3d40a8930d32dc9f11e588668608cd5044885b94e50829d372d24bc8597a0a149c8592f3252103245694e9095d45551))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x2200000042200c000000000000000000000000000, 0x2a88000000c1d00b11000030180a0000000000000000) :=
(br 156
(k 5 14 0x304b48e530eb39632de4d4a28f54a4af8908e545430551)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x2000000042200c000000100000000000000000000, 0x2a88200000c1d00b11000030180a0000000000000000) :=
(br 148
(k 6 15 0x59415e26c898855947a86b8f52969093e06b95e90835d2722615c3387f2f68a9410305272bc3f94e4584f8b24d440949)
(k 7 18 0xd724e3d4a880bd27c5b923312ac8b12de7a8d72f2325370b12de4cc9b8bb13e42c564cf0bb21633c538c92f48f1651ea4d45442a2325211ca59466858a2a4782ec5393e324919022b23257b5843949d1aa242324ef4c44846a84cc5ea421a472935216494b091356498a82085ac24dd210cf15e66933262355490cd1133949a921090ac24dc7a9491de988908ef13a44c9e9151ca608224ef35539))

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2aa8280000c1d00b11000039190b0000000000000000) :=
(br 162
(k 7 12 0x2dc4285d8b72f448c998cf2bc4542168a8b75cc67a4217649c6793322a4d490a724a4454918b72661ca94a9217a4a4b889090b5cc2f45d8b75255110b05d95e325731365647a83947789d325311151264847aa721ae27a15a919152bc4e8854a4c1)
(k 7 18 0x27e4996226c4e527304a48ad19212119222c930c904d8e6588c28b11929984306f1922c4528d311c6ba4e093a464ccb3893a2a1165893e33c648b38ef1ca49839464a4e42aca5247aa5213f4a42ca1a4af17a9390b1aa1212bc6686b9150fe5a4529391aa4a45a499992939624784cca4ace03a8b11ae909651a6578c949c7a96e16e192395132661ca1ae27d310988da648952bc4a4a090a3d422a989294d49d))

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2aa8280000c1d00b11000031190b0000000000000000) :=
(br 83
(k 6 14 0x304b28395272624bc35c678d31361ccb112a16224cc109089d14a394c9514af08596f2662ed210859920e5325315146a9412f44e494a6a0af24635d2f2164cc9889790b2724cc98962a48988d52824a44d8579ca27485)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2aa8200000c1d00b11000031190b0000000000000000) :=
(br 155
(k 6 11 0x12a545212ec4e84a4af8cd266255212c4514608851eab29350899762ca648c51792665897a1332529081ae7a8cd0cf474989332729096258d49)
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88200000c1d00b11000031190b0000000000000000) :=
(br 165
(k 7 13 0x48472a5223d8f2bc7a815e49869484bd0e55944c49b96323a3554913f2924dcb99654e4252274b292f2e62529295e0d715e5ed212f44844dc8927a4a4b290a24a0859ae33457a424948b0af2ec98a92648858cd13a474948e512105f2ca948932bc2746290b4fcc1)
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88200000c1d00b11000031190a0000000000000000) :=
(br 64
(k 7 16 0x859ae26c978589ea4dc216474a71a61f47a87a9622ec5297a16135cac9275a4115216b9a8a4dc7a90a09335c6689d13627e10b2265697a4cc7a8ef3044fc6a8bd2fa4dc7a962988728ef1311ea58a8219e94819e2ec698bd5849892548419a90a2a3541312c45da424d45e99221549)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88200000c1d00b11000031180a0000000000000000) :=
(br 72
(k 7 16 0x19e4548598f2e617a649690bb19a33c6491e19223c4dab215a16235c4997a4dc7aa621213d5391211de3944e8484892624e4b15045049b827ca297aac8c9214246408d529c14e11c388331364792f13a4e40ae4f48a89d1ae4789314e5887a9825787a8d715e4745384cd3714e9884c4b117a49457923266454c28cd32549)
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88200000c1d00b11000030180a0000000000000000) :=
(br 80
closed0_168
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88000000c1d00b11000030180a0000000000000000) :=
(br 157
closed0_167
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x2000000042200c000000000000000000000000000, 0x2a88000000c1d00b11000030080a0000000000000000) :=
(br 76
(k 7 21 0x12722a2525448a8c94e49884ccc927e19a34ce524c5144e8b1024e26c732244589316e60a5219a2ca648950b78a72664498277809b225293049f1a65787789f89393b22a27c2b99716e194899ca1823bcc910294973214266608304429122b4989de3347293b2847a89f9372f415e458d316126e728988cd1ca58a8211519a24498894ac226cc91eaa489f92f24645535)
closed0_176)

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x80000000042200c000001000000000000000000000, 0x2a0b100000c1d00b11000020080a0000000000000000) :=
(br 152
(k 6 14 0x4cd712a22f46a85ec97a8a8f8cf21616235485a920c949d3529612913a8f88f8b315e938934fc3265fc72a6649d3713717a3551d)
(k 7 15 0x348d525e1361456516e42d4505b8ce1dc9b89191325e354648d349c1264d9370fe2dc1f45b99234ce50698932dc62857a663945145299213321633d6726c46cd526ea48f516b2b23249193305ac8da3e3b89f59c9386bd0b19e4d8d78b392324e3256d1a6529371ea9f84cccf0812a25b93724e1512e2165912f21c49d1660af2664ec9b8e21744c98a1922b4a14d529))

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x80000000042200c000001000000000000000000000, 0x2a0a100000c1d00b11000020080a0000000000000000) :=
(br 160
(k 5 10 0xa293715e72822d1f24e42c4fa7e27e4ec18a8f91323633caf29294827e57a5252c6a93723a98891)
closed0_178)

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x80000000042200c000001000000000000000000000, 0x2a0a000000c1d00b11000020080a0000000000000000) :=
(br 156
(k 5 15 0x24e2dd2909395e34d1d0498c14a48d8a12a22a2a08d339446d3f26e3d42dd49067a529a931)
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x3a1b158001c1d00b11000030080a0000000000000000) :=
(br 80
(k 5 12 0x2f64dc9398235c6789d14632422a4cd232964dc858859362944cc91a4e13714a9197b29642c9daba44cef)
(k 7 23 0x8a8608c909198227424cb72a2bf9450515833053d2bca59372761264ec1123984999326c8da66266a5885857b061954513b08aa664f42244ea8a5785b9461625299234c9b9ca0c132e544b4945132324d719e3944d9332362cc35c9dace42c9b88da4e24e2cc628cf1a622d1f0c91ca52a7e24e2bc8a88109995e26ce50368932bd3f09b5148e88986d132514408ad146294c919e428f5))

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x3a1b158000c1d00b11000030080a0000000000000000) :=
(br 136
(k 6 16 0x8a8ef1292366b93706b97b4549baa22664dc6b9369f86b8c11de26635d3f13f5a55d07799217d1ae5bc9b9332d23d4b086b9029f877abaa894d24409f266454c119e574648d717a16946c999295453f1deb38cd)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x3a1a158000c1d00b11000030080a0000000000000000) :=
(br 160
(k 6 12 0x9d5ac5b8e512716e14549c9488dad22524993b26e72824c9b8d313642d6b13e9f98223e8887289494531224e4889fad228a8e98244567)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a1a158000c1d00b11000030080a0000000000000000) :=
(br 172
(k 6 12 0x1364f49d9aa4dc8e82bce52ba45447c85a7e1ca574628b712622a4d93f27699a520598ef4a515099a6e4896119a888578b705b982204529ca354c9)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a1a118000c1d00b11000030080a0000000000000000) :=
(br 154
(k 4 12 0xc5132244648a516e2f4668d726e88941)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a0a118000c1d00b11000030080a0000000000000000) :=
(br 164
(k 7 17 0x13315e628cf1665ec4cc4ccb68991669488f12933cb097b44447ccd1ca08f26e46ce50ef3349a9920912bc6288516e33c7a8cd26a3bcb08778cd3243249a97b4a426e649caa885b8f511e5846a8d723ab485e847c2d65b8d724d5123633caf14a58545)
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a0a018000c1d00b11000030080a0000000000000000) :=
(br 156
(k 7 16 0x44c4f93317135a3244d96e35d2912a49c9b86293b0b28e84753330261c16e455294ecb9927236182504a126e34ce509b96611b1a6b497b14633c9ba5249d3f07793714249cb991144c8d8889d332e33c8993724e9f8f55740cd22a88a364ec8ea92059a52508cd1ae244624c928258535)
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a0a008000c1d00b11000030080a0000000000000000) :=
(br 152
(k 7 17 0x13363c8e97b17a22a49c5e9422e248ca291d216325651754dc9d91113326e49d3908f9924ec69847cc951463d6113328a5849326e72842c8fb5a5c41668f90b14634c6b89319e4cd29024d592525a4c12664e4649aa08a97a3bd0b222b08648931aea29374fc22a2f49b8cf1152dc6699227ca08e54d43949b89f93326ea89690d5324888cd1374e447c918ef2524d47287f51549)
closed0_187)

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a0a000000c1d00b11000030080a0000000000000000) :=
(br 151
(k 6 13 0x409824749893321648c6486691f216272a885993e2f4a081cc8d90b3046492634ce5077a722f55d077992a48939332724dd35)
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x80000000042200c000000000000000000000000000, 0x2a0a000000c1d00b11000020080a0000000000000000) :=
(br 84
closed0_180
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x20800000042200c000000000000000000000000000, 0x2a8a008000c1d00b11000020080a0000000000000000) :=
(br 103
(k 5 11 0x13746cc3aa22225b47aaca1ea9e9592164a426e485774c426e349312164a563)
(k 7 17 0x24a8993b24e26426e9095256419a2ed2124aa48146394b117a448d532427649c9a95927d311252625649da7212627c2c4504c11925c4bb18a4444949393559d6909d18a4d57b04c4a093b49d612de24e1f4d52924d50b0d32824c4a88988f54448d97b24e48426ebb9672f635d49216948276948cd1ae5ed2524e24e648c123624a49c94ad242d650c69352c6889691ae1ea948899925ec5190b0c11ca42d27060a164d4949114c53d))

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x20800000042200c000000000000000000000000000, 0x2a8a000000c1d00b11000020080a0000000000000000) :=
(br 151
(k 6 13 0x6a97a2ec7735e5cc2046a9291ae34c9a93e33c1292a49d242578b09291aa594b32de1768d84a49daa231493)
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x20008000042200c000000000000000000000000000, 0x2a8a800000c1d00b11000020080a0000000000000000) :=
(br 96
(k 4 12 0x2624dc7a97b484a09391de2629493318a2be3bd0b)
(k 7 18 0x668a71662ec6792707a99e35d292369083c9274c46a89d09f25233c599a72369b88e9314e42365393b24a49c5945c46a951614a28ad1ea949410e54c41ea949551224946a91b24c48494a6e23a4dc7a8cd262295391274d4a910b081484578cf26612163d292ca4e4614b99251aa1de5b4a2ac2a4937236648648b317a4c49a8ef26426214e49d215ec1612048da424496506ba424f9390f523649c4e9394a4a1))

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0xc2a8e928000c1d00b11800020080a0000000000000000) :=
(br 68
(k 6 14 0x1de1a65bc5647a8b08f5544b5a6e5348d9554844848da8226e46d1106b8b74ecac8a89594dcaa91d28257c928474b119a1a4c39590d319a2ec49222495612364f549)
(k 7 15 0x5252163c137484b14a48d9110939ca9e82bc98a4e54890ade0e52429482ec7a8ef4848d91d4dcaf89bade3542429489e94918a4d5372be3544f56f69c5d181252262314ac9352420b32d23149a85b19228caf2164847aa5293af617a4c4bd83bd292bc304589424d41426b8b097a304182af9514c41423049a9ae0912c29d911545374849f))

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x82a8e928000c1d00b11800020080a0000000000000000) :=
(br 178
(k 4 10 0xc15ec778d71ea94a4e57c88949)
closed0_194)

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x82a8e928000c1d00b11000020080a0000000000000000) :=
(br 103
(k 5 9 0x3d46696f13e4c469c4f9311eac5872d2126a4f4948c931e8d90b)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x82a8e828000c1d00b11000020080a0000000000000000) :=
(br 156
(k 5 13 0x9f4a4d716e4dc669312be0f519e9b95f484bd87791339446c9891d242a4935)
closed0_196)

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x82a8a828000c1d00b11000020080a0000000000000000) :=
(br 162
(k 5 9 0xafa62262aa9491274a48d89099e4dc262729392364dc4995d11b24e4a46a96f3253d)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x82a8a808000c1d00b11000020080a0000000000000000) :=
(br 153
(k 6 14 0x7a9311aa3bc92830290939252594a493e4447aa6e57c24e928f51824449d12923a4dd451372be26e7a93d2225256f)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x2a8a808000c1d00b11000020080a0000000000000000) :=
(br 179
(k 7 19 0x24a49c28a898d33948e8d71ea46c26e174c08af4a49d92508ea6eb0899b4e5ec4a49ba8a46cafa420e523a4952726648541181129494b1945242226aa93d0ef4dcaf86b9aa9c83252927257c9b91b12126e3d55127a505350a2a160b7204d72723541ae949334dc236484a8ac23d49e8d557d4913d13a3bcb293b0ef13b484698af18246d2909da4244c8dade2769285b5374cd11)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x2a8a800000c1d00b11000020080a0000000000000000) :=
(br 151
closed0_193
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x20000000042200c000000000000000000000000000, 0x2a8a000000c1d00b11000020080a0000000000000000) :=
(br 159
closed0_192
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x880000042200c000000000000000000000000000, 0x2aae000000c1d00b11000022080a0000000000000000) :=
(br 79
(k 6 15 0x4949892924e0c511a2645284084c91a294a4b62888f526a4949393124433d210469512be9092324a2be49488a62315330f51314cc48826d33484a9)
(k 7 17 0x4e4a09270ef127634912521233d5210949212be93ad6141222c6949272b18504499223d49089093635444c44c912a44849489b22656ab211a2c4a511118224c94a662d647cbb9631135949ca6209b2622be544988c94cc4591b2469095d13a4e424ccd0899362ec4e4a89134c44c48b2525499e0cd24249d23123292d389b27a24e9489496b23648c4caca31a4a4a492124e9c8b793d252529661216acd7))

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x880000042200c000000000000000000000000000, 0x2aaa000000c1d00b11000022080a0000000000000000) :=
(br 162
(k 5 10 0x938f52625d9330bd14a6488f84c4f530464890977226678918cf2664f8b32a44c93d)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x880000042200c000000000000000000000000000, 0x2aaa000000c1d00b11000020080a0000000000000000) :=
(br 81
(k 7 16 0x9a89b18a648a28d72623d549272192226324909271ea5884443f11a528ad2240bb162484938d748cd1aa247c4a9420ad35c988e51663d5290bd1ca33447c94962514991391ae3245e86b8c92c4729454f43347a8951aa2426495128a3153301dcd53241333d48f91e1dcb111224c44cc50f54a4a9)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x80000800000042200c000000000000000000000000000, 0x2aaa0a0001c1d00b11000020080a0000000000000000) :=
(br 164
(k 7 18 0x4840a91de578cf216294c95141ac858bb1aab684a4c958c584a8a7a3d44ec628bd19211b23e3d4a91624ecaf2c613d5149d8bd18a528a108fa42668ee22a46c578d5252514d711f27642c46c9da42b494111b4e42529d91f1ea4f559)
(k 7 17 0x1ea2bcb592614519e5acb495e3d529145484b189484d9529295f05ed9951446c409154846aaaa2e624e5b4979921292a464a6a1411bc399272365dc5cc64aaa35cb0a8a42c2529097b19e3356b54416d594678a51ea42c6a8d34a448541047c90a82608c9555590c496332642c9d9615651311322a2264548d8bda4e152679925a49085753b4a5390578d7304508b12c257458cac8f54e53d))

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x80000800000042200c000000000000000000000000000, 0x2aaa0a0000c1d00b11000020080a0000000000000000) :=
(br 136
(k 6 13 0x1625c462aa25944d53d1392924f4bb9664551b2761924d49291527622646c8f8950f519a304672449d0908c14ec7a97b19e27d2911f2523d48d89b0628cd13a4d4a0a3e3b8d711b18a33c9a91f2525046695954569)
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x80000000000800000042200c000000000000000000000000000, 0x80008aaaa0a8000e1d00b11800020080a0000000000000000) :=
(br 170
(k 5 12 0x2225051b1925849195908f9825a49192149c3145e822c90a3628c918ae24cd7115222b1890ade26247cd5)
(k 7 15 0x49c484c693925212335c94af62525056d131226b286492928c44c494908d52526bae21215cc888a09133044f4949ae1ae4f5715a446c9098f13eb7aa22422c649d392ee17724ea89632da5bcb28d532446c6a844c93a4ab088dade4f56953422247cc519224c9891511312723e24d7b31a5a49187799223e949aa12715e8a8bb1135d4498c5242b096f5641824453911f3369484f4a09115cc94ad264d5d))

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x80000000000800000042200c000000000000000000000000000, 0x800082aaa0a8000e1d00b11800020080a0000000000000000) :=
(br 175
(k 4 7 0x1131ea4f49896313506a946275232c66b96f)
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x80000000000800000042200c000000000000000000000000000, 0x82aaa0a8000e1d00b11800020080a0000000000000000) :=
(br 195
(k 5 9 0xaa97f66ca89932461811ea44551139222b296f25246cd7)
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x800800042200c000000000000000000000000000, 0x80000882aaa0a8000e1d00b198000200a0a0000000000000000) :=
(br 84
(k 6 12 0x262b292914a31a64a3e17a3046491b09f2bd510c9146244555212d6af83540c92bc4906e18a3e6ac9d11f1215444c89f07a976af96223644c9c857a524948914123e2c435935252494c5)
(k 7 18 0x2826092109e8b691517a28d6526a28a9097646c6a9921366147a9610c14f4b18614af1365855d4a44a4c511f252494a093d226448948948a52ec628d502249f2ca5d91f1662046288f95e27a47d29305590394c91824a45a4f5146484bb4e41462f46a84a48d91213a5986b18a608d31628f9392643044e91b1292cc182b286910246c4a88d97a234324b1090a5246ca52ec358908b118a2049f146354a1))

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x80000882aaa0a8000e1d00b198000200a0a0000000000000000) :=
(br 147
closed0_211
(k 7 15 0x23e4ec2ec8f8d517a27a454e54c447d4911f262a288fa36236495410a28a547c3589b11f1a6728f54a4058976988c117d2bd1f22648c8d85289b2363d5292a411f3d51b27645429464847c919151925e8a52625da8a14a3d5294840a94c41cc89a465d8d318a4f83549d28a4a46292105895211a608af14a1ea5e8c52ecb3))

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x80000882aaa0a8000e1d00b118000200a0a0000000000000000) :=
(br 107
(k 4 9 0x3d42743989f0ae3e9621822147a8cd2b48d8bd)
closed0_212)

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x80000082aaa0a8000e1d00b118000200a0a0000000000000000) :=
(br 183
(k 3 4 0x3152511144c4851b)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x80000082aaa0a8000e1d00b11800020080a0000000000000000) :=
(br 73
(k 6 12 0x22617c8a88d2821462bc5e8b7a2a478d50989aa4444793e16227cb793527444428c88a469e848cac9494554506096f24a2849f19248529)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x82aaa0a8000e1d00b11800020080a0000000000000000) :=
(br 203
closed0_210
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x82aaa0a8000c1d00b11800020080a0000000000000000) :=
(br 133
(k 7 16 0x649150ad5144e8d517a314a311f2925644d9652ec4ec62a520c63145e9631292b2274548b128ca50bb44c2b44789b12123e66cac965276274948d528c6986a92913628cb102f531282305611aa4a4a102849b14a2d64a4772ec3145145892923c48498b4e518528bd19ca91291421829093b27d27)
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x82aaa0a0000c1d00b11800020080a0000000000000000) :=
(br 151
(k 7 16 0x28a3b89f13698941292064ac2354a2aee49cc78f50c797d24a48c6baeea4aa21621462bc8d99224e35c60a8ab29730c9162236122509612be3547aa725253d026d0b2423d46b91b5dd2905e9922466084ed5f484a292924c46c4f92115144d6f)
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x82aaa0a0000c1d00b11000020080a0000000000000000) :=
(br 103
(k 6 13 0x1215848d889292242ac8f512523eb188f9215146a88f9452c642c8da521aa46c948b9a8a548908cd094b761cc908cd0d68f91b11b5156b)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x800000042200c000000000000000000000000000, 0x2aaa0a0000c1d00b11000020080a0000000000000000) :=
(br 179
closed0_207
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x8000042200c000001000000000000000000000, 0x2aab800000c1d00b11000021180a0000000000000000) :=
(br 156
(k 5 12 0x2ca5242ca47489a36274af26249c7a82265947aaceaaa52121524aa9274ec63c7a9492624ed51)
(k 7 16 0x126c78f5236aa8c919a4946a95f15114a0af13649da92be5bcb997955426c7aa52a287a93305d9675442951f216a28699451aa3147aa5217314a328811aa6484cc8face3145899aa4826c599232de909294dc0bd3d46695f484b98a29362749b91324e9a849c5247aaa233d5f1aa4a5310295215241dc1824d92730ab396f1ea948d526e094a8a34d210691266483c95e244a709b8bd28a2cc698cd19290894a663549391354449c9d15f4c53b))

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x8000042200c000001000000000000000000000, 0x2aaa800000c1d00b11000021180a0000000000000000) :=
(br 160
(k 6 16 0xcd23e46c8984ecb98a74845e8e509b14e46caf13b24411f514a489d1aa2456732e46c9b9136849326249c49d35)
closed0_221)

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x8000042200c000000000100000000000000000, 0x2aaa800000c1d00b11000031180a0000000000000000) :=
(br 164
(k 5 15 0x2c2669552ea5348d91d2522ec9c8cf1ea4952113b0af514948339023549284a87f46cc9)
(k 7 15 0x4989c94e26e12618c450da4d8a310b12123e6494d16123e23e484c7ace4f55117327624c318294730923344eace09d1825452963d551a672833d211ca126554898e5089a52484af1ea6093e242a085d87f1a63344e8a519e19a324939460d313a9d9362e62ec678c513a4f8f52041de608f512223e5bc859694840811ea608cf4854125411b28a5855119242c9289b91b2d22c55513e4cc35d41484bd))

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000031191a0000000000000000) :=
(br 64
(k 6 11 0x35c67a420f554472a52334484692822624e8216908f224244c8f8b34a40a249c99a764d8989ea608538cf19a09d4ec9b0e52e647c5e89b28cc9034c5d8cd19eb09254843145d8bd32549)
(k 7 15 0x5e8f529c9c8d70678b348472a524c42924e494a4244c246a493946d371aa24e4a4998cf28246c9d05cc9b4842ec5391f274568cd0fe394518a28ad2f424e4c4a294a26c6b8d5072a624e92a17a28c72895214c90348c946c9d9452160afa8a3544e9921e49da620909333bc9b11a24c599651ca47c29c588c5136324af4a44ec998668a73947789d1ea9c847cb989b1ea908bd504c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000031181a0000000000000000) :=
(br 72
(k 6 13 0x15123690898879304a2842cd714a5145d8af13726c938a299d26e47c9da6264842c34c49869b863c89897626647c8594a495210a89872de47d212664946a91b18a64a921312764cc609213bc484b326a3d539)
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000031180a0000000000000000) :=
(br 68
closed0_223
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000021180a0000000000000000) :=
(br 84
closed0_222
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000021080a0000000000000000) :=
(br 76
(k 6 19 0x59d2923e5ccaf9311232e63053926e12713a24c539332bc518a515a2c430458864aa29c9410af1224f84896634c5e9ca166145584668af13635c4a51b324a09315244c535)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x8000042200c000000000000000000000000000, 0x2aaa800000c1d00b11000020080a0000000000000000) :=
(br 80
(k 7 17 0xe511b07a8f21345d927262312af93b5452112150414a42c3c91b19e2ed21266354a09315244c4990a494124e9089d4a44949989b9294848d84dc8d8bb484949315244853526c4f4778d526e3d49493524252426e7294924298a7212915ea09492622a24dc989494e426e909293d41212bc5396f1ea9489d1ca4e4939134eca9)
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x80000042200c000000080000000000000000000, 0x2aaa908000c1d00b11000020080a0000000000000000) :=
(br 84
(k 6 17 0x6a8bd0fa2844989092913b23a3549b0fa244a707a95f2aa2845d8ef3045e87d122294729122743945e89303053b54494a421aaa48a516e5885148ea66678c5)
(k 7 21 0xc12a228415904094e2c49b23a949822f53b484b1872829c348bb17a7a9820545593d452931484929422a288a6628c594888ef2c61fcae82ec538694ccf51ae05d9ea49c9193b4847294242822260a6633c44551276394910f505e96219e50a42a4835c5b86d0a89234a47a93313b12660caa9366085e8b7176294a489993633ca148424690893aa24ec9e922149484e5224304989352224c89d22626248545))

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x80000042200c000000080000000000000000000, 0x2aaa808000c1d00b11000020080a0000000000000000) :=
(br 156
(k 5 12 0x58c9392528a4c48e9210d718aa4818299abe2dcf51492c649c3d4a12a472913)
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x80000042200c000000800000000000000000000, 0x2aaa848000c1d00b11000020880a0000000000000000) :=
(br 84
(k 6 14 0x12660a424e45d8908d2089246908fa4a4f515a3943249892514919e908474eda92395390bb2249b1662922b47a88918a39491)
(k 7 19 0x23e4ccb795f1290814cc8dace23ea293904cc891366091b116a08224949eaa88608d72be182324b711a1512b2949369da420b10fe26cc9182214e50324b12769093908fa429892a07f11a8f95f1ae33c7a83253b3949c92227647c648bd2640c117a9388d16e2946ba4219e395390b74a427690a625082526b91f14a5b93319e19e162999362ec504bd11a88835c5d9314847288da3a0d717a47cb711a57d3b0bd515490bd1ca46ca2872a3a304b3))

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x80000042200c000000800000000000000000000, 0x2aaa808000c1d00b11000020880a0000000000000000) :=
(br 154
(k 4 8 0xb59670c918a2cc67922242a09451412363d4a9)
closed0_232)

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x80000042200c000000200000000000000000000, 0x2aaa808000c1d00b11000028880a0000000000000000) :=
(br 156
(k 6 16 0x252444b135cb71222cc6a8bb19a1429095d113242728668c926247490a923d4242a48314c916e5088e96224ca9)
(k 7 18 0x6491124e2223d43d48faa22de9d8544731de35c9d88b24c49c09d99aa89552d63b8af916d18ef1764486b859252a0a4223e57cba84ecb123e2ecaf87f2dea889889b2ee99a922423149ea6a0334649629187317611f1cc9197a90857cba8ef48494a6659472aba1355449d931089091a76a889b252908909511491deb18a4aee2424da662ea58c899315044c48e9ca5481ec9993d36e354c91663bd45))

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x6afac48000c1d00b1180002ac80a0000000000000000) :=
(br 168
(k 6 15 0x13305e9ea35c458ef0b74ed5f4845c49093b3944843f96513644cb19660ef2462cd3b5bc4c4938e52263d539088a6661c6b91359c0b722235cb1224bc93323e5b464a362424c545)
(k 7 16 0x26624c4ccb19de1334849498911d3bcbb0989212a4888992525984751f1364ec4a4f51295948d890a22b3872a722424a4b289b1ea4449d83d43bd33484b18e55042dc4447aa5239539564226609631aab08779210589827a8aca2214a2c4499112dd5f1210e52dc5985d8934cd4508b0fe49c4843f88b2c64d9ae1824a48e8d7276444c5))

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x6afac48000c1d00b1100002ac80a0000000000000000) :=
(br 103
(k 5 9 0x22d4125247c988668f51364455509b58447d450f52ee59c8d94526248d51)
closed0_235)

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x6aeac48000c1d00b1100002ac80a0000000000000000) :=
(br 164
(k 7 19 0x5d9de5b47a8735ac19e47aee35c9d847caca7635cb72be26c91a422ce394988989de315330b2b523d54504449096e314484b33349493111b266514f51aea88b2891a6626662898aa29c835c2cc5daa233c4a49b272909452ca31561)
closed0_236)

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aeac48000c1d00b1100002ac80a0000000000000000) :=
(br 174
(k 6 14 0xf55441ea5e91f55430247d211ca44c99a5207aa461cc5d8c91ae2144da42a49450609624a44d833c66a42394778d71cc59a821824a53915118247c9d9411ca524a28bd2263d565)
closed0_237)

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aeac08000c1d00b1100002ac80a0000000000000000) :=
(br 154
(k 5 8 0x889492521bd46c93923192a894514511f48c314468ba504a9)
closed0_238)

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaac08000c1d00b1100002ac80a0000000000000000) :=
(br 166
(k 4 11 0x5448d89c9312225dd332ce2444cd490c951467935)
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaa808000c1d00b1100002ac80a0000000000000000) :=
(br 158
(k 6 13 0x13309cac64ec99ace5c45291d1592524e44e4c917a72899a924d44e44ece51ea2f49a9495741de5d91f19e2cd45)
closed0_240)

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaa808000c1d00b1100002a880a0000000000000000) :=
(br 78
(k 5 13 0x2662dca688512647c4cd3127614516e649ca5048889491128a9a8cf)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaa808000c1d00b11000028880a0000000000000000) :=
(br 81
closed0_234
closed0_242)

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaa808000c1d00b11000020880a0000000000000000) :=
(br 83
closed0_233
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x80000042200c000000000000000000000000000, 0x2aaa808000c1d00b11000020080a0000000000000000) :=
(br 79
closed0_231
closed0_244)

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2abace8001c1d00b11800020080a0000000000000000) :=
(br 162
(k 7 18 0x949653bc72a4e2ca534535590529810e6305211ea44c94a768f91b2c657cb088a98d1214a4c196f2365a42523d45ea4e3548d95f2a411f25290a4e4ec6a992aa847c949812aa5a4ac9651aa11f2264a4b71aa2f4b291b2a43bc909752be649611ea93aa22765547a9154e40224539822dda94a49c8bd49c569612c657c99)
(k 6 16 0x1ca484b19154a409b2a2574549693545b8e549c1812ba6099d1aa5a46ba4e94816e608931ea8fa42275410aa81ad1315928247493a76779211ea58d292be5448aa72242a691b))

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aba8e8001c1d00b11800020080a0000000000000000) :=
(br 158
(k 5 15 0x115304649452a24e5272be02149d95523e60a52284a8a4e57ca08911a6728bd)
closed0_246)

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aba8a8001c1d00b11800020080a0000000000000000) :=
(br 154
(k 6 12 0x94a722dc5e84850b3129d95f32410b47caa89d23654448a4e57ca90948c947c8d8ef2c65849c89f2bea2941)
closed0_247)

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aaa8a8001c1d00b11800020080a0000000000000000) :=
(br 164
(k 5 18 0x9490b324548b317a335211ea4f4c39252c64546a93914557d3b)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aaa8a8000c1d00b11800020080a0000000000000000) :=
(br 136
(k 4 9 0x524555391ea2748a95f27a5853b)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aaa8a8000c1d00b11000020080a0000000000000000) :=
(br 103
(k 0 0 0x0)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x80000000000042200c000000000000000000000000000, 0x2aaa888000c1d00b11000020080a0000000000000000) :=
(br 153
(k 7 13 0x66869574729110c922246d3d24a11d24a9c9115641de4f49c982445512424a45641ca6ec92a765147aa52484252908ef19a242335711ca51551060a525bc4a9452363553911b4d55509d9254a49093d1451aa4851f2223d549)
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000042200c000000000000000000000000000, 0x82aaa888000c1d00b11000220880a0000000000000000) :=
(br 183
(k 7 15 0x3252122a2b20faaea8a14d4848a8d313a354729290648c1484bba8a2424a4a295a538a6939139266ac9294944cc779451ae9e863cef44c17a4cd211ae454858d319a1923146b9154a442cafac235447c35c8a90b25247d211caa885e92911f05ba3e42cef2c264a8a1ae544628d54e549)
(k 7 15 0x15d2d2c28ad2b23d418514a8f9352c642d6926628c0735fc7aaa25652149c26209b4a5273bca4835c939de4a53922a6a89c90b22647c8889c9114d48a8e509a9511ca4cc51a4e9489c92923e34c499aa4e8608e52820e54a460aaa494565210a8a424e462842cd75249a93d57d6109a89ea3e4a549272584938534aca3e585210544bba425251f11f554899523045548f93d2c214e42c5789c92927a728bd2426081c89d2724a4a957545))

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000042200c000000000000000000000000000, 0x82aaa888000c1d00b11000220080a0000000000000000) :=
(br 79
(k 7 16 0x9d12713a698951112de42c898949ca4549098223c1de49cb12f442c7289317a45490a8a0ef304d50899824449a94922a2f4c508e915304898bd222524a28c29132929c8a4a624d49909398a394a2892a423546091312122652539133242989520c518249d291aa2f43bc910a72662a47792723ca1)
closed0_253)

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000042200c000000000000000000000000000, 0x82aaa888000c1d00b11000020080a0000000000000000) :=
(br 89
(k 6 10 0x18294a4e4851f2c22522756f060a4e54458494a422944894e1264544e921090982354a95145248986088a9452dd5f24e58d39)
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x42200c000000000000000000000000000, 0x82aaaaa8000c1d00b11000020080a0000000000000000) :=
(br 177
(k 7 19 0x16211523e4c98b15ea894d14d28c1aa9eaf677a4e9891b0b28565612bd272225bc284939ca9c81552bc8591f5ecae95149d290d50c1262564e50acaf64a55d5042520e54e48f9292dc6b8bd48d450a88f52720f629a544a112947c5e992505272be44535035c3f98b19e2dc8d9924448f92948d49)
(k 7 20 0x272a893d2de3941ae29c72a724e8649020b11826b91d22a6a89caba1214e49e8e5534454889215243d51b26a1922a4488cf1154e48996f26a0e54e416e729131ae2f48a8d53247aa7aa289a858458a4250460aa246c628a09350555730c22a2548692b22252126aa28d52365e808f3255126a50460ac23548d942161484589ea26a9e93913d2165048d985594216aa93d13d3542a51357527))

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x42200c000000000000000000000000000, 0x82aaaa88000c1d00b11000020080a0000000000000000) :=
(br 153
(k 7 14 0xa48be9112365b8d5091a724f4a88e526a11526a579314a4284d523e3d45ea4e0a71aa9891d1ca46c4f477925574889350605552ba2729e9824d47aa8a2ee5b48ea42af8a491114a4844f91d11d4a48d89293d23e3d4a48a08ad1ea4a54529d6f)
closed0_256)

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x42200c000000000000000000000000000, 0x82aaa888000c1d00b11000020080a0000000000000000) :=
(br 157
closed0_255
closed0_257)

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x42200c000000000000000000000000000, 0x2aaa888000c1d00b11000020080a0000000000000000) :=
(br 179
closed0_252
closed0_258)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x42200c000000000000000000000000000, 0xc1d00b1100000000000000000000000000) :=
(br 75
(br 67
(k 7 17 0x6784da8646c498908e50e64a4778b72842c49490b13a5485890227e11d1ea6793b142908ef0408f52c4568af1de15e2b485a8a668e52242424444099e488889320a104a589111522b44193e081334a309b15a55808aac22ac8da42409626b8d5)
(br 84
closed0_5
closed0_19))
(br 171
(br 163
(k 7 17 0x23e4449d92f2162b64f4979272625848591f394ae827a2b51f1ea26c6b93b4c4b092f2fa9f85cc9e9271de3047aa3e4549c90b2baa2815a2947a93d1de988cd47c6b92f2c250c85aa6054a3ea992f2169a88596f25e48c1ea989aa5f44456112f216a9a9224e1334451513352419a49cb08e5454999495643d48aa8a4e44cd4316310e26ca28f51ae9f9350559825492f045a4e4fc8a93342d41)
(br 165
(k 7 14 0x26249c9da4235426690a6e09894129c57a6642d5313a2ba394b290b44c49c19e42d7b10b2b6449a1484899311534f54510b26654ca094f1aa1a754c6aa623148996556405748489a6e2a64e9351aa9c833cc295b0b1585215244cc4dc9da4244d11)
(br 173
closed0_21
(br 157
closed0_22
(br 155
closed0_27
closed0_44)))))
(br 85
(br 161
closed0_51
(br 159
closed0_61
(br 79
closed0_62
(br 67
closed0_65
(br 77
closed0_66
(br 151
closed0_69
closed0_79))))))
(br 65
(br 67
(k 7 18 0x22a4a44487313a06928a8f8933bc484b295a2dcc912135c6a8d30a523e12653c528d716e648d53142845b99e15e2b45b92a27c1aa24490a36124698cd0c91a64084c49c8a118a578d51a63349d11e11f29ca389b49c468126648cd2bca5132192334a30a327c47c18c49a523bc538c92dca9)
(br 84
closed0_86
closed0_102))
(br 67
closed0_119
(br 173
(br 167
closed0_120
(br 169
closed0_124
(br 161
closed0_126
closed0_137)))
(br 169
closed0_150
(br 163
closed0_159
(br 161
(br 167
closed0_160
(br 84
closed0_165
closed0_177))
(br 167
closed0_190
(br 165
closed0_202
(br 159
(br 155
closed0_205
(br 153
(k 7 15 0x1294c4a696d27a24a4f51b2b22366689299d5244c54503993b17a4f9770c10c927a46c94a8a0d38e64a4892ee2f53b2bc1de578c11521924446098a4d8a293d22226c6294a1492825491112a252678e512904c936548cf12a578bb97a2223047a8bd19e544a092127c504bb2b225e46d451dd67)
closed0_220))
(br 151
closed0_229
(br 155
closed0_245
closed0_259))))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x2080000020002200c000000000000000000000000000, 0x5e5d08b0000000000000000000000000000) :=
(br 122
(k 7 20 0x4a416e535891a613d3445aa52b886989893927a5b82345896e16e598d31564bd6d15e26234c5d90e35d53068aea534a293357c0ab344890a69623549492f10e988d75ec44c9794b2e21b25d4979292969894516d4e46bac20b12d259491a62ae95106cb0e2965146c92f4a4969510d335c2ed5f52452ca98d74fc2a4a48b727a5a4bd)
(k 6 12 0x13122627a5c4d92461b49984b5131562c417a4b4772bcb726e25e4c45593f0fe23cd7054a5e52c9e92251c52cb9))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x82000000020002200c000000000000000000000000000, 0x88800005e5d08b0080000000000000000000000000) :=
(br 162
(k 6 17 0x4e4d115f30e5a49caa65ac9ba6a5f460c2bc69aa65dcaa9872d22f6bea5226aa484d45e9cf38261caa94d2da4cc92a3e4dcb493929272965)
(k 7 21 0x11f24c1214d462a3e4bd132ca5244e42724a4af07b0e65389c9663b89c96e21cbb89798b2ee2ee688d5162594c08c12e2aa85549c95323e9497117a2dcb58498b71024e42f59f25224a1cc9997b17aca8d54d5510948d112962d2f2726054927a1b24949a89a95f15e4945eaa25dc9ea9a1654d54b3d4494f102a4528d34849e9293d4899ae1ca3c43d478b1e4cca497758c05d4b13d5554847893533e58d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x88088888005e5d08b0080020000000000000000000000) :=
(br 169
(k 7 19 0x2422559f05792d2622424196f0b67a8a70fe3945596e0bb1331aa4b49494d1a6254a71567a9411e23348987a93114d2824cc771565b84a49292d484668254a7395455dc26a145484668f53959f2260c51ea72aee438898e51a62dc97)
(k 7 17 0x34c7285886f6dcb702dd35094b3e72b4e438cf817a1ac5d9ea8996316322669d8f2dc3547290e06891a498c12d65945899a50469820cdb96e5ac4395e25c7705c87731e2ec8713c1513124a46c8eea68b695109099a44d7b504484ae9652820609894a464a422f4278952ea5957b51577))

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x88088888005e5d08b0080000000000000000000000000) :=
(br 89
(k 6 12 0x28298952234668e50cd282a28a2a9a3140f523462aee61ca715306618f2a62c4bb9ea1bc3fa2607e10c5386f0feb196e14d5dc5b94126a1fc97)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x88088880005e5d08b0080000000000000000000000000) :=
(br 151
(k 7 18 0x9493d3d415234c629265cd9729c8982bcbd22626a129484b114a3545448f93d26a5e9ea344728931763b81212ac698832527a88712e44cd70988ab3d409cf109e9290c11ec3989aaa226abe8ab1a6394f50bdb425f4a89e2cb8c929d530bd14e2781513d5211ca29c688c51dc13129ce51ae29a2faa8a4215e35c971a2252344ab5ed7704b8a926a17a304af3d4b3)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x80088880005e5d08b0080000000000000000000000000) :=
(br 175
(k 7 18 0x7a83d52111e5d8979661ea534a095e0813d447aa614554c2787716662c488c50a2931152a992327234c6a898a9a524145484a4931133272cb95e9a9ea17a36e2cc485772ec9994b3c4a70c51e23d448ca09332ec1310b10892924e47d30a7a976314998ee2ac418e50fea996e0a2a621ca9caa66144d4629135eca48bb8f548459b0e0076a99ea534af05e8ee1ac471ca5d98b18a4cd8f)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x80088800005e5d08b0080000000000000000000000000) :=
(br 155
(k 5 10 0x628d326a3344d4b70f1366b1851535282162504baabe1bc6692f6dc29651466ac6598d7)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x88800005e5d08b0080000000000000000000000000) :=
(br 179
closed1_1
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x80800005e5d08b0080000000000000000000000000) :=
(br 163
(k 7 18 0xa29533025dc948668272b392f21c26a438d716ea4859ca9a52728cd1625489a92a3046888f89a8688e54a4a489759c13d7b58c5e8284b08d14d49685891f1ca949490b726a1e4372cc12d28a689532a4514c196e28a5ecd310e35d773d42c6524448ad2a4f1)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x80800005e5d08b0000000000000000000000000000) :=
(br 103
(k 6 10 0x14a48c9aa4229a544485b729205e8eecb8d15ed2f07332e05d8d365caf4bd530d92a62f659467d534bd6117726e58cc7a961763453d)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x80000005e5d08b0000000000000000000000000000) :=
(br 159
(k 7 19 0x2524bc5e9a64cc4a4162979293d4af0a89624d51304995e4843599e61c17244ca926a2ac2bc4bada162364699293d4d70971ea23c788cf1ae5d4a5a6e09c9ad1aa515352ca494162548d74a4f512f395670f551c4c4908244a28a51b2484bb0d620c579722d44c8cd16209a9766c8d51a64a8811ae0b51624bc66947282698469566cc898c539487)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x5e5d08b0000000000000000000000000000) :=
(br 167
closed1_0
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x2000000020002200c000000000000000000000000000, 0x5e5d00b0000000000000000000000000000) :=
(br 119
(k 6 15 0x2c4304b31922dca098b14e2262e4bb92f2825ccbb2522629993d13119a968699292264386684a51f624a08b9226a2949)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x20002200c000000020800000000000000000, 0x2000000005e5d00b001000a00a000000000000000000) :=
(br 76
(k 5 15 0x2c4bba3a2e4cf28e1b29386710e3346b8ef1ca34c39489)
(k 7 16 0x908ee0dcbb0b633c16633d3724e2524dc668cf5ac6b8ba5886f0cf05988b33d1d0cd35c9481654dd1d33c6b8ee49ca50474cf4dc93a6a025a4a4bb172335271ae589eaa381fd27066a4e588cf08e99e3d46995309e238771ae3d8668bb1e22e4728a51a633c810598a65146c8f524e0f133c588ee11d33c4707a8772c4528fa19c6b91a04b5472523c46791d24e394b12a42ec67a423bc87))

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x20002200c000000020800000000000000000, 0x2000000005e5d00b000000a00a000000000000000000) :=
(br 100
(k 3 4 0x2924cca3965)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x20002200c000000020800000000000000000, 0x2000000005e5d00b000000800a000000000000000000) :=
(br 85
(k 6 13 0xa388d10e9a99a4849b82d4f504f1de3582f172244999621a221c890cd19c0f52c4a935c26e7a8f12423f8c9)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x20002200c000000020800000000000000000, 0x2000000005e5d00b0000008008000000000000000000) :=
(br 73
(k 6 12 0x33c0f22c51d2cca388e91319a3d46987aa8e3246707a9310d34a49985d99e9f96b0b153c7787a91319a33c5dcb5a3a53d371dc2ec6c8f12261eaa38cf23a53c87)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x20002200c000000020800000000000000000, 0x2000000005e5d00b0000000008000000000000000000) :=
(br 87
(k 3 5 0x2eaee49c64893)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x20002200c000002000800000000000000000, 0x2000000005e5d00b000000002c000000000000000000) :=
(br 67
(k 4 9 0x13f04723a0f53349089e4fca91de394334c9)
(k 7 16 0xde4b492a8e2bca98d71269a9ea06c8a916a688b91ae7a8395271ae3bc5ea4a24e54c72a620f52ba39445a4e54c176575271fc38a5a58921093962484918e527e2cc778934dc176bb8d708d0fe588ef0d6538af857c259332f44a4d11022ecb119a24c9ba3a1273441166c8b52c4359211274dc24a9391d14e51c9105e9a2284a51e21e23647795e35c49c4692524235c7299a11d1b23c5631634dc908d719a24c538688f11aea3a6a3253d))

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x20002200c000002000800000000000000000, 0x2000000005e5d00b0000000028000000000000000000) :=
(br 74
(k 6 14 0x1a21a27a93f49c669210d712715a24c688bb17a7aa6a0589767a8f121caf88d1de0b1126689331ae3351d0788d71b25e88719a24caf)
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2008000005e5d00b080000a82a080000000000000000) :=
(br 59
(k 7 17 0x26a335b724268cbba3a05487348424e3646914214c4687f1272262b9627a8f110233c090a3a44c4b2a44e836467952408678de3e8242378f112a1d46c97a0a92f46c8f11de58848c5897a33c81244bb0bd08f8bb3445e81b8bd176bb9ea17a2ec9119a19a528cf0cf13712249c2d9621a294a3a08e96b102689620b2a3a6792723e365371fcb3)
(k 7 13 0x2621168e84d4a7a7e3bc8e9762be2ee58c8994d3949182d97715257d1d2a22ee62cb19131b23c53d09e8d92a248c5b27e57c72a9e5989a86891624622cb123a7a82645e9ea4a4364668a694124a29a528812c51f0409623f91d0a115a4b46c84a48e88117248cd124a25a12c549b2588c92ed27))

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b080000a82a080000000000000000) :=
(br 163
(k 6 11 0x9495d2a65c49b9a22f4f51e212d4f45e8bb17233438a7a8f112724a3c52d2c409e9a22e56d3d478a52598cf)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b080000a82a000000000000000000) :=
(br 67
(k 4 7 0x13123a54c4094708e99e324908259ea5d8ef)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b080000a02a000000000000000000) :=
(br 83
(k 6 16 0xf52cca98ef0d604ccf512c6c9315dc398cf4849e8c90325774846c94723a33ca50ef1212a48e8b50e51cc6788d0fe5882c4b91922ec6791d2441de2c4b919233c8e9211764388e8789211b25e8d317632495)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b000000a02a000000000000000000) :=
(br 107
(k 3 5 0x14710e4849b8c9)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b000000202a000000000000000000) :=
(br 87
(k 7 15 0x49c15ca70d70ae4482b97724229c469b219a29ca508e8ba2669185ac9197a334aea4e0e6538bb89535c778a52c44745c85dcf123a2249197a2942f53305885d1de5e94e3d834d391e21e234c5c85c8d329c34c6ba6698878a5a4a4990bb1de438c9)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b0000002028000000000000000000) :=
(br 73
(k 7 19 0x549250aa44cbb17a33c3e8a5129152504998cf47c778669a627e48cb594f14a398242af9133d4788cf0fa2946688e9d72c43782ed3528248ca78cf4fc29406e678b1474b31de9b808d2cc69a524b45e9350b311a334698bd19c9b9ea3c54715e26651c9b857a961de3641b8b30e6588c929c4fc788d923e51c2b8ad0f123a5d8b119213f2a4af14e3bc87)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b0000000028000000000000000000) :=
(br 85
closed1_19
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b0000000008000000000000000000) :=
(br 77
closed1_17
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x20002200c000000000800000000000000000, 0x2000000005e5d00b0000000000000000000000000000) :=
(br 75
(k 7 17 0x4591319a2b4cf16a35c55834c6329c3945bc899b71de4592d346588484b599e3b8b303c5212c44e8a8a823d434469a5214a9a8cf4fc5dc4d88f9294944e51d19ea98484949ea54c8e8ef4cc2524d46ba7e29c2ee2f84b2267291d19ea582242ccb114e2f4f51ae3c547)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80222a4004005e5d00b00c0020004800000000000000000) :=
(br 67
(k 7 15 0x12925e29cf51265b4588c905a4d50d51ae2dc46a5259429467cc597635cd93d40a72e4f54bca08c90729ea4fcae8728c5494649392c4a913d1aa18b2f62c455ace4fc7292b16e7a8d722c04c86934cf523e4952919236481)
(k 7 15 0xa49511aa1563444e9391ca6352918d2725a8d71822f4f50d7093893976688a709714e548e516915248cb71ae7a95d03146b8d316e394f11b23d5274945e962024e5d9a23552926a1ca49c4693926a5b8d31827a8f11ae2f40d11aa948d91762f4f52953d))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80222a4004005e5d00b00c0020000800000000000000000) :=
(br 74
(k 3 4 0xd15245e8b7)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80222a4004005e5d00b0080020000800000000000000000) :=
(br 102
(k 4 9 0x8b10e558b72e456a6a304f5)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80220a4004005e5d00b0080020000800000000000000000) :=
(br 169
(k 6 13 0xa11b22a25a46b89785b8d10becf8d70a916e35cb693d2d40d70ba2d52b5b4b0949545290544a93646a93517a395251824e4f5)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80220a4000005e5d00b0080020000800000000000000000) :=
(br 150
(k 7 18 0x4a8a91fc6c93305b5695242925893d5549583445489714e2dc6095d1ae58aa216e4bc5749797549c6ba9a4d4f514927a4bc9a83165b87297627b1e26a35c8b2564383192b04acb10c668aa2256364a8a9a0d54f43446c9624593524a4d89e8d11ca292394689624bca50b50d71324d4d9182494cd12b26a1a24d46b8046d3ada34c5a8cd12935c9a8b75240d92a468a922563451f5449c9ea49553)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x80220a4000005e5d00b0080000000800000000000000000) :=
(br 89
(k 7 17 0x1fcb126a54c4c9b20b498d344b111a54c6aa5230454c6a8c14e44a83553d0a696931aa49623345a9534b44b4a9b3e2a61aa2e8bd2ca252b38c12ea11a4e46099aa89ea24a2445c93d3c45ec5ec9692349c9589c89d1394a49693654d2f)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x8022084000005e5d00b0080000000800000000000000000) :=
(br 165
(k 7 14 0xc11762523049282e88327e25a788bb294a0a4e16e4a49f82c5291b27a8bd35c4e49296d2445440b73c47aa4a4a52712e5b4b907a927116538c901ca54a527a927256324b71260d92527a9764381cac092d2ca2f4689293c4252a88870bb2fec78948d91a2b38d717a2ccae9ea0d91a2a89652725756d62c3d4cd)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x22084000005e5d00b0080000000800000000000000000) :=
(br 187
(k 7 22 0x25e614d1296aa93f13f544169344e51b25454d0624992da6849fad24cc5557b29a605674a46095d3d46b8bd0b31ca3245ea4a13f5a4979333025449192517ab08cd03952527a2cc4896d17a344969712ba78a8213f2da4f42dcd10b72cc4f57b0d12ce334a59335445e9ea3c553)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x2084000005e5d00b0080000000800000000000000000) :=
(br 177
(k 7 22 0x2927886c9ea4dc6b89297a0d52ea5354923e4a4d10938d50589aa54c5aada2442d47b0689712a69695d2f62dc9a96624e2c4e513930429294ade2f4f51ae9e8058939354a68b75249a9ea9692a04887b3146b8bb3c48707d1aa5c80d7264c5a527a85449498b2ba394f51ae2f52526ea589289e83c8b13646a8d7092a969c93712526aa88999372d2a48a492a304f559c26a15654c6b8b75449e82645895311a6c88916ea48c13d4cd)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x2080000005e5d00b0080000000800000000000000000) :=
(br 162
(k 7 19 0x4a410e4aca914b2ce4f42e88713235cb51b20a723e494d325e2ac6c9721a26a8548d11b2174bb0939a25981694f4d115221cc095324a948b19694d49ba7206a8bb16e2d49aa525485b88d176354d10d11b233492966a89611822f4f5)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x2000000005e5d00b0080000000800000000000000000) :=
(br 167
(k 7 16 0x14927a4ac688bb1660b515259c339a24f47282d45c8a94bc9e96649c1b7184b115620c2396e25e698d70d0865344548e51a621c999760c69a2728a92a2a49ea31a2ac9992f1762cc34c9798512929a5d46ca723162a46c86096e4bd490d94ac2ba4acd5544f51363352d)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x8000020002200c000000000000000000000000000, 0x2000000005e5d00b0000000000800000000000000000) :=
(br 103
(k 0 0 0x0)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x20800020002200c000000000000000000000000000, 0x2008000005e5d08b0880000008800000000000000000) :=
(br 87
(k 5 13 0x13127a495772d6484d593512644c9382ec5ca522f416694a9a0ba4a4b5aa61b22e490a6a7a96f)
(k 7 16 0x4d4628cd025231a4e7a8f12420fc899763b96f2cc12925e7a8f11dc9b8af93717726ea694144c93035469aca7a95d1725054f09329e5bcb38c524e2e42ce4996f3d40ce4849e93129e4a5771724dc9a89a96726e5dca69533d4bb22c2525a8c504894f25e4d4948499753d4a90bb8da7298d12926a3946a8c512a5a8989cd4844947892f242505492ec87))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x20800020002200c000000000000000000000000000, 0x2008000005e5d08b0080000008800000000000000000) :=
(br 107
(k 2 2 0x22c57)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x20800020002200c000000000000000000000000000, 0x2008000005e5d08b0080000000800000000000000000) :=
(br 75
(k 4 5 0xb10af1ae9486988d26a44ce5)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x20800020002200c000000000000000000000000000, 0x2008000005e5d08b0000000000800000000000000000) :=
(br 103
(k 3 5 0x9493d2a24dd31)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0xa0000020002200c000000000000000000000000000, 0x8e208800005e5d08b0000000000800000000000000000) :=
(br 199
(k 6 11 0x1b45a9271ea0b73444a4d35c4344599852d62fa4f4b59692ca8e8f152452551032a523c4979270d796e958d765c14927a5945a5511e25b977474cf)
(k 7 15 0x252594a097705152d17a59478a3a3d4b315118a3246c8f109496534e61c629412dc978fe26e6797f1291ea35d6f4ac1ea9e93930e4dc958e52ca1ea1ea4748996e5ac439511ae9481ca949ea2f46792b4c469ae20b34f4989872565944ac5a94510e949410b72566b8d308716e4b527127256978a09295ad49))

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0xa0000020002200c000000000000000000000000000, 0x8a208800005e5d08b0000000000800000000000000000) :=
(br 174
(k 3 7 0x149294898d74a47a92d)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x800088a388800005e5d08b0000000000800000000000000000) :=
(br 178
(k 7 16 0x12934e3649c8294649394bc93a5613523a949252c24ac9b84ad1d24e4d52f2cc3954112b0729e23d495a6eb88b892f282bb844cf1282ae82562e8b74746c8c926e4d4928a12823c4b59cb07a93724e3652b12924a5996361d49)
(k 7 18 0x1351ca7892d0b3494648d92c2574354a69ea282364928f13964ad4918334e5dc0ae3645a96316e9a96123a524b32ba948789495e40908b72ee608a529a554b08f14746c85252b4d4b188ead64b53d4dc4d41a6b895d15e65c6c8bc9712ba599694a52f))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x800088a288800005e5d08b0000000000800000000000000000) :=
(br 168
(k 7 22 0x9b92f16931a5cc9c8f11692049bafa2dc6486c9650474788d749c3c53730295b0658d3505e9a108712f1b22e4578d72a46786c97ac1973192538979662ca1972da4dca74acb8b9658d9f12f5dc3c4a0929574a4865cd083d46c9315dcb31924d49ba5e908365352fa3445d9292ee4dc498c95fc0fe4c49e9134d56b)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x800008a288800005e5d08b0000000000800000000000000000) :=
(br 183
(k 6 10 0x5242ccb72561492cc9599e0b3524c51a61714747a8d724aa681ecd70d725c418418a52bc26e4a48d0fe69c62814a8e94e579663252f)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x8a288800005e5d08b0000000000800000000000000000) :=
(br 199
(k 7 15 0xe54a4929612624ac34494aa223a2fa4d4b99654acb31312ecae835c508a94a49a85b9ab122598529351222544a51d2ed49046a6a5748e95e1760d12ec7a9312ba3c469a4e2bc958d709493135c598af30e4b8a8aee978cf)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x8a208800005e5d08b0000000000800000000000000000) :=
(br 167
closed1_47
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0xa208800005e5d08b0000000000800000000000000000) :=
(br 179
(k 7 17 0x3445896e1a22645396924e3c56d2ee31447436478a923253502ee68a8a3645a9ea474578c688e976575490b58688b51b22ccbbb125d92b53d290514a79ea57492a523657901b29aa4e4752924a2f49586351d24aa485252926aa28a4a72b285d8c507934244cb18ce8c11ae2bd974a4c7ade0d12525a51d2ba4d4958d72de0911b29a82928e97649c6c8f153d6b24a5dc9baa2252544928948f54d4a292b1514dd4d0624a496b26a8ea7a54521)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0xa008800005e5d08b0000000000800000000000000000) :=
(br 169
(k 6 12 0x2563d4418d30c6cb8a292b1ea4c45f0f12624a4419211a62a45444192e6b8324a70f52f42de65c7b12e598d30bd20caf11d1ca5d987)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x2008800005e5d08b0000000000800000000000000000) :=
(br 175
(k 7 17 0xa68a69353d40599ea2e8c908e95234d312c2494af13524ab189a92b1664844d51307f3024ad532dc4947897d1924c44753506a91d4d5492ba4bd271712a649d775441ea3652b2c20d9525a70a4a7265d632ee44d6f052539474a08544d923a23a789131929a97759423a5dc7885da9e44cae86c8c922692aa212b4e49a89aa925156511d26a304bc96528a4e490a9ab38e5)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x2008000005e5d08b0000000000800000000000000000) :=
(br 159
closed1_45
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x20000020002200c000000000000000000000000000, 0x2008000005e5d00b0000000000800000000000000000) :=
(br 119
(k 4 9 0x9e96329e4dc93a922845e965)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x20002200c00000000a000000000000000000, 0x2028000005e5d00b0000000800800000000000000000) :=
(br 87
(k 5 11 0x182548b11a64a41824a45a8d319e9f9e24742c4948cf22c778b7)
(k 7 18 0x2ce4a45344c4909ea5047889ba3a4a57703448d1527a9411e22723d46a93f04e4d119a4d4f527e89a5e2f49b84c97713f4a4788ef26e3e84bd1314d1e23d4979372c4912cc0999de18c4591347459a6e394789292dc59c7a87aa6e4cc9f87794a3345495617326e22d1d16e6787893723a13d2525bd3f0c66993319e5ec2445e8b114a3343348e85f252698cf5dc3bd8b1311ea4d4948cf11d1ea9b93325e3b9131cc0ab33467a7e2dc87))

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x20002200c00000000a000000000000000000, 0x2028000005e5d00b0000000000800000000000000000) :=
(br 83
(k 6 14 0x1822f4578f111a4d469869ade33c3bc17a1cc57a5e69c788d326ab38cf4cc9896b0548d359c6796f166152544599311a6bb8588e64d537)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x20002200c000000802000000000000000000, 0x202028080005e5d00b0000000008800000000000000000) :=
(br 82
(k 4 10 0x1250779a6314b11328e8d928a3244cd31)
(k 7 19 0x2c4a485a8cf18a30459877112978ef06988d484588b7099abe2be34952364f514507aa5269cae8f111d19e2cc948c11929089791f2c4a90bd1922cc7891a34c3d4698329524a8364789314bc9e87892a1a64c8c94d4314699de22caf0c11ca27a3bd1d1e20c1192afa620729a6988ef19218a3c51d1e4910f11ea4846490e2ee23a515671216dc7789e86093518a0f54a40a94a51d4846c9351e2a48c927ab38ef4bc9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x20002200c000000802000000000000000000, 0x2028080005e5d00b0000000008800000000000000000) :=
(br 181
(k 0 0 0x0)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x20002200c000000802000000000000000000, 0x2028000005e5d00b0000000008800000000000000000) :=
(br 155
(k 5 13 0x548d33d4488a50e625e4d9511925052115f13623a60d9f4d459c0bd16660a7a2a467a3a3c549)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x20002200c000080002000000000000000000, 0x2028000005e5d00b0000000808880000000000000000) :=
(br 77
(k 5 10 0xc9262264cd1a211d4c4928af32e2855f1670c519e8ea6e0c52ce3949990219a32a9e26a594f5)
(k 7 18 0x59cafa6653c077394b293716a4853d0d32829982d93331467a3a25225247c4689516228a27a988d32c2348cd24619aa89a20fe2144b4692724c42c4c11a63354917a23a2f490935090a3a4d4b294959c91a6e29eaf9ea23a4d4998a124659429e4b4d1242588167544b1474929331424854911d23e4cc929120954cc628cf1ea4c8c909c85c5133d4678c92623954f242948fa121252778830ef17a1d9350bd2be7a8c923e578f1))

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x20002200c000000002000800000000000000, 0x82028080005e5d00b0000080808a80000000000000000) :=
(br 181
(k 4 8 0xd92a23354f0d667c898cf)
(k 7 16 0x9793f15127a4ccf11de1ea5549e9132a23bca08d30f525e544af96690834c979ea3c52925a1522c4668b32265449788992f1ca34c8d53c2664849b1226784a44f448b761293953353c90877857d211de448d116509793353caaaa244ca907a9223c45e8a91e425e688b10f22a489a525d85e85f242678a29a919a57c514af9ca3c4909660891512a4bb2f631477a468e83947a9292464f4628ef4fc1e24c4948c54fcb319e47525))

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x20002200c000000002000800000000000000, 0x82028000005e5d00b0000080808a80000000000000000) :=
(br 155
(k 7 16 0x2ca4cd5f3165ac57ca79a61bc978b59332be2f49a9654742269891d3c4242304a4939262534f529e9f85951d2a247cb309a92f3d4599130b34742caa4a9e4d834cf523a9288e8f115144c5946c9212be33c89ad6c189092d18a594ef)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x20002200c000000002000800000000000000, 0x2028000005e5d00b0000080808a80000000000000000) :=
(br 179
(k 7 17 0x4a9892ca354a49763342264853f2cc29254437a7e9486c84129249494a9a25224490889a3e978554ae94d29226caf8a519a2c4d11821774fc978b322657d2113f2be929ca2527882ec999a234d4f14f1ea4dcb295f14a2f4484488514979333449b1e2a893518a3121935553324a44c4855113329e4893718a5484853318a4a8949651125682a262d4926c8984bd491ca5dc7a897abe2f54f26e252485972ca2cad58f12cd1d)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x20002200c000000002000800000000000000, 0x2028000005e5d00b0000080808880000000000000000) :=
(br 69
(k 6 13 0x29e8e93f1e20a52265148f9763345995211328a1cd3f29e2cc6784a472a9e8e91a27e628af93f3bc29a8987f0be2ca44c9a921474096bb87f3d5370d916623a2cd972525ed67)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x20002200c000000002000000000000000000, 0x2028000005e5d00b0000080808880800000000000000) :=
(br 155
(k 7 18 0x1cb316378c50f526a13c3194f23a0999a28e8c91e244c92889a7e4d8bb92f12a14c5f19c47423a4cc9b3441d8bd0dc3f84d4a693f0ae4cc988c13d43f91d34c2a2485310b5a6a3151d2cc23a4d84f176324474378bd0ce1b82f91d2be4d4b39162cc9f95629225a48533166594629de23a4fccf)
(k 7 16 0x47c9e8cd113494af9330b892927e5acafa722662da4a49091f2669a976097aaa316a49514a4b515e13a20425e6c95e668bd11f12f4a492a9a7a8979e212f2cc5a87953c1769795f26a4ccc082e63d52f26a57c99891344778f13545e8af19a3151d))

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x20002200c000000002000000000000000000, 0x2028000005e5d00b0000080808880000000000000000) :=
(br 59
closed1_67
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x20002200c000000002000000000000000000, 0x2028000005e5d00b0000000808880000000000000000) :=
(br 91
closed1_63
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x20002200c000000002000000000000000000, 0x2028000005e5d00b0000000808800000000000000000) :=
(br 67
(k 7 17 0xf519a484558f122633c354668d30699ca3bc98a3a33c64a9e1ea3c56b07a872a5226248472a821e2558cd0a92bc2549099e24215e7897f121514d31253bd3f29e0c78f525a5045d96233d4f4743bcc18ab0a92ec3c55119291aee14d26a354f51e20af1627a8d518a3245d9131e297872a9e1ca3bc908911323c51d121135252728f14956701b95517634c5483b1ea588cf142324b7)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x20002200c000000002000000000000000000, 0x2028000005e5d00b0000000008800000000000000000) :=
(br 83
closed1_62
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x80000000020002200c000000008000000000000000000, 0x2028080005e5d00b00000a0042800000000000000000) :=
(br 153
(k 6 13 0x23a3bc2f4344778d32c4a50a49291a62e4d591f4bc7784a45a9525887a91d1de449022522f46f02e4f527a524a28f14bd35)
(k 7 19 0x908177555214bca69ea3c44ac1de608d323e3d4578b5152978d50b91a22bc5a81ac8f9724386ba42449130608d72a4528474a95f4688811a658a521de23a2d5290c117a34c5296b23e5883bcc117a34c7894e4d53d0949ea3bc1291aa3bc68a922f47891f2ee44d2f24a5ac4bc8e96b5148102bcf547c778de23e4853f12f4d551))

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x80000000020002200c000000008000000000000000000, 0x2028080005e5d00b00000a0002800000000000000000) :=
(br 78
(k 5 13 0x5a95127e949353d4b19130344f52e54519a0d11aa7a8954cc608ef)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x82028080005e5d00b00000a0842808000000000000000) :=
(br 68
(k 6 12 0x2a258c89a3e1e212f0ee58a3a4945e8f511d116394779634a4544a092925a47467ad62e86791d1de34c6b8de0d50e6588b917a1ae334589a61ae2c447c97a5a2544395633c81)
(k 7 15 0x1722f4a91a2b48a9a425ac9e81a45497a2e4910bd2825944d8a92542fe8f8a09294fcb5a5658c9985e8170ee4a41524d87314a578d312961c5ec9597d15eb79772668e88f85085689b22c3bc7281e2544747a9aa04cd2f474af1ca2f48f95211a2a41ac54a7e3bc8ead62e89e8f50af152948770be23a4d8d711d1de99814934d1d1e23952f4b4a5097a3a3d48f83d49b2a4728698a10ee968cf204b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x82028080005e5d00b00000a0842800000000000000000) :=
(br 63
(k 5 11 0x25e6cc43a5623a698cf2c654c8984bd6f0cf54c898f52c6c38d7)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x82028080005e5d00b00000a0802800000000000000000) :=
(br 78
(k 5 9 0xa125a47c5c91315e1623349a857972304f50b519e928ef)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x82028080005e5d00b00000a0002800000000000000000) :=
(br 83
(k 7 16 0x2ee0a88ab17a9093d1de609312521ea6982bca933c54c8f8f55ac5d02bd1d1de9791f1ea2d4728bd2941db1ae3b635c9ea3a5147298754d2f4d40731ae5e8608bd1422a4468ba34d210ef099a923bc8f8bd16a5483d52f16a2f52d25234c5c96218226c1ae5e8ce34c548f22a63bc8f92a33c81)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x2028080005e5d00b00000a0002800000000000000000) :=
(br 179
closed1_74
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x2028000005e5d00b00000a0002800000000000000000) :=
(br 155
(k 7 14 0x1670d31712fa67a925147786f13119e2ee47c7793d2952f1672d61bc9691f2fa49498a9a23a1494748f91326233d6b266a084accf1de44cb392f0cf5f49f96b282548505211e24c4a692516a3bc4fcb38ef4cc679022422625357d2ca5055116b1210a92d44d8b925e538679631fc9f8668cf27535)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x2028000005e5d00b0000020002800000000000000000) :=
(br 91
(k 6 13 0x19a22cb113a1210fe2c4f50cd2423c5532668f8cf16709b2265148b17a3bc6987796723e49498a9a14233c8fa822ac5049d0cf3964ac779674d537)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x20002200c000000008000000000000000000, 0x2028000005e5d00b0000000002800000000000000000) :=
(br 89
(k 6 12 0x13244c608953d4928cd0cd1ea19a3547a88d1522e8948b92043bc8e80f152204910ab11a1e41388b16e4d9621de2bc9592f0be4d447d6326e5383d42fa5e47c898b71134dc7f)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d08b008002200a880000000000000000) :=
(br 87
(k 6 11 0x1252265ac919211ae2544c4bd1350961bc53c9897635ca50951522f4b793216726a35d2104d4d917a5d8b52944e826ccd1122749905d24a22cb3927246534948a52c4f5)
(k 7 13 0x6f0ce59c5c89892926a528908bd15224e528a8a9214aa99ea06b4c4b78b90671aa4dd1329e49c2425d8990d60bb29a3b9627a85d8b139424e44cf13142ecb78d91621627292b1ae07a8d1364bd9625487a8f1485290f51214dca78f12621ea6b81e23d42a4a79311757d2c43785492b1ca484688cd294774cc9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d08b008002200a800000000000000000) :=
(br 67
(k 6 16 0x1352a2949131e24c44a92f16a548909351a618a524a79293c47293d2943d448d211a6394b114924264976226484988d31212c45a8b9132093935294d91a615c589ea578d7)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d08b008000200a800000000000000000) :=
(br 89
(k 7 14 0xf54a47295f132468579523144a4ba8b12261b23048997519a4bc0bb1dd292c4f5078a6a2c4a68bb2be92a4e2420c149cb106c8de9a890a9a05ea6a1aa948b13d4729764bd670f503b9b22527894a3942946c88125e5883326c5f46694f5bc484a791313d18a26cb796539537)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d00b008000200a800000000000000000) :=
(br 119
(k 3 5 0x20c4384ccc925221d25)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d00b000000200a800000000000000000) :=
(br 103
(k 5 11 0x9e8ae8364874bc5c9210909762cc9b951266aa81752f242579250874f531)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x800020002200c000000000000000000000000000, 0x2028000005e5d00b000000000a800000000000000000) :=
(br 85
(k 6 11 0x1314848f89892a4945d94f1251ae2a49096209124a938d74f424a4846b95222c578b11024383c49089b26a2753d252594e5)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x8200000020002200c000000000000000000000000000, 0x8002028800005e5d00b000000000a800000000000000000) :=
(br 179
(k 6 17 0x11d0a74e4788ab16e0f5484648d90378a526a34c668d9484a28ee2dcc995e1a129a515391e2b29131492726a4b69811e244d79057a3a1ea9789a8b744c23a9999a18f4749a913484494648c51b24cd455445954f)
(k 7 11 0x2662c4a689a8c14e4a0a3a0d92f23d48e8c49935452f4c4102988d91e23252505e91d0f52bc3d498b4e998c90aa92b2668e99e26a33c648d9544a2a422821fc66895aca1e24842ec6795e9988e8f13143c51304da42334588d314e0c544c588cd2de4ad971e2a88589393d4b7))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x8200000020002200c000000000000000000000000000, 0x2028800005e5d00b000000000a800000000000000000) :=
(br 187
(k 5 14 0x7a819a5295234c152908e514a34ca716e999134c4b994505b8f528a928609451aa44cbda62a88c9)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x80200000020002200c000000000000000000000000000, 0xa0a8800005e5d00b000000000a880000000000000000) :=
(br 59
(k 6 12 0x2423346c82f5210bb3446ca8a5c45893d06ca6a4f49513d304f50949ea0c117a2524f51d2bc688f14cc2182f489939252344628d5474bb060a42364948f129d2f)
(k 7 15 0x1822f4f523a17c2f4af09b3bc4584a51d12926a1025f49a8bd10a8e8f105291d2523d873096578c94bc0be9a8d32662bcb1a3e1a74844849493514a32472a5e3bc9288e9214f54505f54527a34cf51de4757729c106214688bd4743342bc9593513a44c598948b314e4ac588c127a459ea4cca4a3e3c4b7))

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x80200000020002200c000000000000000000000000000, 0xa0a8800005e5d00b000000000a800000000000000000) :=
(br 67
(k 6 16 0x6a8cd1ae3bc648d907291f1ea538e609547c538b71393bc728c92ac3c497a420728f52e4a71ae2c4908cd15e364648f61b218a729491e24583c4a71de6987292f26c27a7a9632ea2dc6a8c52923c447490a5e34cbb)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x80200000020002200c000000000000000000000000000, 0xa028800005e5d00b000000000a800000000000000000) :=
(br 167
(k 6 14 0x5296b16e524cb96f2ca5b46b93d26628a5a416234c7710e394bb2de35c999ea3bc4a49e96116d3d4788bd0ef5cc4a4cb9615942da9e92f272694b2a9221d1d)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x8000200000020002200c000000000000000000000000000, 0x8a028800005e5d00b000000000a800000000000000000) :=
(br 144
(k 5 10 0xb78b78949ea1f4b714134c5494d1291b25b4968e5192a28548cd29a33c6490e2624cd51)
(k 7 18 0x11d22607e1ea394570b62d2598928891ea418252588d3306364f52ea3c47794e8f82aa4b4558ef4a53d13d4c44b44a49ea3aa089491d282a2828457936334548bd2ea998998f51e26ba9e14127a2dd1315e19a152515290d9131344494bd544f51de23a35c7a9310549451b2598d315e2f42dc529e28f844d691224f46c894a8a5d8b88b1145474cf2ea3343643c4d12ea4a5330a93bd4f1dc0f52ec5045393119a3d51f39487))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000020002200c000080000000000000000000000, 0x80808a028800005e5d00b000000080a880000000000000000) :=
(br 144
(k 5 11 0x9a9132de0d11722a53527a2d4448b98b92ea252dba8a7a8cd0948c91fce5)
(k 7 18 0x9ea2626a2a4558d313d4c4344988cd36e2d49eaa227a3354513d254f50f50d71721692724a46293625aa48d712d2bd1d1491ae7a87aaea588428bd058a524b45e9313d4648f10f1262324af1ae9e85244c52d2ca8e99a1295ec5151f0949ea2f4788af2ec4d8688bd33c5b45d8cf0c620c3d4b291f1e233cb31525047f44d4f07717a334598d715620c628b912d19a35c418c55bcef0788b11ca1e2b887f1563346494547d25))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0x80808a028800005e5d00b000000080a880000000000000000) :=
(br 91
closed1_95
(k 6 13 0x4ac5e8c91e21e255825a7a91d4cc9b0514c43d457a520a495e26c95a665bc3d53d252a7829e9c97220c9789b26260cef1290998d312a58a3a3c4365452629087f0558ae1fc8b))

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0x80808a028800005e5d00b000000000a880000000000000000) :=
(br 83
(k 7 20 0x4742a4528cbafa4d49c8a48ab17a2ecd38cf26a4e49e92913932e35c5a8851222645794a8e8cb9ca26a5eca893d3c45cccb8778a92e66b8678bd1a617635c4195257a6212914a4097d26a0d748469ca94744acf10af14a3d4409a71ae988ef26c64a5e0d317622cf52823c43c49119e0bb17a7a8e503c8993944a8b134c628ef19e3989793d16b3d46495e8f87a834c549ea2bc7889099ecf8c919f2ddb7)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0x80808a028800005e5d00b000000000a800000000000000000) :=
(br 67
(k 7 17 0x2423c59f0f119e2ad972561353d41aa7a9411653c59f29c13c908571391b23c42a458a624f42a4d71362bc4ac4747a8ee2d255472ae623a3d4d715e4f59719253a5e1ea3344b4c28c94f4898d753c4f47a91f05d88114a47d2f16e53c6b8e518a7887a8d718a53cd91920d919a3251f36e35d212543149c98f2e653c968af16e7783d59f0e51ea2bcb18cf65c7782c4a08c567c788ef29d25)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0x808a028800005e5d00b000000000a800000000000000000) :=
(br 195
(k 7 13 0x28a98aca6bc5f4508ee1524843d4b28c962428ab2a6a3bc6a4be8ef67c9b06298926a3647894e0d94c4729292424ad9f2261491cab29292ec252629de43855834ce532e5d88e99e3bc6487a878a261ea44d652dc15cd753c252c19212264bd6f)
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0x8a028800005e5d00b000000000a800000000000000000) :=
(br 187
closed1_94
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000020002200c000000000000000000000000000, 0xa028800005e5d00b000000000a800000000000000000) :=
(br 179
closed1_93
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x90000020002200c000000000000000000000000000, 0x2228800005e5d08b008000000a800000000000000000) :=
(br 143
(k 4 10 0x5799b10261cb58a525e59c488b9)
(k 7 14 0x25a4c44a4a69231a64dcf5059a3a4c4a888b1ea57c4a44b53d2ea544af8b09630d14f4b2848cb11562f551475270f52ea47423a4a4f51e228452a7a11d4f4a29332ea4d96e0a54a4628c90b916e3d48e9524382dc394871667a93d25e28a14534494a7a139244b68bd544b2969475672ec4e4969292ce2fa6246281a23958d3625b8d72564cccda52d388e92d29a4dc5ec335ac4f48e81717b25a27a8e92b3365b9375056f))

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x886238820005e5d08b008000000a800000000000000000) :=
(br 63
(k 7 18 0x2523144b4948c52c46a82524f4969ea284b10f23c44a8872265b83d48e96e4bcd31b22a24a4d712b1662dc4bd8f2ac39495941089b2e34c938c29131565c54d10e7a92f47c3d4898b307a8a12dc9b83d4b7166364d15c4bb)
(k 7 15 0x4b434d294bc9b9412ea33424e2dd294e45949491f25a9e89d09c82c55118a4a56b174408c9045962314b709c9293d4a08b6a5e8fa5609196e5349c9373d48e83b92319a4e49baa20f12dca89311aa4dd3d1291a626c2c44d84753d5142d8b519a5b87aa6e728cb9374ac2ec8f85ba56438a892935d711712560833d45e96e21c6b8af1561ea25616e49c699ea2bd2947d7b))

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x886238800005e5d08b008000000a800000000000000000) :=
(br 153
(k 5 12 0x474772f64d8ab0c28b12725ec668c5474b71712569492f15e16e4a4d7)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x86238800005e5d08b008000000a800000000000000000) :=
(br 183
(k 5 8 0xb89ca4aca087889517a3342c4948cd0cd4b4e50a0a3a9596e2824a4d7)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x82238800005e5d08b008000000a800000000000000000) :=
(br 174
(k 5 10 0x29a999652a24f45e96914d246968b91232be4cca6844d1f2562bd2925a35cf1)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x2238800005e5d08b008000000a800000000000000000) :=
(br 179
(k 6 15 0x25e364a693d1ae4ac579812ca4cc1452de1cc3d94d44cd12562c42cce298f2fa3946a8871a6978af26635cf50394f54a43d45d8852ca5bd5118a0bb26668a722bd1d)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x2228800005e5d08b008000000a800000000000000000) :=
(br 164
closed1_102
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x2228800005e5d00b008000000a800000000000000000) :=
(br 119
(k 6 13 0x969334a4b98571a22f41ae4e49b9624f5491332524f4cc97b31e5253113d2a22d4489331a6594628a517a17a3449694926e989760b14a49888710a35c7f)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x80000020002200c000000000000000000000000000, 0x2228800005e5d00b000000000a800000000000000000) :=
(br 103
(k 6 12 0x9885e8b316e2bc9ea925c45c92b0428bd26e3c49492f4acc38b49452724dc669232a24f549094a562f47895e5dd1d)
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x20020002200c000000000000000000000000000, 0x822a8800005e5d00b000000000a800000000000000000) :=
(br 175
(k 7 16 0x9895d2565446c8f1242504649362ac504121544f51de136364d39374c4a09620bd4744889b1b21627a92a242bd94529c24a3c56517a5b82951d26a254c98555bb69c484cb96e578474728f51a2514a095d5eccb97f26ebb92f)
(k 7 15 0x34e3342826151d3bcd18cb93747c23a58d552ba5242563bc728a09233343bca09655c4b1aaa574a4a6e47c0b9474ef11d5ec47d8f5356f15123a5345b85b91d0f12623654d1dc8f9412f6bb84745252129c678b693d32e5dc8faf663d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x20020002200c000000000000000000000000000, 0x22a8800005e5d00b000000000a800000000000000000) :=
(br 179
(k 7 15 0x1255149088f87aad2325512524ac26a25234c9a8d55f49e9393d478a9205e8d527a4e4a284a59528a55a5e7a8f102f5512d2c18ef3025f47892947425e8e9491e23648fae223a47c77925595551252422a24e51d0c19ea0bd3d4af28a64d2f1e25dd5f1692ca51537)
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x20002200c200000000000000000000000000, 0x22a8820005e5d00b008000000a800000000000000000) :=
(br 175
(k 4 10 0x8e82925892f49cbb8b71252621fcf1544728f5)
(k 7 15 0x474579312ca3d43d4a716e11d26c5949891f131535a305b92b32e6dcbb92d4f56b4dcbd8578294409514749694e2ec29295a6e0788d117a9ea3ab58689de4956f0f108f8af2d61ea35d3d1de948cd093a523149ea6a495550c69212f63bc8fa5231492a921a24941827a92f5a4bd84a4f55b44892103d52f4a5775345ec1aa9a92929a304f55442429486aaa20e2b294d12f4f425e9485d8a7484928bd2ca728c151567))

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x80020002200c000000000000000000000000000, 0x23a8820005e5d00b028000280a800000000000000000) :=
(br 91
(k 6 13 0x2924ac9a8c92821ea2cc7883c54113559c8b0fe5bc3c56347c3d4a096523e1769a8575212841a22c51d242a49251923c496a7a23a2cc13a2c4f51e223a1ea304908651925d8f118aa489a9411665092d4f49b)
(k 7 15 0x1922f49a83269a96322c97a3e1353d49796724ab28ef23a1271aa4bc969622426483c48e8b10ae3d4770ce5e8364f52ee4bc8e94a9e86151d25a4d4a08899452921724e4b7a824bca6a3e2424745e9411320b79623bc628994749a91f1e2a492d4f444cd92cc2a4458648c523a484588d6192314458fe18a33464a6a3bcd7))

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x80020002200c000000000000000000000000000, 0x23a8820005e5d00b028000080a800000000000000000) :=
(br 85
(k 6 12 0x9786c92f524b795f2ca4e44d49c91f5345dcb1a464c4242588c12ca2f4969ca1a22922f49114a0571aea48bd2c51d)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x80020002200c000000000000000000000000000, 0x23a8820005e5d00b028000000a800000000000000000) :=
(br 83
(k 7 17 0x17a5148f8c9246314928555211e25245d4b3aca494bca6a1ea2cc9596724aa68989211ae315411494745346c9391ea484475552c624aae8694c492716648c5e921304508d91923c5490c517a3946a8c923a9a897a8a4b53d)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x80020002200c000000000000000000000000000, 0x22a8820005e5d00b028000000a800000000000000000) :=
(br 168
(k 5 12 0x2f4898898fe2dcb48b50ab1aa0b129c558d127a3557d2ce2625f54d0b915274cb28e99651526ca6a7a8ef)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x8000000020002200c000000000000000000000000000, 0x22a88a0005e5d00f028000000a800000000000000000) :=
(br 178
(k 6 13 0x23a2dd3124a5042627a92518a4743646288e9e2a8945192505350c55742ec9a95116e4c41624c4609b22dc5d9ea24e7882ed3523a32478acea48ef)
(k 7 20 0x2e224a12f29c68849d3559d4924217b4d5553d4b792b029a7a8af24a3c4a09392c46493518a958ef07aa5e599630c51ea3347889888e925524b12261312c55d49c4845799717a2922ecf51e244cb71211e251414d2c4f54bca09275dc17b3646a8c918a3c53512523a9c89085d9ea3c54912f1b25345b8c918a4954559d51))

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x8000000020002200c000000000000000000000000000, 0x22a88a0005e5d00b028000000a800000000000000000) :=
(br 114
(k 0 0 0x0)
closed1_118)

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x80010000020002200c000000000000000000000000000, 0x2a2e88a0005e5d00b028000000a800000000000000000) :=
(br 151
(k 7 18 0x16f14e4d40ab5f4c7982354ae8e51a232429cb34a41321565bc598a72c4811924d5510588432ac598908a929c609b21454a45e9353148f8514b79391821a23b85590a5a49095117a8e97617a294264529354742ac628bd2ec6491f2bc344f1)
(k 7 13 0x539b2314788e523e9a87a8a11e23947791f0e52a21ae354f52ba47c789624f52905895616e1ea4947791d21ca289529c8f847d9b3165cd8f0cd8a530e32477a524948e98f60d6508e8d51829484d4d8b1e49494a7a23a364951b1252378488b10d51226f4b4a3a254728c921cbb))

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x80000000020002200c000000000000000000000000000, 0x2a2e88a0005e5d00b028000000a800000000000000000) :=
(br 164
closed1_120
(k 7 19 0x78835c25e529891765945b8d71aa7aa520689ea0d512a78b36938ef25e0af5b5214d48e84c85dd270939ea475692de5746ba524e4779214f55512b1ea4948e81162cc689ea4a44c8c917a44cd90af1762f46a91d1924889496a1762449591f2264bd692429a84892b25e132325352429e84a52710a77aa2068ada3bc5d8af4a45e8d518a49c9291d1214f42fa7aaba5844a464aca25223e9a89aad62ec5b96518224e3451d192a889a8bb36545))

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x80000000020002200c000000000000000000000000000, 0x2a2a88a0005e5d00b028000000a800000000000000000) :=
(br 166
(k 7 21 0x17b15e35d2b1de9491f11f484b989091f5c44848fad21eabe8c903545bb162bcf52ba35c4bd211de475391271de1ea38e5bc6aad235c77a524853d0f11de49c628d91214f561090a7a4e46c91f1ea097b167a92123a68aaa4941ca3d52923e364628c91e21b23c4bd8ef2ba27a8e8b4a4a47d2752423e314a8a5e49c344f524a3246ca8a1b20d92d27a8f11aa938ef25e514908789912c2514a89215ed35)
closed1_121)

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x80000000020002200c000000000000000000000000000, 0xa2a88a0005e5d00b028000000a800000000000000000) :=
(br 177
(k 7 20 0x23e23a23a4395d4a42bc2925f4528a71022ccb52f65a48f93510e9492523aa68c78344649293544a57d534d29852e65753d06245e8d54d4948b116e7a8b4a3a26a3d44d45e96e5aaa226a0f5394a68d14a48eaaa1e239577)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x20000000820002200c000000000000000000000000000, 0x8e2a88a8005e5d00b028000000e880000000000000000) :=
(br 164
(k 7 16 0x8e84e18f09c6b9023bd8314e47cba8728d11de5d48f94a32416a949312ea47c9291d2dc1e2475a75044746c8f124a4d4b297323e24a3658518323e6a83f8c10d12522dd1d1565d86aa5a282394968928f50ee3546081198f2ac6b87795ec1857b7e25a4d49291d2dc63c219e2d38a74f43d48e8d915e47ccd)
(k 7 16 0x948f11de1e2344729852ee4b48e8ef4f447ccd2ea1ca5888e8f10d91de4c4b48de5ec588728ef0729e24e4779311ea9e8b11251b2bdb1e17b395870ef5dc3948e9611b266a9a27a554474788cd5ec899295041e23d46697f2262dd352ee2c551))

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x20000000820002200c000000000000000000000000000, 0x8a2a88a8005e5d00b028000000e880000000000000000) :=
(br 174
(k 3 6 0x2924e5233d4a0929)
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x20000000820002200c000000000000000000000000000, 0x8a2a88a8005e5d00b028000000e800000000000000000) :=
(br 67
(k 4 11 0x778524899352a47798a3645b8c9072a4a6695d)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x20000000820002200c000000000000000000000000000, 0x8a2a88a8005e5d00b028000000a800000000000000000) :=
(br 74
(k 5 14 0xf14d43954d0504608a747496a7a5d47886c99a4c48fa923bc4f55d)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x20000000020002200c000000000000000000000000000, 0x8a2a88a8005e5d00b028000000a800000000000000000) :=
(br 147
closed1_127
(k 1 1 0xa7))

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x20002200c000000000000000000000000000, 0x8a2a88a8005e5d00b028000000a800000000000000000) :=
(br 177
closed1_128
(k 7 18 0xd90d514e788e5192cba621fc8e98518a4b427a9a91d3344e4a288eaca5749513d0b4a824f47a9654749896224e1ea9089399f10e314908e62dc4c44392904e54d49c4392916210ecf9210ba99f49d513d4ab0534f549cb31cb0bd3d45992924267caf47c18a8e8d75bc23a9398726a5157f))

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x20002200c000000000000000000000000000, 0x8a2a88a0005e5d00b028000000a800000000000000000) :=
(br 151
(k 6 15 0x9482c4528af4851d13a3147882b46f18c4183b0428f51568e8d51762f47285798a090a3a2cc78a925048112112918a3c54911d4e48f93d2945752319253913)
closed1_129)

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x20002200c000000000000000000000000000, 0xa2a88a0005e5d00b028000000a800000000000000000) :=
(br 179
closed1_123
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x20002200c000000000000000000000000000, 0x22a88a0005e5d00b028000000a800000000000000000) :=
(br 175
closed1_119
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x20002200c000000000000000000000000000, 0x5e5d00b0000000000000000000000000000) :=
(br 173
closed1_12
(br 71
closed1_29
(br 163
closed1_41
(br 165
closed1_57
(br 73
(br 75
closed1_59
closed1_72)
(br 75
closed1_82
(br 159
closed1_88
(br 169
(br 175
closed1_90
closed1_101)
(br 167
closed1_110
(br 153
closed1_112
(br 103
(k 7 18 0x9aa6e17957d2f242554a69291372eea88870a49b2b193d25612117a2dcbe92329a505370ce1634dd3d2522eea889c9295940a0a6eb793d484b19292141dcb296f1361210d13424d8731162dcbeade59498a6ea4814a2dd2125a58d4929a256a09231391e2b284bc9092d2e6cb9772c6a889ba7a14a9494e21d1d)
(br 105
closed1_113
(br 155
closed1_117
closed1_132)))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0xa8a000001c5d00b1000000001000000000000000000) :=
(br 170
(k 6 12 0x14947c8d93d2661ae2f481149133564b121613f2f44a89f1ae224598bb8d75cc9ea761674ecac815e3b93d2f460a7e4c929)
(k 7 16 0x2462262765c96e29ca289dab22424ed3309d8b5172589ae42c2924f8810ee2d2524af0f22644ccce9752da4ecb926246d350b90b29494ecb11aa14e52498a8256425cc28b94d51f058ab261c4ec2f50b0e2898d51132825d4ac93527a4844d4b935d3f02f49095f2d6898698c52be9da8242c4852911f52458c9da6a22647c9d8505212a242c949332b55913f4f41664845c88947c998d72be24a9d93d2165ac9493551567))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0xa88000001c5d00b1000000001000000000000000000) :=
(br 161
(k 4 9 0x42c9a93d276b38162558d72e4948bb15e44d3f)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0x888000001c5d00b1000000001000000000000000000) :=
(br 169
(k 6 11 0x3b8b95f4858a72365044ed352660908b95dd7d2d64d42b45b89092d5dcc29335644ec999492825449aace8f84f8b90de69d3f)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0x88000001c5d00b1000000001000000000000000000) :=
(br 171
(k 6 14 0x2829092d27a4fcb19491ca4cc988909314d48585190b16e3045988918a2fa9e8d51ae4d53b0be97a2646b8d51125242e44c9674d545)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0x80000001c5d00b1000000001000000000000000000) :=
(br 163
(k 4 11 0x5252323e4fc4cab24d4608314d35146b93d)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0x80000001c5d00b1000000000000000000000000000) :=
(br 72
(k 7 19 0x14355c4b90b2be5e89f08f97a35485ace12e42d5914e15730e59c5c9592f4538d528a9a86a9352d428c5849e8771d4568919592c44f4934842764cd3513b4fcd713517a3949094926240844c2c45915a1243c97a2249503c9214d44ec2993d0ee6287f2cc59c5394928a2244c489ab22e4bb08f9352f42b25ea6235d47)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x2000000004002300c000000000000000000000000000, 0x1c5d00b1000000000000000000000000000) :=
(br 167
(k 6 13 0x5788d97a4cc28c5a9351355141463149f22619cb90fe5b84eca312a6b84ec9f4fc5982e5232265749f82e49893328c9ea6a42c2ba42c770f64d53b1aeab80a31665e91e19cb923635d47)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x106010000001c5d00b1800000000100000000000000000) :=
(br 159
(k 5 13 0x44c9889b2ce4f4438439724d40e25789b1823545885798a42c8983989b2ec21cb911316226c9d8bb2cd59)
(k 7 17 0x17315a5e8b126221c89833c28cb94d48993b17f31666cb78b7ac25f4c089a9752d6c2a5623a49c21ce5256256a19130daad6584baa625dd7b09511d2ca354a19332169a82dc5d8ee49c4388e90b0c515e2dc5db6ae19ca2265986a9871ca304899021ca56899a76c781722bc899822826293b2567288726a26aa88cf13b61d6704d4512de8e8b6a7644d7156449c10a4b5591724c54114148c564a0aee4ecb882ac8347579))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x106010000001c5d00b1800000000000000000000000000) :=
(br 68
(k 0 0 0x0)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x6010000001c5d00b1800000000000000000000000000) :=
(br 180
(k 4 5 0x4cc4f4bd2864c45ac5898111d5552b)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x2010000001c5d00b1800000000000000000000000000) :=
(br 174
(k 5 10 0x17913522642c4f46a9134ec4f56f172ac8355595c411f276aca6a98969)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x2000000001c5d00b1800000000000000000000000000) :=
(br 164
(k 5 11 0x1aa9a9232ee5ac9f95d0b318240931123026b069390b27ea0971)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x880000004002300c000000000000000000000000000, 0x2000000001c5d00b1000000000000000000000000000) :=
(br 107
(k 1 1 0x13f)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x800200004002300c000000000000000000000000000, 0x2488800001c5d00b1000000000000000000000000000) :=
(br 89
(k 5 8 0x19e2de49d2b09b1aa5689092b19eb386a9690c896e49c5b09310d3d09716e51963)
(k 7 18 0x19154490a563029e81aa42d2b4f472921564bc84ad691720dd6d18b19eb585ea2616b4ac729795c42f29e85e89b18a674ba8c11ae3552b1591aac7aba13d2566789e96ea984d4a2a564f416e5f53d5e42a6354859410f29e921352ac82d2c08794f493141256b58908bd44d6705e94626c608cf20417a518af16e24c4c85045897a54c6090b5646a95a2420af126388b72f44d4d70ad2e4728d512b30531))

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x259ea00001c5d00b1000000000000000000000000000) :=
(br 152
(k 6 13 0x6a8ad2424cc728c14748984cc9a92b69c4d57b1335945651354c9382dc6089395316499ab2a08564518735049597227a28c4f4bd0bd0acaa66092a44c99)
(k 7 15 0x1591d316a12d2c6aca3e9a9792428e91309aad25e45c8ad0991725e45992d1aa938891751825e4908b95641725e9212ce49d135046b86a8b19611ca30499127226354b185789d226394995a412221ce525a47c8985e91354cae84a8b54d40992ba6096319e4d92d23e598729672ba0cf0c45695d2d4c895eac88913535d3d))

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x259ca00001c5d00b1000000000000000000000000000) :=
(br 161
(k 7 16 0x9a4c4898b12f44f4a091220412e24c958b12f44486d27a59c7905897a25444aca3542f53512b26a2e444d4113d226988d526425644c951ca2f4b1927216b485b97d27a17a5f4b18c126a27858c6096a216c8ace19e48c4392726235c59c9a8a12bd2b1872ba1b44082bd356443949aaf617a394ad63c2f49a9212ea39485aa605c98272913185574cb95359559)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2598a00001c5d00b1000000000000000000000000000) :=
(br 162
(k 5 10 0x2a64d4b392b0931aa1a45649e9132645c9821351725d96b21650c91ac62244acb58b722635d21)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2588a00001c5d00b1000000000000000000000000000) :=
(br 164
(k 7 15 0x4d4678790bd8578a74d45b9ad49cbd2421632a6c08cf25a304b5a823542f418a29cbd1023044d8d549cb30b117a15916259c5ba8211a9a889604e50bd2ec18726a2a64cd8135a5acbd5644694118235cb912b1aa23e49cc69792666445bab248531)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2488a00001c5d00b1000000000000000000000000000) :=
(br 168
(k 7 18 0xb918abd9912ca4d42bc2c45a93d11d1562e4c3ab2a18a98a31ca2dc93a6227a44c5da8a15e3945c92750428a2aca327a9a97a22660c5893d0bb18a24c4d4728d51323e8b913619e1fc55a562c5592cc394264aca6a5042b29a8e56145d91311354ca1ad20d522621c991621e57105192b1624d5591911ca4d9691131cc438d720428cac8b08870f22e4c3a564f4b88c116550c49d411ae23e21c9e97951489ace224172598e526235d49)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2488800001c5d00b1000000000000000000000000000) :=
(br 157
closed2_13
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2088800001c5d00b1000000000000000000000000000) :=
(br 170
(k 6 13 0x102bc8255894ad1d0e5504504b30999892e5672ba242b4899ae216b5054905897d2822cda927a5a433d1d4ec13b2f4b92da4c565)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2088000001c5d00b1000000000000000000000000000) :=
(br 159
(k 7 16 0x5d93b07113633c6a8ab264a28d724209918a42c9d97a2246a8d75e40d2504898ad2d62c49197a26c5d8871ae5c82044c9361762d45899e23e4f4bd0bd1364d4b390b50c26a5e97226a6a8d70af26a26a44c858ee35c9dabe13527a4aca184712e5e8d7216a889e98aac8a0959216394988d552435433c608d516226c9926a13d4c49d89a89726c4ec8998a26a4ed5f05e8c522624c7712e2c551564a48234af10625c5889b2e4b3)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x800000004002300c000000000000000000000000000, 0x2080000001c5d00b1000000000000000000000000000) :=
(br 163
(k 6 14 0x62a92504608958e507280b0de28c912f46a86289d14e2e4968d52cc60a4e15f2864cc939221465ca6214624c9f8988b92aa58c569669d89ea8a256304d7)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x4002300c000010001000000000000000000, 0x2800000001c5d00b1000004052410000000000000000) :=
(br 163
(k 5 11 0x5597a47c08f0fa2e4bd2ac092174c4ab21f4b315916c5653b146938d7)
(k 7 21 0xc55d47286a1245507d042394af1aa1669f81dcd52fa2e43954114e2cc5e84cc908e527eac9891724ec518b315e29d270fe15e5246a8e517aa1a460632162ec6297a0a72e42c8691aa1562ec6796708e21c5c84794eac9160368ee1ed590fa5989629250c6a87f4945248f81642497a938bb1ae2e8a994323e1735249ea9e1fc474b312718a2f44743948c49c438b912e5ac49c4b96623e7289649435c928ba3c82922e49f12a48472a4617489))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x4002300c000010001000000000000000000, 0x2800000001c5d00b1000004050410000000000000000) :=
(br 73
(k 3 6 0x47d1323a484a48d7)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000114050510400000000000000) :=
(br 60
(k 6 13 0x9a89327c938c50508951dca48872ec6b859c4b9272f4af0858c509549ca38972f4438af12635ca314e11323a51c4b9272f4b3)
(k 7 16 0x6a833cbd12ca08e518a11f4f4598952429a85e8ab1bc49833cbd51c10e5a814223c4fa7a9a8a3095146628254b89892c26295e19e28d31126484bd5240974d444cc513d24cbd0c529c518ab0bd19e4843492b27626c898c52d42ac3149889a99e2acbd4fc13e33c8e91314624cbd14e2ac8b0378952ce33c2e89312e18a3497a2845395eac8958b535c12a4c48997a21c5382548597a3551d0bd51cbb))

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000114050410400000000000000) :=
(br 68
(k 1 1 0x11d)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000014050410400000000000000) :=
(br 92
(k 4 9 0x42c62ac221428d2b07a14ca38ab)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000014050410000000000000000) :=
(br 58
(k 6 14 0xbd19e354458e528207112728e25c8f15e5e88b04b15e284e51aeac8950cf2561944d8ab0a60a110e4f9ae5c82f45d94226c9391f12e28c53823cbd142254af1ae3c889)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000004050410000000000000000) :=
(br 88
closed2_24
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000004050400000000000000000) :=
(br 64
(k 6 13 0x1625e94117633c2f4d52621aa4845d8598772f4355311310a46902ed4916a24c8993e2f4678a3164354136588a3242a4a4a2824745e8a315618a2d48e96642812a5197a31453849c2e97a598d719e4c479)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000000050400000000000000000) :=
(br 86
(k 5 14 0x1270c62ec564770ab25c378af1265e8d716a04a8f22acbd16a408858793941e4b3)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000000050000000000000000000) :=
(br 70
(k 6 16 0x354c519e2ec2bca08e526a1246a8589712f45d8cf1641615048e92b2f25e8bb29221c6b9350532925152109aa4251c5999e5c85797915a35489851cbd1aa298d70fe3c849c678a295e35c5da7a48469)
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000000010000000000000000000) :=
(br 78
(k 4 6 0x3948f8a12e4494388d51a427c89)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x4002300c000000001000000000000000000, 0x2800000001c5d00b1000000000000000000000000000) :=
(br 76
(k 6 15 0x7c579624d48586714610b162128f226a42c932f44d8234b314626c568ab12624e5788722c2f453833d2b17a44c6b0d54c42ac5992e4f8358b519e26c3f8ab13e408b890b14624ce5)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x2a1e200001c5d00b1000000001000000000000000000) :=
(br 154
(k 7 13 0x7f069972264b715e23e2ec5790e17a35c2f44c8d323e578b90b91324a46a8bb2aca30991ae9e8349332822f42e4508b89464f44391f1aeac92915eb382e46b94619e474409291aa264872d42f449c264af26623a264b51362ea6bab267495)
(k 7 14 0x5e8af12928c48c95167216ac85e8b114247d330a1216304628bd4f42f69391d23e28c4d8af10e898a09912264f52d08f92d47494a5617f17a8584b4c12562e5330811622f4b991b16625424e91a7a5a8938871ae4a5414fc17abd90b0c10fe275270e561c2e4d70e52542f4811592dd310ca95f2a2ac815e4ad594fd292164c44c49ead22e55d))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x281e200001c5d00b1000000001000000000000000000) :=
(br 169
(k 6 11 0x774fc9593326a27e4cc4ccb712d61c598c3a6a4ad5911f2161722bc4390b2dc3f9874c464ccc97916a4cc474898af17a224b74f42f49a8999724a45796928244d67)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x281a200001c5d00b1000000001000000000000000000) :=
(br 162
(k 5 11 0xb92d2112474678bb24e2dc9a828d2b2462cc89a52578438cf12a2645187f112b288e95326a2251f)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x2818200001c5d00b1000000001000000000000000000) :=
(br 161
(k 5 9 0xb922615e938968bd15e5b8b3aba35c44c96aa60af12ac092d21c2545e92915e4b535)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x2818000001c5d00b1000000001000000000000000000) :=
(br 157
(k 7 15 0x4a4b892b2ce2b24a55d0395592262ccb7aa64ac50d670b7b262b48fabab48679672a25bc8588f1362ccbb8b72d42c44a96935c22626c871ae9f8304db8b12ee4fc6b9361ecbf9674cc2e442c9984ab2617259d6f394958409ae1675645c8d74d4a3)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x80000004002300c000000000000000000000000000, 0x2808000001c5d00b1000000001000000000000000000) :=
(br 164
(k 7 17 0x1665b92930e49c6b835d230c0ab257cc796526a2d4a2a4e1754d50b5cc0999622555927caf8b70d5182bf85b90e46c3065fcb59672de5049f26a28c558b735c5e90204acd710e57c9a91f21633d592ce40a761ae3045b9751ca5445c8bd2ca5ecaf90b2c2ae830e2149a8871462549b15e2f5591ae2e531)
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x4002300c000000200000000000000000000, 0x2888000001c5d00b1000202001000000000000000000) :=
(br 175
(k 7 15 0xc517a474538b92264c42f43989b4842b22e4bd1135055d07f49c6a89d95d0b126c858b928a4c4408d55242e4698811621dc998a11266b84ec4d8d51ae9e85e92315e2e498a924cd3509d8d52aa4f43cab20af2f45a93222424e4d4c51a64c45ea922e52b)
(k 7 16 0x3546284ed592da13b314a48d50457105048e95e5e92a1591dc449210ae4acd313b226264449491f49985e97218a2346a899112a287f05e9331422b28face4ec5146b89d90b56434c6b9024cd2b14505996115e2ce45a8a4cc5159d4ac9893d4d4b18598b716a2f4674b90b517a4089d92b2c5490fe16e2d42643151f0ae4ec5395e11d5644c8771f48989b25527))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x4002300c000000200000000000000000000, 0x2888000001c5d00b1000200001000000000000000000) :=
(br 85
(k 4 11 0x1352924cca2a564f4bd05e25c5b889)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x4002300c000000200000000000000000000, 0x2888000001c5d00b1000000001000000000000000000) :=
(br 93
(k 4 8 0x17a44c2b8c516e21c4d8b9)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x4002300c000000010000000000000000000, 0x2888040001c5d00b1000000205400000000000000000) :=
(br 89
(k 5 9 0xc116a11c5787149c5b82c52b23644ca98b71ca49c9b)
(k 7 14 0x579a62dc5c9131133944386988722c4087f19d0d214e2bcbd156396204c1050af64cc7f2a20ab11634c4da3a4ec564af0aa933474be885a762664ec270f64fa569384c4b922649c33c6d0b94cc33c5c92917a5a8284b517a4086782e4870ee2b45e92716c8b0872262bc44c935153f02bcb12263043f9ca35444c5794517248c44d274fc3048985d1332624f53f5645384f8cf1ac284918af0af17a9ea5613644c5b8af1e55f))

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x4002300c000000010000000000000000000, 0x2888040001c5d00b1000000201400000000000000000) :=
(br 74
(k 5 12 0x27e2dc7295e21c448728af1f41335643e91d112729311a633c9b0bd0b533c538b12469585b8e517a2b4b3)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x4002300c000000010000000000000000000, 0x2888000001c5d00b1000000201400000000000000000) :=
(br 154
(k 5 7 0xb310e28a578b505e8ee2d43292a1662bc5b8d326c394b9)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x4002300c000000010000000000000000000, 0x2888000001c5d00b1000000201000000000000000000) :=
(br 70
(k 6 11 0x2268f92709489723e348dabd8ab0bd27a2dc5985d09f4d54508faa648c959352be1b45143486d5049509d93647c5e8b94cc44c7f)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x4002300c000000004000000000000000000, 0x2888000001c5d00b1000000351101000000000000000) :=
(br 64
(k 6 12 0x410a644c35c988d2ac97905889216295a921942d42c8bb2624848f91323a2c4870872b405b5645b9822349a84b9590e22146915a4749b)
(k 7 18 0xb12bd2b27a1c48988715a1625d469564bc94902e8e510e2ac9084acb114e34ab2123189564b28691a62f447962a4a4e23a2c4b29310d712128a22caf0bd1625d4728d2ac81ae6099d2c54957c24e5994912305798a50c6996535c938a48b30da2d499859564b14fc694588531ca1042c4918931a49f8ea25618a3499d4d435c2c97118a1f49a8bd28a1a48d))

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x4002300c000000004000000000000000000, 0x2888000001c5d00b1000000251101000000000000000) :=
(br 80
(k 5 12 0x5245642c87511a5f4b287f5d424867834971042ba99d4d4898bd)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x4002300c000000004000000000000000000, 0x2888000001c5d00b1000000251100000000000000000) :=
(br 60
(k 5 13 0x5e84d8b326a1432265e8fa1b43fab25246b82ec918a70e224c4297a35c6794926a284af)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x4002300c000000004000000000000000000, 0x2888000001c5d00b1000000251000000000000000000) :=
(br 68
(k 6 12 0x4ec91b025945d91d28a24e4b499955504908b509e95528aaf949034962698bb2dc090a82a49ae47c0bb4fd4123a4386908e962504908b726c81)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x8000000004002300c000000000000000000000000000, 0x2a88000001c5d00b1000000255000000000000000000) :=
(br 172
(k 7 18 0x8989a89389a9ae24c4acaf2262f53d5cc90981266216aa857935266a0893935266a28aa92325642c9a89ab1e9f8aa92127a0b54ac9992135c598938d72dc4f54115514244c9e893266b39731212ea66c99a6a26242cb39512265bd874ec2f422d2b08e935266b38d75844ccb7095a3a42d8f1672c6b984d5671ae9da860909ae22c9d83052742c59962514514bd1211212c4609724c41212c4811724c54113d4d549)
(k 7 18 0x1431ca8e9312ca24e6242986e4c292b0d71cc9196716aa195128a8e858aca16224244d3b16126246ca1ad64fd411312824ed352e42825954323a5142c4bd092a422f4a892b08b10a4ad4326a514b95a41ca4cca2a3a42c6a8624b123a2d4908b916e9d8bc9421624756504ec9996e2ed212caa091227663cb59230fe35c48cb517a2bc4ac2bc6aae226c5b90b24e5053d0b117250cb5a424d549))

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x8000000004002300c000000000000000000000000000, 0x2888000001c5d00b1000000255000000000000000000) :=
(br 169
(k 6 11 0x18f0b323644c22caf1125b8538b75f42264ec678af22c539332e444c9e9492864ec8d8de28227646cb714e4f4a494559c4f535)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x800004002300c000000000000000000000000000, 0xa888000001c5d00b1000060255010000000000000000) :=
(br 162
(k 5 9 0xb912613d224389211232425c93e1725e859cb94d42f415e5e92b12c6793517231559)
(k 7 20 0x4797626d131132b24384f92e10a524ac8d549c246608b92de6b844d6129254c9493127a0bd12c4f92910eac8d71b42b2174918930ee49cb110b19e5e8ab2e24a45d85da2613b565311ae90835c909311762e4ac93e2861bc3397a998728c513e2f44cd3d4d42666b93b24e4845c89197a9582869a8b1282554b9292224525291761311d4498bb312504948b110a2b55922635caf))

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x800004002300c000000000000000000000000000, 0xa888000001c5d00b1000020255010000000000000000) :=
(br 90
(k 5 11 0x9390b0a4ad65f491a521ae2bc93ab24d48984b9492f4448b9)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x804002300c000000000000000000000000000, 0xa888800001c5d00b1000020255010000000000000000) :=
(br 154
(k 5 11 0x2f46b8c52e46aab226608d31487242b393d04f4c527c558d71aa2bc5e921284284348af17a46cb5)
(k 7 15 0x4596e48c6a82b47294928a4acb915e5e8304b715a29c579210fe1d42c46b8d51821fc8b26c1162f4a713617a9d8af25250816c5a9451ca2b4524a72f46a91e2860609ca5b8d52562f54915e54417a5c88925244d452341622565787d2f46a89b1ae21cab0998e52f4a893d133172266908d517aa489e85c97a354949424b45642e496a3a5252b09e821caca16139bf266b39772d65cc355250b4ab2544a496b4ad3b1972bc9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0xa888800001c5d00b1000020255010000000000000000) :=
(br 147
closed2_56
(k 7 18 0x113182588899264cc505492621f45048704ac485892eaac85d27a2dc8992e2ec538c511316e4cc9307714e47857579292544a291a5e816e2bcbd14e21c58aa616e9d84f55311315e4856f30eac8a891d17a4992304f4bd29236ac62423949594915e1fc16e5ca8a4691614e16e4b8ab27a2d22e4a116a35535))

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0xa888000001c5d00b1000020255010000000000000000) :=
(br 159
closed2_55
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0xa888000001c5d00b1000020255000000000000000000) :=
(br 64
(k 7 13 0x771214fd2923e23a1422d45e8b744c1f46b83f8e5304c49292c559024d2935c5e91d23e568314939734fc908b7116a48899210bd92724233cb10bb44d3f26c35c2d4628fa2264845b9361aea08d50e50fa2264853f27c8906b8c52f644cb12620bb18a4d8d728435cad1490fe44c354c516e4d42926ba425452717a47c7912723e44c08549c5d98a4f824a5893549d2b15a0c52269f96a48467865cb535c87)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0xa888000001c5d00b1000000255000000000000000000) :=
(br 89
(k 6 14 0x22c508972bc628b90c52422c52b30e48c59c588c54ec5b8908b115e3144f8572763543fa4e26c15c4d844d5927a4984b89b2c490847d131725d89e8b133d3f)
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0x2888000001c5d00b1000000255000000000000000000) :=
(br 175
closed2_53
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x4002300c000000000000000000000000000, 0x1c5d00b1000000000000000000000000000) :=
(br 173
closed2_6
(br 171
(br 167
closed2_12
closed2_22)
(br 72
closed2_34
(br 163
(k 7 18 0x24e538c11720ab1824ecb15644f44392e264948cf012e5549291f2825893534c5d8ab2e4518c13941a620cb71560c496e2ad350f2224428ad1826b92a1422b453855849ca71b42d89712b27611cd32c449c2f86f12e2dca30ad25642d452f40c522c478972c45a9451461251b43e91a24e55935182598ac8ab23e4cca093518251553)
(br 167
closed2_40
(br 81
closed2_43
(br 76
closed2_47
(br 78
(k 6 14 0x89a525044983949591f24e348b9252b493d13d13e998b48949664f4448b92d42c4950b512a4cc9e9312ea9a89392b26a4a47f)
(br 74
closed2_51
closed2_61)))))))))
set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x400000001002200c100000000000000000000000000, 0x4011100100c5d00b0000000000000000000000000000) :=
(br 171
(k 5 9 0x1b22ac4ec7796526c8593523a5bc2624ecbeaea4f47a8c113b59d3f)
(k 7 17 0x9d26c5e85d1793044c8c92524c46c8a51892d24a46c9622e44dcb49292c65b49a8ef2623645b54f52c3049889d2541de36451c9b2629b90b26a46c8e85952b2764dcb698526a4754f0ef1822c52910b16e06ca8e2ec85ab24d91b10b4ec8eaa626e42d6f4b417726e27c959b24d469a6230e4acb39474ec4ac968d31534ed6903b9b22d421c9ba56a789e9ea26247c4c93b1721322cca38ab4ac5e8953053f))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x400000001002200c100000000000000000000000000, 0x11100100c5d00b0000000000000000000000000000) :=
(br 174
(k 6 15 0xb492914a13b29eb09232a646cb792928e968c91721ea1624f4d32562faab96913d3253f2ce1ea4c44acba9634fc9d8949314b54b)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x400000001002200c100000000000000000000000000, 0x11000100c5d00b0000000000000000000000000000) :=
(br 156
(k 7 16 0x15f1a62945d9570d32be48ca326a21c5b96d09d16e608b68b726a55d4b18129616e7a8a51b2296778ab91b26c55d654c42de60cb5a6e13712e2dc4c97277856cd34fc2623653754caf8948958992e44195f59d5913516e21c4acc286710e4fc8f8b71825c93111f26aaba9e2961625f51f1291b2a793f2be2b65f5570d327e4d48f12954d3b)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x400000001002200c100000000000000000000000000, 0x10000100c5d00b0000000000000000000000000000) :=
(br 160
(k 6 15 0x12a274c0a6210a33a2ac9b11a42cb39724d460a7e3d41464d4b909aa3e46c918952745b8c14e43d459c6ca723049891b27aae85746097726e4c51f246ab91d)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x400000001002200c100000000000000000000000000, 0x100c5d00b0000000000000000000000000000) :=
(br 164
(k 5 11 0x23e2544fcb38a32524ec4a96a3042366790b252a58b797d262ac91d)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x208000001002200c100000000000000000000000000, 0x400000100c5d00b0000000000000000000000000000) :=
(br 159
(k 5 12 0x968f54f4bf9731725849894b13d23e5847a9335645995b)
(k 7 16 0xf525226a26ac88d91f51b2620b116646c5a93516e66a5a1b2ab89a9692824f51f03645a95634ccd42c5d4ae97726e61453c6ca5a4c53311b2524e447c948b127a42d8559c4c49c91b1392523645da5aa582c4a09292724f4f52ca12b46c94aba42c2d23656d2c64e52d5bc5d44f4ad9311de96899a720cd256968b69692f642d330b4a5a4e5575945c8a793d272ae8969752ca2e4aea9647d59))

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x4c29844100e5d00b0000000000080000000000000000) :=
(br 156
(k 6 10 0x2524f4989de1625b84ccad9874dcb793b34c5949e93116e4ed5f0ef2b257cb3825c7f2ce25455a668e80b699a3a4a45c9130951291f45589b2dcbb)
(k 7 15 0xc119a5b8d347c98a7a56c8e9291b21ea07f2dcbb88f1366688e9371724a4b506693d4dc9d2d22621dc669b20b119a6985b5372de53c5593d2dc5d45896919abb8d956416e305752d2274528cd1b22b25d4558cd13a4d91f25416e2e4d30f61cc9d8cb96d13a3653725c16a34cb113a364af92959d33))

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x4c29804100e5d00b0000000000080000000000000000) :=
(br 154
(k 4 8 0x1dc8991b0772756716e2725d937)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0xc29804100e5d00b0000000000080000000000000000) :=
(br 174
(k 6 10 0xc28c92525a42ee9ea9e5bc1765b88d29a4f49a89895913b4f45d8f547d3307a8cd27a60c558b90caa7a72098a9e4f495a663655f)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0xc29804100e5d00b0000000000000000000000000000) :=
(br 67
(k 3 6 0x16e4ed291764f54f)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x429804100e5d00b0000000000000000000000000000) :=
(br 171
(k 6 15 0x1a61362ac5b8698ab2d4b10f50d327a9887723e4e8469b209b3044e8b91b25d86691d2769a85949ba6227a8998507f2f63bc528b32262dcc38954744f4f50d91422745c826d1d1723d5332925d895a6a4ed39)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x428804100e5d00b0000000000000000000000000000) :=
(br 160
(k 5 10 0x3046c89e97523e2e42c45b99a2de25c9d13b2626c86c9634d53311b2c65649d8f522647539)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x428804100c5d00b0000000000000000000000000000) :=
(br 133
(k 5 10 0x2562e4588bb27a5b9570cd2764749508316227c3b8d959c1dcba8a094955d59)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x428800100c5d00b0000000000000000000000000000) :=
(br 150
(k 7 15 0x1a62ac5e8ef16e0cd2665b86c8bb3bc8e96a30e4dcb793b2664c46690a0b127c778b70b6a665a49e8d92625d92a27a0cd2dc988ef4dcb792b1b24cc1b29b96f19a4c56d23ab290b0b114d42c6c9131662264c4bb0559623bc448989762c63bc8593a4ec6ca7a1662dc0745b87f2544289d0d90d93348e913166b289b93310a1648591d2ed6d55c53c438952262645e93b13e1662549993a2dc364bb21647535)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x408800100c5d00b0000000000000000000000000000) :=
(br 165
(k 6 12 0x1371de34c5b90b17621c4a49d93109ba664a4b3a7246c7d12925644d6f11312926a4cc9da6e1b22ec9daae4742269b9351de9c8870b31324e5314b45bc9b9650b71762e49488f27642d331ea4e559)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x408000100c5d00b0000000000000000000000000000) :=
(br 159
(k 7 18 0xc884d89f44c44c9493b1a62268f93114a33426cb309e81734c4f92ebb86692d26253c8985da6a27a5595b4dc25c26ebb93312e4ed851774b4b7a8222626c6690b2e22c44dc4d83325455aae1b22cc4789f12e5bc8d95b252c3856c9b94f4b48f9311312724b4a7aba069a3e4cd6329e44cbd90b5949483d57726e44c6c90b2ae13134cbd1561664dc6c99a9eab20ee5bc9d90b52c30e55c66a161a69d827c5db0ead91f036aae53c9689b2ac87)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000001002200c100000000000000000000000000, 0x400000100c5d00b0000000000000000000000000000) :=
(br 163
closed3_5
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x610a60100e5d00b0000000000000000000000000000) :=
(br 70
(k 5 12 0x1b213a51c6c8c113d2363d4cd12910ead84a4f553c4a85c8f52522dca54e4ae91d)
(k 7 18 0x1b21ed2d17a898b953c4b84a49e8cd1ea9b89e96d53c34c4e8bb1de53d651132722e48d9b24745b4cf5c4252a782cc9e9292dc4f8ef4dc6c89712921d2b11b3122cc2cd651a126267d2b095a36c788751c3346c91d0cf0ef4f4a091d4e4a3aae11d46c9eabe27a5a4948d923a1ea50458cd31de53c8ea72b389485c8d925253d2b28e4757b04f8ef342584aba2614f4aca38cd25a4c4a0a3657d5d))

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x610a20100e5d00b0000000000000000000000000000) :=
(br 154
(k 5 11 0x3644e89311a20d8928257c8e86f54f07791b44d5b19a55ca391d4e42dc9b8bd1763bca08cd2364752d)
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x600a20100e5d00b0000000000000000000000000000) :=
(br 164
(k 5 12 0xc496a5a46791d19a1624d419e8e92b1725a4ad8b12d446cc119a4c539)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x600a20100c5d00b0000000000000000000000000000) :=
(br 133
(k 2 2 0xab947)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x600220100c5d00b0000000000000000000000000000) :=
(br 159
(k 6 14 0xd321651c61c8725219a34c278bd2564a53d08d8ef4c49692957444cb911325658d4d12b57c504f514f21644c3d56323425a9b97d16916a699412be46d35)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x600020100c5d00b0000000000000000000000000000) :=
(br 157
(k 5 10 0xba8f52c24a4b794d14f22614f295292c24d52d23a26a5d4a68f523a524989474e42dabb8cd16247537)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x20000001002200c100000000000000000000000000, 0x600000100c5d00b0000000000000000000000000000) :=
(br 153
(k 6 13 0x4b8811b233c3da560b125a52a522624746c9752524b49dac21712b6518c10ce33c162364678672763192e5c89b92b1461dc264c127425c9b91e16e55c5c94726e5d82728e8d927a3044ad2d53c2e53b26a25c9f)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x10000001002200c100000000000000000000000000, 0x620140140c5d00b0000000000000000000000000000) :=
(br 171
(k 4 9 0x564a7a564c4ae96121648c0c13349eada42d33)
(k 7 15 0x3341ea588a112e34c778b92d43047f02dcb52c46792926c29e3d49496a528588cd2624a82e47a91b34aa6869a7a13646c948493323d44ecb3abe53c85aba26247c4f55d3044ec2be959312462ba8f96266a7e1a62dc8593b09513d12aae9821ea1655b45a956294ad84dcb11822f65b44c96e2ac9f8a313649824d471375d4ae8fe66a6608daf62dd752da0cd51d2b19e19a58c8d8b55342364fd4f0f519a1a4648c1074b693157569))

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x10000001002200c100000000000000000000000000, 0x620100140c5d00b0000000000000000000000000000) :=
(br 154
(k 3 4 0x19a4ec98929)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x10000001002200c100000000000000000000000000, 0x620100100c5d00b0000000000000000000000000000) :=
(br 142
(k 0 0 0x0)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x10000001002200c100000000000000000000000000, 0x620000100c5d00b0000000000000000000000000000) :=
(br 156
(k 7 18 0x47416247cb71a62949a9471ea8d857c4d935142668f52ac648588ab1ea59847c9e8953341de47cb1a3a5a8f54dc2ac4f89931a294678f516a5c8254cd1726082d4cd1ea1ea305371371a647c678c923c9a82c4b299a304ab07919e5ca661821632363d4b51828e93b0b51ea5c88e91f27a46ca52240c14f53724647c304f510e5d43d4b926a4c4bb)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0xe30200300c5d00b0000000000408000000000000000) :=
(br 159
(k 5 9 0x831b2898cd2be4f4364b2929167252176d789e13736496967504958b09291ea46d470b125c9b)
(k 7 14 0x304b48b99364745aa9e12953d5d2be19a2c49aab616e2c4bb94f50416e46d132624ac9a8b895919a47498a6e9689b8bb2560cd0ca588cf146294b708e92b16ea795f2369a88f8bb1ea33d4105196eada7216e4ac2ca9c92d10a25a9a8d94dc4d92e1372c64a4a79361ea9a86c96329ea08428b52524d48da5a0f546c969310988da2947a96e4d53913928d47))

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0xe30000300c5d00b0000000000408000000000000000) :=
(br 157
(k 5 9 0x26a4fcb391f2be12e2dc4d93f2be3653909fa52585470a50cd4d537)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0x630000300c5d00b0000000000408000000000000000) :=
(br 171
(k 5 8 0x4dc958bb0e216e2d44ed354b48e91f06514a3d4678ab0cf27a2aca39364d539)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0x630000100c5d00b0000000000408000000000000000) :=
(br 145
(k 4 6 0x2ae968cd1463044dc5c8ab1462951f)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0x630000100c5d00b0000000000400000000000000000) :=
(br 63
(k 6 12 0x25a16222d1b2be204528cd15613925a2dca516a29e504af93123a3353516523a95a6e12d4dc8f9291ea46d470ab2be26c4e8f526a26e4ac9e9474b442aae0cd25251c9b8ea27a2c51b0b125a4e43710a27c97)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x1002200c100020000000000000000000000, 0x630000100c5d00b0000000000000000000000000000) :=
(br 70
(k 6 12 0x27e2c42e47a91d19a1268f89e91d25227eaeb1a2146d12323e264304ad9472769caae0f23d4b89461374e42e51b2ec23e4ac9a83c9471f47a8bb25211f334948792753914a1a47f)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x8000001002200c100000000000000000000000000, 0x16b0200100c5d00b0000020000000000000000000000) :=
(br 153
(k 6 13 0x25a4dc5a41ea2d49b33e588988f52552b2ba4d49f8608b913a584c68cf98b2527ab220f50ce1f52b252b385c89b89ba9a574cd16a4d4a3)
(k 7 18 0x27a14d16a6c89d3345bc4e8d913724698a5a1ea26e48ccc96f594c188d19a2e49a9414e45349e92d33e4c44396212b5bc94894ab62623d5612369f85c93709bac634d1b2164fc4d49493d12927a534b49414e446d3f3d5671392361562e41a69c94126a4b55b2c242c9f96f58c27a8d9652822369f834c8da72ad9352c2236919eaae82d262d2b2b64c56d2c648c0b947ccd2629c898a7e262b0aae31e584cc92b2f655c9f9351294f4ef))

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x8000001002200c100000000000000000000000000, 0x1630200100c5d00b0000020000000000000000000000) :=
(br 167
(k 6 16 0xcd1754f4b49612528d9312ca2824a4a687a91a6244ccb5aca9593514d26a594a093d59c7789694d1ea32446cb93123bc9a9295744c50b1292828f8234588668f55743353d46c9691f2824d4625372623bd39)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x8000001002200c100000000000000000000000000, 0x630200100c5d00b0000020000000000000000000000) :=
(br 172
(k 7 13 0x9b86c845a16669291231231de4c4b79624b459d650aea3e4dd412529c8534b28ba8c1102b4a56614ae85c969262252bd8f553c4a4b888f216252ae96f63cb3a662ea594c296f2b64c44f4988ef4a427a48ccd2623d4baac29f898826296a5647cbd985172c596f2c213f4ac8f9394f557)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x8000001002200c100000000000000000000000000, 0x630000100c5d00b0000020000000000000000000000) :=
(br 157
(k 6 16 0x13916202493a588c12b2334478bd5a410e2e4b79a62dcb513f26a6c85b82f4d916e3344e94a2162dcaf96a2549e93528c5bd5715d256535611292624fc699352ce9985649e9624d537)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x1000001002200c100000000000000000000000000, 0x80638040100c5d00b0000020000000000000000000000) :=
(br 156
(k 6 12 0x13f16d1eaa69131de47447c99846d1f29e4dccd25a33cb712d23a3d48d9632b633c9989f8ef23a9b89b8ef2dc9716526e3d49191d04e9ea226adaba53d57)
(k 7 17 0x969362e49b91d2ca29e4ec3644745649b3169993b29e594ca9694dd2b02364ad3357c648ef2dc96aba26e7a8608d919a2ea44c6ca6e4b53f13f25647c8711b1592763655d1de0b91eaae93717b1de44d4d4fc4fc5b5752749681366c9622f46091b09b10e3d48925427e47c7792d2c45b84d8b723e3d4ab13116d4cc60972b292e2261b248c96a7e1565847a89fab232477847d3f2e491aba5ed57))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x1000001002200c100000000000000000000000000, 0x638040100c5d00b0000020000000000000000000000) :=
(br 179
(k 7 15 0x3646790b30a0b73353314656c1b26095b4dc3d5610f519a1629c8a6a7e3bc95060a3e29e2553f27a15f23eba93f2c6999560f52ac588b90f52b653d1f2264e83d49ca3e4cc9eaae15d1a655d752f62643d44ea56ca89e9612ba42c4ccb6abe16226e5dcb71de42d1f22653d65)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x1000001002200c100000000000000000000000000, 0x638000100c5d00b0000020000000000000000000000) :=
(br 154
(k 5 12 0x44cab95d2c62369893325a2640a65c93a13930a6c89d3346488d93d26e2e4b7)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x100639005100c5d00b0000020040841000000000000000) :=
(br 172
(k 6 12 0x609231b2a696505d1462c4528d922617633c5b8b12e41ea8f93d27e3044d8d92ad3909c9634747a8d317225c608811b2172304408d926d33)
(k 7 16 0x3986c89b1624751b1572163bcaf98d2b64fc6c9563243025c89f91b12a608d92c23254d05087d4dc5c84d95623a1ea9b8ab11d1725ec9f8d369421cc293d0ae1ec5891d182ab88e91b27e4ac5cabe24644c8d8b156cb51b21b29d83649514a11b1de8e92b0f65a8f50bb2b633c6c8a32562c55f53d39))

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x100639004100c5d00b0000020040841000000000000000) :=
(br 148
(k 4 8 0x294d316e7a9131621ecb5)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x639004100c5d00b0000020040841000000000000000) :=
(br 180
(k 5 11 0x295592262c45b97515646c4a4c8a9a1ea56c85933252608d9)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x639004100c5d00b0000020040840000000000000000) :=
(br 60
(k 6 14 0x7aa7244c5b94d1de3642c46093607aa6e5d89719e2dc4e42ec608e64d8c92c25a46ca360f50bb27d392c23645a9721ea1a62f47793b2263984fc959655d4368699ea28c2a8b52e559)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x639004100c5d00b0000020040800000000000000000) :=
(br 66
(k 4 7 0x1ea4cc48d1b2760c12e4b481d1eaa6929)
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x639004100c5d00b0000020000800000000000000000) :=
(br 78
(k 6 13 0x48c8da72af9693d4858ef0428b52e54d0b91563249b0870f52269c8c915646ca51232524f53b04f88d3d4a68b92164a533)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x1002200c100000000100000000000000000, 0x639000100c5d00b0000020000800000000000000000) :=
(br 150
(k 6 15 0x26e25c678272654552d4428fa26e2c49d91d12a5282522748d8570f627d1326e4ac8e9dea782acb70f64fc8595712e4d84e8bb13f4a48e8ab21c2743889926626cd3)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0010020014941000000000000000) :=
(br 159
(k 6 13 0x4e8bd17227c66a262ac608ba9351ea3344d491956b192903a8bb13e26c21c89a6a5c84d458aea9c9291eaa785e8c14ec4cc6c8cd1462aca5)
(k 7 16 0xd925204dc7f12b4cc9e99a9c8a52521466ca9a13727a9c8bd2661722c42662dcab1263a90b27a668c10b9252b2a9e1b24f451a761370ee294cd1132529e93b16526a4cc6683f8a321641a9ead86c85ca561dc3046c84accd1b25747514a0d92ad354e5571351262e4f50d90a31564ec7a9351131624f48d9372ed39031962304498bb14613c3f89f0b11763b8674cc9d))

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0000020014941000000000000000) :=
(br 100
(k 2 2 0x5d8a5)
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0000020014940000000000000000) :=
(br 60
(k 5 11 0xb91d47a827a4d8ea3d5391b21b24f8a31020bb1629c8d919a4e8c1)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0000020014900000000000000000) :=
(br 66
(k 5 8 0xd914a3243246ca9a4a44cc3345c9294fd4f0b927a9d8f5)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0000020004900000000000000000) :=
(br 76
(k 6 11 0x1947aa724d453d1b17242c0d646c4b99a364ab0b91824e86c8f53329482c53910a27c6c8bd13f1062746c9563055b)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x1002200c100000000400000000000000000, 0x639000100c5d00b0000020000900000000000000000) :=
(br 74
(k 5 12 0x3344d91b304588ab01ccbb276335371566c86911b1562c4991921b228c28c6c8e64d48d8f219a30481)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x1002200c100000008000000000000000000, 0x639100100c5d00b0000020020f08000000000000000) :=
(br 171
(k 6 11 0x58cd31561569e84fc8e93b2ce6992b4cc2945e8c116e16e3bd3d4b42ee9f92b2766c8cf06693147c9d92b23a4b535)
(k 7 13 0x1290b113a2f45c89d9de44cc48999654d494a7e0cf17a3bc58a263322f4698b125217a67ac614633c4f8b11a643844d292c20bd1a63bd3f2e49ba7611b4dc898ef2764c499a7aad89585c92b26a998d912b27a4a47a8ef2264d53f08d96e4d49f8d32769b89f8ef2521b29891d4b54d0698f53344a8b51de25a26e4a4528734cc559260be1d49d9b233d59))

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x1002200c100000008000000000000000000, 0x639000100c5d00b0000020020f08000000000000000) :=
(br 156
(k 6 15 0x2524ec9a83bab65649f8ef2ae47413a364a52e42dc778b922633d370698b72269b93e26a2dcab0d316e608ad8ef2522948d8b91b22664e8cf0cf16e475350b72ac2e4608d927c99)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x1002200c100000008000000000000000000, 0x639000100c5d00b0000020020f00000000000000000) :=
(br 63
(k 5 10 0x26a55c3b8ef23a2c537077a6e4a43bc589569c895a361372f655d632561cd33)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x1002200c100000008000000000000000000, 0x639000100c5d00b0000020000f00000000000000000) :=
(br 77
(k 7 13 0x1725bc5a82745c9622d53916e26e34c5a8b74b42e45aa362722d45b8b14a42563bcb11fc26e46c969622dcab83d4b12045ec9d15934c2da34d5916a27433972998c11750d616f33eb696727e5ec9b8b74cc4c4778fe474ab)
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x1002200c100000008000000000000000000, 0x639000100c5d00b0000020000d00000000000000000) :=
(br 69
(k 6 12 0x8d8da304304490968bd1b4608e611c25a1e4b126a0f2172588932525b87b1a63053909c93f2c49a8bd364304668b72ac2264fd6f12633c9f)
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200001002200c100000000000000000000000000, 0x639000100c5d00b0000020008d00000000000000000) :=
(br 155
(k 5 10 0x1350cf16e528c11a61591b2498cf26c66815cb52748e8b1)
(k 7 17 0x1b22d49aaae53c1de4d54f4a4129172534baa16624af8f51294d4a319e9f83d4932521cc5c85c9291b251a6619e36433cb927a0a6304408b91b29487793d256b787326c4a4608b905d53f1de59cb521c4cc851b24f8bb90b2262163bd4d2524d453c3b8ef26a15c668c14b41ea588b51729983649690e4ccbb95f1de3049f27415c498c10ee16e2d4c292925a3164ccaf8772944a9620ef27e2dd292665bc6c93e10e5c47793547539))

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x800001002200c100000000000000000000000000, 0x639200100c5d00b0000020008d80000000000000000) :=
(br 171
(k 6 12 0x334699351363d428c4c4969891314d49b29e3bc89a6e14633c3d489a6e5c8588859372623bc572ac4d4162528b526a968cf2ce0ef21696ab22c65dc9a8f54f561)
(k 7 16 0x53c7a8d34f42264e93d252ae95929a2265e92d0751eab08a50490da42c458a33342e4564266ac8588eebb95b13e28c58cbb1726989e8699311ea2ec5cab25344c41dcd3156498cf0f525a4f49f26ca79130d313e0d35d4b91922ec5ea6a9b828d3715619c6791b135236998678671a6959290af8f52529e89591f1de9c89491f53489ab215642c668608bd26a3b8ef53d67))

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x800001002200c100000000000000000000000000, 0x639200100c5d00b0000020008d00000000000000000) :=
(br 67
(k 6 14 0x1ea3248992d33c498b526c7784c8c90a51262646484e2160763bc589c761cb38d30d31dc64ab65183d4b11b24d442c7a86ca6a274ae9724f817526c4f8d25c44aa164d46997616a23e48c959312e442c9b0b9294ab)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x1000000001002200c100000000000000000000000000, 0x10639a00100c5d00b0000020008d00000000000000000) :=
(br 153
(k 7 14 0x5292b4dc204c293114a2acae9291725b8b692b0c2a6e4a42dcb953c9b21627a0d95d4608d34acc29232620cf2e49e8ab2dc4f47757c5c415c6785349ea1634cd39972dc33c58b1e33eafa561dd5711d09b8b94746c98258c8f929060abe7a8d31021852d25b87755d67)
(k 7 18 0xb795b27a23a9582c4cd23a558779374a40ef2d65b5712562c43bc5716e2562c426c9f2ac28c6c8a516a5ca6e21c23a47c678ef0b719e364b90ef16e55a6eb3816e9bae23344f56756c3d41deb79874dc558948f52e41de9492d56c8fa9e1b20ef2ce58d374f49894f2b6af8608778ae2ecb888f8d91de26c4b48f962558a78992e44ad2355d39))

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x1000000001002200c100000000000000000000000000, 0x639a00100c5d00b0000020008d00000000000000000) :=
(br 176
(k 5 11 0xb896a1b24b4ba82e5372f642c6989e9a716a57d571835352b2ce998f5)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x100001002200c100000000000000000000000000, 0x3639a00100c5d00b0000020088d00000000000000000) :=
(br 167
(k 7 14 0x958ef26c2c55f1bd2de4dc294778b123e8e8512dc9a8588f523ab3855877a6e28c2b86796e5c89b86791b26e8e8b117b2ce57d3d62446c5c96f0ef2c4c3847cb119e60c3d95f26ab3ae611323e5891d058a5247c5b91d2e48709997b16e5293125623a4ac679332d48f8f511d4d557)
(k 7 18 0x1632ce2c62565946c9314dc246c390e0ef1b234c7a9134dd675342dc2b9311de1b2958b396d25a364779313061ea958d34dc13647c518cf1923bc898bb5943bcb516f15652935274918699311ea26c2dcab069a6e15c9d26a9984d8ef30a2d4699230d316e2c53326a5caae1372560f54ac98a7a644c192355c2dc9b91d2cea688e96746d5f))

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x100001002200c100000000000000000000000000, 0x3639a00100c5d00b0000020008d00000000000000000) :=
(br 79
(k 5 12 0xef1b214a9ea9a0f54a45c85c96e3645598702dd3d1de266ba89d1b24c5714dc4c52b53c53c87)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x83e39b00100c5d00b0000020008d80000000000000000) :=
(br 167
(k 7 15 0x11f32233419a2d48e96e999131290cd2264a48e8ef1765ba5a2624a48e82e4b119a03847496a66364948aa5cc89896a9a16e16e4745887f4cca326c2da8d8a32f64cc44c5291f2661e46496e4dc5c4cd11b1de8e8949ea2faafa7a0f23648e8cd25617299a6a19a05c99a2d4948b14ac4f8772dd0b)
(k 6 13 0x99a3e57c9682d2365712569b95f26a1753064f4b6a6e0d92624da565ec9aa661832264d5374b423e3bc9e8c92525b92d58c19a3d4b72de3bc8992d5754d))

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x3e39b00100c5d00b0000020008d80000000000000000) :=
(br 179
(k 4 8 0xae93526e474af816e668671ea1728e96953d33)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x3e39b00100c5d00b0000020008d00000000000000000) :=
(br 67
(k 3 7 0x13e3bcb0a263348e92b)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x3639b00100c5d00b0000020008d00000000000000000) :=
(br 171
(k 6 12 0x3bd3703bc215953d29a26e678d326a4748592302bed1a6e5f4771720ae63c3247f19e1366444c460a9e2d4b74ac584a796d0b72e453d0b5744ac9691d4d42e46c95d3225a49b97159d33)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x3639a00100c5d00b0000020008d00000000000000000) :=
(br 156
closed3_65
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x1639a00100c5d00b0000020008d00000000000000000) :=
(br 173
(k 7 17 0x2662ec8f9295747796e57c85896a6a21c2dc4e8d944c19a6990b25a1725bc8f88fa6657c9a8c92dcab85b9352ae43a9a0b71ea4d45d8ef1dc4b49f1629b89b95726626e4ccd91ea0d8aba365131ea5bc9ba5262464a7a09e9a657c899295942e4439de1de2dc20c4e9724a48daba29a60cb59372be2be3d8f553c595350b90f51723bd3710e4fa7207726646d3927a272948d38b713e57c948a526a9b90b11b3bd67)
closed3_70)

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x639a00100c5d00b0000020008d00000000000000000) :=
(br 172
closed3_63
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x639200100c5d00b0000020008d00000000000000000) :=
(br 159
closed3_61
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x1002200c100000000000000000000000000, 0x100c5d00b0000000000000000000000000000) :=
(br 170
closed3_4
(br 169
closed3_16
(br 165
closed3_23
(br 164
closed3_27
(br 89
closed3_33
(br 163
closed3_37
(br 160
closed3_40
(br 71
(k 7 16 0x46c4d91d1ea3340f24c4b925a4749e93b03e8a52d44e92d19a2e42942f93b28cd305aae22c4669331fc19a5589f0cd28c8d0588bb4e49680f29e93b14ab896a1fc668a30ef2ac9b13d19a236474b515f23a51a6a9b842c9d8858ca48d3f11f1294d45d96d19e34d8721c2c4528b512a3341623bc668c61bca303713f26c2f9332ac97)
(br 68
closed3_47
(br 70
closed3_53
(br 75
closed3_58
(br 157
closed3_59
closed3_73))))))))))))

private theorem use_bits {c : Nat → Bool} {R B : Nat}
    (hcl : ClosedState 0 238 (R, B))
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR : ∀ x < 238, R.testBit x = true → c x = true)
    (hB : ∀ x < 238, B.testBit x = true → c x = false) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  exact hcl c hn
    (fun x hx h => hR x hx (by simpa [AtBit, Bit] using h))
    (fun x hx h => hB x hx (by simpa [AtBit, Bit] using h))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB
  · exact use_bits closed3 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2.result

