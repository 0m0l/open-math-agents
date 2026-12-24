import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1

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
private theorem closed0_0 : ClosedState 0 238 (0x4002200c000000009800000000000000000, 0x1c5d10b1010000010000000000000000000) :=
(br 88
(k 5 11 0x3d49d99a2f48589989533d3f23e19e3bc2d8b91ca2bc47cbd0e51dea182e4bd355310af0ee25539)
(k 5 11 0x1461a46b91f2f414647cbd1ae4747781cc6b14e9893919a2ccb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x104002200c000010001800000000000000000, 0x100001c5d10b1010020138000000000000000000) :=
(br 103
(k 3 4 0x1ea1dc8f87f)
(k 5 13 0x1ec4582b42390b49cab0472465791f2f4116348d7334172335272165bca30cd21c07d21655a4e5d8a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x104002200c000000001800000000000000000, 0x100001c5d10b1010020138000000000000000000) :=
(br 88
closed0_1
(k 5 10 0x2f4f50e62d47517629c14e5699e0f508e1c43390b2f4678a727c023b065a52723e54ca090b2f489))

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x104002200c000000001800000000000000000, 0x100001c5d10b1010020038000000000000000000) :=
(br 80
(k 4 10 0x1591c485a4e35c448cf2f4778cd)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x4002200c000010001800000000000000000, 0x100101c5d10b10900200bc004000000000000000) :=
(br 161
(k 4 12 0xb095d15a22c49ce527e54cbd1ea4eca48cd)
(k 5 17 0x1491761dcb497a14707295d1de558bb0ee938632f4668d71735245393b15e42d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x4002200c000010001800000000000000000, 0x100101c5d10b10900200b8004000000000000000) :=
(br 74
(k 3 4 0x18b2fa46cbd)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x4002200c000010001800000000000000000, 0x100101c5d10b10100200b8004000000000000000) :=
(br 103
(k 0 0 0x0)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x4002200c000010001800000000000000000, 0x100101c5d10b1010020038004000000000000000) :=
(br 79
(k 4 7 0x54cb097a52424e9f8ef3545c8f5)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x4002200c000010001800000000000000000, 0x100101c5d10b1010020038000000000000000000) :=
(br 62
(k 4 8 0x12707724e3d45c97a1fc538ef)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x100101c5d10b1010020038000000000000000000) :=
(br 88
closed0_8
(k 4 9 0x8127d130c21e44e8bb19a0cf2f4ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x100001c5d10b1010020038000000000000000000) :=
(br 144
closed0_3
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x1c5d10b1010020038000000000000000000) :=
(br 156
(k 5 11 0x1de35c9d9623d4578bb26a2846a8354b919e1dc5d87793529c9f)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x1c5d10b1010000038000000000000000000) :=
(br 89
(k 4 10 0x2824fc8f93b1764c40bd49c9d8f54c54719e588a7)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x1c5d10b1010000018000000000000000000) :=
(br 77
(k 5 14 0xa39712b235c6a86915e5893505899a27c8117633c8e84847289f1662ec6a9624e477)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x1c5d10b1010000010000000000000000000) :=
(br 75
closed0_0
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x4002200c000000001800000000000000000, 0x1c5d10b1010000000000000000000000000) :=
(br 76
(k 4 7 0xad0938ef2f4b14c4668e5)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x4002200c000000008810000000000000000, 0x1c5d10b1010000011100000000000000000) :=
(br 80
(k 5 16 0x26d7b2e45aa7e1dd2104cd211744a8b917a22c2b92916a28cb10ea1fc6a8a7)
(k 5 11 0x9d8858ef5649691b23e1721de9092915c3d4a191b25a9988fa3a354b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x4002200c000010008800000000000000000, 0x1001c5d10b1010002011512000000000000000) :=
(br 144
(k 5 7 0x5d4859491132165ad4105e8cf19aaca669f8166ac99a33d1f)
(k 5 8 0xe61e43887785b0bd4cc3f82b92d28c0e25c9aa33d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x4002200c000010008800000000000000000, 0x1c5d10b1010002011512000000000000000) :=
(br 148
(k 2 2 0x6b8cf)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010002011512000000000000000) :=
(br 88
closed0_18
(k 5 11 0x1ae3d4bd25207921629c51818ccf14629d212f4948d51663bcb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010002011510000000000000000) :=
(br 61
(k 4 8 0xcd19e588b50b930a51c9687d2de5e8d5)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010002011110000000000000000) :=
(br 70
(k 4 11 0x1e43797a0a491f17290947334678bd2c46a861)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010000011110000000000000000) :=
(br 85
(k 4 11 0x29c17a8f8ef1ae354859432662421ac51a7e4a4b1)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010000011100000000000000000) :=
(br 64
closed0_16
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010000011000000000000000000) :=
(br 68
(k 5 14 0x8b2c4898a319a204b90b115115e22ca193b2a6474cd0de908e528e34c216588a10b147cbd)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x4002200c000000008800000000000000000, 0x1c5d10b1010000001000000000000000000) :=
(br 76
(k 3 5 0x6684c4cd17a588cf)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1410602089000000000000000000) :=
(br 80
(k 3 5 0x54c459272c4cd)
(k 5 11 0x4cc5796135c8f8e50ee54c4584749995e26d270669a6051a4e9083bca30e61e4d72c4b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1410600089000000000000000000) :=
(br 85
(k 3 4 0x10e23458881)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1410400089000000000000000000) :=
(br 93
(k 0 0 0x0)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1010400089000000000000000000) :=
(br 106
(k 2 3 0x4e4408b5)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1010400009000000000000000000) :=
(br 79
(k 4 11 0x551aa458791763d4b910a27472899)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x4002200c000000000900000000000000000, 0x1c5d10b1010000009000000000000000000) :=
(br 94
(k 5 13 0x12c4f14e1e4408d302388b2a25782794e18c1749f17608e1c4728ee14e49c8d1272828f96221629ca1)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x4002200c000000100a00000000000000000, 0x1c5d10b1010000219100800000000000000) :=
(br 63
(k 2 3 0x2c45d8cf)
(k 5 13 0xbd2261244d8cd16210b1562e4538d72f41721c5272c41547789b33467a424e42c4d51271ae29d29))

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x4002200c000000100a00000000000000000, 0x1c5d10b1010000019100800000000000000) :=
(br 81
(k 4 10 0x395470ba3bc9a86f1ae17a2e46ba421aa9c929)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x4002200c000000100a00000000000000000, 0x1c5d10b1010000019100000000000000000) :=
(br 59
(k 4 9 0x2b24a422657d5924617a93a424d4378d7)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x200000001c5d10b101000889d380800000000000000) :=
(br 156
(k 2 3 0x2c4778d7)
(k 5 10 0x1ca26ca31761e4678cd12719e35c779624a4126408bd1a64a45c83345e9560fe42ca31764a469a4e33d21))

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x200000001c5d10b101000889d300800000000000000) :=
(br 67
(k 4 9 0x4089328c5599a354698b502eaee47ccf)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b101000889d300800000000000000) :=
(br 169
(k 3 4 0x5a99e2ac87)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010008899300800000000000000) :=
(br 74
(k 3 6 0x54c558cd176908ef)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010008819300800000000000000) :=
(br 79
(k 4 7 0x27e678d317a5a8559291725d885)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010008819300000000000000000) :=
(br 59
(k 5 10 0x7a97a26c778871ae334729290bd19e21c6b8cd15f54c33d2915947d21)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010008019300000000000000000) :=
(br 83
(k 4 8 0x1fc6988d4849c86b8b54f4948ef)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010000019300000000000000000) :=
(br 87
(k 3 6 0x1270ee0ee77962668d3)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x4002200c000000100800000000000000000, 0x1c5d10b1010000019100000000000000000) :=
(br 69
closed0_34
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x4002200c000010000a00000000000000000, 0x1c5d10b1410000319108800000000000000) :=
(br 148
(k 0 0 0x0)
(k 5 12 0x2545789b13e33c248a705c8691eac186b23e4ec5f4408bb0a21722acad27a2543e97a0812b47a94e90939))

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x4002200c000010000a00000000000000000, 0x1c5d10b1010000319108800000000000000) :=
(br 106
(k 0 0 0x0)
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x4002200c000010000a00000000000000000, 0x1c5d10b1010000319100800000000000000) :=
(br 63
(k 3 7 0xb351c90869334678a7)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x4002200c000010000a00000000000000000, 0x1c5d10b1010000119100800000000000000) :=
(br 81
(k 4 9 0x1988e3d45789f15617a1f46a92949c2b87f)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x4002200c000010000a00000000000000000, 0x1c5d10b1010000119100000000000000000) :=
(br 59
(k 4 7 0x22647cbe92325228c42c2f5211464a527)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x1000010004002200c000010000800000000000000000, 0x10101021c5d10b1010100119300000000000000000) :=
(br 106
(k 3 6 0x4fcbb0fe3bc96951)
(k 5 11 0x998690bb266474538928a717657aa617a50c85ac20792f5271ae0f51c4999690ba484248d719e4957d))

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x10004002200c000010000800000000000000000, 0x10101021c5d10b1010100119300000000000000000) :=
(br 172
closed0_49
(k 4 8 0x19e1849089312d23e594a19472e23c97d))

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x10004002200c000010000800000000000000000, 0x10101021c5d10b1010000119300000000000000000) :=
(br 92
(k 4 9 0x2043887d1272f43489d0ad5844d814c4d8e5564af)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x10004002200c000010000800000000000000000, 0x101021c5d10b1010000119300000000000000000) :=
(br 164
(k 5 8 0x1663bc4d826d732e44848faa607d5d4a9a9e254544d5)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1090240919380000000000000000) :=
(br 63
(k 2 3 0x524a88d7)
(k 5 14 0x127049c198aa5e8e62547783bd270ee54cb78f626c4995e0248b935ccd17a1dca31330ee8f8b3))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1090200919380000000000000000) :=
(br 90
(k 2 2 0x3bc35c79)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1090000919380000000000000000) :=
(br 93
(k 3 4 0xf249c558b5)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1010000919380000000000000000) :=
(br 103
(k 0 0 0x0)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1010000119380000000000000000) :=
(br 83
(k 3 6 0x15a3c8490d25e8cf)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x111021c5d10b1010000119300000000000000000) :=
(br 67
(k 4 11 0x13f23e1cd4127654ccd19e2d45d91d)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x101021c5d10b1010000119300000000000000000) :=
(br 152
closed0_52
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x100021c5d10b1010000119300000000000000000) :=
(br 148
(k 5 10 0x6a8cf27d3f1de0ef3546785da8e1ae3554f52425a5d8cf126598af05d8b34fc908ef1ae3b8e5)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x100001c5d10b1010000119300000000000000000) :=
(br 141
(k 4 9 0x5784926629c9387f1ae176948b5)
closed0_60)

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x1c5d10b1010000119300000000000000000) :=
(br 156
(k 5 12 0x66a7e2eca784d8930ee4c49489f12a6b826ccd1aa2d45da8e19a11cb306529c2ac24d472821dce5)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x4002200c000010000800000000000000000, 0x1c5d10b1010000119100000000000000000) :=
(br 69
closed0_48
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x4002200c000000080800000000000000000, 0x100001c5d10b1010010139100000000000000000) :=
(br 157
(k 4 12 0x10a424fc9385b2b47a8cf22c4e87a9462b244d4f)
(k 5 10 0xd744c378504ad1ea1c52101e8ea518cf2f429c67a921213d487))

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x4002200c000000000810000000000000000, 0x80100001c5d10b10100301b9300000000000000000) :=
(br 106
(k 0 0 0x0)
(k 5 12 0x29c558851ae3bc728bd030e9095a678f244c0f549c859472f45d8871ae3bc949460cf15614c3e8cd4848d))

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10900301b9792100000000000000) :=
(br 160
(k 4 7 0xbd0b797a9086b19a5689d)
(k 5 11 0xea9a90b0c60c4698530af03a95e28c3e885085212f49485a8bb09097a35ca31ea334ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10900301b9790100000000000000) :=
(br 61
(k 3 4 0xd6274538d5)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10900301b9710100000000000000) :=
(br 67
(k 2 3 0x4c4908e5)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10900301b9310100000000000000) :=
(br 70
(k 3 5 0x2b4538d32f521)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10100301b9310100000000000000) :=
(br 103
(k 1 1 0xa7)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10100301b9310000000000000000) :=
(br 56
(k 0 0 0x0)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10100301b9300000000000000000) :=
(br 64
closed0_65
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10100301b9100000000000000000) :=
(br 69
(k 5 13 0x49d2109a8f5484a70e242c6997a2ac4e829c3a97a2ac7a8d728c668cf)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x80100001c5d10b10100101b9100000000000000000) :=
(br 89
(k 3 7 0x2f4469290a6354898a3)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x100001c5d10b10100101b9100000000000000000) :=
(br 167
(k 5 13 0xcd1ca1e49990b09a94633547176988cf13a44c6b887)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x100001c5d10b1010010139100000000000000000) :=
(br 79
closed0_64
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x1c5d10b1010010139100000000000000000) :=
(br 156
(k 4 7 0x9f1de47c28c4ea8e2bc6b8a7)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x4002200c000000000800000000000000000, 0x1c5d10b1010010119100000000000000000) :=
(br 77
(k 4 10 0x1a649ca78e521ca38a319a13e2cca389d1a69d8af)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x200a41001c5d10b1010020000800000000000000000) :=
(br 179
(k 3 4 0xb91ca46d39)
(k 5 12 0x9190b0162ba96b53cb09de514cf8728ef47d31236044a3e284b929e4c446c5ac50cac9625c93139539))

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0xa41001c5d10b1010020000800000000000000000) :=
(br 169
(k 3 6 0x4b49e8cd1ca98939)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x241001c5d10b1010020000800000000000000000) :=
(br 159
(k 4 7 0xe39312165c8951611a64b45251f1eab18d7)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x201001c5d10b1010020000800000000000000000) :=
(br 154
(k 3 6 0x1ca9889899a60c8d967)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x201001c5d10b1010000000800000000000000000) :=
(br 89
(k 5 11 0x1ea53d4928a2645ca4647c23e588f51aa0b158ca794126a29e519729c853cb91823d4a98ef4c425d3f)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x1001c5d10b1010000000800000000000000000) :=
(br 157
(k 4 9 0x3545f5352b2254a498b1ca0e52b24fc9a9729c945)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x2008000004002200c000000000000000000000000000, 0x1c5d10b1010000000800000000000000000) :=
(br 148
(k 4 10 0x1675a4a49231663bca289d9ea5c8d7)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x8200004002200c000020000000000000000000000, 0x2000040001c5d10b1010400000800000000000000000) :=
(br 148
(k 4 10 0x2566344b8a30cf0d5a5669d6912e4d8f52c460945)
(k 5 15 0x6a8b70ab8e52c4b91461726682d25c8c1122274729572c44a85c946292a78f504d94f2e46099a9c945))

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x8200004002200c000000000000000000000000000, 0x2000040001c5d10b1010420000800000000000000000) :=
(br 114
(k 5 9 0x5248f9312e42e25f4aa9623052927a262204264569251463d460a5242d59)
(k 5 12 0x26cd52865c5572926342e4a316711a62461c9f9671462fe0976ad6f30e284349363d4b118294895))

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x8200004002200c000000000000000000000000000, 0x2000040001c5d10b1010400000800000000000000000) :=
(br 89
closed0_86
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x8200004002200c000000000000000000000000000, 0x2000000001c5d10b1010400000800000000000000000) :=
(br 154
(k 3 4 0x19a28ca2929)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x8200004002200c000000000000000000000000000, 0x2000000001c5d10b1010000000800000000000000000) :=
(br 94
(k 4 7 0x588d326a04729e588a326a5c8f5)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x808000004002200c001000000000000000000000000, 0x6200a62001e5d10b1010100000800000000000000000) :=
(br 172
(k 5 12 0xd72f4429315043551f25a48c2feb098b2625bd4916163cb8945)
(k 5 10 0x6a8e549d7b04a8cd49c892e223e989230e54e417a2c4668b349c2cc9e879354b88a0ac25bd49))

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x6200a62001e5d10b1010100000800000000000000000) :=
(br 96
closed0_91
(k 4 8 0x779aa5944e8e52c22928f971))

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x6200a62001e5d10b1010000000800000000000000000) :=
(br 92
(k 4 6 0x9893914127247ce5139262a48bd)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2200a62001e5d10b1010000000800000000000000000) :=
(br 174
(k 4 9 0x5244f44692d23e1aaac962254a28b9)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000a62001e5d10b1010000000800000000000000000) :=
(br 169
(k 4 9 0x7a8ef28a2e456458c7294910e2f45c96e3bd31)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000262001e5d10b1010000000800000000000000000) :=
(br 159
(k 4 12 0xa312e2346294917633cb188713948c4d8d7)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000242001e5d10b1010000000800000000000000000) :=
(br 153
(k 5 9 0x172262354668a19721624e9de18f3165dc66a623d5531314fc5a555)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000202001e5d10b1010000000800000000000000000) :=
(br 154
(k 3 5 0x4c48f8568a11ae518bd)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000200001e5d10b1010000000800000000000000000) :=
(br 149
(k 5 13 0x5a4d52c254cac87916e2742da5cd5913d2ac9389f93d3546b8acac2274c128a2b25a46a8312e459535)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x808000004002200c000000000000000000000000000, 0x2000200001c5d10b1010000000800000000000000000) :=
(br 133
(k 4 9 0x812664fc5e8ef1ae274a28b9)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x8100004002200c000000000000000000000000000, 0x2a00a40001c5d10b1010020000800000000000000000) :=
(br 114
(k 5 9 0x2848f92d08d3d49487a88f9292e54f0a4aca4f48f94f5b42e4969295644cd31)
(k 5 13 0x564d68b1224b68592e4988b28950b948c5591f2842ac98891931354a7a9224c48c928871369492d))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x8100004002200c000000000000000000000000000, 0x2a00a40001c5d10b1010000000800000000000000000) :=
(br 89
(k 5 11 0x2824a45196513d56423e5c9de2364f48f94f1aaa485c949244a28ac8d54c41726692928a3d49b)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x8100004002200c000000000000000000000000000, 0x2800a40001c5d10b1010000000800000000000000000) :=
(br 169
(k 5 9 0xa099a4a4b292d28a3d42b22e4949622543957d28299943)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x8100004002200c000000000000000000000000000, 0x2800240001c5d10b1010000000800000000000000000) :=
(br 159
(k 5 11 0x2625c953236254948f50cd2622cc728564b948c7a941252b187a93629224cd7)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x8100004002200c000000000000000000000000000, 0x2800200001c5d10b1010000000800000000000000000) :=
(br 154
(k 3 5 0x26c21d4f1ae0caa2943)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2a00b04001c5d10b1011020000800000000000000000) :=
(br 88
(k 5 12 0x7798716e494256224a79275ecb08b505fcb9262494ef285491263d41a6a492516e544d7)
(k 4 9 0x1e45a9aa509312a2214728f5))

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2a00b04001c5d10b1010020000800000000000000000) :=
(br 96
(k 3 5 0x779771ca2c549)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2a00304001c5d10b1010020000800000000000000000) :=
(br 159
(k 4 8 0x778e5182a48f51ae5dc12b354bba923d561)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2800304001c5d10b1010020000800000000000000000) :=
(br 169
(k 3 7 0x61cb49812fe50c9f887)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2800304001c5d10b1010000000800000000000000000) :=
(br 89
(k 5 12 0x17228c0a731aa49aa172628c124a0dab08a312658953)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x1008001004002200c000000000000000000000000000, 0x2800300001c5d10b1010000000800000000000000000) :=
(br 150
(k 0 0 0x0)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x8001004002200c000010000000000000000000000, 0x3800310001c5d10b1811000002800000000000000000) :=
(br 122
(k 3 6 0x4ac7f2ce5a45a933)
(k 5 11 0x1231464cc4ac919335247285d8e512d14259853ca88e56041661a4998e5584a89555245853f64527))

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x8001004002200c000010000000000000000000000, 0x3800310001c5d10b1811000000800000000000000000) :=
(br 73
(k 0 0 0x0)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x8001004002200c000010000000000000000000000, 0x3800310001c5d10b1011000000800000000000000000) :=
(br 107
(k 5 9 0xc55842c9412a213634c43b0659c3f8b09552a26acb58998b930e2dca8b0659d49)
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x8001004002200c000010000000000000000000000, 0x3800300001c5d10b1011000000800000000000000000) :=
(br 152
(k 3 6 0x6644946aa923d4498e5)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x8001004002200c000000000000000000000000000, 0x3800300001c5d10b1011000000800000000000000000) :=
(br 88
closed0_115
(k 4 7 0x508ef29214f1364aca11ca518b3))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x8001004002200c000000000000000000000000000, 0x3800300001c5d10b1010000000800000000000000000) :=
(br 96
(k 3 4 0xb31ae59d49)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x8001004002200c000000000000000000000000000, 0x2800300001c5d10b1010000000800000000000000000) :=
(br 172
closed0_111
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x88010004002200c000100000000000000000000000, 0x2810301001c5d10b1010000000800000000000000000) :=
(br 172
(k 5 11 0x1562dc5185a49998b4aca999f30eb290b1535cc62d1f)
(k 5 8 0x514a08ef06aa56282729532c40f4a280e57517647c9a9aa394a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x88010004002200c000100000000000000000000000, 0x2800301001c5d10b1010000000800000000000000000) :=
(br 164
(k 4 6 0x2b2355752d62564cccf0b110e28cbb)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x8010004002200c000100000000000000000000000, 0x2890301001c5d10b1010020000800000000000000000) :=
(br 94
(k 4 7 0x3542b4472c4cf81b0470a9ad224479146ac831)
(k 5 9 0x5a418aca06d2b15a19a2c4a110a11f3bc428e5282256a98b28e54fc1655ed2b26559))

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x8010004002200c000100000000000000000000000, 0x2890301001c5d10b1010000000800000000000000000) :=
(br 89
(k 4 6 0x5e8311aa19c4d84acbd10a058af693a3e28d59)
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x8010004002200c000100000000000000000000000, 0x2880301001c5d10b1010000000800000000000000000) :=
(br 164
(k 4 8 0x6a81e460acaac83119a0acb16958d52c439447)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x8010004002200c000100000000000000000000000, 0x2800301001c5d10b1010000000800000000000000000) :=
(br 167
closed0_120
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2804301001c5d10b1010100054801000000000000000) :=
(br 164
(k 4 11 0x1765542482f4911ae1fc599aa54c54d3331a5886b)
(k 5 8 0x2665884cc48962334ab1aa35c27e3bc354a99164cc584b72c469))

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2804301001c5d10b1010100044801000000000000000) :=
(br 76
(k 4 10 0xb2588cd31a4899f0b333e6a93317a2c22ac81)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2804301001c5d10b1010100040801000000000000000) :=
(br 74
(k 3 5 0x9594f564a1933)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2804301001c5d10b1010100040800000000000000000) :=
(br 60
(k 4 8 0xf517a4ac999432c2ac991)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2804301001c5d10b1010100000800000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x8010004002200c001000000000000000000000000, 0x2800301001c5d10b1010100000800000000000000000) :=
(br 162
(k 0 0 0x0)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x12800301001c5d10b1011100050801000000000000000) :=
(br 190
(k 4 6 0x669730cd54c47d3f1ea17654d51)
(k 5 10 0x25609b494ba951524b58bb1de12233c4d84917624e599aa1632164acc696927e4cd591434f553))

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1011100050801000000000000000) :=
(br 176
(k 1 1 0x165)
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1011100050800000000000000000) :=
(br 60
(k 4 8 0xa4853ccd19e2f4c387aac2ac991)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1011100010800000000000000000) :=
(br 78
(k 3 6 0x5843c9532aa3d54f)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1011100000800000000000000000) :=
(br 76
(k 4 7 0x2b4bd1661663d49d0f52ac2e895)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1010100000800000000000000000) :=
(br 96
closed0_130
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x8010004002200c000000000000000000000000000, 0x2800301001c5d10b1010000000800000000000000000) :=
(br 92
closed0_124
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x1008000004002200c000000000000000000000000000, 0x2804311001c5d10b1010100000800000000000000000) :=
(br 169
(k 3 5 0x4cc7293d0ab112668d5)
(k 5 10 0xe5127244b393f23e4cca18ef12704897a588b33541de408266a4a7e5893d0d559d61))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x8000004002200c000000000000000000000000000, 0x3804311001c5d10b1010120000800000000000000000) :=
(br 164
(k 5 10 0x49c6693327e26659c0b149c912f4ab1de14358ca78f524eb089513323ea98312bd88b4f4b58bb27e59cd5)
(k 4 6 0x35cbd25a3d41635ecc6b124c933))

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x8000004002200c000000000000000000000000000, 0x3804311001c5d10b1010100000800000000000000000) :=
(br 89
(k 3 6 0x46cc696f1aa4b549)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x8000004002200c000000000000000000000000000, 0x2804311001c5d10b1010100000800000000000000000) :=
(br 172
closed0_138
closed0_140)

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x8000004002200c000000000000000000000000000, 0x2800311001c5d10b1010100000800000000000000000) :=
(br 162
(k 3 5 0x334b38778bd554b094f)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x8000004002200c000000000000000000000000000, 0x2800311001c5d10b1010000000800000000000000000) :=
(br 92
(k 3 6 0x1ea47ce528a2cc39549)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x41008003001c5d10b1010000090800000000000000000) :=
(br 85
(k 4 9 0x1211a54923e59a3a354a1933)
(k 5 9 0x2ae5244592611b2dcb307723e4ec499aa0b90b94849d8b32344e8d511d24d41))

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x41008003001c5d10b1010000010800000000000000000) :=
(br 79
(k 4 7 0xd557c8994f2663d42cd3b)
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x1008003001c5d10b1010000010800000000000000000) :=
(br 178
(k 3 5 0x46ace60ca98d5)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x1008003001c5d10b1010000000800000000000000000) :=
(br 76
(k 3 5 0x46d3d2268e8d5)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x1008001001c5d10b1010000000800000000000000000) :=
(br 149
(k 1 1 0x123)
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x1008000001c5d10b1010000000800000000000000000) :=
(br 148
(k 2 2 0x484ef)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x4100004002200c001000000000000000000000000, 0x8000001c5d10b1010000000800000000000000000) :=
(br 172
(k 5 13 0x242161484b88c5282354484b30992555713e57c77929)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x4100004002200c000000000000000000000000000, 0x8010001c5d10b1011000080800000000000000000) :=
(br 89
(k 4 9 0x16e2748d15635446c9912e29c264a3)
(k 5 12 0x6a8b70d516eac8a319a4a414e469291212c24ac8989b13a25612e29d21234b71aa1aa558a79572648b))

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x4100004002200c000000000000000000000000000, 0x8010001c5d10b1011000000800000000000000000) :=
(br 79
(k 4 11 0xb1a26b396f24257c5195e4ec6a8f5)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x4100004002200c000000000000000000000000000, 0x8000001c5d10b1011000000800000000000000000) :=
(br 152
(k 0 0 0x0)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x4100004002200c000000000000000000000000000, 0x8000001c5d10b1010000000800000000000000000) :=
(br 96
closed0_150
closed0_153)

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x110004002200c000000010000000000000000000, 0xc000001c5d10b1010000080800000000000000000) :=
(br 92
(k 4 6 0x11d27e256669130cca56ac8284ef19e2cc9b)
(k 5 10 0x1de57c5391f46c5589d1aa2cc0feab95f1224cca7949276474c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x110004002200c000000010000000000000000000, 0xc000001c5d10b1010000000800000000000000000) :=
(br 79
(k 3 4 0xa795f0b717253913)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x80110004002200c000000000000000000000000000, 0xc000001c5d10b1010000010800000000000000000) :=
(br 92
(k 4 8 0x23a3bca49530a993b23e8e89d29233cb7)
(k 5 13 0x398911aa27654c6782cc4d8ef1a68e8a1256274ac96e2566b87793b55cb1))

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200110004002200c000000000000000000000000000, 0x8c000001c5d10b1410000010800000000000000000) :=
(br 88
(k 5 10 0x13a3b9212dc9e89096b0394cd5949d15625612c899722ec99aae2b25ad3f)
(k 4 10 0x4ecaf8512e49e95912a3bc8991b))

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200110004002200c000000000000000000000000000, 0x8c000001c5d10b1010000010800000000000000000) :=
(br 106
(k 3 7 0xef55d71172664af949)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x110004002200c000000000000000000000000000, 0x8c000001c5d10b1010000010800000000000000000) :=
(br 169
closed0_159
(k 5 12 0x9991f2e46a8b312a5248d80d729295b5a5c9710608b94ac5991323e6a91d12b2e69085b9ca3d53b))

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x110004002200c000000000000000000000000000, 0xc000001c5d10b1010000010800000000000000000) :=
(br 167
closed0_157
closed0_160)

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x110004002200c000000000000000000000000000, 0xc000001c5d10b1010000000800000000000000000) :=
(br 76
closed0_156
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0xa00100004002200c000000000000000000000000000, 0xca10001c5d10b1010000000800000000000000000) :=
(br 153
(k 4 7 0x55a423bc2ac6aa564d4a48f5)
(k 5 11 0x6288eb2e5bc5d85d8e63bc4e8d50d51ca9681722c46a98233c90ab295935))

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0xa00100004002200c000000000000000000000000000, 0xc810001c5d10b1010000000800000000000000000) :=
(br 157
(k 5 9 0x458433049a8cf2420959165c829c72b0a3d4c150c89933)
closed0_163)

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0xa00100004002200c000000000000000000000000000, 0xc010001c5d10b1010000000800000000000000000) :=
(br 159
(k 2 2 0x9093b)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x800300004002200c000000000000000000000000000, 0x20c010101c5d10b1010000004800000000000000000) :=
(br 92
(k 5 11 0x1592824fce50a30d529cb78e51ae2cc62ccf4ac59ca08c147419e668d70b3a566a95b4d459d33)
(k 3 4 0x1661cc898e5))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x800300004002200c000000000000000000000000000, 0x20c010001c5d10b1010000004800000000000000000) :=
(br 144
(k 4 9 0x17d2da45959615432b61ae95935)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x800300004002200c000000000000000000000000000, 0x20c010001c5d10b1010000000800000000000000000) :=
(br 74
(k 0 0 0x0)
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x1800100004002200c000000000000000000000000000, 0x20c210001c5d10b1410000000800000000000000000) :=
(br 92
(k 5 9 0x8f8ef1ca1ca3bd4329e15e3d4a791f4cc2c53f0d74ac314678a130e35d35)
(k 4 7 0x1364ac6b9622423949992b1de60935))

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x800100004002200c000100000000000000000000000, 0x4120c250001c5d10b1410000000800000000000000000) :=
(br 160
(k 5 8 0x9991f11f18a304e51131ea33c6b8469829089091f2c29f8908ef2264fcb3)
(k 5 11 0x2e64cc77a86226a791f5f4a488f8f529248491ad622628c5885ba425995f))

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x800100004002200c000100000000000000000000000, 0x4120c210001c5d10b1410000000800000000000000000) :=
(br 154
(k 4 8 0x599331ca53c9f92b047ccd242c38ab14635d7d)
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0x4120c210001c5d10b1410000000800000000000000000) :=
(br 92
closed0_171
(k 5 9 0x2465898b2823d4cd0cfa464f4a7857a664ac7798227e3bc9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0x120c210001c5d10b1410000000800000000000000000) :=
(br 178
(k 5 11 0x4749992b1de254474918b319e30448ca123e4ac7a8b191327e48c59935504b9)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0x20c210001c5d10b1410000000800000000000000000) :=
(br 172
closed0_169
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0x20c210001c5d10b1010000000800000000000000000) :=
(br 106
(k 5 8 0x2464ac474c1859d1d2c41429a91d5644391311f504b9)
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0x20c010001c5d10b1010000000800000000000000000) :=
(br 157
closed0_168
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x800100004002200c000000000000000000000000000, 0xc010001c5d10b1010000000800000000000000000) :=
(br 169
closed0_165
closed0_176)

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x80100004002200c800000000000000000000000000, 0x80c010001c5d10b1010000000800000000000000000) :=
(br 154
(k 3 4 0x13b21c6689d)
(k 5 16 0x31e60c9f8d518d0c7a5646c9fb5a22caf6044992d1ea162a089492b4eca485ca3a27647495))

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x80100004002200c000100000000000000000000000, 0x200180c010001c5d10b1810000000800000000000000000) :=
(br 154
(k 4 7 0x2a8ef59c5b9330b728c4ad49)
(k 5 16 0x870cd252394c78f523a33c13e36a2628ca18c0a6633e4cd3b23e1812bc9d88714695833d1b524b7))

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x80100004002200c000100000000000000000000000, 0x200080c010001c5d10b1810000000800000000000000000) :=
(br 172
(k 5 9 0x898ef182264558cd12b27647c871ea2764a4a091d07295e4ed3323e2665ec67a6a264b7)
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x80100004002200c001080000000000000000000000, 0x200080c010001c5d10b1810100000800000000000000000) :=
(br 164
(k 3 7 0x2a6bd8b5266264958ef)
(k 5 10 0x17b2668e83fa821663949916a4ac25a4ecb12269484ac77ae22549d09999a3bcab))

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x80100004002200c001000000000000000000000000, 0x200080c010001c5d10b1810100000800000000000000000) :=
(br 91
closed0_181
(k 5 8 0xb513b256af8779492764ac9f1331ca4a42d97b1aa1491ea2a93b27c77))

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x80100004002200c000000000000000000000000000, 0x200080c010001c5d10b1811100000800000000000000000) :=
(br 157
(k 3 4 0xb39cacf8d3)
(k 5 12 0x13310e50c8d9812bcc51762664b48d9ca0c52dcb327e0aa46c7785b8ab2663bcc3b022d52b))

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x80100004002200c000000000000000000000000000, 0x200080c010001c5d10b1810100000800000000000000000) :=
(br 96
closed0_182
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x80100004002200c000000000000000000000000000, 0x200080c010001c5d10b1810000000800000000000000000) :=
(br 92
closed0_180
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x80100004002200c000000000000000000000000000, 0x80c010001c5d10b1810000000800000000000000000) :=
(br 185
(k 4 5 0x11d15646c2d83bc8714615cb9)
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x80100004002200c000000000000000000000000000, 0x80c010001c5d10b1010000000800000000000000000) :=
(br 107
closed0_178
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x8000300004002200c000000000000000000000000000, 0x88c010001c5d10b1010000000800000000000000000) :=
(br 169
(k 3 4 0xde4d45c8b7)
(k 5 12 0x2c4d526616e35c2dcb11672de61ca093f1ae3549aab226a2dc9589f1ae354a32e45f4ac8b72564d521))

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x9000100004002200c000000000000000000000000000, 0x88c210001c5d10b1010000000800000000000000000) :=
(br 159
(k 2 2 0x35523)
(k 5 12 0x3d45c8ef27a2423545cc958f52f62846a97223ab88589ca918778d550425656cb68b71ae266604af2e535))

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x8000100004002200c000000000000000000000000000, 0x2188c210001c5d10b1010000000800000000000000000) :=
(br 182
(k 5 9 0x48c3549a92135c2e4b9a3a554172918b714e59c90a920d72c46a8578a10ef23a4d4d71825caca29246cf5)
(k 5 10 0x1aa2925eccb8f5146544b90f50b91de3549aa869984d93546d1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x8000100004002200c000000000000000000000000000, 0x188c210001c5d10b1010000000800000000000000000) :=
(br 177
(k 4 8 0x9ea3a16a5b8ef1ae50c3d48e9352865c93f)
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x8000100004002200c000000000000000000000000000, 0x88c210001c5d10b1010000000800000000000000000) :=
(br 172
closed0_189
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x8000100004002200c000000000000000000000000000, 0x88c010001c5d10b1010000000800000000000000000) :=
(br 157
closed0_188
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0xb00004002200c000000000000000000000000000, 0x8a8c010001c5d10b1010040000800000000000000000) :=
(br 81
(k 4 7 0x1722cc3b92119a5bc484d7)
(k 5 9 0x2b65798290a520cf34ca88c51594d4b90678c118a3545f46a92922d672c65989d))

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0xb00004002200c000000000000000000000000000, 0x8a8c010001c5d10b1010000000800000000000000000) :=
(br 90
(k 4 9 0x1ae6088724225c5c85ca6a12e5444e8d513659895)
closed0_194)

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0xb00004002200c000000000000000000000000000, 0x888c010001c5d10b1010000000800000000000000000) :=
(br 169
(k 2 3 0x13556c77)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x300004002200c000000000000000000000000000, 0x888c010001c5d10b1010000000800000000000000000) :=
(br 159
closed0_196
(k 5 11 0x1512b65044595912b2b24856f12b5f49a9721826a895))

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x900004002200c000000000000000000000000000, 0x2988d210001c5d50b1010000000800000000000000000) :=
(br 182
(k 4 6 0x5c89535c9085ca6a2a256d29)
(k 5 11 0x1352e20c39729a8d554caa95b08fa6a484609556cc2e6584b96a4485670678d514635c8fa6a2c565))

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x900004002200c000000000000000000000000000, 0x2988d210001c5d10b1010000000800000000000000000) :=
(br 122
(k 3 4 0x23648c518d7)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x900004002200c000000000000000000000000000, 0x2988c210001c5d10b1010000000800000000000000000) :=
(br 160
(k 5 10 0xb92340d723ebda6a48c05735cb3af6609212a689929)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x900004002200c000000000000000000000000000, 0x988c210001c5d10b1010000000800000000000000000) :=
(br 177
(k 4 8 0x6b8af23e9a9232e4a9929)
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x900004002200c000000000000000000000000000, 0x888c210001c5d10b1010000000800000000000000000) :=
(br 172
(k 5 11 0xc08af2429a8b387726a8f8f525a4ac0f5096b3972948778ab252918284b913634c5a93518a334d7)
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x80000100004002200c000000000000000000000000000, 0xa88ca10081c5d10b1010000000800000000000000000) :=
(br 169
(k 5 9 0x17229c9a820d3317644cb710e0bb44ca111d182a4943)
(k 5 12 0x24ca88b28af37e2ecb7ac213e2dcd5963165584328beb1e0b92da604c795eaa92527a52533))

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x80000100004002200c000000000000000000000000000, 0x888ca10081c5d10b1010000000800000000000000000) :=
(br 173
(k 5 9 0x1292428996323624c31ec282e4af14289963224a493d)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0xc889ca14081c5d10b1010000002800000000000000000) :=
(br 80
(k 4 6 0x26c918b72da4ac4cc5c8cd22654d59)
(k 5 11 0x26cb11724acb709f1562565b92363cb99410b116666c4c9232e65048e9130b92b64f4b991354d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0xc889ca14081c5d10b1010000000800000000000000000) :=
(br 73
(k 3 4 0x11d22648529)
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x8889ca14081c5d10b1010000000800000000000000000) :=
(br 178
(k 5 9 0x18235cb691d2264a42e46089524a44c91ab228224aac889aa650893)
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x8888ca14081c5d10b1010000000800000000000000000) :=
(br 164
(k 0 0 0x0)
closed0_207)

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x8888ca10081c5d10b1010000000800000000000000000) :=
(br 150
(k 2 2 0x918b7)
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x888ca10081c5d10b1010000000800000000000000000) :=
(br 179
closed0_204
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x888ca10001c5d10b1010000000800000000000000000) :=
(br 143
(k 5 11 0x2461124ac475491ea16b2ce959631eaac9552e4909410282449725bd130c13d46a85c8f55655b)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x888c210001c5d10b1010000000800000000000000000) :=
(br 159
closed0_202
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x100004002200c000000000000000000000000000, 0x888c010001c5d10b1010000000800000000000000000) :=
(br 157
closed0_197
closed0_212)

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x1004002200c000000110000000000000000000, 0x8140001c5d10b1010000000800000000000000000) :=
(br 89
(k 4 9 0x2dc4b9270cf5a45b16a204368a3)
(k 5 11 0x4ec7a861262678c516a1460da564ef13e2d4b90af304262b886d44c28cac86d16a44c81))

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x1004002200c000000110000000000000000000, 0x8100001c5d10b1010000000800000000000000000) :=
(br 154
(k 4 6 0x9b1465a86d0c519e89841)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x1004002200c000020010000000000000000000, 0x8100001c5d10b1010000100800000000000000000) :=
(br 122
(k 1 1 0xb1)
(k 5 9 0xa28b50af1824ec628428af28cb905b87b1a4518518fa24c609621261dc678588c128a3bcb714649c9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x1000001004002200c000000010000000000000000000, 0x8940001c5d10b1090020100a00000000000000000) :=
(br 149
(k 4 8 0xaf10e214728ef292a78f5)
(k 5 10 0x7518a304968ad2920b14ccc697b15a5452712e0b3a4e2e4c11a62bc4986098a4b4ef))

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x1000001004002200c000000010000000000000000000, 0x8940001c5d10b1090020100800000000000000000) :=
(br 69
(k 5 10 0x3043592d29225cb38608d33bca983046aa9e95877881182514c5)
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x1000001004002200c000000010000000000000000000, 0x8940001c5d10b1010020100800000000000000000) :=
(br 103
(k 0 0 0x0)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x1000001004002200c000000010000000000000000000, 0x8140001c5d10b1010020100800000000000000000) :=
(br 159
(k 5 14 0x1510988da3bc4993306925c7a9622b449cab13324e2b4af0b915e2b4b528a15b2e46287724e2aca3)
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x1000001004002200c000000010000000000000000000, 0x8100001c5d10b1010020100800000000000000000) :=
(br 154
(k 3 6 0x2b4a890258498949)
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020300a91000000000000000) :=
(br 88
(k 5 11 0x1130b70b73049191316a33caf0af17225cb591d0ef24eb38b5524968f50c118a1fc5a89714e35493)
(k 3 5 0x779722bc5a8cf))

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020300a11000000000000000) :=
(br 67
(k 4 8 0x44c34c6d28a4ac4f8699130b73bc9189f2c45a8cf)
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020300a10000000000000000) :=
(br 60
(k 5 12 0x1131de524b386d16a13e34c578ef2dc6a839a4616a35460926588cf)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020300a00000000000000000) :=
(br 64
(k 4 6 0x10b256698b50c11de898cf)
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020300800000000000000000) :=
(br 69
(k 5 9 0x3144e8cf0c544c55849cb71271de628cf2c4608938ef1823f945)
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008940001c5d10b1010020100800000000000000000) :=
(br 81
(k 4 9 0x7798a49c6a856c579de3d4959451565c8b5)
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008900001c5d10b1010020100800000000000000000) :=
(br 154
(k 3 6 0x14633caf27622640931)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x1008100001c5d10b1010020100800000000000000000) :=
(br 159
(k 5 9 0x3694514104abe93515e13b4d4b5135102518b58c51262d4394b92c449cc1)
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x8100001c5d10b1010020100800000000000000000) :=
(br 172
closed0_221
closed0_229)

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x8100001c5d10b1010000100800000000000000000) :=
(br 89
closed0_216
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x1004002200c000000010000000000000000000, 0x8100001c5d10b1010000000800000000000000000) :=
(br 80
closed0_215
closed0_231)

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x10004002200c000000011000000000000000000, 0x8141001c5d10b1010020040800000000000000000) :=
(br 79
(k 4 8 0x5c936a0a4e33c08e5c92e21c4aca7)
(k 5 9 0x588b910e44c5193d19a19e19e5893d1825e83045c9274ac5e88714624c8b))

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x10004002200c000000011000000000000000000, 0x8101001c5d10b1010020040800000000000000000) :=
(br 154
(k 2 3 0x1d4538cf)
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x10004002200c000000011000000000000000000, 0x8101001c5d10b1010000040800000000000000000) :=
(br 89
(k 5 11 0x2264f45e89b1262e46785654917a2e4679620b915c9709394e44cad8bd19e4f8a3)
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x10004002200c000100010000000000000000000, 0x8141001c5d10b10100260c1800000000000000000) :=
(br 77
(k 4 6 0xb12b230442c5388110e214ef)
(k 5 10 0x49c5b87510233c17a588c105b8ea33c334b10bca28a34ac2bc428c111632913))

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x10004002200c000010010000000000000000000, 0x8141001c5d10b10101260c1800000000000000000) :=
(br 91
(k 2 2 0x4744f52b)
(k 5 10 0x6687b1460af12e3986a8f628cbd0bd1463bc8d91602f45d564c122633c5251b1de4a88e88d8f52f493))

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8141001c5d10b10101360c1800000000000000000) :=
(br 162
(k 1 1 0xbd)
(k 5 14 0x24c698498585595b4ba8d54cc07315e524b89653bc45aa64fc5e8931aaab85383bca714246d2b1aa44c7f))

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8141001c5d10b10101260c1800000000000000000) :=
(br 88
closed0_237
closed0_238)

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8141001c5d10b10100260c1800000000000000000) :=
(br 92
closed0_236
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8141001c5d10b1010026041800000000000000000) :=
(br 79
(k 5 10 0x1725143783a885a4e1424b8a294e2dc5c98216b10e25cb114e1bc7905c982408a28d517a2bc85)
closed0_240)

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010026041800000000000000000) :=
(br 154
(k 4 8 0x1de1a48994517a19a518a7ab614e3549f)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010006041800000000000000000) :=
(br 89
(k 5 12 0xc112633c26c4b8c11ea1f4b10cf17425c608f218240846cc119e4a82c4ac97251945)
closed0_242)

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010002041800000000000000000) :=
(br 86
(k 4 8 0x4a8d50da24c5b8d319a0d315e1d46d145334b9)
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010000041800000000000000000) :=
(br 85
(k 5 8 0xa313e4d45c422c59962204c116e14642c5092726a66895)
closed0_244)

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010000040800000000000000000) :=
(br 72
closed0_235
closed0_245)

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x10004002200c000000010000000000000000000, 0x8101001c5d10b1010000000800000000000000000) :=
(br 78
(k 5 11 0x30429c58ae25941886d172226a08b886d1aa5988115b28a1a535)
closed0_246)

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x18911001c5d10b1010430004c00000000000000000) :=
(br 114
(k 5 9 0x2ae4cc3f8af1560842a62ac7a8af5e5551421362bc7a8aa90b2464cc8d8d63353d)
(k 5 11 0x11f204b892715e6694f2261022e4939130b24f5570cd1fc33491))

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x18911001c5d10b1010030004c00000000000000000) :=
(br 94
(k 3 7 0x5148589314229c99891)
closed0_248)

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x18911001c5d10b1010020004c00000000000000000) :=
(br 88
(k 5 9 0x1ea2f42a68f93b25a49cabb120698e65e8c51ca2ad5905923a22555)
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x8911001c5d10b1010020004c00000000000000000) :=
(br 164
(k 5 9 0xf504d92255cb12aa3343f8c69d9214102668a717223627caa8b9394c5)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x8911001c5d10b1010020004800000000000000000) :=
(br 70
(k 5 9 0x24e0cd15ea4845226918bd0c50ee7282ac9b1122f4b1)
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x8111001c5d10b1010020004800000000000000000) :=
(br 159
(k 5 9 0x13639455a665144888b12725a0ea5789344c15e999571563d44888d93649cb1)
closed0_252)

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x8111001c5d10b1010000004800000000000000000) :=
(br 89
(k 5 15 0x7226c5ec7a8b605d0b2275132922c47a8771265644d9222bc5c945)
closed0_253)

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x4002200c000000010000000000000000000, 0x8111001c5d10b1010000000800000000000000000) :=
(br 74
(k 5 13 0x2665f4ef15923e44c8e8bd166334810a488b1a62bccd17a2cc898a724e1fd1b13309395e2cc62a7e33545)
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x104002200c000100001400000000000000000, 0x8100001c5d10b1010000010801000000000000000) :=
(br 103
(k 3 7 0x5049592323a5849a8ad)
(k 5 13 0x668204ba9232f4928ad2c4358282608ea2049f09f2ec4385045ea4e21c4d93519a338a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x104002200c000000001400000000000000000, 0x8100001c5d10b1010000010801000000000000000) :=
(br 92
closed0_256
(k 4 8 0x49c4b96f2a64ec1762ac2ec578d225cc10721651d))

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x104002200c000000001400000000000000000, 0x8100001c5d10b1010000010800000000000000000) :=
(br 60
(k 4 12 0x59873172608cf0fea49793124f49a971)
closed0_257)

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x4002200c000000001400000000000000000, 0x8100001c5d10b1010000010800000000000000000) :=
(br 144
closed0_258
(k 5 9 0xcd11d236174126598a13345785d89f17a2cc491aa2e549))

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x4002200c000000003000000000000000000, 0xc100021c5d10b1014000050d00000000000000000) :=
(br 88
(k 5 8 0x988a72d224642c438a71ae5584851d2622ec26c778d7176558d51a42f45a86519a35479)
(k 5 11 0x3662bc9893316647c5e85e9aa1e43543343ca161aa4d83b8971ae3547f204c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x4002200c000000003000000000000000000, 0xc100021c5d10b1014000010d00000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_260)

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x4002200c000000003000000000000000000, 0x8100021c5d10b1014000010d00000000000000000) :=
(br 162
(k 4 8 0x2864ed491332c247c8ea823545e931)
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x4002200c000000003000000000000000000, 0x8100001c5d10b1014000010d00000000000000000) :=
(br 141
(k 4 8 0xc128229c8f93f1424d531)
closed0_262)

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x4002200c000000003000000000000000000, 0x8100001c5d10b1014000010c00000000000000000) :=
(br 68
(k 4 11 0x27e05388b3046b95619450a423bc6691b)
closed0_263)

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x10000004002200c000200001000000000000000000, 0x8100001c5d10b1014000912c80000000000000000) :=
(br 160
(k 5 13 0x939612363542f4a98ef27a254908af1532cc8d83549188e559821aa5c935)
(k 5 12 0x11d0a98ee49d592ea4d42c4a989b21633c5c815627c588af17260a4e4f4a993147521))

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x10000004002200c000200001000000000000000000, 0x8100001c5d10b1014000812c80000000000000000) :=
(br 80
(k 0 0 0x0)
closed0_265)

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x18100001c5d10b1014000912d80800000000000000) :=
(br 147
(k 5 13 0xa092109f1aa5c8790484ab16626c988b12fa2e4c11aa27d590c12b22e4af)
(k 4 10 0xde2bd59172608cf0fe4d4858d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x18100001c5d10b1014000912d80000000000000000) :=
(br 59
(k 5 9 0x3542f477ab217a204bea4248c17a204a28d513e17a4a8af564c1)
closed0_267)

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x18100001c5d10b1014000812d80000000000000000) :=
(br 80
(k 4 6 0xb393e24e5a4ab2365e8b9)
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x18100001c5d10b1014000812c80000000000000000) :=
(br 68
(k 5 11 0xab2364fc4e91d1aa0fe2bc378ee2e422c858a188b1de47c2865586528247d453042c4771422e521)
closed0_269)

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x8100001c5d10b1014000812c80000000000000000) :=
(br 164
closed0_266
closed0_270)

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x8100001c5d10b1014000012c80000000000000000) :=
(br 83
(k 4 8 0xab07a93e1dc4a8af1668e8d5)
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x4002200c000200001000000000000000000, 0x8100001c5d10b1014000012c00000000000000000) :=
(br 67
(k 3 7 0xb14fc5791f4849a8d5)
closed0_272)

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x104002200c000010001100000000000000000, 0x8100001c5d10b1014200012c00000000000000000) :=
(br 46
(k 3 6 0x1eaa49695ac9f8d7)
(k 5 13 0x5248e8f513e22c8f83911d24642cbd042cbd584b919a0bd56466aa60bd12ca98a72b42f525))

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x4002200c000010001100000000000000000, 0x8100001c5d10b1014200012c00000000000000000) :=
(br 144
closed0_274
(k 5 14 0x11629c4d815e524ef27e2b28fa4e29c4b88b1ea5587312a11f3bd1b))

set_option maxHeartbeats 8000000 in
private theorem closed0_276 : ClosedState 0 238 (0x1800004002200c000010001000000000000000000, 0x8100001c5d10b1014200012d00000000000000000) :=
(br 172
(k 5 11 0x9891f0ee2b43bc9391f15a6a8690bd1563343a8d50722bc988b958448553)
(k 4 8 0x16b1ea2bcd492308d92323e42d6b24e48549))

set_option maxHeartbeats 8000000 in
private theorem closed0_277 : ClosedState 0 238 (0x1001000004002200c000010001000000000000000000, 0x200008900003c5d10b1014200012d00000000000000000) :=
(br 49
(k 5 8 0xb085989714633cbd1211722d8a88731ca484770ef2422e51f)
(k 5 9 0x2462663bc91aae54ca190b0d51728f8728af1ae2f4156568d50ee26c2acb330581))

set_option maxHeartbeats 8000000 in
private theorem closed0_278 : ClosedState 0 238 (0x1001000004002200c000010001000000000000000000, 0x8900003c5d10b1014200012d00000000000000000) :=
(br 181
(k 5 11 0x9093129250c8593b16f6ec2e4909491668f88f9271a448cb9ac215147d53)
closed0_277)

set_option maxHeartbeats 8000000 in
private theorem closed0_279 : ClosedState 0 238 (0x1001000004002200c000010001000000000000000000, 0x8900001c5d10b1014200012d00000000000000000) :=
(br 137
(k 4 8 0x17235cb08c10d22c655d53161172598af)
closed0_278)

set_option maxHeartbeats 8000000 in
private theorem closed0_280 : ClosedState 0 238 (0x1000004002200c000010001000000000000000000, 0x1008900001c5d10b1015200012d00000000000000000) :=
(br 144
(k 4 10 0xb49490559ca0e4578cf1025456b0779729197d)
(k 5 9 0xb31162747285e93b15e19a50d490d233c59ad61662f57d))

set_option maxHeartbeats 8000000 in
private theorem closed0_281 : ClosedState 0 238 (0x1000004002200c000010001000000000000000000, 0x1008900001c5d10b1014200012d00000000000000000) :=
(br 96
(k 4 7 0x4ec8f8a78ae97549ca1a462762545e8cd1aa605a1)
closed0_280)

set_option maxHeartbeats 8000000 in
private theorem closed0_282 : ClosedState 0 238 (0x1000004002200c000010001000000000000000000, 0x8900001c5d10b1014200012d00000000000000000) :=
(br 172
closed0_279
closed0_281)

set_option maxHeartbeats 8000000 in
private theorem closed0_283 : ClosedState 0 238 (0x1000004002200c000010001000000000000000000, 0x8100001c5d10b1014200012d00000000000000000) :=
(br 159
closed0_276
closed0_282)

set_option maxHeartbeats 8000000 in
private theorem closed0_284 : ClosedState 0 238 (0x200000104002200c000010001000000000000000000, 0x9100001c5d10b1014200012d00000000000000000) :=
(br 63
(k 4 11 0xa190b19a2cc7a9022acb591355c5651f)
(k 5 9 0x55c3e8cd1562f44fd6f07a8e62e4668771572043e93605794e0e616d0b226ab8630bd4fd43))

set_option maxHeartbeats 8000000 in
private theorem closed0_285 : ClosedState 0 238 (0x104002200c000010001000000000000000000, 0x209300001c5d10b1014200012d00000000000000000) :=
(br 92
(k 5 10 0x24e33c6681565e8af50cab9331de9184b8ad09685925)
(k 5 11 0x14905ac53a56a49692264cd1d03fab233c669511de918f50210bd24647d6b27e5f4ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_286 : ClosedState 0 238 (0x104002200c000010001000000000000000000, 0x209100001c5d10b1014200012d00000000000000000) :=
(br 157
(k 3 5 0x535652516f23a5689b)
closed0_285)

set_option maxHeartbeats 8000000 in
private theorem closed0_287 : ClosedState 0 238 (0x104002200c000010001000000000000000000, 0x9100001c5d10b1014200012d00000000000000000) :=
(br 169
closed0_284
closed0_286)

set_option maxHeartbeats 8000000 in
private theorem closed0_288 : ClosedState 0 238 (0x1000000004002200c000010001000000000000000000, 0x10009100101c5d10b1014200012d00000000000000000) :=
(br 169
(k 5 12 0x34e5ec8991f29e1363bc8993b17a53cb318933417a6a972276182ca8ab1723346a8bd2b49293f)
(k 4 8 0x6a84912a2042bc3b8fa09b3545ea7642c42d49))

set_option maxHeartbeats 8000000 in
private theorem closed0_289 : ClosedState 0 238 (0x1000000004002200c000010001000000000000000000, 0x9100101c5d10b1014200012d00000000000000000) :=
(br 176
(k 4 7 0x53c3e97327a13330eab94f2e6a990b)
closed0_288)

set_option maxHeartbeats 8000000 in
private theorem closed0_290 : ClosedState 0 238 (0x4002200c000010001000000000000000000, 0x40001009100101c5d10b1014200012d00000000000000000) :=
(br 64
(k 5 9 0x2264ec8e82f48b13a46c2f4c12266a85e91d50c46c474b91823347d)
(k 5 7 0x18233425c5797a2cc7288e8d511b19a2acab9535245d))

set_option maxHeartbeats 8000000 in
private theorem closed0_291 : ClosedState 0 238 (0x4002200c000010001000000000000000000, 0x1009100101c5d10b1014200012d00000000000000000) :=
(br 190
(k 3 4 0x8f9aa58481)
closed0_290)

set_option maxHeartbeats 8000000 in
private theorem closed0_292 : ClosedState 0 238 (0x4002200c000010001000000000000000000, 0x9100101c5d10b1014200012d00000000000000000) :=
(br 172
closed0_289
closed0_291)

set_option maxHeartbeats 8000000 in
private theorem closed0_293 : ClosedState 0 238 (0x4002200c000010001000000000000000000, 0x9100001c5d10b1014200012d00000000000000000) :=
(br 144
closed0_287
closed0_292)

set_option maxHeartbeats 8000000 in
private theorem closed0_294 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8140041c5d10b1094270012c10000000000000000) :=
(br 94
(k 5 9 0x11309388214d212e454c6a8f217429e2e91312a24607254c48d412e44ba42284890ab28a5250b)
(k 4 6 0x9193d1724ec9984ecb929229d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_295 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100041c5d10b1094270012c10000000000000000) :=
(br 154
(k 5 15 0x2561131466b8c28565735844cc9d90b28259c9397a26d212a63a8a72e4a48d5)
closed0_294)

set_option maxHeartbeats 8000000 in
private theorem closed0_296 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100001c5d10b1094270012c10000000000000000) :=
(br 142
(k 5 10 0xb097521625c9897a16b22424244c895044b93112a0918baa48d52b2538909312e4c1)
closed0_295)

set_option maxHeartbeats 8000000 in
private theorem closed0_297 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100001c5d10b1014270012c10000000000000000) :=
(br 103
(k 3 4 0xbd26253cb9)
closed0_296)

set_option maxHeartbeats 8000000 in
private theorem closed0_298 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100001c5d10b1014270012c00000000000000000) :=
(br 64
(k 5 10 0x1ea0329ea3a850477a42538938b90472cea08ef27e558953049a89d)
closed0_297)

set_option maxHeartbeats 8000000 in
private theorem closed0_299 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100001c5d10b1014250012c00000000000000000) :=
(br 89
(k 5 8 0xab15c4b87f19e23a5381d45245c89b474c126a4089d)
closed0_298)

set_option maxHeartbeats 8000000 in
private theorem closed0_300 : ClosedState 0 238 (0x4002200c000000081000000000000000000, 0x8100001c5d10b1014210012c00000000000000000) :=
(br 90
(k 5 8 0x1230bd564328793045642682124a2846797215947481)
closed0_299)

set_option maxHeartbeats 8000000 in
private theorem closed0_301 : ClosedState 0 238 (0x4002200c000000001200000000000000000, 0x8100001c5d10b10d4210092c82000000000000000) :=
(br 64
(k 4 6 0x5e8ab14e47c2922f49f9566089d)
(k 5 10 0x10b0e2268d527e2e8b91210e248c508632161ac9897a15610b16628cbd4849186a86b12a1744847930475))

set_option maxHeartbeats 8000000 in
private theorem closed0_302 : ClosedState 0 238 (0x4002200c000000001200000000000000000, 0x8100001c5d10b10d4210092c80000000000000000) :=
(br 61
(k 4 8 0x5d1422e4ab1aa0961aa608ea2742ac7f)
closed0_301)

set_option maxHeartbeats 8000000 in
private theorem closed0_303 : ClosedState 0 238 (0x4002200c000000001200000000000000000, 0x8100001c5d10b1094210092c80000000000000000) :=
(br 102
(k 3 4 0xe242c9a8a1)
closed0_302)

set_option maxHeartbeats 8000000 in
private theorem closed0_304 : ClosedState 0 238 (0x4002200c000000001200000000000000000, 0x8100001c5d10b1014210092c80000000000000000) :=
(br 103
(k 3 6 0x24a1c433853a62354b9)
closed0_303)

set_option maxHeartbeats 8000000 in
private theorem closed0_305 : ClosedState 0 238 (0x4002200c000000001010000000000000000, 0x8100001c5d10b1015210092e80000000000000000) :=
(br 144
(k 5 12 0x42cbd26a2b4ab16626c4b8a703d33c42d2506519e3d44d86793f494e28538cf2b541)
(k 4 8 0x17a35c598ab19a33c4b8a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_306 : ClosedState 0 238 (0x4002200c000000001010000000000000000, 0x8100001c5d10b1014210092e80000000000000000) :=
(br 96
(k 5 11 0xa4136a48b95ac16b57cd994e47c3fa822f449cac91d1d4ab0a0a4e25c4d90b13a394cd)
closed0_305)

set_option maxHeartbeats 8000000 in
private theorem closed0_307 : ClosedState 0 238 (0x4002200c000000001002000000000000000, 0x8100001c5d10b10d4270092e90000000000000000) :=
(br 75
(k 2 3 0x15e608b9)
(k 5 15 0x989720ef23e4cca9ab20e49183fa6217a4d4c0a425582acc126c4e82f46a86f13a394b928c3b895))

set_option maxHeartbeats 8000000 in
private theorem closed0_308 : ClosedState 0 238 (0x4002200c000000001002000000000000000, 0x8100001c5d10b10d4250092e90000000000000000) :=
(br 89
(k 3 4 0x692420ba5e89d)
closed0_307)

set_option maxHeartbeats 8000000 in
private theorem closed0_309 : ClosedState 0 238 (0x4002200c000000001002000000000000000, 0x8100001c5d10b10d4210092e90000000000000000) :=
(br 90
(k 2 2 0x304ab)
closed0_308)

set_option maxHeartbeats 8000000 in
private theorem closed0_310 : ClosedState 0 238 (0x4002200c000000001002000000000000000, 0x8100001c5d10b1094210092e90000000000000000) :=
(br 102
(k 0 0 0x0)
closed0_309)

set_option maxHeartbeats 8000000 in
private theorem closed0_311 : ClosedState 0 238 (0x4002200c000000001002000000000000000, 0x8100001c5d10b1014210092e90000000000000000) :=
(br 103
(k 0 0 0x0)
closed0_310)

set_option maxHeartbeats 8000000 in
private theorem closed0_312 : ClosedState 0 238 (0x4002200c000002001000000000000000000, 0x8100001c5d10b10d4270a9ee92000000000000000) :=
(br 144
(k 5 11 0x59c5c9490919823945785ac26982388a10470e23a90b2f477817a124752e42e8ad23a1fd35)
(k 4 6 0x29226c419de10b2f48e8ba1ca2f531))

set_option maxHeartbeats 8000000 in
private theorem closed0_313 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4270a9ee92000000000000000) :=
(br 85
closed0_312
(k 1 1 0xbd))

set_option maxHeartbeats 8000000 in
private theorem closed0_314 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4270a96e92000000000000000) :=
(br 75
(k 4 8 0x7785ea424487f03bcab0ba1e4579823a913)
closed0_313)

set_option maxHeartbeats 8000000 in
private theorem closed0_315 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4270296e92000000000000000) :=
(br 83
(k 4 8 0x564164d51721a43a923304ab)
closed0_314)

set_option maxHeartbeats 8000000 in
private theorem closed0_316 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4270096e92000000000000000) :=
(br 81
(k 4 8 0x9397a3a85e85712e29c6b8e54c4b9)
closed0_315)

set_option maxHeartbeats 8000000 in
private theorem closed0_317 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4270092e92000000000000000) :=
(br 74
(k 3 5 0x5088915e28cbd)
closed0_316)

set_option maxHeartbeats 8000000 in
private theorem closed0_318 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4250092e92000000000000000) :=
(br 89
(k 4 10 0x14913617c7f0fa1c43a8ba1725e89d)
closed0_317)

set_option maxHeartbeats 8000000 in
private theorem closed0_319 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b10d4210092e92000000000000000) :=
(br 90
(k 4 9 0x17a8e84d27e42c918ef304ab)
closed0_318)

set_option maxHeartbeats 8000000 in
private theorem closed0_320 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1094210092e92000000000000000) :=
(br 102
(k 2 2 0x47d1d)
closed0_319)

set_option maxHeartbeats 8000000 in
private theorem closed0_321 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1014210092e92000000000000000) :=
(br 103
(k 3 7 0x6b23e1bc578b32f4b9)
closed0_320)

set_option maxHeartbeats 8000000 in
private theorem closed0_322 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1014210092e90000000000000000) :=
(br 61
closed0_311
closed0_321)

set_option maxHeartbeats 8000000 in
private theorem closed0_323 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1014210092e80000000000000000) :=
(br 64
closed0_306
closed0_322)

set_option maxHeartbeats 8000000 in
private theorem closed0_324 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1014210092c80000000000000000) :=
(br 69
closed0_304
closed0_323)

set_option maxHeartbeats 8000000 in
private theorem closed0_325 : ClosedState 0 238 (0x4002200c000000001000000000000000000, 0x8100001c5d10b1014210092c00000000000000000) :=
(br 67
(k 5 10 0x33c728858851ae474811de1214ac6796108e0ef2ac67a9e29ea08e54c4b9)
closed0_324)

set_option maxHeartbeats 8000000 in
private theorem closed0_326 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10f1050400091e10000000000000000) :=
(br 62
(k 3 4 0xc11761b529)
(k 5 11 0x252304182948ab5644a46aa2658c06915a354899621cd2953c0b74a4b121c4a49b0315292c527))

set_option maxHeartbeats 8000000 in
private theorem closed0_327 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10f1010400091e10000000000000000) :=
(br 102
(k 0 0 0x0)
closed0_326)

set_option maxHeartbeats 8000000 in
private theorem closed0_328 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10f1010000091e10000000000000000) :=
(br 94
(k 3 4 0x15635c8d8d5)
closed0_327)

set_option maxHeartbeats 8000000 in
private theorem closed0_329 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10f1010000091c10000000000000000) :=
(br 69
(k 4 6 0x334484bd0de1622f47b0d72ac4845e91f1ea33493)
closed0_328)

set_option maxHeartbeats 8000000 in
private theorem closed0_330 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10f1010000011c10000000000000000) :=
(br 79
(k 5 14 0x1620ea5fc4586a8b726c578aa21c7a87d0d3182314694a45d8bd0d517a35cab)
closed0_329)

set_option maxHeartbeats 8000000 in
private theorem closed0_331 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10b1010000011c10000000000000000) :=
(br 114
(k 2 3 0x21c558c1)
closed0_330)

set_option maxHeartbeats 8000000 in
private theorem closed0_332 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10b1010000011c00000000000000000) :=
(br 64
(k 5 12 0x3bc9f9251162b45d8b516115a1a65445696e2ac5a92517616a174bd0ab2824a42e8f6908d5)
closed0_331)

set_option maxHeartbeats 8000000 in
private theorem closed0_333 : ClosedState 0 238 (0x4002200c000000100100000000000000000, 0x8100001c5d10b1010000011800000000000000000) :=
(br 70
(k 5 12 0x485291822f44e8908cd15a2f4810948ab0d69093d10e35c628bd27c728d5)
closed0_332)

set_option maxHeartbeats 8000000 in
private theorem closed0_334 : ClosedState 0 238 (0x4002200c000000000510000000000000000, 0x8100001c5d10b10100001d5800000000000000000) :=
(br 106
(k 0 0 0x0)
(k 5 12 0x2dc2dc6b93619c5d8a70c12b418225c2e89b4848f8f51ae5585105da520e52c4568ab13635cc124c334a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_335 : ClosedState 0 238 (0x104002200c000000000500000000000000000, 0x8101001c5d10b10100001d5810800000000000000) :=
(br 169
(k 4 10 0x2ac12e398a70f2624b897d1562c4bd)
(k 5 9 0xa19562c4c121634c498474338692e40972bcab304308792f42465e9711de4fce5))

set_option maxHeartbeats 8000000 in
private theorem closed0_336 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8101001c5d10b10100001d5810800000000000000) :=
(br 144
closed0_335
(k 3 4 0x9191f0c61562c4bd))

set_option maxHeartbeats 8000000 in
private theorem closed0_337 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b10100001d5810800000000000000) :=
(br 148
(k 5 13 0x28a4cc6986985d24a368a30b2578ad1aa314154698bb156498629230af12613c31982728f5)
closed0_336)

set_option maxHeartbeats 8000000 in
private theorem closed0_338 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b10100001d5810000000000000000) :=
(br 59
(k 4 9 0x18a94835c971761f45785716e608d5)
closed0_337)

set_option maxHeartbeats 8000000 in
private theorem closed0_339 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b10100001d5800000000000000000) :=
(br 64
closed0_334
closed0_338)

set_option maxHeartbeats 8000000 in
private theorem closed0_340 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b1010000155800000000000000000) :=
(br 79
(k 5 14 0x15e25c9e82ac2b8932bd210d509e338908f21fc02795e16c3ca42608d710e3545e8f512e5c8a3)
closed0_339)

set_option maxHeartbeats 8000000 in
private theorem closed0_341 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b1010000151800000000000000000) :=
(br 74
(k 5 12 0xc4a7e2dca9893acea294923a33417a4089f0ca031292a291d54c58a42608ab)
closed0_340)

set_option maxHeartbeats 8000000 in
private theorem closed0_342 : ClosedState 0 238 (0x4002200c000000000500000000000000000, 0x8100001c5d10b1010000111800000000000000000) :=
(br 78
(k 2 3 0x22630529)
closed0_341)

set_option maxHeartbeats 8000000 in
private theorem closed0_343 : ClosedState 0 238 (0x1004002200c000010002100000000000000000, 0x8100021c5d10b1010002111c00004000000000000) :=
(br 69
(k 3 4 0xaf3bc9f8f5)
(k 5 13 0x10e2460791aa6b91d524899651767793b18209f1466b89b2f608115a9087d2f6608bb1ea9f8b5))

set_option maxHeartbeats 8000000 in
private theorem closed0_344 : ClosedState 0 238 (0x4002200c000010002100000000000000000, 0x8100021c5d10b1010002111c00004000000000000) :=
(br 148
closed0_343
(k 4 9 0xbd14927e44c27e2f5593129197124a908d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_345 : ClosedState 0 238 (0x4002200c000010002100000000000000000, 0x8100021c5d10b1010002111c00000000000000000) :=
(br 50
(k 5 11 0x2665c40ef27eca921154292779211f444c908bb1aa8e8f516a94895)
closed0_344)

set_option maxHeartbeats 8000000 in
private theorem closed0_346 : ClosedState 0 238 (0x4002200c000010002100000000000000000, 0x8100001c5d10b1010002111c00000000000000000) :=
(br 141
(k 4 9 0x578d51a63045a92d27e3d529)
closed0_345)

set_option maxHeartbeats 8000000 in
private theorem closed0_347 : ClosedState 0 238 (0x4002200c000010002100000000000000000, 0x8100001c5d10b1010000111c00000000000000000) :=
(br 85
(k 4 8 0x5ea424a51d29e21c6b8bb)
closed0_346)

set_option maxHeartbeats 8000000 in
private theorem closed0_348 : ClosedState 0 238 (0x4002200c000000002100000000000000000, 0x8101001c5d10b1010010111c00000000000000000) :=
(br 144
(k 5 13 0xaf14e5e8cd09724627c9f89b05216c5d8ad16a1334744dac24083d51f2464fcab)
(k 4 8 0x4f95a3545589b15e9f8cd))

set_option maxHeartbeats 8000000 in
private theorem closed0_349 : ClosedState 0 238 (0x4002200c000000002100000000000000000, 0x8100001c5d10b1010010111c00000000000000000) :=
(br 148
(k 3 6 0x13642d2129e9f913)
closed0_348)

set_option maxHeartbeats 8000000 in
private theorem closed0_350 : ClosedState 0 238 (0x4002200c000000002100000000000000000, 0x8100001c5d10b1010000111c00000000000000000) :=
(br 88
closed0_347
closed0_349)

set_option maxHeartbeats 8000000 in
private theorem closed0_351 : ClosedState 0 238 (0x4002200c000000008300000000000000000, 0x8100001c5d10b1010010113c10000000000000000) :=
(br 92
(k 5 12 0x9d91f484368d32dc2d81e42286913e135592fa2268e90b2f4558d5)
(k 5 9 0x6986f2365e8d51de4a44a46a91d1ea4f829c8f90b484ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_352 : ClosedState 0 238 (0x4002200c000000008300000000000000000, 0x8100001c5d10b1010000113c10000000000000000) :=
(br 88
(k 5 9 0x25ab29085c86686d2bc3b9de0349721cd2117a355570b60b616e6152125a4751f)
closed0_351)

set_option maxHeartbeats 8000000 in
private theorem closed0_353 : ClosedState 0 238 (0x4002200c000000008300000000000000000, 0x8100001c5d10b1010000113c00000000000000000) :=
(br 64
(k 5 10 0x58a424a4668969de1812aa4fc2dd1305b8ab50d8314e90aae0bd16e44d2123a8f85b)
closed0_352)

set_option maxHeartbeats 8000000 in
private theorem closed0_354 : ClosedState 0 238 (0x4002200c000002000300000000000000000, 0x8100001c5d10b181000031fc00000000000000000) :=
(br 88
(k 5 13 0x23a1c5552e4579511ea4fc5243893f305210c14a43f8909872461a4bb)
(k 5 13 0x1731022525cc538751722b4778388b71722487f07116e2bc2b28e8b715e4a4778fa2e982908d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_355 : ClosedState 0 238 (0x4002200c000002000300000000000000000, 0x8100001c5d10b181000011fc00000000000000000) :=
(br 81
(k 0 0 0x0)
closed0_354)

set_option maxHeartbeats 8000000 in
private theorem closed0_356 : ClosedState 0 238 (0x4002200c000002000300000000000000000, 0x8100001c5d10b101000011fc00000000000000000) :=
(br 107
(k 3 7 0x15e12c248811464fd21)
closed0_355)

set_option maxHeartbeats 8000000 in
private theorem closed0_357 : ClosedState 0 238 (0x4002200c000002000300000000000000000, 0x8100001c5d10b101000011bc00000000000000000) :=
(br 74
(k 0 0 0x0)
closed0_356)

set_option maxHeartbeats 8000000 in
private theorem closed0_358 : ClosedState 0 238 (0x4002200c000000080300000000000000000, 0x8100001c5d10b101000235fc10004000000000000) :=
(br 144
(k 5 13 0x52424982049c711b4108670d25e8c11ea15a2f4368ef1bc1d45e89396e2ec53a462c4b9)
(k 4 9 0xb10d617234c5b0923043d47f28a9493d))

set_option maxHeartbeats 8000000 in
private theorem closed0_359 : ClosedState 0 238 (0x4002200c000000080300000000000000000, 0x8100001c5d10b101000235fc10000000000000000) :=
(br 50
(k 3 5 0x9484ecc11a69093d)
closed0_358)

set_option maxHeartbeats 8000000 in
private theorem closed0_360 : ClosedState 0 238 (0x4002200c000000080300000000000000000, 0x8100001c5d10b101000235fc00000000000000000) :=
(br 64
(k 5 12 0xc12262c4b918a54c23a624c11623140650b6608d3484b486d14e9d8d2051527484c11ae7a92d)
closed0_359)

set_option maxHeartbeats 8000000 in
private theorem closed0_361 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100201c5d10b10100023ffc00000000000000000) :=
(br 148
(k 4 7 0xd30c12dc5d8d749c958d5)
(k 5 12 0xb10fe0810ca1e45d8ad47416e204369721e42e97a08123a1ec2488e1442e8790b0902608d32c521))

set_option maxHeartbeats 8000000 in
private theorem closed0_362 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b10100023ffc00000000000000000) :=
(br 145
(k 3 6 0x504948ef15e608d5)
closed0_361)

set_option maxHeartbeats 8000000 in
private theorem closed0_363 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b10100023dfc00000000000000000) :=
(br 77
(k 5 14 0x12901884f19a194812523bd21304b71290f50fe34c248b919a16c57873484b1069a4235c750b1314484e5)
closed0_362)

set_option maxHeartbeats 8000000 in
private theorem closed0_364 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b101000235fc00000000000000000) :=
(br 79
closed0_360
closed0_363)

set_option maxHeartbeats 8000000 in
private theorem closed0_365 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b101000235bc00000000000000000) :=
(br 74
(k 2 3 0x236194c1)
closed0_364)

set_option maxHeartbeats 8000000 in
private theorem closed0_366 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b101000231bc00000000000000000) :=
(br 78
(k 1 1 0x141)
closed0_365)

set_option maxHeartbeats 8000000 in
private theorem closed0_367 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b101000211bc00000000000000000) :=
(br 81
(k 5 9 0x35c578d32dc5897207f3141ae204b71623146a97227529)
closed0_366)

set_option maxHeartbeats 8000000 in
private theorem closed0_368 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b101000011bc00000000000000000) :=
(br 85
closed0_357
closed0_367)

set_option maxHeartbeats 8000000 in
private theorem closed0_369 : ClosedState 0 238 (0x4002200c000000000300000000000000000, 0x8100001c5d10b1010000113c00000000000000000) :=
(br 75
closed0_353
closed0_368)

set_option maxHeartbeats 8000000 in
private theorem closed0_370 : ClosedState 0 238 (0x4002200c000000004100000000000000000, 0x8100001c5d10b1010000153e00000000000000000) :=
(br 144
(k 5 8 0x26c8e84b82d27c2d4bd0af1cc0ba5b8ca13627c5e8ce8e6195530c11a609b304699022acb1)
(k 5 13 0x13625a778cd2040a715a2ecbd13e26c66902a291b11b5248e87f))

set_option maxHeartbeats 8000000 in
private theorem closed0_371 : ClosedState 0 238 (0x4002200c000000004100000000000000000, 0x8100001c5d10b1010000113e00000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_370)

set_option maxHeartbeats 8000000 in
private theorem closed0_372 : ClosedState 0 238 (0x4002200c000000088100000000000000000, 0x8100001c5d10b1010000117e00000000000000000) :=
(br 159
(k 5 9 0x2763d43790b226608b90ab21634c810d310242c899491aa50559)
(k 4 9 0x564a29130d22045c8b717a2262146a8d316e2f567))

set_option maxHeartbeats 8000000 in
private theorem closed0_373 : ClosedState 0 238 (0x4002200c0000000a0100000000000000000, 0x8100001c5d10b101000011fe10000000000000000) :=
(br 85
(k 4 8 0x7a8b10d2354968af07b29cc1)
(k 5 12 0x778b106a9820d22bc2bc34a4e29c5b8f51725884ecc11622dd1310e9482dc24860ade3d4a9a522e521))

set_option maxHeartbeats 8000000 in
private theorem closed0_374 : ClosedState 0 238 (0x4002200c0000000a0100000000000000000, 0x8100001c5d10b101000011fe00000000000000000) :=
(br 64
(k 3 5 0x928f50b14b45b93b)
closed0_373)

set_option maxHeartbeats 8000000 in
private theorem closed0_375 : ClosedState 0 238 (0x1004002200c000000080100000000000000000, 0x8100101c5d10b101040293fe22000000000000000) :=
(br 149
(k 4 9 0x5882763d457a9e5b8b915a274a3)
(k 5 13 0x514af3046a8304579626984b4d71ea2bc698bb1de1dc7289d28c2ec6096e0d72e44e8ad1aa17487))

set_option maxHeartbeats 8000000 in
private theorem closed0_376 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100101c5d10b101040293fe22000000000000000) :=
(br 148
closed0_375
(k 2 3 0x3d46993d))

set_option maxHeartbeats 8000000 in
private theorem closed0_377 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100101c5d10b101000293fe22000000000000000) :=
(br 94
(k 0 0 0x0)
closed0_376)

set_option maxHeartbeats 8000000 in
private theorem closed0_378 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000293fe22000000000000000) :=
(br 144
(k 4 7 0x5d8c11ea94819cbb16e5c8304d3176408bd)
closed0_377)

set_option maxHeartbeats 8000000 in
private theorem closed0_379 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000293fe02000000000000000) :=
(br 65
(k 5 11 0x5245d0ea394358ad4a4408d517a12718a4745695e3d43c8bd1aa274b9)
closed0_378)

set_option maxHeartbeats 8000000 in
private theorem closed0_380 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000293fe00000000000000000) :=
(br 61
(k 5 13 0x123048cb15654910a4b4ef0a493353d2b4a45e8194248b1304698bd4842bc6f0c11aa34c3b8c50ce27481)
closed0_379)

set_option maxHeartbeats 8000000 in
private theorem closed0_381 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000093fe00000000000000000) :=
(br 85
(k 4 8 0x35caf2e45d8d510a27404f4845895e2e4c1)
closed0_380)

set_option maxHeartbeats 8000000 in
private theorem closed0_382 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000013fe00000000000000000) :=
(br 83
(k 5 11 0x5c8d25da42608b115605ea42609062661e45e8b92463d8242a09829e887)
closed0_381)

set_option maxHeartbeats 8000000 in
private theorem closed0_383 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b101000011fe00000000000000000) :=
(br 77
closed0_374
closed0_382)

set_option maxHeartbeats 8000000 in
private theorem closed0_384 : ClosedState 0 238 (0x4002200c000000080100000000000000000, 0x8100001c5d10b1010000117e00000000000000000) :=
(br 75
closed0_372
closed0_383)

set_option maxHeartbeats 8000000 in
private theorem closed0_385 : ClosedState 0 238 (0x4002200c000000008110000000000000000, 0x8100001c5d10b14100023d7e00000000000000000) :=
(br 65
(k 4 11 0x14123a0999213343191d17a5b85b16a60929)
(k 5 13 0x2a64fd2125a47c7296209590b2669092927650c4392d2c45b9a62422423bd5925a09581b55cc12dc9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_386 : ClosedState 0 238 (0x4002200c000000008110000000000000000, 0x8100001c5d10b14100021d7e00000000000000000) :=
(br 81
(k 3 5 0xd30ee1f4968d7)
closed0_385)

set_option maxHeartbeats 8000000 in
private theorem closed0_387 : ClosedState 0 238 (0x4002200c000000008110000000000000000, 0x8100001c5d10b14100001d7e00000000000000000) :=
(br 85
(k 5 11 0x11d04d8f50e247d2125211d2f4608f517c3d47f2c4438a3)
closed0_386)

set_option maxHeartbeats 8000000 in
private theorem closed0_388 : ClosedState 0 238 (0x4002200c000000008110000000000000000, 0x8100001c5d10b10100001d7e00000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_387)

set_option maxHeartbeats 8000000 in
private theorem closed0_389 : ClosedState 0 238 (0x4002200c000000008100000000000000000, 0x808100001c5d10b10100001d7e10880000000000000) :=
(br 94
(k 5 9 0x4cc5ac3e9432162ac0ce1e4b91821742765f4a09725b91347d21)
(k 5 11 0x1aa2141c8b70948b72c52102dc532c48f8c61562c844c7a815aac8f50ba2ad3f484b123a47ce5))

set_option maxHeartbeats 8000000 in
private theorem closed0_390 : ClosedState 0 238 (0x4002200c000000008100000000000000000, 0x808100001c5d10b10100001d7e10800000000000000) :=
(br 55
(k 5 7 0x1212f4778cd23a35410a948631ca1a61e43591d2f4b9)
closed0_389)

set_option maxHeartbeats 8000000 in
private theorem closed0_391 : ClosedState 0 238 (0x4002200c000000008100000000000000000, 0x8100001c5d10b10100001d7e10800000000000000) :=
(br 171
(k 5 10 0x5e8608558a30e6588b70b704acc12dcab27e2c43997a908d5)
closed0_390)

set_option maxHeartbeats 8000000 in
private theorem closed0_392 : ClosedState 0 238 (0x4002200c000000008100000000000000000, 0x8100001c5d10b10100001d7e10000000000000000) :=
(br 59
(k 4 8 0x908d50909291cc8d8d51465886f)
closed0_391)

set_option maxHeartbeats 8000000 in
private theorem closed0_393 : ClosedState 0 238 (0x4002200c000000008100000000000000000, 0x8100001c5d10b10100001d7e00000000000000000) :=
(br 64
closed0_388
closed0_392)

set_option maxHeartbeats 8000000 in
private theorem closed0_394 : ClosedState 0 238 (0x4002200c000002000100000000000000000, 0x8100001c5d10b14104001dfe00000000000000000) :=
(br 96
(k 5 9 0x58a3a4a42862785d20477a424f42bc3d4578ef0690e62dc8106921416e9393f4a5210ef4f49b)
(k 3 5 0x1ecaf10a204b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_395 : ClosedState 0 238 (0x4002200c000010000100000000000000000, 0x8100001c5d10b14104029dfe00000000000000000) :=
(br 77
(k 5 11 0xac82f87f2b22e443a5202dd493052917221c6b8493bc3982dc3d42f87f0b6ac87d07f17643a423bc81)
(k 5 8 0x6746b83945b15e9d8ce9ea5c8bb0e50ef2bc3953b05c89e49d3f25a3d529))

set_option maxHeartbeats 8000000 in
private theorem closed0_396 : ClosedState 0 238 (0x4002200c000010000100000000000000000, 0x8100001c5d10b14104021dfe00000000000000000) :=
(br 83
(k 5 11 0xee50cef0409821ae5780e6a48f51a62e4811a48f8608ee9084a4c11a61822dc369de1dd41)
closed0_395)

set_option maxHeartbeats 8000000 in
private theorem closed0_397 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b14104021dfe00000000000000000) :=
(br 88
closed0_396
(k 5 11 0xfca31821dc5a8ad09b0b292d4a48f87715e608b518a2b4ef))

set_option maxHeartbeats 8000000 in
private theorem closed0_398 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b14104001dfe00000000000000000) :=
(br 85
closed0_394
closed0_397)

set_option maxHeartbeats 8000000 in
private theorem closed0_399 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b10104001dfe00000000000000000) :=
(br 106
(k 4 9 0x1ae44c58829cc110a28c62a5247c568b5)
closed0_398)

set_option maxHeartbeats 8000000 in
private theorem closed0_400 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b10100001dfe00000000000000000) :=
(br 94
(k 5 10 0x418ab28a04f162398ab0ab2dc0c6398ab1622dd232e61740fa13c1d41e8ce608b920521)
closed0_399)

set_option maxHeartbeats 8000000 in
private theorem closed0_401 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b10100001d7e00000000000000000) :=
(br 75
closed0_393
closed0_400)

set_option maxHeartbeats 8000000 in
private theorem closed0_402 : ClosedState 0 238 (0x4002200c000000000100000000000000000, 0x8100001c5d10b1010000197e00000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_401)

set_option maxHeartbeats 8000000 in
private theorem closed0_403 : ClosedState 0 238 (0x12002000004002200c000000000000000000000000000, 0x800808100001c5d10b1010000011900000000000000000) :=
(br 175
(k 4 7 0x564a09330b28bd4c50b2465244853f)
(k 5 12 0x5e9ae898cd2665c8c11aa4a44d4c78c12a642cc3ab236e4b4949331ae58949))

set_option maxHeartbeats 8000000 in
private theorem closed0_404 : ClosedState 0 238 (0x12002000004002200c000000000000000000000000000, 0x808100001c5d10b1010000011900000000000000000) :=
(br 183
(k 4 6 0x11338a9495f27e17735d21)
closed0_403)

set_option maxHeartbeats 8000000 in
private theorem closed0_405 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x80000010809500001c5d10b1410010011900000000000000000) :=
(br 172
(k 5 9 0x1291ae9f93b2ee57ca281824fc40ace9493b17ac289f9652ee54cf5)
(k 5 11 0xc1060a2628459450ace48c99899a7ec28f54a413b28a2f5212b535))

set_option maxHeartbeats 8000000 in
private theorem closed0_406 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x80000010809500001c5d10b1010010011900000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_405)

set_option maxHeartbeats 8000000 in
private theorem closed0_407 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x80000010808500001c5d10b1010010011900000000000000000) :=
(br 160
(k 4 7 0x44c4a49096f2b4988531331aa54c6150b16944d5f)
closed0_406)

set_option maxHeartbeats 8000000 in
private theorem closed0_408 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x10808500001c5d10b1010010011900000000000000000) :=
(br 203
(k 5 7 0x4a4b78d52b47a82f497216a984fd3104fa825f49aa4254d5f)
closed0_407)

set_option maxHeartbeats 8000000 in
private theorem closed0_409 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x10808100001c5d10b1010010011900000000000000000) :=
(br 158
(k 3 4 0x999232f4c1)
closed0_408)

set_option maxHeartbeats 8000000 in
private theorem closed0_410 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x10808100001c5d10b1010000011900000000000000000) :=
(br 88
(k 5 10 0x2aca990b27a5bc5e94926205c94e35d3b0d742c2faaca461aa99abe30a3d44a4871ae4f53f)
closed0_409)

set_option maxHeartbeats 8000000 in
private theorem closed0_411 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x808100001c5d10b1010000011900000000000000000) :=
(br 176
closed0_404
closed0_410)

set_option maxHeartbeats 8000000 in
private theorem closed0_412 : ClosedState 0 238 (0x2002000004002200c000000000000000000000000000, 0x8100001c5d10b1010000011900000000000000000) :=
(br 171
(k 5 9 0xa092127eb093b1215bcb294505a54126a58491a424fd7d)
closed0_411)

set_option maxHeartbeats 8000000 in
private theorem closed0_413 : ClosedState 0 238 (0x10012001004002200c000000000000000000000000000, 0x8ba09100001c5d10b1010000011900000000000000000) :=
(br 88
(k 5 9 0x5a9332562ee5bcb5a422661424b5271ca4ac4db061272de908b5266578f5)
(k 4 8 0x24e2d449c6b893142bb834893624b58f5))

set_option maxHeartbeats 8000000 in
private theorem closed0_414 : ClosedState 0 238 (0x10012001004002200c000000000000000000000000000, 0x8aa09100001c5d10b1010000011900000000000000000) :=
(br 172
(k 3 4 0xb28f50299de20527)
closed0_413)

set_option maxHeartbeats 8000000 in
private theorem closed0_415 : ClosedState 0 238 (0x10012001004002200c000000000000000000000000000, 0xaa09100001c5d10b1010000011900000000000000000) :=
(br 179
(k 5 9 0x1630b50b560cbd8908b12f63145ab22938ac89393699935)
closed0_414)

set_option maxHeartbeats 8000000 in
private theorem closed0_416 : ClosedState 0 238 (0x10012000004002200c000000000000000000000000000, 0xaa09100001c5d10b1010000011900000000000000000) :=
(br 148
closed0_415
(k 5 7 0x6642e4c7b0626d272de2ee5cc958bb8bb0bd4fd232164cd59))

set_option maxHeartbeats 8000000 in
private theorem closed0_417 : ClosedState 0 238 (0x10012000004002200c000000000000000000000000000, 0xaa08100001c5d10b1010000011900000000000000000) :=
(br 160
(k 4 9 0x304b119a5ac919593bc9a8bd)
closed0_416)

set_option maxHeartbeats 8000000 in
private theorem closed0_418 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x89aa08900001c5d10b1410402011900000000000000000) :=
(br 88
(k 4 11 0xe50b62bc5088b1de48d851ea9492b)
(k 5 14 0x1292462462e4a088d15e4593b3044a4919429088718a254136948304652e44a8a11ca4acb7))

set_option maxHeartbeats 8000000 in
private theorem closed0_419 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x89aa08900001c5d10b1410002011900000000000000000) :=
(br 94
(k 1 1 0x145)
closed0_418)

set_option maxHeartbeats 8000000 in
private theorem closed0_420 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x89aa08900001c5d10b1410000011900000000000000000) :=
(br 85
(k 4 10 0x949231ea608cd1420c14a48e9625045e92b)
closed0_419)

set_option maxHeartbeats 8000000 in
private theorem closed0_421 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x89aa08900001c5d10b1010000011900000000000000000) :=
(br 106
(k 1 1 0x129)
closed0_420)

set_option maxHeartbeats 8000000 in
private theorem closed0_422 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x89aa08100001c5d10b1010000011900000000000000000) :=
(br 159
(k 5 9 0x4ad6b1211823d495ab216b26c328f52c41cac8ac69490b)
closed0_421)

set_option maxHeartbeats 8000000 in
private theorem closed0_423 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x81aa08100001c5d10b1010000011900000000000000000) :=
(br 179
(k 5 10 0x1a63042e4a29ea31eb98b99415641ea949ca2f46a8c38f52d69f8ef)
closed0_422)

set_option maxHeartbeats 8000000 in
private theorem closed0_424 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x1aa08100001c5d10b1010000011900000000000000000) :=
(br 183
(k 4 10 0x57a56949412c65dcb38cd1332169f93b)
closed0_423)

set_option maxHeartbeats 8000000 in
private theorem closed0_425 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0xaa08100001c5d10b1010000011900000000000000000) :=
(br 176
closed0_417
closed0_424)

set_option maxHeartbeats 8000000 in
private theorem closed0_426 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x2a08100001c5d10b1010000011900000000000000000) :=
(br 175
(k 5 10 0xbb9410c161c9f8b19313564fd590c126a504cd0a0ade5889face3540ef6045b56f2ce5dc8595948561)
closed0_425)

set_option maxHeartbeats 8000000 in
private theorem closed0_427 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x2208100001c5d10b1010000011900000000000000000) :=
(br 171
(k 5 13 0x12d2c21735dcaf82ecc0a46b092b2de42c3049f848d83266b0ab2284645414849a931)
closed0_426)

set_option maxHeartbeats 8000000 in
private theorem closed0_428 : ClosedState 0 238 (0x12000004002200c000000000000000000000000000, 0x2008100001c5d10b1010000011900000000000000000) :=
(br 169
(k 5 11 0x3986795e2d4b790b12157c7794125259c0c3a424596e59d3b)
closed0_427)

set_option maxHeartbeats 8000000 in
private theorem closed0_429 : ClosedState 0 238 (0x203000004002200c000000000000000000000000000, 0x2018140001c5d10b1010000011900000000000000000) :=
(br 189
(k 3 6 0x65c5b983172ab929)
(k 5 11 0x2522ce2ac5e93b2e46082e4b7484304949672d63bd6f16955c48498afa2762624ed5724a5dd59))

set_option maxHeartbeats 8000000 in
private theorem closed0_430 : ClosedState 0 238 (0x1003000004002200c000100000000000000000000000, 0x12218140001c5d10b1010000011900010000000000000) :=
(br 85
(k 5 13 0x5a4bd92319a604b2a4e57c484918ef17abe8d529e3d4182408ad10a35533)
(k 5 13 0x4841425a49f15a29c4d8d517a93890973276af8f50f51ae3545eaae0cd3054f))

set_option maxHeartbeats 8000000 in
private theorem closed0_431 : ClosedState 0 238 (0x1003000004002200c000000000000000000000000000, 0x12218140001c5d10b1010000011900010000000000000) :=
(br 92
closed0_430
(k 4 6 0x1ea2845898235c4f4a78ad23a21cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_432 : ClosedState 0 238 (0x1003000004002200c000000000000000000000000000, 0x12218140001c5d10b1010000011900000000000000000) :=
(br 52
(k 3 6 0x7a8c129e57498965)
closed0_431)

set_option maxHeartbeats 8000000 in
private theorem closed0_433 : ClosedState 0 238 (0x1003000004002200c000000000000000000000000000, 0x2218140001c5d10b1010000011900000000000000000) :=
(br 176
(k 2 2 0x53d31)
closed0_432)

set_option maxHeartbeats 8000000 in
private theorem closed0_434 : ClosedState 0 238 (0x3000004002200c000100000000000000000000000, 0x7218370201c5d10b1010400011900000000000000000) :=
(br 171
(k 2 3 0x2d25bd21)
(k 5 12 0x7302ec698cd664b48b148494a4e12716e604b988b2f642d211de508728c15942aa908ef0ef44caf))

set_option maxHeartbeats 8000000 in
private theorem closed0_435 : ClosedState 0 238 (0x3000004002200c000100000000000000000000000, 0x7218350201c5d10b1010400011900000000000000000) :=
(br 153
(k 4 5 0xe50f524e0e6aba421de5a4cd)
closed0_434)

set_option maxHeartbeats 8000000 in
private theorem closed0_436 : ClosedState 0 238 (0x3000004002200c000100000000000000000000000, 0x7218150201c5d10b1010400011900000000000000000) :=
(br 157
(k 3 6 0x2ceb792919e908d5)
closed0_435)

set_option maxHeartbeats 8000000 in
private theorem closed0_437 : ClosedState 0 238 (0x3000004002200c000100000000000000000000000, 0x7218150001c5d10b1010400011900000000000000000) :=
(br 145
(k 4 10 0x555991ae4a5212ca9385bd2155cb094f)
closed0_436)

set_option maxHeartbeats 8000000 in
private theorem closed0_438 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x7218150001c5d10b1010400011900000000000000000) :=
(br 92
closed0_437
(k 5 11 0x909824747289d9211216048e8458a72bc968f519e2764b4c52c529))

set_option maxHeartbeats 8000000 in
private theorem closed0_439 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x7218150001c5d10b1010000011900000000000000000) :=
(br 94
(k 4 7 0x55421445abe15a5a5572e49e8c1)
closed0_438)

set_option maxHeartbeats 8000000 in
private theorem closed0_440 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x7218140001c5d10b1010000011900000000000000000) :=
(br 152
(k 3 4 0x9e94f0cd2524cce5)
closed0_439)

set_option maxHeartbeats 8000000 in
private theorem closed0_441 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x3218140001c5d10b1010000011900000000000000000) :=
(br 174
(k 4 9 0x5e8ab8f54844cd992ce17d485691ca624b9)
closed0_440)

set_option maxHeartbeats 8000000 in
private theorem closed0_442 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x2218140001c5d10b1010000011900000000000000000) :=
(br 172
closed0_433
closed0_441)

set_option maxHeartbeats 8000000 in
private theorem closed0_443 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x2018140001c5d10b1010000011900000000000000000) :=
(br 169
closed0_429
closed0_442)

set_option maxHeartbeats 8000000 in
private theorem closed0_444 : ClosedState 0 238 (0x3000004002200c000000000000000000000000000, 0x2018100001c5d10b1010000011900000000000000000) :=
(br 154
(k 3 6 0x133665212e49194f)
closed0_443)

set_option maxHeartbeats 8000000 in
private theorem closed0_445 : ClosedState 0 238 (0x802010004002200c000000000000000000000000000, 0x201d100001c5d10b1010000011900000000000000000) :=
(br 169
(k 5 10 0x9a8608ba1cc172ac93d2265e86f47315e558d5089ab22b2b48ab2c42b22e5bd2ca354bb0b73123557b)
(k 5 8 0x2764fc9a88992b11325625644cbd2e444d7926a5a561))

set_option maxHeartbeats 8000000 in
private theorem closed0_446 : ClosedState 0 238 (0x802010004002200c000000000000000000000000000, 0x2019100001c5d10b1010000011900000000000000000) :=
(br 162
(k 0 0 0x0)
closed0_445)

set_option maxHeartbeats 8000000 in
private theorem closed0_447 : ClosedState 0 238 (0xa02000004002200c000000000000000000000000000, 0x102019110001c5d10b1010000011900000000000000000) :=
(br 189
(k 0 0 0x0)
(k 5 9 0x26a4ec958b516e5c826a5e8cd19e3989a8cd19e2ec5c96aac8beb120af2760a712a3989b2d45e8bb564b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_448 : ClosedState 0 238 (0x1802000004002200c000000000000000000000000000, 0x102219110001c5d10b1010400011900000000000000000) :=
(br 162
(k 2 3 0x19e24d1d)
(k 5 15 0x508bb0b719a33c5b4b12ea5c82e430a2dc81304678cd16a1de2057d4749a8a11231debb850a1639561))

set_option maxHeartbeats 8000000 in
private theorem closed0_449 : ClosedState 0 238 (0x1802000004002200c000000000000000000000000000, 0x102219110001c5d10b1010000011900000000000000000) :=
(br 94
(k 4 9 0xab12e24cca81728eac23d5452764d45097d)
closed0_448)

set_option maxHeartbeats 8000000 in
private theorem closed0_450 : ClosedState 0 238 (0x802000004002200c000100000000000000000000000, 0x103219110001c5d10b1010000011900000000000000000) :=
(br 220
(k 5 10 0x17b26a48c8b1ca8e88e8a112e17b28a4fd612ea9a97a21658867a761ca544c1)
(k 5 14 0x3423d4092538bb15e26c4b9331ca59c5a8ef16e5ed1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_451 : ClosedState 0 238 (0x802000004002200c000000000000000000000000000, 0x103219110001c5d10b1010000011900000000000000000) :=
(br 92
closed0_450
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0_452 : ClosedState 0 238 (0x802000004002200c000000000000000000000000000, 0x102219110001c5d10b1010000011900000000000000000) :=
(br 172
closed0_449
closed0_451)

set_option maxHeartbeats 8000000 in
private theorem closed0_453 : ClosedState 0 238 (0x802000004002200c000000000000000000000000000, 0x102019110001c5d10b1010000011900000000000000000) :=
(br 169
closed0_447
closed0_452)

set_option maxHeartbeats 8000000 in
private theorem closed0_454 : ClosedState 0 238 (0x802000004002200c000000000000000000000000000, 0x2019110001c5d10b1010000011900000000000000000) :=
(br 180
(k 4 8 0x26a5dcc48b116d26a584be8b92d4c896f)
closed0_453)

set_option maxHeartbeats 8000000 in
private theorem closed0_455 : ClosedState 0 238 (0x802000004002200c000000000000000000000000000, 0x2019100001c5d10b1010000011900000000000000000) :=
(br 152
closed0_446
closed0_454)

set_option maxHeartbeats 8000000 in
private theorem closed0_456 : ClosedState 0 238 (0x1102000004002200c000000000000000000000000000, 0x2899100001c5d10b1010000011900000000000000000) :=
(br 159
(k 4 9 0x2c43c9291aa51442c4ac408ef2a642c5eafe258cd)
(k 5 11 0x57a5211d1424eca297216d474ab0c093b2ca3945895a948d549cb1931))

set_option maxHeartbeats 8000000 in
private theorem closed0_457 : ClosedState 0 238 (0x1102000004002200c000000000000000000000000000, 0x2819100001c5d10b1010000011900000000000000000) :=
(br 167
(k 5 9 0x17b1425a4579622e49f8408bda7e5a89593b24e4fd31)
closed0_456)

set_option maxHeartbeats 8000000 in
private theorem closed0_458 : ClosedState 0 238 (0x1082000004002200c000000000000000000000000000, 0x2919310001c5d10b1010000011900000000000000000) :=
(br 96
(k 2 2 0x72881)
(k 5 10 0x1271de165284408f51e489840ad23944cc938779a661ca993f1ca13e584c506d2c22d42e8e52bcb1))

set_option maxHeartbeats 8000000 in
private theorem closed0_459 : ClosedState 0 238 (0x1082000004002200c000000000000000000000000000, 0x2919110001c5d10b1010000011900000000000000000) :=
(br 157
(k 1 1 0xe5)
closed0_458)

set_option maxHeartbeats 8000000 in
private theorem closed0_460 : ClosedState 0 238 (0x1082000004002200c000000000000000000000000000, 0x2919100001c5d10b1010000011900000000000000000) :=
(br 152
(k 4 10 0x9f8cf02ad8f2dc77a661824fd0b2e661c9d927)
closed0_459)

set_option maxHeartbeats 8000000 in
private theorem closed0_461 : ClosedState 0 238 (0x9002000004002200c000000000000000000000000000, 0x200299d310001c5d10b1410000011900000000000000000) :=
(br 176
(k 5 8 0xba98147461c8e8668b73d4c790b2c44cc919131ae2c44acc794e24cbd)
(k 4 8 0x2ea27c6b8c110a2f430e8e90b5f4b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_462 : ClosedState 0 238 (0x9002000004002200c000000000000000000000000000, 0x2002999310001c5d10b1410000011900000000000000000) :=
(br 162
(k 2 2 0x9a8f5)
closed0_461)

set_option maxHeartbeats 8000000 in
private theorem closed0_463 : ClosedState 0 238 (0x9002000004002200c000000000000000000000000000, 0x2002999300001c5d10b1410000011900000000000000000) :=
(br 152
(k 3 5 0x11d0fe4cc7a90b)
closed0_462)

set_option maxHeartbeats 8000000 in
private theorem closed0_464 : ClosedState 0 238 (0x9002000004002200c000000000000000000000000000, 0x2002999300001c5d10b1010000011900000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_463)

set_option maxHeartbeats 8000000 in
private theorem closed0_465 : ClosedState 0 238 (0x1002000004002200c000008000000000000000000000, 0x200a99d300001c5d50b1010002011900000000000000000) :=
(br 169
(k 2 2 0x21d3f)
(k 5 10 0x12b26a23ac79311822662c4162778b71364c456a4e4ac2e46b8c10e51de998394b163435cb54fd29))

set_option maxHeartbeats 8000000 in
private theorem closed0_466 : ClosedState 0 238 (0x1002000004002200c000008000000000000000000000, 0x200a999300001c5d50b1010002011900000000000000000) :=
(br 162
(k 2 2 0x54d21)
closed0_465)

set_option maxHeartbeats 8000000 in
private theorem closed0_467 : ClosedState 0 238 (0x1002000004002200c000008000000000000000000000, 0x200a999300001c5d50b1010000011900000000000000000) :=
(br 85
(k 5 8 0x13324ec78bb0971274ac9e89b17621cb11212623bc93)
closed0_466)

set_option maxHeartbeats 8000000 in
private theorem closed0_468 : ClosedState 0 238 (0x1002000004002200c000000100000000000000000000, 0x200a999300001c5d50b1010408013900000000000000000) :=
(br 178
(k 4 6 0x13f172369623044a4438d726a49d31)
(k 5 10 0xcf2669f82669f927584b124a27e4ac35c6a935226569250cf18a355614a44a8c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_469 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x200a999300001c5d50b1010408013900000000000000000) :=
(br 80
closed0_468
(k 3 5 0x12913e254b391d))

set_option maxHeartbeats 8000000 in
private theorem closed0_470 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x200a999300001c5d50b1010008013900000000000000000) :=
(br 94
(k 5 9 0x5dc8e84fb1e305612fa5142c4b38d731e49c44c6b92324e5692b4fc49d31)
closed0_469)

set_option maxHeartbeats 8000000 in
private theorem closed0_471 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x200a999300001c5d50b1010008011900000000000000000) :=
(br 73
(k 4 7 0xcd17a59435c5e85e9823344c45e9629f93d)
closed0_470)

set_option maxHeartbeats 8000000 in
private theorem closed0_472 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x200a999300001c5d50b1010000011900000000000000000) :=
(br 87
closed0_467
closed0_471)

set_option maxHeartbeats 8000000 in
private theorem closed0_473 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x200a999300001c5d10b1010000011900000000000000000) :=
(br 122
(k 4 8 0x28a61c918d71823345e953)
closed0_472)

set_option maxHeartbeats 8000000 in
private theorem closed0_474 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x2002999300001c5d10b1010000011900000000000000000) :=
(br 175
closed0_464
closed0_473)

set_option maxHeartbeats 8000000 in
private theorem closed0_475 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x2999300001c5d10b1010000011900000000000000000) :=
(br 185
(k 5 10 0xa10951362043f8cd0a11022f52349ca989192b1a6af931)
closed0_474)

set_option maxHeartbeats 8000000 in
private theorem closed0_476 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x2999100001c5d10b1010000011900000000000000000) :=
(br 157
(k 4 8 0x2e41452165ca42c39630538cd3122045e94548527)
closed0_475)

set_option maxHeartbeats 8000000 in
private theorem closed0_477 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x2919100001c5d10b1010000011900000000000000000) :=
(br 167
closed0_460
closed0_476)

set_option maxHeartbeats 8000000 in
private theorem closed0_478 : ClosedState 0 238 (0x1002000004002200c000000000000000000000000000, 0x2819100001c5d10b1010000011900000000000000000) :=
(br 168
closed0_457
closed0_477)

set_option maxHeartbeats 8000000 in
private theorem closed0_479 : ClosedState 0 238 (0x100002000004002200c000000000000000000000000000, 0xba19140001c5d10b1010000011900000000000000000) :=
(br 167
(k 5 8 0x9d8be8f515e2765f48b165176778e54a459cb296b0813bc728c09652665ecaea62334b9)
(k 4 10 0x1626049d89d9a632a1146a8812ca4b4ef1ca94931))

set_option maxHeartbeats 8000000 in
private theorem closed0_480 : ClosedState 0 238 (0x100002000004002200c000000000000000000000000000, 0xba19100001c5d10b1010000011900000000000000000) :=
(br 154
(k 1 1 0x129)
closed0_479)

set_option maxHeartbeats 8000000 in
private theorem closed0_481 : ClosedState 0 238 (0x100002000004002200c000000000000000000000000000, 0x3a19100001c5d10b1010000011900000000000000000) :=
(br 175
(k 5 11 0x6683bcd52ca2dcb1113092a7642c428b55f4c49992de3d521)
closed0_480)

set_option maxHeartbeats 8000000 in
private theorem closed0_482 : ClosedState 0 238 (0x100002000004002200c000000000000000000000000000, 0x3819100001c5d10b1010000011900000000000000000) :=
(br 169
(k 4 9 0x66819e42c8996ea793117a5884ed351ea2c521)
closed0_481)

set_option maxHeartbeats 8000000 in
private theorem closed0_483 : ClosedState 0 238 (0x82000004002200c000010000000000000000000000, 0x103c19150001c5d10b1010000011900000000000000000) :=
(br 153
(k 3 4 0x728ef2dc58493)
(k 5 10 0xef15a24c23a3c8495849d92d1ca1ea49c7292d2a62dc3bc5092b6347f1611eabd89d92d1420fcb5))

set_option maxHeartbeats 8000000 in
private theorem closed0_484 : ClosedState 0 238 (0x82000004002200c000010000000000000000000000, 0x103819150001c5d10b1010000011900000000000000000) :=
(br 170
(k 4 10 0xc695e3949d92d1ea2664ec7aa562d4bd953)
closed0_483)

set_option maxHeartbeats 8000000 in
private theorem closed0_485 : ClosedState 0 238 (0x82000004002200c000000000000000000000000000, 0x103819150001c5d10b1010000011900000000000000000) :=
(br 88
closed0_484
(k 5 11 0xab1aa54ccb93f17633c4f89393b2ee48c6a8932a62dc5146a97233d13))

set_option maxHeartbeats 8000000 in
private theorem closed0_486 : ClosedState 0 238 (0x82000004002200c000000000000000000000000000, 0x103819110001c5d10b1010000011900000000000000000) :=
(br 154
(k 3 5 0x1611023546b93b)
closed0_485)

set_option maxHeartbeats 8000000 in
private theorem closed0_487 : ClosedState 0 238 (0x82000004002200c000000000000000000000000000, 0x103819100001c5d10b1010000011900000000000000000) :=
(br 152
(k 4 11 0x1ca544bd93317a574ba85c99a5144a93d)
closed0_486)

set_option maxHeartbeats 8000000 in
private theorem closed0_488 : ClosedState 0 238 (0x8002000004002200c000100000000000000000000000, 0x103899110001c5d10b1010010011900000000000000000) :=
(br 94
(k 5 8 0x7a96e35c5392b0539164ac9995528a8e8578d32664ed35)
(k 5 8 0x1132663d4a293b05cc9d8ea2ec5395e37e234a997528535))

set_option maxHeartbeats 8000000 in
private theorem closed0_489 : ClosedState 0 238 (0x8002000004002200c000100000000000000000000000, 0x103899110001c5d10b1010000011900000000000000000) :=
(br 88
(k 3 5 0x5b9332763d51d)
closed0_488)

set_option maxHeartbeats 8000000 in
private theorem closed0_490 : ClosedState 0 238 (0x8002000004002200c000100000000000000000000000, 0x103899100001c5d10b1010000011900000000000000000) :=
(br 152
(k 4 7 0x11d13523ac393f0bd1aa59466a6619aa293b)
closed0_489)

set_option maxHeartbeats 8000000 in
private theorem closed0_491 : ClosedState 0 238 (0x8002000004002200c000000000000000000000000000, 0x103899100001c5d10b1010000011900000000000000000) :=
(br 92
closed0_490
(k 2 2 0x30521))

set_option maxHeartbeats 8000000 in
private theorem closed0_492 : ClosedState 0 238 (0x10002001004002200c000010000000000000000000000, 0x12be99100001c5d10b1010000011900000000000000000) :=
(br 87
(k 3 7 0x12648c678c1484998b5)
(k 5 11 0x7a8484c88e525a314814fc2dc409de10e4fc9892d1ea4982e46a8cf284968f518a9192b))

set_option maxHeartbeats 8000000 in
private theorem closed0_493 : ClosedState 0 238 (0x2001004002200c000010000000000000000000000, 0x12be99100001c5d10b1010000011900000000000000000) :=
(br 176
closed0_492
(k 4 7 0x1423d48e8c52764b41c46093b16a494af))

set_option maxHeartbeats 8000000 in
private theorem closed0_494 : ClosedState 0 238 (0x2001004002200c000010000000000000000000000, 0x10be99100001c5d10b1010000011900000000000000000) :=
(br 177
(k 3 3 0x2ce24e72951)
closed0_493)

set_option maxHeartbeats 8000000 in
private theorem closed0_495 : ClosedState 0 238 (0x2001004002200c000010000000000000000000000, 0x10bc99100001c5d10b1010000011900000000000000000) :=
(br 169
(k 0 0 0x0)
closed0_494)

set_option maxHeartbeats 8000000 in
private theorem closed0_496 : ClosedState 0 238 (0x2001004002200c000010000000000000000000000, 0x10b899100001c5d10b1010000011900000000000000000) :=
(br 170
(k 4 9 0x584939773bc7295e4ec968f5)
closed0_495)

set_option maxHeartbeats 8000000 in
private theorem closed0_497 : ClosedState 0 238 (0x2000004002200c000010000000000000000000000, 0x10b899100001c5d10b1010000011900000000000000000) :=
(br 148
closed0_496
(k 5 10 0x12748c3346b85e9556e477a3a4eca995d16b24e98989))

set_option maxHeartbeats 8000000 in
private theorem closed0_498 : ClosedState 0 238 (0x80002001004002200c000000000000000000000000000, 0x10b899100001c5d10b1010010011900000000000000000) :=
(br 176
(k 5 10 0xa749c608b526a4ac99824e4ccaf27c49c8997d1aa458812565089f9260b949cf5)
(k 5 10 0x13f256a89630da44c728c10c89870d629d271de90953))

set_option maxHeartbeats 8000000 in
private theorem closed0_499 : ClosedState 0 238 (0x80002000004002200c000000000000000000000000000, 0x10b899100001c5d10b1010010011900000000000000000) :=
(br 148
closed0_498
(k 5 13 0x1872e642c408a11ea05ead693b32544ae9724eca9989))

set_option maxHeartbeats 8000000 in
private theorem closed0_500 : ClosedState 0 238 (0x10002000004002200c000000000000000000000000000, 0x98b899500001c5d10b1010010011900000000000000000) :=
(br 147
(k 5 12 0x16e35cb58811a629cb90d71563052900e4408a7474b92f4c483d4969652f635472a52898cd)
(k 5 14 0x33c6b8c10b50cf2523d4699722ec858c1035d352465c97a067b2e9a92954cc4a420f2668d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_501 : ClosedState 0 238 (0x10002000004002200c000000000000000000000000000, 0x18b899500001c5d10b1010010011900000000000000000) :=
(br 183
(k 4 7 0x5c8c135c8e86ba26948cd)
closed0_500)

set_option maxHeartbeats 8000000 in
private theorem closed0_502 : ClosedState 0 238 (0x10002000004002200c000000000000000000000000000, 0x18b899100001c5d10b1010010011900000000000000000) :=
(br 158
(k 0 0 0x0)
closed0_501)

set_option maxHeartbeats 8000000 in
private theorem closed0_503 : ClosedState 0 238 (0x2000104002200c000000000000000000000000000, 0x19fa99540001c5d10b1050010015900000000000000000) :=
(br 170
(k 4 7 0x3042f46b8bb0af0f24a4c149c8593f)
(k 5 10 0x5b8ab14e514778791271ae1ae2e46796f3d52921612349cb78792f42d65c85e8a129d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_504 : ClosedState 0 238 (0x2000104002200c000000000000000000000000000, 0x19f899540001c5d10b1050010015900000000000000000) :=
(br 169
(k 0 0 0x0)
closed0_503)

set_option maxHeartbeats 8000000 in
private theorem closed0_505 : ClosedState 0 238 (0x2000104002200c000000000000000000000000000, 0x19b899540001c5d10b1050010015900000000000000000) :=
(br 174
(k 0 0 0x0)
closed0_504)

set_option maxHeartbeats 8000000 in
private theorem closed0_506 : ClosedState 0 238 (0x2000104002200c000000000000000000000000000, 0x19b899500001c5d10b1050010015900000000000000000) :=
(br 154
(k 1 1 0x113)
closed0_505)

set_option maxHeartbeats 8000000 in
private theorem closed0_507 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x19b899500001c5d10b1050010015900000000000000000) :=
(br 144
closed0_506
(k 4 6 0x938ef4c45a83bd2927e608f5))

set_option maxHeartbeats 8000000 in
private theorem closed0_508 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x19b899500001c5d10b1010010015900000000000000000) :=
(br 102
(k 2 2 0x3bcb9)
closed0_507)

set_option maxHeartbeats 8000000 in
private theorem closed0_509 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x19b899500001c5d10b1010010011900000000000000000) :=
(br 74
(k 0 0 0x0)
closed0_508)

set_option maxHeartbeats 8000000 in
private theorem closed0_510 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x19b899100001c5d10b1010010011900000000000000000) :=
(br 158
(k 0 0 0x0)
closed0_509)

set_option maxHeartbeats 8000000 in
private theorem closed0_511 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x18b899100001c5d10b1010010011900000000000000000) :=
(br 176
closed0_502
closed0_510)

set_option maxHeartbeats 8000000 in
private theorem closed0_512 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x10b899100001c5d10b1010010011900000000000000000) :=
(br 179
closed0_499
closed0_511)

set_option maxHeartbeats 8000000 in
private theorem closed0_513 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x10b899100001c5d10b1010000011900000000000000000) :=
(br 88
closed0_497
closed0_512)

set_option maxHeartbeats 8000000 in
private theorem closed0_514 : ClosedState 0 238 (0x2000004002200c000000000000000000000000000, 0x103899100001c5d10b1010000011900000000000000000) :=
(br 175
closed0_491
closed0_513)

set_option maxHeartbeats 8000000 in
private theorem closed0_515 : ClosedState 0 238 (0x2000201004002200c000000000000000000000000000, 0x8a100001c5d10b1010000011900000000000000000) :=
(br 81
(k 4 7 0x932c49a9591420d326a5c8a116631567)
(k 5 9 0x34c59835cc124c85a4235416b4849993e24c858c55642422d5851663d4b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_516 : ClosedState 0 238 (0x2200200004002200c000000000000000000000000000, 0x8a101001c5d10b1010000011900000000000000000) :=
(br 159
(k 3 6 0x27c628d521c608b3)
(k 5 9 0x5dc5b9812ce44c4d46a97327a44d31282182242254aa8c52265e8d50b7166544bb9492c51f))

set_option maxHeartbeats 8000000 in
private theorem closed0_517 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0x129a101001c5d10b1010000011900000000000000000) :=
(br 162
(k 3 6 0x2b45b8a74846a969)
(k 5 13 0x69c598b15cc669b53163953130a5c87902165cd7d3163a8b58b313e53827c812c491a824d521))

set_option maxHeartbeats 8000000 in
private theorem closed0_518 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0x29a101001c5d10b1010000011900000000000000000) :=
(br 172
(k 5 12 0x5a842c5b8d32055f04f90272856a7e2cc6a9352e417a17a5ca4235545)
closed0_517)

set_option maxHeartbeats 8000000 in
private theorem closed0_519 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0x28a101001c5d10b1010000011900000000000000000) :=
(br 164
(k 4 10 0x17357ca88d3484989724f48f945)
closed0_518)

set_option maxHeartbeats 8000000 in
private theorem closed0_520 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0x8a101001c5d10b1010000011900000000000000000) :=
(br 169
closed0_516
closed0_519)

set_option maxHeartbeats 8000000 in
private theorem closed0_521 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0x8a100001c5d10b1010000011900000000000000000) :=
(br 148
closed0_515
closed0_520)

set_option maxHeartbeats 8000000 in
private theorem closed0_522 : ClosedState 0 238 (0x2000200004002200c000000000000000000000000000, 0xa100001c5d10b1010000011900000000000000000) :=
(br 167
(k 5 12 0x19d13a3543945ba523042d22d45197721c6b8bd0f65c8608b92ccab935)
closed0_521)

set_option maxHeartbeats 8000000 in
private theorem closed0_523 : ClosedState 0 238 (0xa00200004002200c000000000000000000000000000, 0x200e100001c5d10b1010040011900000000000000000) :=
(br 178
(k 4 7 0x26a0f24d46a93f266ac913)
(k 5 10 0x2e4bca425d4a093d2262ce4f495b4e242de86087924219e3984d5312de504998c569d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_524 : ClosedState 0 238 (0xa00200004002200c000000000000000000000000000, 0x200e100001c5d10b1010000011900000000000000000) :=
(br 90
(k 3 7 0x4ac5993516e26c9e8b9)
closed0_523)

set_option maxHeartbeats 8000000 in
private theorem closed0_525 : ClosedState 0 238 (0x800200004002200c000000000000000000000000000, 0x200e100001c5d10b1010000011900000000000000000) :=
(br 169
closed0_524
(k 5 9 0x394b90bd19e4cca782cc499362f49a9aa98848cc896f4ac679311822d521))

set_option maxHeartbeats 8000000 in
private theorem closed0_526 : ClosedState 0 238 (0x800200004002200c000000000000000000000000000, 0x200a100001c5d10b1010000011900000000000000000) :=
(br 162
(k 4 10 0x2b295893372624bc96d27a90955)
closed0_525)

set_option maxHeartbeats 8000000 in
private theorem closed0_527 : ClosedState 0 238 (0x80201004002200c000000000000000000000000000, 0x8280b100001c5d10b1010020211900000000000000000) :=
(br 181
(k 4 8 0x1772b22dc7299f2264d49f)
(k 5 9 0x589352563946091306bab24fcbb9135bc4d4959131ca1874ac6b8b51ca5886b9824cd7f))

set_option maxHeartbeats 8000000 in
private theorem closed0_528 : ClosedState 0 238 (0x80201004002200c000000000000000000000000000, 0x8280b100001c5d10b1010020011900000000000000000) :=
(br 81
(k 4 6 0x9f1ca44c15935c9f1ca5c8a1)
closed0_527)

set_option maxHeartbeats 8000000 in
private theorem closed0_529 : ClosedState 0 238 (0x80201004002200c000000000000000000000000000, 0x8280b100001c5d10b1010000011900000000000000000) :=
(br 89
(k 3 5 0x67991226b48a3)
closed0_528)

set_option maxHeartbeats 8000000 in
private theorem closed0_530 : ClosedState 0 238 (0x80200004002200c000000000000000000000000000, 0x8280b100001c5d10b1010000011900000000000000000) :=
(br 148
closed0_529
(k 5 13 0x85ab252421cd514635cbe8698cf02b5595a48e8bd26627c5196e2666b9352e4394c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_531 : ClosedState 0 238 (0x80200004002200c000000000000000000000000000, 0x280b100001c5d10b1010000011900000000000000000) :=
(br 179
(k 0 0 0x0)
closed0_530)

set_option maxHeartbeats 8000000 in
private theorem closed0_532 : ClosedState 0 238 (0x80200004002200c000000000000000000000000000, 0x280a100001c5d10b1010000011900000000000000000) :=
(br 160
(k 4 7 0xbb889a522ee35cb78e52e4b38c1)
closed0_531)

set_option maxHeartbeats 8000000 in
private theorem closed0_533 : ClosedState 0 238 (0x201004002200c000000100000000000000000000, 0x2a8a100001c5d10b1010000011900000000000000000) :=
(br 137
(k 0 0 0x0)
(k 5 17 0x256678872425646a8d7121304568458d7182578c512b24a5a89594612e599351873765dd510588b326d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_534 : ClosedState 0 238 (0x200004002200c000000100000000000000000000, 0x2a8a101001c5d10b1010000011900000000000000000) :=
(br 144
(k 5 12 0x12319e35c28c698972165e9910919eaa089b16a1411c430e35d59282be8b71363049f0a4a8246935)
(k 4 9 0x52426c6b91f2fa09b5a4c68c3a3e4ccb918298927))

set_option maxHeartbeats 8000000 in
private theorem closed0_535 : ClosedState 0 238 (0x200004002200c000000100000000000000000000, 0x2a8a100001c5d10b1010000011900000000000000000) :=
(br 148
closed0_533
closed0_534)

set_option maxHeartbeats 8000000 in
private theorem closed0_536 : ClosedState 0 238 (0x200004002200c000000100000000000000000000, 0x288a100001c5d10b1010000011900000000000000000) :=
(br 169
(k 5 13 0x5f49a93d292172524b48d54c40ba5ba8211315e334a4a42274608d51725051f17d0b9925485872829f929)
closed0_535)

set_option maxHeartbeats 8000000 in
private theorem closed0_537 : ClosedState 0 238 (0x8000200004002200c000000000000000000000000000, 0x2a8b100001c5d10b1010000111900000000000000000) :=
(br 152
(k 5 13 0x5dc6b97d06b962334898b72ca10a3549a89228c999732e46085e91d182136c58a315a4d521)
(k 5 14 0x4fd4911d2fa23ab78494be9730ca2048b27c4749b14623a469452e4b8935))

set_option maxHeartbeats 8000000 in
private theorem closed0_538 : ClosedState 0 238 (0x8000200004002200c000000000000000000000000000, 0x2a8a100001c5d10b1010000111900000000000000000) :=
(br 160
(k 4 13 0x5543165cc4db0244c9f96b292304b913a4c4304d5)
closed0_537)

set_option maxHeartbeats 8000000 in
private theorem closed0_539 : ClosedState 0 238 (0x8000200004002200c000000000000000000000000000, 0x288a100001c5d10b1010000111900000000000000000) :=
(br 169
(k 5 12 0x9093117263c30408b27d2119a44cb90cd27aa496e1bc282bc969292b38909132cebe935)
closed0_538)

set_option maxHeartbeats 8000000 in
private theorem closed0_540 : ClosedState 0 238 (0x1200004002200c000000000000000000000000000, 0xa98a100001c5d10b1010020111900000000000000000) :=
(br 92
(k 5 12 0x173049da720425c5390b2f4678b72469088f9ca2426089faa608d524aa8929552465acaca7e4c49f)
(k 5 10 0x939554a46a8bd16927ea99590909852a6355490b718a4cc8592729235417aa290b24e35459564c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_541 : ClosedState 0 238 (0x1200004002200c000000000000000000000000000, 0xa88a100001c5d10b1010020111900000000000000000) :=
(br 168
(k 3 6 0x2425ca3e5549e929)
closed0_540)

set_option maxHeartbeats 8000000 in
private theorem closed0_542 : ClosedState 0 238 (0x1200004002200c000000000000000000000000000, 0xa88a100001c5d10b1010000111900000000000000000) :=
(br 89
(k 4 8 0x5442e5270304f527a35457a4e53931)
closed0_541)

set_option maxHeartbeats 8000000 in
private theorem closed0_543 : ClosedState 0 238 (0x100a00004002200c000000000000000000000000000, 0xa88b100001c5d10b1010040111900000000000000000) :=
(br 60
(k 4 8 0x5fc8f9532e64c45ac6ba922529a927)
(k 5 11 0x6b8b58b5ade35d494a49a9714840d72c49a8bd1aa5c94644c2da4f9312522046a95328a31559))

set_option maxHeartbeats 8000000 in
private theorem closed0_544 : ClosedState 0 238 (0x100a00004002200c000000000000000000000000000, 0xa88b100001c5d10b1010000111900000000000000000) :=
(br 90
(k 4 11 0x2b2035d4927c599274a49a9132b2908bd)
closed0_543)

set_option maxHeartbeats 8000000 in
private theorem closed0_545 : ClosedState 0 238 (0x100200004002200c000000000000000000000000000, 0xa88b100001c5d10b1010000111900000000000000000) :=
(br 159
closed0_544
(k 5 11 0xc38a313528a304aca4217d11f162b59770f2524b9060a425552913a35527))

set_option maxHeartbeats 8000000 in
private theorem closed0_546 : ClosedState 0 238 (0x1000200004002200c000000000000000000000000000, 0xa98b140001c5d10b1050020111900000000000000000) :=
(br 92
(k 5 10 0x4fc12b29c99a4e1a628d1f1362fa5a50b09f2d5210d3a3e26c7290b13e35d31)
(k 5 14 0x90a521ae29c9389b15e2dc4b02bc9b15a4c48593318a2fe55456a4e494b4a5247c3149f92954cb1))

set_option maxHeartbeats 8000000 in
private theorem closed0_547 : ClosedState 0 238 (0x1000200004002200c000000000000000000000000000, 0xa98b140001c5d10b1050000111900000000000000000) :=
(br 89
(k 3 5 0x59c5b8bd145252938c5)
closed0_546)

set_option maxHeartbeats 8000000 in
private theorem closed0_548 : ClosedState 0 238 (0x1000200004002200c000000000000000000000000000, 0xa98b140001c5d10b1010000111900000000000000000) :=
(br 102
(k 2 3 0x54c6b927)
closed0_547)

set_option maxHeartbeats 8000000 in
private theorem closed0_549 : ClosedState 0 238 (0x1000200004002200c000000000000000000000000000, 0xa98b100001c5d10b1010000111900000000000000000) :=
(br 154
(k 4 5 0x12725215348494a7e2424c49b)
closed0_548)

set_option maxHeartbeats 8000000 in
private theorem closed0_550 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xbf8b100001c5d10b1010000111900000000000000000) :=
(br 164
(k 5 10 0x27e322312908f521649cb14a42ce2c52917a4c48f9724d4262b590b24649c9a88123e4f4d5)
(k 4 7 0x1350f24a53f24212118249d2923e5a545))

set_option maxHeartbeats 8000000 in
private theorem closed0_551 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xbb8b100001c5d10b1010000111900000000000000000) :=
(br 170
(k 3 4 0x2522f4a291f)
closed0_550)

set_option maxHeartbeats 8000000 in
private theorem closed0_552 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xb98b100001c5d10b1010000111900000000000000000) :=
(br 169
(k 4 9 0x999622f46a93518226a2c460a421729f929)
closed0_551)

set_option maxHeartbeats 8000000 in
private theorem closed0_553 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xa98b100001c5d10b1010000111900000000000000000) :=
(br 172
closed0_549
closed0_552)

set_option maxHeartbeats 8000000 in
private theorem closed0_554 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xa88b100001c5d10b1010000111900000000000000000) :=
(br 168
closed0_545
closed0_553)

set_option maxHeartbeats 8000000 in
private theorem closed0_555 : ClosedState 0 238 (0x200004002200c000000000000000000000000000, 0xa88a100001c5d10b1010000111900000000000000000) :=
(br 160
closed0_542
closed0_554)

set_option maxHeartbeats 8000000 in
private theorem closed0_556 : ClosedState 0 238 (0x2090000004002200c000000000000000000000000000, 0x80a300001c5d10b1010100011900000000000000000) :=
(br 88
(k 5 19 0x4cc728b31824fc7a94121647ca99310af1ea305591560d74a46098746c3bc7290e262304d527a5d4504cd)
(k 3 5 0x11f2464a4c18d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_557 : ClosedState 0 238 (0x2090000004002200c000000000000000000000000000, 0x80a300001c5d10b1010000011900000000000000000) :=
(br 92
(k 4 7 0x2522464cc5b9752c4858bb)
closed0_556)

set_option maxHeartbeats 8000000 in
private theorem closed0_558 : ClosedState 0 238 (0x2080000004002200c000000000000000000000000000, 0x181a300001c5d10b1010000011900000000000000000) :=
(br 180
(k 4 8 0x6ba669494123e44c858a08899334a4b9)
(k 5 12 0x999653bc27e3953316a579832262ccb11ea9481ca898b12664fc284b31ea9481ec4f9624d4ba90b4c4b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_559 : ClosedState 0 238 (0x2080000004002200c000000000000000000000000000, 0x81a300001c5d10b1010000011900000000000000000) :=
(br 172
(k 5 13 0x28242c9193f0948cd1ea2f49f9754cc85913123262a09622524c413527c77a52998bb2e45d51f)
closed0_558)

set_option maxHeartbeats 8000000 in
private theorem closed0_560 : ClosedState 0 238 (0x2080000004002200c000000000000000000000000000, 0x80a300001c5d10b1010000011900000000000000000) :=
(br 164
closed0_557
closed0_559)

set_option maxHeartbeats 8000000 in
private theorem closed0_561 : ClosedState 0 238 (0x2080000004002200c000000000000000000000000000, 0xa300001c5d10b1010000011900000000000000000) :=
(br 171
(k 3 7 0x2924d5412661e4b490b)
closed0_560)

set_option maxHeartbeats 8000000 in
private theorem closed0_562 : ClosedState 0 238 (0x1280000004002200c000000000000000000000000000, 0x8201a300001c5d10b1010000011900000000000000000) :=
(br 149
(k 3 5 0xbf97d1614cc9a96f)
(k 5 12 0x9a90b1611ea63c8591f5dcbf98716509698114225ab096526a5ba663d52922617b3045c93510e42d41))

set_option maxHeartbeats 8000000 in
private theorem closed0_563 : ClosedState 0 238 (0x280000004002200c000000000000000000000000000, 0x8301a300001c5d10b1010000011900000000000000000) :=
(br 180
(k 4 6 0x30e4b416e4b5414a499975)
(k 5 9 0x11d26a204509722c24b4bb8514608b161cbb92d44d290b5a5226a16344d292dd41))

set_option maxHeartbeats 8000000 in
private theorem closed0_564 : ClosedState 0 238 (0x280000004002200c000000000000000000000000000, 0x8201a300001c5d10b1010000011900000000000000000) :=
(br 172
closed0_562
closed0_563)

set_option maxHeartbeats 8000000 in
private theorem closed0_565 : ClosedState 0 238 (0x280000004002200c000000000000000000000000000, 0x8200a300001c5d10b1010000011900000000000000000) :=
(br 164
(k 4 9 0x4ac5048591b30e6dcba93d2dc42d77)
closed0_564)

set_option maxHeartbeats 8000000 in
private theorem closed0_566 : ClosedState 0 238 (0x280000004002200c000000000000000000000000000, 0x200a300001c5d10b1010000011900000000000000000) :=
(br 179
(k 4 14 0xb49621dca48f535e9996b10e514305132824d529)
closed0_565)

set_option maxHeartbeats 8000000 in
private theorem closed0_567 : ClosedState 0 238 (0x91000004002200c000000000000000000000000000, 0x10220a300001c5d10b1010100011900000000000000000) :=
(br 88
(k 5 11 0x4a435cbd98221649cc192318a08d1fcc1584ba957129176254ab09b262284d5)
(k 4 10 0x1563bc812de2848d99a2546a929))

set_option maxHeartbeats 8000000 in
private theorem closed0_568 : ClosedState 0 238 (0x91000004002200c000000000000000000000000000, 0x10220a300001c5d10b1010000011900000000000000000) :=
(br 92
(k 3 5 0x21433c610cf4c4668c1)
closed0_567)

set_option maxHeartbeats 8000000 in
private theorem closed0_569 : ClosedState 0 238 (0x91000004002200c000000000000000000000000000, 0x220a300001c5d10b1010000011900000000000000000) :=
(br 180
(k 2 3 0x2ca588cd)
closed0_568)

set_option maxHeartbeats 8000000 in
private theorem closed0_570 : ClosedState 0 238 (0x90000004002200c000010000000000000000000000, 0x8220b310021c5d10b1010020011910000000000000000) :=
(br 174
(k 4 8 0x1829198713616d48d2b1ca1ca354b917b36239559)
(k 5 9 0x28c9985794223435c6a8fa2465acb790b2e45d861c9b15e60835caf1825ec8591d0d72e4b7))

set_option maxHeartbeats 8000000 in
private theorem closed0_571 : ClosedState 0 238 (0x90000004002200c000010000000000000000000000, 0x8220b310021c5d10b1010020011900000000000000000) :=
(br 64
(k 5 9 0x35c4ac34d9508a2ec6788e93316a628314ef23561061c9b5649688d15624cc1)
closed0_570)

set_option maxHeartbeats 8000000 in
private theorem closed0_572 : ClosedState 0 238 (0x90000004002200c000010000000000000000000000, 0x8220b310021c5d10b1010000011900000000000000000) :=
(br 89
(k 3 6 0x61c3145d8c149c918f5)
closed0_571)

set_option maxHeartbeats 8000000 in
private theorem closed0_573 : ClosedState 0 238 (0x90000004002200c000000000000000000000000000, 0x8220b310021c5d10b1010000011900000000000000000) :=
(br 88
closed0_572
(k 5 11 0x1aa33c428b32160c45d8a30b51de0a1136b08f22ac51902ac83d92d31a3265ecd0aba474314498b3204c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_574 : ClosedState 0 238 (0x90000004002200c000000000000000000000000000, 0x8220b310001c5d10b1010000011900000000000000000) :=
(br 141
(k 4 8 0xd705b9de394112a231459927)
closed0_573)

set_option maxHeartbeats 8000000 in
private theorem closed0_575 : ClosedState 0 238 (0x90000004002200c000000000000000000000000000, 0x220b310001c5d10b1010000011900000000000000000) :=
(br 179
(k 5 9 0x24e1846791b0a32164fcb588591b5ec5a96216616ca29820629de5dd6123617533)
closed0_574)

set_option maxHeartbeats 8000000 in
private theorem closed0_576 : ClosedState 0 238 (0x90000004002200c000000000000000000000000000, 0x220b300001c5d10b1010000011900000000000000000) :=
(br 152
(k 5 15 0x24e858cf0d516e304110b747c30e6657b2e662c5ed6b23e474c98bb9914ccabab219e47c5c99a2b2ba935)
closed0_575)

set_option maxHeartbeats 8000000 in
private theorem closed0_577 : ClosedState 0 238 (0x90000004002200c000000000000000000000000000, 0x220a300001c5d10b1010000011900000000000000000) :=
(br 160
closed0_569
closed0_576)

set_option maxHeartbeats 8000000 in
private theorem closed0_578 : ClosedState 0 238 (0x11080000004002200c000000000000000000000000000, 0x221a340001c5d10b1010000011900000000000000000) :=
(br 160
(k 3 7 0x13155ccc96749c96923)
(k 5 12 0x1a6304ef1ca204bd8f525a5c41de588579651822d4451025ec2c4409ca5c47aa7e12d2ae9992714242d31))

set_option maxHeartbeats 8000000 in
private theorem closed0_579 : ClosedState 0 238 (0x11080000004002200c000000000000000000000000000, 0x221a300001c5d10b1010000011900000000000000000) :=
(br 154
(k 4 9 0x18a4fc99b021d4a12f621698941)
closed0_578)

set_option maxHeartbeats 8000000 in
private theorem closed0_580 : ClosedState 0 238 (0x1080010004002200c000000000000000000000000000, 0x1221b340081c5d10b1010000011900000000000000000) :=
(br 171
(k 3 6 0x65c678d54acb897b)
(k 5 10 0x4743c89519a25639435c998d518249c57a5242cb10a32522ec678a1216099aba6b467a5242c5eaca5ccb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_581 : ClosedState 0 238 (0x1080010004002200c000000000000000000000000000, 0x1221b340001c5d10b1010000011900000000000000000) :=
(br 143
(k 3 5 0x608b12ac6a8d3)
closed0_580)

set_option maxHeartbeats 8000000 in
private theorem closed0_582 : ClosedState 0 238 (0x1080010004002200c000000000000000000000000000, 0x1221b300001c5d10b1010000011900000000000000000) :=
(br 154
(k 4 7 0x23e4a46a85d94635c85957)
closed0_581)

set_option maxHeartbeats 8000000 in
private theorem closed0_583 : ClosedState 0 238 (0x1080000004002200c000000000000000000000000000, 0x1221b300001c5d10b1010000011900000000000000000) :=
(br 152
closed0_582
(k 5 10 0xbd8b11ea1022c4bd8f52465c82147a9725183952d1423043bda11a163c2dcbb9272f6c08f54cc28535))

set_option maxHeartbeats 8000000 in
private theorem closed0_584 : ClosedState 0 238 (0x1080000004002200c000000000000000000000000000, 0x1221a300001c5d10b1010000011900000000000000000) :=
(br 160
(k 5 9 0xbe8b94fc77b320c4b48e50d50d3a4e3941253f12aab85b131634c1)
closed0_583)

set_option maxHeartbeats 8000000 in
private theorem closed0_585 : ClosedState 0 238 (0x1080000004002200c000000000000000000000000000, 0x221a300001c5d10b1010000011900000000000000000) :=
(br 176
closed0_579
closed0_584)

set_option maxHeartbeats 8000000 in
private theorem closed0_586 : ClosedState 0 238 (0x100080000004002200c000000000000000000000000000, 0x321a300001c5d10b1010000011900000000000000000) :=
(br 148
(k 5 9 0x102354498b2a6631e3d56725a5048984cc505672265b898902354b9)
(k 5 10 0x4ac778bd2c242ca089f11b1e410e3551d11f142669750ce5c95d))

set_option maxHeartbeats 8000000 in
private theorem closed0_587 : ClosedState 0 238 (0x80010004002200c000000000000000000000000000, 0x10321a700001c5d10b1010000015900000000000000000) :=
(br 148
(k 4 7 0x1ea35c5b8d51263944ccaf)
(k 5 13 0x15e5589b19e3a8ef26642c4e99a35447c6a8af17a5d43e86a85699a575b92c4b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_588 : ClosedState 0 238 (0x80010004002200c000000000000000000000000000, 0x10321a700001c5d10b1010000011900000000000000000) :=
(br 74
(k 0 0 0x0)
closed0_587)

set_option maxHeartbeats 8000000 in
private theorem closed0_589 : ClosedState 0 238 (0x80010004002200c000000000000000000000000000, 0x10321a300001c5d10b1010000011900000000000000000) :=
(br 158
(k 0 0 0x0)
closed0_588)

set_option maxHeartbeats 8000000 in
private theorem closed0_590 : ClosedState 0 238 (0x80001004002200c000000100000000000000000000, 0x10321a310001c5d10b1011000011900000000000000000) :=
(br 92
(k 5 11 0x1c50b12825749a9de44c598d516a16235533033d3559c899410af4cc9f)
(k 5 13 0x2dc6a9271767798f1ea31e594679511ea4ac5a84f8ef0af315674fc0d53bd811eaa08b30ad16696913))

set_option maxHeartbeats 8000000 in
private theorem closed0_591 : ClosedState 0 238 (0x80001004002200c000000100000000000000000000, 0x10321a310001c5d10b1010000011900000000000000000) :=
(br 96
(k 0 0 0x0)
closed0_590)

set_option maxHeartbeats 8000000 in
private theorem closed0_592 : ClosedState 0 238 (0x80001004002200c000000000000000000000000000, 0x10321a310001c5d10b1010000311900000000000000000) :=
(br 88
(k 5 12 0x19e2e42744fc408f527c26c4e8d33bc49a6607f4b4578f52cea08b32f627e5a913)
(k 4 10 0x19e9594121646c3d5132663044992d))

set_option maxHeartbeats 8000000 in
private theorem closed0_593 : ClosedState 0 238 (0x80001004002200c000000000000000000000000000, 0x10321a310001c5d10b1010000111900000000000000000) :=
(br 81
(k 5 13 0x72a6642c938628bb4fc5985b97f2d658491a5644c7a826a2c4d7166394698e22b4428f5102354b9)
closed0_592)

set_option maxHeartbeats 8000000 in
private theorem closed0_594 : ClosedState 0 238 (0x80001004002200c000000000000000000000000000, 0x10321a310001c5d10b1010000011900000000000000000) :=
(br 80
closed0_591
closed0_593)

set_option maxHeartbeats 8000000 in
private theorem closed0_595 : ClosedState 0 238 (0x80000004002200c000000000000000000000000000, 0x10321a310001c5d10b1010000011900000000000000000) :=
(br 148
closed0_594
(k 2 3 0x16e93923))

set_option maxHeartbeats 8000000 in
private theorem closed0_596 : ClosedState 0 238 (0x80000004002200c000000000000000000000000000, 0x10321a300001c5d10b1010000011900000000000000000) :=
(br 152
closed0_589
closed0_595)

set_option maxHeartbeats 8000000 in
private theorem closed0_597 : ClosedState 0 238 (0x80000004002200c000000000000000000000000000, 0x321a300001c5d10b1010000011900000000000000000) :=
(br 180
closed0_586
closed0_596)

set_option maxHeartbeats 8000000 in
private theorem closed0_598 : ClosedState 0 238 (0xa10000004002200c000000000000000000000000000, 0x2000808a341001e5d10b1010140011900000000000000000) :=
(br 181
(k 4 8 0xc49752c460a564f46a941)
(k 5 8 0x484608a11212820f2588a12dc1de989212daac8c29331ea5d8ac9a72663558f))

set_option maxHeartbeats 8000000 in
private theorem closed0_599 : ClosedState 0 238 (0xa10000004002200c000000000000000000000000000, 0x2000808a341001c5d10b1010140011900000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_598)

set_option maxHeartbeats 8000000 in
private theorem closed0_600 : ClosedState 0 238 (0xa10000004002200c000000000000000000000000000, 0x2000808a341001c5d10b1010040011900000000000000000) :=
(br 92
(k 4 6 0x24247c2b24cca0a424c473)
closed0_599)

set_option maxHeartbeats 8000000 in
private theorem closed0_601 : ClosedState 0 238 (0xa10000004002200c000000000000000000000000000, 0x808a341001c5d10b1010040011900000000000000000) :=
(br 189
(k 2 2 0x8e985)
closed0_600)

set_option maxHeartbeats 8000000 in
private theorem closed0_602 : ClosedState 0 238 (0xa10000004002200c000000000000000000000000000, 0x808a341001c5d10b1010000011900000000000000000) :=
(br 90
(k 2 3 0x2dcac933)
closed0_601)

set_option maxHeartbeats 8000000 in
private theorem closed0_603 : ClosedState 0 238 (0x210000004002200c000000000000000000000000000, 0x808a341001c5d10b1010000011900000000000000000) :=
(br 171
closed0_602
(k 4 6 0x2e49889088e9214f44758512159d1f))

set_option maxHeartbeats 8000000 in
private theorem closed0_604 : ClosedState 0 238 (0x210000004002200c000000000000000000000000000, 0x8a341001c5d10b1010000011900000000000000000) :=
(br 175
(k 3 4 0x1311214acb393d)
closed0_603)

set_option maxHeartbeats 8000000 in
private theorem closed0_605 : ClosedState 0 238 (0x210000004002200c000000000000000000000000000, 0x8a340001c5d10b1010000011900000000000000000) :=
(br 148
(k 3 6 0x5ec999312c4bb887)
closed0_604)

set_option maxHeartbeats 8000000 in
private theorem closed0_606 : ClosedState 0 238 (0x11000004002200c000100000000000000000000000, 0x28a340001c5d10b1010000011900000000000000000) :=
(br 70
(k 4 8 0x5bc8ea4226cb08d710b19a608d5)
(k 5 13 0x4845ac9f93617a3bc6a8a716e42c5d9292ac2f44c44f8d520450ab635c205610a703a334c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_607 : ClosedState 0 238 (0x11000004002200c000002000000000000000000000, 0x1128a340001c5d10b1410100011900000000000000000) :=
(br 148
(k 2 3 0xb126cc1)
(k 5 12 0x409332c49183343f8492349885917a3d4588918b79ea246684490b2409822624847a8a113657d6b))

set_option maxHeartbeats 8000000 in
private theorem closed0_608 : ClosedState 0 238 (0x11000004002200c000000000000000000000000000, 0x1128a340001c5d10b1410100011900000000000000000) :=
(br 85
closed0_607
(k 5 8 0x11f27e57c8e92730449c8e82dcc2a4e4fc989363d529))

set_option maxHeartbeats 8000000 in
private theorem closed0_609 : ClosedState 0 238 (0x11000004002200c000000000000000000000000000, 0x1028a340001c5d10b1410100011900000000000000000) :=
(br 172
(k 3 5 0x8f86b91d2e63d56f)
closed0_608)

set_option maxHeartbeats 8000000 in
private theorem closed0_610 : ClosedState 0 238 (0x11000004002200c000000000000000000000000000, 0x28a340001c5d10b1410100011900000000000000000) :=
(br 176
(k 5 10 0x2ce9f8e51de6548e855c7799a19a474b58bb0ca588508bd1ea2488ea5260839)
closed0_609)

set_option maxHeartbeats 8000000 in
private theorem closed0_611 : ClosedState 0 238 (0x11000004002200c000000000000000000000000000, 0x28a340001c5d10b1010100011900000000000000000) :=
(br 106
(k 4 7 0xd723a09b116608870da284b1)
closed0_610)

set_option maxHeartbeats 8000000 in
private theorem closed0_612 : ClosedState 0 238 (0x11000004002200c000000000000000000000000000, 0x28a340001c5d10b1010000011900000000000000000) :=
(br 92
closed0_606
closed0_611)

set_option maxHeartbeats 8000000 in
private theorem closed0_613 : ClosedState 0 238 (0x10000004002200c004000000000000000000000000, 0x28b340001c5d10b1010000011900000000000000000) :=
(br 80
(k 4 6 0x1021fc5a877a4e1461de3c95116a5c8c1)
(k 5 12 0x24c4393f14614e56c328aca7e16646c968af1aa28c9f8ef49c4acb52c45644fc59a4e0c12b29393358567))

set_option maxHeartbeats 8000000 in
private theorem closed0_614 : ClosedState 0 238 (0x1014000004002200c000000000000000000000000000, 0x28b740001c5d10b1414000011900000000000000000) :=
(br 96
(k 5 11 0x4d8d72049189398d2de4a51d04fa4e4fcbd0938bd4747a90b27e4a8930b247d21)
(k 4 10 0x1768e8cf23e4fc9492548466851))

set_option maxHeartbeats 8000000 in
private theorem closed0_615 : ClosedState 0 238 (0x1014000004002200c000000000000000000000000000, 0x28b740001c5d10b1014000011900000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_614)

set_option maxHeartbeats 8000000 in
private theorem closed0_616 : ClosedState 0 238 (0x11010000004002200c000000000000000000000000000, 0x28f740001c5d10b1014000011900000000000000000) :=
(br 148
(k 5 10 0xd52e4b38394779674cc598b7a5642d3f23a06aaf65d90b2ce58d27)
(k 5 8 0xb905593eca8cd16a2ee2c4bd0c2b0255cb68ab1725ad1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_617 : ClosedState 0 238 (0x1010000004002200c000100000000000000000000000, 0x81028f740001c5d10b1014000011900000000000000000) :=
(br 77
(k 5 8 0x94885a5629d2710b19e4ad3f08519a354519021aaab8b396324a55d33)
(k 4 10 0x57c938b124a2f442c93a624a44a4f517610b4ad73))

set_option maxHeartbeats 8000000 in
private theorem closed0_618 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x81028f740001c5d10b1014100011900000000000000000) :=
(br 106
(k 5 11 0x13f1264d92b23a12724a5ac9b12642c9192b07f1661f450a62588bd)
(k 5 15 0x58aae8ea564cc91858c2662852727e614b18356bd90b0e693afe4d95b2d648c9598249529))

set_option maxHeartbeats 8000000 in
private theorem closed0_619 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x81028f740001c5d10b1014000011900000000000000000) :=
(br 92
closed0_617
closed0_618)

set_option maxHeartbeats 8000000 in
private theorem closed0_620 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x1028f740001c5d10b1014000011900000000000000000) :=
(br 183
(k 5 10 0x5c855d1d19e958a117a4fc0814cc9f9821aa4fc678b12e49291d1ea9491f)
closed0_619)

set_option maxHeartbeats 8000000 in
private theorem closed0_621 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x28f740001c5d10b1014000011900000000000000000) :=
(br 176
closed0_616
closed0_620)

set_option maxHeartbeats 8000000 in
private theorem closed0_622 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x28b740001c5d10b1014000011900000000000000000) :=
(br 162
closed0_615
closed0_621)

set_option maxHeartbeats 8000000 in
private theorem closed0_623 : ClosedState 0 238 (0x1010000004002200c000000000000000000000000000, 0x28b340001c5d10b1014000011900000000000000000) :=
(br 158
(k 0 0 0x0)
closed0_622)

set_option maxHeartbeats 8000000 in
private theorem closed0_624 : ClosedState 0 238 (0x8010000104002200c000000000000000000000000000, 0x128b340001c5d10b1014000011900000000000000000) :=
(br 196
(k 3 6 0xa296b2de6b43c931)
(k 5 11 0x2c233d2b1760fa2acb58af0f22e4b10ba4f41569198f1550b92462c25b96b19a5452b126409822aa6ad31))

set_option maxHeartbeats 8000000 in
private theorem closed0_625 : ClosedState 0 238 (0x8010000004002200c000000000000000000000000000, 0x128b340001c5d10b1014000011900000000000000000) :=
(br 144
closed0_624
(k 4 9 0x354669ab2ca42d914ac9f927))

set_option maxHeartbeats 8000000 in
private theorem closed0_626 : ClosedState 0 238 (0x10000004002200c000100000000000000000000000, 0x928b340001c5d10b1014000011900000000000000000) :=
(br 93
(k 4 10 0x59d3f236394408ef4a49889188123a608a3)
(k 5 12 0xaba5633c4849393f0210b734c6a9252c449c9face1aa4d8b5837a1648cc11ea24259ccf4a44a531))

set_option maxHeartbeats 8000000 in
private theorem closed0_627 : ClosedState 0 238 (0x10000004002200c001000000000000000000000000, 0x9a8b340001c5d10b1014100111900000000000000000) :=
(br 179
(k 4 11 0x27e4cd2112127e66d614a44a8cd2e63d49e91f)
(k 5 13 0x9392b23a9491f27e48c28a9f93330649cb591d484484cd12a246ba8949272466a93d))

set_option maxHeartbeats 8000000 in
private theorem closed0_628 : ClosedState 0 238 (0x10000004002200c000000000000000000000000000, 0x9a8b340001c5d10b1014100111900000000000000000) :=
(br 96
closed0_627
(k 5 11 0x12b13f23a49c1029395b27eb3834cb7176578f509b33d2923e0d54a48e8cd2425d531))

set_option maxHeartbeats 8000000 in
private theorem closed0_629 : ClosedState 0 238 (0x10000004002200c000000000000000000000000000, 0x9a8b340001c5d10b1014100011900000000000000000) :=
(br 80
(k 5 12 0x56c95877931256698d516633cb14a409198293aee56c9596b4848f8cd)
closed0_628)

set_option maxHeartbeats 8000000 in
private theorem closed0_630 : ClosedState 0 238 (0x10000004002200c000000000000000000000000000, 0x928b340001c5d10b1014100011900000000000000000) :=
(br 171
(k 4 10 0xab2aa4ad452624f4b79821e521)
closed0_629)

set_option maxHeartbeats 8000000 in
private theorem closed0_631 : ClosedState 0 238 (0x10000004002200c000000000000000000000000000, 0x928b340001c5d10b1014000011900000000000000000) :=
(br 92
closed0_626
closed0_630)

set_option maxHeartbeats 8000000 in
private theorem closed0_632 : ClosedState 0 238 (0x10000004002200c000000000000000000000000000, 0x128b340001c5d10b1014000011900000000000000000) :=
(br 175
closed0_625
closed0_631)

set_option maxHeartbeats 8000000 in
private theorem closed0_633 : ClosedState 0 238 (0x1200800004002200c000000000000000000000000000, 0x80000009a301001c5d10b1010000011900000000000000000) :=
(br 187
(k 5 12 0x15e47cbe8a11de2545c869c69a625147a8b92f40965e8870cd2c5410d327c2e466933216558d5)
(k 5 11 0x11319e908b91622265a8c0a6605c97a20455a3e26c17259a263542c68f8b3226314859624f557))

set_option maxHeartbeats 8000000 in
private theorem closed0_634 : ClosedState 0 238 (0x1200800004002200c000000000000000000000000000, 0x80000009a300001c5d10b1010000011900000000000000000) :=
(br 148
(k 0 0 0x0)
closed0_633)

set_option maxHeartbeats 8000000 in
private theorem closed0_635 : ClosedState 0 238 (0x1200800004002200c000000000000000000000000000, 0x9a300001c5d10b1010000011900000000000000000) :=
(br 195
(k 4 7 0xbb8734b915e6345889a8b148513)
closed0_634)

set_option maxHeartbeats 8000000 in
private theorem closed0_636 : ClosedState 0 238 (0x1201000004002200c000000000000000000000000000, 0x9ab01001c5d10b1010010091900000000000000000) :=
(br 96
(k 5 8 0x668b912a40812e258a71ccbd02e55147c4d8ef216558d5)
(k 5 11 0x11f025c538b75eccb97326a17a4d4578cd19e50a3e42d21))

set_option maxHeartbeats 8000000 in
private theorem closed0_637 : ClosedState 0 238 (0x1201000004002200c000000000000000000000000000, 0x9ab01001c5d10b1010000091900000000000000000) :=
(br 88
(k 5 12 0xcd2b65d4578ab12a9087a91d19a608b30c519e2f42f4731aa2e5131ca1365ec669211ea2e533)
closed0_636)

set_option maxHeartbeats 8000000 in
private theorem closed0_638 : ClosedState 0 238 (0x1201000004002200c000000000000000000000000000, 0x9ab01001c5d10b1010000011900000000000000000) :=
(br 79
(k 0 0 0x0)
closed0_637)

set_option maxHeartbeats 8000000 in
private theorem closed0_639 : ClosedState 0 238 (0x1a00010004002200c000000000000000000000000000, 0x9bb01001e5d10b1010000011900000000000000000) :=
(br 92
(k 4 8 0x16d16d5a45d8c12f65cc89987)
(k 5 10 0xbd16e5ccc116d17a2842da2e87315658a660b6afe5ccb123a22661ccdaf6595510c10b26a935))

set_option maxHeartbeats 8000000 in
private theorem closed0_640 : ClosedState 0 238 (0x1200010004002200c000000000000000000000000000, 0x9bb01001e5d10b1010000011900000000000000000) :=
(br 171
closed0_639
(k 5 13 0x2c44a93d0ab1aa33c5c8a88b7102354c49651725892e19f29da717b5dc5dd2505096e3bd33))

set_option maxHeartbeats 8000000 in
private theorem closed0_641 : ClosedState 0 238 (0x1200010004002200c000000000000000000000000000, 0x9bb01001c5d10b1010000011900000000000000000) :=
(br 133
(k 0 0 0x0)
closed0_640)

set_option maxHeartbeats 8000000 in
private theorem closed0_642 : ClosedState 0 238 (0x1200000004002200c000000000000000000000000000, 0x9bb01001c5d10b1010000011900000000000000000) :=
(br 152
closed0_641
(k 5 10 0x3045792b31265c899510cf33e59c99a6a2c416d4cca8a5644d57))

set_option maxHeartbeats 8000000 in
private theorem closed0_643 : ClosedState 0 238 (0x1200000004002200c000000000000000000000000000, 0x9ab01001c5d10b1010000011900000000000000000) :=
(br 160
closed0_638
closed0_642)

set_option maxHeartbeats 8000000 in
private theorem closed0_644 : ClosedState 0 238 (0x1200000004002200c000000000000000000000000000, 0x9ab00001c5d10b1010000011900000000000000000) :=
(br 148
(k 3 6 0x142999610af5bcbb92d)
closed0_643)

set_option maxHeartbeats 8000000 in
private theorem closed0_645 : ClosedState 0 238 (0x1200000004002200c000000000000000000000000000, 0x9a300001c5d10b1010000011900000000000000000) :=
(br 159
closed0_635
closed0_644)

set_option maxHeartbeats 8000000 in
private theorem closed0_646 : ClosedState 0 238 (0x1100800004002200c000000000000000000000000000, 0x29f300001c5d10b1010000011900000000000000000) :=
(br 171
(k 2 3 0x2462f57d)
(k 5 9 0xc4a6a48c608b5060aca3d45bc679312bc6295b4a44d4c08bd23e6a8908bd23e1724a4ad1364f4ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_647 : ClosedState 0 238 (0x1100800004002200c000000000000000000000000000, 0x29b300001c5d10b1010000011900000000000000000) :=
(br 162
(k 2 3 0x2f4948d5)
closed0_646)

set_option maxHeartbeats 8000000 in
private theorem closed0_648 : ClosedState 0 238 (0x1100800004002200c000000000000000000000000000, 0x29a300001c5d10b1010000011900000000000000000) :=
(br 160
(k 4 9 0x23e42c4f8b13625d4b9081162608d5)
closed0_647)

set_option maxHeartbeats 8000000 in
private theorem closed0_649 : ClosedState 0 238 (0x1000801004002200c000000000000000000000000000, 0x39a300001c5d10b1010000011900000000000000000) :=
(br 150
(k 0 0 0x0)
(k 5 13 0x1a63bcaf1aa3d41622ac6aace3bc6b96b08542c4b17b2cc6281b4999611464d5651ea988579871ae3d55b))

set_option maxHeartbeats 8000000 in
private theorem closed0_650 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39f301001c5d10b1010022011900000000000000000) :=
(br 144
(k 5 12 0x32a4d4b68c092717a35c791ea0af27c2461d5612ea2bc569622148f8f51352f4b9)
(k 4 7 0x1aa0bd23ebda6a634ab97d))

set_option maxHeartbeats 8000000 in
private theorem closed0_651 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39e301001c5d10b1010022011900000000000000000) :=
(br 160
(k 4 7 0x1aa2e46696217227cc126a1ea26c33ccd1824d521)
closed0_650)

set_option maxHeartbeats 8000000 in
private theorem closed0_652 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39e301001c5d10b1010002011900000000000000000) :=
(br 89
(k 5 8 0x531351352e5212de3546c417a3545caae49cc109b48541)
closed0_651)

set_option maxHeartbeats 8000000 in
private theorem closed0_653 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39e301001c5d10b1010000011900000000000000000) :=
(br 85
(k 5 11 0x4d4588c1135161216c78bb18255c4d91f4841a45c8c11464d49095716f1aa8fa8205ca3e938ef13624cb3)
closed0_652)

set_option maxHeartbeats 8000000 in
private theorem closed0_654 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39a301001c5d10b1010000011900000000000000000) :=
(br 162
(k 4 10 0x5dccf2160b31362ac7789f0932f46a895504c1)
closed0_653)

set_option maxHeartbeats 8000000 in
private theorem closed0_655 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x39a300001c5d10b1010000011900000000000000000) :=
(br 148
closed0_649
closed0_654)

set_option maxHeartbeats 8000000 in
private theorem closed0_656 : ClosedState 0 238 (0x1000800004002200c000000000000000000000000000, 0x29a300001c5d10b1010000011900000000000000000) :=
(br 168
closed0_648
closed0_655)

set_option maxHeartbeats 8000000 in
private theorem closed0_657 : ClosedState 0 238 (0x1004000004002200c000000000000000000000000000, 0x29ab00001c5d10b1010000011900000000000000000) :=
(br 96
(k 5 13 0xab9131ea47c55cad9732be23e778bd123475412662ca948d527a2824ac95)
(k 5 14 0x1eaa089713e5dcbd1a623e4ac8e99e44c5d90b0814a4628d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_658 : ClosedState 0 238 (0x1800000004002200c000000000000000000000000000, 0x29eb00001c5d10b1010000011900000000000000000) :=
(br 168
(k 4 11 0x2e4dea42558d547d4105ad2b62d3122624291935)
(k 5 10 0x6a9820b147c938608d71649183d5210c144c9897230a4d5610609853bc9a9aaa0879))

set_option maxHeartbeats 8000000 in
private theorem closed0_659 : ClosedState 0 238 (0x1001000004002200c000000000000000000000000000, 0x2a9eb00001c5d10b1010000011900000000000000000) :=
(br 175
(k 4 6 0x2ba2e4609211216042425c93d26258533)
(k 5 12 0x3047a8d70d202f52159c99965060936bea4e47c7a9722624d56117b26a284998998b9304d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_660 : ClosedState 0 238 (0x1001000004002200c000000000000000000000000000, 0xa9eb00001c5d10b1010000011900000000000000000) :=
(br 173
(k 4 8 0x2660b926a354ad0ee17b2e4f547c5855f)
closed0_659)

set_option maxHeartbeats 8000000 in
private theorem closed0_661 : ClosedState 0 238 (0x1000000004002200c000000000000000000000000000, 0xa9eb00001c5d10b1010000011900000000000000000) :=
(br 160
closed0_660
(k 5 10 0x17224e23a23e625352e44d4d52b64a5311331ca42c938b992723e21649cab1ca5887926a9e955))

set_option maxHeartbeats 8000000 in
private theorem closed0_662 : ClosedState 0 238 (0x1000000004002200c000000000000000000000000000, 0x29eb00001c5d10b1010000011900000000000000000) :=
(br 171
closed0_658
closed0_661)

set_option maxHeartbeats 8000000 in
private theorem closed0_663 : ClosedState 0 238 (0x1000000004002200c000000000000000000000000000, 0x29ab00001c5d10b1010000011900000000000000000) :=
(br 162
closed0_657
closed0_662)

set_option maxHeartbeats 8000000 in
private theorem closed0_664 : ClosedState 0 238 (0x801004002200c000000000000000000000000000, 0x109a314801c5d10b1010000011900000000000000000) :=
(br 81
(k 3 6 0x246256508931ea6b945)
(k 5 12 0x908678d73d4a29675445155d1215852b0d707a9ae51533216ad82d4d7172bb824a48cd72c563))

set_option maxHeartbeats 8000000 in
private theorem closed0_665 : ClosedState 0 238 (0x801004002200c000000000000000000000000000, 0x109a314001c5d10b1010000011900000000000000000) :=
(br 147
(k 0 0 0x0)
closed0_664)

set_option maxHeartbeats 8000000 in
private theorem closed0_666 : ClosedState 0 238 (0x801004002200c000000000000000000000000000, 0x109a304001c5d10b1010000011900000000000000000) :=
(br 152
(k 0 0 0x0)
closed0_665)

set_option maxHeartbeats 8000000 in
private theorem closed0_667 : ClosedState 0 238 (0x801004002200c000000000000000000000000000, 0x109a300001c5d10b1010000011900000000000000000) :=
(br 150
(k 0 0 0x0)
closed0_666)

set_option maxHeartbeats 8000000 in
private theorem closed0_668 : ClosedState 0 238 (0x1004002200c000000000000000000000000000, 0x109ab00001c5d10b1010000011900000000000000000) :=
(br 147
(k 5 11 0x6b8c51ca578f514128aaaace2ce5456325a4d418a3046a96344ca1)
(k 5 8 0x2a62849096114128a44d6531e165514182578b1142998aa9131822c499aa6b392d))

set_option maxHeartbeats 8000000 in
private theorem closed0_669 : ClosedState 0 238 (0x1004002200c000000000000000000000000000, 0x109a300001c5d10b1010000011900000000000000000) :=
(br 159
closed0_667
closed0_668)

set_option maxHeartbeats 8000000 in
private theorem closed0_670 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x20109a351201c5d10b1015000091900000000000000000) :=
(br 86
(k 3 7 0x8313642d6f07622cb7)
(k 5 12 0x54d7b15149c698204470e6389750458ce468850cf2b649c58a7e7a8468a112e2c489ae616e2049b))

set_option maxHeartbeats 8000000 in
private theorem closed0_671 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x20109a351201c5d10b1015000011900000000000000000) :=
(br 79
(k 3 6 0x24e4ccb72f4408cf)
closed0_670)

set_option maxHeartbeats 8000000 in
private theorem closed0_672 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a351201c5d10b1015000011900000000000000000) :=
(br 181
(k 5 12 0x5e97d28a0ad67459975156215552e606759c5997315a8f953153166b7849d1f30a5bd3f)
closed0_671)

set_option maxHeartbeats 8000000 in
private theorem closed0_673 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a351001c5d10b1015000011900000000000000000) :=
(br 145
(k 4 9 0x17d1ca5bc59aae2ea544b7a7e2e677aaa0b355d5b)
closed0_672)

set_option maxHeartbeats 8000000 in
private theorem closed0_674 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a351001c5d10b1014000011900000000000000000) :=
(br 96
(k 5 11 0x46899a3a9084586b21625c5089b11d29c4e96e15b1ac508af0812162748ea264f8d5)
closed0_673)

set_option maxHeartbeats 8000000 in
private theorem closed0_675 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a341001c5d10b1014000011900000000000000000) :=
(br 152
(k 5 11 0x752849b0ca2148f82dccd18226ce51651422bc8f9661731823943694221c5193e2f419a54ce50bd4fcad)
closed0_674)

set_option maxHeartbeats 8000000 in
private theorem closed0_676 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a301001c5d10b1014000011900000000000000000) :=
(br 154
(k 5 9 0xad11a2bc5db366145089b09f0ce0da26c518cd2848f8bd04b8812f4728cd2b531)
closed0_675)

set_option maxHeartbeats 8000000 in
private theorem closed0_677 : ClosedState 0 238 (0x1000004002200c000100000000000000000000000, 0x109a301001c5d10b1010000011900000000000000000) :=
(br 98
(k 3 4 0x19a47c998e5)
closed0_676)

set_option maxHeartbeats 8000000 in
private theorem closed0_678 : ClosedState 0 238 (0x1000004002200c000000000000000000000000000, 0x109a301001c5d10b1010000011900000000000000000) :=
(br 92
closed0_677
(k 4 7 0x2a644c2f4779132a623e44c93a4258935))

set_option maxHeartbeats 8000000 in
private theorem closed0_679 : ClosedState 0 238 (0x200010004002200c000000000000000000000000000, 0x109b705001c5d10b1410000011900000000000000000) :=
(br 180
(k 4 8 0x898ab85b89f2e55128a46c998a7)
(k 5 10 0x16e25c15e9a89717a9f8475211363355f0bd26a5385451d2e64d466cad13619ac497955cb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_680 : ClosedState 0 238 (0x200010004002200c000000000000000000000000000, 0x109b701001c5d10b1410000011900000000000000000) :=
(br 150
(k 1 1 0x113)
closed0_679)

set_option maxHeartbeats 8000000 in
private theorem closed0_681 : ClosedState 0 238 (0x200010004002200c000000000000000000000000000, 0x109b701001c5d10b1010000011900000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_680)

set_option maxHeartbeats 8000000 in
private theorem closed0_682 : ClosedState 0 238 (0x200010004002200c000000000000000000000000000, 0x109b301001c5d10b1010000011900000000000000000) :=
(br 158
(k 0 0 0x0)
closed0_681)

set_option maxHeartbeats 8000000 in
private theorem closed0_683 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x7e9f321001c5d10b1010000011900000000000000000) :=
(br 168
(k 5 10 0x2429585191327e485350cd23e474811aa2d642cb109a85192726aafa5646c898146bd92142d3f2f447d63)
(k 2 2 0x35d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_684 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x7a9f321001c5d10b1010000011900000000000000000) :=
(br 170
(k 4 8 0x1650af9691465952b4747293f)
closed0_683)

set_option maxHeartbeats 8000000 in
private theorem closed0_685 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x3a9f321001c5d10b1010000011900000000000000000) :=
(br 174
(k 3 5 0x5e92b28cb4921)
closed0_684)

set_option maxHeartbeats 8000000 in
private theorem closed0_686 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x3a9f301001c5d10b1010000011900000000000000000) :=
(br 153
(k 0 0 0x0)
closed0_685)

set_option maxHeartbeats 8000000 in
private theorem closed0_687 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x1a9f301001c5d10b1010000011900000000000000000) :=
(br 173
(k 3 6 0x4844ba7e42c99955)
closed0_686)

set_option maxHeartbeats 8000000 in
private theorem closed0_688 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x1a9b301001c5d10b1010000011900000000000000000) :=
(br 162
(k 4 9 0x12b2f433c5d8af0bd4844d92b13a9a8cd)
closed0_687)

set_option maxHeartbeats 8000000 in
private theorem closed0_689 : ClosedState 0 238 (0x10004002200c000100000000000000000000000, 0x129b301001c5d10b1010000011900000000000000000) :=
(br 171
(k 4 8 0x1692ca6246aa56242474ba8d54d499913)
closed0_688)

set_option maxHeartbeats 8000000 in
private theorem closed0_690 : ClosedState 0 238 (0x10004002200c000000000000000000000000000, 0x129b301001c5d10b1010000011900000000000000000) :=
(br 92
closed0_689
(k 4 7 0x26a11b2fa594b128ab48c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_691 : ClosedState 0 238 (0x10004002200c000000000000000000000000000, 0x109b301001c5d10b1010000011900000000000000000) :=
(br 169
closed0_682
closed0_690)

set_option maxHeartbeats 8000000 in
private theorem closed0_692 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x129f711001c5d10b1010000011900000000000000000) :=
(br 52
(k 3 7 0xbd21655c5d97249d35)
(k 5 12 0x162093a469f80bd49d7323e898ad05d49f21619e2f48144cab91f15a9f91d4d4b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_693 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x129f311001c5d10b1010000011900000000000000000) :=
(br 158
(k 2 3 0x1268e935)
closed0_692)

set_option maxHeartbeats 8000000 in
private theorem closed0_694 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x109f311001c5d10b1010000011900000000000000000) :=
(br 169
(k 5 11 0x2262bc8e93f4d49992b15d27e44d6f0a21624ac698c119a3e93d)
closed0_693)

set_option maxHeartbeats 8000000 in
private theorem closed0_695 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x109b311001c5d10b1010000011900000000000000000) :=
(br 162
(k 5 10 0x2563d4a985e89f1de57c2e62052b33a538cf2268e885a6a26a2acbb)
closed0_694)

set_option maxHeartbeats 8000000 in
private theorem closed0_696 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x109b301001c5d10b1010000011900000000000000000) :=
(br 152
closed0_691
closed0_695)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x4002200c000000000000000000000000000, 0x1c5d10b1010000000000000000000000000) :=
(br 71
(br 72
closed0_15
(br 75
closed0_25
(br 68
closed0_31
(br 76
(k 5 11 0x2bcbd1de266668952521fc728b507a90e2c4598d31ca334778335270b521c588698e619c579362f4b9)
(br 80
closed0_43
(br 88
closed0_63
closed0_78))))))
(br 163
(br 173
closed0_85
(br 157
closed0_90
(br 171
closed0_100
(br 156
closed0_105
(br 148
closed0_118
(br 152
closed0_137
closed0_143))))))
(br 156
(br 162
closed0_154
(br 152
closed0_162
(br 171
closed0_177
(br 167
closed0_187
(br 175
closed0_193
closed0_213)))))
(br 76
(br 148
closed0_232
(br 152
closed0_247
closed0_255))
(br 72
(br 70
closed0_259
(br 98
(k 5 9 0x13e2cc8ea263946689506aad60c63546512a0b229c1c8d512aac88904493e0ee5988b23e2bc224934fcb1)
(br 73
closed0_264
(br 93
closed0_273
(br 88
(br 68
closed0_275
(br 160
closed0_283
closed0_293))
(br 79
closed0_300
closed0_325))))))
(br 68
(br 80
closed0_333
(br 70
closed0_342
(br 73
closed0_350
(br 69
closed0_369
(br 74
closed0_371
(br 79
closed0_384
closed0_402))))))
(br 161
(br 173
closed0_412
(br 164
closed0_428
(br 160
closed0_444
(br 171
closed0_455
(br 172
closed0_478
(br 180
closed0_482
(br 167
closed0_487
closed0_514)))))))
(br 157
(br 173
closed0_522
(br 171
closed0_526
(br 167
closed0_532
(br 80
closed0_536
(br 175
closed0_539
closed0_555)))))
(br 167
(br 173
closed0_561
(br 169
closed0_566
(br 164
closed0_577
(br 172
closed0_585
closed0_597))))
(br 164
(br 154
(k 5 9 0x5e85eab22042c2ac9890ef2a21650fa5652758567256948cd)
(br 169
closed0_605
(br 160
closed0_612
(br 98
closed0_613
(br 172
closed0_623
closed0_632)))))
(br 172
(br 169
closed0_645
(br 159
closed0_656
closed0_663))
(br 148
closed0_669
(br 160
closed0_678
closed0_696)))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0400025e5d08b0004080000408000000000000000) :=
(br 84
(k 5 10 0x514509512ee2624e52f27613f1666c878a5e4b8871ae2424b4a89671ae4fd41)
(k 5 10 0x1412e24fc6ca424c41ea24c9da423949689727e35d43))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0400025e5d08b0004080000400000000000000000) :=
(br 63
(k 3 4 0x98891aca504504d5)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0400025e5d08b0004080000000000000000000000) :=
(br 70
(k 4 6 0x2764e4a28aea822a28f8c9)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0400025e5d08b0004000000000000000000000000) :=
(br 91
(k 5 9 0x2e4a1a824ed2113a1432f41265e8d15044e9511624ecf1)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0400025e5d08b0000000000000000000000000000) :=
(br 98
(k 2 2 0x5993f)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0xe0000025e5d08b0000000000000000000000000000) :=
(br 158
(k 3 5 0x9d9413c490945)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0x60000025e5d08b0000000000000000000000000000) :=
(br 167
(k 2 2 0xb2941)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0x40000025e5d08b0000000000000000000000000000) :=
(br 165
(k 3 5 0xa28a92ee9092d)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0x25e5d08b0000000000000000000000000000) :=
(br 166
(k 4 9 0x23e4683944696d1725d93d3c47a8c5)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x2800000000002200c000000000000000000000000000, 0x25e5d00b0000000000000000000000000000) :=
(br 119
(k 2 2 0x5dd4d)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x900100000002200c000000000000000000000000000, 0x2080800025e5d00b0010000000000000000000000000) :=
(br 122
(k 0 0 0x0)
(k 5 12 0x564a68d12824c41321ca59ca99a235cf11de02c95e35cb111a23e5b8b51765c86085d9722d4629668e8a9))

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x900100000002200c000000000000000000000000000, 0x2080800025e5d00b0000000000000000000000000000) :=
(br 100
(k 0 0 0x0)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x900100000002200c000000000000000000000000000, 0x2080000025e5d00b0000000000000000000000000000) :=
(br 159
(k 0 0 0x0)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x902000000002200c000000000000000000000000000, 0x2080d10025e5d40b1000000000000000000000000000) :=
(br 160
(k 2 3 0x2aa3151d)
(k 5 14 0x8b2a63951d484648d12ce3bc1211ca8e93748c54c2b8f126e3952d2ee23aac88e90e2466497627462927))

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x902000000002200c000000000000000000000000000, 0x2080d10025e5d40b0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x902000000002200c000000000000000000000000000, 0x2080d10025e5d00b0000000000000000000000000000) :=
(br 122
(k 4 8 0xb92ec6ca820b12dd2d28a2ce9393b)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x902000000002200c000000000000000000000000000, 0x2080910025e5d00b0000000000000000000000000000) :=
(br 158
(k 4 8 0xa2a4249c969691b232450559)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x900004000002200c000000000000000000000000000, 0x203083d10025e5d00b0000000010000000000000000000) :=
(br 91
(k 4 6 0x5149b85151d48423a4eca954c77969)
(k 5 9 0x314668d11b21b25e8908909622f46c9260bd514578d71461454748b16636523))

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x900004000002200c000000000000000000000000000, 0x3083d10025e5d00b0000000010000000000000000000) :=
(br 181
(k 2 3 0x594a691f)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x900004000002200c000000000000000000000000000, 0x2083d10025e5d00b0000000010000000000000000000) :=
(br 172
(k 4 8 0x8e8a28b692f2f4bb11d2c4628d905aa6e474f5)
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x900004000002200c000000000000000000000000000, 0x2083d10025e5d00b0000000000000000000000000000) :=
(br 76
(k 4 9 0x608d917a2dd71145276475533c4628ef)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x900004000002200c000000000000000000000000000, 0x2082d10025e5d00b0000000000000000000000000000) :=
(br 160
(k 5 9 0xb8aa65e49196b1de17123ea287a8f154c628ef32227573)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2082d14025e5d00b0004000000000000000000000000) :=
(br 144
(k 5 10 0x1762c46144689b962a08a99ca24ca682a5451722c47aa3a0be9234756126e5353b1372aa2e4d9)
(k 4 9 0x47c1a159cb89552a65352f1534ecf1))

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2082d14025e5d00b0000000000000000000000000000) :=
(br 98
(k 0 0 0x0)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2082d10025e5d00b0000000000000000000000000000) :=
(br 150
closed1_21
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2082910025e5d00b0000000000000000000000000000) :=
(br 158
(k 5 11 0x504a291d0b5ade3645b92d1921ae4bca29bd5655312d6140bd394f10bcaa6908c91b2bd89d)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2080910025e5d00b0000000000000000000000000000) :=
(br 161
closed1_16
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2080900025e5d00b0000000000000000000000000000) :=
(br 152
(k 5 15 0x439262c57b29a2f66449bab23249e89b93d5d454c648b91deb295505c9ca2654524e274564d9)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2080100025e5d00b0000000000000000000000000000) :=
(br 159
(k 5 10 0xa2a460bb514a6aa615e2e458abe4ec5155909e9412c49d9ea908d7)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2080000025e5d00b0000000000000000000000000000) :=
(br 156
closed1_12
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x900000000002200c000000000000000000000000000, 0x2000000025e5d00b0000000000000000000000000000) :=
(br 167
(k 5 13 0x918ac8812d65c491943167344f12763bc6f4688f14e49693f)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x3100080025e5d00b0800000008008000000000000000) :=
(br 161
(k 4 6 0x6292d2463642a69e8ef19257883)
(k 5 12 0x3253d484b082bc6a9234745186f1e223a48c6292d192b6847464a7a5da723644e4f5))

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x3100080025e5d00b0800000008000000000000000000) :=
(br 63
(k 4 8 0x242af8bb2863142045daa63bc484d9)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x3100000025e5d00b0800000008000000000000000000) :=
(br 155
(k 5 8 0x23a3d4bb36e2425c4b08c516d18a9c8d92cc2da8e89b18a50d67)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x3100000025e5d00b0800000000000000000000000000) :=
(br 75
(k 5 10 0x12d14d17117a7286c9ea4752113725a274394b68ef47c6c8f54e44f4548f52965146c93b25a4dd6b)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x3100000025e5d00b0000000000000000000000000000) :=
(br 107
(k 2 2 0x908f1)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x800800000000002200c000000000000000000000000000, 0x2100000025e5d00b0000000000000000000000000000) :=
(br 172
(k 5 11 0x57c63cb3a764bc2f66892147c6288e8c52763d44d8bb54c778e50c531e3bc3549ba3a9e8d7)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0xa00000000002200c000000000008000000000000000, 0x802100000025e5d00b0800080000000000000000000000) :=
(br 89
(k 5 12 0x788854f46c83723e2da57c4b4a088126e4e4979313648f8ee23a47c7a92d15c3c497)
(k 5 9 0x1391b22048f92d12d11f48472ab20408a909c45a425289c8f123e6a8ef))

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0xa00000000002200c000000000008000000000000000, 0x802100000025e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0xa00000000002200c000000000008000000000000000, 0x802100000025e5d00b0000000000000000000000000000) :=
(br 91
(k 5 10 0x908f134426e5152123a4586f47aa5a3c4b310612d4dc4e8f14f46b8c5)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0xa00000000002200c000080000000000000000000000, 0x842100400025e5d00b0800000000008000000000000000) :=
(br 162
(k 4 11 0x25a6d4b3a425b46291d1de2cc4e931)
(k 5 10 0x1622253722c5988315e7a84749891658c7888318a262484789762d52d))

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0xa00000000002200c000080000000000000000000000, 0x842100000025e5d00b0800000000008000000000000000) :=
(br 158
(k 5 10 0x96821cbb136314599e24c44e825a7a8f14dc4e931304176314f11ea27545)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0xa00000080002200c000000000000000000000000000, 0x842100400025e5d08b0800080028088000000000000000) :=
(br 152
(k 2 3 0x2849091d)
(k 5 11 0x598ae4742e45988e89917a3546485990612d2425992f12c5048e8f63b95207a95215c7294d4848d))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0xa00000080002200c000000000000000000000000000, 0x842100400025e5d00b0800080028088000000000000000) :=
(br 119
(k 0 0 0x0)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100400025e5d00b0800080028088000000000000000) :=
(br 143
closed1_43
(k 3 7 0x2f45895d2624ec9b92f))

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0800080028088000000000000000) :=
(br 158
(k 4 8 0x2bc4e51d1de4c4908f50399592625792d19220d43)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0800080028008000000000000000) :=
(br 67
(k 5 12 0x6485893103c5212a46291d25e23a98a3e18a9e85f13127a4b46285f50cbb)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0800080020008000000000000000) :=
(br 75
(k 4 7 0x2862a4b113a17a6c8ef0589523bcb3)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0800080000008000000000000000) :=
(br 77
(k 4 10 0x4c41bc2728e92125a3bc7715e1aa2c49790e3253d)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0800000000008000000000000000) :=
(br 91
closed1_41
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x842100000025e5d00b0000000000008000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x802100000025e5d00b0000000000008000000000000000) :=
(br 178
(k 5 9 0x176c889e95931420c5d8b12dc2845b9362daa188f82a4d517a5d89b4c44c4534a2a3e35c5c8b898a8e8f5)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0xa00000000002200c000000000000000000000000000, 0x802100000025e5d00b0000000000000000000000000000) :=
(br 63
closed1_39
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x880000000002200c000000000000000000000000000, 0x802300000025e5d00b0000000000000000000000000000) :=
(br 142
(k 5 8 0xb8ace28a5ba724b41726296d3941949b8c51de354a0a7a25e4f565)
(k 4 11 0x50472831497ab24e4c293d2765342b2c4a82788ef))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x800400000002200c000000000000000000000000000, 0x806384800025e5d00b0400000000000000000000000000) :=
(br 119
(k 0 0 0x0)
(k 5 15 0x4b42342f51d2765345892d1ae908306498a515f2760f25545a9263942896216ea08bd1929092d2b29b89d))

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x800400000002200c000000000000000000000000000, 0x806380800025e5d00b0400000000000000000000000000) :=
(br 162
(k 4 14 0xc12f24e450ce525e3bcbb1323151d25a59464931)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x800400000002200c000000000000000000000000000, 0x806380800025e5d00b0000000000000000000000000000) :=
(br 106
(k 1 1 0xd1)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x800400000002200c000000000000000000000000000, 0x802380800025e5d00b0000000000000000000000000000) :=
(br 174
(k 4 11 0x654ac8e501ccbd1ca4bca19394b4f128a3bc3c521)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x800400000002200c000000000000000000000000000, 0x802380000025e5d00b0000000000000000000000000000) :=
(br 159
(k 2 2 0x8f931)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000800000000002200c000000000000000000000000000, 0x802382500025e5d00b0000000000000000000000000000) :=
(br 150
(k 4 8 0x345712ba4846c92f03c5211a28f8c524e3bd41)
(k 5 13 0x28a3d5412ba17f564c29371551452aaba9993c477a3e394a68a0a3a314b292f))

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000800000000002200c000000000000000000000000000, 0x802380500025e5d00b0000000000000000000000000000) :=
(br 161
(k 3 4 0x1de4dcb291d)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000800000000002200c000000000000000000000000000, 0x802380400025e5d00b0000000000000000000000000000) :=
(br 156
(k 4 8 0x5049b8d52424bc4dcce8d51728e89092f364474c5)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b1004280000008000000000000000) :=
(br 89
(k 4 7 0xe51e21ca3c45c9622747a8ef)
(k 5 11 0x930de1dc1aa1bd1d24254927021cc49a28ea463c44bc8d1921721de2e4c113a324af))

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b1004200000008000000000000000) :=
(br 91
(k 4 10 0x2c44985ca4625a789a2574908b39213d46489d)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b0004200000008000000000000000) :=
(br 108
(k 3 6 0x5492111a2c4648ef)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b0000200000008000000000000000) :=
(br 98
(k 3 5 0x9f847c359728e8d9)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b0000200000000000000000000000) :=
(br 63
(k 5 9 0xcd16a48c484b71ae314314e51360f5394908ef1b2314b3)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x800100000002200c000000000000000000000000000, 0x200802380400025e5d00b0000000000000000000000000000) :=
(br 93
(k 5 16 0x2a4488b51e22cc398b1172688d54743d52124e13f4847a9b23142a448c97aba1b247c979663bd2d)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x1800000000002200c000000000000000000000000000, 0x200802380500025e5d08f0000000000000000000000000000) :=
(br 178
(k 4 9 0x2da4eca94fc5b92718a9691d)
(k 5 10 0x27652c9f8b08d124e9696d28a28a7a8969212ce22c4b42ea9092d504b729a31459c96a3a49d1f))

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x1800000000002200c000000000000000000000000000, 0x200802380500025e5d00f0000000000000000000000000000) :=
(br 119
(k 0 0 0x0)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x1800000000002200c000000000000000000000000000, 0x200802380500025e5d00b0000000000000000000000000000) :=
(br 114
(k 0 0 0x0)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x801000000002200c000000000000000000000000000, 0x200813380500025e5d00b0000000000000000000000000000) :=
(br 119
(k 0 0 0x0)
(k 5 11 0x28a96899262262b282aa5e95e16649d2d17b4c49fa3e3141372d25b8b947c49d2d1aa2f4b29ea2464b51d))

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200813381500025e5d00b0004000000000000000000000000) :=
(br 143
(k 5 14 0xb716d2f64bc39531514b39e25a47794d27e484938f5)
(k 4 9 0x171574b495528a4bc988918c785eaba98967594f1))

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200813381500025e5d00b0000000000000000000000000000) :=
(br 98
(k 3 5 0xbd1122a49d8d9)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200813380500025e5d00b0000000000000000000000000000) :=
(br 160
closed1_71
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200803380500025e5d00b0000000000000000000000000000) :=
(br 176
(k 5 12 0xb88ef0d493b17ab895528a90931017650ca92da4c4a0a7e5ecb39e2b28c9)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200802380500025e5d00b0000000000000000000000000000) :=
(br 172
closed1_70
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x200802380400025e5d00b0000000000000000000000000000) :=
(br 156
closed1_67
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x800000000002200c000000000000000000000000000, 0x802380400025e5d00b0000000000000000000000000000) :=
(br 193
closed1_61
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x2080000000002200c000000000000000000000000000, 0x800800025e5d08b0000000000000000000000000000) :=
(br 122
(k 5 13 0xae82e5352a62ed390772a620ce515303452925a9a9532ba2542ec9f1829c8bd2dc57577)
(k 4 6 0x25a54c17a54d2d15e2e4b7))

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x2080000000002200c000000000000000000000000000, 0x800000025e5d08b0000000000000000000000000000) :=
(br 159
(k 2 3 0x27654535)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x2000000000002200c080000000400000000000000000, 0x8000880000025e5d08b0000000000088000000000000000) :=
(br 75
(k 4 9 0x9c817519a5cafa2953f4844987b)
(k 5 11 0x7925224c1cd392964bc9f89d1aa0472524f8d91022543d8ce0ba8572a68fa42274b7))

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x2000000000002200c080000000400000000000000000, 0x8000880000025e5d08b0000000000008000000000000000) :=
(br 67
(k 5 12 0x3ba4247c568af08e14c9787b1060d94d4588971aa4a8b7)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x2000000000002200c080000000400000000000000000, 0x880000025e5d08b0000000000008000000000000000) :=
(br 187
(k 1 1 0x13b)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x2100000000002200c080000000000000000000000000, 0x880100025e5d08b0000000000408000000000000000) :=
(br 159
(k 4 6 0x16725c6c98713516261c28290ab22f471)
(k 5 12 0x9aa9616e2cc9d9350b91b2a285c8a126a948b12a60d12dd2d47ca192f))

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x2100000000002200c080000000000000000000000000, 0x880000025e5d08b0000000000408000000000000000) :=
(br 156
(k 3 4 0xbb344598b7)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x9a0800025e5d08b0000000000408000000000000000) :=
(br 175
(k 3 6 0xa296f30e64c39975)
(k 5 10 0x5796330e3449692f12f1874845e8e215e4b45d89d17b54c344c98bb514b185797a5b943))

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x980800025e5d08b0000000000408000000000000000) :=
(br 165
(k 1 1 0x135)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x980000025e5d08b0000000000408000000000000000) :=
(br 159
(k 5 12 0xd5272b385043aa424e49704e8d92425c8ad1023345786a8af1322949c89715a4a8bd1c535)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x880000025e5d08b0000000000408000000000000000) :=
(br 168
closed1_85
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x880000025e5d08b0000000000008000000000000000) :=
(br 70
closed1_83
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x2000000000002200c080000000000000000000000000, 0x880000025e5d08b0000000000000000000000000000) :=
(br 63
(k 4 8 0x2a6514979291b221cb7939)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x2000000080002200c000080000000000000000000000, 0x880000025e5d08b0880000000000000000000000000) :=
(br 120
(k 5 10 0x13b1a21672f468977172ae8624b2abaa28484af1211722cc9489494abd9252764b553)
(k 5 11 0x59a4212125a688c11212045ca8a27428a4d45daf6a980eaccaa294830440a8a2e4bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x2000000000002200c000080000000000000000000000, 0x880000025e5d08b0880000000000000000000000000) :=
(br 143
closed1_92
(k 4 12 0x50c9d93d0a2a425449e8c11a2494589e227462935))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x82000000000002200c000000000080000000000000000, 0x880000025e5d08b0884080000000000000000000000) :=
(br 114
(k 3 5 0x2524d47710624a4bcc9)
(k 5 12 0x26a6a8a52429c97512128c4ba3e1b25d45a8b11329f84d42789aa7e54cbb146468af))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x82000000000002200c000000000080000000000000000, 0x880000025e5d08b0880080000000000000000000000) :=
(br 98
(k 1 1 0x139)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x82000000000002200c000000008000000000000000000, 0x880000025e5d08b0880080000080000000000000000) :=
(br 154
(k 3 5 0x14523e27c97953)
(k 5 9 0x598e52ee02d4f54e4d12a69794317706f17a598af09d9525453f13e50d210a6aa254ca192f1e24a525))

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x82000000080002200c000000000000800000000000000, 0x980808025e5d08b0880080008080000000000000000) :=
(br 187
(k 1 1 0x13b)
(k 5 10 0x24ca99412761ec5785eca0a524945e953276378948d1242126274e54d413a5d49d8484af62ca98de3948d))

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x82000000000002200c000000000000800000000000000, 0x980808025e5d08b0880080008080000000000000000) :=
(br 143
closed1_97
(k 4 7 0x28a4d4c3a4218d494588d552cac93b))

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x82000000000002200c000000000000800000000000000, 0x980800025e5d08b0880080008080000000000000000) :=
(br 151
(k 1 1 0x129)
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x82000000000002200c000000000000800000000000000, 0x980000025e5d08b0880080008080000000000000000) :=
(br 159
(k 5 8 0x2fa0a0952788f5494ac92109a925152a096527656545)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x82000000000002200c000000000000800000000000000, 0x880000025e5d08b0880080008080000000000000000) :=
(br 168
(k 5 10 0xa69a22bc6492126a52d2906f0baa6a49478a7ea28494f125e4e553)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x82000000000002200c000000000000000000000000000, 0x880000025e5d08b0880080088080800000000000000) :=
(br 93
(k 4 9 0x3944a8b31ea5783c4409521c46292f24c6886b)
(k 5 12 0x3144a9211253243649491f24c26a17b1bc7297747ca593b25e548908e2314b3))

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x82000000000002200c000000000000000000000000000, 0x880000025e5d08b0880080008080800000000000000) :=
(br 79
(k 4 9 0x484f51422bc6092f18a4ec54529)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x82000000000002200c000000000000000000000000000, 0x880000025e5d08b0880080008080000000000000000) :=
(br 59
closed1_101
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x82000000000002200c000000000000000000000000000, 0x880000025e5d08b0880080000080000000000000000) :=
(br 75
closed1_96
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x82000000000002200c000000000000000000000000000, 0x880000025e5d08b0880080000000000000000000000) :=
(br 67
closed1_95
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x2000000000002200c000000008000000000000000000, 0x808888880000025e5d08b0880080000000000000000000000) :=
(br 159
(k 5 10 0x484172484a0b4e6c89ca7a7a8388a914a7883c4d927aac8294b126a36553)
(k 5 10 0x9c8af26a4b40b14a4544f13449293517a4f878aa633e64cb3))

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x2000000000002200c000000008000000000000000000, 0x8888880000025e5d08b0880080000000000000000000000) :=
(br 195
(k 4 6 0x16224c9d83f0ee26a1e21f8870f169d3f)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x2000000000002200c000000000000000000000000000, 0x8888880000025e5d08b0880080008000000000000000000) :=
(br 159
(k 4 7 0x5d9533446a8a989a8bea4a594ac992728c5)
(k 5 9 0x324688771552ec6284d4688ee5940d14d4908b54e4729513d57b))

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x2000000000002200c000000000000000000000000000, 0x8888880000025e5d08b0880080000000000000000000000) :=
(br 75
closed1_108
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x2000000000002200c000000000000000000000000000, 0x888880000025e5d08b0880080000000000000000000000) :=
(br 187
(k 5 14 0x12d24211a3c412112e28c54955625515ed4129a4ec0e55ec4f8ee05e897544a193e968b34bc6294b)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x2000000000002200c000000000000000000000000000, 0x88880000025e5d08b0880080000000000000000000000) :=
(br 183
(k 5 11 0x68a5a2e4928bd17d2b29f84693f2cd2f23e25a47ca59435dc04fa42399624a46c9872ee47d53)
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x2000000000002200c000000000000000000000000000, 0x80880000025e5d08b0880080000000000000000000000) :=
(br 175
(k 3 3 0x1a227652d21)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x220080000002200c000000000000000000000000000, 0xa800000025e5d08b0000000000008000000000000000) :=
(br 93
(k 5 11 0x11c4f8b29291e2129624b6979192548910ba9eaa889491a4d477)
(k 5 10 0xca2f43149493e2744848e92918a1dc4e9661ec6c86296d26a4c42545e9ea4fccf))

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x220080000002200c000000000000000000000000000, 0xa800000025e5d08b0000000000000000000000000000) :=
(br 63
(k 5 10 0x62a529683659718a4f4a89211ae7884a4b73d44741e24859f0f50b64d4b199e2c62f8b31dcbb)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x220000000002200c000000000000000000000000000, 0xa800000025e5d08b0000000000000000000000000000) :=
(br 155
closed1_115
(k 5 14 0x1511ea4d4729650f14b4bb0c620c4d4cf05d9b24f47a83d49097633c8725abb8d712d242b7897))

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x220000000002200c000000000000000000000000000, 0x2800000025e5d08b0000000000000000000000000000) :=
(br 175
(k 5 11 0x19d23a4f49d890ace4d43f89289ea4220cb712127e20cd70909e2b78e5)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x220000000002200c000000000000000000000000000, 0x2800000025e5d00b0000000000000000000000000000) :=
(br 119
(k 0 0 0x0)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000002200c000000008000000000000000000, 0x2820000025e5d00b1880000040008000000000000000) :=
(br 68
(k 4 9 0x1e2484475371ca27c9f82dd1f20c3989b)
(k 5 8 0x948b326e4944749ea4224a484789374e42dcb1839a3e11d5a52f09f16e26cb54b4294ac9250c13c53f))

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000002200c000000008000000000000000000, 0x2820000025e5d00b1880000000008000000000000000) :=
(br 78
(k 0 0 0x0)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000002200c000000008000000000000000000, 0x2820000025e5d00b1880000000000000000000000000) :=
(br 63
(k 4 7 0xdf92f25a1734bc9097f0a11122753727c2ccb7)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000002200c000000008000000000000000000, 0x2820000025e5d00b0880000000000000000000000000) :=
(br 108
(k 3 5 0xf65497a17a5987f)
closed1_121)

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000002200c000000008000000000000000000, 0x2820000025e5d00b0800000000000000000000000000) :=
(br 103
(k 4 7 0xb19a24d45b96f4b434521)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x80300000000002200c000000000000000000000000000, 0x802820000025e5d00b0800000008000000000000000000) :=
(br 156
(k 3 5 0xd926a47477925)
(k 5 11 0x578a089bb3e50c5652f2d6789351ea0949412dc9a9432d67a91d30e908ac8bb286474cf))

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x80200000000002200c000000000000000000000000000, 0x842920000025e5d00b0800000008000000000000000000) :=
(br 162
(k 5 11 0x12126a1de948770979354a49295f23a3bc90b0e2524e47aac612958ce5)
(k 5 13 0xa1b1a5a49da3a5346bd351de949250b68ee3042824a4c087d32e7a9351ca8f826c599554a58710e57d21))

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x80200000000002200c000000000000000000000000000, 0x802920000025e5d00b0800000008000000000000000000) :=
(br 178
(k 5 9 0xf11ea60c6253716e1b2cf8ef0949e233c9a8f51caa2925)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x80200000000002200c000000000000000000000000000, 0x802820000025e5d00b0800000008000000000000000000) :=
(br 168
closed1_124
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x80200000000002200c000000000000000000000000000, 0x2820000025e5d00b0800000008000000000000000000) :=
(br 183
(k 0 0 0x0)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x204000080002200c000080000000000000000000000, 0x828a0100025e5d08b0800000008000000000000000000) :=
(br 219
(k 5 9 0x1163f88316618ca908ea5a4c56303f9a22f40ee1fcf12ec1ea2f56d2624f4b31291e233c830832d59f)
(k 4 9 0x458949253c48e81388316627467843176cf931))

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x204000000002200c000080000000000000000000000, 0x828a0100025e5d08b0800000008000000000000000000) :=
(br 143
closed1_129
(k 3 6 0x5949e8c92ec4e8c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x204000000002200c000080000000000000000000000, 0x82820100025e5d08b0800000008000000000000000000) :=
(br 167
(k 4 7 0xc188e96b4a4b293d04d8c115e9484ca7a224f1)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x280000000002200c000080000000000000000000000, 0x82824100025e5d08b0800040008000000000000000000) :=
(br 158
(k 3 5 0x948b32c63f959)
(k 5 10 0xc38f118a17f1fcae9693449a870d4117656478a3e18909ba52cf93517658c7f12a5a565))

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x280000000002200c000080000000000000000000000, 0x82824100025e5d08b0800000008000000000000000000) :=
(br 90
(k 3 4 0x33e58c4d935)
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x300000000002200c000080000000000000000000000, 0x828a4100025e5d08b0800000008000000000000000000) :=
(br 90
(k 3 5 0x3c47f13e5d89b)
(k 5 11 0xbb1624a46795f15926a2ecbb93d286bd98723a908458bb23a494c389b8459024752110e3c47f))

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200084000002200c000080000000000000000000000, 0x829a4100025e5d08b0800000008000000000000000000) :=
(br 158
(k 1 1 0xf1)
(k 5 10 0x65c679870b330e2ed2916a48403f10226529344668c13d417a8f8c517658cf10598d14a4788b524267c9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200004000002200c000080000000000000000000000, 0x829a4100025e5d08b0800000008000000000000000000) :=
(br 155
closed1_135
(k 5 7 0x102274689a72621ea4c49a89a89914a4089d22c3c563))

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x829a4100025e5d08b0800000008000000000000000000) :=
(br 150
closed1_136
(k 5 11 0xc111a254f50af4d49893d47c4ecba93d1e22aa5749a8b51661829493d4dc50d5f67c22d87))

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x828a4100025e5d08b0800000008000000000000000000) :=
(br 168
closed1_134
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x82824100025e5d08b0800000008000000000000000000) :=
(br 167
closed1_133
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x82820100025e5d08b0800000008000000000000000000) :=
(br 162
closed1_131
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x82820000025e5d08b0800000008000000000000000000) :=
(br 156
(k 5 10 0x12d1527a8f12761e2599350d15742cc5da7a1ea26c2ec2ec65282624a88ee08d37)
closed1_140)

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000002200c000080000000000000000000000, 0x82820000025e5d00b0800000008000000000000000000) :=
(br 119
(k 3 4 0x12d344588b9)
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000002200c000000000080000000000000000, 0x800082920000025e5d08b0800088008000000000000000000) :=
(br 177
(k 4 9 0x4c4969414fcf12524744f8cf)
(k 5 11 0x1312424f46c8628d95c41524f4a19e25d462ab232427a47d2133c4c4908cf27d3f))

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000002200c000000000080000000000000000, 0x800082820000025e5d08b0800088008000000000000000000) :=
(br 168
(k 2 3 0x27eac8c9)
closed1_143)

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x200000000002200c000000000080000000000000000, 0x800082820000025e5d00b0800088008000000000000000000) :=
(br 119
(k 0 0 0x0)
closed1_144)

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x200000000002200c000000000080000000000000000, 0x82820000025e5d00b0800088008000000000000000000) :=
(br 195
(k 5 9 0x3449082c53f15a13cf50f60954848e91e067a9e494bba521e21e2628a913f495650f11ca3d464aa25d8ef)
closed1_145)

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x300080000002200c000000000000000000000000000, 0x800082820100025e5d00b0800088008080000080000000000) :=
(br 103
(k 3 6 0x2352126a57c97929)
(k 5 11 0xf526a57cbb1669085a9e21763c47719204d89f3c472ab2584be8c926ab182ea7a8f12ed3f))

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082920900125e5d00b0800088008080000080000000000) :=
(br 207
(k 4 9 0x2cc4589b1b254b42314a1935)
(k 5 11 0x458f51763c5292623941669496519e54894a6a2ca33c5eb121ca5649e89b19e5a4c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_149 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082920900025e5d00b0800088008080000080000000000) :=
(br 144
(k 4 6 0xbb27c294be9352be3b8c9)
closed1_148)

set_option maxHeartbeats 8000000 in
private theorem closed1_150 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082920100025e5d00b0800088008080000080000000000) :=
(br 159
(k 5 9 0x1dc116378c50b627caf8af81bcb6ab227c9e9e23b97626a26ca195f13e594cf)
closed1_149)

set_option maxHeartbeats 8000000 in
private theorem closed1_151 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082820100025e5d00b0800088008080000080000000000) :=
(br 168
closed1_147
closed1_150)

set_option maxHeartbeats 8000000 in
private theorem closed1_152 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082820000025e5d00b0800088008080000080000000000) :=
(br 156
(k 4 8 0x1513d46793123a484a193f)
closed1_151)

set_option maxHeartbeats 8000000 in
private theorem closed1_153 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x800082820000025e5d00b0800088008080000000000000000) :=
(br 43
(k 4 7 0xa891f17526a4f49691f3d4314f1)
closed1_152)

set_option maxHeartbeats 8000000 in
private theorem closed1_154 : ClosedState 0 238 (0x200080000002200c000000000000000000000000000, 0x82820000025e5d00b0800088008080000000000000000) :=
(br 195
(k 5 13 0x5dc2b9ea5747887896633c508688b34ed290f123a4d56527e2ca3d4be9352421024d44d99e32551)
closed1_153)

set_option maxHeartbeats 8000000 in
private theorem closed1_155 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82920080025e5d08b0800088008080000000000000000) :=
(br 70
(k 3 6 0x33c9ea423248e929)
(k 5 10 0x27ebd87a9823348e83c53f2524846497625a67878abe27c4fc0d93c490a7e9e94f23a4a49b))

set_option maxHeartbeats 8000000 in
private theorem closed1_156 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82820080025e5d08b0800088008080000000000000000) :=
(br 168
(k 4 8 0x23a4c57d23e5c45d492ab22f6b58c9)
closed1_155)

set_option maxHeartbeats 8000000 in
private theorem closed1_157 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82820080025e5d00b0800088008080000000000000000) :=
(br 119
(k 0 0 0x0)
closed1_156)

set_option maxHeartbeats 8000000 in
private theorem closed1_158 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82820000025e5d00b0800088008080000000000000000) :=
(br 155
closed1_154
closed1_157)

set_option maxHeartbeats 8000000 in
private theorem closed1_159 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82820000025e5d00b0800088008000000000000000000) :=
(br 67
closed1_146
closed1_158)

set_option maxHeartbeats 8000000 in
private theorem closed1_160 : ClosedState 0 238 (0x200000000002200c000000000000000000000000000, 0x82820000025e5d00b0800080008000000000000000000) :=
(br 87
(k 5 10 0x39424a54894a6a5d87b0cf20c14a124a91ca2e46491619233d510d919e908ef)
closed1_159)

set_option maxHeartbeats 8000000 in
private theorem closed1_161 : ClosedState 0 238 (0x8020000000002200c000000000000000000000000000, 0x802a00000025e5d08b0000000000000000000000000000) :=
(br 168
(k 4 10 0x62d2529e4c49e93b0b14746789da422424ed61)
(k 5 10 0x5049d86b92527e49c7a86c8d11769083449f9e23d4a08e558435c7aa8a9e81ae5f4529e24d52523a39565))

set_option maxHeartbeats 8000000 in
private theorem closed1_162 : ClosedState 0 238 (0x8020000000002200c000000000000000000000000000, 0x2a00000025e5d08b0000000000000000000000000000) :=
(br 183
(k 1 1 0xc5)
closed1_161)

set_option maxHeartbeats 8000000 in
private theorem closed1_163 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0x80ab01100025e5d08b0000000000008000000000000000) :=
(br 172
(k 4 6 0x394bb4a44a49a91d4b49f927)
(k 5 13 0xb13c449cc093b3045c8f519225a49ccb9a21ec2ec498b71ca9a8cf0bb57529))

set_option maxHeartbeats 8000000 in
private theorem closed1_164 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0x80ab00100025e5d08b0000000000008000000000000000) :=
(br 160
(k 3 5 0x4b5353d48e929)
closed1_163)

set_option maxHeartbeats 8000000 in
private theorem closed1_165 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0x80ab00000025e5d08b0000000000008000000000000000) :=
(br 156
(k 5 15 0x474c51ea50c2dc5d99719e1ec9d8d925a688688cc9d332e565af07b615352829493d072a529b93f)
closed1_164)

set_option maxHeartbeats 8000000 in
private theorem closed1_166 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0x80aa00000025e5d08b0000000000008000000000000000) :=
(br 168
(k 5 11 0x9a91d2f627a4d49382f4f11eabb97610c474930b72d64dd3927623a4b49b8bd2ba6793f)
closed1_165)

set_option maxHeartbeats 8000000 in
private theorem closed1_167 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0x80aa00000025e5d08b0000000000000000000000000000) :=
(br 63
(k 5 11 0x11d16633d292a2c389baba504b59270beb1e4742b88f26e5ad35)
closed1_166)

set_option maxHeartbeats 8000000 in
private theorem closed1_168 : ClosedState 0 238 (0xa0000000002200c000000000000000000000000000, 0xaa00000025e5d08b0000000000000000000000000000) :=
(br 183
(k 4 9 0xa88b99a223a0c54744757111e2ece51ea9b93f)
closed1_167)

set_option maxHeartbeats 8000000 in
private theorem closed1_169 : ClosedState 0 238 (0x20000040002200c000000000000000000000000000, 0xaa80040025e5d08b0004200000000000000000000000) :=
(br 179
(k 3 5 0x931662c4678e5)
(k 5 16 0x9d8688b116a3043d8a31666246bd3b3023d472a522f416e664a198727a9099e09c8f1342b89a22f565))

set_option maxHeartbeats 8000000 in
private theorem closed1_170 : ClosedState 0 238 (0x20000040002200c000000000000000000000000000, 0xaa80000025e5d08b0004200000000000000000000000) :=
(br 154
(k 0 0 0x0)
closed1_169)

set_option maxHeartbeats 8000000 in
private theorem closed1_171 : ClosedState 0 238 (0x20000040002200c000000000000000000000000000, 0xaa80000025e5d08b0004000000000000000000000000) :=
(br 93
(k 4 8 0x94a425947294316559c2522ccd11cad3935)
closed1_170)

set_option maxHeartbeats 8000000 in
private theorem closed1_172 : ClosedState 0 238 (0x20000040002200c000000000000000000000000000, 0xaa80000025e5d08b0000000000000000000000000000) :=
(br 98
(k 1 1 0x129)
closed1_171)

set_option maxHeartbeats 8000000 in
private theorem closed1_173 : ClosedState 0 238 (0x20000000002200c000200000000000000000000000, 0x80ab81040065e5d08b0080000000008000000000000000) :=
(br 166
(k 4 7 0x1214f4b384947a9653952716e0b73c537)
(k 5 8 0x1a22bc729ea5743d4278b312d2ba50cb2b323141e2328c569d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_174 : ClosedState 0 238 (0x20000000002200c000200000000000000000000000, 0x80ab81000065e5d08b0080000000008000000000000000) :=
(br 154
(k 4 6 0x9493711a59426e294d91a2354f5)
closed1_173)

set_option maxHeartbeats 8000000 in
private theorem closed1_175 : ClosedState 0 238 (0x20000000002200c000200000000000000000000000, 0x80aa81000065e5d08b0080000000008000000000000000) :=
(br 168
(k 5 9 0x1353d45853f1e21ea4840fa688c119231443a5224577)
closed1_174)

set_option maxHeartbeats 8000000 in
private theorem closed1_176 : ClosedState 0 238 (0x20000000002200c000200000000000000000000000, 0x80aa80000065e5d08b0080000000008000000000000000) :=
(br 160
(k 4 7 0x25a5f4ac9392624843449a8bd1b24fcf5)
closed1_175)

set_option maxHeartbeats 8000000 in
private theorem closed1_177 : ClosedState 0 238 (0x120000000002200c000000000000000000000000000, 0xa8aa80000065e5d08b0080200000008000000000000000) :=
(br 73
(k 4 8 0x141242d99311925649a835cf127e48537)
(k 5 10 0x1ea20c938588f126a2dc9f1ae0f127c5b83d58b1e25cc571ae0b98f525a364573046baee10d97))

set_option maxHeartbeats 8000000 in
private theorem closed1_178 : ClosedState 0 238 (0x120000000002200c000000000000000000000000000, 0x88aa80000065e5d08b0080200000008000000000000000) :=
(br 181
(k 2 2 0x598f1)
closed1_177)

set_option maxHeartbeats 8000000 in
private theorem closed1_179 : ClosedState 0 238 (0x120000000002200c000000000000000000000000000, 0x80aa80000065e5d08b0080200000008000000000000000) :=
(br 179
(k 4 6 0x9f9ab1e23647a8485372825ac93)
closed1_178)

set_option maxHeartbeats 8000000 in
private theorem closed1_180 : ClosedState 0 238 (0x80000000020000000002200c000000000000000000000000000, 0x8cab80000065e5d08b0084200002008000000000000000) :=
(br 43
(k 5 11 0x1ec2525893513a598d70789b22c46b94617a4f89ea7e14d2cc9a8b713a27d3713f1b2324ac857a862dc89)
(k 4 7 0x5dcd925225c2c44e93e35c3d4b7))

set_option maxHeartbeats 8000000 in
private theorem closed1_181 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x8cab80000065e5d08b0084200002008000000000000000) :=
(br 203
closed1_180
(k 4 5 0x6b86ba7e1169384a45e93f3c49f))

set_option maxHeartbeats 8000000 in
private theorem closed1_182 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x8cab80000065e5d08b0084200000008000000000000000) :=
(br 73
(k 4 7 0x3c4a92864d49e8d70b70949522dca193f3c537)
closed1_181)

set_option maxHeartbeats 8000000 in
private theorem closed1_183 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x84ab80000065e5d08b0084200000008000000000000000) :=
(br 179
(k 4 8 0x12524e4d45793707aa6e65c4f8e527624d29)
closed1_182)

set_option maxHeartbeats 8000000 in
private theorem closed1_184 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x80ab80000065e5d08b0084200000008000000000000000) :=
(br 178
(k 5 8 0x1ca252394788aecb8928f127a9f89e8f54dc1e29285b8931ae324599254a567)
closed1_183)

set_option maxHeartbeats 8000000 in
private theorem closed1_185 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x80ab80000065e5d08b0080200000008000000000000000) :=
(br 98
(k 4 9 0x2524ecac92512609f14c968d91664f53f0b72f4f1)
closed1_184)

set_option maxHeartbeats 8000000 in
private theorem closed1_186 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x80aa80000065e5d08b0080200000008000000000000000) :=
(br 168
closed1_179
closed1_185)

set_option maxHeartbeats 8000000 in
private theorem closed1_187 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x80aa80000065e5d08b0080000000008000000000000000) :=
(br 93
closed1_176
closed1_186)

set_option maxHeartbeats 8000000 in
private theorem closed1_188 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0x80aa80000065e5d08b0080000000000000000000000000) :=
(br 63
(k 5 9 0x94a421769a94d12963c9b850c3e8d93446b94d24e504f1)
closed1_187)

set_option maxHeartbeats 8000000 in
private theorem closed1_189 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0xaa80000065e5d08b0080000000000000000000000000) :=
(br 183
(k 5 12 0x314484f51ca544242544f11a22ec9d9651ea4e496a9a2a250c2a4a88bb18a50cf11ea4fd37)
closed1_188)

set_option maxHeartbeats 8000000 in
private theorem closed1_190 : ClosedState 0 238 (0x20000000002200c000000000000000000000000000, 0xaa80000065e5d08b0000000000000000000000000000) :=
(br 103
(k 4 5 0x4852926a29a504b289a93b5453f)
closed1_189)

set_option maxHeartbeats 8000000 in
private theorem closed1_191 : ClosedState 0 238 (0x80800000002200c000000000000000000000000000, 0x2a20000025e5d08b0000000000000000000000000000) :=
(br 154
(k 5 10 0x332364364b089319ea08a0ab219ea293727a19e4ed51)
(k 4 10 0x5045493b2ee50c10e49d231364eca293d2de78937))

set_option maxHeartbeats 8000000 in
private theorem closed1_192 : ClosedState 0 238 (0x80180000000002200c000000000000000000000000000, 0x802a20800025e5d08b0000000000000000000000000000) :=
(br 103
(k 3 5 0x9a8469713327a95d)
(k 5 9 0x39424ca19390932722723d473162688b74743949c9294d42527292708624c13e7a8f14e583))

set_option maxHeartbeats 8000000 in
private theorem closed1_193 : ClosedState 0 238 (0x80180000000002200c000000000000000000000000000, 0x2a20800025e5d08b0000000000000000000000000000) :=
(br 183
(k 2 3 0x33c6491f)
closed1_192)

set_option maxHeartbeats 8000000 in
private theorem closed1_194 : ClosedState 0 238 (0x80084000000002200c000000000000000000000000000, 0x842b20800025e5d08b0080000000000000000000000000) :=
(br 108
(k 4 6 0xf51262ec24c948b91769a8bd)
(k 5 10 0x27209a8c55cccf8b74e478a3a5a43446298104c9431522d45b9a27a8628b747529))

set_option maxHeartbeats 8000000 in
private theorem closed1_195 : ClosedState 0 238 (0x80080100000002200c000000000000000000000000000, 0x846b24800025e5d08b0080000000000000000000000000) :=
(br 108
(k 2 3 0xb94a4f5)
(k 5 14 0x18a2a46a8f11a726a5ba3a49c4e8c294d09d29a7a93b0608b115226d1d3023d4a19270935349d9ca4d529))

set_option maxHeartbeats 8000000 in
private theorem closed1_196 : ClosedState 0 238 (0x80080100000002200c000000000000000000000000000, 0x842b24800025e5d08b0080000000000000000000000000) :=
(br 174
(k 3 4 0x16d18a2dd29)
closed1_195)

set_option maxHeartbeats 8000000 in
private theorem closed1_197 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x842b24800025e5d08b0080000000000000000000000000) :=
(br 156
closed1_196
(k 3 5 0x394f523e4d529))

set_option maxHeartbeats 8000000 in
private theorem closed1_198 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x842b20800025e5d08b0080000000000000000000000000) :=
(br 162
closed1_194
closed1_197)

set_option maxHeartbeats 8000000 in
private theorem closed1_199 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x802b20800025e5d08b0080000000000000000000000000) :=
(br 178
(k 5 9 0x3c5872ba9481a278a520d14a4f52ba1e26c8a192658545)
closed1_198)

set_option maxHeartbeats 8000000 in
private theorem closed1_200 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x2b20800025e5d08b0080000000000000000000000000) :=
(br 183
(k 3 6 0x24cc093b2ca4f95d)
closed1_199)

set_option maxHeartbeats 8000000 in
private theorem closed1_201 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x2b20800025e5d08b0000000000000000000000000000) :=
(br 103
(k 4 8 0x4c82dcd113e9a8a085494d16e4a4b79a22bd1d)
closed1_200)

set_option maxHeartbeats 8000000 in
private theorem closed1_202 : ClosedState 0 238 (0x80080000000002200c000000000000000000000000000, 0x2a20800025e5d08b0000000000000000000000000000) :=
(br 168
closed1_193
closed1_201)

set_option maxHeartbeats 8000000 in
private theorem closed1_203 : ClosedState 0 238 (0x800000080000000002200c000000000080000000000000000, 0x8086b20800025e5d08b0000080000000000000000000000) :=
(br 184
(k 5 10 0x12922c1aa32462878b123648b13528423a45ae62525f46c8f14ed39)
(k 5 10 0x1722c21725093b2e6555392ca1294e55923a0ad25a9492718a324e5))

set_option maxHeartbeats 8000000 in
private theorem closed1_204 : ClosedState 0 238 (0x800000080000000002200c000000000080000000000000000, 0x8086a20800025e5d08b0000080000000000000000000000) :=
(br 168
(k 5 6 0x2522523457b1921ea32493a6a0f53949c8c90d133d71)
closed1_203)

set_option maxHeartbeats 8000000 in
private theorem closed1_205 : ClosedState 0 238 (0x80000000002200c000000000080000000000000000, 0x8086a20800025e5d08b0000080000000000000000000000) :=
(br 195
closed1_204
(k 5 11 0x13d25e4e4c18831724f8c91362ec36427a1d4a89a21b4578d92ed35))

set_option maxHeartbeats 8000000 in
private theorem closed1_206 : ClosedState 0 238 (0x80000000002200c000000000080000000000000000, 0x86a20800025e5d08b0000080000000000000000000000) :=
(br 187
(k 3 6 0x6dc9d97b27a64ce5)
closed1_205)

set_option maxHeartbeats 8000000 in
private theorem closed1_207 : ClosedState 0 238 (0x80000000002200c000000000080000000000000000, 0x82a20800025e5d08b0000080000000000000000000000) :=
(br 174
(k 4 7 0xbb1b2949a211f2fa3553527a514f5)
closed1_206)

set_option maxHeartbeats 8000000 in
private theorem closed1_208 : ClosedState 0 238 (0x80000000002200c000000000080000000000000000, 0x82a20800025e5d08b0000000000000000000000000000) :=
(br 91
(k 4 8 0x544a29e21e47a8234f15749386891d18a32535)
closed1_207)

set_option maxHeartbeats 8000000 in
private theorem closed1_209 : ClosedState 0 238 (0x4080000000002200c000000000000000000000000000, 0x82a20800025e5d08b0000000000080000000000000000) :=
(br 122
(k 4 10 0x14d34416ea896527a47cbe8d54d45e945)
(k 5 11 0xd12ca2bc6c8c51aa1b2394d88978d912f2a2ac98929a4ecb1a6e18a3443f96e96945))

set_option maxHeartbeats 8000000 in
private theorem closed1_210 : ClosedState 0 238 (0x80080000002200c000000000000000000000000000, 0x8086a20800025e5d08b0000080000080000000000000000) :=
(br 156
(k 3 5 0x474a6a5a284e5)
(k 5 13 0x2c665c5da4e28cb7a525a4ac9450bb13e4b46794523a9a97112d12d12717a9a9713d551))

set_option maxHeartbeats 8000000 in
private theorem closed1_211 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x8086a20880025e5d08b0000080000080000000000000000) :=
(br 154
(k 5 17 0x7f1b2594a09451394bcaf8b92cc294bb0bb2b4578504af3345e8688a127c3553d1452522f551)
(k 4 8 0x5946345a8af011b067a945176948aa9451764bd7b))

set_option maxHeartbeats 8000000 in
private theorem closed1_212 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x8086a20800025e5d08b0000080000080000000000000000) :=
(br 155
closed1_210
closed1_211)

set_option maxHeartbeats 8000000 in
private theorem closed1_213 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x86a20800025e5d08b0000080000080000000000000000) :=
(br 187
(k 4 7 0xb497b27a19c5a8518b54b4e5)
closed1_212)

set_option maxHeartbeats 8000000 in
private theorem closed1_214 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x86a20800025e5d08b0000000000080000000000000000) :=
(br 91
(k 5 8 0xbd5145149e9372765443c49d95118294a7225227cb293d13917aa88b08b92ca4f49ba3a32535)
closed1_213)

set_option maxHeartbeats 8000000 in
private theorem closed1_215 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x82a20800025e5d08b0000000000080000000000000000) :=
(br 174
closed1_209
closed1_214)

set_option maxHeartbeats 8000000 in
private theorem closed1_216 : ClosedState 0 238 (0x80000000002200c000000000000000000000000000, 0x82a20800025e5d08b0000000000000000000000000000) :=
(br 67
closed1_208
closed1_215)

set_option maxHeartbeats 8000000 in
private theorem closed1_217 : ClosedState 0 238 (0x2000000002200c000080000000000000000000000, 0xaaa0000025e5d08b0000000000000000000000000000) :=
(br 155
(k 5 11 0xc38aa8f52b21eac3a424d461c504baa42a88c52ba33c27249d290f528a33d212ba4d567)
(k 4 13 0x2c433e22458899106948cd1827a92d1212f44e8c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_218 : ClosedState 0 238 (0x2000000002200c000080000000000000000000000, 0x2aa0000025e5d08b0000000000000000000000000000) :=
(br 175
(k 3 4 0x7891658d3d)
closed1_217)

set_option maxHeartbeats 8000000 in
private theorem closed1_219 : ClosedState 0 238 (0x2000000002200c000080000000000000000000000, 0x2aa0000025e5d00b0000000000000000000000000000) :=
(br 119
(k 3 7 0x13b3452918a2045c95f)
closed1_218)

set_option maxHeartbeats 8000000 in
private theorem closed1_220 : ClosedState 0 238 (0x80002000000002200c000008000000000000000000000, 0xaaa0000025e5d00b0000080000080000000000000000) :=
(br 168
(k 4 10 0x8e8b6979213425ac9324e2423bc678f527eac8c9)
(k 5 9 0x36418a72a5e49c4749098f1ea3647897633c4e4908e51e23153f))

set_option maxHeartbeats 8000000 in
private theorem closed1_221 : ClosedState 0 238 (0x2000000002200c000008000000000000000000000, 0x8aaa0000025e5d00b0000080000080000000000000000) :=
(br 151
(k 5 11 0x4b85f0861ae4742f8e530e4989f89725249c8326a26c678bb)
(k 5 16 0x61c7781922f4728c512917c778ae23c41b0626d2712135c1614a4bf951484534949ea5d84a45c9ae8e8cf))

set_option maxHeartbeats 8000000 in
private theorem closed1_222 : ClosedState 0 238 (0x2000000002200c000008000000000000000000000, 0xaaa0000025e5d00b0000080000080000000000000000) :=
(br 179
closed1_220
closed1_221)

set_option maxHeartbeats 8000000 in
private theorem closed1_223 : ClosedState 0 238 (0x2000000002200c000008000000000000000000000, 0x2aa0000025e5d00b0000080000080000000000000000) :=
(br 175
(k 3 4 0x2ca5146b963)
closed1_222)

set_option maxHeartbeats 8000000 in
private theorem closed1_224 : ClosedState 0 238 (0x2000000002200c000008000000000000000000000, 0x2aa0000025e5d00b0000080000000000000000000000) :=
(br 67
(k 4 9 0x2523c4978b905c8954fccf18a3248e8ef)
closed1_223)

set_option maxHeartbeats 8000000 in
private theorem closed1_225 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000065e5d18f0000088020000000000000000000) :=
(br 79
(k 5 10 0x24ccf13a2a46082b8992c4342588cf2c63044849f8cf5dc9e8a625223883)
(k 4 9 0x13f12f12f27e5a8a13444a8ad09fa425e8b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_226 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000025e5d18f0000088020000000000000000000) :=
(br 142
(k 4 9 0x25a3446b816f485671cccf26a4bca893d)
closed1_225)

set_option maxHeartbeats 8000000 in
private theorem closed1_227 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000025e5d08f0000088020000000000000000000) :=
(br 120
(k 0 0 0x0)
closed1_226)

set_option maxHeartbeats 8000000 in
private theorem closed1_228 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000025e5d00f0000088020000000000000000000) :=
(br 119
(k 3 5 0x6ba763345e92d)
closed1_227)

set_option maxHeartbeats 8000000 in
private theorem closed1_229 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000025e5d00b0000088020000000000000000000) :=
(br 114
(k 4 7 0xb91824dc4c93d0329622e49d8c14a44bc9d)
closed1_228)

set_option maxHeartbeats 8000000 in
private theorem closed1_230 : ClosedState 0 238 (0x2000000002200c000000008000000000000000000, 0x2aa0000025e5d00b0000088000000000000000000000) :=
(br 77
(k 3 4 0x12f15a2c44bd1d)
closed1_229)

set_option maxHeartbeats 8000000 in
private theorem closed1_231 : ClosedState 0 238 (0x2000000002300c000000000000000000000000000, 0x2aa0000025e5d00b0800488008000000000000000000) :=
(br 67
(k 4 8 0x6c9971252625446894d2424f53f)
(k 5 10 0xe5272484c094123a2525349f89f9624746a890a5a394252908e529537))

set_option maxHeartbeats 8000000 in
private theorem closed1_232 : ClosedState 0 238 (0x2000000002300c000000000000000000000000000, 0x2aa0000025e5d00b0800088008000000000000000000) :=
(br 94
(k 3 6 0x3785711a59c8e8c5)
closed1_231)

set_option maxHeartbeats 8000000 in
private theorem closed1_233 : ClosedState 0 238 (0x2000000002200c000000000080000000000000000, 0x2aa0000065e5d10b0800088008000000000000000000) :=
(br 179
(k 4 7 0xa692f4a44fc97867aba514baaca2425d551)
(k 5 11 0x484979270679871329f9272d413e9093f2ec484ad0a89293449096225227c478d52a44bd35))

set_option maxHeartbeats 8000000 in
private theorem closed1_234 : ClosedState 0 238 (0x2000000002200c000000000080000000000000000, 0x2aa0000025e5d10b0800088008000000000000000000) :=
(br 142
(k 0 0 0x0)
closed1_233)

set_option maxHeartbeats 8000000 in
private theorem closed1_235 : ClosedState 0 238 (0x80002000000002200c000000000000000000000000000, 0x802aa0000025e5d10b080008800a0a0000000008000000) :=
(br 168
(k 3 5 0x9082ec9f2ea7a91d)
(k 5 10 0x29a9394525e13e7293b06a93e33ca111d19f28a1374e4939769494119e4fd650cf0ce22cd9))

set_option maxHeartbeats 8000000 in
private theorem closed1_236 : ClosedState 0 238 (0x80002000000002200c000000000000000000000000000, 0x2aa0000025e5d10b080008800a0a0000000008000000) :=
(br 183
(k 5 11 0xba8c92ba545212723649f92f027694afa4bc9f8a527c6c89799e32467)
closed1_235)

set_option maxHeartbeats 8000000 in
private theorem closed1_237 : ClosedState 0 238 (0x80002000000002200c000000000000000000000000000, 0x2aa0000025e5d10b080008800a080000000008000000) :=
(br 65
(k 0 0 0x0)
closed1_236)

set_option maxHeartbeats 8000000 in
private theorem closed1_238 : ClosedState 0 238 (0x80002000000002200c000000000000000000000000000, 0x2aa0000025e5d10b0800088008080000000008000000) :=
(br 73
(k 4 7 0xcf09b19e5d8c51922763d4c10a29292ecd9)
closed1_237)

set_option maxHeartbeats 8000000 in
private theorem closed1_239 : ClosedState 0 238 (0x80002000000002200c000000000000000000000000000, 0x2aa0000025e5d10b0800088008080000000000000000) :=
(br 27
(k 5 13 0x19c2789c8e524c7785dcbb18a4e49f824267cb19514a46284e5dc9fa6e1ea49462a4e4f883)
closed1_238)

set_option maxHeartbeats 8000000 in
private theorem closed1_240 : ClosedState 0 238 (0x2000800002200c000000000000000000000000000, 0x82aa0000025e5d10b0800088008080000000000000000) :=
(br 79
(k 5 12 0xbd4840850fe9492d16a688c112f2824e8bd0d1282252909627a8c5)
(k 5 9 0x1512f49292f2ca4b49483952917a534a88bda827a8c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_241 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x82ba0000825e5d10b1804088008080000000000000000) :=
(br 148
(k 5 12 0xd126a13e0a527c5d8c9246b7833d1d554c39594841ea39496b3e61cb58cf4e412d3949f1164d563)
(k 5 12 0x1354744741585893b172294b88a12fa4f93f1924e56f))

set_option maxHeartbeats 8000000 in
private theorem closed1_242 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x82aa0000825e5d10b1804088008080000000000000000) :=
(br 168
(k 5 16 0x17509095d152305a12b2504a29391ca5d45e9ea4fc98899)
closed1_241)

set_option maxHeartbeats 8000000 in
private theorem closed1_243 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x82aa0000825e5d10b1800088008080000000000000000) :=
(br 98
(k 2 2 0x9c935)
closed1_242)

set_option maxHeartbeats 8000000 in
private theorem closed1_244 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x82aa0000825e5d10b0800088008080000000000000000) :=
(br 108
(k 4 5 0x4d93f1262b44d426a2b8a522cbb)
closed1_243)

set_option maxHeartbeats 8000000 in
private theorem closed1_245 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x82aa0000025e5d10b0800088008080000000000000000) :=
(br 147
closed1_240
closed1_244)

set_option maxHeartbeats 8000000 in
private theorem closed1_246 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x2aa0000025e5d10b0800088008080000000000000000) :=
(br 179
closed1_239
closed1_245)

set_option maxHeartbeats 8000000 in
private theorem closed1_247 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x2aa0000025e5d10b0800088008000000000000000000) :=
(br 67
closed1_234
closed1_246)

set_option maxHeartbeats 8000000 in
private theorem closed1_248 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x2aa0000025e5d00b0800088008000000000000000000) :=
(br 120
closed1_232
closed1_247)

set_option maxHeartbeats 8000000 in
private theorem closed1_249 : ClosedState 0 238 (0x2000000002200c000000000000000000000000000, 0x2aa0000025e5d00b0000088008000000000000000000) :=
(br 107
(k 3 4 0x1292a290935)
closed1_248)

set_option maxHeartbeats 8000000 in
private theorem closed1_250 : ClosedState 0 238 (0x8000000000002200c000080000000000000000000000, 0x2aa2000025e5d08b0000000000000000000000000000) :=
(br 103
(k 4 8 0x13b2462ecb3b265ecc098f)
(k 5 11 0x2c44949aa4e24c51458a3a3c428a90935192173484b14f44e8c50789274f4a289d18aae93b))

set_option maxHeartbeats 8000000 in
private theorem closed1_251 : ClosedState 0 238 (0x200000002200c000080000000000000000000000, 0xaaa2000025e5d08b0000000000000000000000000000) :=
(br 155
(k 5 9 0x574ac98723a0f12421ae4f459ad6d58cf4b4a285d5211e233d51)
(k 4 7 0x5053917a26a90977139242a88a28909e24d593))

set_option maxHeartbeats 8000000 in
private theorem closed1_252 : ClosedState 0 238 (0x80000000000002200c000080000000000000000000000, 0xaaa2200025e5d08b0000000000000000000000000000) :=
(br 155
(k 5 9 0x159282534f514d474a2833cf50a89593d54123a9089496319e5145e94d24eae8948cf13247535)
(k 5 10 0x12529a0a0a524d4d11825d82896216529a688b13c44e8c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_253 : ClosedState 0 238 (0x80000002200c000080000000000000000000000, 0x8eaa2200025e5d08b0000000000000000000000000000) :=
(br 79
(k 5 9 0x1ea1ea3c47f28a24c4f4a884747ab26b5a424d45e8c5)
(k 5 8 0x61cb197729a5444f4a888ea8223e2cc498cf30eb5a422c647535))

set_option maxHeartbeats 8000000 in
private theorem closed1_254 : ClosedState 0 238 (0x80000002200c000080000000000000000000000, 0x8aaa2200025e5d08b0000000000000000000000000000) :=
(br 174
(k 4 9 0xa69232824e4b284b4499a22945e8c517235cf1)
closed1_253)

set_option maxHeartbeats 8000000 in
private theorem closed1_255 : ClosedState 0 238 (0x2200c000080000000000000000000000, 0x8aaa2200025e5d08b0000000000000000000000000000) :=
(br 155
closed1_254
(k 5 9 0x1e2a8878878aa2db89c86893528c3f9660328bb3451d31660cbfa8a2523c527))

set_option maxHeartbeats 8000000 in
private theorem closed1_256 : ClosedState 0 238 (0x2200c000080000000000000000000000, 0xaaa2200025e5d08b0000000000000000000000000000) :=
(br 179
closed1_252
closed1_255)

set_option maxHeartbeats 8000000 in
private theorem closed1_257 : ClosedState 0 238 (0x2200c000080000000000000000000000, 0xaaa2000025e5d08b0000000000000000000000000000) :=
(br 157
closed1_251
closed1_256)

set_option maxHeartbeats 8000000 in
private theorem closed1_258 : ClosedState 0 238 (0x2200c000080000000000000000000000, 0x2aa2000025e5d08b0000000000000000000000000000) :=
(br 175
closed1_250
closed1_257)

set_option maxHeartbeats 8000000 in
private theorem closed1_259 : ClosedState 0 238 (0x2200c000080000000000000000000000, 0x2aa2000025e5d00b0000000000000000000000000000) :=
(br 119
(k 4 10 0x17259c1452a25ac6525259d1f4e45d92d)
closed1_258)

set_option maxHeartbeats 8000000 in
private theorem closed1_260 : ClosedState 0 238 (0x100800000002200c080000000000000000000000000, 0x2aa2000025e5d08b0000080000000000000000000000) :=
(br 155
(k 2 2 0xaf935)
(k 5 12 0xafa5e489a24853529a26a5dc92a8212f20caf82f4a28b94d56729a408b109aa424bc9eab22c249539))

set_option maxHeartbeats 8000000 in
private theorem closed1_261 : ClosedState 0 238 (0x800000002200c080000000000000000000000000, 0x2ba2100025e5d08b0000080000000000000000000000) :=
(br 172
(k 4 7 0x17b0a09b23544dd6527a9a8bd)
(k 5 10 0x26a59c9d97757c2c55523e12d23e48c264418bd17668a6a484928b293757d41))

set_option maxHeartbeats 8000000 in
private theorem closed1_262 : ClosedState 0 238 (0x800000002200c080000000000000000000000000, 0x2ba2000025e5d08b0000080000000000000000000000) :=
(br 156
(k 4 7 0x2e497057a6a4956716a0d923e9a92111a59937)
closed1_261)

set_option maxHeartbeats 8000000 in
private theorem closed1_263 : ClosedState 0 238 (0x800000002200c080000000000000000000000000, 0x2aa2000025e5d08b0000080000000000000000000000) :=
(br 168
closed1_260
closed1_262)

set_option maxHeartbeats 8000000 in
private theorem closed1_264 : ClosedState 0 238 (0x100800000002600c000000000000000000000000000, 0x402aa2010025e5d18b0080080000000000000000000000) :=
(br 172
(k 3 4 0x2424ec978b1)
(k 5 11 0x9084fa6a1771629097a2423444e8b926e5d94d14517a2e44f8b126ea0890a7a2822c49b9821994d539))

set_option maxHeartbeats 8000000 in
private theorem closed1_265 : ClosedState 0 238 (0x100800000002200c000000000000000000000000000, 0x402aa2010025e5d18b0080080000000000000000000000) :=
(br 122
closed1_264
(k 4 7 0x5d8469922e4589592f521))

set_option maxHeartbeats 8000000 in
private theorem closed1_266 : ClosedState 0 238 (0x100800000002200c000000000000000000000000000, 0x402aa2010025e5d08b0080080000000000000000000000) :=
(br 120
(k 3 5 0x35c5e4b9a465a541)
closed1_265)

set_option maxHeartbeats 8000000 in
private theorem closed1_267 : ClosedState 0 238 (0x100800000002200c000000000000000000000000000, 0x2aa2010025e5d08b0080080000000000000000000000) :=
(br 182
(k 4 8 0xa08bd05bd4d276514ac992728a9)
closed1_266)

set_option maxHeartbeats 8000000 in
private theorem closed1_268 : ClosedState 0 238 (0x100800000002200c000000000000000000000000000, 0x2aa2000025e5d08b0080080000000000000000000000) :=
(br 152
(k 3 5 0x4bc9d95926e13b2f4f1)
closed1_267)

set_option maxHeartbeats 8000000 in
private theorem closed1_269 : ClosedState 0 238 (0xc00000002200c000000000000000000000000000, 0x2ba2000025e5d08b0880080008080000000000000000) :=
(br 154
(k 0 0 0x0)
(k 5 13 0x4dcaa92728a3249696524a12d1ca3445e9e2978788c11a22347a93926ea685a49b9e262878ab21762f531))

set_option maxHeartbeats 8000000 in
private theorem closed1_270 : ClosedState 0 238 (0xc00000002200c000000000000000000000000000, 0x2ba2000025e5d08b0880080008000000000000000000) :=
(br 67
(k 5 10 0xbb192354b18f105d9aa23c6293e28c12d2ec918d923e788f52b24c577)
closed1_269)

set_option maxHeartbeats 8000000 in
private theorem closed1_271 : ClosedState 0 238 (0xc00000002200c000000000000000000000000000, 0x2ba2000025e5d08b0880080000000000000000000000) :=
(br 75
(k 3 4 0x26a3047888d)
closed1_270)

set_option maxHeartbeats 8000000 in
private theorem closed1_272 : ClosedState 0 238 (0xc00000002200c000000000000000000000000000, 0x2ba2000025e5d08b0080080000000000000000000000) :=
(br 107
(k 2 2 0x96921)
closed1_271)

set_option maxHeartbeats 8000000 in
private theorem closed1_273 : ClosedState 0 238 (0x800080002200c000008000000000000000000000, 0x2ba2400025e5d08b0084080000000000000000000000) :=
(br 84
(k 4 6 0x13516248c93824cbd182a08b9)
(k 5 10 0x3c4588992b221c6494d0d94d44849c8f107897a2e4648932deb38872340b917a7aa6a4c4969251e221c97))

set_option maxHeartbeats 8000000 in
private theorem closed1_274 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b008408820a400000000000000000) :=
(br 89
(k 5 8 0x1ea5e8e50f51a21b2244908ee528514a926a2743a8e5264564a6818c772a4b1)
(k 4 6 0x2f4729b71161aa505751452464c4f1))

set_option maxHeartbeats 8000000 in
private theorem closed1_275 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b008408800a400000000000000000) :=
(br 81
(k 4 8 0x135132494354a52422f4588e5)
closed1_274)

set_option maxHeartbeats 8000000 in
private theorem closed1_276 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b0084088008400000000000000000) :=
(br 73
(k 5 9 0xf52421e23d4b392109290e23c33a820ee5987a94654937)
closed1_275)

set_option maxHeartbeats 8000000 in
private theorem closed1_277 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b0084088008000000000000000000) :=
(br 70
(k 4 7 0x4e4908d92c616f26e9c9ca2427895d)
closed1_276)

set_option maxHeartbeats 8000000 in
private theorem closed1_278 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b0084088000000000000000000000) :=
(br 75
(k 5 6 0x68926364564379521520de9c91a1654d44848d135394a3)
closed1_277)

set_option maxHeartbeats 8000000 in
private theorem closed1_279 : ClosedState 0 238 (0x800080002200c000000000000000000000000000, 0x2ba2400025e5d08b0084080000000000000000000000) :=
(br 87
closed1_273
closed1_278)

set_option maxHeartbeats 8000000 in
private theorem closed1_280 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba34000a5e5d48b0884080000000000000000000000) :=
(br 146
(k 3 6 0x2ce2c49197654927)
(k 5 12 0x968b32762d45c84b92111a57c9893724e2ccbd0b8a5a5886249b89b1a25b52d1215544854556448539))

set_option maxHeartbeats 8000000 in
private theorem closed1_281 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba24000a5e5d48b0884080000000000000000000000) :=
(br 160
(k 4 6 0x2c25f4af896945564176969252beb288d)
closed1_280)

set_option maxHeartbeats 8000000 in
private theorem closed1_282 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba24000a5e5d48b0084080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_281)

set_option maxHeartbeats 8000000 in
private theorem closed1_283 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba24000a5e5d08b0084080000000000000000000000) :=
(br 122
(k 5 16 0xb31769a8b124a23460921172a0939059c9b8991729aa82b298d2de26a4e4a50515412dabc93712f59559)
closed1_282)

set_option maxHeartbeats 8000000 in
private theorem closed1_284 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba2400025e5d08b0084080000000000000000000000) :=
(br 143
closed1_279
closed1_283)

set_option maxHeartbeats 8000000 in
private theorem closed1_285 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba2400025e5d08b0080080000000000000000000000) :=
(br 98
(k 5 12 0x1412462bc5892708724e4f8e51665bc6b8528bd15924ea29374b4f1)
closed1_284)

set_option maxHeartbeats 8000000 in
private theorem closed1_286 : ClosedState 0 238 (0x800000002200c000000000000000000000000000, 0x2ba2000025e5d08b0080080000000000000000000000) :=
(br 158
closed1_272
closed1_285)

set_option maxHeartbeats 8000000 in
private theorem closed1_287 : ClosedState 0 238 (0x800000100200000002200c000000000000000000000000000, 0x6aa2900025e5d00b0000080000000000000000000000) :=
(br 120
(k 4 8 0x2f49494672a3e4bcaf96f)
(k 5 12 0x12d166688b59591622d44a4e523a57d2109497725e5f4a29652b27a8bd2bec28484b5a3e4dd35))

set_option maxHeartbeats 8000000 in
private theorem closed1_288 : ClosedState 0 238 (0x800000100200000002200c000000000000000000000000000, 0x2aa2900025e5d00b0000080000000000000000000000) :=
(br 174
(k 5 14 0x4855908f9215dc9796f12d242598af26a33caf8d72f448929)
closed1_287)

set_option maxHeartbeats 8000000 in
private theorem closed1_289 : ClosedState 0 238 (0x8000100200000002200c000000000000000000000000000, 0xc00002aa2900025e5d00b0800080000000000000000000000) :=
(br 183
(k 4 8 0x3945c49492112148c9f2fa3244bc949211de5c497)
(k 5 11 0x6792f1de57c7891f1ab23e28c6792f1de4b42e25192112123a3e8b919e3d47797a2459f))

set_option maxHeartbeats 8000000 in
private theorem closed1_290 : ClosedState 0 238 (0x8000100200000002200c000000000000000000000000000, 0x800002aa2900025e5d00b0800080000000000000000000000) :=
(br 194
(k 3 6 0xb68bd2ca5f4918c9)
closed1_289)

set_option maxHeartbeats 8000000 in
private theorem closed1_291 : ClosedState 0 238 (0x100200000002200c000000000000000000000000000, 0x800002aa2900025e5d00b0800080000000000000000000000) :=
(br 187
closed1_290
(k 5 12 0x4097d1624d5931e21212cc1211827a8f15b44883d454a425e94518a1364b4cf27d6f))

set_option maxHeartbeats 8000000 in
private theorem closed1_292 : ClosedState 0 238 (0x100200000002200c000000000000000000000000000, 0x800002aa2900025e5d00b0000080000000000000000000000) :=
(br 107
(k 3 4 0x1292e2b78f1)
closed1_291)

set_option maxHeartbeats 8000000 in
private theorem closed1_293 : ClosedState 0 238 (0x100200000002200c000000000000000000000000000, 0x2aa2900025e5d00b0000080000000000000000000000) :=
(br 195
closed1_288
closed1_292)

set_option maxHeartbeats 8000000 in
private theorem closed1_294 : ClosedState 0 238 (0x100200000002200c000000000000000000000000000, 0x2aa2800025e5d00b0000080000000000000000000000) :=
(br 156
(k 3 7 0x23a5bc599352d64bd87)
closed1_293)

set_option maxHeartbeats 8000000 in
private theorem closed1_295 : ClosedState 0 238 (0x300000002200c000000000000000000000000000, 0x802ba2800025e5d00b0800080000000000000000000000) :=
(br 195
(k 5 10 0x1a25b4788c5135574908b303d96d16a304f55645b49aaaa31e59c9488e9a22cd2f)
(k 3 5 0x5044882bd1f282554ef))

set_option maxHeartbeats 8000000 in
private theorem closed1_296 : ClosedState 0 238 (0x300000002200c000000000000000000000000000, 0x802ba2800025e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_295)

set_option maxHeartbeats 8000000 in
private theorem closed1_297 : ClosedState 0 238 (0x300000002200c000000000000000000000000000, 0x2ba2800025e5d00b0000080000000000000000000000) :=
(br 183
(k 5 9 0x5b477a52474909611ae11f5b4628ef24a2446bab219e35d4d)
closed1_296)

set_option maxHeartbeats 8000000 in
private theorem closed1_298 : ClosedState 0 238 (0x4000200000002200c000000000000000000000000000, 0x800002ba2900025e5d00b0880080000000000000000000000) :=
(br 87
(k 2 2 0x57cf1)
(k 5 10 0x4f91f0c50e51eaac94d28ab7890abe16f28c928f506ac94a7a9b91f152908ef5dc16d484728ef5bd67))

set_option maxHeartbeats 8000000 in
private theorem closed1_299 : ClosedState 0 238 (0x4000200000002200c000000000000000000000000000, 0x2ba2900025e5d00b0880080000000000000000000000) :=
(br 195
(k 4 7 0x1370929e24849ba8a57c4c555)
closed1_298)

set_option maxHeartbeats 8000000 in
private theorem closed1_300 : ClosedState 0 238 (0x4000200000002200c000000000000000000000000000, 0x2ba2900025e5d00b0800080000000000000000000000) :=
(br 103
(k 3 6 0x2c4599361c48f945)
closed1_299)

set_option maxHeartbeats 8000000 in
private theorem closed1_301 : ClosedState 0 238 (0x4000200000002200c000000000000000000000000000, 0x2ba2900025e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_300)

set_option maxHeartbeats 8000000 in
private theorem closed1_302 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x80008eba2940025e5d00b0004080000000000000000000000) :=
(br 77
(k 4 8 0x242159484728f128a1594856f5b537)
(k 5 8 0x9ba4213a3648f9453bc3c45152923e192908a29711ca47c6bab233ca9))

set_option maxHeartbeats 8000000 in
private theorem closed1_303 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x80008eba2940025e5d00b0000080000000000000000000000) :=
(br 98
(k 1 1 0xd7)
closed1_302)

set_option maxHeartbeats 8000000 in
private theorem closed1_304 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x800086ba2940025e5d00b0000080000000000000000000000) :=
(br 175
(k 4 10 0xc9a8ab799f4dc6b8c115e39521)
closed1_303)

set_option maxHeartbeats 8000000 in
private theorem closed1_305 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x800086ba2900025e5d00b0000080000000000000000000000) :=
(br 154
(k 2 3 0x514af99f)
closed1_304)

set_option maxHeartbeats 8000000 in
private theorem closed1_306 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x800006ba2900025e5d00b0000080000000000000000000000) :=
(br 179
(k 4 6 0x4846795f5143d4a68cf2520949ca7796d5156f)
closed1_305)

set_option maxHeartbeats 8000000 in
private theorem closed1_307 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x6ba2900025e5d00b0000080000000000000000000000) :=
(br 195
(k 5 11 0x2525bcf11eab89355942cc9a93725e2da788e518a57c67ab22524d555)
closed1_306)

set_option maxHeartbeats 8000000 in
private theorem closed1_308 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x2ba2900025e5d00b0000080000000000000000000000) :=
(br 174
closed1_301
closed1_307)

set_option maxHeartbeats 8000000 in
private theorem closed1_309 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x2ba2800025e5d00b0000080000000000000000000000) :=
(br 156
closed1_297
closed1_308)

set_option maxHeartbeats 8000000 in
private theorem closed1_310 : ClosedState 0 238 (0x200000002200c000000000000000000000000000, 0x2aa2800025e5d00b0000080000000000000000000000) :=
(br 168
closed1_294
closed1_309)

set_option maxHeartbeats 8000000 in
private theorem closed1_311 : ClosedState 0 238 (0x8100000000002200c000000000000000000000000000, 0x2042aa2a10025e5d00b0080080000000000000000000000) :=
(br 122
(k 5 14 0x49d612ba674569251265d8d94d4a6824c9f26a5fc364b5a4ea084dc5d8934844dc6ca6ab391d)
(k 3 4 0x1e2344908d9))

set_option maxHeartbeats 8000000 in
private theorem closed1_312 : ClosedState 0 238 (0x8100000000002200c000000000000000000000000000, 0x42aa2a10025e5d00b0080080000000000000000000000) :=
(br 185
(k 4 9 0x1ea59d212825d8c51b23c527)
closed1_311)

set_option maxHeartbeats 8000000 in
private theorem closed1_313 : ClosedState 0 238 (0x8100000000002200c000000000000000000000000000, 0x42aa2a00025e5d00b0080080000000000000000000000) :=
(br 152
(k 4 10 0x11d12124e514bd122324588bb9274f4978d9)
closed1_312)

set_option maxHeartbeats 8000000 in
private theorem closed1_314 : ClosedState 0 238 (0x8000000000002200c000000000000000000000000000, 0x42ba2a00025e5d00b0080080000000000000000000000) :=
(br 158
(k 5 11 0x1751b27a9730f1534b7823ab0962364608c9555211251ae4754517526a5bc6a9452b23944dcf131e35d5d)
(k 3 4 0x24e48cb7931))

set_option maxHeartbeats 8000000 in
private theorem closed1_315 : ClosedState 0 238 (0x8000000000002200c000000000000000000000000000, 0x42aa2a00025e5d00b0080080000000000000000000000) :=
(br 168
closed1_313
closed1_314)

set_option maxHeartbeats 8000000 in
private theorem closed1_316 : ClosedState 0 238 (0x8000000000002200c000000000000000000000000000, 0x2aa2a00025e5d00b0080080000000000000000000000) :=
(br 178
(k 5 10 0x989a22c49baa23246285e9b228a364f50d51e24c541)
closed1_315)

set_option maxHeartbeats 8000000 in
private theorem closed1_317 : ClosedState 0 238 (0x8000000000002200c000000000000000000000000000, 0x2aa2a00025e5d00b0000080000000000000000000000) :=
(br 103
(k 4 7 0x564dea824f45456f3d537)
closed1_316)

set_option maxHeartbeats 8000000 in
private theorem closed1_318 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0x20aaa2a40065e5d08b0890080000000000000000000000) :=
(br 172
(k 5 10 0x24224a484a28bd394574c194d28a47c9396d16278899)
(k 5 11 0x17a3144c8b11b25dc7893725e34428a5347296524a3d52917a0a69e2485294dc93))

set_option maxHeartbeats 8000000 in
private theorem closed1_319 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a40065e5d08b0890080000000000000000000000) :=
(br 181
(k 2 2 0xc3945)
closed1_318)

set_option maxHeartbeats 8000000 in
private theorem closed1_320 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a40065e5d08b0880080000000000000000000000) :=
(br 100
(k 2 2 0x9292f)
closed1_319)

set_option maxHeartbeats 8000000 in
private theorem closed1_321 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a00065e5d08b0880080000000000000000000000) :=
(br 154
(k 3 5 0x2f49292f26e17a2bcf5)
closed1_320)

set_option maxHeartbeats 8000000 in
private theorem closed1_322 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a00065e5d00b0880080000000000000000000000) :=
(br 119
(k 2 2 0x9092f)
closed1_321)

set_option maxHeartbeats 8000000 in
private theorem closed1_323 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a00065e5d00b0800080000000000000000000000) :=
(br 103
(k 4 7 0x5c8d109f16a282c5a425d492963)
closed1_322)

set_option maxHeartbeats 8000000 in
private theorem closed1_324 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a00065e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_323)

set_option maxHeartbeats 8000000 in
private theorem closed1_325 : ClosedState 0 238 (0x80100000000002200c000000000000000000000000000, 0xaaa2a00025e5d00b0000080000000000000000000000) :=
(br 142
(k 5 9 0x729772d261c244c1b42498514d11ca595591394d44d4f5)
closed1_324)

set_option maxHeartbeats 8000000 in
private theorem closed1_326 : ClosedState 0 238 (0x80400000000002200c000000000000000000000000000, 0x84aba2a00025e5d00b0000080000000000000000000000) :=
(br 148
(k 5 11 0xb4877a722725a4a68ef5b4a09450e55ecb195d05da4e39535)
(k 4 13 0x9c8364588f1182a08ef1ca535212c64bc9291d))

set_option maxHeartbeats 8000000 in
private theorem closed1_327 : ClosedState 0 238 (0x80400000000002200c000000000000000000000000000, 0x4aba2a00025e5d00b0000080000000000000000000000) :=
(br 183
(k 3 7 0x8fa52908e55b4bd8ef)
closed1_326)

set_option maxHeartbeats 8000000 in
private theorem closed1_328 : ClosedState 0 238 (0x80400000000002200c000000000000000000000000000, 0xaba2a00025e5d00b0000080000000000000000000000) :=
(br 178
(k 4 8 0x33cd3a724a5353d48e8f1)
closed1_327)

set_option maxHeartbeats 8000000 in
private theorem closed1_329 : ClosedState 0 238 (0xc0004000000002200c000000000000000000000000000, 0x2afa3a00025e5d08b0000080000000000000000000000) :=
(br 172
(k 3 7 0x1ea688f11ca4dc938c5)
(k 5 12 0x49cd10689615ec62937474b6868849d8733667dbd17668462cb597d2e2949373d44746291f26ea68bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_330 : ClosedState 0 238 (0xc0004000000002200c000000000000000000000000000, 0x2afa3a00025e5d00b0000080000000000000000000000) :=
(br 119
(k 2 3 0x344c9961)
closed1_329)

set_option maxHeartbeats 8000000 in
private theorem closed1_331 : ClosedState 0 238 (0x80004000000002200c000000000000000000000000000, 0x6afa3a00025e5d00b0000080000000000000000000000) :=
(br 172
(k 4 8 0x26a5bc7892924249c778e5)
(k 5 15 0x1294749a92502bd2126a60d1f13e4bc9289d18a939371e20e524a789271ea4d49b9212d6ae961))

set_option maxHeartbeats 8000000 in
private theorem closed1_332 : ClosedState 0 238 (0x80004000000002200c000000000000000000000000000, 0x2afa3a00025e5d00b0000080000000000000000000000) :=
(br 178
closed1_330
closed1_331)

set_option maxHeartbeats 8000000 in
private theorem closed1_333 : ClosedState 0 238 (0x80004000000002200c000000000000000000000000000, 0xafa3a00025e5d00b0000080000000000000000000000) :=
(br 177
(k 0 0 0x0)
closed1_332)

set_option maxHeartbeats 8000000 in
private theorem closed1_334 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xafe7a00425e5d00b0000080000000000000000000000) :=
(br 122
(k 4 9 0x4a48f93515e3047296f0c38cf5b45c95d1ca9b963)
(k 5 14 0x4bc5081de2e5871e23045796f26a4dd1d47c3443449b8f14749a9275942a49a8af242678d9))

set_option maxHeartbeats 8000000 in
private theorem closed1_335 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xafe7a00025e5d00b0000080000000000000000000000) :=
(br 146
(k 0 0 0x0)
closed1_334)

set_option maxHeartbeats 8000000 in
private theorem closed1_336 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xafa7a00025e5d00b0000080000000000000000000000) :=
(br 166
(k 5 13 0x304b19734747891f0938f523a28cb49374a4e526a3bd3924a23e5d45096117a3c521)
closed1_335)

set_option maxHeartbeats 8000000 in
private theorem closed1_337 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xafa3a00025e5d00b0000080000000000000000000000) :=
(br 162
closed1_333
closed1_336)

set_option maxHeartbeats 8000000 in
private theorem closed1_338 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xafa2a00025e5d00b0000080000000000000000000000) :=
(br 160
(k 5 12 0x26ab094d23e5645e92112725eae85149d0d5a4e9a8bd5943042eaae94d484629253c48e8ef)
closed1_337)

set_option maxHeartbeats 8000000 in
private theorem closed1_339 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xaba2a00025e5d00b0000080000000000000000000000) :=
(br 170
closed1_328
closed1_338)

set_option maxHeartbeats 8000000 in
private theorem closed1_340 : ClosedState 0 238 (0x80000000000002200c000000000000000000000000000, 0xaaa2a00025e5d00b0000080000000000000000000000) :=
(br 168
closed1_325
closed1_339)

set_option maxHeartbeats 8000000 in
private theorem closed1_341 : ClosedState 0 238 (0x100002200c000000080000000000000000000, 0x8aaa2a40025e5d00b0000080000000000000000000000) :=
(br 168
(k 4 9 0xac8ce97130a554be9773d42e4b49292b2a0923)
(k 5 7 0xaa860a522524b5770cf2b2b58948cf234938249291423d4a9))

set_option maxHeartbeats 8000000 in
private theorem closed1_342 : ClosedState 0 238 (0x100002200c000000000000000000000000000, 0x8aba2a40025e5d00b0000080080000000000000000000) :=
(br 77
(k 3 5 0x554aea5251456541)
(k 5 9 0x34623e4f4ae9892825983c53d5dc4a45045e8a09624b4f123a2526795207b2daaa9411295748d))

set_option maxHeartbeats 8000000 in
private theorem closed1_343 : ClosedState 0 238 (0x100002200c000000000000000000000000000, 0x8aaa2a40025e5d00b0000080080000000000000000000) :=
(br 168
(k 4 11 0x1ca15562cc499d2c264caeb466dc59923)
closed1_342)

set_option maxHeartbeats 8000000 in
private theorem closed1_344 : ClosedState 0 238 (0x100002200c000000000000000000000000000, 0x8aaa2a40025e5d00b0000080000000000000000000000) :=
(br 79
closed1_341
closed1_343)

set_option maxHeartbeats 8000000 in
private theorem closed1_345 : ClosedState 0 238 (0x100002200c000000000000000000000000000, 0x8aaa2a00025e5d00b0000080000000000000000000000) :=
(br 154
(k 3 4 0x2524f47291d)
closed1_344)

set_option maxHeartbeats 8000000 in
private theorem closed1_346 : ClosedState 0 238 (0x80000002200c000000080000000000000000000, 0x8aaa2a40125e5d00b0000080000000000000000000000) :=
(br 168
(k 5 8 0x9494d1ae1ca67d772c69683fa6209c9274a4ba9a22f4f5)
(k 5 9 0x968ae9651ca234d117a0c14a4aea4e1a233ca909c82c440a5a789ca504c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_347 : ClosedState 0 238 (0x80000002200c000000080000000000000000000, 0x8aaa2a00125e5d00b0000080000000000000000000000) :=
(br 154
(k 3 4 0x24e4b48e931)
closed1_346)

set_option maxHeartbeats 8000000 in
private theorem closed1_348 : ClosedState 0 238 (0x1000000080000002200c000000000000000000000000000, 0x8eaa2a40125e5d00b0000080080000000000000000000) :=
(br 114
(k 5 8 0x5352d23e5542c69cada514534ac9391591ea948b3246a8931)
(k 4 7 0x47466a7228a4b4ac9775b4a683d4a28bd4b551))

set_option maxHeartbeats 8000000 in
private theorem closed1_349 : ClosedState 0 238 (0x80000002200c000000000000000000000000000, 0x8eaa2a40125e5d00b0000080080000000000000000000) :=
(br 184
closed1_348
(k 4 6 0x2daa69612b21273c5550968c94a551))

set_option maxHeartbeats 8000000 in
private theorem closed1_350 : ClosedState 0 238 (0x80000002200c000000000000000000000000000, 0x8eaa2a00125e5d00b0000080080000000000000000000) :=
(br 154
(k 4 6 0x2a26dca08948cf5ac8e931)
closed1_349)

set_option maxHeartbeats 8000000 in
private theorem closed1_351 : ClosedState 0 238 (0x80000002200c000000000000000000000000000, 0x8aaa2a00125e5d00b0000080080000000000000000000) :=
(br 174
(k 5 10 0x25e2825453512d11a314c48bd25e2a4a28bf9752aa3142f4499461b22f56f09197ab18b5544f1)
closed1_350)

set_option maxHeartbeats 8000000 in
private theorem closed1_352 : ClosedState 0 238 (0x80000002200c000000000000000000000000000, 0x8aaa2a00125e5d00b0000080000000000000000000000) :=
(br 79
closed1_347
closed1_351)

set_option maxHeartbeats 8000000 in
private theorem closed1_353 : ClosedState 0 238 (0x8000002200c000000000000000000000000000, 0x8aaa2a80125e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
(k 5 11 0x1e233c9291d5ec1ea1222e4d15445e8689524f82a232b32244b68bd2ba598564b694d4b57730e1e247545))

set_option maxHeartbeats 8000000 in
private theorem closed1_354 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x88aaa6a88125e5d00b0800080008000000000000000000) :=
(br 147
(k 5 10 0x5542e54d4e45e92505ca6aa084f8bd18261cbbaa27a89492d2f6788ef)
(k 4 11 0x96aa20648d94e58725a63c6795521c7a94d))

set_option maxHeartbeats 8000000 in
private theorem closed1_355 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x88aaa2a88125e5d00b0800080008000000000000000000) :=
(br 162
(k 4 7 0xaf1351ca528c908d494778cf)
closed1_354)

set_option maxHeartbeats 8000000 in
private theorem closed1_356 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x88aaa2a88125e5d00b0800080000000000000000000000) :=
(br 75
(k 0 0 0x0)
closed1_355)

set_option maxHeartbeats 8000000 in
private theorem closed1_357 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x88aaa2a88125e5d00b0000080000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed1_356)

set_option maxHeartbeats 8000000 in
private theorem closed1_358 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x8aaa2a88125e5d00b0000080000000000000000000000) :=
(br 183
(k 0 0 0x0)
closed1_357)

set_option maxHeartbeats 8000000 in
private theorem closed1_359 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x8aaa2a80125e5d00b0000080000000000000000000000) :=
(br 151
closed1_353
closed1_358)

set_option maxHeartbeats 8000000 in
private theorem closed1_360 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x8aaa2a00125e5d00b0000080000000000000000000000) :=
(br 155
closed1_352
closed1_359)

set_option maxHeartbeats 8000000 in
private theorem closed1_361 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x8aaa2a00025e5d00b0000080000000000000000000000) :=
(br 144
closed1_345
closed1_360)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x2200c000000000000000000000000000, 0x25e5d00b0000000000000000000000000000) :=
(br 171
(br 173
closed1_9
(br 168
closed1_30
(br 183
closed1_36
(br 169
closed1_52
(br 167
closed1_53
(br 158
closed1_58
closed1_78))))))
(br 173
(br 119
(k 5 12 0x11f2764d4948c125c4fc8709daee4f8499922ecaf8588bb11f3024ecaaa5251567)
(br 167
closed1_80
(br 103
closed1_91
(br 107
(k 4 7 0x5892d26218a544989524845b929)
(br 91
closed1_93
(br 179
closed1_106
closed1_113))))))
(br 169
(br 165
closed1_118
(br 107
(k 5 12 0x6c95913235458ade4c4908b70fe4a418ac192d0fe1624b45e9215bc1de3988b5451d)
(br 75
closed1_123
(br 179
closed1_128
(br 91
closed1_142
closed1_160)))))
(br 165
(br 119
(k 5 8 0x18f2765dc6892d12d2769e896aa205d95e6494513e2f525)
(br 175
closed1_162
(br 167
closed1_168
(br 142
closed1_172
closed1_190))))
(br 167
(br 119
(k 5 11 0x4e49682dd3928a948344b496f172949632b2b293d0c69694a57716f1aa4f4b1)
(br 159
closed1_191
(br 179
closed1_202
closed1_216)))
(br 161
(br 91
closed1_219
(br 87
closed1_224
(br 75
closed1_230
closed1_249)))
(br 91
closed1_259
(br 159
(br 119
(k 5 11 0x5bc8f172a685ca465649a88d11f11aa285889d939262544c917a928c5)
(br 103
closed1_263
(br 168
closed1_268
closed1_286)))
(br 157
closed1_310
(br 175
closed1_317
(br 179
closed1_340
closed1_361)))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x1020000001002280c000000000000000000000000000, 0x44800000500c5d00b0100000000000000000000000000) :=
(br 166
(k 4 7 0x65c9d8b904ecd94b56116a5cc2c52b)
(k 5 9 0x2c223c5d8b744c9593b26e2b642c16e8993b2561b29ba5a52425256dad4e555))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x1020000001002280c000000000000000000000000000, 0x4800000500c5d00b0100000000000000000000000000) :=
(br 178
(k 3 5 0x8984b494b5aaa949)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x1020000001002280c000000000000000000000000000, 0x800000500c5d00b0100000000000000000000000000) :=
(br 174
(k 4 11 0x4ac9689516a4ecb998b11e57ca9947)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x1020000001002280c000000000000000000000000000, 0x800000100c5d00b0100000000000000000000000000) :=
(br 146
(k 2 2 0x57913)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0xa0000001002280c000000000000000000000000000, 0x81800080100c5d00b0100000000000000000000000000) :=
(br 183
(k 2 2 0x9592d)
(k 5 11 0x15e2dd31292504958b309495527a4ed772b62cc33a7e1352564ecb74e42c221c3fa264fc959832624ed2d))

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0xa0000001002280c000000000000000000000000000, 0x81800000100c5d00b0100000000000000000000000000) :=
(br 155
(k 3 5 0x1292624d49693b)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0xa0000001002280c000000000000000000000000000, 0x1800000100c5d00b0100000000000000000000000000) :=
(br 179
(k 1 1 0x10b)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x20000001002280c000000000000000000000000000, 0x1880200100c5d00b0100000000000000000000000000) :=
(br 152
(k 5 13 0x27abb8874fc4b5471721722dc6493ac88958b92524957b13e27e51caaa724dc54d61)
(k 5 13 0x2ec25d3d25213f21c2bcc11723245e91b176448b789f10e59d6112d14621c4b8ee2725b95f))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x20000001002280c000000000000000000000000000, 0x1880000100c5d00b0100000000000000000000000000) :=
(br 157
(k 5 11 0x59c94961161172a39352620458971826c8b516e44ca3ade9e937)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x20000001002280c000000000000000000000000000, 0x1800000100c5d00b0100000000000000000000000000) :=
(br 167
closed2_6
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x20000001002280c000000000000000000000000000, 0x800000100c5d00b0100000000000000000000000000) :=
(br 172
closed2_3
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x20000001002280c000000000000000000000000000, 0x100c5d00b0100000000000000000000000000) :=
(br 171
(k 5 11 0x4c52b27644c14a2bc5098a2ec608a989d9471a62ec62895294959024dd2d)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x200000020700100c5d00b0100000040000000000000000000) :=
(br 172
(k 5 13 0x12d1514a574a687f4ad8b1311ae4fd530a9a564487652b27e535492de27e4c561)
(k 4 8 0x26226a0f6969412ee54c9f8b08b94c575))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x20700100c5d00b0100000040000000000000000000) :=
(br 193
(k 0 0 0x0)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x20300100c5d00b0100000040000000000000000000) :=
(br 158
(k 3 7 0x122364458c927e6b91f)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x20200100c5d00b0100000040000000000000000000) :=
(br 156
(k 0 0 0x0)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x20200100c5d00b0100000000000000000000000000) :=
(br 78
(k 2 2 0x62d2b)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x808000001002280c000000000000000000000000000, 0x20000100c5d00b0100000000000000000000000000) :=
(br 157
(k 2 2 0x9693d)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x800200001002280c000000000000000000000000000, 0x28400100c5d00b0100000000000000000000000000) :=
(br 179
(k 0 0 0x0)
(k 5 12 0x44ca78e6578d74b56f0a71ae4fd0b0b0a264c49aab61611ae969755440b6adea99792a253d2d262ac937))

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x800200001002280c000000000000000000000000000, 0x28000100c5d00b0100000000000000000000000000) :=
(br 158
(k 4 9 0xa52165542749b89b25cda8d32c226ead8d7)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x800004001002280c000000000000000000000000000, 0x2028200100c5d00b0100000040000000000000000000) :=
(br 64
(k 4 11 0x2a62d4608c516e544a696f44c9b931)
(k 5 13 0xbd564b68a11a62d45285e8a1146304ab18a1261eca99313069b90b10b47425c5d8a513626513))

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x800004001002280c000000000000000000000000000, 0x2028200100c5d00b0100000000000000000000000000) :=
(br 78
(k 4 9 0x9883145289954cb0a2642c69937)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x1800100001002280c000000000000000000000000000, 0x120a8ac4100c5d00b0100000040010000000000000000) :=
(br 73
(k 0 0 0x0)
(k 5 11 0x45430a8a96e5c4ae8ab0e608aa5647d8526462d3111f11f2de54d1527a47489aca12a30a4c95f1622dcb5))

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x800100001002280c000000000000000000000000000, 0x120a8ac4100c5d00b0100000040010000000000000000) :=
(br 172
closed2_22
(k 5 8 0x11313d26228c8f91d2ac44ca495522a4c4959721672d644d1f14e35d63))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x800100001002280c000000000000000000000000000, 0x120a8a84100c5d00b0100000040010000000000000000) :=
(br 154
(k 0 0 0x0)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x120a8a84100c5d00b0100000040010000000000000000) :=
(br 156
closed2_24
(k 5 9 0x23a244bd1562e5533165bc27a8e8a986ba92ac86b9364c4262588a9ab24758b06253d474ac98b5452b))

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x120a8284100c5d00b0100000040010000000000000000) :=
(br 159
(k 5 15 0x2265546b9350594d95749ab322ecb902bc4b8ae1bcb18b31a7614b98771768f93926a35d53)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x12028284100c5d00b0100000040010000000000000000) :=
(br 167
(k 4 7 0x3246093f0d716e26cb90fe95913)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x2028284100c5d00b0100000040010000000000000000) :=
(br 176
(k 4 8 0x1724f44f4ac931604aa85ca7e95913)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x2028284100c5d00b0100000040000000000000000000) :=
(br 64
(k 5 13 0x792aa61cb694f23a28ca8a92959352ce1ae0b3156ac8d745447d552ce4d53f)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x2028284100c5d00b0100000000000000000000000000) :=
(br 78
(k 5 13 0x5cd7d2562ac8a9612c64d45848fa620fa454cd90b26aa9a7e5bc5acaa9731912aa9894f2ce4d539)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x2028204100c5d00b0100000000000000000000000000) :=
(br 155
(k 5 9 0x1312b24f46b834c3ca3a079474a6ab21631a68e89ea565a95529e4c539)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x2028200100c5d00b0100000000000000000000000000) :=
(br 150
closed2_21
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x28200100c5d00b0100000000000000000000000000) :=
(br 173
(k 5 9 0x98a3e53c2ca9b9352822bd2d2164540b944c9b8898af53cb3b4e35d3f)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x800000001002280c000000000000000000000000000, 0x28000100c5d00b0100000000000000000000000000) :=
(br 157
closed2_19
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x124920b80100c5d00b0100000000000000000000000000) :=
(br 150
(k 3 5 0x5e95654c94931)
(k 5 12 0x35c4c44ac98b165c89b30e584a981a6314ba9623045e8ab4ac33234c60a56504b912a4f56f))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x124920380100c5d00b0100000000000000000000000000) :=
(br 159
(k 5 15 0x1a305952b2e57b2825dc858859310589722ec8b2ce6c97518247c9684ad1527a29496a5223ead953)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x24920380100c5d00b0100000000000000000000000000) :=
(br 180
(k 3 5 0xb78969534ac4791f)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x4920380100c5d00b0100000000000000000000000000) :=
(br 177
(k 5 10 0x12d48c9291f2624fc9e82e498a2a535610b0a6235d5305c93f332584b4a624949b)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x920380100c5d00b0100000000000000000000000000) :=
(br 174
(k 4 9 0xbd2c64fc6995311e42c6089591f27e304b9)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x820380100c5d00b0100000000000000000000000000) :=
(br 168
(k 4 5 0x11e4fc4ac2e69591f454b9)
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x820300100c5d00b0100000000000000000000000000) :=
(br 155
(k 2 2 0x95931)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x1008000001002280c000000000000000000000000000, 0x820200100c5d00b0100000000000000000000000000) :=
(br 156
(k 4 10 0xb79632f623cb993f061515224b92622de4d94f)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x88000001002280c000000000000000000000000000, 0x81820300100c5d00b0100000000000000000000000000) :=
(br 150
(k 3 4 0x1311372de9e983)
(k 5 13 0x2ac5ca562cca085ca622ec4982e53125260c6b86b87f28242d6f28c4a9350b1246b193d))

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x88000001002280c000000000000000000000000000, 0x81820200100c5d00b0100000000000000000000000000) :=
(br 156
(k 0 0 0x0)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x88000001002280c000000000000000000000000000, 0x1820200100c5d00b0100000000000000000000000000) :=
(br 179
(k 0 0 0x0)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x2000019a0a12100c5d00b0100000000000000000000000000) :=
(br 174
(k 4 6 0x27a584438b116127a91929)
(k 5 10 0xb08535d4b393d18b5ec27a969675dc48c3e8328488b53225593d4e4a99371234b563))

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x2000018a0a12100c5d00b0100000000000000000000000000) :=
(br 168
(k 3 5 0x1352464e49b92d)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x2000018a0212100c5d00b0100000000000000000000000000) :=
(br 159
(k 2 2 0xb0929)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x18a0212100c5d00b0100000000000000000000000000) :=
(br 193
(k 1 1 0x129)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x18a0210100c5d00b0100000000000000000000000000) :=
(br 149
(k 4 7 0xa887f0b928c6089527a2d254d2d)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x18a0200100c5d00b0100000000000000000000000000) :=
(br 152
(k 4 11 0x18b2528a86725a9593927a54c9b961)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x1820200100c5d00b0100000000000000000000000000) :=
(br 167
closed2_45
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x820200100c5d00b0100000000000000000000000000) :=
(br 172
closed2_42
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x8000001002280c000000000000000000000000000, 0x820000100c5d00b0100000000000000000000000000) :=
(br 157
(k 5 11 0x9334c478489665889516f2524d53925a27ea8823c949255bcb18a6ac24dd59053d895bd3d)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x2080100001002280c000000000000000000000000000, 0x828800100e5d00b0100000000000000000000000000) :=
(br 138
(k 2 3 0x35cb5941)
(k 5 11 0x1130b51224dd3d14d57435ca095926e968c28b129a1644e8b92e2948628c92c69a86ba762364dd31))

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x24928b00100e5d00b0100000000000000000000000000) :=
(br 150
(k 5 10 0x29a5d45592930632e5dc898534f49b85d5a726e44c5b88754c67cb498763c44d35)
(k 5 17 0x4546c4b78931562ec599374f44dc5c4a9aea304bd92a2dc4545b90e2d4b48b92268d935))

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x4928b00100e5d00b0100000000000000000000000000) :=
(br 177
(k 5 9 0x23658a624b45988d9764dc9a85589191325a5b88d83f4dd3d)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x4828b00100e5d00b0100000000000000000000000000) :=
(br 168
(k 5 14 0x2dd1b13adb9974f4898c7a5a584c392926e2e444d35)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x828b00100e5d00b0100000000000000000000000000) :=
(br 174
(k 4 8 0x6c8d723617546d311154f4a889e929146a4935)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x828900100e5d00b0100000000000000000000000000) :=
(br 157
(k 3 7 0x17a54ccdb261cc89977)
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x828800100e5d00b0100000000000000000000000000) :=
(br 156
closed2_55
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x828800100c5d00b0100000000000000000000000000) :=
(br 133
(k 0 0 0x0)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x2080000001002280c000000000000000000000000000, 0x828000100c5d00b0100000000000000000000000000) :=
(br 159
(k 3 5 0x518c52262bc87)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x80004001002280c000000000000000000000000000, 0x200003828600100c5d00b0100000000080000000000000000) :=
(br 186
(k 5 11 0xa689c94127e4dd6f153454508b716f26e4ac3f8bb28c89818a4c8a12543653518257565)
(k 3 5 0x948608572dc3f96f))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x80004001002280c000000000000000000000000000, 0x200002828600100c5d00b0100000000080000000000000000) :=
(br 172
(k 5 8 0x12b26e0af66c919135bc5d9731932524dc4dc89aca45553)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x80004001002280c000000000000000000000000000, 0x200002828600100c5d00b0100000000000000000000000000) :=
(br 67
(k 3 7 0x15124c4f89916e284c5)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x80004001002280c000000000000000000000000000, 0x2828600100c5d00b0100000000000000000000000000) :=
(br 193
(k 4 8 0x1825b91d0af23a1fc2b92b10243937)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x80004001002280c000000000000000000000000000, 0x2828200100c5d00b0100000000000000000000000000) :=
(br 158
(k 5 12 0x2ac575bc3fa360af3062ec498a51231266b887365770932dc18260c690aa5645296a2c624d37)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x80100001002280c000000000000000000000000000, 0x2828284100c5d00b0100200002000000000000000000) :=
(br 183
(k 5 12 0x9e95e2c4d38ae10c3f9ae11626c5596e11635cb91291b22aa62ca9aea3165ed591691465ec2b96e95913)
(k 3 7 0x4335c8e9131fc9f967))

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x80100001002280c000000000000000000000000000, 0x2828284100c5d00b0100200000000000000000000000) :=
(br 73
(k 5 11 0x15e5b9890e62544e85746c3b85b85a4af1b261c98a36648d7)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x80100001002280c000000000000000000000000000, 0x2828284100c5d00b0100000000000000000000000000) :=
(br 93
(k 3 4 0x2264549891d)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x80100001002280c000000000000000000000000000, 0x2828204100c5d00b0100000000000000000000000000) :=
(br 155
(k 4 5 0xd92a25c854c5a98a8e931)
closed2_71)

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x4080000001002280c000000000000000000000000000, 0x82928344100c5d00b0100000000000000000000000000) :=
(br 164
(k 4 11 0x1232be5952b27e3244987f17646c4a53d)
(k 5 15 0xbd8608bd2a68589d1461fc2c51b1765dc49a2a2465bc9488d9769f91311b27e5bc364bd2b23253d))

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x4080000001002280c000000000000000000000000000, 0x82928304100c5d00b0100000000000000000000000000) :=
(br 154
(k 1 1 0x113)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x4080000001002280c000000000000000000000000000, 0x2928304100c5d00b0100000000000000000000000000) :=
(br 179
(k 3 4 0x13d22a4fd29)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x4080000001002280c000000000000000000000000000, 0x2828304100c5d00b0100000000000000000000000000) :=
(br 168
(k 4 8 0x1832ce16f48c94a7e2de9e93533e2524acd9)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x180000001002280c000000000000000000000000000, 0x6828304100c5d00b0100000000000000000000000000) :=
(br 158
(k 5 9 0x2ee30455846cab35c8981ae5e8c50fe8da3a42c9a937)
(k 5 10 0x11b065c932de919294fc5249f88e9629593714125658cbd90b0af96b4aca096259d830959794fd59))

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0xa7928304102e5d00b0100000000080000000000000000) :=
(br 81
(k 3 5 0x5bd232622ed77)
(k 5 10 0x2b9ae22a989350bb2de4ac5dc35d1509192b34e6caaa2ec555315d4b10b7a3616f2bc98aee4dd3d))

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0xa6928304102e5d00b0100000000080000000000000000) :=
(br 172
(k 3 4 0x9b9151532f6cb8bb)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0xa6928304102c5d00b0100000000080000000000000000) :=
(br 133
(k 2 2 0x364bb)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0xa6928304100c5d00b0100000000080000000000000000) :=
(br 137
(k 0 0 0x0)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0xa6928304100c5d00b0100000000000000000000000000) :=
(br 67
(k 4 6 0x578d724c8582b8d72e444cc9)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x80800001002280c000000000000000000000000000, 0x26928304100c5d00b0100000000000000000000000000) :=
(br 179
(k 2 3 0x10e35d29)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x80000005002280c000000000000000000000000000, 0xa6928f44100e5d00b0100000000000000000000000000) :=
(br 160
(k 4 6 0x1752c467cb794948ca9969)
(k 5 14 0x5b8d71621fc438b918217b35c3fa5628c0a33365d4c38565912a64a4c396e19d6f4ac919692622ed49))

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x80000005002280c000000000000000000000000000, 0xa6928b44100e5d00b0100000000000000000000000000) :=
(br 158
(k 4 11 0xc997b16654c4384d8d75bc499490fe2ed1b)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x80000005002280c000000000000000000000000000, 0xa6928b44100c5d00b0100000000000000000000000000) :=
(br 133
(k 4 8 0x17a12a364b089d5d44d8a30cdade5a549)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x80000005002280c000000000000000000000000000, 0x26928b44100c5d00b0100000000000000000000000000) :=
(br 179
(k 2 3 0x16e24d3d)
closed2_86)

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x80000005002280c000000000000000000000000000, 0x26928b04100c5d00b0100000000000000000000000000) :=
(br 154
(k 1 1 0xb7)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0xa6928b04146c5d00b0100000000000000000000000000) :=
(br 158
(k 5 12 0x30a1dc3221656f24622cbd9ae2cc5d9b215674cb796a09b5ad37)
(k 4 8 0xd715e4acaa8b50ba93129a21c499b258929))

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x26928b04146c5d00b0100000000000000000000000000) :=
(br 179
(k 2 2 0xcc949)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x26928b04144c5d00b0100000000000000000000000000) :=
(br 137
(k 0 0 0x0)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x26928b04104c5d00b0100000000000000000000000000) :=
(br 142
(k 2 2 0x9e92b)
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x26928b04100c5d00b0100000000000000000000000000) :=
(br 138
closed2_88
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x26928304100c5d00b0100000000000000000000000000) :=
(br 159
closed2_83
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x6928304100c5d00b0100000000000000000000000000) :=
(br 177
(k 5 12 0x35ca089b91d1372c42dc2bcb54f44dd5f10e8d96726a44c8593f)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x6828304100c5d00b0100000000000000000000000000) :=
(br 168
closed2_77
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x80000001002280c000000000000000000000000000, 0x2828304100c5d00b0100000000000000000000000000) :=
(br 174
closed2_76
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x2000800001002280c000000000000000000000000000, 0x218a8080100c5d00b0100000000000000000000000000) :=
(br 179
(k 3 6 0x5f494a6a4544493d)
(k 5 11 0xd72f4628874b469c4ba3e2cc5d825c24c9690b2525f53d65c25a2ecaea264548d89eaf6b091f4c434d3b))

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x2000800001002280c000000000000000000000000000, 0x218a8000100c5d00b0100000000000000000000000000) :=
(br 155
(k 0 0 0x0)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x2000800001002280c000000000000000000000000000, 0x18a8000100c5d00b0100000000000000000000000000) :=
(br 177
(k 4 5 0x22a4dc9889b8b15844dd3d)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x2000800001002280c000000000000000000000000000, 0x8a8000100c5d00b0100000000000000000000000000) :=
(br 172
(k 4 10 0x97137226969852aa23eb393d27635c4dd5f)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x3000000001002280c000000000000000000000000000, 0x9e8800100c5d00b0100000000000000000000000000) :=
(br 156
(k 5 12 0x8f9990b91d45089b8af23e4c49e8b52a644cb72be30a9d967)
(k 5 9 0x54d3b09f2ee5544f4b6aa6332176a98c5295372165052d))

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x3000000001002280c000000000000000000000000000, 0x9a8800100c5d00b0100000000000000000000000000) :=
(br 166
(k 4 9 0x3625d4c697b2764a40f69b98f4b4bb90b)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x3000000001002280c000000000000000000000000000, 0x8a8800100c5d00b0100000000000000000000000000) :=
(br 168
(k 4 8 0x18516f3324a48aa722464dd2d18522a9e93b)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x2000004001002280c000000000000000000000000000, 0x1818a8880100c5d00b0100000200000000000000000000) :=
(br 169
(k 5 7 0x2765290b0fa0e61b24b8bb44c6358117303d9513643fa7a5056d)
(k 4 7 0x9e92916e9d84f4899ae8d9410949ae2dd0b))

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x2000004001002280c000000000000000000000000000, 0x818a8880100c5d00b0100000200000000000000000000) :=
(br 180
(k 3 4 0x276314528bb)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x2000004001002280c000000000000000000000000000, 0x818a8880100c5d00b0100000000000000000000000000) :=
(br 81
(k 0 0 0x0)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x819a8a84100e5d00b0100000000000000000000000000) :=
(br 158
(k 4 9 0x5b49c82722dc5a9ae8d89114a48d6f)
(k 5 11 0x2e654d3926a44cbb969029a36534449532ee4c51f14d2aa4549191f5bca484e5131ae5bd41))

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x818a8a84100e5d00b0100000000000000000000000000) :=
(br 168
(k 3 6 0x46c5cc8d9772de57d13)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x818a8a84100c5d00b0100000000000000000000000000) :=
(br 133
(k 0 0 0x0)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x818a8884100c5d00b0100000000000000000000000000) :=
(br 157
(k 3 5 0x35caf8b78892e658da7)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x818a8880100c5d00b0100000000000000000000000000) :=
(br 150
closed2_107
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x818a8800100c5d00b0100000000000000000000000000) :=
(br 155
(k 5 12 0x584a89390912c29896327616a1b24b4949392da2c62a29691b5c45dd5326a4ecd74f42c583)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x18a8800100c5d00b0100000000000000000000000000) :=
(br 179
(k 5 12 0x1121924a41aa7a2a25a5132922ba23e5759b2d25044ec8926e4f4aa8a99292d29aa721125dd15)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x8a8800100c5d00b0100000000000000000000000000) :=
(br 172
closed2_104
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x2000000001002280c000000000000000000000000000, 0x8a8000100c5d00b0100000000000000000000000000) :=
(br 159
closed2_101
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x80001002280c000000004000000000000000000, 0x38a8200100c5d00b0100000400000000000000000000) :=
(br 152
(k 3 4 0x13f26c8f955)
(k 5 12 0xaf9532aa6c89f96d2ee18a2c51b25a54d3d16f59c3158305e8c92726c8a14ac1369e96925a8e91f))

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x80001002280c000000004000000000000000000, 0x28a8200100c5d00b0100000400000000000000000000) :=
(br 172
(k 5 12 0xb782ad3f23a4b4958959635bd3d3066b93113123a4d84749692b13f5bcc19ae4c565)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x80001002280c000000004000000000000000000, 0x28a8200100c5d00b0100000000000000000000000000) :=
(br 82
(k 3 5 0x968bd26247cd9)
closed2_118)

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x1000080001002280c000000000000000000000000000, 0x2ba8204100c5d00b0100000004000000000000000000) :=
(br 156
(k 5 9 0x4749597227a6b8ba965664d69312e21714ac8e91f0b7a7a2ec8f91d1b4b5)
(k 4 9 0x3646081823153d364ba96929a6b931))

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x1000080001002280c000000000000000000000000000, 0x2ba8200100c5d00b0100000004000000000000000000) :=
(br 150
(k 3 5 0x1631264a49891d)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x1000080001002280c000000000000000000000000000, 0x2aa8200100c5d00b0100000004000000000000000000) :=
(br 168
(k 4 7 0x9c93f12324a4b5ab12b2e4b2983)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x1000080001002280c000000000000000000000000000, 0x28a8200100c5d00b0100000004000000000000000000) :=
(br 169
(k 4 9 0x13123a4fc8f92d27a60ca88d7)
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x2000038a8210140c5d00b0100000006000000000000000000) :=
(br 63
(k 3 4 0x969512a613e1bd63)
(k 5 9 0x151364628b592d2564f85c87b16a27ca31252c454415c5b8c546cb384f4d925a545252524ad6f))

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x2000038a8210140c5d00b0100000004000000000000000000) :=
(br 73
(k 0 0 0x0)
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x38a8210140c5d00b0100000004000000000000000000) :=
(br 193
(k 4 6 0x1822f426c4789716e588c5)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x38a8210100c5d00b0100000004000000000000000000) :=
(br 142
(k 5 11 0x4f4524664a98b52ea5353d1720c51a6a48b92ea1b5654e44292d)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x38a8200100c5d00b0100000004000000000000000000) :=
(br 152
(k 3 6 0x1625ad3f2361628f92d)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x28a8200100c5d00b0100000004000000000000000000) :=
(br 172
closed2_123
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x28a8200100c5d00b0100000000000000000000000000) :=
(br 74
closed2_119
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x80001002280c000000000000000000000000000, 0x28a8000100c5d00b0100000000000000000000000000) :=
(br 157
(k 5 9 0x1771b23045dd850d913627452a569e826cd92548e953)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x38a9280504e5d00b0100000000000000000000000000) :=
(br 141
(k 5 9 0x26a2dc6c8c09772da30a5dd734f42722725dd3d35c8eaaa27a5b44f45e86d1228e969252a491f)
(k 3 4 0x8658cb989b))

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x38a9280104e5d00b0100000000000000000000000000) :=
(br 146
(k 0 0 0x0)
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x38a9280100e5d00b0100000000000000000000000000) :=
(br 138
(k 3 4 0xb716647c4f4bd)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x28a9280100e5d00b0100000000000000000000000000) :=
(br 172
(k 0 0 0x0)
closed2_134)

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x28a8280100e5d00b0100000000000000000000000000) :=
(br 160
(k 1 1 0x11f)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x28a8080100e5d00b0100000000000000000000000000) :=
(br 157
(k 1 1 0x129)
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x80200000001002280c000000000000000000000000000, 0x28a8080100c5d00b0100000000000000000000000000) :=
(br 133
(k 0 0 0x0)
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x80000000001002280c000000000000000000000000000, 0x3aa8080100c5d00b0100000000000000000000000000) :=
(br 157
(k 4 8 0xa6955252474a488f8d31ae26c525294fc8593d)
(k 5 12 0x554d92a22c4b9889173172224aa96f47c928928b5172b090b44d3f))

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x80000000001002280c000000000000000000000000000, 0x2aa8080100c5d00b0100000000000000000000000000) :=
(br 172
(k 5 15 0x1360b792947c4d95d2e46b9552265849ea7e57c9291d)
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x80000000001002280c000000000000000000000000000, 0x28a8080100c5d00b0100000000000000000000000000) :=
(br 169
closed2_138
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x200001002280c000000000000000000000000000, 0x838a8480100c5d00b0100000000000000000000000000) :=
(br 74
(k 4 6 0x2e625a5e44fd0b23ea98968d92ee4fc9d)
(k 5 11 0x35c25a4e4629292a66bade47c5b84987757c5bcaf8b51250c15d48982c24991e34c629531724a4d74fcb1))

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x200001002280c000000000000000000000000000, 0x828a8480100c5d00b0100000000000000000000000000) :=
(br 172
(k 5 8 0x991726c89faa242c25a4fd292a242dc7035c94a5ab79632be4fda7)
closed2_142)

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x200001002280c000000000000000000000000000, 0x828a8080100c5d00b0100000000000000000000000000) :=
(br 158
(k 5 9 0x92985364948c50898d71366c84d96aa982a627c7318a4a4d92945b84d8af14a34c9d)
closed2_143)

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x1000800001002280c000000010000000000000000000, 0x80018a8a8280100c5d00b0100020000080080000000000000) :=
(br 150
(k 3 6 0x44d611ae2ac94953)
(k 5 11 0x1722ac698a334e4b9230ce26c4a4858698d754c55a7a1155848f8ab1720af5dc6baa64e555))

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x80018a8a8280100c5d00b0100020010080080000000000000) :=
(br 75
(k 4 8 0x4c4af2165ec899a705e8b922624d1f216bb8d7)
(k 5 8 0x932c4256b797f674a985892914a42c11e2048f97689828c5c85748c9896f35d77))

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x80018a8a8280100c5d00b0100020000080080000000000000) :=
(br 76
closed2_145
closed2_146)

set_option maxHeartbeats 8000000 in
private theorem closed2_148 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x80018a8a8280100c5d00b0100020000080000000000000000) :=
(br 55
(k 3 5 0x9314a54c5e913)
closed2_147)

set_option maxHeartbeats 8000000 in
private theorem closed2_149 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x8001828a8280100c5d00b0100020000080000000000000000) :=
(br 175
(k 4 10 0x24664ca893d33658c5848a92b6ac4f48aade6b90b)
closed2_148)

set_option maxHeartbeats 8000000 in
private theorem closed2_150 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x8001828a8280100c5d00b0100020000000000000000000000) :=
(br 67
(k 4 8 0x859624ac8f8a513215e628d3)
closed2_149)

set_option maxHeartbeats 8000000 in
private theorem closed2_151 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x1828a8280100c5d00b0100020000000000000000000000) :=
(br 195
(k 4 7 0x16b2f68f8d722644844d2d29a55561)
closed2_150)

set_option maxHeartbeats 8000000 in
private theorem closed2_152 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x1828a8280100c5d00b0100000000000000000000000000) :=
(br 89
(k 2 3 0x2269e89b)
closed2_151)

set_option maxHeartbeats 8000000 in
private theorem closed2_153 : ClosedState 0 238 (0x1000800001002280c000000000000000000000000000, 0x828a8280100c5d00b0100000000000000000000000000) :=
(br 180
(k 3 4 0x8995305e92b6a555)
closed2_152)

set_option maxHeartbeats 8000000 in
private theorem closed2_154 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8b85100e5d00b0100000000000000000000000000) :=
(br 169
(k 5 14 0xbe8ab29204c59f5dd3d2565ec1ccbb92e58c4384f5775244acb747cc3925)
(k 5 15 0xbd98d0e62ac5196d0fe6bade47d2b2822c64ac5b8bb1829e8af91f23c48c0589ae9e9252f4609562e551))

set_option maxHeartbeats 8000000 in
private theorem closed2_155 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8b84100e5d00b0100000000000000000000000000) :=
(br 148
(k 0 0 0x0)
closed2_154)

set_option maxHeartbeats 8000000 in
private theorem closed2_156 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8b84100c5d00b0100000000000000000000000000) :=
(br 133
(k 3 4 0xb915665d5f)
closed2_155)

set_option maxHeartbeats 8000000 in
private theorem closed2_157 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8a84100c5d00b0100000000000000000000000000) :=
(br 156
(k 5 12 0x11f0d6985142544b94ac8e88f11d1b22ec2a29597261c4795557c898a8a5223a5542e52b22a2dd53)
closed2_156)

set_option maxHeartbeats 8000000 in
private theorem closed2_158 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8a80100c5d00b0100000000000000000000000000) :=
(br 150
(k 5 11 0x4f49c9b23147316e34c8e83653d2e626c5da2642d53)
closed2_157)

set_option maxHeartbeats 8000000 in
private theorem closed2_159 : ClosedState 0 238 (0x1000000001002280c000000000000000000000000000, 0x828a8280100c5d00b0100000000000000000000000000) :=
(br 159
closed2_153
closed2_158)

set_option maxHeartbeats 8000000 in
private theorem closed2_160 : ClosedState 0 238 (0x800001002280c000010000000000000000000000, 0xa38a8280100c5d00b0100000204080000000000000000) :=
(br 152
(k 5 10 0x4a59721647c6c81b25d8b30aebb8af27235c9308a8d91747d)
(k 4 6 0x23c931a609b116578499661b73644e91f2ed13))

set_option maxHeartbeats 8000000 in
private theorem closed2_161 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0xa38a8280100c5d00b0100010204080000000000000000) :=
(br 158
(k 5 12 0x9492525a02bade24c4b9b724669caf1661222f4bb44c2ca4ac8598d554b595312257d31)
(k 5 16 0x23665ca98c112e2d4d713a2e44d8499661ac11257a3e31423e6484997a2949697623e2750b))

set_option maxHeartbeats 8000000 in
private theorem closed2_162 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0xa38a8280100c5d00b0100000204080000000000000000) :=
(br 88
closed2_160
closed2_161)

set_option maxHeartbeats 8000000 in
private theorem closed2_163 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0xa38a8280100c5d00b0100000204000000000000000000) :=
(br 67
(k 4 8 0xc52bd131a64c444cc90d726c4f4ab)
closed2_162)

set_option maxHeartbeats 8000000 in
private theorem closed2_164 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0xa38a8280100c5d00b0100000200000000000000000000) :=
(br 74
(k 5 13 0x2f49702c45707e21d1b1261264795e2742c4b31921534c4579761ae25cab)
closed2_163)

set_option maxHeartbeats 8000000 in
private theorem closed2_165 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0xa38a8280100c5d00b0100000000000000000000000000) :=
(br 81
(k 5 13 0x42d7b2465e8b11a6274629290b927a4c4958d335c3782acb91a635c8711310e1bc499291562cc97)
closed2_164)

set_option maxHeartbeats 8000000 in
private theorem closed2_166 : ClosedState 0 238 (0x800001002280c000000000000000000000000000, 0x838a8280100c5d00b0100000000000000000000000000) :=
(br 177
(k 5 10 0x8f93d04796123e274bb44c9185589b2de6b8899a703e96626c608af5dc6b8d325c2e4648d712e34c87)
closed2_165)

set_option maxHeartbeats 8000000 in
private theorem closed2_167 : ClosedState 0 238 (0x200004001002280c000000000000000000000000000, 0x838a8a80140c5d00b0100000000000000000000000000) :=
(br 107
(k 5 11 0x6c9392522dc3f86ecc7aee65c890b7314b9a7a06c98a13e4488f4f4a690b44c07f18a9e9b25a52b)
(k 2 3 0x27cc389b))

set_option maxHeartbeats 8000000 in
private theorem closed2_168 : ClosedState 0 238 (0x200004001002280c000000000000000000000000000, 0x838a8a80100c5d00b0100000000000000000000000000) :=
(br 142
(k 0 0 0x0)
closed2_167)

set_option maxHeartbeats 8000000 in
private theorem closed2_169 : ClosedState 0 238 (0x4001002280c000000000000000000000000000, 0x838a8a80100c5d00b0100000000000000000000000000) :=
(br 169
closed2_168
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed2_170 : ClosedState 0 238 (0x100001002280c000000000000000000000000000, 0x838a8a84100c5d00b0100000000000000000000000000) :=
(br 175
(k 5 8 0x2e6aa94927a5bc172589412ca4f4524b293d4c52b1312564f553)
(k 5 11 0x762549e95628c0912e5132624f56309e949058a7a8e89491d2aa5cc554b98b523a4b89b17689aa64ad6f))

set_option maxHeartbeats 8000000 in
private theorem closed2_171 : ClosedState 0 238 (0x21002280c000000000000000000000000000, 0x838a8b84100c5d00b090000000c080000000000000000) :=
(br 177
(k 5 7 0x13144c9185e4a49134f56f0ce05dd3d26a5d8ee29d1f)
(k 5 10 0xb52824d4b71132564f48aa620b14f489ade61d531130b72a260cc3a56af923))

set_option maxHeartbeats 8000000 in
private theorem closed2_172 : ClosedState 0 238 (0x21002280c000000000000000000000000000, 0x838a8b84100c5d00b0900000004080000000000000000) :=
(br 75
(k 3 7 0xd34f4949350fa4c553)
closed2_171)

set_option maxHeartbeats 8000000 in
private theorem closed2_173 : ClosedState 0 238 (0x21002280c000000000000000000000000000, 0x838a8b84100c5d00b0900000004000000000000000000) :=
(br 67
(k 0 0 0x0)
closed2_172)

set_option maxHeartbeats 8000000 in
private theorem closed2_174 : ClosedState 0 238 (0x21002280c000000000000000000000000000, 0x838a8b84100c5d00b0900000000000000000000000000) :=
(br 74
(k 5 10 0x156474304ae9691b24c44f489ade61d5324622a2265dcb7aa648d5f)
closed2_173)

set_option maxHeartbeats 8000000 in
private theorem closed2_175 : ClosedState 0 238 (0x21002280c000000000000000000000000000, 0x838a8b84100c5d00b0100000000000000000000000000) :=
(br 107
(k 5 10 0x2c5492820d94f4a495113d4a45557713d47425cbba26a9963)
closed2_174)

set_option maxHeartbeats 8000000 in
private theorem closed2_176 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x83aa9b84120e5d00b0100000000000000000000000000) :=
(br 168
(k 4 6 0x2c64ac35c2c45189e98757d2b12358d1d)
(k 5 9 0x2de16b4ac9197527a02c49ead695a3ab79295242dab79310c08992ac4ea7a4a555))

set_option maxHeartbeats 8000000 in
private theorem closed2_177 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x83aa8b84120e5d00b0100000000000000000000000000) :=
(br 160
(k 0 0 0x0)
closed2_176)

set_option maxHeartbeats 8000000 in
private theorem closed2_178 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x838a8b84120e5d00b0100000000000000000000000000) :=
(br 169
(k 4 7 0x1492f469a7a2ea27a588914ac5c931)
closed2_177)

set_option maxHeartbeats 8000000 in
private theorem closed2_179 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x838a8b84120c5d00b0100000000000000000000000000) :=
(br 133
(k 4 9 0x4f4d732e54cb7abe2dcc3935)
closed2_178)

set_option maxHeartbeats 8000000 in
private theorem closed2_180 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x838a8b84100c5d00b0100000000000000000000000000) :=
(br 141
closed2_175
closed2_179)

set_option maxHeartbeats 8000000 in
private theorem closed2_181 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x838a8a84100c5d00b0100000000000000000000000000) :=
(br 156
closed2_170
closed2_180)

set_option maxHeartbeats 8000000 in
private theorem closed2_182 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x838a8a80100c5d00b0100000000000000000000000000) :=
(br 150
closed2_169
closed2_181)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x1002280c000000000000000000000000000, 0x100c5d00b0100000000000000000000000000) :=
(br 165
closed2_11
(br 171
(br 163
closed2_17
closed2_34)
(br 163
closed2_54
(br 167
(br 173
closed2_63
(br 157
(k 5 14 0x9493d1ae4dc364588c5246534bb89526e59c8e85b4ae9533653d226b790b)
(br 150
closed2_68
(br 156
closed2_72
closed2_97))))
(br 173
closed2_116
(br 155
closed2_131
(br 179
closed2_141
(br 157
closed2_144
(br 172
closed2_159
(br 159
closed2_166
closed2_182))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1.result
