import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H2`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2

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
private theorem closed0_0 : ClosedState 0 238 (0x1402000c010000024000000000000000000, 0x4000024d28b0484082200080080000000000000) :=
(br 189
(k 3 6 0x4748993327e484bb)
(k 5 11 0x9592125e4746696513a13a1d49091325e5d8a509931c13e24ca396306513a2640389f0929988b3055f))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x1402000c010000024000000000000000000, 0x4000024d28b0484082200080000000000000000) :=
(br 55
(k 0 0 0x0)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x1402000c010000024000000000000000000, 0x4000024d28b0484082200000000000000000000) :=
(br 67
(k 3 7 0x27e9792b23a46c908a7)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x1402000c010000024000000000000000000, 0x4000024d28b0484082000000000000000000000) :=
(br 81
(k 0 0 0x0)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x1402000c010000024000000000000000000, 0x4000024d28b0484080000000000000000000000) :=
(br 85
(k 5 9 0x6681a5311124e85053113e3386c84e8993352f23a0a707e1f53309f3644491d24447521)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x1002000c010002024040000000000000000, 0x4010064d28b0484080082100000000000000000) :=
(br 128
(k 5 12 0x25e4c49589995322a40c3493f0cd5eca898e07b334979152564ed371ae18e21d1d)
(k 5 11 0x2620d23392b0338534cc438aaa064ac3186b0e64e87d))

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x1002000c010002024040000000000000000, 0x4010064d28b0484080002100000000000000000) :=
(br 79
(k 0 0 0x0)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x1002000c010002024040000000000000000, 0x4010064d28b0484080002000000000000000000) :=
(br 68
(k 5 10 0x51454a88d907e14c399010d61011d68a8d90eb4cc9f)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x1002000c010002024040000000000000000, 0x4010064d28b0484080000000000000000000000) :=
(br 73
(k 4 6 0x2821a484899a3a0dc1a487)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x1002000c010002024040000000000000000, 0x4000064d28b0484080000000000000000000000) :=
(br 144
(k 4 8 0x57c979261b2438c71121124f85d)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x1002000c010002024100000000000000000, 0x4000064d28b0484080002040000000000000000) :=
(br 144
(k 4 8 0x998a72062891b1d6488d9)
(k 5 10 0x28835c514ac758078a70a297875a3607a29c078eb0a720699a3a4890113332a202a88531153ac9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x1002000c010002024100000000000000000, 0x4000064d28b0484080000040000000000000000) :=
(br 73
(k 0 0 0x0)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x20001002000c010002064000000000000000000, 0x4800064d28b0584080002140000000000000000) :=
(br 157
(k 4 8 0x22a1d4a693d2922c49f951)
(k 5 12 0x7504929c3788a9033ac0a9abe3d87527e638338de0e69b84ad5f29c2be63a7a2c531))

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x20001002000c010002064000000000000000000, 0x4800064d28b0484080002140000000000000000) :=
(br 104
(k 0 0 0x0)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x20001002000c010002024000000000000000000, 0x10004800064d28b0484090042140000000000000000) :=
(br 157
(k 4 7 0xb18ce1a24f4a791d57c3e901)
(k 5 9 0x9f83d8ce46ca398e0ce1eca386f0988ce3ac4f8338d66c922154122a382452b0d919a9f92157ca7))

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x20001002000c010002024000000000000000000, 0x4800064d28b0484090042140000000000000000) :=
(br 168
(k 3 5 0x338eb1014749d921)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x20001002000c010002024000000000000000000, 0x4800064d28b0484080042140000000000000000) :=
(br 88
(k 4 5 0x13f0aa46c5389093b2064fc7d)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x20001002000c010002024000000000000000000, 0x4800064d28b0484080002140000000000000000) :=
(br 78
closed0_13
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x20001002000c010002024000000000000000000, 0x4000064d28b0484080002140000000000000000) :=
(br 151
(k 3 5 0x13f23a4f44e8d1)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x1002000c010002064000000000000000000, 0xe800064d28b0484080002160000000000000000) :=
(br 152
(k 5 11 0xc70846886729e4fd032be0ce1bc3a8c61cc0f61ccb6a5631ca7)
(k 4 11 0x8193d12229c3187d0e6276808669b2958eb))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x1002000c010002064000000000000000000, 0x6800064d28b0484080002160000000000000000) :=
(br 155
(k 3 4 0x5386f1032128d931)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x1002000c010002064000000000000000000, 0x6000064d28b0484080002160000000000000000) :=
(br 151
(k 4 9 0x1a20e69e81d64c4d9202145032561f555)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x6000065d28b0484090042160000000000000000) :=
(br 58
(k 5 9 0x358e618c438a708d8ce14e18cd710e3d92f0cd1221ac978eb4f41b23983387317b4fc2892221c69)
(k 5 11 0x730338551ac3292226e0310c60843489226426e40cc725e244671cca706b21c18c7d))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x6000064d28b0484090042160000000000000000) :=
(br 128
(k 3 6 0xd929c3599a3ac73)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x6000064d28b0484080042160000000000000000) :=
(br 88
(k 4 6 0x26e4746b8622061030fc8eaa23e8eb)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x6000064d28b0484080002160000000000000000) :=
(br 78
closed0_21
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x6000064d28b0484080002140000000000000000) :=
(br 65
(k 5 7 0x750361443384ac9793a3655d07e05f0ce4e83f09d1cc43)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x4000064d28b0484080002140000000000000000) :=
(br 153
closed0_18
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x4000064d28b0484080000140000000000000000) :=
(br 73
(k 3 6 0x1a46885320e4e921)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x1002000c010002024000000000000000000, 0x4000064d28b0484080000040000000000000000) :=
(br 68
closed0_11
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x80001002000c0100000a4000000000000000000, 0x24802064d28b0484082042040000000000000000) :=
(br 76
(k 2 3 0x5b4af915)
(k 5 10 0x1763189f9512629981452b23ab19032262064cc89aea0a535c989135c444c40c5b55332e5448995f5d54d))

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x80001002000c0100000a4000000000000000000, 0x4802064d28b0484082042040000000000000000) :=
(br 157
(k 5 9 0x10f18e424a72a251c2425394d28e4c5030c118ea9913)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x80001002000c0100000a4000000000000000000, 0x4802064d28b0484082042000000000000000000) :=
(br 66
(k 3 4 0x15118ca3953)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x80001002000c010000024000000000000000000, 0x4802064d28b0484082042000000000000000000) :=
(br 79
closed0_32
(k 4 9 0xe65381048e86921e538a5224a78a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x80001002000c010000024000000000000000000, 0x4802064d28b0484082040000000000000000000) :=
(br 73
(k 5 14 0x31875132a993b12117c115484b28cd27a5348e93305a264c129c32947)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x80001002000c010000024000000000000000000, 0x4800064d28b0484082040000000000000000000) :=
(br 141
(k 0 0 0x0)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x1002000c018000024000000000000000000, 0xc802064d28b0484082242080000000000000000) :=
(br 79
(k 5 10 0x1ac33a664243991309da061cc40c39aa257ca70535030fe1cd512be608529d6206212474988d945499)
(k 5 10 0x224348211cc2e90309096357c1f94703f2061cd3319c4ccaf8a235ca7))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x1002000c018000024000000000000000000, 0xc802064d28b0484082242000000000000000000) :=
(br 67
(k 1 1 0x113)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x1002000c018000024000000000000000000, 0xc802064d28b0484082042000000000000000000) :=
(br 81
(k 4 7 0x1e46685d11512b2924cc908cd54451)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0xc802064d28b0484082042000000000000000000) :=
(br 99
closed0_38
(k 5 12 0x7d0624048198203e94e1822ec539314cc4cc8993b21e2146c92b404631321fc9f))

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0xc800064d28b0484082042000000000000000000) :=
(br 141
(k 2 2 0x958c7)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0xc800064d28b0484082040000000000000000000) :=
(br 73
(k 5 16 0x1f42ba33479041154a70be2761a87b10a608909762643a8d154c73)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0x4800064d28b0484082040000000000000000000) :=
(br 155
closed0_35
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0x4000064d28b0484082040000000000000000000) :=
(br 151
(k 5 14 0x6082d0ea538d70de2945d8538a51768d89d87f1222945d91b1a244c818a307314640ca74dc4c887)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x1002000c010000024000000000000000000, 0x4000064d28b0484082000000000000000000000) :=
(br 78
(k 5 12 0x9992b1390e6224c10ea4bd3b29c20c898c714e4383e8790ee2c4931312565186f)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x8003002000c010000020000000000000000000, 0x4002024d28b0484080004080000000000000000) :=
(br 79
(k 4 7 0x139434a99031a242442537)
(k 5 11 0x10118213a4044e49f97640c668a7939206264518f624a4fc9314a868b10868a54e4d1))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x8003002000c010000020000000000000000000, 0x4002024d28b0484080004000000000000000000) :=
(br 67
(k 0 0 0x0)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x28001002000c0100000a0000000000000000000, 0x4002224d28b0484080004000000000000000000) :=
(br 85
(k 4 8 0x8e922928d1252214808d9)
(k 5 10 0xaf434339470d921a49460a522525c85ca3a2522e53b0b11722ec488528e653899))

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x6002264d28b0484082004020000020000000000) :=
(br 148
(k 4 12 0x64caf0ae93b2ce2149b9712aa524908a554c73)
(k 5 9 0x5c82bc508e62e41cc329255c4511670a890121e39a6e2e53b0731724c887))

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x6002224d28b0484082004020000020000000000) :=
(br 134
(k 4 9 0x15e39aa652cb990323a2e4294808652ea5956d)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x6002224d28b0484082004020000000000000000) :=
(br 41
(k 3 5 0x5d8b120215e94893)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x6002224d28b0484080004020000000000000000) :=
(br 85
(k 4 8 0x555512722522c4c110a404848d9)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x6002224d28b0484080004000000000000000000) :=
(br 65
(k 3 6 0x539012063ac57893)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x8001002000c0100000a0000000000000000000, 0x4002224d28b0484080004000000000000000000) :=
(br 153
closed0_47
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x8001002000c110000020000000000000000000, 0x4002224d28b0484080084040000000000000000) :=
(br 170
(k 4 7 0x4a5391d640c9d2422ba4856d)
(k 5 10 0x13b4cc3f90f1d64e90917201893a1e55d21a2e56505893a19c8489310e1dca5))

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x8001002000c110000020000000000000000000, 0x4002224d28b0484080084000000000000000000) :=
(br 66
(k 3 5 0x2748095e2ec57493)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x8001002000c010000020000000000000000000, 0x4002224d28b0484080084000000000000000000) :=
(br 104
closed0_55
(k 5 13 0x3d95e3049d1261cc4381b23a95e2ec4e8206af9551ae264af2d62947b0d724c4c452a5221d0d))

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x8001002000c010000020000000000000000000, 0x4002224d28b0484080004000000000000000000) :=
(br 79
closed0_53
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x8001002000c010000020000000000000000000, 0x4002024d28b0484080004000000000000000000) :=
(br 137
closed0_46
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x8001002000c010000020000000000000000000, 0x4000024d28b0484080004000000000000000000) :=
(br 141
(k 3 4 0xaa93710909e558bb)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x101002000c0100020a0000000000000000000, 0x4800064d28b0484080004000000000000000000) :=
(br 155
(k 4 7 0x10327654d152aa276928d9)
(k 5 12 0x29c5882ce54d6f0a241c758d7244652aa2660fe0fe758674544ccd910e4289d90326659c838eb08f45525))

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x101002000c018002020000000000000000000, 0x4900064d2ab0584080084080000000000000000) :=
(br 168
(k 3 4 0x109115474a78a1)
(k 5 9 0xd91220732068a9330a54f53b052a664f4a091b53c2aa8a91b4742761b24548e8c157c672122856d))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x101002000c018002020000000000000000000, 0x4900064d2ab0584080084000000000000000000) :=
(br 67
(k 2 2 0x6c889)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x101002000c018002020000000000000000000, 0x4900064d28b0584080084000000000000000000) :=
(br 117
(k 0 0 0x0)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x101002000c018002020000000000000000000, 0x4800064d28b0584080084000000000000000000) :=
(br 148
(k 3 4 0x13315154c848a1)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x101002000c010002020000000000000000000, 0x4800064d28b0584080084000000000000000000) :=
(br 99
closed0_64
(k 3 5 0x8d9071371bcc78a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x101002000c010002020000000000000000000, 0x4800064d28b0484080084000000000000000000) :=
(br 104
(k 4 9 0xaf0ce2e458815e2e9121d45887d14230909)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x101002000c010002020000000000000000000, 0x4800064d28b0484080004000000000000000000) :=
(br 79
closed0_60
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x400001002000c0100020a0000000000000000000, 0x4810064d28b0584080004080000000000000000) :=
(br 146
(k 3 4 0x27e3ac9995d)
(k 5 16 0x5ed2b4549c9122c4538af0ce20c3f8d92123ac0671d61c465454428e615f2a6364aea2a21533))

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x1002000c0100020a0000000000000000000, 0x4810064d28b0584080004080000000000000000) :=
(br 158
closed0_68
(k 5 10 0x8087d1152aa494509010fa1cd491b224a0af0ce32885454e9))

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x1002000c0100020a0000000000000000000, 0x4810064d28b0584080004000000000000000000) :=
(br 67
(k 2 2 0x3f885)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x10000001002000c018002020000000000000000000, 0x100000010044814064d28b0584080084080000000000000000) :=
(br 116
(k 4 6 0x4a4928959332da668488a72da9882747b0e65053b)
(k 5 7 0x13a2644884e9011424185750121419c808e60f613c7f))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x10000001002000c018002020000000000000000000, 0x100000010004814064d28b0584080084080000000000000000) :=
(br 158
(k 4 7 0x137252494b692b26626654d3b)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x10000001002000c018002020000000000000000000, 0x10004814064d28b0584080084080000000000000000) :=
(br 196
(k 5 10 0x611224e87f03d87f454808a114a214cd08daa69e8c1)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x10000001002000c018002020000000000000000000, 0x4814064d28b0584080084080000000000000000) :=
(br 168
(k 4 9 0x9e8d7276125256a393d09e862b593b2aa4a47b)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x4000000001002000c018002020000000000000000000, 0x1004814064d28b05840800840a0000000000000000) :=
(br 158
(k 3 4 0x54c8d87489fabe4ed33)
(k 5 11 0x14e4049d2da144488f636416527450892245410e20808911124ec852063d8a114d1a40aa1949d504e9))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x4000000001002000c018002020000000000000000000, 0x1004814064d28b0584080084080000000000000000) :=
(br 65
(k 3 6 0x1442745385518c388a1)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x1002000c018002020000000000000000000, 0x1004814064d28b0584080084080000000000000000) :=
(br 174
closed0_76
(k 5 11 0x4ac9889113107e51cb28711ae265151ec2763ac9994d2622647b0d2748608aa9070d24ecb7aa65453d))

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x1002000c018002020000000000000000000, 0x4814064d28b0584080084080000000000000000) :=
(br 164
closed0_74
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x1002000c018002020000000000000000000, 0x4814064d28b0584080084000000000000000000) :=
(br 67
(k 4 6 0x95867276278b39515241d)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x1002000c018002020000000000000000000, 0x4810064d28b0584080084000000000000000000) :=
(br 142
(k 4 7 0xa9a2a29d1b2da3044f551)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x1002000c010002020000000000000000000, 0xc810064d28b058c080084000000000000000000) :=
(br 164
(k 5 12 0x70d470de4749f95f454aa885244808304b3a8e28ea894f34e5ed33)
(k 5 12 0x2621a405f274608f62c4378710ea0f64188505445ca8e57d2b2365549c9310c55d))

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x1002000c010002020000000000000000000, 0x4810064d28b058c080084000000000000000000) :=
(br 155
(k 2 2 0x29d15)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x1002000c010002020000000000000000000, 0x4810064d28b0584080084000000000000000000) :=
(br 99
closed0_80
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x1002000c010002020000000000000000000, 0x4810064d28b0584080004000000000000000000) :=
(br 79
closed0_70
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x1002000c010002020000000000000000000, 0x4810064d28b0484080004000000000000000000) :=
(br 104
(k 5 12 0x1420871fc578aa2e44c851c3f86b0ce31c438ea2243e93a29417509)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200001002000c110000020000000000000000000, 0x4800024d28b0484082004000000000000000000) :=
(br 182
(k 4 11 0x2025187509d1392021bcab9372423b8472bc5c8c7)
(k 5 9 0x2bcab8a309f4dd6f1260732bc518934cc08728cb951c22a21ca58a2484c7))

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200101002000c0100000a0000000000000000000, 0x4840024d28b0584082004000020000000000000) :=
(br 155
(k 4 6 0x3988524c898a50ecabe54503)
(k 5 12 0x27a9985101ecc718c398b9206538b108f24c6c8850998b929c5896d10a24ca5))

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200101002000c0100000a0000000000000000000, 0x4840024d28b0584082004000000000000000000) :=
(br 53
(k 4 7 0x23a5743c88926614e2bc588ba18224c8d)
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200101002000c0100000a0000000000000000000, 0x4800024d28b0584082004000000000000000000) :=
(br 146
(k 5 12 0x8493f14a3648a86731ca70c12c4578ba9694dc29c31c53a66424b9)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200001002000c0100000a0000000000000000000, 0x4a50024d28b0584082004000000000000000000) :=
(br 148
(k 4 7 0x59ca59511d210a4547486b26644cc7)
(k 5 9 0x10329cc70b118e44c31d6d4c41b26389fa2a214a8a662661dcaf084951266538539625c88a8b11b254537))

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200001002000c0100000a0000000000000000000, 0x4a10024d28b0584082004000000000000000000) :=
(br 146
(k 5 10 0x13f0fa5894b22624c9e8b1a8e1691b231c74a7e5383048aa7e52c898c72e24f533)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200001002000c0100000a0000000000000000000, 0x4810024d28b0584082004000000000000000000) :=
(br 149
(k 5 10 0x4dcb38e95bc638454b129c6c90109b90f5bc26e22c6ca2a424a718e9e947)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200001002000c0100000a0000000000000000000, 0x4800024d28b0584082004000000000000000000) :=
(br 144
closed0_89
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200001002000c018000820000000000000000000, 0x4840024d28b0585082484280000000000000000) :=
(br 107
(k 3 5 0xa4aea5449c921)
(k 5 9 0x19cb19472661555d46caa25b4138aa91d2421556443c8750e64e56d40c4842743990945469))

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200001002000c018000820000000000000000000, 0x4800024d28b0585082484280000000000000000) :=
(br 146
(k 1 1 0xd7)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200001002000c018000020000000000000000000, 0x4800024d28b0585082484280000000000000000) :=
(br 83
closed0_95
(k 4 7 0x4489d29251c5d46945449529))

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200001002000c018000020000000000000000000, 0x4800024d28b0584082484280000000000000000) :=
(br 96
(k 2 3 0x27439899)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200001002000c018000020000000000000000000, 0x4800024d28b0584082084280000000000000000) :=
(br 82
(k 4 6 0x2421a4668d71291b248439ada26651cb9)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200001002000c018000020000000000000000000, 0x4800024d28b0584082084200000000000000000) :=
(br 67
(k 2 2 0x90929)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200001002000c010000020000000000000000000, 0x4800024d28b0584082084200000000000000000) :=
(br 99
closed0_99
(k 5 13 0x2e43990f26e24cd388711d242a88b68b12025195f0de35c1492bc5393a0588e65392621c77))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200001002000c010000020000000000000000000, 0x4800024d28b0584082084000000000000000000) :=
(br 69
(k 3 6 0x2e40ce5c8b14e42e94f)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200001002000c010000020000000000000000000, 0x4800024d28b0584082004000000000000000000) :=
(br 79
closed0_93
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200001002000c010000020000000000000000000, 0x4800024d28b0484082004000000000000000000) :=
(br 104
closed0_86
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x1002000c0100000a2000000000000000000, 0x24800064d28b0484082804800000000000000000) :=
(br 50
(k 5 9 0x14a948fe09fa669b96b29644c75835c90a5244c8187354caf)
(k 5 9 0x115484475251422422845292521e41d291a20c11dc838d70c11443d8af0af22635c9f8d14a553))

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x1002000c0100000a2000000000000000000, 0x24800064d28b0484082804000000000000000000) :=
(br 71
(k 4 9 0x7728e41c588651a2284318a5)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x1002000c0100000a2000000000000000000, 0x24800024d28b0484082804000000000000000000) :=
(br 134
(k 3 4 0x15f2bc5d8a5)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x1002000c010000022000000000000000000, 0x24800024d28b0484082804000000000000000000) :=
(br 79
closed0_106
(k 5 10 0x732c42425b51326623a3c81dc7510a21cd12a25d8af0439a230547))

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x1002000c010000022000000000000000000, 0x24800024d28b0484082004000000000000000000) :=
(br 83
(k 3 5 0x1cc40c1ec73236588af)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x20101002000c0100000a0000000000000000000, 0x24800224d28b0484082006000000000000000000) :=
(br 169
(k 5 9 0x4955f0d9182b893f0855442945113f4a42e257ceb2f68a91d)
(k 5 12 0x328c70758bb1723c8644c127e14475a2a2145789217615e8a8b9162294a12a20a518d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x20001002000c0100000a0000000000000000000, 0x24810224d28b0484082006000000000000000000) :=
(br 158
(k 5 10 0x295710bea7e989512ba0c711e5d8b10ca2945786b89898e474a716f20253c8e8d14dd5f)
(k 5 9 0xaeabe3444789115f0fc1fc688c14a457c3e94d17247525047479294928759222142945d8b153d4b))

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x20001002000c0100000a0000000000000000000, 0x24800224d28b0484082006000000000000000000) :=
(br 144
closed0_109
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x20001002000c0100000a0000000000000000000, 0x24800024d28b0484082006000000000000000000) :=
(br 137
(k 3 4 0x16243494901)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x1002000c0100000a0000000020000000000, 0x26800224d28b0484082006020000000000000000) :=
(br 57
(k 4 10 0x5d1fc8390f1ec1372ec9e8a235c838d909e2c553)
(k 5 9 0x868c7172af8588910fa2e42ec6718c4f4818d90d948423c5c9d228858845521162405531d294887))

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x80001002000c0100000a0000000000000000000, 0x26810224d28b0484082006020000020000000000) :=
(br 158
(k 5 10 0x33ec29491672eea38d116223a1443b8bb54c22a424d91624fca48d107e1ac73)
(k 4 6 0x1532be2a6b389896323a14e54481aa64954b))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x80001002000c0100000a0000000000000000000, 0x26800224d28b0484082006020000020000000000) :=
(br 144
(k 4 6 0x5443f9ae4240aa9493d22aa991d)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x100000001002000c0100000a0000000000000000000, 0x2e900224d28b0484082006020000020000000000) :=
(br 144
(k 4 7 0x2e5030fa4252b27e08790729a39a564fd53)
(k 5 9 0x1091760e6214c70b110e4245d97114e5c8478b929613f27aae94913f27ab8aa651d25081abe51d1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x100000001002000c0100000a0000000000000000000, 0x2e800224d28b0484082006020000020000000000) :=
(br 148
(k 3 7 0x54ca58733263a49f921)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x1002000c0100000a0000200000000000000, 0x1002e800224d28b0484082006020000020000000000) :=
(br 169
(k 5 14 0x27217629c35c6384f17669c879670eeafa5640c9f83ea0e10a0c14ac512f62647f)
(k 5 12 0x1ad635ac3190305e1ed2b05ca1ea78304589292124f52b1fc2e622d2b29c4ad67))

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x1002e800226d28b0484082006020200020000000000) :=
(br 169
(k 5 11 0xa236480907147099124428654a44e50d16223c1d6959720a71122c5252429f82f)
(k 5 9 0x10d0c72ee94a9627e10f57442a5223d3d1d253c1ae584869394fc29d0f26234547))

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x1002e800224d28b0484082006020200020000000000) :=
(br 129
(k 4 6 0xa39728a8d90318871d2a394e16f454b1)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x1002e800224d28b0484082006020000020000000000) :=
(br 57
closed0_118
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x2e800224d28b0484082006020000020000000000) :=
(br 168
closed0_117
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x26800224d28b0484082006020000020000000000) :=
(br 155
closed0_115
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x26800224d28b0484082006020000000000000000) :=
(br 41
closed0_113
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x26800224d28b0484082006000000000000000000) :=
(br 65
(k 5 12 0x1690fe4c88d0fa538a110a12522a304328f2214891b2252528af)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x1002000c0100000a0000000000000000000, 0x26800024d28b0484082006000000000000000000) :=
(br 137
(k 5 9 0x10129e0b11761ad212069b96721208514a4a4928872ed53)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x1002000c010000020000000000000000000, 0x4000024d28b0484080000000000000000000000) :=
(br 74
(br 134
closed0_4
(br 85
(br 66
closed0_9
closed0_29)
closed0_44))
(br 151
closed0_59
(br 85
(br 134
(k 5 14 0x23a1b24e49897b2825b4c73344f86ca4219a498d10af1724c5290504a491d27e6394a28501)
(br 144
closed0_67
closed0_85))
(br 157
closed0_103
(br 73
closed0_108
(br 79
(br 153
closed0_112
closed0_126)
(k 5 11 0x335156140d228cd11161fcbb09590328cb10631f4808d70b90a50fa2c45190122ca7)))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x100001001002000c010000000008000000000000000, 0x4000024d28b048c080020600000000000000000) :=
(br 144
(k 4 9 0x2e8f23048a95326628484885)
(k 5 15 0x1d651c978296848c11b29296d29a2c48aaa63264bd550b291554ca49393262748710a0fa6b923))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x100001001002000c010000000008000000000000000, 0x4000024d28b048c080020400000000000000000) :=
(br 69
(k 5 12 0x44972518bb2963a4b38770a113a2ec8708714648ca71ae1723ac3ad151ae54d21)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x100001001002000c010000000008000000000000000, 0x4000024d28b0484080020400000000000000000) :=
(br 99
(k 5 12 0x5505c8f627c4552118254ca59d64241cc4485321c6b885)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x110000001002000c018000000008000000000000000, 0x20040004100024d28b0484280020c00000000000000000) :=
(br 163
(k 4 11 0x4dc3a44f8872ce4dc4d0f249424a558d74cc4a8c1)
(k 5 9 0x2a97323a46c438b90f21ae27c8e93d1d62e454cb8a3e21d23))

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x110000001002000c018000000008000000000000000, 0x40004100024d28b0484280020c00000000000000000) :=
(br 181
(k 5 8 0xaf94f4559b23e11b4544f92312a9e85c9652ea9c84ac4395627d47)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x110000001002000c018000000008000000000000000, 0x40004100024d28b0484080020c00000000000000000) :=
(br 93
(k 3 6 0x8a8850f22844a887)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x110000001002000c018000000008000000000000000, 0x40004100024d28b0484080020400000000000000000) :=
(br 71
(k 4 10 0x13a8a8651322542d8c11ec508bb)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200110000001002000c010000000008000000000000000, 0x40004100024d28b048c280020c00000000000000000) :=
(br 178
(k 4 9 0xa78d73061dc4a91d21e5752b)
(k 5 11 0xb6a2a16f2a6316254cd2362da5d46696f2e5150b1574214a991b35d2b04ad15474ba8d719a9e92f))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x20040004104024d28b048c280020c00000000000000000) :=
(br 92
(k 5 8 0x2c631a5615318c2d0993062ac42aca0b28ca2152b5749292f)
(k 5 11 0x1832c422aa38871165596704ccab18224c9c8a318c3b8953344dcd7))

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x20040004100024d28b048c280020c00000000000000000) :=
(br 142
(k 4 8 0x2e48d814e41c63454ab4ac9c92f)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x40004100024d28b048c280020c00000000000000000) :=
(br 181
closed1_7
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x40004100024d28b048c080020c00000000000000000) :=
(br 93
(k 4 6 0x8512a4dc8d85c91624a4dd21)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x40004100024d28b048c080020400000000000000000) :=
(br 71
(k 4 8 0x2445c8eb1ae0918c69e92a21492933)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x40004100024d28b0484080020400000000000000000) :=
(br 99
closed1_6
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x110000001002000c010000000008000000000000000, 0x4100024d28b0484080020400000000000000000) :=
(br 170
(k 5 9 0xab9725bcbe91b17d24630e31c8388760cab1212065b440c9f0ee978918ab23e4bd391472c657d37)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x100000001002000c010000080208000000000000000, 0x1004100024d28b0484080022400000000000000000) :=
(br 144
(k 4 6 0x2464dc439090fa0c649465)
(k 5 10 0x9e9032e60b129681a8e1d6a98bb1370651d2958a718e4f5230a593d14227491a1292828d2b0fa6b91d))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x100000001002000c010000000208000000000000000, 0x1004100024d28b04842800a2480000000000000000) :=
(br 85
(k 5 13 0xc73ac8e8b919a26e90a2a1f43649090349418e40d150fac08750b9162172b294123aaa85c8a11b23ac8f)
(k 5 12 0x5189d4543289923e5c8c114232c5882e4198750965389914632c4ac909372c463))

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x100000001002000c010000000208000000000000000, 0x1004100024d28b04842800a2400000000000000000) :=
(br 67
(k 4 10 0x162958cb18e053a8e4e49097232c8d8c748c4f4ab)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x100000001002000c010000000208000000000000000, 0x1004100024d28b04840800a2400000000000000000) :=
(br 93
(k 3 6 0xfa31c8e9561bc48c87)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x100000001002000c010000000208000000000000000, 0x1004100024d28b0484080022400000000000000000) :=
(br 79
closed1_15
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x100000001002000c010000000208000000000000000, 0x1004100024d28b0484080020400000000000000000) :=
(br 73
(k 4 7 0xb12369b8ab14219455503)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x21006100024d28b0484280120e80a00000000000000) :=
(br 79
(k 5 9 0x838538ab0a622a418eb4ac9c814e48a469e86b94f1222ad37)
(k 5 9 0x12a669211d24f44482c92127a8e8f6099334244908332c64194f1410aa44822521474ab))

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x21004100024d28b0484280120e80a00000000000000) :=
(br 153
(k 4 6 0x11d20629e5948e9212ac4746b9232422549f)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484280120e80a00000000000000) :=
(br 169
(k 5 10 0x558a389d164808eb08a16329c3888923a3ad3d29613e35c928eb48417c95)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484280020e80a00000000000000) :=
(br 80
(k 2 2 0x1ac27c4d)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484280020e80800000000000000) :=
(br 57
(k 5 12 0x5520c959091b2334809370ab0f62244a94e13e254a109f2e429d33)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484080020e80800000000000000) :=
(br 93
(k 4 6 0x2445c8244ab1d44291d0758a254c95)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484080020680800000000000000) :=
(br 71
(k 4 8 0x4c82428483989a16c7b29c508bb)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x100000001002000c018000000008000000000000000, 0x1004100024d28b0484080020600800000000000000) :=
(br 67
(k 4 8 0x748cd2964e4908448730d64248e9562ec1cc95)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x100002001002000c010000080008000000000000000, 0x100c110024d28b0c8c080820600800000000000000) :=
(br 169
(k 4 8 0x559332c615611c299bf1764384e8ab51c51c83)
(k 5 13 0x4891511524a2ed072fa2ba554bea9e5c85ad072ce4bca39234241322ad232e6b785cac21148e895))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x100002001002000c010000080008000000000000000, 0x100c110024d28b0c8c080020600800000000000000) :=
(br 83
(k 4 7 0x2e45d89ea2a20c918950c12122e51d)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x100002001002000c010000080008000000000000000, 0x100c110024d28b048c080020600800000000000000) :=
(br 107
(k 4 8 0x2c458c51ca30e64cd671221f4b9)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x100000001002000c010000080008000000000000000, 0x100c110024d28b048c080020600800000000000000) :=
(br 149
closed1_31
(k 5 9 0x9997f2d63a417297907048a9e99953272a3897961266224a704e4b92c4d7))

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x100000001002000c010000080008000000000000000, 0x100c100024d28b048c080020600800000000000000) :=
(br 144
(k 5 9 0x5c84286522a2554121e23a284b690f21221255a7a2aaa585596729e2e533)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x100000001002000c010000080008000000000000000, 0x1004100024d28b048c080020600800000000000000) :=
(br 155
(k 5 11 0x9089d2e25944844284852b08a40d2522a25454c90a7a535091032423048489087d2e4d7)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c0900a6600800000400000000) :=
(br 85
(k 5 10 0x20e3a4669212cea084e8a74cc9c9370e919a4048d93323a4854f)
(k 4 11 0xa3051c592424dc28a2a41c188a394e91891))

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c0800a6600800000400000000) :=
(br 88
(k 5 8 0x62c658a723a28c574909371ae9185390e0a72ca1748ea2a49489)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c0800a4600800000400000000) :=
(br 73
(k 3 5 0x7d19a59c9b8b1)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c0800a4600800000000000000) :=
(br 34
(k 1 1 0xa7)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c0800a0600800000000000000) :=
(br 74
(k 5 11 0x12f10e42421c9b97620c7589d1460a748c2ec23c8d8a12c4931534dc668978a14243aca348429d03)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x100000001002000c010000000008000000000000000, 0x1004100024d28b048c080020600800000000000000) :=
(br 79
closed1_34
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x8001002000c010000000008000000000000000, 0x90004000024d28b0484180820400000000000000000) :=
(br 67
(k 5 9 0x4249e8d112646c80887921236588bb0cd23a2064746696242567)
(k 5 10 0x9091d27a8488e92213e46c5594a40c6688493110953c8e94615620230490a3a1060ec4f9d642567))

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x8001002000c010000000008000000000000000, 0x90004000024d28b0484080820400000000000000000) :=
(br 92
(k 3 7 0x137212518834a499903)
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x8001002000c010000000008000000000000000, 0x90004000024d28b0484080020400000000000000000) :=
(br 83
(k 5 10 0x2aa0e620c4256f32652c8793327c23a3989d21a4cc668a32541cc4e90d26632c77)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x8001002000c010000000008000000000000000, 0x10004000024d28b0484080020400000000000000000) :=
(br 171
(k 4 8 0x11d1724c48486092a1dc5d8d1)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x1002000c010000002008000000000000000, 0x10004800064d28b0485080020600800000000000000) :=
(br 79
(k 4 8 0xfc948a10508d10f29b8eb28e5d867)
(k 5 12 0xa7a6641c832365588385da1226e98859d1514a8e9a2123484a386895728e19c7588720e2c48d97640c95))

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x1002000c010000002008000000000000000, 0x10004800064d28b0485080020600000000000000000) :=
(br 59
(k 4 8 0x13725223c6893113a33410742433a42244bb)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x1002000c010000002008000000000000000, 0x10004800064d28b0485080020400000000000000000) :=
(br 69
(k 4 5 0x14627c15cbb0a30e2558d7)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x1002000c010000002008000000000000000, 0x10004800064d28b0484080020400000000000000000) :=
(br 96
(k 4 7 0xd7116948658e623c8d8ab)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x1002000c010000002008000000000000000, 0x10004800024d28b0484080020400000000000000000) :=
(br 134
(k 4 7 0xcd133474459072ac4f8d7)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x1002000c010200000088000000000000000, 0x10004800024d28b0484080022400000000000000000) :=
(br 81
(k 3 5 0x658448b910a688a7)
(k 5 10 0x2e49886721246c4a8c708514a2464ac8b2fa22a48463a4a3190f04f44924649487a1246c73))

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x120048020a4d28b0484280a22400200000000000000) :=
(br 88
(k 5 9 0x5c9312723ac9f1562062185c9ae0948ab61cab8d748d21)
(k 5 9 0x9d14a4252b08923a91830a9598e64cb18ab0d88d10c69591624654c989474a4b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x100048020a4d28b0484280a22400200000000000000) :=
(br 165
(k 3 4 0xb92c4658c7)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x100048000a4d28b0484280a22400200000000000000) :=
(br 141
(k 4 10 0xe92ac918950574a46c9011d632c22cb1)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x100048000a4d28b0484280a22400000000000000000) :=
(br 57
(k 5 10 0x2c64244e84a45889d2064046b2ac156508b930a13ead89548c6591b)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x10004800024d28b0484280a22400000000000000000) :=
(br 135
(k 4 6 0x1070e6758a523a20651cb9)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x10004800024d28b0484280822400000000000000000) :=
(br 81
(k 5 14 0x9d07e0b68f22644284345445529282425851423641d6958909154a4929231152728e9121564ac71)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x10004800024d28b0484280022400000000000000000) :=
(br 83
(k 5 11 0x4548788aa36425850fa08b4acb1121052916219562461545286d13a4347307321a8084f8a526222c95)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x1002000c010000000088000000000000000, 0x10004800024d28b0484080022400000000000000000) :=
(br 93
closed1_50
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x1802000c010000000008000000000000000, 0x10004800024d28b0484080022480000000000000000) :=
(br 57
(k 4 7 0x424b90ee4cc9891d1091761aceb)
(k 5 12 0x129172424608bb24a47427a41c8e94640d4712959c53d3316754c484a7))

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200020001002000c010000000008000000000000000, 0x120048020a4d28b0484280022480000000000000000) :=
(br 83
(k 5 9 0x14a2844489d17235c27d9f12325635c90aba27a35c658951621ed31)
(k 5 9 0xba8c108e8f6cf84e98f2ae58c759562464353104714a2e44a4d711e55c3baba1031a25890113a1dccb))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200002001002000c010000800008000000000000000, 0x120068120e4d28b0484280022480000000000000000) :=
(br 74
(k 3 5 0xb38c648cab88b)
(k 5 10 0x18e18c6b87708493e48c6381cc4193e48c45ade4053d11d1165cc3b8d72c40a5334458b12ad57))

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000001002000c010000800008000000000000000, 0x120068120e4d28b0484280022480000000000000000) :=
(br 149
closed1_61
(k 3 5 0x3184a93d2de91901))

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000001002000c010000800008000000000000000, 0x120068120a4d28b0484280022480000000000000000) :=
(br 134
(k 0 0 0x0)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000001002000c010000800008000000000000000, 0x120068020a4d28b0484280022480000000000000000) :=
(br 144
(k 4 7 0x6c4c396f10648c4dc668b7a1261c27c2aa3a39993)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x120068020a4d28b04a4280822480000000000000000) :=
(br 88
(k 5 10 0x1034dd4f2c61cc668eb07320605c8f66b93718c35c758d91429486b84720e298819161dc9f)
(k 5 12 0x18e41c4795635c0765bc75956284ae9410449566c88a8d92ba425294844a82246c9010c7334908eb2ad3d))

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x120068020a4d28b0484280822480000000000000000) :=
(br 101
(k 3 4 0x13d0b12524f523)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x120068020a4d28b0484280022480000000000000000) :=
(br 83
closed1_64
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x120048020a4d28b0484280022480000000000000000) :=
(br 153
closed1_60
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x100048020a4d28b0484280022480000000000000000) :=
(br 165
(k 3 5 0xb923a4c475933)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x100048000a4d28b0484280022480000000000000000) :=
(br 141
(k 3 5 0xd912a29c3794b)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000001002000c010000000008000000000000000, 0x100048000a4d28b0484080022480000000000000000) :=
(br 93
(k 5 15 0x23a0cb4dc8e9331a231c4256f2ae909832620794241cd6f2029e81216a445a46318c72547594b)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x20001002000c011000000008000000000000000, 0x320048020a4d28b0484080022480000000000000000) :=
(br 163
(k 3 5 0x19a3ac5d92a0f62acb1)
(k 5 10 0x29c5593d2822c44784f976162948474ba93115d53ca692527c66ad20a694f1d63193e33479))

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x20001002000c011000000008000000000000000, 0x300048020a4d28b0484080022480000000000000000) :=
(br 165
(k 3 4 0x1d62ec29883)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x20001002000c010000040008000000000000000, 0x300048020a4d28b0485080022480000000000000000) :=
(br 145
(k 4 10 0x19a3a44a89f14e5849e9575943acb1)
(k 5 10 0x3345298e1b4688508d1206758589670b91562444289514e272528924949f))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x4000000020001002000c010000000008000000000000000, 0x20300048020a4d28b0485080062480000000000000000) :=
(br 57
(k 4 5 0x474b10bb13ea69570128eb2ad41)
(k 5 9 0x5884f4a712528c6593e10c338284c720627c9585882a956b39d622a1e49c8cd23a11d2acb090d59d4f))

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x20001002000c010000000008000000000000000, 0x20300048020a4d28b0485080062480000000000000000) :=
(br 186
closed1_75
(k 5 9 0x1151624741ae31c53a425745c8910519623ac638a759c9f))

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x20001002000c010000000008000000000000000, 0x300048020a4d28b0485080062480000000000000000) :=
(br 177
(k 4 8 0x1548a8310ce214435230758d724a8a93e21a33491)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x20001002000c010000000008000000000000000, 0x300048020a4d28b0485080022480000000000000000) :=
(br 78
closed1_74
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x20001002000c010000000008000000000000000, 0x300048020a4d28b0484080022480000000000000000) :=
(br 96
closed1_73
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x80000001002000c010100000008000000000000000, 0x2320068020a4d28b0484080022480000000000000000) :=
(br 148
(k 4 7 0x2424f9151b10f242565090a6e48ca38a12c460d39)
(k 5 10 0x4e50317631c4dc958831312ba4f923137206aa85d9472e64c4aea922ba26ea495559424240d3750515))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x80000001002000c010100000008000000000000000, 0x320068020a4d28b0484080022480000000000000000) :=
(br 173
(k 3 4 0x123454b290d)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x80000001002000c010002000008000000000000000, 0x320068020a4d28b0484390022480000000000000000) :=
(br 158
(k 3 6 0x3ad212c634480939)
(k 5 10 0x59c868e920650418e669312ce21248d470cd60d2b0cd31250539103246908292489091161c4478d14551d))

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x80000001002000c010000000008000000000000000, 0x320068020a4d28b0484390022480000000000000000) :=
(br 85
closed1_82
(k 2 3 0x2024a49f))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x80000001002000c010000000008000000000000000, 0x320068020a4d28b0484380022480000000000000000) :=
(br 88
(k 5 8 0x4dc8391d0d11d65582aa8aa56918304cd8d90fa9b9610d74a521)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x80000001002000c010000000008000000000000000, 0x320068020a4d28b0484180022480000000000000000) :=
(br 93
(k 5 9 0x2ba4dc9089892152451ca09310ee58c9ba5629226e90a3a20e4f48e851b065cd39)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x80000001002000c010000000008000000000000000, 0x320068020a4d28b0484080022480000000000000000) :=
(br 92
closed1_81
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x101002000c010000000008000000000000000, 0x23a0069020a4d28b0484280022480000000000000000) :=
(br 88
(k 4 6 0x3ac4e45593d26e4f8a496f1d60e635c75a7a36523)
(k 5 11 0x364848448e63acab027cab5cc4e435c3c88b4f4848d948c3643ca6e28ca70c3aaa2564dc8b2ba504b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x101002000c010000000008000000000000000, 0x23a0069020a4d28b0484080022480000000000000000) :=
(br 93
(k 4 9 0x47a4613d48cc995726e28c8a8e627a4dc4b)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x101002000c010000000008000000000000000, 0x3a0069020a4d28b0484080022480000000000000000) :=
(br 173
(k 3 5 0xfa4f845523334848eb)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x101002000c010000000008000000000000000, 0x3a0068020a4d28b0484080022480000000000000000) :=
(br 148
(k 3 4 0x212919830918c135cb1)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x800000001002000c010000000008000000000000000, 0x3a0068120a5d28b0484080022480000000000000000) :=
(br 85
(k 5 11 0x65144518b113728231c748d113924a574aa8e9292288639095bd15058d2b1cc4588320e9e947)
(k 3 5 0xc2a2a2c4a396f))

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x800000001002000c010000000008000000000000000, 0x3a0068120a4d28b0484080022480000000000000000) :=
(br 128
(k 0 0 0x0)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x100001002000c010000000008000000000000000, 0xfa0468120a4d28b0484080022480000000000000000) :=
(br 102
(k 3 6 0x4ac524aea4656ca390d)
(k 5 8 0x40d232565048e967095b363ac9889b92347459c919ae5184a5071ae474ae895a621ae5f4b3931524b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x100001002000c010000000008000000000000000, 0xfa0068120a4d28b0484080022480000000000000000) :=
(br 158
(k 5 7 0x20e26e48d492ce5cc2c43356529216275a5626e3acd1)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x100001002000c010000000008000000000000000, 0xba0068120a4d28b0484080022480000000000000000) :=
(br 170
(k 5 11 0x59c7588a9ae51941048c9f1569596209d252424689371ae5f455a5659d3d)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x5002000c010000000008000000000000000, 0x104ba0168120a4d28b0484080022480000000000000000) :=
(br 164
(k 4 9 0x344094948eb2025899b14e41c31ca38eb12527d6f)
(k 5 10 0x1234f4988ab2061625f4ba8758d722c92aaa9589b8759474ac819a226ea089e93732649567))

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0x104ba0168120a4d28b0484080022480000000000000000) :=
(br 138
closed1_96
(k 4 7 0xc29754f4a08cd2e225648c748b117242503))

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0x4ba0168120a4d28b0484080022480000000000000000) :=
(br 180
(k 5 8 0x8490329a29a4c484a5656c45481a8e3ac1094ac2c48b24aba8489d259c9f)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0xba0168120a4d28b0484080022480000000000000000) :=
(br 174
(k 5 10 0xc7202a4947252534534a39569581d61f4d751c8696f2524c52318928214118527c5198928e95a124a53d)
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0xba0068120a4d28b0484080022480000000000000000) :=
(br 156
closed1_95
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0x3a0068120a4d28b0484080022480000000000000000) :=
(br 171
closed1_92
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x1002000c010000000008000000000000000, 0x3a0068020a4d28b0484080022480000000000000000) :=
(br 144
closed1_90
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x1002000c010010000000000000000000000, 0x4000024d28b0484080020408000000000000000) :=
(br 74
(k 3 7 0x1031cc4791b3ac898d7)
(k 5 9 0x1035b49e89f03a92b0ca6c8550518754aca093d27e8a84948b1262843b88f3355d))

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x4000000001002000c010008000000000000000000000, 0x4000014040024d28b04c4090020408000000000000000) :=
(br 59
(k 3 4 0x22a36447891)
(k 5 8 0x4546c9091154fc40c24515212c3860d2b20648c36494a5e6b86b8224914bc24c9993e25645ace1222e507))

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x4000000001002000c010008000000000000000000000, 0x14040024d28b04c4090020408000000000000000) :=
(br 178
(k 2 3 0x4546c901)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x4000000001002000c010008000000000000000000000, 0x14000024d28b04c4090020408000000000000000) :=
(br 146
(k 4 7 0x6b8d904589f2448920624c41c7d)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x4000200001002000c010000000000000000000000000, 0x14000024d28b04c4198020408000000000000000) :=
(br 85
(k 5 15 0x2beba93315527a244819612fa2f48091f13ec488aaa63065d499a8211f244e90999ae4252f)
(k 3 4 0xd91ae22a508a3))

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x4000200001002000c010000000000000000000000000, 0x14000024d28b04c4098020408000000000000000) :=
(br 92
(k 3 6 0x2f4a090713e3a515)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x4080000001002000c010000000000000000000000000, 0x34800024d28b04c4098020408000000000000000) :=
(br 159
(k 3 5 0x9f22a4f484965)
(k 5 14 0x1ed831d211521259c43b065d44f8e91769585b4951d22e53329604f98e91a7a14767565))

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x4080000001002000c010000000000000000000000000, 0x34000024d28b04c4098020408000000000000000) :=
(br 151
(k 4 6 0x1092ac5c846c9155494965)
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x404000000001002000c010000000000000000000000000, 0x8034000024d28b04c4098020408000000000000000) :=
(br 170
(k 3 6 0x27d2b2823a49794b)
(k 5 10 0x2ed2b17a43c4991f10950427c6e4429761d42c2a3a46156978b9202ba85c9871234f515))

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x4000000001002000c010000001000000000000000000, 0x40008034000424d28b04c419812240c000000000000000) :=
(br 107
(k 3 6 0x5d4b392510e4bcab)
(k 5 14 0x25641c9991f25e4a87710632c1070c53f28c4791b0ca27e4f48f92f09509f0f2b799b2ed09))

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x4000000001002000c010000001000000000000000000, 0x40008034000424d28b04c419802240c000000000000000) :=
(br 80
(k 3 5 0x3a8eb25437925)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x4000000001002000c010000001000000000000000000, 0x40008034000024d28b04c419802240c000000000000000) :=
(br 138
(k 4 11 0xa348c4f8bb21e1948d9094f41763a52b51c4253f)
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x4000000001002000c010000001000000000000000000, 0x40008034000024d28b04c419802040c000000000000000) :=
(br 73
(k 3 5 0x3a9d64244f865)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x40008034000024d28b04c419802040c000000000000000) :=
(br 72
closed1_115
(k 5 11 0x12b2824fc1cc438a305052b5d49e91f1d64fc979560bb25e24cab28509))

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x40008034000024d28b04c4198020408000000000000000) :=
(br 62
(k 4 9 0x4f8874252b2c22f4bb20225223cd9)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x40008034000024d28b04c4098020408000000000000000) :=
(br 92
(k 5 10 0x3621c27c638a31d21e48a8852ec4544291227e50503)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x8034000024d28b04c4098020408000000000000000) :=
(br 182
closed1_111
closed1_118)

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x34000024d28b04c4098020408000000000000000) :=
(br 167
closed1_110
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x14000024d28b04c4098020408000000000000000) :=
(br 157
closed1_108
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x14000024d28b04c4090020408000000000000000) :=
(br 87
closed1_106
closed1_121)

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x4000024d28b04c4090020408000000000000000) :=
(br 156
(k 5 10 0x2da424a781b24887d254508ea2e4be825e5d8931ae4a8958c72245c9035544ad65)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x4000000001002000c010000000000000000000000000, 0x4000024d28b0484090020408000000000000000) :=
(br 102
(k 5 12 0x4ec3a92a12f19d2da9595b23e4f4953649289796124c578b9)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x401002000c010000000000000000000000000, 0x400004000024d28b0484090020508000000000000000) :=
(br 73
(k 3 7 0x26e4887d15647466909)
(k 5 12 0x559532ec6c8979ae0d954c47a261f4911722a68e97a15313e4548493710951c44d3d05e9229797633571))

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x401002000c010000000000000000000000000, 0x400004000024d28b0484090020408000000000000000) :=
(br 68
(k 4 7 0x1d41696122648827a3a02d1720942a91324571)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x400001002000c010000000000000000000000000, 0x400004040034d28b0484090020408000000000000000) :=
(br 102
(k 4 7 0x7354c5052b27e4bc8e8af)
(k 5 10 0x2364dc9111b4544745591b26e9581561d450a2a2ec910f26389c8d944c133254578652564f92f2a64553f))

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x400001002000c010000000000000000000000000, 0x400004040024d28b0484090020408000000000000000) :=
(br 132
(k 4 8 0x1b23344286703998e27c8992f2ec51893)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x1000400000001002000c010000000000000000000000000, 0x400044040024d28b0484190020408000000000000000) :=
(br 149
(k 5 10 0x44891236578a79093064ec4891f1095bcab0951f45d43ad2f2ca454bb)
(k 4 7 0x48c2ce9b8f65944f84054f0ee97929))

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x400000001002000c010000004000000000000000000, 0x100400044042024d28b0484190020c08000000000000000) :=
(br 99
(k 4 9 0x1562ec7584ac9f8915d47491348c8f901)
(k 5 12 0x51827d2b25e5d93b12f3164dc4390708a90908aa3a424735bc2c85110e1f52b13b12f3ac9b9094fcab))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x400000001002000c010000004000000000000000000, 0x100400044042024d28b0484190020408000000000000000) :=
(br 71
(k 2 3 0xa48f907)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x400000001002000c010000004000000000000000000, 0x100400044040024d28b0484190020408000000000000000) :=
(br 141
(k 3 5 0x31c8191d1091b295853)
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x400000001002000c010000000000000000000000000, 0x100400044040024d28b0484190024408000000000000000) :=
(br 159
(k 5 8 0x2148a8d72264f844c9b92246c95a82236978428bb13e45489)
(k 5 8 0x244b687d23a29627c5190322a35d2b0a0a564dc8991d1034bd67))

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x400000001002000c010000000000000000000000000, 0x100400044040024d28b0484190020408000000000000000) :=
(br 74
closed1_132
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x400000001002000c010000000000000000000000000, 0x400044040024d28b0484190020408000000000000000) :=
(br 184
closed1_129
closed1_134)

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x400000001002000c010000000000000000000000000, 0x400044040024d28b0484090020408000000000000000) :=
(br 92
(k 3 6 0x28272443a2a4a415571)
closed1_135)

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x440044044024d28b0484290022408000000000000000) :=
(br 68
(k 4 8 0x167206758af13e1165184a81895e2a8b9)
(k 5 10 0x19a2bc164948a10aa2145d49108b2bc5c84a4a312a32a47d792f475))

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x440044044024d28b0484290020408000000000000000) :=
(br 73
(k 4 12 0xd728c848eb12246c9489f1d23348391f)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x440044044024d28b0484090020408000000000000000) :=
(br 93
(k 4 6 0x2121d2a994127e13e578b9)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x440044040024d28b0484090020408000000000000000) :=
(br 142
(k 5 10 0x9584ac912722a66b50911e4a82f45d8cd4ac8f96714f4e51504a9092ac5c8592023359512b2664e565)
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x400044040024d28b0484090020408000000000000000) :=
(br 170
closed1_136
closed1_140)

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x400004040024d28b0484090020408000000000000000) :=
(br 158
closed1_128
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x400004000024d28b0484090020408000000000000000) :=
(br 146
closed1_126
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x1002000c010000000000000000000000000, 0x4000024d28b0484080020400000000000000000) :=
(br 63
(br 168
(br 148
closed1_2
(br 164
closed1_14
(br 69
closed1_20
(br 59
(k 5 10 0x2464bc5089d1460a31cc4e8b11ae0758511cd534849f13713a335030b1142478c7)
(br 99
closed1_28
closed1_40)))))
(br 151
closed1_44
(br 73
closed1_49
(br 67
closed1_58
(br 135
closed1_59
(br 169
closed1_71
(br 141
(k 5 7 0xeb29e639030eb252908539622422c48683d90325523)
(br 153
closed1_79
(br 165
(k 4 6 0x1251d617231c2e5034acb5993)
(br 167
closed1_86
closed1_102))))))))))
(br 88
closed1_103
(br 174
closed1_124
closed1_143)))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x40164d20b0c80080800a00000000000000000) :=
(br 157
(k 5 11 0xee05c7b8bd28c3dc5b15a454758838c115a1823b8e61462b49d)
(k 5 10 0x1ee3b9471b21433dca397a2b42b4a9a0e29e1cc1cc6897a2b5371071ee5489d))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x40164d20b0c80080800800000000000000000) :=
(br 69
(k 3 4 0xe231465873)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x40164d20b0480080800800000000000000000) :=
(br 107
(k 4 11 0xe23dc9493923a5487f15a4540d928cad18a39857)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x40124d20b0480080800800000000000000000) :=
(br 134
(k 0 0 0x0)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x124d20b0480080800800000000000000000) :=
(br 146
(k 5 12 0xa910317a32c868eb1ae4fca32262b417651ca34c44a4c1)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x124d20b0480080800000000000000000000) :=
(br 71
(k 4 7 0x6b0fa0908a230454a767b8518d111a1c515)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200102000c010000082000002000000000000, 0x124d20b0480080000000000000000000000) :=
(br 83
(k 4 9 0x2444585721a23c2443c8e63146b925)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200102000c010000802000002000000000000, 0x124d20b0484081080400800000000000000) :=
(br 157
(k 3 6 0x3dc6917a5948391d)
(k 5 10 0xf70bd1222952110d24230495040895484d711d21c10e2944a9163043a92519a1a4ad))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200102000c010000802000002000000000000, 0x124d20b0484080080400800000000000000) :=
(br 84
(k 4 9 0x206434328914741944a965504194f710717a8f929)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200102000c010000802000002000000000000, 0x124d20b0480080080400800000000000000) :=
(br 98
(k 4 7 0x122264b28869214742f4869215044a869)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200102000c010000802000002000000000000, 0x124d20b0480080080000800000000000000) :=
(br 70
(k 5 12 0x489751ee2f424454a42254668908ad15c308569210fa2442f8f720449436451a0e22d0d1211463348f)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200102000c010000802000002000000000000, 0x124d20b0480080080000000000000000000) :=
(br 59
(k 4 8 0x1522441e50d0ca15c608434c510e51873)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200102000c010000002800002000000000000, 0x124d20b0480080880408000000000000000) :=
(br 143
(k 3 6 0x3ac518e522632ca9)
(k 5 10 0x568bd20e5195309e1ae15c8713f156264668c13dc146334388991822b468a868a89d))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200102000c010000002800002000000000000, 0x124d20b0480080880400000000000000000) :=
(br 63
(k 3 7 0x28c4a8ad13a3348f8f7)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200102000c010000002800002000000000000, 0x124d20b0480080880000000000000000000) :=
(br 70
(k 2 3 0x334398bd)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200102000c010000002080002000000000000, 0x124d20b0480084890808000000000000000) :=
(br 82
(k 4 9 0x9143430871206394688a391f1ee8e8cd)
(k 5 9 0x4a86710a1a44089d2a432c6b903042a8a40c5490d4744e9460a89251b232d4528c57))

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200102000c010000002080002000000000000, 0x124d20b0480084880808000000000000000) :=
(br 76
(k 3 5 0x8e8a520615ca3)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200102000c010000002080002000000000000, 0x124d20b0480084880800000000000000000) :=
(br 63
(k 2 2 0x528a9)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200102000c010000002080002000000000000, 0x124d20b0480080880800000000000000000) :=
(br 86
(k 5 9 0x2861fc4091f13a0572064745e8ca1ae2d894952274a3)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200102000c010000002000802000000000000, 0x124d20b0480080880c80000000000000000) :=
(br 98
(k 5 12 0x7282447140c548d718920ea094623a9085d49094635c731211524a815ca31ac5049d)
(k 5 12 0xa89211ee2741a4a91820819751ee4846521a549151828e88f9291ee35cbd0a88a928cad))

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200102000c010000002000802000000000000, 0x124d20b0480080880880000000000000000) :=
(br 70
(k 1 1 0xa5)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200102000c010200002000002000000000000, 0x8124d20b0484080880c88800008000000000) :=
(br 47
(k 5 11 0x1043292aa18eb08392125445282085254688411a428e3dc951a24dd1d19620e3dc83)
(k 3 7 0x14a4a8790961cc758f7))

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0484280880c88800008000000000) :=
(br 81
(k 4 8 0x20e0e22a4950bd20eb288a1528e83888b15c5f)
(k 5 13 0x12110d2549f9530cd1ae8a89d2521ad4320e2a42a4f711b1d617c8387595222ccb))

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0484080880c88800008000000000) :=
(br 93
closed2_21
closed2_22)

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0484080880c88800000000000000) :=
(br 39
(k 1 1 0x129)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0484080880888800000000000000) :=
(br 70
(k 4 9 0x650e21cc2b8c10fa2746b8ad)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0480080880888800000000000000) :=
(br 98
(k 5 12 0xd71371ae8e84512a234a313a0bd28c990ae0a917a4fc9088b0ea519132945f)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x8124d20b0480080880880800000000000000) :=
(br 63
(k 5 12 0x2946089913a2ac758d70d92b4818cd1ee1962b42542348e9212522a4ad35c1b8e520e3dca3)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x124d20b0480080880880800000000000000) :=
(br 143
(k 5 12 0x2ac929523943e8bd11a15c65844ca90ae234668ce1962ec7b8fe0ae4dcc5)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x124d20b0480080880880000000000000000) :=
(br 59
closed2_20
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x124d20b0480080880800000000000000000) :=
(br 67
closed2_18
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200102000c010000002000002000000000000, 0x124d20b0480080880000000000000000000) :=
(br 71
closed2_14
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200102000c014000040000002000000000000, 0x324d20b0480080006000000000000000000) :=
(br 123
(k 4 13 0xa2808250d3b1b29589910a2ec2fa8245428891)
(k 5 9 0x912ca4a4728868e5286a08a1a722064ac758bb5442e43b93e14a1d61dd2b2863953b))

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200102000c014000040000002000000000000, 0x124d20b0480080006000000000000000000) :=
(br 137
(k 3 3 0x29e13e438f7)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200102000c014000040000002000000000000, 0x124d20b0480080002000000000000000000) :=
(br 74
(k 2 2 0x42913)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200102000c014000090000002000000000000, 0x324d20b0480080042000000000000000000) :=
(br 69
(k 3 5 0x9d8419ee5642b873)
(k 5 14 0x1f43284887f2e232c7288710a3645112a1c454aa22d64a4a789590327e1cca3196152394248734e53b))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200102000c014000090000002000000000000, 0x124d20b0480080042000000000000000000) :=
(br 137
(k 1 1 0x6b)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b0480080cc2200400000000000000) :=
(br 108
(k 3 4 0x141256a2915)
(k 5 11 0xd65c8950e20e25487314726e41d0d072b063dc8684897a1cc7709121a2b87f0bd15243487))

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b04800808c2200400000000000000) :=
(br 82
(k 4 9 0x4a409295a8a13b23ea290d22611494a7e2764fd39)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b04800808c2200000000000000000) :=
(br 58
(k 2 2 0x728a5)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b04800800c2200000000000000000) :=
(br 83
(k 5 9 0x2a25195906caa25e8770b228a46c8695221a24446c86952a0895)
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b04800800c2000000000000000000) :=
(br 69
(k 4 10 0x2e4358952562943087f0e2518a9)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200102000c014000010000002000000000000, 0x124d20b0480080042000000000000000000) :=
(br 79
closed2_36
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200200102000c014000080000002000000000000, 0x124d20b0480080052000000000000000000) :=
(br 83
(k 3 5 0x7b9162a490895)
(k 5 12 0x614c592911a151245371371cc4a8244a54e4a3116122364a39292141ac9c9290fa484a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200102000c014000080000002000000000000, 0x8020000124d20b0480080052040800000000000000) :=
(br 69
(k 5 13 0x1ee4dcc58470911cc659630d628c8994710d28a1a42e93924a0822452b21c36471)
(k 5 13 0xa322692840c518650ae3649111a25417a4888d12a398a9544a082344189540c3489f90d36471))

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200102000c014000080000002000000000000, 0x20000124d20b0480080052040800000000000000) :=
(br 167
(k 4 9 0x48451c9b92122c0ba58441a4221c54aa225415d13)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200102000c014000080000002000000000000, 0x20000124d20b0480080052040000000000000000) :=
(br 59
(k 5 11 0xf72446b8871461c43dc909522555113927e4dd2512536a24a6c88193928c73)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200102000c014000080000002000000000000, 0x20000124d20b0480080052000000000000000000) :=
(br 66
(k 5 13 0x594510a89ee22c7325224224454ca29211ee25483890a6e2f5511512c2928ac8f722cbb1131163dca9)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200102000c014000080000002000000000000, 0x124d20b0480080052000000000000000000) :=
(br 157
closed2_43
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200102000c014000400000002000000000000, 0x100000124d20b04800800d2080100000000000000) :=
(br 59
(k 3 6 0x122235610b21744ec95)
(k 5 13 0x4e4929221ec6582524584b12a2ec3f121194659070f62aa2e94e206364908a31725847f))

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200102000c014000400000002000000000000, 0x100000124d20b04800800d2000100000000000000) :=
(br 67
(k 3 7 0x1964349114e0d49085d)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200102000c014000400000002000000000000, 0x100000124d20b04800800d2000000000000000000) :=
(br 56
(k 3 4 0x9502a55d1dca3)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200102000c014000400000002000000000000, 0x124d20b04800800d2000000000000000000) :=
(br 160
(k 5 8 0x12221a3884848b10e2549c89129c2545492113750d3b)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200102000c014000000200002000000000000, 0x8000000324d20b04800804d6088000000000000000) :=
(br 83
(k 5 10 0x1ee2a43483e9411221a4245631944848f8962c6118308489464a4ac9214ec2e4249591221a473)
(k 4 8 0xf7010547086b08f70ae518cb))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200102000c014000000200002000000000000, 0x8000000324d20b04800804d6080000000000000000) :=
(br 63
(k 3 4 0x121146538f7)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200102000c014000000200002000000000000, 0x324d20b04800804d6080000000000000000) :=
(br 167
(k 3 5 0x47c2ba8e1fca3)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200102000c014000000200002000000000000, 0x124d20b04800804d6080000000000000000) :=
(br 137
(k 1 1 0x137)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200102000c014000000200002000000000000, 0x124d20b04800804d6000000000000000000) :=
(br 67
(k 4 8 0x172244244658850c217a32d0d28c388a9)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200102000c014000000080002000000000000, 0x324d20b04800804d6220000000000000000) :=
(br 157
(k 4 10 0x7928e5c88d1221cc9f97a518a9)
(k 5 11 0x2144888d5043893f02c2bd92b5149c94327e2a4a349414e5c8530ca4a4234e52362a551))

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x324d20b04800804d62a0800000000000000) :=
(br 83
(k 4 12 0x5d8a302b94728a4e49d91d1961a439a06488a9)
(k 5 11 0x1225048687f2e40c25c8242c186d1ca5c9223647b11a2863ac2888383d90324a5c4b9244468732f4a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x324d20b04800804d62a0000000000000000) :=
(br 59
(k 4 6 0x328571ae1cc2ec548bd0f64888d)
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x324d20b04800804d6220000000000000000) :=
(br 67
closed2_58
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x324d20b04800804d6200000000000000000) :=
(br 65
(k 4 7 0x818bd2341ec8724a538cb)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x124d20b04800804d6200000000000000000) :=
(br 137
(k 3 6 0x2f4728a908a29e3d88d)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x124d20b04800804d6000000000000000000) :=
(br 69
closed2_57
closed2_63)

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x124d20b04800804d2000000000000000000) :=
(br 74
(k 5 9 0xbe1dc4683997a2a4a31ae27e57c4893721a21a4e49ba0e0a31cc2e85121a3b89093946ca7)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200102000c014000000000002000000000000, 0x124d20b04800800d2000000000000000000) :=
(br 82
closed2_52
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200102000c010200000000802000000000000, 0x48124d20b0484080002008500000000000000) :=
(br 47
(k 4 6 0x12a10e4fca714a27410a2551d2521a4a9)
(k 5 9 0x6712a234758a311d2e20f410e3aca90e6a28288a31524a84a96109f2a44692227551))

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200102000c010200000000802000000000000, 0x8124d20b0484080002008500000000000000) :=
(br 146
(k 0 0 0x0)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200102000c010200000000802000000000000, 0x8124d20b0484080002008100000000000000) :=
(br 58
(k 3 6 0x3487d08a2743388d)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200102000c010200000000802000000000000, 0x8124d20b0484080002008000000000000000) :=
(br 56
(k 4 12 0x32c0730cb15c9f5442f8a92543a88314a1a27b925)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200102000c010200000000802000000000000, 0x8124d20b0484080002000000000000000000) :=
(br 63
(k 5 15 0x2b21049f1222941370e64f88d1caa885f0ea2945492a095122909590be2a4529391e45446b24a14e32ca3)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200102000c010200000040002000000000000, 0x8124d20b0484080002008800000000000000) :=
(br 79
(k 5 12 0x1466893f1164948e9751b21e428a1a52113a2ac7d03e87313aa890725417a2549b907544f7)
(k 5 11 0xe2518a505720c3988b0911f44a85197214620c338eb1964e8ab))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200102000c010200000040002000000000000, 0x8124d20b0484080002000800000000000000) :=
(br 63
(k 4 8 0x484558a30b281d20e4f85f1524a8b9)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200102800c010200000000002000000000000, 0x8124d20b0484080002040800000000000000) :=
(br 69
(k 4 10 0x5282941747d50c9b8ab514548910651564a8d1)
(k 5 9 0x50c348730be2a43a8a509f10e0e64692720e2ac950ab12227c7d))

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x1000000200102000c010200000000002000000000000, 0x4010000008124da0b0484080002040800000000000000) :=
(br 69
(k 5 12 0x1b22343a8cb2424544109111a196178d127c5586892a294604a9)
(k 4 7 0x12922a0d941c688ea1b21f4658810e230525))

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x1000000200102000c010200000000002000000000000, 0x10000008124da0b0484080002040800000000000000) :=
(br 178
(k 4 10 0x839252c23448e9152725149f94f)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x1000000200102000c010200000000002000000000000, 0x8124da0b0484080002040800000000000000) :=
(br 168
(k 5 7 0x6c8710b6a56b79530d15144ac5e8d129a5153714123a4554f)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200102000c010200200000002000000000000, 0x100000008124da0b0484180002040900000000000000) :=
(br 58
(k 4 5 0x26e32c5383f8a7196ba921)
(k 5 12 0xbd1b2488eb13a4a8a710726e2342d8a71cc29c810814942f4659272424fc870951522947f))

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200102000c010200200000002000000000000, 0x100000008124da0b0484180002040800000000000000) :=
(br 56
(k 4 8 0x177086922659651522944088d)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200102000c010200200000002000000000000, 0x100000008124da0b0484080002040800000000000000) :=
(br 92
(k 0 0 0x0)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x300102000c010200000000002000000000000, 0x100000008124da0b0484080202040c10000000000000) :=
(br 74
(k 4 8 0x3ac4dc7592714d2ea5e8d9544528a9)
(k 5 9 0x11a0e511a3647d27c5c8b987f0e616c548cb29c488838b0a522e4a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x300102000c010200000000002000000000000, 0x100000008124da0b0484080202040810000000000000) :=
(br 58
(k 3 5 0x951722445388d)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x300102000c010200000000002000000000000, 0x100000008124da0b0484080202040800000000000000) :=
(br 52
(k 0 0 0x0)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200102000c010200000000002000000000000, 0x100000008124da0b0484080202040800000000000000) :=
(br 144
closed2_83
(k 5 13 0xa188d0bd2945dc398eb0ce4dca79072ac9385eaa23944f8a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200102000c010200000000002000000000000, 0x100000008124da0b0484080002040800000000000000) :=
(br 81
closed2_80
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200102000c010200000000002000000000000, 0x8124da0b0484080002040800000000000000) :=
(br 172
closed2_77
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200102000c010200000000002000000000000, 0x8124d20b0484080002040800000000000000) :=
(br 123
closed2_74
closed2_86)

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200102000c010200000000002000000000000, 0x8124d20b0484080002000800000000000000) :=
(br 66
closed2_73
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200102000c010000880000002000000000000, 0x20040124d20b0484280406000000000000000000) :=
(br 67
(k 5 10 0xc28821444e8a912217a1a42b8d91962b42f46590324e908730a91ec8b)
(k 5 10 0x9105c8a9122a888b0a92f46c8c13dc1a45686d0cb194488a90a91ee2345c89155521))

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200102000c010000880000002000000000000, 0x20040124d20b0484280006000000000000000000) :=
(br 82
(k 3 5 0x9085122c43891)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200102000c010000880000002000000000000, 0x20040124d20b0484280002000000000000000000) :=
(br 74
(k 2 3 0x1222f551)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200102000c010000880000002000000000000, 0x40124d20b0484280002000000000000000000) :=
(br 157
(k 5 13 0xc7574908242104692724ac4e91616c83a861ee1949085b28e5490312110e3dc8d)
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200102000c010000880000002000000000000, 0x124d20b0484280002000000000000000000) :=
(br 146
(k 3 5 0x9117a2b4528c1)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200102000c0100000c0000002000000000000, 0x124d20b0484280802000000000000000000) :=
(br 74
(k 2 2 0x7b8c1)
(k 5 13 0x2a4cb1561a4818d90691b2a08911723042b45c8a95443dc5c8c11521ca4fc54a269d85c9311822a525))

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200102000c010000080008002000000000000, 0x40124d20b0484280842040810000000000000) :=
(br 45
(k 3 7 0x4845c851122254608a9)
(k 5 13 0x46879156908f714a1f45482be418731167b97225422c548b921c22a568a91720a27b89528c3644d))

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200102000c010000080008002000000000000, 0x40124d20b0484280842040800000000000000) :=
(br 52
(k 2 2 0x8a855)
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200102000c010000080008002000000000000, 0x40124d20b0484280842040000000000000000) :=
(br 59
(k 2 3 0x484608a9)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200102000c010000080008002000000000000, 0x40124d20b0484280842000000000000000000) :=
(br 66
(k 2 3 0x124568c1)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200102000d010000080000002000000000000, 0x40124d20b0484280842208000000000000000) :=
(br 168
(k 5 9 0x831ee2ca938178bd234488428fa1564a81d62ba5615a15cab18e3885e8ab0e22346b)
(k 4 7 0x49c959310d6256584838f714727e4852706b2353b))

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200102000d010000080000002000000000000, 0x40124d20b0484280842008000000000000000) :=
(br 69
(k 2 3 0x1ac7b87d)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200102000c010000080000002000000000000, 0x40124d20b0484280842008000000000000000) :=
(br 108
closed2_100
(k 5 12 0x20cb08d111a44ca19270d21dc528c10911462344a88717a1722353b09250c418a291508f1a29d88722c6b))

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200102000c010000080000002000000000000, 0x40124d20b0484280842000000000000000000) :=
(br 63
closed2_98
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200102000c010000080000002000000000000, 0x124d20b0484280842000000000000000000) :=
(br 146
(k 4 8 0x4c4ad17a518c136454913)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200102000c010000080000002000000000000, 0x124d20b0484280802000000000000000000) :=
(br 78
closed2_94
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200102000c010000080000002000000000000, 0x124d20b0484280002000000000000000000) :=
(br 83
closed2_93
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0xc124d20b048428108200a000010000000000) :=
(br 194
(k 2 2 0x32c3dd41)
(k 5 14 0x4092119a1ccc73644a92b17232c5e85dd7b18e35c6591512a4354150c2645e88694522aa083b92233559))

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0xc124d20b048428108200a000000000000000) :=
(br 40
(k 2 2 0x938b9)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0xc124d20b048428008200a000000000000000) :=
(br 84
(k 5 9 0x61514928f72522f44a8438f70ca35c668952a2a08cb)
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0x8124d20b048428008200a000000000000000) :=
(br 142
(k 5 12 0x54aaa49428e40a564844ad5f1152e49b87724e206868cb)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0x8124d20b0484280082008000000000000000) :=
(br 61
(k 4 10 0xca6149b90731c4385497a1cc3b8b9)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0x124d20b0484280082008000000000000000) :=
(br 143
(k 4 8 0x328f72443d952254668b9)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200102000c010000a00000002000000000000, 0x124d20b0484280082000000000000000000) :=
(br 63
(k 4 10 0x1ae5654740c6c9272be50c65877)
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200102000c010000800020002000000000000, 0x8124d20b0484280282080800000000000000) :=
(br 144
(k 4 7 0x335610f722c6b9b220e81875)
(k 5 11 0x5442745290d1326688d1023dc19a4c4559595449f8ac8f7132548ad256818bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200102000c010000800020002000000000000, 0x124d20b0484280282080800000000000000) :=
(br 143
(k 3 5 0x4683689118e514a9)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200102000c010000800020002000000000000, 0x124d20b0484280282000800000000000000) :=
(br 67
(k 4 5 0x17a364364818cd2b42a51f)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200102000c010000800020002000000000000, 0x124d20b0484280282000000000000000000) :=
(br 59
(k 3 5 0x438690ea29421d25)
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200102000c010000800280002000000000000, 0x124d20b0484280282020000000000000000) :=
(br 61
(k 3 6 0x5c9270fe144548d9)
(k 5 15 0x4096522a294928952f5430fe2485d09fa862348a8811210848195a47c2b44e95212a1a42b91b15243527))

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200102000c010000800080002000000000000, 0x124d20b0484280282020000000000000000) :=
(br 69
closed2_117
(k 4 8 0x40c5e89088d90d11e16ca917a3647b))

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200102000c010000804000002000000000000, 0x8126d20b04842812824a0000000000000000) :=
(br 157
(k 4 8 0x13717723a5056f1ee41c9393f)
(k 5 12 0x1d4bd21a41c32d591eea1886a4e0304d90be45a8649c65a423340bd0e6a18ca1fc838ad5441fc77))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200102000c010000804000002000000000000, 0x8124d20b04842812824a0000000000000000) :=
(br 129
(k 0 0 0x0)
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200102000c010000804000002000000000000, 0x8124d20b04842812820a0000000000000000) :=
(br 70
(k 1 1 0x8b)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200102000c010000804000002000000000000, 0x8124d20b04842802820a0000000000000000) :=
(br 84
(k 4 6 0x6e35c19483a762b43b8cb)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200200102000c010000800000002000000000000, 0x8126d20b04842812860a0000000000000000) :=
(br 144
(k 4 8 0x11e4fc94941514938af94d2942951d)
(k 5 10 0xa18a1a564fcbd0ee125262454c7334256335472826147b9a72be5c559))

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200200102000c010000800000002000000000000, 0x8124d20b04842812860a0000000000000000) :=
(br 129
(k 3 6 0x5549fa561dc56907)
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200200102000c010000800000002000000000000, 0x8124d20b04842802860a0000000000000000) :=
(br 84
(k 3 7 0x4949492b116514908cb)
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x100020008124d20b04a42812860a2800000000000000) :=
(br 69
(k 5 11 0x11a6c857ca896f3642d869206908194bd11a7b8528ad19a3dc2ea198af9ee474bd1cc3dd27)
(k 3 5 0xbd21a31c66903))

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x100020008124d20b04a42812860a0800000000000000) :=
(br 61
(k 4 6 0xc23dc90845abe0d94847b91a2422f527)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x100020008124d20b04a42812860a0000000000000000) :=
(br 59
(k 1 1 0x121)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x100020008124d20b04842812860a0000000000000000) :=
(br 101
(k 0 0 0x0)
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x20008124d20b04842812860a0000000000000000) :=
(br 172
(k 5 8 0x8d0ea28a2c6958938a52b48b09149466863a0617a1223c8ad19a48551)
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x20008124d20b04842802860a0000000000000000) :=
(br 84
(k 4 8 0xa399a1a47b0ee32c90945)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x8124d20b04842802860a0000000000000000) :=
(br 157
closed2_125
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x8124d20b04842802820a0000000000000000) :=
(br 74
closed2_122
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x124d20b04842802820a0000000000000000) :=
(br 143
(k 4 10 0xbb9161dc838d92f61fc54448ab2152668ab)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x124d20b0484280282020000000000000000) :=
(br 67
closed2_118
closed2_134)

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200102000c010000800000002000000000000, 0x124d20b0484280282000000000000000000) :=
(br 65
closed2_116
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200102000c010000040000002000000000000, 0x124d20b0484280886000000000000000000) :=
(br 86
(k 4 7 0x18e5dc939030d910a47ccd15215249d13)
(k 5 12 0xb90a9131282204d90f61a48a95630418e548b944c0731fd032567b8047a86689032146691f2e4a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200102000c010000040000002000000000000, 0x124d20b0484280882000000000000000000) :=
(br 74
(k 4 10 0xa32263dc5483387f21432d270ee21c478c1)
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200102000c010000000008002000000000000, 0x124d20b0484280ac2080000000000000000) :=
(br 123
(k 4 8 0x11f0caa895f10223c39927)
(k 5 18 0x2b51f22c19c22a638672649388511e394959072ac6084dc8b484658638b91e44a831cab196548d7))

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200102000c010000000008002000000000000, 0x124d20b04842808c2080000000000000000) :=
(br 81
(k 5 14 0x2422945691521406b0be7b90d2e4990f71b232c8b0373943d88191a282364950ee2065489b8e519a2e51f)
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x200102000c010000000008002000000000000, 0x124d20b04842808c2000000000000000000) :=
(br 67
(k 5 11 0x10a32c2b41d87d1968f89114a0612148f9ee36435895)
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x200102000c010000010000002000000000000, 0x124d20b0484281cc2008000000000000000) :=
(br 86
(k 4 8 0x40c55844c8f855a7e40cc71966c92b)
(k 5 13 0xd74acb08c729e41cab19639413f26e19cd918e558bd1ee4754311a0329b2558bd1ee938c1))

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x200102000c010000004000002000000000000, 0x8124d20b0485281cd2408000000000000000) :=
(br 86
(k 3 5 0x388818cb364908d1)
(k 5 14 0x3a8430d63ac3b812b2422b88150c339b23dc15115c9b9273647b86729e41c478d11c4344365431acab))

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x200102000c010000004000002000000000000, 0x124d20b0485281cd2408000000000000000) :=
(br 143
(k 2 3 0x3647b88f)
closed2_143)

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x200102000c010000004000002000000000000, 0x124d20b0485281cd2008000000000000000) :=
(br 70
(k 2 2 0x868f7)
closed2_144)

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x200102000c010000004000002000000000000, 0x124d20b0484281cd2008000000000000000) :=
(br 96
(k 0 0 0x0)
closed2_145)

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x200102000c010000200000002000000000000, 0x124d20b0484281cd6008000000000000000) :=
(br 58
(k 5 12 0xae5684588d0bd11a47a2a20623cf723e1ec39463823c8f9722b463927504b287b11a38877)
(k 5 13 0x6395a504b287b0550c21ac3991a47c0544939a22b90e35c8f9032e4484308d10ae47c8f0ee234f7))

set_option maxHeartbeats 8000000 in
private theorem closed2_148 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b0484281cd6008000000000000000) :=
(br 81
closed2_147
(k 5 11 0x3643dc6c8ce17c0ce7b9220bd3dc8f23e0334a98570e25588722cd90d632cad))

set_option maxHeartbeats 8000000 in
private theorem closed2_149 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b0484281cd2008000000000000000) :=
(br 74
closed2_146
closed2_148)

set_option maxHeartbeats 8000000 in
private theorem closed2_150 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b0484281cc2008000000000000000) :=
(br 76
closed2_142
closed2_149)

set_option maxHeartbeats 8000000 in
private theorem closed2_151 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b04842818c2008000000000000000) :=
(br 82
(k 5 15 0x1531d6458a310e5685112220c658950ab106255270612341412e44aa862ac3b90311a7b91f)
closed2_150)

set_option maxHeartbeats 8000000 in
private theorem closed2_152 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b04842808c2008000000000000000) :=
(br 84
(k 4 6 0x11e1221a4668d611e21c23d1d2ba17ca3)
closed2_151)

set_option maxHeartbeats 8000000 in
private theorem closed2_153 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b04842808c2000000000000000000) :=
(br 63
closed2_141
closed2_152)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200102000c010000000000002000000000000, 0x124d20b0480080000000000000000000000) :=
(br 73
(br 79
closed2_6
(br 83
closed2_11
closed2_31))
(br 98
(br 78
closed2_34
(br 76
closed2_42
(br 79
closed2_48
closed2_66)))
(br 93
(br 143
(k 5 8 0x4c4a28bd0d115228c8d1064dc9f8419071072524dd510a95b422d4f08714a2ac518951fd59)
(br 59
closed2_71
closed2_88))
(br 79
closed2_105
(br 83
(br 81
closed2_112
closed2_136)
(br 78
closed2_138
closed2_153))))))
set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x20084210a0124d20b0480000000000000000000000000) :=
(br 141
(k 3 4 0x4f44992f10125e24d53)
(k 5 11 0x16b24a3045c8a68778d106890e5dd6b29aaa8c5177494314928934f50913d1a243d39))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x20080210a0124d20b0480000000000000000000000000) :=
(br 162
(k 5 9 0x8d97b60c1a2a992f67c28ca9b665dc54c688931f44ac21e438e91ca5a553474106a99c72b228cb9)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x20080200a0124d20b0480000000000000000000000000) :=
(br 152
(k 4 11 0x5152f0990be62cbb8c11caa994d24a8491d)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x2008020020124d20b0480000000000000000000000000) :=
(br 147
(k 4 7 0x10910910960c5c9463948e87d)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x2000020020124d20b0480000000000000000000000000) :=
(br 167
(k 5 9 0x9c8b90aaa124189328a5dc97846c9790e2b46099d1d257553)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x8001080002000c010080000000000000000000000, 0x20020124d20b0480000000000000000000000000) :=
(br 177
(k 5 12 0xc293119946c938568ab1463a43d9272ee3056b1012123954d10f236588394548d142539)
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x9080002000c010080200000000000000000000, 0x820020324d20b0480000000000000000000000000) :=
(br 128
(k 3 4 0x1452d6848af)
(k 5 13 0x3944989d16b1212d2514ae8a90511525ad833462ad2b0388855ac498c52eca590e256344b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x9080002000c010080200000000000000000000, 0x820020124d20b0480000000000000000000000000) :=
(br 137
(k 1 1 0x109)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x204009080002000c010080000000000000000000000, 0x88004a821020124d20b0480102200000000000000000000) :=
(br 180
(k 4 6 0x3948d9670449824046883a11342485)
(k 5 10 0x4051359ca496d25620c2368491d1023bc24c7b90a2264e889b5e438af))

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x204009080002000c010080000000000000000000000, 0x88000a821020124d20b0480102200000000000000000000) :=
(br 170
(k 1 1 0x113)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0x88002a821020124d20b0480102200000000000000000000) :=
(br 149
(k 3 4 0x1011d25798b)
(k 5 11 0xc191323608144cd105f20246ce398b1092028991d5f4212bd91b202b495502bc72939226849015ed41))

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0x88000a821020124d20b0480102200000000000000000000) :=
(br 169
closed3_9
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0x80000a821020124d20b0480102200000000000000000000) :=
(br 183
(k 3 6 0x4241ee2b435883424af)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0xa821020124d20b0480102200000000000000000000) :=
(br 187
(k 3 4 0x84b0621c24d1b)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0x2821020124d20b0480102200000000000000000000) :=
(br 167
(k 5 10 0x728a924227420c274a89ca2146290e18a4047295e3a44251d0d10f664d13)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x4009080002000c010080000000000000000000000, 0x821020124d20b0480102200000000000000000000) :=
(br 165
(k 4 8 0xc11521fd970a0b2e484930f62ed09)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x40108c31030124d20b0480102200008000000000000000) :=
(br 180
(k 4 9 0x4397727a5448989e8e553492a120ef4251d)
(k 5 10 0xae8bb9672a2306a092b0870fa4dc628a994b15a4ac8323a36af684913))

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x40108c31030124d20b0480102200000000000000000000) :=
(br 63
(k 3 6 0x1a24987b25620d09)
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x40108c21030124d20b0480102200000000000000000000) :=
(br 156
(k 3 5 0x19f226474958e9)
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x108c21030124d20b0480102200000000000000000000) :=
(br 182
(k 4 8 0x2497a2a48994d42474901)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x8c21030124d20b0480102200000000000000000000) :=
(br 172
(k 4 8 0x9592552c9b91342474901)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x8c21020124d20b0480102200000000000000000000) :=
(br 144
(k 2 2 0x4294d)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0xc21020124d20b0480102200000000000000000000) :=
(br 167
(k 5 13 0x46c8087f1f4449211421dc1dd832264ac4248997b0908f74255d23aa980ec24a124041ca8490244c83)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x821020124d20b0480102200000000000000000000) :=
(br 162
closed3_15
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x820020124d20b0480102200000000000000000000) :=
(br 152
(k 5 13 0x274b68a713220c9285e8e513a5787b97704297a3454f0e524ab890e2de95a123a48091d)
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x820020124d20b0480002200000000000000000000) :=
(br 92
(k 3 4 0xa71024189d)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x820020124d20b0480000200000000000000000000) :=
(br 85
(k 5 13 0x4992529a848e90a28850fa4ac929374244944291d2bc2125495d1a2a78e92422e553)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x9080002000c010080000000000000000000000, 0x820020124d20b0480000000000000000000000000) :=
(br 81
closed3_7
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200001180002000c010080000000000000000000000, 0x100824860124d20b0480100000000000000000000000) :=
(br 87
(k 4 6 0x28a10a2ba5354518a848e5)
(k 5 12 0x29a1a24287709344c5386518aa292b2920ad554628428a118a2c513292438e5))

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200001180002000c010080000000000000000000000, 0x100820860124d20b0480100000000000000000000000) :=
(br 154
(k 4 8 0x9314231c5d8a92d646d13)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200001180002000c010080000000000000000000000, 0x820860124d20b0480100000000000000000000000) :=
(br 172
(k 4 10 0x15e5692b2965aca7a12524ce935)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200001080002000c010088000000000000000000000, 0x820870124d21b0480100000000000000000000000) :=
(br 132
(k 5 10 0xaa8bb126394628850831761a24ad1b1ca3154509915a4e8a785d0ee2b44e8c10ea3954d07b893214ab)
(k 3 4 0x2821b4b48c1))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200001080002000c010088000000000000000000000, 0x820870124d20b0480100000000000000000000000) :=
(br 116
(k 1 1 0xc1)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200001080002000c010080000080000000000000000, 0x820870124d20b048010a000020000000000000000) :=
(br 73
(k 4 11 0x1ca198f7176315092fe2c47488090921e8e889)
(k 5 10 0xea2c48d8c50851f44249d12b236538770a713a1528997614d424588e923a29c7b))

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200001080002000c010080000080000000000000000, 0x820870124d20b0480108000020000000000000000) :=
(br 85
(k 2 2 0x21509)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200001080002000c010080000080000000000000000, 0x820870124d20b0480108000000000000000000000) :=
(br 65
(k 4 9 0xc5514b486d15a31d091091ee808e9)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x200000000382d870124d20b0480118000081000000000000000) :=
(br 172
(k 3 5 0x44c553dc878e9)
(k 5 9 0x1ca1b744d0f2ba1ee8d88e90953444cc505d17a4745483450920246cf72ba4284251b1a239555))

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x382d870124d20b0480118000081000000000000000) :=
(br 201
(k 0 0 0x0)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x382c870124d20b0480118000081000000000000000) :=
(br 152
(k 3 7 0x3224aca78e54247491d)
closed3_37)

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x282c870124d20b0480118000081000000000000000) :=
(br 164
(k 0 0 0x0)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x2828870124d20b0480118000081000000000000000) :=
(br 154
(k 0 0 0x0)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x2820870124d20b0480118000081000000000000000) :=
(br 155
(k 2 3 0x534a88e9)
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820870124d20b0480118000081000000000000000) :=
(br 165
(k 5 11 0x182424728bd9512924c51d2aa57444c7bad628a16c428990fe22c4e8c7256a691b)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820870124d20b0480118000080000000000000000) :=
(br 60
(k 4 7 0x7791b22631c549320ef24c9d)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820870124d20b0480108000080000000000000000) :=
(br 88
(k 0 0 0x0)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820870124d20b0480108000000000000000000000) :=
(br 67
closed3_35
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820870124d20b0480100000000000000000000000) :=
(br 87
closed3_32
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820860124d20b0480100000000000000000000000) :=
(br 144
closed3_30
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820860124d20b0480000000000000000000000000) :=
(br 92
(k 5 12 0x8e921116212958d10f710e3448e9562240628a74843c906345095bc18a4c94d1a2288e92b218a4d50f)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200001080002000c010080000000000000000000000, 0x820820124d20b0480000000000000000000000000) :=
(br 146
(k 5 13 0x14526e44d1d2ba0bb12629d454245791b1ca0c14247491d2829e9311720bd15e24c638b9424ad)
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x8000000001080002000c010080000000000000000000000, 0x28820820124da0b0480000000000000000000000000) :=
(br 173
(k 4 9 0x10149c8d87d2621828989315e1ca34563)
(k 5 9 0x1451064f4608ab15d0bd554628e526ab1849d1d1722bc44cb1a123bc58c9e9135ec58c518af49537))

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x8000000001080002000c010080000000000000000000000, 0x28820820124d20b0480000000000000000000000000) :=
(br 123
(k 3 4 0x10927a226b191b)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x8000000001080002000c010080000000000000000000000, 0x20820820124d20b0480000000000000000000000000) :=
(br 167
(k 5 10 0x33a39487424748304b3ad68e8a30a62425448d8b90fa89983)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x1080002000c010080000000000000000000000, 0x800020920820124d20b0480000002000000000000000000) :=
(br 142
(k 4 9 0x4248785c90f0ee518fe2bc89884913304424ab)
(k 5 14 0x688ab14215e1fd3d18a674a583d1824c50910940440484a26182484b1))

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x1080002000c010080000000000000000000000, 0x800020920820124d20b0480000000000000000000000000) :=
(br 73
(k 5 12 0x4048793123642455877089aca1ca2c489a3a3e88e90117144c9091b0e523ab38ab2bc468ef0ef2621dd5b)
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x1080002000c010080000000000000000000000, 0x800020820820124d20b0480000000000000000000000000) :=
(br 160
(k 5 13 0xee3bc9324e2e21fca31764ac418ab2b6212404b29552e2394af0728ce28cb902758327a849132b6404c5)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x1080002000c010080000000000000000000000, 0x20820820124d20b0480000000000000000000000000) :=
(br 187
closed3_52
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x1080002000c010080000000000000000000000, 0x20020124d20b0480000000000000000000000000) :=
(br 163
closed3_5
(br 151
closed3_27
(br 169
closed3_49
closed3_56)))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB
  · exact use_bits closed3 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2.result
