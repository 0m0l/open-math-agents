import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3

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
private theorem closed0_0 : ClosedState 0 238 (0x40200001002000c014000000000000000000000000, 0x10808000024d28b0480080000000000000000000000) :=
(br 156
(k 4 7 0x1531b29991f13323e2549d15356c7056f)
(k 5 9 0x61d7326659cab93f018cb5aeab691f0a314226c8526a5c895840cbaa6a6944a93a35cd9))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x40200001002000c014000000000000000000000000, 0x10008000024d28b0480080000000000000000000000) :=
(br 163
(k 3 5 0x1352064ac4a8bd)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x40200001002000c014000000000000000000000000, 0x10000000024d28b0480080000000000000000000000) :=
(br 155
(k 1 1 0x123)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x40200001002000c014000000000000000000000000, 0x24d28b0480080000000000000000000000) :=
(br 168
(k 5 10 0x44cda8d908395e4e84ac9113a4e45d53509093313641d734fcb913f26a2f483ac24dc5ac8f93f29647547)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x40000001002000c014000000040000000000000000, 0x820000024d28b0480080000000000000000000000) :=
(br 108
(k 2 3 0xaa3993f)
(k 5 12 0x6b84cc5523a26c508bb0d746d5308995e2ec35a52226518b905197a0af23a46d534849484a93a2e551))

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x140000001002000c014000000000000000000000000, 0x820000024d28b0480080040040001000000000000) :=
(br 108
(k 3 7 0x13754c9493e21c9191b)
(k 5 9 0xbb9724fcc096326e46c2e424a24d7326ea985bd7326e9191b44c34a2e5532362551d))

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x140000001002000c014000000000000000000000000, 0x820000024d28b0480080040040000000000000000) :=
(br 48
(k 3 4 0x1134849b91b)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x140000001002000c014000000000000000000000000, 0x820000024d28b0480080000040000000000000000) :=
(br 78
(k 2 3 0x2664f903)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x40000201002000c014000000000000000000000000, 0x10820000024d28b0480080040040000000000000000) :=
(br 92
(k 3 5 0x13327222c8991f)
(k 5 10 0x2bc898d70a79ae474ada1a2ea12121a5793f53cc69b223a4dcb68d94e494835d4f2c62551b))

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x40000201002000c014000000000000000000000000, 0x10820000024d28b0480080000040000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x40000001002000c014000080000000000000000000, 0x10820020024d28b0480080000040000000000000000) :=
(br 169
(k 5 12 0x998aa4fc4fc12a1f52124a4a4439ae6c89d0d92e644d390948874f4a589558c1551d)
(k 5 13 0x17535c8e9372969993d0468991224d49292927a4dcd731a6c89c93a21a4cd13))

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x10820020024d28b0480080000040000000000000000) :=
(br 79
closed0_10
(k 5 9 0x5532c578531373644e82bc4a857b02a7a720a62544c8a746c46d1d))

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x10820000024d28b0480080000040000000000000000) :=
(br 145
closed0_9
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x820000024d28b0480080000040000000000000000) :=
(br 168
closed0_7
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x820000024d28b0480080000000000000000000000) :=
(br 66
closed0_4
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x20000024d28b0480080000000000000000000000) :=
(br 163
(k 5 11 0xb92ea4fc9a98d0bd34a634ba96327e4d5512442545196d1352468d89191b31a9b92910a6c89d)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x40000001002000c014000000000000000000000000, 0x24d28b0480080000000000000000000000) :=
(br 157
closed0_3
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x10300001002000c014000000000000000000000000, 0x4000000024d28b0480080000000000000000000000) :=
(br 170
(k 4 7 0x1732066244555318d5f48f969)
(k 5 9 0x15f13a4bd5309aad654c52972153172b38999ae51d4f0a9a2ab788f89a91f5ac52a562422753f))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x10100001002000c014000000000000000000000000, 0xc020000024d28b0480080040000000000000000000) :=
(br 142
(k 5 10 0x22a22a51cc2a365bc908c2a6e4f409f5ad032425c90d)
(k 5 8 0x28e48c6313217515e22d2b1325c90d0c292b2e4308c196727a10e5292243563))

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x10100001002000c014000000000000000000000000, 0x4020000024d28b0480080040000000000000000000) :=
(br 167
(k 5 9 0xb98b990d26640c4c9214bc4344f51d1322e45d8af54c4349a828c4dad65c85c9764f44dc8d8bb45547)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x10100001002000c014000000000000000000000000, 0x4020000024d28b0480080000000000000000000000) :=
(br 78
(k 3 6 0x1f48714624c9e895)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x10100001002000c014000000000000000000000000, 0x4000000024d28b0480080000000000000000000000) :=
(br 157
closed0_17
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x10200101002000c014000000000000000000000000, 0x14890000024d28b0480080000000000000000000000) :=
(br 92
(k 3 6 0x5b4af941454928a5)
(k 5 10 0x5893d14a47caf8af25e15e295292e61292bc4d8a51220a523ac495b2521ac8b24a5cc73))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x10200101002000c014000000000000000000000000, 0x14810000024d28b0480080000000000000000000000) :=
(br 159
(k 1 1 0x129)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x10200001002000c014000000000000000000000000, 0x14810000024d28b0480080000000000000000000000) :=
(br 144
closed0_23
(k 5 11 0x9594e35c12a72cb4a6eb589baaa2f49f85bc37a6e21c1ae51887136b58baaaa1365393327e5c929))

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x10200001002000c014000000000000000000000000, 0x4810000024d28b0480080000000000000000000000) :=
(br 168
(k 5 10 0x12f051972c382a89d17a4d499a524f4454be9292d2aa88a97d2de58494a7e22a484d7)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x10200001002000c014000000000000000000000000, 0x4010000024d28b0480080000000000000000000000) :=
(br 163
(k 5 12 0xb90819221844e8b91ae9b98b12a2f49482562f51527e40cc69332e44ccd711547551)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x210004834000064d28b0480080040000000000000000000) :=
(br 158
(k 5 11 0x115236194b68a52a61ae4744f848ca9a3a35c5292619cb7a423129f929)
(k 5 10 0x4bd511372da5048e8b3aa6172194b596757c2be26e57c511290ca49a461f891a368a965))

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x210004830000064d28b0480080040000000000000000000) :=
(br 154
(k 2 2 0x97989)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x10004830000064d28b0480080040000000000000000000) :=
(br 185
(k 4 10 0x27a08eaa69ea4254454d352064fc9992f)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x10004030000064d28b0480080040000000000000000000) :=
(br 163
(k 5 9 0x1332e48d88d98310e4a410e28c9f1164a4b90b919646c9497a2ed15)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x4030000064d28b0480080040000000000000000000) :=
(br 180
(k 3 6 0x2a6194578a9abe8a965)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x90000001002000c014000000000000000000000000, 0x4030000024d28b0480080040000000000000000000) :=
(br 134
(k 4 9 0xbd8632529996f236624ad91d)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x10000045002000c014000000000000000000000000, 0x1c030800064d28b0480080040000000000000000000) :=
(br 72
(k 4 6 0x9517a2064ac4597217219c730bd2064ad1b)
(k 5 10 0x48c2bc8910a2ec8b0851364a8990a71322545191b2f443c51ca99232c626c328994dc9f09089948cb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x10000041002000c014000000000000000000000000, 0x1c030800064d28b0480080040000000000000000000) :=
(br 138
closed0_33
(k 4 6 0x54c54c890b217a19c5788d8ca48861))

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x10000041002000c014000000000000000000000000, 0x1c030000064d28b0480080040000000000000000000) :=
(br 151
(k 0 0 0x0)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x10000041002000c014000000000000000000000000, 0xc030000064d28b0480080040000000000000000000) :=
(br 168
(k 5 9 0x6a4b08b09220b92369089789f28c57c4396252d2b08a97d2aa48a6a24646d3d)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x10000041002000c014000000000000000000000000, 0xc030000024d28b0480080040000000000000000000) :=
(br 134
(k 0 0 0x0)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc830106064d28b0480080040000000000000000000) :=
(br 155
(k 5 10 0x2da54d512664d4b18959634542845dcafa4227ea8a461164bc5b52b2c25c89095f2c216b14a4fd3d5dc57)
(k 5 7 0x8b15e154aa96309f15e16327c4bc7b4ac2c6a884fa2a5948913f22cb9))

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc030106064d28b0480080040000000000000000000) :=
(br 163
(k 4 8 0x8a9352c24bc9e89f8c18872565bc5e8a7454b9)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc030006064d28b0480080040000000000000000000) :=
(br 148
(k 4 6 0x9085727c16d67d210fa51c6d)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc030004064d28b0480080040000000000000000000) :=
(br 141
(k 1 1 0x147)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc030004024d28b0480080040000000000000000000) :=
(br 134
(k 4 9 0x5b4ad9225e8872be26cd4929)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0xc030000024d28b0480080040000000000000000000) :=
(br 142
closed0_37
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0x4030000024d28b0480080040000000000000000000) :=
(br 167
closed0_32
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x10000001002000c014000000000000000000000000, 0x4030000024d28b0480080000000000000000000000) :=
(br 78
(k 4 13 0x3a43388727c958af4549789527a434b48a5)
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x10000007090000024d28b0480080040040000000000000000) :=
(br 141
(k 3 6 0x2fa5e9872c684935)
(k 5 12 0x2de16314a684b09992f64f8bd28e95a121b2554b0844c6b9092a6b69551b4424234d95ed21))

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x10000007090000024d28b0480080000040000000000000000) :=
(br 78
(k 1 1 0x109)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x10000005090000024d28b0480080000040000000000000000) :=
(br 165
(k 3 5 0x9094725627509)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x10000005010000024d28b0480080000040000000000000000) :=
(br 159
(k 4 11 0x4bc5e8831466c93e4acb186ca8e48509)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x5010000024d28b0480080000040000000000000000) :=
(br 192
(k 5 8 0x6c9091b45289d06d13a4f82f495a124d547153242089484848da2753b)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x5000000024d28b0480080000040000000000000000) :=
(br 156
(k 4 10 0x4ac2a68496d2e2274a792124644c9f)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x401001002000c014000000000000000000000000, 0x5000000024d28b0480080000000000000000000000) :=
(br 66
(k 4 8 0xcf8af13f24254cbd23609f2364ed5b22ca389b)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0xc00001002000c014000000000000000000000000, 0xd800900024d28b0480080000000000000000000000) :=
(br 145
(k 5 8 0x14658c13e2f5372e64989b96f1b22544e86c94a1a513)
(k 5 11 0x29c5797a48426c8513a1136246c8424651b76246c9265acb189d2e62e21944e9732de454c293354c9f))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0xc00001002000c014000000000000000000000000, 0xd000900024d28b0480080000000000000000000000) :=
(br 163
(k 2 2 0x91963)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0xc00001002000c014000000000000000000000000, 0xd000100024d28b0480080000000000000000000000) :=
(br 151
(k 5 9 0x4986f2f227c9585e44faa6c2a1209d2ae8990954444d39)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0xc00001002000c014000000000000000000000000, 0x5000100024d28b0480080000000000000000000000) :=
(br 167
(k 5 10 0x13312123e46c4c9331ae49835d1b26e0579a923635d75485892a227523)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x10000400001002000c014000000000000000000000000, 0x5080100024d28b0480080040000000000000000000) :=
(br 183
(k 4 10 0x10910923a246544cf8d9212b6987484a391b)
(k 5 12 0x10e13cd909193b302474ab9534844854b0d90ce9981ae4f93b484a9aa29b842490aa64d51b))

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x400021002000c014000000000000000000000000, 0x1005880300024d28b0480080040000000000000000000) :=
(br 154
(k 3 5 0x35d7523a97915)
(k 5 10 0xcb22a2122bc429265bc47cbb96322a5391d3021ae29c91aa20af0a12f49ca9e474878a724635d21))

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x400021002000c014000000000000000000000000, 0x1005880100024d28b0480080040000000000000000000) :=
(br 149
(k 2 2 0x54d09)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x400021002000c014000000000000000000000000, 0x1005080100024d28b0480080040000000000000000000) :=
(br 163
(k 4 8 0x11d25610925421cbd54c19d63246176a7939)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x480001002000c014000080000000000000000000, 0x1015884102024d28b0480080040200008000000000000) :=
(br 87
(k 5 8 0x1b224690848484933146505854ac25654ca5b123653b)
(k 5 8 0x1255d4b7a422be5bc9797a2a64c85e8908a3302214734ec48513))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x480001002000c014000080000000000000000000, 0x1005884102024d28b0480080040200008000000000000) :=
(br 168
(k 5 9 0x2f23a46c8711132a6364af12b27259c5e92f093242194c0913132a98979214ed09)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x480001002000c014000080000000000000000000, 0x1005884102024d28b0480080040000008000000000000) :=
(br 69
(k 5 11 0x528d948c5c4a595544c35ca32a690823ac48d71b21288e9151b235cb190f2724256f4ac54c99)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x480001002000c014000080000000000000000000, 0x1005884102024d28b0480080040000000000000000000) :=
(br 51
(k 4 6 0x8e95b07a3645782262946524d3b)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x480001002000c014000080000000000000000000, 0x1005880102024d28b0480080040000000000000000000) :=
(br 154
(k 5 10 0x1ae4749095321e4bc14a6c86d1460da32a7652c4ec909530e243c6caa20ae19513)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x480001002000c014000000000000000000000000, 0x1005880302024d28b04800800c0000000000000000000) :=
(br 154
(k 4 9 0x8b15e09348417a254898a32a2498e69d92f)
(k 5 10 0x15e499b20bb44c5784594a3646b8528578a52f429c3b86329e544b38e69d86c83554d21))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x480001002000c014000000000000000000000000, 0x1005880102024d28b04800800c0000000000000000000) :=
(br 149
(k 5 12 0x4bc2764741fb1235c3b8bd0d6398a98ae1ae6c855ca8a764256f)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x480001002000c014000000000000000000000000, 0x1005880102024d28b0480080040000000000000000000) :=
(br 79
closed0_65
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x480001002000c014000000000000000000000000, 0x1005080102024d28b0480080040000000000000000000) :=
(br 163
(k 4 8 0x4246b92b12b1b2424b786719491939)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x400001002000d014000000000000000000000000, 0x201005088102024d28b0480080040000000000000000000) :=
(br 157
(k 4 9 0x1a43692522c4889929c89907)
(k 5 13 0x58d854ac91915272af9571512de8793305d88742489a5e0579ae49a6a1234849a9132664bd4f))

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x400001002000c014000000000000000000000000, 0x201005088102024d28b0480080040000000000000000000) :=
(br 108
closed0_70
(k 4 9 0x2762769084545da5644c5793961449885))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x400001002000c014000000000000000000000000, 0x1005088102024d28b0480080040000000000000000000) :=
(br 185
(k 5 11 0x12b0cb14e5e8c296f22635c9c957024a1e554a706153b29c6b8bb4ac44d2322c22665d5f2ce55d51)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x400001002000c014000000000000000000000000, 0x1005080102024d28b0480080040000000000000000000) :=
(br 155
closed0_69
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x400001002000c014000000000000000000000000, 0x1005080100024d28b0480080040000000000000000000) :=
(br 141
closed0_60
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x401002001002000c014000000000000000000000000, 0x5040040024d28b0480080040040000000000000000) :=
(br 186
(k 4 7 0x9b8bd15f5448d88491b51c51cb792f60c2e53b)
(k 5 10 0x9da6e5f4b1aa254c8f91b084a36a382550928e4fc8d8af25e4ec6d))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x401002001002000c014000000000000000000000000, 0x5040040024d28b0480080040000000000000000000) :=
(br 66
(k 4 5 0x1762f48d89095e2362e425)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x401002001002000c014000000000000000000000000, 0x5040040024d28b0480080000000000000000000000) :=
(br 78
(k 2 3 0x5bc9d935)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x1025044240024d28b0480080040000000000000000000) :=
(br 159
(k 5 14 0x2366b889a5e604af9472de4244f85d8a32721143689b2e4b18848d7172a785cafa25e2f53b)
(k 5 11 0x2262e53717b0e62e44f8bd1511b246d4f0bda6eab90748c8f8ad85ca9e1b43b8952ea46d2f))

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x1005044240024d28b0480080040000000000000000000) :=
(br 169
(k 5 9 0x1090856d41689f2461ae2424551b2f40e62e48a97a24227d5f4fc9d901)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x5044240024d28b0480080040000000000000000000) :=
(br 176
(k 2 2 0x4bd3f)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x5044240024d28b0480080000000000000000000000) :=
(br 78
(k 1 1 0x13b)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x5040240024d28b0480080000000000000000000000) :=
(br 154
(k 3 7 0x25e4854f13a58c6b91d)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x401000001002000c014000000000000000000000000, 0x5040040024d28b0480080000000000000000000000) :=
(br 149
closed0_77
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x1000001002000c014010000000000000000000000, 0x4045060040024d28b0480080000000401000000000000) :=
(br 69
(k 4 6 0x48422a4fd5f27c4ad4704892b47523)
(k 5 10 0xb191323a9b98b2de584544398c603687b244b92024381cc912261b495))

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x1000001002000c014010000000000000000000000, 0x4045060040024d28b0480080000000001000000000000) :=
(br 58
(k 0 0 0x0)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x1000001002000c014010000000000000000000000, 0x4045040040024d28b0480080000000001000000000000) :=
(br 157
(k 4 9 0x1723126145c8aa8a86d484b692b)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x1000001002000c014010000000000000000000000, 0x4045040040024d28b0480080000000000000000000000) :=
(br 48
(k 2 3 0x47495935)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x101000001002000c014000000000000000000000000, 0x44045040040024d28b0480090000000000000000000000) :=
(br 154
(k 5 12 0x9b91513a53cccabe4f89b953236a388d97d3066a52f24447c8d9790c28e8d9)
(k 5 15 0x4fd4f2b69190730247ca396321254c2e49ba7646c53c959792028e89d))

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x101000001002000c014000000000000000000000000, 0x4045040040024d28b0480090000000000000000000000) :=
(br 182
(k 2 3 0x17a634b9)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x1040001002000c014000000000000000000000000, 0x4055040044024d29b0480090000000000000000000000) :=
(br 163
(k 4 8 0xce4bc2364593f09caea1d893202434d7)
(k 5 8 0x4848a8612364e4b186c890aea27454d391532426ba262b64549591f20211f22a499014fd4f))

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x1040001002000c014000000000000000000000000, 0x4055040040024d29b0480090000000000000000000000) :=
(br 142
(k 3 5 0x1371725f48d861)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4040550c4240024d29b1480090040040000000000000000) :=
(br 169
(k 4 8 0x8a90d23611d22a4ed8d2da425210849214754b)
(k 5 12 0x4cd1d29e44c4c88e91b14f11646c91ab647c8a86b88b6044553b484b1909))

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x404055044240024d29b1480090040040000000000000000) :=
(br 159
(k 5 12 0x6155f27258ca789917a6549197d0bb97957c919472c653ca991b2fa8a909)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x404055044240024d29b1480090040000000000000000000) :=
(br 66
(k 5 13 0x9b91b4844fc276af97321251c919832a6c299120246d15)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x404055044240024d29b1480090000000000000000000000) :=
(br 78
(k 2 2 0x53d0d)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x404055044040024d29b1480090000000000000000000000) :=
(br 149
(k 3 5 0xb791f2428e939)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x404055044040024d29b0480090000000000000000000000) :=
(br 108
(k 4 8 0x9da424fca79092469b91b)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4055044040024d29b0480090000000000000000000000) :=
(br 186
(k 4 7 0x9992328e1532469091b53c9d909)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4055040040024d29b0480090000000000000000000000) :=
(br 154
closed0_91
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4055040040024d28b0480090000000000000000000000) :=
(br 116
(k 2 3 0x4ec9f975)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4045040040024d28b0480090000000000000000000000) :=
(br 168
closed0_89
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x4045040040024d28b0480080000000000000000000000) :=
(br 88
closed0_87
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x1000001002000c014000000000000000000000000, 0x45040040024d28b0480080000000000000000000000) :=
(br 178
(k 3 4 0x14f364a890d)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x400100001002000c014000000000000000000000000, 0xd164000024d28b0480080000000000000000000000) :=
(br 169
(k 4 8 0x848b125e4548989789f7042c48992f27ec2921)
(k 5 13 0x264afa6e2749510e594589212261132552f109206226908b392325e44c9092a2749f084abe4bd3f))

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x400100001002000c014000000000000000000000000, 0xd144000024d28b0480080000000000000000000000) :=
(br 157
(k 4 7 0x849531b2116948948da2564a89d)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x400100001002000c014000000000000000000000000, 0xd140000024d28b0480080000000000000000000000) :=
(br 154
(k 4 5 0x24246c8984ac818954ec9d)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x400100001002000c014000000000000000000000000, 0x5140000024d28b0480080000000000000000000000) :=
(br 167
(k 5 10 0x48909236364b593b4ac13ea992f23e17660cc896f23e46c8b4844a45c8b113a9a93f)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x100001002000c014000040000000000000000000, 0x4045140000034d28b0480080000000000000000000000) :=
(br 157
(k 4 10 0x2bd7112b10e14f2b654d6729644ca393e25535)
(k 5 12 0x4bc8a93e28c21c519352bc4a82b68698712a55c8726e40c94894aa648d13))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x100001002000c014000040000000000000000000, 0x4045140000024d28b0480080000000000000000000000) :=
(br 132
(k 0 0 0x0)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x100001002000c014000040000000000000000000, 0x45140000024d28b0480080000000000000000000000) :=
(br 178
(k 0 0 0x0)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x140001002000c014000080000000000000000000, 0x4055160004024d28b0480088040000000000000000000) :=
(br 108
(k 1 1 0x13f)
(k 5 13 0xfa19cb19331465c49faea27e6b8a52262561f48a8a726419c978a327e242454978932da6b9131474346d))

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x140001002000c014000080000000000000000000, 0x4055160000024d28b0480088040000000000000000000) :=
(br 142
(k 0 0 0x0)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x140001002000c014000080000000000000000000, 0x4055140000024d28b0480088040000000000000000000) :=
(br 157
(k 4 7 0x3393314a1722946c8a728e4584cc36972364a3)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x140001002000c014000080000000000000000000, 0x4045140000024d28b0480088040000000000000000000) :=
(br 168
(k 3 6 0x11354d7507a66491)
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x140001002000c014000080000000000000000000, 0x4045140000024d28b0480080040000000000000000000) :=
(br 87
(k 4 11 0x6b87ea796310e47481abe0b1172a792b4ec83953)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x140001002000c014000000000000000000000000, 0x4045940000024d28b04800800c0000000000000000000) :=
(br 157
(k 5 9 0xd91461292e25b48f8d94842e4948d90fa9591614e2c495)
(k 5 8 0xaf21a4a54f17347446c2a6a792248419ca59575b440c909724752f))

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x140001002000c014000000000000000000000000, 0x4045140000024d28b04800800c0000000000000000000) :=
(br 163
(k 3 6 0x8d91d22a3649493b)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x140001002000c014000000000000000000000000, 0x4045140000024d28b0480080040000000000000000000) :=
(br 79
closed0_115
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x80100001002000c014000000000000000000000000, 0x40659e4200034d28b0480080040000000000000000000) :=
(br 151
(k 5 10 0x9b96726635c5283644f9292bc8d8a524c2264989913e21c94b0a23e8e951)
(k 5 10 0x1372665d44a89925221c03a5d4a88d94ccb990721e4987d))

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x80100001002000c014000000000000000000000000, 0x40459e4200034d28b0480080040000000000000000000) :=
(br 169
(k 4 6 0x4f88a9265bc1228690323a5787d)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x80100001002000c014000000000000000000000000, 0x40451e4200034d28b0480080040000000000000000000) :=
(br 163
(k 4 7 0x58a2a23a22c8d8bb142868d9)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x40451e4200034d28b0480080040000000000000000000) :=
(br 167
closed0_121
(k 5 9 0x23a44c9495b08e90d22cb1aae2265c49495f52c2be4751554443411b26e52c2525e2550d47547))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x40451c4200034d28b0480080040000000000000000000) :=
(br 157
(k 4 8 0xb92d648d1505d48e95353d1522647d21)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x40451c4200024d28b0480080040000000000000000000) :=
(br 132
(k 3 5 0x11d12a52c8992f)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x40451c4000024d28b0480080040000000000000000000) :=
(br 149
(k 5 11 0x18317259c16729d3b30648d532421534ed5713b2be5b54f01292e42553c9f10e8687d)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x4045144000024d28b0480080040000000000000000000) :=
(br 159
(k 5 9 0x1622425c4a989523e9d94f08712a848c096f2fa5ac9496328e57d0d)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x4045140000024d28b0480080040000000000000000000) :=
(br 154
closed0_118
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x45140000024d28b0480080040000000000000000000) :=
(br 178
(k 3 4 0x3024acb6909)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x100001002000c014000000000000000000000000, 0x45140000024d28b0480080000000000000000000000) :=
(br 78
closed0_110
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x1002000c014010081000000000000000000, 0x5150002024d28b0480080004280000000000000000) :=
(br 157
(k 5 9 0x15115e0da1ae51c838891ec4d8a72e45443692106e29c73)
(k 4 6 0x359470f626c4948e89fa6a1b53713527e29463))

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x1002000c014010081000000000000000000, 0x5150002024d28b0480080004200000000000000000) :=
(br 67
(k 1 1 0x73)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x1002000c014010001000000000000000000, 0x5150002024d28b0480080004200000000000000000) :=
(br 79
closed0_131
(k 4 6 0xa89350cb925544455354dc54473))

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x1002000c014010001000000000000000000, 0x5150002024d28b0480080004000000000000000000) :=
(br 69
(k 5 12 0xa381f451c878a74ec8991d27c3a829d2148c4849a90e5c829c9f12648c73)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x1002000c014010001000000000000000000, 0x5150000024d28b0480080004000000000000000000) :=
(br 141
(k 2 3 0x22c6b887)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x101002000c014010000000000000000000000, 0x5150000024d28b0480080005000000000000000000) :=
(br 170
(k 4 7 0x12326a1291123691d14a1249f)
(k 5 8 0x8a8a71364ec46c930af22a1422a8a524a4749f03ba6a2762a92523a1841724751548c8b))

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x1002000c014010000000000000000000000, 0x5150000024d28b0480080005000000000000000000) :=
(br 144
closed0_135
(k 5 14 0x1163022344388b28e54c8d8b90d29a89d8871841c412627c654592258523a2a925027d854ad55))

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x1002000c014010000000000000000000000, 0x5150000024d28b0480080004000000000000000000) :=
(br 72
closed0_134
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x1002000c014010000000000000000000000, 0x5150000024d28b0480080000000000000000000000) :=
(br 74
(k 4 7 0x2be21c4844d9161b49aa2a24627c4389986b4ec91)
closed0_137)

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x80001002000c014000004000200000000000000, 0x4005150022064d28b0480090040000000000000000000) :=
(br 151
(k 3 6 0x8993524243c8e909)
(k 5 11 0x11523a17a4cc9a91313629c5291d0aa9352f44caa64f84492b14a12628c4889f29d3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x80001002000c014000004000200000000000000, 0x4005150002064d28b0480090040000000000000000000) :=
(br 145
(k 5 11 0x2122447492109f1164eca98992061ae5391d14a4fd55)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x80001002000c014000004000200000000000000, 0x5150002064d28b0480090040000000000000000000) :=
(br 178
(k 0 0 0x0)
closed0_140)

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x80001002000c014000004000000000000000000, 0x5150002064d28b0480090040000200000000000000) :=
(br 79
(k 4 7 0xc9a9eaa8519ae4744c913)
(k 5 11 0x544848a717623a2148a9511ae2249305191524235c8e88b1094fc89aaa59523))

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x80001002000c014000004000000000000000000, 0x5150002064d28b0480090040000000000000000000) :=
(br 57
closed0_141
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x1002000c014000004000000000000000000, 0x5150002064d28b0480090040000000000000000000) :=
(br 155
closed0_143
(k 5 10 0x7f1161b4d723a455350ba955484849154fc99859c9087729c4d8999222153b))

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x1002000c014000004000000000000000000, 0x5150000064d28b0480090040000000000000000000) :=
(br 141
(k 5 8 0x4849a89a9422646b81cc8726a58ca70d92241262945da5e21c9b)
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x1002000c014000004000000000000000000, 0x5150000064d28b0480090000000000000000000000) :=
(br 78
(k 4 7 0x21d352124ad5122a10e424a7)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x1002000c014000004000000000000000000, 0x5150000024d28b0480090000000000000000000000) :=
(br 134
(k 4 7 0xbd12b14614689aea1b44e89f)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x100000041002000c014000000000000000000000000, 0x25150000024d28b0480090004000000000000000000) :=
(br 141
(k 4 6 0x25615e256539134bc91933)
(k 5 10 0x2aa44c929151471ae21c8aa5629c5b4a592f16d5bc53c9dac2909990b0a4299935))

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x100000041002000c014000000000000000000000000, 0x5150000024d28b0480090004000000000000000000) :=
(br 169
(k 4 6 0x12526a256908399012764389a89b44c4ec5d)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x100200001002000c014000000000000000000000000, 0x25154804024d28b0480090004000000000000000000) :=
(br 170
(k 5 8 0x12b14e3a48983a52b23e5c860c74a5652c8991f2743a529)
(k 5 9 0x60c7484f8a717a0b484a520bd4ac4a4818bd484b91572529f840c53a564fc9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x100200001002000c014000000000000000000000000, 0x25150804024d28b0480090004000000000000000000) :=
(br 154
(k 5 10 0x16123e6d444c8a91f1d25553724460c4990122652c9d113256948d9)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x100200001002000c014000000000000000000000000, 0x25150004024d28b0480090004000000000000000000) :=
(br 151
(k 3 4 0x17a6149f929)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x100200001002000c014000000000000000000000000, 0x5150004024d28b0480090004000000000000000000) :=
(br 169
(k 4 8 0x27e27c818bd0872262f43089d1b22bd35)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x108000001002000c014000000000000000000000000, 0x7170004024d29b0480090004000000000000000000) :=
(br 167
(k 5 14 0x9a9671064cc8493e60c2f8872e44d8cf9332126b9462664252f)
(k 5 7 0x978959670ca5b4bd0831260912124f94626e4a48d96d4bc24c4f93540cd7))

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x108000001002000c014000000000000000000000000, 0x5170004024d29b0480090004000000000000000000) :=
(br 165
(k 3 5 0x12b2aa5b4b2903)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x108000001002000c014000000000000000000000000, 0x5170004024d28b0480090004000000000000000000) :=
(br 116
(k 2 3 0x2e64f8bd)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x100080201002000c014000000000000000000000000, 0x59f2004224d29b0480090004000000000000000000) :=
(br 167
(k 5 9 0x15e4245d8b9154af98323611b484ab8d91ae15e498578d70e24bcbc8b900555)
(k 5 12 0x1b22f4958194591b26b45e92b5d4cf81ccbbb2e5852f0b94845c4948aa9572a6958aa9126b963))

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x100080201002000c014000000000000000000000000, 0x59f2004224d28b0480090004000000000000000000) :=
(br 116
(k 2 2 0x518bd)
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x100080201002000c014000000000000000000000000, 0x59f2004024d28b0480090004000000000000000000) :=
(br 137
(k 1 1 0x14f)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x100000201002000c014000000000000000000000000, 0x59f2004024d28b0480090004000000000000000000) :=
(br 155
closed0_159
(k 2 2 0x4e91b))

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x100000201002000c014000000000000000000000000, 0x5972004024d28b0480090004000000000000000000) :=
(br 159
(k 5 10 0x12122a5d413a46d552ca494890ca4ac7481b2484b9ae25944dd135554f)
closed0_160)

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x100000201002000c014000000000000000000000000, 0x5970004024d28b0480090004000000000000000000) :=
(br 153
(k 1 1 0x12f)
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x180000001002000c014000000000000000000000000, 0x5970024024d28b0480090004000000000000000000) :=
(br 151
(k 5 12 0x31236407b126818d9154cf8d74842e51b13a05c87e488d913a9a909)
(k 5 11 0x13a3644849a844d2166c749632565953704f4ccc494b))

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x500000001002000c014000000000000000000000000, 0x4200d970024024d28b0480090004000000000000000000) :=
(br 165
(k 0 0 0x0)
(k 5 13 0x5bc5e921256364498b89b51b235c538b917a103424898023a53726a13f1b28989d2c226c9587726a9796b))

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x100008001002000c014000000000000000000000000, 0x4604d970024024d28b0480090004000000000000000000) :=
(br 154
(k 3 5 0x9b85ea264ac3b89d)
(k 5 11 0x2062525184dc7324c1cc94ac2848ee22489844c4392927c9b05d8a30f64a4cfa6e6949f8a59729589d))

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x100000001002000c014000080000000000000000000, 0x4606d970824024d28b0480090004000000000000000000) :=
(br 149
(k 3 7 0x40c5d92922a614b3887)
(k 5 11 0x1072c29293513a3649481ae40d254849a84da263a53712126aa590f0949ae4dd33))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x100000001002000c014000080000000000000000000, 0x4604d970824024d28b0480090004000000000000000000) :=
(br 169
(k 4 12 0x4dc114468d917a21c94a1244c998e90291b29a915)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x4604d970824024d28b0480090004000000000000000000) :=
(br 79
closed0_167
(k 4 7 0xbb4244dc94a7e4cc4e817a48a269a915))

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x4604d970024024d28b0480090004000000000000000000) :=
(br 151
closed0_165
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x4204d970024024d28b0480090004000000000000000000) :=
(br 178
(k 3 5 0x1090c24d4c292b)
closed0_169)

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x4200d970024024d28b0480090004000000000000000000) :=
(br 170
closed0_164
closed0_170)

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x200d970024024d28b0480090004000000000000000000) :=
(br 182
(k 0 0 0x0)
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0xd970024024d28b0480090004000000000000000000) :=
(br 177
(k 3 6 0x54c8984ea6a5548a8e9)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x5970024024d28b0480090004000000000000000000) :=
(br 167
closed0_163
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x5970004024d28b0480090004000000000000000000) :=
(br 145
closed0_162
closed0_174)

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x100000001002000c014000000000000000000000000, 0x5170004024d28b0480090004000000000000000000) :=
(br 163
closed0_156
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x400800001002000c014000000000000000000000000, 0x15154000024d28b0480090004000000000000000000) :=
(br 149
(k 4 10 0x1d221c28eb394b1d2484a793b27cb292f)
(k 5 10 0x5e85c9811d22748d87493b53c849534542464dc8a9b22e48f84fab64bd21))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x400200001002000c014000000000000000000000000, 0x151d4000024d28b0480090004000000000000000000) :=
(br 78
(k 4 8 0xaf13e5a5151724a4a58d9)
(k 5 14 0x5e9725b4a32d254d1523a58d032522e25a47484a4519374546c91f6143e92f4ac47497884972ab94b))

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x1f9f4000424d28b0480090004000000000000000000) :=
(br 149
(k 4 9 0xb7a4658cb39652a63a49791d)
(k 5 13 0x428af17224c898022c25bc89a464bc8fa4247420e5848fa4209f12644d2125e6c9891d2a989d))

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x1d9f4000424d28b0480090004000000000000000000) :=
(br 165
(k 3 5 0x4a5092269b92f)
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x159f4000424d28b0480090004000000000000000000) :=
(br 167
(k 5 10 0x13e64cb79694a52123640c2524744f89d5a4baa5e1294854b)
closed0_180)

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x159f4000024d28b0480090004000000000000000000) :=
(br 138
(k 5 9 0x1fc58c48444a462f4d71230d90be9097d1d22e48da9e036aea58d232d659d09)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x151f4000024d28b0480090004000000000000000000) :=
(br 163
(k 4 10 0x53c5ccb394b0a321c5d523236958958d954c7492f)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x151d4000024d28b0480090004000000000000000000) :=
(br 157
closed0_178
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x15154000024d28b0480090004000000000000000000) :=
(br 159
closed0_177
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x400000001002000c014000000000000000000000000, 0x15150000024d28b0480090004000000000000000000) :=
(br 154
(k 4 8 0xa793b226488899731b246c53a4228c44c9d)
closed0_185)

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x240001002000c014000000000000000000000000, 0x400055150000064d28b04800900c4000000000000000000) :=
(br 192
(k 4 7 0x28d372522e42bc6b8491721b229c911531f46d)
(k 5 9 0x37a2d64a45c93f454116ab94b23e0fa2952903d8da5c9531534fd21))

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x240001002000c014000000000000000000000000, 0x55150000064d28b04800900c4000000000000000000) :=
(br 186
(k 5 10 0x1152665cca39890d22b62948997924a1a4a38c496b07329e8a8f69b832cbc9151364589b95e4cd53)
closed0_187)

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x240001002000c014000000000000000000000000, 0x55150000064d28b0480090044000000000000000000) :=
(br 79
(k 5 10 0x4890f26654c6c85c93322a2c2294948d922c54caf4843654b13f266898b68d914a08b244468b9484a3)
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x40001002000c014000000000000000000000000, 0x55970000064d28b0480090044000000000000000000) :=
(br 167
(k 5 9 0x9fa4240c369150bd2bc266909632ea10e6c97308a929484b18148d94fc57aa64f85d4c391f4852f)
(k 5 11 0x2660af27c5c92f4848e9152c62e64bca984855325e26d132c64553f0a997a40c8e91555c4754b))

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x40001002000c014000000000000000000000000, 0x55170000064d28b0480090044000000000000000000) :=
(br 163
(k 4 6 0x11b13728c7489b9712a6a792908da5e40cd9)
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x40001002000c014000000000000000000000000, 0x55150000064d28b0480090044000000000000000000) :=
(br 157
closed0_189
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x40001002000c014000000000000000000000000, 0x55150000064d28b0480090004000000000000000000) :=
(br 78
(k 5 9 0x5793f27c4994b0a72064ac0af27c4389328d154ec97913)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x40001002000c014000000000000000000000000, 0x55150000024d28b0480090004000000000000000000) :=
(br 134
(k 5 11 0xab96d2452f14615e28c4ca2658ca589d02ecaf4bc8990310e4fd4f12f1465b547)
closed0_193)

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x1002000c014000001000000000000000000, 0x55154000424d28b0480090044000000000000000000) :=
(br 146
(k 5 12 0x2b651d0927e52c5c8a38a115ea99331372a617222c8185d99713f5c57535aada421214fcb18a54344391d)
(k 4 10 0x11b14f2a646c979ae47425e30ab64dc9d909))

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x1002000c014000001000000000000000000, 0x55154000424d28b0480090004000000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090045240040040000000000) :=
(br 144
(k 5 11 0x2946c9ae52c4ec9984ed5b0ae65499a6e4345ca4a2368e929)
(k 4 12 0xd280c2ba9a52521248e97ab08b92ca43525))

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090045040040040000000000) :=
(br 69
(k 5 10 0x90a4a24a594949b222630810e398a3584819711724753b035d2b27e5c4b290d49547)
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090045040040000000000000) :=
(br 42
(k 5 12 0x10d2062f4295331848ea424a46c87d011621c3a95e4750d24a28494a42448b9)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090045000040000000000000) :=
(br 66
(k 5 12 0x46c6640a2084358870c2848b90a9a662766355b4848eac292965)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090045000000000000000000) :=
(br 54
(k 4 13 0xbb92327c9f95325ea794b584af14e2e521)
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090005000000000000000000) :=
(br 78
(k 4 9 0x27e40d612ca51c2cae243525)
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000424d28b0480090004000000000000000000) :=
(br 72
closed0_196
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x55154000024d28b0480090004000000000000000000) :=
(br 138
(k 4 7 0x908d705a424a98bb95321c2f547)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x1002000c014000000000000000000000000, 0x24d28b0480080000000000000000000000) :=
(br 166
closed0_16
(br 164
(br 156
closed0_21
(br 157
closed0_26
closed0_45))
(br 158
(br 148
closed0_52
(br 159
closed0_56
(br 78
(k 4 5 0x2762548991b13b2462bd2b)
(br 176
closed0_57
closed0_74))))
(br 160
(br 146
(k 5 10 0x20e26c9b9612560b9484b48d944c4e8485531212e49589d4ec8e90d)
(br 170
closed0_83
closed0_103))
(br 156
(br 170
closed0_107
closed0_129)
(br 88
closed0_138
(br 74
closed0_147
(br 168
(br 142
closed0_149
(br 157
closed0_153
closed0_176))
(br 170
closed0_186
(br 154
closed0_194
closed0_204))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x40014001000002000c010080000000000000000000000, 0x224028124d20b0484000000000000000000000000) :=
(br 141
(k 5 10 0x4c48a90a0ca4549592f1de23a194bd20c3048091524c998e5)
(k 5 15 0x1d28a90123a5ec77a565dcaf94b0498852b2878831ee3e96718349c998e5))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x40014001000002000c010080000000000000000000000, 0x24028124d20b0484000000000000000000000000) :=
(br 161
(k 3 4 0x22a46caf8e5)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x40014001000002000c010080000000000000000000000, 0x24028124d20b0480000000000000000000000000) :=
(br 98
(k 2 2 0x4e8e5)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x40004001000002004c010080000000000000000000000, 0x1024028124da0b0484000000000000000000000000) :=
(br 63
(k 2 3 0x1a23a47d)
(k 5 15 0x1532365c5911725e4688578934c44e93d27228252c68a9a2565e49e8c0a3629e87a3a23a74927))

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x40004001000002004c010080000000000000000000000, 0x1024028124d20b0484000000000000000000000000) :=
(br 123
(k 0 0 0x0)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x40004001000012000c010080000040000000000000000, 0x1024028124d20f0484000000000000000000000000) :=
(br 172
(k 3 6 0x8791318e2644091d)
(k 5 14 0x2562b4578af94132231c8492b13643ca99a221e4f55d0c747426c758a107a144549022562845d))

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x40004001000012000c010080000000000000000000000, 0x1024028124d20f0484000000000000000000000000) :=
(br 66
closed1_5
(k 1 1 0x93))

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1012740a81a5d20f0484000000000000000000000000) :=
(br 142
(k 2 2 0x5ad15)
(k 5 13 0xa25087110e22c4d8a3126234408b90f70a996d32253c21c8144d5f2ee1ee5f4bc9412b65b498ad68a8a9))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1010740a81a5d20f0484000000000000000000000000) :=
(br 161
(k 5 11 0x5c8438a3172c889315313e21d151094742149b04c52b1de24d090ab454af0bba2a998a9)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1010640a81a5d20f0484000000000000000000000000) :=
(br 156
(k 3 4 0x15f45497909)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1010640281a5d20f0484000000000000000000000000) :=
(br 147
(k 4 6 0xad8d89435acaf89996b57515)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x101064028125d20f0484000000000000000000000000) :=
(br 135
(k 3 5 0x89889a2a194a591d)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1064028125d20f0484000000000000000000000000) :=
(br 172
(k 0 0 0x0)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x40004001000002000c110080000000000000000000000, 0x1024028125d20f0484000000000000000000000000) :=
(br 158
(k 0 0 0x0)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x40004003000002000c010080000000000000000000000, 0x100401024028125d20f0584000000000000000000000000) :=
(br 135
(k 3 5 0xbb22a3a4cc933)
(k 5 13 0x236455670c89ee3bc8496d0ca5e9311522369e82a551332304b69312b22129ead605e93128c4ea12978e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x100401024228125d20f0584000000000000000000000000) :=
(br 169
(k 5 9 0x8a8c71520da5649e87497a2a58109e92f1d25ea6223a31d910b690f44ca188a9ee3a551)
(k 5 9 0x1992b652c9990a3a417a1028e8b91364f4851d211d0da08921cbd454748a931d67))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x100401024028125d20f0584000000000000000000000000) :=
(br 149
closed1_14
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x401024028125d20f0584000000000000000000000000) :=
(br 184
(k 4 8 0x8789326646c9caa65dd15)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x1024028125d20f0584000000000000000000000000) :=
(br 174
(k 5 10 0x10922ace82bc609d242497a62057b2e2f51508aa6242a9e22aad828460a129e927)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x1024028125d20f0484000000000000000000000000) :=
(br 104
closed1_13
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x1024028124d20f0484000000000000000000000000) :=
(br 128
closed1_6
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x1024028124d20b0484000000000000000000000000) :=
(br 114
closed1_4
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x40004001000002000c010080000000000000000000000, 0x1024028124d20b0480000000000000000000000000) :=
(br 98
(k 5 16 0x274143256849ca5347489d236172394815443695d0d8a12b8844d095043223695d28421501)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x2042406c1a4d20b0484000000000000000000000000) :=
(br 138
(k 4 7 0x15a344898c733e46c2e2958e51263455f)
(k 5 13 0x11b2863bc6392712f23649cc69432c644c758a311606d274c71d509))

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x42406c1a4d20b0484000000000000000000000000) :=
(br 169
(k 5 14 0x15e25e13a2ec758c118e284ef1d47b87ba2a194748ac8e92b446d5d)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x42406c124d20b0484000000000000000000000000) :=
(br 135
(k 3 7 0x4549989324e35c3e865)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x42006c124d20b0484000000000000000000000000) :=
(br 154
(k 4 8 0x12b15a46c879132ce3dd15)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x42006c124d20b0480000000000000000000000000) :=
(br 98
(k 4 10 0x1267295d27a2ba5089d08d1262854142458935)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x42002c124d20b0480000000000000000000000000) :=
(br 146
(k 4 7 0x59d091724dc1525c50957c9a915)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x40000101000002000c010080000000000000000000000, 0x420028124d20b0480000000000000000000000000) :=
(br 142
(k 5 13 0xcb985454779092a62b48d8c524a22a0ef59c878791945595309e9ca8d86b9152b42c4c524a498c7)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x40000041004002000c010080000000000000000000000, 0x52043006a165d20b0480001000000000000000000000) :=
(br 161
(k 5 10 0x17f2c6344989371ca3dc58d2b2ce0ad17a9996b2264c54f)
(k 5 12 0x43d4f2564c4358932662c69b96d102326544989492c656d7704c4b68b930a51863226a794912656d6b))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x40000041004002000c010080000000000000000000000, 0x42043006a165d20b0480001000000000000000000000) :=
(br 172
(k 3 6 0x2f4638e52923a56b)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x40000041004002000c010080000000000000000000000, 0x40043006a165d20b0480001000000000000000000000) :=
(br 169
(k 4 9 0x8990f2c653c578ac8e91ee59ca795b5aca1933)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x40043006a165d20b0480001000000000000000000000) :=
(br 138
closed1_32
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x40043006a125d20b0480001000000000000000000000) :=
(br 134
(k 3 3 0x33a1a22e499)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x400430068125d20b0480001000000000000000000000) :=
(br 141
(k 3 4 0xeb57c93949)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x400430068125d20b0480000000000000000000000000) :=
(br 84
(k 2 3 0x21e98959)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x400430028125d20b0480000000000000000000000000) :=
(br 146
(k 0 0 0x0)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x430028125d20b0480000000000000000000000000) :=
(br 174
(k 4 9 0x1725657f2361d6565532b62622e4aca9e8a925)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x40000041000002000c010080000000000000000000000, 0x430028124d20b0480000000000000000000000000) :=
(br 128
(k 0 0 0x0)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x40110001000002000c010080000000000000000000000, 0x20000434028125d20b0480000000000000000000000000) :=
(br 141
(k 4 8 0xbd18e17b4ac5894f2a4be94307b8b157d15)
(k 5 8 0x26e59c8e8f724e1a254cc292b50c9284c53323a35c8a8bf8d758c2968e8e954d0f))

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x40110001000002000c010080000000000000000000000, 0x434028125d20b0480000000000000000000000000) :=
(br 181
(k 5 10 0x12b2961364acb1a3635c5c9151ee1d2394c192f21ea7943)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x40010001004002000c010080000000000000000000000, 0x2041043402a125d20b0480000000000000000000000000) :=
(br 161
(k 4 8 0x2c6344b78e930a3dc306958f72ceaf953)
(k 5 10 0x16d53c2849b1a229e4ccd48d12a69886b15f2f6474a98e92629b8af96f26695925))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x40010001004002000c010080000000000000000000000, 0x41043402a125d20b0480000000000000000000000000) :=
(br 181
(k 4 9 0x43cac83a5372b2694a18f758cb394f)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x40010001004002000c010080000000000000000000000, 0x410434028125d20b0480000000000000000000000000) :=
(br 141
(k 4 6 0x23a4c45892b16729ea996b)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x40010001000002000c010080000000000000000000000, 0x410434028125d20b0480000000000000000000000000) :=
(br 138
closed1_44
(k 5 11 0x2749389895910e5050d1ee2e4304438b913652c9e8a9ac250c58a3626649caf))

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x40010001000002000c010080000000000000000000000, 0x10434028125d20b0480000000000000000000000000) :=
(br 174
(k 5 15 0x588d128246ccc92518256499a2a0eb4c46b8e543cd28aca4e2a42bc6b8938f74c45c8a12825650d)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x40010001000002000c010080000000000000000000000, 0x434028125d20b0480000000000000000000000000) :=
(br 168
closed1_41
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x40010001000002000c010080000000000000000000000, 0x434028124d20b0480000000000000000000000000) :=
(br 128
(k 3 4 0x15f46c878c5)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x40000001400002000c010080040000000000000000000, 0x1434028124d20b0480000000000000000000000000) :=
(br 152
(k 4 9 0x77a5e50d091d245457ca99614cc588ad)
(k 5 10 0x16712644c5454d2364f431c7793d50d091d21422b48d863116214b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x40000001400002000c010080000040000000000000000, 0x401434028124d20b0480000040000000000000000000) :=
(br 64
(k 4 8 0x23a4d8a90be212508b90ef126608c5)
(k 5 9 0x18e1945c91b11b1de558ad28225e3bd310311822ac3f8958bd2621dc49a1231ca9))

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x40000001400002000c010080000000000000000000000, 0x401434028124d20b0480000040000000000000000000) :=
(br 66
closed1_50
(k 5 9 0xb084991327a8494105595230423a4c484ad2868c7634748a093121e3044cd5913142515))

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x40000001400002000c010080000000000000000000000, 0x1434028124d20b0480000040000000000000000000) :=
(br 174
(k 5 10 0x5348d9714247488aab22124553108531c4f4a91092965650d)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x40000001400002000c010080000000000000000000000, 0x1434028124d20b0480000000000000000000000000) :=
(br 78
closed1_49
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x104014340e8324d20b0484000000000004000000000000) :=
(br 165
(k 4 9 0x12b2a621e7787292b2a62b4aaa3a3a49b8d7)
(k 5 12 0x15314658d0f021cbd10a508d713621e24c4d8d714253884824c9b16250ce547480a362127b8e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x10401434068324d20b0484000000000004000000000000) :=
(br 147
(k 3 5 0x26c57820d1b15ab390f)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x10401434068124d20b0484000000000004000000000000) :=
(br 137
(k 3 6 0x3dca792f10aa9927)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x10401434068124d20b0484000000000000000000000000) :=
(br 50
(k 0 0 0x0)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x401434068124d20b0484000000000000000000000000) :=
(br 180
(k 5 12 0x60871332394a094d1a26145084bca59ca1949590947480971)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x401434068124d20b0480000000000000000000000000) :=
(br 98
(k 4 6 0x11b21e49d611b42c474857136274e5)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x40000401000002000c010080000000000000000000000, 0x1434068124d20b0480000000000000000000000000) :=
(br 174
(k 5 7 0x13a284638288b5a625042f4c121411b214a91a2808e9)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x40202001000002000c010080000000000000000000000, 0x147c068124d20b0480000000000000000000000000) :=
(br 168
(k 2 3 0x212b48e9)
(k 5 13 0xf70e521a5bc4acaf94f1092f4f70a79eedb8ef193565692f65fc425670e510a0b629c8118a3bd2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x40202001000002000c010080000000000000000000000, 0x1474068124d20b0480000000000000000000000000) :=
(br 155
(k 2 2 0x988e9)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x40200021000002000c010080000000000000000000000, 0x1367c068124d20b0480000000000000000000000000) :=
(br 179
(k 4 8 0x4348a8588e925e22ab68ef474ac8d7)
(k 5 12 0x3a446c9790f6dc6b872a1a1de2e415eaf92f1025543a8b914f5750d1d27b959))

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x1767e068124d20b0480000000000000000000000000) :=
(br 135
(k 0 0 0x0)
(k 5 14 0x1ee2f51b1d243484861c24d9365c57cbb18a3dc0b11ca4997930a44d1d1ae4051b1d608518a84aba9796d))

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x1367e068124d20b0480000000000000000000000000) :=
(br 166
(k 5 12 0x39484a9e4ac87ad2574bd8b4a2662cb6897829e97a124ac808c746d31)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x1367c068124d20b0480000000000000000000000000) :=
(br 153
closed1_63
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x367c068124d20b0480000000000000000000000000) :=
(br 168
(k 5 12 0x23644d312da59c878304b399146c8790918a8e8e9095a6243ce52ba2be46d15)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x3674068124d20b0480000000000000000000000000) :=
(br 155
(k 5 13 0x2ce3a4ac90d2262d243cac8e55ac7794d0879d2ae9610c730659c879592c253499aa223a97901)
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x1674068124d20b0480000000000000000000000000) :=
(br 165
(k 5 15 0xe5425614342be3188305b46c578ad2ba3bc4bcf74ac4353313359c21e8ea6e3a454513)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x40200001000002000c010080000000000000000000000, 0x1474068124d20b0480000000000000000000000000) :=
(br 161
closed1_62
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x40000003000002000c010080000040000000000000000, 0x4254760681a5d20b0480000000000000000000000000) :=
(br 65
(k 4 8 0x25e0fe25e28cbb262849150c122a3c8f7)
(k 5 9 0x17b50c7582752f1ee4c4aa8508770d63f8ab04c54f2ce4dd6b454a3))

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x40000003000002000c010080000040000000000000000, 0x425476068125d20b0480000000000000000000000000) :=
(br 135
(k 0 0 0x0)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x40000003000002000c010080000040000000000000000, 0x425474068125d20b0480000000000000000000000000) :=
(br 153
(k 0 0 0x0)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x40000003000002000c010080000040000000000000000, 0x421474068125d20b0480000000000000000000000000) :=
(br 166
(k 1 1 0x12f)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x421474a68125d20b0580000000000000000000000000) :=
(br 84
(k 3 4 0x3e8ad18e0fa28509)
(k 5 11 0xfe544b90b915e1ac4387726246c7b9ca09ba2a46ca79311ee728ef2268e853ca59de43d09))

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x421474268125d20b0580000000000000000000000000) :=
(br 151
(k 4 9 0x2128e859c848a30ee2bd4f21e21ce5)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x421474268125d20b0480000000000000000000000000) :=
(br 104
(k 4 7 0xb387b1362b49889787f21e848a9)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x421474068125d20b0480000000000000000000000000) :=
(br 149
closed1_74
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x421474068124d20b0480000000000000000000000000) :=
(br 128
(k 4 8 0x50d1b2a4ac94d4ac68955)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x40000001000002000c010080000040000000000000000, 0x21474068124d20b0480000000000000000000000000) :=
(br 174
(k 5 13 0x72a4e4acac96b4c4b393721e60c565332961312a2a79671825044c4a089b0945e47912b5652f)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x40000001000002000c014080000000000000000000000, 0x21474068124d20b0480000000040000000000000000) :=
(br 78
(k 4 7 0x5c9614348985086d28284872a3621239499)
(k 5 8 0x5445889b4745c8af2b207123415c9317a4041b44c94210624c508b957509))

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x40000001000002000c010080002000000000000000000, 0x2147e06a1a4d20b0484000000040000000000000000) :=
(br 137
(k 4 12 0x435690a19514544e8bd29635c979462a4778eb)
(k 5 12 0x8e8778bd0da59c688712ba30430ea587114f2ce50c990af534e542474901))

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x40000001000002000c010080002000000000000000000, 0x2147c06a1a4d20b0484000000040000000000000000) :=
(br 153
(k 5 9 0x22a3050d1de21a544ae8eb2a4454868991121d4d11ca22a1d4558af2261944549d26c0f24c4e50ca44c7d)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x40000001000002000c010080002000000000000000000, 0x2147406a1a4d20b0484000000040000000000000000) :=
(br 155
(k 4 7 0x1d50d13109b344ae8e9454758ef)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x40000001000002000c010080002000000000000000000, 0x2147406a124d20b0484000000040000000000000000) :=
(br 135
(k 5 13 0x14b13a4542744b06e534d70fa3042965752f42453cad9ca0654bc8710d2123048a8999ca4bc9b)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x40000001000002000c010080002000000000000000000, 0x21474068124d20b0484000000040000000000000000) :=
(br 141
(k 5 8 0xbd4249983c85d89d2624d8a739453cad983266ae901)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x40000001000002000c010080000000800000000000000, 0x21474068524d20b0484000102040000000000000000) :=
(br 94
(k 5 9 0x10644c8688b13e3443a8424938751064343290e53889)
(k 5 13 0x3d93a235090ca344548c12c64747288487515a2248304e8a913230444a1a3a533))

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x40000001000002000c010080000000800000000000000, 0x21474068524d20b0484000002040000000000000000) :=
(br 80
(k 2 3 0x304998e9)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x40000001000002000c010080000000800000000000000, 0x21474068124d20b0484000002040000000000000000) :=
(br 138
(k 4 6 0x1ae4dc6087f13756c35c63)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x40001001004002000c010080000000000000000000000, 0x20021474068124d20b0484010002040800000000000000) :=
(br 175
(k 4 11 0x93ace3dc8491b2ba43499931226142394d1)
(k 5 9 0x2feb38a31ee26439446cce8ad2bc5097215e3945ea62236848c1))

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x40001001004002000c010080000000000000000000000, 0x21474068124d20b0484010002040800000000000000) :=
(br 181
(k 4 9 0xd11ca2bd672365748682e8ad2ba9b931)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x40001001004002000c010080000000000000000000000, 0x21474068124d20b0484000002040800000000000000) :=
(br 88
(k 2 2 0x688a1)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x40001001000002000c010080000000000000000000000, 0x21474068124d20b0484000002040800000000000000) :=
(br 138
closed1_92
(k 5 16 0x44c6084e850c9d39454a122ba4250101569593129c579ca44c7b90d0da574aa8892f42ba4ad09202508e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x40000001004002000c010080100000000000000000000, 0x21574068125d20b0484001002040800000000000000) :=
(br 155
(k 3 5 0x16d2863045c931)
(k 5 12 0x2c48d91310d0921823a4408ad1721b48d0f72563a49f16215a21c4c9a2a182c55f1d21623a54318256533))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x40000001000002000c010080100000000000000000000, 0x21574068125d20b0484001002040800000000000000) :=
(br 138
closed1_94
(k 3 5 0xa690d13a848e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x40000001000002000c010080100000000000000000000, 0x21574068125d20b0484000002040800000000000000) :=
(br 84
(k 0 0 0x0)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x2757e06a125d20b0484000102040800000000000000) :=
(br 147
(k 3 6 0x5753115a394bd91d)
(k 5 12 0x1090b592f28c89a621d62561153dc5d89d424608ad1deb487b9131d613a47489a5e5dd5111358d43))

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x2557e06a125d20b0484000102040800000000000000) :=
(br 165
(k 4 8 0xa3394aa9270a18a34bc93a1a58c898e9)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x2157e06a125d20b0484000102040800000000000000) :=
(br 166
(k 4 8 0x212ae8eb2262b52f044d091d4328e923a9892b)
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x2157606a125d20b0484000102040800000000000000) :=
(br 155
(k 4 9 0x1272ba5181b498a2a3bca894b1d6a192f)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x2157406a125d20b0484000102040800000000000000) :=
(br 153
(k 5 8 0x418419762245b49d43409f53d5f0c12622b5431d28a853ca5913434749de1ae584a68e51d24dd2b)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x40000001000002000c010088000000000000000000000, 0x21574068125d20b0484000102040800000000000000) :=
(br 141
(k 3 5 0x1364191313a2a22c4a9)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068565d20b0484008102140800000000000000) :=
(br 141
(k 5 11 0xa1a964bc898758d712b1ee53c418872624bce52268e8ad)
(k 5 10 0x13e3e8a30a1a56538538408c14ac50d270a34c4751a212b29c688ad43c89955))

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068525d20b0484008102140800000000000000) :=
(br 134
(k 2 2 0x60875)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068125d20b0484008102140800000000000000) :=
(br 138
(k 4 7 0x1462ed331135442ac5d8a71caa18758d74dc21cf7)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068125d20b0484008102040800000000000000) :=
(br 68
(k 2 3 0xea30515)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068125d20b0484000102040800000000000000) :=
(br 87
closed1_102
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068125d20b0484000002040800000000000000) :=
(br 80
closed1_96
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21574068124d20b0484000002040800000000000000) :=
(br 128
(k 4 10 0x4245a5432c644cae8eb1462841a955)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x21474068124d20b0484000002040800000000000000) :=
(br 160
closed1_93
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x40000001000002000c010080000000000000000000000, 0x20028124d20b0480000000000000000000000000) :=
(br 162
(br 154
(k 5 13 0x132284568af44c28c4f8f709f2bca487b92615a688c8ab21ee5ea2a3a4628e5)
(br 164
closed1_2
closed1_22))
(br 156
closed1_29
(br 154
closed1_39
(br 164
closed1_48
(br 146
closed1_53
(br 158
closed1_60
(br 169
closed1_70
(br 66
closed1_80
(br 98
closed1_81
(br 73
closed1_86
(br 59
closed1_89
closed1_110)))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200102000c010000202008000000000000000, 0x124d20b0480082000082002000000000000) :=
(br 144
(k 5 11 0x9f08125227c478e63acad1291b22ec8519a1d6528c5)
(k 5 10 0x434a088692a23ca50a53ac4a4d71ee3340e670d3713a5145544c4f729e47d4d19a294ad))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200102000c010000002008000000000000000, 0x126d22b0480086200082002000000000000) :=
(br 57
(k 3 6 0x30461cbb19a55c7b8d7)
(k 5 12 0x4a92123e4a4a910714730e39483a9e5d89492f18a5449288b12a2943c85453730e51cbb0c13dc9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200102000c010000002008000000000000000, 0x126d20b0480086200082002000000000000) :=
(br 117
(k 2 3 0x4a462951)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200102000c010000002008000000000000000, 0x126d20b0480082200082002000000000000) :=
(br 86
(k 3 6 0x32c4586527c66875)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200102000c010000002008000000000000000, 0x124d20b0480082200082002000000000000) :=
(br 129
(k 4 6 0x2a4628a5116152288459251422554d)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200102000c010000002008000000000000000, 0x124d20b0480082000082002000000000000) :=
(br 81
closed2_0
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x280102000c010000002000000000000000000, 0x126d20b0484082a0008a002000000000000) :=
(br 70
(k 4 8 0x7582f082508a513a41c28223cbd1ca41caf)
(k 5 10 0x1cabd88f116578a10bb0ce15a15a5e8a523a9b9471ca32e838b89291dca9))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x280102000c010000002000000000000000000, 0x124d20b0484082a0008a002000000000000) :=
(br 129
(k 4 7 0x2747b857145054a5e33537106bd907)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x280102000c010000002000000000000000000, 0x124d20b048408280008a002000000000000) :=
(br 81
(k 5 10 0x489522947713a23a4794720e15c08d15c7baf641caf)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x280102000c010000002000000000000000000, 0x124d20b048008280008a002000000000000) :=
(br 98
(k 4 8 0x1325cc5e9cf28e53c83997)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x280102000c010000002000000000000000000, 0x124d20b048008200008a002000000000000) :=
(br 83
(k 4 8 0x20e12c15caf11d0d24bc468c5252bd93b)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x240102000c014000002000000000000000000, 0x8124d20b048008200008a002000000000000) :=
(br 144
(k 3 5 0x14523641ca093b)
(k 5 11 0x910ca46c8693728225451ca888687122c5455312aaf82a4729222548683b8e2122529411164c93b))

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x1000200102000c014000002000000000000000000, 0x10000001c124d20b048008200408a002000000000000) :=
(br 137
(k 3 5 0x27c6535c9b94f)
(k 5 10 0x4f90726e2c24dd7b1ae1dccb97527e1ca0ca0d4428e52f428c278a714a4c93f28627d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x1000200102000c014000002000000000000000000, 0x1c124d20b048008200408a002000000000000) :=
(br 172
(k 5 13 0x22c3b89b8a70ec8383b9510ea53c8393722622c730ae27ca993b)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x100000200102000c014000002000000000000000000, 0x10001c12cd20b048008200408a002000000000000) :=
(br 59
(k 4 9 0x3989fa5227ea985e87d1222ec548cb27e9b89d)
(k 5 11 0x2269f9535148a9ae32840c458a917a5191325ea7828cd70ae2ed471473945d4a7))

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x100000200102000c014000002000000000000000000, 0x10001c124d20b048008200408a002000000000000) :=
(br 131
(k 2 2 0x548e5)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x4000200102000c014000002000000000000000000, 0x5011011c124d20b048008200408a002000000000000) :=
(br 59
(k 4 6 0xb28549031ca978b689d27ca3)
(k 5 8 0xa61941c4548530ca358b9a261251426b8b0a6e10326e2f56151c194a728c26eaf89917a35d4f))

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x5011011c124d20b048008200408a002000000000000) :=
(br 162
closed2_16
(k 4 13 0x4ec4e826e868e520697953276ab9152864fc8d913))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x5011001c124d20b048008200408a002000000000000) :=
(br 148
(k 4 6 0x1072c2ac8e522621a44ca1)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x1011001c124d20b048008200408a002000000000000) :=
(br 170
(k 5 8 0xbb1cc528991035845491b08186d1cab89892c22a491)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x1010001c124d20b048008200408a002000000000000) :=
(br 156
(k 5 8 0x508af39448897a0625e538b292f1ca4a4549462522449f88b25e44c9f)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x10001c124d20b048008200408a002000000000000) :=
(br 168
closed2_15
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x1c124d20b048008200408a002000000000000) :=
(br 160
closed2_13
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0xc124d20b048008200408a002000000000000) :=
(br 144
(k 5 9 0x322b893b5142f49d86d4b8ab654ca89290d5610838732bc2b82444195e468418d727c85)
closed2_22)

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0xc124d20b048008200008a002000000000000) :=
(br 74
(k 5 11 0x32c0ae658399ca1f4771531b2838528a646c14aa2a4227441c85)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200102000c014000002000000000000000000, 0x8124d20b048008200008a002000000000000) :=
(br 142
closed2_11
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200102000c010200002400000000000000000, 0x80004a124d20b048408200028a502000000000000) :=
(br 65
(k 3 6 0x244528ee23c57907)
(k 5 8 0xb98af0af182204838a12f42bc398a11023ad290f709524261d5f32e36447423c364a11cc3e89154477))

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200102000c010200002400000000000000000, 0x80000a124d20b048408200028a502000000000000) :=
(br 146
(k 3 5 0xb28ee2bc41913)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200102000c010200002400000000000000000, 0x80000a124d20b048408200008a502000000000000) :=
(br 69
(k 3 5 0xd93862945489d)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200102000c010200002400000000000000000, 0x80000a124d20b048408200008a102000000000000) :=
(br 58
(k 3 7 0x1dc4889d1d61cc51937)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200102000c010200002000000000000000000, 0x80000a124d20b048408200048a102000000000000) :=
(br 148
(k 4 7 0x1ee5944f8a10ee0eea0881)
(k 5 10 0x47aa22844e94504a91e274a2ae21071ee3297a0fc86832cad8ee284478671ee1a481))

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200102000c010200002000000000000000000, 0x80000a124d20b048408200008a102000000000000) :=
(br 70
closed2_29
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200102000c010200002000000000000000000, 0x80000a124d20b048408200008a002000000000000) :=
(br 56
(k 5 10 0xa28ca454688a24344343dc790d1152434a34a428ce507712236472a0e20e34475)
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200102000c010200002000000000000000000, 0xa124d20b048408200008a002000000000000) :=
(br 163
(k 5 12 0x1223ac4f8a894f0e55d4338a923a57c838831c44681ee68a8a28c8f)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200102000c010000802400000000000000000, 0xa124d20b048428200088a002000000000000) :=
(br 148
(k 4 7 0x20454835c65102518570a548420479)
(k 5 15 0x1945e8af8ad0ae53452903184488a1035c652f45685751c8a8328ea0d74dc3a9ee4ec2a4458d90fa24481))

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200102000c010000802400000000000000000, 0xa124d20b048428200008a002000000000000) :=
(br 71
(k 4 8 0x8688112a0fa535210f23345089f)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200102000c010000802000000000000000000, 0xa124d20b048428200008a002000000000000) :=
(br 70
closed2_35
(k 5 8 0x9915a57c9d8ac97a27657c4c8bd3dc514928a34a428ccb))

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x1200102000c010000002000000000000000000, 0x1a124d20b048428280008b002000000000000) :=
(br 81
(k 5 11 0x2bc528569a25047290d0bd0f71d62bd3f1162946b90d1ca468b295528a1ae7583b94117a4344294a394a9)
(k 5 13 0x5149c94f2dea990d1ca1a21431cc368d920e4dc529552343e8a909f26e57c234bd2bcf7))

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x1200102000c010000002000000000000000000, 0x1a124d20b048428280008a002000000000000) :=
(br 60
(k 4 9 0x24a154428eb2aa0e24c4a51ca5485189f0ee1c48d)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x1200102000c010000002000000000000000000, 0xa124d20b048428280008a002000000000000) :=
(br 144
(k 5 9 0x50c304d928a15e514a52da6041dcbd1ca2aa204868d7182514a9)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200102000d010000002400000000000000000, 0x10a524d20b048428384008a402000000000000) :=
(br 134
(k 4 5 0x11628c5785789514628543)
(k 5 10 0x2c8caa297a1b43dc909552a65ec818349070fa1c43b883a763993e2040e61c4ad142204a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200102000c010000002400000000000000000, 0x10a524d20b048428384008a402000000000000) :=
(br 108
closed2_40
(k 5 8 0x194568a112a5545284f90305b2425688311e5784586b9554fc818578d711e1a217d3f4dca3))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200102000c010000002400000000000000000, 0x10a124d20b048428384008a402000000000000) :=
(br 138
(k 5 15 0x15f35c12c409830ca4fc89a6e15c47840d5f1135141465e91ea79731ca54c304ba9250ca86877)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200102000c010000002400000000000000000, 0x10a124d20b048428384008a002000000000000) :=
(br 58
(k 5 9 0x8f2ca4548692508f1b4458e505f2f622a35d0d2c222ca3)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200102000c010000002400000000000000000, 0x10a124d20b048428380008a002000000000000) :=
(br 78
(k 2 2 0x244af)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200102000c010000002000000000000000000, 0x10a124d20b048428380048a002000000000000) :=
(br 168
(k 5 9 0x3b87509f1a24287b8cb1464588119a0653441cc4589f2b44c8d92bc478e5)
(k 5 13 0x364ad0a2434668a5146af8750af19628ca39a24ec4c8e5))

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200102000c010000002000000000000000000, 0x10a124d20b048428380008a002000000000000) :=
(br 70
closed2_44
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200102000c010000002000000000000000000, 0x10a124d20b048428280008a002000000000000) :=
(br 84
(k 5 11 0x2149c8ad23a2824e49895523a14648430890a3ac08cd1324783693a12211e1dc4894627481)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200102000c010000002000000000000000000, 0xa124d20b048428280008a002000000000000) :=
(br 148
closed2_39
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200200102000c014000000000000000000000000, 0x800000124d20b0480082802082002000000000000) :=
(br 78
(k 3 6 0x2441444287728c89895)
(k 5 15 0x1214a4898294329710e25948e9252a24fc948b928d8713f22632c690939465bc3b8cb31a51539))

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200200102000c014000000000000000000000000, 0x124d20b0480082802082002000000000000) :=
(br 163
(k 3 4 0xaa922294a3)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200200102000c010000000000000000000000000, 0x124d20b0484082802082002000000000000) :=
(br 78
(k 3 6 0x18e5193f49c75895)
(k 5 10 0x4ac8d26e23c54894a4228a41c9b88f12a0da2448d152518234388af18e3982aa7b8e6458eb196204d9))

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200200102000c010000000000000000000000000, 0x124d20b0480082802082002000000000000) :=
(br 98
closed2_50
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200200102000c010000000000000000000000000, 0x124d20b0480082002082002000000000000) :=
(br 83
(k 5 12 0x2a45681744883f3145688d2062a4f713f15229462a4245895)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x8200102000c010000800000000000000000000, 0x20000124d20b0480082002082002000000000000) :=
(br 65
(k 4 8 0x12b2861b84ea7e6b43c84e8c10f2928a5)
(k 5 10 0x10d1ee3b8650908bd08c9f8735dc17ab0a4e17a3047ba565d903))

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x300102000c010000800000000000000000000, 0x20800124d20b0480082406082002000000000000) :=
(br 80
(k 3 6 0x40c07f124658da244c5)
(k 5 10 0x2b4659030bd206468a906c8fa32c3b8ad1222e439aaa2e24a48185497a20c6c8818d9234c5))

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x300102000c010000800000000000000000000, 0x20800124d20b0480082402082002000000000000) :=
(br 74
(k 4 7 0x1ae0462b5512de3dc39903)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x300102000c010000800000000000000000000, 0x20800124d20b0480082002082002000000000000) :=
(br 82
(k 4 6 0x61c3482f4d920c5845085d15a94903)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200102000c010000800000000000000000000, 0x20810124d20b0480082006082002000000000000) :=
(br 123
(k 5 10 0x488a886c93260caf94d1554a42a43f8ca418569150734ac3290322c0fe50931206244a5)
(k 4 9 0x488488811062b4948bd154398a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200102000c010000800000000000000000000, 0x20810124d20b0480082002082002000000000000) :=
(br 74
(k 4 7 0x41cba9b224e5e8e608c3149390717a08ccb)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200102000c010000800000000000000000000, 0x20800124d20b0480082002082002000000000000) :=
(br 144
closed2_57
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200102000c010000800000000000000000000, 0x20000124d20b0480082002082002000000000000) :=
(br 151
closed2_54
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020044124d20b0480082912282002000000000000) :=
(br 170
(k 4 10 0x18a2ec8a89519631cb79611371ee94913)
(k 5 9 0x2bc254bb574b682bd711ca254568d14545948a88d0ee40c9d051a5232cc5))

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020040124d20b0480082912282002000000000000) :=
(br 142
(k 0 0 0x0)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020040124d20b0480082912082002000000000000) :=
(br 69
(k 5 12 0xb0abe2561442357f14a2a46295e23c16157cf72264a43149495e15e274b19469b8ae8e549ca38c7)
closed2_63)

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020000124d20b0480082912082002000000000000) :=
(br 146
(k 4 10 0x1446390713a4fca38bb26251913)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020000124d20b0480082812082002000000000000) :=
(br 80
(k 4 8 0x4948a9651d65146387b87b903196c38a21453dd29)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x4020000124d20b0480082802082002000000000000) :=
(br 76
(k 5 12 0x658af04e95226e2bcb91ac4dd4715a4c41fc628a92b228c658af24e31c7291606d3dc628e515e2b4a1)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x100200102000c010000000000000000000000000, 0x20000124d20b0480082802082002000000000000) :=
(br 166
(k 4 9 0xf72066144a47288d0fe3dc818ad5441dca1)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x8200102000c010000010000000000000000000, 0x30000124d20b0480082802082002000000000000) :=
(br 117
(k 2 2 0xa287f)
(k 5 9 0xc515249c2d8af0a90a93145c90623a206a28e521a49c8985782447298a5ca7e5184688329a3dc9d))

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x40008200102000c010000000000000000000000000, 0x30000124d20b0480082852082002000800000000) :=
(br 163
(k 3 7 0xe51fc359763dc6b883)
(k 5 10 0x5e8f70d644c0e6568bb28c418eb24a0519ee568b91763f8ad8b29725441fc2890239527))

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x40008200102000c010000000000000000000000000, 0x30000124d20b0480082852082002000000000000) :=
(br 35
(k 2 2 0x5e8ad)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x8200102000c010000100000000000000000000, 0x4030040124d20b0480082852082002000000000000) :=
(br 94
(k 4 8 0x5d24e304731d632c418b9)
(k 5 10 0x434b281cc9090d5149bb1a1767292b1d60958e65d9031d63dc3dc9892b61c51))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x100008200102000c010000000000000000000000000, 0x1424038040124d20b0480082952082002000000000000) :=
(br 92
(k 3 5 0x8e84896511a628bb)
(k 5 11 0x13130a5e48196f0d65b45dc5797120620c6c95f2627b85e95f29e60c899ae0f72f547))

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x100008200102000c010000000000000000000000000, 0x1024038040124d20b0480082952082002000000000000) :=
(br 174
(k 0 0 0x0)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x100008200102000c010000000000000000000000000, 0x24038040124d20b0480082952082002000000000000) :=
(br 176
(k 5 13 0x7ba8a4ac6c8085144488b931454a8a2b4989ad1b25e95d)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x100008200102000c010000000000000000000000000, 0x4038040124d20b0480082952082002000000000000) :=
(br 169
(k 4 6 0xbb28e63c0ee5d8832f4818cb)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x100008200102000c010000000000000000000000000, 0x4030040124d20b0480082952082002000000000000) :=
(br 155
(k 4 7 0x2e257d212621711ca32cbb22634545)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x14030040124d20b0480082952082002000000000000) :=
(br 201
(k 5 9 0x6286b24e0f73648e9652621ee93abe1b23dc4dc3b8d72863ac4197a49c33)
(k 4 7 0x29e6c8a2aca56c3dcad8d91445e941))

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x4030040124d20b0480082952082002000000000000) :=
(br 168
closed2_77
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x4030040124d20b0480082852082002000000000000) :=
(br 80
closed2_72
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x4030000124d20b0480082852082002000000000000) :=
(br 146
(k 5 12 0x9b8d92ec1b29b8bb1ae32c2ecb291a0bb1cc851066285e90d56c2a2c58fe0d92f547)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x30000124d20b0480082852082002000000000000) :=
(br 166
closed2_71
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x30000124d20b0480082812082002000000000000) :=
(br 78
(k 4 7 0x14a254689271ca18a2ecb894d1ee49c51)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x8200102000c010000000000000000000000000, 0x30000124d20b0480082802082002000000000000) :=
(br 76
closed2_69
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x2200102000c010000010000000000000000000, 0x30800124d20b0480082902082002000000000000) :=
(br 74
(k 2 3 0x234388c1)
(k 5 11 0x15e5ac3f9ee0fe234488c117a8a8388ca2a42bc5493a17222c17a364948e622ca33142345487f10230485))

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x2200102000c010000010000000000000000000, 0x30800124d20b0480082802082002000000000000) :=
(br 80
(k 4 11 0x6c8e67b88520ca784b1ae2bc7590d)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x2200102000c010000200000000000000000000, 0x30840124d20b048008281628a002000000000000) :=
(br 59
(k 4 9 0x1b52522944e8833147586295210a09cbb)
(k 5 10 0x5305791a144628bd3dc5d818a6c8bd0d720e2f53715ea88d62c651c758af17a41c6386293a418a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x2200102000c010000200000000000000000000, 0x30840124d20b0480082816282002000000000000) :=
(br 63
(k 3 5 0x1523145d8189ab2e551)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x2200102000c010000200000000000000000000, 0x30800124d20b0480082816282002000000000000) :=
(br 146
(k 4 10 0x6753758c6b9650d951c20ceb1432bc8193f)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x2200102000c010000200000000000000000000, 0x30800124d20b0480082816082002000000000000) :=
(br 69
(k 4 8 0x17a759030ae2e40d66288d4dc638f7)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x2200102000c010000000200000000000000000, 0x30800124d20b0480082a16082002000000000000) :=
(br 155
(k 5 9 0x25215e7b98a2520f2ba91524aa88628ad14240c2986b1ee3f8a9)
(k 5 9 0x948ad2ca2bc818bd012c399b2cba421ac17a564af06cd7f1ccbda7e51cf7))

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x10030840124d20b0480082b16282002000000000000) :=
(br 201
(k 5 9 0xaf2da7b8eb176468c5053d213147597a2c653c5e90703597a364a79763ac33)
(k 4 6 0x314a2a5240c242234949767b871))

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30840124d20b0480082b16282002000000000000) :=
(br 168
(k 5 9 0x910915142e45790607f364628eb0811521fcbb0bb20e57c9b8d720642a420949067b92114534559)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30840124d20b0480082a16282002000000000000) :=
(br 80
(k 5 10 0xae8a282bc6b0ae1fc839062a5291ae0eb3645d8468833144a48510d29521)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30800124d20b0480082a16282002000000000000) :=
(br 146
(k 2 3 0x51c9b903)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30800124d20b0480082a16082002000000000000) :=
(br 69
closed2_91
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30800124d20b0480082816082002000000000000) :=
(br 81
closed2_90
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30800124d20b0480082812082002000000000000) :=
(br 74
(k 5 7 0x1370a2a897117a1062ec5446891518a5e91a17622a2882e8c12f4a1)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x2200102000c010000000000000000000000000, 0x30800124d20b0480082802082002000000000000) :=
(br 76
closed2_86
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x8830a00124d20b0580082a46082002000000000000) :=
(br 59
(k 4 9 0x1131b23dc14d5446ca42435612ec75883)
(k 5 8 0x4dc7b87f1b206528a5bcaaa9a5c5210a69714844c8c72522f4ad))

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x8830a00124d20b0480082a46082002000000000000) :=
(br 104
(k 3 5 0x7b8428f7242548bd)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x8030a00124d20b0480082a46082002000000000000) :=
(br 163
(k 0 0 0x0)
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x8030a00124d20b0480082a06082002000000000000) :=
(br 78
(k 3 6 0x32d271ee40c6c87f)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x30a00124d20b0480082a06082002000000000000) :=
(br 167
(k 2 3 0x152ad951)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x30a00124d20b0480082806082002000000000000) :=
(br 81
(k 5 11 0x6c8eb1520d9244758a51725d92513a1b240c288991ca4344e9291762e47f)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x10200102000c010000000000000000000000000, 0x30a00124d20b0480082802082002000000000000) :=
(br 74
(k 5 13 0x508f71b22b4284908f72061ee40c3f13a1443647ba4ea69710f7264688bd)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x600102000c010000000000000000000000000, 0xb1a00324d20b0480082802082002000000000000) :=
(br 81
(k 5 10 0xb0ab26145494328e41c5d4a295928e4a45c4364818371aeac9830d92bd5115958537)
(k 3 7 0x1513653717a2a48a943))

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x600102000c010000000000000000000000000, 0xb1a00124d20b0480082802082002000000000000) :=
(br 137
(k 0 0 0x0)
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x600102000c010000000000000000000000000, 0x31a00124d20b0480082802082002000000000000) :=
(br 159
(k 1 1 0xc5)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x4031a40124d20b048008281608a022000000000000) :=
(br 144
(k 5 9 0x50d2915c548c48cf87720e6245d3145146c92915a18aae94a26e584b6929214514e5)
(k 5 12 0x23c122399291dc8389f8d124e454568af22c6c9031151a240c8308a94128a23c469761c4298c50ee2b513))

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x4031a40124d20b0480082816082022000000000000) :=
(br 63
(k 4 10 0x53ca89450a214a314a196121a304b68cb4a521)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x4031a40124d20b0480082816082002000000000000) :=
(br 53
(k 5 11 0x5e8d1514a085e95d31424240d4525222a2f48195a43537137226484758ee51c838e5)
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x31a40124d20b0480082816082002000000000000) :=
(br 166
(k 4 8 0xa28c707f17a5152108520e2ec9f92714a6c947)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x31a40124d20b0480082812082002000000000000) :=
(br 74
(k 5 12 0x9f8c711e54c9b8909820ba5e86582d01ac7f11a6c9132f25443b9763454d0c51761dc3145d0e2344a5)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200102000c010000100000000000000000000, 0x31a40124d20b0480082802082002000000000000) :=
(br 76
(k 4 9 0x116304428af17a0d91cc5e92a44c728c5)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200102800c010000000200000000000000000, 0x831ac0124d20b0480082b02883002000000000000) :=
(br 65
(k 4 7 0x6c8a515e3146885487f27e40da505785e3145b)
(k 5 11 0x1fc0a52f44c98a44c3f8715844844c8811522f4ad0b098a2345483b0963653f0568af1ac5485713a4dcd1))

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200102800c010000000200000000000000000, 0x831ac0124d20b0480082b02083002000000000000) :=
(br 71
(k 1 1 0x71)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x80200102000c010000000200000000000000000, 0x831ac0124da0b0480082b02083002000000000000) :=
(br 144
(k 5 10 0x17a21a554b898a948568c521a6c82f46511a2a481aa21446381945c8ad53c7f)
(k 4 8 0x33a584688670ae4a4c08c7))

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x831ac0124da0b0480082b02083002000000000000) :=
(br 155
closed2_118
(k 2 3 0x2b4208bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x831ac0124d20b0480082b02083002000000000000) :=
(br 123
closed2_117
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x831a40124d20b0480082b02083002000000000000) :=
(br 147
(k 4 7 0xa912231cbb0572b62bab098a2742ec7f)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x31a40124d20b0480082b02083002000000000000) :=
(br 163
(k 0 0 0x0)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x31a40124d20b0480082b02082002000000000000) :=
(br 60
(k 5 13 0x9394718e2386b11e594658a908d3dc2b4d90689ee1225d92718e3886c8cb1ee49c7f)
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200102000c010000000200000000000000000, 0x31a40124d20b0480082902082002000000000000) :=
(br 81
(k 5 14 0x1ac42871314898629133dca385788517a9383c94a3446385c93a1fc1fceb)
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x100000300102000c010000000000000000000000000, 0x4031a44124d20b0480082902282002000000000000) :=
(br 114
(k 3 4 0x15e514b687f)
(k 5 9 0x2c2615292be5c44a4af8bd094a86c885e972344b0a8a0ad19663cb5a52244196ce8d915aa08658ad5b555))

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x100000300102000c010000000000000000000000000, 0x31a44124d20b0480082902282002000000000000) :=
(br 166
(k 4 8 0xbd1961fc818d92c22bec28e5)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x104931a54124d20b0480082906282002000000000000) :=
(br 162
(k 5 7 0xd92a62e235d651530d14fd6b20627eb083dc72a6e54d75)
(k 5 10 0xd79ca5745e93f09493f1ee2f543072946244638bd286ba96514326e1fc758c754d15))

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x104931a54124d20b0480082902282002000000000000) :=
(br 74
(k 4 8 0x17a2446b8eb03895a144b88bd2ca34545)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x4931a54124d20b0480082902282002000000000000) :=
(br 172
(k 4 11 0x6ca7e5c4ae8e550cba9271454dcb1907)
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x4131a54124d20b0480082902282002000000000000) :=
(br 163
(k 3 5 0x454ba8948bd2cab0907)
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x4031a54124d20b0480082902282002000000000000) :=
(br 160
(k 3 7 0xa9264a312a44c9f8bd)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x31a54124d20b0480082902282002000000000000) :=
(br 166
(k 5 11 0x7293f2b26140d16753f2e254c8196113a2063fa8a1b22b541)
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x31a44124d20b0480082902282002000000000000) :=
(br 144
closed2_126
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x100000200102000c010000000000000000000000000, 0x31a40124d20b0480082902282002000000000000) :=
(br 142
(k 4 8 0xaf18a1fc658a6a8257c7b927)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000002000000, 0x14031ac0124da0b0480082912282002000000000000) :=
(br 108
(k 4 6 0x28c5d86b12a11a3144a8eb12928d43)
(k 5 7 0x26e234a28c722a0e22f4488b2ac233a5146b93f484c50898c54a49d))

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000002000000, 0x14031ac0124d20b0480082912282002000000000000) :=
(br 123
(k 4 8 0x364579031760d1242298d720620635c54a7e5191d)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000002000000, 0x14031ac0124d20b0480082902282002000000000000) :=
(br 76
(k 4 9 0x11322a31c2b86289553c31454a6e28c838f7)
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000002000000, 0x14031a40124d20b0480082902282002000000000000) :=
(br 147
(k 3 5 0x2bca31961ee4c8bd)
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000002000000, 0x10031a40124d20b0480082902282002000000000000) :=
(br 166
(k 5 8 0x9497a2bca28c720618e2f45186b1d6a185c8c117a32d27)
closed2_138)

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000000000000, 0x10031a40124d20b0484082902282122000002000000) :=
(br 70
(k 5 8 0x242204570948ee23cbb03994654c8186c98720cf70d92644a4408911822649d)
(k 4 5 0xf72b45e8cb0c11722bc47))

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000000000000, 0x10031a40124d20b0480082902282122000002000000) :=
(br 98
(k 4 8 0xbb17a398cb05e8e632c6b8951dc81891)
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000000000000, 0x10031a40124d20b0480082902282102000002000000) :=
(br 53
(k 3 5 0x8e91524494883)
closed2_141)

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000000000000, 0x10031a40124d20b0480082902282002000002000000) :=
(br 56
(k 5 7 0xb28f723a49c9b88a8d918a2887b8d9057176518790d631529)
closed2_142)

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x20000000000000200102000c010000000000000000000000000, 0x10031a40124d20b0480082902282002000000000000) :=
(br 25
closed2_139
closed2_143)

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x2000000010031a40124d20b048408290228a122000000000000) :=
(br 147
(k 5 9 0xd922a265551555347284a54d2ba584b2a7e0cea0947)
(k 5 9 0x2525948989510a454bb1462ca1ee4a53f0d93029b9471462455f))

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x2000000010031a40124d20b0484082902282122000000000000) :=
(br 63
(k 4 9 0x72814649d373652128e40c8a8f7)
closed2_145)

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x2000000010031a40124d20b0484082902282022000000000000) :=
(br 56
(k 3 3 0x28a1ee4fd29)
closed2_146)

set_option maxHeartbeats 8000000 in
private theorem closed2_148 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x2000000010031a40124d20b0484082902282002000000000000) :=
(br 53
(k 3 4 0xa29b29090d)
closed2_147)

set_option maxHeartbeats 8000000 in
private theorem closed2_149 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x2000000010031a40124d20b0480082902282002000000000000) :=
(br 98
(k 3 5 0x4c8515214a4b291d)
closed2_148)

set_option maxHeartbeats 8000000 in
private theorem closed2_150 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x10031a40124d20b0480082902282002000000000000) :=
(br 201
closed2_144
closed2_149)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200102000c010000000000000000000000000, 0x124d20b0480082000082002000000000000) :=
(br 73
(br 63
closed2_5
(br 143
closed2_10
(br 98
closed2_25
(br 141
(k 5 11 0x544a195f0e24e48185e83c8bb15232d2125e40d370a9122a38cd03290728e45466857a062a49491a1cca7)
(br 93
closed2_33
(br 83
closed2_36
closed2_48))))))
(br 157
closed2_53
(br 83
closed2_61
(br 156
closed2_68
(br 151
closed2_84
(br 149
closed2_99
(br 152
closed2_106
(br 146
closed2_109
(br 80
closed2_115
(br 69
closed2_124
(br 168
closed2_134
closed2_150)))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200200102000c010002000000000000000000000, 0x80124d20b0480081800000002000000000000) :=
(br 161
(k 3 4 0x1b218468893)
(k 5 13 0xd955410b1223c9482e2959072ba3593e129272ae94559427d3f1a224c2564fcf7126a091d))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200200102000c010002000000000000000000000, 0x80124d20b0480080800000002000000000000) :=
(br 84
(k 5 12 0x11c909291651b45549114611e484508c217a57c930af9033dc9d11f494a18e5)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200200102000c010002000000000000000000000, 0x80124d20b0480080000000002000000000000) :=
(br 83
(k 0 0 0x0)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200200102000c010002000000000000000000000, 0x124d20b0480080000000002000000000000) :=
(br 147
(k 5 10 0x2b22b26c89f13a334564669612e641ca70a71b27b8a912923a9086c91528e3453f)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x800a00102000c010002000000000000000000000, 0x20000124d20b0480080000000002000000000000) :=
(br 83
(k 4 9 0x19a3dcad1212aa31c22a254ad27c2b8aa4bc868a1)
(k 5 10 0x2521ca4848a9763dc3448aaaa12122a5da9e176184868cb1ca548554f717a32cad0564d955547))

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0xa00102000c010002080000000000000000000, 0xa0000124d20b0480080040008002000000000000) :=
(br 84
(k 2 3 0x242458a3)
(k 5 9 0xa88538aa12a2ec4398e1291b2a88365552ea2aa4222a868454bd2ca2bc388a322c4544a8a134411ce5))

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0xa00102000c010002080000000000000000000, 0xa0000124d20b0480080000008002000000000000) :=
(br 78
(k 2 2 0x7290d)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0xa00102000c010002080000000000000000000, 0xa0000124d20b0480080000000002000000000000) :=
(br 63
(k 4 7 0xcb4849786c9ee28c8688b)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x1000000a00102000c010002000000000000000000000, 0xa0800124d20b0480081080008002000000000000) :=
(br 83
(k 3 6 0x2b45748a91d21a2a8cb)
(k 5 12 0x32c7b9211d4554b194d26e51c51ca095d5ecd904a92117c3388711e5441c47b921284428af0a1364bb))

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0xa00102000c010002000000000040000000000, 0x1000a0800124d20b048008108000c102000000000000) :=
(br 69
(k 4 7 0xc49411ca252454688bb1ca5e885)
(k 5 10 0x1212a2c491d27211d21c688e50a713a284574908bb17a438ba8e6474c750c3347b8a711d5cc67))

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0x1000a0800124d20b048008108000c102000000000000) :=
(br 42
closed3_9
(k 5 9 0x1b23dc9491d2720a7176328e51a231d430d115e3389089529e28c6887b95e242394ab8a32148b))

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0x1000a0800124d20b048008108000c002000000000000) :=
(br 56
(k 4 10 0x1d41b28688515e32c459463347b8d1)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0x1000a0800124d20b0480081080008002000000000000) :=
(br 62
(k 5 11 0x1eeb28b28e50a63448b18e55c6592911d10a554948e51543dc71)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0xa0800124d20b0480081080008002000000000000) :=
(br 172
closed3_8
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0xa0800124d20b0480080080008002000000000000) :=
(br 84
(k 4 9 0x284a888b129484bb1963948689d)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0xa0000124d20b0480080080008002000000000000) :=
(br 151
(k 4 9 0x428a512a2a4870ce13c688e5)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0xa0000124d20b0480080080000002000000000000) :=
(br 63
(k 5 10 0x822b47b8e522a06d20c5083495a6c87290a2a4458cb)
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0xa0000124d20b0480080000000002000000000000) :=
(br 79
closed3_7
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0xa00102000c010002000000000000000000000, 0x20000124d20b0480080000000002000000000000) :=
(br 159
closed3_4
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200102000c010002002008000000000000000, 0x20080124d20b0480080000000002000000000000) :=
(br 144
(k 4 7 0x4585f1066c90706c87362cf70d919641d29)
(k 5 12 0xfa6683286d1523946590e41c53c838cb28c3348f0833ac20cf715514a20cad))

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20098124d22b04a0081002840002000000000000) :=
(br 161
(k 3 5 0x27c4386cc5708a41ca1)
(k 5 10 0x25ea294f2524ac2846ca6ec28508a515aac8176509032aa2645692961430e508ad56551))

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20098124d22b04a0081002800002000000000000) :=
(br 66
(k 3 5 0x8a9292062b41cc9f)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20098124d20b04a0081002800002000000000000) :=
(br 117
(k 3 4 0x2be4dc2f883)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20090124d20b04a0081002800002000000000000) :=
(br 143
(k 2 2 0x45929)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20090124d20b04a0080002800002000000000000) :=
(br 84
(k 3 5 0xa11d63947b887)
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20080124d20b04a0080002800002000000000000) :=
(br 144
(k 4 8 0x1ee17ca78bb1d661c94957)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20080124d20b04a0080002000002000000000000) :=
(br 71
(k 3 4 0x24222c7b91f)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200102000c010002200008000000000000000, 0x20080124d20b0480080002000002000000000000) :=
(br 101
(k 2 3 0x28472943)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x902200c0124d20b0480080202040022000000000000) :=
(br 185
(k 1 1 0x121)
(k 5 11 0x508a50d929c2389d0c0a6e21c9c91d25ec6827c959b24e4c092956413e6c976206364a2a2a29e4a565))

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x90220080124d20b0480080202040022000000000000) :=
(br 146
(k 3 6 0xaa95b14a2ec9492f)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x90220080124d20b0480080202040002000000000000) :=
(br 53
(k 3 4 0x4f93723a1ee47563)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x10220080124d20b0480080202040002000000000000) :=
(br 171
(k 3 5 0x1370ca2b46387d)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x10020080124d20b0480080202040002000000000000) :=
(br 161
(k 4 8 0x2423349784f835ade46ca792f1d655cd9)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x20080124d20b0480080202040002000000000000) :=
(br 168
(k 5 8 0xca2b465d553640dc639554549480bc56a5641c9485d8d915aa7ab20160bc8386510255cf7)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200102000c010002000008200000000000000, 0x20080124d20b0480080202000002000000000000) :=
(br 66
(k 4 9 0x2284f0ca1c4568a11061b43dc9f)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x100000200102800c010002000008000000000000000, 0x20080124d20b0480080202000202000000000000) :=
(br 84
(k 4 7 0x8394223c4186511d24485)
(k 5 10 0xc392104b11621c4f8ce16320622d2b24223caab0a06e2b44792956421450850aca22c7d))

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x1100000200102000c010002000008000000000000000, 0x20080124da0b0480080202000202000000000000) :=
(br 167
(k 3 6 0x978bb24236494887)
(k 5 9 0x18b12921c728978b5b164a4d9963050a3e2ec5390321d2b01190e62c4588f2b4484eb))

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x100000200102000c010002000008000000000000000, 0x100020080124da0b0480080202000202000000000000) :=
(br 144
(k 4 8 0xd91961b24295720647472955)
(k 5 11 0x40c3710a47caa872a3a29c47c8b15223c5ac3648f8a924a958e514e2b52f))

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x100000200102000c010002000008000000000000000, 0x20080124da0b0480080202000202000000000000) :=
(br 172
closed3_36
closed3_37)

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x100000200102000c010002000008000000000000000, 0x20080124d20b0480080202000202000000000000) :=
(br 123
closed3_35
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x10020890124da0b0480080202000202000000000000) :=
(br 102
(k 5 12 0x22a51c4dd4d11553c9c91d14f03494153ca98873645391d50c4291f15511e284a9)
(k 5 8 0x1ca41ca288fa56152a082c8850da1d4ad0a114a2a48f87d20e29c43))

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x10020880124da0b0480080202000202000000000000) :=
(br 144
(k 5 13 0xa989f10e6c8a290d2aa535292de25218e4dcaa8cb1065bcab84fab66c8a750c54903)
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x10020080124da0b0480080202000202000000000000) :=
(br 151
(k 4 10 0x14706c93e5d88320655c528a90871968f8a7)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x10020080124d20b0480080202000202000000000000) :=
(br 123
(k 4 7 0x9b9550a525221d2103490641c41c85082194a9)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x20080124d20b0480080202000202000000000000) :=
(br 168
closed3_39
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200102000c010002000008000000000000000, 0x20080124d20b0480080202000002000000000000) :=
(br 57
closed3_34
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200102000c010002010000100000000000000, 0x20080124d20b0480080400008002000000000000) :=
(br 58
(k 4 5 0x4a571102aa83e8cb0ae4bd43)
(k 5 11 0x8112a3642a222caa8ad5148a832a52a18a909faa22844591519a0bc569261ee4a47d))

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200102000c010002002000100000000000000, 0x20080124d20b0480080410208002000000000000) :=
(br 104
(k 4 9 0x4a821ca91221d4aaa3e4a4c1915)
(k 5 11 0x2841d6c092f196548819511d64082a53f23a3dc8190715a2bc2b94615115232c3a8ca6d43e9070a62b495))

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200102000c010002002000100000000000000, 0x20080124d20b0480080410008002000000000000) :=
(br 69
(k 4 8 0x228a10fa2f85315a3442064348726e3dd1d)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200102000c010002000000500000000000000, 0x20080124d20b0480080412008002000000000000) :=
(br 161
(k 5 12 0x9525e2046090d12218e6d45d8952843e8af12f344428cb)
(k 5 11 0x15a0d928cb888b12263841c2488a4082492a344284b28c724a3e8cb))

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x2000200102000d010002000000100000000000000, 0x20080124d20b0580080412008402000000000000) :=
(br 74
(k 4 7 0x4fc2488695315a989150ad29eaa8978d713e1ad2b)
(k 5 10 0x5689104ac4595a4f94633432c43a5e59427c8504f92f28481))

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x2000200102000c010002000000100000000000000, 0x20080124d20b0580080412008402000000000000) :=
(br 108
closed3_50
(k 4 5 0x4dc5cc9113f26e518eb0a7a5641cc7))

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x100000200102000c010002000000100000000000000, 0x220080124d20b1580080412008402000000000000) :=
(br 93
(k 5 9 0x2452b18e09528a4952b05eac895a5e28c2a49f84394651485)
(k 4 8 0x508af08eaaa0bc309221022495d04085e25545))

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x100000200102000c010002000000100000000000000, 0x220080124d20b0580080412008402000000000000) :=
(br 108
(k 4 11 0x2560ad494988910ca59440aba254b8945)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x220080124d20b0580080412008402000000000000) :=
(br 168
closed3_53
(k 4 7 0xcd14622c488438f714625404a9590a5d8cb))

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0580080412008402000000000000) :=
(br 161
closed3_51
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0480080412008402000000000000) :=
(br 104
(k 3 7 0x23ea29592aa4a48a8a3)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0480080412008002000000000000) :=
(br 58
closed3_49
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0480080410008002000000000000) :=
(br 73
closed3_48
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0480080400008002000000000000) :=
(br 76
closed3_46
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200102000c010002000000100000000000000, 0x20080124d20b0480080000008002000000000000) :=
(br 82
(k 4 8 0x12f12a284418a30a90ea40c928a124c668f7)
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x100000200102000c010002000000000000000000000, 0x20180124d20f04a0080010008102000000000000) :=
(br 78
(k 2 3 0x334da981)
(k 5 11 0x2aa3ea42604518910c213e0d4514aa93113e4747d3025d88e842b023449309115e285390978a32ed25))

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x10020180124d20f04a0080050008102000000000000) :=
(br 73
(k 4 5 0xe44c48715e50c1b42946118221581)
(k 5 10 0x21146494610720c2254428390fa5654723e10e4dd2f0328c21ac4a95d072284f7))

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x10020180124d20f04a0080010008102000000000000) :=
(br 78
(k 5 13 0xa15945288b4e4a08850f7554869251763ac1a22951f08243545)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x20180124d20f04a0080010008102000000000000) :=
(br 168
closed3_61
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x20180124d20b04a0080010008102000000000000) :=
(br 114
(k 3 5 0x3444e4b9a8ea2937)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x20180124d20b0480080010008102000000000000) :=
(br 101
(k 0 0 0x0)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x20080124d20b0480080010008102000000000000) :=
(br 148
(k 5 10 0x242594928e501747d1465d88327c395410d732c3d89d)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x20080124d20b0480080000008102000000000000) :=
(br 76
(k 2 3 0x474948f7)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200102000c010002000000000000000000000, 0x124d20b0480080000000002000000000000) :=
(br 157
closed3_3
(br 147
closed3_18
(br 63
(br 73
closed3_19
(br 81
closed3_27
closed3_45))
(br 56
closed3_60
closed3_68))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB
  · exact use_bits closed3 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3.result
