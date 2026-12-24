import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1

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
private theorem closed0_0 : ClosedState 0 238 (0x10401000002000c010080000000000000000000000, 0x4400420028124d20b0480000000000000000000000000) :=
(br 146
(k 3 4 0x16224c518af)
(k 5 15 0x49ce51d6147394908ef2a6a692f0c28538b11522ac4189b39460858a5e49d1d46c146909594046b935))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x10401000002000c010080000000000000000000000, 0x4000420028124d20b0480000000000000000000000000) :=
(br 174
(k 1 1 0x11b)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x10401000002000c010080000000000000000000000, 0x4000020028124d20b0480000000000000000000000000) :=
(br 162
(k 5 11 0xc146c5ac97a020b3a361ac77a3a428a994b2ba9592712f28c2d63151b58c28525)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x14009000002000c010080000000000000000000000, 0x4000265068124d20b0480000200040000000000000000) :=
(br 76
(k 3 5 0xa913a3a4728c5)
(k 5 12 0x484549271011ca0c2aa68e9013051b2660d72662e47291d6143049b1a24ac93a1e1ca274c5))

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x14009000002000c010080000000000000000000000, 0x4000265068124d20b0480000200000000000000000000) :=
(br 66
(k 4 8 0x2f2a990f0ac9852da9085d26634501)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x14009000002000c010080000000000000000000000, 0x4000265068124d20b0480000000000000000000000000) :=
(br 81
(k 2 3 0x394ae933)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x6202267a68124d20b0480000000000000000000000000) :=
(br 141
(k 5 12 0x12153cc19af57cb589099311d6ecc1ace08eace4855f544174ef21ea9927)
(k 4 8 0xd28bb12123a21c518e52a2b5927))

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x6002267a68124d20b0480000000000000000000000000) :=
(br 173
(k 3 4 0x14d5315f49c4851b)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x6000267a68124d20b0480000000000000000000000000) :=
(br 165
(k 4 11 0x38e3144e8e524e53cb595d1de23a8d983)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x6000267868124d20b0480000000000000000000000000) :=
(br 149
(k 5 12 0x10f28c3048d9510463bc748771ae3dc322a790614d53)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000267868124d20b0480000000000000000000000000) :=
(br 177
(k 4 10 0x3525fccf95d1ca57c53d1b2ce2bea5977)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000265868124d20b0480000000000000000000000000) :=
(br 153
(k 3 5 0x49d0f3a48091b)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000265068124d20b0480000000000000000000000000) :=
(br 151
closed0_5
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000065068124d20b0480000000000000000000000000) :=
(br 161
(k 5 10 0x63468a3a60d5f0a10b3a2a688af49c9596b26610a4744e8c12ce4cd2f)
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000065028124d20b0480000000000000000000000000) :=
(br 146
(k 4 7 0x3a47291d43c8d96713311226c958999465752f)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000064028124d20b0480000000000000000000000000) :=
(br 152
(k 5 9 0x21e4cc51897a9e1c324e7493625e72897a9622a928d1)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x14001000002000c010080000000000000000000000, 0x4000060028124d20b0480000000000000000000000000) :=
(br 154
(k 4 9 0xac8e929e50c9992b21e8a901)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x10001000002000c110080000000000000000000000, 0x4010465028124d20b0480000000000000000000000000) :=
(br 147
(k 5 12 0x8d8172428a1132bba2a534aa88d9560c22645c90223aa3901)
(k 5 11 0x16d1728a80d56115e2e44c890a2a8e95929a40456555))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x10001000002000c110080000000000000000000000, 0x4010464028124d20b0480000000000000000000000000) :=
(br 152
(k 1 1 0xa9)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x10001000002000c110080000000000000000000000, 0x4000464028124d20b0480000000000000000000000000) :=
(br 168
(k 5 9 0x22a11b2bc4c9614749881555dd432c62c51523658527)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x474084652a8125d21f0580000000000000000000000000) :=
(br 77
(k 4 8 0x11501aea196b4553725e46d21)
(k 5 12 0x11d46ca694b25e4cc868d71de4942869080c150d5f2d660d3717a3dc8da2a49585))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x454084652a8125d21f0580000000000000000000000000) :=
(br 177
(k 0 0 0x0)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x454084652a8125d21b0580000000000000000000000000) :=
(br 114
(k 3 4 0x1361dcb194b)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x444084652a8125d21b0580000000000000000000000000) :=
(br 176
(k 0 0 0x0)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x444084650a8125d21b0580000000000000000000000000) :=
(br 149
(k 3 5 0x7b94717a2bd1d)
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x444004650a8125d21b0580000000000000000000000000) :=
(br 167
(k 5 11 0x484b1a2a29a1722bcf716224264c484628b113600abe3bd1b2964bc4852b)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x44400465028125d21b0580000000000000000000000000) :=
(br 147
(k 3 7 0x26650c75a2a584be94d)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x4400465028125d21b0580000000000000000000000000) :=
(br 182
(k 0 0 0x0)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x4400464028125d21b0580000000000000000000000000) :=
(br 152
(k 3 6 0x4354b29e2a49592f)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x4000464028125d21b0580000000000000000000000000) :=
(br 174
(k 4 8 0x30a3048694d1ca4c495961)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x4000464028124d21b0580000000000000000000000000) :=
(br 128
(k 1 1 0x10d)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x11001000002000c010080000000000000000000000, 0x4000464028124d20b0580000000000000000000000000) :=
(br 116
(k 0 0 0x0)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x10011000002000c010080000000000000000000000, 0x4000564068125d20b0580000020000000000000000000) :=
(br 167
(k 5 10 0x1532c64ccb591b1623a454c4cd772ba534b58b125e1721f51b11558ce5)
(k 5 13 0x11523652ca9abe3bc7b92f05655f454a30f725e43c850afa2aa19331d91823a547))

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x10011000002000c010080000000000000000000000, 0x4000564068124d20b0580000020000000000000000000) :=
(br 128
(k 0 0 0x0)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x10011000002000c010080000000000000000000000, 0x4000564068124d20b0580000000000000000000000000) :=
(br 77
(k 5 10 0x18e4342745c8c10ba1f4e52aa4044551b05da3a40485)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x10011000002000c010080000000000000000000000, 0x4000564028124d20b0580000000000000000000000000) :=
(br 146
(k 5 8 0x1262748d88791b2c4bb92f0e513a454a392f10ad4943)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x10001400002000c010080000000000000000000000, 0x6000565028124d20b0580000000000000000000000000) :=
(br 172
(k 4 11 0x266664428a118250d151523948e961)
(k 5 8 0x4cd0d09787d182749d646c2cea99911468e85c8b0a3650c958c721a28ce5))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x10001400002000c010080000000000000000000000, 0x4000565028124d20b0580000000000000000000000000) :=
(br 177
(k 4 10 0x23a454a890a1514748a8b92e2584bd0eb284578d7)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x10001004002000c010080000040000000000000000, 0x400056506a124d20b0580000000080000000000000000) :=
(br 77
(k 5 15 0x2ed7708657ca992b50c5c88d1064cc5588e926908a3)
(k 5 12 0x1162ad210a326654c559431534ac4689d2e408b2acad927484af075a4227c579420a1484c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x10001004002000c010080000040000000000000000, 0x4000565068124d20b0580000000080000000000000000) :=
(br 141
(k 2 2 0x8e8af)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x10001004002000c010080000040000000000000000, 0x4000565068124d20b0580000000000000000000000000) :=
(br 67
(k 5 11 0x12748428cac9211562352b05d8931561851d0f6234729362563b8a1)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x10001000002000c010080020040000000000000000, 0x4000565068524d20b0580102040000000000000000000) :=
(br 151
(k 4 8 0x31501204ae955236908ef)
(k 5 11 0x6083052143c0498ef475874846095d46c11b28e8e8eb14644861176394c704983d40481))

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x10001000002000c010080020040000000000000000, 0x4000565068524d20b0580100040000000000000000000) :=
(br 85
(k 3 6 0x224408931de908e5)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x10001000002000c010080020040000000000000000, 0x4000565068524d20b0580100000000000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4100565068524d20b0580100020080000000000000000) :=
(br 87
(k 4 9 0x2a6908eb25e5446285348ea4249c999554044e8e5)
(k 5 10 0x1562644185590124c3089f04487d2aa9098103284989f2243587714631521474eb))

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4000565068524d20b0580100020080000000000000000) :=
(br 172
(k 4 10 0x81075a9a4758518e55521404548e5)
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4000565068524d20b0580100020000000000000000000) :=
(br 67
(k 4 6 0x2422740c63287713a3e8a1)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4000565068524d20b0580100000000000000000000000) :=
(br 77
closed0_43
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4000565068524d20b0580000000000000000000000000) :=
(br 92
(k 4 11 0x155136a992f11a3ac8796d2ba28521)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x10001000002000c010080000040000000000000000, 0x4000565068124d20b0580000000000000000000000000) :=
(br 138
closed0_40
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x410001000002000c010080000000000000000000000, 0x400056526a124d20b0580000000040000000000000000) :=
(br 77
(k 5 10 0x45449886a9a02321a8a90118a394a5ad62423ac9992750c4352f)
(k 4 7 0x812ba4544cc8a94d25e18253462b52448e5))

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x410001000002000c010080000000000000000000000, 0x4000565268124d20b0580000000040000000000000000) :=
(br 141
(k 3 7 0x22a2651d20231c4d8e5)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x410001000002000c010080000000000000000000000, 0x4000565068124d20b0580000000040000000000000000) :=
(br 149
(k 4 7 0x908af0a191b57c9b860a8e8a8e5)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x10001020002000c010080000000000000000000000, 0x4040565068125d20b0580000000040000000000000000) :=
(br 80
(k 1 1 0xb9)
(k 5 12 0x55816ca754c4c87291520c2428e92750c7592f2662a44ccaf08aa3a3041ee2647d16250c3049b39493))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x24444f6da6a125d20b0580000000040000000000000000) :=
(br 176
(k 4 7 0x54caf9d515329649ce515208e8af0d63bcc13950d)
(k 5 12 0x26622a4485bc6baa62845c8a32c63ac3a477a6649d4f02a8931163945786b4549b))

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4444f6da6a125d20b0580000000040000000000000000) :=
(br 181
(k 5 8 0xcf9ca5443f8d74742de8a8e5115242518c28ad96f485532a258d4f)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4444f65a6a125d20b0580000000040000000000000000) :=
(br 155
(k 5 11 0x24e35cc14845189909b0d67284c98a08e43ce91153963bc4549309d2c651ad60ef61c7296315230561)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4444f6586a125d20b0580000000040000000000000000) :=
(br 149
(k 5 7 0xb58eb28c9987489905d2f46085c8771ae26d6b20515)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x444476586a125d20b0580000000040000000000000000) :=
(br 163
(k 5 11 0x2f42dec195326e4cc2f56b1828a876474a2a4ccc5095a2a6b860c99a2a43d27)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x444476506a125d20b0580000000040000000000000000) :=
(br 151
(k 4 6 0x728811523042426745c9ca5b50d)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x404476506a125d20b0580000000040000000000000000) :=
(br 174
(k 5 8 0x64d213a428c9989998260cb5a2a1722d6745150fa136869ca1ca1826b4508bd45563)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x404456506a125d20b0580000000040000000000000000) :=
(br 161
(k 5 11 0x72ac20afa42c28e90eb17a474ac96315e3dd2b26649d15)
closed0_60)

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x404056506a125d20b0580000000040000000000000000) :=
(br 166
(k 5 8 0x29c4389913a2e449c5e89d1728782864ccb08f29082e4e517a2044ea1e284c5)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4040565068125d20b0580000000040000000000000000) :=
(br 141
closed0_53
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4040565068124d20b0580000000040000000000000000) :=
(br 128
(k 3 6 0x1164083d2ba23521)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x10001000002000c010080000000000000000000000, 0x4000565068124d20b0580000000040000000000000000) :=
(br 170
closed0_52
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x1000002000c01008c000040000000000000000, 0x4001020028124d20b0480000120000000000000000000) :=
(br 162
(k 5 9 0x194931722a4454892421240aa5e8449432f24f51d11d24e20d01256c089d)
(k 5 10 0x11515225e908490c3a262ce25e9092620d8f113256425812662a65742e52156c4cc2a4d125680925))

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x1000002000c010084000040000000000000000, 0x4001020028124d20b0480000120000000000000000000) :=
(br 87
closed0_66
(k 4 9 0x359160d110f1c4329210f71ac9311a1d487))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x1000002000c010084000040000000000000000, 0x4001020028124d20b0480000020000000000000000000) :=
(br 80
(k 2 3 0x212454af)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x1000002000c010084000040000000000000000, 0x4001020028124d20b0480000000000000000000000000) :=
(br 77
(k 3 5 0x498752bc4f881)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x100000000001000002000c010080100040000000000000000, 0x4001020028124d28b0480004040000000000000000000) :=
(br 144
(k 4 10 0x11b1ec2b88d51423457a2a4246288487f2664f961)
(k 5 8 0x23615ccc9850871468a88d13322a21c5194121e958c5))

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x100000000001000002000c010080100040000000000000000, 0x4001020028124d20b0480004040000000000000000000) :=
(br 119
(k 1 1 0x14d)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x1000002000c010080100040000000000000000, 0x4001020028124d20b0480004040000000000000000000) :=
(br 192
closed0_71
(k 4 10 0x1da2a4bc1dc8491527c608a9156494778b9))

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x1000012000c010088000040000000000000000, 0x4001020028124d20b0480004140000000000000000000) :=
(br 192
(k 5 11 0x12723653d452664dc9e94d15628653c93937156458af94335a4cd2b)
(k 5 8 0x999092d25741b515c608ab4855518725e4acc50a1a424ac8b))

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x1004002000c010088000040000000000000000, 0x402102226a125d20b0480004140000000000000000000) :=
(br 79
(k 3 4 0x3dc499131211a24c465)
(k 5 9 0x1270d65754123a4c458d7708997a17a3949b8ee4c56b11324e34444c6893122d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x1004002000c010088000040000000000000000, 0x400102226a125d20b0480004140000000000000000000) :=
(br 169
(k 3 4 0xb92628995d)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x1004002000c010088000040000000000000000, 0x400102026a125d20b0480004140000000000000000000) :=
(br 153
(k 4 6 0xd6344989810c093ea18ab)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x1004002000c010088000040000000000000000, 0x400102006a125d20b0480004140000000000000000000) :=
(br 149
(k 4 5 0x9888e95f27c4683c8f70c127c83)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x1004002000c010088000040000000000000000, 0x4001020068125d20b0480004140000000000000000000) :=
(br 141
(k 4 11 0x448c50ec9315620cbd0f221c9992b)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x1040002000c010088000040000000000000000, 0x4001420068525d20f0480004140100000000000000000) :=
(br 73
(k 4 8 0x548c10c10fa554388c546c8489b)
(k 5 10 0x17226c518c548417a3bca88c544c9b93354c1068d9134bc2365d8c50d628d2b))

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x1040002000c010088000040000000000000000, 0x4001020068525d20f0480004140100000000000000000) :=
(br 162
(k 4 9 0x2e4629790f71c54f30a4ac608a189b27a4ad81)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020068525d20f0480004140100000000000000000) :=
(br 142
closed0_80
(k 5 10 0x5749e81248b1365d83e89b24c4bc418931614f4c50c115649c6889355444c3e8bb1522642487712631545))

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020068525d20b0480004140100000000000000000) :=
(br 114
(k 4 7 0xd63ba5e518830ab10e5d893)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020068525d20b0480004140000000000000000000) :=
(br 68
(k 5 13 0x484a88c10a28830a1b3a63c55883484167605453bc09e1acbd156459261263bc9925626d1b)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020068125d20b0480004140000000000000000000) :=
(br 138
closed0_78
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020028125d20b0480004140000000000000000000) :=
(br 146
(k 5 9 0x449150ee28c729090834ac9881dc710e524c448a91334558f)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x1000002000c010088000040000000000000000, 0x4001020028124d20b0480004140000000000000000000) :=
(br 128
closed0_73
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000f1d0024000000000000000) :=
(br 151
(k 4 7 0x12b3147b868b1e24c87913)
(k 5 13 0x1151ca0e522a56c308750bea79612565c85c9a211d3147b89311a84815c8e8e21ac3b92b0ca60545))

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000f1d0004000000000000000) :=
(br 65
(k 2 2 0x194c5)
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000d1d0004000000000000000) :=
(br 85
(k 4 10 0xea0f745472909106459722ec49887)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000d1c0004000000000000000) :=
(br 76
(k 5 14 0xf70d628c328e51d65c87712620c1942e48a98a1dc81262172688c1)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000d140004000000000000000) :=
(br 79
(k 0 0 0x0)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000c140004000000000000000) :=
(br 84
(k 0 0 0x0)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b048000c140000000000000000000) :=
(br 62
(k 5 13 0xb0ca8e97615c2ec9f0ab0ca4986109f1dc6289905d92f124d106b13e26489)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x1000002000c010080000040000000000000000, 0x4001020028124d20b0480004140000000000000000000) :=
(br 87
closed0_86
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x1000002000c010480002000800000000000000, 0x4001028028124d20b0480000000044000000000000000) :=
(br 134
(k 3 4 0x27c9991508b23a54c87)
(k 5 13 0x35c394c792520410953c978792047585713e35d1312f0d71211823954d53c4fa1e22a998458c10ea21c89))

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x1000002000c010480002000800000000000000, 0x4001020028124d20b0480000000044000000000000000) :=
(br 155
(k 3 6 0x2a42b8a30a115425865)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x1000002000c010480002000800000000000000, 0x4001020028124d20b0480000000040000000000000000) :=
(br 62
(k 3 5 0x848e510d30445899)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x1000002000c010080002000800000000000000, 0x4001020028124d20b0480000000040000000000000000) :=
(br 94
closed0_97
(k 4 6 0x20245426c36a1a3045484549d2a248535))

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x1000002000c010088020000800000000000000, 0x4001020028124d20b0480000002040002000000000000) :=
(br 192
(k 5 11 0x6b4ac75953266484898ef1711332566b8e54d41946289d1caa2937)
(k 5 10 0x10d0ca3c8c124a1d4628e5113424272869091463949d))

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x1000002000c010080020000800000000000000, 0x4001020028124d20b0480000002040002000000000000) :=
(br 87
closed0_99
(k 5 8 0x1211621844e8ef16b18a28d0d1131ae264418a318a48535))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x1000002000c010080020000800000000000000, 0x4001020028124d20b0480000002040000000000000000) :=
(br 49
(k 0 0 0x0)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x1000002000c010080000004800000000000000, 0x4001020028124d20b0480000122040002000000000000) :=
(br 87
(k 5 11 0x1532a22024cd3116213544c86887162c093a3021d46291205b2ec8d13215344c8b)
(k 4 11 0x16124a4686893e5ac438c5112264198a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x1000002000c010080000004800000000000000, 0x4001020028124d20b0480000022040002000000000000) :=
(br 80
(k 4 7 0x2f4434908e917a13a2bc7b4d443525)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x1000002000c010080000004800000000000000, 0x4001020028124d20b0480000022040000000000000000) :=
(br 49
(k 2 2 0x4f899)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x1000002000c010080000080800000000000000, 0x4001020028124d20b0480000922044000000000000000) :=
(br 87
(k 5 12 0x57c848da28c75814656c430962ec41b1e9784e8e521a9385488b1769082aa5625e2ec6b)
(k 4 5 0x1322b4448108eb2ec494a9))

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x1000002000c010080000080800000000000000, 0x4001020028124d20b0480000822044000000000000000) :=
(br 80
(k 5 11 0x44c978938ef2964bc5490f17a21227493a1a22a13a86ab62186b)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x1000002000c010080100000800000000000000, 0x4001020028124d20b04800008220e6000000000000000) :=
(br 107
(k 1 1 0xa9)
(k 5 10 0x274519010ef0aa1745882a91508644d8f234454928a31154cc1549f12f0af1de1542e91a6744f87f54ceb))

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x1000002000c010080100000800000000000000, 0x4001020028124d20b04800008220e4000000000000000) :=
(br 61
(k 5 12 0x10d2026048a95e35c5e8a90d60c22748926209d35c81)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x1000002000c010080100000800000000000000, 0x4001020028124d20b04800008220c4000000000000000) :=
(br 65
(k 4 9 0x3bc5e8a925e13522a1825bc808a963d0d0ea578e9)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x1000002000c010088000100800000000000000, 0x4001020028124d20b04800009220e4000000000000000) :=
(br 78
(k 2 3 0x202868ef)
(k 5 16 0x3449095d24a8a8e92022a87528c4584b2a60c23d849cc99466282ec5524a1e44c8ac90128d0d))

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x1000002000c010088000000800000000000000, 0x4001020028124d20b04800009220e4000000000000000) :=
(br 68
closed0_110
(k 5 8 0x1ae1d4608bd09f234404991532b435c778b113228c9d))

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x1000002000c010088000000800000000000000, 0x4001020028124d20b04800009220c4000000000000000) :=
(br 65
(k 4 10 0x1763a42a91a1843c8ad0ea0aa448a3)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b04800009220c4000000000000000) :=
(br 87
closed0_112
(k 3 6 0x3149913e2ec518a9))

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b04800008220c4000000000000000) :=
(br 80
closed0_109
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b0480000822044000000000000000) :=
(br 67
closed0_106
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b0480000022044000000000000000) :=
(br 83
(k 4 6 0x1090938ba0f222c8aa1a224bd)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b0480000022040000000000000000) :=
(br 62
closed0_104
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x1000002000c010080000000800000000000000, 0x4001020028124d20b0480000002040000000000000000) :=
(br 77
closed0_101
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x100000000001000002000c010088040000000000000000000, 0x4001422028124d20b0480000000040800000000000000) :=
(br 149
(k 4 8 0x1d63bcb18e52f63065ac558f728c8091b)
(k 5 11 0x35c7788aa1a3dc22a869351d69b8e920246c5484689b3944345197728639527))

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x100000000001000002000c010088040000000000000000000, 0x4001420028124d20b0480000000040800000000000000) :=
(br 153
(k 4 9 0xa091326286859236404548e9)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x100000000001000002000c010088040000000000000000000, 0x4001020028124d20b0480000000040800000000000000) :=
(br 162
(k 4 10 0x3a47793e5dc8d8a92b649ca08e5)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x1000002000c010088040000000000000000000, 0x10004001020068524d21b0480000000040800000000000000) :=
(br 147
(k 3 7 0x21a39499a6226c5691b)
(k 5 14 0x3146d09b4f45694d0b2146ae8a115229a3bc104e52aa869010a09314353323627240535))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x1000002000c010088040000000000000000000, 0x10004001020028524d21b0480000000040800000000000000) :=
(br 146
(k 2 3 0x4cc7591b)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x1000002000c010088040000000000000000000, 0x10004001020028524d20b0480000000040800000000000000) :=
(br 116
(k 0 0 0x0)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x1000002000c010088040000000000000000000, 0x10004001020028124d20b0480000000040800000000000000) :=
(br 138
(k 4 8 0x13e3949392b2364c4508ad)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x1000002000c010088040000000000000000000, 0x4001020028124d20b0480000000040800000000000000) :=
(br 192
closed0_121
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x1000002000c010080040000000000000000000, 0x4001020028124d20b0480000000040800000000000000) :=
(br 87
closed0_126
(k 5 13 0x1512342b9411824e51518a2661b4409151828690115222a434b08638a94e46291b1de9a8b1))

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x1000002000c010080002005000000000000000, 0x4001020028124d20b0480000060048800000000000000) :=
(br 87
(k 5 11 0x1ac4484248091b53c4489ca3a6283a4bd1624d49c89921a3282d1820651123044591b63d25)
(k 4 8 0x898e91ae2ed210e211253899))

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x1000002000c010080002004000000000000000, 0x4001420028124d20f0480000060049800000000000000) :=
(br 154
(k 3 4 0xc228480981)
(k 5 13 0x1822acaa90d0ab2aa44d9d1096044c88492510d0890ea4e5212122126292563cc08d10ca578a1))

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x1000002000c010080002004000000000000000, 0x4001020028124d20f0480000060049800000000000000) :=
(br 162
(k 5 12 0x18222c578e90a11d2205130e22a88924a19421e74815e2ad1d224a790121e28461182c08d1)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x1000002000c010080002004000000000000000, 0x4001020028124d20b0480000060049800000000000000) :=
(br 114
(k 3 4 0x7b89f1330ca578d1)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x1000002000c010080002004000000000000000, 0x4001020028124d20b0480000060048800000000000000) :=
(br 60
closed0_128
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x1000002000c010080002004000000000000000, 0x4001020028124d20b0480000060040800000000000000) :=
(br 63
(k 0 0 0x0)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x1000002000c010080002080000000000000000, 0x40010200281e4d20b0480000160044800000000000000) :=
(br 87
(k 5 10 0xa61ac7594b0759dec08bd25e8990907118a2241c51513222a328424832ad1b)
(k 5 13 0xad1ca31428a31472a3644c68865474928e90ad152236aa8e50ea4d462a4229e29c5d8a31568a889))

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x1000002000c010080002080000000000000000, 0x40010200281e4d20b0480000060044800000000000000) :=
(br 80
(k 4 5 0x2124548d826a54a3628d81)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x1000002000c010080002080000000000000000, 0x40010200281a4d20b0480000060044800000000000000) :=
(br 134
(k 4 5 0x2a42a4a311d1b42a41e45497a3bd2f)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x1000002000c010080002080000000000000000, 0x4001020028124d20b0480000060044800000000000000) :=
(br 135
(k 4 10 0x549025686ba3a29c9790d142224bd)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x1000002800c010080002000000000000000000, 0x4001022028124d20b04800020600e4800000000000000) :=
(br 141
(k 4 6 0x8a9350bd1de345451971de3585f)
(k 5 11 0xaf91504f8bd0d68a8c1604688ef2242643888911a1d4ad10128a3952f))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x1000002800c010080002000000000000000000, 0x4001020028124d20b04800020600e4800000000000000) :=
(br 153
(k 3 5 0x135182604a28e5)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x1000002800c010080002000000000000000000, 0x4001020028124d20b04800000600e4800000000000000) :=
(br 85
(k 2 2 0x3a915)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x1000002800c010080002000000000000000000, 0x4001020028124d20b04800000600c4800000000000000) :=
(br 65
(k 5 9 0xa985dd71182998ab23622646d4b0e54bc514608ab22a39581)
closed0_140)

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x1000002000c010082002000000000000000000, 0x4001020028124da0b04800008600c4800000000000000) :=
(br 141
(k 4 7 0x17a24a2648a88b0e21d4af)
(k 5 8 0x22a909091531d24d5811a22b4075424bd1ca4052f04195e21a20ca88c160533))

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x1000002000c010088002020000000000000000, 0x400102002a124da0b04800029600c4800000000000000) :=
(br 134
(k 5 8 0x4e4b08c111a2a40c56055f11a4c54b06b23a1e48a8a795f0f252c98aa689807d8f15917a4488d0ce17d2f)
(k 5 12 0xad07922a2a49784755f29e4543c92f15236a263942d901))

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x21000002000c010088002000000000000000000, 0x400102082a124da0b04800069600e4800000000000000) :=
(br 192
(k 5 10 0x8683050d17a50d4f57d151530aa09c953454b08e91b43c8bd194c5)
(k 5 9 0x13103bd5b27c2793165c57c8e9311dea9862cc55dc13e0dc2796757c6b))

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x402102a82a124da0b04800069600e4800000000000000) :=
(br 181
(k 4 7 0x212629151a211d4849a8d115245465)
(k 5 9 0x2f6584a6818aa68c14848496124aa5811a74961182909690bb51543))

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102a82a124da0b04800069600e4800000000000000) :=
(br 169
(k 4 8 0x869451d615c890449674e4a894515277931)
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102282a124da0b04800069600e4800000000000000) :=
(br 155
(k 5 10 0x12117a44c485431d65444543c8ef02353935c7590156c8498ac08d1)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102082a124da0b04800069600e4800000000000000) :=
(br 153
closed0_144
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102002a124da0b04800069600e4800000000000000) :=
(br 151
(k 5 10 0x890869123940aca1a448d11cada8d60c511286abac7931)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102002a124da0b04800029600e4800000000000000) :=
(br 86
(k 4 10 0x1d244d15212368711124bc46875)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x1000002000c010088002000000000000000000, 0x400102002a124da0b04800029600c4800000000000000) :=
(br 65
closed0_143
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x1000002000c010080002000000000000000000, 0x400102002a124da0b04800029600c4800000000000000) :=
(br 87
closed0_151
(k 5 10 0x18a45422a425135143048aa6604095a8a8652c21d49a8c5484424eb))

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x1000002000c010080002000000000000000000, 0x400102002a124da0b04800028600c4800000000000000) :=
(br 80
(k 4 10 0x2a63bc54a9e224315813ac2c4778a315c8090d)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x1000002000c010080002000000000000000000, 0x4001020028124da0b04800028600c4800000000000000) :=
(br 141
(k 5 13 0x2f47788b0c50a29691d6a988d26a8a8b10d108993d2f5451828e9010c508eb023bd4548421263cbd4bcaf)
closed0_153)

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x1000002000c010080002000000000000000000, 0x4001020028124da0b04800008600c4800000000000000) :=
(br 85
closed0_142
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x1000002000c010080002000000000000000000, 0x4001020028124da0b04800000600c4800000000000000) :=
(br 83
(k 4 8 0x1821ac8688688922a3c9332f4588a3)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x1004002000c010080010000000000000000000, 0x4001021028124d20b0480001042041800000000000000) :=
(br 87
(k 4 10 0x44c519272562ac0d121a5646d182c798125644875)
(k 5 10 0x20c5589b1460d125620cb91d611315a358eb00a8c52e4891064584598e5e8c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x1000002000c010080010000000000000000000, 0x4001021028124d20b0480001042041800000000000000) :=
(br 138
closed0_157
(k 5 19 0x28c3288490f0ce2344187d102124c51ee22634446c60b02a28eb18e224394af2022843a935))

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x1000002000c010080010000000000000000000, 0x4001021028124d20b0480001042040800000000000000) :=
(br 60
(k 3 6 0x3047b93522a3ac1f4af)
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x1000002000c010080010000000000000000000, 0x4001021028124d20b0480000042040800000000000000) :=
(br 84
(k 4 8 0x8e93d0ca35c7b9351351ca5787f)
closed0_159)

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x1000002000c010080010000000000000000000, 0x4001020028124d20b0480000042040800000000000000) :=
(br 152
(k 4 9 0xf21f4f710e5795506d2121e4bd0fe22a4bc75)
closed0_160)

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x141000002000c010088000000000000000000000, 0x4001020028124d20b0480001052040800000000000000) :=
(br 192
(k 5 12 0x2c4a88a12422b4868959692be4cc86aa62f2b5a2a49c7291b)
(k 4 10 0x15316216d2b2d696b15954d1521a49c7291b))

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x141000002000c010080000000000000000000000, 0x4001020028124d20b0480001052040800000000000000) :=
(br 87
closed0_162
(k 2 3 0x18e18515))

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4011430028124d20b0480001152040800000000000000) :=
(br 87
(k 5 12 0x14b27ca98ad17611a22c308d140467450cb486b26626cad1d28a8e524a1ee8d90d)
(k 5 12 0x1270d1046850c9f29c9891b2263dc8b2b5150f715a7490d))

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4011430028124d20b0480001052040800000000000000) :=
(br 80
(k 3 6 0x286136568e94548090d)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4001430028124d20b0480001052040800000000000000) :=
(br 168
(k 5 10 0x2565a4569211d63443943a47baa60eb4558f2f418e2bcad1cac082f45795a8d925)
closed0_165)

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4001030028124d20b0480001052040800000000000000) :=
(br 162
(k 5 9 0x54c4f87b95a21c3da2a3a44682a6a78651360af22c638a10fe56a2a39581)
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4001020028124d20b0480001052040800000000000000) :=
(br 156
closed0_163
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x41000002000c010080000000000000000000000, 0x4001020028124d20b0480000052040800000000000000) :=
(br 84
(k 5 10 0x2344f8bb162908712bc17ad286d1424942bc3587f14e35d394348d8e5)
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x11000002000c010088000000000000000000000, 0x4001424028124d20b0480000152040800000000000000) :=
(br 67
(k 3 5 0xa91461ac418ad)
(k 5 13 0x4042aca997723611554c419131562a58117a45875058a2a1d47287d26c46c8a99d494256434b91a22f4a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x11000002000c010080000000000000000000000, 0x4001424028124d20b0480008152040800000000000000) :=
(br 81
(k 4 7 0x22a1552a48a94321c928eb)
(k 5 13 0x4548790e5380ea568c11ca4951521a13e554928ad52c9e8e92261ca5549e8bb2a48b))

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x11000002000c010080000000000000000000000, 0x4001424028124d20b0480000152040800000000000000) :=
(br 87
closed0_170
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x11000002000c010080000000000000000000000, 0x4001424028124d20b0480000052040800000000000000) :=
(br 80
(k 4 8 0x4cc438898ad604638bd0bd56492901)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x11000002000c010080000000000000000000000, 0x4001024028124d20b0480000052040800000000000000) :=
(br 162
(k 5 11 0x4aca68d11822b4ae9251d244c8a8638bd05e942204c115239581)
closed0_173)

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x100000000001000002000c010088020000000000000000000, 0x24001025028124d20b0480000852040800000000000000) :=
(br 162
(k 4 10 0x4589f1562e4894848089091b4ac628e5)
(k 5 13 0x89a2a39412d431560e5106154bb2262b4b7aa65dc8d84842d8a360d270484898ca2b45ca2a998ef))

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x100000000001000002000c010088020000000000000000000, 0x4001025028124d20b0480000852040800000000000000) :=
(br 181
(k 0 0 0x0)
closed0_175)

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x1000002000c010088020000000000000000000, 0x10004001025028124d20b0480000852040800000000000000) :=
(br 69
(k 3 6 0x688ef1ca4ac8d86b)
(k 5 10 0x31432a423bc6883e9ca46c394395550e51463455d1de86875047462a1a4249f16246d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x1000002000c010088020000000000000000000, 0x4001025028124d20b0480000852040800000000000000) :=
(br 192
closed0_176
closed0_177)

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x1000002000c010080020000000000000000000, 0x4001025028124d20b0480000852040800000000000000) :=
(br 87
closed0_178
(k 5 11 0xe2304c716231490a2a0408c1454c7242a2818a338a31028aa1a28a308ef))

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x1000002000c010080020000000000000000000, 0x4001025028124d20b0480000052040800000000000000) :=
(br 83
(k 0 0 0x0)
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x100000000081000002000c010080000000000000000000000, 0x4021a25028124d20b0480000172040800000000000000) :=
(br 87
(k 5 11 0x22cad8518ab2265dcb58c284855f24e3049f504a88ad454778e5)
(k 4 8 0x848a307d0e22344098a22458c60a2a0c145533))

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x100000000081000002000c010080000000000000000000000, 0x4021a25028124d20b0480000072040800000000000000) :=
(br 80
(k 5 7 0x1d63dabe0c15056b15a30a4ac56a72226584a68b58ef4e4c5)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x100000000081000002000c010080000000000000000000000, 0x4021825028124d20b0480000072040800000000000000) :=
(br 161
(k 5 8 0x5dcc51565c444c8685e89c98a3bca6912c29611ab2b631cad)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x100000000081000002000c010080000000000000000000000, 0x4001825028124d20b0480000072040800000000000000) :=
(br 169
(k 5 8 0x29cad93318e3bc548a11151d63bc455331151763bd432262b4af)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x100000000081000002000c010080000000000000000000000, 0x4001025028124d20b0480000072040800000000000000) :=
(br 163
(k 4 6 0x1ca45416228c5ea2a50901)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x81000002000c010080000000000000000000000, 0x10004001025028124d20b0480000072040800000000000000) :=
(br 161
(k 4 6 0xe5226b088922a113454ad)
(k 5 12 0x2c2504958a13145d85f05087b53cb0a262b45385d8c510218c53aa621e45489))

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x81000002000c010080000000000000000000000, 0x4001025028124d20b0480000072040800000000000000) :=
(br 192
closed0_185
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x400000000000001400002000c010480000000000000000000000, 0x400102d028324d20b0480000072040800000000000000) :=
(br 161
(k 3 4 0x46c8692f0e522a31509)
(k 5 10 0x23a35c518b90e546c868314a34248a85094b1821827492f18318a84a8a23645541))

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x400000000000001400002000c010480000000000000000000000, 0x400102d028124d20b0480000072040800000000000000) :=
(br 137
(k 0 0 0x0)
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x1400002000c010480000000000000000000000, 0x4000000400102d028124d20b0480001072040800000000000000) :=
(br 174
(k 3 6 0x8491b22a4cc448eb)
(k 5 10 0x13e29c3e8e513d5c431c75ac222a395411422124543294614321e8a8e523a46c315092c22b551))

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x1400002000c010480000000000000000000000, 0x4000000400102d028124d20b0480000072040800000000000000) :=
(br 84
(k 3 5 0x438a343c41933)
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x1400002000c010480000000000000000000000, 0x400102d028124d20b0480000072040800000000000000) :=
(br 206
closed0_189
closed0_191)

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x1400002000c010080000000000000000000000, 0x400102d028124d20b0480000072040800000000000000) :=
(br 94
closed0_192
(k 4 12 0x13318a4f8ab142868eb16246c848729091168a8a9))

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x100000004001000002000c010088000000000000000000000, 0x400112d068124d20f0480000072040800000000000000) :=
(br 149
(k 4 9 0x3a4ae969266a7a2a404548ef)
(k 5 9 0x24e54c5693e13e5dc6fc44d532f5150908c11de899274743053315208b18501))

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x100000004001000002000c010480000000000000000000000, 0x400112d068124d20f0480009072040800000000000000) :=
(br 144
(k 5 10 0x11510245aa65dcb588a91d24e5dd4307b9d2518358ad5345351b)
(k 4 8 0x21e7591d0ad0bb1462b4a12e222619c51aa230515))

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x100000004001000002000c010480000000000000000000000, 0x400112d068124d20f0480008072040800000000000000) :=
(br 84
(k 0 0 0x0)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x100000004001000002000c010080000000000000000000000, 0x400112d068124d20f0480008072040800000000000000) :=
(br 94
closed0_196
(k 4 7 0x2e5151772a646d210550da3046ba563bc35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x100000004001000002000c010080000000000000000000000, 0x400112d068124d20f0480000072040800000000000000) :=
(br 87
closed0_194
closed0_197)

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x100000004001000002000c010080000000000000000000000, 0x400112d068124d20b0480000072040800000000000000) :=
(br 114
(k 3 6 0x23a4588d1528d8af)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x100000004001000002000c010080000000000000000000000, 0x400102d068124d20b0480000072040800000000000000) :=
(br 160
(k 5 14 0xa31022b45084e5132362a631c4092728e2268da9e1943228993323656a2a0ad266c2a3a2a4958e5)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x6001000002000c010080000000000000000000000, 0x1000400102d068124d20f0480000072040804000000000000) :=
(br 84
(k 1 1 0xa7)
(k 5 11 0x8d86289785588221cbb2de3dc31ca353c0828a9a20424f70c21c48b18e2a95a2d6314644bea2a46d2b))

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x6001000002000c010080000000000000000000000, 0x1000400102d068124d20f0480000072040800000000000000) :=
(br 50
(k 0 0 0x0)
closed0_201)

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x6001000002000c010080000000000000000000000, 0x1000400102d068124d20b0480000072040800000000000000) :=
(br 114
(k 3 7 0x2a24ad0923a234388c1)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x4001000002000c010080000000000000000000000, 0x1000420122d068324d20b0480000072040800000000000000) :=
(br 81
(k 4 7 0x49cb7887b06212474a68af4acaa8e9)
(k 5 12 0x628c14ac6894d15a8491524e3a41ee29c7588d15e2b45490f4742b46096f24243c75a2a3a553))

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x4001000002000c010080000000000000000000000, 0x1000420122d068124d20b0480000072040800000000000000) :=
(br 137
(k 4 8 0x484688a3182454344a10652a454cad)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x4001000002000c010080000000000000000000000, 0x1000400122d068124d20b0480000072040800000000000000) :=
(br 173
(k 4 9 0x204508a724e2b4448688ad11222648553454548e5)
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x4001000002000c010080000000000000000000000, 0x1000400102d068124d20b0480000072040800000000000000) :=
(br 161
closed0_203
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x4001000002000c010080000000000000000000000, 0x400102d068124d20b0480000072040800000000000000) :=
(br 192
closed0_200
closed0_207)

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x1000002000c014080100000000000000000000, 0x400547d068124d20b0480001072048800000000000000) :=
(br 176
(k 4 12 0x11a5185107a1545d8750e23bc28c41a1a21d09)
(k 5 7 0x4ac9395e36824887454408a98871de15e28c5ea5620471))

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x1000002000c014080100000000000000000000, 0x400546d068124d20b0480001072048800000000000000) :=
(br 156
(k 4 6 0x13e12b4348310e2244ac5f4b595343581)
closed0_209)

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x1000002000c014080100000000000000000000, 0x400546d068124d20b0480001072040800000000000000) :=
(br 63
(k 3 4 0x10628c438eb)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x1000002000c014080100000000000000000000, 0x400542d068124d20b0480001072040800000000000000) :=
(br 158
(k 2 2 0x2bc9f)
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400553f068124d20b0484001072040800000000000000) :=
(br 161
(k 5 10 0x15e3a4182c08bd5648682bc438891745cad23445680fe2ed815a4afaa613e344b1)
(k 4 9 0x54c56842456a5656cb190f236c08c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400553d068124d20b0484001072040800000000000000) :=
(br 153
(k 3 4 0xc750c8d969)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400543d068124d20b0484001072040800000000000000) :=
(br 160
(k 4 8 0x6390d154544485272363054f0af2b45c8d1)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400542d068124d20b0484001072040800000000000000) :=
(br 156
(k 5 12 0xa79332562b48d86390d05c87f21e21d0d18ea792b236176225470c72b581)
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400542d068124d20b0480001072040800000000000000) :=
(br 98
closed0_212
closed0_216)

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400542d068124d20b0480000072040800000000000000) :=
(br 84
(k 0 0 0x0)
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x1000002000c010080100000000000000000000, 0x400142d068124d20b0480000072040800000000000000) :=
(br 166
(k 0 0 0x0)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x1004002000c010088000000000000000000000, 0x400142d06a124d20b0480006372040800000000000000) :=
(br 153
(k 5 10 0x898eb23a1590ae4488d1d650c5da9e49c44c588ad95348581)
(k 4 8 0x1acb595329e3ac182242cf8aa1ac68a262869395d))

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x1004002000c010088000000000000000000000, 0x400142d06a124d20b0480006172040800000000000000) :=
(br 81
(k 5 10 0x242b583ddb52de50caea5649c112234868d14e4a097717a50d33)
closed0_220)

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x1004002000c010088000000000000000000000, 0x400142d068124d20b0480006172040800000000000000) :=
(br 141
(k 0 0 0x0)
closed0_221)

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x1004002000c010088000000000000000000000, 0x400142d068124d20b0480002172040800000000000000) :=
(br 86
(k 4 7 0x1b5212564493e1121c43588d236458d1)
closed0_222)

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x1004002000c010088000000000000000000000, 0x400142d068124d20b0480000172040800000000000000) :=
(br 85
(k 3 4 0x13922c5e91b)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x1000002000c010088000000000000000000000, 0x400142d068524d20b0480004372040c00000000000000) :=
(br 98
(k 5 8 0x8b22608b14c4191a8490102c8b94850d05758143489)
(k 5 11 0x90a26044a262e52117604e1ed390418874345895254455b1e09f0ae468548b960423454a122c4e5))

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x1000002000c010088000000000000000000000, 0x400142d068524d20b0480004372040800000000000000) :=
(br 58
(k 2 3 0x50c21883)
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x1000002000c010088000000000000000000000, 0x400142d068524d20b0480000372040800000000000000) :=
(br 86
(k 3 4 0x23a2248d875)
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x1000002000c010088000000000000000000000, 0x400142d068524d20b0480000172040800000000000000) :=
(br 81
(k 5 8 0x8691d1ca2c43090103062b98aaea121d257480909045a1a9c82421d50d17a4ad8f55479)
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x1000002000c010088000000000000000000000, 0x400142d068124d20b0480000172040800000000000000) :=
(br 138
closed0_224
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x1004002000c010080000000000000000000000, 0x400146d068124d20b0481008172040800000000000000) :=
(br 161
(k 5 11 0x146474ac98109392b28c4f8796747103588918e1843a8ab10e4595a11b1ee5694e2ee51cd7)
(k 5 9 0x51a4e54c5591b14e2b41462ac8d8e215322cad2c6a3933))

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x1004002000c010080000000000000000000000, 0x400146d068124d20b0480008172040800000000000000) :=
(br 96
(k 0 0 0x0)
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x404146d068524d20b0480008172040800000000000000) :=
(br 98
(k 5 10 0x13e8e90d0d713e95851a9e21220c8d9335752128222443481)
(k 5 11 0x234484548fa27c0474ac9389f29ab094e12b2822349985ca86b08c10439162354d2ba8d90f))

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x400146d068524d20b0480008172040800000000000000) :=
(br 170
(k 5 10 0x551a918258454a265a4a88a58ad0bb18a8d969674ae8e5)
closed0_232)

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x400146d068124d20b0480008172040800000000000000) :=
(br 138
closed0_231
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x400142d068124d20b0480008172040800000000000000) :=
(br 158
(k 2 3 0x35c44955)
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x400142d068124d20b0480000172040800000000000000) :=
(br 87
closed0_229
closed0_235)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x1000002000c010080000000000000000000000, 0x4000020028124d20b0480000000000000000000000000) :=
(br 164
(br 158
closed0_2
(br 162
closed0_16
(br 154
(k 5 12 0x938af09f26c68a2a5844dc4996b1d650c999d253458c9991b2a24c446b022a486901)
(br 104
closed0_19
(br 160
closed0_31
(br 152
closed0_35
(br 146
closed0_37
(br 66
closed0_49
closed0_65))))))))
(br 66
(br 86
closed0_69
(br 78
(k 5 10 0xa98872be234c71de3142667292b22614624c9992723644c54b02404af)
(br 80
closed0_72
closed0_94)))
(br 59
(br 73
closed0_98
closed0_118)
(br 78
closed0_127
(br 73
(br 77
(k 5 16 0x1820651824f8d11ca4241e410d26e2b4468e94549f194848c12362ac72b0257863)
(br 62
closed0_133
(br 67
closed0_137
(br 123
closed0_141
closed0_156))))
(br 76
closed0_161
(br 154
closed0_169
(br 152
closed0_174
(br 77
closed0_180
(br 155
closed0_187
(br 146
closed0_193
(br 162
closed0_208
(br 80
closed0_219
closed0_236)))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x40001002000c010002820000000000000000000, 0x1140024d28b04840800c0008000000000000000) :=
(br 157
(k 5 9 0xbe31c3984887d11d29431d6b5d45cd5112b4e49093f)
(k 5 11 0xb484a83d8b1335630731221f443a3a1222564bcd901d4911b24a92f14a9993f202868b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x40001002000c010002820000000000000000000, 0x1140024d28b0484080080008000000000000000) :=
(br 78
(k 4 8 0x6390106727a504439014548d92f)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x40001002000c010002820000000000000000000, 0x140024d28b0484080080008000000000000000) :=
(br 152
(k 5 9 0x2be8a93725e46c730638ce4348d87d27a488809691b219d3f13f0248d91eccd27a4bc9d)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x40001002000c010002820000000000000000000, 0x140024d28b0484080080000000000000000000) :=
(br 63
(k 0 0 0x0)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x50001002000c010002020000000000000000000, 0x140024d28b0484080880000000000000000000) :=
(br 74
(k 5 9 0xe651c9f9b227e4e863ad22c428e9d91b08098e24c6ca7e0e631c808b14dc75a2a0a246c3e8b11d64f491)
(k 5 10 0xcd1152063ac8098e2bc688a990316234451c63a7646c3353721a4bc9d))

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x240001002000c010002020000000000000000000, 0x1950024d28b0484080880000000000000000000) :=
(br 78
(k 4 9 0x58c9b87326624c2ba9989354c5890107d0e64052b)
(k 5 13 0x2064748092b18e0498b9604b58b111e8a849a3aba854c9118e36499aa24fc688af))

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x40001002000c010002024000000000000000000, 0x21950024d28b0484080880000000000000000000) :=
(br 72
(k 4 7 0xeb4548d8818d60de0fc6c8672829991d)
(k 5 10 0x338668eb364959011261031262887d034a660834f4a4a364fceb2824e8a391b2c43351d))

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x21954024d28b0484080884000000000000000000) :=
(br 107
(k 3 6 0x11b1ecd933443901)
(k 5 17 0x8a82748d83f132638470fe21c5cc670de3d87d16224c2c62c468a661a28d9d62bc344b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x21950024d28b0484080884000000000000000000) :=
(br 142
(k 2 3 0x31c588d1)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x21950024d28b0484080880000000000000000000) :=
(br 74
closed1_6
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x1950024d28b0484080880000000000000000000) :=
(br 157
closed1_5
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x1940024d28b0484080880000000000000000000) :=
(br 144
(k 5 10 0x3346309e2849e85098e3644cca50488a131c688af4ec2441986902098e6c91d16224c95)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x1140024d28b0484080880000000000000000000) :=
(br 151
(k 5 9 0xeb27416246c9f92210319aa393f26e4e87590e40495)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x140024d28b0484080880000000000000000000) :=
(br 152
closed1_4
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x140024d28b0484080080000000000000000000) :=
(br 83
closed1_3
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x140024d28b0484080000000000000000000000) :=
(br 79
(k 5 13 0x9f86713218c478710a61449101c8358ce144912545084849c8732c48187f1423e901)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x40001002000c010002020000000000000000000, 0x40024d28b0484080000000000000000000000) :=
(br 148
(k 4 9 0x364c713e1f42c46109e14a3184393d18e4e90d)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x41101002000c010002000000000000000000000, 0x24d28b04840800a0000000000000000000) :=
(br 157
(k 4 11 0xb11f5532bc538eb0b114e5c8a518e4cc24c63)
(k 5 10 0x8f93704dcaf30e4fd532d63654f053c8b1543f8b960429e3ac9f91b54ca5))

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x41101002000c010002000000000000000000000, 0x24d28b0484080020000000000000000000) :=
(br 79
(k 3 6 0x4ec9993f146368d9)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x41001002000c010002000000000000000000000, 0x40010024d29b0484080020000000000000000000) :=
(br 156
(k 5 10 0x20810e9d8d92bc3187f2747581a2518d92bc75a2a162344b9)
(k 5 12 0x2bc9da660b92568a91b1ae364b109f26604f8d128c6c95e31c5ea2a2e48dace15e46c9f93117a2e591))

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x41001002000c010002000000000000000000000, 0x10024d29b0484080020000000000000000000) :=
(br 158
(k 3 4 0xbd13e574d9)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x41001002000c010002000000000000000000000, 0x10024d28b0484080020000000000000000000) :=
(br 116
(k 0 0 0x0)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x41001002000c010002000000000000000000000, 0x24d28b0484080020000000000000000000) :=
(br 144
closed1_18
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x40401002000c010002000000000000000000000, 0x20110024d28b0484080060000000000000000000) :=
(br 152
(k 3 6 0x655853f28e6c91f)
(k 5 12 0x588cd4cc5c9032a226662481aa63ac5d91f0488eb19a99a8e15714e40c638cd4cd1d))

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x40401002000c010002000000000000000000000, 0x20110024d28b0484080020000000000000000000) :=
(br 78
(k 4 7 0x4fc9e9472663ac5784bcd928e47d31)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x40401002000c010002000000000000000000000, 0x110024d28b0484080020000000000000000000) :=
(br 157
(k 4 8 0xa995f4cc22c5098e4ac3649f09893a658bd)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x40401002000c010002000000000000000000000, 0x100024d28b0484080020000000000000000000) :=
(br 144
(k 3 5 0x9993730647c63)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x240101002000c010002000000000000000000000, 0x140024d28b0484080020000002000000000000) :=
(br 168
(k 3 6 0x53cb591d1949b853)
(k 5 11 0x54c6529e4a9b25846891d0c191f54c519032c24ccb10b99a5194a7017962364338690a654c93))

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x240101002000c010002000000000000000000000, 0x140024d28b0484080020000000000000000000) :=
(br 49
(k 5 10 0x29e19d3d23e4cc4cd3f14f0c23346c8cb27e47cb5aa22a627cc7)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0xc0101002000c010002000000000000000000000, 0x20940024d28b0484080020000000000000000000) :=
(br 87
(k 3 5 0x12a23648f91d)
(k 5 11 0x56c8d96b11d19a4fc3e91f2a2a98c996d23a19ab594615b3645d91f2945b50311523e544b9))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x40101002000c010002000000000000000000000, 0x28940024d28b0484080020000000000000000000) :=
(br 159
(k 3 7 0x11f54c6c8a3266a795f)
(k 5 9 0x14f23a5442946895e46d330ada3eb5841c6c83689f1a2578aa5444751b0438cd2bca891b47d53))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x40101002000c010002000000000000000000000, 0x20940024d28b0484080020000000000000000000) :=
(br 155
closed1_29
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x40101002000c010002000000000000000000000, 0x20140024d28b0484080020000000000000000000) :=
(br 151
(k 5 10 0x11f53c8e8a71b25e8334d916229c951511b24f8d10911422e4368d914a3347f)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x40101002000c010002000000000000000000000, 0x140024d28b0484080020000000000000000000) :=
(br 157
closed1_28
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x240001002000c010002040000000000000000000, 0x150024d28b0484088020000000000000000000) :=
(br 49
(k 5 14 0x20e4a89e8671621bccd13e5844f53113151c9b89e98e344658a5)
(k 5 12 0x19a31c819315f419a3acaa92a31d531074dcb0866a561b1254d103e9d64f8a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x50001002000c010002040000000000000000000, 0x60950024d28b0484098420000000000000000000) :=
(br 102
(k 5 9 0x29ac247c54c438ab9752be51c570f61f54f1470fa47c51c8b18e5052b)
(k 4 6 0x28d3f09b8c626e51c9f9464887f))

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x50001002000c010002040000000000000000000, 0x60950024d28b0484088420000000000000000000) :=
(br 88
(k 4 8 0x644319d623614c7d0fe32c688a1)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x50001002000c010002040000000000000000000, 0x20950024d28b0484088420000000000000000000) :=
(br 158
(k 3 5 0x11f12a5d4af92b)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x21950024d2ab0484088422004000000000000000) :=
(br 167
(k 5 12 0x9997d6449b8590e6cd88b20633619c45b621912c228a5613f272418531464cd1f)
(k 4 7 0x298b0b366c49584549c96317c4dc818ce4cd6d))

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x21950024d2ab0484088420004000000000000000) :=
(br 73
(k 4 8 0x10622c3787323621c3f90d)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x21950024d2ab0484088420000000000000000000) :=
(br 62
(k 3 6 0x10e1fc45a564fc4cd1b)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x21950024d28b0484088420000000000000000000) :=
(br 117
(k 5 13 0x2c647d1b20e4fc438d114623641c498731461bc18e8f8d92362a92a23e3e89f20603112218c9523647d33)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x20950024d28b0484088420000000000000000000) :=
(br 152
closed1_37
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x20950024d28b0484088020000000000000000000) :=
(br 82
(k 4 7 0x46d0321a1d641ca310e12b20e21c9e99a5387d)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x20150024d28b0484088020000000000000000000) :=
(br 151
(k 5 12 0x2664fd5d2367590d13f334a88b687d3449c8a509886d40c9993921a3347f)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x150024d28b0484088020000000000000000000) :=
(br 157
closed1_34
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x40001002000c010002040000000000000000000, 0x150024d28b0484080020000000000000000000) :=
(br 87
(k 5 9 0x10d2b647c6c88d843a2a1061f5393444f89b8d604cc7d2c4519a21a41f49993e9d8cd)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x100240001002000c010002000000000000000000000, 0x20012154024d28b0484080060000000000000000000) :=
(br 176
(k 2 3 0x2c4808d9)
(k 5 11 0x14f45430e41d1527e35c8f8cb2c427e53c83a2a4f8d9051d9b3128a85186119a478d92aa47d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x100240001002000c010002000000000000000000000, 0x20010154024d28b0484080060000000000000000000) :=
(br 153
(k 0 0 0x0)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x100240001002000c010002000000000000000000000, 0x20010150024d28b0484080060000000000000000000) :=
(br 142
(k 4 7 0x9e91f29e40c9986688f2d6b0955)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x100240001002000c010002000000000000000000000, 0x20000150024d28b0484080060000000000000000000) :=
(br 156
(k 4 10 0x18529e1ae60c8395719a589552661628f8d9)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x100240001002000c010002000000000000000000000, 0x150024d28b0484080060000000000000000000) :=
(br 169
(k 5 10 0x63454998d915e1574549c8c72023649991f60447d3f)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x100040041002000c010002000000000000000000000, 0x30950024d28b0484080060004000000000000000) :=
(br 153
(k 4 7 0x1462c4ab8eb28e54c29c3f85523e2c4cd)
(k 5 9 0x16240c5189324431c388553344acbd09119a46ca38c712b23640d5325454c5c8bd2ce31d1f))

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x100040041002000c010002000000000000000000000, 0x20950024d28b0484080060004000000000000000) :=
(br 156
(k 2 2 0x9991b)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x100040041002000c010002000000000000000000000, 0x20950024d28b0484080060000000000000000000) :=
(br 62
(k 2 2 0x81895)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x180040001002000c010002000000000000000000000, 0x1000020954024d28b0484080060000000000000000000) :=
(br 155
(k 5 12 0x2541f835126cf81032e5831d2ce96519a5c5474546c93f)
(k 5 8 0x4548f941334c189f93323e27c5e9724f42ca9589588aa7e31c6c95f5ad7d))

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x180040001002000c010002000000000000000000000, 0x20954024d28b0484080060000000000000000000) :=
(br 176
(k 3 5 0x99899a8e35cb5901)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x20100040001002000c010002000000000000000000000, 0x8060954024d28b0484080060000000000000000000) :=
(br 169
(k 4 7 0x18e9599a3ac9988d8eb19ab391f)
(k 5 12 0x45414ccd1d6404998c18e92c44fabe584b391f17330659c6b8cd26e58547))

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x20100040001002000c010002000000000000000000000, 0x8020954024d28b0484080060000000000000000000) :=
(br 158
(k 3 3 0x23e2562c4cd)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x100040001002000c010002000000000000000000000, 0x8020954024d28b0484080060000000000000000000) :=
(br 177
closed1_58
(k 3 5 0xaa96727a236a9961))

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x100040001002000c010002000000000000000000000, 0x20954024d28b0484080060000000000000000000) :=
(br 167
closed1_56
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x100040001002000c010002000000000000000000000, 0x20950024d28b0484080060000000000000000000) :=
(br 142
closed1_54
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x100040001002000c010002000000000000000000000, 0x20150024d28b0484080060000000000000000000) :=
(br 151
(k 5 10 0x24c8f8d9099ac247c5c8e21fc9b92233413eb085d87e29caa8266ba97a254710fe3351d)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x100040001002000c010002000000000000000000000, 0x150024d28b0484080060000000000000000000) :=
(br 157
closed1_51
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x80140001002000c010002000000000000000000000, 0x10000b50064d28b05841801e0000000000000000000) :=
(br 142
(k 4 7 0x4a85788b2c43f94718e08b254bb)
(k 5 12 0x6698e2945784a90320e50419a4a907206504b68e2282c884a96208354d4915323d15))

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x80140001002000c010002000000000000000000000, 0x10000b50064d28b05840801e0000000000000000000) :=
(br 92
(k 2 3 0x16221d15)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x80140001002000c010002000000000000000000000, 0x10000b50064d28b0584080160000000000000000000) :=
(br 79
(k 4 8 0x998bb02c53327e365671164ed15)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x80140001002000c010002000000000000000000000, 0x10000b50024d28b0584080160000000000000000000) :=
(br 134
(k 2 2 0x2ed33)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x80140001002000c010002000000000000000000000, 0x10000350024d28b0584080160000000000000000000) :=
(br 151
(k 4 9 0x18930e6c8751622ec950d91764f903)
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x140001002000c010002000000000000000000000, 0x18020350024d28b0584080160000000000000000000) :=
(br 151
(k 4 7 0xbaada11d5d49f91b2061fd73)
(k 5 9 0x4342551b10d335470af1ae28cb19035ac51c5d8d92aa56d531631ae41d3f15b2da57c51d1b23a47d33))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x140001002000c010002000000000000000000000, 0x18000350024d28b0584080160000000000000000000) :=
(br 157
(k 5 9 0x266474a48d913e40caa856c9f9034555309994e364c7)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x140001002000c010002000000000000000000000, 0x10000350024d28b0584080160000000000000000000) :=
(br 167
closed1_68
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x140001002000c010002000000000000000000000, 0x10000150024d28b0584080160000000000000000000) :=
(br 149
(k 5 11 0xab90725e14123e2c486ac66682c43f87d1764393318e22a6b8d953c58ca989f1b231d3b)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x140001002000c010002000000000000000000000, 0x10000150024d28b0584080060000000000000000000) :=
(br 80
(k 5 12 0x35c27c2bc6b88b21a47c638a61054f08726631c6b84545529c528bb4ac2a6a393f23e838a991f18e4ad3b)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x840001002000c010002000000000000000000000, 0x1803095002cd28b0584080060000000000000000000) :=
(br 158
(k 5 11 0x4c5631d623e2be999372545e86b8732c44cc9f043841334528a99224dc3acc70eb2f44f86c8952c471)
(k 5 8 0x1d628d75364ae8e94c44c446d672a62624dc5796745465))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x840001002000c010002000000000000000000000, 0x18030950024d28b0584080060000000000000000000) :=
(br 131
(k 0 0 0x0)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x840001002000c010002000000000000000000000, 0x10030950024d28b0584080060000000000000000000) :=
(br 167
(k 5 11 0x8f93718e2f45890d10727c47c9bab640c4f4998c71b20e218c498d710e41c5899a64431c838b95d553)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x840001002000c010002000000000000000000000, 0x10010950024d28b0584080060000000000000000000) :=
(br 157
(k 5 8 0x11f1622f4574539311b24f8ba8d917556d530668d954ca398e09f36561)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x840001002000c010002000000000000000000000, 0x10010150024d28b0584080060000000000000000000) :=
(br 151
(k 3 5 0x2a8a71762bc4f4cd)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200060001002000c010002000000000000000000000, 0x108f0950024d28b0584090060008000000000000000) :=
(br 179
(k 4 9 0x2564a8e917a2c60dcc729e27c57907)
(k 5 11 0x8a8d92362c23a48f90729c11f58c8d891334808eb20e35cc70951262eccc95d15e3a4da88e8eb1c557))

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200060001002000c010002000000000000000000000, 0x108b0950024d28b0584090060008000000000000000) :=
(br 158
(k 3 4 0x12a3a44891b)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200060001002000c010002000000000000000000000, 0x108b0950024d28b0584090060000000000000000000) :=
(br 63
(k 2 2 0x24c55)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200060001002000c010002000000000000000000000, 0x108b0950024d28b0584080060000000000000000000) :=
(br 88
(k 3 6 0x8e91b23e53c66907)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x60001002000c010002000000000000000000000, 0x108b0950024d28b0584080060000000000000000000) :=
(br 169
closed1_82
(k 5 10 0xcd22a11d31c4f967162a781b263ac658457a7a27aab83acc746c4ad4d))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x60001002000c010002000000000000000000000, 0x100b0950024d28b0584080060000000000000000000) :=
(br 163
(k 4 6 0xa499a2a68392b0cd35a1b23395311d58d4f)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x60001002000c010002000000000000000000000, 0x100b0150024d28b0584080060000000000000000000) :=
(br 151
(k 4 7 0x528eb1548d8af09514e6687f)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x60001002000c010002000000000000000000000, 0x10090150024d28b0584080060000000000000000000) :=
(br 157
(k 4 8 0xa7a062bc5e88e93e14e35d5311d23e63961)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x800040005002000c010002000000000000000000000, 0x10092150024d28b0584080060000000000000000000) :=
(br 157
(k 5 13 0x25639b0a41c951626445c8a129e2bc66c4991d1623888b)
(k 5 11 0x1631552b23e2bc4f422c66d6318e40cb69314dd5f1d651c0952062f58558c4985e95e3ad53))

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x800040001002000c010002000000000000000000000, 0x10092150024d28b0584080060000000000000000000) :=
(br 138
closed1_87
(k 4 7 0x7109593b3643348b20e58d47))

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x4000040001002000c010002000000000000000000000, 0x980d2150024d28b0584080060000000000000000000) :=
(br 157
(k 4 8 0x838ba95b54cb3a2a334a3961)
(k 5 14 0x2568f90320e18715e365311ae3ac8390354cb388da9a55422a958eb23e46cb1a8e1b246d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x4000040001002000c010002000000000000000000000, 0x900d2150024d28b0584080060000000000000000000) :=
(br 167
(k 5 9 0x364cd2a6a38af18e41c808af90315317235d2b15e2a627d3b147276b389593b2c515)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x4000040001002000c010002000000000000000000000, 0x90092150024d28b0584080060000000000000000000) :=
(br 158
(k 5 13 0x1d631c24c23631c950fe23cb89071b2759011ae2bd15)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x240005002000c010002000000000000000000000, 0x490092150024d28b0584080060000000000000000000) :=
(br 169
(k 5 9 0x930b91d641c668b231c3989e8552e64acda91f20e5395b)
(k 5 12 0xc484fad240cc09630a4ac624c5e90727a16318c4991e13d58c49b0213e81858a9e9b8a491d29e22cc7))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200040005002000c010002000000000000000000000, 0x4900b2150024d28b0584188060000000000000000000) :=
(br 69
(k 4 6 0xa7163334758538cd1d6478a39371265d887)
(k 5 7 0x668911d611d21ca391f46c1d64393719ab18488cd0b110e2f44fa5641ca7))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200040005002000c010002000000000000000000000, 0x4900b2150024d28b0584088060000000000000000000) :=
(br 92
(k 3 5 0x3290708b27c958bd)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200040005002000c010002000000000000000000000, 0x4900b2150024d28b0584080060000000000000000000) :=
(br 87
(k 3 6 0x3a4669694dcb3907)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x10040005002000c010002000000000000000000000, 0x104b00b2150024d28b0584180070000000000000000000) :=
(br 88
(k 4 8 0x10304f8950ecd890112640d37)
(k 5 11 0xa798e22ccd15e4c420c6588f11d10632c4754711657c478ca488b18bb09317632c31254254bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x10040005002000c010002000000000000000000000, 0x104b00b2150024d28b0584080070000000000000000000) :=
(br 92
(k 3 4 0x81a6e488bd)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x10040005002000c010002000000000000000000000, 0x104b00b2150024d28b0584080060000000000000000000) :=
(br 76
(k 4 10 0x41c6d09f0668eb1b44886151c58d5f18c47895)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x8040005002000c010002000000000000000000000, 0x106b11b2150024d28b0584080060200000000000000000) :=
(br 94
(k 3 4 0x1222e450971)
(k 5 11 0x53c9b89b8da4c4438eb10317631240cb893101a20e4c8bb4dc951032ea29cb98a131c1634dc95b2a2649f))

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x8040005002000c010002000000000000000000000, 0x106b11b2150024d28b0584080060000000000000000000) :=
(br 69
(k 4 7 0x29c53c950a32c44785c8832ec49903)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x106b11b2150024d28b0584080060000000000000000000) :=
(br 163
closed1_100
(k 5 9 0xbd898ad60fe2f44a88b206b19871751162bc5d858d371ae31c81ad69591f))

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x106b10b2150024d28b0584080060000000000000000000) :=
(br 160
(k 5 14 0x163244348cd18eba9652062bc335310c4a7a31c8191b0053708ea6e8391f)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x104b10b2150024d28b0584080060000000000000000000) :=
(br 173
(k 5 9 0x1474dc8d9630a3a9e45817a2da4c4a34dc8daea26e46d631c44dc7f)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x104b00b2150024d28b0584080060000000000000000000) :=
(br 164
closed1_98
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x4b00b2150024d28b0584080060000000000000000000) :=
(br 180
(k 5 11 0x41d5f08e9371ae4ac50b0a5cc6690751c2447590719a1073343ac651fd49)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x4900b2150024d28b0584080060000000000000000000) :=
(br 169
closed1_95
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x40005002000c010002000000000000000000000, 0x490092150024d28b0584080060000000000000000000) :=
(br 157
closed1_92
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x40021002000c010002000000000000000000000, 0x490092150424d28b0584080060000000000000000000) :=
(br 102
(k 5 11 0x2c2a395f2b647c4dc97a6211f25e9e9d609ea8e47caf94158ca713d21a40c9323a07d40cb1)
(k 5 8 0x26e5cc95812a75a8e28e9ba7a0932541d621d4758d671032c45543f97527a4ad2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x40001002000c010002000000000000000000000, 0x490092150424d28b0584080060000000000000000000) :=
(br 141
closed1_108
(k 3 7 0x19a4ac438eb3647491d))

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x40001002000c010002000000000000000000000, 0x24d28b0484080000000000000000000000) :=
(br 77
(br 146
(k 5 14 0x998d92be4dc0913348e8a54cc4393f2623ac748a131c2c46c93e27a2bd21)
closed1_16)
(br 148
closed1_22
(br 146
closed1_26
(br 144
closed1_33
(br 78
closed1_46
(br 168
closed1_63
(br 104
(k 4 10 0x8b3ac3287f0ea28cb114208f14624c5096230899)
(br 156
closed1_73
(br 159
closed1_78
(br 153
closed1_86
(br 171
closed1_88
(br 174
closed1_91
(br 138
closed1_107
closed1_109)))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200102000c014000002080000000000000000, 0x10124d20b048008280000a002000000000000) :=
(br 80
(k 4 10 0x8d97a41c0ee5b41da821cca30d235c2b89d)
(k 5 11 0x4e8530ee41c4c8bd14a2a453d1b0bd25419f494a095923a488990a91c408232d410ee4fc9286b22d0d))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200102000c014000002080000000000000000, 0x124d20b048008280000a002000000000000) :=
(br 144
(k 5 8 0xd917a2e25448d9290d4a08728950ea2a48506520e1dc7295312a2a51d)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200102000c010001002080000000000000000, 0x124d20b0c8408280000a002000000000000) :=
(br 148
(k 4 7 0xaf2ca24244c7b95521a39541)
(k 5 11 0xf2bc7b8bb20e1dc4c8a28479763347b86d274514308bb13a4086887720e4849fa1a28a2451b))

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200102000c010001002080000000000000000, 0x124d20b048408280000a002000000000000) :=
(br 107
(k 1 1 0x129)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200102000c010000002080000000000000000, 0x124d20b048408280000a002000000000000) :=
(br 84
closed2_3
(k 4 8 0x29429e4593b344838d70ad1b22445d89514246d51))

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200102000c010000002080000000000000000, 0x124d20b048008280000a002000000000000) :=
(br 98
closed2_1
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200102000c010000002080000000000000000, 0x124d20b048008200000a002000000000000) :=
(br 83
(k 5 11 0x1b50d091242458458fa4e42449912a0ad1541a89918a1a40aa4089914631486b36102c088f0ad254a9)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200102000c010000002080000000000000000, 0x124d20b0480082000002002000000000000) :=
(br 63
(k 4 9 0x61c2426294641c758d71961b222c7b95a0a92b503)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200102000c010000800088000000000000000, 0x124d20b0c80082202002202000000000000) :=
(br 33
(k 3 5 0x10d19a28424927)
(k 5 12 0x208cb0ad12a9090d1a72a647c348a90cd2b2314868491032f6315b32423dc9391626433))

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200102000c010000800088000000000000000, 0x124d20b0480082202002202000000000000) :=
(br 107
(k 0 0 0x0)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200102000c010000800088000000000000000, 0x124d20b0480082002002202000000000000) :=
(br 81
(k 5 8 0x11635c818a906514217c548818b22063688e9034843b)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200102000c010000800088000000000000000, 0x124d20b0480082002002002000000000000) :=
(br 57
(k 3 4 0x1251466c8a1)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200102000c010000880080000000000000000, 0x810124d20b048008200600a002000000000000) :=
(br 172
(k 5 10 0x18a264838ad22a4342ec4888d15240c868ee0bd93f0cc399162ed2b13b17a40d250790e649ca5)
(k 4 6 0xe608c818a9079152418bb))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200102000c010000880080000000000000000, 0x810124d20b048008200200a002000000000000) :=
(br 74
(k 3 4 0xc521a5d89d)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200102000c010000880080000000000000000, 0x800124d20b048008200200a002000000000000) :=
(br 144
(k 5 7 0x2a44898a0ba5552706c9162ec6291a0c52ec9518724e20ca5)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200102000c010000880080000000000000000, 0x124d20b048008200200a002000000000000) :=
(br 151
(k 4 10 0x12127e4349597640c508830bb2a432d25)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0xa00102000c010000800080000000000000000, 0x124d20b048008208600a802000000000000) :=
(br 69
(k 4 11 0x2aa6255b4848e93f0d22a44e91b0bd1024750d)
(k 5 13 0x17350c8384f19628c4855b262284bd1552a45ec9f8a92b44542a9552422a481))

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0xa00102000c010000800080000000000000000, 0x124d20b048008208600a002000000000000) :=
(br 59
(k 4 7 0x314ac95d1522742522748b1963e881)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0xa00102000c010000800080000000000000000, 0x124d20b048008208200a002000000000000) :=
(br 74
(k 3 4 0xada9a41c4351b)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200102000c010000800280000000000000000, 0x80124d20b04a008608200aa02001000000000) :=
(br 81
(k 5 9 0x1226e43c903152204122234651d44344686518a8e94d)
(k 5 12 0x40c5488115f23e51c7b9570960ae1f4869292345488104850d102218ba95865))

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200102000c010000800280000000000000000, 0x80124d20b04a008608200aa02000000000000) :=
(br 36
(k 5 8 0xac8f707d2b22845646912a9587b959252365210f714656491)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200102000c010000800280000000000000000, 0x80124d20b04a008208200aa02000000000000) :=
(br 86
(k 4 8 0x11d2b22a5210da04498881)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200102000c010000800280000000000000000, 0x80124d20b04a008208200a202000000000000) :=
(br 59
(k 5 8 0x7d15218a868510c55645c4ac8c51462a4ada521462a51f)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x10000082124d20b04a0082282a0a202000000000000) :=
(br 65
(k 5 12 0x2f48390306292520e9595215c2e89909215256846854b0249424894a9a3b89292915a26481)
(k 5 9 0x549250ea23427e51c83a1a194408b90fc0ea4549297a25449))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x10000082124d20b04a0082082a0a202000000000000) :=
(br 81
(k 5 11 0x13f0f22844695903bb6a1e43286d11a8690312902e264928cd2a418924ac18aa4094d)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x82124d20b04a0082082a0a202000000000000) :=
(br 168
(k 5 8 0xbb2f44a82ec518c22844a98a2a414620c552a624481)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x82124d20b04a008208220a202000000000000) :=
(br 71
(k 3 5 0x4a85e8a915a2548d)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x80124d20b04a008208220a202000000000000) :=
(br 141
(k 4 6 0x219530af0da24a5483a98a20483)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x80124d20b04a008208200a202000000000000) :=
(br 69
closed2_22
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x80124d20b04a008208200a002000000000000) :=
(br 57
(k 4 8 0x132518bb2f42848b12acd921)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x80124d20b048008208200a002000000000000) :=
(br 101
(k 5 11 0x1465e89110714a4845e899142868a08574a44a89090746c41c9d)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200102000c010000800080000000000000000, 0x124d20b048008208200a002000000000000) :=
(br 147
closed2_18
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200102000c010000000288000000000000000, 0x124d20b0480082a02002002000000000000) :=
(br 123
(k 0 0 0x0)
(k 5 14 0x3898e32cd9102568a90a947c4e863921152508b90bb13e2845c8ad2065286c8a114a6689081d8a12b443))

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200102000c010000000288000000000000000, 0x124d20b0480082802002002000000000000) :=
(br 81
(k 4 11 0x1292b4868a518a15a6c8710be32c548a1)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200102000c010000010280000000000000000, 0x124d20b048808284200a002000000000000) :=
(br 147
(k 3 4 0x19628c7b895)
(k 5 10 0x570c228c0c2364af1c4548cb0bd2361ac958f71722a4c503c98a1c454a8e06b0ae628a90c53dc9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200102000c010000010280000000000000000, 0x124d20b048008284200a002000000000000) :=
(br 99
(k 0 0 0x0)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200102000c010000010280000000000000000, 0x124d20b048008280200a002000000000000) :=
(br 78
(k 3 6 0x628ad11a2a4668c7)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0xa00102000c010000000280000000000000000, 0x2124d20b048008385600a002000000000000) :=
(br 98
(k 5 11 0x90a1a36a5747b9595842bc252298cb07156472b3a1a4ada9e1dc2947d)
(k 5 11 0x2a2344a085795b2c24744f84c5292c25044f8bd5749f9ee09f1024a4638b92caad8272ec2bc69))

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0xa00102000c010000000280000000000000000, 0x2124d20b048008381600a002000000000000) :=
(br 78
(k 3 7 0xf44289f17632c3b869)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200102000c014000000280000000000000000, 0x800082124d20b0480083c5600e002000000000000) :=
(br 79
(k 4 6 0xb0829a9e4ec44ca7a7e30a7b92b)
(k 5 11 0x4fc5e8e50531426d47284ac329135048e9465c8578a19411962849faae868a793f1cc24228438946948bb))

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200102000c014000000280000000000000000, 0x800082124d20b0480083c5600a002000000000000) :=
(br 62
(k 0 0 0x0)
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200102000c014000000280000000000000000, 0x800082124d20b0480083c1600a002000000000000) :=
(br 78
(k 0 0 0x0)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200102000c014000000280000000000000000, 0x800082124d20b048008381600a002000000000000) :=
(br 82
(k 5 9 0x1221d69089f09f0ee5085948f8c22445089f25295813a518af2a6ab8bb27e4a50d)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200102000c014000000280000000000000000, 0x82124d20b048008381600a002000000000000) :=
(br 163
(k 5 10 0x76cd9722341225e8d910a4f87d13a146508488a113e5294f)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82164d20b048c08385600a902800000000000) :=
(br 148
(k 4 10 0x8515e47c308471b21d45d868853294284a3)
(k 5 14 0x3645691504849595e7b8bb10a19c8f87d14a284b906708e36430875176398a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048c08385600a902800000000000) :=
(br 134
(k 2 2 0x6c8a1)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048c08385600a902000000000000) :=
(br 47
(k 0 0 0x0)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048408385600a902000000000000) :=
(br 99
(k 0 0 0x0)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048408385600a102000000000000) :=
(br 59
(k 4 7 0x6c942244af1761b25286b)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048408381600a102000000000000) :=
(br 78
(k 2 2 0x31cb9)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048408381600a002000000000000) :=
(br 56
(k 5 12 0x4f86114606b2344f8690c26c8bb0d91720651843586d11a578c714228c7292215a28c198cb0d22ec75)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x82124d20b048008381600a002000000000000) :=
(br 98
closed2_43
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x2124d20b048008381600a002000000000000) :=
(br 147
closed2_38
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x2124d20b048008281600a002000000000000) :=
(br 84
(k 3 5 0x3144087593a3344a4af)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x2124d20b048008281200a002000000000000) :=
(br 74
(k 4 8 0x14a314508cb13a176938314a513a868a9)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x124d20b048008281200a002000000000000) :=
(br 141
(k 5 8 0xaf0d6294548a79831762b463a4232c2ec908a913a33495)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200102000c010000000280000000000000000, 0x124d20b048008280200a002000000000000) :=
(br 76
closed2_36
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200102000c010200000880000000000000000, 0x124d22b04a0082882202722000000000000) :=
(br 146
(k 2 3 0x2bc98891)
(k 5 11 0xaf0394af146329152342f8a912a09f95e57cd120e4282a44b0c215c8a8c712a2740ae4755128c77))

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d22b04a0082882202722000000000000) :=
(br 93
closed2_57
(k 4 8 0x44c4a8571ae3dc9d08d1ca1dc5e8c723e2a4a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d22b04a0082882202322000000000000) :=
(br 58
(k 4 8 0xaf0689763dc8a9590ce1f48d)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b04a0082882202322000000000000) :=
(br 117
(k 3 6 0x5d9152a628c68921)
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b04a0082882202122000000000000) :=
(br 57
(k 4 10 0x5197656c1a21d4509155748d8ad13a3ac8d)
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b04a0082882202022000000000000) :=
(br 56
(k 5 11 0x3443288121a254bb0e51a22947518e1a450849424873122254bb0ea35c77)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b04a0082802202022000000000000) :=
(br 79
(k 5 10 0x1ca2a2262199130e6494bd13a1464948993f15c418a1)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b04a0082802202002000000000000) :=
(br 53
(k 4 7 0x1524ec5093e2bc1521ccbb22a3b8d7)
closed2_63)

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200102000c010000000880000000000000000, 0x124d20b0480082802202002000000000000) :=
(br 101
(k 4 8 0xa312a2bcbb0868952ec508a51c43589d)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200102000c010000004080000000000000000, 0x2164d20b0480082c02a02002000000000000) :=
(br 78
(k 4 12 0x628cb514488c72ec5687f0ea49c668a1)
(k 5 14 0x22a3f8c71063dc544758911b22b2364658fe234639762f49f14215a93810448976628a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200102000c010000004080000000000000000, 0x2124d20b0480082c02a02002000000000000) :=
(br 134
(k 3 6 0x8d2ec9f13a176548cd)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200102000c010000004080000000000000000, 0x124d20b0480082c02a02002000000000000) :=
(br 141
(k 3 5 0xbb0d61cc758cb)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200102000c010000004080000000000000000, 0x124d20b0480082802a02002000000000000) :=
(br 82
(k 5 9 0x3b92218a388cb0d946c839761b232c7b8c51064f90d)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x600102000c010000080080000000000000000, 0x20000124d20b04c0082806a0a002000000000000) :=
(br 78
(k 3 4 0x1762a498881)
(k 5 11 0x17a2e4658a19b21b2514b092f17244c364429461223482b92f27e3b8c79651b21dc729071ccc5))

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x600102000c010000080080000000000000000, 0x20000124d20b04c0082806a02002000000000000) :=
(br 63
(k 4 8 0x1b240c658ad1034ac358ba92f20e398c7)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200102000c014000080080000000000000000, 0x820040124d22b04c0082946a2a022000000000000) :=
(br 168
(k 5 10 0xb28d915c1dc65aa6085172264574a40af2146ca422f44c8a91721c561)
(k 4 8 0x2ca1762bd291722f47b8d919b1ca35c73))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x820040124d22b04c4083946a2a022000000000000) :=
(br 168
(k 5 9 0x15a11a15c2354510231c32d531725d817a94881214d9)
(k 5 14 0xa661cad92f12f395271271960cb15e28c3988d0ee5d85320649c6c8e20cb102514a98c71722b8bb0cd93))

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x820040124d22b04c4082946a2a022000000000000) :=
(br 84
(k 2 2 0x23877)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x820040124d22b04c0082946a2a022000000000000) :=
(br 98
closed2_72
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x820040124d22b04c0082906a2a022000000000000) :=
(br 78
(k 5 9 0x282629270c51769787715a11a2ec491521b23142a88d0548ee1f4638b92ed51)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x820040124d22b04c0082906a22022000000000000) :=
(br 63
(k 5 12 0xe2204ad18e2e41452a6428d92ec818a913a1b240c7317231d51)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20040124d22b04c0082906a22022000000000000) :=
(br 163
(k 5 9 0xd915a16c818818d92522f4514a98bd0b62e4838d92ed51)
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20040124d22b04c0082906a22002000000000000) :=
(br 53
(k 5 11 0x5942f4578491cc235291522044e8b909d0e22645687f17a6590d)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20040124d22b04c0082906a02002000000000000) :=
(br 65
(k 5 9 0x1b2569652062e4364364c515224e2a46293a7b8628a90aa1c49084e8bd1b2a88491ac364528a918a2f547)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20040124d20b04c0082906a02002000000000000) :=
(br 117
(k 5 12 0xd92ec56b3a2a481854aaa07f18e2bcbb194352364492941b2274492141251512f0d954547)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20040124d20b04c0082806a02002000000000000) :=
(br 80
(k 5 12 0x12127e31c5782bc2ba1a20c5487f1721ccc50cb0a78ae578bd454898f7)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x20000124d20b04c0082806a02002000000000000) :=
(br 146
closed2_71
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200102000c010000080080000000000000000, 0x124d20b04c0082806a02002000000000000) :=
(br 157
(k 4 5 0x9d1ac3143b9ee1ee5c8c7)
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x2000000a124d20b0cc01868c6a1a202000000000000) :=
(br 134
(k 5 13 0x832bc9104948e9225049098a34456ccb0e2518a383895b28e5049098a344a50d915e4c8518cb17a364a1)
(k 5 9 0xf71760c52f4729031b217a4c85e8d951ca30c997a344a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x2000000a124d20b0cc01868c6a0a202000000000000) :=
(br 64
(k 2 2 0x49ca3)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x20000002124d20b0cc01868c6a0a202000000000000) :=
(br 143
(k 4 7 0xd130a5189914a152408cb)
closed2_86)

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x20000002124d20b0cc00868c6a0a202000000000000) :=
(br 92
(k 5 11 0x28e2f98a1d4508bb23e518a890d1ca05323e518bb3142ec8d4ac18a1c450875176518af4fc28d03)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x20000002124d20b0cc00868c6a0a002000000000000) :=
(br 57
(k 5 14 0x11a2045c97a2145790321a364a30d92840833dca326440c7290d294176494a1a1a2e55b)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x20000002124d20b0cc00868c6a02002000000000000) :=
(br 63
(k 4 10 0x7b91f18a4346c8a905910d2a4a128c528cb)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x20000002124d20b0cc0086886a02002000000000000) :=
(br 78
(k 5 10 0x10d394314a0a4e0ee468c98da21a1d6468f74ac409030a51fc20c51433976264a9)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x2124d20b0cc0086886a02002000000000000) :=
(br 169
(k 5 8 0x56c4c465a3e2646c8eb29e1b2172398831210ca2945e9ee1062f421a8e32cbb)
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x124d20b0cc0086886a02002000000000000) :=
(br 141
(k 2 2 0x2bcbb)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x124d20b0cc0082886a02002000000000000) :=
(br 86
(k 4 10 0x294f71b21b203faa27b8d917a2a44ea8a5191b)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x8200102000c010000000080000000000000000, 0x124d20b04c0082886a02002000000000000) :=
(br 107
(k 1 1 0xd9)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b14c0086d86a0a002000000000000) :=
(br 99
(k 0 0 0x0)
(k 5 12 0xbd0ee49c868a92bc910bb0eb122394c50a2a824745d9722ba948811524342ba3dcc51763a9460c52a4d7))

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b04c0086d86a0a002000000000000) :=
(br 108
(k 3 5 0x20c1497a46881)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b04c0082d86a0a002000000000000) :=
(br 86
(k 4 8 0x7b9750a315e1046891a1ac658a9)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b04c0082986a0a002000000000000) :=
(br 82
(k 4 9 0x31456c948a918ea9854a822349d91d)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b04c0082886a0a002000000000000) :=
(br 80
(k 5 10 0xc51b22a418a36440a8a4342a4a68d921a948b928c63869)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x300102000c010000000080000000000000000, 0x802124d20b04c0082886a02002000000000000) :=
(br 63
(k 3 5 0x55c818cb15a1422a4f7)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200102000c010000010080000000000000000, 0x812124d20b04c0082886a02022000000000000) :=
(br 98
(k 5 9 0xac89d3946c8a091d4341ee2e43997a4352b11a0e6278a9)
(k 5 10 0x548508af1722745494632c28c418e51ee93849c6c89d28c758e602894307647cb928c7f))

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200102000c010000010080000000000000000, 0x812124d20b04c0082886a02002000000000000) :=
(br 53
(k 0 0 0x0)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x180208d2124d20b04c0082896a0a002000000000000) :=
(br 80
(k 5 14 0x8690323e3647b9291a2578d718e0d931c6888515e568519521ac1c4cb)
(k 5 8 0x4a4204488d12c29f8af8c5252345450f7252a681ccf71b231541))

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x18020892124d20b04c0082896a0a002000000000000) :=
(br 146
(k 5 11 0x628284b8a8a5849c91d57c106628c1a864e43986b196ab90729a02b946c196115a2a547)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x18000892124d20b04c0082896a0a002000000000000) :=
(br 157
(k 3 5 0xa30d632c548c5)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x8000892124d20b04c0082896a0a002000000000000) :=
(br 168
(k 5 10 0x1a23948d1521761ac6c85710317a2a46891d2bc364ad15b505450bb30a4ac658d107b90632cad07341d53)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x8000812124d20b04c0082896a0a002000000000000) :=
(br 147
(k 4 7 0x31ce519628cae8b08d929a868bb)
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x812124d20b04c0082896a0a002000000000000) :=
(br 167
(k 5 13 0x2a24ec5081426c8a531c689611965689595e2a46289485db26a9856ca318e3650d)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x1000000200102000c010000000080000000000000000, 0x812124d20b04c0082896a02002000000000000) :=
(br 63
(k 4 8 0x851ca55c8fa4a2a61caa28d954465903)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100200892164d20b05c0083896a02002000000000000) :=
(br 54
(k 4 9 0x2b94654c3b92b1ee4ec4e88d)
(k 5 11 0x75aba6290311a519131722063955304897a2753f07b8288771d66288d28d2b))

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100000892164d20b05c0083896a02002000000000000) :=
(br 161
(k 3 4 0x1ee54c9f86b)
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100000892124d20b05c0083896a02002000000000000) :=
(br 134
(k 3 6 0x514949312ae1dc50ca3)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100000892124d20b04c0083896a02002000000000000) :=
(br 104
(k 2 2 0x568a5)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100000892124d20b04c0082896a02002000000000000) :=
(br 84
(k 2 3 0x1763ac9d)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200102000c010008000080000000000000000, 0x100000812124d20b04c0082896a02002000000000000) :=
(br 147
(k 3 4 0xa31dc9f8b9)
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200102000c010000000080200000000000000, 0x100000812124d20b04e008a896a0a022000000000000) :=
(br 98
(k 4 6 0x226274394898f723a518d7)
(k 5 8 0x1b23dc1b22eca3122395510c709e394368772344a45d8d91ee0bb50cbd1ca19d27))

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200102000c010000000080200000000000000, 0x100000812124d20b04e008a896a02022000000000000) :=
(br 63
(k 4 8 0xe511a2949490d176364a3)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200102000c0100000000a0000000000000000, 0x100000812124d20b04e408e896a02222000000000000) :=
(br 147
(k 4 6 0xbb434528298a928c7b93f)
(k 5 15 0xc72f4729031223442786d13a3dc5c8710c091f2ecab9030a33dca90a31b22f4a10bb1b22f4a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200102000c0100000000a0000000000000000, 0x100000812124d20b04e408a896a02222000000000000) :=
(br 86
(k 4 7 0x6c94324e1b23dc6889d152474a3)
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200102000c0100000000a0000000000000000, 0x100000812124d20b04e008a896a02222000000000000) :=
(br 98
(k 5 12 0x4acab8d90e51dc758a90bd15d21a728d95d48993f28c3e8f7)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x2200102000c010000200080000000000000000, 0x10000081612cd20b04e008a896a22222000000000000) :=
(br 63
(k 4 6 0x14115a2350305711a4282a48d0a9504a1)
(k 5 11 0xda47c628e25c8bb0a390d152394c528623e2a463aa24fc4ea82143314508a90c72b48d))

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200102000c010000200080000000000000000, 0x100000a1612cd20b04e008a896e22222000000000000) :=
(br 160
(k 5 10 0x10d1ca1d8eb2860763ac7124e2063f844cc51761fc639522062a4ad)
(k 5 13 0xe2314818bb04fc3b23e294711510fe7290d1b213c1b50318e28565))

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200102000c010000200080000000000000000, 0x100000a1612cd20b04e008a896a22222000000000000) :=
(br 70
(k 4 9 0x948d113a1b4a18c71ae2a42a50d)
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200102000c010000200080000000000000000, 0x10000081612cd20b04e008a896a22222000000000000) :=
(br 149
closed2_122
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200102000c010000200080000000000000000, 0x100000816124d20b04e008a896a22222000000000000) :=
(br 131
(k 5 11 0xa39770e521a4a43b8ab8331765d47b95254493a822342e22343f8d74ad43)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200102000c010000200080000000000000000, 0x100000812124d20b04e008a896a22222000000000000) :=
(br 142
(k 5 11 0x21a2e46b8a93142a4f70b940c688ad0a885f24a818a921a3f8c7)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04e008a896a22222000000000000) :=
(br 81
closed2_127
(k 4 8 0x3e8711a22e44e84e8a52146c8468431022a4f7))

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04e008a896a02222000000000000) :=
(br 65
closed2_121
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04e008a896a02022000000000000) :=
(br 57
closed2_118
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04e008a896a02002000000000000) :=
(br 53
(k 3 5 0xa90fe364c1975)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04c008a896a02002000000000000) :=
(br 101
(k 4 10 0x1270c524e3ac7720650c2b47f27e51953)
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x100000812124d20b04c0082896a02002000000000000) :=
(br 87
closed2_116
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200102000c010000000080000000000000000, 0x124d20b0480082000002002000000000000) :=
(br 73
closed2_7
(br 83
(br 63
closed2_11
(br 79
closed2_15
closed2_31))
(br 69
(br 63
closed2_33
closed2_56)
(br 71
closed2_65
(br 74
closed2_69
(br 102
(k 5 10 0x568a909d1ee3648186d2bc07f2e4938c715a8a91f11a2a4a3)
(br 79
closed2_84
(br 151
closed2_95
(br 141
(k 3 5 0x83883976364568a1)
(br 144
closed2_101
(br 76
closed2_103
(br 172
closed2_110
closed2_133))))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x8000000200102000c010000002002000000000000000, 0x124d20b0480082a00008002000000000000) :=
(br 70
(k 4 8 0x7919a13c478830c522c338f7)
(k 5 17 0x11327c2448689d06e15c4593b1ca578a5272628658af2a42bc5e8d73dc315470a91ca276514a6a42948c1))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x8000000200102000c010000002002000000000000000, 0x124d20b0480082800008002000000000000) :=
(br 81
(k 4 8 0x4886b0bd18a3b85715e284468d7)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x8000000200102000c010000002002000000000000000, 0x124d20b0480082000008002000000000000) :=
(br 83
(k 5 9 0xa91460f22a46690711a46d530cd15e2547b8a32a64589f)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200102000c010000002002000000000000000, 0x800000000124d20b0480082080008002000000000000) :=
(br 81
(k 4 9 0xbb9732d64bca785717c6b8a290d2524bca7)
(k 5 10 0x10709e071152818d63123348f10619caf1612360a90ae57a061cc0ca3dd3723e51c8b29c2bcd7))

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200102000c010000002002000000000000000, 0x800000000124d20b0480082000008002000000000000) :=
(br 79
(k 2 3 0x2f46094d)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200102000c010000002002000000000000000, 0x124d20b0480082000008002000000000000) :=
(br 175
closed3_2
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200102000c010000002002000000000000000, 0x124d20b0480082000000002000000000000) :=
(br 63
(k 4 8 0x838298cb1d64f90302f8732947582f28c478d7)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200102000c010000880002000000000000000, 0xa00124d20b0480082002000802000000000000) :=
(br 144
(k 4 9 0x28ab090720620e508838952aaa88a29524c45853b)
(k 5 8 0xa12622046c8c10d928a5e8364638a541d590408a141c95))

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200102000c010000880002000000000000000, 0x800124d20b0480082002000802000000000000) :=
(br 149
(k 4 7 0x26451c8b13a628484638665495f0a38f72a483)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200102000c010000880002000000000000000, 0x124d20b0480082002000802000000000000) :=
(br 151
(k 3 7 0x2062643298a2f4608a9)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200102000c010000880002000000000000000, 0x124d20b0480082002000002000000000000) :=
(br 59
(k 3 7 0x24221c349523042d8a5)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200102000c010000080002020000000000000, 0x124d20b0481082802008002000000000000) :=
(br 81
(k 4 5 0x9112a2041ae489722522649d)
(k 5 12 0x18a0650da6295219c3c89110223c758288a292f2a2494a9102344488eb27435a48489947314b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200102000c010000080002020000000000000, 0x124d20b0480082802008002000000000000) :=
(br 96
(k 1 1 0xf7)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200102000c014000080002000000000000000, 0x124d20b0480082842008022000000000000) :=
(br 163
(k 4 9 0x1ad07635caa92909141c122518850bc4a8f7)
(k 5 11 0x10325e9b8730bd10e5fc10457a6e41c1445287115e25899085042104a08a50e2264548ca7b8b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200102000c010000080002000000000000000, 0x124d20b0480082842008022000000000000) :=
(br 98
closed3_13
(k 3 6 0x22a5e8af49c408c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200102000c010000080002000000000000000, 0x124d20b0480082802008022000000000000) :=
(br 78
(k 4 6 0x49cf71720913142a9462542a4608b91962bd2f)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200102000c010000080002000000000000000, 0x124d20b0480082802008002000000000000) :=
(br 53
closed3_12
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200102000c010000080002000000000000000, 0x124d20b0480082802000002000000000000) :=
(br 63
(k 5 16 0x3f1521a4ac89510e4547b9291822423dc6088712a534a10b926435c399462144acd908198a2a4a5)
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200102000c010000080002000000000000000, 0x124d20b0480082002000002000000000000) :=
(br 83
closed3_10
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200102000c010000000802000000000000000, 0x124d20b0480082082008002000000000000) :=
(br 83
(k 5 7 0xf728e31c485730f72a643463b0a15718e2f42d9521cd07)
(k 5 8 0x5e90d1a249caf18e21a2346b92719a31c9d0459521c4f7))

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200102000c010000000802000000000000000, 0x124d20b0480082082000002000000000000) :=
(br 63
(k 3 7 0x31c668f71ca4846b8cb)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x8000000200102000c010000800002800000000000000, 0x80124d20b0480082482800002000000000000) :=
(br 65
(k 3 6 0x2a4af2c61a4518c5)
(k 5 9 0x1550b2a5213a118a32a46384a46ca42204978f70ada42274548464684a92f1463652b))

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x8000000200102000c010000800002800000000000000, 0x80124d20b0480082082800002000000000000) :=
(br 82
(k 2 3 0x3144e8c7)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200102000c010000800002800000000000000, 0x80124d20b0480082082800002000000000000) :=
(br 175
closed3_22
(k 5 9 0x8b315370a918a7b83492a28c9789489d1462a48692f21c274a5))

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200102000c010000800002800000000000000, 0x124d20b0480082082800002000000000000) :=
(br 147
(k 5 13 0x12122c4089913a31c868364c713a4349525e28c0aa2a486a522748710d1732549791a18e274a5)
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200102000c010001800002000000000000000, 0x380124d20b0480082082a00802000000000000) :=
(br 163
(k 4 6 0x4aa3ac0866aaa21c14540cafac25cd3b)
(k 5 11 0x1027b91f0ca4748d94508f8ca5546289d0f721ca291b54c868c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200102000c010001800002000000000000000, 0x380124d20b0480082082800802000000000000) :=
(br 69
(k 2 3 0x27440865)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200102000c010001800002000000000000000, 0x180124d20b0480082082800802000000000000) :=
(br 149
(k 4 10 0x18e9d88751c8f92128a3dc31c978a12741f481)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200102000c010001800002000000000000000, 0x80124d20b0480082082800802000000000000) :=
(br 148
(k 3 5 0x1210fe494518c7)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200102000c01000080000a000000000000000, 0x80124d20b0481083082800802000000000000) :=
(br 144
(k 3 6 0x1ae248cb10e628c7)
(k 5 12 0x2e44c862a060a22849508e963544209070e63643491f31c31c7b9020d94ac234408951e49485c8c72948b))

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200102000c01000080000a000000000000000, 0x80124d20b0480083082800802000000000000) :=
(br 96
(k 2 3 0x284458cb)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200102000c010000800602000000000000000, 0x80124d20b048008308280880a000000000000) :=
(br 148
(k 3 4 0x2b6908a30bf9475152b)
(k 5 9 0xc52be958f729a242254868d92b24383144e8b94ac7517a0c231c5c95b12a20479))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200102000c010000800602000000000000000, 0x80124d20b0480083082808802000000000000) :=
(br 51
(k 0 0 0x0)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200102000c010000800402000000000000000, 0x280124d20b0480083082a0c802000800000000) :=
(br 144
(k 5 14 0x5e8af0979372c2164509512be5798b0be4ec66ade10d18e4a5072e620559)
(k 5 9 0x18e0da1290d063a0e584868a119c15c63ab21424a881))

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200102000c010000800402000000000000000, 0x280124d20b0480083082a0c802000000000000) :=
(br 35
(k 2 3 0x10462953)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200102000c010000800402000000000000000, 0x80124d20b0480083082a0c802000000000000) :=
(br 149
(k 5 8 0x1ee5785f27657c31c4e8951631b42504844728c3688692918e6955f0f220559)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200102000c010000800402000000000000000, 0x80124d20b0480083082a08802000000000000) :=
(br 62
(k 3 5 0x6118e28440895)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200102000c010000800402000000000000000, 0x80124d20b0480083082808802000000000000) :=
(br 69
closed3_32
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x100080124d20b0480083082c08802000000000000) :=
(br 69
(k 5 12 0x5544e8a503c87d2aa32d3710e4ec4ec7512a908a10afa4246d29)
(k 4 7 0x309210612424187d142142274818791b428495))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x80124d20b0480083082c08802000000000000) :=
(br 160
(k 3 4 0x155132254254a5)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x80124d20b0480083082808802000000000000) :=
(br 70
closed3_37
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x80124d20b0480083082800802000000000000) :=
(br 63
closed3_30
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x80124d20b0480082082800802000000000000) :=
(br 84
closed3_28
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200102000c010000800002000000000000000, 0x124d20b0480082082800802000000000000) :=
(br 147
(k 5 11 0x51c8694d08d08e5e8a9141102564609214ec155484b28314c7a4228c548cd0f231c655848b)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200102000c010000200002400000000000000, 0x80124d20b0480083cc2808002000000000000) :=
(br 56
(k 3 4 0x40c458e50a10a23acb9)
(k 5 13 0x21a2f5591d610a394959711ae22d2909511615b15d0353c1d8730ca2644dc1cd2b11631c4a8419d61ac8d))

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0488183cc2808402000000000000) :=
(br 94
(k 5 11 0x2f90a26410d184908ca2848705f10e5789507726e5044a9221cc25420662895194408731ee1ac8d)
(k 5 11 0x4683955f10e19414449276628d90770e21946891612b2421ac6c90d3147b8d14a417c73))

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0488083cc2808402000000000000) :=
(br 92
(k 5 7 0x10709b97a1145f06b07641ca3a5623e30a4392b15e458d7)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0480083cc2808402000000000000) :=
(br 99
(k 0 0 0x0)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0480083cc2808002000000000000) :=
(br 58
closed3_44
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0480083c82808002000000000000) :=
(br 78
(k 4 10 0x4588525e44c10a114368a23ac8695e2543b88d)
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x80124d20b0480083882808002000000000000) :=
(br 82
(k 4 10 0x1848b2062bc4189112a1c440c909a51dcc5)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x124d20b0480083882808002000000000000) :=
(br 147
(k 4 7 0x908c514f51c7b85792118a3dc2bdb114436559)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x124d20b0480083882800002000000000000) :=
(br 63
(k 5 12 0xda2044e836842a2a47c7589d4ac2848b2521ca22d2124e5c895)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200102000c010000200002000000000000000, 0x124d20b0480082882800002000000000000) :=
(br 84
(k 4 14 0x18a3dcae931242344a51ca1ac66881091434438c7)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200102000c010000000202000000000000000, 0x800080124da0b0480083ac2808002000000000000) :=
(br 76
(k 3 4 0xcb18e314284a5)
(k 5 9 0x23ea292926e244a50e215f36425610c870be129484758651dcc51770f23349b8e2578c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200102000c010000000202000000000000000, 0x800000124da0b0480083ac2808002000000000000) :=
(br 147
(k 4 8 0x12112a46c728b921a628c7)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200102000c010000000202000000000000000, 0x800000124da0b0480082ac2808002000000000000) :=
(br 84
(k 0 0 0x0)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200102000c010000000202000000000000000, 0x800000124da0b0480082a82808002000000000000) :=
(br 78
(k 2 2 0x938c7)
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200102000c010000000202000000000000000, 0x124da0b0480082a82808002000000000000) :=
(br 163
(k 1 1 0x9d)
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200102000c010008000002000000000000000, 0x10000080124da0b0480083ac2a08002000000000000) :=
(br 98
(k 5 10 0x41c909132067287725217211f4bd2b1d640c2e42b8f246c554a29412769092211a44ca5)
(k 3 6 0xcd8e52561e4668d9))

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200102000c010008000002000000000000000, 0x10000080124da0b0480082ac2a08002000000000000) :=
(br 84
(k 0 0 0x0)
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200102000c010008000002000000000000000, 0x10000080124da0b0480082a82a08002000000000000) :=
(br 78
(k 5 8 0x10d0d71b24691f10311f18a46a5e3344dc8f8439372b62652f19a548d1)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200102000c010008000002000000000000000, 0x80124da0b0480082a82a08002000000000000) :=
(br 168
(k 5 11 0x12f2421dc1dc2e5212b248913314688a9043ad6394928d72263446693a13a948d9)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200102000c010008000002000000000000000, 0x124da0b0480082a82a08002000000000000) :=
(br 147
(k 4 7 0x434a793712f22668c9b85b56c77)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200102000c010000000002000000000000000, 0x124da0b0480082a82a08002000000000000) :=
(br 87
closed3_63
(k 2 3 0x13a5c8a9))

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200102000c010000000002000000000000000, 0x124da0b0480082a82808002000000000000) :=
(br 69
closed3_58
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200102000c010000000002000000000000000, 0x124da0b0480082a82800002000000000000) :=
(br 63
(k 3 7 0x94952658a522c978d7)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200102000c010000000002000000000000000, 0x124d20b0480082a82800002000000000000) :=
(br 123
(k 5 9 0x468654dc7717a14a244194711532ae40c9b91a458d11520a940c689311b249c9d)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200102000c010000000002000000000000000, 0x124d20b0480082000000002000000000000) :=
(br 73
closed3_6
(br 79
closed3_18
(br 71
closed3_20
(br 83
(br 59
closed3_24
closed3_43)
(br 81
closed3_53
closed3_67)))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB
  · exact use_bits closed3 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.result
