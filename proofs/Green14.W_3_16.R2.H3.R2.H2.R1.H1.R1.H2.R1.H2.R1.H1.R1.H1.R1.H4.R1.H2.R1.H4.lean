import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H4
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H4`.
Lane-parallel bitmask unit-propagation engine adapted from merged `Green14.W_3_16` proofs.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4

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
private theorem closed0_0 : ClosedState 0 238 (0x1002000c010000004c00000000000000000, 0x4000064d28b0484090020000000000000000000) :=
(br 82
(k 0 0 0x0)
(k 5 11 0xc15b4848da124438cd08e8365754248997a4045086927c424838eb1ae334a303d98e1a43e8bb10e334a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x1002000c010000004c00000000000000000, 0x4000064d28b0484080020000000000000000000) :=
(br 88
(k 0 0 0x0)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x1002000c010010004400000000000000000, 0x4000064d28b0484080020800000000000000000) :=
(br 69
(k 4 8 0x438eb1a22b873043a26294bb11529c54d3b)
(k 5 9 0x1f43f8e6194528d11230eb14a908d12ec6b835c3ea36294a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x1002000c010200004400000000000000000, 0x4000264d2ab048c090020880000000000000000) :=
(br 142
(k 4 9 0x608550da454484a989f0aa454368c157c46d51)
(k 5 11 0x4ac90aea4f8a325e455372360a9aea555371a246c418a324c18ca5))

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x1002000c010200004400000000000000000, 0x4000264d28b048c090020880000000000000000) :=
(br 117
(k 4 8 0x9f8ae24ccf95709e4bc77)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x1002000c010200004400000000000000000, 0x4000264d28b0484090020880000000000000000) :=
(br 99
(k 1 1 0x73)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x1002000c010200004400000000000000000, 0x4000264d28b0484090020800000000000000000) :=
(br 67
(k 2 3 0x31c528a7)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x1002000c010200004400000000000000000, 0x4000064d28b0484090020800000000000000000) :=
(br 137
(k 4 10 0x3acc12124f8d92f41f8752362a646c87)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x1002000c010000804400000000000000000, 0x4000064d28b0484290420800000000000000000) :=
(br 99
(k 5 8 0x9987920619c1461282f56f4744586735c5dc4c87516f12b24240d374ec54457c67212104d748c7b)
(k 3 6 0x22c1f42088946c328a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484290c20800000000000000000) :=
(br 94
(k 5 14 0x6c85310621c9f0ea146284c70226364848f24f82d0ca49875132266454a34dc4491b)
(k 4 12 0xd726632ca982d0fa4991f23631c3a901))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484290420800000000000000000) :=
(br 83
closed0_8
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484290020800000000000000000) :=
(br 82
(k 3 7 0xaf8ce09444a4640c7b)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484090020800000000000000000) :=
(br 93
closed0_7
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484080020800000000000000000) :=
(br 88
closed0_2
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000064d28b0484080020000000000000000000) :=
(br 71
closed0_1
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x1002000c010000004400000000000000000, 0x4000024d28b0484080020000000000000000000) :=
(br 134
(k 5 9 0x979b21d4484998d944c8e96514a1b24e4608a114aaf901)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x400000000001402000c010000000400000000000000000, 0x400004000024d28b0484080464000000000000000000) :=
(br 178
(k 0 0 0x0)
(k 5 12 0x4cc272a7a5e29c5c92328e35c44ca797914e1261fcb18a74a45c8bb28e091ade40c9ca9e35c7523a40555))

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x400000000001402000c010000000400000000000000000, 0x400004000024d28b0484080064000000000000000000) :=
(br 82
(k 0 0 0x0)
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x400000000001402000c010000000400000000000000000, 0x400004000024d28b0484080024000000000000000000) :=
(br 78
(k 4 8 0x12f2de24d3902ed5514a9ca26404b28c1)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x400000000001402000c010000000400000000000000000, 0x4000024d28b0484080024000000000000000000) :=
(br 174
(k 4 8 0x29428e9c821c9d1225285e52f29648c809475554f)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x80000001402000c010000000400000000000000000, 0x40000004000024d28b0484080024000000000000000000) :=
(br 73
(k 4 10 0x2723649489f17a2ce908a5116578c1)
(k 5 10 0x1b219c3e9472020d92262423646ba5e579472023d89192128e458a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x1402000c010000000400000000000000000, 0x40008804000024d28b0484080024000000000000000000) :=
(br 73
(k 5 13 0xaa95e4a4519812ca8991d2022745084851d29c4e4a5)
(k 5 9 0x9f25e6c93909f0de1ec4394125e8991d06c95e4bd01))

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x1402000c010000000400000000000000000, 0x40008004000024d28b0484080024000000000000000000) :=
(br 163
(k 0 0 0x0)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x1402000c010000000400000000000000000, 0x40000004000024d28b0484080024000000000000000000) :=
(br 167
closed0_20
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x1402000c010000000400000000000000000, 0x4000024d28b0484080024000000000000000000) :=
(br 182
closed0_19
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x5002000c010000010400000000000000000, 0x40000004800064d28b04840800a4240000000000000000) :=
(br 168
(k 5 13 0xf620ccd0e6244848eb0de21cc71822bc40c848c11221e4bd)
(k 5 10 0x4789188329c8185c97a304c71030e657831c251224247585e90651901))

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x5002000c010000010400000000000000000, 0x4800064d28b04840800a4240000000000000000) :=
(br 182
(k 3 6 0x338831d621c518c1)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x5002000c010000010400000000000000000, 0x4800064d28b04840800a4040000000000000000) :=
(br 69
(k 4 9 0x21cc72e46088320632c518bd)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x5002000c010000010400000000000000000, 0x4800064d28b0484080024040000000000000000) :=
(br 79
(k 4 14 0x4d14e1fce92e45e93d2121e46c85e92228c578c1)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x1002000c010000010400000000000000000, 0x4800064d28b0484080024040000000000000000) :=
(br 138
closed0_28
(k 5 13 0x2746c8c10b5a5621252c9c91323e5b555019cc729c608af1160c286729cb698e3046348c378d11d45e91d))

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x1002000c010000010400000000000000000, 0x4000064d28b0484080024040000000000000000) :=
(br 151
(k 3 5 0xaf172474688bd)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x1002000c010000010400000000000000000, 0x4000064d28b0484080024000000000000000000) :=
(br 66
(k 4 12 0x21cc7274b91421fc4f8d91a228c5e901)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x400000000001002000c110000000400000000000000000, 0x40004000064d28b0484080034000000000000000000) :=
(br 166
(k 5 8 0x4e4b290913e2422924248527617248465202b985c9092ea47547)
(k 5 10 0x4e94a2e4639652122f44244253d109594919851725d8ae8931e40932ed091091426155d20229485))

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x400000000001002000c110000000400000000000000000, 0x4000064d28b0484080034000000000000000000) :=
(br 170
(k 5 9 0x1622a652497851a8e4ed2904a4909768493b56c5e901)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x1002000c110000000400000000000000000, 0x40040040004000064d28b0484480034000000000000000000) :=
(br 166
(k 4 8 0x2469082c4eb2122ec8993a1e429485)
(k 5 11 0x2761e484853c95aca6d52928248459549574808178a50824e4638690ea4753d))

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x1002000c110000000400000000000000000, 0x40040040004000064d28b0484080034000000000000000000) :=
(br 94
(k 0 0 0x0)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x1002000c110000000400000000000000000, 0x40040004000064d28b0484080034000000000000000000) :=
(br 194
(k 3 4 0x14a5349e91d)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x1002000c110000000400000000000000000, 0x40000004000064d28b0484080034000000000000000000) :=
(br 170
(k 5 9 0x28c4253b13e2369788ea7a2464ec5c89f56c2e45891b51c5e901)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x1002000c110000000400000000000000000, 0x4000064d28b0484080034000000000000000000) :=
(br 182
closed0_33
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x100040404e4d28b0584080134000000000000000000) :=
(br 144
(k 3 5 0xa51b215c47865)
(k 5 10 0x1823642ce9593724644c27460a5e9f8918c70b913a29c5d93d4ad390b90c7276528bd18299903))

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x100040404e4d28b0584080034000000000000000000) :=
(br 80
(k 0 0 0x0)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x100040004e4d28b0584080034000000000000000000) :=
(br 146
(k 3 4 0xb91e46091d)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x100040000e4d28b0584080034000000000000000000) :=
(br 138
(k 4 9 0x2660748312615e9e8bb0af28c50925)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x10004000064d28b0584080034000000000000000000) :=
(br 135
(k 4 7 0x2e4a5093146275150bb2f460925)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x1002000c010000080500000000000000000, 0x4000064d28b0584080034000000000000000000) :=
(br 168
(k 5 10 0x4e87593b4545e83c85d044389720c1454b292515e1945ca3a24a3e8d9)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x1002000c0100000c0400000000000000000, 0x4300064d28b0585080034100000000000000000) :=
(br 151
(k 3 4 0xa72062e487)
(k 5 9 0x14644c32c2bceb21c4fcb888a8871464f53b2261463a489858509226439495452505d8a718d33))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x1002000c0100000c0400000000000000000, 0x4200064d28b0585080034100000000000000000) :=
(br 148
(k 3 4 0x2bc2e5511b217219cc7)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x1002000c0100000c0400000000000000000, 0x4000064d28b0585080034100000000000000000) :=
(br 149
(k 2 3 0x1d65c8a7)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x1002000c0100000c0400000000000000000, 0x4000064d28b0584080034100000000000000000) :=
(br 96
(k 0 0 0x0)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x1002000c010000080480000000000000000, 0x4000065d28b0584080074100000000000000000) :=
(br 62
(k 5 12 0xd917206c9762e5294844794a2f4a883510924a2a865)
(k 5 12 0x908a32264789186d1cc6382a8d64ac3b8758af17a20c5447718e6c81e4b91fc23ca7))

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x1002000c010000080480000000000000000, 0x4000064d28b0584080074100000000000000000) :=
(br 128
(k 0 0 0x0)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000065d28b058418087418c000000000000000) :=
(br 82
(k 4 9 0xa12564243988311e3a4328c7)
(k 5 10 0x1091760bb1822f5092143280931b2b695e2f5211d2425150bd15e06b8f25e8af1824999925645525))

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000065d28b0584180874188000000000000000) :=
(br 62
(k 5 10 0x4846cb7a5746b8f24243645d9092943284bc95aa263525)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000065d28b0584080874188000000000000000) :=
(br 92
(k 3 6 0x9596d0da44c90915)
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000065d28b0584080874180000000000000000) :=
(br 63
(k 5 11 0xbb2663047584248a8792e4518d91ae30441c3b8570fa35c428a52852b08a9252125c8c11ae294c7)
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000065d28b0584080074180000000000000000) :=
(br 83
(k 4 11 0x7d018d612564f4a9a7635c8b19624c48cbb)
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x1001002000c010000080400000000000000000, 0x4000064d28b0584080074180000000000000000) :=
(br 128
(k 0 0 0x0)
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x80001002000c010000080400000000000000000, 0x20004824900064d28b0584080074980020000000000000) :=
(br 73
(k 5 10 0x90a1235c8991d0d914611629c791421423986557c2be2f4398a14846b8a31d244d23)
(k 5 9 0x2f4749131151b21721dc7957ca98898909b23e854c918c62664f45ea3a40c31cd729c808a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x80001002000c010000080400000000000000000, 0x20004824900064d28b0584080074980000000000000000) :=
(br 53
(k 5 11 0x8ea4228c6b9130d72424245c9031d228c898f21942e4848a31d244d23)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x80001002000c010000080400000000000000000, 0x4824900064d28b0584080074980000000000000000) :=
(br 181
(k 4 6 0x1154846391d2561d244c146249391e55f)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x80001002000c010000080400000000000000000, 0x824900064d28b0584080074980000000000000000) :=
(br 166
(k 4 8 0x424b894a594928c696554442949)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x82c900064d28b0584180074980000000000000000) :=
(br 99
(k 5 13 0x4f54948c9986d24448d092062f46b85e8a72462946b91328438844cd70e63ac83)
(k 3 7 0x266364429152f441907))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x82c900064d28b0584080074980000000000000000) :=
(br 92
(k 5 14 0x524a093f29e8a8e92ce52d5f22612314e5051524a634a693f2e2176a58e9226318bd)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x824900064d28b0584080074980000000000000000) :=
(br 155
closed0_60
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x24900064d28b0584080074980000000000000000) :=
(br 163
(k 5 12 0x35d2321e3a4a88a312b17a43c848932a628ca88e94dc5c815f425631d624d250c74ad4b)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x24100064d28b0584080074980000000000000000) :=
(br 151
(k 4 8 0x126578b91252124745d89291d27a21432a6e2e4bd)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x4100064d28b0584080074980000000000000000) :=
(br 157
(k 5 13 0xee22a1f45788b0ca35c518cb4dc248c700446b8c66394e0ca51cb9)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x4100064d28b0584080074180000000000000000) :=
(br 71
(k 4 12 0x1ac538d935c519131d61f4528b92022121f4bb)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x1002000c010000080400000000000000000, 0x4000064d28b0584080074180000000000000000) :=
(br 148
closed0_56
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x1002000c010000002600000000000000000, 0x4000064d28b05840800f4000200000000000000) :=
(br 50
(k 3 6 0x2f49185794e1c43b8cb)
(k 5 9 0x15e2843189e94e17a3589199624240c2bc53aa28d84291514f10a455214a414e948bd1ae40c77))

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x1002000c010000002600000000000000000, 0x4000064d28b05840800f4000000000000000000) :=
(br 57
(k 4 6 0x1dc339962bc4246b85515e5e903)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x1002000c010000002600000000000000000, 0x4000064d28b05840800b4000000000000000000) :=
(br 78
(k 0 0 0x0)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x8000001002000c010000000600000000000000000, 0x4000064d28b05846800b6000000000000000000) :=
(br 101
(k 2 2 0x758c1)
(k 5 13 0x17220ca71d635c21e4e45186729c04620c2f9510cd1463d94e918a10de21cc703e895aa219c5894e818c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x8000001002000c010000000600000000000000000, 0x4000064d28b05842800b6000000000000000000) :=
(br 94
(k 4 9 0x14643831246af951196538a1)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x8000001002000c010000000600000000000000000, 0x4000064d28b05840800b6000000000000000000) :=
(br 93
(k 3 5 0x2945881f51d21219c87)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x201002000c010000000602000000000000000, 0x804000064d28b05844800b6004000000000000000) :=
(br 81
(k 3 6 0x948488729c388eb)
(k 5 10 0xc71572be19c40c3392b0b9256a88662364394e1dc38846c9b9734843989d22640ca1))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d2ab05844802b6086000000000000000) :=
(br 65
(k 3 7 0x4b57cb786729c898cb)
(k 5 13 0x1762c4129544a09034549285f13d236364b790916f0d6a884a19ca70e232c19c2990304a32ca5))

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d2ab05844800b6086000000000000000) :=
(br 81
(k 2 3 0x13a244a7)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d28b05844800b6086000000000000000) :=
(br 117
(k 3 4 0x8244cb08a5)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d28b05844800b6006000000000000000) :=
(br 67
(k 4 7 0xaf0af0ce5087712132c5185452b0ca46ca7)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d28b05844800b6004000000000000000) :=
(br 61
closed0_75
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d28b05840800b6004000000000000000) :=
(br 94
(k 4 8 0x5782e5151b21290929c338a1)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x201002000c010000000600000000000000000, 0x804000064d28b05840800b6000000000000000000) :=
(br 62
(k 5 11 0xae5385d91b04ec9c94d27e52a422f492a52438364a50ea2e48f8bd14223e3644252929c7b)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x804020064d28b05a40800b6080000000000000000) :=
(br 83
(k 5 13 0xcd14a639215bc339012a20d731ca99092062745c8578631721f46b9034e42ea562aeb0877057cb918c65)
(k 3 6 0x4e9011b22c4508a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x804020064d28b05840800b6080000000000000000) :=
(br 101
(k 3 5 0x588bd4845789d)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x804020064d28b05840800b6000000000000000000) :=
(br 67
(k 5 9 0x14e2746b8c70e614e31cb90ce14229c818fa0e6274cb)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x804000064d28b05840800b6000000000000000000) :=
(br 145
closed0_82
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x4000064d28b05840800b6000000000000000000) :=
(br 163
closed0_74
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x1002000c010000000600000000000000000, 0x4000064d28b05840800b4000000000000000000) :=
(br 73
closed0_71
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x1002000c010000002400000000000000000, 0x4002066d28b05840800b4200200000000000000) :=
(br 138
(k 3 4 0x28c23a5791e26e23d51)
(k 5 9 0x2424fc2beba95d49427a49451aea32824a3a553246578a314247835c388572bc85))

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x1002000c010000002400000000000000000, 0x4000066d28b05840800b4200200000000000000) :=
(br 141
(k 4 8 0x11e29c8e8572bc509150538bda4654caf14245551)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x1002000c010000002400000000000000000, 0x4000066d28b05840800b4200000000000000000) :=
(br 57
(k 5 10 0x112578a32aa3a85790925e28c28d5f4944282129b9675446ba2a19445477)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x1002000c010000002400000000000000000, 0x4000064d28b05840800b4200000000000000000) :=
(br 129
(k 5 9 0x26e5b4518a106ba6e46cbd0c617a2449d96d19a46ca706d10660877)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x8200001002000c010000000400000000000000000, 0x4000064d28b05a44800b6200000000000000000) :=
(br 99
(k 5 12 0x5bc6c86d2da08f0ce11e329393345c4b690329440c2eaa884a4f49c9ae3d94e304438eb)
(k 3 6 0x19a544b909d28c608eb))

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x8200001002000c010000000400000000000000000, 0x4000064d28b05a40800b6200000000000000000) :=
(br 94
(k 3 4 0x22a28ca71151121bca1)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x8200001002000c010000000400000000000000000, 0x4000064d28b05840800b6200000000000000000) :=
(br 101
(k 1 1 0xa7)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x8000001002000c018000000400000000000000000, 0x24000064d28b05854800b6200000000000000000) :=
(br 67
(k 2 3 0x2e4508a3)
(k 5 12 0x28c5d8b95bc848668ce224a78d705f17247817c958e90668e919d6d25257c57ca30cd2be6b94e3d8eb))

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x8000001002000c018000000400000000000000000, 0x24000064d28b05844800b6200000000000000000) :=
(br 96
(k 0 0 0x0)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x8000001002000c010000000400000000000000000, 0x24000064d28b05844800b6200000000000000000) :=
(br 99
closed0_97
(k 4 8 0x2e4a68cb03aaba474aa915544518c1))

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x8000001002000c010000000400000000000000000, 0x24000064d28b05840800b6200000000000000000) :=
(br 94
(k 5 12 0x3a45188487594635c638a10ce2e44290e30424a5b5091ae4745c88518297891)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x8000001002000c010000000400000000000000000, 0x4000064d28b05840800b6200000000000000000) :=
(br 157
closed0_95
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x1002000c010400000400000000000000000, 0x824800064d28b05840802b6200002000000000000) :=
(br 67
(k 4 12 0x11e2e49491f21244c7595e364538285511f445549)
(k 5 10 0x9e94e13c8995e15e478c71d215e23c638e957c4256d))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x1002000c010400000400000000000000000, 0x824800064d28b05840802b6200000000000000000) :=
(br 49
(k 2 3 0x35c5d909)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x1002000c010400000400000000000000000, 0x824800064d28b05840800b6200000000000000000) :=
(br 81
(k 3 4 0xa709475909)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x1002000c010400000400000000000000000, 0x804800064d28b05840800b6200000000000000000) :=
(br 157
(k 5 13 0x5bc9987723c398670c21152aa5c8d92520f22bc8f0ca0ce1ad2529c758cb0c714e5084748484a3aca3)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x1002000c010400000400000000000000000, 0x804000064d28b05840800b6200000000000000000) :=
(br 151
(k 5 12 0x2ae2bc4397611f27a4a4329551d2364af1752aa364c290e53885129212364a3)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200001002000c018000800402000000000000000, 0x804000064d28b05854800b6200000000000000000) :=
(br 51
(k 5 11 0x48c3f20e5ccafa2a2823a9251074244848194a2a257d33)
(k 5 10 0x40c6b92b5d4a090945428c6ba4a364334368610f248458c518b926648d6f07522a474848cd54425))

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200001002000c018000800400000000000000000, 0x804000064d28b05854800b6200000000000000000) :=
(br 61
closed0_106
(k 3 4 0x8eabe12909))

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200001002000c018000000400000000000000000, 0x804000064d28b05854800b6200000000000000000) :=
(br 83
closed0_107
(k 3 4 0xb89032747b))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200001002000c018000000400000000000000000, 0x804000064d28b05844800b6200000000000000000) :=
(br 96
(k 0 0 0x0)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x1002000c018000800402000000000000000, 0x824100064d2ab05854803b6280600000000000000) :=
(br 31
(k 5 8 0x4f48a8ce1b4cd017c448ce094a513d4947911d2a258ce9)
(k 5 9 0xd726e41c8e819a52b0615c6723e5bc0945f06b99a5442f8332124854d))

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x1002000c018000800402000000000000000, 0x824100064d2ab05854803b6280200000000000000) :=
(br 58
(k 4 7 0x16f2125b43399a19a908e9)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x1002000c018000800402000000000000000, 0x824000064d2ab05854803b6280200000000000000) :=
(br 148
(k 1 1 0xd7)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x1002000c018000000402000000000000000, 0x824000064d2ab05854803b6280200000000000000) :=
(br 83
closed0_112
(k 1 1 0xa5))

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x1002000c018000000402000000000000000, 0x824000064d28b05854803b6280200000000000000) :=
(br 117
(k 0 0 0x0)
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05854803b6280200000000000000) :=
(br 61
closed0_114
(k 5 9 0x2664f55f15f24247c9f8ce5bca71d608ea421e4b194e274bb))

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05854803b6200200000000000000) :=
(br 67
(k 2 3 0x2e43b8a5)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05854803b6200000000000000000) :=
(br 57
(k 0 0 0x0)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05854801b6200000000000000000) :=
(br 81
(k 4 8 0xaf96312214d35c8e84ccd757c2521253887)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05844801b6200000000000000000) :=
(br 96
(k 0 0 0x0)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x824000064d28b05844800b6200000000000000000) :=
(br 80
(k 0 0 0x0)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x1002000c018000000400000000000000000, 0x804000064d28b05844800b6200000000000000000) :=
(br 157
closed0_109
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x1002000c010000000400000000000000000, 0x804000064d28b058c4802b6200000000000000000) :=
(br 83
(k 5 14 0x63c8a8396369212725c8af0ee1f53b25e364439011071964fc8e9092761dd51)
(k 5 9 0x1947b08720210619c758cb10e2a93a1cc15320e8a873202ae81ae3a83f1ec4548757c6d))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x1002000c010000000400000000000000000, 0x804000064d28b058c4800b6200000000000000000) :=
(br 81
(k 4 7 0x10125e4e45390926e24627463)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x1002000c010000000400000000000000000, 0x804000064d28b05844800b6200000000000000000) :=
(br 99
closed0_121
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x1002000c010000000400000000000000000, 0x804000064d28b05840800b6200000000000000000) :=
(br 94
closed0_105
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x1002000c010000000400000000000000000, 0x4000024d28b0484080020000000000000000000) :=
(br 74
closed0_15
(br 134
closed0_24
(br 76
closed0_31
(br 104
closed0_38
(br 79
(br 68
closed0_44
(br 78
closed0_48
(br 67
closed0_50
closed0_68)))
(br 69
closed0_88
(br 73
closed0_92
(br 163
closed0_100
closed0_125))))))))
set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x48001002000c010000080000000000000000000, 0x10000024d28b0484082050000000000000000000) :=
(br 134
(k 3 5 0x5e89b4fc43903)
(k 5 12 0x53c6b8af13629c989b223aa8810e2ec5391d0a75c491544b294717a5c8485511b2296988d723a44d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x48001002000c010000080000000000000000000, 0x24d28b0484082050000000000000000000) :=
(br 156
(k 5 10 0xa79725b4b891321a043abe5c9133725c45f50d2449086f4b395153cd9)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x48001002000c010000080000000000000000000, 0x24d28b0484082040000000000000000000) :=
(br 76
(k 3 6 0x2f44689b364538b9)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x48001002000c010000080000000000000000000, 0x24d28b0484082000000000000000000000) :=
(br 78
(k 5 12 0x338bb26e4042e49babe29c5449c94714e4382eca88b93ac49901234988538fe36414c398a3172404b1)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x48001002000c010000020000000000000000000, 0x24d28b0484182890000000000000000000) :=
(br 78
(k 5 12 0x404928f628c359310ce3acaf1760ea51c529392266884393727228c95)
(k 5 11 0x28e46c1264a9b24844897635c329030868ee5785790d12a34537))

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x48001002000c010000020000000000000000000, 0x24d28b0484182090000000000000000000) :=
(br 83
(k 4 8 0x819372422c43989311d1764a8d7)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x48001002000c010000020000000000000000000, 0x24d28b0484182080000000000000000000) :=
(br 76
(k 2 3 0x404538d1)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x48001002000c010000020000000000000000000, 0x24d28b0484082080000000000000000000) :=
(br 92
(k 1 1 0x147)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x48001002000c010000800000000000000000000, 0x24d28b04840820a2000000000000000000) :=
(br 67
(k 5 8 0xbd13a2bc658668668fe2f4731ae2ae2e45d9692422f48310d1722f4a3)
(k 5 8 0x1322f46b8a30d719a254418aa1fc2544ca6211a2e49d))

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x48001002000c010000800000000000000000000, 0x24d28b04840820a0000000000000000000) :=
(br 73
(k 4 6 0xcd0ee1b2575312361622f51d0910ea3348d)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x48001002000c010000040000000000000000000, 0x24d28b04841828b4408000000000000000) :=
(br 81
(k 5 9 0xeb206404831622723ac818b132c4984e513262334689420b140d37)
(k 5 11 0x16d262724d1133544498d921a30e56c56cdea269c8cd08719a3644890d1262eca5))

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x48001002000c010000040000000000000000000, 0x24d28b04841828b0408000000000000000) :=
(br 74
(k 4 10 0xe624c8d976434808d919a28487)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x48001002000c010000040000000000000000000, 0x24d28b04841828b0008000000000000000) :=
(br 70
(k 4 9 0x26e5786ca1a3444346c8a11462ec6886894a438cd)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x48001002000c010000040000000000000000000, 0x24d28b04841828b0000000000000000000) :=
(br 63
(k 1 1 0xa3)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x48001002000c010000040000000000000000000, 0x24d28b04841828a0000000000000000000) :=
(br 76
(k 0 0 0x0)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x10024d28b04c4182be0000000000000000000) :=
(br 168
(k 3 4 0x8d8d92f42bcb1)
(k 5 9 0x234439764a832d0d2bc1764996240c23a53cbb0d91ae4748195e1626886c8d71a22556d08d26539))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x10024d28b04c4182ae0000000000000000000) :=
(br 80
(k 3 7 0xcb6a48192635c9c8af)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b04c4182ae0000000000000000000) :=
(br 144
(k 4 5 0x2364749b84753710ea78d7)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b0484182ae0000000000000000000) :=
(br 102
(k 2 2 0x868d9)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b04841828e0000000000000000000) :=
(br 81
(k 5 11 0x8084753927e5d9031132f444c199832da21e40c589264343d8d123e40537)
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b04841828a0000000000000000000) :=
(br 78
closed1_14
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b04840828a0000000000000000000) :=
(br 92
(k 4 8 0x10ea38958cd4348f921044c519474e49d242688bd)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b04840820a0000000000000000000) :=
(br 83
closed1_9
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x48001002000c010000000000000000000000000, 0x24d28b0484082080000000000000000000) :=
(br 77
closed1_7
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x190040001002000c010000000000000000000000000, 0x200000010800024d28b0484482000000000000000000000) :=
(br 93
(k 3 6 0x60c7489523aa3989)
(k 5 10 0xb18c495b18e43c8f9334ec33428c585672748f821d030b923a4ec9f19635c998952c547))

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x190040001002000c010000000000000000000000000, 0x200000010800024d28b0484082000000000000000000000) :=
(br 94
(k 3 4 0x1372ecb0929)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x190040001002000c010000000000000000000000000, 0x10800024d28b0484082000000000000000000000) :=
(br 185
(k 2 3 0x18ea393b)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x110240001002000c010000000000000000000000000, 0x8010800024d28b04c4082000000000000000000000) :=
(br 92
(k 4 8 0xb112b2aa4749494b2664f8bd)
(k 5 13 0xa985f49d2a62a9d6474b09371ae40c5e82449f1464cc4e8bd31c1d66249993e32caf))

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x110240001002000c010000000000000000000000000, 0x8010800024d28b0484082000000000000000000000) :=
(br 102
(k 2 2 0x8a933)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x110040001002000c010000001000000000000000000, 0x8030800024d28b04c4082040000000000000000000) :=
(br 186
(k 2 2 0xa9937)
(k 5 11 0x52c8a93767c52c8a93754c9993e1465dc658bd12a694b185c91526e32c8d97b2aab385c9d26f547))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x8030800024d28b04c4082040000000000000000000) :=
(br 72
closed1_29
(k 4 9 0x17246c54c5c8a316240d1d1e41cc478c71842c495))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x8030800024d28b04c4082000000000000000000000) :=
(br 78
(k 4 5 0xaf94727c578999472be47d77)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x8030800024d28b0484082000000000000000000000) :=
(br 102
(k 4 9 0x11b2ee5c4af99525625463963)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x8010800024d28b0484082000000000000000000000) :=
(br 157
closed1_28
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x10800024d28b0484082000000000000000000000) :=
(br 167
closed1_26
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x110040001002000c010000000000000000000000000, 0x800024d28b0484082000000000000000000000) :=
(br 156
(k 5 9 0x2fa52c2bea393b2c503048aa62749505391510e9d98e22a59c6393328e6649f0a9a965d4bb)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x100140001002000c010000000000000000000000000, 0x41000800024d28b0484082080000000000000000000) :=
(br 194
(k 4 7 0x638b9206a39130b9aa64ac9485398e5d53b)
(k 5 9 0x113256a992914631c276a791f2ce56cb90b918e50844c8194754c5c8c705398e40c499534ed79))

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x100140001002000c010000000000000000000000000, 0x41000800024d28b0484082000000000000000000000) :=
(br 79
(k 5 10 0x2ed2b54c6391323a2ce54cad91314714e9d97222a59d791151752e46cb0a113244a1)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x100140001002000c010000000000000000000000000, 0x1000800024d28b0484082000000000000000000000) :=
(br 170
(k 3 5 0xc198913e52d3b)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x100240001002000c010100000000000000000000000, 0x1010800024d28b0484082000000000000000000000) :=
(br 79
(k 5 7 0x10e3192226c2447d15b2aa2429b93325653853cbca2a4ac9d)
(k 5 13 0x1948785320e26c4ccc71ec75840c9991f1165ccc711e2c46b8af17a12951ce387d21d4f))

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x100240001002000c010000080000000000000000000, 0x1010804024d28b048418a000000000000000000000) :=
(br 99
(k 4 10 0x254338991ae538a12263ac5189d)
(k 5 12 0x1370fa2544d855244458d91152524e83c95b25289811e48a423644e94720e9983288f1b229cbd))

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x100240001002000c010000080000000000000000000, 0x1010800024d28b048418a000000000000000000000) :=
(br 142
(k 3 4 0x2a631ca3901)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x100240001002000c010000080000000000000000000, 0x1010800024d28b0484182000000000000000000000) :=
(br 87
(k 4 9 0x26e4a5151b21f441d2b0b122a36448a4220e9991d)
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x100240001002000c010000000000000000000000000, 0x1010900024d28b048c182080000000000000000000) :=
(br 169
(k 5 9 0x12a3d88f17a13f484b495720e4cc3b95e11323a4a83c97a2bccb)
(k 5 12 0x3995511e32c9091323e4042bc5e88f0d914e32d2123e49a6e11332c6696125626c1ccaf14e4e91d))

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x100240001002000c010000000000000000000000000, 0x1010800024d28b048c182080000000000000000000) :=
(br 148
(k 3 4 0x8d14237a3e89d)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x100240001002000c010000000000000000000000000, 0x1010800024d28b0484182080000000000000000000) :=
(br 99
(k 3 6 0x2f4a710e2844e86f)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x100240001002000c010000000000000000000000000, 0x1010800024d28b0484182000000000000000000000) :=
(br 79
closed1_42
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x100240001002000c010000000000000000000000000, 0x1010800024d28b0484082000000000000000000000) :=
(br 92
closed1_39
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x140040001002000c010000000000000000000000000, 0x10000001830800024d28b0484182000000000000000000000) :=
(br 79
(k 5 8 0x24ada95d2564dc18e9084cc9d26e899636a49482bc9b89b93d44cb192b24553)
(k 4 7 0xcb12a26c9082f4cb44c578cd))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x140040001002000c010000000000000000000000000, 0x10000001030800024d28b0484182000000000000000000000) :=
(br 163
(k 4 6 0x24a47c8d8d719a23e33563)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x140040001002000c010000000000000000000000000, 0x10000001030800024d28b0484082000000000000000000000) :=
(br 92
(k 5 12 0x2e258c4895b25644c5389996722654ca388706a5d4539ae4f8cd)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x140040001002000c010000000000000000000000000, 0x1030800024d28b0484082000000000000000000000) :=
(br 192
(k 5 7 0x35d132962565d44f94b51c364489030bd5ec3646b9292264faa61475eccd)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x100041001002000c010000000000000000000000000, 0x5030800024d28b0484082000000000000000000000) :=
(br 108
(k 3 5 0x9f24231c898bd)
(k 5 10 0x2e20f47d2a646cd49952ba13e484a9868cb1a8e48474953155150aa92526654cb091327c3ac8394724c9d))

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x108040001002000c010000000000000000000000000, 0x200d030900024d28b04c4082040000000000000000000) :=
(br 88
(k 5 11 0x13f5842a95326e4f89589f1364589512b23e4dd150759ae6c875)
(k 5 11 0xb998526e41c09f2456128d751771963ac3ac808d927c49ace11d2aa29c9f1964dc4991b1b2a58e9))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x108040001002000c010000000000000000000000000, 0xd030900024d28b04c4082040000000000000000000) :=
(br 177
(k 2 3 0x35c8d937)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x108040001002000c010000000000000000000000000, 0xd030900024d28b04c4082000000000000000000000) :=
(br 78
(k 4 7 0x54cb0827d612f21d4b12361765c4b9)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x108040001002000c010000000000000000000000000, 0xd030900024d28b0484082000000000000000000000) :=
(br 102
(k 3 5 0x8ea5625463893)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x108040001002000c010000000000000000000000000, 0x5030900024d28b0484082000000000000000000000) :=
(br 167
(k 5 10 0x1c70fa5c895ac22542065c89d23a664da93e24c2c47489319a9b89b8d91d62e4bd)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x300040001002000c010000080000000000000000000, 0x5830900224d28b0484082050000000000000000000) :=
(br 94
(k 4 8 0x21e4891d0aa4543646b90f4ac5c937)
(k 5 9 0x454489730499220e68a9d612a21c4996335c6c8758af17252cae8d71b24dd81))

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x300040001002000c010000080000000000000000000, 0x5830900224d28b0484082040000000000000000000) :=
(br 76
(k 0 0 0x0)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x300040001002000c010000080000000000000000000, 0x5830900224d28b0484082000000000000000000000) :=
(br 78
(k 2 3 0x1634ad5f)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x300040001002000c010000080000000000000000000, 0x5830900024d28b0484082000000000000000000000) :=
(br 137
(k 4 9 0x9d33e2ec2881ae4889d5dcb3ae62f480899)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x100040001002000c010000080000000000000000000, 0x25838900024d28b048c082000000000000000000000) :=
(br 78
(k 4 8 0xb927e2c22e4b194f14e958b3a2627e59d25)
(k 5 11 0x998d714e488898bb20e29c8a8b0a1e1ae4545391d4ac35cb38511322ed3317a5c8d9))

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x100040001002000c010000080000000000000000000, 0x25838900024d28b0484082000000000000000000000) :=
(br 99
(k 4 8 0x10327e095244538d74cc808454759724e8d9)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x100040001002000c010000080000000000000000000, 0x25830900024d28b0484082000000000000000000000) :=
(br 155
(k 4 10 0x10317258c5d89e2746c858c3535c8993f)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x100040001002000c010000080000000000000000000, 0x5830900024d28b0484082000000000000000000000) :=
(br 169
closed1_61
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x100040001002000c010000000000000000000000000, 0x5830900024d28b0484082000000000000000000000) :=
(br 79
closed1_65
(k 5 11 0x9517a113242364951372f4bb14e40c244c091d11e6b85399a1160ca39907136594af))

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x100040001002000c010000000000000000000000000, 0x5030900024d28b0484082000000000000000000000) :=
(br 163
closed1_57
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x100040001002000c010000000000000000000000000, 0x5030800024d28b0484082000000000000000000000) :=
(br 148
closed1_52
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x140001002000c010008080000000000000000000, 0x10000800024d28b0484082100000000000000000000) :=
(br 157
(k 5 10 0xd904986ba66364b11321b2529134a44ccb909111a24c9d)
(k 5 9 0x129053d2923a2e56713a9993f0ada9e58c8e91317626553))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x340001002000c010000080000000000000000000, 0x10000800024d28b048408a102000000000000000000) :=
(br 83
(k 4 7 0x8a92b29656ca3822cb129694921)
(k 5 10 0x5328cc49531071544689f9070b19134a55b17d37a6ac759291ae58d3313351cb1))

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x340001002000c010000080000000000000000000, 0x10000800024d28b048408a100000000000000000000) :=
(br 73
(k 4 11 0xa98a71b20ee2546b88f0e226c6c8a706c1f88b)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10020814224d28b048408a100000000000000000000) :=
(br 148
(k 5 9 0xb1843c9997d53cb6858c9989353d672c4a58b18b18eb51ca3)
(k 5 11 0x31c6b86b81b4eb0a7a1e4cca32a64fc43abe5c861d671d64c82928a9723648689d0b12ea264a588754d2b))

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10020804224d28b048408a100000000000000000000) :=
(br 144
(k 4 7 0x16d27e4cc6392910f266a98d9)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10020800224d28b048408a100000000000000000000) :=
(br 142
(k 5 9 0x5388790e52c5896b03ad4743c99aa62662e4589531331548688b57c525b9)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10020800024d28b048408a100000000000000000000) :=
(br 137
(k 0 0 0x0)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10000800024d28b048408a100000000000000000000) :=
(br 157
closed1_71
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10000800024d28b0484082100000000000000000000) :=
(br 87
closed1_69
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x140001002000c010000080000000000000000000, 0x10000800024d28b0484082000000000000000000000) :=
(br 80
(k 5 10 0x58d1524201fa4221cb915e2554f22611629c488c71269d8a5)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x10140001002000c010000000000000000000000000, 0x10000800024d28b0484082180000000000000000000) :=
(br 93
(k 3 7 0x16254cb6963306a394b)
(k 5 10 0x4e91b2c46890d18e14e4ccbe95f0c721c29d5b28e9d8a991b2da4984cc8daa647caf))

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x340001002000c010000000000000000000000000, 0x11000800024d28b048c0829c4000000000000000000) :=
(br 81
(k 4 11 0x8708d07711e26c7598117251c838d72c529)
(k 5 9 0x6b85746c8e63362c4bc871136345292bc08b11e3d96226cb9))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x340001002000c010000000000000000000000000, 0x11000800024d28b048c0829c0000000000000000000) :=
(br 74
(k 0 0 0x0)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x340001002000c010000000000000000000000000, 0x11000800024d28b04840829c0000000000000000000) :=
(br 99
(k 1 1 0xa3)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x11020800024d28b04840829c0000000000000000000) :=
(br 163
(k 5 7 0x668992060c640cb110d2523aca30b925243463a9e25243493)
(k 5 11 0x1152426590325234455cbb13208b20620c47a9e55c4d9071a246caf))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x11000800024d28b04840829c0000000000000000000) :=
(br 157
closed1_82
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x11000800024d28b0484082980000000000000000000) :=
(br 78
(k 5 11 0x44c8a8cd53c2e54713315720e21c499a20b94546c91f19b4a4469462a644c5790f32c4a8cd88731d3b)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x11000800024d28b0484082180000000000000000000) :=
(br 83
(k 5 12 0x10d2e45d91f18ea389489b08fb0a1f418c6b8cd08e2347b1b295883955256818bc92a26647c9494731d3b)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x10000800024d28b0484082180000000000000000000) :=
(br 164
closed1_79
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x140001002000c010000000000000000000000000, 0x10000800024d28b0484082080000000000000000000) :=
(br 80
(k 5 11 0xd728eb68a519a0e223c3789b21a5c8689890552ba1ac478b93121c4872bc638bb)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x40101002000c0100000a0000000000000000000, 0x10030800024d28b048408a000000000000000000000) :=
(br 169
(k 5 8 0x18e27a4545110e23c5c831cd92e65745c91353435d29)
(k 5 13 0x75a7a364c724a9991307923c9488b21e16d6649fa9622640d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x40101002000c0100000a0000000000000000000, 0x10010800024d28b048408a000000000000000000000) :=
(br 157
(k 4 7 0x17527e08f27a45491116588b9)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x40101002000c0100000a0000000000000000000, 0x10010800024d28b0484082000000000000000000000) :=
(br 87
(k 3 5 0x4dca98498491729d8d9)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x240101002000c010000080000000000000000000, 0x10010800024d28b0484082820000000000000000000) :=
(br 92
(k 3 4 0x26623c45887)
(k 5 10 0x8b2b611ea986c8af14235656cb10934cc9fa5227a1b223c6bab61ac4a4458af0d6c09692969b8c7))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x240101002000c010000080000000000000000000, 0x10010800024d28b0484082020000000000000000000) :=
(br 83
(k 4 7 0x454b118e328999530c72353d15327e94877)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200040101002000c010000080000000000000000000, 0x10030800024d28b0484082020000000000000000000) :=
(br 87
(k 4 7 0xfa498b110e44c5c86c89323a44c8d)
(k 5 12 0x44c910a70c64548b0feb98758aa1e4ae86648a8aa9983b8d718e6c85893314e4549f86b9b257529))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x320388000a4d28b0484082020000000000000000000) :=
(br 131
(k 0 0 0x0)
(k 5 16 0x3ac6b88b23a53c454b913d1b240cc702497b2261e44595b326a79692ba61caa93d27e94853c8a9724a47f))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x32038800024d28b0484082020000000000000000000) :=
(br 135
(k 4 8 0xb9aea31cb925224cb08d9)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x30038800024d28b0484082020000000000000000000) :=
(br 165
(k 4 7 0x948b9664c3844d292bc6c93f)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x30030800024d28b0484082020000000000000000000) :=
(br 155
(k 4 8 0x6ad7b113206cf8d915e5a4b593f)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x10030800024d28b0484082020000000000000000000) :=
(br 169
closed1_94
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x10010800024d28b0484082020000000000000000000) :=
(br 157
closed1_93
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x40101002000c010000080000000000000000000, 0x10010800024d28b0484082000000000000000000000) :=
(br 77
closed1_91
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x40001002010c010000080000000000000000000, 0x10010810024d28b0484082100000000000000000000) :=
(br 72
(k 4 9 0x5886506394e3ac8d1462bc4989597627e1e495)
(k 5 13 0xb915e24c5d85c9621d64a829e51d5f0ca4fca988d14e4ecb913225479))

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x240001002000c010000880000000000000000000, 0x10010810024d29b0484082100000000000000000000) :=
(br 158
(k 4 6 0x808932524cc22c5e88d18e8a89d)
(k 5 13 0x21e51c9f96725252c4780e62e44d922588bd1b223c948c745421c4a873274122588d712a47533))

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x240001002000c0100000c0000000000000000000, 0x10010012810024d29b048c082d00000000000000000000) :=
(br 92
(k 4 11 0x9490321e28e59c588590f22344786b0ce21d15)
(k 5 15 0x4549f94b27a5744387d0b39471ac949072a656c398a311e24ceb03e8d9206ad8932bc8988d))

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x240001002000c0100000c0000000000000000000, 0x10010012810024d29b048c082900000000000000000000) :=
(br 82
(k 4 9 0x948932a65890715e56c818d9)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x240001002000c0100000c0000000000000000000, 0x10010010810024d29b048c082900000000000000000000) :=
(br 153
(k 5 8 0xb112a15e2e55328e29636458a5210728eaea4a44c364a5)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x240001002000c0100000c0000000000000000000, 0x10010010810024d29b0484082900000000000000000000) :=
(br 99
(k 0 0 0x0)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x240001002000c0100000c0000000000000000000, 0x10010810024d29b0484082900000000000000000000) :=
(br 180
(k 4 9 0xa39d61dc4990726e1f494913)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x240001002000c010000080000000000000000000, 0x10010810024d29b0484082940000000000000000000) :=
(br 108
(k 5 8 0x5284d95e27a35c5297a2542946b9030d7206588af4dc10e47a96266294c7)
(k 5 16 0xf2488af20654c43843a521b44a88b2c44c88d08f2f426c116758da5c8c7))

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x240001002000c010000080000000000000000000, 0x10010810024d29b0484082900000000000000000000) :=
(br 78
closed1_108
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x240001002000c010000080000000000000000000, 0x10010810024d29b0484082100000000000000000000) :=
(br 83
closed1_103
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x40005002000c0100000c0000000000000000000, 0x10030850224d29b148408a910000000000000000000) :=
(br 148
(k 2 3 0x59cb1953)
(k 5 11 0xa38c73ac3393d153122498588a322c80859c3c8232e44a93d14412b2bea98c73ac9f8b921c4dd71))

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x40005002000c0100000c0000000000000000000, 0x10030850224d29b148408a900000000000000000000) :=
(br 76
(k 2 2 0x3f887)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x40001002000c0100000c0000000000000000000, 0x10030850224d29b148408a900000000000000000000) :=
(br 138
closed1_113
(k 5 9 0x4cc3265a53321e759310bb18e28d014ac3ac30eaf94752c9f90718759d29))

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x40001002000c0100000c0000000000000000000, 0x10030850224d29b048408a900000000000000000000) :=
(br 108
(k 4 8 0x4a8732063ac6310e98933)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x40001002000c0100000c0000000000000000000, 0x10030850224d29b048408a100000000000000000000) :=
(br 83
(k 3 5 0x438c620c818b9)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x40001002000c0100000c0000000000000000000, 0x10030850224d29b0484082100000000000000000000) :=
(br 87
(k 4 6 0x2ee4fc9893708754c2e4328831462648d)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x40001002000c0100000c0000000000000000000, 0x10030850024d29b0484082100000000000000000000) :=
(br 137
(k 0 0 0x0)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x40001002000d010000080000000000000000000, 0x12030850024d29b048408a140000000000000000000) :=
(br 153
(k 3 5 0x2c56727a28c4a4eb)
(k 5 12 0x1531d64a459c9e9534dc53c958a716228e4ac28e1cd63126455314f49b96743c4f4949674fc3ad03))

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x40001002000d010000080000000000000000000, 0x10030850024d29b048408a140000000000000000000) :=
(br 165
(k 4 6 0x1031268793f26e13f4a4eb)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x40001002000d010000080000000000000000000, 0x10030850024d29b0484082140000000000000000000) :=
(br 87
(k 3 5 0x4cc9b94b13613621d53)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x40001002000c010000081000000000000000000, 0x10030850024d29b1484082140000000000000000000) :=
(br 71
(k 2 2 0x3889b)
(k 5 9 0x53829c8d0c72a63686515e9e8be9692924f4439620b12fa3acb919631ca30b1031abe21ca713f2f495))

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10070850024d29b1484082351400000000000000000) :=
(br 74
(k 4 6 0x7589b5d42f443c312d217ab398e2be2f537)
(k 5 12 0x14e04597232c6d07597232c15f1ec4d9724a457931194792c4b88bd))

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10070850024d29b1484082151400000000000000000) :=
(br 81
(k 5 11 0x10e4042ce15eaf86320621cb902ea3f97232c47962328f22f44a8c7)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b1484082151400000000000000000) :=
(br 158
(k 4 7 0x368f203cabe21cbb1624a8bd)
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b1484082151000000000000000000) :=
(br 70
(k 4 8 0x154bb0a7167154c70639ae9b8a315e4a41fcb9)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b1484082141000000000000000000) :=
(br 76
(k 2 3 0x2f43c8af)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b1484082140000000000000000000) :=
(br 72
closed1_122
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b0484082140000000000000000000) :=
(br 108
closed1_121
closed1_128)

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030850024d29b0484082100000000000000000000) :=
(br 78
closed1_118
closed1_129)

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x40001002000c010000080000000000000000000, 0x10030810024d29b0484082100000000000000000000) :=
(br 146
(k 5 8 0xaf17228c9895f08f26e4a4336588af1d64e84897a1c4d9)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x240001002000c010100000000000000000000000, 0x10010810024d28b0484082080080000000000000000) :=
(br 78
(k 4 10 0x53d9b1d622cc715e6691316229e26ca3)
(k 5 10 0x51c2c46b99114206511e2647308e5389b0948b153ca31291ad15))

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x240001002000c010100000000000000000000000, 0x10010800024d28b0484082080080000000000000000) :=
(br 144
(k 4 6 0x14e294508589220765189b)
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x240001002000c010100000000000000000000000, 0x10010800024d28b0484082080000000000000000000) :=
(br 67
(k 5 13 0x2385852119a3443987113a53c6386722c4d88a89b0ea484a3)
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x240001002000c018000800000000000000000000, 0x10010800024d28b0484182080000000000000000000) :=
(br 57
(k 4 8 0x1d44c88f1162425e4a525213258c4791d4cc254bd)
(k 5 9 0x2ea66c948d714a242a984e9152524849e92b20647c47))

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x240001002000c010000800000000000000000000, 0x10010900024d28b048c1820c0800000000000000000) :=
(br 155
(k 4 8 0x9304da2a4f41368a97915756c8092643c73)
(k 5 10 0x59ca493127e4f4999012b61212ae43c9594a2444d85e95e32cd9))

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x240001002000c010000800000000000000000000, 0x10010900024d28b048c1820c0000000000000000000) :=
(br 71
(k 4 6 0x6522c4389119a0d92f48d)
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x240001002000c010000800000000000000000000, 0x10010800024d28b048c1820c0000000000000000000) :=
(br 148
(k 5 8 0x294468472bc234a31962422348a81888d19611caf16226c8b)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x240001002000c010000800000000000000000000, 0x10010800024d28b048c182080000000000000000000) :=
(br 78
(k 0 0 0x0)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x240001002000c010000800000000000000000000, 0x10010800024d28b0484182080000000000000000000) :=
(br 99
closed1_135
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x240001002000c010000040000000000000000000, 0x10010800024d28b048c182880000000000000000000) :=
(br 87
(k 4 9 0x9b8310e621c4981dc5087d21c4d969126688d9)
(k 5 8 0x1dcb490f22a4dc8985ac871372263192a07722a4dc899a20e62350314926ca3))

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010900024d28b048c1828c0000000000000000000) :=
(br 169
(k 5 8 0x22a116344b107311e22a22a4f4908e6ae8659b2578578872022949b)
(k 5 10 0x19635c45a4251c808cd1151ae40c6689b14f0e6578bd08b2ce44ca58242afaea23c459462bc2bc9b24d37))

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010800024d28b048c1828c0000000000000000000) :=
(br 148
(k 5 12 0x3444d8932c44c88d3022f4988e90bd3640d92f46895e09311e5887b1ae5182bc6b9622f46594226d21)
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010800024d28b048c182880000000000000000000) :=
(br 78
closed1_141
closed1_143)

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010800024d28b0484182880000000000000000000) :=
(br 99
(k 3 4 0xa311a6c8a1)
closed1_144)

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010800024d28b0484182080000000000000000000) :=
(br 83
closed1_140
closed1_145)

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x240001002000c010000000000000000000000000, 0x10010800024d28b0484082080000000000000000000) :=
(br 92
closed1_134
closed1_146)

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x8040001002000c010000002000000000000000000, 0x10030804024d28b04c4082080000000000000000000) :=
(br 167
(k 3 7 0x2522f46b88f4548f931)
(k 5 17 0x879030d904aaa64fc6c88b14a28cb093a0d12c51b206758d70d722a28ca708388711e5d8d726c4890d))

set_option maxHeartbeats 8000000 in
private theorem closed1_149 : ClosedState 0 238 (0x8040001002000c010000002000000000000000000, 0x10030800024d28b04c4082080000000000000000000) :=
(br 142
(k 3 6 0xda4a9622f451903)
closed1_148)

set_option maxHeartbeats 8000000 in
private theorem closed1_150 : ClosedState 0 238 (0x8040001002000c010000002000000000000000000, 0x10030800024d28b0484082080000000000000000000) :=
(br 102
(k 2 2 0x8d89d)
closed1_149)

set_option maxHeartbeats 8000000 in
private theorem closed1_151 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x410030800025d28b1484482882004000000000000000) :=
(br 102
(k 3 6 0x41c4d9723ac4e867)
(k 5 12 0x17251b0a19c6889914212a18ce391e30a3ac58936176658658c70bb3ac50899262a98758d729e32d29))

set_option maxHeartbeats 8000000 in
private theorem closed1_152 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x410030800025d28b1484482882000000000000000000) :=
(br 62
(k 0 0 0x0)
closed1_151)

set_option maxHeartbeats 8000000 in
private theorem closed1_153 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800025d28b1484482882000000000000000000) :=
(br 174
(k 4 7 0x952ec818d719a176518c7)
closed1_152)

set_option maxHeartbeats 8000000 in
private theorem closed1_154 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800024d28b1484482882000000000000000000) :=
(br 128
(k 1 1 0x115)
closed1_153)

set_option maxHeartbeats 8000000 in
private theorem closed1_155 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800024d28b1484482082000000000000000000) :=
(br 83
(k 4 9 0x40c4a8cb11e4a42e4cd21a19a3e901)
closed1_154)

set_option maxHeartbeats 8000000 in
private theorem closed1_156 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800024d28b1484082082000000000000000000) :=
(br 94
(k 4 8 0x5c89e8a329c338bb614988eb)
closed1_155)

set_option maxHeartbeats 8000000 in
private theorem closed1_157 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800024d28b0484082082000000000000000000) :=
(br 108
(k 4 12 0x1d635d3f2361d65d94f13643c638cd11b19a53901)
closed1_156)

set_option maxHeartbeats 8000000 in
private theorem closed1_158 : ClosedState 0 238 (0x8040001002000c010000000000000000000000000, 0x10030800024d28b0484082080000000000000000000) :=
(br 73
closed1_150
closed1_157)

set_option maxHeartbeats 8000000 in
private theorem closed1_159 : ClosedState 0 238 (0x40001002000c010200000000000000000000000, 0x90830800024d28b0cc408a880000000000000000000) :=
(br 142
(k 2 3 0x3445e921)
(k 5 10 0x53c9f8949552022751323e4c42f4868d11d64848790e05889b296899b24553711517a2844e8d12ba43d87))

set_option maxHeartbeats 8000000 in
private theorem closed1_160 : ClosedState 0 238 (0x40001002000c010200000000000000000000000, 0x10830800024d28b0cc408a880000000000000000000) :=
(br 171
(k 3 5 0x13323a4dc9090d)
closed1_159)

set_option maxHeartbeats 8000000 in
private theorem closed1_161 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10830800024d28b0cc408a880000000000000000000) :=
(br 93
closed1_160
(k 5 9 0x2524cc8a84549d11511520e1fc8f90e4a8910439164a468891484b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_162 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10830800024d28b04c408a880000000000000000000) :=
(br 107
(k 2 2 0x5888b)
closed1_161)

set_option maxHeartbeats 8000000 in
private theorem closed1_163 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10830800024d28b048408a880000000000000000000) :=
(br 102
(k 0 0 0x0)
closed1_162)

set_option maxHeartbeats 8000000 in
private theorem closed1_164 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10830800024d28b0484082880000000000000000000) :=
(br 87
(k 5 11 0x226478d719a8688d88e8a5242478911291f435d0d2f4234398cd22c6889b)
closed1_163)

set_option maxHeartbeats 8000000 in
private theorem closed1_165 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10830800024d28b0484082080000000000000000000) :=
(br 83
(k 5 12 0x6691e484d70c632c8e8910cb4541ec9e88f4c44c89b)
closed1_164)

set_option maxHeartbeats 8000000 in
private theorem closed1_166 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x10030800024d28b0484082080000000000000000000) :=
(br 163
closed1_158
closed1_165)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x40001002000c010000000000000000000000000, 0x24d28b0484082000000000000000000000) :=
(br 151
(br 79
closed1_3
closed1_23)
(br 168
(br 164
closed1_35
(br 156
closed1_38
(br 157
closed1_47
(br 166
closed1_51
closed1_68))))
(br 156
(br 79
closed1_78
closed1_88)
(br 79
(br 144
closed1_101
(br 80
(k 4 6 0x6b8951991542e4498e915e4889b)
(br 116
closed1_102
(br 157
closed1_111
closed1_131))))
(br 157
closed1_147
closed1_166)))))
set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0xa201000002000c010080000000000000000000000, 0x60a0135d20b0480000000000000000000000000) :=
(br 164
(k 4 8 0x7499123aa896317a2a2688f7)
(k 5 13 0x142589772ce56c5585dc8e9ca4d88718e2ce474bd08eace554a892b3446b8eb))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0xa201000002000c010080000000000000000000000, 0x20a0135d20b0480000000000000000000000000) :=
(br 154
(k 4 10 0x5a4b18d72c4468eb3063a47b8c7)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0xa201000002000c010080000000000000000000000, 0x20a0125d20b0480000000000000000000000000) :=
(br 132
(k 3 4 0x2ce4948a91d)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0xa201000002000c010080000000000000000000000, 0x20a0124d20b0480000000000000000000000000) :=
(br 128
(k 0 0 0x0)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0xa201000002000c010080000000000000000000000, 0x2020124d20b0480000000000000000000000000) :=
(br 147
(k 1 1 0x115)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x8201000002000c010080200000000000000000000, 0x2000202020124d20b0480000000000000000000000000) :=
(br 193
(k 4 8 0x24c688a1454808a924a2122129296121e59d77)
(k 5 13 0x2ce4246388914b2024d8b92560f72acb895b29649c44ac221259ca5afe2b24f8d711d29692939))

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x8201000002000c010080000000000000000000000, 0x2000202020124d20b0480000000000000000000000000) :=
(br 81
closed2_5
(k 4 10 0x43c584b394b1ee3a48090f5dc5591f))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x8201000002000c010080000000000000000000000, 0x202020124d20b0480000000000000000000000000) :=
(br 177
(k 5 12 0x8f92518a10a4547490f27c524c78c71a23a48f9252ce8e8b127209f3a4848b692726a2c56124a4e4a3)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x8201000002000c010080000000000000000000000, 0x2020124d20b0480000000000000000000000000) :=
(br 161
closed2_4
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x8201000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000) :=
(br 153
(k 4 9 0x43c28a4746b86b9823ad155fc22a3d8d71d69c925)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x2201000002000c010080800000000000000000000, 0x20008000e0124d20b0480000300000000000000000000) :=
(br 162
(k 5 14 0x8480ca9095a3a49e9011ca1267b8ef22c4d88e92f304ad89d)
(k 5 10 0x1350c513a3043a872a4284816cb91ae26c4e8c145413e174448c115290a3a099425510569ee42539))

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x2201000002000c010080800000000000000000000, 0x8000e0124d20b0480000300000000000000000000) :=
(br 177
(k 3 4 0x13d26e3a48b)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x2201000002000c010080800000000000000000000, 0x8000e0124d20b0480000100000000000000000000) :=
(br 81
(k 4 9 0x2c46b93725e10922a208652728e8988d74f44489b)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x2201000002000c010080800000000000000000000, 0x8000a0124d20b0480000100000000000000000000) :=
(br 146
(k 3 5 0x2d8c5424b191d)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x2201000002000c010080800000000000000000000, 0x8000a0124d20b0480000000000000000000000000) :=
(br 80
(k 3 7 0x4f48091513e3bc5c92b)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x2201000002000c010082000000000000000000000, 0x200000008008a0124d20b0480000800000000000000000000) :=
(br 142
(k 5 13 0x22c518908a31ca26c932c6424808809d618ea2814c894dc1095bc729164aca88c7202a78ef)
(k 3 6 0x275152aa49474901))

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x2201000002000c010082000000000000000000000, 0x200000008000a0124d20b0480000800000000000000000000) :=
(br 151
(k 4 8 0xef13a224432b659c5192b)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x2201000002000c010082000000000000000000000, 0x8000a0124d20b0480000800000000000000000000) :=
(br 193
(k 4 5 0x29e4dc449010958934252f)
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x2281000002000c010080000000000000000000000, 0x8000a0134d20b0480002800000000000000000000) :=
(br 144
(k 5 12 0xaf953149304ad951454b08e92020afa2a404ad9350a9a2a474b795b61c6091630e51851aa23949f)
(k 5 11 0x13e544124b10a496d61456d672264d46b9461466ccd097758c758e9))

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x2281000002000c010080000000000000000000000, 0x8000a0124d20b0480002800000000000000000000) :=
(br 132
(k 4 8 0x1614749291518e58c518d1)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x2201000002000c010080200000000000000000000, 0x8098a0124d20b0480002800000000000000000000) :=
(br 167
(k 5 11 0x448a11ae02982f2568a9012c4f70b385e8d12ce274728f712640a2ab78c7)
(k 5 11 0x17f1ae24cad8d12ce12b1a24846b4248980550a60bc95b3a8a9012c44685c8d127cf7))

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x2201000002000c010080200000000000000000000, 0x8088a0124d20b0480002800000000000000000000) :=
(br 152
(k 4 9 0x4ac4f9ee6cd152125c46b95b)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x2201000002000c010080200000000000000000000, 0x8080a0124d20b0480002800000000000000000000) :=
(br 151
(k 4 8 0xa289583595123a4847b87684913)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x2201000002000c010080020000000000000000000, 0x8088a0124d20b0480002a00000000000000000000) :=
(br 167
(k 5 11 0x13e908b10628af484728a601e8531ae305152024d4688b649913)
(k 5 14 0x22a21811654c958634549e8e5484848c75bc3043292608b484728c7212a2913))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x2201000002000c010080020000000000000000000, 0x8080a0124d20b0480002a00000000000000000000) :=
(br 151
(k 3 4 0x40b0e84913)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x82201000002000c010080000200000000000000000, 0x8180a0124d22b0488002a20000000000000000000) :=
(br 168
(k 3 6 0x12b5bd152123dc5bd69)
(k 5 10 0x908a095910e6b9310345852b4988e92bc484b94542de3dd6911a4850912117267d1d))

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x82201000002000c010080000200000000000000000, 0x8080a0124d22b0488002a20000000000000000000) :=
(br 156
(k 5 9 0x9f0468b92bc8e8d72b42b41d8628d126a2749344c77909)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x82201000002000c010080000200000000000000000, 0x8080a0124d20b0488002a20000000000000000000) :=
(br 117
(k 2 2 0x8a901)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x82201000002000c010080000200000000000000000, 0x8080a0124d20b0480002a20000000000000000000) :=
(br 99
(k 0 0 0x0)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x82201000002000c010080000000000000000000000, 0x8080a0124d20b0480002a20000000000000000000) :=
(br 69
closed2_28
(k 4 8 0x3e81ca344af454548ca2d913))

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x2201000002000c010080080000000000000000000, 0x89088a4124d22b0480012a20000000000000000000) :=
(br 73
(k 5 10 0x359672128a90122cd58579ee3bc584688af35635d13)
(k 5 12 0x8a83b07b9671028a8c71de214890318d66287b9534046b89d))

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x2201000002000c010080080000000000000000000, 0x89088a4124d20b0480012a20000000000000000000) :=
(br 117
(k 1 1 0x6b)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x89088a4124d20b0480012a20000000000000000000) :=
(br 79
closed2_31
(k 5 12 0xd63bc21221c779133dc6395a2a44e916045a2a274af1ae498848a9a4258d01))

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x88088a4124d20b0480012a20000000000000000000) :=
(br 160
(k 5 13 0x1152aa35c21252463a2a394908d722c75872a7a49474901)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x88088a4124d20b0480002a20000000000000000000) :=
(br 88
(k 4 8 0x22c49872a421d635d390498a11828a9013dc928ef)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x88088a0124d20b0480002a20000000000000000000) :=
(br 142
(k 5 12 0xb783a484ade1ae61c358c697d27a5b480ade908458eb2129c8c703d1d23bc9ea8a44d5f)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x88080a0124d20b0480002a20000000000000000000) :=
(br 151
(k 3 6 0x10c13e2bd0922635c93)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x8080a0124d20b0480002a20000000000000000000) :=
(br 167
closed2_29
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x8080a0124d20b0480002a00000000000000000000) :=
(br 77
closed2_24
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x2201000002000c010080000000000000000000000, 0x8080a0124d20b0480002800000000000000000000) :=
(br 81
closed2_22
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x221004002000c010080000000000000000000000, 0xa14060124d20b0480002000000000000000000000) :=
(br 182
(k 2 3 0x182638d1)
(k 5 13 0x136af927394448bd29e11d3945eaa61272043593e1d66d49398e2c649cd10932c62745e8c724e56931))

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x221004002000c010080000000000000000000000, 0xa10060124d20b0480002000000000000000000000) :=
(br 154
(k 4 7 0x614498d718e2748985686b0f63a4af)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa10060524d22f0480002000000000000000000000) :=
(br 144
(k 4 7 0x13510a13518a4bcaf18220501)
(k 5 10 0x152a28c10f72a2304879532028e831c9b14224ce9097a8a31cb089aa024e95d))

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa10060524d22b0480002000000000000000000000) :=
(br 114
(k 4 13 0xb894918e5649b2fa49c5c95d26a5149795b)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa10060524d20b0480002000000000000000000000) :=
(br 117
(k 2 2 0x9a91d)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa10060124d20b0480002000000000000000000000) :=
(br 138
closed2_41
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa00060124d20b0480002000000000000000000000) :=
(br 156
(k 5 15 0x2ce1dc17235d4f15a4f963454878c113a1265c49093521e748a29521721f4c71d623a614e5)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa00060124d20b0480000000000000000000000000) :=
(br 85
(k 3 6 0x48453c568d74545e8c7)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x221000002000c010080000000000000000000000, 0xa00020124d20b0480000000000000000000000000) :=
(br 146
(k 4 7 0x18e15a2f4ac9131ae8a935)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x201800002000c010080200000000000000000000, 0x200a02020124d20b0480000800000000000000000000) :=
(br 154
(k 3 7 0x5848791f13a2a49c89f)
(k 5 12 0x23e212454d111f2c2908d713726c5753d1d627c31c9095222a5e8ae8b1a2a43d49))

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x201800002000c010080200000000000000000000, 0xa02020124d20b0480000800000000000000000000) :=
(br 173
(k 4 7 0x3ac892c22c2b287496233e9e92f)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x201800002000c010080200000000000000000000, 0xa02020124d20b0480000000000000000000000000) :=
(br 83
(k 4 10 0xd723a3149e8585012a45c8bd22a26c31509)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x201800002000c010080000000000000000000000, 0xa02020124d20b0480000000000000000000000000) :=
(br 81
closed2_51
(k 5 10 0x2121ec4f88b1ae26c2ba879672aa47c9a96929c8a939))

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x20000201000002000c014080000000000000000000000, 0x40000a060a0124d20b0480000000000000000000000000) :=
(br 168
(k 4 7 0x9d26e2f48f9d242447d39)
(k 5 11 0x27a524ad89293947c5144e97f24a4e42c4a293921229c50884a8227ca304354d5f))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x20100201000002000c010080000000000000000000000, 0x41000a160a0124d20b0484000000000000000000000000) :=
(br 181
(k 5 13 0x9892b14e0bba924c50f2123d95523e2ac7b88a90923aa28eb1912aa2924c4aa91f3a4a3)
(k 5 10 0x21e21e28c5086b57cad91f23a2bc22a4ace923a52d49))

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x20100201000002000c010080000000000000000000000, 0x40000a160a0124d20b0484000000000000000000000000) :=
(br 176
(k 2 2 0x8e8e9)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x20100201000002000c010080000000000000000000000, 0x40000a060a0124d20b0484000000000000000000000000) :=
(br 156
(k 2 2 0x758c7)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0x40010a160a0124da0b0484000000000000000000000000) :=
(br 83
(k 4 6 0x16b24a454514878ee2b23a4284b913635ca3)
(k 5 11 0x9287590f1ae5184051d22a2c4504729c71723ac6b93728c28a8aa4a64d6f))

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0x40010a160a0124d20b0484000000000000000000000000) :=
(br 123
(k 0 0 0x0)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0x40010a060a0124d20b0484000000000000000000000000) :=
(br 156
(k 3 6 0xb895d2a65bc7b91d)
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0x40000a060a0124d20b0484000000000000000000000000) :=
(br 168
closed2_56
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0x40000a060a0124d20b0480000000000000000000000000) :=
(br 98
closed2_53
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0xa060a0124d20b0480000000000000000000000000) :=
(br 182
(k 5 11 0x1152ba3ac8f8f7202514454588e92cebf9610d10c69c941)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x20000201000002000c010080000000000000000000000, 0xa020a0124d20b0480000000000000000000000000) :=
(br 154
(k 4 8 0x8f91511523e3dca306b95b45480afe4e4b0925)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x201000002000c010080a00000000000000000000, 0x2000a020a0124d20b0480000000000000000000000000) :=
(br 142
(k 4 11 0x87921292224958652023144dca492b35c5c89b)
(k 5 10 0xa117a47cbb8892e42744acb924a13a46a120b64d88489b1ae47c80a8212b2ce0bd0913635d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x241000002000c010080200000000000000000000, 0x2000a120e0124d20b0480000890000000000000000000) :=
(br 70
(k 4 7 0x1151ca1ae508d106b26ca5945)
(k 5 9 0x8995b53c2bc509ee17f13a8a9012c2b283446b9812d20e9594b494f5fd15202484b1))

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x241000002000c010080200000000000000000000, 0x2000a120e0124d20b0480000880000000000000000000) :=
(br 76
(k 2 3 0xd6a294b)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x241000002000c010080200000000000000000000, 0x2000a020e0124d20b0480000880000000000000000000) :=
(br 156
(k 3 5 0x3a472867cada2ab295d)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x241000002000c010080200000000000000000000, 0x2000a020a0124d20b0480000880000000000000000000) :=
(br 146
(k 0 0 0x0)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x241000002000c010080200000000000000000000, 0x2000a020a0124d20b0480000800000000000000000000) :=
(br 79
(k 5 13 0x2e4a28eb1ae8a90f10f60c2d25146ba2abf96108794f4553924a18a908f7)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x100201000002000c010080280000000000000000000, 0x2000a060a0124da0b0c80000800000000000000000000) :=
(br 155
(k 3 7 0x1d2424b092f24244caf)
(k 5 11 0x18306514f2bc5e9723ad150c51a28485c8af4843ac5c96f28a8e857a262b644d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x100201000002000c010080280000000000000000000, 0x2000a060a0124da0b0480000800000000000000000000) :=
(br 107
(k 0 0 0x0)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x201000002000c010080280000000000000000000, 0x2010a060a0124da0b0480000800000000000000000000) :=
(br 182
(k 4 7 0xa291321e2e44843acb89451aebf8475b54e515)
(k 5 11 0x67d15212212979a321e44c35c45487831d7f21e61d5b2de1dc6bb2644d5f))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x201000002000c010080280000000000000000000, 0x2000a060a0124da0b0480000800000000000000000000) :=
(br 168
closed2_71
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x201000002000c010080280000000000000000000, 0x2000a060a0124d20b0480000800000000000000000000) :=
(br 123
(k 2 2 0x57983)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x209000002000c010080200000000000000000000, 0x2000a060a0324d20b0480000880000000000000000000) :=
(br 144
(k 4 8 0x1743596f26e18a3947bb4616f4acb396d514ae939)
(k 5 13 0x18a18a57cac893394688f7424b69010e516235ca92ce14b57d25))

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x209000002000c010080200000000000000000000, 0x2000a060a0124d20b0480000880000000000000000000) :=
(br 137
(k 0 0 0x0)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x100201000002000c010080200000000000000000000, 0x2000b168a4124d20b0480010880000000000000000000) :=
(br 70
(k 4 7 0x749092c235cb59450aea123a565)
(k 5 10 0x3a484a425546887b983514548c71ca2b23dc2aca29712ba848e921e44d65))

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x100201000002000c010080200000000000000000000, 0x2000b168a4124d20b0480000880000000000000000000) :=
(br 88
(k 5 10 0xe50e933a5bc958688e50a69b85959d2e2b58d7454908a9)
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x100201000002000c010080200000000000000000000, 0x2000b168a0124d20b0480000880000000000000000000) :=
(br 142
(k 5 10 0x35c93524958909d60b0a9e908f725647d933662c22a5130a498b5ad6f)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x100201000002000c010080200000000000000000000, 0x2000a168a0124d20b0480000880000000000000000000) :=
(br 160
(k 5 8 0x95b2652ccf867521256d883b8c714f6c472899256b58e9)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x100201000002000c010080200000000000000000000, 0x2000a068a0124d20b0480000880000000000000000000) :=
(br 156
(k 4 8 0x8d42487aca56c574548c760c8991d)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x201000002000c014080200000000000000000000, 0x2010a168e0124d20b0480000880000000000000000000) :=
(br 137
(k 3 5 0x3289b1724596b)
(k 5 12 0x30272962284a0a2a40414cb8a121ca4e872a961491cabf91d202a282e86b1122c41ad1d11a50521))

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2010a168e0124d20b0484000880000000000000000000) :=
(br 182
(k 5 12 0x4742928a91321e5dcac9555fcb09412ca21e09d30eb29415fd45)
(k 5 10 0x24252c7295d14b2bad1822457ace2d2b09ee07292134644d69454748c998713a3954556c31d6f))

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2010a168e0124d20b0480000880000000000000000000) :=
(br 98
closed2_82
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2010a068e0124d20b0480000880000000000000000000) :=
(br 156
(k 5 11 0x474b292b04743596259463b6a2a4aeada50443c4ad651ee4755f)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2010a068a0124d20b0480000880000000000000000000) :=
(br 146
(k 3 4 0x1152b6af913)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2000a068a0124d20b0480000880000000000000000000) :=
(br 168
closed2_81
closed2_86)

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2000a060a0124d20b0480000880000000000000000000) :=
(br 151
closed2_76
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x201000002000c010080200000000000000000000, 0x2000a060a0124d20b0480000800000000000000000000) :=
(br 79
closed2_74
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x203000002000c010080000000000000000000000, 0x2000a020a0124d20b0480000200000002000000000000) :=
(br 77
(k 3 4 0x18322cc992f)
(k 5 11 0x2a45b13e21243c3a8c513a4588a89d14247cab09f1563dc978a913aa2884a0223e2f48090f0ee158eb))

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x203000002000c010080000000000000000000000, 0x2000a020a0124d20b0480000200000000000000000000) :=
(br 49
(k 5 12 0x24a6dcc39db10922a51487849443ad2514879311ae3d9af22c1ae61c77b067591f)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x201000012000c010080000000000000000000000, 0x2000a062a0124d20b0480000200000000000000000000) :=
(br 98
(k 4 7 0x1132a6424578a996b574a28e9)
(k 5 12 0x1692ca1871825ad5b2124bc7ba8a292aa96f2ba042860aa690913514b496512121e54cd123a5556d))

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x201000012000c010080000000000000000000000, 0x2000a022a0124d20b0480000200000000000000000000) :=
(br 154
(k 4 6 0x6b8aa2b42bc7b91f2a6ae85956b1d23dd45)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x8000201040002000c010080000000000000000000000, 0x2000000042010a022a0125d22b0484000a00000000000000000000) :=
(br 183
(k 4 7 0x18f1de5848792f11625e49553)
(k 5 9 0x4848a8bb9371aec991309b1152bc651152ac35d3914514544caa8e522a4e4f7))

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x8000201040002000c010080000000000000000000000, 0x2000000042010a022a0125d20b0484000a00000000000000000000) :=
(br 117
(k 3 4 0x1de6bc9b953)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x8000201040002000c010080000000000000000000000, 0x42010a022a0125d20b0484000a00000000000000000000) :=
(br 213
(k 3 5 0xa48a4a2a3acb2955)
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x201040002000c010080000000000000000000000, 0x42010a022a0125d20b0484000a00000000000000000000) :=
(br 175
closed2_96
(k 5 9 0x44c932821eea994924a55444c87889242a2854d1329e39539))

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x201040002000c010080000000000000000000000, 0x2010a022a0125d20b0484000a00000000000000000000) :=
(br 182
(k 5 9 0x9328254d2118e3ac61c484a99023bd0f07ba9e9c955)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x201040002000c010080000000000000000000000, 0x2010a022a0125d20b0484000200000000000000000000) :=
(br 83
(k 5 9 0x2c21dc9c9252da4547784f50f24a3bc2d96d22a26c93)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x201040002000c010080000000000000000000000, 0x2010a022a0125d20b0480000200000000000000000000) :=
(br 98
(k 5 10 0x8f9531131361d2188410e5504b088a9624981e44c9262f48f84d8ef13e42902126424a7)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x201040002000c010080000000000000000000000, 0x2000a022a0125d20b0480000200000000000000000000) :=
(br 168
(k 5 11 0xa79611ee8996f14e5152108f96143c7b9092622628a8eb54c28a18a408e51de455531eea4939)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x301000002000c010080000000000000000000000, 0x2000a022e4125d20b0580004200000000000000000000) :=
(br 169
(k 4 7 0x3ac63aaa848e50a0a2643d45090a6a39515)
(k 5 11 0x5052126a8a9090aa96129e4d4589de136638a902a95e52c6393e4bd13))

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x301000002000c010080000000000000000000000, 0x2000a022e4125d20b0580000200000000000000000000) :=
(br 86
(k 5 9 0xb11b457cae8ef48463815954d4f2b657d154d4548ab)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x301000002000c010080000000000000000000000, 0x2000a022e4125d20b0480000200000000000000000000) :=
(br 104
(k 4 6 0xa89414551310f2961ca9a8adaa23bd53)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x209000002000c010080000000000000000000000, 0x2000a122e4125d20b0480000200000000000000000000) :=
(br 85
(k 3 4 0x428e50a703c93)
(k 5 12 0x1130f73622be3bc3ac9e8a11522b49d24c898898931d62b4a8a8a848848e92da908515092263449b))

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x1201000002000c010080000000000000000000000, 0x43000a12ae4125d21b0480000200000000000000000000) :=
(br 191
(k 5 12 0xc982fa6555118251515212909672de057abe5247289d1823ad152c444d4b)
(k 4 7 0x3dcb39b3262242544438a8b063dd090908c742513))

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x1201000002000c010080000000000000000000000, 0x42000a12ae4125d21b0480000200000000000000000000) :=
(br 176
(k 3 5 0xeb18a57cb28c7)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x1201000002000c010080000000000000000000000, 0x2000a12ae4125d21b0480000200000000000000000000) :=
(br 182
(k 0 0 0x0)
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x1201000002000c010080000000000000000000000, 0x2000a12ae4125d20b0480000200000000000000000000) :=
(br 116
(k 3 5 0xb594b1ee31521)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x201000002000c010080080000000000000000000, 0x2000b12af4125d20b0480010200000000000000000000) :=
(br 77
(k 3 6 0x42460926224538c7)
(k 5 10 0x7496122643c6389d1131263dc24c29a2a3a4af11309314e3dc42a123e8d70508d724ceb))

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x201000002000c010080080000000000000000000, 0x2000b12ae4125d20b0480010200000000000000000000) :=
(br 144
(k 5 13 0x8a8a91ae1364243e8d7115212c19021ee4f51315d26a44c149604a296d2b244c5c96f1d68a9095fd53)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x201000002000c010080000400000000000000000, 0x2000b12ae4125d20b0480010280000000000000000000) :=
(br 138
(k 5 9 0x749130a715e90822c5ea425684c89b14e24c5789d4d4638408c71ca3ad6b)
(k 5 9 0x60852d3544c484a896f14e5fcb5844d6b5150904d8af24ce5))

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000b12ae4325d20b0480010280400000000000000000) :=
(br 73
(k 5 8 0x1363dc748eb1422a42f45491f19422a3dce526a2a49d)
(k 5 11 0xa596529e4849e8c614e484a788943c9a95b11511227423e29d091d235c7585489d5bc5589b18d7f))

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000b12ae4125d20b0480010280400000000000000000) :=
(br 137
(k 5 9 0x14b1532c23a460942242326c193622a45854d0f0854249a93a0a1274a9)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000b12ae4125d20b0480010280000000000000000000) :=
(br 70
closed2_112
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000b12ae4125d20b0480010200000000000000000000) :=
(br 79
closed2_111
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000b12ae4125d20b0480000200000000000000000000) :=
(br 88
(k 5 11 0xe518a2e48984989d0c630424cc68af13e44c27472ad2bf8eb45454824c568491425ac5ca2a4f521)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000a12ae4125d20b0480000200000000000000000000) :=
(br 160
closed2_109
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x2000a122e4125d20b0480000200000000000000000000) :=
(br 151
closed2_105
closed2_118)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x201000002000c010080000000000000000000000, 0x20124d20b0480000000000000000000000000) :=
(br 163
closed2_9
(br 161
(br 147
(k 5 9 0x7290229c485612b60863dc424813444253d1151094847b95a2922f51d)
(br 83
closed2_14
(br 85
closed2_17
(br 155
closed2_19
closed2_39))))
(br 153
closed2_48
(br 147
closed2_52
(br 177
closed2_63
(br 81
(br 83
closed2_64
(br 154
closed2_69
closed2_89))
(br 149
closed2_91
(br 128
closed2_93
(br 142
closed2_101
(br 146
(k 5 13 0x3140a118a779d629d5318e454af9130b899115618a5e8c742431d151caa2831d0922a9c935)
(br 156
closed2_104
closed2_119)))))))))))
set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200200102000c010080800000000000000000000, 0x124d20b0480000080000000000000000000) :=
(br 144
(k 4 8 0x1290949eea293126e474a894d)
(k 5 11 0x3d8518f75dcac9650f75040812527b93728e4586d1522745043d8a29412e222cb911a3344e89528d2b))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200200102000c010080800000000000000000000, 0x124d20b0480000000000000000000000000) :=
(br 79
(k 4 5 0x25616c4842e44e8c645893)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x10124d20b048c0008c2000000000000000000) :=
(br 123
(k 5 9 0x952ac5c8b18af36219a5bd57544a191f4ac2baa28689462644a8ab1520ab11c9491f4ac8b)
(k 4 11 0x9911a5c895544a08c11421dc408d1))

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x10124d20b048c0008c0000000000000000000) :=
(br 73
(k 4 7 0x1f48b0ee05322c8e8cd2523dcab)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x10124d20b04840008c0000000000000000000) :=
(br 99
(k 3 7 0x1725186319a4ac68913)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x10124d20b0484000880000000000000000000) :=
(br 78
(k 4 8 0x22c4a927057a3e668a904115250c4582f23e7b913)
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x10124d20b0480000880000000000000000000) :=
(br 98
(k 5 12 0x1dce524e3363aca388d2869584ac728f614d7532212b28c4e9ee56489895)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x124d20b0480000880000000000000000000) :=
(br 144
(k 5 14 0x28a574afaa20d125244cafa8a308933dcba8e50a28a111a5c91d3143144a48b0ee3444a8811d46394d)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x124d20b0480000800000000000000000000) :=
(br 79
(k 5 13 0xd64587b10a564a389522624c758c70b92264e80d9adea28c522c518d6274f7)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200200102000c010080000000000000000000000, 0x124d20b0480000000000000000000000000) :=
(br 83
closed3_1
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200102000c010080800000800000000000000, 0x20000124d20b0480000000000000000000000000) :=
(br 147
(k 3 7 0x5ccab96522a2a44e90d)
(k 5 12 0x931462f845494a1a54c548bb25e47c17a484550ea25486915204870ae25628c9d))

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x2200102000c010080800000000000000000000, 0x20010164d20b0480000080200800000000000000) :=
(br 80
(k 4 12 0x5149790e4dc468a91822743f85192a2ac17cbb)
(k 5 9 0x16c21ca193728c558c11ae2a41821e8570875042a4ab96328d1f))

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x2200102000c010080800000000000000000000, 0x20010164d20b0480000080000800000000000000) :=
(br 69
(k 4 7 0x2e43489d1564a4a985c8332ae28cbd)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200102000c010080800000000000000000000, 0x20010164d20b0480000080000800000000000000) :=
(br 149
closed3_12
(k 4 7 0x3dc979532b211a4bc348b90a093117243aa635cad))

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200102000c010080800000000000000000000, 0x20000164d20b0480000080000800000000000000) :=
(br 144
(k 5 8 0x15a35c4a82ac9490e9593726215a4a4629261292ba6045da56534a1)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200102000c010080800000000000000000000, 0x20000164d20b0480000000000800000000000000) :=
(br 79
(k 3 5 0x2f41ee35d634ac2e4ad)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200102000c010080800000000000000000000, 0x20000124d20b0480000000000800000000000000) :=
(br 134
(k 4 8 0xa290e4546b8c124201d22a2643f90e5082f)
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200102000c010080800000000000000000000, 0x20000124d20b0480000000000000000000000000) :=
(br 59
closed3_10
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200102000c010080002000800000000000000, 0x20000124d20b0480000880000000000000000000) :=
(br 67
(k 4 13 0x25e869291761d44591d152344252868da2f475921)
(k 5 11 0xae12129e44d2925e6b8568d21321a49092917a394c51291ca4e91f0bd1a243475894a4222c7d))

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200102000c010080002200000000000000000, 0x20010124d20b0484004880000800000000000000) :=
(br 167
(k 5 9 0x2520ae47c4e8c12545482ec951a2514898a319a47c3b)
(k 4 8 0x1ee3e82bcd10af1f51301f44e8af14c35a3e438eb))

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200102000c010080002200000000000000000, 0x20010124d20b0480004880000800000000000000) :=
(br 98
(k 2 3 0xe2868bd)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x80000200102000c010080002000000000000000000, 0x20010124d22b0480004880200800000000000000) :=
(br 104
(k 2 3 0x28e97913)
(k 5 11 0xb9a8e4a4504a2a2a11310ea291b18a5bc4a97a35c2740f2978cd1fc5e945226178a292f19a2bc53))

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x80000200102000c010080002000000000000000000, 0x20010124d20b0480004880200800000000000000) :=
(br 117
(k 3 6 0x5592922a46c3c913)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x8020010124d20b0480004880200800000000000000) :=
(br 104
(k 5 13 0x16c7b9150fa55c3687910a2bc2bc549371022ad530a923e25ea986321c5191b)
(k 5 10 0x12f28e86951072a8a8f8ab1ee35c0bd47c558f75ec75aa62ae214a291b18a0a9a8e6292943561))

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20010124d20b0480004880200800000000000000) :=
(br 167
closed3_22
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20010124d20b0480004880000800000000000000) :=
(br 69
closed3_20
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20000124d20b0480004880000800000000000000) :=
(br 144
(k 4 5 0x14f0a655c104559ee30234529)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20000124d20b0480000880000800000000000000) :=
(br 86
(k 5 10 0x1ae2bc8d84393715e46c558a934490854c908d72f46886895e9489d)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20000124d20b0480000880000000000000000000) :=
(br 59
closed3_18
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200102000c010080002000000000000000000, 0x20000124d20b0480000800000000000000000000) :=
(br 79
(k 5 15 0x22a4a415c4e8a3176578f70b08bb22a564948f7514bd87712f1fc1aca31d626251c979aeb28bd)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0488000942058800000000000000) :=
(br 87
(k 5 12 0xba1e44c88d1062b48692505ea8a4947285e8bb2343c8a9132b29810688d63145da2a18a60537)
(k 5 14 0x1161e429e14cc09310a23448b0f62a4418fa3ac348d7))

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0488000842058800000000000000) :=
(br 80
(k 4 8 0x469763ac3d8c11153dc5c8a9)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0488000842058000000000000000) :=
(br 59
(k 3 4 0x43457824857929594c5)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0488000842048000000000000000) :=
(br 64
(k 2 2 0xccbb)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0480000842048000000000000000) :=
(br 99
(k 2 2 0x4a8a1)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0480000842040000000000000000) :=
(br 63
(k 3 5 0xc525e4a47b921)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0480000842000000000000000000) :=
(br 66
(k 5 11 0x242948af1462546086910235c3dc518c522620434aca0fa314bd)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200102000c010080080000000000000000000, 0x20000124d20b0480000802000000000000000000) :=
(br 78
(k 3 4 0x4ac3b8988958a2578c7)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x808000200102000c010080000000000000000000000, 0x1000020000124d20b0484000882000000000000000000) :=
(br 86
(k 4 10 0x17a3444192b0d64396f24e35c564eb)
(k 5 11 0x14524a1d47587f1ae9587b9a21ee4ac6687f574868958cd10634553))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x808000200102000c010080000000000000000000000, 0x20000124d20b0484000882000000000000000000) :=
(br 176
(k 2 2 0xa9963)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x808000200102000c010080000000000000000000000, 0x20000124d20b0480000882000000000000000000) :=
(br 98
(k 4 7 0x9d12a4352b2c222c47d55)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x8000200102000c014080000000000000000000000, 0x80020008124d20b0480000882000000000000000000) :=
(br 160
(k 4 8 0x4c8a121ab989d0574b921a5e89d2e2b2953)
(k 5 9 0xa305317609a5845da564a4a10d7142274ac9372524289488b1452b257d652e6a7971))

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x8000200102000c010080000040000000000000000, 0x80020008124d20b04840008c2000000000000000000) :=
(br 104
(k 3 7 0x10e518a91424a45d875)
(k 5 7 0xa28a295d71c874ac28a2852b0728a34ac7f07b85e3aa2a0eb2844585083a20cbb))

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x8000200102000c010080100000000000000000000, 0x80020008124d20b04840008c2040000000000000000) :=
(br 149
(k 5 8 0x4956525218e5d497859494b0e5bd4f2ec28cf7051a2a2a487)
(k 4 7 0x568d103f98e28cbb1ee22a4bcb98f71a24a553))

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x80020008124d20b04840008c2040000000000000000) :=
(br 80
closed3_43
(k 5 12 0x1461461f4a9ac234454430468aba2b25bd454ac1d69584f08354d2f2ec5c8549ee0ea56899))

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x80020008124d20b04840008c2000000000000000000) :=
(br 66
closed3_42
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x80020008124d20b0484000882000000000000000000) :=
(br 78
(k 3 5 0x7b8c7252508cd)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x80020008124d20b0480000882000000000000000000) :=
(br 98
closed3_41
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x80020000124d20b0480000882000000000000000000) :=
(br 143
(k 4 8 0x22a6894f19a05322aac95317a344ad09790e60d2b)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x8000200102000c010080000000000000000000000, 0x20000124d20b0480000882000000000000000000) :=
(br 171
closed3_40
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x600102000c010080000000000000000000000, 0x820000124d20b04800048c2000000000000000000) :=
(br 80
(k 5 8 0xc518e44c3156112f2a631c43886a263b91516504d1765192912921d2b)
(k 5 10 0xfe25e28cbb4ac10228c6b88b21a549151dc4bc9c97358410a5c90d23e1dcc5))

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x600102000c010080000000000000000000000, 0x820000124d20b0480004882000000000000000000) :=
(br 78
(k 4 9 0x4bcaba56a892922a3348f84352f22631c77)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x600102000c010080000000000000000000000, 0x820000124d20b0480000882000000000000000000) :=
(br 86
(k 3 7 0x13154d1f15e2a4948bd)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x8200102000c010080200000000000000000000, 0x820040124d20b04800008d2000000000000000000) :=
(br 134
(k 3 6 0x504a117a1e44a91d)
(k 5 12 0x5c8bb1564c42791323e0af0aea29610832c23acbb31639447c7b8fe17a3dc8f98a9588f8ee2ae47d37))

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b0484000ad2008000000000000000) :=
(br 93
(k 5 12 0x1564ac4385ecab23623457877040a8a2bc8dacaa8836ea996f0ce1acbd93715e1dd4547c2f4eb)
(k 4 5 0x5e85ea8a3441ec8d0ab0f234495))

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b0480000ad2008000000000000000) :=
(br 98
(k 4 6 0x10d10e1761dc86abe2f4a1)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b0480000ad2000000000000000000) :=
(br 63
(k 5 9 0xa6a3e508ad1d623e2ec8711f2ac57c3b98a10e5050d)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b04800008d2000000000000000000) :=
(br 81
closed3_53
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b04800008c2000000000000000000) :=
(br 76
(k 4 11 0x23e51ad61e4759374ac3dd5315614686913)
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x8200102000c010080000000000000000000000, 0x820040124d20b0480000882000000000000000000) :=
(br 78
(k 5 11 0xa19315955f2e226417628d1f5345585588f94112a35c438f728c75828454aca47c579769590d)
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840164da0b04844008c2000000000000000000) :=
(br 138
(k 5 9 0x22c51a5631c8712b2e44dccd0ee15e28231cb9072aa2504710e528475)
(k 4 6 0x2824dccd0ab17c28cbd8410be1ac87))

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840164d20b04844008c2000000000000000000) :=
(br 123
(k 3 5 0xab9165bc2f8a9)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840164d20b04840008c2000000000000000000) :=
(br 94
(k 2 3 0x504b7953)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840124d20b04840008c2000000000000000000) :=
(br 134
(k 3 4 0x10e334608bd)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840124d20b04800008c2000000000000000000) :=
(br 98
(k 5 9 0xe510e3dc4dc5c8fe0e52e44a90a17a1dc8b14106b59489a522568f91b)
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200102000c010080010000000000000000000, 0x820840124d20b0480000882000000000000000000) :=
(br 78
(k 4 8 0xee44c558cd03e8ad4ac638772268f8f7)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x100280102000c010080000000000000000000000, 0x820840324d20b0480000892000000000000000000) :=
(br 81
(k 4 7 0x23455caf12a4dc5c84a8b9334334a9)
(k 5 11 0x1523440fe554a29292a4578438af1a2568959371ee344a156459439660d6528295937334274e5))

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x100280102000c010080000000000000000000000, 0x820840124d20b0480000892000000000000000000) :=
(br 137
(k 1 1 0x137)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x14938840124d20b0480000892000000000000000000) :=
(br 162
(k 5 13 0x15a4c44192b23a2adb70f65643f87b90e1a22da4a4645854ac989131cab183456315e53caa81fcf74c557)
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x14838840124d20b0480000892000000000000000000) :=
(br 160
(k 5 10 0x2a4ac84acf710e33472aba5548a81eea9aba44c51ad62b22b231d7b0c738ecb8f722653d57)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x4838840124d20b0480000892000000000000000000) :=
(br 168
(k 4 7 0x54c8a8c9a9ea08e51a2068a5644d4528239557)
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x4830840124d20b0480000892000000000000000000) :=
(br 155
(k 3 7 0x2f4569131a260c728cd)
closed3_70)

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x830840124d20b0480000892000000000000000000) :=
(br 166
(k 5 8 0x1ca2f46887bac62a60fe72a8a07f19aa98e5544ae959)
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x280102000c010080000000000000000000000, 0x820840124d20b0480000892000000000000000000) :=
(br 156
closed3_67
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200102000c014080000000000000000000000, 0x8820848124d20b04800008d2000800000000000000) :=
(br 66
(k 4 9 0x12115e0dc3f8871ae50450895)
(k 5 11 0x10d08d28225428c2b9290fe25420d0d10d0d6439423dd2b13911a10d28c5787f28561))

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200102000c014080000000000000000000000, 0x820848124d20b04800008d2000800000000000000) :=
(br 167
(k 5 12 0x2845188e82ba2b8bd17651913594b9a8a2ca2f54108b4dc2f557)
closed3_74)

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200102000c014080000000000000000000000, 0x820848124d20b04800008d2000000000000000000) :=
(br 59
(k 4 7 0x254b79292be10d55d3703192915d41094ab25d539)
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200102000c010080000008000000000000000, 0x820848124d20b04840008d2200000000000000000) :=
(br 59
(k 4 8 0x951465086913721a1a4a98ad1ca31d15)
(k 5 11 0x1c42a24a4712724dd2b1828a8f715a256484b98254ac96f19a3dd2b5941ae9592155c85))

set_option maxHeartbeats 8000000 in
private theorem closed3_78 : ClosedState 0 238 (0x200102000c010080000008000000000000000, 0x820848124d20b04840008d2000000000000000000) :=
(br 69
(k 0 0 0x0)
closed3_77)

set_option maxHeartbeats 8000000 in
private theorem closed3_79 : ClosedState 0 238 (0x100000200102000c010080000000000000000000000, 0x88820848124d20b04840008d2008000000000000000) :=
(br 155
(k 3 5 0x4a8a315ec0875)
(k 5 12 0x2e2a19312ba484a08344b98be5acb095528622cb1ade0a11ee1143da620af2ec7ba72af831cbb1ee48527))

set_option maxHeartbeats 8000000 in
private theorem closed3_80 : ClosedState 0 238 (0x100000200102000c010080000000000000000000000, 0x80820848124d20b04840008d2008000000000000000) :=
(br 167
(k 5 12 0xc71d610621c21c468af1d69588b0b2a562bc899712e6615451774dc988578eb504bb)
closed3_79)

set_option maxHeartbeats 8000000 in
private theorem closed3_81 : ClosedState 0 238 (0x100000200102000c010080000000000000000000000, 0x820848124d20b04840008d2008000000000000000) :=
(br 171
(k 5 10 0x36e54c394cd3063441564584091d0ae5852b2e219722d8319a54cf7)
closed3_80)

set_option maxHeartbeats 8000000 in
private theorem closed3_82 : ClosedState 0 238 (0x200102800c010080000000000000000000000, 0x200090820848124d20b04840008d2008400000000000000) :=
(br 149
(k 3 5 0x2caa28853160a159563)
(k 5 10 0x408870f64e45489515a28ab085c4aea8657c5794615e2f42425e9652ba28a8aa8615e21c6699754c8b))

set_option maxHeartbeats 8000000 in
private theorem closed3_83 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x200090820848124d20b04840008d2008400000000000000) :=
(br 123
closed3_82
(k 5 8 0x2f48d0ae2bc558a107292753c9ba820a32ea304bd15e175226348af28515))

set_option maxHeartbeats 8000000 in
private theorem closed3_84 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x200090820848124d20b04840008d2008000000000000000) :=
(br 58
(k 5 9 0x1ee454a11464ac4555d50c25250a7230a4ac938f72ba43541)
closed3_83)

set_option maxHeartbeats 8000000 in
private theorem closed3_85 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x200010820848124d20b04840008d2008000000000000000) :=
(br 171
(k 5 13 0x2aa3449593922633412a4e44585726295857545262504811720a3515210408ab22d8319a54cf7)
closed3_84)

set_option maxHeartbeats 8000000 in
private theorem closed3_86 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x10820848124d20b04840008d2008000000000000000) :=
(br 185
(k 5 8 0x2e4989650d14e48e855453256a08689430a32c22ac4391619aa9a9a1462545d8ab25648545)
closed3_85)

set_option maxHeartbeats 8000000 in
private theorem closed3_87 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x820848124d20b04840008d2008000000000000000) :=
(br 168
closed3_81
closed3_86)

set_option maxHeartbeats 8000000 in
private theorem closed3_88 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x820848124d20b04840008d2000000000000000000) :=
(br 63
closed3_78
closed3_87)

set_option maxHeartbeats 8000000 in
private theorem closed3_89 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x820848124d20b04800008d2000000000000000000) :=
(br 98
closed3_76
closed3_88)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200102000c010080000000000000000000000, 0x124d20b0480000000000000000000000000) :=
(br 157
closed3_9
(br 83
closed3_17
(br 73
closed3_29
(br 79
closed3_37
(br 163
closed3_49
(br 146
closed3_52
(br 151
closed3_59
(br 76
closed3_65
(br 143
closed3_73
(br 78
(k 5 15 0x4a8b093910a505654ac939732ae0d6458c70ee0c54351319a0a12864c4a087f2545d8a31162bcf7)
closed3_89))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact use_bits closed0 hr hb hR hB
  · exact use_bits closed1 hr hb hR hB
  · exact use_bits closed2 hr hb hR hB
  · exact use_bits closed3 hr hb hR hB

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4.result
