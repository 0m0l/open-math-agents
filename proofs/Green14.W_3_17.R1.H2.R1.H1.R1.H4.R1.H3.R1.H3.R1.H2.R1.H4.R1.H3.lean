import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x1000be800511f87de000da7d9f5800254000e6001c27c9f13e6f84002b0f7bdc7d1ed80050c00340f5bd5000543d2f4400172000810004b3caf21e678cf3bc47b1e18003d400280efbbd000b93baee400412000250010c3b2ec400424ebbac769d58000fc00428e9ba4751d18007f1d073e00052739cd800179cc72e001d3001008000c1c871e00205000f538ae21c670ce4b8500043382e01ca6fe0016e6f9bd3b6de400302000ae6e9b980059c000d2001b70002436ada1b66ce000dc6c9b136ed81b86bcddb5c781ad800334002d4d5b55000d5800381a869e000f90006834ad21a668cd4b450004c8006bc00118cfb3c6819d8006d400294cdb3500044332cc400188cbb2c67195342ca400166001c9000218007b99063e001d06398d322c64001dcc5b14649898002dc00168c3b0c621858006cc00226001be60981306c040029cbfafd000b88005897c5ecbeaf461179326bc1ac5de0017f0006a2eaba40022e001c5000f18000f1705bcb8add0002d80072c0006cb5ad50001980009c0000600222599658008996458e0021b0009f2c2b016257e000010000680087c001ecadab4571592baac15e55cb3aac5a1552d2aa16c54cb6aa45c9518003295053cb9a9d000af8004b94c52e0017452949800624001860013c5194528ea214850ca6a85000928006b4000ba000644f93d27e9e1404ee000c84e93980055c0014c9ba6c4e135800274002b499a65000c88003e9304be0008e4b92d262961344aca0a55000dc8007612849e001184992580069c000760002e489218007d12047e001f9000fb23a8e11e46e001e8469198001811845c91a2c49115800434002d889a24451118005840038e001e44390d8006790c42e001a24290921e84400176000e24190520e8211040e000bd000c3202804002f6001463f8fd1fe7e40008a001e63e8f9800758f83de000623d8f58001b8f43ce0009a3c8f180024c00330779dc3c0ed1f6761023ac949d45d8e98004ec000b2001d4398e58000b4000820021d0000d1c2700e237e00028378dd1c66e4003b86d9b50001580008c0002a00012358d58000440001c699a4350d11ae680d833e001f300005800020cc32e00224328c980083c004186398c320c519a620ce30c6c985000dd8007c4003f600017000038008b0bc2ec5e9750010b800818b82dc5c96c2f8b517e5a0c02cc60964390b11ce58400316001922b8ad15e5640032e000ac2a8a980028c002445394c2a0a51565240019e001c1000781425040021600055000f613a4e09e26e000822689913e4c0a225e0018f000bc12a4a40017e00136248911264809623c5191d000a48006c4000f0459142308980059400262001cd000278001308420c429042188110e400881fe00085000c20fa3e400142000a41e8790f63c07e1de0011f000de8001a8741ce0007e1c8710ea384001d60009e1b86d0de364002ba0006d000cd0d234400114338cc1a8650d63207618c468c5000798000e40000a00229001100ba2e05e16e0001e168598008405815c2f8ad000f080006400414298a5001010a22805413c2a89d0003a09a2640032825894180498003004811e001830003e08a224002d0218841184180039c0031a0019c0f83d07e1e4000ee001a80e8398002c0380de001cf000238000d0340cc1a86500048062184002a41785c0d82d076160400ae000e90003380012c000ac1384c0a0258001c02408c148450006c042104002ee0014c0781d03e0e400156001a4068198003181805e0007b000108007f81404e0001c048118007781003e00051000ed01a0600e02c0a8150007f012044001a40380c058050360202a00c308043a001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20400500000000000000000000000000000000, 0x259240a00000000000000000000000000000000) :=
(br 123
(br 159
(br 146
(br 160
(br 120
(pk 8 25 0x3742f02bab10380d1e17f652218e7916c92665d5922ba4cc234b081ff4fe62f78aedb2866de7722df4be8f9adb5c8f0316666792cd2c73b13de16aa01dfcf8c230b24bad6cbeb652733e6030ce6c9c3e4079cc955e7c165f6ce4781c39967c8cff4416f159cfef27f493e2a1310938c6340773bded97e8afc127e4c2a64701eaedf2410b438ae21ee0acd1adf9bc03a768052471327380bf7dc4905bdcce1889c2c068fa8c7525c8f9553652dfa1d577b)
(br 108
(pk 8 24 0x5cc52ab9b28fa0cfe0eb66af73a733e66f01ddd361785ecb990ab736ce5f5d6582c28bd574b367190bf8da98a732614ccb055749f5cea518ea2b9eb5cedf6bb6ca6f53bf5f2833b9fcb718edbb648e4b8f1b22f1e9bc26cb9180e1e81c04165bbe63e664551937ddc552f01eeb16d655231c0c09a38f9839e66f01c08c2cdbba4fa31cb7e5cab83bbcd6d1dc737a3c523cd2c4ba32dc343d20d0d4e77257dd1f1781dc619ab85f80e3c46f61974781b2c796b48e4b0578d2a231675cc1ae5d758b87f213b8cd498b0d1beaa54dd544de7ccf6334791)
(pk 9 32 0x23c4ecb8ba9c2609a3b0f6d6e81c4bb9cfeda9ff7896070238ecb65ccb471bf65197291e426556d03b76cc7b479972f09f342f23d542703fd3f402d2f61f3de9f6d0ba497c6732d54a832c3d2addfd14bf3098f545f68f73a0c0e0332ec58bf0e5b20d1e874a9ddbc03d5327dc29379be2f3ba3cf987ba77390a94fe538999710f2cc087f03878f99f3e67b170f62f353516cace665d8452176cefccdfdf466d39dc93a3071f366be5b01cce658be309f5c0fe0efb0b97cee952ab782ccbb8fdd9642f7a7477021369798d3f2a57e84cfe41018a50610c9d52291e5ad2aa3c2edfbd8f67152d167c6be0f2139fc3cb612c53c66f871ecbf850cbdf5ecfd2f38c4c8e412d9c70606a79b0f44b5427d74acd803d98bceeb9f19971d5aec59d8b5d6876b5753253e7993e8f5f4a867de32e2e1ec5e65c0e65060b15c2a5573a56a5aa7f33082d6accca3edf5f6497e6296e954be9f0cc19e6d762c66f7b548806875b8de7b6ddae2f696cef79e664aea3323)))
(br 180
(br 165
(br 151
(pk 7 19 0x69708f61d2ca0b67b91ed5a2f3858ba983a9b42f918af68b7ee3bd1890d997c92934f99e1671c19740703108bd4768c5cf382e0380d0d287e67ebc524b37d895a339939b3d6655379efdc2f18d9da817622925954c2dd1795a7b2f9e6f952e68f75e85a6c0edbb34922bb92934dcad4fad5a4f6f913)
(pk 9 29 0x6231a56d2b42554836052a92c66c48f55dc9e17bc5f8afc101acc5e31cbacd52f3947484c53018fa6d36546074f90af730f3874b3a5179b55a69668bc3a56a955fa7e6def21098724566044303a440bd821bd958baad57ecf719627495760475ede42072384dffec6de091f45ed42b7de59f1bdc5600acd6af4dc5fdeb740e47da618a617159c49147d8ad41d3d81c4c841d0df17f75529b9126f37a47023ee0defa50aca2d919a0fabebc4b4059e8311a2cd37c2aafce7297b9b3ef215b4e386d149ccd931c302ef64bf33def1dbd2f44c96583c48ddbd010ed291ca36a077f334e26f4262bc8e0384e896a04cde38f3f78bd028514c51bd14caa8f17e2f0bde69b1dabb11ca51d03f242c9b8e7b534ecb344f664970886bf2b403360b97eda7f719ec5e52b1084162bdbf61eb55999ba5b45cf67f518e23295a3ec0d9a6f2b587b7e5d67ad566bf44cd47c2a7b3fa6d1c3313f9))
(br 166
(br 134
(pk 7 28 0x10c2fb5366f8ad2642d92ca3e4b9b625709573ea27720fe4a51536e14f93a9749f7b1ca248ba46fb6ea76faa28d2fa152162cbe836e9ce584c739c3c7a726c4d3a071bfb239db70653c7c0fed348116a05dccfa330a662facb56b1)
(br 178
(pk 3 3 0x72f717e17)
(br 124
(pk 6 28 0x153965e5f981df6dd9f27f849fdfb0a38b647530f171962edfe79a50c61e2f4a0baeb689f7f5f47c9f448ce28c2f96c4923113bd27f67)
(pk 9 27 0x66338be053e4755a88c4a3d36fd1b20fbea291e0aa339f6e8f9bc9fd26d3d893140b9f14a3eb26e8cd1f515197d62053f9ee6783035668ff9eab1ceb4f324f0f21e947fe71ef487fcb19cf65924836d256811c89cf2d0e2e41b2d52df4b215738ffee9d53a942ebe4195a7b55ed092f679a9483f7131cb49c7ab2484d1f4da115a55b35f997cde33519792e957ee41a1720b7e9579d0b915ec268fcf8ba568bee4f62fa491768fe75f78ad09b7d52b4a9ce42e9f04d4a6f8f9adf7a246df55e6590b84854d9ed3e4decc53d7836b793755a33ea6dbe7129b0ae78ad2926d75679926fafa12d3d7fe667d184b4cd8de8fe3e61def3fb92de9b1ef5f5685c8fa42a7738ffaafd203f04f7bdd469b0bb4e78a77b8f9ee26820115a0ba08974fae9bdf23a9126fa1cc3a9d85ef497c72614e61d53ef32c5f56d0f092ad1311a5f47e153e173ffe8a3fd6c85d4ada4173b77dc7b099fdcea5218f8bd7b992bea1e6abea452c59be7b09b12fc439254ad26f9ec1b62d85227d149ebcbe80164a4c935762c52a5693cc7ba372db7a1333d123decfbf))))
(br 167
(pk 9 36 0xf7a9e9d8bdd1f218af18e33de816f62aa585546db9465319fe8c253c50a8261f17caf9d04d08bd6100d585496332fac1030de9ca35dcc4aa428cc3089d1fe9ba2a19edc532f0ab02428cc2a8dfd568610f85fab7345390da98bd316d4c6615fd6b78946aa5d4c57b35f9908a656cd99a17fbe1c2fc610c20f95acd021e61dbe31d4653edcf3bdd21bb7b9adb8bc2ad2e121ed02c026f804f3988786f2eedd2aed0a0fa1cabbcd19ccd79a6c03ace37d66f487db87966a6db743cebf89b2fb504cee821b398e567229be432118e338169d57679b4b69ef874d8c3b76e9059aa31ddfb3a10bbe87c37e2ac8ab0b43b35badbfb9a4a77ab58329dc938c2a433f9eff50633f910efe773095aab314db5783813bd2151ad3440c7bd7b987f50e42e497ac401f93143b6a9cbdb70bf07f49f214dbf14dd6de89047f0709cc4be8af717ed225ad69f0d9a7f71c0e9fb50bd44cc5c12cee2f214c9392ada8115e5f5f98c76b48cd7aa3208c5a5b3e684c634472c238f476e6ddeca2ad00d596a0f6617e878f)
(br 171
(pk 8 32 0xd3146755cc20602cf1e4aa25a1bedeee6697e5114d4a54ceed242b3d96f72aef629fd1e63dc15a9988a5befed4ddcb662292fcdcfd69c3c6f8a4aad57bd9fa29568ad4254a48dfd4fe65396ca994c094a7f338e38a617316f999c76f05699b8cf3027af21214534e8a5bf2fdb4a96d85261cd3f76e3bb341c37d376fc52059e423bab5f9b686c06cec16f2b56f2d681b4eb7c5366d1bd15a30b8e7981c38697743becbf66a58a987698f0f72637d2b34049dfcecc47bec5337b3c66ea6ad528079a5959af774171a73c840836338bfb5)
(br 173
(pk 9 30 0x1fa14ce84cfd02a50385ba997edbb3cde3bfbc93567438efce7e9bdba0fd3866b28c51a7b8f3f45c2e2a77bd0a2bc17eaddaf91ee261697d9e6f529657c90d26e76d9ee7bd5a859a36c8d0617c8a4ce74e6190a6f3c3ab94e2e556af1bf9a15fd05f682fff5dc59f7a3c6df38a65e21d5a42a3db26d9ddf2cdd20ee2e5b7122fd370e8a552f95a705fce09481c72f7e301fe770a4c2d03a7c924314dc4d394fb5f249bd87be35933c2cf71302ff26d84c850ce79a0514c1775e09ac14d81c2ddd05ae105b4aaedf31e1cb0f22536fcc5f95a7fe73d8a613d68dea52f4109307c5d36296e82c0e5f375fdeef93dc4def4150f3101b510c21ad7a9816d2c10de54e15098c3539bd26157095a71d7e7b1dc6fafcbe72c27dc7d66b6f1ccd3dec8f61500fcb6aa60a839ee134139c0bf19f2e3036a2fcc4b04274a0bb3c25bce83eb8d9a1338408897b2b5b4c4fba722da8865f96a1fd2312fb3)
(br 134
(pk 7 26 0x20cde9d7d90a0238409a45c7b4de4e735a857722f7705cdec3c0494d2d91bfe4f71f387744301da0ade15e9bce4c2eedabe13b3ccc65f38ea0555c86e1e3bddbac52617d881138e7631f14c778300bda74271328ed0ebf237f7ed9c2bb9a727d6a727b41)
(br 183
(pk 7 29 0x18b2a4a931186265499ff54b7a4247d490fd7fd8a6184776edad94ce6d4cc93919b6e55fd0b925b46390bec53a7139eaf0ef9661428ea736a95290a493bf38ee9b2bcd9870dfbd21dddfa627dd2fbcd98f1ee3edd0cc17a5f90ec14dde8dbdeb53a27394ef6132b504dfb65bc2bdef502edfd7959d44c5b53b5)
(pk 9 29 0x337daae29809bcdd8f3e785cea5499c7dbc7a74c914c6dd8fd9975736eaa7762c176f1bec24d9575d8d4ca930b57bee1f4f99558b4e6289bdd4df68fa2e4e6fd05d847b838f80ea1173906a309a9c3862df2ab16a90b1ee56c3ea6caaf21e7cf626d1fa937dbe97c5caf1f2c50e8fbba3536b7de06e31dcc5b0aaef78ce0b82f27d7f5e7af2a6324ce47d331bf16df0ce29895a5b53e33355f470f2a61c29988d4f8e87db90edb9399c8cee305887def313ad0ed3b741bde4e6c5aae2990a7767fd86f7daa688df1d8f1be52bec7453438ad1eda5fbb7a22738d7d9f364d8ce3ab0f7b989e60f9fb571bf9e24af863a14a9872fa0ed0f18edf67074cb03519cc7161e7ba485ff40ada4287b2b66cf3d237e3e69871be70ed09b167fcf26d3e5f0b8cce4e7337d890e496f1bfefd921d3a6147d1ef55e0b0e9c292256d1aaf7769fd3f69c49f7a98c527d30e2d9e54cde3398ea336f9a7ecdfcd811b3066f314d93984f76f473ed38dfc267b4db495765f5bacfa72750ea76f14e6f6b53616b92ab8a7a4662e71fc84b5576174fb4c7a08046c81b7a89a9bec67b5))))))))
(br 140
(br 182
(pk 6 25 0x62df4b3b5caa492333dca7cbac0d6f27865eca9927532acd90439cf77316c211d11257c273538705772e109e904f0ea212d777d806f5e2f6f21eae291229)
(br 196
(pk 6 27 0x34aea23dff656f2032db3db45e8718d129c9db746a78665d45065b6790cdbd3b114d522de3c63b270e2caa0b6b8e85e54ccf47ade4c352ee71a0c5225f98a59a6f)
(br 202
(pk 0 0 0x0)
(br 206
(pk 4 10 0x8366992c5904c4269bb4bde47b9)
(br 199
(pk 3 2 0x1d563bb1)
(br 174
(br 96
(pk 6 22 0x11b9cb3b6453260cea9c623a9336694036484695d5781c55e60b7b84232f05ed29f738c725aa5c60737cc1025b3b99e9d6c8354a2267a117eba8aea49)
(br 184
(pk 7 20 0x19c036f017eed690a43e9894c16a808eb9e044e42cf016bfc6dbb7d36f2a0133a75b92a512b3af683b97ef33def1304dc6920130a739ed3ba34f7edcdef71125d6e03655bb5621f73c7f6f117240602ab08adc5e41658b9b2a771e9)
(pk 9 30 0x177bc83a1fd65c28dd904c5e46f7a940b9f11f5937d39b24e7aa12a9c9c9f70b8db3af45e47f16ee3171f23eee4752b2403f609b29820191887beaa4bf5e1ccb2222ec4e33885489dc2ee235e9658ade526d9c05b2752f654312cee3679bc16a73bfb80d6f118ae3b9bc971d4aad9d6f29fbd05862413620d6cad54c1212ae78771d1720c47bf2f65413e2c95dbdcc2f3576526022321f79f7560be93dc8adc38c1a22c423cb52e2daed52612d99293208ae1cc756fd2a174fe1e62c8c8557687d30954c90585fec536ce2f0a7a5c6075585eab7737a54b64b6eeabc19f5ef15e616bb37af40d6e7cc87d46a7ccc973ea9045eb7955b48c5efcb4a97ebdc7445bb64631f18eabd5613d111ffd7fbc31febe7cb630ab70bb3c96957716faa67fb8cfbb38032ab0ac4b6bad926abf0f1b7234e623ad1085c39a7d1aa5111d545ad2adef71877cf02614a96c970e64fae3de6c9099762b7615ba0d239bcf9954c2a909f16e30b3eabcb9aad3996c0b89d8a54c25b549045e5faf71b2cab4446ea2abc05243b81bde9555895b28d498062e02d771a9545eeda22ba924675f)))
(pk 6 21 0x2bf6ab2c05dcfe62ab309d4f6747c6216df514dcb7248c45c7712e4faab1f71bc1c33c38ee260eb2e529bd7c6375a9)))))))
(br 192
(br 158
(pk 8 26 0x4c72132fb2cee56be464a58f205b4fe0acd97a4256a3c960d658745e07669dd4611aac04cb90c43b51dc1f5c3799b8cb395755bf36d98ba20352dad2c116772ebd01a8ad66ca2b57c8ccdb2fae32aa9c2f4bdd626f9c6727f8710ed756ae809fd4e33a9526dad9dec120afb2c59d304c937d363bc97d6b49bbadbf43885c911371ae3066da9cdc974be84c576fc67c3c25ad52abe629b79f459dcb8bd87955e131d432ec4c9badf864dc397d224aab7)
(br 166
(pk 9 26 0x26d4a7a8407fcd967e68203eefd6a9f99fdc843d645bece2936d996a2e7ecdaf8e7de4484cb33914b5a5f5a426f745569af758551576e132fa9d6c83accdf18bb34e836d47f59aac5cb5a20e7cdf86df42af4abd0fa64ade5f990aaba8aa4be8b21b366aadcab98b7137aab01f92d9035bcbd9d35cd82262146ab4d366a22df57c5047ae9b06a88a5462c8bbdc890aaccab759c75cce38a7925559bb8b7235378ddbd6683835457dabc07b35a966e5efdac416e33fd955b2a22962cde39dd61ef3e875b2596a322556fcf7e0e63500fe6c3cc220ece326e617149ddef559f9ab57da4270e5a82d73275dc0366538ef7abe10d8f0be5450e05d88384362a58d2ce4c672e9660217708ce23da5b94e26499b8c472568a5c2957b6732e492acfe62b37ca94677bc83aabe31bac622e551857537188996e9b33)
(br 174
(pk 9 28 0x7cc5d6174206388af4c12583d0343a4de1d7ea888792db2076e82dca5402921d6313ee5817c63e6e39b3482eee1a0779312b75eabf2c89806ddf78e472055a05d37a5c6d521a95f2494ebdedd2b5075c0d3de46a25eebb5a96a6ddce841a06594aa3cc3c5cf921545ae5b955b2bf5b200f5a8fb56bbdd0ee066637aaef79c917411577ccabc6b3601b304fb544ee2b4692def559fdb29556af88610f5c5d1f4d6964b39af4e5e8997aa98ee0ed9510b3b5e03806bd59dd17b1a9b2a1406b9a9c3a1347aaf3638f6a1d016d5388c32899c7faa34a18be72361e38be5b26f47d7e84d4a666580ab4a73b90a7f6d4c101ad5b2a20d216efbc2cfee04cbc8e2594aace69b15d93a34d825e8b834fe7ba1324360a11944e8d0bb9c0a9bd705c42a1069dc27b3bf0c75e215e4d9755f86d70e6595f35cfd5acaaa843f0f0352d6e419ddc26ca7cdb4859b51b326cb34e999b52c0656b84437219a6daf6e82e1a06ae6e70badc72d5f793a5bb74ea0bfb896dba8a3caaddcb6fb1)
(pk 8 27 0xf773a11d6d4abe5b2e719cc67519dda434f7237f5e109fc0d5bafb663c7cd281dce33e1e1ca34366e11978278f6c81c537b9922e26e170d08c5e2164d5c0ff6131f99a4fe5b8f2fccc99b9beab0d2d81ab0464a153a8c051e966e85c066ebfa08be0101a85da65cc926e2ed24480c59cdf20d284ecc375b3ad7c868bf666f8f90d03597325cb8b8d686bb81a3a25d3825feb6d98105bd5d2b975103b9c2e6db84c9fb035671e01739ddf6f903dccf92a8cbc78184b02266dcbc2f5cd1a9927f21b353a29bec26024b236235ab3118cbc792d39cdb2fb4dceecd03aad1a83a5e32e2659a5954826603463c621708b859c9cb72cd9a26414b17d54c781a0e313c8dfe5cb3fb19cd82623ccc0c6766bdef7324838b))))
(br 200
(pk 7 33 0x9729e3d66296fcee154acd8bdef7197d6ce332dc06d94528f64e7eaa642b538eb75d596fe5cf8cb52d654ca21b0cdab04e71d392d7b0f12a86f6256d759c25d0d87c69961d0270d39c2dbfe8652ddb72ab6561f573657592b1aa9ce15f5673235b3d716a777ef1d4e4e0eb928355d4ef9a5623dc3cd84fef37c51aec2d9512fcd371eea4921101b906dee23)
(br 158
(pk 6 27 0x69332f5244ade425c3af453b38f2552e9529512d5bcaf9c81d4e6db976fd790a6fbed9a3c97d2ca54aa2f54cfdd4d5b519cb7067364e4df657188d5661)
(br 204
(pk 8 31 0x7ed11d6af2f7deb52cade4fbabb3471e2b7d4af4c914dad5cc63b5cc5fab52a81390386f8bbab317efcc52fdaad85462a81cdebd65c4f8eba4c4beb5224795197d66bf45cfb5ebf351b37dc22b78b992bd26fec792ab65ad59868fb8abd5b188e7316b6d4623a7b2a6cb54b75f25ea7ff628bf6c9bcad439840ef7c78621a9aae42cdf0bf4078f3a98683bef8a726147c8215669bdeea32f0abb79578f8a568bdeea26172e648a6fb1e4aa5b03a8d9aee2a66ca41e90f7a6f9cb5cc314f6173536b4b20b59a3c6fab36cab7717e297e630b6ac4797eb34b66623)
(br 208
(pk 9 35 0x10f229574277478891dbea4c1937a41069fe2955f6d917edb8f4b7b38bdc9ed3a6cf755296e0be5575b2c2a552ebd4e7ed4a9a8bf5b710e74a93deb44b17a3db2db953ab8974a32e3a258985ea28fbd05e77bd2396496786dd71acd1eebc8f55cee429944310ddc34178e997197aba3c0d3291e4405cff39ce715bb105c14eaee38757315da899738f7a2dc348f32e0242994cb014685cf6bc94e9d0bd2b115c17df8075555f14479b8b69bd2d9b09f2c83ecb62786a76dc625be92afc6f799737c515d374b86d8a5eb2dc66f433556e22fb0ab13915f0a27ed5c659b791c6cb95497659dc46476cf4633826eaeb36af5e96e5b6ebded6ecea5aa5614de7ce2b08cb6ab7e77178aedbbec52cd0a9bcba33cda8db3a3dbeab48a29379f36e8e592a509946ad19cb73a845c751518f496fb378a51ee5cb6b5ab056cd9cc5178ad6159a6e5b54ad4ccb5719ecad0bb6730a248ae337fb88f5aaac66a79f28e5472b630eeb6719cb7327f3)
(br 171
(pk 6 21 0x3dc35574dd7c9202368cef73fa957d4e47f3697196ecb0f45cf7368c2160da937b6eb57f4dd3ad217220169a751a54665bcf97306ad8be4e6fdec170ec5)
(br 163
(pk 0 0 0x0)
(br 196
(br 174
(pk 9 30 0x17503b6404b045e1359da92ed716abea9832fa47d9ccb31396e2ed9daecf63fe596a55c6d0d14c965b16754a14eebde38fe262f039ad25960b6ecb3dae6133c3f92f75d82677d96214b1ea9238a63359af40e2f5f6b952eed764b9eede42f29444867b65dcd66299dcb35f40ebda736e4356a881a0bda89d2ed87b92d705dec2656a0839b08dbd14396c668f29d2daa7f17d11621569d2ec57906d4b577185c128edef421f3a0c8e328ae133ecc56e8f1c21743f92b57a1ba471f653e6692a5dc2e250d659ec7ce55b41f29c552a6ee8529d7d5cd7a872afb2a23c371c88b59f034eed93650ac49f7b376f49f137f1d4f5d0425bbb64266ca851797c82554aaf78c876bb09b231ea6ad8d4034aac453b53d8c51ad495aa2d92afb736f7a2c18f5bc984663a18de82e6fcaa623a5e3327e3cabeb4298750a10b1e33e382f636655c855ac18bd0e954bc63440e3313009577f19ab465d5ca9bbfe9b76bb5a84b6231a523aeaa9038cdf67b516dd7ad9c2fb7ae105ec94a97099a55afe3678e4e5aaf47597)
(pk 8 31 0xb9571306cd6d669833ea572e3e659cbc9850ea9d3eb2c4b35d38d67753354a4b718ce1d53939662e2d8b68e0d07d26e5c52d94cbcdc25b11317d043ba39054a339b65e23adc9b91b53d9bad6ab4a7bac549851676cb2e7af46a295bcaf427c74babfb28debeacd6a45372589c8e5b718c4341c13e4352a743eb13251aa7309b0ad27b512fad6acf2c8f616fc17a392e1c5f30aa856fdece15a6f0b8cb954d4d8acd372389eeaa933))
(pk 8 25 0xb9fdb7403ef5e8f25539dbdb2a366b242f569dcdba2998ad076fa2915714dabde61a939ca9a8dc62966bf34b3dee77e7b38f7a98f0b84bf71eb553a1d53bdea32dcb72a7bcad3086b6f544ddfb3dfbe2b64e7db88aad013db749cc8e0b332a734bd6f39c0b3258466d6b65ba966cedd6936e67f98dd73955adb98cdcb83403a4262fb50c352bd3e6f72b43fc5dd953f32b57b462f9efe74ab492eb7157017c8bf37835262fa7f5397947cdec2b5d2e32fbdd2a7b5181cb7668b86fdd8f9f0e4610d5ed4b8c304b723b671984c5f37))))))))))))
(br 181
(br 151
(pk 9 32 0x179fe17a586d52c5a7c7367364109b975d45fbedb2649be035a88c5e1d62d895a5503cf6f715717e72569ed2cb509bfdabc13338ff17adcdf958c4267bb338f46bd16e7bab193b21d320996e7f8cf9b17b12ac0caa3395a1d62c0f3deb97a9b330ceb635ade130eb16fb6cb578ce6151aaebd15c385cf31bc3adf925f6ab9745659384264ecb7bcc25517f4b8d26870b8ce7387919b1157625221ab1e5c70b089896d32610938b826ab96ebdf72f41d1333e78a70aed5ee492a984ba9303078c5ecb5679785e24c2f9657e932b7b18af8b73381ef7274de4e1bd06abc98bf1af9c824e93909cfa46703d746cd1b8e3de93cc67ba8e381e5f948d63cc520d96ec4f77b3ded5263a138677b6b4e1f73dca5c73dde6d2625944cc8d7641148af2ca0f840f6b544562f739275fa4faa3194571050c61a73c316b5737db2491e4aba1159eca6d5ee386b5b8ce13bda8c572fc93098bfd232d9ed67b3172ede1bdceb751aae33fbbffd42dc670db65cba1dc751ad4532d85c3a79a6caa3362cd9fb07)
(br 121
(br 182
(pk 7 27 0x22f3d4886f6569737f0a409f9a40436648fe9703df6451320b08b65922ba8c9cf22b78618abe9b937b31c65b2730fea5377e9bd75616797cc7971cac28afd679bc0ca9b5228fe6c61018df17d4876783654d5ad59a45f520b9c4456899ea0f1d23e92c62e53f7e9ca6314e764975548115a52456f16c89cbeaef)
(br 196
(pk 8 24 0xa762b36b4fc64322b4fc62e42fcd3781034c41e1c4c2d56baf89bcdd4d52b61c17fca0fd79faeac4820d37b3452597f1de618f034a99bacf3c320d1eb3eac29df8f2548bdcbb3c0462d3372aaced406e787204c4650abf20873c20f3f86c8f67a7d462f1e984fe3c954ad15c3f025f37a1c640c470a4fb552a655667efd6fc56c3a3c021b7b00c01f39f74444c7d66b161e2bca74157e52d7f3dfa8e355b3d6acd03dca2ab14dcfc066f2fa1d8b47ad966d5614d747805fae172bed1e42a88afb372e700d5a259ed8b5abec9c1fed78e1a0690ab7955c64979e01fa82e9de3035ea8255bf4038f32496f562d87a540b818969655638809edfae500f2d0cad20b1105fa628faa1ed9215441afb1ff9cbe283f693bdeac514843a0d469ecad13)
(br 189
(pk 8 23 0x13a048e1cdb890a8fbf1d5c527270b12cc5cb3e49ab3edc439a550c22e73d3d48e3bc0acd7ca3ca2f26ee321989cb951e956bc271cbce4f9fe866bcc3211e80b109d84e75fa70d7fb96af7a72cc5c7ffa8c9c2f5e56cb8c3f727386ce139669865e0f0a7f71791cc3078be848682185e343738a5c28f2f8bdb2e53956855d99ca885c08f4ad7b29c5256b8c65392fa55c72170b94420a2ff385d44d57d8c3ea22473fc472eab46bded0c56accff4aa3dcbfba41fb3d3e32875d452c4cf7fbd444c24afb95a7b2113)
(br 164
(pk 7 21 0x1a49d37468bf26e6486d5355fe9541a9cfe1780aba4ba34de957388909dfee13869c7738c9fe2f627252461453fbddcea2430358f18c2828d315143924deff197bb8c63a55ca259845c1b38fb2017b97888341e138987fbdc4ed572e17b1020db652ae57b)
(br 184
(pk 7 24 0x1eff65562cfb61379734b2b575114ea1b346bd5312c535f804618a6495e8f2299178de8201187951c9f3953045c2204822f23bbc1f8bb97478bf6ce0523aea5f109ec88cb54b656817325fd4c0d09dee8a2ee537a3c8af63097e06cdc8f03192b6ac8f23bfc15e161b)
(br 76
(pk 7 21 0x7e420b0b9de539242eb53bca409171627105668a429f2b5c804fc865914ee6bf0aaea2e21a241b00ea807160bbbce75b1655a7f81fa40b9fbd9a4ef5f10dc722f381e0db34ff4ab16156223416066e13)
(pk 9 25 0x1d4ed7855267ece2ab91de524fbfc77a5bec9f3bc2e2a7be938cf7f92e6e1ff663f4702eb3b52b5758f2296ce7788e44731567e5685c860797d64032394ff6778a439ad47103d88277bbfc0a5519239c2de55e2b1662d9f730fc47971fe066b51a07bbcea6113f14bec96cf248f864e45b50fd6472490784552ef2d5921fbd78659e6190a2c7d34bf5563d659c8c72f8bf6aba13ad47e9bc6996076610e281473a545fa1fa388ebe4127d9e322fc891ebdc2ae77f0883c3f2e9d7ac829314c19d6452232037799e9ba03e8f2b514992febd66ba9bc8225a2fcbe77ca877c53902bd8bf1cd52b42b4ff3c362f0fc3f5b11486e4734e0be28fc82648aff22ea95ac3395ee2b7f4fd7b709cbce4e94bbc4fab564c9cb9c570a9125b6a8f4baf70c117e2905dde7f8187fa0c576acf805747b3f70b59d8569538552ae7050ef719ed14b5032c81214a85c982a772e72b49c7232f700cea95324ad0170fcf073664132290cf3b671defe153e6037195acf5f0ef329705d61fee0a9d3f9867b4685dc69525c61b90157c1b2c83c27131fe8f62c5981d51106cba7f27d64f70797c273761)))))))
(br 106
(br 162
(pk 8 30 0x165175d8640b5d1786628b7627afbadb281e438b264f23d61e540099f50321d575e989c81ed73580e350ad32930d90e4411bd06d480602ef1c7378ce23019934ab45e991e7f556d56b988bd2a52192c9deb635a528ad94b62281a701aa4534e9ee31eac0226d966a54fc059af72199f50fea43ea5ade4f990abacb72af2ad7114f9578d4293f511e4ef1bf5a8a386060ceb2870cfd8c755b7c19d69187f52c27e8371e24cca3cad7ebdc7954a54b687a3)
(br 160
(pk 8 30 0x53a54dee315a358b43aa47ad5dad0b1fb95bf72e8fcb0cbd41a6f1fb8dca7ff729c655244b302012932c5f834de03017ab54439535372eb3478a66c44cf8cc6100d665d4cd365b8d5e3a3e8d0992e6f70cf9666629a9bdce52188ca50ee5c9ce11954b7ed9c05363317d18669d4684d96e501d72291430f2f82757bc8a4669b52d0e67bf5c6599a94f8c4b59c0f1707a2fa916ee137a0c263f5ea16e103817290e025e09a0c516e45175393a96951382fc23980bd497f2e190356ee5c89365214888ca3dc3466681d14cc5bfbb105e7af72e4ed54a9fc2e2925427ee671042903d39bc262321cdf142902138fcaece48feafc86434e9f03f8427224e21662b54ce70a9cde03ee2a995b0c8de677d815ee03d18cc7a1481468664d1ead)
(br 164
(pk 8 26 0x7cc0c4b5ad1137a57dc6f010e8bc13b0abfe1197c24137c6a7c3559c2c454c6b72f8ee14d89caecfb175bc9c262e731b3dcd2cbae1e4deff2d4e3cb8543ca9bf52a6aeb38c4f48dafc43261655ff092c833a00b5b963dc284206c2b79087c262c3eea6599696e161edfb5cea2eab29346af49eae0eb2f557de28f7031997e013129438c237d61bd30d26d76ba8f217184b78a234de038ae125a1dc74184c0e2fca70596f5f82e61c99c3ee186f45e3c85c094e83960672f69f2c963cc5ab9274605e292eca761875c2d253bf85e04dfc350bc796b68c6724c36308638745c962f21f75dc5cb591c24b5906c9c7b97e4b01904bd2f0be8c0f0b94990f86df3105c6713dd47972e0db650e2922546f70d)
(br 76
(pk 7 26 0x7ec3e887ca4b15e4105f4a29f47124d5a17811bbc8ab6f2cd149bc8a660cfcb8b394a98391246b480912c41d8f238c5a446bed3fc2020d92d0d5f9164c0243234f5c8fb786ad38514ce10d889e548a3950d8bde1ed59164c670cf06cd13ce804af12603433169411cc79f8aa4572b371905a48b2621ab42f02df81e47ba8fd8aafc4cea6ab258ceafc8edf4896fdaab7)
(br 172
(pk 9 23 0x385c9d9309d1203e0c448e827cd133375417e10c8894189a551ad571c3a525381617e13fb8e07468f52627727280a2e5ba330f8c747b4e4b83416e49fc4b136902a0c731a09f1dc2c4708efb95a45108bf5b66a35a5667f0f5885fec8c226569982629cc838ac66d9185ad4d8eb0ae49c20aa3388039b29dc218e847b1462661ed18336343c274492ba430e0d3a0d0e8ad1a4b02c984e930f5c3aa177270a3f0d417450adcd7e26ccab415d189fdcafc590717e332b5ee3d7f43052aa5d1393fc6a70d7d58c9c655293173a5599853377a43e9bfd4c3d1738db3ac8c406a3367f791cbc71b9cd0749f63c205d1df6c58cc2729335efbd07bbee902b59d470e2c9c8fe16d6719875461b454fb7c896ab0ad945f9ef033096d9a171493e3d72e5c05f713eb435fa4fe961f60fa4d6222bcebc96f76b3b35c36630c1e04449c6ad2a42746aa9b164292f94172b5fd46149928c07dc0a011ed59ee8a2667)
(pk 9 37 0x7eb7efb62ca9b920af42ed26193e4a93a3c3a131c483c937fca15f8534869b2fe2ae596e338972a82897e307f733f0e59e1ef70cead1d4862a8c5b9565525a3c0d053f84df6020695805bc3ac025bfbce5028191ad991eb3c588fa5bcd9391abe197a462a8d8854e6dc714c5eb8eabc5ea66a6e5c629b598080c79027dc5bedef7ea8d9a29558387be2b10384d1ee5d2631034dade4ad189d489364716bb271bd2cb6ab17e610e99887621b1c722a5916ce68f0395ac45fa8cb3ab01b97394cc637530b34dedf8a40f5906756fd6c9862cf2a3c620e166293a7cab5b2ad57308342e338cc5fa8d850195aaa4114b34ded623055d5ab244062f3e6055485e309ef6b62e5de9d4cadfb3f5a99145c0217058f221e33a6cb735a7d543dfbec505f49142dfa2351b93de72d76750ad39d6b7e6b64d127bd8b11b64822f00bad4d912596cea1e2317116f4e3af50fad37a87912b72355aa36230e686f14e2863aad581c62524b00855e8d178b326410d84b2f55938132704e6c5217668261b225462f71d99fa8a27310381aa8dc7ee64320e7eee56c8f4ad47))))))
(br 96
(br 90
(pk 8 31 0x7bc08ca1715c921515e7be9c1a41228143b7d4ab5c824b83597cec282fbf0ab8d06a3313869d57a4e370836b3058acff3cd4fc11c970506fd4ddb8b130c56170a9245780f4e61069050ce373a7cf78170457bf4826106b8653b8c2edfaac74624115e1518bccc2e0924bce76fc1a4170a6eb39d10405376fc9ff79a45cff1cc9bc694e39f542bc5f4a968c8d2a7020b20855b2e08e612c0bfc5e1d218ca8408cbd46fd704828306fbdacad)
(br 76
(pk 9 31 0x17b142be2f3986e0905568d1582d2a45e1718750854895188957e1d39d964b55a0d1a0b02c28bdc901e957295c2a9310f19f8179e73f03ef29d2a9325d1a15068aedfa2b2d3f3a0fc1e2bb2d3ee36fc04ca9b81cfc75f9f83dbf17aeb38df68d194deab6fe2a4d372fbcd66451bea24fc54984fd14624e59f137159e0b4aa143a845f93109053ea5acb459d33c7e9d72aad2af319e93d20b10f1943aa30aa96a777eb34dc5c02209c684fc16b34fa4d150c693f0bce33f01ec9cf2372ccbf787e169f4dd661b0060f21499e60db2d15ac01f55f86a5a078550c739fb0fc28ae9d05b8c1a9b885120e7cbb2def0fd04e3451120575954574dcbc41b333c36c4b53656a4acdc849bd7f9e9f50f06cd625dd6ba816c93370a8a20efccf798bc39a7526b37f821e7be176437e97915a7d1a040622ad)
(br 120
(pk 6 20 0xefe471fc88a68d194ff3de47fd7bd8b30de88e45cba349f231aecc4db0cbce12b1e8a409bce10d8563a23d18079c2bf7)
(br 102
(pk 4 7 0x538ac3a179fe044124b879d1a9345)
(br 83
(pk 8 37 0x9f658d573ace9c5ea260c2d48bef50fe7a730e7c2ee088ea834651d4974fb6755b829d7bda7d15da96a28e18bb950cd6e49cf850a887c68d10cd7a74d61717a11fee3211cc02a98951d41624fd7e53b0884afc8483aa4bb929d359243ff5497249790c43c6df866cc423991f560f01ecb71909057ca703c79f0c9914deafc70f383f619f30c650e632172eb2dbf5a9bf8a05c12aee4c2a2f40ad515bf06c183fafc669551834820da0cc4a6105176be57fb2e329dc23cdfe5f0786fb371149b0a0452953fc2e07d5e91fe8a9f192fb7ee3249ac7f83c3bfa1ff3a31178fc84083482d96947)
(pk 8 32 0xc8fc106288264f0c96cd2291069122260c3090c6496339d2135e0dafd1fb21e65d6af141c0b8e39d7090a0e6d66338ac48adf8545371c6645e111196b18bfd46c3274bf2143f29d86e48ccba2fc5351965d2f785e11ef42bfde32b855f81cff5ec5178ccb5613871600eff14667f98fe9e65ee68bf376785b0c61bf5ac3f42c461cc8961f180bfd70f24921fa45d5e077f14c43d37618bf72e7fb548492860596d7aba2ca177ead496e31955f91f493e3242b8d9f6629023356ae562d6cf4433171a0c66ea6dfbded26bc87348bcfb920ba0a54ff47834f3249ad66de1c70cf642cd7bf9653864f813fc82e4acc86f7c985e7f80aeb6fd661fda842c25559910caf8f41e708438a2b97c47669b9242a938d1efe3479bc66df8eb9c1b))))))
(br 183
(pk 0 0 0x0)
(br 196
(pk 7 33 0x17a6bef47a299e1b3457a8974638cc52470207d394e8647fe9164dca4b5483631e5c4267ae938a702fe1f838621b6f3941577e79a2de85d3ee51499f48f4e07138c754ad4966f321e8365b2fc62454dc08af03c0f6629d08e84e1a478a566ad)
(br 166
(br 91
(br 162
(pk 7 17 0x1bc6fdbca437d5de84c8a6433d5c54948736ceab8ca8cbf3dc1c9bbef34bd47125476637c7864cfa9fd0c4c93239f8e2fc5327d2381d528fb5455e9bf8e9f2dc3792d8c33ad68ce79815eea317e8f23)
(pk 9 34 0x1cf7a49386836aa74be1d51e597d26d9cde8f15975ca658bb5cf33967c6249751adc6f7bcdcf78d17bee3f6ce890e3995922b0c73b7d4a6e70c8bb3bf8e5b9ad8566186bef6a43a5b1894dcd2ba8d2ae922902053ef53cb8b7043ea79addbea32db589f8762cef7a8fd46930b9ad9e5b88933ef2a433192dd0bf45f0272e755183c02448cae114bde07b49bd46e5cb6321942462d8cda9567bf2bf5a472e59eebe7bd6daadfa1daf7af511ad4f7e5ce5d6a3997e3d4cb337a154ddce5b66a8c8b528f1481ef7ad5cb8bf130bedfadc71f2cac3603cd6177ba2a09a4ef1f8f5aa17224268b6601ba9353bd39d0a77aae54990277ac30a93e860797a846f5ccbf72a3c70c5c05f71bc73812141f1ce38b9c300bf4743842c0a1c4c0bf1cf4e397e4696fee62f67e2417fc7328328ad5e8f72f1db38abc130f509490414dcc0dd5c648e8fa300a7c82555b1bed9cc95d543ccfaf51f9ee29a3e5ce38e5327b8f5cee3d4a8788cb77a4fa084de60167ae629558608bf1eb16fd23904861fd18656daf661bf85377282c84b6b37d9e1b974f8bf1f9e67799b1))
(br 81
(pk 9 26 0x84ff871898767efcff3d5e77a6fce19f591febd2fdcb85f8d0d117d79c32895b854525b17c647ef535bf41e19f2867663556e079e63d7a8e17eb5acf2cafd0a7dce262fa1d8b7290c577055fb3cba07b5c92018d9b9aa334110a2fbce50b71d35bdf1566411727c6485c5bacbdf7a0717e3d3bc82e5c1a1327e6e2fa249bbfc658bae8cc7fad8be0f04dce23bfdbe85dca5b17de6334dc7ad6fe0c81af33fdfc459f3bc5765af21589b92d70282a44f0a6e2ff04bd1d598178770a10f4b6e759d18597f729bc2e075980b9ca31dcf33d4617fd1eafe17028167a29598759ed715d046b2ddae358bc69c2590a90ade4f0dcb85d3e2fdb399e399e67799b10277ab98d642172fbdf14b6149e62cf084cef3fdfce13bc1e3bf970cecce12dc342ffbd047f97f5c8acb1d93)
(pk 8 26 0x20c08bdf7e169359dfc43ce02a088f01f713026c23faf8923ae161a350a213afcbebac52d9c826564c37ae3b655d575bec855151b16b50e644a03ebfaf41f5b397ab68e0733f37f970df5b0d34d98de295a8df874787ef36fcd6b32cbfc21008e7ee2de7cf7130ca09c9e5d1a965660d1fbb2ff27db3aa7a8cda9b23362d6a557860b8ad06be16eff2b8b70dc9b5c1d53ed572e7bcfd0e55a48fe8e35b17fa051a47d7a7ccaa874690b977bc7e6733f5cfd24dfd9a6f46ec9abee184fccc5f47d3eb32a8cdae46ad)))
(pk 9 29 0x12aff3faf51e9b926cf010abcc87eb63d11fdc7f21214072290a6fbd9d3c31ff4a34231847a84bf01c6242a1b98fe1670c7bc1b0ac1b3cdc6637af72d92daf22da8ba624427e07a34080303ab7a05adc015bfaa2a545ba8c1b622bf0296430b2064cd696dbc95d24999c19dbdfc025f91cf5071be4ddc72e82c0a4c398ae0733fd4962fcde786f301e1ca98f7fd38fe9762330da40e37e2aa5af0287319a74fe235ab59d370b8118992244e228137a3c2e3372e5bad41feaad5fe44b08ff0d88a650ed6717ee5c86b54dd7c03ee2cc987faf3e195181e03071cf2e8c9f924d6f718c57045785c66d71181ecc5e431cca1cb67f80c3f812fb82154295249ad1e23d18af6ba340d918ffee2756855dfe9f02b32b402bfca6a317e3d038cff49d7ba355f81ea32bf5b868878a2717ee5dee5b189f8c8a4f507aa56a8f37834ad1d))))))))
(br 160
(br 121
(br 196
(br 164
(pk 5 16 0x1ce4309abf20a94e386c515e2261224528737a8c0f)
(pk 9 29 0x27c73cb1c4aaf8ad9c8a17216b997117389db57c5bc3c8a7ec29160c971662f73a6ad684f2c4e1c45cc87e420d17eb346b685c624f64bb5c26539381b072a1ec5e31222c3c0d42e4b41997e835122a9c721426fd4aa0c1a8e7ea5897b711ea6728cfe617e29bf277e80acf540f97ca42f6f0fc2e0672b8433c617078fe227da89976c8bca9a9445879b70d8a2d91e5e8e06889945205cbc6652c532e2947c3866155fcbdc7114bdbe53eca17bd914352cdbaa4e5c4e0c17998a486832fb9ccb9902baaaa427c72c16ce47d1703c5e8d50ee5c5283068185f69c6632e5c2ec29ec45550d011ef94e329019fb10a5cb8c4884dbf2165b5cf6470bdebc5f951c4578961a3d7818957e6c4f69aad8fc2315ce614114912b3058ae6f886b25f30d150631221e8f32fc61692e37cfc3043cc52ebefee4815467ed99667e1af020ff19964bd23f8afe712cd543da08795daa312a3879f1fcc462313ce5e59621e4bb84440457328c281d71ce2bc52be32a1368df031a71bf5a4df01a8d1a618a5ae4fc5df87e6ba1939b4875d8c4da6f5f13a2b5c85047395c4ed76dfa35a47e38b2c4c8d31708cc579040a8f1125c844ef6ad))
(br 166
(pk 7 15 0x6f7e9fe296ca19e2c6287695b0cf95b23957c526162f675488f6314f6de8f7eacdcbb5ad2a3148ccc22e7eb9592374df8bea14bd5ba428c73d7648214bfc3351e93756c63448ffd1ffca20d499)
(br 206
(pk 8 19 0x17e415132cb86ef1d8818cbb0865ba6385b63cb9ce73d1568c65417e64066143e97eb9456ec866d94d4c901bddf75217f4e2082641a70680cf62bdaa62d84f7020bb2e71859d8998c7648d184cdb28f569efea7e30bf48d02ff17c66b36bb7e7b8ba54829d3d90d1aa70106b785f1996725d2a136a8c3737e88620d49ed8acc23cfd7d989d4687317ea75990ff5c32a37f8de1af54b)
(br 201
(pk 8 32 0x47a9cbe428c732eaa753dd23cf2ba8abb736e2bc7e1747998026dccf4b0b7e199552c19cc4e7edb8b666472730ccc715e61326a418999ec5eb66ba5b6e8f3e661719932a013f35bf711c6266df80f943325c3896de54fe807ea6e94e18205259af18fc7d2fd17b74dfae6fa0c27e318910c878d760d63aa8d6d15e568e218dd4592f12d3e6fe43fb9cab6130c79552309790b843fb335c5cb6049d4689c26957083443cb6fd06f61feea2a6c47e5b33188c41a5bdd30a0c5)
(pk 8 27 0x4e31199842e5562cadd7622ea91ea4429935465be3ffe1866b983e02ebc172736ead2496643dc714dd42a8cc23762aa4e2e5c7f65c65dbe2f0bcd6b14715affba85d4f3140642b1647259be56ac9ee62031670684c84051a19569553ee30b9f9c7153c75cc96e562cc20303775c62f29c4e29a60cdd42a8c929f2b4178d05cad02017f8a93f3fd1af507eb8171991cad01ec909dd47e5d4fe8f7ccff7bec82e8f35e1fe96d10e0c0f4691efe3318ca93e8d4a89fdc26f617c157999f362a524a34d20f3f9edc63da579465c7fee73898e3fe6e58f0be85b42665d841947abb0ccbce388fcab98afa70fd7d29d470e29c3f5f7940af7468bc08d68a7ca72810fcad338a20a9c05bc8735a7eff5b)))))
(br 106
(br 166
(pk 7 33 0xcecae642b34047aa335351616caa90662eb5cb9550ec5b94b6199b6bb55f9a7ca2877d882de65c267a8388b3edbbec2f1ea311f156e32c406c54defc521667c4feb4cb5dfe46a3cd51d6025bfb9eef5338d5e133234928f26e4c32055ab3)
(br 186
(pk 8 25 0xce4b5a7e0b1bc8c653a412298ed1c6c465fc9b4e89e7ce1f77f63c2fcc82cd4390a6f57e668cc1c8baa2bb374a429a328c8ce10c36226519d15d91c0e7e6127dc62332459328c64e38a77536a917a1c9c7f3781fde9c272b407e1468a75c2cb84a58541766fb3504c1f03f8c75f968a2f7b9c23df45eed23d75e07a379456a4816e14176d2f772b8e7ce513a7c0f6ce237bc5e6f27e295d823d6935d2e503f5c9f01dcac61c0806009faa4dfad08c271e2f438e29f7f8ad5393a0345b50e7f9bd363271918ad3783b5c56fbc8e67)
(pk 9 26 0x8322d39975f94eff29f949b19a94a8e307620396f1e29c469aa18864eafcf40d37ee1299d79fe3fcde67067e1038f45e8d07c6f1ce9cea7063fc53429b5d4cce619471bcae7419cb6b566d94f8cc03e92719c5247b8ea9418a557615d4d46e481d881f548fd15fe471308d4eb319fdce57ba3db55a1874ac4924ff28c8c1a65c85469bc7f99dbad92b5ee17218f8dac43f7f894cb84b06f7692b73415b5e219ea7c168d22f2959253ee36fc962903a359a2f11d38d7b9759c6fa65ca44c1ef2e142398219b303c239a8462b4f9bd9bee02d8892ad548bd14e3f759ed1790f63e2e046238e566f03d38526557214d443951c51e073622e2c4ac9fe8f54a741cebf2a667310ab403ee451bdfe5699c51623265d5253ac9af4ebdc4ce38067a30bfc1a2f05f64626610f15ab4e27dc02670cf0653898d784f9747baf1af038bdb23d4a84d35477f)))
(pk 8 25 0x145fcff1bc0e824903c2a83668dff7817fa22ec9bd644162caab650f3fcbe8e2f94acc7fe524c1f45192beb33201fee0b0b8df451bea58917de7f3de8518948839a20fa8aba0807a0e96690a7f518bfdb91ffa20a7c8966a8c5f96d85462c7912cd519ba0ec4cba93d77e15248b60f57e0e726293089820d4b14705f07a09c709b12496ef780863ed2123beccd14bef4a8bf4854f999f511d4856dc89697ebd596552496e17379bb1eafd2661e5c71e3cc23390a5b81eba9fd9a6f1923d1c5ff2807c59bd525b7e6648c8a42a930aed9c3ad1e938724975a2fb8630e0f0d4d6ee5dfbfc61b3a718acc5f5b614ccad)))
(br 167
(br 121
(br 166
(pk 8 23 0x556a8a3d6aa70b914ab56afbdc66727faa4568361c8fc58d31e64590b0fce9f169d21b5780b64a32dd5c5b0d621feb3ca598a3ab5690fb2a9058822ea1e6eb6629a716185cb972ff29caff02f0e1a55d46021727628cdcac4336d4f61362cff51f1cc462ad57ee56932c32acc4178a3251d99c8d6c3bfc515956aae2cf2a1430f1dc28f451847b8ad52caeb26d6c631fba5ad13f354c8f7e78b0e7ee352d4cc59a318ec9b2a3d272e45b3e528dfe21b4b16870982c8f62ad20da45b62e519bdd561fab5373d1cc8f19a8ff4450d28d45f66199f5)
(br 196
(pk 8 41 0xd906246ac259d66da65d1ac590b16d42fea6fccb5ab69187970c2453f4295e6c806cc8265f2c3b05573c3469925e27698facd1041e0be289c8613d9aeaf634c532f448a2638f95662bd4b40a70c430b6fc4e018d229c4264232b68f2fb6b43f59ec8bc574797d5a156ff1a9e1809f362cf63ff29928d0bc82c30299741b484e1c72f52d95d43fb56ca46957176d5cb49b2ad21f1646cdccbad95656bd85f56f284e6a5a8fe87d6a35c6e16fd8b324cfad9c63a0fa7865525b5da5aed52850fccbf1c5eb32c814f62ab7c82138aea63d2dbf366b6434d6b2ce5c5a3e9667335512a991530fcc9985a98d5c852c16bc529eccf6276bb71d1e5d21a8a8cc599316668d03da4271306714660dcb8559bfa17cc4d6a08cc3d0d55a8c5f5)
(pk 9 31 0x7ad2cd33ea29f3a900da885dd2d51584ad193f19ae5f7443d5d228c95a2f6eebb2faeb1859a8a8f5a998f20ce2b7d1f40d1ed842fccaafea6b4c28f19208c7511e5b2d768facdc583da9691e5eaf7199a8c25ac52b61c05e1e28f58bb2cd26b52a32b546ea056f1858df736cce427c5da55445e41349992a65d5d88ffb27e5f47b16691ff74b37bb1678687027b1bead32e6e95b2acb6ca8e6a0d5b03287fb02ff146b63f612b47a55199f3712d7664b7e056bacc638115cbea75a8bd1f58b3fd752d4c85c8bea42f28a95b11aa3c737d3a554396081ed2182d9cfea721394df726219ab6d713a1a35f63255569f8aa7a43af8f2184f733676a16759c50727e4bb5c4e5f72b0a88f2ba92d5231d6ab3331efd4170ffec3f13b5cb23cb350a4b2b47a5b0d10a8f2b5ff5619fd)))
(br 166
(br 81
(pk 7 22 0x3f3d2ae3d8a6cd987e8245c5915be31a30f5668903406d45b4551d5e5a96c9bd906a8d45abd7c416d2fcd9313cccc7996c6ffbdca0e6dd7a31d98afb0afbd46ab17ecd324b6668382e64b0a9c415382b961c61f50a741ab899ad59af487e57f86fc5fd082be7f1bf7a2ca156afd54a884c02ab7abedb75ab16418a37f2cb54518ea2ff3f45fb3466c5b6e420ff28f75f99)
(br 113
(pk 6 17 0x45bd324c9174912d521cb0c81e87d9cb635ab40bf79a4f56a1929dfad921ab87bae332afb3834ad6265866f7d423e057467f7)
(br 105
(pk 8 23 0x2b6acff2cd8b971e9e6c59c718bdf526115f440b6f957629d8bde56e6a2ac966e18f62e20f3566c5e917ad699693df14d69eaaedf74e2fc7ad9c638bfba5572e87ab29db5743346d70b8f7a9f74b28f419bda972852cc851bfa40fc21e747d49b085a1e65cb9858b7ab5ed443357a147b570ff2faae9d147fda8cc64a98bf1ecf40e1eb482cc2339aaef35c902a0c879428794e7207d4a6edf9925932f5bd2a8b38f5cb8ccbda302d5ab3187756bfa3d8ad3fc0b3dd6864b7571fe30aa4877fa2f295a1ed5c66bd42f578b38adfde399a0e308b88b4e22bdf94ad7bd43d8b357a6f205f13448729cce68c41c39abb318329fd48a6699216ace5d26690bf6512c9e82ba9fdbd7f)
(pk 8 22 0x4fb94594b50b0bbf4fd56b9457ae8bbf60397454077285dfa862d95ab234b9452155239569e886f6692b01473a42bec91ffa31331b22d2fcbd871041c4319d0e5b85c16dd7bae84dc52da0b9706912a917ef73fed46faa4be15b171cb20b7996a647bc519f505fc7d05f2f08abe6a887ba485ab1e6bd26f165a8e7c270adb7e4575e2fb0b2c27d8b4f0b910566e197a0e31f718a29af52f30fcbf3d187d46ea0b357b0e3f81d660517efd7da0c835f8f54162d8bb6dd52fb21b34c9c2ff6afa7))))
(br 157
(pk 6 19 0x154df18e64092d9add1ead456998b3a3d4659fe61557555c66cd324bd5e5d14e656a332996a5fb97)
(pk 9 42 0x693495a950bfd9a47bc2fa7ee2947a987fb7728c2fb8307fa7823958b5b5d4026536afc2c61f50174ee0bdc2d4aa3c0a2ff688601d27daea32fe56b7e053ef6e6845fba31f409ada2e2ecbd1845ea1e93eb579fbd45fce93a0285288fdcacd2b40a8f4ab484e26f57bcd451d68a642b5792db717aa58b55c8d58b951eff0a9abbec1a6162ece5f74670ba2b6e7eba87f8b26b1e2f0b35b3f66998f242bd4f47f838c70453f42bdef5576908569322175ad9536e5e246b4fdd821faa8ce671df0ca99a8a630e0cf7ab95372e713bafb51de9521e6e3d1e5d6c327918e6b46fdee68c2e5ce3c525a0e2c2760a6ed5e5b14d1abf372eb048a59c094515f68f37caacd1674d4793d154cc7bb4812fc38b60e079a261bd167f510eafd8bb1e56c65ee3d2fc61b50629bd38cc5fbddf9b5d82cd69d1f87e6b7b2eb3409475703d983f9d1e868663f94514b632df144cf28cc7f72c392c081daead1be175ca0557877fd5945c729e1cfe822d8ced6984fb698a4b7b81c5e8f438b7356ebf33593a2e2dfbd9a34a1d18da5f95a2f41acd1f575029ad36338c747999156e30fa9ea2606a09f6ffd9))))
(br 174
(br 121
(br 55
(pk 9 26 0x19eab874bb57e9d2ab6e9629b64870265dfa1d3146a75ad2287068f2fd539fe953daadbc63ae2db09b2062a9f882ab8f59eb4c93536bb5d65680d6aa97ea1c7930b6e29a3e92cff2a99088ffa725e2cb9b64618716762d1f4cc20b1f517859c43db8af7e8df1a9eddfaabb4a58fe54d56fd69afcafe3c8dd6715a0a0abecbfae7b72a6d6714da40a8f626e8c11fc25d9194305ead2dd15ecb8c4827b270fea980c174114d568d9d0af20814533db9430487c26e8cb4a8bec8965796559a3454f4860a3cd7a12d5fa088b96ac5bacf7aec8878c0659a1c346d4aacf75fa0330bd4661d46d58d917365ca0cc44acbd296657f1f4e1534b7e81007f4323ad920b0f43b843792c16d6e9c3ea8f074343fd5dbd5c256762c1a42da786410de52c8f7b2f9b0b26bc167b32ee16cb8c84a9b113)
(br 62
(pk 8 27 0xd013fd66332b67dc655d0c63ce71d28be5717f54625a41d31021c72c4e318315ad6910633e5fb9d3accb50976ac59682088cac5c62638f0baf361be339b70b7e2dcf992c5a3e61010300a486286837b03883466dadf3648b4cd80ccb7b08e1e9d64947dae271705cea18689976c8c2cd8445c0467f67d80e2c5e65a9c1aabb16953d84cc4831e538081a2e33d9c02ff3f1363889dce9d6bed2738c2cd868bd894a6f512fd5833629b0beb924388138cebd87b7ee17b295a5aa02a73da892488f6fff5)
(pk 9 33 0xda2e692bcff17d5a699f571718839f0eb17e885af02ec4a772861fb95c683538137e1c50efd15e2f1f1c2669f47d1ef61319e2fee47bdc2e7b4105c957b2b4031f249c8f23a9a69cbe41a0875fdb31ce8492d93868d59a3e69108af1d4067e01e79bc27f547d3a71c074a2ee308f39c87ed3a9f15ef51732e7e5b37869365e7f8867fb2d5f8af21317b0bff4a73888d7b837090b1661fb32e4b378f2a20b18eb9ab8b7e8fa7457a9c03b37e9fe6518a94ae21ab46247e957c0fd0d8a9f749b1ec5d4a331d0945680d0c5e7f90816be8d179a5179dfab8a7d060e8bdebfa0bc7d4e04624dd2a08c44f5c4452cd847cad2ed35efd2090c926f1139d2a1117f711fce7a15ecb9373e4d875ee17194e9bc6fa769529361a06d590904ae3c220b2e7fb13685decdd37bd58b6fc3a65c16a7023129ff56ad943b89378f6c25399857ad9fee12979c825e1305)))
(br 166
(br 81
(pk 9 31 0x38545ae550157905d7a9764054e1679d57073ed0afd2d4c7438ebe8992ab1f6ebd56e655cd726ccfc5baf7123a2fac2678146954d95b6abc7d91b25fa3afa255d44c8f7e2ea42facfad562def324b7316f8e159428a2cf5935d526f8398e87bd00bf49bcf438cb65ea18eaaa261058994e417eb7ed97bcbe933fb692417e14688262d65e98a355abed1a6b1676acf8dfdebda1ce5bc6ded57aa92d9bed5e87074df3cdbc82130d37e53eb8cb5a175297a266f01b318b625eadc3adbf59bfc62fd324a92bd1a3fdbcd941104c77245e8af439937337aac74fb39c5cff37d390bb159dfd735586acc416c8995837ccde96c7e873cd363382c85ced5eb997b563788f6425317737e8b38ce2bd4ea51180aac7479868b7739adbf0bed3644cd90ea08297337ebec3b84056f203e78c867d5f42e6b19e57a8ffad1a9b0dead4b98abcb62fa18e410767aa8323a0a3fae78b15755e3f898e5bd7f9ef3ccaa615abd4267f9e183bb69cbd5ccfffd1849b4162ecc798754e0246729faab4411deb24a3560d1e6a53d96e338635235e31f65b7bd013fc33ca6d3fc1451bdfd3871618e7fd3946ad66dec3)
(br 106
(pk 8 30 0x14fc205a5d8124cbb2f23d173843e6fe4ef5bf5e3921e70dc917d65b0f7bd08337a878f81793411bf02d903bedef3790bd4d6fd1e905fc218b8282e0bb98f154cb208b86803ef6fdea65cdea8862f4c8b92e19e12d9256417d73367bf54def519069051f850c97beab700865644ccb1c54e054f964ea55d99ba375bea962f84e1326b46b0f2d9f665de8caaed706a3cb0403664fea904d7360ccfb9cca703b5c7a2b0e9bdc804dbb6a193e2e62fde7a829bc1a4f898841abd5b98b320ba0f1cbac02ddc3dea6b25dae136d1285c6f28cfbaf5913e2e025bc3b11f684bde5559bf326f0699cd27dd59573f62db731249bc651ef7ab46fa1ce555f70673f5d5526f144faf32ff)
(br 120
(pk 4 10 0x619797eb0cfd07118f4defb02da01d7)
(br 102
(pk 6 20 0xbb155ce6f40473063155bd72bec86a2afd267f01e10defd62b047f1d65eea8deff18a081e9c1a13)
(br 96
(pk 8 24 0x310c91735d88ab4a1cef49fd539cd562322ce1cdbefbcd75f38601c2b92017f8bdd27fefd05d8082cfd067fb756ae39be1d2969dc2431558bde84e74918bde3d73b55ba831ce1dd74fad5ef424305a0843ae93013fdc2d6da7f06255b967d576fe23bd7bc6595b943afd3af1fc2cb73e8d118e3cfb6fbc0bc2de812f4bd07c5997c23483514ede32c5bf8adfedf4cb1590ca70b7e887857ef57f4a1fb44a76f690e88ca5d929cc20f7a388b9576d2135988ad1ac3c2ee11febf8f2e60b20e95ef23c750586209cec5a485b46f7f0d39c86a215a0b5a614980ea204466bb3)
(pk 9 26 0x8cbe62d4a4284f4925bacf2337c43d2edbaba9243a1351f54f9eb6a54feb94ab9263c97669422e52b79bf51288bbecd6f505dfbb70b426dd3d78ffca649f0173b6a342e6b728c9bcca5ea952617213f5a47b53e8ea169fa3b567a924236b19f787a6bb304c6ba12a9a985dcaa91e6c3bd6ce62d570b98bbd37838270e5cdafc26dd7325c4a8f97cd7b4faab692b08537f384db3b85fd7a0fa582cf4d81e889f7f2f44d1f19fd03ae73d7a1c0e16de87370b6996574f8ebcde1d0e62b92fae5515a190e5efd8c9fb5610b7b4552166f794de4faa81074562351214defd075faa2429bf8e3d218b22b6d07c0865d70bfbc3232c8c2f7b4a01379fbc28721ab8aad4a0a479bcb68d4aa6f8f57355d8b0ded7bd18e856939c8ecd886b235a984fe4ba3d52a29f3f4cb9443a4cf6f8b73a8fc8d61c87072e62337c6ffd37446fbbd3ec4d446de3587046ab596b0391abcd52c409b24ded69ab8b497f8a26f62708b8dfce0f91f0704f7e6ac98c5091e6f7f8debe18d5fde056d41))))))
(br 89
(pk 0 0 0x0)
(br 171
(br 106
(pk 8 27 0x667d8c8530e937f6d5ec2e49b1fd98e56c7915d945547dc6a8530fdd137f7bf1beff2586bbd4d92cff5cd668d5bbfa1f9e8c23369871267b1e54955263c9befd6e8535b1947d5c9d2a869c8cd161ed205418c2a92cb8ff6ba9f67a10bf736075c9f736238d4bd5b1e423ab944f73f930c864cff4dbba5e8f46554548e95b1e37c34720ebf467c7069551e3d11bf806ff258337d9fe061f5a0ccc265c741a4da4a9855ef71e81496dd72a5463acc7946a1d2da3d6732736f1bccbdf88c1ab9984aa1e7ed363f728cdba4bf5)
(pk 9 37 0x6bc853cdea9b6dc42ade8d5d8465319c0a33bd219c30cf2a78601aba4c7ffe8538372a3c2e47eaf16bfa330b94b46cc16606f42e29d17baae312233235e21d99ffa40231b33d02fb568b49feb32d8116ed63d6bc03576b88c0a2985c86f79f085f7a542e4349a7508299ac29d5e75a7820e2c4d72169f7bdc671688da51071a0457b7402f79252a1643274f42e1682d9347ed00b9f5f3868f894868f4aaae1fe585deeafdc13fc974ebf9ca6596c664df298cf8ab2aa555cfd8f7a8e831d3e877ad155d1e5b21deaff6f0468d05811bf217185b45574388c9396516f2189f03fa1d07a8768f3690d418272506b8d88064cdf8adacd2ff23d5a53bde9f2974a0c9f568064dfa2b47442864fce92ca77bdac42c4d21a6fd72d4a5a2d7b32cdfbee7f0fc7bc626409c77f6927dbd9e67bfd2b4403872b49bb31c76937ef6e6b5002dfbd3fd736dcf0d1a8c4a69559ad7f402d2b543b960cdbaa4df378c75ad5c237ea59fbba0d0ff4573068e8de938f61b9))
(pk 9 31 0x3d45d8d1418643303bad733c305c2c623ac497cc03df9eacb936aa7ac6a0d16466ae53a0d73b329dead23099ca864f5a28d78c233c846ab9c22edbb0f6fcff25b741d9bd736edd1ea551ab4a14bad378b08c0333ef0a9a7c96e395a0eb154b5da66dba7f9089f947c303b52cb8c8f487d3e1d5c329bdb9feda014d938271d38f573fc65b29182e1a6dc66b26dd0a4de2cd958b2f1ef02e519cf74fc27016d05f745e4b870053ff7887b0f1575ca73310e935dad3e275d472336b4f992c1ac47afc59cad20b55d8b2590a038ea8cda3c19b11788cbdf78348517dc592d6421589976b41a615d442939c88d8bb35b0867b8c9181c331d59b8c1746ad6c7c13f79ad19bd506136ca5b019fb7417e5358322efff66fb162dc2e61b170e4e90b4886fe10a1acb8c4eda3fedcd2d7aaec035d7d461b5c4e710756e8f18e3d099066c0a93d903aaaf794e003f527d94a9f0c3fa96ddef6ce3a1fb6e6485fb05f0f3ec855a0afed3afe087966f7e65a59577f82b7f87008fff5da7a90d49c2e56b54ff233efdcce4385c1a2f59af51e0ba73367163d209bedefd)))))
(br 166
(pk 0 0 0x0)
(br 202
(br 83
(pk 8 32 0x1bfd41a9a93554992d9bb6a4d7f4cf1dab6c9ba51bfc6134c9b7b0dead452620b076adce6461298dbb798a3e8c7325cb8608a69a81935cff50989a8c207debdc84c959993114ec852f333ea4aac58ff0cbf3f5a22fad8ff42b6c874d42a97e73a098453082673515587404852af8907ef5caa928a8db29f14c07745fb3324c99f7326add5b3cc1ac5ece28810537f90f4ab35cd7a5f2ce6b4e00c3bd8fe1a30f096abd215460fce9ebce1362c3ad93cfec617ab95b76bb0c135bf546a237d4935cf7d8741f20b64ab63361fe29cf7a8bf54945746db79a9af45f553d8353562c3a870d83649c82a267d5ae9b54ae60dbecb6d53cd8b43ad4304cc3dbfe3d43c6d8ff7b0eb655a2f)
(pk 9 28 0x62ab51192786599c703ab7f8ff8f8cf2d5fff2bd03a8fa8cf4d95a62cda2d653fbc87c59441b7b3d75d80607548bd1e6b62f64ab7a80cf69b0ba3e2f038f58b35fe8b547bfd66ab326bb195b28ccf9b4f9ad3ad92f81c64c217412ac29cf195e8bcad54a3cb63a3fce5fd465b25b59b9d7a648bd1ec5918f9f5333cd454a32bd17e9366b490a430c14dc2e339bd3a5b9472d667ebd884f6adce132b5b2419a806170676b973858fab350eb99a6cd3e01d48652ca52f19b573cc4c9bad8939a80df6a2871d58b1196e1822f1eb5c1b3154bd90eda9b31568162c15d4a85fdc53b15eb6544b603519e632173da085bfb8669c15e0f69b74236e65ecd94ddce956a95ae5df6f76eaa4b663aec6f411193f8b17bfc3251018a5f20b09fa8bf0b860b545e3d3106d6a661962c965f0bb8efcc6679b3c46aff034d8387ab57b9ec2e874abecf5cf19aa4ad2d81c5e3adb))
(br 151
(pk 7 22 0x32c27ea7ab5827eb4bb26619d5af5facd7d8965e7cd44ab259970bdae796a25cd4cb839ecd90d73696b61881c5e65d375ae7935425ba901c9b4b0376a613585ccb96cf6e425e7aade65a96bebee1052c4bfccf9a6e035e9ecf317e2c2da5ab42333cf5f7b52d8bcad03b16ff)
(br 157
(pk 4 8 0xff33cd32bd1ea343af951ab)
(br 127
(pk 5 18 0x320b62f7599ecfcde3dec8ae14bfd7a1fcd47b725f3cc2e65c4607)
(br 121
(pk 8 29 0x5585dcf198cd5b33d8471d5348b82f0d4cf627e51f50fcc97c430d188caead76153d4af2f0af2e92c9f59a1fb8a2437b9fab47ad16dd8b259bc7dcdd3e72fbda886c33de3e1cd43c5e151769ca284ad7f8c456e9d93ef5585bf6ea8c2e425117fa8ccde4dd2b5617993de0cd58f87ee443c616751198cb5ecc6d17d90c2a1e7f36390db2c0e79e2b8090f496a3fc2d88db9e2f6a86884b50d5fa51c64300d9a8dca952b4fc3fd937966647fbdfd45b15e5ef6511f0c03cb92cb045f95a5b1853733167069f9fe5f54c3f13)
(pk 8 30 0x2dca3efda62051ab33147cf3194350c17b97c42a16bb2d26ab8342d70694861740e90e1d2997a5b5c1499293536e33a7c84fdbe8c74b5c870635dbfc653e467817670d069f06b787e05c69dfebd05e7a6af519aa4b6321f8baffda5f4d8f423cb4f83674f5538e95a317b96d522f08c74fb076ada5b4a98e55b31023edca3acd6d4ab483ac45bd941886cb95bc714e3d4d948985ea33a014995e7db49ee04c4d33e7be14a92bdd4c67067a3cbc27e179842f32d94dfa8670c8366fa233070a4c232568bd75aa43fd97f9a54e237aa5b16f628798497aa0733fdca175ee7a7404665b54a7c02dfb8f540dd98f3ba80d213fc894f8ccfc420d59b4ea8a57f908769c62867988646065496d3af756c58c944bc3d80adb7e7bf3d52b552cd4da2365cad6cb9))))))))))))
(br 165
(br 146
(br 180
(br 140
(pk 9 30 0x2e28b0b9c8b3e3881d8974e4aa5acdc5bcd558572d4c4761bec5b45c622b4437e7f65140bcdd7c15ab031fdce1d71c96a31dbe4de66a3a733e49cf92147d6d0a86744bc17b55fce424282adf3909f68de7637f65b616d531f00f55e389cb65124925d3e0757e5522484a9171bbe7de303562388ec57052062f1c42e2acf49b7e5d4dc43e6ccd3e43d2bc714730b9c0e6f55b763b7d810c49fe336dbe73a732480fb81d47589b6154eb39705b88e4e2d9708704ebce5501210350af53260fb974172a9c939bdcc34dc921d0b17ac73c01fc8bf30dbafb0abdc9edeab499f2779647d15b2a94da4cba72496fd37017d9bed69126ed92143ae3a6d56dd91c5e4936c4ecb71e99b237914da8b9cc436f9c04de5e2ada93c39b527a128bfa3e17c2cee941bf9fbd65b6477878148ab165cd8e23ff19cf4a3fae9c927de3edfd6a39e37bc2eab13804bc3ac7fe0912f9044f18742ad95149dee58fe5fa3e4f1d9f9c6f96bb116ca88fc42a23325b759aa52c8e8af37de16980db8a28cd6db64441f1f8af70fd8aedf9fc6233110196dd4db7157bc9236ced2602511781d26dd7dcf99737055cd1fa8859fd8502c0ca2b288a2fb85e8b13)
(br 105
(br 101
(pk 4 9 0x17ffd6a3b8566a503b9d57)
(br 139
(pk 5 12 0xb3727ae240f9bf59da4333d16291ec94476d70974ca239580fce2f)
(br 167
(pk 8 28 0x1beb37e67e2b8dfda5554925c7c73d7987fe648e2f703524b8cf656988bdc2f92fa3915f66fcd0a41f76e6eda837dbadbad5b4fc9bb685ce270ac12b5a6fff1c920fbec57be1861b4dac7d039ff23e9f685bd2f8bcffef1beff81c7e6f40f6a5e89b6e6d569b4bda73617bf36af796083e132b5a62f30c756e35702d7a4fd987e4f81dcb0af7bdcb3e326e7130af6fe25828ace37ba7c0e55dda87d1f47bc2fad3757d78c76dda4df07c0efbbd0ebda4936b4ab4d29be9966ff8fe7e2bf938c4f34cd6b4d366ef)
(br 96
(pk 8 25 0x599a7ff624563ded245a6ffe687e37937bffb6f6aec531fb7406b3699b5a45342a4eac7f14ebf0ffa98ebeb887e5e66a9473eb9c4418e2256ab3b4c5edbbdee335b9e7bf9cbd290ffa9fd8e8b3cd0705631dfffb129f7b42d22cde496986a0ace17f62f5eb75abdaf3fe627fd095a2b24b8cffe91122da631b332816699b6f73485666f57e6bf8e3fbde66becfc4ee2546dd17d5c1788d594a4338ebe2b14c5ef7b8cdc49735a4dea303b0c14c5e4b598ada50a0177a299be2f59d5b4888f4939a558e81cdea3b50fffdba99fcd306e39d7d8971894deb530d57e1)
(pk 9 34 0xe39bffb159d2d466f3af5d71a7c06d34dc75f7a56925ce02cdffb25b4c71da130a6fb5184c922b3e63afabb7b37e684a2be3e99a66f1cf4fbae22f7377150f0e3dade88bed262925d5ce32f7699ba5f655cdc7a0fee906e310dff846de3b9dc21efda3d07c96d21685bebc0b2489cde2be1a8e383792c115b4896f734dec33eebf175a4aad3159609bc924b4dc57986fb6bc4b6e9d78384301e0c5645d9af386e115fecf755975c7b49261aaeae22557e2bcca36ab5f67b57157e2bd9e3884da60726f7a71c0ebdf7b9cfbe3311d334abffb9cef4dc0eb555c85197a98169f6d57ee48bad7bddc6c3db76e9bc9632fc805e6925577a6df92d559cb5251e1baf259b7858bb26cc73e4bd1d6bcef7fd265e691feac656d212c48fe5f0e8cda6db563ed0ae39790ecdd0d45f618165e6f09fe40d4651734fbcdae762e3a5)))))
(br 98
(br 115
(pk 8 28 0x6c8cc155188966a33f55d9cec3f636d2c5359b6dc63f71c76931b618e7e9e3870d4fba305414533ed2ce7d05415fbd317a638c44ed90a8ffec538f8e789f46fadb4f9ece19ca2ca26d9ed7ade3824e6f0a82b05fce583e2981486458ece4ca1ce638f4858f8ca6f3ec563ce707c8b19816e4566f7f1b6d93f8af47d14d448b618cb38661229fa3e2bfa2437f3643e7fccbf64b5aa8dc7250a5fb30c0a6fb8e151b796622fd7a8ff93922f742b1393cebdf60f9c90c70e94fe2f4e7d310f4e3ded890152c5f80acb6f0168c0b3b1bdc83e511b7467f7130d45894f8f3ecde4bce39459ef34fbab39ce71da2b8c1f21cfb84f6c3c710aed2a44e1fafacd2c495ad48fc56d1d8bf47)
(pk 9 33 0x8a0e9f7455247dde3f4f455a8892c151147beef41547f90383a8617ad66e0f8db72c5ff0f903d1626db4cec6dd58f6e11d83effaac3a32a14530869ede18e3db6c06fb17bdc3abd7ff64725781d620f8af39cd03fc3d4406d371d7a3a2967b65f21687bee9b07c8447e5bec75213e4ca0f92cc35593f66c4073eecdffe48c5bc4bb50f4a3f2d903b8df629d5c5f4dc536cb8cba2b3783e760ea86ff85a7d92b841f5a8ecc33ed2da618f1ee4152f83b560fb3ccc2cc5ae13d05a76976dd5a8ac15f9724f9e33ffa68efe12a2c017f2d9fb056feb33ab11f2c6aeb5364bf178ae7cc3fd136dee7cc5415e3b4dff1f3311f2e3d10b5eb656a6d8bf34920e6f5c232b8e8f07d89b670c7fafda6ff8543fe31b6864a7c85484e4769e7195e056f45e0f9be5f453fb8d5f8a46df0b6e14994856a0b2e92c66ffb4c779c7227978af55db26f3f9b61573a6ecf1397c76f75ac983b55909742ae4b1261afaf5c6f9249122f138e53f684317f6a4eac1d6da883e2b10b0d9ed903b9cdef9194b3e3278db3689c56ab37b8d7c57213b09ee09b79625d997a86669942f03391db1a5))
(br 182
(pk 9 33 0x6f7f02c4ecf14853448b37a95c126e5752d2188b3cbcbf8862a5d15916a569bfef7b93de0ff631e39b3268fa71fc8f9e73e5fdef6af2c110ca6a51f265d251e3a3e85a074204fc25995e8a95a6493b189fca2df56117baa214eac711deec7dec954856ed66f63d9ca6e8faf912a940bf6fa7b4caa1525aa6ac8924a0dba272134f8d9e3a138ec31225377278e5d9f417628c7b96ce2f81dba6f17e3d704bbc215a167122ca2866ce79c2cf2f7dee327a3d443a18afbdead37a95f245fd91e966edcef92581c3a4de7a100c44f9a2a5039bc8b3286de8b64c7038968f432fdb76f7ffc270557c3103aa57d5a2fb97e1925c6521db8e5677128f115e916a2116fab2f5f645a8b76f62aa2bfe9b89dc701b77a7b462e371ca26dbd49916291530c7631b369906f63e74ffc6f8e59fffa537483ffd584362d2a5194e23d8e806576d82a37d478c0e2b97492934f916bd3d899c63f84ecc768f4da3e9adf787fb73fed3f207473697c77b12f)
(br 113
(pk 2 2 0xec9e47)
(br 96
(pk 7 29 0x63f6dd6692effb4d666194a56df9753eab85a29b648e9322d1e2f37b76568432e99a7feac5db5709627edfc7ff7dd14965598cd6cc1a2ca5e494685c62b24b9d7c63ef13df6f623ca2ad7fd4a471eee90a98229aac6fddb64a56d8fda6e7313b69)
(pk 9 34 0x1a57a5693fc602ef4a27bf64d912a8f1927edbb498ec2d05694cd91db245a79b24db781c1642db1edd4dad3fb75f63a3febd0b4dedf8945736290293c4edd9368b36c751755a44927344598d28b2917ee71a7d1768cb3101bfe9f2b47a71a7e89f684cb6d9166f49974624f367dfba979c382db830b48ee752d9aad0c15dcfbdcb255c57355af99f148c6f45783e2b308764bfb9852c9794322c70cc79dfdbf077364e27c76062ae7c9ecf089cf4774c506fed9559b67673de8755a4da183b5f59e4321e4fefc8b076ad70af47597ac231f7da316e9c43b09e6cc28ff044f8ae15569857af71de8e4d8e97adb129cfc2ab47f2c9f9317bee23aae4b6d41854446187506cb708a59f36c44e84474f90af574c2a55e458ae472e8bf49857ba5e7b908ee9461ee17f4f8563a14a7a4c43da5ea2cc2ae8ef8c4d87616b55e875b0f2d6ac83477f7259e2f075b171cdcf9075f221e76221edf9cf3e17e8f3b6e25e9c4ba45a4e8cdd3de96ccab1d93e4d9db85261d8b48556ad148b76a13f24cb8f9f6c251a551ffc3b144c4ed60987ee26117eb51fef5b2310af9b4f02ffe8faab7db8208cda1498e249aaeba70938163a66f183b46a517fbc3b495f)))))))
(br 140
(br 174
(pk 8 28 0x12be4abadd36d90352805cf87a17e7031152896b8ca5cf0b3b97f26c8343964188c96229b16752ac1063b5515d4b714d7321466f7b3d5654cd9572aeddb206a51d3645b91a6d57a618fc9bc0ee247aa5215f61a00fdb6ed919b892c11d93cfc1ffbc4a5bb76e71137a887e1d37daa6db221a56ddba096ae03f23fbed57c4a4ef56a1d55938881646a27f1f8ae4fb92797588cfe1a39e316ee0a95b27fdc462de3888512ab71fa1719fc4272c43acded9cf09c9b9f0115d4a2bc9edf8ffe41d3f8b8c4e784033b249b3a608da79ea222529f816c40493ee5fda00bf7fd8ea8b74fe55c1655f9d8be473af68edc27b1b513c3476264dad5964f32485441aab1da3e3f47)
(br 108
(pk 8 32 0xb73f3e48250370b9007aa44eb6d4031cc73938ef6a547e60644a556c59c76e1178c490b55e207d3fade55238b3c890ba60889bf6a959b6585b20ea4765e52a27324176b3e00fd822541939af8a2a51db0a54b7ed4b23880627d504b3eb64b912956593ebe1d8e6e37cc7db39848fdd60df9f8f5592df9992d6b67038bd9ee30196c66daaa4dfd85431c9f7f0cf68665b2f5280812f1d454a9b14b7c2e7ff90bf345b6f335b5574da59f7b38fe33a90bd4a4b71b34abb36e7aa0a911b6e6761788aa45203131be8e02c8e0fcbbbcfb23b6b5d874466fb3d567d8bdc66775)
(br 160
(pk 5 16 0xfe1314b853e5ff7216b82676a50bb2def7c8b702e3)
(pk 9 37 0xcf3f51cf5d6df6e90b92e8b73734cccdb01a6db34adf857295fd2a4e76a4ddee5e36e8dc239ba823b4dfdf6ab179087456e4972d5b601d1369996d37522eb6fc85be9ba6d564426e9e06daa6c7e7db789f261fca8e50855fc5eab148cf54cf179bfd301ad5374da25ae2d6942ae16b93c4e72a9b1f8b89d606c187f2a2e2f7da0737b549ba78adce156b939ce6992e2b2f25d0bb0f4abf8ff7315dae6b913b0dfbfb973b764717aadb4b2930fee489215d14b6a2351aae6ed7106e5ce4e67aa45d878ec08b9af49b85c77a6dd22ec06a5263942334d8fe7c2711b680c27a50a80512d5113ffbc28b93f8375a9f2abc5e9b89d9e9b19aeb01985a96133c3ad73de22072c6d016dc5706cdc2a9f21f947c92017063b1781d266d8cc56f9213fe78453c2a9f077ee92f7898261beb5c56592713113aa7209d1aadbb0b8edb4fdf9889d3199af75827361dfc9be11227373fa578c34c8fb9bc0466edb52d5865aae83a666b75c2e26f6a5f56f24e6d69f36bb325856ceba954926f8a4448c4bbfa54c29f47d6e16c0b9b8ae4e69d6d7b57c93727658ff3e2316bc3ef0ab8d1f61e4930aeaf75f))))
(br 160
(pk 9 33 0x189f7b813f1147a6cf7999248f23e6ca33e8f70477b5c61fb0b742d7ca3eba93e46e3dcdc489e9bab89f7cdcd966f2501c1127f451f36233181823fba310c079a00cc2a951aaed9bf66f08d2c45c75299a0ef91d8101c051d887517ebadba2337d4a37cab7e9f36fbdf25e7cd989e0222a5038c345b24b54b2c92f73ec8c5e031309b0119a3ec4a5962f22c3fb355d1ef609bdce23f84cae7be9944b30f553f66618f6f26b57d3a9ece2f919cf460a9bca5c48a296aae39668e14eca4fa6cf989f3429288ed7c8edfacc1c19769f37dad9665e3ec5fced75d74c71d46934193c8ebe2f2ad5c6f08d9aabe9819b4062fadc7ab40fd1f2f896aa584739fe6c4decd32536bab973e647cfe442aa5698c5528f036d170119677baa5842ee0a6d89edc74f88b65324238301806fe2769b7eb7)
(br 172
(br 174
(pk 8 23 0x559f0c277bed016dd62256c984df210fe6356f973a4dc3b4cc27ee867b4e259b6d9ccfb1395c328986618e4b98ed375f223fb55dbdeb512d287c8b9ebfe7cda4b6fb14cbdd9138ed06132aa39f6dabe88610d1d9e2386b7636ebeb684c3bf6c526a5035ff4f17d2b81767fd82e8eddcb19cd9ff2cd1d6acf4984c4ab9d187f6227195b4257b1dbdef9279468ea50695426fbab8df109ecdeff8944e0707dcee1da7386385895b5c75ae7eb4fbe2472f99c30065b71f5ba5ff2aec2a319918cfdbb74988514bb6ad7ad771f746efd97a33233abe4230eeafbb36eff9bac2d9459cdf55c26b37ca381)
(br 186
(pk 8 26 0xdae74fb13de0a50c3d36f3a16270c1dab2ada4af1cd2873b74cbd31389076621a399a4c39f68a4cc0e766d185035e973e34dc9e38a94cd847db9d0e8c3fa3e585eb19bcd3ed9bee3173fc9444d5717805fbc74f9b759aa34983eab6d1ce4f4ad252cdcfe13fc8ece35d3ee7dce65e1e52cdcc37f13bde3b51b5ce1a4ccd1487b7ba455c9474d6f0803d51397452f7ed3de9bb84bc05a169b4a6ee7178ef8dc99bbb33486d72e97d2af68edc2597c8f5466f92c262f2107dbb4738d067bcd9f2c71224c970a8dcb5dbb238ed37499a7a554ab4f93f37b336ee48279a2f0cfecbd1cbc3dd38dce5cc2c7623a017626718eb2c8e5ce84fb33d68e3d33e196febdfb57e4309d1d574f8becce77bd3fb5881)
(br 96
(pk 8 25 0x2e17fa40d2cdc0ba5eb4c4d34fcf26e5e55911bf0a477d93739df6470bf09980353333e81bfe84d2520340df7b29f6cf0ab84f862ffdc7102ee5f3cae6b9ad251784afe178de4a0403c2b4c66fb23fe182e337b19e2f1991df642f72ea4c08c4df73c9e32a4d3717e067b0a8e29555796ad3038cc5e2b99fa5b293c8ea2d97d81a85526328bfe3295bb23aac1afb353324769f1160b7fc6cb4a62cb1399ea2d961188e9a98b8c2c9033dd377af0bf8c25ffd7aab72e22f722cc937c52fb0188f6bad0a4cc67d2b76d2b541874f642557b7d148aef7950066785dd13e623b7d81da6ff8cc08bf2791d54f70bd893d9a556eda42a81fd99fa610c576ba4def6fa9bb0cf8aa8e2f40dec8ba3)
(pk 8 36 0x5980dc21184bc6d9dc76b4964ed7605bff3751abf2aacc0769e138f2db738d179e2b49974f7ab10f5dbb024f005e934d993b0f225bb55c5e1571b5f3c5c3ec5c56a2c2a3e137193fc8d2e3274237bdcece09747638bdcaae1da71e7c170eb66e14f92ed6a3e3b71b0a42bebcd7b693dfc0bf5f8fde30a8dec665e93c51034d84c0e4f3d8ef341726c1fecf91d7b0a06bd4fb34f6de4f80ed1bf5d99ab3220dff6da7de15ee06aa2aa6f6717b6a21aad185229b35463f0ca40cbc3879f0a6f955e9f6e89f6673ace5daac5e290b954ccbd1e1b8c5d9edb817b42f25e147b4f39c468637995ad05c86526ca8939a8dbb6e80c033285c172f2abc453728f53149986b4a4de2e31e3e1980aa8388b869570cf6b345e1dab616219a6ce31747))))
(br 176
(pk 9 31 0xd5e45a955273b69fd14923b43098673709f7f05ad44e3b33369c4f98662a930cf3c7f422e9d54b5aed28f723fe59f63fa94fe45f1c9e67d01d86b355d49f321139ece366a40c6bf1e28dfe24d346548e9bfda49720efc97d7e6691166f15f9ee14fb685af94524a3e1d271cedae5126b8dbbedb4873d5759cc89018749e6c5c0bd18ccd744a6dc645272b456afa51fe639ba8e2f67393f6ae38e23b03b2c5b2b7346596e7ffe2d7368c032da2938c92227d6d87aea931d43a175a88fe654a2cd817139b043ad5ecb26f7d05d25b72a9165dd7cf29423336fac3d56a37e6ba954df225269be33fe3374b9119fc7124be42671e7ccfa5ea94b5ab8bdf6b65ad1866453737026c88c3253739ccf988eb97790cc890bd711b7266aed51836459573cba7b19efb270e9bc9ed936ccfda4dc0cba226f954f736c29fd8792eb716e233e6557e6a5a38b0f5d44476b50123e2e5696dc6cff7)
(br 196
(br 174
(pk 8 22 0x16ad90f0f6a3c0edd88b9d4a3351c1806baaf51e6f954daad51b2d4bff31af7681c473d6ce3ff6b5764bb6e22635188f834f6c8ccc70d307b5b26330c947cda8b523834b55bb678ea36de0eae7bc30f6edfa237db2abb8e6de0f5d80bf78dbebb55c460cbe7ff77ec548687cf6ffd449622d936b7c66fbcf16470adc16528b82f52d916ef791069ff21c28961ddcf8cf7ab57c27f1a7f2cf6658ae5ba5c172152e9145f7ef37d0fa43e912e7b76799e59c6df7c79ec9e67b6e065cf6717d6314b5703da859def51470986d5f14ed40e177d84c358bf8c47bfb6af19b676783052cdf2ebb267d1152c5ae42cb2f9f349aebb71d)
(br 190
(pk 5 21 0x2cd5bed0eda808bc260726e666d96f3c2a4b93aeb30b0a553db2cad)
(br 208
(pk 6 24 0xb566becc923a8b675d45e950a8ccad00d850abed445e7ba96ca5b15cbadfb8c520bedabed8e78ad4bb2c1b)
(pk 9 36 0x6006f1c0cdd1dc2b8c44d59f0bdabed89859e36f18081d3ea24b3e64e6290f9eb45703939a9585a96ce6101874b70b71122c06f9e785c8874ad5bcb675eb646dc8984ad66e793e4ea366f22b56b8515b4427c1d9b52cf8f09ced6ea2cad8bd5b25a8a3d2a174f8a51ab6730bd7b8c0b3bd798d4ab795d70a9fd683a2b2a79d4a174fb3c0d88ab97a7a3b4fada383a5ebe16a47024e67f51a542ec5b38ae56b3cc2624030d783548b79a13b54a85db3b3d895a7b00e7cc27f9821c305b3def17a94cd5bb8d7c52c3cc207fc29b6e14ff192cf9a969794eb32552be3b0eb484daab617019ef650db6a6b8bb8c527fcfdf873af755e296ce932ea8c59d5a133d9ebd2e1129f6a95abab118eb97406eb008ec2e21e06b68ffc2afd2a4b6231db97a44262ce1d2e62f9f9b8db89cc1d375e874a98f62936b4ba7b6ff2c0393ead7bd85498ed4ad69ebdb2af8ae316f5d65d6fc5430bed96c5b3a948546ab9b6470a8bdb296d54cf2db8caa03528075213517d9ec8e2f0a93e4e660116e7b3974faf8080cb793eea4f6d9d0666ba8bc17a06f1da9e14529f0371dab16ca13d0b34de2f49a6e029f5d5b2975bf3db8f2ca5aaa1b6bb))))
(br 124
(pk 8 29 0x376afdbafe02e127964925d2f754b35f0eb72f6a6ed8472de014480ff601310bb5a64e58ff4417033ec6d8ed96e16346725b4bc7d86adc5b8bc3a176dc764b11938b5026dcbc4c2f13eccdb70bec5d61330febe55f5ab62f4fed74196dc2932797c2c5952aaf5a06c7945c3f252a189822985b653b224ab024911e160d5b84d660b89f6e19809799b47ff36aac9e0d5181ba47657)
(br 108
(pk 9 31 0xab9731fc1a07418ef693c0df917db636c75bfb7abb1764b17e1d478f4aa31dc4b92a32791da94775b2ca3568db132d55661528edba6d92df2cb6dcad098543a6351a145f0ea947a635492c26badaec466f98452333785cadd93976da22fb8dce25a023b394785f34128081ef5442180ed568b70d1f23b36dbc9684b4cc17a3099136e6d393089daacd0a89684cabf1fe6157f3331cc2fa3e6df528f4fe1d324aa332fda91688b39aae13b536f6e09e6b640c51f39084c76171bfc2d76698a725fc5ee68120c73b338d879084b57669b6a2615b00dbeb8cbeb351874bc16e5ed18b393f5a11f12337cc514985f9aadcbaa5ba6f9b636d2c22de39b3074660e2cc1f3429a25d71e167299aeb66e818bfec5eeb45e119993d9a1d17a66442f038a52a8f5aaa844664f7d8bc431ddd1aafe1d718bc2a5501d135caa55c27c62f516fa03a309d6e1b)
(pk 8 30 0x5d646723b0a9fdb5305aedeee5c0edd7fc2e7ae29eb44266f76d17d6ef93ffdaa4b9d16eace28365d6a2960688a7883dbff17ca55b8eacb3797d7b81b241d528365f5eedd2ce06dc6f70b81d1e5be69be138cd1ea555a8c2e392480deeaac2266154787546ad7fdc65b85d7c03eff99176433325b619874b72f17bb4427bc2d6e4f36f2e7e7ff2730cdc3879fff790b3e685b81979ee7bd0a49ef38e94552a7ffa514ffa94db7e622b7d7229b66f8883edac3d262fc92f7b8ce40ed93de8daa4499a4e518db06b717f65f2c916fa434bd1984e844c03676a2d4b55d642819fcabfcdff668137cc2335b)))))))))
(br 151
(br 139
(pk 9 29 0x3c03c12cb4db3dbcec6b21598642409038b92d460495d88650caad339d1611937fc172b8ffc7635d37a6c2896b650795225325e65eb082ec43b618f315359c3eee4cf25936868f8549c621535fbc00fa32a315585c4813ad01eba01f46e415f797b9e03e6dff13c3842398c8ec5fb372416cf69b2dc6623cf6ef790e121bebef717825ef71bff6a2fa2c4eb6111c82da45722ef45fb5512380f4334dc30385aff99e2fb461f3e96cc225a324f1861c83b3225890c8b01f2631d72e9242e9f69804914f9085a55318a6d93b6193f6a4dffea93301e798193601c8ed01cae6b194122b314abdd5a439461916b68c99fd31e824c2dd34ccd5f9adec2725a6e079be13a16d6aadc696d3598475199120b322769b2c714db54175aeda63881e45998f832cff76b30dc15b9ffd70efde2bf6f8aed76e38bdb25e8496e048bc9ee5ca2092e684cd0e14da81277ce70b0cbdcd6215fb699310b56ef60cc62a2d625e69bef75d5564490e7b8261a3e39ffee0b6a3ee185a07974f62fea62ec85115128b3f8e157fc8e3b0d3935aadc7131690531f6bad79cd3070a8ed061da395affec99e12335a6075b995c2ff)
(br 125
(pk 9 29 0x7869946651f0296db326957b0ab8d3605d2b4a188393cb09e65b473a45ccb048942e07b6adc7fdce1711855c8cacb2dda75c9b2b94af309eb73cc0f6b0466c64733e79845ac078196f6a13989c1f7b27a95c103fd4d3198667a6fa8ad45b9ce33d3032aa1cd244931adc991ad6c099aacdc79e678d2a567a891c929f73995a93c0f5b89879d282226a92bdbaffa3e7b2b8b9d0c9e4eb39e3ed523e7b0336f1c46b703c2a9ad6e054facdc92da8d74678988c1886799edb49e9f727aa3ee352f04722fee365ec7b70dce03e38bc5331b680663afc9cc2609027a6e7e25f619112eb08675a35a0646b700daf52831edc8b771f749373ad8e4546fff84e4f65986934ab74c909b7d1afdd66830abfed2739e7a95c5281f465d058b79f877f814859951175854605ffd527ac3865c9bc720f33deae5158543ad5266d73d40fd524db56c724d6953d3ee316ce7491c336a175f)
(br 89
(pk 0 0 0x0)
(br 167
(pk 8 27 0x9be905fa9d2cb7fe6dc66b3e7747f9380f3d7b886c49b3ffd40b03983db66a7f9901e70af8381daf90e955bdcc4651eb750ead2a43306f67cb8e05709ec5fdd598bf03e97a90c2d659adc60ac86e19a9641e65ee2998887f5d91705d176ab5c53f5368c92daea27fb10b40e725b54da9a536bd0a82d66ab9127ccaad9ccfa4ddfe3dad8d7170780f6690c761696cff4f9adee7b41b893203ab4f932e99ea6982f522ba0f4ad4c4cc2f66c9e2706bdc2d6bb2eb5d85a6f31ec0eb7334d27bfa90996bb8c7b624141a6c5be995a5b7fc2a3b13)
(br 180
(pk 0 0 0x0)
(br 195
(pk 9 30 0x1eb74182c2a5a8e9adbacf27c8845a6f304cec07ad8cce121b913fee22339a9522e69cd8e4f3f93d749ff3641e2f04875ea425baf8bead3d4ea6527ade84df630b3c17154faa406660e84944bca37f866f6214ab96226f3dba7aa6a6cb5999ba2ea326ade52979a60e5eb116c1df5093d414e98eb653781d754d5854dd6e67bd412f93dfff1e7a662066785ca5622b5d4b76a2d9acf37ba8c3ba531150ccf70b96fa6f95ad480bb5a20ee6e6b21724d55a16e6e6b1c4656e8b7a272ff34c66db83e075496e727fbd939366513866bed6aaf3c6b765374a1d365ac5e090ef742f9983cd34dd180f4484422b661f79a62f99fc8725fcfb526e5734c61d2fa89aad9a623a72c4aadbcc2b83ba62652a6eb707666f7bd5ba6b0996ab70334c16badba39229f49935558e74f49350934de6211d067a62bbf3515d6dd1782537f20303ae4beb5add7e6d578152b6a132dea41d13a6af6096884276acdf53d4ae71c343b6f18544bc43db93756648473df667849360e5d7524dadb10893756d3569a6a97abed44a356dd048e66e648bc0e5b7cbfeffd7)
(pk 8 29 0x4ed5cadb834e16f387659642d21dc7c33ab6bb668dfff3d94bee2f19e3adba973d09f34dc161495b82e15499fb4863b7b88fd28745da4d3667bd307412d35ac394a04e7eca7bb6bd5a552d94c2873da5c1d16eae9f2f2e1599edc95a0ee0dc2425bbfe568844cf641ed7f89ba91cbcd0ec5db651e985ca3317ad41c4dd4af334d0d2a3d7bcad7b9897c571526e6980f4a1372acdad5a8773cf651ad9be998b7aed3ef78ae7fd7c4de95c9895a96199ef5f1c5baa36dc5604b2d66e11701d080f3e038cdac2dfbc5a0b8e9aefdc4d8ce94ae7096c86e4075699e267b21d6f35)))))))
(br 121
(br 160
(br 127
(pk 8 27 0xdf1f837c5eeb0fcbf03562472a4327b6aa1fedc72d8e2d30eb1e1d559ff31758b908ec1f1c4922ba599b8e8725925aa4741ae61313b682e765b0a58d3e1638f758cc59cfb2bb78de30fdfa8570bf2e7d86cf711ebac5d88664e6f2d92417e3edc2a4bf625b0352b39789f331fc85bf7a8b9eb166c17453fcad7b88bd68817709ebaa8315c3b036581422844f51da43889d4bae2b13fc9207bcc3a996611385bdc844bf502cdf17ef5454d45c0f3785f989791e3a95a42aa5364b1eae6a263dbaf89e6ddf6c4db85d4a4903db485e61913948c76707ad743b1453fcad3d925b41f4b12a7e1aeb962717029d817294a99f5b38592af7f51e68a639b7e5c874706df3)
(br 109
(pk 8 27 0x6a85963cead3109a3d2a329f0bd7f8c57b7e2de58c4773ac65ad90f17c19cf9fecb6221e6bc2664b7e44977a600d9621eafd8832a797c31e8abf5685f5691529f9a3a2b4c57cd856b552bce614506a17d5a71375c60f3d93ac5e428e2222bc13ee7cc3a9fdf181e6304dd652bdc64c44dfd9ba12e5e8b8e6330c628e311902fecbc5cfb6d17909fe252b53e4f10f6ab4c63c73d9d4718b9882e560417045aa554a82c4b61cf93e8e1d64ae14520cc4c43f8c2b9d808b29f15d4bb4e71762388af3741ef3)
(pk 9 30 0xe715b8cea62fc7a960d2ab9b10c771c1e55c5c2db1470c72389816f6288b8bf06fb12ae7a43d68a382507d19939a6c5c57315efbae211dea6f2598c5fb4f8e3d4d8cd7317fede191e23aae9ea53db0c5e38e3ce7d368a33066f34f17e0c8e3230f8c83f7624927583ce3a517da40f15e833b0be76f7389ec22035280647187662f32d31d7fb9c18a2e5485f80cff32d54d82fa6593ecfb62666198d155732b7c4703161c7a79368e2783d736f88b6edd54b64aa6307c96e103dcb80d2ac573e3801f6b888f3ac37cee89364e1df3847d1c1b8fee03cbc078b8af1be83a52b8b314955732d8f4f3698153e628adf11e6a312237c8e23858941f8326ac318978107e6ace474f4abedbe871790ae752ab885d7304a8ed20c8428b9712b4cf547f6dc45c177af01ef3189785e3b1385cfba56d03cf5e0465fd8bc79c52d9ebd3633e24f7139178d3e2f05b6b9c9e79b64b3806f5195d4caa79b0b8e310ba6c045556b4d66f53cd1c6171dce2a46096e89f330c5f573f)))
(br 167
(br 140
(pk 7 17 0x7fb12f89dc63d4d8566433146603f4c630e21f4d7418bfc53927ca9528a7e1fe5f27dcdaaacb2f53683c7fb1158113d523fc5229fd88cb3f12d6cb3575b9706904f45f8545c8a9517cb045dcb81edd01e5f96cff3b)
(br 105
(pk 9 30 0x32f7d6b6a35327fe1eb69f9ba7110af98e7ecdb5760b36c384e87249757d0ff2cd2ab4b0af699b81e7f96c18fa49bb5d312eeb0c7690fc5fa98ab1245ffe393f37cb0459cc466b32b5cb8bc965d614ff1dba98d76baa3e999b81e5b56706bd5e94293734d5b7cc903d7587e96ab8bdba69ea65b7861fdb43f8334d2c61b547d2f98a15373c37fcff2da6ff37a96af572e5adeacce5d6c9ba92a74ca9bac6faeb1eaaf46ddcd3fef73d975aed51c596393f2598cdf0cab4aba35d5ea5b9a82b7207acdeee14d447d9b1f9546655fab972daccd2a99afe191439709fcdc3f4b18f961ce5bf355ab47b0fd3703ef4b29a98c0bb3389fe0674e58ed577e6f503db56ba62f417b4be55c77372593f66078be2e19f5518160a7a8b76ab04592bcd02c38e999b3661598ac273b03c63174d49a98eac5b69a59a4569ad1c3f1cda725f6fdc6621f9db34df47d3703c7256197dbfc4b0af7f8e2e5c5e9bf5175965f453fc0f15bf91f258e4fc3bcb6abdd0ef59ad1)
(pk 9 30 0xdb166d0e2aa2b97179ec8b56723346b3478645607a1ffe0edd4daa955d5aef772a3099ecdf6ccd487374c48a1943fff4af8e23ff379afcd5a45197fd1eb33322bec3d612e8c9ebcfc1ab3effacc4edf8972b14566ed59aaf9a75925ae3666dc8cd7c8b0e5d4dc2607bdd523fb532d7d353faeb7123d9d566410fcbf32c969175d8bccbf3043e2da87e2a9b9360f6b9c2cb5191237629353284dd4f0cb9a6d30c9fa47fe248bae0b4fe2bb693ce73549127a1f958560f724d45f515c2fcf48ad2aea62f7189b736a2fc8b4654a24671f42b1ec61ab8a6e8ae6ae326a3bcd03dae59fb0ff6a26d1ac5ff8bd0e64ba98cdf9a6e07b3489ba88a3330ad5b3756bb1f93dff12d4db5d373d81ecdf513672333257a32b38a4d9c9f938457f70ad55665464f549b417dc723d6b466d743957140f5d447c1fea43a6ed4410b0f45e96cd1fda434f58fa17f5c9e0b15b37ec61150ccdd88b8ff8651556da6489f3747d9ba5c632f49930e3f0cbf897f999f466078b8b3ea54fb9a4563b0981e957aae8f3e60bb52b74c597f99a337ffba4b325d4c4ea371815a35662fcc38f2a7e0b47a3e99a1d6a2f6c9fed35b)))
(br 174
(br 127
(pk 8 35 0x877db85b5c69f3530281b1a959d6a5501ae60b9eb5cb25f62df8c42c3cd8b8cec3d6f8167e5b6980b622b278ece5b76c8c58d45a6fb6fc840d66dee568e4176dd883eda395f279095af702f8c173cc1162e32b0353b0ac2ef73a959dfce0b7ed77190aeb6d7b38d1e2647d19759985f3b26c44be7983e8315cd79b058865ae0d5c637dad5502b54920b938c44ffba32b4d9479982f66718982fee39df91fb73ce3179173256ad30284c7e6d0d7fcf6f751f5)
(br 103
(pk 8 25 0x8f4f13f8ec4ff1143b4c12f337c56ffc5932bdc4dbfe558f69a1db2b99ec5ac7bfed31da316517655c608fc5fa526ce4f6578d927367d4df71d0ea1eb9a7cf60937860815ba665e810612739fb113d91e3a09fef74fe2e194d84dbce7ed4ff3db4dff198167f176189b2b97d4abd6fc3f79808c25f15c424e5959e7c37bb4c5cbd27f1217cf35aa1e541271094ad048b2af911af23d3cec3676bdbf3d85ef47fa553c16ac5f391c6f32cbfbdc4a2ff389c656bb04925ff38e7fd86e361ef7248b844be0a10a0c2d07c65615aaa922ecf6257395b367fa1c0a62f569b7cf7254b2e307c9cfc341e72a7e3ecfdce333fe495aacb897b9be3046389618ff6fe39c9cffabc309fd5c4d9be4f13ac924650ed2313f7af3ed3ae3e87e44314c17ffc347d1)
(pk 9 26 0xf50b3567b0ba6c4df3826f35998e5b4f2ada9a3e9ff6495655a7aa83a619fd2c17d328874cc00fd5ff2acd96da44496162bfe38681604b9825527e629b3d80a3ea3e7984c666111a21d4c5c638b6e952b45709bdd465fe710affb5e5131c035705f6415d107cd795ae31e8cabf3d9cf3ef7397f09e0c3f171c4667f0c25665a256755dae0baca0ca30e0f87fb23f95c45463fbcc3532b1bca79ff3d47e6b9750b43b4ccfa9d22e2b9cf0639b32c8dd17396cbf9b2a3ab84a173f93f8c25f7a51733d8bb4d9e2ba1d66322cafaae6bcf351a5975952f98173ab5a70cb344a3c66c85806d6e792b4a3bf62789b37aeb214c91ad9b31c0cad11068f37fae6c5ee7b0edef4a33e6f5d99f451f006f32d42e55215bab9aeb2b3a8cdbf89e173eeacdedb957fe096bff669b1ff9bd6954f33fcc9566671cf355c59cffd38f106d93d42c3aa502ea7ecc605da9bc03565ad1803e957c717d618deab1e80bdc26636df75ff0cb7cfb38f3eb1200fa2bc1f70bdc56d2a57121a8fbd)))
(pk 9 31 0xf51c89c72a22762f317d55136f32204e77ea494dcdd724b17b8d7cb52949d1e722e0169b6ec7915e824962fa91a45ffe2f85fdc47cdab4092b66a2080f9aa8c656c975bfdbaab8bc96094dd6c00f799848b5afb9ab4ae6d9d755d6cf6de6c656c80c64c2ec571395abd7fc26567fa8d571787f93fa844261c47a789c1490bd5ff1395a096cf6f7056f37f8af5e84e2edd2d4bd350502ef989ccfd3a64393d3508e7b4dea312700da752116780d353dab4b5510ebfe5e6619ba5ba612796cfb330ed0459adafb90589c5e7f82bd36582cbef31049eaba8ad43a25058bcff429f1044c3be30aead3fe1d179040ff506682a2a355b928f7d824b6c462f7ae1aed3ffa1fecf35ab3444d77f84bea71cdd3e15aae16112f2d77aaaebe0eb17b8167fdea578756aa255e6acc9ce4b378e7d8cd577a7a8c2ff2f2cd5f97daed6aaee3188b9757ae3894769a88b0c0b128281))))
(br 106
(br 112
(pk 8 18 0x349a7878209228eae6df4278ea8916dd9f613ea705de6abd41e00b4999a9c4b487506d57ba28cdf6474b8c8ea8fa6b964b8243a65a25eed57bdca44279f07410e9e58741b438ccaa293261e890c919b08b8270a5ce08eb109f3e3788bf509e7c864f705fe7afb9bb4b84e05bfdef26459b01589f63bb4d3452588a6abaaa58791c0969239efb44a7fcba9764e75323278178a3a64cd6904a1da6ff03619274d67c6edfe09d70c8934f13e5cd84e42174fb1ab)
(br 105
(br 171
(pk 8 26 0x1c8e343dad72e8ad35129c72312c88c63a31848449f72e322d0f6925ae259386734fb7f9062f7292cab462538ec62aeecdd8353761b017b7d43fd241e71cc73510c643331cc6050354d47418c2ef424cb71a6ad70289c4b36ace1fc2c251d6d70c09728bc7fa38e3b9a2bf8945604b8f9a6d2731813ea3f83c4dcd47e3bba075571e82d7bc72b39fe87196683a5310dc81e3588eec43da117612cb3fc37918edda2cda5784be5ea65eb76fe2f9302c2702d753e495e4762b499b046d9321e61e59b97a817c7ee2383c45cd48a3b445d0ba29b67d262514acc761396cad9a8c64443dd8e4724a9a95e9)
(br 166
(pk 7 20 0x42c5394ac77d118e61a8dae05a0cff9a6e8c848098af718e32314fbbf8e2e7cab33f2281d45a6596e20f985317781e9a8cdd4dc5af571142b62f74d4663fe51d0288f8ea7f3135f2a88ceec173bdbbda0ead703f3e3fdad0607e507bbb635130b9aa320f68ca2c3f22929aa8b66b76464180e12a2ab88c0f3b)
(br 176
(pk 7 21 0x7db9337bb891381dc70948da7d07a752eb9b19a4dbb69e53fc5efd9955cfb2f1f6e51c3af448c9fe5f5fee86a6187c239ebec59d3463ee7f683d471ff945efb0488c230f6e6dd91ccc2709dc9ffa43f3bdff49d19ea3bb89f672cd91c9f1f95a27d27fdea1d3bdfc39e509075c65e72bfc455b19918581207cc9d8e3720f)
(pk 9 29 0x1ba3dd2698fa6deea5efbc533489e6a4563349d9bc52333bd730fcd2239f9152f8e77f297345b17618aab75c4ae6bd518ecc62737897340b4299a778487e0f10d3e0851cf5c97120c125029fed0aa338a9ab347417b459a8eff9fa0c528faf790aba9bc765680c3a093bcc9155722d759180f31dd975a1c7eff289de3f0942e51779e73dc425692b1de5795fb595779a0ec190a718ac2577bf9d4da58c1ebbd57358af5e83058cf98ea462188b75de857ee8ea70ca66e848dd3f193548d9af52b3a2c39df81e272e895bbb43f36c515ed722c3f09099fc53318382f74a28fd75a6b576e1dc5e05d829f581f4bbc9e73099ac568facce19fc8b470fc2b4d5ef4711a0c2b1d213bdb4523fcd3355d164c677a6a4a3183c7aed0e5124a47459c2295989df5e450ccfc9f1c874be83ee53f85d8364fbbcbdf71ee7ec3f8c476b22fa8a94706cbd8a519a8cd571493511a8bbcf739b33226ae4ad6911eb83a8a173961557599ea779f0f94170faf2319de8ad20f899eae57f84e9f159dedac4daf510f9516160ca29ffa41f668c48c8e4d50a1a81e093bfb0fcafc8fcae36ec9abbca9f71ef47324d49d9a3bd356f11cef6219b7436197f813eaa32f))))
(br 113
(pk 0 0 0x0)
(br 98
(pk 8 23 0x1796fd2b3e4aeec8e690cb780dca8b52d08f5c956b8254b5b29f93fbf5e22d1219070567f9f1d4924deba5461bffc23f7d9568e1bc0fa48e72a16d459b2da7f5588b3d43a94d5c9a47e12ffaace53d3f85e64e12989e8e70a180985decf052a7531c307fb0cb78144485efb976ab318147f47afc77844662a54e54730442722b49a2c45843cca8c3e9ae586b1ceb9cafe957bcab3f0f7d62857f6056d224746b0663e4221d710f51814afeae288f354a9bcec1690d7177ceb35a3e618c755cb21693c82983145334b9319bd56218e82d3ed560b8a71839bc8a537a8ec64a57823bdc27afe1d829a476f501b6413bb38c9e0f95ff0a3b1)
(pk 9 28 0x3820b4ec4620f24dd06b92deb9ab8877b4836310a83ab0ec279d905bf7611cf45ba20fb955c5c15cdd7833bb289e86cab4584169835cc9e41f0fd914c642e08cb6bec74d28370b7ed35e894ccd60c0f258f5a6722b31bf9c7dd5cc739a6c868bd61a20edef7a9defe2d1de9aaf4882ddd877b42cec9b4f41655d8e4c31e99a67e527d83e470b4c63d41a7d35396ed27ca1fe0d26633915a8986276ec5fd586d168dfed8372f56913b768b083267f38cec0a55b0a9e3fcab76bd22c23ca0784f7f6eb90ef6b78387ed0d102c9e9f39457f26b060d49907b43b619c7ca7d95aa3bf02cfedb730179af57293f760e7a9167c3f62271906db5f63b3638585bb18d05ff119b3c11c9a794f39a2ce19b10ba66d20dcc72711c8e51dfc7fc7172b987f73cb5f956e531bd536d36d1d0c63a22d5c9b865d9ca470726ae4aac8e763860c95225fc1f0384fa4a2761dfb368cb7677a57de5992a85a4715593ee33915bf8fe0edac4e51923f6ecef195b2220c0ff62149a09f60d8e831c76ac71bbdfcff9de564a8ef68147fdd9568ead33)))))
(br 101
(br 166
(br 139
(pk 8 22 0x9bc28cdaad70b82ebacbb4173ae63541f66ab4f956121eb9c82a351279864905a11ce2f9603dee864bb1fcced0be427990d7567b0a1745416df793e04812db73e3a0dd4d9a42669bc2ada9e37d19149b2c90e23e6c970b14909eaf8665f17f661e84812f3359caaabb8456636693f9504705047aa302d4f0283e2bb34f9fc3d152ad9a6a64b47883178e27ee82d4204f289fce2ec43dd225bfce381)
(br 160
(pk 9 26 0x1bd5a5525a4d1466d70aacc4f98dfdaea509a09fe517389b190296d15608b38bf51af944cd88aa19a0bcc9251f71043fa0b78c8b82a55dff6629fe568cb976ce31c0e5b2147ad906c92da2ab6ee8b666d3418b0784241703cc28ac2b5db417cb3fdb3a426c5a0e7fa94abd7e2b2bf6324b4a8c2642b6412dd66b9ee626d5a5b19b5514dac2497b8be2ea52974909b68c5f0bbddae6206c1c316ff2ea20b52c9337edc32267e632664d8cd73511c56c170903d04ff8f0af0270b4bde078ca5699adf18b84df2b60cd7875f44562ce2fd9a8a0785db2d33ccc97bacc331310a127fbf89b03d7c565b7bb5a4337856f3519fe439980ea90b8bf4205c1d37447989ae6094117d24090c505641f5cda62cab552493ff6fd89e62375e190415cd1e7066e9062914af30dfcf77f8b663ae04f092407e901e5)
(pk 9 29 0x42b64d61981da6cf2d98af9c96d524b90cd68f936399e6a36f0c75d1f0da7c26822095e0254988482b2ae8f5f04965060dee105bd4433130490bf8825690d069f15ef76e9e61701053499e135630b3c048ccf3cdfe0bfae8fa6a822b48c850ccf5ba69bccdf4380e127ffb1bc11eb5a57c23173240be9b37b8d3674a6d7f99e124d85dfc2ce7fb4acd0c3ecc6cf173d30c5627d85797b814c90c91a0c83a307a2332d5e637d8c73e6078f04a086497614b26b6593daa56b688f4cfb38edd6497d2898e8c592098e0b83936fb3d085331e37d599e46f7ab88226295bcfe9b55c84ff258aa16d311bed26d709bcc099ce166fe12faccdd6b41925ee6bca21204d2818a6cb5c8a038d7c52ca08bf698ad9a6b4de6c8bba15c1aac61997382e126eb4eea6c988ade66bb4999b20a35d7ce5567f079a6ff02e492bf701e5)))
(br 171
(pk 8 35 0x1f824d2039a233fdeeb995a6279cc96ea6cd7ab4d368fa4b01bcf3d0b4d46666c3ae623348c10f7a9b57b1847b1d29d7a4db8865583c702c04ac0227ab815e1215ec65355c632351a3c5fb0c7d84c35002578488daf060a96bf0f688386bf4bb4636f36a0f82668294a2d28bf82b6d6f5ccfb4288dd4cda1239025193086183061fe884858c32cd524b37d570ba51c8b628fe29a782b7fe520db5c91593d5f90c16a0cda8359b86de10f6b95869313e7f59b4dee7a16e2462a39a2ab684857e901dd872bfb74f5b4b6f785d448405d37192effda607480aeeffee5d46dd6d2d8b43f698ca294cc47f56a3cd2836d9a805fe2b4bf47)
(br 70
(pk 0 0 0x0)
(br 186
(br 140
(pk 7 24 0x10688fe7e2ab762917698c8bb159d790907edbb679921494c0f0af6e63090ef416f22a58df6a3235b2a52aebfc426fe72eb3318d97a6025de0702e293c647ed373eafe76eb345793ce18a416592cba72457b9fb5c097fad473a60e6d79f190390e4b270240865494df941ebbc64dd7b9f9ca0e8a72e99cbed18fbcdd8147)
(br 105
(pk 8 30 0x1ff3f456fa593bc0f0f44cad3138d0665461fe6aae6b5fe4d4ce671d35e4b6ed3475cc850481646d5ee7599ceb335a8ae7038a4967f85b4c23ab8e1479a82977b5a3369b3df99929ba1cd64b47d7fee651ba84637911cacde41a94a6334a64b51c2ece137b18164731abf83e87a0b59bfe7faea2b6eb4d57686a4b3762a143d215af1641613f6931c95a7fbec96b998c64f0bfe9a8c90a73bbc724e62497b81fca15794476983dce0915fbb)
(pk 9 26 0x8a1fd1369fc82a55124b8ce727778aaa20626f73d328b18523beeb31918479e155de35e14c4e45664a277cd4e5ca3c74718c4655d8ef416f187694714167d90427830cfde19c565ec9b3730fecc63ab916886f23169b429fbdd3ec45d9ee6831d69df2aab9460f47349b2feb50fc071467941907b4b2c8327dd8bb7515a6a876b8caa8c5de33189c44e3fab44707885512bdef5288e41d231392e8ac4e61bfed702b75374f03d3bc56d543b489dc68f079a028e4c4bafee3da22b903f7671b76df3626d9b3559b941d0c07a8fb807f2e55dde8f6aee90a33031dfb48e1840f7781cc96ca08ef9324db55a027d1df26b990b3e7cc0747ca88aaa3337794647be88cdf9c78e5dde56984aadd191dfad1674723dbc8ad69740fdd93ec936be7367bd379e184a341779d7a55573e6cf2300fd695a55cd59937ff27c6480ce7359b51cb80d737bcbacd4dc7a64b9d6a4b9b47c391e20a6e666c9de877db19274651d17b81577ed23deefe1539aa1e5547d07479370e7787ad94126d5a0b688bf470ccde47350cae62335992cf4dc2a03095f)))
(pk 9 30 0x6972b0e28e7ed46cd22993bd1f1f90472dfa5bb0b4c3c1e2ed51c6e76edca3e529c9866433265d1c8ff3c32cdc926b03c08070a03c2417da3959ae4cb1773936b22b0cbbc72c632da9b9fec17e247799459d527bf8471920836a335ee37d9bc9ba18af0a857c19c7e752e90548bfdb536af2791e6d5734ed049384c1fe6f95cefb33504926b00d192e2709b6ab4a5456d615aa66e595a463948e0bcdc2d37b92b5660d93c6412349945230ca0ba3bf8c60f0988fb4dbce34f281ea50254a2a9446da15b5303cffaaa6e05f64b32337d36ff9923fd9aeda3220919cbf62bcf0ceeccc690221c0b96d358066e133f88dfe049047f0b705c2e715eb9bec1723f701f19f70ff0b0cf2a2b94dd1f0bebfdacf717529bb30f69f64e0247c2e0f2ae2671e5bcca9318730197d3599f446e25ce4de79de1937846ef8a190951bdc720f8f)))))
(br 160
(pk 0 0 0x0)
(br 96
(br 166
(br 124
(pk 4 8 0x9e5d32782e7c07765d7b9acfee7)
(br 139
(pk 8 27 0x1c2e5f4b0ad50a837a6bd3841f52b3358655b0bcdcc7e6b2789fce843f9e65cd0f2c503dbddd67a6c1b195c76988d44bdcd32729e64a02c32a903d9f067ae49bdef15a08e77f2103a18823cce5f945f9e96b73659bfdc798075f0b2193c85ef0bed2eb1498c0f7f9c92782fca72bf8aeb34182e82696f34e6b6b1071cf42a43e566acdeefed7248ac4ada7fbded263562f905b4246920accf4bc955a63f128c77b937b55a49b3486da45d185cdc25d6ebcace71cf5fccd62d703f29ac923950a0d960969acdc275e619ac94e187fe5931adef1f4b366ab45ef28c741e91a45f681)
(br 125
(pk 8 25 0x8c6c91846d9830b9063f128376d282f57297dc429e7d8d79ee3b74b9da8f40ea24f3ee6c1a20c2a7a4fab01b360abde643c1bc8d93c927cba154bb725149fee1993e3c2efe3ec2a0d32c955f96a86946bb336b0c9ef731c4284978e8f4190e12632bf182fb34f3556324f99e2e323f2e736f766de91e64b0c1ebcc87a98f31f8c99bf9adae491581c834f49f282ebd5cd967f82cfb426cf28ebf341770db54619c1e9)
(pk 9 25 0x1def0b9a73c3a1792ba53de866993278b7aaf0ad086fd35603c79e67d8879aeb6021cc61cf4983c3cf5dfe2115b580536ad086563cd374ac4fe691862f2fee737e84d823f994bf3e43079bfa3dbf06ad25f21e2b0fea5b98c9dd18f4b688246ab2783418e828fa09186baf28c2deab024346f157c6a34b248610fa52493db4fff60ec7eedcf95265f2115a3e834defb27825b5aeab24bccd2649793fe98b82ee72ae62e5697d9041709648c9d5782e399965e4ac9b8f2b479e9aa80221e6b6188c9eab7da3daf665e98a941a4f2b423d24249a0925b7df1403cd6d9311881e2bdc1412b0aa8b95262baae4f23f6885b50cd3ce6b918d90b7f6bc7d909466c09ac433328f4c5b9a915e63122a1a4dce20d2b35ef728b8b60f598044adf49720ab4f41058c2e15a53cc7e6b02d5ae16ab949ee7f7))))
(br 171
(br 105
(pk 9 23 0x7d887f6d33fc3fab939578a9f117ecac2c09097497c5c272aea503c942d5713edaf094cabc996429f4186bd76928fd89c5785bfeea6a5230c7228ba16a24fb469a28e25b6966aaefec0929de87115d8ac7e56a88c92cb73527d16cc1d2189d3ef790a29924d6bde50165e42da52f18cbe31d9fb8bcbfc57fc0bd23abf310b4b4f33115c2dae9f90f350ff34109fb7ed2d34d7971fdc30c7e24f30c5fccdb32a90f6190edacd270ba43669fcc769f18cb2fb75ffdcafdef6b38f5c92699fe568e1b688e25e97f35746b66abfdf88c2e0ae8342ec2d9a9d682edc93ce6ae286d724812428357e2323b0cbde535e32865078ad268b0fe0cff6babf6d2f8e232e9725570e85a1865fcb7f5998b8c1b24a4c4b373febd17da63f4d8bd96cf7f13b5c6b4971b68e5cf459742be4ccf2e92856c4e56d24895262e0df495fe424969d7e8facd5983c2bd3bb)
(pk 9 29 0xdefee54dd1eff8bf059090a07b340b9bfcfb0cd715a6dd72ecd4d5ff1083c7449c54d41b4f9e8ff02d299bccf0bf2bfeec93f7294ac8ae394af36ec24128e97c5f9bc651e8aef781e6b278848d9a7ffb1bbe5288e825bafb66ab45e3787f05cd8f42e79eec05834aabd699e662257dc5092ae3a9aed1b64c85bb3fe90b5bf05b3721d2aeacd24b5cda4a6df7854ff079caaea618959a1da583517fc42d663119bd96d2b34fb76568ac9c16824f4bd29bf98631dd4dc1199b6e66bcb9d7ea204919449eded724816e180b091f9feb9a885a6f57ecb21a502506cd1190b58170a61670cff178ea157f2104eec4d777dc566691434ff65a7d5fa885c2d930609bd5fe91060dd34635b690bcd16375bb4d46566d36910a0cffafb74f45f0bd7e7f96b448345513334d35877f6af17e2b47))
(br 140
(pk 8 24 0x7533d11a2b3c3d6f38c1c16a18fc4f6191e2e1e94d4a14c9d1f5f66d3d2ebf8e37f21e7f85c7f429f178097f8f278aa7e2191a4d968b0d6169f65b845e429ca7e8fa1d7d88cb52702d7159c910995cc8ffb0ad650783776a6f7dbfd9e5aad8b3a29ab363f7f6b8ad46275e43f9c7ca3fc18fe126b658ad268b0e8af20b85b4924f03c8a4bee3693cdc2eefd377db8d140e023f17e151947)
(pk 9 35 0x1e22e7c84757e61e9fbf9520663116c95d59e7f8c8655ae110f36429fe3ac5152fe8bff4dd0c45e939c8cd3ae69a3158831cb574537ee655197fdc49bd469b98e6f763fb588b0913874e71868611a2d57696683537478bc4f4a931c6239170611dea8d730b4de862704b4a3c3bb442273f9a5bcd7a5a9335d12b398fc27b5279ca3d26c71f9cf49b451fb7cdfb243f67d0188955d2696edbc3f3fa3e999163cafdce84e51687a121da91bba9138243a1690dcf370dfeba6fa694031cf37bf59a1d879241e4519ae3d49867399c76fd21d0499112321f9381ea55af120e9bc45f3d19c227855879bd16943bb45c4708b7f17f73343f6e2499eb35ee44f282dff192bf2333768ad2f5a85e0f14c875ab8d1c231b8f1f94d78bc8e157a6e3de248a3fa388ccc6305f77464d8fdff66b6824fe47fb1380b4772ae69b887a9334cd172a4fc23ffc55fc72d88f6ae24ddf380e664db78ccf87e6166347d6dd752b4b67fafaf6e28e579363f11f37ec66cfb9e8c47a4679adaee35d7c71917bfeda5cfeccd4738caa874513cd9c31fc8d26a3458d283bd6d3ec2d6a295983fcfab8c79a04a2c3de3d281))))
(br 171
(br 125
(pk 7 27 0x44ddf715e95dab769bfc9e015991ce2b12fe490a8b7932f48e61b7e38814927508dbba330f1d50c9aa5c576b845e6334d9a66df79f01e843f177183d6b49a0c1204c3b54b6b3068b79f0bb5cc3f8d7c5b0c91214f85c1b7fda67f935233cd26dd92ed724e59ee7fb4dc1271084e5f21dae317d3e946693e9)
(pk 9 37 0xb59d3715cb75890ba550bb72bde32804f713c1aae86ae51958c26e1703cd62bd6254653718569565036d79087fa535e5975e4f11a889b98e94fe5bd2693fb0c6300928bdca9764903cd78af4f93dc643ae368490b4f041fe4e252dbde07925ee05c6e527b69fd0c2717828da169517a17686b9a4965a3ee33fdee17210a94cebcde6190da40abebc56079af5127b94ff260ff35ae8f9ac862bc462d00413af5f8698665f4a5365827d3179256c25050150dc69f0073ffe17960a110bdc1e7bbf8e8be11024b01a8836019a9fef75188c27d20eb4d9aff9fe03118af5104804adc62f15c9fae3f1956884ff7bc015688500d10bdba7e5b19ad4c8cb02f990ebe7ffd402ff0095bf804ad1ea3c92e093c56a14578cb5c1a80b027cebf004b7354dc977040f6d279ffa49a829062a2fd1c931b40f024b7f8b73d19a6c25cc888e2329090f2c2e1fd3e422f599903d7c5f5e056c03d6ad321bd4790a63511788c7e6b0b89475091ffde1d506ad0bfb74926f71536824bf00b48145e5b16e5f855bcda024fbb))
(pk 8 31 0x28725db25ba8d96334da6ad3478b77f8bef77984db39f7a6cf6ce3f438cc7a9b0bb34b6210599498120fe516e65106164672b0c6e22df972c9544a2cd4f3dc7f83225732ea7a1d77fb46b5fe8facdbfd527f4a2cfb69059fead1e62f8c7f62fcd9e63f192b1eb716b42e5bb6a6eb20b7f72d9085cf707a2cc3708163a3fd05b897def2b417d20a0ad021eafb5a4dce494f96ed33cd370b8ff5cd95967f96ea5308f53703c8b8d427add4ad2e25f6e5e08643cee6d72af2879bfed43d4f009b9f2a11fe92d34db2c4f568be56cf8f38fa2b749ee33370086546ebcad3fdac35bdc85fdcab54dc426632825b42c196b03c92a36d694ffbc2fbb)))))))))
(br 162
(br 140
(br 121
(pk 9 50 0x11c03ebd049bd46e1c5dd71f6a98b2baad6f246af99151c59db3912777e66fb972fa44e5d6c61df56a32cf3962a5228a244564f17aeacd04aacee3f37d9effb4e353d79a9b97cb03e55958bc86b5678cb7d129c814091a8759de06c2804568bbf37e1550f179fc1516ab21522e0b167a129c857594837c566a8912b5548c91392db0ad315c52df8579c3f2f40b96346fa41b2dcf1e2f15a13b96532f9453ae3f33bb35fc9cc061ccd5d2a51f83e2573ae805a1eb509b4cc232cf2eb0adfa35ae423f45271dcabcfa8c7296d327dbce572e8e47f2c3acba23e155676313bcc3cb23f8bb4e54905e67d41699e47b4a246bf2a74947ac7d6537e2a47c0e34d73a8afd12920aa78730ea0323b484137d7dcf29ddc1f614c22970b5ae42ca7213112e85754ebd0d79ce522414496aac91efe728f2493b9d9bfda2d88f1f626b4045e1cdb476ef078272937c96e71648b6861033b0895d9e3bd6c1501eb45e9a0b283276fd7d795b0f7255737e860f84ec3dc957ea58d00a484c9e8f26855ce73a34973542c92c29db486f8c888155629a34ded3158173cf85f9637dbd1793d43dcee43c937693e8f6d66a351c771d9841f678a5ce4d2c81eff37)
(br 166
(br 174
(pk 8 29 0x13ed98d4f9a4c4b51e6b35324a8c4684e356e9b058559ccd4cd76a6f558eaf71b05ee9abac6403520172b56961e8f92ed71aae67c0a2de5ac87e2db46f4d19c26394928b4adc37d3d5956a962f672eb27d1b8be51ba936dc584c73134ea37a3dde3799df86be56faab378d4d253e6c15a9f33baeb27ea4bcb5c571f5e32728d5ced2761f8ed57558eaba9dee5325843535b8edcab573b5cc2624135914f96083c4fa7f55d4f75b492e3ebcdf8b0adacf99ebd3ac712684d69c59ebc9712d1376733e97d6bb37992d97549f2b832cbe50b01ab2ced5629ceeb36a72f754b1)
(pk 9 29 0x30b9549de4d5d489659279712475a9d1a8a4b70de3fb9694588bb53dc674702939a355d4933b9be1cdb477f704955eb711252d76ec7be1ea7478c49ce6d768d4b6d9c0d56ad54d07cf72ddf62937d6a0f8e7d46addb5d2574f713d696425fdc72b0b4cde8f16eafd745d72fee37dd462138b324e5d6c43eb7ddc6f5be1eba5e51f691db2ce4760a48541f4abf0a6225ad9c40fa593ddebdbe991ee15df52647c92baa748b2dcb25d49992901ad4dd65d60d4d8e2d6a32c33e18ac875975b39ca4f31f72fa62dee525d6b677325aab51f935acab3bb169d37c92596ba969de3b539920f0076351b9dbed947becde4b9a7b39648b22439b5cef1aed635526e4897f6d19c042624f1652a4dca74c5eb8128e7783c6bd9d398e5243ff38942d02a0d564f25d1a43709bc65b40464c9a742633cf8379af163786bf1615f4eab632f2e53990add516c9dcef1d5ebc4fbfb973e6afd2642076d29c09aec9658142677b67a917d27716b71c952fe023384db396f759569bbf033bbb6412bacb656dd94f56649569ae0956165387c4b46587b926ed3c0947015273a2393767056e7488e6b377269f03c3f85b9d4bee766ec3b9ffb81ecb5ab0807d398465856d24912cb01591aba7af37))
(br 171
(br 91
(pk 8 29 0xa33a2c83cb2b952a939d26b2c8913a7c2f62534513526b56e9be234b01ee4231ddbcbac685add97e4ecdc0796fb46fe3bdc4d49b5da6f51f91dee0e05e695f9bcecda0e205f73b1b64d1a970ed0d3ee099a966ace99c03d111b74ee42153658317b3d3a6f815268f8bf3945837cdf9e6a65670a8de524ec2ed7a37d649d458deebc030701f8e03fb8d65f446f833542c29ee853cd49d288b39311de91651a4735e448d79d5bf35b2c4e728a4b235891b4a5712b2942da476214de7c15d28c56e0b28ae92c9bc6a680f2eed36c98da8da5459ad7fdea4b139348b4ea7da644a298f281)
(pk 8 32 0xd71ce918c120f2c9343b2720fdc8e07078ec9229b2c85372ca549a274f9adae0555c960b51dd8a530cb22b0b48424ce00f76cf7ab4cde77516fd3e6b25adcd27286692340972424f499c3a50b49405e2ecb2056ca7bcdd443fe3f6ff95ae594b2d36783f764715e9f3bb48b29bcee01deb7e24c991cd627721da58113733a0ccf725b93c020f2302a672dc7233d2bd51603ce4ee03c8d37094094a760149eee741ca881dd944254a9b9bc9a5e00e90eb2c9acb719c9714425b835b45770a2dce77e2f45812938a37928dfa46bf5067458b79327b3d15a7762dc0b733a9b9260f005751c093b0296769456ae537af44b4305b3a55149a5b4799feaf717b1))
(br 176
(br 91
(br 124
(pk 7 21 0x288ecb70a81e8d4983263a3eacb378d71e49e93923fdcf5da47b6815bb4f377063dcfc06bae0e4fbf805451cbf14c0e157b90dc700fd93c7da0c089945bc3cc78868e09cf8ce41bde34079d8b25acfa4dfce40567bec5f91f4bb93a6f0a83e7f50f03c596b4fb6b49c8ec9ff709f6e4723)
(pk 9 27 0x7f07743defca8a2b030ab3d759b71d80bec8a63b976f33ed68b68e41507d25a957e7e24d5729c9bea92fa0714d2cbac4d4bcd3497e5eeecdfa88c92e150193d06e39bdee2583b19aedda8b9dee0f0a6a214eae0737a4ce732d63e15679ebc9632bacbc6b1e526276681eda2f0f2c641450cdd6d271f3c2fdd8038d426635d6cffb17e25b7fa9aa354bc0bdc0e8e0c9795773eaaa407bdd26df01fa437fd40a970a80f72191aae42a297baeb2dcf7f56fbf8e4fe9e1789e645354b3c9ab537855066716e0786b07eaa4c2a9f8fa2816e7179352c4d3b7714a3afbb7d704921a9fba5db4e7337c2a07a3eef03ed22dc720f37c640c6f25a0bf1cb18a51eda6fabb48c916db9de4737d7d34ece6b9ac733545b908c8081c7c62d9e4d3d7efd44bc9d379ca78065bd7e6796f14737580f3b0e40f028c92dbc9e3b45f72300fcf7bb681cf5dbb94468f1bff6429ebc9cc9a5b62d529f393f))
(pk 8 33 0x8b1ae3c5e931672737f6d00c8797d28c5294ec035e473bf9305794b1905e72afafe31c9cc46776d13aff6a2915b7c7ee43b496caa45e4d1e59a23418b3b0f0a5bea525bf897471f924ef6d1289c87dd1f1ffd40a3f91dbb02a3cb33700a9aabb76e56d5299c37e5efef737a4d15571925894472370a3e27248ce05046773720f6bd4087f038c747909bbcf6d379beb55160246c523b902b67d210893d3374797913b947c3acb2c289ccd7a3c97df912f54e9bf6b249775c15b18a1ee40ef5dd8e4a459674d7448a63c84bee8f814ef4dc8e590784cb7))
(pk 9 31 0x7b84e140f28819cb859ad570c149b9c034d518f75d13a7cc4d607a589a7e20b78ef26839ce936a9bc96950351ee163ae6e07ff6126f8140f39739bb02534ef0301c9699a9b8c11068c09932fabacfb6f2901d7b3855370f9bc963ecc75464de6372e056ec96d723aeb0e6339fd5fa7d26c2d0f2e92605a46af298c8e0f65c7cfb25875b2dcedd66b94c44bbad440f2ee78df2d654ef1f99e099fad7d4f5031bc03818e2d72d9398aa68f702d8ea92c9293e707e8bb1894ccb49263283c0b738139e7c6b6fcc4df8a495781b344b8d57523c069cf767ba3806296abd753793da56ad68ca4dbf158e60a5be6b278d7850123a355749a2ce493975eb924079fcfdc87fb514988979e32493d7b5c7e5e6182c0d5a54e329a9925879c29e4773a7cec3b934690c752244481a810eb3fb2c55ced5fb9c044e5957a8ff734efcb20796e2f9bbb8dfe79a98fdea0eb1fa5c3c9c465752cc5)))))
(br 119
(br 106
(br 166
(pk 8 25 0x1067beec8ebd22dfa035d93219dfa3513f54d95aa9a1d6a432b60baff42d7a291d934c89aad2381dca5b6abf325b7ed3c58df9930a4d497791a9ca0d61c6b754df9851f5d796f72da1d923561da64d25c6ce0d5fa2b0f96d8b192e84f87f72c86ce3aeaa732dd565f50e33bf9f1cbeea1e4d353149641f35b2cfcdfb2f7ed6a70389b3a35898adb51a42017f4de074f3f56e30f35efeac6f87d1ad55e1adb77ea743ea37bbc8d6971adb04fd19f4b7559dc16fd6bc756b4c24b9de557b4c647d7cf8648d754ec9f3f134c4bdc4956c5)
(br 103
(pk 8 23 0x4917445a763515ad56c187195d601acb841f06c5238e0ea300a68ca0dff28849b622c340a7ba38649607613ef74092f0bd2a6f159d1757ea2b4ef06cba471f93427f5149daafa6056ec8e4b379849a6d9de03ffc459bc76653e2334f34fb093dc3b87ab3d408769522717f861bc8bd54183e326da577e275c26f957494aac99201df91ac3834ef62c64dfe99b2de46b759f38a558ecad21cbdaa295b)
(br 171
(pk 6 18 0x1f8a6970137aa46f01e99f9bd67335ade49cd3eba96d52037712f55bf30a9a46a4d1fc512ead1861c77dd)
(br 173
(pk 8 23 0xff8a44609669533d4f2630e66f2b5525b35b17f63d7ec0e54c5e8a64e09398151a9f91c2cfa9ea753d79eb1a9ca3981f296fd67335aad7e6cd35e6f4d7e91f1570f93fbfdd8b39a9e878c8158c5311bdd851f865de13a747ead3795ff046ff96291c37e2a6e98dd991bfd515577eee8ff984647eabfa808df4d3f9ee029fd687639975ab413f080fe9ee56b7897df8fd323cb65526fb4d1ac577)
(pk 9 30 0x3d4db71c3edf18edba8c1db29d3794e0f8edb27ff71bcaccd2eb07d9cfd779374dff0dfd34eaa5dcf7236b47a87c246b119dd52fff0431faa389a8761097bad5a134c6e091629b1607d33bcc2e52f1649712effefcef8a0ea4e85fdb893b8bc77a3309f81b62c5203e6a1c9ad3e9c3466d8efdb88be085a0201b3eee830407cfc1c89704466b65429d53b91c5e5693cd36b5b0bac1d2a4734fdc3edd5490e9a5bb5a2304912ff92af2f1f9eeee6f3fe3f6103e8d51a871f8ecde273b96628bab63acf8d3019b28b614ba9730a96935ad03e06a51fd1351cfb5d175dc123833a09b4cb29169d4bb64bc05aeb7d2ca7e68bc28ef07ea177dd3a616cb75f6de07c0efd0d85fbf053ea0f9bd64df97adf1446fe83e02271590a75f6ad0f50fa68a47ed688d066f3b8533adfa789e0fad9b27a899ee12073797afd5690b6c7d97d36c8ed35d6ad02fdcb6375b737cef02a5dbb7a897f711827c12957e9f1dc4eba0581ab7d25f2c0b3bd893ee29d99)))))
(br 151
(br 102
(pk 8 24 0x52d38ed8c4d6118d0dc157e6b60cc5da8898612716945e18792fcee0584b26a51da9cee642fdbe319dd560a13b940ade0241f51becc8ad562683a9f76248681684e95ca95378973b4f93e1f02d4d00cca553ee1b5a51f56eeae09b64132b039bd9e6ececbaca488d9439bc0a322330a0e4e436ec13b4269d81aba8e41bf4da53054274bea9b2fd538583e37ca9269509359c0307d2acf43ed0a71f5121ae9067e1ed37d45becf8d66fafc0957edf51f7ebd552cb0a90f8214cad160580e18c2d0b47da60a9c4a40d406a1f3b09ef44d04ed2f5b04dd8eb1283252a2259329cac8f37)
(pk 9 30 0x9d1d96dc723cdd3ac9d6a0762d3e4ba4dff43ed1bb9f568540495bb45f9bd7a590a98cee4722dcafd322b658479b88c160967b4c444b91c56931d4892cabd30995a894b713083497ea6e65aacbe0827dbea0094d698bf2de6e0d09a1c3b075a9373247d8471276590d280e6f3b8ac3984c077a91c65a6932245790c6311d28deb7214e93a7e9cc3c975d27ebf2eb7a82a3f0f829b8572d2a30e9409da659760d4e6d6fcf1b49c2a2b388c32af4ab981c653b99e0a9525cdedae547c8e7605bde54a52bd49d1f27e6e659d96cc2159326e49efcb638a3ea53085696996222e82d8453049bdb4b69d638e140b4d3b996a0fb493830aabf3b83b2ae9add118366e227db0b164b8940a11cf214a91c12b57a899263b3f6d418225ad9d37097a83409ab308c604a683d2835e8b4aed03a6ea2afcc6776fd5088ec6fdaad6b20c075ab959e957e9960b4a84b59b524da0a1dae91c8304f094ee19b4ea4357e70ce9124aab4b59f22c561f))
(br 101
(br 120
(pk 6 25 0x8a7cd4f5a21eff9f31c4c93d7b95a757324fea81ff72e9b4d64eab2d9ee492901402d6f78fa548e149ad3ed34d0ba9ae5325c11902c380a69cf9ad1f3f)
(br 62
(pk 7 27 0x33c2906c9c4c05dd6a8aa5b9e4dcfc976b00f2cbae148a3f9bdde55ff4eb19eeeba4dc8a7d8b1dd3762cc9371ad85a991cef09209e0d9756e1137029377196b026cb52b5b0f9515ca53b8a861baa2cfa3e26eb39813f7aa328f8ae0613a288ceb3d4eeba9a6ecd58a1f175d555984448e38bfe3f1907f5a31644fe037042a4d6cf2943cd9eeb5b)
(pk 9 37 0x3e160d934d50d3cf38b5b5a6161e0b9b593a4e955f90eac15db5a5c268980bb94a3124e773fb76dafb15e4921cdcdf62d8792e3f07c43e541349d8792e3f312d3153766d276c112bbba5a52189359dda6df58792eafc719d606a55c7592a0faf255c61e5f0a087a4c972950f4eb2b80182a689bbb5d2551c4d224dc053884e419890357abf0c3adfa45d8083e16058a96278231baf06bd249a93634693c041f0aa9f7625da37769be1e5891cc055d376678aca8537f1dd1c2725c49dd84d3122a9529c731351cd821d653a129f8226bfa377df702c7beab677fd5702e4c572f23f2d835699b04c24987c2a72fb4643acd60d9767c35899242d6ca746b45d8086b4d1775a2ba74146b75e25d1c959f13837961ac7581a8158b7d86bf51fb5ac5a1c9206b2a4d4f9ee45a6278a0382409dd88a75c261822d607940cfd80d850b62c8e8a874f9a986489bce5d326987c6a6cf2aef)))
(br 105
(pk 7 26 0x2977ebadea760896860b67178cb6b4fa86ae53b9b43fb091c927536a2c6d4905fbc9ea2245b76497291df62b6b21e7c3bca34fe476bcee4bf71b7d51f115927c3e2bae8bad6ceb2eb47d0edf56d163a9c330c625ca72a48bc867715e256fa594b22bb2dc22746a282ce21fe1c06e125925be8c9ddef2bad9ef5456fc162765a9699f74c89125850d7c3aeb0f7eb95bf6d08b5ab537)
(br 120
(pk 5 16 0x4989ff727a3e2967915d7f0ad241342df5bf1fe2a344e6b6d)
(br 81
(pk 6 23 0x4925daadfadcb545912ca2dc2cbcb94d55922471148ff2a53d28870a2b88b5d0ba445dabda0f81a4e53a6e2ed7e9f7084c849f220fb2e34b615)
(br 91
(pk 9 30 0x1ac4bb7c1bd50ecd3b85a4de894a51f702b35bb7ec988b7f17e57e967a9bc5faaeff96d6a3f30d8bb1177371d9afd25a0cee493d47ed69b9b5648e0e22dfa9bb8283248bf3b85a44c68de3f2695fcdc2a6b9f296281456770592e45e59aa8d24adc6fb505aba25cea151173e4f3f81cef1f81f8f851d6c7cd4dcbfb8b507870ac13dd8166e09a39bf67a6e70c5f8de2d1be3445cf9be52c3d58ef37dbadbf4543f28de55c1ed227bb69fa6fa510e9b81b93a2f56dd06cb062497f72b838d828638696529dd071a4e3588a95c14f88cd5134220c83051bf68bd16afcd7b8231aca2de6e0f845b7d832ca2f17efda53842c4d41c99084345af456fe41bf46fdb8bc5f83eebc1fd345e22de2d109bdfb4611637ff44496a937b34a356512723937dc70e355f9ef3e02c1f51975bf55bf68b767725d5fb842d6b37706367a54226a1c543d5150ea9d54f888fcefabb16324d135bf68ab6ecc653371bef45e0e1bb450c913bb82bebc970e62b2e9bf0341fe98c8e13dab58a25b94fa93ecb8d24dfc0b448549ba7899731fc8fa28cfba5ce3e6b84fb6687c842a836edc1e5d3)
(pk 8 28 0x6b2b220488d2a7d1a278cfafc8a94abe084461afc5e097f33c9516448fe1f04425088b952491609ab14b7ed9194fb34de496782bd16e0aeb7fdac84f744a55ebb42dd16c311637d58291f7aac8d945a39ee6df6a34574f986dd94b449c13d16e08948941fb88b21e9550f6798647028752b61e7bcf9641f2489c850c3f0a80fa0c1c642d7fd2bbb15813c116e9212f76c31afd32c8146df72728ec956864c1bc8eb49fbad9e51036981c7135ad84dfde10d61605adc7e9f13088976b224869f0a822e0c5790814884c860701bd7dc1107088484da6fe04a5a547f5977))))))))
(br 112
(br 151
(br 102
(pk 8 24 0x24c4c0efb69cbb0690c9ab126f0b40be11748a6e1bd74f9b5daea31225f4d0fa071112f3937174d7ce42952712e27da738d66d5d27a504c97499bd3710c15aec45ca078e6704e13b8ca147026162509e6279c77d5378ae3cfc24339d0959ce6b67934d6fa813aae39c339c9fc121c6489c1a539f68ee6b7397d54ceb4587747d2edaf622c22b5e75593ce7051749dfa139341c8f4e22d4a05f384cee01a5c8e9523)
(br 224
(pk 6 19 0x2889b3ed48b37956da86771592e6de735c1e473561ca7325aa4c849a5e5ce335f89244a1e5736ae9273e029846107b5c9a42da232388922277b)
(pk 9 24 0xe14e27a65d21309bd0e5163aa539acba9a1c4f66426ea913566e08b1e729f749213486949d6b6fd733baa50e6f3d9386457e4ad289b9daca773b82842fa466fea813ba0cd28e653d5842d51be9c9e490e644efdbafc330b6731223187053eaa96eb6e2343b9c44666f9e678d37a934de4df3f550d4d5a5a735795c71ef4803d4b4ea962d0e4d29888cb8e27458956bd9248c2cf113b8acc40a32e3a173d1844979f0dd894173ae13d51c8b02ea937d94354f8642423b64ded36ef54640986a07316b73ed3d4ab7a824eeb56b15b84cf5f409dd12ea569934124f18d3b94de649287014df1915a75c2846b6983cd302ccbd8273e7a86f6b4e9c3e24ddd3a1dba0704ed0a645a94a988be129765fadf5ca95296acee4ed1a310b2c4ea20b2eb7427da65b103f9ce131aa4de32496ca940e8773825a607a7e6e5e22dbb6ab9475019253e67b5a55ead55a8aea74593b2ae572e2287355ac920f2689507f047b15a100debae12e5954e649a6fb55ca6b4a828840492a2cba87a5382168ac0a434f9ec9c7704dac57029779c6f6c81dce5d4f9eafc30343ed1572b3793)))
(br 106
(br 174
(pk 6 19 0xa74d65909d5858d4fa5416df48556a2fb4d3a92f55ae77b161ccee46a061bd3546c59dcc92e01faefdad31)
(br 166
(pk 6 18 0x2270f9310f2abdaa623a8ba5249afa778865d777946b6909b046261dbe9244dd703c1cf7e6fcdfb5a982daa91923edfb5abada993bbe8941a9767c195df7)
(pk 9 34 0x7fc0f510189cc5c4b35abea274bcc5eeab90dba7aa3a0da48f91f6bb51f506d066f4b8597d41e42648d4fa8daa0326efc7fc89435216fdaa03f503d3ecddf432ef5488e11cbd2f329526fac39ea3bca3d0fa779bcdf6b432f55d6aaa50e7a83f0a3820b49994f175d114a9c7549909dec5b6404de4f2f6bb0bc9c7933e9b8f1ccaa50e4782c0ce39160381a1d07b437a4c45faa5d878c16fa6a943d2fae517e93e7c6faae77b6e429fa528762cf519a712ee3e68ee1a2324f4a7d526aed287c18653f671ea3ca5fdc93e50df9f3dcca688938932d737a8dca3caa53e4d4bd305e4983ccb34c66106a55ca4724e7dbad688c13750f5a72788cbc4acb0351d4f56257eba2752e3e7075d3e6d1d59662d74fa5cff9c13344320612f1f6d258964ae1f71bb32da1b09b4e32624f6c825ff30bdce0c7c9d47dee196fd171ae491fd27bc193ad4e2743c4337e652a2b420c2649e2353a1cbcf5d507fd84901a3c9cd6f3ff7e62eaabdaa1cd755480601ecfa63aa7cc5bf174da9fdf80d40daedf4c4528fbd534ff86c30ffdc490a9547aea1cc75549eb0e0fab)))
(br 166
(pk 9 35 0x2103c6b17575aea95b4854b4d78bec6b9daccb2b09f8799cf15d996e73a87339f0a8fdf9cf1f10f3a921d596452291dca8f46efccb2e9903b9dae8780173d564f6175456d63287e39aa07a377d005af74492ec999e5d287ea81fad0df2e994b8014d55c51972b490a1d1f49a348a97739deda2bcf91a805d55d358a584395166324b348eda4bae91f4ec9a241ce83458b88af5d71f27b6b34478783375b58959e2bf70ae8fa7d89aa939b86b190e663549df7586ae5975464581ec30ecf0ea9a192744d1bd168f738cb584d398d6567af5d647039253e7792e872277e199303a9b5fad69d4d479de4befc65a49f55a3da59e0d413492d79c62d52ab3fa4d35f6de32e7cde2b3609ad88c41def14d5269151fcb1481ef7967913ad23c163bf39864755c9ea1e436d46a7c26613dc1e9303cde9c1083d1f4eb54924c4ef309d4df45ef13bf13bbf47c8a8da527d390c05ad30b73e81a9de2b25cd9c9b3e62319b86ba51d6116d68f0154b5a779841e01e5d53551222a7e9d37309deafc97159adcbe599785234ae4fb2e4ccb5dd7)
(br 171
(pk 9 27 0x6b3ba1c9a44b2ccf47b125c8b09fdd1477054fb945e02a776b79be42e085142b839e8fb76cd275c325c8b060292ecd87277f46f6d22e4cdbba6790935dc07f29b42ca66d7e91cd792ea51c19d4d7b9164c787c74782d3e9609cdeb4b1f43b4ceee523e9723a7d5fb7649a12588768385c4c49d2b698c4898d2741e0b41c4ff705a7e6e26e15dc6b2cd7b976d37d07cea3c93433820ae57b82c2991f074597e3090ae3a94e56f12e8b2244357fee33e541e136554a5215cdc03eed4a8ac5fc44842de9eac27e81e8b24ea9eacf4181e0522d4afd47fdc4dfdc44eac69be82c2d55c0fafc3566e232f2b52972e0d8759be4485acb624de4cf50358a311251b378702c633767a59f6d60b40b8dda6fd379f728109839ec3dad438734abd51e0915b49fe94c2a494b1a01707aa32b767fe74f595435038bc81da2484feb26139cfa6d3d49d952723b94ee45a8d9643c4699ed74bae22d87b4c1e3d492e248e776eb5adf9acc3aa973d47cd753b81e03876981409cf0074a5282b952add91dac0480a9ad68745fb8fedf895ca6bc0a8fb2e7c6dcf5d44be9b5d8547d6a895d)
(pk 9 23 0x2f4fbafc8b37e13d0f454dc8c8a964537bd76bf402b6e63bec844e378c18f287a3f348a31d281e4ba3c305b4cf6f25aa477d9c45fed5cf534c512eee29287d7edda6e87197eb341cda890fe026fcb1892eb69bb0791635bb8ae4ccd4dd524b55c0465b3b4a399e93e50f5dfc503f9c5adcc9bb78ee0a07b9c234ba292ecac8aef1bff48e55ea4a24be5f70dfb43a9924fd4d617f28efdd8d76a03818673ccd3592eee1373cde8749b2c0e4727a8790dcf373762f0166b97f4d9c557fa8df6ddf6064b739af37193bc1e1beee65cdd44ef25dcafd19f7a30853c03fa03fde4d74484d7065d807f53ada4e9d7711ad5be82c05fa5301e2d01e019bc19474b8e4dcbd027a83db47f8f2f4f988d1ed9e944d4bd5234b52f32fd429c7c894eb7dafccd6d4198d96ebdca17b940f41f39bf17a6e169c341bd5beaeb69739b5f6e712a345f9ecb777939f94ebdbc6b34f39bf4ba34d204d5da189278a2eb6a6f7a80e1c25e6e271952803eb4483da41baf1169e2382907ce25dde4b119c1fd72fb8f5e093cfe0206a07b6b9ca98308f4a1d3e9b86f89)))))
(br 105
(br 224
(br 171
(pk 9 32 0x1aeb37256b34e9dc0d59a8d40a1d6596bb2e6e318baa0ac838d729b8167659afdee1944a923ff284fb4448b2e86161a6ea7d515d8c6bf24a3e5e6cc0a5393896952f98f2ff8efcb96d7526fb387594af9f7395748b873688bd8f7266d2cdcab5852bf08dd57cc61d76cf4c166d28e7d6d7fdef2c3c85754fa4c9f47fdc3b6ceff90d249ba3e9f4b0c4174aff9096d7549924619fd7125ecd75d23e9f1de56f2d9db2b9751bed52cd7e644ba9888aabcdaad355ee6113b7d1ed2d4a7bcdf0a9a26e1b381eaefa38b0f4394f66dae524e79ec8b47d852ea4dee0f135aa624f9755a2b52c5949128e28f912df5855281e9bb7c47d3e59a71b49fe55f83af2c8914faa13fb97aee4d3558cdd850ef5c9b91112f6155ef6a53dd12ba1bcefaa22dbbf73d83c189dd8c7379751a93988b87139dcf79ba2b9088954eda5eb902e6e3b1ef5e4c61116b57fdc81e5d3db3c367e124ee3ca35ca295bc8ed2c24a25374ea9cb22bb5c1e14ea8e262ba9ae2583cbae51f836e5c71cf33d754d26f0e13bddae07b746f0922c631a6169a51aee8be5753bbfe493dc51758781e8a4598edf5)
(br 166
(pk 8 22 0x15af6438f67bc5493dd7457cd23895b5f2b305b76d2ad185ca89196e56abdbdd39b3c32ef6be1e6ab5c89fccddb5cfc2cf0f772392c46fd538bbbb45721da3c38adb326a9cb32fd4659a1ddc8d7db78df3f22a599bfa7e919147e2fcddd9f28365b34d2dab465de0c9dd5a8901a965ec2efbb8951becf70fad5cf1f9f0f65932296abdc7e392baa4ef08f6632e1e2979249be5b26875a3e7b1f8e5f7d9d52779667c3534dd71cb5f3d921dccb94ef1192daa3bb767e0f1ddbb30a9c963541eddfd93e460fcadc8f9f7473772737)
(br 121
(pk 8 33 0x2971e88c6ee1dfdcad26a1d40bbcd18d458472ad98b4bd4c28e3b97e1358473ee0fc6a013ef440c611ee5fa892daef5314772da9ca46bbad6e6394ee52058c98d067f54d4651252db68c79ab502e78e629c7bdd54315e6f9753e7b57e6783cb372032bf32eec585fece5b1dffe871345362dae7e3bb34c61209737cf54ccf269fce6891f59913ee2ca3566de318fe1231824f24a158fc3e269c35d66fdb87b4b36ee5ef1413cfed12c649a77778594b6144b32ad0ef8fa7d6607824fe2be509ce433372cb5cef5147fb)
(pk 9 30 0x7293eba07947dc4b23a8b4b75462b5ee64090334eec25b6a269f88f0e7612f95b5376ee4c3207de876de2b465924c9fd1a8a5ca256b82477865351aa2f54fa5bd813ce7aed0ecd7b9cad6225b7a947b079ef37012479e19b51343b7bbbc638a6dda6e7ff603c1d87c7d87dcabacf9bdbe81ef69b9244e6ef3dee23fa9a6d5274e3762759b757a6f2b48eb6138acc916e5fa065a762049bb377f62732679f87f8533e1dc864b947248fb0935e8755cc472965d6ec728ead18634fd249fae40b56a1aa8d1af6384b29d24994ba30eb9af0cbea22e0dfa7f69f4cddd8aecf63dc688c1e03cf726112afd1f6fa5949a0505997aec5b38864e2bf61594fa4c9f1327e74fe4903c3bf723cdddc01812b6baf6712d7fcc6d2231edbc7b56a1cc20595af703d7a2a7459a8d771ef7601ef687e502dcb261dd8b76a256e784371deea28d77b50ec97fa3096aee0359916692908dbcdf07d2656a88efba1fe2dcafd25b9b9acd4effaae4b11bf56a6f8c73d1a0316724b16d71fb93d7895ca472c8e411f39ca3504986837eb76a9935ca473b0e5de8db71653e1f6d0eb52c5))))
(br 217
(br 121
(pk 9 26 0xb0b1d8a40ad72a68ac484a725219abc2df83f9ba28ca44b7e54c4d312a6cd5e8e2637e937abcf4f8c9384af618c559860b7ed77089d1cb3c28c47127def699e47490fe7b318ec8b2d66256fdaee1679244fca30af6da4952b3e3422ba0a5cadfd3a3e5d3d90d85224618d6d24814d735dc3aacd029248f7ab33bc1e2394a831dea6ac440f1352c70924ebc8e38cdcec47e49c3878ee5cd2db40f7b048fea6d8a7d991343ad5a7cee8d3862fc167e7d91d3eef237f427e5f733cee06d8b197fc0cd3fd33e6ecd3549cd3873fe326147288ef3713bf366b94328e668c818dec910f26ffb6614d15f664bfe54d376692cfdeee46955a393fca194f959857782964eb8496bd64429a327f42b6230f6bdcff82ab447c03f96cdff7ab7ecf1deb337d6a4d1967a35a6ff9cc53fa5b345d618bf5e8acb6ba814c61f)
(br 106
(br 210
(pk 7 20 0x872fc8a4d56ff8df4d3e63121fb69a9e1422ee448c2b6acfa9f6c597d43992352cdd655a1c65fa051f90a9347cee0ef164574f5452ad2debc9f197fd147e7772378fcbd7746ac588d520f369dca44d038c77ea1f4b04c6cd728dfea77a29f33258b391903)
(pk 9 31 0x1ea2252da64e62fa44c4591d46f22a3144751668a5f6f71f9917d569442256824dea701f671e79446326cf1a4727f688756d58ad0b0fc969856d0ebbf158443e4f8c493fbf27dac644ed83146d07118250ea28d23b2dea8b0da305eb26ab12d293de4222969aefb9a64b149348edab612f0aef67322916060e9d9ccd30361e44a1cf79f772bd1148955e033de44fb59600d35eafb3bb122496453c8c4c91a913e67713c566975fb0c90bb3bf33bcbe9b39adafa646b75915ebc4b3c80c6fe7c89018ced80bb37e4b5520ca59be7af54b94ef139a6ab47ab670f80cef0489cc89ca56b6a9df633ef26cf56615dda980d51f617dc4d5b3d47780cee2b1823543e5b6c115af780bb03e4b5be9889ca48d464d619295496cc5c91a2536ac82c8b0db3e944458523ead258c489473bf2bf46865c8e795563f360988ec4ea77bb0f8a47c3611124ec8653b0a565d18cc113ac9bf7bed3d512711aef5d9cee87391c47e0f03ec291206a2903e3bc9fa81f8709b14c51a87035320d926ab1f90a9cee0f3d49c8ae424c535e0358756b6d2d))
(br 101
(pk 9 27 0x471a473bb764257ea59ba7c1219e22c53452e482456d30fb0a5d1966a93acb0f03f3e26ae84e52a56b49937f70a5c95a2383c5922a395a07a4d1a92308b21314bde6e194c2295d62fc32174a6ee14cf09394981e56e684de360f5780351a68d646aaec546ff974929f49bdce4ad03eacef11f2966e07d599277379dec5bd58dbbfd0d5cb21b103c925691b4a0f94e9613839376ec24cd05a7dac2ba7c0f65b0a7243248cb6e4b07d4654c0e09a366164ef7bcb4dbb15d376b9c89cba05b581e49fb04f38cd2727d56ad23a2a942915dca4d97a4c2b9cd31115a9fd539310b02d6c9ba1abf02fdc0f03e13cdd5f81ee714ff6b307ce1b74c6d2388ae6f05bf4ac9b91c4e6b15cba4911a295ae72db2d640795bee2cb0ccbc2a31fab66a8c79a7324b6078ae0928a7c560b04887964d7c25d4189ce45e50b0a494990cad23e03d215b3fa62b7fe59b4fdc2209fde5)
(br 96
(pk 9 31 0x52b92fd55d46074681e8b5125b34dfcfacc7f4772b973497bbb15a8e6f0ca2c7e73fca35d9ad74c6ecc9499e6eecd8bfe04a7cdddcdf645a9552f72b59e6f513e6d223b4b3dee6ffcdff870c91653b1317bb615bf0c948c797fc311cc4e5fd35959cbb4cbadd6b66a93883089abb969c2af3fa1764310f5e9797eb106cb629615bf5d40b56bfe6b6990f2645f7ab21c1155eef958514cb296c4e0b18906c52459f97a2706d143f1bf174c2332f72d818afc16a713bfe44aa5a7d4f9bc7ff724fda4c2b56986ab2a51c67d3781e56e9bf42b02cbad1e7c8902f3f4857e669d87bdd26d32b634fb2a68a7e0fe35bb037703677038c88c3bde8fdbae7ddb689697a23221824b19f560acca7f6fcdeeecb7ba7c651bf63bad8fda5d33768d43e9323cdc37f3b4aacc4afe6e69aae062373c0d51201f299e8b156060f394eefb113f26e5f575bfe5b65888ae617e6039fd7)
(br 120
(pk 6 19 0x3bd5fefd849fc924b15c0ad7b5d3e6ef34615f632cf02d9b5cca44870fa347f476972b9dbf)
(br 92
(pk 7 32 0x62c2dbad4ee6f708efcb66aadfab21595c2bc381552424903fb5065da76fc8aea3113023bb2c8adce73935ddaed45fd7b1224aaf5bc8878269ddf65937d88fc8554924aaf2248ece036fc1b09aea5d2dea89c6edfdfaabf71fcef373f4fe9b82f4c6bd7137abd293)
(br 91
(pk 9 31 0x7efd11ad50e6aa6b355712d149642d1f69b95d7e1280e25fb25e58af9cb29e19dc6af3a6e25a0f994c30ac2c2d2387157e0b54b5e739923e6bd2a0e34d7452b91144ef9eb608959dc8e0fa94714696522dce9b83cafdb3a4b6a4c4582cef238c96dfa836fa3fbf5caf51903c3adce492b10f0af2c8fc6fb9440fcea8fa1c43cb2f5a538616ab88e249d525b690b2d26d7271b7cf35e28cacd0e492390bf52626356ac659659df825239862b9d5b5f8642e76fd9627089ea0f8f9b64dae325b2c83eba13762e741b35caf796a887857ae45ea458e562d78d499aa4e0fb7e496d2ea244594695560987c11d55d08ad91c5623d7e73b54232381c4db4b537a2cba615d4cb5284cea159933d6fec11d144d56fd22ee51937ab944e55fbb587526faa1c7dc4e1ce4a458adb51a55e682f55062af57fa3548cbfa51afde43de4137db597755eacbcf297691d641bf232589dea776b03f3e96826f58a03e4cdfbfb95a489d3)
(pk 7 16 0x1fecdbf4381e07cc3f7bbb3a5259ea0f02964d647ab1ac475c1312b764730d964487e0f38b48d6da476ce6da5490fc9a03191c44b5ef2295ac06f77ae7aeb6905e98d7ab2b86b5d643fb91698ae32b9cde496946bb906618aed727))))))))
(br 210
(br 171
(pk 9 29 0x4b05391753eaaf3dc88774d12d19f6d4c28fda6a34badd3b9bdca7b3903006e4479714a9bff29c4d5d0a6e4857fcad519ecd4c448fb59a6d7d9f9bedc9344d9b89a0a01d29cbb7bff0e4dc5d56534da8e72ead3577d22472c45d389ecfcc887b0331246a96df1acba57faefcc361dd89ad661ae7e9c72ba26bd9abbe9792cd5a43ffdae39a525a10e7d277b946ccee59cf9aa576e5cb223756bf43a689ba7338a4c9f224fa59beff974d67b224ad8f8566b2ea1c7cd5a7b02807aeff92c05475f4627277259f3297ddabcf659379be6b8a7b94ad6873da6e44be444e41bc29ae0343a4c8d51c1b3d9741e6ec9d392d494df29cd673372af4606c9dffbd0bdbcbda51fc0707a2cf988b68270de1414a6ea5113e77ac2836df57d3761c59149f36b9ecba9a2cc53f376632381d9a2e8e2d5775d45d3ca2934cf870174e5736939ef1f658ab97b74ba3b3ff37d715f83d3765b10871aa590f4a43b37ec62a56bf5)
(br 166
(pk 8 25 0xa7ec324611b1aa466fdbb9bc8b1651c773f047b76af5d4defd6b81cc6a951c51f632fcd85bd7291dbe038df6699c5864472ea7cf988e8a0d48b59865bd1ae2db3bf34dcc6776baa57b758cd779be7ad4f6f72ea7d0fa6a63bb2459db3bf3549bec5a3ec2b95152ca9e5c315d78b72e2932566c2bddde29ccd07549fc8b27d8d1c2ffedee390788e32cf5d5cc63f91f9f207a229ecd6a3f73be68c47771ddbd3787)
(pk 9 34 0xd2655703cc4ef059b240f37dc96a52650e778fcb30d934de17fa873c29613cdda44d39471cb764703dcf9aee1ac967b05becdeee631e515fa8723b16f52680f9d2ea94efd5116ae7a8fd2d3752eb80f26efd724b17c690e4a3dd6a137fdb3a293706cde7e9d2e80cef26bba347b4712bf50f4483da149dcfb45b9dfad55eb5d9eb53de6eb9934ef231441f946bc4b0b1669615f9c0a837e89ffb317e9af3973a4def3730a9ba1d068a70faad486fd31b34f7070b26eb307a348ddd9449a8e22a5bdbb885e53b356d5ae83129fd757ffece12f614df62d0e5d3bcf73f57e8a3238b2c10f54b261815ae44abf9bb13edec621f1776896b3471dd09668a55ddd5a2ca6e628759bdc1e5aa292c647f3e678fc199b8fddd8b2fabacb38a873f91dc966bad0e62cb13a2b0a474f9cf284d7703f926e6a8b39b95aea0fb681e33cec5603ddccfa203cfc894507d1bae4df2c25fdcf93e8e3de3ed73bae81fe5228ee5ffbf20a7ec1c47c0f5d6f511e1dc2776dfb3f908147edf5ec776b32c17ce02ff92b0b40e474682f54d3ce83359ecd54390f664b0391c9f5e42be715c9beb81ea513b11dff43bc392d6afdb98f68b72b9a7)))
(br 203
(br 171
(pk 8 20 0x116093f90e94a53b00f5d3e12fdaae54d96256b8591e6e4fc51fddc962cc4a474502fbb7e9bed11243824decda526efed77fdcae466ea90bfe433b91db4ba9f11e1f489b26438ef37078d65d128f28f92dae8ac2863a6ab435ded4d01bd8fe09112b4097b21dc80c4dcd4dccd2a6e555cde761530b7708b95ff66a6eb32ca4c560f3f0cfffe687906ddc123b336951496e5f5)
(pk 9 27 0x163ed2c0b31e7419fdbb4dddc4a19471ec7f0595addaae4b0fed4c30af357a477712b96d18a6e7b7fd0e5e45d71c3ce0b316b895b48b1791ddefd0ad77238def69a310b28bf6f7ea391cadf28e13692bd9fd6a659ed6a2bb7e44b68a4fb5d31d223b922cabb8afd0f877a245077b0f9d90a93e8a6729bb8922d18bf01d2fecc67beec16c3e0e5e251edef7a12ded127298bd462768a8e5a80f3b2bcfbdafd52d387b03ce5bb41ad5a4deee31cf79e56d936798b0580e22b13d95aef1dcacc59f8efd7fb16768efabc0a7da2c45d5c45b0c7792af48a5f53755cc6b34b024a9a69a5454ed9c0e539ce680f6af728a2c62127bbbc2b5aed3546cd395d6035877b9be7666bba380e31ca9b48ee4cc5a2fe88b288498f3c23fdb5d5714b35aa3b26b6717e6349f5abd733bc7e77049f6b33bab526cf1296bfbbb14f3e03812f61f738fcfb432e87e09720499188fdac62890273c8ffb87e8707f291))
(br 42
(pk 7 22 0x1f44a4c1e4d21678ae5688b5c26da10ded878759dd9715ce43b108d986bfca4efce7272cdbf13916d773b481e62e462539396cddb94991c1f9b8e198bf41f4991deae53daadae56b6b59fa3139f95596c451694472106c960f8f74eb331138a587a4c3d87f954a07886e459e73b)
(br 56
(pk 8 21 0x6d25a88ad3a9b9cb9c594dce41e3db1175bf4be942f10bf632ace2e89a5903c1f3bcea83f90fdb8aadc941a19b575bf40d54ae77cb4e29bb5d6e73b11d759147644ab38e465bf2cacd1a92d0350eac4885fb769bad96669dd644975996fdb45de710dcab43b15a64895a8adab98bf50e1fb4d0edc5577eb92e12f15ac617b0c3f77bd472078aee10f6847ce12ace94a5df462e477649b5160788513446aecb224e77e529663f47dabfcc21b9873f3a237dfa0f975305f3ea514b07623bb72ad5b5f61e7e50e777b8796f258de463f339e1755a476d739c9fb4a9be9)
(br 70
(pk 7 17 0x33d8ed7eb49874e7d9d8451cab197bb90773e4d7b84565bf73ab4a203fd91ddc7ba94e4ca56af445a9f694fa41f290bd0f81e4722bbbf47cba56b0a057250d5b4e183ee770978abdb262e9c9bed392813b1cf6588f663ba4877a1debaa5e1908b18a115d0864ee4595983c7713fbfc99e47dab669345f8fc0efd4994776d2e7e5)
(br 28
(pk 9 21 0xdfcfed2ac14da1f13a3e8564d2b53fa655b77063bdbb55d15262313a18ba2f09f36746d55c8f39ceab117709a5fae678bdb5c877a2077b2aed5683195ae8b1dc4dab194dc5e59b11dbd4f545aeb4705eab9af3191629be5a6890c4589c9bb49307290ad418add2cfd33129eac0f7b80fb99adcfca72b6aacc4ab83695b1f6eff23beecde51ab03994f67c8ef5c4d5a26b9c9eff4bc66a94caf76b114ca46453ee9f480711ac8654d390cb56fd7b8ac9bbdd4e72abeecb2c18ee8b0ef9ccf21975ee569a5673e2ea581e2f73ed229569acd324e4c45ef71dbd48b471c30e7f4be4c470bffd22e9269ac83dd9140fa2599d9a78501f5643aaf3cfd03c52a79324da56cd3cfca7d79f256a8bf514837ea8aaf3cf64f9a5edf2df93f56f5678d644a2d3a4ef381fb47bfd81e1955a8af573bb9ea4556a3957260388e8acfa269997c934f753a5b9c0fe567d)
(pk 9 29 0x1359ab373ae69b9476e9334a48fa07dd9a50c4e6cfeab53912fdd2623bb8ef9e3bb4cd6725e1790db55c5066b396edee4d22c94de31a881ffa699a79a07453588d288ecf5ccf606ddcec0f9447b4f87ce47ecf0ca6e998ae6e73581fca116d239185e22f3c638a3c331e68d6852aede0701fca3bc7d13443da4b03d4a2bd9eac036d09fdcd79b8ba0f35dc8c98ad9854dc09c56b027a57b9bdaf3cd7078d58af52f272faef972836bd0c9481ec4f769cc123eb6128acd64ff2b340edaddbdc8b722caeb01b5d1f7ab0a07bd9ae7b91f62dfb5cb73e6b7c915c9af8506d9e1f1aadaf6079dc7b271145679cae54f261ab668adfcf894d77b36b1614d78f93e6bdac9ff756856e7238b227311303d3ef73d5ec52b14ddb4629b87dcfa4d20fb3f5c6fe2b936701ad8e5063f56845facf15a8ea2419f90fc823f639f92b4f647772f46f077ec98652cfdd148a8e5387c1b29f9cb3739af568ad7b499d8a77c9ce99a696b981efb2d6ac07e7b9c035be580bb67d)))))))))
(br 91
(br 210
(br 151
(pk 9 39 0x1e7d4dd6dd521526c38f7ff11dc88e83dafd07c14e1c9a5e2362c2987383e7485467c312d3e6f741974896ca2707fd49b6a2eb7c9bd118ce42d7fc8ea207f1c65f3bdce4c8eef56b9374a4c7722cc40aa231d73d8f707b6e653701e46c58bcafdce2f3d9dd348703c54337580f196dd0e15559744e727b22f4870c560f0aa6ec5b5c9adb26de0a638ec6ac4a2f7bb979b9be0fb6a885264628701da9773c26d58bc64959d43a4fafb39cbf1348e9432e3b9d44c56aa94dcc687239128b13c303518e1696416fd1d54afcd6a4293658c9ced69affb347912d5d4df2ebdc4ddda1c44d77231da09e3ef67b9351c9b989f33dca8069b83c32be90e0ddd60e1eaeeffcdc1de59908b5d374ad28d726471af4a849700f3711167150541e2eb378715fbb93a0e4590a231911e73e731ad0ae8897b13)
(br 171
(pk 9 35 0x628f81ea93e6153f67b95f69f39129098dbb2397587459d2748fb407fbb74dd9321cee83458eeddb6bd99e3e73a4667a5bf49ba8b975d5b5065d1da69f60db3dc17285416436e8c52c8ef57b8ec7bda16b862151aba975aefb3af25abf23534c645b75c713507fa3ca1d9af5a512d9e4d289fb6a95377f298c60feaefb036d6928d7e9f5988aa5ff34c391e79455d4a2231e5ff019f343aea4b4d35fd4a2235492c9baae1b77235ca2f3912b69adf9aa5753f935ea4b7b6f089c92e7f2690f44beb5c966b21fd48f078f78fb94bddd89c9ccbe9c90bd49ada7e00d3baa931103d752fa72da873fd2944962289294c59af74692e38bd4e445967db2db5653e7f439ae0f9b839ee7a94a068a87111bc5e1693e6e65b962b31ced1dc9ad71de6f3e1b3d1114dc153b9fa1c0de7b159b68c373571889cee72474bb112fc314d7fc450e3f35d0dea7713c9c62650291d67a44fea8b244d77284db1a029af6d17e16a34453e772257401dabf5449737d52ff8633a7e224743b94e55d397dce5660ff9)
(br 166
(pk 9 32 0xeed6a1f49cc4b27dcf1a5577766a5b976dc73eed7366a3f6afd72a8882dd5d6de098958c19ddb9545862ce5aa35bafebcd564b2df86fd498ec85ad0a974e4d7ae3ecbf37b6ed9dca561ac4e3c8f5198ff31eedecf6bbf37ea2c4e6325ae28273779bd48bd337538e6fa267ccd4dcbaa515be22b7c8a46a96b5ba6eeeb0bfcd5d4fd6f5cc3344669937da8b3b5cc64bc582fddc77a327b164138e778fa89163b8662b791794fc51813e3b675cdba42b9628bf2fafcc658a89ddad0cb246352e5c52b37bbbc31b79058b23f8efcd75196dd01f537376c5e6b3cdd6dfed3aa2d9d46e587005a16ab1132ebdc0f391d4d6d702a3e8e0bf43a3a8b6e19a334b18df773973976a6b346a7714992ef1bfb391ede319dd47f471d3990ad69ddb3b2c75598a4c94b18e79ad6dcfc9f9bfc914e53849ce3c45b79fcd9f34c67751c38d9f16e5dde456b5a8d4cc9f322423b146ad754bddf99acbb7590f3723ea92907)
(br 96
(pk 8 29 0x25cb3078a40e03eecf9b9c59d737e6d71ecfd0e3f4535b9706d3acb12df332cc8ae150e6d7773849c52233d8ee8ec5264559fb8f7b42bf0a8ae8d65b1278c4c90c4e0ace9ad26ee9f6d9b856d7a51ec7cc7e17c3be48eee294ddfc8759b9c897e88dae6b1faebc59bb0c79d6632276ecf67f66bec6fdd2d4648ddd0e6ec6a14b19affa50f8a3b83836c5818d659cfa94c64481cdf3e69bbf362daf75)
(br 121
(pk 9 35 0x791dae436abc06a23f37cdcf9955e778df1f6fa32415d673fa9376343a289beba3e2f6bb6691ac5739bc0f057d715abf45019deeed94df1359f964b91eafc544da23287fb1dfca4762b30ee071a0e6d5f717b05db9d37053ec1d5dc7e61ebb7f06a8abb8cbdc2d6284d7677857687acdf5c97239de328d3fb6bdd123f877d72383eea479bd8b47d7514cfe42a925b3c47c4b0a80c5747cdd89fddc9b8292ecd00dad7a935ca7e0ac6b68594d6781fea8ac5e6fa26e127cdca5d942b8f84dddc7faa05152d43e7aa5d8b689738a34849c15cdd6ae702aeac592e8d3fb6a241beeaa3ec49746b6939127f17fbbfe354ee064bbbc47acc9cef327bbd7f4a4e507eefaec8962c4e6ef4691db44b57543bdc667c477e93dcacf5a894aaf59bf0c8476e71fa35b5a42637ddcfecb30c894f96456d75d)
(pk 8 32 0x992e6abf82683a291d7588ceff65e9f85e524ebfa3c16c49f976148993e933b11ff53ebc4ba741a83b07d653fbb0ec26ba03fe85325323e71a877f538903c7c4a778b3152c21c7e0c4592d3a849d057b0971fd2feee611f1f9943895ed66056f0264b622a18b37551a054f9f6fe939b80a316acdd266b2883a0cbabaa7f5c22a3e03efa872ebd45d9f2141fd815ec2a6fd20a7876a9407191064dcaffd58aea051c4f676678a96a3f15dff5e81accbac389efe5d1789e7522c952cbf4deba80e743b932bf32ee03fb83c2d0de065625fd7e072151fdb49746b41e7))))))
(br 203
(br 113
(pk 8 22 0xa29bf6325d7b12a4c6b43ad476fed9d57518bf72ec488649e625e095ec44a47b018bcd63b25ad8fd28d893c8a878bcba493fd98cd63ce43894543f517fc850a9747955c92cd178adfb4a17a4cee4e11df66343eab7622a27f35a9596937a8be6e00ec48a104567b3b7e42772564dea55d8b3bc668783c6b19baa22875b7fc2345fa298c8bd479e07d4b477f79499d432f51ec3e25f7ed74dd661573909decf448f5358a65eb34dc2a9f111ae5e0f1d9dc8edb)
(pk 9 24 0x668821f8e5a31e05209bb4783c88474882ee23d04ee2bd7aa225abb10b4611a5e710adb3d8effa473184bbd6d2916e5ab2d4bcab930fff6776d1df8417ed7c7af5731df343bc7c96cf6fd15b4e4f66bcebc4a3d92e4d04a9f442d5d28656d23cf78aa1e7245aeacf227dbbf3915f98a5c4af47903ce5567f168fee7693341eabbef9422c9a9bb3c8d109e2feae67f29cfe956626bdb28540f0892d01fb58b5170b9cf526916647b168182c6d5b62d5b645ab27ae6417ea94bdbc313dfb8fb7a91e6477477e9d92cc5bd6eb8f90f4791695258ea4bb681ed79316d7d0f797b034fbdd7a4b22c7bbadeadafe055eeefddd8f61d9dc5322c1f0e3df5526837203d3e41d0fdf8efce319f6ef1462e351a99ef6749924ba7383c875f5ee1e1aeb0fcb8a5bf3598b3244770ca3927bb6b9366e3f51629a3c7926a2d28ded2fd31d58ee5b1dc1e4b52a6ee72f07))
(br 113
(pk 8 27 0x3b943d9e42f506f54ed26df80f2f2e895ce03c8a285ea5094d3ab92dab345e073b8fcd39f3f4c925c96a23f8a3b5d63bcdf54b6474abd5aca1e07fc8d6cf498945e42d24f7c99077d56b114101c25fd498bc848ef520b9c571c4b6d29527854baf9cb106fd25c96077aa944fa67dcdc8e106d5faf5776585443a52a49a96a79a6ba03cbaf923b5c9277451c6ce62ba7cea4491e8a630c16ce3b4aaf566a56690a4523097f44bdd91cf95b038e3b824b8a9503d09fa67a7bb92a7cb354bab43c35ff3ce1108c550f4abe504abb4dd40fa5ec42504ba66314d3930c1060fe962734fb4709f449743ca9770464a4b37e452e1293cee625e0b275df8ac793bd8b54bfe3f25dad1143bd47741078fd6992eec935b7b)
(br 121
(pk 8 32 0x85d8aeadfa596b91d449623956759ba3cf76a643a5c6a65e16a28961f23c5e42ab885ae1419dd479c2915f296d888fb4658562f589e703f370bfdceec40fb0c2d0574a4e4dc61bb8ab68c52ed78432244f9b91cdf197b9aecad8b6b4fd42b491dc47b17ba87cdc9711659aa8220829ee8e67f2b6accf74973854edff23c4ae759b6b90ec0a1690c8a9e25738e7950d44b0f91f49eee7679ee571292ed24f7169a65eff9ee3b829d4f7da316199e5659b9379eec633f5f483aa393762e1318a85e1f0799e2bdf817f3b16d694258903dca5915b5ceed2daba0d79dce58986878a3b6681443da5b7b90e72f725c2acd7dd5914ac6247e2a3896abe50eee4bcbad73de74d379f)
(br 177
(pk 8 26 0x1bb430f8d6276ef4cba43ca9a6ee07c881f9f23fa4df90c0ffd7291c7e62830fa89461a91f037a89cee35fbeb4bd8c45a03c2aa52db69dcdf91459a41f11e75581f03e31839baacf6cb3af7391f7781b773b01e4efa96d4a151faeb421b66f935ca4b6fc449ef522dec27da950a9b4ef7283ca26d81e870a8ce64d771b74a25eb9b66e18e6deee4cdfa4c9373b5406870c16d95c23d0f0a905ae87696fa3bc86089d4a031f988652737217223ed82312519b9de01f1f413851c4d0abc30a5dc27fd0e2ba70eec47e8b768b1bb623ebe7c03d17cfee3b8c4886fb16a97bd36ca10b17269a6c5)
(pk 9 30 0x1b652e98468b143c6dd5c9baa4de5b288d9aff8bc653e21b4b151435771dda6ef21cef146dede70c5ca6edacf13c8b5ea1a895ca417e98db4b6215b63a83c8b56e086497679376d9c89443421670eaf6a24bed36e99b77e6b08b6b2ad8b69de7b37d722b1ed56b20f1acc5b4f682319f12d6e74417e9d8769d39629164b2ddd66d7291f6ac544e73a078fdff19cf2b39746735cd7590957d4df6da75ef717e41318ac6dfe8ecb64ba501e2b7296ceeddb69064ca602d0acbf62a507c76259280f416936f9ce3c391c9efd55a4cf6448f088cb949ab51fae6a1e15bf63e4c414b312eb2301f56e77d8db396d3d888db871584b7d4abd98daf77592c25dec9fdc7249ed03c8b25979564b116473cab11318c67569a87b3427155d631d749cdcd37d92dceab49c508a87aeb479f0d373c314db292d5765b55da67397a29d79067608f3c5f8545e41da20c99a7fb4a7392c2d3869313aada65d22c25724dcec77a4c7907e96f))))))
(br 100
(pk 0 0 0x0)
(br 70
(br 151
(pk 8 29 0x556ed6143998596e71c9384dda645ecf2251f704712484f4a4dd4a52679cf37f719f56873ba88c84feeb5030c81c4a2b23ad58b4380c477d349ee9ad762b193a87249a59d166652e6d5d0c8651d6aa91152b9c563b22daa0f1cec2acd458b3b4feb85d6a8bc4b5566f14d0e4707b5dbe4716b9359edbea6d384598666e524e764ba1cddb916489bb078e51c3794aac8e9d0ec8958e7490ef77c9927751018bdaec72667ccf52a888ebb1)
(br 121
(pk 8 22 0x1ce9b91cad03c62ef25c029c514c9060981fceb56fd573ac1de6e8bee32dfb53186ab9f43898ed4a5f4874f34c524b9c8bb40faf8adf62dad0abf35914b0a1a53e7ecc320f6fc6202fbcdc4dcf2239c266fa7677949243b8fa2877665910f6fc974f9bf568e2872772bf56a4b94a744a415e912496d17a2b9c26476fc0ff50a59ba7f55968a6256eb876ba22d598cee476fc0f7bb9)
(pk 9 33 0xc46ec87da61b091632dfb924a94576271ae0f2489ce5b41f0b5ce39dce9054d9d2db3737a94ecf52683e32526d1dc531dc1ea2fcc855ab16328f6d259ebfadd3b135bcba2524a973c7231d714c8b13c350ec62cec64e44ed6993669547da48b73a944adf92628df83c97149249af55cdae9d12b6a953765a7dca2793178ef3ba553e27159161dc980f39e71df76da25f70ccf9248b5c9a6f14c52fcd1f44e4bae686adf4c94a8ad3ac2854167b4ec46e10a9169057d80a4115855ae7277e76ec4a1dc7dee5d6fd5a11625a54f8abc187ede76568de44cfd2070a614c8e458df3ae5f680dee25a07c387ea5d71bb3f2b57462a503b49160d0edbc45343bf5ab04e7e9f73762056924b2c1f499379f7b96605659af06d9a9543a741f514dd269f13eec9ba392a07e1405569db7ee7105744a2f13)))
(br 106
(pk 8 28 0x6332ffaac826f88d44327923a87b6df636ca64b24ee636f85c10dfb6746ff73f44629eec55bd5ee6249ea894ad6d9d7a89248e4b104a64f7db831f13dc2ee4aa75624062ca24e48ac4835944f14ab459bd384efc7387dc6d9cefa4ed5b948b421a7eae54aecb487c37ed1923b7d314a916fd2753db8894abd2e0b84ee5f89730a2c98a6893bea7c8a54dd87c9d4b1895bb50612f640684a29d4501aadf69fe508783cec4f6ec47daf9334bb93445fba55c236ffe70b6af59a70c1f30cda8b3f2551f559ddbec1944db26b953eda62766fd14ef7ab95bb26fe8382724ac85f8149725ed72a7c03bace4e5f70ef7df9)
(pk 9 22 0xa515b4987f28303b75b88ad1f0acf907c2d7498849cda41eb90a3e037a92ea565854eca512b4b5f9c33beb8465698c714c9ee712938ac45bb239f23bdb3700ca56edf862b3189c8bb31288b42d74ddcee435e95cce833b5f215b6fb9bb7213eb83e9f7ea4847df4ad15a290526ee390db42da778153faa591390603acc2b70cc3e120d0442b232e0c540a238b40559ed01f94ec4227d2355ee4e053bdae8bce1da7c86ac38b9c2a708356ba0cf7a515b483205e53b7a85226e7a2a9681a83ed3dde47b83573b4b971dc9da980b9627cec7580bb41b36acfc82a428a44b8236f6b2d3ef922b907e7588779d83e45974d5ddb7e3b9dfce07e3e6ab6cdc4a3909516dde788ba50772a2b6b912e7d23115077aaab6d03974e1723af252560c956d877ff4207d245d355b6448db9536fa9ce4a3bd24e64c4728bb8ba8b26fbb62c950a9d89ffa4a928ba565940d73ee0f)))))))))
(br 174
(br 166
(br 120
(br 119
(pk 8 26 0x33c597eaac47449f431ecd685522b924bd2f42cc8b2ab2190aa4ef438ae3f6d10fbd625ae2ca4b533f74c11fbd56aa6bb0a6b7cc24cf99609319bd26496b4e8ad1a4235926ac9fda35857857b014ae1de7a686b0b219b04972a815069d15e2515d62459490afda35eb86475af4bcaf9ef218b22159326b6140d75aa962d243ada665c6a2b939b5c427e8d125a98ac059f1657f7d0b39e7cc3acaa5f4490b41804e140a9d279d8b292a9f78d67e24f53126f44cd70efaef632931ef0f0ecae0eed15d8e249a5ccf5f3fa37d6107878744609322a9f9bd3e6bf707fee597bd26425f4f9ad65)
(br 105
(pk 9 29 0x2cd13592bd6607d2b1da7c3d1dfd66212dc98eb3acd3a80bb47c62b26bb59ce8f9c8af3b04b9673e7dfb0eda5fa35b4858ea5e74cf78b3a4d6844d2ac2c4a073b815bb7ea18e463eb4fb76430e42d3e591acecbc9de7cfec257be757c65fdb9dfa5e4e47712aca48fdcbab67945dc96070b708e2d71184c764327c9bef23e6245fb12694f9ac861359277764e99492595862c8bec53e0530fe47c83287268af7d90be5bb5121afd5cf8144a0911b3c714e8c79def3592769f60adac7e234e929ca3e59492daf639164d2fd0b9f1d5ae697ca68d7a117e3e27cedac3b492adec55de958e484d67e1d8980b3b214fb6b75a4f673ef10f7a4fa6b48ece76e376adfa4d1d5a6871fb6e9d61e5f27dac851f2484ecd1c61ef661a75f21d69f392f81a8c4acc92e76d10f5e34c3cabf90fdc9ec768f924d6e7f7)
(br 189
(pk 8 31 0x9aacec3d8b69a1c64c6e13b84c6524b3d3abad265ff9249e181c8571dfa474984d445f8f88ceed35d6761db2cac1db19b0ece21367dcfee31f595218b6a8bed9e9b19496e7708732bfcb76057ac56e0e921189053e83498762677b4c71d70eda5b5c4895ee7e0aeaa06ab3727b076590ea6b5abd499efce13e3ef77b3e44aab6ed9e9370b829d3ded36af8c4da77663dd3476921d989359e550356fad68cacdce8fb6bdd3e844fbdc676bf5ca189272209d953238cae70ced3844d73ebb6b11c51e0ecf84fde316b)
(pk 9 38 0x6d3695db2bf4650e7ccde77419045cdff2d1f048bf6676bd0aabef9da06abac7525c46776227b2dfc3ac15e6fd66fade0fe769d62bf74f90b5936cbb0be6fdd15e659f0c768e847af4165762561bb3ec4c61d25c715d6cf0592832620fbf4710281c75705856790c1659e5af8af84438b2c57c4bce0c4af3e314d89ff5956df5d5f36b57cde4dc39978b61188c5f2ab6d02b0a32cdb8207d255845dcd9dc98766231f5b3d093e5133c2d52db9ebc8ee49a9934aa7cdfabe8349ce8cb3b3f02f3ba4f67a7cb26fa35166758a96875b5ad2beda93f78771a61526f619e55da7f7e90552428d73b48766c7bf7b16d330f3f1d4bc8aa3bcb15bd6e432cdd595f559d9c2f621ce87463ce9317cae9fd70c33b28ac985ae3a9dcdf67b7d55a4dc49cfb51a429d6b1652426f7))))
(br 108
(br 134
(br 189
(pk 6 20 0xcf5d4979ebd2ab55e87159c13ddbaa688e6dd35be7db78de3d0d09e9a379f88dafeb0b3b1a88aad4cdd61289bcc90e209f8c88f1625cd804f6a729c4c572fa95cedba4194177)
(br 203
(pk 8 21 0x1fae7436c87e0e6b3edce07729d8c612269ada44ae25ca5b25cc29f37d1ab78e3f39fcc323dfa77517d91cc6e521f08df2ed4a2bd38d7728f8fcd6982250290870dcbf80fc1739cf4e3f906945c1daf85d4e5610d1c571d9531a42f4825fa1ed1473b87f8b394edbb9f1ca10ed7c9f27d1e9c5af0e1421a38f6735670d153ed3979c3b317cad621bd64a6d12d283b6f27db5c94e7e53a7fd61df0b948735bd93e2ff6046dc714eb25cc315e590fbaee48825711da44afd6c9dc7a43eb2a60704b85ce7b13)
(br 217
(pk 8 28 0x144729d79ce7cf17288857af9d43d7a479b136ac309d95c5677b318c23e736cf23cc89ac6c5ec8f5be6567739fcf643937eb55c5c7ec583936e730c0e3dab38eb065284876deaaabaac1a429849747becde871eb9d2af6a9368ea73245673210f3e2e6f19dd99feb614177b29f16d7723ece7afc5d8b558f40a04aa6592081dae83773ed9edb898cf5121028eb4e6595a0c15d39284c96e732dfc3be13d60e2ced32ff47f6d159db4f9b841f5e8568e5cf9e9cf5c19be7c6b0902da703953729bd1a56704b0ada7f3865736a18ace31e7bd82fb2144e6de2b3a3b0a2b5299f8b7adb398b32e4057cf61b97ac7161e5f6ed1f529ac5cda72c2a3e0f8fc4a6b03e2e6f7b02c6fc6bb81)
(pk 8 28 0x6c84ccb021cdce2b55b48151f02d87ac87e4321c7f4e21986cb53b5780abc92e00bfce8ae690701764121669e7377c33e3db58fe9d275be326f1f88c9ae135a3e69a71710e4b6cace6553d0380edb81379d43fcd8060c4a1755cf8049b9630ed02cc84cf7a40ba71d40e6f26d2ec59ca81768ffac760940385bf90454f65066ce925e6c076cf38260af2873e8361e23614712692ef60bb5a9c233265b6e263a825f311ad5deb7d81d73324abbd068ce7832266f81e55e7d865927cddcfb724f0c57529c936764dc184b9be726c1d3a0937a55e3a9df5c36b7683d5e7cc9dd925c822392c2e431906af4aa8f51208ecf43d35b6838f9eb9cfa66c126f3b8efeb5f))))
(br 127
(br 140
(pk 9 30 0x3e2f276c2b2c1d8d2ca6edc8973fb6088f97dfef4cb2fa7d08ac61b76395e49464ac9965f0b8aec3dea0c7bb3d9b2c863bbd1f1863a43ce57f9d186bee085a0583b9242c2a3e0f8ad1acb2ca8c3ad7870e7472fe2b0ae770670828e49e8d1dd28b226709fe3c65bbcd9c14c9517aaea3272b2c0b0e0b1d5364202b2c3a6f3bdc1528ac97d523eb2479291f07d4a1d128b81d9f02fbc98b3bcd94c954e52cebaa6cae1d9557c077bcb9a7136e4165fda17e9c26d5129fd7bffb93aa735794cb3b353378f7e2eae2b3171e309a9a5c30f2c5cbaafbdc13596b03ac78ab989a703f7a72b5f3e128b82f4a4ebf93e174247ed05cec872127a7c7ada0fa9c39a3c57029657c9f1d90c753bb909e25a5f5d5b2a943a6cd784d86cb15b1605320974a4f17f5f905d4a1690cb2d5028f4be13d26ca2f4c98fa6c0a1314796431d9af6d31eeb4eb15cbe05dbf74aa0bfbc55c282c3b2f90c752abdfca0b82fbac28be59d8bb530ff7694d)
(br 98
(pk 8 26 0x383973a3a077d997c27cd9e594a7e38ad09c24a0b074e5c32bf2790c438fc682d47e3c1d2f2e09928fe491ff7382be21dd048771d519654e91cef0122d3b98d4e7b0ea12182fe4d705ad7158aedda3fc137a9c12767087cd7d201d84def9376e5ef3773e39fc347c2bb8276397b1cb7639afc2d47dd793f1e3af590f5de42ecadeefe017373a513b10f7d1df521d95c2b258353a09f96939a5)
(pk 9 26 0x1564aa762b478f0f5ce1f97bcace4220cef759ed2be2b36be4ef19698f0e81c1b36bd03517c1606a1db0b714eb65cdaae778251f0392e1d379dda58b1f985545fd59f164cb6a81775ef47ceecf6b098ab1a2f81c570359d0efdc477b15255394142baff093ecb4782d9ea92a51f55ab84b03f2ece4f954c68f6c102fdcb993e87d55197718dec1d47a69a51abd79571e9453626f91f97b3a4d8e91ab7856753bac9c2cf355adae322159f78f79d817c20597bbeaa8ab8b4755915b4883eb5e4d6f1af4338794e0cbb094e19f2187ce14212d07c84bedbfcb69ef418ec142ba5dda7021a38353608adef6903cd94fbadda3dc8598f9540fcd8fc1695d0e779d78ec85aae112e561863e25dd8d7fbc3ada1d952262b8754a55d71baddb86ae9d67b39f5ee3de7def2c9edae0a6247b3e4a28613039de9c9b3b25cdd5e934a742d2f56d5901a77aba7876d6f73dee43b693baf8634d37d03eeaa94ef9693b958e1d21d2889bde567196ca9b7c94eddc5937758ea778fa3)))
(br 155
(pk 9 24 0x19e5b9e919dc5b82e4f42e72f9cff60bf1c42e743529758b33bb4743d586347cd9f36d5ee39651ea355c8ffa0e895b5ce477f10c43aee752b69fc8e2b47992e4e702964be7f2df48e76d7ea95ae7a721ecd8acc3693f8584d73adc24e10ae7adb8154a092ca6cb72fb9f749d274bad342edd093baaed2230b2175e8c79d1d48d4d36dcc9ddc5f64e95b548d771d7b83b1e70b6874b24d6eb49e93677e3bcc4f9dc979d54b9c5747898be3cdc770aa81a8fcee8fa7472776782dbadafe4fe58d25f159dd9eb2b1232b84e4aa84f667a1cde093ba3c7a86a32b4814befb238b8574a0bfb89f54c4c2fed1dff6ab824efcff2268fee74e82d1add528bb54aa64a6a3e775a9be268173eb2f7b0add2a93ef623537556e6138e67a8d2c3d7cc79f7ab3673a6c70e8ceed5e8f6eaaf8b2f51c434b8d2b5519667c3bce5aea649bc468f9a71677798db8bb3daa613258b5184af3f71ec974d93f1fb40be7b91bb751672dce1cf136340bf72343e61519ae0f8745cdaf33baf99e9b379a9b69925562cc27feb)
(br 169
(pk 8 23 0x3885c6b05cf63db5a69cf1def23594431cdfc74d6d1672b3895c4be57c3ebc2f9e269ee1c57375f23e57d1dc49bc4adae53d8c9729d7f1c708fc77da3402f69a9d8f91f2ce215c30b3e7b3e81da3a74d4cde05abdce6ee1c2b9983395f654d0e6a6ee7db947405d92635d6d70eb9d57c4b748d20f8efb0ea6adc786ef0f6772ddced71dfbc977bb2c9f5935315d3af96afc5edc4a4b2dbec9ad96e93e8507416e39dd1abd632a88f8bbbcb71660db47beeb4b8b2d627defe546b826326e2ce08aad61df0e584fcebec8e77fbcb22ba3597aa73934a517f90aaeff72bf16772f3)
(br 211
(br 106
(pk 8 25 0x130b1e8adb20746e94e8ec69fb43159ce226fd77583aa99eb69da7af1c47d3be653aebe5289b74d7eaac590737a1e35157d821f9f37ab2dc76b9ace4c943935eb3a9a4b25ebdd1e3bdb461284daced7359c9081476db81dbb728710b21eac56fbdd3d615334f29de059f0972c86b28770816e5551af5d1a55f69caf5b90222ec9f0121908151e0faf26fad6c3c72713763e355ce140bd72c8713aa8c0b5bfbc59155eb1a54deb6ea8ddcfb4ebf556db93bca3d05b4e9f1eb5e51e557d90c16cb1c43fd772058390ede213f8e8de9d1896923fb7724b78d17)
(br 113
(pk 7 18 0x1ce8442d530c3b4ee115cd58d16e8d2bb468d7b0c1f0e8712bd3eba75467f15c84b2a99c92b70e580e6a918ae9425f79bb2bf6afda8b84a9bdea34b9ce0f94f1a592a60539e745ed39288e7c2cfd97b3a7f7240a2b09685b84abfbcd5e7165b77240ae77bf5cd554d856b2349b4d135e6dd519d94e3d01dc4c690a79b6e54e3cfbf7)
(br 99
(pk 8 24 0x7246d27f2dd44233122e6bc0b10f59158d7b6cf9c25b8963e21b68293ad70745cfee3d587a1d72a7ddc0bcf9640a1d73b6b85468f97c86dd5e49d1ddfdc2dbef3df85016b71fe7dcee1218ca8d6b97f2c61c7803aaec5dbde7769fb024302a1763d215c271f940b6b8b4ab478e82d05cee3b3a6182d4e92d380eddfb9ae0b43500b5e3f80f2a74e5d94c130d1a766edd4c23bd7db1646c79f6a99ce03a4fb8d54655b480b08b70de5dce7a2269af631c336a71f839563beb)
(pk 9 29 0xc346b9c012bfa761953cedd518b7430be58e773a4cbc2bdce15f1973a55b97b81d1efb11bf8c486197c5c73009cf4e0b6e9fc2ea361e5f2ceec027df2bf7de1ceef694ae718dca0b43d3b68294e72f0b75b2ab6dd3aa329c94ac2508f68ada536dd3ba8cdefd2a63cc371254d56dbfac721796a82cfdef20b9558b15b85ff764de55ea3c1f7bb2daedc715d8b79b7d119ab1f0eab2778149d27409351e2302b640ee1619a68ce75f00c68d7adc72bf83e0515ce18d1d0ae2526bddaafb3bdce05692f2e14313a7a020570875cedd0f4fe1d50f0285a5ece87bd4db71bff4e18f6ce37a1c5f954671c9abd47877ec6a61feab89231f6c5eec1e9c02c1fa70755dc4814861f91934a98043b562547ed3ec5f70f294f1a2bb64de7da182dda9d3ec1ce3b742ba1a9dcee137b681dfcec02f773605aae55928751a9a73d189a77926eeb2ebba26a6fec6fbb80b2cef3f5cf8c2e38abb8e429652d7a6f47bd65526b4cfb5cfdd767784b8726b5d985a5b3bd6649c79b6bbe643aea9b55d4664ee82ed6771dfd49f3f67d1))))
(br 197
(br 146
(pk 8 30 0xcf269f0cf9b76ba90a6f9f6c661e3b6e61be552d913688cb89184015342c567cd4a011730f8f5633eacc6de6d8f3b81cfb67d191fba4f81dfb36393863df6a2b554aea09809bed26467d5d65be2c19ab428c963471f73e4fb1b5def2c804e2a57b89ab7098e4aec615f6d4db9d5336a7c9bd247529966d9f0b811b48f7562dc2b717c2f9f8788e4eedd56bacaab55488c21ab4d2ebee133b9a71616772f3)
(br 121
(pk 7 21 0x72bce7c1f1598ca7170583f9f65c78f3d247898e5038782f0e0e80a751aa8dc155f8412aa685ce1dde615f1d36a347fd9967f1fe7c85cefb6ab914e4395a0cf6d793e84cb72538b94ec61567df30acfea74398c2e165389b493a9fe134afb0a8e05d28de528bb97dc1be3f53cfa3aad44dea57b83e9d3ded)
(br 106
(pk 7 19 0x26b16699b9f5892756e2bb6a8e24e8718d72ca36b1b47fa79f617de35e1e07e1dae219fdc84daabde7dcaa95891c5aec298936ea74e8d79fc1f9f218171a32da8735dc98565d48fe624088631acbde842dd3e4a4257eb2435dd95fc7cafe7464e1e3efd49ac6268e66d1f318c8e60e829c21d12b640e9d4687c478717)
(pk 9 26 0x94163a9ada5066f039dce1dda8db42fa257e8f51ee10bbfcf84bbe9be8e621eb82e562a85f9c0bcfa127c2e42e715b6089fafc970b41664b0ae7d50bc987c2da6beec9f21a1f7857a513e04843a2dc06ac3679ebc04ab1a469c4772b00af221011705cae0ea18976590d3ee4cba509417ce46ed02e847212b5ed59f6d3593fef09b9c632b7f9d0b2853ac1f35a34eee10b8f35e5465515d7c5f35ecb705ae477f23eebd464255f8279a1cee26099585c0a4300947758ac2ecf3bcea943de711c1c3a6f23c461348de6dd6af3794b564a11c4ea3bfcfb5c567df39b0425f7a95c88f95c392baa9bbd532f9ccbd732d7c564eb0511cef0e39f55b049f2a9890aef5ef70bc68c216a741f0385c071d07508ef9e3afd24e829c77af27f749f35e16955ef1581c3a04170be50be049f1d0b5aa074383ecf4e9ace769bec7b5cc37284ce53b1aab87a0530dca72028e076eb9cafdca2303fd80b8f91c0bef0a9ae2e390bce2323ed1a51e8c8f8f78fa3b180b4b89731203f3b6adcddb9c75e16e515816168ac2ec37f1bdce7aeb98c7ea34da1e89967be7d7c16a103e4ba7ce5b5aaf715cfe2b43e1a7))))
(pk 7 24 0x3ec1d2b9b705b9c57238f4848503a8c11cf90aabb9ca93dd34ec5bee9c4664b64b6f59969a477aa1c16c2aa6eb164f343934173a27d36c265be6799d8df69f3c6dc590ea17e91cd4d4a7dc7cafea69f5c0b1864653a3b854a04d71c4236fa4b81d1e476973ac8ab522ba35855b8b2e7f784d6fa5b93f1fc482d1a65d4b57bd876f9f7)))))))
(br 102
(br 146
(pk 8 24 0x1564db993f7505c3432e989a43d9efb5e80ad5b29aa76fa3b338654121c0493850ce07422fa9c057bf208cce4241a323ef6058358433e2c64b9d2e01131aa2ad9cd1ad9d0756f917a75cf068674f1ed04267e19c8d15b2d27c91daac717eb54e4f91fefa47d084da74a7e9fabd3391df2e75294e7652af94a2e3dd58d36fa3e4109a1c7edd2fbf8671dc2db51a61e872c11f9251dce7df24761302641195351bde5bebf54aab212f8b384d34f6b739c5d47efe491da94e47259c49da12816f124337b5655af70f35556b796ce4badc26f3)
(pk 9 30 0x670586477ea8e67b55ad4b9a1e9c92676c934557ee93c557d4867b5195857251f4586fde96cbe798cad552bad8b479368d1a1d94e673da8c59ca33ebd6a41dd8abd5268ca0b3cc57249ac65b2423ebc763530ecfaff50497cac51bdaac7e798f7eaa92f8f6aaf5a811acd3976232abc76fd5ad29ea0b3cc4c013d57c73f929c10def54977292c2dbdaabdebc5713e07e402be35a110f097599194f56ad288da519ed4f9131ab4e04faf3053e54a15bde1ecf06cfea3f27d5aa51a2b7b1eeea7a8e67a90f15c5f5e65f2f43cf4deb2edb39069c4d379dec58fd5720a3d7a11cdefd512fb7483eabd159dec5a7d8dce79d194e9f66f25f2abc43f843f5eaada70fa116671dced08849f013b32863bd2fda846070682457012f6aca76f43e8836afd724baeed29b70efd44ca725b16ab2fa943bb99bdc24104834279e28c14c91fa7cfe02af4084fe554104f6be834fdfac597cee2fe7a1f5f2b5720280bea7f1d4050202fe81b56cf5aa35bb105c8f977b77ca049fe7c397f4c107dc16ed1c53bfa3e4961ee0b85161d53e0f809c9585772ae6871d97cce0ea78b8f58f996aab99ec171d6969b04a7491896147b4bb7d0737a90ae68fb7d3d85d34f5e48976b61e5f15daab7))
(br 78
(br 112
(pk 9 23 0x1712ff40ad66f7d88cb283250d7c9cfaa48649aae297f45dc28321a7dfcfbe72488635f3e61fcee10208df6e7f5427d874fb0d3789413560e88c12d535e4341a4c4a49098263abf92edfa7cce7e84caaa37da1c56d9516dd563392e2bc177f7081c128e075af0945dc24bb7e0bfe84c714f1a48cfe19dead29f499c11728b7894a58f19ff6177e8e94afd233f952971f7a79f4d56275ac04a3f6e14788c77118674efe8ce69f1c44c03a4aba504dfc9d4b9f7ce69173781c42f51dbd096abfd2ac9dd5338d63ae12740a3c6518e05a7fec250ea1097483a2ee7b9852835098e7dd33f90925ae35cfa968e25f0e6df8de9755a7d39367ab84c824d955242b55bad95112825c29a8d402defd69098d5df93d1e39f416171584d374e3baa82fae10eff0a194b8750ea3e55e9d0643937b)
(br 106
(pk 9 36 0x45e9aea8d5e824cb1787ace6b7937c59d3a25a8d54e5f401e523f4f7ed225d0c9e7dd5cd936f9a1d52692a6bab246f61e02e5388970ced74b4516b024c9be3890d75d685d7ad5e99218e2e731bf4905a3e1d8879c5ad4d9b747c730fafdf5a54e9a37cd9d46dd5f4d9e355d5ad19fd41597d6b249ce6049944fa0ce12ebecd934faf12e8602cde47147c09f5aa25d360946b87bd443e55e5b23508716557cdb084103a3e2557e8354a769c844d338b204ea19c75d70731d4fc1872ee8d06fd7282c7610f339531ac08d63a9ca4d4e02579369387d12efd37b5ea44bb0ba4abb0ebbf268df633d48c734626ece2fa7f567ab7d1d5094e2ce9eaa058e6f453de9f3067475f404715599165570fa539275a51aad1637c794b4714d17d0e7ae219a69c719bf58822595e22c6b5915987eba3ce4c9697ac773042bf976d3efa816f939c3c70faeb8963270f6b0749e87d2afcb266b987b59d82d70bf5c9128ad4e15ee55f8174f04327205539ad55e5180ffae5548ea04fa1f17)
(br 88
(pk 6 23 0x8b5ed28ec84de32813a702558481352a8d348b3210fab97b1ee51ad130b14b694bd2c91c4d1e21ee505e99ad3ce74752957c1a51b96b04d476605ebbe5eb)
(br 98
(pk 9 28 0x11f53be5c14f83e76cf3e7929d55b760530dfa3391dca8d0eb7e392508344a5d337f3a1d55b8972b58d7a712b979c31a0a1709bf29d3e634394f07d1cfad94df29349ffd076ac417063c7c9d79221e0f84a61b5d955264d9a60d4faf392df0cb7b90eaa7cf529304fca56b23d7cd339ce47e657a90c853a399f539d8e4be73f240f9dfac35c2ec43dfa1d07d4a7295ef5a9d2edc913ad60d50fb4b5fc414f1b2e57e9d48e232f8ec9f97639c0a930e67a849d67753fc8878875cc64bb0f94ea9210701cca129eb0f81395bc1d80b9c43f5e969ebab392e70297c050e2f9951a7f653eb7e4f7cd28416497b36168878eedd23c382d72457efa7ad1bb229e6f5c9b4b2bfd9cc3ce72129cde834b4fc55794a0d5562bc96169bde647a9d7310f31b0f7e838079b37c47a36bb0f11e99ce6f0d0ac8ea50f4af15fe5ce9)
(br 99
(pk 7 32 0xf93d604f39f35e8d129a646013f7056246527e9c1680dcc4773b5c346bf3a0e935ecdc26b0983eb2f9a4d3e5308fd791db567c826b7f1bed28ecd683729ff3ca734a0b926191cd7a745645acdc155894d67f7cb969686bc1ae1e0830b6fc3a9d66bcdfea813d6bedf482259f52d1954e53f2b29f587b3d4a578033e86e43acb253898ce008742d7244d4bea4f)
(br 100
(pk 8 24 0x384ce35e942ce1596fa410692e9f15826ac99c16798994ab28f3bd0082d8655efc03c49168f2f4677eae6470592e2b7088e5299cd38d57e7edcc33eed3a2392f1f02ccf832ebfa4a597eaae8f47c564bb3e8aec8e4b7ad18163276267ecf876bd41278676f107dbdaba7164be41712d3069655e916df98602a57f0673cd354c80bbdd34f7d11e8dc96b904a761a7d8793cdeabb31ff947f04834dfdea8dca2bc058792eb315b9)
(pk 8 29 0xd34dae6a77ad26a570804adad1fb67480635bea3c9f416ec8b17327e356981a8954edda348bd269bd6ff9cdf84834fb20d98599c39f3b93f1a6ff4b847604afc9461d28241a4147b7d1fb9fe47772bed624b292edf47e45b9c16b9834824f95d0d576659c196504b4c656ec862da2db702f4a4c6932993f64b97d1e2520b9cde42ec5e47a5f1165e4ae649fa579066dce3892e8f2af28abe5698cbd641f6ccafc944fd5fd8bcc388cab57edf3550d4b4ecf2ac9d6378f6ad8b69b7e4dcea3e7c4faaaf8972ffac3f69b7ebcafd78befd00efc32a6328349a749d686559f0c95c7f36a57ac878375a40ceb15d887985e7d7b05529d9f7e1e6f21fa8e2f3ca86a7737bec83d2328107339f45e79c820878590446e72bb3daa0fa4c4a38cc1047439b3b7f)))))))
(br 113
(pk 0 0 0x0)
(br 100
(pk 9 29 0x1aad710f209ef4b82c5659403caa33cfbcecf5a9a9b6a3fdea5024879f68b024f75f9ef551ed077e03ec2aac4616fbc30fcfab710f47c56a53de7bf3c7d9d9f6f3196169433b42b5b96c2473a940512ade75c923dcbedbb024b72b294ec093389d5bedb99bf5537e6f415f1bc2bc9ef7a61269a10f9b6e9c8f5fa8f2cae70f3f7deaf9849769815fbe747ad357e04f66fd165b8cefe528a5df96e79934aa4e85b6af9ec0a8fb4c3ac8b19c34d50429ada3f3daeb62c97f7b570a4596e338e652b7e0d46bde0d47e9bd1a5f5ab3c0d53ac764172d7195cea327b6d9a7c0eb02416d15e05295b5c20fa6ceca5df99e6706acc5c5e907de338713b7b043b70c43267702dfc2b8a7d03af3c31ee8ce02f3ea6b9424a521e215bacc1ab20c90acc955cbd49a8fb4c0a9d3a2eb3ad55b8ff669d6df47f06a6119c3acb21725d3e75)
(br 96
(br 115
(br 140
(pk 8 32 0x5ea2dce2bc7e6f7c9dd266fdfdc269d4b5d9dc4373324de356a71623df8577eb1f803bff78f942f8662dab7537f4621ab37e759f37ef7d2d01ab7f1a04b757dedf93f0a699597cdfa5c7f0ffbf51b9dab3e8d27a957927cae34c2cbe6af29d8e17ca1159dc344597dbfda7382d428fec26334c09efd9192de4f3de75468c9231bc342bfc9dcbe2e1e9398fdef324be233215dae6b8b97c84d7df83b52d7ec3364c95fa38dfeb985f597915c6539e9464de70586a3831bcbe5617932231bcca632d91f4a73a5897460ef5c1dc341)
(pk 8 23 0xd4d1a2a4ffde21e7adecaa468cbe45d8525cf5efc324f816e887a3562c761725be4ae0baf944b58f6bee9ddfa230fd857579f4de19c2a9416aea43ef5730417725960eeae65eb6e054b0e20e2cddcf648019f4eb51b65f2df4fd850c2f93f653e9ed0fab55d4df176fd9e5f2ce364042f0ec58b3955aef9679927d91cff670dfae64869ce931949f32024bb3daa4b43a974cdda9cd68ad4e5768d4651845cd947109bf416a8edb4f6838d086a7dc5817413173e5714b1e4169a8b24a9f4c311e9cc91dfe885736eb5553563debeb62e60ed3325ad62d57214d91680ee7dda5855efdca2b83e5b02ee73e831db9c4e7ae7b158c8fd878127cf6d5109ec9ee754887effe42b8c35f0d9b))
(br 109
(pk 9 35 0x15643e992cc59daaa67cb29bbe74793e8b3da9c73afea867f4874b8c3e530b240667c9f66434ea957554a29f4ae7b52d46ac29794c1678e27af67d68576aaa41a83205ad30857b346af5b3f163b2a8c92d4c92abc12d6993939e04af8c94fb7e43bd07ac95eaeb5483517cec324cfe8345c9f5d659c0b9567c6a95dd5be59e5b1c44b585355ec06a823b25c1a4f3f20dca4f1db3daa4f9d74c1902e74bea75aa1af5732da8a3db207319041a83dd12b8411632d9ee8ae86326a4a99666455efdecdd4b8065d861efe74438cb65526332573df96df68f0390d76e4b906eb1557e7cb522c640fce00776ac0e8f2f904c937f52d32a65a99528e22e6fca74bb10d173ea93758615f0a54a5d8bb4c5f6eb3d8c90f14556c2c1f48625a59994ea9552d337ef601aab3b7edd4b83407e770cdd3f02e0b279c320b4c4342bacd6d4a753ac972dcf9ec64bf2af17c618bb9e4cd327c5c43b33b05c64962ced36b73e6c34f7e06a5549b0adde515daaf7b04c2d6992a503a896d756a8cad40b05d73514193f7a4f29434ace576a82e8b25d7581f159ee65ade8349e93df854f945f51d441a07d39b05dbdeb3b80d4be8573b2a754b67ef3)
(pk 9 33 0x59c2c9d3eef5b4652591cb73ed685ce1b9272928c593f0f665d6179b095e65d6e12cff23debe9f22dae16779bf424491873ec3d853be980e2525d9955bde3d6ee6c2570d0df2e1279fa0f69eaecc6fe9c5773a1557d21e7be608df91736399faa719648fd459bdca8d1674c1439924f7cb84e253a493e6f6ebd6493b93ca3f7b55c2bc9bef24d5c3ca7235ab61ee4b4dfae57bcaa75126ab9bd71ab3e4d906aaf6a992f788cee6f3de6432d824943efc7107446777acde5958b7bf5cb3c3c086f81376026d1d199b27be42a60d0dca6f278e2f5c6e14075b066cde8717964aa4df9952d35e0176491c43275177b06413c212f2f381d9b19064f31924a773da6dc2047b2b1e6b63da192dbea3c2e49f786516e71ab6a9b53b1679b4d75b3c82e727fca11c33e7bf94e193fc96147108c854e0d27a7c2ef6dd9f8752ce7c61e1e092b9ca3b849d8be2f8467bccb4d8bdac3186854e37ec37994f1e25738ac59a097cf3d729c3a6f8cbf464918f3ab2ebf3e9e7ddd61e15f3833066fd98104f79fda2c2fefd87becbc8f51ed57ac343b3fa5)))
(br 91
(pk 7 27 0x275b9c43dc2bd25dc16d1c4ef6b88e35e867fde0f93fb49d338e76d05adf847f21e2b6befcd27ad6f5f93adcf4b45bc7d26490876b8755c10096724adda49707cf7f3a4c568fbf5cab27ae3472bf90b82594982c758d2fe02bcbe45bd293c9f3b208aeb3)
(pk 9 31 0x1eaf73199d479f7eb2ca386755604b041f07f9d9f25c43dcee3b3dba935588ef49f2cea3278bc92834029b193ba8c46ddb3796b3a3c1abd41b846742d2e0b0a596ba94e707c3b42e7e519c8e251c49de17e83e7782d1efee483a926b3e1e04af557b40feb8ff1f11b3b4a395fafe773979dc952fc859d4a3b2abdf3eb07ceac74fe0911895c24947d26776bbf4349e1f6774a52edb303686b0dea9f66f2d6770b7dc173fcb5c32467fd22e2b91a11c9a3d7f0ea3e23166af54ee3261c59e49bffd2a8ae0121837389579464d07366f279088d564181a42a75b7da8f8577f24f848fa1379b40b73993f1fd524d3d3402eae7c4b459c0ed923955f6559d7671341a8f03806e66f6b89693f74ee0b3b7e02d512d33984b5faa926a890c05cec925859e35b39feb3bc7741991dcfe8315c1ddfb6a35ce12d237e1a428fa4cfe8325c33aabcdf967f504685a4971570b3ef7e9f2cafe49738d5b99940b0927484926bdfa230e824ce614928e3fa7815afef5b93ae71bc8f7f21d3ad87a4d1f3609d9c3a41de1fae3ffbc9d7ad1f30c3acef61f3e1bf6aca30c749b0f8945cf58d61425ccaa337f545741)))))))))
(br 155
(br 146
(br 157
(pk 8 30 0x4694ba492648ced53f8576fdbe90c2e14c9c851e92446be4b84c437b05cea0b87c46af83eaaf79f24717b4a357590ac5b4c6751b5c266f1ef185b99e0cad1341323f710cb79f03e1301b164bbe49f9b52a0d88de12fe5531537c9e87af9052aa8d36e2557238ce493d90c4a23f084c9722c437f4fa0f8e4dbb89652b104d6e5519dbe19d1ee242d5717aeb6fa7719c7569adc2ed71375433e58f6921391626f79c25f2dc7551b118b7df24d989f37bc57b2d074a5682785d535483ebed33112aeb386e24f64319cad7f2754a1322d7aab815f2cb1295aa33fa6f3c5698e2c42886c6bd2ab162b9dd9e131fccfc619d9fee3a1be5e81f1dc664b16dd2492e612fb9)
(br 121
(pk 6 17 0xd2df4a31cf38e473bc91e6f7cce73a87edbfb85ea5e09edba1fed17294c5e60f8ae5697cb54b)
(br 163
(pk 8 28 0xb725a6a8d4a2fb50bcce19f6ebac96b71350a35304f99bee0b0f07c26382e75ff7658779a516fae14dfc9d16e5316faa6d0b31b11c75bb895285beb675aed5479becb0304d5a31722dc3d4eb1518ce2e19cff3c31e73f8ceb399f62e4b77134739049e8d05f8db48be395a39d8adc5309e7e90ce9f2689a2e5f74c3f31f79d4db77bd842556ee73e6982c3caa4b71e7ad5c13dc4c1f33dfccf5f33f2c953573cbacbc2fd5e38a3c9a2984c965533db6d5c75ccf996a165abbb13682fde1ebdfae3eca99f8bdff70b55ee3bde3d27313aeaa33bb5c92f77265b9d3e738f589ceee32a8df625c4ce276e7fd2f3)
(pk 9 39 0x1ec1c5e3de3b4acf31173299882d6ae24e7370a1cdf213cdfccf1d4ace851863cd0c785e708e8ce217b20bb8e37bdc48f66db755ca9a3cde2f37defaa31601dff6e1746992e14ebfe3d6d385bc4a2779989be6118bbbde37bd8ee7997b909b268b41e8b9df9e3d6a37d0c7b6f1c94f48413d1737f2a8cee398839df74313ccace855aa6b65479bc5375324bdda6fb02f8e555490a6f8f372f78b7957b5c0b3f7187ef6214c6e24de5b21955f6a90189a9ed37f0e5e76a56989ff1f9e62b7bcc4924f6ab5cad5abe62dc7e39b56b925c6459bf9e3a498b79578b771b5d939b67269ff3cf98fcdf831ed4b4612a168af2dd7ab521b59d2ec5dfd1a79b69284b15324b8d3475a6cf3e616f0ef31cda9becb2b4f6255198af47f2984d173f9d07994caa4b15aae2f42ee88dcf1f9cb757ae3bb80b69547ff2b5c66f92e52adcf69f3102e72fb498adef6ab8cdf4a9f3d89cfc3d459dcffa41f9fc756b9be4b925a68d5cdff37a14f9959c4a7733d589a2636aac2cf0dc10a7759f3038b7e12b49e33907a431becaa072b3b6e536eb176d2e387f06fe2143e1347))))
(br 121
(br 113
(pk 3 2 0x13e3bc631e7)
(br 102
(pk 6 20 0x1cfc7559dc92e1213f88791eea18dd49c279f11d6c552d89d847f52a19eba6d5394695a7b)
(br 140
(pk 8 30 0x4e9cb123b48e7843ac2ab9c29b5de0f8722e7782c0a1d6847295388db361d6145739cc121759159ebce2bd58cae161e8707cef0590cee3d02b0a5973ceb108af4a8f93e77ad82eab12b0f4383e3d47cef02964ea5f01477bf90e9b295891dea778b90fa472716149f592ddd4d3a60e9fc8ee1159b04f5e721d6a538d7f5430d4afb1791cfee4820f874793b824756ab9cb20561e8fa1dea77efc5590e92583e1d52896ef3b9045e09cb0fd4abd7bc8aa844357028f51f059de43719ff4b61506d5739df5c5282ff05ce4b23b922fae2bb553e836dd20b17aeb3bc69243bdc7b53e31171791c128f8fc84ee8d27)
(br 98
(pk 9 31 0xe45762d50e3c9536b90d59de0b5f1791cda85048e73f62529c5fa410e6acdb4afe7db4bb99e1ce7c6afd12d2f9887b0ebac791cdd4ee77935ea398c465709867123f18ed768fa786c5db4c7afb1790ae4723a5a877d42f7794bfa870758cd3ce195dc31d0e637da3eaeb3bcdd52fe82c9771e67a14eefe3ba09a40550fda8f366b9ddf6ab37cfe65b194a0b21739fa4aba90589370e70f048e61fb41f87a8e77d27f178ea6d239f359bedfa55dd72c231166dfb0daee4fd4d0283f7285eaf6690e7f59e30f75fd1f3ba3482591facf697241049dcb27782c9ac4d7e73fe4e02f7f61fe8e8fe619043a6f678276a58fb469f8fb3f2bb03f30f4b9afc0a3a94abe31d7d57210b45724b0f4f895a63f719fcaa6f7ded04fff69fa9f6ab70484d3afcc6e73283d0af564ac430c4af9988e801afd2a7d5f98cab62e75ec39ceef04e9a161feacabed05a591aee4d8169a4b028f465378ea9f7a886c43a77fd18a08e1dd0fce749c169b7c63551fff5ea054702dc2410fe34abe0bd40a42daf7c7)
(pk 8 33 0x109a52c2dd5a87b6e051717d82c97362f47b10b4ab15c0a8f179bdb71e55a7b3bdbf15e02a1c053f4bb17f6e4b17a3cde2fbbe7c8342097ff69a78434af8fdea0b65cdb5c0a54c87823bbd47462275a7d43da2535e218e84eabf59b0d1f36e49d7b0e5c16ecda11df59d2ec305fc561ccdb687c4d3bc774367ad5ea3fe717c0b7b1ee763455b0dae3f313480eb43dd5f698751f1fb5cd7b7ecb212a604a0f1a345ee75d60ba538d24313baf8741d42d3189529c9cfc67b27)))))
(br 89
(pk 5 16 0x3d15e79b4c4ae32496cfe432fa8cd62b2b5eea5)
(br 84
(pk 6 21 0x33c030d79e2f45bde4b4695a47ab2d854c4a53216dab23b8f060c33b94eacad9d2088b46ad5418aee146af4d6568e81def2dcd9b6cc4dbfb24cf7988d21a0e975c5623)
(br 106
(br 90
(pk 5 12 0x27e4c744b3b99c2319f69b74893dbba09b852ee0acacc1f39)
(pk 9 35 0x126df65cd82c731a314d1d5b7118ab7f3deee7cdfa230ce7ea9b6b9ac4a3f479cd59fdb73d7f40a47d46ab6246fd88c744d6f01615dfd8ef1cfb0926dae052135fd4de6b1adebc126b8f4c5c1720bf4de0951ee9c13820eb94690cc48220bbcd8ea0ef1c1d6f039d79a61255ee956b60e9068d2cfb2191b56710753a427f3798ab422dce97b8c43a3cbfe23b9383ee312318875263abdce4fc13b4cb09ef5423a9f238ef1a0eefc46d2257d8ef30f6adcda4935d97266b7b9cb744296e8b10ddc72fe71e911cac13616aab324875a1c6e14725b8eaf7658141216953558d737c6aeb4fbd4ebcb21cd4b56247535a8c92e165ceb74b12b31fc98b7d3479b4e5167f12cb7d29728cfdab0fddc7326d35d66d3a8f5cb46988af186729e1fa38e5041222f689d8d22d47f62e4daeb6b55a3b91df64d6ddba935b1f6e46fab6ab0a8325cad2ad2cb7a40bb149addc305c170749846171d28d6ca99461762dd418243e0e9a74d751303a3f7a9acb670cee591646898ee56bf8b69e54c615dd083a5685895cb099093d3e750748bf7276ac4595a4ed5ed08b3f5342e9fd30f957ba67))
(pk 8 27 0xb9fa1fa10fe8794c413cc1cf86fb11bf92dddb70b48e24c5df637e2eee23d2690578b90c92db89509e82eba92f74176f1fdc76fdf661118e847b423a5369fcf36ddfa1223a968c2b6b063b5bf2cffe1ff1cde85468adae1074a32b8c8662854ea130c67d28ebf4924e929a64c618de47a4c530e642436d548fc74da75177d93d060fda4a68edd7f136feee1e74a6ebf84856956bab1dcf369b8c46d2b60d61d04d2a3ceefdab69128ca528bfbc2adfdba77217bd1a2b6b9ae6d26d2ad08b17f7))))))
(br 157
(br 146
(br 180
(br 183
(pk 7 24 0x1d43aa7f2ce58526a2ff93d6ad93d92804f7c63da5dbf18938a762662b87be6c0be4756ca89caf837d59c092e272f8aee33da6c93c3e8c7b3867d1e272798ab40bbda48f693130085cce538c3f21319d6bee27d889cc62b95a4da9cc52e5f185c1171be1709a5805c89619f17ee0ea4936aa0bd1bb8f67084cc66f4abd2637bdd3c7c6293a5)
(pk 9 36 0x1899604665530b65ef0dfedc974eff98c86720b809ebe4b52512e63e91377a02f99c2591dab4176999417cf28e4c6991c5d3cd3770259ff3d7127ebc9396b516bad71c92a2583ef00898ab9e92d84660be9a3895b2770b02e6607ad392c12b4c6648e22b874531940b5f71c63b6ec584c47a32a8c34b2b3b3d267737b64a351194f5fa62501aa613ca98ba9d347b0749c0a8337d26a53f88fee0324d5aab8ec7f5f3787867a7755cde83c3c04ce23906f6e305dfc16af8c712893574e98dabd4e2a63a1bfff2146fe98c6ffeabcaa214dfbd3ff6a4919c33bb8118437c5a675a94c33b4c8e675637c83248c72ab89ab012b58b4d81656a384c03330e45c664dd305cce25b1a14c33b6e9f3955ca77b4ed12f66d8b19b8e5e81099bcc68b17a0b393d26e897bb2014588e6622dbc3ad383dbd53d19ff1994e1f633fe8371c76a70118e6f31a688e4dd5d2c4c1bd69924663387b3a8fd5eec1713dfc56fcbddc216a944f2a6ffa9cad1d185bc92096b645deea962cad37a8f4c1dbd0a9b0a6c92a37bc851c5068d19bd9c7478f))
(br 176
(pk 7 24 0xd9dec6736f851c4df1edfc4de58147c02e347b379d7249f3087b241cc4e9a4fdd49bcf0ce0633c3e2724b822e0ce1f27decea4f8859bd51353e171de56e0ef8c1609f5c5cfe45d282e02e141a740e276abde406008babf0193c77aea5179b7a5a6bd39c73a8af2cccc971c5c8434b5193a264f25c67138ecdbd100bf9366601728f569449a2f6cee10107c961d45ce53e6cf4647f7)
(br 188
(pk 9 24 0x49a2d924b89016ed5c0e9b6202436c85d8ca3bf61e01e351e650bf455326f67234cc2f53d18930618e8953428aa172a6c3dbf6ce4301230c634625e04ce0d5c04a9b16f91af86153612dc66582b32304f8e1d95b5629d8bf8051a2a6a971d367f6ec4cbe2f5990c67852a449979395a9bffa58c71b3445e6b7fe6f99c616f62c021788d8a5423f7826765998e54c8fe394fee7cb7c670cf067f20c467fc3c5f6bffc2f9fc638ce162bb542ef7478c4df5484fff2f11ade940ba9f7a545321a88b7e1275ef7b3853c0b6bc6956f9b3c433df18f6175e8be675d6cf2df0f05f961d56f3e0bd6e249f39f51d50f617f271bde7b1314ebac85a92a6a37bdf2e34f85e3c173559e162565aeb7be94933e67c5347a890d2a4f13ab43874e178c375c7d8510a0a02812193b1a37db24309f19758bc55e47d67d0759fe393ef9098098e5146eb401a7d2a135cd7b577cc5cd6ea98bacc755cf995371f6e5f004973c0097928166d897a51338cae16a875253138d3c93317b0993e02ad7f1d)
(pk 8 23 0xc91c8b82cead5f71b82137b96e3242ef7a53fe962b4cb37ecdae8f35c732dcb31312b57bd067ad6e85b123d441cf916e55dfdff1be535389f5ea5c8b46954662607c1c47dabbfec6f9a27cece4e6428c332d2e6dc04ab98e74a746a139f2d4f40e705ad54c7fc2b11661fd727d66be1d85cf65bffc472fd7966beb922b8ec051e1bc95312f3e4e967ce2ccb7fcff8b8ccdd0b82cc74e2ddfd1e0145d288effa3d7a45f1ca5830264fd9bfe54d2c8b47af58b7738417155dd2af2f21b3c7e1afc98bfff17c4b7a53fbc7bdf946bd5d6a90b81a719a8d2ab9b0a957bfe2cebd6ab2c5502772fb3fe467adcc575d28c4633e2627894f662cf096eb7f17ca24e6727d575ea3c4ead1d9b))))
(br 121
(br 171
(pk 8 36 0xafcc34e82f4a4315e69477204a2ee251e54dca5967ace6bcc127daf4ab5587804ea0501772057c9a092b42f8ea2ba7d3a437254ae49a956a9640a56b7cffe142cfff8253a48ad59814ec1850238b0c9adf528278cd24fb2d3051bff248e2d561ed72b53c568e53e09cb52b1297dc9b7b00694f6622511a64765fd24f539ffdd35ea38f966dd2cacf37c9e5947a5476f72680588c6960ca50df7204f0d1ad3192f05f8d6b8cb967bdc326551b751e332798bb84db0f2c59cc67fdf3199f0ca7610187532771ce79c94f11de182e9a2b7f26c394f62ffae6698134cbcb9bb99f4a3bb3e344782fb8062ce4d7b1d)
(br 176
(pk 8 23 0xd7395eace8aa44b4700979de6c167e5ba80d4a67d27ce5722b695284c767b2a89c6664cb32d1c65b747de3859b971cd81f9f1c95e49138e2a52eb4716754c9f3a9c71e61e35e6c744769279ed878a9928ec8fbb727dfc71ff0f9413fe19791f4eae47b330bd1efc3a5172e647f7003e8b395a54cf5e65e927865ed4a012f075dc32750c806885c9e6bd287432f6c9098cfa33ef464d8cd46167e5f515264173dd182e7b9f28cca51fa8f6ad7b80d4a137c30e3e0a94de3290c7ab995bc74e8253e2f09b941d020f987b5e6ca3f7514d)
(br 181
(pk 7 23 0x569ed85379901b168d566595cdaa636117a175aa35611d925665937b5a6302e3b5c662a7ba2a8cd2ec72c325b920e8585f1a5e8f401f546a1ed69901d592f54c2fa91cee8e7485eabb7466c60b87b7a2f538e5fc03623d8ef287f5997b8c16132a52ed66c177c31c9c7bd1992f3c93e874968d029f0c7fcf8f0c7942f4bf5)
(br 96
(pk 8 23 0x8e192bfd2bd8f23a75066fc08c37f9f35a9760672bd97318f4b6e3d2197ce1be65e9c4afd7a578ffcf9edb7528cdca582035cf748f23da54adbffd2c6e986a3471d9fdcb6647acf3e6c01479ba8ed2d79b2142f337ff7b9ec4e03569bc1981b3cad2ab741d15de91d66802ec09f4df3c308d4be2e697b1eecc76a59b018cffd3ac9b7f24d1234241fc8fac41f214573e8d27f5c634ae300ab5663fbd8fe8bb31664be2cf363abdcbc55289ba1289c65ff9f0ea34be5ea327d84bd3751f49baf6539671fd6567cd9bc1375)
(pk 8 24 0xbce50cffcdf4b0f5ec744b047bdfb8e37d1c01476bc5fe081fa33fe2e0be9dbab561e329bc12a323b0ae38b2df0f61fa21741b107b4d0be1ea72a8cc06516337aeb62c63323defca3cf2e7c71d35cf601271d8ae1327dfc65539af8535d3e33c6f51be1c5fdbf41a3405aaa77043abe014abcacecf6ea9c76d23dbf8b815e7c944e2591e4b26dd6b551b3c741647828179827b6bb7416052f043c3ebe27d6a97c665eca33075ca518778eaa0195acb3d8f98b9909c2b899ece32fc287b4f19496e31db4f0461b828e0ec1b19b0fe97579b59816be9d6d751d3b7e5ecf3e6d217a9e3ca27fff8948fa3e346b8590a0fbfe32a8c2f313e6cf6943507c65019ea3506a712acc08242f02e6c653e7aa17dd4922345c13c6f7a5)))))
(br 171
(br 96
(pk 9 29 0xffeb6f4aa043098f897137a3b2b3b579f321425ff8f4c6cf71d520136ed69e8a696459deae7fc2e428a6b9a54c47425b0c4e6d5f1a91a9e93e3a42978b329a787bcf57ab3ff989acf6d57121ed120f5797a5312e55e7bd1a9ad5a2aa34bd1e6cb9af45eb30e91e8c6b408c35533eacda98c7712cf9b3ffabd467731a0cf8661359249b6f93c31ca612c7ddd2e66a71e4d85e4711a143a67c69e1984cc17cf9b7144049efed33e5ec199767366cef8638966d68fa0b80de194ad2cf3f99a3c17cd92e1d6945e98459f337d3e6e9eb57a0c3be38e232cdb3cffaf8ae6afa2d698cfc36b474376f66c3ae38bc924f7728af59e5347aa6017fc24db8f4464fdab3c853dbfea924824028d016ffb0d9e4a7f04eb43884acfa4dc6917a62a8dbad5548e45cd95ae3af8164584f1a4769330ffb0c578e2047f471e874f6491274c75139164d8ae7b248ebbf0bc245ce3c782e71d861d139884ef6299ad5687bbb47a599)
(pk 9 26 0x3480906031a6331ab8d73e3f80988ccb71d1bfa551b32dc0b7e050b527d47a3eaf4851ebde317f1fd2e26f7e8b6e804b7359892e957b85d1aafd1f4a312dd4a9b55d1a49e99de74bc67acdee45b4e340216d225dfcca0ae0ea9494f799311463b3f575eacd07c704bbfb8cd79acc45eb36fc634b576919b753c4b9fda4c51ccb7b99ce3b49dd46624f2b48e4b8670b070f0145b4a4b98a74c67a030ad326619b498d989bba6970405d7a3caa25cca3dcf4a50201d2621395a6730b66e0a58169d9f14e163319ceecf49a8dbaa54a94b730bacda4a6765a8674c9a35d13f84886775385d4633698ce3ab8e8307643469e8a6830ba3e4c9d25cbb274b74282a67a2f9356705a4b31bf927abc31bba2ce38f5a6ffacc08abe989c8b2a68f196a98c771a8d35aa269ad4e4369a7ee626a890a497125192737a68f22cbc93336b493ba8dff1cc6f78182e4315bf92613a1ab433ee26b126c5eee3a01658949e27d2134178d3212dd7b))
(br 176
(br 106
(pk 9 31 0xfaf2a93cb2a3cb32dac2521a8c3ad2e33008e40472e1872e1d3a730f6889cd2e592147661e6635c5f890979b15e864d0b2e1cb3593c8f473a0b857ce9d49b4c1d50bfdc65aa85cce0cce8af268e28f358ce3b569961d79d4d6677ebcc3cad0f843a3395531ad4603786091c49e6599c57154f57aa43ebccb551f0d0cc996593a8e4c48d7aa01058cfee19c04ad1d62aa2c7203f2aa4ccd54d95a9a8f2a404d767851543345c9deff90a38b76386578e794b3c283e4f2c8ce4bcdaea392cd19471e4fa7754df43245b97ad389fa33a84b77af48b59a3fdc05ccc792f8e19c9abd6ca8bfe54c8c7af1947a8dc14e964e55a0c726d136e674310c4b722cf1bd5aa672ec259d53ed725dea008ea22d544bfb9c1170eb85cb05e6d3e6453eff5466b712c02218e92a9d1a9f23c963245829c78f89ef5338339987cf98339deffa3fca8f1902a5c3ab5cd7661c28b333d52c656e018c95d9aa5f53e2bdc8f5e1d0ce649f7c315d92d667207269891ea32724b33e327)
(br 101
(pk 7 24 0x30a8e2a91d64ee35d995507368f810ebf2c5c33c1395529726e3443d5279444c32d3826472727404022fbb394ad395fd66663f8cc782672e9a300a8fdcaba8e944b214d3573f9dd45ff479186edac9217194231302e5b55c107302fb94694660b88cd7b76c292e54c9cbac2e8e67)
(pk 9 37 0x270702e5e67d06a77bc80c328387f25038578e9273ecfcb6ec9f4eefc093c1f4190a194eaa4c927f087f32b9a3c59c0e255490acfa79b12cba9975c4f8127095ae552b34a7cea54a5c329d03a1a343a9c4691722d879fe941752b968c172f2663fd9b91965e25498ac8647e340adda3c328e9b25d3e6fd4afeb711bbf49a7cdfbf8984e679fd6e029a3fe144f92c3abfb97a8e52ee08043e39936142665ce8ff4a2de375427099ca48565284c134e92c3a4d729cbf9c117a761466529c93f1843e3a8c462f25c01dfcf957d24f4789c66ad06f99139272dbeb9546d71d4e08b99c4b8940eadd3ea512c4fb3e8399cd9c0d062dd4a6529408674fd1892e69c0f9cb8256f08670ff70465192c1f03b8d4a6f2f16e8e23b3ea349ee516e0525c8b03a0c4e05d2b944bf70eb2399c0b01d5f92dc711a745f4a771717d13873234cbd59e198f6a91d4406389f39b37e324df93add6613a5a7c5bfbc85c1f3a82f2ddaf23bdc0ba502734e390985d3e8d59b94cca995a7f6b)))
(pk 9 34 0xe54b7abfe9b4785c04670cf43c0e258cea989b54eccd3463bf161dfae9b598f4677fd46aa7fccaea6ec0b25dc6adc1338a3c9de50f43d65b7f1a86ae547bdc16d5f4e4694c72b0b78c7c70bf74e5a30f431cd9dfcaa333234df85bdea982632673ff0655c1c554f24c0e9d17113e812ea324951b5aab90c53378cdea17a8e89f0c7af28148b0993c04de631954c13996fd8ba90d65ef56b8cdce628cda593663098cdebb213b7ef7312dc2602a725dcca78f1d7b004f6c92590cde4e60f6cd47ba0755c2e4de4e24c92dca633893d22db21d376a4bc17105d9781258acc6a315d539b394ca29dfd3c9b13998ef5ad6e95314c66649bc6bc581817d980dcaa914c863dde92e6cbe3335c68b3dd975549bc66a319486055a21936dda9ff82fee2f5ba33013958ce1cdd73e946258bc53358cd7a8318f363795ccc58bc9646178f465ad14c2f4b5193c66dd03bdca98c2df44d90103e9007ca8d358c666230171ae66f3b2ccfe4f8f17d25c89b479244e6b2cb7ec59540eff8e4cf94631a39a7195125857ec48b512f89dcd98ffb94f7ba8c8d025b8ce13cf)))))
(br 160
(br 121
(br 143
(pk 8 31 0x4b62434a9253a2f0484b4f447e1770ab8b14bb02b5c86333e13e98b659c9f2f1decc70d1090ed5a8320f383b272bc6f4f02e0bc0d895a3d478cf3ac48e716d5c2f6191fc2fe082786c4562bdba4f15ba4ec645e19b7925bfc28df0ed8b182f1a0ba8d3a273ba7dec708afcea757e9823d35e0551b544ed33dfb8558f9a997c662f59b7e9b049fc0863d694e5ea323ead46808ad4b21acce3d315e37dec79e2ece396cfc02128305e2b62821f)
(pk 9 24 0xf9fdb74e731d527b2b4a9a0db232a22a67e52d99663125da77ec7a20c78c415ee5d68c7997a379cb3630bd2a7f1dbdcf9824beb325d28d34a04f6de5987e2e568af19486a3c128c6ea09ea9cf98deb6d3309e69b34b8c5c47b79ecec6f43255ed3476864067de9b547523dbd754d9ed57511c78f026c51e8d6eb2123ede4e3ece378198bb353a218f0656aea7d9ecea7d817ccbad6c41090bcda552af15e54deed326d3cf6026d2a603c61d51efe47ad866324b2a993f671c6a8acd571f978965b18bd79842ffb31767a582033e1a3e87f7312dc6331e2595e5154c7f43007ecc67647f1c13ba71c4a6bba72db890c7ab885a69f59a58f30196cdf54c25a033f04a96f60bb0db4630647ab457e9db803e712e54c60f93c3be9d30ee5efe412484e3f97d284cabbd879a6c965e6f195c25822cee390c4339e8dcc4b1302c59d044f529042ec6c45f1cf440ba571dad3e1abf624901209ef54d304ddc0a3e6967bf7f5))
(br 106
(br 120
(pk 6 16 0x4b432489c6639409d93c568d25c3325c64122f7710dc31ef320f8ea11a5847736dcce19c274b8fd6c0385ed0080c87a68f)
(pk 9 23 0x1060387c5f96a925dd128cabc32de6e9576865eeace08265af96ba959ca754a7cea4f198ce266e848da6408759d00c6f119904be60b37a58a6830388cafce38bc0e1f03fba2e6907c0f466e8bc0f366b40655179918ba7389558f0aa1f51378240e660952e835b93bb42f3f8fd06431184c0e0588b38305e759d6e81dae03a752cda123380a10aa6204673952ca3058eb03aae5910b8fde8f08c16b735ccc63aab36dc28648f0737b75665987dcad94180e861ded048759d12c094e4b7cce533938aa6d0bc663da29d378088f0ff298b876219b6a7c9c63ae2a9c4da332a99cd207435b04e9721c983b19cc90deae555d1eb3f754a75a4ea12eb7033df8c05be966032701c1f1712faa59fbc8cccb2dd1f3632fd41f20a6c39b8dabae7bcfe9865c69ea8794e5e6fd532083d208ef2cf551a4c8b15e4f135984e6625d0def45060912dbcc3ca8d0eb22cf9b6555d1a896f5edf9be5527a0cde673d4e214e8b21907d49e3b6b41222fdd6620b7a6c67313218ca8c814634e8f691734c1ca712d5d5365381a8cb7157cb0b896990ca8cb72157546a172f198cfef0177))
(pk 9 29 0x34d2aa464bc965bf211c42d419245e9d01197eadf4d27546adc49d53d5fcf51965a5c669b3d464f319a6cf74bf18d20e798ea4b8deb70b53a024e2ddeed20b87c867c3fa3d464202b9f38ffc6e085a276b9af24a0d3a6f25f942941fddc13ddbcce38f2c04399ebae213aa3496494f83e266a9ca6f7bd5747a9da5b29d209522696048b8f9ab546031900c13750138366018380b72909e1b655305f482485396ae31d735e3c41a334d9841d2466bab49e0201366ea09278ae6abfaaea72afd9441c71e71530ab45f6d951aa5662ff2ba99c756a0fa7d81e7190cb19ceb34b71cd8d822990464578667c866f3f9aead38d369738da4bca9c2e660b9c472e5bcd851cef3f71cee5d204277bea857a4856f28099c8f13d32cc9e4b9be8361412936a9051a519e7ee339a42e94ec45924feb32ca7536719980b55bf2dcf7379bed904b9c0587b7e413fb8c5da768f33de3388da54e9b39ddc55a31558cde02dce47f61df5794c033bb95466f51ab94774fb07375ca5f484a989c0e6f51bde568c7371e19f4c53a3d36c41238925a643719ef3397c9b568fd64ba9be236ce4149b484da65539fde56a6c0e8f333b5b)))
(br 164
(br 121
(pk 9 24 0xbe558bfce2e4f2383e2fed2483a5ed1a51c4da52f18ead72f0edb754d900eafb82392d7d562e26d56be59c063f3b8ac420b27b7e433bb9c57c610af93dc20fb9c7e772c9d5fca2f7419dc5e6f877174d9be047b9c52ecf86e70bb6b4f19ff4c027731a8dcba43beba8af94b5609f9cea4f12d1ca51d1276abf0357b8b8bcfec2967fe3dd9e7cd75a51db5d3a32bada6473b85fb4f73a925040e9d40655196aa6c56d71983edfb6bd9ee267b30c7417e083ebd07bab7d9f0ee7b54a5cca517410c225b1dcc2c41729593c7725a184c32689d2cec696e82cdf73397647e25ab520bd79b225cdaea3d09736b56d5e8f6e63f5820f417ab1d058ed4a0fb69f0c0c9b0f764427e59c1d6d71d4a4f16701c7d185fd7b8c7e16b6e2cea305b752aa32ecbab6943d04968e26de64b5394ec66f376d4b5415cd563f3b979571fa887a1ef0bb8ee3a25b7f382f0f8ee3ae77b89b1)
(br 106
(br 171
(pk 8 23 0x318ce177b89c6664045672a6058167512e594754174a9bfca24f96e622fdc23629b13dcaee8d1d1de4cfe2995318caaeefb6eb4b77b38f4de25d850e9932cbc0136e3a3c8ebb39be8843f5cd6a352727446e08746459d8a6d2cdd9264e1727a0ca23b62ddda0e8cfaa380bb2183a930b50654c9602174acd96f2715d4173a96fbf1ef3de973de3a8d72c3adbf4d8cc2edb8784ec3c973f)
(br 181
(pk 8 26 0xf24b9052c9ec4cb2745cf7e1e6b24b7e70b7ee3b6544bd62971258cc9869d6b72d1adf89d174b22d4b49731aa614fc11e94fbb31815ae59613a8cb27a356f8507a2f7518ee827ee31070cb158eb452e173103d18cc3f91a97cb70b8e3df96264f5d4ce25dee62214312f4e3335dd1aebaa374674b94ec4664f0baeade1988c5e9b518a6d91f5e5b84c0e6146a324e02f2dbae13198af44f0619c43104b2b1827268d4de46378646b7343e8a63968f84d92e74613fb1098b9cc339c22f878a2674b12ebd1658a8dff69904973628d1662cb3092cc34d8a333bde739b0ae359d5029f69b5cc0a8d5e80c9654f7e12cc51af7a2b70e5d925ac938e53384d26053251a663a085bf51bec2e27a254cc475ba4581)
(pk 9 32 0xea88623adf90de85c8db51a84eeb728bd1dd91856395789d1d7cc82a369006c2aa00c8c7a63519904db2962580c3041d3c8a6a1ea369512adcc0c50c922e0fb0a42468d4034d696d192a87baecb9dd5b751a8d5c32de1671b23b7336504ba81a8cc66f07049199907cb7bad734abd464b2f01741d93640c045e6351b8603ee957268aade7e2c82fc10cfbc9746adf9544be38470d41f1780b0a0eaa65b985dd38e43cd68189c0752bbcb71ccb754405b509bffe2588b3270c796b4b74abd75b7546622a9589fdc69a251a8b6e1446baaeb0ea84f7032ea794e9c1172dc8d49c218e9980ede0b9c713af4a9ecef79ff836516d5e13499ff8f96a7367ec822aeec2367d31b0a02bd5182e5e0bd11890eb081f5644339cc06bacb72399847ee71ffe6f02f75bfeddb0a5513a599d317555c6126aae414de4536dfed879f7c737c7a6ca59a74546d231476ea4dff5bc8c58d6739b)))
(br 108
(pk 6 21 0xaa06335d546830b808d7e17bcd79652ed3a4fe7378de79904c2a3013273ca8676a74966b1dd843b798c975bd318ad1a84772f6e94f06d2211d8597b4a17b78845e06ac4b1913)
(br 101
(pk 8 27 0x35cfe2aee66bf393c8e32da0f808b9566d9b0107cce0afd262403c28ee7fc1f358ca2eb993c8e339ae77022fbfb6fbcab4971bdc0143aa3885b4e0fa53a8329409dcd3ce6f8f313992f235c645d64176b364e205a48044e670aba52e19dbbc2817ee2cb794baa69da193336a9f5786b19557c76aa9d369d213cc66ffa6349adafce6317d2ea524935b5046b8cc97010b7fd1a984aaa507c4b9513)
(pk 9 28 0x5ebd7fd736eca5233b897354474a1d01768c483bae8fa346fe89dcc66f0e8cb2d1affb5c9c1d38adc1189744ee04de1d219af97ef24ccb0b7f196fea50eb48b3f18fe073cb6b8ca3eb75d4710cde8ce65b7b48ea2e0b43a830125975a52dc977ffdc18923235e9796ed268faae64ee7cc334b83eda512dcbc8555ba5c4fee15acb48169611b8f9cfe12ed6ed7128e945bd5f81dce9d719fc5c2737cfe79b489723ff82fca0b9d4039ca3a16176bb8ce515a35b754a35f83a272302dfcde9d7084cce3fed736678325eee47378076b295be19dfc8ed717a7405ce5e899ce929b14bae6b1ad2e7b9c5cecf5bd116e130128d1dcfff16e339ab4a134b0760c5bb9f76288e81c07945b8976fd20eeb7728ba349c329b35339db72ac7429995512edf2ce6cf3cf1886a54eb9cfe172dda4ee5e9794a6b3cc0bfe25ca64797a6b50d67fc9e94624657046b1719c753f92ef76d3f)))))
(br 146
(br 140
(br 108
(pk 8 26 0x164b218fe8485655f90d6a4d39c2cf98aaee1ee9157de30a5aae3e3ed1f1f9f0bc9bb397a2682d571f1398993c4e76a12dccc5bb8c4fb3e5cd2c8fad05edbeabc9755d11b73d05c4ee31d258ccaaf74ffb045e596e49fda03e9cd06d2f7b6bdce52a9ff790a74d59ccef57610f189c2e8d4ee9f09daa1f5d4cb52f318dbc7e8c2cebeb25750872c2643cf025e74fb6938aedf8606a6d592f202f65174abc27cde5a5304aa5cd2d856a93e9718cbc4bbb9b43b8b5b80ee5e2d9e3b25a8a7f0f)
(pk 9 28 0x418849f3c8d439e1633eeaa55e777fd305aec2adc42d5219af2393d4e4151f79a69255cf8a727cb0755fa7575bdfc6013b25c2ddee2551e7b8c92db897cb4e8bee141dd51daacce35c4c25f7aaf824680c824931a9d3ee339c08747633da9961f28d56830980e917d2dc961d7baac053a2e02d2a38938bda6957a60b0f0090da64f71d592e2de74921d69f3e63b5d62d5ef5671f81ab4d2af71875b6e4f61e7cc92e08ef0a417fda7699ef7af83fcf2dceeb57bda6d2fe094cbe34ab9cdfad4754acc125a1709735ed58ff3e8d2781f410fcbe97b5d46d928c739da0abf5e947c2171945322cfe0f7fe2d55956096f50b9c652bf54c088296d9d21674f8fe7ed2e1da5ead47120b9d46741676baac972f2d51974b2ca99a52c2cf3ada2bc71d318464b87164eba873967279536ce96a89d7503153f724b9))
(br 172
(pk 9 24 0x2ebd2084c079e099d53ef79fcf600d4671ef51f9ec40f90af0cab8e25b21954e39f31d45e04fee4cf2affccfa1398c426096af7ae102956ca8827d733885a332f0f47867ff9073cf69fd68e3ae6132c17b8ce19e54e73cf78b0634e8f098091c673a8edc6c5b099e0f49cce11dad11c4c767ab98cee240a357fc3d2fac21ece83fb9468ec099e86390e8b8c2b0429aab891c7cf4292e33d595650fbd2f38e185c99e9a739b897db8e0f91c09c7a26cef9804aea985817b12d95371b090a2f5443a1655ab099b24e87d1da958b33184e74fb7dc241cb0189c5d8b3d9c21f10e0cebc530997a4718f0811ec5773989f022187f673846175f4e21a9dce75e972f44fb454ce25f6c556c59984fd1f0ffce70f5f62e7b00ffdb2a31db8908fe71741364b6bd330845a018322cb05ff51b8eac7381c59c6d737c1f6a9ecc91d7de13f5752817393e9dc859c6665d5a3c022ee38c6cd4482e332e9)
(br 176
(pk 6 21 0x3dd5ceebacfb1922f9ed94e9543a1326956f0cf7ae6f804d266e33b9f3319367c335d671f3f0f1553f1a9c60ea699c649a40d2e0cc0ca5339bef7c593e73987598255614df61e4baddff)
(br 68
(pk 0 0 0x0)
(br 181
(pk 5 16 0x15303ced95566316eaa6f9f7ef70454ccd465184db29d7b9fd0544e74b7fc67)
(br 192
(pk 9 28 0xcc5f1735c63e3a68028518eabe24da6717dcef7391d4a82e7bcafa2d1e6b99271d34b71eb6e31aa671c03eb6de9f6d76ab43e807c49f32492ce4b39e59c4b25b2a327d2daeb478faf6c84dfd79f33946beca5d73ed93732f403e94a835732db28c91aec0e5eb8bef9975ff5e35d3078c7589bb38665f65b6539cc9a07ad2ae02dcb2475559f31081a3db2a29513bdd5a1c685341674d414abdcd7568e524648854b6dd569cc09a148b6ddc4a0fa25a7f7b8e8825d4c9e39d45f0b99c135b883b38abc5f1385c0b037bb69aea21d338be6ce8466b70093040cea0ed7d304f99cab40ba6a0efa7bb7ccb208ccbd56e1e192bebacdf6cb8e71df36cf1a84d3937d0b4627328c08ce491c9672ddb39f326bdf16390b95710c082cb2a5d77bc853c3ce16f93ce739c2e6325a15b8b716713ed1becb6b93fde2f7ed6b1a8e43de715797337ccc2a659ce7d737dc2d97b93c02c673adce7a551131f77ac5d191a2fe58df337ba8ab5897aa335da5b17ff)
(pk 8 29 0x236f1cf4be3b538ace164e6f8c45d4ed52a97a0433eadf165cc59d2c27f71c7abaf975ffda8e75ba8af55300be66dbacdf978b7630f7d5d812dcf86760a74842ebac17623a0f57cfe02137bb5cc6f7b8c7667198abbd23398e8c55ed482bac667be8d3a338bca9f04b5309a68db254d44661f02fcb19d46ff9096fef4e8353893ec6151aa656957e27de12b1acc064138e9e37cbc03ff19c66752d42f6255d9895320b674d2843179d438e6154ee6b318e2f0b7d87cc0dc75993aada25ced42b3a5ffc670f68d4a5285ba4037a2f9243a568fe437d91670c3a492b476839f18bd946cca3ff17edab)))))))
(br 106
(pk 9 29 0x1b70b996b47926b10bc0492e55e7a42af4790caa8cc191d630ce32ad18c0c33efc4b4b82e95789666b36fdc9ff1e4064f5e8758571d0fa72419463abd0cc247eab8ce5eb6f1c729e20f8e7a192ac3e95730c6a22c66feace75ab1d4cc96b58dd61676f8b2eb7cc4d7d96e3c9f6391d2ddc2384ea72040ed58ceb559c1d1d4ce19c5957d4c179ab5381330cedcfba308bb621d25daa73759f62fbc216814df82c092e05b924ab44d1fbe7ef36755ab38ce7af2fad91e4850758dff3de76268eb3df7530ac95d6317cd0fa16a3598cc06c5b6eea6b638d1ed73580eeb1341d0b074cc531e9f7c71d80bff56649c6f9e98c3def37c2711c4ee4fc6605259ad55f16d30269ec9165e90d66d36ca548b4783f065593e04c69c27c19f6068c3f03eda051e45acc966c9998d8b5b0fb22e88c9fb7e6325b4c4c4bb6adcda4b09757645af4065bcb2b5a69ba40f7a9acc042e010b55824ffaadd4d5417d322cc89e06d75177)
(br 101
(pk 9 23 0xab9732b4126fbfec5987ad551fb16e098c84abd294bae65a5d3e67691f3033d795747364c584cf3199896297ec824762c56bde96613d31004f78902c1de4cf9ec6d26a99aea0105aa69a30c786b4d6decce7325a59614b97c702694d0992e36be6f30076ed66973a3f5479bf8ebddde55a0cf3caf0cf0a2a94a27278b866169f338f319fdf4c6c90a3d62c66b32495534c6ffd189a41b6bdccf5689a64ce4fb099f4e4b9c8123266018d612f7217fc7ff3c64ce25dfc2c56d18aa2699c083d9d014b1ad13b971e9295ee52b589db4e5a4fe33d30c5577d92f8272da7f690117106163334bf95a69a5154fd4767563a9bde17a55315e432ce8d8a751e0bf39a68daa2bd04731a7dab483a71a73ccc72034f14e644c73b1f70c99ce73cdaad769c28e7dd8ce32fe7fd5730a7c675d4aab35cc06c5b7c19eb51eb67bc652e198fef319f4c02caf30b0a3355aa6ea6b521a3546338177)
(br 96
(pk 9 32 0x799960409e7cf7b80d28af4f8243ae16dcd28b7390c977191ed6f70cdfca518265cee994a77b98bce75293e2edbb76f7359bb7f599e869e971a17b9fd3c79bdd8b950cda96ac2376d735ae6a98bc87ef033ef029f739ad3a2bbdd2a4f3f89db4c2ad09fcf462173a754617a78ae4ba54821721a7ccfc3c17b0dbe0bd98f37f623f012ff80c083e6cf22cacfad712db8eadf81fb179dc17314ebccd6b7c6fc7d09def1e6458249e0b557b9be534a8078e33ebecf7e7a75eed76ba9dc065d5f6f79dd2ac51a31a51787edfbd33c9f3fa317901a94a5bd0e863cea54fe678642d1677330ca58027e324f1989dbf5688b3597aad7bbffa600bfdd4facfa4b3157152b8db408164e4f4aa348b3fe9294322f675601984a7d6b647ac5b9d2a64842aeb37f3cc26b7488b64b64ccd6afa3c7c37bddd66a35b)
(pk 8 22 0x2dc671d4ce1371acc863a85dc107c9c974f832b7f716efe25c3389dacb717d28835b99f1a340416f734c0546afacf683a15deab10f4ce010f3d31d388d6215ffbad28be339fd4a6296369d4c7486ace26e799e5371cdfd2991a63a9700344b9988e8678e617fd59d4ad4cd5529557a799f83aa501679fc9f33944cbfe01d30cfee3f05de6f9d58b33535cdff4d2aaf4f325896a959e3fb518b4c1601f741a55ce3d098cf55aa99d75a8d6ccb41956cf2483e838d2ac0b7e434f8a6e11384d7592e0b73eb86306e709e90c4933a197532dbdd2ea30173bb804bd62a5658bcefef))))))))))
(br 120
(br 119
(pk 9 30 0x131f9a864893abeffa5432ba9b1f907eed3127f43bd7224db3e3e6498d0471b5f8fd49216fcbe8d4d47e46eed0c2fb6c9aeec576b9ddfaf7471248d5f1509c8e5d4db5dfa3f0552cefc62c89c940b2b06ecce1ed71fbda781681c892cb63369a6a9b212f8ecc31f9bcb22b04b8dae9d933691c4e6d424f3ba7dfa5d08fb8689ee312e8d225fa2312a3e423f12ecb7197c86767727939749acf9065601eb86c1fb69244587974be476bbde76afc9e03fbb762b6b1ee6b4f91239edc6239d9bb23377c130d2affbf43d214c66f1d8353ba6da47d0e556780dff2d864cdbf0a9eda6699184435b48e95f58253518cdef5a54ac7fcc93997d14dfaa93e6fccaa031e5a64b1fa6a5e4dffadb436fe6edb402d348b760319c2b7d729ad238d69bc88ca6a7cfd23259ad7b6796dbeb8dbf01ac8195f2cada7b26913f4edbeb95b046ecb254eba7c9244b63b21e41fb8ac6b0c7ae77350fcbe4915af2ff826a4af9fdee7b439be552ca476fadf80fd63b8adff7ad9e67b5e3f6d0d88ef5e981)
(br 105
(br 152
(pk 8 29 0x10a7e4d0fc5665ad6fc06cf13433fbc7149a56c61b9fbbf49a551f9ecd62b0ebf225174564b12e914b5c95794d26cf37cf72fada8c07446baa8e8e3bdcac2410f32093c8d67c95998367e9548ca31e8cda51f37c46a92a86643cd79f32d34223584b5e4708fc95247325b237dd8c9abab9a6dae6a9eb5a5f08ce8457d08fbb9726e8b7e1876e6337b7ee4612911a9bfa4288c5e0326c8ed2232a991549afb178fc245d3c87f72393fa908bf5aa2f37c9ad7119af3c51f717c8ad86b695d3d99eec47d1c0b23af9ec31cac123dc6bdc7be53b)
(br 143
(pk 0 0 0x0)
(br 166
(pk 9 36 0x166fe61b3566f7facdef7daf99f296d990be4dea2dac2a93dbdcc88cf5b7cb35b0cbb987b6de843d66aa599d45f05949a6c4889623919dd924ddb5887f59ecd6b3249bcb69a311db0f4682f3fd7b4b921468ed3a2bc7239bee7cf67eb593a7a4d177762541cd8b37f358ea256ee6082ffadc98934ee5d35bdf9e7e1accad1f1346bfd1df4bedc93f63e3b04967f210d897b1dfd66ee340bda251eb0b1c7f5b76874d9e1d99acef0615987eed06daf58575f058874acad788ed27f129574d09769f8ba2bb5552e4924b6f73f8564a6246b6d128adf8693368df0bf58d7fc90cf624d7ceccb2dc7c59ae98b34c2293da7cfd640bd71c75f24816f75894d311b78f362feeccd551f9facba551d5cb836d764b2ea9a49b30ba252f28fafbf8c6467e91cc29b2f89a2b7f1558cbeacdbb6d6b1bd7a553192d463372ea9770ee476cefc3d6aa45f9b6ecbcbdd1f1dd543243c5562f58eadf154eeb306c664d3f32cbe21ed57bcc2723f0ff0f0e65f5f626cd8d6aa42cc98c3e14255ea93d79398af6aa6a75f672614fb3df865f15eb9790396cdf1f8ca1cbe9af7bb69f99aa9af73d9240bc2b5c43a91373c624b236af99148658fac0b771d)
(pk 8 37 0x18a3ee314caa6b5111b5cee27c4a7f7c92475032393efe5eefc76cf7fc85fd10f24ac4b0f2ca2914c84aaf95111997180b3f836b9fad7c32a2566ce1937c8e8d248cfd6ee3f74f76698adadc849f5b4d64312f86cd6f95123ed1ccd8fd71a8b762b0191f0a9a69b7e5f54a3575347d72ed727eaea2a32ca2995452776e8adf66b49a6b21512a6e32a9dc5666da9b1d1c91cc4b24d3f52ecc1e81d8d44ee2f1e552629f2c935b465fa3b19849eb19ad93e3b5ea341b35ef72fab314b691c567e87))))
(br 102
(pk 4 6 0xf9e33b06a4c9a89f688dbb)
(br 182
(pk 9 34 0x1188d9be48e2b03606c0d357f3100cfc23bb2487f615d11c32c6aa30b751fa3cf5b0c38a903214f98844ec1b30ab3112ebf87aecc8a6d354f80f689a03fb08aa96662772699e7b0e2a80cfdca2ccd761311d964aa7b2cdad0b2d91474307e861d0fccf1856747931aea4f2112a4dbb15bfe155447aff9bfd63d7cfb54891e48efee3359247af6f9dda429870561b0313a4b66c125b0c91845353501bf5939fa9a9ca775c0d887613d664df3d64b47923fe68d719adae0326a6cb6117e88daed59a8244eba1b44b5ef0a9559e4422ba49f5b8d366b139ddae3a239fa9acf3b825b52affaa4796b89fe57c7ac8c863d5137c9a9b43825fa6b3b9242ad7235eb37934c6fd11825ae2cb59dcb6e4911f8ac2347bf78c31224786debd2189248a7dfae34aeec4a4fa55ff6d3e436f590cd6844a919ad1e092a90cc6221515be5fb3506461633d378624776426b3b864fc46ffa3c1e9bfd61b11fe40dca825c62b4d5fc2ead6a8bfea9678a7d6fe032488c7904a6df23f3589ceed74ab8d351d0773541ae9943dfe8bf048acde630ebfe471f9550e23d3)
(br 158
(pk 6 19 0xbad2034d4db10b16ab8f74d2e5ae3fb589d1af91be0951bfe777acfe761f9917fc2d7c8f2094d775304d7b5a669bd8cd773f)
(br 146
(pk 7 29 0x9f3efb875e9649a1d9bf68ac7f625d17366d5c85379b6da2d0f4ceeb5c928d37c3bd2317b1882dae492e9be29279ec74bd319d223cbfe032d8037bd31183677f37bf47f1d6bb3beeb5da4f68d229d37c46ff96c064d61)
(pk 9 33 0xba44693b04422ba077f1d8aaf6030c7871af721753efe3caa51a7b3d0ef5dbf9b0fe542b1d7fda612efe9f7c855a526252c927aea3678edbeb751ffd135247fe33f5a53615394fb6c4d92ed6984df438fdec8e05bf40efe0e9e4347c832447a957366191fe15beb7e23e9a4c7669f1876e34d28b76f6239e40d597fc9203da111cbfb949725bfe6dbf436d0a68cbb81a9ab49a7fa4e863fa3b945edd54be48536c2a6346894b6da832ab3dae4d9b378754608e2d0b3ba3293e57f26eb79ddfc9f833e4942a1db6c3ba30ee4c3a23ce9f26d90f68571a03bf5445f8ac7fe3a8d269d4eb0a8f4de830e8fe642b7767b91c71751e7a4f7f21b68acde8ddd857d72251a4b8c4effaf8077f4eb769351b5c4e2b3b9b6ffa35ac15e56123b9182f81e6cde090ea0d1ee3b75ae7e8253a2b5136d3e42da26d99d84e65b592ca42296fac28fc659ff221374ee3e5189a32093b77276347f51854568f04b8ec2a3e55dd910578d2ad680c4e3b918d23b1e93a2a2511dfc5f0e7b48a35c6950489e1c2a9171bdb1)))))))
(br 108
(br 158
(br 192
(pk 8 21 0x35cdbcb77390a81ea54d95be6f47671ca4f781e1690c0b3b00aca7f7ca10b285c152be4067207d5ca50a9ca8c43372a46812c6bd8f3691e0f3c9f26d9c80a3cbc9d7c9cb6a347722a30d17dc62f40c5601d6a15cc5ed5e218d02eae8f7bc5f9514e7f4aaf9d9c6a36d0d2dfd61e91a15119d71cde11091bef4da040581b9718760f47eec6d5f468c676a30c99a9c25d2b5dad02e0bf0ce5c652a1b2df24e539dcd69d6d51148fc9d29ce4ca94fe3c99a96a235b7876d521ed29d6477158c9ad9ac736358ac76dad2db1dc1c1209e941243dd38ca5a7184e51f5304fe2cecd2b1f996d61fce94a896d0292ca559025390b544acd6937d2b6d0deda76b239449fd4a436e91b3)
(br 180
(pk 8 24 0x5991e4abd53661503cf4afc77cb0de02b2bee35281c07ddb2dc6057bdb4b29d058152debe5849d66a349e860dec2b5478a65554d9bde72e39f01cdbdd2cca75f7abe51ecb271fc55c2c0b3486da6dfacf59369f616eaeaa90f49c65b0d9818d672f5a7c4ef6017ac537c90b8c5713a7d4a4f0a8abb3b95a6e9c9bf79eb3e5df74727b35c691f07a3cbc2fca2533da55e6ed7a7a5e9391ef581c467ccc9d633108cd854d845ec03cb2a9ea3d8c7bcc29fbd6ec6d9ed4a5eb7)
(pk 9 28 0x1f8058153a3454e6e7e6dbeebf9b2736bbd6fc317edf52a87d1de447543bc948531f05a3e9f1cd39f94efe950fdbd1ea50b4a3f92dcaa5e7cca70ed7aee1785884cc55f90bd463b6d8ee447c9781ea51d8898fea4d868cbf53e67a86939367cc9b9b8ef22ce7af38f769fb513adb4dc9cc76331dd09f34fbd824eeb8344e6447793d555eb5f2d4f50d2ab1823bb7ac1a5f4dcc7f984225a7e6d02f947d6acd139bc520d3197f5a136efeadafb038cc76291dcbce56a9f26c344ef5b5b751dc5601ddaeafb1debf18cc33580b8ed2a5298771e17afddddac18ee5e5125e5954de27b30bf3e6274fc0f1deec3bf529537068594f1e436e9673539b45ecd6eb5a32a3d8453eb185eaaa52b5af55f3d62985e9ea94f86a26f7cb8e7e556133017377523d6af56338e376c2d9df6a26f5d45f376606057665aeec067772ebd9b4fbe44e5ee5b67049ec5e557ac5279184c5da8b651e89c7790f6cc090792ddc1a222ceab8335eb080b490a2209dd84e066f3e6fcd753193abed694efb551e5eba9)))
(br 166
(br 192
(pk 8 22 0x4d14b6874da9d059b6057ededeb7621a715dee7bdfc56211703d4af91d93fd4f52f50fe1952b9953214c29b6e88ce66e2fe6885374e8a459dc91de5b477eb196c2d9c96297b93546da5bb75c97daa9bb3d6af0e28b95c13b3fbe485b42a8d3903d0e4df7637999ca337737554cd191e8a43a429c4bb95372b8edd5b849468d690b9fc7fda0b8494af5875ea07ee9c705f77e477872766c343ecee9c4a72b96e876d6512753c5c170144b482efeda196d431aacbf5824b74a20c07760f108bf4e217f2794fa407b595a6c09bc0a6db676d03824d6d295796c5fcb3d64a833f89607ce8d70fa53a18be8959b3)
(br 210
(pk 9 24 0x344ec3d7ef569539f3ca7b38e16d502ca57a6140a72cf8f79629f95f2d2618096542215f0f6f9170d3e66e1589ff31eab8020a161480a7f7a1bee62adebcc2b4fa1ccbb865bdbb97d1e9f5a9e69b1dc34b637cfd644e671ceebd2abf51e3d6e9bc0ec7666a8f54e73619bb8fd37155f68d50fa7cd377afcc7cecc78677baeb9f61771d9aa3164f32f8e3bd81f94425f807a77cbd4045c0ba105179abb10fbbf4420728fddaea98f11faff57f2e2a866214f98deaaab5e5cf3193d3d7547bfc96d46597a869aa9d47bf4e5193d2bfd25f00ee99a0e2fbb9b6d7b31a4ee6dfaad4c68d51ea2a35496c7e1dd46bf5559dea38d9c05551f614b719b7d2ca6e170690facdb354aea06af485e61fd1b57d68f3865527f347ed33659e14e5c7ff996b753976f8545534d9a3ebf47c4f08e041617a76d274551ed30e4e8081cbe2e6b33d1715bf9364f80f1e5b36ee6d2a93e6de5987e06f4015ab36cc7505a7552233b9128f8fe6e2f8666fc5d9671e8703c2a64072ae430e6f7ac0a4381419657a8f197993ada83194681e6d94e766ff5094cb8d0c9cbeab30243d19fc662c8b94e175e96596d77a9d4170b097482f0d5ec3b387efbb)
(br 66
(pk 7 30 0x1b3859ba8247b7559b2c574c1182152dcd64e6334d14953be8bf853530b736f99ddeb46a59b5c8ed958503503cd4d1abd62906b74f67affcc5b25a06bcd0fa3bc9751de5be0b29a3044b5b3a3514834e66e3f7b957068c6304c37e65b03d9625ad9c0d4f9ecac8e2fd1a8cd670ef5)
(pk 9 33 0xf43b4ea3c662b094fb6723b0acb0a55fa97b8cd46a72790def0ab972c8093e546a7a946ab9a766f96c29bb37424bde09dc9eaa7e6012a8f4de32090bd4cfa68799eeaa1512d6cf52df152b98f45fb5d7cab364da7debc7baf5bb3b8be9a02017364d3bafece84b55e82a074202799de7c5f091366e32b63d69fdd71c669b6ca327e5d5ee435180896b6705a55e0ebe4170c6129a4b3e63c52799c7ab9cb92d5f02404abbb0f3b99e9f2df52479946b0e04d42e572e859a0918277197bd6c9cdf9ab9f57a6a66ecf42ebe79bd68d477915da55e290a5eb72fee2104aa8fc5f0a9ef1e723287d35319a351e8a49b0e3ddd823bc8969a9a357ac7a2ff2fb28e64e884fe1d528e22b93db4d68d6b85751ce9657c35e953ada9beb134733e4fcf9f735dc8685b912619be3202dd85d37527af2d9f25ba36b8cdec0253a9ab6079793d8ae175a87a4b4275a76703ad85fb7ad4cfa6a63d1be8d1a8b7b29fe6ccb5515d8a47e87b314a9da719be456237dc4b44a1ece84852f647f5))))
(br 164
(br 210
(pk 8 25 0x1fcd78fbb92ca9a6d4a6f5cc4b472f3ef48ee0c9c69d7c07eedb4da3a2cbe47c8eeb8cb6a1007eba1cf1af3ed09186254a16179bcbd02836fa03219a9908fc3b960eef9434e7f614974dca7a5059ef21812940b9ba0cde272b18c741a086869ca72b4dd960be301efb3fb6a959a4b89c167bcbc1a066d03e375431d3886a715a3ecb138c8e85ebda52978e06ed03b3635bb8cdc75cc79439536f33c4d2ff93e74b6cd56b9d83d3d19297d8f214bed2c1add4d25c4b6f0a68d7acd0ee97363307456326faa9bb1913c395f8cc3509eeec610c52ea6cd31b74a98ea1c4e1da5b6c7052c972f296b56544ad3b8d1a4f69daf6728ed2a3dfc85c3b2701c2c3b7cc16978343b3dbf84d2f1483695bbf7)
(pk 9 27 0x32a9ab4e59438fc774dd4ada768d6580b5cb7091fbe73c6d9ab4e952c93c171f0f33626a347edd8e5c0f6ee9db47679a6f3ccb324dfc92d08aad57b1cba16ea1df64b37a5432f6bd25a6ea8d0e0e806c79e557c8cb2ff5d864aaf6d94cf2ac6a7999757d9c1d7c82d96bd1826ca1a1c477cb55d36799794a012f696d469c73cc0ea2956ab69d8c6d50323e77a71e61640f5f71994deedae1d46a12dab8030704a34e3d94562ce4b33cc8968bcd56b422689b9e3f3e5dc342f6abd9487b03c283cdd51c5d4f6b253be404c6d54dc024f3cd364b55c2c2f7b0e9485f1a83b5f538878b885eb7518c6f31f875aeab9bd1aa6e9455ca7970f286679343433ef6593843551d876a7f93e6358ad099e1a2a9ca3a957b2ea8e1deefdc0969fdb52a126f3b15d8f7f26d8f77ad753a6c6780df26f2733f76472f1bf55a42f99428d407a1c16a25552a6e276333))
(br 180
(pk 7 28 0x3bc8b93e0166a9db7bd613195f9983b1e551552ca9dea754ad24b478f466431d93d1acda91bf9e0166a3e5381874aa8f0a9788cdd9496c9fb53761219a115f83d62ed9a29fea76f45feb7b8ec0e42b547934b6f94708eccf32ddba9b)
(br 167
(pk 5 18 0xafdeb613d8bb54b6a3438bd062b9b67996e5f03aea1afd)
(br 169
(pk 3 4 0x85236e9dc0d4d)
(br 202
(pk 4 6 0x10ea14d3890aba81ff53e2f)
(br 186
(pk 6 22 0x1babea2722f4dc76a771c057acf668475f9ed84a72f29c60a885fbb0cc045ee57233c8d44ca3785475ee59d181dba773f1e6a34e9c954f6537c89b3687)
(pk 9 30 0x1b2a68bd851eb3daf5b39e9345e0a4bd0628b8ca5bc31f5acd3d6aa2c90c2e2c9eb9bde8ca5514a68536a13473a33d60b0bc5c9b9e2a9ec2f7f86ac27e770db87af91c928ee2ac230da81e3d69a3a3fb3c7bba7ea3171cbd89aaa1a179092d2aafd852aa7d6e184df7040f7e605149fd44bd2af0a64edd955a506cf3b998fb59e7b18f93b9f9fc3fe39edad51b698ea44d6e8cc894f8f51f549558571dd4e317acd851daa47adb0a61d198ed4e07016dc7a54d9a7ff4b30753a1a8f9089a469f6157c17f191f03615525f011d8f4a99f30a9af30fee44d3b814842bd3f2db3638d0c04068d2303c76951589c239f1c6465e10a548ff0dba773f6589b36118cdec1d6d9c6c633c377d33c3d8a49717b768d03f8d8533ed4ee7e6db74b74d8ccf40d00a9cfe3e1fdba79a7ceec28a4357c1d06dd44ee7fe99e539fcdc3888c1a5f4d8bcc3660f30d7198cc29bb501d4a1f547f01969d848ca5a333cecebdbb0a60c0e2b3b9f897fa67b6c17ba8170d1d9b66fdd19a1ab701beba97c9e687f7)))))))))
(br 180
(br 102
(br 166
(pk 8 18 0x4f3d4743d3b117879ea0e22c09b28eb7c906e391adf972632d75b4081cdb9be4d5485de626bd79bb7246a11369402e538ea50546fc996428b1ad5d5d49a5b54bd82d15be48b29bd24cf66edb7187d14d5d1466ef302d7c5d28a2dbd0e2fc78ba7b011099d066a645b9497f5367549345d02fe3d78082a672e9fd1e766ed37722dce485895b404ee7f728ec5cddf9090635d0a7d4f322c254ef92383c0b0b9ebd1f214f93e55e1c842e5f2fc3beb)
(br 146
(pk 6 26 0x214837717edf545ed6a6f9be295a8a6e493dc8ca33bf97b8537d1ea38e59a0e15258c25e3d8e8e38f9554b4f64b390ee983a71caba6d6d29bec79a6bd0099c5e2ffa42b3379e6dd)
(br 164
(pk 9 26 0x3a0c83cd010a5026d8f6925f0e668e8f3231dd08877be385ebe80c7b011535b9e612048677716edbd5782f5d019edbe3090c877bf95100e09dd1de4b701b8e2abd9bc7a6105cfaf3973c9a38ded1622c7d7a1c7165b952e1ee9c6f5beabc7f3dfc9e4bd3797577510e88df2877cc7b1bce24ac8b3cbe74ca24269978ba12d683c7284b4dad185342bcb239addda6a1e8f24d585a6f6762f9e67cc8b095ea8b3ceed9479bd789c89f4c2017cdf26d176dc9a45b55e03525c896a62e8eeb45d3c8f321e6eaa8b7d338ed69344edda5bff3824f7d9baf86cd01853212b26b7643b08123bfce6014d4ff9dfe738fa5ebe191f545ecd67fcf7ec118eea8700eecddcd1dd846fa1ceecf2580ca63da2f5a1e419dec9c2e5f03c8a7d2bbd834b413bd812162b97dec161e4f46812765d0190f02445bdb766b158afc62dc676e808f64d4ecfecf79f4db7c848f643cebc3989b81dd829bdb5a6121a2ce208b097c8adce6dd6eceeab8f6f90bb765d3b9e1a6e07817fcbc7f01a3e431db76a716edd71c7935924c22f1dffd570b4094581c6ed0cfe05165184a621ee25163b7b027e52e1166708ba72ebcce249c5e02cf36c4bf1df217d329)
(br 181
(pk 0 0 0x0)
(br 140
(pk 4 10 0xcf1f9191625d6e2b4996ce54aa9)
(pk 9 31 0x14c12fcd755131974de2fa79116aa2faf4b8b7f5d4c0e7f3d6d513180b3e8040ef66f05c241184a898cdedb05fc7c2a0b0b97d615375d1f94ed9caa6f8fcebc96026343974a66700974adbb08301512e81db4ffa6674714424de0749af56c053a99b97d2e81e2fa2b0ad533751212926eb71356ca9c29520613b1a3c274be991dbb2fa1f8e11d98aa36d523db3e99d66079744ee38550ecce7f22c24fda71545533bd8128422c2484095baf8673f2a6cd0e522a8bf477c9c89a2fd6c5baea2f3505ffe71ccfa2695425f2470a56e2a8bdf25d4fdd42b72e3b50065567af5442f12eaa2981ef971d4496cffd549bbb32cd34725d4fda8e40b8f8975d214faf9bc5f406933e67e0a8bf879a88bff8f2c217a7f548111631d750b8cee3849b62531a4c7f07268095d1fa1cdb17e29e6908069c9e11c147ff203df2176f1163a36c7204810190c199a4a2fc296f0ea9c9e573537dff1e7742ab2c15aab95bb14c4e1ad550e35b7b3d9a22c044bbab3291165e92d49da85c24093f5ed0e1714c4f3e2f4f51cdbad8bd7e93f666da39bc3aa2cf1528f6a3d98ec21ef25272e7be4253f7520df2866a6bb7ea3e90ad959abaaa4d6612d9beb5037fc9bad))))))
(br 84
(br 146
(pk 7 27 0x258153997376d2385ee686cde1ea143aa2c3dad268cc4ffd23b76f5fa5954e6effcd9c097a8e659db59dbe8046ce16fcc5fa896e7c77571481b45b911fdefe6ec7cda9bf19ef06cbca5270bcce1529f7f2e91d37c3cbe80dc97189d1a2f27b68b91f1142392151b324a1c9b85c3adb)
(br 152
(br 112
(pk 8 24 0x7a12070121b821d018fd376120495ec3def0f396ba6b3f69ccd4584b7d64c554febb0f27565e1e5eba49ce9b604be61776eb388fca517bcc24e4f186298bdac1dd764324aa4bd41b8e3d03ad4126d84fad54a767c962ea4e34728e0a74bd86ba0936db4972193c925f99a23048f2e56e8cc63f554818594e7be6dc317d61e2bb54b69b7a447425392e6da0c31dbc84877e8ba133a1786c09184bc0c04ab390cfe7cdbb22da48c4e92d35aba613792ebe82fa7a93925769b29)
(pk 8 33 0x42c3dcb3d262b273548f24d2159a8303c05e5a75adfdbada23da827239551e153c3669bb0dcd8d71f01ecb138549e9cc03b4fd336e9bcbc023a7e8f34a3f41edb0bcce7288e07e472185faba25ad9466a92da9cb23c934568fbf83633cf8f922c047a4ba381473fa8f67e91d8376e552334680fe98c524336171e46752be49b1d6d36c9a07818cba2037cbde1df51ac2efd39490fe8f0e11666d281e5b611db48ced6b8e49231acc3c56fee5008061fde15177682e0f2494a763fa5c735235a4db6294042dc12a916153f92ea91584fef3386b0ab340f6326ce835d292d1c4fe07aa4843acaa02034f9c999bbf21203cdd6b01e8e170ec0a7c9a5d38ea70f5c70a8ed1e0f67fc89c2347e941bb3))
(br 158
(pk 8 23 0x75e809bdacfe831af2c2bc0a3483338ebf8c433a7fc062f4ec7c42ffe913da506436d015b804725e0f2f5bc8303db5b68b111d8dea57eb4b8e631dbfe35a6ee4916115b8ec0f0216a0c851e567fc9bdeaa4db479cb68ee7f824b854068d21b68dfc67fe0def690a4093a71111083c9d6d82f021fca616e414859da3c27b9216d0120c1ed265b7a2f76008a6ba38889dc0622d3a674fb6bded23b03c14e48edc6bd3b8e4aea9d6e21d201e9c87de0acf93876029b88db44403bb22d3a01726bb3)
(br 125
(pk 5 10 0x2b090103d3ae38f9bcdb6d049e65e6fd080c2ecb)
(br 190
(pk 7 22 0x7eb5bb0b5f2d2da52d3c96e2f2699a274b809844759728a57acf6e8129a633beb5060ed8675f20b8e93a7f528751a4d72adc2bd96d76bd269c76b16e89d941de56f851bac321e47c1e4b8d396f35d)
(br 166
(pk 9 30 0xafe4ee0edddf225478cdbb6d3685534db093774e14b73c672fa8fb0a3d1996c25969b01f4ed634d115b5a1cdf7ae5b0afebd1f3653ebccf42dda6c66293535abde0797d2dae8cb6dd345bbab651497d7ab7687d9c15d29bb0785616a7295089a7ada03fde013393a07bba49ba0cf3c247ae46b03c02e5f2b52a5351cd6a94fe44fa8327303d3a6d82dfa052fa03f76729b8a466c21dc67029b43b6bf32fa31c4e814db468ae8f875a9c4b75ae541b7e8e631d9a776f7b670e5bbbd12d1de50ed9dfcf5e7cc61339f04a47275f2d6ad5841e4de7cba010511d3c9be91dc6b70f7e68e8f8945c2b3b1182e9a1591dac2b69930ec8e4d5900f379d872762bc89024301fb53e232682d3a5ddd91f33c1f4b661def5b3b0ab55497d196126f2b12d4f8d6db55d36292f4094d7a8bf03cbac2aae9b9d7d8ee84666135a6da751d1eb7)
(pk 8 22 0x1f23b174eb5a079e6258b7d9c7ad69e6875d0f2cb3cce233e81e0a9d1e99f4fef92dc673ca9cbeaaed69bf9e2bb61467856aa5d535ad5e84b55e5d69c3cafa76080cbceca1357aee230b8df5e4020a1e455e6bb31d9a5ba1d8447dfd4a2eed35335817ef03df9b2cde0300f7712f5daa975d57a88b76d978790ef7687159340b6ea75b404cdf924d6e123fa9cb719cbc2991a1253a124d8c2f77275eeca53b01c1e17824df6b7670bdba07b28a70b611c74a4b69087ed0256e6d2dd7938e9c5bafa1e97e33776632699f4ee06014f5a4beb8cc3318af59c6d097290b4b5e13a5cdfaf07ae9483c92d178791ef9f54ef957ea5a4d227d3cfbfd7ab9f42f61318c2d3bb35d82e796ecded2db1745ec28aec09a5a6326ab9f58790f174791d64733)))))))
(br 96
(br 93
(pk 7 22 0x5136cee20ecf7619ce9eb070e85f7d6decd0bf873771e4784912c101bfe1ec06a26fbffbb259ad54cdbbd14a35ff37e965524a3fd62f42cdb2785ddc4d6f73c15cfb3ed42213fa2f4880dff2aa3db38ccc2d21d36c2eddb8d1630a6cbc3fb76cf148c722c8bfee3219f9eb19e98054e25157d6334dc572aefe01658bf7601695281ec24d9fecc3604bd6f3)
(br 57
(pk 9 36 0x12fe9ed0c8d599161ef764a71cd6fe9fa4a8d5387536166ee6a235c64953b8959fac0603f76ee59f2810441b02078ed1e9aad5ff5988b7adefa527b94db2b1fa7aec134ccc77235bb03c4af790810ebe54a29bd65e1ec3add8117486fe1ecd9b601d22bbe40f3d6ddb49b6ee11760936c31dcaf0a199f33baf5ad00913d653039a6b0476079ebe3b4866552fc9b199decdb28f59effcdb471ac661d0aa744a3b71dff7ca94c6dbad45e3f36da67b3b849eb149ddb3966cf31a1ea45f4ac06557fd3619a2c471998d75d326cbcbd3f0487b35170dfd49137c5f92d6a336ca292ab8c06ff8bde66b4f62f199196d9e2e153e6297d8cc868d7bcf6034395536a7724a3ff5ab8c5e42011fd0c559f3b8bd369ba34367eb591a76696dbe425694ddf26b14cee423b2b0bc441e3f40cd4079167bb3046cc66f59c3054bf17bf4aa3db6c76d2e48dbff8767f03c8b35ad48567c68e538ee4fd3bf59e5503dfc7b2530bff0a8fdc66d80f61e3a86cabb59ff3b7bc9ae94df767eaf42a2b85d35599eb2f11a508bcc4302c0a95a4ee229ba9c2eb32361)
(pk 9 26 0xf6aa9b80df22988fe9b6d6b8edd210061deb4db74668e431f854cbf23b5d90dca4b1ed556a26ce19fdf207fe97b3cf42f23a1f4c23d05f5a1ee15fd7a7cdfbd87bd6b53019f3718c2d68fccfae25f2636eb34eecf55095a445b667a75b717a1a9b6150f41dc48a66f71c1cd0c03ef52fac1cc5e677a039bfb7e9b90b77d7ff066cd2896a7a2c1dbb946b078e6448f2f159bb772769c669e9dfe4db1385ef6ffd98470e6e385f9eba9c60452dd9c654bfa2c1cf0a178398bc8b61e494dcf486bc499f5eb5d4dfcbfd2de9808ea4f1da958794ae49fa6e39a345e331fdac03ef00e96d03c27696ec1ce74020e2b7ca3deb37d08bd020e7bf71a6e2f19bfaf38f4c3d0135d98660fd9c2f9f03d43718edfd668d159dc25f7909b652fc8aeda0780776d23f8be7d8402f2dbf2f712d6b8e3337d52760a1abd9b42b6b6eda4dbf27f348f40f1981c04851617b3def39f57571bd633d548b6ecfe449f9be17cde9c36010fe662b4684694f68b71c573749a9996d6a5af1d372982edb699ddbb0913e027b4356171c861767805160bd17ff00848611ceea00cd58c44cfd30becc00a9c4e5e5b1950643459989da70177230da447321a74124f81718bd4af3)))
(br 78
(br 93
(pk 9 32 0x4dd75eb2f748ec923c99bc92e0926b7ef58f2f65ea19e6308edb6088bd28770489adb3e6459ed3e870263c8b763cadeea6fa7cdb3da6db2b3c532c13d7a1c5f97d308f2f5acd094a7b21ad80c5b9792c5d3daa8f64e3e7ef71bfed31fc25c15bb14c0ba704924d68116e43c757b0099f7944921d86ea9b940fa7fcde565526e0a21e43528b8b71869745876a76b1ec45ade88fe6e9536df656ce3fdd4bd025f50e66b7c7761691d88b26bdb764421fc638e43d373cc762bbdee325cd6496fc9c5571f4c1af14c750ec3c25e099a43038f52ef67fdfc123dd137e924ef28251d428d3e625cec53a5f49ac9dba8b79b8ba8da50bb4a5b99c37b7c4e7b6dc5b9eb974c84fa0b19c76041730934676eb978c573cfa8f69bacd1e0317bfee32a8a6273f1eda40705bbadb129854a2ddadeb29cec574685e0388b599ca7021b69d5ba9d0633857762742ddd8adef017acd67b7f0d87bd69a6d617086f606617de3d85f7e36dc1339c119cec2a538f69aadd2e35807d7c62e88b8e6e358ed3515d4e091117d289ff5811cd0b2b179eb0d8574a86a4f174cedd9eb4b8b79a854e3a77f1b62dc1cfe254d80e9fd)
(br 183
(pk 8 28 0x1e4dd7a88cf5617b1eaddbda39bf0261f55e37b7cf56d8c34a36c5d12c0937936ddd4a0951d7629e691c6395fbb9be86a429bc3aa2096fcdb6ca5b8aa339e46deedd4704f24b0e854acebd23e98c3fa7bc5fb6771a1cace6d85f9b69a90bdeaacf30b74ee6f9b0d303fb5233e77fe34d6e1cc4e12dbf027f0ad38ae8d0d6ba6743515d8eeff8f5ec35add1b878efba52b6cde1b09da7f2007675386cfc33802c25524a6ffa6ff58054a097c9b6a94d8fda6f3)
(br 192
(pk 8 30 0xac4ae543a6e770bfa7219a6fe22c573a3bb6c7f1516e9edd8d71a01d20bfbd66e31121117f5b193431f5d95453135cad7eaa287ba9eae3a89cb0e84a738bf49e156992d366e934f234dacb72316e6b27308ba615d5c76ea6dbfff8fd350ce7aadcaa1b05cd7663d56fef34d3622437c625a1fd639822894dcfd273bfc9f2920b48b4d483a735e157bc4e6d81425d2218e937f946925eb86a1fd4a9d6b1b7c66f8fd52ff836f5984f34dbe471694390acdef3b)
(br 57
(pk 9 34 0x1fa3bd4460d93c9a7180addb8270decce6eca7218085bf8059b1f88deaace059fd16248cfeb116029a88f362e22deba50fed66ec08156e19f535526f910ffeb238246b224936df22a3a89b22b36ec46d32dc8b08bd9b7a4ab955f2a70abd75279b65b8b70ec086ccfae52f48bb8d305fe9359b0abcace5b88c753bb4bd4f2075a604a74311824db3d7446140bb8177fd226817e48d4908dfa1504a892552ffd28466cf586c8338c0a6ef7b4eec7702adf8e2e88812b719d528d4e88ff2a522c4f6dbd6f3a73f8e225215bb22c563d99c7f7050676d203511ec2e6fb4fe888fe71cedebe48d0b83bc6042238a0c9e0336df3371fbc687f7835f7beb7fdf2471d92e33a1e7cffb5a4d512a9196c2a5e9f8fe3d92ebad3a353e159a87b173d7a7c06ff806b6d601cd89bbf809c7ebb326ef7be4671c4db0d88b110a81bb3a506722f30e2020d92eff82ed64f4fadc51027b1874e1d724234f1affee57bcf31ca04671727c679d00a0d3e6b8d289d8f6c3dc919d850280a7d0c2b3ba7cf3f93d76613dfdeb9b82e6ba55d61)
(pk 8 30 0x552186c851da3c2e33a892d66091193429a7da42e42339ef5a71d1c9cc4b71f4d0e2691d9f44df4cd63a8bf23a6cee422996e797281b69f91f21b1e42edb00d37ba6b5a6f301be391fd62abfe7e0bf6eaaa8aea3a9365567d7cb8e159a89bb0a9ae518ef512d17e6bb091183687d6e9ad9b0a93c7659b5b673d912f43c82fff42f79ec06ef4a69f71bd69b876223cf297b44f57ac0c0dcda1c9f05dedbe8ea1543cd4d6a1dca711c68ff226e45ebb361)))))
(br 167
(pk 5 16 0x35aea0d7543569b48edeb3dad40e6dacc178e6d6b350e5b548ee6a179f8f5d2fd01f9)
(br 93
(pk 8 24 0x1bf0ea21f19ad1f01337de2b86f7e4915854868d37b710102fde7fced3af59dcba6700c381b5b975173cd37108edb76d159bc0471cf20d90b4ae8b7094e8765397a0db41e63eb7248944b8963a862ec68660ef6048095c3bf783a26ea7976495b9ec86469d9441c5729c57811161d35ed01dcdd76458ecc68d3af0103f242b21f18339ef5d80c18ba5bfbc2fd41761dbf21cd5373f0f6cf8f600d1f7b24d3824671ad6e17171468b79f26a04a53db0a3380afa0ee953e36d6f3700fbc2e99f7e03e9fd052f6dd9dd0eff8f2db9b6d36d4d9c6865b7ac57308cc2ea5b3)
(pk 9 28 0x2e7fd0824256b478fc0b2329ce0a0d09b643dfa6efd7adf252b8e6f36d7a0a50eb429dd3cd3626feae50ab8dba667fd840bf7884532dcde1b107ff1d4892185da443ef729a7c6389bc094a45bfed6bde1747b7426859996ee5091753ad635d38675bfa8878aedf42a2dd121bbff0b69efdc66d9b8ed3638bf73c1effed411a1049f87a8b8f29b199856a0d9e90c711f92e7acdfe40dcf9a6fffac5d7bc7edf4711da6c091725cb7351cc2338c376602e39b68549715a6d666d0ba704b92e310fbc9f12e743a3f698ce05bd48953ba98af5e837b43f424f2ca4b916e0a6eb346815748fa9c96fd336749d2e2cf468aec2ada36d2ec3afd4dc042dc621c7ebbef037674a0b93c1b43572fc867f59783993c2be4a349f5b8ce87277d46604c356e857f19a43b0ea7733acd3f06877193e9e2f0241b5bbd4f5f2437b)))))))
(br 102
(br 186
(pk 9 29 0x67e9a7c8da6a32159a553e45918857a7ac0a8d85bb1d9dcfc53038244d538ed9eff9542999afeabb51b8e9b8ecda9ba4c76de7e771fc1c4fa2c243fa24b6ecce19c7f0ed6833fac4a43aebcc2ae1e53433a2c374ceedd985b608e957c79959bb3b83c3f1da3be46783c03f23080c8645805fe9c4e4199c025621a549cd407e7f12c1ae66d8698ca66d6f71c798ea9c0f4d47670df203ba02c8c9a8bf386f915b761d1e59affa1c08341236c041aa3d310f35dd499dd87bd9ba04810addc3bb78acce1943a616cefe2899d5772a3c46a36e8765d7f1579737c3af92d66a7b1ed7d3bb197a1d29425e63f839fcb671fd7c9e3b468551ceea6f83982e6a338fe5679908346d83a391e9a8fd370483c05bd9098d1e07806ea3dd5c0e15a5cf983537049e70e1ecbaaa3893f0edf45e4d6398f3c3cdf52e2eea93e89679c8fe3d99d4abd67834fc4f828cedf5ab4e07a2cba8246b7b4dc79c397ccb7f1f81e03a1dd91)
(br 192
(br 121
(pk 5 15 0x271f84e1ab5395115d4eafc6337913972c06a6fe81e04bba6a7f)
(br 117
(pk 8 26 0x15ea83090b90d9adb1d96ad773ac571ac88db111537d0e6bbff8da4e7e36d0a55d89db48cf5a21e45d3123a01289bd067a8e938ae234e7f0124e0d318aed6bfe23fa72699f39fa80a34deb520cfc519d5355d6b41557414db3f0d4e050137a0c9238b55beb4dea6703d1ad6069adf5873d70f29f8ca7b3391340bf55f34dff79a2ccb210097a4fa8f0766ab514dfa1766a4d117ead51e123fd989ba6058af0e8bc349bb9089160d3f2b38e0b44508a66d19a5361e6f832dc454671b6c34e18db07088fd45a6a31d34c750269979a61d437f4a306d981d5a81c34deb354b54044aa7518721de7eb)
(pk 9 29 0x3358c8b3b8054e0f27913972e037fce081e09f50ef4e0a39dd8468c4591830fabf9796bfa3741e02a112409d9fa724db3108ede6137f74c7279869ea2305c241a799cb77b4873929c8a6e177fc1a0769fd476d36ec2cb5210b9c8b50d031181a235492d1f51efd26b0acc4dd3f59b6271b48c4ea370552ff886553550af4c200aeffc0e299345e6f06805da8b175ffd4d307907bb157d6268057ed46f36deb222e8740e95916445e02e988b0d11a542edde58db1348fe8ba4a9161d1588c14be22c0856fe012507509a7b5bb095b84dc44ec2a71e1c256ada4f218469dff2e82d422f016836d27d33d5c12b1b61a0be6a06911182530437fd41ad762ba545e9a8161223da7e94cd56f356bf05a2e11019e65f5d4588b6999644a7231d834fc0d29cac5fda4dc8997bb1d92d357f21cbef565bf53515815bb0210a6f36daecdf178f76a88edfa268fc889207d667)))
(br 198
(pk 9 24 0x26a1b7a653dacdc51e9fc8db3c88f8793545b6710f3551be4db03dc8fef90d3d9fa518340cf9a7caad6985bafcd2e14aab99c963dd33f8099a3cfebe5f99bcf6dd30a6803f22269d467b3929c721aa3459f887dd6cea723af9fa8727c7e2f726d80c126f3deec19cb759af58785c3c81d343c9ead74cde26816b4c25f7e60eee91d47d6138fc065f30b5add396ec5645a4ffe05cfddcf5a7dc6023b538fc6722de67e180ddd8719cb701056aa8fbd9f87961127f350aa7e777adad5d6f4120b824ce17d9cda45d5cee1ebfb5406facdb048ac609aade378ee8c7f026a80d387a0df9108256e0adbea4bd85f0d3b97ade0bb742409025b876f64722cba95bb047b7c9fa687e9711ca75e9355f82404ce252f85c56f5867da43b54890697c76071ccd51f048ac624977cbf83acdd9d49ad57b9f27c87556ce6f6b4eedf37606ae69f20d37d647128ac428b2ea6fde8cbbd43b79bb02f3024dd859fcf99ca9ccb772733608166248e798fc26aacf95f83c2b0d9b91)
(br 157
(pk 5 20 0xaaf592e1545a8caba6ad4a4e4791356bc7d34d4ee636ebde45739cdad30bfe5f)
(pk 9 31 0x1eb01a5f591be7300d39ed34836d96a0e4b97bf68f17be44bad474f5d10753ca88bdbcc251378831508cca11ab381d4e673e455e75e2fca3c718e7e0674580ae9edf23b728bc63b515ce4be120e916a53af38663149b6da5ae98f2f91dd186f2b3b8971c04fc3f2ff7622d46fb43e8251affc3fd68ba2aa2c12727acec0f52bcc61378bf7d81d1ed68cea39a94619c256af59fdc7516ecf60279bfea71dc99732d42404f66f27a9c768f51aeaf9319b6ff937743f77034e5066d93546b51d9ac971e4b719d4ef59e6ffaccbe56048ab44dd97879c6a2abd8735e8c4a2c03ddc145bb77f0c5d3d939475ae5cc20e945dc775d04835ff3f1dfe4799467e271d8386ed84fc46e3b2c1af9049e66d98c2af2824045e3d3cc1aee6fb744b4a62eadde5bc33e824f655459467ee389f4c270a55459c6ef26f66af5a6957be634c8cdb519ce6d9cee5199f554ae7dd68bac27937677178e733d14b75c76b6ea33655e6a63123bc8bf0969e47ed6aea8d4f9b657cb76616e852efaa309b5ece3d166b2c5edd17e0902434ee3dffc7b26af9b783d5517dd537d4334fcdb0d2797cd35b8f266876d4b5078081bf2a73d8edff87)))))
(br 96
(br 192
(br 117
(pk 9 26 0xc1baec606cdbfe222f8c7a6a37fc710688b59c6030da1c4d8358c064d86dc6d31795803be90c76174a9f846efdac0e3d5f03cded21b0e8ead7668848c3586d1a2b924462b0a8cdae170900ff32d804fc4d80d7c3acd2d86a1c0d9b617e5f181a2106e6ce1e9846efdac59cbd3f228b14e01ecd9b514596c1abe49439fc12d313bf3b300ae7e399ad66d501275e97c66530ac8a9cd3239b86d9b93bccda1d48d960122c3d443ab317c443f42d52d6cc233a89dff2d87ec246a07f9807484bae05cfd1affad4965b47d47a1d66d9e9c35e068c42663b035662ffd0fdfba66d6d80d3fd9b2dfaa26fa8c3ad23b01953ff05ebf479ba7e2f36e9844ccb6658091946cb6b5b73726e9d2d9b60316ed40e1d2d75a5f79843beabf31bd829827cdb3b4c1aff80ab4f7d3fa76fc66c3c37eb)
(br 115
(pk 7 23 0x6b88df99be3d4785deb2d9dc0d90ffc0cf970dc604563b6d518045cfe2145bfedd9f8bed3fd1a60deb99885b63fe77f7974097a56079fc83dd805bc03f5f4c361fed1bd163d0397d9b439a6daafe6e2b843c6ba19b15537159bc8b4dbe4fc882ef949a0cd7dfb8d37116be1a06c466a3d60536777fcdb6b457009f8af27b6a1a8ccbe5b03be526f3)
(pk 9 28 0xee5f0b0e8242d14954719f80d269df584abbef3d7bf04fef9a8ec4d42cb6cd1fa6ef59586b4dfbc2f06cee9b9f9ef9ad7e21c685d0e7c9132ff443ca11b307e1bd36ec8b116021288df985c66119f91606f8d0e4de98ac76843393668463af97e81b025161a2d8857c88e33f35b54b623438880ddc1260c6b57e9c966b6ea74884516298d612f920c35ff69a1c0677b30561af30782bb4193a8924baba81d3535ed361e228d219169ba4cbedded12a8f379ff37a2c1a01ee888b3af9542e877e65b0950d45b2dff0b8881b878ea02d16cbfc30361cfc3ffbb9bfd4dc153f30d215fad5dd66b2d37479857ca9b67538070d7e1a6e29bfeb52ab8c9ed53f0881254cb430d96fd6058b7eb110e92c03bb1e9bcee462f8f7943eb3307edd3786c1a9b978c3d96d50aa9cbb37b326c8b59b7efd4dcaa5b118cf4c124d93995466c3d6a5b1159bf304cd49500b7e32b5596a5a154596c03a62bc76223f6b7f)))
(br 198
(br 183
(pk 7 22 0x428186d3737dff4d8fffa5b4388bd31161a1d53e5f048e7d7ea6af78a87ffd22d1c14e9cac45eb82a0a9feec032388bdd25d0e1d068ea6f4ebd94a0d1fb4cff2623fc8843f0d1fecda60f3757ae5c8e5f258a59a495d4df01a1d6a552dbf4121d770f7a7eb07e1af3)
(br 93
(pk 8 22 0x5a6278e497f67afc1ee5059a67608869851edded00b6835fb3e119a80f6bd9935091b67eb18c3dd9bdef222ff33f45d1e1d0eb4e7734fd63338cfdec9b30a7e6b86c0dd334ecc4a69fac09e5197a5e64d9e6db198ef6a4d9dc926d88fe80f04cd422e54abfeb305a75b4120db5e6e7a7b22bd438fc877708a2c45868a66f3495936ddb6cdbeb19ad406edd301af31d2cd3ed33b27deb3dfe94b350cc24609b5453a15538949e5b1ca2fbb018fd353b8cc27eec36097f)
(pk 8 28 0xd32ab5a2205813e60d048363cfd6298533308a6ddc9f8713f577fc77d73f0549acfb4c0475718fcf3458bdd223cd5853e62946a438fe170afe489b7cb884fe1a03555e646b6a116bcddc6331fc05ad5d5350d807de38c573f4d83c420da532c976bb5ae31990f3ef61fffc957d98773d857d247d62a8cff5843f5e98d851de5757e66dbd69f4dd6a9ab5a5b4388f3da6d3587224dd997a8e0ee9823363f0d1e7d011f8a488ecdb7986613aa02d2a8f4fffc360716759834c2e32fa472ced4b7364943af487097e66f9ba377cbe934dcc1d37959dce5cf4d3ae4dae73504af4890e096d37d7ab314cb6333f91e6e4f81ae5c8ec3dfcdd7cc66cb7ffd60691c0f79af8668703)))
(pk 8 33 0x2fa39ef03c59afdeb751e2faa8aa968fba8f30874de156b8306f5735f29754ddd68c72631cdc8b2253b5546c2b5a1d4797d718e2f6175637e64485379ecce6cee1277a47212229ad5c611459f8615cc8b11726451eb571a6edf0fcd3366f9dd9add3e6b551bf34dc61d51dc8e29d365d37d1efcc0f4715a12ea0366239f857372217d754dc89ef770eff9265f0d035733baf47e05eec2b9bbfef300954027effacd373b918f3599387e299b60d199780bef5aa46a7669550efb6e91cfd4a435d5465f4981af3f58022fcaaff85ed56f0ebed6ac25f5d41a061f8487eff9eb23d3)))
(br 93
(pk 8 39 0x14ed26edb603e74b3da1b6d687478492e4efbc055d1dc342e95a0c2a42033e35eb917ac7fe30db0d0481fd56a5b37fa6dc409d51b7c62978ec5da138677117064b6b907c1379c752bde3a2b8ace4a186fa51716e179d4680917a345f9bcc677f56bb4d96050bae86b09718095d719af69dc961d16eb04561a018cffa15067da5822b719ac8916ed743a55b9f45d1e5b5a8566e1656e9b855c6cb0ba1fd63d76a3596170e834fc3d5ad1ab57e6fd319bcb60da1e9544892185406d77bc06d0d3b2e6a7a8c315ee3630abc63d320d08bf378ad1a2b9b7de767eb8ecf3c02d74096df79b78c672d8fc2f9ed34ddeb2d7f566c2a3e9f0201b5bb5a42f7a6ae33de174dd974e09cf4380c7e04836766db33cc9747d3e0da91079e70c7e8fa7c4a8d4dc2efd01d24e7b)
(br 204
(pk 9 37 0x3e6a3929ba34398340d4593c2f617fd6a1726feb4385733da36d4e3a4286a21430772d6e15c3bfa3b59937f9cf369167743b824327b543aa219fd4fc970ec541b04e8588574cd5822b012160a049b61a8df50fdbfcb7ebd60fc3412a36a5ac396c0b6b57333e9bd3a09068cd961b0aacf3cf5f93541b47acdfaf592e427635d88f3e6e1743585a1aa6e8d2ddf3fa290f2db1d83f5e1beb2d8cdea355f30d9aed448d96b3cf6df4e94a52dc76874dbf4971f836b39a8a2b3419608ac5765b82d7cf0691643538ec5bb6a3486a2e0bfc8ec5bfac61158951a3b7cda9b288d8cf987a536c45fe8066a1547c9706f49f33e29c8406e882409dc9a52bcd6a3f1e61a6ace8ae1f9b6335a8367543924b6d21feb9ff049b6b70ff82cb0e8050c0d8a875f5e79a484925b43cd41e6d79e613bb82152143b0ad24ba3e9f3b7efbc29c368f6ed1a777288c9a2f06b0dd117bfe8f3b825064d4233294543a7aa8874469aa3c662bb481b43b421ae853beb95443a337bcb2b77e82e421a5bcf439ef51b525c3b9b935b347d3e26a6e14c7afd3b86a8874f31d8cd0ec292e1547d669f7bfd63bfcaf85ef64e06d4abf)
(br 90
(br 192
(br 112
(pk 8 25 0x69835ffdacb274ce66c38adbb6b9dda40e73b4e36d4e8b073430ee1af5438380dda2bc19b5aa5286aa5ae1206d06844311809274340bea2f21daa94dc742fb5fe85d5f297d537386831747486878d0434a434ea342ecde5360e7376d37fa998d3ea8d3557c0ded02c24312fdd36b9aa5f2cbf474d5982333d5085737022737fc66874dfd6469ff699eb0dda2b693de054e43210362b02734d6918af4a87b5)
(br 117
(pk 9 34 0xd30399f91a1c666ea1c56d76830e92486a4d0d0378da61ea59f2a7119bc29fbcbcd945f9669bde7666de8398a4a99e6dd1f8bc24438e6630ff745ebd149f322ffe268bdaed311b8d0e9b33f538c7f6a1fb8dae831bf4d1791fac36eca256b8174e4914953f56ce4e63ffeaf7824924a9daa5f30ea0c7aa1e33d4b89eaf37e6069242efcc9cd34665b0a9ea46be2fbfe3f0e6d37e6cb0d9a50e53fabe423d3468041bf59061d11b6c422b8ea025fdbaa53b68ecf7a141b48373528c2b8b8cd4e9aa8d9804bffad3048ac92152f22b9653a76f92ea35aa8f30af5c67ff6ae687548db2f1b644a5434a706bf50d457d253b2e6a4d406ccb67eda852173f02fa6dbeb0250eff8357c1cc8e6e34c9a2f0b30b5c0dd39e602d69bc9e9d0b93605f1c6dffc3a2337fa80bf7839e98879bffd11836ba7bc7aed5d0e8879aee6e05efa05cbb11bf54fbf5e0e79626085db68f25a9c46fd4dcccb67bed404a68869cb04460d9167e699a6ff8247e4f4e85f9a798e26ff5016d5f50b855372daf9bffda2025b57d4e250bbd404c34193ccb04b7d7e93d4f3a7aeb40b9b9be6a6af1805f53d5b6da836fa8f05ff4b63326ad47e7bdead76339a9bc46e33b6b)
(pk 8 28 0x2745e165f26a0d5921699bda4a3f2a7da8315e6b7e9b4674d4247e6686cda462ee97fcee87f7925ae4d6746b3b7ac23e37ebe4080b19f68368702cbdc66f7c835fa961dd9b2c0af4816bb8c894a9740df946a1a97d353e4ec3b6b9b9b53c0b510115b2dae9d2ea2cd28614d460da8a1a81c43ff3b88d07c1033ede33585a094ddfa870ae1a2a0befafbc5796c7e437fc0b232d7d68d4dda6fd1d)))
(pk 6 16 0xbd350216255e0689dcf9b742a3d8e847a62d4bc35f21797c474a26ac27617c8b473548deb7cb4f48338bcc3350ce7ed37ccdc2f09))
(pk 8 26 0x47694dc4b596019f34b8601dd32f3c01f4e694701fbb7ca100e863cbc8153738f36074e83df203f7407a382d965d26d9807d2428969bd3abd0c1276e73e2a5357aee44dd4dbe4346b0349ddd8acee8f229ba7dbe5281e92ff89a334fb955254c853bb768f0901a6f1dd29dcdf1641ef30754e03da4d69f476edae0536c460d134252afffbc0ba054acff788efedadd83992d5723d1c1e441a45bff0ee30dbc61a23f584d9a91cdefccf303c2a9b6e9ddc629be4120d2f)))))))))))))
(br 120
(br 159
(br 160
(br 146
(br 115
(pk 8 28 0x3699b3d5e710d9706f465b10fb6f92ccf93eba06e97a5a13b860dce25e85d4bf3b655d5ec31f6f970feda64f6bac372a8fce7cbacb3da8b08b3753e65b6f8f6278df6709cd53e4cba1cf95596c93693e37c3ce0b54fe7512d364d9138665f5c65dd4792abdf86df4371beb62a96c795eb8947d32ef9199c31132abb13e5b28e3f909edbf7d92c1ea1aa9db3fa3ec225eb832a3438711f4cb867db2e0a4cdd4a35b3e51fc4ed919f60627f84472bc266fe0c31f689456290673e25e7498e21492dcef6870dc22bad70196cfb0196d9712f3465c8c6bd9bdb19711e5c0802b28c974f64990f8b7d1180cce36fca95c2933f90bf34f98b65019bdf63d8f)
(pk 8 30 0x1119df665f219ccc562566835fc7f4e6e5c96a33e508671323e7f15c04563397bc27c92ae6cd72e19c1c6296f7bf78e3651fca4c4c9924b5d6e1150ced9031fa1566b975fd76196fa5f4376d2580d45be37c665e1099c66ee3e4cc1969634850e5f4066f6ebde7cd1c79ef0cd893d7501aa85ecd3bad8332fb15147c5e4b15c578c695ef6c9bc2acd65c9b19867ba9f264aaf7a1db766a38bea27b98a7c1a8f3d86e9e2b4980805bc578c3b433fe85433ef66f6c4233a3c8c1ff548914c65c490dbc4b291bd25db13e4d7a3f85b9209cccda65b381c7a3880fde5d6b9ef37d1803936d7b0f69e9f1386ff26d375db4f519b64cf6c2f889e5f1767de28422275cc96a3a514b47ee038a617bbae66741))
(br 121
(br 143
(pk 8 24 0x17302dbb655f9ef4a6c4bda9d6631796daec9e418aadf1886e7b01178f57343bfe8cfe1e99b74e34f861cd8ddb5ee2581376ea696f00c8f9be48be023330e758b6334db76e606e8306ec78ff62fbfc51a79c9e33770096d362f138cc6547448adaea6a2cb5736947dae4db5cb6291b97492f73d95e0cdfdb886e4dc6a8c0a70e97b9ec8f810aed769d6877bf244fda8e28d1e6c0629195f5b45b14a6c6407f6087812981f3fc653243713a28ca8d7910f6e6cfee07d46b9a14b9a580fd1ec8bc33dc4787969b2b982801a2cb53e1bfb855eb989c5e470a4ccd9053fa6f7478e5a579a5dcd914abf8f3f)
(br 115
(br 208
(pk 8 25 0x9f1bc7f2d087a1875b0a0d1c5beb7e65be25f188051eebc627cc3028f1125f54751c16fc4b3e130afcb40a4f8dc45c28442e306e4f218f97c447125dbfe71fe07c5a78a1975e73de7d821328f7e3892e3a86ec5d897688a6bc65b4878def22bc0fb2d3fc86dfcf8046bd0d9693e3738ce24f9d438e1471a1ea9fcc137e0dc43304e198b697c067e0c62ec2d03e4b033ee700b860de3e0dc141bb9c942c98f462cf893e3ac26c292edf8ca3893e873ac12f886e16e6c5f592a9867c713c4ca8faf21779026115e01f109e58ae2be1dd1e05ea6a37e6e3cb48e2fd285c53c8613f5db8cb04444a049b6f187b700fea881a8f8af1c57965a0c3aa7de2264bae9c62f2beafce18e24317c6ea565c69b2e702b692e4486e78ae9c34d4851a8f7b)
(pk 8 25 0xce713c184e6596e3789b79f20cb6cb13bc5364ba7c2df1c6ec4dbecb5443c648ef1622bd3ac449765b7e5d4da344e9f4320dec8370c834d9c45909cc5c65e45c4652ea105a3746af886837893d3e04556fa70b7d61190c949609fe225d75d96d5f80caff644b6f0ce2a8807f546ee6fc4fb40f4b05868c665cf578c3b3bf36bb76c9b0314866ee19f2e6dc7ae5c67f614bfc1efd9edb2985572a8c487b2778a210ca263d017dd128cdbfd8bf1375f9e996bbae6d5e13b2dc68d3db0bb26ca78af23a89c352c78590df2d455b3f))
(br 157
(pk 4 8 0x3d735c6e61b92017fbec3292d1c1b91)
(pk 9 31 0x3c5b4574690c8f6ddba8895c24f0296c16dd32ebedfb9c7e16706a18ff1a3fbb91f8cba91a71bfa8c449729456b89e4e7724999ae4f7b0fc423f469dcffc6cb07c1a491309c3f37537c68a031e4aacb3199486d761753894bd9377310d6c21612d90c345738ebe192215ddd3fdb369242d05a0cba7b138ca434d47e7736999b5fd041bfd77189bc4a53f968214f709744e7f20a34a7dc330351fb47965a2bbdc4e9f1b832a39f7190d1f3b924c6178ca1acb2e87339c9c8f36f6fddc28d6b8be3704e86f60379c15bc124c8ea5f293b8fdaecb40acb7b86e4b108971a1bb2d96f1a7c5e3795e040f88e1ae13b89fdb097ce556e9af3f9ed63b84bee305a9f2532d4f13dc2f132de7fb32d12bb7732ae8e840d70c76c35068f9dcfee113a8db88524f0fa1884e7cb493e8dc27f189a290ccc59110697c86c673a7cbe55165fca345e33f358e0b41b6e2959cc7e32667b13887dce36bc5f6d3f89e96b2c4fa10d17c47da4a21ed9c310a7a94271e1be1a0f89efe571fc9ede13e9e19a3d0b0abe0b5c211e490c371495c4fcb3dbdc976a22f55cdedbbb6cb128ca4f2727c3504f102e7c429ee1659bc0b1))))
(br 116
(br 105
(pk 8 26 0xbc6fb2d160a8cc439c98ca2f46bb91a460a343d2a2efce11f25c2692509795ba0bad73d97f48c2962f772fafcc4a4908f9563b8509faea6cb6e63b9fc593867ce7d739c5ffb3798e3e37d3c31cafd27b0ce9273e14e7728af6692ac71a7edc915eb9b35bb96996c9df5e46bf486942bc9e25192b212898ae627b1eed09efe212311f697bfa621358ecb42c65fa96329c33e1317d8b2dae2b9c92534f2e2bcd3b4d2462f6e9d4dfa77cb4923bbf452dd4f05847639fb4a0f74b69259687a47ca06777d2deebc6bb109f96f29453adcacb43f233fcc6a303bb637cca1c23d9c5f8f888d73f76ca4bd03bb7cb9fd9ba51a1f)
(br 108
(pk 8 24 0x2d433b9edca70ce0f09cf3e4fc99a4ca7291bf4fbda2b9d78e1a0d1843cafe235433f11a9d7bfc5082be0b7ed8e8d0a465aa9bcb62211e5c4fb1c8e3652907156ea075f533b965b78a43a2b5635295797eaf807d2e76e9a52dca0b0f5bc07777d8836391d4a87364988fd3ceb1dfbdb3b6d22646b8ce33977fbec22fb09990a526e35bd23f34c505415e330c7fb430eeabd0a7b2a3cb68a6bc7a1eb92dadb91df663436fab1dba2baa9a7972d)
(pk 9 27 0x1dc1c2a5e5db0288682520140f268f11b9896ee1dd0cf477fb11a105a12f26672fbec47b45f70cbdede913c57fb285bbca6dcd369c4410cf26de148ebc84ba9f0164c7ae3b5ce1e93789596491977b7184fbbcda8db2db946db9eb92e305bedba87ce39d1fa45f218ceda159b0ce68f4056f1bf94057f82e3473a79a45a33a35ca650ce4f2b9b70f41507d2d76cd2493d7d7b8273b0dca0b7de5a279d782dce2337d2886c70427fa49ee388d9adc47a8fb84920a95c16b1dae5d65a4d1a21a53b8984be749fe8de2791e30bce72c7904dfb289416acaf8a9a7304a7a844e60e03a3cd9b71af4f13d06c70a22903992388cd9fffa27b640e0fac72b84c29112bf076a9bcee57e9e0f85a37baf194b6671b2fb452da6caa6bc2d3383eda42b1c7a8f098e6382a1efb118bdba63059dcc926bd7f974da9f0d13d63b9d266519267469a42de5cb4fb6c8b20e6fa57f)))
(pk 9 28 0x131991dfd1a09a127cbe23d7c7f9f168652e594e18efce30e340a3f899f9eb9969fd9a0748671fc098c264bb5c9259c6fe820afbf96caae12489f9a9fdd1f99ea3daea376d4a339f31900fd9ddbcd2e15bc8c766a1db76e8df187f39b6ca87d26dba5214be6fd3fc6e479db33ee43fbc46ad888973f5f7b33605d22b16f579fe65d4651bdcfcd9326c98e10e92fafa37123350f06a59f6d9221f7a5ff6e02b64063f6dc57731885896827e904b7639b26910f32e551ac7931044133ba712694b5cfb6106e673fdac705f250c3f1d46ea1a283028af7383ecb6fdae32cd76cee08f94e30f72cc3e712cb887a61b34bad7b987bbf028c70fdf67399771757927a0f486fbcbceb1cac3fa17241f76c57b85ae772f216729fe5d1d59ae5c9e2f6ea0c5782c068bfa3b8399ebb6fd6fc163326f7249f6058d35c88103d44a1b34a3df905db728c77ba3c024be9f445b882f68460515e0776c82db8cb689a82e96faf7b8cde1dc0785af1c3f6e09de0d7a1186497be8bc0ed9728ea63877e1fd7b8643ffb3877d7f1fcee6f72b7121bdd2e1922677b))))
(br 152
(br 167
(pk 7 25 0x10858fcabd2f946ad94df72ed926c65ae3cb35445f8856b98da5b747d58bd755526ee65cc4c7a0f24b02ee0777c03c6132abbe7ecb57562c4e5f1e425bdfa4ea796bb98c65349951904a2d23263cd0dff9ab2adefdd1788677c4df263d90e3814aa3c0a65f8cc655af554aba31e59a51ec8aa8fd68f1d95f1fdb2c5bb804617f3d3483f29ef1fbc556675b)
(br 181
(pk 9 33 0x7eaadb2cf379b3367f34a135a4fb69527c4c7ae17b9fc6736cf672e9ff927cdeab7866c9e4d921118f5ee7f1cc82b67b90f94132f16deedf1ceb6b39939a6de2f937807db08cf2d98f15fbc57325c4e71e2d362155d98ab9b1cd6d6732734b174ae6ce4db6d46f1d9419eb88e5ee6b233fa8d925583bec6ca96f1148bc5f95546ba81c6bab3dbb69f0d81195810082fd8cc7514dbec792aaf406f669649749b14f8b34a229fd0cefd2597887647b3674a08cb63e3397cd64e0e40b35b28d13e927b7867f73c79406f4854d6bd4696caa5e5caf7ab17908ff46bf16abd3661bdd5672d95fc6f6d85269f11e5465d130ed9496dcad94aba41df264cb45e0736c822b9be8f7da8c1b00e8f7c0317bb213f28bd43c5ba2f932a32a853ae34bd8095bbe214aa32215e52bf633e96db2f2e25865567cf1392b9ef8f558f94e617eb9a8d96aa8f55ade4df0d9a4cb50aaecc7b23503333f)
(pk 9 36 0x1a4fdee4b119bdfa10e91ecfc1616894657b8f6ededcb4e1e549aac65aefbdae87ed24b12a0def4a52a09b24aee8bdeedb32db1ce33589825adb6c4665d968cf3c1594a855609e970b5c6a9391974deb1db66f905f60db34666b011beb8d1fedbec7ae155ac70140b7e0d92dec957f3c86433569532466aaf17c8d635d4619ecae6859a6b19c827cedc1bed8f409adb6df635806047ae10284c8c6b099935dbc19db7ee24fb6d6fcc064ba7c5c44acd4a93ce18ae5d027db14df980d9a8d55d28b7ee72db7eb95c2cb4820caad0e91e9bc664e52978320df6cdf20b6596c78826b16c8fc401fccf999209fcbeccf0db676ca32057ba5896f17da3ce5b3b6501bdc2bccc56cb80556f16947f7cdd35fb65b26df3379be4e6d9c1b7e62f1916c9cdf99dc2e53ed364dfce5a19511196d54efc7904195b4b1ad1e6f83615e06cb88f76cacd6cb49cdf98cef9c3cfbf17b63)))
(br 172
(br 167
(br 174
(pk 7 20 0x58eda55e977cabab9549d6b669e488785c904c4678765a77e3d44e13d46909b4745e77d6cab7f1e1d8e3277fecefa0804858b1397bc232677b196edd925e9969ca43a40815f68f3945fec9ca5e018d17d5599c21d9db8abd2db9e9c28220d8fe265ad2ef8995716ddfe52a6fb50f6af06b74579090efbab364f4efc78df322ff9)
(br 186
(pk 8 35 0xd3c49ac26da421bcb741f15fc60d09b2d0170b2dee1535a345f67c4d9ae96cabc562717d4f9af5cb3fb1c9b38f804c85f8c858f5e87613be6134b683fca37365465827f2a64202e1255be4b43fe6789c592cd1be44ddab390e26121cefb0af4cfa9b9f10f43e90f879df559573fc61d77d3bfae43c7cc402e93deac61d93747477e8e88650b1a7357d28b2e0d211efc90ebdfb075cad27b9c5b4c6cf972c71661d1f0dfde6d1adc8099b6659996fa223f366f7c6e9555998be8cc37d85b3df3389b5f40afb25a1deef1193bedd789f355c967a957b348cecd10eac66f91e2961d027c8de4abb7c19f93e47794f7098351a33e5a72b2d06814fed24233867c57af64abc76804e43a4241313f8ce134a9ecac6bbf16b834e4b3f9fb55)
(br 210
(pk 9 30 0x3943b440a5ce3d46b1c263f0e6d57f265bae55b95e2739a3dec51e50b259b4051e7a19b9536f1cd34b2d0737860572bbaa8ab51ed09ae662c0956ee0155a17b89c08f26544e777b32d55805dc86ae1eccc4ee5cc9fcccb42cab8f28cee4203ca55ede1cd951a3e8a6c5992d772edd258cc4e2f3bb6e6700af43a596ba55b22b8f51f19c4e390509fbc8751b85ca6b3f84fa433d58f57a449534df7c0351c8ac828d19c444ebecf93f8798b6a67b3e769df61e9e25be6013531e93f36c9005cb69a99f33250ef7059c3851395c66e933335a76e58ef9329a467423be87212a642e9729f372ebd1efe677c07de3968dabca9863eebdd9a21f95b70e8a6d4c7aa2bd0f7be7ceac6e374bf11199dcb04822f324c8d2eeab17aae6c5e776e22bc1f158c721e502973d5e951eb6eda1540a77d27c3194638bc56fcf84ab1e998f9a3d934de8abe51d0ce3ca3b1cda8258ef96d0ef884cab367c4ce193f808ced90992dc3ba7c84cf91ceeed0283e2bc6704cac823767c57397f0776e0893de93c3479a764574613209fc676e8ca54c4fc3dfe3)
(pk 7 33 0x2ccd95f6fb70536e535d9950f47a8ae625bbecabdf11dfdc565eb97e18dde4bdab6ce7d8c9531eaadcbf2aa2fadf3979726e55e01ce8ecd1efccf67cf6562caa33226ce696dc96cd23f946715eca72aaff30e2e58b17a732c8a38f598dc5d1ef7c36e2fd1a1be931167069f371a3dca1154f650afcbae6dd32e2f558ce1c4e147e2b792a63a9ad857b97d1cfad76d9ce55592d7))))
(br 174
(br 121
(pk 8 27 0x1b4e18d4edaa81a87ba2c813ef1646afb559ebcd4d883ddd332af4a35b23ed4543c5533998b8fa29a9698b42b98e2abecb57834650155afa62ccb73d56b99dd3efb17ea58f3ec6fb17a7be65a3265d9219d589cc967ca888358b6cbeda4abb9b255a986e19cfb8c726922f7029eccbb5ddb599679fce43a898b2af399770c6af55389f866ddd67937c6727e182b17606a1f123e992389656eb6519aac7ae34fae71e3b78b7dd5cb99122c104eaee49fe8f1954ba45791f57dfdb8857365aa22bcbcdbb751e648e23d3b8bcdb945928d5c23377e6d044f157ace7c72b38608a67c33fca997d57157e6bd73194b995e71eac61a22f204a2c9364c83739f7029b2ee07d44bc058fe5)
(br 116
(pk 9 21 0x1c6c5fd96b84d204a2676fc610144864b1da4ae145f5ece56b009dc26db8899189f7caff3169508db27a070cfb73120bb6b30089ac747a10fafcf112329893c77ef92a983f67f8c4db264233b2c89b2110262259f8d4035634cf8f7c20367989c282e758e20d29a72d385bf132acef99426d623f7e76dce6cb5545ee9728102cb5269f47b8c571089bb6efb749333826d6b1cedd291ad5f1c46e96798b5dbff5ce4326932fd4c4301f2d32fb7317db01f949b2f1ecb2b665a163650a7ddcdbbb6579a434690776cee2250e79b76958fc601f94863ccb5ca8fef82996bfcc5df95469a4148277d9277e945e73b2d3b044a8d7e1f6c9502b6bbe7b33846d253014b2df9b05df73b853e4f678158e58e7e1e965a262372d8f34bb8efcad58cb5ca1c8193d2fb397746f99dc2eda344651133a997a9482b1daf1b3a49e70f184d4a4155ac742c3)
(br 106
(pk 9 34 0xcb5caea6bd15847b5c670c713950ddb0105f9131c5bd5edd137f7b732d3969ab1ce33fd80aadfcd20a5e9955185640517fdf02df2aa9671540af95578e739eca2ab7c64739d5960a1c75855317b2edc6399776d4422c2d76377ec8dabc5e7af23dbe18eee19478f6acfaf37e4dafadb8154b5ef26171967faf1ae79f7ec0a3d6155465abd57479caf5e2272bb889ef9fe277ccf7903045be033b8f9b0896884beadbbfef1fc557bbde44e5a3d7b73e894fef78e2865827295bb67fa1c4e5977d898b114791b56e13863890c5efdaadfddb2dd8e2c82def479dc714102cfca0d5147af5545edd0176c066f98b226bb7af138968fbe39c78f1bbc905abc638bc673d7bb66f9ce6be871ab26d6cb22fab04ff23fbf0fa4a96388c5ed92a6e4aa4ab7cc44b40676dd7a1dc213b2e724ea7b56cefac76976c1454f168f3b93633fd8c999b4bc8082c021d01b76ac2e78b2aafaabb74dd80fa870101fd8be978c487abd5e2aaf58b1798e017dbb8cb716d914c71214df30888ce67dcda89f7ba0d2555482271579f6553080cc4058b255dccc22db828d3b2db9793498e73ed55874ee35f26dd0102904d2ffdf3be7295984ff13aafde35)
(pk 8 30 0x3772d2976e8370bdcc4a547b8507be8d11e33396d37cefdf512a908e764b623d24de78377f03a46bca69efa347ae6ac9f0572182bbe2a637739fc6556e4d64fac8e72d1a42f73e644138dec70ab2b6ba7d26cb3b86733bfd4d5715bef4a34abe57272fb8bc0827528dfab99e8201b1dc6772afbe65bcae45e621619d58cbedaedbf3e64ab7d9e5eaa9923a956d68f55dcbdc1ae7709c20d659ad06a2dbbddcf96957ca06bf80f1a7758e77dca41111b989c4266ddb267))))
(br 181
(br 121
(pk 8 35 0x5821094bbea3ab8840162d2ef4b7ee34353fbbe25f093c5ecd386439f6e232f5332d0b10c689f4fe52a852ea64f8f0af39e7c359e2106e55ca4059b9695703179df7f99eaa430e83467f62110cfb4b3dca0a4795465069fd1a47b7eac179395fa5809be64820dc53325b2cb149c89d455f85a43cb53fa47aab2ab8ee1788ba4f390201626c908378c62f2d7b1d4c14c83674a1e74c10b44cfe67955c6ab0986e8f8d3163090aa86e2f6c9efb632d514214f1ae616738271a55e8c04ff9a69333b682098068fbe1b)
(br 116
(pk 8 28 0x10804930d92c1b72986f0cc947a11550ef6df9fd5c42a77fec613fcb6d95469b2aacc86df44342e39f11f3fdb39d2210b32d0d1a4366b3db16b796fc555b4380cfe03756e59f77db29fefb339a63410fd20207322e81b429fe739dbf35d0b3ce19478dc13fb84d60b24e344c19ce57860da4d0b6577d1ecb6a9c98aadcecb40474339df9f364cb3ce5ce8273805fcae06c0d8656bc065b4d99e963d65ae246129886f41cf16d90371ba4161d77cd25567b7d43b0f15e1d77cd695338d3968681943c2cb4d327ca392b8d3aa137290c782b3e2eb2d6fa9f5f5e726b05bbe41cd05)
(br 109
(pk 6 15 0x1b0165a33308f7a48264ac99155e676ca5507ffd95fa8997b6781b19236243dab05ff7ca7195c42afe7ce419dfef7aac0de90cbca449caf66237)
(br 106
(pk 8 24 0x52334d2520b2a991780bdf4190746076bc5ea1e330d9c3732f429430bcce84f78e98e690d34c6906bc93633a8d5c5df19873413be7f9846795036d2628d73b34827a4afd885df57e8d158e24373877942bf724c718f0cd59441af79caf5ce55c31c550d9496c96ea6bd0372af77da177c1d8f49852dd94661c3730bde5b01947f6ab1ee909d26224cb139dee3d05a3e34e74a86e157a4c1a0682a347af7cd3ed26a35596dce8d10c7bdf972d)
(pk 8 27 0x27f5ce53d06e50529f72b3c8233a4c2637420995daa9524f8c41cd09e34cb43b5632558131087aaddf1d4079cbae149acd1e13187be0122cb6ca1b1aa135d7195c2a6b90b7e556ca5b70855ce733e036e46721b8d571a2c8361c828bab271b24266bd10e655fec59ab021575c9cce24f8a8271a2c84f820165ab9b3d1a22d94a7cb8bd6b8ae8faad66130258959bec658b41b5d1ee346ae958e453b2014b106e759b8c0e1349b846721a127036c40219889e9cb7d0abc0159414e18f037660293c89311e90c8457e77d865648bbdf01b226f8bb3e2673a58dc2139d872d2d85ae177dc6448ca8d2a8c8cc6721a4c0363cba401cb5b22f25b9d1aed9cb3457b8482d559b8c33f7dca62d62adac261b80b848262e3f7)))))
(br 116
(pk 0 0 0x0)
(br 194
(pk 0 0 0x0)
(br 184
(pk 7 20 0x3914af59e7a8f10d59a7710ae16930cd05db3f84c5d3382bb2d15b97b8140526136e82c2933f7cd94ff19b8c859e1b3be27558ebd57469d60b3f9046709ed0ffef8cee5d1e42d3ca139df72f715f7d31)
(br 209
(pk 9 26 0xe7be77c7b3390ada4cab97922110afbe1d72b8c145b4116f3ccfc287a0b5eb3d9a3328f7c2be54997acf17a8c1429115b1c3a592c27293dfe174f6ebdc76389e7f9a67c4cc4b1c461dab58e1d42ab8af382bc835db218b2c68c42c2af1082dbf67a96b741acd13006378c2198a8dbf32ed0bddb0534b933f0a46975fe69649a7be4100815dfe5f916c6954c67d42dd3d0299bb258eff6780ac4a2264b0acbc5ba3108856d9ed3ca59b27651055655886cfe45772bbe33fb86e0af6dbbdddb3fdbbdf0651be5a2306b82726234a97be33ed12a34fb4d8f41602e90b52ae34238748ce8676ddf46974d621a119cc5ca1b9eeac217b931bbb43dd23390a4d04efd9996d8e13069dbe5a85caefa7c5df7529df599a72dda34e5aef8e29b1b8d2982dadd6ff2d659c31c466cd0dd3e260dd89b73dca2eda131cb5bad90292c51ed97a95561a69208ca4f6fc0add43f927)
(pk 8 21 0x679de5db2912d3fd66dd72af43d728e5cc245ff4662dbe67bdd7a7f8381b14818c33664806cc2627fcb6ada48265bca64b16d95ea8c792c6128da6884e9f3f98ec84c2fc88d935b09766c316c20de95587596b7527ae34ecf6ca3ca1499ca20e1481ef46fcf8367867cd1aaae648bf039c4edf498b955642bffbe19751a6fbe7fbb60d3773c64ec92f670e35defb7416388d2dbdf358ae1517e2771949df4f82c4f36e567989924bd94031873464d14d95661296caf56622662f))))))))
(br 180
(br 146
(br 119
(pk 8 23 0x6d0100a484dc2fd691259ee16942051337ed613f080d146522d5c9e36b59ed08f6cb24b74089f5635ae9b43afd5f057a2afaaecb419569e2bb711589c222b4ab209845adef2155a95a4c4823b82ab596fcbe80caa27c56b7f1ad4a7f099744e03268d127dc37474ee4484db00d59ba0e412f688dd02f7f6ce25f607725f998f646f818a37bfa712292f0b3de3bd5927db36c7f411dc0cc3c4f9e3b93cbc63d97eb4aca37bf40485b447f6748fdd5f5627aac1cd5faa01ed805a51cfd1df1)
(br 127
(pk 7 20 0x932117af4657b832a7ed6154a7fd94f855c28f39194fe29a0f49ce43194cc4f7b95c4dafade3bbe54a37bb636e3d44b0546934f5e89293cf1cef1cf427c97af80c0b13ddbf93d90cd6771799f371414a1d9aa29e6f019541c7f216ea3dc49b60b0397db5f2f7358bcde963891951f775b5db3d866710bf432598c85a5462177f79ef47)
(br 115
(pk 8 30 0x41a3e44f3a345366939855665d26d0617fa7d35edfaf22ef9c5355bde443c52448f94492fe2f6b36fa25c9c27422149cf88d37dc275e65d36fbe77c89766298e21691d56599162258c4837b9b3ba2aadbc219f382f91162225ecccba8623fe2ed89d265d3284e06c664b3b80cdf2e9944ce40cecd3dc96fc710e6c2912dc41b58962c964f87c65528144b8df3e4e72cb47cee5d5195c1ed1adf50cde2baaef1fb3b84d5767293214798b8fa4755bf8d566bb70e5b6ca8a550df1690fbf0a4ac43ce55fe6e49f1cc254b22ceb1cbd8df9edbe8926cd6b7ce2789c894527b6fc87825e7c3c4f658369f6211ef574bd06c66a34dbec0c4f9efc7e462709d7842eee14b9f55d981)
(pk 9 31 0x368fd220231c55edcd1b4ce8a1ca2ebcdbc1213ec6ddd19a88e2f7d58e8dbc9d9177710de376cead45c1da4b31b651ae7431b3acd3ac891e536f793d264b7b89db28f09ed83a50e20753cdf4fa366dbafd37aadb601e1249ec1c95e55a143317eaae9347bde8a5583887c4034f739571a31a5b6443dc4262f97efe2787c42ee10f748e8d2e9246fe717e41b0abf70a94cf7f099edee51ed93e0483630be9f2fa554512d019af09855eec5c90d7f3bb602f13298457acd091e36aff88bec4164fb6cba197dcfe7b3c45204493d9fd9f1a4fb9d1a2f9750a89118d0c45dd478185fa3a78031a03fdf9287843ee8c48bdc2a4484f37b4651e6951f3ba8924e0f6cdb359ec528e8f2777391dfdc25610a7854aa5d4f9c349b84e4d624be40becf6dd19a3d7a3890c78a1a508685d4cf6215f088147b65972941c4fcd37bdefd2591e8cab224714d9381c05f272434eb1e76a3e7776d87b2c2780b7cf9b524a3ce52bfb84ba9300fb878a7ed2eb85267f015289bf4a5f798d4657))))
(br 158
(pk 9 37 0xbc8ab111b6e3179ab7b29118bc6d8ba86ccb1db2fcd9ecd3d9bda46bab439059693963b2d117233026cb405efed8d257566fa1c837a20b4b24abab856ff25b1b9de2355921315caa1cc976cf8e973a7c92831b61671b5b343a6f7bced9b6130ea79a687a88d3e2462b067215927c4d9a831589e3a0b24855ef7911741d25dcecd3797fc504f13b7a63425fc445c278d18263ac4f12105605e2df720be2bd2e4b2cd55dc10abc16e33ded64f19c27968f1cb4671ac8bf867075a44cc97390596938598165a6249391398e6bab0ce34de92caa52626366aac5e19f64e0b79562bcaa2f37b35c23971bc748c5e9bd316c54604cb5cecd37af5c655511d498afdb2c5b6531caa2f5ebf9cf1a0ea0bdbb835fdb27c973127379045782ddd56dd07d4467f271b4aac526f19a8de31e3b9e22615b6dbacb49609938ccf60dbb355d7a64bc50e7fb192d7d32e01ab1b71ef9fb)
(br 151
(pk 6 20 0xbe77a30932732456796e99dfe0f2b1de2def95284df66506777436b4cbaad36eddd65f47bb6abbc566d90a5b3a5ad1784e13230cec91bddd63867a555be58c9655)
(br 206
(pk 7 29 0x1fe272af7717e31b78ef7a37dd4bd8fae24630b28f6e1cc8954d29617ff218f2d27478f951a581cf2331be6c1ad8d7aeeb62fd59a4dff1156440a5b66bc5f2a241dd05f632b14c66c5bc5f261edb948f2f01997)
(br 162
(pk 8 20 0x1bbf6fcdf3e202f947038bdb718f0e43bed8cc591bf5b23ef4873a72d679f33137b648be25991cdfba44223980d596b496cbafd37b7ef67c9e437bd99ed2d50a9740fe2e51e4ce19df24e1184247e20b09bdcc56602befe42f721cc4e1ce9cb478aebd8f682ee14df266b94df33e939b5d9f633be48a386fb37ecc9771dcc70eff279a308bec0b476fcd3665ebb9f71e6fd92e52b)
(br 174
(br 121
(pk 7 19 0x36ede6f95fa47d632cf4b0cfd4751248e49dee697b36e8f05b3d0996276fcf86cb496dd2abf5db43d59a44c43bfb64f9b8daedf66495596a8bb64939e3fe236a7cc6e10990d98759111eab3d9090d0f360243ec1bb637ecd4446342282559be214b1781482a26f77)
(pk 9 28 0x35bef296cd96abb9d1a2f285c630f7e11aa9927e996e2c974eb2787566f770bb956fe7bccc02ab47167969f3325bf3f954666f8f1fc8e01cb794ab65a4e01b1cf7a09ef7db4af4aa21279272d25c6f9fbef5594c557eec8671d02cc5e5b63a34772aefc69abb6a357a615566c6f410439685be62132d2abbb6efd76c3a21a0b6f3805368593dabcfeab9046701f7a6cc24442e315749fc9efd37aac831e47bf45ebd337b0986b383ad33c2dc71ff7eb237d5b6532db3045248cb37cc598f99218b2ce9026ff648fd9bb6e733f2d51119444d56ee0077e40fab1daedad316d7f6108c581d2237776c23491de3edd55886cc8faad1edd3924e5a1248ed0c7161d6d959ee335b6736694dbe66fcc5babd558b33ed7672e359b55e6f118e671f2baf3f5ca62d209c39f3119924dd99f71f55b533f4abe500e958e8e3482aa82bb2d33dddaf2381211de7c4a2247ddc7480768afdfa29e90b78269e493e266959c6877d2691333d54848e8f4f1578c2bf746781a5297b637c03fae3338c566553bbecfd33858cb6bf01409dcd7f28c6c734807f45310f47d5b0ce24ee6f41f1))
(pk 7 28 0x17a59a8c871bc17c4f99a6aea287dc582cfdfb3e62ea1f3c56ab12d176f5ef338595d5f34f6cc58e98b55e5a65a6902e46f9bc4682ee59edcbddd2cda9a3cb35e999ad2acc6a2497bbf40802eb5668f46b7f48cb7166d3fbdcd6ea6f78c705a3f5add130fe13d284dd03badbd3387f70a1b1cd28223f5ab319c82db99a386ef884273561370d9a34c416fd20a3b6ed9f9)))))))
(br 184
(br 158
(pk 8 21 0x330cded97678a59a2f36c5f36c1c9f4b3249547992ba8cc0e033c8c4d56d879292f8db5ded8331b9be7f1e9dbd9cff7d8c67f7cb2ecf25b978866d5149bd96cf27c969fcf61b9db213d8ad1a4b0dd8805208bd2c1bb289ccbeefb6503939463c904f6c676e3c8f67bfddc5194643e2726cbb392a7256d524bb8bae149ecf2ca8d1a9dc4b4f6373bebe8c4cc5da52276f57c423f9b672e86e33355f988cfb2cf619bf8d5f7898820620a5c51efd29db5f43313b3f48275f19a8da52c22ee55c071feb)
(br 162
(pk 9 28 0x2e9bf2ad7415d740b84e52cfc8e42d1cdfbb8c9491e4fb36eba072157e72fe210af7f7c9a487811cabd7f1cd1e8d3be6711aaf28fda34bf9080899c3ee951f3ca0a8e00e9396defac74717a0cd31e8d4abe53bb7d738f20b4a95956de7281435564f9a38fe0261335cb0d3afe506956ddee6f15b267c3b8dfcff7dcc519a8e8aa5209dd469821cdbea3e494a92e8d6ea4cfcd56e4677b9391e55bbb6cf621826433faac227f41a7cf9dc845f15c08879c776d8e7953e65d64ef60356a608e43f95581d2a9346ad8eb11abd9591a9a9c5622d8b647fbfa5c28acf313d9c22a365b7476cefcd9ec233797e4db3676e90a298b3c89c700e6d594b596978863c6df340ab35f28f1aa3cf9b3cde0a02b34de82196b0d56d23384df665bb70a8ff6380bf242a38dd3d9baba46ece1d6c36a61cac35590aa36dcba8e1537baf1c74766b199a83ad36a2b7e430afc259833efe154f27d9a630fa940a4565a266d9311d251f28d088ef636eeb3cde175ff94db9a05273022141591bcc923bb8b26955cff2fe201a9cabef7c4a8d216d6792e4136cc426771102fa3b6ee7d20d25d9ec90c7cba3562cc93e60d626f08c788ebbf22fa6d99cf637)
(br 174
(br 116
(br 146
(pk 6 16 0x3390cbeef9bdb2ed89e43f22a6ee9d6e4a3e216941255ec19dfcaba5d59df131c908ce2f73a3426029b37d1fa5)
(pk 9 31 0x1078d1f12e9f9b77dfdc94eb76d96ac7028256d7f931533389717c4a4bbb64362c2a081f130fec901895c31f59739251a3f8ca4902723f882776273962ca55ec62dba75b94db8fe4f62e5248c63eb28e1a99c7b4633ee119c5f925651a727b31227c9362c29dc86f93d8ffb492b2f5e1fc9bb1c92c5b49d4c08be82ed99eee132fa00bfb6794fb33aca117c9236bff19a9b9271a08bf3ac7f2b91b967afa527cbe05099c9f3239ec59429d602bb99edb9fe6d1fdf84427bfa4dc63d30b94973646adf378bee7aea0324d589b595d45f509f2197be6dec701648863e69413ece3ef90f108b2c5af03e2bcf9a8bbe77f5afb47f946fb7e0a153e531770967d7e787af2d9f395ab19ff277f4b2d3d9a40b947cf1d1a036ddb463efd5804cb7190d2ab2c45142e165b638ee63b20dff96cee9c659ef90f175771177c145f49956599f6c93e4a8fac770b3dce7b46b608c4abd5937750695796b6443638eb1b7dd77d06351a40bb6dd216d6dcfedfbbee3132adca7293756e36fc82610c78d58b32f9ddb01f1d7a18fa4abd5eef81426d90b396a94846bc0b8c44baf7c7fdfaad7d2352f6a6c3))
(br 121
(pk 8 28 0x38cb2739984878f26f80b5a2230f4aa359b72cf8857d679bd8b0881a422336e12f843d2ec1a7cd566f1d6cb7b89cef88afb2d644fcb4e733e602211bb85c6f76b49be513c6a6977dad131a9b65312c45d7955777d8b1890b1642fab2c556b62c88b4937ca6cada8b3c31dd62d3e1a4da5845bf9c69ab97d71aadabdcae71896fa026eb7b17bf33d360af573ec2b8deec589dc8e59b1893926ce49ce5b39b64df3327dbf558b244ea4eb138ea4965b7e2fb926f3deec596c0c7b89d8b8d879364de5aa26fe71885bb60eb7cd4b4c23310c0c043746b7ef60db93afac962c1602c28cad96e80d9e2093d7d4a95179bfeb)
(pk 8 29 0x2192efff6daed808cef6a511abdd589755b7def246a6d0dd96f7d7c338f9563a13a9504360b119863371a8aeee1c9a9cddd42c8276286a24272f62cc1f5b2efcd9975137b957ebc5f7faf075dd409f5ef2333e606a19756976a6cf7bc93ad0eedf97ddf46b36a57bc67878a55f210181ab0f72984663b89fde6a6cf2fac917d1675af78caa555b3c6240d47d7992b665a03391567b03d277d04efd296c6709efa2ad7cea00c0b1b9044a01bfb2c2641afae13da5cdec3d9e02422123494bd1bd92a29bdae172556be6df734ca927d67bc1be93f8751a3f8dee5efb93de7284edfb847d2040e808cddf7f7aeacf78988216b1c677198cf8623121ed582c3ad9eefcdbd65f47c3af79bdabcee6f91)))
(br 146
(pk 8 23 0x374cd0e90527462afbc61a50af6f1573c5d4f9249751bf352bde5d31afa8d673dd124ce130ddb29b28f49eccc78a7defc970c79e2ee0577492a37b9ec376901ab2ea3325c131ec0bde8c33ab528073c676f8be7e756789ed365277185be67afa2fefa2fc184cf1d21a40eacf807def74267a7cd4dad2a65f5a556efb16338a5b27b7baeb25d36f993eab005c8659f5184d1a14a127d748f1b9e26728cb3fd7926f6d91074736c24d9cb0a57620fb9f37bf97)
(br 167
(pk 9 27 0x3a217e544b61bd5a8f68ba5655c69e26736a09e20d1ec590356baaf748cd3f333ab09a8d7a19eeaa61940b0ddb5ee698fab5d57a7be5cdaf9355cbdc37709ef7d1e396895abf970a34f7878abd5a3c0b47af5df9f36be4673293ebabe67b1df3f956054585f9b84f99efc4ea695e82c8fab3e6953f0fc4f6970da7b5935361393af2a9460a39167c5eec5a96ece333379759cc878216af75a547366d04f49076e01194f64bb6814264df88bb4617748dc72be8dfe16e8fe82497be14d265a62d7ae5c1adfa32ae65d947ccab4815ee7c33498ee5c662d8cb1e7734aca2b6dc264119c16bd426932df14dbbe3399abe3c31b9a5f37b99ab7b21b7e43a9e329fc260fbddaabd058adc20d209576caf50a34f7db84de2df9adf88cd887e6bafeda6d2ee5aef90467155e27ef)
(pk 8 33 0x65be2f7b16a314b5781c37952aadc93c37d9c27f21593e6554e6d959cdb44b439b75b70c31ff993e663763e6c3e7e39e5f458e219f3d81cdbcd863a3ead84a32bb3e64d937ad09e7bde4fafa6cac4abf7185567b8d42bbb8dc1e2df214f0c639ed67480b9a623be633e5678d5954be9e39efcdb433dbb7537b3826defcb5df8f3d8dcf5ee4954398ee62cb4adfd78c5b7f677889f2aecfad2f764f1076d5b0173e721767c37596d1dcae490cff306ef99b1851b8373315df202bba95c96d06ec57cab6ab74aa596d936f775))))))
(br 192
(br 158
(pk 9 32 0x69349b6daa53f9be8fab6c8a46732e19d56f580d2a0c3acd2a6b1c8220eb92ba4ff1567fbf86e47e917a11ff65c2da295ec1f5938ab99db636f8ca5495ffcc01f58cfb563cd18cb84756e41b8676de1e7ac059201518ceee0cec9130a9aacce7f3fd639054a08b6c1ccb8db37acd2c5e52c794a234608eacccc9396b1080fc9c17caac0e427cc5255e934b2d1a420722a210d1b6ce77ceb9f2cb2fb8c4e8f3e68d3240e4b3fc467f36ddcf91d58e1989863330b16445f99fcbe42f903875b409ae826d6b620e80e1b89d1ed702992cd09a35b5ac59d1032cc47f98a63bfcaea7cec88e5a0081d966f34b1b8e459a2b9c80efe6b4ab544ae31a4081c5f52b2756218ce9612d2957b471eb89844747727894de0d3fa354556036d71fc9eb03a08bce3a8d9729404a333b9c3af9dd3d66da38f39c076b4a89efe012272254784db72df1)
(br 166
(br 116
(pk 8 25 0x1ba6bdd2cbf62b6732d7951974afddce700c53fd71393db1251a7f519ac4ce433c9877d776d46ab19c3a493f9ce5a452cf93b2166298e45052357db7c9b1cfdbb7b7104ee0e3b8a8ab49469dccb2369208c44c63ced90764c2a01720a989f58ab39024f2095c8d482551098835f606d2867ab26e8fac15fccdf00a2bf36ca6c9b6fb85a446de2a909bee124b655e4b66b51ed)
(pk 9 28 0x26dad15c92937b8a4d66b4cc5f0a6d356a57b9adc8beeced91ac611bedc1b8ae0a198098e19d18635b7cc02bc9f4cbafb77f31776714acc26d2badb26f924cfd6a206e6bdbb48aeab0111925efdb16cedb598909e3720bddf6d2db09ccdd9b0252b5bdf9226deb5f43eb167cc4366133f8ea496c9f0dee216b10a27d06ed356d9d4ae49557583819fac1d95227d3f3b324964f595b6773bb6295f0376d97d5984dced2956acdaeb2aed0664f248b3f5edd2acb57d5737cbe939a1f4520d6c9f36cea20dfb6bad8b2afc8e5eb4aaf5ae3a9bd8b2abde497bc50295d7b73e7578277bdb359fcedd28534413f794b662346a5537c14f6d5759b84d6d75e9fcedb6c62fe5bf74d75b053bbf66dc377dd18936d52e14be1b9acb65546998d7d26b469be041ba09db19a2aaf9688d21f5839ae57621f7f2336faf4e4595d5986f231dabd6736c9b3ad77))
(br 174
(br 146
(pk 8 26 0x2cff2d911aeb528ae5cf4939a55b4ae2dae75d65f51a2b498972a13139e90165cdac93c4ad9469796d529363a73919db133e774c28170bde01cb624998aeb4a80b2f0f30f4684da45765bf87126c2cd727338b2334a9fd962b97c673a936df0075d24f9f709cd205c84a622bbde587aad759bafda510f49c93adbe37d24d22612f6fc420c6e7f37db75d65f4866cda922178eb9e3c965bdef741)
(pk 9 27 0x11fd8ee327edca8d4639be9302dd28ed36f6c77312fd6c9573604fa5dcae6d52d98df7bb6f25b71acfaf01596af189393e6410f75c8d6adb28dffabd25b658b2accb63c8c2376d5402392b9beee2aad877156e625729bb44e734eb6bb5d7ae62f6e3fd2cdfcd9fdb2fd8d6e552a35a6cc7f35b69caa2046732edb9be1beee8f65b36017da6db76310434e384607b6513b94cd246e5a6b133ec8363805fa933f8a621e950b51e0d6d3bd5b0fc411eb93606a52135b925b7bc6b277db65b7331e402469be2773bb8749e2b8a58f203725b74201dd076891bdb0f28269a510d246fb94964deea8ed077d70ea137db44dee034f99fe6fc67736cabe4e6c59371a857771e433037b955fc4dd99db333e1b2d1d4cb90a8d4dec5ec9ca76d3db2a2772893dce85eed9433271be9b1d35cf9a6dcb1a8035919ceb13d0588b9d117f7e776b4d98d58b61ed7316c46fe5a4920955dbf1f9))
(pk 7 18 0xddbe611bebea364a58b389c564928cee23e8d88ee075c51f93180fe620ee85fa365a7f01249cbdcbe86f5655882db6b00804bafad2736302bea314c02373b84df2ba36c6dbba8993b39a4fb3ec9605bbaedbe21183cc7d1b7404bcf15137b65f99b6bad8b3245e67))))
(br 174
(br 143
(pk 8 32 0xabb70aaefe0773a349cdfad932ddc5f19e92db8cabd73bed677c3e558172696269448ee97a4ace2f15e31db2ae6e11556c376dcdfcb53ad0aae4b84396bf83a779324dc31c493ef8d71d7e810ffdf216b1fc7f332aa35b76e92c1dabd584b8eed0977f69617b10885ddb2a87ae6e310939b6530ae796b7544974f9be387be7727815adfa9335f49fc6555b699c2bfd2cb5f62bbb80fc2253923c54c4343b2fe0f8fed63fed27db23d6d0293ce4a99adbbdf0ca2fc858d56027daf5ba072a9dd1e32b5cc68f88d2c5f654ccb63cc665c18f6c27231da62cc672ab86eef90c8dc2bf8ee650123e88dfab043e7c0a75ec5d875edf592c141b85aedf9ce373927f2ce77b2afbe3127811ce14651df903afe3ff7d97)
(br 157
(pk 7 22 0xa27af962c664751d27cc78f599ec8860e2f9787225fcbb91c662f027255629b9c0ea28fa50ae3b811358e23fe60c8576c571d23122f0e63ce5a1d1e34ae36b6e9eb789b34506dd1dc1c5825e2267)
(pk 9 25 0x1fc82ab90a6b22fb1787b44e7a5013b98cdd833844c65af7ae78d8e478e8da87df2894affeb3e406997a22f2788bf84c7f070c5fdf1cc6786abb8e0ce36b3e474f5947c504719787547b6b30b04e3428df933374fb1793793952ed49b2d09f7f6e789e3f6671eb774b32c449dd0c43bab119c21eca103b684fc48f41eb8c5ae338dcef938f1ef9944310bb8ca70c572395347a94260755da58f13177114186ee3023300bbe51931386e223cb68cdf62b41af88618bfb436b4853196f64964199c0e11028f1b2b1633bbe31f5aee337b17d35ac590a630e6fb1ff67c4074b8ac4b830ddae2728af8d4fbe37c88bed5de5a06aae6362c7aef81aa356c9dc4e4b32e33725f42272a673a6f28362c0a42aae6359906e3fd8bf528f0cdf14c8482f1511e48506aaec43ff8838266501df644fb5824bdb8a5832fa31cb64270cbe3280b2d55d1e4b57123c8a8fc8ec16dcd941ede90c4dd49b5c972ac3dc63ac478e84eeeb2726b6f429d10fe444bbbaa9477e39377e6ccdd6a6214c66155d7a8f0e8a7f64a8221d953e6aedd25eb41d55154c719c7bb7235ef9b4f62b8ced2772aa3571b7496bd3320c5823aefa35a563809792d90af16fcefdbab)))
(br 208
(pk 7 29 0x564bf2e63a55766987d712834a8befbab6ab5a31c59f647fd1b797599fac2a52a62fb566b6a9f36b4c71eca63cefdd6430c10c2372dacc5faeb0701dc7553a9aadb21bc6a28d1eea01c6e5f40a8f00fcb786cb1ebab5a3765c86a2b2c8158b55dad14ece3152bf546dbaeb2fa296cbecbebd2999aab2fa554b5aad9d1aaeb2a8a4bab79991e3de14c4cbb8906e5714c848602555d4676cfeb)
(pk 9 21 0xd2fb4fa35148ae37edd750beb66677dec6f0eb2d377b62de2c5f337d9a5b27b32f1fae3f3c59bacb4636b81d88c357cb80ffafb6685be5db2fd5bc94c14e8df6636e8df575eb9dfa622bbdb8f0dcbaf4d6e3b65d6872e62bede956a359b79bb8b39707308beec8bef7db28c6f7752addf7d9560e31d1e17e253fb8e54d7a8f7decb34eda8a3dbc2e3fa03ee9f2c4a431cc6bab663523c5be5db2db8c7173ba98d1e2bcabd6f28d59a29331b954330a98cc54d97fd2dd2fa1068ce5db2c52a54e3cfcc74d603b773433fe84fdab1cc6cd468047ba5f22daf47adb81c857d9cee9acdd33d5a381e3694fede30b586e77eea3e5be8c0715caaa980e844246b6aeb62c371ea8e3d8944c6de447c6fe9db6ca63b38a34a0d194fe29318af3404a22610fd99c1bb6efb669ff49fa47eea38c2b79aac484c6d267eb)))))))))
(br 165
(br 161
(br 127
(br 139
(pk 8 32 0x7ec4be6b05b655d6e326d0ed371bd99a2c83b8ebd325752ca6dffcd018fd1547c466297192a16ce99bbf13c0a566e2166e28e392af14e33f15d62467ef095cd9d23ec8e40ae145a9d7ce6b12291cfbc9d2b4aaf55307e54c573873a4ea393f943f4393cef1cf2514de54d7a3341a3c4ac796c66bd2227d5d6276e6693a7eab8ccf1a271a3a2a18a9a749ef7b4329524f57e472140e035e95319bfed9c4bb7d576ca8d85719fe631b3d8dc78995573717ff952ae147b653e54c4ba7b6e1b9ecf44ebcd0655b4750f2a66f0e4fc0c3fdc59683198ac37a1cc5ef9d2dc55e83d9d778e63c239f93aefa23978cbb35a47ceb19b4d7a2b225cdc907278d93daf74cba950abde2214a3683668acbaf7c79c4b1658ef4713ccc2b9be0e397fa5c4778a36a2e515d897f)
(br 115
(pk 7 24 0xe3394f8f55ffd9de52eb8edb73fbbdb732406873fd1f54b4dbf7fdc6726536dca26c8f6c4fbbc54299c8f49c6985d9b318f6cbec8b59cf8611e089e86030caef1f8f472fe3b0ff95db1b81131d97522707ee4ecff3176d755287fb207a20ca6db6e76a24f47cd4f647)
(br 117
(pk 5 11 0x7f4782bd7cedf2d78f46c8dbfa87bdddee36fcbace1c5)
(br 179
(pk 8 22 0x13c76f73e1b59c0a414ef418ee36e15d6dc792317bc9ed505a0d6244f77b7e1b8150606abac164724b0f4ab84df789ffb89ded0bc2f1bb59d151763693d5f9d8bde27fb8c8da3a3edf9711c89fb4be449651795e06e971dbf84d97c6e8fb7e8731c8ad30511b6d4f779b51c157f076891bafdc20e9780b352b01172831b93e36474d4fe9535bdde243b1228199a08f8b1779e3aa26d535180c668a6ca8aa3778ef3d36f2e394734ffe18f448a3a3f9bf3521dfe6dc037786cec54c764ba88753513bdc1b5d328ff11f4cb63306c06a29aa280a6237e8d5fbbdc27ff9)
(pk 8 30 0x1e23bc557335d138e6adc40e723bc0e7fa5cf78f995ed9d11caf05efe9e56711cbf518ef271feeb6b81fd894f1b814da53014dbcd4ff4bb75300f65194475b279b5c84fdaa376c5c40e9d215abc1b95837d942ed7587cc7cdde6e2373281b4f11ddb2e276f640ee1d13eddb2bcec9d07c3277129d2d9585743c4f976516254cec3b222bc5e328e877065cc150cf92273fc447cd3c1b6b8da76ba9fe2f6b8dc1bec8fe5606eeba2d314c0a2bf84330ccd79da1dff32546bd37a0c45f6e13fc502c06d356dcd47d7088a89fcef1ce595856e1789ec77bff249576d356588edc0de88bdb5bc389714353719763f95e830f9d14f3ee2fc89ad0f38c3a653126abe195cb6c6c511ee5644ecf62fcebed0d4158dc1b236ef4381da68a6da7947848dee21df8b96bf)))))
(br 139
(br 115
(pk 9 32 0x3862793e5be10df6b559612b2643c94fae36fcc315e2b05b93184f7fbf83749d59ebc287f22e4b6f2ec4f27385c68d8550c4f33437449cb0a9d6b9b94ff6d13f386ecfa3c8e2fed719c907464193aad269e47a4e5d99bb721db6e53d27c65f8f389c398dba78fc54dbcbb35caee487fb49f7f8e2d5620c3dbc9889ff30f6bd8c4edc98373d3b7cf5f9b4e13876a4c62feab0fdfe9e1de9e7f8fdc997603d7e7ba2e48ed7e18e2f7b2d2ecebcb2b7ea22bd5f91b4336f18fec44e3d0dc566d4fa5dbde0b47dc67f658af218ac37e13650fc8edc597826d39d5335b7d7335af261dfb4abcdf589b1f91ed99a155d1fedb0f794ca0fccd7fa8cc5be2ee15aeab1bedfa388f44e77b19bd6778b327b5abd2fa1f34880739614ff1952661efc8659317389faa2b1c4ffbdb8debda51ed81)
(br 105
(pk 8 23 0x1adc7cf66ffa8ce7f5b5cf6ab23c56b3f3758b0a4938c757239f5b9c633a4ddd6397f936f65d64751e99759987f57b4dd1cafe42f3aebb6110fc44be91c525b3db5bba335d6edaace4ffa22adcbddeb3bcc5db6e2d72eb864c62d56ebb64761506ab3555693726aeca37ce794acf136975a4c8a793b8500edc795c8e4a5b7126e5e3561cbe65f2ea4ddb4d959ec2b6d630e27b94e46e57115aacaf)
(pk 9 23 0x2af78653101a6c63838639fb9e7432ee952e5ff6ce69bc735633335534523c9d47b5e114339a92da3c66babff444ea5dde459d600d53d95e87ee5c733a8e724233b0d41fb9dd1177266e254cde22f1725ff47a1ab75141c779c491f5ed07e4703ceb57b75ef378cd14a999a652bc0392ae53f9add21d88bfb89ac6fb24c67b7f84eed55eac5be34bb41b648dc98ac2b2bc474cc752ff96cdf1f5e5d22b6a38b6290dcba15037ac4ee991cc68f1488f475b45778cccd16c54fce0b9cac7bd9a8f44d33b064c69a1d2ef7a8bd63fd5e3973f5d4a998c0e6f47a28a5ebd9473b6c38f4d6291fa8bfc47453fc627fba274fca9b829f14c8e6355a3dff16d2e333c6287ba6f58ff3574dcd988f9b6b5abd3abac4b8dd1f12f14ff5d4b3d30579aba98c6fc9aae8b0e330ae7e453c4eb649e6b6f95331bfeab0651ad3f4cf44f01e2ec4f0fe76ae6cade2d9b61ccbd3277fe4eb86593daf5271478a7a4cba7b6598dde16c54cc4de9ae63f43b341632f38da9e3290abd65a4c2a5d2be5)))
(br 115
(br 117
(pk 7 19 0x12fb4ba8f8ec43dbe80b8c33ab23677ff115147ca977b8c46ced742a12e9efebe3f9c854ff117fdeb45c3c8a0abbd8844079ab6c1da5db74c8aa2ab310a9b677b4f5c71ed2a4e7b6779db5d3c372544fccd1f9de5e47af5a29be76ffee4a8c77d13781bd3439867fd9)
(br 105
(pk 7 26 0x3695d71da7b1be863d1d9743fe370a3e7f4711f5c4738f6c6cab4356ca3288f9a370fcc36ba2b6f29ff0af958c723921efb224c961476b3a950f1480cff098cadd3fa2f58366fdc627fca0dde36d5e2ec7d96cfc66079a8e301cd7b654b5d911de3f620ccf4449e9ab69862b1bf15eb51e7)
(br 63
(pk 8 28 0x59f6d39b35ba2b3b71a8a3e6f0dcfe11d947a6f8bf3123fd60dcfc5b368ee6a1fd171c2352511b9b73d3f8b6df16dbc27d95de00ccc364d96e8c0761bedb84dea3356d0ddb29bea91fa8c7bff3fc036e46322e5c3063cb6d9db736ea9778cc7e3d46aa35d453871cbb714279e9364486331fb8e7c3d30638dffb7237c160f4ff75efda1fd17ac1b0ce6a6ce0d8a6d3edd588ae7946f8adaee3b35461b9fe62876caf58f4dedb)
(pk 9 26 0x7ffb67b01f6a366d9db2203b1057b6f6ce4c67c3439bed30194cd3318a67a46dfe3976eca5cddb3930cc68db6446293537eac7798e3c0fdded7b84e4df47b342a61d11db77fac2b73bf8ffed26c4c7a224898b7ee3945be7fa29566fc39f746e11bfa63bd3637221546c1bd4836d3708cc77ed559fea30e46e62a33e5deab2d946ff6f877afebb0c118642b8f149b55acc4e7fb35b2ffccd6d3d9caa5bf457fc9b23eb337b62da2bb67f837a22b97dff8f8ef9ac784e0c709bfe8749aafb745147ae137db2a8d1b3f0cd8f5119b4d2e7f90f66778fc8f9ab65fc518982bc4dc22bfc82cbad72f988263725db938e360de3e1fa18e5fc721546c73b52e06eb7eb0ae2c1dba67186e63439ecbe8f90d5673b708913b671f8bee51f59adcd43e67f69eca2c5b76bb751f1ebfd1c0b0f58d43df60de6deb34d1ddb17e6add71a3edb4f))))
(br 160
(pk 5 15 0x514796c0ff9ba9b6ef7b351c7a634d445cea5)
(br 179
(pk 6 24 0x11c6fa2c39be5b7da8dfee73786ff2e240e52818a4ab3376dba3266a6997a8a4db706c45eb)
(pk 9 37 0x19bf20fce51c52627f83629bd68a6f46c45352b0dd4745658af2b168371dd595706070568e2fe14bb21d597d758a4c96ca3d37aea55cd4060722e99fe0d8bf0e18e5e22d9071abed8a6f586e6da780ee9a6a57d4c5b390389a95b4cff6d98bdee4aac2cf5d7ea1e00a27f4cd3baa79537ac741ba7c89ac4cde27bdbc4c4ff0edc8f40ec615e07f14c96ca5f4d506e32bdeb3fc0654c66622937836f79ac447a077db64531786e9efee72551b312a6dd117ae4d3a075ab314d53ae16dc9ef7a3a36057ac535d693022550eff90e3714f0f4af54c5498ca428bc76ac593197166b649d69bdcd6e5c8566bfe29548fdf69764493a65178cc536d07e8a2f1dab6a8e1bd827cef12ffa6cdf2c90abad6240a4cbaae958c67cd5672428cacd2b3a4c163fe4956ff1d7ae62b1508aa92a7a656328c34f179a6665b55cace15391f8f443ed194ff8cc7e9f5655bfd43d1c2bcdfe703a7fbbca3fddb11698ec46cf1e30fdcb8367fa6a3d7b9ac52ff90c93ba46df317c9cb9819177e719585f8a7fd6c2c1d7f2362a3a8dd8a06af6bd74a09ff3528fa648096dff5d53629378cd3571a4db2dd17aeb76c061bbdee73581c4f6d90e443a0dd1))))))
(br 105
(br 139
(br 166
(pk 8 23 0x2889edebacd33f68a2a96f119adcd51b8920d546f88c9e66e49aab32b36b3546c674cd2cadd27769578309792618acda673d3e82583bd13c59a79aa4a12ae89f3e7ae4b348fdcc252b36559ae71f771da936597c5fbd6af57e3351acdc4a3eb4fae70a9ee24a6ea798643159ff48e76b6988c1ea797bce1947a159716f13d866ee91b04ce6a9966e5d7937db0ce62193c431f3f1da67eaf72e5d58e9326f6e1bd5c2521fc56084a56cd1537bdb3693ddb23094256bec4823cf2dac7725e9983387b3ab)
(pk 9 23 0x1a6453feb9cf8c8942d21a7461a4989ac37ed716accd67e9f888e665f5e27ee262f749b8d3af6679ed3a563609370bb15312f1c57fcae3c29573269ed0cee9b49e193bdbccd17e98939e1eb137117c2efc4f138fa7c489d7b415ee3f89f9a7ff68ef2f1be3d2355c19bdd68ef09713eb76f9c13d53ce5b679ac75e6596c2a8d5627aad8a77c5db199f9b5fe27c86c29bfc53a693c5bcc91795c6df5aa5642149d7547a15b7954bda3df8d5e27dd681a996bd70cb3b1c8dcf97466de8dcafdcac3c86da9f2eb37c4a372e7fe290a8e1aff1334acb7a6ac55f18a64aeb1a62bb62fff81a8dff8a134eb5cb974bd2a949e2b62bc37158aa666cc3c7a5b55954579be1c69f5f39ce877b19fc72ea7dce9d6b4c96e8ca1c7aff19adf1becf0abc55d5ea4fce7056ba7466d5e6ccfc5d9e2aaf59c2252bf836d3d0ff3f2f0736b2afb619f37e2bdff8d7667fc92032db8cdea303b89739adca6f8f4c99e6f039523255e54e8485d4f86ee7afd3a2f58ecd6d15eff91e9b9))
(br 143
(pk 8 24 0x79b739c315c69369a1cff7b39dff4d4fc7790f2f273828892b16daf0af3e6b8f40eae2d9df9ae642a6d0e6fb34563a8fdc886be73b10a9bbcc864e5a68e21b9d2632dc53e052fed00bdabe4717d08ecf6e12e9ff9a80ecd6311dc84773963bce3e2358d612ffcf984db5d5b4cf9ae63a9f43a399693199fe9f1969e934fbc9a9650a0934e688c9a99be2ef08c8e11bbd3c69aa66bc9fce45210d68ee59bb4636993e9345cb7bcef669af6d7395bf810f038ca42e5857fcef6cba421b9616ac9e37)
(br 115
(br 163
(pk 8 23 0x5ff133df6226a6327a8a2bb7eff9bc67c4be0dcecc3e73c5eb9f7189ee7da7ade2327f864880d3e11b1dc9e29f6d718ace5abc373f39cef117adc678eaf158a672f6357f6c7629a2bfe6f199ce99f6a31981456d350f43530cf150f6af2db4db42dbae3b34de05f6ef4226f324c466f58ff2caedbf372035193cef630ec250caf42dc8393bc2f8b4db44fb9f593eac2b2ca625d319c6efa51f6f631d9e5f0edcfe23309bfe76c153e7bdcaac3d2335)
(br 175
(pk 9 26 0x12c3bcd34d927b4502bc48e1320fd60368d992369639f594b666bb4999abebac566bb8a4b1cd2910ba446e11a25295246b891c72e317e75ed85d85da58f8d3e3bd7ce1988885d9fad87e9cdc717d4755b3e6a391dfb4ba57f1b1c8dc328e1320fd6456b5aed66cf14910457d20fd6a213ae22ec7c371cd1fc2ef9c0367b0f23a7c31e0e6b3049346ce4961af9f392e89fae1dafc180b22371e2639f88dc18ec22372b0fcf65e4d7bd69365b5ce48d829c75f20db535390295b9c2237d578836bc0a5e5ce7adf39a29b8c37ae21de7e8306f8571a6a266bb1f84e3e1f9b6a51f39470beb044f5d91cd71c5fda7b018bb4a2dc3b8ca58f89d613cde708e98f5c1b91de22725641cd45d1b8e51d44f90a52d35699368e332e9f34a130dcd9c89fff5e3176f58cf5db9d44aa2a9fc5319cfa2f8be55cd154fc3f8a8736d106f661f9ad9d6966d69a2f1c221b236e34f84c8f3538c971f174447f4a3adff)
(pk 9 24 0x7f91bf13fb951872f122339a3c5cb7feb20de2b27d9af3954d46436bf89738d822299bf9e1b0edf65e46e78faf0a7ac377ff578be5d036227fb92932f4c727ffc4fc0b3c563fdaca1589536d343a2a36d5e591f90c0b6baeb8e9452ae9ec16f17ad3c17f0a0dd749f9e326347cfe0369b8e8715bfea571d98afd46561cfff35c693bd0aedf8af08a18e2f7b55c6f913dec5251959fff59bfd5fb48dcd4389de1c5b4fc71e172def15e30ccc0e78bfc6172c66f78af1581dfcf18f9f868dd9b4c422e9c5752a61c6a4ff9677bc32f60fd6caf153e5ca232aa72e55ab0ca140f351de154fc5546bff27cbaeff11dfeb03b9713f4d679a258c414d87b5c266915bee154b4dc4a6e3e9fd97e26d13198e4ad6671c7e1c3f1beff0395714ef3c66a66adb891ca362bdef0dd96e33ce6077097774ffeb8e7971c73f43a6a073bdf6e5cf39b5ea4f7b8cba6d437b2758fc55618ab727121cb38594fff0c37f6e6b2d1ff91a633fff59e2277a8ee7)))
(pk 8 27 0x13f15bf0e89415ff39a8d814c44ae169a7769eceadd39039ac62840a8db85b7f12e90cf93b7bd1c42132eb85db397bd56167b97c5ef590bf82dcf01624d59ff7b4d452f7359ced599583b4fa151975e2623f19233d775b9cbacf145089dbdd96f78e49ed67ad753b9e4d4ad9a6f05ac4f7991fb9ce19eb0b73c712ca62e3059e2e452f73dcadaa6ab7ef724b8c4b3a05844ae592249e61e32167f60af98825efeb37e1cc9e490b51b7bb8dc34d7699ec6d73de765dab0f58891b4dc742eda1c7e298a59a8dbdea26f317c9d694badce70dde7c9cb9cba374988a4b5eb555c5c67798c8c5592b5846852b890addfb0963e81d698cc8c569af09e31b7383a236270956465e0714822463b17fbec7))))
(br 175
(br 63
(br 143
(pk 5 18 0xef699e285c715e2527abf1589d15ee1b85623788544a1da169adb76fb559b6e7)
(br 127
(pk 8 21 0x1d12c8dc79d7b8922110ec50c86c113bafc29636230174abf6af55cef4c8dbdeb28230be08da5317e2f0e88f9bd6b578167e46eae118ae25c8841605e902c8c27f8e8a2354b54ee3c5b110eeaf830aa18dc73b8f06f4a369325bdcc45f6382253950760ad94db706db5c491c843a196b9a914b5b018bce5b706c3b58f1eda47a4c538a47a39a78938c06dfe98c63a4dd10b706466b6ec452287c46222cf6a99ed3d7392aaa54a5945e9a8485242a2148dc5e17b18526631a5a54cd4745f9)
(br 137
(pk 7 27 0x1e3a6e416e2556f906c1d6ba951c95859993b3912b1764e1f98e51e5c734a1ff181b9a846f751eb60d90c4a951587f15bb224f28b10537122513898a8c6551cc50edde5d0ce98543ba511232cc6e31a5e973a4dee47)
(br 89
(pk 0 0 0x0)
(br 163
(pk 2 1 0x59453)
(br 167
(pk 5 19 0x1a6db65a3c4ce1bd68a3a368bf35b2dc91d15a3cec7504d8b8905bde721b90dbb753)
(br 139
(pk 4 11 0x226d98db7a955c6dc49cb743751)
(br 115
(pk 9 35 0x1eb16d4bace13e5bc43ba5a3a93c0aa54d464f5e2eaf9ca3c973b275f247af558de527d1660b3b55956aec3f2fdef27c332e7def20c893c83174fc3f0b11421141f889b3bc96d33243b054798e7582c029d9f8bbe259facb2e68acda51e680cc679cdef65a1d662a789b477ef3c71b156e09af45837ac22cd1df88bb1e1dd7e6dc983196c88e2fc3659b71b5152b578adaac411174fe366214f670bfbaa280d455f8dc2f88455c666e6f227279e737e1b2c726dfbc3f5d382567ac8bb2e8de36d5f5c44d50c3ba58f8966d91b0162fdace1d6305c935e83ea96ceb719d853da6dae25712b26a222bc575f8949e8fa89662571d2a4ccd52b16af70c3c7ec32db1de2216332e86e2a3b0ce758e4ebbdd1df1f4534cdb0196ffe10beba218db642331dcd431e6bfe9a86c7796cffa8facc6967d8ef156d019f898cf22099f9af3506c5fb8e8715ca8da4e3b1757d1f1593d2a6209f18c6e4a513bd684cd6d21311520d3678a139223374c9b22370b3a6aa29515a3615139c86e2265991c496cd3ff9)
(pk 6 21 0x1e2830743a9f1b7240af955a883a5646fdc4f78a7cd67c9daadef39f58f9f580dcbb100bf2a5da2368452b18998aadeb299f26314d2a4e2da8be52ca5876d8db1b837cd154fcef)))))))))
(br 56
(br 143
(pk 6 23 0x6986eb9b54530a67e9a8ebc446d2a93bc2bda60cf6fb1a76506f715df6627b55c975f9d91e12251dfce6daadbb)
(br 117
(pk 7 23 0xd9636fd73258bde2d3415147aac15f1f318b3aa59ed76988d9171b4e6c4a4fd216cecfc416eb587feee7099360384c44162ab6c725613af94d9ef978a8a3f68a93b1fb6876b6e71d40ef7855e2f727bbc19d2da469b1f8c9adee594788c4e31cf9333246b6ac64ecbeed10765d4d96f79de620731c5)
(br 87
(pk 8 31 0x6dcfdf2d311a9679a7d6ba9868f8c60c579eba2478e91b696318df3565d3e4e0f19747512bc5bf03616e4bd82671b6fcbbcd29b72413e33147cbee0aac13dab610f5982de2976e4f9f7088441bd2376ec6ec3f7b088df495fa8f7e0dcddb1271d79a66cf0c5e2551bee36f706ee43bce699de29bed561d31919ff0cfad0c6d8c58c6df94706cef119d8ddbd86e0dc367209a0c8d9e69472f9f2c45ef71dd8e55ac711c5358d32f7888a0fad5ed90599e15b19dff22bc77d12191f09cc5a7b205519d87795a8a3c363821bb69d9c9181b91e941)
(pk 8 34 0x15e4b724ba95316c8362f36e63518fc275b3bc1b7248922ec5e3aa2b3cad05ba250982bf9190ad6d625b8a36db1f32a22551925dbf31a60b5d965d15856f613f1c96072e8af15d879b6da64e5c61b9550636f0a2225e7aea116316d7cc2f8a5d9d8c67ced59436e36c45b01df2833262224bd538c4e72ae22992c5792875138a9a598dbf02c4a3fd70dc3fe3789891b2227a46e22588b19f0c6393af74663675eafc1269594afd2e72da1d1a49c8bb225eb3136cad0d44a863d8635b410ec7e45144ab9bd61d2306e413589c270fcef457c88b0a76076fcd6f73263098c6dd9a87276070dcd6630d9c1621d0e636962fb1c4d8be86a43eadbbd9662cf38f7522ec87d71f891de0e7226dde638c47e0d9de370b676627bd50372ba43a2f45e708de9626b128f657bb))))
(br 70
(pk 9 29 0xac648e620721a36950aca23af798a79b51bdc427afcd393075469429876d8579a7cc7a29148a6dd2854c6b129313855ed77ac3757f5603bc4fc7246b1c8701403ed83298be4505db5c568f906728d81d0f148eae222ed2368e93529f80e2a4d8cfacf5aac8cda69f189c46cb131c8275f015cc1894562fb55749d73e1d91b8d5c51f0ab1827056e279cd0d4869315e3f0a82c8e9f12d7e0e5ab068d875b82474a906be35e2a7079c5643da932e9b78d05d875ae26347d3c2582844293f13b5d6388d3c1b36d26c4f97189d14066d9742772231be910e15e532ae29def5b6e224703ed3e44cc596e70dd5fac7ab99ef73bd3c298f71b3ce3c525b7ecd7bfc81c8f7247e98e5e3d960766f884f3b0ad9ed36fc8672f1a551631de579b5454adfae7570ed63918b1c8ca60ed3ebf0af5d2945d22632611f4a76f127e90888dae5d44515462355df276d25d7d8dc112c71b6fcc94d41b9523da52a5d158cd14d3f947413c412932798ae611e3c75f6e736d57ca78897364371925aad751138955fb4d565d36ce4377388327bb)
(br 113
(pk 0 0 0x0)
(br 84
(br 139
(pk 3 5 0x1a7c5086e6b7acdb)
(br 146
(pk 4 14 0x459e8f325cb954c6cb7fcb6e719a2b34ef)
(pk 9 30 0x1ffab0ab2d9bf202cd457b5c1b21975ceafd26230edcef177a28af5e8362b1183336c7059271f09fe55c4789db8e45da7df31b16f8c8fa4d8becd7ab0edc9c6daffa78e3bff26f91282d5c49efb11afc279f20a07513246391d57e2e380d9e337fc479aabf139c8a9b4c48c5d67be57519b675598b8e0357effa2a1d446e6fd353bcc68722be5cfc7513e52c8fb5eda17125d7124cef5d3c48c1bb906c0bab08c88865d6ba7592c1b71cef118d88e2a8749ac8d89c663b0efdb446ccd8a45788df607719099368a91e3a7ccd496039de5302ac51b6303b5b329a9e2849fa44d4ed1527ae78ae8d75b72456b22be46e014c952bd9b6ce9a8a252baaf25d48c33d92a52c5512e6f3c2c91b3b9b6d952202be41566a25bbdb20a4d50cc6fb3b4711b2246f680daeff9250e6b1386e1b4126c5b6eb0f47c5e6325a4c6391f479a9b7678a52662f141990b677ca1d35a1db62a58c418a7dad957ff479364133115c8cdb3975b26de9375926e819a420e98a64bde5c6319271792c299b2072798f491bf13ef9704ae66b63c55212b15e212f6eaac2b61ef17bced9a8239eab58e5d13a6a4646c368700fa5c666f89a5896c46efa5)))
(pk 9 27 0x35d0a2d28db262978e8447e4c4a71a118c9c2715e0a19cb38d2bb892e6b9b78fc421939f3b3120c6e174e3990718c88ec9679cc23ef088dd967af363646c198da166bfe97649ee254d7e5286dabeac934f0c97535088286e1546c9763e91353be50dba5090b988a138971fd693528f6b9b6829eb7dca8b9a18d926f586ebba4d2f5b6bdcaf39e7294c6ab6b11508e8dddb5722dc5ff018ead378845adb20952a0c435fa5db341b95ea211d2e25960ea7ac7037227b93126370b108af58e096c93dc498b68ac14a50a68596e48b71f4502c89de476e2211b8c6624b0dc85a5b4146369f1044b6c68a477286e2bc16dae4bc5f63a4d6c706e02a13bd2a874f2a5ca424b6ddb5a55f90b731b3146bc883677ac76d23d134c6ced0412def4283d2339b894bb57e0de4c4a2b5593c7be735825efbb))))))
(br 182
(br 63
(pk 9 35 0x11e275cc7f1b14c8f412e6de251eb8ea215a18411bf0a4f4824fb2d8f412935113a3c0a16a5487b45e06e44648c31a0e98748dd2b9c0dd05ac8dbf94b3a34a0bbcd28f52b9cd63f20c5238fe0e68e0920a6aff8f4b2056b89cef73f2988212ea77ed5b2311fa48a6cb1d1b4792d661ebfe31d1aa6a2981846c606e8f7244d66211ac75b048749f5616e3cc62b14d2aa5a38b48b6c48ad6ff924bad7139cf28da441415bfa388f6dd6cdb836c60491aa49af291f147e47818de6de6c65921fa384d9163950c68f72bbca5ff0248e2311d3413b03d7f47b75b72262d758ea5a2754a280c8423a77613d668f3bc16167470dda6cf214dddcdff0c723397f12bec6f3b1ff8f13c4f8deecaa8aa92ac0cb647b191b55b799e95232544747494a122f0efac3f88b56d6ed2ce8d9dea525cc65d1587fa4821b8632bdeb1f948c64122a2110b2373573fc863f28f1113)
(br 77
(pk 8 25 0x18e3deedaeaf4c7e622725b76e73bc0e32558777443b5350ee4f943fa16d59a3615fbb03a3956d34403f2829b4db56090e9a51fd66ec31d3c887f8a2fdb45337b9c1dd910dcc37048881deb46d448ff64e90825c8951ffd69aed129d796c84b2e24962b7fc45ae5d43b711396098c9f4a1ec9fa5f69d39b1c25bbccf1bd6df99ac57847a984b4366489b29d30afa901b1b9234c441b0166ac602ee2ffb82560e9def78c9fc7edbca04b64bd9b1f81437316d05b4a95ad19518a27864061dbbcf429b90caca8d8f65b95135113dd682ccfbd34b5e2b1ed923e198e947be513c659ea53536b5b78a3f86ed2551e8fd79a9abf1152e98877b01fffecd302cfdff514392a59df677b5a8e72896459fbb41)
(pk 9 24 0x72e3111d51ef5d29fd3edb93ff2779f2377381477b6e3f470388f4f513f88845881c475589dc86e051f80a394f23014254babf03a543770a7cecfb7cb853e1346c372393f5c4f5d0ece4bad939e8c9e93e4c68abd0280a373f856c40ef7a547e2a91238d6bbd152af7935cf23a4e3c460dcaa8f4f91d14c4fe4fd2695d41065c14e81d1b0188c5feb028fd2a497198b5c82195ddd872520b47bfe52cd88a7d87d5b9f698c8a37017161cea62ce8e36a7bbc4d88a7cd6a27fda639a89f6391e43e918468f9aa1cab323544e46d92990e0a4abc4e1b1abf247adb675d552ef1f9fca38b6a2e76c876ef93d226df3b4bc194eb5cc639368eff9defe118189f0eab46dae05128bd63eec62112a56cef4d4636f6dc8edd8be6c9b112913644231e3a81cb7f6f911691382c96215ebdc25d77b7607453247a6a6ddd86e2723a2b5844933b778a5b25d259ca6d6db3a1d9e157aa7f30a645f9031decf0ee3d92ff91b21dbb6b5b4fce36553f35d22a91391cc995255e1b415f11c2792a6488dcbfb4815b314ab13ad8e75b167779567e1da112f5c9b3bd0e556b8fd89ac3fb4b6412ff8fcec5781dae6b9ab77ca7b)))
(br 189
(br 70
(br 87
(pk 8 26 0x106299a4ab838ad91790e8e239fed47cbaa095707fc4f8904060d8bd668f36d891e8736d3575334dd543c5e2989f65135f9a2e70a58772447c545b2459d3c50526e70d0a4c5aea543b65ef66b8d3a3b49bbc8f1eb9c4eab39f491d58fc52fb2a6cd6b89c2a9372e0db645ea22314cdb1d24f946bde2e5724ebc4143dd8acef93fc46e52a80c1b3bd26dd394d5a6c6316ec1a22721db1ce5739b657dc935d297d627434ba2f47cebdc2f721dd4dcea1ecf14bec44ef47dba6317a898fcb92237ac761d13)
(pk 9 32 0x3f0ec55d25d4f8741a15788d30ec5bac6258ea932e8dc3b36c647e2f4fb8cba3891c1a318df6524e5d89b43b6471632383446e12e95647196dd7ee73e5e3b43b7cd8e20ce906d2438f7acebdc6e0a88554aab85a1d36df26524865952564cb28dbf73e6f4419a91c1a117cb4deb55ce89fd3e2e7104c6c7cb26ad236e4dcedbca237a4d3e2f5975b2a5d90deeafd26dbbb0f1d31b34844695f0d5898d91b41228ea3dbf0959d415eaac87bb22b4fc9759aed3f0c76412504a418db341dc6f4acc64c34d5b6725d79c9d70ca3b472ad3fee59939a7d63c5eb06cff2a80d66dd5893b4390d3523a74460d6ed8c69f15291dba0d9652590c5e9306b7763b9c47e97caf5ce2336c8f414eacc6e4999a65e5727d98c25a2cd6ca75f247528747e2317899f21af39738cb5d262be09c480c6522913b11fd66d23319e39a3957fca43a3dced7018ca6b8dfe4f9623189c5d0af8b8c3734f5d5fa3e23316de90e90edd835ee1d17d8e0ef0dcec7b1e7246cd9e56fc862b0ae92291b76390d27fdcd39611623c4ece4d787535631f2c5d784e1bae84611dd83674f13c488ca6adb4105))
(br 113
(pk 0 0 0x0)
(br 84
(br 115
(pk 8 22 0x1c93cc7e22327c73b6adae43952e778b93e6289f964fb1912f4de23b453e25d7cb973768b1e472abffb290e25eef673e5ae4147ce5ffb2427ed6cadb046293696027d64bf3599c6aa295b22a3c525533ea5756ce5b6bb66b94464736cc9fb22a3de237d1c47d9464ad8a496ff09d1e1b3762cc55ebfe47139e28a3b7fb7e23a2b2423add98472c8a22f9626caa8366406db445c6b1fc4e0b11779cf1fb1d4e25b2c6cb7942713ae23dbea96c8df26cd7db673ee1dae8ab6028dcfb06d961d910a9890b1893eb7c2263a88ca8754b6497f2ef06543bbdaedd86e63397c9b6ab03)
(pk 8 30 0x36cc6669fe6df14758ecf13856423717b36cf8a31cb1b65e77b9fe49b1badb145325f6ea6f79fe238f16ca43a2daea747797bfe0e964c91e1be79f2291d9c9df0e1591e45965b72e2f11de844972a0df940d1b7771b31a3df670465e488c871191cc62fcec8345f910eff3bc65150f88d676ca36f7b972a8742ab69d1d40ad727b2cdae4ba2e8dc5f26325e232292a93c5edb052640c8f10bbc779d8b68e190311b2c4e6335cd5046ea1f583602a44de4b6bbfea35621f6be43a649536cc56598c4db3eac87babedb6213136c8c06510d91b2f2ad362f3fc1b01a6a31e3ccf0948fd67acc91b11258cb7ce7c508f1225a2bfc063a98c7f8aa08ba499da74da757cb9d63bd6efa5))
(pk 9 28 0x631b659edc127e9498ec7a32e134868b66938f1b32528b6874cd2ab6308a79a70e37dfe21dd9063712b6c29d5c279a85a7893d5701bde6b668f4377d8edaa0d3bd35da456cf299a3db6db5c29a9de7acca2894d63f387761bb1b5b019b2c98c58daa02aeb2dc2f7359eee61946dd598c9ee14a895571f8276dfd9ad353b1b7cade4510f29d7bd7ce36c1b3a26adb138cb9349b74406e53a49e70c76daa2196ccebd0616a75ca72429a9582a8e2db68ca1d145c5963f5115bdc748d8453c563275eb990afb70476a2aba6ae706a4d3a721db1c1be7e84db3368857a6cf1c79bbb34c35ad08ec62957f78fb22a536f484edeb92d69155c3bd2de692399bbb15a8bde55236db32335f0db2423b2c76318f579bc7a1b9dea26dfb29376473fe5447519a8a26da106a1ab6876c6729a852dacb66834b2a6af67532c15110a3f89639bd9a1d49f442b7f66d0ef93c49e3bb4b01d433a4f31abf41b827078e219337b49b2d213cadb5c3419dbec470e93ad638b2d9a3b3de541))))
(br 113
(pk 0 0 0x0)
(br 84
(br 196
(br 152
(pk 8 27 0x2946dab076dbbab9765aa5b21d4abc6deea63413c4bcfe20c7c6c17ffcc72ea85b2411d815b46579f48fa07dd4e8ba16155b157a7dee5cf7b4d4a38be91d39a3507cd74ef5cb9bedf26355b6b7e8d5cba3d539e2916c634134c7b6502896db16c3a41da8d44de49cc1caa3954b65cb82ca9aaebd6e9f3b48375156537f5122478c6db55815ac114147d8e12cc6b6d216a75b26d9bc0ee749b3daefb35aac53ca7c9bbe2fb3652231dcb9080d96788cf2b6455dbb671536317866a4a94b0c9488e0eef1b6945b6cb5463159de0723af575ef15cc9d231c78823afb6e8bc6db5877526a68d5bf0179714ac727)
(br 190
(pk 6 28 0x18539f764755b940ecbf14eb0f0e8b2cbf93e75c156adcaf22c8dcd61c5e2cf6b8b3f27caf26b549d9a6940767a08b24ef79bbf5c5349bed94f9bd67232b61db6c6db76bae5cde29)
(br 160
(pk 8 25 0xb1545d72e2e853aba63c8fbd58e448e6cf29653979c37ceeeca9271778c4bd717c9a0ed6930f481c5e476bdae6dddb8c5d11f4c6c85d80ed7a362fe0952c938ebc8c48fda6922e08bcd3bb05368aa6457c2816a33a0cba5ca931917a7792498760a224f71d8e4388a2882e523ad95407c2a134a75f3f8876208450f8b95b5ba2f2380fecd781dcb9be3cdbca69fb2ca46c5a47efc5e4301d1c7883b65522f23b6d134bec6407c913ec708f39a75c4e2bc84542dc7af48ed95f6c2aa4576fcba4b46a648a4b2b9dca151b8821c4b7e3c4e52550dcb6636ca1db754a888314414b08bf8bc8ff2348a4f16f8f718c622961dc5549a7ec5e156ca7694312380d7a5b46dfc6f83149bb1ba4c5e550a8ed4beb)
(br 166
(pk 9 31 0x78af40ef65039ca7c76c280ff6371cede5ea5aaf11b4a998fbacb6bc7853563586edb36fad5bc882e5ca6548e49b60b3973b64c75158e7f6eb683e78d77bcf78dca4d95793ded7a5ac2b55967af4b01def72ed6ece06fb2ae8dd25afab271c66e78dbe381ca6b636534e5e7a878f4a9af40eb796ab5d4456d9dcbc6a1bd7a54d0e3d72e2db3eb3d966a75641511bf1a814c6e7ba99a2f3f6e70abc0a6da3cc85ed5dd55435bef414a9f3528a9bec9e636b9c8a9a161e2fa371cfbf48826fb1105a73cdd17d412f26f81e350ae8f38eb6d944bd2e13599e82478380ae585db14321d358ed1e7f01f6817d634975fd3ac37153b9bd6056ba74594379313caf71c1b959a4d5db6242564cb2f791e9efe31dabc2c5b1fd3c079d02b5d89a5093adac1ea79bebf126c5b5b636efe3fa5b5cd5da1b973a9165880f3a826946c9442129651bd8fbb)
(pk 8 25 0x28eec5e6b528ec7dbc52f3d7b0ed76476e8c88eaa7d839be8f1f2e37f312ab5d3a2bd1f47607a255c874b37df6dd5ea3daecab56396b0975667c7a89f28e3a074717f3581caad901d05cfca6793df2557d9ac8e3b52faca20747bec3746d0eb1c3ae520a77df14ba36f8955bb15b6c2cbd78c92e87690a9f33906bf3ec52af8d54db54832da1d37b3c2a6352837d6fe1bad8f9a9376574794b97)))))
(br 152
(pk 6 26 0x3e51f488fa4c9f331992b6f79bc52cf1de067cdd407299a75d266923f28bc5bab1de7f233e47414f4d2987b5dc94ad64798ec7089adb627)
(br 151
(pk 6 19 0x236558476a37eb02d3fe45788da4df321a637757f8f9f5849eb6b0bca66302f76192da5966371c3e5)
(pk 9 29 0x119c339cd783d21699afb2e7571b139ce3722fadb73d66ca6b118acd3ff764511aae3c1b823a58a2948c891764a5a24f359fdb77acec7f7dbc794420d2db972ab34dba452b31398d5747bedca3b07064c503d2b551e051943766b5cbae5090e811d25b2eaae46cd34bfcd6096ec3b638110d6f2db659a12d10ea3dfff93ecbc2162bd61d038cbfffcac75d4f5d114ca511093d65ed90b13a5b628c37239cb325753f974b646708568308f3bfa4c4e23aeb8c8a840a5bee3914e6118f87a67308e1e3897f5b24926d63fbfc5b8dac7dd80a7768ff891cc92a8a7a5b22304874d62f08ec7051ff6cc5e5322888db20931d2815ae21270dcfb14d1e0d5147f4884743600754cf5f6dd9f6b7a5520ed6c9fca9f7f06c2a4b47d5cc56252489df6e17180e7611930b42c11fdeb9ca65e903b8c85ceb989dae432f22b62698d8446e23c2a23d2e51fe4c07b45e237e28e11f73a18f3f8bfe4157cb348f4f15e2b236765d54b64d2c68f86e6947728bc460a1093d1b7f499920372506cd6bb17954463bf583d3491257d91c429ee30a9e242cd1db149d8eef))))
(br 127
(pk 8 26 0x1ca54eec85ff06e4386e4b5b46a29915850b33688635b66a8d5c5be5c9add60eba93dfff21ca4de7605aca697ffec3f948687b7a5e96d9a6f6993ac60b34ca445a92113b93fe965ed14380a646de53d55c42333512eef38d88d6931f9ca9e322925c7a9a9350521ef61f87ef6879566eecd623ed12b85f61af77c96ba36449ec0a9a9bb63289d98a95267d98f483bcb2d93ccbddbbcddcbb1527e4b2ce58e930eb0a9a91cf5e8d9de876943e2439bc9695679aca9ff8f4aad94b6baa891b3262db34c5d70bad1be46ac6a225b5f143d05988dc8d5b243cdbaeaaa02da9d48b6d97970846e0d06fa6a2552cbc4a4639a896dd98d4abaca91)
(br 137
(pk 5 15 0x11dec1bf6470aa111f845669bc6369aa4d3a528149ee13b359caae1d)
(br 115
(pk 8 27 0x1c768a2b4fb8cc46dc982dba453f3d894936f377683b6de68db32973dd9bb7f1fd3c6d86843eb2ebfecd49bc443cbce03bc476d6731b2cdeafd9a3da7a4e8807afdff0dc96708ab6a38c6f58cd28dbab01432b1057a386445b2b6d096242286ac82ec0a971772c6dc99e2195b64715d3e38a4f6885eb270db25c14ee36729f785214c4562746c46f0b9ada0386bd6dd8650edb157156cdc46df28dc219f1c49766a94ba7b0ddb77e139c2373c77e7df38ba169aa789ef1cb83)
(pk 8 29 0x4fdd91c38f2bc444dbd9668af558c669938d37fdc8880c3707fbb5b13ddef5956c6fb4d44afe6d8a5314a9e77b59d56473da7dae27390dcf46dc995fac4eeead457a2dcabecc6f58344a9a81b4a2bd26d7139b6de6cf099a6d71a7a0c579ecc44e2570a4c7afb2172f394ada253b1bf3daf5a66b4fc54d4459add49b5c4e43b6cdffadce1ba88e83d8ebfb75b272af272d895e965117ad44e4590d49b84db6ecac25d3d2edc2220b7db9c4e2bc4a7d9da54253d39509bbd922fac4eeec843427eed56b9908af7d8f5c21d1dd14991cdbdc405834c64e93cc727508f5fdf6afdc293310e9eb6d89cf64aa38edca0e313e92bc6a513f7e6ecaf1fe0cba1d8e8e59f4b9cee44e6b0ab84e5629336f2c3925c8932b663605)))))))))))
(br 171
(br 117
(br 146
(br 161
(pk 5 18 0x1cbc45c4565f268cc4e5d6b9adb398bf42afcd9aa223)
(br 119
(pk 8 26 0xa92ae786028ae3b6e651a2bb51a6834c3c4d01aa5beeff4dbbfa19511489f5a2685d37a6b591876fb0688fc45f66c39efb467918250eb66dc135ac7667f446da876eb6c359907c5eb982459d1abf37fdb3b5caa429bcc6cf439fa4ed3330ac23272eb5466f47ce541b64a0ee1e36bed72ca6f89a2965985f99be5572ed6789ae34a967b57a351b27a8c5415422f5fcac02321535fb815f13589b7537c8c1508cd6be4dda4419a278a73378a6a33d797d00a14a25722430b5e58db5d236e62f91824df1ff6b6bbdf8f111af91234cfad76df544ba2229a8f5a2e9e4789fd7ea4a22337d54633330ba61b)
(pk 9 37 0x6cee456dbafed12fe69828f975ae6f9893cd6a309bb4df3e65cdbc0d5ae1c5ace18bccf3aa8c2a31d24633df6632c118e615d7f312a60a3ed737dee5d5193cd68654a3c0e61cd2d9b400fe6626f7f5e25a66a7ed3f894853049acbb37b9acc66fa3e5825d32213c8e4bba67899e1b668be67fe1e89e07f4599993422814d2335a36936969c68333d08b78675f9a7f4843a0767d10de0f81c8aa485852aaaef17ba364492fba934a89dbfda8afb0a8f2ff98d963a96c062f69836fd090087e605aff8a4c65a473eb7d0b4b2a752a8fda337bdc9e27619958053c158d00a698c7565a8dee5d870f74d43d1bf4c487dad203048c665a65b46b6c1c4fe60f8ea937b974a9b5c5662cd23ba4f319be2f36db769358d34627c6c5713bdcfeb982c5eda614d337f40e3c91424b6031886da68d0d)))
(br 174
(br 155
(pk 7 21 0x187db2d9c954097e819ad8765afb5c4e0488b5bdc5f623f9adee2747d0f1a2f9f28d0489deec63fe5a684e46ae4fc8d8e4f790c73bf25cded7b936c49a46a5f8d388db1a99e45264d6ebf68c2ab9d23f8e43bb5a4731b3c5bf4393527db3c40c92d705fda8db96598c1ff9138adee5710f4c4a82cd6d36e2fe5b01a8c9e2e2edb689dee67)
(br 163
(pk 8 21 0x1db00ccf4d0226999854602da76595ea8cc27a4b99e7e2cf5da980748d3d3df1b5c9ac9a339fd59c493967ee99ec431e793accedfb499033b1bb68d4d0e91368d355f3cce332b3a8c3aefce892a27261af4b29d4ad8e1340b827f6d6946b4c063f13b7e2f2cab37b9ac037a841273cce6580b860f9ba33af8674f39008073cbf1a0167a11f9c7d30440d8e0146f6ccf1fd19bbdff1)
(pk 9 27 0x4def9b8f6c05440910fdb24be4b9accfc870921f5bc031da6f7c85dd19698d6514d1bf027ed3cf3b638fba4d17b86b60e68f3e749b27813e2f76fd3ac577053a26fbeb372a3263580c7edf8e7747f3301128e50ebe62324d215451b78859e2960ffb631d1b2f82d9db4dbf16e3fdf1358a360233c7008aeed8ccaa5b1969b8dc92cefb8c9ad33be765b058c9536f8c60c85513fe93b6724fcb1353662ed95319631897cda1d3f8c81d47c169d2253c7605646d620b49a75b880eed619879f8cb934ade4acae631c9ff2c73ae2cb5857ee4477dca36df9fc4ee327fe8443a8319695f0b4d7b4bcb71058cc7ef7bddc62b1380cc6e0b5cda27723b426fdc6f7138e242093fc063413c05adc107cbe35924eff4f18d46d0e04bf496445f58c561253654f136e4b3b31f1854fbfacfa874681846dfa7687593e6d315dfe359fe84f19d00692e335ed089f86b4398fc49678a5488c7ba35bfc56fe1bfe22f2bebfeb66d4e90a3d1951216e92c4a83319fe4e0c91277bfee67)))
(br 97
(br 119
(br 204
(pk 6 15 0x69fed4954c214d6cbedd679353214d9e42955c73186c75e667e975ae3378a691bff26abc89df73f18dfa6d9fdee3343bfe79)
(pk 9 37 0x21c94162beb3f89baff0ac3a6cb6be42fe60b42ac317ea4dadb77c89659467fd065b2f80a6a489e766bb2faaa2fbbe99a970575c4d27135ac71cff36d8db5be12c957336c1a276b9257aab9124d4d8bd539e43eabc6f0d8ccf11af5f4126424af889860b13b2d523ab7d76d36d7198cfe9e20ae0b5d1349c5f1da4bfc970ead65565b5c669b193c92a5b112a934bc8bffb353c74c43ffcfc3f725abd7a22d68ec8412595df4d552df4977ea7467dc2fba6326bb4c24953f26bdf0af74326f8fc3615e32542fae9344bf135a6a44fd0d823fa0e06f8c953f1acbad692e9df726de24dcab5ddb2493456f7175acf7a917ddf5c60dbbed68cd8c6de98aa936e82d3a7eefa644aaf89e5bcf13909b64b9adeed31fbfc7b92c4ed5ee5c5edb9f6ff2692bb54642edbbf01f47678a5d362deabcdb678cda6330e78906f72c93d46f7b8ddf5d02531c7f16b5df2da6c9a870af354aaa4ff1385d15c61f8bfc6536333825d0d89e1aef8f161b82cb6d8ac15ae8ed373a2ea541b6d15aa489e292bed70496bd7d2f27f225aeda61aa4cfffa3475498ba560bc0fa7fc5c4cfa5b4d88a11afdc2b8cb0a7baa89dafa775))
(pk 9 29 0x71806ca913c7b5ff0edf8888ebb4da1a1fe97e95c220b7e8241bc90fcda461c3f7f815a749a7e0f9129aed06d7527bf5ae632ef7c0d819ac1dbc46d9676bfcd3df215db01a6c661d21c25fbb5db0e81cfcdc9e2f9b2cc69d6b924562784f31cae8f2db2cc6fd3b05a3bd224fbc4f5d222e99adb358d0df07769d99012fd833c36bb2ea35df4d5db0d90eda6df7977c064d6bb2c929bff83a4b875abf2cb2c890b4578bc1ae09b6fd12bfe9d24b5c4d564ba168aff19317d7a758753a336901aca6a7511be22a09eba299253af7eb38edbeb5af83bff2cb953f058ecba224b9fe3a9ac0677e6bee469c8b3e2f7bf5ee71ae8108d5d6b3aa5c6df4c748bcec101235869d12875fc6e8b6eda0d3ac4e9ae7896a9f5ba2e2ba175b62d0af6bc5dd23ff04d3aebe1fe0d24b7c4ff2113336958ba16157ba1))
(br 90
(br 209
(pk 8 30 0xdacf258ae2b46948db339855235b5c84067601c394b7dca5ab619cccbca546b6d1597901bde6a23fdfd259b3c89418ce9a9796fa2b0abe44a4308643f48e434ba1deba345986a1296837dcfc0e635e92c5e6f18e9521546ff128af159087406332ea8be5db77c1a77e6da4071dc3af93a251997d1afd069b6c43593c061518edb894c5f2df98d3a728dfd7b908fcdfed3233c649cc973c34698852613f5d4878d7fa3580e7667318c72c6d3f5e43ff6bf367a0c84db9506399548ccbe032f23cb3da65d36c9721d21b)
(pk 8 31 0xbadb69d675f6e23311a152d6593d36d3176547103609e3386df495da0ebcd6db31bf4f5e870752d65b7171b5cde4f3394633b7165b5c66639d1587fb6c678d0ce570929ad301da6647f90d6cdf4640c7fed35f2c23dc50e1db5b237182c848633824469dbd22bcdb5191b1b2c030db6cd49e6996c33cd46d7eb4cce1b0ce462bc8fa7a3dac33cd9d8840d825fa9d1d9c32d9fe4b118cdadc843d72ffc87619f4c3b9a9742a00dff6bbf34db4cef4be50e7f9ca5cdc476f9519750e06a5cfff709adb46a6c66268367632c4dae376ce32343a6cf70d359f8ffe911b742a3ef48af04bfc86f917a742faded6e22d9f9a79619fdcc433a783673df))
(br 172
(pk 6 14 0xedb475e46ff9bebdc340d5b236175e257c8ebe6a2bb5489ec51bae6b80f7cef8377e6bacdfe1d46708b187)
(br 184
(pk 6 24 0x1b41acf6e855ff4990b4c0df9175fddb47bbed23beba62764b89a3b7cbbedb36699e48f037189a0df734998be7fb919)
(br 83
(pk 8 25 0x18cda0b4914a6a93395f220da88a6390d791e23d6751b19d8e7e4ed94d442ba48f7f4a9b4768d6226888493501a4c92150eaa544128f3f98f7cb346b34479db1bfc2309aff952fa9d0e9751ea26d093e5fc860308cc809e423268a6f937c3aa2095180836ef854ffa617f4b2d8792eda5b39018cffc4df70be767fd74063333c36d34d41d6bd260b47a542a11f1bdc532189bf284032e989ca8d3a1a3977dc61d3f90b68f231b8c866affcd892f725c65369aa5485c667)
(pk 8 29 0x17d3d33935ad8d4aa4685b970d7756b66a5d5099ec2b34a86b6cf9ebe82faaa61cf47d661572ed6f89ca3c88bffa32c63896a3dacc21a33cc28f5f7ca54ba497180bf34abc4b4e5fa521d98c04e4beb4df29a8078ea419c1acf25935f2c6033619d664abf66a9b1ea3df2a904b4ccc27b6caac42ffef7c6d833afa332f2a2fd6eb1a6d527ef7cc4c20677c465f134e51afb30c2a44720663a45534b1ffc0be8d47d794d599139718bed66ec780c6db5ab31348df20347cd4e398d0693392fba495ef8d6f1c08954d3334f55effad82c919fadb1af7ef887566f92eb4e9b5a8f4abfe5f6ea8cc23080ccd36433486989e4d2620902d697c98d082ce44d8d31358bc084adb25d66298344d18f34531190ab98f23d39517fe8c03a67ffbeff))))))))
(br 105
(br 139
(br 152
(pk 8 27 0x49853766e5caa2930a0daf1af3c55ed88f3a6b37d06d572ecb6798e35f52ed91045af8fb5a0310654b5e41b7cc75e9fd7c551123719b432d7bd9363fd70d56bd74c2234d38e71d86835b089ee4c106beb7c3fa96bfbe0e3df116b999dc5533c2d46b5488bdca3b8bd1c22114da22146a8b5e17d5d4facc067e54efc78991f8483f9f194ea34ce0ee4577483c99e30f203239731284a6decd530acccc3f2af53df3d79f5cabad69dd9e933920dfd1b6d15e2ee58ae8faa40ea4a8dae8ae35ceb6a189a3fef83f5d0319c731a6d35cf86b73be87e9d23ed7aa39e309e5d8fbdfb8c2118bc6526ecd74f62ea7d97c671eb85f32be8295ddf83b999beba2bb4d99f56606179fd66b9a8c0e7711b91ce7846a433e218efbef86547fd)
(br 166
(br 134
(pk 7 22 0xd61e87d751ada4927cba5f469248d8be207ff52624959ad12bf51a614cbad8336f46ff658c6b2957935d2a91b9e46c532fc48b366dd6c3c4af576aed1585be39916cccf1eda684fdaf161484892f9749f2245293d22524b5d9aef3c37185acf18a67bb9f98a4bef2feb1dc4910cf93db707d746477f149b69b5ff2d234db9ae48acc30f5acff4535e7dfe924b6cf3bb9)
(br 206
(pk 7 26 0x135eeb1237f545717de24d4906f969aaa9317af490ef63dec48cd7a7c315cf7cb4941b989155e3f886c492575e27b3563e1f55d74c48515bb6bd378cdad4d8ca1de2d5499254b4db86ed5611853b1f137d643bdac85f57d266b3d8f5ee8dda358ba7ea36798a6d540dd651af16b59e49199edaacb4abae2eb9)
(pk 9 28 0x3f31a6d9e1253c5f8d30af6d24699cc4dbae6561e87c1d7f367b57dcd512634490d6c6d790f852a96d26ba0e2757b0cba4936217932f72bb12236fd06afcdeecf548ae374d0928db5e6b2aa2b5e7c5f27cbe49459d47d8503e8693358e230bf9883fcd85215f64fafa6187499d78ca389bcd699134fd367e6b6ba47c374f918c2e5ca633075e6574c4371fa6d87a296d9f7a277d6872f2c3cac4d191761ded642facb0f1d486f71f9acbd9f2aed390ce2fc6b2d0c918c4a60c19291b34df3b8ea5f46a6c10354db921d884a3f8db5c8d7f09749c91297d1b4f210ce4f6b234e18c4a60a366b1d4849ed3b708e6746bf0cfe5f219f1528b3edb9be2335892aaf3f908951f614d7169794687c7cc928a4d6ddad1189ff865fda1f8bec339306b1cee7f4e912cf0b44a4f918beadb5d968f91f6b08f0a614abbedaf3532da4ac84354b92e4e7371db39651f6b4c62fad89269fb874688c9f6f8e4a92bb6925bcd9ddca97adb38c72c5f9ddfa5e51ac2a6f2e58e436dda4ee256d11bd80d4830ff4afa439927a03e9967a37e3e691e8b89cbb7f0a19230c3064f65a2331c33fa4d5df1)))
(br 162
(pk 8 25 0x5d149fb9ab87e7a8acf0bdf63dd36b4b2965664911a5d4996daa2b3f3baea6dd37ebdc92b36b6f41be7e092d97cc6777b98452e59ed659b680efbef9dd14797fcbed69ae7c256d58e594927bb59dd9ed6964bf3a3fe7ccc2bd1e90a3cb5deff9a38bfb3934ace7cca9b6e8faa6ae1fc386e439f32353f0fb5a4f9ad4b4cfbb3b5c3f6127d3ad76334cf23dcfd6c3f8a7daa5468bff3f35f35a6d8747cd6490f3669306fae1e5df7b8fd5718efffe659a1d1f24a353a39f4be6bd5454d3b8fbe3985ad65aa917e7d136b10871d5343e77397b)
(pk 9 26 0xacfcab95795ad0acc80f8b48407f2d76cbe8d5cbb3479df8bfff19c9ed52c8cb731be2055e5afdc8f9a79dd639bf5946987dad324496574f106ecf7346269bf3f614577193e4959469794e8af682fc67159774decfb3ef69bc56bd11b98b3ecb1b62a48a48b362b46dcbaa419f680c525b76f48e78c24f8bd9cabad7d326d59c54c3dffa69ff69a20af681f7f27dac9e3fae8e636622ef19a75cfc6fffe3dd1394f46713575af2610dc9adc68d8c7236bc93c6fdf1744f8ebdf2ab3c9224b591d66e4f6d519f716cda67aa9c33790a6a6d321c514aa4454dff8f25cf34d309690dd2637c391cee33eb1eb499930f7b1775d4614d9bedbeb3c8d59a3eb48bcbd9f0dc525d1b7cb446456916a0c657253a8db353e17b172deb8d0a577c4bdfb11a64333efcd3752e411f4dcf7ff49d3f4baed8fd3a0923993f73cee1bb5ce56d4519599dcb744cf5533))))
(br 119
(br 152
(pk 7 26 0x2abd9851c1265ae33019c69a3d918f61b54b3d261e4ab3e5b11bc28b6aaed93488fe7711a3e0fa0daacb3c51d87b7e0b2db6b8cd63326af833fd12c9a33fde376c128d11a0de27b4faa5969d27bb84a8e552fa5b3b20c0deba364d97d22114d2396d8c3b1c71b7bf70cc2f99a696defdf37d2b)
(br 103
(pk 7 26 0x7b4d16525069d129bf5f1650ffed31911124ae2497cf44946c878922b8b4dfbda37c47be30447a6b3df885885d53c5bf77c5f489bf9f3f8f4227e38b5416bc93edfb8cf68d8947302fdc3a987bd958e37b0ae75a64fceb5cc8c196b27524891377e7b69bfe57123f59e21d524d56b71a7d447e1b)
(br 75
(pk 8 28 0x7fa393e42e349b4de3a4563fc53fe22f69d28889d805d11135e335d749453a371f86c1b8ff4567bee88362f158cc8501b4c240848b1a29e8450ea35f406219b698853f22ffc57061e3a48e0b227f1e50e75ed315bfeaa11dfc5c55c7be111f935dfed8251ba0c25224b3aff71e2d72f911374bb66b2396dff6980ddff584a3597d0e9f24a8b4911f912d320cadee3c91cc8beb29f187aedfb8dee9a2f215db199842513586dd41c501836a924b4c4b38f4df99fe8d01b777d6a84b359fe0db0c6517a3e35913f858a28bb7b1877a696af06fbe08b090a8e23b8cf68f9245e295e9fd065d32128ebd64febd02d1766191dbebbfebfd)
(br 161
(pk 0 0 0x0)
(br 166
(pk 9 31 0x175faba330cfd63bc98cff1a9c5593083630f899e967e7cbaa4f597c1b54becf1322b6f86ffaf55e30b609f999eb228dfbe26f9bd75d692c09a90e6456b72ebe823592ece9ae478f8becf21e78aa82d21974ee6f8c8aedc4fe1cc848e8d4e857f585c48524f459137f476371ad8d8ee8da2b58ae2e8ddaa0c36b59548aef141abf21b54ed3a5cd095f95858c313495a4f0d1a6324d06feeda362b4ecd952f59846624aa8cbd883f5b4aca175549d1b9ecfc5f26c9a7ff88fdef6a909e246d7dae8f89a371f91f8d1dae91b495e461a3611f49254e927068d8c313b1b2521e0d1f5d1aded7a47f7121594690c2fb1b1362865cbe1445836333d846b9b1f8128dc381215f35551f12d1cfd1dcae6523641f250be2498f5aaaea1db8a74570957cfd9f2151f210b3579ad6509625fda220c6b3b2e8d61661eb2fad368f908ffb6279160cfd66b55e9d71b22929653d914fdebd206c7e8fa349e9f11bd2697e92b0a935d5e84a7ec6ddb54b4c191b9d2ca2ffac6ed789e831747ef3eaa493851af54769d61e9ff7)
(pk 7 18 0x28c361977353728a6127c628498af7b8d344d2ce78d482cfe2aa331675432f64522fee980db193446d3fcca3175adf98dc6928c54d21552332aa39ad1677e6d9dbafb46aa4ba4d199ecee619b))))))
(br 115
(br 152
(pk 8 28 0x7e10b52611917e54d7d3f6bc0e8ecf198a66f31bb646e0d1f3f822d7b3ddc37d1b3db8db44aed8ca60b5e2cefcce47e2986c6118fdf1dcdbd48a4c66f80c5c4be25039bddf5149a0c66cf3d0f4dd3fd70ccee791ba3354a4dddae4df6c1e52d1c23998ffe87771cdf3f95359998ee65bf128fd52da551851c56158fdecb69a177f4d73d278fc2b9f0adec3b6bf19543d5f4d772da5b23)
(br 103
(pk 7 23 0x1e2df8e3b0cbc97dbf21b0c2d2107c427e2142d1c6f9e2ffffcf82fb7f3e8ee45f837bcff9c955a632b32b08947419c3159c8df26af5ad14a75ae60b31615fef60e64a30dbf931c37fc4beb3d61b10df2ef93c56df5b88e20d9ca0c593fd0c6c77ceffcacc4a7fc627a8c252b23)
(br 96
(pk 9 26 0x32deb089590b7ee317ff4cb7f2e8584245652f4563b14bfe7e06edfcf8ed365543a2b8d265d3fe983b3f6af14bfcd73b77a7fd180b1b9fe7f6fd1b2cb9a35e0dd659d62a6bd37b755776dff4eb5711891d5625be8a5a67fb3cbd669f97cd303b981b91212f8fd3f8af456bb7e43bfcbf3e4f9f8be595af9630cac2c0be347064cb3b7ad7a57e56e30b2ea758179aa32313e1f41b5c0e0b46c9b1faea4c61a4f8c3fe1d7c6fe2ec55ffe8bdb3eff5eb0ca6bcf43f2302d737fef99a46cfd1892bd1db711b227fb3c6515bf4b06d46186be30ae95c46236c36fe0c54c5a43fac5d328eddb3b727e207e168ed76b562406e33608c4b7d6fda630f2de25fb6e75e3122b8ca93419e2398cc0b2b3def115c653fd8e7efc96c9714522bc2b7f9570d846932392ddb668ada6d77bfd66aa6d0e7fb4dc62ba75a0c7eb1cecba718ae3725)
(br 75
(pk 9 30 0x5a79fc85262bd1f1e82dc63fb357e388aaf8da2b55ae27bd8be0db5cc4f6425e4bbe22ea7cbee33b37ecd2fceb108367ff593ac76b36dd2632b8e7ffd0c63b158c960d7ecd23518765f2127b5d638c85a339b8ce375e237e9e73251bf9321310dc25e322cf87e7fae8ffeb13cffcd24ef461aa9e25d25d8e1d91896930db7d00677ae35eb1cca0dd0c71d3d650ff3b7acf65d1138ecc1b2112c4476375cc2c0dbf41ba7c6eae1589a9ebd5ccb05c4a6c7fdf1fa96174295f4d0af9f7e6630180714edbae34d8cc4b3186c3b3f0ad3c1fd5cc967eb1e315eb5546c3fa304a4631b7c7e1ee69fdeb0c6f58dd3d1b58e072226f7fec2b8259db2d86bed31ff5f25316fc851b1657f3f44a2b9fa76428dbd6623747cdd3f0efbe117b3be6197de34722b3cb6d5797d01b7ed30462fc1e1e6536e3a3ea2ff836871fbbfdb)
(pk 8 26 0x355fe4298c53119dcdf6fccf12a12ccc9548e333c6284661e591b9324e6cfd62f5a1cf611dc31d8df7db34965e4868d8edaa9312a0c56be4ffac5917c4a3882caef593c6e598b2bface9f3e98238873194b2bc4892b9e39e46e4c5f3b0872bac496c8965aae4349b0cea15e758764a3c4d52bb0d06557cdae85790c4a84cb7b106179478dafb545dcb76c6561e66d987323632eb8ba4a7717e4c5f49b13d8df2e9dd0e14b1dfad522596594ec176d7d7989ec2d195abd7a3ed092918844a036bd225f62bb26a29d4ff7bc8af41a7c76a91b989ecab8972c12c990a361be14fc0fd75085951e36328adfc881b239fd9a2310f439778ddf)))))
(br 146
(pk 0 0 0x0)
(br 143
(pk 9 28 0x617fd97e2f70ea36287e431ba6cf10ddeed5499c9c947ef9546123bf36990a1d4386e9b4b06e5927bbe77c748574ef9fe72f677c0ebdd668a2f17e54cdebdef86fa670d9e3fef701953efacc4a70caabd37b3dc70dcfcff2b0fce54463aea2931a1cdfa28dc5938744a2750f8a6a318e796c26ed3f36ae6f3985c65d89a3d8721f0a1ee533f7e6e42ae9a7e631e8f25fbfc8a4ded89a3fcb06e0607c238ec59b2a8f77fc8b453585391e5db4d8e72c7a5525e991777e407a87b41fef86e3f929ba46429ad3c81c2be3bb622f7dba1b908eb5caa121168b3c8ba61f128a21e8e8c6bce9b74de1543b153445678eac9840326b675b2ea43cd37f944afe29beffa5918764d00dba9f1d3f0ac2bffa7f684a612daf46e3fc5e629af0481d3ef7b928dff2fa8e18e8f90a6f41914fcfeff8f61c2533c9a9d17e7b049bdffee9bcb4d3269af10f7ca29983aea6298564b698febcbddd4c6714c85b1917e2b97d1f0cbf81c5e4d1c6f93ff7476b8fe7a93678ccc68376c4735)
(br 102
(pk 5 14 0x27c1f46fc91be349b2c924f058ecba6b15ac7)
(br 104
(pk 5 18 0x1d7ca146def358853c1b05a0c2dbe912834fbec56f7965515ee5a72dfbf5df15dc67f)
(br 152
(pk 7 24 0x7464df47cee5f7189ab23d9ebb68df9678abae46ccc06097e4fc8d9dc36cb2d8111527e112154475af074f51a8eedb3fe4f9d708d8cd6832361b5f431cb7df049c7fa0951d521d4e90c1661b6b2cb62b7f)
(br 157
(pk 3 6 0x1eb989eda6327f)
(br 103
(pk 8 37 0x3c413c3f3ab71386c32f83e1f8ebc75b343b4cacaaf11e75fca4e7dc64937e1159a0d9e3256f78a62bb8dc8c33c8447ed337c896fa9d6c2bdee3249cb7eef9089472586868d21e4987e442c8ad67cc5258bc9a6f14984aa0319698c707d733fcbe9d68d2abd9e253e7c4e579499adc60b7f37e044afe53ada6436fc1f9f0ae4a0b71a4cd63983621b2d4983e252785a2b249cb8ddf7bd1a0b41c6c2b7bdaa8d279f2c492e335bbf3a65adf8ff5f05a341b27cad878e23211f92e4efce8b2d6f7ffc430717fefce5df469241677f8d26f62682f31492cf668bcc72d97d2a9b39980cb3322fa7ed3194cf4b43b7e19722fbc629f9167fe15bda4c7b0b7bc3922d3f117c4d9f8d824791d13c9f472f9c9ec921714371b2d3e425df3af498368d05bde7a23)
(pk 8 26 0x1fe229d8e85d3bbd9f2921657494d6446ee5a25678c30b35e1f13424179bd23789feb37213a449a8e2521b3c162b7f0af71c6c157945fe9b19b5ffe4d67d1418f23f518cd3687157b63a89a563209288ebfe7f039af46f4d08159d80cc69d7fdc6df92f0a629f2e9fc359c94254935ab8a88f15d7f22595ff07628bda627fec6b92bdeffa69655eb7e26979f13ed8c5e07e34ba117723166ba0ebda7dff08cbcad091a0c91858ae70c921d719fc52f159b9392ae21592b5e0c7223331a2b4c644af7bff1bb1c32d631dd7ef1519969e44a7f0d85607b63bfe21e9a419fc561677232ca2959bc431fe51b3fc2898e45af06d3ddf)))))))))))
(br 99
(br 133
(br 166
(pk 9 32 0xee4a9eed755189506091ca7e367dcebe5ae4920c6e6eebb47c4f12d531d2f48c073b76c691533975da7b27c6b53a39db36336933eea71df3278dc756ed1f6bb1198e3f8963a558a27cba376ce951c855fc25b98ba9bcf0553ed51e8ad7a75274ce1d27f683ae94eb47dabf22f88cec1bc53db7cddfb9b5bb7bc05675af47c163747accf9e489eb38ae0816f622cda1b549bd71d88d899e0b3672ae9f3e8f772280ebd1e87b664fdd867770c78d853ee313347874c8371520ff6dd43834ddaa8cc6259b790523754b93b71584addc6c772fab3196d51a746731bd0cd7af6693dc6e760dd6df2148e8a9bec4b4be8cd1f599556f27f8cb6f1e1c955477ab38a7e4e98bdee48378321a3d2a0f8c84a4f7f1948d85857aa314bb07cffbb04a9f2dceeb9462cbf9d8bbdb2483ab1f902a37338b6153fa4c1f2182dbb6b98c3b83d20abe48fdb86edc5c105ed18bde9681bb6083b368adf492f7255656d16d747e6b949fed50167519a6e1c05a1e54b6931db1197b4d)
(pk 9 31 0x152582a7e1f9ebfe3f1534d6e8eaf41b9bf3f6ec541d45e08566fdec3e0eac74b07a1e8ee983a7fc707b3ad771d06b1c1b9de7801bdb8e2f8a644d25bfc2bb58e4b1e49a69bd84bd75527cc9af0a975c13fe9231638a98bcba5b5989d571fa7c96151d2309e16377db4d10fc4bb30717a7e4d1198dca55198740632ee07c7b9d0399c778d81dab83bcadd9ecee8f199541d0f8caa23d978c8f667038496386e0f8764e156ed1b1fe7503fb8f635d3d3e5f0a9fe46c40ab93101dac9bb4dbf6c338c7687eb70e129ff69da772efca6c34e6c74268a4751e7e71c2423ea5ad2bb14984aadb934c734d8c358e824f227caec5e630abd2a8f7b9fc67775991416c43f3d89d15670e0dc46a37019fcfcb6b34a8a8e47eff1b49a633b8be2a7cff4b06e75e8d83e2cbb4aab1239dfa543daac52cf924b15fc83f7f075ed0e7facdf23d21d2c3f1b82ba4beba1a4f9c80e01bdeb9af1b1384a72be46df264e0865cbb82fdae3751a3cb22b2ea88ec5c4cfaf96fc4ad54aa3eb334aa8cb82db83e7e1b))
(br 119
(pk 9 24 0x3d726153d6379d62bdab120aa14ee49b5cf7067bd7101dae41ceab88ee83618f68ca36d7bae60b30c2b4b44e8575c5b6c6419710dbeb8388707a49d66182dd3b89ae49910dcba0f92c9d1520deebf3ddb5eb068549c3b90adb471ec43da4771d4b4baf71ebda474690aafe89dc0bedb4f047b1ecff833fe7771c7f8b749ae7b04911ee4524074d40cec4eee23abde6b0dc9d224b2768b693ab641e9230e0ce854a69e1f96c7b3b7b5a488457477ff813b7704833fdb6d3228bad6da27225c69d01db73ff73686cff8193c6db6889935c0b7b9a8be3d9fa7da5ae5d7887fc135e6b1b7ee31ee23ff6e35e646b36c125f8453c2dedff871d6dffd2f7bddb55f9ed3ae24d336cc2e24ea06c8fb7214d6967bcbc81afa05b5caaf7fc5d6b01b8c66325f1ffa69aa7412da2a06c19dd6d499123b6e04818656fd71b)
(br 84
(br 146
(pk 1 0 0x63)
(br 158
(pk 5 13 0x4188c8fbb8eec4773203ffc8303f6cd646dfc566d1b8247a9d)
(br 121
(pk 8 31 0xdf456b89c373b8348a0d199dda58c22ed6786ed9c1f2e9dd1b0aa96aa4889d342c87db49a8d8cc5277614ab2a1ba81f50bb54916ab82e36fc4e158704f5904a3ac6490dcaa27aebb6a941910a87f6351b5cf57d03b360e868bdb5061513f972a9656abc9bbd599be2908bb86d473ec350fa3314ac9551b1593baa833bb8c4f2ab60358c8e6d8eadd37459768758a0d25ae6429ddb7148f287e3b7ecf8f136ba3341bb6cf11cdb1b9e31b1592bc6d726f7ee48a33097fc0aa6bc496c290aa2ff9e2e4c642ee1dfe3b8bf1dcfeda72cf055a63644773c98d45db1c9588e7a1599824f1d79a93617636b3468ac88bc123d7fc4e8a648a45cf7fc66325b03)
(pk 8 37 0x96057a3d8e15058c71fd63856368f91b3b89ad8e4fbbbfa3e31dc171c2ac3359117819e959232c7272ca49158ee02d74c39b679352c7f23a75f89dcd6b3129248a0fa31dabc56151788f766a9a48c19f623d734c981603a3ce8076ec9e2305a3e44d6836bb8dc10ab553a336246c8d854851db5c8b6cb1c863ec8c6c6e69056776bfe2ae4f9e88d9ee38f2ffe96d259c90a2f14dfe106771734bae2447a6baaa8a4c796dd26b02a63218ec856d41b5d474cd9639ddbb19954d7147fffc46034ea6b461181fb63913f638071b49b3c43fb1e748960e0fb6937db4e86935e522b69dc7f2b31b5c4e1bbb6dd8480d118ba237890c063a8ce7c791915b8272e36fc2ada9d7f37467353bb5c4eeda8c371d))))
(pk 9 31 0x392a90686db8f56388cc60f9ff4a898798bc4b6393f27a8cecd26458e67350ba6e82d1a9511897b67f51a157331bb64e6afd667746a4c63bd6499e8d7a7894fe8621a96b543ddc4ef483746cd6326da8de2daa96abd62b45057b65e4f6e5c7222ebec37279c9b69a98c767f1e49a322734e9bddff7ac1cf585e4bebf8db8d86399963b5ef5a1bdc0bed80e7f9311b4dff1eeed3a3fa88549a32771f8eafe3d03af4ec17ada69ab745fbfe6336d46429b72fa6db75abda63fcd46d8abc07337adff1fcc73ffb45b0d18db73d08834ea4fd2869d470fc6218fa5e2da44d31f1574c5e26a392c627a78cd41922ee215be23bfbfff26dcc6b1c4544ee6b0692afe35e9e06e7e46e7cc628e36f5f8a4c633b0ffde259b6c4d676c34464d5fc8dbe76994957ca6a69f1249f3b4466fb3c2d3e53e6669018bcdb068ad3f639ecfe6b723d4e89a8ff4a36a2df9be4b51834e476f4b6cd67f1ebd60e1b1b7e41b41a75260711b8e3b58e1226a7de23f12b8effb4db49ecf14d3a72a23d7f816c8a1a39b636fb60751824461b8e89b0ea18ac1d23e5))))
(br 93
(br 137
(pk 6 22 0x22ffaae0d7f12bf4129aa34273054366c926b72412335f377eedd06c4e62d74ebc546ed90cdb)
(br 133
(br 119
(pk 8 21 0x1176b8c92f73f9ee071db696c8915af17636268fd9a3336ffda637368fd367f1128bb80c3b8ad30dc1b89cbf3d00ddf1f86c22da64038ed1b1e917fdca32d35513f1b2557d058f5c6d36913b6869ee8d86ffa1386ed61746fae1f8035d556fdfa5971b492e5f4da7c4ed7196d358ab6ad9165c572e291fa7cbadfb8c4bbb91b15236aa46f4cda1b2afdf0f5625b8b4d1b28f7c1bae46c449a645934c7e8a0d11d70f8641bfdf1)
(pk 9 37 0x3762f51e0f858ccdeedb8cd6e412272480ed3ddc3d2dd3ffb751e3c34d1d9853fd6455c1c9c3f55d87be391d9e8c26647c2ed2ec3f3fdbca3db07e9a3a21cf0fbebd06e2718e85da5d9e87ede43f6c4fe25462837b7d5751224ff39efb8c2af71ca1c664d4da3d1776b63924e79da13cb64901bb6cb398a275d479319c6762186fbb7b3b8ff9ffa2332a66f5e83e3fbfd2a8f0af295894aa55cdd98eed83e1646e4a8f096540eb92d9be28b61ba69bbf747d06478ab2c926edecee6315910e487bb322ea370d869a3c6e3c89d664fda4d319dd2a2b0d2e64f054f6cf1e5363f0383fca6f2e60b1d1fe1233195db2ab8c92771106836275d0346f77c12ed92e3cb5a37f1276c34ee27b1b2c0e1d0a8c836b3e277c561b9ceb8f6da6d0ad5cddb92a84e64da452a6d9f1df6df14fb108a29be6c078f1ec2a3254c4470f69d7b767a396d0d36929ff491ef766bb6ff8fc638376bc793be9a550aa883e093fd2a77c13e227192eb5ceedd9788f25cb2db80c95e26ddd924c315e7b2746e06b760d4dd87dc60ee984436833685addac4bdce53c36ec3378747eed8343993f6b760b0198cd69d7bf2456d7376bb1b0541b45fd))
(br 145
(pk 5 16 0x1c3179531e82fbe32a969c8ae27ed1923ccde2afc4add)
(br 119
(br 102
(pk 7 23 0xc92ffa22110720d8c4bc3b3c226b2901f0f3784674fd0918e57d6e508dce819afbe4b124ec7f06cf8166b190f40d3e69ce8ecde0972b6c326b4fcd42203ed3b8acfedba362d8680d4b5a615358ea4f3f0fca3df05845243acab5a9f72ae8ef8dcdb0559eb39c3b0f02ff36149fd68374ba28ecd6ff)
(br 109
(pk 8 27 0x11b12e25e364536a211dd86e2b5cd34459e092db2c56618352b3a3185a283b9117bfe46c2315340f7319ebed69adff8507a44cc063f5749bffe99ff2e644fc3f25c3623677376fd2297268acb63f45320356c4b9c98d8fc564acfaa4373591190183621fc13c4bafd0f9fa167f52e9826f0a8aedfa7d2a7890f1e8360f8adc10dc940d0a8c2e5996ba4f358970f89707704880e665b094f14bae6a90d9fa8761e2506c67a608c38dfd631803a2f17ac57be359eb01fc5c14fd4fa8a5ea2ef688d9954b3c7e332ab7ee3268ad5fa55df2db7735)
(pk 9 32 0x27cc645ac964be5822134b44d3a9060e12afa36dbe22bbde05efc2fbe2cb150ff6e5d56c6b6fc6bcee2f76c25b7038cc9a5b1597e6a7fcbe8f49c6d9b7c4c6dbb7ecb13b5c2b2a25a6a77268adbb4546cb695e3228db0549f68ac4b37c447e8a6315da6278d9b74515cc676ff3d66d8fc6b0fe2f881c8b96776e2d70d288f427dc5bb3762a3a9be2b05326f8c6c4df592b356bb2cc7df097b1215725eb171016b5e5914d5b88758dfe84332ebf32e6afc32db5a75b8b762b13c68c2987b6da6c615cdb0734f8c23fa5897e8cd15a63fe247fedc3d0336f289771c16eda0dfbdf007dc76824ee631656c6df2ac4b5dc620daddbfd77cec5945f0b35fac6e6d08b456cefa74db1bb8d06afc1bf122b6ba5492b23a9b4f449df8ae51db9b5eb8d9b7fd0ab2f82135f1833b8542d669e31b3fddf6e2e0a8a352add8ed3c20dfa441f7289deb1bae93eafd353b9df0dbc4db718344427fd2249abbfef6fc9578e59fa25ebf0b57a5944a431178b7e8f9b7b8877c123eba4184e3f4fbc514cf7f80eefad8c64406fc597ae76b2dd8ac77c9ad33b4abc447d61527cb2a6af12ec68ea2544d15296f1b59db8bd7e22fa5def15c4f1b27e9)))
(pk 9 27 0xb9f7c22667facc2cb2944acf79a46d0670d3c72e4bd60b2f8bf4d464476abf3b72a6f1f86cf60fca6e1a1c77a2cd2566c638e7fe8f3d6771db765d3d8bf47910f143ab95351699740d7b3d05466e3836dd89c56e0b8ce4223d3b5f1060d97c6f916f08cdb6c3d2d83bedb7b6cd46bb78adc1138ae5d16cecddb90f6bf1bded45fe41bf844ffda0f8cb0a031fb4d3506fc4fe3365b824a97c56e44ef59763602d0aa7b176d965d39128ecf7fa76c61947b64d4d5ec7b8315d3e5f1e8434fb0cbe39df8862bc9ecd4fbb69aa8ac8db9d93917d7b4ed8ed9a838f945e2d77ad89c13d7062a3dbfffa21dc63a9fed3319cf8bd6cb15b5cbb1b38e2ca9e7b517fefe91df393dd11f95496daf100b4b8ca2befce8cb74760c1abf129dd35e5061edefa6a123d8dd77c0df6cec9c2d1dd893caffc4e3088abfe9a9c315cc37047ed38d9c9ba36eae5525889c97d1e8da7c1bae3defc7bdd84e817df3de68c7198ce65822bda49fbb57eea619d99531b7bfc937aaedd06bf867eb33444a98cc6ee5070df83cd895ddb5ddb219357b0a81b21994ed854ba729b4faccff0613b1d21b81b3124d86b92349106c37da7fa75ca098d)))))
(br 75
(br 119
(br 133
(pk 7 27 0x3f5e25b4d6589412550a8cd3603197b91488ff7b24b8c3d83a78074b678882574076ecfc0903e9809039deb914349f13847767f71b5e741db8dad76d34fe54a8a38cd366ef4c47cb36819a67bbfb18758a69d705a9fdf14597df6951abf418c93c09225609e895444fe32ff8ac7eda1b)
(pk 9 25 0xe304edb4d4270d85f81889ef0a9124ba4ed36854f6d747cc31b895c1214da09f693e2addeb3abf31837f7178b2a377109096af7ea8b6e06a273db943708ad91c96d6702768133a06c591b8fc9a9aa6c8efd6b906fd2f2df52a637acf69a91d8606f075f9b7def70713a0e16760df4726a0faf5a295c4e197f766ef6eabb2884893c1215db2f60f698d96fdef8e18b6719da0faa371d3e09da6b17147ddb30ce3a5ae0bf596494307f96c6e7677e2855aa23eec1e9d9106e03d5c1b4d5969d6bc9c7fa3be761b96d0feb3c4771a6e80e16f586ef63f72ddf0a9121cd05d9edbf0ec6e06f712a4b12c1b3fc0687591f8399ef5e59bbb892e6ec2c8df11785fdf5d7f1c6a5afe2dc689dda8e8365a8d5f9580d86e276d42ecebcf60e4f83d3b837f83b07fd0a8fd0706d178ce19abc47daf58f4d7bf5b8af40e595065d65857be2515e91b70b8928ec8eefbfb49acfba2b5113a8dabc4b978ffc176c92433af7285a9e0dc074f704c31ac252a8a04958944f83106d6be9abb66d924dd8af6b5da53e75))
(br 121
(br 109
(pk 5 19 0x45035386031d588cd3a3cbfe153917c6e3bf2bc6113d16e37698cbaf7)
(br 115
(pk 8 29 0x5f01b2cc6c3195db6b9744ea255f8eff95c7f422cd9d62ae37d309f7ee33f476ff6292915df4f08d8dc8bc4ba956b9cb7e2a1117f34f6d761b8c62ae3a8b8dbf7fda6568f8e5f654ddb511ea3caab3128869a7e134896cfd2add4063c387615c6d713b7e8fb6c4d0ce2b4cc9a6ff9e48732d13cc7ff3f5459a4534a3a669a58767a78b90ad15c4a3cfdfe3bec61da3e3697671bd8f4797eb7e25199a88dcf86e62f17fc7e321b)
(pk 9 29 0x1c9ec5b0375e42bc6c9e0abfbe3fc7e4e3271cd535aaf09cff5f47f9e41fc78185b1f9543a5f855ba334db3c6406d3ff9c61e40c367189dc8957213c391e9e2f915123c7472370e4c66d790fcea2aa3cc46687cf6983acc81a9a138df5fff946967fd0e063743f73df678eaa30dd3a77d0d477e2fa12137fe8f15cbe62ff8a4690c8dcafb8375183f8ae4663c83665a4e7f9eed0b68d8944d8d16c3aa68dc8b4c7b72031353c4e31fd34d9e321b1350e3d7fb6c4f117ebbe2fc6f2c06e8d22593db6dff04bdc063227135fe9abc466cb5df45631fba627d19ec7e3377d96eb9e314dddaf76b8ad7bdf5147b97148f496550f86a22b1b9ffa6699579b3fc067b317ba88f4ab750aa8875a7ff4abc40dc1ab8d2b14c45ef75ea8c15ab92caa6d3d6ea3d3465b173ccb5ff2536ca2ff9e4f70c35d45645d9cedef848c33a26a2998ca3535e5)))
(br 95
(pk 5 19 0x20e6db5ee621bbc51b02dec4609dd9fe0d13b5cdb4ebb6e5)
(br 115
(br 137
(pk 8 32 0x157aae8f1e9fe4e55239bea343b4d8d364d23eb665ae8233fc9f71038470654fab38a4d63671928ff3b647e2112fbf46e76045457c1b69954647efd23f2dff1e8ae072186e762b3863acf85a4f37d7fd351fb5416e31291c2a594e1b761692dbf27b90e472babed52ca0b229f93c3b4317f8ce34d144e48f8bf81fd1c8986273b646397f9d8ff76f4c2a1dc188e2d1148f8c7f959a61b11d3f2d2366db1)
(br 163
(pk 6 28 0x1358c65268fda7df42ecc28fa4b19e3b2d6ea0cecb05575e95336c4a77f69884fefbf8bf1fc66cb628f2f5a8ddb)
(br 97
(pk 8 27 0xbe7f88b753053e8f16c96ff1933c369a8a3cd22be1381e0c06cb15822b6df54b5df4d5a6fd21994073f3b3fe2a77c2c9e0779a786d76e3836fd3fc2d7fd96155f6982dc87efd31a0c3b22ffb4ccc71f8b86456d06c7926bf47ed30af6c2f9352232c2836fd00ffeed9db4c2a70db605856df415ffa3dc8b2960db11078f319c80ffaed8dabe4bb4dae73ff15857833b1b844bee31fb5cefe9a6a0ddfefd19bb7bb0d67f101b3c644ecb06dbeb8d152a3f0b63ddf2182bfac4621bb4c2bcffac0edc9acfe2d39b1c99a0dc77acff278addf7f)
(pk 8 30 0x38ccb40b5c9c67a8e78d9bd6038dc7faa621fd8e4ca279cedca25627a5d3ac0bafdfcebc1bc1a8cdb76c16b2d159351cbfc7e8f9478c5f8f2dd2a8c99691354f4ddfd473be6503f4d5151e5632bf7beddfb01dff4b17ccd32c19b706d463ca2b4c64aa221bf6c836d86ff186e0df0dd86ed838fd855d4191edb158caebcece3095e30dcefbe4f1f854e19b66fd15cbd683da0033f6b9b5ffdf25c793187f0bb7ad14db4d4fffeb2c9632833b0ca6a3f0d94497225eb3d958473f724f0a9390e320db7d074d5a6a230d068b3603e68fc1ba1bb60ddcb55c636b7c7e21edc06cd1156e1763298d062b8bf4aee4e39af7c0b3b51c45fe3f1eb5f2d659d96538c5a15279c6e19c7bb1cefc573e0645a7603386cb494dae306c374fb1))))
(br 151
(pk 0 0 0x0)
(br 137
(pk 6 27 0x17496cb5ca0c5e2369a6a153fccb53c631772d78b5986624d78f762efb81a373fe7f95b74f1251dbf8d666d74ea8ddb)
(br 163
(pk 6 23 0x268949e70d06cd178bf5e8d37f45ef876c60772d613af02d8672ee8b6371fccdeb0af2732d2b3bf5f9ba7f0e9c3194572fb8e337ac373184a8ddb)
(br 133
(pk 9 34 0x3f8fed6355fcfc1feee1f5ee3fd650188db3c7a6bddcd8cc392787df7f46c3a557be98f1ddb1088ee2925aee302caa2272d71fb75c6497b4f8bc8bdb0ff7b27274945e4347f2a888fe3a563b714242d9afbea255c0c96a36e9a7365b14b8917985570aa57bef766a8a8dbe5519bb602da945727f2d91be493b66251da8caa7e308342f69c5258a4b3dd76d9a032a9528a0d8d5463a21f4d452aed89d36bd068a5ba556ec67753beff91f157af725a8d3401a2b6fdf4f914ec9ed3219e84de9aea8da8ffdf9b8cbe03308cdbaed838f110dc877be17a8b76289cdd3b03954241f8741c3b4f4e92abe8acf1493c53612eab90dd5f3b5d5522515a883b3a49157816a3acc756ab0a2b4e8a91b4ea68e7dc4d091e911c8fc9b2fbc488f406070abd1e3369bff9e049e4253ee6957e389cf1767ccfe3f1493a0705fd5f6e9a01d36884e126ec8d5ad14acde3577208e255915a29c9ac573b23f7edf10ee7dc074b3c49f8f1fe984e3b27a7c86727a1e93c139eff0d829e0d7b9bb72e489d1b37e1622e31dbded124728e628a9f35ecb278f42fe361dfb98cc88db3cbc8f413b436fd)
(pk 7 22 0x37279ac5f8476fce80c3f5483bd7b4da4f4d1c9e19652166a55e0cc7df46c473326c8abf08f22a233074b01ddf279c7fbfd38e333ec1d0603d99fe2bdb8d3729ab2c9e23839fe6d836dcf4f12f)))))))))
(br 137
(pk 9 30 0x9b4f9547f36f96b971a2b4dee3fa1836169af32de089ce0b2d1ba8ddb1cbd8ff1a3d198c98bf5743372cb5a62976dabd4616acc4e111c92eff9de6c1b6ce3b6753f1b91e061fdc859342cafa3ed5e8d26acc4e1ff6cc85d83d732d6ba362a0cacb596d767acc9a16bb6442be21ace3722db08fc8b325c9a3d7e9dc7b7f225f05a54068a557cb7e8fbc5c62743036c74887cb45e034526996e9b5cdb95c9227719adee3298bf42d418cbb633518e815eaf12acc5746cc3a44e2f1954612a8fc552f79a9ae626ef8acce4ec08a7fca34be8a323f4d4d60b788ce74235fd2a4d78a7b7d516a9868a2b82cf66972d72bfed9244e27b135bdc4f3b06edb2327c971931b4d3a8a7f89ef6272489f1ae3311edb626f6cd632d37bf4c67fa7a35db72a24b044653917aa496e346e6cec16af5cc4e2531b8ea376e6a092348defbb)
(br 81
(br 95
(pk 8 29 0x6d91b1652fd067cd9e6792906372f40dc66ec9a2ae099cddb71da1ec9a23339967e9f2fb3c1b950a52a6ec1dfa660decc3311b5dfa0d888fdbb659853e9b0ce2731a6dbb2e8976be5a7d9ee19b454bf351edb44603eecddbb9bb15f104fb41a7b3c4760bf4b8c8fc2af7fdedeb119b8a253e138dcf1cb06e2a089f92e9ff70478912c1e6a670aedf266b60a916ab2dbf17a889cd77b2eb0f4fb8cce3306ca246236679506bc476b37e9b69e06b6b9197353ff94166b31)
(br 119
(br 103
(pk 7 21 0x1eb77c8a46c7fb795c44d8df7d6c22db055af194d52ece3168f7710fc3604d1218322d4720bb0d274da1deef1418547e4d2490fb3048e17e55db0c13bb371e302d2fd651bef10d1bb6fea8761bbf83861a4b3c441b224be4af892a8bb4bb0b5bf20c6e9a8fc56753c4569ab76850dbae2a21690a323b359cde8bb23)
(pk 9 30 0x6bc6c7be0a54ffa7c1b4b194d446d3c0ddf497ee06ef78787b8326ddc7b2fc8dbe6d76fc2b8dcdfcfa3e234b84bbda6a4e194fb34e19d7a362547dacecf61496df5ae9213c0de0bd9743777f8c4b8f5acf6250e333fda6a216a1761ffb96deb258dcdb2e9244e27f18becf9869a8a8520daf5df5f0f4460d3bb0a0936c568a0d9ec65be93f352f819a69f23ec3c2d30c2a6d8247bdf4cb3c1b13a6c9a889744e153f6be59ae66911290a096ec7ecb47d44c31185fcd493e23bbc4cbcb46f0726a6536c9829afb9ee8bb32f95b70958db2d36c8bfe589c291dee9632df1088491bf71ebbe3bb785bb88399b8a68fdae031b87bb2dcba24635e7292a78063b92de2e585d8de469764285a973b2549a12e9e44875b0a1e9f8ddbf4d45747caa5f0a92456033a88dbd8bac6030384454f15f1858d8dc7aa2371153924545bb30c5e596bd31b6e2f2a81c34667c6ec4b3e464af189b636dc06d3039fe3f193b32c0e1b25d855e29e2b19692a962b5e8c8f4abcf9127c8cf172b4d2a761d8185df586c5893207438cd37ff17ad333ee69bfd2e038f4651793dad08f890a7886a3876f771a7d1bef9576ec8e85d93c2f42855ee27f18f4e3b1232718b40f357f))
(br 133
(br 158
(pk 4 13 0x10fa0e3f396a89f6be5756b9dcc63223)
(br 157
(pk 0 0 0x0)
(br 103
(pk 9 26 0x2a451b7922ba896a319bdcbc90ab618fc4845bf2186fb7074f431f3c22126e2ff13cb61d4d2f5114bedb75ea8d0e4b1e824975d59e0ea697c9c27939e415e3a5b3fe366dd1b3221d44fc9a3cbec5ea342ec9655678cd2ec64447a7da151bdd855e1d866b516fc27113f46c3a5543e816910ea1cd63c9344edfcd83b9ee328c43dff1b90e66325e848385f866371e819572afbb0ddaaa32cfbee5726b26b544a2bc5c45a2161760dc7416f19c676f71e5f2269e83b1b3761297633a646ca31d0dcfecd04bfe6b6fc891e1bfc060dd360335b8c12f7679574c790765d8c958bd6f8bc9a30d577b72aed3c7bb9a3359d576fe0326f4c891e544d60fdcffc4d1e85aff03bdf1e90afb2aefc22474ff698492c726629a64a9fa29663d5533fec1d66b4c7eb6291e40c13d4d22819fe1e8b67e4df912a7e271e4393f8b7a3dee52c725b09134b672d30a66d47b70d)
(pk 8 36 0x10acd27aaec6517e54db7039ddf62f679544f23723263158763277d6675ec28ca872f8ae2bdb88752b2b15e3717914f7be7dedcaa17e6618d163ea392a8a470b2fbfb3d46770ea125997cb62bc65d7419dfe319248e83ad781cff10c59a79db918f762de4f5b7019c3658ead5e2fc386769e4bca1906e3a3d03f04074b1c94f128a87e1a0348e2518e3351519dd3d0615119d79862b192fb5dabc9209039101d22cd1f8cd0aa35e9ddff2ef27fa176b12efb578c81c9661c6c7bf9))))
(pk 9 34 0xe7bf57457d9b4880c8525d96fd319356d1d4b88239ada47329b5fe23eb3a5d865b1283063f7f9225df7caf37b6e57e9e2f1df4ba6a2f6dcaa3222567fc9a154d48c2220c372f259456e36fc7e9a93f6b97fdaecb0198cee5d4f89dfbf209e27a3ae66f06eff83d8b36bd1f9feb983b442ded06f217bb21e6d030a9b434fa9a8a78fcde3a4b9fee18b63ff7631768e7f959c466f1d53c5f80f97ef85b6991c75bb3d9fe0753f692d646d16c54d18fa2fc77be31bfcaa56fe7736849259e6d8c9570ecd794728168acc7bb30fbe77c2d6d55d0c4bbefc9f443abb36a0db707135ddfb8c62f47d1d049df6f7acdbf2fe6d6df120adecaaf116b398c751c3725d1953ef715c2b62f138c4e377e855625c93bd19361b872862b965da05be6c493cb122bef8763628cb129ff24a1b6562f8fda625721a1530b30c52ab8ef8ea1c8ee5c52a930c6e2fd73053dfa23c954b68fadb8a63ec63ae62985bdf3f31763f1192e551e5844f7f8249632cf3b89f35129d81d497953967854ba03eec65c66b08e6ad37cbfa360eacf0a9adfc462746dbb0ece42a0b2207da1121e7186c1efc98c6e2da6a0db5e395fc467cb0ffcef93fd627beff422232533))))
(br 133
(br 103
(pk 9 24 0x761d71c1b8c312f1b23677f3992a2a055ace23f39e90ecded5ee1894fbeed53be3a5e76e9760c10d9bf4755c65c62d089667fefaae3c9d83625759e36452397c4a6a9106f4fa46fdcef85ad787edfbd9df43093e8b7bee0a369767fdd837268541b116af1292e27d25f81d220d8e63647516ab9476e4d183bef8f2d5704bbc9fe0d9bdbb3d12a13d98578b5ca6bc2befc8bb7b97ee31657f05f8b4b2eec6f668fd5713836a23d46fbe431fe72032a8897dc6b313e97241ce318a361f8dceffbc95273d9db541d8eb7e3f705468d8ca8a38f6070a917bb49710fc7b2ca3d4a8e92b1b704d6156a9fc346f34a39dfa2eda5da8c4707376e38d954647f128ecf66193514158d91043ce5c62be361a6ecf41bf12ae46ddb0d3c7be05bdf1d4bb1bf82551cbfa88f464bc950ffdfb0ddb4bb111e92a7623af88e4a4bb4334cf215887bf1ed7104586277b8acd785b1b1ffb3152cc36e3f9)
(pk 9 37 0x46725f5105bdc851b8e4162b9762eb86d2e4894ef87befe92c8f24d831b71eb4b545fbfb781cee20fbfbb0f5547b12955462d0e6cc4a391b89af6f70e9248914e5ac4e3f992558844d2e7c44d910e8f67e6959469e9e08ff14aa328e1eda6dfa2acc6fae77da632d75aad3453178e924b8c23ae32273bee50c43b4c7aa23f317f129342d6b9ec926b139af7f80b1c33be374547d7f1935887d8a7a3da2eb8376e233438cedc747f1fe2b924914942d518e41d5f8e5fe773b01dff239c88d9af735a0ff412b0e3a6f8f2720e9fa0cd38a66edceefed73fde26bc727afd0b43411fdde3665f6fd1f24b8cc307ee42d1b89cc5ae2a1f98fc4ba46e3b1938c9cd297358f23d0d857e2fd75ba6f54bc4e49a0b158edfc1d30c9a8e7706db75181ddf18e6bdff7e924663612a363f513f9796fdaa9f1389bee3d3868309497138979f78aeb8c830b4377bb583746f5cf70d23e6b38dafe21b89c5412bf91ce18cf041da5fbe20dfddf2ca951913bc7486bc7af7228dbbe277b3384b91158c92ae44bfb8ed1bf9))
(br 121
(br 143
(pk 7 23 0x216a4c631c17fb42fdfffe6d7fabf21af6cafe89db5169ab390e23a7c5315e7fba2a65fbb67e871c3d30fd1cdfb5e3e7c125c2aafd466fbe28f7c3aed959cfe8d6ea1b3c5175386a4747d182fd1db63d2a85f5b9a946ee36cc9147e3cbb6a26bdc6033b6639550e8f1e9dd9e3262d333)
(pk 9 29 0xfc651e7f4d48e8d93536632d97d0e8a09bb67cc59e3afe3f419609256f3148eb2cb11c5423c66b23873fb4aab36585692b60dd4323dc341ed15ee0af80ec52fd5721b922e2fecb0a895865d0763361bb6431ff544a5d724f8e494fe1535792cb2e8e60af6b0caac464e5c93790aedb29f59682ec925d0ac6c23ed7b18b191b7747c89dbd31b42a44e4f68d8ed447e6dffa3cee329b42a6df1515f47c7aff0c45f8d914f8bd357fdb43a830ecac8de908e46cc063ff7e6ec7c47cc42a2f7fc7abe65c623e984af669eb9464e33cf21b23eff854c63cf6db6095b65f4d566dfb6e2f71886f6727ffd1a44e72868d97de24b8545e47cca7f8d1b50ddbf71ecffacd065670b88ec740d5c90adfc2a22d5d3506f746f9fdcb8a60daa546836e8559a8551229fdbc21afe91fcbc54a38b415518ff2fc5229a1d7505ae44dcd0188a9bb7df81fd5c1b6980d449a44b868315854c4972707456477b89f8f6887ae36d1c6c7b634bb18d7fdf))
(br 143
(pk 7 33 0x19af87e156fcbe03704d372f169f47366397f8ff4b8cc293fc667a1399bdc80dee4d7fc7e238a06e0b19a55ee56751386d31d1eb5af60fcbfdbdf13999c6997e7ce290c2ff59cba77eccaa872f959c751a7261886d6723a3c6547c97698946ecf6e9fe338c9d79d8ff8e90c6723edc8308dbebf3b87cd1d07357f51bb66d81c2d)
(pk 9 35 0x940960c9b194b91bc106e776f359cd62a3ba366a14d2a2d69339a4f1155f3c4376eb0c32db17dc8b2957af69b48e22ae2982dd8547e298cefd4d74f889c5ef78cc56f5b82d72eb92251d95c6b1da8caadba67b9ad263605a467a01bbfe63a4ffc398c5efd6fb1763b8dbcfad524b59c5f8d202d2ca33e9f9cd35a36e9b74fa5de49aac1058c3afdc70ce0ef3e924771b0ce1b1cfe8beae9763d5111f7c862368e23a88caff98cff06da68311f7d145f46c668d21a5c8dacc6e46c8f5f8864a3bf664e6d3f585dd27f84a1a632a9a64192834ff3879a6f214832308c5236ee2e8dc2fde22369859ba7706cf59957e4d0dc1c237b089d847448dcd4252f236561df7c2b49f5b703a399c5948e073868315c466f196dd5f894bee5b49a8674b89719f6e03fea3da62f2348c1199dbc07333829a92f6646bfc6b454b323cd7be789df4b8cf680eefbd85721abf11b69071a2f73bb7f1e7d69bd67ffc4aa6d9c6644e256b3865ec2ff71d84ed606a49871b0c4d63b8d857f4698dcd486231b74b5492b321f7d47b61d)))))))))))
(br 105
(br 143
(br 103
(pk 7 23 0x26e98e1d345a4d7aeab9b4c718a44f8914243f1e9adee0e30ca49e2c9dee74f908a47f96867051356c5cf4a88f5ee4f35a39148fdf0c5ecac5e5ee0914cf643720be7a1657cc36273e2394fa35ce2ca1edc83e48a4475b15dee2b77dfca341814e41f21944f44a9d3dbdcefa7a3493f27d8727e0719c619f73953ef8f4c49a09224b25b7bbfe66bdb3ccd7793e6447bb)
(br 96
(pk 7 24 0xf9473e5ef9acf378a47a4b7e82447237d837d868d74e288e5313fb89d78bc929d0cd1eec5fd737632fe1923259ba61c562f7c827be7b1bb07f4c8e23308edba42cf0588f96b58fe8a2335f883a2974f6d7128ad7314c526ee8b3cfef9214de3257e1223258bcb6f73f0526f179fcfc964728c0e6f7e9fb5731e98244285fa7443fcf1190e7a03a196cbe37)
(pk 9 22 0xfc923389221509fcf6a23f69f883d4d34fed745ccf64c4949b58bae4fc9c9f70f634425310b4c922fd45a51cd20a177e4d6370bccd4537da66b1e3ad339f25ba31ed846be38371acdfddbe4c2fff7e883da278e5bba8377d46a9ade5b29dee24856dc5f8945b2f41b2d3f2102d44cb56df6466bbfe47c8cbe77e2be4437b4390e932d77d1424d18721c65a6c33ec248add9f83fddfb89a326b2fa2fea0c0a0e08fc4f63d0dddf3c4ba7b2ca54c0edde935a38573bd29d1860e6b214d351cb4bafc323e5f35eb8671b8935f4fc65bc742511fad8b6ea6120de45b1e41bfbb6e9f712ea7c70c2379631782419ff9de7b049eb7e3dc6927e4425f0dcc2df87a61f89de7efd91996828f1cb485451d2c3e1ea886b0f848ac70eb8c5b5b84fe1e97749ecfb87dd89e164384944afbe7d92915a6463bc7b871fad8d3a3969447a093341cec7e8dfef915ec233dd275e9da322807fbd70ed24c4be6b34d74a33a2ebf96c0a1ba58c5e5a8a51ef9129f3092d46072f0d79699e7)))
(br 139
(br 166
(pk 8 29 0x4f1a4376bd3a8e2906fdf47c07e71183735a3ea96ce497706f87892f6091c25f456a33b9df03c1e970b6f3e69f3ae894928fbdc373db0f04c3a2847064b88adb3b37949e912a0d75b71186190ae87c128aa96b3af88e33851dc0e8bae02b8dd774d759a78b516b5b730a3e632f8245f17d75a526bd7baeb62d87b4d3e65ba2f88dcbb676eaf51a8bf03985a6d73586eb331bb91f7b35b526993628c669b5f7ff48307dceb304b1412774689b67fa6b7be78cdef94614c520e4d4f13cc90f7a03fd84f73b5d74d69d772aebea2b0a41e799e467e3db3f69a62e9f894d643469dd1437191ac0d45607e7724f915ec251b9df328f6564e899273ac4facaf28d0bccf9ef549d7242d6aa7cae1657f6b1)
(pk 8 31 0x39d1a1787c976c3f7ef663518759fabcb923a9bf59067f7547eefd348915c73aeb30dd3e8719c6b83bf74e98f66b4fae8877b5b1f819c8ed33f45ad6dccd34d172038567e6b2a66355c67fb21dec478a09ef8e7d24f269a6c48bcc6b35191c72fdefbb99a720aee492d52a67f049afbfb43bfae771935e877b14564571f87d8823d317b6b6ed698c372182546dd1f96c56178aef73c1280d58bd9cfdf438fc671dd3c8e39dcbbfa677c7e63b477f4cef438fcbe776a91d748dcf9d234d2da5f7b8ac925d3595319fbe5b04b3d3a397ed988cb29649a624f83))
(br 163
(pk 9 32 0xd8df4fb58e78c6e1442be769826f1583e925942c8fc89fbe2d32caba30bfb7a1bb7ef74f9e2e4570f485570ecb2fd86e7737b360c7eb90b3f49a59788941f7b095887671e348e2b0dd96a74ee7b05a78fd456fe34ee77a8cde46a7bdc763dac8ac3715f9cf127b5819cf2eb7e594f47e4b04a8af4b1d8c0a77518bc9e63c210d2ac77f174115d0b01b05f8cf9cf9a3bc35029463704574945dd3158d7e712a8c54cacdecd6dcc62caebd95f8ba5f15b84612d92ac8bba6d502fc45d73bd9fa132f33e7622422c29db4c0ff898a609946b91a517aeea31169b9df9914fde2a5722108942ba9f27d7abe62982268dc9f3c6bf7277471bf9f0fd151f6fc45d7159def62bf3a953f489f110b58b1f99bbf15e9df13791225678bec51ae761573699ac4f4915dee0e3cef6051532b37ee5c537215bf81672b62fda10645b769c52f8ae6fd0677bed756dcd6922caf97969c515d7a7fa52251a52ea9a574114d2f828be77ad892b9a757ad3472e6132b134aba5a8ddc7ffc5a7689bee9f044ec6e2f8ef5d1d86e9822b4f93c2c6b70a5d3baeb34c51f0c9bfa2b27bd95c54a5e67)
(br 89
(pk 0 0 0x0)
(br 117
(pk 5 23 0xf1699be5b6fddfa23f66b54ba7f7b88fa4bbd066ec6c2b8d127681484c5f272d7)
(br 96
(pk 5 19 0x1796d46cba3ab16d337e5df12cad717dae1b9afbf15b7d77e7f4acd1d1a6b419bd9e3f)
(br 95
(pk 4 9 0xee89107d1b0dc472b65a0b6bac7)
(pk 9 40 0x6981c4a09b8628df27b85ee7b35bfffa4fbf844ff3a7e9e87608a6b548a3df162d64139d092d821d6a292d26a3279fda53e4f95dee7b22ee1121dcb9be293b96db71fb4d7a6312e8dde11badbf2faba07c34ae93e76f7499fbf51f220fd87875a3e7cceed33b6b275fcd37a26efa4fece370fcd2cd47c1b04ae912df9a7fa7f4e93cde5f3bf7c0f80eebebc91876b81cc925b4dff0c2eb8ea965f6ea8a281f62dfa6803e768deebe57c5f03e969828f913e22ebd9916ef245baffa898b7e370b2844c319f696a377c4bf91db85b72207c4c13776bcfe9249e21d87c0ec9734fe15e361df0a74be911ed65144eeff89f7c237a673485f774a981cc630c4cd6491d98b6ed7222ec6df29e12813c2d746cfef9313282f87cec3b3b91cb51c0f817d6387195ea8c89708bcbba6083e3b12aeb6e1361e05228a8fb7ed703e37d29d34bd89fd3f26b01fef99d1c523f678243de958ec5066f2b3c427d67c47102894563c53c597c9df7cb0cef02cf9aa579ae118684cd449bf7fc65ec693175361bfe253d84c676f9aacb5fc4fafae677825447a9d63295d1dee49358867452456f41b3f68d37d8a5730f9bcc62b21679884dae7758ef92f))))))))
(br 133
(br 99
(pk 9 28 0x6ec4bdd8fdff2fb901cbe4e57e4f2ed1d20924a36399d395acd21a25b76a28fe71789a297e6076c825ff4389e61fa51b13a1cc9cad63f7b0e51ee78d34d3d4451bd82c347b2f11bb8873f9503d8d7715a28251b268bd3a6b0ad747727cf0a477ee0f6b7ce257041e9ed6c8c8b460721cbd884bab95313124be8d84e2dbde9339a63bb19adce3a97d2a05392e87fa70a1b054b4862b46def3a6096b5ff2da559ec297c54d33946c122f27a5768324d2f89b14ba46ea6d3439a63573148d9f5a32ee3118a7b74e49d7f7b9afa73c30ddda51bb246831259d1319463d2722a6fe58ef6964534a2a6ac7739dcec157396c0fca43413b32fa78e74826656cd11884876b9a34f86e38c76e226918ad1b3bc7869bd25eec6df76a329516eaae3b071748d7b3bb3cddbf8462646dcca3ba3b1a6363c3b3bb5a493d9ca7cbea28ad1b54c2cf730f7b6b412490ed879921e7cbe670fcbe8a0719158ce7120746d8654da4267f04a7d1fb4887ed28ab988a35c7698ca8d063bc7e8718913d8ac2f0b02f9c64621f82ed18e363c6d0da2319d8e713e97217ca7fe06815466254ddc124ff9)
(br 121
(pk 6 19 0x6214bdb9c47d32dbbe7702987b42a4b9bc5e052e9cbdcc746e4a360296da61a1bfd3468346c4c7636e9098fd9e2973a366f50f2b396e68f)
(br 177
(br 75
(pk 8 29 0x779da5492f735b34ba72054eaea833193c2fc79388f4d31f7dae628d9df18677cc33febe7fd349fb4d2c4cdd33fa3f0e11779a6963227d644d5f7bbfe5d5b3bed3668e19cbc1e63c0a228d575aeacd3bd1b3193c5e521ce9fe876fd118d368ffa3bbf0e7fcdf6998649419756b77d343d6311d753a4533bdcdaf61dbbe4d27009f14d293be32d3a236939c96cfc8f97f5cdb1bca17f4dc24b14af4fdb22f5192e832d9b7fe63724d35a351b19ceffb90ef659b94c89b730bcbdd2a7be54f88ce9a7fa0a4b7df3164588bafd1309a27afbb)
(pk 8 31 0x1e9be2bbdd1a25769893854f63c748ce0a45d334b19e2e5ae7780a6f9136979dcfe8d84bf7cd6f705a8797c4457b9283319dd1b19c9a2f349cbf9edfad731dd80ae9704e5b51d43c7a69a29f3d498a5ff348a7689c921525cb67e6be8d359de59992376e3f99d1b3bbf5ee7b316b9df4ddd8ddf7c8e0be4873b40a2719cd5764725d5fa0c64ba6305887dbc49acc5aef746f29cada704fe57857a39da786dca993fbe15179dcef098c8f51a4b3351ba62791ddb928d8e58c57aae1117f94153f339b433cadc4c444ee111319c57a399b7328a367294b5fc42ae772bcbee4d13923accec8dfd9d))
(pk 9 24 0xa20681aee8a323b6305c999dca3f04825e74ec8dce4b07fe5638f046768e11c1a444ca3dd8468a6e211622b468e2d76a88c4ec61dd4b56cec8e4b0584f49ca3b7380af82473b99ca3a41b149bb9339f7e14b4c368d1a8d9fd3c96f6061bf8adeec6e546cf6091fbc64c0a4711a75c87b3121fc4b6470d725a4670884f76e51937bfe3f25a3d733af1ded24c8e8747dc73f9bd731261a4735a34268da0cfe6f5cf4c760c3471d8ce1535b4d0746e56e2ffae66f5b1e8e53b3fc78fc338486723db83534fdd92d575ea3c0a27238fe4f69bd8ce136781f9eb4f682465444f4e99d151e6d47f109e339e89d1b6f0f667fd08bb26fd30496c8e277b98a340a0ff28d7ae1fb95bb1ce9b3cde8d9e31a3ba360f99dfaba5e18cfe4f6cbfe2989d1794440a0b46c261781463f77084c560b3d8ec632746d14ceda314747b9c7fdf))))
(br 119
(br 177
(br 116
(pk 8 20 0x24efcbaef62c6476872f855ff4a876bca7d2683157896638ff14873d137f48bff11cc914fcee49b68a81f3683e764f7b594688ed6456fc2fc3ddd6906ed36577b7d3b915ba779119a778fd398896d2c49c282b1f5d6318364d309912e77a751f388dba41f279dcc6be0a669bd5713cc82ba53e6936cde59224934908bd9bb4d627bd94a7641924be3bdf40dfd164596f8b1b)
(pk 9 23 0x5725cf9aeb27323bfe5f0bf75153319496da607db3a3e4952806cbeda37499de5ae8f7c12517782aee510dc89df0ecefae9d4e8cf99a7a695b0f6f44ff7d7bca0d8baed4d077dfdb845bc6f8892e413faf472cfa886fdf1776752dd3236da5f211508a896e94efbbc39571de096d273319dca4fb228721f168d9656ec93bd06c8e4d6fcc8775d6ee1df6298c9ebc8b6e14bdf9423b54a72e145cca77e13e7662c8965728df4cdaa506e45398771a2768b78291e9ebd1b20d5d1f54ade5f98cbfe779354b52ab60d179f88d5ee593bd0fac3c973b889d8de7f145d3dc4e8d4a9fbf40a453b1353c1badbf36fabac9734d853ef7e64ee194a913f40f945358541834aaf1b9dd15ee25828c9bc85ac6f27bf636f66c8d9287fff6a36f709ae60ab574906794a9a4eceefd47d349727c1bb597cde592d9dc4ea97fd5f92e42d57e695a246c372202d35fa0d51a51a7f32697c1a03f752effd07d513791b2f86f9a7fd841ba089b4a77871ac0d8f2d969935bf277533ba36471ad3a7bdda8926de3da4ff429f711bc5af61c5d745a64d0ab7eea6bda532db))
(br 117
(pk 8 21 0x42d94c71b4391b3f1e4345e46c5e5f4f0bc241784b659bf623511e2dfe789ebe6b7bc50c69fdf08f54115d3bfee560fe9e11c1b6f8bddde09b69382ec6c0ad317ea355de20dcf6caa2db0b62ddd646498491fdc42faeb236d813b58533cc66d97d5d6fb51049116f4c7e6e30e31a8f7c11f8b656989ddf8a028af8d811c54d66becef211f83e9e761d88822bedfa784c4eefbdcdbfd)
(br 99
(pk 8 23 0x124edb763708ea294c12396c46cf15de08be5b23a4cf9d017a53a2a690ad10158d82bc23ba34f11cc6abb4eb5e7091da41a1f13c5f2d9135e9823aa55850283e2d12c16a37a7689e0fa74c2b1a4c2a7de936f94d28336c7e8d93cd63ab6899143b1688a47062f8dd2670ceba983729438e1230a676a36ae793a1a0ca0f4b3ddc0ae91311ceea36ca3a83ea22943b6c9d12d8d27ca0ed2c476d939c23d91a28d79d91c4ed29e7a1ed8c2f9d9170a6083e319d45be51dc4454473ded090a43711a4c260907c09e56d2f)
(pk 9 22 0x77bec647ed31ef920b7284c0af2bbedafe708dceecf09d9f227b3244e8da345d6b2f827a48d858460d72a897dbf679ded223664bfc47b46835fc3b867824b9189c26870ddca8d9d85e3b6e8adbb0685a7f0987c8a0fb768d9dc371ec23cd7e6326f15d1f22df834fc1b84da3f72fa34d62a09a750e4b83eef837d313654cd5f44ee6bc454a3e0a291bdba3a791b365116df115b761ef289ed3df288cb4b6914f5bb15edd3a3b08b34dec5992fcc64a5a7e0ebd321f9712ca44b0497ad875029b2916d8f10fb77447a1ea0af5a6a3220eb3b73105bcddbb9bb04f2456513769bdf13fdf78a791b6ec146b0a8eff1e53c4eff2979e24abb9923d35a9a3bb58ba3709869a67b848446e13696db18117f698ff3a111b84c658cd6da69b6dfa3b0b1e278c19dcd3df179b643ca93b1a77f94ef8dc413b6327768ff7193))))
(br 161
(br 117
(pk 8 26 0x1de924855878ea4bc784dee3fb1698fbc4c5b44f1509bdcd661b7d34e145d6f15b9cfedfa68dfba9e2dba68a46c76727e09007e2a8cb67e6e8382452ea637dcd0fa786abfd9becd114be7e6b6051e81d346f494eb55e3c8a05139ca75a8dc483e5b55cdb69873edbac588bdcd6b9dd466b7e9b55044d09f1f9ad94555da62fb79bffd10424bc0ecd69e9b446fd8c45ae03b0d7304904f0c7e0b775143f2fc5697653)
(br 183
(pk 6 14 0x3e68a75b3b5e2a2479488d9dc5b9a7262f4c07e50da9e9ade82145fc0a074f7eb1897933e5b613)
(br 69
(pk 6 18 0x5cc478505cecd72d19ba5f8ac578bbbb23d1d3ce578646dce428ae740f9e99a266f1f24772d1b181f93)
(br 177
(pk 9 30 0xda1f1f6da1f4dd27703edba4ce11f0e4c867f7388a7e31879dda3fbed8f766949d7e289a63c533f31452db37164113989ec1b4eaea29bc49a6ee368b0e770c7ff8cd8fab8eeea7f63764bbf91effe96e8891eddab9ebcd366baca4334fd0fa46a71b24b557514cd3bb1e3b4bf37726e490d3bb73482a9af1634f00ae9da4ea0abf18e0a6fe9f0e07da49f571dcffd4c3c74a776ffc693118ef7876b3edcc63d4707ef1da0d90c6396511f6eafd264fbf882d25b291fdac9a1ff4b19c33af7d33ecdbbef76cdfd21c0fc6c87ffba99e24dd336bdbdcd677376e452fd514eb6c0ae4ea96a6fdb7776fccc654c8e26c387e8da7b6871f113a772b8e2db06ea35709ec63f55de29dd3130824f98934c734e29aaa99a79a3fee21831e4334b6cf13d9cc6c7f634ebedbc8701f3f24a1d44e5b8b559b1e01bfff6bdcc61cfe8f8f51c725ce7f37edd37e9dc2e2db418db6320ebf11e37134ea4cecf10870fd17fdf6e2543cdd9fa291c9f1ee4c871fa0dc2d53bda43aeb456dd466daf48e3dafcdaf131c4d6f21d8c5d498a80f9fbc5c9c293d304f26e7457fc0ff88feae0dc73e2ed3517f7483773a786ee1c57ed9de5)
(pk 9 33 0x7fee66da3ceea22986ecd236fd219dda67b1977672a3cac3eea5bfa66389f42a6916360dc541bb6daafcc6faf9a6ee30ff57583730d99ab1fd245ff9ae3d9a1ecf9cdda6d72dbbfedd3bbdc5d1b98a879ad1f473e5a63f0fc6f441ee29dc52fd0a97daad736df98df0dd1b7e9dd363d9a219fff9475135e4cd65c46d9d8d27e1123e1573eca18e9bc96cef1e45ff9a61cd39ad507c22db0af44534104d226e9fa091d0e9351e481ba6a7db76691f9345369f9adeefd0fd8eec8f514f92a93ddbf4866d91c531d9e84531239363c6489a7e37d2f71db92266ec8e6edf247a3ca9e13dca7ccc9359bb728a6f7ec9989eceeab8acdb78bec123b7c8db4706e8d926c5448f3b47cfeff83b8f3d3258524cfee469a8c9bb8b3394f3f8edff05b94c98ba58c2ae3becafb51414998c0fbe4c7ca9e2bc8deec37f95fdb891c7a1354c72bf98bf4de151d8aca2dd9b68dae60f98e8c12479d)))))
(br 189
(br 77
(pk 9 25 0x1c20e3d80a937ff6b6cf1fb1b6ba3dbbb5493d71ec9c63638229e45620725b68155f97dca9f46f9c2e9135db637045da38649d14ef2686ea20ed70cb97f47e49cfb544a329dcec6bb6cee5d7fd1f01dff25f8832db3b5113cee4b7fd1cdd9f80a27ec722256d511509edaf6b9a88c77fd1b02bc57d781f9d0e905211d2110ad8e053835f9c2768443459acf729c31cab677e71f642ae763b82afdb270d45cfb72541bf2b9188684d426dd639114c7afcce452cd72b3ce1a8835b6035dc84db07d4415f4f65c2da9e0f50b768db48e4edc1194ba1ec99b706064ae4dff7247eda4b6f4110963a3b761bb3d266f738ee426b7b86e1a4b7e81dcb3a0649a766b20b6c4f6226a58c66b8691105c8964af70ef6845de1053628dbf11c958fe95b7ffe22759ac77b8ec973950f477288fc92b8d14eb41917f42a41739dc1f5cc7e4bf9)
(br 106
(pk 0 0 0x0)
(br 84
(br 117
(pk 8 27 0x37a364293705ae2b09ac6429b48d9a19fb513bd639d819449aea8b5d059a253b5b7049e628ba48fcf12e741db682ac425cf8f34d166fc84541225b7fc1dfa213c4889dbf159be5d4567bf40ed21a068449a82d64788bc4b6e4d940f0e11be41a5e236d55d4e86097d5e83672d68f26498b6b49fab2b1cebc6fb0b35340ea97fc4261293258523c36931fa9b9e46fc544ed1a8c73f337d879ca897d9511a934760f0e78978bbbf052fd07298290ab7d14dfa3cb359e594c5345faedb)
(br 115
(pk 8 28 0x1e247bbcc687453b9e2442a2e89a8f0aa7dbf0b463b76773193ccb6e4c7158e3bc6c0debb3c6d8dc3b456b86e156fdca37573276235145259bec2876446dfeb5c2a72df9748d8b4567df3ac712b3c7a111b87c934a912d737db2ac74189c4ae1028e21b8adce2bb10af54a24fb10abc4ba77f90d7d98f23db5b64b16c8c4fffb761927a96b18df16ff34f9d447f88684418fb29a0e6ee8846a4e146d268fa0d735eb9d440faebec1a157c8f41b871bb32e4237fcdf1d81db29c89e2852726f91ddc2507c76073e574467708a2a243b27385f25ddf9f7ae1577825f13f3728de7a1)
(pk 8 30 0x313bac722da7cf88ea0535e0747dc2704ee84f1930569bae2790be5afaa12ed64ed24f10f84d07c289e933b875b5daa9d2b9e3ce46c543b270ac0fed6b24c22d7424b9651588c71514383e151b8decd35efc269da5575044123b9078eff69744f1b98a08f1416a815fa0fa74ed279e0c58e3c7aa917882e0a683e8d4413ca75fa299dd4427341510dc1d0e20a54ee2343b754456cd06ec6723a8149e8e108ec970af6c7aae3d66a1ccd1d51dae27395cd44ba111b9b4bdfa9df96d93e1048ea31fb5ae273945439f39edd27f849678a12e9f3ce2f3c64c6dbe4ef391b83adaf9422fd81c5672cf3b9244ed7410dc4146db6396b6a91b5d0414f8d87dfa2f210d0c45683bb)))
(pk 8 25 0x3247eba9fb3438ea4f1e74b7e8f854921f8ddee6236b8326620fb48c695aad681b9fb96fd04d23923638825e0dc9e3d58e6223471c86882da322b0474cf934c77617437d22f6ec4c6d4f06b5cc51f6fcba1b8bc2e23b11f624bb7ee72e9921a0707c5f4ae59d0c45c50429124879fda72599d876def731a8a3ee74f1ca593ffa9d36b7ecd26acd9e877e9753e725e107b4829e5d3966ae663368ab4f29ca37f911f43b4c750a9774a7d3a4f396fc4a12e72cf699da080e4d1b877ee694f86fb42721d3c9fb36fcba1ba77e46d15dd84f0df4a88561ba758ed3bb51db624d04970aa7cc5ee6bdf6471788dbb58e4f73876266939f977))))
(br 117
(pk 8 30 0xb615c795d51f5c4bfed9573d69ad328773a68c71b39c2c8dfda0b3429939fc2313ed7e87a0e11a3c324d6c9393cfe23c97b2c6dfba42720d101c3404c6cbcd6816589017a45fa883fc7279d8f463b7e41ed2c4b589a2d8f14c630149c5e5f5266b6b9af1b096d86dc6c76f1237756fd660d11b909acf478cf88764631a105859cfd71057935ecdb2b49c89a5713c50465d51669fc639d7b891374c7b827226dcc3b8afb0ec245e0d2b)
(pk 8 26 0x11d0953106853ce5ae2b9ea36fd669bc63777d9b296cd9439b7227a694f6bb824bb9cd61506ee4ea6eecdb1cdb93cbbca1d26fba21d828ac83110b5e24a9d421690dcd62b910ad2ae4ee39d5313c4549723c2d8c8f73887650592e9e39f48943e8213cf433ce155137f289f499e9043443bbc821b89f68d9c5bf137c8efe9d6d71d98db28a48913e8f2b3511b2b3f14d36687876373c62867ec7538719777ee90448e4d870dc65b28f22943eb5c3bd356daa1144fa26bb877f17218ff637e2a089a870dd1b378a41f7db5cba6b7e67dd8e4b37c341c470428e0b1298c5d8d855b40ba48b34d6fd728673c771b8bbae63bb18908a59e8f66bf41604f28adae0d6ecd61b9781582d89ddb8b920d729ca3793516ec3bd2232383edb))))))))))
(br 117
(br 159
(br 146
(br 180
(br 134
(br 127
(pk 6 24 0x54de2ba4c2d2cb54972196a5f4bdae72eb8cd9271d4896598c6eda98c56e3f708d1085da2f25bdc560b778968ad9713a4233a13)
(pk 9 39 0x75016fc168f0abc49e8df91585c26626ddf2dd27315c048997107db53c3139df060274edd32e6f8550644979a075594f9adfa0c8854f0c0e5faf6abc9ccfb6fa742616a351e37edc84227216a75b296caa8f0aa147918cd84422e479539be2ea90abcd25aa92d954069bb520d4e53af84e28dea283f9498df2f2d575c655fb89c8f778034e12d6f8bf56c3c971c40e622729d84669d6154da3d2f69b4dadf25a0d4663d904dee25669398af1e56a070a9977192d56836c9dea38f841e5b14992e38aac9edc59a251589c2d013578c23c129e3471c5f641727a9ca722b525d1a8bf241a9d091f53ae84fb44b5597546297195466da2ba4369136e1e2f2d6285dc93d969828f82ea33d7a4cde830b439a74325c6fe5894a78f178463422a921b2ead882ecb0b4044a0b6fd26a31782343e351e6d8315e2bcd86de6e9e88ab51914d9bd84215856ac5955468f8bd45366fae873b508e3c5272acc2dd37d07ee309e4620ad8edd91b741c551b6452b56fc57212e898a96a9845765a8d598f88de8af7f902e6255ea80c5e277bedcd2ad360e5acdcab67908a96acb833abe31d))
(br 127
(pk 8 24 0x1c7dd3c317e07e3359f36a7c97a59c7cd3182d19c5ee394d3a132787463a32284bda3399ac3bba0747b791e6795ec8854e5517e8a7fd247b5dd1154a92d8ccaad2deef1b7a271b7a3c857b8f2d91496c16e251f4db66de9e2658ba9d1e73a3dacbeb5a3935e6909aafebcdf5497d6b42a522f9e24b6d43bd7d121bc527f4f5a912bd158bf071f09906bd1f22ba70b4d672674673f35d61e2fdbfdc1d61f4912ea6b7b96d36e256acd7e6296903)
(pk 9 31 0xe9b78add01085c722074886256d5e05b4cb8a631d0a8f84e7c4a1dbd26088ac304c2a1ef7b8dbafcdb4776e3ceea23b72d89485566ddbc6498a8786dba37b2e0b6da2076cf7a213c8db943e2836dd32e9335b68c6881ce241b6f058dfc77b36076f5a48b0e5f943d442356dd03b672d8f2550e997cd05deff237c42e7498ced2da6dd560e65ef5baf96dbf41a998cf98ffd32466bd18d17db762b69091f873eccbfbc8fa5326f3cf7291be2a21516d9bd9a3c978db03a84a3c714cde8fa0724cf2062fc4438fce9d43d11710eb1bc2e624e71f6e88474166da0c5fb68a6022132c5c3a1d621f705cce510b3de3e6db6bdef13122071b67917de8dacba2a0da465d89be6d9a30fed485891862bfb4e874bf7a338673ab9af12a3f2c16e4bc42bf73c36e9ac8a9e6318e35f266ed03ec8cb8cd6b3de3a6fb165e4319c2efb3781c55ab11b5357a3c66a312b35c900b18c76e94edb3c5090fb46b6f14d2c5f30f21bd25c616d01212f17c89a406c417e590f88841dde23feedfa4c00d39ad1a3ae77537e9094f5778a0db2dd8a059b6cb8441cfd778448a56a6b33b3404f35388a6ef1da05f97fe82fe9dbab57bb6d06d94b13)))
(br 160
(pk 7 35 0x2a9bd2d43ea4868d59b16d9d75015e80c26fd2797a0d5b2ea6c4143978b6a7f78ada485c62dc78425ecb8b601b12319c07056a4cc87018b8aa6233aea4f4d85e66d242b73246683a1db725bf4b70b997f11891)
(br 140
(pk 8 34 0x84c426d942a5d2dcd687c588f4115ce4892acde1a43ea90f7aa1efb316c84dfad9fdcc94d8d7420ea1c6f036ce5cf74348243b5f48d741d920f1610765ae02baa354e6493c85c8e407de7d83a0bf7b59759bd0e5e39c862b0eb65d1db9fd9edd279c91fe09450a4692a0da5b41606a916762c9cd88e3c3d58842fd3b7544d629b6e1a6be96c886a90ba0b672f50e556482c88bd47e797a02efe905dfc7f6b28ee9b72f6c99e8336088ea6cbeb9d1aea6d76ebddb4bdcf6c9044e289ba96ca8c420e5b14b97668bd9705c04ba5ba1c41f709860997324d621e42d9d36df21cdeb9bec26f7989c9ad1e2f4b03a02339a6cde4e41694dcd4cd972458f3de5e4562cd22b2eab37c96152e8a4cc79)
(br 192
(br 158
(pk 7 25 0x46ab32e071bfef2788125b917df36ce330cd922f4c17e66dc3cf13a8ce5d7bd36d21312c16032aaeb5cd1e0737aac2a6d8f2d9512ad6a442633011794ecb236217f8e232f25d09c74df3f955bf22587bc56e41)
(br 166
(pk 8 29 0x3b5b2fd3081ecc6f255ea0c2ae443aed278bf9ba9b86937a336a8d04d9c73b4db12b9d1adf43ad5f905a443c752161ed7952e8cc674dbdc357853d68681c662aa1d04b27bf3859fc7f301148879eec3d922cbc629e2abcb6b93b365ce6e4ddf9a8d1ab5211989bccdb64bcd9af96a068bf7afb096dac52d66e32e0e21a31b66c398559a6fa55ebac52ab226cc7501d8420fc88502076c8a66f4c137da54fb2bdc662ef786ead4b2a964bc49bdf46491847879122cec58bef1d735c5e2aacba331d5375b84cd2376d45bc50bb482e2cf36bacaa78d1868a7f11332de2febe88a2260e09948b5dd7129b149557a7dd5a8956dea3279bab245cb6922ec9441c5eeab7ecc9509697f54e4aa150b99b1)
(br 127
(pk 7 25 0x392d9921718bb99c6dd5f27b9d96422ff2250ce574e85ff1d69c6173269c4d85fc40c2d7c45dc90e4f14c2a313714ccb52328ebb484c7cb89668bd1e6da75736c98ed5c62b0e8ced9c06a223309bcb7ee3dd2c5f0d69018cd3a75)
(br 183
(pk 4 8 0x8c7774b673b6d8b47acdb207)
(br 174
(pk 9 31 0x438856e86becc687227e40e29cd90e0331a6cdec917f7d51027d19b490e0732ec58ff36096a3505f653257c343fa1c0e88172dc34de03a78ed7601834a99b718e803170147a60b5d8744ef769cb2d5444c324341d9b0b84f6720dae3396f87bf5b26d10c3aa6f4d7157ae325a49ed553b692c0b8c5b89a17bb75ef61e460e8555bc3eb5a3361e16e3ac913be4f99b45ce6ccdf0074e6f9558b01137f65562ccb9371e1700dbc0f6659bf60c837eeebe45ab75abf8e9820eb5d93993d6e0b71de3a14a7739aa4dd582c3db39c9f2964de9288b8d78969b775be34be43a4f499cda84c2ee76bb5d7061a37d1e6f7cec94ed9bd26c9d170b3eb4864d8eb675ebf405b2fe6d37999a4b98991b10e1b6f458b2155f9c73fa4c9e25a4be76b53a2526ce362cdf4e718b94ec49ff27cd99ba863f80fb56e7db16626f2581c09b44cf937b5d957c7fd00a74de6710b7ad932c26dd23f1)
(pk 9 32 0xb3b34ea15abc2d69327698d09f4348fa63fa171e70e386a14c61629c178fa2e28dda2531b4bdefb5180abff9513dcf962fe1ff75f664ad8aa066d81b1e71c07970669cb82f1dadd2996d1f4c68f511586817dad778954c55f98cdb128093fe59736ec81a0e258963977bfcaf896c97bf8e6d9f2dd0103789f27ba5bf81c65e8a1035f6557cacd9b73137a734a75ce14e6d1ea21ab980df242f76f84e7eb11316c72f1e12d7db693dfd7a3c340d8d55faf81a57036ce655bee1f4b317fc4ba277bdae16538a70d5f7bcbad7d687e7ba0321516693eac1c18d3a74366e64855a143afbc5ef6fc576baa884ca06a8c9e2753b5cdd62036ca6e64a1a342655b74baf75181dae9b9920313908119d363a1090bf665ce75566bdd3731259182365cb36fa6e7f66a6c0eab1c8e9551a999ce42f736fe38b))))))
(br 210
(pk 7 30 0x6fe69b8703afaea5baf4268f912d537d8b65b5cd97f5ea2f789d09043985c1b0e135d472060220bedbc87d26ca245f220bfe8043a43ae224de275b883ee01d5c5397789d53736ed61ef038721f6ad6c1b32e23)
(br 196
(br 184
(pk 6 25 0x2ebc715157511712dba8c0e6f31bf33ec971ab5a0319a3c523c955cbafbc4be85d57e2d484d37b5)
(br 174
(br 157
(pk 6 22 0x3337c3a54dd4c8562c5635ec93d43d96031b7c597355d8ce68fa176a64b2f19c33ee95463f231d14794e03a4abb651f067f)
(pk 9 38 0x2f5c72faf133e8085cc354fd96c666f8bdba8f31d99adce36ea743eb7553f6444a6ddfdf2c45c4891ae0eeaa758aae2714cc61d6f1214d67fea61289abf05904847fe300f7e6dc7f0eb1bbe299f60e2098f648f6231d980eb59af859c5fd6ae6253fb16ca1f7edc606f89b2b5aae272eb8b2a84cdbb1642b74fed2c66941019730705f98c06ab87482be84b67c80de2c3da4976b9be53a24c58b18b68e98bef9f2620d8318f39acb78f1ce6314caa1acbf1c16ed4d52f916777da5c6f15cc670bf1c855709b2464874d6d94bed462dd7da3c638d4e77c9fdd4f4997a235f494e5826362d7aef8c737dba256932e3f838bcbda2518f01a5562ddf0190f6ff2c451dbf88c5ae7b718e961e070eaf4264135a4c04848871a881de21aef946cc4e030b8bc5784f6e33a4c048482ebc6bdfe5853d9be42e0743e80b9fecb6696d3f80c18c735aa417ea66f8cc16136ebc418fdedddf32ef90bb5a29955e26b18edd54967d4cfe6f912104f8c8206b6be4b2339044a2bdba42a9c84bf671b291e9bc97d23cbf1041d3afb54957d9b50bea9e3a740ed97c906ccabedc416cb1b2c262f4b))
(pk 7 25 0x65d4644ef81defb10bc1c398d75f85ebed242556fcc623f6885424e6bab8ee5d372ab7e296c874626b6cadf98c0c266d8c4bc66cb88dab5cb6c40e86a702ec398aed8796e173b0452a957e2f2c16fdb2a348497663f98d04239606f67)))
(pk 8 32 0x1c62547d4aac0e0c13b056508a0bde54b97896ed577ff3325750b808c92f5eaf97d09819c4af1414b90d46df974267f6946bde5b809085c47db557df6aa5dbf3008c117e4298d060d1bc1def5f031f9afaead233a34b7010b8735e84c97c3c06ada8c2e648bcb7098be9609fb88c99e3b3957963300ddf3ec3401fcbbede77d96170e6724ba71570315bedb26cf7c5f38d26a7416c882e7c47ce54f19822514edf7bba77db22ffca352a5e17813c57a6fb643a174abbedb92eb70fb3240ebf6a035e875081a648b3eb40681d58beab6cb16d69e205dfd9c1733108d4dfdb7de2df48f703138a07925bee18264952f14b392a7325f993fbe338062e7bde8b7756910adc0417d9ccd2f09b2c667500c36289783737)))))))
(br 160
(br 121
(pk 9 30 0x191a6cdaef18a3343b971fbd461453f9bdb23f2f0cd1973626965c2f1458b214c6f576f6ed951ffa3ca8a1c042e64bed1e552f2aec1a962505c9cf5418a2091f5899b641d6330345c66a4edf2e20bd597033fb968f7535cdf9b976961097b5148a3fd3661989641320f9b0c3148a0bb0cd8cc59cdb9ae2e65dc4b9dcbe9249c64e5d6bb3b605e2e9ba9a7a989b06af89cbaa372fea3efd409e3f98ba27f789be3a97ba13b68f1f93c4ee3a1da48b756bae66cfbc05e2955a4dea36c8c808fe6ccbbdc4a4143b6b1030fcdbdb32ea371d062f8df4e828d0fd08cba2e9016cad8a7fb1f9fdb4045fd2b9a1d1485757f8067b87ebc478afc696db9c7031d79fa88af23dbecdef325985842a26105c9d1e4f3295411056090e59c6fad8f75bb9806db985f98fcf7a2637da3de2f57bda4df4d869ee2a86860b672d8aa06333b7ea4a9f91ecbbdec4a92df2e05d0ec91e6127897fa0d37b16e5d52d950f2dbfca432b336c53fdef03c7fbf7dca90d3f5847f8128f671058beda1c4f4db6769217bdb2aead5512484bdb309740f5182fe3df664ed98fb8313099a37f8ff8ddb81a6f438954661f52cf6463cb80f21599991)
(br 90
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 166
(br 116
(pk 7 22 0x633ed7b974e0d09fa926c94797aaa3fecb16452ffe9b77ebfced8c29ecd2ab6536520bfb4257f325bbf404aa753b6026f9bf0a43f2e22bfea41365cfccff5b22e1e2f9eb147f5b65b64b7099ea86548a932db2c936f807d39914e822e0cf6e3493fd05dfc130237a74076b648f197f9b2cbb1)
(pk 9 29 0xcb08b3a560b7251e6341697d944c67f69d9369671fc9e31c265b424ed9952410d1b7322cf6e877e6494abf574750c859899230c5177165b54bfcdba7516e60fe5664b69527925b573199881c1a37c79ee8463ef696f8b663cb8179d3ff5c21d43cc8a9936ca4b4b676c1e182d5e34d4c52a41c8fda31e5d04cd7f21407d9c3145a912d4381ee5c305b3b4bf37ab34340d39d06e619694a80b972da10645daad72db972f80b08c58b6b50ea2d72e92514de07bfca945fd7bc327f90adc0e7c745705061825d308986f5ea4fb06fb47a8a34410a61b3a20839a42986f24cdd5e22a0929f7ce51b1ce72fdcb846c7e0fa836d131db83421889dcc548681d521aa22099725c4a8d63a34b76f76c65b1131ced9d8ca8653c19f54222b1f781bf6e5c8af7906e619e69eec3c722b9d734285b98d150f31a744b4b045f9150a2ce3303b35cbbf91467f45f45439c9799eec2149d5ae353a958effdb802afb685f6ed709912023ab97b3a7))
(pk 8 23 0x1797c07418abad1ed9217122dc2cbe8aa591550ad9208b7177125dcb7e66f6686f8745a93cfa5f290a4debad2aa9b31bf97144358b6b4aa8724cbfdb21dfe18211c7abf3b69b2f01c1b3a2a8a4fc42119084f6b2e23eb18ab614a29c63b62649a0b64bddac4a90d5b35a8f7f8ce03a122b1629dbdcc2f519bc0ee5d451e2919ff43890217389427f01fd4827aeab9712d7e6cd2dcd8eaa96d11f36957a834a4ff611ea06bfb648a467fe599719db44595229bdcbae7c623157d57c234d98552e3d72f4ff11e69156ca912c7eff1be296cd7979478ce1cdae42f5d509eff11aa5b2c588555360d43bd4cb84c7e521569ff45945e22d39fdfed90cfeb6914348a26519545ccbb1fb)))))
(br 174
(br 121
(br 55
(br 108
(pk 6 21 0x1687ed9af01487ba2fc3adce030599eb66eae6ab8f3f62ea1a3afd02c4a82cb3f619487ba0517bb61a0b9105c860605f3cdd39f66605928b2049b2d79c6388e9279fe41)
(br 98
(pk 8 35 0x1cbd50ef9cc3ac4e2adbec3c6eed2d7ec3aedcd863c3855ebe2749689396fe9c5794f5fa3ee77885e6d5f53a744ed272876af25bc635ae1a4f022c32a2727b9dbf43a3ecffb02992f155f8e332e6c63181b579c731c1bc99089b4355fb9fb67db2e67bed0e961d0878c88a0debb22f92db2f7a9dce1bc93dbf7897806693fd7421ea43ca81435b210f030e3735f15e8f8aee72f2a76b81a222bb6bb0f44bdefd0b349a508a66495ff893c3a05191790ede11d97ebb79601ae6ab37a3e59117e8109d8317bb6d9379564df1db3ef236c192db2635cd1aab69c3d7c4e2ba9d1f1f805126cebbf6cc69b30be9fbe10f739b435df2fa25a18853d3a21636b8ff962741)
(pk 8 30 0x9b1ccdb3ed4450e1a392b86cb575f7e9791a83c3c7ff7b16719990c0dd6996216d72333f17e3e6d27367b72a413fc0665f7ce302157ef3362f76db2fdb3368bfbf32216d0b0d95f4241e76e95e1a2f59bb68faf9c31c5964117c941171a1678c80d66e4aafec954f3695d3a0ab36be4aa5c690c85d811fb16e73fc4b6cacddb37ff63fd5b163f218abd502e47daca33c7eb2dccfbb346b92020697176c871c7f6ed92d0e9d62c8736323f0e7b4029e06bec0c6d219b47d1243a3eff36e5f4e2cf6907be2f80a7596d512b8d565b73bbe5388bfa35db6cb786f814ded57a3e2f55b655f29c880bb63ff511b662ffdf123471a1f1d7)))
(br 62
(pk 8 31 0x172548683c6d68578e82e06c29246497abf3542c4a275f7e82ff8894c6829ec3d068fbdee705df6ed9ba430b40acf5f0874fc64e859ad71ed26d3c17ef82e064ec7ca74eceb1281a4e3bf4e41479788fd3f3b101d6f82d30587b82836ab3d88972c78d38104ebb55cfc52a168757d96254c147c5f496fa8317f8c615c6cf0122596ed927c75464e1e0bfbc4ee7426fddf39d8bfc67fbc925faefa75809128fd9884cf438b99810c378c4ae7628f82dfab33fdbf65b0f012124885fad9198773c078b01a1747d2b4ed912b693d660242c3defd2255085ca74aa3e176241d733c61fb1e496d937c62c29be4f7392ddb6c82f466c4a4d938cc2d5bf36f103035f7a4046f835bb5655c2ef12f105f7df1cec5fafff5)
(br 109
(pk 0 0 0x0)
(br 69
(pk 8 25 0x11f1ae13b1319ce6505fdc4356f2157362cc686dd3b616214bc342f21adb7f4e4f6c9bf21a08318bb92dfd39bd5643ef8234ebab5cd7925e24139b326ed5c7679bcb66fb161a87137c9dd0b416138e507ba337193cfcf147b8d04274ab129da506e485cc8de323323ee7fa8bef543f7c25dee82ddbcdae65e3df92badc68724bde4320eced10473664a36e5e5b5cd8b41a1ca99bdc9318cd66cb129af6c905ef3a598891e3999276fd44e789905c0c660bd7ed5257dcb532905736b8655b369782e78a3cf1c5875063999205aabd4666d2773abf6acd8be88a0c3bb284738a7df62cd7a0dbf210c7dff1697f94e1765b166f894167e97bbe6f7bda4d781)
(pk 8 26 0xdfed72a96c9f97d2a1a5f2243aa727924030b1c45717128a717afc17e73d63e55cb60410f173782fead5e7dc7b9cb65e6fb9601ef81a6af2fede33fdee0e66d96ba8e2649b21e44b163f2d83f95f70fcb3925ce8f8bede4f7ed99b504f7a75362ba55a585705aaf701390b486da413fdc6e7622102e3ce2562afcfb8f9092c069dfad91c6f79c8f21a23fa45db2fd0127c18aba78d3f5fe05b7e173779d5606f885b83d2256c9b76c92a65058b7e284ff77cfc2f2a7318cc062e1cd8515c4e9547daa254e9bdfa4f24b1673661cf37e2174114e2eb36c85adf82d1a0ba11dd7)))))
(br 116
(br 55
(br 127
(pk 5 14 0x519d0b8bfbeda6f12a4c17bae398b64c62336509db13)
(br 161
(pk 4 6 0x6795b3db4ee32784dc9)
(br 171
(pk 6 17 0x1723b1cfb0229acc83eaf7752617a068b6fb40a31c59d394e4616a1d26956dfb64b05cfb457aae2de76ee671c6fb1c05bafe00d9fe9db0d)
(br 166
(pk 8 27 0x32c262f96bb74df1ca2ede7b9ce3b5e43bfd3ac4de4dfed38fd13e09dbd90cb13378ca9549a369f5c9565adc46fe8ae92156f7d4a72dcaf3740eba77fbf89da2b994fced72484cb737c34fb6e8087315d8d3815852f8af29e4d576e085ae72dccb8d6c81afe729e046b50982caaf5e3a7413fd6ddc1069fe9d7a956cefc517a814b74e1ccde1699604862b8d3f6dce4f13dfd855ab65ac32d893cbe1a2e16b6396e43548fc9287a722557616963bf9c85c7f9d37eff359be32f731ffb2599184f6926fd37a75b4ce254b244f1c6e363d5d8b71317f65878ff39366c70b5ce9e09ee4b0f392f8177ee70bf1ca7ae22bd6385a0b5cc132ddb719d57616caba99ff2c23e0a1)
(pk 8 24 0x9ade4618d4aa025ab2e63a231c55ed92c7de7e2ced8de4cf7dec8d4cc93087f66e362cd7954c6642cd6f9e875e8bd6a550de40ac59be31ddb6f38e515b8bd6a6bfd5fa598376eedaae65c06d16df68c735dde98f3c14cfee6b533c1afe2f258f5cffd17e0681a31fa99762c96df2c77f0bed50eedac8cfa2f52d8c945972ab165cd8ccfb333ed5fa4be392adafd599c376c263fd9109eafefd1bc8399501b9c5f93c05eb4e7f2594ffa5b17ad5b5ae6c7abf42e43a72132e33b9209869dbdad5eb1cde7df1d39817cf02e9e326376e9deafd490263902e723ea1376b8fda3464addc6b99735e92a2539eaed7a4b1932e0315e2ddbae1fdb6e79c71729df7c119ccbed9ebb2fd23)))))
(br 62
(pk 9 25 0x1df83e9973535114c77d054f3611323bfb56e068986fcb6b32d08de624276f54096a3ec0e796c8c449db119fe0b1947c058b2cdeef8c504630e4db2d6e06b578f16316faa22f31605c6176afeaaeac37ec0e2f13a1afe6176db226d879be44c37a5cc53c59fe8f8df6b317c628fd9de49b03145926fb1632585b2035d536ab6ab8ddb8726ff4a2b39997193f6d917aea036f00dfabac23f6235a97adf19e44cfa035d4df71e2dce653bb7df18cc110834efc39acdea7418d45f19e7fa3ecb9515c2d24d8eab208bede20b590fdf32c4c239d12a84d66fa3e2f5bdfc96d91bd064c4f09987adcd66f026792afe0d33c84057b4e2fceb2cdbc6f8f905122af7587868e2b9b821312b2e6c2d378dfef8be0665e2dae76d85cf6c936822308cc96605889e0553882c45c319be9d56b32485ff75a197db71d385e9ec2b54be8fe2fa2d932c8ced88dac5f2529c14ef97d04a702c0ed17db6540b50b688292177d92ec2e2dc090c834e49caa249b2d42daebd21808959617625abfc9bfdf5)
(pk 8 28 0xca17e9d018bc9e464a1715c1a3389fc797c715c67224045f4417e59125300a49c64a1288cca0eb8f8653580a11c77a05a15f2590e9c65a1d913d3a25e08d646bc649739df311705d0a0a5409d3b3c064d95c5788d1f19cbe1755fe8cf1d6ff38d3afb77c9773a54cf6b0984a05fa469ac1a924b7d539c0e414eb65d4d6a1337bbe937ea54922b96f660100d38bd660d09a4cd633bbe9b4ab8c2e8f8fd8b20bf77e378434fdb3b65e1cb1b31cf18c63e133d72ce3a9c955f9b75409f6c2ed66d5b1ac4bb217b3ff41adc98911fbfc7394fc76cf6db427df29cd655da7b54e0a11af9c262aa4a09b4d7df5c6d5393bf7ea3e4329db524e4b556e53c3b642ebe0a7f)))
(br 161
(br 91
(pk 8 23 0xc5b29be2996c441946371e6d8b7e6fb334fbc6319a1cb62b899ce70cdef784cf314cbc5b1897b5879865b3ed9bd0e6a6618cef7af8c4268f1c4b6b53b6b713f54863f3b7664e05cbc6226b98fcb22990f8cf7a485e8f693ccd27e3cd67c724b936e6fbd5523f7f815c3b48ccb7db0ca0e15aa4bc15c3b79ba2f2992476ed44c9bf54116c5eb559a1c7ee4fb8fb1bf7a7f8bc7e0bc5d81374abb55da09acf0f6e4f218a6332da3c7e1ff1c87f79ef798f36f7af6cdd7f89e0557b42f5aa6c7e5cc8bf87bcc76e71d4c3b5cb63332e6c5be2c35f529b2d8cc866f8a67e09c78c49b2fb50bdb75cc66bd43a082fc5a1dbcfb5efa8fbb518ea9249be331798cde09c7d98b726d880924def7ab1d)
(pk 8 31 0x1976b81d570b5731f8e4b3bd7040e826f438a62e4327967260bb7d5c4c30fe3e7fe9249ae436b0afdcb70104ee32b0bb926fb64cbaa7d38621e0216a55ef55b49af6856da188ae47d59b53d96179b139bdef66d3e9af2dc05263a2a74a5486dafe093db308158b0b5573cc4af7359bc9be714d052af79fcbc1577b4d76a7bf9262436b92526976e49e5b809fd43d7a79aac2cbd2dfd46cdccff05dfcb69b396fd5fa542b0b2e6451f039c796f780bc96b8ff5ba4dce0255d993cd6259d1bec60be74dec5a1c7e7f93d26ed9ac635cc0b6aacce0e8ac2b9d13))
(br 183
(pk 0 0 0x0)
(br 166
(br 91
(br 55
(pk 9 23 0x1eab1da5ef358e18d4c262cb17bcfe6dcc7b7c716f63b4f38267ff04e38a6ed8b82f561f64dfa8bb16590d498c7099bea1e231d03bf6dd11b19bab99558b0e85c47abc3d45daac5869e6d5e2fa49c8c9ac04dd50f7f17ed2de76cfe6f0eb578396385317fc7318085f81dfc0bb11dbcbf510f37c9272da6f1d074b735a8edf69885976e6396ab4985fee9be1a22446e7158083ae7de1bdfd07d76c3a6f88cb8b486a64630d118e6dfb61708dbea97bda4fedd49b863133c8d639ea89112922621659d785c046b13690e9fc758f3157d47e6f996fe658990a54bef7924d67bdea4637c3c7cdba8ae62981cdeffbd107d7a9cf6c133b7c7976e499e3a5ed59db0d155f6c585c64c68703476d4b57f8c583874f37abf98b6f859732e747f4c59565ad12afb7c7189f8bf5e8c52a4e672de6f937fa0ca7588996ba4173969232483ad26fd7b3)
(br 62
(pk 8 23 0x6a6e1f398d1e2fa4b16278b8681cff3d4bf39ff417d23de6542ec58cb9dfc460c62e2dd7f6e73ee8895f429d59bc92226c71091de89bf5412f4089b7afd9be5b107579f79e8f1a9b18bf0ec5da8d679a6c4c4203661dbf50eadd0e6f37c7124b7d27a540d37c0e2fc64464da09fedd6ce130cdeb58e742be09fe8855fe94e8befe1584c9e7f8100d9e581a19133fa1c6a62fef1c76eb480fd9bab3327df3966779136ddfb6a667838d4e1cb62cdc9c5a1c862ceab5d40ef5b510a41d5e5eb7c29b57b169d017396d0ebd3cdbc37ccb3c8c9d6173759eb50d04d047de7af4b66ecda3f66233fe898b2d5ef64c7b1)
(pk 9 27 0x9b8f0b954be6232877a98c33b9def58e555cd3a7f96d1e871e60e6dc84741746b1bd05dbc29af4176f2d58c1d1fc797bba41e958e69e70d2f4edf3a3d04cffd26cb76e8ca836939c0b69121d637c46832bb7e42118b82e7e8f24d98a9316e7d2fe595da3cded2414e9fe8d6af3839956f4515f389b046240b3391e3acf5e3ff7e6aa18ae075ea9e6f54daa4ab2a26cabb72c7b5119becc9b15c5e82f7ecb7388dacbd0251b3727aa4996693139658683ab33f33ea484825eb5925fadf8b82e31431197daa1d6496901f7eb9bf2241d7ee2de54f7e7516b8b555adecc462e7ee822263efd05f2ce741e932deefe59811e6ff034336687034fdeefd2cdfed720b91e6cb131071f3f8e4a1d99664137af554ff0991f95119373a3124ed10137de72cfcfa09c7826160e9f7567f905db05b9d7a44a3e2337c6f9fa1cf37a83b1e6fd532cff73a77dccf3ec5d7b526a97defb588c426d2339fdce0273ef2b)))
(pk 9 30 0x6d1d41aaeda51f5b2fd11b9c9ef71ef1b5f81a1625011b45c5fae6dbb92328d3112a8b64dee77e88d5f8087fa4ac021715a0cdabe62de662d3cd62503a1a6b19b53fa1348de212bda7f0091985ad7f823e73648941984462b65de9b5a4fefb6e90f3c4204693b67f7341ad4570682c643a493cc5c035cb6273a79ad6f7e8040d4dfbcdfe00de834de3cdfefdab1bd56233672f57b0c129fb92d537a5506b57e875bf316b512874166fdad08d3b70d279275c02e0bb5268f1921ed2afd8b0173bec79924be87316902bf43a93b98b5da30c342cdaed928041d0d73988c959a75fde76c920d0b93c075b2ed9551f366f5f13d8956860cefacde433ef22b8ba8987919276b5ecc03d5dabf2d60dc10e93c7f4337a09ad125eb360bb09530d5cc31b35b997038c764740dd76393f18c7c2b027dfb8f37fb5cc66d230343a6130dac8dcb2cc4c6fcffdaf78737b85cb2cb6bd1738266b3fff403ed01036f42ef77eb64466357e8fb2dfc8d31396fc05ce798732c93def251b2fe3d72cbe3a6d1320c7eff7bcce1bf4fabd7a945c31bcca073184c62861fdaa4fabb33b1623419d))
(br 91
(pk 9 32 0xed8b8081817ef19c568d2da1d2a690105cb68d6e81fd9b4e392edef3102924df634cb3df6df96ddb1e5360b59557abb08dc31713cdb45341816dc15c678e3cb6e6f9fdf665989e744a2b69bb1ca27af7fde9ad05605bf0296d9e338ff299e6db7a9b43ad4639fe75fa1abef5366f96c926b18eda035aa1c097a86e67a8ab571d2c74b1263a79b7496db8ad1a49697eaf63c658567fbb727d6d4796ef5bc0aa590ba359b1dfb498c73cc319e6858f2d8e38eb7cd6ee853ed9dbbd1b7e38a6b1fd441f1e1c1d0a76babc172a59e6b3096db7edb78534b055fec859b1d4783a7e872d8b8a4c966f6eaf5fc726f16adb92ca62ee33f90a3d0fa41d71ee61a05ac75cc9523c5c7404966601846bbf1c76b2c964b89d1f367b90f21691522bb3f37427db87f6a334788696a336c401726255258fd7a3e9901b36b26a8fe3e10c4ea2c5751c361b7e4b4e88da485b4f73f1726c96fb188ba7466dd47964c2baeb9240ea575a4293074476392bb459026581a34921c45c556aebbdcff6fd6e196fb3)
(pk 8 29 0x3354fda4cc2ab8ecd924c65b0cde60edccddcf01b376a6bb554381a7e6f81742afd57598dd0de3a1c033a8d6bb8c9d6b2cc74b3b9a141da23b6072c024611a1d2c4d8680bf8fbdaff0da2e3a498f23476f3c35bcb3fd1db2586a3def19ae64b9af468536fd203f05a9ed9ada51a6f9f0dabd26956dc1d826755e6faead769b7b9fe8d5cd3ab329becb6a27d8cda4ff0192e5f314ab6acc8cedd8e37dbd1e7fbd)))))))
(br 195
(br 76
(pk 9 35 0xcc0e504cd3722395f3b64e15f2cedb2eade2a26f06e79e3463b79efb4e9bc66aa312f0098907e42131ed9e467b117bc55633b498486d40da9175906a63c53d9809ac9b0d5cdf6416af5e9556cf133fe52c26d86a4c932e93359b60b016793672e5b6dbe526cb693b6c94239030cfd4a758e5e76cb6825b865fb62636792416bb7df8cd43922b5098356644a6e11319b7899e4e111cc5e035492df38b0f2a926a2f09adf7c8f138bc7909984f53377d8b25bccf933d7d065b86dfab5edc6b3f5e2b8ad6731e1b14ded57587cfe8be9d265bb754631c84f0d2cfdd2d76c58548236f34f56e9e1b5d9045725b17b213b6be24651a3dba235d59a0d5eb5d8092ff312d9236d9e0636e89f6de53dcc4b6ead91ee411a5573668a73c530c158ef96dd7a357c6a5b5ccb766a58734980cf98f2d5b66f5151d596ad5e44f308f7c2352ff)
(br 116
(pk 0 0 0x0)
(br 90
(br 173
(pk 5 22 0x234677f853fafcf3cf362d36c2ed9ad522306db2b98ccb69a8bf598348213)
(br 151
(pk 9 34 0x2ea1fe93db90b65f22caebdc16170af5e979279664cb9860facb19a75f22985dfa429fea2e5c062f669db65c7955c479e19abf50bc85fb77cb672ed6be63c53bfc665b0ac38c4d633e2c53e7b71308af2171d9a2fd576955cdaa45d46453f566ae6310330bdec596e1ffeac5ae997179ebeea935b9e2dd4ef96909b7e7af2fad579257527371bdeb9aa58b954796c5d872bf174d8ced4dd09a08c5c8cf00c46646614ead1ed6efaa41326f3d880a1187466ed99dcbb8c5fae68f5eb65dfa1e059c7aadfa78854ebe53e58525e3195184578cddf9d0a7de08d6a4f1365909feab2192467ba85282318d1b287486432cf17f368f8756e16b9e17a8ccaad3a4f76c2af0969986716d635cda55df43b4a4d747f9250ed94ea8c66234ab4bbe9b21721b05e71c5e46645785f4e19cb3b6c221831675cc76cbc477a2999f1e35b92fb5e8cad866a39d0b7320667b2ea92f5734e8656f56678ce936505df2f45e417335)
(pk 8 32 0x2ac0deafb7edab4aa5ba236cbfcfbc5864cca77cb645cab6ddb2b5ed8ab7fe59db2fc327fde829f5515d43423d7655cd816bd194a9e6e430a559e6f6e855b20d2955d8b3943a6c3ad765e7ddccdd5e99279b1632295b09acc43b0b74f30996e6b6cc7945b70eb65db4d8bc67df0a7a27865d56a46bd05bbf56a362d5232678c992c580deab9b8e42b48c125416668f76cd2ed90a364c26185665b8ccbaef835269bab9d24e1db21d50f1786ccf65c18200f6f3d737b8860c2342a8cde72d2fb32e8f2cd6d36b5548861ccf9d668bc26fd6ccd433e88de460d17d3874235b7db64ce41)))
(br 152
(pk 5 14 0x23bded9c7a758e1327f6ecc840306d2d923ffa65c5e41)
(br 158
(pk 7 42 0x76d56a347b8f2db39f9d59cb7546edb168f816bb37c4615eb55b8731574f5fa54331a2fd1e152792485c65db333ec71ff972d6e6679881957262165c2361066ac843b5258f066f0c4743467b10ab2c9eb99fc85045e0158e237f8ffb219ec69d66261dba7627ff7c5111d58c95736efa1db28d19c6665c822f9d)
(br 108
(pk 8 32 0x24c2ae43247a08a5cb93a4eb7bfd730c325a1a7e8823a305b38839e36e829b5cfb602f0682b9b2c1b9a76c2e5da8c534daf5ea9b96a877251f0bb3af6ce320b7eab8b7d7da353a8365898cbbd50f02ef89b8999832cb3b79e9d1d3b682cd0748dfa173f4ccff5127526268f77ece9c8b8c8d30dc7393651d33ef44afd76c84fb1e33009903bba9d548737b80dc76614f9f66f73fcfee3b5058bda74dd8e23e1b0600bffbf5667a78446597c8847567f0eb47c0855ace53c19042e4f46b8d26d9d271b2e2f)
(pk 8 31 0xb756bd5984c82b98f2cd516cad4236b561714b675e9bc1d9b97ba563a899279a3c82136ce7844fe0242396af1d20957ea135ec385b5a8ff6fcf2321dea970ff7dbcf1634bfd9ac5ae6136cf7cefb2e17debb71e50eef96fb62f02daf8e50e791333b601374bd6f1abee023a7f8ff295ad383a14dfff637c7805f76659ec8727fc7d11a4c82dc508ed92eef4089e3a0ea08a7afdbcbf01ef7132cc5381419bf3eac88bcc9aa0a4ffcf7dfab1632b51799719818b29577ce41132cf30b16a343debdeb99dfcd2ac2c1a39830c8e867f426d905d8b1482c063213b5076cc9e14c9bcae68267f182deccfe13226665c5f3a1b7b36eb6506426f8079921416148901ef37a9105a6e2153810a95796197f2dc26ef80c5ee39b)))))))
(br 166
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 202
(br 90
(br 102
(pk 7 24 0x1aca736ca40ebd25ca35e9bc67013243f2e950342f3c96b5191fedb018db6cde81626e733446f925bb62fc262486cafa81bc67cb11081a522e4aad6e6a9064a56cf53d407560d19aff8708c4c82179d065fec93b6f30ce2c2fc3b65370e9ac822f71a3cc4c93e62954b165b3cddb0bf7cfdb3)
(pk 9 30 0x19e3bfdb258a4bd1a930997c0e319d212dcc26b2e81a6b65af4f0c528fa0ddb54d588cab14a1cc229fb6dba8aeb0d0341cdd934e92d6a1377fd44b7c8375cd6e7896b9d46d57daaa5fa4b2088db28f039922888d1efd03ea8e2a932566c2354efcde9cc4830e1ac609b52b9e416cbf4975d04756524398fc99eb53257ad9038d6baefd0f1925eff1ff8b2d4968714cde9d9a85e662c9352087545a51afcc06a9a73773c84ba55fbc9a978cdb223039669659bf33258b6214fcad8ff7985ea3d46ad0acd9e622fd6a13208bcdfbfcc82bc0324d37355b974c40e64cd2f059cbc521b6580e829b8529b9f34381cbaab21d56abb6befd485aea97f996422f0cc36d7039aeff1fe714aaa6ea53fbcd918fab68b864abc7a6c0e4b10b490a8d2e88c5e1b1ff8b2366a06cff19da197a8b9e6192ae03f5ed8abf51dcf046ba7987315c756fa8fb2d372100eff8d4d4cf53fd643231664d4d06d20deacd413baaa42dfd4ccf5f7865ea798b9ebae43a09ebc6c226e26311962cb2037fa346609f19e6b6db))
(pk 8 33 0x512c75d51b49bc469d7ed5bfcef9a764efd16590af41a42bb63894f9e330dded90b7a646155fd8c46755feac588f58e55bdd1fdf62dfe2f76c657a331ab4e5d76c370e00bfc3aedaf5f6232a8cd8bb98639e3362c83ae7997a2e8e367352177c4b5c7309bc638b39fe0d59b976ebed46d719d5836b9aa51ef71ff9efd6ca6a2f62cf3d76211df0317b3db39e6fb1947d633600d3ffd41b479bd379eb3ab194d45e524d85de33feadf9b16649c7373be892ccde32c5b13cdef5b))
(br 151
(pk 7 27 0xa1ec4cc4cbe72cb0ba75572159afb51d3b9217ecf4b32e7a9e1a133d46e67a92f4bbe2176ef4cf32eedbf4f351310733d6aa1edb9892eac16817ebee26b364de7d48e4d6efa74f3517b81cc504f52aeaeb991bb267fe62df16bd6e90a3396ab6ef8bf548bc0eff)
(br 157
(pk 2 2 0x3fd6af9)
(br 121
(pk 8 24 0x5e51bed56cff5236cce4eda5ae61928b19b66bbe30d496c2f235c8b55df7317f8ff1fe647115c865b77cc59bb2288bbec66a312b6461420be582e5edd05d2d3a4f3ec6b9785e3486046acdc43a73277e539aa8654a1e2f6246acdfe05f1f62cb0a409fec2acc0adf8f7a731254e87fb14f3de8536d90b00cddbe8aed852242ce44a4bb8c29df85a38a340b2e221e3de6e8db35182f1cc95f74dc42e45d86a33173ff68f7b3ef9f81ab5510ffb6efb7ee39eeff392141)
(pk 8 34 0x216787e1ab3189b40402d50e6854402cb5e4db2a6d627e0176b5b34bd18238d0cd40dd9b9036be1bd7319c2a83cf3cdfe1f83606dca6b3a6ab3f5c7f9b4fc52bd7e6324b21f73edf9a6d26b5039086ddb51aea9d01d15cd9651bd3b7b733c64d6de01a6de19dbdd259dba91c9999e1af72db5db349b374cad5524b9a9e6159840d67bdcc444e919f66583f606efe0cab8cd0f2f688a2d2841c636395f8379618c1885dab9b35440563a87b2dc885e626fb56a077f8070d19b2e74fe9c322899036ba6cc5a4a39e0d25fa99e3dfecf86182937bce4c2b53585bdd35df6db70d6599fea7e67dcc749b20aa4624f32eda17017ba4c330a5d7d99f87e6203b516de6390db7e24d4ef7209fbfcb52f1854e63ebdf)))))))))))
(br 162
(br 151
(br 125
(br 112
(pk 8 23 0x6adabf7716dd3b1f2f8b8a1c5e2be359eab0245784dc4b6505c635b291764e256ddb2e76e918ea09b676b4a3605e588f9976fa3daef7913b6a789e13c4c9cd38db7d6b9b8c690c972ea3e15d8caf91b9d7b9a6f55590daa3d18fbe2242a8b1623171cb00c75e71a79c169c171a77ab4dbf6b88dee0f37e8d25c0189ed54edd0502d3989da703d44c346c264bb4ff42fddf39ca717f244bfa62ecb893a7112f56bebd879d4cf19d1f73bf417ace0482d0569975b2efed02e548fbaca5aa7f533c1cc4d5f99721a4d8788d2a5f0b5b2095591f1bcb3656a2f96b1ee731493bcbb3c9ccd52ffa93a8527596160af9dbaca5a9df6091f15e0d72e8db9c25cb618e70332eab62d1f7aa5c8f914f6b)
(br 119
(pk 8 33 0x6b55956fda23c887ff4688c35a6bf5b2ff8484f0e3d58d454e233246c12efb16fb6caa4cf5b7eb4d0e440b55fb58b6d99315ddf16e36251183e46e9db8daa75a6da31c656b39c35d6dd37cc6b9abf4a85a53469571b137579ac3df57fc5fb8efb106da4bd5bd425b27ef7c3da27a99118cf63220273d46ffa1c8deea745fb8ea23d6cbeddf1911ad9b706aac46df4096b77d44a72bb0f0157c6b61e4bbd50e0553edb5f7)
(br 161
(pk 7 30 0x32cc25b13b4d577fc278d98c7a2f07db716b98f25f55dff09a7596275157e63136363d07d2ad9d26ba22135ffb5f73dd1f871a76afd079974dc8dad5f64f178c6cb805b5da51ff943d37d403e1ccbbfecb31b6b92d4e749eadd09)
(pk 9 29 0x1af551b3f4856dc650e756585fea47910151fab15cd58d0143ca5c49a5dc946f71f70c6d62f55a3ef11e8f2877bd11ac8fcbc587535939eeab9b9cef121c1ee49bed0bf358bc8503db76d5591832d6725ec1182f9cd1b25dad197fe9c795481e0fc781c83e3c5f6b0e47a36fd22358cfd8ae39d0651fda7f733c13b52fed392fdd90276a461965c2fed6b8976b12f1b5ccdbabde20788eaf74268f7751a42abf03d8b67bd5f6a2e708e75c7196c997433dcd60afabda12d300d6b3d49a322f73aeb0ab3e9cf4e196b1b1ac01a7bd41a870356e2e757e278d8b897e12a37abc9317e3665d444670c5e42b5790c429e8a76bf16589e4e834105e8d8f4bed6359955a1c41d5ee4268bdea2e22fed4792db168701fa6119b8d67aa265c2d0860a5f1cefd375113b929e72494a641b4d0e3265ce1a3d56d5e2fd5f8539d20e6e558a8bd8785a952adcf1bf71cef1a746ca74f6babf4dc2d5585fceb5797c3e13dac868d8888c2ff769ec906e7208e41e5720c2d55653196c8468f5825d834aa88eb2d5c8be4e19398d84bc1b4db25d0a88cae78fce62e3b68c328f43803e8d4e329797eb55568dafa542d0a81416e58b67b4c8d95d964d6ba6e2746e9))))
(br 97
(br 161
(pk 7 27 0x1317c39ac52d966b1905b42f4f1acb7313b0430467fd6cea1edc463f75aa4ca77e65b6cebab6a4d6a41ab8634e4d39cedc97c8654124bf49e6b0f80fd389ac6c31c934c7482f4f6d50f2985365ce4b6ea37899723cafd7dad4d18c1db4535d6442f1d5ee07ed4dacb89ffa6be9d31ac5e410928da5ce298149e873b04305b3b74bedad94f0c9a6961187edff1793add65c4109f5)
(br 119
(pk 8 24 0x255abc1a0793197db641286ab71940dda152484c499d4578ca052e80ebe0d6b06bab3a96e05365110abd57c0732871cc4d05bfefb6c8159edb9f62633fa2fe58579e3c9539d81aab8d1c949bf5ac61add96328ec2631ecd7e55807963b06a2f87553875afc0e2de782abed69d1ad749325dbe78926be921dc3b2e0c953597a06068a983ab17e54d4dad4d32425f5196cbecd6709f7)
(br 112
(pk 8 17 0x597d3a017dc8fd2ab069840d2f268becba4cf14fcd3710592feb1c785f98e6ce5e7ddd4179e6aecfd4d37437ed68ca630c1ba626bdd9e06af986f5e385e0e2caaff484e079764c66c9d5d3b68269d69c4ef702a10bcdf81f6a6fd9664cb8752fa110ec85eab8d5d6c58a5a2bd8b6355a4d96dd0912e2732e79fc4b2c44bea01766b39910f5d607c789a0e6fcbacb4989c9e27e151af5d36b)
(pk 9 28 0xc5dc3887ab9757cf797ccf1d735d08c41e26eca78dd6558f3ea7e68f179900f5d4a98aeadf0ffa6d5c4d32b57ab580e8f722200d0e9a291962deacd55dbec2b39794c8ffd0bcbe150723c0f7580f260358e9e483b24e9c951d8363caaef5620685d5b9c2616bea31e2ee9cbc2f5583cfb65c5397ed5ee39938ebd098bf8f23c762955c645faf5cfee1d8b5b20f2ab06bec2fcca2f7eaeb4e65dabdb21f0ec13018c997149cb103cae07586ed19ec62f4139ce72eafe918c2775a64795f90a55571171d061a32071cc985e9317e15190392e6bc3ad5fb0c95cb1ce90ea1f1ac9cab1783e0d0eb03b2d8897f7349ba1f3b3dc25e3f3daa4d5226e78547565997104bcb55b1363c5d071acc8d7ce149e4e4938cf05bb71e5ad4d377d4b632e65cff994e0f8efdc49b5be509ea67911785bae49105577393492272e90c38ba1d63bda67b5c4bb0c05950543e3ab9c2d211069342950293dfa65c1ad3e887abfdf977c4f147b9dfa3273c76e4156b85a3b6fcba27d2be1d8c6d2da5d8f08206320f17c72c94781d972a0348bddaedf80cba9a57e73ce57a3))))
(br 90
(br 195
(br 112
(pk 8 19 0xa7f555a4da4be6218bc36c8240a9371e540b6ca182529cd0a4e26fcbe49eb8c4a3cd58f91f0700ec347c2c12abf13a717c371a43f7c3120ea9acf0c4992342ca4230d9c4efcd9d377c57ce8498d54a8d45a62bda48633a5423ab77ccb90ebb29c5e32786b57e8af299d77d2649129c9d3210c4ea84d2bee0281c0718dcd70e744acb69279a6e6ba6784c93097a80ec51e9d77c03fd2e8d55d4f6b)
(pk 9 27 0x76d2e18ec162990a14c87952e877378323fecb2bf4836b21e75445e1e9917e1d8380e874e10e9d2a4a2e8ed2a85a638e230a6ac0e9a03b74c80f7a14b5b1e1290aca3d4a52e55deb2a16bea4bb1653ae364c9f0d44cb89b63ebb43852bd6951194788743d27a61929c76d61b0b8a0fe45f12e47fbd3aed18ba5eb3c65ba9ba1b923c524f3650ec4ba1db59a7d4fdf704f7c53bbeb9abf32e2eeab58959e61aa53a4143a6e2b93d2bbf1b7594471a1ae9cc22baa5b2fd30c1aa29d118076a53c3839a78299b83825a63b469099702bdc4cef9ea52164ec8c4d2da74d7564985f936b090c86c87558247affa4d9aa2ef83906193d783a74265b6b50f6a6a94e16ef8e3bf01dee1362dbf5a9ee2b2a08c4cf79334fbe9d4a9280e6b1184d743b5e84c931a04e0c0e9504d06d54ada8ec6bf54267))
(br 209
(pk 8 26 0xa7b519c345186fe93c073d5d655ce47abd2db8f9e51fe65a87a0e84a206f1d52db8c75cf16a3ab80c638545faeb67ba9af573e2433e68cf0d876c8b50d03978b687ff82f6bba329f8e8d7e6fffa9c71da8a14cd0695e5aa8c03cf5d5aee8c5efcc576ca1f5d4d457503b3c84a407a91099d8b395d61e66e03c3b08b54d0794dda872550f2af7aac72c7a3679c8db46c4624f6195767986f54393d4ff98e3ed8d2d59a0db4deab1f5799acf31c8d2da1d0a58e5e1ae75b75bd58b6fb178af6593ce45f0d038aecb84ad38c7468ce65c85ab20cecabda426d26d17d93ab72889b17ad0878e339c98612518b794d1d9cbf3018250f562f6c81a263d20d46ffb1672d9178b495a204bc332fba511874fdf)
(br 96
(pk 0 0 0x0)
(br 188
(br 62
(pk 7 27 0x1556fd7ab599c1a30c4dcef90ce76d6a75df16e969c302ce2dc5965cc841a2f3c33174670c714ea1c1c3b62358ed04da414293c3599cbe425d77d0c193bd210d895c6b01b56ef8bd6a8f1ac1d0faa4ddb4ae15ce210fd24279f56cbb4e35b6485ce2bb6bbe5d09b4a1c85d3)
(br 74
(pk 7 26 0x1aed55605cf214cffd4abdce30d3c43834aa1c6b19d4e415f16ecf4193c850b05fe4addf3014d643738954b5960727cdccf519781a0b70c53b5d8e358252a0b44dcfba10ad661cbb0cee747c572fa96b920727b2d2a1f01f48ffedef9066699dce41212ea55a597266a8b7dc54e0f8bc9eb1d96938d)
(pk 9 26 0xd64946a5d93da47635eb86bd75b843c6263e51b116d0ac58cfa9bb08fd6119d39816b0f7c2d989273d693716faff98c4e21d4c61c5b8f9da825466bb33bf365a1c85f5e5c34e8cd769b60be5b51a130491bea304df46c1a74982c273a6e856548fbd4d662409339aad94953124e9d40e6aaf8d8238aad1e5f139f7796bb7cc93d35b882425b887aa35f3be4129d16e161d9099db45bc6876714adcc5b9ba6aadc0dfa2f7e6428ef26169d485b9bed38ce5f248e7d036e7d6d27b9da6388ea5746d38246416492356e9821302c7316fa60599c49da6b1ac54d75e40299d4e4373ea9dde57c03eaca91f6aeca2569c864aed35a353cfccd567d5b9b827b697da4570fb9c0c5e95187d42d043fff370996ea969f7c46838d6538ce62459c928faa4a7dcfa6aaddff03087979eef247d6c5e5f1b04e29500fd7dca46b6e8d6676993c4a35b6addf2214315ddf539ef2ecf50aebe1f17e346bd716c8fa9df2cd099624edfa064f4aa35adf608dbfbbd82cd698eb0e93695d)))
(pk 7 19 0x49930a8d0e2f0693c4671356048a4673c9bdbc8f98c81bec5d6650e3ab7ed76580c299b8c79706e3c8f6dd56d91782486e3bec06b64dc641c9b867ab7eb4957d743bd47642e98a5a2db118ef7ab824265b8bdb487fff7c31338b)))))
(br 96
(pk 3 3 0x1acc26203)
(br 76
(br 161
(pk 6 24 0x19c95196e22136fc7263c5f4e955ab4c5bcdda42d4d209a7ea091eac67934ea98dfacb7896d8ba713c945ef79055f5c53ac8f153594e26b1a75f2f0c8229888bf04aae65d89a60f)
(br 210
(pk 8 23 0xdb9db496af518ad4d65d4d0bb6a3ca3daacd7fdeafb031af7d25e9c54eddaa1549960838a79b95c65a6b97148a65add5524795cdbb76ad9af55b99ecb86b071285d15d858a7d47d9a38adc07ba8d7b265c629ea5a1cd35aa3a92e982bab0a5f59b6a33ead4792fd4aeb7fc3ddda247bfe6b5d45326e7932e4baeb5abd4bc14d5ccb89b3703852dbd58bd52ff89bea3c896a8d184d03038bd758f38b2345e0f11)
(pk 9 24 0x1f651060997a304aeb5d5cbb2fd5525b038bd1e2756ecf1244c494328e4c47fc4ed1a0b6fa1cc5bbd70ba632ec91ff0496dad1fba28cd5cf5baeb52d32486ddc583bf17fcb62f65b766e0f2d579399f35d664b8feaab47a880c4ae7adc0ea92db16c41d9479ab72b8724368c070fdac19da3cd5e7698bc0f4e31611a3a79529caf0b42f0b39c4c09d38ab98e8dadff0b494033e7bf1b2d63d178f208b5a569d0946d30382504034dd1e5f7382d8bd210c77372b8d6a70f2db93c76c5b48af46ba8d1ac6b11b6ecd3493d4ebabe3b1081f2c398bccb9302d3bdd1f32b8c49a48d55205e3b7446a7273148c4ea8afdf362a30bfbf5d48846dfb5597375b8235b888773708cae538594fba837fc8221e431d53a929a33d89aa62e5c827cd34cd15739751a47d6a1265cb522ff96a3d7cb9dbb446226788dd625f2ea68c746c5c7867daea88aadff049642a8455a6ad9441fad)))
(br 112
(pk 7 17 0xb38603b0d9ea321dea5e77f742e2124eed1865794e4684b6a148d168c7566b7553b9e386ba4f6d0b4e4a3d0aa77386753b9cc52a750cb9d4fba0cee90af0c8c3188c6634851d4633399f4edd659baf0f343b46a75ce096cb715585a6e90a4615cea431f02d8d03b9d4edf90b6e9)
(pk 9 25 0xb1cf0cc30736d0d31a5445b20910b3ae0be4a7831290403b6755c112b735d53a0c71d0c17638531825390acf0b416072e8579c122fa9c4a0b9d6b085a707d5f97cae5381fda2bd3aff94ed315ef904b18c73730c6773f7cb1ca78f55b6bf40e094e8bfdf3d58658edbb6b9d3a58e64126def818cf63c28c6786b1c536dcc2706adfa0704b0b370bf46ef85445b477d7c3eafdaa35b062377e9c42f3b103e2d3b29cdd5d55ee90a328c81db22320823b1267049d9626742c76307cec863c425f9529d3a1a3f69c5e17a0f382fdd0b0bc2f63ef882338b4953feb50b12edf70ce19036b5eada2ba6ee7278245e8f31068994e32075cd6a5f705f2d97ee90c2d68f8af05974762f15d2a17ac72504b7e42d909b5ad2da19e6e498d3680f4e13fbe2551a0cd6cb208be67093074e329d81f27efc6ed3a0c07338f2afdf21a0b8ed1e19d8b4ba538ef9ca3539a7ce8533ca76b6aa12c738e0e31b86f97382485430cf1a13f1)))))))
(br 127
(br 161
(br 179
(pk 8 27 0x8d9b76a89a9e17d34bdbc2f7c336eec107657ace72687812b17b856f0dbf099fd34d72ec17c3ceb1e8dea95d7144d158c53adbcbf0f25aa6d19148ac46ff73f0ed149ba4030bcf2b791ea2e99cee47be9bc58b039d82956a989c8bf518f47ed25f3e1a8788adef3ab914fcd34560a16b1f4d24b5d15aae70982d1bf9dac76513f1e73acd968c79d5c3cc3943d146f6bd30af49c938e6d5c769aa5458bba738602ee2afc052bc2d659e2cb138ebdcb8e9e699c30780f151bca72f57ea3251beb581f1b04ae18bc126f519a71b658c10d76b14a769a36a2d904bc6878304e4b09e6d34526a8795851a7b58942d3868deb84a8d8994e5d46cd6bac2a8ffb9ae309fe94590e17a36b9b7a8cb6e390f44a3157dbfe0b691d98b3597)
(pk 9 27 0xb511622bcf48ce66fb3453db9345aedcb545ee863b48771557159f87ad2de1174fea6ca595d4c8b2d80c53a31d4cf5e188b65c79b69ba7e0e07c24268380db25ac51b3b543e03b1db9b7619c81f65c0fa2e91d9bee65a9ea6fdb98b3f1e4dbeceba8d2dfc57217ec5dad80c53edda463a360e1fd5cb5311307639d2f78a299a534b7b21fbd5972eb01914fc629a17feaab84d0f055e1e748fcdd2fc5332ebaaae4581f890f7310f96bc92b38af159361cddd52d53c095ac5149bdff13c8bba62292d97c9a393abcd7596a46c27d429b2e5a96d52b98e5be4d137368789a04fa997151bf4c3d717657b25e62cb6ffbddead704b4c3047867aa1e1b2b5df315784e756e827076e2f0cd32f3dcac3b17b340f9ebd5ad78b5c5a9a03a87b0ca1edd753ab8dec5a1c122f7a9e1bc6eb0f23dd2723871f50d782e3b890c1111eb1768713dbdb253d0f2878987a7e6ddc4a73583c72560f8d65f3cc9a3ff71ad4e53fbfa857a4128b070ed516d34628c2fb5a7158ca3cb5c9a1683933a16b5b6b8e8b4f05af0cfe55ced9a55d88f4a61b5cbe65d6d60b697b8545ecbd1))
(br 140
(pk 9 38 0x1e409bac9a0c772da7f1ca899f1e2fd9028ea3c8c63b22ed46322c7926b7d4e60c7a23cdd6130076b4e778de0182dce761d80ce69c5fee3fd3196764f458f8ef951179c8b7fd2a2b14e90c97403728fb9f5a538a34fefea4a82ca76b73af8cba885f1e3f6c8ec7a1dbbdbeb5a592f83cdd0197cbe92c0be5c0f5d6c4dfa2b96b2cb2db3aea3222c731c975bcef158ae1561e38b345227ed0526f72be5aa68078acb0b34a2e14a737ee75c5f1377f3a37b4dd673eb4dacd831cf14c6298f4ef159351efe1318c2bd34ec5aaf934c264aea46f6772456a96145f5166175a77ca84d3bc0e2dc783aea4657c3b050ed398c49879489cf7d359164a9750775b543b8bee14ebedf98da48b6f8533f4eb5cef269d40f92b4e2b028bfaa2ffe18be76312268a55206aef37de5cbadcb11f69cd6ad5edf53a298a4c5bad6852be857bbc760f126c52a151daeb0e6c28ea42d71af2cd75d03c6b7f22cbadb3efdad8f9100f47854ac7955cef236ba4d47d968a0b12d0c0b3b1ceb8563cb3f7e0af39ea0ac7a371a397f21056e768ef6d05955e9764f614be8a3128d896763f6fdaed32197485ce4e2fb2daa779649abac1627216d49f9)
(br 119
(pk 8 28 0x884d3b13af965159162abc4e2b5a8be0a64b716fa499511f227e149d5143f030925d3b5a965d308b0fd52d476971c98d806092114d9a070eeeb510699ec6c58fcabafab64594e059de98bb87b7e1104b349e2c9dea845bf8a1d93655ac8a5f1b53a740a0b296c9a359629669bd854c11fa3ec3c5f4f128be9237b586b02e5a5d85acd119791f9869546d9e762fbf8764f7782315e0d07d7c5e9529e367f1569892648f41dc5051480a9e6b015b51602c68d68601525a73a17b4c948d22c9f963bd6c879513dfc45db748526be6ce7f22c575434e360e4b678f4122f36a2c578b2df97cc30f8c60a230569c46f3d734275f11e22a6a8552e3b2f25921d7c3f95117c524434d117965109236ba2bf5)
(br 189
(br 70
(pk 7 26 0x52678649a76d244622a07dee7e3a9c9720a8150c2513454d548adbe8a4beaba8b0a64b3f5c971ee479dbf18c1e149e42b490478949a4fa325c9e80f6ba2ccb055ce07af8ea3cb16b318c5324923f778c91c9facdefa63bdf21324a4c8b26b4d7451623a855bad2931fb7e4e3674cf7b519738f247a689eef1975f1ce13459f8cbb3fec779358b2c3b07118187eb395)
(br 77
(pk 7 18 0x45632da589c8b50f5cc7dbbfe47919ff3453a7dfa9f69a41ee884d7ce134c6b5221ae547fe22b2d588c8d6fb31c4e22d3ad91d8f44ec2b90cb087a3b8a46116f1fb34f3a75f2d9438cbc9a8e9822a2fb63299cee38974ecb418ada49d598540ac492272d84768d345b90d)
(br 91
(pk 9 25 0x16a3f5edd06b65358a6a278623e838df1e39fb3edde3094bffc71c76f038a6ae3733825fa74d37d81a5317f07d117544e9527b2d062633cb5298950e8a33a6d94ef7fcf0e3631b10fd781bc73d18c647e84faea631d9b5a4d15871fed2de1863e39bc7637dcc54dcf498b3f8f134640fba0deafee71fc11c7fb6eba987c7798c0add15e680e8fa2319347b9e1da93ca654c79168a26b58c64dd3099f9d10d2236ede5e2d74d149a31c64decd037ec7900e76ef6e8bcc5ff30a56aec0d5a935a4df034f4de323b6e89e5e144a66f6947e9aef271c531e98e786956ca62614289ee4b3c31ce714cf0d3bb701e5edea21db18c21f23e4fa87f912c0fa6aeb6322dd3eed5ea187edbc067203991fbfe87679bb260fdbcbc2f3d3edba1542877f22ce556c1d5342a1e9903b2ce5522f1f88b1858d14884a3be5527d5b0a7ff1e1171e2da5bd6880f43ad49acf25769c9bf8a3d1cb6a2cd979d966d132d5adea1a0a9673cf5d69307daef5318134f778e494cfa8a3bd3f1)
(pk 8 27 0x192d91b4d1c36a63a89abadf96b1a8b50d17b9c0ea30e27159442bf222c157783c35a649b6ad70a89cef423752a769d14cb28bc2715f703b2ffec7bcb8e6d6ae326fb35ae22cf43adad599897456e5c4e5adcdee3b0c9e417f8a6e78df1f9fbb68e1ca96463429a7bc389ec24a936355488dfbe782ac48defc8d4841e78bf303dc8767dc3f2e44778ec2284f14a8addde4bbcb117477ee490ac9c3aad81e4ab92935c9df1738847a762717117c98953ee369a27324df517fcbe8f20317b54e51422648b6b21c92d701b3c2a3221f9499ac56a3ea09572e6483d6d0e4d139de9))))
(br 176
(pk 0 0 0x0)
(br 203
(pk 9 22 0x1cd1075b268f5c49148da484e4ec1a1e5140e09fb1a4ec2c6f46c464b0390ff63d7c520cf49203b587612c60322c877b975cbacc9c8f134c5ce440fae0ae0dce87259c30b573038f4064583c5f9e870bed4d9c9ab64b35dbf8a47c7d35c12067d8e631858441c632cd34f404c38898daacd0591ee18f5aeb2457d8bab61cc7a640261c7bc105b55268b09ad9118f1188b178f406126ca63876160d2596704454065d6a9641612a2d6a32725205a7645a37f984f4912b34525d03cb6830a877af1f23c6306c0f4a986760be2211db5fd4214f2cf5cd9a6f1eb5df6a2035d47e29b67182e4a288b0f5d7d15d46f4d14c262d97ecd07df6739bd1b0d0663d8cbaca3149ad66ae781afbd9c88de636bd5ca246c881c6332f54b17914f535e368701768559a73d15f8f03b688787306b3496f5379c341b2d74fcc3ac389996955a9afead6359f9148b678261a4b2a58c88966f2365e071900dad458b1f91bf51d83c31bee36d72a6290c8b444d3f0f6ae236b6d73cb108b2f06a3c9622d8c8d829bf3d498453ce4c555cb621cb310ab9f1a7)
(pk 8 29 0x289dfc9378ad1b3670d679de26225f23497074e8b3b479739bcf18d91b5d10b58de427645f3e90c5e6dc1e45d53c5c89e8af53e1b9cdee24db898bd2ed06d2d54581a5606383f881ef569678a62b23c4c5f43fec5cdb7fb218a69764f06bd476d28f02bcfad5053ea8797e1e426f3e90cde72a2d517814533d7b18be2caaec41e5de3fd715cba316b109ad1678829c87507b54f44e23706b53bcc63b45f732c0f229bc5232a5a418ac0d9acf1f85414fab5097d4158732d6abec407c6b69084fee1391f386c45607ee2194844ddc48dfb81fc923dc94f114f2e4829c93931b721cdabd6ea36fc93791f9)))))))
(br 155
(br 121
(pk 8 28 0x1e17b6986fb620fa6eabaf5ae4d6d03cade24bb34078ac7e6535e25bbd14790bdb49c39a78312e1f611149ac44eab8f3a44bb68f35f5989e366ddf80f49393ee1687bc6c4ec2f16b3965ae2b96da45669729d5d0f73c4e72cbd84b6cd03cfb8d89f9c72f71cbdf6a19662f6adeadc5a5ce9bbcd1b457b935962778c69eecb6b3b716fc2a8d3903dfc29ead842d510e4d39cb09fed5878ac79c1b5a61a348ba5087d8c25e029171da6c6da309ed396c56d2149e64b1123eef1657d0e31fa84fee659f9f714638db4b118d0f32e490b)
(br 116
(br 119
(pk 7 22 0x7fd0e832dd2a5d063ab8daf81c4d86a0ad7e66ea83e1ed10b78dce9aa922588aadfa3d2496f2601d3a5fd58a22ed8d1bc3d296ac97cba6ffd5596dff24a1c7e9d668172ccd778be95b9bf52d26dd630399a5edc463b8ed30758ead34f8da341f516d35b2c35b0cab5f8a55a3755fc2fb79188b11a1)
(pk 9 30 0x8cdfb34ba2affe66b98d92472c313454cd7788b23da11b35af4411b5eb9b6bf9b42c3feefe89e0f3ecfd7d8c5c3a2ab99eb631c0f07e8bda3c92c4617bec0ec60546c4d37d58857d81d4445c711ac76d18ee77f18ba28dc389a05b989e9b5670d96057e80d8b3c36d5eb6e2fdce137daaea22325ac73789a7f9a7e855140ad7f519a2cb14d2e6c63d3f4f26be58c5de6782a9a3cbfe875f0260777d12d59e467ea8957578a678d715c83da28b33deaab93d088b2757c2627bbc132f0384714dfb917d8eda304b593bc222a5d6dc7b9a4e81e074ddc973d12bf72cb2362651420a79ad9dc718e6bd45736d17e9babf58ee703935fc23fa1358b6a8d5c514d09a6ea95588b3c84fe2cb0e0abbcba458750bd7f68bf14779bd9e8f7aaadfb9622dc9579bf6c34e11abf039aed63a85a45e70594e5e514584aa7eaed35574da6da2be35dccdf977f44583c3e646ef3693d164c425cf68848bf8d3da237eb7ea771c26e7019acbcb7134f2c5f07e69bf13ca755bfaf8af13d0875b98d7a60b22ed6e2078dadc4e85a131e82f54bad670389bc13fb6a9c5bc6c03eab59c165d2fbbc4ec5557b710a814b651cb398d))
(br 163
(pk 7 24 0x6b84dd35b5b773e99f633b4a7563bde2b65a72c89a3591051158cadb2d3a294ec6e769212e8ce07bdc4dcb29e3db7a31aacb4dd68c631b9e2ee8b28ce791ae2b3258b5d51a3381e3d7c7915d6036b47913ad9b717e1313b497c674598b51b915774e19e6eb1d759796ac213774c261bec567265d43c5e53a2cba0796c06273f16eef)
(br 166
(br 108
(pk 7 24 0x39196b7cd47c73fa43738b2be46f751e798db98dae858a6da26d457f1f915df1b4697cafed460503c86d53c3234653ce755fa0dcedb9b391b479bfed3aff47f4f0a6cd1f9bd37d70b74d134ae8865468df6371eef21ccf9b898dea27a36ecf31d147a36ab6ca1ed99ebd26a37e82e28059d4dc9db3db4e3ed35060785ae7469471441d385b6e9)
(pk 9 29 0x21d9ed9c922bbedfa37b6855344f079ac5ba371a3199c5f5936e0a19d161bd1bfbae03f488b3f1acce8dbec4be71af4c6b458ad8b3bc92611ade62eebfe8d7456399a338a575a3dce266591b636dcc73dd1b8d144a7373dc6f05da6d09a119616fed20ebfa26a1cc28a937be5b54638c36e345a48461bf8636ab6ff73735a673563483da19ac3df9b654865d5120dbc4d77a7adc5f5ad3bc7e4943aeb59ad8dfc6db3a344f4591abe779f9d1bdc1f4e08d4f3792d6e8a7ffd49815ce9ba8c92cb0f31d56e4b49b9242a0dae5d26e92050a8fcb66b8d84c46cc79a3d32e8a45bec85158f35bbf5b751fb879c6a8e88b70c2b76323663b710296cfba301fad015e66589937512fa49fc672372602fb99b06514fa7014f7798eaa2d699ab66119f6ce83fd27e62fa2bccdb46d7219168508b8373a36d2b1da64b51d386f53abf42ac70b5ce7dc6c655191e8a07b9c56ab5823cf8930dafc73edb689f6c63cc650b57af76d1e6630b03dcecb5990d46a2d39a6696bf68f7ba28ada7fa3f8c6f36bc6b9))
(br 199
(pk 9 28 0x7bb7dc176a3d2a5b84c4f2f2fb2c299598d639fc636f73d38790f25fba4b0f25334f7d01b578537867fc53d7653a494e5f2707cf72bab29c06570679d7ad6d8d906ef012df57ba3d0eaba54f0d7ad6b7d73acc071b1ed383c58e133be9db89bdce53fe9b29b4a60f8bf3784e362790db299707cbee71585fd82994b10bc53c18d71b01b57d588fd5bcd2a46d8bfe77ad85aa7b68be36fb1fa1cc2dd58e3d29cc22fbcca6b373b908de7b6e93ab3909ac729f9cfe6f2ad6e46cacef8d13d2619c9a87836e253b782c8377b59cebd6385ae71defe1defe3d6316eab37b9c0a7219cf5ab835d1bb4e7faa1e5563905f56a318eaf4f1b04e34169e89bb70a7fd2df4cdff655ad8533f3bcc75c6b7ab9c9efd379b5de9316e163be8cfe16d10739e55adcde938d85a2fdb758e139e96cb562a23f01eef73e904b5ad38e58416d5f1b46bfe3d0cf443396eae27f46f68c3fa77852728da54260f8ac6731a8d185fa76d3fad8670a6b707c57bedb47e3d1c93bf456595665b7396544ef5d9d)
(br 171
(pk 9 25 0x1c702b1e45b45d3ed3cc3cb5859cca7076a6241c51166f369e60a8add6598e6342807daa78d885079861e77511b299b7fe6d87358f41ea1dabb516d34281e69a184e8d986b990cac7995703359f369c531b91cca9e6d301b6fa486392b2d6743cae96c8d838279b9e6d766b453780ca66320c0ea94d0f5bacf7abfedbabf4ea2c2b396190eff97fd80eb1c1cc1a7b77fe5d1592c6382d26b9eb8b7038f49642ff81e72930a80a37b930c0e8db8e4dda6b8d19c8d390b8b712dc33858c715e9d46a2c6c5bc991bae46fd89e1f2341e469591ac316fa4c4628d16e9627c18ac95930ba9a3d1e42a269c59e46ffe8d6aaa4ce35b90f4672148b1e4e457a6d26eb2db741a2916fb4e854973915fb9f66247de60fa729c9d4d3ccbff418efbe383796706531e91637b43cc2ae50a14fbd709dacdaba33829bed0bb3af3860fa2b6e5676990aaeabb17a153a074581e7e13cadbab1c33937f77a97dc1214d3f62ec681e14b10cf3a27b92f4be3618efb219345eda7e354e456c246cce53ee964840f27b69ac5ec37f)
(pk 8 25 0x11416d2ba98c8b0d64e51b5468145b9585bb5c512e6b7b939aebe246fbbd06b56b2103b492d06e7028ac263907a4deef31acbc0a4260bcce8b73b581e15a205158531a25fdcdfea1de973cdbf1e622ccefb6b17333a5da349c2f6f36e561741e4c298b7fb83691b765b58546b071328c1e4980d15969e73fa6784c793cd262f18e6371cef1362c6c235aa1569a2f705939648d2f15856e5060546e6e07513272781c672682c7a1c8cf451647c5029bd63ae677a0f6d38499d46bdfb2c078d9971a7e80dc8960a2de6f4e03ad5087284720f2ee93bf5cb1d3ae73903d6a393be3646dacb2fe499efea6f0f53981e3bdfca78d89a9be98709b377a97d0a667739fc074581ed746da4ef3f)))))))
(br 119
(br 171
(br 116
(pk 8 28 0x1aac36a90c1645d9797e19d7a3e049e35914452e39e11819bd25f989a6f30a3663ba96d641af2d1b8b4e1c61cba2e93d2a935392e753f454cb04adcfd46e3487259bf4d05e688dac92a7565fa8de3b07d1f6a89ad62fae8bbea39835c6c25095700c5337fe6dcea0b8e6a741f35a9fbe6151da46d45371eb1762cefcd6a872e8559ba63c33589b965f36c693c09237ff2604b6a8fd43d30b2d1f31bfe845b809ae3646c3a2c2fa9d0e236eab3bec5e5ccaff924b8b7062e20b30b348316bf63646d3c61ea8fd931578c320d7c09961f6d24e35fc786da2e89ad5fd0246fa9083e157916a731b4cde0a453f)
(br 112
(pk 8 22 0x55cc60bcd0b40ed5e458f429a6b4d1666838ac16bc33fa344b35f9e6e9d889a717f44b02f36740303a359e45ed29ca79d1db6d12740de791838a2d1f3f9ac8431e7c68ec241598cdb570bef91a06adaf73cdea4df4daaf548ed151b24fafe6effcdd221dd171d0e786de12dadee0b669fccd8d9effa3184838d3b099fff29deef3236098708d085a75147be6b7e908c6cd0b49e078d9eb141d5e1ed04d78745bc8d84870e9d1b4592b1a3b93)
(br 109
(pk 6 15 0xb025950609454a9585b630ab6bf3ef853a5cac52ebc9e12ade34d754ec7ef1b2766e2ea2a36a9ffa34c3)
(br 102
(pk 8 25 0x4e8aa35ba956f457eb8e7e9d87ae189b9a9308cea53bf59a0ace90c182d2983ac766bccd2e27ed392b3a426f6e31b00a95fd22c1c83117f636d50b4869511aca41ac494f3a9534d16379114c0f7a09c4d8d965028ad15a64b17fe8580b5d4e9bf688d11bafdb892e8b5d12ad40b2737101a6faaf5237b72741c9546cec231424116d67ec7dad116bef524ae9aa8db4c92a313bfe236fb9a8a129d8129c0e4aed00a9c0e8b7e8884e05d3b862ef04259d659b412a74aa74ac9d8a3ba238609128169d6935d3d5ad1f197450e84fa512f6e2056d356e6076dd6b4e69a4c5ffa5114c8b3f0b6cb6da77cc77df)
(pk 8 31 0x8d25c5e3d5ebbe492183e9527b542afa757e7ea349ef0d06468b4fd0792715cdf7fd9a0e0516de1bbedb80f2646c94ec7fc16d622c66f0836b039bd9efd3b21bbe2f12a3424058a1c76b705bc4d1c31d49c2a2213ae97c9f068d09c248c49bbefb3c35e90cde9505b57b3c2ad626e0e634b2e8bd1a230b4250970688abe69d821dbc3419bc441205ae88d1a8d875a2ed0a283678b6755ce9cc6afc5c41236d14329d3ca7230a94f1a38726d68b3f412b78fce1a0c760f8e1c530c5def93c85dc6c598fa05feb596546810b25d2284bd47e4330da649a2826899e5d613f4a2cfa5d1f8277e45012308c4a22e9d1b77c141da9e3661b573405bccb261270bac21b6bcb1165d469af4aa285a0946c0a84afc12db3a2b)))))
(br 163
(pk 9 27 0x4bad5fa3bd321815c715e9c52156fcba4f2f9252a591e8ac7b94e5f2ca549f3746908be6161596f767b58bc5befd1414756d3dcac1245b5a9a3196e8a4f2f8a52a59fb11acf4d30b5abd0766ecdd3414059d5d604e9cbf18dbc9de24b618bdd4d02539d456150b56f6c92cc2130162da69d21055d0d74e420295454ebf5164dc324ecddbcbe89abe4eaca26fe9ba769536a58d4e2fb9963a9f910c86f58905389459ee57a6793dc76ef354031a2f0b50611684babe215932f8222e968bbb8884ea458fa469d8f53aa700c32d853d596ff3cd5db867f42bb226ae9876be921d809aad6dbbed2a5f4f34cd33d7c52d916eb6e93c753ec9a123d3c9154e398d62a3f0fc649ad34577f88711e7d0a7dd1a83600daf7e0b79e2bb2d366f4e7ea2f4ca75d04c716d359645546616e94ebd6cbec7aa325bfec59849e092e964c677dd622cbc9bcab5a5f4527)
(br 187
(pk 9 30 0xfd012c6b5011ff7c9e420383b5972c2c1dfaafc0ffbd3816ba49f5bc6f09ed36ece9af463950b44f1d89e9af714db255ff42d2d5bc6b5d7a9e19c76313c1f3fef8771a35a1010bc2ba9c7eb5efa34942f36ad848124df6975964f1dce869fab19bc5609a16ca74efed4abfe090b4f0d1ab7273ec17a6eb54d37d0ebad8b4996fbe4b21593dc885e6315b2d9e179fad3165e39ac86abb2e838a9f696da8b5072277d6cdecfa72d508de126d31928d3a78d32c3ae74efa7486cf6e8adb26f6b3a6e16855262546a786b3862b8fd1f5d2781458092295179860f85afb5a96c05fa4f6dd1afe1a68b0983e3d27997fa595ea569cd3da02c28c35f24fdc63257fc7e7f01c773a2b28cbc63093dc9e283afe9ee1907228d21359cec3b0222d3c5d271f96dde49bbe16854ba3d4250ad45a80e7545b3c076f4eed66885de04c69df4f0b5594682c92df974cba7258ca936bfd1f6b26d3d4685ad31de8dfd2d986ef9d93747c4f36aeb59de3f02359865d2d85993cb32e9ca73abbe028d7ff1)
(pk 8 25 0x7ada935aec878a7aefd14fe66fa8549a4f194dc274e873bec65cc083cf7fa996bb4cd3f135dfa638977f4d6c31b584863f5d96e802fcfa334ef524b4dfa2f95e158db5453fe8280a7fcb0b4d58d14f151bda3f1ebdf02987648a1f09ed65ad3808fd165cda6eff116403ee7793d1a0522c7baef232dbd6e15249e1a878f79585d973b128d15e31818d857b4779161f1eec6a71fa340543c9e748d8245793c2a277ba1))))
(br 115
(br 163
(pk 8 25 0x31a87a28de2689a0495148bab1579eabfe603ceac59921580993bc6f32c081fa63bcfc3b02cdc778a822e981669c34351f90cd7d386fab3b6c8f49c3b128150d79c03d063346cf1eaef216b9d07d17157eba809d82b3b4d09eae3a90b2c456c01e869d3c5b88809dfb4fe319155fa3c066fb16113f2ffd84516d327b6b35c82d0b7052273a7b4d965b398d08a1aed35848625511e93a8ead065bb934e078fb1145a72b29c8db1f5c2d11b4fced914ff6ab93c6fe702da77b1)
(br 179
(br 112
(pk 7 19 0x6fd69117ed5e113d3ecde9d6cfcd0ae3e41ecb9c221977a283883ab93015aa8d0ef5f4cab0bf1ba76ca79aad30293d0876a765aa40fff9a6078edf61ee6f7cab26e44ef193cc85a60bda24c84bf4e3cc1eda753be8d5bc8ea5f234fddd49908aeac65b49cef9df2b4681ccb8d825efc99ab066abbcdf0b5ceda2bb1)
(pk 9 24 0x2222d1b951c42d15dce052db4ddf1594e33e9e3608b1a113ce64ccf5f34c4ba3778e527c13be792367221517560f228142a5b698ac5777c4b6bd38580f43a3e2b8fd965943535e8d82cef1e7e47d9cafa2bbe35dc9fb740a766a8f33bcbcaf8547e4f4aa4d968a6ba122d1b3fc69668fb9dbf3fa558b0ab4c2e28dbcc7985c73f5cef1f82d979a22c9c8655f98ca896df2d301a1d8799749b54768d139157c56efed1fd1b6599ada2518e45a9d1a4f3716d34fb097e4f91ea8a4d570b68c25d69cfc7256ace3bec9c32b6fc481432d3c974ed78d94e3289546e713a4cac23ba7d8568dbcdba07184f4cba4c653bf344d62ccd51a78fd43a6a55459a786d917e268a445847bf618ecd3f32e4ebe245b31856ae318e21681c39b5c1e0ae9d2a8af3ef83189e9db2930a8fc94fe050b5cecd2789bd588b9c2dc8c2439c8f40ad676cb184675934796b96cef8d17f6b137e420565b5c79b0a871facd1f659de9e46c5655a2d7cef9d877916be79a9c94163953b5e35b44e4d5d))
(br 112
(pk 8 20 0x47c2c9eae29d679815748b37d1401ffa0dfb1b23ef5269e71a3791b4d0122a55e625e9974876a4296b9e8aef93c399bd07aa46fd42b46d103c4f93a71759a25a6359b4d1a9545498d35d8d8be0f871ab3729d34895735d0d081626841f63ef1fec399596714852630e54fb38f9afdef85c4f5b88041416c68797d838bf1b3b09e28d34ac868d46c4d8a6a9e4cb87355be79bd41ba715d881637c18892a2b3b513cc753117675ed)
(pk 9 32 0xfbd51d4b6d9db42affbd5fa3f69aae9346c636d06d2a05bf8074daeab90a280a7ee423e632753aae80fa86ab9abf02a37370efb1cdc3184b276cff73777c1b07c0ac7039f71b65908143f798942c06b14025c5260164e2ba8a4c71129e737da760c27277ebffb06c0806cc3ac5c4b2965570b427da43f26d0595f30abf02cb2b2da55ff6ba4d1b3c8f315be4b2f51e49ad777c053c8621c7bf29b81401634577c3fcb3081c2b665937cfecb13e544b8a056681c045c5ba830a2c2d9fecad343d35a7edd45f51b74d0392ff4025b87a73ed15e67e8cb57ec23896d9ef502b1dc137a0c598745029581c962e34e4327af9ae15a7abf1af4ed54396c4eafc1be39df6f7040e61c99f66f1e8bf15aeb305a540e442d16c7ef5438899709ebedf7e45f8a168163655d9a9b9140a02dd87722fed626d3f9080a72cb6b8f25f7ebd4b6a2873d5bc44f5076d4985ac6343190bcd7469b96fcf3112368486a746bf5ae8b04a6ba7ae66f96a56cd59bbe6257f44cffd6300c6faf9e4cf698ecc7ea16579c68c6443bf5f958c63e15fa81566d3873d4be428b0850a7e0f))))
(br 163
(br 103
(pk 8 31 0x28d3487dcfe2525c7f56badbf09acd1a4969b5a2b93c0a116f700afae9092e3a8f56e61956b2012701628d737311160af41812c90c03ee35e98544d491d655d906def9ccebce190c2bc927a2a54c41d67a6e9383ac1d6573a2ea542a497b90d08c6c7045f128ba6274e6788d62139c3b358e154d2784d27f9cccb9462df7629ac5b1333f4cec3b778be17d6c8b41aae8c6a8ca7adca71317c5f3bd08756b61e22d862fc68f53a49278128da6ab4189486165257c5f9517d161ccef8a3bdaa8d6eb1f12ac027a3f174c9dec200eab16270fb64efe2b4c45d3a3d2a4f2ebb23d58e15139d9b9)
(br 183
(pk 5 14 0x678c3e25c1f1679bcc74e9b9c34e9ca2ac717ebada65b)
(br 95
(pk 9 28 0x157196d715ade5b7ab319cd8e7f03c2656717ebad8b287992ac079e778c40642888c717e3bcc7c4e485bf8a033c56c23375ccfd3f5c3d317d6f278c3ab3f54e92789d8e19160500dc89cf12fc518c1e12b1057039b8b6d3dbe781f22d5a6e62b078e248bec456277b9cb9c8b0909be7d595e18f894ee44ef734e6e5d5249e3b15f7588a3c9de9d192defa6f1d9577d96d36c7031e783e7e9892917f69df115c633bc9a615d68a2bb2e9cfd3103cb63f048c93cf44588b932e6eb1c4e025cb31eba6fe22b03c572ca0522c4d2bc624e30f6322d377217c0b9e2b1393cdf03d26ac5d4759898563a6e2483517cc72c1b15c44d7078a4ba727622c254ea9fc47a9b9aec5fa272ff5a317f021e45b6ce3f6fd7a3197e6bdd63bc143b273909fdc4d2b16dcf638c6c204d6317fcd35c5f308c6579e73bc445165ab4eac2fbc543cc2fb63019bec5a3cf155a2cc75a235cf69c51fd4e1afe3fb04860ef8e5f186a724d5b8655ce1d0f19f573a1c35f279afc4fa8be26788acd88e1a9fdc957881292df9748b7b8352aed9ee3a2a879fcdec29a77adc4d15)
(pk 9 30 0x1c9067c7745634d8d56c2a3cabdd724123f6dccf3256a9573ae6558fc791973eeaeb8a2193dba651a6b7270a8041e459df5709e3bdd5d288051464ef6dcc75719e9a5b80c5f27eba9fc40f2ed5d45c935f8937c7e458aeac4d56733eeb0f4a44e15d6963b8eb040f4c645f88cb4c942a53a48264e77ad84fee17dae45a9dcf57028adc89ac5a3e8ca3296b19976dd1edc4c3558ac88e3f384c4a0355cc65b1c8ea2bb510a9e539dac71387b5618ecb8d7b1c2541d39c9fc0f1391677af89612d36c96a15e358ea5f30e9c893c49ab095743183cecef0764fd70944d55eb9ce8b9e5952461c1aeb29cea09ae81e12b935d4b49ed60b7ae46a9b9e297fcc9699e4492fbbcab45f885677bf8102747ee62ccfabb59b656a5a946b5cf59a3ccb9bfd373b6441e78090cd6e72facd6b140fd733cc92a4e2b3bd6ff601015ac45f9992c5a3c7e152aeba07957ee55aaed972328598a64ef61))))
(br 134
(pk 8 21 0xa9fec86fce1cf94d0383c99ec34e151d81c15f9a26e94535bc42828c2e4668109184e7be0e24fa6223128e6e4d07d1a4377cfc51edfc44d69a4daa1ccc355db578f4feef81c44de095b84e6f14297c7e03269ba5e26b7584039338ef9b4e28627e337bef933e34069c3f1cc9be994ebef717d74f91f87366a8dba096fd353ac028a4d21831ca18b3e2152deae057885a741aea352ac3cc3ee77ca75baf889c804c23897ca7725b8b39342d03888266e53985860fe890a8315c44be2a8b)
(br 50
(pk 8 22 0x13c851a2b8f724d396e56313b0c32bd532eab97ad6a146f1590aa2d325c5724b556462497bfc9ac87aa9577df26a848c47332eff88b0a6780a3461fa817e2935f3cda62b2f22b8be6b2169a4c92956e3ef142dd34b53a92485bf6b393cb23f5d0b9a3d37340e3888a28e19da37c57c4d2b92e4dd89e22a316f9e292d33cc7e128ae4ba0d2a9d0281fde363580d94fea04f5ef91ba655d34ef8a97adf44f7222e9bc1d1b0c325e0fa126788579a8e0cf726e53b5d125c0e092dc07f17affc4551bbfaa4e6157bb5a2b9e610ad62b96e6e7e8b)
(br 43
(pk 8 24 0x229d8be592b6e28d1b9f57cd6048abc9170a539af7e4e8a8be02ba0717e36360fc9df0aa2c46f34f0d7d78fc8517e9d2ed3042d6aa345f026fdfcffd122b596e6fd1646d77c430fbe565ba1c241f52d25c2a23dac95b893c04f7cb20a04a101f7e25cae2d89e04565e4efadd5c5c121486886b2dc0abe9d216fdc1a70ae287125c771a67fc9c100fdf01c24f33b38631d1a310b4976fdfff949cdc6b2ea342a38a2c9dea4d1ea3d753acc30aa1c457d78ae492dc6b4dc0b4e217c45b9583beba3f7aa1c0e9b93e2ede39a3be4e4dcac8b3cc24fe2efc84e70c619ba4cfec424d744eb39a8f925ba745630d3c7e2f8a92636750ba8d2141f079299bdfc08045a9d1123fe44bbe6362e8351747304eba0e0500a1a294e8bf7)
(br 121
(pk 3 5 0x2facaf126c6c4ef7)
(br 109
(pk 5 13 0x538ae7588b4ccb8551469b92db0d1a4303858c4d6b221e6f)
(br 71
(pk 9 25 0x214ef8c39d0b405853be6bb4e8103b8600b86639372b945ca29380e8432fdf26b77821d4e60c69bcc9a151e7ee016b038e18bee7be09d7d8415426a987c43d26f44d6973c774539ad06056e8b0096e65d149420f3d0ed30b47eff90975bf3cc2a5ba144a4d0c253ae2563bfc14e9970b4853ccb6dd16edd3d34c0dcc2e8177cc485275df234d63abdcc53702a5a2eca83e4e223b2aeddfdc5e255db0c629bb934dea0f9a0a2079232fdf07ce457175e68d6fc075ba2938e50bc48a07468baa28a069c2c975bf21025b9cbbe0fa3ccb8b78a3b2be38a742987973ea2ab8ae63b47b74428b43b4d03bbee08287e027990a4acdcc4924a828715b8f34d19a4e76394239f11841e366a80a6ad7dc973377492375c945b952d15c2738964868d9884be22f838e4f3051baba433115c0a791cce9f6798bd0e2ce4d8a03a74cb8156e7d9bacb96e872226ef303506cb2072d9d92a5b2681404b28d974562ca5d458ed1fdf09)
(pk 7 21 0x5f7aa1c063f358142d21b8227a68f14281e9c5f491ac9c6fe5587b7147b82c292ac3d164d24bcc428d612f50c17ce63398e4fc5b4d0fd0d74393ab0ad506a029656b545c730965468d8a88b3ccbed347a29591b138ac0ab729c125ba2814568346fdca25b93)))))))))))))
(br 127
(br 125
(pk 9 27 0x2884d911fefc87b49b0d17a6a06e99db2331b9659b64554a4c6de9938236b32044f373b4db658b822e42a0b6782464b6d30b4ac6d8985af7c0c727e226b3cfdc13dad5fb97185a177ba13bfea2e843ae8a38984e1bbe334d464b6d346dca3e256a9b6e37a92e0bd235f5c892b5a49cf4199f0ecd13ecc039fefdbee967a55ff199bed945e55439866d87ad5c69a9aedb7bb90868db96b025d295218069e2f726bb09b65d15e0fb0f35f7c1fa0ddb6fae4d639b35a8e48a6a9b4387bc619b6cb277ad8693f6b83e2bc2a49efb6530a3ee31c4866d912778365d35a5dea34dc966668f912391736cc83c6d9a5cb6a4c853a6b06c657c4217f6ae9ea2e6e2279276975ebbf09ee41e8fb5c8d85a4a0e769b4e39e3d210b9b643e30be75d50ea5b36c178a8bb1cb820746d15c336bd454a33a0b3b726216b1163cb60f9afbe05ab9a177c4b9613f1)
(br 160
(pk 9 30 0x63548b9a68f0b9d8c7c4b656af1d417074ab2c325f0cb8976c751e6c7ee9b0c83c881581bd7dfbe3cc842a491d465db1990d3605af93d6c548bece1918c5f49f2633dc973b69279388afb19bb6d9d1e293b1d5a536f5194b00c032596c5b798ebe55dbf717f482e9ed9c4eba15f2e0d86f7cfb9782fae2785d26832fa362db18939d0f82b43c9d0ad966f9da0d1b16d8d43dea16054ec0e83ed84a5e07f687615c6c9e5e47af76d06fe4f96d194269513c943b2b2dbdc13418ea0b8da4c63170acbdaf1e15857ee4312b688796d1b6aa4d1efed247a5b104c4ef776c8c4f8f6b954b6763aa8784df6634ea4dc74aa8c17c7f24925d03c866e3db10c3e11ebf36437f0399d986a37ab8901f92dc49e2e05d897ee676c9e46189fd66490f9bc76e4a297ea4d674993c5724a87aea32a321bb64b0b9464603d16e24a985a6173a8bf52f545da7aa1f1)
(br 174
(br 116
(pk 7 19 0x3a9b5c15cc5573c63ea7f6d216ff2c0e4f1eb1b3c76fb9b1663d1f37fae5532cc9ff21f55f1b73d24d928cae0d40d6f24c766184d1b7a91b490b08ddb6b18c115180c76ba83487a789fff006de7a6b10be526b982cffcda3cb9b11e8ef2c3d156360ed30356afbf523c07ae2e5181a72553194c61fc5f7135ec317e5d99f1e6b236844611ad7b63d7217fdf)
(pk 9 23 0x478585dae23198c9acbeb5427a65947262d7b35a9a6b241de83b47f5cd76a858ae2518d98771e21cec6485aeb2723b27af9ac1f0b4b6d54782f6864b9259171293d66236aa3dfc3ed8d1e4b178d84372cb47b55afbf1e626442711391fd878fc851f1e9245fdc72df8761631d737f36fb211731d96c633645a6ff877ae8f7de7996262fbf876921d939a6220b3916ecc5bb5f72b06bbd5d617d376c7e62595af19b2b4c10f0875c9fa62e5947e0b5ab9718450ce35b25d7a63a46f4dbb66f9736947da84c8f7995323fa99afa60987d3bdf057df367efd4e30de1afb5ebbe8f76f2c844eb532e969b2b5dc4032fd4876cf0c6c45dff4f0cb632d8af07c641b9e7f16ed52c0bdf82e922259e0d2482c44ee2e325ed32ccf3bf70de76068ad964937e4e6f7b81ab5c573f988b80d17159252ec4e70cd7d89036ae678e2f76fecddf36acae49b06bec96496ab4deee3f5f9))
(br 195
(pk 9 36 0x1a48b54865dfb6b4574e9c30a9247a937182c695b01ed50eb386933e61530c5747c89d9fd7c395f03b6da634f6cde0b19a6c5b02fa5aac2accb644cf692cd6caba6696d82c2a9105acdf2be4e9a6294d6a417d6954ed91847c676e427ae16caa956fcd2475d1b439fca34daf9a69213fcc03da74d2e02f3ae9d4a9146cedc924973f84f2cfb0be6debad8245e6f8aba6478e6176b05cb68911fdb2366792ab6857daa7de585fc419fdac88da6da6cf72d69650ef312e1d81fae799a77d61466199e984d35535eccbe7f359dbf17fcd387037a804b3c8ce9b676ea4df0acbc7a15d125844afcbe2e4eb7f1993dae5e47a4b2dfcb8c4b0d1f609f98f13a45acb31be4ae40ccb6f95480dadd92aacdf615e3cdf2b259d84748fe46c42b6935acc788acc287da51f1b237f2b3185c9a4ab528fb8d88f49b5b01e2b71b4b0f78aea3d3591b5bd31e65f08ad80c92e37aea8564fd6da89508b7bcc95d51e6c43b6db5a43b0bfecf5a8fe5f1734fb66b7192a5df50efe7dc2b8b6d36fd6686698b8ac6da96af8db611667606359d45e35da92e1dbccdf8999f0e71fb8f34d90fc9893827afb71212ecd8cda61b)
(pk 9 25 0x35cf34d9ac5ff177cdb07d9635938ec6cab678607192cacb03f49a6df4395221128a4161337c2edb3783e44336995406e30b9bde2336a5a8bd06e3f713746799535e947a61a36c1a87d598c89588efaf81c3bd20486b3fd43bf96c445b293c1a42270d8db46c4a2783cfe7d9a5c8ca34dc81c52b565bd49b176da11fc2e32f7c32b23bf43dc49fc652d90b8d9e132b2879c9d27da1679b66b0985c89df36cbc3b39668bcd346d08af7afb8b32200ce45c27a65915bd41b0d214d5b60d6aa74578ac9e54993ecdb7fc0f963d059a7be77fb6596b8b55d158ec5dd2490a89c860b2c927c607ad8d9720781884bc6dfa836be165422e22536c64654e937c93af0586395c76130bbbfe21d8356a03287f7de24b08b90ffb6071911befe9035e21b7a8b60771895b62f6253)))))
(br 115
(br 108
(pk 8 29 0x1ce0314ab1f67e4b518696dc6025e918ccb719526256cfac0b088fc35b31b3efbe51fb172584e4b566488c23e74aa4d1b6c9bee0fad1eba8e732440f667dacfb6da037d6db0e3175aa28e3b302559980bb3327dad9f7c116db7eb0382a7ebe73f93dc68d894663280b901e6d95c5fdb9e65bb6ef8343605c34db87037d4f5bbc8aa31987131f0d1cf3a1a8ca3c5c0d6dbb645253bc2502da0793fe430c479e4377d1f32e1c654993c76d45b2b5cf4385b34db7a81e9b63)
(br 96
(br 155
(pk 7 26 0xf91b6232284972e6fe0b22cba078ad7da6f5b6b92b1dae2bdce07549a6e70b43abf0acdccf7f6ce27fe65521498acfb8a116ffd585446cd4dcdb5f3d6d37c9537d917fe66c39fcd3230a818b8fb5f0d8cd13deb7da1d9ad7298577155f9fd27062b3ed179ccdb1c29aad16073efe4fc7da15b)
(br 99
(pk 8 26 0x12a5d5ebb6156d965059b2ed991fb4e362f810b8be1705f6becdb76eacf903b4e3d448f0afe746c0427f1cfcc6a3eb12beb19230fead0d5ef3ce661b921f9196c761fcac1a881cf92bd1ee7176364f36dc6250a98c9cf9016ce1e0fc46652fa2c3c322e75a953ff45511f88cfbed80c61811293d1b09f06f5be4044a8d9948da2ced9b7b22f5358303c96458cf8a3303c8bff99e46255fd7)
(pk 9 25 0x2ac2b6d33eb0a676328cd0e5b12a6cf5f7c6dcd4ab0da8a3c9ab182efe0fe6e3b77d36874d4b6c3c5d2514dc93f836a2e70215af8df85fb65b25ce18ec6fc08c62e3b0b37f0e1defae4b8cfe0b82c5d6a6f836e3498c71c49e5d31d5b54b73720d5fbecaa7f1f96dc6a346fd64ddae6333cec06d503cb6db09b8580d2607a8dff76daa5b6df388ded27b9cfe3d10f7240b6df7c77c2b0b37b1887b68c8365b18e8e3f4c0bfac8cd92ac045725c6664bbe478b3bde077396e6c4b87111f957db6cad42c33238a1a79e162534cad264f738aecd3185d15442df7c7a2b8a6e34993cde17ab4788d16159065f71ab88ae0d9f77a2335e052aef86fc4a2b57115dc606ac765ef7cbf9a937384e6fe2876beae22b97a45264dc5c950db9fb607657f7d2a4bb822585b8c5769b9e3630cd33bdc45f254eda66539c4a5f20e28371e7adc947a36fe2fb9d16d3725ba73de82e6e2725aacaa7277e8715e073192ee32d80ddf14c652fa36dbcb)))
(br 110
(pk 3 3 0xdb1db5c63b3)
(br 90
(br 112
(pk 6 20 0xd4ddb5f625f5bd4be930176c8db6c0dd7e5aabf23cf17cc81c46e6f966bf7c026dc7c073d7f58ca1)
(br 122
(pk 7 27 0x1dea947db296cc676d7c1bf90fc34572187e8f96c0efd968af54392e9549855c14db8d1f068cc86173e5097c2b81a7e9aae9ffedd59eb06919eb7c834e192e9ba4d1f15cbfaa3d64b02e488dc69315c1bae26f5676d0b34d78f6588deb15db4ec4d461fae784f5ae7eb5b45706b6c22cdbd5bf03b35446676cfd3557e03ff26adb06d27df)
(pk 9 31 0x291bcd70ff7e3a8771f0b2fd5917b63be3cab76e1a87e0085c5712f58758f6cacdf90ef8c7ac0b5e20fb6cf5d4c2036c8cd0e9affd9ab3548ae6be98eae485b8c2a2363038176315c17325f039c6760305e3edb18621a15b1b8896290b6988dea6da1aad45c17a90397cb61a36c21f5ad514f51f90f4787e1a3d7b3a667887cd96638d4906462e4ba78940b2d8750682fe4db1ded0647e4b6ead6608a60fa36afdae02167af8222e6ddb0c91fd336dea3ff917224972372a2535e4cd7e36a8869b25dae55813b05f68866db2d1b25d1f6d4aad9666dafcdcdfaf2173a4c04d79aef69ebf2b518e88367784265b407d6b3991f2b15647994d4bfba873bdb2630135e0d88ecc9a95c5a8bbd61a0b9d81c02d933c8cd7906db4980636071db68ac97d31296d74b37257a0b801ffb8e8722c9e2e072dad7b69312c501f6a89b66d4df4c2bdf)))
(pk 9 33 0x7da2a115af8fc643bd35e9168d8051e9bf593c028934fbe215d22bf84412feddb8f6e28a3bc4f8f45f93b67665df0bff7ae0ef2dcb8ea4491966c3117ec19b32c80a363afc8beba4a9d9ebcd72eb9d59f2217ec447669919f39a2fdcbae6450ffe47522fb669aee7803018a5dbd173d65fda4793cd9bd72eb9843c0c03559d5ea2c488994d4ef1fd48568fa89dee702d7038ef4dbd58c8f01f7c8ba67ad742c6ec512d6af258be43dcb9beb519a1d35669eb166649ba95a92ddf3e1a4e2b6d58beefa1c71149dfab3be7e0186a3e60e454f6d69f6c453b29996ba55a2cf591803f59d7fe418031b22cdf450b3970664e3f7cc31971fff3be895108b0ee2e5b4c2e4487663b3ab19ec603615aa02bd30d9a459124f3bc8db438356d55f42f58eab70cb5b89e4793d46f9ff89fc480d0ef52367e4b5ab64f9a247e98081c45f6d0d4c31732236abbe3b31b6b5e6e0b8ec4d883cbd7278b96c173f3fc5111191ff5996badad5f7820df3f654d75dd43ad4464b1715defd9526b796d25cb6d30c7d77ab562a8c2a5b8eae240ecd2e8685efad6aafda6f96a9eb3b6d08bcb5b96c0e0332db)))))
(br 151
(br 103
(pk 9 29 0x35dabfe5b9e661439be5f018e49b9a6062246d6eac0917af88b0d038585f0b0fa88477e5d0aa9685a0b14bde36e30a6657bcf7bded45dd333d6e4d45cd643426990b549578bde172dc9735a6e16018ec9c8934c1c429e216110af89bbdc2de2220f91735037e731cc12b4c86ac76b50393d45c664037bdc69571269c18ecbe151109d6df39ac84f272f87997c9d6c5b32dc40e1537c44b888c5b0b7355aa88aee32dddf0e6073cc2fee22f4c76597bc7588da151118989ef77184e2614d09ef6f222f71f5236c43c508b61abef7aac5e091c4f797c2a2f798aedc40df73fe2e5b85fdf01cb66606b3c653c798cc4c6b01a6e4b96fa619221d88c224dc5eaccf6492e6b788153245af82f879a7aa6ebfe072f8bc8b6c88c1af13240c7890f4f08d45ff5b33e55c6199066b798bf2aff88d87bc42f6a3cd8879dafbddf73eb)
(br 87
(pk 8 23 0x69b1b653c3559852631c130ef4f3caa6b775441a00d8c664ef114853582d76cb5105e4f579e71c34d9d32afa9ff46d7c0bfd73caad32243ad268778a3e0784d16316f8b6d32300f5b69a8836a40d2f89d45ff15c855245b3c476a46cbedfa3e174d4850ed322c884e0739a89d096a1a033cc45e995752efa1cd34d40ff10b832a13b317204ecbbab75b2138dad444c41f119eb44c91f2ad4484caa45702fccbfef79c9e66337dac46666eaac1be27de780bffdb21d68fa55aa235496cc4ccec0d2218dadf60d11a6d9fa60ae76261ad376bdf10b4d6feb)
(pk 8 25 0x5d5aa3b5b178242e5ba1c273316e6d87bc66a1117e0d563d78aa5c66cda80c0f1d85dc99f1a80613ad88eb8d65bbc445aeb239798263cca643738ec2e59325e3a6083f78d8192dadf5064cd7928d953f64d424332f26adf38f4cd3b5439350784cb717fdc7be9bcc09f101d85bcfdce40c437245b9af3cdf2ffab181669ae9a67bfab8c2e5b939ef6a31bc5a6799adc8e45f632239935698e454fdaf9a6f32de36590e47601fbe99a6b730a3e2735f71a1c9c22f0c83719964b7fcf0d6a4fea6b813ea22fb18d7d566f88c8da59536bad31c41bccab72b57c9937d739c917da6f37d98445ac72093b3dcbe2e04ca8678c6b110bcd81622359971912fb331e6260b82e339e9bf117fde7bb4d6feb)))
(br 155
(br 103
(br 146
(pk 8 33 0x16bf9b94dc087cac554953372eb8c234f7ca745daa9d66b312d96a072ebedc17cbfe2b8beb58a454f9b1f2be9702e932e9f87f9ec22f99203f71886c73a61f83f225c80c5c5a6cd0abe446388b3e7b8c9ba79ac1b25cc9312d89f3613273976b5abc0664e7b8914a4d520b5117f6a6b0abec7a4f478bc299be14ed456cd5b31335fc9d6f0bf6a6f514ddcc138bcde9b1eaa73d174c2613fc85bb57da8b3452ba854ba17699897c24fb454da897c7e440939f7798f12fb89cf3cc8a44c2ab1886da6b7)
(pk 9 27 0x34dee06559e66990a7e6f7b8b8bdff46c9bbcdc6a33f94c29b0b91e63f5b2dc17f12f85df723614e8c9b8bb54565b3cd52f9ccfe7da172592dc89ee55da9e6156eb5a8730e7b8cdeff91632bdc8614e363cc8656215f05fc5c96e63879b9f90247fe36534e9bdf2270d9ee4ff511a96caa648e3da8c7f951cd86396de62d8490e7aa235fbc553dd6cfc79afa6f1bd60842b921d86d55196e497bb5dae66b04a88fcfe445af8aad3cf904bfe6b2d92e5ba8d0e9d78fd88cabd33c43f3c77ee4b6c29ac4e5543e9e2f99921adc81947a6f93e4f93f5d544b6c3cd68769bcc43d53c56e39f713d467fc2e6b2db91e8b67fe363d58f3627ac91a85fe4e3aa89cb73cd7f3ca2b5f58a28b93c4dd097b89ccfa612abde5b5ac5218384f5f048acf317c9d8a45f22706c7ef51d40e5bb1))
(pk 8 41 0xddb56597c4eab788bee185a5d79c37902e3dead355dbfe870a7264598d639bc7a05653b543a3da6abb427d05ac71ec1e6b5784d3dee8a04d0b5706356dc73557705ee7c3456af1e92f8e3f805e697ed5e07f58f53a1f3768ae631cf70f77424f778fc861fca0fa4b89cb7668f931cb6cd37eea1cf9a22dc4d731061ffad27d31bc775cbbfe8f7a81d0ed32d848fe4f0dfd8f7f59ea3f07c56396266f8bdcb631df31b2f1c8bda6aba30a985bc551987edc48acbab9a75ff0492cdeb56696c73a79e217f17914fc8b23))
(br 87
(pk 8 35 0x3de78845f11568cf4babada6617fc66453b5d4d7e48a56a845706cd36b52a29239ee251f5350cffb2f959ddb7bd09bd6a8fa679d88a6ae259ab63df163e3c56deb7799e632f22d985fad4de8f8a48ba6b32e89c5e653a36be4be7990f6a0c4a7f61e3f05e54d79e4926bae079aab736f04f60e58884422f60a1e28b3b9769f8827cfa91168da9698625419fc920796ea97888b5d966309fd6753d827607495f91d8ad352cab122fcf1eb5c866306cf59d48b057afbde231b7222f89e64598c042bf4d879adea6ee5b5c5e3a8350ec4b638b6799162a845fb32c11ff7c85c86cf11a147c2354b374c8dcd446de28358e85351da74b888a8da122ec2acb58e569b9bb1e359c8f5160efac299fce545eb1c53a6f58ecd7cb2cbd665826527560b31)
(br 177
(pk 0 0 0x0)
(br 96
(br 171
(br 199
(pk 7 18 0x1dbd309424c33de043f2b26ef35d6983995a6a9501b553a9377c45bcdb8efc861712ebe375a76a7fcaf2a615f7af608be2f25c86c2ebb375e65ab8ed685552dd0902689733cdc77d9f87e2f9e6e384a369d30a8bfe172b77fd634ffebd25c71eaeed4b66137d447ebebddf7f3d69b91)
(br 195
(pk 4 6 0xcfdded9adfb26a7a1758e7f)
(br 125
(pk 6 22 0x2d45764921bb6bd2e6be4b87e5b422b0f5be6e215da11592fff19f64c3896e0c43a6a9f45f23da46c556646c129b9bd3a93419157ecb)
(br 134
(pk 1 0 0x45)
(br 175
(pk 6 19 0x3ff1b6a908880cffc55e917e464e29b9e6e5c5e874d56a0d84853d323726236589f97426b0b4949ed7c97d961578878dc496d3769bdcaecc427156babf)
(pk 9 27 0x10bbfe8f4bb277ba54929d236f31e90c2a1c467347b5aff80ccfa8a151d2f843dfccfa2224a8080c76976153585d02dc77e46c2f37116362947a8854b6e5c5ed37990c31dff0baf9b8bf8361246c1c66c0714713eefd1ef70b4aec6fbcc5ea262152b0b7ff5167855bf3e182af37bc59c32276b067feb56f95247ffdf654d137584530850c10930c665b30aa4df515516772e5adcc97c90086ddf26edf85c29bf9542543158663a17f2ea2798ab9375b1784a8b3dff0bda8536fbbe7e5a87466430ba2bffa65123eb012faf3c0a6a321f88b0ad32e8245e492362f2f59ad87c18af5f02c1ab57e77ec3c73e8c495959d57228ada64ee3259240d4ae2ba37febf14d408b6d822d84e09c0fbd2a5f2552c2d474b7680961a8c3a2714b654f7927128ea4917816be058123cf31d02c04625f2ba0757c4a3ff1da9aeeac48952f52a4beb0b55f8759675e582ab8ac4e3aa18576385497c751f5efda8d9ac762a0245781198942af5197d061d0c72b0742d0f40ee809830b51b952362a12c2c2a44887a6abd4a96d3ad46c3dc11d42d55d0ca6017ff35a2fc5f585761206ad3019ec167fc85475dad7658ba1))))))
(pk 7 23 0x3c5eb11547f654c5ee71ce07c4567e7396547a549ccf73b2c56f78545cf5af8b7db4d41b1b5eb0a9ee92a892ddbcf5a8a488e4b8d2b9e8b4238ec9336b2a8fccfaabbc5ff6d1951e3d117dbcf2d4a50b89669bf4c14add9bdcc4d37d99))
(br 175
(pk 7 24 0x2365b46a31df6cf511585342157fdf23de862816d522adf8816217fc3a22938bb88323f2daea2a2c6b4ddf3a60651b2f2154a859783643117d8adf3c48095f3b07e78fdc5705b575cf0a8ea85d4d9a29076ac5e0da6a3c57dce3f6ba2c8ada4e22f4c8c0ac8bab46c099b8884f6aa5c68a3b31fb812c45b1774d87af5bf45ef996ef)
(br 60
(pk 6 18 0x1ee2e028db4c947feb42618ca2d5eb4261911c446d7fc4171f782ed0e79836ff9ac9c96f141859ee7bc9fbe0ba4e5b29ce81b55888ca36ef98c171e18d6f5c19f1a910fc816c4ef)
(br 163
(pk 8 27 0x6e24e0315e2f47837aad307c6626950aa8c9217704be5a9567880c7ebcf1e735e7c57b804bc1b06499e7e98c2194fdeec3f683f3596ef106fd6332f98da6521ffbd0802032ffacc60dbc574f19a8dbeb7781bf25ab6d17bf32d8a56a848973f8b34ef7b89cc8df8980de26b57e7417df715b42afcc52f7a1704c2bab5463f58adc49156c5d2d80fb916759a442110bdd9619494e8adce6b8a65bbc95c489c04a2a109894039620dc13bcc342652afdda7f6cd3b31)
(pk 9 28 0x227d6d515d2613adc4a491dbc42a2f812f378bfe9b3d7df1e7ef3f8d64985b150ad9b88f793fad2a29854bee32b0bfe2f785cb71eb798efcdc2a8adf8e22bfbc2e5bb8df24f1b0542f2d4242d46da642b68b3345ec42968f3095f3117bbed35b6fc7588937e170c9f35f548666e2ff89bed3f58947adacbcae9ef2b0bf156e226367bcb642f50d612ffaa40b17111f8ae38807148915bdee32dcdff59247ad0977c48bdfdd11b22def517192d0a28bf3a78845aeafa6e16112146c3afd8213e996af798790912853f8e2f16a9be4dcfcba669713c4759e23a5af188faf3c0b06a3d8206a389176d37be2fc84e7f669ad857bc892bdc741761d37da63f07db8b54b72efac29929c98d96c45e20cb7e8a4b5f1d6e18270b15bbe8dbe48971b10212916a2218d9fcdd1f8252f85813087981adc09951e744022feb275eb72e9a9169b989e64e8eb1f9be44a242ffa59a66b3fa6e2bb3ccc7bef9f7)))))))))))))
(br 121
(br 99
(br 133
(pk 9 27 0xd5e14858150b739641f12ddb3b84ce629ff8b0f7e731ddd7b640bb9aac22edd1810f1cc6e06e2ad670b1120465c14eb8ce5c9708f6451eeb9c8ca75c276fde150df9ca71286eb51971cf8374f9dd153bee2ca548a83ad3c53d5eca93bcb20f897a9b853a45d7951eecb6cf1cee53aca1d5653fbd2a73bda75c63be7dd4cf2d78bc8a4530f9db28140b1cc8a0d46bbbc75827c905fd4f3c1cd55e3fdcf4655c5f3e2aaf957255587b1cddb0aca8eff74f07345058b99e4e81d716d4f52905f654786b82023edea291b819eab5b9aac871fb3cee446be8ca7149e48a9e2266c23f98151b96daf8b1ae890a93f848a2909a1dfe6af5cc3e73f6c6688291305c1f8a5949655dfe8f632ac9d3f2ac856ab5ed4e5aecf0fecb67b6af374c92a93cf62ffd466275bc38f39f646a65aeb5363337c1f2d9363d8fc581a26479aeda99789b5ab0c5c5c93c35106f4e13638a53a58be62c0d5672d5e1347993d68ce77fae62ea5bc5b57915abd27d43c78cc64aaf0fe8c9547b1917d5ee194b16deb7377893e9fb5c56c7)
(br 98
(br 137
(pk 7 17 0x834a82d7b27434e33d0e68fb2cfe31da9ec9f8f5d483ab65a75c51d0f4a4e353b84be7797d5d416a5bae13e2b8cff9e451b6f69b2775c32be4b17917879cd72f843e74c3e60873708dc65ceb151dab470758d7592caad95d4ab87678a4db7d88f735180a65c8eff7)
(br 127
(pk 7 24 0xc912a4f4b24eb0d547a8726d2dea2bb718f661ad5734e9d7f0629b632e5276cbcdd43d3c96a3a705175ce0e793e4ec5630445ab532c75dc1cdc2a71b82523c8b849f152ae447c526cf54b5ae11a90f4cd9623c5a1ddd4a981f57c12b8465dd25a0d3a2fe087aeea33d597470a4447a8f4a8cdae23d48a85247b3c733bae66da3e8f5ad76d3aa3f7)
(pk 9 27 0x17301b2def53b9c2a7ac748bb29dc778b2b50ea9c2b37eb4e9b73f3d6ef1d4f78e610fd9260f89c81915063d6af15db9db28733b8b23a7af977b29c2d3c77bd6b55945944a16b84cbb64349629c43cba81b849e7b398ad955285da542206c5f59eb3201b0c9753e83a3d63a2d2d5148bea296cacb2ad13192ced9176b2865619c8540afabd60d25bb978cf13cc92fd60d1de47dc2e23d22f39ce651673d4b5ee83074ee5e197e77782c14a97abd67acb3159e9d62269cf5153beb84ad72fb84331f8a85760b0e6e173992f597ea7d1b831ae62fed5b24f08fbe29361f8695689e7d8f23fcb9f6a3753b9c7464d9981a16744fa844545ce29f69d41ec83466a33b88bd80d8abe016ac4457665d462fceefb199554e64a3dcbbd61c3d32eef375ebf72acc8e45922b9197ae7c165f1445a9ef70cbc10347465cb2e58b2dd473ef0a945ef332f47)))
(br 105
(pk 8 28 0x1653df6c3cbca9c1f0be2dcb6df102cca4b0dd061ec2bbf5bec7931a792eae0530a7bcb2227f9795f3da3875ebeda7b028eb29cf15fe49e3aa6d02d1c0aae26bd2ed879ef7d13cda173a23a8aca196b2452233570e62f6af511797e1b923a87332e0561ed674c1f12fa5da3e07cffef3c4fe83d53c474f788ed9f14e17ae29f2dc8be2f9106e982551954a0dc9fc33dfaa05394bb13f5ca5c2e3)
(br 91
(br 196
(pk 8 24 0x6b898e6d7a74b2860986e4b9c545c5e7d41bf0c0a35e7e1966282f2cd720e7cb20b7bc9be9af153de42bea050ca5fea86186e75e25acb842ae5c5c4650b8b93ba9d6bc305b75e445a2322fc5355bb67725ad4c5ad4f4e7b9b2cdbd1d71075aa0ec576d465e2c88f97714c62bb7095796d732dc99752548bc54651c478399ecf82a1ef1d643049fda73c61148b920b0198dc73e45cb3901639b84553c1d513bdae2ce0fb2c2a2c8dca2e5d6a1d17e07f69127af8953bcb21b9c96c3acf0d21e754496a31679c6bd1ce7559e8b25c5c22ceb837238a93ec7275c275e2bb195c93bb3c1f452fb5c59cd7f136e07ff0d2edae955925d8a8a451910a8dc8fcb41)
(br 203
(pk 8 23 0x7a2d1468f9ce7db82d41254759cfc906e5716f8b4df71b5d45abc7794b2dce7a8f0aac9568f6dcbf2784a6197c2a0d658835930e54cb75edbb9230f9c643d4a7d9f228b8b87c4e7131cf5c506163bdb735e4f1e4c60b30cebdfc8f58e478f563bde2d06e521565837166548bb76c5fce73c2ec16b9f5c2509b9c5c4bf2c761847c46bdff4fa1710cf951486ee3da8fac9c91e0b78b2d1cc36b9af38e2a1978416a0dc29e16d651e295abd506e367b549ed70a98c3d47164d7c51312a8f1680dea32cf71a2bc4c6cb390ab84d7a0cbb0410f8b5aae114b5dc923c6e15195ef2782ca3e705147b66f92dc745709fc3a1506c440fd188ea2e380dc9709911e0c0beb)
(pk 8 27 0x145cbb850e63208bf67b161f9cf14bc77c787eee46ae3a58f7c78292a45c5a7aac5b227aed4d68348bb31edd8b2c15cc5e42d17b8bf016269eae2618a25e427ddb959cb05ee2fd5771ca65a8bc1b112c155c6089eee67a592a16854eed7411ef6ef2e76a92c533ba2b4fb064782f6ce381ba206f6eab30c9e8302e58d78d7ac112bed73259067401bdf8b3bec7153ef5a9ef2f4739c5e0aa79c85f96182f158ee339d1e7720ddef5cf8c31df6389506e1029ebb13aa4104d1cfb07def78be732093c8e1d6976e117af8b9facef3920b8496da8302ac7239e198c5929f24e34bb25dcf88865e7390dc6bc3e07ec71ab3fef35d7c5a7bcb2153b8bc9e5f0bd1deb9523c6bf9273d8e412791d5672ef5910ebf7a3)))
(br 84
(pk 9 26 0x1048f2233d643747d132e1555bb620eb9dc4554d1ea2295abd6662d7086e557392c7a8f8f242b651e3317a8b5c83639ba20da875a553e0b4a60337d638e8b610494618bcacdab9c3b155229107971e4aa3303a15a3eb06ef1d72d5de6c72e468c9d6f5ac48737bc4ab50abdd4622773578756a2344c82d3c784f592ac73fb682d06f7855ae075651f43a5445e3ce9e788fe16b853b2a594cb86ef708245cb9ab850df595e5522cfadc655197cb19cd8c854118ae5d7317ef79f863743b5de31e438bc32f371545ae8f85596f78c8ccf7dccee16788cd1a38374f8cbfc72e2399701aa8ef1ae59b05f988f5b3fd46b2128df598a1145548c8b3998559f18e33c6209dfb626e3c2c1d63c56c067723fceb2fb059548a667a738946e28d6fdc0d08bb91c96fcc66591780fd61feb23d61ce57dce7df43725d92bc5c652ef088b22d1e2b21629319de238dc322a0de1cd8243bfc31f8dee47c476d7f5cd0e4195f5)
(pk 7 20 0x30e5507dbf5cda1d2a1b807ea76ca60f98cee7f8a89762a4745224f7bf85a393aa79570985a4a0a989f6c4aa28aabbf0dc10b49fae01457dc9528f3e591f6ab9fc40b7882dcbe32546bf9f86a41a5b1912a8cb2b2c15e745395102deda0bec67335336f8b848e7f91))))))
(br 127
(br 87
(pk 9 27 0x2c8ba55147256245ee13da3e176e2ef3609dfc477b0d5731866260e617f7391de8a9f7f28f193e956d28f92e33ce677050b3175c2b85c17ed90c9c453863887c21face299dedc4652f2a29518e1c7dca2ee3d8984e2e830b0de3745a15c5f881e4b8a5ae78b2c8bc6862c705553c51792453c943d45dc1b1de663b8ef25950152a257e19ddc64e0267ad5e1f0ca970b1de2f4e1108946256314d3a1c4ecf06c5e393f1de9b770e62b68367100cc6ff014c677b2e3bc7b8a953b998eefe33c7e0d96703cf5e7c33ba8d1f78c53c53db8c1b4a81e2f6d7ba8cff3c8cb864893f142d1e4b577419b67faf915b89e7341a9d9e772c497123e4e2f1e17f166cd9db89d96d9def1492beefcd1a86091e7706d6bdb29eeacd378bca76dc4f0ea321d43d1f5db3fd46cd3c827ae45f5371ea649f5eb448a5332fdf)
(br 113
(pk 8 29 0x57f74f81f2ca4b91dc213914ef9f2b9293f2ecefd2d55c2d09cca77fc4e14fca91ef60dc55ae5186665e31c666c311e0ff7c2c8a77877c1787dcf6156bf247195e75db0f5462919658b2571b8364bb3c92ec715ccc746cb1925d8a8379f0f92ef3c16d5c0bd503fb72aeb28dd0fe9f40fb862c9decbf10368a1d25c678c597aca8d7ee234fa7a4a55e74254e99645e3f10f46eef86595472287495d5e4a3e9c229e92db771ca2e192b2eddb2aad59e770de9c25595853c7927b1169c9d45f114a0f8dc265dee8f02869df7f)
(br 109
(pk 5 18 0x1c6e3e10f8b2fb8dd96f122ac8b88370d10e7443477bd2a02c1bb88b831ccaee778873e8f)
(br 160
(pk 7 26 0x2fa7c0d05117245ff10738a5f4576d572487033fc4e31d2acb592551221d7e96bdcfcc0ddb8fc673e09ca47a8309eae860a463ac9c7f1198ca552e0dc1f7252a4322cbb6bcdd25888f5ef18ecb12b92830b0a4291ba3510f110e602f8eda701f0b2181e832cbc21db8761e955f2da2b9732e0d37def3db5c57658945ee18f12aab9f0cd7bdecb1380e9c162912a3e7b7bce91f17)
(br 164
(pk 7 20 0x194962f2cbb888c8168e118a7fd394ef787ca77bc0fefb3c5e430178e9db89976142e5392d6a83ea79b70bbed967954a7053af615aa178a5f40b25f14a9ec0545f730c07d9ea3a702997199157c4a6dfdcff708a3a77b9463a253799775355fbe69f4342e37)
(pk 9 30 0x13e1108c78bc65468e4ab914d9e3f1e4168f1874fc38eb146611322fe7875ac49b45a3f1482816cfb847317c2bef117c75c5931b3c7251c5c563bb6cf1798cb2b5c141e0a8b8bf2a3cd382e95383b49c0505a05438440d055f4792c4b9f87e4e6db5519145961ab5e0e9dc125d85d577e6291f9bddf4fa8d1e5945fc202b0c6e06ef177d1e9511cfcb2272d973da06a5d380dc123cb285daf063c84eefa7d96ab85cbf1417b89b421e9cee8570b64dfdf31bfc3b8d7c577d1f00cfc793fd4645e31fe669dc1a2238fce183b144e831e8b2828f2632aee3c16e49fea335e4a3c69cee7fbbe9547dae2515d872b123d06d391c96d937aaedc4c6258a5f036885c4ee14329cdb46551488e666f0588e1a517f9971e478b92a336836cb6e6f05c5165639d146ea8d5e22f2a92c663c82ffb6ab9bbb716c34a98b7c711374f4c665cddd93c68936637bd734b2d5545578e78b2814c60d253be6714d6bc5dfe129de2643331cea543f292292cc6ff0f91e0a73c6ea95126c031bf6c4be101f0b4abc51e7a199119e657726f5c9b0ef360351724a6d976c772f6ebbe8f07cfc110f9de7c02bb9903eff03ecb94f3a1b))))))
(br 115
(br 105
(pk 7 23 0xe41289c3adfe370943997d0db4e56685db5c9356a5cb8361cc64cbf188a057b07d0665dcb9decf0dcbf87e6b2d7e8ea5e457539dc8e2732de49654bb1103fdf0afc2cb057110fa0cbe65c6e13986f1114197d0c2ca577207f685e7c7862cb2d13cfb3c9ff11ec5dc2329974f)
(br 87
(pk 8 25 0x73f387c711e873224cb65495471b3145c3892916c482eebdec9703c07dec23f18cacb49715c7b272fcd9efa54d7a70b9b6863fc863ac1735ff398cb44325c71323dd7118e15539e73194bf15c1b4ab97cb20cffe132d5f0b8b6b8dc28328c5c57538ef9694e2b90d7e7c6ca183abd9667ca722cf92e329c857c4430793ef15f0b3ce02a1ed0f421e7b8ad94e5abd460513bd45c53993bd960ffac0c1ecb26be7d3715d6240c4a057ce63298c8ee165c16b2dc6174ab9db73c0466e3af03095feb2e127fc40f8b69c65614419c359cb40a1ff1bd415fc5970f5ec1d5def5950f2f59dfce32e3cf7ca732e8e4783e65a4719bbeed97e83018b26bd853d92ac49c6cb49c6fa9c89fe194149f953ecfbeff3c513)
(pk 9 27 0x15a72246b9134e04f4e1acb5eb1115a22ce59fe05e8c7c1515c891b815176aa18860bf1c53854e4a04e9ff49b8b22ec3ce19af13ab8b82168ff068de1a927d21a1aaf8260d2fb359707f8a85f85e20792e951389443cc3726d94f061f8794519a76689f6bc7e28cf97c9f16089aaf4f15cbf1ccb78c1971366b94b0688b8b849c17f15ec1d4f23af1e86ed7bf355c64c37f944653b69762c9973f44ff060d193fc25f571a7719edde76c1177c7273c93e32a8bbce4c3ea63948ab2fb11a77189c77c7dea51bfc9fcb3dfe87f837c71e515aed36cf6b9c944fc8b078789774e7268b5db0f41b959ac67e8abd389b646575370bbe7b41b37d64fb6428c6f4eff4a875b2deb1e73b993ee4875b0d372f8974fc7c45957e8f596897eb6689cc6f686112e74e0365a7f8a87c0fbf47ef38e21684d9682d32ab76daec7f1f66a0c2730dceedb5e0d34fa255717b3b9eb150ca15720af185d53392e347a5506273912b9c1a7bda47e347cc352d36c716ab69970e60f9fe951ce8610f9ca9a8c262998daf9687332e44bd8864e738a91c3f70cae26515c130ff8cf64a39f6af82bc206e4bb93c27b65897f132f9dc996834ebcace17fc5ca8ecf07dcf4e2fa28b8e5567bfd05)))
(br 143
(br 162
(pk 8 22 0x1e493ea8ca715d96b996e3c7aef23c14f9a1c63bd4326f17c5110c9470ef54722a893d963c9bd1e5b32e1c8747ab0550e78653f1c976693cf6cb4f82db5ce3f2721d46353d6b3c165f1bf8bb0abd58ca72f472d95314992fb6ca87bdc06e737889738a298fef762d8ca7cd6b915733fef8e3d380aef7531fb9c05fa54c9e430ab344ed91af28e9c3e17a2bbe2947b683e3c89cbf44428f35610d3d8f2d)
(pk 9 27 0x298ee4f8efee336c9fa1cbe0fa3c97c23d2389d19b9cacefb71dc34e8f23c8f9f18fbe9d23fec0f809f91fce7f27e9cfb3d18db28f6f23d36efb2d195dc9f3181f1d4eb3bd7129ee643a6cef56064dae7fa0cc640c656598c9f440f9ef31e6f23d1c6fab5161e4bdb14a771c4fc53858d1e5b194523b9f8070a5171d7531a3ce18a7a94a6c25f872def21f3de4f48d61c0c029621e9d1c4bdaef053fbf09d7a353bcc287caa3349f50e7e3caeaab1e91f970173fdc465a7efb4d8f50e1b90eee6f1dc769ccb79c3d2dc78df63196bf545dee243a4713f2a5f02b8c37317ce02c2b866d0e6dcfce25dcdefb13c7a319cfe9be3e29734db82297d9f0cc6cd3b8cb3dd4ca78f4b2a43fa28f5d59e290fccd1859b9a8798fbe26e9d572385496cf439ba65ee07ca4a74289e0fb1877cdb64c6557b89c672bea5e228fbf4c675ec2b2daee1390e9443a335592cc6e5d0d9a1993b2d12bbe1f58903e77ee2473b93afe7188bcee13bcc67bf1a8ddf0f8c72898c864a4700c8bea1d229f96dee95ab11cb2fe9e276aee66e21dda0753c7ee13fb685f8f40e3c70809c2a2cb596bcb6b9e29b42c5e43e8f4abdc0ff2e23c97b))
(br 103
(br 155
(pk 8 24 0x77f38ef0b3288787315c4595724e3e720dcebf4e7b257dc2a4acf9c8ef7194c5951c9bd6739e1a88aed9fe074df41c57a9dedd9512fce65f5a29178293e328153715ced817de4e4d81fa74fb8c05d5e2b888d685af94f638879c8dc21a7c2dee26d0c8f2a1571945a98885eef29f9cedeaff588e7ab92a91fb16449fe0a86a1787d9e07e8915c361e53817b64525228545a517f390cbcfe24538d2a44f88a4e3f5a6e1bb59c1527390a60e74f716cff5f3d49486bab8c1f7387e78a55cf4e58e4ef761e6b7df14f73672f4576dabc1f7784e5b150737383ad7d0d5638bc6e538fca72d061d8e65c0a1f8f)
(pk 9 24 0x6c65969ee9e1b9972c89ccb55358ee7136b1c7a65d53ebdecb58b0dc0d0f1e09e1d9a33448b562dbbfcb80a13fbde255719146ecd0172ecb4fccd7bc4adc596a3888dd19ccb053ad06b129d7d8bf8a5cc9545639c9128c8745fa0c7a65d3a8edc4053b69f1e4517fce17ee74fac75101277b145ce8643a280c0fa588cfbbc450f82acd10c16e67be9ca71efa2150fb2d36c520651472e71ee758e32a742c7ae9dabc522e2a1e1967cfe154da8d969640f0dc3e0266f8b9c16a7ba98ef7b2d7bf45f673bde3f1c4595f8f11f3e450b0dc654ed8e25dc7895624f867b511949762d0afef23df625cb53a65c590253d183bdf472f0363f0280a3f3ca711cbe3d21cbe3d371fbd59e1fa3c6e65a5332d8a17e9c0837456f10a17c5e6fb174e8e270dd1e0f9df44a23d25b35b2b99ed1e0fd0f23c438a23f88a59efcc4f56ff))
(br 91
(br 155
(br 81
(pk 7 22 0x7eb1e75a29cb84b5293d4ce6b124bb164a8e62c98e2731d12c7ab3edea55149de1cef259528a8e5587ca216df68e05738a7892f2aca27eb54398caaf59ded9c226c73921a1cb314b628fd9bea46f22d1224b0f4b58a1317e55f6cb51c1b761acacb50c3e73aae669e85c3a31db717e42959cde4b2f9b2c7419aff7)
(br 69
(pk 8 30 0x1712aec72c732d775a9bc37eb73c5c2fa3bdc1f450b0ae5e72596b3cde0bd59df57830563f6c434707cbbc8c48ae3fd681e1ba298d566f427d6af194f722a18bb740faad147b6388a47559fe639658b5d5366fb747a5f787c72c71968b51c6f21fa2bddaaf59643a5b62c973bcff07e7c1501e25d657242a0b4717fb6cf07fc47765add37bd6312328bf9ced9df1e76c2b91c5c4ae71eb2d831cac72d66d9e7f9571e2fdb99a67bba6c7a23d59bcb1fb6dba0c5f5c42958e1b)
(pk 8 24 0x6e8c14784c7d88aebd65b1c292e7d76c967fa3f6e2e283096135176db88a78ed79363af131797e2c771c5fb7631168a3d6392d066bcf4a20b6c7218d797f9683ac1517669fe3b829cdc571286ab56af34fb63ab8d117eac961fa297845b1c608a5561513bd66317a5d8892c39f6ee171c639bd63d184fbba49f473151c77451f86ee705b63aac964711cbf2d1ceb2b5e2a70c778b4b1f74598d4471b9540f28fbdabc5200e6c16dba1aa2506e71cf36ab0d86b5651c4c3baca2525a0dceabcb45944786a8f81bf14ab9c47b1daf374e78a2ffb11d36b1cef45738b9e82e05d8e477afdc2a7d595b7a2e725d8996d06f758fdb2ac6cb0e573b8bcb1eb8bed0d4b5453bcdf21ea52ec5eb28b1f5bdb15763cd8d3ea6ec76f11d63baf11c7a976379738de73daedce197e65)))
(br 162
(pk 8 24 0x156960c7ab3e1b3cbfc70a763acb935731bbe3be63becc6f762cef19471af77ca48a51f8bbe9e7ad0f21ca332c0f89be1b9df29a206e0ffb837cf788bf451e9658f1168a3c0a4758ef72780b3e1607ca3b9a2f38e70f83782a87f7d9e9d2598e864550f679de3c33d133be1df471eb9a29f6b28b2b1edc51a33bc67355d1e0b31a1d145cfbe8e5e18dde31ad91e7ab991e6398b2247bb91f5647c3844eeab6aa890fad478beef2ae87bdd8b45470c6f707e1d576dd17be17ed40bcf07c65150fea0a50c9f2d)
(br 113
(br 75
(pk 8 24 0x1b73bddb518b9f5c3449e22ef54c313cbf1168bbe22d519258c116563165ae1682ddb51a6f638362cacbf589e6bdeb0dd2e16688ea2ca574eb28daf47d9af7b54e1f5ac79f35c45a3ce779f33861683060c1b05baa51fad9a6b85a9e8902d4fbbd96d57ab3c3fac93c459647e7d96c50956541a6e2279e5471cf545c20b0dccb77483dcfaf52588bb6bddf2706e2cb5e0dd868f31946541bcf9c31391e05f6c7e4b0cc570a759127debb563e35e4ff59ef22cbde44c7dce9f7ac448dcedb8eb56fa70dce1b9125f97d7ceb25a2ecb57a8fe6f2eccb463a33a01bc7895579b8a55e757523c0c6416458fa8c95ed92bea12fac597dbd5db5188f3fe8c6f501aa4a21b15)
(pk 8 23 0x4bb1e93ea9f96d0e33318c86ee7cf0fed41b912c74b1afef87aee06f9f463b9cf9e1b8f5c30d4e1779527aea88a39eb33cc8ae73965dedb9db4b2ae7e7d9e8365e2c90e1bb0c0616836fd738cbd444b1f3c1f94d13c52bc33a275bad747d17e4bbe38f79c96473b616b1c5973f8bbe76dbb573b6738ebbe0ea3aae0cab25f9c2edd8e4ba1e77d8e28966325c16a28cd1cf1e19f47845ea05bc51e7f3bceeef97a752a3bd6c0b08e7c354f8a2fe8f8a0b48fac927d70a74bc6444ddcf3869bb5e4dc1e54a3db74a91eb69718de2b128335ee103d0d42d4792efbef50592e9d03039fac6be29de774ef2431cebbe833861d67928a32a77aae328f23bbe5b1131d181fcdd0e3983a332f013e8185f6a55c363c58fd431c3a778ccc69547c53d4f))
(br 183
(pk 9 26 0x4b0ccc6ed8e67c79fd3f675b79b326295767781bec5218e7df61512dde0347d8bf59156c1d3af19a3df66475e0a2240a590aa7c95659df3a8f2d4647432fbf78eeb6fcd1c4711ed4c663952328f76db77b96ac5c58710f6bdf0171f4f86a319bf31df9683ecb73bbe15149bf84b5cf1574e91f954776cfb4d8eb359edb9360a3c51e1c528f3f0fccb7afb676c7ecf3b85a743623863b2d6ebb7573c475449f723306cdd2c1291af77947be3bc1e04e131a6db77db3cebc448b8c66459f135455ee319488f0e0dbbe139defb6aa6c377b98c6381fa84bb2c53c29b89470cabf9651f010bf2af5b5cb275e9b9f0cbca3e19414047fcb3869f0b1365cfaf116865cd0a52bef0a52a660591f53e04c7db1af1942d23f7c0517087029f1e7750d53a4b9de7225029eaf0d43c6398f2d05a38a55ae0f4f)
(pk 8 26 0x86275af2d688258347c9ba1964f7c1f59acb788b8b920b07d3c38edeb567c520e3e9fd1ea3075c7513f22994a3eaabdd0318b21bbeed81b8e05195f68f07d650a714de3c8a5f633196b89cb282c3f778abdd3d0f7d59a9d03b1c1b9deba8f2630149e3120f906d785c49fbab1e286f99f588eaf07e597ac0d6393c43276786c0eaef29d5cd449fb70cd6a0b8c1f5736af05960874836bc77be18b3c511fd1166ddf199de7e19714705768a3f0289cc63d2193d0eeff0aadfa2225d1d2b9681f00c519bb6777bd0eb1c7e459d2d91c03c9165dc5ba01a07d276ad9a07c36cb52c47eddcea1e0b279af2af2d195ea385cf14cb4fdeae38cacddd32d76c63aac7edd7a8ca1f971b99563f471153a6389dae5b1fbd647edc7eeddbb7323b2d111972cbf)))))
(pk 6 12 0x7f7128b2e3fe3c65fbeab438ff0cc65ec2e13727d4ef8f57b719e436196f9e2f58a99e532891)))))))
(br 127
(br 116
(br 160
(pk 8 27 0x7310cf8b9c994e288e7b7dd05d7c867a7f8bf5c413e48c9147a935b0730bb4b789ac73790d43c3796dc4b4f6956bb5ad2d501d09971eab89480eee9d29c4facc9b5cb1d864ebaf36ede112c7428649e90b2cb250967daee17aa55c93b8bc4c223d58e2f4601e9fa717b551e3d357746f432c48b4dc70ae482f685f53c980fb48517e74eed21305044f4ee1cd15aec287bb4ae028b6becb6b9ec57303eb7d02d3b92173790c4f3179a6f47d8e2da1ed81a1ea10f5638b9c36d2784d3afe27dfd3a2d89a4c1a23d4b971f963f6ce5c883d22848f37af41c43a1bb606b1a85e0776d278b0ca1ca4df5752b91e8737da7177a8478992ba9b0ad515c0eedac73564c6aacb2d0b69fc3d1103a351aff55f08a1c59b)
(br 167
(pk 8 23 0x43ad543c0e62f1343a879fd39cb643f435d434c642dd21563b8471719cb65d4e282ce85857244323b4872762af9463dd24d88bf93a4ec510a1c44eefecd26eead22e6c96ceecd7e63262e1c1cda1fb6a9d0c570fc4da4be0a6ce5f1e87b3a1326c64dd5b32ed52cd60a1cfceeba8e80683ac709c53ba8fd40f97c1317ad4cbd4e4ee7f21963dcd43d147aff026b2e16d32e72079f303e07dfdc953b6a3e290a053593db2c07a78b8b1fc26c58a6e1ba9153a13051fc26dacd1d5750396d0e0291a923569d7165ffdf)
(br 181
(pk 8 25 0x2746bd640b4e4f06cc36ca7c168f25dac90daf7246731efa9a3dc253828ca4eeb48f16a10378e49a583fa95d49ee392db2a1d3eb5191709d0d6baa4962f6cb92cb21cda7c6628f50d6f15ca92a436a37240a076c93c434e2fed85b068379a96ca7e53993fdea53c56793a0a17a4d8606f089885db2332c33c61164d96079b1945a71cfb922b8d75fe1393b684322e4bb0bb640eebc9327b7926864d84c4587a42f02f7c1717c9b17591184ddf7f)
(pk 9 26 0x74896d1ea758e0a53b6f094e2671a9c7304c89fca79d32dd793ef653b69c4da5708a19bc1346a7c33db2c9e2997c4a9d5390da4ffdf3b6039ad3d2fb363fb247e36b16d6c99934ed926ca7d74f8aee33f8149e0b1334a9c0e8d42d14d8b01f8fbe71ac7432c76f0bd44b9f7e749b10ddbb98bcde3ff7fd5646c8b44a32e7cded20b07c6f99326e4acb84876c956747fef9c8b81a3d05f2c844416839fdb53b9e058345f9d14cebc2286dd704e25bc26c38a2586ce5c8f35e2b88414d75f29f694fdb2184586117f37936269d26c0507efc5668a4db2d837521444c84df14fe2ced1ee4cc30a9b6292dbd5fe279cb8cc90ba3cde09bb67af0eb2aaa484be430bb8563d394674e3ebb3229c16a9c46d9dd28aa8abdb387162cce8c8d7a713186860966c1a2e6f0b2267f62fbe03834862376cab97b3c64de5547ce736cfea5aaccd9efbe1c506c526ddd4a9a3))))
(br 122
(pk 9 35 0x9d04cf30798ae7508c9ace53e0b1ab1f1310c55b36a9c967770c4ea287c941b22fa88a893b9e69f937b9319679dc4b515be9c357104cef45db836456b0567c057239c2893050b29c3982c1b8fb92098b2f31982dc9393868b3a499b3bcccb85acf4515a1229dd468f8cdbe8acb28752a862741a6f0edeb3dc947ed274772b193bca488a76b67b2d3a1e769c9c41ade63ce7decbc93e2a118adf4b28d71e3dac8d67165bf8b6a935b7d725eac28adaa53c7d159e3323dc90c16da7f18ca484ca4fb3cae0a81e03b2746564329c2c07451e84ab2fe45dd278157c367a9221ca7459cf3449791d4e1b9238b2cd7159e3da9d63b92832b47c0f5e6956eb8e649de8f6793a5645fc7f031723e8741608d389885dd85678d6be72b1fb6518549179f497a74501a9696c3ad85930a9fd638dc4e11e77a73bce196dc9457ab82c2a0c8b1f028574306cbe7ace9ea9d33227b0864563f6f5c1f8cdad018872dd39aa4f142a7722a791597614fe26478545c2f456f8b2be0fd3e261b21cf3057ab686e3b74e8621b9ef88477f533c89ca9ccfd71386edb)
(br 115
(pk 9 30 0x3923f478a68a263262c1ca3e252a12bbca34716ccca3771ddc2f306e77ed915bdc9136d7835fa729cac1b8b910652283a8e9cebdb232e3f1be2a87b0ad5038cbf25c6e45977103765d3dace4a9e87a317148a3d1b9149c5677229dc795ed0f36fdb0651bbcc478e69e3b86e9c3f65c4c71ebfa85bdf147df1443e03fdf072593f1e5392d6b39535189c533b847d3f7c533b9de7a22bd66c7f43c1be78997c9e1732e77dcf04228a475cc7a0731a54eefe05b4e8429c7ab309f0894b29649e425f76c2d220a165a7430864a8b4d79beb53b81c15136c9106c705c27715c0a169cd395a7c7913c980fa7c4c3be7de64bb5ce427f7f8c47dc42d91c4e4f133b84a5625e3f4edf4099af07ddf37d3d99dfe4832839353b7d4309ce21384f3edc4ee833921886cbca8839332e4747a8ddb397240e4f421e81cde32a72f23ab7141a559665c86724f07dc977c5c194325c260af624c45c642798cc220a3d1ec8c0debb191e47c98ccf265c934b0c9ec5332e4b5a84fd427ef8ff387bef57738dc8ee0e03e13a7158ae65cbe2582607919b6b85cf329fd48465d0c6edb)
(br 113
(br 151
(pk 7 17 0x5a88bbe2fc8f5b30c772d9981c0cf3c8e2c4e2325846a422365668f630392cccee644b112d8a6326181cc623ab8565a95ddf65c3a65ca445ad4aaaec5aa41bc7964b6ef81c9627798b332cf4e815ee6b14cc36b9ddeaff)
(br 161
(pk 8 28 0x2289cac055916e55570f32ed0615bcc8952d15d0d46bcca0accbc615dd4a9057147bc69e150e097bdbb83bb881f7f0ae7472447450fb5f08f53c8aedc5c947a0cee1571a2a749eab895c216194e195315aae11de88af3e4da28dc3576ea31d0cd15460e69f095651c8fd99c30f87e0f3162f06cffd73744544065615d89f847f948870e92a8781c66e106cff3864f01b93f99c6f328ddcc0fa1ed11643645df40f0a9fe4579806a0dd496488dc1df5006797a8896c7e4bb6ddeb15c677edd38a96ac503c44278ea3e2b854fe078caab82d45c2ee62d1ce1dc437f72288e0cdae286579a1a96502b67b99450eb60ae2dd432cf8a42f514f2297111e3d97)
(br 166
(pk 9 27 0x1de77454eb7d149654a855c907a8af34f41acc164f99479b5865e103e576b91c3724cdf03703d0e2b3f0f5dc0f521e72a29d9dea49da8ef320f51c57aa6dc66cc87192d95416b9a8b57aa5eabd2d63cef14bd7aa6caae5cb615da9de7714f6c770d966abf269ca776c2da2d3c7a8c95d9c56e129d15ac526dc1b2db6446a315de8a07da715dc29f28ca9b7156e2a930c8fbccf547f5585931defe1976c9eb98361cdaa3d15d2b6607d26470ae3732e281f6b725b893c46162a514ef4e0deb8178e3da2927db65ced82b8dc0a55a3cf0eed69f13dc9195269f55d2a7f9d47c8e8a1bfb82f56628f52ed1f4a386a1eca87e8a87198f1483715daa95b30b31577952d03f962b36e2b9523752d0a9e1c993c9b512dbd51fd706eb3cf0d7dbc55183ee1865e4d38dbc554bf3669ecf0d46ed8cb6714b5d2a47c2c874796c6e2b70b0a23c964c8fe49fdde0500bdbf7dd29c7b5511b9265c93cf19732870dcd4c32778f33ca58533)
(pk 7 24 0x50f155de050772eb6b31def4c63fe3cbd2a8bcc88c9614b74fccb89e7f83e711e69376d6629b0ae3258e2630fddc0b73014710e93d467fa57d42f6a8f393331db05119977a895c6b31c466ea47a89973fc4607cfcf4ea63b6256b47e44bbc7125ad93bc6f51e66c6af6c36d727543d1c7753c5))))
(pk 7 20 0x472795c86116fa2a6b3866ad9a541baf837832c9c20697d440d77a87b3c1b17d393c473a23f18ff4e90e8e79074decfe4856e13929c6ed7679eb363f1dc1c6dad8142f473bc2d1def71ccc302b5c1b11b6784a77707c476c88e0eb53b9b252d72d6ccc5bfc7799ce8ef65c770bacf3c4eca9ded735ee3b75ee05194337993a86eda3cac5f391b8370b637e16d91420dec7)))))
(br 133
(br 116
(br 160
(br 115
(pk 7 20 0x1c94f87c4cbc81ed57097ce4b86da174681f659273ea914c5a6af3816bfdb543ce79f1eac488bb6b3b92e11305ac37d8a952e0929f50bb1f92dace556cb6b8c2e8f4729dce937d894654309447e7dae595c90f93e26c3dce04c5b9d4e8d25daecb017185c147fb59db2c280b9dc201cb4fa35265f0bb8d3c9f2a4d4c7afcd3c2ad539e4d7a470d)
(pk 9 31 0xb446b3e295914afb2daaf3e1a75522f7d8c69eb12d78c4a0bb03c07eb8731fe0f82d394fc2d674c161587b545903cab260382a0a21e028b22b8171a74470d17c3d7f836c721d38cd3fd7d7917c5f0d2ab647a86a70dc96142d0aca8c301e0f1e179f93e4bb44f171149d4f2a7b51e431183fce3820a61c691e30cbd7a254e85c9d6329cff1cca78a35f2653d8929c3405b4e3fec706ac85dced6761e1f1fe06fe602e317b9d960b4f0b1e9dfe8606a3f54029f4ea3f94a7479dc5e4627c6bf9b3811458fbf69c0fa2c388fd3d0f2f7d415e17e19c372585738fda711c2a777a97b73eab8b7152d58f0d5878d78caa5ea16a7d305ce8d70855854f618577c66b9e93ee30a8289e618e611dfadb8ae32f521dea54e587c32cbb0b31fa1e4e88c150fbfb934e8a6b7710978df862c8e6c3c0bbe8df4d4c8fcfbd69c46fcd3045302b0a0415e3452020b47967cfa06873d6713))
(br 167
(pk 9 27 0xb7d9af3d845a98170486273131d42dd0f16f67d7191a57ff0c1f3db854b4d7b0f0bb5c4ae56902b1c1a430a93c8d130510e21d92bed75b3532fa2fcdaeb00c6a01a1e7b12cfdaa175915453899fa351cdc61866dc0758ebeb2551fd38c372d508bd816041301d22a488bb8d1afe01f3f27346a075a9ff43c0d5f17d6df86598a7218142a641ad958e9d5b17e3503ac8bae87e2dc7b443ac9a9ae67777c2e3277ed487d9439b5cfb8d5855d6e34d8c9b32a978262f2afa81fba85e7fac713c3fb305ed2c7976194faa2fb2daf9ecaa82ee9c08fee49d0d3be8f987c210fbe0a02bbe2e0c3a7031a1feb96394e04db88b7cb617e2daec3c868fbbe6329963ec82eb3394aa340a0d3ff490ea7070fb6b3acb967b0394f2ec59e08b2cb31ce8b1e9cae5aa340b543f7aa8b54f66359eb88907c04f62b873e161444828b3c6ef89c5)
(br 174
(br 113
(pk 8 23 0xcb274950ee08c32f52ae0e5d38d7bf8aa327af236cdeccfe30cb023d14c0e976db8d792c0e033a86ae0d3b59ddb05ac8d79ae25596b3b7d0f844c6808aee3e113cf6e3e71861874e076b3ac8d787c0f8112e16e12ab9dd78f6982cf165af05bb60fbd5855495405c22bb5c73059a2df5c154d38fb8fb0cfe0b709361f76ec70971b8b3537a8a7a5df324aa9d3193c0de37082c3f256ea3c4f0f80ac7051fdce6302b8ddbd5)
(pk 8 26 0x62cc35e82de51654280daa2b8678ca72f12807f6f638693aaa2f93c5a1f7f218aee0a60963ce894253f38d2a7f4f2ccb1d1eab0d324757aa3505b0c64995961e71bded365c8f68f539c97c641a0a02c178430dbb4ee5632c710c3e2e0bb6f38fb113baacff6ab1664c67298db5c2877a955ec6bf2ca711b90d785af3ed395552d561ee10b9ca15ce04e7d70c30230a048c0e0549b920f90a55478345382b8cfe0dda59a7c6807da2f12acc47db05a8d49a9c7a59a4ddb3af709126582f398cd5ef89e2ee310d450e1746a5b2154e7755bec53a78139cf487ed98d8bb26fbe3abd5ec931af6376d459e321962ddb1694764ef8f63cc5a792df677f8db42ef500e5ac82fd361fd9ae66d2bb3c06bdc59ca8d725f6e3e10b97cfef5070fb4fe77a86e9))
(pk 8 27 0x11f225f179ec8617499db023d6345f04cff874d8bdae4f2d5afea03dae0165b5ed95750184e3e2eb5915c0f6ca398bf528d21827cf4e73a4d1a0a21ea9abc60ffcf169fc7a29f3c4ce489eff020992f43c5f8d35fbed518c22f677dfef52f434959f1e86bd7c9e064ce48c8f0e4c7e1feaa8af5f69f01e7d297632aa4535712ca1327a4d6682edc9219cb824ba35cf4e9d02b8daa0d0b05aef8cb677a9c317b649e3d0e82ca79de5776d))))
(br 115
(br 106
(pk 8 25 0x21199fbb9ea9cd7bf49e4fa24e5c617549551eab1dd8c79937d8e727c99113e5bc9bec84e596172249e3c8198bba84e02ca8e607aee433f01793ae13815ce1f1aeee0fa54892facb1ddfe55117dfa91c0210c42d9cdf2573538f49e72a9cf22aafafd0e66f6e4db6e062141bea30f681a3d478fc9753a55b2130391d8b0353cc7f61cac3330b90b0e0b9b7b30aefecc8c3ab06253fbe21a9c4625cfdea32da136fa4f1897d809389e27cab8d26420547a1d8794e176d4990eb4a7e489c44a5dca399a7dc5b5a0ff39fc8938673f19cfdf6d139b32662d3c9b43f6cb98b8857dfa98b0f52c6df9cbef1dea1a41a6d8ce7113235ecd4ee35ebedca7045c84a67ebb605317668f7a85d4e0e2e605e707d6627418398b4099637e9c77052789acc5)
(br 91
(pk 9 27 0x3735c1b81d9677b5c2fc6503c506fc251fea1a898860c886bdca0f2627239f649c1a182a7fb54710eb47d964bacc1a8d2ca0a109151a5db8ebd468262a3af4371a7d43d0d4be41c989c8e7282ad9c2ab4f8143ad1f71d660d098b4fb15d85a4b85239a7c835f0a9062e934aa79260ba7b2c2a9f720398c4f839be91f14aa262f9147fdb89a387b66052203f282d1708eebd0c8345e380ee4791387cd72781e2722898470fb95cb8a44e62eea09daac9dc3f2ce299459c53bc981f9f21c0fa19c93c894f844730a81ed728797ddc06ff094bd316ff477999627f507b3e45511313ecc86bd1bf7c3fc3e0f8ae13708ca8341773e7750f67ac48c49650ef3ee55167a11c4cf1b910370b496df552a21d63296507dc2d56bc9f140ad771b927293138104630ddd1e5713bcee7aa30f5b7a251d5e45fd36e8a372211051e5dfe7)
(pk 7 24 0x7082f96b9854fbcf5d4aa8714c1a9e586e4bc501c5443ddc836301eac1f01c2d214f3864c0d3fd1d3e62cee63393cdb48a3771a1dea07f27aeff658379f38c4fbe7ef5438cbed56dacf72596170dd1a0501099ea9e7386a7cb24e13dc9fe7124c93e15f11444ffd7069fcc36d029ce84df679e63207a3404268723a7f54ef)))
(br 122
(br 103
(pk 7 22 0x1124466f5108a81a06d59566a90d3de956b7148a3ac0f9ad62cd6a3151dce4555c3b9c5361754523362c065b3cc652602a5c897abd8a93d07c65be80daa879f10b94528f01738ca7dde12a869cf21cc5ef8a70d270fcefb97a8a4ef2f)
(br 161
(pk 6 22 0x5d48a4ab2c7e157f594f846a5c92f90e37a7152261ba791f032893915fdb2335a90c5e034f9d787dc96e2ed8953a163d84f9c59f508e3a637e7ae7e7260539)
(br 79
(pk 7 25 0x320b0b43f97c6e0f058748a26d7029462d35c081a13f3e917f4865e96d46fb0119b951e8e2df2e0a99a7008345c8885accfe7018be2d9ecf99e8a45833861d7285a4373b5c8ee42a6d790c9e02d739931381a43962f)
(br 76
(pk 4 14 0x44096d0d4960367d3b9cbe2f390dd267b)
(br 91
(pk 9 27 0x39c6b79e2b3c53418730b40f35915c93c57114f85ef50b3ce2ce593a11590393e549de085e29150ce78310ca63d9dd5603e731473050bdaa07a32c4b160558e0321cf35b14c66fcd46abdcc2f557a1014a1e2f9f03d1c2f0ca15f0092a595cdc92d97c3a4bc523b188a1a22e700dcc52215b197a8f2e5c425e474fda81a1d61fe780c2d50f4381a7314fcd0ebe2f25c570fc5f3e86a3712a178aba81e4b8ae156ab6772e0d50f1977877420d0842c232a1685dc18a211b8892f3925c57931ed2a1a7b5ab951e594ebd73113ec237a5945f9af1d01845082cb6078a35e045f9f008cbd4165e29114090ec59e60e01f527454ebddc6ca1a93178dc227b7045725c2ae5c3a571cb17a7d52033d2740eef13b141f6796dbe854892f8ca9f0dcefe77f088c6c5aa47e224d4c0e8f62c6497231447298893d148bd8a8f7388b35dc8f0322e799f6a3edec1a03678f4efea07d085e7923e07c55de2627)
(pk 8 29 0x45458311159d438c912f547d9613ae762bd9c10dfec27c55b8e67c7bd53f87b9d2f0b758930e76ac62e296ec742328e43e215f01f16b3a9e5f3176386e85aa5b9ad64420fbbc76cb727565063d2543ecf2fad4894230c2d4352f8b832178a79b3d751e5ea3292e5f6b4f9de150df9c112e77b424b9c32f854ef70443ca2b86e9f931ed1c45059420535bee29153dfa23ce22ce8b8a63bb185a9323a7decbe3d85dfc7b833bc570dc08213d3db9cb7222627))))))
(br 96
(pk 0 0 0x0)
(br 161
(pk 7 28 0x38f6ee4b751f1f82cd780d2a170ddae6aad93c111b89c0b8a9502b5c2d0bd4b8914c862c83c8ab52dc7e777f94fce2d69c8a7e5f0b4a7e11295335ee78f19b1f7186e5fa213c98473f318372203453ba4dfc07fa83b56e5)
(br 106
(pk 8 26 0x2292a23a7d255ce2ec28ea34fab39d114482cb1eac61a553c33d570a4c934311239c50339cd874465f465b719b84168f8a5e841d1119ed1e7ee3af0842eee955590df6030e6d52ccaec2ad0cdb8f2621e131c554eba7c32da4e6d256ad1c77e509d14870fd1c1f5d479318f5beb9dc62792e6587c166bcb677018b4e45050fd17dce3d708a7e294795d84e0586a1fb93aa21ddd6e1131464b7226b87c233e1f8ed868288ca3668f3cfde3423a249576c1a0fc50bd15369fea139b78a3d76c8d45f50e65b0298c8bee9f4783e062618d4ebd2390e1a14aca3ddc44778a932287d1f0150b95b556ff)
(pk 9 29 0x618ab672f2053fb2ca9a8b92774aa28376585a9e4bb5daa4715dc202b308fb3bed447e8f3196c66b50a5ddea59e78cf1cccf2c95d0e8f92ed71b887db966a3366dcc79e59a797af3136c63a0d0c5ace7f39cffa6ddde119ce8927835c23733cd4fd44706bf63cfb18d1cd4d7a71c8cb3312f57e8c0bb8f70aa4969f6ab1472544c92cf3d5711bf5f9ad4573bd642d3d7bd40f148cc3999e7f8541f23bd40f19a1f67334e0dd2bee7381f3ba29173e9c2507909dec293d8789e0a7f7bc68847fd394fb3a3c0a8d193bbde7c0bfc5c56a9e6fcd573bc1547109e6876146e8f28bc361e073a715c2a7ae10541f0dd3ddb13e342c772346301ef5440a85ce02132a8b3af1467caeca4721dfe2cbbc479f52d164c895524696626572553c05f90a1d21c52bb6ba3572ecde4aa2998dc2ab814ef05a553e73e9f50e58ef67fb875f26e4815661cc16e1194f8aecb4357b8948e2eb72227)))))))
(br 137
(br 124
(pk 6 21 0x631e4b603ed8271e7aa5aac6db9027aa5b1397def6d03c86177d993d4a63fd1d6a18e7e3fb1aaef78cf3d36871906c7eed81e0f82bd388dc6274e8dc8ed72791a3a177e81)
(br 96
(pk 6 19 0x57f13edec5f14d6e310bf835c1419e22b9e6ed8cd7a03678a7686e6d8370d89c0f3fdae8d)
(br 116
(pk 9 30 0x12647287aa432b74072dc1590b42ee33db84139d009fe7c32be19441c8f9fc850d8a7e87a8eff00b2db892e9532cca47d3e26e13833a2fd2d1fea5de01027453afd8aa93dc987e0aebec32d62a3c03db22b863d678043e9d7090a237053dce2c81ae367a4d864f2fb9f5c4e864ff26fb7781f23acb2dae03738a8ef078ff3db9c2e9f1de46874e2f8955f07d9e3f3bdaa9d60b61ee17f49a6cf69d4f89d64487c62587a4c9e9827b4fa745c61ebb9c1de0efe9d4fa0bb498c48fff860d2e62e2c8e607c8dae3fbd81ee7a729c0b5f47d9617e31c29d471d0768c5965a553e0732dfc3f1d6ab644d0801592103e9cbe7042c7786b8c2ee1260cf9c38790c2a3b6469ed97e94c54f18bcfe0242ba97c4d81b4e5b25d8b29ce2b27b15c9ed9118bfdb70b9d8787159a194e14f3e85dc7d59027193e049b06bfa3cb64303a3c501c50b0ff621b98c700e6b9c7a237f8a46cadb34a73f32efb378ae554788dea069651c9606b17142353bd8c86546a1ed6aeb2588c7e439ea28a5fe6ab354e078be573d88c093fdb17c5f8f53f3bbf68a73191d159a042ae08294edb)
(pk 9 31 0x9b18f3c86e727b841f4e90fa88d1e0f3eaab85dce8f0392d3664e7a93d7de0063e9b7eb9c3ad9439b61865bf389c8947ed197e325453ca85e298cdb43f6738f43693029db2b0c6da42031799f57b26c64dbeaf708f3d536a064271e53ae119a9c2beae35d4cf4f6d8989752421b9c2ef6d292d402f6d2bea0d21518f40e4b479970133f167afbcaa473bd141fd70674ef54989d7a6b6688c35e853e9313fbc524f2185c372ce34d5b515dc6d70cd9e9b4985dc64ffdab00744e2a879092e9ca7e11945721a8c1cf685ca79b17997fb07d9e065efeca5ae2b0dd268d3f32d3ee7498ac3f03a215b8b7938a3f03808cead6a0d915df4e33c34e218d9f577322898f65210d58363f3be6d1a1bb6bf94404041e4db2eda0d96d54ab9ddeda4b1df0e65c953fa18bdee7bd0e11bbc5542b65db753479bd669b8a3bd151f274682622d3816d3880e7bdfde63de0415ec3af4788d0ee173b2c4eef5991c9ef74683e65cbeda6413d70dcdb22daad8e4b3c869dfe069fe0f))))
(br 81
(pk 8 39 0x1cc2f476f91f16c8b899f4de55518a7bea4fbf5108189b59776788e641142c3d43c6555bf45216e6ccb8c9f3324aae5dea8fc49ef21d68034ef7b0ca242f7ee267909e44518d1cebdf999244776f9972a8c8f22f01b3c96f310b711900d3b3cccefbfc2f90f716698647011099866ee17806f4962fc06e13fc869c2f329e2618b89dc2c4b8b7ef32e79bddce9eef1de0ea16682dce3cede50dc1117bd7966e3c7948c1e68a02a9499adee2b8fee6bd1bc3a6332e79b54b222f6cb77c67959ef5558873677c8e9b3b92eab718aecf1c53c1b5ab69fe560fbd6fea3069b68d03cb7)
(br 115
(br 105
(br 116
(pk 9 25 0x3ec4485deb73a7b855c41b7244f5f1af5e4e7d523e47dc22e2faffb7b1dd3cb9c987b75e7a019ef4fa3575c89450eb7f9ebb30464b1ef3b872c7b0bd59ebefa19ae171ed3cbe21e583638b189e21afa38054493f69cf4e73a9c422ee407deb02e589e0deb97939f55c93191c4c4f2195c4312ec4628b3915ed86e13fc1b7ac2b9c8b9aa619aaf7ce4d8383f47c3e7f6d3ba9dde10f54575e455b0ccb88ceee485a4f219fca7e71ebbe0de5cf82603f4e65c86d67cb12e4c398d7f25305ca539189f8504a22cb02bd9fc845d6a7deb9ae421b113aa2b8787ca6f1fe96bd77cb39306daefb15dc927af8bfb53644c366a5dbf0d0d4570b5be88fc914c43eb3191f1ebbbf4e19fc4f931fe4d8881f878ae5c1b5f08bbdaa27e5cfac84bf5b5486da3f15d1f45119d4dc9d72a7be0d7acd3da9662fb5f56753725de73b920bdb)
(br 106
(br 174
(pk 8 24 0x4feddb49a1d066b96ef2862b27ba9e2c852732caaec9f1f5dc8fdf5e3bd39f63f43a8bb69318ebe859c1787ef86496de3bad9ebc7ed48f287ab3548831cac2b4309a9c13218f544de2b5ef3bb653adcf5f7db9f72c17f5027522225fdbbe6f7ebd41c3fda20c860fcf9368955d735384a2b73f7c2cf7d7d1dfd4072ce71d580e3f1673195466b3194d90d1c4482838931e1dea3d2da8acaf47e9bcb1cf3ee44b558f45ccb3a9f3aafd65cc779d6b12250bbbc3203cd9bc8b7c1f71af3b927ebc7755014cc2d4f8acc59673d79b3ad9ad3f166ac3acfb177ac5b91231d79c72a7ec0e27239c7c5d38f50bb3efbec3dae1ea18779e918df5e4fb1710eef4b18c44e198efde5)
(pk 8 23 0x111ce0e1f7ac8fbdb1661f4b16dfe1911ab03ef5c3503fdf1391c03225ae72e30989ddc2daca8bbaf44596d72a9abf6c5bbe724fa1e473edfe77c9c533f0fb07778966686aab09c4b2cbbcff3f0b2ef22189d71ced7a9ddc22278443f3e39847d67a739de224c8f7d42cd566446c580ddf14c797adae55a1e225989cfdea873fc362a6609caf58f5064b00c8c3e771709c4306e7cdf09f9c2e77fd4434f3b7eb11244a9d7392297794ef55590d60826614abb377dea22e13befeb123af7af3814e5af213ea19591f53fe88619f5b35561703a58779f81c47964cef96c7a1315a8bb6bab9cfb3edd7b34e3d19bc9619faddb1d7991d7838b7cb0f74fa3af1777867d41b39488de331111d6d8d97))
(br 146
(pk 8 26 0x1c6454f8adc21bf16f4592714b5c6589a6c3eefd39c60f8a5878269e32b36d7089f161be45cb12cd8857a4bd727f8ca7a906c644fce39e28dc67de8b84e59388d791d524f6b83e29b685ae703f3e75eef86e1786a53b8e4ca77db6b8d277a65564b06d6ae5d7314bbe2bb0e627709ceef87dc81f05e286488e2f32a4464b778890bb2d3e2159279ae7135e7a3bccd278362925e7ad5db598ca7d973de4c33ba194ee302894448c30183e77139fa0dd3aca0c8ab28999fae3af27cdf4eab0eb2b22e1e1d784b700c468671bbc04b964246b2d706d5265a19c2e4ee9d62710adc274eb39d133f7a55952237a8e6586be9db406e107ce354d7afd9f32c4c4b448b38b2dc8324f8d0c5927b30df8a66da837dfd5)
(br 77
(pk 3 4 0x26e776159a9b)
(br 98
(pk 5 19 0xfb4fb923343ad4bc89d4b5f39b909508878b8875a3ee11c5664f)
(br 91
(br 87
(pk 5 18 0x5f098cb9754913bc4e38b5cb60db4fa86a35e39bbe2c87d2623)
(pk 9 32 0x1c83e07c6eb30265711857e5228f909df39c8e5857264dd9605189118e2d7390e64b4981d6241f21ab32d7904f8cef9e871f8cddb2dad46511b9237948f46248e4b0e69324e3eab9081c6bc4dca036ab258268e37028f2e36ab2c0677a4c3e513bf9c35e44eed71180db3b9cdf2584e28934dd43c7a8a312837183e076f96a3d498988fca2f916cc6e0186c53ef9f63972cac267f9959114ff22050eb47dc20319e27663292d262255675e168ca050dc3ac39a3ee14176312276ba4cfe5615dcfe826eb396a9709fe42440edf465acf3bd821cc43cd5388be3ac11c4c535491aba0bb7299665eaf7c450987323ae72bbc65958e2076baaee54176324e10ac98939d795b83caf865de3f14c5aac8fbbd09b85060facc5377caa44464b8a3956a4b8a7a213fb923fb0df61325b851c79c7c591591f2fea8363ac2b39221daf5f8af60a0bb6fa298f221e1598947cae73b902286a57595ce071461f6bc852ede7d6fa9d62b30c398f33bc56835f0eb47c6e0884d8645e497a6aaf4c33bd465bf38cab3438b2f1cadc215c1a3e75e1b8be398b23ac9b392b91c6bdceb33d771aabecb73af207f8c22bbe562587cef83b5e727fab9f))
(pk 7 19 0x1ffaeee6bdfa61814efe7709ce19b92b09e7ce702a139c27727a113967cb277ddc561ccbecf2d9089c6e1ffdf6a96cbe6ab8f8596473b8732fbd43ac268906db44f7a710939f722bab1179d6eb3)))))))
(br 113
(br 116
(pk 8 27 0x510a894e19dee7658ee5707df6471ea8e3f26ef03feb15c18289254e7d1de8bb0552aebc3b8a95d8eefd5717245786a0978c730552a1cd1c7fcf8efa1e3ffcfa79f4f547607d3d0efa3db09f26592ccc94c47c5439acd0d45750f3fb92e7019ddc7be895b3439c7bee784b85ac0faed9132606c5470c3ee4b9f5c9f1e9d7b5c2d52d5713ba54d7b924f73b3c39b8d0d391a931283e6370b9d0e051c47a7f91f54a365c195dc328845725dac87d26fd2781fb328857cb7e1a4daf23ec7c8fbc66bf240fa5d8b4f864da5c3bb5e4b7ab6e470d10a4dea5525c893d8ae8f93cfe0f4e1954e058d6ab9e29aa2cd6fd6a9065590caeebd0ff9d4f148ac632ee30aa8a9e1c870d8b359739ddfe1293ea74f0e30e7fb551debdf)
(br 146
(pk 9 23 0xcb8cb77ed8ef22111ab9fdb3b80dcf4b165a9019db08cdc5165db0dd394e67f6c24e9d85cfd53b716c494e538ab2f821679f6a228d388cd17fc732e292cd5301bf49e8a2217ed501e59916596832a6057086e2cf1965df451d3cf89b8a8e01f31a5df6d3675e4766815cf2276db74e3d32e05bd26c77cfb3d8522913968d0286ee361e270a8f52665c9fce38d964b76d4607cb393329f73aa69dbe814cb8f5ef9cb29662c98cafc34dd1ae13d89c3c829551f22a5ccf4f046f5ce06a3892ebab6546a24930d93fbe8e7d7116caba997b308a7d9f527390bbd6e498840527c664c46d7f3b578a4edbbcd57d9105565194d3e87c77a71de2ac519a245936bd9aae2a76dca942a328e8885e730450fdb9737cb3f6cd7e6292aa880d624df519dc790a9196cefbd2a59e032a48fe8e3294f089c49f7b7988e4f3db2d7a498df54de8f69ee24cb91ca7778aa21500c37df)
(br 106
(pk 9 29 0x8339d3eb761ee0b7d13daf0eb0b222b7950b2b7cb72402add878fcb6e491c2c89d6f144a561692e075a787c7ab2e327f9c49f7f0893d8781f9fe104edba5a1c177cfbcc271641754279dfcedcfa7735ec3c7ee16ab9259d70462c68b2454f02a348a4ed7dc48d029654665ce1a24512c87f5912b9c2d54a7dde47b18b28f76dfa168e275e44593d6aacc61a3bbe270f9dc574e0f44f5a7d6b39971d42738b7157135e97607ecd625bea96b0ac3c835bb54f3724ee53bfb842a9eb543ac9b7f6b3a5db7152d6fae49975996e8902b5c7329c0df7cef6e279b54678ccd4eb3bd0e4bb92326f8d7cfaa7d10fdf250b5c24f87def277d127382833144e70cb69d665c960dd984e8a7e13dc37f04ed7d8904a5b9dcb3cde4449ed783459a9f40e27c79c9168a74e1649f4e6d94f15eae7e311f4ea97aacff4439103bd45b47a9c2d70815625def393)
(pk 9 34 0x1d262cbbdae76e28bf2b894c8d51b18fe4df3d669e7d93d66e731fe88bb76cac7ee79655ea3dced725dc4a7c6e7da7c576dd14ef3d1de7e9fb1f577d87c07d0f468e0dcef3b71544a31e3d0382ad503f0efde706c5b45bd065299596675ee143a3cd807b9edc30575b858bb21d577f6bb8a5bb578a6fcdea29668c772e772780f22ac9e8544607dbe459315927faf32ea779662bcf0dccc1b88ea98a63418c623a8db7149149cee54b1a0fbaa03f6de7d03c55daf4799414a5d81f5263860f4f51a7063a923f996a3f2dcb301d38884f0e1b08f52d71fa878f2539e95235d666dace5b93dbeb898a71eeb8b02ba9226fbcc498f24711f161f9e87ac612bcce3c56bd3b65fe37d6bebdf0fc14ddf1641e3747d521d64b83fc3e455c42d25d2a576581f70938ae9c7ed3f38cf0fa1af0464efbb8ee27d52a78c4fc3cb7469c40a5381d9e8773908b20a9399faf262324fd432bbef52b0dcb6193e65b0dc52ff1fed73cc0eab92cf43335e7f9e629ab8aaea976d6a1e838c8e2e08c7fa4427c792dd4ceebd2a60586adb01b9f96c4f473c36bb0a80c5331aea20fbfea5b83623210571b98c8eba1d9e3277a7d97))))
(br 109
(br 161
(pk 7 21 0xc71bb5506e3393d93fc25ccff471df94cb81f1e4ee5f2b1cde8ff1584f1fbd4aded7570997399313e060186fd63d32fb277116e2b53e18c71ee7cff056f7ce1b89f4e722cea8e32b3281c4f3900f64ff83056bde39dd733cc1f12a9dc23cdfe6aaf93dc6721715e4c53b5e7b7185d96e7571390ddb24721f2c5)
(pk 9 34 0x5c773bfc45a6f2df1c9e49bc79c073b8ef428d4f83596e13827793371618b5ce0d93fc40b5dede219e443339b01821f210e66f7bfb07b16ac0b62936ef3281f0b8ca2ae6c6686e1877f887b5a8966dceb3aa3bd8c4f49c18e2452b9561ccebc572fa38386558b4778307cd7b9e2b0c2ae4324727dec598a2b872f6219f678543396a5aa919447e5c5cd90d22b79fe3db1b54ee444f1b906561944286334987a9f4aa4c9f06725e993c42e72de378f4ef1d51f25ce53e3349bd81f4f8fd9f1711b3daa4b709cf38f67113c37d603e71c5af626daf395136e8e976849f75e2ca14c603e786ef58aca96f191bc4a3c86e153af30c1b31b849b77bd62b0301f2c4be70841b16aa5abc5f89443cad6b8ecb07dce71d86630ddeb37844ac477a36f261a03a79ff4e3fc7f895fa63931de961b91c4655198ca5f678c93714457fb841a0729e4c9f3fcf6ee836c8178a0d70b927cac8e447b3ffd46cc55493c1f118066523facf594e5f39039ec88f7ace1ead8727288c2b4e7b22cf5f5f2a20fd71a0d42f3))
(br 93
(br 177
(pk 8 22 0x2dad43de2c5777c66ee43910371a8eec5a1c65dfa90a5fe0cbfcf253835fa3d4ddd4f303643ebfcde06d588fa84e3b88937e38b1e5ea2b9fe0a029ec1a9f3fdc845ca42590181b56437381be232b36d6dcb63ce79df65c61d99e1cdaae0f4fd1ecb9ce61e537ea6f1dcb70d1ce787936d9bd1ed1a02f8f089be3e781a967f8b23bbb62bde8f6664b00dbc9e27f09c77f8b70d873cc7082a35ce9f7277d52db8cab506b65665b25b842e4f14173b8ca7c7730c4375e172ddc170bd8f73adb7186cd224f834ff15229de0c217867b08edc79a71ec43f1d70a52dde3fc863fcb2cf773cd3622db)
(br 161
(pk 8 28 0x38f3497715cede0d8f546ab4799762cb6b56dc571feb837a19e6ff1cc47d97753e8ee3048a0bbd910f7167d7514c15f5c437b7e665c3048b3eba8f6534f1647773b5c437f839b5f143fcd03775229e5f99beccf5a2559dcf322fa9b6cd0a90eff08d3b6e0d91f59ebb18d7a9c2d4eb7a8fce1866c7d4ee0a5db9c1b27dc36bc2d0bbd93cf53ff5c3f3b9b67f88d98d7b92b1fe7b7241b454a90e16f1f07318925e0ded2a52d7bc96fae6aacb5e07faeff150546bd1f7ba22dcf6b310d2ee092a14fa8a170ad393e7ad1a9f49c2b3db544ec3c14fa170b5067af881e15cf93f847388d9b8d3acc6ab32eeda3e7b5e8779b37b6b6e17b0737b2ed88c50aa8837eb)
(br 89
(pk 8 26 0x6acda1912f6a34a836cf47912028abb82e44058fa0b82fe27a3df047bed82e3d25daa7fac8ffd7065dcf23d68d6a4b4fb6c17195990a7c582b26b9e5db4541af87e8bbd8ef1ff8b86111e4b69f19705db38662db66636cd55f0a9582ed7615c135d069d66bd2d6cac29feeeb70644fb5e2b7732ee0aa7d7e886db58910dc310fb6f6451fa8c4acf32e7f96ecc2a4faf85c9c3bcee25f567c77fa9085515e671cb5453b955373eb12a5a4ff6c61e0dbdadc032ce2df2e224b27d1407730ee37b6cc88d983dbba19df8b16e83cf0ef21b169b67f1c8fa5eb16db6f8b8b8638decd58a03798891dd0d08ee6f11454eb3868f86914f33b9dec5955c63d9895a96d9ef12ccee254ebd56b96a793d11f79b5de2e315f58f6418bb9)
(pk 9 23 0x1993d1f5736699a7f839d39ed3e861e1914bb0730d25b5e1dded667f886db279977e1999177318ff6d89cbd753abb50f32e0b4f7346bd7792c13d4b385d9e65ed196e3d6e1b59cb73af3a9779139970d13d530df0d03734ffa2de2280d7ab5599fe6fa6e9cb61cacb9adc53e8d32f07d04f387447e451f0a8b389b53d10d29d6e11b99b6977c2043445ab305a79b5e723f4530c0a2b1c3f591018b3bb6b99b7c1096f580fa83ebb665c4525ad63ebd615219c19767a299df8e38457bd05aff30d736b5b70eb33ecc7908cfa3ed5e0371ff425da553c860bbc5eb0d0899f218357dfa37cd77770bb6453ac9f3c434063f7a9fe06f5c54b9847d666218beb577cd38247dede60145dc93e571682e39adbd90b32cadcdb0b4f36bdaedb7088274ba3e59a25ed3743354552a5f15c2736cf74e4a83c0b7823d6874e2e4a8398369b9b645228654c594f2f85f5c4a81ed7b983))))
(br 89
(br 99
(pk 9 31 0x38eae2db9af27a2831ef4305d4ca993cbf511b66dcc707063b5a076af02a0c974e0d6ddb4f4218fb775fd71e8465fa72783ec3db45f61a7fc4d76af36c056ad3a8d5c4d7b0f03e3752d70b90db8cc530db2836ceda6d9be152797c8bcc1fa3eeda0e2b2e00ab77093c86550476fae5b7d8645762e65c171fa6ee62dccc0e2dd862df3791b2b3aa2187c771f96efc319b305d2bb28b716f2ae165ceb8aa3393cdec0aed6e6dbd95546331dcb78726ea4be0dad464f3679ea371b6ff0cd6cf20b9aa79cd1e79986a5b2a03e571a7219ddaa832ddedb564174f61e9f1edaa5bf043720d1215114b77b27a3fae15db54e10ff88aaf7d886e5ec4a75bb65bb2e4f85d06c3c890a965abcb710f557dde2b8c5397b533c8c3a9bbc52fc7767818e13d1186f2abb5cd44cc8ac333c546be9ddb043b59b62cf86dbbec52da6d8f2bd5111bb7aed53cc594e61727a89c925c79f87961192fecdbcd997b2b6b97148f39e67b13e8cf777d88cf351bac9b5518b8a5103313ebf32eb799982d00fa15e39156cc5c7c557d9665fb167271e8c66151c78a6dde8897bdb1462bccfbda643c8cb99d5e0d866eda9c4465de215c2832f69c3feb)
(br 92
(pk 9 25 0x3c5eb3be437b3ec8c3af3d1165ac9ca4b3956e2ad69c9bf594fe23d655d86fd113be2a87b845cf5f7c355c37b355d79384496f5f6c172b3be61bf5ca3320d4ee5517e8976ec3deb5181dc8efcd845eb5915914fb32ed8fc5c95071eece1f10d6e2cbd7c138c2721a3c591713fd60bb0c432305fc628bebd3c6f75e64f5adc43d509c9751a75b847be0bedaab9bbd9714e2dbda1c56d5792c9e01c6a1f3fc64450f913d64f72e0bcc10d8630e9e2834f5bccf5a2ecde31c9d67a12f154e79bbc3da33d6a751b82cb3fcf59e836b53c9c6a703feb69f5aa3d18f43ddb0a8e49c37fafbe29e2b2c45eb6c85c4e70c2ab27ad6fb880f80cb6dc47a8f53ad42a5bb692fd6233cc0e22c5a1cff6d8b2d53bd7c270bb2de2595171834beee5388a60b84c325c61b6d87a3e53fac5b4321aaf9dd3acbc854cbb8237)
(br 69
(pk 8 31 0x861722a5b3446295cdec7110c4633b3869f62a8dee3e2e23d2d914fd6a45f5397779e645a71dc7a21c572ef50f5de173cdaeb3cb3541f16de6ff11f4e4b76c0f9e32e35b5fabe2d8dc6d9ebfa3f3bc0f7281daa0ff08862183642a3f543446b14f3382e4986e5219ca0e3da7162628bb3c2fa25ab1a2fda854f92e0eb83e4f17c366dc6eda6d9111ac559b859a448551f7189c6dad8e25f0dd971c94351a9c2e6d82fc2454b3fc7251a86171717b3b7b7c40be58b732e32f63ba190d7160a818f6db5a886ef02e6be1af080db2f1f2f48b0d5e62f50c3e190683e36d86153bb3d3c7983ffa0a91b1fd511b1f1130661b5d9bc897aaa73af708f6b71079e7a0f88ecfd643522d3986d71d587b0a5e4717241a0f9fe7b03c1b0dc4ed50bb9)
(pk 9 33 0xbbb63d06c46efbd91f20c86177b6b8837b47d6e13818f79715cbb3cf30d82f6cb705b63dbfc30d1ff5f882ee4be06c83e88e2b8c19511ebf5c71e41b30e9ecc562711f53896c310c5d062bb7e8c370ddb8aa33ed4e43f58e56cacbd7df05cacf579b5dec2777d1f1ff087b1efd638979437097f0f1b2219717b76ddf3ccb04b2981f4ac4a832f9c638eba787dd3b3544bfdf1c5c2f136cef93bfc1177e9c0bd9fad1227b90f87a87db607d4e8bdf22888e26daf29d6e0b0a538bb8de7d32e6798e32feb38f844e72370a91e0e3d5cdb2e3aea9d6334576cfb11b65db5b0f7b23d71d0c75ef5b9223615c31f74e4475fc21b89c097edec453ac5c7feb9c68961e3da787c219d787c0fe9f5c2ed96face1aaffb6b85c9e1f2ef21e6f65bbb6072ec12ea3436abd855cbbb67ff881f5f09c2ef5875ff6e3a7a75b55db65c032249f0d42bb28cfffb76cb68d6ba1a88bc4f32ff04dbbd6f11361719a0da7d437ad5768fa3d5897ea969e67f9af6a8582b2073862e283a703fdb435704b77b1ffe7d1ecff3796e79a1ddb6aa2819ebe1dc5de06fb2dc557637d9a155aa3e7fedc7b3121706d46799cbb61a3bfae16fa7d4357b3977))))
(pk 9 22 0x11fc4febe7e6c6653bcc1b6d1e4da3736fd89c9e4f9deda7991db2f65ba3e6b94e23f581c8d053d6ebcf5b907b4e538288c880a565e8349cf10f81f7b70cd9196786489e679cce5dc0169c465f6c8accb83ee1854373bb6c9f2283e9f47c0a07468ee562e1cc7b0e6863b95cd73299edc5e6055e6b66e2433dea97c195b8a253e6bc5953d1f4dc86a0f21b544f4235ebe0fd39ae329af0ca3997b4e07386a9e4b0cd53089fe0e0f81f6aec89fa76baf84f0fa1abd45cf59cb2e7ade6db83015a73bad4885cf39b2df864313cef4d9c97daa398ac21d382e9f1453a797ce26b3f04704d50523ae194ef6d00c1a7f8363a8aedb4e4550d48d8a4544a7c056ca7f89b88f3e3658398b839c7c2a86a278280a434feb1aa450d47115d8ca280ccc3cb5c39b92254354f9c31c46636a1ea89e0a798adec5a539e2f59c9df64e181ce9e0c23b465ce221bd9b2d676d0a9dc5a53af8fd066c1571138dcbe548b9b29e72cfbc4868f9b610cfc2e277b1bfeb25dd387c2b7ac9e1697daf9649f5f0c1b94794e5273b85a0e1e8976ef45ace8335ce26d9c907138cba79664f71a7d0c0df89abb43bcd88faccbdf))))))
(br 162
(pk 7 29 0x16d9ebe2f1efed73148c74998b17c515d9622a3ddfbacd1492dad2399203f17ab3cf30eff1429e9447317d8c8f0b4b6fb7b8bc968ade1eec916ac217c5b2931ff7c7b8d075958f5e7935b9ce437)
(br 116
(pk 8 35 0x650e32af85dc66327846324b72eef364bc77d1077a13d4bb8f36b861d09446de61f29b487b88873dab03bbe777f13e72816b2b54503a10abf9c8ebd3cc33bdb8a3bd6d702c1d42ab218b880c99b6e483e0d07a2c8152203725c6efa896fd67acfdcb4399753db1192b6a4deb843a399406a243e7e03f96930e6e3422c9b2fad96fd9f131d37815d9e8b526efc50386589b3ceeb54515d65ae725f03f3e0785a046f30c028e9e2af14536b81e63f50bcbd422f8127b9725dde5cc0287682d15da1d394e010f69c4dc6933185cbe77b690c849f1a2243bf6d0828c31df07c4ccbb5587894574997c2e3a27bbc866db683da3f2b2c86e49ddeb023af420aeb81784a7116e2dd43a3c463f7abbe0fa4c15d732e4fa1e7)
(br 103
(pk 5 12 0x1ef9f212d8e2e085a2f8f486dc42db2e716fdf0dd37)
(br 96
(pk 2 1 0x8e4f)
(br 124
(pk 7 36 0x30fcd7a2794b5db6554face302e485a873bd389ca78d499901becb6aba551eef8f41a38c975496c4f4e0d7ea3d2a3d7d9dc8f6a3b76a47d7119971333dcbae6bd2381c1b5a80a37d4db836b53f1d3161622ab)
(br 95
(pk 7 23 0xe7f53d4ac465b1fa29154e3b97e3d76c8af41f35d0915a7d53a7c09db110acc96c843c91ad47e0fa2808281a70bda3a2464ee76e8aae3d14c435c5f602224a983ea36653fe9973676d3c73fb88adccf2316e8e9ff5898e90c16ab)
(br 112
(pk 8 28 0x33ff4235227dddbe3b8193746dd6ca899723fea10e5aa92a9e271e4950ae45b653c7845ea1b10a3915f6dd2a88c5765b848e9532e8f2f2291db2dd1799776d1e0d80c5702bdc4ea2f5870362ccfd6ea3d26b34e445729e7dee3c91c4e553208d388e4f7aea7be62cdb11bec06d74aae6f732e471ebbe6f97a9519f57aca922992ab5c8a6dec518a0dbd51e54c8e7b0d27c36f1456fd11a4c792a80deabd1367a8836430bf3221f59bc5e071d076adfc47252f5deb5)
(br 91
(br 77
(pk 2 1 0xbf21)
(br 102
(pk 0 0 0x0)
(br 160
(pk 5 17 0xaec447e052a9315cddcb24f824b8a57a4b3b85465190d7809ea1)
(br 164
(pk 6 23 0x3b79e77228150f498f54b50e15518440f1b80c4fa2272f4239edb7e8db322248a932b7b0f51c4cb2ab1d)
(br 113
(br 146
(pk 8 25 0xfb25d65cf6a182bd4980ceee5cdf3897d97967baa31496bdf38cf2153de5369f22b9c52e5cdf6efd917be77223f86e153ba38ddb523bf314bed46b62ce2bb7441788bb6efeddcb9ab52fcc2a6bcee3c8a5ba6fbf4b6f32d43671d45ef0a8f2dd374e19b473b9376a33ef5e67195444d9b3fb671e8ca376d0d53c030b2c5bd22d99db552d836dd51ad75a3bc982f5eb6771d9e934df6ce7b329322e79e6f8bc4452032d836b323)
(pk 9 35 0x3b9fb6e2723b8e6327fda3cd7a8c5e7772e7af3e1a1c523186dbe9653ecb73914c77a479dc8f44470788ed6238a917de1f91c79fcfbe3ba2aa952f3229e69b50f069864229b758b519dd44aafcc537522915648eed8f2643f2326c239ff7d1eed8bd46dd11915f9da8ee64535d47931b1679a1d6ce7fd6784db1da88df98fc3f43a7aeadba3c31c5599e18a607955ef17efccb3fb22c38f5eabedc63baa387e43c5567148fb278a5b7e3e789f26318a69bed83706e9f465cc2323fda8c452cd57b5e391d46c6e780fa4986eed8de436ebeace62fdcbb897e6d95b3a1c39bbe7868e0db7452baa4d9e23518c108e05b751a4cac4f5abb8605dc78a6556ebed46d9c8b9e77fd1b78a5b79846786dd22fd91d1e64a918d52151fc3a8dabc63b9706cf86ed99e46dd22c79dccf455b22fe9fadd47ccde9116a87196786d7a11298450822a36a2f1b9dc46db))
(pk 6 18 0x71ddf558853292c7a2f4bb01a4c35e052649c3bd93eeefd27ef47988e05090eab2adbcf200cf8dcab32cf))))))
(pk 8 34 0x470be959adbadc42e43b164afd6c88d1e43148ac5aac639de770b92e8f3f11de6086f5b632836d701f5ae6dc47a51190f8f355518d56dad915ddfa4f036f6fb478dd71db76a19231db26e2ad5ce6b42fd27a8c7106d2a8f7de7864ae47037df02b1539d2baef73b6376d8f3fb51809548e0fa281b7bf50577aefc389aacf7bbeab1950ee151bb63d6bb14a6c0f1386e299dcfc7461e79bd8f546b57a91df62b8688b3e4f2122a24d63d6327767a2b5c37704846db5871bd13cca2b87bdf3fbf48e2609811d2553eefb6e860ad08b97c2177c1a473cd0e1b8ae172f90db88e8a83706f09df0791))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3.result
