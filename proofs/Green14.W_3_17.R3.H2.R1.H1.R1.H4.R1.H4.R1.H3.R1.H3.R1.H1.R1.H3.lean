import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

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

private def cellTable : Nat := 0x10007d800694000a200217001033caf2400450f1bc50010e3c2f040006e0002a779dd3beee400058edbb4799d98003c1d875cf3bac7a1d580035c002e8e9ba4751d18006fc0041a001c6739cd800129cc72ce7b95000be392e4400108e3b8d0006138ae240035200058709c18004e1c06fe001526f9bd386de1d06ee000c9000c9372dc4002fcdbb6d00062800074003a4d9b65000f0362d8400364d7b5c6d1ad8004c9ac6acdab55000888002e9a869e00142699a58002bc00280d1b44691a1352d01ba67e00173000d08001040007e0021900107332cc4003dccbb2d000f532aca19a64e001d664991336c84000a8c7b1c6718d33ac640011a000b90003c312c418a61cc5b0d000568005dc00110c1b046118180052400102000705f97d8002497c5ecbfaf46017930abc40018e001665d9758004bc002ca000b05c9712e6b81745be0008f0000a8007f96c5ae0002e5a9698007f16859e001e4599658006e96458cb6ac5000d78006896057e0005f000fc80085400002000230000d2b2ac15a55cadaac571552baaa400198a9aa4579512c2a84002360018d0003b8001814c52ca6a945394929ea416e51cbba8c67945800284001eca1a85000af282a0400316001b5001028000a13c4ee000470000c2729c13a4dc9ea6c4f935800369344ce0006d000cc2629840030897a5c4c92d27e964002ae000cf0009d2529412a49e001c10007524a924001a091a45000608004612047c90a3c4991d2568e40028e0003d001128000c91845e000050011022a8a11644e001c244911232884000e6000664390d21e8640030085a15000b72128411a41e000b70005a8004c40038a001c84090180079c0009c7f9fd001001fa7e4000c47d9f4400f92067c1043dc829ec418f580026400358799e5000731e2784001a4779dd00053800670ec3ae0007b0003a800258e839c749cc3a8e58002ac0029a00182388e11c6700e437c769bc3d0dd2366e14436e0014b00051800570d835c6c9ad0004f800270d434e0006b000ed8007dc0001a0020b00115800878cc32e0013d00001192640ca31c6698d00111800848c430e0001100003182600c22fc6297c338bd19e5e0d02ee001ed0001d800824004045b96c2e0b51725a0ba2cc68965000cb1625840037a001862b8ad15e560d22ac6a95500071800560a829e00189000fa800168a428e001ce288a1800668a027c5293c2989d80038400152001d5000268007709825c4c92c268951364a4000fa0018e248911264809c23c5491d000aa8006ac0028a00044228891164408c21e001610004510a4208620e0006f000128007ec000103f8fc2007d8001587c1ee000d41e8791023c40023c3b8ed000d8800170741ce000941c8710ea380821be0016d000e88007a06c1ae0007e1a8698006506819c368cd000e680014c00070318c5000dc0c23006417e001781785d80032c0032200170168590b62c05c15c328ac1b85511a2a40022e000f9000438008440004e000161384d80004c0045825894130498000784811e001f21184509e224000682188414041800190400fc2887c1483d800294001d01d875000870721c03c0de0017b0005f06a1a4002d6001360c831066180360be0019f000d3800764003c6000200a8298007782809c1584c0b02505a12400164118450005e8001a400092001cb0002103a0e01e06c0f834080190420c4002d20009a0581502e0a4002c600083000db8007c01003e000300380d02206400120058140480980037c002b40380c020050260202e00c2980436801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10020300000000000000000000000000000000, 0x469405c04440000000000000000000000000000) :=
(br 158
(br 106
(br 120
(br 89
(br 135
(pk 8 23 0x33513987795bb2dc3445e144a811d9754a24c085ccadf095bf00c7becfd66b138bed64afd3990a0757c2d7fa3c3602ed07d50170b78e42a9798341d2358d7e67bb76d851d68e77977027e2f9da8a0e779bc1af180b2a250798dae066322e81da3894b326cef45eb36808c7941d1599eff29d2e702d6941c9b3783a0277e57aa4eeda0df47e9f0a573011a9ea0c352b0470a86c054744a67c8ba0d946a1e1ab7c0fbd4596ed74b0c72779d0309f3d4fd2701586628621380d3f2759526d070753a9b5d9cedb6b87ebe7daf5c7e776cc33bda7fe985f73a6d6692b5f891ccec4b3b3f19995de5dd3afaa4e45d1012c47fe30aeb06e066b6d0fcd47180a4db493a0e9dffe250b)
(br 155
(pk 7 24 0x6949d44056137bb63d631abfc0bdd401f3abf0893a5f0b5db6b8d548a4adf7ccf294d68c8199856da15f31a4f4666d0d94dde4673e7e36c0d7e05cb7bf678c27e6d40c5ae635c58473bcac3fff760a80a1b3bd2e6d0754cc6fbeba85a6bc2fae6250b)
(br 115
(pk 8 25 0x20e259c70e949adbc08cdf601763692e889f353477d888d54708a0da48cf450e752cc7bf4d639875db41cb369236547b4444d604a384d78986561cfd5d61ebba66b1280ae683b28fc3d623d9338c6387ada8f71d78986736f27c9e6b3ef30e89f9d49303a7a4a07bf5ce9d7c6213150f7293a814f19289e7bfcf9cf9cfef8789e71dba53ac8c17d539b2394726c4ab741c172eaf41d69511e9b402fa3d36991e4dd652960083fab4c3f27576c1d2cc9f4c7e9addc3d5341c9ed233f26cee73f3a93a94d3ed7718de4aca8daa0687af130c9d4fc96fb1d11adc4b4fb4af41622a60f1b1b51a6f19b98d5f6fb03)
(pk 8 26 0x1a383aea9257c02805bb823c0c36862778be04d656074360aa6e883be10be2b8633a80b8ee9eecdd0a75959075f4ea4fa1c4ac2069984e0fca2f92d0f4c13aecefd63b0e9d525af46a0da62944eba877accc056d513b85ac21ffd3d288fc9d1e86cef1ddb9bc9f4ea2771d9d9b470b42b52c2350147b280c9724d453a8d97776d67185452a6c1a5dddc9013bd0e4f8ecfdad7af5513d05a1efd6853a7556391e5d2dc2e2b45817e33bd2cca3578d9c87a4a6b0b83102d45261d03a92ce4e34f19527aa1e0bbd564727229fc960b8efc69d544ef7d944166a8b5f236c2eeebefab4c2ef546b8d2782d453aaf436a513f3bf09d47ac3066728de35e845d3c2e40c2c6f0201e3867fe37af9c70a92d06016f2fd33390597fef31129e769))))
(br 96
(br 104
(pk 7 23 0x8f8f0aafccf768337c9ec6d66797cef5fb78f71d08d0b68f074c5fe248f0621dc6faf4cfb7731271ff467a8e47b9f38b64397c9d01419bcb6ff2b224798c8f0b6b5e99e47f3a623bb73e9da637e23a7704afc16e64a27a4dada775f8df8f5e896981647bb35d327cdf0110707ff16d4773be8ef999147537f89f514b8cced85cea35ad9c9135f3d399c9969be88a9)
(br 125
(pk 7 21 0x498f49fc747f60b81713974e7a683e65f8938e738951cfb2791e4708ed98a82adf0ac9f0704ee7bd39f48ddd2694faf456fa3323227332bb19adcda7da7cef43a064f069789120e93068895a350627b3c764fbf7b0daca87530fbda9127d5e2846ab1418d996dba67b8e81bd4ec9e3f7329a7c674e2c606589f8557e4f99)
(pk 9 25 0x1ce2f9dbd82c9d650fa0c5f3d9dc6d94d9e46396bf4e4a8bab62fb9c2396d2f1a1d893dc785bb1534f0f60ee8dcce76e4b85827f97a68d2071e6b32d5880b9a06ed7cfc9f1ef2a3a6d51478f49b469ba4a6fc992e43895ea4fb9afa0cb6bba8d38737b4680af8bfce37fd43a9d849e0508bc9b18f658f3b4af5c75394f266eb9c16be022540d91c3d8ff18cb48fe6bd1ef835c75396c47fb19e39cda7ba48c1653a780771d4c545f11b1a9a4cd4ca11378e1b7260af8ca73108ea40ee28f6ee2befb9c9506a073196cda8f29fb02c09b422515c0b150da99917ae702ef644d31a2fa9ec43be3454038a4d5db2544aa74b10b2349b9e5445c9ef18d42a834780ace5cdce73d8876f6c8e52a20d6941d068c5f14a373bd49ff416588b7ce4f6850737c6a15a6531b09e48cee163ef1c9694a3d840b9397018d324d1a6b469ec6794f4533d26c0c47641f757c649fc83b28146b2558e15d1a0b80a6e813138ec5493f192fce734fbf)))
(br 166
(pk 9 26 0xbe1f85b2e8ea8e50688a9c83b0a8bb3b68d7aafc3cd3e3195768ea8b9ffc1b124bb5858ff1b6512b8c9e652f4eaae875294851a834b3592e24e71d50a6b5273f8c7b41a9a5cd41e8c4b78d8c67d94c9fe0ee4362ca11d44daec1d6fc5fd6fb33e7332c9971c64a51c7d294de578091bcdad06bd4b1957b1928fe3359acc836f68e8943c3d921a5afa9bef48be4b34fd823df8d5fefa244b49dcc36d22535991fb2a3aa21647a9af50687010f80644bf7f87d3cff0797d4c9211c7504cb963ba4f2c7ed184f4b32f3369662523097d8cb5b1d0ce7399929c3a9c8cc6126f3c7ac3eb130cda93809de829dbd7585a739d8d51f248cde2cc36666b32be8e9a525fe46caa7c58f3690f9198d0ea76b0d3fd942113e576122e36658d37df661b178d1d718a7074949d62f18343db08777c41374afc64c349a421b35c3b2a3a1e4387cde73d683a1527690a6ec66e7ad275e9bc7e8f2ff29961dec44da368daf624cac619c74f8b5a0ec21f013290906ded4c45db4f9fe47b5d3a74b06f5390a582d95248c5096611df744e671a7e47)
(br 173
(pk 9 31 0x1ba5f12d07463077592c4ebbc3abcefcfc5b6f09bd69e6fd32757627b2d13ced9ed71bb94b60b83a6f39d3e704eeb5d07b4c35485235bf33f09fe8b89689f5f18a15275fe67818be9db5edc3d46bd4d69e44636b0b1d86feb1eaf4debaa3a1ba4277fca51af192dc75e98d7e3bc3f95f44b4275100cde56075feece7ce530f32b9859918cd2bf5b1f93ccc41799bda49e226782e333986c383a92c2ab737974bf3df2eb2786c66760b926e85a77a1c7e0ea4b8e5d198d456c8e11ccf3b2f94a311eb7754be5bfd8ba0d3abccee99260f534fbf05897a415e9855f60b2785a8f692ede807bbbffa6f888d24b93737d0a93c930f299eb18cf87773a8d37c9a072d85afa0bb8e65a33bf7dbaa4f0a896bb6c578da416351384584634b05cdae64b50e936247a9baa3281c66138ed6c8f2ff349d7009d4aeaaa7fbf5e25fa5a4a756bf37d3b1f867087532d29a2eb12f8cc17fe5e2694de01b49b42d0587ccabb47b759e534743)
(br 68
(pk 9 27 0x2750eef61367571ca3e12d51d98d4a7525f0783a1ce993b848ccb5ba27bd89e1d0a9089ed2b339998a4cf074b332d2faf50edd159eefc764f28e59be82dbc30ffd3320854725eb1e87b762bdf1378d456079879b7698065b73afce7331cf390799ca24d941f858ca712d4f3a843cca415f539d8eb8e7a8d83a0dacc464f331aeb1f58ecf47bca7abfcc896c68b85fe50a8b37bd6167ad63a4bd46f496ce82ca77e7793e6796c03659d48cd7650f35f381ec6ff0ae3a73afc1b27f294c3a3f22e46f50fffc3f0f04f0e7f85f313a1b1fa4ef54eb4e1a4989d3b1edbdea7a462748d95cc3c13a3527847b7311399f93cd4c20fa72f88e1e81ae69d0143d2b14aa38df3a8e3337ba4e37e110f95ac3ce2a2e92a723a33fe652231e924fd7a94e11d2653db6934569d4cf39fabea4ed63d8781ec63f43a781d5f8541a8719a48fccbacc61649124cfe96d85198e1a5ef47611ab96bf398593a05eb0474633e1b4c4edbdf3f7f9a52c3d4f89)
(pk 8 24 0x10e31e4cecb60b847428c541c349f1d9f93c47db84f842a678fb936324d173aa441ddf88a14ded77b99f84565f258ed1767287a621cf50ae387522ec20f4928fac2bd24649198d74f763bc34cac7b481b0e42eb20d8cd2ff73a151eb74660d43a0c88e71e83fa20ed3c1318f5958ffa77a0ab748f4bbf02b4d9c83c45187a0ba9b2a029470788e0ac1fadbacf07bacde378c7e64642ce994cd7c11c96335ea34c6855f87b1e42b3e62f63b7327c56d6138ecf5a5941e6437af92c6fbf13a9f2330ff83c8e9f89))))))
(br 123
(br 124
(br 105
(pk 8 32 0x1f725032efbb27d4cf52e7d631cdf3bd0ace445431befb11b10472b019f92254b42d40fb6d3bb62a91150d75370a64bec581a921d08f3a757c673bd4570635856a53745c9e39372978eac7a88e6b2b55878fb45ccb5e327d9c9747be8188bc97750d9cbca2ccf15bef5afb09169b88b5a153c5f7da060d18eba88be97699ec20f55b8e9b9e615074c4fa2c22be279a87a5671f5bb42a9b87ac2d66ed111c4fc2a7524a75075eec2ab3b2ed3e62f8baf3159e89)
(pk 9 28 0xf8771a3f5b6c20ee8e6af5fa15e34b9be61349a01c377b80a4da3d5aa27a41c8fd9f7ce71d0a6f11c41f37d7e85627cbeddcd17dd92de308e24fb2fe3c7ed61b7acea7d3b33c176cbc64bd095b4c3ed7c4a7525f2c10793f52e793f05dd52dc7c56d6f1fda06c2cd0bff6baa682847d2175afedba6af0929444bf6c92a12d21f91d1c833df049bc2ee5986a69d19aba83175d94dbe221edbb42e5bd425031d8ac24471876a1e0dcbf2fe7526c11fead48fa26792a08e927a45d1b6ec7e78e2c579853a027f5f9d487ec1e88e06f945b4d33aa830f84a2ccf15b48f7c4a0b8476ca0a69b75d29a065f079f688f3ad06679b2de9b9f6883db711c6bd92b5aa0658a0843693a0a02ad4960eb4b0a8f6e9bb01a038f6b411c48fd9f2753784912487c2d15efaf19b244560f09e39ea121aeb4fa91e758a4d61a76c7c1fbbb9d7606fadced2e74dee3a0b2453849f7345a37289f4ea1f1582ee6bd534f))
(br 103
(br 163
(pk 9 29 0x515f4dd6e92be6f3bc560ebb3ef9cfbe5b651e11fdfa87de6b088e499d4818f5193e6f9cf163be5c1b23863e857a35f378e7dec51193e155ea2c8bf8c7bf4aa1a3545c136851e9baf15e9bc63a06e3f939c8e985ff751ca4f24b36fc9d5e3634292c3d0ee28e8506215894720ca7f5a92e2d6e9d451c6dee38a428bcee7db7c3d9711f8c27d0a33015e3d42ad27b35c55dced6305298e7a7167e0562fd7fc23c9bfb58a1df43b91a97cd792f91a9a6e238780bb5ccb5ef1a63685f55af1af48c3f37a4a1d2e5322ebd684c6467a5691b579244a9d4afecd1e0c8db73970a39cfd255a28453b8ad057bb9f33ea65dc7f627bcbadc36536474b5a87efa4da89ce36875ab9fd7ff3ed3a90b4da17d7ffa88c77eb373aa32d754bb92c1dfaecf1dab8ed0af6fc9b966fb1f68d7ed096b37738fca71a7a40f840bb474bcd1ff84e09b09666fa26143a98c737a8e11c5692f21f4f93)
(br 139
(pk 7 21 0xe7f9e0f5aaee1b0fa75015449d56a4f93a93a7893fde947c53df41d5e9f7ea83299242b34344f8f7293a9bbf5066797d3732d20c34a51863bea15441bee7789d5172cc4246d1d055e20e9f6850ad108e524f83699f105447818c6de73c7de691a0756741b247d924b8ead4de81b6591d44ef6533)
(br 91
(pk 6 26 0x3d25c973d6a4f490dbeda47bc1323419480b45043d67d0a074099bc7e2ef3a8367e3e49d88a4473edae1508ef507be283291e83edf841f81bb7b93e87)
(br 175
(pk 9 28 0x16dbfd367df4b9d516e95ea93ac4054f6547a29d20d0dbdc019d8256bbb9f5a28a0e77a58f5311df9577075a4479ea0deb172402a4c9d7efaa00a9e92ad26d1627d136948343666416f17749016753f2899649cf33279249e026159d4e960db2bb9bc7eea88e1586f82ed86e7c53c1d45ddcd8e5df8263312dad1f178b3d25fe0d0d8cf77a089d4054f85696541f31b794a0c0d8f93a77b9e9211c8cfdee3dc23bc1b6a023c626bc99487e693d4980a76dbd0507ab7ec4da7521047668f55b7f771273a95a7a22e7e49e693cbba94930db0f46e37b7c4f2102e9b0579fcf93a95825d0dbc5dd05568cda4479206c7817ce45fbc45f5bb5c9704e7a49582badcf437cd0bf1eb66f18ae0bac42aad0ee1ba0c3dd72945c1b2758390883db8fe2c848ed0a33a528c26c8cfc9d40a8b1092d5a9fa39f63d02385d5acd6ca6f04e7423e139d0f5a90ceaef2468f24ac829747e9075127ac5e36c86c9703)
(pk 8 33 0x4f159b5bd1ef8bc68376ca5fe93259de692b187a847e2787436979220e233f0154649b53a27a060bb238ad8c517f83a46d7fa1a15a898c23f2cfa2b3e85aaceb82677b50c93ede215a93e86947e27fa8a742b6326c4f3f127335aa5c1a1d414af00a3fd1ed0bc7f42a824b37ccd26250d924fca3050cd8cd21d26c19c9c9cd1d6f2e40ed44ff5ad18c9324e486c9b1fad497f4ef29418af528dfee7d00299a7c97b85b849324dbd03292741a4da0c1d31b0ab47c4985afa9f0e7f98d06fb0fb2a67c372cc971b07df52e7e2315cd34715aeeff6105db3a24c3e93f5069b99ebd7f9fe56f7cd233d1f53d3e159b26d27c982d8b42866a5a389e1d7b9ff0e11c9f49ca0f)))))
(br 166
(pk 8 29 0xa521a0cdf45848572db35c9da723fa28b0915148f89504471421dc365d78d1d108f58b066f2ea9ebac6a08ebe82e541da3c9feb16838d23172d1a1dd1e8369c879b6c45bc5928477a94d883d9fd4c9e876137a0c248b87da52b5167e1171d7e4f491ab4282092167c67c439a693b1b51839447e3a83291d887a3cbe82835311cf2a3161fb3e0a9986cda51e72681543907fb16e305223eb231fb8a92837f86e6d7319a1e5cff3fc73a8dffe5e3934de49a2504ff92157bcdb86ea2b1c7142b16e3414a1c9c314fc36b30557af186cded7111ab583c4af2c604d10cc25cdf7fcc6ca01c5d3f37c6283d2c5effa8a0afca5db0a3fe8fe8c7f13eb7904487c461ff51cd4c6deaf8a89bc3e372098d25cc7f9a9f)
(br 96
(br 180
(pk 9 22 0x1b2b1c7c5dbc8540d235d9f93e4456632c7d1c931e84776217949a4fdb9a3805fb847dd22bf53ec38ec56913d1df9318fcd293693d6249bddb0b4e3761b27442da478660976bee398d7fccad0ada9064dc6d7327ffb3991037fbd6b51f937150da6e8eff6b74dd6a3f4999e8373af54a92642094111d188ed68342992e66d418fd1f385649a3477fe633d2c739f38fd6a6b06cad182b6b28536c3948d0f52651ca75bd4a1f937bdcb1c3d22e73761c7636019dad15e3f37bd594ed6da37982b8698015d885376cad5cfd5e4ebe23343b5b9936ce2a08075b885953738ca1057c82ad287f1a934f39bcb0a4b593c67326c216a489351364d25a169a6ed3fd9e154dcc376d7e5327f76e705726f2e6e72fbb427e94d6ebd6336521a074799ed0af42a9b9b50eb7616b3784bca94b)
(br 215
(br 170
(pk 7 25 0x5f9b8475f111f917ca87fe531475cb469e87b076c95bee7b896ee210acb1d29b2c47b84926653e71275f320c381ad22bfa2b51a7c15734f0f56e76a6e64f76cddf8a1d188956205)
(pk 9 29 0x39e8c274f7e9c66f25e4845c7b16c8574cfb0e7dc25331a59846f9eb650e936e25a7925267f8f73ffb51c5649f21d91fa616571a3a4be5476963ebde48dc59c381d39897949617b823bb4b9acb31ba6e25c73265b7f5953d20ed6923b34390ec26b76923d4dd9b726d9b7e5a378fd957e098388e6ed9438d87ac20526c34fd3d08937f3ad0ef8974ff672bbb64ba9b07abb4ce7c230ffc1c4229ffc68edac71ffec53cfa3d822db3d01ddd9ea0e99183fcb6259877cffcd63d9730a0f9cd623ee73879316615107ecc6c26ea8ee77d73e7a371bcb3730972a7bb7c3dad652c72587bf44b6555a09a2ccf453965c599d9b66dc7d85cb1e6253595b9c3ffa67296636c8544aaf3ece7093d5898c961b06a0e9f2487eedeb3d41d1e67b8fe492b31dff8ec5a6721d2f823f5f11286eed83a1685c9306630906eb71d916f1587afb02847acf7c3099e98cad1e22598fdee830b5ce5f1dc9ca1deb1fa7948ed6666501764652b2780a5999e8371dceff13c3b4cfb0e7d24eb31a7c6b3f20fe91a5cb319a1dee0e84894836318c0a09e7c3c5))
(br 208
(pk 8 25 0x2480a7f9fad5d8579d8ffe8de59a6c76f59dd6907e58eced99e4bd79423a43f618de61beb642a0fe4cb365461f15192d578ec93ae988d3e1ee8e0e6320ffe0f9d89163ab7e8239295a9f20ed7b27d1bb7438b7568fc872261b291f766234188b4bfcace8fd578ef9a1c763ff654fe934db5a96e47f4fff667f8d9adccec3e83b0abb326dbd9a4da7967d06f9bcaf4241a41f8a357bb6123f49ebcfe7a7f8d707fb7e308f9f1ad0544404cc7acd6234c3d4f9ad251b995b6a56f394e1c057df51dbea1d6ed24f966536f7c5b2d0a344a634dc462a27d87fc43c7a59262860a7b0ddb7371d7eff07585cf0a8342396669fa873ef6a93ed92c70d93cde7df55a80a37)
(pk 8 32 0x690d3d64926468d1a9349bf64b4dd5349db641fd4f51b0156abf763b24c3dfb2b33c766e2927b2922ffa8561d0d9997e6f9e21d9597c5a5a824f5b2238260ca473ccc77254c05697385af7ff20daf080d12b32b58de45f8d9d2faad59423f306f121b6b715856a92a65269f532d5e83696f1bc9e98d078e88c1a117af36b3f0f4ed4dd7f263e6b7fbca78d6238fc3f3d00a56ff0d9af9d3c4d71d41cc23e1fa7a6cf537c3845ea0d0150e4d8e7e4ddbadfa034495beafa9f))))
(br 82
(br 90
(br 224
(pk 6 21 0xca91a27b981a3392d2e75db9bdc9d6919f94b35c9ca4d0fa94dda46bbc6e06de686e893ab9fd89b1f0f50d947a3ccef7b87e1ca22389625e3)
(br 198
(pk 7 21 0x1d15909be7d315a3a49052b73e1f879b5d876569d0af296f374384b5ab49efb2b43155a0ea6cf2f70aeb5943d84315b415a6d0e2d3cf2d328da96fb6940df51d8d89726885692f24f28e5f8fdd3fb4b9e1f363beccf847cd1f5a41a2bd9d1bdf6757b83a3368e120d87a1dad5b95)
(pk 9 28 0x7de4da5420f11651947d3626d3cef12c1d615fadc1bcd19947490f9b4def525a178e8e33129b5361f28e6c74f78d3af33e9ebcc1e1f11c6868bfc1ef52b0ac7d079472768894a3e536921a12b792eb0a6e98df9ad21f363bc69d759ac1f3f12490fc9694cd5cfff8b5a4a3b9f25ae7af158e0fc29bddb3efd9853dac09ae5b1a4f118a2b0756ee9484deee7d054ce87856fb5a496d0fc4d836a383e8a4e50adac969be4f778b1ccf83a0f4ea238855dc2b11294b0dde328d300988e4b42d4d87f8a147a21b08e6f93853c26b498233e9e9385625f744a62392d35b7c77e93fdcf847fb6d846c106b8ae63b60db61ff2d19f93d16ce94477092eba51c54db684ba37e382745777c5db36a7574a5d42639ffbb6f887c5612364ebcf877b3e23e9c87ead18ad8e291cfcef7c4dbeaec7f9fe1f89d9d4de9b6b29f6c4296b6c43ffc753766adcc2d1f9d0ea33f7e44de395beb443e5d3638d9d26cef7d37948e7eec76a35a24bbed8ec89a7fa41e690ac8f1c42ceb7e23b6f6d9446292d2a149dea99d5be68d825ad4c3ef1b4a3d5f688a14eac21f0792d15e4ebb6529d88f95)))
(pk 8 31 0xee757d249587756a0e3f105cc9f5e977fd2749378304dd8cfa19be7528666bd73fa86f5de7573414841d4397ed3f5b3b3abe8fc77e4454c1a87158667666944a4b6557ae7074de629fe3b2b43b48fd3a20ddb285a93bd5a5071fd13feb4734fe68d8669ed639c0a8d1474db0bfd043b83a838fcd2fd9de0f890570cffd22b71d893962a5bb4a0156f25a13961bc19af29ae9904849e49cd61a22385f8ea0b4ef1534aa64f142ca76e682b7713c84470f))
(br 68
(br 102
(pk 7 25 0x3eb5b3fc70d7a80a44170933ced7ee739afa153703c54638934f4cf95b5c196f35f3abd9a17233bc7e8517f9c83e5aff6791103cac6f82d2f73ba641534f1194add7e8566b9d373769b5cd7151f93dce48d2cfe1)
(br 80
(pk 6 24 0x21499daf134ac24dfd3f805d427d4394eef576c9341321f964eb26926ef2752b24dc6d09ceb402b5d3c2dbd77a9b51364f587a241d4fc9f)
(pk 9 39 0x42652cc468ecd4571a44d2a157a83292efc75fac7523872cdb7a86cea90a3a59ef7c5982e6d1faffb6d08b325a49b55a71aee2168436e4c2cc88eadd0a84f85a2b495ef3167f49d439269e733339b7cea13ddbc8c70aa489e2b27e757b9261d3eb78c7844f3f438be04634de77a4ab442b1cbe968571d7e52c26f51f91b742bac24c52759881b2125867d13436db263f9349206dc99660a909c6778eca141d0a06d8852c7fdaa12e26babdba4fa992a2113fa357e0731351a1b9433701413adbbabcbf76d6653f9dc9b742a4dd3e4a82a4fe27d6ab424b4c4f41dadd91cc652b54b2cda1933bc9516fdb2d568506854dca4a6e6f549a59a070134dda10dc4d254253ade89fca7d57d02fce108a93aee82a6a10a7c0712c9e463aaedfe25a7bd4b54887b6e27f0853e01c6d935ba15668e753dcc214fa1ce6de43c9a67cea3f8c4635fa15fed1c8dce5f33c933305c421d447370ff930ddcb0d9127bb6bf7633d4d241773b425298cbe3b4f76d7ecf843ba10a6e9f014770754993e3b2cc5f3b9d56cd1d66ff8bef2b55b60d41dce92605cf49f319ab77b60ac4d13cfc3f1ef1d3124e3405d7)))
(br 186
(pk 6 19 0x19cbbde5dabf4b9333cbe92029cccfc184fa61d59cb5a4d631db5c11d8a8a598849191a98bec3b807cd3fc6c9f)
(br 102
(pk 7 21 0x446ebf26f8e6797d4d0a0aeba3167f4682a42f511a781a59ab50741f2c8209155aa0acc4bf11029ba7d15c12d518eb77ab080a8f734290482457c82242a72e0c83a302e9ff60a837693d2742d478ccef41730149fa1)
(pk 9 29 0x7f90ef51b8cfa78d50388d3d3667a4b8af5684b3210426b0b26491e8ee06a3a9080e6ef698624d1363c1733ddae2a48f4956bf1c67efc4290926fdaecd49ba840dc95109ecca133e07936d75fa155a599c651d6b13477264c9f0857c67ef50619f9310d390d310b1dd93df5241eff6ba14243bb363408e8e630da4d7f8b6aa4b35d9879a1c374c4f6d24f691eff8513ef4e77f2698a58967611f533d7ae750a6193c762b6724f2fdfb5edc4b5aa029071e8a82d12eb59ad75bb9628eff0d0355a3ba0a2c765d249c1c542314ded288c536e30346e18bcb4317d4c34c4b30cfdb67a06c9a49a2a10e13016ee25afdea0dffbaa4610ad569653b489cd3ed08def2e74054f06ec6879d424b37746a212fc996a8d9ad983d938f27adc8f5299b7e41e9876ff7927b0bec9a48135e8be2a2fc193a87514289a835faf44fe152f8846e10a996aa3105675464eb312db6547afc8c2d2f86e6d49a928372cb30a9954cbb937269350f3aa626959f1181423d9f2f96dd3234d8f4b551a9880a038e73ab4adc44da83536139a7c28429ffb)))))))))
(br 115
(br 96
(br 140
(pk 7 23 0xa75b23eb27bb35e12f44996061f38cbde637c54d7d2bd5cf8965b7076d39929fe360151f27fb5acc5b9752e08a2960d2f75ac50305dccb332612c798ed856d037a9b7c617768f057e4bd61f7fbc8adce5cf1a5d85fe27)
(br 161
(pk 6 21 0x3bd61b64daf9883bbe7482d28ed69ac6e3339f9875c53794743155b8edd23e085bcb5ac8efb20db63bd649a2af344b6c7e4b01545cffa25aee25515b69f1068ac415adf5)
(br 105
(pk 6 15 0x38e8219413d19fb9b9e774fbc8e4dcda83b6615768badd41bebecd458be3159ce5b31f8f46d35019341f303bc125f8e1509de5ceb62d9eb498cd3)
(br 91
(pk 8 24 0xa214a9e0c77072363d7a9625c11a3891fcb92ead0fa0eb5599fe1f614f83b9479849661cbec643f031d97a64b1df6d25984e028112d950736a4d2b2ee9325a882eed7371c7be4992c08af588349d15f857bd47b74bae3a0613a0e59a5c6c831aa86ff3890697623fec7d49b9375fbfe8bd5ce13b9f2cdba25150480d53fbd48c42e2768601d1d7df71f5827b4d76a72ba92c359304e104a4ffc938309dd656498d8a6f40d2a7fa2c2f50fdd927ad7bcc00f5bff9c9b804eb493e62b7f975ea1f697bb0813d)
(pk 8 24 0x1fe17838a296dafa05fa5655cf86e0df77ac27f65031014df44a3f5c506fb47b751880ba58493a0305e37fac56396dde8b1062b3359d99006ca360746b58eedcf2cd6dd699c857374b87746be8ef9857ac3d4df9e47ace4ca29ba3a5982e0dcf4cadf32d6b36c9bb2b9f0147584b37fac720e2a02996c483b6da97740d6a4a12f9a3d621b25a83a7edcc26d6b1e8ac0501f53d42ee6d9755e05e885783a36f1bcbfdf605fd46f53bfde41d0e44acab549a83814411b78d1efbeff7912a4d2eb5a5fabc9379e25957a7c838a9ced8926015d9579dba2dd5e9438f27cd76af1857cb8a2d7dd9a19d462fbbb9b4567b6fa46d218d15b39f0ddfe9339d13f)))))
(br 90
(br 103
(pk 8 21 0x29c32a727d44da7d9ff6cf983b941ff19cec78b50df2fa29497d2a8a340d2bfe8171f30db817bc41d0102f9c9ced394eff6d2c6d5d81bcea3f4ddcf9b41d4624be78287c7f2c2e61f3f11a55f8729f7456e3f76d1abc5055ac394c130faf59cbe87483611c92e3d0f07fcd3e73a7cd2ee27c08efea0da54e333ece28da2e78e785c69d4f18afae9b92d3c3d072cd4786a0d6e255c5e315d6cd371ebcff273fd51bb32c53f989eda73f23943ed19460769b6d1ba3d62f1a5c7a53cea1ea37d2b)
(br 89
(br 208
(pk 9 25 0x19a4eb2eeaf58921b352c4b58a06fcffb25e2683d062abc50e4367c73c18db60f4fd851349f2cf4ee06d688d1e67c973719c86e8d0623bbc62cd2e5709e46ca04de977df696115a04d3434eaa2fa4f65006b50b3a2b8afd6a709ea86f028315eb7237a83a27a8addea067496d6ad5a58426eb219360f37ad467d3eb1538b38d66bd594644b76974ea01121e8e1276f55a917d3d0ec892d3a822374646a7c47f41ba31cd0ecd6c432570a38df74354ebe35d08c6709d9af2af49ea7166df6e0dc5749acd1f92e88e72b93790d630638279476fb9a51a74ead42a9fdcfffcc1b26cdeb6d447a69d69d5135b40eb2181deb59f0cf9ea5f584b9190cae6f334d4733b90e9d91de36b905addb017d37a86609ab46bf624d4ea51c7e0f12bd55a29dd369e6689b3d4eaa28f4dd2c9b8f4c85c691053f22b5006171aa8b281d5681d6118f089dfd2888f9006dcc87ada08fde68315a44b5d375077692df2de96e22114180d95ce9ced83abc4dab16e9db488f0ef33787efa6dfbea703b6ee7d3c6ea0fd7327b287b446aa7cd024ef48ec08c825b477038d506fa8f9d)
(pk 9 26 0x35b3eda862b6d95934e73a9bd5a27d5a7a653f24dcd03bc866fa6e2ba59661f69bca07e6abd05e314b2cd3a86fae0ee9bdb9f647a58f5c637e34479e8bc4deeda85277abeb589f3aa6c4645fb615e7eb766a6e82628e7328ead04d7fb2a82a74db4a1239483c7a5661328ec8f2d90c1ef55ef34dca35ae740eeed44b3126ecc64ff352b60c0ded9cce7c893eea967f44ee3b6476d1dab4398b5171174b4dcfcda97cd064241e176119e905a731afd41bb6d231c6519cdf53a91b4a0e3d5e2a72b1b16f3a93e3de784f358f7c61a8d3c9f8d2879db4686f5cedd6b7446cd5693f9881e094fe655261e61afbe3f13c3aeda4ebc450f980cde27773deafa46d2ad8f13ce94fd6a0eaf113dbd9a277275e7918e75be32976c5a739701d6b6e912b3c64664ca6f78c8db4ad0b4cc733f4dd6ad273dbce61d5bb3456516d19a0ab48dd81))
(pk 9 24 0x27527b5a3a275662b06efb8f13aa7c6ce69b3cadb3fa182b7647a0c77fe2b05a7fcde4774ecd29ebca0af28cfb60acbd2b82e062eaa586e53225987f3a9db1ea09b344bed275fb8d28b3ed22cc8cf6752751b5886e3dfe3975fed740e3b91ebf6bbb1c8c5170df8c52cf18133ebd5a8436ff4137b493c96bc4fc2215aff2a7527b2aff1684a86e720353cfba6026ce46add71d6e331a2307cb8cbd573c6abf479e34f56adfc91d614b9bc51019f85a2bcd0f4d71e86999ccbffa4f672337bab56a32a2cd7c45646caec460f79845bce7f27e6bc25e8a77e7e64533fca83f832e5dc7e3515d1292b4ccfaec0b9d9188b98694ca505ea46ce5a49e9f399df8cae047a9d817d83a20702dd3f286579f72687bcf20d2c01a1df9453ce6028f5e98262b82edd075c60df8c47db9b8d64f7abfd4e0246f6e88369f09f87c627ec4e6d63d14ffee017fcea4eac2a31e976d)))
(br 78
(pk 9 42 0x767a4bcea6f6546a650dcec1aed83a1d5d5eb527b3457716512e7744d2758d293793fc57c5eed70a87b622af839f5cd367fa2e4ea964db1fddc364312ef3abc606d0319e578cec9e47cc4bd72eff133bfb8e227d2c0526c2773936d623b8361d66c147fcea81905f89ffee654db6698a1f5c53d1f91718acd20a366bca25a7b4740daee24db8e89d4ca9fb96d24f40dc4714264ea9b7c5ee1e936f70f46cda1f538af27a7cf8a922fea25fb306d83ac5633790b0d6cae74783a029bc7e4fddc9e20e693abbfaa70f45ae6333e9907b04661d5057ae90f60c561eb98ac661dffdc43ef8f79d275cdfe1e990f75c66e21ed89cea07e4a5a1807fb11f1aca986e5b34d2878d78f1593dfe156b796e9ccde2b7933feb7d12a6267ff187ee7f601d95088dd4cff15328d87f2e05accda73bea69b75d48265c4fb46f704e73fb6b39fdc3f32cfe6f50cdf06ff5eccfafbb77a9af491d2eee21e7a388f505789bc1e38b2eb2cc1d7dc273ebb9c625654cdd250fc8fc2d379676a8183625897cc82997d91d82ffca1c75a33ff344b6d39c0cbf6f03749cc7c4efd1a7592d3c1f30ebf54f9621e8680ab515a066d279981)
(pk 9 24 0x410552dfe796b7d691cf5b9ed28f19be957b7dc41a16029b4c3737abddf45632c24b415bd5896fa37df4fc71ff13972d5ddadd8ab82791b7bb9aee8c3ef140b49d995ab4100fa8070d9e96e6b50e0b9df6cae5a0b7ab8a7d5eb4a0bd4f43881f26bdddbc02796f655300bddf56e9bf30f5db08c136582531392c4b2b23a23fd04b74bcad6f510c60bb5332f3d38bb9fa4eca765b410149655aaf611bf1e336ba8957fe9e7d944ffe7193d32f96473757b5638949a83e02fa1b1fc10060a304bcbeaae86559c63c8204f93d9b8d1e0db88fc66933e9e5139b3e1f15c9eb7e591fae12e3deae3a9d91c3629c1462a0e938f5eac253a2fa19d246225c422f1bff9c3668f52994e3e4b77f83af356399e947ca31e5364b58bc651026f4f6f83d714156e09cae9ba8b3bb50bc6234dce2a64f6fbc8052cbbfd6bac75a7c6d25a087772d4d948fb700efb6b9e6c59b03))))
(br 111
(br 139
(br 140
(pk 8 28 0x9249d61ef8fdc52759486c293f49d7da85a112d0fcaeec76ef47aea6b3b33aba46ec99d8edc4be65a8eb423b37aaf5375347d0c1fa6eb44b3d4470e9a3a7533077ab02498d1c2bd697c093d5693a6c9668f43359981aa622f8b5bb01a0497a4ba95e50dae4836e3a208f0335b9f09c9b3b73a0e8d2544a59bd49f163b275a44bd6966f502013349c1fa75ab924bb4a2ce3a68ebf357904c5749a330791a4ef526d3a8d8ad0d86a4e9344bb86dc6818e7e4977e7c580321bc692a2ab5ea0e97f445944476b8cc0ad97515655b8c93b73b9e4afd2d8064ea5d95273bc0408ee3ae511b9457c3f492349a2549d2ef573cde019de661b02823be89)
(br 105
(pk 7 20 0x1ac7a2527cef347f50b67a256a02a0e1f49d925bfb3ed36075d7db4476911b17d4d26ed24c89f62735e473ec79dbca1b67c2b8262e6e7d0ae279d1169d4f047d7274f49b0144a8db4739d6af036eaea89792666b8b1c69e7aba94ab6a9364f4b83cec36116750c7b64977a9924062273c4b889bb74cee4792fbb3ac91b3bf7cffa0f2f996a9d592f03)
(br 95
(pk 7 20 0x88472d8fd168f6b8176a430fb9ed245ad9f4053a44b55da15d4a8fad08a2e0615c1fb425b0344050848b5b574be3ea1bc08fa064b2b65ddb4c359ad693a1f2bca67d4ea07640d059d68fc094740e8a75caa707a9d4962bc3e81b652e5d41594f55efd36932d53c92b481e92d8935df4243e0268b1c57c5fd9110f56da4ad2fbe81006b6d16d2fbed1f5a0645f6bb)
(pk 9 25 0x39e51ea93c0522e4eadcab8b4b87e3de797575aea24eaf14dc6671b9e21cd0fd7cd7d93347d03fa7aa7fec7699fd34c2bc043ee7cea47b343f9719b650313c0b2438d0cbbf3d1ff4429b92a0147b1626d43d922d3ddb3e8f80651927d5f0fe99de81bd7edd94c47d122b600af5fb15acda2ab2e93a029eb64a34e13784df112adb10bd53cfb2eb3e4b4b86d9540d6a9384b4473f41c3c02a394bba9c76a7c2bd13bcf576c592d4fa409d3ceafc9e714bbb67ad597703d5a49b6a1b3d5127a2cde3f32bb1988627e3d09cd2b593e751953d56ad4274152e4d92c1b863cf12eef64b3022751ebb1a381515d57b9a6b2bc08e7ad291f2e4eb48052d0565066374e4f926725eb9c014f03f0d3dfcd71ea81bb8af49be7903824712b8f139e04c22be24e0d3fa18220f862a24f17caf1993b750895c3e35e6a863315ccd1b78d2e4f921c6862bd247a8387f44beec3b079f8ef487c6692f897d7400f3c96bf0dd0ce2494f6725f8f0f7dcf6939e462c9727bed7887c1a4fb9f5bb35f17aa492c3693ecfd93))))
(br 135
(br 140
(pk 6 17 0x17df5453677b4eb1980823d59b4a6efd623a23349c11eb556f19b4ac7d11c0a718ba931b1c448965f78dba13a9c58d711d6d03)
(br 105
(pk 7 27 0x15c7a95c3a1d495647ad50cba9d4da0f4b34dcdffb0f75d5a019be11c7e93aee9b95d6af571c08b6ec19f4d8cf88f4dc4a66e843f64fd1690f4704c4e3140605ce97fabc27484672a40bb52676712846f975265f3bda5b471c8fac0eb8c26e9d587a36028b6199e93efbe5d49890fd5b1629b8f5503)
(pk 9 33 0xd6458dae20ff5ecbb5d500f294f7703a1714a65d3ba2db0d0daee018feb5030aeacabc2076ea077fc0354abfca0471c3a52b58d5ba818f8a59c817bf7f80aabbc4a19eab526bc476651d6a66d9d4f1431035abcdd1b768e3566ba75dca701baa0bb08fc3d14a7797bfaf497e3e818e2048b38ffbb05f353682ed3ad437fa740dcd67e3524c84ba06cfeeec2bc4969ad174580a06026ed57f4fa2b27d07258f448be1497f584ea55b7382ccb7f60f08eb7286baf52ac7e5d36a89d353b5dcd7445b7f8fd4b09ea9c28eb09c9f00fd5ee209f65030fc2ba3161ad472ebaa83b42e708ec209dc4f51661a704fb29b03e7a363b076ba7a4b46288527d5e83df83f56887abce34993e81b589364565b07c08d40baf9bedd2fd7404702ff1a82e9b00a7dc41f28fa83cb3028caa45fbf9d4029d543274be7677a9c57f100c0c2bab1367f926047713f435a9c89fb6c24563bd7d4503fb03b8dcdc0205c53f95aee01159efa86d08fc36ff03a3ec212ab3d67cb5379ff56d6123fd713a4ea49a2c0768493157ceadf07c24b62b6b2af07b4ab56d8d544029f2b802ceaa513f1bb2159e8a7ff15d59fe27342d967f00e3f2d8d75c82b8a5d3)))
(br 151
(pk 9 29 0xd69211d3aad5ae0ddc5447f269d4b546ccb649cd4a36e40f1e49e176536b5b791c73a512b34949143c980b052894e7208bbd75ce0ff5813b888eca49871378477814a24249ae994ba97e743c38a59c611f3410f26d420f6baf166f6e8a0a81dce07fce9d64dc46c0f8193aacc1b76d3e1d897ad4df726e78b0569b24f396a15b93e71a8b9c774d1602fa9441727ca57daea61bb6f54b9ea3e6d03775d9289993a0fe5f583e766a015ad2e1b76cc734a4d9a1f113bc666d6c84727463b2d1db9d014661b27d456c5d3b2b125122db24eb9dae7193015034f24a1c2b49248ac66ed0e11d2f267dd31ea368b4b80b6e59a7527eaca6b7296b94e4dea4994d1a6d1b83524934b0d4868b9d01d1f28ceb0e4eae31d93ab550328a9c58f58b690296e53872cca74456bc5ae0eb9d0dcd99b2715abd4b340d74d2920fa5a4e9d4e2d42a2b538d78a06f54f9270f9b56a2b0143f7624930945be2664ea8b97ff)
(br 155
(pk 9 28 0xd912e9d1368cdf7d2e0296ca26f3fce7e12376c4ae7568ccfc02fa803738ee61b51db697e2c34fad111c69ad41cda6f1b68b09e83d7f8cc8c96b9eed5a0f68f6caf2d566691f86d1d0757506fd9d00e2df14741ed708e4b8952772d9a719660f69d1f0b74bebdbc4512d9bc1eaafd23f7631c9369018038e8a3a5f0eb06955e3d66d83b4deb452e6d73cb3118f41e253688cd463a3a0e967acffc2babbc8b69478472cce325a00d1aea3f08ff86e060ff4b5bd47a9f13e36a74971d85c9d0fcde36276ea568162dda27c68e839e84eb502f2e02c586f22577fe91274d4a34dddf602acc3d03111c13e685b4fc0c7cd61f9ad099b38b2ea06019e9fc8b65a0fd2bc42e6d0db8267793aecc2b31b423a98f68800f585c8945cebd0ddae5d1b4f7fc1fa754afbe2f998df7511a7dc40b83fd971d032240f3411c9d49a94be11e7beffd1d85b05cf5a84a245f69c6ec05075f7c03379160b334b9463b5a1b95a6d1bdd8470fbc69719c98dff4fb78945f566379dbbc569e84742eed3da251d4268eb30f4750cd9f0f8716d00ddfac369eae9163db53ebd79e23ca3eb5a2507a4e1dcba1f369db35ae97d92b)
(br 171
(br 104
(pk 7 26 0x14c571681ce2bf9330cd1d48166a73b84936967f61336a6d27763150529cea24bb3f2de0649a07d50fc08043c0622dd4a36c9ee75ce9205c22934ac2e2dd56baf41e2935a22985b9d7a02521dc6a23a1116524595bb40c07e926818f8a53e5b)
(br 166
(pk 4 9 0x1847e3311cda0205c965714b3)
(br 164
(pk 7 21 0xc73f078b235f93aec629a4cc33d1c53946934b6b36dcb59fc57761d2cc4a3f1d84e9e84724fef80629cc587a1d22c2ec2619d44a05bef82e7eed9249007a47fb2023b9fbb895c43dbe3140e80dcb175363366b4b084e599a55ddb261ad44a0f1e812496aca3f223e41c927a33652cc7e9d43e695a3af15b)
(br 169
(pk 3 2 0x5b15bb7dfd)
(br 174
(pk 9 23 0x4985c0bad9a3afdda524a86d5a64985cd1d6dd9254c178e95ad2046f7a8080c1deec5b9d7ecd49fe88b88ad48dd576a917f4f567c3addc9337ca56a839df91cfb1a62fd4d1d19a55b65984eb57d2b22c35684ec9347784e2c35bf5231c8b9215f36c8ee7f047f550d9ab335793a019243493771257ca4d4fb9304f5a09e6e76fd5ce8fba7a113a760d655ea52d1c9f71d6c778ac886d5d74608e368273346d093a237610d0cedc9b2a6cad2db46edb354c9d5fb9cc39382738efb2cd189db50372b9dea040b8344ec97680fda22755a5b6934ae23b6db9f0ebd44a047a3db004ae4ec9c92ba2de91f879a4b545dcbf26a53473322dde0e87e1e7df19a3051e4a3a653520cddb578bba8bb1dc97a85c41ddef511ddc92a3ad4de03147754c1729bb1968791b726e75a45ffbdb127b651fb37da56e935ddea5988bc6e76546b423f7d0207a0e1dc1e894c88ed4703ed405e8fd2b71)
(pk 8 21 0x8e19807db697df3bc7dd12b368eddddf1414dafaba046eeed4c6395bf4a256c3262f966935dc9ecad1df40b9dc2661bd4a27e83bef9dbaceb3905cd2becfbf3a869773b6be761d2ee4a5101691587837144ac8281bd171760580c47006023bfa7e24cfcae15b6894a3ea15aeeb30162b7d026d3ebb9d42eb2ab416c326ef289773f0f1d46e94fede376b8ed773a28445cf018d2e2ec67caf3472ffd28a4c3bb5c033abc65669516d4611d14eab600d3e8b))))))
(br 107
(pk 7 18 0x24d5bc58d5f44f47a83c5aef2658e45ec808279d441e2d3c0759f7f98a5319a2c047b1e2f89eef5ddf1329e8061b4b427cea3dea84fff0ee3373aa18f4367125a5f3f40c3f40d24e23d19b9d29c215da83f14b0c53af89cf8aeb4974eb6e1fdb54d93315e51b5047818de3f40d78a3d16f892d07408055145a7549a787f9a05cde7a41d3a92c7b248b3663dba3f05f6fd)
(pk 9 28 0x47e99a37ad49b01466c2e7b97cfa4d593c29de897d94da13c67f455a74053f3e9e86c9d4e7c0bfdc9a431aff9772794a0add1ab65cb25bb43724c23d5bce41ee725f15dbad29d50c5747d56fdbfe867d55b88d29726dea925b51bb8453c4703aedbfdde491369d73936813e90765014367d333bc93a39c96da438fe93613cea713e88f78802ce68b744f9d436d2bc75086cc2390396da7ea13b1c6d6f66892ad3be07704d277df76a4cf5f4ad030d49e35110dcba7128e7e5efb9e2b56bb676dbc034d9c6136d3e2c7c4ac0a818b54aba23f669abd78bb601bb5de6a17c4968fc6c014ae5c33ef56a166d92d2eaf141caf4844b600cbdf2d5ffc2368473887d1602949abdf7cd7ed2e806971f87449a79fe26c08eead0d89e46fff8b5d2e5f4e87c4a3a4360e9757be56fbe52806c26f5dc934e8fce2779ed3)))))))
(br 113
(br 96
(pk 8 28 0x1ed5a3d0325a0e02616d4f92d6fdd8d76ea2649f08bf9d238f268f5e8ee793c8d543418cafedc48c1314bec9f0f44f93ec2ebf6caf4d31e29699209e641d5824b1049e8ac05b20983765993e872075ad1932fca7286fbb5ba5d30f41235c99ebb01450ac493830abc6322708fb76926dd9e33d6b25bd46506026bd09fa3cd324de6ace7c71a9acc927f427472e151aac4daca0ea4a343bb9d7b966bd38e92e75ef073cdfbe97fe324c27097b1e49d58b10e990c92824a37ef219d69687126bffa51a66faf424bfc2d61384719e6161e8ef61e634f925a4d6cdc733c3d8f4183a16bb38e04123e1e959ea9f438c132db8facd3f44fe72ca46442976e5bec4af57929bedac65ea12e69793a7)
(br 102
(pk 8 25 0x93bf11f3dd159ba6ec0fca15312fc2ebd3cebd0ca1c190ea41d3ec4a9c6ef90023aee99f7ec21281a0c875ba9d9136bf00a65f41d092cd4e3d139ba44734d83be42daed2791206ea5ae4d8a9b3948e9e9b33124cc73c89cbfc229a740c794d909ba13a064481a31d9182da4a41d014cd10edf652538741b9956b4848044e81eca628d1ec787dd394449ce9933e2221d936429d95288427bf20e34d95fc99e6063dcfe3b00dfcdc0209ddcd2fccb451c1d0b0c9f847c9a0f9a36907fcfc8ee48933751f31dc901302fca6201d20a9e9cc8436ce65adfa1da7083e762b612319528e7869c28f318e5afa9ea1c7341835db31da5070f5e205b78cb5db96c2a7cd1ce34f21f03ab)
(br 90
(br 103
(pk 8 24 0xca76d06a281d6aad73a169cefd32d760253958c3061d3ede274a7a5997e64f18da344a7c4f496975f9f927960dfd5c1338e32d7d31deaa61f86b087453d1dcb53ad4b7ad5fbec79a38574deaa74d83f4b5665b9914dbc7ea79d492fa3217cda471d6ccfb10ad9add436bb43cea6ef5e60265ad22b18e73b576d1849e67a7a834164d9b1dd2815387f3a91f919bf447e4653e23059ce4a34a20f3bca72a4e66e1697b816def5295db87)
(pk 8 26 0x1df1d24b1fb42a07f2f18d43e0baf5067902d45174752fba0fc6a1a337e5fb2d1594c49f6126b028c325fd3c215c3b59fd10fab506fa2b43b08a2ee9d36110e896d8e511f9b5ea834943beab59ac2a7e6516951a0dd020d41d06bd53a6cef20fc71af95fb359f38e52f194acd656949e588bc78ec0de8a75074968f7db0bd4a4d70ecf876974f4cd6a7075ce5cbf3985b483a0d41cc8969f12c4bbf12378086bcd0715be822e7f3abebb6e09bb2fc3a738f2894b5a0fe9614393a83ac2e6f5a72fcc8970b1279cd14a9f1da7522490794af1011583ab6da467f9bcab49f12a241b9fa1cbf4ba6361d8d8d5ba33f1e22f26125e84c22202caad43b48cbcb5b43cb2fd0a6f1979ed8cff3a7945cbf8d29e5ccb5c7b7d9))
(pk 8 26 0x4560187deecaedb49db59bbf623790e9bc45fe86aa406dc96d6ae7b3c0dbf1568c2d76cb6f77d0f9bd7ed2760fb3ccaea8711e111a0d0776cb300dee6f7d64707585a4a527198f0dfe4a18141a88f88fb5d44fdf677bdd0ec22b7d559197f247a80682966ca6d610171cf27a79a28cab42fd1a8076cf300b9b2b39bd0a6e59ea621f2fb491146af53709daef7414f777beb9eb23cc8d66416d2f2bf4b9d4a6bda71a6e5ccef791916d2d5fb3416bb615a99e2503299f683f26b73cda2bd0616bc68cd1e49e764a7c7610114df82798263d5609a739fd11990a30642969f))))
(br 112
(br 156
(pk 9 23 0x1f4ff25bec2ab93bcb525a13bddce0dfd462973bd5bef84b0ad5b650396aa154d03f88befb7e10b78e26a7d036fef4511ef380e5f9c7ff5de649be99e3d007fe7338b4af8efd08bf6e7d37c185fb92e5cfc71f3dd27289fade064624032ff1c7ed0bdc049efa40c7cd7d523418be3f5283eca94706b785a838d4068900d84f43d93ea2af987a7e1fa4f9c1fed9cd7c479dc9358de94d9e5aa216b399a8030f93c046afa92d0b5b9c42466797d0ad741ae83eb72d555a4b7ee97265bd17748c55119ebd3561491eabae24b28c9ac49316a90b75cd6a13ae5370abed7b565ec2b583f6864d560983e7a7399cd3c67f1cab838a5f7036484ea3fa1f6b17433f8e42cab10fb5de97e9238d5a9b64966c914299e01f9ce72ad4518259e5aabd10ee8ddff24f30fbe97d5633c3ad6e7f89fe2e848fd39f6e76f00e9ed599e6f6976d277ab5a864f0f9ea0d862fa8fec8a2bd1b73efbefbfa5593dc6037e91d8c9f9)
(br 102
(pk 9 34 0x833ed7732d17b9669740c03a1c4efde67da89674e1fec94f7228f30b3ebd5621327ce7661511f66f1fbd5953d055ea3fa238acc0f0aa8eb9442c02650b97e605beb641aa1b293a66d8a3eacd6da4e58e4f76dea33efb3f41d454e4c41c3f962fdcd587a73cb94f7276b72fc28731c544aff606d3690fa4f9ccf72ce7973ee159fd430569db2b95beb024e24f33eb9497569849adcf42a1ed125c3da2e35601d72d7cd0a22b141d18d75ae59fc1e1f697b895050e43734a935946a02cfd7d4d273b475ea7d83b960b376c54be160f10a3a1dc6b44d6936e138a3d5d728b3c00fd5462e772c3a8a109cef2ccbafb0de1402b9b11770197932e43368e22fa5df9831d0a7eb72949e5f7b886e5f169d640f44a35633fcf1af4c35185f6f12388fa8eadae0d3bd7a0f111c6ea6f3b1aa88de1d39ecf056988cdda30a375c6e4e7a5cec041e93b71dbd41e2ba4a8835d55ca999e1b3abe39bad66f535d37421ab7a8ccdeb9e72dc49ef9)
(br 151
(pk 6 21 0x2d68af53709eadce67dea0d9171df639cfce74b30b3e25f9712eef2be6bee9cf2e4b8a2c28bb96e29b8d456fb53839475956b32adc6b193)
(br 90
(br 103
(pk 8 27 0x377e92ca3f67ff14b46f0d704cb1d6a1ec9a5a8f84e8773e5526a8ad492ef0fc7ca3c130fd461c05eee737ddc3fd427a8927aecded42873303ad29ea1b73e8584f50d8ffe8d0925d9eb2a020f06bddaec3cb0841ddd83df45697cc02511b2755abc43de7af456778efb57b93cded420b72d6615f6c1173d49bcdee0f0f8fdcea1a4ed2fb2e3d54cf50325cf0f57ae3a5c8cfb5f51fa5b8848daf6a3eb9cfdb23e0eefa967ab787e9fe4e7c7a27bb513bc3dfb2cc56878380637ee3)
(pk 8 29 0xa2214dc3f5fbaa67df76421d77d8897e67f8e0b87fba611d44637ea72e1faf83f62016b598019c13ff07a8810662205de011b684335f378061c56c212767a83191d7efb3fe70cc112ebec9ee74e3f57c99ca94172f16f0fd7f9cfbbaa1837836976c71fcc91f5249fcf081d7611350da1b0e2b00343fabd00cbb877d64f1daf4033775b9c9fcc2ce49983d02ef0f4d94ba22ebaa1d24350c90dd974d401f08f7992d6a15e2062fbe6d49c9e0277b0bb6e72741d672338710fcc77e4e361075bc37f31235ee9d84958377d837dd5fbf39c56cf0667aa24a94abd50db20d49ff710a18edcc67acdd77834249fe5c7418adc53701463bcfa5ff24383b445de76112db34c199e8fe5c6cf91fb9ec8e77b099ea687158d8e238bb06b9d374707))
(pk 8 24 0x35eacabb9439ff7eb13cb9e875fb74b55db00da5ee1f3ba6c22887cefcb3c7667d0cde2e50ad08342a13b5d1eb12e47ccd1fc85abf7ea558dca7a1378cc9608cae1ba9f322bd5f99e13f397eba93aedb74ed72b10db9c77ac49436507b3fb499e009db994a4b6bff81bce0125b9f2bf4b97ddb00d9fd07691583a7376e27f9c41fea797db9f423899cbca486a9a1dee0e8aced183e5cf33b672e736998169fb09ded2f8bdcb93312793b6f177465dc8dd8fbe70925afc56679bee4bf5cb396b99fa16e8d21e075b9849c722fa51c2741c3fe7ca9de9772dcf87fa1108caf973af5a5f7c1b24da426599bc6c710d9ffe4da0ddc8259e8523b75d0ac3303584be2850e8523ab4b849f5bc2779cfdbaffe6b971d431a99e55bb833d)))))
(br 90
(pk 0 0 0x0)
(br 124
(br 109
(br 135
(pk 8 36 0x45b999f18a2ba4e82bd56aea87d7d03bc62507b0afc1729149e93e9d43d738f0747706d708615372fc7e8b2e83ad7678839b88e3bd212653599798d7f6d937c070f8082b6a00f134ff5d41c5a0ab667d9743e76938072118a7ffa9a4ae2fcea7da94f5018f079aed088e3aa0fd6007fb3f3bdba357327c395aa8ab5068f34897a9e8be3d35d753aa2dea6f872cfa601d7b9de6ecc1b95a5d5006253aff93ab668db2f9f71a6783c1f8342bd54fce0431612b2b593f8346b5f765202bd58407ed6cc1cfed3e02616909cf9c7eb5129ea3ccf1c5fbf18ac2acee831e38b9b824c517dae753ee0a1f948f46a315854309075296133d17ac2ab578d75d50bbac3c8311d19e3367fc0549dd54683d031a9197c5fa28f3bd071584a750b)
(pk 8 33 0x14ddaea6e6b8b22ccfeba469bb5a3c4f93e7e01e9e8e0e88ccccacb44fa7b0842a542ffb5bc6d74dd1a3538eba518f1743fecec39e67345fa8baded28307ba4d24fd17b80a3d62ed44fb9a5a49fefb09033329eb23401d3349e92d06de378fbe7298b4e8293d47c5bb095fe4fa0a02ad4521eba109ddf891fef5e627bb9d432c0c1d39d3d25af44a51f858ed9e0f44b5a3d25ce2391e498b105d22d69d118a9d50a33ff33dcef508e23c470fa7))
(br 140
(pk 9 34 0x8b01af7198cb59bcd61d40c36b71bb1372a54247634dd46fa896bab14bc5a62937ea999f18aea89d0f8ac1ae6d6a6796b2f8cdee50e3c0d4d8acbaf30c5159275e55d17462b0c26d24fc0605c49cfc1a37e71287eef23c3b6b71584ce369cbb62bef7cc37dbca9b2aeb79ce53f8a7a6f3a8314e730c62a62e7db2ba4f198fbd5050152e939dec2ad40c19cebac1e0e8ad459e1fa4e8292c4a0f6552ead0740340deecac2d67c5cd033bc4ac2caad4141d6b9273991267549dee82bb60ea997c0330cef56a4d40c9ed6ede4fccb5ee5f6a176cdeb1655300c1d3bce330c9b3fc93432949b58bb63fe75caed1d35e10787f2e4ea9e0ffede93a9973a0682ae8accf4b4fa192b49037c8fd844a4ea755d8063b26cae6b2b07a5d840540d7531838fa641f85c2bd315b2eb378cceaf9071dd5b6f753479f8ac6e0141f6e53c215f9897923cae86e3e778ecac9e0b81badef3a80db77da21aa0a4900e57988ecba67d3147b98cc84de6c41fa8877f2e2bd983c4e402e77215361c83a315134091c3a86b7d3b3578720b9de0186e1dc9d379fadb2b8c8cc1d278ad059d73ee6029d5a2ca03a62add920f16279288e3b7444a33736cbaa1b84706c0549fe89)
(pk 9 26 0x30bb174f5babd4787b45ce1efd5aa064ea7e0f8baec3c8f0261911c0df22ddbabd3dad186dc483f8f40dac9d5687dce2b5e92a5ffb3e8ef662c0feb0c83b6e8b2585c45b2a755b55032c71df9074bee7fbe6194f96a81ab483c58379d4e69fff3fc5d376757610355c7a0aec578efcad6dc775a7ff3856b6dee250dbd466e6ad1ead9a3b1614aec4727e48b5023d2d47c8546cea22e49db1f5d5fe85839e53e27502de4313b67ff96abefaad7505cff0183e051e713bcb1c1fed87e838c5ca3b2f809a750a640f991dffe1107ff0147fd86af57b832046a6b1ebb41d1e1eb3d9406778c75d40f5dad54c942b0bfd2d03c7a0ffdf4935811abfc8047a1d00d11de114dd4277fb2b53e5aaab47f540f4ed9fd2d2c76154fe81ab547fd16f547a1423f328b5b08f44d30a5f2bd40cba6f611982e0e9442d4141d614289fa645f38ccec1dd741de7558ff80988b4f947edb916e63f3bf56b078474f)))
(pk 8 28 0x348014fbd436f749211a81aba73c0d9fc16cbcc27a36afb4fd68c730d847e4b5e28517607cc4ee90154fad496598d58698f9de232b05990e74c87238ad27f3fbe191779ec84faedf8e7a26627d448c9fe45172c4fe57a8882f9b9e778ad249ef33a80e8f8cc4584327aa410a7eba522ef9693bdc1361511753dcf9d47ac8e12ecca81d383e3df9c0d4971c674799ce0413c511fa8af027ce93c8f5d8ac37e9ad54945cca6a69ce676f57b8083545a70827289eafb3f2f93f4cf5461fd68f7a6a42c699f9d8156a6426d8f6c51b636681c0567f0da5c19fbe2e5374662141da4ed4e9e53b99ccc9d80854be90dce8cc174b1d9497c9f5d56cda171dba125aae7404177325a1e8c89c6673e7bf28836934a3a88893cfc968394afd62970b8b)))))))))
(br 102
(br 112
(br 186
(br 140
(pk 8 22 0x14dd8aab7e8cd06d72f89424f481bb72e2587aec34124b6c80c5f531e812062d0ed2d3cd1deabc42d7d279ec67ce1ead8977b1f1037b4bd589e248ab5f59bc661bb9ee4837a4870a1ac093c54233b7deadcbed7a4bc10364c662b90527219cf2547401f646bdca59ad26894b990ccaec8a12cd5683771ac9ca6235111eb5d2ebfa092cbafb8524bbcbf9d9721aad7d84a0d1f2207ad268f4ef0187)
(br 124
(pk 6 29 0x15e3129437115b63b8507918aead5cccba63d0ea3b90cdd3be66c2819bd56d9010f9469c83d0838bda3e3b9d7ad77d)
(br 180
(pk 7 24 0x14c3b82a7265f16dbda26ed8c54164d7ae711f993aadcb5eae67ad392677c3e4d29c6877e5ccdea7168dd830a28e120d818cad27726926a9a1ead243a75ea15b1db20780612c2760e6060eb8b4eab6132fbe276127b075cee5a8394706f0324e098bfd8ebd03c9fc83c56c77a82aefb67ec25919d903121a7b5abe8970a4f83)
(br 105
(pk 7 20 0xd671615355c12ad0341a4e331d89eedd5c9a50c5af638aaf98ab5a0bddea6ba68ae9383cbea7e4f2f500c2d559df27a0679935ce26227cfb11c5e5db1e8cd2c92f2c32e0f47ac4fca5f5c29264f77905f4ed84483de6fb0e1e926081)
(pk 9 28 0x1c7a69db6382b4e36682852ac1e65a158b8548f133c7207eb85887d35123936dc57aa3a55ee95cfaef268363ac69a395de3106eef9666a10207b362ba3a779c65c712520893eb59668c466f276856b84a0894f43b29f3e13d87bccb1208343c82ecefb99cf49dcdc7530fbdc1ef7ac829653cb94eab3b168774e7b7780d899847b561f418735bd44a92766bb13bee7b992d2e16aac3fe4b13b559983e3d025981d35dcf814937882e2ed84a186b86ed1a3bd9dd59570e72d8e9ae261665f76ddc041d6af99621e1f21c96ed58b5b864bc193837658c5fc8d4bee77bf4736589933ebed4ef5531b35ea43558aecda09434b29e2e1529b2e29b0ebd754bad08ae150f24c4a15ae1bec80061f04efbdc24cfb9ecdaf5ae7133d18ac58b96615d68703d2efa83ceab736cc0c76e38071a97c6cc1ee6e25292ddafbfa55eb9274ce70330ddb21d3dc332d7a531232d2ee1b743f4e851561e07c0c3d12f75dc3a99685e73e94fce2617bf4d0abd09074f63df583)))))
(br 174
(pk 8 30 0x17724c270027b2725984e8eeb32e99ebf6b9558d6b507ea712f83ae68eb0895ee01a4bb6bb87c9699602090abb603f13d60b9d5633b52b49309b5b7248ea35ad44ac21f7d3b930107becc35ca26c27ae389130b3a6937bd13e8161226deb955eba0d7f0dd6f2707176c3afa0775d13936131b3654c305907d506418a9aebb7a139462c2d741c29060b0e3d68979b62a86a726b6cfa21d749c25d655fb9268d771be0a270e35b98ad2489c9ac594033befe1c64e4319adb2afdc4a1f24c0871fb2724d7724f56eccb02695727010750742af5c332c16c2689bec4a5d83cf)
(br 141
(pk 5 20 0x24fe80b2b0a98d5ef7f2060b49b5cb1e492d04d76d8b325539261e93a2607eca4323)
(br 180
(pk 8 37 0x7b0d38a32fa0ea6138e3d537b862b1efe9f41a63a0c05772db42fb059270f24f57aee66bd91c7d4f206837f34c9c87b4fd4206f38e3a44946770a5683c6b4e7a8a39a1230eb50eb50cde06bdbcb4890937b51d4efb0784b4a1709188eabdb9d875a9efe15beac266bec9af271a875a50b7a2123eb815a5a312c0d2584e2115d1eb921846d0c9eb8d9d342b9a8ef09af84c10c62c337a9c5aa24f8b5d261e558e64e1b9cbb705bec90fd40946c37f6c89cc104aea17f5d060f5fdecd9822ff34293c7b417d85a42affaaf40f7dd3c0c7b30d3a0ab44b0f1cd4f85046607eb3b20bd89fd219a77bf4d0f626e415499a8ec1a1d03d4f84cf50783a4b498cc9e49c142a3b5)
(pk 8 23 0x58b9f261cb2a5ce7bbec26618d6f55bc10e631298a80e75a9cc382baaf10ea838181dc9eea06e2c21503471474d0616a261f15bd925a518894dea7b903ca6edf584cc356b9ebdab208e7837d81ec8973bf9ef507bdd0a0b15d4e8eb2b48cd84cc35c87c2a7ac4fc8c2c26b940c176d847e4975c0d39f263e8993b5cef049281303a60ae4d270e84bee12eefc102177bfd6b9e2519f92b44a82162fbca15cf05d06a62b12a9ae63bd275e97d2e2a6fb6c73b05cd9640e9c03e577684c341ad5f6d2c3f4664f33704ded70fa5c4ab6d4d4f56b3)))))
(br 124
(br 123
(pk 4 12 0x2ee3a06463f5a9eb62ab6e83c9e93a75)
(br 105
(pk 8 25 0xd47b4d84660e947c8ff587e0526c3f109e83a5d1c9bb07077c7f95a62bb171ecea3747faccb4050307584664a1d41ba6e21535e51e256190c3b0f70d251b6e6f28ceb8e2a0ccfd3afd0f3ba01fe9f78e06276251479da9bbc32c52e2c8513849d667d3a9f93c3ffa13ad64f7e6f8e3adb08f49d294a466e75cc45e5f448937eb727a8613ac41d25b4958a19c3853b5d40f5b37d5a025ff5503a6e6168ad16dd3219832f9c3ab)
(br 117
(pk 8 32 0x358919eec05f42d1ddaa15cc661e916170a380cfd452facd297b53b41d3a8763baab5d6c2253d398107bac1e76e9445eae6ad1f03c7aadb707c9b4ea5a9eab40701e7f0303fc5126b2340b78391deb2ea756c8550bb141bc5d3323aa8186e250b4666b7665a1ffd46807015d4ca2d7bba45e84a20e4fd7a9d4d67abb97f1677db28519bea902e963aa13a9a77dba9398bc0da10ea90d3ab64cb4c85496e1adb9ce681d590a8b14d30f96c1737b9dce49031da06260c92766788a34baa0ca5163526f081ef505ccf5291b566bbc4d7cee661123313605a1e81bd594fe893a42ceaad2754ba712496edcc0fa74f)
(br 161
(pk 6 20 0x2756843e02835177ec2d6d1cdda72157ee6d2d7ce6b335b9e7e9e41d07be87537daec2a7ab3f25a8b0758466ab07b59475a889bebfb5d4efab749dd8e73f4b)
(br 104
(pk 6 37 0xa52da75109863d56eb010f806e6a7a62290c276cac51e5d70ca4cb9d38a4996beadc162fe2225486b17d058ab662c29155e9c43aa9cdf8182b0653d72fb9c8d85)
(pk 9 34 0x78047cf5a6ca5d71cc307f4cee9cc5e316c8843c9389c1729c796b4d5b215c4bf0181af4cbe9db0f47df46613a3c562251cd7cd3aa6e25090a83a1635b641769eb3d40efc856f4dc44668f6e8ad4ecf01e1671074449bd3e710353d3ab13733ee39031dcbb4ccf6ca3dbe5bc597a8b5240cba8b3ea06678dc030749d653bc0be66f1e80f91d507fad3aa3c1d378aceaf9187cc4ad9366b42c7a8fc2e2c27bf37d6ae753c908b687e99f41c4a45a9653b5a83c2562ea96cbd01602153f7ba5c9b3d4f4b613ade40be74c5393b20fe9a88f5f64e299d6fc0b6787dea9d5d68b612744df35e9d51b9b23f41dc70dce34ceacea8f12948584eb5851137d4e6a065d52da4875486cad089cdf8175ad969d6b505c668f10b7fcdce19de903f26f881df89459ba565fd5a9ca7863587ad466a26f5b689a06754fceaf2c3fcaad30bb32d4860b6cb9b863549d704698ca15c75682c03048fbdcde29e9a4eed162b4ea3304f0c7b06077033f07285b51741c84d3d68f3242a953ab9d25c35f))))))
(br 120
(pk 8 26 0x1ae25c0c25c0d9b4584bec562315df7aef645d8a629d493d3b9c651312f9842e20202c248f53bd42a6f8bf0a4496650e4f22efcbf92461e88481b8e2f89c5ccf83a6f92ca29e6106dc908d892702659ba3d7aa0e4622b7e8ba62990329eba70aea6241d73056fc0ef030e7d4479902465309231fb47075cc9d5f928672b378b962cb162bd42a09abfb3f908784b0974e332b82c85bf44c8e437d997c301e25a724c29f6be647b1074217d82d957fc31c7a6247a4866581eb1af87367db7ca604a765f38c2572fe25afe12573f5d47a5f810ff290a165380c62cd8d74dc365a1d17315b13aa061e6f198accfb9dceb2a4afe4e5f1e80857d766c16463868194737b5b9a9d14f43ad9c5162724f6e93)
(br 117
(pk 9 36 0x13f9c5b52baa32739268183ab55b936221f4f85060b3499e3a861955806110b84f046fdd14f849e12f70aa4d26995604833b66493d5a485526fb761909331cf841981ca56e809dc1ed388a624d4c207990919a0df87e2526d21855b2b77544f930fc7c6a599266681f32993d7e833a80303b89d03885ba366f522d932d37d3768594cf459b28b54fe8db7557e98809b17736533fec9e9215d60ae5d326fa0df693b1298610eac49d6ed3b43260b7b9d80a2d7ea45aa493693588072e8cc44a55bbecb340f9a754105b8e411201b5f0ce1a58d2a267afe4e8cc04d5a52aac24f538f35899419485a9207d27a60f2754562d0bed269212e6b711768b16c2cf4e3b9fd07724f987d4f7a850f43b53e10ea31ccb4bf827193650f54a072793abbe4b70dce33c27112994c1492fd0774a617259879b4249fd7db293c13f3eb1acf4a383bee1deb532cc6b9d60a0602ab47e4ea3e55a929dfcab020ff39accc2d0a93c2c1f5b2ae0c4bcf)
(br 91
(pk 9 29 0xfcb72dc8b3eab40d169bbabc90c7a4f9883993931972062729d67ef50fb23a2d43538caf8a26662d08d6bf6f4d2878427bd5371176d60895c42a5131197ccb42b79d450d7a65c36f850e06e2028b296b8d49ebf70d85a1d94392c4dcf42711e34d07921a311390f5c224a4eb2e11939af030ae13a5b2392191c5aacab15e622ac9e8d13e1847656c46913228750d1e272bed9462d09be9709c76ccf0c9ebf25c9829f54ea3f45a26be44c7d1a6fb6526d0b869b92c2b220d6127a1dec8b386d2d1db3ac1d2dc8aea0d2d4ec7a5615ddc9d47cb61fa75026c87c7b2609eac77d3a1d13e7824e23d5f827b61f44c9605e0644c3cf6ab04b47f267a139d9df25b64052cc08754f43d52054d259df079da06161dc9807aa9e27a33d4f546b614a7e350a973db205a4271ba05161382e4435b703b9dc40fd47ed949a4bb089da2d37a1890dec9b00d26d28c229600d6f59275f80a599df09009fb665c7a8f409de92a213a4ed2933da86ab14c4c9e1c75a3226b67a8f8ee9e75f3058b8556283)
(br 123
(pk 9 37 0x5f1cfab6ba2c7f774754d2ad6e3956c1fa779cf177e7b2a9a02b5c7ff41ad0b8e679de390b466ad0fb99cc3e4f19c3d58abc26572ac398b12e876182ef8a6df928596edf234552714343a9af55ab3f9c4a6937b77dc16bd5c98711feb4980a2ea7515c39fa2b0fbab2183f90e26131a694c167f486939661bb42e59be158187a5282eb540dea05f3d4d49ca46a8570ec43df2752f8acecab027cf37cab8b42b5cab4f17e430b4287f677b86351144e0927f249d68193dafba39ef303ea9d5c2e68cabc5c2ddcf6b0b7a68afa6068b5f17c6ec2d08a6939119314e524d3e0b170aac417b2f71ea52e5a5c0512a4e1f49936871dbbcd71382412b21dbe38f1d84829e2ae0a332ad54de61e6c903f2fab77aa4e43a9498afb40b7939e7ae1a4e0c149add5198a5dad54eadd49dae22fb1596b264628ed202bcc674b549a4e7abe0d35bc87b093c9307dbc10b43de6c5dda83a20a472028883a8ce97416975f2cc5f3f39ff4823ec23d17d1b1737c2d06b9afdc741892fc5676c5bca75684a46cd45ae85414b)
(br 111
(br 109
(pk 8 25 0xf471c27a2074cdecc9d35c24fcd613e5182494d66fc580da2ea82dcfa10fa9d21a3cbe5d013755ba71fef83a4e8ac9e529ac4e8c05d84b3114d45a628c4a510b9c9b01e7a884ff602fcd59ae2635f913e4ee19df5384a0683b42898167e1e143d60d466f13baadced42bc46ea343a75130fa9dc39d437d189cad591d0345a26e742fa9ae009140d1355a2cba9b89c0ba6fea15f3f92ca30a05cc49b8882c967e42b5e7500675fb04e90f9cc8452e029949dea0f5597ccfa3c274c45781d0a5aaf2e18279d3a99688432a52169a4bd9)
(br 103
(pk 7 25 0x4dbb010687c8d6e3d0bbbb6af6530cdf49d1d44da3a89bc16257a93f4bb61d29a7542cbe3344d7a4f1e8e5da7117e7515cfd265fedc1eadc083a928b37d03250fdaf272dd3a8fda413fdbb62b97ddaeab5d183ffa3e2f83d6fb21e95bf5370fa7524cffd4934fe426c3e1c61fa1f3203d969f54d07466ed992373c9e1fe1819a219760f02e7a07c382dcf7d0ea752b)
(br 97
(pk 9 24 0x330e8ac048cdefa5aa478a0632199d8f89d3b4ba751ebe96a82c561f0140c8e49261d477ebb6a27e4879fc76a529b6e3353f542704e6bceb2e2d43a1e9fa434ba9c2e48615c4e4fc8c273434d893a682f9c971f017498cc8646fb898a69fbedba93a5d074ea9309c90d1903b729bcf245d2077380b361f7d8774b9f8d41d5b8ceceb38e05cef8373fd61fad506e9d12af10fa6211d9364ca9e2c40c8185be8ad135393a8f9b316696537ab56a3f12a06a702d6ecb2516e293ebe783ea767f1580a4845dadcfb1c94a494673a74a5d573cd985669f5367b6d72cd26b573c81c9c1d54d3f0ac3f5aa4fa40a01d23acd2d1d6bcf49e5c1f937ac7cd20e82c57af17df232747ff4a27a24fb14a296430b8851629227d0267dd344585d2f6e299382b885f6272179309c5214dfafb71c4549fb36127d8143f9729b267d9deb9176fb20151840d17f4e225fb3eceab749cbba91f7a394c99031f5387e243d4eaef3ed1a1513e7f9)
(pk 7 21 0x489377ba0dcfb1e234493c907518eac9879de1249ec88e754581f13f237c8c57a7903498f802c62599b344d993fb1444db5a0e6193c8e75f21277a2d030b3aa0ea063350c24d61e4a24f5bbe02dc4044a89b64250e849587d8444bbf289a068ba719))))
(pk 9 28 0x1ce2cca774e1391762521d87991280fe18c82df56b8453f1c070fe7539c661477aca7ea88ba7352d4f4966173a7593196dd7a3d7d6b42b7cd945af74926356c99f5584fac17647690f80ac55616558746cca3166b1b90bd504f066c81f44df755a43f071d946f54a5d4a3176e599245bd67a42a2d45482755cebe43cd343df5d5685c33ca90c79341b3fa4309f5ce38e591c4abc49683790756db2e70d4f23219d75b4ea367f60fccb8eeabcd0c5b6f86e1953e8433167ade81f6e40cb6bd478ac270b3d6d526fa4450f58d9a75295c36b917568c0fcb3ab2fff4036124c2c0fead2f7f73bd6496fb2238b2ae0601cf50140e354fcc6af7292594d0caad3d016acc36bb654d00d46d5bea3d7b4d589fa9f99862681a0e521e16d773bed9490b651a92deec252ded6d2230e1120665e47a935882d6ab73bca57e798b2948c49275587afa5589c3d768b48670e066f89bd9387ce23cc13db8071a848ea89d2c5f85ad956a43d70e0cdd6cac506939de01ab40cd68c52ef84f91f79bcc4c774fcf))))))))
(br 90
(br 112
(br 156
(br 139
(pk 8 26 0xa717db2f57d50d7e3bb74a1c1106fc6e0ff679c5fd1355892d2e9044dc4358aea49c7e1b5c96ed3d58c5d6bffafd4433efdf47a36d15397c77286cd8dc5f6c9a9fe0d7de63668518bbf3dc77397c1d06e46e7d9b1fa863d6500c0eeb09820ddbc9276fe849c6ef9ad249e16adc24beba71cd4a26fe66b097789da771209079edd6976d3dc33bcbe8cfa370878e2fb2d535e927ca5efb87e49d6a25517abe2ca77bddc70da181b3f0756afb5dd45eaf88ef8ef1549c939f92d3c773fc0d0757a71fdcd925b4de3d1ba3f92f8834be4f17c3a4a9de6f5309d7bcc368759e1b496af4b367d0709d6a719de7a7f696ce99ee1b2d386381dff53704cf58273a42631fab)
(br 151
(pk 8 24 0xe732c65fabdda525061dd0e351af9d91d065d0dc6ac65329c1ff9ffae31b5d0ce77a739de823f7aa1d25fe357104f69ebba07febce637fa98a7fe1890deb05c75ea873707c10c7fead6a1b36dd7fb3c7d9f83e250ffdce725a3f0efa836b30c5938377893a41dbce7b19a1d25de1d941fcd9ee7f8df309c1f7a92d9bb53d5cd075aaef44062e3ab1b5dcef7a92d38b9d12d9eca6c9aad4f7873d68806ba97585da1255b2d376bed8cb6c848771aaf5db38d8956d265a2b149dc53d7b628f6a07759c60da98a7f1f5f)
(pk 9 36 0xe38b46d4d7dd5afcbe935cb5125895cf7b8f4cdb75d28377e55af9c73d35f860b6d5cf2588ff9baa3f30b3920da8ed42d2c24b38dbc0d896ad2a1381b09c2d7df1eb5094737ac79dea4ea1a9bd4d6ba8f5eaff1a8defad6218ffe7ee7d7fbd4abd789c605a41696a721ad1da84ef80601ce32ac6c03cf5d5ea51d275e2f70fd57f5a4a21b68ede1d2ad197e63c7581dfaf57faf141e1376998496d0ce71bf3646b12eb75ea938fd4ce34f2f5ad96c60be53f834dec37749dba77db2a6d426592e091afd37486fb3bdf7d621c88f5ddaba86e5d1a88997cc21b9c7ee78ab73f1daef8ee9af0e73bd2ae0c3da66ed0d27697a98609c7a117fb60fc3f73b646cda3d31a18bef83f1bd1c3ff89253cfa9d03a3fb50947ef703cd4338ecb0fccb0127b50b6585bd2776d05ea3e1f9ce3d58904fc83a399ee1afdc5ba00ca388673d907e3bb2c7d63e287eb1074a3b4ea136425aad1b3f1f34700c961f30d1769de1b79d96b133c63bf6c94ace5061c78e63e61faff7736589dea21ba0dba710b4ddbf1ff6cb173d08c6bd6bbb6ff33c71019a6861f0d18c0d31d0d189)))
(br 174
(br 136
(pk 8 30 0x658f8ac0373835c4da44e4a9a4e37b2c631f8f83fa13474b1599e6ed88716ead6ef7e18cfcf50188669778039717ccc463deefb82f583f1fc2589960eadc2bd1a0d5a9399ebf368f6ef1587d4dd913588acf63604d13b27ab157f41fd70e49df562ba9debbb969c6250fcbb80fd50e1f1585a1b55811ba8c4ad5809c7236b6318d2cb70188412d592f86bd0e3bb625898f9c10d56b7389df7e55d3016363e7aadced4d97cc0d1c471924ebe2ff086d2f70fddc0eb8e3644dbc926fe60fdf9addb3307f91da5fe70fb68387f18ad5ee1b33d4c4a6f19a4d59adde166bb93a335f31907e893fdab12dbf3bd6a04ea86ddf9)
(br 175
(pk 6 20 0xcadba6e1ba674f65f23b7486d655e93557bdf075aeb6e084b60ab78e13b8e3ae4e7d71956cb24e1f6572d2e0f36aef844a9064e7eb1)
(br 141
(pk 8 32 0x5bedfc3625020ff2a4b886b6af99569500aad956da4e0eaef440db576c06b9df5c55dd2e650b087cdbab149dc4034307fcc16939dea1b79f626333eaac8355afda1dd6119ad5b14952af8e12fed0c3e3793a219deca117ab2c60cdd5f685b14955e87c9d50c3cfa567d89bd9435efb97ea19cc3421d300b2a8e8e5d2c733ee75b156d86c4aa67172d624aad4edb709d7e4b87f367f6472894436865599bb66ec4d196a3f63c5a137bb6f76b5dc3de554527fa07d3d7156ad0d88421b7466d09567e4b36af4ab011f91df83f4f9806c54300d27ff34715c1)
(br 56
(pk 8 28 0x14d7dea7e357d610b456ca905194c340dd71c6d462faee38ea1fb7877d3678252c8271719e6dca62fc1bd35c566644ec4f2d612f5d3034fcd78bb36e738ac5ec536bf9ab021d3e623aca84d7b8a100e2149ae5a0ebba881aa7ea09e43342e33ede87e96b14a9b429bd927dd254d7b739f763b42e7d61f0daf43efebfdebe6accb1eb041e13bb5fef70faf556b5021ef5959ad2cd783ac42d613794f9c9)
(pk 9 25 0x1bf5c1e9389ddcfa4afe13b9c56f20dc3d33b4dee6d73e6f31afefb1300aeee26b84bbc7debb2a0e6f7aafeedd135d46d4b51f88637b2f585fdf4fc0a89637a927786ccbe62543e59a89e5c756510e75d5fc252706a8d35a86e2ed0c6a7bd6edaf496712fead9b8c4253328b2afbe3332d1355a098f535e88cc5ff2e707424f6511185aee6792dc759f16580da6e399671bd336deab0dd68fa5d1144cfb0b81a5610dedd500da14baeea6023bd249277e3c40f939bd437d0af0ffeddccd859131ffa8b6d2a38d6ad57fa21f3364b2f4fd9632d135b8af2584341cef5107495533db5c456a03a10965f58cdaeee3b860ea6e57b9d7e10df7dba5fb5c965632e99de976847e46248c47e5d24e3be48dd0751378a21b6a2bda5ac2bd7c27530f80404d3ffa5f7a88518a8fd8959b9f4e2939756add495ea0ef89de9ba99bd9466d6f61f92ab5220ee938fd4537d73aa38c953461f9c44f936c1)))))
(br 186
(br 141
(pk 8 31 0x1f6ad944a838364924caa7ab03df4347c0f51ce7620f80c23a492e2ed83ea776da7085eecd59981fa74303f56a728eed83a2181fe6334bb48060fb529e4e55bbe0f94e37ee0711b0f2ae483a0dffb779b494749e88d90f24d158bb6ca9394f85073be51da466f77794e93130ab0f0d4f07df1022db0d28e77c663743d7c3e97259ec10e8aefac0fd593dbcff3ec90343f4ee7018201a1ebf2fb3ff3254035350d1349d0518339293a89bcef07a98097c030b)
(br 165
(pk 8 28 0x2ac51dcfbc8c7adc4abe3b868303ba7eea6e28e2180d15f26e9286de72d3376926a8af9270249b130f86cad0f8d8e0f074170fb643614ee5422a77937c966c32192692a1340d4866479203272ee357acfecde4866319a4821afa4ead6e9180aadd9b3cf82180b5bc83ccb6977e097eab6470780d4f4173fe436ed4869b9057cde279ade97731b5c8c66fbe65a4e16834488f9877dcfc155cb857a13bb835cfb8ead6ebd5a3bb61d403a5d1d6c8e6960463e71c701c5d2e8d938162a73599275f7d835ca9df5dc6e068f56a3fdf9383504134835e91da199659e474b95bf632c0643197b22af8fcee673ee9375fa6890d2dcc7ce6935cf83a6f2f9df89f3c2fee94a6f086d970c661201d4d76b9c05130dafc3e63b1)
(br 171
(pk 9 28 0x1b1ca3db3d6260b2cdb1d26aee2bcde4f147abdb0d2f91311b3f48cfb5226468d416c92d9f1c5ae07c4cc6bf226bfbd243839b05fbbe9224918cd307516a17133e66e089645ee1a51d362638ec8cfbfa18a68dcf5e98c6c782f7279cf131124d1df3b05bd41edd7149f492694d89af8cfbf2ce188d9d2219ce5f3d4d428e26bd5f92c548992a35c9589d3490d2d9fc89ec82c6e86d12ccd944d9e18f5db25f35f48efa55cfc5c4de8c6893a8d35cb5ccef8d4a6ddc67a26e6e5abf5ebdc67a7c9ae7e6c02f77712fa9bc99e29a8e2669f734a7afdb34319e44f4887a7244c89c9a0d37bf45b3a3da4a9f6c49a2960a7771cfe3b72712e4b96e6c6a1926394c8c88f612f95dd9e5119f1310ca3b224c4c6f7141e751c33c11a7e6265f2cc25273184327bb64b5e94d76bd69ec438b187c5a3a8ecdb1a48bb4e77c2a31a5849bf9d7afbe25999a78602f4ec4e7ed29d9ee6cb3dc9e2bd94debd059d9a3c694ec5db1f0c683a5eae6920b0207411c177cdde604579cf243e0b53b64e70f0997)
(pk 8 26 0x3b057bb7557ee776d6a5a87451fe249f4927a724fa9bc63a7bdc82247ad38694ef3ce4fa8626518253b2cef12cb14fbb8e78378978b3c8c27a8f56414eafcbbbd8bdf77c00d2deaa7120927da81a4b331d926b2ddd9afd623e416f01a89bde9dffcce72e559c5db5a803f506a26b1235f8cc9d3d83fcce72e6f0925ddfcf2494c34030b413a44b5de9c4fe65a8fa5f5f0858b9fad39cc7d789ec7df1f5b6f719b2ae624a7ad6e90574be61d73d49d72d3fd4ebf5697cb1c6624e3f3763b7a874e6e5ad2f7090f39f2e7af91b1bc4f0f2ff986deb7a2b689197c4a939df588cd2ee7b481))))
(br 180
(br 176
(pk 8 23 0x7f6e4de39df05fe56f2d26eefb992abf1df469bd4e89ae3b96d324dd7279a52b54e4aa9fa905d3f85ed369c2b8277c955b6508bfb6385a6954eb324d53a993c6602687d477ca10098a7d59b8ca6bf9c6f5067a14f342ab29e1a72ff9b1500d7176efe33413781f4e07b4a71c38d79341df83268cd4e1d41a9649a9521d0437b72cfec72ee685ce4d069a1a690cbbf2d1bfec766cefa1f17235268545390eae3adcff32d2425acbdf3fcada5c77c450db6a71ee26bb)
(br 196
(pk 8 30 0x4b35c9d6dbc9277655e5b77521dbdeb6d9deba9bd77532af41d1d6ceb28060f5fdade5eabf7380c12af509477d3bc2d00def27523b8a06bb5dd59d359d99049615bf9f43d562b4397fe63be938120ea11e60b9faa3093f921edb15e3dfc466bd3be8eab3ad4273ece83f58c7091dca63b7b439bdea06df9a84b72e08af495dda856dbd58b854dfa4637905db2ed3b24315a1c25ec76f3c73fe9af46a6841bccc78810b5a84d0fa9bc6c3379533b5b655ed42f55e83676c5d7aa6bbadb2cdeef57b21dbc6ae3156a392df171dcdea45da4de332ac7b82d27c7d59b1df153bdb6caedc75d447cc4b3519f2c0f25de9ad9b7c4ded31d0dfeae339c38c74f21dea76d6aba71df177f518b4d0ae4ea700b9b509e75adb5df9672d35c9ce35ee2e013e2ed2cd70e1d)
(pk 8 24 0x49defe8ace3af888f696eaf1b76a4d38c2aa6353b70e0df329d9e25eb1df4f2ad27f51da9f173175383d773da9b642bce2786d0e8c1b186ae9ccf079ec76f2bd6ce83ce34f3d437ce4138d19ce1c0f31eb4a88b8bfbbe0ea0a6f715776938c36a7873b127fa6c92a4b22edbfd4e22f0f0477d8f14f4dc117345d6641bf1cf2704d5dcd8e3970f7f2fed29c6c5d4d27877d1749ddb6b415773b4105c9f26af5377557fc703edbcd8469e39a7db649f58f6cf1ee1c774e2db760d0d8a474bd0a9c5b7ad7c21a260c40e94f2449dda7bdd0f5632aecde31799d18b7724f2493e90686cbbd3f540e9ec04249fa844f07a9d3c5cb5ae0e08269f271d82d339228fadc324ec612d42e6bb9bfe87636466f79095b6d66b5f248124ff497dbd7)))
(pk 8 30 0x2d773d9de838954d0958cd08941e782c3efb27a6e67a86a629fd7e02ede129ead945f12c9105f13bf5bbe654cdd5fb8ef01b53080eb8cb01ad0a75f5373a4d2eb0eb5a99e77aac3661132e2fe2ff2406efadf16536ad4ef7ba4d158493c5898cbfae4e6bd58fbd6bf49c9e8376cf62b075cc2699cc6d19cc47cfff399cfac9ee2bb66d4bad4bebd569956b86c09980426f5727e7afcbfbbe5ab3e01153d87deec292d75886c7b6f24eb510c654efab5eeee55f31c449cd960dde8a6d5996354f12702bbeb1df97fa20a33b61d318cb6bad7096ae329eacd63b39735c6c1bf712f054dcf7c4de71ac436ab0b13ffedb)))))
(br 120
(pk 9 37 0x196efaea6b894a2beb37d1d3689fa265a3c4eb45774746502664fb98773693ab2d3c6d1b1f6de2c4f90c8f11a6965f44d8c6bb193ea4b7e396fe33bd250e67b750a3186b65a31062ce5134913fd51593c269afebd13c5f25698acf633095fd9f09f1fe2e5fca94c5e8cba69f63093d8cd244fc6221b73171fa9c3867c052df1878c18eb2fa1e9a78c4f6e86c219c42d33dd546a4809fbb2864f85a1f15b9a4b74f1c3fd3c6a698ba7d4c3e89c28776f160778b1fb1718a3277a8a0eea849b54c2efc3580a7a35d573511ef9b4d727b9bea7dceb74d6be05f28cb7173580421a7b4a94224fb7c226475d33c6363ee98de6fb775b2c71d964ac5b1a4a179c0cfa994be87d3ebe76658a65fd692878b27834e71e1968bd6644593ef4cc7dd6244f8cc2df8c64fe709fbfed13dbe27116a645805b47e9e33ee71dc1e7df3eca97d8cb329c4c7689f68c6361105717da7b19849d9c78e76a9f8cef10a4a1d0b622887b325fb46bd40279cb2c275bac4e38d94e26116f551fb72d13e73df1becb5e33390debbb647d0ca25791e9d275765d29b7a4ea56469ab865250fb4d2bec62142d39165ba5af5c76bb8670e98d4ba8984e67bb4ef109ed250e8583)
(br 104
(br 115
(br 162
(pk 9 26 0x83009119a3d27415472b494d0b98bbb007536ddc75cb7658e2cf94f7a27d18f66fd326e5d04fb4b0a9c7a5244df710ba9a3f1dfce40be7f2336a9c1286331963bf44219b5a52e1f68ef70da99aebb4ffe32c4e11762eef87f77531219f9bebd10c33538665787d961df26e4315a0e2567f06a0acaa9805ce6fe2fae536d27d3c19deb293e0b893a7eb9c4f6a689f4bdb91f04d7ffab0dfa71f87f4d1c51905515dd075b8ef89ccadf4f2886c7f4cdbdb0b15c47df672457ab77fb0811c4af009f7dc69a69bf8ce40a3036a7766a1dfd238d35fe35396921a0b8a6e4609aed8f59541d6ed711d3471ff777708d317a04e063d7536bbe34c7c9d85c341cf6a7198ee9a78eaa3d170cd1e440c46ad21382e27f3adca445f864782fb1413b395bc107c677a003fbe21bde9a3b1ef365841e311378ba7a9c77ef40c5ce6f84ee1a9ae757cf17b073fe984e2b7dbf)
(br 172
(pk 6 18 0x8bd69f22ec5cbdbf1c634d7a4b7bb94a5dd189f99d358368f9e27c27fc4fd322c8f794fa780772a7c9b3b5ddcfa71acf65c8bed9564fb1749dee3301b5)
(br 92
(pk 7 20 0x8d06a18edc477d9ca86765d08704ab5286fbba720d3471e66be2e3b0f7b7cf1d8c94aa6dfaf4a244468b12a7948e9f29c93a79c57ebfa0ebd4145962c7beddc3ed26f80804c2e2868c6ccb163d10ee51528ce41771b6ca2e748f172f6fc21bb41f698d1054b56672e782f4d3f)
(br 62
(pk 8 24 0x7dfc8bcac5c952c741c531c6dbb5654a6ebd10f5ad361d9eb174159b32df46762519380204e079c7b172556e9f336a28b2ef4ddb3b2e8cd2f4e7323e4e014f945db369e515a93693bbe6941f9e068a84a70fe51eddccb19921ac48ba7cc90e5ce5a22b106baa65f76653068074159537da52f1d1a51d652964332cdf0b97727c9b7d8e8b13b4de7a4e23a9558d58ed474a383a0f67293c86eece88a1d373f1709545dd52941715d1d2f6c54c038958b5129e2e58a79f69a134ef9fa315a92a0506ca921a7c4ab2c53a09fad595bb9134098bd3f284971ecfc50bb61b622e980e0ca7f171053c334d7f47843838049fcf0fcffa632224fe9025f5e438c48a2d8ba0dcf7112aa50cb654ae2713e4f73eac5ac5db890d3ecf801c24f9be7eab76bb67df27da79e2b53195b84f4d25)
(pk 8 22 0x5311022ee7ee267c5762e1144de7916a7b709e053e2b4fd135163d0a7fb773658bf815b93e2713ee78d87ec5c9f1ed5af4e2118f19ad79807c944ace6de1f35f58cda8b8d697f1df158ccf693c7a78cf9be9871a24f49d84df209bb146fe1b12ddd2e37d623b45cab5df5d05060dd308bef7c1359cd12ad2a528436bd75e9beb668376a9d34a6572985c4f0ef8b801d75ef55cd56ff5306dd7667e199d921c7996ce41a2c577c1737e2ca64f196a99747707758c585a2b756fc65a2cd74c66a6a3aab0d89f44a61b2b35a7e0e53b5a987e0da215c129dfad9996515696386eee5306c59218abf1738d6eb15345d7666941dddfede5)))))
(br 105
(pk 4 11 0x1da055a0f2e88516715bc14dd06ff)
(br 139
(pk 7 26 0x2791604a3a4a21e1dc6bd87fdb35b3c82a50cfeda7429da410b3dd5805ad25cd4ef727f3c0d139146a86b541daee78fc368b4dd7eab53bddce3c6cc13322d4877056a246f2ae0a7c3dbbe55f3d4d113b487f44fae86b8b0786c07b6c47df5173d27ea433bcde025d45b9a9dac24edc506ff)
(pk 9 32 0x1164f8fc5ffb63f118f6f3927cc5ffe9c0467f8687295ce76e99db7e3b0b06d593a959cf05bebfc1e0bbdb5853ff8fb9d3be87011e864acab92193329517d3fdec3f4eaa7119d67d2709d6cdcea9eadda086ad4d854dcba52223d88600a5456257ea432ad4fb201515abb6278d761fa3dcf3da1d2185821809ec9f1fa2d1b7ac138c878ec0e83eec5633f4e3326f9cf6cf6ff43975aedc92ff05dfc108b1f439de3b2bbf769db4e023205eb0ca7ec445f6af5c30955ad599f3d1fb430e2b1a81e043a9759cbfccb6ca2df53adf85af6a75bf13b5dac10e14ede7193fc1f4e29edc653fcc5bc12950abd6b91746756cdcee7bfc1620bb195baf50e16fd62e2b7e83d442d653be0e193d9e8081d2b2f7993e69558fec5c4a639d5b9d6be8e3333d0ae1a1c6a5d40ece5ce71588edcf73ffc183f737f9b44a9d69cba35438cc561681ef68b398583ab141c3e6f137f41a09b0af05c2d4e8860eb98df8b20ad5f7dc62bab532081db660f1655e23373ff22e0d624ebf57e0feadb216ac4bfc583d8b975eda847b1f04e1aec9f6b4f14c01ffa9e09c5f5374189))))
(br 162
(pk 0 0 0x0)
(br 96
(br 115
(br 161
(pk 8 24 0x5ff0b6a26d75698477dcebbb6c0eb79372bc83f3c062170f8340ebda99e6fc5999c85dcf069e7d513fa29d46adea83e93369f04e5dd441513d59968f03b7e32ed43fcc0d167cd5a44feb5ccc29f3e335683596c447135387c4df305d373f20e13928cb516a126c8cfaa3b4bceb12a0efe36728f22e0b8f19374a8ee7e6b5881313e15e78ed5b190ca7a6199284fce3be6d4689f1dd131fc1)
(br 105
(pk 7 25 0xe7b8fcf9b84eb138b393394a86fe9039efb7438937e3fda19cc8295ca8e209e398e50c94b14f863c18d4a276da3b0236d30159bda8effa86cda567351197989906192bca07716b7fcc01e7204ecca56a2b6dea15c4c71e78a64a8ee7df3f48565b3d2a2da068b3a22bdcf1dfbba5cedebf4487cdcf369df199beb)
(pk 9 26 0x1b5059fd2192adfcdd11eaac82a4715f5dcef966d74b9a54e351951159df3b6bda84e15588cb852e3d69ed1a405459b336cb15c109d7a6f9c75f0aa6e89ac75db80f9ef8975df8a70171296ba6e9f3b42fcf6d5954dcdf27c0c4361e8559568e6fa269bd5a9edde37af32c4953f2feca5b936efbc658a27715e8e995662506d6b373286c9f7dbd49b1f967ccb576dbe7686da275a37cef85591c6a5f27f9e7f82741cf54404e1bc6468ca0ee79d848ae5ce3af56cc4ea209c04dab7e2557ff640e2b46f6859a8a0f7ea7417a8d9eaff4182596a21386d471c7369ff1f6a45df60db35a8e7b2d5d8ca9ec43d386b18d1a8b178edf2fd03bc6355bb08ad1e76d8c4c5f9e8d57c76c8dbfb536a8966f1ab4a38cb0db2fa9dcf17c4e898ad31a507b72fe76f1ad5475b9e41e5cb74ddda04c391dd8b864d97f599afd477c6c77cfc1b65ff344c9ffa7fa431ebddf7db1519d1efaf10687dccb151e5f09c32e3ad427478178d06ede7)))
(br 111
(br 82
(pk 7 19 0x9b61fd340e855bbed7c83d5b372e11a211f5089420dc0bdba994cfd5636536f8d849ed4ece5cb70df606d36f36a6ff6ea26f545c26cec362536a8c1c5089c0dbeb2a6eab5fa1c05257f9cfaa2a60de6fc9f69e1173c7ef29f)
(br 103
(pk 7 24 0x16765bd1921b1bdc6ed1f8ac667a0ffecb93e38f094409f61cfa0d3ebbe8d44cdbe485139ae7db709cef7681334702eec7e3e0862b32257864b928659ba702d374280b8868f6edb8956ae19c3465b9189c0b3f26fcf28478fec575aadc2770e981aa6a7e712a6d468774f)
(pk 9 27 0x7ab9d44e277d9b094767a0203bf76b863b227a7977e98ce40982cbff54dce36e79284bfd13879bd61dfd66644dec533d1b19286e79b46665b5bb62473cf5c653c26ebc86fea1c76d4d774ddcf809bcef827977671092b3ec0c4df73e8ea6e89894dab573966337f9eca624e7b4cbb36fa323e44d4dfe3f4391727d44656af538e9d94f18f4220b6eb8ebba3c94e797e389391dc0381789a323df22e85757b5d1a21b72dde3a6374ec6ef1836c439fc15fc639049f8b344ce7c6ddf2dc09b710b29742e78c8392adb0da1d19d016d0f7c1741c4e36a4f3c3341c056d86ddf005df3b73c720440be7f8c77653f04e4676fe9cb871cd8fc8b80993671babcef8720db10a8ac51cf3d5c6a77dad4654432f577c24d602db9b2dc7aeceaf0b1f9e3259b84a77d4e018099d8e332c505a89e3028746b9d22eca93ce2c52fc58a01a8b48ad0ea38b373ff476602b53d3e87a276e8d8dab75344ce217226efb9e4317f2de5db59fddb1b736166336e15cb16435ab4a2c50fd6921946dc323ba26021717f66edc16369176a96396dcbb9eee2fe09e482f6efb09a04ee34d85d3d19a3c945dc2cfc719cffde79adcb42a1c3f326d3b26f448bb2a432c544df6ef942be4f)))
(br 105
(pk 7 26 0x1f456e79baec0abd8ae89d892a8579388d6fc93ce8f7c70100ced0d70d06ab09ed6867b5ff684974ab0d611f93ed64f428d4e222337fb759cb9ee1f335a90768b836d85ced612bfed09ca46ace5fedd2fd319)
(pk 9 29 0x14d6a760d8f89450a5c972c5d9f8ed8547ab14eb1a65b99bdd5add07d3e53a7506714dc15a253c2b870708f3744f56b53796f0afb38975069bf33d0a7ffccec085399a6764f94e8974e23d6e8cc0749ffce20ea385a85b2dd41a49471f825ab4fa15a43e9e107e7d21befbec7e45ce70a32ec9d0f9c4a50681dc373b4fd03a533d7aeb090f5f3c2c442441aaca51e1ed13d40b9d0e976509e98ac3e65afa45c52ab5342b2a0dee87158935671e8b239666fe671f9c3e793f07fe8278f0cb6ad077d0f8fdaefc2c53ac69e132992ac49abe59abddb47bd483d894ea456bf0865fdaa5c83fd1f68f2af474dc21bd4160de609e9afcda7a295368e9b8431aeb358f8cbb037c1e860245db2abf2598a3c91fb9c9f38c2d516143be8acf245d241d5306b0be948f8ce92f416537613b9dc32eb4e44168f5a4a44f697c279bbf543fa77b0b5bb4e2ca07f7783a79f57ec44aac42689b77c4a0ae7f1dc8627ecdf87a0aeacbe53250ed2ca4fb75a82e51c8b9be835314cf4b307e0ea3e4d6444fe77b))))
(br 115
(pk 8 24 0xc4c93f3a19985a0ee10f9db29ce6e8cd19c4ef5a7847adbe1583ccbd4184564134f1537c69e138eeca9bf7f04344cf4031a15c1c68f84669cda1fb08d9e35f0c8e3b2f327811b74a0ca1aac4307e1d3d7cfd17de338eb0ae46a194741b5d30953a7c396f35dd3e76e9594572fe99e5adb48d6fa9ed42b6fced4d30fd84b862e993ee9e984eab658f29ee7cdaca9e21b191f5da5f1eb29da06ac64254e8332d3e7b44c6a5d116b5329bd)
(pk 8 34 0xcb010751e871907665c2879131ddcfbfc871f23c5ba529f90e421f999b416f3cca3f26dfe1f09c3a73d661fc79daca776bcd071ea24e569c24e94c57bb5a927a52ccfd6e337fa3e9ca7e6ac34f683ace56f13013bc9d65059d8cb0eb0873ba6d0bdc277f87f0bcc3d0434dd84e92b7e78ade4a505bc6fa331cf65acc66fc3177d8891709c041d659e966f18adf50ea71944cd4a709ce37d28ed42d21f5e8d5ad3c3b7ed354d6a3d1ab08ae10da49d5bb2808c93dac51f9e9f2e8e3dfc9f7c41a52c8e89b588afcecabb51942a32fdc424be06c55fd5999f41c9394ef616c8cb4d19bfc1d49c7a67c9d7d389f8ac2452b9e5f36a48ccc3a39cf77885d9943fa6dadf8e2763fd61f9bc662b6b4f112ff9c8c8b9bef2bd537b)))))))
(br 156
(br 170
(pk 8 29 0x1d6b2fee43fb2a51c1a5f31864cb9b9db4631e685a6bfa0fa998ded0e1083a631f9ea6ed9ad0f7674d29473bc0eddd0300c1fb517ddf1dfd606c3b270427abf9473bdc3469df1fb378a0ffdf17fe8917e463f0759a7a04e197f1384326112da3643aa67bb69c4cdc266c0cd9b93dc7f5a9974e76b35c33654d48eadfa32f7c52cb29ead0e76cba0429bfb68af1963fbeb4c924a79f138e13728f04a311f6b64d952832b43bb594ae76697ca69c4756633b4abf8cdcedbe87decfa469e41ad825a5f50a5b38fda31d59568c638f5395e2784b6f9)
(br 178
(pk 8 21 0x1e7375b369347f7e85206b679a773aac5bd34c9f57e0eb34be66c6ca605cec63c77e5b5373a145b15e6280e7d3b4c6e75596c9f9b5380719ca9aeb778d2c120ef6e5b195c90877deb2cbf0e421cd1df5f5596dda15462ac3af746b1e251c7eed93c25ce4b42ae4f2b6ed6f8833b75fd47b9cb66f539972431db80bb6e7c7e8f43a4b08491ab9496179096f82484f45b74a16cbfa79f06db48c65e532b03493d93c7f)
(pk 9 34 0x460d478f6fdc353af57d7edd539b5e356808f40d47f64db4292d5623ed17c8917068c4cd40d8405579b11a9116256ced32458fe1eb2c2d87f0cbcd1a91b8a24edfa77d1aa71915655e325a247065df4db5a889083936b7c32fe8cbb90fe9ea68cbca632062feda24c3ccad05bcdeeca6d669e83fc91c7c2d5e76e1c93f40ffdb1f011a4f42a77c47eead535372cdb2cd619cf9614a8d9466fccae23676d7e61919c51ae5ae2b2a4b3b72412efbed26ad4b327c14c224345aad9b3d337e9f102a7386633201a6863e794470328e09c2659e4f3f64fd8b6353ec55ce8b69edd4293a5f23651fc569e9a47d0349655a8a5e6734f34b3764635f91dc8087a5b03fadafc7ca3991db85bd2346596390487aad5aa0a1d27a15245bf2619c556d96f9d2936db2967e34aad946ce7b2c42a68710e806ad41bef91b2ab968e8187cc31ebc84bdddb6fa4973f4f18fe0febe37e1418e431b016132c6add33df6832343872d75350abfcdb7)))
(br 120
(br 109
(pk 9 29 0xde434c7a0ea2cbee700e6c59ddc93999162a45fa8960ea78054bac3d4159be61ff0ca591c630792d96779271eb4c4c4f0173378cc19a7a599678e2dfe12f51ee10f614851b35c9178f3098f439851349c614947a623948693b987d91c57bd57f37cecfc93bbc0512c6cc2da49c3a37c9652cb308cbbfacc10d3a0a966d689a0602807534d67e258da149d34d31a97dff1635c4c1d32c3625b1889982627fae26779b5cd7f2d9c0c0fcd9a63410e3d16f587a71acedcd4750ca5050fffc899b7d41feb853587e4e42b7c3fc240e98accb3ec084db9f3be83a34851ffaeb01436ca8f0f35a587e2fbb76c561feb730f91a1e6d1b7d489e10852c05c8b2e9c1f9be77f586c96bf8d4d7e3469b4668b39ff94eecb364729416658a90a3ba70124f030935d35ce0b536f39f1ae2c8bd5052cd95270112de3a60b0e87ef51ab0a3c166af0d9c7939e99)
(pk 7 26 0x1de433f62e8d10a261b653882ee194eb8726d7aaf4654e19a0e0b45b0b2f39cc2a770d93a35e93cda11a66f88c7e1e1e94a34f1a7dfcce5130757700ee244fd759cf4e353d5136536c0dc3127ca8b4866d4b29dce44fe8db19ea7d92c5652bd7b9222d2c6dbd70dcf966a68f44bca22f4d9625c38711b85))
(br 174
(br 96
(pk 8 17 0xfc3fe605bd9bcedacd0b597e8c0d0fddad7c9436f47f69da769be46376e7983157f60abdfd5fb492af7086b75341bfc72ca0b2fdf56b21dc8fab7368ccb77f69116587edd4c591d6a3ed6fae9996343f59a264a8cb6d1fe396f936c16c63578bf2bbb484213b2dbb40bab70e1456ad5ffe748ad84caaeef62e43bdfee9e6261ae9c6b7416e6c7ea2d7d4764218e342a21792f9776b5bbf8cb1ff3196440d599eeda0b0d89)
(br 86
(pk 4 13 0xe289a0d56b9290a97a24651ee7ad5f6ff)
(pk 9 34 0xcdfb39e421967ead7687ad4855b12d15a8dce898b6cb2feb5d51e736b2e9bccb249c4cb0ee1f7bbb08626d233e7b08509fb964dc0a2148dcebab090a3cabca4b6ab76da8a41b3cb8bb4051e525b1fa355a0c648be545b4dfa8e7809dee72afb40526c211dfd51e73d6c2c6eeb0fbb4f2ed30d59ad6c9666dff3ce79f873ad4c3cdbf8fccf5586dda8f0f5b8a8d6cb73c72334f542a373fac25564b35f6adb3b6362175b2d6acaa3ee43eca4241f775c92dc436f6b9732136545746202d20ead4e2ab1f96d846427d51ea6ed5085dae7aad6a12711dc21becb33d857c623ead724e9bca466d63232e14ba42addea5321cd09259ec39bd06c792109198ca26764676eb78c9bf516daccb26c97cf3b42c0947722d9f9edbe231079667e0b5bbd436c64286cdf31b2af1add6dab4cb127b43610cde5cb3dce3311e95e9af35cb1079b957f80eeb65b0a3c7e7b2f98c05f53c9ec543341d6fd87d5cefb211da42fb157d2d8723f3df3c77da80e02c1d29afd1addf75b9c24debab0aad1f27005562b9c51361f5653696610c391f9ed06ff06f373605d1566c17ccbfeb5dc8589e6a3ca4397a9afb5565b49cdf87)))
(br 135
(pk 7 31 0x2b847f6bc54d05adc277d65436bf3be7136af978f0cdf02d2ac6d96ea14cb0ccef09d9421aadce1f47847de066d1588f080adb86762cc5b2ae9c9d38b86127ee7a6dd42907a6adc1fbf1dfd05ff978b4f68efa5c5a4e0f)
(br 96
(pk 9 33 0x14d25cf08ee4c6c8e6fed28e8f538bc459a558fc80eb1f0c363874433cec97b06127931ff9cdaced4e12cb23ceda50aa77691e11f677cc6b528ecb08673e70757ad231a33ebd9bd4e46f92d69d58e6c66b7b696caf84fe6ed0bec627f93b6c9be228549d6738932d6cbf6b4b0cc7b0b54707729f9da1ab2c96635323275946ce785a1d6e3e8e7ff5adfa9c2493da7388683072ff46654ffe6e2b1892390748c45cea75a80851c3bac9b26daccff0d75e51f6ae34d665bb56c5b5f936be1dadaffc9fe967e0b5b9b47d1c359f3633d8c77aa475cb646a0111c970fb4659ddf8b5631f88ee466dd32cb9e1eb249a7fccb6cad9fea709212f17f86cd6d2947696eb697a11e72daf8c6e72d9b447dbe4962a3b6acb70f7f2fc9e61bf5bbd5ae851138b4b8e2b76a6b973ff8f7c30860b37c25065ca328e3e92ad26947bbff37c6a1f3daf5ce2b533784b591b18de76d0afc7b2b00e4663091af69fe53631fafd06967d3ebd87d066112631b11afd0ae781bbf22e4b46b9e21657b36a3db2be0ec7dda19a79966f6bc25f25ad8c6c34e3dbe96e1c687d48d1a2cd8c98bd416d1cdf10fd2fc6db25bf307)
(br 160
(pk 9 29 0x6699bcc9e5be716d4b23b8ece5c35e2f1b5d0e4288643f6b4977ab39c44f9c035e2cda079a6584301482e934740dd936bbfd957ff84ab1f2d53a7b021b2dda42bdb343681bc68994b9efce66fa32fcabe689bb7f48766af8e75f913735b2260549c9b695e2fa1fc240f3477771bf6a23f19ec5786d7ac67d76c57b2874cd16d9a3194f36db2f94700c58dd8e66c299666e9899f60d3b534dce7632f82f7214a8e65f2d0cba710c3bd1c630de6196e7134296eee2481ab7132fafe347615ab79af5fb49486523157731c0c90c487ba3ba6e5f2d949da318ccb6f90ead44c9d27a14cb7326f9a0863e29d25fd918d9af7ac21421d38b6a4dfd66a1f89729e7b41bfdba6349c8c9d5aa3cec3e1deb2df311366adb751e93b987c9d3b2f93df1d1cef55b2affc8edeb274659bef1af5ba5f292331a3edaab57f9eddae67789)
(pk 9 32 0xff46afcbffa873d848a1eb0900a071afabf5f1f637c903386cb0159b5ca272ce805195a4d8c38980a9b80e5c996e1bfd9a797fdfb0a865f0cef47de70e7fd39eca76163e285b89a433c97f72cd2e80a62fbe75fd9ad3cf2ecdf5590b373cc6973b2832affd84cd55b65ecff1256874c63cb8bad956cb743effa67dde86ece26b93358c8199b651e7786d5665a0dff4e2e948fdbe339e5ffd3d98de35eb657cbf34b37c9ed562fcdcfb254c2584773c685616901379edf5cc9e33086837fc3faa4e217e82e3ecdf7a93d7293b491e1ab217c651c1d3357d063da93ff5c42fd1bbacbe8f78cb36ba33bd567ac0d06fff26b795b0be0d7f8430435b6155a07ae1b32d8cf20fe1127931de85b3c627a27e51eb294c2cb007fb5598d1ae19cffd0612bda635c4d7265a4a6e0eb34ef0d90344ccb66d7a4ff547aacbe1283a71477d20dedff0e39))))))))))
(br 162
(br 106
(br 124
(br 123
(br 105
(pk 8 29 0x7a81ace45297c4c376c6730cbef52e94baaec4ae51de192a63b2fa075ba9114638943d43dd73943a6c240f0c40f4e843da2ff3a218c62cf3d7b63c7db599a59cfb852487bea4acfb6ebb7f411e6fac44fa297c4473f1143386fd81881af8770da9b2b9d3e9ed13745f3ea36cc34f1510d9ea7af8b2bed4b9d40d0a83926767216b08cc1a49abf70babdca3adc422bca67934917cf4233726e2393e0d8064fb423f4dd9c9158545eee706aae98b303e60447718eb376c4a4527423936d3730c2af57d2af9d4f)
(br 161
(pk 6 28 0x2dc9616bd545b15a16ea0776227c59e93895c705c3e336722b5eaadce3b8722823fd9330d03)
(br 163
(pk 7 20 0xf777c573e00fd4e32cb396125a8966ecdee7cf64cc322b964381a42bd7b8fc8a1f910d46984ec8b0e07de230868066fa643dba487eb31d95896edd615a4b8ed0966a846f495bb423ff7930853e1f9bc8ae7cf75988f9422111848f55eedda61540e53e7259c6d0afc238ad745f08ff503)
(br 175
(pk 9 31 0x3b61c2be53b4cab20f4359cbb24674b03d171121d8621edccf714e31fa5cc31b24c3e51c9606d597c5e3ff71656f7889b8cf270e20fdcbd0c5a4d1e5e992e4dd67586a855594c8a54d6975ba0c7e67aac876730f427bb751e5f55a0c6ceb43c29266e595121d9c2a45cc3edafc5313aed8741b9f51ca5980a71945267194773ed67a21e9a0d7eba970c3f72249fa03574ffece7d949b3493bb2a029f7774922e7bdb845abc51fb6a273eca49d5784767035f5c6bf30dbc65ed7547e873de6e4dfb59ca26b366715c9583835db1bede54215d0a7a5dc2690a239c65dd074bb39e28fe4cdd4dd4c56ab2fb397543c48b906b2bf06e2a15a4c880d55c9e84d66ca9f6a071bc880a6b43e51f8a68bc9fb0071e87b2637ea1130d95038cc7e5900c4ee59bb6a2068f9be0632a1a1084715e853ec3e6f5d613421ad2d90d4a5255968b367eb35a9c0c41c4e47a1ee508fea20e4eaac05920f0fbc64bf716e5d47c92faac3f2e1a97caf17c15f5418af78d378db24b2a1a2e8f445d7c6a8578d27f70e14b0aed99680667a8e0a7f5fbf37404cbebf55959f62b41bc6ca94725baaf281910f7ea9)
(pk 8 29 0x5dde346e9d63df5bb4cabd42c900f582e79d2653f0b46b3d5fdee3f0b4349f1947dbc31ca7ad7cf38556a4d653a116f94afd42068ae2be3acaf3b41a656b0f7bb381f5344d26f2f329947a07c6eb0b4536e07dfc07db958cfb14f581cb76f512997fd94cce2a16f73eed3e3d568e0f86a1dee37dfe0c33a9b421f5588aa5e43cde9d2acba7953f4f24465f5117d33)))))
(br 107
(br 135
(pk 9 29 0x1d8e26797f297f296b40d1a8397dd56c507c6e3a2fb62de394d7fb99cb781c045b7dbb12cbcd92933c52bb2b9afb666cb8ae9ac521e95ebc04d6eab1f87d3e0f4ac5d1f3299eedf6ab5eb0a1404d372117c1eea82eff33d24b31f9c6938ee06a21b5bbd4bbac1e4506a0e52ff00c6af8bdc5f229f92d559c4964ee55d41ab43ee71512597833fae48bd56ffbd35bdf081a3d0fb09d81a60a81efbd35d65428cfd9159eacae217cdc8a0266b178ad841742b6649488e3dcb6cd9742d338acbd03aac17062fba0eea99d4306aad03b092f629489fcb1e1c47a5d22b6417677b8ed7c5602f5fa02e239e31f2fa6efb5ebe9b29b08a629afdc969c600d47274360fb38cc71fd17903654919bb5d358d2b0985a2770aece45655f06b36ab2ccb69bc1c0be1023d596e3c35ae85cfbcad9255272b0b02c6c8599575c714fe838f423a48f9c51e21e7)
(br 140
(pk 9 25 0x1bce75f2938b58ac6a2f533b78c9267e3daf7d06f7b8363f9b5a4e1f15c4b031639ae06cf358c34512c1e457fe50ec7faa6b7c4df2492369747b9c0dfa53c241cbcf89d8bee76f47b5e25586b66ce3b494788bba838ae1fb783ece1b13bc0c453b3306a5e00f58df84c1bee7c42becb58a5286c13114d51d05e98cc37a8f7a530f83103e3cb6696651db3b88b1c37fa7ff3f306c4dbb4b978acc62b9ce666839de379fb8ccfd538948188d52e7376c20c3e7c6c8b03206629d5533f39ded94d9e0ff39fee3068b70fd0fe9260e3b0f24bbc673ec92ff2ba2ad75486cd9bdcfba0d69b42e75c773be99e0b9ccbc3f0f5d511953630c4e526a5df45e37d95e924df1e0b37b8ddea27f00ea283c933daedc3f6137cdc8628f0f928ed49073de8c0c8a238e7f8b0a4a344dd333af4e29bbecc36e33e06336b4f)
(pk 9 25 0x14c4fe53ec7857f719bd5da6f73b5ebd535eb96e740d6e67be87c9394fa67bb1de1d68f13a7bbb3f16ced9545f16f00997e24e9df90ecf4d7eea26641c92ecac6af00bdcb301337b36d7a5d9758cd2700af7e9f46be5eaa2be32eb37a3d44d7f53ea44b5d57d17a15da9b87efb1ee72ccde71a06d7f303c650f1dfbc79f5476b5e8ba61bb5efcfa0ee76bd9c81a787e259af017a665ea837af25f31bcbca45696aea6e0fb3ce2bd5456e3d66c5ee58d9896dfc7725861f1f25e2cf8f8bc56628772496f733cce33559de2f175cdbca5e5847ea38ec93b3d3c00ae7d5616f3bc51cfdea314564f5139de82ee33987ccf4740522afe1f1f24b5ee4e9f96c33e62105cef15e514f99d93aa2f56f175470dfccf46bd753d1a0c4762ea905d0a4fb653727fd0fb1f07b757f17feaebd49f05d25375e8ae0e16dcc96f2ba736739dd43e337d05d56854759b29ebc8abd14f98cc77f6024b33ca3e50069e11d8ccb6a42ba7c0cd7b396ebed7a524fe7ff)))
(br 116
(br 113
(pk 4 6 0x479fb87915f11b317d3)
(pk 9 27 0xe794ba15cddf77c47ba3f511c79cbf18ddff4e89d8d08ea718a2fe708f311a979c9d5ea6ed923d6c045e2b0f847cddb011787c23cbef4cbe1179cce4ea07fe651ebd503bb62541c7e4549c5681ee8781e53f5bf9f6ff19fdf494ccef583038ffa37a99709ea3e922f0118a4eafe83e7331cdea3d19b759b37fff5e7fa787c7dc9d3de0667ff9c4dd40e1578b0b9d43b397600fa72bd32327b3bb5fac81fd017f2c3e10dffdd07a6834dce2bd08e52a4c5d4573067fba4f4c49f3dd42a6e8338b0afe455eff94e2d81e7124edcda38c549cf7d615c083c02d39846e9a7440ea52d98481c28fd06ed99e5b03c5ee83bb6c251ccf3bcdeed2721759ce3a45006455fc1aed84737bdd84f4e673c9afe31409f63f4f2994cb265d5e8c57fbe2f714acf73b385d453dcf503613b1de57c5ce714e2475cb933bc1a8f08e3d22903f8d9dd37e6616b0f35f6c619ce4c62b38e6570273924a3a4e59c983cabddb228559b73a8541ce67a6712a6e11ccfd8a0c34b5a12c724f9ccbc55d418545df740c4a838d5375fc628da30bae72941771ce3f366dba9b914dfd8baf00a24c7a3888e25a6ff3dd18bd360f04745295af11736670dfa99))
(br 161
(pk 1 0 0xe7)
(br 109
(pk 9 39 0xa5654b87ccef8ffb0b238577fc0e9892e9cfba20d5b3a690d4378c2d1f74fb26c9994fd4818582ece41f82d9c9141a0f67f438ccbbced2d7bc677ba07f546a14ce681fdc4aea85a0bfb0f2f92c66cd8f4df1e1cff71e4ab364e9746c515d4ff665e3bd986c04e580ae386cc31b9d8e23b03c7bd50a0b1a80bfb2e9cf29f69d3ef09947c079e991fe33ef5e14fecde6773a0b809b5ef197c5e89af67cee3b361537d07d925990a67b95ca794cee74cae8d42a0bbc6d96ea15daf5d623c160b8d47a5f0cf346db8ed6672e8546e239ce21c2ca51a9be2153fdb2d39c7f82ca5a6e3b779b4b5b5e1578c96353b2ee8420f1ef197c1771dba1dc6cc6ace4cb59b6b6bc7e65ff371dbdc960b08e9bb3c2f7fdc6652817ce845f1e711b4ecdb8f7f274673d03c9d873df5edd15b398309539cbe4e834ec327fb757cae357a82cdffb6bde3478be45479b362b4199e9b84746006a2ceb0a9c6606f6578c1fad7466baa4ec20c48d2e16bfdebc1369517b89d87647010588805ac2d755a545ea3d05888fa3ca7e7159da9)
(pk 9 28 0x9b8fb3d53a91dc69269d672670ee4c3c175e823f3241a0bb39ab309c74645d4fccce7dc9329196df9c783d39a9f2c99114aac56dd3d59e16aee3666b0f6c93a71d9c1747bdf49cc1dcca49dfc8ae2a3abd67245ce325a6e1547c3d38e784ec458f3ab5645c8fb717fd9cd18930692f28ae9badd9c914e37d8a1c9e130c1c6cc4524f5a30aaf7c91ae64533a3d5649a3c8a3d22e4b83a6e150f4c326b70afd91fbd324831c3ca69f3b3bc8d6f2ea7a463f147cd862b3f294d1298abe71e2f036ac9b0d87ca3996f4a573a938f43c966f6b4dcd6a484539b116914d1f907aa5eea6cf61855a3295388ca63ccf21819e4c245a71f91956a624fcfdb394dccf1163cf5d60bbdcf5030a956c35eb7c4e91ece5843e6f1fa06eca4f2dde74ea88b743eca7a2b238323d06839d99da7e8eac924d472292da846cdacca656737a0f92799975997764c3571a0649a3f2658f0b))))))
(br 166
(br 104
(br 120
(pk 9 27 0xd999cecb98d4fc45efc6376521ad3803bcafef41f9a9487a4333cd1d06ce57a6305c6b0b9cc197cef3b1a96ccac7cc49e6f2c133cfd29078ee9d21afe3c22834686a538f2900fb2794f33d7becc760b479cfb247a79b7c639bb53399a82c3e67a3a0324d2f4cea73b366256bf588fd7945d88a994e77ecca57ed91396b210fc73215ebc60b41c45a45e22a7b185f1d4297ccf226d3087647dbf754b6a66f93c5b6333cdfe4367ae8617d4cd4a5a59c917116b7bde4cf10905e72b8a57eca779b2fd2457943637d18c2ccf4293ceedc0141b9de341c44215ff98f347fa7bece9e5bc021e3380cea8fa147be93b7327d39ee766fd65dc5749d0a6653a435338a924e53f2bf67e11ac354b50776530d5fccba5a13aa173781883fee6333e29417e739d4c8866e7bf29b7c6471f7bcdaa1b3c2969a288ad95233c47c650fe821760bb2915e346dbc809b488c7867bb31a15ce6bd336a782fe471adba994d4b9cca4463534fbd7b)
(br 78
(pk 9 29 0x3efeb3301290b3b15cd7dbf96c8066d7fa0a5fa3ce21f07ed997fa107c065fbfd7f68648ed4b9c2e873fe9cff5b2ee83879f17919b9d6b909f17fa7c7b04f2a75f3fcb6aaf773419f5956b99b5ea0cb66a51e162947a2e0137be84e449e17bef55e45dae01301d074309b6df6b84e33ca6919b591fcd95c405a93df43f66007717bd91ca6dcd9d6d3dda5953e3dc0c45ecabc86d0722a95dd431e93cedceb9af5aee747908f7650fa0a3d0d808172122656707c2c8b878ca9f7b35f84b1eb627c27cffe70507e5088133bcce291ef855ae83d79d5b6627c23950737d6c038416315b762d8074f055ed7c78d4a63109d6cfde45d6e730bcfec67b98c8acfe228a7299c270f50cda09f996e2b918e476bb3fa86bd73143fe7f8afb234aaf01cb74f328dfb70ab5d123836d0707affef3de5ba931b64dabb9943c13915fc9f48e05ac6ff4f8428b867fbca4663d13b8fcab957b)
(br 66
(pk 9 30 0x14854829b7dc14a9ffbc6296d739151af609a1522e42fa139c4f793e3c450db291ce5bfc72c4a619c6f748e3da7885578a44efa45ce3189eeffca9b252425550d0a2bbc6ab33c277b1aa1d1e024f523be8559fdef4637f6bc16a25e94907f78ae7bc67d7a9d135fe30c3f1bdfecc4fd93de039448422d95e9eedca27a07a0af78d855f89436b495b30db085afe3b1dfc5f409cedb8f4f7950093d78914a6cee737b3930aabc6335eb9dff19d4de31ec8b6450af44634ffcd901c7a218d825e9eca778ca567a3d5621ed1cd945778c2aa27153b4b5ffe9f1946773a2839b4b601e3daca1e9dca21e0bc2e5b36b9e091f9caac7af1845079b40367f8f27b589c01b5b2e12901f1e01ceda2abf89e37bdec389141a61db38082c9e7b55a862a03e3daf29304d9c8d49f78ced94f6d613aafdc8f61414ca46d35594f5e764fa2f19490821ca650b14bd8fd564fbd2f435713b05bde3664fb763)
(pk 9 28 0xa77315c9b6b7ca65ff28e02555f99e3fc3cff529e54e026555304cbda5b8895e6bf667f98daca44efeefa5bebc474a43cd2934ef5fa14be323b1d33ea1c1eec9f4466d8cbf50decbf6e47ebd6e527b3bea9552504cb4be8543a9d58ae7b87b55eafd93e8ef4f5f8d98d5e35eb5e4b50723c3c7bb7e7427c7b5e528532d2f955aeb63b51c486c68549755ccbebf43b5d4daf41e715445eecf10fb2634918ddbdcd7aa8ae8539eade5ccabba97c837e67b0d95051a1529115332c7445c8d73a01d31b70deb9ecd07e5a65e2914b75539b9dbf87578d7dedc9dcb7231d73321cd26f117a3ae9e3b39d670f13ef5ecd95bff18c63ca31d37d2913fd9945dbcadcaa8733e0c8f15745f5a5436328eb733d0e827bed211ec3df289d1a3f2f75d8ccf0a847b5073fbde0b))))
(br 174
(br 175
(pk 8 27 0x1cfb8a1fca5babf0d9745e10e11fdc5f24da466b1fcff0fe671b3fead773b4edb7faf62de4f93eb187c6fc2a865ef99dafdccf795f8238feed411ee3c7b2217a8e186bb953b9ef077b06e36216bcbdf6b09ddafb8735a33feace34c04efeeba1f5dcb35fc6a939abddaf211d043fa5a8f43ad9240f1b7685a6fa4e51c037d85c7fd32da482e678d5f6531fcdaab4147bcbeb78591065788835ee981b7bbb81bf15b5f611d3f24291f54fb1e2c99e3b328e52fb0b801bb60f08e678894adbca157be2e96e8f5883966426bf94c062911c172fbda3cf639abd0a93aee21237d9de5ef99e1c337eaa0fe7deda2379de9201889c659a88abd86e7d7f3fc1bc5438cf98ff6b995e2aabede57749412db998c3f9a387e1)
(pk 8 31 0x378b3ee25a52c281c532f497f8af55aeac3ee871eec7f4fff2068cb99e796aa474e601b2ab7ff2b9eef241ff22017f98eee7d6b736dbf9e5f68a733cb9b0ebdaed63f885d76711688c7da1798dec556eb5e6d29d633f72ffda4506a1c3683610b4fbe649fabaaace67baaad9d5b73ec135f909dc36edbcbebdc02b7fe3dc1a1680609aabc8a838f616b9806452d96464422a1b673dcfa0d4792d672d826bfd854c04f7bf8fe0099f9b18f6e59cb67a28cf700602168359c19925efa0e7bbfb0a88bc3e1c46fc9ac2e6bd1c3c0b6ac1a1b2973bb622a65b3eb1bdc63023380c5bbd8f9accc23756143944f65e11fd5fc630f33a8bb7ce9))
(br 74
(br 123
(pk 8 27 0xbffda5afdc1f7f1ee211baea9e546a53678d9c60db979fc0dfbe0eb7ff1c65e7fc9cf7e906836caddc6ba7e47fa1d56b71b920f9278732a5569cbde36a182e92d6c2bfaee1e1641b45c3d775596611cfdd9cc674407eb45047715f7dcee7c6aed55bdfe8ec45a6c672dfe1ef5b98aec6c49761e0d9f8eddaf7a22535ccc8ace493aaec271dbdc1f5652b757f19f9631ddb46db23b8e523b33bde2571d54cf055f7338fd9ca8ff83d2699efac5f41b9667a99f686677fb23a288ad667d28cff0b31badce2d1691c7f75c6f19b498c8924bc1fa4a3f89cfa29fe639ef874f)
(br 115
(pk 8 23 0x8f53a45e7385adc6a7616f9d6e37f55bbaf39dfb23c9e2223c87363df6f842273c84e8c1f79ab3c60f0b9cfef3dc443ed74ce75303c2ef46ba6d7d0c7905c6e5bfbc01db422362f710a68f1b9bc66f24fd22da9859d88b89e3746109a823a6f423ba07fbc17d723c5e23671faeafa6f016ba9af4426edff985b3682ea6c8eab2ffcca57907926d0cd2d7211b9ceab7941df56ecd80e55b09bbcdbe5d69c6a77fe3de9b36d79e548a4bc0b29dd1480e178ea293535e52a7fe6ea3d4c8d038d79844f707a905dce93d7afb479b45e6ba7789cc221e252917bfda5c40d967a5077bc1635d75d)
(pk 9 32 0x1bbfa5ad722a4e67a635f9cbc42102e74daf46533539f3f39f0867de04d2bc0575da6ec3c2bb0b9cce3e0173978a77fa739ec805e35fc6d1e332cd077147e672078d9c62136a3dd8049554426a38ab845545493628effd06332f157e8035fc3efa7b993b3791759ee323bff33b9c8b4e738bf4ce7ff179cff4f7814197f66df57a11d7be8f22166ece5f3847ba645f4f8edefd7837b66037eec23f069bc04ce372b8bff79ac88daf3b520ff9d15baac32d601c3e6f53888d4a649d9dd8bfb4c8e6c94bb5adf4c9da3c2383cbe5d558585bff111780a1d6ea2fa460b4794bb7483ba6d2456b6c85ad084ea2fb05ad99e717bced52dd55843ceb714ebd7a2abb5568df51fe42cbb1d80c8dd6e9955ced0af4e2bacd95d0e8f7d7da88cfed6bc1be7735ef2d6bd2aa3c23a95b916fcff4f)))
(br 194
(br 54
(br 140
(pk 7 23 0x17bccdf6309c0184e633ce8e3f99e451f9ee3e521a99175e5da3c7bffcba5267a3cded2357c31c216ffd470cd19af299211745ed12d68e3f7b94761193b230100fe276949d8783fb0bde1394aac7ebd2e83cc1319d1fd438ec3781f232336fe99c1)
(br 175
(pk 8 33 0x6b96ef65fc13199db2712c50303bd87701333d064651caa89ad9d1171dc520eb96cc7e31c5d786d8a7d9b28416fc143c59afe5288a075b83cf689a67f3f83e6f9bdecdaf11139ef0780e37d7f6531cc431aea2e38bde6f942417b41b6dcced71f8b38296d74223f0f09dda5717f636541df42728e92f21dfffc51ec3c7bed03d9e7fb2a31c5ff6541eaa4923822de08898ccf790207957057d49234176bb6d7c38ff319beed5f9edece0a45d9c842ec7905cfeb22e8a422c635194b5ef5b9e51aac319f889b5b2ce506ab23792fa4b9fd1189ccb8423ff6eaa9fecf43810ffa5a34ff915f80ff75f09c33fa2f7963c4cac921335d9c0f59150b7bd9cf9af2c9ff7eb6d2b755a8e3735c7feba337c44b6d79c4cf07d48bcef31808cb0a9c7f)
(pk 9 29 0x18c2deead1dcb76c3ae51fd9578cda731992735b198c74e550b7414efe2e55fbde526786a3f8baf3bf852f3926d39e13de662dc445a1f55a9d7c5b33fe09d6e5973673def8c122844efe2bb645c270f8d4cf5f97e65560dd8f283fdbbde1b3cffc3fbc6cadfccb1e178a7fe9c8ac267f71cb2ef30bc2fe70fec6195f176673cab0aac3e73aa9258608cac2ba9b43f9bd8e9ccaa7178cdcc3e9282caf93381ff9caaab08c1249795e16e0b9b67bc78637bf29f9cb0fe82954ce31bfefe41736cbeb24117536c5e335ff48168fef7a2ebc31fbb4905547e6720bcb9caf0af191fdcfe8a752e7339c5ae3f00910f1cf04cf0e6532dbf687b975e2f376da7287d077c41a82f23f2ee3f9960a378133ce134b391714b0e6d655f41e078cd7f5522bd80dfa5d47b6eaea668361338bfc73bcaa8fe6657ba0761290699d1f24556d19d1eb62db9ca5f41a928f0220c8948f7ae82afe6780a3fd98f6536e716acfbda5fdff04e67359327fc38b2ff78caa6f9157f33c32e2b76bd04718f76fbce6c6413d8af31a4afef2321e0fef20f3696d874a3)))
(br 44
(br 78
(pk 9 35 0xffa642adccebd33d06ca537b2b94f4b3f832a1eeda48acbfe354868f2242fd339415b35e82edd0134199e8f09cc847422fc0c5e333ffd078e2aa1cae0d0fb293e51c4ad2c292f891698bcdece47bf233738ab7efaa7190c8313c95464b7caf7bebfc04c8b0521a90ae03caef7b8ef66f8b98969ac96e52fa5bdf99c1709d06f2f186ee6e214bdb3fb9a2e34b9bcaf4e2837d3d87bd1dd94cf6d2f21e07e503cece2b2577b35286854bc7043663722ef7b99675e7339f3ac610bffee7141a3c1a6f41404d7aa847aaf18ab038d42773da9339ff7e3dffe489463457c4ff3194f9164c9a5ff0469f75fcec7bd3ca8797e3da922e711ec8a0c65af5f017521f73a45012aa14e2bf157e2e6d78350633d3c3e47004cab8b4a0b1b4e5f1490787c0ff72f8fdf50e00caed90b)
(pk 9 27 0x1ec5399e3f9100e07aff4c641653a908764a1cc45304613dbbbf07745d0e2a13db3fb9d7ae5a0ca57f059be10ff8dc64722bf41bc6c67f87f5f8071df8c1659fbc0b0ee45cb3ed148ed526711825f79731d9e7fd49fede420d19843cdc73641ece33fd14b8ebf7d557b0a487c67699214447f20bb50a58a0f5f87f3b48fbcbf1914ecebcdd478a6087f631972397de3438060f4133c2c0baf4558f08bda15c7769afe7487678457cbf1fc3287f73b54723c370fed91421743b70cf1fc654ebd7331b9d06a6b236709ed7578c8bb3f89c1b83fb2a82534fbd95c05b65e36f9640381fdbfa4d91b9667e31803020f69539550e82cad9712dc0bf19ed941e1386a38c784e7bd32df5ebd23de33c7850a322b9ee867c51e6fadf28feed35f043fd93c6e72a948cbfd7edd3c77aa65420f2db2a0b657cf1c3c4d))
(br 24
(pk 9 31 0x37cbdd967f4621dcd920edca6c646c8e4231f38a19b37f6e3f88321e38bf318c83c5efad276e747f67f710898c43af3fc1b8ff13431ebc8decc2c39dd78fe216c540e1d59573a166229b9f9497b8bc22f6d7a62d91089cd939cbee6dd3dbdc1fecdfa9d0a3f9d8e28c7bf7b2a0b1095c22d7bd9c1042d9b702e2696e4e7b4ca2268ffb2ed0580e5f83e2f53c11d8ed05ba921f7bcce81deca70a02f2a7ff0f115e99d6e8f12bcbe21397c66f7a0a07735fb75547623ce86785d21146339bd7f0111aabffe8f8d3327fa9f1ce385903b8ec618c05f90273a72fcd6188bc5ee5ff4399554ce5f7117c1aa3850311905b239c45e8b86a820b6c52fa4bcafce245f5eba486d9044bce5876332305bcdcffefab31c60a6d36475757f141bb9cce46bf4c43f241d6430f7d173fc94a628ffe0394ce263d3b90388a6d9fe01c770084748feed395399c3c079195c8bb5e6a3d84614a7ccc63bbf29f3b48bfd9ae9948fe2534860f67f22e01def5f3647f59)
(pk 8 25 0xd93fc8f7397d3120c88b664cf09c7b521df29960991d8d748ff18ba31bfc8eb8b3eccd745cf3f4351d8e3bb3fa3dfe45c3318a0a1980e9886e6f8fe09c7b0f193199e7108bc0e3e7b7f98d07109fe4ee02607c7947d74c4271fcf3845d0ee1f33c898445caaf77f0885d0f21870076f80ea5356e96caad08c98dfebf6ba59d06dbb50e5984e2278d762686787d5a077b04d2c50eef1964ef22e6709db2711931864a4c71e355588b8fe6788bfb31b844e207bd9afe2775d82ef75761492b2e391499da199e710b37564778dffce8f07f52ed01193cb1a08e63b928f6591931a0b9ca427f6673294976d5804f6921e8709556bbb5d54717fb68ff5923f9a1c3fada30e2a18897d0be341174ae291fc8baac1ff645f8fe822733c1ffd9827ed0b))))
(br 54
(br 214
(pk 9 24 0x1d8c8a5efd790efa3f3d9be89aea51d9182e68332a3f8f7ee7333b5e1fd945f87460fafe01e2b18a3e929d642cfdcc35115df5da651fd04a3bb633ddb7dbf01191efc05bc23f5ec7ce839af513f1107f3b7b2f0ba82eb827223515caa7df7bdec46a38f77e8718e832c87f4f0bbf403236e96c9e630b1675c524252a073b6a139decaa1091f3e31db9bf95e31643f9afcebfb48116dcdce7782e6d0fe4487bf03febf6c01d72ba944d13946b98ae29ca2eeb8b7af2c86a523f8c743439afbd16d7a939d8af36a8a1cbeab2943fd388dde7323323b5edf8f6cff71c48c05f5f5e8335fde6d04d6535fcfadd7ad26bd9ebf671ba82ebaadaf3df050c4639069cdabd41afd3c6bd8ca4ec65566befd44da6796c8c2ffc11d1daf09c31c7f5fdc5291750415cfd7509c470b3990842b6338df025b30fb6551af2db18043e3f8fcba0ff6ee7438810b155edfe45c45c51c2daf37fde3b0febe76a89ae3f82d1fcf28edf4c65b41ddb6932e13bca463bb518446305eba888c7f3de1fdc48f2bd7e7bffc45dec2b88d6188e516e26a4d50d448ba624c48507bb9af59a7f9)
(pk 9 30 0x1491e0fa76b3ddd8470cc7f6cb09189e6b95e08ec2ca72bc8f5f4918eadda873dc9e6d7b29f5b487a0cb632bab98dd632f5b99e11c3509c32b2d60bd78e637538fe5d4b6ce506ed82c0708dfed02f2a05df81ef6ab157bddcdd8ecde0fe6648220bd6ab465381ef70e22a788aa7736555437a4859d93c8daf04f94d6b314db90e4744f1a7e0868163b114ca082c0fc26fd6a28335a3a463f94f0eff1daea5e17cb7fe4543afe0df5e6bbfd184eb735c7f5388cd41fefc7ffb85bb557cc538fe9ea38477ff2a0a83a8b48ba166781f7537c2386ae71fc634f39e9c5b7608fda39e0c38f887bfd9503e0ed23b6b653784e830502ec6a26b457b0eda54728ab054107b2a83e11f119d834da4141a1ff2b4afca38d77677a349f73ea2e5a99d04d36b4afd071775fee6bbc6caa8bfd7e6d41cee0823f69950735e3f2438afdaf0ff95141fd0776db83fa0a9e3b3efb1915af0108bffcc3e7f91a4d30c7f20eb078c3ed0b67))
(pk 0 0 0x0))))))
(br 103
(br 123
(br 161
(pk 9 31 0x4226e4b12e08434f5cd7cad3b8099ae572f59b1ddb14cdc0e459324cc524efe66cd1c5718b266d2cd2f6e028549761865f884bf8dbb77fc057d0ab7c49eb842938e8dc287261bebaf456c63fc843b6743112a313687c0bb1b238acd7ce489bb164c83a292e628544bbf9fec31da0ebd78c2ab730dbe30eb8dce7dfef8c0fce8d7211d9975e4c628543712f9c2730b18c76ebfbe80a45a2685f44703749eba0720730d3c5055fdcb6519adc8a15a3f6e345e4d1b6e3afdce9b8549639dfaa5530135b33ed4e157a7dfd080a6d0f8948a6bf907c6d76456307f4ee28ecf0974445fed2e6d22afe26ce7534b9373e28eb8546e49a54e2afe2537a0a2b854052cc37b71c672d869d30a7ffc9b8542396faea64f8ff4976d1add78c9b97510b495935fc154e926d71b9242be519f2ebf91423e6c4a6d55e0f9db291477bb8ff2749673f9b0a9be41d2776fef80a0146eeca38948a377fc058e8b337b36029a512916884715c38f293d539f73b8bcf6724e905f7ba4dc54d73ba66d46f5)
(br 105
(pk 7 31 0x1ebf46ebf885a4664ebd44a83b366f8ae11d3732d76cf70d9208e8a0f79e7267b421e8cecb24cf7a9178e3ea3192363d64b1e3854cfb4bbd4276ec101b6767245fa029bef5337952e7e1aec34dca27bfd88f2495147a667837e709d070f5be2a034f4d765214f9c719d9466658675319249fb369af1d5139bb69f532b0342b229eaed964bca9)
(br 175
(pk 9 25 0x1ae61d74dfeb395fd91d4dcf15a8ff9cfd4f70f1bc56a2e784ef5cad08ca42f57ba9187fc7c7a078cbb29b91a2a0df5ffde33aacab7831eba383c379b14fd33744839e84f0e207858f125fe8d2554c936e7f8132178c1e6b9e87737c0523c57ec4bbfdcf37fd650141e3d5301339f535fd9fc1e3d4ba584ecdbd5a14de08172941078971ec646be9f9fe3d177294dcdf3d1eed966f2a5add277df872ef7e1ea9b423f46977cbea652f1613839b5277a8f5871b043fea57e59cb99c25cf59c7efb36b659cab3a05c7ebf7db65db36afb74a50ed0a18fd105fa6ba2e53f77af3c6b92d9bcaf5083671b19b09eb4249a653e79961f9994cda0ecabe2f529368cda5db299e966dd926099c625f3c3ed09587e8715beb9e93464c37dbbdc932b977d70a8b349b08cc3e9380a877bb2a0e1565578cbbd443ddcc306da36c3a97ccb4560d5173c7efaa4534c47)
(pk 7 23 0x11c73a7ea41407dbf9befaee7a5aafbe3f93fe11c572939a4b0f907c23949bd25f61aeda4ed237fa93b943ee8b0a4efbf949223a0e3d76ccf43b4be24efb8dff4f52b4b925444b46f9cc561f252e7f9f83ec625f3c51dbc2b0fd11447d04932ba61bfff0e57bb4bd4839bdf61530daef7face0a64e97333))))
(br 115
(pk 8 29 0x1f113c4abb89e0b418f91b387e1fa7add843f27c7bb09eec7be3fd3cde02a4e0f2322fd8627d326b999270793b87e939f69541d3c050da882faef57c43e0f229ae163202ff49eec07c1e51e4160b80a8ea7bb645517a86dda32f8c310d1bc39c353c0dfa3247bb0f9273f07eb84fd71383ff137c7d0d696134f813aa45f713e17ade65e4341fc2633233d06dde2b38e2123dee1f7eedfce03946bbbd1996861efd23c7eec8f23b7119bd97aa2948b7a2285f332b99cffd7576cd7839ae9e47db8ae9cbd0df4507017c8828df2bd5eee60aa4c43fe51ca926f77600e5820a85866f5c057a86df137fca3037d725009cd1bb6d28212d47f57a6f7b9ef3cff235e2bd4176c77f52e4569011bcac61d38fc9e0b6d)
(br 111
(br 139
(pk 7 20 0x4d823cb9de6f258670d494f7ac99861b39d3abe34625c4722bd43bfdb5ff4d39486216ab3ae7986d902c354dea04935f13c0a24bd4c3fa7a498f8161e49a71ae9e3df6cb9daf46b8e02d2654f595ea0f53c24780b8ebd3efaa49c2dd5313b92dae5f15e3086f3ad9b7)
(pk 9 27 0x195263fd71e97c3fcaec379c8a50f61229ae041a6f2aa75a4ffd7bd4d79363d27d2681cecc91f6e460fd0f1a972293db205ffcd71ee846bffd3b9c8d7110390a35e838c3cbbffecff5535c9547adc46bfd9530daf4ddd914aa718715bec8e0a0a10bb42bd5b896e2ed4ddf60391a053b7d425aec21d709d4e89a65550147e450fa66b955cefaf571d6e717d88e12f0e4f09da15ed312feb49bdce461629f9c7a2b47998cb2618a9e6f88465ffc25e8d999127951a13bb4e28bb5e1ce43ff44d91b3515ed37a8177557c1febfd87726a66faa727d88e2f814fb9717c9e970da3a4b650b077b713650924aaca767a35c8d4b37dea721b9322e557a9c4c31ea36d4d6e11c939bb5e36634271d765536c54bbd5dad782fee3c5181c1e3e39b334a8ffa93a3a13b0b3a73ba165921ea486b099481f9e04fb6b9f9de7d4f8eaebadc9509cef6513a9f933b51f9c925fe2b06a79ceb68057c6984f86aaa367))
(pk 8 27 0x3292f2606d4f957e1efd8799526de65d741ca61a013ce468e5bf3ca83b3893cc4720e39df509dcd4f949df229d2c1fc27a7f42b8261d404057c49d1eb99920d0a8715a994e9d4be845f98de8f3761c7f957701754ef5287e4cfac13047a2f279992ff090af5019b96ece24f1e2a735f8fc2710a1f3649eb9cc2145e0c498f6bb9e3f4397ea54b23d6a8175f8130bf862ed808fd0ef5394ba0ed70f83404e4e9856a4255af4c670f21d2c64a43a996bc74e5343a9f39763287bc83a9473bc6f874baea3f1dc1c8a8e96ee61f3326153c8377d9ded0a62d95eadc574dc2a8fe6ba84dbb013f1ee9b735e8ce2a8f0fdd8e77996994b88e160fd1e2133b9d4dd3130d9cadd0630fc678c542bf5408f27c720749d3047e787a9f04ee3a9beeb9248a67f3cd181e06c9e9))))
(br 173
(br 54
(br 115
(pk 9 23 0x71c7aea1fc2cadf574d7a742be58db6e09abfb98c2e3ff22b783e1b8ccdae67e0f1af71ac8e3466bc65c57aa4c8a0f7b826afe9f6b23a25c6e21d2598ce2b4671691c1691f2c6ba31389df711917988c268f8b7b5dfc4b7f8ac3e45796907dd4d63fb0cf212def36a0a7e5907be3f43f884a4cf84ee7bb1278f159d9660626182a372cb59ef4613927c230ebff9ae6b87cfd74d72f22a789edf39c22f331c0df99d89d019f9ce3fe38df61984c7eb21fbcde25e88f3c3f73e09cef8bbc79862d70353e76270c717fb84ff319bfc8af2e5948cb8e619ef3fba918ce3337ced3c8e88bcd0c5eabc5e416f7158ff5e52ee72cbfeb0fb2a6b4e9c6a2bbc752766d9979e04f1dd200e46a21f49f9ce7e1399cf9e93b5f1e22827110b4a5af2b9d85eed29f0349f73c175dcc371d6e4627f9dd4232cf5fd34b9f3385a29cb2a598b330c669d72d9b65d64e49f0995d66bc7d84dcf6f3d)
(br 111
(pk 8 27 0x17df456970685f1ef882da49e330fa5ad74391a44df08e3d07e3a0faa96cf7bfc1e1083d9c994397f9c8c0badaa933884e01a3c7aa8e52b3fd3cf55f32aab485616877d08f30fec3918adf1652d90e5b0475f672210ad1a5a15b7c3fbf76ce09cdf5dd78806d733b9e1189d7746a0a4b6bb293c171d006aa5e3a48eaf8fc5de724cbbeeb0ce13421149816bbaeb72f9143ff52dcbeeabd4a10d701c2e3a2c538c5fa1fd32926508ee3b0ee5f329faccfb84f53d127947a52b735c2e89ea9276fa5f2107f9)
(pk 9 34 0x8f9cded78e76ee725f673ff261383493c773d1e9b8851f339ebcde337a8ff4667bb5fd64e7fa1cb1ea322b390fc21465f0f87eec8b94cbef5938882acebc73a3d6efeaa73c0e32a96fc960ca948def4ddae6f7ded39833ba8cfb7e5b11c46e7227f91e917eb29e3b52c57230a88b5e9b84e7133cde3308ed70b0d4ce63ad2e391aeac2e7a1ccf1115db8ed46e77bccf2f92cce296fc16c23f4b96daf27b4957599c954bf76b708e2aeb9ce665f5e2bd4383cca5bd6a43b5eaa7232a92a84ea5111082767b58ccdd36676e1388a6fcbee72e9cfaf27a3fc8643dc9fbf5e2619de334b4715537f29979c6ebbd18b7846132a4084b6372941f7533cbe2935f279223797c9f61d27394924c8597e2af3be2615b1593a333391a79d9cc65a526bf4bbc8ad2497ac7f)))
(br 61
(br 115
(pk 9 26 0x82441dcfb46913b1dc5859dc71fbc71fba3a730b349cc22bf93ff49ee3228ad2c02474b0137b8c52d8d51b64abec9fd78e6e3a6ba9ba3dd87727c421f89e772696ed085ef5b13f74599270dfd2c71af556ed7a9b967d9707fe4b69bbddcb53177fc1e8e98a27de82c78d2efa3aa3d71d56bd338a8a312349d6e9b8a89b6bb5e9b9ae7ec246285263708ec78df857e96e5af54c772ed62848c2a3f88d9f0cc47915bb9eec6add612dd3dda0b1c68c950a96e8fd782b4d374999f6f847884660b93dac64a567767298a599f136956fbb41df92548af7a98ae188964ef34139ebdd60f199108b0db86ff31f9f12f2cb9ebc5e46c7c45e277cbb4569b0d98a17a0aff6918abc52700c8d6e0ff712cdd5347917bc1eb75ebfc0c45e1b91ebe509f01e9f223bd1967cc56f2e38c8cd04c31ea5d22f7d63bce64708a24647488c0f22b26b3ce9fa7d6b696f3d)
(br 111
(pk 8 25 0x36f58737af46a59a8d31ddf8cc65ce97c22598fc43942551119dc4b6d78d8c8be463a9fe0b4b2fcd296dd2288c7466ba4dcbe20776d0b8e0d475f5baba4d92c165519ce44b4beb02db8d6eec3e0d490eeba0ff21d80d37fe364b51692283c7ca6ef036e792d7f0e16b753a4f805ddafc1ef5874316ec92db9d11bdebe1dd32f09236ecac258bddbe20f0d93e168ce8d7e1a533273cccace97d0e22aa0bf26138ccc33bdd90c79ef56107f9125362b41464be13ebca6b438e35f08fe75f121c06267e36d7dbad64794fe4bdb8be9d0b09c2b43a302d4bf623a63b17fcb087ed6f57bd84def8fd4385a46e845f46793322bf76a6e2386492019272a5a875b546603c4faccaaa00c0187e90f9945a07c4f441180f5910d3ead1e4fc9b175e3586fd3d)
(pk 9 32 0x39afd1a7575ccef2f18cc969b99f05cddf7896bc8ac176b0c918ea65147fcda843ff8b64ec7379d93a7345def4687ad6443f9b9e59e87dd16c473932de9276e6e9baeefcd71ee91ac96769738d6f26f7439863663f7bc8d7b4fb5f4379da6233f945d3f6ca369a6e4b05def553886b8ae9b8071eaa7f25a359caad35fafa3c13f295c7a7d8bdf733d0f59cde76f7a0a73f524cd7465f7abde3d1ba6653317a10af4d9ffbe267b3919ee836d0b5efabf278ba8deb1e49a744e94c2a3d09db2f7ae85794e22d99f67778d94eaee9c45700e1f3b175ba714992a3d7dffe619f0555427a7a8446ce1e8cfa38f5e85676cf07bfe8b81f2b87a1ef1df83d5b5fa0af78ee4c2a6f99e34c8a647cfb4bd232249bb4647a8f696c56b8897ce68c471dcbac94cec16d22219ca1b11d4ab494a11cf43d55184f7fc25956986cfc84773a332957a7115b775c3f79d67f8f73d06d34625b5c6a5ff9474561f996e8b68cdacf12e4beb9faf8ff37d31bcd5e51e4f35d4abd2ff8e0b690f47c66769222679cd188f597edc7f)))
(br 89
(br 141
(pk 5 17 0x492392b169bfc8ca6ba08ebe2393762587afe08edbc7ae76b7367255)
(br 120
(pk 8 27 0x9f3bcc613e56fb5cc6f18ae733b9318ef4cf1abe954657e5222f4d2c27d2c3c9201cb8034a89f7938ca4ef71c3715c3a93dbaa6f7bec272a9422fb3e4783d24541b7327a4b0a3a67d2e67afcbeb261d67f98d183637c44aaff2fa9af4cf4b4798454bf0f4ba4b581e8edc019646a2b499483d754924cb97c8d9447197c816c937a883cb2337e5ef99cbaa746653c2534c51a1dc4e5347b0f3897af7d1129a339c8ce6defac649d631e93d)
(br 97
(pk 6 24 0x25c3615f2c922e2273b7817acda15f3c53f345366b3d0d63c61f8c53f537826553bf24d3e05a11d1ef305a5f4ec96155d43caaf786eff73)
(br 115
(pk 8 31 0x9e73f288dacf276d7941ef18cc89f61ba63cf8e77c83dfe2f2843f3793dcf3682ea68eb2af7a8a4e96228bd04653e2292c4f93cedae18bfce703c98d6e6d259b09aeac2468f18fcf1d9f9de16175ffcc9e2f79058cdc6522e8672464c652c66762b3ec2e1b6bc8c03d2c1771cba2b7339eee4d9dc8ccaa3f6bd90cfb07b0cfbdd530bbf695136b249f8c8d13a621beb896d70ea67c071cef96b8c8cdf5aedc0f13d6fae4601ce616522a39eec7f2e442d198a14621dd6d547b3b86d270ab75e34dc223709d9b629c937d78df6bde319a594e0708eb8b6ab7edce7ba89527f080711e464c227aeb463391dd647f401e93d)
(pk 8 35 0x68039337ebf556e52f507f935e986b6bd46980da48c2d49b29eb9e531ea3c9711cacea92f64da02e9b74d67be33378bbe43d521687b44caddf59217464ad45f42d494f8a6641ef7a0a1699cedf5c747b5d64a7cc3b6caec030b41545a84dd98f7cef61037ef91596ac1198f4aa41f5208783e9efc1d1c6cdb24b47e7992c25500f58ecc8cdd4fbde32e7ce9ce85304adba14aeeb1f664ed1b6677bda11f92c03d35d5851e1955730b864edaf44d6774b936c3bb9d30dc74782ed71b99ece46b0b037ebd4666d493382e0f2c918cf38aa86292532b19b9d37275f432a692b2531b9af9cbcff86b79f551693d415f4161e990c85cf26619766787704cffe37bcaa87df56092caae7ca5193b33f9d672e6df)))))
(br 115
(pk 0 0 0x0)
(br 102
(pk 8 26 0xfe9707f4f1107f768241b725c2d2682a88e28fe4f0599dcd6fea3b2ca0f2c3f99d35bcb9f69e41e932f9750e67c4270584829b2ce917f072b5fca0aed834e3338c955cef75fa992e18e7e3fb4904a3ee134ed67d94e58f5932e466725a49ca333cb8c2a6b555d57c8d308ab78aaca7183cced732995932a0af54ce87f714ed71f312779199664b9607c654aa794d7a4b37ba8be8b244de17dd40d03799cd181b7e4647f2eaf5b714a46355d7b46fc27a157d41e33bb415ee156b7311ac9ea170e1fbcbd5db696eb099e0d378cc8cb2d68738aaa82a8afccfb2a795c73ed2cafced5b16d3dce227c5af0475)
(br 68
(pk 9 31 0x118ce2f02fc8ac45f574042a5746427117933cd48dd905aeaa4102faffe06ca1f71af2e95075e6416f83ba6dd6b8d574547adfd951f936daffe6d2c966f799eba82becb15cb2551a73e5d4416b61fe9b05698169ee5aebe9be19212551a0394c16c8e778bcf2be8d278fee32076bdb99f20a59cfb5ac3b19ffb292740db75741b6f88587cc12080d592f323b8709d321ff71d9ce641613bceb876366672c1a72cceb24d1bccf2524aa35ac645e3f94cba111fda121eddee52325b4b21deed76b109e59e194b5e83aa3ed24deaf276f72caa855820ac6c6524032ebcda57a474074fa88363fa4ef78ecce19e7daf21f94550a608ad7fca497a81f07596635c1d21f378cc73b4807941ec2333bc9d37f9127c888b42da7dae33275242d2cb58d47f3281e530688e7d45da1bca599bf983f83fb0aafb8cf194d4ca82ba0be0a74f501c5d932fc6e6fd304e3f97b6eed61325dfe82b791740dd76ffcd85a5cf438decf4c66fbfe1cffe64aa0d29510895608b659bf8cf94e627dbbae3f81abfa0c9ce287fb77d12a33da2f96f4a33d)
(pk 9 30 0xb619259544b5a4031f8bbfe25b0e40ed7b39ffce33a9aabec5d1f15dd78fcc888b78eeb83676973382f20ebcc1b27a1238dc10c158ac31741e0b1127e35262a8f1f3a5b966bbb04d2543f00d265dcc3a8fe24a6c1ed7194ba4d84828fef705eb2dde57efb731926c16934696e97da35e6bd9f4bafdf444df2fbb5f61fd86b217ca29686305ea0b295b54b6084ef4927c12e8d82d13526b9667daf111dcf8a58b6be678bb1eb72496cbeff7af9764317ff39049e667f96e3e25df991da67dc8233acf3ce9fe1b5b8cff2c1676a584e23ccbf739de22fb71c4b4fa4d18a4f6b09ca44b323f81e82aa1beedbaf773915cc25aeffdac160f2ac38ea9d51fd2c829b0fc89550eed0df5cf77329aab5a3c921bbf35efb5b112fb5c3f91567291e0f4383feb9640d5b35e26889af5ee707f4f3b52a8d15)))))))
(br 89
(br 120
(br 201
(pk 7 20 0xd6863e4659c9af757517a0ce2f311b8cf26a195f0bd848d27229b5ead235058892e3a377c8c8d506bac1c558f15436ca61a0e975fa4a1897c239f8edf94f11d25aeb7e56107e53c5e6719a98cb9b59b58c19d1f36bd1e234beba0739b19ccada446ec332273325ff09ea76aa7aeb3d)
(pk 9 28 0x194ff351eadf99cfc8cc3d8f76cc329c929117e889cb0b6920acaec4f89fcaf546397cd970833b7e520a35d7617d1105b75a4ec73f3461e92faf1e65719f4ee0e23afbe549f58cfa64e7617d3b0963d540f59dea55d7866dd85ce138f59b0b5ba25ebca52631fcddb2fe4e50f48fd746d22233fd3ec1d3e53491beeac318c7d2abb23398ee3abc62ab0c454c37248a80a9706faf693f1b0675cdadd22a5deabf30d075fd1ed2fad7865d98c456419e63337c356318a8f7d496911059d958ec47ae9ed61149365d6c66b5f19efb7e3b2f27cd67a925e86e11ccf4282e83739146a46923b51d3c07f3a39f9d4f12806616bb292f599b1dc06a7985d93a3f0289e9f0d812ebf53d1daf8fa670d2797c3baf11b37df14a74ec665e0eee5b09c6350d80a5f0d4bdbfc9f455facecc2de19d26498d8475eb2eb9f8e76078f09602b5fcafd3d5451ca38c1e30e5fbefa99d49a02894fca3995cb8eb2a09a653b9203f28cecaa6aa256559b466511c76ca8534a51d78c1471a7ccbc50ed7f24f493acd7a991a280ddbdacae8f6bc8fd41b0be777))
(br 115
(br 208
(pk 9 28 0x4a9bb3f22f33a87d569d70317d9af1a48615356544a46a29f4edce8cbcf1989c83c8a1b40e8cf423fe178f42ef1a6e5e91a9d1d6537db81b3b05a677f9da0dced3e536bd52e46e79975be9ac8cd644f425e54f35b5d4c982a97089c590c1ef782321b36e7459bb1368ca52f26016df29ae97fa116b3d3c60f63f9d831881fe173cde82bd4893cfaecca8cca17119e9b5c62df5c8af54dd4c453e017f68fca52225bfd5aa13fae27cf43d453c7fe4b41d781dcd24f4b9b41ef51daeb979d4dcd6467a53265aa0b0ac1c22f3a41488c346838b7a739ebca97179d8fbd54f3ec223671a54fa81cf43d1bf5e3229fc1ba2e4b07b744a8f7d1a5c5e77ae1debbe8053be75a771df305faece7d31c8c79f415af34b5e25379868e8f5947e82a5f3cca11d6fa6708b779a626ba7b5e32171ac7a45046a4f17b75a7706faf4c0f3aa8c8c52fc66535cba9047ea9d4d06c2edb5e767316836d954c49f23145cce2f7fb3b86fd46bf3c9e6d611cee965466619b5e3792283f59afcb0b5fe73dffcc2c02b2a0a0db33e1b4b9d966411285cda61a999798967a6bcc4fb0f0f7c672dad750b3ea7c775d)
(pk 9 29 0x538cc2f6729890edaa2f40e4da9c7e5373ffb09843cbd13e523e61efd0ffb6731999d78aea2f7d615387a4ba646823f45089db6923cac375e3948f9d2dc336961cbea0bf2a787a76088f6188345794a7a66d191bd9dcf199af08944cec3fe3237a33b060fca1f8bbfeec591efa903b0c618fd18de332b1bfe81ea2bfa2f31b01e33ff87ed9d762fcaedb4be9b48a6184a453b3d3ecbf3e16721a3d057a67178f42af1b3919f9d1cf9b258ac8bf3178c505f2b390a83ba79267198615f7d10f46f95e5db37b9f672fb5ebe99c5e1524d17e78444bf786f1a3b279189c4f01c7568807b71463dcef22573c9edd05d6eff78c9683af530b3226778c171eae9055128a7df7311dcbeb8edccba82331593c2dac1769aea45a770549f0ea02a5f5c531b275be6b9bf038452c0f228bf987daeebb9b8cd6d24f73e4e81be5d74b92e4c2f1f7dda899f4aea16b9b75ea2e929a60bff9e13c8a5d0700e738ea02855af09cd6ff17aeac2019ac2f2b7fbb6ec35f215998625aa3335cdd11dbb5f9d73e6dcfde2292db4760d3d798ee0736b5d2e6bb3b0bc8d7a6dd19a09b5cf2f3d778360b1eb5bea9))
(br 111
(br 208
(pk 9 33 0x3969792d70bf2af4e58692c050bc063d003f2a5850509bfb7632eb81c40fac2d0699cd76e3667a97b9c9f474fb0185c7abea96f0e7fd0b1aa0ad2b727f421bddc38fabe640b4f14d3864946702fcb2a1d4e1e359db963f05dcf194385ee893cb50c0ceb9e8285ad23276874c42bfd36add183317afe8db23115b82c8a6f4bbd585f7aaa18f47617ff5d5132a43226a35949e5f81d6e67234b7f1eb8bf7e1e8d9d8e2ea903abfd6eba8d486cdafc36161ea94f29232ffe71076bbb2fb9c2e38ceaf9304c3b82eca136ce17e53f414aa794f39d46bd2b8cbcebea882e1e5df3a551937670c4eade9b5b2b71ea59d573a295f46db75e338ddb08f97fa3e9c5f05c9e0d6e94fcf0f260886e4d4e17d3f6e4f6bc160292cc39b92e1f945361645378bb94970bdd91236e3c4d8ae7a4935114cef5c24b80b3b00d3653f63d1999417ea8283c5f32d087bba98a4f584beb9f4f7ca30ceec17370ae5f35eedb8ee1c46aa49817792b8edb235973ccdc0b8157ee74c5a53c9314aa50e324fa711c52889ea275182c47587b85446422877d8cd387a870b82e9aebd3b8bfe4a74f92467ff2f2788c647721e6e43bec456fae5525d3)
(pk 9 31 0x46f56135dfe73dae870b27ce7c9b393c9308fb27935fe9bc568f2350cfa7a872bcfab540bf39cfdd369e44fd792228f4568e918fda776a1612780737bc9d5fae4f8527a5f4ca71e99249db65ce663ec162b17a6223a6e3d49adc770e334780abe0bb0b746cc1e3500d95479363f66df4876e9484e81d748dd83d33fdf2034bf9d6b8fa3df117df6eb9e6f6cf99329a4d7c67294f8cfce3ebb323cc9332dcff7df78dba5ab0ea2c2e7445ce61525f431369ff2e4521fd46bc9f34e2e8c9da18a1d9b2985a4d1e465aa5636218ff8f523e50e5f550c217b78add864ef2b9e3626dce88e5ba7c5da6554393efdac76c25c9c9f2221ed30a60f6fbb872a8528cd4f5959274e651eaf86f959902f3d1f74f2b8ef1b7d6e46bd1a8188ac6584aa332d566dcffe254bfae5f96e6b1786618fd93cff5513a16c8e474ce747be4a1c787ec232ca80729bfcda169bdcf0f310c9182c4e14a57d712f4d0e0fa72dc222d5f0ae33b215dffba05bcbd49e932338c7a873bf190ef296ba2f8ac1ebf6bb9c8a8f1f9bd84ce9324f91d9785a6be84aa4f2de9c7a9ea6f4c685d99cab0e49ec88cc88eef))
(pk 8 24 0x1d8a68f24d4aed06cef942b9903cc71d8a8bfae7346190f79a29ad0f2e2f9ce9fa92fa5af20753b099e334397dcffe2ba96fdb213e51db8c77ef5fc3d61538a5675f8acde64c341c0aefddc312ffe83d5d0afcfd452c38bf2972af94c33e7d73fc3f3393ae70fe9a6e3519d3e651e92877d4673e906faf35dfefb2e09c533d53986ba8a364f0176527423b483f9c275dd327b591))))
(br 180
(br 61
(br 174
(pk 7 23 0x9b2f42bcaf617c78568aea845be15c1bc8efb41e3b1fc777e17fa96ce7b18c807fedef6764e85a5b04e9b329d94af24ef3cdf19318f71e02fff7c5edbcf5e78acb64423af13e8cf8adaa6f2d9be45618ce6f77f3035ea31c8bf432223e14dd91b397cdebd33cb6836e87dcdae11409f09e573d279327c93d2f70e3e8a3d3bf8af69927df7)
(br 102
(pk 8 30 0x1cd199eca76bc4efdd3b33dead900e98b361ba4d3f5e8ae1785a6e0ddf70a0adf82a3f85e051ef9e2ddedf59c15a66eb9d4f03ff213727945e029864bd82f5c09dec9d8f1bc2a6722a15245705b8ebe612af26cbe333387c8fe6b6f73b4ed3b23926407d3794ced3baf5da13afc8af572c6f9b80aa62bc1114be23e75f54c638be9d49a692339d0b02ddb0c5f320fad9ba30ded268c7274bebd5f8cca5192da3d4c57e60a8fe1fb9f94e753cedf70159f)
(br 182
(pk 9 24 0x1ecc64421231f0a4f9df26877bc215f35d9e43c120b7c64750c64796d7926837e414388db83aad844c71a0d8365e318f631c7e37cc769d0fc7c458720ad87e0be4d311b6bd7a46e5a26beffcfff71262f821f49ad90b67c178adbc7ea6bd33c3f19d74393e139bfda19f3f0bdbc7f1c5761f2cda54c8a6719afc63a790a4f0b5fe27c293cbe116f73a3333c560f73cff87760fe93c8e5b8fd4a0fe9f7b07f5b34bfde45e2b63127d5bf16c56ff28ef74394aed4299edf0cf6f991ece29471a9bd1e450796e1cc632f24797c10bd827b0ee22d77b93e838d13a59e5cc4399f2646a385ef7c9a19ded7ced0f2285fbfff3de7547f05bfd06960feb633f5e2f84e464e83fb8c9677b5e5b10914781721cac8dba5993e5b0fbded797cbd2182116eb7c8721fb46631cef1c6ff7bc97cf2793e6fb5e1fedaa733991078bc56c6339b)
(pk 8 30 0x1e633e8541dec6e315df72633c28c367927dad78df4f5c47ea31b7c6782d7d77601a49aedee750e0f41b2397dcdaf4b33e02855fef54166e344f0eae29bd3e6bc8fdc8f235b23a7346646b8ed8daf07b4b3a4c828c8e994911fa91d4149d7893a0f3b49b7f249869e1bdeffc67ad89e71f92118c66fcf26f0f6851ee996631def19a798f5d7e5f0686dea32e63f83f8c6c24fd7339beed1be0907d57e7d1b26d261645))))
(br 115
(pk 0 0 0x0)
(br 82
(br 184
(pk 3 2 0x9e04d1dd7)
(br 74
(pk 6 21 0x472787c83fa2126c1e018aded7e7639f5deece30f98ec441ee399e520262f73ff1fec35b0c31fd1f4e08ef707a9c271a86183ddb392c8bdad78c3ce163dc682399)
(br 182
(pk 9 28 0xec2749b8e45c45fb5ce77a9c65af33a097e353c8bd047ee39d8ce424f9bdec6452ff82c3dff911a5d78cdb5ffe8733d1ee2ad82728e315d5fda22e6fade268d8441b97d774154727b8ea76bd1e826fb9e3418bfe67768ea05d1733e8d207f794a4f7b067deca54af5794df6358301364cae5315ff9059c67e9c67fb54528ee1dbe1dc765293c07399ef82b6323ec7527a9909f68245d1a1dd0632ff057265789a0b3de32e628507b476369b33f89ed78348ba0a3c0384f9b197682def3361fae03a9da6c647dcd4c930f8adef7b3bc4122e6a74eb73de9e2f0788e1cf36778d87d2691584c7e315055dcc3278fe4993d4737907fc1e1f27dec3bbde0b0fed78426403b360ba9c28e3fafa0c1f3b52672df4787e7b73da50af211a61f411ee1cef20a7a9f9c5f5ea3d4de5043e28f0f7e0fe47c6a1d4e15e0ad851d03baa4566c1720dea0e4d091d7e8fed0309aa176c24505c9c6b9d6bc87bf30cb64fb5c6ffbca5ce274b)
(pk 8 22 0x9506dee730b53142c302efcb7e592cb6d784210a594bedaf617300c7e1d47f7f99ca2efb15c7f0ce4f61908fd0e58ac2084edcd27618774d8d1d86160183607f426a77d4126c0b82b961386d2e3a530f20a1b4f8f637096efb75c06d06536e320d8592a05a6cb78205a7b9626f0983d8626d6c53af49bfd9f02cf667d4d0533a1fd1432a9b0c505b48d96df6f7895864f6bd26ff0fe1d7d4d712c7f4127dea4537c508268758d))))
(br 174
(pk 7 24 0x529db9cfb15865a15e2d6f21ddb2a2af4ff3275ec2f778dfdb1ef4be8dffe3db79d937948ba1df4ed77a78bfc9d6921c5efb04767b4665e78a3fab38e7947c1fc6737bd998663b6f13b97be9e2cab3927dcea4521bf2b48fe655d87c9b739ceca937ea46ff07e0bef90df948cc83267691997fb84616847e6d74384e821f7d695fbc9dc9)
(br 102
(pk 7 21 0x35ce58ac91f93a7ae96f26c64be2519a4c9d71a0a09a07ff50b02d9f3b02688c2d859cf5a719f820fb9947ca73a7bc63a0a9c272c57389505d719f0b2364d953c24d76f609ceabec135fdef50fc3405f217bbcbd931aeec2e2b0783df153e49af4e656baf867ee3205c2abd739183d4ef72fb3846f692a7e79b)
(br 70
(pk 6 16 0xf375ed51c56857b03767cc541bedae1ed3c377d910de11cd86dec647fca0f0a437959b49add5f93e314cf8706d180afa15)
(pk 9 29 0x2f1669e4d9ffeed213963b8efb53415c6258fe4b7bdedbae712e0cef3df4cd288bbde6957aa7dafb3dea449bda987fd704e07fcdafdf66fb8ddaa64dc9a1dfe51896cdd385e64347cdf1cf3db3365ebf531b0bc47cdef3377e8d37d4e329507f66c448c9ea726dceb62fa9b5ddb15948a56c6ccf79a84f5ff161ccde849519ffb0ad18c8f6d2525f041f93e871b3bcabd84c8dbbb5c3fbec3f28e2d2399c8b8140fe464db4a78a2e5f2dbb4b15ef150ed079492b949ebf234881fd27949e273b519ce134678e9dadfcda98878d0febf684b6ed79078ca0d2c679b936739481453f666d85050e762b0f8969e27ada9c648c03bc936cf99fc9e2bcb1d5fafc773af50a4b0a83cbefb117b7f9d81be5dd3cb5d49ce134df538c80bb2a1c464cdf4ddf70423294edf794e384d4dfb4cbeea609efc53eaf69fc1edc6675ea9936850542f74c2753b397baf52d7e530f931d8ddbae77d87534a331a0fe1b37d2b1344139c987dce6bc3e572dfe6b8fe150dfae3f32654a85851cde677b1da9b7397c8c1682a6e5f90ad491ab638c7f24efc11bda549e0b7bd7a89a6fa9bb43fa4dcbfbf5)))))))
(br 140
(pk 7 26 0x7cd5dbda3f26f7a992c1be6cba88b3d8728663df4be0db0ff9daa5ce248fa3d6cca771a3bc1fcc9593d0e23d2d2fae0d83faef94378d8dd269368297fcf3691798542f2869e5f26d0ee6238bfc2e7d65d)
(br 194
(br 182
(pk 9 31 0x7b47d71fd7edd29412abe2f27ff14321fdc53f1d981f0518a7302852f317bb504a3863db83dba2d062b4792be2ac313083dde00ef130f3c33e8ede61d27333104b2ce7f9976adc2d4317c526e288afe534e76dfe33f730c381e565bbb4563341970ba64d7336647f4993a497b14a524ef91ed7f6e07bdf050c46916b7882b477bd36bb83c0534a13909fc4d7ed0a85cb6f0ff4776cd7aafb82aadff8ac3f1fdda444eb9867b69c0dd55af2132da4a9cde6726e1c21e794dba7b7bdae212fafc7b1fc921eb23e21dec7790e5fbdbfc427a84a399c9514909c1c7b01e49da8276e38b0f840f411f09d0519cd092a4ea07117fa91e0d38e9fc3e9b2eee580726284c4134d80ade10adf9e37b960f7bc3eff5912ac200ef6e796edecf20a6fc4d037933f12672f8a0f4149b6cee3769cb8e6f8a41e973384e026ff415c7210860b5e10a5882a1301f3626c5967ad92e43142b9d7baee1ba5c45fe67904c59335eb652cfe73f79f1b709642be297fc397e2c9de8f1b879fe5b730fefc0702d17a9429ff7e221f09ca6b28284d95cfc2aaa12c9bede37fbded7473d2e0f1b92d056fae25a015bc353f2c83c284971e3fbb)
(br 198
(pk 9 31 0x1bcb733b08ad4fa43bb427a8b41ff9d3d7e2d707ff7a0c9b0bda584cfee2a878ab7e5307a7452330ce028cede094c7f3c87f08032f15afffc021062a57eba1533b421392e987f5b126550fb4877754da02b3f99c1e156843f97d7f4d6467fa3dfd41e01c9b1587f0f99042ff078557c02616a145625b388a6e1587197917efdf1a61f33bde8f0ab4222dd32acf5f9955521c36cbe5b97fb9ea7ab8af6f78cb96a0a9332bbdf6f248f6bb846f73a6799def0ee3fc861df12ea08c836dbe339eaba03b5c7bb799e1f19cbc1ef57c47f057ea55778432e2ddea424b4166cdf00fcf16f0e5d275e4de557b8550667a151f4e20af507a9d750e67a3cc23fad80389650a6e58a1fcfc12657ff7d5d29e48509785493cdbdef8a1c40e3f5d6f7c3c285be5f0feb207fdcdeff72df10778294d6cf70f7bc4b82976b905ea03a1dcf4dbb10390443bb79672bfe8e33e96d75f909959b8ae49fbc77f4faf3b3a10eec85e43edc1b600cf58252be8af6ce83c1dfc80e68ed74e867e4c1e4464b24d93e45ed)
(pk 9 29 0x34b4ae941e314050c9ccd7ff96e984e5f2591fae2ae97973906d7738baffa6d0bd81e597d7ae7f176269af11418a1478ddff2135dcef79b25c5080778ccf95427259177d3d83dd5bf1240f3d74c39b49d5fc8a1dfbb8ee7d7ebd2748a6d2f7d15bda9c65af526bd1e67bc807739efde35fa41fa61f9de3dc93cc7a9d2eecb66647f3d46edf9ebce304fc9cf0faf0c8ee81c73fbc88ec3cf1887fc87036d4a9487a6d71176b80f05863de19eedee671fc1fc070887b0cd7ad92405a68282b093f33a1090ef732a92e7904decda36c38c55f8cfb9eeaa82bbbb3dddebaa5c3e4e87696aeace37a5df1fa0dd254e666e87f7307ff7a6e14237d78ecf61f1efdc5649faf54be96183fa7edc4917a3c56862f897be9753bcb5c7e225bb393ae609bbdbbb71f88c18cff4f7a6c8a32c3ed1257f97275cc644dfb89b5f9eca8403b98fcde3969b7df53fbbb1d8fe1bd7554928a003a6cc56709a93)))
(br 120
(pk 8 28 0x3abc214b47eba4b5e32b75f97c50b59d9b4135ee4509df79749e15f9471122bdc1e4f9bdad2464be8e91e564b178d44f3fca2fb5b2fa9ae6ba18bdd2f95af25a658ea545f4b9852ff17b9a539d2c6a3b3f8d30987c8cadcc22bbf6e97c6b9b0bde454bd739065d56d1da6795fbdd4ea71e1adb985e54ffe30fb9db5c9e8eb4b3c53c7af88bbdcf2967f070429e456e955eaf7692746d935957e27b4f924e562f24eecbaafed2772e2582d973f6b61823bd496e5f3)
(pk 9 28 0x57a653a0ed6675d559d47477f104dbb863e48533f08cf196197bae418c9859dae07e731e47afc8fc223865a79308e6f30b3c38ef4f694cac9e53d79f66b93227af3738ed54f7a5cf7ae995264f07ae97d6ee5a5cbc52d6176a35d915a112f5e26e3a5519862136d0bfc5e5549e18a34f7db9968dffb1976a91d8641c7fe12e96e9350ca1796e97c4be5996bef2a4d24d14ff028ba038ee3c7ff117c45dbea2fe54ed342444714ccaceecfb0f1da6ce716852d30b57ee761ff1d869bcf55513a9e2b87096427fa6f5e092e1db26a57fa0d0b942f11cce5fa9fe24b82f49b3ee2a6c4ac213997da5d0665fff725fb4ca574ca7a41da9e551d7c770e7fbd53cd8a8f2fa5d07af32911ea02a4d751d117697f991fae1872becdf5e97c4af18148a9308e6193e3f10a5d5402864423f37bb27bd457234894e76d6275572ad71cb29ff9422760cced6f5685f6f794ccba573e58aa4722e527e0e234cbdeff2549f66c9e45daf1559))))))))))
(br 102
(br 124
(br 123
(pk 7 27 0x40e20e07760b88e9a26d23b232b8e5bbca7d6f0f88fd5258bb865d4dd06a68d850e0185a670f8351fee3be5f62ed08063ba62b2371c88fa115f460d1dfbb299d8492566f7ab65130f9984991530788a72856b014ba1fca499df3ed0a1c5615c44c711fd05f988c92eda10f8ad3d6545564b5b948270b)
(br 116
(pk 8 29 0x6bba02e39efcc1e573b4dcef86a3d31693782a661da36739c868717a864f6bcfbe4456c5c3e8305c115fe4c7ac98df94bae7f9c2be92793a53774e3b3178371cdea476bc660b94f5b9af472089ee21a6e399ed794add6869f6449f3fa00466479afe2bc5efaed9bcced692f72940f8519743197b25d59e0183d62faf6c55ea861ca077b8f9af2760c561ea3ccf2e8bcce8371dd924562213bf35e2c2ba80a869b99d19b37e20f9c49eb037d784397543d2f30dd4935d798c327af0fe6e118385358375d62e2770837e63b0f29cd9afe26cf506cb09b76bab3c2170c85931db3d068cd6460d5fb9cec4408ec0d7aa6c7e49a2a0640f08fd3325f)
(br 105
(pk 7 31 0x1031f99c16ca330181a0698d9b8e097df8642fa89d3df479c3322970b9d04a8ff5d3a18cd44a6166b67921683f1a9999fe8d74c7afae3bb39f04ec2a074d373384e8f7917fa645e7c6724853d387c70ae81a6ed616431755b3a1e1ea788b43b35025dfef31254709cce798570dc719b5a78eaeb1da79c42770d2cb68710fcead26196f8ad065f)
(br 141
(pk 4 11 0x19d06351297cea87a6e4b27b581fa13b)
(br 85
(pk 6 24 0x3bc8f0a3f357b75949d2159c01dce40ece2273f85d53253ab0c8f82c7a352f9af06f4c6a5d71c16ab0fad9f0cb66a481a5a4c56fa73a7af52779)
(br 161
(pk 5 22 0x1ff970c2f4ef6d8851793aa1dfbb49859bdc31125b9c665d6b73bf155a26c5cdf539cecb)
(br 66
(pk 8 28 0x464ad85f4e6b3d1f94fa1a6d929b3c0588d3933885e0b1e9ef261f8519816d7b5f399c564d9af24c891a0b6c80a19d79bdea4d8fc3aad9c5c775798de191e864bd443e0f7301a66726dd864163db70e63f2284e659632c3da129dbb8e274163d22b9d74ce4df0cf70af03ab1a833031115a6eab8f24a9d0a16a8bd49b68526ab6bef46b5b1aaf5035ba3d2c93d242fd79)
(br 117
(pk 7 28 0x327e214c9740b00a87ee89924ae9b84fc33b69dd8b991a8643e994c2e25a92b7acddfa1f998bcd61c845a7d51e88896c0c97cda11db336e5f81fceea3582e99ee5327416f7d66f0f9492cc808cdf7082bb9b5ea69d8556eba84e22dd71c3efabd332642f3aac2bcf50fa9a652764914fd1a61afe4b1783fca1e3b6a748c32939e5a23587c0c5349e57abba7)
(pk 9 27 0x442f3170dcdee394a0bd7a9a11d9139a60e4e6a76b1b8d7ee87536489fc281e2211818fd21a861d5b20be13aae3c79af3b05b2d2f108f3274ced62a53214be6e6bc452cc844a76b4dc55b2138f4ce6782ee76e94e0c4ba35d0b863299f575b86ba924373b2f01312ad681f31b30ae81c7a6e754e7e44e0dc7c1f735b39e1190b38f8bc28ac1709cb2b5ea424b08188d9a35370b794aa3107a3c7e152e8678ec5ce6b62b05e86d0876e3a3dee0d399da3ce7ef031926e7e164b293c8139a7477c6a9222fb93a2ba0e72cc549a9b6852a939db81a6e40f090325124c9154d7c4a571cde0d69dd8bb99d9f96cd78a4e2852c1f0f0f7cedbb520ffabebac73f032fa61cc2c6a1f65258bdaca6ee060caea6b18a1f0b0cfd818d7a3e064ea48ea240e147140eeb959253657d428794ced94666f29b5b2a5405e5eafb86defc925d404fa64a6075693)))))))))
(br 109
(br 120
(pk 8 33 0x1d5d60b113587a1644d44578ac3e0623d3592f28be9afe646a4185be43b3d201e303a66b8592775d8f2a7ae3213afe3cba92c6af544dc741b86a529aa91e49d1ea7437d9844e4e88496f97df2aafef7a499c5eec3a98bcc4763e65ae19e60c66d624fe43a9968bd257f47c4da1155c7168aad7ce9e23efc0d6fdea4541f3a60dc84c328b7c81f38670b5ce71335dc309df7ac3d0b06e5ed26b223b4f04a3da2d6ab0a51349cb03426b0d1a65b6026e1a2f54f36691cd905b85ccbe55e9e2bbdfc3bf0bded61f1dfcb761454d3deee18731e3dcef9784f73f04d366fe61cdc0c5fdc63c83f0f2cbe2724a8d45793a52a5c58a7ebac4e9cd6a725aeafb1eb8635659ae296065370d038981a04d72449d572384686e3a3)
(br 117
(pk 7 23 0x76329dd3c1a0afc66d67314d1cb65c730d037542b4c012a8d9c10f9af99135986fb3d39f276fcc8824503511ab9dc3732087e842513bafe77c1ef569687589cb9f37c5734cdd036c8d9c1f79052c40c7dba9b83403aadcea2e63570c5e0ff72af9e196126d03aadceba859acf7c173d134f)
(br 113
(pk 7 22 0x386418d9e6a69903e079422d976790b0f3cc651ec21f53bab0ad79229a67586471e9a537c94fcc3ed79485bfc4c1e2fcabf99d038d4a7e18ae8db013793b75417ef1efa78702efc0f7bc160d0f9aea7819bca78329fc8ada11e97eedd537eac47990cc290b06bf7905a94ea94dd60492ca81d84ef9dbcbaa829be8180980b5afc76168fe782d6b73e9)
(br 135
(pk 8 27 0x1a5aa8c7e974282e4d9035f6573b23a8aac225dd904e9129417685c742b5f95a690350d8623f53909537a9fc6ce506240c56938fc5e550b43ef8a9cded420268581c1fb5e214eb65d50bc4e8122bf8bac30fe0646110fc0ea6d304e831d79bdc737444bb4c56d60171d188e9bae24e9d7ab23ab3ae39bccaaa462b2f7c66026cc4e89dd7a07236b7a82e8571df681bb0421f97c2eedeb84efb40e8db15d434dc77c76b429ad1b394c57157652c232b0b)
(pk 9 35 0xd53da463b9f376665a11c2366ab469be213de172746ae3a14be9b88193fdeefc96a9afce0bfc8130761e459b72d7899d562b996c0e243a69d87e3323a129cd09141d2e550571cfd8cf8640c2752831fdee1b50aacce52fa92daf0ae212ebec4ff2528d5433cb8e2b1ea9abc54343bb3c878a5d7b4203c4aa8f685af53545ef2954309d9c9d2626a44d7cd99afc518e514b13d03225aa2ad9d135e2c2d3b9bb32d507f0deadd46113ec73c5a016ff98f1b31d9ab08053c3f27a3d95788070332d11eecac0bc389e13bca1d19f605c07cbde874e85650c2f5605a043cc2b5423ce13113a78af86386a1befaf140ced9c1fa16e8595604303aaf5cdf47a864b17f23a3362ae8bb1b6d087c2f01229543c0bf502f7427d12af0cab6f0bc89e75ea7a666c9b6111827e7b0a9b5cbeef8952b8e587ae847d47e8d24e5f598a61e07c90680724a6d21afe6f03d743ee7c4c497aa365a336f5ce7c1e53918a3f4154d5fc9703309154cdebf8450f69487136bc9e4ee77acd73cb42444e4dd9a065292d4dafd9)))))
(br 136
(br 117
(pk 7 24 0x826573bef1b30b24c6fac1fc2535265c5cc3c344cc5c08a69bf72fe88ed3cbf2f2494d5bc9f37d3deca0b2794b0f3816824f2956e853bee3a8beb86e7293339dce8f45e4b70deeba1f4ee9aa7cc7b567bc51ca89896992c2d7db9b9e9ccaa7058d2c970c7b0632fbd84043e333df24ef947258f41775)
(br 113
(pk 9 28 0x1f670dc73abcdee4b1aa305c2bb7294fbba1f116a104ee1bb6f720fe8bc3e977dbd87b83d920eb39f939f39e5bccefb44f6839df3eb98de7b0328928fca38425bb881b388c818ff95590355fd38f84a6c14f3c32ae3c4b064b19cde5e55c11ceacac67779e465a2f6ab2af964e8ceef19e0eecdd3471fc0ddbf71bd9759572e3c9668f3d11f343bdc0859b273ab17b9d773bc3e93a6e3533c04ea8dec78a1d373bdc55dc7e16970f40af42ad91a99e52d0c1387fcdf88cbfe6f3131efb279ab44d48ee9cdd2de9c561f44c0b02c2569b5689a89df0fe06baee8d2db9ba2a1deed56ba81481b389b7d93c91d99ccf418ad18598591a5d2719e0b64a4944623d7a4e715b8644539f94f432f02d2e1f3764a26f61a889a52af25a7b28815ace1e10a9365bb3a5c36682021644ddf2274e1b3ab1da3f3ef)
(br 185
(pk 5 21 0x17ef7cd85a50e2f3bc043e2f87cee9b5eb2a18bff54e115394ad7f3b2382ca496a2ab)
(br 151
(pk 6 22 0xa6caa395ce4db3399eab43b9854e3ef166fe1deab497541e3b32e3b2943a26ef9ef31c22be6cf3ed728a59bc9e83)
(br 85
(pk 1 0 0x7d)
(br 97
(pk 8 30 0xb4b28f5a3a4f58d99edba27735de2166ba66b6f089d529716a15fc051e9ecde566b4e8bdce89b64339070b1e8fc9d6c57beee6be2640d188a0aeda4ee701fa00c9158b415b3beaf5ef18ee7274a47e9344056e216ce46e7ab09dfa5229d79430099d78b885a33fd55bde163da9af7b5c99f54373a6ecdbaa6ca019f7e31e13b567d0b47e46b898cf44f63f04fa40ceff27940ee3d59bc1f7989b86e7295d489bd9a48c3ea6b9e8905ac3f94ccfbaee64b)
(br 163
(pk 6 30 0x2896649ab0b13b8ecca52373ed08d4565942bd80a3f2ae0b7e2bd4d6bc24e863f255846a8571efc8de5d9ded7275137d110153)
(pk 9 28 0x1a8e1a1efcbbeb00c3f435b92c275c30fdf92ca51ea4c2e5fa36b88bd944ad4c81dde3dc4dce55a90117bebc94d0774c0804ef5802272b79460122274e180a318ec2939bc3f448f29bef037dd8ae9888100a36ba18176eb9d5ea6ee1965f6edb5f9fca391ce32626d8776fef62efbd90cf0ed216a4bcbb6fb17b64170f9bd46063de769dab1037615d167f1d87cd9875138c2d6b02335207cf631e88bdac1f53131260446edef103bb70c9303b39be0d0152776daf4dda3b868c67a237fde3167717a6d58171f19dcb819efd63b6f0098e04ec0f56ce0d37b9c6384ea307e9badb1445c55fe2600f94b0de96565b6a7e9ba72c9600f95f9ecf23f3deba19bb0fce9cecb936c4bd3b8df6d8ec05949b3d096cb03062019e20177881a48e06994f3f87a1e9e409bb0e012f7d7d89c4977db6e229bbb7729a87c8e7d00609f9d02b6d0ee31c4ce46a6872b328f400cf4e2045e0177aee2b1689b19ded4d67f64737812adb30c4e7add5346f718adb3abfa18568d85031fd10d987a50c4d9ea4b38fc6f8620b5d9c7f8a9bf47bb6cfb2eca232b3ef9bdaf4ddc31580c3d585c1))))))))
(br 139
(br 120
(pk 8 25 0x2305c0df5edd506a5dba5511b5e55388d699757bcef85aed93ac2b7898a68e49434a8bf0617fec7896960d93a261d53137adc172a9c5b2fa830b53cd6e1a9954a681a79151e9713815f7a8652885f6e18d69727ebb9d13b5eb72589f06224b8588e3db2df3ea99b307ce4781088d5483e2304fdb0fa79486398ba78f409bbcefcea89625fd8f1ade88ce591c0c17da3b2941f1c2fd329a7)
(br 111
(br 100
(pk 8 34 0xfce7c391172a0e69af50d99393d9754e207a69f94d618cdc0dea6196677fb543f1d64d14e524ac9a0c42bbeb4a275be8f1fb0b2bd41a77c030130797c3e41d7f4d5b9ae6bfda201ed4dc6f521adee6ccdd384f01dd478b440d1e3f3be40c2f369bbd4a4a17199488040b81faf0335dbc6fbf76b9c02d6a4023e47a785a1abbc3fbd5329a8f22534a11a6074e1d7238fb81c93ed9f0cb459f4d80187cfe5c05d23875cfe0d53ddaf5073c50283f0f011f617dd73a9c2737d6e7d8f6146dad985a9b919d6e996a35ea9d597708bed7e67d3d2e5f2ddde1575c08a736a6a07b229a1aa6818af07e1fa5db66c61026a37a74d2053abce9ad18054f08fd648e30fc0aef9eb2f13)
(br 103
(pk 8 23 0x5c2c4f462771d985a4e89d29bce843af46757a1dfdd206422b9be0d47a311817fbea89d3be93a188a818780dfb4b83d0393dd52ab0c81d341a069ef54c30126d2e5f103d773af8af53dba207310f498587e6bd34dd5e82e9e68faf1c52e8cf8d122a4f244f02e4db708d2ac26fcdfe83674d00ffa7e619f7030b651c6dc3f553bc8d968d1c0b78d746757a4ffb6bd85371f3749eb7f503fb40fa7)
(pk 9 26 0x249432a8d406a4b5c8abfc0c9ff48181319c579335ddba627206155460626e9c7175a2a4c4e3f0f1f45364a79bd2e27dd35d2526d787c63ddc71f50274f00d947a779863f754cce35347e76b737b293cd5e06fdf76bee060ae272f0a29527869442d3bcb15d2c91ef806512f32d1444e01f5493f6937108ddc2cfb6b37adcbc6491ea6eea4c931ed33ee10af771d9f8103c499ed0ddf3584afb66d856e696181859f681bda3cfbaf3aadf1ee4c93a677c01d6a7516102fe878fdeabb85c40d182ddbc8e0071749710953df69dcdf5b6570d75c116b9ad39ad186bf1521ed48d735c8a5fec53f809a9b5e2708a9a07a77537644602610f9de6f1999c5e0345b29373a23a19ebba850b5f607d49de930d48d27db4285a68fba29d928fd93a1e2365a7aebc9f130d9817818ca76a56ee2a21c42c90febd89bd9317298f44cef53889a9f5317534ba713d764cffae89a0615e52f513914cc59ffec04dfb77c5342e167e0fe069884eca986a689dc52a6eb94d2727adb82cfb6cb2bbe1e14b8ba9ab7931ea7604f63ddb8a631323ebc53ae3668f50e98fb77c0af03fa76dd53c5cfa44d6ef291de54bbd40f89a35f)))
(pk 6 20 0x28d3deb980b5fbcd776a181fc72941b3caf5011be37ab3deab3bd21f8591335e88df75851c7857b146068fb5f49e5f53)))
(br 103
(br 123
(pk 8 30 0x33868fcea78fd2e931e85b176c97e066f8fcc349b170e5b3cf97717c27e7e4a3d9cc5c89eb93ced1ed92f9279733118acea7bb6c8378a05817774c5bc0b37b5e6e2879b23f79a1026339bc0bcaa061cbd49f6ff54c9307b8a818fc133d0656741aa656e600f81dd9f54338b2e8e4516afa9278e1bdd9fa0616677c27769eea8e28fe61f6c8542d4d070e2492e2789b9293a5d459c3b317c8ca52f192ce37e36ddb7627c3120e7a1f13d141f5e2de07c4fe84bfd1f80a3d0f83d9462ddda3c3c153418ad3a52f7)
(br 163
(pk 7 22 0x1bd4e43a74ec8deaafe49859d5457bf6b1738eea8a90f3721df4cb75404ca5bd14adf38b5e4de9a0643bd4cb3387c1e5369c0521d3aa6d78cf8616f0e93478edae27ed0f83ca56bd4cf405fc5a17b93a8f23ef46652b5e777e5f)
(br 105
(pk 7 28 0xd00997c7be169bf8b84e8db2551e52b8e0d755c4c788fe33ae1adfe87ee7554388b5273b02470137bc1a8f5bb869d0132d04e0d70d2700c95b97cac3dfa620689aef038e24e44a8580a26bd594fb1cb8e10c985ffa27535af53a19432df9ded155df05eece1af4d43496bcbefb71dbaed05bd42d15bec18719)
(pk 9 29 0xce0cd34d9c13b2992835baf4d31e19d7b9d33c7bdc36bd2681e08c9de56478fdefa6ba8671976daf07086583696781985af29c7da41e0d26eed7ae747af729e06cb1de8193a65b5e3df2973a67b5def7889d13bef8710e32ded73f4e32832754c8365f39948f70d9b4bbd50c44dd12f7c64a6d32b0adde4eaf15d47ef740c3e65b9c370b08738d366d94a5ef9bc2d822b195031f5e2bd1871e3d3bd75692759c76cb7b86ec25204761369d7397729a7bd310b49c77a43e97014fc0b930390b8f3421fe7126876ece0fdae1380c717386e21fc99f74d5b9c7528859cb5493daae7704f5e50eee5de0762e028f442c2ceb9c9b67714b7ed0fafe4e953bb789d35ecf860b5081681b2d750dd0ff46bc0b10b3b96b72078f2fafea6c135f4eca7dd20594f1c7a059589d23c2c7a9216a0ca5ee9694f7a1baea76660756723c5a3309d6e1f5ea9c13f0ce195996185dc1198fc2d5d51ebdf1ceb3f386e38c3a0d78bd53c15c87d71af326cc3f27a1d3a8f822743d0632edd4ea6f53b297baa994ec9e87bf))))
(br 97
(br 180
(pk 7 18 0x20616de4d87c0a3d03207f5d856642b462779dc700aa906f48237fd19954661422f720f39d8a72330de9c388fc1651dcfae20bf57ae7418087d0a9d13a8a53aabdc962af0fa0c8cec65ee51cab036723df4a76f2973b74e7324e808adc7ba83e40e9d7f38bdee3af45fc335d4ee3f3)
(br 163
(pk 7 23 0x206f7c99f9364794ec028558b962bedec494601a602cc44da07b2b23d9da5add4d11ebd7f0ae850b0aa76b3c71ec7b7149adc170147b75f6d793ae1b8f771365d5fc7ebbbdf4e5354e5d05de8ab0e005549d5973add4d5fc16ef19626f7b36a6a19c49376483d7a9df6c319)
(br 135
(pk 5 14 0x9b44f583fce4b44e817a736640d1b68d4cd72b8238a586ee1aea8f)
(br 111
(pk 9 31 0x3f4987ea4a3bb738053af7d3015dc43f388bef176f7d30f9de6f35d266f1588addf697d9bb85a0fc0aa9189dc66fa328f442828583c0a9d273bc0f478f48e4c39d73be29a47af8b9d51394df7a8638b0c0184e6b8f7a37a93935e9a054ff605b9f2e91db8fbf7af10e7604393bef52330daf5ba874c53d735c2df51e28529aa6f5d9670167e930fd48e21f879debadc199a9184e01234335c7e5390ff641a9f80fd07e168f1d60dfef76d943b5e55230d47e0b809af44252b5e93d6fab235d9c67ea87fac29d6671d9a7449d3f493d784cee2ee5c0e8c7569c8c5e23faef9aefe43c141f16c4c19ddbec160f7a986ea83adb8e3b3777bc8c8f12c8aca63ef605a12918fde2ece33c9a2238c063b497b35d31d978a54c7c39fcb8bb49491fbcfacf88a7db39e804ec77ac7ecad42bc5ef0b3599c928c0b018cc2d1787e9a0ff380315e77d54774f03)
(pk 8 33 0x69bc5cf8547a2f017db2aca0d6ea6a0b0315a489dcbc506ef0b455bf8d7aaea1237a91e40e9df683294a68dc51126c96872ebb164e5a9abfaddef4152496c0d432eeb029eea5aab25d32dd943addf6832377b869d3de3f2341add755e9bc66922cf0d0e2a8fa0a022f0b6262c83fd3710449b591f974cb4aa5d72a1deafb3899409a860d242d275b2a6f38efe87e45bb82ca485348b2f7bb6538d1e672a9a4cc2d7d3e914e18ef8061fd0533eb7bd7f6538c42b2baa868c6567a8616be8f98b8ce14534bb70be0ceda90e775ca51a4696a64509c576e85c0c232aa3ca53befaf7acc4c56877b)))))
(br 111
(pk 9 28 0x6b9ce5ea4e6d1e2f22949560629d65ba74f50240c89ae22162fcb55db2ca69be36d7e62e0c57a81d6e05aeb2ddaa6fa4cb70250e3c4f6b464dccb5c47c30cb4628f50d0365761f6bd11b302f9c279456f0350dd87c8af537a5dadef74d3b9ac8adc76ef53422cb50d03d91c3672ac3984ce93a36c96a8a3c7ea1918cbba9b9bd2727eb198af5fcef9ec6626286d635286ed4dc5c4e41903927f763b61967173172f2eb2c659c79fc0fc8e516700eb9a387d2e77cde52224f899137b1aed3ba26575ba9a196f5512eedae012b949ecaa44c3e1c22d67b19196ec1cd0c7b89a1cefa482e074c4dd7eed296b8f5e295cded902e180a5f99cef70c05119966e89aef6872b1578222b80ba68bd52e2afed8452d2888a784525968029f9922633a745a0b53615cac3f2794af5d52d51b31abb69215e96b4799f64ca91ec3b72899dd84b51332331a85a19c222d10dfc37f32fa94dd89d4f26d9ad840c5446cc9fa7730dbb2c0f3b0fc38cb2939f89914cea1943cda1ddb03a7)
(br 116
(pk 8 22 0x23c0f5fc9bb53a679146abf89b76d24f1781089c49fce7b32aa9074e1ce0fca44ec6a92bf0f93a77269b80ac5cdd5d3dcd49ee7317a71783e9997483be6455596118173cd881d4c81d1afc3c1a38e6e5335103b9afd09826814a72ebd379947c61a6cad26776b9d7ee724a74f375eca64f2f8984640f4ce7a7898acbfcdda393601c4f1f12f0c0f539de659d9eda7647194e32c9e63909b08d5cf90387dd8ab36891c17d30788a0b7f03f29cf83d05d776804ecedc97346186e18ab3f03)
(pk 8 31 0xf29a73b874e818948a3529195cf4edd2919bd5fd6e872f42c32eda4dd4605bdf69c4d74c9e6b2064ed319954567693115269e871bb037bbf19538546aa18ac576133a0775417419ed7eb7ed29bc3439144a6797e16d28f3893c3fa9c68a76cd35a4165d4793cf6a65e25ca7934c04c0f451dd340fbbbf03fa89169c777e026b7128cc653a5ff9c127a6c30df52bc54d274ef9db17dd1bfcec34ef71994ef407a9a4dd3991beff28bc54b9c660b8a742bd37a5c2d3b27748350780ff74bbba61902653e5695345f43071e5c5cec645d92533b196929d39c54311768cdcf4d819ee3b1941be9be332973c0c2ce673450449b6f83ced7b4e3562e71add4d30b8a6e920b04f7f26615e9d94712afd540bdd956fc234e9ecb)))))))))
(br 115
(br 166
(br 105
(pk 9 29 0xbf831c0bc97d1ef8e9229a573e71805cf9a52944be5b8edd22ae51ef8855df1efa26835d5561b0b44b06c3be960dde462aee3625c9c4bd2ce654c70356619f14673de58047201f79b41b1efa2816adf963f25a83615d47af244cac4c1981bffd1ef73d065f6b368e3b3e47fa73da5209120f1471138f5a3afc52f97620f2cdabf8c773e887dbc4ccfaba9de3d6700c529297eec2df71ef8065f19b8eacebddbae19a7ceb66db67575714d29c6b90aaad444a1b1e9ad142c4142c7fbf045b76455cbdf5e52e5ee6450f477d0cf86020f171cb227cf432a2737dde3bcf5c7755f7c5fface008f5de4f9b33eb8e238f165094b28a1e93e5bd7cc25843108dfab78c7d16c12db38cf6dad9889f7c5b8233763aa1a6720d34b391d7e55f1c8308adf0ca6c4c76e1b8e71c3112d4514139f192ee40b154f)
(br 177
(br 139
(pk 8 21 0x66d73947a251f8efe949c5277c7e6f73e37f4c14e1b28d854ff94bae5855734e1fd509052db9ebb9b5cf8971d656b2ee7f05aab19b77c7a6f8ebc6e7a4e6fe2ce844363525b5c8f024ee652586ccc82a0c7c6af76dd8efa0a4b5c35fceffc03f40fe363d378a414caf3e9637e2ce8964ee39f82f57896ce77c1ff499f38e2a6bb7c77cc708dca79a47e77cce73ff7cdfaca9dc2d3586949a50a815d44c5a52c8415d3b8a6811fa3cec9e3badb5c9046c7a7f3d13f86f88de3e330b)
(pk 8 29 0xca86877df7c0a9cd28d5eb66f817950dc1077df14b32cb6e1a26151feb653680ce2b8c3f99688ce6f3276ccc6faea3373dae670165f72899608b48f16c0559d1f806d1dbe27720aa2ce296add5ecfe18e67cc16905a71c705d83665bb9cb5dc053e01e91c64247e1e92d9a532c6abab4709ddc6bf0120bcfdc0d8269d4225b38ef8597f5b6a20bb929c6c4b8e9acc8e1f3333ddadbc94655db5586cde6fa26d30467251f19502bb85a89bb63337965ae4fb4bdcecf4a2027b9986c1b4fb5ccff46773e1df0ce97ae27782e542509595d7e28ec8b28ef9dfdf33e38a962a12e929a3b8c70cff7dc50cfaf954310eeed859273312ee4256be9dc2573f6da269e02cdfae339c7cc7abf99602fad2413b1999f0aae4cb4f1ce0bee7d730f8860b4ee3c9fff))
(br 186
(pk 9 40 0x70dae474e789575516c72ee0d00da385a76f70434551d22f730fd3433a75311d33d346676fa542bf2dabb3ae7d773bee736a9a789e0b152c8798eba56a10f99d6daeef7a6e518a06d345e02778c9bc9edefbabc509759b53a980c55792b0504d12c0d19c1a1f6c7095760a09a19db1edb2572a3b12c059b692af12e9cf3c0ef4d37c74e7f4a00df7d21a1312f29f7d1dcfe45cf78bc6e3df2c4cb6d3c5d290986e89b3f8a882a5f31955d35db1d979f13d054d53b29a73cfa886ee68a0960bf6314dadf1ee6d73f9b2785f4d1292c4b129db7d9532a535d98a66cc9e4bba7b2aedbdcda1665d202e9bce37cca5f45c633bcb99df2ea434f89620be5955102c959fcef92bae4f914b23f94e6543154d7bd0c5d992c58ba39a7f336b2019b17c6ec4ff913e8a7366c6296cb201a99b7968dd02fbe01b47e285de2914979fcbf68e667141b92a822f7973e0ae7ca6b5cc52c537f2862f6c1f0b12d954c48a3f8d8a707c353ca436f702e981a17adbb14dd80c0bd606e5072b27b964efe6c078d3e90953e7ff3b9)
(br 213
(pk 9 27 0xd70f4ffa6f732993dc066d3de880be3b38ba665955a27cda41ebbe198fe453384373be2d24b7c9ae2f19950aad4cb201bdc66f13c8cd9419859b32293e5919691f1ae66f29e08482b4b9652e7ffcca9f2cc4b0239fcbe44b6d02cf44f59165157482d35443f84e32de1e8deba3233658a65b739159df613a0c9e89aad72e635d749e66a69ee3e6587f49d45cba719ccda8a9b4e53fbae47a899bc417c8106d3d6f0aa9a1b417987af21bbf867d2021f4f9a564d7792f047c9723910a78d1f4bfcb66d5fd4c6f2cf31939fbb62949a5ff4e2fe58d70d010cfc99cf23e4f5333eb9ca373dc594f1779e3d72c3fb5fea782e794b517c4de3ca7b49bd9c4f862451e97cdd350cf8e6d12d50bdcdd012ff332c4b8337594be457f99693b4af13990d300a7cb269732f2fe0d3380c45322f888d4273fc8a037144ae3972675944c135957912d3cd3cb17b9d38df2cfd8f)
(br 222
(pk 9 24 0x37df5bea6c861b7efb8de5953de4a7dab3ebcf2c4f7de29f4f7f9021ef6fa268852d9f3964be7c6552d4d139042c25a79e40f3cfb7229d2cdd332f3c8bcf4e5be806a6b917a9c9f6e6b9cfff7d3782d72a4fa6429859e8bd4d5c996fbcc3bf951df5f914a484da73e79e58dc5f5dcb26d6548a7a1bece451ea7c650f9ef6718eca915ce0b4d07daef18bcce251e991cf9e9be61a0aa6b3f87a8a754a7cb5dd055379bde3bfcf33fa78c50f5b482b8c67b90b5d045e5e57f81a7a537c9a53cb8c77d979996e410b5a98170dcdae01bfd44a23ee79c61de7a6b8109c89ccb105d391f516f07ee42ce58f4ef18a71ae4efc4c09ddf37dcc968c50f9af05418ca8816b63bd1ffece20a4533af11dfcbadfea28f0fe9628f6cef369dbd63ff2ada1881a639db1f32f3a70ca96665e0dce32593ea6a0a93a8fd35)
(br 231
(br 78
(pk 8 25 0xe7bea0876636bc4b6bb82eecd5ee19a4cdf433e7fe7c5ee542d1ddb0b4ff6f8cf2a25b689404da772d1422b964a3282b9e01b9f04d7bdc57d655dd9eb39b79f5ccf4e6129986cff6eb9e0d5e2ec7ad77f045d9f48ceda22598f4a5ba31cef6b3785be433e4f917dca9c96fa4f7cd97f0d3ddcf157d8ece369b953477f962773dfb619928c84ad27ad7792f11459998c8f5f47cffd7199be4be5ae3a99f63c12296e1a17942a68d7ff25b78ff3396601bed9be7cf3efe913fe43573e323e33e41cd87cbbf6d7f73cb2fb6bb96a6939196f791758fb1e9acd99f4a8ddff2cdc8a7b95344259136fde6fa35cf1df296cddb20aedcf6b3b6cebc4cb69410b20cde33157a292add0fa1896606bb3de4261b966d766df645ca2c8b7e3b95f84421b6876625a69ae8b8774f)
(pk 8 22 0xdacac6211210a8cddb32d069e3499d3c76674d2dceddf29ab334fb87a3713dae4b7b86a70c2e10f3c93d0c7270fde7bc6744f1b9c3b668329bc713db7e9cf018662f0dd72f7ac896d1c8acae1806f23f8f2ce9f1a4bfee353bee3a0e984a64168421fd2cbe1bf953ee746a677d32f99fed766cb76fb9d19c94f73320bbe37c1bff650dd27f784a599149e3338c2a4b6d534142716ba868c6dc8458a50fde3385eac49c55643327732f3a7))
(pk 8 30 0x1d4ee217db628a10d27a0b27a9c84e784244b17363160844545d593ef3d2dcf8720b129149ea73aa50ad9addba314da59967de110e47b219f7c71c6591399bf704eb77d85e7a597ba7c79213dd3ef78ee7ddc94e15390bac8dcf73ddc6453385e7a277197a594392593ced85d319b1742ff4b1d954e4f73c6a4b2629f739e774fb90d4def18bae20ae3511c6cecae7c16657aaeaf14225228270cfa60a2d5a233a099d89f19d1d9a8e3e7d2ca22a6a1538967674ca73bb90088f32e47729cfbfa5068d34a2895a8407dca2ab059dadda3b9e05f866739e0507e23d08438fde963d229486786f773fa7d863b8c7af7b6b7c757eb864537c9f27a9c6baa72a710a59647f)))))))
(br 174
(br 156
(pk 8 28 0x3586d72658c77df3bddf7388257979061a3252bf888a7d465b78ce2d136675d5440877f58345e4a35cacde90f96c22daa4a33d1006445d40868ce65bdf0462de584eeaafd1ec21fc3925806bfa28642d4b478d7f1b1964452f3eb766cb2cdb2eb5dc55d5df08adc673257f31acde042b67938d6036baea7786d569385ac20d1181f7174ab37936c225e63e30dac2d069bc0401979cbf57b87d874877cbfc86385aa661ba525a06bbc5783603696138ede52f734eb6bbce5)
(pk 9 25 0x7d84f5768f01b917b80b72828f73ec27146c662cc0afeb255a8eb804ece5c75bae6f5058af7bbec66ef9cc94eab2db9eaface0f99f48ee4e398084344ddfe5877069bd95a5fe15bb094bc2bbf884df7a975f739b6ac8b2cebf7797f6102faa2bd95a4cee59666d3bf23883b9cb931df65a15395de4d6ee21f351c5ec71bc21be252f7e75b31a3a9c759653dd3aa65b36dd78cd9b496cccb37c06e9520cdd7e58f957d92c086c5ce2e7dae0564431d0973f9861dffa9b87fc69884ae5437b75d0ada467fbe968936b92b969b80a1f73bebdd218856e37e0a4f1311d4d8df149be969d28092d0b73beae89b93b3629ece9b17dca4e29bc992ee4f185603aeed97c4acddba210af6f98bbd5f5ba76b27d6d5fbdc01c4cdd4ddc710c71b660ce6eb772d139399b44d6c8202760d36bd442f7d27bdca3d60068ebbe2bdcc969860b9b429c9646aef530f856e7751c63c25bbb099b1b32d447f))
(br 190
(br 78
(br 124
(pk 7 22 0x14ea7bfbb6101ff27a4dc30dd644aeb7d8591c9f96e22e2b2a7c01dd41a2e0111e391d6ebe233520d567e9f44b7aa53a90d9360e53fe31679c6e8864d91466c5c65eb0b29c0bd64fa5ccec313ea74b)
(br 117
(pk 6 18 0x14e114f45c7ef184ba40296150143df9739d414f25e9f5b28c5c8afc82e2ecf1bef8e0860b1bc6c059b90c4e750c75fa9ea4527b3b94a3a1b966ca021cb8e6612f5b2f314bd537f7)
(br 173
(pk 9 30 0x230c4be67129de10b7b5d26284d29af2e113f32f2d372bb378d2c9759b8e49a3704ff1a0b71c4273fc62b37a6e59eb1848ccac749659c14dc3778edc23149f3c9e27e6193d7535b781661909ea6cf170dc934b78cf1f1c54e7fd36058a96ef1dfc3606faeb227b58376f4dccf89fc4b05f3c25f3edc6522154b9a52286c164de4ccf86e2f7fbaa950438b86e5989cb8e9b8de17e739e2575d6e8b9cff706ef706f8bac876be528f232557fefcd8d78b9daeadd7fa6e150d9adbdce5bb3877a6259659be641275cc64de379c7598b9b3054eae2ecf8466e38fd137f61423726f261b08a0837d50ddfeb20466f6fc722e2c86efb1c9ef4b12bae4dc95f188b817a6f1f3886128440dbe79bfcb746a1cbde9b9ae5e4513ffd6e1cf8c48b2a9b918909178269cd324cdef77333bfce31a872b219f2ab772cb30e4c5037c5cc365482f78099826e38bc6aea9652af710b9edd22e22a0fd872ff5fd366bf8c825972ce2f3c8c56dd0e48a9bbfcb317ac723110afefb4c43739e7e9badcb339f9b34aca915e30b3aa75698a8f3cf35ffce798a255b9cf9ba9bc79dc4bac8d9ef23c12382b26b715bc69743)
(pk 8 28 0x22254f7915922ee39db16e9567c84dd51c92c16d713fe33def1a0a6ce7028a49f3c6296f29ffc8c488c3e59af3127dc74db5d43641296baeaa6426b9e31efafa5c7e4f72dc3178dc25f5d750eee64fe2f266b93f89730c273e32f8a1bb93e969b9aeb26bb2f3c4b5373d37329171422113950c9e4bc5de37327edc4d98bde2330b594e32ccce15755cd2e6b8d9ae8b8479d73cbbf2c41c5dc367722ef186c4308aca6e1dd2a4b9bddb655fe16806255d47ed1ce1e14dc560d17b98c8e586c8b2a287e1dfd6188de4fb68567df6722aea0d19198fdfe2f730b0adaeedada46293ddb4ba86bab9c969bde21b41821b6b8edd5317f9e13c8a5edc4be641f50ac7e4f19859049f13922ed7258ee05b9fc6ef71))))
(br 54
(br 136
(pk 8 25 0x45c4f26899664db11a3c88a709cb6d635fbe2f05c15128ff8822725af523d9c16762fca9ac04ef67482cf802d727e4c7696965c313f5655e01ba88c72f744c5ea3f482139ef4749f3b6bfa0b7ba631a4b36bd49f0d2cc2a5f49af8bdc21a26a23b1b539c67d01ba80bc511965049b64be70049f00a3fbe15178d52680a7bc6c97899efa23b896657b8d88eac93ff04e046719b5dee23e59dfd38b44e5c4f08baf953a09b3007ca0b48da9d3cbb0d91e7572a13d38e3ac35154b822cabd63dc50ac69567159502a2d70b7b9c5655adee154baf91efae77b9d97908014b93231977a807dc23ce77a8a260b3f)
(pk 9 30 0x39c453e9330e5403ac393ea2e4f13e7e0b30d59171589fff8f294198b85dba44f86108fe389a8674f8311119d7c1b88630f38c9db98d5de27a3c3fb783727dc317a5410cbe272ea8f70c2755bfc3fd38ab27d2f8bbec053f39c21114c63c6aa707f23c84c13486e2479f84309d2c25a5f170dc2ba712c8c989eea896c7fbce72f8fd2faf5c2f658ab65544669edd255cb460867fc98e236898be4604113df00a324e6e8f7f89ff4de62e395ca28091dfe93d711baa23ceb219dd523c41a4a8231edea7d709cda4998b9a11cc78d9843ae27a35927896459caf38277bc7724e46c335cd72570eb1c5ae6a7927a9dadce1dc93466d1b31a964c345c55944369627762872ce3ed5f93ef996b32c6565bc9bdfeab4ddea5e3f709ad4e539b3e74f871a8e2e0b3efbcb344c59cb80a989fc1))
(br 120
(pk 7 22 0x1a05844e4c322ea20b79291792c3622f4c2f4f6b38b285ecaa86525912bca7c33026f4793ea2966b015f1c40a069ab8627cbc12dbd1e040527fc98b9ef4997c6ae2a290c21ddd4e39c43388d99572c36dd89889b086c94055909fc5c4fae7ba9d14e61a97b2c2f4754e976b0d709c61aac8b22a4695)
(br 90
(br 62
(pk 8 30 0x73a6ffa20bef1ef514bd70e5131f75f5d18914cb3bc8f127cf144c39c5e3c18278b8d5af5c8f18e839284e7fbb9c35d2e311aa86442a258c5d054b738f12fdc8f22478aafe5289650909e5412f5d3c9d116c50a8724553bde35537b996bfa277512d9f4dc4b13845ae8f5923c46e4fa4ea9cb2139da546b3b5fdcb44c8a6753e5431e7884e28403ee0313ea58ccc5e0a3509d13e79cff50548a6e7bb3eb93dc4ae2ac805b708966bfbd3733eab62e65ae47712c315134b3142d420d2778a7179ee3a2618ed20d38fdcc5e9855ce73a4467a77a88ee2e8989445ef2ce5cb27bcdcfc9735fde45516556e13855723718bdc996828c7559c48a8226c8a828ad2dc72c9475ca2371faee9f)
(pk 9 25 0x78dcf30912308c139f8b8368b975304c5615234b06cbaf8dcf4bb174a85092d724a99f62f1d0e375018a9e141524114a0a87cf8f39ec5c9ed6255cbc662e8f8e27de4fbc722e4f1bdb9363f35e2ecaf18bcbba7b8a9c1b957c4c25599de17d11e53eadfe2898a976b612943b966fb78e09f53e05c4ffd4b1f71e90c6ad662ee289b9eeaf0ee44fde4f89f4b2549fc7927cdf8b9dea22f7ba868983bf3dfe421c5ef46752dc741b592af1bec430879ce7442f19e442a6377dbfc1aa2c244f786ef18deb8f7317824f45c25a7b96779bdce22315ecf5ca71b9047225b3e18a3625a7cc2f1dc84262f6e1be78f3726ba7d7f4138c421c91738e50837150a10abc7cf73c4d0af6b96eed4eba9ae9e951f8c5dcf37fd279de7da210c8f89b9c44369bca91413bfdc56548ab90abc689a2159))
(pk 9 28 0x24e7623e466658543f1a7aa79e7d77bd3844161b7b937951ae44cfb9be8bce24af0ce19d9e7aa8ccab796e4beba99bd8bf8ce180eb29d4d7c8f11fae2f23710e591c21bc6526bd5996f714219ca11b46a7c235f5909c91a865922ef194a286b8880e12dc4316ad0d7530c5bb8a370ca52c2744c0b16f1d647754d44fb5de5d55fbdcbe8c27cd634d7ba8e3898bc8a6bf38968d0626551a50877c5cb712c7124d51b737a8778957b2389756558d52d0ef057ef714f396f751c713ca3c66a618bc8ae75588f5e5c46d593eba8d46d51efb2b596450a8b9e0872199f0097897885a8b74a5c4396c555e2e55a33c7eccc5dae4b5f4e34335dcf89bed362278ba897dacde591424533eb71b810c1705d526ce3617d09ca722edc6b2ae7dc504f56bbf3c97521189bdc10d64ab4513d2cb745c30c091d1a4da5d4ef171595353ba26e5ae78c38ba092c572709e96de02471dc21965efae39f25d58d456e66d655fc45449d7145e778968af57db6287252f74fc78392882768f952fe9f2df282789a27da571521c79ae966bf8c3726c33fd613b017346b66e3858a97ce452c8d91e73c174dc750c54841b19d3e3349c05f5ac9e1c94fe3291173b09bd948df235f8d1964be3fb9)))))
(br 182
(br 70
(pk 8 24 0x8ba08525e53c1011933ae437ff17a9a26a2fb0d80bae6ef1430ffdbc9366dffef7300a33bfe9debe63c950fe30f59aef2ab44dc75dc39732744f4b5c86deea28c4f4ba9dcdac04364bc20b41497817b9bc9e4b6b55905c21a732b0ce5980ffc0d939874904036938a3037c88ee1b94f8f527e087c046598af7734989f2f1a50ddbee39ebc529dcb59ebe5744b24e020d38ae545f617e6d3e6bfbd770f8ceea085579c410d1d1b00885ee9f09f41536dbe2f18f6b88b0d101421973cc4c4f0146512ea592f1bcf)
(br 178
(pk 7 28 0xce67fe4a96d72a601b4a3abfb962723df193fdbc043ed67fae405053500a3613feea2e4c9ac353e6b8fe2099fec3763380914035b54d2966f8b4b0b963318abfb5a9d721f7f9d93fe4a694d396c692a899665344ee77160a09efe4f8879e35a354ef67f7cffd744d64fff7)
(br 58
(pk 9 28 0x2e4fc7d15fe6193e7175c38a9582cfe975c8eebf20af9ebcf3fc6e028b22cc3e7ed773c379b336bf2ffd63c4afb926cd9d80a967ba307f2602b75a41b6f83761af127fc89f2c84f7f03f011f07d04e08de96f735c9b12adfff336c3235fb8c6732c65fa8e3025e0dd33a597d94d0dffcc30353ee79cff522f2c3579c6ff6ea54ffd27ba7c315142d186e7dfc73e9bea7bd2d1deecc826f93e4244c32f57f9fbdd7213986bf9644202c685e7327fa9cfdc2f168647d1b751ef3f2c718ab9462c5c2771cd7e291725453526220c4c34791b0ae7ed4d1a21a27dbd5ccd2bd99488bb5d72a202f069a6ba9a5897ece4c50e347fcf04dfdf8f534d291b5965badf127ae1fa5907d9a36cbba5a13b8ee78a727a9b26e797827209db30bd662cd67362cc8ddd3fe4d7ff22ffcc1ba2f2f54f827468c57da4c9f2139cff3ed7d7887d2e49f90175d4dad6cc6e4b87ee7c7c5602a9a2f2d)
(pk 9 26 0x15b0bdcc34e179bcb3235d49be60da0af1a653ddc0d30f589b1f20bb3980d178dd387c93f24145363986bba341f4d84fd35342d013b29fcdc89d7bbd75a5cfcf57f87f27d3c715d43e9706f72f71759dc6c5e8d44d641b1da3472a2f5035f6441cf92e8899abec53bb3fb9d4a5c3b99d2ce98be6ca6b7f9e37c41586a2bf80afb187ef4c49fc8c4cd908431a919665d591751a5091a7e0fc2f4f1127f0fe09a530c27a698baac59c139d1174bc19978100a9e13f8ff3c00f3c395d6149ad70bbf63909ad98a1f7885459b5fc7e961fc47561f17b9a9975d50132d44364fe89ae70bf36227fe7f22e6bac99b13c98d782e6a72f9a546dad9a0aa66bc9b3f9eab21fc62e4fed767f5dd74175bdbbfe5369f9e2c89cd77d8e97c50045a1f20bf63885ba827bdf6ab6e8ffd416c9afe1fc61bb2268267d8e27f2532cdc804e39759b26e9a670d9645d46eba3aa6930b2b3a714fe4ce326f3b0fafca436f773c2797f86c5edf233aa7959b17715134bb9afdee2f3dc2d66dcefb2af62fcf231a617a6cdf3f3177d936a6b0c2b0680978bb07fd52e3337c1e26717afd3c934b31a87e6f2787f4ea6b909c3ffffb4b3a4db37d1a694c3a2791fd2ae3))))
(br 206
(br 70
(pk 8 21 0x42231f52582d757b8bf8d8e3ea9f07ee404971d81e7ae8064e27e894d4e37d9d2e3faac4f86b4e2f7d658ce02766d4f07c6676fa82aad2732d1d33a8b628ce04214f3b61662fae376f53bc9b465cc59af1414abda3bb0864e0137e89c3e3815234c370fe4f9059cff11750dff4def0168ee194be9bfdc2f0b042e34b87fd7349fece32cbca19285f4e27d274bf0c97f2154f8f0cc5dd2d259c3b9015d20c9dae1ff58967197dcd0c5ea6b93c3421e789eb319f96d262e9f095afdcd7ab0965de42a39a58ade5c7558552ecd86e333b0fe367bdca3)
(br 86
(pk 8 23 0xbc04a6e2e4aff895ca89ff7c83c35d4fb059791817e441226747ae87f718ab3f973cb48460b9e363de36d6abeecc1fd3e0893e8d6b7766e18d52e10e434b145c403069440862958c8cfe48de65346c2700912589e9f11a019faea5d76cb21b62efb1f0ceb25289adc5c726d4c05cf2c84a9f294d68c713533704d20b5d5f00966514601b597447b39f84a3f8e36f28fb94796514dbbb36f7d9b82869f78119af1157a6cec2bc670506e82b7862a7ca60344ef0ef018fc4daaf275c56918a34b444be7ccdaf8d2a8b7bc93e3b8dfcb29c4a23f7967dc86741b98b2e28a78cc8d1eed8ac440337a5deee785805454ddb1ab862572d2e015953b58ff270960b510dd9fe4ee7a5dfe2f692ccba1b21)
(pk 8 23 0x2567f35b864f19a5d964a0f54aeb82219434f9057d9b11f1c82b2a739ffbc91088bceccb13f808fc9f67f71de4bebfa08d8cbf18cb6b0b016ff4f5396436bfdc88281fd7ee4afa76f2e397dea4f9073621526972c564f82bd63773e168c93a599b5e52ee6378957f29a16e5b489fc9b09a0dc4f0bb91a56702c6dc476e5a5ddb00da4661f33bdca49be786f92d7372c3f0527dcef736a58ec3f27af1827786f763f6d2080f919731bc1feab488578d3803a467cf13d9c19817ffb9db4b02cdf22e2112bea363fcef70c8ac9f772e3)))
(br 188
(pk 0 0 0x0)
(br 214
(br 78
(pk 8 23 0xea8343f6d4f2fbfc03128af37ce18d8bd4dc5ee3bd64592b0064ebc63f1f12a71e74d08650d642ac5dee62fae6bfd9492c3f792241e71d9b7e9ef2cf6cca96c22b2e6f792cbed7cd844bea6e652d70584b9fdc4fae597cb2ba87d37f18db6e07faa0d36b67578afc36bb4e87e969e04760e421a870476ef2f186217d300c97e183e65eee6cb02f1bff197bb997de5f496530b29b93dceabdc8a0a1ffa91778c3f1eea6cdccb22e5ccc5e3cab472cc6c10c989159043e73dc2a0874d66de373aeec5c05cee2ca78b69e352210423ff5279826e199c3659711c4cb06dbe960debd38da18a6735c34ffe606a3022cd3c6d9720ae281422020bf53c93a3f6b80a52f7253099e9ccd888f81a1296686d1c4267cf)
(pk 9 29 0x1bef14144b78d34fd3a967477091c2b0b3758260580c578673f05b7407aa1fe970c1b5913643052e0bcfdde3eaee27409fb49df262cf2c93ba9f4fa021a9734a0b2095e2b2093b8c957e57708d38f3dfee1f8bc7f066087c3fbdcef087d9380704ecb6ba89456e5bdc3f88518a18bc8c4ace06895442d4b8aef1119b30f8b37618bc7c9f2d24f84a2c205148e315a6675cfb7ce5a5dc0a59a6ccdac816e28ef969f846c2ceedaee36602778eef110ece9260d2cc7eb700fdf5ddc32543e3f8d3cf8c57bc3fa674ed0537b2a975dc3e49c0be4671be0b134f00bcc47d1014360db10535162d12261ff1584ec96aac36976937fde55a8fdd3447b8a13105a2e2a78ba51c6ee4261f613b1c52d16dd17549ee6ab314f75d796478da5e4cbb8ed469ab320c03e724eb244d1ebab9c219c4c5f0908df5161738349e898ff4e01426e3c8d2c02f946909b2a21118d8a38bee8d4952cc1ab3a3ce1f329c1a988094a3e0a71d1893d3e909513f251dd19d270d8d5ee22f44ccc3f74d08fde5cb6d0573e4d806e64f149d9c47eebb896365987c3395ec24b4426a49e5e4c8f279192c1a018fbf27a70fb0b986d3109c424677c8bf37cf))
(pk 8 18 0x1a4029186a3fdb8fce2d34ba3793c4fe82965ada5bdf1fc983602cb9bdf289fa7c31689be4c3fa5d050159b2e9be4fb4c6bc6628ddcd9fce7ef19c6e0a730fd3ce7a7a239c378281478d7c899fadd1e72f1726cb326538967e64028fe2743e9f06e2b015a65c944f15b9b587f042c0fe363926d144c96d35cb2e9bc898d84e1997250ffeadd9b4a92e4f908023fb4b5831d3601b58c51f87f25858158116ff89e03f43392bb6e7bccba89a69ce7a5c4a5582dde661bd3c4ffa67029ac2d510162727))))))))
(br 120
(br 99
(pk 4 12 0x86bd81903d95fb8e1ba268d66c7add23)
(br 139
(pk 8 25 0x17e7f949ba53ef09d4368e7703110ff8693002bff4ec73b6ebdf1e716b6108949552e8f46238300b5d3cd7a72f4432fd9e6b9da4a6221478ef4f49881ff8100b3c81b3fc0c361ba4367f0ff54a40c40b6ea544f61836aa70d47364cf1e82f7512a7e139d549c9e1f6c84e552989b7e478d5b2be087ef24ee2d74c818be8e260d8b7462cae61de9b5c6cd4d234b4c51a4ab3689b86835e84edf0273ab4e07c7)
(pk 9 34 0xe6bf867ef54d70c35bde6be1f818390273fa2b3b0fd3a46eb2f53e4fbf0cb3c10f08044e712fd966f831749016179fbc04ce6f8acb289a4f93c171e7baa88184e1505c10d965ff7d388f235659ba715910326abe550864f37d84e267b58fd2c40fdea4b72dc6f8e0e32ce2e924f0b303a77b31df028e36197ece32cb23f496576152de5fde5fc4d0cf90328ecbb7015262137d949f1153a5c2a3f2c8d8ec2c08c626c0dcc3e4fe2eca22e645602bec2930a9c4df4b2dd03d60869d491eab4c1ff4f4370d2cce89a9a976b66c04642fa5b8b8edd33c9508613a175c818e76ea6989aa26711109cc370dae596b478819c5ccd4c9e8bf7d0eef791750c66dd5f0315396f4c44edc329e3c5f1b9c43f525feb2794d9e206be272a8ffa7592f46acb71d87645929e98cdcc7a679545f4b71c5fe182c4b5306732aa3)))
(br 111
(br 109
(br 78
(pk 9 22 0x1d5086be37eb6ca9ca7e1b9d4f5f557c1b10c4e59b1080436de2fc0dc335a3527db9e9bbde29a75aa298198b7465020199ca519b8e3d35099fd5ac7c46e7a629b9789be554ddcea66702754cef2d6e1fbc9b928ab13365dfcf8a789b744e42d6ca6e779bd437bd78b8627c8fc98e03ef2907e1c9e98835ba335370dcef2d6555389f134e9e4dd2353bc886898975ca6b64a752252d570de52c70df11129a76ea36d85d51e8ce338d9de219bcec04d96c540c7aeabec718f48843296bd335c96021b3307ccfcffe3786b523d760ba263ed0894665573a6277d3770d966b6c91ad6218219137666ca74d78983f3107f9cea87cce043bd3bba6b40cecaa0193e1b3bcff212366e44dc602087f74c965e2d6332a93acb0ef670f99632cefd60fe13ffde9b9376b6589d399)
(br 72
(pk 8 25 0x2ce1bbe40daea73bc26bb0c6e97cd9bd9e502fd47650dba9b2aa9d03ff1ff85b466daf854800aaa6c219b305a0605f96b3d0a173fed91dbaa6a270309d84def66f539755ea4e8c9dbec9b016b227e54353351feeaeb8272b0aef12f8567a5aa81a86dd192a8e78144f5a334267f4d8d42abfd2eefafe0d92e06d0bc84318a2aa933e393425535cd688270efecc97fb1426d7aec8cf87aa452d3b866b978c0d5616f519d47043e719dbd1a5587)
(pk 9 25 0xc896ce93a6e3389664fd7f611e937d60870ef273f3a3e1bcd5a9bc6559eb3fbec71c68710df690d370c843224c5489be6c4fe360f7fc466444a4941effa1df60868e860c9eb2c469d53d0dd11946295286309e810b09efb67f03178d432213ad99d9ae96796bf787ebf8d9af1a1dce1942790b2361c8e06df14802a5be1b46965e319c2cbef7fa9c37bcff10d130eec8ee7117d9197de5ad57ecc432628f5c4e48de786c02a2e7796b2249dbe11514b3df1332c0871bb206a4e9f07f45172810fded69bb23a86d918e659ef4b136ca65b96d950e8945186d8666efe2544d97f5dcecd9af84b54d7d646647644fcfa99b17c21ebc388b6578b86718d5e371c51238ba55312330d0e6fb42f2ea846265f043110d98144ccbcda93749891d597c2c08664365e2ecaa1b323a64a571df6078886ce0870e11465aa1aa908f0ca3ce2fb86163b11e1f303a68a73509dce37a9558fcaa2f27a1de5df)))
(br 103
(br 140
(pk 7 29 0x9c852449dc675482b8fab77d72794b4d0db8f0324feccc3f210ad510398f0c49069f84ef191929274e9e5bc81bb2068f10cd0bfdae6b9fc68d74f50dba5f379d84377d4dce19de75c4a9b1e498a7b9cec21c0c9b32d2a38264266f7d93a0b9c7f4da333d386f210d4c06dcd42a68d767366b773cef2b0fced957397c9578d4309cd72fa373e4c4b49a99c54d71e1c6bfd1f9199)
(br 104
(pk 8 25 0x21c68adb24efbc51cf788794e2bd2943dea18871e3fc2ed0d30739fc6589ce2f1a9abd6f9313d043b73be24e13bb62e2b10d4e22eaac8e659c5a177d9424ecd96285fdfae65a6af4286de4c6c8865aaa6a709de34f86cd385af1adc3eb67fe712f1499274f0e7fa6d7a426842d08613f39fe6650da15b809ddf937398633537e9be211ea07c31f4de65e1127bc4fd4d29d3ebd159909b1687ca1b8d4d78c2730d316c93e81f9)
(br 86
(pk 8 23 0x1f69311e10c3e5f67498ce272115750aa7f13f4e028bb88605c43ff4d11a8ce87c435b319b64275baf7de1b307d85d8af275254ea9fc13a7dba3f5e8ac8d2664f79ef10d31491986cfed4e2ddef4c5859ffd265b30862b4923324bd4fedf19d4edf53404db2217d0fcc13550147a3eb3e1ff24e5c491b3850fffcc81dd3a9e47de9ef65a2169add6c8851e9b13ce77ea311b364f195e959f61f8634924d9b9dc24da9a0fc9b74275ea1d4fce18b85d847e4dbd984378def0da9ffdf643c987709c0500bcf4c4f1053bece0249d034f0d8fdbab7086f789f261e8ee02857a4a4e0d2769a7da7feb2f9)
(pk 8 34 0x10c33c0c7ec2bd47b50afed0c0dcf086f78e4a6ff94da20869d0a1d97aa4d9fca6b9ecda2e9bbc636498abff1a49a7c19f36ed8da358b909979ca719468e78d8fcb362e21659378c934d88b99472957393e02bbe336086e1fbd48e98b29663f67f128dbed376cbc626f9b7d91909c58b93ee726c05e7c46178ff919be4abde4ea6e363927de33880ac5edc13b3c4727a206073037d2f7dfe40f50d34ca4266edc3f4ea3a367be35d5e4d8671773bd40532a7f3b87a32b171cc9885cf93e81bd56ecee71a60d91af141421954e33bc3e6f5393d1af78fd9dc2181b293ea6f92dc8cec561f2f9df29b0e3d191f93666d3ec3))))
(br 136
(br 97
(pk 8 27 0x6c26fc858127c7e2f67347230ba1621eb016ef84fef00c919b676b275bc1b331e42d863bf130f85d02928e9c57730feb6429a6ff21672f59df43a262f0fb3633818d1c2d69ddbabc58ba9a1b12a4e350238859f606877548c219e47d4c465644d679f5ca793eb1740c3922e598956e2b78c0a9acbac05275ef1b35d177d98e2d642177cb2ec9ae263be66015e57e8c0236a4ca8189b2ba27ab5a26028bb4d06f367a91a7)
(pk 9 32 0x4f2236060d90c3b86f88bede9858050f9443dbfa82194ae8ec5eddff11d13975ba562efd8ce178ac2f2385e087034d035fc84f33725fc64b0b3177fae80a43e51a42cac77f74304e2fe2740d84057fbba22dc864877c95768c21531dc51ff2e835e442fb06fd47c61a069887df61dc95259d58dfa11817d9e606665f93a6711f9110f96e979b04a234b1fc0dea40d4ddf02d7438bbef55dcac3fac0d94d4db821ddd1a1dc9566df609e8d38ce46a243a3abba48fd869df43bbedadcb26c9662eba81a7c0208602161b38bec73768a35ecc561f53d34a677e2640c7f90af54936672580acda86a20bb75ac66f2d0bec3bbea9bb217885c9b7aa5c057608bb6cb364e8d1e061646f54b80be476ef1274bbf0cebf0bd0dc3097032ed31e48d0f0302ef674d1b10507fe3e4cc19d740a3a1b2b2fe0b18a255dcb33bd26b74ceb70152ef526f580526ce315bbe40c77fcc4c1b44c71ae92d0e8ebfc5d42655eca9dfa71ce90310c4aa6d843f950ef544dc319a3a619dfa3ef0b776138cc56c216b23b58b77653a58ee34437f827fa5fa30ce364dbea48cd4ee7a246c4cdd53ae96ea5df05a9a7193))
(br 139
(br 152
(pk 6 20 0x9202e750aa1a4edd6f3d1f49c1aa70daf16b27914ce8f7ae91b580a629392a4fca8a765050372a35cfa06d709c9d)
(br 100
(pk 8 23 0x1b1f7554d09cbe9ba3c8bec850b7dda34cb26087ae0879fc01c621ad75050fdbd851ecfe6d76656f8957b030bf03c8e17d74369305fa88186c434980ab3364bed94992d9f656b6b955d5684270292c28f4dd7a1681b6540a9aca16a4947f5364becb73603e391747f9b8196a8084e476dc81eb0d1c6c4574be90c8ba34276bec9b299d8f2df083737fa6b2545dd9095be2773bcd7138ef85af4753b814938c4eff536027b781a3)
(pk 9 29 0x9b85b2a06819d814953aeeabda46cc9b010dbe50b2b5d18948889cb324b093698af46aa70f8cb481d0c6a276523d490816989f8214985adc138869bee8a40216ef82740da11f8ee4f84a85948178bae8c362e521f49a48169bd0d4fea00c9df7c21b487d4eede470dd10c13c9b2381fb1d84353b7427126ba3509c7ea185befc623c2c218b4a1a3e9a2078518a3c8bbecc327daeca3b539b26e27db955182199b81a49c417297da35ae4fa4c9b11f03bd534818ffd0fc447a9ead2babc49d521e8581148167fae3b616a4e76054d15e27710a6e1ffaa727c3514338f8c020b6bb3fbe90ae84e361df6f0d9b324c024b1e465e8db6eca76c5c3e00c6d9d99d94129eb368c1ea286c8cde16dd42ae84e7d4f80b05d1466ca93966255ea3e9a02f4d3f0a13ba7035f1afe81884ed732d4947bed4d684ef53d9)))
(br 99
(pk 0 0 0x0)
(br 97
(br 107
(pk 7 18 0x1d8ef8176462f207f4024e8f8558193744f57d19234f821e470f502c32b43a9249df670efecbbccd99bd9248ca1d4821f8c5da68a4fc78d77de1f87caafa67439193f031b04e10d4d7af19361dd1a76396ebb262f46c1b93a1994ca3e33365d8367e6cd351a0fb2a8646e745633a7c66339b6b1dc0f629033ef8c8c7ed8abfc4c6f06c4311c0c2b8729a5e930b)
(pk 9 23 0xbc72a06f89deea8bd136bbd40fd3324e85a1992020108633fc380892ba563f52206469a3d1e310c7e59654687f4410cf4e3260fc433206d6e39f533febbb0883beec6cde0dfa8f44344c9dc1f0c93ba85540d80a75a4568c13bb150a7168e01523791469645d81806b3aec7a27727caa2bfa1596ef1810e8b78ef812f1818fc93c9bd54d76d76470b19937538fd7a0ba9ad97bce38ba0123fbae6bdb8433e87cc8d70c90bb4e8efd433a7716faf4e6cc0867dfd2133610c2d428fcc88d75ea0436b9940dea8ce80bb228637ef1d83ff49f192951e10deafba6af4720e69871a62f7d4c53726c8ced53ec0c81815e9c575442eb7a4d35ae534fc2c4fb363f46b1733639006baa68a20b1e8e4df4c8ce2d7936706a0f7c4aa50aba98a6e674696e161fc87771ea2b2aae8628581671086428d11e6df40a9a3d4093f943f49e261a9c75c02222ea96bec9f401996b8030b0bbf47d4e763f81eb))
(br 90
(pk 8 22 0x19c1df6a1ca369743be9436776114f1df10d9b304dba3608696c5c39535af4e32d54663fcab4c44dd32d309cca7e5377c87ff234ddd83e3f339906c961f2ae6ca1868cc08de65c90c9df236badced2eddd60727eb7535e331765df94fc3386ca56196f14674dabd10caa8db534dc3932d4312c9d6b966ef88995bf8cc8c3fbfa2317d73be5d00995f91b4deafb1308a9996d6922b0b)
(br 66
(pk 8 23 0x3b2841b60b7db5d1a223df0faf53710c028174b4b8091eb02e2252d7754d980536014771ebd115b3dd026d12a4e4f1c6aa4504332a3b81b3e3640d9dad1a02b2a5c2747cce872a84ed693a6c7180a1b4b99043655ba596e818588191d71c6657d6274c0db281043d72b14e53ac0bdd478ae9a50c71ade9810e33a173684ba7031d97beb54438faa8ce2d35e4edd14e33aea94e06655532a032270f4e66d6e89a9d431dc0ca4aa2a910966e659144b28f96f1043bd19d1)
(pk 9 29 0xd707ca186e8bd5fe1a9b3a718e6b821d3a582c3552231478866523ba329581306d91ca56a8d77d10d3a6b276491e08bab4464a4397ad389c978b7b23809996ff12af5c632b5d278f3368189c8f7dac4a1f10d7a22170cd1add28b5912a722535cac4e5febde190302f9b2749605e4ef677e2796cc08bd2e478e5949e4ead99f765afbafb291116eff6e97ba50e4cfa5ca5af4c4bd3872fd6ea6ce0bdf46e6eedc31da9990bccc6e807f7db3acf55511d659a4673157a1700644d2aa5fa9fa8364ea064b66d7b430a1087f46ece9a33f372fc9d6bbd77466e1903651995585aedd3bd63e40cce32779968db2fd031ae21ee97ece8db4dc10dde65bb1988b862d0376ed978c1b8c44a01d630f28ceef89b592b0c855fa3ed78996e43a96ea36cd681b76991d4e94d9ccb1e40f5c338dcdcd7bd0eccf6ebd55e317a681b5ffccd867652e59b176b9492f8614fa93a1f89836ff2944c9d05deb4da75d)))))))))
(br 117
(br 124
(pk 8 27 0x399154d09cfde3a6a9ffc8a2f8537d9b2786fa9c6e062af62c7839590727a5399b8ee189f55a3d257a532f2c7274a39ce9a4fbf2f14793d74a710bef4f9ce6853b2266c7a0dc0cba4f112cfd29f59fe9340d4a0c92a25337dcc7beab61ae0677cbaec8a02fa2f1e8cd9b499be8370d7a8f7382e1639e50f84306ffe25228f537206ca965e327dcf9143b89d3d13adf1c84ac0e9a658d2f73678d1aea8435d0d48aff19b863d5e8b63ea423aba9d0fbaa76850ddf9b150bf428e01470c6c05e626c1be551e489bff29610149c5d4dcdf1f2144e6193a60dfe60d4f9c3852068a2528f566b3d137f7dc5fb5a3a977a90345a65377ce31ebea9a8366d260240eac2c4f9cc7c53e70a0bbebfdc3226481afdf432a74fa4dc314eb0593c9376e74b)
(br 109
(pk 7 23 0xd62d55f8f8f7dc1b8d949c64eb99031386fd398b361aaead8a5202bf9369f148b4c86aaa1a846cd545cde37db48a4390db0b4a86292772a8a29dd38abc31d8a7e7ea5e51194b38e299227fc6763b2f25936f770d43a686a194b755ea255150cef8b3e32a8bd7ef7f78453c4f190b)
(pk 9 26 0x1179eac394b97bf4ef53b05bebdd061dd3a74049e0d3dee75519a494e53a2837033b38bfc4af18ec8f24c6fb93a7190336287281c977cb76c525308efc2a07ff565587193757fe52aa83ea7592141fa722e7e629228cb9eb1be47b9a5c9b76c05eafa0b2cbdde310cbc2746e8f04378caa42c9d59030e69a4f28677c2c555d09ff185ca493e38befc1f8d6f4df0fb654d23c4f93c7f5794ba49975aefc5ffbc5d47843e60193ed60b818df5213f1eb7298373a590311f0353594ef32d206f9e110a653a30f8d55c727f0cbf13bcc9f5d44faab8ee73d07dac054b936ca719cffcbf6eccfba1a3c330a26ebab21389b014df38c394bb17058644576345d4f1da3cbc050f17ff2a348d97654d29e0dceabb51468552e5e1ab62c4c76e62182af8c5df453286acaba3906c5e4581d38648d0a99f22ef19bec5e9d27350a783fac0ad3b177bd0c77c4e62ecb6e0b93015819906dee651fe68f39a6cc78bbe02a5c521c9851a04e9c9e0dc2eac27e4cf481f3d3)))
(br 90
(pk 8 36 0x3df0ae7b912a4e1b38baa10c4fef6671a6e1477f9db8772eaa6e9510b58ac3e44392a9fefad62b3b0f9551338872eaa15740210e8653b9a99db59543950d218851338ee8b67ef479c6939d99caa8cb973a87e31cf1a7139aec19ef19138dd113558df7a15e35c9c57c7fd3f3c5f4b8ceb9ce0afe60201a4e2b3b6b221946118307227026859a54cbc636a197221865c4f7556b9eaca882ca5e5564b)
(br 72
(pk 8 34 0x29f9c8a5aa90dead96e9553750dc30d59f29685e3653878ba0615d94866f9c622a23d46b5cbf53b746b9b1e340cb2970ab0b36d7d9647ba8b67af564c49e8c5d018dfa8aad4f43ff11333271cf1370c4e193754353ff88640c10cf5b2cf29d2c8185a9ab6615387cedbafb44c04e2fa525d40dcd7ed693b6427e799b539c33b1a8d9bd565e54d50df6bd71cffa64dfea3c59856b176fc6414ae1a8659086cdada1ffc963573daebd47baa13a8bebef6416939c556beb7)
(br 116
(br 97
(pk 5 16 0xbc791914e29bbfc7a2191bc35e86ca3d543910dc3e623d771c40fde5b0db5e9bd46edd)
(br 136
(pk 4 8 0x7bce3ea42fbdf405036b235d)
(br 124
(pk 8 31 0xc8e28f8bc56d671275fe46bd6c8dc5b6f85eec06fce77cc8862546ca607f9c10daddf6101179ee8c566453996729f47299fe7f93a8f087b169ca65e653f2294d6619f667f85c77f64c5037f599f17bc610d6dce64a7ff15dfc3756c7a6af1dfff339c51e65dae8e7d9179178ca567f71dbacdbaa13b869b89fbd462651dc10dd837f662bce2642bf3b864276ea3045742715ebd1c9cfea174c8afa70cc7921b7f994ce72e93e65a84cef5233b44d8308f999c390ddb21f4182e2b3bfa1c57af3f8d068f0be9c238bb5beaf4df2385)
(pk 8 27 0x858d40cdd29e99fe0dd8bfbc2b5a264791594eff53176b21606898dd85535ea3c21f0cc94d133be395d143a60455d73879b389fe20667a2665fe4eb589d02207979b65c329fde7faa94eed431b9c30ab4d03234e7fe973b1d4d064d818f0f65ae7b811dfe720fd5c72341cec809d88653eb3d6263fd4ca5d940d066775478c722199be771c10f5cdd62e7a13f9543deac4c4ea28cea6e72f3200b8dd3ff810c6f030f40a26087ef2066d732747a89809d97911542245b2aa6f275247ac26713ffbbd994a1c98bd33ffd4dd9894dd9a1022ac4dc7a1aead8bbf44c774e7c73884339f0c10d3e762b47a323c7f8869b8f56c93132a9c5be39dbe27))))
(br 124
(br 107
(br 104
(pk 5 18 0x3fc8cc33bfe355a3ca404f1fd0eeca1ca7cbdcfe19a29382c273b53)
(br 60
(pk 8 24 0x35b9c0deafa4768640fc67556cdb213bd4a5d83df329d034276af17f5181c9ca7c7249dbfd33a3f3fdcdce13b5c0c81dfca6bffe9943917b644af277dd5e06872ed7ffb0c30dec5f5853c68d9ea6a3d4371de30d84e4639664b66f0dafaad840456a2e70f957cc47f477fc8535394efaf7d4ff516a166ca394834b68d558f44a732b7a8bc1ef3f37f4f9f53c65450d759b4696c1723eaa9a13a4e09ef40c4bde38b7cf0304e1f535c74293665a4f03175485e729b845e462b4a94d1e10d0a891cea7253c5c6a3d5b311a54853f03171e311184ab04d744fa68ba7a42f389eb35ef8c0dc0d276b2cccb584ba3f26db2bbfd0b)
(pk 9 32 0xd62f7b8acb66466dd7366c072528bae9a9ef4329c784373be96e29162afa861eee87d56f21b4f8a3d3bd03945d86897f3befa3ff5196079fcb70bf99818654c4581b98fddf08671aec62298a75872651f8b9ba8c01a48bce30142d61069bbcc77d14561f19f290289a5c27ffc6c662754d9c4ff9f19baca59839f194b5bedd97562e3f6133f9dc655ac6b4c1b659858cfcdc27428e6d6c2156847e7fa3f72fff5c70951cbd46de31f7cc0c4ede46fd6c210d1e46676842c7fe55278d759ba68c5c29a542dcfa49bb7896fe230ccd75c755a8bd56cc5d6b6130d035599e62f4dda4e856527d3c1b7f97a161f33bc93cecf1d313e2c71cf9134e80a31574fc72e3a3dcef53c61613b3b86d450aef94d1dff197c568c819e34f84e7a40ca6a98e43344ff76e713fea40d18bbc72784f9477)))
(pk 8 25 0x17f81ae8accea699174ce934ee58cda45d4e877cce10d457f32d26d850373fff0c19ae94d9e86190f87ea193a52a261afec34e4dbb7a85d11b6a75d0f53a39339d8ecee1263a4f8f5754b8e4b32e1bd5cfac2ea874f9b3d61c21e9c0c2c33560099f58cee3a1f9b36333b461953baae39147a5f70d0627e8667275aca76b70d4aac6a8708a309c8770d1a4ebdcbeffa692f29ea670b59b40d44ec9f43b8e0b4f29a0f4479d56718d4e71abfe0677c3d87e64f29b4e40d3ed70a6c97d954d6b22919be2f9e931e74dd44a71365e9525b86f505b36cf))
(pk 8 23 0x77d5b08ab61463f1a8bc9703d75329e4735c430dfe6ed7e2fa87e42acff28d5032fc28abd74f20679022f15a887dba10cbfcf35c6fa2bc6bad38a795ae4d89f9b1aec9ae510ce52a87ecb4e794f1de6394e6a73c09efb34d5fc1bc0c7b1a77c22bf70c9d5b34dd4d2586cbf4a8f57c8d1f7c5ce7793a6750c1bf2b667902bf10ccfedd5f93f98bc93ca78be8d5b3cd9ba6bf0d7fef13f3114b865f31740c6a8d255baf1a6e02a5e99e34fd90721aa07b2a1821b86bf06270d5481c6a6e0dcc481e2e33f77317d7206df362f3bee140253cf5d)))))))))))
(br 166
(br 106
(br 120
(br 104
(br 172
(pk 8 24 0x17a9f529447a4fbec79df3294ba0e5f8ed4be89dcdf33eb17facbd1d3e8899e4780c0580d575f13ea42f5b20a8f7624733b47de26685693981a9f19f59f7e3ce784668e8f4f7d2479db4817d631bce67ee753c1f8cf2b5915a52e67617d0923d3cbdf50ae612ed93d1ae7466cd962be675f94d9e2726471fae8071bf0383d6f8f32d139d338cebe37e9ecbb7b18d1e76c256774aae118b18d2e90f589f5112a4d616b6735ecb391ddb8428f02e7e35191c853e678bca3163397e3b4c854f19e8be7a7)
(br 182
(pk 8 23 0x7655c9e2fe9eeded1e3cbde1035843cbfe77289ed4a49459cf2cee04bfa8998f8b8c5f6ca9bc97a4e17bd89ecf7e4741abf9dc14a23e3b9709eee1c2eabd43b9cf65f7df4b8be9dfc8a294eca7767733ba098df6719e4de6014922944bc3ed2c23b9733eb0de53516b7b5299b2ea914c9a73351edaeb6cb601ab544c71d14e124c5a1ce6938139673bf991d74a2e339cce8d51d49a77b4889be3d3e39c2ba97e26345dfd776bd6d96ce2d1d569c62b8c56bd103168ecc9a47e91e6ee257df209957ba522bdc3e3b36f1bec4bf2f63cc6ba739739999ce04760dd637a884bad48f724d538f55cdfccb67392026d222529f3f)
(br 202
(pk 7 16 0xde30b78ae3d8afb28ba61f19a9cba8d33b97531538fcceec68f105bf18f58f4df8d24fae1fa2ddaa755bfce5bd6ebc125285b125f498f3da5cbd33ca52363e9c8b2318f1fad99750e1f3d8080ca73794a686983f9c0958e67a63d8e356ebf4928eab87d8405ce0194a83a1c2cd66bd74162ba9)
(br 222
(pk 8 20 0x22e793d9f686a3b3a0287612ff366772f2899be2e702e7b20f9ceaf93cc7e8e1f8cf1ef2cdadc3c7b7380cbfb4b9c8be751e5ba70450fc8e02a4934d2ad828cd27511e83f845e16e3c6ae2a4e2445496119d0d4448bdf584b7a719b65af4949c633d36a8ae677229135e2c52e9be93515c6790241405856ddfcbf8df17ec9af44a326a4e71905cd945869c5743a79094e33a3f4b39015f83fd796d9ca48094ee7dfbf9a4931e52bbcbf9a87b6e07c333f12160fbd86a0e3056cbe23f58ece778b1cbd7e874f8d)
(br 232
(pk 9 22 0x5fd274791e0debf991fa507286cdad9bca1d6943cee1ac625fa3daf77845ceff7cbf3da0dce4f94a8f22a0ece41c36673bdcd7f34ebeee3b095f8ae8f6b94a9e985e83a78c37152e4f2c7569ec8a93a3d4fb5467923b27a98084b98dfacd7a93bc5ff374e87829af49de4c6ab96cd7e141943923d962c31e1ca1dae3674c938f5074196cccbf53b720e2f419869c247ae676d8c5dbf1bd6c692778f49415de4705ef71e83b5afc24f64f58e93907735dcdf8483986a73b670bd2405cd849ea799d016b1d578368383d06e727aee2af61fd29a7c6186d9520faf6d9a39a89f61828ba28e6928e93e18290561837071a7f58e610b2ee82a78372e34a09963a0b5a414d6fe2c749d5d9ad98ae33bafb9d1ee5aee3522a9bd8b1d6e9f262cee161eeb48bdaa67727da7f20e9f2694e37bb010976c1bbf278ba33671feedae716b33aff6d866d72e22e5d19b5f5e7fb22c709016ca4b9a9c826d7b589e83b984962d9dfb05114bceecce3ca8b1ccc7653be29e73ebdac82b79dbfa7e34c14927ecaa0eb738d3e198248af74925d04dd88ade5b3d20a6f0b8d)
(pk 9 27 0x3b1981f791984b9a9c6d1e3bbf6bd1beee28093c792f6b7d53b0c6f7bb08cdf7ef1cee0b33baf19772d7722a88d419c1d85277d30cfb053390546d110551cdb06264730f48c2368d4f8e75cdbed3f90756cce91e87d791e9727c82d155cc3bf9af20b7f4f089463d21a1cdaa3393f5c9f513d81891728e334baee58afae2b5889866546fd98bf87b75fca29f2684fc1482d0c9c8333df540c5a49e838a385cb64fae9068d2937cae23f23aea29e4741afca61c6ccba41edc0c4a6249f116bc5dbf91eb6647c256cb93fb54bf672832d8ed573774ca34e710842bf6aa9349077b5286667459ef9cf66673dab1e7b344d0499d5d9f6a93f97e6a28afe6d5967441f4a28ce61c9c2115d7f4f94427f98393e1b38a246aa7186de3de7f78c17ae1a6db67278c5714161b49cd8ebf9ecd166751a21f4b23947672bf73ae65f93caeb6627bd93e355d2890f071122bd99865345cbab705adb6f9af53279154e53b9d15fc9f39cba24c3ace75327d7e5f7b2fe00e248b5b0513cbd528171e4c75ed733f82c8bb9d7c67ce4bf7d41a9ce2ec43b49de5426fab585f176f62fad81ea4f297092244d142a24fb088bdaa56b9cd0a97d98576fd33fd958e3d))))))
(br 164
(br 141
(pk 8 30 0x3de2776477703b495391ef8fd9ca0c66a44aba9473bd7a3b1d4a19409d3f71dee97ed28c8ef629bdfbc4aca7f85c7e6947c29d651c7a33c207ec8e2aff5bfc66350f9defb05b2b5e716123925bc787fa976719de31c16bd7bb0a3d7528e92256d0cd3ca6042d05a0b6b18ed702d9463b5d063d2322999df3017cd6c5f5fb39a57f368d3956b36915d8cc7778a3d1ae2a4ef71a9afe667a7)
(br 153
(pk 7 20 0x257b97fd6d711090130df4fe452cca714f7f45b5c04275f7555c3d55cda0293a4297bb4ebccde575318c74e12d61769df1a77f45b5cd5e2ba0e4555f36c35d331bc9afe71685ad2497f334f0b3d793c33ad24a94294e429792f88ae8a72a6e72136942a2cd3f16baaf947c47bdff5e52fecad6d7a6d2124f7b)
(pk 9 37 0x11e1e3ce762d29a3f09deba84bd57885a1ed6914a549aab8af0ef091484cb1d7f7aaaff1e60f7fe4258ee77abde660f1f894f8ec9b46d9442f3859f14f0ccec894dccc66776cecc3f1b46c17070cc73e10b5ba13cc9e598b6f3073b6c67abd98e0b4e62446f434bcebf079155749d7899c44163330b77c811d927c8f8b6baaae855e2fbee77f8065f1f9ec4b4ccced97bcda0b49010fe905afbe23f20198c76dac273f33fdecf3789a6f50a921ff708ac2452404f62a176d1c163f236c9b5954a9cdd5f8f576a43fe71ef28f571ddb6bbda496d7e034c13167b9df3001a9d22a1766d5b9a4cc38d36cc58f75a02535b14e59477246d5305d4338b7404cf2db6466a571cdd65e70c7e6d79167b3dc66e6eab9d572299e7795afbf5f1ed1a07bbc23dc3fd1ced7c96b0858a4be6eadf5c441619eec48e676ca11da442beb68c0796c2416b7ea87c1719af13b737bd8ca669536b84bcee58a7231d7c3aa35c55b94d8c0f774e016176ced9999d570964a34e729d9375efaf2b42c5bca5e201dd08bdacc678cfeda4b746659a9cffceb)))
(br 174
(br 185
(pk 8 26 0x3585a01bb7ba8513facd266e71937aea8f1f99c54ee6f0b4d297c9f12da3be5975f2368ef5a0c2d00d0aaba30bfd7eb191f8351e832d99cee48d79781614387c7912978cb091a4b8a3f5987666a1966bf7df55cf66799d7a8500c1a1f4941a1c1fd795e1a84676429347e255bb97d2aae0d0f3c9ec64465aa2f3399e32bf122381fb3c8c4af55773a499c65ac4b44b449ae8dcefb1933af88fc97f1e08b3e2c5299f751666d7b3c816107ffd0e16ddfbb0dafe6b637388be455eb316467f75ecbfdd4bae7f1e74928c97d324fd)
(br 155
(pk 9 27 0x11dad2cc12b78cd570b40f15d22e1dc3722b72afd25b23f8a47dfccaa3cba251a9bc1fad512cf5e46c58e2917b618fdbd6d9c4376b19aae5d1f86b7f3da2c4ad211cb7db06ab6c390fe7889c976995c5211d6db471987715c4e57746bb7cb2b417067452ad4515769078a3e9a33e9bbaf6d731ded2ce104c2bc5aff28eab91842cf2dbe2c3167db731edb4d37f45819d1f99c8aec5d095cb1bac51615ee39dacc53934837e3a3191e3c4b6ea3305ab63541ca78b3b27096d34f8ecf889749187c65ba3334ff433496646f669237341319dcda49f77877bb7d19119def6da3684b74befbe9b5c5599d2b975abaafede6b9f8d83e65c77398df4fe09a93adb2af02f1e460f96eea7c5473de9198b62d7df7d167771f857eb23a7b45847186a493a8916b187571991836d2b630d4734db69e2e28fc572cc348f3aa1a6bfe8a7a6ee294f3bbfe2f999075bed8e2a5a1ac9d755fc1aa27b08eb6c7ede2ffaf6d0ae06f5fffccc7)
(pk 8 27 0xbb87e27c6eb4da397ce1286cdace73a4f150700eb1991df28cd78fc66925b6b5fa070d98e2f35c04b60d179b43e01f3a415eb33ce919a28377f00d02830f89dc8c036112aae924febcc6bf9f48da758ccb67b08e6d520086c3e65e69807e8b7c9b7aab7129f5bd06ff4397c03358f8c7a3b9dcb1142ec2332d8f65ea6bf91064c75372dcdae0f156afe6d1789688362900d331e91fb0adb7150e691f1871a5fd0fac0f12bc0db3a33d878ce3997e2ccbcf7fe25a4ee8a9277b961f438aed75b8d8470843c676f46bb)))
(br 94
(br 47
(pk 9 30 0xbff9d20f00ebdcadd369e60e599e4fc10e945a0a8e8fd31469679537aae07a29ad9c4f76379a80f5ba72f985db377497c6a6d7b1dff80beb3d97c7e599b4037aff65527fb9c6c1b29333cb98ccce521b923da0ac23e18ef7122dfcb5e92f739cf60fca67c12ea913294d25cfcba51f964397ba29cc24a4043e3f490e4b31d262be8b087c66b9af9634da9f1844733d0aca5b19b2a3505cda8f49292fbfc2c2fa17998c05ac3e3bd735c3ccaa4e7ce12492f87d1eff69610b327a825b524bfa0fee3bd1458f5a7153c4fb9e51ee347b11ccaf731b9c654ee65b490f7c56d1dd683405661ed4b5d5a49352788809df91ef58cc637929aae85497971d1a637bbd9275f482252f632a7097335e4824ce3a4294bc834f2b6d6a71931a999e3913d071edceb365684e23d88e8d8b2f)
(br 61
(pk 8 25 0x5d3df0bef6f3fe79cd94abd187966d5307b1824c6f183c8dba6d68749e63c173b3285ffe656f0947a4d02f7a29b799298a5f2633da1d1e3f5e97a2463d79c747c509f1d13c8e891dcece5e56b6550e479faf4bded518cf79b3ca30f13fcdee591bed052cc1f5c7df8d189d567ca53b478cdb9949e12dd08e7f97fc8f81e7d451ecbc04a659f943b09aed26417a5a32319fa142f7b2343b0bb7fb080be9143b39685cc21852c9c516f1a3c038db7a10b18447dcb19f50f7c5193b399f8cda584df38e1e3780e8db0fa1f28d8578cb2a98883c125e11d392236d1bf08fa67fd0bee0b7ccca0ec2bd33da48d0e4f47864483fac0d6ba661630b)
(pk 9 25 0x1ce114cb09185bc93d31469e5d8ed6cf3c7179e488f3eee66798dc5a7027754e6796c1746b8ffe1b775ed1e228f67bfdf318c66a36c861f0d7c9d9139cc7cc90d95e36848b884e6599a9dfae486355b16cf6766bb1846b6ef5bb9f1c3db8ef5212c8774c4f3948a6d6716c4717c9399faf2e991edce6785cfa127febc2c20e6ad6bd0db04ebcf63df3541b423aa6a934899ca2e6bc2e19ad909eecf984c8da160d44ed75ec626b9188a31f185e6d2f99f617f9bb3343ee3df19487311db5c38420b88ea7360b7e5ce8775ba2f360b27b999cce57c8be7439cca51a1465cd9ea6a5984773a77a34b2e399d0af68f1fc90d42f6d1b75ea7523b999c646dc2611dc765d44bc96dce2ee9598d8a67fae5bfc1e90cef46694f876f70e3bc262ccad68f6b1cd2163998c0c5db797f966c3c537cecce27c3da4e66601d0e1f1fe5428d88342834dac202679904a903d8c090f1a910cb9ff88f295cd97aa7346d746bfccf02d7fc9cca4bcf325c41ac5bec35523f6b43b0a48f64fb296cad53e42784a1c894b391fff8a43c4e41611d710d3)))
(br 194
(br 54
(pk 8 26 0x295fa9de44ee6f09734b42bd25cc379790bd99cd95dcd9e667d2b9655d09a0a34c3d68e729199bdaf2f8b1df7512d5d4c87720ed2a76d0099cf693a0ed38419f65d9c4a464c6c26c910ee6d73b5e90fe96e5bb68da8bd7884f9625b070dd5a53e12fe1cf62ecd3e0cf322af5f17949afa83b4858ea9b4ce52b9df1735d518a43fa1dcef0943a33e2ad39c0707ba536aee82bfc2f024687199e70a499c87d2761fca5fc6d198c9787c969eff42f290f9f14b465da0a938ba94efa4f70be2e4d0c66a8c3384bab9b0e53bccb0eb3)
(br 44
(pk 8 22 0x9f29f10ff997f655cb3d80fb85a12d1ced665ff29172f5d1df8c2f1752ccbd073d9b442bb6e166e3f423af0cc782be55fc3e2541da54f846715ecae672d6ecab36cae935070ae12f37f47b08baf618a425bf8d3e129e3e67b10b5f0e651285bd986442f3c2614f81f94f66f65eadcbcf19f82c5707749a273e8c86566c22f89a736569116e9dc3d0c043a7ddcc93a396595746a4780b2e92ea5e2117db574d7949aa0e49becd3e13ebaf549cce1f7b33684bd8492f1826b37550513eb2426ba2ef4a5fdb459c1c9fc0797a87134195d6541e59bc9fbde10897c61ed94b35d7c4236e3f47bdef19b5d85ee666533da4821a76768404e25238f339df88c38a64232e73e29f69c21285e47)
(br 24
(pk 8 25 0x34adf0df9627538c5097aa78aee1e82984d799a4a0a6119179de0d3785733cbc509f96742681ec30be626cb8aa730db4d9368eb7f364071638cd841f9b637fe8d96ffb303c03845be98a145703cdb6e460b8388b14f7f1395c3535f2cedbbd9accd93968523d78b399d25013563bd9b4adb795dd054864261ba788c529909fbc6fb697f5982daf3f0a7d2675fc05253e3de53ce134b69f1091283fa4c994cdf4e5b9a49daae9e2255dcda013d2fa332f03cda5942c1c459b23718cd48d3ecfe45c27f62af6ee0bd79cc5e674783d25e4668382df50ee232b9bd98de5050f9db36c254e591291b0beacc5e917a19cf297ab34941da40317db41e0b3f5d)
(pk 8 29 0xd93642c7795070ee8c4d75983c4219c6bf51a9c89b0e10a7c5e0cc32872931bb20e8de45e57010953a3cc6ff13b9bc3e1ca7c67885ce1b690cfa2155fc63dbc98dceb3ae6ccc4ca27366674da1bafe656f82d4a0fe2d7ea1baa452fa3da16e94a2f48627f462598843b84faf03bfd7b80a3d7efbe63647693bcde326739e13e8fc2c0b6c895381a9f03f33cf281e3dbb27d9536978451976019641e92ca3e14ec81791da10bdc4b2d723c467cee4c73f86b16abb74a18df5eba68e009ae8d437d7a59d37cce69462ce4d2c573ab4164a61428756078f0848beb91bb1b60c4a2fec8ec5e01a0d9fcbad7526c896b5ce139be36a7d166c85fb3))))
(br 54
(br 224
(pk 9 27 0x32111f6bf8ae6d26bd389fc7b989cfea7fdfc09e28bdc665635f84c4372950a91dd2b4b5d843e65d92cc1a911222bb438bf4e329122e321e46a4d931b9845ae9391a1d85cf29da9cff6ba79154702df14f645de3573093766d276c8ebf198d13c1e231232a711c0b8f6448c9e0d1ee497eb6830aec6117113f5cd28761a76bc17c8bd8cd84d7df96da7701166c63deba1cd7a7235238c0306bfcb2d70a5bfc6b6798d36e2febd0730d6a076b9931cff07b2ace35c9ffe6b97a62ca299232a90f11a8e45b6c53e4746b42d7d96150d21e933bde631908e73acadd7e2ccd9a4731ebc762cd6cbc7b08e6755cc6bf35ea4344fc935e2cc4d6984d7dff98f6e74649a11c5119f3490689f7b33c8d84edad0622537f0bf485e5d990501d0e9383c3f97dc11d38e2e8a0a19e11175ab79a0ed21f33c2394995764612630b)
(pk 8 25 0x7cd75e0d5499739ec448c7b8334b18456cec76042bdaf4e19bf8a57f0e4f651f6fcb213b5d6da1f99948ad29f065a5957c45764f6bc6b08c6a71b4fbeb327d075d2ea57ab4cabb08e35feb165bb5f6d994578e825afd7362f385773a79165d2239f39d91b6a5c72f58c63adc9e7dbf7b2f1ba13af6fc9e525938b49184b5c7bbebb0d72996dcd74f1b5def6418a5d91329ed9c774e6bc35d735ea4576133fe23a15e8a1f987ceca425073bda48ee542398c2c56faa3a08ed7935c52fe19d1415ee02673b0fe53d453efc224de2984c700dff9823b9a2d5a82975942c59a0a8391526987d288c82fd939ae08f77209957950a4ee9505b6ce69f0bc9e65ad691b349c968470985d82c8cbaf38a62c674fadf9))
(pk 0 0 0x0)))))))
(br 156
(br 112
(br 54
(pk 9 26 0x5f9fe7d676517ac56ef63de11ecd421aba9dace2aa8e2bd67f0f46e1b14a13bd8367bb16335edf106f6b11241b5e390247d4e022f55dad9e5c824f7479cd7051c1ab199d49bc537d9fd0613a88cf1cb5cf783dd5dae7320c9ecc66f86ebd416be8897b2b13f033af5f51edc2750da117e0c03babdba6326d845ba3f61ea9b142e7bfd399a96f9fc6f8a7d4b76aa19d491daed95d04af46ef664b10b3f89791d8c77d16b37ccf2fd555664709c6ecd9ef67b88c73f891797ccf43f3824bf722fcf7cd4ed66a73927f98c27175c5db18cd47b83559279c7ba3f4f7087fccf2a8104281c275d1f990c977cffda0357ecf0ca9ffc725117d4e245d323d9ac1bf8c68231b3addda0698eac5eb1d89f79c82042fca55aa8713dff95e31845ecaaa776c19aeb6f597cbd41c919dfee397413ac82bce1ff6990f)
(br 72
(pk 9 38 0x3436d9639dee66d4941c034f149c2bd14a840c463bb4fab557735d471ecbcfb4b41f06f147b226bc5ede76f6ce29ae1eaa558bd5a04553daaefe3387c483d76d192d33dce873d9566d4b21ec7dc0f33e916f6211d0d1ded5ca39fbf89795745fe9aee5358e8533cf67251a67d6ed765cfe37aad622cdbb3fa0e0dd7a635baac7b12eddfd4e5bf32af5e1c8d8ba4b4632282dd178d57a02f6292f6ab0e45d0dc0e286b17b67d751c71df52f46c5bf0aae92c45aeed73a0aacc67b2070d83922fb475da07a5b5d634c5d0aafdce1ec74397692d62b76b890cf5d5373c1867ffa0af5ce7b8707beff20d5d56e2a8d31aa4a1d184c46d75ceb36cb17b1b6dcd68d6d96f5aed533e1138fd99be1c8f7da33f1df5c8e53a887df5aca2ce258920dec6a093d3fd194f988caabe3dbfe485dff236b97fedab728043e92e6fa6738d0756b08d47ad64673e27ec0aa333d06d72f9a18e92d325d4ba7b2c72f2b5ffeb7233faa176a0e0f3680756b9d0e5a16ba0d2749a4533ef6636d1037935ce3254293aee99d5fdd5e27f34a1b6bdea2a25979befbd9)
(br 86
(pk 5 13 0x710ea8d3dc26e5f41e83b2abba269664b0d807)
(br 48
(pk 7 23 0x10a7f8a80c5adcf4db2ab155b8bd596550c6a46be82679fe81f8e37055be126af7fc54cf37db2e717614c62e9f9ef6e1e7399e5e5e99e598d1ee8da7a10568ac4462f31a34be0bb6504727fadd2cb12c59e631eb3ff680f1bb0b4bd5cddb2950717b5bea88556eb12371)
(br 105
(pk 7 25 0x1057481f9c150da0e32a2da0ad5a145dd8a7dd88ba3b8726f8bacf2ad679ffaae67a1c7a3741b8e24050e82ab685ea55418a589b311a9f63baa7f41cf5d6e7514627db7c5585155c5634cfb06ee22ee84e358bb61c88a889c35ed)
(br 113
(pk 3 5 0x35fb6cbd992c2fb1)
(br 50
(pk 2 1 0xffb9)
(br 80
(pk 8 27 0xe240e5f97c54e722712c765287eaba2eb7ca1b63996ac13c4d1747749a11719a84dfa6ff0922850f94ae3b7556bf338ba0d32532776b29a3445565f73c0e3fd747a2f56f314d1a2f07835cea1556d68741b77de4844d481c77b96c8155f757a6289a2f612ea341ba86ab5cbabd189be9888a0c50e9a0d4e3f31955571a31b98ea21f9e4d38a3bfb8d4b98509c81dc6d9f6602bb17d9a0767cf7b72fd189f5cc27091ea49c6626322d89cfc1)
(pk 9 27 0xcf41db85eff29fdd27d4a77fe772fea59890741aa82a1ed913141bfdb39fe34b7d0b7412e9aaffdba09bd0cfdec19625d7353b8eab63172479dbe055ce8bdf5d8ad094a0ba311acc45d05cdacf1779d56dd6c83d068e99262b1192aafd6e31d0aab1bed8bce5f1bfcffb3174e2b71e83c2aab2fb9c8c52e070936ee25f684daf56eb9db2a68d8235deb64cfa225a62d79c44b15111940eb131964d7c6267c4e515b99f1dc15208d67ac1285c45f1537d0add6c913fefcce83fe637bafcaaf8a15a137d4427174f5acbf038aa14304be14306d6a23520afef4411bd94687b6f91c41fb98c639becf8bd6cbe9550abf31adc2737fff628c756090d9559e38b628f56e2233f064d175af2dd9f71da11b54277b3362af506ba8aa3481e09b14d51d322a9b264cf98c2aa22fc136762aadecd268d47517a82a1ff99e13bea0d56637b35e40e2a0d8ea27289a2f684cf88315f66abe717ee74751a6f8d5039953b420aa0729a07bd677ff558cfdd42903c19adc4ff2a94a8533dba4412f77237)))))))))
(br 105
(br 124
(pk 7 27 0x3db9d33daf38becbae71167216a0c5799cb2338a5590d71c0d01a1c537d59e67d29c22ae1a24be491679c781e4b47aa2e714a3d51e6b668e0f56c3408d7b7dce7bac8b31e895117c945fca520a3fb3295af33cbacab613bf351d607db8b602628b28b838ffe6f197c07aa8355d6264edab)
(br 116
(pk 7 22 0x12aa4241e86e611d740fcc043ab5ccee707b59918f5e5fd9e5f3edc43d0de92dc2bcb3ec1ecfe27076636010973396645432e2cee40e3a82748771b8ba50c6efae66d09d9fce3ba286aa67731904e1f1e0a82a20e3650ae8843d36b88f52873b82a07ebbd5134b14750cf211c836d3ee647ed01c7a842d292f51b3abf5adcd756e5f44d2b80f5d79695be5)
(pk 9 31 0x288a3cca5eaca33d52a8480b58368f517ab280b7465aca41b247b085db56ca5229d68f1f43457aabec27c9cc2132ae95d4556ed0107d31be5232a397f3e8ffc3ee9399c1e6fbd43b8d84a88dcfa3213a47b0ba1bf97fb48ca88480cc51efb0efcb1eef673ab7a9fe240594aa35399958c58ea99d56f6cafb78c4a8b19d955109194795799476955c05c63c9084a0c05cb4c483a661d27d01e94e303f29662563050ffa1c7bd6e6da7324e6d1fb4bb6a2f5150939848d59cf52273c26358a3c02a5ad6c25055ea272d7bec851d2c56dfe599179476fb31c8df8291650d561e12f62aec5163b8e58a8dd442501e4a2ab12cd05517d87789a8a35c7e718aef18756bdf6aaa283baab6ce444cf6e8fb7a88ad99d74e7e5a5256efbe53fefa6bbb653562aeb47af8d72fa0ed79c59c83907caaa8c96cd7388908464b65f018b0af4e08ab9cb6b0f1fb474902d28741dce10f928e6bed914da6bf7034da69f2258402c2676b88f3008b45fc09deed97c1edd1cd6c34448a52b755bdde5076909ff114ab99c1e2bd25baabf7097b004c632e6dd2104c5a3d57da76cf72533d13d)))
(br 98
(br 115
(pk 8 24 0x66ccdb8b0dcb322bb55069cdad60f8933963915aeba16625d333a2ec33a5bf2d3365d55e4156f1d49ccd86f8a1dc691c9f862f391a8ed106cb7253d2c44bf62936fa9b154e8d7c5a44ab172d576b174b7214b7d94e3912e3cd6a3f4d68f1ea89c4bc2153aaed68294737bc68b12974c83633ea7a842b7e4e592de489cb0dc1072d65bd10dc8f378351d0e5adcd5a7a5b7f6379f842598d81bb1f5137f0ce690d3fe9d39eede3be3a0b8caeaab97f2586f98ef0225eb035cdaf08968a53b0897acdb04d7e45d35cbb9b08a58bf1bb7796f57dad898f9468776b9be139bc2f8f0e5562ea5d885dbabfdccd8ee74628f37d164512aadf6f525a89fe5)
(pk 9 26 0x5fdcb8b121a911368775350c391a8dd445dfb0f25fd4dbb9f3191787c24cffe5ffec527f7e06f7f1b3ecd629fa1f33b9a877e12ba03965bfb9f1fdfa26a3533a8e974af3c65d1dc53a45d7391b9064ba29cadc9e97267eb916271ea629661c8d591c3b8a17da89b1c7a0dc5b0a3a427bbc762419fee77341b28db5c51c5e32f56b9ccb9d7791eafe115547432420dfaa9ce3ce69111e97e3cd71e855ea1f11e39fe3d47448dc71d751e153897daedd4742aff9b4f4259bb709d641c8b366df7735a5b9496d2c0fa8808f467c253bfff19dbc5e5ff5aaef2337447ae286c3dab9661ec9c3d76fef8be5b353b6da22c2ebd0fd4af1a0a139745ddd38a371f16c354bd6245994d579f3fdba521a81b6fe412beab24f440bebfa108cfa2c02d72a8499edc7a3606c6fcb0579eaaf06e0daec141b89c5df18ce3da2642fed2da368e90e4a22e50e51a2ef8fd4e7ca7ee0844aab914ffe9d43339a7c99dc4b9f6b1910b8eb133c678eedf))
(br 91
(br 182
(pk 8 31 0x3d85f17b2c96cc63f0d2dfd7503fe2c23f2132ca62598b30780eba109c152683c940f138871b803695e25f55de41ea7012217df9f12abb667491983174572fbc83d57538c99ed292026776f629ff0a07b64e2321ddd5eb2ed285ae3624ab4e3e4f638a5bda38ecd78aaeab6ba0a873385f4e02326318f9d885e452979d6a273bdcb7210799f20a03ac42767f2dbb5189cc02c6a718d6ddadf1cffeed836ba58b654200e3a6fff39d477c5575d33c6a674797887aad0633bde9ce77ad22ae1156fcfb871ffced3e5443ff52585b02875137aaef2c2a4bf8b174d26f5eab5a10699d60efda6b7bb9)
(br 189
(pk 7 25 0x2f7fdc8a8bff17af12900cbe641e00ca453447a0d82e528f890496fcaac9383e7af536c135c650b57107d648a7ff416719f087c47d57320482212280a0a0f47b0a5804229699e457beb04978c783fb41f24e49d6d45fe1b8f4ba24a19933943ab81a04b13f19f094eda413d62f5b18277a787)
(br 196
(pk 8 24 0x12c03ff9c4df2968e1225eb739b3462cd967dea3d4b61cff87b160f2b84b251eb8c44d45bd9cfb22a45a0fb4988af188f7ff00c1e5e8941dad4477096a50645ffdc9165bdca14c815b9599b2714b1c777aa0a63f6262f3164bb16b890c8b1cbdd7a8331b8a27f479ffae963222c72c26fa0b7225a28098b61e2a4e0f33b96a89e89399fd9aae7fdfc4cee773d1ffecf08e3810f9ff847a0f22d2387bae365c98c1b67fd42e62d6d06678d983d1e2a07af51631faaaccf76d0afb290ad88ce41ca32686cef2cffc8af55cac4b557f478bc53acc2f2aaf642b9c391ebfa2c2f7bed21)
(pk 9 31 0x30ff8b30d3682b44ef2e5bd060e4979bd5f155d62597a8d895cf8fcb300ddb7f9bc046f9201bf0cf32eb44bc19e6a2253bd8578be2ab9bcc6f581c487ccc6bc51ef8ac52755c05848832de83a4ea28f76df15b8bd577aaf8a72f527b8c65fac927aeb0f3fd16d6ed8db45b2ab292f9c5720f4b39b5f6802643f4b49dc60fc421b368775e9578d51e64375d516e61fc7556ed516176d6d9e80292ba8f0dd164b616b8207c387a97b792482b7f98f55738d0ef60897a0d1e3f33d8572ab38a2df6a70a7dfb43b8f45be6bf1ee5eb2820ff27b9255712a0a59a4e193f17fd4530e5ffbb583778810be36f289a8d5b6e2bdd64ff41a71160daebec3908c4dff67f7551ab15bb5af51e4be653a2d7306105ea1a6fff47bb66fe1087ff6b3ffdf0a0ebd76ded545b07be81cde55735b73adfdd1d3dcfd7a2dd116e4e222cf6944c6736d49ddb07dd43d31d5c5d678b70401af7fcabfa89))))
(br 77
(pk 9 27 0x14e5b17bb5165f439ec176cbfce7df7dee1084e4863712d178d9452c1d9acdc8be3921cab87fd6247db8598fd0ec2529c54e8d686e44af88bd1ff625f6f31eec2b97f97fc97aabd3a93992d0557022941179de5fc0a1457eb0f05c55b1415441bf501f21e7720bd29668e8c6ff1c894528389a1fe522c9fc58f1dffae458ee6ba2684363f610916b77273398698d72f5b7308b663f7415cb010d8fc7a417a54743b9170421ed036b1fd6ee713fc5f7b41d916c45e68b5c9cffefb5b9bae2678f7b23d8d5e5fea4e6aadf16cf66b90538f3e6bcac616d4aa905e94e7cdec2f72feaaa3770850e5f3887d16cb06778e245e620fd59994b77210fa8f6e7b25ddcd17da1c75f125b684afcdd68241b2ce4318ab716744fff70bfe87bf682b0bd4ff41ca05eae209b7808c62c7ed75efac7dbfe095e7dbebfcc252f95900189e72979b91075fdf025f7febd323fdf33cbafa152cec9de18c4f6e918c5b319c61541ff7a809547afa12fb6d)
(pk 9 29 0xf1aa92fb5cce19dc6e0ce366d65a45db914816b16fb438dee89da07c195e1ed4b685de5953f8dbd4e333c17302d8320cbc5d3bcdea2b61785c53a41cbedb45bf5234cef384a7827322812c496f282a27bd60b61a025e1ec62d86ccbc3fed35ee4d6051e2faa8b7ccdf23d8cc8de322e75f9a9c5d6735e34390847500ed937c27052d76cb9d10f38dc3937c1b89ce70ebf863037a67078cfa703cecc63d22cda405f4fe5e363385ec6bf3d9725b4154eab10f339f0a480a585dd72e54fdff896806eac27fb38cfee74a6df56ba1d0a31b5e3c5324630c712d4a8eb18d9c4b83797b83db2856bbecf267ff0bc83aefc7ab5a4a97fa1ccef6016b36aae51a60995c5eafa8f7dbdd0a832bc31c18364bffe6083d985735f9958cd39b1b1c5c63d7db5d66ac6ad6f52abc87d7e521b58c0a1c1e852f8c60f7b30c90cb0a1de32fa2c7a0f49fb32bf4552cc1842170906eee31d68f657905e7620dc54cf0a2a5ee8b38ab4657fad562bd0ea717be8487dccdfb9b7))))))
(br 102
(br 174
(br 160
(pk 8 30 0x15a53970176c3724d596c749089fa8aeee59a64ebf91943119138b9d56bf363a788cab4570afda3d95548448455f6fd8a845e56d7273f043dc6e8c42e7c8255927bbb7688834b6bbb968b3f6ad1fae5475c15027de982e970fa4afe4902ed866ac93c11f833c9aa62a3f46a5db1f342c995b97c8d24b652ab0b22aaa197176d7e1182cdb6bbe36a38e941d457aab6e806935cb453f6677aecc4a2ff4fabd1f0492ed0a1dc1938c724ecdeb9064676b6516bd697fee558cafc25e4d2172d88a3fb4b51186f038c76ba151af732ba11149d0627094073abce7476aa4609e38a6fc8567056d4271bab45ffbad5da4e5ec3b7b33bb6021224a3827bf381546ab3dd31199cd2fe53426cfeedaf5cb43e2511bb6e580e0deee0de4803d69da4eb2c3)
(br 180
(pk 7 28 0x33525568541ab79bc8c70aff776ce28f463df38f7ac3e2f11a93cfd8eaa15ed2748f77ba67d46dcafc11d5bcb3c172cb60b704896ef6e6b92094d36ce8f6a6b7cd15a3fac525b462476a48c70df9a0991ac49dae6ce078b7b67445598264ebfbe2edbb)
(br 210
(br 40
(pk 7 23 0x222fb55b847da89a676eaa48c8a8be8d84426d39d653028255057c948f5a048abb39d0db21c2b18a2ccd854f62ba2d73d5fcf9ce7699793b2a9ef986191231874c836a3be6b93dcf11ee25a4056a11462576c570aad81dacd349c2d76df624a5846655013de4f2c2c885da5b68efb4f176c4bea31411c82b77)
(pk 9 25 0x1efe44809bd0ae71199730269b9f34595509d567bc5afd725b41399cfb4dbb5aac034904a3da1467bf6c47cb02b1621ad2d9cc0842bf3219cbb0c122337a5cb7ee8205a25ee6f81d56faedbb0c3fa2fb9b427b12e742aac593209bf186b66384625560bb996d0518a2c64ae5a8c35a954f3167d2f097b5888464bfb915d48b122ab06ac36557a59dd33c131e8318665771ef34b54db2d84fda533b02aed4ab4052e25c67891b9e4341b92a31dddc12b638986b576a357fcc8b1da90e5565b76aeead891c46522246e6bb5d5e2ba6d94c8cc9a9c8cd61815a1ac9c444572ad49e62c130477cb054c9ee33fda3905516b6bba37ecf2f741c7e16927e92f84878305c01aa948e1ab5343571cb765e3b6f35e696dcc2d46f571bdd907ccabe54b6fb20a303749a65ce67e66bef9624fb049faee8ebeadc42c266db))
(pk 8 27 0x3b464b6ed9bc8a19bdbf48ca841e2c2922b8edf6cabb1ffd64722b9d8430fe97ced0e8245cd164571b99a73fd5e61ebb3b96768ff496c5b73970cd31552e5b532a1078913e9bc64cabda939c65955dda4f6f23eabc186b6d27e91a5d5798e20b5ddbf65e022ada92e05ef9fb0e6993b292321df44af61f2aaaf0be996fdc07fcf9a55e09da3f768b2db76ad9cedfec8cf693a989))))
(br 186
(br 124
(pk 7 19 0x1ef5cf540ed7326b8a863f30669a0da1068be5e0bb9a0a5d3d595ce55190dc3c33aeb2233da9910ae0fbf0f7f5ea5f879154ed752655b61c855ae6f859badd2b99dce9a430cc782e1d4df2e93c442f831a8072291ad823e4537e32ca5f8b)
(pk 9 28 0xb2fb655da22d176c07ea9c9e5127d30c512b34b3511215e162286e655db9a7b2a10f037cd1dbed1278089eb3cc3532a573dc42644656516117b1ced8ebd0f8e3a72353360bbde693c9341e8b3dd30887bf9aed4615c8c4531178d8f4c8a5f69ca9b1374167b538f6a57e5ff78f24416b6827b235f82e4feaa9b4259a359fc642ffb08f31f467dc8c25db9a7bb2a9c9ebf192928e5f05e2ccab215ee7cf853d582230afbc324a18a0eb975ca2cd4c4577da0965d2950ac4f7f3e3159b600f5b6d87af5735f6a631ce2bf2c90ceacd5a4f2c728b3e7c4453913b518ca9c5916f7974becacda91bf05145b7059b601b29743abec4a4506783f5ce139aa65f0b107de2785adb8cf71ee8da759afdea711999ef875f9ae9e7be69eb04d6331220eb0b07bf3ef4cea86f500d0652b487d4d9b84f21233e15d54d0646f72a8af29eb735b21eae5c0f2973ed719b491a1cce73f70599abfbe2d42bb947338bda7283835a5050fbd41face60f3219def9a1dfe8beecf505a7a8c9))
(br 198
(br 124
(pk 8 26 0x1542a43acce2e8fa3d1ad72c97f8314b3e598cc03845235aef792f601dcff4f776e894c03a151eb52f538454c48536e830b8117b55a497db14aa4201d038a723ceb519edc576bcd334dd852355a897ca5ae641ddba909bf3e8eafd5fbb4b9ae5e3b322b8c26749ae52bf1aac4cfb3ba3467d994c49f5ea3252cdb7164faf6128e62111ddf97f262c8d175fb245d4c7cb344a45a2a8a1c0397c2c920f00e5500c428733a9dacbe8f235b)
(br 164
(pk 8 30 0x5a9572aafe677be11ecbeed8d50ad738bde13ad7e095908fd8f7c145ec825afb43d8bd57a4cc01e8db7d6d0b6756ad212f63df683e8a6b76c2d1ac13599aadd8b3094f1d99c66530ffb954260c53966673b83cd3d4c338a2dae51c4afb63c59b77d64f33aae8329af8cc2d7bc768a27d598608f6f72fe95a9e7b476251866d6676173a3d7ea6f57ba0d6c34c1d64f66aeaab0b1d9eaf619aaaad7ea70ccc702fda599da8a3b22afd4e8df72082c0be75b87)
(br 109
(pk 5 25 0x23718942b087d7ee7a2d232ca894be55491428707bed62150ceb14b4e412f53)
(br 94
(pk 7 25 0x3b1ee5e64aa5f0cfd8771a96b7e19ed03eade46b2f199d888929336ab00e71112905d4e3ced2aa33b54e1cd31624e47338ccaa877d3ec3dd7efabb65996e5eb537a34ce570fa86ab214469b35314799a22a7065920c4e534f458521741897b0abaae49ac3c57a87f506e709791993c5d5f530b)
(br 234
(pk 8 34 0x66d191f4c5e09a733e34e69f2c2f326142679210d4251e45d3b4b0a1df57723cbd57da38c4f15bf1311505c751e4422aad42b9d7e1d4cf8bcbea64fd902bac656a6727a9d846b9a4390a91c3cbe3549d7f096b18a334f172decc5eb721376cce25448eb5337165993105736138af440f30e48e0a8aeb54c42b99f5f338d5e43bac728856db1869b6511d4224c60dba0ba3cdf5ba2c71e6c152b84ed91c63a97fb6c72790e75dec8e96d80eb5086ee3de03a2df6b710fb3128e3452e9b1c1e58e61abb3536cc1)
(pk 9 30 0x79696ba986669f2d7ee79ab3483c7df62332769169c6be6aa8f6f7da833ac2c76fd673489119ed3d7e08fb77415d1fba5f2ceddae98af506078b89142746847ea440f093da785f7e2883f5f3482cdd921c2b8afeaa5ec03af5ae23a68d38b8e8f73aac0f5522a0c55cd4c4cd32673350f4e539ed3cf7df8a81e15090b3ddba5259fd816823cbd8a9da0b92d90bfed4e2f961aadc16cd191985403613360c290ba0bdee720fb59a325e0951c0bab1287bf794acd7d82d7c4155febde5f46290904f6d38f60c77b2f7694229091953d3055da0afbc228291a93e8599bbf53f21ec559a1085c752071785ef6ed5f817e4cad366da0bde59dddc62291e926118af79098fa03957d23878be6600e6a2a719ae2b9c6abb5afcf6192280798850fbccfbecbc4c4f794201c45469388f58a99ff27ab969399f0db1b30612fa67c174156e421d97f2f128a9fcbccbddf4252b8ab36b359))))))
(br 180
(br 124
(pk 7 23 0x481e05d27eb28493ded4ea652e72171c6a6793d7add47b5a9cdf13d4f6f0a3d9f5484a306e46c2855b7311b881e1b9917de62cbfbdc2467a9657327df85d586bfc95e99e8b22a0c4a125b739188a4d291c57c2f8df5cdf0b)
(pk 9 26 0x193348c71db93dcc837540d460b910bf8e4687b65ec4f939b38a15f655861eb87af5b2a722a345ee71f54f54be52a68c243e76c6ffa457604af9da999c3fa412531601351ebe688deae77de7d924f1dc6bd94dc4e7fb1535fdebb93dacce1f6c834cdf9735312a483dece2b542bee3a02e11460f088973a3223f7b65dbcda8692a6fb8211c124d1b94a2c8be599f6c82b242cf20b40fbd8a87b582bf55666f987720c2b160fbec9057b679a70499e1d45294c1bec77c7538ca08772f1162a71a0c782bbc8a8959f1c6216682df68b7bc8d776ca4c77b41f00f1fcd8343aa4c10d28a9c6496b99e396cebe8ce3a933e66db8e3ca234f428be45ecbad3905ba5f8b045eccdf6becbe0ab3e931e7d8dd29cda33ebb0bf281fcdc127877042c15d94289f27c9e49e46d6e68f42a86710953a0d33539601617faecfbe4cf42aad2415ad1ec3c7b4f53bf3e9cb5fd270f07d24deedf207eb1e45798eefc297b57e8f42a99a9ef27a9ceddb12a9a483c17070904be1ba2c09719142bec2a418cbca15ae461bbdf1e6ef311eb06fce09bf535b))
(pk 9 34 0x1d8a56a551db8deca387dae2f2c70fbda3dceab2aaae4932beebff2295f0ea8d010b65c24a97b55e92494998ee9cbf85ea7f7592fdcee4f7c193c3b163e5407cb9da54eb527b5f0893442f70e5b157344f1b1c5e5f5b80bdc45cd3ed3c35462973f273f77157f2d6b89f7f935242aaf9254bb627f906e8a15ddbf62afbbb5d63859b558b96b5deeabbcbee345573afca4bfbd926ddd8624d22ac9497fda8ff7fd1db48094a9a1d947df28c1f5f28e5b7bc8a7df772e0a198ca4571a9975aeec50b3f86e58e654d7f7cba34523a9afec62a0b04248e8a5535c924f93c81fa49d7532da9cd5e6f3ce11efe7dda526f5a916094f964e2fe5e7dcb99f11b63a359a5b4157261929f4655075e928eaba9d065b0686b827b06f6c63aea5b3e915e93cd4fbf7cf7f91c7cc5bf37d9577d95ed6333b4661a18a73bfdd482b649a3d8afbdae5e3df6af72e4cc9ef21f49c8c9448ca1bafcbc3e938bf2c97b4bb1b32fb34b6694b48b2d99927597f84cd5bc120ae5199)))))
(br 200
(pk 0 0 0x0)
(br 96
(br 174
(br 210
(pk 8 21 0x32ab573805a55e9b4f6f8b5bb4738da0e77bb6019bac67be65543a354dd82e5eb826d7256a654fc00f5fb9fe065c22b58e9af49cce7ded7e826346b49a5b4bf77f4533df31994be2d236eb2539d11dba6a2257bb9bb5f42d568885242f70afb52dbbb86dcb12be26bc773a53fd218c5bf3a5f7cd7f32099b594d1b655ab894571fc740b8abd75d26af9896e22a60b857c7afd572e554ec8ef68b1609427f91b49cddbd8ff213da3ad7aeed23f1874531128696e2dbdd5741225fd303bdfd8817527151087eca6ba0448736717dba55bf5797af7d791dbb8fc631533b92ee957119ed060e76f5be894bafb82ee615f9caba0f4d7a6eaeee5d10f6edabc8ded0363a7b9fb689)
(pk 9 28 0x349799de48e0da6383cb8bb374a6f5ab4730edb0f8352463e68e80b91bfdcddb4db6da5de3a09ae58daa17b8cb316f2471530c671b7dcde838551a5b345e5a2dd7746826b976d9a7f433adef966396c9ac30acbfd807712abdccda9734fffd929a461a5cb376135a2eeb522b9f1a635b41342a1caaffa1f75a2bcf7cb5a51b9fc8e9777766677475cf85586178556a4a0a8e557beb363712e4b8958d5b6faf3fdf4fba405ee3b7a4483b95dba46b63ac48ba5c98d69f86c11892af24e5eb0f95e16ad982e2f31b74179ec7438b30b834a6f6365de34da35786af1bb73b33e3247b1d6cd7f3e2628af73bf599b3f1ec71f16af6bc6659a2fd88b247761f96eb47bbb6d6e58918ccdbdbb60fadbabc61aeac42f53413185e2201bb6972a8cffd84d70f6eec73e24375a5bc74026dc2e5b3bd0eedf6bd73bcb0bdd1d2301318b64de283dbed86242a23b6c131a2ccbd1d08ebc83b79da21451b7dc59da8268ec5dedb3785427129287d27177be11af66c312b525172b372cde15476b418fa53138dee839bced27ed1))
(br 186
(br 123
(pk 7 26 0x632fea4651c9105c3b8ee993c0e4f7b119b9c23f4c52ffb25f7b35682ee7fe46b5a5cc1313e9a3d04ff53ef1cff5f141dad18effdcdf5da65ad0a075eb64893cc6927d155f837ef08a93b5199cffc236cb9f4cd72d7ea14a9a48d976fa4f33a43ff18a6d4b08fab8e837bc8dba155cd1)
(br 115
(pk 8 25 0x1da8aff762578d040ee22f6bb12bd8ecd83595cddb8ab17a9b46c76a4ff0912ac5e4ff6afbf83ed7cb857072ec62a5815a6734b7d0ee6be5d5785e04c6e99562575fe98a7cdecffc4fe58f3e588eefa7ae6edb358aef279dd46258977f0c773e4571a4d0ef1d06cd72e1673399792d3c4f40ed782c0b9758816cfe962da882c57737be3a47bb68ef69051f3a32a5b9f0af77474b65990755e5df62cc5476a2bc60e63a4b27b76c6b5ee0b3ff36ac5577c556ecde1f6133bb6d6026bfa530686eb4fa8cd61f18aabcb88aff6bca655fc8b44d617788963bf718ebd40e2bbb5ef49a0b278b68cf70abfe988fa6b666d235d82df48f4ee0974d6c9e542cad8882daa2f8bc60b950894638da97311cf622585a8a3df5f17bcb1314f793507bb84f2f1dc6d7d1b56e9)
(pk 9 24 0x7339bb6132d125ad988bd5b3ab127b4addcf387c0557339dac556514f41caa12bd29d7ebd3899e0d589091cb1595a17df0125f394a86ab978b6e65f65559620923cebd33298ec26fc1bd94c51a67fc2bb9caa6e99796cc180af340e02d2be97796727379c28c4633ac6b3bb90b3c82f12794ba9a6b13df1a263f18328c7444d46d3ca7bde489c7293539a3057766c75eb644a71b4990df32922ff18574b12d564bf90bed2e41b7305de273c273f77142ed816da0d3ed6646d95e5cc75062cf7453ef6c8ae55e92ad18893fe99b0c8075a1ba8877ffecce3fa847de6c55d0af3dfa7e209d66bcafb0776101697c403651752c2cfa8cff8d3367ddd51192ab5919c79d145dbe888ccda5b0bfc87cde55338b7ce82df646e33374e3652dcf896169e4917889ff094daf7eb05cb8e209fb058ca8afc1)))
(br 180
(br 124
(pk 7 22 0x8db3212c378a1e9a0c32ec8dce52ab35b5ff45376bcc74f7dbab6647443240ba9bd88d0b7fb9c4506d1c8d3ca74e1fe9201c6c74b3558bdaf2f9d88a98c9f68ce2dd259ef994c228f02477692d4ed6bf68634508b3e71f4e3442ed1993dadc753842edaf17c8fd949fe0bb660eecf66c8c677bc1852a3eead86446ad9f3694387c654e71ff419194bb4f6455be5)
(br 104
(pk 8 24 0x49af7bf977b6ce398943d24f3d999c9e8d214743941db49b6542455a986523a351d17fe5bb667278bb37766923b7be619a57fb68b571c9a45ca10b64ffe5b8ad3f9ecdfe1ac6904ae29edde5ac5ef66c631873cc67fa5bf68db071b4cecaed57b3833d9a29af4c4f66d123a9df6594c311de5b6a0e6f91626ac732844df66b1ccbff31229b4c3163c6a0ca7ed474458392858e9b6b67b31426d44d66c3937ce3650b3651a8f3d8845420e8ba2474b3a2b89fd13563babdcb6bc162a1655cb7ba637f66d9631)
(pk 9 23 0x32bd49e466548ad5da5a94c111afbc82cd7b9a286d32bdb5e5f45d1ac30db1ae297c5d982ddab57922db66e823baa714c1ff948fe45304be474dabba4d2ccbd6cedf78b6db4b15da1ca3aca475beb505914c327f3290ffead5b6f72ff98ef7b33a3a4f118d23714ec3ed6b6c242dda0c78e904c8bb648c374508beb9511b1d2f1b284c37934ca0b22b3947adc8d567fb19fef63ba482395eed7b36ce2a372d38cde6719c5eab94766da1c8cdff56b02d0f043dc6db62901d25b489acaa49143e51cce83ab503a34ed057cff5fcbe8298a35da924559f2c46914c35383b75257889e0b695a4538e5acf9ff9fe256d816b1ce724b66d22b9c60bed18ed50f7f3fc5e9245f50ff01f2d95228c6d2b7cbf9da20ed2ffc6b7457235b4ad2f43a4929eee6be2fe68ed64feb310b362cd18b1d9dec30c61b97e5070ea715c6b5598bc3e67576601cdf12b4fe5e27b30b323fe2b9e7b4da42b73d980e6927978c32505a26c9a126e9ed5f93c6a5f14ff9fe44ff7bd6c45e67476ac736ab5e3dadc65f6bf291b9da1639c9aa734ad2d793ed98ff2252d7afdf6320bdd1ecffd9b10b5a49a56dd915)))
(br 198
(br 123
(pk 8 23 0x1dd4d1e55fa6d7ba0c44968af3e893dd19ae9db92e536b18ee38941ad949339bedf080e7e98a1344b14dba0c8de5fee746a2e3b3fc5b7ff6e8d4b894c55a8ee497876d94953b73191ad53c6cbb0d85a13cb05e2589b5a3642a1ca344b6e139fc614f21c9eec66d95a85a5f2df58341cfd18fdcff831957624139fcb1f27fa320da64dfc6d7399d7abf14eb19febb4245f7d237b748ed4cbcfaed4668e9fef358a64a0cc633ff9543e1789097de336c9a5b46d56a62768d1b485eee951d6ca4e125efc971dffa4c38b5bf4ff5)
(pk 9 36 0x328b9ef2f15c2fd92cda4b9c2920b957aadd9b4678ed5beab668f7c52e4b419ffa56dce526d55dacbe5ebfa487cce0fe179558b6aa7fd3bdf4df46af6b5d5e5f7ccf00c24662bb49b42c4b0905d56baa3a59a9df64794f4cda167ee29c9b5ea3dfff6aec6dab94c265c77acbc53ffc23deedeed7f405f58127fbba6d1cbd038da96fa8a3b0b63359b585fe98aad24e231f946090d266f72fff3b25afe0b2340e1f796b225cc385e359bcbdd8ef8e17b4bb76e0b8c72e1f3396ff42ff791ef37f38e8f22ab3472ffae9c76643b55dba0ca54de648fa22b76af06cfa5f7899d25ee6951d350bffa32edb3a25790b12c066b2f1a70c85b47c253c39e51f6863b674091dc336158b182cce7bfeaad4ffe614b2a85fe48c6a92f8a1d3cfaed73ebf82d312cc02e36ece8bee39b02c8b6467d3f40321e9c6c7bc6cbc5ff360b93489a0be5a355aa673eb54f2375becf504f6bfc8dcf86c5e0b04a78032ada99566dad48a2da9eb05bb08885b2ed93d0ebf3df6ebb9c5f6453682ccc1addc4d7a96c4348e6706d915f6b50585edac302dac9f1b2e5b96facd61600e1cc62ff2ed6553192f5a6fc273a5e0c5b72342d3cd91ca5c1))
(br 210
(pk 8 29 0x3fd4d9c865dae41a8f30dbaab5fbe2bd248ceb30da8463a30f355dba8f06ad4663bbf295ebd906a6c6ed9feaa6f1dd3892ec6608f7d67f99d216daf0bc811acccec36f75abc890a3cbbdcf638e97fad4e30d80af81b82fbe39c176329d7ab5ad624946d2297b0e76f7e52b546b8a8305cbed3721ab9f2234c9edfa057eb9697533b12a4d30dcbe23541734f2ae61e676a77c562cd8efebb5acd7df9051bdd725b87)
(br 234
(pk 9 28 0x24c52dec4bfff15cba710c55215d6d041cb199dcdaa0e7abcffca073e3973abd8631ae45eed538e99b43e51d05e44255538ee5c76d6558732b4a05e3a4bad5fe244f3dfb703bdcad83b8ae21292eb967186e46873140bd7eedecd285ea7ca36438f7c82b67b5c974cc211abf59a54749f878a2e6dcc80dfc97c5ef18269749ead30dfeeaf5cfb3588771d41deb5693d6236dbb0a1cbe4662bfc29bb2dfb333bfb84a48e2bb74d2f14d27b32f56a1de32fbfdcfb546454350896dd9471285a6d652f876c6972f0bca44211695e92d10fb9a79cabfe17c74bf871feabc45b915c482fb90d7b4c9ecdfe7b37fab484542ef15db07ecb901a1a7fe5ad93c6e98bec70e56ccb744d7d8e2bc570e5b5ecd1d06f72ade29cfb5a736186411b9ecc4e3536eb0b4456c72c70dbfc6922a7ce094f5e822242d14e4bc45c779dc6346f25f06d99de9888453ca64f111236f68a85df73b1abed6f94651d18dfe27ada085ef2d2554791f049e872339d712fe77054a5ac8cbe823578db737ef)
(pk 9 35 0x1b0bdf48c65f6bf31bd996c277bd2fc573e31473bda0afdaf318230e462509094f968f77a1d562110a72b13da5edcb765a7bfe96cf7fd8e0de7f2df96850ebc9e5e29fb3df585e1b0bc4dcae97e11fb8e91d4b9ce1df43a8546e7bd4336b0b9a1d6241ca461dcce8ab490eb62d916bf362311346c774759462a37b4b917b5a09edda325ccce98def55e588091495376c8ae5a6d5aa0c2740e5236a7c4d31b36d9fc8e93e345723b9456f157773eecca12e7ca48cec573148d71b5e128d86de2fbc8797107de7c45ed32e22fd92e25cb42f314b738b2ef61ef8abd12eb0bca6e4e7d73f41b2e6d4a646c5745e2b15d1d48e86ca56a2b9905e45f4ece2f78cafd2cebb548e86f9f4131ad4a45721e5c6e17a1c55639da27896dda48a1b89ff62295e58996bcd43cf826842257186729dbdc3abde970ef76fbda46c2a39)))))))
(br 174
(br 78
(br 160
(pk 8 26 0x53570bed41eec325f88c94a092c19caaee425fc66d748f26b25d21295e30c4b967b8ee41eae8c460a9deff4eafc500709d6a821beb9a4ceab8c954ca8972d7f1b1ee1298e556b92d6ac30b584ce8385548e5a95e01e286c340ee15c7fdfbec2af242d6fa853ddfeae5b087dd770bf877462f7d807a64a1f616bf3e3edfc03ac028eaabdccf2445da4fcdd2933beda444fb464b1578ee6987611ba43c52aec2d5e85109bd96430ad99e87ff152ffcb421d712e347eecfa7d33c902e5e023b123df12924247cc63d8c83e3267120f95e0196ba5847ba1376871d5125e2fec604346af2f5d5f7ddb4199e671255e5c13ee5f0a5123669e388da4c88dd8ee0e01905ec973f1dc91dc38ef097f034cf715c6461c911412583415d71febcd)
(br 210
(br 60
(pk 8 21 0xf71ecae87616b24bb6914b69ef773dc89187685e7cda596143a09ed9a463617f940e0daa8b631ae79f3daea37cd7708c69b57a022f21f48dae94c7ace67e2ca48ed792cb8553bff6f157213fd8de4aa250abe2527fcbda821e7dad1a0086842605bf99ad9b7704e6d63a6bd54d246da1d9bbfa7bb4866d2c653d79e4fcef035af696f323a99ef8e2a772c7894fef8e2f28f4194894cdd78b47158c66da16f4af8da5b04d537df5ddd99a1865f4c4a7633d18f4fedad7b471fd5c08e6d5c61a9b78fd2fcc3efe55b3a4279a5d6d4f74619ddcabb6a3ce748e5e9bcfc6d5b29e91b5ec6c69156b3b4baee3f76ca453af1cfaef9a366d0b89)
(pk 9 30 0x39f9738955c733ef189c8771cb97fb67735ee2c69499b774265cba7f109bef4a8e834b18967ddb4e7cfb8c74e425ebfb6111a7dfeca4088c45455faf6f335f7ecc9e26d73ecd4749600fd9deffe2908f1ae518f3e0066f7bb4a1301fb1099b624739ff6636ba7f25b0c31ebdcfae4b60858d4a14967b0db08412aaf1208cbb9809db62a13190854aee12b9b4e4edd2bb655ee294aee8e91c45c225dd8cbba92a8ae42e58820968f9a84e6273eb61dcbae77334fd727b1b0bd6194908f6aa237112dab2a66837189f640e207462651711419ec1b6367f0a1fbcd295aa3a67cd3e342633bebdc666ac99b36a5d0afb09294795493e5064c4d7f54d785d8c52ff2f8311d955e506854751e82f1d0c6bbf31f32098d19cc24a1c7699af737188c8e8be9ac94f3f8ed06e6a68f475a444964673eb271dc9099ab92cbc6e667c966d67725b7))
(br 189
(pk 5 15 0x24de5a0befa4834b76beee6f9bd95369af2e4ba5ad48a3f)
(br 80
(pk 7 19 0x2f5996cccd451d9f8c94c55eecfe3df3762926c74230a5b3d7e28e2a3ac3433a1dc1352477579c5d7b91abc3691cd23334afd78b9b66a42e7375e5e47dc24ceeda5c42ed77491c9e2122bf5cd78386fe6b0c85521fc75cb1beeecf96aaf06d1202b9cd42a5c9416773ae8d369be57)
(pk 9 27 0x19a33b8b67b5ababce28ba624b15daf5d9a91caecc423abdde7709c962bb5c5089fd31ed516c42d8a01d91ce29898cb22a6bf3f9ef1a1dc3a88b9cfbdc73e24636bcd7c1fb9c473f6a9ec664644eac91c711d454ed5e5a022ea25f4032f87ed51d2e42ac31b92c0deaf35f1ad7cd3342683379a99475b36e8a8ae6d38b36618dcb61df961db0c761089b70c31be6ba5474cef6a4b04d167cb15c98eb9bd1acff9b62c87cdebf2d8ecd72faff4131877f110ae4c63bfb6ebd20baa257e631aa0db9156a099705a76e7fe73874961298f808bfb9fb9a0af46fbce668e733f35a3bdcde550f84afd2d11c112db93196c121f61a67b955d9939d72ca8857a8519f6622e39bbb77bbe8e6371fe680f4a5dcec263f1cd1abca3acc59fdf5c9de3709a68e20c8dee3700fe25b74a527bcb837bd7f884c8abb85a1f00cd5e02766fb9fc45668d4de29aeee6d7948dccdb109cb60ddb4488bd28ee1d843207965b9ec6f72c24d2b1674a3acd752f1be2864ceb525)))))
(br 210
(br 94
(pk 6 16 0x23edfaaa60b81e6403cc7bb1ebc35ff03f08c77e766d235febf25a55e5bc746fd781a2bced572f8a10eeff5ce915d9a24c2b61864604ec351201edaac46570d5bfec5b55)
(br 185
(pk 6 20 0x2c895137895df74368979e94a372ff5b34297529f92f559f649e4085ed799035577faa857e92dcaa4789765d54f346dd62ae1)
(br 54
(pk 8 20 0xcf13fff36b792fa34667add7e4b2f9a9fe63415229f199a474d6f412470676df464371e1489839cc0635e25e5aca4651e318c812db784779c3624e7cfad98672700d57655acd785c018cd5749c088f36b413827e667a3f0847cc63132e55c1e2ceb55be82e92e683615caada9861b669bcef6168e32975580bef8063786806ae619249d66dd22aaae23120993825bc96ab20af91f0624e259e09d255e6a8bb)
(pk 9 23 0x7b32df5ed2a6a2333b3b5063d0725aba8a4cd57123231bb16d1b58abb587812984b99daae4724e6337a15a4b38413beb178662413cc555b0ceea59973ec448d568505dba352fa0c35bd23acf13fff984a7b15f6d7825ce0725827b4473476ab86ca3b0991d540317b5a4b4a8beb69275e85be6cd2a80dd5841be93b2b8de231dc49e3df66d4291ad9b35060264b33edcfb1511b34962b9bdba83ff3091f0635457a49068c302bf559247f2b6daf00c22de4785dcc69a6b5258ae6d41965a3aad8ca26f55f691b9a6bc6e5b6d3841259558ed0c5d4052472eba7242683a496eaa30e5f9f39fb6c73f6e3212360de10a846c397315c96e711692310999e8fed2db7bed395693f876c78c91db83cb64be1109b4fe5b8dce3e94978d30bb646e3bfdce555e9c68dca830edd1a2403496166c748f0dca4ec964671d1b9))))
(br 160
(pk 8 22 0x1df3e8d33a7c6ac44abdd52384eeed01c3ebd511d8060287ff11a0a3d772d88d688e1447fb3bf1db1809aad55c3e57a498eea33e1039a6090125a8f61826aeeb6d272138e8edf276c480676aea578c355ed69230e3a30e08c34764e517fbb64261ca48e8d1dd5ac287d22320ff6d76cebdcddb106a0d0a0dcab2721c2e11533b8f286cf3cdc8377a47df81be7eb6dc466711a86350117a369813c1bd4299e30d0ad1c968ef388ead7e2332c287cd)
(br 180
(pk 7 24 0x47b9947ff755f119b34121ae5a8c46030066a839febd2cc44b6bf31b5e2d0275dda8f5f9492d05d95711e6a0e4bed8ce5b7db6d0af3b6f167e42bcb3f7491db4756d92c63bdc4eb14aab769ac337bcc471e23d2690b88ddbdc63b6d2482dbf42de90680616a0ead2cc7c1235479d979daff20b3c38abdd4b6018a47c66093504d7911bb04eb41c59d6bdd250f27)
(br 230
(pk 8 20 0x35a4a3378cc3e6d24bea1c878f37bb1181119dff8c92705a6f5cbfdd8921c2734b6cbc31e6dd4ed337ecaae72c97b7e236309c55377e9a58f1728e99f68f5a9909e62af6a0180a48b28a6f3ec9e3a39d6926daadb4bbdc839549cb7cd33dcf843b8225cd5733d0ec2462343aadbaacb6cd012299a93d68ba8d97ebc2cf98bc77eee7d2470916eb3cdb475cb41bcd6b738aeea96f3f825adeebf737f89304aeb911dba1c42ac94a0a9837242b85c12cf5587c33fe877629c9ceac9ab98e8576d1562a1d445ce0b8ae1dc19bdcda084e11d799e2fcd127cd6147b96bec12ff7649ccc689776cd8bc67891dc7a150e8eaea7fa085a327be47b7b5e49e343eb649d9a0b9b5febf7db5edd1be3ca447755eb9cd2a3ac637)
(pk 9 30 0x2a17b95405a72c2e951d934de41304d4f12131670711a5c1d84cbe68639ee139b60ee0f9b7da52da8e827307e7c8f4276d83bb7c2a73e1dc84d865b6590a84d20e46b6f2d0771c9efaf2499c2eb5d9a4806838cdac8fbb3bb9ae5cabf305a84c82aa5de3a3b6f776fae6da5df36c19db60fcb6dc39f66fd94806d661a91da3bde0ede3998d77ceed7ae59b9525cf7d6e6120d368c3d25509c2ab355e338afb51660d6c4cdc8e82366bd47ae50eabc55e4fe1dc7c6a28b302ed2cd4ba996ccd46da3dbab169126fb9817732d83507357a91d9b6588966a3ac33a541309ca18a9ecd1557d6818e34a6bb32cd0a0d363950f766e7cda319debcb28eb35cdcb4de30ced7519aae01834ce61aaf22ee950ae7aecd0ea90c2a967484cd78e897162b6aea1b55142a90d57918c36bfb323c7741291871d35f9f213b6c5dcc355ecd21373e4fe7b34b909b4fed7fd8b3b51bb3f8ad0d15ea66f2ce4e1b))))))
(pk 0 0 0x0)))))))
(br 102
(br 186
(br 140
(br 155
(pk 8 26 0x29e68ec2ebd535052e675d42d1e882bf57790f52a79d91c66466791f25ca6ebf78cdc27f43abce779a1a1ebedf81fa676cb1be9b2db2018ccedc71a9188f5d1e52dd4141f7b29cb93ccdfb2f52d4d7945c18dd38ccf295347c9677d447a3b837906f68bc4fb1fcc99f66d071e74c15fb9ccdd792c8b6593c334cec03126a583edfa225ec9069a6b9962aed5b2ae1f769dbe41f5b0b4a6a696c4a542abb8c7d1fe7d7e2fbd9a5d9a65c67cf)
(br 161
(pk 7 22 0x10449b05565ecc5432dd34a69ee992c5ea637e5db929bb28312c4b537bdec376ce68b67b12cb7e550915cf9bdf7c04efc99c660f612db350ebf41b67ecd282dd796f8d7a2c2e743a0def0dd4d7da2d7a2a07ce3f23f8b6ae13dcb9f4aba2cb)
(br 120
(pk 5 14 0xf27b76a6d0a35ce837c41a3337ca52cb6bf)
(br 109
(pk 5 17 0x6bebcbbb46ae7bb6855348a4b438f47d0770d44de33)
(pk 9 37 0x32cbe1e07dfbb516f72290506c9327b258f81e7a1051f0f5e8f55a4b2300e5f08a1f9a07ab4c81e037383758427af9e03f5894ef69415a3914ce0d47ab54371d0ad738c963d2fa991ae7c865ee8ca0ead15e676125a0ccc320400afb35a79eca9abc84d0388c066f88e9bd5a141df7ce7a900833a0fd677a1d33abab0ab42d97069d9ae432f4c9e49608bd33bb4cb0f4587bc36bcbeed91466f20245c123ab37a88e7dc603eac81dc33dbd4df8252e76b5e87a3e874585c71d5c19f5ebc5a85dbab3d888d4ba0f0ab59be1f1f63357ae8f4594a1434abc8633bd648d745bd8f7776b46072935c338c8b047a8b5b61ddce6fa43248a9487f9e41234b0f59a712925a4b2c922f83c0388a070dce28f739929535164b23b923505c30f759eefc7b5fec8cd6c996b3da0f68153394719aad571ea15c31ef9d247bb95ee686e1ea34595765a9a4b830672f6ae9a5d5687726326bd59fd26084582e7b86b6c04f41ec1467d839a68cc057770c446add15d0a46e7977aaf725a433d9be156ca0fc86708bb196b20d5cd63e394865343ecb29b06d929abe768aa4883b8d7fe4df17dba6f37f5ccdb5a31cdf7fd)))))
(br 185
(br 112
(br 135
(pk 8 26 0xd1caa675dc1a4a01b99d9d55b0972aded1c7afabaaf41ce7f29aab999dcefb0faf8e6be76ad1280e12c1451df14b9bfd473fb62e5d37cba8e5ea5880e8a197c32d87f42069db65a1730e5aebab8616fd466cad34e4beea0a77c5b531209252f6f12f2264562ecd99eb1387ce6597bdafb17d9c2f596c80c5bfef114d61696d726b5cd34152d5b54becaa4e83955f4faa399c7a1f3b922f8d7e66cdb2fbe6b929145099e0fd33d477538f6ac62e32c569a35f6d91f4af7c6f45e7c75ce62f828bf95268956a72cac4ecb784e19ce89266757561559acf56276028c3d3862b964cf2eae4aa6fd329a261f22a9f5e51850bf64ec5f5c8bfd4b9ca2f8be0a31785fb1671a37)
(pk 8 29 0x34755b9d13ee4d5eb2ac43750cfab255e8572351ee48f65955117d483851bd43a62a99d443c6bc1bb6120dcf0e2cb9c2759adcd254c83f5970e7c2973b65096130f511981e4a5128fa99d14a26a61bc4e787386bd17eb03dac968bda578b173b2db12d75ea9ee9625785f772eebe7af3a7164ed7a5ef343b5cde70c456fa1e9c16d0ccb1962b87c6a767b754dd5970e99adcc046aa187c244a76875b045a74387d59ac2fe724366a26ea2b508ccb2d1ca76729fab366b19bd82ade6efd07dd92fcd7c35f5d39bcecdde672d3335c4afe3df3d0e658bd15e70d7d4ab70e9b669bef0487cce76457d83d2ed633559e8aa43d33ef312da73b654b155ace63d7b7d1ec340d9201731ed58b2ec5b6f6abe781ee7947b2afa826868742a3))
(br 120
(pk 8 24 0xa51a86578bf950ec2026f3b2c69c952f43464257e3868f73bc94e5722ed99c12ec8f466591f16bf43ad9ea8b16e154e875e826afed23d11939258ef5d96ee7a921a31e69c657e7b33dd4ecdeef88c97d658fde673b5a86d42528cdc30cf2a4a0c1a6716c8f992fba297632bf0266b8b22feb8d75b799750c886b16524b5e996bf43ec82f999725fc9bccf88ec432b2bf5ea1ca4eceda7f78971c8573d589c3c2832eb65ce7319f5eb8b37f651be266bbf14a673db987d4fea35afde96249ab3ef2fd962fd2c83f6cb6e4d0791423ef7ab5e894f0e5b62ffa99a607be48d7c033b43a8b9a9c650a8b5f997af)
(br 117
(pk 6 20 0x195e6fa73921f2997a5c7a4b3287a4e1dd373f58af1985a4b0694a9387cab7e7d32e75249c52d5c19ce14d61fd229ad89)
(pk 9 29 0xe33e8483cf59471c86e6c26b53977aa14f5e75f9f690c68fad19bdcf118920c7baf11bee90bddf93ee84bf7d1eb49ed4da11d89b11edf5af096857fb2b2a72da88c97e2492992aaf5e54415b755b657df32455e9bcf6e76857fcc6f830f9c3a725cded0a899cf6a7d220d0a2bb4281d62bc5acf6bf7369590f91fd11878b6eee4bf7da225b95894a2f53b49da6743e6f43a86d75eb9db2e797c25f74d06e8ae94694efe90db2b22feb3ea4b9ef5c15cd91f8b8b26622726e53797eec2f1162ecdb23918ca8617dfa4e2cee9bee3539b1d4df7972e1d594de4fb1355849d83def73db22f33d0ea407dca8a5916018f95fcefb99651612ea809d88dd77cf6b9563be78a8a69aa2d0e3b45c1ad8ef427db7cd25b4943a0c6a8b50d4ee7f7944045ebc4b64b5ac2bf38a5bee64bca5135fdee7a151690caba19ef4ba2d1ea7026bfab46950e9a5b126f81fd51e8ee55fd19cc9ef43af4cf45be83d4e6f095694a35fc9ef6ffd9f69a1679f4237bb4198bbee3c09dd70cef9e7b2239fcde4f7eb25a1d18a6b9c66c47d993b5fa3d0e8b07a9ab6fa7d1953a9a675f9ecde77ef39ef7ab5491677564bd9ed))))
(br 221
(br 135
(pk 9 26 0xe6d62fc7f07dac7a1e65b9d30b7a514113db12e6f40fed03d7f242d87e50f75e2fee78619623c38b03fa4134fde3991015eb86cabf2f04a320a1f22b2844f5cf8bdead96bcf7f30af5a0f79c5799e1d54305db2ad07eb9cda7b4651f8d591cc7f3bd0522b49bc665516c1e3e2e79a95c30955df57a5246be730f0f1f22b980b42c2d9068bc22cb0afc300d2698bff6118302abeab8099e01b8e0da18ded202c2d0a0c1a3d0780692b60a82ab62f19b980a4a8689996a0ccb7d7dee9baa1a0fb48cfa9222cb94f094cbc9755fb5065fd45eacbcc252fede7b0a2480e4261bae4e355cad530f386b303cae6f06e0dfec1e7a4933cbd643d29f0cbed7d580384a3e2138985aa4716c4a4d5c9addf1e8aab304966f7b7be824bcd60400f2fcc4632e3be03f0c93689318287b95d7cd)
(br 155
(pk 7 22 0x1da5b1b32ac187ca75af507bb5a11651e699a5e39f34de0196cccedbf12f06668fbd8a79a5b73d1ef2bf1791ebc70e0d4d96731e8fe068b77fd6795237fbc668687df6f79bc53cd23228f297939de47a51d788069747f68cd1f7b32c0d3b47c7a2f795bd2259cf345e5b4f)
(pk 9 28 0x837d279df6bd78a146fcd414dd55c4a1a569c745ae4b0fe3ef3daf9bbae3a3c66e7d4c572947afbd1659b5cef89564b11fc7a38c892c2f8ff2e5125bea7bd89257bf3d6e4497aa0aa2f6d20d3747aedfd61654193c034380a3d1913531ec7c052e832fa9289cc7f37a863525ae43e5f1e9ce991a3d6cd79cc7b9a5b231c744a6ac22b4bdbed7f56b09b1da3947037d5db6571d0ad75e9962f2da3c2399d515ebeaac3ecb7e4f0f1ed050685aad490fa0df585ccfb726f53496a2f5278028c8a513da7a2641fd37b9845220ff5054fbc33768fd9f4962bf3e6944fb845f875e8f6ad7e5583cb6cb20d4c65d5a9550b372d7a9a8b37c3ebd73dc7166999e0bb9c465691b9ca547bb6e7f5af535f01e8f5db207f69bc7ddd198341ebf5354c71b7fbc0f7abe955945ee61f27a9a6f7b35b9ef7b5daf02ff54cf6225f525ca993da5433d91beeace706b9ebd7c5ae92f7bb68991a5d4c7a5ea7a9a5edfca594fbccdeab8311a5906b63dff54daef8a48cc047a970cdeb5ac24bdfc4b82853ae26415bcade620ba3a0f2975467c40dfa9e3ff9)))
(br 113
(br 112
(pk 8 26 0x162152a77755f7f864958ee88dbbf513616533a8a5fded77b0c915c6419da8e07c3c94930e0225d3106a075155cc88a6bcc92b66f1afc338d9b379d9130f62e0287ab1f6bd327b26d9e97ad6779bd7f6900ccf28e46e7aae5b3b7bcab8789115134bbd5cc24de52a157afba699503a0a83195b1c7a55e26f6153780824e32da9a0f450375bb6f5386b267af4bc2f25cd61e89ac43e07faf0c0f1270d0a0f1aa2a1ce192e5d59c3c478f4e2cc6f03ef5c3b112a9a69c5cd95b02a8ad937c4a8dfb0ab996c75143be2d6e72415079ec04deca6fb8c07996b055c7a71129433a162e0b9bf2e7d9e8654f57ce4b)
(br 105
(pk 7 20 0x4fbd25ec969eff899e41f1c05850e3df0c3bf7b8e8b33efd1e3d32d29286873b07907ed5906a539a894aab9475d4a505db41da5eff2559909303b87ba856b80803d267295c709166fc647a528b25eb)
(pk 9 28 0xd716daefa8dbe7684d7f7962cf35da1a19ade5d9e5657a7900ebd0ceb83ecb5f78e79ea9a4d9a1cea9a9e62cd92cc0e44d1ad933e0fac8f5f424d7e55bc31152c321b3f3060965e7825cf2583d4efa53bb70e3c73f2f66bb178219cb602dd17fd9ecfbcdac830b584efca5cf537a9df5ad2ea47c6adce1c5b1205d566773486bf845d8f743539f4a7d67b73afd56e199db232d0b948d426097e52bf8a8a65c823509bd09cc3fbce6121f379efa734fd04b675c33df943ab8c1ebfab4cb074469f78d1f4879ed5a73a3dad1762e6870670fc356791273098304a4b5ab54e6ba9d6e88170faafec91ceefdc333af46cd0e8b647733dfce44efe7b091ef3deee93df2ee3a3ca4bdb120fd41ab7424b289a16738d2189c8557f378af76c4129a267ca89a5c97cf39c8b832941407f98539ebaf4bd12d28204fda2697e781f0e3bfa2d9ef4273097a953fbb792907e09469c8287a1ca755c4c1f55bcb9a9cb397f792c3c69a5e8b7062dc7b9dae09596857e1aa90bf9e3ec24efcb9ea2d096f4809fbb142eb7d2145ba71fc7704aba9daed66429aa79ef6a5)))
(br 212
(br 135
(pk 8 25 0x115ff348c3e71a5cbfaf43e6f38c7a3922b2a2d663d2c8dcb2427269ce2a72d976ca3dc30f6fe756c48d0ce80745fd99a5718a2fc143d3375c3e591df81c53b8ceec04570575bbf862e50943f0539a322dc82fa2b6415e1e6be80a4b2a5b396b7d62bf9dfbcbd3ec7a3be038c57bc37d70122a9d17565e97298aaf865b7bd16cb2e43d2bb5f7e3ed96a437f3414fd8a5bf26e2e7dcb99b956bccd3d3171d55a66bbe29cbe9753d72915cdf989ecd2f273de2af77f643295e76bbc9a2855a272d7b3fbde599c677cc541456928f4b3bfc1)
(pk 9 24 0x38f344441c5d488a370ab2ab15f92d051c68746007f7ac88ee47a16708947b4b4132a7aed949ce5cde588119ced5bad4ebd738bccb77c59162ce8c3de6c1441a9562d798a2f3379c77eac763707aef8c58258df889ac0972a428f06de06e831ca0a286777c83569e55b2c227ae75f76cced70aafd567194a65b9e2afcd35a32c457739be52d76caac07157a7a0bf61bf0482cd2341c8213f3457c5c0793562bf13d97effa3c99c3ee795506a64b55b9afd62ed2e3d5c996b62911669adf1103eb9725a317947539bc51e0a76655f53c51fdecb7f0728c96be5d49cdf1186faee7208edaa97f01eb5b39c55b2b10074c4625a987d2773f9cb63150541e0c7da0e6b8e82bb68f2ca997afc2ca0e6a9b2c59237b0f5accee796c3fa139e5f5232c5fef0bce6e3655a84370fafe5fcf4ef91a0a677617903bb4ba789))
(br 117
(pk 7 26 0x3ded64b5200c89bc76616bed067bc7d5a3d7d6bc665573cb64f66aa101cafc3d247aa4e199568cc04f7fa81eaa1ed58a54a29fa0ca953d7b9e5b6693c3c46b5252b5e4f1fcbf7a87f7dbde55558ca0bb148973)
(br 239
(br 80
(pk 8 33 0x1e2da8e6f12674c55716c3cb560be9d83946e625f35f4ee480fdd1dcfb06a1801e0ecb8607f91e824cd20b5e6cdc738fcd43468f436637d76c974cbe4039c75aae770c6cb9d66c12dc0ebe19d1335e5d95b246d0a8707de2a12370c66bb8f4a56bf9e6699b2e026f5b655e88cd7a52839f251462f7d44c947990764f2b65aae72263b9db2b8756167ef669d9c6e71eac8a44aadb866bf91fd0506e01fd4416c84afe71aee0d013294ec176ebdea4ae0e3d7820f18a92f50dc21301341a86ad15ec5f5dce5c5092f16491fccfb863d415cf6fafc2ab1)
(br 95
(pk 7 30 0x4e758cd94de898bcef9133d4b94df7994d98c9af7bd0556892884bea30fe5ea59061d7c1a194644a77c2d49c662be5d7dc32373c9216c516bf2f6e4d7ae52774bf760f7e92c66691223970ab7594ef9e2a9460947c9bc5e2f913d87f0f7c3e46050e76692f8942d31db824bf96555c2d25f494e15727bc4a1dba766f58d3a0c87ab)
(br 170
(pk 0 0 0x0)
(br 107
(pk 3 4 0x792dd31fd0ebd)
(br 124
(pk 7 27 0x6e81f9a7685515b68284a650f03c0fcd971df415f5cdf7eace25d59b1373a2ca6b26f25cbc047a6527970e43aa9a59b2aad733bea27658e82adb01378d556edbca78be98a4152cf7ae3da3)
(pk 9 27 0x67a68776cdf45b9d3da350a33e33d3ad809db79ca7937dc4025fe728a157a12a74f1fc90e08a7079e1539e279a40328e4f129746bd5394e081ff44797342c8904b292eef9da35e9ce65f54d5155853d687977d2355a599df33b5efa6404de2bc32191207aad1b5e6f89893467b6c6299518b2e250af1dfde021d55ad79be9a19dad19be88e32a10629917a3de401fdf2696697ca2ac0306aae6f0f8884e956a99ec10af3db29d8bc46643ebd2550acda8aae0c2f7dac3c5e51c8c509b980e932ebb855f13934fb8b963adb3b1099f57aad7df6cebb642651d85acee4d12bbe6f06557e50a729e26f76dc335eed9783e892eb31941ca8e6fa2e957756b969da4966d083c3ba26fa97a68ef9ee695a23caf0b4265c9771857a8e79026f3ca79a5adf57b1314fa7de49aec4bf9ca0897e5c1afbe01b99bdf405250ae18753b3899ca56bcc8fe25c7f793ce523de56c0446aae72db8224383a11a38be5c483fde8123f8f84fa2defa963439a82f20f5316cd6c2fbe5db535313d88f345e0f4b1944cb305d7))))))
(pk 9 34 0xbd17c7c71a79540e0209255dcd7b66b4b33787bc3d95095ecb8f6fe8281f945f53a22eb2b5e51c5f9e538b82dd3de021222a71fd621513c2404ed0a6f5eaae922941a61f04f3ca6e19c54dcd6c8cdce2f155e798a68deccdb153be94c24f62f19a1cdef2e753a157a8b5f35ca7e1b9d19adb35db31e8d2e99e53467135db2be4625f8b1b262fae5d19afebc7653c630e4865b8529d0a2bb654812bea196d0acb4d7ac5aefa2229d93893cdfbd29f38bd2bb65a10b4a47a337d23469750f7e3f9b22b9757f0b69d057d16de13126f96c8c670d17c894d49db3307ec4d2de02698d28e529c4168ad8cdf50e9e3f8cea70695548e8287b9e510907a357a2deb975b2285f60854415cd4c9f95cd542963865b2a8f5070919a1df59b21406743dcf308ffce534623767973c79954a58a7cd2f3dc19a5ef37966bfbd505568060267a141a8b2169d7a156ea0d62bf321eb173363d18add6c83c7202682bd4a50aac7ed5659))))))))
(br 120
(br 139
(br 170
(pk 7 20 0x2c876d1eb971c3975b16e9d9b22d4cc2b362bf22d064584c1c73e1a765297b4b1539654daf0c7978e94d48ada641f585af458c748d95295f93c16e5fd592d9c4bebf47b75954d2e765227a3294d26661d782d7ae31bba4ed76ca49d6fa330dcba5d466b62ca7b5e53bf0b67b2209a6a78e949789369bb5164f05d1)
(pk 9 26 0x25dac50d6f1738adca6967b2941b75ef356971c24ba8312c5ef653a28f61739499e009125af404da51635ed2992e4b5f09ccf47db9ce9e259a57c2cd2094e212e3afb9efe13a3ccf05a899906e1a99869c6673d10cd2ca7ac5f0b12d4a618f5bd930a896def3765c677e6b92d2e528cb31e813c904e5e23d7414dd598be02448f8308cf7492ccf6c8b2d9d653e706b4d48a50653e7c3af17d161efa371d268f7d7ac9be69b127bde03f45b28d33dcd94b588e4e25f24bdefcc30713d7f74a89c91dc72ccbfd7896c3149db09ee04f45b330737a2b4f564222ce1ed04564b61c949be37165ec45d60f7dc96d6b17694a0c4466d7a316476be13fd16c24c21e201f72c9452c0267bb13e487c47ac8f0b83da6f7068c77b16fb4a473d3dd1856ced9c6899f0623569d80b5af80db2c54b6b2c87513e4d19a5f6447f75cbfb595b1dcb27))
(br 109
(pk 8 26 0x162b6c663d17f5991784bc37de97694f5a538f3398799271133a3f297f569752c4b0b0ca94a667229662f199a8647a8f766119d2c5e0b3b47a4a784b22e3d125a9bb6e61f07d3cce4576c74b32af25a5d0ccbcad3d1c7d3ac4b5d9b21624258bd13a6bfbed951a1d59b4904a5e71b999d1e2bbb52187546a4ac416647b1639d276b61a7497339e51e94e5e7b8f9d93c168b8525c37ec92ced941632d68b2ed307c9ca151b7e1af865f00d62e635419674c9692ca7665acd8f4668f05c39243ee6778085e5d694b834043ee1fb94f84ce113329f58445f161ab2f6985d8be161783d4e9e29f870fea0869b5a3)
(pk 8 23 0x1249d70f7d5b2f6fa9202676b8bdc74782f7b7abb5905e479ca6bab4d385f94fa3b7b38889141cb3e53dfd945bec8952fce8479c8d1a966cb9df4e31e91a9f98035d47ae6921f71c352f55c45f4badd236b4380ebc468db1b37a1bebce2fb58bd5c74942a9193b439c8d8b4fab5c72d075fd64a4df0cb2d964e7a99fbf14e88cdcc1dd7d0622e19be8cc232336b1acf687f515d7ec2e75bb5c66994e3293a35ce8f3d8aed76f8e1eb4659cb8be5924eb9bc3e32e7295382e8337d7b9b399af4e769e6ea9ce25bafb99edce27dfa894ecfbc4796dbd82495c342a58968752e741c642c5324fa44e5949e8bf79ef08f693e5cbf461d4ed6fa346cfbf5c7a0b6bd6227)))
(br 174
(br 98
(br 140
(pk 8 31 0x532154d7524be8b0ba8b13045f4b39ae442ec126ac28f0e6ce76d39b0e73455fd4338dcbcd45a3ddb7c55a5b614ba4aae01895a4667d870269520ba9686eb7515b62555e6a099335163e1cc038eb9c243eb7515b79a5287d6048a9dc4ed656fd2e8269c142b675cfc805ad561f45a15e5f7dca667a49d87ce1adb5974a73155b74422de2cbbf5f687bf1054ca772250652e7490102ff465855685658b6fe9e758be25ccb68741a3)
(pk 9 24 0x764ba215feefa5fb928e91090a376b86ab6467545f23d4d10eebf822d8efdeac83e43eb3c10917daf455ae6832d9d8c75fbdfecd773e93af56e4b6eaad4cc3ee871ab5e69eeb202d12fbe403069a6aee717e98bf06e67dab3756cec966165afc253e85e64af37914ec97b751b920c250374b51de7c8a972cccaad04336ea272ddb3ba1c6a4bcd0490999c96f75dcb1d6eab7337be9da279b617cedcfcb9bcce4518ed08c8bf06b97b9737e20a35b2dda5cb4b25eacab3b5b32af4b2c7973e6f613b70dcf04248356e631d065b5fbdfed9b6dab5df175ce64256f9a35458647201a4a3caa167dd7cf7fb20fc9e6fc8fab096b0fbad9f70e0d444ddbfb9462f51ee58932d2c4b2fbebcafddb55a884c12e401aaebaafa5c64ed6cc35dd1f62fdc214b32c8b830a9be46fb1975687537f))
(br 178
(pk 8 28 0x2a21e5dd99a597b88557db3bc2d243ba957f3e097b0cb76abb5aa813ee16b59de01e5525850e022ea02461ae5a4b9ff6fe035573780dfdf4c8a6b70ce1ac355ecad69e490cdf0b28c12f64b29768ab9f7f0e432cf9fcfa090ccba48ecff7f8d0824b67fa326587cde5558e06acc8a7d7b8274b34ec8a151dab966fd19f4dee1519a496d182412e7a37b1199a27d11e696c65cbd71184666d3129700ccae943808275dfc3ed722967131ee2ce9166eaab8955a1c033356c13ad2584f7fa47eb8c369020ab4d9a2a9279bf655c72daac27438ae8529417692c18b80e255fa4774a55e83654779a5b76eb8038af21893aeed25e6ce7cc300d132aafe52f7795cafddab7358a908cd7689a28cd2ab16c4be9da8990f)
(pk 9 28 0xb9532ad1996093b76b9a51b6c7bf70474448066f17869f696809750f92ccb2af4138ab4ce8761559edacde03a409fbe5826fe5cb42195580b5aaeeda19d49fb17f3e73d49a424e5a379705aedad4042f34ad868b6cee7dee06d5cfb1c8cf56520faa94cb6d6cb08d579af62da0d863ca647e43c121999dcf8d56abd5bb352ee194c2eab8060d825223321966e12db7110b4ee524cde788fe70e73bd8b6cd1f22d96161adecbbf373808bc6630d0cc81f7b9a55ec20d47a480b9a311b369b9ddaf7684e7322bac897cd5ebc956ace70e35f35c347aad0eb62e919c7eca57e6165a2c50d851e22ed593d8efc599ebd7da0d4464164b1c734cd872911df9976e32e433b415ec483466788446b766ce22bcc4a77ee7111976ac9db56558592cd0ada4322d9616fb61c2f04823ad1a482dec4209ba94f8e02e60beb3065b49016b6879c5929a3735b991c708373b2ffd7d9cdadcb44dee81d6efb3b50e1ce1a0c65f6df3eb9d5825ce7132ddaab39e1ef412474736fe559ecbe3d82d2e6701cd793b2276e590f96d7fcf15)))
(br 180
(br 123
(pk 8 25 0x1b2925fcd6539e76e99bd1e76832a13aaed057dc5772d4dd92f8585fe7b865fcbdb22a6be6f35cb33ec5fde7bfc94eac366f7c867befc5fb35efd9795caacbe25b73b4272fae556838b20e144c698799af7b5e08be65716b82dee8b71c2a71ae54d564b5fa90bfcd566ba68c7d4535ced573bd0a31c96f7d2ad5c97d25e5067b87954de7bd3d4cfa5f0ab967155b8e6f228befbcf279da998f192530fcd939245e0974aeaeaf0ea138ae1699ecdb96d913e4be8bd6ec5f35e422894ce46e199ec5fdef2853644fda0f2fc4a5f5ab29ef2f2783d0b7f35ee47702de4ed1f60a911428c7058777be956b29daa68c9ee3b985556495587efd062787ccf2fbeadd277ba0dcc25db9a41a2c445e5f7923b9f5)
(br 117
(pk 8 22 0x530f01a24f7f3539270f3b350481aab947ba8ccecbdb2298c9159417755b3de62f75822d8ea5353a4e2a0b5a7bafbca66cc2fb94950c11f7debb465c3058ee294b1ee32a77d8ddc305a86bd7692caa25c138f345c87a9a93a473ba81f72530a53d586bcf056d50beae384efaed1db4dd90ea0b29075e7afed78caada4965342bc3106165232196bfa25d381bcc5f7229bcec18b149ce1e05fe94e9e4b7b90554257a9bd7e7692ca80ca66a7d19e1b5b9e1)
(br 111
(br 213
(pk 8 25 0x538b9491f2716ebb4222745b9ebf8753df9b1945ea57c93e689f255607a4e6913ce9da5430a0ea0f133fd14da7d4276567c6691b4adb76d4dbe5537b96b60927a4beb35cf55afe67d5714d35febc791cfaf49a81d78afef3565364b37e9df73d7ea6c25b19f12162329b5a51d241fd223cd954f52f2b7e82682ced9be9e1d41ecabfda8447d67096527bd41eb75f878957da792d8d59f35fdfb24911ada2c1aab83d6ec2fa1f6c8bc3552a74b)
(pk 9 23 0x1cb7680f2796a8bc45be452513caa078f9d70f834edb2abca39bc8b2702e035e5b38bb965f531be9bae49c758f3659f02764693b55f2776915484fe5c59db7f3dea76e93c85495f532db37d45b6d8b8bbb692610a51afbde4ff51c71674fe49aadfa7f0abe9a4e4487eacb84cc5c7524dbfda832125211d5fd49299799f0f1d782a93d78afe675b06a49da36b1787d4efa0bb64a52c1296c1a16a4b0aaf279d875535565f16c9eab33ead66c67f512a98671ecd3eafebd7f6b0b078ad5c6cd757bec9ea613a18adb568947d5a91ea6ca38c86bfeaada69cb7955b35d5fae5b92aab09d9aa6e799f17a3f5e0aef55f0796d56a84fb2973ccdf6ad4375312b7c6ba3c4a6c70f1279508ae56a9d916ba49e462d7d4c36b83d6db7d9412231930ed69a76986f5939f7cb157dbb217d18494f95dad956a93e8a4499dea8d22aff5f8b8be38f5e30f966f8586a13c4ad6c216a314d019aad83524250f04db8bdf5b21f5394a586416b715d4d218b696f2ed5a9b2a6ad521a9fa9496aedf796abf171d))
(br 112
(pk 8 28 0x939ae4f557a82bccd7128c897a94aabb5099d579dad45394299e7bf362f4d24538fb99c52466fa6717d4cdf496cc290a9e29ad892ae5b06a4b9b36fbaf750b603f5d1bed556e07c29d9cced75fa7dc90934dadb2aacdb9fbcd466d188c48588fb41dbeaaa32e79a36acab2ff3c531573ce2856bf9c672d57f0f414a6e5058e7a733b2b59182dcb6962fea6f28e7607a789e2553aa8a75342a0ac5c95979817cfc20d7e95ba9a139c5f6831b86448370dbaa8655f9e6797ddad738dc32f06a094ae6b1a8abe9f75d9b46710ead9550d74287c1d3b9daf2985b9e96bd)
(pk 9 31 0x2b3a2284d32198e845ee5ead5fddb653b0f99caabf6b5b5b869cfc91a2ffa3b31eabf3492addad7f32edbe82de449c32b3b27425d43c5d5ee5e0a8799dc3830641e3773af9e4cf523dcd7be8599e62ef7525bbf539ba5b850a6fc54276b9245f0617b7c1e5f35398c8643df4a708fa0bbf3ea90784e6fb5d06a72fb9da50a96095d43ed65f9a93df4f7bd93845997392f2522507a0cdf0975d4e5f49eacf2120d75fcccf38a4e0f259ba2a765b2989cf31e226ea937d065f1955a3348d212ad37d310eb17c322cd4930ad71494e4fb657bca525573b23e0cbc195b2af5671afea396d89c121e699399708e7568c1255fabde76d24596c2ca7939ad19ef23d704f0be43242bcb0aea1f29f4e5af4d0bdbe192bcd39bf94d67c13a52724ef7b483c24df718a6bdf95a5348a96b1d0caadcdc309c25d5684a56e931e7bd568cab2156cdf0b251aeb6964797eed2556ca25a3c6a7191f31d979b23e79d3cfed)))))
(br 192
(br 98
(pk 8 25 0x73e82894fb3ed053225d74b8542210a2c2a656425334b282e5a3573e58e83d755d85df24e19eb8939f669e7edfc3273f9b6e73d72e380b984e923239fade609ae25568c4638fea9ae7a9c8a8b29a2549f445fd0119b0918bd0ee79adf99a5ca92b4c7148965882596b37a5d9a37fdf1917f3e06c9292e6fc52cb3ed1425d85e138957e1246f3244a2f33caa12e75387c578337f4c47065f559254d960979558ccbe763246a42319bff3b973c3b2f6b5b2afec70fe84e68facd50cb7c3c287f7)
(pk 9 24 0x1da6aee48cabbf27db51a4ecb6edf2c261692fe57dc2fa4eb5aa8e7d768b4351d9dbefe4665f526b4f0ea61c92faf51353b2a0283068c327b9e02edfa491d475abbe16f2abd73a9c1a51d137b93d7eb93360c8e1c6557c48f7b2bee765b1d89164cc056a5e668bd753df6ac2873c9d834e3fa3dfe7b483b9559e6fcfaf7927bcec4eebaaf4ef986ab5ca1c5eb597342b71a24b872e5251dda53e92f8be8cc855f6a9718e4b43e5a80a32acf6bf2cad4aa1f5385bd62507ee23692af4185abab0c5d44bdee4e1a9c0ba9eb1788efcd75b14d6d7cc88d5aa4470e4a7bc49bfc584a4b4cc2fba84b85f5962ffde7bd1ea6cd125b3b1257c1276fb513116d5063327aad4d21a4fbc4af2f6154efdef3846b80c15a9151eed3ec970cc924f224be3235fdee7bc82ea705487638da42abd7394776e6fbd06b1129a192e1ae4b70e14f6ddab50135c2ad666da4a3a0caaab58fbca6f3d2482f9fa16cb282d29f84e5c4c6beb19994727104c957a0a16afc8af246baa0cf64f43e5))
(br 170
(br 153
(pk 7 24 0x215f642631d05a13dc661276855a99f6e7be9ad6797be2c8b321142bca90efdfda2941bf026ea41c5ad9eebaa2d965a9cebf2d990560ee4122f96e4c741769e994f1d29eea4b48f7a7e1be91dd67682edcd76976554d72d7576cdf379efed6e94b4beb59ef31dc714c58eefced82b51d89685ec40eed4e6f794f)
(br 165
(pk 7 27 0x1550734a4cdd6411205927b59a22bf235693dc742bd9059aa388fb506e39c5ee556728eb12294de76a15f949625565b349e68ef687ab0abd63c3d92087ce327ab457b50a3ca42492f66a2966a3d77208faac1fd97baf8f67bd96cd150bb94fbe0f922c9e45fbd6afb2d448c88b057f768be839ab208c17e46444770f97d0619cd37ca4cbb9)
(pk 9 26 0x1054bb793be3087a0995765f7976c8a77eae07c91d8683fee6f5fc8c12bce1415534a097d9c24ed84b34de67b50f24a73ac9e7b40ffb32c6a66c13cbb2e5e5487c41e6b3aaf848a5f15f4ee3a9d6eab92d22f748be184afc8cc73daf5e4b1593b43ab43bf79eff253e6943462366c90b61e67b4cd12f9a1e8b32cb24517ff7912d9d8b3e55a87a632c65bb6a7ed3751ab59a5b820796df635236ca2ca7591644a1d5a7682be534a4ed5a3521340e87458b665b34b2873da2cee4915e6e444e49ecedb3cf30a07b2cf25391ed7ccead3df9a6efd8969922e9ced8711ad97e8b55ca6a465e708a4f2ef4fbeb34bb47bc3c7be5e08c81ecb0694d4baf7cb3f94e6219b108595cd03ee40f15d6793341aacde5b338580b20f92ae638cd4e18f563dec96f0907509874906cb094f)))
(br 140
(pk 4 9 0xb641f2be0f49792299cb64f153b)
(br 178
(pk 9 22 0xf755cab8497615f955c1328ebc4665f767bdbc1fb57934b3ab433bb4611878c728e58e9e2ad655cf99f580f89c142d99f59dbdcc32e6f0faeaa75aa3cc85f996ed052c9bcceedd5d24c3694f164d68c7b3b3dff7cc57692d7f5ca0af276d050f2af32d7547891627bc1ed282a4ac73352474b1c8c519f96ad7b8b23b871519600f9ad276ad3de0f8348e2af057bce372d6ab92f57e2ac212f73b63cb58265e5401d18bb41e2a813738896449b9a4f76c1b5ae465e4255a5270d2f5c3db7cb7297b954628e42ad6120e7cafc491528ef2e7ac86719e48e5eee58772cc15728c8f19e0aabb49473b2d7b6f718a41796bd568b5cd14749824b295683de75c314461e2ad923ee4cba6b2a15e7ca3b4924d9820f28e1e2b118e76fddade46424a56a25df905a53dcec9632d6685ada509ed03c841dd64cb61fd)
(br 86
(pk 7 21 0x7973e41ad7bc5e92ca93c4f7b0a92f9a3be96592ae91d67dc9ea7418bd6a1e4b35bdcc512e8c62bdeef836c3be8e2d727bc9f4d0ce8c49ef523ddb3ad1e07f4e115ead2ae1e9225b6a6401c55edffb1194e64256ab9295346299928ec9f05)
(br 82
(pk 8 21 0x164ce1291789f1e7b7bd7a17c48bdcf92ca5ba7bdee2ca7871ed9aad39f32a70c8b4338412efa1c2bc8a4be953a0c245efb0f04a792c72147c203d7eef25f3da266f27848a9ee87d42829eec31e5d978a3c93c9d9bdac27e9cb3793eae30fb9d8969e12ad44d576b0d094c289bdde496829bf5aae18e9e3bfa2f4909d27bda5ad0e29faf720bd845644a4b1dc19eeb6258bd273473f04becd654c99dfc7b55d7e92c2326599c228ce9438bc4592678241afdf633c15597c3532d565360fbc2f295ee5509698f35d38efcb92f0e20fbd6c8264ab20fbdf5270bb0bd567b17fe8bea6b476d2fb53073ef61129098cac913412097884979a4b8bc8ad272e487d3edb)
(pk 8 24 0x62cbadd4e7bccbc8bd256a32cccf7e68252cf7ac72af0643f2e924bc219a78977f23484d5a55e1e07dc81f0e1543cb74dac97f722a9aed1df8b4616a0c2aeb1f35fdad4d65e6eb78efc93390e6627ae4b6b512197a4aa3525ad52444beb9235256b48494d39acb2bf2932dda6f33957ad51eba92e4b87e117a49925c9e5a88b69b592ab9169eeda2649f720d2c937bf424b6a6250b22dc7bb06996e194b9c6619d3aaeed02d76f612dd459925e3dfe8ed64b6690ff2293dc5fef25d0e8c76f632fa6f16fc835576916c3d27584f8b3b6696df6528713dbc4b973efb8ef59ef131669c4f3b08f95f96c97ed13e4aae1e493e8799c37f15)))))))))))
(br 120
(br 139
(br 115
(pk 8 25 0xc20b54faee182e6d37c3f06e465d33eb9ae9cb329f09c76dd234d3bb76ceda9c9f3513f0612812b410c775cefe852ba017dba92cd7f72f12c61ca8bcba77ae6f4f1ba52d722c4c271fbeba50fd6625e135dc02da05d5ababe216a0c94de6e8cc2736bea0d1de73969f1ac08cd75086b770c8f496f1f166136b02ff49f37c0bb39bc04664f1f0fd4ecab36bf966fbef06bf54e2f1b7df3bccf6e0de7f08c8605dbd06697d011ffb9ee1b47ac51067a9773a2ce2953363dd70d4a1976ddcf622a725fedc36f8bdc5e976c5e581a8f05df11f86dd24a2f1c9f45f84c2a72df772c442d62f6922e41fb8bbae41c58727be2f8fc63baa1b974e24aa0dae4e43506c8a3fde3393e4131f59)
(pk 8 30 0x6c9f63c5e96a997dd44b6864bec896998263a530b29fc40ccaf476f417f49e1ac58b35fc8b27cf51d293e2a1e6c4e7c5136cbe805f5b37a7e7d17a5df9c41f1e808bcec9e52dd45b3c4f9751676611f7ab75fd247bec194d1f4e5e94338fd17d88a51edf0d99b31fae25a2f9c27809e9fd95c132e87cce5ffc45092a6f58b874d16d2fa7aa7c6665a09f8ea741b378447b75c3d92cd626d1f6fdae5e10ccf53b0fbc366e66bfd36a48da45f30b38bfa2739c1bde47a7a322d4ebd50ccf2cc7ab73862303114aea58435f19fce2fee84ee3eb12e09d43377e9abd7549733d39b8cfbef1f57c6d068d7ae388dae0bf3b64e70091a6458d4bc478a53f05f9cbe1b09d7ab76770e5436c9c46a5db159))
(br 115
(br 153
(pk 7 20 0xb7d8acb76cca96026d02eb7d25698f161646cdf1e8e46d2723099efeba894994966be98e8c2716024ee45a3bea1d98351ad6a69be5d7bc3395445392527832ef15b3414b372dba4fae89dc2d6c571da404a546fe44ca725c6d8cbde3d2976ccb0922fe93da40d0375)
(br 104
(pk 8 25 0x84fe3c891f1ae743677c6bae8b41bb60967085db280b091e011fb2b79af06b668b3b32f99ae5cc251e69e128f4cb3be833bc2d00d940584aba7d2f1d1d94f9849a63db41eeb9df6561016b36a5dcccc35523697fa270e2cd3ad2e6927d9c6651cd8844aae833e9a2831128e778a7704d25a16b96939b57f4b84c74a2eca27b92a0ddb0d9967b90a3a6f3bc26551efbe8b229463a9f4e1094cdf3122cba3fd75dc4fc68f4532146a09bdeca3e1b30fdbdcdad272919a626d115dfd)
(pk 9 25 0x658b54a4cb37d4d06e925e98cb3307d3e13e3fd28e99c2d1235197cc4fc1897c2d212e376c37f5e88df1fa3513459a7ddb14a5ccef9b5c51bd4e25ad14e53ebb279442544d53fb62b9dd5369fd3288fdad624f66c2d148b32c9f04e95d4ce019adc3971962d197571679dccb66dd2c9964fc18254c6a0b806448dc217f35e6044779b5d44a5ee766952776c2dd8a29dd413c1300c64ec66023e234b37f899ae3f7322a2d5a1b7b9d8edb513fa1754b7e9acc768e33128b2d7e66bd124f2e06eb54531e289fbf84477c6e98a7cddb2624ad2a2168fc2cfaa4591f3ec4c2eeb9c3a653e7298d9bec79b5cc13ac89ea9eb5d4d5310b3653c77487f051b30861ec787f270bba4a4cc3da21fb2d358135d050135418ba2d226a23d0166eea10b4974ed13fa7d0119b5b8e2847aa7e61287bae357baaea61e9f914d212abb5b96e6831aa8e12d68037f8e9aee3e54f889fbc25c7655ddcc9f369144a0b4613ff13b267749cc35127a1a915387cd24a09bf84759ef3f595f)))
(br 99
(pk 0 0 0x0)
(br 100
(pk 8 25 0x474121f65730fc4324f1ed2cb299d80b296e65a5270facc457fd10cc694c61358b6a9b4e2546b29752c6599be86708654cb285d614b2e484b42d3a3d47861fb5a3acd84ee9c347be948cb757c29a9511b7dd1d1bece0247678cfc3a746c3f36e99c047ec2fa1f8f8497bad1a42e2e1759fcee29317328f7372dd54b95e0dafe5bb3ed63901cd35d762f4fdd5a68cfa5e8635a975421a3ced2c6bbf8061f33836bea2f78711714895fdba8533b9a871d1c339c3dfdf4962bd2709339753215e3e198ebaac2779b29a7df82565428c94afeb97e876ba3)
(pk 9 28 0xbd89a44d211980a5c5efa53d64f8a51e96761d4d1289fd1a29d38f75c776ecd867cd8fd278655c5ef0cbd8f6badcbd2f5369d74875119b62b5b363d755f79b291ee68ce7c714ee8ca141ffb945acba9e86a7fcc5eeb972aece1f3597a4e66c9687fad1319f5700c5e648536a4e77bb63f0f99c272def52f1d14dfa97178cc42dd0cb2d7fb171aa90f5f59b01178cccdebe38a1fd19aae0fb3d7f00dc77f890fc4213865cdde8dc3b9cc42d1dc300c05cbefee5b62b28da16eaae81f334ccab3a867d42f1c3f02eea7a938d94cbfdd5baad1fb29b2b77d84ebd66cf7baa8b17e650f5a3a9f0d4babc5750fc96b5aea9f086062eaa58e38d803973693e9383725133387d44e6d953086a18fc3e6b970b35e506c0c38ba850f8c885b2138cd4421a9a8d66d27259d5faec89a86e384303109dd5093b477e5d4247afa2f59)))))
(br 156
(br 95
(br 117
(pk 7 25 0x248344a51c8a3d2587a7e55e1692b47c3937ac4aba700d946ae741208640b0b2ad8bcf55c84e51922dd8aaeb716d2cad1f7dd616e9c5e2d5f71f87c3fe195b4d6e8316ec5f557120f8bf96fdc8b1606817d1dfab9163704dd4599f84a5987ff17bac748033d40e117ff76d0f7caba77f8bf2b1863a76936bdc0464aad9498f)
(br 115
(pk 8 21 0x7c653bf8545a4da2f22b122d6ccb0637cd57704eef843ae45f8d4cbadcaafdc8f1fafd3812aead8f7d62b70fa89ee01ac5eadf3df239c5274740d2db7eb08d5cf51afddafe7e97522c94b30dac5cb28cc425b934ae836fada6b7d71146b4deb18e8d3f4de538b49eae12afe7e246f08fb9eed25e357faac123e01b09e88e967ad44efbd47e569e84b5765450357f6a12f9f7481)
(pk 9 29 0x3365bbf9df0d8fd85d541aae5f3dfea8a3cdf243ed247448d72518e7e627a263e3e704f0cca9625d38aa45d3b5d065f4399e8f5ebef85ae7495e2691f07f8646c2fbfe2dbe87c5ed621f2229747ec2abb863d2fee18d8fa36d645d26b3d56c5efaff62e32ad73e59a623de5845e586d18420868a4e3d5b36aaefa4614722fbe0db787c0353447adaead5f478d6e2bcf6d7535126b76c0355c1aa6a7615523afa16d56b47a042d9b41ad95317d775a9c7eab85ed29e70a1c6a15b0277ca7ffca11347244d77c955b5b918269a5d55c05f52cf21e9576d12a691a9cd34c1b9904b7a3a01ff04d12b515945b4b7d89e085d23989ef4d5682e1f32d47d887ab492df4b310bfc7e77c395d09d7f0d898afd3425eb8b82830aac4dfe78536fc66e43e7fd3914be3d37c609deac5c323ab)))
(br 104
(br 50
(pk 8 31 0x51dcf5d3bc6a90d8bbc68d2aa9a13ac57a08772679b4cd659be5f7920f420874c42668d44241a65fb70bbc37906a9a2f49063c4b290518d7cd8276f9aee7d35e323ab66bf53d66bad5b94ecb1754d5ba9c10dfa693f9ada519062c7dfcee3537d1d41a3cb159b46890d4b7c290cbe5d23479086f4172b99eedaad654ef9cd969390512733d55cc304ca32fdf59051606fe569cfdfd1e6dfa231e7a0e6b19e42718c857e5f419737a09e4e53678be8c486c71e1fb2cf263043828f7d8b0fd059b6a6ed573d2192a3d46bc673d748a2556c621759e6596c8d7adfff)
(pk 8 26 0x236e453b9dee1972d74ccf5e8c621afc2a1d5cf32e6d8b97c2710b644a9c36f99eb6136d96acad49df7366309e092ce98e9a294aa5f462d94d6366e0c20e6ffd7f128fdac8a126337f346b94eba82552db3d399cf632f08758cd5d32e0c31908955acd3689364bb1666db261d118c24ff6d6773f1c331a0ae8635d216b5b6d932d17f41fe6963b9d4d62e7aad7ab9414b61265ad32d041fe68952a1fd18c536c8a46ef99a14abae784316c645aaef23d33a9b36ac69d6cd55a2cd6efbe94d9c67c5d45e60904cb5514e5565b35be085cce29b6fe1b08f2d8c578bba4cf0d7a51977e8d6c84e20b1f3cbecd127fa9afd7aa30e10a3117944a12f6a99e66b7d0e5d23b9b7))
(br 77
(br 115
(pk 9 28 0x2c4a3ae1f97403232cca794e1d1f73ddb5571b1d1dd61bf4ac48d7500d577faff84bf9a7dc177f915ae5889fa6ba99becabc645e7cd72fac5e34317ff335917345b58b9bc6a677dcf8356effad17d07dcb55cd45c32f8ecc6b4d20aa1104343c5a4cf85fe398e66f9ea62eadbd70a3e13e7cfb5b6cb6e1efae9a4182eb747d3be9b5c35366fa8ba2fdbac9f63f8c4529be5cfbdcb2d75370de3b1e587aa3badcff2d7518e41250ea694cfbdd622fb9f71515ccfadf78c7e045363aab9f762f50d495fec2f2116c4fc7c1866f0d23d6a91fcb29b2c0f182255a09463f3dcd437f3452b42759cc061ff3e1a8bbc51f6117f8eb8e0185ac23f5d43e04f4f19975cb279c209fae39751f017d34cff5b3cd5cbe2f99309868f3048ba7b97634030f91b9f619e80dc824f74b5951abc682ab827e94e6f68e82f555c03c20972a12f8b9f98e7ee3b3410fc4af8e7128ccd6518b273482735847c252ebeee64664cd9cda4cd3f791adfc4a77dfe0187dcf8cb09e8ef9f112fab9f452ae6f1e811b)
(br 112
(pk 8 25 0x14cf47e0dabb5c63bec49ba23aa7c512d2ad37c7cda53021e8cf31cb93d394c641a5b7f806d2dd77ce619a7ca00c3e6a6917c3f2ed3730132528ba191b87d57e194f0a77c2e9e8357a245332cb2eb6e1fee8bb07ee532ea1fd3a3ae665041e8cdd4036b8c7569beb96e97dc313441c3a7f7a60feaeba891bc63e90ff8edd04b4c13dcbc046bea1475f2ea856e8ffd613fc6424cb41017d552fe12013573510d4c77d7a87bc36e8669cabac32022ec103446dc9900c3e7a53f0c13ba07d760dac1bb7c5d58955f6022f6b037e18dfa8648545842f415cfde714e9cf75587)
(pk 9 37 0x5eb61f0f78b22eea9f982e5287b757970ca75d486939c346b68717beef39c06c22940356a1d847ffcf273ff5ba88061f190983118e7e69384323091e8068732d3bd87fdeaaa0239dccbc3273a26f94a65e7ff49ce73d61166bf9752712b70fa0ca677fc827d6e57a7f82e02216109e3c7332e20fbd59e0bd65ce1446e65cc2fd3d42f3245ab86af5012abc6836523a6821eb048679a150e2f796ea9c05575ba0df48d4d6b5f1570a51f042bb5712a765194cf3e7dd68704a32a88c062302be0d7f8123eba80609ff28e46a75fc5ef2ca24e363f7aba52f7de45e6d6b2cd941ba584aa1902b67f8353d6b47bec4a9ac2190223ca2782008343efffb35ad94d0d9a7fc8c48bbb28f06de44e6fa0c2a8573e78b67a96e0ec422de25ef8f5c32a806e62f739c338704aafbe0d53bed45ce778bc639a75b9895ebfd851efab755d0acb)))
(br 185
(br 41
(pk 8 24 0xbe66b5aae1f2fee99a66b8617ac9f8d4258529eea6ead97a1fb2dea99557f7503ebb739ad92e75d7c5ba68bbe30433352d511fa9afde35e87f5aa6a291abf8b2163cc8aae65f465d5ccb6cb1aee57a10c2d55d1e6b46676139c7d44cb3d73c1097cb6e7ac518bc3ef8a9cdfe41f732322a1d854e70f34bef3563bcb329affcc21b1747aac5bb95fa1c55faa2c206955962c81bba5e793d0347c326fd2735cd383eab7d5fb382181b4c043e3537af4cf84e2ffd17881737d551ea1c2fbf32d85579bfe7322d6c5b06d394fcec239b6be3f4ff026179ab87c8b1abe9909416ff8bca387d9619229966f2fac43face7d9c32ab6b79466b23793d1cecbcd63)
(br 32
(br 124
(pk 8 30 0x3ca9c25ac93756b61534cb49757a1d4718cecc8b80864aaa747f3e6bf228637560bc95443492dd33d18b5bbe3fbf865dfc2697f12d6944c68c462f32c1ba48b32de48d8be50c9554e8f33d4ccb0bd8c5096f1897d8bac8df5b150836df56e68cf55afcb647afbc848a265a9a10efec65fe4e79ad0fcbc2f6969fcdfcd8c674a31e52fbc89fde3536fe1b5692acd34fec5cb647c4d66cef8ffd4bd2ff161fd35a4df23516c66799b5b32c65964b79453632da375c950ff34e7d18ee1aedde4aa8dbf8af09693d)
(pk 9 28 0x129a5b557610122b1b9f2f9bc3e45d15e99e85338af29e6812decb7f9541a5557333a4ebd3638fffc8bfa67b751e5e3a465dfb58b7658906fe454cd04ac8ebfe696d44f41565966d906f568b323180955cdfe32ab5fa356b285b55cd2a8375b32177fc5fc30fa1d84272ff162a8b667d4a7736177cff658b61fbf164cbfa8f1fe64aabd47a9eac00d7eae2affd4e55fd831957ffab0beb99147ace2f8b65532ffd1ebf077ffb2eadf4c573c5d57e93b2ab4df55be22f5b5bf90c8ecda518bad9d00d6ed978d5a3537d1e8b108c52cc8cda24550de0a012feda5997fa70f5df1939fd1cc26d2cc7e0394618f53c57718a77f8a656599c8a22b2d68ab5f7922b4a32ee4a1bffe5d66d960a36fa82869b9e66f5c2733f9ac63632a5463f18a2c75632cbc5785e2a724ad6bd15ef3ccbf89cf1afa1431dfefc32cb258bb64cf4d))
(br 86
(pk 7 21 0x2d9dc9f8f4babd2eaae659b2ab0b5e68b9ff2dbc6b750d9e70dce24e7f22d9feef32d8307e66c47df3c862df3c70ccbfde442852caf57d1e2d8fd06f2b12fa3eac3f42adb569beabfa0435b0964747ac45921461fd34691b06dbeb6ce67e336dff94425d73e1a2e8feee70d18245e1f379e8efcd1196242b62ef3c5f17824f6981b271cc954c0373ab95880eb63)
(br 124
(pk 8 24 0x4699f1afa0c8b31f0d950e0cdfc28c62f6570c98b7d0617c297fe5fe095538664be8d33cffbd43ee84fe3f0ee1b91abab25d6b61bf459be46c29961f418cec635ade974a31e570caac5c63597943918862d8bdac219643ba8af4cf196ea169c3f0dfe197d9e875fe68a72f0d56ccc664cdf50dfffa249d622f7a8320c48bb3c4988bb1abe17a4bcb5af4be3d591deca2ee6ada14323f65d3)
(pk 9 32 0x4ce6599e8322bfcbe01a487d4457890d6e4522c4e58a2332fc634ff91543a6251eb1842be32e78bb6678db646c8ba421b93c59f09e9e68428be78558b73cb365ff75585e4aa52a9da1532cd944e5f70d06cd33ccd67c89bb21eb4a18a3d5d14227f5b1544dbe797f2ed399e65becbf9b3fe1d7a17a9c51cbeabe687d85f5f68d73d1ed6832379850c683179e7fccb521a36febd33cb6d932cb75f16f362cca87345d1ee9c8a7f2457a8bc8d8405f4ced613a42e8868f5e99690db26cf9458be6299b5b23694d910b36cd32d9f590d24a36f265a59afc5784213adb65943fcd17be4fe31f3cbe8d0f57a65e6db1c631c38531e697cb65533e61320b7f36b2a0dbe31e6c5dfb3ce109c638f73d7a8723b116c255916c7a1ba3d978b8cb312e87746884cb4796c6390d8b8c6275899ebf2f8c7e34915e3d58efe875ea15b34d)))))
(br 86
(pk 9 25 0x1237e55d7fdca8864ced6ca65743d6f808ba1b139a3287cd61538c509d0549c845cbbf7a7fdb8cf1bbc918662d1e0dd979c1eada16c4cd825246a3ab1ab668f1bdc8423909c73f3e2509d273d2f734beb735a358ac85db93ef3562cd9869cceb6c3629cb6938f4cac9b3e485b74788b5b47cb01ee6d276687737d6c55465c9fffa3d7ab15bd581bb36be0df9cdf42aafe85e134d1ff568b1543e7aabb5a98c54143d1b0d9af9df06c4892ff0132ba55a30de368b62e1efd8c500895ffc543b08be8c4fe0de4e078d11fad87e3d62eabbec5f77d57e455c74bef22fbec4d345d62ef1b642bcfdba0de6adc27fb046b55c5fa6817d23b44ba77c23eaf3beaba0ae29172ccba6944821a69df1b28a0a3a8376256894253d3f3eda5f7c0585cf559bdaccef2b7005ae0adf23b44a6c139fff294594b373efac21b2b4099d270963a3f23595178f4dfe67556ee406f36b0f99c5d4146c277d0937d95166ca67ad39f3d17484cb1a33f2ca327cd8d4ee1b1df06d9c1bcabaa202ad49d6e6fac5cbcd63)
(br 50
(pk 9 33 0x3759a0afdba8f5effa2c42829134c8b74d7d17eddcf09d6209b9365629be6c9b442ff658b70658995bf460bbfe2d2e60a13a9a6fe51db5d0ffcac8629cc05cfbc6c21f8291425f5ea736d108a72c618ffc8af25f428357e825b65097b62decb8b5a176e585e4f3fe4612cf0be98b75d5735883f5f45d7505b267c27109ff955a1fbfdbe2ea9ccab3af173351761c3f65e680ce9cdb34afa12fa9b4d8bcf99eba58a09a13bc659984d1482f2d20bc50dccdb7aa91cdae7c84cb318afaed90448629657e326f99658a13ff86e57b34cdad22c9fc770f8f3a58ea713b9199b0ece612529f28c6da6c59236b2978209e57379bbe7d7fa9a8b6c848ca91c7e93ab4df3648aadf53379e13e6c56909bbe939becdac56e73e7d48e15eda7a1e9df494112408072be21388eaed28f00fd459c53f32a70c6dbea7ae542f7d2ab2ae7e4e6466797c766fae19cf35844955ca916cb0cc1478cbbf196c673f2d21fd3ff9f54d368f5cc0562658df7a8aabb737a73e799a32db46d3d137f)
(pk 8 26 0xcf9ae747a2d5aa6cac2ab2aecb413fd6de54e70d954ec6f194fa4ff2f439565b2faf1a9fc6404df13b97f6516f3234149c035732f932bbe7fc399a5ffa7fb1825632f30bfe9c3ed21b45dcb051eb9f38667af4aaa9fd0ed39ace6923412d87df5e42192a1398c7d4ab2adf3146e125961eb1f355c55825d795387c42f3c219d26131fd20a6fbfda59d0e0ab75013282c2630fa9f346f8072a3b32aa3b72ea3347aefbfd2d43826919be3f00f2d145b2f8f54cd9826f8bf97c59c8e6f96c59a6d092a3739ddfff1b36e77d9f07abaa77d49d470eef190b5a39e4eead8b0fb6f7f633ed3432e72d9df0a97516f199e8cb7b1fb1c677d3e8cd691ff89dea71f9924beaaeaa45b19070bc821bfc1ada7d466987f5)))))))
(br 174
(br 96
(br 115
(pk 9 31 0x185ce120e7e94bdc3e084b76d3b2c70b5fa62a2edbe9f549c305891feb7211cb2a1f3e84eb024ccec3ed7ee0cc36da7fbb6d624a7a5263ae7d4bbfc3e7e262edbef8936a3c04e7e6d651bf37c941bfcc84e745ce0298a08daca8e5e40b3bd63bd70fbebd8e248eed5a250e4425d5b86d67ba09737d8d0858658eb6d9b22be2bf8df7e120977866cb1bcfc16f90b397db2df9f2cc5b50c247739f12b826452cddb7997007ad848db0ee4a91afc087e45378f8e72509c7f5a090fb5a901736b9dffe816e5ebc74fa0ffecff6546385a970176df12cc7eefa8ee83775474dd253d8e4b2f0bdf54c2f7d3792c77c480f2c7de5dfc1344139dc6b8d72d4ca59dd866132125c7217b684a17db6618dbf52ed6a21ff70daa3ee8a2cc4a17b68d872c9449d80885b3a6d610bd206d1db7359ef9bd566761468cadfccff4951787daf13)
(pk 9 28 0xeffc21ad9bd7af182d45ada5136e87c760cf77fc5b1f16c2e4b5e9ded625b3bdc1f32f4863a378c4a62ab8b635c5b0b54e5fe24f2e3259e7c610872a46d4609988d6b75aab9131f11df827a304973dd55443f5624b966f19e621c9d96689b674da4b2a91af5ee52bfab096bfa1f5b6ac257ef744edc0965a5c968f614c55689aaebd7d233b8312c09c6642a379ce790c44aa77fe5d33bc18d425ac76a25e4b78d6d1e989f76e2bc8de799047be6f5ebfc2413fbb8605e3c3e988243f4c37592fc3b357956a9bf7f877110f7d1ba512ee9cecb42a897e5e7fd30b7231b2c957f3efbe6d7298952c2af33fefd56b642a0e345539fd6b12bc91afca63a74aad0d9662595e465fd6449cc668f4961017d55b5949d88be4377c8eed665f3e12a3077850b1ee578ee5cb1cc33ed14364b232c995b7058268ab52a035baa60bb868f55de5315e9644e9b9))
(br 78
(br 140
(pk 8 34 0x4176fe83421b5dba493233396416f760183399e633e1a3d06b124d333ca483537fb48cc7fce66e13eeb1f73575618539a48cda48f735899ddb68cde6836edfc76e70e33905a50a8afff20d8f8617c7986f34097f6e821a6452ea63bfcec2dcd5b378c22dab76319a837a9614b05ad1867dc73f30eae399edd20a0da58c6548b575f3b6ec8f535ef9298f8475ae9e56e4a76e0af36b58dccdc268e88aabc97cb23163987ae241f1b4c7577c5d2b968312d757bbc65d4872a3199a3c121b32920187eec83e7d84050acb24843cc12837555ce32313f39c18766d2e741ff8df463725fa0a584395184d87cb11aa6e3bc68f0b4edfe2182371cb828c8eaea8500de3659fec63478263b797)
(br 210
(pk 9 28 0xfc4a89afc25cb3bef2b90c76e0db67f1cf82ed8a92a677c0332333b08cb8ee1c824bd3139a0939fb92342b3bb3f8e4cfeb684cda4628736ae4c9dbfdf50698b96bb9968736a3c8dce557931fba0a17ec98b3e318f7d057abf73fe329b0813a403ba9bdfe875eb9f5fa90363bf737afd850ee63181cd78d72d8a7bff837a4aa31cb8da8c4b9b74a914b35abc9884ba504724117afcb21c9194778ddb0930d2e4bb6c74cd5fa1d7aa652fab9898cdff851b97a1ef57796b77ca57523e7d84825969493b58a17e8b6aa1108e6f33ecda320dffca53c6ee0d8db771233b88ac79f32cb206de69cfff8b33c45f1c9b4bb898e8d65ee67df74bb0c297b8caaf12e031b2efe4aab134e5b7a50360dcbc173e35bebfe08137803d5593abeeb14286189a663c5576eaa9755b4260dfe4aad6be5d56e2630c3212cd79b723ade5511fb8722ae144cb7bbd239088355e10b196d0e2572d2c8283106ff011be697e8c96530d8bfb90db967be85f184a7d3b236ebdf4bfd497e5b66b2cb9091d442b37fccf92de31977b622e52ef194a5a6af29c1796942a1c87898263cbf4665db99a3df3442c297a6467b9fb75e3129a44aa496c795)
(br 190
(pk 9 23 0x35dfe7d7b866e44b6fdce8773cd35d18578e466ebbed6cd8cd396f0ef9f4518d49f41af88ec1aff66b5c4a1d3c7497af732d9aba9bdb40bffd7b9a2bd1e464be93dc4ad983b35d735bd0a872212e5798e54211e7e3a199a759e557126717d54de18fcc66b1f3e7be7702412a74c4cf773e6f4f131909aeed69714e5cd851e645f1925ee5cfbef91a1caa579282bc25db7bacc8267baea84cb1d6e12cf12ea1342beee6f00f148a779b634e48425caa58e58dcefab98c250a58e25426095ddd884d0a8c21453eb682beeacb214bcbbe91f128ebb90cf12ae04b197c4a5579eda7896cb1cd99653c39506e16bc8bd9e08b9521373e6b0a15a48cb3f7ccd8710992a2eccb64b229c52134392f36e409d39349794bc9550a8f16d1b36d0e65b0966264c59574fe363382748c71104a5791f3e73022958e15ffe39f8991b68abe5c3689426095997a02ed91f14d6e6e715e12de3dd2f9add04d3dd6669ff290e57725bc69e246c67fbb3f)
(pk 9 30 0x172b64a8dade45cd0ebaaf5f46a8539f82e5b86e7cd335ce16cfdee89a3a61884cec50e466fbb96832e56d96439b1709df99a197d2bc242bce36b9de1358e2e4af5239b789dd7572ca5aec6b7fb2ddcb42a3258bf31e69db6af3c7f7c6606a332bcd3c4f1ddcda44dbd7cce6adde376dacaaf244d6d4d72194a9b15470cc08d5e8cea9b54e3a3fccd53828322668fadd72e5b5bb6f1afcb2466af12254b6a42dc2eb8650abab080b5d0ea1bc65b337fde51e836b2a9490bf48fdc20d4f356e45ae46c66688b96d76c55c8e37ad76cc6e11d66a29136954c67d13bbb28eed867dcf7525ba335b3627f7c518dce8570de48c455b131e7e0a788a133e309b9c42298dfe2bdcd3d8e6af2ab5bc90615e30c6456c6341d7215180df352d74b1de28578e7f612e7cd23b9077f79a8f70d6ccaa669916d1ec50498cb670548c26b3318e466d341433ae1b62b9667ca4b653b965adc979fdba3dc820d55c48a5aeb655c0fda1c83e43f2f1be26ca92f491305a0d55d7e245e8901655c76e8ca0a1cb1f343f1798d84050ef255e7c09898e489a30c84aeffee64b25))))
(br 210
(pk 8 24 0x18dcc161252332a9cce30a25cda2455fa8d518279678fa5d427cc1735300ccb3b209d96496bcb9b1bdc73baad96ecf3565466de9f612357f956ea325fb2cec36c10e4cb78d2e399adbb186ae66f2f7592d36859052ce7ab55eba8906a26f700c6404aa2f4971dcebf733b7ba5c0337b18479a2602329392d0524ab4c7d2934b1a9c173b8ef77ff91e4ef536349c64aa6f09592ac16e70a04c1297b8c6b2928525b9af85e79093b82658c8cb5537798c6a3ce41cdb8e855fc871e1a417189cd6a94a33ab66850eefba65b66beb9d5666ded89f5ee33059492ffe1be4fe4cf2ad55a708122fdbacbc613bc9c1ca4e02c62ddb33cd5b9dc70060dd544b7857358a3)
(br 178
(pk 7 23 0x410b88e095f7505d5abd0df267475953b69c2611afb9d4355af6ffe8efa2005a9dd57057b1ef758943a639fb75687d648324cf02cbe35cd1255a167655970d4ce52337bbc8cafd0a92d6b12a825196404ed56b62d87cef690b40355d24aa02ab3b7d658aa765b53c23dd6e57c4c6b0b87)
(br 218
(pk 8 22 0x1fd266dbba231fba269703c6de0a88a5d872e28c6967154457fbaaf0b7d37755d7a6f7ba5a31f3e3199b823be2bc685450a63add42bdcc77e30dc538beeb218edc6c8f0dad996cd2ed9625824cf75cd1dbe9bd1d292369c2263a48f73a6cdb9f71d7e2bd0abd3c914655731b591b48d2a449cfcba3497042288f5aaf090d857f3ee6b233aea4b5568d899a4ed960933df7dacec673489e177c69631a58dbabfb7428af2db086b9b627d66c394c23752d835560199e851a99bcdfe096594649d88b0ec2668f8be79ab497fb9bdcb1fe9fecdb10b)
(pk 9 25 0x318cd3395e63fa67863cd1242c78c7ee2fa911e252e1f4155bebcb5967483509caf690fb8aab32348958b750a875580b5b9b8a8c468d5af9a32d6ff792596d621f33c35827fa33988eade563f4638f0e7cde602830e19f999a2435d72e16428642c0b356588f63795892d23c5e5b05ffad988eacff8733cff592af3459736587dd9a4872f85f30f9d8c98d87353c4635b78ddb0e402f379a362fd44f0b86095edb32f47229872f776099e072c61b736b174ba5ce3c66e13e85b2c92ab21c2de5e32db9ac5182237690e564cd5ea09965933c648e14292ad18030b826fbc6ff589a5cd430ddc566b18bdf32d3bb6658a6799666e13fccf238533633a1f49cbbeb287b708a339a8515ef776c5e8984ac446a4f1ee99eb306e2309669dab50ad9d2977c47fe66fb9a5656263d71b))))))
(br 112
(pk 0 0 0x0)
(br 180
(br 84
(br 117
(pk 7 22 0x1044b1aeb3fe2c118fef23d1d48610c4e1fa09be904ca4b862dcb3a42fb9c37dab0c84859057a216b05d16922f11191a8642e2685ba755a0d49055a32520b12f9b1895fb1efa723a53053110966d95fc1750c22c6286b7eead12eacabe398b85af49fc46c5a9c954929b92acb692a729cbc77)
(pk 9 25 0xc716147637beb9c38703b92967cf2fe18ec6525e739209550d72f4382dcf295b23e71ae5277cf477de7b894bec3315e81f320b738d722dd2784e0b73419cd148bb1866494bde556f858fcf474845b2fd588d6b98e1f2a82e1414c98b2fb9e5fcbccf0d53c98c28850f7e16d56d6bfbdedf41a43475f4fe7317be9a8859b4b19c6bdcab4b604b385a78b9929f957ae4253f1df9b63378c9d8f75d496c2c63f51c2db193ccfe720eae25b38c63e870fb2f35799d16c7ad0a25d585ebe5d51a3a452a834a5eb6bf14e51d55a0d850e8517d187231a299c97cf2b64d922697e7dabb594737b508444f14225ed2be7da19275b338b69666c66f8ae19b27e675b5fa622952d2a17bb3ef190b8b635328f7541a3667150c3f77aae8c45fcd9ef90dc3739112f9e678d234b376a99ca43a92ced5257d89fc421fcc75ccd8bff61391fef21e86e78436cafd7bba29f5c93a322bd5ce32bfb66ac7784332b97ae4f3ee33a320d32b384a8e93c3ea74f119086a1affa496714b75ac60feac96222925ad91bef6e842272aef4abe7b7c778c99db15f6ab0b5f48e908359b6143a4b59d85c1))
(pk 9 26 0x38d312f3dc3ab6a347db496cce2bd7fee8d18c2c0b2dc748ffc7fb1acc43acd943bf6d8fdb608a42417b2474b30bf2986e2a0f3d2492d2719180b694372c523257fcbf997c317816e79f8254ab7c5473cd8d2cbeead27b188edb166509ef2413c1336c2c638e994163a963894ca454751a2541279f8df65b638e30cab3339df6558e622134a2dec9568c63e7a4eb8723960aacc370868353468e7caad0e4a5045fb2e79044e1d56c4a73cfccb70d0a445553a624f7d5b91e37cc5cdf4b1c2a4f76ab19cb4c59b14e42a24636d262bc463e5bdc2a5bbf863ed536a863a6673f26306417fa316cc77e31a28989bec65b6599e11e4a58ed6cda6d9ffb21666ca638d8cfe314b15466153b47b09a494bdc7e1dd3135d66f553b99cc1609e989ff37f645db33aacfb10d7e0b82d6c0b7d6308bdd7ff53dd965311989ee7e53a933b8a816df33b99563a58aa2df38ca0ce208756e194a3c96cee6598a14df33f5ffc5b5b66592d315f8fdee5e08eb4acc8279b784d33a58e4f3b32d9dd57652589fd6d863b7c1385994fc2a8a18d3ceda3ad625ea99d22b8a178d7dcb661deb425890b2908ac6552d9f88af759b29eeca137f2303b895fc9f7e0929b7f8617c925b9))
(br 141
(pk 5 15 0xfcce7eec1652bc518d3410c84ff7be9c5fbf25e9817cf04f5d6e6bd)
(br 186
(br 84
(pk 9 29 0x57a906738dae57926fe6f06f4b9fe93d4e97825b03c494fa963de5689825e0bc6c13cf3de960f176b1148a7e848e78b6bea75267d6157e99dcc254f750a79e8c3eb12273146fa9ea5b37b9e4b7d7312e12fcc717ffa2553fb9a436a77318ef7295eafdcf5673c1867bbb431af57c4de6f8cc1ae76e82ee193d84b693053100c25461f3e89419db642c0d27aee5b70cce1f7339fe9435f072ca5b2594ff18253a27f665f786c782e6e79d92def3b339a2905793b53ab48a52f70c7cba438fe2670f8093da4cb5ef18e4a0956bdc3e3dc95a56cd2639a840995f7cf04dfc5b76f51dfd3ebde89b784bcf58124a1f479eb05573bce1b3825abd066b024f539db330485d56e616cb8adfa51df7dea3617cbc597df9e4169cbf9b5433653df5682ee6ab9ee04fbd70d9577bbb1d9ef95aea7f79f6abc19051b8053c41729de93a53a53be0a962cfeaea65f52f1ef4b835f1c2e79847cedee5f228485b19ef0897b86831f7fe8958c1625848c737afe92e676f57dd617bedc85e0b53dd4634b848b3fa4f7df491f178a9f720c28fbf94aae631a0fd116e417567b88b4f627d39d587d4f7acb)
(br 124
(pk 8 28 0x2f56cc9fc197ad8d25e5565507dda0c67dc7363fa39b2e146346230e556e655167f4a4170adf8ca6286e89af19be365332f370d060b86e3c7fadeb84517b99d87c21a14e70baf4cb0a0d5770de5f488ef86eb22ea5a98bd4773afa467c463f717eea4339cabccd085ec79fcf8f1d060b97f1b3dd9632cc75612be31b82bfdd9506e3c2978b7c52fa77c4a2f6af35b292a0beb889ae9653904d9517bc9dbea4ba52afd235c6ac68573b8645d1359b4860b88b3f86eb3313dfd419ff31bc92a1625489a1bf8daed21b5fc16f522b2964256fe77)
(br 116
(pk 6 14 0x18fddae392d8b663191b0c7316ce7f062aeb78cb1f234d3ae6f1b865b1cf3c50c72fea4c5b39b12fb2fa12462abd)
(br 115
(pk 8 24 0xb6c7d55de244c5e61a752284e65e76d3eecbba7d7b1cad6af0e797ee82e8d4db348e4ad4b718a6154a96627f1314b255eb1afb314f1b9e1c9c59892c62f3e2fe2a6444c62b8f5c63a54de1f1b7d467faf8b9c65b143179e336dc598dfcf590c73ff51361f19eaca9b678c55ae3604a9b99b472fb7ac742cd13653b1d9dd123875369ec7474363ed4e971a35ae1c93c96d8e73e6d39f2577c1d42a372997ff182ead3b0a87cbbaca64f0b006bc5ba3dd4b5d5aca0b253c84fc54e4f733dd5a8a28f7e73e6cc2d35704b2c5333a56b986e99d198093d95ea5e5e233410933bcb629482ba7fc73ffc78161cb5cc9ceac12eb194c466ad2cc9ecaf51f97)
(pk 8 24 0x3e82ccd9b1507ec04d4302e34396584323b075647fd55d9610cfb7ea18a5da9837cc9e1232e9d7bfe711a956fa557b8893ca425cd4e835ff381683086e726db3fa9c252c97d650cbc0b0dee9bb0a4c5ae8c19a712e65aeedbec672bcfb29cdff9bb7e5fdc537c68ec259653e10bd2c09ffa18578bc25cc8d85c5378cc32cb25049d954ce92335592d4ec22a3be794e333b7ab6757e556a14933b5d059b278492c7c238249322f7a9d854dfac670b5b3e86cfd83a42a970fb754dc34294cbdad7ebd41f9)))))
(br 210
(pk 8 23 0x1ceb69249014118de519abd1d44cf744cc9e4890b7a6fd6ab7fb9e1ba6333efcc9e3dda5720ba99bdc573ee7e4ec647952553793d575595ac705cf0d842b2f98359463b8a6f47b9cf29e82523255ff0cbe7270972e6ab9d889ad6de5cf7f893dca465aefdcecdb8b72d2719eeda2914aacabee8568e32d3fe1ef89c638d1df831ff56d2636c56b50d9679337278618f741a02e1954ec42d28355949b518d286dce77c3df8d70d6463136d485c05d8e09e5cd064452f7e7fd)
(pk 9 29 0x1572e0d410fbe9c6a682f2e58cb2464b4edadf5df3efd8efc173f36c7b84fd5d9772d3638063a3578d95417944c3e0d2c734a71a9a451778a3935cbaaa7920c373bed61f5b2e69b9e442a2af1cf47ac632f71477c27761955349d827f2e7fdd8a12a29da45fef72e7ae98a05ec682b906eb89fc535cc502237334d396b8d2ce8c3fef7231adf7aec6f1b9eba1115253eb96970a86e718cf3e3b1e37f8ff3beb644ca09f1f2e79985b7df7790241e50663bac72ea48661112bbee7cecb292ca5e7170cce883ae31afd0576dc5d53572e7aacb66c64690c2aad3e9068a31f97fa092efbaea70dc643dfec6965f367dd71f48b317bdc8efc74629069b9b67d49655352eb912a0a3a66f4ef33a5f886328afcdbcc4c13b361573ce35342bf8a5f84c970435db729f0a9309f7c63b711bb7f41712f6e3a9cdfd330b3c4aadae8abb57e6ccd991b)))))))))))
(br 75
(pk 0 0 0x0)
(br 170
(br 102
(br 120
(br 98
(pk 5 21 0x45c35371cefc974e26f49510947a9d7c165265a149537d16bf)
(br 139
(br 140
(pk 8 26 0x14917ac3553ce702a1a4bb48c2b835354bced16b616e2c57af44acaa3a4d63897809866622f5cb8b1d2e7e1be886a81293b12b296ab5e1288f9acf434eea5f6bf4b86e58f386784c204e2f335417fafb2da3c04ca34c8f17d0d261b98671974e605b2cdac4d5288f94484c2b55ba00d8c58774b8f63a4596d9f8777b86a8ce49d9bcbf4f1e82e77eae3eaae0199eedeb41da4de38cbd455a0b9df2d86ad88f5c35f)
(pk 9 26 0x231bb5768e6aa9cb25d53cad2f2ae5f30c7ed1c4a6f198aa8d1313cbc5a36607fa4311aa29dc70d6f0b74cb5067b2faae27dd466fa47448f0bc9eaba4eea97c3a65afa330227b0be8f9cefb7a399d52fa616b5d31bd4af8aae970bc05651e0f1fe5458de6617e90f88f0af44624d61ab5717aeabd0fa788dce8f05dba5ffa232caeeca026b0f17ab4adbd090d54f1ec8c06c44f1e8f825bc034c81d6cad37aea1f2951ebd0b506eac4c89b22b913a62fa731cec14c57a333f595b845e0f7f5dfc92de5f7bdb25dc0729f5af48deec3e690f4087aed5ac2168bd0635650f8843c69a224774e6aa90f65e0156ee834021e676147805543e53e6399aa7b49d843ed289d139a27246ba74e3d91645d807e844ecf6fabfb09beae1968afe2bcedb23f4195584d50f83c23576935fd53a26a47bfebb65b5d506a1a4ed27d3f16c19d0b4ce6fb0a3cbaac8948be66b899f5551fb8ecada71e9bdc70133d7a6e813495138f16525b1647ea2a5ed))
(br 113
(pk 5 13 0x1ae274e8b49aaee1af4a57e7b7323439c359)
(br 109
(pk 8 27 0x5fa762e3d6b2ab9cde77d32546a8c80a268b01ee1d3821e1d11aa098b358fc3ebe533d1074cbc3d6b0270ccc550beb4c9ce53eb85226713c1d68465ce8d1aa8be615a248a48d51ee1fd9cdaca29e0bbedc37bd1e538b07e15ce8d49013bf00e9bc3f4d1e4f731a97dc32b99cab94ec85114795485a71b2e62fbf83c3e0cc2e5074bfa2a4ec34c972bc2204d6c2eccb0be2fdc428784a897ca50fc7c5e168ac1f4f35c9339de93aad9387ef0e094588a311676ba99c1a01325ec25fc91fb8622870b)
(br 140
(pk 6 20 0x3372634a389791b166193bf0a8ba8b679cdbbce1dcb92e050a88ec8addbe99ccf4185f4c2a2285511f9a815fe9900ae7ad0e291fd117a2c452ebe15b9813547a46e19adeccb)
(br 106
(br 185
(pk 7 20 0x2bc9736933f5a1d1e555fb08c8bc0f06b48c8bcbf8b43915852607bde0d1791399ad3249657ef7e6c55ddd38d6e6a7971daf9b1d9b3d9a53628d40527439daae056945ec916230625e9b9a2c8c46860d69aae7b29b9e51153b0b4d130fd)
(br 95
(pk 8 25 0x5d4bd33d7d0fa88cc04c6af897c8cf62255c4885ef02204ab8072b42d349bde2a97ca5926e9995a03843d61158f9bc325e3515be2460eb4a4bdaae351973bde33611f87e885647f4a21faf94a16bde1f0fd1892b8572f86e8db73aeeca831c526972a8cd5cf63f22bef9541ac2eaa5f583d2b87aee8342b23944be991b37a7714c06d26f0f97cf635873eb2a5d773287a48bc04030fb20afbb9ac57571bc4a5dd8a65ed6771635a8aeec22f45d3a7)
(pk 8 31 0x15753a89363d1bf4a0c77a8a7aeeb13773633221529c4564ce550c74baf524bea30a51a1b997f328f0eaacd300fd74cfa566eaf8dfa4664f228f7b0257df71673192aa1df43e2b4282ead5ea2df6143ba8d3aab15ce9366efca6158f631eae35611987cbe45ccce32013bf0bf3d33ecd8cdba854b8d5167b41a3c8a6397e07ca568533e973793c66677d09178d5cc8a927b0af2653e764766cdda75882e8304a9c8acdb4974597b1958af86ef5799f192fc552e57a1a3d4a0aa7ae75ef43b0be99c1d19b8efb2ba89151e8373492fa317e398bc7a8b0742a669a1ca724226642aab0a5da17d2fd3ccf46d9d54667097395d1ee21c5cea52a8899e336919096ab4de3f7393da545ef6149179c4ae551aa1c1e34cbe466747813b)))
(pk 8 32 0xbe8d3150c651f166fb9c176ca0c7bdcdf5b28333b09ccbc22560d14aedece1df8a58f3de243e32b223e3af4770a62e774e1c50b889ecaebd0134f0479d9602b7e45814f612eaa3cdee727a3103d86a73751b647de67c97988f58b8852615dc3653be114a974e67b2a84a9c3eca3271a5a671e9f870c5e659c69397dd53b2bfbdc55ad947b75a149d25eed60d0be9cc707a24f60d158bd9e833894ead223d8bd279c8fc24f0130b5b2c1ef583524049ec2638ad183be5338beecf7bf3dec27e32c2a831e8af98cac88b0a116fd303ff7a1e99bd26e18cdce7b1941b8e6fab5a50a224612a7520bdf79127d384919c4ce52a3dcdc7191b28b6c52ea357dedc34c4422cfda14f7a9b1)))))))
(br 174
(br 113
(br 117
(pk 4 11 0x1d096b0d9f303150c7756bf4dd165235)
(pk 9 30 0xfcf2c35a5205243cf65b994b918bf03ccd3f4039a6a9c777b862985478a57541934b9187c659abd4dd1e52679bdf5ce04f60697ee88d9af2241f6686ac970daed4ea926e708ee9279a460424cf70d1e82b207ded1ebf2970dce0e99c528357105eca4cfd514a0b58923d9a22ab877bd428466a99e1f291bc482fe58bd10dd0fe6acbed7e7b29334491a3d057f898496684d0e88fc1f5958947ca3ca60cd2c5dd844b51071ef244956b33c0ba9493ca3354356fcfa1304ef9242dc38b0a4239bd6618f7629b99bcccf70d1e08fed1e6ab39d8a62c9747b34480f46670d59347b86bfb562eea9260ce68f0ef7a1aa02b277d7744cacfb478482d7e459aab64580beafdcdba0b73a270e2dd4308f86a2ca9860b9583e0a0dba1f5ead59a453bccd334fd3770d628f652d8ac041693cc232b1f808c73bc57b34b64506b087f48abbe20df28347a9433c1497679e702efcfa761f2da496ab9ca5696129016f2070fd279afd85cee18de9badd257a52bf73ac56ae1fd0ee8f234ba26640baae8b70da4de5aaf749010a96f7add4780e8b4a3bb65aa021547b7406fce4efe2b7bb4bb1d137d39a2a0ee7296187ab))
(br 140
(pk 9 27 0x14ca61f65bc9a132e89e4bf359b14f348d62fac283339deb573713c810a7cf5b0be87d063f338cac4becdaf79ce6b68f295f80fd63b0ff59366be673469341eb58a6eb749a0c055147f9851368a1ffd0774860fe156fe46417499bee2c20216ed5e47d2e5b88b7f7a526b0d7eba665967906af47efa0f23015375a83a8f1bae2b117af417bf0fe5cbe536594b0c9b939d586ef3143b58e818a0e22aba9919ae5c3e6ebb791faacd5ed26fdc99d065cad97e2c50e9847ae4b9beaae830fa15e556f61f96e1cf22f95d6e19a44d52be575b857fb14324c324dbe6bd2a077930d3be7d925572b43d95cd3eb0d3c4cac756a79a26fb880f3df77a6e17c03231902926b77aae9bb0d30bcbea28f195b02beafadd8b54bf1603fce6c35b9d279a3f5d43ccfb0a6e8b7d658f655ddc383b34a9c5db73b868f6e86a3a33957f27e658029f9156e4e467f8806bda485dcede4dd57325bdafd439f79696d4c4a77c6677560bfac5e8b927188b01f2cdbbe66b4a795b35b2c9356254fc76ab2db9d1d12b0c3becbc1)
(br 185
(pk 8 34 0xf21ab2f9a5cdfaf45c9dee99ea618e572f94aabac8ec7c007aceeeec5cccde8f3b6b9654c5f69b9aa6f8d4cf690fa26f6c5cef9bd6aa447162ec18bace0cb6e41e8987dee1c1aa3f566b5ca2a886a9657e4b5948c1e04b66b658b92d9363f2fcb9d990926aae43d54651f1deec8c663267790d0ec3f09255737519ad27c8af17cc8ea9aabdab3b66f6152e599632d54f37e87fa1dede2c8fd9ab947aea452ef96928fd97502671994dd8f77e669d8b2ba64a71622cd541a90abcca0d6ccb2f)
(br 95
(br 117
(pk 3 3 0x35a15ba6b8b)
(br 94
(pk 6 29 0x5301a456cdf6495d61650f95c9256e3a3c6a830ae170af91c2bcc584d4c01d7337354dd29a3ab0938bdb175e8bd1301)
(br 103
(pk 5 17 0x2e155281e8de56ae39df537b5e8c8ccde89926bf8770daf)
(br 124
(pk 7 28 0x43afd0ef66f0fbc82ea22bd3c6dd0a8370c122b22bd0a63761069aa3f15e4526d135ea89bf28ceec34380e3dcc4b79b94c842b4bafca6250a2bd7b5a1aa13166ebbe5bafd13017d159dc9057bf1141b865f10a4d4a0cb64a88fd169b9df3888a154ded18ad4294a8c51e570fa1d4516bd5bb8612c9a0ed58b835d7af)
(pk 9 32 0x22930f8adc722be9751e12d8a532f187445d5f1a9e7ed7e6aa26873bec5c4399b22171780d5f8885cadf7c9204354936fe40bad511f25197a1a456eda4813011905cae81c5ebd37a89aa00991f2158922cd50f4cfb02f16ecef8b70e48cecc31fafe2e376610afc4e0957532aebe61b8e6fad42456fb0babee732d5b337c6a3580be8af0787cc13092235739aa898188dfc5da12dc2e0ae6a89ca073be92d08d4df44c42c5c1193b7cd8463e084bbeb0a26f68f2bc2905d94ef4030fd52fcd0af609be2ea6cdebf71d5a2e8a8d4cf49a88895cc300e9b9aa226bf21906d435484eafd94e622fe2e20c4c2e1aaed4a66f5e072f5e15e4d1e5d8c47e15c9cafbecd20e8abaffd079f41a0b83dad4c09bc66324bbb0a7ada5266fa3d2e377d9d9591efba211d3126a92690c84793552180ce9586abb0b4b7fad7c58bf132b594668b19079df6906a9849d8be32565f05317105635512b9e5bcdf5a97c15d5de4be77250e9ba62119ab16c5cef9c774b783)))))
(br 176
(pk 9 28 0x657c56645e168062bc1a67a1d0a355ac668f2a912aef63dd890649062c59e68322d061f659db61ab20adafc459620fbfa1d7776d0a49eb32eae5f825977209ad084256cabab50f063489674917926322525a832c8d5e62fe19b9e75623c48e265065b2b1ce0cbfac89dda4ba5541559c5ee99ac15c11267842640dedcae19e641adae453eaae58b99ed66f8ca0a0ebd58974425dd725708597ce388969c54cdeab8cc7f2682f61915b9d5865843e710cdbc2866b41abd5177b950c6eab41d7a1dc6a2ba14e6668e681e4de9a3d75514585a7c6ac1aae2bba3c2a832fbaac5d6255e694cf7c31ec6564ab8b1659b72563b6ad67191a83a85926b195b1641bd10eeb72eac4a39a7147a2dc33ab565be62e854441d357beaae8533d72e666b9f0caf1de922bdadc34796d0a59193361438718348653b762e21112dbdd3beb11c735c32f9c31ab451655e086ac79cd6c494d169bb099c65f4b18f09bf16cababaaa3)
(br 221
(br 68
(br 105
(pk 8 30 0x248b54bee388b8670cd562b9009e6fd3c879734c6b0d76392e590196dbbd7e5b019d3207b96fb133d9aa71588355658e6a5d8ba3ccd2fbe26af32bb96d721ec956575104f69baee4b75a3d2e031566ab09964f61d01ab57e8f71619ad5f9584a83a8bcbe96ca3ad5a241fc11aa0d1ef35451371cb2678ecc1e0196cef1692ef28277a3d5a3f5d4f6a30a4955803f2665dd57845b34aa685550b2bf32550287)
(br 141
(pk 5 11 0x2b4e7827f1e1e82c21f0b5f5ed8b8ab4ca77e5b)
(pk 9 34 0x348347155c045ff5247e89aee6f71fc8ac6609e62af9ab7069c5c77b17c098aaa570ccd798533d1e2f9ec722ef9ae580a5570ccf44ce28bb13ea489b02bbac8e209cd6f86a9be3f25e2ead7e07f4b356c12cbfb3b665b9bc8ac1b4c5cd3299595bcc7e357781fa6d7ce2bb848ab912a9ecb3a56ecfe90d7237002abaee83adc7f9a5579588957e6596ccf45fdeb0029b44c24df2aafdc332ccf58a3d56b755feda5952eeb24901cabd32af24b4908783766e50d514fc904499e35ad199546f8de12026aa6e7e778ac79ea855c333c170cf3557f5800d382678d456e75bbecd52fe7f3872422a50d5bf23ef58b8454e140ba89969c4bfcc3791b108dc80b9628d5e67939bdf557ea6d6c2bfb4987e8ac25132c43cf20b913ea8cc272a32b62bbdba0ac8fb70cdf56c15ca9d5956cb9325c158f8bcde89b084bb6d2977382f095967a169b9889218ee26e3f820b8557efb33dcd6d445b09652179beb2cad1aa0aad9bc3a30d30dda5f5ba85731133ccbb7037ab8d5515f2b59537c7ee66f5ed581f9abf658b9d74591ff0c73f0c772af0905848590cb21dc7e429aaaba65596ebf7a0dc6a87d565b67e69265fc2c799)))
(pk 9 30 0xaca75773cd5e8330ade49f91c6b5a13cdb8b6251e551f51fe4bd3786af2d072f8864d3707737f172ab8610d36845f327d1f07c6ad10ca2656796b3787d6c3f5fda50772c5798635227ad6ead1aa245b49b2e08b641cd6bccf47b172db3f42b86b10b4be8c463e834d516d7cb57ec3569a151e3f6ceaf5c37358c593762e214783ae188fcb9da10945adee4b9830ac1e791abadcc1bd32d500ec5ca67e8358946e41ba0c295b3720904354e2dec5315c1736b41c386e9ba157a0260d4796a80770cb9d09758bbef9b5addd541a8658a0d072d56b17d5bf559d615fda5c31abaaf62f8787babb587e262fa31cdecac06dc893fae219af8670619db80506de8519b936b8990bd53868f47e458f95cc58e6f6d65c9915a2cbf4c650132c2d2cb24ccdea8c86699ed1646e1c159))
(pk 9 23 0x1ce44e0d2183ce793cd2e4cb868f0fd54e1de8b92ba6ecb5b9728dad16871721b8852baea1ae95f7cc0d66fd22975852e33cacb91ac394e2c8b121aaa28562e77d18fb3543d1338bd8be32cd10996ceccd0f3f0b78be7f24306e7f2615d5a9bb17511a893351839ca9f465860ed6ca23e713256c98a1c9a78885073b15dad954dc254fc943618b68c77ba9524c248c1e9e2d63d8ecd7c6a9bdb8f63f8704a9c59f5771ed5a5e49cb926429b81b9ad0857a61fbb3aa8cad03519edcea6c312a47162335175a6c26462412b605cd64687712da3cf6e718737530f35609cd7273fab745a26c2bf9186a56e646a645b92f8de6ac2d6fb1cb542a830e426efeca970a914bac2fb355ec8339afa9a5c5ea1a2d135b918acaf2e47d57ad1fa15f13ee2d753edca981d55e0d94b92f3980c66c2731f06af36f44fc87e6f7d8df9504a7068b43994ad842bab87dd9f43eab99e2b412af136b327d9e5c506a653154176a87289972643c320abecbab7e6cb59)))))))
(br 186
(br 113
(br 112
(pk 7 27 0x68efb133dc353526357bc2dbd2f4be9c172c8bd33065b113a76e82e8371eea5d708bd32e9c49d8dd89a9ca7c3e4e604dd5ddcc1d71d7a8e94a19a71f0647c93bd077e9cc5e3663500f96f20c93f2ab9aa0d50f4bb9927ed59b2d63549b535c744dec1ddc7226df1b3366866cc298ba9b218d50d5ab3dd1)
(pk 9 48 0x50c9251d84e61e9251dba1522bab62b54c5a1309d92d757eca78ef745a0e73bf76ccb01069bce7573387df544efd5b4916f6121ab7ca729ead2e77d2194d7613040f0f84b9f907cabfa161e70a1d5ae68f05d3439ccf26fae7c75f855e5d57bd8b86ed0a3dc3ab512ae2c87a19bfb2731969b0e137a7d320486be516e667fbcbcc2107d2252e44c04bdcd6a873ca316adefbcf216fae3a3c64f644bd347539d996ae02f751730594d05c59a61cfadfef56eb14df7895ab5e82d058339c466f1d97f93df06ad4c43eb244c419df0fab197d3d84a94baa2e14079920c2265e5cebf2f0bed45388a0eb50fc2d20207eb2ffde4942858d74d69738729c4ad9cdf4461ef79ec6a55c12dbc957651f53849ee5e00a5e084be99e4ddec8d068f227d2fe0561338483fa55a2f263954f44467b478460a9df62c9722d2e4435988050e80733e15d90ce050aa5c8a194d917aca25e778054b813cfc48b07ada1cab9c6ec2cd5))
(br 140
(pk 9 33 0x2ff597e46f2520187e4dc81fa64dddcdd30d2e65c864132c2e6bc2607fbd0607af972491ab2e2e75f965584d77cd35a0bd9de5cc588b565faad7523378ccce1f871579204d6337e26aa9a8626b85415687741deef21a0f808d571a88bd05572f7114bb650b9ad797bcee1a3daca5065ff22fb5b8664e70bad483c5bde45bd957870d508c354e3a186a95d7b57ceb96883af6aeb4793dd5ee8028d5ab45ac50d5cfe4db0ee79017de015575f3c82e58f218059725d5a83a8c90f7574941e1d84015dd453671e6c11b2c2602995fbdee707572cbfa2f9050b9abf45a1c65d5d842d00d373da0c1a6f559db2aef80f1f5b2ee02936679aa558683d0aa19577249dd3761889bd97c483854d45946fcab0149a6015bcef86f41cdd64155fbfc937417653137570e3792688cda2d66f074ed860a1438d5c3bd8eccca23e8303aa2b62addb2d3c71b5a159b4b80aa6afd16379ee1b94d0deea5fd10af905cbed0a4c00e14c8e3168324ad99c6f7bb91bdd97233373aafb53506f794a8de9ac0b280500acef8a6ef7a2c679700d7e4b999dee18bef6a6327c5d803428af76f58057bd1670d6c71a616f9d4ad3497cd824b9dbde82cb2f)
(br 185
(pk 9 27 0x7973cdf41d17bec5329eb5fbeb2e4cb51f1af2a4fde6bd2672e55485f2831aa5f0b9cb45db6b233be925ccb9de6719954ed841eab0f9dbfaa6a26f65c88b5e46770e0125ccb6e513610d54bae587283285e67b1d2e0f43be95e6515e1f7d44c1ef7b0a0e86655f298c80b749b44d2f7f01eef48fa6a9ed4a2fa0c5e47af24b477c5ada489cce80b0835ba44dbc6f761ff2b20bf0b720e99d7ed6d083df6c2f2870ca37bd6c83a70cb994c5e366169956d1a3525d7c6bd7ef42ff253a19135176d27c3a725c08448317f39aae665a397beba9bd9573889f3419782fa28a53766739d74e6ef1abcc284985e6cb0af24cbad6acab44c44d7e56a028ca7019dbd32cddba9daac3ca20f1d8e45a632d78cdf15525dcb57a5f5ca8bc8cc1e855dc047ca73b19a89bc64aab55dcef8d506e124b8673e720eacaa55e17bfe844b93554556f67542bfe83cce529ded933d061bcbcc9185efa354baf596375bdecedc3136f20d3b379de0f99d057f31f59cd)
(br 95
(pk 8 30 0x15404e23500a5e442a77ca54c5258bb2a9a89a9ca215b4dfad6492f0dc90c2e6c9aa17ddcef85f4c2fa70bf2c10aaf8ad6982244dcbdd85efbba11e22e9aab50692a6fb8edd45a1d0a9bfd389df3b5301462fb58bce3614397b4c2a764ceb8b75370f17c85438886e6acb94efa973b0faf75e43b17bf1ac173d83c25db53467054e9222704d4e2679ac968120bb43fbc52c186ab5bdec5cdf71cde122f43b66c4107f4bef61bad4ed4e6a97e1f7207beb5e76872370d4f5632ab5577c42d0f33ca56bda5c30119afca7550fa2d6aa2fa19c129cbcb6dd9a7712cb)
(br 176
(pk 9 22 0x2cdc984dec8c1a4a972cb06eb64764d62e190280599d5dcb90d5474ae1b94d1647311cf6760c47ef33e03dc65397a4da45408f33b55bdaf97217991c7ef5b08565c627bd647716735cdd5569b96ca523b14ce972a25cdf86e3dfbd4e235b90efe092c5d93da5ef2c5adf54577448e8d2699671b0c66c029aaf788c6f7f3df4d2474999f49b045b8392653b905d4e762f13cedac6ac282cb17a4c1e71bf0ab4b86a711233ec783ef03e4320c39ef5b288ae71279ed7f1207246272faab82855caf8b7074d3be1dac5961db2c5fec5a4bfde693bdd26f4d164c85f0a3dea6878cdf8590f42a9a8b51589ed1893bfab0a3d5f0c82ce8a15fb4e577194511af921857317ab32e4d534f793fc11dc33fef2675b3a2ba8b49de1329b06eecc2a618aba6b977d070ae37d4d19fbc5f518237e0cb90f7d71984c3ba4355cefae483277a38d21ac9720f6b17b9cf68212284b25d354712c87df425ef1bf18b8ebd3bc57231aab9b11074d8500d32db91ba88370af445fa5188a129eaccf99cd)
(br 221
(br 68
(br 135
(pk 7 22 0x3ed6b6c251a029758b862f7d209c5624b5f5c317ee825960b92f563b1f985e753bf33784be87d05644dae4dea2970f9ad9682abca00f317a0910a6934789189cc139cd558855c35f0395de6fa67c282e0e84963f602150670a5e2250f867dde81e9290c6a9196c2ac5d625fd66f1647d5662e97820ad1cd)
(pk 9 24 0x16458f14e362e0fcd0dc03a2c1cb769a0f9c53c5967a3c136cd527fd6849529407d37347189821c73585cb5b2e67d3556267a1eac026ab2cdf90f94875c88beb586eca84a674376549b5ef301096143be8447c9e6b2f9eccd654461fb0dd1e1570ce2bd2ad583e11f227cb92e90c2ecfe0d567e98494f17822cae59b5167f55b098558b8ee2090643478b4212e66ecd7a85462b96cd364c51121f178cc05257ed68758b9a156c5549a096d9638c4d8051bc12c92e65f14a6f6792c86abdb99962c769bf84e543d97dceab5341ca86f9a389c38258ac80e1049e5f49afcf615d392cecb09a2c773985a459783a0f66e52fe1dce3009e6c2aab32dcd9b47de2ead724d7038abdd7c9acaf012b554ab892ea1a513ed5e260680c354e1fbe5d37105e4abf5c3ab2db44d2eb95b00683aee71ac4b23549e0d5d4b6abab4be611216aac3c16c3a3))
(pk 8 29 0x19335578537957fa732f0f90bce190e91e200c490be5375ebde32d3c2d8bf5785685e401b2ee47d6f5cb293d845e49d135c0ebd53337aa2a87b42129bbde6a9728cf7c5a3c8b1266aeca26715ca991a9ac5c0394e6e77ded0e3cafaaef2f62bcf37a81c37fa6ea7a5cf23e39fd42afe024f333ecd416a9bc3467f4bce7c206e67c31bbcfef1cfeb177be3c852160cbfd505ede99d00c1d4df5a98b955e4d07a101d55d9bcc9ec21f41b5878e62f50ee5ac3e644f0fb3c7d32cb0af0ccbf7500dad1ac824123e02fbeca2bc96a142d3ef09575d65c1a4bc4c1f0f28b2d006ab9986ac382d692f35fd03c1f5f19625165b3203bafd5ef45509461bfeb0983425a17b1f4cc241e019bb572eb841d3ee8e5d51903eb0bdbcd22bc7fcc1))
(br 116
(pk 7 29 0x57cb80632dd26d8b854e372abb64be657b1539cd4180a73ebcba97e989bfb3ed72cbe67dbf9262f7d4f05f720287c9eab996ecfa6a43995d93c0d1f0f0f7068c7bc273d62fbeb5c1309b3afde308f9cb60707b9af594ecde24d17725e7bf59a394789f9)
(pk 9 26 0x191bcaa4516c2d5ef38d4be15cd6848f1010742526f79aade68ec3db25f49996975f63be2625a24a3573885a51c273fbe9c1795617e885fa9328d384b0a0fc91972a2ab83d8424f28d3747bde6a86b16d6870deca765d13eaefb22b083c2506d940e6ab3b9739fc03a9ac5d3711c59df7b31713f82ff7a5c24c261e953de1711e3cb4f780a26ef889fbf3f8b6dd44e4311ebc89c99ef28a3539d9ac3c4788967f29b26853daf8509869bbde8766c0bc98b72e6a8f787fed44b67612bd6566c77e4d4d6bd8bec9445e872dd316c5efa4db6496a5c5b613cabf9d80991ef231aa9538a265d46ad5d0a1abf424fcd0c08cb74be5351e39b046af0bc9e950f96aab5cca6934156a3c4cb1d229efd971c73d34a689229262b9a45aabe91316e9df4ed5773514dc2a4532015376b5fcec3e4f0f3de3253938c426f4fef534b542d56aaed0beca50794e3f6222963277a198524f86178643a45685160fb9103a8ab5375c87e9b8efa330ccc94add2ab8706cb))))))))
(br 180
(br 111
(br 54
(pk 8 29 0x1bfef3d91b7feb09a4f5690cbd1f2d54a158941dc517a26a76511390e9a377de5724cd36abe499276a32fb76a913de9e39d2f7b513f7ab5d51bf8b97c472767f111c91317bef904ebc56aee58a1c8859fdef5f65525a777d88f7bdac6a4726db90793b2834ad618e3af231a708c6435f53a48d5276548d27e48f30c1b1337d16a4ad655593f645222d956a546bedc390b17c15d16221747a4d24f656eabe82b93372f484eaf9348f8f69e4994d38575b8926e0b3d950803c5b8a30d7c0a27ec80572d4e4f2ffbcd502f6bc892185b3ff14c2667fb226d2a359513941c0b38d5ac5dbe1c81a0bb53aa2b849aa7dec9f7ef5b)
(br 84
(pk 8 31 0x2238d1808378a2f09685bae705d4ef2257ec5f83863c5d68376194322d7c2c45986bf6e13770eb4c730d7f4c6ea432205d7c8baf2b54dcb5ebaa9391e25f66987560c744daf76c4a952b6dc8f130c179539d1c4457d1355c0e486487ce9392b517b2231111a86eca8f7db2bea41c91690d27286c3694913989b656e44d7fde29117bd6e0e4fa1a8922a6b72908fbd2aab6ce2e0bccd207115f6ec62d7b66b5ef0dd562720b9305711e2448546d0c86e3926dcd4eec5dc3073375eafc0b712432f93905746321b17139520d64362ecda617ce37b5b83a1f5386ec3263347307286c33359617c5790e2c06c9d59c362ea7292ffbed4c5d56898cb5a9db2f2aded)
(br 206
(pk 7 24 0x169a9768357968c357abc21caa714dfca6cb1a4f6682c90cdf007c5d4e2725f66db91a00fef7c54308adb3556e752a73a9d8bb36b4354014d562e039b54c5d36c354c5d565292a4f7bc0766ec8119176e2edf1aa232794a6d9a0b5ff2a6562cad53b58ab8153c82874abc94ad231c5f8a00a16521580beaea2f538c82dbafb47af8a6dc23b2bd45b357faf317b5)
(br 4
(pk 7 20 0x452a8b058a6615b1b31aa14882c486320ba6d91aa932b9c619f0bab3662c357b6b40e71745fbcfa136e584b9567c538ba14c7150858638d52a16bdb225da56f144635a83b4a3abfbb5ef8998bb8d17f1072d79a18e6a82cad276136544cd2beaeecab8ad78bd269c68b1a48d9f02af8ad5e9c717b5)
(br 224
(pk 8 28 0x11d1aa852f9c671190789198bebc16bd6147a6e1abf67db3e90d262a172d62e9b2b728cf88df6b7c5def139317938c418f218d5367ed3732ac5e4c9305ebc35678802d6926571ab84cfb62ee319f273b1417f8a0500bfb49dc58e9aa56864d54d88e9aa1e218ee3178ad4955d3c25f52738dc517a319381cca8d52f8014d58eb3e56b29c61f93317d7a90d533fda317ad38d7f49a93c1c0b02c0a83b17317ab31771b5e5b668535b27b431d44df51e123150720b84ccb5a16f1771b5ecd1798edf0c744dc58b)
(br 234
(pk 8 26 0x1c9c7ef2da43c5c71a9c31d8ba7b7ccac4ca75a99f8c5af5fd9471ad49b795fc051beb6ca8e3e77098e35f2d48df69338e69ef0149c89f160a584d079338b9a01d27654b78b80a6f82fa9c5fc98bd5927b265ed2de2eb45b0ddef2da1595db01e28c7108b721a86fb37d26716bf1714f17def99f0b69b7176452adc266bcd29bdecd5ed38cd2976def37c7198efb00ec2693c5c3c40dab2aeca8078b4a8050b)
(pk 9 41 0xd0077f090fbabdcb4638dc2d91d7ad905dced3b889aa1f091394864ab9693d4d4e0549ce312805ca805e2a261ab48e00b5b4ae55f65f5eebd9a6545f6540a05a7805719dfa45427162f7be05afe71b6386ac1c4f0fa2f285aa92d0aee0d53ab3a1f255af27b1776b8a129b44d17247194ac9e0b4900cb6e0eed715af49c2dabd5e77e553733e695f7682d2189ca2605459b1c02b8e674354cf96c4e5164d97c38e4f8ba48e7debd7f6682c62cf11f66a89ca4349b5eca957be289a83b170d5cacd2fc620ad7d8b80a9255e1f44c5e719dea72785f44d27957adb3552731c129aa92a727b5ea8489b17e2b359709862da8f2a4f26ab2ae28d9fb67702bb553738c2556cbfaf6687149589ad94996c62e2e62f946ac862db35daafb0145bd786bf17fb15e3119fd955b6394ce29aa2551a3ce2c622db17838055f12b56cd1c85f652b888526ab3e26cb7f61aa42b7338bd373177198b96d4fc8354d9a4d1e7bab24f36073eccf85867cd5ed0b6462c2dec5b5ad3b416d0a260287ce30d57785724ed0169c6576d8b9c689a6c3e1e223ab1afb4a4e3fa4753c0297b5e17ad89e5b65b69b67daf379c655e83995ad62e1ab94bfc4c4f29b5ef7814ab560142cc72b4e25bb51c79adf)))))))
(br 117
(pk 8 25 0x8309738cdba77b3404aa2aa7b58b5b955be87c050b49e29fbd9a6a5327c976f322c278e2fcd413c305ad8cdd7b75572607e2e262fe0d017985a925e0ada92acaa6987ef01425af1061193a772535b6e955f60aa4c8ad78bd94229b015be09a1906a513c5ead15d9a89f1c6ff68c85ea45aa7b9d5d388be1a9ce2d91a8482524165289d32ae4ca6bf0d6fe8b0b55755b4fbc19e63be9d27581d27aaeca710119a26d649d3915f736f4fa27a4df4326ccdd8bb9296185)
(br 123
(pk 8 26 0x57c33861689b99ef2f2991b888fe84a6e50fecb5931c60dee37af98b9102fc949a7b48bab428354df117cac0a332b5bda7229dcce37e92ff9a18ed266b4ab4bf96930af281ad0be28f19aada4def2229b0f8445ef29e17b5fb9f46f31deee30052231ce314ee49d3497bc2be55f8ec73de63a7f31ad497fe6337b8bdf43e0ab8da431d3d568a17de50a67a96c99cef47a0cde1f66a9a6ee622112f11a7afee4224fc27545634915f7687c499a22a315bcd9a10b0c3e01b8c93d24f7bc5e696d4d5)
(br 113
(pk 8 21 0x194955ccbcd7e2df0cad33b4b9f90129caca5263cd3a957a45dbb0beb588a29558545779118b4152693afd25bbef3c8924a30c34740355d26167971aadef610f8acbf0aadc5e02a3c65ef1164f30bdac05eef8b0aaeab0ff2cf3a42f23127356855f112b0be8ad573bd6a4644d6f23394e74e6a94e70e4df50670c483a498480be82f9c8c1b8d9854cf62ed90123326cb0bcd58d5cd)
(br 95
(pk 1 0 0x7d)
(br 112
(pk 9 27 0xe1b5f4cfa38667dc5e0ded46b0a2da78a195ce224be71add2730df49e2522a480bed4338d352635467bc8547e4f223fb6f8d7e2ec2931a99ee1918af943464404b6abea1d33868d136c8a8df0b298c9aa06ed70a1aa446f0b4741aa37b507c6a89298dee25ac2a78df0a913d7b868e863b8b8e076d4b585a713c446f897d05bdc046ae1e7398e76a22fdd391b096bf4357c81670ed53c6febeac126b12a6c5b0e9c306242f399e09c271f421dc6a2d615183561ec815833548517db86aad584de1dc6a92d667bb6150d55f932dcc3261dc8d3c5ab5639cd553237102f218511159e53c21cfe989276a119ab56c2161abdc160dc33eeedb582cbec3d7dc812fdb65ef22a0daf49a6d1d6542aab5a8bef2e63215491580a0c6ad96bc443a1a8581dfdc57058899e856f81d1593c5ea719093543526cabd08770949a0dafb9bd)
(pk 8 26 0x538bc7660b459cfcc0d326906c9016c833ce670976d9556556849ee1ec50bd6beed656956dd478ecc64925e45a3dbc71d5d84921a250b3866b2f010f93ccce6ce5509bf10a65af095f299ce14565f37c45f4055635518f88ad6a1d755243e49fa65ad2c712a0e167dbd611144df9be0af997b0be2d90a83493a1bf2fd14cf3ab0ad8aca21354465b05c566f178c7685c381d065526f4e11f3f72f889a85bb65869353113e9a9b8855a16bd09f293)))))))
(br 198
(br 153
(br 96
(pk 8 20 0xe3844d51dfbce2321281c560b96c678f3df7e4938d7d4dba2ee77f966511970ecd9d24f7f92b46a868bf1aa16e19bee334eea42255ebaafd1d093bccfb253bcf68a626291105d306ae6ed609ef05b4b74b5122a11536c9bb627be0be9f74906264f092485856419abda7bdda52f738d3156854d95fa689ead5bdfbdb5dfbb44dee255d7de9238cc2d40e9205c750afaad70d0612cb2fc83714791457b64cf535c31ee9b4b58f7a12fa9c1a658cb125bb9)
(pk 9 25 0x3cd267933b7b335f6ba2c990c7122d5ed07de56889df91df7e388a7631d35411715add455e768621d0c75b5aa9aca019be9cb6e19c6335fa0c2d7d24d057eec5912baa4b2c4f5a996d676f89045d3de6a5a331c63a6f1ec2d1aa0d7eef190cc3a5b0b2d416bf3b6e9b200d241aa77beef0456f27bc8a0d4cb71e17d5a2b5e8cba68ebde862d26fadb71523d9d96dac6596ce333a4dfa9de7dc41bd8cafd04cda72fd6c56f20ef68be092ddce03a0d7e6fb6493354594267394efccc78e793658ed0a6a199d9096b1d1e524d56e934197cce0d738ca3c2c2bad416b60d64d6e8568518b9d6a32530bcd0de77ee66c9338ef582d6ad08ad7e2f897b20cbda76950c1647c286b267ba6dc90a35f9003f76f339ef92ed5923cccb6659e6fdf617e154ce26465a92989364d94a9ece38313))
(br 165
(pk 9 34 0xed676ec143915ee65a14b2116adb2e2bdef6d233a34b9df8238e1d62f70bbe8f054ae5da117a3d5974c99633ac8b2874b94986e599e0c0d43876ae33036d45f2bd7e06a1dee55da99cf6bf42aa8adab890de412bf4a26abaee3d80d22256a412fe6906ee5b661ab992d59ced55d6acd5f9968358ae57b4dad0bef70a871f1f7e09cb7b37b50eb24d5632b515ebf0597d0e7bc0d6b31c71bde1605f1422ef8d515ed218e3565c5f6b5233c3a4e55dac12b01757036d53c162de57aba2cbdf078aad1e2b7359c53b8cd6a66aa8b37234ab97bcba29dcbdf72d0e4da3d1647ee231aaa4237b18f1d2b4ab130ae5cdabb41e2899075957490596155368f7156a1f6a119aae5782efef0d58a3bf16fa49b1ef77cd2cafda845932d751e64ab9aefcf68732c536de08566ac216559361abda7c90ae15ec21d9834cf573de4d6857f799a4791e5863e92481a6a858b972ce595f34e5c5a6e56ac88cf733bacd649f7ec8e28b49cefb1705dba83535ef6cbdd7255d4d72f582d0aa4139930c746b9589ee6a9df6c855ef30d06535624c2a0bdeab29654c36cdf97a82b720fbcbb9ecd524e920745335df2ef7e83267564ab93a7f9)
(br 171
(br 157
(pk 7 18 0x2338f960910d5ed2279a018cded92254df938ed491ac5bb009a26a4871aba4a76720da9950b62fc5291b3019d46bd4382c2a6fa2c6a99eb17bd7ee205c53fa1d7aa6b860b0166adfa9d9b723be4583a357b462f054a18baa32a73b7344585db30d505ad501b0698f772eda1cbf57)
(br 155
(pk 5 7 0x77859633e9f49d972035b29d486701ae4ed7c65a791318fdb)
(br 161
(pk 6 12 0x5e98e1aaf6bf4588d0b04821a05bbc82bf18fc51d847cafd64a6cb0cb31caabf3b5b1d8aacbb5)
(pk 9 22 0x7b842a9354b2bed90234f4c13decb1a608cdba86251d7265859737eed1a4cf38fbdda07485ab9aa7befc82cb34e7342fc0f7215d72aaec8231dda00d556c49df95e2ca09056d72526429a6554115eed192df0f357f65229de8622bdee67a14ef8950ead07732e4d72415b1aa1aacd117de5b03aefab4d47bd6ce1acafd381ab574315caf4bf7712b8badc5977c598b1c4a505174cead67453b789972cdd919aed67e13b65233e18fbcb7e43559a0ebb692bf1c4aeed297bb509b21aa570afee520e90a035fbb584277eda1eae068be63c1157cd2903a713b76e0b08efb45f8eb172b4beb23b872abdf48f7026b6187f176949f1971bbdb5a5ffb861fc5da531d658a4cd31dee460b3dbb4be3553638a08ae6f9cb4bac4e26aa67471ad2c96fc94ced4639abf08b2ccd019dbf27691a5a6ec39dacd8530b8abf9c5057eb732d0f5a537b2f84ee9bb4e5a1462939622a00f6e462139356431deeed43a156c618cae6a5636263bcb112b36ad66b2cbf6a3d9ef0a15efcaa3229d36d4bfbd3dd7ed2852fa26b562ea6a90cb2d4e195b14adc8e1c65a4269359b90f))))
(br 157
(pk 4 10 0x1060f0d9d563dbde5b7677ad54ca4deb9)
(pk 9 28 0x34d5c55ccddb7b27c3ae55a6f5a96caaedce29a70cf86a607fb81d89afd241127999bd24d3135383c07c38756a3e0fe6834336707d96f2691241ed0d9aba7b489dc12aa568f9a5bc978711ad504993de46bb9f72e93429de87898971216a8e0e95732caab96846649bdf5b5497abb480627c9248f89f0e1e7913c3a27768e77918c84fd95516c5b4f7947892d5119a94e035c905ec47b2ab4a3aef4eb255c663e0d4483ade2c9d84bde1361e0d79048fb29ef930a81e6ad39756f155ec82862b741aea8b3b42996465b1a9ef1aa24a7a197523f24b9368a5355dec65914b2ca9ed6e1e9fc51573bdd9c51f3deb95587225345587b2c25727b4295a6a8f7c1c5c89ae61c55569d8c84aae65bccb8251a901e7b1c8e93d4745d394919de0a9913bae5a44769c4824067b09f59d3316dbcb967439db1fb53c81e2cf92daad434137e9d0a56d5cad355167b3384b49bc6595b575dc8b934a566a15241aec3540edde5c3b12ef2aed47b53c39ef47da795695a2f7eac2d79cd2e6143ef8b4eab43d5ca57f690bdf0f7646bf1999c640f55bdad4cb459bfdc7120d5d0ed1d0667a15c33bc76a6f61aaa441abf38f77e6776996b5195c85e1)))))
(br 165
(br 230
(pk 8 18 0x22df9af76176c0540ed63979a81c056176e150e3788a2d38cc3497bb0bb60d536fe30d48537f8b03a0d125562612d60249f24966fc452d5e0f913c8b2beab1abccbf66864ae561b315608270b2eb47c648440a77c8a11c2ed9bc25069e2e7c8acad02bb66b6f1e4d558b65577e4758687209075c59259af67949c25fb2c2c49a286b342d28ebaaee46f73be6f39a283b246a82d67b09ed)
(pk 9 25 0xc266a17b457a07459af52222b565ef0123e6690c99cf75652b64a5af1a9ce851a9ec567155a0e6888cba19057ced8161857bb632e09ec2cad388aebf012905a674f6edf9118091f56d422bcbdf00e85db3562d0e550938afdccdf4185dc0a1f158860b99aaf7a1886a883574d7b30dfc7c747d279852b557132af5e347ad1999def2bc0d09797bafd0a8358bde8c37b080c115f9a65b8c9256ac834de0b85a3bfcc561f55956cb294e64503a6750e6f8de6aa9a2b82ee40b30d06330af029641e2939eccb494f0cb928b334bdf2a69bc8c5681cc720f938ddb6a13795cf6658d55f99cc33b4cd599b0620e2e89a914964cb37b34651e83536e40c7bbeb47996ed37b42442b87b9265a1465e748f9245737986f2a6b868515e8f45f3335cc2d0fa2cc322c6aae4e30b40549c3e619172c2c95db261b97254d5f11bb61c6f290fa1d25565fd781a2b38d0c48555f335df905ec2d2ac054f37517da1aac320808ad730e209aa37d5af86a8f996171d))
(br 171
(br 230
(pk 9 29 0x299aa9358ab409b929fd2ec2ca9bbef3de1714d397cad278ef2b42c12e62624c1f205a993d62bf737b8cbb92fdecf2a453131974e13ce79ed065ef2332b054776ad9ceed5fc655a76d7919d4e47689fbaca2cee9d96ca6f0933d0fef5ebdca48b46b1197356883efed21f8643c985207c89702766f58804ed0c54e0f58f9737b854a4d500a560122d96e27912a65f2c03c4c82f60062b62ead3b37c10aaf5eeb15f32a4ca7b13b3df045f4649f91aa32b2440b2e48a6ab2ac2018880b793bed99743b2a2b25ad7b28669ee605db0f8816527bb62b825b014b9851df735880f5a6549dcf796d72de50ce37a30c235a01ac6267bc7612b1733de9e9542b5e3df5fc8f13794f72ca2514d6b2cf7b99cee50e5f7953fb85247724f0588bd9db111bc4504acf32e73f73662641bd2e52664528959ea9251631d0e18eb60f2b40ac513097b95acb249dab527726f0cb229e5cf355)
(br 182
(pk 8 23 0x3ef8b20497988cbbdc65f6d3ac412acb89cd6c231612a5d1859250282c55b90c86a04aa82497794e9765a2ef4a71aaa47361964a533b1349c147e7eed1ce2e5bb504355494f0d6849f7e5ae416ec932fb788c6a1a2bfbd33a61ac46ab509da9a542d7b342ca098e7b17e2c6a9d9122d6d5a44fb42c7828628b25a6fab408b372015e8597bccf7df959ee924be8ed78883a077ecb946c282ed33ce5b132d86aa96976d4fe4022b4120ad807c97edd9a86659d5b94f)
(pk 9 25 0x4a938f20fcaa5d2a02f35777c57e05b2c6f597b94d683bd395a4682b65690e853d895c57c0272d6dda5265a9e2c4fb903d2704d680aa8041ed2015b6bc110f31c520169f7918d597226732264921981923925508bea7124f17fda5256292dc311962b6903c7e3a38b616cc7939d99c66553df25de2f8aee44ce815380ad425b3b5699d7be5c8bd65926264ee8b3bc048c9fdb0adbc0f5376bc93d2e8715a0a2cd0bd8033365d966f09e668780eb15faf457db0b291c5bf88af3db4903803e5bb6bddb3bcdfeec303c668443dbe15d64ef889e6d8afc6f7dad81ec3226a4c721ca5ccd51decd2d9edaf09e6aa5d84d4d0788adcb6beee01329429bed096ce777863bd9109d9227f7ced8b604f61327113cd3488f98ac096fb414bde1ed79ef096f9bcc74280359337b5962db829709732c996ed8b0658775919f61b17cd44c89bb54ca56f8ddedb10cd357a354f7b8903c594d38d566a4efb523986e58af07ac48c44c7094ba2625b16d20156d8b9069ad7af83d98e2b092b9961ab7e49d38a555cc59754be642b2966befbcb964f30d5096d4d6bd17721cc34cf69cd3981233b60301a6a95a9a010282b0f7bd95bf1e79f6842ef8df7b3b62c4acb996171d)))
(pk 9 29 0x1f972c99c538ef87f2cb92d5fe1cef5fca7cd0b4cb49e6f79194b494eed7e39917b29d9de48738996b9551ce9cec348999cb604a7126673096f25eb4761e0cdec0457a3a254860f58835b2bf3787d9a65ae5cc2c03da3d958b9413302dd954766020f4f127c87c246a020189e1e7789f4e8736391329edb191aa87bf81d37d6926490fd6866d94f1aa4b8107f14ad075e404de32bba5f290452996e1927ce73dde9c04354834ee7208941f90053d54a7018829eb222990f83ede2304ef4ebb9c35b7962e460781ad397ef0a8d520808c8cc3f2e7bc82b716668c8d4032d51aaf2b2214a701d6c4f8a412ac38774c4ff2f6448293b6401bb9a506a49aa466f198ca9d06f7aac0f65a141fb92e44a919626bfb49c50799cefa3ca556ca6f9debf3d9dd6bde56a9c49570465b7882262c12832e4b9aa3b873c8123ed25cef3be7b4389f435c99656a4a3a1eca1f1999c642c790f3b6532cf65537fbe1))))))))
(br 174
(br 112
(br 156
(pk 8 25 0x9b94298c197de4031775837b773d62bf35b1a48372b35c9b89afec1bec523a4207e10d47c11916340e25a65c5026847e7101ca2df3598cf66709ed106f6156bdf66f1fbb4bd49bedaf26dda3f339907fd9927cb0d587b0698daf7fa153733dba832337d594758657562e799c5ec3ee0be4df622e7234182e1130f388fb4483e2b0860729fdb3ba0cc81b8cc99276f6a3cfdd5962ad2c56ea5558077bb9)
(br 90
(pk 9 32 0x7f05852ef887c564644bd05fb45ddd207f715a5ede331919f208dc1f813589bfae633bb9cdde0f1583df4dfc97977767d7306babd3773c6c89c5122ee37b739df9cc240bb9e44566308cddceedb439539e03b885eedd8a01bda957fa343ffa839ecdd39fddfb0bdc1f730f3b47f2e40fcf389cf7695d58e22adacb2a19ac3c4a5df9e509cf5d61091b850cdc3e2b6844241d9fdbe2fb5374717ed8cec038843eedb42678bd4cf6e7195f89cbb45612d8af7b108850bec567d8ad24bdc4257ec6abf7b0bf6286cb5ab3edbe7df73b545fda7b9c7b744462df15ab2ce5c541a4bddba32ab6b40e420f166dc35450da91c212721fb58dc4aa6d44ab58b8817f66739c7672954915bd9bdc66765f22919c46f2949ba6dd1939d5a5d47eced7bcdc81c41bdbeb2a077312a0eb1922138c176176399684bcf697dce5fd038ac65072fb9f8a6177915fe9b8f73b755fe5f2f0932d2282e32ab73b8ec2de711ba765e7161095122978d046adeee2bda436a23f2844e5a174a37b5b9)
(br 78
(pk 9 26 0x1f97cc8c245682e739d07a473bc4a49ed9d8f6e74c5e9febca9adf7dc0ffec7caa3a71b96dd6512f3cfbe671150cef3b0fc4af52e82d6036ec79e73a7770adcfec20f9d4cc72c9bdba15654360a89fdbe15f3dee370ae222ffdaaefa231bae3f55f4d6be6f9f633ceb72373cae29b19191299f7ce1147b16c4e781c0a9bec8efba67ba37d11410af7e53e71b8e76b33a6dcb19b42b731b4cb8e6d63246572ae56bb9ac3dcf48e04321bbfdcf2fbcc28defa1f8da283fe6d2d6b72a173cdf15bb6d0ac6d406e1e1f8937ad49b73d2e574182e2f42b3cff11021fb7d4db9eb5685d4eee58df1ba156e8306eabc0395ccfcfe7d88ebcf220f99f7c98e7355faadefb68e609b4b3bb1b23898b1f1c31dde18f98d918ee8ca95e98ef1f9cbd61e79410dd9c8c4fbd6284ce0282c303804d1c15f5a6d84250226ca131ce63667973b19dcf2b3c9f6f244c6832f06f6306a082e763b3b914667d8798f7e5dc2b8de4505a72a37aaf4bbed622f2cb58938e0ce0f2a39b0d845f4d6e53dd58a0e65758b7e6c62b18efc63d21bc371d5d5e891dbab12b8287fc8cc62bb9f06d4731cf07e55c731c9b2b8ccec632b03c4857bd179140771)
(pk 8 27 0x5e8cf35234158a36081d12f72ffdaae98990d87533dda73e0c1d64303adf00a32c8fb1d1afd2e762a55c3df15b106b04828d8cae08d30133f096a5ade919dfb319f6e28a32f99f0a00f32957931a339f62352f82e76dd46b0b3fafc18b5e731188fb69adc8d5f6e818a07614133dafab20c67cd57e7daf69847d99ceac151106209f21574ef4df1171d7e6ccb16304afdaaca51397f98e1b05d21babdecd6abf82b76bf2381b8c95c61228568634cf3191a2f7bbabd2f06b1288cb752e0f55a340ef66d7f38e7fb1f69509a671ffc6add38c7d9ad88659e5346b71be0ce759b9))))
(br 182
(br 113
(pk 9 29 0x71c8c6c1a9918372f294b828bab9b1ba9ac48dfb020ff55cca13aa8d6ccc63281ca57e92bd7d8454a3782f6277a9b095c22c277a9a1cde02d645511ec1ebb8fd25ad5a1d48afbe63da339db329b91cc5f1a0f5dd9b06dab4b255e95309183715d041f4d1ea356112e4ae52b66a6fb57668f26ccdaccb87315e1c1a63610119791788d1bebbfa0e6f568072c9bf6e111dc6a080987d9b5b96e5e2721bbed852f17260f9db592fe4b72343a3f98b6358b25dccae6cea0e8a19e57398145912dd2eb21bfccc66f6b2ad15068b4133c46346f73d5a0f1bdc68f39c399d86c402871d9a0e836b3bd723519792341290132953624f5af5a4828c7646c167734198cac7b1cde4daea674b9ad16372f24d168f295043ef2678821a5e32524744e65232bf3199e674121e3d45062b2865e5881308c5a34b39b2118ce398db15a51e838ac76602d652469700eabc599e45c139f900991240a5d5a1e73b9cee73c4aaae31c6b37ac46c1671eee4031e6f5595749f22332c29f)
(br 185
(pk 7 34 0x921fd77d68b41bdb485a0183d1eba954ed806251f7f9db6325d64d69b30c644387ac5af1d9b4b9cc319792a886ac1d198aa04d2b64b9f9bc0155c4bacd29d2dca0dfe87378af792caacc60f0b4034f8ef08f677977765e379d8f6aa1f0d3cb59bd570288f5d5bdae8849abeb51612c98c043fcf)
(br 95
(br 239
(pk 8 22 0x3c97fdf0dd1651d25a4be1299e5e71c5f4f582e0f15709577655c7ca645c10aec72e03a6345b4a48bfc14f80726ccf25a1ff59596d857012ac17c4de33610f8bd0773aee643b9229608cbc895a2e72a8a5679bbaf0acdec622e8956dca30eb1bf0aeac2153459ddc893ac0451caf9e089472b5d42d00c1eab0fb49bd84665534b5d5c87558ad172e35a3c9fd2e2f291d75a51751e335dcecab8ad572fcf7b)
(pk 9 29 0xac396564ffc137c4c37f9db45dc9c457aee4597bc8412babd10eccd8e0f00d757df7c50ef22fbf1dd5956df0bc2fd6ed93e04fb357ad9ad8c02015dc7f1796d7ea2f8a3d56b9323578d65e5bf2f883a26d3ee7a4ae50eb6c679cd66628b57808f9e5562b45926af2e050c14f9cb92977fafc82d4ee55eb3a7b0fae556b6d5469d6de1d491d9a8aad72bf4bb4715e51d59d42a0e7b00c2d76d0ee79bc41c348c447e225aa39dbb6ca30a9743957bb8af01758cc93147d6ec27c0b1851c9b41f58af493b22d2772edaea294ed24b758bdf3dfe1ed75ab8fe3b71806535ca499006baad984c7666956daea2bc03a21dbdd580d76efe71bfd72e796c035d49b0b40957632b1747ead438ccde7b1f19eed8c6049f3cb783c2d00cd724d6665baeeec28e8e1a71aea168069256325fc51072b0c96dd133d063b37f87f4283ce956dc96bd7715f5739ea39079731b9c7ed2f8924bc0352d02a201b478b570bccf7df72d6d84c72f8a8be79278264589b0234b4494d1c0dabbe2d20518c0dfbf7722c8b0d5dcd5eab95e15d2621b900a4f93ef85f265f59adbcd6660761d84f20781e66ae8b6bcc6225b73a1dcf378cc7cc7))
(br 221
(pk 9 30 0x217a049342655ecd97a42c6a273bd8f6be5d4d47b2f42916a3fe31ad871bbf9e60182178fe00936b741bfd5a67aea51c2d00cde8b3d868bd3e0053e5f53d6970b40377833e70e010f0064cea88b44202a65b7f9ded28327c1f72c273ae5e47c11c131eb7315e7140e3dc787d72564132d41919dee7958f637aba5c4ac1ca3c70cb88656c93b942964766631fb9da5f13472f09b2b6974a02e772c22a6e72ea4d62e5b1806484ab212dcbc9cb015b66951d192af5feae0149ddc7e4911c1972daaabadb5dca38cae5ce05d6068bde5bce7834cc374adee1d8419ab8fcde333e3e47c49b9ec65b298fe175bc1a01d5a6e87b362eb7c97bd1be4c1dab9266607dc8fb2ed3327c482687704dadf7c657524ee46a5b85005cb37a6d48e00e6fd5c436255c5d3df396d72bf589368b81fd4a0f0ccdf26bd71dba326f8898d72e23edecc63675624c6f6e07f8d6b2a176a842951922e6faddcfa231bed123babc53f9172c50feb78be657)
(pk 8 26 0x57d6821f19bfd16c20f1f9d8f8eb7fa3cb282333d9de2d97a2cec6af3d95d674590f96c035141d573b0dd2e873bd162b28f72713b7b0699e331d98af2cbe2169c4e7cebab087c7797bc90e7e1de0e95c10fce21e731fa2ee455cadf15d42d6117a7c4263f0fab40338d750b5cdf1478cd720f021e2732ae31eb2b5c83b3e77525c9b0157500dde72ccd841fb193e0479d63f9e4f6590fe5e00c5e02c277f386373d66b77ae689cc7c5d27c5e02b93bc3f47172f8a1c7665b41bfc71a25d1ecbf9b593e1fc3ec2de0f89f79023b97617355)))))
(br 92
(br 156
(pk 8 21 0xc6e7825acaa6719613d237d16f63bd57bb91f248f3d98dc712bbace4aac250c5854988dd56e782445ad7a322dcaf6a4a94c1a6388397b2943750d05264167c3a906afec63097dbdc03feab00e15bf105ba52b369522e34a68343286171955b9fda479eec4f20ad2ac65312935112ae21ba2c522bc123c2a12a76ec27daa82a83158a56f8fc25ec23fe8c0ba9bfce2cd955275e33845c54c0325646bccf162951916446f8119d548bcd82acd93fad4a37f2c9e7b44ab3d1eb15b)
(br 94
(pk 6 25 0x3b48a3cbe4571c6676325514fe8c24fa057231eb19592ba9bd6a3a9270b9ebd049a91e17376fd0e31adb5eff)
(br 202
(pk 7 20 0xfb6bc442b7b2a7fa645d32b52a472afad5dc059515ccf294bcb22f45f16ab73196e82ec252f69af511b824872b4150c93b50bd49275623e64c4372b88ee5af29df85e93ed2cdb8950bf4bd9ab5cf6549fce6d78ae0262b72dcf254a7a4b148b5adb90994b1a17a4de34789fca57301cd3ee7d8070f)
(br 96
(br 232
(pk 8 26 0x38ef18d4a736ff5c8939b3b1af6bc84954f1c118649a557f6915ebb8d4880aff86ec36b5cd319b47312f4475e29ae7fdaf4c42ad601dda171af7694d4a0eb9498ae6fa54bc30ed505cb769dbe8ae934c635bb04ff7b5dd0ed6ab15ef19c51e5ca0a966c2b925dc54230669fa2095bc6532f7ded2092a71465cb5bb79882c36b2d455da6f634990692632e5098482ee586e478a9924bdcdbf6e5c8a42504aaf267ff1560c33d30163057f188a32d634d3ee29ed5b1c4672951faee5b47a4de46a442a6338f218561511015dc6af2e6bf31907b5ee536eb6ced737d7ba3dac170a8e282955eb3a9a379e412dd4b99e57ebd47a0f6a999cfb1a2e42e631dbd8e821b979075e7df7fb)
(pk 8 23 0xa777bed05c446a6730dcb424ede602ce91e2bd5f9cf965b8f826994ca644bc7fe9b939ebfc696ed26d5349c64676dc71a28fc371b55cfec221183af0488aad2205cb7d2415b806331f9debbbb0dc09bdc4ab4da96b24d2b61df6f31a7f12d08884562bc317ba4ad5d8ead1d8ffe5b465b8b646896ee6a2013ad72d7b4c6ea54446ed35c8affc371ecc79b29ad8571eed3fd4e08038e8ee189785a892af770fe4977021f6b72e99d87e5e72d15f5ef1a69cb9641228d3efbaf75fbdf))
(pk 9 26 0x84c55edf00f2c41dbf6afae6768c656e613950abcabb0f37be2bae55777088ed426671792a5086f7bee783cb36e1cafd218ae3f057735b92b951ec7573dbedefad428509d23b0b58df120f338bf36f1d6b2b5772dfe4538c84d5afa2f095dc95733deac2bbf010f6f3951784f68df635cf4a06d8883d775c946b4bb328a3c031788aa21a931d12a78f3603856e39de52328f0abbdc1bcc91a8cced0ed655010872bb2b06ce4048a556851e31d0dfe59e6768098d5affe594449da7b15dac26e415d8cb2e5848d525c43180fe312609644a80e839ed721e8c5c9129769db1bf634e6e4cd84ddc46c6595abfd0e39b18c82ee39db19d092a94a9b7c479784b3c8ef2d12b7abf18c31a3cd95c243239b490ddbaf1af57e7704838c6df695320958ae8ceafc1f565e85fefaf28956ed7ebd0115c8a37be575dd6eca915cc2a768f0d51f436123ee4287dc1f4daf8d249251a1cf75b2dd64c3057a7b8dcb90bfd90545ba538f05c19b955c674bf816bc872a8bdbbee25412b6cf3b63a6bc874ade956777e1d8f4c57884dd99e5ca942a4a86ecdb5e41878d6185703408442205268555afccf5a118ea2473cdfc2b08c149809bb39c68ee995b6fcf21)))))
(br 202
(br 113
(pk 7 26 0x37ee5469818c99270a696324e0cfb01dcb64733c2a3252ad5b883b74781ca8667af5576bd2c8ee7c692653d3c78b2c89ff18ead320fdab42add292b86fa4fecb2f199e855b35fb39647576652970aa86ad13e454a02bb7cb9fb2a18d72cc34b964a55ab7a64fe534127eac8b466770db)
(br 62
(pk 8 36 0x18c1f22f702eba45ad857cf0bf8bcc74ba1dc649da9bdf7d8af8266fbfbb6e5a5ce20f4cea0d6ec8e855fbdc65a147808dc63988575b082ff3db2398eba84d5607dc80301c47b1a0a7cf74a854e62b31857043e5a890a8b772732a99c2557970497c58e3734bbecd63708e927c3e6713f72f75595f4cff2d844c717af0ddd795422246a326394a673bc1e2b4b91eb6877337bf247f)
(br 90
(pk 0 0 0x0)
(br 52
(pk 8 33 0xe273eb4bcf6c27638a171e98aa0399c646a6791857e6179586b189ced7af2956e950af0a90c0751fdd5295c7193da54361188b486cc6cee0d13915ee38721d62ddaa570a45717fe5390d6a9f1ed4d098f2d797dc747c59c57e5b7f86d6a37088ab06b513f1e6af15c8ccf39ded4342af5be11894da549de02f71fd7e3db1adc369507f5b7da3d6a1b8abc6318638febb8cc65e308d0d6ab224c5b9dfc0fe8d5a853dad4575fd1ef19be4fe398ad19cf6af25d6424e76a63178928d3e31d5c71bd85627c71c5848ea8cd3ab8e3af24cb8cc2bf3357a5a0201158b4718c492028ccf65e55e16fe166ae1f43b9e5b213019d027c65cce27c48ac52f606bbc05d225a850b4ce2f00ba465843e2bfdd74e6d787d4c642a2bab116f62b86d6a590d4b3afb9)
(pk 8 22 0x9737c541fc37e98abf7c5644ff46632ee236e7fdfc0b86fa543abd986e1c9182298f2ddfe1bdf9218bdad1ebf057ca086faf20afc5964698bf189fc82f25555c1e1684b98252e4fa4bddccaf1912550c12f8b741694093e8b319ec2baeee64fbdcbe1feae733df3c2bacdfccf4c8b1b00e2df8c0b96c7100906ae572c99d1601e985e5783724718f286875f15797e7e908237710fe5b337e2d77d7815e9229caea55ebb92d827b45de9a5648f140e1fd7ef75ab0d746bfc8bc1e46f1965d5b9)))))
(br 222
(br 12
(pk 7 17 0x5726bd78d16ea87f23d6d6245772efc5734938a9f2f4c70da1d6a925bd283286524995d06631863fa308a5b38f490e8d0abf15f6238c462d5623b91561909b169468d45af7b43187f46016197f42645d04bf878b77259187cb78a422311a9159dbccb2c26b0210a2e318f93e71e7823fe1fc8ba8aac6527cb)
(br 72
(br 189
(pk 6 18 0x57ed2b98d264562b70a56c52c716458aeb118ff68504ff97baf1bd24bc45897796233f6d59447f06d646b0d1933a1d4cef7df2f86c030f96c08240d5bb92987d24836a0d0f)
(pk 9 28 0x734173b095404d0a5b17bfcc667cbfb92ee1e590fe39bb7572b85e564d914a241111aa0cae6ce87857b50ae968c69b7b32dfaa7da2b969f63a2db3a5b01333a14b2b726c8aba3ee88fe8c5b0e2fda6c8aa34c0850943fbd787693f4c566beaed69215ed4c39dc4515c08c24def7c1a334901ff16a9b6631c65778e2ca28b5cdb812a34c5bff07a08cc2bbb6ae1436a7681228dc3fdfc9573e3441baaed33c2b520a12b890ad14b50f462a1bf0febdcd97266cedeaae5fe8cbfad857820159114475e4d88b22cae1127f2c56147a1e985ed7a5acd88b724ac688bcb4037adf118a4536e6f46b9f7f2e92a5925a234b2a37f4d9442489176a2345e54bfbb904a5da5c87b2ab55dd0a5fd649566ef451eaf2d2863fb0ca6ed15c6667617d3aa8d0ee787c9f7f8a58c9327c646667612a87df5cb5fe6315e3495ab1ccdf7f0d51642646c629b9dfee412172eb243ee79dab60af1602b942ff8134aa32a4722e950ce8ced718daa4aae57a6f42a1dfe07d3ab0abed2ad8dcf2d8094b377f35e3667256fc37b8c7fb1))
(pk 9 28 0x38e90fbe75eb5b9ee645fe638b0639548b8a92e6335707f4f8fb22370c61ff48cbfc094a01c8b13e41c583942ff95cfb02715c4fbd0916ed27d8c22bb74f2c118b7f9be2be7f3aaa9fd1717fff079eddad08dcb1412cf9fe3195ec44d993b40706fafa6458c706fa5e306fafb70c70fef1bb73676d58718372f5cf16d77f2ae669a91c45d300c1edd33c6acfee79876e2eb3e52380e58a0dd1766c8bab78ed48b3ec27b4659b78cb6d7dc81b8fd6a8b71d0aab07d3388fb1bae412427a4038c76aab34c58c6e263806fc3f0fe98de5e1f879365e9179906c3245d44ddce64541abed01bd30158909dfd565fc7da89428f12ab11ed66ce2a505fa413770b50eca87c9b2ee1e15da43e169c54aaecf9608d345d1e8203da6797d91d4355a157e062717fb08d50e7b1b54c671850c5917686dc06fd8fe1ff3e4c2b23d24035dc9b5f83affa665516e7b19176e5aa7cbfb93d9cc1e61bbae4b54b68f29d58cf68579b3cac53b40778c5b1fe07)))
(br 72
(pk 9 26 0xbab5589d896ad74a5c4a896d3ad1042507a6b12eb9f84ff155a47f873e84b9ab50e4bb36223f8d9e4aa2aa542455091fc83fe92d6e7731929b1a306f9c5741c6609d1d0e0e85fac2bd0e0d496babc1057226780631f9e208db385483b10e72f1efb5b9eabc1f224f5a7cab9daa924dfcd7af7148a45741d7a7dac6ae8d4aafe71b9cd36a42658f1c76d204c35150a6afaf237bb19a4ba912abca4b9fd12a0d84d327d25048357055496e8ca65b15c0e15de844eeee11f9e788227e9f693bf298956afe7db1620d329d6b483a5fd7c347abd6936d3acadfa6bfb61689f3b51b38cc29a6f8b09934bb6b60d586b7c9ac641af2ff7d7396da4bc716fe1699de49b610da1c3cab8d2b199c8a31da2cea3cb67b1cd5fcc6b526bed19d8cb61fcd7f318e41225604077048fd1cad62bb80b3b0a0fb4a4b549f26f199da650e535542afca633f26832fa2dcedd5e8ae52f322e0e75e31ffd5837f91aaaf4ca5250a5f0bd9e8f7f8081bce17992a97f0f7d04959da12325ef8ad57e679033aff4612b4c568f2d9556e329f08f9d58ed495ea5efe2bb5ab4bd7dc2b9efc465587b9)
(pk 8 25 0x4593e2b2d8715da573da6245c6698573dae96bfe5b7b836de3048f69f6bd1e86241bb94f996c04666bf77d8b22c4585f425ccb6aa956e3335ef73d8574fd5ce245dabc6c6491fefe5b327f3606f4b8bdecc84dee4c257eff19a65b00f725ab99edee0f18e977d31d59f66324fb53100eb520d59175b855e3faf24f9547ec21215df7048a5a9172c5e45e2cedcd94cc8ab8ae2c1e975584bd8c29232b524eae639ed7f41d0aba0903c0adb5e53ff0bc07dc4f888245e4fd32d9c465fe976bee41efbfc882e326740ec262b491ff49545f164db2ae5a0755c1e9705bcd84c22b617ddc07f6c39a3b0c921c9dc3f0fd578b01cb9655166f1ffb822878bff1bdc49715f3c0f4590ee22b4937b9ae81ee62b4155eac3fbb)))))))
(br 120
(br 94
(pk 8 27 0x3ecb652ba3bcd58d241718e99b4ec5b557f99b678a7eed664a6525b06226d96b4927e8f233383df220bf397ca1c38397de6690bc5794ff3993eda8ca77653a7853bc9ecbef722d2c8e33ce8f31c68cbf6e6a68f6eb3b8c6e6daff0b02c8dfead493bd4da385795cc2bc705e26d892a962bc6f2440b5f0fbf8912f848cbc8099b54e873199de99629198e9236f38ec58192f2f88eebd3ee6e5be81116da4676211ee1c89d2a4eb417b6858762f7d230723ab2851b05f15a931af4aa6fe52636d85447e305b98fb520b8e8556d658b17d5a03844bf1a3182dad169276c26791a14abce8edadcd24aaef149bc446cff8771)
(br 182
(br 54
(pk 7 19 0x2f358156aae8718554f6c26ba5be5a7c3e24eae8741cd8e561586a4f14eee319a26b2f925ec65af3b2abbd4afcece2356eb5e63196772ac58f62b13e33613b690fa1d4ec9c52a8c879061938d4bcc7192759ede4d7cd0743b09d9b43e55c3c8cb3ee459acc7290afabcb9450e0deadbf71b9db3cd85072f75859ac3219d676ef358cddce2aa9ceae35028055167)
(pk 9 33 0x711be6bd90b0bd7f8b1bccc93841e4f112fe1c719adde6d9300a4fbb9cc77cb9f8e222f70afef6bc42cf9aeae0ae9b4593c44cef2abb96934f8d7816052f6127dc51fc7477816da12a6cf7bba3aabb96324fa0b070cbdcec8ae5bbd24cef27198ca492f20442c90b23a2251e2c05814e3619cd57979542b0025737a07e62b10ab3a738b3bca4e6255f008bfe2013bfdcaa9b39aafd618ddef71bf47d217c1cbb99f3f19f1f05fcd3c02d5c42eb2ac3b090e1e3ddb25f4da2ccef2aba7c6324eb2a90ef6112f33bc863f3359f907abcbae87e829c67333eab88826909b099de61a1dafddcb27e880e98e872ea459de0b2a8fdbe8387f770bd748a0df279d8725e3f1d56383fbbf92ef4405fdc996d9130c5df993ef73ecae15d3c5661b3e34ee0b67d25cd0f1d05616abd36398d78ea464f93d4fec0277894662f542a205c9b7be9b114778a24d312af41d9f51e58456c9be5d7c51d0100975f1f25535814c349611ee1d361f27c7ea5572ee4f23a4f23adf02957a889f3f7fa4d577185e1e61338f6e70e0957a9b3bd6459fbc9547798c8aaf2e95))
(br 196
(pk 0 0 0x0)
(br 180
(pk 4 10 0x7c56dafee287508ec884bef7085c625)
(pk 9 26 0x1189d2858abe90fc2c06528169e0aeb0c70f68e38e3a1c8e34b95c45ddd365dfdc7b479b584664d8deab85a3abb94a4a211de4f66c9b47577291c451efb15d9036e593c8c5d9b9682d16e95be00a1be6c8b3f414d790eec523bb52292b0bf8a06ddc0e00bf1a62fe0553aaee5fb8cff402a781b92a5f0285ec8e2cf8cdb642548efa3642c3195e95cb57722ea62845d993c17311f11b58e10fb2363a8c68b014c5ccef2915c362a1864faf833978d9564aae020af3b27c6c16ace80a1d0d514bf438a89b55e7d53fbb9a4db40904fc466523ebd946be9aeae2ecc876d29b5aaef899df68d3bd160b3f07eca8acce2eccabdac9fb207f478b0acc71de1e369da098efe59aeae1decadabf105c1dcc1f538cc5e355ffde5cab81eef469b471bb8cc71528bdb23bf498602809e345f579a63a25f48268d8925ed7af26c94a6c3f11980a7c4acce5f7bbeb9a5e2ca5150859861146c2a9726c8de9424fc2f15bb2987e2f8b14ebe9cf882dcd3c254612ac92e0b3b158bce69e4680c2f252339ac8be9f61711549f1b5ec9e36f3058ee35eea7873093df49783a3a420ffe2194f88b089f554397edaf77d007e4fabe0df302e35d)))))
(br 156
(br 182
(br 124
(pk 8 23 0x2786b094adb2340e42224ab3435562b33c9b5e42afc57b279a7a771ef9d39d2bce2b36b6615f96eb4558724ca649a456c20267ff0b6a4457c7156d24be7b8b08837458d44fffd3ba4d2493ad337ce94f0e4c57c5362a847148c69e41d55afcf384a51e4653d366c65b07458cfd60c5bfb3626e0e3f593379dc0f2556cd6f2abaf8a5a166d841af7ee26de4cb48f1d463b0b3938c56d253671ec8da7ac79d68d7e5b01ed)
(pk 9 31 0x92637f93c31cacda2bc2d126c6714a86634de33c442ba941b64372fbdcf7ff2ddc63fd6da3aa887363897daf37add1ea6e2a075fb644564d93dd2b9a159499f7b18c531659536683f229ba7793385993ed0de45fe069deed368df0698e345787146d7c94143f493deeaa84ea8eff705cdaf8aea6cf71efacc85a0197c44c631b3bfcaa0403cf0440b4c753ec9c40282468547f6a6d076947505f24cae093daf109cb694ef4181ef8b1e6deea6fb2cb3452f6bc99eae66cce3bc4df69c50a52675345b5eb755ce3a70114bd94f0e7baa9e53eade47e87074aa4534a0b8af36afd4c5f2b07a4d75197ba9ccf570ae2b178574ca58d7a18dee57291f85a0182e55492f8101ef6cdbca4eac15c3cd637d336a3c64c726ea8d4025e55c8927cb37da3ceb6bd4d0e8f22b0808acef338fd9b53afd1635e78d66722bcb194bb56c5231dc48e91d71139cdb113149bfdb26b4f29c84647b528c7af2a116fdc54221695a435f235c9f699f36fb66d1))
(br 98
(pk 3 4 0x7b974bd8cd8b56b9)
(br 94
(br 222
(pk 7 22 0x2e59a4599559ece2221173aa632bf558074dc39fb4396ccded0ae8b45d3078af1947f68c70d8d4cd01cba5b2cb369b9c60ccd533340aad8ccd6d1757c52a3cc6abb47768ad16dd3b6ac050e06a9aacb6715503758ca3067c87e237d1a9)
(br 230
(pk 8 22 0xf61201c6404da5515b5adcb6870ab8aced90c86fe5b084db167bfb31b4fc53b58befe5794f0e15e039746bf763a63180a1d72fb4f2c88c931eefe7df901539542527136c8cfced8c6e4555d615ae69f6575cbcade4d0e118b47954edab2ae7c4bc53f849152747a26addeccd1b0541b627f41c0f2b8e39355a268737f22d6c10a0eb1d8cfb4260abd9b36627d9fbc75a66ad46d75662a6872933635c44f36967360ae83a33cd35b96c5e355eb9659668fce337)
(pk 8 26 0x22464980a369b9e1abd96a5e872f89b55ed5776ce936695950745e037f438c7e94110b90e0235a65f2373da7f16e536fbc77f438072fcc4b976995a7ecc63cd9575fcc6f1cdc45009db5718e3247d297d727e00ac75d2fe9bad9647564d4c01c6cd28eda18bc09756a31b8b9e9be68ad792b9149898eacf1dca1c5e71523196b9a4f536d0ac52ab191f87d46be0d6b0fbcbdd5cbb8560d4772f895657957d2137ab8adc746c6118b26f6ebf126427c4bd0e3f1a80772c579e5183e8ad212bf3182b165da6319575f6d3b4edd253f70aded3718e5f8d18dc4ed5b2c8fb20f9d33b5936de4cf0fe4c66e48a7b8747bb51ec6ba773b4070ca30955b854f7727680f5a3891af91357439cd1f6f66d2db34c615f3a9f07)))
(br 185
(pk 7 25 0x66862f4ad642fb12ad57519f9b723dadd2a66cdc4af2d0e3f2fe67885ce2a46b5c5916ca98dff5a32dd21a5a28a088a8ea33e8d9306c01f3574d6f25547974c6e796d0e8c74ba7361260690dc99fcd2c8ae8b036c6c8d5a9b)
(pk 9 30 0x690572f9143a9dfdcb2fe6d41b962a09a11b7348af0a9288e3a8d78c239a857d84acd298a90e8c89b041a7faaf27b88bef8b4844ae9b118aee585548f8a2d3d0518e87388094a1b295bb9e5fcd85d7196d04b2d949b9d26d9a5042baa25b4ddcf4c4391c479cd5d2fa4d445d11d5a3c843af3ae2850f9151ee70ea5b17848cfafec8d95f3da8875f662ec4d0bcf65f8b19aba2a361ec56b3a08a4ebf9b1561c71a1d3c66dc76d8825d7d94f2c1b71fc4108da6c3968345a7b64d2e6cbecd5b97e2b1a74a66dc75a1b35b9ed0e8f2db468b5688d48ae2364d176acdafcb77238c2ea4d177f10765445738afd165b2cb6a3a633e2508d837725bae52689a93927e36a24dfcc71a43ad5f146a5449dc9c734154f2e6b41b4dd31745729adee42bf2c038ba8c3a8bad285cf3a5d178d94e2a5f118fddb074254737843ac2ea151b37c99a3a85729c5885cf49c7e6fd3b85dcd01e189176d8370e108f9cbad2e64d9b0553ccd4df160e339b935e939d0f3489319279b0a8df325387ed)))))
(br 186
(br 92
(pk 5 22 0x2d4161252806597da983a8ab8e0ee28891ab5af66b6405721b0dcc3)
(br 124
(pk 7 29 0x7b7397a983a673b2aa9dc77f9c55704d614743ee60f6b4627f87922a168f35883c0f53a8aafb4d967c257ed3cb208e894add3b2a917683d2e33cd39eb9324cc9571ec3d7ed791722936ad2f8ccb632a2a407c98590e221f195383aaecd48e0f614b95f28e2a6ce2edfa0e5dbeccbf58cc439dcd21366ec4b6a298b660e15003e6b7d9dde3)
(br 96
(pk 9 38 0xf7f4570e43753b996cef096842a9747436ceecda4d068c4a474a838d29eaf7b8bbfe413522631747f979161295aaae30ce349a79572ecc71ef7dd9b209ab1c094b8054f3b2c720ec9074d9ec222af78da658a366094ebc8396ac65258e1b989c520a99d8bd745d4f3df5e1c962b696a31cfbe627bd86d45d4ffdf46d22ee21eefc6c1dd32f808cda5b457aae7c709f6134d3acc31ee0da122278633ddac6bc6fb6973a5f185edbacee02ab97cf8aab5bec3ea715efad0910dc76c43eb19ece6bec2ff6d4bb5a8a306d2f35b0bb19737db14bb67b41b4bcbefae35b6670f963986977bb65dad64d85ab404547dda171f98aeed99ebf7b49695580918ed8c0d4f41198a2de33e29069caaab8e7ee64ce1ecbc6524ce46d341ed1dab5eee7a9cb1e673a3ac11ab9151ebabfcceab3bcaa33972ae3197aad24ff76ed5301192aa911ac692974312f85a1901845d9dbab9240a3aab0b13ca29b4b8f8a3af0e5)
(pk 9 32 0x1c59a22e0bd364bbbc6d55d5783fa39156a36dddc6368d81e0d8ea9e2cfee7bed1a038e309737bde3caae99a5967cedab04d0a85134cfaec741ced5cae52f7633b5957d27815685e5a9bab56f71cd3b4e25f42ad4a6f471e786322f7ff11bdb561d93cba22576476b74a0f22e122f56b35ec179476f7d0c5ce9bf18a47016d6546d5fbcb8ad5ee426b276888e3e6389783c240284d563762177ab873db403b8cd8e09a0f4151db12bbdead03dcf2a2cd0c38b6cb948fe32c409e3426655e3ab071a47b11bcd857117977bc13476e6aae2b8269edf677c6ec86e1659a826752381768a4ce63279ade4665538ccde658f695ac6169b4ec08051b9fd361c684d049ed94173605ff99aabc31cfbfcdbc379783a6717dc4032ab0bbc71a739bb4e79a557933a9c16535673768f8d95587e1def1794edae6d72e109bbd621e07c229eff53b3557623d87bde0b290dd2f57ca0f6443ea742e50dc16113894afd56ff410169cb9cef33a1d843ea72327e6d5718b95c6f66fb668286f6ab83a4556410b33e57f9f6c6855f9f6a56a8e907de951b7e84bbb30dd193))))
(br 216
(br 112
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 204
(pk 5 18 0x45feec8c2ff70ae9cff9725a6335df94a2eed757b9661ad738b1d2c1c2c34c6c1c95af)
(pk 9 31 0x2ef68e91319622c74b99d243ef663a6f71f6aebbf4a08b91297b31a3046c4b1a7da4456b52a99da1498caad7e922bcc610d30fa9cece2b14179dd897d2e164b9749444d524bc6904c0bb156f2c55e5d4e1f4906aee2bc77bb76adb56ba5474e3822925c2fb17d7b7f9fe57a0bb5cb058d8284832e1c8cc65d2b5bb4c423cb25e9bb42a58aadd9236d4e6f070162daf005919d92d3472f72d2f9638d937ad06cdaa523cc504ed5fcb85e7fb2d6b76a311905e770d79dc5e6743cb9be98a9c1a923325226a5e360e23e95d5e187a53ea383ab4a85acad9710691c26e6e2cd280a02683e3602b9c58f6373368dd5e58e828941b9328d320ebcd299f46c741e3a518fec6b9646ad0fa9ec41a7dd0ea643a3349dd8962b1c2f970bedb10e371d25d7c115f24c3adb8255efc97ad83c5b5e02694841cf46ad7baf496a34de55d8b5e0bfa023dc39da98a6de5ef7c580a97367494d9da709733d3f950986e3b70d61d2dbd5c8fe84856ed5a6c73bd2ed1dcb15a0dae8ae5dcb249dbcbfcb67d7bb158e11f3c02636a6b6c65ad1ae5cdc9725838a68263d6c271d3b9c58080b7f))))
(br 210
(br 112
(pk 4 11 0x9bacdef62f739dbecd4d6aab09b9)
(br 116
(pk 0 0 0x0)
(br 72
(pk 8 27 0x735b849472e526f641e4b5f444272e151968b19e43a04d5d2ef62514f494ba15ce4bb1b65acb75f1eeadd518cd4aa236e7c93e0e8eb5ff414e5a2b9ff78c935c93cba977d295afbf0e323d071b16b134af186d6c1b05f56fd66dc592f2655e8d00dad960e4b56d9a533f045b827bdd8954e2ab65d725223ed3e8db4ee163cbeb2e74c58ef0d9d2eca0ad269dc5aaba4ead34a37dc96ee31204bb53a713d6394cbef074770849f3222b30d360f2ddf4c8229b7bbabc04a56ae2826ab5ecdb2694e30ea1b2f)
(br 66
(pk 8 30 0xe346b8e2cda8238d3dade5259b6695f42736d3904d617d9638543602ae5371293104f877c5720198e615c99fa6e74d36a76bb05bde34d1d47e9164bdceb2319b22e58b26254bbeccf871c9c134b6e4be509f455a5d630c646ffbb46a58a2bb762c54159d80612026d1d4ef74ba62d92282e2c6cc28d058c936dad2674b6af2717bab6c445f2d0e1b7d16ee415ed08fb8e3697bdb24f72c3625426caad3fe5c63cd86d83e0e1c646c583c5e5f6d65420bcb1d2b46a5e0c6a734a8f61cde58c482a6c79ca37)
(br 123
(pk 9 33 0xe5ae471b4afbfcade95e45171c99b60e1b845e6c229e2539656b729a2769394faba6b279b5cf49297d090ea09ad285439b67c41e8b98d9c502972abc1e6b9724c47f6c4459277395075897293ada84054b9daec7636f735a90ad839b43723f41f0e474e32f5304d34a6f74a93a0da55a71ac42d31aae4b9175731c5ddd8904ecaaca56a091b25ee48b92f706916ed4c5b28dfb074741e1be124c2358f105dc698bb573658e5aabba3e8b3b8548b2b6e7c9446cc32e856839291624053ccb8364f1584adb2af4b83a02b9895b461019509180a1b36b992f0e00d57857573df9557fe6538e083cb92f3b594362afb528ee5855f17bab5ade531b111e79ede631dfe77a0895db61178ac6e5088b824b9971dc3ad51d38c6d6185a41eb42357496c80b16f789e37588d6518391fa5f7c1d34bb25b165651497bdb2b57b9988f27b58c730d0512adbcbcc18a36d6850a8bac31abed3138ca534a8d4b80ab14743727fd07994bd098e68af267c5e250ea6d30c9e9b)
(pk 8 33 0x18afdad5a2543a4bcdc91b09b4449ea715d3733eb569c9a50a80a1b0916c095b5153c691ac436b727c1c1efa2f12655add47e6bab0b48c8562e56292f783a50836c3aa3133e1c915f62530b482c66348bcb267d357560e35d1f241c25865bcbbc60f20e8e97f689eba2ee3140ee522ad584c826e945f6d25c268abdc68e98716b6d5af1a6e158c32e026c5d238ae829b1d271b48ae33e28b9bb2c1cc3179a52d544da97078bd1d4623628497b6d5af1e6c1b6167cca3704f76bf37a4aae2b53c1df4cf8a10786f0e46816080ae2dfea6159bbcac4616f7d8d3b83b28ee9cfb2e0245855f425970134a02eb16b169e0f20e5e16f9b23ca98854050da3d37128bf9946b58c209105a164df6bf095e7b4c30ea9b))))))
(br 222
(br 72
(pk 7 18 0x1f7cd9cb087d4e9bbe848bd25a49e66c9ea66d15d6e4db8a61a4ee53c896fa56a28457972cab66341088251a0bcf6827a2f62877694d383973ce2daf0de4734d0b597d0e924f0940e2f6942470e5b29b94b4a651599c3ea7497d2784b998decd6acf8662f8e742f5f55cce63838db37297c5e3d316cd53b5e0f731b)
(br 66
(pk 7 26 0x1c7262f20a35360b30c6d02ad4369bae4eded0b3dad4e287b1117e588d71c15112b64a62d44493dcf05db2d22b8073d9171a0b07a9cdcd1d94f69b192fed7fa9a9e6e7b38a0b3fb3bb656201c8a0f1b13d9f22c8bcdfbdf66951059141e4d8171b7273a09b112ae436b65983916f782c36250dd0afb6bc9b015729bf32e8e3cd)
(br 54
(pk 8 25 0x95e59c71645d6227f24ee46dd2450793701c1b6510642ec5cb49c1f1b0733b8ed2bc9ae527ca90c12a46fb0736cdd62cac2602b0c1b5d6bd36d7255e7167f49a343933e9bb3b83cd280a1b6bc16146e4bb160f3880eed4176405c1c8d3728e5015aff7bc659022c34ddda1c9a634572944d8b414028d914d2ad46e1cb89ab711a1f41c37cb695aba56185dd8746e62ca3cf2dd509078283c0558a13)
(pk 9 45 0x114f2a79300b2c70ba225285a5948ab507ac6e48f108dfb74a3144a0f57669558a2724586d850c14da59022b98d1b4b97fb969629144e563a4d042d0394c589fcb2cd45c26e95b918c58f731ad8e142d2832ddd63c5ba5414da5c82fb17d414923692783d63a0713945c4a5913fb353612b6fdaa9391a8bd91ecd2b1228951a4dc5fb31157727a494ad43dc6a6c8dcf44d416576ae771959b7165ae92af49cede6e7f2d48d2791a16f8918179bb3b8962d277199dcb74db1cbde12a1780bed8df8828635b47b8721d7ffe32dcef16cd49db2ed52b8e9fc2849536c5db617ecb72e7348953bfcc7160f27a09659a038f62f0bee54c3e2de909412cb3403a9c1e52bf073b4fb226f67f53a433b4070e48b47807ed5e65b85ed2cafa4f02f970712b0c47f3069bde54e2b2914261917497f8bc4ab500fd5e02c090c99d5706b9ea6d1d4ef8c5cdedd0583a432f965ef229170bc36c038465093f850e77187b2d783dcc4a4d853fe68dbc61fe49a794986f394936f495a8bc3625b92f8ae6d4dc6e2f85f43845ef2ae425273198e15a947bd9ad5da9badc43a31b67c76adc9b40a328db0e63b15d))))
(br 228
(br 72
(pk 8 33 0x89efdec46a9674dad098c8d0ebda81c39118c6dba09b5c733c6a5b7915e63559182698eed972c49e1cdf9db9b514dc8d152eea72a8cc8c57854b6f75d8b17526850917add4b640383e0e695051a1930c71a6348c51bdb1627f6c9a500ecd83e0f726554266d86b2f2e854aaf2abb085eec24d72e15a34dcc2da1f1db5b0c391b445691fa73c2a4be52da7c59161f4952383fdcd2c1ce342f1458a6f176a1c51598574254433f8c5a9c414318b2f04b4a313f8bb9b7d7b8bf31a09644ff265d34acda15052be0ee6ad1b32b081)
(br 66
(pk 7 24 0x9517ef4c48b8551a46b8b58d90db4c457bb4826a3cb55947471b7a5568ff6db125fec06e8872fb4c59dede6e0f83838cba8b9b478b2c6b556022507a0a1bbef29b21b2c74386efb368943ab4a13c8d83c5ba5128da365d0130df69758bc6e301446e52ea6cb707bb70495e45ca69b2d9dac60e4f0580b16e77259)
(br 258
(pk 0 0 0x0)
(br 18
(pk 5 21 0x4becc980731b3bbde71a629bc1ccf99bb9014634dbabc3713f9a55b342a0a59)
(br 60
(pk 4 13 0xed76c144ab7439bf996d049e2f34fe61e5)
(br 116
(pk 0 0 0x0)
(br 76
(pk 0 0 0x0)
(br 56
(pk 7 30 0x3de2b72aee9880a7189b6c33bdbad23313bb362f53b59f7b229bf15e695b970b787976b0e42cd9f756ad4e3044dea2ab46dbdc6ae3c69c57e52b56ea4c36718ea0da4d1aa246bdc9b72ead06dc60df2c16b5284cbd288d7b0e55a460b677150eded572a87de5ee1b5a82df54f626b2794ad4da1b56b187b6d6c85f96627b8b7dd7de291af24652f772336da8d5c80f078b)
(pk 9 28 0xe2ce6e54ec2822c7e598def934c5af0ea67cd3f9860f71697a622e34ee4ce29717975a6dc390b8bb9762efdd525f9e45c166c9776a8beab50534a69b928b966943a87267c2af64d8b972e2e3764e5b4fbca525cba27f7d06e4d9b460965ce326c2abf7bd253ca475ad885b90f072e46d316b11587235afc65e7b504ba85414af34a699245a7e504ab99bac43497c5be93d2e49dcb75ef8d0b0b934cbc6bb46afcd918493e2cef5686d626950add4156c5b844cb2efad2ab3bce35fc696e5d0ad882cb65896f36b5006b59b9371b1b3b1b4403c596e8db9ff02f05e2e6202c5e4f19b4854ef7d55d452716f75a88c689fc8b9b8698d4c49f179b39f56511b63126b6d570070544365fc31174c7bb1634c15fac5f54f0e58b8a6192d27bd837ef1f52f0e2f66cbeb1521de2933075462f291697d926db41f07)))))))))
(br 72
(br 112
(pk 5 23 0x1849eeaf714de12ce466ddb913938d434155936c8b8447246c0ef6611e3afd6a1b)
(br 240
(pk 8 29 0x1864d04b6ff5abb4ca58eb58d757b8a9ba91c134e36bcd3fb36decd7208da7a5715da374b955b0bb4a9be989c6f7ad5aa348dcda6e6d4bc59743dc1d2f0fb826671de125f5b3646a3164bd5ccdac6ad052c9eecf9a507e532a94cbb225d72829b43ef6465cc99bca57546af6dd79ed6c9045ff6ab163aaa157e4bb180db94997d0aa4cfad4ed7bb087d2762233db4afdb271a0fd1da5e9c03964d283edc136c8a1d1ed65555a9d25e5a42ba1cc771c31efc6d71a6e438a8f7ce8346b167d9757a935b9a508b8d375fc108ac58cb29f07)
(br 246
(pk 7 25 0x67d5618bee4132d52dae52a81c4dc691a576134156e5bf683a86d869b854e32dd1a07510fc5b70c5972e862c68bb34aa071379dccbcf136da4dd2ee305f6fd2c585eb767c8d152e5452f9b09b0a937cda8c58d84f8bca826fa891cef4bb3618a8bb9e9b9a54f104d74a71a0a0f6c8557257309165fef07336458a6e7281)
(br 252
(pk 8 32 0x17252f26f61342afd2a53c6c99ce992613493d2fa12d79729ecd8af136d3fad5ecc2a237b3469bda4daa2330fbdb5bc98d4cb673dda6f1258bb4134bb4ed125b24eeed39b90e471c0e15b8a6d512b985746dca7f9142526a432e8e56b97baeea6796b0fd8a6cff0dfeef65b1997224222a09d663176082aa4bc766c7b58b0f776ed04d15e6c75ba99deb95897b084ad69c3d86612d67c7ca3caaa731d6a0d08f3a358b1c64d914db561751b17048b632cb653c4f6941f0702d98e2dda590697a0a9c76f89ecb20d1137c311df955caa29cdea60d412f2b0fb363477784b9faf722d24ed18ee1e0ed783dcd5a3604d0dad1f4e5e5ee1b314579866b66eb42a71936b997)
(br 270
(pk 7 26 0x4d86fff18eb55caad4ef29282635fbeca44da5fe2f745c9318febedeeb153724cbbe1ca093b17bc2821f6e89b97159d2e94dce3ad13cbbbb0af4b6445db5a38cf95372f09eab99f2d18b19c1daf)
(br 98
(pk 0 0 0x0)
(br 198
(br 172
(pk 6 16 0x229e974922c389eedfa27d13be2c5531d6a2f2c52f6d8f63b2b7d2aa14cea7092dcbcc34c968d85316852dbfcb21566dda4f5bec936ce2a894e5e15ff56a52595f)
(br 70
(pk 6 26 0x15ab1c17a4bb24bca5404d038d66e5f104f3bbfd9b17664db38eb4a3962c2fa71c69e46da974b10bc6da55acac60afb982972d2972cf846ddc5ee7ac79707858e1b8b8259)
(pk 9 30 0xb6cff33bbfc2b8aa496deeb50d85f2698d8872ed5e952474b8055172b817d37b22b9088d857ed1c6ad98a9c7b120eb96c4bbcbac732f3c2d95c9368597fcdf0d893a60262b0973a5553a3c6ab968488f73158a16dc61cb9eed0ab2e6e2d052c8452ae2b94f4a7b4bff8491a48d4c6299d97fd8465d1d60f147bf4b72f2b514cbfb4e940dbb13b6e52eb5930752c5ee231d4c6b541e945758a3fec4ffad15088d81d6ee1b5ca0b8c3b5efd2d89dea2bb8722b94ad4e30d8a179414bef7e2c1e715a50ec56978dec2eec4a5da82330bd4d872a8c594a6b462efd3ed58caecb6a733aae1b490fb491c384473e2d246af61c9362b62cc755863c122d8dc7429653c1eb1c58aca154b9a55ce6d2a349f693e951f165d64766dc70aafd0aab1277bbda099de54e6355d9b55ae456e3afc45b1ae48bff5fa4cc767707a17292f03927dab50dfcab163435f4a74abbaae3145776918575a7f88fdb117ee51a17e511fb996895467c215a99dc385ecb4e511f1cea1ded954504c69e5dde48a1b0b4cef72fa1c1d17beb49779e32f161344bae436e95db164f295ecd052c85764a337)))
(pk 5 16 0x2c72f3198ecfbdcc626d4a550a8f6137f826adce7723ca9ee7b57e6195a3615))))))))
(br 66
(br 60
(pk 4 11 0x39978759334fefa12cdb7b304d0142ab9)
(br 163
(pk 4 9 0xe632326f20bca1526d72cd)
(br 198
(br 112
(pk 2 1 0x156b9)
(br 116
(pk 0 0 0x0)
(br 36
(pk 2 2 0x2e4dab7)
(br 48
(pk 6 22 0x3b0269f1667d058d2959ddb26d448e58a45c8d0e1b569261b2edb91a2373716fb568949b8245e53b596c40b294364db3927ab48d6eb9650afb3fe0f)
(br 24
(pk 7 18 0x26c9b9b62ce34b86ce3a2b57f9ec315446d2ecee98beedc6d5d1464c9bad0e7bd93e2cdaad24d8c1655eb55b99f2516e56bda0a5b9bdc8ec27bdbfdce4db29564cd2baa3553974b70e5c91bda6d55a1c7bfaff2a87d4e4f654164926ed059276a98ae49b6f772d5b620f)
(br 240
(pk 7 21 0x2c59dcda8d827b66ddb2ea3169ba0a69446c5b8c8bb94dcacf6f72974ab976b2beac59dd2f6e36915744a74a2a4dd9f2c5d29d2e77414e31299f4b82c2aeacc45cb2adcba2b9b44a1c9482cb162ccf857ecd958ae5360f)
(br 252
(pk 8 29 0xd6ab92bd9fb8c766d82cc304d5d209a7886c58e504d454984bd2ad5462c8b9a538c2a0f63665ed31a0895462cd2a26a5cba4db6d22c4b6e22db4d28550736fb027f2dd2c4d569b5443645d271671429a54c4f6fb15f642d64dff6efb05cb1d4e4f17b3b9a522836c3a8566e1da4abfeddb3177219ddf6710a8af3b9774a7189b7622d8598c77b694c2416abed511ddc87be96d62e3446e8ea2ed55be8ad621b369620b1593c3a9b64c8d97568b6a2e741661ab5eef7b96e956395360f)
(pk 9 32 0x41e7aaf9526b713c965cb142ae946d1ecef7ba2d887b2db8e77cb963ab4b1556b774b9fce2ed89a128aac48398f2c468ab1ad54487058dc599f0ed8d7bb662d5a6334ab733ee941ff672c23260f5899f0a836c158d9b8dafb650dc149774a1b36ac48d82a6cd9368f7ce9d2b1a62f75689b72cc60bca85218b896e05ad634b15560eb26650db33f05171d282db4cf855f17bb9605cb9a416936517b3b87536929a5569d2a6c8b9b9d2dab3fb64cb050795c1d8485465f4f217d2bfd6271235696e2f1abfcb64553cddba74bb3168283ee44f2342bade1df12e9190e9e9bc5ac44f6d16f17ce874b1671a48e5d12c6b9d5b64658a6d4d817f684acb8addeabb368736ba58b07a0a45f28d76da8b1e29e245c38edbd24da1558a924d623674a6d129a50dda8da58e0df4a9bae48b4f794ba620f0bd39))))))))
(pk 6 13 0x234fb67d4916379cd89eb626da7f7b82cf2ed536f69f79a4dc6194227f4c4cfb36dc83f57215))))
(br 54
(br 116
(pk 0 0 0x0)
(br 240
(pk 7 33 0x26e4dc5cab5d2b9eb15dedd4e4f5a9c649b69162c252726e1522db471f4a98c683e0e66d8ddaf071c6a8e39e36268269da395f949d5f2c2a71791346e8b937d8ee7add07776669fca84c36bdb298d13638db620fca46ae4bbe5971b575e3)
(br 246
(pk 7 29 0x6c9bdf39612737b7a4773e8c1d9dc372a141584c8a29e4cc7e582deeceea47715315b64573ca8409ac339603973ac83e12e6b4d8e2fca1cf09ac2676e29164ca85135316172d49c2ba720f4b9c50297400b93b72dd156c1dc656a37a50e95c5b75b64f13e89b3a17070ddcb012a1613656d)
(pk 9 34 0x695c63686fe6712fb5a1c1b682455a063ed3891706df30f914156942738af7e209a9c262ef84ce2820e99dad091d572956db614282ae4377bcac89a3a81182637691715ccfbabcb5ca7880a01cd2872829509c76ed78da2a03723cc5645368bd0765cf49d3134fe0ceeda98f15cbb75a8da8b490c6b49b8a93c398b4140d71875229a52de5c1e4c6c44fef7844719b557559de7133fc399f4c5a3a6ed60f0a9a50b72cb14a549e3446cb916cee82e595def079176e939a5417284c54f17372da341e9733e82a4e2bdc8e5ab52e4f0e545a62c8a8d12f9df291a2a67cb15053683cd2944da97931d2aeee59c457afedc2a5b769150533e9883c6ca5d90764f4ab8a23a2b556b0a3c6b370e594d3f916e332cb99de34cf926570a99dec4ba45fbc1b82806dee2e788f7c55aa0a69416da368754150ead7966d95b62b934ab60f2841b63a5b722e342b962a6e636d5883c5d72f280e2dc9b67b2e4366997d90ea352e42a71afe341b7107be2b692f04ae17765632636b1c581b825d73d2758a4ce22b83c0713f836d1705886c1b82ca3235e29de71872da65452d98ddaad0eaa2930ac59a572c1b63fd2e63388ae8316b6ce97dce97b5050a9a52c572ca58d0af7293c6307))))
(br 246
(pk 9 27 0x9fa1754cf82db22b9b5ef1a15fd94776a875067d36441aa733a2d56ff71ce2bf29045ecbc560b4a876a1fee356e8fb7617d15e81c035108d691a5ced6d0d45e1ee5d4e44cf962c6d5d0df168b86afa46916e97454fb117512e48b9b52ee7ba5ca26dc67da37b332aec58559a9b8ea10e6d0772894e34ddd2bea8c580d74e5272b96ad0ac5a6c970ad583db2b92b8d1d448b9162dd287507b58e7cbe53684abdea75b6ab0fe54bb9627f7b30aa6cbea4ca12979659a0f74bee0dfd2bea6e4f5b97504c66d8b2307b58592eb972c8aa21d46c17e55bbdc16ed15d9f196e493197b4bdcb0be5c1f31c164b8bd8cb7096b7cc58f6ba4dc6c8b53936330593df45e17e532cbfc47d1ecbe2dcbf70acecaaa72322e4c384db1594a6f165b2dee4166338aac37fe5ce69644f82b583ca104dae56e4a4bb6ab46dceefb165b6cf84dc58952734a7b2cae44fe98ab455cb09b5f1b09bb973c9ef756b3bb2f4acd8c40dae5f41b6302d371646e7a1dad4e51ca651d40b4f1453704c39a6567c1e5901e0e26dac5e6d614381)
(br 270
(pk 8 35 0xb12d59cbcaaa72785fb1cee38f675ee1fbba1cb15d23191db63f48dab1c7cb568942f2ae517c5f312b748f72f37aae92b519091574f0937bdd6aa749c2ef01b64a73e0ab45e6749795aba5d60826e7e530d0f2e989275a1f796938df53c5dba392e6772574a9e2619275a3a7f92279abec4bbd587ce2b68adf5a5362c7a2319f45e87b1514b8d85d524f0ca45e5e0895ed3d86cb1531223b65e9ec88d235ed4e3549916eafce2522ad2aa7492ffd91bb544b7216d4c2e6f1600b6af8d76ad62d2e46b115dba939a52354cbafa972948b4f34a46f6253a54dcd2a4e462bb3bb65da039653156b34541f07)
(br 240
(pk 9 41 0x1ed4ee66315cc705bddcb5b60a563f158f16f7c8261c936abb96adb18a1105b69862543eab995b4c77b83fda0e73b918565cb14d75a23cdb74a4bb8c5dcff31bb457952a718544f7d53a1db46d17bbc31d629d2fbad46c7adb13fcb1c9be5a8c59fe4f2abcb473d91b5aaea709078269a576aad3115dcb25118b96891cb14edcff16cee7652ab48ee40bd7eab58b0be93d04c616891cb141e1cc694a2246ad9ba4e1065c6582ff195117bea24719eb5ba7b4a962c5854572976476962c6f2e785eda92c25f18ffcaba8b74722af965caa2bb393796e97dfecdba739f04e2b749793657f9b764b9258b2c4d72e251aa78be8d5ca0b64d2895da93095f16965499b504bc6a17a90f8935a562356acbbd96a7d7b232e4ad56ff5f9554e4f3eb19272e83ecc8d22dda636d38c76c5c99c458f0572e59a52624a27f49e3107dba0a15a345eb767cd63b5d98da3b965bd6978cc06395850e550bd969cb91f24c485e9b22d19a7e83ca5278b936c58588ded0a98ccf56b64a5239b99f4101cfb1ecaf34b307)
(br 252
(br 184
(pk 0 0 0x0)
(br 48
(pk 6 21 0x3418ec56a357a9f68922eddb918ffc0b56fd04a310ea7178497db5371b1b5762c479a5aa7a09660eeaf1da0b7159dd3692e7826bdcd2a9dd29c695ca52a6ecd1d406dc8dcede60f)
(br 214
(pk 6 23 0x46837998d04ef37ab43e45def15c562f5b8254de2cda76c24f19be858ad0a93b0954f6d24663916ef568ec9f0e74b04e979e68e31deec22500e9cb9123b2ecb9660e5386f34c3)
(br 230
(pk 9 42 0x13c30ca2e946d4cb14f14776dab92de6e939a572d5a0a9280db6ab4f7164b8e4b9d62bcd28ef97b20f0c38b74a0f0e55a936774d8dad7960e113dc7521e5eb4b609a1cb4e43e0d37a09b9e9e26c774ae5a8914d1d364f12ad4572e9b49b9b46c56a786c758b2e5456dbddad5a2bbec9e4d875465c9446c4a36cb919732693a62b6c2c1e17a4dcb56bfd73622d93d31142f26c749068ad622f09796939b4d28e5c5a6dd283f2c1c329f4ac23b2b58b468a77365de1de8394da989b1cf66a32ed0d1c758b26dd283d270b25ccff95ee762b9362f0782dd2f2c6cbb1b24ee5372960ed79186d85429b1b8a2971283d626d5b651870171a9b34a93ab531838a86d2b5cbe7bdeb12099a51efa50dae5278383c04378c52a036da4135a917cb3a54f11bb16e9506dbfd84390eb5a209cb8da9b07c1f36c5aa9c9b72c9ee7a5734b2075054fbfa3cbbea8ba9ddbdf72d61356950ad5d29576d75792e5d61c5808bf2d2a0b234f106a8b96c1d5a542b58b757bbd9dde366d9653766809a50dfb5402cec9e1526dbdd5ae5ae498ecc5b3f8722b4936d8b2b6e43922e9516a3dd6b9ed398b72c8a0f0e66e12a6c1b618be21d917b5326dc5adb7ba629bc693793a159a5983fb3)
(br 238
(pk 6 20 0x4a1b29bb2b3bddc74bf4ecc2d22456cb724de8c59378b6775a8ae2ecdee4f7d4c42a95ad2ef9a0a9288272e278c5a283cb96960e59)
(br 60
(pk 3 4 0x43ae5ed4e414f)
(br 116
(pk 0 0 0x0)
(br 46
(br 112
(pk 2 2 0x17f6e4f)
(br 36
(pk 6 21 0xcb625efb772ef448ab6c431b141516d3de625258a36cbab56e4ba628d23059d8a119904c5ea22782eefcb8b055cbf78ba3617b29a54bab6e41f07)
(pk 9 33 0x2272d3d4e2b68e1f2eb294e5ef2209a48eed7d2c74f15b72e6b3d92825178cbe9b5d2adb7bc6ab53615f74ab9b45fa4d1edc1165a72ec4d62216ed195abbd443d9c56aff36c69421b1629b727161fefad09c5260b8d8bb907c1c823dcb9685cf02f04b6d6f2456f952ed7fdb3b8ff49e5f783dc9c1d27295171f6446ab7ed04d97a893d2f078d136f3f85f3120ae858b16b90ea360b15f648b1771eee4c6e94a5a172d6ce4cb56dc4a450ea0f1b32957a2ba0ac66e27e131736e34fbadc564f2c514258eb52c57216ad1268d0d9b96ee58d94c59752e72c941f9b6050cde4c4a1d48a6d5b60f22e4dac7d9836648ea258e252c5f7dc8ab6c6d9e24bf3c2eceb56a368d88db1e962d7307891c1f18d7ba78ad48dbb9d2c39b55a5d25cbb32c50dc5bb54473726feccd2c1d86234ec3a919b48db55393cba46ae450a4f246db1569261cd284a0b56962a2bd9a620f838a8650ae6a989071a6d7bb65fe5ddec0b32ab02cac4131d7e0b77831d75f5cb43a62d946bdeaeb508875ed8b10eb17c5ef16e58d91a5b768a917370f716ca0f7b32ddc94b070db)))
(pk 7 28 0x8dd95b2276ed3976e52dd14258e0b4bbb548c57515688d05cf16776b5118a89a923b9e4ab50d89f37035259758cc458e315cbca4bc989e1b3e8bc2b17f698ec46c7b6c4a6529d5731c6cbb694cb6d923055171a9f6d9afc0923b7297b0951b3149b2dcc596f9b07)))))))))
(br 48
(pk 7 29 0x30a09725f6e5b955ce09a629149b2df965bd39629721d729042c6605fd22e0946dd279c40bd3795cc1646124f17ab49549ee41429b71608ca9b6d5ac9bd9b36cc301436154c689160b9b907ff02d742c4ad72157fa09760efa0f732949e7b0defc2d63562989748bb9669e95eef799f0dab53783b1964469ed253740fda1b23cd)
(br 214
(pk 8 27 0x1c539f6bdcce2528ef2314043a93ca56ec2717fafcc6820db22ef78ae2f0f772a70e49e1d5f62b88a5d02bcbeee2b2796d9a7e93db6c4779289e877d46ad3e93dfe7b9b83dc69780cbb84b1ba39370d532a8c96db3ad1d5758e0592a89de46ad1eedcfb0ec372820c6db62f743a889403a71741676fabbcbc58bbb7a88dff5a391849169eceee7a0a5ca26f73dd29b4d2928f7774ead8c47bc582c57a9c8d2e36a7ab44a9b2cc1c1a9794e9ec2fa12b74df34c3)
(br 230
(br 184
(pk 0 0 0x0)
(br 258
(pk 6 23 0x5e6d2fddde50e36fd0e56a7787c76d9d1b4b80bfa8d462da383c3682dee978b30d366b55c1d7919a1d27233687558836d843ea70907cdc8b3a5b90787d86b42bdcb27ab734b307)
(br 30
(pk 7 28 0x2dc878c4978d02c554c39515b605dbb6826977e596a4a58afbdc45cf68c9b61acc443b6936c630b7c5eee5a54e5adf640b499d2ecdc8319638dba52efcb1ec56dc390eb3708bead526b1052f76e45ee6b62c9bc9c4ac29660ecd)
(br 18
(pk 7 32 0x6db756dda1c817cf55f291bed315b9ee5d456a158b13fb3b85de5e2db497f789be94dd9bc1cb21b9a739a4bb0c1940be7c59eeee454f107ba5263cb83bde36e7766bc65913f86e61c6209532cbade2c2ae7ad41e4bf2e0e3dcdc83b0d04b2cd0dca1337abccd022af35a5)
(br 36
(pk 8 31 0x11e6b0ea6f56f327bde45c57368bc5dcc30faf2a55f4666191772d1176d7bcba78997a5233e22f0b36bc87c25f48b97c4f87bb85fa38daaf772db12c52f5a613583456fb4953491c8b948d5a45dcb53c5de5693645c7274b9dd4458859ec6c8d163b686edc02eee24db61df16b68e25d3930cef5bb9e5df96b6c8261c8173c5eeceead511ec6ca118cb7ed1b42c4aad151ecf28ded4972dee2508af96e62163b2a8c69174b896e62c1502d366950a93142e7a4fef8396444db9cd)
(br 194
(pk 6 16 0x26e74b852e2f7643a2e1c9f51c583d625f28a9d85a724b42f5f4b9dbf5b46d4d850e6bdcb307)
(br 177
(pk 6 26 0xf25de4c4ef04c6e796dacca5713c2c43e5ed0a8036d9721da3ab4efb151198b3cd38c61a6945312af6fbbbbfc2a5b51589b46a6376a9c64b2cd4d9afdc56c582fe9947c1f07)
(br 206
(pk 4 11 0x1724132327936ab9b545f62e0e97)
(pk 9 28 0xb1c83a9856f62da90a7fe70aafc25e4334fb936d107994db2e2e48b4e5cf492336393cda6946d4d9659bf408f3ca4f094dd4a13defabc7bb113c24937da06b1c5bdc14ffda637b9754767727baaf2970797c5d58ad8b91158ab416469b93df42a5f8b2ac382a120acb8950ad8baa35797d0786cc9c5a7bd91b060e39f68dcb3ac1291ab1cda550928a30743949db2333675d87d4ecd6525af707c1cc85c88ab4d1c2c7bb1ad4311b548a332fba53a5b95aac71de39518b12bef1dcdc25b9544ed0c4be82602c94548dcee5922d4eb56d13cecf615448e52ab7659a2e543651f625e5ae455312e4c536395bd2ac4976d5ac5916862ca6d2fbc9a50ce5f4e439b783809784b8944dac70cdb425f5462c5ddb42a5794a1b6c518ba5b1592f05f6516d5aa78f68d3ed8bdcc6b55108fbc55ec454a14dc7b65b91acee35b2a25d7b91a6e936518a13458f5acd8384925e189770cff979aedb368cc0b6b872ee4ffa5b3ab0942fd9d5abbcd9d467daba8c1daf8b2c8f6373ef34046c52ead8b0bd24ec3e45d383f292ead253a5ab946ae0e852c86ecdf8a6e45b349e129774a45d9dd3107be8ae7dc68bee45888bc6a6ecd838aa54cd69475)))))))))
(br 238
(pk 8 33 0xbd73ed297bbfcbbf976cde314d0a782f9b8b1458e15ad74bf64a68e509728dcf30c62826f7295b7bba305aae921f4f118a2b7d6974a362b9170e62c9bb4ab513f836d31228752ae5ba545ea73b5dc826618555b2e5ce775883c397ad0e055dbddf143be9f59dd0585e4570be94bbe8e252e688575aa78725bcb9dad631ccefa5c83ad8b675a385b482abe25514bac78b07c691a257b87522ba533e31577397620b25c760b2f193977215c3a8894577bda4adc2158f9629e95079a5ca5ddcb2789734cb052cc1c05)
(br 36
(pk 9 36 0x7b3b091797d63b7be6c7bbadda5b42a452c4b10b5bb3bf4af8bdc6d9772d5b661a8c58bbcb13fae4bba89b4251ec758dddf5273bcda930b33e4f1971264ae952758b8853ed5fc5a48f7207b1fe316166d690f69f0e45db65298e2db616c515d773b2e42ad28f5885a48eb7518b67736869d2fb83cb148b34e5d2859ecbfb972deecee6952745e355a59838086e1ccc6459c82d7ea77bc9fd1ec260aeb922f739f682c8bbee343a8cf86d87b22635fa7822ac74d8da5cf4a4bddc588ea4b91b24739f4e6f5885e16e94e94ad63a891b72950f88268756a79d29b473164bfb9d2e774141e6960e413194bb4561d584c096405ca1f458fd19a788be5ee5ada2843377a5d462c1b7123586b911b724a5bdb6695a385dcde5e258d2361e585b93f960db8d72d2c55122e0b30cd2eb07a0a05a89d9d3f8af69278dca48e93904c8cb145d050d96288b27a2eda61a6d5a598389fc37cdb04a4c4dab6ce9fd63b96a4ead1420f09bca3a9173c4d2c1daf7bc97def99f18c9fcb282babdd2b3bbc6150dcc3017b5413c415e5ba55cafddb1a5cc9b9e12c4d8b2373b872461b19ca2e63b133e828dab14a84b6d8fb8b58a27f25e62ad08d9766dae62d5a93a0a0f33eb10ddbc1cb2f18086fecc6f7f421bcd)
(br 24
(pk 9 33 0x2917a3d0572def15deeb6d4e46b1bb56e7d8ae26e8773a5d764d84acbe505c98542fb13282d2f1a15ff45b31a793c50e4b77053b93eee02eeeb1e7b6388264dd11129b72d98dfe0b790ea45c574c42a4da5cb9cad35b1612fb8ad4dd314699d3c55725ffc1d797ba09a8db6129d93c57ab48bb6c8b904ed44f8288d12b9556def98e7124d4904d5a7d8586f7c948c16336e559b937ed24ec4152ef6a86c9727a3456f7d949c93c179676962b7932e854988555a6d250956c6d635cbc84f1def9b55a366b66bd4ab3b8750acdc9b6054ca0b4dd2a5b6da363b2f6c5c68cdb2ee2aa22b5ec6a5b9ba4c9bf6c59169b58f2d053160e76e130d8e0b21def778d56ad4bac339a3de4ef72dfe1f539bc9e5b65e370b98fca2f05b96d29645dc5f72b50d907c29e2eaf72decf34a729058355af8b7beed820f)
(br 153
(pk 8 27 0xae7b31c3a98cfbcd2905bb5bdf19f15b26973966295ace363fbadb0743151728952a104d639b55cb46cac79e2209e7716258b7addb2254af4a3efe9279dab59dc54063375a84f5a8cd3c6eed2b6d2eda72d9688f7b729f6ac4ed0b1a8f68b96c8dd9b98b16a9e21d495261c99f22e4c5b41b64d8b95a873164130ea61a62932c533e45cdb1a53cb973b2852cb37d9c1c336c73b63264526cba226ce95f1645d372d312cc1c77fc5cdaf5686e363181)
(br 171
(pk 8 29 0x6746cbbb52707ad5eead72d414d2adb18a67c15e85db2941e7b63f2d24749c4a2569c6d55b614712ab62cbab1dcb4d2a0a67e0e46e1308a7e52d417d2812762246ad27c5e6d9173712eb55b69bc5a0aadf6617316f263410ae4ab525d6397d6d9728266941e8299f8386f6e592991a0bfb09616f7c8d27cd0adccc27a1eaf3a55c86291774a0b5caee49bddcb584cb6d7d128a7a0a59398df297293cdb4ddecc7516f1645c9e460b07ad5312cab59a45928a8ed3d8498cb7d2d880a13676ad416f75b682beac6359b6a74b9a507b360ec3)
(pk 8 25 0xb94993c0b19dcc033b269ef720a1bbde35db9479163f3932db128dd6a6853ee4ad13447c53f2a9f2aae9e79e589e2e5c1ccc24ee4c1e28dcaf94fcc413eaf124793146e6344fc266533336fd9b968774e423a20b1b1193db1ce9572c31442ced5a462bb74546d970147b5d1eec4672fd36717f87d0489b7708a78a24f7b2aafc2a5b539752e767d3b5396c4aab9574f7c4ccb20f838db630e0371631d5ab946a4ad5ee0b0886fe964e5d8828f631645b1927041a45da9653c319da7ab536cd13f284a5ce5668f904634fa707c1f0892b51b7ea082b879778c8720e564a04bedbd680b1624c1d855a77a6c3761310f077d7905950ad53cc30b18386d372a172d84c058b4bbe2250f7072a9370e02cd610df36c1fa434fd0956ae49b65669d9654e0f8399)))))))))))))))))))))))))
(br 124
(br 90
(br 123
(br 160
(pk 8 29 0x2d4075dc9b836d518bddbaab295dd1ebfa5da3848725515c6de3ca8477d90982bbec07ca06d6423a14aad1cd8e222b83e5568e67ca128e4a5f63709459a64ab496b946c783a315b9da4e4271a5b69b5111a2ab9fca6f8cf84cca391b9d2aaf255071cc3f94c27ee83bc6caa131f90a5533bdd071f88e469b87eab92d569b99f345b7948dcd8c4038cf273dd366543726c6d4648730d55dcfe8e4981ca4bdf125db2a4d896b3a290e9cd47034a38e4763b01a0e532e12aec7be0e8ad3a2925a6e22aa9e265d22cb2a3632bb347e65251dee668f8978d4b4f117566a3aa3a3b9f1287ca6db12c6e9c3924773e363daeb)
(pk 9 34 0x12d5b64b45af8996144501ab4ad93544451b08db54a3857ac01cbb08b2efe615b392e1b2c9bc9dd570d4e5ae0ed21ae179a8aad066788acb0e52c277a0e4e99da557bb8872bedbb0bafb4dc7ea225fb77f768d2feb24beb05a1d18e0d6171cdf24467be76ed47655c923d488b0fb9cdda832f24aa9a42e5a94315aae5f55e93387e6736e0d22b98b36f4dc3f6751763b76a672f937ab38ea445760e41a675b975d5d60dd6a339955561717f0d35fdcf76f55937e292df60da283667766b9672f9a17fe28dee76aab6b9a1939dbac35e5b9a85479553c56d88ab6cb6d9dd81b6e97165cb7d9c6fd01bcd451994baa927155452e55bbdc7c2957cb739e6ee837c72a81686bb119a8efaa3b8339c788d49cc3fce068dfccedaed1d5a9722241a8479b597d1a938fc77b78477655a95d57a6e92b349344852f0fd3))
(br 113
(pk 7 22 0x766f27c7e871780bb637b382775ac1d54fe8db654971c2ebbb7f374482404ed377b86a2c13f639eea33794c1aa465a7301a6ce1dbb1e48cf41888ea5306b9a4e1f2098f7d1591e52e3b285c3f043c7234ed847e1bcd6bb2a3c776ef224bb3e30b4cca55e493eb5230fe65294fb6f7ab)
(br 95
(pk 0 0 0x0)
(br 112
(pk 9 34 0x59e71f2f975d5e3aad6e2ceee9bb5cab0dc1e90dc481fec3f5d1a889c7b138ff7c0dcbb6a71ffd21ac4962235f8956be685de7d6bb7871d64dfce4567f00eff6badc6a07af97537cd9aeffa67f95bcec2244b112cbfd6db5d96f4ff3aa1d209b8a22b52cd7a0744cb81afa5e27cffab09493e26fda8bc0eb78d68f31f50eff22d581f6237893e9588a0d4d07ab8d1df65909e65d418ad24b5ff536b87f038d774ddf70d7ab03dc496d09befab11a889779bb19f38bedc53b29894dd188771dcf83526accccf399ff56243b55f2076bd37b9aff66b8688e6e38e2d0f818aaed2f761178083df5f173a59388deec1a446bffbdd03e725597423ae715ea54ff6794dafd53470f8cd45f66af559de6fe7f2653e9bd372fdaa0739c488d9fac1f14fee071abe8171b5aadc81df7ba2b02eec739e0c1b3eb3e12273c72071a159e76ec69cef481eacab739b871f9c56b20fffb3c53d8abe05ca65f1ddce8fd37486b766cfbbd6ea0c216794cd41fc293eb956a68373a599)
(pk 9 30 0x49e380492ec0d3b5ea6fcc76e70a39bb65ff03f485fe66b254faa8ee0c53551f568761fa637f394f49c449ce46741f945a1ff4f9a3d24ced676678740fd3093bf71ccec9b1f86e9978acff1cfcc8fd184241e3747b9d05c6a872ebdd5a6f8cc1d7d6b38db80d09532ebe8cceafe286dbbccec4a1cadc23b58ad37467f8e71ed6f7739a1b508e9ba36915d7a7de38edf5fea1bdda50646dd47af48883e77fbe849d868e3c9026233b5fe1471c07294257a831ef92ae75fe81c576edb8dd19c4ffa5cba8f76c55831a9cc89f68da50af73dd3e3bd6022f28652a0c8f856eafed2c2460db2e87d3f27fadc1d3b2740e90a4ff80989423ad9af4ef37bb6d2837bafe3533d0a17b9a7cb54299e1e077ff12294ee3e99ba0b4a1817df15e51dce354299eedb48060e93a4fa5a1df3a653ab8c713e76ef29c912a0ef741a311b9eb7d3983a8f6b9c4573b15ed202609075576b0d58af5060b9599)))))
(br 156
(br 160
(pk 9 35 0x73f9b03e5bfa78b36dcb56d87514ccf1dedd21ac468ff644a41488e5bfb3e795422c72c9a19f09fb66bd872d74261b06c5bf213352c6c39656baee8d4a8ca952bbc6118de916eb166d9946ddab7ef19ec0749c211ec6432ba22d749da4aa9601d1e522bbc6bbe6ccd23eff3b8231e4655e5ed3280779aea4d6923196b094f178c7faef156db5d0989b4aba55b32ba53f10985612ed5179b1c9b5dd3c7ec9413900715dcf951a4aa3133e55e3286f7be66d80ed0daadd7738b9539f542ba1cadb6bac96dbddaee7c4abf94918e77f1f806a2def97f92edb497b5739df894f6f72370987c9cfb38172b11a84f364aba5ca3dd575ffecba52462411652846c7daeb96b098fc4a0b957a99364a8a85c58d655d2b3b95ce70374c9ccdb7328e684fec3e522ea239409ce8826a674bfc749b0e59566d99648ebb9b1dee5fc4b96b5c2312e6cab7b6c374a57bbdf26c1dbf656923515dca3b9c44b6ed6b8d9c5d65fc1d26d6e1b5574a421086c536e7de68fc4b2686f7cffbfb2942d75d47955ce9345d52ab6770ef6af18dc679fe6506461ba3de315df67139f66d0ab75b6b1590e4b6df)
(pk 9 29 0x298df8b948c0333b7416e68e2f391fda2c01dfff97f6e5bbd96bacad522af959ad3eec25a94ab47c5e037fead611af345bb4b60fdf9cfab7ecf6520feb07d456a1b295be93ff748c48bd49e62edab4995ec53eeb13fcb6edbdda5a3948911c382daffff99794f0dfc67238f1ecd7a3ab0ab1bbecb2a253cd04b6fffedf9bdd1e22ab89408a629f3caed8afff32874bfa92fe4a6bd5793a93ab5076933aaec2f76b5f9ed546bbd9af55be28fe6562d9ceb7a67b6ea3d56bf8bd94ce5523830b7cf90733eab38ca856a0185a6f55dd57b8cfa0eabad6499dce2eac57aabb9f997e5b55ca235b9bed7e9439ae9975dfc0386ea2d71371a2eda97fd2adb39f2f1f6026dd028d6b232746f2bce25900d5c1ba8da8425e51f7e2849bf4c3e2dc37cfa3aceea2f187ebf5dcde93a19d4756d9361dd950d8dc394692d5a6febca2d7a4fb6bcdf1657403929cdee9385a019ae4ab5a53c45dd75b68d338bc2456691f55e1bbcfcce3af8e7e7562b3dc977e85086c5062c6f6dcbf0fbdd9e715cb5bcd725979459c5946396e56bcabf583ee6248d67f6bdae699))
(br 102
(pk 9 31 0x833ca312a9b36db7311b0d5a2b3dd7e7b15bc9dc9a6684838a3f2f34dcbaecbf5b95a4e6f11910c8fb5c1306092f0bc083fee733f1add888c91a90896f0652ad3bfa45e28590afc5465ba914d596ad62452d77e15c2734137a2c9fa4e259720d2775789c94b2b98fc4a1c924ce7f0faedec1b8f72519868d1de51ec8839cfe4deadce0214bf6fc225e3b2b3485c5bdf8bdce64762455bd97e2699ce67a14e2a69755e68ab4dc39464ea34decbcefe07dae13c54ba6e0de0c8322b6558b7d641dabd9155a8b4dc832f5310a482b137ee66f96c47f3179d84d86e6919499a220c6e30d06f68f462e71755459122cf14e38ae8f1fa9b7534292a55e90caae706ea43a97d1ecfe3f5ea0c9bceeeaf057ca5bbdd862aa9118ea03812571ca4e2cb36c47305d254d5655ea28c59fd7fb76f8923a4315ded6ee2cdc05de57a1d9ad35259bf0b166e1cef6dd3b42a4e5f71e0c6eab38bcb9b58aebf8d2fd94248476a621d704b2b5da4576b735fb756cb50856394b5d735c089dd6328dcaf0af7f2fc725f8af6e668932b88d7cdd230d6f371cfe5764dd191e5bc6884f2857e7cb7272b10079b9ba396bac9954990f)
(br 96
(pk 8 32 0x2556ddb6f2884b75bcecca2d25ece9f75a3376cef46756a92838935728e450971c9625b579de839ccfc1b93ae2a89bc7ee717dadfb099c5bf3025af917e951f1dd5ffbdc0f895209d22de982eb517b9daf694b806ab8fd25e595cf59ba6c53fc4efd8e5c705cb74b6b262a75eb5fa05ca2838d9af46ab507404cce0ba1c3e23fe6bf9d9c9c47ddd5239bbab3997bcb4a9db3136128c5beb55cdf7d3386cd7adf984bf622d28f24da91a1d6ccac13067d23df5db2bc655a30ec49141f68ab097d2de6ebd22e61ad46f33485cf2a447ee233df02fc51576e33a325d4a54fa770623ca73d37b)
(br 78
(br 160
(br 112
(pk 7 19 0xc8cf7efb3b7c540e22d733c2fa6dd17f4263f0f92a779ef2994c3f23b5f86e5dde3f32be4638bc67763b725f6762fe7ce7c8a3548e213e28c355e49976bac8efdcd7121171b1f8ae8d004c67b392d1b7578b31a5f5897561712ae4461345c573fca8c3cfecad725da8f646770e1874cbe0d15d62e738859388af95b56beb)
(pk 9 30 0x30da48d1d2fd1a8e84dfd6e9343b8c325399f1bf99c76031ecc7309a09a0e6182bbf3ed54f61f30d85e492ed48a4c74b47b0faae8710813388969121c375909fc43189039d8c78d7b85696674260dcecf6ef0ab0e4a3bce74864d24d01f28ca49b66d22509c2612ac9deb97e76ca10c3919c444b24bbd8b24a191dc6cd2abcf2a7891bd2948e8262737f66db96a2476b986935070d8aa1f15848bc648cce4a34e529b299f41daeaa4133386c26861ade7f7578a84d78d5d4c341d2686d03a2e0dd5792f6e4b78cca0391a3b83722e36abb556ecfef192c5775789fdaecaf3f6a30987cd299d18a4d41c43943b80a61957936ca9d8a532917233be9af496b13889c9975ca1e9291d656ecdb085d8377b9210919dc3a5427217f81c4ab6c315c9667ac4e2613d75eadc4e9d80ad4cf7e0fa54f7ac7312d426557b99dba7d95c285ec967397ca01c1bda9d837d7714e946d3c4052af6549b3f))
(br 210
(pk 8 31 0x1868b9f65624e6bcb59bcc353014d2227d7b0915b5829517a6534d8753dbec0e7fa9fb5a94267f16cc94a58413284ae12f2a359f78c5fe6cc47f92ff6fa2b2ff9b496cd6ce6445bcfe4b4264539b8c5ff4ae5a125b209936bb8d9de421cd140573eb530c3602de92d60ee7e252f0d7f3fb4db0c33ff661cc09d2cb8ac25c56b2ff5ef1a1d098ae2533f950c9195424a5d5e67d1a7b1086d8b717f27fca4442496d284d1a251b54ef15c9b6f6671a1c7e832dc6230c218d4b894bf2ae56bc1b61b654bf8c56ab200e6b352fccec719b2ad982ef73edce976e9df9692aa07111ccaedd5b439648d71ff2363c5bd08763d3b733dacbf7d527f99bf518edccac558316b1ae6cabd15bd9eef2972f19b4c564646eb23a426ea92d6626546d2e251237)
(pk 9 23 0xfb96990912ab6bf3df36905aa84e5a56196b46754ae3387c57cf825af526b72df70328bcc4ee121f37a35d845eed65e1bc8b9ac26b723fbf61b5a83e5fa9848fbcd3247cc5a1e6837b9f6eca4bf3b479499bf61c735ee456b75795ff47be699bce67ad996d1ebf25b594b775e5a85095ca48eacbabdaf1cc6d073d84bdca607439d903eb46193df34ec7705fff0100ddb229c79a83b58cba58d35e236d73402367656e75fa987ce72aaffed6cdba1fbb25ff94936cf6d68383ffb2a10dad402ad64d347550fdd9cd1baccd4db379916e0def940149fa12a677ad43256d65e0ca9b2a01fa76f70e39a246ccbac5e0919f9bafb7e28618ac9b49011fa78fd8bc36d7b292873cbfe19e6b49da0cca3f7b14b2b99db5e5b467312669afc56bcd7c626be7c21ca8c33f5a836c598d9af1b9ff964d33445ca426cab4c33a2597)))
(br 116
(pk 7 21 0x4f3e73bdeefa976b6699a835307df4cb58e7d7255f5acbe3513cc650a838aeed5fa0dadef97ecb6c76384f15cb4cb4452722b5d5a6fde9f6ecd2393fd19af9b0dd47ccbf121f6bdb8fb492aa3d7cb68353190db9f569d91b2adefe531186f9af5ae021f9b8955b88959fe32cf)
(pk 9 30 0x14bcb9f699cbef199a734dc1e64a5ee974185ffe71d57f4536f127d22d37a2a84dd47da0d6d86f3545a575048cf34bb420620f7fb291b5ca79d84fb1e2b40e890129d149deccceeabddada178c6fd713a1e971941a3da79d84ec07fda35b0489de7178240fe79a1688edd751a92d69113b6512b5a9715b0a3d06ff778fbe6dd73bd4d99429bdeefa9776dfeddcd39f585fbd0e5a178c3ab3645d629bdf9aea66a6bf9293ed0652d7529945b45de57e671a8cca41b7532e10659a83763db8b673331e2da5f496ebded16d7edd7bbb16c3256377b437cdee699747a0ce7f518034cce764287dcf7ed60e9fe15fed6fcdf4cb585564852554b94af20badf5afd4c479a078f88a3d845e837fb3c3ef9cbdf690133df587aadf4fb684396bab4ecb1fa4b4df98adfe55deadc46456bed872fc8747b09ab5e457aeff4cf2d8ad2e46e3)))))))
(br 103
(br 156
(br 143
(pk 5 16 0xb7426641ebaa3c0a2dc1335e0d0e809805189dc92ce6bf364e8af79)
(pk 9 35 0xd0c0e64a526ddb5ead49d33cab99d18979c9056a8ff05ce2646cd44cf00e4ea0c81d046eb51db828cdfa636f8c16c7a2cff0edd16746bd7b19c4e8dcdfd79582ddf61d68f9aff2b5dde36bc7e8b33a3efc16a2d4bb4339585a77ad48ae782e0d6337b08cdd1c450d495bad4a49d5100b8ec262bcde92b55158bb5842b7fb5c71810cb1c1292743a6686dda637fafd849d0f3348be433d519a054cdec28b2742af35a5ba8a0c9d614594ebcda3e87118ed35fee4f5da137835a39150a5f419080712b3112a2735fd992dba6b8a837bd342936f87e1fffc6946fe46f38427db7d264629fd5a1b0fcd1be39c3fa1234fd5bfef61141dedb108449b27a13fc6ea66fb711bff16229da66c9aa2d773e138df3243d69b5cf934c4570aa6e19e750d621921309ddcff7b45e6c07c9885f67b24fb6fc51ed8f3b7c673b5f5e5ea0c1dc2193336271be96837e7cd78cf68b479076e653666ced0cd7d7805c74601114c7b518f13bdaf022bf9d00926ab8748d4500a5bc6014622da98f1672b35e0eb2b784249e537c67e7459f6d7d780ffb1f306f86742cdb74de069f9f7cf9a835b948658d7eba8def63e8b47a1c66bdbb53ad7afeca466761f7))
(br 102
(br 123
(pk 8 21 0x5643a77ed4da53702efb52bf76f232879de619179a1fec8ad2b72371cc3275db4179e7c93ce3b5dc7c2b35e0afccf0aa4d135ca52ee776c8a7e55d0584edc9da9bc06d135ddb9f67092ec3de7dc2964a86eda2c2a239b9f7c73eda1274170a95cb6dcb6dce78ed8595567648fe5c4663925486199ddb22b4a4d1fba1cd1ca5577bb79aea24530cfbf7cd04b59d05194da8de937e2ff3fd)
(pk 9 30 0x476dfd1861db387b0b964795877f6881fc5d719de6dc63849f940f9a922b026f233a7d3b81c1a875eb2b62855141f82afb70ae71e4a3668359cb557a4923f25de0f07eb2a1c8bcf9775bda8caed247c66830ac5ffa8d655fd44ef0755a6cc048a6f5ae699b1b666db9f56ee233ad5479268c2a9b993cb5c6667e7289de02659232dbd18e35e4a88acef013218e8a65871aff5bc02468718e32ec70e346d41fe6cdf2a17db9f32bb17f923f81c022a15ed43f9849adc33c9fb24e39fa7de7c1057827e333bdcc7c64bb667b499df5770f03da4081f6a41012b03daf06228acb9ae6bb087d6e0ff3ee067fa926cf35951e46760638c393d546757b0666b387738e8f2487811d5bff3a5a959bc460bc38e3a299c038568d0388aec9d2d6488c088e1c76de8ffa75526936e3b1b3589de58a0f45a86870ee928f03f29f59c0487fb0573f613bdce82ea19da3d24cc6f31953387cb88f4584e9bc0e46dd02e657b04669d91b9e0efd15e8738f775aa07f9ed16e1efa7d92138353701373b5d547338e696aa3ceda4de454badddb0124d37389599e3b87792abde981ea41f513bd6a6f73d0e025ef3bf))
(br 90
(br 157
(pk 9 28 0x2d59b19e491a0424e6a3ad03a5af68949b4b517cc25ffcb8370f1b7487bfdb1b5ce3c81cda92665ea74479c8d70ee8f275da1bb3ad7296aef0276effdf9f61ca481c67e7bb40692de6d749d0719b4c3949c5c7115b48727721d3aed907fce66792568749225b95bf374d5f9c9cdde20f3c9d2973ecaedabbb12c9719e4a0a4eedc733946250b4d71b18e0d2b5157f207229b4393be6e0359ed449777e536a16948cd62d1d9cb9ead15d7f3b22e46fb3ee5cfb7794c4e66c18d74968efb9a77ba4b94dbff9245fadaa6af0683c496ef68eaba0ddb9a4d5a9fe66d39419f1ab778dba78cae68e1bd72941a6eed7f0e669da6e73d77d92cda36b394af4b5a643db88e48eff674425e8ee7ca4cead2c51ef86d6ae3a6ebf0f7b03a0d9f6bfcb25e3389156a8f32255db693b6563)
(br 165
(pk 9 30 0xc67b14a55ddb2cd0a49b72943bd9c5fb19cf68d45c8c52a22e2960f3cabb79cb798950856fcddbed0a5e5aed8a5e39c41b6f07b18677ba2ec7339f3eeefe0da1cdee7a88c77ba4b690be43dd8ce6d7e3b3b4273fd9aee233f57b4ee084becedd22bed9ca6f04a4e7da254f6dd418cfcca4e2f779924119f8e33bdf3c92da3198e23fb4061d19243e0d672aa166de37b3a5c93da55bf3ed372fa316bbdc056a6f10adcce59ce3f3955e56cd7e7d99ce28c463ad5058ca2975bc6ff96e3f20745d7eff73b98c742af4ed925f2abdc056a64e3b4722f6f36b9afcf8c13e2818953fa3672e702bdafc75f8c7e6dd99ce317bbef97a64287abc960ce173fa1833f1f5fc8cdebb9f18ee2befaddeef62d6ee2bc1702e7e461bb8a22bdbca6f043f6d2d4f65aa359e497e6f6b92d25d8d8ed771443cf39f2ffb56ece4e22f81873b4214b5a8189afcf9da36bd1ee1e5ce28ce71219d58a020fd737d7ffbcd)
(br 143
(pk 4 10 0x1fed713b9b4cec20e9bc653723)
(br 163
(pk 9 25 0x12d153f8b524ce77a5c9233f04d8265fdb8ecc49ca9bab5d2fc5d9944b5d8c70e87c7c64a8e65a23bc096e81da39955c0fb51259da39140c54467b535e1d194cc13068fd7e490e9dede495a86709ad465f68d5fc4a339fc92296a3f023738b5a72d0383108506769661d71241e04772d689279e388ed83e3b426f8cb391084efb20e9a319648fdbc717da07177fbd75b92e6f5105a8b1a55cfcbb813ef9d7f0e7d8b179f0875d4c270ee6ba35b9af84d70273fc707c042d1994c77b5336a273fcb0d8075d6b24a651ccfaaeeaf4624da3591c966f8856efb6f05a92ce234dcceb533ff9a083e3bfcfcd7e7e6ac56e1fd0c7d80e6b8a2158a86f1b78e37a6683145a3c4627fb3a4d768b465f6c206f9afb3f0796a07287759d5bb2906cee5b1e24ddf7cf46c668e3b14a6be8fcf83c57f94ef328d80f176ce06f34c701bfe9633996c43c6d6506d9d5a253fe4d06db87e761f3bdbc68f0e428da280f73f9b6a6bbed18b567c0ba49da5af4b1fb12f9c8e98defb714cd31cef3fed51ea63b0f115f11f49a24ddfeca46c8e8f25bed43637b)
(pk 7 28 0x5316b4c7cf67b80c947a5c0d47b392754cf704ef438ca642e1e0f9ec953bdcf637f8cc8a466d0ce60e7d81f94961edd49e35fe6d1f86c8a529bbd92e81d7be24cb9de8322875448dbed0fc38ca9d2586dda271ded773c96529b966456547fee51cf7abafc64c6ecce6f)))))
(br 72
(br 115
(pk 7 24 0x46e4db0a5d16ff2d54af1f33b7d9bb1e2979e4693bb6d282f211d139ff65e92db7334c720a3d0652e3bb19ccd76de3b18e8f22b8a36519396ae78edbefe20a6ceccfd0348f3aa8c05f5d1d6eb9d57cd23ec6d5273b0f12dae93b75ee970e75e39c37cd07a4eca82e791bb6d2ef23c9b074edaf69232b)
(pk 9 33 0x30c3c97871067debf343c937915db50f34cf690c99ee74134aaafe4b0c8a8cc096f37106651e33229548f088fc8cd672a9140b78e3df27557d735d7d16dd824509d3773d62e7439b51b9a0c79d71528a586130db39156a13e699fa47a6e19d70cc6d88ed447c72742a414b7312f4226e0dcf19dcf275cfea1cace70a30dcf43bb61ff7209f41d159a1e6cdeb9bd0e330ccdcb7552de5cbeb13ee2d0a41dd4199e03e9f394fcff8646a7720997fb677e9b5ee877358ebc35fe867eaa36119eae4e9de6d207a68b1ffae8b46be9b61c4eeebc6139f66e6f2074535cc9afaf13afa3f04fbcf14f5f99aeeac18dd33c1e3ccf1f60a5bdcaaec0ae1d32fa39debfc3efca432fb4171ddb7c5074286c059e49b4b52bcbdf275575fd9acac2f712a920bb75576171d0aed0633de8ce657d3280ecdb523f47259da6973aaec463a9c75eb77c65a83ae3915f5a39367744c2a3f6494be64924991f23d4c3e23e71623f245a923c66fc23515fd62d2026a7d529516f708e3d16a705e79e07a49dafdf68b22b9eeda5d95a5ee6d417790482ec3ecaa6f273836f29a077300e4b469bd7ef72987ed))
(pk 8 23 0x73e51e6f66f28daafdeed2ed1969b59c2ee7cfa0d45dbdd6a467341f6918a91436f49bffa23697963348120eb7231d98099b2376fc5a51ef712d8f2806f4797be71ce359cad999eb147afd0646bd41a65baa8f755ea2631f12c4df36fbe8d3bceccefb6936bc92a9763517b9487dc55eebc3db2d3effc82ffa27fc68f68f46b2854a73632d15d6a65cd85526b986d1a4b45ce6a24bed3fcffb77d78efd7a5eb4b190faf2b)))))
(br 89
(br 120
(br 163
(br 104
(pk 6 22 0x2e52aedf8174fab57a8b58bc6d741b3922e989f5f0ba9f32125baa8336ffe49c78ee15ce2ea3caa05f9cbfaf)
(pk 9 27 0x71d8c052e4e9546cc238ef7432a56b158bd441d31b39458d476361a85c27ca35e55578c0ba2cedf46b1a296f6fcbf03bb74b54b35d45e571c2380beaf848faecb6727c852dbaeaa26511cde492f33af5e4241b6332aa8bf11cecbe528d6db049d9562c851953b7ef2953aaf227a65f8b3529d84aaa1232ce4542ef919877174bd261f990caa94eb59b156156cd1bfe7d94abd0dd7e153288e518d66c8ba2c37ce127ca94c1366c52ee8cc7660e80b299758a52abed279c35634603741bede3672ab0a47e5516b66c5e930171de419caf1bec328b9bc052ebebd38e2942dfb0c8aaf5e37de73fd1a93515e9de6f0b51efa24dd09ca7cfaf10b1e15b71d555dc728ecde552e557d8096ce1c9f0ee01d6ca5b353e74649b5e46c6235317e3cc763ae1149f0b6151eba9958dac352b29c3907f48b5f01bbf5d2af164a93a8f7d45c6f778777e6f34a1d46632ce1997eee5c08e64de9747eb9f7c864c60432a7cca2d7a33439176eff94c9f12196b3bc1d7d015512f4c1773a13a14c277c1a4d7af1a2df51fce0173afa850b456a1bfc6ace466158914be4c6a28e07))
(br 155
(pk 7 23 0x23a74ae9bb6d777f5789d9896d81faf9dd039152ed7811c6b4d1e3361ac82e1fddd161b184fd6e6715e1fbb236d0ac172f9a41e2fa6bbd697a156867ff4047d767747a62272228be7ca43697469b457c714943637d2f8ac2ba645955ce6731bbc2b0ea4e3fd612cac0d0ed12991ba512b09b4bed69f1b49d0d8cfbf5d5f4d2be4f9f7fcfa2d796f)
(pk 9 32 0x934368e895cef2ed9ba35dfa0776e386c770e831db1a3dce49f243ffcb9149743ac8bb8035fd34797cd7e43cf3fe0425a20087a3cc61b55cbea26bf276ce5fb5999e4ef0dadaac26632db650f3f00ceaeaff2c99d26ae1b6d39c5a29cb9b5a47f8401d61b3256b581fe466d7b49b444ecbcde71c635bb78c735fadfebd429baa51abc4ee36835bd6f7e31c1b9c6f223b35f57c81a8c6d974386fbf23926131dddd7a32938de361efffa151d339e75ee73ca3695507fd514b1b4afd0e6f05a640fd01e0bb47478fccf322ab58cb7e52e75b8d59dda47edd328f4694a65925f0219ff35d135a8b68049d61315e6f3bc63aea6d76ccf7fb3949535f8742955c09100a311b761c07b3c18645a0cecfd693e455c29f037b6974d5a77a0cd28d4c97fbab6abfcbe45dc7096d3c266302a9f27714e91aed6648a81d6418ccbfd1d09c03ca57be8ffa65fd79adb51e36998ef0af7e4b76c4eeff2903689442e8f1277fa3bb0ef2c91db8ed7a9b38c72e466b19a5d7547557012253872b)))
(br 115
(br 156
(pk 8 33 0x1c76527557023b322e988d6834f7c3a46a18adba7143d075a9cd3a7794715e512280f5946db1f8935ef1eea6e8d8560d67105459d6a4556b5e73c58d57f1f978021d5d456dd1fe91d550c89a387ad5075e83c4da5282d31e414b446b5291b7760c49a886af4036917aae52822d08c2de62bcda0133ba3c0307809a5613413bc57e52b39c19627e654505a83bb8df06c0d335a4c2e533380e907f4e3407835746a1a9ced57ee3a9db8fcb54533979370df5e645dd1671e4ca9c8d4060236683af44b43ae73bda4d0c1ff1ce29ad4093aca2bc3a5fd4e89bbaf98023500f989543657fbbd2717f7fa4ed7d125a1a715b416b39c7836955c65bc0e81a96b5ea636785e447bbdfe0f294199c6fc22f6905aabb0c134746277589)
(br 96
(pk 8 24 0x2d7b69d588913b85f7c6615f9d5d506f276392e5eca0e85a5332ff93a36649bb73b5a3f98dde68f378cca5577917b8a04766e8be996a665bbee086d03a3cac057dd3b4ab8ec8e975b3a6d26e8a94a622556f96b41b877acd656653be66b092f2d5be81edf3b8673b732bb9e31d5ae280986e5a8f0d94a0758fd0939bb5bb1cf6b9bf1c2bbc79cb23ad54c5b3d70420fd807d3311cfb73ee95373cee8c5beb0b5f7d75179dead5a8fcb79758b3f927cc56fa331b5743bbc6bd47a58ba5246fd47b8a9b8db6cc3ba5c6d695bae7af)
(br 90
(pk 9 26 0xe6fa6b2cc97d205ddb9e2cdbdf56aff09d768a513b1b39998ade737223b1293911436da1a759deecdebaa3ac2229f895375a8c83edb1f4048f91db38ce5e5b87e11e381be7dbc64e7a2377fed43f190266f5f308f3a6b77bc87e1f9481c2d17806faa2ed92cce08ebe647815a84bca6477e942470794a0958ad1fa3c1fa4977611d611778ac8e856ef981a8337248e77b68916798083d44244fecabeaee40e7eea8c700c1568d857d60b506d2026b3595cac3f0f08d69addf943fb13283c25f40403a8ab7ec73b57d9e3d602779391656ed6b5673371ce8696b376b159b422e7f695398a2372227281c7be3991e7423f62beb82bf34b895ba01df65d6bf3d186a20868786ec2137af986c67d37e38ef9d35f9008fe07359bbcd2e2fb50ff3f90ce7a7741b9d36a86822f516b3338ea1bb6730203801cfc3f0f12ed4e637177e3e12312db423ac48cd81d5116f355c04e7ce7682f2d6c2d2edb78c13738d40dc1670378ed6762223488d5f68a05e5cda2292dafcf03c6a672752ee62f12f8aeaf6eb5dcfdafd067ba4b76c77b9bb412bcd)
(br 160
(pk 7 18 0x4f045e126708b284ef19649611b50d20a311c79954b2b4d1a4d92c7eea8af05dae81d1ec267737d3273ecaec76c3fab87fccd6243403a39af9617e52fe9b14e0cb8b5138d83f6182b5075cd9c0ea0b5bbcd)
(pk 9 24 0x198ead4d68f3abfeca91b9c5e5a9923ba3f335cb85bf175ff47d46a7ba09daeec0eb5a077fa0b0847c86a66d1ced071799cd61386dba2af772e6b2b0cc5e029715a0bcda92f342b0dc71f98c8da561d379cfcf1bb7ae7ff0cbb3473b2f1b4056a8db0eeb7230a86fe95c35fdcb8c7654b23319129de3bcac77a28dfb5068fcdfa4019f697cd0cd180b96b5eb753128acfb326b2aede8f6e807e9fe9d3346cb732f399c9db50ae5e5bbedd8c92f9e7f0adf6754075b29de1ad34b8cdfe4bbb1f75806c2e58959456b73bc5e32779fc1b8346afbef192da39dee73fd6a465767f47beb59d87e4b327d694d617fffdf3358cc033b0fbcf36ae32d22bcd74cef12803caf2de6916a5ffe22fde7dfc4ef146e2b4ba621dc4ae5ad740e2f75fec96521f8dac41f93ad9d15ef48a0e3bf58e79b6a0adafc5d783fbb9dfa43f6b3099bccedaf111b9adb41b0b8c3fb1baef73ecaa0c6225b6e6b6f3eb47ab9f76215d66fe4135b6b9b9d189)))))
(br 116
(br 156
(pk 7 21 0x2957e0af8edd0af9cafee732925f32ad5afc8caec78f0ae248379672120bb74bfae7fb788ec5743cbf0ebecffbfb9c6a93914de64ce39f9f903f58ba2698e664ceba8d4cdffafe871195a3d8424be92f303926857f99cde5f47e935b9bfc2412de33f4740f9ad7883e72fa991)
(pk 9 24 0x9542b5cc97c85e720c3d2400f0b1fccce41739f3a6e972f8135e1c673ae2b958edba326581efc5ea0c853267b582ee7ca4a9cfae9714bfe9b979ae50dba1dd18c8082ff45b6642b8f739b4172fafc48bee740fa4d77399e2f5fa074b8ac1b897de69ce12f2e2b751e8b83c57cd696bcbf76a653ff2fd6bba3b6d03f59ff91cfbd71ce5bfde6bf9dafda662970efcb754e0729db31afe6466649958171ddf85e07db855f6ea9cffd1da6536d1df064c75ce7ce5ffd6eb5e6407adc570aaff3526988eaffb72d71dba9307ebb5e2403b3e7e6868db36b751a1c04777e2f33cbf2b69096bc1773c7ae81e647e38ff52aebaa7673bba678ad1e44b701f94ae0249c28559dd6a22d73ebcc199e0791ff5bab715ad466be40e5fbbc4b49db41d306a257724faaab9575dc4774228acae394ed40518ce15d0642da82d31c2bcc77f42485bf33c0d532b2985c5a878103f9cfb2959b0dd3115cedcb5e9bc5efa6782fae6447))
(br 111
(br 156
(pk 8 27 0x5329ad4ad1a0dcda8c0b9969aee6d1f995d4650f5d4de8f51d21fb5978d74c7e6bda9152605c341f4d6e19695ba4b15e13e500b79afaf668334d19b5cf5d0085f576bca68d9cd7a359b226e94c581d168d7e7cbae2a2d7f6bd1a1b655a85a6f922d544b54321a5622cda4dba4eb49bdce81ffc470e03594bb996956b36930740aab083fd2242f6b33a4b08d5e6f55c1d4993ac22fedf9)
(br 102
(pk 8 26 0x1217826afa41d792ae767e5695e336137801e91d83b2e3f26d16a22f79d603cbbcbb2ad7b6bd378cd84d4d2d61a04915573cd67607a30b4deb5617945a8c904b875d8ceeea1a2c8dba6f73aae6787338ca5d1e8c445a387bec766530eb42b705d774997c9696616925acbc6b0f52e7a34089b492dd9c8ad0ad422a4aa321ac9b2770bafcbe2f379cfa2a6ea237a8b9e9d115490e5ab2465d8ce1a464b85e4eb9e93bb834e7dba2d45db1afd573c52a3670af6b0f115495427c9e45f55c1e6f5ba4eb573e6b4255296905c648c0fd003a62d50bbefb4b1e2ba811d61ac78aea8d022e97a1c2fe78043a16a3c932955daeecb53bfa04e06494e5c32766665236738a3b52b53bdf7c66ab892b)
(br 96
(pk 8 26 0x2bad12a6e794b0809bc9b0957f55c05f7d7773d2e4eadbd634d3ff0adb4660d00cd6a32412aa53f240e1b66c6f9f0ba884ee746a9b9bbf7c660d1179e446193902f1a05d7c40f2e4983537468af59bedc40e136ece19f912c12da2b24cae5e093ef589b2fa62fc2e122b7df178cc9b79524980dd89505c1d1f93a2f2c5044ed1efbeba8065693694919a937b0a1dce6714d9cb55a5856a6f7393aabff8097cab944bb68ec25ce02ceb4215ffd30252e178ce9afeb3f8773fe8609dd79d79ac81f740df2b5286ce15d33eaa84a3)
(br 90
(pk 8 31 0x3580befb2bfd44de332a9ac0f0da367ed6254481d363ec9bf610cc3a02e1f0e40ebf17f3dd81fce5a8fcbbf54464a3aea169dec26f5a99c2bc495405fe8781c22127be09294a8446f2e9deb534a2bc487f2f431d9780f5fbf35c23af9c7602d79481f9e374364a9543df64d5c4bc9094634a37582e32553b6ec060d1259daca56ad1cef0139f570ceab85dcf6b5f068c8645d777e73e73eda92ff0d8cee9038cc683beb95736892b07777eaa48059a1a73c23752915da7739ecda1926075e9256a5de357e2baae7be22e66ebd697fe806896a2473c1bf66e00ad43d44de3361075ac8caa2bf2f9)
(pk 8 24 0xa5959536b5f34172fadcaa77a98effc566f2336b2fd9af5eabc4a3b5a990fcdad64b5ab5e243617d4de448536e2f09764beb8b67ac36c26dd4925ebcff019fe9b1de50496eb67ac3653ff04e9b616b3fa0e8c34bad84cde6466fd6bb2a1c56ff2a8cb96a3a6ffb0ec6d954cef6b3c893fe284eb97c54b810562f73b2bfc1d00e5dac12cb5726caa35959905a1233770c81790f28dfe36121bc6f5767f1d9946957717ec05cffb7f1942e8711b2c9793b3bcc26950349419ca7623138ed9f3295e06b3807c83745c90cefee98376132afd7187953c8bc1b928fcedcfa31438d984dfe254d96a15ff88e5cb51f8929812f8c315fecb5e2847afc9e72e69ae1fa4b0919d92f284a8c5ae3b89619caabc53b704dca937770f)))))
(pk 8 32 0x6cca19d96a93e2f37995261b1a9826333b1dcf27c96be07d309c4b0b856fd06a2ce4d1c4b6fe7f5af51672222b84e151bfecd791c6f4f8578754d2eca0949fe61e92379990f7e01f382b3353bd2fcfb262276d77dee8e75d85034ecde37de8ac1d51ff17b7ecf19ddd5e715d24e666ca8500dae67a5c56b73b6e88e08b5c35fe970108e2b19806769235465312623ce11ce4129f6859dd7a923542a076b9df3158cd06b76ef1c35e535cb83a67462effb09cfe808bc25c70fcce121b0153513bd5741d6ebe4b907e3a8b5da977bd35b3c67e722f527cc0445fa2f2fb8eb5e7825c742869038af7e347e38cf9c922effb79cddb1783ac24b5fe7fb7a076b4ff9)))))
(br 96
(br 120
(br 105
(pk 7 22 0xdb9deec2026713eaa977d4385aab9accb4d625d856cb2415739579a0c539c8cf3504d335ec649731765d9b27c97ff09095139fb0e66273ebc5b23e4f2e67992238e622f6a636b996c9f65ae75f)
(br 98
(pk 7 20 0x1ba83e733b59745e13e5ec6a1b8e293524f902e222f7f8d4bac8f1a319584be7e6796eb3cc8f6e53fe6771c84ed099e6770ba3a4c762becba0e728baa1bc8721b62e8ee17837ccc65d27dadb42b14fd354685505ef52efc737d8d2a8d427159431c96286c44cf296e96fe63cca11bd2aa62b66090e9d8b74bd66b6316cc8e92634455e747d3)
(br 91
(pk 8 25 0x19c8136ea3cff7726c26f27cf70201d0396c7deeaf8a4220562272ff613392eabe4e39dbfc547b3fcae88bef23e35107eef2ff1aac404ce765e4c59c93e1149948f83ae3b58bc1bbfd7d1e08c628f5b07c474b8ac48b1fb1fe934a91e7057266b2f6304a88d45e67074be2a9f6968bdd9cfc708e1386d1fccdd28bb319ac7c7e0d3a9c93e6f33bc944062ec1de616cbdfeb71599e24bd499744e3583154ffc70ae3c2f5e8fd0ed6238050e5b55bf35a4da15e8aee7290a9ac2b92a310ee5fe573a4d2a8f4b)
(pk 8 31 0x1b5bd950e5f85df15dc9330f583e97d1d4451d6e3966e7cef2b0af36d5c72cad06fb791bf0997883b586c5ef6a3241b274abcc2eb699cce7ec618ee1ca4d3147ac51bf46d0473b0978c17dd28e028715ebba49ba1af1a865d49af4766d3327fbf2a97ecf4197ea31ee3994968f0622f81755fa5ff937495478a836fd8486d7c2a8fd2376fda40c58edcbf2fc9fc9683479553e13b9c2da7c156621facdf7c6af224b72508e3e08e0bfd4686bc7199f4bc3f973ec18e712be798f02ef63ebd845876b49a916fc8f71a8f35cbbb016891bd7df7d2e8717caf3743506e3bd8f77f00c12faaa5b738bc9f0fb685fd631c0556b96255d5f15e9bdc74783403690b545777396d84043e2fca2fbe2d1c5791e1ae3a0c7be08ea49532a7c9d55d2eff012d9591))))
(br 123
(br 105
(pk 8 25 0x7b9b5cff69708eedfa150470d0d9cfcab51adb4499e3ec10a99ecac8ef709739b636c77ce8dd0906a6e13eb33613398ce7a5d94ef610b403e386392725cef8c186eb6bb2fbcaa9db41aea16bfd84c629929f25e99f606c133a4ad4252ef18f7c7df3eed6d38ee78d9ba73cb548b8e4fad53712a24cffe71c54760ad1a629ffbc6e3a4d495822ed49532f99d37930b5e384722d692673fe6eed2fe6c77a4a9b75add8ddfb41f3f3)
(br 91
(pk 8 28 0xb703a822bffa0c4ee11e795b2e25db9bdd89cc98dfda1f8bf8e7feea6e17aaea415813056ef4b9485f770aeae6efc5daed07f639f87f70acf72f630a8ed262bd209d45292b0a88b745e975abdccf3799dc7d608ba57fd9c9defb18e92831ba4b6b30c369b9d8eeca42a8312d8d24cb6a56f708f442b2ffff7a2a7f76dd656b55145d94b0befa4ad41a8255378fdeebb86c7cbd0ff67caaba49149d7b87c53ae89c75fe0d62554f85ea2670743e33f91e392d068f6be7)
(br 77
(pk 8 23 0xff525f95f4ade30b47e15e92ae031499a3d77037c9bc6bfb2e6b4fb08c8ebea250c5a83159cff51e8db23fb51bccfaaa498ac0506bec6fa2158aa5d04a29f0af581bc539bbc5fc6eee4eadb0e51a2419f3415fc9d7df769ded612fa0d3595b6997dc9309d81c1a49d1294572d6e498d99e3ee1cdbfe207455512643ffbe205edeee2b1663643e8e5b88e23c2e57cb8a40bfd2f41bdc06aeea2292bf593a2f617b85a1b121f709befacdcf8af615fdeeca73e36abb78092b7fb6a5dde2fa0b5854c355dee778e7d14c37f83af283179deabb7b299e2bcfc292b148bf74de8d1f99ef2ed41bdf9e3eafbfc5f870a92c2412ef46a8a3f9bb)
(pk 8 24 0xb17fc242ad215d88369512b268d06c071b5bc0baae3e104ad4a4d6d5419270eaba4d12b493acbafb2f24d066ff3053f617255267f915b46fabb9984cbcce0dd1fa1ff7f49fd24f9b287d573f0937fcac66934947be26f147e6870ac8357a237fbb082b63d60d8f8950b5fee7907871de6341ab5a3e514792a21b13aed85a274af68e25a16a3547439979e7fb7c951adbf269581b6d6f14749bb591d1e13cc0af32f04a0cbfee04c186d7733d44a3b389753571adef0737c7dd91e829322e5d20e11e5dacdab1fa1db5a933bdc8312820486c2e4b7b806be779f5628eeae49f27d1f1efbe2bd27d57ecbd5cbfbb2feef568cdeecdb379059d0cea4d6143834bd33d4355793e959ee4a7baf6887c5defe58a619dea229821c8925c243eff338de9b7))))
(br 115
(br 105
(pk 6 16 0xbbc76ebc64271d96b3638fe31b738588e7ed2eca73116fee2808dc9821fb73ae3ade89c7d79af150499df5fb9045b124f807418546af391cf1da94cb72553793ed)
(br 98
(pk 8 21 0x3e945bd4c2d55de4ede333666dadb4ad98bc842ec1b6a417ee9ad3e973bfdc6ea3edc6d2141b365b737b309c8f1b8e4cda62ba1f4568353b7e2b58973b8ba22b68abfdde74a63f676336ea86e759fda10db365d0ee8f3b1d376c50e4fcd28e9e35d4b01747584d3ad2823f71e34352e906dde31b7fcd299be6f2652d9db08cd4c7e6d15ec520e3436894b3efb9e3613fc9635e6138971a06fb8a575e53e469a579159dbe94edd5b2f7f)
(pk 9 27 0xff128f2755aa196b2e831b79e8e80944ac73c3a6f610b5eeff4f97abf1dc78ffb515807419bfba06237d5c242bcce6ad73fe852d0b08943eabc97bf80a8a34bde749f3397bdaa1a3c57a4128f7d431d9592fc7474d326bd237dc76172d53e3bdd3ecbc763a0d10721badfe12cbc2f2b47bdd2e76ce159d8f9adbc73ff88d3b1dce1d0ab7493761a3fdd8eb623e34bff1c2adda23b1d2a3b970b6ff763b39a39596a05fb4cee7c364eab5fe81c9bbb0ab8e8a1ddfad9b7574763b5dfbe63b2ee772637e3cbf9fa313ff9d57412941cded2f733e10aca1b8eb6675ebb57e52ed9ccceeda5d26521f15aaf061796f7435bd8e3f5b159de29fd5776d06eed50439612da867793e2b4b92c1a155a9c84e92dbe311faea27cbd62109df3419cef4c2766f17f1ce3f3ff87e6d20eecb34c5c72ea074137c270a96ea4d44d3)))
(br 113
(pk 8 32 0x4688d4cfd69305d7ad29753017931fb9e9b9274c34ddc9b00c396549bc72e7d5fa5cac2a4981350ceffb17e563640e8c2b0570efb263f1ab39f455caca64da47ccf7668eabb78834e3c53bf2f29fb96c97f22f64f98a60c9f1826d650c23a435bfd996c0e5aa13bc64df4766c34c69102615b3c12ae2d73a2af4c2d6d7d231679a434609df8d57a3b0569a914e0a309dfb295b846eabf78c8c2d5e8d4cfe4a7065311ce4069597f6f1e11a42c13479f6a56c22366bd7924e98af989)
(br 111
(br 155
(pk 9 30 0x331f81fff9109c96207767ead5b887fcd0dd5ad776bc76974d373eefdc738efb521173bed969a5af3b7df1f817baee8175ff6c7dce83613b5e6f9475aa3ccec222bab9d19bef9de6a56817714664eb086cef763f9707c1fb5ed23e1776c6a5573a5aafbebfa7cd2d7fd186374ce1771d44b152196a8ae1b73a07cec2f6e33d23576c3934cdd7ebe1abd1d33996895fefb6ea4d6a1773a694d64ee68e0509deae77bef8ccacd66f3fc7eedf7d757d2f8ecac777f1dd5db42237bb55cc26daba8ace386eb5f7c5f2f19857af0e45a5315ad49f46db75f46d15b76ae8c6bf483a763b740c544ef2f9199c9f014eddb1af903ea22b66f742f528f2e853afd3b9f7d19cf86d77357b8aa24b35ea4d68ce77ef9acbdd88cdeb54adf20188a47c23afec2d29d342e294733bb6ff55232d515d35b)
(pk 9 38 0x28e3309c035228957eb9317b57b74dae7d77328d9ad866b7b1c22ef24c3a498af4b423bdcf97c5eddfb35ad9f6bf9222a5ffc0335e2b46ec760472ccef3b794036977cf5dcca1a6d15e93572ddcf431357a7402fcf069b4ace7df8b5ce14d2caca2366d0b51ee767611fe56222f0204ea6d47e6f02e71df6b6dba15ad55767479bcfb115b4946d12f85ac29f07fa364e5c973b324f2a3ed3aef6bdbad2117f94bec0c59541d142725d9c699733e8e05e89275776024fafcdee7870abeb763b3346db42ff704df7c2d075757393a6f015a8f8a673aaf26feaa0fa5fc8ad45236bc937d8fc0be8eed86c8cbfff02385c8dcb457ad02f44672ab85e1c73a8bf7dd83eaa22f9119dc917cbf6b0bbb6029aeaee5a52168ac3e4bf915518af06a8db8461b4a4892d1b6026d2ed145fed83ae725fcaea1fb09bfcbee776cbc1dcae41d575dd44b347457ade78aa68eec9d35d5c36de79254080baaafed46978eddcb49646277098ad6a1b73b3fd))
(pk 7 22 0xdd2ab9eed9bcce21057e7e7d07347d2762cdcfcb91ada52f7076de6d13c525ed4ca2afe69f155de7339eecac4f8107c73846984ee91f339998deec4ff90c7927794cac2b5267a22fd4dce09f37cd1b6838ee5c215d00e914f8e9f1af2af36906fce77a9bed2fba5327c9d6e9585655537f))))))
(br 173
(br 61
(br 135
(br 165
(pk 3 6 0x25a6eb16371d1ebf)
(br 177
(pk 6 20 0x49a8c5ab2ff0d994fc5be2aae1f98efe55c2e7347adc175dc1ba38473fc7f7b843da93b4b357e826f)
(br 156
(pk 8 25 0x415f8baff214da6e2d58d179beb53fd77209787d374b41f2d79a6e7e5ed686e7feb9576513abf8d6fd9ca0a6ead0fa64116bb41a96abb4d629b89b935dc3ed1dda33b099fe683e2b0685add1a99d9e73164574e3c67868ecc963f5a99e6f2f7d5a8f68eb10ddacadd731a0d33385ab66b0fa3c1aabe90b52b8e9544b6aed667730b4abb1a0b4db94c5efad85a1f695ba3cc7ee417f99e6332f687f7d827d72d6de881a6689c2b38a0fe663a635338c7aca6d79b9c72cdbbc649397ce3c592f7d9e6ec118ec4e64af6a3)
(pk 8 23 0x2292724ef25f2d347e2af4df32da8c77f16b7fd631d124d6fda76b7447e60d7fcc33bcc667afc7f4169668b6735e937821fe9bb4ce6319a4271d0dd5a9ba4c23bb564a61fedc474375508e633393a9bb8eadbf1659e6693a53319557aabab4ce67c7496bb75810b5c374aa34bf11d6a6fb29f6bf6bae9669adc11c5e13bb77537366125547f2d58e3c53d60d515ba6e1fddaad0f81a1f2755759d2b108e9689427715e36471afcc7738f372d48459353399e8f29c1208bab2aacd19d6ac68c3c465fa6f2562d771c3f9fe1fc41d75725d32fd9e26cbab26726a0d6fd0496cf88f98a7ad8c598f613067a5aba4668699645ec78bc6e653236313b1f6a5331924bd1e5905dcdbe566f24c7fc9e533ddabf9cc4741298fe29ad96496bd4dd54bfeb49deed2cd3f))))
(br 139
(pk 7 27 0x38a6af612255930a974b21f72707348f699bac40d68eb1bffd3edf88f63f725ffc83af3e8fe7fb4af8bfccbf925b7699e12d3bd851fcdadef4ca661ea986ff2d95a3f8841b8d7599a8f5d24c45eea25b30cc76a537baa96a0fe82ba5961d21e07a3d5a5ab4716d4c42ef715463a49a9e173dee4da48fc9382ab8cdaf2876633411f)
(br 143
(pk 7 28 0xe61ff9f3f4d6a5aa366f73bc0312ddd19906b7fd03b391155efeca8f6b5f9ba53bfadc96a355a2affe92d1cba42412211f333d0e77a4dbb9414efce3c4b6851e9bdfbdc3c06f9a5ffd5ae3a3dad7faf053bbde999ee3a3abd5bbecf6382e53d1d26c23f47e903cd30e6f2feb444b64d8fdaf1f08f5d9cbd2ffd)
(pk 9 27 0x2f4e744ef5aadce6bfb5d6eb50d2fb34df17aae732bff0ac3e67b099cc5d1aa1dffba7ff1ccec23666b7160d301ff98ecce7a3aae2b5143df9df946191690f06725ac3650f715af68e6530cb308e2b0d97d6b45186bd6e7783f9ab56a976151bf16881c7f6bb4ad444cf2f96cb2471e73c8f5899cb216a0a6e11d277ff40fffe737f85acdd799cb2ed4111690fb79accc1b8d6d2baad71d37fad7823f4b677a9a30bbac0dd21b4dd955a6e88b9a30f8d2349cef0db2915af33b49bd3e11eb68e5b533587c13e83ffcdd2fe1a77b4751695697846ba6b33c993ea66a653749fa27d4651bfa0845bc932f6949e3c7c799180996623fa822fb51f1a6465d03e091ba3947355acad26e8132ccde22dabfcce032ae73fa3f8cf2e5a9aeae5ff995849b943c36939ec72d6fe7de2add9ad78ce8c3fb474155dfed26fc2378dece01b2b472d9f9af7d6eaae4fbfcd78fe7796a5673467dcd4b995af822f1692e66c62995773d8cefdd5ea1c5e92d26797c2d0f8351e6ff7))))
(br 68
(br 182
(pk 9 26 0x5b9ae886cbf1fcc66b250140d0181feff24bf01c72ccd5c4b59c822d73cdd1f834350e8ca36c73c1d5a99cb28dba62ee68a5e725863dbb187ed1c88b219fb0fea2871147cc5ef319294cf17b74a507b45b0feaaf768ec606daadaae7bb65f1cd8ddb5b39a5a31a30957f826bfbe46d80c4db38e61d01c5ef3ed07f592fe483fd5c51e65b2355ccf6e97c5e82922d18fdc5f5538a3f499cb69bdc16c9a5b568b4728b8ce67394bcb53275cfa8dfc72e994f9dd294ad55a7dd158e1376994f9ce6f84e49b572aa8ad5cf4394bdd04663e0685be477864a847f7daeee291d636692705da06f92ee5f33ce964d6f7daf6a34e796fb73e1d588ba704e4b7c0ffc576b36499e5ded45aaea37d8e3be4d34e7a506d2ad71b850b7cd390283f80eb174fe1287f0377d99c4af3a737773eb111c5ded5d28077937ccee7df6420c73b543a25715771feb40e9e5f168ee5aeec26bfc1a246db8a823ee08b63fab55483262fa903a4b42847f73b994d6d2691990a124d1fc070afb4e64a1958b9cba46ab906ea25634f8b271d3eed87f5dda46709241ff99cd183a524ea89f79aed870f)
(br 112
(pk 8 31 0x1feed8bc4e5d03a0ad1bc556b4b5b9f49c857f17bde98bf2b67ac42332f8b9d74638cfbbdc749c1746d886ead1109ccf31965ad6a2a775428225510f4dc03f8ababfa886e67c2f1d49558918942773ff604e5610b3843acde33087c94798be1389563f607f2dbbae08c3d48ee3afeed7373965f4cd89cedd88d8fcd8e2f06c6efb4ddbe49299085af70ff58549609d18cdf4ff10af99e07f906d81edf2cd9b9706edc6eebaf4be2249068dfccdd3267d62c3f6679bbda07d35b85447)
(br 105
(pk 8 23 0x347e2c155cbe1699d2efae5954baf707b9c2ae60ab993eb714c5575a4666772d2efb49a1df7fce737548473394eae16a4be8d4cf11198acbe3f898a6e22b51cb19cc0af2d3fcb318d4cf29415d03e4dba6e95ad4ad4996698cb9bae3ab4cf29498b5ee31fd08537ed2073193f6e27c565f12b984a9d33d11572aad50e1efae62390401eb29d5cbefa3f73f48ffa659bc6e39c7e66b630b5f456925f1ff5c17f9d259ca983febe7dee0742d4fad46b92f2d5fc1dc3ca6239f12b198e580e155fccac83f98cad71cd8e1e0e859e7cb5118e09e094a1c5f0fea6b15b81e6526aa2afb8b6e6550fe5931dfc0f155d573bf8ce9d1124c957407aaeaba4e5a1d24a5ee0d416933acce6ad275da63972ae633339fd1b)
(br 135
(pk 8 21 0x7cff93df875fe1a679cf8dc10ffa2e2d87f3516c3f98e2d53f047fdfd543531aaef707979db73fa49b847468ab04fc0e83dcd621546e72731783dba6eac80f1790b983a3f6726fafffce2c68523f88e355d04e366bfac56ee586ccb22383fb3c4b9307f353edbe0146e0dae82f1b08ecf97f510ada9589f46d80737c2381d590fe1b95b272b41a36152d9ae905bc31cfd1a3e55c6a27772d37416937e1a6ed7d)
(br 165
(pk 5 19 0x341aaa356e84ee75ec1274de9bafece5da0bb982763227179ed7)
(pk 9 26 0x1e71c6caa05f23772d8ab0e670f2cd446318e353e5b97e91578a150217151d523b9f0b4a52cc03964726fd6b9cbaa2118dfb03d176b8a5e40f637393afb18de78a792f468cd2ed72f99d7e2b49731fcbbff9ae2b58d9c456a1520f146b086b42387f92d6fc6b790d691fc831a5918cbbba0d58437980f39f829b9bf5ab15b975e4e76a076fc83cb29ff1fe6abf074b5521bb0977e22fdcde4c61e715f74559d05796e70b7cfae6eac81aa31a2c9479be3fe08a91b0c7050cea8be2e61fd9d3ab5338789dda3b8a5b27c7ef887f158bf0dd6492f2c87dccd6addd0a505a39663ff3a52d174b73ef8a1b552697d76726bdd291fd680de6c2368de3801a7c08f5bcdbc8268e1a4b51b6e5907fca463d607fd7a5271f9beae078a7587d57f716aad0d0ef0ff89369267378d23feb10e4d879753e33f31fb0aa831878bccf7696537150e4694956e1dcdf7ba4d44768fcde5537f9842b631cba1c564768a6ef7412c8bc5eb1a4ced52baa597ba6e3f4ba09575c6904470e61e551a97cab875ee238ac8b9a5155745d4fb9cc62f1fc2a8fe58877ff43bb5042715931b7318bd45371bbfd3))))))
(br 112
(pk 9 28 0xbd2faaefa77ff8e3f30b84712f9c1b9105a0eaae1f6720d68e77a8c96b9272e2f1bb7e5625ad50388a35c530d270ab5d375baf43c3f4115aff5bb4cf7b8d77fb9d7e1a93bdd2ebb87dcf1f905d573b9affea481d212fdbfc82afa6bafa33fccc16b7915948c35dd4173bdcbf0e81d168688eae01817971bdbe79c235ecbac6e35868060f0dae80fd65e6b77984cfc510364fadae1b37b08fd3e1f1589f5fd450392daf4dcef38e1e34e489bc3a38f7a7e6f97a4207f5737ef4bbba28f1cde13af79c226fd1c3f08877b40dc26b159651f3199cb0da8a5c2a61b8aca21e7b1984c2f248f8ac63ddbd02f7e11c01d4fc91fe70bcfc2b73b39678d61a8c150dddc24c6e0f09fb41d0a9ba8dfe27f39512fe4231a59c711daf05403f3f339f097a036f4bfaeb1b4addf4fecdb14e4968c69bbb7754423b0affe99)
(br 105
(pk 7 24 0xad6a5aeec1e3807d652b17bb3919ffd6c10958cdeec615c9906ae47bfeee6bed18c7f35f385a0af8ed799e52334785a322aacbfdb3a1fdeee70d1f8ab0e17fab2ee79adba22e725a87292afd1c70d803ebb5e6773c2d63197d4792d672925f1370ff27fcaab52491efad726e1e932627485648f1de47b4590fece61c2223f3)
(br 98
(pk 7 25 0x21822eb585fd55ba6ec6dd55d7a8f829f18c5a19bf4397ce7ff084ccff5518fdcbf55c663ef22e813d16b2d95562dd0e56e9ba7d7a5f5ff313e635906aba594dd7a5f35aae10f9254df4de0fd374c643de86a63522215979fe4faa8459e735f1bb7f257c8deb66dd438bef2328d31c77e9e41a870fc9c7f1cf948fe8d2cc537e63275ee67a3da5f584d773ec197)
(pk 9 31 0x2f27d2e5f6106fea4c7d5988423f3a3d0423b9e5b75557791092fa5a1d75b8c6a407f91b0e5d69178f44d22a15a1d72cdf5d51e59bc8fd8c23b0cf259a89866f7387c5e5b27cef8d1458fdc7bb1999133879821f2d9155208b20f5675cb3786cc319b8abfadd45048a496ca53a117346a2ebf0de87ad05c8ea7c297c4de550e94add4393baccf0f8bc66971599cbebf49731fc820d4dc2bfe07f1f326b2fe0d2b33954a3e42f63156ee2ffb798c6e3a4d7f627698d649259515f0cb3cdd0cd7ccf318fe1931954cf8f73c0a759a9cc3a0763d84367787d7555c66c65503c7f1276a6187dac3ff907dafdcf25e27f9e441383fc9ac5ae67178ac2b8f55c6646deb769c56b8252477c9a3c3b09544ffb845e446d915d6bb8a7952670446fda738c6b31e5ae123c0730a5a1c3c2b55c03965baed5887c9611ccf510799d1e637332a5022c7cc5e33338072cbcbb48f0ebdc23b59fe5))))))
(br 180
(br 68
(br 155
(pk 8 24 0x4dc95354f8d60d3336e2d697c0beb97fe716c6a3b8a40737c3193f4cbee719ab64ccf2d4470d4b66786c23df859d68947f2ea2252bf4c4cf37cda1fd170c74cce6f06bef58cf07db94d06150686daeb5192966d7eb73bdad5bda417384733c4abfaee7782691707a6ee59bf9a08b8fc10887b8ed62b7329ad869cdb50d8694fb4a62b352d4cced857a5489d1fce6de1d38e675d4baa7c63b53b603b966af33ddab72088e7de694d7c15c10856ffc6d31c991d17c471fc2554a76c119f90acb6fbcd19db35f1456e6ed693386dd808ecded9bddb9c45f41e5424677a78b4b99db3b784d9afb33afe9e2235a25398d99bb539a7c76dbc9f6d7b)
(br 179
(pk 8 30 0x363fc19b5fe251172b14c8c964ef31deec2a2cffc7b9bbddda8d08e1eeb4de4ebb60eadd7eedb511bea996c9d1eddbb6c61cec76afb46b29da1d3733d7f9a7308e8d41c1d26d0f3c4651ee4d08eed26d9afbccbc1b275b45af9d6cdb32928f61fc36561a26ecae3ab3a7798f1cd26d7712a342a1ad67611daefb0f3099d8cd5737df16684715f2c35069193664cdbfdda56bb93a2f7d17ccb426306fce0f36872bf258373739c2e2fde80fd7fb06e1c84cd8434c179335f96255be2d46edc63252d54cb677b960f7daf57e76ed5b9be4ea788726f11c2b1de58d821932a35c069f12aae16813749376f9de873b1dc988fe9af6f042b11c3f9bdcedb)
(br 176
(pk 8 19 0x11d27c8231aae152b4946bf1c54fc6aea3788cdfdb7b0848dae5fcdf8d76f30c8320d2bed9afc89545cde330743d95bdc1d7c49d42a373ca01f7f2663b70827bd7db074b6e62382a775bab49d520fed8f7fe32332f194ac36f8adb5dd25ce4e9bc9f075e49343f48ff47f43311f37956a09163e3c1490f8bc1e4eaae8d7fbc9bdcdcebf0852173f3ba94dce6341b7cff0e9c77bcd)
(pk 9 35 0x23dde66314dfbb656c14ce856ef26c1d12b84c0d3324d233215e97b8e37795954917f735bb968383a9baee938953e17f1d059519b34ee34cae6da158c9dbb6ca83ae6923e178a9eee6ab9da087edb0a5ccb33b198bc1abfaeef89de166ad2b129debb8c275ba39b4e6c6857399ef8bdbdc7b1fca4e866ded6f5ad7468c7655775b6569299bbf8ca6e36c749d4f9f7db3b20988bdccfcae5a4e33428d5edacabe2bb9056c03497332bb6a381a9d13fce8ed95b966af27efe1546178ac2bbf8542be2ab4ed59d32f2c9d49d3618c3f94bdc9d76823874b60fecf4286a5e534f92611edc4d80ba97b1ac12ffcf949345ccb9a15bf07eb023251bb3635c1216687f29cccabf71d3ed2edb18dbfe93e783e6d9e272d7e1f199def713e563dbb329c7e6ff79e78d9c5230b346f6d3f4159da4ebb5e96c6646b1e2d718e5be609d1a3f8ec0f2b0f96d052a6d3ef75ce4624dda920b7c075abc56bf21ca3bcd0937324d4bde50a86ee5bb41ead2d97e426736d93a6fb9d9a47adfefb0e1262f166988fe35c7ffb074230e1d4bf45f9948ce56966a0bb6ff7d6f))))
(br 156
(pk 8 25 0x1ec1390835ef75c7d7093697d0a8cddbd1eedc71c7f679ce6ed211eb915ba10a5735af35eb7bf23a7b8f7694cfb03e6e8c4acd6529fc5a4d755e47ebc463f9bc96bd3db188c122f6b25b194d6ddabd6f99a537b6bc3fb4bdc3545f660be3c264c4ebb4d75b99dee1c3d937cd12aaf1d6bdd569112af4984b55ea67b8f43c684bd64785d575b55c133793aed3d8f65e92f2125b8fa1e08565ef341a4c8782d63d8935f1e116bd9a8e94755d8c6709d2177d71d339b)
(br 120
(pk 7 26 0x43b5d5d2c8a5e91ca1f0b5f17d1ddfc638bedef66bc7995ac3e8d1130cef6b8cd6e9d3ee912df7af35e4eb19accbc8f6275db4890f794d68a856bcc6325e2ff2878248a3617fb81ef26d69198adee121b47a311c9)
(br 109
(pk 4 9 0xd9e08425e078fafdcc3523ff76a1ccf)
(br 102
(pk 8 24 0x275ae498cfae8d0abedd50f8bc34fb5aa0ac34662f0fb998ef63db3c7918eb547da27445a397dcb26ced943da4ec8a8d0aaddda9bbed06d9d0d5e97d9a6f121bfb4c9da0f5a93ad26f731799df5375baf4d75f0b80d769587c6187d3ae59570f339bc2224236a9baf608f6e724cd0adec7b835a8ce6bf1d18ca6f4c429c7820f72e4cdf5b8074c40ffb339f6e69d32eb91a6e92331e4784fb9da1f07a145692b509bf)
(br 90
(pk 9 27 0x823b4db297f6a92cd334a5351db78c66647af99e8509b7935ff3cf68d66a704fc8f866d6bc771435c772a9adcef5cd78d00e81cb54b4ddf6651d58c277922fccd2226f3bcdad6ed669d8900d82e7bcad48a14d7da29895ab97ae09d6b1e3bff49460a3b3aaed23372dd55dda13793abf8241fa921f7bb5b5dfee70e469dbba2573d0f1ab6ddaa1d521bd98728f22671a94a4613f99697d9caf4275ced39fbacdb5dcb5b67d1b35893eb799b673b433cadf75cd40945c8a6f00d77790fbaa0f81f3422bfb708fcddf8177df680f07745f28959a0136d7d5b61244fb095e8955747b74cd917575c6e3793a11fb4399c7d6f338dbb55a8d67c2fe46359b5694a461b08bb436e3e691a3919c94ed6d21c5646eb3bc2f31c0ee8bc0e350c70f03d3b944e9235d9a451ebf090f9bc2bd6d26bfd079aeceed428bc13c68e68ad776afd05676a21cd613a3910a6cf04a6de5285d25ae5b7cf184f9f6a37c9c8d66a2afc5fb3e67b74b7b)
(pk 7 19 0x3ec6a224b15c7937fa6d73c4deb6323e0cfa3eb7c15fa4bdf5e20dea6e83ff23c4e73f5cd6179587c0c417294277d20ebc27348d4792c8fb741bfdaebe03e9a6fda8533506f212cf1adc742bfe9a3ccdf3cd6c62169f6b5e093595b681fd53ec94620d8c8d8f6bc9692852fbff98441efaff4913a3e4b378cd7a67b5dee836b7387)))))))
(br 120
(br 91
(pk 8 25 0xf5903cd787551d9834ef0742c9508943c4927ecedfb9497e7bc3b2c9a28554c6ad7d87e2452a7c1d06d9506217b991f0a10fe109fd73bd0e9327175cdce4b74a8507f2adb988d2b9afede077778fd95952553137bb025ca551106a7c1d43b487cec421287a4eb6f595a1644a75a50e92b6dad663487bb652ff7dab4ecb32eade7beb2f155eed1da4edfe2964b0a1cdece5d57f0787c4e893b339585e556b4c44afb7f8ab9c966074acd7ee40eed84265c0efcad70a8bc64343ced856d8cf1de562bdce5222e587c4825bc7b738550ec21955e6970bd94cbd549439d53f2fb5d740d165db09bd6db9a1d9c47)
(pk 8 39 0x8710aceecd2248d4f9c575519432f154ec2208eb2d1c649b1283a67ad0953e4698bef2995de06b79a577d638a245fee05ba7fdc672eb0b6cb71fca11ca149dce1e65f265677d14bcbfc668cbf0bb09be48a48d9543bfd7f3efdf9ba332467ad14917c4666944ee633b092b3ef9e4a5fb469177f8a5bf19b099caa6311093b9739f674daeee5afc8c36b66d08bf9d7f2743b917612e9de8715a86322d2abc64b49af4cae746d92d26bd4699d7e321e0b88d1b632fb5f0c7196137aff5aff07401abfc191b754ad0a1c31c7f2691715b5e546dab496c8eff1983a977b7d34265834b82edd6b954d732ff7d0adb9069346d8775f83a32b705df58c4b44f3))
(br 90
(br 115
(pk 7 21 0x754896477f317af42d33b9efa65ed8e61f69df286387bb612fa2cd6a5e0d7e3991ff39e6f7d76738256f057a177fbb37a86d2ad73d2eb5650da2483bab39183a17bdad99a758127e9f05ea54bf3195fd30260b5ab5067610a929992b)
(br 123
(pk 7 19 0x11abf3eb39dbf756afe8319c34476a34cbbdd87fd0e1f19da3bddaf287b3e52c905de6d73dacb5bfa91cb356bb6f77f9790e9712f6db29df770da6e6d73c673f5fc56ecde19c8639437992ef2e66612a34b51f4dc66672376dee1b4937b0966e2bfdae6d55)
(pk 9 31 0xd62f95a0725bed0f94ecb20d684528cac57a6d5fb42120d292f4af3933c5281c2e852dffc7f955ae7705d546db420d33d180fffa0895f817922f00276a64ad12f89d958ec2b83ac46fd9275e5c0da35f93ecf02707adc1d1fdf856ba46a4a5d5a6f50ffc3f0b8ba8df6cf8d666146d0c84b3ea4d60f1f99c67890fdd9a65c6f4bffaa90a12ff13f8417b10fd852c07aa9b41d33c3d3021126bb3d0a2fa6877d2fc18593265ae75245e73a1e67199197c96854b94b5a1df57fce2a94310891b5bc1fce50ead27c8c13f5ac0daa26379c562e8279fecb2106984bfd543506442212fa97672d6f733bb66f4199e8573a487720a37ff911b066f0fab562d73b694bbe34cd1c8892976c0c412564d9043a2ca303e1c13f525ad1b653093b78df6fc0d3ab07c8cf68f2ed7f61069b5acfbfa46e7293787deed727f9e294a664be335f8b2e70d85abf1253ff16489bdf57f4bf3)))
(br 156
(pk 8 24 0xe5da122cbca32f837e726d99c8523fb56824cef22bd223522f5ee1fa6120eb7404d5ae7bf2fe2948fec242d0750f045dcd824a4880ed329614388bdd1a851675d628356beccfb7165a41d39990d9bc6df72ff6a50f5825eece192b5fb1834747ac5fee6f412ab36f6a653042719c652a830ad7e52c62d52b372fc6763e74b5156ba4e2ffcffd9dad2678919dbe29cd8bf1fd38d14fb8bfc6b9f5fa6e52f64683ffbca44cee411b92a1533d1abfb7089dbd6aa2e9946d07342df194c978fd7714b9b0fb2ab21afb6d08bc56e7438260d3755cc0d6305ef795a55a0d8556a936eeed250f)
(br 102
(pk 8 25 0xf72fc82e7cefeb38fcdff65506b96b5653efb9ba64e6df129f64eabd4cfa3e0fedb0dc2abf0e4ef4ba0ad4ed4c487683f51aed9541a593e89193b6fa3e657de637a48fd27095376d6a59cde28ec8d94de73137f16a5a898226c1d591679be9d81bda870cc93d959056ac2676517cc9545e2bcec2b93b5aee65e61f19c8d94ed3753293d9fe7f2fc0fd6b4d62b213b5d2733991117f4c26094c84bf4283524323eaa1551af867f57c8cfe7106fc36645480515e83b9f568e9feeff6231dfd94a6ca6fb09e632fd9959c56875abdc242a8db0cc6b59d91b74c1901df61bacadde734f74ba49dafcce29564270947ff68d3ecab7f7b0f)
(br 78
(pk 9 29 0x9e2ca01f3397ec8c96fa9e2e5f30fc48ad6a150d81573cbb96f6a4e85a2f68f268dc091bff96eaa761f8242db539aa8374e8deecf631e526dbb6732f2d4ad0e3602bed47e4d8dff9553173f3f83ac692698c5ff60ffb9ee3ffbc503a1f895a85436f7251ec24ecde2bd777d1ceb5124632e5b5ac59fdf6cbcce6fa3f0ac92fc2adae79f67b73fdcab7f0fdacc62777f88ad42a26c6c936dd94edcb1db2abb8559ff9e25971ec0be3714bde9c957e50eecac97fb9f0a99525469958c0db58bed0ad7cd1656232b639afb17f5c5f6794f543bc57943ba359a44757341abb8957f4d9d519166c5f62212d6a18cec8eff7dbd98c337abf3393dafd7d2e7deb9579842ec0dccd1f8d9a9c93a66dfc0be48d908436a2945c1be58923936f7def9da5e356a4e9abda3b7beede54134edcb014b5542bb8a14bba573e0da6caafb7bf144d8ee26cb20d9099f83995b73348dfbd70aa5abd8ca075b9279602a0e2500e593bd39ca65034bdcf92a5a8a8fddd99db36ce5b9f838460996ee33a6cb676e9e23b79464766caa1dad0777661f57664dbdd26f1483cbb5d57d30f)
(pk 9 28 0x39dfe82972a8a116db34bfcea65265aed194ce568737be9560985bff615155fecd73965af9b029c1b6fec3622554aa1dcb59bbd0aedba6a182e8325a153709dba22bd76a36dceafc36554db056fa9b73daca6197d3be2b08dcb50e8c6fb973fe1c82df8d3fc3b33e6f19a65229935cb4be9b92e0b99ccab9b18df77a715647213afb66bbd9b674adee5a8386ceda4835a24126d2ff9f2ce4e036ff1b85439e2e7f04a4aee6f1783aca6d3fcc31bcc6ffb26ce6aaf70728dfb7f2d4da5a95a1dae2f234bb3cd692ed43d897766c466782bfb299b31ab7b61993b580ebfc6f7a5d7473dd3666aeff626dad544ddf99a498384ff19f34d705957fce25e48cb59d98d5a557feb94d2732ad734aa9b9dbb634b524d3246285272ab3c5d6d4ce2992ff3b2a87ec47de5870f)))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3.result
