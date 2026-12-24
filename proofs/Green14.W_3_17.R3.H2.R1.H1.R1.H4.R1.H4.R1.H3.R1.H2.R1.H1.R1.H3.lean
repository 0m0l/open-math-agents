import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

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

private def cellTable : Nat := 0x4001d6001b700113800051f07be00013000003daf61ee7ae002190000b3d2f41ea79e0000d000053caf2400458f1bc4799e18008740003cefbbd0000d800021dc76ceebb4781d9800061d875e001da759d5800111d474cf8ba47c9d18005f9d073e0016c739cd80034c001d0e5b94731c98001a400360e3b8d000c638ae240030ce1b85000ae8006d4000d8dfb7d0007737ade1c06ece0b74721b980064400178dbb6d0008d800649b46ccdab65000438008940000a000070011535ad61ae6acd7b5500012352d4400050d3b4d001088007e9a468cd2b45000f1342d04000b8cfb3c6c19d8002519c66e0017a66999362cc40033a001a5000df32aca19664e0009c6499180058c00306001c90001c80082c003e4c5b14631898000f18861e002090010030ac24003d60002100111800869805fe00217000072fabe17e5ecc0af460979306bc4000b4bbaec6197531aba18e5ccc7ae46417132eb81b85be0010f000582dab64003560019e5a9692d6b440018a0006f000e12cab24001b8b1ac4599612ceb04001260007b000c22baae15e56e0009b000ec80014c0039600011000012aaaa400450a9aa50001f2a2a815653caba9c5614d8001d94c52caca94569498002cc0029ca3a8d0005f28aa214850cafa85000ac8002a1404fe00179000c527a9e13e4ee000c300026800121384de000650003826a9a1364ce000904c931272984002e2000c84b92d25e9613a4aca0a545b92980069c000c60001d001108008492448e0003a4892124a9012647e001e04791d80017c0008c8da350009d2328c11c45c93a2d0009b22a8a4002d6001a9000e68001c91043c88a1c4490d226864001e2000f8429098005340029083a0c421052168240027a001f10001b20280400406000263f8fd800830fc3ee001ff000191f27c0fa3dc7f9ed000e31ea7a1023ce001183c8f1800288f03be001563b8ed80059c00284759d5000e88007f4003ee00050398e51ce724003d0719c43a0e1800660e037e00098378dd1d26e0ec36c819b5000b48006f4002c86b9ac360d58002d8d434e0008f000971a26840031e000da338cd19e660d232e0016f000e7800794003ce00205000f718a620c630c63984320c180077c000620002f0001580083c000445d9742f0b917a5c0be2dc5f96d000dd800758b42cc5a964300b1192584001c2001102b8ad15e564002a6000d5000c4152540aa29c5594c328a51b25212828e000c7000a58005d0a027c5093d000e08001e09c26e000b42689980066c0023c4b92d0005012a4a09824c4e925000418001609023e000670002180013c0042a00206228891164408c21e001ec2188511a4208e20e000c0208818005cc001583f8fc2007d80038c0028e000970003f0f23c07a1dc3d8ec1f0751223a40015e000cd0008b0e23840032a001ae1b86d0de360721ae00057000ee8004486819c348cd000300ca32400108318c5000990c2304003002f8bc1a85d8005f40027e001a0168598002985815c2d8ad000b08003985414c2a8a4170510e6284001ca000d10004f09a2604e12e000bb000258001004811e0002c118458001504410e0006a108418003e8400fc2487d000af07a1e04a0ee00197000910721c4001941b86d000bb8002ac00118198640d03106a1803a0be000d90007b8002282c0ac168550005c8003382809c1484d000d98007d40006811845000fc0421040038a000740781d03e0e02406e000a4068198003cc00102000880581502e0a01804e001a3000e98007501003c0881d0003e01a0640035a001b8028098005680801c0580c0480504a0202e00c2780428801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x420040500000000000000000000000000000000, 0x41159400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x4020040500000000000000000000000000000000, 0x41559400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x402020040500000000000000000000000000000000, 0x45559400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x400020060500000000000000000000000000000000, 0x47559400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x400020040500200000000000000000000000000000, 0x47559420a00000000000000000000000000000000) ∧
    ClosedState 279 (0x400020040500010000000000000000000000000000, 0x47559420a00200000000000000000000000000000) :=
⟨(br 137
(br 151
(br 177
(pk 9 30 0x33185e1aef4fa732e16f615411de23d785b7749a8fff4486e6d791f82253e5c5a3f2deae53d194e6251fd6ba175dc292c65f0633ddd877b8bda4c376b00b17fff6465c2a25d73586e5f6c9dea3b90286bc2c71170a8c913faeaed5c9f7796cf5e33969124e3f69cd29cbff947ac4e932ee9a350632f82c9b9cf6526ebfe3d62749aee9a9affe7f19e13ece5c3569995b3626c2f539e9b870290c8a4597279dfff815b40a220d029f83b3fffad461bbcb65722f08b5a6a4beebb3375524da6a027138ae45acb2da19eb29fd361c455df4e59ebae093c5a9b8a53b29f9c46ea326b89ffc9967b3d62efd5d618237f8b2d0f1551aef0e3c91510ba9dacb0763108994dfd89de58fd440e1aaddfb930fcca152633cd359d687188f5bf6a452af88ed730ae04f4c07a4ca56633ac77c386e41048372d29dfc871da9b0dfe27e0ed712950e3d62a930bb4d7aa4f169fd363f8a1ed7e58ee378ce1eb04d640957fd9eceb00baf97ff08ba9c6dd573a9fa4cef0bd49ac0ba64f510dc16da97)
(br 183
(pk 8 28 0xbf4e2efdffcda21f10b20beb1156862faca45e0b2e88824946f17c1297d16b9add76bfa1c6fa32188d0bffc72b651bee385f863718f0fc9ffbaf0dde44aa322d8ff71c7cbee77dc8b6fafbdd9c4ef012ecfcd33ee1e8df15a729c0cfe459407863fa7de30d267d3d612f4a489cac8fd16683d7dcad22d9d9aa34774e6f8b7e96edd3eeb64d4f26817c7a4a7ca7d6d1f5ddf92ed431a5f8650c34371f94af7a1c74ce8f53406434dd956794ebe7d3ee75124dd0d59e2f5681cb63f7dd4942ffcef4d7589ca57bcfb14a70143e59357feb92fbdf175eb658b48b77089d731bcf7294cea2f78d71eb2a1cdae0adde43703ae47ebbea7fe3d6e93ff7b2857d255a011f99)
(br 189
(pk 8 38 0x2913714fc1607510dc8edde5153f47bb98748a87ca5cc5c3f9232e2f117c3acb74d099c8a75f91142b6915967a1eedd164cfa029729d7425d3ff720aa5d15fc006e457e94fecebdd8eb02d3d69f49c6c6ccbe64ffc01b905e5c0156a9cbe8a7b27a8c0e8786e77b895aaca6af20b5da88e418d271c45748e49e6d63b2ae43751bc874a52ed62f929961d6da2a36bf8f40ae314fb76a5c3dbb3c990f6887e5d6e948ff5ae7912e402fffeb0fc23e4a76405291e9fff8573654943bc90336e25f3f9ec374d57603fb9158e8b)
(pk 9 29 0x55dd2e0b12a497cde2a77a1e522fc3a35cf5689cf62fab402e782bf916058a1bf4e53f10dde4eb03a882d0f12c31963ddb96d441637a5dcf13a9ca77d0b2916b2ecdd6eef29df5d665e4c528225c294e730c4394dba9d4a65a9fde25c0786640abb8a913de2be48732fde3706e0bc3111394a75a34551df129c2a0a97437f22c1708efbbc3a703328be026351711cd3c32952473d7cb6e2390522e344628ef0dc7accd6ecb65d36034d6522dcf29e180ffe21c2916a7bb14e073486eeb895e4df868743cfebbc7067ff31c2e1a725157130b5421514dcd1b56ca28201a6e36dc916369683b0e7ff3ff0afd2f88e86ab4da5b0b450ab8adc5ac4079372f90dffe1e7d7fe9e3fcdad60e828dca73586eb98addc3750b079e03867f9ecfe87a494a32e97febbf27ffef2943fdc323bc9e878c89d94fe6d16adc1ca9713fffe7d6fc31dec77f90d8e770a7ff410dd71748c948b50e8b34943d85c5afb0ee5e46f0dd255a2201d9))))
(br 135
(br 166
(pk 8 25 0x19599e86c062489f3a1a873f9952e7ff962efffdfb1f1d785ff71e5392f0c6bbd4512e5e2504dec868936917d0a9fb1ed3b4cb752665565278ce76529769217af7f66fa3c7a2b0ef7806c216db5ee25cb42121998d83a7d7eff3976a72dc50a3aaffceefd478a59c8feb8aa5e29bd225445a579523f9ec79a299f0a84bddc9ec709b742b1ebf39d4e670a2fcbc9217d3aee7faa8aafe5df483a2ad3d68541db774b9ed5b897d339c472cbbbede945774fc51fb660a25fff8f5227efc7dd18098d46cbd26aaf3cd37b44455cb8555b3e36895449e1ba727c743ec2d55d8eca1b6192845aa36c547a8c26bf4f852ecdafb96085734ed3e8a74737688248ac24569a7c9fcb7d7ce1b32efac7a54d377d345a0f53e09112a3a7ed1e2f0556a7d9d4f9)
(br 101
(pk 9 31 0x19d29cfe0a0a3a31bfc9bd7bcff02d6a1e1311daafeccef040b729aa1c921326853be3c934423ff97c69c91c89493f493c430bfad9ffdb9ffb32e56e6d3ed3854b9340ab703a5c6e11605a71b3d048b43b4066d2dbdefec7dc6208743d538350336bdf1d9364d7aa0df3bbc7d1bc0a8c3d156f86e098f7fe85b71fdc625e6c785b44b9add8122cff5b760823bc569ca744a2c0e18db8769e5356fa776e23fde96dff8da1e15056efcb8bff24bf8de9aa8f8cbb35c1e85374f75b81d24daa37122dffc394edf3fdef5686fcf01576694b80dc65f26b1e7f84def63ee7cb17605f956af46cdab76586e05aed2e65bfc9b817fea22ef9ead2faf4daa2cb25e9c3df7a8d3c7792e664f753f86e0a3ecf79ce2a7ae7ab1ac15bb2d9753cf8556e5b3f8d756b2d60b2e45b9e7f80d4e7177b95f5820b8aef8dff82a769a9efcf39f1e4f56a8d459617e9d5a0a3df9f3e08fe7f9085f5a09eee25702637feac69aa25a6d07a97ca7d7ce1bc5)
(pk 7 34 0x33b98f7fed33fd76f3c5ffb1c773fd0d5ff12bea4bcbf93d44865aca1bab4bf3fc45e544a3c4ca9e28ef6f90f8d963f610c79bca70da162a89153dd42df2cae8e47cef74b8c821b9ec65355fbff3d0bb228f19ecbb4c0ea20b2784c371bc5ebf6d0da6bce1f4678dee95dc4a453d6d0a9716c77b6ba5f5acaa25cf6bb9f12f46051f6bd4d)))
(br 155
(br 116
(pk 8 24 0xe30da1d8e65bb359c734ff7bcdf5394e199f36bdeca970195a9f4565d1240a1a9abb36b1dcf9b03626727ff260d8e8bfb227fff7d36978264d6fb9f1e3fe19c6f4f2499f4d5c6bb439f634b9f13893f4e71c3a5c9f5d8187a8718e5e717c6ffc26bb96ae6095e8d98e6111dc6bb8deda569c52f1e440163eb3e067fa6c62391bcd62f1f62e6827fddb0ec7eaf0a31b8201ec675224ff119e9336bf77a1f69a87a43dea5c4fb29166fa777a614d45a1f6f792ebb5d2ec6c7fc319235978a10e03568e7e9e8df92f08476d4522d770fb7ed26325e2eaf57719efd84d9745430dc785)
(pk 8 34 0x1753e4bb6a9dd27dffd6e6f9f4bc285d8e053caed2e4437dff11b14b4230d12e163ff9f63b580cf2fffeb2d84ffb4629e7ca72f22d9734643ece78d9f4ee86bd3e82f7599606569b48e8a6e8937a4bb1c8f9df4f8da5f4ef2354a84225c6d3b0a86926d6331ac91085124f63cd510bc1cf20b46330b2350d462e18ad99687032559978030b3e0dd6847caf4865bff866447feccb9de86de4282cbd052b2e7875ff8242f346dc729c1cb7d66c32793afffa6b1c62b70dcd937f5d4f25a6d0df64269125d98db3e0d8bb02031ea18c9f5f90a7ebb6855ec78e26d4b1905358f26e77c5a3d46a9c4a6fb1c721a87daff8ee32869b130db1efa1abcb1cff168eecb436c8bd263d5eaf8b6fa152da9c885c3718a1c06bde3))
(br 115
(br 163
(pk 8 21 0x2e4da4b948a5f618a59cb054a45877bcffd6c8a7e9b1f48a6a87761fe506fbb459f514be04315b4dd4ec9b6738ffeb7fa35e778a888c86e6d7bc9745376847d3d4525d7622a44386f8aeb3daf7d07a76bb1e9ba3bbffca3eaf8e7a2cb84efa1aea82754da7e3adc47e1ac39f12100f7164f5d27d76cb1dc54274f2922c9bcad8c729325c64d375aa8cb973a19f29337ca75462408cf3625287886782c7c67b9bd)
(br 167
(br 176
(pk 7 26 0x146f2174763f36984bdc43f23bea85f1e33a65e5772f9853511ec12e86c9f2a4fb89b536e727f529d3fff83f9f2e9b74c5f7425c9e8d705f1d9b4dc241703cf68aa853e20fbe1094ea43b57aa1b778eb715091eda370823ffa269fdf8a975a6ffc5d8f2d176a9cceb6a1a4ad75094cf94ea1ffd6094e65b6ad77fe35d421dabd5291fbea86d3e5e4f97c9fbfd3ac67f)
(pk 9 27 0xb76d189986e7f20b3ad8c9e5e9abc957bb972f0955494255a61bc027fe15d773a66af23bacc7ce9d8f6bc6c1daee52bde92b9bc9bcb2ee963527a1bf3a0de009e86d5649ce40bf83791bb0f46f3fb2d42bb2bfb1765eff3ba4b19fb029a9d57d526a02ea52bcb3a7fba596be9f09ba10ebcbac9b551d71e5d1d7d46f9373e8fa72fdfe29e3eec3d90852cda9c527afd8aaecabf4529b50a3d3b10946bf539851e43f53688e7f94a16504aee93494fa3cbf001ca7ff45a7f63eff194df3bdd7fec814f9fc7fddca12d32c95ccae96388aeeb05c12952576c6ea2f4dd1e4f1949a9cf4fb977a7d19dfcd8ce7a7d779369eca4dcfa3e9cbf2a1eb7477e98423ed1f397f7a278ad08a61a3b8ce5a538d86e0dc36a75db29ba1d2df503742ba4f827fe9d9d468f9b0ea9e8c79c52a311478e9f71d94411ff3e2d5d26cbd22c2168f46cfca15e97bd576bf2aa3f8cd21a2f9d61bb28052111cb6e2a13d463169fc771d63bcd93636e75dc3))
(pk 9 34 0x1ce4d3f24cf0f3c7f4e752d0ddeae57663cd81b713f34f2df97be4bf34ef5ce5d978bbd5b427d0b2916fd8a8bca1539ea3d7fff94e4d9fbca6a90aa8ca3dbd479778b27742ffc3f4da938b8f78422685e19ac22f2857e023da70fd543f79cc62aa7d736d29c899bb91b57ce79966cc8a7299bfda6a29ef406c98bebdffcba53bfc7726e3e18ff177223bc37ecba37a68bca7932f954e7cfbf972293892a5eb3fac1a717bf6379fe1efb6dcfd2aa3d35c7c63ff4a5fb27f2fbc5f8ded34d47a1a7e6dd65e875cd9367f3e8f49a18f4aa9a97c9c5217af47a87365d5096893a72aa1afd97237a9cee1dd7ca701094886a1e992f6d724d494eff0f63d358710f361edfa7eec49199b0beedc5265d4d4abce1dca8a71f9785e9a771f796190a33ba8f084cdf94b1c3b3412bb9ee0e6fcfc6223946315dfd09db4a715cb3617d0a4217176c73be36aa8acde991f123adbffe4597c6dfac36cc06c3079d4e6576b4d351f94dfaee379cebba9d8e9f7f8337e449bffc22bec33e49f8f0b8792f9b7d65f6bba48df2673a2c33c04ffd7c7a4d9b50d1dd8f88ee25d4d46f5dcbe3d7d6fa8f2a0463f2c630ccea4c7a1b50bff2fb9fac5)))
(br 196
(pk 0 0 0x0)
(br 163
(br 165
(pk 5 16 0x1f955d5ffa4cef7045a251897f720b2e96de422daa1)
(br 153
(pk 6 24 0x4d8fefc4a3d529375c3a77b8b3a5d3ac5a1b27fab02b5c123926c353bdc52635c5a1b1c6a46f4bab5960919ffcbb659fe9f657bd37e4da5b)
(br 183
(pk 8 23 0x3e8daf92e0d9ec31bca57bd15d4b6b5e857605a2f910e85763734ce342eadab91de7dffc3771049fe253ac5a0709df827fc4e2b2d42ad604ba2ebdd0d94973f2492e17870fdd4af22dcf3fc2608b3fe7b8b27b2e251eb0e87dadd44633e5d369d65b70572722d877c87ff38dda8a244b9c643d4bbfa292086cfca1074fe7cea4fffeba25c87c4b63f6d2ed46fc6bb9222fcfcbf1f9021b8c5725b2ec51eb1f6295148ea4c535a170fba3)
(pk 8 35 0x15aca8a5644ecb8759db4237b3a310dc7fdffd755ae093dc722f86e8a13208c44aebb8bdf751bc20adcaa2a4d9752b5ca12b2276596ffe7d6b3e9eeccffd757225d7eb629a32293e4b8dfff9fead44b82b95f91197ff2857d0db192e3bbc916cae1a9421a8359f2f9fed3755cbcb3a5b3d00ddc674b67a7f9372f8c173cef85cbaa11dc210399fde291ffcf8b9271925cb745fb569fca842672040ee08ef8dcd8719f12e6f3dfe86e7d665bbb21b3ab5c127b8e4213381dc125d72665b2e86e176d0a5d75111cd63bcfb892ee2cb5e3047ac648149ab439098d85a6b8a7dea112e9fffc9f25cda3ba4f28241efd9b0e574fc5fa92ffca85d6114fc7fa25497c5fe33e18628b58fbf6973ff315c88bbb28ca824daa187))))
(br 99
(pk 9 27 0x65b35de6a1e9f7fe92eb85f3ac37493d86ce8f597277c521f9229a3af68cff10e52b9c9d7775bbea81a312fb30c5349b3fa136a9286243dbb110bf660de2445f54df92a13bc8129cbe9f867be86ffc4e23ff863043aca4f4944889b5434ebbc08a41ed0a293f0f11cda754d6892aafd9672bb797111ea1f97749bf51a6b29fc0eebca73fd093ccc822d4de387ef701c077be650b513fa6c77b30ef772ed74c7eb356e75284d53de24d2d38dff913dc9b33712b37227aee8ca24d53e473a77346e348d23d414493ec373dc0ee21ee59595b88b1efc509de9fe2da52a27f88bdeca6b435833ee29aa85678f45fbd563e35de49f1ba6cda2d719fe29538cc75b8886b4250ffe44f9003cfc9e17334e4c72f499b26dee1ddd2cebf6bb860f54a1d127bb1d7266fdb8afd7cbf550f58e923fbd0f5c51b)
(pk 8 19 0x1e853e6495e89338bc67e7fbc2690f4c9d3763963f532e84524a24d471bc0d0aeb73365a896c7eda0f61a1e438f45333dccab632459247bbc3d1b8687e6b508def78b455261b3b942458f2f194fd4287204ba50f10933d52869b41a71bac9a377a75368e4eab6c70fd9a489542b951cd936197d51f267efd9146c9fe30fc6e04b69dea3bf0a50c20a9fd96ca2df3d0ff28b4ea9744a1bd7a068be84fd8ff2c3f5792542878fcaf19e861ee58b73d169de3ffdf193ea16591f947bd1bc8a4cb079f8b4ff14073dc7e45cb0e337433d452299c371e150f69c94878acf81b3d925df2e6fff))))))))
(br 117
(br 151
(br 167
(br 171
(pk 8 22 0x65bf67163d2a5bd6349562d773d8053558232dd671eea941b8a94a353df1d8d71027f231ff1f0eb00aee67c71a7e8a87b1e0074cc58ef51884cb95c83c3537c5afca7786f3475e591e6932e69ff88cddd9b3151975ef0393c385346b96eef01cb4372e6fe27e57e08caeb20445ef3f86ecaee97177597430e16b7f8201b99a444e2eeefb0e6535d42378bd25e51e77d1da886e7e38b3f2bd3857aa9ab28bcef1ea3c9e0b1ae43e3e30b3a3b03ed87a295be77a6a9a1b8d7748a9381e8d4f73acc7fc814a6dcd28fca0916dfd4669f120fbb8b4a33f8dce358c0ec3771cb3c8245a77cbebb9fc5)
(br 165
(pk 6 12 0x38846fe8f3d80535274e3d62ee5527786e53b2853ecd16a8dc4fe308174c4e9a13c9712387)
(br 177
(pk 9 27 0xdf2b19be9a5f658b4a86e8ed8f9fb7f3bc6b855ec523bdbe31cb48a4ed2f881603c093da52b3da69ac7bb97d94ac0e578ec2d6a90c5428c07a08072a9e31f2b97c9e0a60a8c47ccaf1df10f5fe9c9b6570ed1eb3de528b8ba89cbeca2d3f1fc1a907e532e6b1c4e860b4e5f0486e463d8b5366f8ef9a523f1488b1fca652308d36541bf10318b69cb77f870effd97dc47a5393a6ac5269638b2bb2e3e4094a673bc7a21e7a4f4d4a52e125826760b477b6499346e26edb524f698cdd48d646171108fec4b1096efd96edaf13777998f6f2995ded1eb4dc4ebfe6ea4dfb458cbac7058c6e9193d96d3bb8dda30fcea171b9aa4728b28a52c374d5196ef54667785144f65f8ec0dd463b67c42925a6e50c1a72fb016eecaed33ad4e5b6592c9e933d1d5232f9ed4394ac2117be41309683d6cdfb5ff7047758829022e1272f85e96499c5e63ca30afb9b14a8ed963ae1d6e5f657ad3521c6ea71ae12656593d7aa095d34af5632f970825c45abbacf1ed78d46ba9ca92117d2ca5348296c7a75a6bfc5)
(br 189
(pk 8 24 0xc90fa7389b61bd09c7ae5ddaca50f1353d657ca4ecfe1c2719f6c0b942171102f60b13cca8bbc5f4919a895e1735f11addefa5dd4e938793d42b129c9ba10a41e5a1382b8a8df46e0f676d58a539bc8aa77f0935f43e2ac49ee9496da590f3af2c875cd3b43df5c07a4a8bcbde35d58b56304f946ba845b14fecb21f4e37955f4d46b888c9149d2c60c60146ae641f25f4c2e9229eb2c5a2ac09f5fcf79bc878de7fa7388523)
(br 62
(pk 6 21 0x1b747288c9e1bbba77c5423b9ba4a5192e79649bf8a3144211758a53f852dd9c8a75968ef05295b8aa0f16bba8b0e19dde0b4e5dd96272fb6c140aeb17ca61def4d9b)
(pk 9 33 0x4380fb6a28ecf61ee9e18c9954628ef9ae2d1eda68accfa13c93dcd26bf96e8aa7437d0088cf3a65dc9eff8a5356ef2639485a0e29b723e27e5354a96f15b635e2300f3b538d7659bee97791432fe6f8d7f11636e39258dc2c3de5567a3b756537a3435705d252ef5997260d61e43659eb1929c0487c51ed871182a6f270de9643258e709a5c12942ec73026f9dea2b9a6a8ee1ef24e18aeae249a591dbdaf790f3243cb12def7f74af90c6f77ad2c65f5eaa0f792926ecb2de3496e09be65f48c94e9bc4e2037fcbe271bd262078b74c9f6b1a711dd24dc7acb7e09d1c6a4d6289b40a3bbd526ddf077f472078d791f86e08aceca70126dd61535ca732be053b3be8a9e476f68cd1a9a960ccdfbceea19ba9d805f4ef88edb6f915c54a111aeb3c35259374eca57bd172c74777918561c35d6e9d88d1ddceee627049d8a96c9b9eee9704ff36a2f799ba8d59a5382bd8149db643ca5b82b6d4af23f9196e9e01362cff14865b887ddd26c7118e4817ec2e9a92e9e24b6d9ee6a99e3b3dab9bbc3ff1057d79339de6bc33d3833812a7f37def35c8a4eedc6e1b60f6e565f4a5a69b6577bdc461ee87fcdf4d01d3b35e1f37))))))
(br 97
(br 202
(pk 8 28 0x13b3d5f1eb114d06322c9190bf15defac8bef37c3bca52dc78c8a3245e337d94eb7f1ae4947d39cf8721eca3d01c314e8667a4fad1e0205fd1f40714eb295ef53a1dd7ae0f54fcf37dc6f60187a271823b9befbddd42b3cf6ca1ed38eb5f19e015ae6652bde87748507fe36c88a1ea734f2a5a69be171aee94382be8f48ce7805441640a4c6b9fceb12c8c7aa72f17c7749a8c72c0ae66fbebbaa2fad4ee31eb0d5d266f7a1d245e54188efe55cc377d3be1cb844e40a89c43bf9525c68f2fb59e2fa4fd6093e8dcfc1440e578a713d3defe1f8822d87672e671fac5e875b9514454122d40b9e493f0dcdf3f99d078593c26f4c7633d8fb8c6ba1c8717b1f41e5f13b8dd20be785a1b9fb4c1a950bdbe15fac8f2fbf81ab)
(br 216
(pk 8 23 0x2734cac57c7465df288c93ef018a79b5f64923bc916138ef24a7b2ab43c8b3d92c22feb5386e77f1c51d68705748eee3b994f0c7bddd4d8197cf69287af6e68774938cb8ca522c96a7453d10fc45e928640b2e8a7d68a87c6450b5dce79e904779be922f0bccd389e566fa8c5715d605937c7c9511d9eb9eef5ae60c67b018253633d2666f7a48bdd2fad0f3b3c86e86879756ee31e97a56e2dc143d25c68c606019183775074ec6fb8dd287b2e5df78ae1c5b9ed38cff583d92961949219ea2c5ef518bcbeb151e9599d7c9b2f174f7705f5a31b8dc5364ddbc57f)
(br 209
(pk 9 28 0x37923d80465cf459b37c8b0aba85f36326f97feb1be3d4d9376050f6db291652dcce28a147b864d9f88745b02779becab72f8f462c3d87c6151f5955b8c46782a29be3f43192fba55f845f17f8c5f4e17e1ced7a0d57afb5d5a686878a90c8a14f427fd7c60fa688c66bd1821743444f66f97c6525362ae3564e751780ca4ef07c77110ae1949ae63bb2f1a9cdf6574db02e95ea1a58cc8b180465582ba4df2f916ca74a4a68ad38ac16318acbc5714bd4b1cf9a06a1a0143d4ec0ba4df26eca2b872622c0e93155385b0f8dfc25937f70d4e22e0fd82271533749bb99b99e869178ca743992ff9592328910ce4cd12dde4d9371ea9cef0635ff0115fb8cc9c1f00888fd51ceb5b9f7a21592529260f889be2f1a89235cdc8b0e7dfed05c461a009fe5eb0f4318eb32455f5627dbeb651e8ae6c8b194ec62494bdb02e69fdc7abbbbecc2ad8126ee366e32221b5f0d5aeca4d1bee186b8a8b9f3c06b3c8b2fb2a762b0ec09733d138570e64e34e92f673d4ed33582c609d6bfe233fa6c7a935ae01bd2dda62d34dbe5d08429414dbeb37d3b33f90dc69dbf121d396e4e21b3b89113dde6999c8b0bed858f)
(pk 9 29 0x5615cacba31a6c62dc4329b2726e9da1e4b1be2a879f5edc791fc67b09d366f86bae67b5821aa3b37dcf43cf4970ce323feb4591e32273f97803facfb3287c149edb294650cf635ef4facfc52a3c8f7f0ac35e9ec8b7584b927f0b0847e6e93749295c43ffac5b8350da21bec4bd9153bcd9db3d833cab65961936a20dd162ae7c3c03430b1efa139e87b7739e644907d773bd2dd4e4922fbf20a8f151cb885ca36e15525bd186e73dfd58cdf5903c71411af85c355dc18c1da4c8a8f274d0523d770ba683ee31143c67a58c8fbfe39499fe1beba48f07df5773fc921bd804922307cbe757f00902ebbe9ec3d169590a23c27885f7f1ecd81f93bd3e93d952647c921bd91e7be791e02e977845771e9ec8f86757f0c10a4dd132432f8b5c643e79de6f8f71e66ea230545492b4e0ed7bdcf657d3fae6458d9567b695097b345f73ccba49b91f0f6d8aeee712f63cf63287ba5cf5dd149c92024d9e8aca91597fac8fe387))))
(br 90
(br 188
(pk 8 32 0xa8882c2e4580d9545630cd2fb86a00e3d7cd30a0ed4963d4076643299a038a9fd44cdd4de03e745f60d79f0f0a61bd24d3b90d95c9c07269575323bcbf26152308fe89ac7c901f867e4788e8d0e1879ea273d03d460391be8e7bfa8cefbec30d1eddf42882ef1de05a328e37c14fe4e39eff6d79cf048c13593d44e7f5a149de8e7c3653facf23d7dd46415269277ce32b9632d2cbc5dff651a591f04be9df146c96e14ac5ddc16159a55d8544cc2eea3f51c7b8c5ef621f2462bb5450d7ed679631eeb8e46f1dd46facb5dd3533053d8bc044760c61f3c2eef26dea8add815197a8f7f00f1)
(br 165
(pk 6 23 0xa4df65169630c125f25f05c6d95da0ecdd1eb519d3345f75bebf9de3f97cebe201c90b689c19309c8c5647)
(br 195
(pk 8 30 0x144fe8f7485c6789f5ddc7f936d93dd71685bd37d62d32e1d8bd2446676da8b8b52b9b02779be36feb23d4951ff28d71456fde43fa4326a9640bba77c475b8b45e11d1ba581716b98d737def3f0ac5c513c5c4e35d8165e38d0ab280c291afbaee1aa3b1ae3f4e13be92f78c88c1c7d6eb957b12dd665c5e6943d42b0435295b9ed970e7ed0ecb1ae7b6da4833dfdc17bdb6548fface091a18fe4e13bacd91a4db86a44ea1478b61403e27177833f5d1883edc4efadfcbbbae2ab)
(pk 9 30 0x3ac4151775c4cec35d235ba4f7a6272aab8f62e398666ea22c3333bf2615879164915de38d2d942e35dd24665037bc779fc8b6537d6e64920d5bf0e3beca521254a1e9714fee9152f28487221441e45c9439fd6e0213f9efadd54535ef6570de438f5eaab19fd26545afb123ee6458c57ba21b3bf5905609f59ae2f498c938a2518a4f2a8b18fe6f856d89edc47c5458c04e7a288def0573a4e4f1939f0fc622a1a4cdfe2d457351ddc458ecf4e11aea2b99fc4e5b3ae48fe87e909cfd58234b2ee01903f7195cd99de6fa593c2e1f5998a46c0f191f9645ca26ee23911cfea3010818fb77488ab6a349b2a1ec45bf79d7e8066b91429f40645a4c8174bde2d5ba3b1aecb513f9790e6f1def62a3eb3bcff1e6523c07f595749977323ca6c42a6f0ab7df4efc31161e454b509430e4f7842bef1bd07a1c690e2063c7eca712a23042a22079e3f4943b29447e8235c408fc24cb6e2d28bfc5328efe3730fe07624f02c19f94fe2aa3718a5ba7ae6b6ace373d15d735))))
(br 184
(pk 0 0 0x0)
(br 200
(pk 3 4 0x55d36522a7b)
(br 76
(br 188
(pk 9 29 0x47a49639f69b521aba47ea3659c7c4f65894b9e9bb137c7b9a54b19a9fdd21ab2c65deda635935d76a430d23d6cb16903be2a23f51c321ae338d3cf65e36619187a868f494d991f771868a9b17a49c85ee326d96297c356749b694d389922c989adff74a4d4435674be7f22c64467aeb9ec5598871e9090e8ba5247232a7bbc4e9a9b3d8c87c02aa5ed072d91e7ea38671fdc2332bb4f6b707209867f71f13317cbd245c5195138ef23651dc5c2fe65c543c3d3bcc8bca33bc6f1dc4e579d5179ec66dd98d247ff4a3719a4af1c96c7e908298f191ea5d138bbc9bb10bbe9ec57a977719d559e458dee223333d8ee928f17808c08631fb6595c3d2339f1e1194d19468f409f7b70fe81b12c4fe1a9447e1f860f79eb7513bc60f489bd789622f7b3e8bd0d34add624e495da5f7593bd)
(pk 8 28 0x1c5e41f1ca4c2e8ecf6187aac5e01c7856b19c424a57a4b09e494456a2a44903fa270492dc68d71485fcca8656fae96f86e47ab1924aa947f71d187b039a81da6fc30dd1d92d24657aef2f4968b1fd95c687b2d0c7e83ca525918a20e7f11a3b1f9be7786e2f47916bd6535c8f2760f5ddfc2316cb7dcbbf53acea80d1f351915ba9523c56b189ef6837092368c8b28cbc8ede113a348b7d79137de5c377f32ea1e31a5b28f1fb8c64373ac4e45a767b92248819aa91dc4e0dcffc44658c78db52ca1bf51491744b721ea5cf2eed2a22343d94b09e77d450cd6548121dbc4f0a7fc27bb9b2af6dbecdc5))
(pk 8 27 0x6b192aef30877c79118b1df6271b70541cc2b12d508e461d33f6fa465b85e4cfa1d85fb17d4553f412778b5e469099ddf6d8b7137d1db29bacfb3089e8fd3e30d71bfa618ef47b8a420ec6f22c4e7b0f4896277e5ccc0c7f5d25b99650a22ddc4ecfb65cbe33d0f49ac4a40e3d7485cbc4d4a6ddf5260ec8b11998e45e07710104440d8bebae5ff0ae9865f1780e46fe4da3cfc11bfa3e8c1ef3d262afab3cbe430ed461afc63be2854e5f694a26a6ffecc87a0247e5118b78622fe662fcb7534d94df1bd3687a18bceb58b11f9577cb32cc9967a3fd891ebe11938be1f05299e3e94b)))))))
(br 121
(br 123
(br 110
(pk 7 18 0xea3a83f19de2a17451485c4bea4fd474ed7aeb89aa7a423ec908d9fc2c9f1c8285c3b07a9e338582f21604fee722ce78a238ef2908e2e5452dd25054ff0d818d218361b2cce1b75c863b5810d414b5cb70a7a71a195e77938a5c618dd4eacc3be19811b6b029989c0e0c66b56147090630c129697)
(br 100
(pk 7 23 0xc09749e71a6a71f393571951f4a8b559c6a7e926a7f5f16eff94d649ab82c2068d498c27dcea5c52278c3942e9765c7f3d65ce3d17bae8d2b4d984b5f5ad8271756f9e423adb842779812d7d65794fbe2f93c022ef3a2cd6525436612e95e2d01a1acbaeee787dba487c9bf6ebca74fb9c5d2965c63d79ceef02ebe3653b9d2e65e95c5dfaf8c1e958d27d5af452613bcac8c3)
(pk 9 24 0xf592424f39c5dd22577907e9877a92a12a2c0fb5b084824b1eaf53eab9c8ba51c90abc8ae76e88b6111ce335414752ef13a6cad0eab93d51caf6722f502c820b85fa2d9fc4e2a2f11cce663d1dc0d1ca7c2e90e5c2565c4c5381d85bbd211ca6dd7a4dd597097fa140b1354727b4cb4862da190f8cfebd5d657d2918a7d575472202c675f30ba4a752e2cba71cf9d5ba753ba6cbf93cdc4765a4226a9ee77d522df54e1a9fc36095e87d9167c285f874e3b80b039f294eb4500cabab9d0e270b46c01dfb4f18284e297fbdd30542c371a2b15f38abaa9c23cdb4df4ce778043ed1a1b719c6162e0583429671695e9d984fe6eb9cd6ab8a88e2e8167f4c9ac6910ce90bac0bce1ececcb4e2ac085add29dce2a22b6053fa7e29ac4f8f45a9b08b08535f50fe146c9f7d6986c2314d6cc5f484df73857374ba4f3aa2a06b3a57ad735c308f188722befbe86ca7b428a90c6c96ef0b64e9f3f88e22778b5c6120d858142bc656663ec69b39babf17959740b4f337533a67f4237a2950e9b095297b7)))
(br 115
(br 163
(pk 7 28 0x22dbbeae6108370c8bc55afd943bdb735193fb29e90cbb3bcaebbba52177526d7ccc12b3c351d61ddecb10cf4a842378b5ef2e88d152e5ba790c5e27291147633def2090d599d6c328b2dcea9b3359e3632108864b8dbbc3d5b16f2c1bf6f8aa87f9088b8acbba8bd94b9b38a8dc13afde96e9db88ce1ff658a88e357bd943743459f)
(br 171
(pk 8 29 0x1ed0c4971e97d7317d590fb77f10ffa6dd79ba2392828eef6110f8803dd79baba1a8564959840bbf29b78e6d86b2cb350fb1aeb9984627f675211171dee23be42ea931b83720d47042e733ba984badb4f05d8e75779689091151683b5b04b9688eef0b9d69b75e4ffa05d9bbaf2ed239fd7d6bbed154ca9aa5cd1cf43dab914976612e28e9e0905c9c654be389f7699dcccdd14c5d7290022e032e86cd1c62eba199fd22b6cb657975f69da1996c5c7a2f0fb13ccf74992b44e2e99b9cc6ee135864a18cf803df685ca45e4b84a51c9f9b176ed0f76cdbc72225c5a33fd27d85f4bbaf154aeab9c15cd4ae6265ed9987df5b7)
(pk 9 33 0x61689c6b8de015dc62e08ff0d353af9ec75683bdea1a9e7def1189a8fe27cb867a2d866f4bc3f88f2d4ebe1fcf45f1477553059640c321fd5582eb81a19e91122edb6319e1a85dd49eca2743866b432eb7d1bc5e032a195ebdee0ab514cacb4d5c17bcf45e012fc98060d61f38b72f568e5ef6d873ce65ca71d7e2673eeb6e172d94a4f2c273d05f6e54025baa864b45b995ec39b36d7a77a6c3743118d833b62d48436a71bd36863ec9f1793e7f32a7c64fe4f9bc45965f97cd8b9c386c769364de75351ae2bb185edb194fbea42eb857775353faf865ce0165a1e70844cd354327d5455ced1edcdbcae3beba147fd851ef41b2cfe7778559b3faf4ef7d2d0de5ce193d0e2d2db541553cf97d96f1d96f3649bf9845a87141822f8a371fc9e0c76d9675b2881fa6739e7673c324e2db854eb2d17a9e2775748dc9308e6e8e4b7670845aeb4109e54a5457bcd50844733ad8353f86e8a4993ec5e8c67f43ad7755ea2db8d89313c7611dbbe1a05a62a4f21cdacf605153e7fa73d2286e4697)))
(br 163
(pk 8 32 0x15867f74805361f71436e2072d9f7021edae9b3f92d9632b3dd74b8bee33112e8252b86caf220d96cdd27beb605956b99e0d8258a3af3d155f05c05c61cd48a12c34583f14ad905d2315f5621a45d49e0df18048a975d0a97af427714975e894febbc311718c91652867aeea1f615e2e91f99e7c2a27651dc039ea5cac9e9d8cf22cfeb3d7a439f3ef5658ca6ca52daa80714915b7d6d86e7799d35f784ffa0fd7c4e7f5e82f5b0c1ac3465d45d2265f123088bf1598a2547199e77a76512a566ec533981e22fad93e3f9b0922c381b458632f7a1fdf)
(pk 9 23 0x652ae73113b6d15c6018120351ea7551efb1d3739f9a8b7d1c31513ace4cb05ba3350cf1807b6fd9a7a467ddcea0d62b9e8722bae5721f6ce96b3c11c14fd133ef6dd7e395a9f435c6cb6519452b4ac31360731135316db1c9584a570b5d63ae1b9e3928ada1c41908e0e3b09e8db9a825f5ae607057eba27d7ce13cdb742a332f2e639e33f7142a2f303c57a7cb61ce55f63aef48ab9dae22dbb29e872655b52bc1e1c8af8bb632ce61ca22f728d317aa6a8716cf4bdb5c4e04fed4aeac871d6b9abc716c1b7e2d11959acba4ba2266670cbae06cfed70c9166e67d5769203dd5457c208a4ffa4db2a02cadfb021f85ca48ce417296101d6e03dae9e538fc2b810388cf45b9e87e071289dd4c49e1c916daff4c235ccce4f514f8f4c2169500e5bd4610aeac827780e642bb625c7fa1514af8fcfa459d3ebacdd19d3d5735852be7f009d62e6779c23145f2507a5254969bbf26cef5389dc174b3a233f8ca28d84b261f64ff1861ba5c8b))))
(br 136
(br 135
(br 113
(pk 8 26 0x7789f1e8de15f2c1c827210cabbc95a6bb469c96b7500e73461949d90cdff21ab15e2e02e7cef18bdf519fb172b20ba985e44bd790d24d3390ae6b10376927df52bbeb4386dc14d45f7e879490d49339845af25ae4a56445ae562227085fb77db2ed303a1a649726e482d25701b02cea1fd24d93e975e88a1843242a067f71ba598c8129427934535eb3bc9b43579ef8dbba75ed3a57103c896bc3ab09d264a478fead2c129384b6ba9f3a538c3e4964fb07c5a313be1e129269c35d2ed378486c7a4c87a5a921b97c7)
(br 169
(pk 9 26 0x1776c62eab26e2bb98aeff936df31cc45655d78ee06b2462ef877cd3e7a880d98d7feb1631e309d6bce315f049413f057ae373cf588f6cab0a2b0bb8cdecb98e3ff1a59b1aff95991de0755c3730b2ea22b3d631107abe08296bc6f3d092138f498e536a33f84bc74ebd2bfd914fe32f1e350ae4bcb31c2773d96540b2b518a0dc1b8d9eb29be7d62b8a064973d9573019bc0b4591f4e09e9d1436239057420aba334d97c60da5af944d8f1cce7b8b436070dc578b82a3d2e01da8b4c4f0784eade4d65435338de03a1e8f2b6749b8deeb895c58a81b28f447f17f0cf77c96711397dbe75e2575d973dd8e19fb2fac251b8960e0d4be2b9261e4986a2cbf0a2b0aa1ffbcae714b8973fab4be57c605c72eb817d782e0ffb3f77fc87c356b99da967f17d245705d2e2f9bd8e6985a79f)
(br 92
(pk 9 34 0x962bc2f8e0edd766069ed0fb12d4b3ec390343edc0fd35e8c90da573bd97248c45731dd7719baac935707057331315e39f08f6ddacb20f25d96e32b7da32272fb2bdd4d511cce61410973efad247a7f4d8b4938e444fa2cfeea5297db2cd6477955da6a9588e130b3a3aafef9743201ccfeb9f7847a9b7bf7e8a3a848ca95c4e2275c09c725abcd53a382585971759dcb1745727cac4c6984812ea966ab2ecc04af8fe96bd1ea3dd230e5caccee59171f9b21acb2b1e8573365ddfc40247d9157c06f7c77e38736b88f10e12e9045a4f251a73e2f138ab8c962789fa617cd93e9627f1867d1c1f626222babc0fb49476d96767d36bed7a298551c4f58c4b8cb8c8bc7c55dc4aecedf6bd228973eac5d11cb0d59f7b40b6e137c6b93efe11725151e4949916fb71c9f7766db2270e50f194b5e9a618fbcfef088ab057354ce32bd25b644e7bd5fbe1ce5a08c75ead71933411125a3)
(pk 9 30 0x5d15f3e33a084c7a2389e7c4b1b80e65a67b451c9ab749dcdc92f87d92e6387cc7522527c420a3d385d194eabafca5f59cf9f7bdd5059701c0c058dc8b3d0c92e3620aaece03e59461386caf7ed8f85c62871bab1d640b1b23816075d4f3080e5a173ca1ff5ea3ca522d3b3747a9b11c00d5e38d9042385974c29e257b865bd2b3349b2c264b86e084f53d7e1f6329b3f8a8ac6c2e2d30f90b4ba1b85e4222e227c1c05b30b81c5a614f5382fc4c7bd00c81560dc36bd2565924a49e3d4f876bde8743c8134ee6ca1ba3d2e25b2d1e20a2c362525c55ee33323fbeb049ae7d6151683a7d964111d743363a5c4a22c3ed2d7aebd261338996595d1889c43ec4bbf07c445a1bbdf3dc3721e318f467f4f92e090b94e56654bc913fae53b8c3c5d0971d7e14710b2ea91c42d4e263fa7c42030d8b44ec727f1b17beb65bf687a482b641b3227ab096420da5c0b2a01cf8163266d9e23702c4ac7365747a3fab2780c362d0bb093b12dba4b8148e5632176c8abdc4fae9104c06d3e3d0f0778ee20a69a5c4aa76590f24d7d2c9b0dc973e718f4c97f2131d589e638845c47cc518496cb539044f03e500c8e6553e576c9c73e2aef))))
(br 119
(br 116
(pk 8 27 0x11ebf00a1e389f8c031b49b642e45a8e3085a6c5fc3bd21c697e649722ab107c8c24710cf3171cb4af0384b48844e318a1b0c849a88e2624e39988a6fe8f44163882a4165d4f83dd34dbdf6577da36e620cd4a6311e4277da5c452252c2486fdee1ea3c25c86a7e48df4e7bd9a6ac7c6b89c9b5652868fef00a768f5e9aa6f8d7433d83c2dfa4fc68dfe30b54c69f8a2e10984882064fafb27d1e2d1e91c23e31c5494ed9b9be00f4d8d720fd621cfaf42097d7a3115d0d3eb671e04d9e2fc9a3422bf2d45d1)
(pk 9 35 0x116bd30816f7c97c73349a1aed18a0bed55c3846769299abcd51ae90be89ffa669ced7b81e6cb4711c0b5d26913da40a342e562fbba35d817bdf4fe4f90524a853a5e7e6d5a458bf0c45ab4652c8f1a8be2e2517c4f4f92de837cf92e340a8c5d67d51d8f8d783c2e5c27b595cdf4dab11ec70bbebaa1a3492969ac1e40af7eba274a6a274695e2f71d0c26fa37427469d144f3be9b917de2b61953bb73204df1aefac6b355fc66c215f448945f58b89f0fc62092e392fe695b8cf68c9984c9e755c5ae605cd4eb263b082651c442bf4f753188e098ac3b164451e014e7fcfddfaf5f584b1a24914b8e453a0afd1a6127a908e9745de208efd386cb43088e52ef31e88b4f709d2e2c9753ef78844f11c5482139e8ae3dd451cf731d44ea86d0f147339a512215bf7d2e83d47912ca9c0c8f1dfc625c3df5efafc610b4ebe3dba53a5d737bc542d86108fe4719cece8f46ca51cd93416239e89e9afa10bbf1c8653e3b829adae333263f5c0de3911992e09113be348aac278d836971522def7b98f3e0b8507885f49b2594d1ca8ef77be2b8e9f335381f9))
(br 115
(pk 8 28 0x4557b2c973322c7a8f5eafc66dd0c71c262263fd12ea4231a295d9b1db2177d612a39a70ccbfa3d2059c86063678998af75484a57bc6ba6a01439be7f1e985362efa4f561b07d4b91559164523b9ecb8c8d8a38aa1a7824e3963701d93c32ac9162ca42cb8d8a3bdc56324b8a91a8b2d35e567c81ec08551f3be409972132e7651cd46bbde870182ec761539be308488e6727915045a521b7d5d14e4f25c6f7bd969f3e94fbe1bd18429a83740ae622dfd14ac54473dc520794c70064a56ce33a5c44410cc9c6c6e27a941b83c7bfd518972d3747f8d06d029090c028b1468b4f84db22386e2d1792e22faf784264a325def111ebeb08a8649716a4228e034eced7825353f90d85c0f0d9ed347a7218421b06f1c974fc5364cd51f8f9)
(br 163
(br 99
(pk 8 23 0x1de1390c6acb90d2e2b2c26e106aebad7190ae8755071282c7b92e2565fdf1d75ae0b2e83a8d0d2447a275d44893e7213beb4d8bd2e1a894aab3d7aad63e612959d1ae3ab3795cba8771a1a2e58baa367276cbf49f59473ecbb02391af0dcebef8b5441623a298109efc1b9e897f3d1ca2f73f1fb439cad743a4bdf2aaaf0872c7d148b8c62ab0b3b5f68abb1baf0d55a56863b8a2ad768bb2e3f9993752ba499d46fcbf2259)
(pk 8 25 0x13e45e22c86c4b4f92695c623d0dfd70b35abf0b5ee15778f725a22bd03ce3e795b0e1c9ca8e881cf705984fadac80e9b3d658fc3f521bba8c3e465d1bf0f4e35105a1bed2aab93b525d7928dfa79966151bc824375fa7c15cebc21f6ebd79ff1f96bc34dc01d3d45c652bf2a23974210b3c5e4393f0de0407332fd3c5f9702acdde26e1b86c09c4248b1f8cf2e08e373aa3f51984a30ece30721884e3e265d132d48beaf3c30e56724f8b23ec43f11f86f6b8972af9e8e7da442d74f8b2caf17a393cef86def0e6fdd7a1a49ee3dc894c6e2221be044de1c57985d68d768aaae421ea8c54c22497e7df5d101aaa2f13fcf15076cbe365c6b02c83a2c7bdfb330bcaed4f116a49312e35862bc81e3fc37180559c60393c3f7d8b88be9))
(br 204
(pk 0 0 0x0)
(br 95
(pk 5 14 0x791e937c233d8e630e4426fac3ed0dcf00afdd49e5f)
(br 179
(pk 6 18 0x2f225557b32f4df774fb8d4e96495ea4c7b0e8f21c5e9f47bc94c3c87934ce74125afef87a530c87afa9c5ff50f47824bece99619f5486ee210f5d2eebc06130fb)
(br 109
(pk 3 2 0x21eb695caf)
(br 157
(pk 0 0 0x0)
(br 167
(pk 9 36 0x6c76bcd2f8ac59ea9d86cfee31fa9d0d15ec63d555ff463295cbc2be69fc9b0f13a3b205efbb8afc099d4dc391a99d068e96778b55d0e87b1f4513a318729b991ac93dee4d26dae06986ed07631295fc82b81dc3dd7ad149b9ee275f663a3a6c2baed4566312f89b8b58b1e8d791f1efe416598c4cf3a3e744dd0e0b3dcbae323fb19a64a43e319fc37168e32a9f3f897ba0b74d599ccdd6baed336106eefc707eaa9aa4bb44da7d0e19f1d95e270dd541ca7bccd34d590fabb32edf7ca7f618ee8fb1b026f5dae0f71f4de49ba3194fda1c85eaf034353790d3ac90540f3e9d8f71f8cb89278e9314cadd27f023df3e31640bf6c7d3b1aee371b987e361c8c581a75789b2464f4930cc35c6c7134f64927e8de0d11f367f24cfb8d95fb7d13e827a330e0df2406bdfc91083c1cce72a21b8fde4fdafb81e2752b94c30a3d3795ff27d9ee250e6693b3f1bca56b8573abd178ef8a69b310f2fcf86c72bd17e044437fa2fbf9f71ccec3847a90cf5a3cafae01)
(pk 7 21 0x31defa57937ee0f5199d2128ae9262cabcfee30c8f5df28dae39295c942c9353f485c515fb5af0e439ef3efa15e41ecb163cfe9abde0323c6c7f45877d05763f50b32633be250ca1cf4e0f848b3f247bbef9)))))))))))
(br 116
(br 157
(pk 7 30 0x14665d1f0da6d345a2f7be317904b89e45a9b43a24fe6e410993f8e77e9c594d596564f907ae986e31f8dbd6efb6c8cf2db19845a9b7ec67a4ceb4ead430081bf8d1fd558bc0380b893647514d6c98410f54338d59745ca24116b8b4356a4c5e61458f7cfa768f22d5a8601179445d34faf8f2818be4f9bd678b50c024dfbd730dcad2ef63235dce39)
(br 119
(br 164
(pk 8 32 0x5d18ba9985c7749a3464f690a288e188b2c22d26bf45f270df0f1ae43bbe3dca4f4325dbf0cd38a51aaa1f4b48ac2179b1ae5d11d2e21fd192b05722524bae77a3ba22bf20beb2d25ce2e3d732924d63e3154bafa52b9b5434954b445fd68a524bf922a9c4e15473cf476c0a6dd57e8f349cf37536551141452d66e261ea426122dc61ec50b24818dec64ac204f4a54782cea80d166d7a2ef18063b4e2d7345bd523d0c65c647cd1db645948d72eab1ae781b715a6d240d719c7735392e87e7)
(pk 9 30 0x13e5fe78e58e13758a7d745ef9f5d19d45709714eeb3c5af7b02b9a7635d949f27ad37c934e0f7ade935012492e1914029f030973e8a4ffbe6c324dd38f714010326b27d722a5cad19550d3ea868bacc464bae8797b266929cc92e871e3ef551437edc7ce538bf7a7ba7c022fd74f77d653cfa2aaed98622c9e717e89c12f9b73f36639a6d728a7ce46126e8bab64615d86aed1a7ebae0095526a2691e92d98cb153e6f8b5e1a75986873be4376d247bfd26f9d2e0574b8f7ebc2ed930999d7e389731221873720b3a5f71a1a8ab57a0b2ec6a900c003cf79e552eb8d0e0ce388c796948bf46a256bdef25782c3d5bf3ca52e1563519550d451daf54e7aea09c584924065698b2e118bcab1b2bcf90e9f7bdcf37c6bdcc01cd4dd00a34a500316488b82754822c98fe462b99df71954e39f37dd235feb27df58e4fd198e9f224104ae66f938ea9276c2cc7b82529566c87229122c94b90c2de31bf249718bb8514f7eb5734f9266c5b3d43f3ab))
(br 155
(pk 9 27 0x3eb2b09a13c56b95e972086e31c6f350b41ba088e3615908ed29245f12bc15cad0535b713f4e87388d93a4a3cad27c5d75cd3b657bd0efdb2e034d56b8de69d33880d365601e0ae934f89c668c6cab51a7d4e0e38f8a9c9b1b1306e348f1e90d2413d98a32ca8d4d8d5271abef0379ac38279b4fd39c636715d15d18bac71e916f29b5398e9ab3713a9cd54d9746d841be04d1e8e5d33a7d0e6f5f11aaad1ab5c01e9717036c72f06cf5c69f0d9f7c69d30cc30bcd48be558f72b2e78e8d4b803d322c5e315392e1ed6f5c1b25c0781fa0f4df653da135dc124d870c7c2579949d5a9d3b5e9c19b1161cfa345618cd8f42e518a66339fe20b29be2c7924926e9fc8ad7747973f7a28b5e52e1c59e95b1d5b36fad8139efae6a2bb9897e331c5b1e3644bd5dc6f495de1675ef249380b3d6549af63487ad6c60dff5998ee0c627651ebde92bb2d2665d818de326a6cc88a37cf975c63d4d69c5d1b06b9aab534b65a0937d9624f1f290e26fad361b2fa7c6f560f46c3d874d5df68af7b2902eb8371a5ec991444c71b561e994b8acdf4ec8b2fa7c6f2eae63d5e8ba36a327c0d4e4bc7f5)
(pk 9 27 0x138067bdc648c9a50c6147b4dd26aa09649bf084777d460b25a099a82ebd164655a35d731b06207f5886d98f75df5d47a03713abdc475139eca7ba885f1c1257c511e47e3a1d81eee17d0b3d515c6db7d6f23d4d50fce7389d0c9a818358af33e32c7b8c18d7373a6c5e3321abeff9945e7ac1cfec7bb38726cf75e8f4b6862f71e58933d5fb8e487b8105e4d8775199b431bc6bb024dd3b9dc77706a29d5e8ed35604cc0d5ea1f8cf88a7ae7639ad7a272d1b7361a525466fc3a6bef476a22724e54f8eaafe7560f76d0d24b3e2a6a35c93730d5c6bd1b0b44f0e6fbde37b9d4ece8057e0daa89b8ae2f1175dd4661b878c8f716c39b0f487e9738dc1eb8cbaa73dc4465378a432b19ebf117975196752728564ee1eee333e0d88e2f4ecdf657edef06e6f03f52e25c47c908ddf57336c8fb0a6c23985f46b9df22d736d8d9e830c51ae875cdf5afb2f1994c2efb5daba1976d2e86fadcf22c5edd5e873e2afa6c6b9df7d43ab3ea1d5426cbf150f8be9ef3e66e61164365b059358795c564d48755fa86b9a8f48cc225a4b22d36fac596d974655b818d))))
(br 161
(br 135
(br 164
(pk 8 19 0x1eab455680386779ecd4fe45afa6c87ce17c2cc8dd224d537a4bfe325fa71fef51e1f6db032be3ec7f8622b9f1833c8ab601c35ae719c907cd535fdd25cd3c0b7781f6bf4e5788e0bdff9d74477ce2f8be6a7f698c973e3127358f24d15ac3271e9b30c8764df08bee9db0cb6c7d9b6441e85b355f8629168be863726bbc8bcf09fa47fe08663c934d4bc7fdb39fc657abc7)
(br 172
(pk 7 22 0x77f4a6b4c4d49d5a1e63fc71ca49b89f03fd8063ec77910c7699a7213b324d5acb3f6d23233c93c7068a22f06a2ccb2bdb18f456ca749916ad1593b1f6db2fb84a78a6584f5a8a9d8f4679be4581a878eea749c3289779a936d916cb2da2a195abc34a043ecac5e8697)
(pk 9 30 0x4d427869d9ebf68f19d1eb1568be6f138947a9a9dc30d953407d7f8cef8db8fb994afe479787b0f31ef4719ef48298f5f43d0e6cf08befe8fcb09e1baddb63ed441f7c4879820c6b132858de11eb07dc33bc717c67f9ab2c695617b2f2b847d917c5f5732d36773bec89a656d6272c135c79c61aa6a33de106326ebd4d13a7622f7b2c7acbd33e279c7c4e313935e9779d3d594e3362f3a5c6f49dcfa3c5dcc8bd1e9f6626bc545fb354ccd2e3d326a8f6b01abd7bee95693d1ea471a04e29f864332970efe919eb100b5bbf1c99707713bd8e1bd496ecca351e939e74c7cd4a29a8dfa33fb8a5f8c7492d6a6c076517c0c5f0b031ae82b99e5b8480c76f8e74773d16656064212133fb2fc39f38d07978fba73becbe3aab24f8e3926458de92b99ecb1c6647b353ab5866b49aa91fff66541ee3b5ce26b3b9625f87820f3e6b4e3f82c73e13727c4bc7f49cec329729f8d4a8a0f2dcf48b1160665dfa42293914cf93f3b0e6b45a299328913dd34a32b3dc73d4d508ed8039a8dc63f5271c7351ea9d3b31e7c972da6f884eaf1c49cbda408cd40649f15649fed4e878d73e355c57d6271cb22c9a9dce33b25e185657d35159e8ee4ddfb65c7c5)))
(br 123
(br 101
(pk 7 23 0x73c9747f18be1fe9c5f5d650d5ef25f8cd7ad078fb11738f7cc3c64f7386d7aea2f47bace38a330f835564d06bc20f97481ebe2f928bed7ac8befbc273dd69b738beac0d177a90db5d76aae2f103c88eb4b94f7b24e30d514233e4b81af7dce5af0caf2c4b9178cceea45bdeb5c445e9f8d)
(pk 9 24 0x2b10c8ad3c6cb355e8bc0b1c3c9aadcca2fa6a6ef3d7f14440e5d5ec910f3d9d97f1a11458d222f21ba69aa4f83a1b657e1343dd61de74c922d0f7bcbe6fb2bc29d8bd7bcfa74d85ea7034df436996e78456222d339879e3d033ad4ebf9ae59c68af2a8e9a1bafd1a22867169a86e30dc131583afc371143e783b037f199de2f1e9becb7481cfe274d05fe3748ef257a1a96e1f5f914b644eaeb139d66bc3cf4f902bbc78349640b3ae19a64a3bd989c9f135645a9f9c2bbd53f8f57dce26798f43c628d1c84a370390de4b20dd16bd179742c9117526689286165d21f168d1dd1ef7f8c27ded38d8ef7be15d4e40a19aa87a5c7bc8fca039cfb71fd7f2535e328ce2d7d3b4d4fe87b6619c65f4e1b958267506fc669cf8c41c8f1795a7c59b72e8ba3f83b323dd76413168e43107333dc373bc5f7e065b8bacde6a426f80fa61c9651a922d22c97478d44b8e50cad6e45f38fb))
(br 119
(br 164
(pk 7 19 0x38ce7bbcaa71c68bac71eab0883b38cad48b77a273497e66dc52b912934b3237030d849b89d0fe35ea3cac64d2d91c8bacd3690af9d1ce34d89cac35f7347b9d4e8a336e39131488add757da4971a9c746afc4f7b925a7c8ba7bbdf738c4651a1311cc2779ce9e25db)
(pk 9 25 0x9252bfb0233cdf2795405ab1079168f7f6dc98c1caad43c8fbd1fb7f43c7f865657f18ba8c7f58caaddef7c8f2efd486ae7c8f31d4cd8e373e8c4fc75bafce7a3d369f529094634a99a292217d4c311dc947a6db2bb894e33293fda4a97169d93d211ebc23b8e536bfe9aa1e32274784e1a73ca46536cc339aa3c90bbeefa73f6295f3bc1d9953c4a7ee688a4a5d1a3bdb66dd112f1ed32e96c77cd28b1e8c3d3bdb2fda3edc77add98b6664425c458e7bbbddf6033679ed39f02fb4f1f5e9a0f57e3471f5ffb3af4dd768ba71afa3e1a25e7c6938f9e4dd34ef4792e10a8b3249143c8fcaed95266e9a77bca8c1634bd605eb5f133372f8d4cdf1c5f3bd3ec5f00f08fda7ef2b826c72fd6944b65916d46b73209adcb71aae29247f4d56ab6d8f5fb1685a75322b9287899352e75364b4cfc9241a09df8af223088e331b5910b44d7eef158df2b69e49547aebcba4599a9e7))
(pk 8 19 0x2f4e73d41e8f931de7accc7fb24fdee34339f6da647af4623d666a42571a2974a47ac2bb2c6967c43d2eefdcf8bdd59632924593208a4b57aeb22bbdc695ce7bf8cfef6d807943d0734d21375746c81b2b99e7c9fa24f9778aaf065fd731647ff0859578667ca5e79c57a5c0925d734f87bce73c32296bac499cf8a592486bc1784fe130b39464978f561685a2ca3ddc23293ce4575917decae3018af4fd1ad23cba5eb649ab0bf98e8fb8c12c85de3bcb275859578a76c6c068b245e7bc2579178c3d45b6d3e73d48b7ef74b022f8d))))
(br 166
(br 101
(br 135
(pk 8 21 0x9723c517745e55fd9756b2c5f6743e507d97c7ac7a751ac6b057fd62fd82d5a397965b2e0a2205a78a1ab4514670ce8209a20a234c601ab65b9f3e1fd5a49154e9765cf23ec7abd2dd9ff77c4ba9ca21f73e45cbaf4ac4469cb0591fcfe2698978a2055af52622e24a1bcad14120343d262f5eb9cf216e7b88adcfc7151171e493b4147cd39e4f88a09aa0971511577514921f39e724787de5c74a0e58698a163dc9419c57773bf8e4bdbb81e2c58a38f5dd1c82c67a20765d96fe05e7db)
(pk 9 29 0x3a71d5a8f127a395dbe39371bce0dff36c87cf0b31e1e691aaf2457687c3ad0ee733d26621a55c349f5b9295a0ffec3ec56cc86aa21b393ef751b3183b1693dce1457f42aab4376f1a11511706f874e0899e8d49e581f0ce0ef7c151e8a6107ccf02cb4825b3740fbdc4a0b1a352762038b6f21746d128b39eefa87278678ee8c697dac67956e251db37c87c7ca75534fa8b4ee93e1ed1439574fa7158d881db07adde77106f9f71739d64b6a70d9fc83d595028057ef7d0eaa36d628f83db96ea2e31437db79d45657056785def2f01d25f5950e53e994f46b3d9d16b6dc668cc1f0ae58f331845580f1e3d1787a82a7cb4b82799f4d0f46432364dd5cf3492ec700df63b218fb1baccce6985288159d62eb200c3f7a49e5db8cea3e49f12eeb2204367a77c5587754512efe2f7855a05bd6587d96e550fb3f95a710d25d746d883b8812cb69bc20b750f7b70fbeb881cd5db0a94eb792ce9a43ed9631468953eca321e865be3a35f557204b7690f96ec7db338cec4ca3ec25e8ce4b70acb146c775e1f348b4f75eba87d894cc866919e06b66ed36e3514ce18824f76d8565c989707cb7d30546baa8ada0af8cd1b97))
(br 91
(br 108
(pk 8 25 0x4b97a4bd80eeee142e4f8630143b2a5ddacce55c7087b9f129fc976a8550f0e15fe9917c91d9e98f44a2cbfd67dc690fb493fb1d2e6b3ac023acca1ebf091cf27c5436e79be87b7fb8cc7926130573ce793beb008c87db9d24fe3de3e8f5627dee3475b9e447584abebf47a1dce0acb81cea179600345f711039be049573fa399c7b0b12b1f3f924139784badb914f79651cb8970fb73cf7a63d9e8c27b0b4e484c77b65c2e0740f29c12cb25d3e3d9a55)
(br 114
(pk 7 22 0xc72d0ba7d9ee1b3083eab82ccbfaa27eca70a1f65543c9fe7a3d1ab11ef2cfb89b64170faae9a25feab21cf5649cf640bf6aba42e74d0afd51ab31d7e207e94fd1c27e739c811b4512f962066a420dbd9cf2b9fd37b25cac9aa7f3dc3ec2b8a3a426e8f727ec86d953557242ab82b09f4ae885d7e5907d80a64f61f71db9c55372e019eeebba9591)
(br 112
(pk 8 27 0xf9bf0f44ca29a57e07112a15c4aa703ebe2f0b9d6c4eaa77bdd2eea43f73eb4988e99d76397d1a392ddee6acf8ab240215e27ad91eeb699ef6ed91c9aa27df99d577d0a476578ae5ce8eeaa7cb17d3e4fc6954934ecb7df9e753ae14dd43b2cb60126c94985f8ef61102d55844929cbfee879ee74a4abdcf1c82ac42e8d6c60165d26cb1ee6a3dce758fb05c1f55c44f62531cb60a7b88e311288f5cebb55f4d669b48f62a37f9ce0e572d854ca3cbf6e1903cd0d29a6b76bc62d84b72d8558fdd7d60123e1d96c7c4e65fbcd20b6cbe9633445047f13805679df295342ef796dcf5533ab)
(pk 9 28 0xc7ae3d2f85c9e15bf0dda8ee03df4d52a909cfcaaf63e2aa3bfac1b375ac9cfd4d37b98f44ea951dd4361f68f2b06c6ded59547217479557b1f7d675cb0af382f6255fee7d7a67d90a79349a597f16b959f7c7564179ee4964e78fb2d7170bf2c57e9b2e328b897fa1b3f9c80407d1ea0aa7bb5e11f58dcf2a9d8f7d4fe555b0e48fca7b2db9cfdaa96b8e128bfb2ec74d15fa3839d4310adec9b62593ea859ba73c79d1fe8669c9a3ecfbe39cfd47b4d1bec7d64e6e9ec6c46fd550737c825a3ac8e07d96b29edd4af15ad9ba35e239eed9673a95848beeb14551330828eb3a8380524930397c027580d8ecbd10d7aa3805aca79094f0e0edb20aeeba62bcf5928ab4f0eb23ce1e8bc7b6b7385700a3cfe362f8574f8994e073fac5d402cb4694e9731e4ceb0db9c7d83633aac36878bc2e4f5897da5d765d8e1f63ffdc8e1646beba7d8e4f2fc5003dd7fa07d547595baea7189be9f2a8672e77ca72a7f20f3dc813be2a28f947b9543ecfe9f20594df238dd476cbbb5e3a91c0cfb8b16262bc47019ee1beda3815d3c8f8a9f6bc06a73be147279fda38127f7590df647baa6fad82b179c2a91fe85b7))))
(br 86
(br 114
(pk 8 24 0xbe73a427f308ce26f7caafaa20ba717d583ef1cc52eb66701985ce551bd3449252a97e9d440da5fe8f63ec22261ba16fc0bdd12f1a11b13642c3d15bfb9d157a8f25dddfb944ced90997c1796ac88623824deb05e380bf7c2723fd65a42376fcce2d8b9f6880bf3e1816ffee5ea9c89ef9a396d219a29cabd98f174c238a382521308c46f6582cfb45ce05d8a4cb1030de1f03b8d028fb5f964a734f1c16d95f86554d797)
(pk 9 33 0x4fae23d04a783d8ecb1c910fb04d9c6116bc4ba9dfcc21675910c2f2def80b09d8f397e4ba0fa25899697fa3d89d0d3ec7b2b1efa87fe7ba987eea2377ba5f8af8e3ab1a439d64468ec773e5c54892e7acbdf1963a89ec5eab9f562173d65c721106a3cdd34efc901fd437d9f42362392d89cdd63f38f6d65143ad3ae571a588fb2c83856ea7b00b2c0315c35f06df55d74ba1e518d29d6cad2d8b21b7532437ec7d960a6a1bee38bf1e0e0f988673d178b2d918a69282725cb6e701baea763a1b4c1d542a9ec591845df7110fb3ee39ba0e2511c820b7b8271414438f25c8ffdbab2cef83b1789d1a46d8af4ebf42f7b23dbe5ae5f0a991bd5a438f2f72d1a8ab13e8b25e45fb8cb9bdd5a6c77b0a43047ae038db8b20406caeb146ba4a970a1c1b439be6b0380baa49c5e5a3c05035a687b2ccbe2df618041da42ad2fbabf8eb0de2a973da101e4e539ee28e9081def82dd56dce7a7d3dcaa433109c312a8d99c4be585058471ccb130be82bb85dd562cb25c1625fdf31dfcbec7ac9ea3b009d66fad8cbfa0be71fc147b052bf756430ac78fbb7))
(pk 9 26 0x3d53bda1ceafe3915a7f56691bc6787ca78a0173a1e2f54ef6f7c7253802ac3e0988b56484e86c7805cae39a5ed0f310fb3a9a47f934ed5a3b9be87855cf7bf0c571e706f4ebd1538fe2b90daa2dd58957e3b8de879ed5a3ed9773a2fdcfb8072a92317b0fb19fcfec157bb1468b1171ee195d883b2e8d75e4119c9412757b877453ddd544e4a37eeb8d21f2376c5187f1c2765547d7049aa1f6239d6ea0765cce264929e1ab4922b730ad124c3a2afd1e53f39dddbfb94ecb90417757b9a03ee8e399cbf1358a37c9572bd1ac7128248223b9db66775de4eb9eedc8817f234f5048e4e7ab1eedcb751638e6eebf47f19f24d1e2734bae7bba5d5a67b07c51c70b81aeb87da3563e47b9ae259088a3a67dc455e54e28121a1e271b08a1e4c270f9d6c4719f6f998c220705ad7675458e01eeab3ee723549353b63705770634d3dcad6bb3a15dedd72f0bceb3f1a3ac578f744eb0099c12613fb8d3a347d845631e53ac445d436825cd7758a1a357e43da48d348d888445fd727c3e2b8f07d836620707d1a8aa747f5328ea2262f60ae2e46d8a48443e7a3a3aeef609e36e0afc75155c5e8d435ec2e2b0f8e534b297))))
(br 171
(br 101
(br 98
(pk 8 26 0x408825ddb6ffa6096c86e778fecad2adbb824ef3be6592e7a1e99ea3b9cd375910761a728dddb1e8884aef38cab3a33c99b63efee0befee704bdfd37dc1daae613bc1f697b11fcb4d334c2888570d596b125c5b01e5218dcef34f8dc5b7147dd9cfb8387db9d3c70535104f4893dc6d32fbdf00d12f4d3f081ceb25c36b5dce86ebc2ce90fb25c55b2cae118a4342c4a0a758efe7719f3370b6ba6104e98885705aed038dd3ef3ecb71805c68845de7dd3d62cc118ae358a4b6cdb1f6670dc5ace93fa866cb6958a31bc2ad34c2fd1fc36877386e9f278b41277be851f6dd7a8baaa93e1b2f9563427a7e195497337c75697c7fbd7517fee4768f008dead27dbebf6f0989d59ad70b78e63af78c45b3244f2f954b71a1f)
(br 179
(pk 7 21 0xf092fd2db63f3f9d5f450b3dcc7c893e2e455b3ee5f16e6aa53ef264ff193e6788ab643e7467a5da493ebc17ac77aebed0de974f852682b30e7dbf0aa8151f6204be10a230c05e681b9dc545b6863ec25c2fd)
(pk 9 24 0x184ce5d478c2b3d1edb2e93c5ae338ee6368722cf836543edde0adb36c6777fdc8a1d9d67cfb86e167df8c6705b13e968b177ae82105b645a8d7d330f9845825421f27dc03679bcf0ef1b0a8dd2efadb1b2789e1bd9006c47b85295ef06c51e1cc22d2c13bfe49774713d7481ee81c8dc1f25c4bf18da6b2975ba1de7a8b440300faef3c4a40f04edbba4baa3a7d44886bd468c2d26ae954f70d86aa2fb82ad845d72ffba9ad742ef3c7f03cfb481acf974c473da42c924f2481a1cdf03ba473d3da444feebf1c0aaa1543a5c2ff3c02e939e6f438a86f0a24cfaeefafc24b815542ea8ad99e6a4f83e506ba6b944f87110d7a8dc5e5fc8f92e691537c132617f9e3f9107c149737c8f8155412fae3c4791328d47f7d71d91f229e8be54e7aac336dc6408db7f037125ceb1f606af7639a462660b1756cfae6b8d0c83d840b073ebe24b91f1b0a8726e93cf097d0798839df01f4151db01c9f626d809b6140bfa03bac15a3e45f294b687a30478d0d26a3c7bba61ea1c4ff7d1e8a7fe7)))
(br 86
(br 125
(pk 8 28 0x73c8e7f3473ebf67d6fdb8df4b83b1a3e9842672c42cfb8e2de2a6a108d74f3e87c1ef3dee8d2dcfe4f5b05ead157599cb644e723b677786a913fb1c9e17663a217e3b06628af3dece794aee733bbe684dea0b1d87da34554edf7c3bc1f6592eeb44dd6982c14ebf55e3ac068a7f698430e2db9d0785caf4d46ac41f1133fd61bb15ce109d60fa8be90df51e7b4d2bd448b4c16fad748621914d49baf628f3748f66676d5d449e311a7a9ac3ec34c3bd9cfc707f032231753bea26e8e722ef3dc760abfbeb3db1dd4c8c7dfd34af103feb63bbecaa5f51338f5ce2e056b45e34ea3fc913a3c9e1f67b3dd8e2a9707029a5ce054b87a8711dec0bfb1ec7d9ce651a8637)
(br 98
(pk 8 27 0x2e9d71cebba6141bbdfdcd5d7d373ab47a5f6cc32b7ed242674f19da4d607d62262c53c2c7f3585707c23a790c4f1cebc22b1459abf65fa8e6387606cff0dce228d43838e084c2a43039a984ebe7b9f8c0a02c35d46aaed9190999bf6e30ba1d5400c54b8e70a4bb81e613dc2bbdf0982fe8135b5e2afa77e1886fecee300f9e0eccb90804be528cf0e0575b7c10e3735096ae113d6457acf3c4e450b0d7bd531cf4e7af9d6439741c87ac616c282c0e0975eb3588ba9cf055d2a43a5c3edec051b63a29a3be9549702f9c0eef1fc0a68e23ce3f80d6c55073ef180e0241ebe4533bd8073dbdf0377c41fce67529ceeb0e2d04f591e9d662984813be52a3cdf7d1ae754473acaa6703f3e3b)
(br 71
(pk 8 32 0x7f06cf6691e8394a010fb49a4a2b81e096b3df0a0b07a14eb048e46b884e787cdf1c1f3ce871a40efe07e8e39246ef3d1d9fd571ae6f85c550e0ec72fda8aa81fd9658650c7a177495971a4a5eb2098ed20173bf6d931d983534d101f2cc73907d9286e88f8e63bd85003c3e0baaa1c4c7be0eeb3434e38210a397b84f55c2803c4a7bfa796c8c5f5526668f37d0efac1d825cefb4d6390fb054d0b96ec402494142bcd51e6777086c6bc35eeb41e57a1c72b103911d652b8d9fb5b13829ed0e8a4f4b9627dc9ad8bebf68f008fef595eab9c3d679feb06e3b21af9542a9739e9e1acabd8ff441c22df162462962823d91c2e33855d)
(br 53
(pk 8 28 0xa0afbe77fd65d207888f5b16bd53ac250dde70d851b9be7f1e443d4cf8e8d588de1977a8be8afe30b8ef22799a1eff9c75b0c13d9beeb1fdf59defa228edce0e1ce45be8d7d2fbeb5d0becd450cba05304b69afdaa92639dbe152e4e871442c0e7582e27499baaa3ffdc25e32d92e3acfe44fa22bb96083d5b2393bc2e227901850291cfe1f78e08e7f7d05e381d95cce370ce0b1bbde22f2030fb309284a06dd464d6f78e21e38385c443781fe951ec1adeca839ee9a63f9469deb1051299cc40512f50b888f6651d9bee37583946957d5d1ed34e0f1a34021af07810a0bdf3dcc314070ecfe671fc82f32122fd6056cac51a22909e98e16b60db1c35098378fa1c06fda3c1d97535c6abcf)
(pk 8 27 0x8e3672c2e4a73fd0ef0b2a3acc5d1ddf66e984b13d8ebf50526320f85fc882aa5689d26fd84f2d5465f71550d7a933adf4676455664091eebbbed07902be1b242ef3d853e9d6f73eb07c72e77de88aa73c97823ea0882fdaa82630251bbee6e84be5450790292930fb1907c4e1b0d66b3441221f42a282cfad3961eb7d44f741e4086d241b8ed2e0c47da7a704af9076a8ef6018f4626625457da9e390fb4d51049f5f749b0e517f3df1ccb07be2a6aa3e3b2d05213eba23d73f928b7caa4b9ee25c5db2b6059ce7f1e89dc596d2efac1c4d514886d624f1892e550097c0e35dce876c85cdf5d)))))
(br 125
(pk 8 27 0x31b8642889baf7816b63bc1c472dc7b153eb220e6108e0ddae5ae0eef24987c8545d1a7d0f80e15f1cb73470a211174b4cbb87ca511c5d17151e82cd502bdde4df7d68d03ad844e8e0e5501c6fefe78ef0388b4c22ea061f632ce3382cb6690387d837018b60ef633cfa0770526efbb11912b4c2e8d31c3ebe0627788e546e910fb35422922a613f81c1e1707d1a0979a2698896d620a0ff38456e9a90985966fa7c1b859ba40bde05e73396da615279ec4f9f24f2c931e6b20e07c039f4682e8995c812d82cfae4e55781bb38371b0bb1c4f0715e038d8d7824a8376e854826edb9beca2080cdf4d83c67408ef612ddfcc7d21e706e7f7d654d73a7e2807a70e7d0af2a9e0b30904f72ea899cfe27ad9be4985fc8c98e1f049269f2275799a1f6eb)
(br 98
(pk 8 27 0x2bdce4f37cd7d70fb510aeea921327f8c279f70aaf15fd40915c6e88e4a059e837a768144f1cc7173a91468b675d3cf70480c4436704f43e49bb42df5b104c444f1297dec23d882bbdd65b05b88e0f5e29c5f7e302c5d571ef4cfdad79de0df293c7b63d152b8376b0043ec4aa2e3a313c1d62278c87c2a451a62fa3afd515ce0c6032fbee2705a8b8d24eb6225caf1f6fa131ec8803eb87c778b9bc7102ad907c8629d63f8db9cef37c8b1d98f44b042b9e9f7028482c452e197b1ec7dc784b9ee25698ebca17710ae339c361f03f4405caa2137181aa8e318ba95e4bbd82e3675a1c9a82ceb3f8dc4f059d6caa3463bc376275fa3be75b8ae94669d13ae7c87071d7ef38a2067581cef0d9169)
(br 71
(pk 8 26 0x4782f29a1175a1d940232f5cde1382b1c9e931e478fb3498e9a3237b88042613a79a56c4fa78391e499a0aeb8043efeb2acac7d35177de35eb99021f6e728daa3d20f35d1d8f720f90d9e40c170a455b3cb7c9a1223def89d45192e3e092669d1cca3cd51bc63f58d40aaa4f807f587201e218b3881f92a883c64d23d2fbfad882e8e652ac7c6b87dbac5f3ad4a3acfef3ce3fbc8d8fe4f1e905f436ca7b946eb03c3f7427bce389a9eba0bcf82b341c69ab9463ecfad471e03e0aba9a88892eb01cf9eefe09984fac89295723dec4527c47583e639756c16aba7d040aabcf)
(pk 9 25 0xc2674f81c61e36b21470386e9f3dca86177859c63afc1c77ac87b2a3ec1be50c277baca7c16f271bd64d6446c14849086efe63fd0dd7b2bcc27f1158cd002cecd01aa9467b8e7d0e58af80bcea5c7b5b6905cb00bcb5f638c837fba890e44141f55e3c157610bf13f846695ee7279576583ab273fea8d74498979a9f2ee6525712e7bc78f6fa0f95e09c701f0b88ac5fbe08944c0853df42ab231dc5590d96c814d4559d58ba5fb5f065590ce397cc70ad9eb8ac8d724de058d2702112b299c06f25b710a4b83e9a4683e40aae325b51b8a889aa8eb053dd8e3adc64b9ba8ac719d5e33a04ef1b9368996c713008978713e0644c7115d32c03638dcdd5189462ce340aae7784c4403e40a0f889aa9c2015b135de4f20786e7b9468d153ee93dc06eb63e09476164780974c7516e947eb1bb0e3ac423ac06ce3acce87205f597406c211ab8165d08baca3875e3853eb5b1a9f4d2c717ab8e16553083efac1bbf98ef71108ae96c6c097646e9a8d3ac0580da7e828141b3acdd498c5733f9d51b95e23e398ec219552687c191baae0b07caf09bef4631c6ef727c889e63929eeb603f3445d51da1caa1b55c144abbcf41))))))
(br 176
(br 91
(br 158
(pk 7 25 0x1246c5de2bf43df718925c5d71f9ea2289920a6a4ecae107821471836f6b19287a88c535b04fbcece37f104f2b3c6dc5463c1b9c7c4a935e70c9ede4a2022ab138f9c524ba60cf18a50a9a9eddf21e339716dd464b247e588b1de7fe2cae32cad100807628783ed971cf8a2379505164dd02f18d)
(br 167
(pk 9 29 0x3d375df66105e59139508db882b3d48f7c49d96ca4d78cebbc768be7595eb3c36e7710a74709438b610ac4ef3d9269e9ab5c36e20a5c2bb8263c0b3ac124d45546fb6e02edd58b268d6760d884fbce1ee7a5906a1ca48db9cebbf39f88dcca87829271f9601bf14dd1632d86e3b658a9cedde3124f41f03e120533c3d2fc98b78fac652bb3a5f2f2de1c52d2fe3f97e350596c36e375738424796596273aa7b8e9819e34e76ee8d653dd3721eb5dc5824f763b2d9d15ecb43da51a54e30e150f816d3cae02e3469bbb1d249c7b3bd6e8c6523aed73aa5bb4727d82c6391d796ebb2b99be9f7d84ddde21276b7638424f0a249a58e1ba6a1e5414b33e3c889ef1d8296ce3bf27a3ca4eb638421bb2cb42f849775de8977927596e51c6097d945d569ce147605aeeefa4252a1ca3e33e6772b97e52721e990f6571c83cef968af610f502710aca04c996cdda7)
(pk 8 23 0xa30f9f3f85676e22b37e4ef2ce2ba4fe5d2622f8c459750232e7dc6212eecb43f2b97e22d75ba152517584719f37465e56e65dde14a25902cba3787b0f5b8d19bdb98fe4d648f0cbda35c6251ef89f551ab73db2e271901873c616ef0bfe43b56e229a8473477796b9c8f39e2941922c8f6d2390b8f6142a646b93b052723e6a7df9c90fd43c5f20d88042a9d82872598d1b85dd74bbdbbc8bff5378c37490f4d29ac25dec4e0b588a6a71c787a596c829c65efe36a7)))
(pk 9 34 0x5b8638ef5d5ae1a87c461824d27f7de486e71fadf472311298eebdf44ab17078c279631e77a1efa86368247d68be225e36fee1486b70bbe90560895d41562221a8bdc5c73e7df2e0f42975b60b7517b8cd2e2a39653b8ce343faf9c866382afa1e07ce4fee718836bab05f54eebb2e170138d1e9f1de418b18f577718bd351ae37b3a879ee0b19de4dd95d0d431de9f0a4f8bc7669906f55f4cb678b46a65cb06d3c697d112db895c098c724f0b8b5a60fac7a8eb24f3dc6e27eb1958c2a1b1cb78f3aed70fe8ef6c1db1c721ff14759ea24f6980d985df1d8d5ed1960d1aec7008b4fe0fac49f879a34708ddcd5458c163657792e98e9ed8b08e99464c51cc207df68d9477a0414b66e8a5e22da74b81c85a4c4a65f5112d9517f8dc412f1b742ae30a9bc9dcfb8a5cfa0f88ae836254fb3ae0f894e244970b197ead7dcae2d8b9d72e73d964b858d))
(br 167
(pk 8 27 0x417384445aaf3a6660f9a744828d057f3dce71a883b1651fab99c4d78c089da22617d056c5aee1db9603a78d30dbfba3bde93b51db899c1f05db14e4082e3b3dca529ca81dceef0ff4e75b7cf7e5269021b87195f2c36e74766f9fc2b4e6b801204fe6fd394ec0953aca543b9c9e5a4327a3b3dacae075da1da7f1aee275b9c35e68dcc7237e90e15c643b483ee243c6cd35b3ef3881a716ba3b0f8eb215f4f702e381e18670ac77112bab9c9e0f9ee07db01d4e1dadb34b8e58c2671a3a09de35ee71a46c5a657591b7)
(pk 8 30 0x38e02c7863dd3eceb7bc63af9575c9afd54390e3c5fe087f5fa724f39d7e6efdaed06fee310bed2c773a6aea1729ff607e4805d7869354e5f663dcef6da1e92eb99fd24af5455aca8615c7adfb33225ee5c6114e8f00916bd7399dc143d35e30bbee16ebb2d88865f7bd5ab3c72bd43f1baecafa71b488929772fa6acae9db2ed97174beee7a1def1a49bab57af797dfc567c0c76dcff70a24c4a010d4376d9df713dc0e0b71c32fe581f5e85d777bd5aebb2e155ee5a7c360543f0d7d444aea8799aa86d8d5b183e93569502a4aaa1e2f7191665bf97cf0895243522c14fe227843549710396d3b5122c4a7f550bb2b2d3f0ccb71902e235c36fb0ebd03e17018d))))))))))
(br 157
(br 171
(br 172
(pk 9 36 0x6d85cba4ffa3b4d46781af08267e5231ddd0ef50ff579f89c5e7f0b47e64ea2e252943669d22bd9633344ebb8bcfe526da11779a2f6d9de33ca4fe354c8476d9f31db66ab4c7e2d51b88e2af9a7f294b9425277a3e518fdc4dab75b12e752eb64a66b4d57391c5b7d51f2126b651e17fd8dbc7f21925cc450edb64de6598e354fc31efa5c259a25fa80dde0351bc825d78c5dc2932db4c250775c67b64a4d66669bb12e2e49fec7225c0b76a35b8340751ae934d736d4683da6135baedfc09ed92eda175fe1976cb34a18d78f2709b427c64d6daee6f806fe6683c5d6d0631789f5712fd7a3b28ff651dd9a46de3439fb15136c588d78caf3fc6b976b12709db46d9b5fca3ef1686e35c4f609dd517175582274b84a3683bb78e149ac78db529626b630fee4d0ee260fcc27786e25389470bad716999a39ba1fae9ab3462b77ed5711de429d65bc34b234dc62efde7f1aeab89fa98e2e868daf3f7128217753c4b09d1ee31281d889ad70d67e36f978548b1271b9c746390efdb0a2eb8964b3c5213f70e38b47e6b21a350b49e7f150185c0d3905e8c1439b101bef9ab5)
(br 192
(pk 9 29 0xc8b6682ca4cdf7369629a2c82ba466185cadcd69701ec7c9a860e34c1e4981f6c52077757c072321b6c14595097f882daf8985993b535422da2fe00f9ef6714925cee1fd62d2165ece2149ab6e317f1f17e3d0d67e5946e34d63e1b80e9edb053dfbc072043fa4e2c693b573182b3de4f61a98f94a1ae59be3b81b9e0b9473dec14972df8ce1067a8bca8d429a4d2cbf8271ab3c35285fe716da3429cf4f12f945899ea2929f2fc306a4e3b8976f826db27b2ac42c8386d83d8cd28d9546e5420bef2edc4b6037b2e66779efbb2acf2f86a4b8ee7b52cd8daa2e3119ae2c5dd46cf829d56c0732e27f8079636b2cff2051aa30571192df494a71f28f63e35f2b80983a6cb23147b8c5a525c8d619e26d933071961ff07523ae6b3f9ac9481a48dc3a0991d1eab9bb6203ae83771b693435675fb719fd51c6f2f89cda9bf2039745979861196bc4ea6647a7dec3ad929fb8dab10e9df204f65790447794d4ded89b657433d83d19c6db16634a33ee3546ac10eb2d36880e03cd4363b8b3b4221a851edb0ef57a7d46b930a3c5e17354dd6ccde217eb10cff0a9aeb)
(br 196
(br 166
(pk 8 29 0x4d0ee174d1d6686933dfcbe8f17e18ef9642df373627fb823df9a864f3dc30cd1bc9e2566f2756d00b8aae0999af8fc6d170730d5219e62d90a0ef942792cb4d9f126e665b046192db6c937655da77c9e142ef33462def196e6e7970ab1cf8046219efe6da9179ad263934e387eeeeb16c89829ac4ae22f1694adc6d81f1dd2b7ca7b4ffdc133db2c62ea3f792fa7c59a25b8047ee20709a88bc2f4d511fcfd086d1fb6c4cf70581ccafe1af6ee4b152279647ff2e26ccd01a2cb88022665ea393f949b7f7a2b5)
(pk 9 28 0xb7db1b44cd30a5b16a0be45b070dc63c981c7334175cc9c5af18161a848ed264d66ae6392d973277edf7127b69b95c66d83a1d8962ef9b44c12b056e0abfecebde2c63f2b88c54437797744e2ca18e543577f59e4d5882a84592b1613853302b4c5cea9aabd89f5e50ffd935a6a89374d61962022dec4da66869d6ce94a1975342fc66531163364c3175a117d43c45d209355203db8a7896c463497def29792d51774e297f77f18e41f35658b25abf8b47ea2e79de6bf165120a79ec5133f279b114c31493f6c721ad3d6334675100f2e9ee58db8eb62db6388f72338dc085a4477b1d4ff62da29639736d7be33d967f6d8cecab7659ff4cdbfba68508efb9492cd6c7792d459e271643f246339d53426e3e2e842594d89456ab75cb8bcb2ba3b36a8594fe163a6ec770bb8c5eca7e355ef88ca47ea201435b25d4d12f6c9af10b26258b6827424d165fc5152cae35cc4667f7079f0b934aeca4bf1e3ff29d62c96c4ee2e3790b51f35423297ec48f8b4466d5cc62e20e09d17f59e7b61))
(pk 7 31 0x260b3956a5d3685924e3add1ea27f4303bae1fe920949cd96bc2b8d79baa27793c0e179a1b92cbaf20b7582fbdd76c93cb6b743719ecda77b8975b6f2130385d357d69f05c340b2b53473fb649ea32d99c376dfbcdad6519d66b9a44ffb937427bc1634d34d52b1))))
(br 177
(br 136
(pk 8 33 0xc79f4d92e8baf28d9cc2579ee2d3bcf63bfa43a5f838c7eeb72e9b4bf0ddc9e54e9f309eeb96997c5e5d515b81d7f0d00c23bee6d00a244cfe2f1b8ac845e9d19b4af1688e1d5b9850de310d9f4d92c02310dcd633bfe251c98bf92093aff2ea1b65d6b9ee86990ef346b3f658e30d8992c624f994cb3e35cef7e0132cd38ecf3f9c66781be336a6e988b93568592fd2dfe63b299fdcca54159b36b505d8c6b96c61baec064b27b2dc6e7cf8d73f9c636a300a6c2cc34e9464d7f8b5d33dc06931ae2d405f58aa6c9a361b9ed5a863f19d914ff73ee5f35afc2696093dc02030da1a3ee7bf12014dab71d957fc62fd97c2bb6546bf09836b07aaefc86e5d431fbaf65a9)
(br 161
(pk 9 36 0x5f03539accc3744861d30da7dd765d1277658da0652b2c127b96cbadb711fb0806fb916fe891886d9700d4ecd3fc6bf06dfe16bd9b6e8ab4353ef4601c98b69acbe738d4e1b7dd973344a68fd443573a4cff65f5e73cccdab057e33d772b2a3c70b745d7a424f655da290e9852166b109a68fc1a4d2c82f89a8f8dd755cbafb8ee65d94859732d0d9a5186ee21b18baeab8fd216ca6b351448d6239748b5b9021b7497cb2ad0d4b1e7499febf63f536cff19e3fbc9d44c7e757bb1c6b8932f5e1ba8ccc377e4340d9a38cd51e9b6314079fba3369a9160c665afab547263fab596d8d4e53bfdd27533cbe590db5c81a9fad88c719eeb678fcda1ba8c26b13aed977a7ce3adfa8feeb517c86bee6aaae2d2936f9494da42d30db8cdbe975ee717f3e243e72acf0d5cf6238d3c6e5fd196c66a33f14eb50d86a9306e1ae373ba4cc3ad975e1b96e253a7dd8e64eb)
(br 166
(pk 8 25 0x1be29c7c72abb963245fe9130502d8217c298fdcb1a319f128db6cb82a8df8dbc75899e65b90b71bfba8dd80aeb10b5f5f8becc157289710da94bb9a029574cf8ffe71f8b2368bf0c1ad894973b601b351a8e58fbbfa482a3b1f9446b19f7e434b2c7753fbee7dc2803626dafd608ee5f65998b20a9e1500cd030d252fec54fead05757de760c0f41e2ab1751781b2c773f8fffb829b72826fb63b819fdf7294172a66361f7a26d5697db9e7f030d96ad47dc7e6b00fce55184df2bfb8b9c369d1978252fda8a68b2eb)
(pk 9 27 0x77178184d0c642e696d9ac09ad545b65d1ae33ce52054e80309b9cb5167e4f1536d810e86afd814a8d70396d72e2a3148dd44f633f7015ce4eaddd7ba81d72bf710dcf633f71aeef0b4b217c0a2ee33593a868d6cde40c7b379a47b2c8cbeead159f0772740dfb36b4c02e727dac8b5a8bdb20191633c6bb1f4d518d6786a14017f8ba643fd7e142d131679e73eecfc9e520dfdcefa7004361ab1c2dea2ca19d64ff393cef0dd0d159a39e757397573b6360d96a6a4c3739fc6610a7aafd8f8bcd74f9ed46238ef623f74e7f97c65b69a2c9edcf6f813274774d45abfc591ae1d388e326f8bd62fb9d62b947879dfb73c16869adc637bee73ec5729f37c5594bb6d65fd61480c5abe7485f66353b6b046d4e9ad7e4fb485716a42a2ebfeebfe933fdf58c9d62ca9cb5654d7f))))
(br 174
(br 136
(pk 9 35 0x2fbf7c49bb2dd223a1a1a8bd570e85e85ef36b29c63775e5abc823e06a25d719a68bbf4f38e24f397144a1e2c70dc3a8975e9d52b91d72cebd7aae890a76ebbece3ad3df777e2f69ad447433f2889d2ca1bc93d966d03ae4371794c928943d4593f8a943c5d79b5124f0dd5711d72487ca4b3224121abed2bca5977d50cefdd7ae5970dc66594e91f3a83febc6ad6b2fccf17f1c0dcb24a51393894ae49e77baf369996ba6517193cd6ebc0da1146fe187750b8d5c1bce2becb7193ccefd422e1f91c178689845bc981e33332d3b7e2f11cf7917431a2ff8c254594f217bc54cce32f3a38b9c61d33bde665f37dc42ea5a7460ce8aeebb1cdfbcb1da73451df87ea24f1788e9d24cd2fd487f5a6687b21437e493f4e9eecea1bca8d34c8d69a970a5c61733098d78aa2c5fc764f5bec54fe6719f77e8210b9e27afeae1d2fdb225b3bca919c49442ea081c2f9d1af2523192dcf0e5124a458eed24e39df11de4212fd9cbf0704eae1d865157d19d2067b8ba66f247c62ead965cb5128b589434a5f580f89127186ef14e5738de50d0d29b907171dd17549da82f794a2fabc213dcceb99d1c1c474d45551d95cef01e514a8c6ff7)
(br 172
(pk 8 27 0x2bb60a1ba8ceed3330bcfd9d3ee4b7ec371fa5cfe00e8e581544de8797f76275b6c7521dc3f4e8989d4595b0c17059a2fd2c7ed901aed9d3fa697627cb43ca4dbd4ceb6c975dc7727596270199d6daee3b93ad31cbdecb13a8d2cda869a3fe900c757bc9e06068e56a251885cbbbf34b8b4356b3a8692efbf1936591d23b895e14b18dabfcb22d18c18ce3fd828aa75359d43569fbbb25d3637d08bf12e4f57792846e2866d9614e95233a314fdcf7a2c4efeca19a2edb69a773fb630cfbb8de2f33a972ffee965df185ee35192ce50ec466cae9a3f2fc2aeee302b6a84590b99)
(br 196
(br 115
(pk 6 19 0x17e9d5dbc9161727b2d0d0ffa89d527db626d704ea2fdfd0853578665cd17c5f8e29e6fee7b)
(br 113
(pk 5 20 0x1ae6dc61b975762ea9150085c06d08dfd93f93703b88fd7e2f2d4719f8b24b50bad1)
(br 125
(pk 4 8 0x359251cb13e1ebb435088e7b)
(pk 9 31 0x1ac134dab1603dd81a9df50b8dfa12ebea8a3bde2743d94fe9d97f571338d996237710bb1cca2feff97dd2e3c61bd08d6caeb119e3d66d0138c51ebdac027e2a58b880764e9861c44c6ad919e5f04db4376d9fcd3240ee26d6e24dcdf4631eb38326ec43495db647e5f9d9eee21ba2455b68fa74512c52c4dc5b6cb8ab87f73133dc2a0e66dac72e8e44ef294fc6b1138aa48dbe3bbbf2fc5ce2375a8e342b1153344aecbff2cbae4371ca4a6ce3509459a4b2e7e5e0ff8c3bfc6894da1e2a58e57bc7e2fdda197eb54e8e344bc9b0fefe4995a39d574588f75a8cf4db2a4f57ed0c4a8686fab9c79d38ce45e1734b59d71cdbd9524342f31f8d94feebdd524f7f22abb038cd0d588e5d7a4dc963a61aee765ef13a190c9bb11313caba91b94e2e4d866e8e77f963baf754b7bc26d3bffb812f19b58eb75c85d2537d47e1fa84394b2878b3ef8e92b94d85dac5e4dec91c3f7905f58f532e9d1c85c1bb60d599a386e1ff1097f658a91387e755af19128f87723e23fc6b175e277ed9d0d49f42755d142bef0a1e5d1dd766d791f92d7247285e45576b90dd625f9609894cc1f99a6d969bbc237ae56ee0f57dc377b))))
(br 72
(pk 2 1 0xead9)
(br 188
(pk 9 35 0x511f7fdd1bf74b2ca2773beb971274bf5f61fa8c2b6304aee8689e33bd1fefe66cba332c89d1d7379fa1ee9194349e3b9399d14fdcbc8945838916f79df133f27a7453f7d907e9d861de6803d1e504bcaee2a87ae45e9a3ba1bdfb101be4d88057716e66cbd1ae73a417bd455a691649b8fe6c92f7c82170e8fcba77ae53a09f13ef8e7dfa4a258dfa921807646e9966db2c743c9bab402b534d162f365216526ebf0eb88fd0c122ccd6b3ee3266ea458a39b625af3c04858cba5f20bc8c576b2e8b192ee94316acc2fc63ee2d55744d186775fbdda06a1a938e1a12dcaee3b8b54e8bc64ba3658126ee33596b465d3bd6eb9698c93744264853a2761b7eebc51dae63d109aae90b64649d2e82599e72c3382cb9410e598d79376e33e78a3d1aae093bc862652ebec45a813e50ca29d65b8f8867626fd0ccdc6e916aa4ba2f658c9f82bec68d0c5ab881ab96989d0efd126975ee3511963cd077a2594b12e34f18c93aa25f7f2c4147eda12eca14254d9370d6503a190cdeebccc7e0d7a562650a2f4e8e7f5cb4da10a37dc974d19cbdef9377055a92a209188fde66dadd7aae77b2ec72eb89a49ab522cbe58b699828b2e37b)
(pk 7 22 0x7ddd2bb25cb192ad28a91ac9e8db62f6579b26f88b1139eec7bb434e87bcdad43726dcf0dcbba2faddd3ff912e7b139757fc9bb2c65c45e17ad669355a8b1996414e29b055fb685d85a6d881bdcf43253346b2d3a0ab1bfa1))))))
(br 189
(br 135
(pk 7 31 0x29de5b60a4bb1f4ecef73df5bde1b8d727916b101f494a3bbde6d53a3b19e392e92e79bb6c81d4653cd9e5fe170526c5215970bed816c45b639386fce3cf396c3765d0d1aee7b6df59fc2eb1e31e52e463f92ecba4cbe4f71b0245ae43705ca25e489af388b00dde7f53b8c54b6b75f81dc43711c477663cd8d8254d82f3d6976f63699)
(pk 9 32 0x25a88738e4f1ae2b344b7f0293b2b6c7fb6815497d259f64d171f88d5a7397576b73bdcf1bcbeca4580db62d3680cf7a2e2db368d70dc7e458e5946654db0a53d1ad41ef456adb059a4dafe2ec24e70365674a2ff3f9366d1ffbf264db6eb4a22e4d3323006a2cda5f3becfc46b5650bab5778e658ac9bf2af42146844bdb1ff388e6111aed3a25c67762325a8f8c9aa11192c9e75916037d6d907f92efcc2b53acb6ceb679c4b9fecef4844cdad4473086ea33be0c6b974b2ed96926d36eca3ad28d8e274f72da8dd2d9a24a2d6487ea16633aca5cf44831b652534462ed673957bf476c08d72f9d677d4423a773dc6ca649b2849dbf718d8a4eb55d446ba11922c364e88e618d26c643fcb551ec82a6a35d94eb53b5ef279b46203bb5697c6f1192e8d7b269cebf3dc2e074d5388ee9dce5b3de6c0b6e77d2e030d8fe5df3a74bb238149e6d7486e1b498964703bca6ae49c9b25d7c0d4d29a372473a75268b125fce4bb8d02f35724bbcaec61db26a586e8d5fe5936033fe529c53cfc65392d9625f393a92b71bccb492771bc2e797c8b46d19b2177bb1))
(br 135
(pk 7 27 0x2e6132fb1eedef3fd6edf60572ad65c2ebf651aee7a18234f65a33c89def019b426fe1e688ef905944746cbb9e9aa1b4e614b29d0d8e9252bde35c542686b9cc265f5863c3f20249e07762a35dce5d588d82d86bf12b2ea266fac9773ac4b7d7852062a90a6a35d940e677bcdafadce57ac46e01aedce5b2eec48e29db)
(pk 9 30 0x7e5a9c52e5b5ca8c5adfa9cef5d92e87b32db6c2b9e56a0dcff9c5a999ae5faf86b01922efa8fc277a8fc7711f9e2d46e0dd7e623639e849700d6b965d99286185f491dee6e2c50a8c1d9918b1dd794827774e4ba5820b884c061bb2d0c77f3866ee84b530ae53a5df909d135225d19284a66f7a6aa236d0afcea65c4df2861b2c971ac6e09d18a91879011365a18ee0fd766d25dfa5f298e08913ea1b9abc4ba3bf388e0118818e4ff3bec773c46908d7653ffac3a88f88975b03812da01358d70cebb612f5e431bd09b7e423a32d5fc431180c6d1bb2c9af3a256e50a9790096c975ca74270d06e340106e751b37c37a5e840650b48376b28619968d52fac67ce09a89a4c2e2f25d25cb70d1fdfe315c8b802f673a9d7eb94359677c11ad52e6f8a8d776151b129fd8e86324b5085e69761f5685dfcec0bc97c1da9708e37651ae17743cff58036fbf9df0f7d3ddf3ce7cb0274e5f868d219b4262f81a5897126a40ee75bdd8ee7f3d8d8a153b09fc961b168e4af0b90574cabb1869cbaf225cd46836542f72bf2d74943a3b1))))))
(br 112
(br 136
(br 135
(br 166
(pk 8 30 0x2a814a097727de2f435bb4ddd4525bac1ec0acfa241e2ab777d9626a5e1dcf294078f37ca576cab492f7cf355d24b25e0f4e12fb5cd8fb02b3cea8c59df31f87129cf5522a3e566ff11df2fbf8be38c7a6a1952b73a7b16e47cae52dc8e155c2cb0a9823471da6523f678474f0e816b3c4205afb1fd6e0e3f6bfef17ddf0aa0eb70e9061c8f5db2b3855d4fe8f1379a2fc563e7b379cf6fcec937a38857c5d308573604df653bee927a1ddd34e88cfffbde4f7a5882cf07875973e2197c4595572925eb4b91f9f5dcd8c0e0b3daed51d456e5427d2fb1aedac5f0caaa76bb5df645f17e7d04faa77c6a956585cc7f8a1c6f44a2a76bbbf37c19bb97805c94ff24d7117905fc7bff4747f193db2caa9f129773179bda7)
(br 167
(pk 8 28 0xa29d95e5f2e10faf5c7f58f9f4be169b4e68e1da30307d14f13ef549f8ecc2109d41cf7afb1709dfbb89fa735e35a7d8e108c594ebea28f7f11f03a047f239953ece4d6391f9504448520f4f31e889e1668e9d8d7338d76e177d03ae8c0b8f1d958fba99bea3b484d53f87416239849f8ab929ca85c21f20526bcaa287088e10a9c3b4efa7ccefe253542ea266c73e81d5e5d29fcf11fc47453753e37)
(br 161
(pk 7 25 0x2fcb5c7bd1da2d4e87e3cf98f3b27def9a8c727bd1456a4526325156cb3af49af9b2b55ff6745e578eb5d8f93f0f13edc9f659a88e63f1191118f3e878cafc466c509422d940e6fb9ee25667d7d1240a770ca4a7531c83bf3f4ef26711d6d7876ae65f65db3a9363a683e4fecbab897ac23219d06fc0e6cdb81f868b19d59c6bb4fa3de5726a88e1095c57f3a4cc0e522237)
(br 165
(pk 8 29 0x2738b3fddd56a1d0f1af26fb37d18d67add268917a2d95c814ec272685412d5d292ced5144870aed7d16ac28b1160e44f57911c0769f13ca76529fe2386fdd1176e28efe7b064c78635ad4ba4f45f192558ab9663a7d7222b04355b86e92c094a52e374815fe6fb890243bfb2e3c338ff7f748cf3d95d6088e1ba3b41eee8fe0e4785a494ab7512b4fb2f2c7cf9bca67f8bc81498d79b857715fd551db163056e44f3d679df2923c65ef84c4ad91df22d67a70b635632736322e7ceb341947aae260e529e7741145b75269c2026ddac5a4e484e8123e7627859ed3be6c7efa084dc0e22ca934d4768b1df44ae31754156b168b7186462c9fe93e77dcf6f8b7eb962dd16fe14a2dd4ba5bb9ee2dbea3c444cfba94a769317add775c21129edd71110ef9a7)
(br 155
(pk 5 25 0x29c262ee55cc6b81e1a6c789c7225330b94aea229a8ab645e677d7bdc66587)
(br 110
(pk 4 13 0x11e9d81c3a459f331ae83c47295b210bde87)
(br 78
(pk 7 39 0x77f1f2985464912be44aecaecb1391eb85b24dcae19a3adaf11d9d56837d394fcf39fc11eb7840b2711ce7b4743d5a0774b3aac677e0f39e7777449552bd63be3e65478ee64bec3b40bbd54e11f422f6649049b97d44273170ca7ca24d3a3ce7afab199ff484473477be22e884eefa1e28e3baee0f1cf875ae9658928b5ea88ee2c60a70b2c59f21884a37333acf2945e9abde5287)
(pk 9 28 0xa3fcfaed7c9d3594d262a551fc82072505af9f33cc816c15dc41c7c0a7ffd84f0f458fa4fa0a2cbe8fe32e10bfd7c1e0fe8b4141e3ffee50417f2e9856e5789d07a3c7f9be35154597cb8648e3458293e8fa4db175a35d95d962e8abf11d1df6fc62ba2e5763ce8e14f69f5b845f28e747908ef8e9f545c4be1d4d09828d3bf1384c3a9a2e3842a4b3ebbadc6545a3d45b2fe2fe89fc5595dfb5ebb8c1205c07aa3b1f3be0ea3ed528976ae97e4a5fb58c7921f65829aa7d5358993eaf3bef7c458eadd043fdcf9a73df11682094aa1ef2fa8ed25fb1bdfcca4e3fe74415f1aead9d9f51e3105129ad7251bf793542111c69b2a42410bd39cf0b44a8be9246a4772c6bd5582ba6165adca2812749f8794f770426b9d9fc6bb1f8a26a9f77505679df2950ee235cdf1ef2ee82132f94a1da2397d82d1eb74517d1e5502fef240f03ba80ee2b71ae8a8f970b2bab))))))))
(br 139
(br 163
(pk 5 13 0x27cbf8ae33f9527add44bf5272873db4c3f65c9dfa665f8b8729711)
(br 158
(pk 8 38 0x17dc11f8c55acb937358dec7dcf5da1e28be5e127262dfaeeb9804aabd14ace2e93f7327a2816a53162385e27458c6f3aa56012aaf4bb43cf88e675dd735c25ef74bf07604bf41e1822bd70794a4eb3d966a5f663a6b649ebf77ce2316df00b164cec877f1aecae2b3f97d805735dd7e6fb8d7a8100de7cbb0793b2afcfe8a9db2bfbc6ccd3d970b2eeafa4d5520fbbb2b9372dc66987d3b5f95)
(pk 9 30 0x7f1542b1d975b954ce62ad2e83e1337db37724afa88acfe828f062ae289f1f9ad3559fdf44bb390f776574ed4f9457e44fab1585eae7897098dcf2c0b8decea47d39144d97039c60d67caa5f6ca8f9a53e570844b8081f526574fc393f730dcce0de760ae7a79949715bfa28fcf6cba9c02648b5f97e4f75498cb821aa0f1f8b77f20bab4ca687a4c3509a2c024dd968f13d8e935f95997d3756529a764e657b23c172b83a1ae04273fb28be3b329ff8c4fc9a22893a49fc3e1fed71bceaa7085545cf89f0e8df64fb5977c37f3c5e05cdd5a27b2c8fa92fc57b4e7cc2390083e9d937499edac73dac8c6ea8b5fb631bcfeb5c4f0a44af1e4913ae10d79e67dc7c435a7beb8c4ea74e7473eadde426fe53ced1ecb07c4768fe511745be0593d0e2390e3ad90846e4fb281cce7f7edc6a25f61bb8bca5ef45ddf9d5f68bfcb24a6ad8f3aafc891f96324fb7c9f329168ed26b9b9f1e7f710dc4732b7dfb65de93ea45ff78d9718f35cd1be9f04c7227257532ef58e19498f1fd4aa839bf26912f28a48fd95cba2277cce9ae2ac0fbc81f8a974b)))
(br 119
(br 116
(pk 7 28 0x11e824d9888b0350cd71e0126e32bb1891e96b3cdfa77bd14ef95a6cbef28ae6a6a8bd1babb2487568d44cf91e2b9f4b9153e3766cd53aaa289ea11f20a358f8d76b0988adca5146bcc220def193e4722823c79ad9d4ec8268e754efaf577eb17692e566b26e149752ed57cf870adc7566df5fd)
(br 68
(pk 3 4 0xeb07a7bde8779)
(br 44
(pk 6 17 0xa544d62523c4c9729ee47b2a329a38c53e6f877671c2e04c2e47ca5722bb2615f11fb731f8cacaf3aa23bdf)
(br 171
(pk 6 22 0xb9904655a9e9aadca6549727c9fd94dafadaf27d7093f7727da393795d1ec7cbec6b9be6c84c9ec70bbefd626957f)
(br 92
(pk 7 28 0x7dac6ca8b156c5af551d94a7b3ec692ebd3663d6791de056eeac7d95c814ec4f950a93d75679c66ea5db9ff37089fb215b71823763b4d42a4f29331829aacf8f63e5eb65043594f67fcc0ec586497a6315fd42e9ac397b4d45d2726fb2fa5eee7fd9d25dd5c6c7f2d391ed971dcc6b94e23f64ee37af5d66c8f0ee829b7f23b547359756ee36f8ba6b7d71af7eb)
(pk 9 30 0x23d3fb24f89adc8171ae42e2249f3eba159b0749fd4d9239e44598aed207ba93e9e1ff1476c5acf3d93a4ba6fe9c115fac29c7aec6526252b78c2b16dd8f30a98caf5bbaf12c1e754d95c22f82c4a44f1c332bd91ef2ca9717c1662493a3a5c8639ff1af41e7b29fd1bee322c04651eb247caf00937c70999ff458ba114492e8fca1327b7535720ec9b92e57b3a3112e388fca4f099aa0d2e59ff1bbe4c3079d7a908b6583dbe6cdb8e7b3fff44f7546cb75fef402d1f578d75b9be7fea1bcd66c952e19b16fc67549a65b215378eebb3f904f59701eef85676128838e2c5a4213290b9fdc6b77d3be6b2f21d4dbb5e0597a0a6380729485ceff01e3b9be76bc2bf42afeea5ccd88b9dadf81e1aa9fbd13f8cc7f29fceabe132915f72412dd7227d3cefb213f8c1a2dfebed13fa858414f3ab59fc62dd38c71bbe9e7f3591af0e12bc823a35b2a7cff1e38d3ce8e1d5da3d949c651db1f75484167f35573e40feef8ea3e6ab7fdfa7))))))
(br 81
(pk 0 0 0x0)
(br 177
(pk 8 29 0x22cd99d969a8d70d4a54f9146b9fcbe97657ed5a2f37ccbfac8b21df93e4d87794d9912e810090ec719ebbadca525d15ec4d323fa9b2c9da5d7e5223a6ef4faee42699870ff369d25d541ed96bb7a55354df31dfc18def14513d0db252c73344a28df3e75639545eb3ca594ba9712e5eb54069ce20dcfcfed95cab08957f115f35b24593f972e90458b38b54abf927948bb7e1bae4a85fb39595465d61c61e2714b88e35c4f578c7671d2fdc46f2b451f94902c09be555c2921b883729f791085)
(br 103
(pk 7 22 0x389173e32bb3fae4ba4bfd1dc0d023e5ef7a97a9fd94915e5d1dd1a6ebeb7522e2831fac76592e410ddf59a39ed65752a5ebd862796771563099df586e4119ee573179a39ed159a22c7e9db1d25f54e8a2a7de37e140ee351)
(br 115
(br 116
(pk 7 19 0x3265d3e54dbde015d8894d9b551ae5dfa39332084f7ecb00bde8911e7ceaf627caa6a88e61755b8d7278d21c50ebef9f15f36615b8d71062ab10e22d0c9d3b11c6b8e8dcbf0dc1b8c5355cd42fe54f88e10a42393548217308bece1baae2e98447338bc83120ea94b88213b4c62ead975cf640a7686bac72b2a86e35feb)
(pk 9 33 0x7be2732cb32efc19bd5d2f570926cf26cbadf0661952feec13cdaecbc4f5bc526c4e8ecaf63ae437aea485e7c5d6c8084ffab7330baaeb9292ea5c927b00acf37d7a3ba0f3be2a7be6aa5c2eb9f22aafd7a8b13eba77ddaf303351df0adbbf9869c36572522b4ef2dd5cc370b9aafaf7c31b711f2ef55ff03c4d92e7b468057a25e1d355cdef3dfca9e8afacfe1bae4df30874ba76be760ad3a0453ec85d8eb92bd6ebf7b4473471fcfa4ec7dfb156ec559b09d3a9a4d9793f0797aa62a9927c6404bd4fa4c172727c317a8b4fb2cb84ba83d0edf13deccb7bd3f9445cd46b8aa7f4337feb31d0f2b887bd2aa0435e529a864f63af52ece43486dcc451cdd3543fe17d5cea9ed25a69a4dcdcfa97330b8d379035cf3aac24a5d8eb25402cb374970ed57b1c210fe5e47117351ae12e2abd57a427b22e1c35ece1521d57eb033365e5eb1c4abb4dd00b64a54d5e5762afe23b7c12f344afad5ecb88e8d6582e216c99cf8d5bf10c567dd451cf6b71ae4bae832553563a342f4b9167f1293f7f1788af204472fae4baab9ed6c8428a83c3a87650acda7c37365049bb77927ab))
(pk 7 23 0x9efa1fc1cab2dfb0082c87b94ed12a738e19b273fea763bba93763e2fd39f5fc4fe329dc52d968913e18fe0227f9551c55a1b8cea3f619046b8050e8b13e9d8e1aaee9b5685da6cb0ccca51aef79952c553b8de4d80a1c37bf1955cd4562a83c86814ec8b53afc9c515645a9d76b94dc5))))))))
(br 151
(br 135
(pk 9 40 0xb1e5ff415dd27cf153335853902bba1e0b7475eb8c38f26e37aec3520560aee6b74a1e8b25a4c4fcf1d59e35d5acae9c219a5ac629c4768cb8f5ea90e3155a603d678d76578fbd57523d62be4789c459673ef4bd24f615114d2fb774b84c078768c10847f0513aeee963e5288a6bbea21155db29ac75dd8f9708c141e82b3d38595cce07560a81d455a9d25d46b9efde0d7bfba95a6a2acb71453dc397a34e1af487b3b8a4d440efeea1528e603c45e574e14d49773017150d7b1d883d1ec75232cb2e16573befd9ed0d6263854d1bce2acc7877bcce1507276b6bd077bb9ad3b7527a4d3cd8c72a138a5965ac7bea695c517580f22f1af48b95def4e12793869c6ba3e3bef794ecb9b39f1e35f0222c67871b818bf97c5d45ac10d596d8b05addef21d02caef23fad95e6bc8fa76a235c960cc7b6363e4b7ec5ee3207a3b747147059625544beea93301e9b1395f4edf)
(br 123
(pk 8 30 0x3f822ef8ee9ab2b94a87154e100a34976045e1453c3e339e7f933e8582b6fd425e9cba255eaae635c160e23c2a3e00fd6e79751efe5a97d0f4d45e927592e529168700aee931fc76980f6574e125b7cfa5f431fe9e6c75bd2f9edc686aba6a411fe9db22fb923cd60b1b81d2f73fde26fa9d6e4ef9f596a25084169bc6fa1b9d51714498f29c5619be4ba6d721ba7414a82693642c69f7ba8eb47c1d856ddfc4b8dce30ec380b2ebaddd750e95e1aa1e68274975a6b2ba0f37c5467a3d0c979b016bb354b50ea4bdfb22ffd4f084b73f9b26613cd9b204161b839efba877eb1021bb3ab)
(br 119
(pk 8 23 0x49a7de8cf3d14bef25cfd3be1168f5da6bcf0ed5eaa2a92748f0af788e21c52a1dfcd51c96ae0a6a35d95c811ff3d587f794edc122c5b8bcf5395035efeeb511f8a3dcd1d9f4fa1781097758ade62a9c6ba3e190c5fc52ab17fde2d9512e3dc125de40b166c21e3c3fded3f3cefa295a9d7bc548f8434d7f7591f5623f1da8851f023f5d15ab435f124b009adb1aec6f5126ee6869a92e21ceb7f294b8525463c4726caaee15f2df3e8aab5609fddd2b24b159fa1feb)
(pk 9 27 0x6c8a5b99b4ecce35cba751b8e7ab4da79f7eb1586e9d89c964ba6cff14275e92fc42a4f6c92e7f0addd447e8a9d92d6a154dafb0373fc3c798e4b904ce1b90e9e4b7d65dc3725a6e28ad6a6bf78697f43a2c29bd49baa6cbb956c66b47d38c77d2923cfcce1fc85591fa671e08de7d7121ab1ebbbc23baaee08ded344bdb2e38fd11ff59f66e29f59cc78927a76704045dab75979150fa67f3ad363f565266cba24ce1b8ee1bff58a86e9bd926ceb3fcde4f9a364a46bb1cbb75ab1d682b94ec8f3f0bbab2f988de4f5d33c313ceb711a6b9cd9595d93f1c5f9dbe98ecead6c8acef9fef78ee5f3f55d12cbf522a2c7855976340fdf4cf37349b8afb456d5794765f17905124f6043f1b9f6ae7d7594a1a5cd915a5e6286e09f53e9cb91df09d13374e5a97c5eab90f5ab721a6c784b6b8af79c726d3d9731cfc8f1b9f548efa5c47c45a1d3bcb7c8f35ef4283f4dc792e9d))))
(br 116
(br 172
(pk 6 17 0x13e2de7d70874a526d93493a1b83e07c9a0f9bd7ebb4306e9d21f1a2a2c5f7363abf5befd6890091f295ef274af0e91e6f855b8d70dc86272b9f26d8e92e3b99122647)
(br 176
(pk 8 31 0x24c7a1ebb73f1c9b15aea6aa75db9fb23e95c918a3c979f073d1daa56a242b8b163916ebbb277def8632165cd64d50867fa391ef70a2b1866cbc4ba254e77d1e15cf8aedcd9890fb2e2f4d984d7839d913ebe2ffa6147a0825e7d1a2f65d76fc6e87b753de3c3e908420b27efcefa345dfaa261fac4b27d592e7d6af18dd23fa92c651a566b25d7ee3220092c8f3d842bf0a8b2fcaf658c9585d3645889ac9df085f5d66863d120cf87085c6bcc27d9b187eb114d5209d5847611315b49d4bb3dca4977e6100806afab2fdacad17558d74d567804f65c2e79ef1e47afd2e25a2d6a02ab478b57b91e624b948bb7bdf9f5a4d6370b52ea182afdcf298f36505f4bf2f22dc69d)
(pk 9 29 0x8d5fa496a1799638fb3ff58506ffa1f189be13cd977192d5f5902e7a4f2805967d68dbb26d5a83d967b195d94af807c9cb59f4daa8bd63ad4c2551304eb5e319ff4dab0156acb1bd7a9b71949d55cd126f5a49d0cef61ae1bab4db2c199b24d24da7432cbbf0c93aaa5f89b8d7a3db1f5a9171e4d53b3fdef65225359c814793e0ce559dbba166efc2bb76f9369d17f96ec6fe57137d9ae448dd2e63853385c45f477659df5f8c90293188b77fa3c62f7a5c47deb3a5232cbea13005d56a5ea5bf620a4a4f8cbd03e82cb43ad0ef8df7a312d79e1031f77942d416303f5a27009564bae87b2d1ec7431925cbb8c4972e97ceb21bd16d92a8bc65cf24c78735a1bc046cbd92e325556c321fec28b5130e47f89ef4bba5c1607519a23d6a4ba5cf802c325a8a1d12e781b1e77c02272f84f2a7489014c948050e6b34b2ef4bba8cf814c4cb24a74d6909a41607bf17867fab735baa5c3046183cbed96e78ab24f69f9b367192f35a7)))
(br 101
(br 166
(pk 9 30 0x7595977a74956aecdc2faca77f9ba2af219fea747f25cff3ae1853c898ae88179cfb145faeef29731fa39eecbadd142ed973d7675cf85ee74faedcb1272ef42f2d81d3ebd458d13a159a8a4b82c0ea2678f177b2447d9f69358aa2a9abd5bafd1bd44f12eef8a51ab0eac75c79849f8a45e729d04eab84a76b1546b22de7febeb453f9bf44a3c0f28a2b548a931e455c27bebb58e518f46b5944975be573da12e555fa71f5fef9c415b2a21bbe4def49f209542a9d0350e8a2aa78ab4ebd1598a34974482b44bd75a9dadcedd1fc54558f73af51a57e43e13a5f137918afd1bc4539c5f4d52abe10554fb767f27d83b1781efc43c9bb93fd435e4394ff4f735a08c5d4c38f994a79ff217d555abb4f0a8b74bfef4cca96017272de93e4be58f24127847672ab13ae7a7d1dbc9fe925282d6e20d125b2e3c92a77bc7fce85e578fa1dd51e5632a6cad82b1f9cea2a1ff263c0aece2a14965dd386b3fd9d440a72fa69bf02ac1bb8ce41c739c7686261233454735859848fa25b12867a3d0471cb2f1ba05f11123f6e73d2c25c7bcb9efe1792d5acb05279b3269ca217f943f391e43aae97bb89a9735a4d25df8bf7)
(br 161
(pk 8 27 0x17cb51593e77d6afe56e5178e5b2ad53c5529a6074ecd3ef0fead9a24e9e35ccad712e153954df17cd48a454ba7e1e6392e6f9557b2627b8eec71c538ef64a18be8a8683def4d5121b8f5baf755f998bd3e8b38dc4e344bf95525d786e86450fa745d8576c9add7b2dfb3de2a48f2fbd39587cd3bf8f11ee37bd3e7fba4be253365954afa99c9d71133a9769d92e1f8d113f73472b716c91097bd4f97a8b4793a8d027d55a186afdcb59be13acfbb1c0fc93fc9d2489b2cb5432be7)
(pk 9 28 0x134bc2fca1da47c3b9e196492e4ea3e9defe312e3712eeb09d37c2aa97c0b1a53954040f8ff2a01658eb0a877dd5b3e1049e166aa7caa7fe732c77caa341f47bdff585ac691a18db8e7eb29ed12e821bbeb27f2e7d65d6ea713659c67f30916e7cd3ebf22246f129d96caac6b72786ff73ee9d1f5d614e28d65c149d12e6f0109e9716a0a75cf9df3ee9d24dfcbb8dcfbc44421efd05adcf5b916cb97855f5f38664eba86e97498fe2b8970a25c05d788a483ee7099166b8f01fd3209f57d6ecbb2dc49d118665c149d7ddce8fd98abd135c6eebdf43155cb2c2120bde23e0e677f278ce37478fe3567c75553dc5d61365ae4e2c2b74d5ef38c1e3fc78eb0720486372091ecfcf06e8f25cdf23f95cf23ac9720507c399f2972415b513ee5ab28d70dc824f4346835eeb0f8581aceb4f0efd02e68d7a18ddef6c8dd7f711fdaa20f932bdcd1e4fb7f9c059a67514371a34443a7f3bef7a3c1ffac4f8a92e9e6a81aa7c9dd35bbac81e35e3ac631e69f917d1f3f8feb69a8b5cae23e813e91e5bfba682b9e827d1b8b77fe77d62d43765cb0d383fee4789827f5f1151caa7d6e2752e7f4d481717d6cb5c9043777e2ab)))
(br 91
(br 171
(br 140
(pk 8 28 0xfbb26b7925dc11ad74628f1ac6a933daec5d1af0351af7d0f8eb9c3908e3b361ba82dc20e85a88c4e7f9c702faa342e0724914527498c5c67b00a3dfb19ebb12a8816e46f46aae22070b92fa65ca3c2f9630f13eb48492950e8f499ff36e4624dd5746972d2ea071a3a34cffa98cdd11c4a5d5d8e8d2ce94a9e34e597db21ad6c8972144f8e8bd88d21a3843342b642b8dcab8ca9babb6473636e451bf252c13d15378e37a343e925db492e22177186e9d)
(pk 9 30 0x32d882a7c824eab196afb9749cf61bb2d8f8d702b6437675fdf5a1dc62210aae2eefa554785e27d691d1e0f085f580f95c2a327b050ea7aeeea5283fddd368f87e20ebeba22da092e686bc5127904d55b9b0cbdb2c83e7caf63e35d0e1b81ffac21491309f072d874abeb301e9c22386e1d60f1882bee239aca96c07d92e6c4c21d7965cd855d5087de34ce3f59ecdd20a8a70954084be8e098b59fe27b974a3f468f94fad6c4fbf851a7c4eab7347d61f1179182fa2a0b6fb028b75b47a0f18b797f40f6593a2f8b7f7410bbd72e10092e5f09adc9d75356c473f4cb558a7df45d58bea7496cb20fb718ef2efa3d7aa01e03c4bfac474f3825b38c792caf1ae274392f95c378a0ba8b8e2bfe87cd512ed21b9f41cea9d31eae22bea74eab534714728b556e260983fb2639885c578bb4e89fdc579126f17909ec48a9b5b22936faaf6c8502be835c75b8753e05fd9549735935a4264ea89156a45fb8eab57df8c5b220d0d7774df2dddd9b7bcfec74789d8b0fce1c4d7bf91e824f67))
(br 161
(pk 7 21 0xfc7bee926f86e6974b2caa53a1e37ba5966f8e56bd4ea44a79f3ee5e4db1d35278889e2f7b8c441d8f4b9c71a4d27afd4512e34688b9c4c5d0e7f1c55dbf6e92297fdc970e56a495516bce6f8df131be458f9b0dd3a1c914972fd1ff755c37ea55448971d38e49d6345ebe275d634c4e4dbdd9d4dea37cd94e875f5a34ff248a5ecb25cd3e7b1)
(br 143
(pk 7 28 0x22b3ac52e2722abd4444b52c43e77def1c6fcbd8122bdfcf155f7458722809ddfa4dfec8f43b7c5b7f8a512f15d6651312e926f8ab2d628fa70924b9fc6be9c0e8f052d99c4ee33647f3c6f80b4c555399c029e75a1cc84ec7c555fb65becb25c4515627f9ff9d1a45b8c37)
(br 163
(pk 6 17 0x1b88b622ffe8565d1216b70382951ee4426e39f38c82f2a235fd050f9c6470eb9f5d02f1042e3261d026544eaa15712f)
(br 172
(pk 8 30 0x4ba88abf47d0b24331e47e58884cd275c0bf7ee1bf1f1f42d8a2cd805fb3651c9b0b09dfc3718fa2852d7eb204311947a8aa387082d7e1323fee5d2d7882a53b2e418acbeba4adcfac8254b657bee8a83db25fb75e447370b2ecb9b1470b9f58dc7dcf599b4f8a3a70f111297b70a450b2044b8e8b644bc5fcd87440fe29a9fcbed734784d3e2a5ab545503b240d3546f7d712e853491f76fac0a64bbcb2d48bf70dfa89f47b67318af45fa3ef98c81cdf64df7085e4e31f2f8723dd67f0dc47ddb31fd6017f9162c7ebe3)
(br 183
(pk 3 4 0x1c5f5a9d265b)
(br 87
(pk 8 30 0xb11ac3e7594a695dc462ac572c7d0e7f207ba4df0e92669264e37f2dc4b90a558f03ef61f54debbb89864a4ae7fa1e2719e933f889a5634e0bbc957b82b713b2def2d50f1f757bac88a3d9535057138c767f9f2052637c6f24cfb2cc78f35aae23cd7269f490fa427d7dd9610a1cce075ddc61e451ae3d21b13ebd91e44b5d35a66d2e588b60a1373c9ee92ea7d263d7efaf79554e186293c974399dc4e7cfbde4dd39021d13fdc8b964596a4dbddd88f2a07713be529fd96f261289adcf657085260a4096dc62bde6e10efd64534a3c262245fb8426726b1f2e875a667514793c4be54d44ebb3fd381c2aafbac8b7d6872d4f66437)
(br 66
(pk 7 22 0x7d03e27194d4a8ffc48163e1c91e1f03e3a71922738cd0e44c9aaa3dad897b1658ce252c11899f88afbb42dd827fbba754dd18bcdc85c13b7e8b63b48f5883b73a32eb3ed5c2f7b0b36a72f0388b88c975f707cbe5a9bee784eaa459c68937a62682dfa78972d72c4b809ee4c7ddc41f479542a140fc39d649a702e591e934b84c0a9a0513c7d8cd80481bb)
(pk 9 30 0xb717cfba5d622227bdf5c2a14bb7f162554a1ed24a8884d63771765eebd264c01676973aff72ab77165d263cfb960117f18d67baf49a3c9e0fac42bca88efa83d3f94b7626127a1eb72c668e4269222cbb2c8f5d9fc9738957d2de0f4f8502c3f3626feef65886f4bafcf6eb0571b93ee2589ec2fd60cc6ff49beb1c9ed133b73c2aebeba4b2ed626f88279b0e13f86e9f3dcb5bf108825b38bfa0412e578d56ff7493d9f43ecbb2c5ff5e684c0ffd7447be7cbfe25a80c53ee27f649e35ef79df0f95447713ebee14ce01658e9763e9d1f8cda1ebb358d7a5c51c5535cf039a4024d8df1785b126f2c2647ad4d90f817eb0bd1ef625d030e45996150a82b74eb5896d262c19f5dc61e25825e17c2c985efe05aba4222517dc3f360766c9be21649b8e5a5c8173c2fcd8e535653fd0e933642a1e5a9f6684c8b65bd8ff454d43c26cb2d48173d3549012ae8ae796ab13d874bed679be9aa4b289cb5e4091601bb32c7d3893157ae179b13888bca7208f5a6a9227bf38c7a69d6013d84b9545f156fcab4cbf9a2d8866d3509e3cfe1ba7cd97b3ebaca7010a5fb8fd65fad50e4599)))))))))
(br 115
(pk 0 0 0x0)
(br 161
(br 140
(pk 5 9 0x1c7153b2416ad8e539ae69631e35a5d5a9371)
(br 108
(pk 6 18 0x69b9d6af7e696d248aac07b5cd2252696ab7c7116ffeb14706628988a269d072fb9a51f34264ea8b4daa3cfdd0d266c9f8d11)
(pk 9 31 0xea126ae28acc971e39c6fb8bd1f76878e70f8de6fa7645a9d7fe1872bffd8c71cfeb143ed2e929c03f1fd75da4b644a2bdceac8fbf43c5f156a31fa8c756af69a181cce9701f392db2ec75b9a4f77d503bee01e430dc667099116a2bfbcd04da7dd7a3cbed21a77bc3e5a9df147ea16b45d5aa5175ff6e92b29d027b842455b0388e674df7c6cba87c3703ba54aef7c86eb34ac74719aa15c26ad2a8bde57f26244f87c271a538ba5aaec973dfb92bc374ec8b53a7c478a9b3ab54563a6726c1d7f62493be7fa6ae97ed967f49b8c9f12dfad46387dad6ed943dfb3bee338e488e2f5dd9714515a9c8739738e248b0c28ad7ab4cadcb1324dc6fad1e9f0dc4928c79ee23974df5aa1b8c727fad325c9f7c79a3a87c22c6e9f3f9beb51ca6a1f3865144a2399de4375b81d96d929efcadfbb9c5ed2479442b96a2511caae9c70991e2a9be09bfa3f8dd22aad4ca1b9c37155946f459b073ce5e9d0252d69efc3773a7d6e9a9713b1a5393a2f25c4ea6c7b9d1a86bdb11df10e9d3e9c2e7bc86e8b1d05dc7515b1df3fa4d95d1fb22dae17508fce32c54e13eb9ab9f0788afee788e5c36e1b8fe0e56baa6576f97d8eea0f9c2e79df9f33ab0b)))
(pk 9 33 0xca65a747eddcec7d35144ab9484212de89efd42ac25173cd656b82ceb478425b30baa077ab5447d17bd1421739ed5b96dd6447e9fd630dcc63f53ad5a63d395a079a38d791a820bb899f15c934fd1c817262b25e34cdd1a46d6aa9d5b197da4caef4931e6389a782b134f26e890baf4f6fa77d262b47937448573de38aceb7f98e4a2bb92f69ce7aaec8ada72b1beb2a8d3be57e43e39d58395687a6b70ae3ac3147a6ab05f523d2e1c9796ef73df7d54537d95cf71c8be4cb75ccec9f01def954973a4c5eac9f4393dd0d5a0857dc9056eb64f8ab9f2e12e2f2d95739fd76e949adc02934e67b10022b873a9d6489c62cf686019f3396dcea71d4aa5d27622f5e9558ead0eddcb14685efc3569d0e157ae1d4d30ba40e579518a4c550ebae4dd8e7fa2f395b7732bf97e554b95a87bd3af8f27ec413c0f5ab19f7b0adb8e7cf8168a254d2a7b84234d118f4ebf5134aed344a9e3dddf11c2ab6207bfaee5dc9816155b8f16c9fa64f9579c5d93dec77a8af2d84b95b126f39b282f26757f771))))))))
(br 167
(br 97
(br 135
(br 119
(pk 8 30 0x9b0da6a8f1ed3a760a47c1268e46107aa6824dff7c473ddd727816fcf6816bfbbae0ae60691a6c473dc9da9cdfeaebf906c4279a211ae936ac9be7137156db64d96c5ab92b756d06d6ee08e5442b4edb2ebe82afdde3cad4aca77b4b985521b66d6e2e91a882cccd63a1e6e69db65d1eb0ebdebfe5613cf54eebc5bceb71156ab95229664fa3c64ccba87810b56d76bf4b)
(br 113
(pk 8 23 0x2e6c9e41204ebcea2578740e1b9de8a5d3389e3095b8c9eebc3977b9d45d70b02fa8afde9625a286e24b90a8716a38e98b5a70915f57d529c945a9e8123a04f03d1e2e853394e17abbb0bcacd25d71a251ebb4b3318734e0a1d339df7186d94825dd2bbba2a8ad64faad35da1a0d2eea7169fe0d4243dee99d3609dbe45e4da0aee4a9a8e96fe59eaf2771d821c0b3777483d4821086a8af7a1cafb926ee627024833e4ef29c4e254e30eef21c6e69a9c6c1aa9c730d0ef1b53a79a64d9de1b3fb592ec2fe9a6109fe2d0b95e7b4a5c0f44bbec0d2583837434c20b5381c742725a6cfe169fee53e0779670628fa71e89def29169049e1d33d123)
(pk 9 30 0x148b95bc50dda7ca16dae1b937f4ce16df97f0cef2ee7d279fee786871290c6a276286eeeb284ec3272b6d19d3712452e89d3e1b8b4e2613dc5a435d7bc470c6868acf50d8369e12c485a4f2e7c437fa38c37743ab3c4e4f36f045d368b572216521b3918babb94edaa4294fc65fa59ac122d2d84314f73bcd64de98bfd3449de14a7ee8d2bb4b2b38a9388288c21ef59a60dd3e8c652aee9b43e2f04a74f08c9e1082c2d338a6fbc2275b4d64b2709f1536a74ffbc52ce5fa297f367fe709c9d53b1f3f8d9360d91dcca70c59529d67c5249193d77248d90f34af958d64551edaebf8c1e8a8c97c28aa5f712de9a1a7f85b253e6b738f5b8c16bfe4b862aec2335faf5d79686e2520b8c17f7c9367222baf0597c4a2f8cd360d2a66356a5778453123df53c453774338fd36f913adc121d11d103d87157bd14627790420d9f725bc792c4b2523d36bb085ef5dd148692855219c2ad74f92c169e6d09eb7d852590558dc65aa29591c9acffceebc0eb044efbb67b)))
(br 125
(br 105
(pk 6 16 0x16a7fc5f49e4b332efa9775f097d43e4d888ee5aaec6ca37a38fd15c7c11a113a4bbc5f7d4e87b0c5c8ac513f28f58f5770ae2d274ef13acda6bb438f)
(br 99
(pk 8 23 0x5dc7ebb37dce925d9eab5dc56f39da2bb93ca699d3b9f104744f0f9de2279e344661e918fcdf0dc06af857cd563bfc9768ff8857052f05b4457e42b93a0f93dac5dc8caef427bbc7e072f85705a10f4cdf69afa976035131e744dc3b495cbbc92ee58c64393ffc26745e2783456b507dc5a639dbe7ef08cd8245119377843a7b655f1770a9d08cac2f9a7783ee2325d2fb225d85ecc5f230e74d6b9ff0f06c46565fbd22b293a0f9feceaecac9e4ddacb061887af95d0ab201c6ea2f7c3d77b89d6f25c837e5c66c073b8361b89cfc1b3bcaef4239d54ecba610d646fef8f6ca674d93d3e6bddd4762b35c2f8df1f0ac306c7b762fbf918079a866b33e7030f10d83ef2ac7e1d9b328dc75bdcba0d8e138f399c1b838377a0741d3c56efeb73)
(pk 9 29 0x434963e90ae0efc937c4f656437119de9a7f9fea23bdac7b564fe0be2ca4351f3891ccc9e35a8ae86eb5190fc8aec3f0f8667e141b6716845d2e2237b2d6df65bed74797b8abb83b1ec1a4f2e63f9a2d4af35a3e4dd30fd35591ec2c564b47fc341b83e0af29acc5648e1869dbe09d77b982a1e47c89b7d81a22059a8b37d4caa7193ad2c513f38c505998ca7975d141eee12bd0ea10ddac8f564a23fe0733af628c341f115d1d60fa78eb6723c0c613ba4fedf63de99a4b549046f79d05b9a1524b507c9d6987626e33cd260785bb9ddc47cf3734f0fd727785cb5275a6f2e2d619dbef9c0630a4e88877cd333585c9d07d37a1058f65a114d1ff8c53c91e0ee69342845fe0f8cfae4ea481f33bbab271159d37581da6a5f55601f56ca893321eb9bdf524d0f49a249a2a4bc2a1076157c7205d8711cfdc53e56f643a79fdce1fd107c7b2d15893d4883b6c6d39a3211a1137a96d94ef37c5a3769cd1c47738468fe267790a4d4bbd1ceb510f35ad482ca758caec3f56bd278462e0b1699d15097c1411050769bc4be4f16a84f66618cc4ae44ab2391461a0abb3fb9cef2585c162d312b9593740abebd5081c7222ba5e0517e8c3)))
(br 119
(br 116
(pk 8 25 0x144161cd1c77caf78a79c7abf11ce7298f64c8f9b77738e1954caac8753918baca6d7b32f921fe93b798a4511a3c4455bf1e935208ffbc816dc3da70ba47440bce08f2ba592493ceac5606be89d24bee335a9dee7c7b7d7195968719691f4ecd1c7a466fafd265511f02539846cb9b6ce7f216dfa76a707436aa539861a880bb6a416fd233a4ff0344f1e11290502dfc59b)
(br 161
(pk 6 15 0x65bdeabba1b2bbca4555f2efc62fc7995cba53f1a3c47432338d26284f657e7561115dead91ee337c5f527beefadcb623974bfeab813023be9efc8fbb)
(br 98
(pk 7 23 0x89753fd76bae56b9430b53c756eb5936f67797ef739c4aa72b23a23b6cbf2222853db6cf75d08a6cb6ca8af7c1d97d4e3943479ee555216c47ea55665f9def7dd72b290b2fe88154cb95123)
(br 197
(pk 8 25 0x6f93e462fddf8ce356ef58add64daaa76158edcca71b3cf5cb627bcd1074ef7470da25d74d0c56d748a3df6de7db0ad45adf54b5332f93cba9af3c13e8557d56daa76d851b40af6954a71b75efc2e4a76be3704babf4d9553ecac475cfa823f23bcaee4faa63be3b1ae6c9b553ed09453c77d74b60ded8bab9bf2881446e73dcdd2dc764f2e96a097a0bf7e8f5d675f2756b085b41605669d9e48c758421d8f042f7137e46c2a77d11f67c33fb360b434488e11db4efb9173f6681656e77d47c6b0d78a0ebab682a6ed875a8b6ae8da3db58c4cc7b5636ed874bbaea68db9aa61d9260a879362a7aaa32c54ddf84f66b626db50e8a0b1e825733076936c69ae8e7d779f6fc77af8ef1b119ae8559)
(pk 8 25 0xf60a051fd4aeb375ef36f9ce7e30c44247b6e682c233694d117a23eeaed36559d8629ab64da282c1b0ae4544b6df9eca6368634d0accdf95d9963c156d2a8942e1c23d18a699f19ba38cb4bdb9434505be63c6e912f82a68acfd2317d7fd70562a6ccd425e91bae7236ad877b69842e9a412aae855eb99a84466da2791e9e47f413bceff199a296c44723fb682a6a9015c65551fa059e96cdd4783193d346d3119a91c8ed394e9246936b3cdd9737a4f23e68836b9be665b23e5d0501abe53cd88e53aa9737e3bcdb421aee4213dcda4f45522eab6df5)))))
(br 121
(br 115
(pk 9 29 0x9cf4a67faec9bb1f6f86ec0a7cfe2d7ea7fbd67682d27cd4f86eb7a769d6ed154bcd1ceaba5f1d79427aab69d6285e55db38c32ec47677f19a9f3f92631b92751d8f93dd79c6dc3f5d225f47eda369de755bca26baab1788e69e563e3b97d126d0760109b31872e9584e7ae7009fc097783b652daa857328ffeb12b8547ffac7db19be01738ee5d299febb862f8561bea4c677a4cebcefbd047bdea2aa7eddcc7d3d2ea185d1266ab8b4649e23804da5f5b8942bf88564eda7d448fd7d8f8636e5b24dde3ad4e9e36e52693d74312f89d12252e8d76536edaaaec017f8ac1afd33b5b50cdd22ac89e2ef505b9a8a5d6dab38d9e1df043f26989b446758045ece156dc9f579125eea6633e505495b4891ea6a873f9fe8a2f33969572f8b5de2a8ce6d3d26f9d3e8a9e08c55d0b4ce3225005ff7a0cf6732aa93dd44bb629da5f7615e2ada20aeb8a7db677fdbf)
(br 143
(pk 6 18 0x4dabe29319650340e8975e1738a27a9c7a61b872e74ed3c668a6757d4496367189de0171df8bfca675103b8b1f43d76ebdd251562b8324ae3865f91)
(br 95
(pk 3 6 0x1343771baf335dabf)
(br 110
(pk 3 4 0x369f8dcd4499f5)
(br 195
(pk 6 17 0x431903b3f0a87788acb372334ee6155386fa47f3bd8469f1a21eaf54fe83ffbd78257077ab3f4aa7221e6cef37cfeca013eb88ae5b27ab3ac9aae12a9)
(pk 9 35 0x3381d69abfeaed3391f1e9fcbf09bfe6e94fd789c4e4825d2d8bffaef02b22dad365511dac589f2ea8fd0576b1561a24f684211e98867db9d4482789292c0d01adde93adb96ea3d788f838aeae129b4b42d66715396ca777a4dd79981cdd17daea58e6875dbbd5215afc820b11dd7ebea96d6e6d3aedbaf04ae0d8ae4f95a6a8afc96b7e275f263aab5266627533a6d1e8da5ad35399bf139e7fe9f6f518c2d073eae6464da93293793176eae9cdca5df66ea4da63b998e7af0b5771232bf3f1b7360fd67fd718c9eaf518c5a7debc1f9e83846ba39cfdb46d666e9487e22bd193375efb4b652116d039dfd43fbf0431dfb3666e35f824babd3bf8857d7dba4c3bfe999292cf5857cd058541ceb7be41754f0f58db3d0c66ab2f5b425892e67e15715f65e9915a7a984d84e86e3cdc17c4ce070e51f6d99d7f698f4ba41513bc232d128affb443cd8b5ef3f8613d073bceb4f34f7c7f29f112c4854c82f9b3f974ea5b7e118bcad124136a7fd295eec618462ab9129710aefaa49a7db3a6b12b63498d18d7ea71d791e90941c2b22868946349a9da2f5f9eb3a8764f2a99863))))))
(br 183
(pk 7 30 0x538f4778d99c3d2d47cd00a250e5d7528b48efe75d8ff14739ba109ed3d9fe77a2bc8886e68dc9f604df0dc12b88baa1cd24e2d40ea40dcf44e8a4d7f43cef5db4c4789d56c7b1735b6d6e4e99446ea8ec6bb02e7538adbe44a745a2b8a115218dd86c373f2f9b6da4b43)
(br 124
(pk 7 23 0xaad1c8235eb93c86cb53558acbd0d53af4a73d9fa1afc89670fd95745d52e24dbde4f2ea9ca761359295b46d7929269fa1f38cd1e9a8baada66d291ae3d16c514fa68916a2a18cefc9d7f0a4b)
(br 115
(br 105
(pk 7 31 0x1efd6d3fc67bc85e8f8c65a77c213dd7333a6a73f92095e7faae3d274ec5ddcb30acae436abbc9fcface6d1e7b49d69c53daf1291f2e87bc46d9f1765aef0cfb70bccf95b6bd1fe4497aae7b99c673dd94dfdb23e19131aefea95cfacc9da6adb084da6fb9d77a62bef4db43553df36d0caa43cfa0b9c368f8f719edcf455224bc7abd2d3f)
(br 209
(pk 8 27 0x34ccd341097d94df3f0fc6c1a80867a41b4fd6303543f13386d948c53e42399db49d13a298d4a83f0d988bb15364da3b4f8f714ce1b0c46e1b4c5de7f0aaff10ce7eb93bf6c0dbdb6fc87adb4f56269ffbc20ab455baed4ae36daeced1dcce17a9168da9eeb0f70e434f4feac67f9c5b47f2d26b29ec8ef43f1985653cc486cd56891dd0f9c30c38c27a7fa6a35d815e86c9b9f3f5c9c572cc373be693c66232381acd2d26ae84a676b9b4bb1c6e6529de4d9e876c3a762958fc78ee1591c779a9c47a3f6f90eba329247cf8469f2e8d715087de16badec6d1a635e1cff6c676f48957c1fc3e517477a6c3512959e23d2f8471bb2a7e2f5)
(br 53
(pk 8 24 0x7e7f1379bca3be2a4cfe4da2f386dca36cda781d8c5baacf33b39c422b188d8669c4f7d538c84fce01bd26f8a247bc603f88f46b9c6289ba94362532deab4ed4ef633bd5762f9e9533a451eb29be7faee7f27a9ceb73f84bd9d8ae6cceb39f0cc023d796741daeead4ee72f9363da6d5aecff0622dfdaf5cd4c53ab960f5c676b9248c66452d4ed94f73aeba3d23e1c2413ffa3bce76d5ba78ac9e2112977125e184dbf4ea2ae83f4127e5edae250ded88f8d333e26eb2b0aed448ff7a5d29d045cfd2e9694eef26c3a121f8bf6c9f345de286e197227df117a31894cc5a15c47792f9eeb713d74ef368f7d2570da1c54ef273f9378fbc21ae1b4f703dd783d27758ce9ca713c63fa3633f26b33226f4c47123ec63861d575bc9df9435e1b15db55)
(pk 9 27 0xff09438f5be5d2dd05813dd7618ae132cf8ac6e11a980ed6b82189438f9d9d598c37218a79de7396994f6a9fc8ad0d52738455b69e4ef1697d15124f1ba9f5b86dcebb3506e36f1335c9048be5fcca9d87b7ae2bb7bc9e56b93bc367fdb1de5d2f8bd814f9fd4ec7d6eb946365119b5e5c46d8636eda2554239d4da075a62757c4563666f69d82523a784712719a4dbbb6dbe9b0dd12db495dc4611dc4f4ba9f5da7b4770ae7e439efe51fa683b2efbc0123faaf9c4ba77b29fd35a387f1b3bd94da75a6978875d3688e7f5c9def24f0c436b93bde49ef49be71edef1076d8f9fc9bee8da5487234d06bcfc6c3f30f387ecc9dfa656da9430d3239a4f3bde423fa86436d21f390d4bde5bed936db1ae1b9f9f5d627e555159362bee599ce1ab6c4eda5d1b49b27277889d1049d4c5d6ddb81d7d048dcba1ae9abd085dd4ee1cfe9f20b2bde46277c4ba35c874dcd0d9c46e7d15cda06f0f946f8bcf6b3d1e35d976cfedf773))))
(pk 9 38 0xe2dbbf1e4bc37fa35a763d68f9b4974a6a879df08f9a9b9bab774bfc8fbb8f4c27dc0f11ae410ddef653f23cacf51c6fce23f2ff6e2875ef73b4d2c5a71454fbe93ed62ab5da6441ea2df8d9de6d21a7791ad4a576533cb63699be3de1bcea897da2bc988a9fc7a45675ce5af181e33d8f9beff4906a3fe09e4cedcc7a8a0bc9b4ca67fa487eb9dd894cdc138927ef505a8ad8d372985de4cc04eeb4d45351ae7fa7d941d7f1556327baa2a4c35a4169ebca896bb30d734e4c7716bdfe7f5a9f49418cfaf39d21c3a933128fda495333bd4538b770fde56b95e77be975d45a036ec4643ba42e5288d368aa692445dd6a1aba59524f0ba98b3a963bcdd21f88aa287a9edb7905d0d23bf2224dedaed7d3f02e624f069781b86c79774d46b9773d2bcba7fa288c6fcfb2b3a8f5cc9b1b31f2a1186d14a552b8f5777053ec9d59b63ed39379d6eb9710dcd62b3f6939d34d652804feca527f94cafc8eeab1b369d6233dde8da47b59269f8a44c386dce4f157bd8f86af0b8232bb86ecea4bea74aa5f))))))))
(br 87
(br 113
(br 124
(pk 7 29 0x533dfa2d53f9508451c81e6e82cb91b50945d1d4984d640d9fd8f950926dd533963e48f29e6f88ba61174ab895e6747c519b5ea3ca75d410a62552b11714df8534e2d3f0b429bd147195fb8def4d9130bc8fdc79c7f2b8a22a94ec3a671dd7212a3ecc6cdd7ae31748fbcd387f7e5cfbc4799e87ac58fa76175f9df53bccd84263edf1ee505428fd4252aa4f)
(br 176
(pk 8 22 0x110ac8b8df5fc39e20f9ec9e3be36da84927acb69842b915779078f72a6c9082783d5bee8943afdc6099f32c5a0f92ccb669b3d8b2935d8ca8412167d515f3d89ce73bfb2a3b4d8fbd19f4ecbb925955f873a34a98131e19bbc551e22b911a7cfef7c8f9b3542a5a7054ce2590a5c846ef16a6ca5c63647a7c1292bb28ddde41647b0a1e294f45a35dc67e0de332aa19f2848c87e32049f1ff2fc2ac567a6ac7c6b8b477fbe43e3c8f53278efca93a7)
(br 215
(pk 9 29 0x16947393549ea72e66c3dc0b4c74738dce54bec7ac09cb4e841ed0e6e1d1e84e5815fc841a549c9debf699ac7fd792ca1bb26db65d1ea84d3778cf724b1fb0866eefa129230a12ab939eba4d0d0e5ec5e91a6c372eae50d75e695fa3d7664037e8e72b9607eb4c9623498caecf63fe5db2dc5264b11a8624a10f4debb8adec81e2bcb28947b307a57242b9237b12c45cfac086ee71f996fa59434f689490e6fd1e447916527ce5d513bc64cc7e33d09772452e7b10fefcdb4b0ac89be1bb9fde5f8b937c422f64f93f374e26cae048723092fc7e15e22eced94e71ed3ae456cca7230fc5bef158f59ce2238f0ac8b88e2ae6d721b8212d2e66b9429b2a4dcec56b916b893c54372323cafee2edf9cf62a78707e561d7dd042e4f157387e46e21fae9de4ec6f3e1bc2c818f8d088cfa8f8efb17dc9de5279c46e7ddb5f9ce1d3f29e3c5613ef85)
(br 33
(pk 9 30 0xce93ec122766ebd5ff063a16044b16bcfb9d53e5aff8cee5863605a6d265c95d1e7dd42640925508fd7afac93c37259c94aed658950d495dd7831ae5df623d23c2bf663675ff35b81ee747a0f93026ec231253bd9f4b2172843e1767aa5362735be8b27b75e71348b4ef3fcf672324b389191244893f921df424950a96dae6c4a7083f4fcfbb2a7c1222461d2b0fc6c4dd395084fbc5125d2787e2e0746c6e7d0dcba69f1a138ae4576c6fae61646c6fd3a7d94565512ef1f41733f874f9eb29ff37d3556b12a85d9cd64fe16dc81edc8fe9c124f0ea77ef9722129d7477952efb61bfbc3f2e8249e2d1de3f221b8426a9377fce143bc0abda7b90b97ad2221088cb1f21b97437a9d7bc4b11bd961bd0854c223699741622417bd07ab112a122230357a9235cba522efd3f53)
(br 85
(pk 7 26 0xfc927874d53086cce0969a1acb03a4b92cb11955499888210a0dae85cef148dc523d259986e778fefbaf50f1c8b247c465c93319e742c8f718b2f619f10b904f67e19975b1aad08227b330de1d944635cfe87aed7fdd2cb4e11bc541652a24b497bcd2a6739487a1b29f9b1)
(pk 9 31 0x43ab1df1b4e135824d54eccb5213968368127fdea21f6842b8f39421605aad770ecb26fb71902b3def21db17ce6636a9ef3a19d9fd8b4768f71a1e1b27e845a35d94fc52a1c083d47636bb159243958d73f8cbcb2d951ee34fb88ef2a411fa893fef2048c394b0607e8a92df70e9857398d6079ac9ba670494fbeca7f27bc8811e834f7d0e4643c7b8d3859166cf3d8c8d73fb2bee4f7bdf4462d150bafcac84772db0a4f90eebd5a88886d7fbe2d1934c9036ad42c0bc8cf885d7e1ffd3248342339cde7252714b0f6710a7b4e118b31e53a3d3e7f078aaceb4cf693478123965ab0cee30ec7d1da76fbafc6f1ae7f204ef9c48c361fc791f9428cef75efa921d1e235fa76521bbb2ed2d0f32f02057bee34e38aa8163cc9ce6f9ed7ea760436d216bd3e4f3f86e231695b02cb3de4efb8519f29a496527be11963ca7b3cf69d88c0d35bdeface8b9a7b1058aa8996d21bf4e6f53))))))
(br 125
(br 155
(pk 7 20 0x3dbb492d59d499bea73781bc3c1f3bde5c4b71e74beab8a58d608fd1429f6de91fe11f95c786e9371295e1eca92f791f15f57a44ce8762beb8331e573e335f0896e075ca8bde934b1b888ab6909dcf8f4366f110dfd70ad821fc486f4dc65150e5f0df0f7866c07b1)
(br 176
(pk 7 25 0x9b664f7b9de1b83b44937971efa13af7538eee33e65ddc663f6a9f74c7b96a77858efad87a6992335f06efa778e4772d0ab88caedd70cf0f8248c4fe5d087e8788f3a4fa841d850f572330af08886f622d50f7111588e467a4a581f33b425b38b48286e49ddc0a3f0dcb59207d2c1b02baec47175a95d0e690dc8ab)
(br 197
(pk 9 30 0xe73f3088e2a672ea4d0f07c898f11216e458b0dcef059aa7f8b57a5624b5924810d9859d07f2559acce2a0b3bc0e7f87e37551943cd3f4fa44568f19aad10fa16496a87538a9de07059fe9367576eba241f43d1f62028eb6669fa6739c7f12a21b8cdde092d94f07f92ec666ba22dbf0288bae073fd7e44814ffeaf454ac8f82cb677f112598ccfb66de13fc1db4c29de9e049c73a21c5467bc26a99cba2d3bd96aa9316f267a9f193fc4428e70ab611bf0de9d5d82acfaec47eab051df6dcad265d5103a1e9e5f85605f0aaa259da0b515ffd43c3e1b86249d1bd08b51682b9d604470d9babb1b80dfee04de5f16b7a4dbdcfb727d4487c3f172495b03c4b5e3c2ba2123e86c474997221374cecaaa4d69c5453c4f12d7bb96e9e7d58f0a449c4ef0dd0f448ffe9123)
(pk 7 21 0x55285722a9188e410d94ece4db30a3542c0af75108d3b0da1e9a8d7153be1be9c9b7f515e82f89efa781c4975f90e6fc7f5cd7e529044733bdebd738dcf20e7fc56b6a20b34a1e1099c9bf2bf661473ac12b83ed37bc21042ef05a8d096e66bf2207158dcfa20a74ac47514d9f81f4b1e8dcb5112e902755ef842d3294141f1542cce513f02de80f1e3bf4e512391e5))))
(br 121
(br 183
(pk 8 20 0x1f73bd7894b5e77b8b372ec899bc3c778b9f47f1a7175fb61145368da7e7dc092ddf666fb1a342e1b99e27729c521452f93da6893ed33ca5996b8126fa90f83799d6612fa04e592c7acb7e0cf22879845652611374e9f93c87952ffed088efface9ba5f1beac7fc087fc4e9df4e2b9f0df2c6878124dd815cecfe27d71e919d27a746e1f87ce46d1b6888847896f15a68d1693d6c0be74cc9eb77168d0d9be5d0394bea9cb60dccfb1)
(br 120
(pk 8 22 0x784e75d93556ab9d26785039a77e7849f37addba5d5fb89de14966d223bd7e0d5ff017eaf81d56224a87841563d714e9f45ce2561fc51bd4c3882f4732ddead7e1b26c3a54963ed29ab41028b8ef4ea1f9d02398dbb295e1d4f90ece5306c5c210581cda53625f95a788127d37c4d50584227549c64243b3bde6d5fa7613a8aac6ba42934694d3b1943d761b3f06c708c42461651e9de074f82c51c09ebc43cfa94e77f082fe364fbd)
(br 176
(pk 7 21 0x159f0ac887aefd264e9e15f337041f3913a1ebb588ef1ea9d7e9f1391db286cbfe08431a32ab92b8c875db8daef4ecba66e7e1b27f8bb84210f79c252df09fd761426a930a22ac6e4fcfaddce14e2ca8deb3c4e4b1fd3a52a20f80a4eab3f27c3735a9536bf3eac69d0fce83f561b8a945fd36a62fb111ea89b4122a2d46b1f43d4e9b5b)
(pk 9 31 0x552b6586616dcb76d2999c16525ba6d67a9c77a6c978a881cbbbf13eeacdaa8fedc5a0f5d51b8c9febb118527427aae040f42aab7c3bc6e473589f0aba2df9d597ebd2b330b8420b1f88e1f06e236d16be741c1565a7c288c31c08de4b5d9af891256a67165b3edd79987099cacc24f208ee88c376ea75f99c2bde07db4161976ea70d853bc162e674824f07c94717586c46a73382c823a056a86ab696974e21d0713614ff43c679adc42d2329f025da1c6c9bb994cffe9960ddc496379fec093f7eaa2a87c0b7a5326ec4ac3632bb090f4557fc6f11d355f9742e0f94cbebb1557e9e56bd5b17e6aae7f686c0e3f75df54d6b5c5325220ab3b3e23658d72b29854f43fe72fd6c2a3d2b5ae1f15ddd1270d59a82c46e27fa8a1e225f15391fc53bfd361e152ced95cb68ecf576f78de9f0a3ba237db72a1d681eb5db46b4e83f3952071540e27415d63f5e8dc21dd6f79dd2a14febd539740e53621f88e7f7d4d5ef35b2c6f06eeb5321c52a1d7773153f9029a9355215cd623063374210581cb61bab14cacab445bfd5f9f4fc8e5))))
(br 135
(pk 8 30 0xa7894845a695dcacef2049e1b73875d70dcc23dc6b1bb36046b4496ad327afc9cbf348a46ff4bf09192fcd6faaeb846577211fa8ef726c6c552bc7c671b97ed2332291397ea87b764e874daf7d48cca4366709f253a8b1f4795a6c2103f150e6d228db9cce32eb9a6d703936b9069cae73f8cf27a0a6d4ed94e0b2b0db6c5a666d7d4db9c0e1b9c936298ab17386cac5a4f5ae1775d6eb91975e69038e44eb62db6cc23fb6ad703bae171c89bdb695cc396f88c64c7feb0227248dcefe255cda36a2db8744abb9f48db61b9fe562d0a33ab533abb8955dc53e560775c377b)
(br 123
(pk 8 28 0xfa14fc95e553e9b69af42b1e11921b83753368c175a1e3dedc0ed34d8452d0e795c83722d306ff6ee07083ed8166ddc86f3b1146e7b06ff5027919dc9ecb56dc787781d36239ba10aae57a428acdce92b96d96a9d3df13b269dac1b80ece4c7b81bb5a6d72cc6b0916b0236791d6a6075aee0bc20ec96d31ad986e2d3101cef75cf755c161b80eda2e5ae77a4cacf7478ef4b0eaddce090f914fa2ecab8cc2a6333f99225dae3ad4c6109374e72b205b46bb712c1c895ded9b6758c4ce4466228953c78b57d1ac8b8dee18bc96a0711699851f13ff40bdb653ddbe5d2ec1d895ae5d6da29eeb70fa90526d89f2b65ba3cfb62bae1723e23fa6bd2e85)
(br 171
(pk 5 19 0x9c96e71fb36993de40f8fd6a670b8cf2db6ca607710dc9d11)
(br 119
(pk 8 31 0xa4fcfea7e3657bd7fc3d3f194386f44de91972da2d5be5c8de5493265e86fe35bcf9f4bd5253add7a239bf7233772f4813de462bc1113f6aed1be105a91b5a4d4ae174f9fe32fb4da770a9de293d691c67e71dcc50a76bbb225e4a9a66c448fc123b9be2391f878a7ca4c657c2fff1a4d3a7610b2ba0f738bbaed49027e934b3ed358d2cc127b8e4231ae6ee6ae16a7b7b9a54e32c08a7cc78415bbdcfa7e4b5ae39eb8b725c68fd5471a95b2ed7a75fe85112e73dedc144101b36f7b9c1249f5d7a9f2a913c67e67db549313902b627cfc97771fd9f65b1b16ecb3675414ba540565b74842135544b69e291c2512a907c867dcd8a7296a3dcf4b7da5b5870dc972a77d15070938fcba1605297d2d017268aefbf)
(pk 9 36 0x6b06fb72bccf36a24dcfa9d96275a936be4527d150e157640a4d81028162c78f7852f81a6b039749b9f53a8e516ece9bc215d81d479cbb538d9f88f9f5ca4c0e7f02cd93c4a77a89a496d50a85628585c479fb02a26a81c9e7787216b915493dd3a711b86762834140b1ef09d65f69f906e484be0b1c81cef0dcd3f49d152d195b67ea37a13f15375c9c6ec578c699fad84dc53f65537e75c7e0912a42aa313d82095e0bdbaa813d733554f86e1723eca239746f5b91aec37fa5ec109fd954f7a5ccd4ef04f1e77bed531964e37c68da447daa623fa0eb54d30862afc282cd64b3df14e3d29dbef7bba23cd86f1b837fa0df4ef61e8d8419b1eb11e7c28a78f53359269647d113e140b1e615dc51548cfc8f5b842b90e86c541d814d535aeca61ec68aae5570e8163d6a28eb5dd2d32f82df6801eda17db43c738de7fc6719be9f5eb02a44b691f66dd236b2aa846be4102e3edb3d9aa75d7e7bc5112d91e1099d1ae969a9a8a1e0b3592c7e05bd34948a78fc8f767525722a9d89))))))))
(br 110
(pk 0 0 0x0)
(br 82
(br 113
(br 108
(pk 8 24 0x47679fa55039585676c09f415f705b4d813d81ca6233d37e6d0e9aaa3823bd20577a743958d6f3365ea921feff49618b6c5d128848a625268f33abd19259acb6895094c81e9aae60e5d12e28650ecdfc149893ed15fd81207a2544528f3d8490d660779c7c8737cfae32b7dabd0d9ec14216591e0d438af472abeeef06b3f4ae6c7e0b5c81d1e47ae6ef1c99d5e0e4cc4a0afedd)
(br 120
(pk 6 17 0xef1e87269ad4d20b119b26d4c539dac4a68f77ae5966e8420927a6cff14a1048d8d539c2cfe094da24af47bca1a3a15c54b0827a86842b95dd1e6e824fe4f4d8510d9b3f)
(br 116
(pk 4 12 0x2ee52a8e5810baa395e0903828b4df)
(pk 9 31 0x13fc85b145ccdf2590535e722f93f963260b15ad9760f176e43bcfb725b83c16a50f66c7ff784f7d52531aed383d3bcdd434ba0e095cc3944744f375f53614158fed3902661700af4ad7343a3ca54583cef20a6a1082cfeb9232e4b6778d84357be5ba9099ff4d9deb97d0ef83e8910a2f2fbaf4df7bca6e70596a84466e9f6c51ebec9e5d1f79d26a722573b5e2f4486cbaca0e03ada1cef754233daca304aa6f94a109595dd212bd0ee72044e561b517dc722c974fa012988caf1392cf69042105a8a1d128f3358baa7d173bdac4dbee0e31f0b52e3509545356390f6a38817f11f83d35074ecdf6520ae652f26ab1f0f53fe856e2ca66f9c53663aa142d0580f73779c59811783af54af01dac85cc7d3d12668f295cc12779048cb9328f41cb177bda654789d774d95b8c5aa78a7d2b2d5420a66894794bee778d80e315087aa652e7050e90412779beca8a7b48995625387cdf2abee392bdba1883d49378bdc7e5771de56230b94b5954f29e892bc44531e077dddf66b26e826887ab6455d2a2c483367f2c4157a6e8c51e8ed94d74e0b23c8cfda794edf26c6d441eac63b5eab282d12ef2e824a7f25b67))))
(br 121
(br 108
(pk 9 28 0x5e3db71def59592b2bcd68aa21e9ccd8bfc620790e6bc7a9a9c601e07356e63bccf0f54f0c0ae8a5e7ac82d450dc63d476dbf48904f368ec02cb26e1fe8ef3d7187b0c57a3e9a8545cd4e2b0f8f89dfd3d05a6ae3b72e69b8d55198ce25c68a069263569d2d827fa90a240ea2c7d58d734696e54cc9d0870221fea2a902ffa7f8f5352eb4ca61c2b4e2b1ec521e054c3d18f97cd91014f4db7aa8e1e15f0f4c835fc5de81cd3803c64a4d791f517ef3a11f9bc0fd26e34fda2ae6ab8592acd8536d3a5b0aa99b63d5636cc64c53432d93ab99b5b60e3697daf507ae64e94cac217dadb55da60688a6d214540f0aaea95a4d1aa8e90a254444151db30c5adfc18fcd8b21d357e82cbda6fd973db5143547719cefee8e3f3634daf4b653659e93a9316ff544b6e356007a3edf2250c4544cd1d81a8add0bfc62ba29b0aaf76c8d868a6b09)
(pk 9 34 0x126057e882aca212442e0bdb291588c2e53968d0fd3a158625449984575811c657f4ba890fb6315af8cf62cebdf5ae5b2787a209f5de8a23188ceb11d6474518cd894f6826dc34e6d02a7ca237ec33593544db9d21b74f084dd21be968556c16d593716dc1f0e95ea73bc5aa5737d7a1feeb168474e7793c75ab2206f43dee8ff7779fe89e4a3b5e472dc3a6f8b57a76bc885514fe8ec4a77c36d1ce6d2346c69bff31b2fd4ec12b9cfef0488aae252c5ba10ed8a4feba169f850ea82ef7db4364f3aedc2ce631b55e9a847e8e18a3ef7fd2082413db4ac136e6e8708da6740842cb74720a9128e7867708e4239e6df53b3ac46fd894af484770d842d353b624675b9b44aef1ceda5f7bd949e9d84217db13d6c43fa5a1bcac7a413f0a3ea6c21168fc299ca4ef6613dce75a761b290ae8e4116bbec8f8572bcef485571cb4ccd4ed2b654e87e6d5d034d6e3515516eef2a97562a7604becebdf5ae5b449fc9e52119b07))
(br 125
(pk 8 39 0x2b125982d4919aacd9d6f0a28d30ffafb7c9f6d70489d86eb84df93bd6bfd89478e56e5cbea1842f7c367d4f0a07dce1b27973e698cb6155dd1ab5d573486f5655e2bd0d60a378a94f0feb2c897f552d46b7b2af1477037899b8d8ff2aed67b0d97816f45782ae6238743686b597bcf6842114b59be8ebd03689ee1e87cfa3d5641048b4cc2e4f47919ba712782cd6b137d95e59c8a2305ae81bd4624cc2f367e3343d0ce37a43169ef1e5d1a7e912c4e28692b122967d3bcfe5b651693d72b107)
(br 101
(pk 9 32 0x22da514323eb10d420b59517b2cac25c4fdfc81cf22a415b5b89751c6d7df4cba16ae4f283f47f39f8f88717f4b5c96a5d7d0d5964153c532d4e4b69ba3add1d8e4a68a8622ef278ad265a87687596eeb2ba6c7a0fba39756e408881d0e4dd3e50883bf716b2c96a8e56d3279ee77a281d72fab708b4dd712aa3adc9edae2d211fe1791bd959d492dbea8e69c9e75915774b55aebd11431865b0ae525bbbe4815e81cbb62e25679552890451c1f3496cf7fb91596de0f34cfb9b4163756a4f0f4a86dc7c8ff12555ae5d0388a8a748a5478ec44b6b59aa47d58c16412e9f99c9bfd8ce467bb02bb19c6ddd4d43b4556fb81e538ae0f6ee1da37a6a9b8b47f759fe8bf4b74f7da6e85cfdeb88d88db1e0575536a3dde5b7043d1d6eebee109566c4db38a9b61d1455a711ca653f19504fe6d5d1fc8247cdf5ea1a20fd037f5548a5a4f043d1cce45e0f92761b78b77558c3b57cef63eb9b2d3529aec162db4ce6ea3cf4fe2ae50f6c4fa559d328aa551e77aed36eb07adbce47714ca6fbfce73f9b5f576185)
(br 100
(pk 5 17 0x1ac8b3ac0b2bdf3dc72b5dd72582c464f1696c7e17)
(br 85
(pk 9 37 0x29ca6fa22e706ffa3605db8b9a7739d61bbd1f8bdf23a4341fc3486b6c247f8a77847d25c8771e11fd02d8f2ddb4af8691e1db4d6bb9e6d762986d6a88d607fd04aeb5da63f479bc01661aa5a6c6378aa3c363f717167a57b1f5cd679be40bdeb5ca51506093c3a3ff61fb309f9c21799b209749e7f21c9e5d4ecd5710d8aedb29deaa08edc5a77ae7ed0a0ceaada66230288d4c1647ad4123f111726ccc9e6d2e81d950afd6905a4653bfa3b6537f8ce22a6d13a1ee34d4ba4f7bce2df739f59b280b365acdc2138bbcf2d623c2b2c52dc2d44b9176dfdc433f60d61aaaec87f72e8866acda6aeeb9def37c9e431199db477fa23e6c5a7f2eaed98465e77b2b6cfab7179de9b8a47b29115716b2a4e3dc12e65e17115c91fd77daa61545c66b4e8df3fb9c368a4123e2f03594d533975e4163f2ab8d442eb6218514e154cce128b97c0b7a0577b8d1e5d2746d29db8176cfacc530f9ac210596ec405b6b6cb623bae7391794b)
(pk 7 25 0x333c8df5ca64b3742133a1c2b4e931df3b7be15caf204cc7d539b7c936152326d5846da77dc813f92a360852c22ba6e972111b259b5cfb61f02cda00f0d85775c9f6e5c86dceebb4cce77fdcf27ed61f8e82e66fba74b6257105)))))))
(br 119
(pk 9 27 0x67684df358950d2d49692db4d0e88e75fc9157475ad76d8efce9ee92f3f46dadcf51e4b5326afdf755c2bf6ee7926a9add424b0ba3d26cca729998b4475eb8d1ebb9ed79165f76d974779fcbafbb8e29b69772113e4415b650f6f99f048fe415da72797a3d154a8f5902e3778a63dbb854d6778e83bca902b9a7299eff44094cbe4bdb3ac4b63f142fbeaedf727a0f2d56b9525af493e70f4aa810aae87b770ed1ba091527beaa3c5b75223f8d0db72d4e3bd16812eb21c2fb842551c8754aae7b4ac999ac4efa7d4f5cbcb68e3479367abbbdedb5e94a119f1ae28cfea93545a7e15189546bf2931fb9def9ee2209258476c725a8cfee7d2c972ba455b26ae623422848bee0ecb5491282df5e4d6b93327b6ab2e5810b857e8ba45734d8f42afe3548efb8fedab7049de4f4d23)
(br 140
(pk 6 34 0x3bc7fcfb2d94fe8b42eb93bf58112df9e4f5364b5d8ca24d2228699beaad73dc720929874ac50958a9b62af4df003cdaeeb026fcfa763d0ba3de789c6e452b67b)
(br 121
(pk 9 39 0x1c27d059b5d795273ff81339745eeb8ef1b7af9dbf0e8fc092329d178aae2fc892a243e9511825130c5d260bc89540218fbe6d9b4ce3f8932caa00f2bc7f6e710ec0e2aa97d575ee94e82212ac7b0d1526eb8bdc6a8e56ca7f058422bddeebc384ba2b2a83b75d042b841f08a9d642105a955ddf60910798a74224a6e8adb45a890b93ce45f089e9b45abf27a25277a2e6ef6d81c9e650acf5cefcedf8ac0418c25e90ba25acfa09711291489f40e9344b8c5e5535fbe11f79f4fdf54471a11090904e4ef0581cd5fa7a01369378121c6bbed573745a0914a744a890b93ed70195dabefc02fd88c19e5f154ed0911df547a71565f1d64dbf4416b0effa0b3742e579b5d52781d98449b0f634aad877f160594160729159faaeefb2e97d87b733f9ba67048b512177bcda4f5ea99c42a3bc6b90457c34f3fbde8a1d783cd54fb31b593d009730a9ea990eed8116fd339ceba6ecd)
(br 135
(pk 7 23 0x1de54d24eaee867fbaf7d92bb25b3a561dedd11a3d12bb09e247abcd65d2093c0354f902e0d2d08147a97d2b673eb8dfcd5b83d1541e5f3bd489b24ce098912973f56e453547abbe2ebcb51943db3cbdc9a7795b9c9d6992c9aa42eabadc1cda29e493accbf2b3493a170e1484da893d8ca1894f775e4f5b)
(br 124
(pk 2 2 0x1ec449d)
(br 125
(pk 8 34 0x77b33d83c32af5da6cb5d58b5dde6286f22a8bfc24fafb0a8e83d779119baa01e6fdf15dc88e27bcb81e5a4e97c6757fa095b8af11794d2f8fa579ecb57da6b4d374448ce78a3cfa227bbd3380eba1689d677e114d3dd0dd797d1af2669613fc4e45e7597be0b55d269a094785c5abf3ebdcd50385fc4c6fab0d38afd763787099f471ae7badc5aca417bc7a447baa80e57b5806f10481ccc741e97cf7bf4d0e9544735bdeca415da2f5c5f715617fa3b023d4f8d74edef5cd1e410491847910916b38394e85d7ebaf27e49469ed6e07169c48aec9667337989)
(pk 8 28 0xfcbf1ffbe1ff6046537f5c5d7049c43a52075cb026b7d663bed709ff4db1571568a32bd2a9c9c70c41e8640853bbc0e0d2b2bf581339f788ee933d1de16fd5fb8928b511576adc4fecb539591f99d7bf4df5314e3e682f493f4e834a9d14ac8c9987fd363f75fe82b2bf54c5386932a99cd6254366f901c7f5717a5ba4b6cbdc64354beaaec6f5aed31c8131eb52989624298f7e9be9b3fb8a3c125d79169515fc6049f8051215c09543fbf2ffbee693ad35c8b8547ef70fdb666479882be263096daf4ef4d1eb4c3fe877e5314c62db434b55ae23975c62eab55da6e28f292a4411330fc5733bbecba12f7c09e77bca565058a93db4bb853a763e9e4116bbecdd04a3cce47c523)))))))))))
(br 97
(br 177
(br 135
(br 115
(br 136
(pk 8 19 0x42458cf0ea77d62f155fa2969fc83e283b1fee4b7c0beb228dcbb24e2e6e27435923dc7ff2d64f35a3633ae8ffc4bd13cf84e45b6995deb5cc54da5ff19b38b3fc0645ae5145e9f003d3e2675601af5054e1b290dc3a2d27cd113730ff01dcf4c5a109e4acff1b27d7514653fd25b1e9a749b01b688c6aa8ed16ee2e9fdc69c5f3fcffaa9953a1d338f59a6ff2995af4370ec0d7880d7a1b53b28aa824f0de6c3)
(pk 9 34 0x5da240d5bcf0d4cfe4deb73b2e1d3bd72b75383197426e933fc26e2c5618d0d15c9654ef6c4d8ddd876bae6fbdf716cbb65d80d7765c9d2fc394a0639367168068d8bbb64eaeeb93fe29156c1de72de7c5693fac7f1371b38b3d4ed12facb6e74f8b7c2a739ebb226dd972754e019e96e3a8736c7af72d86eca9f45a91919bc50630986e57a1dceb9195b874215399d9893664e037b687e78f5153e1bb2e9b53cd0109689c443a9adb5bae6ad37d473feb2757737cf2b611d9c373bd1dae4aa9ab9c8b53c31274f885ce999cb41ddf8bb86facb6529fdcf36ca9ce8b26c9b860634cc5974372917c521a6cac7acc223942236d58e939765daed388a698c6edf6c32f8ca75b49203433f8cae44ee72d436a700dff7a4d9b49e874d034ac3ab70d535295f58a87fcd34e296f0c8b34e1d5a2733e22236e6c44ccda56ce7d664e09fe3d65ade896319e3be986a437fd3806a75e86353))
(br 119
(pk 9 31 0x369de36c493c6d5cdf8a9166e8af9c23738a85856da5a2b4ea9c7f972ac354488e8c61d8217b97efacae8886ae2826b95b0e864d33fb1f515a86dce45b8d15761a9155a5835dcefc62c2623db9a4ea5f8d88c5ba24e874add3362b12ee4eb14367baddd70ea6f6c374356dab448d7a29ed36a25acd0f711ddeb728b6af49d0eba4f656db5d1364ab4ff75caa655dfd55dc57d23d65f27496b753916095dc65db2633cd287a91155a6dc6697d61b7394bae1d2e93d9b2a2c428a3d49538ee2abd5a86deb2649cddc6719939e1a1e086ec2e4914f60dd96a17188f47afaf077784656a92878f43b3fc3166dad4ff24f189c77d115c50fe2753d83760dc4a1ed636b6d8fbeb3f94a458c86c54d8e9c5abfdc64e89d0d0f0d5772f582325884adbd6087a420d3a6a8aeaad157d69f512b7b1edd256e722c6436a715faa08fd7b6cc2528a9166eae4966d73a1ee91c588c42e75a8ef7b26e8dcc0769b43c8d15d5cea251ebb30fe1b56cd8f525d286d22ed5ba9b5266b0ba1e9f22dcebd5392d4f9)
(br 105
(pk 6 29 0x125bce4b1918b3485a6cf6bea96cf76567d927ed06ee4210baae6735bdf13d6a2593b47c85b1208dae19d7bbc0bb369a8a1f136aed)
(br 113
(pk 9 32 0xcd35a8ef30831e085ae5247a5cd825790ded97538f77a4b4d8e7a6f4d44375c9dea775eb53880eac86efb9b4d59ac825129271778ac9c966571d374af38cec8b16b4e4f65d9b9edd7ae43735e309ec3d01a6aac5547ca9935539d7a5b3888061d2b4d594dd7571b030d0debd31761bd20ebd83d78e099dd3d443e46777b2ea72586756f633ad42a3aa20d8ce6bee40e5d2d00c77997f25a5e7048a2f74a4f9e7f8f5b9d4418dc62e4ff4d79e1b922b4386bf399dd2e31aa1e459f15a294d726743a7d0ffac19f26f4569649a75243475ece0b0a9685ba604a1ac2cbf9021b927b4ee61d19dde5cd132e3721a0e2b490489d3e454b3bccebd3da9d9751e24da7d7a3d61b5d99ce324ad267be938bafcdc4b2f1de375050d178a8ce124fb2786f768961a8cf76a91ac86d0d155398467b9510dcaf225c936c269f113eda6ef2bc3706eacb2e4b0e960959c44277ba42cebd769586a7796f523)
(br 90
(pk 6 32 0x410ef3c2155d442e0b56e72b227194f97dd5157a0708a5b2e5a9b76c468606b4dd793cf62d33)
(br 109
(pk 8 23 0x7916ab2a2869ad2f582d4348cef2bd721bb3ed041eb7497c41662d192d5cea3e6c1348db56e74fa1ebd5dab93bd454ea4a2db6d36e6c562e2edde0b3dfa3b6a447248ac94ab11db5608dbd78ef5a8217b5390d660598545575391f3bd76f11b5b6564dd11c0e294f3d9dfd4af104efb93ae73c420ecb40da935881e5a47a63c8d846b519433eaab34938ccf6339b19e4f8630da184686ba8f4cfaf5da325ae5c3a96b8ab2a2eb9d5b4f69472e6935a9cf2a2a752b629b7)
(pk 9 31 0x1106bc3a4f11a94586836f63da98c9b7ce0b09a8dc9a58ef860dbea88b2adcd2bb5273c0d48a94a275bdc903d150e56422a7b6e71895eac4e821aa59f82f29d9b6679c1ca1d73a8a7c8a295ecbcd9730ea9dce57ae44614f6ec1454d958bd12a2eab51acdb675cb9c96a2a7ebc79119a464a6569b5b8761a2718629b616579de867b2d788ef15a917176a925a88750cf72b5bae4af27baf3dad87b4492d4597f231f1aee7a29fc8957032b201f041610a89edf595477dcb2e93b6348d7f5e5793db48669448bc2118ba83b27a8969c41c27c34b50b5ec6e13aad7c492b0ed582abaed6ba6cda2d2b27b1252636a8eca9f4da1918f677f5e4f14d388b4e8ad2fcaed2256a13b245cbeea0ec1a1050f1af547710e1b913a691a43692ad4e22abca74a2c56a66d9a624e987b8fc8d72e6edd30035317eed0f4938ab03b5b1bacb9503b62cd9f5a8b7c5355c8ca28bcea72ae2f95dd8d80630a7b3f943b3)))))))
(br 119
(br 153
(pk 8 26 0x218bb5f1ff19774eca25993ac1b2a9a0cbf9eb38e1ce99f07e37f5819e9bbe71c7d27a3a54baaed3313a6afc527e140329c36ad495d2d346bbc2879fe758ab282a7dcf7fc43037497ca5ce9a157f89e3673eda1e6c0319bf81aec9e9acae963098c8d75b94a5b0d55b94f252cd92df59b70e6d92d5bce3f269f5851b0b98197fc96c9b722adb7383b1fa89381a8b575e4a2603d570ae4eb9cbe5b0eb69265654454badb53b41d8596e9a13d9029f83501b5935330d5801e593098f47e9d8cf56afdcea722dc6022e5e4addb050ecda1cdb1b73907968666916a72fc45f3b4d6783b5c9a6be0774e56168d8ca69fe965cd94f49aba6d944142736ea878d71ea9cacfdc6b5)
(br 171
(pk 9 26 0x14e9a29ded68a3043760ba5ec315269b313a4ee775fc8f7f542639cfae2f909ae6a633bc122b44273588fc5a768b9939eca42636e54f0a4c6ed0284c3b1ec2f0c2a0b81ed86b3f43bc209169fcef1527a1ae86fb2a8aeae4cedcca382da655d317d56d910fc44b98d9b4740b5da5ab9c96792d512bc142e1d27cd145364c6447495d250d767044cbe2c8fd727b5b3c8cc464f36add0e019fa6a17ca057b2d89d8a1d2eeba5c84fa48aa411dc82c5ae70a93821f2779deb4b290b87669d275c0dce9bb7d412cb48286db45b923e091b53c3a6106dde7b86096ccedc0ec450f9c77bac309116adcfce71b4313f0ec44f70a492e56a9b44ac7e41882794b9669a0a2c81874927e1fad8db03f24d19e739dd66d8d8845316837b6b7118fd7443304f63db32b56cbb94a8ec6be500cfcba223d86e1cb975814f735cf73d9)
(br 207
(br 81
(pk 8 25 0xbb10c8d5aea5af7b4d92c5ceb4599b3adce8aa756f922ad7995c7770077af63d8e11769bb980d7a174ec6c8a1aa74b724168d9af5ab42ecdcef75dd536d266f6e0da1e8a3d34a18694ecd92ee49f75e69bb4db3af165b28acedf3260d89d2327d9fe6913a7e6d73a6d7726c05b68a0d6eefc4eb4db1ae8745474e957924fb5ff6ca2bae8922562f2d39940cef719fe01dcc6b8f4ba8727636164218a659f12f9ca24eb69a42e2b62ba5ce1b0bcd97e4b1d69a4bab726ebd44ba50f36b8c4b77ed8da3f5bbd8821c22d7188c0d2bd572255c756a22f90d5733ad0ea7008b59b113d95a4e347b71ef6cd211fad0cba1d53)
(pk 9 28 0x5c67de98c2962df23dcd3fd768bb10bbcdd0e12d8740eedc11884ef4d8b6e7a8d79363f34cfaf28c34e4bea4e8d79ce44b61d6d1de10b470cf531d4a68ae70a1087544ef3682d2632f669a39d6bb5d3c84d35366ddb2ed340a3f35e2d08e2d09a693c3a1d82bbfc35e2383bd32c1495c2c069b49e790a2f88e5b1929ba4143a862bb6c5acd1088915d343b44a2d3bb41322f94d26ae402a611db49f6f605814a7e426bb43dd3414420b5db2f5960bd9cedeb382451f2688c7e75aeec936d20df60f52c3da2236c69b45926905da324d2bb7f89d0db64f44c6347053ac4ecec87947a1b1fa1a2c9068db9b926eed9174882b86fae583d4368866c6e1368e1d326c930c7a4dd76275e51632834fe9b0a276db7c0103577d79a608f4c162d9269faa449b1aea5eb01a1462c4eb489d2e89db77fc93f55bd63d628adc0b3f0b4bb813bca2da44dca5b6d6a2f576ed1a61b5dc9d605d51648042e3d44c64dd725df5e3d6bb4ffe32ec96e375d456c4b513273836ef3f9bab72d960974fc7196b4b6d151fbf))
(br 198
(br 81
(pk 7 24 0x77976bd237b49a6c969630d453457e4fb56a4cad650d4f62b835b6036e673b299f6e799e9f0b8f78d7719f712564f7d44d8ae0aeef25baab5679d669d8cea7b5b148ec90b734f5ed30e93edb1a912dd7bbdd7755daff13f0c9c3adc90fcf5e34dfa1e22274e90d254c3d7f04b7f033fd453e01538961dac12b66c55ce113f94c55b67b5d1eda56a3db3)
(pk 9 26 0x2f856253b4b03cae719748bf0c5fe0d822fb7ac458efcb7302938215c8b5f3443ffaa2185d8c515fbb4195aa4cd006ad53e57185d0f099fe2712e6aed16c9a47f588be726c8be91266c288f99ea274a74da1afa6baf0d4d932e3297d662c56818aa1cda520bb62d5a46ca58fc6da965431af168c94d4447eb009b57411fa93aeb87402b7054dae4a535982b34e3d675baec8aae6313329a1c02e3568f465eccfb34d45b53b0eb6453944e2986659b1941aff12cc586d5a988c8a4143a275da5aadd4ce786a2c8753b13b29c70e7585a8b1085331db24cd0a6a51f2496e14a6299117d2d34eb5d1de22ead20454c8cb70a75b6c3aeae35daf60192c3113a1e6974a491c64a67fb645f52869a7b53a89d7e6f433d267f5683dcae722cf716ab4e7e3174efa2892dc934bea817d4c0dda32eb8d343927f0a3a8366c1e80d9bca2d73b8cd227173930c7ad3a03406af56e2749b9cefa28715190b51f6c6e34dad43fdbbf))
(br 195
(pk 7 24 0x17a8b413f2d96e3f8a08efe183f21f1282895c45ec8cda6eacdd7d93c5b2a6111c23436d5d1a44c86f649a4aecff2996abd2fd3a528c8a6dc267b330ed11b4a4861bbf2594d7aa2ef0ba9bed8b5258d2c163785d50f195d94ccce3527b1776c539da2ea1e0269313ebb9363f29b)
(pk 9 29 0x455ab634d4564df5a19fe38c88bdbf7d794550e158a11d8e49b1b8cff409d649692257adb438462a1e9325b82e35da31521a8d22311e94d2dc5a89725cf46324917a6867e27dda249ff1ba444e777a6994b7bd2d9de68e2aa4707eb73c96da21f1e9a892c45b0ae69f4ec87fac47157387ee31b0ba46b0413530cb94fb8336084ab9f84d72171657e36afe8c52fc867e1f8daf572d3246d5fa6dd1d14ba4b18a79951462d732e9146c9bbd1fe97ad7a878763ff6306c5d4523e306fa56a7486d1536bf7d6654b2943bb44ed66087e0b05321b572f2eafac020215af2e982ea0a9af26dbd230595af2031746c6206adc443a0a7ef63d04585bd36c885b345d23ae45d6d22f94da9aec09972f6f2274db44f22ed61d0569949773598260a1748c0a3f5353de83fd91b34c5aaec50c9eeec1bf219661187e368bd423b4811f57b6c82fd6748fe154a6c173d44206759fd4e7f9de2d46c4576694506ca68a135da1e279b28b31ed18cff334d8763d94d0f499fff5974a411a75c6d8c2b85ca70dac00d6b1b5ab4efd37))))))
(br 115
(br 105
(pk 6 19 0x13a23d38ae2458fd76bb4df7d62f26db4cd736513a661d86dbfcfd6a275371269a9dad9369d63222bb5ce1877bd)
(br 209
(br 75
(pk 8 17 0xa7043a615f48f5a189f5dd30ae34dff6bb28d334dff34375e8f5ba88ad4d3893f04e6e9a4c615d7a3d65f66e8632eb8763a87ebae2b99a6d22c4724c517b2b3042ca1b27a749327594570c9acc5d8a2f2310c45590cbf246726b5cb93fcd448adbe4575916bd655234cceab9747f0df5af42ee50175d1422cddddf59b76c5d220069d0efac468a3d4d9b572f2a432258c2c63fcdaf9b5383b2f2280dd3339d67f6d8a99ab53)
(br 101
(pk 5 22 0x3f0b825f5558b3390c6a3db341dadd59345715b7c5d4588b3d662891b728bdd2db3fd249d)
(br 93
(pk 7 23 0x3fc7acfb5ed4ed368059daefb1b619257eb934c42dab8ad0d7a3d994d82572eb2911ec7b7fa1876089fef6095c7cff97d4ed15ce70fdecac1daddd6d71d558574dcdce93fd3a7daab96bf54f09d4d8b6ec5e5f8914ed08ab5b974ff6c7b07daf7fc51966c57156a04ab422f611fb5572fa483b279985bd44f934d23)
(pk 9 33 0x2d368d35338cd1174aae14d7085aba2ef15cc44ce090744eb988b6ab311b76c9b3884812fad943286a71ef1bd05a9b1eb2e9ddc53db0ddf553e132f4642574903706b8b6866c12f48951c5cfc30e9ae50df6adc430cb6834596d8f59da9abbdebcbeaa48765daee531e559b53b0da9d12ca4580a1bae29cd2f9183a2989cffa986a1b9aca45a9cbae7d305910baee75ebbed51d6b8bba69b11968ef14ee4375b8b4b61dfa6bb4ae18863731f5a6d59f5bd8c282025741314f8ccd021d34d9b844c9b5b38dae01aa7941086d4e8aff027a647074f72dad7715d19dc0f2d984265a7e188639dacada136ec3f3262d25262d4bd63d6e90ae6bd8896a11535aff6f50c94c35e1ceb0d97c554ed499becdca63536aae7f3fc2e92bab22de4532b8a4f1af347008ad6e15cce9aba7537cfe9f4db9c4e0ec8e0496fd52630ba9dce15c590c904599a0d0b3d59ecaf9b2406e566111ef8802dabb8cf7d5192293ba4e334bc9d))))
(br 196
(pk 9 27 0x1dd548a27b3c9b5f56b292599e50c8c1af2e4420eccf4340866d122d55c9fb2063a72ef0c319a98fdd89b3f47cbd01531d7c365525390cff533fba9b2a71e806f5be169fc8b651aeb9a2842238cf27aec55356dae82111f6d9f9b7c4ade722cbd0ec9e0dc6db22d09c361fe52308f143f14d948b37dcead10d826db635539d3e7f2794d743f2acd5a9721dcfd0ca6db37c3fe2d336a7c06a9c77f12e9d48e2235c5dca365fe233e113dbd1261d820eea6027566f6cb265b41e6fb65e1495dc027933db6b726a0f0096c67e7d994df73cfc6586bfd350fd957c5fe932d68772b1617e7b644ebba6a7fc51374ca42e36bfc463f4d6193466faa3f037ab645aa4d62d5a3fc469e2d749b30c2e592c14d6dab4ff7543165b2e92273c5c25abb3699bd87ee7aec17ad1dcf62949c9a888ef7700358b86a9ab1e45d3519e235dc44770ae4765f73bfc2fbfcb5d965c0c63b85cb29f3d8f776a71585c6c7b92552f)
(br 222
(br 27
(pk 7 26 0x53fad72b70dcd1e1cfe2b6d3fd3e3d21e6c3f0e10848b18503c3a5d9a4de51ec7a6f94d953e6bcef1161b177abc85d3c1b7d67f5e88e3d3fcabb636d4d488b862b138b2ca40a76172d4a6b72a435b1b47b56eb0daadf586d975ba253b00af55a45f383adb4470d0e3f06c9d3a1397334da439fb9d9722c274eb3)
(pk 9 34 0xc7c068427b9aac2a4715ab54cda5f4496a21c1b941bdb06d748b4f918db1a69fe1d1e89bd54c473472dde93602864f8b52f59cae1c5a8d8a7362a660dd3c67e4267790fb64986138fdb486b7b3cf5696a3d6660106aa6175dc4e895ff49ba46b9fcbeca4490f366c9e0ded8be1b9da7c6f976f50cb703bd320874352a5b23197cf61aa2cc437d0e3d4761b2e669ed5a7dd61e95a19d59917ce4da74432955ae9150d8bc9acd314f9fe928922db6a4758da2b231de1ba8b5b5c01ca13a468b08e689d662e8b81b9a4e9f9a7b6aa38bda193d94a55ae531b4add601388aaeb6671108bb3b14d16bd07a5b4edf5af61f3852ba22e2ea5aad722d127b1b1ed72e2cb9de5a94e6b6c1397e6c3643ab7d67d6f6927fa3b6046b86e0dcf4895ea763d3db7c7b9f09d3a4ef29f8a656ea52a6ab4f63d4ec4e8f756b72ebc8d86b9faf49a7145c39efbca788bca476fb))
(pk 9 30 0x22d850ca6e799d367b2947b3082ff58261c7a2e8db29f8884c5db73ac549f177eb4dc50fc9a1db303b5b21ccee4e7118dc0eae86e9e778159aba8904ae77ae4265a0dccc4596f910cc593a18b4594a3f457d6715d6d39cac5d8bb63683586a6a4b2e29bfc9d2aa25e57aa4f0ac12eded3e97acbe6c8048695c35e81d9fd1f4d54c2bb0648a656b511f33b5c23550b54355170fdfe02764ff1ffa968ac35739fee900b6862444f0aa3586ca9d09d555da235ea6a2adc7e0deda90aa5ba98ce69fb3726a4668e22778b4fe076da2ed4d48c27f8b82d68e869d5d16a2949abdaee7f8b23d8d55954bc18b139b26d3fcbcfe1fedab22d3ea70fc6c6c98b86bd15ad4868e212a6bbbabea934885adaba1873ec539a1b73876004fcea5a2e21b0d3a1f90d3a6d44b6d54562744eaac317804a6895e88a685f869576c2376a96f5863)))))
(br 101
(pk 0 0 0x0)
(br 109
(pk 8 27 0x21e7fac15d9591527fc243c6fa95a18213235e6919e5936e522c36ebba44ead27a1ee33d9e6f4e332652b553cb3947643f3b87041d8cf5662d731ddc67b9a34f88abc7608e366372893efc358970dd32c8569b6d43a2864fd5a1b5e9364b6b06e76bf06f8c77db0f5b2e0cb33bde74cdb4f74b8cf619ee3cfbeab521ebb23eb0465c467bae016db8db2d336e6e75c7be22d0593cce65db5da2d7a9dee317)
(br 124
(pk 6 21 0xac227e8699af42d6b13d9c5e1d21a66ad195ed1563287a1b9d7a934d8bd45b3347b073adb8221b3f964d6ba0fe4a1ad75da7f97c65f58b4d231058b8f77235f125b8cdabf)
(br 139
(br 155
(pk 4 12 0xff2cba9d74c2e71669f6dbc9b4a60119)
(br 125
(pk 7 26 0x1a6798938b2d8336ad34d2c4b1b3fc62cd25d43e2af40e51bf0e8eb153c0b79ebccbbc85e3745936bd0e938c8f314b4b703876aae1b0e9fe2d172cf0ddce1b1af34b2afd7a442bcce9ea2cc86a89147fb5b2f9338b4648a2bf3d49f459cf5d5b8ba0ee943ca24432eb7a0346e0764dc377e7e34c316df8685c4341a6991e521acc4b324b19688cd)
(pk 9 26 0xb41191a2e7156d9de3ed23c4be1083b0210767e2d4e994c9b77a44f5e23e6b1687fb7d4085fe932bdce32cc1fd14536c88b5d7a25d54e77aed6908f8c2f19c353c13b6e6c467782c9e663608462cb5c5e870ff4c5a27b379538a9901ae20e91dcdc60aa1f654c8c613a4d152558d356a6550d8ac62211ddc6a7fb4ca5371c485ef2339194c36778b48cd32c988e4de2964dd5a276d97c77274db6b752fcd6db69c534b8c66366d1377e271aea7452fd37738cccb8cbf1b39d3edd7985d2d33f009b26631491579515669a9d821be7e73a594cfe9f21f2b8c04ab8a4d2d119add797c6beab71134ab4dabd5d03aebcd88e7b93a1b1999c3bc41fcd5d3595e4f175e4b49bb73bc0eb9269109d4dd5122e27446bb45a1965c3a4de71397c9d65085c6cc9a45d4a66d03b3f3488e37)))
(pk 8 31 0x9d8ce3a8aa2cb8dc9bd49b9c23868a459b2888d587e9b5c99c6795b590d13b36d3c4439b1c2365bea39408c7e33d3bc5d7db9c41c9e0bb23ea5633c6bdedce9334a190d3a4f1b89f7b73aed4365cc8d93fdecbc0fd476488709ecb42743bf0375ca7cc2cba888ef64f69b30869d118709fc678af4ad743f22ae73671bb03467266f8ee75fac937ae732a4ab43218fead5a1b7d6e7690cf4cc87b565a3dcbceff24b3eb3a835bb5633c46868eecdd7a86229b69cd49f210a1e9f5cbeb0d83b43178ee578b56e229faf8c81cef0e9743fe289059fe9a2e5936b8db653))))))))
(br 155
(pk 0 0 0x0)
(br 182
(br 135
(br 119
(pk 8 29 0x365b8c4ae329f128adc824dd0e912da5d2f64d3976931b9d5a1d29a20e92f6c698586719b49d8afacacbf11dca0b3ed142eaba2526310848f8708249d5ae05f96d948b74144b9d7a9f4523e09ea0a5fae8463a5fad81204856d1ff14e47f4132eae4d607ffc9ad2dd435eda79937d6610c8d3f7e45f25db69f5aa8da25f5bd02ae897b61d0f447f42ab692f9cf2fb37af07a86eef90e120f4ea9db26dfd23e0c206daa3946bc82c7c6d2744c13b732df9f43d0a5a1d05ba64b20b643b34a26d5b459b)
(br 113
(pk 9 23 0x39eff90b9d7f841206b9eadce5aaed8fa2cdb65448b0dc3aa765cba21add08be29f17ad5d40dcf5e4065d037ebc5bd40b61715cd5857c4ba67751d016b5894b29d972ef4a1c1ebabc80e5de2870eab22d4e12a58b9ab86227aaff9d7abbd53218d64f53671bd2a8bd3e877386fe97a2d2e8bc1286aeed96d86e6738974ce554fb9db7d428b90ed9356373d0e531507fc3b7604d394e4125bbe00d5fd61299cba3d673d592ef4bb2d15a9e7c5d0dc5a6b23596753b6c1c434ba3ff1492308eb6c61d303904973633b6c2a9364d8b4d53e172b75e89035970841c3a868ebc7421435ef038d67646e3acb380f4e03d11362adeb2e2d52ceeab10252dd615da5af44cea7e22ede235951a765c240bca5e82d3e02b3988f412610e916a29b4110d9cebd5bba4b5384167b923e1bb888bd45a454b53a6a6714de8bd121649bbac27dcbf923)
(br 100
(pk 4 12 0xa4b5b496e253334fa25f4139b5f86e5d)
(br 115
(pk 8 20 0x118cdb7a521b7af562be72318db8aff4c53894f8ff539799555268b451e875c4371699a58c64aca66d4fdd806670db9c5ee2091e8745a455b9b05327892b29b3fc65265af5839726eb41b8a7d78108ddb44501e9915b66c327fa4f2e04db48fb9d970dd726734fcaf57e5a9a89ffa714d743d275b26753af5e4aa1da7e18a6bd17a6cbf67539728229a2beb23e1d208dc9b5c8d960d318371ff06fd7861230dc3b26d9937ef2efd0ad48365b80d7acef78ab9ce7d39b1b628f572e261db)
(pk 9 36 0x51569b0b4f57a6b5c8c436ea1d105491f17a2496698820386d155cd6673698549146c8f8245237d8b415cb361704ceed19216b4707fd36298b51c61231d1454992d58464e2a3e565fa944965f49195d86d374e2211a294cbd9b08a58a6ec555f65e246926ee70c47c375494f5714c1a098919e65d36bb4f9ae2a8ab464ac523fe27432504d446b2eb82446da1734f2eea25335ccce535ca27aff21af43208b4d6a36e75eb755c3a25258bd4764ba0dd2f43a3171a7c4a0967526119e8915ae0eb6b4c75e889b9c6d0b3df2726f2e2b5d3c95a58412b521311dd7adcc26db90aa67259bb365644ed365c26312d78ed8ac6e12d365186f913936b51cba9e45c03ca16c48cc8e4967432b3adbb64f22913188e4b5db3c99c3fe562d250e85a8a66c2795396dd6e4ba75e370cd7d36232d4a62517af50f2e1d8348598513e4719b6d288e1288ffa318957275e37339043acb94cbbf43e8dc9b2d7133f95107ab9f971c33cfd611cf9756e1699ae4371ce868a9b4f8bfcb5eb28b488baf4b26c8a5a1bae56e266dbf)))))
(br 139
(br 113
(pk 7 18 0x651844be2bb4db410b00e4637158082356e22f0b88f9073b2ebec81d9d2a8346b26ef15dae9009e45cf21f6611f180766ba156e4a745676b0b6c3a072ee8abba62a83dd9560aeb8759703974b42b0bf969ae43a0705f8a91ef674cd5b9c0232ca33414529dd711f92e83a8bfa23185d25c156320acba9d124b53)
(pk 9 30 0x24ac72310ba7647efd5a757ae33bee78f44bd30be2ae7c8ce2dea36d2dee516da2b09a6463aa5c4846370ccb57edb09feb08ee457ce1b99fe9ce44ba7573a28adb93b1b26c4b4df97188d72616986e225d2be21d29853ca5cfd3fd3e563d17e285a365b94d165d231a246e4d89ca7c42ae9c9b6c281386ba9166b347168ae299d262f449ee1b888756e5d18a90745ab949836ef9b6cae949cd9fe26f6d542d323ca757344022a56cfb8ce322c9d8d89c471500a7c8ca2e366514d9df0e9ee358adc9a3a92248b4994beb568a804d6a627ceecb14b75fae8a5365cd102ca337e45a6b2eb6c223a79e7076ac3e1a6155a6943c728c77a2a321b8886dce9f51450592ccdc653970cf7e0e7915f522c22c8fe97adf5f8372f08c6c4dd169bec5159915bc980f11ba8386f4b41b8e9a617f90dcdf2e916bf662b75569753b795f91654573e19ecbeb8974770769233d7ead2fef45a4e22ab3d06f1259))
(br 100
(pk 5 18 0x892d862aa2f718e42cfd1b44df58592d16da5447d3d5dcd14f644eae9359afd72db)
(br 143
(pk 8 23 0xcfa2329304e294d5a2fdd8551325862a61f91ac36b65d5b89687c4372ec2771d38eeca53c34507dd7d0924aa024322f1babef381f430da9f430fd38644dc50d498ccc0250c57d0defc38fa89e5c4449d094ad71690faf65c8677140783b2eaffa4aab6ab48664864e7fa290fe8aadf1567ccca614a03c8643555aef7850999814cf3ee3ecaea522221aa85719e66cbe514b7362f96436f5e1a44cc216a93382609b3299b4a50da27583fe4621d1e4a66c88d90f9a5c68a6729b771388cf301e5f6571a287fdd684ba1bab)
(br 89
(pk 7 31 0xbc87b9714d02c49df5ccfa820ec122ebadb95be54ef5262b2aa5e9b78d3e5bf3a880553bd1b8acad8bbb6390a1fa2344ab5b6869abde935d8a94a2aee9f73852239d55345ee311af7eb38a59344c36171553e134d718bd99a459)
(br 119
(br 166
(pk 7 22 0x248eafab5e0b3adcf73a0f164cd58b42b8a6926c59474dce2cab43f20b57cd78fa86b99df1d6e7a8e2a81e4335edb3647544124929b640d359df431533c77cbecb5b5b177ba6ac65079acdd4ed0c14f70e9b57fc57b643e497cf465923d4ed352647de4562514b936a2ae647d6cb9751c84ca444ea9957d12db45b729ceb73a8bae408c5262a5b3686c230a3dbf)
(pk 9 30 0x6c43e78aea25b8da4cdf6cbde5d5de4ba47b4e04bc74ebb5ce9f1e8c975d7568f5df8a93554931d080d8752cc87706e4deaf8aa931850664c776144477b24bee36d9b5fe35837263662f4c9246fe8363d8a1956e465e855d8048b358ca4c569d4c8bf5958f2539945153cf50e84dd2162b6d1b42942e7de816d7082f22b6d5dd6e7fba42f58a81aa743e4c1da92dd727184aa3aed1af5118a7cf3f58be1db30cc9bb21d6c1561617159dc473641ae3932fdb59da0ecefa7d7b240b511369c241eab64c6d3b230b77900c9af43bb25d36a9943f475ee4262e8515ed889154b8ca26cdc8c7c8ac8c6eb6c55d7050840b7ba8976fcb9fa15f95ba98cdf6843323290512a25f594b6048eb6c631ff12c860594a1f6d121c2a29a2d16db42347de452ba31bd2f7e99a4c9b89bc550886bd4b24cd117900d5f35a9303425d1aefd5a294dc3d63b88e27652e9b7a4cc1bfa5fbe97b0cf33595456e315091845f4778c86fad26325452194b5506bd123d64b5cdebcadd268afac554faf))
(br 145
(pk 5 23 0x5cf5e751bf3c3a2d33a88b24b56168b9e59cd17a4c6a72eadcd66d2d97d7e13)
(br 91
(pk 6 22 0x1cf362f0d9973d265b0d88c3af28cf3482099b135ef9b2cadc564f231e0c513798d4c5cd364ca6e08cadfa41ff253c8bab26cf996fc28a74e4b75ea2e3)
(br 188
(pk 6 25 0x14f66c7de29a81138cadaba45a9ae446bf5def454bd2f21f18d7453e7de70b84cbd2c96de4364b49)
(br 161
(pk 1 0 0xa1)
(br 109
(pk 5 14 0x4dbaf2d55cebe6ab5eae61709c8cfa591b5fe5ea95bafd263)
(pk 9 26 0x373ea6a2a1beb00934eada3108f1164beacaae31b56fd789be326338a4e319d4446f4275b938ad9c45de57e73cff1b4885d26ea509ebc8b756565f504795655d30f4b279230da7d1b8ddb75c948dab62d94f9284b29aafaf28514b77e368c926a446fa3696fb6a111942238a2cf5e45a257c9a10857effaa12e8756e4597786233fca57a2b55449685d368ac8d7f5e2d1184714b99a5cde5d1db62de7ab175732fb2a250d7d0762f704b32c669c37150be8b29a1648c824d1d21db9a7b63684be54ab36cda1714e9b64462d5f2e69a3ba1aedfe4d6d9eafc2b2da322d2dd488ef5128b36369764c673c06edaeb019e56d349a5aac0dc34d5ea2a246556bbd33fdf4bf369f34c1bcd6d9e9364debc8d7e3e912f2f53726306ccf271f5a6acb9de83b17b645ebafcafbe49b0ddf5824cb7a2d6d3ca2cba3eb68e85633c422b5f7bd343a2afbdd17a9bcf0cf27187ebba5de26990ca6f4ddb7530da14a07f5e617100a4db61169894ebeef0d31f2d0b6685cebd2646ac0dc5a234d569f2eec82e5e36beb6d6ebd2b54a25351447362915f90ddc48b44a6975f576275b9f48c5aaa45931afe485))))))))))))
(br 135
(pk 9 29 0x3a4f6ec5e2d192d437cf41f4e81d9a16a696c2d22f24d1bf5e2696bcb8cd69e1ff0390ee60dcef278dfdb524d16a093aac0adb7920de81b9a77b6df4df24c313bdeaa7481c569f3e2b057d2d81caf36b3105e628da05a9fa6d94d4ba072d8883e75e4f4171332ef0db64d5ac3fe8ec3aaceea914cf957eb17a7a55cb97631f05748ca48bc4edadfa71476c9ff279a736c1db20ef744dd592bce39723b296d38aecaf63ef2a7225b2e652f25788e1096d3eeea9dc42afc6db6fd1e5f59fe935eab4ac88edb585ecc368501bdead59e0b296d86a3d6925abcc50bba9db1e98504fa9d9b0b5936da91c979c67def0cf270f45ebd7f89f74bde6fe575622024a56ada1e8dbb6075aef7ec83d7fbc8ee3919e4ebdec7cac4fa61388b1f9a9361845cd321794a6e28a49ed912d68ba29f28a874e126476dac2fff9252f56a2d5fe9f16aa514f27a22d75b21f3c8ef9a1df34af1ca6fa5972e81cb44ddb36f5e296619bf3eb5b0167f96a452f16cd75e377655a6b433336afc6e3c9be2f3fe691f35a1afcdadb1884aef331be1f4519cd95b3e225bbb4b)
(br 139
(br 171
(pk 8 20 0x378ad91533cccfa037c9645e71043e49c185d43feab99ff42ebb850b2dd3c8dbf53c8a7a1ea893c740aa47d7142645661f1142910880e7e1f8e126de43eb70f41f4bdb13cebf437301eb98e44427d31e874cc0ea2627d607db40fbbcdf1371b975c40e09b0888b43bc67102c1c05b3f2bb43d1d2bd44669e17989de792a9e5de5a43413cd989c47fc3aebc0e414f8b4fc2df784ff93f3bc0e4fdb12c7eba1ae5dc9c54ff5ccbbb31a41a0de2bde16f9184ee1f91fa0dde4dd25bde1734e0f27974154cd)
(pk 8 29 0x34e4c62d774595b89d0f75ecb81c9d0dc0d0ea7156b4193f5393b18c8a49aeead4dc9d74f19972a38c9bba54e2f4d03adc0c545a1ba914a78133ecd2783fc62abd6da6abd51b07e365506e5edb4d699ac9e0dd49e8e309b82fd6350386e00979a55af78c11e8371edeb6cc27f730c9f5ae66f8894aa74d5ef6d83e7d7163e315491ebfc65e2a6875de00d4e7ee3569ff3e249bebd1e9c1034bc29fea2448f4b2225e87c44ddb7e0549becd24b584ecc9a196daabaecc6bd0109d3a1b2fd34a8ff5fd68026d14acc44d7142f53364d0f64d7a1e8cbde8edf587cbd6fa7d7719ff4dacf224fd393e3d116c9380d6c97813dbea7f85e0b625b6ebb26b1fdf93e3fe69640ce4f643529364897c54b))
(br 143
(pk 8 22 0x7e1b43ebf5517eab425f84ccf8d361683e4f4d8c56ea15636afdde0a8eadb6843d2b195519ebf2fd9a48dcebccc550d2b3bc5a4f5d0ccac3fb228903c8f81c9f5d154b46d1bb6469099e90c268b156fcfc9e6115fa1352d1303ae64126d3d0d4497542b62867dc69256d924df81c1ef48dd972d91336fbc475eac887ad35383b5fb8b65f4babfee9860848773076a701974ef1dea4dfbb29e7d0e2b170d6bb657e66cec909e6def09eb5546429c71409eed4e3277a1ff415249d9ea843bc54322d1259)
(br 119
(pk 8 25 0x6d97b25772fdfe14d62fe7eb49254ef1fe9ba1286695a9b3d26c6c923baecd62a3d3bc364e5dc30ae9a9fb821abde275dcff53ab43a7793c542fddff576b7a12ee7cfa7abfe3bef78c0df18ac53eb15436303c9ff6769ad7a9f15e96c6bfe4da13fd771820a8a9b52754924debeb4faee96368a9f58dbae1d6c8298fcda7c1bbb8f57fc96cc12d3c6b8ef152ef740b03facd1cbd59f0aa85d6e65cc9e7a1d0a44e9eda1b53d44ba2227311b53ecc5927edc7e791b53d1d91f7505c243f5d0e918d353d5b8ff8ff12d44c2351e8b43a77adc59076938c5ae6f78fdbe0ff8b46d4f5b04415b609296d1e93c3fb984e266df936e69f4b24d5b5bcdab)
(pk 9 29 0x1c11647e9a8749abfd972aba88b2967c9fef5915f4b5a61fcd04ddb5c149a1adb05ada3f5bdf9b7e534bddeb9b0c5a7d0e459de5d59e35c37bd17f363df7775e9a0911c23f53f137348b553bd6ef24fbeb5b9dfb64faec93e0857fdbf6d6f8deb0224edabb19e554d6da85e56e83cbca8db2f0bef5d26d9ae2aad1dd7e8a7a4d83b5f8888e22fe97e55b6a12fb699deea3611fdb4fa18c4dbebcbab704942ef4919e5b3e969adb275e37285b6d96e8cffbef1699b2e20dc74c250ae8329e3043ada27e98cedc8ab626a7bbc9f36ed837220d40ea7b6a909f6d1b61dadcea88fd47fc0686aae3d30ae67e368fc1dbdec7da6fa3d4fb7c4d5a7ef91dc99be5d1f8256e77968224203da6b9ba7e8e83aab8949e6090edcdb69a936d7333cc7c4c6e9b47b146ebe8fd4334fad6faf03be25a61c7c4fd42d6d1af2ee5e38cd7f831b9c98da44827bd1f0af9a260b4fc426e934f4719bb213ad855fa9eb7291b76e6c28332d748c9044a7d2ca6c35e45109b74db627a95cc292c7ea2e34df207561e437269f88e8756e2b9805121fc36d850594862cc271ae1b539d62ca2a2545b67f804f48b35b8d0d5f8b934313f5b975c4d66d7969))))))))
(br 172
(br 92
(br 139
(br 187
(pk 8 27 0x291844fdeab48b1303a4c1f1171e7e1fabb3d3e2be30fc9c55260717b643acb11fac932bdb3eb7f882fafee1fcd5f8e3890fc6a6b038b2fb9a55a9f1381241f7a9c8b47dd8ad3cf2ef1f59f9b4441f1797e520e2b8f2d1f59b55b2d6e2c8bc3febf2793a2a2b7dc557e4f56a95eaa9c6ba3e28f2adfcf24f0d42f376fcd25638f1bf7a32ad1beaddd1dfef111d7fd6da274ef2d268391f4e01ab5fc7f36ba917152c93382acc27f538cbde0bd693c1085875f71c8261f27409ed8b3d42f2271716c7c9e0fa926df8df1569dba278ab4efadd51e3254fdbe9d53a91cb45229b3cd33f8a1f87fd4dd699aa0b273f60fbdefa551782d7e79fb8a93c758ef6c83c56281f396d9b)
(br 196
(pk 9 25 0x2b7eb07d1e8ecdf1eb77d81209fd7d256bfc5a7d6773f1f5d6a08c10bb2ef8c25b2f7bc9fefbfd6db93279fc9d1d2263fd967e7527179fb748737a5913b95c677e09ec87ea4ad0f91e26f9734bdd336d078fca4daf78dff7e4e6cfaca9de0247eb78f699b4a5b2fabf2087e9bf59f5fbcb3eec4e96996ea0f94beefabb22dc75a13b369e3909dde7f8a1f837b2fabc9d1e98df7084f7d48a53db2253df2d26c9b94c1e17131acc4784fc88261f0fc2e07790b3abc825b6e2792aef057dae3f4dc2e4de20fbee3138c1e1ab307f34e40ffabed3487fd3e9b5e8ab649bdb1318a4cd6fa3927beef207dd65b5591e2dc7c9e52a2d9e47cdbba2753a1e7f9489d9f2cfbbba42f5f8d437fbd7a1126c4c1f5faeeb4fe2fcbdb20fb4dd3f589d5680ff76db4c1f0ef56bdf7ed307e4c72aa453fd5ae27f09bd697dd9e931109c1d1e4db9ab4b)
(pk 8 28 0x4c4bbf4500b8d343599fc40cfe3457ed36125d5f9fe8f1797f350d35be9f8262d498121f7d3bc6b8bcfee3bd0e5c47d395f9f9160f154fa24b23ee457e070993c1677beb8c4997b8d5a35ef4fe6bdb0e4556d1555c1ccd31358b24dd97d13899ba35d14d511cba8689526413f9deb703b885df534d63fdb07fc3e01e6a782d33134989c2efa2c83fd4712ca689d0781c1f5af56bb79)))
(br 135
(pk 9 41 0xcb9127842b12b5e7dd752bb2ece857058344cc2ab89e7286a9169f41cea8139b1eb3a272759765a4d549b09112a69c621719436c9377e5fa5894ba0987213791888949af41bd5b265dda914fd13b2e1ca1a9625df8c97e5a25c326cac4e4f49b2e613476c8e5773748b75e175f92c2435ab252ec96ba20f522a874f340689231db1cad7eaebd0d11cea85aba77a1be8954ebf224dafc455e7d792ea9c4a2d116d26c499b1e89dd7432581db265dfaa888c42e86894bab64d84da98975d9632aa2a9e95e2961432b25934c49f2275452ba253bf8853902bbaffc894642955fadd7719fe6b27a4c9d12dde17fd9e55825d44b2d894162a4eb8c641292174597e4e077d112bc722db6b30bc26fae365a9c82fae2845a5afc12eae22b13149c4b5d9afcb697e4294366917d2ee2803bb5ae8a3165cb5e3919e15df513b7350bb56a50d34a9c650c9bbf2edb496551290fe94e132b660995ad9357459f767f8a7d6566d8996caa252eafe6a1f)
(br 143
(pk 9 29 0x1c4ea7a6620ab13039fa2949ba5d07a83b6713122c4daaa59b466877e1163d132e81c213f8a9496859778592b3910e7d7eb99fc668277f18169e38b6d0d43554536caf710b8c13367507a1a758c558ac827e2b3bc1c3f5d08225877e336d0592a899977e4f2d15b89547337420b4ef3fa7c2ee252ad0ceb0fe6c72458a93cda0133c551543296ca28268b37445ed866263d6ddf8cf8cda4f920e4824f3bc4c4b0b5f85d15362d155c6615f9f8ac59309ba8a4f1571b32e8946286848adc5b6d91f8eb863afc2458f49f892e8e4a4db6d221fa1a22ebccc0f1e27cc10fc751e37aedc533b13e3d3bca4df6cc9166fc23d785a564a310daad98239133c3fce90fe90d7d04e1894fd80599f6fcfaef5512cdb5631435d47e77974e4439f6d93e8f18beb81e87b7cef453f87f7fc61f059368e5593c125e36854adb9a7652a6ab3def65b1f719164300b7c4c0fa1a1ffd90b88b252ec89045cc4cb207d740e01d59b5fc231e2f5b)
(pk 9 23 0x1b7d42b5ef0c5a7aac0f2be95e84d1c47024b286924326bab6e95c67b4c0d0e4fc57b30f64fd3aa2bac50ed942b6ba6db74db8f36db431d92f4faaaab263d138275a3baefd274f053e0dfd2fba62fe85dfc64349dd9c7146d43253f66d4b24ca599e455939b1f5f18de1ebbf2a2902c9a6fa9d743d9f27e6e3c9ffa29e31be9302e6ef44a752c97aef38266521d295ef129fcdf1e9274e9725496c477d164d6315ba84af1e122fa7e43cc6666e93543d41ccdf7c3d75801e9b7d08dd863b20ecd6ea66550843fef7c16396d15736c3b554913a6a2af5156cf1b63c1eaaba85f640b9be7c559a3addacea4aeca4da378587241e21250ea72659b85d984e83cb22686aacde6df5a6bb6254949a84ef5d85d608da4e1d5ba1a312ebea7893862967e5587c2ca6dd53e4d4e4bad3293319e928f04f1))))
(br 171
(br 120
(pk 7 19 0xef6d9f6592cc21d09488da149fb71d64e4b75d0efa17d6fbf13e82cd1c4280e6a50a79ef817ea2b4c9e6e9fdb25d5ba08ba37d3e1433d3a7e098fc130a9ae215df71ac3ef2209ccd8da35c9b0fac125a3b2eadc725b872da44390ae2039266c8222b77daab8741f582393f107a5addfd6a0952576e226415b9749ba6fa0fa9)
(br 113
(pk 8 24 0x490b169de14a7c5b629b4853cc26a866168a9abc27be27e42d028592dfa109d66ebaa0ebc913e9c883dde13550ef0a2e13c4cfa4b37472ea85c3a521f042ba01a108a38e5ef8c41f58904b4af3aa9b2abeb6c85c264f30ad964af43aed43551dd7308f54ae2eb32079fc3a2e849f46e1ff478599b21f653e17e204c3971fad911450a9f05949f8929f12a906e7209bbc961c99138285c4514bbf7)
(br 176
(pk 8 23 0x388ef2cf12dec462def1c95ecb2d8fcda15e4d20b2cf4e83e7d677898e3351b83743fdc0a90b883ef2058dc7e6d291deba2dfaf7f1cfd3eb2ea78b05c622e0bdead478c10b3b2062b40e3b1b596140dcf79bdf7b3ca5784061bcc16c82c907e155e0dc45c4cc153843b60f23b0de2eac12969d9e4dfeb6cb2c9e9adea816d9e0f93d6e37bee3f8f659ae871adc1165351386e6654b1052939029e95af2e2feb5)
(pk 9 33 0x547e272cbaff4384621d0fd9ac1198fc6e6d5b87e2e16bf74cb70dc9e6db98c2eb99f109ccfc8d644212e896660d3766f749fe3d2eda6612ea7e48bb69cefd2d7236258a90b2130f827f70590cd54fd6e28e11d3edd7710e86a9f8b5b45516d824ffa7bf625d7051e6e84214fac3375c3fe7e0776eb5c6d7793d62691287eba050d910fc4c17f4fa0e520c2aab043be2930de841dee29b3596562f2f0977ea4c6416029fbc870975c49d09d6a1d7de4bae0fce3737bd3e0b12874bbf6843f070fc7a28e9b3303bcb89ac89ba699083342b11f86e72092d9ef8265db4a4c6b19fd5a94d884bf68075a7d0f97432ce83b0e85cbab70393a1b93d542d49d133f03e623909e9aa4c0caa310e974dab707c7e39a108f211987343c4b12dda4b52e911ac445db107d6f8c23add3e6a9de0707c169bd9))))
(br 165
(pk 8 23 0x5b9541f568cf539b6d62d284291db69f5629b8f9b6109a525f716943f4c88950852716d3eb711568ee9327c3e2719e0a328b0cae82622508ccf9421f03f24aa9626ccf04a708b9f24ae87d34aa221b9f81f099a4b15233c53c10dc478c039b1e98648b4df2ddfda6779020d763e3d12b4cde109fc287e36a70ee56ed86c5aa78f0fe1e017a5241f11589fc7a6f34938b3e6c7ae0ae6a71ae1ba1e779fc5a53b1936db93137b6642d294f2fc6d6ca1e3233d7369b6c810d898d2441d92548a6c4729618874608cf5ff1ad432057fab43549a1e0522b5c06d8c6f1dc1634cfd6a2d4773bc125b49a6e6b07c9659)
(br 161
(pk 8 21 0x19f62ff098256e5d53d8b888a7413662c7df9a50df807267dcc81f393a624dbcb1bbee9f7bc8137c6f715dca57e3233d5a9365b1f5a9631437916c648b55dc5de2166b4353fc5a88ac53a2d517ee5d939145aaed26fc590989db1248d4094fa2c5a84cdf1ff00c9ccf24c03fbcd16a2c9f7b137d34a44e7fa9f8b2c45aac4cf276d704d35d65896a661de2a045fed92668b2663c2840de4bbbf67453f78919e3919659d7cd07c5955)
(br 158
(pk 8 31 0x1fa10741f6d4fdd9755a09992ecfdc4a1bf0df4d712dd0b657ead19250b8898f452eec429c69207cfd542a9f33182935ff43d773fdb6bf478de051fe743fad3497f1493e319cb27ccba138c52c8c2a1450196cff65c262509b62df5fab4ff26f7655658e4d2a4058f4fb8895347e32bf227bcbbb11543ecb9b2248b5683e06877050f138c134974773bdef4987f7e22921b9c7c8db62294097f77e338dbe5d851b4f396304590e828de66cae54e30f5ddbde0a1fe5c55c593e7cbf2a990fce4279b5a914abf7)
(pk 9 30 0x93112d5b2b74d4fe718f466b58ae9568c12683eaa713adde492a2086e5db98ee2aa24cdd293111c94975b6e309a683e7e588130ec2999a43f16adc37d681aff84fd31ef78d67a52b5029c96cb1ce9b7f427e09fd0f0b247e58b5b3cdf675344e7f7bc7b242d4fc1f675c109ac53a2507af2c7a7dcdfe943c87c7cb613a744e96b16ec925a9a59d37d5afa3b91ff774a7def2a2965d3924e94903bde4e392db3a2c9c599ab41f2d9b7ee4e9f787aacd8667be391df627f2df1a6c6c6f27976371537c774fb2c4edae5891569b616847dc6e3d114b237bdf360d955cd967f37c8f719f368cb9bdb177538c10382dc5f72743640cd8aa6bf49bad1779f37c815692973e322aebfc1ecd7103add1da6a35cff7bcda3eb7f1f0f5fd3e5d9b5424e77975c6458ef8a1b99))))))
(br 119
(br 176
(pk 8 28 0x119f5a9498aae4477eceb2f9a648b23bc356aed1489f953a3f70d37117c65bfdc86fe5a8772d4a6facf702d6c9e87984d913794d1113b72271666c434eba84d34447e23949744ea72d14dfb4d13b724fb484c472d54e02796d93a9a755c62c96a017577936b73bca4b95bfdd990795a5f29ba96a493c9334bf09226dc92a4eaef11c9b22655d148baa649fd9375daeff58b516c42261756aad5dc35299f17d278c10b313ae375fee96152191ab5ec1312c45772f85aa4023bd3b7216bcad462792cadc2201093eb5d3eb2e9f8973400d6a262cbca7ab)
(br 140
(pk 5 10 0x525a41569f5fa6c9b5f82ccdb41215133c964ef)
(br 136
(pk 8 26 0x10d0da632d49d8da9f52259f72d7f622fe7794c69e35cfb95069d2df4d50f654fa494e9c449eba175164fa95cfd62e9933175f5addec53012e4a752091656e9abf279eeb99fcb53bc265fcfde96e3688afd6ebafb9ee9a4f3bc266601e369756e4727c7e9abf6b12d7a9317624b519ea1bea4f404c4698ff6fad573335baa6ab04de9cbd9daf55f544c7a8690cbd137b1ed3cb9612252d341af07bbc437f565cb32250feb0fd4c3b01d93cbf3b102ff3641e21)
(pk 9 32 0xb6a5d44e66f33675e9354925f748899afd5ec7e767b169b45639b56cd97d18dc156371a24fdbfc969daee8794cb9861d95bd25c90d553b335da903b7b16a537a0aafb99cda095e5645a6d5dd0c592b3bc9d11c42274b7ad164f6bd4d53b11d76d225afb13a0212d3a873e2ddac9da93493b6a89b7fe9ba4593cb3368b4f6540c3d25a2cba2b2f88e2dfdc678b25a954df2e845f7656d177dc9b8ee7f8f4da369f7b949ab1ac5a869b6fcccba4e8277652878889d5371a6822206a3ab5c078a89c59476531cda087697d9b72818542a9d374a6108ee239be5d2fb301e1da7ecf413db9d99452822d7ee189bfb93a5d1dca6d22b4d9909d293542e6917c245ad68b22a061d1974a2c6d9f2fc045a92ef5fc4313bf8b26f8fd94d707e45c917ff625dff43c825680dfbca294f14bf99806ef3f73e204a64e9fc9e77c32f4ef279fdd465f7334fab5a4fd9e85f86ade90ad5f87696604fd3e5ca74fe7fad43f0117ca8aa294b19bb0aab5ee9c5669299b7eb))))
(br 135
(pk 9 34 0x209140601953754beb493dd7fcb2e8699c66137d67b209ef3e334b2ed4cfadde21e9bea6704eecd67b434c27bbaf1894f6c136d0064bf2134ed9712e7c52ef3dcb7725c8b866264b5526d6a4fde9745201cfc55474d46b9be7f0b8a95e557d6e313f4704c24b52e9ec9fbd36d2cda77f104edcdb5cadccc96fad3e2d071768a96094f89d5aebd24f6b76d93ff585d770e93a07152e96a8b13acb8b69657bc2077be458965896b53bcf734937f5824db7e13991b5c46956b94ec8b2ea1a53861b66d766fb2e9a93654a51ae458bb4d4b54dedbf8827a0a81cf8553ff58a5de1defad4a7c2657974ce6db93316afc884e96a974e2301a4d9543329ed58d641c291ac1e4d94df8add6ee0452d5a045f9686a929f528968b3ae5cea4e29038e8ac96bb4fbbc205fd942e7b1ae86eb84c4ecb93cef27e6d9c5343a71de8a7f0985d7e9f1697b4e122b4d95965c9686f10d65de29f14334727bf62d50df5a6efcc275522f248385e447b2b278b4ef1aecace3af14591cd)
(pk 9 34 0x159367f106b47fe22371818670ec24d371de9e51616bbc541159774c76bb9b1522c6b9fc214f903c5c67b9a34cd61733134369cb3c33e57a44969de17b934c5447b20566cfea79a0e0354d6e71227bad49d1585fe5fb2a9ac1d8249e77c53ac554ee92f9d64fe32556c8b523658bce8e96019de75a2ab05e442789c4d3d4160fe1a6bb73a383b2e05c037aab5a899d49d116635937727781d0caccc5a75b1f1ae32210179be3345666cba24266b53a7dd5ec09ad49b2222cca19d69b7a5916a119f1575eea5b3d8feac024f5ebeb2985d749b11dcda2aee35d94fd4e4f6d02b10a58adb44c9a23250d3a88a2b65f59f8bc64f743158b82ea65d2776c4913a7e1293354d6cab92e9d5049e44f91953b3e7ecb42e1a66c9e26778fe46e31feec0c6b8fe4f13a7e9f044fc166b33cef294d9274d63f2c976f71efe46b173ab4975c7142cb6ca80481cda7cef085c635cfe2aca6979663f87f2b37342a64076031652c9e413bd1d9fc23bb12f2bca28ab8c2f4e81264fdaa8649d09b8d3444ff2abf73e6b0b9a69d6a5b00beb43bf29)))))))))),
(br 137
(br 89
(br 135
(pk 8 26 0x15d15ce878de89430b8e58efd94c44863214e29787d86de652e70a02a9f48a48aefa8b9c0e6b6c85e1a7b1df4d4bff44d5ce53176ce36943ff8e0de6527b338de55f1c4ce9193a7ce6cc717e0c6f35be97aa57e7b1b832293390f0615575f97fd79cfd369486bfc0bf4f736e21b9ac6f55094691902f98ac57d1bca5ce9b02aa889eda56639c2af40a86e78a3781a67695c6555d1154de7ff864bf450a86895f4d67f153dba5ff8de1f61b9f)
(br 151
(pk 7 18 0x1e4768c8da166e31639733637bff28404eabe114d5ff9908c7972e79c63c29c6323595f084df3593fed900a3dfff9833cefa1850499d469b0b219476f191ee3cb6378c4025f17dd8fe0b26508fb)
(br 155
(pk 7 19 0x4fb3f96c973365b189549bffcb7928e4165d0fb26c67a8cc6e3748a5be2392762e0951ade312eb1c37832350c16879a536c738c1b8dd4cff40343b68b7a6c4c166b418aed97a03178655432cdff85)
(br 153
(pk 6 23 0x839be71ae529df3381cb65797dcf0c07c9984b65ff3439dee241a6cb60ec777162393d0eda739824de3bff22dc6a27f99)
(br 97
(pk 2 1 0x2b2db)
(br 159
(pk 6 13 0x142cdfefe50c512afc8d335edbcce41d1cf942519f3217ece2a1e5d169476f5f3cadf723edf8ced9d4257d1b9b)
(br 76
(pk 7 24 0x8a64a38a03bf43e7c5a69a94348fa6cbf2f1bc2fe70ee5432cc1f6263563c47359178db251dbc1719a10be6d7f59f141bbb1bd36b78759f617757bf1aeba1e8605aba84ccce2f01fd)
(pk 9 32 0x2faf45e8b9bd2ff98de6b52e2322ed7ea7ebadfbcd465b04b88420868db6931bfccd69e7781d45ce5fcd816e60e340d847f3b92d05216fca906e31e23ccb691a698cb899fcc0d4d88e869ac5f5b478e598dabd75032e64dc78a9b57723e52068de3912b3711c4db24f89bafca841225287f57a33cbe25434ccda77a4c7228c8f16dbadbc11b7e167d722d01b64df4796e6a0b4899894da1f6612f1769abba45725b6d97c64832ef6d6f2ddf9b78c8a456501c1bcc4730a89026736d481dce2a1297a3d0d0346f35adee3234fb1406e3515bd6ba3c3a2b46d95d0babe01437ed7aa7680da606a6ae91bd1ee327ede1a9add7ff02be93ebb3201ded08f29f36a1a5f7506cef75048b4db7e20ee76cb64fd099bfd051de5d0d86aeea1e3bb8d95d385cf59e0afd8dea11768c645bff8efcdc693fe8f37ac062f1711eea877677c331406257ec549b36deaee5ed0b65ff83219bf8ad97fe2a030d57c83cdcd6379ff9745cbf520b834bb297550f182f6f31))))))))
(br 197
(br 53
(br 112
(pk 7 21 0x10608b9c75c6de312f8c8baa60b2a9156f2da1af5ffa0dc6317d2acd34b36b9669f41ae5767b07632555dc9e5f1882db24a29e396f131fda55db8d1e5dcf8d76b8c90f06718a137982fdf2df7e2fb8ad701affaee220b5e8a9eca6550a298fb)
(pk 9 33 0x2bae239fe0c7985533d88f527844bada11d2934a7a6368dbd4a64f2ec344d5613e703bdb55ba94c44292847ff14e84db2258e278995ff73dc5e29bbcda6b112d9543255bb02954d6868dc23ff84a559b08dbc220b42123aadf725d6d8c4be56ffcaa119f1deffc53e24a7dc45378e0b00df73fb4cb791133ab6b383fa9cd44a7d0d1afb9b7e8bf35a61a8d7d28aa1ebb8de2f158cc78d2cd099ae1d3e1378c56934a1adbc01b3a5b9a13e704fee3106788422f5da4f1887444a3f7ffc5f2526a3ecffe341b4fbd934bf8e26a92cdc629f3dcff495c267b7ed5a37e972da15dc9a5e08bd25f4f7369ec3ecd2914687462257ff362f91e6437738c53e8d7d7de0caa0afcd9d34a250f37d0e2a8aa68d2f8953ec718954f776a112c6bb0d4da5306a53bb8370a3dcc34329ec749827f72ee62ac5f29a1c3ecda54f618928adf743534bc25ffc9a259f27e1e0dd726d7d29c68eaad542b33ee0526ba7068d5e9b4555a8f1fe8fe72a8ffe3235ac8dfa469bc1bb78b7c92f895d7b027bb3a134685eb65cf9d28b6d29ac551ebbb8d26bd36a35a40abfe7d8d4788cd8d6f37dbbbf))
(br 71
(br 112
(pk 7 17 0x222db4a0bb33df120c2fc6719a152e8c58e3a41991357c67d756366dfefbff3ecd87d8641755929ee0d367d4d7f85c29141d8bb1cd28c4949e6b7dafa1d5638ab0ea3cca6cc7192271a2710bffe4698e871912a6e68ee8f4488bff0a6c8fb53)
(pk 9 33 0xe703567763bbcc0e836dbcab7dcd28719bfc673effd7a860159ab9b2cf4912a7cbefabb8a3df19ad6f3cc2fb2b1d58ef8a5b3dcdaa20743cff47beeffd9b6de506e343a1a98cca6440462d9ee2554f8c51ecdb69bd2814271a4d7d147793dddf64383b1c532219cda077956bb49b8a7c4451c4c78575b66d6384e0c5b31c29545c2b2dffcc79b234ffd4ede38b5911d063a2ee15a515afa7d0f478a84cd21b439b2311f6555d888b71a2acd8a76f16db59bf98e674275335ae1d077067b48f93cfb857352ff5778e2cf645d671761b34af02b4a0b3bcb49bb60ce2af82899ee105c574f67593597be5b05d0a7793d5a3dc645cd447434f72bcc22d33b64c5445d1760c62a22e098fea67b0b83bc934db25ffc29ffe44665f41b6935a138b4d44189f38cf8a35e51e459ed0e79037fe22a19f4d84a21dce030d96e0cb044faa2a6de5fb43c317b468ee3bf8cf71ce130adabb40ea2a111bb012a66d2d8c5e54213113de39900a657ae37d17fef14fbb48884afb1a579ac0ada71a234a1b59ee38a22ffd7a118f5115354ef331740c0e5a41e39e63ecaa9b17c5f1de6affa8b1cb603491bc55e65571dd9251b6fbf))
(br 44
(pk 8 31 0x250bf70551096cb1cb6891bc0a26a1833ee44097f8130d2a9437638cd09acd2e9284aec4403c744b654c77f9284a133ff82e7ddd2b3dff9ecac258e555d82a70ae6f2869a550aed4c8bb5c2217d0b58a6616dbcbff5084c4779aef9e41bee3b49a17c25b6650d0ed3facf41e075c9162a6b790dd42163fdbcb963cdbe8fe2aaee6db6115314e69ff993ef9867ee7dc2c87798567088ac653ebb0adb3741623b8a281dce5b21b42a22ada11088d9ce26e2313eb4846ed12ad1938fdc7fe3a1a2d9deda7dc7d8ba674495e2216fc5304b066e99c67f2156f2de6729910cf6f791d1741d8c44a0a5d97406a6c72a9355f11720aa6225447aec88ceba754620b12a191ad2a9ae40373cd8a6acaa5bf1dac46dbc1d53ffc831f623f884a16fc0b13a3)
(br 80
(pk 8 25 0x218c88f71c3a68cddbff0cd08e782a3d5abba4c540e9dc3a354ca317cce52ec93e2acbd2b4091b6787bbb9b11a32bb038ac397bf5e4e2ce5edbcac5b9b3885bf89a8ac5f3efb068f7fe3ecd44b65ff95e8f15663fcde2b5d2342e8533638bccd08ad1b6f15aa8da23363aab50affa8cef3a98a1de454d6379fe92b7beb8eef9c4fb31930bff2368466d2a98a9557a868b2e8533496395e8946b8c6f35b64b6fa0df424467ff942ffdf76c5fb799c66db9b3ff070a567f215d0b3b59b9aa67497d169ac6f5bc565f34e744a1df4d28d4de95f71b)
(br 113
(pk 9 33 0xbcd90c5b2a233e306c77fe65772ee6f150caff818694cc50b5da53b59f70d17d02ebdf43ed72156bacf7fe3116a1aebc4afd8670aef516cb28bc8a00ee426e273e3c2bff17f6544c8638efa73d1ab0b61b3b4ea83bd22be8293caabd0cfbd29956c744baf430fb0d526bb927509a8bff5fa8c4a1f6c75d8176e6cd28ffea44921311b785e325f34ba8eeffdf5e6bd1134b36b79550c3ed779b845ac73b8a7c453614b686bb49515cc550e6b22c6f5bc337b425bf8c6c6649ebbaded2a1e927f97c123fc64a2bfe933be52825d4b6ac349949f1888292572a7f798a8f13527a3f4b0e694551673d1ece128d504bdd5f567f9ad9bbe88b8d1e4fff991e561f692cfb63b65b736499acef651bd0eb78a97d1e8a237665194586a63f8240b129ce03438497245e5258e8927c181263f3968d53cd5a24ef4faf42669673636b028cdfa1afbf7)
(pk 9 36 0x1d718e0ad296a35d76c8990ef628e8931d466c5efa0575e79057ddd799fedfa1a5db5b898f6f2deaf50812a64187785ea53695f704d06b6c77175caf4fb6598e72ddd977422f4d4bd0a0daeb88baaf4f911c695dc632ebcac83221f7461128f4a7d7b22dc66a9de86ba959f7cbee536d94af4326328aecbba1051d576260bb628ed936d47e98eaf4f847887b147511319c89acd653efa57f93e99a6c156fbf1f4288a7caf5fb8da5339dee2fbae8446bfa561f7467951551bec9f610d5f9eebb41bae896623d4ebfda310b7c9acbad92999d6f08e3823b2bfa328fe8f6bfdb3a8b5faecfb19ebb50d0c7a5251275fe845f58d3ae5ecd9b803562f7d670b6f5f70cbee47a6d4df51b0f3eeaa221129d19f7bf0b722de6b7dcd23251a98b5434414fb8842d5f4db3ecaa4fbffc3eead6ba4a1af4282cef75298deb99167f799745a62eb88e0b2dc19ee86a24cef23399e39ad465500f8c87ffca1a29b14ede02ab718abcc6f5bcfe662649ec8679167b1bc06bb5da195317bc8a76f657dcffd9a8c88f24547a520dfffd36c40fe29b0519a36ecaf08dbc3edf7bf25))))))
(br 206
(br 53
(br 112
(pk 7 20 0x5d4191e641644c68e4e32614d988e396f135cafcbd350c54f6611ca257a22c76994cb9fa4daa8163a1475d6fab87416397fe13ad0af19ff8bccab5d71543bc8de395dd3e6b5ec5117d7194c264a4d8fb)
(br 105
(pk 6 19 0x32b05ef2e857922cd4834588b89157fe3ff6c694da2a3de6379ad7a2b34fbf189a9a51a7bb3719fedbd29b6da4ddcc25b791bf4556da3d737d71ade6d4915bb)
(pk 9 33 0x30a254d7fe06acf7dc55267dcf645806ce832b4be018687478f7765a5cc52eedebb75c0e7f9bead43def0190595352ea1d35edffa4c15d48b79af5150c88af8c1371052b6d05f37a5063777993dd4be072d916379ad6f71b651e6d97fff695e5340b0d4c0b428d0bb9f0077636f6458de01cd9776f00a2bcd1e75877744d85fb85ed2ffc0a5d97c0dd56f339162bf343a3d36a62ea6dd572f329911c4bc35278decea4dd4ce879fe6d7d5bc0e560126a9e951a2ef88afcc538f1ae458354dbcd1e1f6369d91fa500a343bfd5e6056944ac21d1693db2b600fdc7074a448a2d856d14c1c565f46ffe3daad9e6957742cc45d293d1effc2b8f5f2a88b24df3be87b8c6bb2a1cff24985c6a645a3d3fc58138f1171b1eecfb98ea60df848e16958d4c7d9ff97c1c6ccd7dc9e7bbff9b04708eb6030522cabc5c190e7123ed82605b9039ed068f6d87d88b68e0f12b184294dffaee8417ab1aec72fb6d95426f7a1ead7180c57d47bbb1edfe26ada9934a7ff85be317829115c781d948f871c7a5a19a99)))
(br 71
(pk 9 35 0x63c57981c5457cd9a43ecdabebf7687a4d069d87db8b495ccda45bc99cb3c6cd287433ce6d3502de8a67c8b6f3af18bb0af61c1075d7905ffc26a15ff9feadc6abaa8ce7b7dd9455f5ffa1d14d2bd4d8f7c6b79369aa64a063d94c88692b666d4fb6de4ce834de94704ba15a58d028a607424facf0197c4592b3c6b8050fa5479f7556387d83ed36ff0add83ed1bc600f748db7df91a5f6c6bd3297d240b9bbeaf9889fefda1e8f0ac337c22d64697fba5ff03719a40a3ecf2ffdec5fddcd8871b6f14a30581052d94bba67791ae2faefccc7225ffffd1e79cda98b7bd80d52265bc068f3baa65ef861e8c5d0ee221303d633fc57765d987c249831beef954690d80da531e2cd9766b8c23ed94039f16c063be03e27f99d079a533cf8366b9540ecb3504628618b58db45d30a7c0ecae29ac798e53458bb8a4d78d36f30399c8b65f79e6e25dcd48b50c39153ee37dd1a7fdf883e4822fb9473681a537177407c66f90f528079403072851616e2a7fde7fa3c9a882070e71a6a87af4da8f55cff65038a3b08ae6c832b057bcdd3be52916abc583c98853dc1bff3cd4d7a8f14e1c539b0ed199)
(br 80
(pk 8 27 0x3df879f41e1f617a9a188e610a7c47b55a314c2c9da94b7de85e17dbda51b08de22f2aac43d186da52b797ff365ccffca838d297937435eb8ca69fa138dd2813ba150771902f0e523d3e8b1573bca8159b88360e9c24096ccf67ba97df77fed90ba6b1cd64e322611b0388ef22d33a8cff2996d9487459b5366476bd4671654ba5f2aacf16a0f11defa6ca54ecb6df2ecf671a9b4a696349fb780eac6fa04477be9b59fef)
(br 77
(pk 8 29 0x31d5bdeca873fc8303290cf9a8caad914ffe193301a0dffa8c472a89afcbf0b02f122d12fa006ad732949115f8551dd9ad6f089fee2312f84c4a0dddbff0596f9f26d6f33c7bbff051a839a32784cbf06055641bffea07d8c60cc9128ab78c9ff91671a3cc2ad8bb329f3fd0e2a458d44b1c6f3593d6fa12294265365d6cb6c8d4d96eff4a19447eadf72667796dff9ff8160c0bf4a56fe27fee3b617858adb78e1bcb601aed0a9826036c948a728ae19ac148771572cd122217fd5fa6fee06fa9c43236c72f99d955bca8c6f14c64bc0b7a09e95b229fdc6653ffc1b5538bff6d8bc8368e7b5ef9baf271a3339173e6d86e6cbb20e7d8e312b2e82caadb6b08975476f7b)
(br 113
(pk 9 30 0xfbcd4f6459357526aac45f75fa0cff00e7ccbcc9f6726b0e1ecebba7fa193fe57ad25e15d8043b50793d26379027bd16f35326b1e701e3ec471148b2ea0d0788e5c97507e6645649b33cd9d35030c99c32ad0d7af6358fb278a71e01df8476b22de479fac622ad8061669516ee8c599cefa3c66817bd0f0fb5fd9e0aca7e7725b6d87da1d7e0185cd91728d2f11bc772aacf3be52af507a3cadefb2a18ad1e862f5b158065b43c4727b6d43a52e85f07afcff2a9c5a59f20fc85f6b7951e642dc500e1ce3216db2bdf2afbc9f1f62fc8b72b7362dafc57c502058cf8a2f8b0073e675bca656b3ee62e4a6b7b1f7dd94bb56ee81b8cbb2f4397e3ed1e4f168a68b798530b79bee7b11051687daed0e9a85718a0f2945edd6dbc80336867b5ef951ec644f0cd5afae679c7bff533ce6c3121d4e0c567b4faf5c69bb7906c75c94ad889ddbfa3)
(pk 8 25 0x1929af50d1c85695d444332988a1f882d8e5b83388342d859b6c99c5fa8c0d33b8d0c47889947f4caf3156c84f6c050befc6cb9b38656c4400d5995cdf4557fe4830cf95300d74b45ff951beedb6b2fcad366b7d57875713bc5af38ac73fdc686bb5b2999df5465641ed88d5ec5321f692fb8d912b629c348dfa0e59a7c2c75d74bcfa22ccba4ff63f119d1a18a7e487670ad9b2a1afda19a38bd46679b19dc5ed8cdf7bf0b726944a532ea0dd5b611bf33b781784abb159a1d6f22cf85b0cff2a94d37ff9f72f53e8f4301976675614fbf18cea64dad97e66532a96fff3ee2612bef13cadeffcf73bcba0a2f419113eac31718e467537ffe67feb6e275c891a89132ad189ab3eda922a0ca657b1c26458159b4adb051faf115a9a1))))))
(br 176
(pk 0 0 0x0)
(br 215
(br 71
(pk 8 35 0x39a8f3686dceeaabab41b8d1ad2bee07b7ede1bb27fd985d0cff169b59460793741aeef3561473ba1cbb73c7851b4a7e4445eb4b068fbf1ed765d855ea3e6c3dab5dcf855a56543462891c974268f79a6d7a86e70daaeea9f719ed1a236f176be4fe976c5d5bc0753ffc8d18875ffafcd646a0c883b269a15c6ade2e11e320caf4a051f64687d8d6ae6ce2d90ba4a35dd2ecbe7d0be6a21d4d88a1b4a877fea7465fbff694830aaa24b3a147a4804ce0b20b8b332e8d74d5c4ff0fb269efc18c59403bb339c56d59df1b67c8363bdf00a1ae3e641dfa8cf33ba1856caf5c6ffc6d7b24c8916a1694f7a993f0e1dd3639c2a4ab7fea15e916d28d99)
(br 80
(pk 8 24 0x6693fd24db28051ee34399cfbf69b6522dd237ade9371f3889a4e7d298ea65e2b2dcd4793a857b6d893573542058d188cd4c6be373dd9d483a103a1a891f348b37c771171b2b65a5439cf36535e9927c5ebe0f6ce7ce9b78c56794c5a5fffc5d97a0c2e068de459fe6b44beb4a1b551eda50fb2b151114c2c2bcab9c9ed296e6d1a478521d7c0aaa29b9d74e7f24ffff462991a9fbb1911cbea29aacf37caa43ffe5d2b67)
(br 113
(pk 8 26 0x1edd45338f040dede6ecf7e53750e860ae7ded9c875b08f1a3c87bd029ed36648b088a617cce317d08bb50a8caa1537ce29b9d37a52df7e2ee6c2bbbe715f99df15aa8cf297c573e356de2b696842d2b9f64d94fee0ca6c66ea5f796940cdd3ea0f9ce722bf1ad6f677bf82707cc53fba7d82aa671a373baf79a8536bd38b38bbfaf099d36ac5e09434aa9f2f8a614534dfdd7ee334a64bf1f6020af9cc97ccea335aed6f418bea68711e159d19e552faede65ee31116c65ece74082f0a9bbf0bfee5d829255a199d0eb79e6a6053211f233fdcfbdf8f6fba8c67b4b3606ff)
(br 77
(pk 9 26 0x750a6d883eafa5d22c296936b619c76cafc2d793781537f721f890746335f985fb0350d6c8abee095d46bd220cf27682cb62245b88515a6d0fee6dc7b4ad9531464536db6b0b42d7bb78830a23424f8b5e64f47a6a55ffcfbc5060143a2576fa0682c5d8f2f851bd7a555f97e44d63ddbcb788ffe2ed09f74a3599fdc0a5b717fea15328e3abc81b8b4abd478a91605e76c9ac457eb7807ff8cc4684033ea98897ce36fbb1ed54035d9d7ab7dcf73e052de445e8f1ddb6ffcbf324588b537dfcc3eab9aa34657ae7798de135bdff96f9f5d954bed2a8404528a8ac0df76d9749e4597d0cf3ca2fa6fb1f55f5ebd4d567b9c573e553abef1e09a874bd358b15a34e2fc277d461082d0c8d22d291fc4ce114096df73d9accaa629a2cadb7bff39e84409cf36545b14715b3c458167c53875fbcb4afb99cb6f3739d4ab3606ff)
(pk 8 29 0x44f6fb94d3635a84457e33fb9ed3718caa3bc9fe233a14858e5b79418468cfbdf8eab736ac9f73d81aebd1a7d5632197909866fc8b0a795b20de489e54cf36f36e84eaa17d2ed7ec7374b69b448abcc8b278566ffc73a2d426ea89df7fe47cceb3c553501ae9693ecf20379ab7d5ddfb650768722c838f2fbc9f68cfb54cfb0c2d86a2432aa15b23d8288a8caa86898a62af322de426e3436cf119bb384cef512ea25b28302f5db28dac2991b78530a83fb9a5057dd46337f721f4a63389430a5bb915898cc8b65e4a36f28f128847cb5b6cb7ffea1014a63544db623725d35a85ce339f63e331b04dffaeede5556fdaaf)))))
(br 105
(pk 5 14 0x36b7a31aa9df0c80af46f4d5c69f2f817ae7cbb1a690fb)
(br 224
(br 104
(pk 0 0 0x0)
(br 80
(pk 8 22 0x1d33843b4bcffce2d2df8e50c19beca2a0dc159506097ed8edb2db690c55df1b5b7362368415f759ebd437ecc29b8913e8de73be07a315b38049b5bda5870ad242cd4f8bde50f7d55f9c4751bff1bd1244e948b71ade7b553c206a8dd2834e1604e0e57fe220137c8b43a7cc9a534a65e72fb7bd0601562a879a8568dab3dba546caf7a1dc62f3493532d29b5f75f3ebff294fe303cbedb1a35d5e49ae956f2e958048b53)
(pk 9 36 0xe3739ec3ecd25291649f7a34dfe08addf33af4e715b3468bea7e6159a8a70e2b1b11abe1b73b8da543bcc56ba530124ca6fba1f3639c0de601e55eb8cbe7b33aa80328fcd5a1e7c674220f82f08d7436d8830a6d3bea346cd816f4f67074a75878f7c605ffc441f74205458049279afa98be031b439915ab338b5d7bee28e076544beb8b43c8b71a19df0300cf6a1e45999505a646d0e2ef3804337a2ec68be2bc76d0bea62d5e86dcedb36dbc532215832accd77824596d1251dbdb6f26d09e947380574d26f1c70c2f81c0c072a4094aac56027dbd1779c2c2b1bc06db71afb4a8601058cf7384c362201bbf0608913a505e0d085f0b3546d03236de22fb822070660406efcf9c100feefa8622cabd438a8050f9b0166d0601368d737d3e05bd153ee771b7274a879a5893eff4fbff87777c09fdcde45b8c13b7806be4dc3aa9c441e0e0671b7b28efed8be1b83438ae4c56a7357f)))
(pk 8 26 0x3328670a1eb7876a1dfb2de5706c77dcf64185174b45dca4fcd4a65bddf38336f336059241a05b1bf62b51a7d7aa4cee207514edff8de8921f4a7b719df5bdf48b552f90e197b4375d5744a4b8c87226b5bc0aa6055205fa2ba10fb46dd84fe94de5f34a7fb7828ef94aac83509914a8741bd8ad1ad2cd88f9b73fdc022ee866a362a9df15dd80ac7533629e32ee34bb1bc5f422affe330bd1936de4db1d3e45a4a3df72e9d5b4893e9bd295))))))))
(br 157
(br 180
(br 139
(br 113
(pk 8 30 0x19ec4175253698a6ceb30260d7e2fe6d06533591f09b4dcf5ff7f8a513947657e3656d621bb4f9c26963f199adcf1647ed3775ce4da880d5f7f34d2d76a1ae213b744b09e8f904c969bab12d160bcf80626eacff29b9fc63f8ccbbb143597a201afb28fe3fbfe02b1d904a1ebb1dcef259fe392e8ae0c022c6e78d67972545ecb85c9e3f1fc6e17f126c7fb126e392eaec7ebfee309c9b8e496ad7c839d8ae7c5d58f391cd913d771cc197cacb2e6981d9bb8cd6a21b881412b2cb85d4c660d14d4997e22b69cf802bbbfc56962f1f8e33fbf27c965b29e7a313c25a0f653e52e26c93afbc8965e2fa2dc63fc708ebb1b)
(br 106
(pk 8 25 0xac667367dc67bfb8c7fcb06f6726ad2af1a46cec7f0126efc9c33e294fb126c897f75e4f4edf73fca6e786e2e0a736779044f62ebc9bbf0a68c993c47f2298ad3c4f5ff50b94d182ff1d1e5c5187bd196c2f1b7e272b287804ada6239f97f8e650061ebf0a5c8fe4da5afd97258e7c03447ff7c7f1b93cf7d373b1fc28985246df8042ec7a25b55c4868898a3827ef93c37710702ac46c9b4ec9659)
(pk 8 29 0x7ebead1293f967fa49ad8f8bc3bf3806e7172364c7201a8d0dd722f435b22516a5a6e75bb0ddf912663f7be6c1f8e5cf01a2c4ad95c86cfee2a35dad896d93fc02a449259f985267f9fd8ec7c5453ced95c86e1b4dfdc1244cb4123bb2c369f5aebf5186e4f621df62097bd60975c54628eb5cd518a1a66ac13d888b59e56e24b03ae536c7fba8f4c56890a14a2d3632e4e154cb15f9ac0d1c92cb2290991607148612589dcd89625344b10503cec87804ba073f04c6e29331fd1852ac033fe72c496397397414772c8e7fb829783fc76c998e562c097415467786f7e174fccd6bc6e52fd971d6ec374a3bb9f65df8aacf056fe24476998437fdcff0a3130301638b23fe34fcfb8b21bd47f6ab06e135fd8912525e6637f0fc6cb153e3)))
(br 135
(pk 8 25 0x1a6bf29569b0db9c65a6660b53dd7838a78a2409833ffbfc731db6e2bfe89418ed1457d6cca3732b9ed30d5d5b22d0ddc57e830a2985296891282b6f1c360173a2c20cc87f338ebe57c60512f6d1e32170072e33bf0dcb61bb917cbf7f94cac54d61770436e7271ce9b8304f8e7776c035f7185a655906f693797131d75635b65b62b5245b2a0ccabe69b912f9ead15c7acf178057ee74dd88fc01b64374b6047e2bdb0b9b7ffa1e01568bc25df991ffb6e8a7085d62ce86b9fa762be70df8c4be788e44a0c83dbc7104ad8eb113362c5f07719dc1381b9e9c29db0201d8c915859f)
(br 97
(pk 8 35 0x7387f1e338c6bb9de4d96cd19b2d158232a5a7fd98c328b1fd3724c34b84b5e15db18fcd99efb48f6c8b5a633ccbffe148fb932dd8054c2606e16999ba8f09e5ab5eced9a4da8f296c6bc2d339f851379451afaecef9ed73e68279be084e267fe6bc673fc7c67a8e4d5205db0fe892d589e56402d35122c67ffd09a41680c9e9b77d99cd55c8b7fe592ee24661ba8ca45f2b46358292ba4a4d0f26eebe68bc8b44805727232af8a9844e878cf4994ae57601e31d74c5fd9790b9a45965dff92d12a2e3253584b7e83)
(br 151
(pk 8 31 0x1346526c0acf29406ca075166efb45eeba1e37ab4563701bc37b156ef93fe328f658bee4270749fbd27e128eec373da77649ff3427ab82f59bc5e2963c7ecb5ff1c764ca1e13bae5d7c2d8aec6699e588be24ad06ebb5633dac65afa4a24ff1f8bd5a87a3ccb76cba8a928ed9728b1f6cde3268cb2ffe491d44f06ce80c9b12cd4eccdcdfbb5f66322c8fca4d77db6657786effdc6cb01cca58b133bb0132ae5ffbed4da25d712a1ead1bdc6869ac02522ea1)
(br 123
(br 171
(pk 8 30 0x4faa8b394dc8049b57b642e01d9d7c12bb4f85aba49bbdcf9a3fa7cbee0b9ef227378516731f6fcd654faefc238c0c7f2cd9e1ba424f027344d8197d678b2eb25d3ff0704f73d729268dd9bb30a53eae17dfdefa89acb5e7be931ddc64e2cb9f0670466ff1e674cc720a3aca0d44b5ccdacea39d9659e18fb91acba9f172483b372e46e20d5c9fffc496b2fba89d1814720971a0d3fb651996e4b3c0c5d77c83d8c835199edb28d5eb2883492b8473e4f1958d34b200fabf859e73af1c9994b2e747be0c06068e67d2c8355d967f39f3ee3a1)
(pk 8 22 0x35785b6ca18cd9c602250d91a5f766993bba17d764d1ac9d0747361b71947c201b91771bc138cb24d97c597f2cf8f01c0277dc122d06061bf76a13fb8225774a79c66f34dfb903946fd4637f29ed56a866c926fc78a76c8b28ca3b904c1b9dc6012ee581ad0942509fc0f8ca40d1c8068b0bbba41164bbe7b31cf88f84dc123c9b9ff977246a9b2e5be310df58b0df9bcb1377398c5ccde501f5137a9640309bcdafb28a5737632efd46ffe348d77cbb46f048f2c8bead4edc1164e542770eecb5cb2929067f46cf82637b3a4e270dd9cf0300d815789a1a2f1dc8b0dcba2fb35fc93be3df76c0a766f8952537d8bf948d52a139e5a308b50233728e7f7bd421b8ee2737caf65d8b2b19bea1cb39f67f189fcbe74b))
(pk 8 32 0x2b181e39f3fa6d46613fdc10fe8b6d06d31467fb287f76250d8b4bbe71063b8add95e2d73b62d6789634ff7e2ee8dd472e085c195f85d1203a373a767fb22f9065f73ca518b281b761b00c7833b2c228eed484ff1129740bf5209ed019df064f9fcd26a9364c4cb57106a309acf9aebca59462abf7d841f59acdc4a7baae170847252f2cbf69d76d585776cb3ab8395b73613ba84fa645a6b6dd7b2ecba10be4fab5d508c45ebf4dc345607626868e4b25085957ff8506256321a8eee7aecc23f81cd43c62aba355acbf5297910734063b9ee250baaef25346891372efc29164d2f6d9ac475125b65c669b9))))))
(br 136
(br 139
(pk 9 33 0x6f095ac3f66cb8cfaf09aaf3e51bfcfba5946e3e71d7d156b2cadabc497fdcf96fc1c88b71dfa2594fce386a633bd72135271fbcbfbb04c041327c8b2ff4bc2b3c96cb55cabdcd7643a328e76f7cbff788e6f8bcc2ce41aec8b28f9e345ff197dfc71d1aaee2ebc02257bcdf11c6e56019fbdf37416e2c0e52b8bde358fe894cfb1f698a3e3e73f84eac2ec70f70dc966755efe243f37572779ac474ecac378313fc64ddc11bda68792cc2b3dce8b0afdc09f192d2144ad76059d1c94cfe831dc8b7df29efaa1a1feb9009ac375f8999895ce378e506534324c5c7701a5e7b29d9144e303a89df3e6bd640f44a1a01c993e2f7e09e3bd1cfec9c6022f93c8e5ff5e71b087f9fc717cd305d0d03970a3b5ff138189e6eb2a94b3fde1dd93885f9cd617fdaceab9a7bd7f360eebb1078cffbf59e77cef5c84d0d0ddef95bf74ec47309fdb2366d38ccc3d89b8ab50f1ce2471c8eecb85c968327dc5ceda3ff5e13d5ce2ba55cc471563720c37c4cdaf79162acb13cff8d5a8d55dc496ca9b73a1df9c6c22b9a59)
(pk 9 36 0x8f01fa802a43282cdc2e5692948475d153de7c6fbafc738f9c369b097c4070cf1b319e4915ceb60b9eebe3c4b03f04e38f98e2fe5cfee09029b3bed90ba76498f0db9e18cba080f0c5a263303863c6ac5f4d93f453ccb8bb4729351ffa3d988f5ff1a199d00d1920d4a9370ad6cf8ba9aaee13479ae19c7e50c83606660d95a74f18ca4947f6ebcbab9a2cbf2728a3e242a4b873e19065171f957d3601e7c9f2aac299f2be73ffb84fca13feee7e332c919ab27c3a65d44a12c332e542e1b779b4860193f0d95079bacba3dc53b27f9cfbf529437ff99b938ab9f8b82c3f2a891bb2cf63ac79d42a7ead36593037665150d81a5d7130dc822efc1ca2fa9fb8b2c13566915f3aed72c737c4aab9fdef0d94c37833ad18ccaca226c668b9c333fff9478c33748571cb2fffdf80e3f7743aac9f9085fbf0b368be9f1b9460fee0bc489d46cb5dae4f65e66efb43266caf6153fa1a1b058ba6db2e74f8bd7e699aa1289425e9b56804fe335f9acaf509dfc67fece56bb2e942da51e73ff1fa919745c666abaec16073089da652a1e2b91868d12838d))
(br 164
(pk 9 27 0xb1582e22f050c9a68f4f852d43207d5efab191fce23a4cff23deeec721722cb1e3072655a8f4f875265217449a4d69a37b8cbe0cea54bb05c738d85f77fe5d97e7d67afd0c0245ae68f7162a1447293581903925fffc9fe327cde337fe8f195f964bb13b82ad22c02397ecff30ba6347ec272f0affcd72ec02239ad0ca544b1ca48b15098de9ae301bffe713f122f93927ff18ab4e9db308831e2fd5a069305b8b59e2bc62ebfce386719938dd3ce4f8050d1e17b08527c6f719aff738c3bb8de13590bb1c26174a6ed9d56b88199bd9e5ff3f555c153449ebf77be7f804fb91cc286b53f0c916ee89d24ef8a8de0317f073effdf72d5c6fe1b18b86a0303d8984cd26ffc17d8aed5bc67f9b6e3322cb1d0e8446ac5ff9df2f8e4a962fe2cb4dd4b50185f7f4373ccd7e011280dcff79b)
(br 172
(br 139
(pk 8 21 0xe26736459fe378b6e328ddc2ebcfefce3c76984c3fea2c81bcfefc6b5f9fd0d164dfe363b8b58cfa2cb745c77ed306b3e2765204df0dc47756c9c626c73fac7ee2965aed34caf8e04a53f7f2fd8a728e4797f88e1b8eec719f34d9a30e4fc252db68a273625e4d2cb4c26964d85d18d76b13fda6147dd46ab92c14fe19a606a2665fbbad10fbd893713518fc035793995acb15b0fe2653c6519c837908ccb2278509dc640c3097624f517151a6c7e3ff931ceb2ce6ab)
(pk 9 32 0x11e3f0bcff37cfef794a27bb0197eda17a31a3cee47c34759f65a12fd1f7746948a8502ffee3164969b073d4ba83cd9e201959afdba43fdb6517a1a711b9493f06479efc180eae41bf9d47e06d198e5b48506dd09d97c9b7ff90652621f8b2ca33276d27d1f0c28390942e8363f538834eada14edea64c5ff852ecccb24ba171ab15c98ff06c77e86459be3556b2e7727cbd9d6515d9e86aee7fbaf36935841327fa8066a50ffe2b2c967b293756c78ae6c2b8f2cbf32c1aa5ab67cc22381aca56c78b2aba8d261a69383752933e31ae96305036ec37c6942cb1fc832cc9aae758f0cf4b1b78c723f996ce82b34306a973e4d53e0af7a4c6b8ab8d768f3b926a57a356718fe3f80e7dc6ad1e2ca24022e0df0d7833c20637a0f59efe018d4932a3b90746338f25ab44805955bc102e29038344eca41564b49a95c0bcfb68967724c778d719c776892f0bd1e304551a65f99bb11635affd0c6b9629f7fe3f6d97896e90327f8cf789f4b775fc52db0d60f27defcc649b59358617e53fc4b3235c09e31c6a5fb43650695eac199f1331ca47f9f8527c9f565413f06c07aaeffd63351f8de19eb16556a5c79b537f7))
(br 192
(br 171
(pk 9 24 0x139572849ca19b11bc4b2532896bbafe092ae3565b2b994d33dd5c65861542ffc2cb294c4e47e6bc8594f3fd2406a2762390381a529affe8973c601eae5e3fe5818f08982a85e79e59e13cc4bc13f22ca6bff3f38826a21b8be5af1479c4d72841cda0517e6b3a4e0502898c4471aefff9e1d04cb2ef062d570726d10c0f135781af95cdaa14d83b882b743db8da6efb6bc35d444e0a130dc8260944069b3bee2813821aa167b1797669a38de58d124c79c4c4b1fb9ee1b9c5ba07b923cfce22f929b5f73ee2692524de79c4745a9f8e0e3ffe23f82a2f609a6dd9ee63850160659f23efff88e92b155cb12c46a8c7441ab64268d277bcbe17f498fa6bb33af7bf8355df59f66298a60669946699b93b58a283b37265735cd9f2abba8ccbe267920f74279f34c5c37b126e3944ddffc6576796511d26a6ca68fe20484c9ef2eaffd4867d49bb24f297fe8f18a1b2936dd468532994e431c709a34eacab53fa3)
(pk 9 34 0x41e335fb284c150dd336b12ff9e05ffcef1ae92459757c1f85a33d9f73284c679fd26c0a31af5782db3db637857ee93fc0453b931c67ba57e9ab12f8f14f2c66009fcd44a7177cb3cb23efe56a337fec726a9a8d0c593ff18b15f19a9bff4d4d2922fd69df1644a5a9bc06a3cfe37afc77138fd24262c97d96ea530ff8eec4d97c6976c714cbd5712b882bab822ca1d08017fe275ca1e6936a1bc6035017ffc762c75696226008bb2c877e2fc058f422cb65d4328040f7ebffc647c4a2ff8f8b82c70044c3714ec4e3ee9de275cfdc5abfaae0a0609f7ffb3051440e1bb88fd8e357555d1d9377bd5ae789d0e84a1658e6341dd1bd47bb1bb0de04f7e7f96b146d188c70f1bd9d05568bd1ebf432bd65ff85cf6d8c5fdc8d7f04e173bebfe6b4946aeeceab50cfc926f7ddfb17ac5c59fdb2b59f))
(br 174
(br 155
(pk 7 21 0xc8ee2eea7e0b418cf1bc6b9161bccf8c49eaebb64a5278d717e38d7b184d922f1c9fa0c16be6d5d81add9ff937e319d6acb2e668ce1a36928cce5c47741964d933b49d4cd96926f8adb57fc02e95dc678ee45b2effc29a63f49fb85745d547621ad637757)
(br 139
(pk 8 24 0x277dc8b69bf6869a697be6bc8bcce2386ed3098b25f99a8c6b13179f83fbf31231e39460e65c7ea50d28fdf8db23be4fb13de37a689b9f69bd8e338680e597dc12ab828d4f78079c651d0d586fac78d96fba48bcee164cc9bbefc587e661b8b2ab9beb13f82e74c09be5f907d5d21343dfb179fbb1137ce837072fdef96f7a1bee2709eecbbcb84efe96038be2f3f28f169aa8def17c4efece9a59717)
(pk 9 31 0x359b0d36d77be0e6cf04df55df74b4494916e228f1f911d8e7dc377edb251e591686bc8e5c44763b48720386e51b101daa6ff18d57f14e5ffe09bede512d3b1e329576cbebc06e897dcbfc6cb12c72d57050cdfb155c6ba1e27dd9162638ba35da6b8bcbff25027c6da1df1ddb1aaee09fdffa69be35ec4b171ab15e749acee5a1e5f7126e35517d4e3704a51aed926ece97c5ee7b2d0cda2e077070da0eace0a7b6337ec44763873575f817461dcaeec75e2d465f8388eab94b1c26176971833a5ff9902dc5a1851d23baece23befb82c63b81cc59973857689e34b4304d96bb7bcef88ee2c78326e58e742fd8b4960990dfbf0a5318c7fe412b3fb8b3eae9bf60ab9b10bbaf3ff9ae2458ca1b1c474196419b8c597fee286131a90614da37ab4632910d5af9a48b65c905c51696591d85c1c145786306f7c260a036686eb98d4fe0be8a0896fb5c582ab28d5c33e3ced89377131cc88f421971a8cd66d4d164d21765a872e19b898fdc98c67b94a1ed90d5a20e0d48bea03d5c8c64701cbc9da9417ee1efc60113ab1686fd8ee6b7485db2b5ca51160eeb977859d19e5bae13dd8569bee6a84593f)))
(br 125
(pk 7 25 0x2fd89b506cb65d1206b8b1cd635c2e5a823b8e9984ce654f58c99decc6e795e9b04cd7482e9bcb19d5733c0ab64d19726abd885dc542e917334296c6f069270c7f19e6b87fca64316771679df37c9e7b86ea163bff03987285f8c3169b7b00e62e6aac33ab3f5692776bf)
(br 181
(pk 5 18 0x28ee356613bd440e132d57e4ec047702a9369fe5350926fe4b)
(br 209
(pk 6 21 0x4d52852d4cecd939f74b49bfac49e2f562eb1fff0834b563fafb4634ed7c32f62fb01159bc77284c7c0336896992c6f2eb0287ac535b3cceac11fcc8ee87a31acf3d86a016f8895d16ad)
(pk 9 27 0x135065355ca9e5c58e53ee65d29633ccbad4a31a8bfcf328cf65dff8089f8d3671bd94441979b56ab3dc441dccdf5f2fb26fff2e9167f1902e51fbebf9b354a506ffd267f9ee5d3f8c86eef84c6ba6a0129bae589d867fb808bfffa6f29c6f6ad65b65d4fb9ae33d353f32ac68477c835f4d46b8505ac1c99492651cf72fb12c8155cf324a651853dddde2cf27e31c6ff16b57dd1d9deba2c64d9cb10b5939abe2c68c1c93610156a4d56dc6b045ac33ccd2eefbaf94c716b524ee4b6f7974ce33cbf6237c96caf7ad4da33ca640b3a4de4c4efbb8d0c14beceff742c64f3ae25c25f6fdba4efb2a6a13cb0935f4342ece8cf747bb63cb1394c8355c37fbb89b41dfc58afa4835e8d67a3b18b0ed3becb5a984a6fba789abf8a60eb1ffc3251dcbd84e37b3aca6f86a430396d364836be499e6503978ac601929363e3164dde175295d27f9fd7c77649f8b51be6a82385ca40ecb62b5434610b34da357a8b53116b679ef9616a6fe5bde09a4e18daf0359ae95f3ae5e409eeab84ed613e3881ca37beeef99693ffcd8644b9ad0ab))))))))))
(br 117
(br 153
(pk 9 30 0x31c288fe8eeeb946726a96ce71bb4dc40e655249db0e7669ee20773d37e1258fd45356f014e7f633bce73a3cfe4b65db19e92b788df44ce7a1567fa1c79e73c815effd5187558cd74e7bfc2d4b1cf0bb63be84fa3726a85a6b64581c3bd2e89ce7e01916a24b00cfeb5c4ad50c382b1bfd699745a8f3dc26e2bf2332077520f84efe230d53e33d42ac650a9aa3cad36faa207322b3f1bc561b7fadf0c0f90c1f3f4fab44ae24fbde64ef0c97d5b28873f0d90e5525966a0927e649b8eec74636755a5652b2bc206b98d72f8de9daf4362715ea0da1e3c32156f7b1942303328bf46aca538953db6cdd0ca2c32e3fb0ae6bcf06e173315c56a12940635116032d13c878632ce6c5f996c28de7f90eea2a7eb792f2c0df38f67496804dd79bc8ee1b058ce72aac395273c3c2b0e6c6ff4789cfe4b4950ade23e3)
(br 125
(br 136
(pk 8 29 0xbede45ab477a599cd27f222de467d0f43785cf4381a1baeebd2797c720eb88b5776988e613dcba674d0b8fcef039971afc119f35cfa1c776c6e335df9246d5ab5ce7d9ebd4d9587b93992fd6fe7066fe296f73a59dc2fe2de721cdafc4115ff1252de4f65dc4f7f7c325da72ad5fb2e370b4d64ce3911cfe6109056fe18cc2c68968afa4fc3d35c6d33485fa857b88fcce870da2a7645ba50d97249ebf7186f1e0e6fc3fc73eaf4d3e30bb8b5cc54fee711cdd2e9119c1a111ac737f1a7df7cd31bccd7c25b1c0d75efcd37bb661894af0fda66eb1d36175ddd49e5f610fcccf73f86f2a5db1a5797d7a032e85cce108c58e5a11561f)
(br 141
(pk 8 33 0xccce1b10c8fa59990ccc94d6fa1700f3acc667562f75cfe71c3bc267daf80e72cb5fa1e33af7b29513df97a6ae7453e888947ef21bcf845ba11efb17fcf52bbdf2fd9e610a8497ece117f0e8bf4f9789cbecb19e1a9ee2533eb8bf2ae73fbc875efa7c4e256599c121c8386efaefb75f2e5f88f190f336b07703a4ac515fb2a1aa7de18679f48f322960bc885d5c685efa37ba47ee246ba5c48b2df680c968f568340899e19ad347e7f3dde4cd5e985f8e7840637a3c4e87a4b4c0d049fdd2ad2597c570d8ecb9b2d775d8e7f0dccebf0bb2d0fea7b)
(pk 9 28 0x71907c06390496cf75fb5595a69ac702314fe9b5475dc064593cb5e43713c1c9bc769a6a58fb36d31d0b7ae1b0511e44b6051ba6cba11070c88c6b28672335586515ec072211eb9a6b64f560697cf779784d6cbb1d0e0da289dec22d2879e18d235148d229acb639ecb73673a6efc8afa17085354db9c7287659de8d0a34be8151e37c853432f62be31b85669221b8acca1ec75dd2c45224b1cb4c9e6b7575d36c7374ba109ee5b0fb312c1f3381a390ddc632bf4da1c8b8600c565e3244871165ee3450353b478240e332af646be8a8b936722348f5c2ebd81d570ba1e3973f518434fd478db64d6390842e2fc33c856550e06b0ab5d1dd78e4cccf8e090d5225a118d04711617de71a53c7b9aaba7d2ebc2ebd6b8dead27a426b6c85c21ea1911eb87c7b1ecc958dc8d338b50c12ad75c446f03b2ccefc3907db2c708ab754b3f0d29b7b7382f1a7781c967f055ff1)))
(br 174
(br 136
(br 135
(pk 9 24 0x4d42fbdfd20195747a21d43a421a3818ca2d96bf09a1a489f8f44036715f0ecae13bd64ea8bf9287a1ccc5f86541c22e6a33cd1b0f7bbe0f3beee95eb716b9b2b86d0e2126997a2fe51484470ea0f436cf38275e882cb9256d3231f492c5f87442597e1a3d97970064924abd17451ee7990c9de51cbf01b8b18937e32880c6d79bfef219fccbdfbaa31c38bf25bbccecbb65a625abc45999a05daa9a579741f88719a4f432fbe73aa7b433ef8bee97472399654f739d9711cd2367f20f0d94b1c7463cd53455d41c6e019268916cba190d2c9e7b9246d0e7f07e28e34420d1390014167bf75d0c86f70ce5ce30e5fbaa1d19c657419bf3119a1857434773dc55d7ec97ed9431b9b3342e71a2a90c99b8c8fba89d0f47a95c39313aa1b75e87099eb218fbeb9838eb451e519a7ba291f038c48872921ab3a8613e73f)
(pk 9 35 0x14583bf95e03c1ee713e8ce70932d48be3177867f84fb95c7bb385e7e28537324b32e87d20dc947dfd9cf0c19334f7d5189e3a862a370a26a9346239eecb1505fa8a9095e51d10842f526b65ccf1a256982406d90c44dcfc2151197164580c5cef25ae84c820ea8f1c17f16236df9d699a4b7c54d13b02674cf1dcfec72287f6f92ad5e84e64f7f18540f965be1cefb6c818b5e7f4971657a2c14886692a38c628e8738bbb97c0686321ce5c56140e9bc43332330fde1379fee792cf71df67f9b8546e27bbce7cb06cc58128f8b21f1209972528910fd4597358425277839142c694718efc779167fa689fc663cb191b73430269ec7924df088b754d8b28e3b89429333f11d8e1931084ce22bf5d26a13e4d129432777bc8c65436229a8220f163bd2c778c43f5de7125ce2ae312ddfa25d11dd7bbae7854d8bcdcbaea3143b9cfc4f18b9dd53da33514375e171089e868a51c9a9464f162900b3a37e6acf4633bf87c2f9142ba18c5d187fd7937302e7e343534417792c3e19316586e07718f))
(br 145
(pk 7 25 0x8d15220d99e92397571a133a8d7a5250bfa3da686e30bdec2acb2965735a1e2f5ea85c6864dc0c7b991de4dd2c1b1354b43e7fdc524b7389bd1790d8a99c3ead0a856347ff307dc4fa363fc900fee8f3de04452fa93886d99edf47b221719d9)
(br 163
(pk 9 29 0x539f4615f0a8b35edfbcca52b8a19bf8eecb738ed0ffbf9c202e157c6a5f9bc8716321f756b946d67ecbc8a163719e61f197158b95c6487d274ac44e96714dc92bd1905dee4e1f343b8b3cd7437175c60e1fe179c0b0c0a4b332fe2a8f1a10fe36f33cca9e744a16e10bf2b87690f3870213be7a1e5f876571795a8b2c0de5712916e951a4a8bfce7f99e62e77df389bc5719c62f79a58ac77c6dfc748eb25e0e23875b61b8247ffbe66f46253fa89e18ae72b6f0bfe93acd61c9631487cf617fdd17a407fd6d8f61f5d3c9106a7bb7950f7674a93944bf2b4228e18deac86f315e2135878de26f7e82f7d95c07c3ae282bf7be5453810bb2e071b12546baf34e14326b217be0d93baa4b12c0fd1a7094a273aa93146674c3f3854bffa32e7b8bba43fd9dfa85d72599ef7d6b856189e1f113c286f67856f25f38863a568a52d8b923fc657ea2f307d6f25e07373f)
(pk 9 32 0x25b2c1157990304a4ae393dcf267ac5e17be2a19ce803ea52bd8b6e843398c025f56096e700baecc446f6da6ab26ec0ab4559dfb8a125ce12c55a33c2ec77dc1ff0a915756d3b7856f200f8bb1e72fbee8f26e45b6cfda92b6df95c3cd4a9a80d581aad1ddefbbe717dc9e0751ab49bbc21707db6458ee8fe78e787d62a135b2df774b6ca48b22c76f32cab032471037b03efb8c42f1ffb613ab3ee4be303f4632fcffb34e69936d3b47b1dc47879e8adee300899350199a3d7c92d917037f74dc01cd44ef325a3f020999d2254e701b9e135e86e8f19e922a665dcb39cc757f4564dc36ad15a3cbdfb717b39e84fc7df9ee21d6394a3cfbb9e96191b15174de5787ed6170cfd00adea1879d47ffdc0e7b73b8b4ecfeb9a3cd6bb948de2ab13bc6adbe1cfa7d75d5ad356e273f6dd7a3cf6521514a11feef290eb65a6bd26ee21a924fce2c1f2de068abb8269ebd34ec41ad0ab0275ae3296044a879373fa2a7645a58b12a877181f928f2589d7c17ff637b9c96922fab47874fcef63897ee6c916bbb2e177d47bc8c4f73c910e831975c45d074e17b284210a1f9f73bc140ccc3))))
(br 97
(br 209
(br 155
(pk 7 27 0x9b3597ba558ddd4ec3501ba9be9a867ba6b48b1ae338f13856674c45330e17e55bc9b012f81f478ae280c0d00d9e18377a49e30c464a5330cf50523d9c6b9a9c4140c8f2707cef2f86b84e06ac6587329586a619f183e15dd7433bd351569)
(br 135
(pk 7 22 0xa5616f9975443bad8cf89b84ef13da55a4586432a6982c98ca2eb8a8af53070e8f3150f775e6a48f29bd104321d16a3d9948d90c0e1b79ba44b036b09e53330e00d85c59e7dd5cc557e2511f159a76774cd150ef2677f513f68a973606d59445a96258dc1243875f83e07dde251fef41d2b9b184473dcac3657a8c5388523)
(br 151
(pk 8 24 0xca49c78cce578d7662f8ae759630630cfece2020f90efe47c310ea5c5022ff48529fe3cff111ca6a87a4ba45ee307c0fc32a178180200cd99fe81f0ebabeba45aef38857280f8f22c93bd95cfec0a1875d296009fc00a2f280c4e35d0e2a177d23b86460a88c74067b4acb4cef8500327660393e8c4402152f6d92406a514635fb45f6e89bf2ee81c9e77b090c069a1f0061a7bf8c7f13d99355e9a94b14f786322c665d26d8524b3ab)
(pk 9 30 0x274799c4535f545d5c5ce1d6995a7ee92589b0e103f942e9a4d23110ec7a1afb24fe178d8ccead6257d3bc4f2e9d73b92cef1ae3f47a688b89956f98ef4f8a1b3f8a8668ac10ce299d2d052f8d5dd1993875f45f18919c46432623fe13b9e1c231582fd8cf73875345ca473a299119f9376c9a1d6c6b9ab5b6fdbcbe8708c4778367e7f4e13bef28afa659d73c0644e702b387e1f375b64d1b28d6dc42233440f89cd97712d0ab11e11ab6dbed0da1c8b0349b3bc9435f5ce87a8464e7f30e8096078cab5a429151106e3ca30a47f3ab08dae117d51ff15b9c8b4386c062b89e4afa2b230358f5f88dad424b8625a199d9bb7823e794a8ba5a6270e86a698b97f422a22fab7c98c3ba6e97d5cd93c3a3f11a768f34b2a1ef4774352bc87fd9df1eb12ab4825f15eac0277b9e75749373227c308e4c634865858165434b0f8744fc607))))
(br 216
(pk 9 31 0x561780c2f71875121f2990a656a287bdf351d14f2e19453c8acfc3e5201b38a7975fa8618a76f32e46f30f7e8db6bf0e998b79f3607c56cdab508281a662f33afd0e53b04e7827c7731a5f73da84cc15e69b17cec531363a23564d97542676d86e1d715145322b71d6a1c0dcda6a87a1cbdfc11e5caef4152d9988dd4af33bcae6ac8b38c646d6f17af5e63517cd93fab37d0c9ea14ed6f43c5ebd3dfe365c7f534d8fdbfe04861631df95c9b2b2374a58cfbd6094db8b1dc9b9be458137a2f11ccba5f546b99d786a26b1f8646b0dcdbd83399ef5ac0f5e8bd447ebe2f5ee1c3357f71c43bf74b08dbc5621fdd9536fb5a4609a1f8c17bd88d15a40d756cdcf1527a2a89466def874ef0c99849e656e94db3806e29633695cc561f8758165d427799e33d85ee3874300c8d4ce919d4214d223bf27)
(br 202
(pk 8 21 0x8c53cefba282aed05e77a861c7ff38ef0fbaf32451debe6733655da32967394d769503827e32982bd846860f94ca57533b580236178261b59e2f7b14cc80fc3523580ba48bce450a73fdce74b0a67f114b1987d0f4904c04271b3ee148e3c17a9dbc862d91491de7e8a2f8f0f85df4f60a3d90ddd0f80d42b7ae63673bc2120da19522d180f968243aa10d5384d70fc9e03670fccf948f3395a8f1b388519d2d4271f0918963042d0b62be8d7f387fd95dd1511a078b987c64a550b8d5a4b2b4562a8def22e5e795a0207e6b95453fb8a9ab)
(br 141
(pk 6 33 0x37e6a1a9336ca45a1d9da7b018bc0d26a3ea6fa3b91e9b960ddcf09cba50f674ff437d571b6d7e0125894261b)
(br 151
(pk 8 22 0x71f373e6caf273afd12f29f4d79c78c3a47916e31af5235c277f08beaa3512eb88cca5fc45a3e38e9abe2914ff0e779771779e0a4f512d23d94a538c7646713bc144b53b613dccf613a1e184e86459defdb2aee87ba9fd0e73e494a7b0d5dd7480dc65403179defd88f87dd73fba4f7cd84ece7bcd73d86bbbb94ac7b601892b98b7ec5ef793991fc64f39b1780dd27b45a323e1ab)
(pk 9 33 0x168dc55ab05731374d58ee7f26f74f686a0b74d05970e88a652c668b04ee21d662e9d81c7e19a207c923f8a27231fc147eb9ed8962b3a990513d1bdf2053b2291b6c8b0e9df94450f95aad60fd0ad45361b0f9fe549b2f62c38414d87496ca0b9fa8d5baf15994ec4ecb81e181f04c2b0c0fc781a7e2f337b0a82b9c5d55a1a073329576937630ec91284601173bafe437fa91ecfe47af50cebd2d5a17fecef5dae3243a75ea44ed21a4f63d8ae1779937009d7c32186d94aba4c21f43423d8c0f929d7990ff23fa0092c6599950e254e14637eccc02f36746406fa4b1da27e30531f1534159b2d5156875dd0d44e25229fce7cd8aab05a561d329614c78ce5060cd86d774d6d89c262f6753844a033f82cecdb2595dccf619e309cf70e7746b91607cac32e62a7f4ecd245a1e4b32e77856186dd22725c79361c1be32b19fc8b8a47f7))))))
(br 90
(br 209
(br 151
(pk 8 31 0x45999fb45978f5a49de4082e54d1ae178490ece71d1854ee33f085e45c522afb010050fb19c49c67d42f092ccdf1df8c39de37e0f28d3c61071c61c288bcacae6535cc90ef0a6a3b90e47730ad88657cfa1719867f21c929611888fcc847948751838cb145c2335c07178fdd4443f0f953fc78074f13d1647655624b0caf8187e0b91b880dd4be273fdbc9273e28fc2b0cef83e32032c4bedbeea4271157f33ab)
(pk 9 31 0x1709f9f887428af6c0bf5354443c533d18620e2d3587855b3b119af8ef2b19e328dce1f15a8916875ffdc035217959d70f9f8e7076847e6728e956b98bd7743d949ebf2f94ac5f74b08de8578cab1f804be8758837f738850fd4b031e295181d7e2922257d5ae3bec45215940919a115b9d2e18ce86ae3332bd678bdef7989ce792ad420d61ce7ca2b8f28404be87dbc4b450c78bba45adece8750efabd13a1ee7b293cbe111700a19ce39f157a8fe2670a1b219f91ea371df91e86eba8a938c7e8f3dc0ae673f486485ce2ef155105e18648af4ac250a23fdc2a2200b37d518380aa2d3e21d1fa1ecae7a18050f42464519a2ab7187f955a862d28c1ceb950fdac8a156f7b278c41f32bf512fa8d8137d734ec3f9a8d728f28376b8b5e63bab4fe19e719957569a1914677ea30c7e9fe22b5c9aa5925ef8c0fa1a91df6271d089eb1bd69))
(br 195
(br 151
(pk 7 20 0x1995fa097bd1a4107c5e03806544704bdfe6338b88b9a87f1407a243479584715e68ec479fbef5288ed1855d76cfa1401c32b1ae1d65ba83fecd440e085decb99d48b7c323b577314a2a58aceb46520afe258cb9878d1f3503bcc338a8d3dd191689155946032a450a1cc310e468d0522cef0190f145c865687b98068a0a2a8f43bff1)
(pk 9 28 0xe5d7259594789ee8689fb21843e4b658943fe35277a8d6f0e45c71c3fa4301ce5625a1fa8dec47fddf4fe4b660c9ffeea37d5be1e3bccdc50e140f81f7d33b890f4623b2b7eea7e65cee157f38c9c390fefc643a7f30b30fe48a5243f579da1fe2c3c8657d2718fcbf6edbc17bfd6f4dc872ffccf32a7fc097e075bd15d70494968a4281f516d89c65c50d2e35c6fb89de67e5f995692d21751287f35b67f65955cdd74ecd518b9e327f0769086a251cbac688ea2d916855e67b4ce7f5130bab2c35fa1fd19de29258385a8b62258e88d66f6d2719a4e386d943d1a334683af4963eec2647b999deeba341d895217d1c87fd4019a8c87c07560d91cfa35e88a3f48d672b6cb2e6e81c02cb478268c2b78c722f43cfcac5c69195e95adea3e243afd3565478e30ece1b2794be8523))
(br 171
(pk 7 20 0x2a018c8efae7cf41e491780ca88c6c2e1553655124c600d062a183188c3fe35f8871271b7f157a20e0e91fc4966f8727e67038252165513fb083bc293b3a864b04874a596db1ff398c859a28a94be857009eee798596092588ea2531df73def1545db07d03ce749654319139be4b785ef3fb9e7b4068a67a3)
(pk 9 32 0x39f8dd24680a4a848afb90ee33dd0f453fc02462348dc75a65d7e7fb4dbe21cfd14b4e34264339971296d851ce5f6f005c76271846020337d24de0fccbd9c4462ee0180f399cef97e597fc6618fa5e77b890e3f65d94cb917f53414c8887f1a40a1a982982f10c9f9460e8643db870190223866297da0fe78a17f8de03919df5bca67b73dc66b9cee3457f28cf63d69266b105017d56c673c76c7c8c79646fedd2f79cf95c01bfee30e978b4ef97e00bbf9e38c042fcb3d9ae119b71acb8714d430c4f7f88b8a5424235d954d9623afc8d658b88d3f30fd0945a45621c87c33cfc619a27f41ef0f50ef65e2b9ddd604ce86f0b2a583f5bccd771294a489c44bc4701b8b4c33b600d8a6847f707cf67f43451b2484664bfcb06c3e454b1a46424e7bdccae701328cc321bd89762b78f789cc9c5deca52010bb6c47510cd18d703e3f2a7f538f))))
(pk 9 25 0x3e588961f3365f8ce3173fc2a143af0bee3b91b6f3d8965ebd0272401c9527123331792d591a69519eeebb885df4543a1b2c54857dd230502a6f2e7761d6f7f096233dd46137f05096add71dc36f29a170f8bdcf237e9910ca82e5865e6bd568473637a486567f059da2b438d75df53479fdda469e302e997e67621ddf738994b5bc56f64ebfe365d09796d573384746e932c0d24fe0adbe1844c855be138bd7db2d3218bc65b65be79152c4b453bdb6861f0e3667188e88778846ef7575cd6522adb43fb8e9b78d873b542fb614b7bd8115b0ae3107c960a9a81e55c96370eb9e77be948ef5bd4567984bfc45120b6dc6ae1d69962963bd6d961ae057784897942d0f80657df3e9de1305331165837ab91915c46b8ab9e8c1b01b38eb627b4ea15b60dfee5b51698cf89f74b1add746a6a89de1f3a8c4b7f48ab2cf6a1b4c14648864b6a2a36533157ba575735))))))
(br 112
(br 123
(br 115
(pk 8 25 0x7b6ff64ce0c55f46cc189f298eee0efc579cadf68ce3ccb1ba19cef31702f211c803cac6e9cf214edd5f6b339e1bba5df3c175a8f693fcef7c8f818484b5836e9ed018abdf23fa7341710e7ff3c18e8dd1cbed750b82defa243a1239de53b0e81a166953da647dd442096fd5e419e42e6c8f0bbcc3b9709da573a3cdf2b4d56c56c20966d9c4407fb4b7f7715f4625d338afa915e63ce4abdf4c2f3363aa68e1c290975f61d06cd572d50ee433754dcd17ab41d9ec3a4f44c50b9a7b0ae35cff0a809a59b2f8173b2b21d15baaae01e0bdef3438bb57a62f15fdbf4678f083e6661d2ec18ce348f86699153)
(br 171
(br 109
(pk 7 16 0x79ddb9dae37ed75d0dcf0dcbb75d3e7fb9e6937e803c1a8ae75d3584ebf75d6de28c680ecdcea1f5a88e01b39d489d764e79f28bae230ce715d1e960592cb65ab31d6de8f2dab50c4a4bcb)
(pk 9 28 0x16a2224e0fcd142541658e7df7575c6991cf76b8fece431ca4baa591e414f30ec8ebaeca7b2eaba1e6b5d91b844d3530704ea607295d5d765fd126d60915e0e612ebba35c0715ca882750cfefa9ec896b65d21bef5c3712c1c2b856342c03799fd5749468b813bcfdffa25478a635ddecba9a62e755dd5c03cb2ed7e6cce894927f47a597da675e6ca6cdc2ecc5373c7455e0c4a92390ae9b0eb4c9a96ae0aed9d0d5f42e836b1e1ebb2da6cf9c516b0a6d6837d52953e5c85bbef64c25d07b3daa6a3ef985df652bba4a1720fae2972c53392d72db31962e4dd9d434df3829dce9f50e50d2c5319dca7cba6b510dd9d365ed208beb57d5ae29838e45b17adce86bd0bc93294c7668837b4ad415ae3933704b916bce96119213edf6af42fd5f634a64263860baecd3eb34abba88fd3170dd44ccd39a4b00f10c0e5506f326ecea4cfe4b4d5d82ecd362747e599403866b75e9b7546aeca60ba6e9a3c4496e78ae112881d96e7dc8b5e96312fa7cd37f1d7b95db2dd4d95a8b59a4e2d535d7a6cb953434686e164f99dc12ee8a35d50c8797f7df0a90235cbe93b4a692239ba1097594c07bdee787699d3840e3b6f))
(br 87
(br 206
(pk 8 33 0x2f53e126e42251d360fabc4a3175eebb2d970e1111bcd20fbc2af4d098af1c29d89f972e72c27daee52cfb74fdf3b5e007dae8913e8d1175df6a42935797736d34ec62895ae1c2cc6bf2d909c9e8d69adf65ea35368712bac96a6cf47830b97249666e11ddd752bb2ef29da256bb4db21c22126d7a5f5d84db2fa228d09d4d3b128ab08c3c0f1950fd1d3b1dda6cb9b84e8fdd4846b97662cb9b7db02254f8aae8499b5ea6d81e4f6cb2e1719ecb66f1fe61d05dc68f5e92c384ba12cba90dc9ba51cbdcb8953e1d070969dcfa6c83bd65741e8f3740e162ec9f368f05b380d71ae0dcaaef2670e1928965db2313bfe60b478742e4f1bf069a96a5f5b)
(pk 9 23 0x3649bb2f76cbf34799c0e5b2de5be4cd9153e77d6a738588b764d67c3a3fddf32f2b9539d6a304b6ca8915ad1e707968f2ed1f3635e9937773b91e2a810d75acb332eeded312d6acbd22b49736a6276550ef632e0ccb3496a4093b2e670981c3a4795655f06b4eede707ccf34da981dce06f973922d6889cb924f8e952596cb9830aafc693b103e65b7392f8c0b41a36f477d9679f397cf64fade65d966b439371deecba5f7195248b528f7a4db9cad275ae9f3349bb996b793f767b2ee989bad71bbaa65ea040cb93ceec8f929a8cc45744a66ed27b22f1996e38d23526f47fa3f2e5a8160985dce6f8e62a0c0669a35c14d1bef51e41dd9728d235df0bcd9c735b780b031866cf69ab9dc63cedf06891297fba39e0c744689d1e6f8972e9a89494d5c12d5761d5393))
(pk 8 35 0x4783acda603bb3be93510ff9fcff97616faa5d705354fa3d965f00b8c721c999753e275dc6bed0e56a130ae094328824f7c8d1c9bc17095da661ddecd30b0df6ba68e737a372fae6b26e3bfc171804ebc78772fbaf0e84d3603b0b75e5af7daef83be12e133adf47937876f2a4b0769df013adb584e06870b975357856f1cc503bf6f3739fb7fb9e1d16b3e01afb282e3937cbef088b4b964dbd8d6d2c69cf0c0bbdebb8c43099965a8b888449ede0f8bc3074a8d0e9512e3eb487159237ace7ebcbe69596e3176349ff3103e6c4da7e896d263b8577d43b9c1f79dd87ff3a6e3cb50744ebf5a5d808bbad4346adebd71a7df5e69d99f3c875dc90ad22f33fd1afa5f5ddcf53b5a625eb83e9a93efc19e4ba03a1c392ca553))))
(br 119
(br 116
(br 177
(pk 7 27 0x145f6aae2f3a91cf6232f8c97dae9d2bd31176b4a5179d74a0b060b1efae10904c755309d5ee51133a9ac5cc72aa90d7561771d9c3345c729a42d28c882922637584ce29b1e1c612c58aa5d5642b73248ba15d0c655aea578ef61519d1f17d909656ba5285d83bb24c5292984cd9412af990e9f3da291)
(pk 9 34 0x2788e4b2953b293fc64ae7d5ac7d0d159545e6d8cf6a425b34a6b85e23f84f0b8d54092781a44aea8b2a298881e8b7732a2ec9b279c4b4721f70835d75b2026c9761c177c72b47c2e7dd29ba7b5e875d35954727cacaa6b4f1753e17ea2a8f741095cc713f64fa1652baadf6170ec8622f55dc638e1238f4cacf6bd6b9a3bdf14769412b93ef70b83ba630c48d2f9c6b53ecfa2aee2beb9a53c12a4fa9f2258fb26b2a93e8dbb8be608ea9f51c4fd28162e3af8ebb44a217aecc79f5cdc605d2ae8470e516b2a8e05097b4d9223829ed905b3720bed110bb1c4cd2949542fc73eab09a28e12a1ec874682d6fb604afaa1a2951ed752105d6d444584ce06686eeec950b33af514bed735dd0ef3118c29f7ed1109b8cd6d8b510b9f7373d8267c4fa883b1909a0d3186f5da1aae690e113ea4ac45213dc2e61d9ced1acfbb28344ae9b38e433581abd51294f68318628c30e895cdc62eb388b4add13e4f55d1a8ad28cb9c7bc3aeab4966b1af284db25210a8a4267175f409c74842e8338dadb232bbb2ab57a165d975840b30adf5158eaba35a9e355c2e2f115ac9))
(br 161
(pk 9 28 0x8f4502120f6f9dfeabe707cc6b47bcd48ba5e3346fec52773656a38deff52500c8b078ee4f41b8c5e5220f3befe23ca46b588147f98dd86e795e5b5638e342d7aa1af95d68b532ab2d8b540a768914f1a6dcf56a4d0fbd17cb69d80f4a00e0f604df2fb5cc9e47f917d8c10c183d1f94577a01d69156c304dff799cb98d33bc9d51166e412eb1ca65a94a33cf0951ae34d6c9c66558bc331e4631ae3eec8d47d68b5bdf305183d5a765c314cbc6ad47c99e6255da4d14776c62f3472e5ae6c2b8ba520f654eddd15818c12ea19babd6943aabd2130a7707c50591c917a8f43d26fe9b1964d5a3fa949ee2c839abf6e31ff31bc2579df73cc8ac646093dcff7aa867d48aa2834d53e00f0ae751356752be69e6c20580d06d9695215d20da515c79124c48a38e519f774c783231e71c4506cec329e7)
(br 206
(pk 9 34 0x114644f05ae4ce791ad3e9e212280dd646e8e11d598d7abc22f90078d73477d4f3cf376511c16a6311487a38ad764815f4bb0e1377df35313cd96e82c4713d984c448a56a635d308c37279f03cd1ca8069f4f09af55a555cd4c6ced5c9ad58920632bd2af929b81ef7a6d0e31328bf8f8bfc6e07f9994bb5c85f5c11565227956e8ac42192b581eb9b8d3ef7a1e3c5ff56ba823eb2f98d7af4212ed373bcae1053602cd0becf9af467facae47975e57b078bb155a3ef9bca919fa8709e62105b7081769eaca6c7dd40c2c21374efa4252bde8765478030b8b350e329949af5cd0d7a35dd5ef922e81a2a047920924d6fa9e755d3825d2975311755492d1fcc9085bde9a9e6218304097d9df41e5f01a0bebab382d369f15453748ce323e6c062f2ab64449b0a49fa4ee6a0de8f77526873cf8ce30392b9bc2315ea6a2f2a9a3842ebc19025300c8c2e9ad04ea9e5575c16ceac84123018abda04f35ae74fa9ee08ecd5e8726e3c140d338d7870ab4a65261922f3da415b)
(br 215
(pk 9 24 0x47a6ddd367c25b5c96a9f2fab20d0e3b97cfb36143fe0caf09b64bf773280c5ef33dd7a875da0697e4cd2cece79abdf3ca99df02bab199a5ebfd71a3d0e9f02fc8aca39f4fa9af3536c8526c88ad742654ce279e40a9eebfe9ba0af1e068a38a2ac07ef9b2bae35ec905536499f194308557438ce0627f3865678f1be77b223fc655c89573123ef47bd28a39460c8c758ae3418d913efabae7b5da0ef1d0d5af5a533a98faa24ce3050e9a8a82cd1c8fb64825db93644c0d3375ebed43a2535695c69f2ee3ceba0cb69a8d7dc974ced62b127a80e6c72cddd72099db246952d53e0b09fbe5d8d7152da6a5d5c80d4ceb91e2a5b73a8af76488f3537da638577daf7c2d0d0628b369403ce67fa3aaebe93cce2b9b1115791dcd1c8f81a175f44506865b56a6141a3c7d135a6ad29d53be35ca251d928e95dd2a155ccd866f44afd0845d23e77cea88e8632ee8d70311f259c22038700c03929a28f3e2d4e3579be9f491dd0c5d6b55de144a691e442619d930b4a7d83364079c43c9bd23d3)
(pk 7 26 0x1d5fc9f7a66fda6a52bde28ed28a9f4bbce38cab9c2ce7603c231da15cae73ce139e7cbd0a01bbe695c7063df5de63785d756571dc72d97d7199fcc2324e48ee532fb5cd35716068605cf9df3c9524c06a7f39ed58b9f37bdce234ed1db4a77ccf3639e6cbe6775ca6e3055b)))))
(br 115
(br 116
(br 105
(pk 9 28 0x670f75a93812462ac7d1e9b2ec47a516b946b31467c73ea6b4ccc468a06b648f8ffcbba8e524c852ce79fd1c88c211545698e119516491f0b0a82d3f1ae707594166e8c735d57a9f4693e2aea9ac5154423fdee0872a18cfe9356a04ae06d5df69f4168f39f2fa6478ca196a9331258f63155df2fbc24ec7dd2b3c2a5ef30e793f55a93f2526159b157209dcaa2f327d8d0085af98c5a543b9e28f70ab30689f3be987717e51555749458f43bb16a32e7d36be65bd799a776312aa3d4a79764901136ecc8f333a617ccdda19e2d7a32e0bfaee99dcf1a1573cf846cb4688d87bd3bebb2ac323c6ef547655c2c3b5769a38cb9de677e2845e799380f19874986a55d03d1204bae6ef507775bb5a8ff65e6e4d3ae5d2b9a6622341aa3512cb0e13772e4133dde94552b35a4e3387fd9ae8f72aba9fe928d20892655769fd0a39efa51c9ba3dd6a1d49e4e923955c81f0e43cf80cefbae75487e70dd9f41162d14f75d09e279f52baed3daf13da3b4d24b5108ba9f090588f10e4f160f2e17746b80ca5085ce754f77b49f3cd150d968d2a82c81f76223ce1dfe3900a4a95d76b4dcf2183)
(br 99
(pk 9 32 0x32857c12eed8c0cc9ed9666031f9a9a24c79b00e1a34564077643c7fddaf46baae2bca8746a24d9ad16a338e01c39209faa6c65542b4815ea97d6793ddb2d7a010cf769b323b84f1a5dbaba51129e3159e3163bb1d065d54756a98c385dd1ae9d9bed29ed2f8a391a09cbdb2653b65aecbb550ef9380cce9da34725dd297a5d231af9de1cc7569b059189227cf8af5b3c394d96868d2e12fb2b24baa35d966a04e9e006ce4f0f3e27bdc278d0e127d749f5293e3a43e594cbb9b009be35ee6752a94d3656529ad37d5008d7f7d3c897549f11b32951ac71daf0b14707ff8b63e3474f870ae93e6bc0ffa796a0b46d4709a169e56017753675941650e03e7c18cfa769f762b6958e7b05918bf0c9fbb94d94c082ddd9b15aec04d2c6a3e5da186bab2ee02298da630bda50e5c156b9a6cd653e7bbda540ff9f33febbb2a79028937d6780c873049d6d79ed63882baf32e1059a52a159ac527cd1cea9a5891477980489eabb8026b9b19e65e5a8ca2c39e721e7)
(pk 9 32 0xd2aecaa4fa6c9f0bc7085a5194fb2e5d1dea33f9a348f4d05842fb5fb6127e422079d5e70b502f1fae50179bd52169f5cd2c50353129c30555d83c6bb4a569f48421799df049a382e0cc734b07571594cff0ae674ed0e8a2e95a34eb2a8e67ea10855ea1084997d2a4985ba69469c39d640b47d51c2ee384f504f07572aa48426730de8c702ee7315d5ecd21e298f945d612da4210aae0d0c5d4eb2d2aa39a3a0c759677b97a5541155068a3705ce42ab38cbb9d260d7a8f035a653755d0e86e6189154ad47aec5e5300f4a554d5742b9164243f39972ac495a49ee9e4d4541984acb5220ba0c9e4198ebb3597665233727d557a0113d1f0686393fc0d8713e5533e6536513d74870186e2e2acd817ddcf9594d369a86ca5d2a2a99d8415651c9882eaaa49f41910631e83694c213af59baee6ea7954ba2967410caba4127951c8c99d3e232da421627d3cba5d85bcc0b908c2b6485047314322e91a3d217990736798dcf3bb23c8816b72453194799a29ee0b1166eeb874543da0bcd1f2daae1bbae386b86e4f6959745419eb22c5842612d855a3a1c64565f6eab9a95c7289034442ed28741721e7d9)))
(br 136
(br 108
(pk 9 28 0x65ce4a68904bed2b75c3dabe0d9a26a99389a9df7bc06874ec670975d05a3976d5d7a45d28e729bde8775e6aae7b4544af5a5304679349aa6d28c31472891298997ea2420b7531fa28e26b0825122547e99a5188b851c16928f7520e586cdd8958488541cb1f4cf699d1a4156874573c5ebb45573bc2c7cbaae29c482abe63aa95cf976ad7484cecb0ffaae0b27d12552b1cb827b1777d905244ba5155ba69be8a382ef42f27f4afb4820695b4d248997383d63d5e154312555d846ba7c418ac76602da6e70841282aba3551d1445d5a544b1df6fc28e5e90f15efcbb4c555ec482f24e8e35c8247efcbb438e439e09ed352beae23d059c3477164e17459f32d1e44cfa4a6ae70df9f8a67215d04a12d35da6ea3c41314484125367ae5501a76209c8635775cb872557592751783)
(br 172
(pk 8 29 0x2f0c14ffa230781a5e1bb4c4f9a178e9978f3204ee080e0f183f5174a65d6a43e597e12297d162c0d0b86e090588952b68e13cfa3a9a172968e7ac92167fc58b53186e65e0c13b2613eabc2a6b8d9334f035a66f954ac4a521d0b86e09308d72bd8ecb109c0797eb8781e26fd0dc3a6b2bf7b402c6e27ae80caa0cc2875cc58b4843a10f749f3dabec5f9d50b0dc10a7a0c3bd447aea7c87cb12887975523e95cbf0115668bab532e161d0ff11f33b2372fc1a890bf1cbf1286e9a442f8d1993d0627e3ab3085af53a9157837d0ebb0613f52272ccb884831b90f14c2227a8e95e09e26cfd28cbbf52dd)
(pk 8 41 0xbd09e19553635c87d286430baa27bbff51db827b49ab49baffb4d7a92e78bb67cbccbafc9fd8cf6ad54783d8fb38fba55edcccb0857d93f4c64dbbacf2732e834d7d2e9859ff3e867bf7d49acf3093bda4d139746fe5c310d9e766c80906ac2f35c5c95e5d5f677f2818106f53e699485d261206b3cfadf1795b3bf9353b001e21277d2b4694acb3534a7b4337d94a54d63c7b65e573748623d9d546b974a575006beea7fa3ef43da4e0eb65dd1826b21a970a0f2e9d5f7a3ca55633dfb4a438d40a28a82f695cf74a3462d0cfdf74a54d42afe1dab3c866089ed93386f1e6577c866bced7a5667fcdd3aa9f0b)))
(br 151
(pk 9 27 0x566cbabb77d8f08595e5b8af7a1ceacdc1d2874d282c5634cbbb80b2a835dcb50ec2ec2c6ba1ef7a1d1ab5f4a777dac70026962aed1af32a56c19791a674d65a90051af0bf6ea9bcf699a64d8034dbfc985ce3e56ee68bccbad0bf8b4841aae5e628069e1d3cbd9e706ac05a0c047f8b3515b2de664452f85a6a3279d341c3228c5f4661520aee06f3638b16ebc5fd3158adccd33bcd06eb97d02f4a2396332b2b926fd74b6447aaae4d890d281914a8318596a5f63bccf632d3cb8ace258b159322b25efab9c1868e33faafed1c45e22fb153656672fb1def43bceb43ec54d9a54d959a22837daaba250fc126e1e156983b7da560b8d32c5dc0e6c32721cf37066d35204ef5c30088b8e529aaed96ac31755b20c17a5339a500875a6cba1ae4acceba2b43294cf738f)
(br 106
(br 177
(pk 7 22 0x2e9fe9b74805246a26dd992ed555bcee7902f79765de5c370ba6d96928be67b154ba0b00875593a7dd27f8057a7f4eda61761cca2a1a493e165f0d7cb792e7cf2edcff334b3673abe219b9)
(br 172
(pk 7 20 0x4e09e7dc137e1c6ba180c27f4af7a1ab46558dff4ae1ae02f28918864d9ab87574cce0fd43d97d290e5e37fc226e02756cbe805257ecbfbcd8c4e8156dd9b186a4d9924f2d5a1397b29e40c72aa4fbc29a93666ee4984fbfcca4d24bcaaca9bf317417dfcfa18c402898d0305befae0c3a0f8a14b3ef26fab)
(pk 9 27 0x5d8771767c5e4e8d00a18bb7a2518bde27d3dc0f37cefbcc53cdfc817d0e806492f2ee8717c5e6524dd04cf9ecf3933cc049fea38b17dfc68b54f97cff49bd0e8fffbc4bd9b3641d32eb84e4a31291ca25a61737cfee2213a88293c43aaa1fc7f321d09e0f5e84f36188878a4b2b902529c4818ba51e617699a6dd5d55de42710872a481e1d5637d14ef97da0f3aa2f4994a8d65279ba908efb4a036572e14ed26bb9218a7549e6e8c173c5501be97c3815c0da52a902fb266a79bbedf6a1a35d74982535a56985f32bd37c628a9b4304954f68d6972e225240a6a7f71f7c79ab45205357bdf5a5b905fbbd913e4e5adfae49f2d4bf7a1955694ac33f47fbdf085fd95c012b5f9eda54340975353daf70ca1a6d25a56537cba9a873fe7b5721debbb155fc26ddfebe94ebab68eea35fae6b2a8e563977535121718ba975817471ae094949a2a6f89e525d503007769b3be323f3feea67fd352054a71e079c635210b)))
(br 101
(pk 7 31 0x173e669dd9ca2567a98c81655cb2e9b4d50ebd179fcb716fc3a2f9e7769ffa4fec85ffb056ee69607c788b76065e8165b8b0cbb4ff3996ebcc49a65ce5a61dfeaee315ead486aa698b9f4153b80df2d949954629af3c0b45189ba9b333cd9d35cb3ce3c035b0cc1bce2f8c5cebb5e45c9b1505b9e393fc7558c23fb391)
(pk 9 28 0x2f6fddac12faee1ab9e39798e771270d4fee78bfe66f9904b7657950cf500b4d3f7efa87a3c0d4b9276cada768f0cf9917de02d5e54e290bcd725dfa4848abbce0e78ae61c5db9c55d53f14169e20806659c8a5fbebf601bb738af8a1f4e688f4dcb7d338dc32d30947fbf18a7c551f15ce19550add1f4d9f6a8efb4f65533843d437c711668b8ada515932d3ab89a13f4a41bf009367d0f47bedbb699f5edcf7985e24bb13d3b15478e457f380535bf3ecf85d573db1f2e73a708a38e997694ba7169ae5e6cb252b0e86e1732ff557657da879ec5f1a638e08bcc83372939279c6df93764033774a5cab3099603fa13e2a0f0b3cdfcc734a7b30dc950e8be5f99f4b3b017f43bce0e83b6fc942e4d4530874f6e71517d1eea7b63c3b02890d7b2e670ef9e21780c83d8e4f5f034df0422f468e5c10b86a935df98e795e4eace25455c4fa563ceddf0ceb95fe95e6ebb8b1c6433cf07442313afda4d2bf370cf485734a20dc8058fdd17e4eb93dc942538e630aee9653dbcd8e476f7cb89a2bcf695ce560d176cd3d97e9e727917559b))))))
(br 139
(br 113
(br 108
(pk 9 24 0x208e35b2ab32bc12b5c2e31094172f82c57b2070ecd9bb5c61c826fc0ec1a104e59919b203bd92333035c7a6159b24e57b02869aafa76b98be54770081a8771a980b103a6ac23d95ae251759e398e5519efd9b9159e7d996d30b8e5f591079e5fa5b1d490d764b6999958c4a6d614b2da611cf803de693d939e3a2f9ede69363b3b8c1cafcbe46bb552bc56d65475f838dd5d17d2c8abf2e8b8460d9215451ae873fa4a7c82094c24ffb647ac72cb919e6bba9988276b2ccd6bffa3e9376397f4c5e3b8058d43bce613db2e7f3932e51c1cc93db3b9673b332d21170abbe1afcf32e921d73c4e66cea42f7bba4d57cbad8b182a68a0d4f78e795921da8a6fb2e7f01674becb87124fbceee99a1c0c93cf15eac84f9739c8e135115b3987cce769a5dbc19275d73efc3fe56b994803db2d30948e92c73db2e6e9997e250b08e1c85a89ed7c0b9ddac552f8e9250f6f83)
(br 136
(pk 8 21 0x453f8a93d3b7be2382a72cb92c6595dba35958b8ccce4e27ca85837070c8622fce27d5423b9cc92924aa253d8a81ae734e39726e8740e9f7393e9e833be496b025bfa60d42b81dbfcf61705cc52605eb39c72f4fabd5aed9c9fa2908744745058ce6640f3f1945e929ebb37caa64c27772b8492aad1502192b493dacae35def4520481ea33505e76058dc3b8c954876115988af1c4f8606f393b73bffd01d339853c9cbe9213eefce63b9e767f0946e129df8c396c8cff59733498890c5c66bb6c990a90d3c2c3939e1cfe2704c5024671f8aaa82d15f4d6e7037ea8dd331b88372434ec1c3983bf)
(pk 9 28 0x24b8cff3be7d3f27e29b23eddafc2ee727e2a932ce3b7be9df435db4c35ebc1dcb84473467d81439542647c2b88e07699842e7e7d661246a3bb9c9f6f434565c4acfb69888c42ee3c72a5f8036f0ed457f3ae864e1feec17b7b1d9c29bf2de8a0326177f57685735b2caa9267dc369b8cfdb2b7ae9cf13c05ef88e272ea1c18a5b286f09be9a99d265d1dca51bc2b89d4c6cc54fb9dd711c444e672ea58ba6413c4d72b5c372ea881cc283d90ee8349172ee4a2219662deafe7365efb9ccf7302ebb5af6f33eb85f2a927e7be3f1745ccd54d90fca8e87fa1af8e54078949b85c3a4b73a93ed69baf3384d72f7dd729110b8c5ac5f5bc0200f113fc5f3bbde9f0723a037bd384c3241a89c909864f99766249170a4aa7e6a2be28065d95eb827d8e18c203bb83a64410ebf8c7d30e8fee675c2e0bddf9feab)))
(br 80
(pk 0 0 0x0)
(br 105
(br 136
(pk 9 27 0x73d970e17205971f9ca76379dd7f65c327eed67b1f26e01e54981cba64a8c35d8073fc61af73d957c7f5da1d7a9f322fa0f4b06f4ef8cfe01dbd966a653fb8b26ea51970941bbe49439ae8d0fccbf18a0189f1464bc7f65d3bf786f9740ea25525f52f9029da350ca23f8af7855a2674328f1dda75c0e8614709e2197f93ebb1bcbeb9652aaf50cfe8a7b5c547e8a33e8d338b9c42c312f3eb1c2e8ab92a92d98fa62aba891271748615455f2f6f3f18cfa793e6b90ea3816c72aa4a1d1289790c8709c7c73cd7e328bda27a1d6f33411d53c5ed920b897551dc68f88fa1f287286a2c77182c4e7b5c4fff40751b927c58b34714773c8f8fcdd05a58d678bd26e38a54fa228ff2539117d7513aea488abb87ab84266a570189f8e14721cdd5d090d78b925492c874977097080c58b5d89f3e10b1d213f21c6eaabeb1c9668e373da01ae33e8744035747ea5735c9227c1b6f0c1ca8ae363a1858d6755b2e24127d0eeea1ae87f8e22664f859ed0fdc51f40fe7)
(br 108
(pk 8 35 0x6ec19ac91f6399a197551c2c722a7b4cddd7ca6b142e3cc502eec0c41fa5e8be5516de37d67a6af3211896f32ed7adac9f3fa5881e4110883ef17fcdce207d12ed9c1c93f06b78592c62a2234ae35a4aa391f0bbc834110cbf9bd7065f034ff755bc5d39364eec732edd4973bae47df551c212915871b24a90bae390765f750b9f688badbc96a26b03424b783843958d34a7c6551d24cba28bdc62743058c1292c754712ba79df54576af)
(pk 9 27 0x17d722e40ba2d9b787f2654e7b58a31acc2376114b5e8cab2cb6563a4acf04a4d44924b12e355a754817d2a85976e5def24c38160e24b2fe640a8de99cb625828f3e4f8592ede45ca5b0308b264e6403492dcd44989e5f73c9fcc16f791502207cd49f0319af56df60c66784cb849d54385d24dc2566de25e3bccb7ce4524aec2bcf6f1bc9f832d99af5ace796f09c4247c2ea3258e1b824877480d95ef42439f73e0b8332e3403ca13990073e32bd8a0cdd9ad5a9aad998749bfcc07ce3ce34cb8c6e797ccbbb0183de4a7a34be3b9ac278c627fd2e99cf80714e7e32a2f8bf252cffa88d067c6dbcb7e599b1ca96f6b25955950c65fe12d7c6665e0cce0b02d2696172dfd3d48224d7f2c8339edf0e5bc8a9679c1a1b8c570a8340b25b5bf8be1c954388d2a074d67ccb71b9e8733902ad0380ede32ede40de8cde7e48ce2e32c8d87b7955c66926ecae2d8103977257a83177240c2b35453f1271455e7a58d233eda4a81c87390e72ebb01dfc970c4f1c8f3432a99e5c283cea9bad949a4aecb70e8a75a21725f3a9)))
(br 141
(pk 8 28 0x28b8bed2975e23b2e7b53e1b93c138d67c4bb969a6a7f0bad73df50dfd79ce566bbba03c3818af66e615ca89fdf69edaccc5201cf9ed6715e388bce61338889d77e47557c58719320ba7cc470593df6a7cac22fe615179bd05e34562bad139ed7a8d30fd24ccb870ae557daa27f9985cd69aab4adf4e254fa2771bb791b1c57994b2cadf69999de4fefb1a2b65a7de6979d05c2fddcfb9cc24f849ce964f92fb84cbc59d24bfb4f649de88ec89e0943b2de61730a4ca5e5c4967f65c09b2072788e9f2aab4af0ddd79a6d629fa51fb40bb96399f643e5bde56514f62a55070abea69834a257c628d681a87639849f600f7dbce0dc9e086f4c7d33fc4496413097cadf69fc9)
(pk 9 25 0x75dc49e569f57c6ca7ab65d962f9bc7d4fbd13d0437849be331285d5467c48c19df553c9dce5192c7110b999f8926155fe85dceb5d8e094988a934c0d2bdaccb996cac0b3ed0e3219cb9d7fabd06e17b5c56f7dc922e39765632aa7746ba1f9cfce7295ddcf157d00785db257a66c91ad969ab09c24aab9a580e07cabd4f813188b1c961c36fb7d0df14dc20b67db8a8ae5ac45caaf21fc6d26f037859725806be9d996aa45bd024bde3b5c01c9c0e1cf627e51f5b2ca9e5782d72372f4af3a0c9f9952c6f1ae2b4c2ae769659eccb7b245d938279f378a92f025ea2e39c627713588efa37803c2e7b69b3ed51d211973cd48c0b2ae7d3f516753caf660cb9de67e8a57916e5f4cd81610cee3034dc228e6b2966343848c314091bbff53ae3a83bd32a3bedfa7da2a4e3e739fb235913ebae39d49c525aeaad975007b33e8bf9)))))
(br 101
(pk 6 32 0xb2a664b0762232caab79aee3ba76e799df7b025b1ae87a6a7fb8d1e2b79809370e5127c55314d2c4abd3af865538eed3f3413e723fcb2ebf)
(br 141
(br 109
(pk 8 25 0x124444f911d7c3654d5dfd5cab076ad658f7c06cbb93e85ad7ea552ec7879d5524559b154fceb1a34c375cb2e613385fa8256baf4be167d05a1cce9acbaee935cfbe3eaf5d042ff3eeec17553c39725977157a8d11e21553ff4aeb4faaa22085a24cebd43a6c93724939147ebc29b5cdaecb8b5d5e39173afef8b957b9d35209117c2492acfa7d2afbe9b738afb5d724165cac137647a547b1c920ff8258e7fddb8cf0ab32cacbde87b2e8731e6fa80b9b1702e349b2b20dc893d554b975e92449bbd32e638fc6e097d7047acacf52b69ab596e3748cfbb2ed9c2acdfb196ab247217799f0f09545bb8f7b)
(pk 8 24 0x5e801f9d5aee365c2bb65f6b3724dfb897c2b830be4bd2c9158763eaa0f4a39eab5c3d79d7dacc22233aa0b2abf6e30ae5f66eff4789f87b3a2e49c7187af3bbc4044d951d75455eae53e63ab39e03ebc7d1deb8cd155931ded3ae5c2e15039109f3e567e15cd9dcba604678eee3710085d0f5ec78ea55f50f1c9d6485e6af647a4856ede63b89f2cbb248febe71bb2ae32e90e5f8a5d97f9e34b1596ef80335007cc44e3d433d355ddc88c3d9372f8ce2f8e2215e547e7b4c2cb3f924c11778ecff4e215f77f49eea5299c370b0fce235caf3da07035d3ce423fcd4031831441f535b64c25d115120dcab53))
(pk 8 26 0xe2659a52a2e7a938c49e3af18de2bcf05e4c15cbd2a49a5bba0faa1d4c15d297c509c8866d70069f8a33a6157f00a18718ba5eb801956687bf21c02ca37b645e9f1d01683eacb33977c57ee7b1e6c6638d7314454dd717b2a7d2c40a0d678bc069f3addc771eb69b2df53623ce29b4a03451933afc44fc321fa2a242ec72053b6515658899c8a960173f1afd3e46106e252938fcc90215c0d7853b1bce3b29b3fa4c5403e6bd)))))))
(br 97
(br 177
(br 135
(br 161
(pk 5 14 0x1a6e9704fe5f299355a6c1f295371bcc8b0dcb69aa6b9e2a7ce7662ddf8a6e723)
(pk 9 30 0x539c5f9b1c669185f2e6b32f06e317c1a55cceace2e49ec9b32e4df39a6c17181a8711f4936a639e6d95c8b7994d068732348c8bcebc1b8e85c466bb05255932e069ecac3215374c41a295e679b73a6ae0a7d957287191eb492986e7b2b018f2e159afc0a0ceae686d3efe7f935658643868cf678a6d243d9afc4d09830bd3fce41a694cc9ec23463e92707c39fccd81d721bafd7a9f26c6dc4ef39e0c79714996d366dce9f418be289d970e93e6d225cc661f739373467948b7e9f2089de10a22afc3c450d87e185e6987c36b94f9a5c67b35a6ae78724cd2924ffeccfa42d3682d9cd3866b4399a49599cda31620f7d918dec3ee334cf7d2b3c86e7d8c05b9419b5cffb03b885787d07140fcd973178cfef9a2274814bc9ce3970e8146e460166cbd35531a85e0a46cbc0f36bd089977adc67b43383a63688cd652e31334c9e9b66113e1877e194dad90e7c2f028acb4fccdb6d0d354fc53894c1803a986cc88e6892873fd949e9b4ef4c2a85ae5b4ba69ed846f699c22d9c369d99bc97504db45f306dde09bd9e6acf33220ad90e455b0b7ce0c3fcf))
(br 119
(br 125
(pk 8 29 0xfc64663657b371aff26973825a61726ef31ecccadafcb6576a1cd2a8ec2653640d3aa6ef904ba66c935a5c853cde4b4eab62b778366646493db383365f256f7f50fd14ce5b0348bd9568ca1c460abb456f6da65190da762d11cb70cb94579de87bd91874c8fbccbd2d1ecca9da2bbb4ce8975ee322369df064192ccc157696c466d4f26cf6861b2ed232b1932a5994fd060a1d99da6993702defaab41d8286c92ac23b381a32f31303706ba08c96cb8cea7b8b7eab28e3d341af8bc87068eb25ac15e183b53cebeedbf)
(br 116
(pk 8 25 0x17e65ce174cf502b686d36c2ddbae06876ab576c38ff2a21d7c8c5ed8cfdbaf522a8cb6598652cd8cccb849b8eefd92e297eea528956b82d8d142ebd43d9496d619ccfbf27b4528fb5a7cbe19e3046cb6f08c9ae6dd29a975c69f00aed6a626ed7e231969a0fa8b9b6a1bf613290a2dfd53a97ca496239ad5afaa1b0b8c985e7131814dbbf028e100a1a897ff57631746b565f5402a2173382b306d7e892900889b4be320a5e056d9fe17acb6f2458ca8ab59436ea33898d1216b6ec8a2ca477b24e3752a84619b246b3d5a696500926f41bf232f605530a71483e716e19e5a6daf320cd72e86bdcdb67905d4a98cba5475b6dd126abbca0dba9acf68adb0921b3ab)
(br 161
(pk 7 23 0x176caa24509a6a6f8599ce0f99e4709d5e5497eb649dc8d7066cae76c75d8d7b364bae0c88ca7ab32b4e7ca2f495c99de65f06a467f562e81a2f3fdf54322b954fe9f75de68bca9aa76e78cf1eb6048b179fdd7a7cbebf4d5c9488d36bb15f9dda653edbb7ed5a5537d3e33c626c975e6cb353)
(br 206
(pk 8 26 0xd61d67ab591488f8ce34f02dea9c6ef0ade65322cb162ddb167962d737a3cddedb295d1ed71b2a1d36aad902c2393772f7fbe2d3314d16e31ac975ba8711f7ac59eb03c6b306612c5d5c1de47ac656311d7ac3c1056e6fce2c6d0f2f94aef5b829a8683def9f22cbbf338f29e664144ee7decbb0d950a81a839b0d6f258b530cfc143656dab4113e9b11a1c49bbdb1b19d165d19d4cf33b41dcc2aafcef2e88e16872b6d3a8db142143a6c7b6b4194def2e598c2ea8b75caa33f31de64703e0d368aac835ea95a1cef0985c57350d679739b24acfb95f97e65c636ac841419164efcfa984f6b648ada675b)
(pk 8 25 0xa8ce7577aed9a7b83b5474485b445612b888ea46d64f0455ed8477e325ff199455e69b531ad9974c7c232be76505997cc0ba235cd9d6e47fa2c56a70624f51af3acdbf60b5b167aed3bf320d3fce2be49b11649e76d0ed4ec9bd8c621b64ddaed2edb2f61555124cf48f693fb24c18d9bef7916cabb93570628c52c62ad8de6fdaed5175dac11792a84d24ff30436f3e50adc97d7605f356491060adbe75734452a1be320c831b36836ba0a37afca8917aecc59ef6bd508a8ab0d8cf08cec6ef53fce911e333ec246d4f332e8ba1746fac19721b0a059b4e3cfb6518df817348cd92f545ff356860a328753d3)))))
(br 161
(pk 5 20 0x8c7e17f1227fb6c4ead3fba464aa45a7cbe9b5db8ca57e13)
(pk 9 34 0x1b5e8c9a42f713299359138a98eead7b0b2be9306a8b36299a45c137f9977f134235ca8874da070db341dbc372de7b332997b9c2f3f43219ecc9ce3f79e90fccd6c7fdb0c8996f199fbcbc232a2eadbefb561c506f63f2daed2f93d7a13793585cb25d6dd5c335352bf15b64cef3438c4ef1c4bc6cc39c50fcef3327eea38cd99d0e1bfbc3f03635defc7cce8721f8b5e995d0df097be7bb8b3f17dfe9b1af32f787fe6190b154ef6c1b73a2ce08c45bd20cf9bbf2fc7e87ca17668bc318e23ac8fd5a1e4dacf155d8bdb645c99aca6f5a1d7e1d8babf73cadc455b459ed3119a4619c21f20b4d0e9ac824f73bcda1bb6c2dbf11a78e08bcffe78a0d85e672bdef5c9ceb7355736dcc3f8689056365b1fa1d3b37c3fcfe7eec67954771864b28057a11c30b90e5515cd5c5990bcae2bd914e72f527985adb56603d3543d94026d059488d0d9722d128a877f10d2f1dcef7965d3633c86bf9b6be0ec1fcd9de0d26be136ee41fb3ea5c9fc3a304ef1aeab94aca179fe6aac9b1170d5eab632b784459facf67329feec56bb4edb25ff3432ec61f31c5361dc5b64fcac16654c283f13165678aa2b9ca4febfe3))))
(br 155
(pk 0 0 0x0)
(br 182
(br 125
(pk 8 30 0x5e958cde794daac473589f4c8b07de4f2da35d58e43a675efd02a1667b93b82d564b335ef5ea10c8dc2e5d15f12487bfafd5644ebcb9ab865e9efab36c197a06ef43e17498aa0e4c63686efc1b8cfaf1ee657e4ed74f699d72e26d501f3e3e867cd8aa4cb6fd9373ee522c57143e5e1c5585330bb64372ea0de48b9a0297c4896562f9183ff129aa107fd745a1b9b43ae3c62e66dbc6797039062b15b35f4fa1e41dea1a2f7855a457979bc20ed5a9603b38d9835d0ee03c1f117a962d051556b2a2c56662b2dea20f8df8e9335f178bf7abffa4d81b0c4183e4df983dace25f8901bc601ef61c9a26d7d5a1d94d62f74fa99cabfd3ed681ddf97bc671c4a19183707fd5927cb89d7c34fb2e49897e5d2bd759b0d896e3e72f5c61edeb5)
(br 161
(pk 9 27 0x38ce35f4fc54daed0d7ae7110077a9b08cbcadf32f4885281582933689a6abb4373c975caa2f9988bf6bd79994343ae224d420b3381f030dc261d71322d03e4607e1984daac0ecbb499c69eaf326ab2e9ad263006ac4be4ebdb493cba1e6649a90c838748a9f17af50f2b03bcccf885ff2554d7ee6c52ad01d5a1bb679818d35d79bed917c511a1a99156cbd17b65c4b6db0e88dd5e6ebc88939a228a5261e722877326929bcc4445f39acda66371a48a9b0de4dce877ff72e506522b24e6c9b0373a7c9bbd6cf92f5166cf5e418ab34573cb59e488c267433dd0726365c0e2e4ceac4c302b9fbaee458ab261f1c8884d0dd7b2e8903d681f5d21df8f39b05f3714e74daeecea1e7fa0ca6166b09936aa5fde8ab973c91434f9581f88ac0e2d44a0c5ebd099555ad95f8dc566e857e42c0f8853e797ba24f37e4fb3937c4e3ce5d110dd9703f5268e914d9652e118b7556864d9f06fce5ca7c0e1bb2e7b60c5f0dd0d1320ef444d65edf94c8d6a49994cecc687846ce8759b99c93fcbae74faf66b2e8936a1afdd5b6e375f6f)
(br 197
(pk 8 32 0xacf304874cee25d43448b4da9f0a79677119d4c62a2ac37153adda1833abd9092e88b0ba18ee5d0ec1b2e2d42e333f34d64319bc8533beaa87d715616ae2e95bf464cf09b0aacbc33c4616ab0cb6b3735a0ef419c7fde536cdd9d0b9c474ba1bba4f69b4ff56cb8bd575edbc0ce633fcce696f53449b42ee7e33a8a76f04b8c646bdc545b25d359b5064402ab666d1785c44d6e35b06756176c07fd994d58cfa102a85a6ca5b3371ade23bf16a66bd2abe9adb66d5f85c1c199ad22982d49ba97cd6cae72e8cedaafaf65c4fcd710ddd3062b24856614c2d44265d0ea0cce3fe073880f062dbf10f2ea244f5e2519cae4dd217698478355c9a37268ff957fa4d226b36afccc0e47f7)
(br 224
(pk 8 27 0x21999d1249e5cbff7110094c8c646d564d9b3efc629f90389bfba19adb27b9740e6d693ee56f3db21a6ad93597832f5362619dc4536606bebcaf66b6ede08ab2985dc666922bfa072d81b42bf07c473be0a83cf6a1b81eac0af22117336dd22c4d9b1b3af4d995ee8645ad8419b79db0b4243a09839747470322dce072da7db65d0e825b5c45f75368ae6dc68787436ab32e2e734a1e0c6eaf4f2b68322dc49b5a9138df775e1df2e0f87fce78303ead361b03918bd79cd8896dc40e5d08db6fc05f8cd358ee1d3dcbaeafa866d04afdb76f3f6e32dd08cc140b7156fba1e5be6c0b0cf33209113cae62b5f0f80d0726b428753d3)
(pk 8 33 0xad7cdf0348b019745f0a6d562cd6b90b9c4cccb959b4b066c2aa817cc565e2d6f42d65f6c15b680c8b5ea7de606852232e156c5b716d9ad7aeaa436eb1851300fca0c5ac52f5fe65f8ccbb481b9b36a1c067fa281a612c15d03ae432e36328afa3160a87439be22f412abe5dc60691812cb8dcb0426b656379a18aa7dc7e4db6b094e3360c325265c2a1caa2367f73cc6524d6d9155d99701432b530b59b14dce2f5ea1b6d7797114955d58bb7818ab79a7ec155da655035f433576f5ed0afc1f)))))
(br 135
(pk 9 29 0x3fd5a58350f88c811ae87a4d950e07f8d245757096fc4639f1ae87a4aee8715c9b7c9324e69a50f03fc665ccafd24bc9324d5b587be660c47d7847f49f2b12d27c40e1bb336d343236665b2d3640d4386e288aacd39a540311b88abaae69f3322de560afd97290a259243e49bf49b8cc24dc54930b0c41a0f56e31505f336a6c151a92db6cb90d034810d8aa1c6b84c155a66a4db259371d0dc4b9a332701ba68592520946355c82cb92c8c25d6a761b1ae9f798aa1c3e86e35501f56554fb8c1269bbc0fd17481a5b33179742b07fca0b8afc718991817e936440e330bc8c6e05cb8ad15a6f2cb9e43e9b9a2b55cdf0dcff45568bd4832153474752794a2447cb4c0e1b89db21385f15a67f8ef9f79cd1fecaed8c0ead0dccba4f277b8df912bf715b1125e22ebc4ecb8c9750d3e076cafeae96b5)
(br 139
(br 141
(pk 6 16 0x4b039642f094b3c65ff965da61738cad9be9c6aa52174bc4b56f22a1715b319fda8719f1becd12caeae5f88c31355a1e13794dccae43599377d01)
(pk 9 28 0xff04ccd6878c48b7e36f1748b49b8db7722d69c5fe5fbbd343a0fefcef231995ae7d71bfc3a229a5e06f8d5b3e00f8d37e645fd8cc262d0ea6c2ead499dee918b2e0907c1404568bcfd485f95330c7e8740fd10c5c74ddf66e87ec25fa6e4fe3114d0555c8c38bac499f4b63455dc3a7796c1f2909a6bbeda6614b0460597e25cd26ef306a89af8934749e05ddc230f94a277d0e536641d2a450a5eead3d917e1b0dc0d2db4c45e5343ae207e325bf6cba2b64a6190d26a583b2ebe8c4710b52c0f347ecaed8c373225b685e9b862e212ad0247ed30a7d0350c96a23903d5c4b6b03b13c2f51347e656c4d4b5dc4e35c55e66b178255ae32eeccbd503558b7112ab5349bfd33ec0daba1964aba6a90255722189d79aa265130ff9de0ec4fea06ab4a41ff3f0fdac2e432c974b64d221f564d26867eab4fc9aac1f2693752038d635ca4dcb8ac022f290c87d9716f19363a2b86231df9380f9f9599aae27fd87cff9ed2fcc946b5d269c488bd8cbf2755d2c4d4b1f8dce2d30bafdd5c68727be85e155acaab9b4ef2355))
(br 183
(pk 7 23 0x509e4a1779d5168741831a94316315d694254833de3760cd3a65fd9ea24608eecadb4ff1988c36fda31c51def2c29319432634a91350df5e50c58d941b311507ff8235b31d7d0aa9d78050e6d56fd33a4d47fd58e99375fc58ac3600f04ab678d6c27e03b3edfb2630fe24778ff9f4d706590f8744e0765d6f)
(br 119
(pk 9 30 0x150b2da142be5d222633236458c8c9e11b6d36e65f8ed2ee4c0dfdbb4fa8b0467e021f98807353cbfca4bc22cccf93fd4bbd33ca1c8b19df26305575505e9fa10bcfd35453ccb2522315bb89b26fccc86c54a447dd1760d8d4bdd79169636994babcd776b13e553f3bd0623750be849e933594aec55e75a1ae2ca7da6b3c8b297556aeef3d8c33e18bb37cdd9343d7327902ad22c62a76aee7fa7de6bb5d77533294b3c906ad4d53c4fbb01bc12ec547089e621823635c377cb2f74cc32b80fc9c14b2d37d940383512e8d74d503c7052e95c69ddcbecccaacab9a6a4b83c419f1c1f27e2c8d94f8bd2d42230e15dcdd36e88c49f8313c83ea25ec8c417df3312c0bd933a5728b2926ba7e3bcb23fe1043753f4c6a108a19a96af0478322968288949d4fd6c4b29748bccffaecaa6f8ab290659174fc4b051647f67ab5b43b9f4b218f04fa6d3f5d9456c1d8d3a29317bba52dcc183e60c826996d3c55ea18bc7cff0d817341ab2edcdab)
(pk 8 28 0x1f4b2ebd34d6b9bc943572693c9a655b06fe9f5b45b4f155c7c8daf25b4d45912c503b7f80d2f66279ddd79e4889b1b7e9783b04e5e9e5f682cfb4b1ba445b6ca33c7eaddd19f69e3a13bef965c3699fd2c866a165d769fe5e8b0822cb31f96c3acbbf7770acbc57775fcd46e95a6c595dcd0c4cfb18fd43d0e7fa6b292628621da6acb8b245a874c27ab7d36b2b6c0ee68b63acb821799f85d0849ed30eb2e77a122fa85b66fa9b1b5341a7d712bc621b874cf63097c9f43076efccabbcb9349e8b553214796d9fe394d6ae9b6f0ebcb36f6d92742960a4cd3c1f99ea1b47e64ee331fc90fe4c6ebcb9d5c27bf00c89c5e5c5545a242a192c7fdbc0f3e3893c06f556f2869e4b2868744804266b5fade2e69))))))))
(br 172
(br 92
(br 139
(br 124
(pk 7 22 0xfc45057eb16c9febb169e6cb366fb4c02cba91b25e2e0fd163a2eefd63c626f14f3779e6e35f6752396207fabc93d58aa22ebafcead57197fd7903cc21fbaa2d27b2eb112fcb689bba8c9555ad977d8d575bf07)
(br 169
(pk 6 18 0x5fa2ac43a4b2e81fa1b120fdf9185db22ab6ade156114ab1c97ff444cb88f13af7f2fcbf9a7f07)
(br 187
(pk 8 33 0x1486beaf20afdeae9097ff4fcef2319917976fe03b2fe27a9b4248922d483b13aab63058cda578de23aff88c60bbed6f2b3bcba961f87f7fc4897d5252fe1a026fda28d7ab9f8bc5cbf226e9f719610da97b204c960ecef4981a091bc0df6a1a7f159934b8c1adbc57b223039743ffa258ff8e98fe3a279c9e47ebf110385a64e24611bbcd95fddc22fa0d4e4d9bfb787f391949da6b1693c453840edd9a15938bbea6d4b0e8ff35c609848277e39b1053c671df8d7193f13d59ed2b22b231792cb100bbcf2c225cd04cae4c6299b0fce42e221f)
(pk 9 31 0xba484bb7e7ecc65780490f709ba12f7d6b88e86812098ff83f22ccce4961daec3a45facd9e9313cd0123ffd4399c24d62571ded565f88ea393f222d2fdf72b5ae137be754dd11d0debcbf2fc5226bb16984027e6e88ef7d6b95a1a9a221f0c19b0a413bf0e9ba23a98c24f6a6bb856b9750795ef7d3c3d6d615eb79592c4c45c5269b13b2e356fc3a7b5b46ebf897b233fa33113bd36efb07096260f9fdf57ebb0a83a6ec5e47d3efe14597573359e1bf5bcdf718c582637add1c5a5232ef3becd707fcefbb027648a97343f2255cf09dee35befc6b975b29b25bda4d04cd55fade2d45838e31325862efd3645d896235ca5a6ab92c440e83d3640f1f87fd58ef41e2a5d11db217114d8f6a2c3fe1f3885a7eda0d41a97425772b6c835e2b5df42e179936bdf1c88949c512b9a5ef269161f26813c78b12cdf79d88967be7e2bfaa0f3e1507c725d1aee8eefb74b649ed30b88ae6d8dd4da3abbcda108981d575784b77b65d455fdf7dc56cc2e7f1319c4914975a07fc4d35a693195e7fe24d0364c77896ac3fe69718fc771785cc957334346654ad62521afd0fc53ef87d7e034449f9c52efcef7d0ff8c4b56b10087e1f1955feaf903))))
(br 153
(pk 8 33 0x1262b9ad29ed66e87aae77b6c555ad917635c8fca7f5645ab5b615ebcea4ab044c3ee37d04f2c1941a6da53687d36fc0e32d9f112c66067dfdb8db625f14daae839219f23ae5dbc326d1d143962e56a1a9a661d11b8943d40ffd286fcba663eb9f83acb12faa0c667e1a8e44a238913b2e1fb13435f4cdd25d19df9f8cd12e30d5d2937bd96bf084ba2f1895e32fa61139b5d7230e826ef0242672338787eb6db0fc3e4181d12234d4bfb81a89a242e40b2bc81c57429ae223128744ecb4908d777eb7c31fc93e7a4fe2a35d3eca0f93c2e778c5f402e366ad5f88ceadb36b8235df4028f19f19377bd955a75354da4dd5a6b69c9802467f1319c35d704f2d9775e394d50942ad7686b7a9)
(br 181
(pk 8 28 0x125b18d73bccfbea5b4d1106a7791913b2569be497e64227515d59247e5e2bd2864b62f2b3769d47e69662b75e34baf3f4d5f989e447e87cd2bdf3df92578a56d067f433319e706e34d45432bc4f7787eb61fa10e3d2d08e9d786d9311bccbadb436c8c96c3ee2ad4fba52ca12712d7efa1d252872e06a4d9254bf3d6256dbc96c0d2b04b6526ad29cb0356622cea241d8425d569359711bf55d4286db1fdbc6656049512625deab93719d83498e925a409c8bfd68cfbb04bc41e9477bfc2b86bf5dc77e0f83b9a7246b95753fd366d26c24415b3ce0c813cc3e2dd6ba4019efa08bc0dcdc0e9aac2a3a17aff8c6a1d3608e997891dde60fab4ff69afd4859eef2a9f7926ee9432da0cfe52ce80d56adcb0453f5a8f17b4a86cb4bb1)
(br 174
(br 135
(pk 8 25 0xb17109afcd6caed32912ff66634937aae0f9981ac7ab524fcebc2666524f581e6b1fe18ce4b881d5c191635d3b790b9befa6cf1099e10faae71bf20d995aa43fbd517b8bcdf6716f34e1297b8407eb57ab078a4e2f2b1e2c0e33298c6712fb3f65ce30f818a59bc48269275ead95d966923e1ebf432a3357862cb11226fdd26611d8c2e52924d0682c23570413ff09ad12261fe6e251260db21f03eba2e8ba0d4f17d81f2bef9260f17f35de7bff49aaf23)
(pk 9 27 0xfcce9c5c6cc5e86893fcd55eae66393a5161715dff1749c11ab9dc666f2af0675bb906d68641c6807f56f21df9a55fc91e1bf3f92c4e836901d1a5e494341bdf36f1d09420392668fcd6d97127b8db6cc6acd3e600735c4ad0617128881cbaebdb6cb860d5c0d048077e3d7a546b651e64830aa4a1bea3d5717dbfc8975a75e32f31d7716db3bca9d24592504cd1a6cfecd92269fd17a6918d48f1579c98c432300f2eea445afdc637a86b4e30c8d5597e1f898cf4edf4ccef794d4f0cb4a5d1bc00f565286f343c5ead4b0f9ef218ba834bad3317dbbc2f1feb6de5bd06778bd9d26bef859d20d7d019be01b2d0c0d0483e55fc9509d0784c06663fc72134b66e04d2c9f5a7941b655a2e4183a699d0f94398c0c7a67179619e6ead03a341f4d0b8d5587bc0cff719a45482d1d1aad0248277cb1b2fe603b4a8d65d1ee389b1))
(pk 8 26 0x2b60c4652e2db7d235573f234c87e0d2597f428a4bb17537c64cdf4ef1dfa532e3287a1bea84cf88e3b1b78ef1a788990c5f1a1aea43bd98d7236de1d7dca826fb8c94ed996b18f234679181256bda7f352ae4b5784be0a42419de2af341e7f1916f4a8d337d116d9a7c4568c8be6a6b929b47eac2ffc250c4ab4acd6d90b93c02fa9a2fc384adf4d73f5d1171d87eda1f95bda5b26a5696579de1f79)))))
(br 139
(br 124
(pk 5 9 0x7f89164bfe34505073212203d8912bf0f855bf4f)
(br 115
(pk 5 11 0xfafbfd3f55d1230bf84ecb9b13d586dad43d127fca650fa2957b1)
(br 187
(pk 8 24 0x43bacc4df9f9de13cd88cda3ce24dad90398576a44427f7c3087447c9b44794f3b112c4eac714b8a1f95ac5c6d704c894b5f88cba9f03bf8969f2ab64e44b0dc3a7f3751635db64ef04c9c243fe31597e963f322e835b1b786932786fcad366d7955c7fb144ade716e97e56bb36a59c764b22a996459f554dd45bf2ef8ccaacda27effc996c43a54166291669bcd0d1acfc61697daf3c63befc6456961f)
(pk 9 29 0x199644d977744fc6e26aba4cf55cfe1fa5a6c2e229156f29059ca6c96578b4cf1bd65908b76fc3f25fbe04c1f2e8eee2cb88ba536ab92ccf6d2b496ca1d55c5a6d43c45367f718389f7184cfe4b0b8899e3704e32392907f8ed727f64e319fa4544fdc1fadead3bc25362719657d555d84b135d8d70b9fdf70dc4eca4f03b65f4a41f565bc4ee9652e81d12fa9b455d83f62f236962cc7ecb9775ccabd8bee553ef127f17757fa04b3012cf8c108fc5a3bc3b349913229dd29e322de43e7d5d0fc35fdf0706e8a727912cfc88719f86e39661f99991552f886f7044e87ab5763bb8d573fdbc27ede7e1fb2d5406a27cc5a04899e637192278db277bc9e60f2befc13f188a27ab9a6cd593e7719e595a56643f334df986788d356bba5896561f38efcd9150578976fede5903))))
(br 125
(br 159
(pk 8 29 0xcc714c86ace8d724c3a7c8c64e93358fa607dd9ebfb2437daa3902ce86acc6d375e93439bc0a9b8d622a1484f794315fdd7561bcfe8b34c24fa0982b6a42d337427076c96c562e35f91f8243b3e950b6a10be12ae55d27e82c49ef95e5d663784d6512871aebb4346f38835e47e499b1535cd1774903916f78944ecbaecaa930499e324bdecea4c4e9a097195dbc1fcd8f1a5423127fcaaf0916b9937479173a04dddc637a256f152bcb0e4445a778420b06aaf3c8e11ac572430d699422e9a2575c17f0976125bbf0de2a1c80def8fb42f08cf359b631ad70e919f6aebb96d36932b26cadfce3096989c21e93ea98faaba45de347b64fa0bbf75eeb9d789227c84ad21f1c56f925796f030769a5bdded374aede5774b)
(pk 9 39 0x329de6e8eead22cc835578943a4dd763789cccd605cd3dfb9ad709fd7bc21561a5effd1ff949925f78ca10acfc775d8de1334fd4f9eff18da77dae335d9a5c7e49b9f415162715cdd31c725363c871adb4243256a11cd5c0586d3472f371977ebf89b0ae31dd5a1d7d579a3d215b1f4cbccdd7bc2104aae93478dc50baef330bde64fee9084729322c12cb9751e2aead1e0977f10286fb249710489d94a13ee52d824279a4dcdaac55b28f358de1ff1bae6955c5c07da6faac1347d51c8f45a42d90b8dbe4f7c6e2b9a0547a85344ad9331bc8b34aedc60d43bc2398a0740378fbcdaabab1faa39a472445dccb3a4dd36bb56b2e3b8ae6b646f085151ee334e59a69a960ff8cd64dc774987e0be4feeb81ad90eb2cba1b95535c49623123efbc1c459269ab1dc331393749e5fd961d4847beafe8e4ad47851de06cd1efcd4b65c0b5d1b7642e2b222b1b22b74fa43b6cd8ac1ec47d49168e5de0bbf0b5f8895422d66375eabab1f9987fde143c2e891cafd976f))
(br 153
(br 183
(pk 6 16 0xde7e0c68f568678d4774d5f9761bc47d2920303eaf0fd5906db420e9c83f669b1207c5c676f6589d97)
(br 135
(pk 7 21 0x8c9bf320c661c35358a9375a37a24a41b1bd5a0defb4de03527e10f4bde00cfc8c45ad8e464fe1b9123b24faf2ce83e8786eadca3594b4acb8644c7e8c7348304d0f9b0d5b1937963c439f83b369fc211ca24a46fcb08c665b2bcdb249cbf4d294b)
(pk 9 31 0x1a0b451c37fa1d129b5d70a6b03825b23bc561d8b4bab98ee174c37794783b76d903b43366b34a327f3433ec3f9bf42ab596fc6986b36242e990ca68d4371c94256077d569ac7450e9464fcf7f2c194241e65163ea3c8b798942d18f99bb5d175267e0d6e614720d5bf0a546087f5a10b2aee2eeca6ab63f0aed5a1a8cf7d57961f57e8743766658cce43520c749bb20767e10816ba2eae6877bc21bf1fe2428570794fa66da7791867123f6749b86a83378351fa6dbca1ab90e65958421b9928475e5b2bf3e9166d3f449ad6f1bc13ab8b81f8fe5648cc90e1983efdef650a1085cbf199b0cd6812cb0f1c8de06aaf97285352c9d8c43846f7beebc4a9a2b0fccbaf5daaeadfa6b7bcf789842392847ecc835b796c85cf1fd2bde39086fc1fab4b028b814aba0c729f1dd76f2a11f997d6d0ca2c3e69a90065d8aecf01afd98fc4acba85a649aef2c5de9006cbd299e49ec6226fcee5fad881e891a850b8deab92d6f27)))
(br 174
(br 141
(pk 5 12 0x921ad89377bc8b4a58a58cebfc68dd01f984250838fc779ef0bd0a6df8bbb1ad)
(br 113
(pk 8 22 0x1b035a12b47b8c5881e75ef665787e35d77a5784ffa119ec873c6697bd1e647784962a4f082c32160c3202c1ab20e3de6ce88b8caf34bdeb11bd03c3fe9563125dcfe2a037d4491637b8cd2f791886ab6952cbb11c387e051fe95961faec0df4449623295da6b1bcaf71df9c4691fe3b990186ab9bde4619448de7e5fdda11a3ca846acd62e9137ea43900cff691fc8bcd1e87b3758a5fdc11c162e9de8306ced06bf5b6f21f)
(br 120
(pk 7 20 0x7e03f761fc681f13699a4de1c23befc6222cb874bf3fdb1bcd5ad374a343ab10a2360cdaad2efa5a11c5fe37ba47ac54a55a6902d8e5883bb11636641f828483e39fb912b2f2090555db207284fca426e958812277f19ed30cfdc0fa8470b2d5844a156e084c6799d56a36c5775db651ed28df43c3ebf4b)
(pk 9 27 0x890a2e829fbc9f48f3ffb92c0e1a8748c45df88b2d9779b89486def05d324665fc26d4dd079fd98dfe4632d7cbb839d21f24bff31dde3ef0a02fdde6239ac3652bf1b8ff8d3ed697e0fab598d1e6f1737fab465eff2114b8334c45f96912d59d203b10c120c831a8ca490797a502c6834937887e951a9312ad3c2f7d5997625688d0f3358aee9742287e842092e8754fe14233fcc86e0d7eef7c4709c19a50701ad650b6942cc19830188d3cbf8f29236c4410f81f4b12d59ef92ca4ac4708457cf165f90fd2ab4ad3b3f8deb04a409224b34dd82e0a662b748108deac0c679a457255a3fd76e9674768ae348dcb1fe1c9313622ae35674af4a333f051e850f56b2e3f794bd6b0421259a4c867a54905a761c2cb03ab5771bc0b1a692595f7e20cc8fd0f7bd7aa9dab4d237b2c971e675961f86e64331e2211076ff175ac23b0483f787fe55a69ab1bc962b25d8846d3f72703e36898362b13b2c2e1d830de8597291b6357e00d709fe240fd681f578e937c39a556b486746f4a32bb5695f103fceaec9b9fdefcc63761c26ee13495e6d710dc8c1bb2e43c18fd1ebf794491e3))))
(br 181
(br 159
(pk 8 23 0x1b12cb419a669b4fa371287adfc3486e0c74cbcb8567e89967c924a0c2633c5a255bf6c0d6de890386e6d7be872b6749c33491b190850e6d7be7e49ab9986c7e4dc81159adb55c3a3b86e6d75ecb93494ac245098b4b79198c7c0c6a9a1304aff8fa06acb3e4894961f03f6b8224183354465642304e5d962a033df6d074b4b3cdf66485ba118c54256210c4fcfa793b9fd2f5a69badb1fe0c8f936fdc42c2bfc26dafde6cf13c0c21b983f6dbcdcc47fde1f17db1f1aeb99e13f66337c323f15871de1f0ced996fe7db3c257d6d15e831136c4ae851a7427bc883b5f84c7e07419a4561f5b)
(pk 9 29 0x4df3388428307cd6ad03e067f0394ab24a6afc3876c07c7f37e9063a4dc4441b6c835d8f0e1188757fcbf2d9dc8f2b8305a6c4614cfb8b18745d22bfe3f66e1bbccd2fc2eab1fcdfa640d75d32ff0af1f0d4de08264458e6b33ea7aae55e0c35c3ead7e06cfc9baae5bb999d26edb2a7f97fa74205c5224b3c6c33e1c7987d6d9b82c9b8c83b4d107f4ef2bc0ee21b81f9a87098420ec87bf7966e6c6168f1a8cc9c523bc621f8da45db79e6b98a94b6d149baae9b4b1ade6f8741a89d34a467dab6655c5703567a7678564fd2139dc581fe6276752c635c6f1dcdf0edff16c3a27455ff8f06f8d0e0e9055a891dcbaf32971a1e4c33d340d718752687449887f277f83be99a4266d0fd88323f8f4d11b31a2be949b4d2a11bc556f719ff2e09a649dc5b657ba57fc770e88a28526dbcda37a1c0d5fa49fe589534b8c1f2507779c795b62965092c657e0356f9a5bcb))
(pk 9 30 0x3fcd56ab1ab659be0edf4d6bf3fccedbc7fa13df9722d0e50f18de5bd48b7dfdcc229612dde1b1ae45a0f49a1ec4032a65b8d62d238d587c69b8cd43bcd1e8955d8f9fdd2b3c06ee89421414636c6f301ad356ca221420cd690ac2ab5e637b8cd2cae231147ad7128b51a0583564d3051715a3dd36208eef05fd20d49a6da58888383632cae2ae9478155ed93423c185ca4da3908306dd0f837996343e878c88f918c514067dd29dd560b8d866688ba50373559b50e14920b1e7db79f88f9988b0fafc47cfd6f2bd2cd28da47d59ad211bd951e4f5bc44570650d5ca47fb48cd1f622bd2ca1231d0d537db69a3c25afcb8b1ead01ac7958ccab47e87f0bfc0fb49066f50be96fb11cb3a8d142faab998df1567a2595cd6878d715478ef35a86fc1bf7f06077d22d98db6ff7481489e2461060d121f234ff6fd28ce8cf87485620ffd9e7d3247ec67ff19a538ba54223e12903b3ab7a347eb14b19d59e71cb03e9562ad1971818e2365217654188b6cdb90ab16bbbc0365f112825268f7dccafb63f3e87d1a4db11c668945acaab83e47df87ff4ef0a0d0ff603d627f20c8c06458de6fa1c55f56f44b6c1f46c1f355d)))))))
(br 136
(pk 8 26 0x3385595363267bf7bcaf21dc93537d47ed950cfcad36cddef455c9fc4c9a9f8686493929d8a99aae694d9121bbcdbf708b07917720960573338ba29995fdd4266fdc916ecacf797fe2c1e965ccd8d70be92bb11372e2ca69714472782581339b5365cbf8d75297e458d75d824f741e542a2066a860ed6b2bb23bb9a420933a6c9a98b116fe825ea94a9a999ee325209a6fbc8662d763325c5116550f9f299253348ca1b82013fd0f15604b920ccdacaf5567e9915762adf4d8d70499c4b6d116ff58c672be761173e535d8d702395a6ae959e35c4d7ca8bc44bb31348c93eba4f8c60d95369099cfc23bde0befca92c6b97f3e52436b33bbc3e26c64df117bd149a873eb9fbf11eca76f)
(br 176
(pk 8 25 0x53136b6921eb4bbb14c1b2cf649fb935164d5d36c26d24dbb8ba13ad16fdb310bd588be22ed995ab7acf2b099a77696e2c1585bcec56cbbabb8afcf70bf917d966692bf75cef5d882272b435531772d7aec0d6caae1ae9a5934cc9797177262619f9641b48bb5b09dfd890de27ddec3fb35ea6a4b5ddbc27567bdc9779f3c2533d9de1a959f729cbaaeb7c3136779129999a7625f3da77b6d77099befbb8d2ee4532a0098d34cda6a62f7ddc677a593654d22bd742c690be96a6627861e153bcd27b04936935f2dab205d3bd9e5f6f3653337c3517a59eda5bb1a67cd956206187c2981f790b53187fde6a4f66d09aee90ab59656d2975c482107e426695f434d5212db88d652fee227de7c9b6f3f)
(pk 8 29 0x9626c6a1f12ccea6879625256ad17e57705265326e7fd896788512bf37c6bb020ec5e58a92e78dd8acc4192e1bb5d2c72ecb2c57632d22984e67ee258c80525c4b99b5f17a1f4dba95ab5c426fbade7e4d2b26cc92d7635d96275bd55946916c02a658ab12d741f159920f8ade19e0bf8415516289337bcdf2f8bd8118975d296cb86a2734ade93bb5ecec219ac999b4fd7aa55226ec443e657b117df77eda503b884da4caf6f04d0dc40e695bdc5cf8d29aa1eea66b15bfa5343fb3ce30c7eed2806fc1d29bf8af5f835f2530b8821f29117132e62299d2317c0f13a1b2b85f975ae7bdc9f7291781fb9e08747dfc9ee090b94cad769a7e5caacd95))))))))),
(br 159
(br 120
(pk 7 20 0xa12fa688127d7efc47492051e265cbf83186d3840494afe9f63e152fbb05a310350a0f7141acf17fbc3f997b3c6e342f3fa0f1826d059fef3ce4f87e831b4b8512fa627e0cbe4ba69a5424fdfc343382746e56e1b2e48e5cc1a0f508552e07184977bc06a26de706def5681cefcfd8976e2b724cf92e01c193f9717c5fee3397d5753)
(br 113
(pk 9 36 0xeef7a3dcfcb1fe5a3d720b75ca5476e7aeef2e2071dccb8335cf8e3fb2a15e09968f7f499ef2f38b7f9fb921dc56354b84bfecef93740852bfcfe15c3f0914a5ebf27c730634917d197306be704ff678bf0a3fbb0ef9fddd4b18ee2f2b73da6fdf162d4f8be3fab5fb88be5e9f1276aed9db9e7f3f7ef59e17ac67e59725a5c904df0595e7f705d2e799c5a25205371dc7e0601a6fb3b15db4976b903b6a3d6b151ba4fe43dac66350af121e2ee0977565c99dfe3f9797697493dea65f2717c7e40972d38f87125c2e4f0e99d219f66bb03d085e2b1d1cfbc8cdfcaf15e1478567b82a175bb5b094897f50b37058281a2a7fa3c5c43eb19ad0788ee09be2a3cffa3b03e720c06928f5fb9e9d91e54fe33f2059f3599bd0bdf38895844b9ea81c25da9b5b107f66471ea8ff0adadc8d8517f6b41a24b16d45c726f8263fea3f6d636e241852c8cc01abccf7233865f885b917b0873a65cc18c22e02b3714917a3cc2d304874ce5b0baec4859d193c8e072ee836043a3b8bcafa2711b39ecb43d245e3bafcf547f6b2fcb2e705f6aeb)
(br 106
(br 164
(pk 8 22 0x1782e5fac4bcea26fe030975cbbfcf5dddd0d6c4be4f751fbc91c130b97f6a3d51ac062f3bf4211c11e4c065f4dd25971827f9973996409d8ec7acff7057cd292ceba6ae4bab5428f6d7882757c1477c157767a1efe2f1ea8c125c9c189679ac5f62fee0ba8d77e7852e3d50efbfb2eea921756d08fc8ede14b1b2e5f2c8c10efbfab4972bd65c2ac6daf1c7c7738a3d267c3bafe11d3a4089d1ace86ae95ff5dd8f97db8a6e304773fd1e9fe7)
(pk 9 29 0x4e8982bf967f38ee5f17a3c792cab16f9e2f9fe56e08bd5a315bac5be09cf8e6165dd56d11377f2b49ceb1313a7e3f9d6273be3f6cafda4274b2be1ed2c93b260710544becceba7cc45f47c133df5779568b27fab18597f0a1671f05c175f658ee2f35a1e568f6cad8932c9a78236459569ac260879f62477e46d73d5a1dae8e5af4497dfc4128e937be071b5d6b705b916c56fe7751dcff3814055f2518ae52669ea003ee4cb49178e67f569fef2144b46067740b8b3572da4c7eea0a39e9b89d8f904e95692b3c770bf0f463398ff968f131fc1cb1a30b79c0c0bc139f3e0b206dcffa7dcf6f858d9f79591dcf82902738ea0a26415c99a75c5466975bcb9e39dd87ec0ae63059d59e1a8e66f99ba5629f1040b765ff7bba77dcf568b69f2b58aec95c1fb8f7f381c7ebb2db89ce592f8b15b6f9ef40a48c14f9df5c8e6c0a5c65df9ea8ff1d67d970b818bc2b5bbba1))
(pk 9 28 0x5d8b65f46a4a744dce75d59263cfbb48cf04e7c4e989f7e95c8daadfc135f63e1aa766fa7c6b923f236fc16bb2fd1eff65c72b7749647fe08673fa74cd479653235251ebb04f2c5e528266de72fcb46b4fa245e33fa4bb0b2e7c855f774afd1e56934917a3b01bf87f0337d7ef7cf71c81cb209976ff6e5fb6a2e53b10fcbb3fbdefaae09543cceb711a5c130b2b62f5d958e4cdd604a26bf2af09a49ba7c9702f740bce567bcb256f48bff7e59d6098eec7d1d86ab3dcebb8de6715704ff5686f5606b933a1ab604b304da5b27b85919ec4f76b65c2ced40ebf176e7136f8d746164ccfc492d9bde11fab146036b37fdf08ebe1b4b246026b6b95b81db55fa750d3499caccdd63fa9d101ca3bb1769243d6d1a49ad23ecbb17166901898adb1171897dc124a5ca2f2da8c4b6ea7586f1703964132da8ee4a65197246895b5573aaefb75eb23883d562d92eefc09b72dd1f11f1da37cb214031652414fe2405e7659fcbee09a4bc30862cc29acb733368cc2a74465124cf9f8ff211d4b233d97f0827d22f0b28905bf1ff6a33a30956ca7c49c65df87f3e7aaa1))))
(br 171
(br 140
(pk 9 41 0x2cca751fc5d9ca357b3a00ecc2e0b28fbb4e33db9ee2d6d5ec65838c5b530412bdb1ded268c45185bdb8a3e03ad80b27dcd391ec175fa211dafb3acaee9fd4c6239491dde6e93fcd70fff14dd5b53d51a4eab6e747b899c19b45b007ff3ab1e6d094e3ab83ffa9aaeebcffd46cc1bdecd7a651da8c13ff5b3ff3914fff85c94a4d23d53bb062720db52e0b999a64fb74d0419ac3c4e272774b4675233b69cea78326ad850c59d66b2a8db55149a0cd776287ac68ea9aa5f9acd24d6cab5dc4df5d8ccc51e33a312b373adb9ba2c17bd331dee07028587f9d5147076b5c62257da5656ee2f3699be07eace037dcdeb0d3a8b98eda65862eef65a3dc84c7eb9d6ae8d0c5e7063dd1242eb8b56e7bb1c6bd9b81cbe6ea3c62a30ba356c0aa5b56c906d37206fb9aab9ed23efd8cf3dd42b703a4cd6a2e286ffc974850659)
(br 172
(pk 9 22 0x4f9dd96486c44e8cf81c7ed971069fe4d0482a5c55c674762c71fb8a0780b3fb6207938a750f75ef67dbcda6b3c06bb830830ad9296381e7d358ffbe5b96e7207293a89e33c4a7aa33c7165fb6d856d29c83435734d02b309c0c2d6f8d59d7994f94f3b3cf0a9e8fc814a76d66e3969b28a3a88c59ef84c4ec7166aea3333c828b20d770a0f1b5fefe18a8ca4725db319fd6eb3cbbfda0f28834067ee8ec427354df4d0551f5638b2b67ec83d95e415c67cff3c9572fdb13db68f86d7e3e538133edb9086f6dbf8667fa3db6f24b8f547fe10529831ed1f9fdb47f37d8fdd9e50679db1d20c1ad3adfdca709cda6b1696d3ccb44ffc1dc54219f59a058f26f91655e49bcdb637bc2e9179ff1a588fde40981e3827dc213ad7812a4679e4bc7217856d5c49f6558db945fca2b63319f9588c2fedacd15f8f9e4b65bd8c84b73f98e5eee141fb6b5)
(br 180
(br 112
(pk 8 30 0x94a53ddffa4d216d40ebb5cb370bbaea286d320c83b703576390a7342e74767a669f5c6757364abb318aedd729504d37ba3c336fa3f2c67ffb37b102ce1674a549b825f663bb84f9633cacdcf70349bbc2b718aae37a5c0514d9d72f2a2cd26074375d078e55ccc836fa7d9bb484c1bd264f09e6fca0bad7803c37e982f0c4bbdca74dec5e4266966e8f704b3eed8ed62993d213dc62ab8deeb9ac0ea2861334a0daa2314c535f34a932b1ca6cdd450c0d75cd669099f814f544bac42d7e52518a4d9d29e18bf6e498990db197d9d9f4797feeca7419499f04936559e034784cfccaa71f96dfef7fdcb1658d)
(pk 9 29 0x9753b6c53277173c2e6109d6255b1609dc9fe8d20c2b298f8c5adc822a4dac6e7a7c2773d1be5c5722fc18a74ecc57937bbef134c5ad4755ae3e7f824b6f29f66fb01a31eed155c9ad23d57fe83165cf0b7441ce8bbaffcb7ef2689d06a1cbb10cee4ac8827e1993eb1e9b2c622516428bb93c338a8db82d2949ca9ef41a4cb6f29f1ddc15bbba7fb9e53050ab091c71f782b37db9e6143154ffdd940cf2b733aec54bee25b538b70c5ba85994c7aaf7cbe4eb97bd376a41a684c4bd8b9e143b535aeed9519affc140bc59c3dd9f3720c3d590989dde09d4171c14ace53c1a99fe4e58a682a0d21705c61a3c656d59cdd3dd163154182ad44b8ce15626b3aa8d3a9a560bc2cb430ffa4233cd3da7bb8ad4418f41ed9ffac4b26d8dd0a2c8977842ecceb1a41988f54ea63e7aa9237a1a8a9863b526ec99d11c1335eb702b301d4cf71ee55c8f062df6c5c138db1b9285063d516483b77fefb972260a8d5b093950e9cb1b904d3732b2d7ca74b88ccacc5f0a04a9e0cd8c149c9aa673cb26dc6f97f))
(br 188
(br 112
(pk 9 33 0x503cd5aeb73ffd31d737699f9d535989ff4da233fd98e0a9e710bfda2fb6e80d711a89fe13ff37aae337ebd71ffb369118cc2574a6f537572670d472d60bed4bb19f649c171d59b88de15371acd2b900fd59bbf6bb26f8e7b472010d5571cc2e260bedadb55c84de17b34f92ed7ed48a690c19ff988149a1326e1a8bc30a7b24b9acf5437d8e37e6853faae525293775c530de1349e4f55b53584f28da8a399bdb88f6be11c37da499f8be022fa198927294521756913734ccb3e466b337eabb9d42c51c57f10f5493b2cca20d289ac7f0cca023ddd899b2017da3df51d42d5723e6733131713ec4fb17f2651791f3fddd2e725d4cadf704b6f2a4860dafca9e146cf51ca885dd763b6a29e25b4860fee3ee7b13330de0e51d8c9325c7266ea35ecb28cedf059a1cf847b46b9a4dd336386abb65e1171266af8036cb9e66d6f7dd595340ed2da8eaea972dd00b9ef20927b6a0a3bece0cf7cf6f0a0f05430c5cf5c894971c85e0cb652db80e6eb37795b8e6007d134d318d61066d1279be074924e18f7f71dd9a7b1ab6ab73fbc25f349503556319af9217b7fed56d4df1bf6e35c9218566e7db5753b1)
(br 182
(pk 9 25 0xca0702b89d44baec1762699a49e5436701729885e0a5c2b98d8bca0ad8f3b44bafb1c9acd0d18ba8a826d25af3650c158e6d6d970b6ae22b6e3d5b92ae86eea0f7f841a6fbec49a5899e813ae975b9fe86b64d26b2ffe831eab1f55d720a5cc326b29368f754c4d3d57fed93ff66866eae6420555c26923796bcb6c7337044ed8c7aa7fa1f9172676235aaf06da86f0a985a44c165b677c5ed38e2704c2ea3c10b3c4b15258ad8cedf25b14cbece2ff1656d45f9233f70b6ccad734ca9a150d6a49a1a89df15181f58c0e39907f70a0449a04a61586012fbffc930c6e79b65e774de2fb41e155b18b3a4bd7c3178f9dd077cb4d215b8815b63e869b877e1ed4db476c7cb687c486d8b63e316662f1bc28556216a26e3b7ef3c907f772994265c252ba9490c3bb98eb84d7612b7d8a3b6cd50ff812f691f1a7ba0a5c2e78170782bb34858fb28c5bdf07f7)
(br 189
(pk 9 25 0x795141b6a1be352782b31a840d9a363365e46b347ebb8cf1889ed66d6d5575b96bc6f29feca20acb5598bb83aba078e482615ba3b05c03c007cda03cf2dd66e0ba4d420b6cba3add575f284c216c4f0a84173da1c85d6a29782b5d425893fe979a3085014cd6b8e9b855e0d36c4f38e797f93d9ba847ed221a14f546ca7e0d0d3393db1aeeb98a8a7cb1c3f63fc47aa0bf7016f28117f6a12f13fc9723e5c2fb49e5af5b8fca6b0414c7fdfff9ef5103b8bc948a9e6ae0941942c7435342972c7435a40a7aa0fd4a0c17ee4d3eea54230b642962550452075bbba7de7c57ffdb172cdb26d1c9e14b82c6fd8175b9336a51cffeddef8b1a2ffd8e824d7fe4bb08c239348738e836769b4ffedc9403716e096cff4358e3503b3bc25f1682460b1cdf36b6a831cae4b63f6d85d4c35b363895e4da395ce6e5885db2da834d9ab98e5314aff0635dd76b1364de14f2b76db6a6b75d576c9ea8e2072dbc8ff796c78fff85db623368fd060ede11c93755c7abf77b)
(br 196
(br 124
(pk 5 14 0x3396ff758a0cef8cfc4c7935c8c1f0bdd6365718b41efdb37d86af7a2c68ee881cac6df)
(pk 9 26 0xb7297141816e44f9a02deb72433f674fa84b9a97d64c76b41972ea430afba4edd046d104f6ab9b5367c6d830987fcf6b6c8f93eaf15ce2b714aea437dfdfb985c2441e62ccb3ea158bff0ae58b593ca56e837dd99d415be070b3a48ceb9f7c81035f7daacb36826f9ff3fcb904cbeea4f43410ffb93d50ae83c27baa7caf411885c0e7e0cfa9faae315885c9e123dae12e60c3f6d304592aecbe45cc3f3042bb3a846758a1a90c177cd648f9aa339893c58b19c2c01835b9ed41fdd0b53f01c57188b56d107fdd3548b2a1082ce07530fc246dee98e4d5aad78129fb131f7b42d59f9062f1f37d1d8d4d30d401e8697c2e53791ed98b37204d9ca6527aa2d46b06a6fb11b60f03b8b6c13fb9f703b1c57291ea9b27e5327e840489b8a0c7fa7570ac7f75886aa6303cfb29be40b1f38b5c36f448f8c4f54b5e15cd652183ffa847bb116433dc9b72865b998b657578677ba219d4ab846769134b85cf2fd6327958f3765603c5f6352b1958d7db7c2c5577b27b6d97f6bfde0b82c1e16bca42bb3860859ed2c41d446df53d523b6d2b1b7c3541fdd14a5f66f9b48fe6fb0137b305d1cd57be7b562251655771092c4b166b9f93df71b761))
(pk 9 29 0xb1ffd76cc6cb6c63b9fee0a1a1a96253f71caae7dcfc4edb38a5cccdb172c5ff99bba25a13655e7fe703ec67c397fe3ba4d4205ada1a7f8942e262d90db762b53ee134fb29ea8263929467b6ca6175899aaef60988362a10b9beffcc2d243b9082610bef6a7d413185fe57ac352e136e708c30d761452e5060f525c629c2f094a84a6ca4f1696c2db937df5936a43c582553a2186e7e4ebb5348d619e5b50977da94cd79099f6a8429b519e5f86289cb48cdcd20aa5e2c9aa11a68a1a7ce7623d9444c6bc2b82c7aa5312ac46d44d6c0e2085fb9b18e0f7577b99b4e0b5babc209b1cf54ffc9ba5cffd77b04fb9c9dd525dd7c7fea70cea774b6835d850d684b99b42772279edc1098d7bf6daa19acb22941ba93713aae9f65057edb6bb294ea5921b5943b5366e43789d89dd69b72ae6f94d347f89a8bff3df26f0883abd894557690e6c734a0de417ee49907f76d44e5337cf5433cd051bb0607717902ffed52ae835882e500a55d78f5462bba898ebef6ca514f79658d6a62f93ac7370f54d2f240b31aed949bbf6c213d0b3e9)))))
(br 192
(br 182
(pk 7 21 0x379348d5b277167626b7fedacd13aae6d2c8a15b639496afbbff55c7fc13b7288eb9e592cd88f54ff37414b57dca626d11d5cc16e79356fc8b9531cd0739e27e03c2d502b9050989dcf018e70c2d4d6539aeeaaeb77dc068f87bfba0b72e22779db00729354647ccd5773dc50e0f)
(pk 9 25 0x399371cbb18c1f473e11b68f75715f94b3edaf1968ec1389387340b6a38cdb92e4b4ff13e7e592c4bd59f582b97ec262759eea0e1fa3edb0cb7cff809be8d295d217bd8f6cbe49f27430cd0e3d4692ff04c022967d7707f3c17cfb289edc3d805ade128cbc977481c067f8b28d1cde47b2724c35b388b856c4e2c849d28f009fe9209d956e2c8fddc2db1deae9373cca2c97db1a4dcfebd659f2427e0814b57f9e4ff8f0307b9f03093ee5bbeef673ec43ff20527029ea963425e58bccd3c8037f8da5e8c6530e6f2970b3ef27a0f73c9b76f617a7cf335278b00c5f951a3c9fe06021dc23db594c0cbe735d8bd1a8c6f79389f7b7fe1d791382a8788f6fbadaf2988c973fedc03463295b81c028f4971b3d985eb674add961c760b49cc0f698b2ac6734637bc9edb6525c39838256ee785631a86d7f4b281a31bdf3e1cc8c7e40ee7adc9edb437f89eea8f8ee1bdc173dfb7bc5e872433c02099cd94399d2061cc048220d1b9e3bcf93ecb6e7e4f9ec024dcb1cb079c5958ce6b7dd))
(br 196
(br 139
(pk 8 21 0x31f4f04d8e5b165c5046b58eda1925739a75c53c72710d04e6664923f2f50e6b8434dcf2c4f26ae4b4df26abc40e3e2c9ee7be48ce3b0b4f31db1f2bc4e87573bb6ee2b19a3175164f74f9b5575b9a67e476b704c1baef21b4fd3c8ed6ccb0ee6471b6f2b85c466266b16358d72860741e98267e49c71ff6e35a9389e57096413d8d5c2ffbb2813c1d883bd8898cf0097213d91a71cb60996cfcebcd26b1db25eb704ccf88cb9aa4012dc4d3ff7e2e891e58b3b725cf52e57c813da47ccbf2272e4b220fd95cd14338a1a0d6c1483d8fe57f)
(br 135
(pk 7 19 0x7bf79fece47d1db1f515f774db3ff7b2f2e7944984f825f921ee7c73310e62fa3b05acf5dcdf20595dcfca0227fdeef89f01706dc3df3c9ff7929cf7f0fffb1cc7f97cefc31f9ec0233c670702fc2b61fb1cfea33befda1a8f9)
(pk 9 25 0x36c36b386d6749ea3ab08b847ffc4cffca56ddb82e612f31f7751e7beee6179ca337308d68cd8cb209bf875ca65dca0db24de241848bbc9271abc9fd982cf533cf78b647f3dfb5f32d738fb291eb9010db97dd2e60ed5f7f0297edd0c4e3f86a25182922f137eea19962e7849ca5652e55e7bd964cb955f1f77cf7addcf19eeec7605ff6717066b1bd42abba4ebb60d59d270daf5826fa3bca7bee79ac6f4761755d4677430ef267c1a8e683d24fe04b6a7c9e075ba182f065b99e41b2b63ab966c493b4be251dc5a2ee73e7b1f4985a58835664da2db1fa8da4b90a3bf0cf736534f545f31cb2b1ae71d89fcb655bffe138ee33f1c9bc10354fcd054996262612c6ae3793ed634e389c7aaffc4a5e55c0d66b1cd683038deffd9b6319e597b0fef38e775df2f9ef5ff19ee91bd4460bba77c35399725e4d3d5199fc287fc7cdf295d3942f43658f2e404430a04bcae66934f554396a623b16be3b6da94c116467b99b7e423c3009fc3f9bebe1fdcd465afca5ca3ccf7bc23ad850f7cf510fd6cfeb779ffc2cf5c0ef0a4c33305a4296e4f67aa37cbfef68ec7741e2f0daf927f5cde403dd10660d08a3ead6ff)))
(pk 5 19 0xfdd1204c7bb71fb8c51e3161f979fc071d05dec31cb2693ae4da3f964a31aa1)))))))
(br 177
(br 139
(br 113
(pk 8 27 0x795101b7239b9e865b1f93c06b5a0c0e63e52937739bef7b2acf1f81d8525b63641a3fee576ce71cc67133c7f850b2676208e06f35c9b2cd62a632e666b418745a171648ebb49e01ed8fc6b0708f6209d334c0d33c71fd628329a49bed3da8df0b20d38fbc609fe4dc152c65fe90cc93d92381cf7ed49ba24f31b73926c231f868064371cb7263990d2c9b5ced36ac2920d22525b524e1bd788330f14b1baf79cfb364c39b85fd30b191398c79c4b6aa666f6238b641adb6637484ca6b1a23664cff33d2c21a0607638a54106aecc26ce6ee701ad646128e63e6b65db63f41aed9b8484665a59b6125e3fc2896135da0f6a0bd89b2a6e93b81617ae123ef305d4adb1fb9e0a1bbf)
(br 123
(pk 8 22 0x15a05498eef253ca019795bd20bc0ccfef00efca532ab41267f3173ef6575d1d8b26129426962b40cad159dbee2f25b9e33ca6610532c96305e5b16e7985678bd1d8072b6bfb36a2d039944d72ff94552413cb137e917827079efdb829459c0b7e258eea53df95ce789706bf17bdec0a05b53f96f8b090f985e0d965b2599adcaf7ecca3fbef060b0389826ce52e3e65c31e706034f9ad6e7f49568a8d96fce338eba7b25ba0c5c031332dfcbb2f00fd46b134b36496a6bfdb)
(pk 9 24 0x5e6b37dd7b65c689d7db039b23fa760c837d57165d26d93676dd75b8e7d4db7533cdc41843d7a4abbc8e647dc49d3cf499b2efdc498efdfdc0ff1e88cf23eb94847374824f703b1f0d834e7da800819acfc01fde0c83d90b61a1fe0dd3d4009f9fbe925c90faa7f0601096cc9e90337c6ff99a70d36b9c54c7528df7faae33ddce20200eae2e73a4a89d7ab9aa869b4ffbf21a1b52fa9adcf0be6e338daf2faa5647e8303fbed83f8339898066cf9adcf301ed83b81fecfaaa5178a867b75ca24fbfbc5e83750637979906ff940b00c4de66d71cdc7f3cf286d84ca1b1695fce14275feebac165a8bf6e2f08fc9b806be5ff997e360d9187e0ee91ce19063fe187e0ebb73ad9d26fb29377bc62d8cbe93fda58d60baf11d0da2835dc73eee0bb593cbe8934f1d2c6ac806ad7bc6b3fe54e927d47f20f1f71f313abf86430a59)))
(br 143
(pk 7 27 0x32cbe83c0ead0359e890ae7fb132fc963217bca5ce9f65dc57e73850be36f0ba92dd2f7a8cff49663bb162069f3b815d62ffdc0b2b9f94f97d8c7cc1670b20b722f950317ecf12fcc0b7f24dd9248c0aeb27f9f282335e51dca4e0a7cbeebfeee902e3e05d302c4814d67e5b0b3c71c056586859f2523f518cf0bb64d6166c5f74fc3)
(br 135
(pk 8 23 0x1305259981bfe38fc0081e5038fd92fcd10c128e3b387f54773fcba676182ca3f25e3ebe0072b6d04bb5d7ad9b1b1d5e9083f31f6c3573d3bc0b2860b3b62d21d3329e76eecc09b62b8eb148594b6d8bf78ffe89fffbc7e67792328f387ec2d257ccc4bb1055db2a430675c87e52ef6d0d4903560aeeb1f304dff9f556274c35e6030aee700a4a91b0ff2a0300f1cff0ce92b18fd6099d623bc3d76b70bd2cf7f16749ccdf3de542b3b28b6cd64bad0be546c8315717cf177fb922fe5439f)
(pk 9 23 0x1d403711fa7ca3830b14a32bfcda174fb1f4181aef7220c8e3f30b894ed8a4ff19fe600cebea5902d97ff0f7f33cdbe1dd4a33d2c2e8c60a01c98960b651dac7c2f59072100d9af877179b67bab597cd0479f4748496bb4b27bc66303c7d678bc2c8b8e601858ab8b3cc318c7c6b945c86f1fbb054cf0d7f724e905fcb0da3b0374947de779f27c77183cf622f858afb1f03784fe931193fe33f2d1da7e19a652fd8040d582864199e62e0b1c0a32ec89620cdffd450db6ce19e3828170d5e638ff57ab4fe540565818ab9ef356a0c17f798934031266982f367448ce622ac0a8a0fa8ce2971dd7448c418d950d03addb6d8b6d5068f8ff75c3ff86926ccc58c1418779aad3ff7bd7cd675927bc1762f1f821f994bf8e1ab2de663a5f91fc4bf362908bfe4b9341831ad9620feadd9b15f3fc3565b2e3df1c0352312c61a56b58a5657bd5a9296658ec41bdf622a5e5df8279bacdb75e217b953))))
(br 174
(br 135
(br 155
(pk 7 38 0x48470416cbb22af7ab68c472bca50e7a47375e7e51d885c7aaefb1304ca3867834b1090e9eecb8e0d1a18de7bac4121be42cb8c7ff3ffdb0fcebb19aa6f8dee95b9ee31589620e52b38cb89b30ffc89207c4e9099997c078e58dd9c5d703b1c9213ffc67e562171b00486adffde4f22e2558f844f797bca3b1832c5b6f2e2f08c46f6cd5cd965d8e172f)
(br 120
(pk 7 18 0xe0b89a1a2f2dd06f2142b76b5d8e3f5174b38cfe506e9397974779aec2467ea419ee3dca85173037bef35117eedb73babecabf3a92885f34a0c3b4040f4c0320c285d0d6387f6fb1925210b96af251133a59dac2986f84e97fe295f4b1482add0607b1)
(br 169
(pk 7 24 0x19f87e03ca01e8fcccbe17ec5f39b2b88c2a35a8fbaf0ad72fd68542b5bcf07ebe0325c737ed952c9db3ae7b02604fcb981b8275e5883fec350fc4cd8cdf0e8def2e246c7bf19ed90ebf6835bbbacdcb06c59437a2437b581b8bc8f54a3c73bbffc94346055724246be8c64a5f867afc3f37a0c6d7b635f00ab5c10d50df084ffc94e87e03d8ad41ea9f85a7)
(pk 9 27 0x71e3c7ff11ccead5dbce8aaebe7ec544aabb74d746667badd5a11f6ac18827212e6e519ea94eb7e2c9d55efc675a9065aa256e2e519ee51dfb8b5ff2d447b990643dff88e3986d762af374afb635cd138e1573fbfebd0d197a70bc0de6140533831309da7051bfcebbea031876af977b2f36384d7d8a336383a7295ef019ee2affca75b5e5f62abe0a39946ec56d125a74a213890dd88a70cf74cec7ee29099cce81cd35797efe88e66c65f6f8350317aec3724ad4764b2a3945d1d734ecbef0a4b9c92541a8992ce9d8b05fd9cf5afb5d4a5a71187478ee9c730300bcc37e415e9098570328e0dc5af8cc8e6b7ecea27d68f546f1797e496f76807d796a868164a476b737d9d3f67e9223d13aaddd3b16182a379a89ad95def1181c41d8b6765c75538e5471728d9d75e1fb30de1bfa4d9008197c5f24e95a96ea52ae4ab6bcdfbf0607d1bde5cd6bc2fe2d5e13fe379240fba23bde5f0ed17b9c55e61474bdc2203c0496f35f56afc01920ef0797e9c15b729e70b7fff16edf1b5e890cede4816879268c4cb76713c5c39075ae15f7effc2e4f03bdc7db6e140a274c4faa26f7bab9d4944e76e9df799bf076213bfdafa8e2be3bf3945f098f79dd255bfb5d8fde7cf))))
(br 123
(br 117
(pk 7 16 0x3d9dedcac9eee975208b20067793a65f2580ea1cb124eea7786199934733a5ee33c0779b3b0cf6358b80e7492cbe47e1d08cf02430a5085f2ba5c6cb599f919c039df2bc28d73baf75c2e03a7bc82417fd99a6a9)
(br 112
(pk 8 22 0x1ab3bfb2ee3be51780dcb2f8d1d2c6c74f0641a4f986725062bccc5cf368e52bde3b8a939dd4966d3606768ec1616bcae53cec17850f18b1ac772f8bc12f08e61cd2e9c47e0d078cd0f5c8515e6b08512a2090245c416741cd04e4f1ccce06a0f66caf0a0c17d3db94a7bf169702f1bdefeee513c682e3b8cd06031cb2dfb37d36244bc1e358379c35c973c15b2f08cf2f9e103f99d74b018e426ad8609c0235d69a50de1007aaf4eb6bd96bb651b5e5f3dc01031b1d3a95c7320ba44ead0d5cf1cadaf3dd06bb2f7b)
(br 77
(pk 8 22 0xbea90db824f77bc3618f3e0c486de840a0d20d4942af2859c4fa241825b40e6884286e5448c13be6733751adb44c41e5084a190a245e57acb8558def73d4454af20c4c07e613cf720db49ca40d747f21b5e4729d20f9c5aafa24d317338b5a241a900e48a85bc19f568aee6775ca5129d2f8e44c259b5a66720898d76e170697e37e0c2817838dfd8dd798f705e99be747a2391785c971d1e8f928c84a2f3efafc16e449653bab5765f258bc93e6e720ca595def057a27b9b4ce738d8a7c8a5b94b82e7172406af9be2fe78b5369ced8da750bc1828d626bb7b)
(pk 9 28 0x41824da7476629e69dc96e7268190d27cc41db125a3ec813b64a910506036cbdcd8b4d5f9480d06df2e4074bac65f86fdfb5b66dc4bd308306869d3a6f3784064b04b6cce5f6594a6d09a62bd6e6d6b4344a66b919f973b6406831c9ec03c7b1aa3045469d3b6e4a196a7b3cd9cee662604f7fc773cf2807bf65201912af1bdfb2d44a3175c274f86fab7e7bae482392e59bbedb2bb29258f753a3bf22099aed6e77e0cced675e4b568270da6692f90c034b0b04a1a7ba24ce2bc0652b9d76e95baf5572da1bd4ecc620d4e97203684568344cb9f09b647e0c01c1b58126ff91ac6750a0cd60734a101ab525766b15f30ca8f9acee673be6d20dbe5787713b06260244fa38cf340d1472944d59a1de0c36b746dc86fa85d24ba349dca87aff8df6080d1b4bee7b7cf7db3ccbe522ca6b2d1b76967bea3350b6ca4a3066f591f1983451ca212e7856dc14b76717))))
(br 117
(pk 7 21 0x747a33bad6ccde9b24094dd1a398c5ef1980b2ce9ad00eff87756f844b95a775f0a8c49e7b9981d0d1297bd856fc2933b9ed905ed80ddd0b9b6f77ecaf09bca8c287b25d0f6584ed675a66757fa47b2f0ee2e5ff0125bc24903ca3305710492d2113e8c7bd173d34e44f055092c460379c3)
(br 81
(pk 7 28 0x732b64b280c0209477a186fdb634e8e50d63826a27bbdf73a24d28692fe5b64b17baf65e949495d18d9d6c64b806a6e39a4b29bdd74344a55c96d8d7fd0d74fec3925e1aee1bc0d1a46ba55773c725e63ba899d376752cad6fcbb17a4a844b270bb65d7aaecc2f9a23a8c7aa7b)
(br 155
(pk 5 21 0x6963b630637744ee949797ec0ab5d95aebb663188cf1ea8de4b8b2d3)
(br 91
(pk 7 20 0x5f38cd582f0b82fb5d725b4cd2271ea8de352d76489670a09354da4de269165427ba424689d3dd7b1d44a2d8d347251e213f55a8591cc06a7009cfea9d09de3064d65056585ebe8300fbf)
(br 112
(pk 6 28 0xe797f2c97328bdcea72f80c6f6c8042a69aa8f895cf0f70a0d0078149d0d4432a4853975e0ccdfa9bee24b11dfb1c2669)
(br 98
(pk 7 22 0x4341ecaeca49d0aa2d33492e8d1ea8b2a127685213dd0d49059b4df430280206b9bba05e705897a736e515e8eff6051c9b60c0583e200aed1bb655c6f1c979b6329ca189dfb06a975d8de41aae9d3f0292e5e41b7cdb6d5a8362ae71739c922520c2b9d3a869245c4eb4baf658156a261e742e29d2c90d39de67500f0350d4e8bdb744f36586f46a5c0617513d5bf)
(pk 9 31 0x196144d41b6fa89b3b56302e1b8b6d877fd9ca48942e0a25978aaf945498f571eaec99428966ed46b6326e2489d968d1c89e995a961be19e1254341fafe3948068692e763a34a40e48595bd6393daf0b9ee0ee553b7147c01e197c68b4dd755cdeb652973c2e073dd8e4f23f07420bf2728de4dd0d4686f3937dc4dae2d120d248b26f95ef7dcf74904725692d257dcecbfd82609d141f94e8afbb49bc4b375db63007bed55c9e7b9d40d7151f228ecb87e59039e6e2721738b54e2a4e2da17677035ce908de7ec747c5dcedcf6c8942e5c26f9cff2a2a8eb9c187e0f093bae10f5a3c40ed9434a3e4da170358e790bfec4d6a1f92e8305e3596692f07bb2e54efae6e7369bee21c9786f25aed55d51dd78bcdf36d10bad76c179a1b68fbdc06de68fbdeb9b9ef7cef0641b7cdb068f383f2e2276e4676d8e46bd9b895c684e38ebb15783e739d1a2513b9ebb66ecb65d340d2f36850caf73f39d1b06130fd9d72197ba157301b2dcf5dbc22f37dcfb605f241cd513d5bf)))))))))
(br 189
(br 135
(pk 9 31 0x58d12796ca66d707f65239c5aa496ca6ff91df5f3ba971954fce7bb826fd685af39187f94d7fc67ba55ae09df2fd1e3ee7bde2d9fa4944dab10ae7f825c47e5af3ddcf2fa4bde23bb3c853c818465f259e57e9712cffcc25d491f448a3921bfa714fb5f3663b1288b88e5db373c3acb8f558e14f384b212fb9ec084be647c3b460491f0a1034e7e17ddf775b5568dfe7f2182207c96f8b1ed2e7dd301ee2d24dfb7162661eaf9518fc15dd71647cf0aec14b840ee2c2d5a63eb9f3816df6d69cb5eb3d7fd27f612fdd79ca63ee71ddc5a4bf6070651b9c0b4b153fb799aa538a9856ecde17f11b1f5680c83f9cdf7bc40a5cf73025b7bde179f052689e6a6e7ffe1b21a837bcb163f3ab4be29f9cda393ddb2e7904477bcbe61774ce156e0314bc86fb102d3f981c0bc40a7e1694b9c5215fcfff097f392739fe42588be14c7f2e2031b0fcf3ceb5029e71dce2fb9ef09047e5a5b91cda316c08158e166175cb189484b57103a0d46ef6c63a8e9d626d11db57dabfef3398bb98f464de9dcf7956ac4ffc5c5a33da95a7e6d2d506bb7b)
(br 123
(br 167
(pk 9 30 0x3528d9d9a9b86ab6bcc2b76d54467426d35b6c77cb9fbdb5bb3ae05dbab942ce97d98c60b03079b6bb2a137bb41e15d77511577460a069c2a36188ad9e1536bc1b92273632e71f6599b372fa480952a84d69359e6625a9a49398fa912668d853daa4c96275c905573dd6e6b170d10c1a32fc1893675965f9b811723162e1c096c144733712d1fbe2a52fbcd8ca737b37dbde83c54813be52bf889a2612883815ee7854c4741edf9841284a7b659f065f6572dc6d96298cf2724f03e6f78ed14a1b6d94f067b89d251a2bc59384a729f6eedbe31f09be3eaf594772cdf611fc7f62c53270514a2bd796fe3ff915f328d5e3dfc7c81cae0d6ed0f74973ef4766fe53c8254666e2ca5ff934299d79ca1e62543dd7be33a5737cf353ad998e9db06797fea350b6abf7164b5b91f06906b3c6c0a29f3b629358160db45afdd2dc1fce0257897b)
(br 151
(pk 7 23 0x9235b3ec9c27f25f29c1a8e675c9fccc24183b8b0180e53bffec83da8a327f23bf4e4eb0526878daf0ed716c7c9bbdfd224306615b80dd75a8ebc18afb2336d42ba8b31bca78ce6127ae4834b526ca0de76c7993b6c284b42138c7c9e0d1d82ba55aa101bdf94a77b17fff)
(br 155
(pk 4 9 0xd8e68ba95e9cbe255da4c6f)
(br 181
(pk 1 0 0xa7)
(br 215
(pk 7 23 0x659ccd14be415994ea439830e6b5b6274986c92a7f311f3b8ceb163783ba9d26b5657ec9ff18ba439e70d89d4606b5869cb2e56ab726df8a42ab47329e8ca3bb7371077296491dd26a30d81b1d806a75da6d35883d237a4d5a05c192def5ff4760bed9e6544e1b77c3b9369cf34b74997ef5ff4761ced9e64efdab436bea1)
(pk 9 31 0x2bfcd346c7e666fdab481499ad575a99798c66df05ca9976e2d42d94291bcd6ab8bf392c0d49803cd7456e0a0bed8b5b989b957be65ed5c582f5a2751bff50aaf4ee927fc5a96bc3f76be7483e7acf28fbd94daa91abce6d50e5aff8472d49661db499122d72c9c54419b406e75aa8c9665dc8aa4b31b295ef697273ad6dc40f49dc3626adc762d4a726e5afdb524d1ab5ff996154266722729413cc49c1ad5b6cabfee95ca855731121cb6c67329d42379b56e39efd876e5ec6b3d0790205d6afdc9b28eead79ce7e914950dbf8b536d73e6e70d8b5838d16a42635ff29cb0d897255a426339926d8f6c4dc9c9233c77fda857c32c5e6afd6e0bc18770a798777ecd396a112d0237eb43b93a0fa71acaa499794da833fde3bad4af651eb73c6d792c4e1630ee9ff26c7609c83a70ed508e64d96ab9b5fc2d4ee934936b9ecaa125905df28477cc61b081f06390e6686ee42d64fa47302fe126e690dbf64b5f25))))))
(br 137
(pk 6 25 0x17e96365bf65f9caed7fc9b0d2eeff12ecc6bfe3b8cf7ed767fc203c60790db9897672ff6c7b12f34cfb197eda5fa680788e1ff7e0d1f56fcc5b502f949a84d653)
(br 117
(pk 7 36 0xa65ccdf06366e0775c7eff3370ba1a0b75c0f8e0b4ee941e758bec71b19e6305dac55ef2ee623781539b3582036cbcb2e0a37bdea63b93dedb62fb2fcc533f745b519ee0894e57e32d4f298f24db9317dfd1a33996a615ca23028d8ff4e6632537c4f75a69ed2e0bb2d1a3915499fdc165ad0976d85e7)
(br 121
(pk 4 9 0x20cbf449f677c9686905071a39)
(br 139
(pk 8 31 0x135fef326e29e68e6f35ff5daf926d649dc8c7f2cc0e795b2693aaeb73c9ac5c30882d666a917f29e60c836d54526173395e2a5b795dadd8e66aba793572e23941ed9ba6d269eef08f7cb1ce669789291ee41037c99cf6bc01e57905b8451df544e47c949e13a7d81ca306e79b49a03834813dd07b520c9f62e046a5496739097f292394d676a4247cfc434d6ca2be55a44a7d81c3f831cd76faa4120ce6ae639e60c7e6d0581d1239e2b73c89627a2896584b8eda8da3f3583472b709f8ad8ab85e9d44f712cff418e7cc390305cfd24c7e70aa8b9edcdacb1bd77b65da6552bb1bd969a16fc25d9b89dfb20cabd1175b82fb6418fcdf5bad82ed5208e4c74489473c416fcc4c753)
(pk 8 25 0xf62997d857ef3b34e524ba345f7756bbf6bbbc85ca661ca12e25e3581390bb2bca1e538370441e5bb13ccee75da4b81ae22d9a20d7c8e44b29df4d290ba492ee75de38befecbafc6f290d477491c9fe39b9f644727aec9741b687b65bfc62394902c5c36cae725d1bb605b2bcda0be7655af26e77cbe9afd8e6fd9b8735330c34284d71f2076d5ed9506bf7380b34e47fc84398d996a5245f4ba342e9366224d516b6d8f7e6111db502c34629311a42a283369eca7726b)))))))
(br 135
(br 169
(pk 8 25 0x31c25edd7c5f17fd5a4a97ff8977f43cf3244bae112f896a47c3ffb4155a9fd24df43c7aae293018958eb601dc7ffd904be47f0625e1a24306d349270a5c36610394e4b8e49307ffcd91295e77cce037953b13ff16b623f5694c6287b82175af32ec779db3280c296ec7dbe87ab4fe75482e7984ef8ef6269afdffaf81c9d55dc12fc8cbfc71f976ac649256bc610b464631dd5a39a8caf13)
(br 120
(pk 6 16 0x31cbe2614a49690857435264e101c912c9729a1a933131c76897ca2f826ff568c49725ad411e0cd313b119ca55758814c497f249bb)
(pk 9 29 0x3a8b5ca70457e9a4dc4a63d652ffcb5c70ff4f16314e9ebfed8bf22d76332a58c58b533cc777c0ac7ccea0c57c9bf1fe2c6ee128fc2e25b796c6bba5c0c12bddd785e506e792c5728cf29a4cdf6263ea76c63b8cf20c4bc932f85c1181e49d8c83cc6f2e79bc0665c70993a537bc364b49c48c4151e249f9d3f94ce081e513dfed92c547811beb620d4689bf30c847bffe484b67b4af3394a3f15fffe9906143641898a98f257c83339b17a63162fad87f97f1f3dc733099d04c7cfe626d70265c71efef0ff2f82c1b02f7a7a4caf0d8ed1fea7498785b65c7e135baf96a0ae7ad24aff9bf29be36bd98db24ea1acdcb12512e771570406531e183275407bff6c66052d6e92035f20cbe0325bcad4794ba945b28de4f2b5caff18f96eb706ffc76897107e13fb6581299bdc47ee0bff150ed6632946203fb4d91f89946ef5fbc5aa4c98ebe1711fa4b9c275a878eb27f81d6e57baf434f687696aad71604b62dc7a228d7ffc2d8cd8cb762c731f0aab95e673c398c58afff84825799ccb67df85b2777fca55f495cbfec094a398b4c27b81d6a41e63717058e5799d2c3693bb)))
(br 123
(br 169
(pk 8 23 0x33e4c498cf7f2d7bdf4195f724b2fcee2245d6a1725aa2cdc4d1217127e5482a853a6528507266209f2ca793f08a4653bae60db6a10553027534b501ebfead0da9c542ecb49af82503454a633cb4a490c1b6c149db70efa74775bb9e9331f5f033ae8916ab9835b82972262d56ed625a7542472dc66f4ef0c994c7277c378996bd7ffff22506068a734157e77c2eebb296bc90384c9da31a6095e497de15dacb5ae4b2c91326cdcf741ebfe33d77276fca13c318cefb287693afe75f1f2872c65f09708ab7cffd3584bf784f744a1a6b5dd34157fcbf2bb18fe3f9be48b9f09849c13df9dcdb3ff37e9c37c915eb7273fa58a750a596fb508595cdadff0db6c557c6d7ff4d7851247224d60bbdcaf29904967f7feb7038293b4697)
(br 120
(pk 7 24 0x134c082724a57be33d9d5ae394d5a9ee0a09b0a5a1ecb0ba4cbeeb87fc7230fbe0d54c16e5420382988b8534136b309b2a67b8c20e1718a84a5e40c672683bcd9e01d2e5aae60c924b9519c15ef92ca65cec8142f42055290a88eb720f6e60572f09ee09054197c55277614afe698ce97a37e79e7)
(br 197
(pk 9 26 0x1a65fa4e4996cc6920cd6a7348de33492c97c5ccb16a9bc98d75bb19b18892c8bb4d5b0f014bfd6ff8b5164be352dd465f3b8a3eb7606a33c41b31bed1ac933358359bd462bf4b24a4c06cdde16c61a8ef421e19ddfa9caf6c59720c0f9a7bb585ceaceb718b3c2b6497becfa328c6b4d294f72f8b2daec7e42fb32d9355e14b716d069e304cdb169b42152cf63e5f692b8ee33d25270636784bf304b6f2832d0496721892425a44d5c47d7f6e23e14f69b516b3946bf5b0def0f92fe8573dd1a77e30a481e696db55b89ddfb6b422fc193572cc7e126f9103fba96971cf2dd3c4d7e6d7c81c075cd113ccf28d39fcbb2be8c66ad498915ea34b8f225d1131cd12070bafcf719e4bb5bdf1fd9d2956e0abb44af96789718bbf04d6c36ee80e853a092d77fdd7295776c633c776d52ca75f19e6e615127a5de412676d5066cb7c5f7b45f12fb1c99a7f018d76e25cde4951ab1652bc27f5ba4c62c9ba9e1e3081abaa5bc237a1a252fb375eae24c192e4d66ab80d6a16b250f41c484a6730beab3744a8eb4251d74860d58b18b19e77d9d1fd7caf33f555d5acdcc22a03a112e835c8553)
(br 190
(pk 8 23 0x197e0a1aa1e9a4b7853720def965af1bc37926fe17d3a96cb9219e586b7fc4b499277e37c68fdaf63e962fec5a8c55ce87affa4c62d6780ceea792b8f58775a8c459182172d7aeeb3d26e71526ebfe316031264dfdaceeaffa4d6780c935ff7f532499d2e60ca4b7ffcbffe4de11f837ff7e14cdea513bee94d4eb5e28dce6f792bd2572f8517f065ff67962fa48a6a59a2fa0d46f09dd2e4929906fea575dc7718b4692dcf39f963faf8173715eb5780c56842fe4affc95d1252828aa1e3797de1bb)
(br 113
(pk 8 27 0x14a17fa8cbb92db64b55aed3299960e9b8ee335273df8ae6e2fe75a3b63784538f85cd6102beccc7d4d7e5a8b29377567bed73ccb03156f82fa972d270f0ea679687949039b94c559d21edf5c23331f334b5dd467f35899384bbd832437cb987b9e5aa332f3a1dacc63c396cea93594c6b77525709c9204556bc1d5be7749a48b236bc3b4b3caa5cbf7606a5f37c2696676cf6631514e1e174997792f68fe75a2616d4a50941cce84ffdd41dafe494b1b)
(pk 8 21 0x5f3aa4ad5ce259a546e7ad39e7f258352cc6926ec92bb259280c725774e28d7c2e1dab958396224e46f302df43d5a65fbcef96f679d7bab92368c5a8bb9cee5fa4aede159eb73c3dd37c5f6646853aadddd35d08d772e74b86797cefaff92e06fb5f568de87f53c2b544972a44b2252fd705531d4d237efd7c65dca4eb4df4b09ab56ba4ccd6a49b58ad5a9bc2cae40c8d0c58de6f80c67b4cb30f0ff5a66ef9974e604a7cb56a35a65bdc80dce37a1e770bf3b408ad12b6319e8949adc17add8bfebd4e35b31ef26bb739dd6f88e5f8559e97199acd2878d3e55a77635723a3dc9ee89785ce25d92373b68ca316ab9291cd2d4c5b839a407a74850794fcf3c2df59e73d2c5f533584b5ae712f7603029c84e8537))))))
(br 117
(pk 7 23 0xd32556b657743cc70350f6c85e182e3afc701f2abcb5e37affadddd410b8cf3dc0eeb9ad4237add9b893371d9c4b24e3ed994dbeac098935ed12e1425c2a8d7fc067f86055b1df21a5c9bf95305f174bb2dcf8d2dc67f040a59)
(br 105
(pk 9 33 0x25ceab02d96631fc92ff9655a73d0c66970d49c6662b9054e972310c6ebca18d32dd91b1225e0cbbdb124fc3f83038ff130fc76a4cd913a6e3928f13a8fe24132ecff1f288fd6d1a3cb585c72bbb2e833ff6c4bb6b0c156a23428976692ba42c0affaed725d8962526690ba8a1d18caa31a05e376d98db227539ea8efb28fc1b77505e40eb913aca8d2a3ca5f9c8da2da85cbb5b20da4c75db9cff27fc4c25c2ed99496f0b6e9c75a23f0b8e4822701f9e278ed0fd5e6dfbe86139ee77d720709cec799de51acf7da8267927233bbce1fae71f21a90b4069d8509cd6b625ab4dd02637857689469fe4fb25c72cb9047edb05835a9964e9aadaba8244e072bc6790d2ec725a0cd6a2690bd18dae3eca2d72db6866d4149c5ac914c9b4ccdd0746179a6502edb640b066b6d44ec7513d53b8eaa6eefb796746f128aae59b94b2ead0f765e0def150d42aee3596d913958ca2fe9d1f87585a33284d46961be241aa84596625c2c93ec62ef940ca17179690b41aa5e69a7e132f6c2d0ffef1caeed918bdb6532919991aa47bf812d8d3e436c7833c93d07b502e4e1b6dcd32a8a74735a98e524bc35f)
(pk 7 30 0x259acb02f239a4aee0a4d952437342e2a2998fbfdfc13db24d6d6aab8fceb5ba8c69255687fb2d4cb50a43c7fad3120c4b5aa92684e9d056ddd8145a3981d25e1118fc96d34994c336d4653b9)))))))))),
(br 153
(br 135
(br 115
(pk 9 27 0x3f65f952e9f14d6af51e063bb2ec744b8e7fd8d9683b21fa67ed943ac73294eeab63019fd12eeb6ac131fbb177f457920fd27ef98ee5bc98fb777b84f5bdfad9dd5b83b209841a1f95ec75b8427d7b9844a7d64747714c989edd4783ba32dcc912d3190843acb8b416133fafcf79ff517f97c8246e8f75b8b460bac1e239466d39c24e759e9e7b842031ba7f0e3ba8fbdf2ed0f25cff31ee644f51bda3a8e8a7a317a90ce5c9325d7692fe2d79f910ffa92f2676fd5ae7aee7e0c7d75449fcd3f63a45ebb9a9ba48e50f0e977fb5eab59bbaf4651a5c31e2d4b4c4b9fedd8ecbba802cc8f2d2d9fb6d193dde59c03339aa411474347236e5c1bcdf17aec5a129f7988f063c8499c1d9041d2d41b2ea4526d3f20c644952ce338d5963cc719d4bdc069fe68dabd4fa58c2d2a8ec8323a1a73d953cf7ce44f677992c686b4de6ca038f38b756dc3fb6fddb)
(pk 9 38 0x8952ca27ed81a15fa6ec028f694973fda6172af949e090d8b4f730bf6bf1790548f5addb563ebba4c0e2a1979ea42f5bbed6b99d8faef46d90f2a4da9363f7699d6e2aa32bf1e4b3a7b31cbb520e82f76a9d7e4fb2b236a076cb1dfb8916e98531254bb60cbfbb92fb345fbcd1e1d49857522f3d84abfa365d9d5b17e6703a8d482bdd93700b2ed93d81a9a933f177130f1f6251ece804ff179aa1d6d4730d0bf358da8e249b8fd79f4f7d4148f64c3519ece9fe87b28a5b725d5f4f78f5a49f5c7d0aa0ff6b5df6aae15e4a4cd6da805adc92b26b18a4257e50093e1fdfdd9b46553b2ea1fa6e491b6742ec73db319874c9f483db084af6574a4c54ccea57a2455956c2ed320cfd973f7d73af0d4d1765526cbb6de4dacabba9d255af6a30fedc41c7b4c2baff9fcdaf23f4d7d36a5b00fc8fe935da7d9ca575ce9cfada51bec39f60e48fb46337fa7e5bad3e944da55e3d06e9168fedd2aff49f276d4806d353b2e019f9d20249d29b767b6a935f99adcf65b1b13))
(br 115
(br 155
(pk 8 29 0x14fd4036d43c9baaad3e4fc6af44727c1324378add5b3d0f31cbc0ef6cb743fd126ad9c5cd588e87b708b3d2e2b86fad198b66d09848cf0aefadb338bc607dd9d7ac54b615d7215ee9ef3abb19916c156d030ed370a761b5d82bd9ebec5cb3150930bae2d1caf5a6303d951a00d5b68bd5a1fb4f6edca75f6fa9f05424c9c59b59d3b0ae6210e4bdbdcc773319fac8b7439b53bee87ff594d29ee4eb06bb169e8b9ba5ef4b186a3789d678cf56b8b7d25d5a1ecb8bc1393771d5a30eec98eeac67b3abd469ee921709ab465974f83387569f1ddb1ab46426ea8576dffe5d8ca8cd64474ff9)
(br 163
(pk 8 24 0x7490f276eeaafc6728eafbd97e73f94a671d51b1b5d24e73afcfa36dc2657b9f437725ea7c573a5952632d8d6b9aa5bf317fce126551f91737699cfe33cf79392e3b9ee325b792d1e64ba4c67a4fcb056ef34b8761c7e25c4256bb1e70f5a79a1dfc7fc09d4ff0782ef6ae4cc6163cdfd7ebb657477e40bf9f3c77013d49e87492fb21d998fdfbc821271b3cb9d3e3b991d51ffeb2f2db0609d98dafab94edcf1dc6dbfee9f549d7af58c9fc36f35d8245a3f2a79b9cbece7d8de4777bcb740aecb5cf2ac775ebf9e57783c2ada369939c2c4b9f82a151c2f352d8d7acbb3abb7fe2719bfdb)
(br 167
(pk 9 32 0x2fc57a58cfcb66529c18dd511d67b82fa6e83b59ec7cbb627ba7750236ddf9cfa169d9f5b8477169dd3f3f6361db6e774bbfdb913fdd0da24b6f79ee3fd329cb787673deb5d777f0b7668fca5b338b47fe613db4c88eff6c7c4a1d2e7fc2e5dd487684ffbf5906332f9ac13747747d18cbf5b18b42abb8f51ffb582b5dff96c570497e670dbcfc847f9c0b0dfd36aee19f579afd259d870ebf5b77d5194afcbfcdfdf328669fc8e9ea3243fe9f836bb404bf37c36b3d0eb5d9467f7062e4b9bf667f0fd48cf1f3aad9d43197ec71af930d4ea3a19dfd187ebfcdc9f51949ed0d96f9ca3ca1719c1cd09f7e24dc0f313dd94529e8f376dc6bd720b2dd7eb905968c96e53c38b4d65ef085efa3b5cbba73bfb69e6a705b9de5847f7162394b38090761f9d2632673f0ce095fb685cf71688ef320a0f2d7529a27d9ee2a8ec64c27ea5db)
(pk 8 30 0x368db9492feda3979b9d721637daebb31b632eccf63995ba47ffe47d9e653d26e271893cccb3c35eae909eda3f2e643b6c194827b65c9b59c6d6d8f5b1a3d720d36d07e65b94fff261260d7f5caec9b8c506eae965f22e5985d064f0d50d2949172bbeacf3483a30da7d66dc6a3f3374fd36c1aa80f1dc3b92bffb7280fcc649f4b1c83660d4cf20e8de7f603b20f4fccb6755460b2789f4e0931f3f3cd25a61751b3813fb2bc83ad26808ce2d3dcfe2b85b7bd4efd970ab1b9e3d63bf74545ac09fd7215caf338fcc2da39cfe18a6e2393c5a7b84e0dd40d3396c73c1f1616df8ffe66163bdfe44fffcf223afcf2fac84ccb84bf827684d7e256559ec7c7217e72f5ceb5cb45384dd8fe1d7756e3b4ee951fdefbdfe66c6c77757e7e0bcddb3289))))
(br 101
(pk 7 28 0xa23abf28cf0d1bab1a3d1a874e49f6d365c655169dfbfccbf9538894b9f9ffab7f63fef413561cf534c97418bfd14f2494d33b9b72627dfec7eec8d13e97205cf0ae33c36560c725127db7a0d975c8deea9347aec265b667d6668bc06c7)
(br 155
(pk 9 36 0x19c4f661d0d45a29d99ad258f45cf16b99b98980c5416bdc7ea51d28c5772794e2ae0b6a0c8328e927bbdf0e9acfc9a0e252ec9744a350f3dcda830e4afafd06d6384247d0fd46d670eb2e1b419fa49ac4ad93dc24fbb527c65765eabadcfa09be9aaacdd5dc01ef7e8c6d52668570dae4d62765d6e49d97d1732bef5ceb8cd8ef78de2a8916ae4e08b9512a65770d99be94bb870acec774489af4f73de66da071be2b572af97ea069ac105b52bd5bf60743e9d0e37af51a3d6bb11d3b1392e15dd70eb39b573d770ae6a86c167bae5d725c3a27359b5064a92b717a8d6c1d067dfd7c9d769bea358e1ddb0b7267bb6a2d1bc4ebd25c3a3a9d44c3a538bdbc67d73fc7e37f632df94063d29f82f26474c6bc3f43d46b6a37b3a275e92efb0e1b0aa9d576cb4c81168fc7af793ff4b667796d4d8c6e4ffe3387ff4fd4d541b6cff018fc7ad25d7329da257610bf6b9a8c13b7178744e8dad)
(pk 8 28 0x127ff0dadefaaf7de6eac7d06f2db0d4aceadb568b4b78e7ff2de3a879fff7dad72df6ab93ac48ff1d78e8bb2f466d05cac56f70d825b569ba9b512b941b31ffd70adfec7dfb44b630d436e779a0c973f074c9e5466b33252d9b63cf75fd7ead05fa86fcba8dd241337feb72d8fc4e341ae38c72b0b86aa31d9a31d0edb419b5e5e6ebcff37f3a56b717bae89a701907ef4d69a35e4357da3f8bf524f6dfb007bdf6742b90f675e5b68d7d3e8d46dd765c13a33ab9ee9705b64d337f6759743dd7419917adc4e04e3512873fd7fdb6a37ed1e4b8bc8dfb7e05dce5b330afef199506325cff519b636b3c4e44fbeb7925b97e825b791f89eb427337d1dd28f70d8cfbb)))))
(br 167
(br 115
(br 135
(pk 8 27 0x9f3dcb753bcd60e55f96e66b05d494fb3405cd5cd7eea7b96d9cb70113c895b5dc217386ccebf579d71c4f33825cea76d1b53474892d32f9102479fe2f4d63ba8f5f6ec0217f39ceb76d2efccb7ca4d3236bbac3b6519996cb3db5608a9fd8f146d86799e7122d0ebde43dd912bfa721d026dbef38c9f5994ee701276e7796d831893d67e55dc2b9974dce1091eaf21f0d363a3290e985245a750dc521ff6330918431bb3fd775ae0b66ee729db36cc2ce7d86754199146615334ca674051400c5925af006edfb3acd33df90e43e543457d6d3f)
(br 117
(pk 8 28 0x5318db9d54309f6e826e95e250e1048e467ea7b96d6b9d715ec251b742e5cdee390f48a1e53543fd4858a173bdef3fa8d12ec653984c7fcc3d529384e4878b9aa6e8319e71a4e125112da4c61e775bb8a6b05d4cfe42decf2044a221c2b046f659e96c54659d3ddef798bcb4bbbea1a9c653b2d8e66a888de9f05e8decbb8fb461d11cd1c166e9be6b2e70e9560b1d73fddca15a1decbed9d009374350f6c618c35e7b6e12ee5bf313c47093632dfeedc7b2d33b32dd9436cb3375295ef798f199f7296befc7f1ffccad6b8c8bc6bd1e9f295ef150e10485c7ba91c9977e3df37650625bce19d869c17b6658bcfa1747bcd1c5)
(br 105
(pk 9 25 0x4696aed77953b1d7ce15e03ce71dacb2bd2665c539cfd98fcc678ce2dfd8276beb27f94889fd99c733fa9da67ffd19e9b85a67058947e33c026bcda448cc777f598da04ed1cccc021133fec4cf875f99cf9598c3f2ae2c00cfeda6a28d8cfd954e758968c305dd654bd677d2724b7b3cfe22fdcb7ef3a79aedce93456518277c89a30af2d2a33b90fdee0b36b47118d8f937656df9804a3ee8f5733ba5415f3e939ccf39ff6df1260d46eec2d2a5d9f93b0c632b049b9e6e919ca32f4f0467958d73519373fc7f9bc55c5b6d1634da0f64dc151b7c7f8f4da1addc7ec8ba71c37a258143a9cdf1b5e8c6bb9fecdd3418e7c469e8089f8a46eda0cbb9a6d3cf2d0e1fe53ba02fde74ee31fbb7ec1ab7d959b8d1d9aeeb7368063c7f90e639055919498dd27d015189598face75488a58c253b98f9b98f76840cd450d888df83089f96fd23f8972dd84ac75d99c98bb6dcb2f)
(br 112
(pk 6 20 0x17775d25715639772967c55c6131bb94cff2f13e357621e5e7737085653c576511430bfc9e67634d773ed394f3ed923995aede5950fcfe9ba8f)
(br 175
(pk 4 10 0x38394f3db4d0a918f16fca2a9d8ee7)
(br 99
(pk 9 25 0x32d8573333ce9c023ddacb0287bf63339a28c5981bb65716798a518b65ee86d1287805ef1cd15fb2381c8df7524814d5dcff6579b2c6095edb058c5f3967aee75b9dbe26e7594a3aee65cf2cf8f7caf33985d55d8ebb96d14a18bf37f198c22399bef9edd765bbfc812dd9576cb15e3b5dd604e79f3f977f7db41cdbd5c53a7b38eb223df3fb690447453305dc84fbbf986db721a9e2d55c238e8a391f33bdf3f1d649b98d831bbbccff33aef6c41c3db60b1b024090ef627f9f290fef53b2ca521d81bb10f73b35dcd1ffccbba99fe7a5e798f4f61eb9f2aecb755cbbadded7622ca9a5e5418b297de6d1ebf66b23ba4adc7bfeb2c26f9c5e511c3616be4b2c3b47aca2f50f389bf597f1d52a00c95c651b4f53e6fb2c5e2a87eea6ba8e652f49c14917aee50ce17f977f332ddab3ba1697f9)
(pk 8 30 0x748896e31fb749937e93ad7721e2e65f5c87e508eda419145106ff37a8df5206dffc9a60bc1bcdfca6bb824ebc477b3aeda53a1c37dcd84e92a2978b2ef9c77dc98b93720cb947c3b14d066133e9f520ce4b7fda481b4385d3fd684a1db328bbf54df1c5dc196f94c7537ecce6aaaedb493dd3c2a023ac1f93ca91fd946761739d63175c030d1727f679aac47a49ee57bae7fb3a2bcb0d3aeb77b1c90f060eb5336bd8e2e223ba69796e11e0c2cf9aad6ee73fb4caf4493e9a8f15e9a248e11dee0245a9a9f0e9eeac47832e62906da499cf534da39d4b69e4d1f93d6f0d1ed06a163a29781be6ad7076893dc3ad327f518b394b3)))))))
(br 121
(br 103
(pk 7 18 0xc7dff9b50f7ff2a5ff931fe2a19d4d2a7c646e0c12afff541f987f4681dffa6e8a86730fcfb079b9e62afa7706c49caa70d86a7add074bd8e26f4bff835b9eea22a677fff4eacc67b5075ffc93a8b64a1b0ae758349990ce98cdfe8d4662e057834fc6dbcb7b4ada34a9)
(pk 9 41 0x1b541e940775ffcda52a572b2a7659047ec718835c19bda467b8252acf438d2d6bb0ba4ab451d794e7f7a1e33b7d9d1efdbcf906ff0eaa426a81d9706fe419470ae32c1caf3088e7bf6ece9fe5e0d97dbdc3d1acce37b6419cd0cf7ca5675ef653fcdf53a1cb7e74d2bc73038bcc3e61d6827b906fe239840e770b4f75233834a7a21d4d25bf3ace8734069cc67c714718a376a2a63b30f7b775c72db4966e17e7439a183b4d97ff88319ef0948abaf639fea200f5da485db5569a73982069ffb34f199259db6b7d28eb6d3a9d4add73485eb29b763855ee92398c729db6734a654fbce8e7390d8a9ac9b682f7c0ec0a68e601e2088e4f1695e1d650ae1566eb8e7128a867ff4499eb2c79c6dbc3ade7067f1eadee0a48045e5bed89bc3b1c352bc57a1c0ef3fa670ff07b55605f82e9757876307a7d83453dca5d63273067dab4dd7a4be81c7a06bf9be328b345bc69fffd75e5632250d4a9e6322f749f9f4b6c703a24d686db6d5145464ce523d6d53))
(br 113
(br 116
(pk 8 29 0x28c3a72537be8600ffa1ef911bbf6d94e874ed9c3322cb29a4a8cac3a4f93289cc088ddf848cc4fa205b3874a8edc25b11520482cf656865375c5fe4c219a796d0caf47a257e399494c44f69841c223bb2d24f6fb8e63aa0e64326b518bc537f063eb316a0c87f55da1a24d2a1a3949bf199975c13c77ed19494c89348ca1fdf373e9cca4456b9acb61ec915ed26166a3000f69faacfb7689433cd4d15efbae28ca7f43a92bb35ad77be612da18bda549a253c231e33359eceb9dad2a8c5e1228da7ee2917ed839a8d3e8f79a880412ebc01ece86bdf48439911695e5b19e4da5bf047a990a6fd67a1d462f2b8341147f75da1e935f8ca194dd4c41ca4a8d5b3a89048c94a1a74f5c7)
(br 179
(pk 7 28 0x14e9df737d250f675678f0b4f99c59dcf3ffc7ad46b7853a73a5ef604771bcfecea4f9ddc7da69a7604efacf1dc06aad4dfb6f94f7686ca8798b449ffa8c8944a6fc7d3d1ddf71823d65787676332b119f3aad844af9c571e1ce2875b79a50fcd25154edabc2075f8a7f31ea48e6315bc3a6f2fcee2514efeadb617e7a45f6ffee751c9914c9f4bcb3d24d3a5)
(br 188
(pk 8 34 0x1bd7644624f434df7fe5df505a24d287b1d0cbb2e59ad9d2b7c997eb7cb18ead2ac3980ebfb7c917eb7896e5d5121d27bff2da93eadebf44ed487b65bccfe4f379090226fe927825ff8752c6db1dcae7c3edb79a57e52354ad1f33aa530baff457fb3e928476a93a32de47e0cbf7d448b9fb0de79c9d19fe87b3a0e657463785e48d3d27deadb44a9855266fa7ccc2eebb630086c7fe44ee64257d00bc29305a0c2ec7037d2ccbc3a91e9492b278631fc0e92378ee6fa2454bbd1afcbb3d3a67d0f2ecbdf50c67ee0af2d951dede5dab63a7c1cca53599e8d0eb996f565bd4fe9be0db6a7a15e67ffd8e9f27a4c73327d115dd445456a689498e6578cdc864a66229ed863060b9adf51267f202577666f8eecea1e2a36a54c9d3ff9d33ec7fa85ff77b)
(br 176
(pk 0 0 0x0)
(br 215
(pk 8 28 0x14ae92d79242794a6a956579bee076debbab1cc87e97ea3c0ae9d47dad19065e33179e84ddc5b28a3b4c62754d63a69117beaf298f4a958b4b6838ec547da849a72617f90bf6c537e0559f4f53a525b18eef35f9ecc93e33a4ab17889a5399e7d73ee3a5df5192fdd73a379e7950f3ccce4ca3331e805b6092bd3e52a1d7e83ca8810b0e4cda549888f5d4679c43f52b3cf6a533dc183169f7dd7ef7cc3f59526db1bda54795ba8f4811ccce838ec8f5fb1c774350c2a650f2799d46fd9ed49298bcada55b41)
(pk 9 27 0x33b76a5aea172d82d1d9f7836da881c2a5bd25fcc8b7b3a0e76196a8f6ccfbc486bf2a27b754499c620b1299bee872de7b7dc1625ced2b6da760d11fffa4bef465636f91ea60afee39902226fb486f5be490d49e93ee188ee38827f5198f27e867a3ce849f36adf8e9fa022ed37b821bc9402e91dcd2c9b3b122cf674967595ef7ddce6f8abff4fa8d070f3e93e1946297f75c18d2617694acfbf72f0fd8e76f74910896a4cc8c2410586d06f62b075fcf6094907b56bbb3a3d87208adbc65b60ef928fa54c07516a94d0e7f7986dd7b7947a520788ebb4d6670e110e0e9e090a8e689192da0b1f34cb406dfa0d72cc33b7a4a63a784c9ac23ffbee33fd7995b1f158de93152db4a895c88b3a3287bfaffaf7487039028933bcc3617946f252b7d9b8506a2da99d51c5df475ed))))))
(br 117
(br 151
(pk 8 22 0x1d453bcceb07399fc65e5b61be8c39ed439b7c676e3b90f2f45b7be997bc8a29fcb74119988cf633ae7e17f983ffa9e21ede3287f50c5f482871c9e9773f9ccebb6334385aa3ddda83a073fbabe8b96f1cddd79b6a7b96cfa9eb7a328c4547c9508999aa15de45ea31cc2a7ad26cb8f234cdf4bbba64a197787874c36de8a87bc912ee7e74a8d0f451fe58d2cb8f23d77468b99401f3b0db7a3c1d93c276b2de486fd0b831b6d265ea4bb9d47b66695827d3f7efaeced3e8ee027d520e8bbc9f68cfaa2f00f4ab)
(br 171
(pk 5 18 0x87e2de4678f54ecb3fd6b85d1e7d129bc123ddece939a48bd2601)
(br 135
(pk 6 20 0xb7ae8799dd2ce9aa17755fa42ccd64f6d8d2256059d0bce548a59648cc74f6cb1cc398ac3)
(br 155
(pk 7 22 0x14ee9704bca8c3e573439fe92bbf639902110ccc978cf1cc4b2633d8c7a2de5e9333bb1a9e48ee3ba647e528eeebb1f4ed678e67fb2c68a551a4ae6f0456e52cf9246c6f7be46f5dfb0ac9ddcbb9853b7bdfb29567a4b28ee8d698de177543a7e286f4fb4854bb9ec3)
(pk 9 28 0xb70df6f0e60feee7237a9ceb01e18cede46cf8eb172de67464347a31b71fc7ab7f5c39fb4673291b24026a8b59df8e2cf4733dd4ed37ed3e86d21e90e39ddf2fe8cedbcc836eb99bc3804bc53268f359299d262bfc8e4255b5199be52de730eb0ddbdee0ec682f868396f662dea3cdd8f96fb05aa3315cbb9f82a932959d207985b5b7b2b1f5b8fe882a93b751038fd1a39bcf5cb78e7141bc3b6f2362f521cb78bdfbb72d19d2575c7e469ff7e69337da2dfacb16f0d16e8bca34cc34aa3dbbc928e5483a66b794c787ff34943ccc5a5bca96f0ff285599a5966593ea45399e6d651efd9d5ac5e19ceba23a218eb29e87a168d8bc551ecb5b99ed4666b7d5bafdf6d190c339363e86b63955c8116a34d2610dbeb542d289ca42610b46c2b6e3ffe8b7d7ae33a86dbc9386d334e1d9406b4a9412196f6f4790f946f06e7c5e8af23f34c6f8ea1bf6438f7d7bc7ecabf2dfd41b8acbcc6034fb55e32f7a8dd2eeafd4f44fd9440f6f658de8a7305ff544b752a303a7dd6ea91)))))
(br 199
(pk 7 30 0x518770ff9b9533927cdfb3da58d7fc645ec7f2a21e8b435bf5c906de0eb69e5b58f2253928c41d5bcccf64136b1f45d29a5ea75cb1aedc75653da79c519bd86f3b88ef275cdd24362f0e9d5b4a41b67225ffec4dc738d75cbfc705a18c4fdb6532b)
(br 105
(pk 8 27 0x113f4a57dcfb85aede47aa4ac88914a24932f9a91e81cda09438893eaf00aeee2cabf62d3f0d3fb476f0f0c97da327eeeede3d29751f83187f1a7efee7ec6a8a733e8658d3499fea911b708a72355ef9537b370baed8ea70ae015bc676c227efa63cbb2f3a9d4aa3c5e255b9aa1ae94234f393b6874f8e60b1fcf74ec02f3837dfe8d2f315497dcfc2b8e150076eecdb3dd0e2afd82d064a668a322efe9798e2e8f00d3f4b18bd174a0aa1ff61edda4b3a00f194f81af317b1f2223489056f6f20d6c6ca3146db36a281aa74f9a7eaed490fa565478bf2c17a936fa56f06e0d0d3a9ccfbfec028d3544a468dbcd766f657bdd2cea767f513dcdf36ca8022b87ad53ab33a7eec72eca4bcfd9106d14e6b78398de97e91a2e81)
(pk 9 32 0xb7a9dd517b2ca4882cdd4793c11f6973742635ff295f695e6127fd6d4748f6532b4a9e4979ee5794ece0ed1837a65d9dcef59aa64a73988d1a9bfd722695ede0da350d94ff6b08e1b738f6e775cbdf696f89484d6ca66f07dd237cc431b7994655e9fdffa0e8868e8dc7911fc2cd2a3ccfd486398b72fc8f306acda9f57eb321afa6208d5c2d04984dd66e4f668f1888779916715e5320fa4cecbd467560a95fd27d18daea64fce917ed8441b15867c499b3a8787a6f47a34a6a54632867b19978f7a53f0e836164ed2105874fea33adce1b11cdb0617b701d0e6ce75bed6c6d2fda305b9ca38351204ac5a1b0cc899c3ddb9481a665df50761ed5c6929a6e868aca69452ebd2d8d0cafd75c66621ea79f47343f32b33b43dfabb66d907d63c2a7b5d9785f7f68c64fc7b32a2bf686b3a92868d29ade2a2f52b6694a4627599ed50434af3024bc1b672de7306cca8fc857e904fb96b77522db204ac947dc3fabd32ec9456353ac56ce2f28d05d7a920456733ee3615cfb8e9e7a9b76e7ddb6578573b90d3133299ec6db79e6f2a2ebf42a7f8e036a375296de874840e66cb51a7418b48120adcb639b4a8fb9)))))))
(br 174
(br 135
(br 116
(pk 8 22 0x33e70982b7ea373e51efebb187abf9a099ddca9e26fa50f4e089bd907dd91d89ed28e61deec913e185e65dfc517c53470e8dedb18b775e6a727b9ccee0b4b38401f063c23bcd4ebb478f46c6cd18894b6c8f2a5ddf9174a3383e78a226e75b8cdced9831461728a8e65673dd9d23674a8c5ed953976737b02a9d1e518ec928d1e8375651ecd20fbfb99d4fa7a3352673d81267db695e4fb0c65b229ffc0a02c52a9ae78e61b33df945d5f5d7795f99cebdb8e60a8319a4f386d144c2c4dca315e53332eec2bcb65ff89bdfa2b4a867b312eccaf30a2992f0b653465ff994f0ab132eda522294cbcb7e651922dda1e1da67ad1efcb73802cd94f785359e1568ae0a769b9ffaed9775db2b7518ee031c94626569af6052b7c2330f37)
(pk 8 24 0x9fffdcc215da254e505814f58ed8ca335a50a68c885d85ca092bc7373c0b6f7e515b898a7a8560b4639ab576f30db39765265a301bc20e97f909f46cb2481c50140b969251f249c73ceec679aa427b62681c31913c73df86ed1888243b4e56ea822079b87c87568edf61ee16a384773cf2bfe79a01afc4228c3a09347a75475dbde10b9c073b3c8997e10b33de19e7f98176c19d3bcd4616dc5fa6d1bcd183))
(br 155
(br 115
(pk 7 25 0xb7caa33ac5e5299debfd52bad711bf59c7dbdd323737098cb8bdfeccca06c33ae2e1b7eed85f766e8c48d5eaec36754122a1381f53a44ac73319e17049fe31755651f932c7a562f33ffe3a85f6ee08eeffdd29a831ebcab51a499)
(pk 9 34 0x1aace7fd1fca319eebb6986598e95aeb0c81947d73c9e8d9a3a27935baa15c709912787e6f1882cd93c80cc867155166e1324c6b2ca23528ddbcd182c9e7bfdb78b7f9251dcbb5608d1a88b88715449eec7512b01b4a11cb0bb2e0b0e6eba3b907426da7d12aee379a5b2c746b4d760b19ab5bcd6abae42e75f50c84c609b25e19c267eb9fac74ec9e3b958d844d911e8c23e42e1d2b27603717d4db060d8ea3855a4ae6d2a2aae2a87501e17db065e166bb18ade86ce9a565ddc3a4f51a4847c9a55bc94ea226f0c9dcf22e112f3a88b5af422519509b4acb32fa8ce363feecacb96935a1bcfd0fcd6d95e85df76c51ea1b35a4bca7707341b5193c775c8956f1bcaccc3a176cb1cb9f518b6edcbb9d4ce8bc060ec946bfc3d321ecec2397d8d7859f8cf1f524f74175b796f6b0b8fad50e6cd6b84cac49b7e9b2ebb4d6d91f82c5f60b7f8d6ad17888bd1853b50d22fa576eea6aa1aed0593d34264a191799d44322e51fd45f27bdf4d22549430b9dc4389ed8c7ff))
(br 159
(pk 9 36 0x2dc9efd7719e9da8b373eb30ed658e6d937c6598d24fc2b9aaeb874adc590e2ea332ceb86d06b76589b9f6f20dacda1f989477236a8c947d39a769631eb5dcac3a2a870dbae4f448facd9db2a03c32eb518f79cd0e272e4aaeee79fe355eafc39be9f5ce75ab5189c771eb690c9285c6c8e62a664b6cd7342fcaf50db2e280e6ff8d34a4dfbae67190ea68264aa336f916f3550f3ac4c64d26bad16f3ac7e6b3de8c384a2d501b8b26e8a094357e6765b9e00e2f53ab3773c18dd1f9cca239bae26191b2de749d6bba6e3d6890baf57e516949519ae687256d1db946ad41929b42de36cee76595a64b7cd39e0c673f28e28363f36f47f24400e0dce2a134343848a6a487e36fa8d7bdf46a8bae2a133a4636fb704d6e1d906d21ffbc734dfa73c731556a4959903fea9bb8b2e6cecccb8a6da1)
(br 115
(br 163
(pk 8 30 0xca777f9df4480576878f52558d7311ccbe704caf5cab1fe162a369391d87ff751dbdf5d8059795cf56315c921e7665b29dc540df7e549fe9dd73ae132b2d7a1c8d680f0aa0c57957239a8cc87ab75fa0f43f1613f9277b19dd670f43993906771b1989f4653ff9e64182c36bd0ffcefdceffc3a6633274ab5c85cda0db3ed8a4adef339eed8ce7dcc13fbdb4fa5346eb1d673ceb3bc5)
(pk 9 25 0x7f93da633bddca65e9149132a95d7738269bb18fb9d661bc6a329dc06f988e8a36badba3acda27aff9c025e6746d759e8bdcef90678d61e08c91de3c62333fcbf133ad9bbaecab5da633d1ebdea657473a8ed11ffc313306fe9ea9a251fe3ba919e1a75226d3df090bdd61c88fff425b9cf7aac68699c54bd73f6c2f9c217df83063c4c6f8bd98673f9a41ade843f31d988ee7adc2e6775e8c334fffcc8cb7affe180c9ff53ab369a5eb24a9b70c4cbf5b493e4ceb94d32d18721bc77924dc6267750efd729412f373197a9d4cc194eb9863462b0c834d51ae5ffba5e5f47ab98319d30ce7bb93864ccda36f5d257712b2c6f00bff130bdd58e0699d726d3aed8679885ff50d35462eac39ccdf9f53506db33add73518bd5a297f3b39e49e6ff1be318f43bb))
(pk 8 23 0x3c8d3e637b6393ab2cfc2b9b6fcafe8831cfeb6cad7226092feae32073d3f7ff03a49fa9fa87eadde6d8c65c5ae5982e1befe8ce72de86f43986c7d2a6782fd43342392b00aedb1a4b2dd36f2dce979badf9efffd7acb2fd25d36f52739ff9504d585c7f9dc7f95f99e740795e2d7d0854ce50e61bd06e73f058d7fdcf2846db1bccda15cc63254da7baeee7857ccceb774bc8f483508da1d26de4184e3f379dc39b2ef4f372753de3b94bd5bc3552440b99622920fd4bfca543dfa87c27febdebc50625746eba1a87b293c3a1b33ba9b4bf52eb8d)))))
(br 181
(br 135
(br 171
(pk 7 24 0x149e76d447e7b81d6fce14940eb71f9ee4f4918b68272126abcb67926d151b2f28f209a783146e91284c3996675ba1c769d506cc41b6c24cc67211b7eb2caa204a8b39b1d1e3e04f29b45736c1b32caa3f31371dec498a8e633dfde535470c24e3addfc534666d63aa0a6bc9b49b8fb5)
(pk 9 33 0x33850d8f4bcd6eada85f7e9d8e61e86c67a7115fb1cfdf3da7e5ef0121506ea8969a42579acffc7c3d14beb68de076d57eea89699ae1d442f15cf31403d25fdd3f95b2e6a2e7451ea4d1232ead3784fa44fc2dbdd8e6133a8d18523f2f1cce90a499bc643673c56679056389973451dce940b9ead7853b1cdbe49847ea8ba8ff4535ba888577d5296309b4d1254933a5482ba8a814b47ed3358a5158e2a1bfb3453a046f99ebc0d8f4bc6f6987e1af3804ff56bde6f836554f242f7495e7f1975dd4ff53e505236071e94ae7edb9cb6a343cdf1d5f7bc90e4477098c82d4473150a4b5d5b503a8b4d98e6907242a0aff0ce51098c15a72598ceaff3fb37189bf163c05935686ae7b3acafa6f9fef0c323d3b29d48bc5432e9db490ed0d8e636fe8c4ad1dc296c47bfd99d30f1064ac14d24d38dbe96d46c4a0dbde671f39e4c66ad0c96c28318fc5bea63f240b1efa73c6e28161f9935b65b0da5fe546f0a76137b39e4139e15d4e7abd61ecbd67f32b9fe4cad2fb0b77acb5e1e9cd253b169cf8ae7cb))
(br 177
(pk 6 23 0x16e1db38309ffb99a4d6726e9bf6cb907ba6fc19fd7372e5941a5fae5fe652b0b3ccadce8717824ffdb21e4f34faeda7bc8a250c294a2ade6b49)
(br 191
(pk 5 19 0xa8abdba5ce14c23d640a85265eebd4ed0daf79f63db7c2a65251ad375)
(br 155
(pk 8 24 0x19f26d41a256399bf929d0e2b3418c7aceb066dfe12e62bab076dffea063d33ad5d46792f44b2e79fa86495b81bb78ce156e00f2f6996f065bf53ac2a3d6d4c9356c417d66639852637acf3ac472d99c5b33ed4dd051299d185ec73f220a9b18bc178df93337ad076f3cad9be17b74b906911bcda5bfa967e9adc2f3f20d59d6db6b02444cc1da2aae303c56554675866eb6f1e9913fe1401e15f59630c9d68aa30847b7fc4c792adaaaee93ad460ec7ade1358a3512db82452c6836dbcdbccf)
(pk 9 29 0xf406ede4411051b2951b70dfef049fd145b0d5b63f2979a8414a86d48dbe8ceb1041a83677830de54eaa41ef84fcda0ee45ac1ea2b6a826b0681bf2890d5956edb51dbcfb720a8d547d7df81a9f4fc896c1598d72ccf202a0dcf00a8d6f4105a4494cefd439b8142bd42c0a5b51b6c7e6d1ebae1d335082d5a64fa631a750cb284e79836506af37313c4239f5008d8c67cc12872951cd1e67ad8cda0d1fd8ed8c355820ed6e53b67969807f61544d686b7ab18fbc8e9eaf212ca158e05520c7c242ab69b1dd28a87422b6b43c4e2b92bf33c36c646feafda182556277579a6b1f6203d128adb31110a6b495be4c66acc233c623d6e95ff1bc2b818db457e5fb6551a76b98773d14eade7268a862215f4d6b7a4b7c10fd4a416ad5cb9e77cce3b9d76c1daeb53bf6caa35615c75a1c8a185468ca2e5855e56e837d6d854ee40ba4734988e613f9d687338f59b57366e923d2b2f)))))
(br 188
(br 135
(br 69
(pk 8 22 0x2dd7ee2e4c73299497b1c551266870bc050c51e5a1998ccc8532c6414813300bf97e0b3b1371b6a65e324edbe2a8c66b3344f4934a62b297e52518532f292664d6668a569574f9926e936a258ebbbea1e170d5a66b6594f38140a6512add4bc2cb9319bd28a8c69f22af471c645b41db812299aeab7670cf35ffc3198d527cd41839ff87544ffc1f9c34ac1523ac1c8481d93caddb46738bcae7791928ba8c81e69730a6d433f288a42fffa6b65d5a655590c74ffe2f537b)
(br 97
(pk 7 20 0x1eb68ee66a379894a6921b0e8bca3027c96ecc2be9ecf241a7cd28c88f6d63da2adaae7e49e66b720e8c86d11056da60a6d40ea21d3daa39a5102eda0cbcdb69a6a99e64ab45526db2844ce3292a3e5f473ed8502c318fa91a84a0b1453a617b3a3d1dd246414af799a4d7bbd)
(pk 9 28 0x1ef14f1f36a0927ab548a5371ab1279b5cf344bf6dcb0f475669fde5b65379bff3256bca6fd0f577d31baf7dce691bc810da8f167feccf25fc19a4a47375338a1e8bc9b44a864ff94056d798454c2efaffe185ef2db3380d3b7856efa3bba8ded336b2dec7b29b593506ea660a6d93cdd36aa3675243f26d5615ed95eda99c676d039b70da66b34a894517ff3ffd90bdffbdbe90607358a5a39a2b49b9e66f478464f4c7e763981bfdba94afca9971402518630c94a14691e86d21410abbafa1a8de6b4eca4815dd210d85e03ce03bca8d065239b9e1b7f7f0b06411cc9ff455635680a5fcea3151f85ea60c629dff29358de9d8064c32cc3d4ed46e78ee7fa0f71655cc86c327373902192a66307a59439bda4813bb826ce5b0cf47357685c7a51db89f44b72a4d41f92dd45b6da6566518cf6e834d0a1fe1b8b16e889f34af36fa9d49f945b2a15337b79ffd5883f2ea077d2bcfb25ffb63431e8bccb99363b7369e47fdb63e198aeacdca39a33a096eebc185bd0b)))
(br 151
(br 141
(pk 8 26 0x56da90f171bd2657b9e896393b0b6c894830776a05d5fd2bcbec16a237cd21cfed96e9ffa0fccfa00e2e63ff952575cd375771bde66151035570199863ff8a95ec7ea3adf6b49afff6c9a1d79b6cea3d7d3343dcf5ff5dc771bd9d50ed4312f56b382ecb3ff516d82d58ee895689549ff94874128320a84670a99ea757f1ffab751ced55ab63fffaea92bbab4a44adb28504af3382edc7d56da4d1e8a9105dffab0b0a838c2df3ed319ba7fece05a0add0d067dc717ded4ffc2af62b8aceef7c1d3782b9798ea512ce82efffcc455b466d5ef5ddcf518e445250f43493f45602866772c9b069309548d5ad1bca26bdb5b9b42e2fb9)
(br 103
(pk 6 32 0xfa7a83c609df37c552465150d12f320ad748595a666a20729375b5434d65b1fa8535ff8eec7)
(br 97
(pk 7 24 0x365841234a93fb4c54dd03adc07a102bf505db2ee9e6cc302a1b68eb3481fb53668814bd58ada3a8c0a2850475a6b0a0db5152b68d25b2ac57e9ba894a34d4915d441abfcfff4ea7db945449ed24650c8f93c127fadc0ea2dab661a12b5862d96545434340bf506c0ae43952926bf3)
(br 171
(pk 9 27 0x824a334d3f8ab4c165c829386dcf7e9f60c1212b65ac318687ab67da23f2dc7a872d8a8d5b995e03d1048d682335b9f87ecfff84a3f050ba6d08620a52835ca844add1c5adcf412ac633d1db1ffadadc8fa1cc2578a8bbb3509f8cdffbdf0c59d450e5b151f83b6dac95eb5cceeabcc547542da65b0ae1d01a674441db55cd6ffcd93f14503c1cb9db883516dc999cb6e2c7e86ab5d2a4675b8a9d67f190385c1d6dc1d0816b941a89df6716eb5b939ffa390641854d09ea5bfd157489506147266172d9fc2b812b08aa4d608586d30af5cba852df472dcfc0eab9f50d573f825d54817b612d135b65b49a07269502cfcce1fa96d9b420db8ca6b6d06145b5ba8412526d6dd101c1385b3b0a78bbadd576cae4a2ccc42b985ef9ffa90c9ac9447e0c7596e96d4250beb2aee75adda6255ae665b29437aab4dbb526a0d4c62ab983fc84ccc7eadcb993c29ba5ccb666b055705adc941ac38fe17671779aa434bed0c42fd41a08635a3236495ec18cdda890cdb9a3)
(pk 7 23 0xbcb99fc54cb3f650a86db79a8a4fd0396c3d9a7dda85f4617b5914eefa67651bf6a610b9aadb10d1aaeb8cb1f6566620a9efd07199fa8cda8f455ba05caa783adf1ec659d6dbdeca141765f984098aae2f527d3b86f32ddc144e3b8a9ffd527ff15a0daf0165a1e5ee78aa8a8c750be687f524018685fb66b29375b52ddc9d4774925)))))
(br 155
(br 165
(pk 7 18 0xeb5bba5462f7d1b55733bba3d1bf0c5ee90a419cc1391b78f2d9497d08839cdb63bb58d60af20ed7682c7718bab6de17d5beb5371cc76d41bca1a27179ac0ea2dab64eb51a1beab1afff)
(pk 9 29 0xe63683a3175fff6dbc8e4c95198d855ac2bf6de879fe1516f32b99fe5b2218b65a382ccc7e069b5b66b08b4844db1426dbcc937ae3f359fef2b996e4517ff363fa3d051b79922d94bd611792a0c60b1aed27fcd67ff26e95cc7269ad2f0732f784df1949e58b7b1cc9b512d33fd5a025dd339d60374dbc4d0d1f9ad9692770fc09a683b1cd12665489cbb79adb2c743df4ff34f532c64282fcea4d0f491537914161c7fc33aa0fa9aa2a1d5119bba6fbed671bd0d1793c2e150705d07b505f6e69d5b56e04fa99addb55b026ce8c6d5bfc83309e3b3a0ceb449ead5dde46f03a8c5e6d5b9f9b21fcd12fd0da2e9b0cb9b5841f04ea72650c096935989e1099840633256c8f5e40bea1cda467b504ee65bb58679ddf4f0c3ffc33133ff255c8bd6eda9ad06db7951a1874bbbaed935972da2ef7ceb2198be939e56e414d09f73138c37706379128642d5a37f57d0c482db569fe3b8c99e797d4d0985c827fc30cae70665a33aa8cdf3084c7a677dffc2ab))
(pk 9 26 0xbc099dc353fd0d652bd2572a143cc23ff305e133bfd2dd06a3309776d178777f85e7e66ff449a93fc2768da0d66eb5ee4b99886293a1bd1d7fa8abf6520bcd423f4191738a57aa11eb6cff339cff3ff81dbd33a0cc2037aae48347cbd3120e8c6fc90c15e939df0ffccbd3d0eefe3336b6c45a6a12fb791e950bccfff32799277a5eb085ccef517aed5ae7da132f9c02277fe2b5a24cb9611eb1c637a3f139fd7341a8de43f47c53e679dddf4262b0c4f0636e09dcaf43a73b4c5e2aa42e3abd5b486c710c4eda7f8a948d47750999fb7d533cc79220f5fa016c73fd43f5b4045cf505a18ca852454a5a67d4f7385cb734810344e0b638abae86b4c874f756d3333bcc121355d34943ff299495f5d2ea33ff84a670ba183f3102d9fed180c61786e74989dd40236d470072f91f50526ea4f3ab6bc9f6a6aaefa7f613a95738823a308b9736e7feb7252dcda39a1db173d4029af7ca5f4410b7d6594b9663f9dc9e75250fee69224cc542ea5f63d6c6030586db6759fe32f293ce12899f68e0d585))))
(br 104
(br 223
(pk 9 32 0x23c6abebaa24cd3b1166e8b9734dd17a984d3e955dc67ae069d827ebd69d64d8320422b611b04ee94fa9d64c6917abd2b6a6d08153db26e387301a1cd96878ae956f0aed4648765f53fd24eb1e1b859c988cd1d4ca1a4b1cf6b6ad36b6c6a478663d2bf9b85956f37e4222ca931cca5675b259f77cb451595359a5927d01433fc224fb8f14c45d795a181cc9f76a7ddb5ecde794614c440f2fc85634e5a19d66f8debd17a4cd5265badf841fb1a298b8a45346832db6cd5cb8cb8bd0fa5568050cb61a85dd7a3ccca5251a5636b7196ac6ad1a927b51840bea0fa8de5b37d25ef13bfddd179f4f6b69064d7d0ef965b1949567b4dd178b9e5b69d7baea91f1456547d67659d515db23cfa36c1b6d467f495689150c56edc66674befc56bf32e4c6f15207c81d9028d3d96df47253cb8a66d9d9968f22127d1d6e77d24f2777d55c0b563fd9cfa457715863030cedaf2f63aab4090edd22a68b56c2d418b715d2331b7a75478d85)
(br 216
(br 115
(pk 8 22 0x8d06f8d675477fe66d4636c6fd9954c733bb0f077cb111885d265e116f86f1cdec7757fc16f37e650ccb65f5d4d25719847937543dfd807b68d190ef0c7556c86365ce48a95be60b867a94d0eb9bf8473f875c3bb94a668d6d19c5e1b151955fc86773a3567d0bbe50329436f309806f306b770768dea7d7517793cd1ab3f77e1791270de14f2cbc650d6be5c870cf987ab9afd472615eda4437a4fa96e5394ab9cf32a383bd)
(pk 9 28 0x1a5eb8a91cb4955f4a75034e6a37989847869f5ac33ea6af3c22ceda819eab6ad8e531885dd9af56fd909090d6796e787a444a2a6bd28179dada80e03798a968d53115dbc536957ace93fd13b438f72c773de3d9a72cdf7046559a51ea1e4e7f5e996533fbe9d63b86abd225e9d6f7f3d1413ada1d15f4a606b9e4fb1042d773f9535826ed5537d66eda8b4d61aaf7cfacd088d54fb6d08b4a116972cf656c7f219d0e3d17a4ae62a067d533fb2ba2bcd5aabed90ead493f8f4546f6c88a6bcd0df5e5b63636c2f1a55e59b54d4882eabd3599ca3cb188f4adb52941bcb6e3419b79e5ede6c7059b4d62f2929a199af48329a36de5c8d434cdb57d171a5ebdb9d524411b56adcdb1cb8b605cf228d9ee39adebd1f5ab471a930b82e6473cfe3d13b30d9b48fb6acbadde6895b639a513bf))
(br 98
(pk 6 19 0xf706fab98bdfb568675bd0b76d8e29c4a3cce0c559be3d5e9fc539d96cfa55d5b43fe36fc28141746da844144da5)
(pk 9 30 0xff56db37de1497943cd6bba8c5437a8c62bd8d178ad4db211b78ae3db514c328f36af5fe3ab3f943c7d673325158cd19d5e635b50bd0aacb6ab6d90ac850dade6b6cbeed939f6fc56031bfcd2f25b55d7e895bd60a28946546aca0db7a51b2f2ac82630fa270a2b2f1ff346546dab656f02edafc9ba55646a057d5bdb2d28d52a75853f29ac70c8507fc185562bdb14616355914c2f2756ab8ee8f490a1966f32d8cca8acbfde4d2d19d51f4348f19222bad02c68146c6ada9a5bf4fb7488dfa05f22e4342dab19494350d6f515199db51ea3d596c8986f6d58fbd94829b3a87fd47a257a8632da9d48cd099f5ed1a1fe4e927f43a8d730877fab7584e0ee3d14ea54276e8bc28e7e9764928dbf19c7fab69426bf193da35476c7532dab64a57e8d237ea1fe60ac9d0e6888aa8bcc757b0abf663b043219150351a88fa150219bf28db71a221ccac645e8f18a1a0adaa980abb97db1f1e818c873f7a8dec9a69559f50d247a8f0a8346b6a13236fd5aeb1a846f98502990319cd0ca543db222dab4abb8d8cc4ee7a2a19fde68f23cca4b1f08e94a49aa6878457ad2a0e347b6b17a8c677eb6e941))))
(br 173
(pk 0 0 0x0)
(br 105
(pk 4 12 0x337dc73419b57a699fb6445456f0b99)
(br 216
(pk 8 26 0x3ca4c26b75617335186668ae4a2a0db2b78adb77a05cd0badd5828b5150d0d516d9d7eb4cda01de97a454609a8fc83a0ef5110e7f415fca28279724ef56edbb7bd8eb6b057e546bd0adbf324d4852edd09e46d493f2879a665b850c4bd46acf30d0bc881a939ecfff4b7c501ca5b6a32848bcd68eb6f878eee54e103a4de649469a579d6e0874a573dd250d6a1c418a398aa4a1e237702bc8e40b34a4562e2509e1a8a230cb795b5835f6f15e67072b2b99b53d36a0dd4cdfc83bb6ad75c5eb7d953268250d3dba524f703a1cb61cff34380d455b3beaae533589aad562f73d4827973c9ec88cedb1d0a66de8660c83b7333cc6752f3461796cda6719e4cabe519edc1d5ba944956863629a322b30bf7)
(pk 9 36 0x4d098e713db3dd6ea336d489e568794988ea5be512ca11e29997b5a6da1951fff47fbec90a6b6cade15560a4f5ff5edcc16d3138eeb741a8b3adb37594bec9adab6d3b13873fa7aad02c30f489acdaa328fc97aeb150f19a1e75236f1b2ced74aff8eef2face9a50f45eaeb926e965434eb0ba2a1ead15c4c39c910d2f1dccbd831ea86ab4554515950c0edaa0d1319ad6fa115a733f94a1aea86321ecebea1feda48bd5ab75136be90e7b4d5b8cfb6149a75c1a8c199a67182cae52da8fd46fbe4603e1aacf2ad227d6b531b613c98a93d0d2573dcb6ad440ea315f924d4a85066687ab5245edabe9adb2b7f983a5b515829d9346c44263b9be87a493ca66d43019b67a43ca4174c923f951cd0f26a8e1c7721dbf58c86208d7cc037744acaf7a1e7bf23cd7fc67b3a6687a4b2acf7f785d23d63ba4d5a1b11179903b34d30a32adbd4501b0af34d3df97d3c88a9949e76a29d18363a6d0ff341d061795ad998825dd4b4c65608ee87bea48289f3c37c03db6751358aa0ccd46dab65d4f6236ff7)))))))))),
(br 167
(br 115
(br 120
(pk 8 28 0xd8e8c59dd49e091bdf4c72d7dedc799485c9f421d476869aa1896aaed33fdee0e9cb2c33e38de1c2cb1169aae6a8d7f10585eeebcd4c525bd08e4166ad39570639b874dd638895a9daeb4236531d4ead08d78b49f4c669b385aff4763fcce1b19e378b174e639bea777445774794d1fb704a2d8723ed30919ca38253155df45b6b853b5a633d5719fe888ee4fa114cb596fbdb8ae169c9aa1705b080bc7a759408c5a0f1eb14711c6bdef95b3a3edd3e8a2a0b79e508f86c12439169db98f7e7bea452a7304b71ff3ebdacb190bd0f3e0be7)
(br 114
(pk 8 31 0x31dce6165802b03d98c4a87a95d1319385d4ae8a670aea76baa1abb71d96ccbf34d98bccebeab8c307bba7f23b29d67abd573d9ff28277b2217fce5aa7fa7b47dd375c44747fe22d82c5acb33bcd1548c71ba5aeb9ce3a17665931c3a7d52bf713393cf6578763ae6452f36165863d9575ffd0c86e1a8d97df229462bfeaae4e93b4330d4e747e222527d43e9148a6afefb294e45d8c6436e31d8a457f133ac0f2b3b1653b9c64b41d1388a3dc42e5e7d0b94ecca45ebd535959e6783cfafe4501007ba4628fcca416fa677153)
(br 112
(pk 8 29 0x747bba7c55d723f6e3b99d769aa561af119a6a53f0c75d9f502ecec43163ab25be9a293fd747b319ddafb48f824a7231c1233b9d42c67572909619845b7b9d72aa4b3b5dd37aca6fb43a2543118ae65673545f394f0ce4600c7f10a74d948852231d18889d7ab8a45c173aebe4f43b719954634ae11f513f1c3be58cec7fb4c75319d8fd0eba79fcaa33e9aa3a94563a3c4e22093ddc5d6fc33fa61048bbbea2a7c2bb33aedc57f1339aa251155ca7fb42e2bb1437b)
(br 79
(pk 2 1 0x2f43)
(br 105
(pk 7 29 0xcdd4a4c3643bfa3b675dae8fd71474357315752853cea87bd0a0942622d3e9ee66f0c628f2208f93d0949fc247b84ace15f1c25e25389d7e7fdf436176e7d13d6f9c34f2aaf42fa9f3ebdd1e7da5ea8e3474f7ecd505abc5b93fcd0e6a82d1ee7169c67c2bedfabec533)
(br 103
(pk 7 24 0xfa93e09e66f7386cfe32a73d0acf856685582dfb4bc7bfa6a4ebbedbbdb96314fab13dc5e32bbabcc77b478bb90ef747db847ebad732b396e2e69a97516a354c74b9cb1ca5623e99edd51e2f46ad867a12943577178b51eea18ca16f59aa23)
(br 66
(pk 3 5 0x537b2bcfe86e9)
(br 235
(pk 7 20 0x3cceb2b47a7dacb9defbed05ba88e32b304c3cc205b38cfa4cde3d3ce92cf6566aa508cd3c12ab82c5a4a705d3fb0813113d9d48adfc12b3704bcc528f5b6585c16eb3cdbe79bf8df554f8eb47a7d9d1dc166fbbae9cb0edc75c1b2d99ceb26eb187b74edef2de9c2ed3437b)
(br 27
(pk 7 22 0xea28e0b8596bfd12967beaa8cc24faa44f2ad47051d982684fe40843e2ada84a6f7c4f1d2bc2e1d9e7c405fd670cd67a781d4fcaf7c810499dc6e619c2deedc1b6752a727d9592847412fb459138c895d4462d0365af60db30b9f55e8f6143)
(br 53
(pk 8 22 0x612d8cdd84caf72848166e898dd7d33ea7dad73dbbed5717a1a09753eaab4f9ccafe7ac95750a09d641d61048dd8a0ecd3374af31074b3d55eceafaf718543c598faaaeb998cd3dfb5ae79bddf7048942f8a5a6534dc5e657a7cb64b0dfd153ee8e1d7be41309ee901ebb5573da7b11d6bbed43219685db85790f32aa8af63a11bacce8fd467fb15e1627969a7c6dc617dc7f554f88c75a7c462d57c314cac5af6389882c4723e6e8941dd309219eda6eaf77dc71a6c2533dcb61c2b5d570485a1623154f730ac598eb9f01d3d98e381647713f9feb5df4c2232f17)
(pk 9 33 0x1771eb323e1c22c985d5ecaf1ecaae73f8b8465386284f39f75d0ca69e7b82c5e6f8b10ed6b847ebbed0b8ccaf0b3dfe98e75bd84e27c38cb020b1e8bcdf3fa1ada9c2cff337dfbef596d3b5382d0ee74f8be28c700a9daa8e0ed99ee8d43dd77da610e9ed430591f128577d868c7ef59042b8a38251ef337447dee25523ed43fa8af377d9f51f2d287887b4f6ebf66f9020ed5e3169805969da3cfeb3c7f777282c5a78af7b13cc4be2f0b17df6eb15f0d13fe875e5157b8eb9f11c6163efdf3847157396ded3e8ae16c62614f7be18fd3dedf67754259eaa013fb9d1e7b8d90e06d8684aa8f862d84098b743af7c4773968f62db3e22cf3fc9d94f6ce2d71b739f4c44a7596983ab62c58b6ccfa5a7b8254dcc13eee75dfe8a4e1ea985719bb3169be8af67f155d745f31f4ac9d16843ac9ff63ce1c553ee03c7aabc32cf0af9e5075a7f9aee5de4915fcbba9a1e2da1e53092eece0ed3385914b4f3e90573a6ef51cbb94dedfb1fde66fb2c3b041586a4758a54e1fa533ce1b2854ebe714dcebec87078759ea19fffb329979c362f2b010ee2a31652a1a4ee643804ce4f1e84775985efbbc1b7)))))))))))
(br 192
(br 98
(br 124
(pk 8 31 0x11b6f37da63169c2408bc1f3d94a7fd4627fd4dc582416b5d8e5cca36f669d8dfca2beb93df700f445a0b21af702d629e092df463abdc98a1b7a19ec8dca07222795598120b0383b51ded7944a395be19a90ded441750e81c167b49fd728c901f94cff93ccc7a076d5bbdd0cc4eca871d53f3dc5a07717be579a3cfb5fe6330bfaeca8f79a49fc77e347f9d9963b20628b1a15f3a4ebec656eeb3a2b7b01cc9c5f121e34347a2bf69adee2e2d1afe51279bf17f623d9a350c31a108e39ee11257da0a43e4fb03f5c16facba5258eb150df8a3d72c8362efb89e8a533228d3c4f53eae23301dd71c45f6a1b8bde6e0c83a5ebf22d8dd20f85f625523b563ba9eb15bcf4cb730ee33a665f3e7)
(br 119
(pk 8 23 0x3e87ea4f70ea7512935a3e3b3af4e7f79e045179f5fba4344a3fe774a698ca37d27b31ecc74fea439ed7547dc0a1c4eb3c6466f6eea34816534702488e87fb630a1f6a7d4768adbe73ba7de72f94c6f4789d451da9d58fa15db51151f74aca68f2f9b74e17128f7d47b68ef7c3a75cd6af47cdb3fa2a35cea72d11ea5dd16b9c567e1675ca25f4782599fb5275cd644eba3e0b3dc23b617e893f1c6522c7864793b5f53ac628ebbdca6fc1e91573e5f845eccdfebae660ec2fbd8e98ebf4f058678e22a4b5cff2fc31b)
(br 69
(pk 9 26 0x29cc9fb35902caa7579f4044f0b1afcc227ae703b6a430ec38441344f6fad314743abd51ceb22381db62d20f513bb3c5e32a747c17e05cedb77ad4846ade4416fb85df40ef691f6db2bf80bf7df7bf38b12a34b7f550a8b9db663fdccf88657e564fdc6343d7352b8f5ac451ea7dc4f059eefbc1e3af37114dff499782118d27094aebf7ac83d633b3a57cc70113e1e7c7067d58b152fa439131fb84c783cfbd7074448e50ab3dc8749ac46f4e14ed94cdd7716a60eed944eaf528d95d5c582dce075476e90fb50040d7493fc14ed42253aff77d3ef3a34b78ac9e8ca99cf4e8f9d77dbfee8a143c533165efda346526e70cf52053b3facf8a7d3083d45e0a1a32fa8d1afae8f1ef7e44167d171ad984f0f0ce6e3dd8962fa7b15fd78622bd977e0e398e1bfea4d0f46ac79df71b)
(pk 8 25 0x3f716179ff47db57b93fe61119a31c5cfc33cd816d594a46bede2d7a31131675c9f4e23ea62d28b089d9fc38876118b53a296bd1f384f7b4a61675c037aa1d4c6012faaa843a7b94d99dd6040232878be4e8a870776dc12de27588f5731bdb7ce73df8c59d786360ea8babe8decc44acbee3a9dd3864f62afda33af7f3849fb6bc32f3179028f7380f3f58c7ee9cf6f3ee127f824fdcc9fef593f9465e98704f1eb7bcecf27633df7e23745e51a7bf62799705d5c4a513ab1a1c8f82f770ab1ae69dd3fed7afd1ab3ddebc0822ebb58039b844a71efb93853b47e524b3a75959e47c13ce7ddd2a35fc38ec1bfd718e676319848de83dfb433167b82c814ed67b9dc6299d4913bf69329b6351acf79ab0f68a7bbcc647bfed7a9c0bb47ef5959224f198391676e274df99d37bee4e18636af))))
(br 125
(br 74
(pk 8 29 0xbf22efb2aa3d0f1994708d5c16692fa1c23d9e0d97e925b49a3cacd255effa1fa41dd73083a125147a1efa339a270497f250e5e0bc7e87fd7508f49a4e469f26b3ab4cdd07606bf66b2d93d456fc72dfc422b785f1a2e7d3a5a50f47b8827634331cadef181e5af5dda6fa9f11199bcaa8d3a5a5c50dec2b334fa7eea5b71796c6bfe7dbb42e692feae658784618178d552eefa2ae7518dc50c4e697b3378f0fdfb27fcd2ebb896d7cc80eeb88d890cfad20ae6e93d47abaeb5c4486b6392edbf1a4cdac222e1f)
(pk 9 23 0x3fb55bc0f9682dd534b7dfd089fbbd66a8b7444ff741c11fe83e5b7381f613da6a84f0779ab9d1c881f47e3b2df6dc223e9ada86c7bcfa08ebf931f6a077f1fde47b07589b50f8fca398e237ee22fcea7f6fb112ff81e11b5cd5381fa61cb377dab82c0779716d43f7b94733711093e9ed81b3c3908f520ffb6f0ac8a4aae8d6750f3545a5e06fe8bcb7c695ba57fce07c448cb7d88c77b46b5fbe1053c1d0bf413f4f0b5ba072c6df6335f9ba22b107dcfd1cfb3bee9a39b57f1ef942d0938be30e7d2a8ab0c6f5f8f2657fc9b9fc6fea0fbae8f711370f5bae5e07df4defb58e863d43918d0e3c89ac22662e41ee9438e9bfe1f3d8e5c5a4676201fb84ff3d94ae966fb581e17c1efd85e650f1a0d0c82b83f8e8f77d81a9319aa8ab1a7eccefc55ab9349b9fd260713f521fd24d4ff81f864e1751cb1c36bba7d6081d5704b497fc466fa4dc77b1570faffae79b15f))
(br 116
(br 230
(pk 9 26 0x33a8d63aaf771bcfaaa5097b8984749e8bc88b487c101ee61e93f9d567dbf1ae3c17cfc5199a7eedb1eea211e078690fa1aa5c40e5bef1c51c0f8cf52fc16349681c1beeae28edb3dfe84e8b6791a221256114d331e381da6f610791ffad8cd27ba79f5047347d1867efef81f28ce67b21e66f3ea1867489cff65721d399213193fe6093e362056c50995503eac9b6791b151e2cf0fa3cf6fba8edaf841ef65efb8f66f2e6a12fb22574dc9f46a8737d86f550de6b49bf1ef6324d81e4de71e89b8ca8dc16c6e7ee133185fce3141eca7bdb3287bcfc58657c4fcd398be3786554b419eb3c812f2dc51ae3c1a1950a6a18e6195b47b6d4cfa7b13a96c0f230385746bee8c613b301fcddec23e3945a3ba9d5279e7cce95512b93e6f3a5581fe2ce927099492d8c5902e7ca1dc4e5b49498df6115181d7ed6490caad9e5fc50bf0fb5bea84649ff7394cace7b9bee5e17a48c93fe139cd1ae743d8c5666fbb28c94cbf1eaf)
(br 242
(br 62
(pk 7 26 0x2d8eaf77d110f9d511caf3476981f2d1859a28dd1894978c27bb3c5b9a11c87fa8b461c8cdfebdddf6ab9f43ee09851eb3d73299acb69e0df17d436c68f191789d152c6312d93ece07abdee22b3c12d34d374ee968e668e755f771bf)
(pk 9 24 0x77473f74ee81ecf754b5c4f7309c779ff13c6d0d3b1d5a70d7f03c3b5fdd3aaeb23aafb83e7b27be85ca4f691f0dbc9d789ef1423fdd3085b14707ba8a1c2e07bbd681e7b8ad3ca5c40e168aafc862da391b814388eee96cb5570b88c3a4d6e13ddc4a49e12333dd8e75456bfe2c0f465fa2a34a5205078e6b9b2b8e40ec0f01e7776c0b14a79f04b993b31cd8124df8b9ab47fec27ab84e7b2bc3e3aa4fa30bceeab47a3e13a6993cd4e8f863748f9d55cc51d3a78eadea9f4b7dd0bd4fe47543e790c147ddaf1594ef6165f95ea3d317fdd867d79ced5929c5e56eeae62ffece5b62fcbe29f5573751e5f035ef3cc58ceaa8ded248a5f3453d97c646ea38eea78c58d7b9c7d7b82cd61d431163d197e5212753307719f01df4a6fb889f40e8759ecc07d8c0fe38c21d5a328c1d99478eaf0b69e2e308e122c78dd6df03c12707c823ef3c1799d5ee9ed0db68a32a72d27f884f9a7b24f907c4edb47979dd4d59ef263a079dd070e8af4f7dc1d59ff4374cf03c06cf83e3d8c467f58e090bd183bc5590ebabc732d53185de50edb290da7ddd278afe227d1dff47))
(br 86
(pk 7 23 0xf5dd2b3f5d70cf8d2996c5645cf6fb994398fe5c15cceef52b0ae7b2afd604eb978881767bee114fb00b23fb0d0e4740b5b08b74f22e26e7b7ece75b0706ddd3750427f761d9836383f71cc2eb85c6b4347a44820dc38e5f72d87c7b0b8ea8bc89e43e8632a2876d849e60d8ae8d1390e3caa2d7cd09fa9f76ca77bde6291ae9496d8572fbf)
(br 95
(pk 0 0 0x0)
(br 74
(pk 9 30 0x29ccaff8c1235386ee555cdc7f66b1bcfdc3d433e3d60143b8b6506fa756f33f7b185affdba63c79cc6c0b2bba47ad0f50a31a3d7335afd94bdc114735e68f3db28037aae33b15bf60f8aaf6cb678cca77b705573ccc8d9d72fc3e696536307299acc2e219228f0d8d796df7706191a9f3e9ee5e611101f34bb91710cd1acf47b83142f430e68d2b5dd253e322f3300b8b4ff8d8d3feb3c5f149f193efd255fd8fdf4ae66c6c08c117cda72cf4edec538cfee318ee1a31bec01770f389ff73bb8460ae6cabd577ad67e63ac594e7543234ce0538460af55946c61f9d8bef675563027b88e37aeff51a4fced1ee2aa4d7bc65c5b2b91fe596cf3a8bf4ec707cace44d6fb2978647b2f0b198ffe2c6dc13cff89e65e90de0f95bd8cfeeb3c4ed9cd6c6e2c497b1b03f0c7b8a03a8d95d454e3de383ea146979150f8d8227)
(pk 7 22 0x1983efaa33ab44f737447ada3e2921ff5428607fbd64fa3e534f1f4c14e15c247ec65ea96cc8d65eb3c9afa3d7b44f8711f616d8a4d2d350998ca6b1d4621deeb3cdd23e612ee5ea336efc881f6da8c047b8f7ea399d511c8da311fca46f1643a0439ad70b18b28ded34fd3afdc32bba9f7471725b1aae1d50ae6295387eb6c8f9847b4e6c62f8a4fa8a2f1))))))
(br 197
(br 86
(pk 7 20 0x1810d80fa628ee93ee388d9e7bba5c0f47628fe407a717c745658e5e17a35143e748c83e22b6198396c45b56383ea636ab7dd34c6946f74812fb8b07e1c227776a451b3df8759e07efcc20b412fcebab26a88c821d43848871bdb)
(pk 9 28 0xf6329beefb029631829c2a13256b10cb329c8f63ad8cbeafc3e29af9cf1a4696c1c3048e33b447606882c65cf6794ee25b1b159ec64bc878abdbd0d1e7d9ac70b9f59992348b4ee76d436db0f946bf6b06cf3f241b3c23f491a5e11335b162fa8342ee8294cdbd3b3dc1f434547b6adb2a3f916d587badf98b7c447dc5054c321d3754e279d641c07b3c1f29d1551cf76101efc8d14cbf88fa75b03d628d332d9ee9eab888d69f331d703cf69f42cc22df7ac2e7d18b717c11879cf7efc568d748bca7c4fa0f46afac63b8676b793fe2ffd0661f5f3dbe96bc5f4e22a13c8748d47c1bed6d4c29f9613a5b18a6b6f73a3a042bf2bf6b11f519ed070c91f3a68d947a39a350fba088ca8d6d7e6b41331a9ce99dcf8cde5157e074688bdf208f73fc5ce2d9ccc22375d953ee274a7dc1caf6f17e764d2856e9d0ce9e72a95b632c63c5b8a0ce76d8e8d4e115b34723c2d7e1f28cac4ff9917e3d4c19cecb647a9902a75f87d12b89ff31fcb036791e29d09c6fcbc7b05a9caca3c5424f94e293f1a408a6567b2f0a67b2f076b5781f2fedc761dd7997c4fe9739ee17129eda3703c36611128da39b8481701edb6d4e93cd6cbe61413a4bc124ef8d636587))
(br 188
(br 182
(pk 7 19 0x3a44ab12fbe8cf7dded58ba5f45e569b44fda94b7b328de4cdf5c5c1e2d7b4804e04a520d1331ff14a362886cfa2b9eba82bd8954ccac5e68e0e4981c23c48f8ce8d0ca3e56c0ae93a8eced178af1d6f08a891bae5476b33792da842368fb500fdddb)
(br 86
(pk 7 19 0x227be4e9b7816a15b20f5fed4ad0f2f94d98c020a3f9e2c9a2c59e750f286fcbc6f8bded14bf1ec44bc24f32fa2825e61837b67743603ad9b51d5101d5e5bcbde4d343bf3f6821478a5f8483607db322786cdd433d82f6ef95126ada295e1f)
(br 102
(pk 5 17 0x9ecccd17be6e94a2341147710b8740e605854220b59bee718107508f5ce611b)
(br 74
(pk 8 19 0x5731cbc0bf81f276a0791f147077161d67680ec2195163f10a3a080b8397ba54225750ea79dc232112f1182c2f537dd6266a8e120bf8c50481dc5a1f486c72f22f75c3a6a8949e0b63b8ad944fa5c2cc3e6c65617ade172b2249f32de9b85e51229326303354caa1de1e6c69ffd92623862dffb24e6e935f15b48179bf576dbcbeab8cd550f294d23de3846fc233b9f7e25bd0d4c0e3d9799a3)
(pk 9 29 0x498c7a35fb33590253509385494644931ff3aed1c4f7b4dd24f88e62303b46408bd1f294eeb49ddb98f4e3b60123acd7e864f7d1910d3c1c4f0256cdd05ac4eb3e6e13cf131ca66b7d18aaeb11dd04337b58928dd547792235551c5c4fbf2a38383af6d185653cb60b07639347115f8be5b410f87590751f03db758c017463d5cfba17e06a3b1c2783f477160907db6e28a66f228eb7da8b08a60899a9a4d6c23c7a2ab942ea317dc1f058e90d46529a4b85572fedea5043162e0ff99fd28ded16f022e11edf7ba0e1d5411c203b473743dbf4f7e4bf2083ed6038d8750720d183ebf01d3c175b7911a2894d68f8d53ac93c8251c454fe728a7dce4f14475d750954f6ea56b6f21206fb5b0c6687788d2a8fb63e9ce4fa35b5e3051f701ee2c62c3236db510483e668ae2f2c201d597487b299ba3dee95ba4c344532f1ed3eca31788f93c8d347a61d1775530b632f8f542222f32519c8d37e17fcf6179c240984be29d28aa47b2d81cacbee9796c6521de2113a99beac4a33e5308bda172f8a391f35864e41c5b5279090abf4450c86a6b1a30894f88fb46fede432d8eb9158aae23296de7b1ed3cc70f907fd28d1f3da51b5984368218b883fb7d1e3b)))))
(br 176
(pk 0 0 0x0)
(br 120
(pk 5 19 0xd832820d0b807ba316b5dc4817bee705b1d3e3a1ee7591b5277688c20ebf)
(br 224
(pk 9 26 0x3c8b5f7113da16d10b56ca3190cab26ad470df941ffbf24a69a4bffd9ed18d9439c337c33f318860e6fa84473dc93e67c7de9553a4eaaafb8eef25b320d3822db3c6605ade9f518e6e2caa0d0481d95b84fd8866f06955fc72878a4cdb543c2e2d1186cfe5b19fdcad2632c3ec48ed0e8404f79d493b7c1e75ded95c7f408ff3b59e2df163fe50b7cc2b5b7505865edfb71758d4c6516d3c1cbf2dd633db8b8727d51cc5ad9ef7f3091f657701e2de55a23d00acf9d8d782e9e51e389e29f9fa0343174669509858e9f701efa53e2c094089fa2a1497d0e1639469e2df91fcf344458e9d8ca984f5b4ecc358cd235f0785ba8ef724d470cb78d9cfb506cb65a468a3350f34b1d42662dfafd8733e6d45ab7d8d7a7df7370a1a627d334f0ae11f4ffd510ae92fb86e1829d10bbef1dad90d35462f434acccb6fe0e1868c5ecae0fbc87fc47510f74f9f5cc0fad8d7902dae513c03a3e5b790d9a53f51dec0b41f9cc20faeeb98f4f76d4ff0e3a31e8b2ae61166898c2bb80f4ec165507c9e40baa98d3e3d0cca2d52aada98c6bc2b88e58a78633e27bda69118a7a8b6169ba611b07bce880558d4253753f903f4c216f6a5a34dee691b1eefa4f07c7a40ba8b51f41)
(pk 7 22 0x3ca3e8d3595c6b0931c6d57699f715ef6208f489bad8e760ec7a17cd434c2eae70f8249dd9e87791686c7be2cc253dc310c1a5f28ad9c61c02ca17c6bf8fe66a321e6e3908e3805572f8ab1b6f088c4b66943a1)))))))))
(br 82
(br 171
(br 151
(pk 8 24 0x3396eaf1b51ecde1f493a72bcce95f14a5e00f3a7370dff68be7ba30be869ca353a497d2575bbae2f50b8218c2f7061a2bd6eebf88b1bfba5a46919fbb6784457f9bea48b4a2ce77567db9494e0e5b9e8af5e53f8ce7fdabac270b2f9a49fc0e1deeb1f23e57827656d58ff998213b7d1d82f3a7be275a73ac67ee99d7f7ecf732f1f168d2a42e3dade0e33fda41e9e5bd47e60bee7944da3fa53ed4715af038b45edabaa655394ef6e2f3b722c67a757d5633543ff326f1db871fc18b9aed7f9)
(pk 9 29 0x4b5e3b298e1f3db31a31ad79d609bee69d6e922723b9dd2de9a0eec10f734fd96f39d24af89a0fe74cbd2cb53b1f5ff1dcbe6079771d27b1648cdfd84598ceb3d9381f012483ff4ce9e4fb3567c96666f2573de27249d61f3d87bc713e570cfebbe91637bcf6111fa6b6d6f6c70e3adfc92022fc76116f82f3a73a4ceb19e6ffec11793de747a5fe9e09e524355ec898ff691d8b83b75df472f701666e74899debba52573d9bc270dfce8cf4973e38e5b6e2dfb51baeaa0b27999eca4598c027597cce3c164f66f4db13e99d0be39ad636b811b70e89f3a57b1dd44a072093ec66251cfd7da58a92df37711f82fb67d1385d7e845dfba3f37c6f5bfdce2ccd6eca9321d95979d36c6f47d5ce70975197b6eacaf2439e9108be90ee2e0f657f0cd6f678b944417bd19e68f0d9ef7f33c3d3eed4a467b8b0ba8c40d103b8bac2c9ac3a3f7496bc678debbbd98e8738b7f2eeeb65a769))
(br 136
(pk 8 32 0xa12de724f3ff99791f072bca4f3a30e88e65b382c275189e595519d0e19867bf479aa3ed6ed15e53f999e1a6d4625a6b1ed51929f4cef700ff7a82f7b42df7fc8cf8e6d5994744dd229fb89425179ce94f6f12f1cfa798b36f43d45ef923ff165bde77fcb3cccc72f2717dbcadec0872fee2d444e6f7ec63979c7de9d8de5f67f2df767a1e297fcb7c9b03cea53dbcbed73581e12c398fe544ee31e9ca713b031d9e8a53f8f5ee44f33ca94302e68679a44f27a43b990ee7fd841f35f613fd3cdd50f8f21f011a58e4350f06319e697be32875ff5bc8a19ac0ecb8f115a47a8692253cc5db50eb1c694b179fb190be1e3d67f7)
(br 164
(pk 9 26 0xdb7fa4c938634f161be347f08c9ab1b3b8f87abe798fc3e439383bf1686c09d70ffa229a2d35a851af23d3cea3a1eb7862dff6a16bd047f877310fb3d816d4041cc3f9cf3498de5f0f76c591f82d73476e2c4ee767648530cff49acf4d039f7e2010f6de49e708c39e68749a342ee72797d340ef24eda8c5cec2f98b5bc4e073dd1a64db6d47f145bc53fc4edab02f25f5286f33b7fc86695f3632719295731fc64319e60c6b9f48bf6fa727674a09eedab02f61c5af990cbd8f7736c6bb4a4d6b046f3e9ed4e5243f498f344e799338218c7bb55769679bc9339332233118798e676b8670f3d02cad7e3e63efe37bca1f2437c69f44a3163904a5c47e668b4219fb9784f0f90d86db26a1b6c8c79420c63ba69491a663f83c26315e07cddb6e26d9f87efa27b3c864e1fa49dbedc433d010f79c926b24ff8def68f55)
(br 199
(pk 9 28 0x1e9ce3f2dd15e534cfe7d43f374bc887fa64d0f87e9e41ec707c722d179ee6abaeb7bca99461d791714e19d265a1b348719c8dbde44ffa79e45c4a4d2797ff6390bf9525461f3ce18a722e72f93ca6177bd371f0fe29ce759eef3539153c4ab72f2847e4b458d23de67b96ecf6207d0d5549e4868f4979a692c3e0496ecf6229c68ce445296fe68acb059551afb695c83c04c08eb9ceb1bb213cabe88444f29baf62a765a97da6b05adf629b7b3bf627164227e33c68b58e174d14b54ea23eea954e4a3a21123dd51d2bc1c7593aa33c7a194eaa3abe6f2908a6b19a270be281f6a15e8f221ff9846288a46dc9e5ba991a1d170259ca1da82cd5432389a0d439ad0d8e253542e0b16804be5314c1d476c6d97ba9736d4f4a3671bd3b0088e8af60fe0d197566869e7a61d47b2c960eb4a1a85d714e34a272c7c52338f47ff9d17905f0d6dade7bc7478eac381cf3ea447b34e8a851a4b2982c0eaf7da75469ecb207a823ba8a992c5efb5a657a3e68a68f508cb4db6539eb023de751a57bcd0d7cdb3d9028d3fa76e71794a2a8a1b036e48416664a2faaf1)
(br 153
(pk 5 14 0x46f987d4ec750b3a878cb9d212bc877b47bc9d714c695ece92c658f77)
(br 108
(pk 8 21 0xeb0e21ce544897cf321c89d6a7491ebaadece2de3f22414382cbedac846068b6abb94a8c0d2f92c164a0eb4384916645b70d3cb74bf6871291753adbd356b9acbe0b03add5e107a8ae6620978e4eb235eda9bece09cf33f410e88358c243d45e2743c7edd4f0e5bbcdfc4765e239445763e0b146ef6eef58c1c080e33c35ed26a4a3e4928ddc5efd97c169aaf0fda4adece914dbbad7a987ac4e928625112cff3348f3a73166388f38f7c860adee70c18a0ed46346b29a34d2305e49b7714e28046f437b)
(pk 8 28 0x29c1e1d44164b0c5904868137dd525f5948fdbd3945d65631ec3937de5bbdca6323503b50c5bdf4300905dd32c382cf59f68cf353b559c47c74ce934f6f9e5843ae6a7b7049d6ce2076a2d5123e1d05a8dd516e7b7cd44daa76cb77aceb1eb3d05e046651f3298d9fc834ddfcc62cdf07def05805cef28ab3c3ac0afb21ab1679e596eeb7bd14f3f31e513de3d7745eea4366a3502434f0bcc585f58cbbe051db9de514167e1106246deca8d2f9983b2de2fb107c6719fce885de9c883ffb2dfe4b1794f32fdcf240c56e94ea37167b83efd91b8fbe9465ef2ca798a0eaf9ddde43afdb2a28050fb52882cb51d90fce5dd15d619c6f53ddcf3fafda1f748ecbbcd298f5a1dbcc1)))))))
(br 71
(br 151
(pk 9 24 0x11e52bbbea18047d20619bef789c7700d3a8cf7abc609c628feb61ff91d7dd09fa4eb8f36cf3abae4c5f66eb967b7c7707596a751dbc7222927b58be8eb51b6a66b7a4ac5f54e7f5263e9db8b41edb0399f740749f4c397fcbe3fc511748e5248b629638a05776049bba4de33323894e5a77d1d9e8b5e64af104f7c1dd6378eb35e6f9fc47518fde514e610c5e4df6a1a5deff8ce6977e955ce3768ee1a54910cfa46f2589d94d2db509fd7c6dd82b79ad2462c7159bba697774914086440f1eb937370be40a91bc4f622eea42940c3458b27bae7db626b7514c98b4f71a68d8e57a096f0ae2fd88a7a962cc7b99b5436bc18e484576cd398a52444e4bfe5f3ad96b7204fe3fc3fbe64d0633487a03ddc72cdd26ca67db32efe62758f49c1ab87b43a1a177da9245352575eab58e0f75f4a537cbe34e3ecacb1bc4ecae8eecf19bcfae7d70595e4b06defe05fbecfb8eeb8096ecb1fc791e1715f8efd9b56958948bbb4910dff4dabba4e37ad44c1088f6d28f588e68c935b75ab)
(br 135
(pk 7 20 0x3fc50c91a3c7a070966fbd257eb775c365f0c9299a3f1c434cf498e8a071e9be37d9e22c3d49ef4f8ccf5e68745b67b198ca48f7297e3fb2c3334792d0222c78eac8f1f2a3c7ba046f43d774d1492857328cf39268e4245639db0cf3dfa9b633d8e367986e2914e651a2e594ef3c0996250dc369)
(br 123
(pk 8 30 0x878e6eb003fa5e56788e43f3258a63def9ac2b90efc294f33fb9d1e87c99be5aa20906d6ccca4eb8b7c896d6297b911d666bf21ad88b9d25aa3380e739f23c36091bc567ed35a1bdf3dafedc524d490489d7fadf8b5cefab5ca5137cdc759cc4a667b85def438048a4eb3c864b13af8247564867f5c170ae236f1fca5aa7d3b807fb5d704f506d26418786239afd9bb7ca33f424f88baaddf68573dd18cc02273dab)
(br 155
(pk 7 23 0x21bac5a937bccc75a4ce60d99295241b53c1ee0b287b0e2c1c7b78eb6f98e025ae926faa836694994a6f0cda5f5257c17da4efa76fda48cbde7a1ea4c3d9e19a318e3f75dc58d3470ebb9d6339f1bd944e3ac6f1d64e876c74e43aa960bc80ab45)
(br 99
(pk 8 23 0x8639b284e7594e3f51a9205a423e38732de1b2fcc294fcfebfe445ff532435e239907a2b9d65a294cc44777044e37a70902b76549b7866735aeebf51eeaa1ccbe8785ca5057070e6d2297f3ae64eebac399826a97fb61cfad0a2947ce36a7a5f43c397f0e658de57fc87b029c233f3075bd3e79a94f333c79e04a7e9716645f3fadc6648b9a7da76c5b9ef382fc3cf4a573d9e79a4a70b9d0f286cf551bfd8cb377709ac8774f791fa1d73517473cd9e79abc330724b3b6aeaf3461cbdfab99666fd968654547ce43a189d0f147ee8bef2a37f0f4aa663f11068cc23bdf0eabcf75171619e717ee67bd9c8efba73d4728b70cf918d21cc04c6bf7aa253c97ca393680f2ee5f6503aae66eb9e873f6b3726c35962c95931d54cb311773d7ec67adecaeb8c46f222f939ef010bab)
(pk 9 24 0xb69b0d12958f2d4232db4328446cba73b84bf87b797713b2d0d94664846e3ce6634794a47c1e877fd14cab78b54482eb0f43de28a43abdbe5b8d5a7739956c63c35463d6f1ab243842e09118e409f2a443872598236a438f872deeb398d2758eb52adee2e745492bcde34967dbc679d30c646f24e4a9d146f1d4237aff97fc6d4472496f582bad79acefb1196dc58e39bb4bb4c786857478e543f5921b6b9272c26f8ee26633d964a0d88cc7933b8b633fae5ff302365b81fa5968737dd74e16586338cf0d7950a901a49bca8ede15ccdd721e849386732d7129256bc2b9fe9319e77da6afeed5084b7fcb5e3c86b326e5997ae18c43057871ca89455edb3ad97a4cdd70ee0d3a48c069bda7cc1ccc89d25e483ede23a7611f9833fbe2e72dea5b603c34539c6cf7b6e1c231965b49e56f4390729c5d621ddd7f6f3e0d3d2e71475aee2e1cb63484aaec720fb721cd21757977793fe8c436def217927edd64fbcb1d2728cceb7493ab))))))
(br 60
(br 225
(pk 9 29 0xc7d95c15dd67a1eb989d98d811fb74b9c896d94f4e7528af5bd0f75295be05f7fdd25af007912dfd598caf138c132012ee93cb1eb0942366018a331eb29029d805d2a60be9c52c5434ed42b7af85b192f00a7686f63ace66d89cb9a98e091bb8f76f08fda29ec67048d7ea11c5a76c7d056bb9c0e7a7169df51ce1c7b0f79c1f4ec731bcbeca8b1a03d67c17b6d57e3943c6f00b9cfe8a8652a1038d8968abfb1126073dd8ef25afa228f107db53dc9e5b8a1b08c32ffb02ea1b43afde4bea48d0ec86733a83b65bca3728ca444e4b0b24b39b6321aa4771c94396a70d97ede14a4ede861c203a78cf457e57b6a2909289cc1bf2a3b10a61ade1ce8b8b6a1b06c3e58a79296f7103b6a864f2923f310f235fb2c4a738c9e8f7ca408470c733a4258636b13dfdc2b1bf9d3d44e2f2229b3cb1b5c52cc538e6de52bc9601193ac22732f85bb365b6cbfd4f317cfc07cb2ee9639a95310d25c99b6f6bccc3e293596f0e7b90dcb47675bda08b0345b6516b17ede0be259eca4f1983eeb1d21d8e86462f9159fdcfb998dc786f804fef31acf5663dc69954ad71cb6c3986e75088d7755)
(br 203
(br 155
(pk 6 16 0x3986c772045e356cf49b631ef061c562f08dde9c7061f298e87705be2b5521e345570648273d706761e9916f6602008bed26f43)
(pk 9 30 0x328ca5e5551a3cdf355e6077519d895c98d37e79c6888f329afc655766e68e90c3bb80e7f7d51fa3c0287408b1f3299cdf707edaa8de72a844e8d112333a84d6bf639a4ccaf129aa4e390ae08a94751a0e87c9d9bfc597319c945ebf1e8fd3b097cc97943d2951a49f3523ce9cfe250395e37ce70c3d79e04fd9fd1db1f0a7ce1bda5181257bb84f69158804a79cc729f91e6a5dc201190efdcfda3c025f433389c1f23a21fca8f4e3043a3f4388d73484231f0d1aeafb998d857b1f4ecfeb703422eb1ca8ca4d666f345d446e72da1c0e1b46befc48ecbefbb281b2ffd5149fe6d79aa272f0592c3d3f658c87b422891bf075f7e22eed2ce8cff75655430fc3d1b8f0bea5f7011594e454f6c10d5af0ec995b288ccccde8415c965687efb1bcf38f2225e7d845ad577da08c9b5ccea9495cbe08d0a98aba58b2fb4be5547993ce18cec3415efcbefb45911e39c11bcaa2cbf6bf158757e8f1bc592232114b11a9450914347afd88d964b1bcaafb4be674ca192942f33faee36bd2575ae11e391f0cf3325f1b1d6fc4ecacb0e9488c2f4b7da37954bf1b6f))
(br 247
(pk 9 35 0xaca4369d9febe6bd697ad40789df55b55ae2d774d616a7dbee2c8521f6d4ade44ed251e28698e643487c0fc925a288ee719db0c83a421c8cdfac463e57dc1ebcb0f1cc43c3e9359e2cb3a4b2a8e7fb15981a20e29038eb8f2b6928df8da919921e22ed46c3a39afcd503939441df166512917e2d090ef35893b8adb11b88e71a3301e86de1283e75ec425f983ebe1ebad6f32c798f9917d561839b8aee32cc166a8b56b9d6b79ac0ea317c051449b32f5ff19d29dfe8c6303c5e01139559ab58a1beef62358facf2956f1ca1ea4ebddc737112cd2e0a1e872ded6197b6521cbce2eb1e78c51462a90d2d71ecc57fb0be8145db5303d2f73c3449ddc4ead9d658877b519d62f67427cacb310d24f4217834a73ac73378bbab29f315f910d17f046f15d0a8ede17b319e6e786a1cff312b8de5bc1acb1d7fb65bf09e1e06edecadb8f0b287b3a43459b7a58c2f928d6dbf647a1c727b8e6d27b8a0d9e65de4bad1e7b07e199d1cd15e64fb7051ecb468ad4ce0bac8f9633820d31cb23ae187b423db485eb3e1e1eb27da4b828f7ed0d0f46ddc7ba333a6f5cff875d08b5ce6b47818d48a4bc37ab2df94f762295263d47a591)
(br 214
(pk 8 32 0x3795ee0b3a8707c73f38643b7c86beea755358944ea9eec77505838173b716b9a76458e7f05a8c727fa1ecea493db197c22a66c61f1a7ee0db8b1c1dd477a733468bc3253bac7561dece21ed15284eb18f09440d394c25b8b31bf6e238953bf30087b0ecb284976249c78e0a9af896b71643ada89e3422b74797d8e361eb8237bddbca741e2f478050e5f0da18bff72314e49a04f6328d2d88e9db888ceb59e7a37fec3dc386c87274355)
(pk 9 29 0x733c7a3564d55f86c0edb29ded713dd446bc234b38a3f8f82cb79b5a2bf1cdb6e21b09dee0b03b709b53dd4436675bed48ce1b8ec3d6538c39beac6b63df2b3cd0edc2e211304befb8a5b523c7ceb28a998f85e58e3d1d44a4748eca3a3e40385bed6388ea247cce7b89596da82762c8ed458f9648ecfc17a9705fb13a19a47accaa15653c7617bd8c83d525cd596d7c87b3a365633d9ee0f92c7edb43657394f450227f5159181f19550f676476730a575c78a4365b8a12bc99cca9e1b4ecf7f3a8e2be2a3f37ed732051d88e9d907a95ce5109076bf237aa1c362528b2cbeca43b346bcac6de11d98345d50e3163986c4b14e28f90cad6c7ee89f82f3f5bd9c7dcad278e3286b7a34a353589aaa11f86cb69e2de316cd44ce0e450b28d555e15ed4a2739ea0f1826fd3837679ee53f914a568f3991bd4a75259fc585ea759f733c80e371d8590f9ef8e96ce7db1ec5623a2db3f3df0ebac3f2398e070b2d)))))
(br 49
(br 225
(pk 9 27 0x2283da342455f038bf34cdede29e599407b18665f390cce1e2c4be8165a1c78bbcd456932f6cb721ea4eabe20534f4d63f9c8eacf1db519ccb1bd9d5ffeac73591148579633ce9c8ac78690d096becc3e31d9978cc456f16f43d416295321d9d8a652f4d166c4759fd95ef19538de43bc9e90e1f659970c761a3795e316305e5b5278b41617178ca1e5af0e99b1f9e4c65f98de79af8a65ec0c68da87d8eaa47fdc2f21fa9eebfeb12f9d6238de8a86f674cf844537dc574347e2711e676de86441f7dd6c15d4a13ac44ed0575f1988cd362f2c4315e7c359114f1deca1117bde65329d265fb7927e47ba31396334b7b33fe6e05bc84642274fbeab2f3b40ae440e75bcb490e3d4f9b5f3059ecd789ab7f98e4bec718fe70d58beecb0e91cf33d8df1a8a731efbdbc9143e039f8f7b619c6df87e721fcd19a9236c4b7588cdbc3dfb8a5d2b1865bcb786db4fd08d88d3f9fe878dee2d7fc79dbd7dae63dfc8f73d22e5a3c57a29ccf3c0875cdd5efb42e3d179380f0e448abe1f83b0f8521f4f0887b965f9a4b182b87f1c8a34e516bccfdc1735c323)
(br 236
(br 86
(pk 7 20 0xbc5ecb228f2707c3986d8f143f63f519af82c9165b1efc2a87c3b15b1dd53cdafdce2cb70c7dca7b50de3e6d548ea441c7bcbc7b1a1651a86551882d8e9a3abe4a57e5f8b28d50b31c97d976f159d6870b96c6b510737d15ec07293dc47db)
(br 74
(pk 7 23 0x1af67738ade6ad6b82cd667a31cadef22b07f1ca717a21bf4ef24088fc58671d7d53da0fae6e707690c397e2711dd651c7ca2758fc16677b815ce70cf324fcc505cce33d1a883efb918c729d1a7877d0ea7ce92d2572fa3d0f02d4c651a868a555fad82722b7b1f46a285d62360d79cc22695611f3118e4f311c696236179a7ee11e39f7f7c2db47e707)
(pk 9 24 0x158f9e3b07a32040793b4a375b1c9fa21b01fdf28ca7a3e44769fc580ee75b0eaa79f8933bed1e763be6bc3ab46122420e1bf30ae3b1cc36bf7da3bea4bede6391d7d48f8fdef8a3b1c13b16db28d448e2dbc8fca595e6387a388ee8ca21df23cfc8bafca5b51e5ee9acb538363a05d1946eb5177cdaa899ff90877e3b0dad873347435cd4ef373b1c68f44f71cb2870b6a5b49da0e3cd13ac51c36515b2434635e47c5b792396bed4f2da8e652676f51470dcd0d1ce6ea1c2c7291186c1ca2167926ed47323e1b13b77c1c723f67ff62ca20d838f70fed8a30fccdc63474e5b11d1a9d88c25078469a2bb78e7b53ccd79e65633f5827b4f0bdc1478f5d29d9020211aa86bdaa7636048580e25a975b3d470727bb55446aa892e42c75f90ea4473380ea23eece11f9a2d472691ceaed40728ea394a699fa945efed80e13d471b06d8f7daf2ae522aea58ebf65ac1a8e6d44e2e5bee8a7944eba6ed4da9196448689d523e7b8d799cf7f6a53a0451b548c47f6c59148db7087b2729453dd3b6505824df51a899d6f1f)))
(br 203
(pk 9 26 0x478a71f3313b1d771cde49af663f3a8c0fed4ea1b1690255178de19f7c1c0f9ecdf43c5e4b47afcd25239931547a53ca28de5ecbe2ca1a396d9a434a6a9a9738020eacf2462a921530c857796203c4ecfb46aae6b2966f36d46f65a3c96bfb7a847b11a1a930c5bd496f2665cb0e7c58ceee5bc6cbf8667558b27bb132c2b8cf55c0d35a1aea071ae4896656e035571936bd629092465986f7b5ffdce089718d1e37aeecb1391f0d0f3cfcfcddf2763e13ab294ff43cb7c39ef34a1e6b8f21de70cb71b26f391e57735799d3325a1e3794d8887f32dece7a2b33b6f1bd4447e2c270cc3bfe0aedd42b78fe3b0eb988e6a90ef751db3cd263d1bc6957940d8632df18cd68f43ca5625e2b5bc6f5ff58a199c5ef633a9aacc7c8cf34f959ed08c1cfe4096fde3f1212349d387bc5960859b7a1ebf8719d56f62b21cf53ef33fb9db53dd8f8d98f1e7165bbfb9c0e6aa8ed9e70c56695bd0d62a60f0aeee378afcd625cd4bca18cede79991ec318b9abca7da5e8d63a980ea35b8732c8de315dcf61ccafed15ed42d5bc6c725bdac1f2914c37591)
(pk 8 24 0x2de186cd20b37cb1cdd1ec7294b1eb8921d4361b3b43d5f47bdf26437a92598d3c59545e41e15c8c932fb14f996f2c65c3295e446fb91c6768bc8cd8bcb588e65af19ad8464701c6c0f48e49beb129da95669264321b272462dd5d74e10c5494f96e2c5f6929d9947de23296ff89e1b8d1d53be934ed0788e0daa8bdecced29c93e7260631cec50e47ed466bf5219d8af8a57e39c696e32f67991c8d5889d8e5f3d8d81b227246a48de476f))))
(br 203
(br 38
(br 92
(pk 8 32 0xc093ff5623dbb8de2f37cf6531bf267ef2cd250aba70ac65c55e11cf8f46096de5a38a6ea981b3ca63ca27e0f52907af91d94a77ddc25508ccbcbbbc59c50208e7e18af8f3ca1847fb6559efe53a7e760124d7e9d96dc4feb707ca5d64fa4cb6470573f0795e0eadb6320ff241fc58af7547fe229ee1009022313f382329bbe7585aea8efab3983fea2d03beadc1c2a4eab7cfb283b4beac75a73ac9a764e19912b35b9d1a6950beefa0716cf4a57c08739f2dea4f6b549314d8873230c11305817ddce669fe25bd6ecb657d3550cd6e2fe5894c4e865653e7cce7db)
(pk 9 23 0x16f6387ff45757225f588a111b7db946cbf4591f96b9c122f60b28dc465e081d76dbe38fb6f7e29a9ea63c332fdc49bd89ea4362331feafcd50f841ea724989ee2fbd4f352a42861b119a40f34c71aaf6b7ac5577df2139ed07d394eb6b3d6d794af79948c654fe705d18ac4f115fd3bdeef89e29755d63adce2332add34ffccc0bf8579263b4620fe7561cf500d23f32af6e5b0f357918f53e7ac9027b5bb9e765bd4935fc1c933d947f446470af05a42755ac8a43b46730fd6f4d3d8d9460916d4f91fc2255ded36423116e76238fd6e29a902ccdede2bafc72f2e77df8b31ce7eab9d6a70593c58b0e0c1ef35bedc0f37acb84ffea849a7263ad9df3547f52bf046de536e3fc31fc72fa86bdf755bc9a9e0e1bfce4e7b2d08e070c42342012fafc5a0f8feee8481edcebc49e11dece2a663fdce70bdb))
(br 16
(br 103
(pk 9 26 0x1045aa33fca71cfa9a58111f98b7c9b7c3af2af5b89b9e9e6207c87887a2347dcc93770ab716da9c5fdb62bc06f9a7cac6c87a94e2db716566dcde7178567eda9c17b479aa5229b787bb66d8279cb791b881db79eebf3483b6ef78b2fe5f9f58e5b41739fdb734412cf1b1f9fde65b5bcd5539696f0e1ce77ecfdcfac4799fb79025bfcc1d1fb9cb7a5f5137ce3cfdab3d8f7c48f73f16183b679c327cb9d3b9c6cb3c498e9e95dfc3d4f9276f19511a548d1f9cdf4347db83a233acd27e4ac5f50cf67ed59647b291c96c466aade582f751b895e2c8fc6d4754e908b2db9a3dade5a5ffd1b590f750e1e0f0570d7507209a469e08d26f0c4e4079c25bf8856f77337de47bc70e6f3713d1ee354c6d4560e5a6b12f370f5a43d193f95d0951dbe5ba909fcc34abe2cb7c315f380e56e33eeb)
(pk 8 26 0x43c98c83f1fc6a93487f8ecaf34113c1c0733fbe05b1dd68bc83acbda836f3354c83f1be70e6dabac39b9cd346276af09f6bd18de1c203b55b539cb5e4a8e7a518b4bc9f2c9187d5670b4e5e44ad21eb826aed8056f3d9dd758bc5913ab1a4eb42f7d454ee7518cdbfd3f869fab76d5d4650cc712c99aa3546ccdcd5bf36a7315a90af1c4a1faed4d2ddfb6a2c9c85f2452399edd44e1cdfc69358e1f919495dae1f337e24348f4b2b3f8bd6e0106d7c69412b1c3bcc7923ca20f6916cf50f17d38650f3f1a50eb7cb36c0ea22b867a8a4c79b24f7f719526520e096d5f6c403ab58a681a39994b7b152799c8d28d13a4c3e2979b54ca523a51bcdd60395c34b70ea76db07c7320a1cf5e4a779f100f420ef046f436397ede2979589783bb553))
(br 103
(pk 8 29 0x21a3d18c0df34eca7f78afb3dc57fc9f378b7f9c68a64ce29aff3eb31e03c36df709e6feca1bd24feb7209e9b6463a2d24379d089c23ce9e4fb85be658799d561cd4a2bf9c5e538d73542ea20cf80e7a4d3f5bb8b296fb65bdec706deaca1b1137879b71e33aada49f870e2de7b9a4d4df63249a6e2ca1e21f6ba58cf05eb3958aff8593789a36db5bdc4cefcceadecdcfb7e39a1177ceb49b6b786e190e3c0bd687a91bd42bf33a36b1713ce19ed6c4d6b50942b6ae0f3cd62439ea8469270699b7758b2b3b4e4d4b43c3d799bc565e5be1a98ea4e1d0d894bf0da1ae24bb785bfb3cf283aac6656d225b580e697b1a549626986eb)
(pk 9 28 0x7191fafc2386068876bc344f1d2847fd4868ddb1773969432d0eb375daa2bf1781aeadacd792ee315bdd496daafe8cd60fccbb508e8b2c735dd8fa8dfb1a4470ce5e496075234b2a8b6dce1b5bcd62779073f48dd5424a01bb5fe9cb6a168eadea24b508553955c8c3edfa72cb6d546fcd625793e9a45e8f25b6a6b5fd1c8439091564d6e565b00ff5edc4508641d9d704f7d5772b0fe0e4b519ed33bcb58de87a19a450f5393ac34ea169a2fed45ea613c1c365086cced6f20b6d4caa4f6759a257d00f430ec4396d41203a689548b56eea6519a32da1e927bfb99d2c61e5f1657e0da6e73990e6b5e341efd5dda452a64dca4857e8f3564c355a558526ffd89eea76bcbe2f34905b51cc124b35a3cfbe48c9af3e22c73a4b2adbc4b43cb76947fdc399f5486cac461d711cd0b3))))
(br 171
(pk 0 0 0x0)
(br 120
(pk 5 12 0x93b7434f61b388b93cc72d1edf41df73cc3e5314d1)
(br 84
(pk 0 0 0x0)
(br 214
(br 38
(pk 8 30 0x7e4683d4c6754166f8f5d40e39bcc239dbba79b88e138baca477dc5ad8efa7d109f44bbf1b71df2e1f24edc48e297996853a77994f3b11a942de5e924b43d70a18e6fda3cbe5529cf44e517b0f48e4c775ef23d6327c7a0f81ceb715f8d94ae2fa4c1a49cd7d0d5f303b8a94eca752967fbc732881c8c6e7fc81f311c46eb279e2c238757e074d1b14f6f530085aeb1c4f56f3be23acf1bff6fe3bef32788c7ee30e29d9924cdd9a3c8925264e435f24d3c1f29ff65be1c8741eced1792d24f322279a29fb9f71360f6615c17b788ecb23083d991a1bed55c23a77963877c8c744e17182b77511feac45529e4dec5824ba2cb138de6fbba014ecd1d3e2381ca2460b3cdd68710f3f58cfe73a3)
(pk 9 25 0x1fc9f1fafde5d4a409a63a217a4c46f7dd51df39d397d94fc47f51758efa049f9d94eaa338f388a4932d3f9a38b73b711a7c93b0927d111f984e499d745dd7167b1eb77adf4094091f4eedc27e9ccc7e76f2bd34e3078fc2f7b139d6a505a9083bbac7c1f3db8b2bc4e4f4ece2eb7996c7eb7871c526af756970526878deb3c8cccb679c7864bc23551499bac39a3de69635473754853e4f071d69f8ec2fd38bd078fceb529c4122359e3f7745e530e3cdc5fb6aadefe51279a3858a4734785df446e23a27dece36fb738a3d26758bca75511a3f461fe19acd1d35c59ec33feff6f13a764f1fa3c759e227bd653e578d866ee9190789ca7f3075d6012f8d8f797d110c74b6a403f74f6901eaa1683a37d88c12b775c0faafbe0a467fc6cf5df4ed8f8def790d47cc4b232defe68fdc20c44a39333d11bcdac5b49bce8c7be7bfb16c1deba42df0ef87a2b969cca251f3e3b5))
(br 108
(pk 7 20 0x7ec726ba2fb4222bce4aa2e2de447a6ba12de3a46a2afd7fc9cb7ad942bf5f28edc23fb84549960e0b80e447a35c794c8ab622d1f229bf17d5542cc57beef38e1ae89547a47c2b8257e5b55c7235abd42070ec7dc52461a11e5c3044a6b7e38cf5dd1a189e91aaa92bbed430eb9f1facf43b4bd8ccfdc34f6fb40e51658b8cc9cd62c8f7bd8ecd)
(pk 9 28 0x39cfe7f072583e7b2fa3caa9bd4f309431df1703e7bc72dcca0e2b82c2279bfdf8a1f3f7cb73fa09e6413f0f79b862457e66e1db703eaa414319e396e7e0ba301ca6410b9ac3a3f2aee71fb230d0bd133bf707feabf519d641daaea15b0e81ca21d16c1daa03a7b316e66cab60b038b49e47ec43f513046a8749ef68cd973e438d33e2d50fd520cc47af98b21d0a6a50e98d8fe4e7279c1a337cbe7b209ce03c3a93bbc59e6d50efa795eab82c5e6aadbc8ef8228d930767b7cc57fbe8926bb8e90cd33e29de6a40ecaf79ed1abb927ceaaea8fef7b4728a6a3caa3d792fac416865322dbb1cf6756a91c28fcc1c5ff58f99e7269f3494a8da21eb8f43ca75f009e70e04f47e669294be3d05bac46315cf39dafb1dfe2c03cf8f4742953ba21d238eb7f453984685d8ea76b2f7df7164f6e70711de4190efd56379a1d6ea707d7e073f2fd046c5398e7eb85e61b4380fb161d2bd6ac610f67b39db9ca48243c67ee4781cbe225a1cd8fe4397f27651c3f25bcc3148487e4ee887c539772f3fcaae74ed0e37b2c1e3549f6f048efabceeec663c7b2d6784fc7754bec4f238641f3fa1bed0488e17f319f9a323)))))))))))))
(br 125
(br 119
(pk 9 29 0x2dafc169134c35efab41daae4f2ddee39638e6d37d6c88c2dfa7f8de5b2a1ee8a54eaf16d908d9b1d6e313d84f2ab98d90d8eac4113b590334f05824a91d11448c8fcec46df998b4f7eb8361bcb4adb2663de70466b345150c2b86d6e0693e3ca2663d11e44f65a9db1c364f05b74fc92b758a3c46d60afc7fab16cbae1734adfa8968f0350d2b2783b6c97cf6ea6b6a91e2d433d973512789c27bdc16755ef9ac86c79f4c5d4ab9c126e9f8445cb77f2dddf1d04350e3c628a8d3d81af33f22755625f75279aa6b05b0812bdccd59851e333d8d8eb9ed6c1261539d50ae542de73da065ed9a29fdcead436e8dd1ccacb61b049a46ee385af7ef84e374624fa765468e61b3488b9c74739d65a7b473fa77d887b3115f8c8f56cdd0afafa646b58fef3c0a4a3c3a7b4d34466358da5ed4616c9586d3b738243dc6c060586c2b9fdd7399d72bc06e756d904b34790e492cd628b325199ee2e2bea1ae36fc75f78255a863580d5b9d14733be7d2d539ced1ca74f15f987ef6b6a7bf444f6d45add1ee0b1f8de3f9)
(br 123
(pk 8 26 0x155ebae7347a4b293cb7c69ec1c471298430b4c1d1a25562b172fc860e2b8f7c885d344ad91cde606a357e2a485988eabfd1255e15d2163ef7db2d373800f65c4acf6a393da18d83365cab54561539f5cc2da8cc5c721ff3da7fa24688f2d335122cdd7f6e75c4526b7a4905576c95e250b688259b85d6e1155dd767d89598cff66ead3e1bad1aa7f86d2cca567b65d244853e936cb495e2ab5d2490c79ec606dc121c2a3f69aaeb910b8080f394dea1dd2d155b9fec09991eb78aad7699ed0c9e364b14fcf212350c1db67ae25bda0e7b8597e759fd6e691cb2a68758bab451aa96d32345701fa9edacab87ffd669334fae86b7824d64bf211cccf6d9354727d750b114785)
(br 177
(pk 7 24 0x4f2ae8a2ed93dc0bc3174413d13f5796cf7cd6586d8e8635436e2ad517f21a1b43dbab66306c5efd96d3412cc64b65bdec0bfd153e455aac2e879a47e33d940ec73ac960b334d452797c0d15c269156a2b73485d97d57e16f90c88f2e6b)
(br 155
(pk 9 27 0xc7369ae6eaca5f6866faf42f0da9d581ce8999f0227ea264aaf237af4df6d48e1911d3fdc21b5f963d2f86f433bf0e17a1dd53ebd5b8f4be6aaafc4578e6030dbba379265e0dba61d940d913d0473a8c627582551bd07bdfcf034935f2ee3de4fc23897dff1a1a59bc8288cf8b797ba9e6347a0b1697d8f98c057134835f43f22ee173d572fb4dd62b3f09cdd76d57fdb2e2b711013e15b99e38aaacfa5be407c6319a695fec1d85bb7b9e0b01977071fb897934303d4ed1895b315fd698945bea8c7b19817be069e94e5b6d5b25af1fbab8f919ba9382f6c63f3a83b31e95b48299088dffb0ca8f21d1ccb5e25159163b8b8264d20a3a4ae50dadc230e438e726539bc3f865f4565af4cf09a659ba85e09375c5f68fd6e3d225f5e8448bd4de2e735fe1bc287b6083b55cf7bc83b5cd6086d0edab8a4d551a1987240680dc734b5819f2437bc22759eff456606b2d7a873b)
(br 212
(pk 7 23 0x199156e7fe97de6397ecfb14877f35b2bfd7fca32611de926276d5dd1ccfecb738f53e92e9b78d52fc8d3e66517faf4123f308a27fdff5c3fb71ff5a4fb4911148dcee7b882cd6bd498abf6b7ec65dd2cb70b1a9ad34375)
(br 87
(pk 6 27 0x144fe6b2a98cc245b2ad3dde40e6b65d8ef0a1e69455b8d239fd5e814cd6f358fc0e694fb2aafca23f56955976397d7e077927d9a56ed32782cf7c55bcc85c9639)
(br 79
(pk 7 27 0x5f82f6f5da4b01e8824075f8fd6c9e5be48c3141dab457df9a47e7fa1aefb45491725ba4c20720f1185ac35f1cb8901e2e4f035d24b309eefa2d2522855fa0eeb985982c69f57f95a69ac743)
(br 71
(pk 6 23 0x3298aed22fb5e4be92c727ade339acba1e34fd07ab79178619540b7a355b55bd972797de433c4120eca397fcaa0d10c936f4841dbed189a5355b882c9e5f759ad7e4b)
(br 169
(pk 6 23 0x71ce70a49af073937f5e96fca378737f93ec8855a44e1682b2f963ac35f6f3489df45c9ef25f0ab95b79fc9ef2273ff3727083435e16237857e4b)
(br 163
(pk 9 29 0x2fcd20b1cc5ecfb7ec4e611f57f9ba9dacfb3c3155a692a33717bcc17ebfbae05ab96c121fdbb6a4b3e968943f86dc5a2866253ded72a0ded43a747f7d6e655ae6669658e67e67df39ce17e9935a4c3f89ccafce6107187c824b6b716c0dbaac3b528df93e1b8a13c1d57309fc120b5b96c1d3f795f89e5beaefa364915c15e2865573fa4824a37ed52a19db851702f128bf6dab02092d92c7e4dc0e920fe67ee3ebf5bcd6e293d8c2513ee1e168e6235ae57443a1730847c4ebdb9ce39ad9fdcf2a871186cac3a239842badcf3dab332cce95cb786cb7f3a59ce2a5db7e5bdfc368779959885b66365a437e2343ad76c6bd43dce9b9ce7f055ea42578f8544ef32b3f16eb4a24bca6d5455a2d1faddfb28cfaf50f148a315ffda3fc366a8c518caccd6f30ad743c17e85a36a464b4508ca38b5ee189cd947ee72284b491)
(pk 8 33 0x5d9ab446095dc4fee71c10c668b54599fd0d30b6ac7199473dcc709715baae0579aabf5ce0b74cfbefbb787bf693463949abb89cde5bc2d579fceb73d0ea571af33b2165118fcff0549ad242f7d8e7b8ab88b42a7ee7b4ab5fa2910e700d84ce8678f5a4aadc2bf6b641558ccde0fed7276631d63dcb3fde10c99c943d8e44be1727bcaffe866b74412513128ed47f3594f716dc412dae3b64b7b741559371d62ddbd275a18b4807320c65af55c16366319e4dd6eadfa5be48626f43c9aff0c4693dcb228af2bfa769f41daa87ed57e83b068313f0fedc3fe2517f96f928a4f03b2e9af2bf2a81af0a1f9b80a16ada1ef082cf4be4f035e6f4966b)))))))))))
(br 153
(br 155
(br 187
(pk 8 32 0x1d6eed96606b1dfe53861cdd99ddf7f52af26fb82657a3b85c6f698d783b6c65f0f59e85aece8c0ed312be9aacc6176519f733de023c3c47519374c2172f8f5c59958b011dca8318e854b4d8ddd5e8ee6fbcc99ef0fe8eb4667bcc850caf084ca80c6f2fb3fd85f6c6e2cd6bab5fb1bec102a4dfb2e6ff8702bd5df6cc60b18968c2ef23d653bec089d6e0a3fee633e343eab3750579b98d8e92dc296b8a8c643dfdc3)
(pk 9 29 0x18e5ae29386caad59ee90b44c2aed90b89b2a4d8e7b957d4d790f8130ec2c17252dc542e14179f04e340a65d43f65467ab055dd73cca6bd5bc94fb197c0d9303e1d8ff8d0053ec0bd46d5c4af787f65606be805d4cb31813dc4981eeee2ebb6aad63ae65f5b16c040fbda710397d1f0ce52e633751dc4ead1bdefb2dddc5cf8673e7a54ce03388543fbcfaea8d17cff661fb382cec8d3ae658efd92602cf9fb0af2695fe1eb9ba31992a53b591ff3b1bd9b6324d7c56938715808bf0de68c28fa8ae9db528e398f0d70406e781da30bb1dc11380dcf20addb5ee8cf1d264776d72950af6ab1e9de1205cf5baae516f8b7345667b6ae24fe52a138bb6370599079e8de49af84f0e3303b3202098d8ce950bae6e09d3fb0db2a1c6f2f928275a19da77484c03c7468d7ae615dc11bc4e5417877be5f00b9e670dfd17e776f))
(br 119
(pk 8 32 0x11e29caa1b3a9e304ce3bd17750ee7fed944c62ea1763e1f85f9c2d51db34ce4f71981c226ea7f8e337f1fb8609e9af55a1763bdf0e9ac8c5ce0af976a21b0c879d2702bb31ff918e66314364db6ea6aa8e687ff4da9ee392d8ee862adb4d14eda8ee52af8e8b746f7c2b671e23f7e7d09bca6f51fcd56dbf63d69616bed69f441e6773fe97de7f67ee3cc24794f0e8cb635e13753f3216c570ff1cafc33a680f7d21fd521feca57dab5c18c1766bd73ab5487e09cfcccf36bd119fea76c081b3f354cebf9f16e1c21e8feb6abf28b2993386de5217b832cf1f799ce962b7f6c7d48b5c9c9613518f7cafe2b5e6ea7f33a7c537f450e12156d4fe721e6a416a2277b8557e7eb5db1b9c7213db8d)
(pk 9 22 0x198fb736c69313ac179db84cb7673cc2e2dd49984df59cd7813ef1c9d56e4317a308d95424f0ec67478ab6319c9c1da8db233df7f619ce44e33dbed846118474ebfbb4ac7ef47b9e03152eddb33867db650ea8cee79bdca31da29c5bce928f3f99da6cca7b70ff6f42640199c160947b8b59e4fb168ee79c3b751b641d801b7323950ad8db250bbf6270eaddd4cf88a3e62af79941c06ed8558f9f85594c9ef75271bd662c3f9d72af709c7fdf558f81cdeb09ba38e97f9864d19b5195103b6ce47f0ffa8d8f7c647217add733d98f9c39fbf49d97791899e674727728e4c9313b30e53ce8f44c08ff947becf327bdc4f288e57f6cc0df9e6e73cdee3f320de4ef31905a7d3b77da49fead1f849b50f49cfee2138d9fe13a8feab47b94ed812cbab5dd391c78be79b573cf779e514a8cfc9f13d132c92a2e6505dfccd7e32672ed2b72d19f436f7f3cfa4e118b7a96eb609febcfcb88500e5ae27bfcfc4e872a5284f3b205ce676c7fb8d)))
(br 174
(br 172
(br 98
(pk 8 20 0x4e75920379b3a09d5de92ceb82be95b31bab8b1991c3a65210cb1c3a1b66329128d78283e440a56539602a1c9d623d25b2d734ee340a0ed09aca494ad8ab462c70c4268ec283e6f822df7750eb6be9d59778f258155b964395f1a5dd628d07e77948d1732a1f58bcc1425c40f95ab41b9c2327854a6f9210369d0ecbdb0cf03614ca42db5119d65d0915f92dd47ee2ad3594a6e2b0982da6158d26f6f)
(pk 9 29 0x151d29e7ff746a42fab141e55c621714e54ad6b92e88a3862385b169082cac78e0e11024fd576c9b64f522382c4a1ffdf7c52bf842b8120d25870a7683c3e0246235e0f910e17d01d3c74f7cfba7e994481e5106bdf6988827c82d4751b8a1c496a813e4ee8a81a92137162389cf38fdd6dd11e1ee9f91a0e0342cf3ef998e70851c1f45b64dd95c476f80e36299dd630f3ef20f675d24dfbb58c3b4609e6708f7b8441e01af7fed96270ed48492385c5f753bac679ff004d1787ba9c283c533b05b6eb1b281e4ed3df0e15a368f1295c52b83d386adae3a4b65cca7e5191cf0baa58fbc06988547096f2de0d097160383f8e58825464e13c1bb60263c7a9bc4fb92c441f58a0ff7e3b3c93c2f470560f1dbcd58cdc20fab436eb1f73f26f95f87e1f87d975e92c4e32f2bf7d3dff73470497fe623d13ef9631feebf0714ff73aa16518060f77158b336f01c0f9ca4be93872c68a792cb26f3b2a387521497169da0f11c9e361d6223a14bf07c943247846ee6ba225050591be48dbfe2af))
(br 177
(pk 8 24 0x2935a1e0fe560418d7703f5a23243cf5ea1ceb0dc909c1bb769146cc281611b29a44e1f057bc97e4e7b377bcf7259d6dc1c56c943e900c1535771d58a055223cb34cc4a2329f9529437c0be79556365e0f4d0fd2c7557f95c51289cc0d0d9c27f3edc4b7586d6f0399032ce8de50c8e490aa49fed847c40b6510f6048c43e2997132b44cb3465935a32fbca51fb2ac0baadfa55a64d30eb483f3273114fc12920b0394b2126b2c380e3f6053464069e1163a2936490f661334f3c8acb007953dd21432498a36450fc4c538e321b39e6719e870db4994292f6c8a75e06399ad620a8787f7)
(br 187
(br 62
(pk 9 27 0xa35fa85b6277dbd1ce9c5e66e2323d5dceb01946037b29f2c0ff9a34b9b1d1a87ab5b62350bcca402bf196631b1ed5b6f1ec7bb717c0de62f1cafc236f7ec9a640286ad1ef2826cbb66546ab0bef7c47b9197e5fd11efab6ccb34bf6b19a89e94877ee1f88d46cafae78a6ddd45e6dc69d5ec6505b9ea73f1d31c5e87a6b30f7db1b0f950bebd15c01e3b9aa51918cdf6bcd481f32db5dd7689f653d40156098e1508f76f08efca39a11e2cb3af7563b2cce656675e7958e61b06e2b6cf715a94dfbe996e11afaae3f3d86d211f72328c57128de9db2ccc471cd14f61b07e2bdb89827b67bba9d4cf88cdf75233bb96ebbb6d2109a1a8c9e3929fa4842635e37a8cd5359333588d5a447b1efaddbb20d6673356454211eaa34d6cafc723984cd52de348a37627997c3fc0c02378e4555a5f450ea9c4e579f5975bae52aecc26e245233d85)
(br 55
(br 98
(pk 7 22 0x13f1de6bb5777175588adad7e65bd4682b976c7863628ca678e0fbd847e8f68ab129329fd697eea64f7c077d521d718635848cc8fa36420aeca7df8898a51afb88b885dd4af3d85)
(pk 9 28 0x279470b94a29eb3467528f3cccd1e9c7a9d8a83cd5128d98740723468461f054f2913c39ff0b0d82b2d5a3e4908e1e8e28a7bda0d89c160382de613a31470e123e6b27b5e4067ac9af13c1bf2f729c46f33328cec24150742a47d1c367dd58a3e8e1f4f13fc8f4fca7153a4fcf593a503db27b5c5bc82870dcc63d189e0ef2ce238aab473297ec125f8ecfb8ac1d6209a73eabbe294fb051fe7b7b8674e7b0507de74ca76713de54eb98e94e4e1f89c8efdf1b08ea3b161fa9fcceb028ac53a4f6f2a21d1aaeb3c87c398487f1a0b3ba8e09afd142a0e1b11cf7290573f6ca2908247e237be40f051af0581cce47c47e20e813a3510bfe8e4e7c683f235cc7a1f0ce8d4577d33df1b01ec4a2a3560e91c07db28d47c80683b1dd7a685c4a28e0b0ebcb4db63ac8f51c1d0a5fdbd3c1d52038e1bed785f97d1a8a2f15191f97da0f28f90dbceb1b8b288e1e8e7935e5115a8e1fb4d44a546390ebdc470776d948fb7098e3f279f70fee646791b0e4cc1dc43f359f767d42363beebe7dd581f1974df996342bd3b10c95a347219fd6de0e9d55af3119f733441d7ba182fc4a74356458d0fc037b45ca7d7dcacbe320e53a8dbc6bb12a330aaf))
(pk 9 30 0x11a44cccbe4466cc85f4725ba3e40f278cef70af230e9cf7d4f3dc4fb7048af337919dbb708e2cd03e8c2b3dc8dbc4f2ae15a6b1710cf94ee320908f21118e4ce847b2b2cb0b88c475b9630df6beadea1133cc121353ed95a5470f6dd5ba8e6e2d911d10a76b86e252b7b8b01f017dd9946641732c4da68635e2f5bb8bd883e8adcad9de52c5d4a4ad441f3dcceeb7be7175238a55a7878c5198501f710545347a7233c9481c5eb12b3dc723287afc7ee2ad051b03ee98d19afa35b6ea56ca32ad01a9cf69e5389e1fa31af28d1f0e10d8ccf656438481e47c477bb89b8411f475476a8123a20793fc8d627744fcfa3ae2075bd5e69d89dd0a7914b4d3dc58709ee578751a1af076df3c4f038d62666320ab7db950b29c667917653fdec7b039dc721994f93eb36e47d4635e5b99c5db6bf0f8653b058ee14b782e772dc3e261987d6ee20a22123c8b8424fde6faa11e93c0ee20a1b11c8c56328399fa82b8948f66bc13db4d430874e66e7f857e4629f288d34127b88ee2ad73db7e62f01c6c2f8bf7c7)))
(br 192
(br 155
(pk 9 21 0x5ba8ec4b103b4baa35ef9ee2e61fc704f6cdb3d0d8c4690bf905d8e5e9a621d0e11cc2ed96391f09904471e80ef706fc8d3d546440b79091a4446780c7bc44f13e35d5a6cc601188268d0fbee189102c283983baa69901c651a315f60c504f43541d9b84c146cc71cc58b14711c1227050eb8b9e1b06dee9df93ae7dc4cbb9937cd61af2251f5b7663fc748bf2e5f15937c6b4c501f773301e68c767e4c827c6ddca2be678ac0cf20bafc32edfb8263644d5bfb469add45e79321f07719fa7a04c3e00a1a7bc8eebb8cf17f0465eb1981e0b1ee6437546333705732fb8bee6b1bcc4b71043e2f1af0490db9bc99d66133c207eaa346913f3c2198cf51e758e560313916984c51aaff42e2546998a347972dc4cc731e8e680e2f3998e7be5704c2423b60eab7c8d51aaf71b39e066465dc130595346feb6f)
(br 163
(pk 9 31 0x32efb9d7fa850f3a4c9a5e6b051db8b651dc2e9178d96f2fb0239970cec6b3f17ff6873f7e121d1df749c1ce533a9d858084fa27ba4ed2e17741da8e3bba388e090c7c9d5798ffde2deee11b0396f7acbba03d18e2fe858220eeb23fe781213adc7fe13c23f0dbc9ee83dcf1df3acb82c51f4fc0ef2fd958741f2743fc23bba45eee8075f93990fcf70be5ccb9ef3287a0f79b79e1013c8d98151b728da4a3e609c02f75be5302f211defcf28f160d85197036b773e777eb7a841669f0c5cdc1d01309a24e0705b9eb765c17881bcfc243a02dee2565c3aa14f0503e22238d96fc40fb63fc4e39841f94ff3f138e7461fbeb8b653164ec04093dedc1e89d47ef7160134ae114707c519adec47ff984f6f33a7bfcd97717b679a28536cd652e03dcf454ecf3faa6dd4734711ccc197b8766ddbc3f393542e13f5bd629e6d8e84c62ca502858d9447335f141)
(pk 9 27 0x2dc3f0f8957dcf01c3774d6b12922b303f0f04fa7eeea1ef017f9dcfb857d508ff230cd537d7fd5adb19fdccba188d5ae9fd81d35c4fda9db2cbb9e035184fc96fd4662e17dfd5af0eefa4433ebcd78a2cc8e2fb11d6e7bcf46bc4e5f868757ba1aa33f6386dc40e0b0bb2e35eb73fd34cefce26755a272d78ef45b6239289e6622ad0eb6c2be1f10d8529dc6ee6571a15bcc84ef30d9aca47222fd8fd35440ef91fa1e1f456db881d735bdd2fb9783f2e60a01d37b83f3150db82c4f6605508fcf7278e89e3615e620ee23fc83def65b9d10bc4123b65381d4668378987462eafa09e52df1c3f56990576627a90ccd0ffc945e4a27a445f5bed9078879da7eb7501ee78deeb998bc02f7328bf0fcc32361f0d70dcf6d97c260304dd4fca20251cd29d4ba45e17a8cd28603220a4d3bb0de58e64ce9a6d2cfee0d346d62f04edc447b83bc2fa1152290a6533707a11a6686ec439f461966437b8ed7adfa9ac9b0d1e7462e2511ca747c0615c265681c6d0e44e943d316e2533538058ed333c2c653b4c36033300b3a72db0cf33f25f663b7ab)))
(br 119
(pk 7 16 0xdab4b9ab1e915f9d6f32f91a6ba29a21dac4c75f3a75e18cf1a8a2f43c367e0e71a960e7455a8d73d6e1b3acc945e48cd3565f43f3b5e62b35e19f204d5d886bc2c5f4b0d7bfccc033baad3b33b721cf3f2b9ac4bd14e98da3)
(pk 9 27 0xeb330a237841de1c14371a3ac2d8e1dc7af377eccb5f19644eb4386fa4110a061cca266c719e465e06df4733d3760635fb1dceb018942327ac53b7d0a11bbee8815bd6c7172848a0ab7d8d68eb05f31ab08a59e1d916eb16dbca8c626781c161d09bc2691cd45fb1f8622e232b25e98062386753482e359186f087e39c691acc6b2f055bdef3a56692ffdee2ca23276829aa27be293bbd51bcd4e75b6406d3028ebf3019e15796454ee3b6387b0c17b375d0cf245f5d59d050fc67a38d7b1599a286d1a2f00d421581b12fc0e41513aaf31fb6c476387446e258dba5bfc519af6c9465191d0c442b882247db67681d454e01fc2a156b893de4366973d6bc5f112f3c93db6e2077d515bc5c7da31151710391814cdd2fa5f0bbf63e95b3604a50eb65964b56d1db823a8d9ab50dc5b63b85865f094a8c61b7be03bb947cf3f1d2ef9370502a8eee11ad37dcf294362948e03edb88af597d9f8759c5a5fb2d7adf77430338b19d1f2294eef6519e7976d9d7b7bf1448c77ca523c699))))))
(br 97
(br 209
(br 135
(br 161
(pk 5 16 0x21a07d23d647af8c87436a743d7a1e928e629a29785f7ff3366ff84a7743)
(pk 9 30 0x11e810fa7dba38bdd2320931fee80f6e71614465834627ded492dbb981488467751651ae1a26c7a18ee3d5177465d2a6435445b14e9158b57a323be9a8b282ca7e11961a9a30ab23c1aa28ad374702d192415141dbae5f56a8c2e3d79698e4ee2bee91e12490fa911e52e03df55608162dbbbaf7ab676159277d1e28bd51cadf55737848bef516ca1e3d7486d58ddd190eb312886adeeac16d960c795a14b71b23d9b28371457bbaa64791f24e2d5ab4450fe790cee542f90d6cf3dd5dc93d406ac2aa643c7c669e2061c9b96fb69d8adee90d6cf486730897a2b28caf477a7148528114cd5668e2ba8e2bad478adac260ed9412fef4d0f00eade10982d950f49a1b0c25321ae1b2443ed94a0b2db4c2632bf7151881068521a0aa614f3502f34797c15948c2d0cf6ea42054bae0d21b24faabe230ed12ddb69a6b0983ef3792d86c5724872313ecb49abe21898511fcbd1c2547907854d2fa49dc3cba3ab07606fec64a6c7c366743b311f2c1f317af4a6878a3cde8140bb71e2f3a3cd490ce150d7751ab081d3666d9591e7bf85e14e3d932fa194ce9d33a8994fe46b29bcf3d5a48165e54b73ba76bd457b))
(br 155
(pk 9 31 0x2f804399e8ef0e1e8d8eb562b5283d92060f55f50f7c8771795b2dbc618a0bd4a9a83c679858fa1bc9fe1b7bcdf4ed95d28a3b807c27be4ca65f6b73fcd8b86c0b3a4dc56be6d4f45366ca12bc8c0f604be0aeab6924e17b7c27b7a1d7a9da68cf1ddd28a01a756867262fbe9ad2c617018cf922507d7fc9b802777be0aeb86c39f5138d8c77792c193a7168cf3c958fba40a0f16afb37d7aa07e3b3bb9d59e14cc58730e7464d1d9279df79dd0316eddcf11f3d0d9dd2e72653872cf0dba5a41316fc855628c7a7e26c9d38bf6e87004ee4d12a1d6fd4528515819375ff0d92c6664e00dbcd2ca8bd7ac933c8480c0d13a1c9f6eaa35bcd635e6926eca8a442b0fb2a4a2a1c02efb03412ac66f94fd2691cc4fa326e3f03f811dde6196e2f898281d94d29206a8c1711864dd1477ad14e3d1ce4cd29631a4cf7d1129c730afd87b0c0d299371dcbe928aff159a4a623b39f90393c0b1439c3b28ee14c53bff736c6021ce48f080b2b3b6f2f2a0be49599)
(br 151
(pk 9 27 0x616724c29f70233c230d43c0fbfc67b78ae1b28af59e80724329a23b32732bec385700c7349501e3d19e87b2a1fdee924a58ac39978571ef921d60902027936a310b83e4eb7c538a4d15e48a156f7499cec775440c0e2b6731f3d0f5d4150253f48cedd0f5ed158c989b16eb29c67bd776e6b3c9a7fb4d258f92dfb26ebe53f470beadf61ca205a72f3a44595240243a6f6f3c91f29ce63d6935bdef4399e04f25f058afe3635cc7acbefa1707ceb5dca751a6ab0ac97b30bd370c97d8f5e042f924e4352c17d3b2a764bf78bdb9c38aedee90ae015790789bc5df640818ccbe322f1cdb618bf783e927e3ab32709dd66d85e4e8b18f524fe6eab1c74d3b656d852ee52a2b8db86f9fe29056e398f59762c671d3f6582be39a4aee4d567f19939079a7b614e789c77b78a55e82911fe1c38fe398bd2c6922f83844c5bc381046893c9315774b8f2ff96f23caecf0cd5f168a7f85f25b6ca4dc5c17fb449ab3928ff66526e1f24910cc057743dd786ba5f50c4081794289b9dc47f3cfeeea9defa03c269f9cd4ee943c775dd7c2b2fd1b495)
(br 161
(pk 4 12 0x51118aebe251cc650c7adb0bc74a4d2bd)
(br 165
(pk 7 21 0x512a1ae21912f92fbf7c3e194f271c916cb8b3737473c58cf56ba433ca428040a7ffd8471f1ff6c0abe436dc3ab36d5aa31cc3b414324e4d232926ec7c7e055b4565ea07096dfa76058f)
(pk 9 30 0x673fcb781db78aea2614d29d488c5c6133aaf3392867b7b74436dd47a5b251a8a1903f4cfda4d696f3b99ddb14bcadc4657b49a67933929905bb62be75632b3f876db47a4c2dfda762a17b6ec15686648648ae76e2de85ee5f85f14feeeab444acb2f9075021426bc2d22320ec62d595ee20b1cde4269db2c30cb4e8ca343230eb22a429341db7a896dcf1fcd2ce33ed9c8f7bc951dccec7db63204f38e9f7b1f434386d5b1e0b9396e7a7e1385b4f5cc730a3336d3ccb1f2689cfc9badeca8bd4792d19d34c2b5c4ada9fb23698b5e40d2266b7affe83b990123ca2664f02bc78f526871cdd57df6b3aeea9c8be6c7c67346648be4e47ed8732fb9e2f6d9488dfe3fcf339fd0c91158b4630bad77da5af19927f9dc0aebe8f8623dfb935a750e9284ecdc0ec33fb9e0147d699960c908d24ee1fbee3e67488c43f33933ccd09c46e2fed3aea30efe43a21c2633f3df47913a7a993c292931119cc84f6c6727895d5e4015656e00ed8d644463f17561f))))))
(br 188
(br 135
(pk 8 26 0x1ac3e23796515ef34634b5ab2193ef49a446b6702818acf2556e0343d48d77e169a414a56750f74ab4f4f0b305cc095532b534bc1715cd8724afce608bc9ed716c7c9ecb76af4c9b607ef4ee493317844c94a40b8b4380c778a2f42587e65f9d9941b15f9da03793c97a1cbb56d59e14d3b81628bb7c995f95a327a54722dbe7037d2bfe8a12deb6c652c7be8ba7f6bd652d9b6786c1d30f737d88ab6041420edf9b3abf32c3c9b94c531a5b5169e9b3257a1ebfc7fe742d230c860b4465386e943c6d79e951d2a356676f668ccf6846f4c887ea232dbc86d26bbbf6bf15511e9dc5f0976dfb4b1364de17bcd2f36750f26e0a0518edaf4cd7e5efe05b6e75664dd5a92f254d6ce9b19ea1d153b5e8ee037b)
(br 105
(pk 5 14 0x358b7abaefd828040f9e814bdc44673d085d6f33)
(br 151
(pk 9 25 0x1e67117b2a682e0ead81579daf453ccac8266daa8a28b858115fc5b52f3987b2f0a2bde6b9959dfb7219e87d5647acba3e0fbcd47ba1d76c99bd9774fb1988f49d6dc2e7d74d0ab0885ccdd5356f4edef7d1e9ccfaebccfcd0c66159edf781a35bdec247286f3052f8b5d47a476ac82207a41ee043ee78ac8bdd286b2eea0a569db6b6e204bef0dcd14cc7ecbc40dbc784bded3b4309e5ead351414014315ce23dd196f3b9022fdcc7e4d0f93cc116ead6f0afd55e5418729fb6c816d5462be4c560e33dcd44eedb98f95af4573cf023a839cc33ab667b2f404565432f329338571c8655dbca38b241997a0f09eeee95640b9e3997d9dd6f8fa4f6f0ae869d804b73d2fa287b81031ef565f1ecbd0e1c7bd9c3dc08cfe6430705cad027d665be5102d251addc5b57985c62c557d87a143d0577456e67ec56d2f3052f38b4ce93dbd1ed33aed582e915cd15dbd957c5eaf96f2f877f)
(br 155
(pk 8 31 0x91687467b6a5b0dab15ae17d337068be16ce8049e79035feeebaa2a48d8cb4c85a1b3d0b41619eafa4fb77ddbcb707d0c012c593734959219ea4e98ebfd65c160fb644aea5668ca8037a1e80156a317dcc7703f607a285295098f4b66b2b73fd0d12d128dbc2b3b75339d603deb585eb70a0aff088682abcbc71cdc7324c056c3651fa2b39d00be4be284b24a9e15f0cb49473b33a1cfa7acc499796079f4b797f842adf1f9fe5f675bc991e85ebebd0f618eb6b4919b90f4ee617128c93cff04c3e3287dc7c8b9e6ebfead37fa8eb08dbded21fd1d6133b973bd1e85bfdaf8eb0aac5eec70e4e2ddd4b6e213337d05564dc773c2b7b7a1c653b4541e6f8047a5f03)
(pk 9 29 0x1d65d97f6bcaf7d09bc99c2f0b5189e578f45213b713d46136d56ca30b2dc3b28fc8bc51bab6f01618ee2f05adc73c40e433f09c14724f3f83b1dcff5bd9ca3338b467b79d734f0843d3223bddc2e6917ab41daf5347f3d39c39b7828b776ab763027c951d6fa12f82c9e649a75e7e15ca5609a4be075b85d4250a7ab5a7d4093fa68f44e325f2785c58b1505adc5a07db10d1a44aefb67412dc4a1233f745a17207b657a3da22bdb20a613ad6f2782c0ef3f558d3b05c50f664b1fceadbf3118cafbde22b0423b98cbd7c86cf7fd3ac3ab44f2449cd398a9e56eda91f292d80c7343c514cb18fe6df9b28af489db633fd7d9d0bc30e4bead1288a6e2f808ccc42a7a2f4d67f9dcdf75c46d8d95cbde9330d8af38be5e1f4f5e4cfec4f21903d7c0089c98f46218ba93d49255bb53f687e44fb6da4e68b044ebe8c6016d84c623d17a5eb74b9c545f86df0f797ca9864d6ead431fb6c262e0064a699b91fd12737ed34c7a446d9dde5cf291cd257058d9b8e5d222faa303ce793e19d27a78404784ee2f1e89dd2237f39f5a52de9e16d87a435f793f019fd247713ec3b341dad0fc899561f)))))
(br 172
(pk 0 0 0x0)
(br 216
(br 187
(pk 8 23 0x15eeb6c5ebbb1f79ab16870186d0f075d43664f3e914ede431cdec5dc28c8cf3f61f43c7999530c8eb02e937c7588fde873d9384e3df7676338a158c938ad683d56e2ea1d0d7d08ff3b09efca40e13919d6b4bf7a2781afb8aab50cca64eb7d074cba6565d43e5edf99429f707c4c29f996087c81055fa850f4566437b0455855eede433f91f3c2715110db0265526721f49b70e6d839b2c0ba5fd421515c9853eea20fb2a8c4cfb990ac9d98cea60bccc52f5ec1d2bb7db8a4269337c5ee21d0dab41bc09b22d3dd448d0d19039b2878e66f8cb324fa56f4b)
(br 161
(pk 5 18 0xde6be299388c5fad509be2fde8e6b78a65e5e8f42c671cae9633af4a4c45fb)
(br 182
(pk 8 21 0x14b4ac7373c3a7581dc40fb303eb6650ea13c83e69038cf65862dc3c5e15f4a1c5414a3207296f44a15bc5a3d43c5ebd74ad9c7c9c48c881467d95bb4d142fdec3a1ade294f42f192a2f8732b1e9917b6a67f21cd0ff78cd350c0e436943f4a98fd82be99ba4f216a675bdef317b6cb78136a13f95bb6d157eb799d3d03a1e07d7c6c0a7d6d5b66d9e87bb274ada8ab09cbc0fdeb2ef2bf2fa2d6869e6e1eedb2a6ab1921c5074cf7bf7)
(br 212
(pk 5 24 0x1e6f25f19ee91ebbd6a28a79ddc16b7999be2abf0188c9c271e88c3e3986cf3fbbdead)
(pk 9 27 0x28445e7999910cce985f18dfb22bd8a32297bda1bf76f2ffa1f1d8a7dd2de3a39997511562cd2395f8eee7bcc1f7dca6b997d0d7750a1e40f48325e9374825e67854d7e0faee1979fdcf35f23e774e61187903ef438a17ecbdd35a02fbd5a867a17a1d822e60f8a7a863475a1b2dc1f5f77d94d58ca33273fcc1b774f4e9b78fa66318f6cc56dcd591cc2df74cbcf79fbcb70914ccdfb5b81fb043bf3d257d31cf51d3f2acdb1e10fa7be8564668a1561d926a13b942b06de07dc539ffa2511137cd6b7d19372880d34cc678ee0b87de6b05cf74815372f0be2817564f317ac1790fade3d5f00cd6237a336928446937d5ea8ba4237ec3b15518cf37d14d30c49a8fcc5544672f7749b9a43dbd0e91f28ca3cdcf7f9710ab7ce9695ea8456660e642b3e6e2a3142a3dc0b6aa605aee6b508f45ae788c36f7ade670f298cbef2230d8aba50f5eb03732f466bf0e07ceb991dc16137481d9422d66d48c1dc947a2e872857d150f19e93ad1e1e96556ac12df8f89ba957328c5e2947701d6a4d8f807ef336506cf4ca2f5356435f14b7a31f3d870c99ef63f65e16f985d6f51bf27)))))
(br 135
(pk 8 25 0x6524547f85a799ffa714ce07f6df55e4ac8161ee98f029187492f316cd12f986d5acc6e8ebb454ff0ed7ec12ca0e86d485b6e5b794388d592653179d791a584f8f16ff673dfee97bd81178646ce2df1cc458f2a3fd599d0e01af239b3abba1f16487599c48f52562bc745a23a275c14364b00c55fe2efcf5615ad12a1e1869b30993d263fcbcebd62d0db669a1e7f8574c78ff34ac5a18bdb60b74a6993f686335374a1e962592e5c39bd8bb952953b36d4bdef265664b119be873d)
(br 151
(pk 9 31 0x61f311dd2ebba999462b8bd42af15e120f9cf522d3dc52e344fedb1876a73d0407ca8e85465434555e4e7b491e959fedc15c0393f980d6f609c5d5cf05a4a70aeefacab7ba4317ef3da8676278b7204737bd51c5e62c1d85713dcf6fa92b7a845a9b146126b35b9d4a8afe286170a87c3a524918b567e0ff9c47e2f8a7b5138fbdd2b703b9e395cd813af62c0afd4a5d799a5946660f6b0c7af47a5de4cd23f6c921d4f1fdd36f433af3321b73271e64ff47f8509ded9c205feb79edd22f09cff053dab040ee9178e6af654e100fdebb91e962b3b1611e064157a0f25b62cc99c273d0fce4ad24c0bfa3e32e13f99ef3f01adc52c53df3b19bfc7915a40509bd0f7b6db527d823b4dac523cbd6e3d5ea31c9b297a1d8fe8bd7ac6986439c2e909dfe09db7715952f5ed261c7d66e56470af491f078563b6c5847fde2b82ba9443fdf3b1fe49ef7f9ec7b863fef48f4b1e951c23f3cd309cca1a7fc965ff52579203cb4f79fb79ff12c57f30c8f5ef6f9ef2f0fd0d97102a50589d0d7d23c2862cc9ec87de91e9647bfa48a497771cc8f0b84f46de07c2737d9bccbe2f9)
(pk 9 28 0x493f8bc671718db95916e4d9f651f519f902d96fec1da8d96dc7f1da2786dee51c3c150ee8466675fb286fc9919ae69dab1ab560bf68f75c260b3f94bc4f371230cf6ea4d8b1822715205150e1bdb0ccce5aad1387446ac5fd0573c9982ef315da39fb898c9bd475f131a912c7444c61d4b7ec2e61292f22636f83693119be7a3980628b47f286b70179236053b7980d0e2af0adcb71d2c1ea932c1cc611e3e5fc36d89f633af1463c8eb4662d08cf4943dfa0054de877439346d0cc7c57de182f22a798df3c2765701a1dbe63f5a5ba19ef3f56b3a2b079fb49a94fdb9e33eda68095a798d88cb77f1529494753fe95608e1bfcdabc92cda9eff975c6ccd443a16bacebba50f25a8fcc2a7303b46db6d4773cf5c7684e2a4b1ec96cfa678561e7592010a8e9f990fade138a8667a02e787f7a2f0bc6cbdea0a8cf860117bde9334ab1c64be905a67fbaeeacbc57b)))))))
(br 188
(br 69
(br 172
(pk 8 34 0x16ea35094afd4c63f6d40ec7c0622fbb2c2b340e8507d2616848153cf3f77550e3470383efba98e0f0be424dd320fca6eb88af01d133b45e4dcdf374550f65b882847ee06a89c811fa5af4d7966313bc2a1560f9bc030d948244e790aa143d3456c41b79139e81471322a6943caffda1c4eca37ac73a7bd4233c9a655a2d26e4f13c2b3a878ca443e65fbb8ad8146091f6c5b3af083e07c57852956a4fc8e4b6b1204eb43c50bcfbc51535b4c6f4d0106f6c7ed9515d7fdd6211cb4b02955bf6d3f09101affbe83b7da666b65d424dc6f258059d65a1f6f)
(br 182
(pk 9 24 0x2f90cf428be2599331185702bb572c7336f9ff7046643e2ffbef0cf507a31b824b931973c73531ed08cf4be39a43f4194b7482936c46d0e298c80829dff3d25ad78321eb5a85f50f08fdff5386e79575f33a023dbb673cc5ba43236195af2a1e867f658c3dd20ac7c1f2f8a7340266b61e8ab2db66f3ee29b2cd3fb749ac5414fbed804cd42fa5e58828e6e9190caf93881e4121a05d1d2111e52c13cc7afa0b808bffd4cb2c7319f143a9b286c464bb78450cce4399d94812fbea905854b4461166187bae26e93689ed339a6e0bbed6f0089eae039532fae458c650f0c815314d0eb1a12c51d9025f1b05e44b5e15fc8d8ccf4d4243b7b290debad849ddd6096e2c633c1b7935eb2a34d88a6be152f00e6e1121cce5b53330f80e0d9511855a490d128b31a5101e156eb284585420fb58d233a9a1bcccd8f8cb2fdc3f6c218b696566eda82d9ca3425b838a65a431b0ca87a8d2cc51a1da6c4b1fa3343f2110f822d2275dd626f1e6194dafa4fa24edca5e6199a85c42ab)
(br 179
(pk 0 0 0x0)
(br 161
(pk 5 14 0x451cc1f1975e9633ad89377ecbe250d88d5abf)
(br 212
(pk 5 14 0x71293da8c1447fef0cb1759d273335f96e068707cbf01)
(br 192
(pk 9 29 0x37bdfe1498c0f2d78cf58a80f562d608537b379374d0e7fb1c97866537b7ede5b61b19e397773a2717fd4c6f7eda40b5a7de185b86be17f4a845343878f0a9f990cb78c3e6a7462fbf77e7d1e887572d3ee9b80b0a461ecd03ba1332783e3effb3f2891f5bed89c676ffa4e290f508a60acc0a727ef6cdb33eefffd1102dfa69e49433bb47e1f2f0a7e679c31c9a5ef0161c1e26ff73dffb4d2df6d7c4d05fdab16b03d7fc9aa605ad5ae8633690d97d8172ff2ead37b0ebd685c12398ac9ab349aa649d81ef665eae56876a34343d4255d7c736f324d1e7ea6a850c3f33c58b4a4e2f6a7bc1d26038bc153c299fbcf7441f0c6c19278d8bf276e1983905079847e1119b0949040f46daadc1780f6fe141e2c59aa693300ae60bdd16f0c6ea38cc36298bb470c83251c6ccce45ba98c87c11330bc1c69a35696fa13ce197c6f94a64a358c1e1f87de55eee8e56f44705463f796d7aee252175bc936b14d0b4c9e0aad16e44d61774c321b9e645be6e0e3ae466adab)
(pk 8 28 0x940b773f6d8cf0bd82e0aa68c612d0816fcbc539ae92b6de6562b987b44ae4ffbba036574635083e0a3dd6bea8cc111a6bccbdef2d7866297d96ce63285862d90db16e2dec4a9ab174bcc362356ba83ef27a07e1c863d85379e6b10e86c46ea9635ccd666fd9375bc1f56c3c16decb186a322ad21d0926a1e908c2845d2615b80cf09ee19982816841cfc25e8c664eb98c321f0caf8c2063d310edded622f3ae1f1bcebf6846ae67dd089a44a56527d8bd9b83eabac5f68dea1e90c3f57c51fd0a2c41f7b6b3826b0566a6269a70c8baf5682998bab)))))))
(br 76
(br 165
(pk 8 19 0x567b29946142ff20ef53e9ccfbb63642f13eb49f41c69bf2ddf4eb85099fe8abfb12c5484c5a0ab668e0567354ca40874be0ebf1af9e73f023a619cc461813d865fe21958a0f7dc13e42955edbf94641e5352db1f9f56bc0a2629adb63276ca9a6751fdc537b268e40abfc45f6c60e0a6b6bf6e04ec1bf14b02f2ad00b2dd487850b44d47621c89ce7247983d6eeaee8ad7d8316ea9bc0adf1d5fb8f45fd18740eb76e9f7e2dbe7)
(br 171
(pk 9 24 0x16e187ed196dd40f898b6434d5af56adec41d3d6d9d78934262e3bb46730de5e7109add359a8dc7644af2eaa2fa520f984a6e08d3531845df56b902093ad44230fbcac669f71caee16d88047313147c2cc135890c27f771752999b74791840f2b582eb103ec35b24db16d4d6209f97528c5ca4cc29a4578c3467046c1be22f3e8f76fb72dec447d3ca328d5e0e51bda29103f45fe45793daa04c6da39e4822d569d52051d8f5079a393d6eeed1288fc01b728c5c7ab79fb391794c5f52430af2717c4136651cd5b6d95364a2b6316ee96e3beb7945fb782deba1f917ddd612e1364535f3d749c14d4373ca88105fb4e9204547a43b1796b39e525f1b242ea7dc6cb1f2a2512a51ca79a36db49d67d4d6da1adc1f20f0dafa8936de43713d79218f56ccbf94aef7cf3f7190ae173e851f46e0f1f42abc51d8c84136da6be9487c57829c80eebe7)
(br 187
(pk 5 15 0x3a88dce93704b625358a7c4a56237ab426bf43)
(pk 9 34 0x3ee7efcafc9e3b8fde112978721f3ae1de09f76919cb7a60c60b4aed9f49c4f530e7a40716cf66873213202fdcbb4c9483f0c13a9cec7fba45e6f07986e73dcebef621cd0f14cf52c75277588a128b428fcc8961f0cb48e66b0094a18deb14eeb4589519207905b162f182e7b1f6dab1a8c2a396d94a8c287a730a9dc77e292d5abe2c4277ed270c0540a98bcbb808b681ec7cf45275447441209829fe5b194106c47f423e40f5138ad86cf482055f1395181fbed9f79efe3633d2997c4dc282bafb569f4c131f7708c14e16046f5632bd5b60adc937388ded2de765b0cc51fe5814fb96cce6e9c44e2a69f2d36da6a4265d4beb122a99f74b09a763b8a70dbe0cf10541ce6378bca4362348477757da86a4d3b005d22f437f5fb3a2526e4340b2c9675ab5ce13b7b28b6b7009c17930990732a667afb85e6f1a4b8618cc4c1566f23492a683efafb85e8c2afb85df46f4d13faef3e105fc5be195f615455184ec5d42a0a357d14516950d99cb6b709825c467e5607990185fc11bc2adfb78eb24d0cacec0bca894c9a4ef97dba8f4125b79358de298f4058fb9e17f041594df5884c18c067f9dc4334bc25406becb7b))))
(br 192
(pk 8 27 0x5b1185a66fb8ccbc2da2335b32138f50fa43267240fb5be8a2b7621691fdb3370bd9b88a68deebc2efb9ad99a5f4265f69a4a1bd948cd6f42cb834bc4e3d7b7d58240aff8eeabaddd26b1ee48de1f4b665eca555dd29206d688cbef373afcfe3950a1dbca2a303e2f33519fd342e0af2da9489e3ab67850dba2df3c11f2177d2d8755e79119042e52fa83ddd738a68eae1bbb527a3e1bbb51b0b46ef928e2928f6bef822f62fb31c82a18af171efeea249daf116f32f302a7a888ff746f02af8b7620ae2ddbfa8122e1ae1fdc4f510f8a7edb872fa09512fedab)
(br 155
(pk 5 17 0x8623e1749ac2e6e98558bceb24770cdbccbb304f0d7c39cec6614d23d)
(br 172
(pk 7 21 0x7dc464b1bcda9e9c5a42dcb3594adcb7b10cc2898afa102a8649c45ca22d23edab2adcc2d33ac4e924453f56f36a16adaddb2ea526d4e4ca7593c664ccc2e11fb872d209f10b6442f4250855606edc2efa16ed4cc7a759e68907ad87c0fa42036df6c2219b7535b66950ab1785e56da96846de5b15f136bf787)
(pk 9 27 0xc264447aa311bc2193311ba5fb499be3d0f9ad6f0be267922db0521abca3c546719a676918b623da9f5b501a8d9bac4460acae3ef864c36f2f445ad581f05431bcdb3d2f8eea335adee949bcd815ea7639d68be6d6c52c710aa33599bc24b24c3eb7ab62a1c05a1291afc9e61f06d98c2447328cc8a474f33429bd0cf1cec42e669a5a0e6bd0fbdf30adc3a22231950d1184f30fed4052ddb3c84fe917886b863216a8912f847ab88d6a42e112961076759a11fa098e6c45f0bb3185625f2dd082661715190f4db6661558a10760b1a69ad0d7dae097d5dbe4bee09a4c5e17110739adb32cb710bfb6a4cb0a2318684bdb1127f73ee39d89f77f9a57a2773dd2321cc84b737aae22758f3b11e87cb1878605118233d0350e5f293392cd3f713873b149fd8ce33afae6b107c3a233ac385e54481eda9458728225bf42d3ee458cb44eeba69b7afda8d2f58cf75efb5d465f7e933b48c72758714bacfbec935d76675d7c221cb3b48eb170a618b4282d0f9d753b6243d45b421efd3ae520a131dc6f7d3ed0946ae0db4d8ab0cac219e943375f68bd597d9d26ec092d976f7f))))))
(br 76
(br 192
(pk 8 28 0x3c3140e0edd29a1b0084c148b608e473feeb04b69245b7248d8027f9b96f62432949c93f401ca00bd960a7fc274795eac6927324d684e418d10f9a270db3a393482beab5943cffc6bf9d2b73f853cdc9c8f9a1b076fa8a393214df73f9f74df6cc67dc4c7f3239f0f5b8f7d568538f21f630c8a735dc33e49e53b8d3dfec32270c9edc4fd608fa1f032901de598a633347ba309c0394ad3a61a8db918ff626be94f941eb73fc0e237f5632462e932903ab19979d86dd2efb75c2613fd70737478050f434933756298df633b7129203d9747d88b17f2b1fd4c737040e57b2b9eff6adb787a8fdb)
(br 164
(pk 7 19 0x1fd04f57d93b1f65760469e78fe3980ecf0bcc139f07a7fc1beede5284f148634c58f09ddf1ecccfe8d2388f43468df73b38b0f4aca50bce64e49476e95631973c73864ecff1e1eb9e9e09ec6de1a5356fe2ca503a76f2f61ff1e9315ac8adc562b74edf4274ecff3d2692dfc297f1ce34f239b78d2f617a4b891eff173709cac9dc5ad)
(pk 9 35 0xfe4b65b67c8fc51e991d8f8c58c15f85cf31e44aeb71e57d85d6e9ead08ef2cb5bd1365f546ad0b94adc62e194546af038b629c905e27b3c8a33de3dba16ad97d847f905534e1569a51a7be22d8bbe8b3e3edcf69e5d55123c8f145b3cf151908accb3fa987524968d3ddbc9080a6eab5d63c7307c3a239fcb7a27b3dd6c8f81dd65e8a6564b3add21d5bd96fa9081db16e79377f77c578e2a7cb2c2eb79191a230baee39ab45a610294f89c4fc47515bc9c92ad32e23ab4771cca4c2067f119d5038fe495dc96e973c77533482a34f7c4e79fd5a2377c53272f3886089e0bf15bc79062a891e472fb3be7b439c848f051cc8c8f7584f6f28ab52b6c6591f3577499d52c8fdb74af4415bd88a64b0f92404498fbd1e58f716d85004e6fa25dbc3f73c62cb68ec02ac6a8e6b795bcb6dfc6592d6f6dbfbbe3fd69ec0c4627670a54426a38f59e83d1abbba48f4b00ab45e00fd3db6c8fb78ac71e811b71e5ea8f7adfc3a6f40ddf13b8b118e7810ff3b79278b5deb3fdd1def8b744e31d904032dfe52c3a3f1cd6d7b2bb62c46273d)))
(pk 9 29 0x1b4683605e0a364a68e6ca662c64c521a1d97a457ef39e8a9aff26a48293599a469a11a7de642a0fac6762b193d1be9a463ac64db8d33654ec745889bdb8c9570536de119e65a52b7b821d7149a85d52ccdd5a9a879721854f5ec7b28d0a292cbd961b1b2a17518bd25d46ff343902a165874f79425e155a0d83e2a7a8d16e1f676b6ccc2d0a098cd083bf5eb8d51a6ab163e6bba8bde2f50ab51aa30ea581f6d56ea317fd05d44dd3cc2a3b6040a364603e50d8f9be8c58aa351dcecdb69a8f11022f0b55bd96e2f6545495d9d2b375d23d65d5a4b65bcd25d769ac6de4e4ec0fb8939eef443b77ed0e5785de5c546cdc72ca9a6965cb7e79159b6cf653f71a4dab30adbba85dc4a55afa56add6089dc4b68725b281f671a5697b2c3559b2ec466562646de944f31333baf1c94be88d0e83c061b26f3d96697dcdd5b9d65a79850ebed7cc9a2e52cb873f40f898642ac50e51bd8a07c14c290a685df406f33da5bb2df7785b2695175e9afa0f8ca42ce1325b8ed9140bb37514901b38e4acc2d315604f6eda42326646fd0ad6c4c67e34217e2f1a662f748dead70534dd6992d96936f7f)))))))),
(br 135
(br 167
(br 115
(pk 9 28 0xfdb35f99d5732bcd51dee8952bba82b859d513eaf7e9a448338753df982bb1cdef671060c8a414188415bb3355d0fcdc41c4a1d3514579cea831d3f1e63117abcebc4bed02eee43ab998a997a503b1215d18ccd548c12b100bfb12ab99fc846cb610d2a7a0def96c55350dd6fccecb2503a25660d668248211c365f10cf4c0ba71054fc4fa9d1a38426ea3c125b711d19b3aff1c3efec9f8bc423ea4f0247553cfcd8d8f4e119ed1f96cff0b23b3ab06696c6dc34d2668255717ff66520df8c2d55d89d7063d9ca70f9d71d0d352842ce47a6fd5329291f32aa9f6ddc9a161d313295446a72e15ae3997f1d94afb44a3385872d507c411d89155ee1cf38294e53cf37bc191ebf5b153299f926e3801ee8e6cb0ed5d994bd0f1185fe4c279e73f77732fda4f8be68c2fe3abe619e9de6bb73e3ff4f2873dc165b3fc50827ea705dba9)
(br 123
(pk 6 14 0x4314f0ce6208e776351cc7addd226dd7763ecd9647a0d7eebc4a37a197d3a35d5c39857ccbe69e9560a3d963d6bbcd3cd2c5e03ab)
(br 119
(pk 8 33 0x13e46b5de62f4d1cd8e464bd74e0b2a84f432f82cfdf6ade7c0be9cb85e6e7059ed23304a3dd2dd7dfd084b70917689236a85c4f522bfc9e6c27b839bbe3a6e83a3f1181a6e9aae2c9ba291f0769c895f1c8c9e71c1f93ef7126963f52dc62251934bf61d51093f6a4fa3f51ca79865dcd2a79c18b72a9af27b1cd0d07609250ccc733cd4b1d9c8934bed4d3ea930a0d609d7b7374464f63a08e9b7229faed0dfb0fd9e3cb733da9d5a5478caed34734312add06967494f8e9296300bba3f4d1cab)
(br 113
(pk 8 23 0x3aab128e6da976b3912ca3998e5648ee43dedd78cf7638b4c85f4bb18a3c4afabbbae56d644abccb2a8abea3e1cf99d678e67f653fc4fe3af9d3e62fc917caa865469c9ea6744df1d590d0f294ff653fbde695f66750f2c5e1a7a8beed1e149bc9b8c4f66b2a8bd765df53af8f70624ea2f4ff748c3ba3045f9ffaeabb2317d9cf3dab1d7e8f32278a904126b5dbab4a8f30847121cefc2a0e8317d4855a4acfcc7418e607355b5479add7947ab3737ca37e12a94b)
(br 155
(pk 0 0 0x0)
(pk 9 26 0xa2a717937653fbba5132195f7482524d3eada9ee558f8738605c184b962bd2ca279831d7bb858a81f890cd7570eb8eafd1799903d5e92ee8af9f0ff85c12e91cd0e54eb83a42176f5fea3e674193cfc4943b1ff68a4b19e519b1fcd1e5186638e60933a1c028f2fb2df50dd71719928a7908def28a8f834e8b6f2fa6117f4d2c633e9157f66b328aafaccf2542b3ebb817ad5577fd97f1474dda2a3f69bbed161e73b58aa5dbe71e491235fd5fa2913e46692d34f8e7e121d3ffbcdcbf1ac57ce97709ecfedae43f2c55076b747330b4d3e2a3b9ad97d7128f29d1788c7343dd97637ab1d287562d575ae231ccf74f93de64b2759959e6cecb8f19d8ee2c0b3afa398245aecd3cfb773cc8797c53ac18037e6b0fc5c4acb3131c33c77533b2df68944f3fbef97e677dd331cf7ee1288fff56bc7b8ae3de245f76b824362d5f96d57e897d47bce0ca283c085f6719fe9ed17e1d7e8fc7c9f8ad2a42943aabae3f3f64ec1a250c7317c667c4f9fc02cc6f738259615d947e3ba261e653d65bb1c8ccaf145be3e1d2bd64dceb9eb12b2c963796bdb1b28c9797ecab71dc02cc64ddd4fe43d7db18bc87c5430fcc88ca8537e6686d62774a35ab39))))))
(br 177
(br 153
(pk 8 23 0x63bfc334eaec9d667b53ef21a9ad4adf289d908f5927a4522e7ee1e2fd9b893a18f5198ba43063317eec3af7a1efdab4543e9d5f0f86a2a2381d6e33daba8fd2144b89777eab8cc5c7ed9f166beb8cd7e923f7bdfb0e8a88cc8abb3290badc3323ebcd5484d67b5d2339f89833a7506a4af7ec123391912dc2294fb225ed79755b8747e14fd861449f9043b2492020f8893554850831213e083ac77f31cc9d7a5cd08cfe1ac3)
(br 174
(pk 8 24 0xaf3594d1412a2356ba4df1cdb1652b9e4573f899d0e27818479601aed2c8ec74ca529dc3efe717cebc2b8d4d61d193880bdee924e598e9635d89ce33a90b345682abc230cf3dc28afeae908cdbf2fdac1f02c4c8bcf1cc8709b294a6eb9c54168a73faaecd6a4bf070b9f8be075821a875c50eb14911c323b73cf775588ea9e31050f98fc405a7f9831d6b475312a710afd84d622393dcf43b7)
(br 181
(pk 8 22 0xe7b7cbeb63f21f29cf2149589efa26558b8a1d5e73e689d1fb9ece39e57c8e64ecc71ccbeda81cb5e75d3487dea292f2b72302f99342c7f0e63eb66b79711116d5917f3702d3ada89db144f5291dcd6fd88e13476e222dadb9a6ebc9d5135e3906525b9f98e9d6635af0b77e2396bcd60ae28202c9df326288b267b8e65b17ff6f373a590ee71f88d608e60b5bb9e4be93a58ec7c960b0ad139fe692b1c09e6c7c1f1ccd6ebdcf58af55e12b862dadc662fa94ea68742b8102cfc966041683e7a1ee91cc79eaa24617e2b28a87496b7038fd2174b1f4d5298ff39e6ceff)
(pk 8 28 0x228cf88af171f8756e5b98b3ca7a699c0e1da37a768900e53f9aa0909bc8a88e8a4d173cf103b5b5b81c0c4ecc5b62c067f63e6f94a304d1cf693de688a6962bde48c5b908fe4b63efde044f053e7c53fd8f91f748249dabf4d810e79194f59a7f17d04175b268cf8217670159ded0157e244f3aabc470584c458116f6b6e795f99e89d42bc5ce663a278cd4a29c68afd5ab5d12e927fc45d7a740fbaf08f02534b22b8847d7c2fe4a65201b393b22b5c2b76b9e3bc717e16cb188b75f8af27f6d48ac72304e1de60fac446197e4f0ea25a652531109a1b585badb3791dc450c64161ee8f806c751f26674b9ef327998c47eb61d438b687b75f18e23ab42eb718874c0d11f8e6f7afc7663b6a822b05b4b9d2183))))
(br 187
(br 153
(br 113
(pk 7 22 0xd97da4f05155dc8cd9bf4130826d657a8947af038a474a7170a44c67a97e57a421314dcd44f6d8db2070bb8bac4854bbea1d191842a25772437ebd55aeac9ed364a56bb9cea467521c021512bf512bd3c41908e2fa848a9f474c27d0707fc5cfcea6711c16d8db27b7d3fc13bb2b257b6ab5f1c448e84f4a23e90921e783)
(pk 9 28 0x31f529084206a8ba84ef38a7cd574fb33edb8cf8b242e7b1dfc027d5788939ff5572d81a1aa9568aba882ac8cd3a2fdb9f56425157947afca3f62366caab99176c72efccfe2a464ec3219e54eb7ca2e73a9c7420dfae7d2d9604540e6127d9d2cdfb19eb5c5976e7da90a9845706b3e19a9012bcbf1717c75211943393d87e0d42341019e53b44723b5e23aed99f7889ea4bbaf95787181fabb23eb3c9d29cca4c57f143e3e5ff3cbb605d26129ea73dfc025383fc7ddd30bca426a85720fd891cf7f3e99274541acff1627442753cca34aecc794eb0bde5cff86a47c2b94e16fabb15568a3d2b3c1daedf48c617d536a57af13c82d6d9ca4f9c4a7025b43db8673ffaf6c8575d984bf2a73febc97c061cf18673d762359e752ad908d04213aa0f1549acf2fb4a5661c73fa818bb67c4bb00db8561bd8f29f7b2fe193a30e50aa9171310ff4bb5f4999b889f95a57529db1f48bb537e7ef8b29d6cfbe45bfd797f07306212fd5e5be39ce3a7ec6f864ecb6c0a1cd57ede4c3ef148085))
(br 97
(pk 8 25 0x3aa77103b9c5e7f4563e6f97d0f5fa1a68f638d3a283e2f74bbb3ee7230a80f4ebf45499be87bde7327d155aa70a19f1324eaeee09bee9bb2ef1f49beaa1ee25d876bb96e6b3de18890efd125bc196f442e63e2f41a2cd1ccbb434ef985e0a5f0bee6a466a663e458db253b75e744d95db3444e753dd8d653cd2a63eff24d6e83514d366f55a6faa171573e51495e22f266142a5f0cf24d57d94d0519a70188a0e1ab07443bba1e9f21f168732bbe469a4d69add5a1d03a1fa877c8decea063a5372ab51239a1d44d6e279faa073c2ad494ccaeb06784a7e9e71e4ef8189fcffbbd)
(br 76
(pk 9 28 0x134eeaf45689b825f35e538b8915a0cd70c9bc4eaf638ecfec29136e9942856a7c8efa1b8bc0995d4bee2c26f2e795ee9605be6627981e27b5fb3bef25f23a7362c6094829856e8319cbe5359ead47d44af3f88dc71f2b74a2fab5d20144be9ed94a94eca5f476c0a767b11a258fdd8ad5b8a13abf7e53a0caf7d0544b4a9a87afd179c5b2e1150ebbacb73978fdb18089e00a0afb4ab169bcbab62ca2af6595a7bf3c69f5293dc47ca824d50fd5e1fd10b8066bccf1059c4301b713b2ad282bd5efa4663a5dab26a1b2b7d211aab7071cc5229bfe201b9f0622f3c7374b29df3387596f26f93ddd2313c11b5689599cf6119cd12b717c7428e23ea35d8846fda921c1846140a232b5be5365d4a4ccf607e27137512835b949c5982a42cb169cee80d12cb20fca659d9be4855eee1e79f)
(pk 9 31 0x562a0b94fca2ca6723028e8ad8efba09db8bfcaccb127f3c6be2cfdc489dd6a3b5db9e012f9708bd94ea7f97cce9c06e2f0bd8bead52379df4edb1b8b448af9dcf5dbde2f79b6a9e22119972c39dd80602b3ccb3793ebe1ccbefc6088d26e7847c5824d6da8756ebd2ba773bdeb9ec5889bf5b1aec4a30f43aee27677e7d6780f4a4fa1c065f27cfc46f68209ed53af1cf3f131dd76f315230182bea243a7badc45c5633ebbc3298f65b8bf0a89411cca77b73d773e338739e1e5dc37bd270604c07cddc5c5826065215ca05cb32c87b2d079e7c41f37bce7945c59c5b3a0864aff62b195e88dd527dec2e1ff53ab5883e6bbac69c050e6243a22daa085d27065314efaa4180ec95e1d7d1549b8a1ebbac51261116d61cd16dfc0fcbf7620b335802a4bb33233893d0f1bc35bd56529ddf38828195abbb11efc8079671d28659db82e799ea7eb3e178aad9c1568ded2806cf3f8c9b19cf2349b2985628348464febb96e1c50bd624f5bae6e247d217385e5b6593a568a57b4ae73fb55deb4188f1f))))
(br 172
(br 153
(pk 8 23 0xc7fabbd13ccfd4e2517a6f495b7a0502e3e4ec99343b2b4f58043fd2994cc1f4b31eae190549f5e1d1a5fa3531f02ec85d447ac027731f2fd5e07d9a24024b5db4b7fc4d931924efce95da924c6a0072a74d97d879778f81adde949a969b97632ca7f44af46f00b4a3ba4c125b2ee6898ee89eb603a77bd0f051982c063f35948bc6f56fd5e8a3575e858c56fd3d61eb53c1944ee53f842ba513f4f34d2af567a7c06ca2f177efe98929def196556a1ecc697fb)
(pk 9 23 0x872f7a90f7eb179656d45780f07a797a49e5891c66af6e67163bc96e89e5d57e47d213aafd99ff652782cbee0ca2715793c3042e289a0337cc115e56076d789c57dae12245ef753b63e63eb997c1e5c251e217c3bb8463ab20c1b7456ab4e1457708c144a69563a792c26bf0b999ef6532526ce595a20e537def347a233032c41c57936fccbb9f11e1fdbcb2950b1a2ad7bd960acefedd4d8bcaac5ce6b2c384665bdffb4ed8eca8ed0e2a11a5c484bf780d940b7a52e256e595a1dd4a537e0e7c58e545658090e2b7f8a9be9de9443813fa7722f5ce8872f0bfc999fb4ffab42bc23ed52239a02ecab026885e45870bfc92c9d69a25d4b9cdc70af890eb8514472fb0be24f2a783c9d137ad4ed1db1f00c18ac7e33c70bd2d8f9aceaa55712d3a0a7eeb56c7efdecb74a0f4e1439be1fcee7eecad6c6c758af4ac4a4b2ee6aee304b68379659fdddf3))
(br 78
(pk 0 0 0x0)
(br 192
(br 153
(pk 7 19 0x865b5685fbb3121f14499ddceeb54e32f796c5ee97753ffb0af312de504c3f0a0fb746050cd67e829ba35918cdbb8bfb52185d573541733a223ba2469a3541ce7e56d40aa6fc26dddf803d2d61f87ecb76adea7bc3f0efed124eadd1da1ee0ab4ffa506b9a07ce7d631353dd8046eddcfaeec37b)
(br 174
(pk 9 26 0x1d3709a7e4120ac6780fa729c1c1611847eac689ec5f84958288e35e7e2c5c447c07f3c78445d48d0f5ea8ee016945e327be2cea8f881ecd947dd8cbfca1ff3ac83ea2f2b10b8958ee79a5c59ed7b88f8eabc8aa4027f65dc51ac9f816097b0fe19a3d111c515267c4a731cccf7fed13afe25728bacba6fcbec01b5d8829c2d5f45e60311c0e09775d50bffd8fcf6b1a268f9b87f948a6bc5f6547c0cf1e89d5578e652037746bc4704f973fa38299b1dac9aa23888bb5f52e26e8dd0faed18ba5730c5587ef60fc2f4a33650fefcc8d2bb3cf2b8a3e10d7d14e444f0989474a57bcd948cbf0751f6b1b2ace9bf453da1ff69b23f3afbf6399be90dac7373ca44755c4c35f5c157fdd7a6bcd571cc26312b1104bead8a09a544a1e01006d8faec75f2b7c25281dd200e55395976017b3f6646e9495b29ac4c650b18c3176ead6137daf0a250f05b1b7)
(pk 9 26 0xb1795b957fa09bd9b3d4ff4e1c5d4260ad956399e1305b5a79a3d809fb3b8f71268e1dde6287eb04f6311cc3f32b743d5ba51fe1d943f17ccd6c8be535e10f2fffd9e62ac4b65e5603b896c967b5ac4f2adec5791440f0bd28b6824d565f9284ea078bfcd1276755bca3d973e7c3dd9762fbcac69e181197f89581ccd5e2be1bba1eeee1ca8f3b45651ada388e7b8a4f66b29a1ad80c55cc4a75311882d6694a6b1432aeacfe8a7b0ec57d4413bd1147c9ac7156af453c9af4a2745f0f29d4ca7433045b7efba2fe9cff8117de4ee16ef816692b5899b02528743d1230216e7a1e6a19eb0be6f34a1ee7ec68b1afdc1095fe7f018bd7718219dfa687fc8fadc7e5b3249d88f5c5605dd439d52b0caecbfe6b29aad09af8f595ac4a76b2ee1c31ee88fbfc302d7dff05bb02a98642c715623d6f0a1dd2579bf98ff3c8af1188bba1d5b824dda2ac22f65315cd17f64798a2f4d2fb29f98d3f202c8cd38a7fa3b5f86796d5ac53bb823eaedd153457b53dc16070e94d7732d6a1e892efef5199ac0ec0a1c9bb2a182ba4164edf8515fd8235e4ddb2dab888e07059c7f62beaecc665e1d01f058759fd431134e699c7)))
(br 153
(pk 7 16 0x23e6414ce787e812c3f133dd90e5dcd2fb7164617eefde4199fccf7a1e11f9c84e914842be891334abb6b2423760c0ef780ccecc0afa09de9b17d2316f78bc875f0ee06b9e50674ece2301a0e8840ff311d4ee267049976a1d7bc47e40537bec3)
(br 181
(pk 7 18 0x17d88ec9da777c655a1736743abf79f56fc6e60b0397dac5e546cf14eac65f57fd8159f079ef3b86730c388f294f0cb78a20d94c5a2af833e2b3c16c098b701ef2fa67511cf4a63e39bcb033b)
(br 97
(pk 8 22 0xafcc621d176c1f115b58b7b213a161d63fd4144e9dc0aa617d5a1b3a2441ab9a79fa7d05c08c0afbcb2979e628832fddc7156122b6e9accefa3bc38cea1b2c3bde0311cce6cb4cd6835bd175604a3e5122b9a3bbedcc8612c194d3425231ff0e7107688f555ce9bb4a2dd1785fe44601b2f9ab0cfd5e7e8b777ff6058b7a792d83e23917a91f28b3957d9114b2ed75275576997c0e6b0591f4385df5d20a1299bf)
(pk 9 29 0xd5605e50ead7d7164ddfb29bb9d42df59b90e0f296f4d266932fb8315affa4ee649e3e19fdb299577589bd7e059a57c091fbe96750662b121cde6e97b76afc675f2d928e983c16b997d8165b655634afdb8fa620b7ed7e8935a199dd7f919d34ee374a4cdd4bef6a5b91f048d70ca3e4776d45b83f3a7181f31dd26cea1e0a1344a767ac8667559842652828c8ad99e6a653c4d5c874d7d0bff098b6a7857c756c431ebcbecd53769c8747cf32ff97fcc4657e661326afd3b39e67ac2ff991f439dd048720c1956eb3426bf3ab5aae2772a1e4b00d3a25f477f789dd28471916e894f34f2bec834d2277728ce0a35597a9e1bb5e6f4bb447e906cab7209dcbf0e61f21e684f4a2dbcb88c4c2d294ed2d1ab877419eb2dca4963b458a4c26f2f0ab605f47305715fc31abe606433aa26f4bef7904dd11cf3672f462ff6caee9e63b49abed67918264b14fcc9d8a538ef8589a11cb33beaf69cb653f09e1f33ceae02d577d1592aee5379d3d1094f59e7945b79c52f))))))))))
(br 123
(br 167
(br 161
(pk 5 13 0x4dcdf5b81cce83dce77d959d66b7a1a35b52eefca6b7f31bfa51dc5e5f)
(br 141
(pk 7 27 0x160e746f3d9269b86a4dbb3e9cc12daaae07ea29f84784dfd7433ae2e69a19ac886f1cd344f3e1cd257c13c99d54c772f9fde1438f24d1f963c2a76e43979e11a653179fc7ba76ab6a29f55dcd1108f5c8f175bb2d59609d7222b82e219bfaecc69c2275dd67bde1a831b3777dbabc2562ee263c37a997d253a798eefda54275f0ae2f8d)
(br 143
(pk 5 15 0x1fce4dfaaeea47c475d82e6fb318257743d7237c78ee5f36a83537d2b43)
(pk 9 26 0x1285c04aed3170a9f05e3d7275a244912b937ac291e8a1abcce62083f0f0291cbf24851eb51fa15923d45139c182e5db7e22a38fb3288732fc2b3785d4665f9ce7cfa1f20e1f1a479062f8d0563f7723d4cac89185f4540e56254485d06bf339d53c6bc239aabf3393c1dbf461174185661534d5efa4185824fa0e7d7981d9c4fa2da9d624078f5314e0e5796dce096585db57b40edfa5c855823b9ec6a99c8e9082429b57af12816fc628902c1b6a8211f72fada81d4fdf3311c8fa0f189073b738579a24bf4f02b398545b50389ff59b824f6f5c1bd1e2f3ce9da51eb02ab6675cb03825b5bb9a16e0c2ea275a9c1661451503c31ee144e6cc661439b4c9e07d0545d59bbbd706bf891eb1ef772bab90f469371bd14d2827bb110de2f5af3ea77d504f5dce54138e77fdf57cc0909ce71e92354610ab6349a493ab28791ba67bf358ff505663d8fb3bd54eb0558cfeee9ecf69045e1aa99d7ad7491073a7bfdf66764ae357ae75fa8463c1addab14c418d15cee88ecc59549a3d961b59deb7519b6b1e15c8f878339f379585c457247d6078318af564f6a1c75b907e3dac93e143b7))))
(br 104
(br 177
(pk 9 28 0x3986fbfde62f2716ec165d6e15e78ee452feee48b644ac56b7159e7e51e776964d4380d1d82d160c576f27683338ad68abe6e694e8ac738656e58bb69b31aace0b5dd1dadc2e22f2862385298cc5b53ab95e073087367ef32ca734abbda2afd73185f3e334d923fceacc2ccb068cc47f219ec8cfaf5c66ce75cb89d79b78a70c662e3308e93d5a60fadd5a3ba1899d4cecba1e4ea1a4aae7bd4c282e6fdf924f0a9a5af86fb3298928a542b0d6c75e2911be7bc3914bc6fa94331aca93a5b9dd11ba862f059d5108b6becce1dd241c8a6f9ed0850d453e304ce3b8bda4159ae917a0d7e87110a5dc5e5303a89d575e22348896d6ba1eb3ccdad95353e659afae1539856fc568e6a29b9965ece2589d9611d5e7f1af5bafb3ae0d3caeeea9375c8f81a9f41afc44285f2419d5ec7d982a0dbe27415679dc0c7ecff3f8297d818ce6fe51514c1d34e7c94351564900c9a475375c15766ea7ccb875b5e696543758e8e43abb720a1ea22715e595734a74275988b9f762772e73d06d8b604eacb93af6bd454c66e9d114b1cca30c43facd24ccb56e7977220c64ef5ccb842ad7955ca6140769d35dff999e19d9a6bcc565174d7fb5)
(br 197
(br 143
(pk 6 26 0x25b48de1a85d260ed96920d6ffcc77694690b75e39857648fab57a5e9fe331556f9a8afd812ec47924ff8e6a72de8f89816be51832b2f619961479c37d2f8a9586f694953)
(br 115
(pk 6 19 0x3ceed26eb8ee673fcc2bb9ba575e3fdeead0faa64733aff2e30c319ba3f932e8f835ecedc0ec5c03226595ad7699e77a8d5bab7a8a665e34ce57bed492b569ab5721bd82183)
(br 87
(pk 8 25 0x17a73c57b35389751d6bf9976fe79f91bad54f9f634bb7b19e58534fb56276a751a8e4b73e0c6e92de6af66901e072494d216a87fd7a3588451c6e91d375bd5718a3545d781c215eb6537df362d59e7965b08f6b8faa21042a607611aa6b1591c2c29d1354ea9acae0fa38212dbcf6a11c16a25b1ccbe677be6ea7c3ff9717aace9866e66ebdac6bb5cf7d1d51c51c66b67b9840e30e9a0edccbbbe33cdf1bcff492df776908b16565adb20ed34ebcc2267d5d3197530b0df6b8f7d7658a679c94b1ad0e0b6ca6c1906be4f8d6ae34d3058cbf99eeb5a51f)
(pk 9 29 0x248ded675e57cd059eecdd1a158cf3a137dacdc5f3467dfda6f7d64138d4505f2c8317d4d0e8a8ec2f0c35ab26ef097d768349a1c5e8d6585dec6bd281cf654d0e8a673dd1acdc277ad53c2facad75d84c01f570fb59d1575eb5d9baf668d70daa338d798764fc3cd269dfb2e46af52c3353b7807cfb7da8308d5d251a0ec167dcdc44733ebd8b16d93746f14c1d26696499d567d256b276691130846aeb7897ed1ac3b0effd4ed7a5f8d3ea88ade2e115b0d73e23af4c2172fa4c4a3129c33af694444d9628e94a6abade8d4b6a9d7df8f755fcd97ad176bf34b30af3af3861334b9b8ad1f1797eaba4c2e7f09a7ceb4385e738d1ac88ceab4f8aeed159b9a45e8d43b4b0634afaf4d2baf52bbed15e7d89557099f6357e672355905e4cbf5a1d73e5f63ad5af4544755de13397dec6796cb8f70b9a5cf7844441d92fa68959755c166620df873677954730a1f4c67dab3db4aad468896da6339a1355def90fb2cb9af15e8793ef66b73cdf79a682e56abd6af4becb49dbc228d3fde697d70cc471cfafb5))))
(br 187
(pk 9 29 0x3ed3548644a7f69eebb5ff03f1dec9f68cfb6bad652bde100f0d553035956f69b370b1aca76e3654c9435c329ab23ed35b56ae35876454fa1c3c2e33aa66b5dcd2f42eb75ddae10642072b584e41aad6ae34b78ceb5cd2df0c4c007bed6766b302d34535d83b7d63e5be6ab2cab5cad0de1751650d535596b22f9159747832deada634edfb514ce4a73e9bd772988ed3665685c357856f7db1a56a361e0dde8ed6d92f48e6ced6dfa843899fe4d37b6447aad75da1e17436945f961d48ec84ccc9ff1bf351d95abe0d5ac775db8b7ed0da517a58fabb9be5f6a8aa7c5e75a9db527f8b7985affda4c2ef356731167c9686f7a9c5ed301b1f5edf9b2332b6995bb36f6945706171159df99db5d3a3cd777d3fc5ed285eb181e8ed76cd1dcb5e47d6bbed43c2e7badde4455a86ab85)
(br 115
(pk 5 17 0x4f8beaef319aecf5bc91f4dcbbed26b4ceeeb8ade6bd55da63bf50ac356935ed06bf)
(br 192
(pk 8 24 0x13ed776873fba526ad1cf8be65f019f5582f331b5a0ab5d689fb34ab69c3980976660d5ab34a7863484cebf70a1aeda656a1aec5eb3ca53dd5701ab7543bd839c3cee17fab57620fbe568703e94a773ce79d7aae7f008ee8a2b7850eb4ce9daaf235f9ba95aac852b574aa6358ad8d436b09baea8f449acc6bd0e7bdfdaa6991c7bf16e79efca357c9d7613a3f5ee8a7ebed47d51ebe5ceacaf37850f01e1b6acb803d14cc276e1fed20145435f8ffd2a74225326aec44a556076a22614aaf9e29b3158ba4cebb4d570385e34ebab2b714c756dc2e2391aaca8b4fa96e75eb5e72e432981abb7d6462faabba85ccc175dab4e8ad5b433df6b6f)
(pk 8 29 0x1375677e9d9711d6e1dfa7f7c5796bfe8d1584d1abb5f5bca71ccb7d5d950f3fc5f7a659fe8dbb84dd5e9405b4a473d66967600dab0e2b1da2f7aeb6354aeb4bd17c50a752ab75841a9daaacbed29d6cb92d1ab72dfdf0ed15adadaf454ecee1cddd43d9e3dc57d7f314a2ba75ff7be9d80cbebd4531f3bf5ab3d6e41b6a4dd4e532fa1addd1d157ffccb725a768aa73b8add746affdbf9e08ed53dcbecb46bf6cab6bd76d2acf785b18f5ade8a2f3af5b2665b1f17ffa3f3ca7567bee8f6e1d6af4cd3da95a61499aa8ec8de8f6f1d6a7bb2b4619351258de6aaed0f149a2b8339f5))))))
(br 181
(br 141
(pk 7 23 0x5b43d6cccaf4789926d6e7792dcc4eb1213f999d0e2f3379a2b43cb197267cfa31ab90c773f81a6b04faf0637499bcc8f937389c5e9fcb85526f62dc66354484fac699ba4c31ad493d8ee8f2215a27316af112cd1a2f3dd5775d6c4ebea7f3711db27d670ad9d9717a3c54679ee9f39b6a830ad9cb64fd14349adc886a89cd41)
(pk 9 30 0x2f93d70345e0943aae9aebcd27bab16e341313bfc0fab24983907a5b5b2e098b68a2a7bbeb9cacce8765dad97a56d56e3fd5ae73da6b2a284f251e0d4a84ead976582587daf9eb79f07bbeadf4acbb5895d25f65a181a6255c88a2ebcfb57049ee4b084abdb87315c6911bf1ab120aefbd74d65c5607fae4a515bb2e0ed7ef834ab2d85784eb6824b2968985973dc0e4fdb839a0a3ed62b31d3052fd4e1eff47874a3565de48a5e92a726eca5f2a17f3c3af131dff982f5ad70f81f6976415d2c78ff3d679bd656e1380b7ea32462ebdb2cb9310783ff401eac13a088e10ed4a20e1ad58ad05f44c695fbae07309ee2b7acadc8b3288058a55da5b293a502e3d12258de928f15517d2489b03e6cd0d3a2787fc2b31b73dcd90a08cfc927c4cb70702cee33bcadd25fc7f95928442439a586b9f2b63e4b45e716d359bc7b6bd424b2f9973e79f499174a2f1063c9f3993eac277f34a47a49ccad6c5b05a74755e60a93738c589fcf44804dda70970227f9ca77f3553b799ee8f8783))
(br 174
(br 141
(pk 7 15 0x15d5daa65faeea4b220b4d2f9272c65b9eb4928797c5e556e4d5656a4a34afbd515808d409e37ab9d5ae92f95988724d65f573adc66ac9d9593e6315c30ebc6955bbab9d3402ad0aab6cb02862e0bb378f)
(pk 9 34 0xdf1fe03ba8542c69a57590f031fedf2364ba40579c69df37c60799c069a879cd4e7d1cf2c1539a686f0a0d20f53978540439a5883cbc6fc96963c7d02e953d4e4b65817ccdf4842103a8f3817ab9d705538966b2c41e71a6dd5b31dc39ad3da194e563e8d73a528bdd287a25269c6bca2d5791ff7e04e8a1b9eab8955e2b66546a8b888f68380fd4ebbaab2d2892ad0f15c3d3049447ba701ab4eb7991f04b9e7339ed33edfbabdc6a8d5a767125050c738f1346a9da9f9c46f5cb92c6943d1a9200b9d0415c2d1f6e7ecf796f163535a5433133a399128ad8fae2f748a7ad27655771779df4a357aa2f7b0bd57b4792d58fae2f43dd28d31647ba7a91b6e0e6af17b3199d12315b818579cd28e67fa3b758074e1294cd6e699d92d1ece8bceb48514878d4d7bc63cf7986aa9eb473922b1abdd1c5ee785d6e6998b3746ab276b2dc43e79a4310a667528e9e3996ef72ddb842b851cdc3d72dded03e21042d529f62d44694ec240064ab1cb4a030ae0898853da4d0b1cc0f84e734ec77058e42bd14127653181c780a568244a7adcdfe783))
(br 172
(pk 5 10 0x5b5649a4878320c2ab3ede854dd0115d3192c130ac97bd4c65b43b2c5e236f)
(br 188
(br 69
(pk 8 25 0x13e7dba93aebc15975fa1d1512cea1e666900aae9db6b574d4481d973ce18564e86fd8076f49abc870f3acecb72aeaf6d40e83bd1aeff8ad5abe7ec4ecfb6d40e835eb6512f0a1ecb9780e732b4864f810adaaac6daa3b5b97c5ef7c7320c84309a5fb49abd6e66d941b6b14909599921da8afcdd3b24eed2b6aeb611670bcb861c5beae02a614ef56efd9a45e96367c2ea49e6eab8a844bd7acbafd125e856750f00aff97d6f0ef9cdef33b1f7ed9d2f89d86f373d26013cceff472f4272f87152da99e696fe752dfcd6f5da2fcb)
(pk 9 25 0x106f33f85e550c9d332dcfb64be90e0cc2cdc2e355993429e14dc6bab8d9536d6b467d73deca5f56bae261555da55976867c9cb13a92ad4b15e00f14e1cc207259fceb1d57b5e40d374cf7a1cd15963be0d1b30c27130c1b7998e466141af271df6aa0d6e5b1cb9ea62fb13fe60af86ae3eb842dc9ddfa2355beaccfb19c29980596692f082ce31f676abca4d60c1e15f16835b81dba1cd0c75d356b055701d84abfd1aa4e80afd6e17374164935e1099370b9ed976575c72bf6750f0541e89348cabedfc962bcb453b8f641359fa6160512a8eee85c6af53fb6409984fed57b487e413091053e885eac90c5e1705374d5395b8f683afca858669d11052f55a411cdf4f6c097ace4e79834cb3b9d76b17aa66b605e5fc936f13a53111dd9b87357804f6a633fccca8abfd47d0f3b))
(pk 8 20 0x95063fe51cdc5bf67b43099aa8ed7a52a3d6f106fe2ddfec17fb32596f534316e0e3ce7906aef456307e84d56fec08ee934eddf23ce7a9496bba4c733be5e1634d4fcc41ad98877f647ffaa2677985dd1fc9ec0c79f3374377cc7904cdd1eb679988e624ad80c62f32f1fc8e57c51990e0e1c0520d584c94ccad4b3cd3a14fcc1cd502dd49d1ccce28b77a8f13b6f0b715d64e479d78d0091eb6867f813f20941e7f81c6257ade86937bd591402f61ab45cf3f824ff30a3c134f12b657e828719f995)))))))
(br 119
(br 114
(br 206
(pk 8 22 0x564b41e77caab7dba3b6ad30e88def0aa795e162b35ebd0c5ba9d925be2b6b2762bca499f259dcb913c2c62e092cde2b25e41bda63ed41d7f075546e8acab0d3835eacdf7bcaa2f29446ce2b2a8bcb84f690a0c9e2ae8edaaecbe77c9dc52704f671385cdf112b0341adaf2e100d03d215d8f6c5081e1655d1db58f1d50e9ef6775453dca4feda9ba77c423331c1093a7690e9ae46eed44f6a84f271294aac97a66967d27b6af73a5df15cf89d138caaa9c27235ff29e38a3999aa908885ca4258319ed4da95e892941dc914e0793f508ccc932bf9d489b90b889ee4f2a99895b2faa76108c9e66e07984d6435ea43fe6ab895c35ed1c2e22909fc6b27ed59c63ae5ba7bb295f3)
(br 182
(pk 7 26 0x77ddd29573695b583158bff66b3473742129d9d3b1bbceb3c7ad5a539194e2f2a04fbca7f311f1dfa7157980ccceb240f435141e54505f4e539ad58ae3c2ba534acc89e71ac94be44a99551a4e4909fccef9247329978655439e94898d434b14c0b2f59da8a8da2a4528f9ee251442c8fbab4d4ee8f8e2a8498f06225eed4ce2a3e5331aaa7e69d)
(pk 9 25 0x27cf36127874a3d48d3120cc912ea8049d8c79c7b00a1ab1f53d44c253d9125d773862ac0d17a253c9652830b9442125824d1d3b6b753309ee71cfa521ce894e3a53989a39ef9aa06517b52129c246b34783308dd3be9d97d8c256e63b11456b18965ee71bc7da257721551ea30e942f8fbb185a531c6344a5b16ea562bf30851e4b4b8d653ab0e94ee75241a755a8f55e8e23bb9639f4aacc668a87e6336900e0cf301ba71223b8f23bd35223e3b7ec5ec77a6477a5512b2ac9da799f63b233ea5cd3e707ba3e06955440ded031a26705ec591f25da573bde75234695527685e06963fdef569d19129a652a3b279e5705804e09eff334e4818569d05dd8aded34e24bd5645f5ec1e13f39b2e74b015ed2f04773a500d547b5f52f58cc714e98fb442c7bc18678eac8a5ed20c940313aa8aa97569e647570a4a842477ef339cf9476a386bea53955a6cc21739ed0947b453fbe471275e8b4ccfe99c6b44a7820793b54ad5a0aa6334e9ee25cd609cc59558ad4c6b0689e1099fa9f599d4d71e1888cfdb34e8ac8f6fd2f02c9d2b2867b5571c530d6f6d38b80b7471173a197c4a092a23374a63a2a8976b4931ef4d23389694451a8696af)))
(br 99
(br 159
(pk 8 20 0xc0a4bba550d5032743f81a4d144828750e2e55ac0b470d49d088541895d6ef8ccaa83e72696f079a52e3990e4e89c8c279183b2bc1603349f8eb0fe98d7d9055a1ca6b715f39fda60544afa0c1641a7487bb39cfcad5539d0e971cce74391baa44c1e579fd6e17acb7b5dac6b44f74d313b276bc083fea203d92761aa3e8700ded0c49721e139ee7cea732b3ac380714b5da5acbe7e1384f3e5f3fc0cf9f57c543bba5de5712817727f0940eb434a1c65b36ba283b01a4f391aaa3302b4c64d2f7d446b340b349ad6e561d07612e050ea6542b6e4af4927ba8197d129f5d95925c927e1d0ad27699fdd676663f2aa695c38fe732e44a39a75b567)
(br 195
(br 187
(pk 6 22 0xe789d4ae79e6ea6356b3b5724b88ed3e9c669a1d81db671c23bfe09da650633b4654ed65d788c1da42ca833f03b0edc4a2b0d5e6b76768fc4aad43d7a53d51a279854cbd4fc494aeeb57)
(pk 9 44 0x31c3a1700d39a73b52b8d7aed57a18af9a28ed9449eed8b30b6a6a8ee48495c0f21ddadc316aa67fced7853cd448bc775b5ed8b57858aa8f948a2ea0b9aad15f8e51d9449ee79b084634e8f9955b8eae76b6b7228f9b470a6545f8103b0314b1caf44a29eea251668d4ec4ee8bd8cc0c56a9b79f1768d27870c7a7293dc3a8930b6aa8eca552af681acd5e93a7b56b022f75d3e8d43758c23bffb5688d121d0c42c77e1dd56e66e4afe3471aabb33754f7d6fe6909ed830a3e78e67d8ac6a3dc3a2354723e30594aaaf605d4869e75b7469c0f872a15fe6d2152094e25213f147ccf6ab8ae6b02865d8c8d6618d2f634c6ab67c3f33551294cfe4695bc20c62b195798e46832994f0db165177ca518203454eceb17fed0e909bf078ff1ac9947ac16aada8c71c6f44aae4579a901549a6dc75ed661860a9dbe2ac18f0d3a34e605531d7059f43a24a75277d6e43f7ac027f3aca739fec11c3d45e1675098cdf2f14de6ad2e0bdd7469394ca74b99baa81d9fba9a44f890e653ab8aba092e4f2760699919fc025344e399f6668616da8ac9d278fdcf525da530367))
(br 222
(pk 9 22 0x1071a566fbdeee97dbaa9c735f66f9ee1d27ddf485727bc2993d38e6ca8756528d1e762541eeb13eefb9d078e6060c53ead46aec731193baadaf00e0f2a94d10dea63179d68b9d6e22b929e4251bb3db24033ac23a77389f212ddfed35ca98cbec75c19493a533da7721c2b5f6eb3be235dfa292fe2770ecab95dbde46bac5e0314fa6d95c8e61cd4e624ee88af51bb13c0c3153271eea2fe347433fd1aaa53c1fef85798873baab84c0c95eb4d3cf6adaf531b658e5dd13dc3a8741e7e4f93ee743568d29984f7775724327eb49b9a4532f13eae17a2499d8acd635c6aa89fa7c092437dae3b8ed6bb50d4c6b9a2d31cc4f562329b2b984f6bd827a2ad3fc86ac9d299540c2b578f63de34146b227fa4cf84f493de7dce39aa39822af51d5c70eb22f0ea0add97baa633f39e4f657129df3aa6a985727f876d4a84943a6a7ab12a7611b1c4b7a1736404736d4c209d3eecdf02aecbd727f67)
(pk 9 29 0x16032a81602d3caa327e139ef02613f9531caf3b9aa2a84eff9d8c37a0d5df1ec0b34995e9ac735d9fcc7f9e9ce753c844f23417df3480d7a323ba4a68d78e49c09fc895bc844fe73544f2530f994e616389f69729d3a7f0e8f781758add1c5656e2dfce0c468f8ebe078af1d6df7542bfdf551aabd3fa7c54aaca83eedc976aec46251dc579fa0c3f553bb215b98698c908e6664b8a875cea7da861f3538c3720b0195444a79f912cdb567083e68a3fe341625510e80c860a90d3a1c1eb4bdd8040c68669517b27eb4a7533ba3f26c3cd20abddd847e11eb41bf611c9248d44be3e448976bb723404a7270aa994f5a5e27d2e25fcdb27f8055a25e379c2a928631129fe34c6bcca7cf19ba988c0b7692fb55a6cc331db51892937a4fdd5c0275e0cbb18b4301a1ccdd4df6b5897b73ae7e43ba79d1aacc709eed3a3da350c7b0a73a74975504fc76d5066b75de15aeb703487055512ab27467a350f55c2e694492f4e83ceb1eb1ddceeeadc7ee977ac06a20c61a883f38d028b90ebb7b12855a48d43f9e24939cc8dad2b554ff274dfd763))))
(br 102
(pk 9 29 0xaa53ab0ae3caad795b18e6154ac51c12d90eb2a7973ef9fef32a15d289eb7e71ce75bcf298e2df78ed6674f36573a531d0e27c6b642eaa4e1ad3da55ca5973fb64e5374df55c9d1cdd73dc2e2f195b53189e9635e04f699d724a15c7bf89e478e58eacff0ca74851e39ae49d6954c49bd8a9be39b2854ad550cfe4b13d4d2e056d7974cc44baecaa29fbe1afc7097acd0307cc6ebfc01e6f8c5a566490c634a10a7b4c9c67769d4a385def8749d1cc2709569a496869abe639dd5cbeb215fa8bccad6fd8cd0f648f3faa94c4f4b976620afae39845e7515c2ed9299766253aa9d7a5c4bddb34555cc68562a8d25e1f9d48cc2fb348764a6496b1ecbc8f871cc7b47de862b9a717c94971af4b1455057cf8e32eb9a7a803c63dbedadc0f1ada38dd66172f52110a760e6d2bab9ecc41095b15ba883358e1ff29f31ba63aabda2db1c72eeb4a6ea42a8e410245d1f1e66b873daf783)
(br 87
(br 54
(pk 9 28 0x9a4f578e133098f76c7d21184d55bdc85d0663aab643091bf8e4d23dc493a4b2e6340a059a638d352264d2334faed931cfc393af8f06ac0a93ebc83d2d123aef093a4bd98e924b34a242b8c53a652b8d0df93274febb43c64151a4b555f62697ba62646f5e31749a49a14278915aedec5f60afe6f1584f56058d14ad9debc7d76135f690856a60c831709eaf679c9309bf04d5063564d0a6925a252e1be83055675cfd12879a496651be4f7a2b10aeccb3e8d20d54569a97106aeb4d97584ffa92a18e7e12f60753feb75c99c1627fcfd210853b26b7d127b235f0ff7b140a65924e9599446bb4ac0983c713cc8ac4c6993be08c4aa4b9ffcceb13cc2ac87454165b2481cd04c6bc71898e9d8a0c14eb4c78546b5b2e42c731927414ce5c919584c133f0ff65349297a5)
(br 78
(pk 8 23 0x236f59546edb874bba70ab4e97694656e8745558f9c35e3bac527e5b9d1ccf1db243aa852ab1a35b48d7d711cf8661d0ffbaf6e25d4852ab765bec80798e6b1ae7cc2555146a0c959842d30ae0931fed75c01e5bc692e0866aae7ba8810aaec91a4ab6129d711e38fc1a6989c03b71f9ed14b725696a38aa6b5da6c8479e38a5559cadba46ebb3b41d8acb5e3803c4abb451c4bc4b4a673547e75d5545213dd575788d5214b2b4e7fa38a60d8faa39d1d06b6670b1ec2b2abba0861dba035ae90951d9f296c1237a689d698078cf647e652aa6a94489a109ed815ea426b00f37512d92ab9cce16129ade645c72713)
(pk 9 30 0x2bf1c4e693d65d70078b16bb4c7480f69473162dacea955571ba2617226af15d2baed3481a1d35b4e8944f6212e6698e75c6ed175ed30e8c5acd2069ed7842aba692fdf0dda36b8a38d655d98e4f6bdf554c66b209aaa68a3ad76987463212dc1363959ec21b955d36a3800f2a95b3d902175584b7170491389d1034d63155c15124fb450eabd72c731dbad90b074a2dd525c9216b774ad8e1ff2a874b644baae7018ddf32436e03ba63799df3ab0f060b6ac8d73496d9086e4b9156c84c2f442fc54d52454e89d56d3288ad48e8a41ad523435a25d56394a9d80dceeb8b61617182399acc1aa387fc3a6a8a4523a4e8fc96ce25d849aaf20e427b8ce4b374b7b21fadc4de0e396eaa6aaae63de98fb2f600784ca41669bd84a0d5bd104b6e61153dd9f69a77c2e51133592f548624ec78ddc78a122691aaa4e8df00f5ae3bdc9581a0dd355595692dd1cc372b5c732b6b173e62725803cd6f7dce0b2328b59158c49f64b9554912a2037beb5db26b4d29ca2a9591715905bd8af189f8620b3aa2da909224f78e48572d2b1f5474ed1e8ae71aa3595f4727401e6b20ba279dbec0b1ff15698ca21253cfa1e0c28b5beaa1daa6b241d472d95e8930812f6f740f)))
(br 177
(pk 8 24 0x114931dbe17bcc456e6123568656e61279bd67e63a3e1727d49124d6652bd2ffd685dac924ec8c2c233131c5ea6332984d7aad290b88a1a2dda0827e2b99a745db3d280b8919c51bad574976cd435123f72277cc730eba534d57ec2e4dcdf2915ca69f694d6cdc16b90684f98f6f2406ab99cf73084693126a85c612243e915dd729695720b299dc275984d44a5544f4398e73c0e69d6e70fd6c9aa622638557e18a6629098e2fba382ee56e6ba2301e02669cd258fa1dd8645ba20d61a690d4aaab04fc737d9a28cedeb5da0691f2dcfc3f864d5300c2438246afbd663846acdf182c096ca67fa1dccc731cbe7cc25ba1aa8a62e24cd24e53fc1643c086f9f3ce294d48cd0ca64f454488daa6394c885)
(br 159
(pk 7 24 0x8a2301baed6131dc157a5632f602ddd68f70f1ef1f18914945649ad17af877e4aefbecadf09ef4b1accd5493ce2ee1d24c26f93a320af08ee2f2b3aca616faebe03b68e47cc492962992d764a552704ecc964e8295955fc276992c4a4f048c4c217448570e82cd)
(br 195
(pk 9 24 0x11419f3233ccccd5625449eeca8b3e2b35966159f8e8ffab935547b092a334b1fc5c56868aa49a2f2e62a1a98cafefd85cd509e2325a25386a8a878bd764b29cd44a1f84663f91a88fca49e514d53311fd8110d4aa82d847edec52a995676118cfccc7532d8ce764d0a0944c247996ca6acac5993d8461237ab5441d803c4a9e5db0cf3552588263dda660a7e5da354c45caba1d849c0ec04ad9384ea615c46486e58131e882f0c873e437b0afc253cb18c805764e9fd728943b294ef63f69d9d81da7e28557b29a293b1d95b70153f1d4d3bf60300ab19ae7fd5702c481d86337089aac24276f84f5a79a586385cfb184e6190c1aa227e1882b7c71059b94d12b7a263c54d1cc5709f8e3908cac4c6616279f82744068be3b329e6cedc67908ad6cc2d6466034fbd80a162e19abb90469d94dbd6613746f5b30203c9d876b90baae1ac9199d574d0692c9)
(pk 9 24 0x144e8651132b53a4b31dec1d1e7248c9d354963f16c2c4b7a379cf2131d0f762b3d8284d547b43998b6ad14f3e721ca98253a4814f77b810cf1c6f2da98ac09a246225f323008de0b53954963f29b38cca72613056503b6398b1f20aae3b8b7ce7f2dded2ee4214d38fcd6131dd9ca727a984f0d582aadfe01826570ef613b68e6bc721e9cb72411a7954c2378d76e63955da6faae279aef4669d448bd4fd321b544f530b92dcc3591f11f0a5f6f3c705803cdf0344a1309f7316c8f953ade673c7fc166513f3ab04a9e6f159115bf83fb99ed0c2ad6e7059aa327f55125054b74225311dc84e02627fdb28fcf756aba2a2427868783a00ab92118fc2816762b758b74d563b8bc27e60e887d391a24f60b45294960a5ccfef44956277f84ebd09e4f39d773a94f199f))))))))
(br 115
(br 105
(br 136
(pk 8 20 0xe61e1825a6ab8cb973fa4ddb65d4bb0ec66559bef65a3d0ed2b8b00a1a0f499f2682789e7e4cb38b2a65e6ba99aed8f8768fca551d942c67c729fe90ef32f95441251553b549f65e28e67d9f9a1c3947c67248b1a3355003d4a2479af91eaa9d0ce4fa519834cbf51a6ce273be2f75a8e24f474499d51cebd4aaff45d9386554a5954e3058121ce59777514178f8cf1d3c275048f89d89058cff46595cf3f240f1dfa7450ca69fca8171a23c2f4ae8f7231f5384f3e1fd634f32e129ac7e7)
(br 116
(br 172
(pk 6 25 0x53196c4b982a71fe02eebaf19cfbed6982d3c44a4f3ee116c1a1822b0e53e5c0b47cf59347162c755e6bb2937def45108576412c7)
(pk 9 37 0x669f3df95262f007aecaf5a342f4b97a9f17a359db0efaad28414b8c42bbed00ccb4b349ad1c3901bac93fa625c7564b7c2aa0c79f497539cd9c81e068a8eaf2ae8e5d83b04ef29967094a8d7babd97f5b163e9513f742bf558f9d7270a34a555dee936565dd451e1c93a73afa69a01baa2ab47375b28f835e926f5a76554d4130576ad21da384e7721ce68f3b5e295d9a3c312ef593aa0c163e82be6b2e257194c1b7d8af6e1671ddca8d060a0d31a49daf69afb5eb7dbdea73aa6e147c47c1a7bcbb46b653594d65d71ca0f3c7592bca88f962cca51c416eba3f984b897f795eced3058844d08400f7d509dcfb551cb4a7d53982d0455f7b3ba3ba903c562475e25a69abb093cc16a03cf3bd50ed0aae137d07adf6d8b178ca24608d1d6e289733eccfb1c96ccecaebdeeabb3b4deb08504035efd51235ed92685b4c663dd2eebdb28905aed48af27cbf2e19a5ca4bb324eb4cc44b8c57a3b897cdda38ca5e33f989dd5d50d78be35e014baecccd1c5512cbbdf752eca38ccc4874e8b6be7ddd4900ab4c8547fdde946bd6a723e1602deecb9f6c913aae892f09c177bf4188426eb370ae9773d8fbed034ea64274ebaf09fae8d049a5bb14c3554f13c326227c4ba8423aa72a73cdba798dd870852e27b37cb8249f0b83))
(br 106
(pk 8 23 0x9f8d2f9be2f7549bc959017122231333472aef712a5c3b97c4b963dde44a4e4e84ba623e03d2957e23ce7dc54f97328947252cb8171b7a24d3ab44f2505b2eaa66e13e94cb8592f34324d4b954550b494f997e31e7d3544f997874f113aa25cea954e46243b31770e33344f254114d472b1f9370b8f39d5d1c9705a7d51c821208f81a9d956785adf61ff46bde8a1ffe595d5379d4c65dfcca74118b1d70e66257f)
(pk 9 30 0x13aec275553a7960e598fce4e9fc554b86bcf279a099dd74ee492b913c9cdf7525d1efb42133954af7b86949cab762fcb91ad3e249694b041a19c70b64e8a97658ce1d9fdc435edc2cff86bccbdd977a52aa4bafd09d96d293a393f81773d1c5da793a9f7107609fce940b0694aece2fe9b2e5dfd2e5f51451c1615cd5035c5a67f077d1ce8ff54d38f103fac48ebd64118c4b2e0edf68e4d5058428fbb432195f3aaa863fe6cdd3e8a9da78e62a2daa8cffd3b9d2e1792f7625c06cb065961aa9cfebfe6cbb38350abdd27d29e65dbeb215c541649eea79d523c769fc1a15925d968f05bcd5e676f81668e0aece13b5cff45640b41bb4e8e034ce82f36053e8710e4ee71daeabb78cd112975680c1625454173d4ebb55d1ebd433fc4bfd4f3709f477873fc732f996250d1d9546ad39277635e5d85a5dd71a6554bbfaf51e0367003fc8facf9b833a3e2f454b84b641c8d45b434b80dee5da452a9dd3ecd30683527c069dfca4b8246735e7d75d3c93cdc9f66f2445931a770cce5b3d1dcebbcb17a777d47647bfdd79572e2371f73a3d26920b1e7dd3cc420581a9d9b8ab7afa7590fce6fe50ee1205bcc52f4fffb4ea9))))
(br 93
(br 153
(pk 8 22 0x249e5f50ecc8f13d1e5f33063f152dc9fa464fe271dc2914c94ea0e4d0e276f4be570c56f31af738b87e8f41c49e6fb9b9f48f79860d0fe659bbbab980d53345f3375dce7f391ac8e4dd2791f733e85d13250ca5e4573cbd934b765c17067bea18815e4b31ddd785d5a2735416ea83d281cdb9ce030673b8e9464c200c31af034ebc499bbd849e49e314ec74c96c69d3de7ad127de73cbf9e6cb1e19719a3ea750ccf8e7163179171e4956b8745f5bfd0b99b3713e48bd974d27752485cb708fce6705fdd28f783ffcfa52b6524a1af8777f29e3b09e68cbae3e3dfa53e955e8ee6686012b7b23)
(br 174
(pk 8 27 0x7ac9e6fb6fb4f1af04783355b84664a2b7953cf23e0905cc5d49c773fccdd07971bd4ae5dc7a25c0f33735e5d859f6b30fce4fb243a252943b70623753c0b35e661db71179ca33278fc8ee0d379cf25ba7e389e4602f2eabba8571a3e6e11c8cefbcce76e8631e11daa108317d67c4b766e3f3d85708695ce779b88b888638e710902d49e6e27b33f3d1cfa21f6e7286c704ff47e9265cee2456e94ed32b9ce60ce7cb8e7c1a1857048679d5763a76b99883956e7520a8fd7c1a188c918f7998f0fd7720fe9ec884f3313cd2de0c67d721fdf63fd9cbbad269887212cb9c63c4447a541)
(br 124
(pk 6 17 0x761dafa3b298a735d4cdc9d924de078ad3782b5ccaf34e0ef389c7b8746bd9b1cab8747fcd1dc8f88e6aa1a789e27c33f1aa3f89)
(br 172
(pk 6 13 0xf30799fd13aa4878f31e24872532c6628f68aeee68277be1f4a4394bcb1cc121cfca73da6faf51ea8ef320adc21832f63b)
(br 181
(pk 8 19 0x20c47068f333dc9e821ff1fdc53849e56ef8be933fd97f3197e2f32b704d53b9e62f5ccacff4e14ec777d3f11e62a4b9d38821fc38228941237527a7a681a6f5ba9fe32867bc732e127bcfea4534ece7138c384eeb798eea7c085ef3047a5c09fc313279ab0c5aa3fd9a9ca857d45ed2b1ccc94415393d068a2b2427702a72b450ff4a1615058bccd8e3d92b2cf3561d3cd4aa39e62a1d5389551d96fb3b2a3e94258900f9)
(pk 9 27 0x43677d03156511a2866ceb5c82ceefb752b33454f6888ce7e86382820ed384efbded8b0e9af13fba4d279890e8fb02b71995ba8bd34f68a0b157d43d81230ce46138e10ecc468ed51d9416ee91f604f6ea2fa7412b7c7920c9fa2a188cf6fa2b8fe2a758c1cb99b9c8cbbe8bcef8a5e26a88c2b99d24cc06a92b0e8a85def79aff92188d349eca2d723c71359c62cb1bc9d66178ae52835b89d3920f2e44a1d8ec0bf9c4be54943f1fe5f65daefbba166fb2e1d6ac672f3131c62dd1ba29b3806bec7fb3118be0193c59349e7b31e4f513596ebddcdf11ba8e5972f9dc93308ff66230ae3943d0e23078cb926ecec4194b63bdc098e19cdd56826f58decb6045e00fb9866522f670ba0c2b8c4940c55b38470c67f7d06b72ee3ba25d483ca0697dbac0bf8dd188c2879fe89112af0c666bdd749938178e33b1cee162c8c232bebc42f27950c7daa562acaee988123a3bb1c52ce18c1a482ded1fc52ac8311c92aecc0bea0bb2e2fc1938649d3da47cfe09c709ea59fc862c7751189fe5c51431e8e2a6e1418fcc7b7f3a714c274eceb529e585247e66234399c83412ae870ae63a5))))))
(br 114
(pk 9 25 0xef5ae632e9e0dd1cbd7db93edda3b1cf839f20d545efd185553a084f783c8313c68aa27d29a53fb317383012ed3e4f43798ca9d5e17b4a032db2895d401d5dd42c772a753edca98cdf4a7237b0834dd5445267f895157619ac62bf2c838d13a7c9fce5e8aa01e5aedceb9c1b4a5794e3ce233b93895e5b0856b99c73151702eb92713c1797fa0bd38662ed5173a58f23f9e59e0d1593ed2b37217ea75bd29df4880b29cabcee5971d5e2238dd226a84225176abd722e30848bd35ece4f23738b9883b370b9eca7b5da95d55d4f7034232253a3e12eaa127396cce6eb3058945474331af46dca0cd525c4aa71200c9f893105bae755764b89401b2e8fdc8becc0d2bd307069c35ecee51d9ac807970b3ac9f431ea5ee5caa030d7929996d5ee719b38625508fcdce2119edf654769b2e68e53092e5a7d1c7b24aa8c958b7a67bfd4a8ee70b14aa69e11fb9197472999dfc05b304bdf1c833e95a1ab5fc06bdf1592f78422b32eabe61ba9d699fe536584206bce765b339e6576fb1aa354ab7083be59069d0ecc7354cefda249f7a65658eafde707435e2317b399b9c0eaac491217fa2b2b51cf79589bbdfe65b0e8ab9e3c32e17f62a9)
(br 108
(br 136
(pk 8 31 0x25edd9746baecb3fc642ea763e8a25eee5daac72188122ac48b9971c99d9da6a85744b0a3ccc8202e4ed389b75f11376adcee7b05e4af89ccd1a8ab5c653e7d0b4365a49059b9ecad34cbe986272eb9fe1d93494fa440d0c46756fb8e0c5f7a3ac11ca7cce3b9fe9222253dde86739ff58f34f68ab76b233976b823d863076b98e4faac8c4128d0a3910274cbb6255e18db845f416615b8ed01681eb747c533ea1bc9d339aa0920b828abb12a49d52e7b1795b1eae31ef58f9a39aa2f333d95976aab74b7031d8c9c8f9f1ce5c2faba494ae554b912be13929f4c9d706977d483a5)
(pk 9 28 0x31e94678f37598c5d73099ba3c4e17cbaaa2a19fe6957c51de6c0cd65c39872260ccb988cec23bbed0bfd2251f1f59bb4240ec628fbd3e8095547a4af5f44a7fb373320c1dba0e5f4a695556bbae10bed47a242e3111f754674fb549f8625105841219e5edcb765d6c2cbb5f6a3c8faf4126175cd2fd128c559a520c0b47fe92e8f129aa86093099caeae490684fe5d15ce75b9ef37da1d05e250e250481884bae6ec4db88fd5cce0c212d99cc3d456409894f894d52b23e410b9117bd4ea2399cc3971af04e988f334d1af04a0cc44be6e4d250c55b4a7d65c2c665b88aaecb9ed3305b09e623c18244ad2e04d2a256c898d53033fd4fafa4d05ceced5ae3123e25375127b4345755eadf1c7d5f0356b99be39f52e2bb98a52a05f53376a84fa5382564d59c20771aaf))
(br 87
(br 113
(pk 8 26 0x84b657ab28a798843aaacf47479fccddf691c55994e16d323f72151d1f5961171872ee71d1d9e3bdf31c23f470630185d8fa29d65dd3aaf33f02a3a579f8498e0b3fb4cbd09495d99b38a66628e8ad2b373eb2667dcdc725b5f24b1ef43f557da109f72e338f35412254f1ce613d65ef87fdc0f75c81ef33f3aacdd3e04b389572444f3df1cbaeb7db1c3a6a8c4cff9daf703c17f4213f8249213e3b2da6251887e9705b385785b088f88f95957951d9d97b90af04a5c9e8eccd0f491973d971e13d9f6af65c6099ff3b5ee078426e1479aa7f44bba8730f38893f3f8aa0f4ecacb9d4e28e0b698759718be8b8613f5da6a91230c4a63cb82ceb0470bb93383)
(pk 9 26 0x4482b27e6154763eb5d1ffa1711f530fdee116a894cbd5ccc6e91f568cd857a3742cd529dc8470dd2382d1f5bed3e3f128760c1891a0d960edd752baed7a41e5ca62555c2466e31cb8ab9bb0612255c8b16611baf70fc8e1d34aeb1ed6cd642daabaa676e05a25a508a5cd555ca62de26e4ab9181a44aa99c791e4b824f6fa6625d30cb9f8425b25c81e6b26111b4c167b81a1266171108ee40b6ac5012fa1d0b8a647084c4fac23acb3b525f5547993e6e6a8cb8ec1997ab8473084247cd5b919ff5dcea85f470ab06091533741db895131984252366e557d830598446a8e65cdd11edc210e99cb76b91a7d0beb9e724fa97355a65b96dd53dc5b662248eae7d534f2b03a7e32ab08f7a4f57adc233ff2e65b90af56c7d24aae75b0fcc44f5f13caf11c46e09bebb5ff2f9fed32dc3b15ddd7231663828f93e3c4bc53eb25e91c48cd9f6bb115ea1de676bdefbed5dab5da675446b915eeb32ecff4bd3353c7))
(br 159
(pk 8 29 0x4f97337cb9d52f938eea570e9f8d50ec0e9072e1605d5c44c24905bac68e3af2f725db9dfcbb068aacdfaf02ce4cb8b84eebc7755d7241309fc075a658a8cc2eab984167549dc1184cfde1fd6847ef87fd7ae4eb3f988579fbdc1ff0782da3c185ae7ecd729720f3330888ee23068f07c388dc135eb1cf39d53541d92fd709c970baae233fb387e11f8768e775769d9fca846036589caf0ffbb3e3dabec2377c1f91a49fcf74191c2aee91f01b7093e5b95438abef754f7a1c8ecaa49fd1befae425c47e1c8d9ceeb2d255a7f198ed759972e60c8c48fecb4556baf150583b53)
(br 195
(pk 8 23 0x8f9fbdcfeb90e9847f0b354ea80ccb8cf1d346f4356bac234b93fe0ed0f4ec4ed3fb3756bcd4c6eba6b2e3f0771d73a71995b2a188cd546984a84e119fdd98ecb816a63919493372b9a4d0ff374b935d64d56a908cce3ad4a259732e52aa4e89bbfd7a3fcbcbb9d93e07fb4f0a55b1a7fa25575d8debd13a4e65d4cac4be52b71c274a75a9ff097cdcccae689711bb85d72aba4a618c8eb26ab1dcff5eab49aa6cba1897552745532bbfd887a5d24570ca6ad5d84e9d65c658edfbb48318f3e8712e9e15cb84f1a83433f3098ef69d717a90bd3eeb21c9dcd920c59faa98eeb8a5544bcd65c168ed9c798a959f954a45f763fca65281b59)
(pk 9 23 0x1d2ceae473698042e3d60d59d74a1c67938de87a1a76437f0449f2c9a7263dd93a1eb15138e50d5475c6846522b3f0b9aa30dc973e605c18aadc56f70f72771d99e6294697b4d0c9d19152b17ac2b46a905e693a33768564f73f418e46f299105cb961ab8162f119499b37698cccb1f2e218bb28a90d3a6632fac89cbb72e04af8e7ef3746aaddc1d32eb9579aa11c47ce393f866dcb9c198455525de342753bd31cc74d56bde2a2f43035fe6994ab1c98e3bc939da7762bd3a274c44e8fd54c75331cac4b827194166bd05baf188657b8e25f371592ea734ce617542bbed27d9ee1d275a6273fde70f3af6e6995d5cc7ad09d2993c304f4e2f63e5c4bbed2b275ea5cf7be8d75cf718b37149c93a73f1c4ee5d540ed4579a5c4babc9d439f6d5c9bd789d97299beee185772477104cefb5764ffec2a9f90e0ccdd7893ad2e7be75e6e4d0b189ce758ee0bc731eae1943d9686e946aee37a9da3be5c7b25f4c4ba7425d9adc66ce3f73ab26b1d4f634f))))))))
(br 177
(pk 6 26 0x9697f0b1c9ecdc27ebcd6fdb2c1d33a3b73d9730dae69857da8aeec787a81c06e7f4af42324b9879d7ae2fec972b713b79553ef2bf6949d)
(br 113
(br 145
(pk 8 34 0x2f8ae5b18ee53b894a9b9e4f7058eee84f45977490cffcc18c2bfb01897870ae512efe87aec022fa9ef439ea6bebdcb14c8fd738a62eb99ecf3042fea2221ab9e14dfc7594df12ecb6573defda8d51137c8e0eb6b7320f11f9cea5795382f67515e220ded3c3f07f8eeead705a9d2e25f6a7bea4c26a82f731e115009d74e15eaceb2c3bc38609953004f7cf3a4659de714c0c312faec3122fe63ae6bbc3fa7506ae7bba553ebb5cb6a3f1fd993cff5dd06e70ed58fe14d5afb82bb66e2f9935937cb937cff258c9ed0f3363b82bb45ea9f0772fabbd32ccf3b0b8a77773ec8f666bd139784e5dc6d55bf84e554d6b8ae0d761993b2c7ac779f0cdf4567f9ce29709dcecba7caf4399db27f150924d2cd93fd28a4e3a5bf)
(br 151
(pk 9 33 0x7d19c60d4701b8bcdd1ce282c7c316a75796d9d564e13f4a1e39293d864f6925b1ed815da270b2a1994ae7bd8cfa3a42f3ea49870733314c79d8fa43ecab7504b6a8a05b0a4a1ecdc55fc6f1f4e8f2782cba42379fc045627cb0ae9da65f3d8574e0c726f40b5ea29ec2b07054034ee08af56671bcdf48418d14fe17f493f33882d7cee0844fb56bd512bcbd33564771592a0732f656bb1cf6b2e159ea072bc02d965dacc7d3339f4d79f50411fa381ce4be7d249dd60a96d6e4922bb90b87473d28bda70c24e7f43ab6746f43c82523bb4a7b33490a4afadc91172cc18b32719226ebe378e23044e37a2bccaba97e9c2adffa7f19e584f213cd215c9fd0ea501ce65ae1a93cb5e3d618cc08e6b90386a309823d64ff0972fa7f6704ed00a910657acf3091f0482cdf71ead3389cc9e520763a58c350b82e75cb0699cbe1d1dc877b9301f6a03949d598e644873cd6ba9cbe5af63fd2e5f6b399d65f519a9c03c2fbedfba67d06b4fb51edd489c5e6a7338fec2eac733175697)
(br 155
(pk 8 26 0x714980664734faec2f5e91074d9195dcff538c50e7a50250ea731ccbd15782ed508c8e563ee9ace2cc0e04f2fb204fad473adc8b68a9f2bc23b94113c3b8730eb02073023055e65d69da531cf7b1c74d51a8a2658fef8b947c8233c78eca2c200ae50f95c5606639046099a2a1f898e66bb984466b43e5fe94e4129ed77be0911cb6c72203ae76a7be11413641c4f5b30b6bcf2a338647757730c91d5dfd187af106c13eab1bbbd4fb95cee9056cee8b839fd3599c4711a29131dd40fb53ba461d7bc773375cce8394a931bcb639a2804c733e220b5bf66c6fddd951f6a558f8cdcc85c125b419f71c329e6719c9927b52f1557c93574e97)
(br 109
(pk 6 17 0x823085a7d9824d64165caccb33d90399bb8aeccb39957e9f7aeda84e4449eacb6d6e74ac7)
(pk 9 32 0xe6ea3ae92549088d4479c85ef92378a918e6a76619c719dd8357efae674731da63a9c5ee0805e174a1c6f37da5699dd2ecbfd3e97e232a92c775ec9bb4662b8661a877bb75eeb8319d733f57aad0625cc7d8e0e75e9ceb007af76a0e697653f954028af35f99d976399a9c5c27879a6a456922f6d4734525c775da1ceee4dcf02a92c2648f9f403de60966e3988ec7276a779b3867494b1c395e6f581ad6935da17051c007cf9ad0462da99d612e4c28fb1d76e0fd1052e090df4b8bab1f4e77e73a899a0c1d412d8e62385cd67d6704a4e3b290cdc669c726b3392ca401e616d41256970e8931ab5da0ca41237a1e933112692546156bb5ca1fd27be9f6bd73c338e15d97ea49190ae413a9cc62cb9dd13ae7e972adb50baf74a44a71929f1c7349aed60b2e19a5cd2e98ee616d42e7f5d8ab3acb9392d0f73ca57c5f13e077494a7f90b2acf4515fe6bb5607a1cdf1dcbed2a5caca5cf49e585f25d0e0c6cc8f98143c1b2e33a21d59287b2ff55b5048572ecabd45f312bc0c5abc23f777476d447810e88344d69712eccf3670cab19c389716bc8487611af0ff8a958c119242cecd8e33bb73c779213c3fef10643ae2555db3ed98cc575fa88257a17d9)))))
(br 143
(br 197
(pk 8 22 0x8c2c678ff4eb438ad7d12cdc2e33b9191536aada77215e2f8e4f03b6663fd2e50402d5f47ed19db8cda6fa75a1c5b8de08fac0dd9bcfab95fb782ff9fd31fa85cfc3211e5a35f4177e3369baf4493de5b1adc7ebfe3b97d575da584b69bae69435dee488864b1f61bab1d598f9f63ac5bf43a8a25964627b325016b6b9332d7b377161d6df923305f3bc42ff141126eed701777811992dfdce1feb55be8ac0f4a39c7e2d79fb77c17a78e1fdff4ed8c258a60b9cfef31cdc11f8bf952cc768e75e917cde3ad3ab08ee4f353b9d2120ed4fab7b790c8a34095bc7e8796755bbd)
(br 172
(pk 8 27 0x5bb28529e6c99dbb2e3f0baab4a04b661cd512143b319e38ee228265612bc677e1dc57b36949639195b057567f1b324672a4d7fc87f49e78fbf6010bb1c182afbf5516d04f6d10136f5f8afa2bd4ecd1d96d2858828716d5e0b74a3597c44f13efd6ea2cb6c96da56d5c4943ad15b12dd8543f7111d57c7a743ade238a39aa010badcc2539d0cd556f5ffd533ed0f6b9a394e3f5bcd53476ca2451c0e23984a698cb77b53b65b6a0c1b788ca4068f88f82cf6b2db563f7430aaade4de422533a4fbb33ba5fa17fcad388efda3596b3d0e1824ad2c5)
(br 187
(pk 9 27 0x5397f95c46f076e2d0e11859be694a84744acf38acdc35195bbbe01785c1476f223b893d7656cdf68167e6945fbffda1e07ebea3e6fd99e3816671205d5a244417c78669a914f94ea46795c207710af281856cc6f6a996b42b3b28a5a24a37611bf8cd444f251544f98e2f38979525dca618cde45cbf3f43aa94e5ae6a82c4f666ca580db75391f2b7d55516cce6a88e4f6d57e822aa7d8cfed22695c23058a3af817a62a9dc450e33354f32f9d54840e895111f3ece0f5040f2af556416a574488e675ae0757883a62bd1f155845fb83d51d88e77cbf55695d1c72412ffd55b997b50a35bd56bb372fb82d36d447760e52da5699115559211187720659baaaaec15e25f68eed311cce5f52b88b6a41ebcbb34d5a1de65f1df1c79aa9d55bde8ad312faf793831a8622cb536f)
(pk 9 22 0x1b16042a7c9f6b429c8e18438166e11fec5265ea555fa43dd15624eab632f905d12f45fe9193aab04b37639d56c53b52f72d1b6f0beaa12f9a352c1cdbdd417671842c4abf44b31ef65577616f0b3369a95d96566903d28cc23863772b4a33dbc83d1f21bbec766e098708c2fdbf1cf21667148779a9ccb90eab6f128ade7b50475bc7184b7b39aa0b11dba2aa58aacbb6ab705ec9215befc565579a2adc16a7234115e67629fc6402e926e1bd5c51cb8b008c8e6fb50f6050ef33f638bebb4765bca43c6f655cb31fe677e5db1d1572a403bfdfde083f570c63ab1cd9d604b6bf448069cfa56616c8ae885cbe13b4fe7ed490f95126533012fc02a73b8255fbb7531eb4bbafde66100ab5c5baa1c6f3f69554d305faf3319f919f531d58de67782876940b193ff5a43caee42bea770e6186f7be3419c73a3aa8e6f7a1fe8ebc9dfda252176d5720e7fb566637d38fa76bcc2415c95e3bad7a27dea2dc68256e7db0c87a65fbb1f6edd4add791b795))))
(pk 8 24 0xad7e2d995cb3ec7b72e30f39be2bbd66e5244390b05bb98d3093db504b4d4fd40b3adc9bd6862e21fa65aff444d3173ae5d6e5cbafeb9252cbb355fc732b16f8e947d2302f8a1eb773cd94b4319f71bd75cab42b94bccad4ebe4691a93f49656a7550eb9f1ccbe7f2df8a1dcf05ee4a4d2debcd26a72bcb6397a65e7cacb5d77f40bcfe39f57ccbb334b0f0d6af8217ee5449e563dbc4d68773d8e5141366dce255da97244ea0927889590ece7d72b6170bd65f438e6ebd407b9e229f2b2ef1d949e66075babc9f0bf9045768d1931d98cd54f6d10e79eca01b8a9eddb5fa545538994fb1f3eae5042121e19b95dbc3a6752728e94a37a56e58cfb6b22e79b52ddbc97b))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3.result
