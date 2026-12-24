import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x10005680065400320f1bc4791e18006ac003ea001c6779dd800191dc76cefbb5000cb3b2ec4001bcebbac781d58005dc0039a0006a749d1800609d073ce9b9d00042800521cc72e000ce729c939ae41d471e0018f0001e8007c400058e1b84711c1800781c06fe000986f9bd38ade4000f60008e6e9b9376dc4002d6000ca6d9b536eda400366001c90002d80000400410d7b5d0001b35ad6400268d5b546c1a9362d41b269e0008a699a58004f9a468e000b100079342d01a267cd9b3c7199d8002bc001a8cdb350007c80025c0033ccbb2c66195332ca4001ee00174649918001440038600025001028000998c62cc6b150001f312c418e61cc7b0d000dd8006a18460cc2b05000de302c0400314bfafc6417d326be400122001e3000048008a40041e00227001112eaba1765ccbbae45e171800851705be001fb000f52dab616e5acbcad5000db2d2b440036a001d8599652ceb217a58e00136589618003bc0030a0013a5795d2beae16056e0008d000ac2b2ac40034a00186559558002f15454cabaa4569512f6a819c53e0017b0005429aa64001a20018d0008d8006e4000aca3a8c52145292a214a50ca5a8500098800429404fe000b5000ce8005b93c4ec9ea744f9392829c4001560017c4d9358002cc000de000684c931800171304bc99a5c4d12d80052c0023c95a550006680016400032001fe49925800034004320021648921246904003cc8fa3c4911d8001291c46e0005e4691924e8c12845e00116459152528a12c44c9ba250004e8002191043e00061000d321a8640003a001ce429098007590841e00070419052168210e40e000a3000b1202801023fe00161000b21fa7e4002847d9f43f8f980024c003aa001d1000101ea7a4003c8799e50002780004c0001c779dd000151da7640003e002243a8e91d6744000a4739cc3c0e51e2720f638c7b9c5000a31c27040017600075000ed800748dc36c6e9b5000221b26c0de35e000a0358d51be6a4002ce000e3000751a2680d233c6999c3e0cd2226614e32e0013d00053192644000fa0004300018800840c430c62985000f6800134003ee001ee2f8bd17e5e0c02ec60974318b9800488b82dc6396d0006b800578b42cc5a96500063800704000ee001e900014800188ac2ac569542b8a915e540b029e001730003f800120a428e001b0288a114a500a627e001570006d13a4e09e26c58935000e58007709825e000410010380001c000044992500109122484004404791c2508d8000c88c22e002002288912a444003f04390c258858006888420e00188208818002f8801fe0017f000c08006687c1ec3e8f50005b0f23c07e1de000c30004a800550741cc3a8e5000ad8005c4003fa000721b86d8000e400068358d41b0698002086819c378cc1c0650e23207618c4c8c5000978006606017e000c81785d80038400266001c4168590b62c4000f20009e158550ae2a05c14e001ad000d08005a05013c2889d0004d8001b04c12c268950009280077c0005c2388d0000d8000404410c228850010e800808400fc2087d0002307a1e400046001f20e83980082c0000a0022a0d83506e1a400458198650001d062180380be000150010605a1602e0ac1d85500033052144001481384c120258004640010200192088210461002407c2483c1481d8003b4002980d835000a08002201805e00152058150320a400172001bf0002a0220840035c0781c0480d8003480c02e000c5000bc012044002d80380c028050260201c00c3080432801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40010000304000000000000000000000000000000, 0x1069521c41040000000000000000000000000000) ∧
    ClosedState 279 (0x10000304000000000000000000000000000000, 0x41069421c41040000000000000000000000000000) :=
⟨(br 139
(br 160
(br 146
(br 133
(pk 7 31 0x6ffb1cf20f23ee8e7dc3e8bd55cc8cd377b8def2e84bc6798656f15dee54a28bd0ce3c6b6eca010f9b3ce778d7d65d2306f0936833ca5c19c57fef4028b9f38479114de2bffe65ba4e410fa0cd6798d9d2d461907b2bad8e9b2920c0499a6aac833acb451ab0e02850d2504a5013486623d78b26ec58d21f5b9dfc9c1edcd8e2941bce6b75b1)
(br 91
(pk 8 24 0x4fba4b7686602c50b49bbc94b1b0cd52eb3c99e5777ed4f3989de4248cb9e4dc51a8b4cf77ed1bb63d94c731e6dc8bb365e6da6c04af0623c5d1445dfa951b67c7c9b08ce5e70fa0c08dfb518ef52b84c51bdcc61e6f7a31cb715cdcf2debb8c4d4698eb9e058eab6d904d5a30acae46eb2ddac958ef37384a3c4b8b45e52adfce478d26fc3f303f4a3f42437fc6e6bb02790c4fd051e79170a34bfc15f0944bb4ae90d3b87ebaff33d561f3b868e5d94855d738b)
(br 175
(pk 8 21 0x9b171b9762b7d061692c9cc63967497df6013f9b9c28ba3712d9cd15962a8070efb1a64e46f5dde660c738b428cdaecf8fc85f9974853f8f32b2924fe72e9cf8c77ee72996f1f5805376e47988fe0b72bbf6bb730cb84e612212f19fdde38ce6a54785acf82df38a56ebb1f927348697be36854247305a7eaae0d13cde76fcb5cae2bc9c6935e19271fb51ebf69a0ba191156ee721a46a58eeb79c27f172d)
(pk 9 22 0x418dc51b635adae3f8db35a99a4d571a99917a4107dedf8a938d2c454cdf942862ee1b1dc691bdfed77cc5215a1259b5c33ac348efffee70b17f322e5a4562d71fc6b6d98cd26ab9b7f2850d26678c176b867e3c64b63ba4667e771ddc932c4898e62e29a98e460ca9178cdbeab0fa0de3358c2f79094305e6e2c87341ad21997c058a26ef3d06bb8e02acdae571656919a79371a3103ce935b7cbfc72e6ff5d0f8d314c77d9962910531469526f22c18825e7b8ce1b50364beb10c6e7418be31cccaa7db0e2f6a354bb5c34612b93fe46a0dcf0eece532833b927ff4e783fcb3620a1c79091a2be058a4d8fc5c2a9d31617a7f919b0bde84a0fac0f9546e19a0c366e0d352b97349d693fcaafb2fd6edf05e6e4b0dfe475a5a29377472461f3e40a75bb86c4b17f141b0242e9f9681))))
(br 143
(pk 9 33 0x15578dfdb5f748d2ab5db287def7f87e6e7ea5fada97a8a0d895af888fe3494c25e9d91070e24e8ab6868d31b3a5b16993ba408bb42bbef48dbe78e0fe6b59b2231d14aef84ff721d3911ba5091a5fe3288ce5de643ebb1dca973cfc235b621d3a7e774028f5d87d65c2d2e65b65ae8fc5f024464bb0e5fbedc2d9359e5f3f387e213f6b31da91069472092d8a9623f213968476dff5d8ee296a7b8f8ef7462013f749e5778e3ee12ba8a4adc28f2894ae434092b8b1d3b249c085a67acddfb46cb0251457014cbe6b3fb2ec690fb59c8ef63b0e5b1d9b1527e78d099b0b477bfce5a333e34ab31dcad2ee31fe6511a4e5564fbb1e47f2094d692bbe61b320be576b4e78a51e0becae2a695ca71b74889e7a69542902390286ec8d7ce0d351aeefac771e454cf3f0d5d95c23d78b1a8e62ad80473090d5b54af3d3576c43c2a0105fec03be63abe7ceecdff3e19da1a1b14f649a02fea30ad2df2a8054dddfb7c55048cf2f8536ced868aa2fb858eefc0527a9153373a7d87d9536de49c9454bbf15f7620d1283668ebad941eb62da6d583e0d85d36d94dcbf9)
(br 152
(pk 7 21 0x15226dae0d9f456be8dba41e1a3e6d6573e71b3e7f29a3924e5ffe5f9148d069bd92a5145eeb6f4e43e836398f329b8f3e77463f9d88af87fb6aa0a06d4da379faacfa1f979453223155060d721f63aee2cf9c587d661926caa6efb8329aaddad913786d92e662525ee049790c3c6921d64f9c522c6c8a1b22dd18915b)
(br 173
(pk 8 25 0x26ec74d8103654d90298c2a9cc9b4dd9cc879627b513f2d13ea42937303be1dfef85eb328c38d80a336f5b08641b4dfd89e86b60690de7e6196f43e46d9e533b8a59f1b2f2b7992367f06daf81935f9a08a4e2c5d86a0daceed7d562ab64cc1907ad93cc58f31bff9a3a0098bc76a6b4241e5dee90363b74053bf2f3dc6a0c1a3a339bbf3ba4ef3bffdcf3c785a9b520ed48047d573d96ee839b81b0941bfc7e774b877f3dd9dfae80aec73748cbe39dc356954a17a2a325edd29acb85a4e30e76be5d9fd96df27306cccf71185adcd06ab5d6535392accd8b2a7bb16b6c4bf)
(br 179
(pk 9 26 0x2b267ddc2f2b357f32af7ac72b23bcdb716ec78b2cf7c7d8cf2d0d708ab65e72dfe6df639f8939d1a457c59562f5b5c2349f4e58fb396d9939fb46294d25d06cac5ab94c3aee6b0bd6d8e2ab68af4a85425bffe18e976532dae6ae97ee931809969a833f1f0bdfe770ec1875a96c3ae4ff6f5e31f4d2fc573becb1c89373611bccb78eaf6445d62adcbacd61b037762a17e2cd91a26f66e8ab633f2b2d45d8fcef6f341b836b61e41a3cb6ba7716e64d18e63b96ccc3b760ee59df1cd6598d16dd65493a95761f6b873558ab91de6e2dfd8aed763a3653358b78b5d85a995599f34b2ebbeec41540dab3d63e7d6679caccaeacb502efcfb2f26e35f59abc6b495f3edcaec0977fee025f6bf1dd610af8bfecc47326c5e6f0bede317d3dc69090d638f9f30efd79f1a8d478c2cacfa9b2a00f5acc345eefd8f063c8be31efc8dd64353f1bfec623404e8122cbfde2a9fa808cc0907bee6e1a1f651d19f019bb91ccd93707b2127ff17acd6e63068484586a6e7998bca4dc3df35bf9)
(pk 6 19 0x1f9dd1b59b165658e5e2a0d8ffe527354dd1b037be6b2dcccfa7cc1868b8f90d8cc3c023e2bfd98ed71982e8de2df39a0bbc6df1d49df3392dd44bf221787d8cacadcdf2fc8dd))))))
(br 165
(br 95
(br 154
(pk 5 19 0xfb3f9e45f8af9b842e2f390fc56b299dc63755542905273d5ae332fc2faf)
(br 133
(pk 7 27 0x62cf3bb9f3b78ecb79cedff7a125d1b975da6f0b36623b1172bbbef0dc3c8bfe5d624323f27c6eb6518b16d62b98f9e55a387b62ee9ad1c6fb727ebfcc46162c7c7bdddfe96f92287c6974f98788b16714350cf61f4dcdc1f7d)
(br 175
(pk 8 21 0x219f38ed6e8e30dfa3de79bb0575d6c48eead5e8e31b0abe8a332bdb88797164de367e0af6e7eaf55f115c1ac57459711bcd7af46d56ee450a68aaf0d1b6b914bc2ffa2b9dd8e295d579566f116f97c658a1796ed6157de7214f132d1aaf8667e36650fe362f77e336babc7f2f85246db7ba2bfcf579221d794c351574594f85f8be97a5377e9f3b8698fc8c58e5fa368f43651a5157472e2ee960bcd)
(pk 9 27 0xd4dd894aac6f57a6c32198c9c226127d365f84b873d4292fcff77714dcc628c5569af91175a3c349f299eac3db705c2c97e9c4d27164adac38ef6561cdda8f78c2b4d5d9361e7cddcc6dcdf01eb3653f3b91dff15f2b685ff3cf94d9ba1493c3306bc77b71a486f93dbe634a2f10fd895ffac9c72dc0f47782769356457731ba59973113e98a1592531a434630d34828a967f82ff261ddc347cc72f3258ec14dcb702f76849c46ff30f38fcbfca979d1e0f0e746d34254d3dea4af14824dcbc8dc37f8cad61bf849d7c5ec7ce3a5915f2af2be09f8a63dbe715e71a0d38c53ff1e6454967345f3714c3dfef93ace452ae078dd941be2cf9f9c8a342faf77099b3869d88adac917a68735ba4e1a45c77c73dea58936b37e894376579c6f5d8bcb3771f21992af77d7fb))))
(br 100
(br 102
(pk 6 11 0x7df497710533e3e082cda341bae04149cda6fc7764996bc9887c76e81b22fbaa4be3b9116df45b7d8e8cf89e58e9b5d262fbe4fa9ad74b)
(br 66
(pk 7 22 0x2be3a38c61648df8bebb6f5ae8f6ffb9e67bb123c2fc79b852f659cd8f91bda3fc5fb21e1ec6d489b97937471b17712d76620afb6ac55839ed9f764acc1b63822fe437e4d968b3777cf69f2962be134fa1826416ccf7bb3e52c0292c462b21c7198f14f99bbb5923e7690a172f2276bdf1)
(pk 9 33 0x134751c65f927c38c17ecbc8217c56e6331a46f8d27b19cd933e63b21913eca5969e6a907b579b1189527198d28ec7790587073c52fa0f7683e31d341f36525c51b17eac0fb31efb40f9b9befaa937cbc27f2014fa3988ec9b29a5251b6bb2a5b24579364c7bc96788a3c75be35fb9497695d1ddd09b6bba7d76a3df28e32588bcbb5c3e9bef43ad94760f005df70bbf7692c1e4c65d9203f362946f1c4d1dbbbdda57ba1dfbd9d8e275568edbd128cbacc1ec92d8dfe24d4437eb32be8f3cdda9bbec61626c98e6374c7e2f92cd2ccbee511ecbc3ed7bb0d2433d514051325a3d896c69dc4f869571b149da1a4ced0d4b01cfffde8ff9beb9f43bff9a493bf53e5ac7ffca3c7c86ab2a4b23bcd3e8614b06930fb1156471817dc22cd67d65ab37c8786315924fb7a4e61796cd2251347bd831476cb6adec96b3288a24c2f9f4f6de9af04263e15bb4b774263a5b9b10cc15665e4b457585e27bec3877fd8d2cb51d9e660cdd52424e84f24510f149898ef70e78f72f28bb82753da7be27c9ecf54dc5935a1a289a6937559ed66f98ecf94b95e8ec4d4a7b55be549046ce5e81cfdd367b5587904ae4bd999)))
(br 85
(br 143
(pk 7 24 0x3a175da141b4ec7f432fd877dbe61a71cd6250693f0d3bf10e86f270d336e12d9f21bf1b822b988e30a35a9bce473dec54a1f9ac6923b8dd9ee3498af0cb63e0d3f63a1f07d9cd8c3fca1dd7)
(br 161
(pk 9 27 0x7c839e6b16ff7ca62df9d167da3f0fcd2852bbdc32e22d1bb7787e3e0a47c2bbe7bffeb68d2a53d9e74eeecdf8ec1ff9d5e1fb70531ff395c83095f80fafcf5e3368b7b77879ee1faec664fbdcfd4399dcf617ba4f9c779b4c13a487c301fe2050fcf3565dfadcf6992f4da0f0fe6e8ed825762cdf87eaa85c5de0e7bba366f18b1f7dabd592dadcf634aac2b3dfc6427b48efbf3161ffea76c90731dc1b5d2bb649efde5b60ab9ee3f0f26d4241ecf3dcdfed27c699915fee1cf1dbe34db16c14edc29b434979efdf91dbdf1c3f0f2189dabefb1cf71bbfd5667aec7c1a4c11f3107fba3bb7f11f21ec12b25e7776fccc2317fa3b548d234349377f8d4ecd64ee6c20b8b19f5662c05621fc760fdbc8ec7ef73dede7b31e23dfe78a68e331171a4171bbed1d80bd86f9b70fdc5c2ff7bd977ccb21a43faf42b5594933c22deea967d1b3e6b367fb4b7c598b2dfe7719eeac95cbc57d6ef623276ab62e3cfc47b1d66f1a3776524f6678568e376a659f4daf9aae6ec1276fd5dbe657db8d27cf16ee014fd1f9ce4cae3ff3b457cfc37b2e6fa766b37b6eefd822f8ecbb3b971a8a76c108b7cd8b7c8d79)
(pk 8 34 0xfd5057cc2b6bb1606d06c3eb318fee19049f54811660fb9dfc76f39043bfab78b2a92f3eecb9377a80aab31e21783fc724e3877cb2d653d875ae06cc6571856f32db8f16bb32f0a6df35786e79bdc0da578e6187f444e8ce1aa482579290d3e55e1c3488b3881457770f9f83efaed0fbf77cb258727cbc309e596d5878f6a964be6fea2949c0527c3ecb468ae7bbb90db66c5953097eaec71b754b7dfe742e54e48512f8eca9799eff257eb85f95968de7b0ab5737c91622af08b1519ea79bdc3719acbc770c7d8e97be4521b8bbb4051ad5e8ec595995d3e2b928b734fe9dc8d8f9f85efa28a18d5f839e5b)))
(br 80
(br 143
(pk 8 23 0x538b608ef184d69b6383091d0a19c5263e0f916b8c164e2f296f4263ce33703e7f5618e2b8bb8e382ab2da3cfac776bce6b93994ee3bf6915c2267e7df98cf8f86b1fff7ccf9bbec83f32e49de288a146f3eb5ecb81fbc8ff14aeab6ca9444748e0de1455f13094aee0fb39adad79a26e6b93bfca2e147b7afeac706b1f17dff2719836e1e2c5869ec744fe4b789acd0a35c9c61364d23bee99f0996ecc849bc86151933f1deff2092e1d2d904971989c791e5bba55430c9d82a2c824ba6bbb1)
(br 83
(pk 5 10 0x1abac59c5edda9a171743ef9a6c77c3c1073df2d9)
(br 161
(pk 9 26 0x1dc6f3dffdfaf28523a123e60af19ef6f3fdda52b77f5fd4e74763bc52f1a6ef9639b3fe8fab3ced6e1002abe30a17de7a8aa5f86e84bc7c4e2b760b25bd7f8cb9e41ff18ef42b8565cf347cd9ee8e31bfe63dc1cf429ea2a99fc534f2331bd3755cda7cdec0fa95df160aa051bdc2aabe6fd3b5df5c3dffaee8491cd6c10bb1cc58b5bc77b89d1568bf33badeff31638ef47b16e352429e49b8f1bc69314241cf3d99e07602b844b8a8fb422ce142764ab3bcc5f8c8b8260bb4c5569a71f1949e79fbe37098a3dc6dcf1c519761dc2d77ca367abecbf1542ef181419160548b3859e8f00a427c71c62be37e2c854acdfb300a678dc8e3245fb8f9f8691e469ff2cc051f3ce95adef99ec7cea46fc5be454c71fb8298a1f7c9dc77f088bef4323a1474f39a34c10af6ef3ba94c179991d2661214adfb47e3bb07ce9ce7b07364a3c747e348ef9b21215bce348e87cee3fc5dd)
(pk 9 28 0x39d48772430aaddc77a6d386de5bd667b3a4a6d3162c0e308b0dca7ba927bf2b06835dca4ade053878c79ddb397f5b991dc2e265c70c27fbde2ccac596ffec348e8d364aaab8aa22c571beaefbc5868ce6d1e4ae7b4df0416fdad56bf20d98f6fb49dc40b3f63b524b8b8c29b5b874a8cfb1a5dc83927d8771d889599f77166af82f3b2434c16205073cfc2b9bf60817adf198efe7716c86c3292b2beab759bd9dd96a6d65c9bd93f3cd3779cb70c14afd8b7bcb9a36634363bce0bb11f16db35e07cfde770856cf8ef57b275c6f1efab3063de3652bdf33a678ef0e9f87d667b94983e721b41f9fb1db1e2ebe1f9296e519323fb260bd9826ca3bf9b58479d49d5cf9c76c12d8de511de358fabe6cdf23d8a146923d8c3e6b21d791f36250d1bd667bc59e70e7dd364b8cfb60bc99cc3e0d5b52839e628ecfb578a1fdb8ded71d9af9))))
(br 118
(pk 8 23 0x60854c55bcf37e9fc768e37cc44967efd87553355e19e4b8cc7e4b1f0eff73d877d487cfccf4edfa517b8d27b62d5df3316578ecf9a3bed33ec5bcc98664f9e6c399fc59ac169291cf23fa3b4dd27f91443e39879259447d093d8be9a8edc279d98df4c8d850c7c69f7262279be51dbe667ff8d63e67e25156285d0d8e4dde77ba67041fb367c4fff8884d35ee994b33df3b237d14ae34be6ed65a79d598bf74dc3c86fa0ef5bd32ae678b320a678ae052633f0e798058ec8737769f4639e7fecf9444a2c277add0fdcdf47613b7433a0369149fcc4764ce92c163d4914f73fb2e17e3f1d0baa704888b6e4249a1fd98e7de7c4f1613fd2f)
(br 112
(pk 7 21 0x1584cefeadc29385d95ac0acff1c6f3e8cf0e637948afaccd77be51bcfae1ff24e961af2bb4d204f5f228ac9f63fcc4b6e63b7c4e7663e7c3f93ffeb349ead4ad7af74ec1af5c98a4c6af49c0abb1104f5f12a4e96b74c99e7d0973bf91f2182b5bdad3b0fdd3bbd76290698ec6f06c747e4f8ac2a8997e8ed3b184371ce29e50d67ed765078459f473056cffd)
(pk 9 35 0x3487d0fa738be9de492edf2b992359deaea54c9e42ef3aaae90ddbe0dc8b92576b62c7cbb3783edf1bd1c159a4b78ef4b26424f787984f78ec510fc9cf30df864c2e2c92c9f2383f8b29509c909c549cf7fce3c8aab7b16d1de50d262d1c1b49d3b33c77945566b3dd498c073c71f114768f2db2e0820a2264f6978cd5617ade4c5276ea6e17dbbec8efc6ff182fb4eca0a3eff1acef49d5d871931e1ff70bc9f3dfc8c9f7c71825f5e428a783348f54bfdda4b609c356aff99527b4d65a4f9f716dcdf5487f5c8f178deb749e3b1ad837463d5a76c97ea6eb71a43c05dac51ba47cf30effd1a49cf0fa18de5f8c29afdc73f5e31987e3cdf3fd5d2f5fac703cccf570cec5851e0fe38d6c70760fa2fe9bf929702f571f6563bd527984bee62e3fe4e1305578eff7cfccc5976c770bb6a485e86eedf987c778bedc6f9e7185b0afc849bf19737e6a3cc7294337e38c7df32bff44bc5aa75c6bee9b7358d2471ac69f3c764c6b4523cae9a30bcf57cda8655cec4c16dd9399eea935aac8b96dc8bc202f7fdfa3f63d1dadd766922f8cf3814f3c89d3f)))))))
(br 170
(br 95
(br 152
(pk 8 22 0x7ea8d9370e8331dca148ac58fc675e7ddb457f3cfb2daebbf1a56d79e1b8aaaf42c762da583ffb221fd643305e2e577ccaa188b283d524b6afc9efc5c563bb49bba7e912bdc8d65f08c287e690ff7c3ffb1ec1b43f316c777ef78a4da0fe5be4db16d79cf75becb70c8a667da5ab2bf30e5f9d2c596d0aaf43ba4d8e67ce7df6190feb2229aed5bbace7043178eb62f1f0f9c357e092d145e9af3a76d46fd118d31684a2b0e9d8d26b7bbe660becbf7b9de2cf1)
(br 75
(pk 9 27 0xed3a718a450246dac3bd26a9a432b71550a32aba3915e795cf3157b87d6fef218dc46ea8f7cd53322b7c3c86c73d83e76651d4570b04e58e1f3ed1d2c862b8ee7f14552583c610fadcb20bce857cb141e1df3c4b333e8b43a8a0fdbf1afab6d0ee031536bb3d8a8fc5f663cc1e2df8a15dc545720f7cbc797ebe6709fc83f600d51bee28693b1f1dc8bc6cc2d241f2a1a30a2b3c2adf4c86db668e5822379dc29b63ad8ee46c2fc1b95599f2a9f7faf1ad2023b9ed36848cd329abb395a55794bb4ac83193ec45bb8615bb536191550a3f0f2d8ee2bcda6582f1db88e690d8ec1dd94e45c7f3afad58afc4323d979d3e83aefdf8c8b2a52e55ae705fde55195471d95c6fcfa4bada330cd66aa3030c3f679df82e5f308865f198ff7c2f6c20bc76cb669e71a49c679552c49dddbeb73d86536b633c7cefc2f59f9)
(pk 9 29 0x1763f1de07bec7e7b0ffc64dcdca5b213ef08d781e32014d6557bb85f83329dc68afc4e29f12d8aafddaeb287934ef17729532b3da3390cbacb60fe13c5062bad219be795dc771f8cfb491dc013a3bcd68314aced2fd0ee39352e42bd4bf23aec764ecae3ad7af1ab14d25df3d58298a168c20d8e33ce777ccab17e2c7634b89f64e85e9beca228db54554dabc7c0157c2a3975d32998692d094d8dc5b452ec08a979661339435c58e191543f47297bbde773599e7979e2a17a2f5786f5916c0ce3b0b8117ed27b4d79c7763c18645b9b26b97105b9b5786bbf60abe3e0cde5aa9b7cd832703e3f172dacb8fe194dbbf1786e5f919e571f87798f32777eb16d56099e2abbcc5a121e17d78732125a7171b00bce9b1de7b15fec17154779e6df17e68043cf3c77026625df67d99950cf0e57a12bf02f35f6746e419dc4271cb6e13dbb4bf5483daabb2f6bd155d45efc2f0dc85e9ffb9c20732671c8257ada4ecb4c595f38d28d87eed2342bbbc66b316f6576085e78cfe6c359d2db0efb42a12f18642b4c8dfb51905692b8b223709dd8277c760a4fc299b3baee5b7)))
(br 85
(br 161
(pk 9 25 0x9bbb91c63ebb3e60d6e3cf89822b26c9b9bb3cf95d88d8ec138fbc2434a12df76a6f663c93604ccee849045e2acac6efb7bd6e15a6e799efbee234f9cfd393f6ed492cc8379bd9b09afe600a6e57396f5dc1e9b7cdc4f60fc244dabfe89bab9a4e147990ae96b3e168828849f8accfc1846ee5bdbf160a2ee73f29b0578b2deedb22de7717e8d21f8f9fb6f4ca0c8f565b87664026662cb63f28ab9df8f277f42d0e91429ef410ce6e28fd9f73b15de60c87f7c3afbf72dbf30c22ef574da4b20a143eaf2d7d41e7cc67bf560dd6f661d471c7dce22f3b7e58b07d2c9707cc933067983e6f2dc9630becfcb77ba666ef98dce1f6471b8bacca48cc3738de4b429f71b34abe712dbc6721b8abeceffb4c58bfe36e33fce2bdbdee9b8b6690d3fa1fa3b471d9f21575474eef78d)
(pk 9 30 0x65f906ddd0dfa3787c57555e171def3a6dae6ba198c3b998eabdb6cbf2f3c8eea4c5e1c690d2d7ac9fd59f2d75666d3e8d5e255c6d5e9b46f338c39b3ee159b4672f676e096df600467568eddfa4edbf91a5c4558779efb57ab21e5d910143460c24424a2bf7f549c57e51dbe65b6b9593dd59f4f957c3f477945ffd8afb77c913dc443caf7c88dbc5791348610d2aec6db2b2343095e6e7149d1d8aa2bfdb5e836d73eade5b9106f5eca631523b3bd58c7acbe43cd7476693d9f24dd5cc6d77cd6f578af56df1a5f67e1a469f7b61bd6e1845593e836158fe477e8475c777dc9caff900879f3316b3548648fc704d7631fac631e2cd21faddec256691a7e9ed327cf05af563167ef9393078ed8fb632baa0ba6ebb3185489ca6c23c47e5b1f2f007e4c74dabda30d08e2c3eaf8741b4349f2571b9780559d50d2d7632dcc59fbd8ae63198eb7c0daab3dafc9bdb36c5ec58897efb1d5b1cbedc446636a8e9eca9fa1dd73cc2e1f2db7c66b39bc18f783d8b7731bb444e4779f71b5973daec55667d9ae44fc1ed5cfd8e6ac6cd219ad893cdd8b4256f1843e3ff90abe4e43e7bdb0d4b))
(br 90
(br 186
(br 118
(pk 8 28 0x99611b815aa379f5f33ccbc1f1cb9f33f0fc5bc9adc8a3f72e9d8fe7965b094307f64ab0143c7d57c02b1a3b1b22e8ec6925a283e6e6c898651405d19be5fbe7b44e6b977b3644e0c630231e2cb77c8bedf455642f9cf06595bdc54fcf7c306fcafb4f9723f802f9caf0428dbced2718bcacf6798d35628939afccac7c2f06e97bf28eda30f4902c111028f32a7e764f94d9b84ff4c27bd6e01465be4b13114362cfd62d0a9da4e61fb12d5677e76da469268a76ff500b90bc19033731672b31df066fa3b7f51fd275f82b599cec879f92888526af1fd2743112fc04fac1b334796a769bb163e59a3b0bf169384c6e9b92fec34fe8691fd6ec6551b2c5bd8bd371e6d93927362cf98303b0c8892de46097d58f22d1fcb78505a27379938f9794708fe9d)
(pk 8 31 0xf7095bb3ec10f91dae1cd662a2f45e87d4ef3a764438ce9f94cdb9fd6bd74c69ad1a3b608bc34bb574a91c2b270796972a2c07c0da49f396d91c2d1fd27291de84a14561181f14c1dbbe67497b5d2723b6477a12e0a856d85afd417cd27eb2f41a6dce5f32de64729f1de84a4edb0a8b47f42869297777867dcb6c550a2b5b944379cbd9afc247f777e2c1df6905a2bfd10929bb2dcb76c9bbe763e7d3bd16c158f982178ef1f3f16c550fdbc4247fecbb765dcdc0fa90deba748abb1de54791fb050bb62acfc1ef1b05323bdec07f0612bb3da671627c2a77c19f20f4ddb6e422d98983c8ef2e308e939a6e37967b679896f7e6c255fbf31e48cdb990f9ef6499b76b))
(br 216
(pk 8 24 0x1e75d1ae6498aa8b24e1ec393e3f9ec74fd5b3bc3efe948e93bdfa8fd2db5bb5f30923b22fcf281b0eb5a4f3b26467cef3e36e0dd28a9b899831f131bf3eb91065eed39d7212af6ba6898abe545909fd1a4519ed3bd93f6ec9383f2f57a692e19b22b5d598c7e9512de1fbcfe9b3ae579adfa3e365ad776cd5348e63e7d259133f2ed3ebf4661f6cacc8a967c927264e87cc795bf4e9b683685264d245b3158d69dbf6685fe73cb051c69aaf68c3274cf4c92c1e7e8fa0c66c3accf67791db05b284a769a2a6b3d9fcc1218ac7660cd6a92cc78a334cb460f5bd877e8fd2b061def6349f3b29685ec13bf1f1a49f118e6bf824f8992af484eda70adbce79ca8e8ad94a267c1e2ae4f6bb7ea778b)
(pk 8 24 0x7dfa23937b338d789ff38c257bc966839a1f90a7b598bea55c7f4472609bc8f85eca1f49c6baf993bc26db6f75c2f74e2d76d9114ef2d8618ec044c5f50779faeda4b3df5b8d2d962d761e0e7c5df898cf392bf06330cfe23e0e77ea0f9482ff897fb907320e713fd7bcef26ff36bb283f3bc3dda02c5aedb3f2073155aca23fa14053707cc2f7559dfe7ce31d81f7ccefe91ac98f2476e7161e47fe4011f1535be6d9d733e6915e851a4d62b4b8d9e3b61df6e59)))
(br 102
(pk 7 22 0x1463b1bf9f5d0dc98d22a55c3c9f8adf0091aea3b6b8fefb329a48ed6cc614fb8c634b7e15c2ee212996a3653197e77ab67ca22d33fb655a3b6570b6ca8b490aae0766342575efab35f748abecd63fa1314e91daccce37dbd879ca1b8d217d14c22a98d5e9ab8c55f2db1e63b0a95dec13bb090538e84869edc21f1b0a855b31f)
(pk 9 28 0x5b8e46db357a332bbb48ec8a18e907561cc3a54cf7bfcb292c4c831bf19bdc562966f90f31f64b32f2ceebd863b5c546cb0a76772cd1b93bb4abde956aef225a2b18ef28e1ecfaf74dbbd1a17aadda237baecee1bae21e39ecafae8c774c32ccfe1bbe4e90b77e36073e3b6439b5877f11988bbd148f7f2ae17d1c2a2b08f5f731ef9f3cc4c35ae57349eed7148ef2b8b21a3e0d510ae522c28498f3e3307c6957ae59856a27cb46cabb418cc3e67c68af660feb8f6f91577e6e3c9d71026aa6be506b37dabdb21647c4c3aae3b9a4f70f22813ddc3092cc34810d29aaf7cae87d95eee2f216b7aa241b8595b21f5d2c257cc684d58eedfd70a4eee1ed38b1dbd7b1e5c284a5c15869dca39f0a30eef2e91a434c7626433b87897f27b9841a60f5c30ef9b23e11daef371863abdba2ae387f238eb7a3ea49c5a526e7da3cc24f61b1b063168ef9393e5b164ae1df83b61deab1e636f22cc71f79725d6927c590b3bd1bef64fbcbacc6ef55ab9c6123c9bf31df28ecc6f2eed5a5090d158b6fb6f76cd9e1016b99)))))
(br 175
(br 100
(br 102
(pk 8 29 0x1aff86e220145173dbcf04ffc9fdf638ff3d8cfca6d4335e93d14f6d4d7af31e635ffb1de3319ec53320671d96e8c6a667febc1907d61bffe32e233f075627e56d7a9b5d676e8d968cfc1bcc9681c66b5245f72ad496509a0c684f558125250dee8f653535abffcd21a3ca298a16e2a3b5796e77cd588b945c74955a3dd633261a13c4f9c8b8ecc657abeeb0985f2d190e45f49a5928519c18d7dc63d544151c6b48d29d80a14abd53f917ec8ee19c2ff0d76a193d975ddc512af551509649ec63e2471a4d69632d3b99681e9549ec770ff75f4944f64d93062bd33e29b8cc7863ba5853ef4140277abd07f19158eea49066fd354593612e2c4171dc33565493437ba6d68c9e4b6ba12548a3b934e7649ef092be6a8d2d9490ad7dd)
(br 66
(pk 9 27 0x6a811a515820e789e386496a95dbad1ea52886b5c116295495619e8f1d142f1b37069159ab5deea9ed7778ef012b492f7a6f4053e4dda399772764f8b477184595a446ddcd216a69f392c417fc89b97e3ec81a4c1bf219073daa866ac7559564f6a8128adf3515036a12349888a3dd6c70c97ff8d51a2ac755b7af69b276ff7cbb417f1caeffc93464c86f61585f1a4f626525591df6a6da33f5a0a073cdf9145726869ba4e0e7b123663344f3ff7355e851bd857d3e6c1cf4281001864fdf790fe523eaab3fd1c62f8b75c656dcd0ffc9e54e8cc9023bcff9b6b9fa9a370845bad374d8df8ef0b5e5c56decc8c93b8149c5f7d98dfe661345274cdb3b478578ee0aeb7694457c9e87fe8a9f8309f1ce9384fe493cc988d2850d3920d24d5c833f8198ec19c97f8993e2ac78a137709913e4ab83d508df285e8f49151b042ec7116a8118e63fb85fc1036cdc77949137f78e365a26ff0bfac46f19a32a227b867cbed2ca97b9f7f2eb5793c3742455fe4dcbdaf1)
(br 60
(pk 9 25 0x6f60c52e241fc8dfa38c96caf71daeb073d37833db8b0496d73e4346b5771434daeb55b5c9bdd97fc3d9334f6b46d770a6c77941498a49f26f0c8a593b5a86937a96089b8331b049f1ae8d3cffab1bf2931d827fe8edc5da6b6ab2b0427563f971e492e6805528f47660c71b4637ec464bddd2a764c90ac5bff08b10526e39c705af5aa31da39b96d94451f0c63a8c183463f26af63cee8f7565d9b1f337d7007464f164ae37ed46ba63fbec9792714b1cca2fd7045a88560a41cf17d5549c7f46f5f0b5b99a93e7fd5aea3fb41a7ff7a12d7fb731a429d468f02a50b588060c169af8eab5165b5d3fd45bd3cc7abca949f867c944962941bacd78937319a00498a54a4f6f4d60c6bc4960d624719ab5e18ed260cccc7f721e5d19ee2fb551da18d219ce4e047f6f5fe5de3171b8c594dc977)
(pk 8 29 0x2ad1dd5a6eb4945e354a9455bc93ffe0288bac9b978ff1a499547188ef5c5f0c1ce3c2bff8bc0c1bdc2f47604abc0519a6aa5ee4d260227cf3432a15d56c88f1155a53ce28836b91df24d57da454315ca4794aaf74d75d4b0d24f558bc2fbfc5a3bd0929577e48354a8f1fc9686d5359da6af90bc692d88d65f0a4c5490ef7cd58305ab4df7a2f2a02135d1acdc2b567998d0d944f8f7b949c76c8054a184c4f365a9b9c38c9f43199158e0cd4fb1a558bfee0d52583fe351498853f23ce3b43e2f6043decdc530736638ad151b019839b60a3604293cf89af5662f765259a86e8c4d86a3b3cdecdecdde5c526a1cdaed1bb5b2477c4a37677))))
(br 90
(br 118
(pk 9 24 0x8b1da6b463f85c225183c5a4e62d3e55fe92d708ef13e0b6dcf91f29e4cef1a451fd09a13141a49c7626a828778d30a4d5c31d3ea928bce04bacf37e8badb3711da28be15b16fdc7ab2293e592f1f2aeb6b465ba17166a3f9f25462f85c9f7e8115173cc057da3b6abacf6a9797148641793a2b466a398d48c4dc3714607634a12eb154d1a177c9b8aa6d01c73e51c64c15f706d00d58897bc66fc18b30c8ec5b9de23c3758898f8b45769782f9de54d40704f900b8e2a3788c87c24df468490e2b049e17b5113d867fc27b2437c82a931562dbeae17aa5a89f2197cdc26691ab1dfe798d2e1769872604c51e6c5aa4a96a2bee117b96157be46fde74d2ac9809094fe085ec7fd2dc2776e5ff2c59edb2f18a8d58b8a2be321791273f040b8e7df4f18f8b37d8b513dbce6b09954dc850b4f23f8bfdae17c8b786ab9391704866905d1e3b0692657239a999f98b4b)
(br 113
(pk 8 27 0x2d47b7c39d372768604b54a9788d7457cd615a38d375a498d20235a1ab877a962a771e6f35877abe6a3f2f0add0bf465baba6e4ee95ae47c931fc62be3d6c9df08ae6b6ba3b70b46b7195582bdb9bf1e2b146cf8d2515d5594c2d27d3bed35fac0aee8fc9f7ca947973cdbd52e7191e3d32eb5591fdad7fd15dd65223d6dbe069c929b7c9f8f0211629115598cd61ceb4e2cc584d8b0178cd4b69e1ceb48458d2eb35a6e4f8a556590abb7fc4dfb556478d31db850d8effd9)
(br 86
(pk 6 23 0x868a994dcaeb0144fa88de45e1364d27ce4b46c122b51ef16ed27a6e1589e2f2a1fb164cb64b)
(br 66
(pk 6 14 0x62d3d1edf6087eb727d278a0d25446d411b5fd1144cfe184facd7d198bab0aa58c58887360c7945372f2ad6fbd)
(br 111
(pk 9 24 0x6b172b6453371aa7abcca5d939d81cc9abeeb04d0e76ed6088c463c16dbc26f9a88d23a728d6ae53b71948e77877ceeac868a47fcc549ebb1198e4dda31cabb556195a509652bdb9d2523596724f99e726176a8d6d5c25b89f23bc657136b3bc2b925b8cb5dd68f158f5367c60d2c7b77c7bcf32b598c8a5426f9fea13eb23c5cb77e086900ad4551ae5eb49228c8d6bc6ad557b05b226eb430c98ea2291cc1b708122a3d5657c1735cec9dd78d22de6363b2c50b9440dd19754156cb5ab93df29a27aef25ae6a91f14a96abafb2985614ec8b91f5eebfd11c5d9056b012dd3c0bc789856ebfd5d23ca227ee11f28e7164fd57145cdfe6c11ea1eb1f7477b55529a6d7d5f29baddd6e737bb05c2d7b79aec1ab2f04f250dfa7d9a51484b59099b8a4c9ab0d2cb6e35a7f7a5491d9d31725e30e75a4d628c3227c565dad2f3f9723bca54865742d23e12b49af7c1bbca6c71e456e95dc79a4d4a9297584142b056c7a9b711d6f578b)
(pk 8 27 0x2a629ac37a594d77655edeab88ed146957ecbb5768f27c962d7e8025d84abba58e9ba3b3f544d9f99f3df148af56c17c869d7261bdee2a0db1daa26ab2f2285f1e336f9de3b49be5faaf1bc5e93cec70c77348f3ccaf9fa8b21162f112b8567b425d23bdf30aee9b78362f3da4e6738a9d8a7242f45267256914612df14aaf16213144c749d7a272e06cbcf314c6ecb42fd1953deaf909b4b645181b9364865df8aa8a57fa4aa9f974c88c39b161696f8484595f0a97ba48e3bc522b0013779663c022b0a91c338e5bcef6cd791ec77535f2ab4765b4f099d2f955a4e2f93eb6abd3456cb6e156aeb))))))
(br 124
(pk 8 26 0x1159286eb5588d873057b987530a8cd5fd3df14c784909867e1e7772361d3b4251b477eefb4956d1d798b456b11dfd8567782b1da129a77ca0ad1fda153b82b0d17ecbf0aea94eec878246d1dca716e82b7ca6abc46cabb2bd1da2b050e6c13b4bf65157cddc1b94cd6afefcf9bc9f37b1995c09d65335a7c2abaaf1911d9f8566b424544d77c595cbc0ba18de06d305298bcb48463b1de5a7e6afcac57fcf4dd82fb7723ba502b7723479ed949166b426643271d0c57ff43be659691d95f39acf70615f7705fe67ee2c46c12be1a2f1)
(br 159
(pk 7 24 0x11dabcaaa3cbf1d8ef2735dbf4548e833de7f5795e288ed52ee3268cde1a7f957157e151e0867e3b775782a31fe28a5273f3e4fd770e746dd29db05fe34af192bf885f68e6988b98b418aa990619713bb04bf29a2a7c379fa7e8a4f9dee89f41eb8c70d2d8b82e6f516c5a3cbf2f)
(br 89
(pk 8 22 0xee4560af74e7651de2aff7594c2a999374647d796c2a3efcf98c974a6ae0698f653daed3b2db040817155e78cc9f5d982be4555e05dc77192b91e3b0c7f9b88ccf6571de9a7ef911a6574535795dc4544693aed0ddde40d263fce3c46fd3f7bf9d163b8d96d2ca17a6731eeed3b1bc09d7da482ff2e20fe28eff717c57fd25a6b243fba01ac896777f8fcbf6a85d32f9476667f11edf49c778d27e47dd922c5f2be4769f75bbf68ddafd5649619d7)
(pk 9 31 0x7f9959824edff0ca4304a72b1b88d95dc6586197e65b79ca5feaf8a1fa98d1dcde43609527e4cbdfcad2474cb859f0ada375bcea542996e56521935abc535b7caef167b915dc8e34aecd6f92def8aa3c86039e5314f233e21ef0ddaeed73ccbc712911dc3648de2377479e46706714f9ab34ff05c6b2536b8499222f8cdf6abd6bbe634a583ce3e1857c5ec165b0c57e432476ee7b199f3592b263940515d1de8c8eea4b60aa18b470d277fbe63dee6536a8b80a2f76c7627fdcd1ab9ea333deb2353447c3312b96c613d5f6f3dae1bb88458cdbeacc18f1c7693864b67a80ad191d8be342ff16f9dfa3b2f419ab3724f91f3e352ed3dbbf314796c6965154b2aa2949cf27b79ca6348fe3e65902ff3ff888ecbd94f7323dc6ccbdf8f9e48d0bd1db10be1fc0ab9f31498bbf650d712b94c977607363a1e48ef1dfba0cc15d8b9cfd068ed1c028ed6e2cdc378ab2be631afba648aef99dc77bb79e54b1cb7ee830b8df374e70ddaeaf4dfd))))))
(br 100
(br 102
(pk 8 22 0x15131b64b0f67c623970f83972a633bfc393cc25f8fbf60cffb5d940286d579e62e909a15e7d4b0e6165a9b72b2d98df67b0260d66131a6fb255e6b56441ffb10b7743cb8f88613ca15dc0162a57bd0a7d17d872d836af1984f6c6e0e5db69667cee4422ace532b19542207de4656ae33010ddddf414db8561ccf079320d6cc64b36dedaeca1bd600a7872e5f8664f7badb2bfca2c9eeefb1dca428c7d593258b5)
(br 60
(pk 8 32 0x21e3bbabfbdb7edf1174bbbc3e835d088dcaf90f8b29d2c629156a91993ddc5eedd51640abd1d87d79010e6baab4bd16453b26ced992963b857ddde51d938db6410d23abc99d22209ebe5ce8a93a6ef7c700fbd5e01635a4e9471663628b7179de8ab2f28b26d96b04ddffc29359dc590a42f264b271a5eb9cc7fe93252e0f0b51dabdbd5b0731aaee38a45fb244d36847effc1ed90530613b3e2f62d81f921a77136c87cd9291bfa507b03759f09bb87cd70da53184d927bfb25b8b1)
(pk 9 32 0xa464d9abc9b6b16413c76a331baca22947ff8ffc96b067be50f3ff15769f4964746c3c49e947c570ca2bb56623149ae0d97fca27fed91e3e4b26ca8af5e7fc6c6ef7778f3c9356a31cc6493d1b5592d164aeed2887dd88f8308b3fe6c8ed93cc6fcbc167ff8e076570f110c9bf062613ed2ecab844655ea887c5e37e47e23fc7dc4d613168b28f648ac36cd41e02969568a268647c92921cc4f1f5671c592bbdca2ed0f66a1e5b1329ba1a7f9ed1e221fee8bc8fdb25bdcff1a4f2887d762971de863863f9f427f605f664d1e6aae6489bdd1db283c27773721a3c681a04c69ba1bfdc52d89dc308023fe395c20931480a38cd592c430c76474291b0bbcc185227a3b33d578ed466bd7b75a6c03da3cfdc8e1e3df24be5287bc942993b62686748094706318f07bdffc7bc78d18e1a0402d46bdaeef28ba0a8e33ca3d0aa577019ff3cd0af7c1988530d872d83cafd925aec8a26bb75bbb6c8e5904f0f151795c4ca2c931020d7d592068b2cf1d3637e85528ac770df9361cb679de82e6a98f17246b0cafac95e86df798058c477f7b664a58bba96218e1bb914d5eef3cc64b6c95115b6d70e45216cc992f5d2227947e39f)))
(br 133
(pk 7 23 0x648dde329a15ddda2f7dbc65de47706db2e719b17ef2e9dc30918617a38aed632bc96bd1f173df2286fba77af07b8ec52337db6caf15371790c6edf0f11c0c2b973d63b77154b9abe2b6c3e3307b7cbf78c2b4f115dd1d86e1f1a218dd888f62f24ae1f7dbb537431bc9eb370a58ef59)
(pk 9 31 0x195b636d9314c78ec2e2c9b71e1a576522dba14a84f7bff31e36114fc8f8ec82bf0ad1b2583d4c15ff4abfc523985764c542b1dc619924b184597ea368617b68cfc5476f855fe8ec88bf3cf15dce27e98fee8da64c7e264f9e2b7cdb2238c5b7229efe7776b8db8ad54363996ecfd77107163663db8686f1d87fec5f91d95c8f9e2286eab5fb0efd14cbf7d9ac34671da1b4af9f7b75e638564736f8d6406f6e5fbb4c91f220f7d9ea172586bde6b3b9dfe7733e47ea35bbdd0c3d8b24e8de4b610b3ef6c241432fcb7efb7bbb83c2eff2e72f9edc48f570f815c6c5962dfe5427ffb1cbb1d8a913fcff5de348d9771db5974c59fbfc521f3b97386e58a457bcbf42f42eaa34e71fbec3721b3c710fb291576ba3b2a90c1f173c922f791e962ba79990c96177f8fc1ed727ef9ee436fabd643917590d1786ea9157d8aa8ed93aa041561ba4b9d557dada473586bde27b88a91d75921a6b79e6601df35e0c220de1b5deeaa9adef30866f515c9f1dabdaaacb1)))))))
(br 141
(br 165
(br 105
(br 143
(pk 9 25 0x2d2f995b275ef7f9938e6c9ef8e158fcfa9b936b7f138abe6a69389d6c75631994ebc6f3895dce2cb3b0e98cc926d97fcfaed248207665e26970b91043497ce287ef18fc6174d4b9fe2ed4788def3856eb3e9a8d2b54c6b23a1a14470ddea5312b6128bfd3482b6c58b6ed31ceec67aa69923bee81b42e264f71bb18ef2640bd5cc7e6a02f56cf9ddca11b3a175d0df2f7f14ca164b7e4f11d7f95cb66a4476b19ea749eb36b19c8e9dcd6f785e194c63ca29a733dc2e2f9f8c63f292f79c9df161fe383595e7913de9cad3de185c11634697d0e9ec2b6a182c35b0698cd63a5b3554cd3dcb7560ebde2a8d2c66586179b8e58b7122e5549f45f63837652237a9cc96a71f79959277aaccb3716e6893e555a6ef7922ccab6f5055caf78891c65c4d5b09077286f3e8a5d27749def0d56f7b18550d2c632e21b19fdef0ba0cc899ca737589521b8faf735ad2090caa32cdc28bff3cae49c94355b0ab9552f3dacca225f0bfcb3707f945cc59aee85ccbf14ca5720cddb)
(br 119
(pk 8 24 0x39713b9ac948e1fc522a8ab43fa08e898bf7c9f7ba6ea924580ab6b2b558bcae629da146975effbc0f533af2412ef913d4349c489c417f789c79b11cdda1209daca64dcfa3f09f7c6ff5eda28d4b2fd6379f47d076322c82b79dfbb9dfe56db299be7d759f9bef73b78c5214e4416b2a315f7bf243cf586189ea7d7bf5949014df22430f17d06348ee76bc609caec3cf52b88d56c911ba37e2b6cee5faacf5648ecd)
(pk 8 37 0x7f8e34a4e4e6efdc29b7bada5dbb1bdda411788a14f5579f4ab3ddba6c6946d94a6c13b8d7fd8b28ade41b12debcafb7dc5b2ab37fac5e2e6537d5d0ec50f7abe4dbeb8acbabeda8a1e2b913f2dbb6181ef7a69eaaffd30e18e5079cbdee8f35b978af86bb567b9962ec2712eddcdde7976742ffdc3495889ea62fa1d830bfab35a12bb3da6d873cd06ff78c3cf8db96f7ec31acde45d937facfaba3e879fa7ea38e2e538b64bc854370bc6ca7d75bf41ebb8b219f5758b17caeaabcf17a0d89fa4434fd8c07b8477869dd6f288bdd67d715596e18762a0ce48eaf76a6e487eb58fa345e22d957aadda725b8683db034455641a09fa4ed7cf53ebf5da359a9f1bfe3179bf56439b648de7586a6e2f55bccc71e7bfee7a9056f392e6ed4d26ad)))
(br 95
(pk 9 36 0x17e3a0bf1468d1690514273d432b59dd84f1bb8c21d8e3118610fc6c93bef17fd6af2382e25f93f2df2b3e5141d84ab9c3b99bdc77b42fc746fcc7e7cf0bff9a956834bf61db0aad9581d91d5e22eb17fda257e837eb767cec517e5f548eff261f6f54f7b047e2c9ec8e849ac60ed8d62c8fa94b034054daa437f95da2f9372f3a11641579eaad455587e774b798c1311a515ddda7b1bf6db92ec5fbe69ba1e0b161cd8ea97d068f7b63b341a7cd8f82d5434ec45faaf09c13d59377762cc595dd02cabcd674fce4b9c827a99ec976a69f435760cbb3e668782f9776d2c614dc2e696ed5f996184588f5638725b653437efbc77c58d21df3631835790d149f1a536833ab75b08e3ab774ddc24735a122f3b5d637e2972c5aec62fa39db4518abd76c59dc612387d87270fcd260a536a87f143c8af99b4e18e72af869b258779bb17954e4f9d55994887557d69adbd7)
(br 100
(pk 9 31 0x1d656f4398ef129dd7665a8a17f64440521b5eec4ac61a2f31ccac726ea93fb2c918f7a9ddd18b1f0460bb58df43b8b79e5b06931a8c7b99e2e10afbeff3bfb9c3b98f79590f7a433a389dfdcf6a554aadb9b85ff9f36668ef8e8f2999f2f6b8ee759dd0a9a3a2ff1af41ae9ea27d744e41abdf413827e38b0f70c7ddf1d62d6cdf1d3b9f6d824f976a45e44a52af5ed3b717fa0ca2638443d5e473cb5427c597582976692e62c1e5bcf8bce3d79237aaf8fedeabe1e4b85d521391cf47197ed53bb0534a4982aea3ca267a76c73e8bdc2f76bddd38af59edb54db308b75a7fe0bdca72f653df89dd7641983c54e8d86b3e9d85478b10bb734c5b8b6fb4bbd72524e22795d93e2f51312bd066dd3bb5769bec95677e463b2b585cc6c16c9ec778eb61208683d7cfca26c9364eb5cd91cdb9b7a4dcef3eb136e760eeb86a2b24c6a94d59bb45b7d42a6ffe3258b673e657cbfd3763f138b042e3ad714fe69cf776aac2b31e9ca7cf94c823cffd3b1de768d18dd32eba15dc1a788ef777a3633e743574faa7598d2759328b132b8c508cecbb8e9bbb29ce2ab59a19ac82db3da9fb42634a7536b9f536bb8b4b)
(br 85
(br 143
(pk 7 30 0x433a5db19b27bddddf9eea8d76744a6b1ad8cd967cd2539f874be2a8cee1c771d115f9ea4ce09b225f929f69f477d7708ed62c11a76b8b1ca2e160cd9b2bb8f0ee2c3a624ca749d6c17fb26ccdc4a47bd8efa9434da6c8e8d7f356f72651c6777cecb87bd9bb3dcf6b3c132b5b21e2cfb943f04e75257f65fe7a80bdac74da9b9f58717e5555997e46bd708ada143fa7db)
(pk 9 31 0xee76188cf56f9058b3df699cde7b0e028956ec90d27db6c7131bc5138b2dcb1e54bbaecf6e10578b63d58277a957372add2422dfa1eeecde76814c39fb969785f978d04c592093e22b76bd54bf44aaf6dafd6f79813d85db0d5fdfab62af42888cdfd45469391d54657d65c866fcf3a0aa4f579ec380a3dfeb18bef93f36c3c27cebf5b6ed3bbdcb7ec5a6d312be250146f3287ec595f3bbde139d4da37c30dd70c62fedc13e48efa6b9f6b4b61b2cae6ede856ab709ea2cc31bf82ab3daec57b32cc5e3619bae71519ea1babfc4cf299c23b9d5d9f87ee28e2e7151bdeb333ca63f74938437e6ec157e18788abc3483c7cc399fabb9acf6533263d8207ed80770f642bf0eec71f3928cfc71b12b4a28f7fb04bf38b07644a15f0d5fbb3076ca6b3b789ef8af95eefe19d3892757ca8fb424ea227bedb3119162a33d4cf37f2b9b454f7e7e92d7aa55688dfe07e5a7be4e431293ebf7b85f1e47ed9ea08f8bf58e849adb6ff47e48f6c477ab166efc221bbb5eab4535fd799ef31ddc4b9c1ec156abdef7e9ea62db324bcbe76b6fe4a95d88dc2c17d09d98bf58e138bf922570bb99e9b8ee7e849acfadb55eb8879262db55927f99ea7b424d6c15ba7))
(br 161
(pk 6 28 0x12d2d04f799a765729ab50c41a77ba14356c6179e2a8969b348ed4b624d9ded529f7c9bf190cfdae2a434f362dc27e9b22a5a696d4e74236f9df8836dc5ebb)
(br 90
(pk 8 28 0x2f3c6f9656798bcf9b71178bc674c1f3cfc3aed830bcf71e5589c316aeff0d2e2b76f8c7150cafabd98b3afd7cc6f38b1eacff29db349a35b18a4445fa5bf595a7647ba027159fbe9962b610ddadd229288d2b355a4eb73ebdd0d5edf7cbf5fef18eb16b664eb8c63f79e1e30e1e2f4edfaa9bb0939272f8ea5888aec60e7e71ae69d3f3f3152258e79556768ac47880b6afb43c65e91675c15e3acc2d84edb6f904abf3922fe6c705bef5783d666dcd26b1888d3741a565c0516bce30873ab534449f4eca631c5fd13731bf45a22af1d3c91d5234add56b320ab49f7b92ce9f1be6ec6376e7c3ccf992c91679b1c9f12d2d0e7ae2234aa7283d669bbce7b70ab4ca294dd8ffcd783d9)
(pk 9 33 0x14eeecf608efaa9b889eddadf0d78cc631a3df5ee31651db2e6a953b67e434fe8352dae3a1db72de2a15d2c622cfb61709b2f37eb6c4acac2e863ccb7f1bb8efee5bdeaaf3544ed7387e4fa79ef76f53b7ea36ff70adceec38e8d36d0f163bc19b6862545a7088ee27ba7e53899316f35649fa56de31f97ef38886bfc5284b84fa2138b78c7e60a1adb25c6928c79ecabb76be487ebac13bcf721bba0db602a29ef52ad0ff843f9b9829660f9e9ab31f2ee6dbce9c9b989e69a515bb6c4be11a0d21bcf53e0aadee9706ec983ffc41d1926217c5d58735d1de297e9f98bc14718de3da5cc5bba95660ed5fbafa4982a64fa1a3198375ee071aad1462f89d313ea5995cd068ea3d74efda0dd711b2b839b1b8447e6627b7f90caed5148cc8edf4515eeaad1e7e3ffe66f229d10eed7acc57fd1ac96e12378eff3c8d2fdd7d90c48eaeb2eab17f2718ccc939d4288f9e21bd4ee8ad84ffd918475eeaf6fad823ecb6cf30d0b9f4d99ac58950a5b2fdae49cea5fce5)))))))
(br 170
(br 105
(br 143
(pk 8 24 0x1cddb89dd5f22bdbce3b98e2b847f2fcd6ae3a6731367d34871b26ed664433eb7f88ac6fbd41235319329b4715349c4e46f46cee2a9f4322a99ab388d7329a823b9ab8812ba5f8aaca222a7e24e6bf37113133f38ae11a45a2d9f5d619155b469428fc476c07a88a2eeba2a6b052ebe3562bbe9c23f9b19c635a5b76378476cbb1fe7c77412362a5e5dc7757038c79cad3614f49acab412d94ee4fa2bc591b1ef8b6cd6c58d)
(pk 9 32 0x10d5d1b3e9151c742765a7137bac798e6f3b3e5b5b98b77346f50e8c94ed40f79ca25fbad566ab72d8d2cafdce24cc5a08ef4db28a9e3350de2a5b89c2b570c8ab7e3545173164ecbfb77cf842ae15738abc270ebcd1c5f911786be309e9c15f7ceacba6e7a85c64cb54fd6116fbc697ab69459696fc055484e1e5bb8aadb62f3d42e5f865f40b9d21abe2e50169d3bef8a8bc22d37559336c1ea7ba0880b8c357899a478f7d0aaf5b5f63bde7adcb71e78e74faaf9f8c78aa70cbcf4284e2ab7d565b391d25ef12bb856f34db37e6e514555adcb67998e8e071aa4f70f1df2b29fe6608170857a76de2c8af52adf4823e8731d7095e6b3e53c6c77b2975acc934fb71539ee3f0f8a5b0d2270c89fe8115746c46e167c1f4e773ebf4829a2a9b650c9af688a771478fb90ce9db56bb209eee2571d473d460dd190d2b6a3602f1b1c77b85ee7715832ea1bc6f73c7825d2a8355888aa190a907faee1a4efe7758f3385ec6fca0c979f9141a78b1e1aed5e41b73ec748b628648aae7d0fe0c7dcf8ee8e5dcacb72f219bcbb30e2d8c6309d9581da4e3a4acb677650c96ed4050e8badedb56a68d))
(br 95
(pk 9 28 0xd861876925f79cfcec9c169798ee4f57e864b6835d20a680b591c045e8dafb21bd49cd0672a712c74a8773f1de9b08b258b42dfcdc3c35ec334d87b4322d20792e6e2a5f23dd0ea1911eab61ae6a09fa9a3bd06c5b541e1926ced7c50fcb4a643b9f770782a035e3b143b82ed1edc92b0c934752cf19ee0cb60f27eef4e25a6dfaa734bcf565591b7ccb4be6991de3fd5bb8c17161e6cf833b464ca5e7d0bf362ae9c043c55c33db85da7d0c8bd8b4dadfc87405f23479d8e638af16638e619317da411de1071612fe74ddda4dd0aeb09c44692b86efb6a88caa311aedc2ab4dd96c3027e3bd95dd3241aee683f492afb6a85619fbb4b613a686434e562c671ddcdb043da6cfd761e1faec6db8270f1bbe567d09359cb169b3acac32eb4d11015793734eb83167e72bf61d83f2a7078c1f91a11cf832f87eb7e57c53e7b5f643d50dcaf4dcd30f75ae0d114bdb)
(br 85
(pk 8 29 0xa95795fa79b461b8e80ac58ebe533567b25bed66028735690d56b316fe64e9b3e43d9fed03cde1abc4778de72cac6225e3b58cf50ddf23bcb6fb568899e13abc6443dff71f23ac6af2be1b9e61943763ed86f70c80aad68c6f0480582cfa64bf2db462af38bdf4ab258bd8ead578cc27599a44c9b87baece88fdad18d27b59cdc4f896c1e3bfc9f37d33ce59f57bf4e3574e43258de7d55abf5c9babdf2340bd046db94fb61d54b856f149952df6f38aa9c7788c860ad4c9c79e6f4eee717b1f6ef7617ea997f58b2ecdf25a7d0b569c594477a6ddacaf22c1695c0784f6f38d204f0ff4f9a715f2f15f5eac3cf7d8b26111362c75f2340bc6b8b5e9d46d2beaa355abde30bdf4f531c5e2202855f553f2411a6dcc598b7bdb3f)
(br 90
(pk 9 34 0x219c273f2fd599eda32db041e1539baf73169641f8d945a1f7e42a79bed0a3a9a79e217c2479027691067044da317f749625aea6e1e1e655fa862cd3b451a53774b9835b1693ddd7eb05eec5807e4553779e25adbec772ab89a5e2dc1aac2775ef8e0158183f925a9bacc5e62d6655a36507db8ba6372fb21adbf42a1ef757b045e39f91d5b85d823aa9f9709cb2b318fe4742bc6295bca2c3a2aadeefb133db460f7ea64af9e7c4ef3e56f9f1962b6c3226378bc2d62cfaf3ade9baac17bcc3e80939bcd5c1cff4591a42b9ede7415b22c8b8b609159c6ab6df132b8e381cc778aa582671b1de7f2e714b44df2b6d564b0cbed741ec11e7f2fd13153bc427179f0dff962f8aace28e4273e2f6562a62fce179de7ded9e7b5bf574563cd9f62d9455522fc99c4bde76f496b1c3ccbcefb73f15c593e5c8a8af6f760893549093a02bbd7)
(pk 8 26 0x26fefc5667aa6a0cfa71d192c8def4547dd77692e41b58f6af3bdd1dd04711483c4582b37b657b9dcf95125d1b6db5d755cd51a02de3561fd562af95d7b15df47df4a14a4d7cabe93ea0b76cabca510f3c79cd87214f95398d14a2ce22bc76bebee731fc7185e92b87f97a42f0a82bb8ee6d9ddaf5e67a36856b8c531b1dd07162bcd775f2574242fe2231cc1a77ebadcc456638fca6eca4bc77b288a4eed19de713ccec25cc69924f1b1df56df454dc5ee93d86e7c1fecdee57ddaad1353a2aea3671c729d2e2f7da763beb98e8e1a51bb1067733c96cfabe9d7576b36b86967da69)))))
(br 175
(br 105
(br 143
(pk 9 33 0x7ce4f955a4e64ccdc8ab6038d6f1568dc20bff8699b42a9d5aeb86267fd8b4d9490e6e4f1b16f9bb9373bc2a362ff7cd6946e1bcf6f996a5fd53b014bf0d22e26ad18c9cff9b1de31a4f6d7bd0a526cefa89386f4da34b8486dff869d9e50a573df1794a31c6158e55f37d5a57dda5cd34bf010ba28c177f7431be77862d21bb5af933e37b7f847aa375b169b3dbff295461695e20ed34b7d522d31e523ab40938be7153b0c13495d3b4549f290d1d0dad18c2cfbcec4e2ee23e3b7d42b112be10eb66477a6c4fac7ba92632be028dee153e2cca149a48ee13e78e13378ef1153b8dd9375b1e74571116b4a140949c8e34a6e2d242e3bc2b0144caec226d75aa5e798f163bc6970a656f11cf2aa5ab14c35aedc2ff16cdca4b5f7970ad36fb2df865da9aab6a3145651c9368def9e542bec73eef7b89efe31cade2b54cdc4711dcb89dca523da195caed5ae2a975cdd365383b2f99517161ca38c832ca76adb53169b98b62cfa6d69111af9c6a695bd0aab2a17e6e48d424e6b29838e180bb4865a48bee17dfb97eaa3153df245cc996fd5a028545de7a68d)
(br 97
(pk 6 23 0x22bcdc5fe624dc8c79abea2d240e31849be08f3f74718efde78b0c89bb52a11615439b430efbb486354a994d)
(br 109
(pk 6 18 0x57dc2c9116acf937c11af167e68caab55e09162ed5922a071b8ab5734d324a95c9f6080afd347f30557a4ead312e613815da63)
(pk 9 33 0x26e869a47425958bd9f51657c6f6085fc70f891cd55a68e2a7602f396fc5be6531bcf1bb9c5146f1938978a2e3da0cb2536fb88313d59da3b5dc23f111723794e18eee24c7779d1cf31e97ac11b8c34da62c98ded1a2ff8779962dfecf84e9b820ee9f0d351419e71d7b842becfb932bc5ddd396db20f37786b78646152b18d90cf6cd9929a8a77862f8b7cee723f8bead239ee1979c442d6cbfc694dce4f65ee111827ab22d7a0c05b376ed4b71355556627b1fc45fee1238d724ef1ab8dda7bb4728308da8e61bb4caeac6a6f6cd2952bd4e9f385feab60b2479f9d763fe2b2573147166fcd98b434dbfd82eb1bc5ec67bd0cd4888e6a779564ddab0536eb6489c79bce326c94487566211c1bfc77a6d7684950dea97b1ad0a793da4e1bde3865b589365eff1e363824375e49065443df571930c08326345ab07b2a2979bfd8269228bc5488f39bf124e866a02ff114d9acc5d7a7c7bd582e79d37062a3452e63dafdab3ea918cde43224d978b7e175484e4c05c9bcd3b15461558bc27df20d5f0a8f24d96f59061719b73f))))
(br 100
(br 146
(pk 8 27 0x5f14f1ef676b5239e6771e73b1db4e4293dc356c38ae65cad6a8da1d90a7f17c5de8e4cda41fc44f616939898cbad2b8e9ddfb16545c588487d6149cdaa9ba4f4e7b70b28bc69f71445a32e876c3ad29ab8c7f7fa6e2f9ac6949cf657a717a0c8ecbc4e3d633f4e8da6a8a7b03fe3b85aaab45a50fac9d0aee961163a3c5e6a86d0dff5b732b91d955677bb0ed629693a6e862f41bedfe34a59b)
(pk 9 29 0x2eddccfd3ab5359f7cec2dccf3549a8bd347b6329f5cab67ca5326553bbb10acecbbd7c4f4f81a77ac756b5fa76b93ed69b0ac77ff1de8333e7cbd9ad3b4d8d72729cf7767cec8ef1df2956cbae5d9ed06d4052ad3f5e3e58a0c68139ae70c2a32eb7dd7b8445aa65f9310ab1a6c054d6faa435ae13dddd247299ad3b09d9f0d54a7cd71636435ed8e8523a76cf857428a43761358d3ae4c29d5f70b46f74791df6515598ceec76b849d8e7dbd75b5f2a9b65bb1de642b1c337fe6a32b11a3b9de0c4d6ebd86edfec79d8ef8b4b3b46fc55f68f1d7922c0daa0a2f95f09d065057b2af611dfae9c8337e08f16eb3cf4676933c644f72f861bf1929cc749f3e227b37d1c69b8ca6c774726cbe29e3ca76b2b19f2c591c794c58acf91cc77914f22aa2cf993bba14797c8538b473e6ecca6fd2c55e2d369bbb5a3278c7e66f1))
(br 119
(pk 6 16 0x5580c9d690d25f0be9f927df9e22173272b2aeb486a556b13cef9dd81a59f6ab87ce7ed84b619118a4321ae62fa6b2b3caedaf5e43b4cb5f4dd569f77)
(br 146
(pk 8 34 0x5bc36565bc7aa536d486bf014ab8a451906fb878d8b3ec58be515be1ebb7a378ee5e0dbb652a7549b836fbb477eb130b8f2e916e1ca470adfec59891f95b5d9f79dda4f3b48f86eed5bd087c394bd6f0bd0cc7ac325b8d1dc7b1ab7b7d52c775b5c32af8d40a26ed49bd74579c5f5615395567b27379ecf84e331fc056ad7516de86baca91e024c6b066b8f65ec591c2b173f09eeefb117686b2b55be26179a5b075e5623adbec2faa5d62b26d0a71c32bb54f8c9a449dc286bb8ee8aab4df28aa3d9f00f0a6da9ac096f8d27b4b71)
(br 90
(pk 8 34 0xed0ae2d758731a404bd142f6309c3ff18f78be2af116c205a7ef9baf061b4600da295bc46f3609eddaab3fca1deca9f529071e3e47f56b73e48a2db7889560520c7322a7b3ed193fb25598df23238907f22386c15293ed91fb1654473e6021695cfda317a651ea57cd4956d931716ec0af1116ca3e1aec050cb46c580a2bad535a07395cf36e34aac9ef38b2354653bc9f0de33f1a4f9c51680804732297b3eff76b16bb56865a8571e4dea3e2e2d0d7628f8cffab65a62e0cfc2bb087fee4793f05a31db6e5e995291c99766b341fadf955eeb7695f13011567e9f68d1e22028cf93bb56944545ec5a0f5c4518cb7fcdc24df8e53b6ed83b224ff3424a6229b5bd60b16551ec718be39f0a8accfa88ef354b329acf9835b)
(pk 8 28 0x4f578d243b47be7aecfc34dcd72a6b3d90f162be5eed1bf0efb085ac120f1c5e2e7a8d1c67594dbbc6c17fb5eb28ebb7f98c73e17a0c57170cd72bd5462a84e1787561eed2349646e6c59ede7ab3cf6ef218bcf6e2bfcd9f4ecdf877abd7caf32b5b94c2767cf62f869e7e16ed63f8458d30dfe3d93c694ec2b7f85786159ddc2c11498a762a7e9916b5f0fc9efbaf0cfb4696f345cc2e75e70e53f0ca694c5e3f95fae3496e2365a348d0257ad87ddba0cf6ca2f7f9505ac4cacaca4848f6566eab6093995f361cf969ed16ef3f2becfbb5f68dbe30c96e2976ff3c8c215c74579c4634b166b4d014b))))))
(br 180
(br 105
(br 143
(pk 9 26 0x1ce39c90bae95c04bf6f8c592176fba4afc31ad6c2d08f65c2353f1af9c5415d52c73eb0eb68885733c4540f7102353f1affcd9926b0a16dc81e637588cdd28634ae23f3895c5432d7c97164a7366a8231712b97e6cd2bacd631f3dd8e160b8acbc31ad1b5fb0e23c526da837172b96c9931b88122c988a8142aef29be1e73e9b64a3930e2d62216ba59f1f92d15164971ae370cc76a1cce26a4dd28a39432576cff8d70e4317d6ccb336d0255546dd2190bab455ef63aecd47ec917c86df22a76a339621c72bc61786049adafab59208c35bdb2bb14e3beadf3c6afbde3f27bac590c8a83c089bd994c4041fcbf1b910aa0e318cbe0dd9222193ea780a5cbbd40dede23f60aac6470cae5cd5dac93e92b17ebb22b7e11f790c5c5f8548d69eeed263183cd5ef0bb58d)
(br 159
(pk 8 27 0xbb3bb2b02bb2735688b52191d6fce5b20d435f96d5e0a87b1cbf2db64a6af39238a66c2f97e1bc4ab09d8c52c5c39c423773e864a61a2a96c1e5bf5785727f5524db883d1b5def8d5fae946ce76c46f1c570264fedd1055e3ea1abce72477ff26f2b7481eb65b58b8cc8d593e78448e99554552e6c90d7e9301e71c17097f0c44e55e57134537eec87fa4729d382fc3454baf78694bcd8e04c40b98f0c5debf02c3bcf1550a64b129b526c37fd5edb055e62fe22617e5f2ba9c056d1379eaf06a9aeff4262af78fe2f85d52622fdf0ef0c592b98aea9d8713473f)
(pk 8 30 0x16f6b7f9cabc371fd955517ceeb7012ae226c3f71582379c4bc3f3cd74064ec6410bab42764b6c3453267b9e62f1bc71138d62ed1b8413e091caf95dda304afc5924763a15fee12264d2bdcff8b4e7bd4ef50e69eec3dddb465b7bdd3895056baf735b1dfebb52cd877639f58ca70f0b96ff437a6f286956148378a232da273dda402d95585f145c15fd8f3453eaad5f3107346d9262322dd6df65f729dfaee00b1bf42e7aab82bef8aaf32631ddbfd822fc637bbe8d1e6269b456d969c77f91365e309dfa26226b64b286a9d1cfe18b69eddcee95bfbc8e85359f43fbb2af2b03e6c3f169f6f507e277e85a5f3eca80489897ebacaed2db5)))
(br 100
(pk 9 26 0x4326c90bb0432c5fe837b28b6c3406b5ff42aec1962e94f29cc6472b8bf8b8e48beeb0cad2f76098dda79a6c590b4341a5f8bffe47b1354b3b456770c55e515bc5f23856c1c7136d96e6477b856c157a184f8e5fb5acc159317ec64176dd096c96b288695dfe25b1579e5065da7189fe348ea542ba53c7b2f0a7b78df84eab7b6398d76edc4efbd04c35b68af65da58ff7bca53e3abc8353f123774ee520f34b0c8bc2a9ea7e28d90dda11fbb33fe3c2cd286992ff7b8dfbb55e1ad4b664f9e7db1236c97141acc8e1bf4f2d86976f24f3e134188abc2731eb86b2fcb714fa6a2dc1ab445ae4d89cd574936d8772792131988b04a663749042d6ca59fedb6b8d0bf538824dd31b68d872db65369e432792c4d367b12d8dfe7fbeb28bd67c453e48b26a336b8a5ef078be7d655798c1be7b199)
(pk 8 29 0x37afc2eba2a8cbf2217e9ef70b85a7a97caa3f7b6186532394fe781fb62e6620f33237877d84478d737b8797e4e6cac26edcaebb03ca5ee833d4174f02e903ff61867f65d192394cc9c3c5104770b8cd761ad995bf437287b1e74f15ee621bda060bb09f87bde2f2fc0fca832db5805e323804698f36016b13d829b5f80f3f33114fd0c2a67f6ed0531bbb0f782c4badb198a5da867d7093d6d2c2e6a72b5e004b485fc65b7613730b97d067e656b1dee8eeb723a145574a789b9f86aebb9ff4bab616c35789c6384f4e5cddfda402556c22f41a3c02346647429ac1a5f5d86eb0cb2ab55edb29a2bb4bfd50fdc277d7)))
(br 105
(br 185
(pk 9 31 0x60899a8be53014dd34bf025574e6d9a8c94e9f37d2f444ae418a53fe927c97b8693b9d97d9f2be485a17f8adb3482aa30bbde8764d7aaa427be4f882a60d2a8456fc53f70a6358f0c5b4779889f772bcd431e7c4f3dc844690f7cdff729b6515575e3546d829bbddbe57c30f01e9dcdb051b31116c8085537764162c22fb740f60aecef4e9e113df15fa02c1025275597329b7ca78653b646ad96fcdaf0ef392e6df07189877cd8554e737647e11be4515fae10cf690fbf2de0f0c66ad9bebaf522b1682648d386dad909f8fc443359887b885522c348f760d2da6c4e792320efdf5defc7bca9326fd65d0ae48e6ec8eeb3248e6bda8679e5b7d1afaa433921fee95c0a3e9afb1df134571687c4eb769dc7793d6f53ae8670417e22d6fe272c968c82029a8646914b)
(pk 9 40 0x319f70c8a9bcc905be48b6562a1901576a50d62d752d36a917a0c6371ab32869bc31905a1c60be1fb86ec913efc2fc293e535787e2712da8aebb64922dd6d84a626634e3125cd07e314b4d8605b6f5a5ee5b8a2d97faf85c1fb13ebfd769ae204319fd78d19cb10adfe533ed382a96eb07a9f24f789c9a9f04e4c4b12f25c4554e3f42a12a53dbce4f9c705febb9b9355e631b82ea553abd0a024f9824bdba5bf27c2ef7538c216c309cbe26e7eab648f69b769b6b8e31d161a1482ed77ec10b93edf0be64344d4a534d2bdb90c295872dc50c70f7c094294d2c7bc5a718d5c341a4b3f05d92279b93e4dc96a709c984e6c3fc5a732689bf123a947ce94afeca6c47ab18e2d2d5e32cbd3f3cc34654b1faada87e270a98812fb2fcf509d0c867e4c637db25322fabc97b346e37c3c8e6a2f94e9c830fe289a9536de6d2d25bd36c90b88cf6af26e517b4629950bf8aac195b8a5a44e4d6a261b8334ffa0574b61d52b72df96e6d3271ca507cdcc58c8cad6da8b7da799be3f026e896618a1fd397e48b0d29edaaf7e86e85db))
(br 102
(pk 7 23 0x82af8a18618688935f2d561c45e797ef70142fbe4196f6c4d8a04f175915b7f66f8562b6d742e5138e396c34ff7b4b2155628c5199ab6caf922ab4e797599e1a9b2094f56ba4c2207b890444af8b4f925fb881d9fefa1fdabe5ef57b464fae78e45e1d75153654e9530c974a64c26353cafd70b9c883fbee36e3ba435d6b306b7d75ae4ddfb1)
(br 60
(pk 7 17 0x8370a2a9c6b2fcb75e14bb8988d82f5ee238e209f23588634f9253f494e76c6c411a6b4b1dc6a34bcc727dd3ac375c02f575ae6c1363b22792ca7f9117fb045e2bf58f64ca7833ef1)
(pk 9 27 0x539887cbce1a2f136cf9834e60c9de57cefe3c62d4e3aa7c92ecc3e55f8f6889bd2bd8dd20cc482fb1125be974bc86264b1988897f3d279ed90af6d8727d3721f4b648221fcf136f5dc2d57dc1bacab0f0bc882a9f74e24cbb14e97170a948e8f59b7ac731cef4b9b176bca657ecacdaa223398c95f6092dd6fb138d9dc20bed89ac69c4b3627747b55d62cdeeac8e6ff7eaf15f22d728830b17ca781e9b310b71c8f61df65fabd35eed535797112be5727b891e284b62347b0d26454f98f3b70dd8fb1a26a9638ab7cb653b0ee17b96ddade878c4c26fa9e0cfb7fcec2b21f13be490a83173c1bd3ce6c1ff365fa9fe9f31ca4bbc9b0d7b1eaae470fe8245d4677176af4d478829778a53b6d8ff8e41a0c6c63bcf7789ccf75da7b6d14c9d53d8691f7a49c56748fffb3cf6c9fd4ec72ecbb3fee620a3aef43b49d5e6cdcf1b2965dd393d8e26db43b5cf57bdb10bf86f925b55d622fb3e4bcafb463e4bfdc6dfc973f68549782261efe4329a22c175b55a345a7e39f))))))))
(br 133
(br 143
(br 146
(br 160
(pk 8 29 0x373906c3c2e3acb3dd341dc5c79b111d1466acfbe6570e618142a11de7f918dbff1a1a48ad6cf944e5dfc798e47bfe6c047ce9de8e69c9b74836b8c7f5b5f2a2d2742905e37bc690d1decf80818c7019911bbbdf2cb6e6030fa6ebe011a52e47be6ba031b06a6588f181291e4848ac05d2c74c9dfb12b80df31cb57589585684025de74abbe6791a58e439f1ce6fd4720495a3d8e348fe5191b212c4fd5d202570894be5e787e2c15b1c77b51bb5ee4bb7a3fa3df31e5acc54e02297ff9c3480a6e8aab3f574be61680cdcd9cc7398b4695725c16b5bfcc5ba5b9be6bbc3ea41015b42d1a665e7e1)
(br 165
(pk 8 25 0x1b0dcb841afaab4d3ccabd67c518f9dbd678e2f44252399b8f7e71f5c31b387e60fef431e6dade73dbb4d595e37cca486a37746b26c664b9edd3759f7fc7882baaa8bef9b2be44dd68f308af4e1106c52ba691c615dc583eed2e69a33ef257c588ff30efba394b86619b5cec0c215d47e3b1662c6965d1b6dfada52566030b571a73b82a5e8b27b1cc66571498f9f25cd2210ff0946d3b46d4dde335a4eeb25cc5b501b11aa6e51758f9c9eacc5919047f4ec7691d0a6e9a9db11ff274b9ef309347cf7f9cc5b977)
(br 78
(pk 6 20 0x2ac8f277f812190d25db69b26dac23d652e2cc77b1ac3d092ae3dbe26f36c58883cef754e03)
(pk 9 29 0xdb8a4d9baac0ec05ee02934682e3e70b52b86f470ccc58be8534c59a9113508f98b573174e2679be444d69a8542510450f4a36ab024b9dda57356fc31f644bf0ac54f37c899f70d34d406349ba69095d36a53fdef840d1e66a1b96fa144327538ef47ad06c78ab9bba43c5a9cd6f71bd6603c71accd9f3dc66048a33d461a2c8c735c9c662b31c981fc08bf0ddac430dd6012623c770546c8d964c7d4663a379f792366b01bbbc7f0d251edf3162a44662c86bda14ae4b9a4a562c15b5bb5374298e8f6b17a7c888ccb7dd2b46ef462d0a153642f4a369d8c59a72b23bc6035381f7509290b8cd29acfa10e69970518b7bb688dd23bdfea2d0925dee939ad376277e399b9e4edab2fdbea73cc3e7d9510fba15dc0ac7f0c97362d09495bdda60aa907e6aac316e7b48e2ffba3cf7a73cdbe19f59a834d43e29ba529db2714a43dfadadcc3e8afb19a4ed4351a47167dc9385ae545a15dc1a4d6855c216b017c8063c15ab8d7bd67cf1ffbedd635be59f1bdffeec5cd9d1883ce38f2ee3f515a107e2ca56b70a3c2a6de2cef7477294254fe7))))
(br 160
(br 151
(pk 7 25 0x14d691fc4a6b2ba158e9b134940c1b3b76c3b270e977a36177dab409ee79569adfeb30fd59374d6201f58044a535698a3c6f598ef7585d943ed407c042f8b0335bcc1a62fb7d26d7e0f2466795c6be662dcc31526e6b0f11b525fe8529b85940343678a4042d4dcc48f5724f6639d9a7384231be7)
(pk 9 35 0x1b24d47c577e4d8fb4647fb91fda4d2246d3cd921724305b359f25ddaf76f5747f6c9fff3992ea6bcc8f027cc0c749347def78e6db2ed75ab81eba222975bb484779e7ff620463c3d36d46396539895c2b6f50a11ffb4629354dbb54af9d98794226588d31e726a571a267fca59a3fbe610878ac4a3480a14f335659343eae4c8d1deb301f09f6168c15d65c7e733cfade8d256a8973b737bb292b47b177ef999c623685e4514333cb987c32fba54c9c8a33c90915bade34db85091bf9809ab7bbbf18a7878e90fa71099a06748c48845e59450579319aa701bac95ab90c828e54a18d28561a10240628c697bf3eb3658cac5bd78cf376b46f99f49585628d7552f747a6446340d6cb636d71cf505025a8c9a62025942f994556f70b29e0265e9375f16d42b4945ef1b45136669c41e730050f496d136366b6bee959b73a5078c7dde710814dbad4ea61f55380abff807a1627986836cc20db6680c2f83ee32fdef29c59d28da8d9778b9a6a9ab4bf7d9cbcef79e50a939d))
(br 188
(pk 8 32 0xf2337b817ffdadf6228523a10ce1dbac55ff9b47cfa4f55a6e029e68f23badf2a701ae8791b6ac38de4339cf9fe4d663592819cd6b7c81028d08575a9d80ab804c5c6c527f3e485ee1a576d898f9c581a4ebb9645658895d6f3287885ab3eb37b91f2733e976e665f7e0e793d881e479ed96c4046252939a4367fd087c048e79a3cbf650671613ffe9c4ccbf91092866caa97ba6e8f0d2e4f30f955988596f38d0958b03316022965ade2303c0452f3cddd10b56784cb9ff70a6c7f3bc49d691547b17f98b7932db497073c044a15a159f7733e7be5b1633295dd326234839e254d93cafbd)
(pk 9 30 0x2112879bf34a60e7a15877fa1882a8b7495c544a4ace4ffd96099ef1a170b59ffbd1171674a50c46b2b3adcc4ae13cc04f8ddc777b83cef085ac7f61de312acb9ce587735a3cb9c1cf629a0f378778a9ae6e1087a6b87e66c81e378ef748950acb28a11d01a3c552778e6ccb35b3109dc1fd63918e2cc58187c34fad9f90373b66197346c52b312bc60db2c35872fc75bd348425363ffa9c06bad91a83eed42bad1bb8d73717eb3eb1aee68d89443f32cced04aea6ef6312a17c6ccdc3e0da9d56033cc32d62a312b839e0d8a9e619ad1ad735d2e70f0cd8b721298b72175699e337cc1e19317967cf643fb59b3b665bd86996c43a0f3b4de07f225cd85bec51b0d6f4741b966919e0ac555d2f439c2d6f4d515758b390255702de873e7c726927b1c253e69db64a6a53ca4eae390202d2539ba878b279b3f21e2e8b4255716476b4358fff8d6f99db8b49c1fffcb2ebe612953bc1f15c573e8f9993d6f15eea126e736736f5))))
(br 151
(br 160
(pk 9 28 0x1320dcfa6cf29388cd63bdf30ab1c1b03236577686b65f356cd00f7a33e2315151d3812514194e1e2f5be2c57316fb0bbcee1478f9579583fdaad25d273fd563fdc8fa3c8f37804ac18ef0aacd4fd61fe3f8bca28b9b2f08c33ed1a59b287e6e2adaacc7f25d2717bb43c9b67c1e9bdb8ed2949dfe7f9ca951eed3c8f85bb21dfe2e9c1e93a6ed9654cbfcff9b5b936663bf1caf0d385afce18768d8f419078b5a41b941e75978ab1cc5b669cf386b51dec47ff6a0ffd8eab6556bce62fa1cd986552cad46f3ccc598d39dbd647bfe6e41fb91e7798b27b2c3c7259e2dda3bcbc5395f165429a14af4fb998b1292e4f4dd273942e7caf1993d960618b39c7837fb3e3be6c2ff98cfc31de2342ae5dee048aa02be6ff4db2d5a0d8cd7333ef79ca6f676c0563537fc3aa9639b70aab17baf166b07f841e1cd3b2c0c9aff26932822f01c5bdc9abf3cc5ff58ac18d55a4cc1a6e52650838b0125e9d272be9b45e37937ab078a46de2c27559ac66296aeb63addc30c9ba9c7f3580c4693b138441c5f9c56b58ef01bdc2e15ff07df53720e6907965ccbf49ced3aca418cd9f7f8a8bf160f439b15ad41eab75b51b1d37f3c9)
(br 165
(pk 9 22 0x12710499db55e98984df3fa36d7ab2e39599dc779ab1c95ee3e9bf5e531bcd57e679be19eda14a65792a9276b25e30148f78dab1c77acccf7b97eb9cc95783bebf6de617c4112eff58c973343bb7dda9bfe9f37c9b6a5f9ec777998fee55e53580bd2bc779dd83be3e55879376e46cee46ffddbb215e3e3fdf77cd63bca706b765079dd39936ff9b80fafdf46936535ccab1af7e68d434fae1f98c5e49dd8d680676fcc475177e1f167f3db428f7f6b7d5c250de061b9b27ddb3cd5af517380d4907d933733c524645973ab43727dd623a88f303391e65cf36867a3cdd7e62579d19ea61e497991619db1ca4acbaccc5f333e6d387bc18f98b04f53241d9b208f98b16f981907365bf2e77fbafab162cfbbe6b7608c267bc677af0831f60afc6662f783cde4dabf64035bbeb2648aef34e0f8d15c5cccc5129bcf5ed925d6e20f580bd6ccd9594acf99369957be62353aaf161cd552bdac6f0332536f9cdc0d236c9735799f9b41959a720c7186106e49058f693)
(br 170
(pk 8 23 0x18b7bd5959b749c1edf29c7cb7af3b468d40ce108dc2ee3bca21b94c586bd83e2aeb8318b56466d43534f2fa155383caf030d31fddda55bacd4cf06d0dee17569ac1e2fac8678146d4e93bb852c7565f403539df2857c6d678af95ee3cbb9977c197d2ceb38b7239548b0951bd3477b6d56aeafd2c777e7917d4fd169d2fd3c9af68aeb087395a590ad178addaf2eb7397ab5c189b060d9e69ba1b3c28fdc5695bfa4f8f9e62cb7a41bf4a26795057dab701426bc6b39c109878cff4acdee2a0f4271639acb2cd95924eaf3af2bbade03289ecfa1ae14dfccdbf164ae3c8ac3e8b595ee7923bce7b67c352f41596447d2772be3675d6457fdd9)
(pk 9 29 0x27c19e2cff8317b653b46cd4d6026cfbef9c20157ab1e468ae0267dfe028ab5ee2cc984933bd608ef1f59e23abca487271f5369f0790c690ddbb29b9b3ee3e5586a0d8b1364bd8613d87aa147cb2293271c7df76507b64832fed87a87ac181da38d4ac98736ad62c661bc47f1abb9c977e2fc1a4e4fab4cfc302b39656f184c0e0d6efb3cebcafd97cfb43cc06cb466cfb7af5029da2b87f269c20e19ff32336fbf47d92a77cc8c1f2f1fa032fe6d36859d92e7ee6f552a484d0c6867dfead17bd66c018378199bfc464f93d0ca4a655a1af5538fbde6e3dc7ac335cdb61551aa45e1978df329279b2b53bb7ac9962ddc41cd98bf4ef07786f9d58bc066c8fbdcf717a7dfa1aa9ca006dfed359ec5e4dc647f49d92e4f30dac9daad19ce4e37ec10b989e54e3736564bceee7b77e2f3bf627ce6e3bc35070cb7af3169e17d5e9f3255602cd866af648f86f67c0da827c195c546c1652b4c2d99b7ce69d))))
(br 159
(pk 9 38 0x333e81ea6831598d82f83f1693bcf78c6f2be72995281e46d084e330b8fe55ab99e3bcfad40fb307f2f9b11a3c0bc6e6e15308af06d90dd18649cefebcf241554a62f95e1e29f44ae7f0207ef82ed91fd4e535fb0e06e6be5569438dbdd66f9b0e168c2938cd1ed90187836177bf441517c05d11fd72eb9caf5bf1199e439b10c3d5cbf8a068c357b56f87a15980db2550859e6a2bc3770861b6d66c5aad528f6c8aa8304a7637a39045b50fb7cbd370ce85e211d1df5e5ffe825e28974542aa9effc613f561c1faa0aaa853da5e9f5c8bc7fe8a1c58970baaadf3f5179548bf36befd3ba7603349b4f80174b7e197346dfac59dd4e1a5f80dee3e5244d808aab8d5574a1452e485c70b5fa691de43aca69301fd13164255b20fe57299040917ddfb469bb6527d10c58fe8949a3c7ff0a9ad99a221c59a619ec59bfcd54eaf6fa76939ec4e18e9198bdeb04ee3bdeeacb1)
(br 119
(br 165
(pk 8 21 0x6b74a76fd2946793578db5e1f77104d2dbc58cff380c9af632bbfcc12f56fb1d6fd7b53fcde19f3595ee7995fda1695ecc129f386f389bb9ad8b6d80eb25666e7d0d59e7d5659423df5d1d4d4dd88f72bb1d1219dc1cf390dd377bcbf1367ccf7ccfa3bd6392ebd996e2c65f7c71c8147d798deb367d3779c1abc86ed95d316e61e898b7fb04ee621f5980a0dbdd9e31f2bf4eed1eb2295fbff31aa6e63590f3b47dc9dd2ff4ec5274a5de73ce6931774243e7be7c060acdf47311a4f702884c3cac79d1130375e133a6ffccaf8b1ddf325caf34577cdac84abcc14a2ff019ad375d11bd81e305cf8569915f0c74ee9a7b95f7c078b2ded64dc3ffe37cae51669c5a88f6ff4bb9c9)
(pk 9 27 0x2e75a5e474ff0f3a2673ab47e492e033b8122cddc1e035d6cd640ffd0d3ee4f8d76c77ad01e7b111586f3a6ab4091d6c929ee5e64b11e628983b0c3a863583a546195715c8e49320434bc992cf324068e4c3a7f0d60269411e72834938a579284d3761cd65cc54bf351fd959cc85c92397e1b8880a3d697917d0ccf27c7f12a295a82af9a12a5c67bb41a4ee4fb862cd30df474e2d3707469efcfa9b99cf24d1bc92e1eeeb585f3b0e664a18d39f0d255e2ca462e19a93e0dff8c9997f93e254ed9f939bddb0976d9a552513cbfdee1e03ac806295645cbb2496836cfbfc5227352bab55f8b1d17bdf45c8513cb0e777dbdf24463f8e61b5f1159b3e29118e95e65bd29ba4d262397d3dd051479af1e59cc9779c0f5bfbf12ef95a03fbee4cf2fc34c3c93e98bcecad112f58272b217edade37acc46ed116f47574fad945025be2a9a264bf3))
(br 85
(pk 0 0 0x0)
(br 107
(br 157
(pk 7 23 0x10ce8c36ff7a14766866821d530897dd3a24d023d9de93801c9b79042e0d97e239deb2e2f8a8243f864d232745271a48e7b6c9083cde4f80fade7915c99b17cfa8db641ffa7e9361928bf1856e2193e590cf792ef8ce67cc858b395cda8690d266525f333c822a4c1bcdecdda33c9d1de0483c4ccf20895941cf1577)
(pk 9 33 0x2d3f6bcaf0be427168a6591010ce4a69e4ae74ed6b2099e1dad68cb7be893b93cd6462dcbdc942bccb16b794993e73d81a751e5e09a655972ca9b87c5ef73eb468f60be67787930992973db2a149f7cc07e3d5f0a33149e65a6120fc78ef3dbcf924cb4808bea51fc2e379e49f17fb8b48f8d23255d648f30833c993997948ff99f3034d3ad902b978d79217e2d3b7cce9f72655d65b2567293e9a75ef20abf7c5732d0fa6e3bc01e9c9260d99e4b8cc478bcf24fdc15f25f33a320fa0b6595278a06f1fc91a5b617456c8643493220e93ad3e60f8ef26cb259b002b590527c924e074479d058b7eb1cfa1ef30addbe031faf317a257fccad330c8787f1fa6b7cf2c7bb76fad27ce4e7cc89cb179219688093e250bab514a6d43bf2b9d130199e11e2cfa7bcb078bd88ab1df92f9905821a716df3e9abf46f3142112cb9295))
(pk 8 30 0x11b305a2c5bb9d0ac92e76b868f23acc067722ae302f594ff622312b7768add1592ee7430d6610d5ec847fa2ad0cda38c791e7240a1a03cb03724c5be0c8b430c9719b6489be1f41be480a84c95708fe95eee7fcc96679b3f2cd12a6f99839f06430215697419e61aaaa2c307ab4cf32ceceefd4f93b32b8afb073c1b6f80a3d66d92383cee2e214060c9f3a156ee7daf09cc5952515c15de4d79267a12f7839e4fa18746907368a5ca646f5992e3260c7903cb079ffb26f494ee4c412f)))))))
(br 143
(br 160
(br 151
(br 165
(pk 6 19 0x7c9735a08be2acd74bdec75693588363a313c92ead339c9c6235cd678c7bf3647527d71c98a9f6d0a6d8bf3bf3)
(br 189
(pk 8 25 0xc7218f56b796f479ad2365235b6527570361b1d4f8b0a61bcbc6c9c6c3bfa873ba47932e9b1854c1ad929a4fb60fa4e1b85c616da0972e570dce2a2a9eedf3ab78f35a154124ec1573c372ef54f106ab457d94caa8de7a9d8cdb0d9d6c77b886ae524372e5fdcb5f59b80a0d904d55230a5c772dfc5b21bf33733c8188dc9db7ae7ce14c762cdbf9ab409391e6642eff2adad4a358a8e8f969e11ac836d36f5dbe859a0aa7bf5be66a1a04c356b5c0685021e64e633590e9db60f8d20855d26b0e77f5ad31f160e8d4dc05305e20d86ea901a17bf)
(pk 9 27 0x6bbf3b552c5d654bba45882b293775fcd37b232ee672f3a6cfa20a7735e24d355f8eb77df1d679efcdff99ca6eec8df08b6d4d580aa790dfdc4a46854d355518d1f26eccd91d24fc4a662f7e3849e19542ab13535fad8e15254294d9e1d0e8dc5835ac294295d2712b7cc653177ff502129ad0e9cf7395d86d971e456b107d5cf7afc5559932a66b62d6921202f41206180614367a4090bb6fea1b18a16a45317f0ddfef8d91a06f7cf3e79b21f4c86cd36db2dff985306ca3370e06dbe3398f9aa6bbf3a1d0313762e18af34e50a531d15ca6eb03a717008fdb64147ab41ee200ce904d63f2abde776ca94a71d9395a49fbf628525ecd2b5e4bb530d9729b62cd64bad26adf53f7ee29a3f79e04c3328fd566a03b2e1d29a6b7d0a79c3893876b48287df9b3b99d693e79dfb3c373b6c7eab7080950aabf30f6637d4ddf99e77ec43a06022e5f)))
(br 146
(br 175
(pk 8 25 0xfe56a7305a7b908255acb1dfab413a33afec8dfcc34c28ca09b790af3d5cf998ddc31d66f3cc321f7f5395bf10d395237afc433161cfa8d2efc7f4295cd43eeb1a3b9fad961ad1aa55a8a6d245be1a6c324da35f60985e83499ce1aef21457f9dd05f7ccb4393a162ce2ae8da15ef0b969fb1a8c936f779996bf0878f9ce3f338aa5a3df1cdd3bf8f1970ddc9396d169fc575deb98df5cddcefbd724e0f9a48481652ef89c615d23f55710b92eca73480e2c9a4cd9518cd)
(br 119
(pk 7 19 0x2646d845350e53463eab2afdf8b01b7d377d977d611950cf1f8f05c069e2162c3d0dd6853432bb156f87db99e6cb0151e639fa988fee901c5a6e0313c1feee422624d11cb4ddee0ba78c7ad768577)
(br 165
(pk 8 26 0x6b6cfb3f47844f35f834a1b2eba2172ad17c4e734ff6235e3a6e77558b69a49b4a3e54d9844430dee21d73cd375d6731c9f69a35c28f5bc43c5764d6b236bb94486aeabf3c610183f0d2a85af78be7134a3ce4654365d5a710dace4ef765516bb7f53f5339bcf558fefb427d91311851e770d21f6579e625ce2a3938c66994be390fd684436033cd730d2216b712e60d9ddd23fe1cfb0fa6c5)
(br 105
(pk 8 28 0x7d8b9854be0dc680ec691a5595ade049fd27bf78c57c375cc1bfbca55d9dc2d7bf843f0c5ccaa4e6027b4eda906c0d022fe502e5fba17e6c52fc1b6d36d6df3cdb8505f9a46a287def07d73548b9879374624f166d0551b6d269736b8fe85c3a7bac5bf0de2a32e7ea6734da04e2d34bf317e783631bb104fe151564e1ffa49a5f12b8a7dab81e1f3915020d2b9e35d20d9047f1ce7de75da6dd657ed06e2e6faeb1fddfa699454f3df6cb83412ed350272efa7a4bb5e5daf5ef57c9161192e07abe22cae0d17e2e3e2bf6f0697e79fb63beb4998b0ce202efc1b7d95f2e6feaed2b9050d271a5b70a3562ee91)
(pk 8 19 0x690d2756afce30a571f6f257654d9a45102ba42bb834691fb29dca40bafc7c7587c22c521fa8b1d7eb795d9e7687ceebac4f986eee2a1abb76fd84773c2f9a45cd9e7bb932cd857a477158610ceff6190fb50d524e94786972e1769dd943509212df5de2eff9ae78101fee2fb7cf27da0806af4c7290d40fccfbbbc595274dd317c537019e44de4eee24fbe1ea5998a35018bbd53142e113080796a645d6b81468619b884ffbc65432e93f9c939a42f9276a9be1c34a7300c55be85451a6b410bdad1a45546feadf4d85c614dd7e2aa78441a2f9508f1655d82a5f6b01834aa11b6882e3be15f8b3f0a428f98cd)))))
(br 121
(br 171
(pk 8 17 0x23d4b377ccee3f0c87fec7cde66c42fcca855679b29e5a5b6030143eae4dd88ff4c8c2d1bc93c9b9499e02d3845ad0bb84469c0646fed76b68aaf995f161a7cc5dfcd9f148a4e2c5f1af5e95257991e52e2bfffd85f4f316a2091b0acef8b7f9e44f122f6eda5a48dbce388d94a5c7da0f1316ae20a19115c532a630d3fcafc47ca54c8e46b65760b71652dcf3cff3971ab883fd51588ae0d0f917ec372bc36f92efea049697db0efeaf3c3717de5acd186c2a1)
(br 159
(pk 7 23 0x50cbe0d85a2abcf006b5890f7c4cc9e8b5290576530ab6d3cf7926ed1bbf79eb4b7c053106d0e9d0a49cd21553ae9108ab93703b428d20204bfaaa8d3685f8aa9110091a57632df9a3df1895eea12da79c0bcf9b0ee63c58736cba58e02b9e16836856f8d387)
(br 183
(pk 6 22 0x1694512ada15504597f529a14f50b9adbe348fefb2e631005231451badf4289951b695c1231ab0b58701bcf)
(br 163
(pk 8 23 0x1acc397d6d62c9bbd5be17e196d22037587d1f6c887858eab2ae6edf5972e69b1ae9406bb1dd4ae4f715d8ec3aeea5d78b1dc3fabc7fd88609168fb573ae1f9e35b163fd3842ee2949e1a12e9f98fd74443e3e7338e22c9ffc63cc9a4f9dd8dfeb4522c9cc734c79dfadbb982d209adc234aefce3ee2b0e774787c696f45b787fc68a57b9f4cf42a9156c9e6f3d8747868fe2520b7ae4938186b2b81284e91ffd85ac39f6695de2e364247f0a4291a4be6b1ffa5271de3de74281)
(pk 8 19 0x24e550b8906dab36ca3c5f4298b571370d9ccdf0f969db5bd1ff604b169956b2d2080a77b6becb9cf354ae8d06b53ecb99f75a85717277e5a55c1b8538b4239df79df3026ca9c7e2b953fc6fe2ca932fa5b5398655293bce8574c58aa3ce4b9de76ac433f1eff29c5716e5e73df646bf9937b30d29cce70c84810aab5b08080c520de6ecb49cc44550e45bcbbf5daeab43761c9cf7da854fb8607e1ef987ba5d4370d38865469f669212050842b9973936b2c35d0acd8e5e64352442fb9921a3e6e0902a036a722c373939b64558dab54e7d9f6b986eaa35d0254e8410ae71b5d7914ed8539e799ae1b39a6ecb81bb39ab4373bbf0bb88fa9fa9acd5365cc691688493a3cd556ba057190d7398ba7184a4a6403be4baed8c5)))))
(br 102
(br 34
(pk 6 16 0x1e5dd09e47ebf7414776326c6d213fee39e3f53a29478095215c693f43d20105db69a42534e9294206d0b49cb4f3e567ea518bb8c4e8d1ddc8c71c57bb)
(pk 9 30 0x15771097dff9e7771058c1f4ac2b3fc6b651fc822b6d453c8d0abfd442bdcfb8508e83e4a3bfa508835ff6d99358aa2dcf06b5e8f8d2d467fa56658b8d0488e93cb681459b50da1587eb4be7212cf31da8df50b107ecd1e18bb882fb3f567c7f036c50c7404ff34896da31abd230a8681a69515d01a9c4614d988434b9cca3c7fe91dc3acbcacd67d08816501acfac52bb80509351d3585aba4e30e76d8fe77622a083326ba51fc2d1dca2f2e39e15ba484811a495a15708f88a51d2b9ac7f67d8862878aacbf7db5d8eed2ada8a57406a747dd8571f9b15cca543e0b4ff6b0a8ad9f2bb8509969c21864145505622a52dc7034825fb7c5f27c3454db0e257d9e57782b35fea9268d75a9cd7ce37c45893d6d7d98ca2042bb983594044a410bbdbe41b69a5f6015779169b3dc43d27d6a3319e64aeaf4cbb98c4358753905f6dcdef1b442d76a1fc5784f59d7c231f38a0bd2b68fec3b1f8948c536ecee7e7d8bed711318689f32678e894150121366969662bb98d21694fce615abd6b9dd88ff1d623bbc8c5d27d44115cfb0e2513309023c8fe2d0e9a50b9))
(br 166
(br 60
(pk 8 32 0x19695395a6812c77bd77d68e9ea1b81216a361fc5eda532b87790e949162327297b7395757a2b4fe8db3e32eabd5a5960d8be8b73cb9f8e49de3f38d73a0e31aaac3e518cbffda85667f995f5bb69c9af1cdc35f2b2e6ed0240e342df4dcadc7146f3a284237027c71b47eab6ae30224e74ff02b6e700bbf52a9c2d3b9beaa5939f524ed6411fcff213f56f9dcd773ca9759459f7050d6e65de417483477fd4eb9e3f9ac84816f407e796771927639de1975a5be1d11016bb7c3f27597638ef4e015de411fc5cee7acc06520831b4cfa59a00ff9a5c8e477a5a2c3593d150a9c74692b8feabd146510a64e9aa2c7773c41af9ddc8ca73968cd42b78de7a4eabd54ae86b7a771d0e628c77c78dcfcfd9)
(pk 8 24 0x724e7150e6e46f1deb68cb9373b9cc79b27e2787384b5c94ffc9d45a121e45ec953f9d7667ea2d1ca082b2b810e51e3bc7673896c6c2d74804cbad2bbc462ac8ddb54e158a31fb1e193cd4465715c09043b1ea2d66e26911b410e91e7e2f95dc4e4d37623c091b52eca8b1660406011a1b9dbe7ead779e2ab923cfe3bc5b695dee788da01242747eb961f77f275dbba3ccf3590cbbd70d3585695fe0beeebbc46d0b5de324e7f358b4168acbbb8cf78f1059ec72948cf3ee7ec9b20d2a1f4f177b277e26caecd2211fc25661fdc42b06fb249e3cbbc695cf03e7))
(br 182
(pk 5 12 0x24e692ef5cf7115479b9c2493d1642494968e96999)
(br 112
(pk 7 32 0x151966e667cd29b41be27122511f6e6cade306dbe630ad568f157cd97fc16f089534fccb1a5f34d2c8e1f9dc63a53516ae29f9cffb68af4a1ff4a861a1f1fbcf346f1a5d2d67ceeccfe3815318fe3f78d768f4bd79e6e9b56d20b84444a28f5a287e36c71194ddc49d5c45a379d1ee15b4a61f4599)
(pk 9 31 0x413f5e107c21860d89445c3c66cf9c7aec265b9f110fcc5216c9d0aa55da5eaa47ea4a0e7c147f08ebe537704f795a43ecb10d3cc6b4c9ddd5225425c2bb047e66342452108e62d159c3d2de8d2538d89b93c52855d87d7fdde9c1acb6b1a82ad6ed093e66b8f6e611f0a14521f81aeff301f14c89b953592ecb45299386a5c7fcc3b8cd9b65faecaeabca0d0a5ddc8c6ca992bb5a15bea15b3e23fea2c527fcbd3f5150d7cdaf96d3cbb844543e1a994247dbc86a67fce58e0d29e215ca641778d89fae1c504cb8577148ef4244a6b5b6e31c86b14ddd875cf1fd71ccbce577ce3665db694318699f6d67c7f1295d718ef1fa1455e7e132b8dda13887dda02ab574bf68c1f8d86532f9b2c06151a35ca297f8e3f6576f91b318cca1f2bb7d08afa332c7f2215b8cc7ba03237663f03f09e259dd98f0b4f3446c9407d48f8b9c616a156968c526fb8f7e52ff8feee9b5d570d018d28ae90b9d))))))))
(br 165
(br 146
(br 109
(pk 7 21 0x3e4cadb7cba51eeb7b1ec88f603721cb8edc9c4e603ad36c3cb9fbb799434f59ca88b7845afe18f90347312a469355d76a6be6747b0597275345f8a3b6de1a545749a0656b16b93269c8f9fb9ed748ef0f933b6a50add64dc58de6a4325f85760b8b9f681dc9c2923fa96bd7091cf7ba184587d877d316db4ac43655cd36296fd73dc63fe235bdf6e1353cbb8eee1f9a1)
(br 103
(pk 8 23 0x3b47303f86ee7c594b35270a7b5372e33bf9d08843f5cccf4dc386f3b89a843765a5598fcdb5f937273cc06bace624e858b1495d1b5d272518668dc9e19ac3b5523ab4b9cf308cd1492e7df927571e743c56603f3c71528c7a527390ecd422110e3b870e8f01e7cc58f79bd08e9355e9c290a66d2e2bc2493b3e9bf7109ef0a3238b1de211dee4f3ee623ac267c733176d0ab8735935da3f2e6cb361149dddeef20ef9eec2a8cc5fbde6125c4e6c45ce29363bd6662771d55bc6f7ba25e693)
(pk 9 30 0x67cf7b12e67493c37d91cf29a1d5f92eeedb451a5c27d819aca77b075aa567d14e75eed73edbc7e4c866ee4476a68c2ad198e98b6cf3f97bd0c62f1911b7f2fa39a71da747edb01f5f136c73e3ba7dcd8742e657edb79ac556563bcce6339bea9cd47e4ac0e31bced35770ab15aeba2fa6eab4d4274977f34258ecf94f8b35a6cf71e1ef4eeee159ae8c42f9a43f1bd0e2cdbf97cc3f9b847d5ab3e6064ee6c414ed8ee92e72b834bdf8a122257748ccbeab0b7a1e2f71a466f962f65d8a3c644d762fd4211de4257e45753723aac06c3bdeda17e692bbe6ad06cc4669a8a86d621184775bd573691e7235cd9eee8c5ab76c58effe21239a4c5a4faf4d5eb1da84f739bc3795d0955d3927f93e4b997e349ef8a69dca018c2a7554ae4b8ef256c74521061f9772fdf6791a51e3f5d6ba693)))
(br 151
(pk 9 29 0x79b517f949ccfa5bf2e65ce65ed396bbac734e09bf18e3237f99fc72aa523cdd8745aa0af3bb8f5714d8478eff39d91978a884dddcebfc8265c3471276e24611a3ec94d0a6ca5c4b8aaf130e08bf19f63d94294d9e7f99711e364def425e6eed260678e7ee2d649cede2742316efe366734e3e3b8a67e41c58bf0e3da3bd553a76a9a15e595f307536bf0efb9047e135312a166e217dc65df34b81b1f33bd0668cff68d059fb53a6b189a971d1326faa4ed4e3e5db166126c82a662c34568f1e582d513e23b43e47275703f9f39318de3bccc0c1ef047c6f76b5d4a32e8dae90b40677cbe7b3e15f8d3867dc9df6406b34100cef18ca711ecf59d3aa39c587691c9c6fc2ed729a6a6e7e1f931970463e21fbda9ca6c5a6b5c4eda1c5cf6a6935ec44e882e3e70fc977bb5c4dafe389b98cfe414d6badaa71323b177624eed2ef77fe79271594c7eb692e6790466d588ed7f9cec98f361f359b3823d7166a169940c608d3bc1cf0e60d9a144d5720d39da6a4da7cf88223f62cc1a1bc16ca6e9b36505873acd58b35999823efb15e14cb4e7e76b643f85ab69ad8cb9a76aa9b244825fa683ef2fb53f1db)
(br 161
(pk 8 20 0x185ee8f238368a34be67e535bcebbbed3b5c4e875738792add38e3834554207c46471d2a80c1fe2fb20cd0f7421f62df333d67c4427783e46ba37ae60fc6eb81fbb1f9ac1fafd77d6d75d4c8627e84f6f9cdc1f9ad34b9a29dbc4e27576bab30fd8ef7031f17ed776ae99ef1ec9bd33c75d69b9c945e37ce3c7698ef319a947d76b30efbad96ba6e03ab1b275da72e2ba699b)
(br 166
(br 111
(pk 8 22 0x333593f9ec586904a6ca8dab8ccf539b9ab92e2698c8c34554892e2f98d8eb31ffcf1994d3747bdaecefb2e963aecf6533517c33ed23acc1b0d364888eb7ea962fac691dbb2bb5d0f8f782c5866d4239b6d6b835db495e5036820fb1846695bd9f07f1c7b119458ed7c88be938f67b91aaf647b3bcd76c8ef3598d8e3490c7fce24f0c1f63173221566e1fe6852ff34f13fe28449a5f6baac1b7be9c67ca41a46ee2998c95aad8e34dda1)
(pk 8 25 0x737105ae728d2d54dc47fec76be8f3a5093564ec76f406c5a3c84bebd46af11a58e22f63d99509992929b8260a1293a94b0873378537ab7a8f7b85afd4c5b05aaf78da0e509dffc6f0acfd5270f8fec594d1b50423907cf0a41739943fe15b1cf50fb55c88cfa3df14783f82ba033bc7ff13d94d8e8ff39fe71725bd0aea69493ffadae1cc2337bb4fd764e23fb1db27d3d8d39f06bf271ff89aaeba55d4ac5b1c778baaef6417bd98b31acaeb7be2c73cd376c9334e9aa54780cca848f8854a9b80d1b482d93787bc16a8fec74780c82a75288db2fadcd75ae0b9a1cac17bca28f1d6aa36b73118fec719b8e2c21e39f06b3da95ae9bccff904efb69b2e27231d3a6e3bcd574fd43ecf07d53b724753ada416c9ecb3eb33c6921bb))
(br 171
(pk 8 28 0xca5f2171df31195f88fe44fd51b0be2d046342eba6af5214dbe2c38fe252a8cf3e8dea2b3215b697364ef56534dcd67129ffe291c104ae87fd366b0d63f0a67b18ee1f79aec0633c451bf301dafdfea73066edb06b6d8cb7814cb8e79855d9299dc67ada3e09723b6cc6532aabb1d166cc708d37b6440fc283ec67dc50b81f1ac59a95c89966e472983eee7d97d08425500df6c69b9ad58e257222555a29a9841bae7e7f90a3e208aa2faade442dbca11b333d76036bb9389d)
(pk 9 23 0x85660f5236be3bf892e37acbaec7f4ec31f138c3276e2f5110d5d87f54cfa0c9dbd3287ffc862561c3eb8c7f3963b618d8146b3e2ff23516a51485a8d932ff7cd65d0b7a67c77aea3c82a55986b91e71d77140ff5f9c1f1cacf2bcf8b069b2cf1b3d6bac1f9835b3ee1dc8d760300c7def8e75d3982f9bd8237fc790c687f28f60f91b054f8b18b8f9b0bf431f332ac696deb9f60d8cdaf8c2a73e7b2c749c896f62ca61a5276c96fdb768f62335ff8d3043f1e47cdc42b33cd3b10a98a7b28f23d39cd8a68a5f26ed977538b9893f685cd25f4241b2390a194db61f5fa14f3f5c9be09db4e1a6ee53548ffded270b57e54fdb2b014e1429b8d7b2411b394e15fb0457d09f78be262c557eaf3ce2c5ee649d6f6090bb82d6bd6cb731f07db2426b6db168a47fdcdb189ce35b6c5acd373cda9f6335d42594fb67353be66a3091573f))))))
(br 170
(br 111
(br 105
(pk 7 25 0x1be86e18a34ab8375192d0e63bc8aee6b1450a9b3c8ac576a357ce4e2b8d2e22b8276c3dc6c571c67cdcb7d59560d8a4586db3196dc59e6683469d706f9c048ef14f2f7a18358d0ab7b5c5a078d2e25fa1b1c661a7ed1cc59dccf4d1ded92fdd62a6736b8a2353753931449b84b643485bc21ccee3bc573ca19053b35b1d1c5198b9a05709f3a4e851f)
(pk 9 26 0xfeb6c9d69baefe40f8a317c5b2449b957c4a88aeb57231c3d79f2cbb6636679c44dd6063bc3cd5ee9bef9151df82304bf08c25b26cb16c16f9ad2723c50d337471ab9145a01fcb518bf3bf285562d95f26788ef99bb047ce1135b445aaee5587c0611df4dccf4522b1a69143c47ba366a46303c13dca9dc0a1dc1b262fa5e98d941e7cc6c44091a4f9650781b5534157ac06bb3d9471623c5c72e5c772af77cebc736fdf162c8ef46c094d09cdfec3612267317d65cdbd51e7ee3bd4fd659757cebcacd59b972f14f704a68698d85b0cfb3ac981e262acb34fba900a6e260283def8a6db3cef664530e5f018b277f99497b91d65d743335ab85a1e4d5f917c645f79961848b658a5433db00879cd7681a18afc9e79499cf03dbec77c915ddb63bd65d5f0c1728aa2b3c65f9eb21b6c8b50efbe2a9372888d2dbd715daa9a04a2844a42d67d8b3bbe41b8fbddaeb78d))
(br 151
(pk 8 23 0x82bb0eeeed9cbf35a4e53b01208a9ad8beb05765762a932ee3bf881e4dab012fd8b597678ee9bd707fa92b77d092ef3eb2a73cc14329b2beb2ec5bada9aedf2afac980f72852b728f7e2bb139b352be3e1b2f99578ed82fdd87e9c19f117cdf01f3726f509d51932a4866a7c5866823c85fbd566f6b680a9d0b3472c662c4db975e7fb40c65ad5d8d09be24d99eca828d8f91)
(br 121
(pk 9 25 0x7cdb2354272862a1f6aa6a773672c726db3a301598669a867d6a01031a9f399fb11ddc7cf57ac4246d1df6c66f8ab1db08aa4dea391ca1bed8f37bd0d0ebcaae26dea8299e20a2115bcb9e7a56d46c746c44ef8b1e328982b67e6c715318698eab2880c3e6342cd6a812261998fadbd3658ef323657c586b84b045566c58736390916cd8664dacd9e2cb2b7cee42e6eccf8ef3bb7a01572382b3b9f63f8b410d4667733d0a4bd63a106f37348a1b1df16f7acb9364c3bd1c8a3d4bef7b7e190c6a54890c8e16b16c66ff582b598eee4fa2a033d8663996677966c591fdc2a3754bb3bf4260dbc04f318b4b441728ad5999e0382ca3e1a7d937cf4ac4254fcddc321ac3225974537d37fb0c952658ba7055df3cd5a1a9a4c9b114d2c23490a2b05f61586ecabf1)
(pk 8 24 0x17c599fd0cf314cf5b43eb49f6c654f9e549d0b4dfd185f8518c68eb7bb46b3d519545eac9ce253aadcc556604bef7d14996a0128c4cf1427b8a38b168f282851d79484e36f214122ba081f557e356dcc23deb67e63afe6b37d8d533c5b99de4555dd8c7bb55e7cedf3994dfd186a57ec798a63108d9a351eec170f13df1da346c094d6f441c5ccb3e851f771be223e2ac73967d370dc7423daa700ce6e8066f46c845b50a2147e29bb468aee1e77623f13bcbaf39ec84e2ee1688973a68debb76b16550aa6f649a34ae9e65d8a5cbb468cf0acdeb93))))
(br 175
(br 146
(pk 9 26 0x3bf6ad4ceedfefea2267d442e193ae9d1e2ab29ff147d8d27b73324cdd2ed95f29afff9b46b79371aa64cc1fee3efc939185c337cc53d668c0266ed3ecc3d249ca3009cbafdcc5a895517e2927b7927a2c93dd9f69b0aee011dccc7ceb56a2a4e8f1aeedfed1ab9f6629b4778bec5bac6f11932023f8bebaeb554bf1a50bee28c9ce17f9487cae9af98a8d3dc662be71efdf83f14550b8a53b3cd327ba64ef0afccd58b9b2ad37d70094dcca6f136b2c51aad110dfe386a70c9521a218d2395dc4348cc526d7775f685262b53aeac7ce2a6dd6cf86856ab3bbce06bdf12a558c2076a9758bbcaff14aa4afc5c58a95bc5532cdcd6d84d2bf069cbae568094ee18d2aa844fe656a2e7523b66469472b41b273155ef2b7ad538b2297c3be53d817b3729cd1cddd6076191845c66346eb354daee2acfeb835f18bec5bb9779ac695d9ae57cec4b78aaaee8170d35aaac4066804e8c66eb768aa4332f6c53519cc55da34a59b94a579a14b169ad1f9cb7c28fa1)
(br 118
(pk 8 20 0x3fc3e2be2ae5521ffe64c825e70558e2c4c52451655598ba90aa4ddcf63b957f952d5084cabdc87fe28f5932ae149a45cc99ad88a2558899d25d69962cf32309fcc6a77886847cf23456b85dc45fe1a263cc7e69951427ff370dfe1a2ca2973569778dfb1d87358d2729b15c1217fb2a4a9115c9ecae2c342a4c398ef2b8def9bff5472064db64344d99bec5f77ed51e64dee26cdbdf8434f676937606364d4bbdabf7fe771500d94d4557693869dc45fe635225e9998805ec39873aaa2c99f7926ca82d31c5b29eefb77e62ee54b3ffe7680c2d08b148ef00c7d4e3be599727089cc0c32a73dbfc5446c58680845812d92eeaca3f3f9)
(br 104
(pk 7 21 0xd3bb5d57a6b6516f2a8e2da91dc6a68c5ea037da2969793dc777993a1469cf8a76c9501b5b90f61a3bd3723b46223485daec4d556fb421cb7ac72a3786f580d639f3c8d2ad184a6856beeb7c95c1ad64c06b7d74a8d29a57cd5371bd0aacd7296f43fe71ddf203f984df33611556c466f985dd795aa262901a3d378b)
(pk 9 30 0x77eb7ada5ce0e7b14d1de1f1fd2726477e0b851ed56cbe69b4dc9b031949b548e3bd371fd5a3f36135f98cc42bfca6d3131949194368c2ef99f334d1eb9da9bf63cd3698be6524c686d7339f58b491c7f63b5f9b68c85351b328135bb4694531d922be6b7d393657292d77ccc5b31ef50ed426a8c8ef3bf79b5c2ed188cae8f62c16c29a037cc6ae8876f0bb5c1f23bc6a90bae643ee714416ffb6477825438cff20a7f814d11316878ec3b84528cbe5c262d820e795f558c6de4293888aa17eb356a47a8d15516c53ffdd0ae421c591937e6ee37ddcbf1dff5fcb5df6d18c469966bb537328081ae9f39f292d4510a54dac4e42e52e8c6f5d6b8b47ab1c6962cc7afa6ee1317350b55b9b042947d0ce747361f3d1cd9defb26fe5564dd48f56aeb2a018064c0f5797725a8505a1cf1de585827b304f651f7114db91a4c5d398bc7188e63d66e3b91ade3d4aae87c063795df3cbbd))))
(br 180
(br 105
(br 146
(pk 8 22 0x3c5150dfe7abac7a8cc097d4e35db4cfc281e33f78e4865fe38f8575b4bf86476ba152b1170f5a43198afd81e320d9a30be2a87a78021733623dea570aee28abed8b239f5aeee75b4bf42988d08e341e238c98932daed7d8082194f0a94e468dde1917c8fa8ced318d98b8bd31679158bbdbf5f98bba46c6de2dc8beeb238ab8e758645f0d3da4e31a51a938e3631ff21d3975f4e4023ffd8c4995c8da38789b528b82e3365e15697e5749c7c7680b322a6a43c5aec17de75f0ab693fcb25707d1c20bd9a95c463ee2db6520a8bf86f6bb93857cfc4cfc291)
(br 121
(pk 8 29 0xaffe851a7b394da9c8e995282b2bb89ca97165b728e3fe17dbe07518352e7fd9708dd94c97aeb22f73d468641b154a6729b19a6edf37dd30c8ea518d0f162bddfd9fe02d61cd8e00c53933d5a22069fab56dd8499ca7dddb5f8d8c631c6f0e35854691c665704636576306c63df5d3fd8e6a0da6eda61d3daf8e70337b5d23db4ad0ac7f82ff2b8be0ceed3201e2bb8b79ce44c99bce5727ec98ba70d316e27d1fa9c82c6c405575c3353cb5f6da14829399db42a8b8551a43a72e60d8098a2f95c5a3154932ae153f147acc5a2f13587d6f2be298d174a86a6d1856f678cf9b93)
(pk 8 21 0x16d131ad9046db95d27949d0afb0999411b162f8bda8b49d0ac72a2df950b8265318befb05f2a3426aef570855af3615314cb05c26a9399ec5834a463ca3e0f6c594c6fbc58af93155bdb21ec88a92213c0b1ab90eda110d94d872ded84f53591ca7f62634ca78c6b5316264763ae8ab2cd994256ae278bd707c2637ce7e0549b0efb49d04c68d87335ca27b42b891d6f5d9b3eb2b90aedf6c8aa4c62d95a36cbceab4dcc654caf3c5eb15bc1a2652c70e69b3949eecff7fb05375a5c243e9029b5d8996fd758e6b23a9cfc5f61def52c5)))
(br 163
(pk 5 13 0xff410187b88128a22855dbec62669b0b4bf)
(br 166
(pk 6 16 0x278dfbac41223333fd21ad77172551e09f5e717def435dad1af61f608fc23d2d93d5c4518fa069b8e7ac0314897721ff4b65ae1f333a4981)
(pk 9 29 0x1493d32ca218793c341abf5693206191643f8a0fca48bb574a5bb26e3d5c33169f6398071cdfc38ab016527888dfbda94e25979d368f0f7c5329b528a7fce21a2b38f6ae8f2031b2193c8edf11156d97e17ef65263d2e2f2406917de4a148ec12985d5b6d18b2abb1c7271c7c15636221cd0c5f298562c84d05bd1985a134dff98762c4cd788458e0b78bde2faef5f1abf697236264ba4ef76b8bed519b7c39810cdf4e394457ec380804cc1cc7ccfac2ba8f528b4f16e6ba25f6fc6ffbbcbb34938946705377806e3a8ce0a8e528acba0f23cc8229f4e23932eef43428cf7fe9b144d4655395599af12e8add62a80c3e08bc9461a5d21f170a651ea7131128a9421c71b1478284c561e6dfa3bff163cb5f46d2f47f25cff02868f1548ebb2c866270b92e48abb3eb28cdc47e0e4abeccd0cc73f6f5fe6faf123a64322e606ed3ec6836b6a9cbf11c982ab97bcb9bfc32ca5f90d9e3e0ff5801bc937d83604ad20217dfc910f1dbe1a1bbfca65fb07ce1042d72cae2bbc58375c33576b))))
(br 105
(br 185
(br 146
(pk 8 28 0x355cc666a4ef7b5ddaab4dc6b0c09358cfb4773cd1cd9a9829dc7c03373e6917695d376b837520baa75ebdc2208dcf626b025370fe502e44be7bfce0d35e86a197e6a3c8ade722542f8771b34d6cbc226b3d4a62f46ab35a6e0dd8bb5ae6129c6255eea916458572bfab0e31025fbce0daadae9b8126b1845fefc0d73f63e834af58ae6af78a99844660d8be02feae1184097bc9e43352a1e155341eab17dc29b88b0e5fbed1c2a9af78888e224f7bca4845bdc6939c5)
(br 121
(pk 8 29 0xfb37fbf31812c3a15ef7f5298b5f6ba669a52c50555f8445bb3bc41486fa70cd8c4e76c8a631f238af98fa35bc8bdfa1857acae0c9f47cbb6780a3178f749bf631b2a45bd45bdead185a197b87c9169e238a93045a1488d4690c9d9849bb1bcefb0ac3479d8be9376a708f81f727780e798e65dc2217709c8ef2b91df77635cd914f27d83b18f28829493bfdb045ddae9ef16824d0d184cf75ade4706def5970b49b0cb9a4e337b8126d8358b1862916190242e2b370ac52794e2befa0cb530432f7288a8d136338b1f03fe08b2bb7cc77acb9ae1b169b153531becb986db4c5a2a1e389f1)
(br 161
(pk 5 10 0x575d845c883d66f8b4412a85477aec6812349edf2baaddfb1d8be2758c78a6eed77)
(pk 9 27 0x5d3176d0a36d15c44bbd8220a1cd15bfc50ed873979ddcc598b3533c350939e23e0a86cd038d6d74bbf46f3e31645f4f2e9dba4f6148ef356d3df10acef05e6cd61483e1078b7daec591995ea20db4577d0570a0f8b5f6185ac22fb7216487c5f7360de2cd21df7ffe5b4630cdee1720b467b18b7acd48b1062e5759398073f2dbc358b223b5346cc92b6cb7ca220c34dffd8b758a7893726a08acca773911758828e67f82f4ad1b659586b1672678f8ed7b8643e35d66aa53db6439f9ca489a721cff8eec611eb410fef51496a158ff9bc40e79050feebab38b5ae8ee46c1991cbd9de0d351e2ce41cf0acb0b647ff1f398b849091f3b8ef2a0fef3977f168ce2e423ff1cb3dae7fe2cffc138ec90c3f81c6d70ad32679c96d63410df8b4f51b9f0548839eb693c55119341cfe2155c5ec2b9f0aac63319e2d024f57d62137fe656b6c8091e6b5d8b33cfa1aeb269f4af09566c8c46837e44c7d66b3512df2eab453f97e72fb61d36e1bb228cb359e773ff46fb7bc2a44678f94a77b78cf717d3462ac5bcedf56081d80af754bec2f1b25ecd949328242b546ebc7))))
(pk 9 26 0x79e3d4af0c3c1cf61cce63d48f27153fcb7845822c5a534d96fc3c7f65dc21fd581edf1f11ffa8673863f86e5f03fec7739545f42839ed75977f5185877dba574a62e188785c1cf61cce69b7dba4a7ef388101f8b0498b413fd76861eebeaf3c1b2737b79cbb3096fd364aca5b791cae048c7deed6baadc2154faed1fc90bedf10c33df99cc8dfbc7794eae2c3f6168c20d8785de1eb9a6c0c98cda9ba64cb75363bdf76f32f6aac15f0b4ff7c1af1aad4b0dda312bdbc47413ff4667a6c778f82e61f0c0234c7c38c20dbb5ef26e324e61fc903c5cd88fc3ef7824f7adedbf17c347e0cf9cc3ef83ea607e2c0e7b16c4ac511cff38fbaadc2195d8aa6dbe709f91c77c510c3ece65fbde85238cdc55c2b8cd895407b12ba6c5520f58621cf0c628161d0a348d95fed8c8ac391b16ae32fdfd42eb699725af8120e798b0217d04c91926ef26ba2d59f6c6457d8d3ec0592450b5e791c3768c8a35bef243b697e4317013af904c60e78f83f0b344d1a9b193151ca60d412943589be7e45c70518fd358e623ebbc58c4df1f42f103fc5bce5f8fbbf155dabaa74ddb3566feb93))
(br 146
(pk 8 23 0x329f61e198109f58688835f47b8cbff144c02c468cdc4f911bbed06a78d62262df657c836f74523807f6e152b0ec7711919e4f68ca96a5452ddb3e5db123d38a2849bef77d97e2f810b4091fdb653988184668f33b37cbf0ac551ee6a1a79ec68fe2f9a806bf7107a9ccf3ebe4542aa75cf27361d3cdf9da1f488f4a7c91dfe7d331fa9d64ce356a72798856838b2e7909c5a3df263dda1854fe71eb0f38ba714468f87906507161e716047f3b64e1448ec5bcb9044e6456027ed768577218f602fb039b)
(pk 9 26 0x3d574ba52655d15c70acff02078f88879ff01f9365ee03a73e468f5039ef73ea6be4effcf29a1db04d502f6c70fe063d6cd4ed711623658a9c55872fdf6e71ae79e44dedced85b9beddfef4d577efb1ade52720a6ac293b2235cdb85663e4efc7bb182f555bb54e68f5ddc47bd9302d3fa4e27c36233451131c614d6f53bd843d58b182d7eac397efb23773c9b0a79bb18a3bfc042b13cf8ffa7061efd8806c6336b91b3aca505b9f5d11f77955ff3eb1d9264567b8cd4e7970b7afd43dffafd871ecc498f2f7fb052cf133b81cf1308bd837bd0ff0a6b33e63349e33fbe66ff9d9ff36834ef76b80af91542e3be8dd61a62db5d0f80d665249e316d93c3eba0361d9e159f5f626cf867d39887c553eb460ff9e0f61cee1a0359bac8dfd8980736838b08e79b121cd4576b545bfdcc72187b3ccfdd9ee77b7cd9a91565539f7dbf207a688a1857edd6a90bfda7b65b31ed9445fe3db3dee196a31812319a0619e8e3326157c88c2b0ca9dd61326f66ed433524ff61933fd63bdff323fe6544f707d5bb8d43ed94d86e869e0f7ab27bbbcacc594249a2d13313e805ecab28bcbbacc5b61f137495c5f1))))))))
(br 151
(br 160
(br 119
(pk 7 21 0x1c5e417c328d4a84abb5f5b4738ebb2b72d87c5a4e0578b8d82367de5377fa5ea368231f16521e694e90bf8c9c77ce1e729df5c17f0e435de67abdf6030233dae236b15d76cb3bf585eeb3956b160365a4efb6b88cd6c44f310c92e2f4240679559f5d2571d6a565bec74e4f2effe6531558eb1c87d23b811467dc598b310f3fdac84b2a4ec779d377f84767c4778f99)
(pk 9 29 0xe277ad20862eb5366641db6f8be56c6c4ddb3fad2049884e93abc621b3ce5726e2b5abbbfcb9f77f31adb6413133149c85871d27659b24ee26b0bba664bbc59b0b2837da179dd0919bc65de6b1562cae57c37de180c6a3ea697b16db6bab45bbb9bed462cbc05ec9f8b5cad0d8827f3ced6350b9fa6ca99f0295b524362cef0abf2b43eae62e2f06d375a2f8c8b2b4a8c9b9bc2a3b69042af52ef4da667defbb4b9dae5f8ee7fdcf212fb7bc4f33395b9df1c73c43eab9e3998eb485c6bef37137c70489bdcf2ef571b9e7d8b1a4dc5f9795cb0b169b3e83679e1254b6885c5dcfca27a6ec718aef5598eeeb9e19dba6dfe65ab0973c7399860b86a546415b4cc5e5f86655a9012ab2b86eadaf0226be6c58363f808aa6df58ba1527c389a5fabcbcd7adcb1ae012a56a73e5a66ff2a57e8db8988d733c5a4ecb8302f97bac71860d97e1f6a0f93dc9ef0641ebc9c4316f482e66efc1f570e2862d1f5769612bbe6717ea1f5dcd9f09fc7a64fc246cab3fdd8f779c73b9c9c7f7cffc3eb3656e2c2a830547be2e3797389ebf6ba8b1a919698da18118b16a0dbe9cec395df69398bff1fc055f0a05d6d4f2e70b4d50ddfb2c662a8cbbed779d))
(br 165
(br 161
(pk 8 31 0x3d1de30baaa9dbfd1e4bcdc471f62dc5064156846f7d7aaceeb70d61ad8ef3ee06e12e75ba3dfef9b8bde71fb07eecefbe46d546c49b8475fe70aa333f0fcf7f39d3dc3f317986c47311d2c8df1f2e661003daccd732b8ecdcc556830d378747783a72bc0326d76513b9c8fb6de473ef1e5731deaa0fb6fce2b9cb51aaae17cd1eefcee463547e6e1987f376e710d882c4af77e1f2e62abe6ad4dcd6592aa11b13a7bcdf3aad38d79842c8a2f28d95dbd03fe6231e5ddc4b7f7e8fda084cd8f973efb6cc477a0d768f0dd7)
(pk 9 29 0x9b524b8fd368de0d9738c27b222dd06c711cd2deb443b22fa93bbf6bbdd7e24e54f19ba38065fb8adc46db20a0d5a30ef82e9b561f0e5675ac41a0debf56978733cceeab0fbb5af5e23806f2af6f99e5777ed7418adfb221fd519b560cf6c5aed94f371339bbf4ddf65cd8e0286be62f1fa6c3f172363cc5d6d5bfdced379bd5f9aa7dd5b54d32869dd7657f5c6ac5868fc8ce88e2384751eb3ef88ffbe2f846ab3a83179accb1e62c8eb349cee6ff1358f8df1f6a75a5c1f17c0cc5ed989b61f222ad1df6ad208b237eb799e7d184976d98b5de7424ae6b0187e6e650c2db1f08e3fae0f8198a6e317735ca4979a711fc5e4b98a4e8f41bd8af57c6f2bdd835a3f5aac5f25c616387cc43c6dd7b89add2c7355ec992b913b4072724e74db0fcdcc40f1798bad1cc5aedfefa67b9a7))
(br 175
(br 123
(pk 5 16 0x5b50a3faaa5e33758a43293aac461cde31509c5fe5)
(br 95
(pk 8 27 0x9e866b2fadcb9a6cf6ed54d547b3f5d89e34aa35f87a495a9f870bd5e7ba72ac275de57c180557ee0d8aae3fdb54d576ab4cc234d8ffdf81b322f956e56ef9b7c39a6cb77ea7b1fcd6fb570be357bff72e6ed3d8694962430fedcc4f304f8f1a470cbc6d59b97794e1e27239a721cd90f168337e09c5e2ab2d292470b5694c95b5506c5f35bedbe5baba9c2a33d56d5f98906673417c356a9de35796f874db16831bc84cdcad6b0c2661fd5f9c2a9b53936abe571f)
(pk 9 27 0x16e4ccc54614da0fabe76fea4e379db56768e5dfe19ac3065cc2abf3cc1f428ff34b7bb26d9b84e19ef8b3a506b7579fabf552c5aedf67b5707c2fdebfd95865e379ebb09c15d79092c95ffac5a795233ca76cc8990f938cc434fa827ee7096fa8b52b54678b17a364cfba18feb6e713c2ed54c89e0ec85574dcedbb717bbd83ea2e32e5735b7fbf0f70b3646caee26b1fdbe93a38579393c9ba5b485e1a991d63f06ed26c3618615720c7313e9cd52ed3c35c42e93bd8b42aabc2eefd546525694c93c55b58dfdbbd370d5d9ddc44195c5e614ddc4ee1b3b1ad89328e154dc35c50ed6957836d546cce6ed239acb2167dc32e7b024c0fabbf6201b48c2c39faf494a9ea2d71956d6470fd40439dce343b35973717b8bc8e16f4ab9c4c6ec179b5dee42f4256ff30ab7ba70d1caef715a5f379d5532899f8de9923)))
(pk 8 34 0x5799e3fba5ef17cb9bbf5bcf5a7656f83dd633178a752cd139b7c45ee0c11c58cfb4d6fb49c2be2e189f763b88d998b1a0df706939a9c610cb7e6e19a193c4454190d26f707ed8f62a8440acddaf719a6e6b1fc23272be26a9178f7f6df6df103ef20ff48a4ef95d1c2c9f5350602e2abd1ad286fc5a1feed270f9dc2fa7623c856ff559ee3cea4f727c4399ef8e7116952171e65e54ed4d75864d5b61af65485cafab22f09ab85ed46a35d62bbcc2a3e3167c19da5250d96a9454a58342e2c578f8bdd6938f6174f2bfb5f662aca6f4f9f1befaf75985641f69dc3f9ec35c409eeefcae513bb88c279fb18c9c2bf7f4e20b6fc4162e277797559442ff4b1c417961c220717322fc5f8baad5e020f97eed26bb20d1dee86fb9b))))
(br 159
(br 160
(br 119
(pk 8 25 0x2387e72eda9e78f310cbc2493a0973d5cf39dcfe1372b76b36ba3e8b03edade9e7ff00c28ae49f8a8b3ba145a177274b9faa6a12852b89772deb1daf8fed7795284b4e78bce6267e3fa4bb2e362e93c8d64e1cbcf8ea2cef1ede80504af1b05ee4063f38f9d4bb99761fd73fce413128856e92ba94465208ddc5ef73eacd4a178792e410d446858807a463bd1eee4ef1e1d8495c138e4bf88f309ffe640bc28d232ec39e4c156622155f8bd5a571e7ce1542434c28e92a8de38fd44e8dac39d205c8df0217cd21e07c790ae334bb0bb117e211730535569bfae3e790b86e0db7deedbf61c06143494bd478b2b4bce991d46c79c08f9895cfe0104e4791578adb42af746dfef22f770be8d9fab894af21fabc988bc05dd0a838b)
(br 105
(pk 8 33 0x569f4036e0c83c57c55d431b977a73b6c1b0aa6d6b51c38eb9e3bc7c7716e05af11e73a293ca68cf5c773c8d0a9f36af70b8ef55e92d1f52ef6b9e4356d67d04cf865c0b5c2b119de14e29c62ec09fc2a16f49f3571e643b73c8ef3e6ad6b3679cee9b4d153cff8776a1741aacfaba3fadc77411a5361fa50c7777f904fa23867ff10d418efae9aba585882f0fe7dca194bdde30255a17014bf5bc779447f5486a69c36d387a4e9a51377737a0c56b5528c9272f516b717e5cd0de368dee3bd6f233fd5c19ab3e8d66c6202e41a19d79900486d75697eb8cd2abd0d2b8f9042b710a37179549eea5450f296e98e5420d680bb89c6cad52c3904049583d76140f67c5404a2e456c346d56bb778b)
(br 175
(pk 8 23 0x1efb48b9973abc65e4eb717d1e0b9ea93b3ef7b7c9c6862f9278769ce1bee662f0e0bfd2ae219f55b5aedf7bc5f0dcaec3adb9d2d3887d78556f71971de8f2eb952927b6a6dae43b771dede6415eaeddd36ff4295cf3c7869c9fc3f859031b212b697e32e8ac3ad2b770be6e277e20495f74a7398ab42eff0bcfc83725ce1a711f8dea50ba3d06ba1ae0a3ea3e0be1c17b68cbc9c705f995e141f9b169b9a36a53bbce6a355d4da3dce35b457296b9dd76a5f7adce465c5cec403be168aabbc1f02b4ccdd56fea23774289c776de932bba547bfc99e20fb8e7c3f1a7bb8b90d6da85c5a6c86ae69)
(pk 9 30 0xe64e55f9c6b9a63671571fc5ff49b98aed7163cb0ed7d561f5d5d9c81386aff1634a0e14569b6d57e83f3c2eaffa66c9b62d4a84ff989373cc349b91b16729917e1ba17a432f392a0d8a1f9b8e254de623488937232a53215f3a181b469ba1f97359c36937455b984f3d7a0da811308378f6b86b16832a39738a121866e398ba6126f0c3eb30d4ca0d612be214aff9745cc0bafc0b1506156255c30bd0d06612bf5c9bccdcb854312b092be9ba0c39ab22cb7edf78cb97d74ce56212054dc1ed7fea2124ddae9b0197a0d74a95f2ec52e5ffab91623cc257a6e4de2aeb736a74b91ac2449fcffe0d27e351f599ccd85f749f51c6ec7d7162bebb06187fa88b746f19a1aef0aae8b966598bd1e0f868326f7413814ba8a46e5c6ae2774ddfe8f0bbde647726e67af8e3880a1a462a1517078bd458affb8cc15c58be5745ab6bd68ba052e9841ef3cb9a0dbe4dc361861cac1bfb85284a3ffc9bd7037de3088d684461450457e5cd73d6d1a48a613d5afef2ba4e41b106c379e11df079be23ad6b9681))))
(br 175
(br 105
(pk 8 19 0xd66e076bf1ad39371f2be0cd59e78b3daed6e1a1bda8fcb7adfdc5f0cf78270b8be87370d79eab17837df84f1c38a262f17d523304fe7bdd4efeb36957a3bc3b0daf0fdaf1f17aa56f1f833fd46a342753cd15ac583fffc33cc7de33c69afeaf717afe6c09bcd5f0c1f9b85f9a1a2f725f8cd5464c3e3f88da320ebd567eb16ab170bc4d7322b520c4e17e4d377f8fead3579e13aae18f609f1655d29dd3683725d9ab16d18058a3f8fc6953fdacec4e463bbff4679f3e119de83516a97bc832a3baa4684cee834367f84c757c2acd945978f30bd5aef5c55b915431fc5e62d5dae6ad18e44efd14bcef9dd)
(br 109
(pk 6 21 0x2e90edcb75fa38dfed56f1ecb7e2da37cd6eaf0275e84635bb347b2a1fc5e7e72f9c30ca651c6ad51602aa4a9236f42f37a0c2e2639ba351fc4c2f356f0fc7e6ed7)
(pk 9 35 0xae0aa151b4b7f497612e716291de4dc7b3e4dbfd6941988d2b695deebbc9b2baa452939542bc24ddd85f04e373104e7f2bba4552aea4a9f72e8cbd834a4e8495cf6b4dd8a1ec873b1fdc95dfe348a42b312dffa2d01f8fc717d52ab1deff1553b84528d98917f4f607dcaa5562b77373dce93de2f88c59e7742799fd012ef6df86f84b9c64adbedcc77952f33f66eab1ea553f48b84c4f6ff4caec32a762dc4bc022ec8f269385d5657ca51f6e74e15a6c2b522f1de0b8cb92efdcf37ebfc79f104f3223e9d32e2e17fbf452bb37d1be61fd0dfa571642d2693153f04e2f5785f5cc5bf57616bfdaea51a7ce0d27b036e0d285347d38b772ea3d4ee17118e8df33b85de34bfe9c5dfc4f7774d5b4f637bce3fc5bf4afd74c9181f8a0f97abde31deff54be7550f686f98c2939526ebc56d78c83ee95cc47c308b2f2b488c7c597e9b0c8ef2324e2f43579bce0b525d8a3cc3f6e1bcaa34714a9559504e2b0d34552ad0ebc9bdd3e69b9bce162cf5390c9787ff7773c62a86fd4e71117cbf2ab14f62f2be849f893a2808cd734d4182760aaf569f32f1eedc443bc7cdf1903e693c62aaa9f9dc8f8b5)))
(br 180
(br 105
(pk 8 21 0x1ec57b15b4aa3f09c7f162f70a1576a2c5bc7d75c809dab84b9b0e552e9356bdd4e2f30ed862879148b8b2bbf43ed72a39a9032992a9c8328b8b151a70535c4ff50dfe4b8c7b79f47eff0c9548604af3631078be7bcdd14868a26347fdb6bc7254138aa1d16437eac21737aa19ef0f0736213aa4bff39afc2bb90ddce638ba94629ba15145f0c9f4e55a557bd5e13432a0fafc5fab832bb709ca36022a62373e2d22f865f8aa1acf813bdf146c3e21daffde2e70a15af294eec45fcc85f9b5db72e9f47e2f1c950987b51806dc025f316346a1bbf17fe0d4b855157729d74355a26c42a5ff12b91)
(pk 8 26 0x43ad713ceee550da57cc4330dd0cc45cc8a547b1a861397cf7f9e04f76bbc77ad0ac879ea5746c7f47c30f8abcf54bde5f80d5bbe04524af9743cb9b88fc5e832b90539c6f5b488519dcf68a8f4286a97fc7bdb5790c02d1ef99e6f9be444e55d480c235ec39e35fd39fe5522acb904895daa0422663dc31150deffc340259006518ac43e3458b9fc6ec3fbfe3c8fc39fe5542a94b37710aae4c3df1de8171fc82d553b7ceedea4ec3c6d528aa0d26184eaf2b86ad22cc6cc79b031c6e4f5f43b705437921964822f859e2185c16828d7de6e34bd11bf3cfe3cda4ae2e7b88b2f6ff0acee04c779e5785389fd5e50aa7705c3e2c3f87b3f8109da4557052ec44612e32a84ebc2e67f82c6d8b9))
(pk 8 23 0x1df85c4aaabff44c825fa4e208ab0a3d24f3d39ba4f3c771b0cd73305c4fde1e92c45fb6c2a463f8d46aa4b7e57c822645ee4d06afd15a31c6695452ade6d785bfafd72dc4d88c618f823c69c862be1ad43c9b009454a5726808ace3277924e9b86db047167f07c54cb91e1595def638b4a77b00457140f10f9e190d3f55790c9a148a19ea0485c2d1fcdb2fa37342a57cd55a361a3f8be0f4dc2b020be1c031422019518bc4c351b43452bafc08931f54a28be939545749fdf73c2a05478b1fb9e5cfd85ee77330fe178ff4e46c09f446176f9d22b13382e2d88fd4c5042253ba716772df97e26910bffda81b0f17fb08be16bdd370e45d7c310628cc1562ccbb13cf2fc5f61c67ef19ccaa610874f270b9fab6cae32e415bd37134d61c325f8086ccb9))))
(br 153
(br 123
(pk 7 19 0x3490d4ed5cb57a94f293bb5375d1e36a9d65ba01411bda9442e4dc048cd5b78d5961bb82e471a58b1df3626d967e52566b7bfcc5daa76b2ccf9e5bb1dc3a8e833ccd686ab4dd68bbca15b2b166d67d55b3ef3c9cf1fbd092aebc9bb12129b17a0ede65559af5ab5b6198f0e8d0693)
(pk 9 32 0x344dc3713b9d61c46d518b3bbb48c79c33cc5014c5936359d7c55c5f014eec70ba6ef709f2c13bc9ef8759d59ee049b8325c7ce3c6bd3a01f9cd9493b8d24b9e577749b3badc045f327dbe9c29b3d5da0f478691de2771570f2d26e9cc7b6f8beb2e0da3dcea6e349e71cf7ae719cf0e79ea4c77d26c546bf2197a0cf70c2ae2bd49ec5f3c8554307bec340889f4c406dbd51e52e05234f6c5aace86f1fe557a6c44320d5725cf20fba00b39b54fa65df712fdb60325c690db50eb5b9d7680c82164d24bbbf3c96edf3c80fde621d8a4737c361d0d775bd5e0fcb263b8efdf9df9dee4cf3dd1b1d86791fc370b90c121d477f579f95ef114da2f877b4b2d6fc3a2704795399957e6209c0c355cbc30fc4e02897118bf9635f198bd57b98abc1af7f94445f49ce8448eae6918b1657117bbcef98a4c7af78c077426716e93a4117cf24ba766267b6c1b01ae611976e5f43bf8c67ceb99b8bf1a4973c9f4643962ccfa64e2f6c5a366923c3024c4b9ae80a1e6a809a8367d33cfbca7db6d7792e0f3ce1c868f3a5b0adedb1eeacc47be2ff4180dc8cbc48c0f6dfcc6be76ba715eedca77e5f9dad))
(br 161
(br 165
(pk 9 29 0x5d0d5d91c9b0379c7495cd74b89ec9bb73b937dfa64df3322fccf3c06dfc7079b71851552db3daac8f35083e6f43cb5e3aedfee28f3b937be4da091c9b33dc5fe8fc5cd77e7b4cbe6f32def3fb83df6eb05133f395c79ede6ce2693b96ff31649ba1108d3de26c7d5d368fa8e83fee4dd6e8f1a75adcfd9b2f0ebb85fefb1c1f9b41fc6187728fbc75095da36b0e2f7d9e4579b1e77d8f34849bf351d74fc776c2f3b6d56f99b606d8869358f6e45e322dda0bd5f769518eb5eef9b7dff58f3062676177e8e37dce2c8499ebb4dce4ee6ff58fa6873d67762de72ec7d363c1fbb4e7b8bc3e3bf690bec6459551a4821b418aa5ccbf4dadc36bc3ce42a24ba36aec0ee2d1e2beb2de6d74fce9260a55ae64dbc9c9be9bf710d7befc66d9754e74a94029fbc6ff9b256b8c9be111cf52931eecc58d1f06b1c5ebb3bc8684df57bb8435e1b08e7715c692926dac11f8d09b8d5ecf90bdbb1f0d2e73a74b1d7)
(br 109
(pk 6 25 0x7ebbfce988dfb6def22e1f16bb067dc77bb534e53747b733dee869431be64f7157da6bd936a6ea80483fb6039b5a355edc5ac1d3f386dfe61deb)
(br 105
(pk 8 39 0x199acf523b3faeab30519939836f98fa95c7e31c59e6bb3b9733d936445e157ac547783f5f0cb4abdc8ef377b855f786413db9afda0d245f617025b69badcbf15156b58706b8ff1c3995f0b95dc223516ed7e9c91d527f8ccda65f33daedac5722777153cd09ccae7e1f8dc02d19ad0a225717aa6685bbccaf9ff495fda069a7358faaaab7697e62049d65eaf7ba6d1454555bc307c62ab439dab41faf3d4048e3d43e69346ae0adaca52b9ad0bc2bbd73a0098a15d28bd23b16747b68c898b0dbce297cdfa399a3f6bdd035f5ec24757ae8ef86fd2b8cc3e431392b3ecaa7bc5115b8649b4a847b42e53fbd870f)
(pk 8 27 0x18889ad34a4d3acc42d3ba55ddf8fbdf17a299e2e7af317ee4cf5bde138b49ee9c8869771df0c579b2670e11712a8832a99aefeab80a38caf8f9e6470ccd22bf7eff35ee2dd626e13a2a18f8a9e6ba7e07fa6aa7b4c8043eaf167b41f62d32748bd490bb7c198055ea8d6ef08ee3294b204f37371de1519bddd11caea7119ae433639c98b3ec594975add4f76057554fd8ea55d85a479b1f3d88f2fba52532efd9cc53e2da376bfc5e14914fd4a3e39bb07c7f37471bad07ee1d6af45cfab99cddfa64f66233e22df690bcfc7780216b58fc5919756aaa170285e613dfcf78c34d78aeb8282da45465c677469555ef1de9ab71f76bfd8b78dd62a6ddd65ceb4aaac5a185fae7e2299f387d4b8e65dc6bf99d))))
(br 123
(pk 9 28 0xee3b91b7d1e0fba4bcf5986132c8d8b16f07c69caf9aececd8df659b905a90dd3c7f657f583ab49a2047d9647358821d5a5ff0c9b8b9ac1b429a5f35dd381f3a4dda81491e568cd74eff26fc2fb7585d5f16d2c8fef3cd6b30ca6ecb8af011d7a85df608c5d6f425ccdfb35975f8ee57e3be61a69c2b1986e7477fb2368ef5212df9040fedf955e0b46979e5ce4777863d477bed5ebf2bc363b87c5cc7b3597939a2424735aecb98d2e14dacca71d198d23559a9ddc86ebad65c0a0f1a11f2be8497385dd68f4de18697bc97346d29380a1934669ad76f9d3becde62c849b07e6af7856f52fd4e42d18deb39bdda909bbd44649c0aeb597653473ef9d3aa53617212a1a5f40fbadf3a70463e65a94d3941f6fda4470fc9c68d3e8d667fa12b35a5a37cc779bca79b80a7d29d8b2a53ddb8536a20090b28ec34d548d12759adec5bb8eea2b4b3e2a429b4d83)
(br 119
(pk 9 28 0x20ae9ef2c0dc9c0664bf154ddd61f0d2cf7ccaf173d587def097017d8bad2eb348693cb5868526ecb4711d0d9ccf983edf799a1f80d06ba172deee76be19292e43eb4b591b0866b1b42a5e9a5874d0b2efd07163fbfcdfd7c8dcddd2436b173191614cc812add26786cb49696780836cb14b398f3273fcfc6b031451ed1b287ce499030a6ed2fa21cba5dce9dabc8e857167f1637bacbf4dd762a39ba2da69578abad3b5da6e85770243e74791c41e1bacba153b862f88abc1b93b2ccb3b865fa4721957978b758ee9afd23cdc7c3b94434d1f3fe4efa1d7b05eda9ce417fb2c325dfac3809c14064e389e6d2773ea7b4290cbe2d2d1862fa1432f7fd8288b8366ad18be7b428ff0c88c202b5f0a4f6c587dfa0da950a9b4f33aaf3483e5f824ca68b906c320491d343ef3b586aeb653986f9dd996ea1)
(br 111
(pk 8 28 0x352a0fbb742d429ab0d2667b0d22aca8f2ef2e63f92e9b8d4ec688bb58938f927ab1fd09276d253b655b95f6f837a1088fbc8b9a9040df738cf2cab1ae5b3983573a2c322d4996e9bef9bd4cbd51a2fb3c85cb87a11143daacb82e1b2de6caf9a4b70bb39a686a6b1a660aa66b9c6fa99c7a76df13719e8aafe70c5a5e5ea06f555204b722b2d0936bb5b8c27b171b89e38538ec2770d5b91d9cfe6d465a84de9a7cde335a6c558bba6aa4e6fae9518aa6e7330ce66a6fc33dbcff9adecb49c6957c8a424db70d91455347ce82a745bfe22ae68f92e7907dacfa5cedf6a9356f3665e894983)
(pk 9 30 0x2ea102e1fc09334eee90866268ffe85d33063bfccbb6e745f2ea0806cb8428fbe674ba2e51238be7b01afc3fa6d5e5cc2f270d57e217cc5f1726f2719e58199a485b72ddf272ad0a69da932cbba2fa05ceba5270abcef9a25d5b9d17c44f60349c8e7d6f8a8d23202e7596dec18dc0b7151fcc3e9ce84b562eeb84c14a2722de6bd1f5a59446ebe6855bcd96eefdedfe0f8a57499cdbbf0d3d950c9d759f4973cea83b96014b9f5271a484377f8cc36264ebe65ce7a812170dc8e0e8d2c5aedef0fdd9b0eb917cb4ef99e4b8cc2fbc83744d14149e28bfc590ba51e7b6f9dd3b2d3f30d2fc15db956541b1af44cf0f9e46774a24ba4e02b6b3a2a678364b905a285ebfc3749cf2338a07d7efaeb0f9f7eb70fabd3b3a9399cccf25c66793e9072c37fbf0fdd10cd8a973a12724b99e333c836eb42f5fe7d688132fcf86fb)))))))))))),
(br 102
(br 180
(br 145
(br 146
(br 94
(br 106
(pk 9 26 0xf21123b2cc479d135f7d73da74e2a7ce1617a565388c16eb69b7c5f5635c8da8cf8a558378ad5439af70bd4f1e0bb0ece0e5c463c623f38a86495aad73e9ca78f45351e4cc2ded1a1eba3fce2da92af8f3129cef7ba268105faf89e046e7ece7e106fc8c2354f9d4e01fb29e94a647658ce21a75d7b93e2489de8cf777b2d4151237e7d4debce23dcf28bee3c017cfa6152a75fac436f9d0db22c6f76e730e3014ce325aab7ba9517a896a5162f356ba185313c25540405a531b15fa2c6fc96b13ce16a98c4cc891501d7c232bffa35ad3ef7cf3d38074ca70f9aa38abfb0fa890ccedf69a68cdd6377bbbc5556ba791182e234b5bd7be8e3c6d32cd4869da6ce8aad19e5889e46602b7d6745b461a2f5594e543e558df34b34f1af8ef3858c7b325c66d7212b7ae1bdc433ad2bc79ce5399c3ad535143e330cc9ec5a20eb55593ff49b120b56457c6918a2f1d8725646d44c50dce62ca269486670d19e9daef78f0cb4d1bda3d757d4a8f01268ae6469cef7bb7198e8f088069c23a2332335ccf6894c17fa6e639707ca47e9fc2d25d3445877094d2b08ccef76bb554ec6da1d0fbc6678cfd7a6b95eb7c169ab30d56419e9f5d150d3556cac3ea2d37be5)
(br 61
(pk 8 26 0x5dbb4fa970b467b2eebabe2306bc6d7f0e3598b9a73d595e32678baaffb9fa1abf456dbac35d5ff7b7d4321afb4e77b95c548dca2eeb6dee332fda6ce678b9c5420671e1cb95ee864a2e13daecbcb69eca8f38ddaefb75b85ef55b6c27d53df28540c57eb4a9e277e311971f2f5c7dfbd09962b2bee79e4f391bb9742a7997af45b5732f44339ddf5689edf09f4c6727912b5a227ef8b70dee2abecf27deb9e3138114f6cdf1d09d597e9088a182b6747a7)
(br 101
(pk 7 23 0x3da12b91c15dec8ef3dd11312e95653aacb6c3bbf9692d3dab9bd95a190a6c8622c53aaae5d563cecc2922ef38c896fbd3c2feebe83715f4f5d9455adb9a0dfd3b526cf3e39a945761a160aa1b469a7d4f6f8375f9fd26b595b68a51331ecc51ea96f94ecb6e86ab27d1986e63859692150182d9e058afa1e1149eb)
(pk 9 38 0xb6ce7d96cbf4b0fa2416927b52bc70d546293bea5bf0dd52df17e0669b3a73d5e798134eeb12f461e4d549ca0f8af4e3235188168d766712d6d56899a7593c2c7d0152aa4ceeb6563e85a2437651a5da3fdcf187d35c2d36b89cfae96d19f50cce3d8d2a6eca3dced74d59864f529bdc2b7dbada32152bced1256116e1119441b14da21589cb8892b68cfa8f79ca2cac1b7441432ce5d63bec2cc721bb2eb2d1f19d9ee25b4d72efd17d8eb2d2c2bc30133817f613abc32536aafaaceb7db4deed7a7d4794910dd8682f2994d86e833c7546af795da2f74347ada0fe45ee8613bded952b33871bceab21b5d772d95ee57ebd32b5ebdfec11a9658a8d74750c321104a132dddfaa34f444e1888a165aeb550c5509c2277de54b5673e9cde658a0dc6716eb4cb5446b1cadd112fce8633b53861b47d035586fde7777ae5d158e3778ded152dd037bae467176362296030d0595d0f6c79ee8634ad375aad0dd81cbdd7dbced768b6d1b70baf7c86d21138a49bd4f4316ecd76a913ce8c74f68f9c4f138de5484fae2dfbd395))))
(br 104
(pk 9 28 0xeb55bf596b7bde3a84160293cbaf31bd6613cea55a95f568bc2c84f33d1347f4a6278cf21672bee80b112d0e29be8e45fb6586613d4962477e8664fcb0b0f0960bbafa1d405e37d87a6819d6457b5bc5eba294a988dde028dab5145e28de5def758144b05e7d5225a88d31c2de3d1615f1b2c75be65a780cc72f16d2c6aaf85256ee90c9fe5cfd7d0bd098e51d38f6689abcec72baef710aa51b03facf6ab19c843972c26f1aa790c09bf592a40a171a93cbf0b18e165e278cc96584873a058d0d1f1e7dd6a9145ed95acfdc0785dbcb30a39f1bc5feeb792de7a7e20b654fd0f1d4d34d3c9dcbd011ab3ce17dc72e965aef79b0d4a868cdf95292b7ab2a2f1c43525294633fcb896e2f2f1b19e6aafbddd6305147dc9667acdd67aaa44aca8a335378f65eab05e50f637e38365153bed9f19f0f09d6f452a455dd7aac8557746279e65e4e780acf35ee563a5d5599eb6015f4a7f77589e35ae63e58f)
(br 184
(pk 8 28 0x152442db2a9dee2aa3b4422bc95d9c8827efc2ba1239d15e3c3b9c8acb8b94d0c7f07b555a9e0b2775e360b9984f346fe5714f5cf31b6fb55b62c8b5cf773bfd1f343af77fa7ad3d51b1fcb61a4dba1153c347b882dd7d5eed71135a55165c88f94eea79fdce6bd4d05ed84436f7973c4e279d29bae761994faf514a6538acdb5719e361986858ce4395d5e1f19b7c169a8b7f04fef1359d5adf15d72fe1a3fa6b8856e12b88d5670c6d5ad5354854d8705ce83d3c43d62db5d14ea0b6fae8aa9c5e8fd1d7cab714311aaaee70b83c061a8a35f1c34f27bf125643b39ae3bd61f3885885c5ef01999bdba2da9d16e784314afa24ffd)
(br 204
(br 44
(pk 8 33 0x46cc71f05b2bace5320f946b485469e74b8cfc48def8cefbbf9afab913cf178dd5a8769ce5ccf6fb5a4349761c6ef6f95cabad7e115fd5a667ab5427197e2e0f0adef46cdb1a4f2bad2f78679d7f2f81bc6caec3c508db3b1d5a2f5fd39c892edf45536b8232896161c550d34598d9cafe8e29aeb5d14eaa77d89c059125aad4e72df6b96c553692ca86f72b88719d5c51428d1c089e09e1b297eeb5685cab2f7ba9d15dc2fd6d44b6d5adf9a7516816457711b89edd64ffd01753c72ebb8a735fa3beb9e70faa5af4bf6b8b246fdd946ef392bd3807d58f91b770d67d362b05bc146f9d7e752c6d6d4e717cf62bddbf05f57714c569736fdae2ca2a1a6becf65725cb61a9ded8f7a77dbce5cdd68aa92fc962f05a6f1cb)
(pk 9 29 0xd7c74492c9e65aea9ccefd7b1bbc091ecde1af16539539495975d0d012277380c275d0d16458dde06d45e8b254cb2f08e7c8d9ac6c541b6d9157a73b0e2ab550dfa18f4f1b4bd7e86e59c52e0d0b0109daff632dec67fb7e84e4f558bc5467d10f90aeb5ccc6511154519fdbb9968a32def88efaf93bdf55a7ce1dcf1b7eebd3ba38549ef8a583c4b078cc47a27b8cc6897ce6211f017e84e771518e875c428e6385f5a1b44ec8bc59daeb49e7a79ea02115d6f8082e9ed75592d871bbcaf4ee45d129987470893d2e16dfc2b054c51123e231f8b29b6ea9623f9e3ed2dc9c6ac0402676f94c325fa78abc75b4483ee5a588b449e061bc967556b55fa534521812db7a3e10aac7d125b6fb460333f9c6707bd836de0dd717809f5c4596d5dccb164ea65d48ea576aabdb7e222ca37157f08b3953b654e8a24a6470b28c28c2f86d6fb555a3bc4b2afe0f8f637bcf25d5686d853c08f3c6cafb6bab6b0e3ce8512cb4a17f4a5463e897f7b0ac976f80adcd))
(br 84
(br 224
(pk 8 22 0x551fe9d6ce758de0fc714c74176f1758faf63daa29be8a7f612ddcf969736fc078712cfdba5914ea6e47d98faf43753a191db32eb21d2989c3a729e11029a09c46e79ffeed721236c311a7773a680ddf9ae660bd050add7bc9e21a7ab2670f2aafd02065abaf42cf76bf584140533d0c968deeb3b9df6dea76b0866ea341fcee71701d7aeb598cff64eeb2e588fd05c976719b109c0fcb3577c8700a78049e44ebb30993fb109ee7f1)
(br 152
(pk 3 6 0x35f46d05bef0f8e53)
(br 234
(pk 8 23 0x43634e2561e3a8f05cb233178c72c6f29c05be7aeb9ee5fc8950871ec444685513a29ae1b3431cb0b02ca763fa4783c6f09c66f7353975b7c557f454d05d585de67f79a8a8c69c1e13dd155078cc064202c52c21d6ccb0f18ce71fd876f8475f01451c9d09dfa25a43946a06339997669961632e9f5ccb4ed2f1c2a359ade79f2d146a1619e180aa9151aad1404321e9a1bd2cb313f1)
(pk 9 29 0x1a92ceef1088e7bbbfddc82ff4de662279977a4c333879eeb61bdeb4e2119758cf273d09509ee77a1aa789c4f9a4c81da9d34559427658bcfa06777998a71183ca6f381c67d0ca785fee27ef53239330aaddd2e94e9e0f018f3bf215d278cca7fa299fee5746845a6d534d897eab1643e928f0b86e74e744b54c53c96c3aaacb14bce02fd4b8434e13cde0f6a357d006170d78c55379989e63df9976f32fdcb7b2f2f131daa62670d7e8eb6a584a485dbfc41e163ee9cd55a4b0bbcebf99c27278ded34d7fbad74375cac93cb665e51980c62d4aafe84e3127bf417031529eb4b25f94fbe1a2db4c35eec6fe89146fd4797e5761cbfba8eaaadf09c66ce158a2daae689e32c3d89c8e89fbe315bba010eabd3435889f7f156feb90c2e025fa2bf5feca5d72df4d0b0974ecb6c5b7e9a336bedf5551e025fbed872ba2a589761ce4b77aab7fa0a21b12797ec389f96310b016be79ff4bab6153a1c9565aaa138cc041735ae25e51d53b27773c39c877f61c9e13b7cb9e044fd7e9f1c06f7507b16714e1f96af00d64cbb332c4e011d8a1bd2c2aa78ceb30ccd087a69b66337d9d475d60b0087ef997978f05))))
(br 88
(pk 0 0 0x0)
(br 74
(br 224
(pk 9 29 0x9da6aa443b45697757b6fde78be0370d88cc9dc489edbfd56be5395273d6cea68afc99c380db447f62438ccfa9dfe862469589a4f117707b6fc5f3ab8f088d8b90d9765c428e7ab7d52430b8243a824872233012b61be2474258bd7866424f2a46c594ced846f82a8b6e64adfa9915c71645a6dfebf2bdfa3a47c388d9507b891b2c9ddffc25a5b7ec39d45f3f8b675d52986aced76facb97eaf6abcb92b548682c068935c9ef7777f98e960f5d02d75c8eeb621b92bdcfaf4ff05819f777e6db54dacc876702dc5f45454fe8aa7543b68bfc55becbd705918da6652b03d2c3f999c70e2b31b1ce58cf87ec7b82ecb83cd5beaf21cbf6a91c271199198ce3977726788b8d8a566aebe3398cec6383d0bcbaa566962172ff15197c76c67199c52daad715257873295f7f91bd70592b3aa99df818091d7bb5c7c09e3657daa034bd238aff1e1eb)
(br 244
(pk 8 27 0x712594e758ac2c767154fbf787c3a965f8be25e59c3a6db2368ebf9fb5e7bc4e84c723615c7172391bbf87f2c8b1d2c2ba44c7d532f7cbfcd3ec2cd1c385fb38eb2cb6db09cbffd87f6233fe9985deee9d8ee67121ab2d3cc6f673f4c7dc37a9c674b2aab05508eeb63b74cb1f0a855f6cecb19e25b617df85b9c67c77731e1abc96c382cf56fb84bf10ddf2c270ee866b4c2a75fe89d7)
(br 186
(pk 4 10 0x38b4ce3323acb68a36df2397f72db)
(br 118
(pk 6 17 0x29c7a4bddfaced109c2f9d6fb2c7b9ab2bf50c33f57f31333fbceeb19bb9d65c097eab514275fc7c4233e9d5a6f87a79523a163393ede3df2d87709c98bbf4505d989e3ac3cd)
(br 152
(pk 1 0 0x5b)
(br 106
(pk 8 28 0xf7cb46c5908b773afe13b4cc4e92171bc09d721cd12a08f5c0a213bf2a77ed76a33265fae1f7671abfe69aef73ddfe84f7196fa687d5a5b57c524a717c57d08b8cd34d6a46d25dfe1c67157ec526887526ac379a86637fdaad5243d70b0273a3799d5253aa75c3485a37fa789be5d8718b4eddeab1647f4ec75e1890eb8dabe6a70d58cf877bbf79cc231d15f2dfb872e9cf2182535660b6b83976ad19cdd)
(pk 8 28 0x3cf2cc6db992b4bd7bb5dbe330b29e51705555fad143b0a38eab05d2cb7e6a25d555a7da36c723aab4e0f05caad10a80d6c66c44ed611a491b006b3a74ec85d65b2cd5f00c86de378fa8557e68ab21396f29952dc70faf39dfc1183b1ab3b7dd663be9f6969a29274b7eb82cb73233b2c2719a2aaa5f9085c7f891c9ee1e0b5994e54b62d9dba549d6748dad97e2a89555fa3433c4ad0d392c8dfb8575dbe3318819691a484e46e760b03ee9ddf45868b2ea196d71d58e3ab29a13bcf75a65a31b2d3fa4f4bd1d15ea1d92b164c7b9e891f5dbf084ced72ef05aa8cb6cfb6fd669a2cadf1b5686f0879e871cbf56ab21a08dfe9cb6fd1d1ddf8f3b2ff1256bf423dfc5d2bd7c9aab31e2ab54e8d8eb6fda6cb0abfa3a85bec59c39741f5fe9c0f5d2bec38ea10eadbac17e7)))))))
(pk 8 28 0x14e3390d9fc28e7b3e385dfef1b2b35dff94674ad4eab4eddcff7d3f4e123c419352beab256a73ea7879b3b8b2d1a38665c58ef768d56f18cf94c7a74b19d6ce2020bbb8f8f50aee9c210570a10123bfc3c3ebadeef2eca7bb5ccf53d16e2028dfe386495996b5ffc36de5bc6baf4cae12192c7d5c252545dcf6f97fc453f1f2e773ade590fed7a958c6696f1a0fb8435beab1596c63b458b2c872381265a92196f879ee33e56fb5facf70fdd14f6ef3ad45878ea25ee5178ee11fc37ebba825f2b1c2b6fbbfa73519865d646dd737c3cb6338d25fd8a4b5ffc8ca2c420f964567986a82896b878bf4c79d82b4ac2d0e5db6532d9df7321ae9d4cf6fb8bb9d52897bbed6f2d99d3434f30cb2baca6a0a77b31c48f7a03d9535b987f1c597facd3b9b))))))))
(br 121
(br 139
(pk 8 22 0x1c996eef21c99ea694f35d0eaf2044d9ef8f74a9e1008d19ee4b9d0d1b5323525fd9481bf6022958747858c4a04abcae3375ab2ff33b2d65a6d34031f6e318bb543721c6fa965a12f49f7b652d655e5659c66df4d3cec597c45d6abf48774d492b65c29fabafb23b7c370de0d8135bb2e835ee6a3ba2f3ecc71c57b70dfe75bd8c86d4a61c8b457bb8aaaea2563706c7562afcb094645bd1ec7b60cfac756ace39ff4d7b08e7edd1a2f1555ecb2999d3c6886c334b12887671cabb6dfa4525fb9753ccb46867bb6a6795)
(br 119
(pk 9 30 0x79988ce633509c13c523ff596239e79d1e9ec105d0e33ecd39e35cb149791498a2919c6b2992cce87c2871eec4677394cbdc3a61815b4b9c1b1d7f45b5762e2f62af1a70f2c9edf00989be1b77e4bfb10da6c405be4fbf843c533c5e8f65973b7dafbcf6db19fabfabe14e0abfbdde48f2950e232be1532796bd10c6ed1c15487966239021b99d5e2f0ba3cf3a28aae0d3c731422f25ac15d1eca8a4d99c2b35bd839fbb79765a1f55864ee577b9ca64464a6895d55014719eafb2397365a5ce5f9f6cb4babc2777e5557f1ec08954a4b995dd635d8c6871a25e474f18c9e43b1177ddf6b354b2d656193d4b9def2fcf377ebb21e285fc567ac82fc94f50dafead012e64384e4f024ae2fd2df6c1565aa621542e13b2cf184ff1a93566588b3c6d44f292990dc872b8de439596fdf34c4a13b3e02fd3102539e37bcce9456584ef3bb8e4972b846d4049cf7912d85608f9ee8adf350f8844ecb5690ff65298894d4f6bbb3265c25f0cb7b9146efcbffb0ac87036bfab5ebce994e792b65657cf300bf44abf95d5206d63a19de2873ef9617d3cab1f19756f721caebf80b3c4b89cf742a13df04852f5db18462a5ab0f156f33dfa9ce624393cc637b3f1)
(br 143
(pk 8 29 0x4db899f4267baa3d36c61587563d317ef3c6c75791ea9719f71793d55462ab7d3734bb35fd84a339d9c6aaff38811d231efbc67915433c55c02555d56ef79e4bf69a199e1f46d3b5da1c15a9833976846e5701757baaac431ab88719e998a79c45c12de2d50251b46d250b82aba1f118aa197baa8d958cd0b126b3d554d9ac8761df6ff01b69f6024e70157314717e19885150d8d3b4d756f92e997b864552797736b73a55c518eaf23143bec69b198b0ed63398a996e06fe33a6ed9835e46c62f527a3694bb65306a694d7e2bfd85ce96be4b94e297f3114b0c5ce74c7b864b7eff3cc093692c57455dfabc9e43b7db6ad2fd877d94eda33a294edc525ee72f3864f318edc08db8a5779d1)
(br 189
(pk 2 1 0x7bf1)
(br 155
(pk 8 27 0x13204ed7aa97518e09d7325df8d74e4eed486c10d8e56137d75d539cc596a95a311b6cc78ef1b46f18f77662a96a4da98c72d3471c64ddb8d52b2fc6ed466a3775bce5feeb4226cde872ecc5c53c351d5a78e0d9892b6a37fa101adeb32dddce5d64f47e886935a64712bad959dd82e206d88eb1e68afca49a34f1d50e1a32678679082b5f9ec5a9d93bcfb445ffe886364de1c33f574cd34f1e7ddb13a4d6fd0c8365d4206e96b55342e537e8975f02e859e0bb10365240a6bed1608191ecac846ba837ef6a521356e6cad0cc57f0ac95ab9513dbe6323b1d14c1efcd6438366781b6359)
(pk 8 34 0x990189a43dd139e41b3c7d2bb5a47b5ddff4c2b95a686b5f6c23317ceeff4f0b996aff146ab18b43add21698f89e6a8e31a1badaf85a8f21d561f3a85c8e8aae0dc5d425241b75aa58c944f5313cd4425589aa33cb6d87a97e35868a17bb3b95ff463816087d872991d9f0b41b5b5fe750ba651484648f27b2fdc6db58b0e99a7876be438ab683ffa0d934854c69a7b12365d09cd62f8cd15efa6049d4ae1f2a4a4085f441bb1d82d5698ab799a217534d0e4da565a0298d76eb34432eb5bca2c39d596fb9a7be7b1785d53c42f4da1895b6750b864754de2cf36ccb257e8de62f70bb55a75e1884a5727b7d8cd513b448ecb5b44f015991da2cb25e1abcb9c2798e9a1c5fd5d959733b989acead844a69a1e689ed49bb7742e8a0dbdf59))))))
(br 106
(br 124
(pk 7 23 0x163757b4cae33fd2eb18168702fdce90168c51b3e43c48177f09c4d03c41285d64d3d10d32c2729895a202dee50aecb5785fd802fb598dfe394cae12c4ee65656c842c2a605f9d66acb45a6ce17abda254670de67d12985ec633bf5ee1605a1c577ed7aad59e1)
(br 94
(pk 9 30 0x14636997a228c9e3a33505345bd57277122bd1619d5caf4d1d7c6b5a6bf143fb7a4a1abde3adea19199432f78e8ab7fb9c9eba15cd0ffa24384e0db2b452d93ccab31f354d33d96869180a2f5d157bee621b130ecfe71958a1b0e252b8b4fd29f08f73aeb7d836c394fbe9a892c2e1351ae556b4516bcfb2290dbe9a2523178dea1c6d7a587284e0bf77bde653333ccad49e5733bac35eee1d51a231b8deeab53c36a73895d257338d94a563b2ee7a61aaac8731a9ca48a48aecf1f0d014abdebcecb48d7455c295804abb4cd3af2e9d33b461af76bbad131e0095da3756f6980a6be5452e97aac2562656775b84c711aea6b568d66012719f64a139ae596f8d7c0aaa3adf6899f0e0143a2f9c232bac21aebb3ca2c04b7c7fbd64aca18cdbe531165a28f5439a6aa29d0518bbc90c6babae1d0d4f3f4123112b3bdc155b4ebeebc6b805aae8e902bf68b7332dfb0f918a8a54a16b0eae54a2acc094d7d87daed1bdc5e6757b0f1e0c58c099d5961c631eac7549c68a3192b7c87966f825ee566bd3b890b)
(br 54
(pk 8 24 0x2a8e64dfa88b24228a9416b3723952b0eae05c499cbff886e51299020137ed5746f54aad4a39c3a3604bac95a671c01ac95c1642b8c874bc22bbb9d0dafb7363ada2e797f5512024ad0db3b0f5624385d5aab5d5293c096595d4c0b2cbd515e36d7c07a62815b87a5c4848709c45953b52ae32998ba8ffb68563d42b251994cae01b8c3e43b7a0b65a2b898e684a13aaa46c09d2c42e6f6e90e9ba63a4d7c727b51bc0b1a43bfc2e5314b52b3ba351f7100d3a6ae321f3826636750128bfd8db7445d25af)
(br 14
(pk 8 32 0x2add6f22f024558e530b3f63d4eaf09c8e252944b349aaf2bd3f50e6e76d09488aefd7129bce9e1d7a59cc61b991d2b88a3011294c2d65a3d8bfc57bc93cc4ce0b74bfcc6e48912a684eafbf853b6e88f75bd9d1512af4d17b46ff1280a3ce6b2355d2db1dfa74f5b2d5394c4a022f67da3157fa3d2b3a785a62942eb691c39d1202c5fe72d11fc2d61c236e99b9d75c47d40588af50edbe3fdfdc28a4482d0cb08cdbe7525ca5e2791fc042d68bfd5c19f154b4574ae4ac545e16b1ff446dd34afdd302e3ee3)
(br 4
(pk 8 31 0x86bffd8aa76425b1d2fdaa5b6bcb0b0e29c5449d4d1d32bd5cb6a37d22b96ceaa974b1c8428fdc578a6759932d4e4abeb233a52b01c7fe55a8b2bba5442db3abc538a6bde93f61b7da6891e55cb0ee619e94b0b0e752e7db5aad345297f4c635e915ec6694ad73cce79d3e719d4d9e0206c941f3a4525e566d325642b6abe9cab9a2f14e79996a36a26a9cc55e25995bcfb516f5a3256d3d729ca933fe0cacdd6ff3188c1b0c5195deed30112b9ca516ab31fddd65b475d69b4ad35489ddb59de76fba462e963e257a8b8f28b1fac51b79da2cb112fcb6bad295c575858728b029a7488ca2de4c6cb89296bc022aad7f98d5eaaaff141a4a161942ad4aba93450b14d2d97ec3d2817122f451d7a404628bc4ad516a531b5ccee95702caf76e3)
(br 234
(pk 7 22 0x1e432e365fdd5dde21892da21e3faab32dbcb78597fba435d10f4f5a13ea8eb2338cf7f9a5d0b97c9953bed6d65e884cdfc66ab6e61715256bb8e89d3345a6fdf3b161e94e3142323939c5c7f559e4ca66e39e18d2ba59712f3c17eef5a4b9c543e1690e8a3a9ae98927c36992e71fd2977cb09fa04a5d15d57)
(br 264
(pk 8 33 0x6e657d5170dc67facb597238897379d344f00f1158ae2d2ad0ebf84a270072d388e9a091aa9a43a76d46516fa73a3f5f4bdaf298ae6bfed2bc85757feb2ee851e89aace714eda2c4c65799c9d8593ceaabd1ffa12e1c2d2e6049f71212cd68b880c6d1f6d163a6e931d6d17a5eb5f55b0e5f8a344a2a189406b23cba4533c85c2d34fd4e33f45a35ba65bf81715c4bfe994ba2ac94b5e18d2db4224b7a48af5b4e99c791a2f1516f296dfb32c48a93f754ce7472555ec74d2970e5649f1216652514aceaf6996112eb90c86aed543692b7e94a575fe64a28f44856f38969dffbd)
(pk 9 38 0x1d6da1474eefdae1f5d27a688d73db7ef3e89d6363362b49e6952f42d16439c7f25daf8de9f62c9d4f3a34a4f70b551ef398ff4d5e961c53ba4eace9adf4ecbf0e76be3fb0f7f05fc2f59c768b1517a6890f2c3ef4cf154d6aabd5cfd8a6b92808626334cd59dbe5712808a329332d1acc21cd6943e31fe808948d522a694a57b88c67ababda89b8e4a7ea56de94b9694aa2d3d714d13fe33951e628bc08fab33faaa99d6d0b91b0dff49445e28c976a95d8956f7024ea8a233cdfce9d3296ccd7ff57b7cfd2a5fd2b4ec04a625a7046a754aae94aecb03ac4869618a32958d5ed30112bddce50c694024f790c59eda2f09efd579e534afaae943ef3b4c5e8a7435a5212bd48fb869db7cbfc6d16d6373dc2f3b4d5f4e3174b1f105b9ca9fb8f4a28dc73cae28b65b45e5d45be95fad117a3c9edf2feda584d5c3abc1da2d4b14fd51604a2c44172df92e5333aaaa55fc6714c68dad13a4758851978a8d5652db5975227a966854945165e1546c6959d75153b6598c4ae1890b))))))))
(br 101
(pk 9 31 0xbe336598c85a25d5666935e42e15eb30c634d579e406fd33dea1d6228c2105f443aa49a2af573446433d505df6e805acb84cf0726dfc1b5db88689b9d641d57a6433db853242aec1448aee1bfaec03c59f2eff4bbf76a96ed1215fc61f4636bb15f3ed52a2b8ed797404632ad534fa4519ed328960bdd6d1692c49b5305d0d6dfe9eca37a795c8fcb59f2a68b60977e70ca14093ab55fe7b2a4f3ac9e5ee995fccf0ae37ef61ed5e192d0d5d30fdcc7d13cce0af2ff4281f28b643c2236ccb735486454a247ef416fbafe8568b859f014858ebb076436570812756a81dab57f6f5765b32eda253b1294f7c112acb564c5ef2bb7c9f5e06f07ab656856a8df9895d5207667bddbd59b1c63bb65609ab847999e2318e93cc1566bd66f7215feed39a20671e9bda36252998ccbceb79e67915038a20559a14b9731a14bf9455c0edb09ea7903b45f6e99ee15db8b28d759120108297595b18f3abd9e675c29336e44d788f01997b8c8c71ceb6884f896da1a2dd07112c78f7f9d40eeb5f8a91bde5cf37ba655e6cf7ca656db7eb44c5e77fb3e524cf70baca98e57e20d1d71c7668af996a0d4dbb0b)
(br 91
(br 171
(pk 8 27 0x15db6ce57d14ecd68908e9808941b9d8cbbfd46713aac0ad515c0d0c7d06cd11f23eeae5c67e8c6789c051dc7007a2e4358d8a1c81b5304fa27dd1284ac6864b19d6d148a270b48fd1357fcd857db12a292cc49f5e1611d438de0766797744029e5d626b761ee6d568a86bb25b1f297437b38c52c9b57219d744d1ab06e270641a97144b39ff117476c1a7d5d4386f3447b672b99e97941a8ac62799da9147d4b12aad0a3e33869d17edbaf420b04b65c258d35861f7f55bcbf1d6aab556a9578fa05d7)
(br 184
(pk 0 0 0x0)
(br 139
(pk 4 6 0x5d75f9da38eca726afb)
(br 176
(pk 9 31 0x18ee467ad94ef6390303fa20d8e93c2d4ecae250153f48b67bcac3542f392d564ad4e5b0e71c06dc398702572c3a233cd63a8a22632b92cd1dccf625e11a29e43818393d0dfa573511318399d3653dfcead106dd2d77fb519094a7b4b067d3e88a9a75d4f7f8052c2757894c6e4a7708fb3ec17d095744ffd00acf6e18cce872b97457729e3d86da24b22f9ca9f768c5d032d92b1f19d9eff6bef439ba15d3eddee0d99ed192c43d384ed70fb463cc380e0574eacadbd4789e1717d5ad17d81c3e04be94a7b5cc7bb785a7abdc1380fa27a98dee670d89faa3a346b3d44afd0f9fb5ee118dfd1e47db96cea1aa7a2c1d6745117e98c19ef7b982de92bbdc6f7fbcbd3886ddbd03667bf8c744638f6089637288a84742e68dd7e84e09c36d52bccc56b131a78f568b7cc667bddd2428acfbec1b2eea811d4ced45ce1a3afd09d82d56f51e63ca4309cc69b56b549e6bae3059f1ef1ccf4f00ace8a33b5894c6fd09c6baef7a7bb)
(pk 8 28 0x12d1225a10672284ae67bf41b7d842ce02fd54bedaaad6a332ad3d6ceb3a585fe5d630de4f036b84fbad1af1ee3c7fdb5f6d557894d4747d7b01b93db3a95eed71f746223321c756f5780dfe33b96a8dead31b7ac155aa51f94babb33b2d163dc0db2b450ece5d8392c7b72257e80b5460b3daab7ae5d65df69a4944a481d9c81c4b7dc17898668b53dce9a2ae7e95df5aeaf2bc8667bf9c38d0da038ad1ec12cc2eb799e08b473c76edfe9e1d203ca43b059f3d7ed8e9c22214f7d836d72969c063a63478f9b9a959f3abfd415e5c2b13c5cc9e1bd0b459c8e8f6bbf46602baad1dbb2bb5594cae242e696331ed3cc625d2aeb544beb0fbe8d)))))
(br 166
(br 177
(pk 5 16 0x688f8e86a14d6b85643aa4e55a430b55b555e8f)
(br 71
(pk 7 22 0x46a70b4a21babd2c14f950abd2b1f06fbff837ce119465675ccad4ff0b29789e7a2cfb54badee890d0729eeca76a35160612f880c51a64c6d753bdd5642f61472bac0ec166af7c72ecd6ed3adaefc9e21e2582751d4d0180aedee635d6b82d554c80ebb1ed5c3729d9e036bd4cb5c5a5da38a38f)
(pk 9 30 0xd11ad73dadef73553b730850df49e4b2ff4e258110cd351d7205e952b1ed4fbd6a8975e0d344cf4ef3b3c1a5188d8d60d644d4b2bc1be588c875499e57a70e69d9c5bdefdc2d2468346433dcb52fed18f94bd625a33d09a80744c1b69afd6ad55ea3ca22751bce230fb456f0ac2d1e013a352cf8e7b838be15823f78f0375901eb45133c647de25bf569ce5d6448d579ef9616c67bddd46809ef4e75dd94eda48091955996d55e96d18967129df7a2fd3986af1f19e0638a5a9c88d519e1b3c8e89019a6894407ca6a1f23895dfc7b8f57ab243259d583c47b72ae5d9562d818683b880ad1834645b5399da95ae4e278e9d347c8f39ff4f3a4443ea57da24f6cb57ab2cae219efc2a46812be67449d4d47207517eed19ef9556bb63858e4d18685ab27bedaaf5d976d5a2a752dd00e963f5ed96d147b04d1675b48f67d389734cb590cbdd74162241b3d83a958211c6d1a52a88028da35c8d7c561b3)))
(pk 6 22 0x12ceace4b12d3def2fc746b636d8cf5960b4468574bcb05abd146543a3558f6d4602d40de34d61b7a8d865b6d5298563aab25ab4041679b047d1eb7)))))))
(br 139
(br 140
(br 111
(br 124
(pk 8 28 0x4dbeae7fb18cdb7ef2e13656d64d94b732567f995abeca637b1ad2d3b9d59f0ff02c7e7009dc9e4e313e378e55c30871556ef1fde76385a77658a9ce8d9d482037f0d667d674e5935973b19e54fdabdd6cb099ad5e5cd2c7f7bc2665f9eacf72a72cd6f3c871d3deeaacffbf9e7df65412bc4cbc7fae5e7395d9754cbb7897345ce37aad0deec621cfb634302c44f6f82f96d7a9ceca7521dfd8ef3aaa63ac8c60add1b8bcab7575a6ce931573addc279f1d6b23be52509fe73ba190eb4a38c5f5fd368d9d514f67f9ed5d359454d6d51ec0b505c63fb5bd36eb3ced4669d9e49e2f8c6678369de582f159c2531b2c74ceff279a8562781e1)
(pk 9 29 0x9afe6becb35f0f9367cd7d455c3397ae7322f498e3779c1f06f69251dd2e12a3e7663b51e53ce510d7bc5f25a2ade6acad4654cb0aa7b388a3ed6f24731874868da287c99d24f06e5936ed3ac999a36199d5719cae8e73991f846fabcd02f45afe4a1b8a24770b1837516d61dca317a766a9b25a5163895fec9cb0a5fdd204c43dde3518f35105658d6762268a6fe4a2f4518829e6d85362335129ad5f26da8c5e6bca28b5180c6c1a969958c8c7ac2bed46cb1eeb5a5366b1289d5994a99633135786a28ab191e316359894d6f18aa282f2bec93a4bb844b6f0c8c7d603b1161547fbe3995e379c543263ff7b0e902175fc8eae5bdac7b2546d096b5db5e5d8e15b3e753bd644ef1da8c2be56257733834aa36306c756f7bc4b022f9afc518b3806b24f06837f7e59145f33d958c84cc7e322a39ab55e912b7b29))
(br 113
(pk 8 27 0x12d1e7cad89f4f39d6cc4114604519b11b84660e3113eb1ec46195298abb3e4c87b623466f2eab01d1def31b3f1e039ae4f4c9ecb6852397b3e579a09b123d5d347c2883a154a232921a319991f3b06ef20d6a888beaf19a695ec68a9e18a8b3e254297833d63a40d6457a789bec511a2f572cd9c473d525663cce1ab3759e628d4ba315c57b4bde675298c8f0332578320784236aee0fa3ceb0733d74f3f190bd188887c871b86f3303b064fe2f80ef1b5f5cee13d8dfa15aa9dd7bb9db08cad45c2ee9b296646372e657ae78ccc5f0d4f13cafb513c4f22ae5695e29e30d0232b62eb0255fef01c578d8ea280a651cdf23cdc9)
(br 107
(pk 9 29 0x15e4c45dd5927b8298d1b5a8d6d63d160710c8708d3c4dee2c8389db2c1c9589b9ccfacf5fcaec4a2c07ce2bcd9a8cbd7c05e76a36399e642370b45988667921c4d72e6a679dd0da022f0719646b098e230d2b9aa7a6724776aab22752416f422d6f23abc958aca88c839abc67d0fbdd36991195c947bcae9b79ccf1292b32b076480e9697995d5bd8657520eab7976e64ade3353eade0cf9cf69b01c8c231f2b9482e79279dd7f5650cce3b931ed1faa63cec630247abad26af1db95e5bc78b2b4aa434234d86aaa0242a3d165bb513d965e11bbd980e6308d8b583126dcc95c2f50a67359ec657d2673c82f6eb3428ad37ef6379ad9e01d89ee3665b1e0b8bfde288cf17bdab9958dfce7863517711e7b27363b8115c86d4399f24d4749ec745e6a116f1aded190588b2039ef24515bd5c37ec663bb86a795)
(br 190
(pk 5 16 0x4ac06de1f5162a3de5615acc7b8a5bde48e852dfc2529181f5bc991d941c3b59)
(br 91
(pk 7 24 0x1ef47a2bb96cfae9cad9f73985103e56eaff52995bdaddc2f399f59bad148e221955b856e4a0b9abe5647115bb3856dbd1ea2c696f3baada31125619a523f5c071f0ee0f0daff5bb10bf1c0bf2b76bddddc29cf5ba15d6d779cf6c6ca9b35)
(pk 9 27 0x2687c6f930997826c45cb4dfced566b4bf964270d145756452b74292e56214be76314d8f3ace920a568da766575a5f9347deea945cb05e6a9bef6a888ccc3c54307c9bdcf7f6e497fe115c11ab969790df73d39ed5528a40e4c74578a9a2f9ef963305daa8ad457acd789ececb52262fa3cf2853dc1dc2cb047ef665fcce660deef3b0f8377d32c4e2874a0a13b79ed88bef39f53b3ca3c132cc2ff82b03b2c959dd16bd5523d1ccb27ae5caecb55a5cb95f2654eba283791fb8415ec295bf843e47866cb3145239b4cb2792b7d10a46d7cb68e06fa546ddc8e1058f99c919c624fac11ada3def451d0b8de9daaa4ad2c1bafe777bd0d956f3e8efdce3bea9284c8f6a3f70ef69f46f12837cb32b471881c5c3a0dce7bcbbacbc5723d6469349af21f3e92d0cae5cc6617e293489da1af721dd7663bba8120d623be4992ff317b266dde323812199cbf25add8746c37456a91d5500e5e757f8a50d149604fa22bb8f97faf17181ddc4ab7292378cd554523930c5dd6e2252571a9477333553cbf9bd355523807775ba681b794a1a25457054791c073e134dc2847ae317b63))))))
(br 95
(br 133
(pk 7 24 0x6e77452acf7923b8e5c7463594e73563675156ef5e0c9dd36ae33952bc7c9b54998cf4ce88e60c7775becfaa90ac3e4778c55361964e7c07c532489928e4c928547c47d55785d597eed959218ddb64bb3264bc3b8a8dcdbb319d5f4f0eed461e57ceaa5709e6577581d9f17b6cf69b3591de3f7650948a9e171af6dcf6ae50e3ab54aebdc0e2fbb)
(br 91
(pk 7 19 0x36ccf03f45348eaf7e957926bd5707f3466c5f62f384cef3b51bb8ce22c33bb37d6dccf208de257ff5b253515b6af548bcee44777eb6caee23e5d8f7fbae68a299d6e7430e3f38c9679dcc97494f0e24587d6914bcadf0e330fb63f0bf773dff952ff1fa69d4f)
(br 103
(pk 5 17 0xb9d9e8f253de71544f37badaa0bfebedae4d27cc8157b2d95fedb)
(br 77
(pk 8 20 0x388525672b771d78432727b1bc63bbb24cff09d6f659b9f700788892ce5963f9a3bab267d516ec4bcdf1ce887817d6bb8debb078fcafa7b2846ba3fdb2dcfca5dc8d9756fb089bcc5767097f13f76cdb07279efba33fce17b587f943f7165f18eee75e84a568e36e7b1167625f8ee04fb4b354f6cf95f8a356b53cc70ca94f6d5ba7dbf43cfd455692de5dc6683f15ed8fd027b14e4cc846624f529ed7607d7)
(pk 9 29 0x29949564fc912bacce33b10095ac6b22287afcebd5385d40127e48eac48e256a9989675bbeb932d1cd2b35e1f93d9e344cc9e679a392af2acfb7655f58057e85cf8e49e0742a9467dbabd76d199ecc4cdbe580edbeaf73ab2ab2e911c1d0abb6b97857dbb888f2d35596a9aa664b2dd9d1429e135e838fd57c04a62be0e9e2bf7621bbeb8eee4290fe6729d09559038bde7db039748b0cfac0e321c67f74d57b5d323cc0fab57c3f6787e371d0799d5f17c040e34d19a287f5660a7d52bce67aedb9c5d75a2b26f19033c576cc0f2b433c53c5f8ff6c2794822ecc1c076db2c9e0f2f0af9fe5189679202e4a533ffdecf788bef1f95f6a9495a37259d6cecb388459cacdec7b8094f9707e75038d75efaf42b385dcfad1a94c79933d676e3addf5c0256abe174f009e47bfd6892dae0ba78df5613b678165b47343bbaf1d7607ca3ba18fcc5f6d53ab2477ac99d97fe6a95f657f99f26c4e7562becb6f3233999fbdcd5d183fabd7354973422c9e746b04bc7ef6f2d)))))
(br 100
(br 106
(pk 8 18 0x4f658511b93099109c3236c392f14584fb52932ad3ca5ba5b435713d5c98afa2ac98c15ef4dfcc99d8aff6865b832195d9d1ba51fc6fdb9bed39dee8f7fb1d4592fce611253a58712b1da29a8a520b6ae0f6708e58611d6faaa4d7f68837c90ebfc374f35c9f6d85228745feddeae4d5946d03b078bef7894c6d102346dae9294dfb5c688caa5662bd51a3e0ca52a52dd55807d4b3aeaac838da251a257195d156bbdc55d2e5a4ca5b77830dd157b8a71e82a69610a40b1)
(br 121
(pk 7 18 0x1b644ba8a9eed1ef2ccecad1c97482b057459282b6b3a54afb62279894eac7a798a18b6ced1baccbcac5d9b26798a2cfbac2960beefb0a9168b2ab8c965fb946ff0f24f262514808d)
(pk 9 26 0xb310e3acb33d524f6725859bddd435659f148119f8b15783e316883e758c9455c05369e7063cc6bddc27bd483e5457c196d9f33da2f70b8cc75d6cb6bd58190563eae5483856ac1a2a8eb4408327aa3d56d128adde1581d88a4afe730dff97ba67d5ec65581915c8b519463365bcb9cc234a41b133de5ca25bbc0466cb33ca4110d28c758fd2ada03a28f1edbe2cb2d1e230a154a33429f715ff261f53dff95205eeba01584bff68cd5516147432cf2da33fcd63439c5716966af9315c4482c3ab20725d8e2faaa5b1d23d7ab47f658a7f914540e9a4711c839b66aec731c561479f1171db1612e81c7db6f765657679f539ead559509c7b7cb3a909abe23b2b5b14a172ba211eb3af2c116ce54a29d2af46fb1e5f88aa14f6d7a258f8a35596d1ed1ed17e0fabbecb9dd6d509da5ef1459c2390aae4db63383b3cf3e63999885f769d0af663a044fd18315d4591b4ed1ecb5498e7c85db3dc1c9e023a7b1a33c515775aac7f17cfa676db4426351e15bdc57fc623d6cf2e495a6387c1b94ae82efb68dd6e176b5ca832af9bd15628afbe59ab56c9ab231ee92ed74d6367d94ad1adb25)))
(br 182
(br 80
(pk 7 30 0x4d8eb62d513451d46f1cfc524b2470368eba91a5b295050a7cb895bd82ca8b9be233d32d73e8643ec76f93c8e523e924ac7fe956b55e5d065b65715165189f351e15c4cebfc1ec7790a6e8f2eec93b8d7d88a2ab50c9604864fa3bd5b46b36532d1f19237c668acd6c5922b5bad8e4712d6309a36eb099bddb067b12937aa59f14d07)
(pk 9 35 0x218bc2f1e30f9ea631be8a3d06073d9490ffa4cf345522f1a4c77793d50cf253449d6463656f87c371fbed5a33110762190ec6ad0b8cc37f78efd0c2ed526548ddf6f7836ad0c8bc6359110f2dcc4fe4ca38cb0d063361def2fc2e17988dce9aa47792b2d11de0c8e2a7d0d70a3c743eff56eb83f2a37badc1e83117d865ae7d0481abb1f92b89dd1e3dcc8e87dfeae1fab506f78695f24f387ef6e1344683c323f91c1b08c33e84eadae3133648ea3d2cb69ef76b761d9f6b95ff4ba0f7747b61d34f3436b9d06cbd8e2e9d15c9077098f7668f8cc91901fade5c5185679c6fab2eca4bb66ca3275caef38a5eefd05979caf77a27e03b1c7c7b9db723c2b64878ae0f1fa687dbe193caddface5c51bdc6fccf79770b7335e8ad8fc4799d2128c90ec6eb18536aacf5146177f52beca8f2c97323b24b7d125a7eb69e506badbf5fd8e6b7ecc8a9bb7bbce8328a6a6592fd33dc73e265d6d728b28a9ecfc3fff3604cbc66ab2585d5c15e48a363992b9a696c3ebfadc57e2b37fab5aa0f4f))
(br 90
(br 111
(pk 8 33 0x132265bb18cc9957c94759451adde852ddec9c61ce057327f4e73a944557635fe90acb728e3c47133ddfdb6ae0ad2d688ea7bd5e7b15b753264a7fa0a545bcebbcf83715e38e2b6ccb587b81ddbe7cf653479414cac7f23adde4e365994ec455bcf3e2f66f6eca92aba09a5d440afa43e8abfc79ac28ba91789d64c0da4b0ac546fc5faf91fb6ae67f44860ba9bcf6dfaaadb23882b2b44d7fa3abdc13bb4c929eca651c7d7a0d64c66d514b3e8af399c7f4e778dc36ebfa14519d53b156dff847d48a944f6ff25ab7aff39c173fb3e5cd5eb6bf535aadb68b1d3cf72ecab2b4d65a8b14a640ed149d987fd4d27fbc7ee3a3ad229964ae7bd2e16744c715e489de395cb78aca6db5fdfa6b128a2b7bad0ca98e3effd7)
(pk 9 41 0x53a33795f0cedeab146f2e33f6828938f038cc5f7ebcf11feaefc5f79e16ba5aa860dc1b936aa1ab872e2abf5be15170c95f5596d593a2d879fa3a5756afe0f0ac594ed1cd7a15da457115faaece2ab19b60f5b4c3e4e896f0985792ac92d575e15c98aaac85c8eaf03f45ac513a9ec1587a649413570ad6914ab2221923856bc55b3bad708f3b9215b5c3e875ed56a96e6a2de5c1e1d1bd3ee9e6d77bacd5d325e08beb0bc7b0bf542275e30bc751e332790f5e671183845f183b7de791e8e47ada829efeb6aacc471928bb4887afc923ca33c62f74f97830de03874bc7bee30f130dc3a442657e4a7992c70ac4a63749aeeee81f66f1badae4bcb04a6657b732419c715cf8258301ce91c323de49e6cac2b5b8b09565cd0542ac6d1a6bce15b6d59751e4bcd63a21ff53b27945945a3769e4f6070e8bca84edd5c2f15cf8744f2c2fb31664e0f8b2852dd1493419960ae883e4b3e3eff))
(br 85
(br 155
(pk 8 27 0xd5164ac474a54bb83e654592b68d959688c43ba94822decb8c197be21fc18f677256ae2a69437bddb429235c50657650747874f6319bd36dd846f3a65fea2d6d19feda53a60fcb9f454f6b2856357ecd622c73f0fc371844f2cfa31c1b460fd57ea444fcfb03b1b1d5ad51dde7ed5d87e1e07613d18be92fb3fcbe24183fde2ce0d1ede1061a371985d36bdc633793678d6477baed6c74d4bde86b694cc6152af1e6b33e1429f494a940e099fbd83f5322649ee64d493e20eaf67e4a41e396f6cf3adefb67cb6d1a140e7d7f9dccf0b869af76ca55dbdb84a87b3f555be1b90e33258a8c6a5a2de8ebc201df17752ab5da293fe07fbc26cf4daca7db7)
(br 165
(pk 8 25 0x2e3f573bbbf5780ebf2617dbc1e0afbe2f57b1c98ed582bd585fbe7ee30d94c60ba38c7551ed52370ebea79689f973931d494c147f7bcc69b594373309d68133f76b2a96efdc3c95d0def1fc2bdb8566b164f2d17515fecc6470ceacfc0eca3a7bd9a59f40dd5a06f8e96333477c98f82b0baaa4712e1b4f3256637b8fe2235e54da60a57bb9f59e0ac5e4b31bfd5e4764a940e7d568a553ae0ad76d460767d66aaabc1e7b03b179dc0bd23a3cfa1bd2b1a5b)
(br 133
(pk 5 15 0x250fbfa4b6c9b611523bdc1b0dd0def1d2ad2d59)
(br 177
(pk 7 26 0x77e4a6794c9cc1b8b8aa6b57b881ce23ff768c0aede88d10ed1830fd1c0f7b9a2ef368d1e923b54ae6f07de74b2b58cc93a6369d267d6b8fe0fd5a4cc148e13620f1fc096bbb9c9b7dd3b18e485def6a9f4967b860ee891)
(pk 9 31 0x5c308eac65f85e0deeb70fb7c1b2bff470979eeb463ab0ff2d33c7db1b2aad5e75639dc2e67bcf6f8376f54f7b318cf66790edb3cb2d0f18df4e21a070fadcc52caf0798b6cee1a172a21caf5b8bc6e1fa0ea5d27087907e3153a56d3abf50bc479eb77c0756a3932f6bb18ab54912b05ddc68371121cbf61d5e4e367de792e856f91cb73ab8613db8457b731cdf8336f768960e5bd6ef22b8d0a4de0dc7ceffceaf8c4f66783c347e1f5c65bbd1c30c28f7b7dd95356c64c653f3ceb763979f5be31a58aec403b1bb8ebfa566db0c0d9ee372ba1b84468f26d72fd6f3f6556a6d1785ea92fc1b6bb1ddcb7e49f43b56135692c1fbe310ddbead0c9f5ae3e295ddaefb63a3c3f06082521f3ec5d92853c8bc98d7bcad01ea58c8d8697385c96d706caec3b5f5b5ac1a3adfac80e479fa6566b69e54a2af3b276c35bfc26c58e375fd56db41b2457df6533d5a43b5def06d4c5583c549b5de3358b73a5b8dd94bf3f1bc8f0bed91e3e7d18e0c57f78c6341bfdd1)))))
(br 80
(br 155
(pk 8 27 0x8528ab94752116c712b849e47ed9f9ee527bb583fc7ca3bff852c4bb4a7d23fb4caba0e315840afe3e53f7b68c15ea44a7ecf8458a335bfcb09881d4af2e3dcf752076fd652565247ed93c05e38c8f47554666b3f2c24b256746831753dd5f6da94cf78cf3e207569f4333ee57f9612371e54f6807a97738e5ad18eab78fc8e4f6d8eeb0ddc90aff6b683725ee0d42bb8a91adf65af19fb6c9e47b30f6585d422d95bc64f23f2d0cb88a45878596d1a944f114568ecddaba1e6a99e54dd42f5ee0d5ccbb6f0c812f183c1a8e0ddb279aced835b3fd6f68df65d471bfa32bf13b5fe6793da3128fd74958d1538feeb301d9f5b3fe0cba46c85e9578f0fd74e98f7f81dda0d42a8bb93)
(pk 9 29 0x2a5dc5dcac1c3e1ff8c4382e74079a3b998d2374147e9dd8eff0790439de4661bce64d8da11454b98e057e328d5aca1a33850260e35ef65456d8b2fdc39876b9f5ee190fbfc1e7bcfc752cbf4a479eeae73bf966771dc6b102ffa54acc6f28838cc5858834a57fb49eeba834d3107ad9fadf208ccc9c3b3e3f07bfd5a2c896b1b6861d04add7d5def25b6d14b6c703f4974ee2e6b63a3b8c897ae6bc1d2807199315eea68ae7e2b95477a506f8e8abfb18c466630cb283dfeb681e1b4a856b07e261a414f655957458a48ff771cf599eee9747c77ca18ee3072be1332594e9bc1ffb2eacdf45f4927c4ba279ec63ba4a3de33f33cc71591cc15ae5bab329bd66df74a14d64159937fab48ef78fe0761752961036b1c27759407771f2ebb46e1bfec5b1ec6bea565d1d22479f645753589988cb5dc1c6f6bb2975ae378eb88fdeeff5b5955b921fbdaaee3a91527b65a5759869f9e6d776953e318ef7947b378f27bff1d2cd6c28e3c1b9edf63ad7a51292d7558cc2eca0e0fdd4bcb))
(pk 8 32 0x5d1d13cab5e8cd3228fb84c5ccf0adb825a2e5532049ed882b52266f1ee4f2c0bdd649ad39e1903b33cc67bd52a4c6995984a638acb7722afd9f31dbab2b7b2d78c9628ca9bb08b2b336a73c6f2a55f056a465062903b3bacc29c79dc8f9679ef631c53ddacfc310ac79ec324badd3375764f0ad9f59ad966837d16eeef791d928f150396de33ef09e323c55ee77a941accfa077bfecc9327850686f18324143fac9522b25acf80ecdebb529acfbc4128ee4d15924731ba7bd5f18ad91fb6fb0c8df77e26bd186378c8ea26b7b81d4a678f3327b5de517576b71723dedc2297138b6f464f0de2abf04eee5952bbca7131bb832bb5b0f))))))))
(br 133
(br 143
(br 121
(pk 8 27 0x3242a15c9357ba15782b1b4d279ee1762294314ac7a55e21b9a71ca5cae3903a26489eaf362bb4592ba62a5031098992e5ec9bb708b2a48b0185dbe57c66c1709e6b30ad52ab5789e0ad89d5f627a9b25aa9def23a3eec2263d62290de56d7480adf45ac298c9ba0657c53a714e6d4d7482d6b14b3ed3723951604c4aeb70a5ed765df59308a84f354bdc056fa26a8f4d9cb25a6eb6f91c67940315ee836df03e4cc2027a8aa23539d4c5f6f78be6a429a86ca4a650a2ca2911d28564e678c6508a2234710f5915a83fe4b93519e40974a29d42d3d8976c8f21064a5d6aafbc72babb9b188ba574da1236b90ca8b6f44622339210c9aa79a2d6355d6f9e6d7d367b015550b86595d699b71ab24ca572c29a8f4723f447bf199e4f0367)
(br 117
(pk 6 19 0x196676bd5a4344667bca764b95cc54a6498b4724c4cf2319d3ccbaf69bbf2b8b77d55945c2cafb3c835ee240f932500ed49729b1cb256e7b65688cbac67658c38d3dad9a64573133)
(pk 9 32 0x1236f239672564b895b1478230770b1c4c68b12995c4ac965822df4c147dbec1346ce03c7912f63cead6e15d9d356eefdd2af3c98efa8b94f3a3cae26e10d1931c47ee6498b2defda529ec15ac22973661aeceec15cdbacd5741934ea24f67208c99ae467dd894669b759a86481e6bdd9d0d7f8da5e92ee737be8856cfb7d75d2330253b6989cece863dac2caad13e68b6a8b3e158b4f707633626881358f64a2898b2ab97593459a91b0bb393dd6c5ee4774b5f0350cd5d25fb3bdc1b3fbde319d82ed7dee5f8a392865f05d341227ce718a08a24a4d3db3eae33ef8174fd37d9ac53332193e2dda10cc916116df3ccc15ee9cf76a6cf7ba20d16b34789f4eeb1f1a2c44adf4d2980b5482ca792bbad36868a3322a7db9349f564486a29ad92bb23b544a334dd7912517b95660a4b451677913999882ae9b26cc5a6cf856c12b92b7088a3c6159adc7cabbb278bf33aaa472e635da757593294a77b19abc597971bbd550adbd434ec97452b86a3c10918d83ed95)))
(br 155
(br 146
(pk 9 28 0x4642f706ccbcebb29c4ad94f1d3b1c3c62ee25f0e7d11fdc02908d29052c73e07c2835ee54ae790524a92e293bd382b4ecad529cfbb038a779caed418e8c7b311fb95cfa1a9923f3e03cd8550a88ee47e3a6deecfacc354150646fb4fa299f50392e5b9c75c8542e1af79d8518d40fa71492a15ba42b903fbf06fa28b1b37a9ce4ba3689847bf655329d07ee9905673aaa4b4093ea1bdd96847914a38b33cef38f8720d155cf71a4e7e7f6c6d88ecc5269db0badda2bebd0ddbd0b898d6e8c22bea8d4367d0d294fa894e7b853643bac577b15da8afaa0dbb9cc434a93b25c2b8e62bbcf8a27b6e60d92ba72ad529202b2d418a3a33129f29f446e1146bb14fb4342b14f8e9b11869cd9b3eb0878ee8795dfa4bb29f4354f32061cdd708e92b4781c7bbc8d265dceb835d83abbd36a683dd65d528ca13dcbbd9e5d7ba6452fa266ebdd2e3cce79aaf700a34a8bbf776cdce5fe145fe0cbfdd6a94c54ea03130d4e78373a03bcaecbfc3013b6ae01a36db07bad0d1220a6207015766792b638052a42237b00ad18e7dcf72a3d83b164f704a18f68f76bdd739dfd6479470ace78093a1bd7b68dca73c0907acc550c4db6995d856af4f6f)
(br 121
(pk 8 25 0x9e2a6edfa253db2d656ae3a6c0576a647b421911847217ebc679bb4db544acf6ae5da7a36232ec47a2652510ed995cb53b552219b59a946147bac32af8f66db2d28d6ec3359264856eee1b0b9738a5af4610dddac14c9ec32476a933593b996c79c93336fd1ed1e3db9571ab6cae2943691cf0ac0e36088c8e30ade194d9ca1ba00a6aa8b0406553243bb4423acd9d6aed4cadc8af1e2b8c8bbeaa7ea7ab2db3bfbc75a6c07768f70acc46d182b5d8a4e6a457d12e8cb6d95592be798459dd9e152b2c447db397bc43b5bf4d14b8f66aae21cf7144395d3c750a3d1850af94eaf263dbc6260a78a5ef35ade47bba7)
(pk 9 34 0x175ee4f6d894f6c12a608f627a8e3a3cab05899e65d379c2ba7164ea5770868b160956a9914fa2076cb4d5ee4636ca93c325776aedbc2bd60157462d508ae626a23472ea3cd3defbc26d3aee8b90a95f3e1a95d509b968ae627ab4df686ebd50dde2565a840bb071dfa429e5dd184ad4ba0edb36f29576bddf47d8302fe566ae52af706da2234d1d4c9c8d14ed602bb5ee1a35f1adc6a5d056d4fabb9d14094d10bcb7a63e56c1062c15250f4e6390a7974a2cf13ede63ebe1a65af1a8bf71821a7b08b7bddd52a2ccac785152a1bb58255bd47ab9efd776176d6345ace6ea190e62542a06159d91c9e750aab854942bda5d8973eeb4ca24a7231c8d1c8b83260d05d8a17a575dbacd56edf7beb27694eeb99292072c23967837bf213ec52b7fb94e9e316a289501cc6e9f651fd0a352892175bdcd4470a65b77719e182b2bba250b5ee511472d5d9314adcba3deea68a4f6ae30bdecb6decfa64cfa13a53cd595da3a839b)))
(br 85
(pk 0 0 0x0)
(br 119
(br 101
(pk 5 16 0x13d34d62adeb2a298b7cf2f76d14355895b6fd13)
(br 140
(pk 7 21 0x15965bc92e9d827b4bc6cf8640e3b9265fb83cc6f24757faf09729be119288d98eeacbdd66070212ba53b01438a29e26694f2b347a1477513eb2894327b572e5c9e0db7cf517c09456bd238c2d3061356993d144e2567ab4877b90aaeaf2a036df4f6a9ea8657ae778cae27dbbd71ab404742ec96523b10a9496b)
(pk 9 27 0x970f735df977a289944546fb25d1e074c88e85df7481587b58d70f2c06f2ddadf14afe8a8626b4b05e36f489ee99ac886e9cb624e79ac1bb1438864c081ecb4f1dce8864b81c0e30ad34a4b6d9f4c91caf92aa9ac2a57434d12b3e024368a0cc94daf5e3119daa490baad12393b67b2c850cbc79f06c51f777e862381c9267be5057474c9b9d3b4e7129ad1e2fa2a1b7d66bcbbf1e4c930930242baa3c95402e58f7be33ca5a627192efe940e7b7bd64570ad9f083159ed13e8fba6acb2d3c09c944c176b06c74e8abbdd5e7bb6eb209cd57a1c2322453da79b084e4f659ec9b5906c4a2341053593c8109b2c99220144e4b9b70a0392214f604b2bedb7924b9ad0d1c6138be0222a969894824393d377c3c2bb3ef788f960392cad135f139e5149e6b3ae41e611c9139f61a6d03ebddaf75995cc44c95f2c57db358094d9f03d8b4dda5cd664c912cdf77c8657ac81ed13101a1c36e1b3ca81e3074ca9ddd2678becb0043e291c2afa3ceb260a98af5edb7e81e536d81ded3c076326ab45eecb5793ceb5)))
(br 95
(pk 7 27 0x70950a83b3e1f1a655fa798194937caf0cc55f0c857de7360dc0cbbfd21b6bcd35f977aa432f06ffd43c18be8de0ce53c2aee21b4d5f138541fb60786c57f2439703eb264ba997dacaad)
(pk 9 29 0x4da2b59e2c3362dc6fa2fdba0fa12a5df7abc9cf761a8376b2c0f2b0adcfaa4dce7d2926590b6706ab16f5b9ee809423e5d0d9bebef10687373961135d1bef56d256e14d93b65b3d1e2367c0743a64660fa1097bab4a0c4e12e0e5221028209def2479c0ee15b9a8d1f76573d957688d061aaf65bab2936a6da33cca2e141aac32233daecab32b13a1296659f21d94e8748321578f85cf556b2ba5f6efc870cb107c0d9123e9cf08ce87f393cc35dafb29a1c234b90884ae495cba4a32eeb10e90fe8eb7f3de837eadd0a57324eacc56bccbcaeedb15cc44a678364bd64ab09872eab7eaecfa10e372734d905368c2138be8a270ca65461c7066f441898fb3d52ee3a2163808c25ccbf6980d5e530c80a23d11e308b2a42837210e576c18814aff51871abe9e27976b275292d106724fa324e9d4fa83231d66c77cf8ab6d957642adf708545a6d0d82deb553c87fa7507b54ad219239d155b876b374988512bb3e8389e192bef71d7689e8ab47ddb6504ee8d12a0cbc9b1c9044a0af2d8e689194ba6fd3157dd26c3e9e395490ed193ddd7626defba775d867b592ca5dac974bc1942f70f))))))
(br 143
(br 146
(br 155
(pk 9 27 0xeb4210a8b7c069b11a3899d407b82db4b23afb0c44de5deeff4bd61d953b231a63f39895f0bce0d317b0d1d2a1548fcd5f6eb5d739ada1a15bce22e386bd950a25514064b8b21a06be9ed1b58efb548a5ef31e6d15ee8478ca5a997acf793defbe653327398a3dd97663a3898b225635f65184712e461deb769bc0602846bb23a29edb79466df15070543df6ba990151b5b5b61aeb4d9ee3c4395bef721dbd3ddd74a3ce539f7694ad47d584cb67e9ceb265481b132b7d5a0489b2c6622f64d7927822cab841701aa71df6065946b616f888105ca8bd3f63bdbde030794a540570bb544f73d8fc7bcaa97686456283454f33ea9c42463a9991c6395da6a8a036f83828c6d1c9e9a8ad1273917bd3b28b75149ef6d1086badef6fa5a15de86a445f67c6f118cc37ec75863a83edf117ea70244c116f662d1809cf9a37965868562985651826376f85db7fe09d2dfc7b20a68c1d140f030bf03b314c062facfecf73a4ecc44c060f2fc7d4caed2fdfeb37b80c077fd3bf4933fbd47a8b9)
(br 160
(pk 9 26 0x52d386bc4891447ecdf3a27953ac1ef2710bfbe1b92ed727e1c235717ea63ad88e8d12b08dda693d4e5fbcbdfc6204539d27892b7594c74043455aeffca51478fad7758e8655e2a177bbcedf356d80d76cac753ae838c4321d21f895d1b352992ef3808b3a75d7b8390c063fe11ab050d1a95288f80e7b8a9963e2eba4d1575b2d172854476c1517548ac0129717db84a60737d287c74f2525e5c7137a8b9cc3b7634a913d74a922c0908bf79690d06a5a5488c96bed33c42a3e45f2e298636d0f9bdc2959ae9a2a2b1b85214a9ff80d70db43e2652ff5c6fb4555bce516d8a9e4fc3c82f76ab6dae33aeda23e2c701cf887c432db2e64ac5f61ca5ba57298564b936846da5211810f15c6d86fc4861f1b06a99e76d8392b0128c7bdd87c0fa55591b2a83ec42b9406fe842abaa55d80c1e377a82bcb8b2af638573600e3bc145cbbcf286ad21d9f271904a62121cc70761c828acb03e51a5791d4347c6cc3a372f4cf94652dc60ab471b758a7f63a712f80f7c637f064a20da2bde2fab5b61b94b1b40e8f0aca63baf8552e52ff80b9)
(br 175
(pk 5 15 0x5b51c87154e2e472fd34aed73d8cf2d741b761319911ea21572afb)
(br 165
(pk 8 26 0x3df8a36f2e28c5538b16df94ccafb110bb0e15b9479ee0e395258e0af674e2ba11f08cd9f6d4ff0ff598ee20fa7a1b5cb98aa1590d54752cdec854fb6333ac9cf268e75a6eec118231f53aad2bb6a94f3347d0bc626cb5f6ab29bacf6a976b5dee3307057324d9b29f2994f776276871cf7b53283f8e0653c79bc0ac1f1a79948a310e506bc8ea2a92e46f72b8f7a1539d435884ad08345f54e511089950cd1efb7898f3618bec8b510dda3cfc07652db5da9b295c8be53d1639798624406437b8fbb53273d611bb15ebc1f264ad1f9f)
(br 172
(pk 6 20 0xdf112ef0122946678aa528794c991b9b47e0f111556a73aeaac9b2846e16506c7f38ccb6155bec06da2fa117e2b760390b1356bbde8f43)
(pk 9 27 0x37911555227b5188be337bca65fbec46d42626795698139b57f438cdef55955b6294cf797296ed66a92a442b36278ab0c3cfb6d8389e5d91798dba968f7c52953de54781742ed3e9aaeed9119e7b62bf94fbe20e8c0f28ceffecad0bbcb0ed33ee28327b478be040f68ced29d448887ed73c4f190641e5508c5478a355930cf549553b7cd575562a83817b6e5722fd0cd40576d331eb0f6628a1e26ca063465fbac5561dbe0f017f817198aacf25a9cfc772751487245e770bbf0794a525353686451b292bd1badef045a32a0e84eb4d8092b79cae75031d42a9176b0e9a87151e3e1a32a77e4f21c667a854451e3715f8a4c519661b839873fbde53ed8b6d38f64e7e3aadd62c90e4da73261328d73cb69fc37fb68e347878bf2f94ff6ff7275655dd784c3e5fcf19e6708c90e4c971ef6c2622c4bfe1cdb0765fca31e40b908f11ee4dd44fbb0a42951158a62123d61544c512272de83854a7951e341b8f1a1792b9e6ed0cfed35ae78c3ef7859bdb14d0ab15fee44d1bc646a7873346f708fdfe86ed3e910061edf37c7d5ed4423a930718f58e2eadbf46d0ac0e8ac3ed80f368f38e523))))))
(br 121
(br 155
(pk 9 31 0x872aece7638a8121717d553dadcb7631127b6cfc0363a6c9f760b6368d7a614aafafaaae96bd0e71527b1c8422d39efe651923d447f26db4549fd38d3e955426f55d9e57f149449e229722b7cb76327bde22bf8fe518d96d139d827fe3fada5735f5b4b2a70ff0e7fbabde720cdea796b1ad0e0b2eb948f4702e9a7e4f3fa93c611fd3b228a72f7ab636a60cf4c3369a5a31d2d5bbc866f57bc151bac526c873e138d8be5733c947515d736998c5f6faa4e92a7157bd9f09456224baf491fca235c6d2738c93f889694ae9535fd14a56b31edc577515eecc3a7b4c440ad4edba23ded8435a24b97333d5575b7dd45f0bed60488ab425bf8a33b1e45c33b777e9b27c31c8f6a22eca4472329fa57451a94f6cf15353ade738945edef528cb45d94a8f64affca53abdfa331cf6d47bba68c7b54e5a70fe5519fd48ca2d16c36d5549c66b7f8a346c27e7f2e75b45ca11e308b14db5c5756114a02a13db051e35b89314c6b46bf90e148846e8cc952131a9e3de87304a9ec32ca9927db9a27ab46ca9a3f9abde04ab49e061285c253f68afe3fabb1)
(br 124
(pk 7 19 0xc571fb52c2ff33dee67c644f4ad94998d351b1133c32a57fb293e6403751e1333c2d46dfeba7fa7bd868f268ab9a90e9d9ad55014319bdfac9b35c1344875b466f77bd750d34c601a7b13ad7f75)
(br 160
(pk 8 26 0x46da58d83643bdc974d27a194ca62a377eb9f1b05ed204bdc9e1650487b68df7b93cb9a1c6ca31763717de456b11143e90342e4c0917ddf88ad2f739279e6fe0bafee95f97643f613d7cff0b6298d8722ae782d1b9d4c56d43218bba4e96325dac07fed0dad3514064b8a49e0dc885f4cad09a6a9c974146c7522fb6fb4ce3719f6e93ac31ad1b69c783762ae1e3256c678e1f4864d536cad46b4bdcb8f1cf308b96fbce046b38abd9f5c69b4a570ba3693d6d11db)
(pk 9 27 0x26c94ab4dbdbec4552b35fdc2e74c722b099f8e54dfe3dab8573192918411fca69b72e2ff1fbc8d3c729abe948f1121cc6076c71040b13a863b194cf23d95154943f330a7dd0d4a23d6528ea527b2bed84611d288bfd52d186b2d1e7ddd631bdb6ca3188c6749728a9d9ad6d3c8894d36ff2be51378eb34d60b3e0762a5153aedd82231f8c0ecfdbe14b871d3b26a987e546f9488b3c61ac462ff6785746411466c7fa8b938914ccbf30543154875489b7c6d1aa69cb7ef70881347be430d634f0c7efd675b7c0762a259b288ebe267bd8c877f52322dbe0481b4bfe95167aa1bdccf75ab5762a1be9f29ac16b3e9dbfc4b6947e535b4f29a4f2bed91431e3d4864af9c8550422db77457c1b8d33c2a2e0d62db7bb7c527466de51f4238a7a2a69778763b61154c3a989f6d430b8f3d1bac4faf10b17f86fa1bfdb69eaf94dd67e6b1284aea11e57db5))))
(br 111
(br 124
(pk 9 26 0x6b4cc5ee67a2a68cc29ba911f53626df19ab9bf5e6f8f9a62275c715ccfca2a8df6dbf0fb1d95cdb1802b3bddaf576377b730ad1e4ad9f19cbfbaa7679c72b953dc5de435735feb29ef99e63bc8c69765867eb65b1def15d8c3e2a0bfd6cf09aed8ec46e09f7395d695787ccc99ca4a1d48a2b0ef7055d4d6c3bdd8ed30be4ace69fd9975e1162128c74d5e9bbed5a2ae6b25a29256d462cbfdaa2ae13db1d1b1fd3466159d422d4f2628f0234c4e6cff53352be1a9e1a732c7630871a2e9a00ba9779e5aabf95e28122b85d16bc4f333505ccf7b95c63334d57b0e9b5572cf398c5f4d8c233dacd51e9cf2a1d258f584f21c06f7621a634518f2d367919b38c6affb1ac79d89ad5515de4aa335fc79af2bd3dbe0ffd9bf364c0dc9abd159631b052b93336755fccb7921b2fdc664de52589)
(br 88
(pk 6 22 0x2299c330b9943ed79665f1945a3973d3c7bb698c4457a8e514679bdd8e032789889d5ed894c379f447ab0ff58a206a8bd9503f12d763adacf9ae6ca2cf7ce63d8107f45e5c7bbb)
(br 118
(pk 9 38 0x762bea6083b338f6438cdf5fab9e6749ed2d0f39e64a3faaa9ceea2d10d39be6bd57c38466f4975760b6c41728e112d7b076c3b299c7b6b1b27857d55c99822ca5612d759d9be5725d3b0dceaaa85c95bcfa615cf8a23aa1ba4b116fcbbcfeb48aaf78cccb4e751bf156243846f2aa91dbe43e9209954e8dea95f502f96958473221048f75e1553c08cfe475a5556faa4a5a8cf2e946c5704624c15f09d79f32e1db614e46eb3dbbbd88df9aabd458a89ba4f2e13aced376d08dfc1d4c4aed36313256f66a047b6f4df117d85da6523f989e4d3ca2e63fc6d9f1af91ba8cfc2f387f3c8128c211983f824a4519fa74cd337e2bd94b7e02477bc3e224af2319462890527afecfe3825df60602f6a2de5c84a2c7cb5a4d59e7db6f9f64cd39b1e582b589590d4514bf7d89ba51b61dafb4c55b6f39ad8e02e1d1)
(br 109
(pk 8 31 0x5257f2d4a6d65a6537b3e1bf84fa473de8b14d3d7f35ea31eca8523edb42f383da1254eca6ff3593c048e1f136dbc85114489e6bf8993db667195f5d463dbc8a4a66fc144a4f6840a1450a65db9dbd5fc05e73d9d4f341422e179cf7d63dccb52c170bfcf2cfa12bea9d9acae11a2c8ebf99682b6cdde74f399d3e5c7508b0e631e4afab5ddf90e4bba9ad7f01ea32791eec21eb3c93dd2debb5fe02f73d9a8d9f2b9e7c23dccb6c70a11f448872bcb9465fdaf8f2025b494c48a24d6460376533a691d5daa799482a9491e24d6cb0ba8b2783723db4292890e4727a98a2ebbb5fd2b0296d8ac043e87d6cb40f82b512785d2b61dd6a946de5c57db5fde73fd8a17b9acbb791095d1)
(pk 9 29 0xcb51795998215ab1578e96bd90da9d3a69b1898c8c02891bcc15d7fe35a8b1f0cfa2c995c3daad8dfd24b9dfd4f51466b1523b7c455eb685c3e516394ce958cac6330ce247926524d4636703145b599645b9b7c79928476d298a94495b84c45635608447c576ccb5169e08d458ac974ec95808948e63db454c4c6e1e731af4465b1653a8a22d6f8c6a5f6db3de3316960b17fb3df6a96fdb426633ab2b6f59f516db4db4faccb7b0c6e367c2b339a83f39c598d8f66fb16599cbfd460fb4f0e318c4eafb65e3856f79e3336f98e4cc7eb6d928d7eda32d8e54d4726894c131ca28da8ebc11823caff4565b3e959edb7d2af5726c959edd6f334c256844d89d4ae024f6dcec0fe589b445f3a8b2d464cd78a2ce33b512d7b5331ca607628cf3448affe0ae368af719d245349ed14ec451598e4a79a257193c0895e984b5fc2f3949fe0291d876bedea76af46d52bfa36ae312b3e53094faf78a329abc95bac415a78e9b047d22b18ee6239e232ba6cc15ee79b45a628ccfe179ca26b15f2ebb)))))
(br 91
(br 161
(pk 8 25 0x71b9a533cc6a2c324acf6759bd56153120574d9ba4f6f1aa5be1972671cadf448a86e89ed18f07fdcafc11d2bd1caeed6b91e42197bb0552ff5b5d27b2244fafb71ec458e99c6956d1e134c347486ec3a68d88cfaf2b9a2340d07027bdd95ef6a9511155662636f95e9e8f7f8cff7727ba71763444bf3587c0daf1accc1556af10b3cabeb5b83e519b3cd527595fb4a533273a565bb84f65cc325127a6f7c67d9f8e27d3f1)
(pk 9 28 0x47457bdb0b3e416a8be17dfea77bc1f89574f1d2dd7f2bb189a067644929c49fdf82eb74dd11d474454cf3b2982809f5fe657b15cc16edee20c491495aa34676890868278d42ae53654d9444580e018a475fd6e7952b5565d769d94c6357ab0cf35ae3319c57638b39e32ab846da69815b89402749b1239d5d183e67fb30e56b185c45afd611747a419e9d970f7574eb6a19e4f522fdb464d1718d3595762f8d23b581a5f23d5c476cdb456391dc15aa333aafe9d81f576a8931934947435d66b7bdf75e0697cd181c7405efa2a94483e2daa285eeeb679a2116ae6a77f56b7145c4434af72b81dc5a2a2b31aa2c0dcae2f65979cf54877ac57ed1440a8f639a875c8e6e85f113e9edfeed318eaaadf2c2cad1b719f4ece56bad4fae77e6633da35e318ad220298cffb97516071ac76c27ab7c3e20b9122d7f4257e09e747afeefd5ea9d105da27ba710a9cf6ce6a21bb069cabf8a7b1))
(br 86
(pk 9 33 0x1af346f0ac4def15ea6c17da2474ea6731b4def3e9a8f2803ef09aa457a42e42b32b7aeef11bce027b8932b052947b60acf05651b10089c510ed995ac6865aa5cb15fdbed180a299e193199cf2274e3cab8f66265af68c63ab10a7bc62695a3c0ad5e1976b1659e499f706f9426d69d80bed551e62f6e310ad95e7479e5563eb92a6dfacd411bde1af3b7aeef01628f188572bedc4588dd552defe6b0147c48872665bc8637d7265b56d8f8188d2c8c47d1b67ca61ced7dee07c09c98acb97ed7cea1ce7d40397a40ba6955b7e5cc2102fb6f9d17c44093aad2f793d0d94289c964344ad5a798363aa67513769b7fbec6da0dc13b68bb585f5b9c3129db5d2f74e304eda2375d7b6c277f00936869357008d3187cb2cb7bb28beb2e570b56ef6be752dce1ceaf4d07d2cb17bdee5f85943b2a68befb2dceaf25edadf2719e76b5fdb7c1462a91cd2bad566ba8c098d723a176d9d4d5e72bbade4a51acb094aa64f7262af6d9d5e5de76a328c39e9d30edba3f44260107fadcbde57269d6e5e5a67b659b)
(pk 8 26 0x28d11732248bea68fad1725362f71a0681d6e4dbd3db059596efa9b5e56e395e4a3cf7cd48937c95a6625339af279748823d1ed26866f7041afa09a7cd225a89fef1f09f5ed1554578dc9e5363b614d656570b9314d1cd422752fbdf961108da2c71f35e219e3ee237a6d7bcd889678c1536ed2920f86b3c33eeb9039dbc4af2bbdda3df2be4c1b959d4af6a32019be3e226af799e9b32e19be2ffbf59ee0244b3f29a2344028fb7f130bbdc3312c5872fdf68a9ad85ef758d672e937886a6eec14b3ca5315778ddf8c50e31253da246880b7d1e868a9aa2cf646ad08b2fc5f4f69806ce537b8ce334edb))))))
(br 146
(br 155
(br 118
(br 95
(pk 7 22 0x2293c7e15914e9e61968c6f7d81cee15f4fe10a73e67eec7beb09c54e1118194ee44585759c8524f1984ec3db4062abbf2e0790a52f7015bea378475903a18aed9d62930eaced8c4566dbc8f251bcb9520608b7b99)
(br 119
(pk 8 29 0x1921c0f21b29bcb7e5afe47136d80e1bd5233a367d0847de6bfbe77f959a302995a35b5877d93b7503f2c224c079a11d11a3b7ef9a3028b7e5bdbde6382f95a2df1383f8bdb541545affa3659e6fb21ca20712f6f015ef6fb1264c73e33d96b24654862ac91159b7e5237bc15ec221071611303ef865e5ca2e4572de860cee31c522ecb5593c66f05e15af8a32a55c3c918c8f3b67e5bc4667a14a4b4637fb8144f66f42075dedf6395c37f7ef2e28e7ce4ee747b078ebdda328f6879ed69a18e98bdca24ac6f79c2ebb2a111d154f)
(pk 9 28 0xd1dbd59190e4f7ef1ef6168bce30aefac1b144ef6868fa759d3da12de5f2a72b1ceb087446adedcd7f6da65c2d191dda0efbe501b610c889bc270a217450d65776034e7817037b1d41c03eb0de6f472e8686df39e7a97094a03672ee154b9273c2709a8badbede8145742819a91d1877abb2961b846fed28b10d2baca572f7431cc286ed950689bde0d5cdaa04acb94901596df65230fe15b7a2884a4ed0d09c98f739a568c842f5211a790b8e52bb545c275c19d6f728ddc63956d806a2aca18694b95a34dad5279a3192be79ea5327688bde794297ee4ede111879ee3119fd93c3aabe3a4f5bc61df77b32cf65cd7f0dc3222474d450b8ea064f79072eb793ca24b50c193784e9b40f28abe833ea10397224e73a138a28e9a709310a1d14f74f15fdec2837afcea8aacadaf2f526f88b0cce9d24c140eccf04536f8c7422daf4af836438a848c5491e565b52b02ef5cc748c1b6c228ca285896d42b1c647b0365a15f2354f586ff7ca00e8b86d1efb4f39c2f6543aab222e1d08cfbcc6c8db99aff9c053cf3275935b5ce6ed15db3f)))
(br 109
(br 140
(pk 7 20 0x18996335142baacc9e220eff296fe2bd4ec3f768ebde42ffadabaf703bb86f01e3627cec9701cee5203e1294f3149da155c6207eb0af948a3085de96642a10a337f4ad3b7b01cf60acf6a24adfe5cb9bf67c5866457c5de5c27198af4a2d5c267b9d90a584f7ce603c5758a38f)
(pk 9 31 0x6bd292f6e168d9419ff1d77e3da1ced3316f7b316579e3359be99e4f13c3d9f1efddc8a5766b822dec5203eb3ac52ea3af5ddaf708f842b015b9aeca2033952a3c5575ddad333def6f0706f292bbf53b3cde5d9f07bfd94faf73ca94f61d3ecf3dab692d3e9731b84e476a93db64380c2ea66209eccf7377856ba0f67dcaed6104c0faeb6ae8eb5f288562c94d2b37a2352bad94b7eb8fc585d4518460eee5d951eecab9ebfb46d31469a159969a46226f2de75e5c67aded19a329773914bef32029ee7be8e6d0dfd612b7b9bc05117b2156f4bd25cc5d63bd29e4e7fc3792b7d07b3e149ecc59f0acf19eea5ce628cfaf75d9e43bd67e650ef8dd6db03822de739e02737ebade0f6980aa967c63d611ff8fd25e5ee7b391907b37856623f67dff35af4dcf847b0764f5dbadeeefc7b1167d452a8442bbb460f59a946be8846eea50c83d0bb59f5d7974c80a119f9f4baf6213daea56289eca842bba125cf2bbbf9e5dfb1e0381badb787))
(br 121
(pk 8 29 0x29d4a8444a6d5470146aee78c9b3eeb1f8236b8e9b295d5fe14f0bce78d4452f8de4a77094daa9b6dd167b1c2236a7b3ca6d66ebf7a3cf79b4921ca679e66454f15c89e39dc29e303033e3529dc2b0b80d6f1333d66caca59b53dd295ef3db468a03ed1ec77263cbbf21c9e572945c7ba928bc60bc2a3ca9d19e33d93189efb69c3d931ee3c86eb93c63f539763c6bc247e8c6bd61463fb596ec9ce00a4d4451a92cd36cf75939c0d93032ef45fa0ad1da601c52ed2b145371e4dc300c872162014066222c02a782b11e73ab95)
(br 104
(pk 4 10 0xaadef73dce85522d0acd95a3dd603)
(br 106
(pk 9 29 0x1ae32badda473aba6af7245dc643846119afd678cccb7fbb29d08e36839522e2fb475deed34d1368ccf245afeeb2def74759725c871910eefdf65370b29ee0e23999477cff0d7f19e37aa8b7da6860ee1478874603d164190b2a76e17fa194acc073add758fcd44e05e82b1c27725bd4e217683a76ba6a212894b4e43b115e8fc88e7cb8745143b28d5092e333929c511b5556fb4771847da475d356be89158b799988660eba861702ea2872c267bdd1e54220ba9d5acb0768d1b4d181c2e54ad728a9e3c63693a3271a73bcb853dfcc9c92e0735c420ebadf1fbb465a59926746b37bdbc891708d3c8df398efca5ae1490759b4699b7b7321ca54f08d2b797739e38afb2888642e6b807f7e56c4edfb05a270ac959d68b1c84fc26bc78736f2795b6842e11fa7667b469e0ad16ed333508ca308fdc1d332de515fd3dc98fce627a36523844eca070e91bfca6f72df1eed0cecb8be139d9aeb91b39eb3dff608fc65153acc5f68d94d7145bd5451cd4cafac51ed4ec512a11c78a3db9c51b9cff417276277ebedd68785)
(br 107
(pk 6 15 0xe8745cbedf2b9e51e6785fbf659e303108248ab78c8f2334c8bbd4d7f479f4d5140617138f181bd83b6f2be03116b3)
(pk 9 31 0x1454a11bdada1527e9d88b7c8d459e596acda33cc32a5150abebdccf350fe2806da4e38060b95db0fc6f11c2e514adbec4a2c11a3eb9ecda4bfc13953df7cbbc972bd38573d95310a91fcf3ec7885429b3c74a03152ef25cf259043e325cf2cacd7517b8c2d368b1cd4f63ed0b5dbe6acad97e795e9cf18192b0714e8f2da51019f8ae3b2b164b68b27d154792e9591fffe5cca85b993ccbbd0b857474eacbcb8872d0ad32cf99453ef59f2a15074e7564270140ca90166c5394f4a425544858f16f09ceab217479e596df21cae6798e8e68c569a46e11ed1f0633e7bf1b281cf7b3ef2438347bd5747d3a29514618ca073dd3ed844cc47da0ef6b6dbe2317c2e1399e43b2b3e7d8f60503b0bb6dbe11571547b290f4e4f564649dbe84f6d85c0f1b5fcf22fb5f1565fb85406acb502e11e584f3b4508c22d9f8505bb6fb0affc1829127bdc2e2af6b690ed1b45f07688b208488abd9445107452bb554d9f4b884a73a2f856524cf3ebdcd59f0e952383befbe21cb08818977be516d01d39f5945c0316f223b4ecb45b10d40ecdc85472d5aa378645f1d6bb1dee33cfca54ad1e83eb)))))))
(br 159
(br 140
(pk 9 33 0x1380ff88abc5e072c25490c4eaf658bccf0ea1d369c19f70a25e3f68d0dee424ac8dc7bfd9cba94d5668a54478ad3b9cc5278d610e5c238535baad1e357d3a647e2915410ee5188e7d3b7cfa60af70dd5e4642eb982a284632df7b9f44d38d5a1bffa80c15a5a5399e8f7bede9b2140e86d5fd36f73ea888e78af8c445974e46516a2f7ab5491e307b3739837838c38ddca478d5f3f0478e15a1bc662dea6eda1f91f0ab37ba6c958a42931b6a8b3e923de2b5f89d918562257213ca5e92e29013e9881594db4a3fe6398bfce0b7f3b81da74a478234e2a95f29fc6ad072deba033e9aef9fe8fbf9beb8e5781ecc28cffce5290a37913a4b2b217b9f4d7e7355a18eb4cc4d5150da79c1ca7f19e7ff2a1de688a2b2da68f1dd5aff45151592e02130a8e5cafa0cfa0e453fe11f3d8512cc1c466be95a767726997b914ffd76a81da1b56f3f2be699dd6d3165aa566cf9e42b0395f7b9795a077d07e0c7d861515f07ba19aebcb87cad03afc46fea57c7bb68c15eea2d521709c6fde5d1cf14686d564b0b3eff4cc78d)
(br 105
(br 106
(pk 8 24 0x19e55d38883c274cb2d14bf01fde419526fd18bca708eb5a9e38609db54e1f3ca15ce65fa1bc628c15a888ffcaff70466b4ef3f12a432340762166d6b8f8397799af5a3cc6f09e37bb91458de32a57fada7256c29c35654ad78e9c6fd5a46294bd70bdd4a038d24a656b14ec14872e03d3f9dee3e92f2ebfc6c79c6e86f755f3980e9594ee4c38e98b85ee033208d87071d439ce52ff961294c4e1994ec476d4100251bc944d729516e1153f)
(br 118
(pk 8 18 0xd1aac19f71e7a52a4b9e72f1f69c7c1e5141a296dab1f8a808bf442a2f55a82b2c46155588ca215bb9d4147c1ca71f917dc33ab28b2a2f03c2807378641e334500ecceaca77d0ccfc192f2a874d1f717a8b0ccc8542b8eabbb0a98f4eab0e5cafbd80f8821e03a21478e4667c64abbb36cde2f15039eda88a320f15182dd977a67b0de7b513462b6f229f81ccfe59a3079791)
(pk 9 30 0x2b75e3155ee15937324b451a1435c9affe397faac51bd84c55a6020745434ac531511b4c0edef7baa4dea7350f64cfc2de9b0aeeb94296f231bc7e6a290aa564412b5330569a2aa42b1a2579cbaac5215e83bdd366bc239150bbfd56378a47e857971f52bd1228fae4ab07538fd45e718845ce7c3a2317c234e54fba6cfa19c73c61586ba076f7a29746472a90ca2e7d0637b5cd4ff3f4e7138a50cc8ebc874331e6caf07353ebdc0748b34634d756fbc51ff2dea60d2dbe33f698c71d5b49765a2b14a197e9b7bb6fcc5fed1245bc64ad4b9f13b3e97e4df8c040f8ef724590b7f01c694cbf857fe0acff84f1abc57d17354a9b50cfaf2e57a56ff1ff9c5152bcbada28cfa7fa5607caca555915a8de1398f0cf3c6d3ebddfeb6945c295138de32fcf702abdfe832190c7466024cc4d1d3cda55950abeb91f1788a13798cf5f80bcf03b09d0ead178338531011aad36d516a5538bcf70c2ff790c688a8709c64a7219331d7e37fb8193d85ef2a52617b52084e861bf45e5ce4a8e46f064562af2e7bc292b1ef8ef64cdbee878f3151ec5f8e6a1582ba903cd454fa23e300a0e5a69deeabbb)))
(br 95
(pk 8 23 0x176c3d69519bc652a1464cf2ef46158a56bb8ad2ad7a90bf6d01f5af6acb2c792fc57dec668317adacb1bc880786d531dc8a57fc292a9fd576bc5b57604c7833fdedaa6fc3154a69ce2714a529563aa5dcaf96d42f11f9ed76ba748606fd7e06dcdec53b63fe944607e14a31facc0fd98fd71a1b4a4f19fee66413bd8879615b463cc88b9d790ef19a3a61e2f6b94a7b179503d5a1f7e9054c63bdf9c14c32188b1d110194d5f76295caa5e311bce15e265d9838cf09d5252856f2e4aca62ab6d58cf8514996f1a688cc9e72f77a7)
(br 104
(pk 2 1 0xa6cb)
(br 182
(pk 7 17 0x1748c234e2f150a945e3e8ecd5f3cef976de6566147b44ba4422df3a490ca90e8f33da34ecf9dc83539f43432d1479dc6128dc8f3ff36277253952e9cff529edacfbfc4d1506d71c8d3b8fc5e74a74181c3574ee522adec146afa8fe076dfbc9ddae29ad)
(br 100
(br 188
(pk 8 24 0xde932181c55316580e75b9a6c07f706e972cc55a62ca76c398afe3af66d91a3ee80f562fdf4deb0f5a57c51bfee8aa0c66f770a6ca5ff4784c8c8dedab4270c871479ab0a8c49a0d0dd249d8c6da796e6d397a5c6cfab56d61c46f2fc4a5154da1594d36233147d161fe337b8685d96ad03d972ba3c9a1a28369f4df1d0bab57f7f9f57e03a5c7c0de76b485c3495c62ca364b95c5183c2a8fe1fe96fe2fc1d8f2b692fa211d30ff1edb34f7c6d9841c1b84e8f12f7f5314c06d5b6954592e8f564442a7913b6d718a39b42ba7)
(pk 9 21 0x321d5a02a1b7d47b8dc864da3c9ac25de2dfbc8397087b3531d7b558397070aeb088755bd89cb8584e90fbea0def45f52b5ebc607036872ee928656e90f895f7f89acfb6ca68d81ccf8310ecb2bf743a54b780a831503f10751e23ba1e488cca6b6a18ebfc539da3c9aef1fe76ac7c5d2afa0f8a8ebd8aaebfc98051d5f96f7d0f5b796feb4223af30e89cf3c75872ff4413c36a99e0f8bf2a99292ff479fe2a447b530a8145f87e36cf9dc766855a30f01c9dc6d5c7a607d447f7f8be7b2a4884d4c8d8ac7407974e21c9ad30b9dd9fa70d0c8795fb2b2a03dc61354deeda7b8894ceecfa0d52f186acf2c8dabf90e8da285d6d1fd719e40a0a83b3eb680a3e971ec0e276559f7f94c2af6b783e9c529dceb7d5a68da4bda48db5a1d597b8c7b69dfc539d07c32948d8b2b9e8dab4944a765c17b68eb2c2bd1d5cf6a90ead1ec7396fc3eb48dcb7c7adde4cbf99b1136bfc995614e69d2149cb94a1e8f3473699ef7a710a071f8309cbbc9c507bea1da916fc5bf13abcb73a6e77d268277d7b098d3dddca3))
(pk 7 32 0x2b3b8e7d5d0380c35e9cbf1e61e5281e1bc60332dba8f773888f3dee8fa72c2ff45770d3881dfea74dacdae3f07de3ba7b8d22c7933881df72d0a4609d56528f9e65714685a75fceee14da3cf24d43208383e3bae0fac253ffbdc32430f32c0fb6111dbaad2fd148c23f786e883a34a7d107bdea5a938a9c51abcafbabf94d1e071141aa4fa1a2f0cb5dec478f95)))))))
(br 153
(pk 8 27 0x7218d5accfa0368dc69d1e53b50361e1d1a9b75853c3cb5fc8e3eceb118a1fdc44a9d0ecf0353f9944869c9136d1ca7a561daa539eaf3a9422df6aacbc321ac22f8f3ccdd3ae5a7621d3a1c6fcedaa8dfb8b69fae83c9975bec7bf08b2c1ee226ba1aeb2df129b4b9ee6a9a0e6f91ceab2e2f623f6db544b843f231de1a3cf33da0d74f511d123414bb8ca68f60d0726658689cb6cdeb8d5ae9bbb16f4322d57588771a69ef07cb4da24cbd757)
(br 161
(br 123
(pk 9 30 0x174173a1bbd4d1c3152e62f5d138c4e02f66e756a176a3c12b1a468f3129e58273b8f553569d42ae5a3cc59e0d3c91dda8f2e5f2d7389a1390c77038bddce5cebaaa84e755b72e85968f2bd03b0d348e2f0a89d0a3c0ff8f2e17a3c6679c2679193bff4da15d94cf68f851d41f1963ecf427b7ba6c6f17a3c426795c70bbda4a1af0b69d578deb48fccf3ca68f86afe628521c54a7dde08c36e5c855a1706cecbf6dfb0e4398afe5be17a0f9bc1947bce7e038df8e7911e695e5624385ea755268c68bd56f776b2c05368f04ac7d536908c69e45e65655360e1fdd9fb5e1097e74878556e8837ec5a489159187f8e772ecd80aec54c4a7aa0ea168afe025cedb3caa5345efb431089cc5961b08c74429a471d1f7f8bc479b3bfaf07d4c5475896aab857dd3d85d52857d84e9b3469dfe8f23afe4689df)
(br 119
(pk 8 26 0x1c4c404ae835d67c2e13efa196f3a4daa528ccf819e662020cbd9effe6f94c573a678f65a4a0eadc8f772ba0e37dc81dc4c15eed5433c7f60317f68b2e13ae786e8657065eddabae4720e09e3c64583735daae2d310bb6de5e950adcd1eab7f86ffc62d249cf7b3c62701b5840c43b052b5a2cf7b9518a5c57056075d78d5686ed2ad828a94bfe8f14926aba18ec294acf723c95c1e8f78c8edf531492b0de065e4550dbe3c85a2aae8f01cb0c2bc69b5fee452a22ba5de71f07c1ede77dca3c52071dcb2ad3566ff479450a3bfab154780988a3437bb92972c678f92e2903bbaec3c88cd178aa62fb3d475eecb07bc604676bf9d5f6270799e1b9dc553cc5e07e5c332d1c9a7b1cffbc679bde6d5790eea1)
(br 111
(pk 8 27 0x2110e384f0dd65314c88f3195d7681e5443351e42916adf6ee559dde1af394a28a95cf7123daad96f211818a50a46f18de5721dda2ab30c99e53739bac197bbadda5312bdf06d5f2ac72e2bf342a44627714e17fc43c7bce3e0fbc6eb3d9e30f10f11ecae8f3a211a0d9fec4065181ef3b84469928b8f3dcd8cb6f98c329a69fa46e1a68370a0dfb2d2f242cd8ea5744290acae5326db4f7b665a6c35ee8fbb)
(pk 9 28 0x21c64ae79df0c90eb7e878e5fdb0d9805537f8a62aa18d56a3ccad368340ab6904a59da3c880521c5533d74a633f8c29beb963ee45733d75527b3b9992e0d3782df99e412fef2e407e23ce1c527f47266534d9fd52e11948fe8846641e65527627238f8446e68c68bc9dff9c5dc1a0e4e307ca20ff9d3395837cb0874a3e1a8aaa8bd56073d4aaa4f6fe92848316f3303bce26ccde7293af6e8ae9db2d75090b9f17837ff1740742ab8f973bbf378af0c9b0de855e62a93967d150e14a3e851e15eeb46ff72865d072a5d3b9c4a6334377e627711a36856b0f6937322167de703aa5e31bdc51596efc118f9497faba1a64eeed291cbd9d2e5c2eda48e0341b3d72ead457f8efda339a62bf95e241388676d17156a6e73d51e3acb6f969992ef77eed21c7ad786c85214f61bcdad1f75d83df6eb))))
(br 123
(pk 7 22 0x538fa4daf298cd0eca7cb54bc6840da1b2ca6de80ae14707f6d1e03da50a8f2e7219d79f4edb13619f71c051fabd76e1d1153440468688f99ed183fe323015521a995d8fcfa7bba5d9b169150cb5f015dceaf1f08c569d947e995d9eda8d7ac28a183)
(br 119
(pk 9 32 0x2debb9a652e5c821fc0afb07b2dc9d4a619e996579e69ed76d4397defa81dc37914814da4ee8f3dbf61965c0bdf9695fd1b2e70119fa64dd7f443ceaa18440b4f7c184a74b65c7f0dc2b013dbc83d73c9ba2d7a5cdf66fac314f54519341d0a0151c517def8d181de532f18a37f956f6853c68e4652f9732ca4cb39db3bfd3171dc20bc8a69769997aa3d811e75f07f15ebc94b9686db173561415efb92941d8a314aed610bf8ba36f2e73428575479865de025fd2e65f9c519df94a3c22f607149f19dfe98051e246aa5713cdfedf61de747ae9d0c79a31e6a92048882b231f3fdc81c0da0a669ed0afb7e81cee3206fa93bcd0cbec1b3dbfce4839441719b4cf9f46f3d81f6ccb0f2d222f793504f7ebefd01474930b2df76f32c46397d798ff01b7453b44cdaf02f354c17f1934fa798647da942aec0e3ef8d1c9d96f7b30e0e995de99a34d42aa5369d03eea1)
(pk 8 22 0x41a29060596014e72154a1acb5d8a4eb6ee82920374068a8371659abb6a5d47945aed1e059e1d7b7588708547dd454191c047d333466ff655fe2445fd752de3fc6a611f59707e2868aaed94467b54cd3aa1112f391ca2bb4781ce5c434f6cadb01459a9986fb074b9973bdefb7590edb7f9d512d7acbd53a4a887c99ab1d14629198affbc9bfed51e436db3ab5e9498a6dade510f8ac53523b851e991d61539db6e242e53d8a4878c789678ceac3618468f1d43c6aafb6ee875c49a860c4da175dd9f8a80ade5152b2d7d837e28f5d9ed75b647860ddb70607d34fda67b5fe242a86fb29ea851a1485c8041c0fedb5657d)))))))
(br 166
(br 155
(pk 8 31 0xfca41a2a0b93dbef1d4dcb9ac85d67583b35190ed4b97049d796633f7bc2a759abdcfd9e63e09e775a561fe5b70a5444615e9c2898cd66a576564add794b77490cb2c9eefc230badc68340a0d033f06912ea9ddfb1c053505c0dd65419f7bd90ca74c90e511d281a3f75bdddf90a8b6e64ac2e99b7cf88f1d52812cb1157c1a3972c2a73529419b7ca28ec211f7996b763378ea5fd8c981b9f9e6d768c856f068c95cd41a5427b992b2888cebdf10a94b71ab7e5282bacae516ba68890a95ef32951705d963c4ae9ffc0dfd2a8bf72b85cd43a633f157bd1e29770117950e770714a0b83adad71d15cacf89a3c7e2947)
(br 161
(pk 8 30 0x1bb3c45719738def75b415b970c8d3ccb9d1e22b7b3e378377492929b5fe63952cbf8c7bcb678575c2a6603a38875ccb97df4f23cb7af5735fec438372af48c6d7863ba36b73595ce8156782fafd72e69e3bb18f7ee0dfa4d7863d5d3746ba7999ddfbe7779dcadda0c63776bce5cb8d29579d3beeef4791ef62a773ce57984662ac742f4af52429678614f15cb24206ee92f63d979d6afbf89e2efbb73f)
(pk 9 28 0x1787e2a1daf5c602471995f5a3794446bfdd2dc7eba34b7568cc8ebf8a311b3e37bac52ffab2dc87ec1fbd86e50a96e2a799963eba3de53f860da51be3ea5830cf7b65abc859f3ebfc7b438e80af712e55ef239ff4b4e5294aa70d20ae8bdff32512dee9fb0efe94345f947eff28c84ba663d6bca52947bb9be02f715e8a96e2a292887d5ecf29d1c660d7d07021c62b639dc8db82cf94bce43afe7f971bbd28cf1f9462f1f4aa3cf60c8bc18cbd9f3e8c9fa3c2b482fad56566fd9f5163a3798c8f3f436b054a54b31f3c6d5fe1bddc63876e0187c61c6823a3fb723854cc2a6f1eecde34c944ae77bacac5188da352b5d568307e9cb73b94ef43bab5965cd69318aa234108b23ecde78eb7db091c171dd9e208dcf19df4c7dad29c4591ebc08b55b7d04bc63330cf7728c1ca9197ae3cca8cda31e76e02995d98a5eefa178b8ad7d2b4aacd0ee95e8643aec1932ee748a57f7fab54a7b232fe173f2a508d4f)))
(br 170
(pk 9 30 0x1947731d4452eee731dfcf0b3e71ad48cc15da4abb73dcd2cba9232b35653d9fc332beb03eb721ba94479a1c0903b3f0cabfc6149a7073c64d1f7d268f35f66265dd696ab46c14d9ec9a0f744e1f9329d1c28bce270fdddaf4a4abcd55aa77095deeb72a5bf68cf5656f256071bc553dbad0def17f5c09df4aed7131a17def2f1bfae1b2b244ca69869788dd7db88725e680bb4b73ea15ee9b1f08c33c0ec8c1c678145eeb5d73984fa4ba5434521191d575908fb5ee992bedc1f21f85dcedcf80cbb85f1dd0b4deecf80bb784a5e32afacfa193a499ed5431bd96cade5d6f7b9f5447cab5160edbd60a6c10e21d2f45bb5e307fa6148c99708efef8e3a9dc5f1180aef075e94d91b4d9f01e7303e2bf38eee1212a0db8c1555a1c374365855c284cffb9c3364dbdda6af429d45482dcf2bb7085aba2d1b17a9c05a6e9ca144ce333c97ca6a312d8ddba2bd84b7544c3ed32ac56475dd73f63)
(br 182
(pk 9 29 0x69d77ecfa36bcf0bbde17d9e3b874fc7c9b1b568cdaa1ddf076df4c6fcd7d10e3d82fdbdd4511b5434b8e196ff6cf91b6367e7f8bd1b4102fdb8cdf64b446413f7586f1f3bb3f45b182deb55643973773a7a285cee0bef8aa6b17dafa6a720a19e4093adfc1a1f74c82ff2a6367c9aeea714a181275221dd8ead1651fd22f1df4c0959a28f64536b209685de71d6fcd41088cf27b5cfac6f7358b359024ea21c33c9eef34b9813afa6c1c56419fa6f7563d953ebfc84349a4655db90407d51bcac911dfecb786c657353ce515917c549e0efb450b88b730d5fd3604b3e3f2ba38eeca1560ee6cc99e379ada6f1b5e9491714aa43f9d1d5a6c65ba7865af58a2adf14b4c7c752f8d38bd21504937548e7e31d64b74d6abe852d54d3fa953fc51a36f6473a53cfa1fa71947ccb4e3335b2b4d9f41c7b4d5b818c6347707eee7568cfa235985c823bc6ca40e9b4d67cd60cac8fd6ecade75986b461fc79ec77d3358ea54fa9bba27)
(br 190
(pk 9 30 0x18cce1f3d85de5dc2850adfe6a4332a1cdab13bec5eeb07b4be98cd1e86670ac54ea43b18e9218a9ceb69051b19d0e790bdb9f82fabd8f5c21b1bd85ca2e3609e699dc22342bcea502733a567bff0ae9cff19c17b70c736ad5ea73f52ef40055bca31f9a2a2f339fef66adbbe8673f7dbad7f0ba284eaf21d4b590e92275bd9a0c8f1045f37fa4d5ef3cafe3368d0c2eb3b711dd0f6270c8beeb42856ac8272ab7031745eacb2a2a0d8ccea70717f8aa5551b2b4ec0e45ed46df6750bebd06d734ee95f5906cb7865bf55665d1f0b8d0524bfbc9f99e37ade3ef717acc5506bad30a80bcd15a95a642b192b1f4c8be8b0518f8196f33bd807593a433cfdda5cc971541b1b8cf410feb2d55b50afb79e21e19e534af330bafe69ef866678eb3db8f61a1f7699d0657c559839316e34549779edf5bc260642825742efb7bcb98be1dca0fc559afea535c7f5e4d6fb5cbc9acf3e89a76b2ae07c57673184f0aa547)
(pk 9 34 0x68e8f2a97586103e90a8cb20d2f216b9f953e325df6ad0ff2c3b143baa79f0a1475f332dd0a870b87e8b7f084fd1c3fba0dd040fb7d967e171991d061dba9dcd8376a9059e1f8b243b5ebc3a1a4499360189bcb2151d147d593f15fb32e8cdec1a3dff9505d6138287c6e1e6beb4f797f1ff4e987fe5cb7ab20b9facdee7d146e97857cfdbeac949c169415217b0adee1f5d0d08cc84cfdc22fdc257c6f429a9eadf6abeab246dbf5e861672c7426676e1fe7ed1932e63f851c321cff293dedcffa9418bc3f6a7fe9b5443ac2a556854456eaf410feb257905595bdd774f07596d37bc8e190e9142bbd38117bcb9bc84f8295e5525c5f0829e2fae7addeb8c2d773a8e96425eded2ac969df19a36471dc66df0de14d7cb3dcd11dd394777ba594a5151fccf5d51773d9e42f8a44f333d836fe190cdd5d61b8988bd274268dbac16614ea387747df3f01b0a29025f6d54346dd67e263a1b90a8e15df21c445623cd9f408f48d069d165bfa60fddc2b195dcacd29435bfef67))))))))))
(br 186
(br 141
(br 145
(pk 9 26 0x5a6aa41e06df5c59596fd7b89f360a9c87b2a6f54b05560f0ccd937c217cd117142db068950d8c9aca6adb01486286a9abbb04f616e3f621bdbde1bb2c744fc49a98d36a9d713c0b1a2f1cb50bd986a9b390b118326a1a72070bf5e8a5a6f604844de26e6be896fbb2cfdf784596bf9c812e96991f2496b4c8e9a5fdf4a8695e05a3268389a04a44dabd3ead6492b011ce9a6c49a37705f4711bcf6a97e1623e59351244530d699a30bc13f4e45fb46af44dfc04fa221730e32853c4d0dd3242fd3bbcf448085cbf19a7d0d960ca250cb6c97ea2eace78d1e980873a6d18beaf4301bf9dc163377e27916568a9cf12ef80b862fe2b2cf5212db7c9a8764ed807a9478aafeb326be9c84f7d89212da73d88eabf82c0b190e46628e7dc4a1555c31c9493416fa45078bd09dd8c014bf7b1cc4ebdd2764ec6fd874488c8e99c90c939ee49cfaf01ff4d77732f896689238b8c8948dccb23bd4e2c93a2aba62d1552323bf4f69961c322a169cb54a7b66dc51dcfa59f1117e99ed51d25212e37f097ec705070893ee37d89e1b9afe99e59dfc7ececcf5cbbee944fe96b99675891e22770cb2b4565acc1e9fa7)
(br 140
(pk 8 24 0x1dc64ef94eb756b8cd6bfbed0c5f578684d354e0d3f623122138a19eee1a8b4a13791bf57a602110aa9b5e6b3a8ccf54ede376afe26eb1f86a2b55369f069169c7e136f98bb96c121331471afe5b1646235a306978308a34535a762c9fbb74c3f67ade6a2f909bf5e224f809f536dc422faa596e6ea767aaade5c95a3d921eee92daa9d80989e77c5e39a7082e4a5063a1c8b4f86e1c8b4fbba363adf4ec05363ba3d78fc154221af1d33c3a527759db879bb8f63ef4a14f34e1917896844336b608dd17436cad9f43b305d1cf1d2732bf844fec25d3edfcb32659c18fabf2ccafbbee1e76648b3053c97ecb6a85d7300a5f9534f247e2f1a9e04a9625a3abcfb964debafe25910dc84ed9afb599ce5)
(br 165
(br 171
(pk 6 15 0xb37eb103b17f56bec3d54e5be1cc579116cdc2d56f9294e61f54746f7c9ac2b4c79134729d3e33cfac9356fa6cd7ca73b621b7)
(br 99
(pk 8 27 0x12f76b8c96a203b12de41472a5289494eaab07b492dee92557cb97664b3caca91792d0967d369e6b323ade33a0a3790a6e65107231556fee6332f8462f97e7519725cb3627d4f709b1d72e3f9826c6761dfc5597258c2d74ed4576f20ea9dc8de4b7692237c814f19c81cf2d42912cbe075bc8ed7eb3ad52267cf8895f202ade139b31b7c0e770db73e4c48ef9bac5ba760be831d4d05315bc4cbddb8e4a0a74994156c5f8ecd81f827d1e51cf9a7195eaa2bdec9133ca829368e02b85f2a7311f42b3cb8e798d3b59721d52a0ae5663e91efd598257b975b292cd536b71f287df9d635faf9b73134ed4e7d3fdb)
(pk 9 36 0x391e3336f93116aabcdf3a630bf3a8df6f95824717c876f3f38fc91f76725b039f4df0f41cd855bd9f9dd06f9231ee17743a632d81c2eca37bad25089b17216a6fb11f3363bf9b0b42cb6429b474c67d5d3ea136fd54535d8959f1bcd447b34b1cb296c056a8dea1a3c0e3ea5ce32efd6313389bee27e330b32a591c4b5b087473b365daa8b30b25aa574ee425b1d396b14f921a59f4b6073926e0c1e1aba27b616d141a4d1cbf0e66f6c262e05d5403e6ca6f26a42292ef1170aab8202d1ce8d5ec23f9a79975cab18a88458fa81b56f6da285ad36096e9c4318d38b88c2e3e203b9a714c9bac476e6273df55a114177343b23897a4729f5de23971a5ae91f542ad8b63ea436e2796c766c172dac21f516d4e968a36e8fdb37dd4df3f51f527ca92deda145bb712cfe173917e4b426a9d538b44711d3c9f7ea1b6ceb20e6fe40b9cf11cbbb69627939e4cfca9d7219d1bf674ef33b)))
(br 170
(br 105
(pk 7 25 0x773f75b28c25f9e6b7adc19ab12ea45e836306d4e7d939e25949cb185d4e4cfb06ff4b765db0962f5bd0617916312c3315fa1722b56d9ccd84b630b4d5b65b65392df85f4358a114b7e899529ca2ab5b8bd5e873b10cbf0b4fd0a0fe28dc2962391645e78c77d3b3c92d151dcc6966a74724b43038a96ee9c2db01ff4c6df5bcd)
(br 95
(pk 6 17 0x1976c325b256b481dd2f7090f01f734cbad9441232563ddd89fcf94ee5889f7726b6ceebb42a2f970a9361e05c19ddae3f53fe90ce8c40e5e6d9369fb7)
(pk 9 32 0x24830b8cc0bbaa78ab7abcfaca715499eca7d4d05b18c6553b4a9635d0ad39f5977c8a63863189eb957f2132b0ee6218edbc6614a737b4ec4fcd59b11066f46e57ef944ea022f37b94df17f1153c4fb6e010af14b630047bdf7970ad5eb79fb5cf503a0d74e41ead2a9745c665d71154e40e1fbab5d5a3a44b63c6322ba93d24fccf0fead356f26a5a230de0ef768c070cc19c80fae54e7c06d8ab30fca80b2add0b20768c555d225bdee2a720d92c6f3d47fbd2dcbc4b76a6ad931178916e8ded725a68967463ab21c2e335696d070c4b4183cb728f11503ad21f912d8eab7e42a457501ea4660bb587e4cb64bbcf797fd174aaa45e45de95202a6ab496e133d7445661e5102ff40f5b3dddcd8ce34249f1fb7d82cab7078b21a624b53ed9c4ee139b7d8be333f256cf9dedcfac1151ee6d7096d66af0fc964417db96c5f33c1b579f409ad0feded18076360accf5579f466224bca31dd9bf0c63f918c3dae258d1e78992e37198e92963f8ebbe3948b4da60a395bf6568b4b63acecab258384c3fa5d9b102c23752dfe8163fdbeb)))
(br 152
(pk 5 19 0x2b669f5ad5317db5c96f910ad9d5829b5d63f10e150b2d932b7f466a7)
(br 175
(pk 9 29 0xe4726fa6d7bc0545c26b4ec4def96cc430b9ab37ede1cb105912aa63df93037150a58bb4df0b0c2e56f1bee75c72c64cdf4b1fc121081c996d3bd37d82617f103cd9c74d0a01e6c6e4b26c8937be795549b16b84a65b3b84da6df7221fec058fd8cd6476f80a6d5d92d88e4594e9e282ac6ad4568c5e0b219b5daaa7911148129879cd8be30adeab47bfc2fca225cced8a3a74cf26b29a36ab184b994555178c8d3265311297ccfc3331c290ed89ddf61a9ddb8e13f245bdd5aed6f9c8c6c5368884d2daefbeb098e5c3be4b7d88ab4436ed79af90fda8f1aec7e02af7c9a82ca4739253c53c81fcdb6e74ae33c8820789068a86d368e3c4299e12d9c8446f4183845c6142a3f539b1c4e201b75da14a67f365b7c81cd4eeaaa6914224d55479dd5686e12a1aa702d5ea71164b90066d0cee5fab4354e6a853929bca39e9e31b88fcedb74ed76790b5f65308e9adf7dc1b5d9434eebb1fa15d6b743298592d4e0122f935d5)
(pk 8 32 0x1894cb61aca049369f057f4e5c5760742628ab32fc2e19088112ddc4b1a86af08aefe8e4eed416f901e72bfacfa416075338e0a791c07b0e9b1dc2dae083afd7a7734ab59fc819a7832acfa84f3df2b362fb7210d39160aec0b76b5cea022ac117ae8d4f98733ad0842a814dacdf6ed6b82df23323d69189b059ef6222115d4f135c8d02f5c6b4bad45261321eb38ef87e06c7f56c61a87a4a0a1a788b046f55b7df62677ec66229b7)))))))
(br 153
(br 139
(br 140
(pk 8 35 0x16fa3328a32edf7bbb495bbb0536aaae35fcfa6aeb579ade3146830d599c80a3caa92d6e6d73ebe60a25e7a289de3e65da6a04a2b0536b32aae437e4c19b7bac55a8e51dd160cd5451a28a1da7bc66b4f88c4f06a3dd6832f7b0dfaf67ceaf19ac95a3c5f656d54fa188b7313fda727b3e8e89f02d74d88cd7fc4cc796d94e51c0de95544ab741aeaccd18be1bbb5550157b5c35ee7d4da891d82233d948392928a7d6ef191c26353b359ee9499137bc595a4776fe8bfc9588c778f3d8091cd734128ef7e9b52f566d565146af7055c60493c65dbeaa809ec0215a7c02345542b4f89566671d609a86b58af010df2b4dbcf2735cb92e6aeb35b2bcbaddef5a41b33b46fe3d9188f9965473f)
(br 145
(pk 8 30 0x2a8daa4f3112b46551d9a286ed70bfdc0f1190c5e231e752a45e233611d981e9e54b5ba5499d141ffe144c53f5e0bcdf94657d9a07b45876fb2b5c1b3e8659f4d72d50dc4ada98c9ef7836d187ab40f676b86556079bdd67d5bd9f434d657fe5a35256deb46f9944426a495978688d66144bfa4e474e09480f6a0dac38e96ab78d7dd56f60785f2de2189cbdd287b5d2f0704fdd78cea1959e0baedc67435784ad7ece20d8a12dd43036b2d4d339d3ecd16be0465c2d129a27d4e920172993447694254506d0970e28ba932018f0bfcc81510e74f89691e9f584a9b777)
(br 100
(pk 7 25 0x128cef943fb1575a5a4849f52520dff15be56a783c081eb3db2a4ce2501624737ead3515b69b4dfb3437bc9e1843757a6a2a1bdef30e9353db061a33a6d54fb8edab11bada31c8b77e20d338dfbdd1ef64da1e4c133b83c08bfcb3599ca5d109eddd18a6be4ff263bf7b0231cf894994709eaaaa3bf15d3a279dd6cab350d07)
(br 85
(pk 8 28 0xc67dacc29171ecc4fb5a864acb197554fb9b58713692afc132554db8f61b03c37042a8bdf61704826c56e06d024fa17af0f64a9b46f1970fd9cee867471626707b04291a3f5da38f7b30824bdfa738cba1d9ea13991fc2e7d55408c4c1dbdf11b73c3389338c19554e6bb56abc5e7d03be4eec1ab1ac2ec10d555f6637bcad0255dd84d3e677b27d56ca777fa3c25230b9ad5a32ec1338fee21286d6e03ddb6d73d556204b7f544f98cceaf3ddfc339c47eb33b92e35d767c9555094cf32af62c13e8bd0c88ce995b)
(pk 9 31 0x22869b5c5b665e959b7355557a18ba5c14fd66b77bfdaeed4d278be02db7b68c4fdd9de3b8dc5821862b2c29e9347b5a321e5147e42769024d14f22a5635458db274aab3e835ff06425963ac39d5c73c044d5503d56f9134b63c67436fa2aac75c4d1585960e45027093da9496b3e54d9ab62897517c9d3691bc4f978049f04f103c753c15f0507ece031e47e89718ce9fca27f6c2897b6d966745079b04f8952cb117da2bcf7c99ef71d4dab376928f7b6c168c265ead03a3cfb6e5b9efb992d03dd9090941d82f2e9925662b3658f7e31d5589e8af18de0f147448e626760bcb937b71e6d93c7b671ab7ba305f660ccaeccf68daa23e357a687ff24f179ec99608c8eaac3f88e38acf85967295681d66ab097e49b56abd35760768c7f3a4f17f13e4db19837f87e1ecfd67096d99e2f0fea42ff2ead03e56a1ad29a24d1ec389404d132b6a5118b3abc1cab584524fadddc1d3531ba1a775b)))))
(br 145
(br 119
(br 214
(pk 8 30 0x4514bee7be518f2b6be37e7bb935238cc7fe7feb894f7232de45dd663bbe71e9f17c750c4ab345311bf119d5ce628cb6f9a948fd36e6d160dd0c6de11a8838d40ed739848e566f6318e59c4a07799f4992b6de5fc8c397038cd42b392736db54f7b30100a79a7ff92118c60762372cad8215a3cf335daacc730925a033eb273e1de1894254ff110efed165acc68dfdef21fdd1efb2789faa68dbcbbdf996bfb18784fea89fca224f5986fddd414b61bf073500507dcc51d7c8fd1128998f15bcb81d26b4f37bc5f1d6306c2f328e30dd74d4b622b332ace193c0f090d612b3e2892f)
(pk 9 26 0x52e8eeceaf36cbda6e13dde63bb528839c9a61e47cc867076aaff0c7b2967c31634318c79ad8cbcc14d52967dc4ca4377f723f04e2f323d9db9932f63dd8c2e3ddfd524f2ee09e6dcccecac321e016ccb36a71145dfe69f37326486f1b44eacacd4321e229f33b84460710c1c02a7ece12655d7b8a4cf67ce4f78fd719d0d5631558090f798c6ee6a184075d1b1dcdec13291ff8e5f4698fe11ed8051ce41d7fc911c46d16d98afee2997fb3e0fa5329950ddcd1f76d89486728f0df093589583a6017b018ee11895157f3e9c91ba2959d89a8049e06c8b05f6253261909d313d7ee2bb66339e6cb08e9a3cd7fe39339aaccbf4301b2c4a8ad34f96f688cfb9acc7add7d9f6c67df7e4f0f00aba11ca17452d9ea718631bb81cd42286748f4f2126522e2072aee97faabccbb66892f1e63df8da65b1dc651e3572473dd0ed73e81f86e3))
(pk 9 27 0xce4d1e5e95c24761c46d1128a9994fa3ca2ce1183adddcf33d84767c91c8187b3967357ad1e2fc647ac55b97321de79dc35f602861e3b978220e6bd1b1e75a24f17e3a323dee732ab4d8f30708814bde33384545a7b2da29aa2073501c8c8f5854a08cd4f9a227a73c4a94afa45868d4625159c6aeaee33b542edb7b80b105f0919d094fadcbf3cde31deacd5377f354dcd6e224a23e58f516aaa675793fdf86576e9b018fc106ff2d5786e9a1d62f72259d366ac95b1129f726a8f77f2ef0dd92253076d0ddf97f6719dd5ee1e1dc1e9e6768d96a554a73daa86f1869927731725be09d2f72303d52d4dcd6edeb254ac1f9d9dd08c2f78cc41e69807bf6dc79ab6e1ecbcefb985eb7ab05fdf838048806ce129185e22b73a9dc0daa578c0e2736ae5c332d529edc8a22a4eb1e1f37756f3873ecac6089968d33ddd6f3db855efb67c47894dbac3b0c0211d493e84a24f6d477caabd73247b5b85f55b981d9e67516e9e23125ea50bc1de35994ae6e96dd6cacf8375c73ef709af6f06cd5f44535776483c043eb913eee89d760aac5eb7ff))
(br 140
(pk 8 23 0x2fdfd96aa80ca733b5cb4873bcb91c2b7fe499374032f2fe7e45178125ca551e95161dc959d11088bafe2f877a508b35be6992568e2388e9f690af4092e3ba89163c23a7b5d9432ebabb8c3f41bcbb3e15bfcefbe13c8f718740444eaab6f96d4e450df915d658a28eeeeb069c81f4949ae3f250a7b8e947fa27cc978f5fc39ca2cb749f8891faeb3082cd9a99c031a073aab7f3f525d3cd515f5555b7d4af75cf6adfde7acc44d5dc4522521beeea23b8b4f66b725d6b9305f561bd69f0d13aaf26ada3c8f0ebd8d066cde3ba06f0d75dafb3e9736592e32e4f8777c35a1e59a4df7994322e2646a790dd7e33f05f7bcfd5f7fb7)
(pk 9 30 0x368909295ab3abdef011281bec3d5adb32c32affc6885dcabdaa629e095965f867e5be7980a636f3fdf42787fb812fd6868ff9ed7b933b41e7d9b3ac4d8787feb6af73edd8d4cb4f6618b5759789e341eeacf9036fb95986b28bcc57734a727a6945beab019c8393654a1b90666a957662ab0d1d03dd03925ab19d3d960747f498bb86726e4a22315556f96557b0ed7cb8dbe7a8aa7f37c5c65d5517d0ec86ea4d8a6981e58cfc42dea7f93e8fa97317d74f5cb1efcb0647fbe2fab4b9b38366feb85bb8e680f151c659cbcf456f81b8becea44df45714dab48c2d52ae6bedef433d8d489d26ca706e75ca788e6a23e5dd82ef5a5c4ec2410edcdbc5eb3759a92eb4aef0701ee780d5515e89ef6bb020891dbee473147fbfe49969b68bdedc9f))))
(br 159
(br 117
(br 140
(pk 8 24 0x1ecab3ed15cf14a9442dfcbf011e91d342b311f07eaa1fd0525a0ff09a91e9582bc93a56f1555eba32b8f256fa0af5f1e50479d109a5a0567ea537782bc908eaa05654c54ad1b86828d23b55a2b8cfd7f314d132d939d3ebacf9aa9c37568f54b32529e53573da28527c0641d81b5e3559511ade297b1a39b5513e7b2c29a853c95f2893352fe8527c539f724d6891c9f13ec4750a1fbd88a94d48f9b07cf59f1edc96ca32aa9915f3f42f9717802e91d42a1b5a63f2a4acc4b095f78c3f4b7970fc0a131f09f0897a20bc992e64015f4993fba4cb5b7)
(pk 9 32 0xad338a7173d0e455a53d11ce9a28a64c1e54c99f5c5e361d9d39c72225529e672433b97c98c5f5cf1fc05154057e1539aa86fb0f364ce72c07974a8a314ead95a64054d8de4b7c8ff2434c4fa4ac5ff15b86405ec37dcafda268b2d674e2fd9c079ce339f8578822ad15c9539e4f69ce04a7aaadcc5a8e9233187d5abb5b94c23b34de081f0c99e03f268e983c471325a9d9c679a62357d1addad94e74598968bb36f6559599ee1d312d64e8b8abcbb3434c1d6e15abcdee4cdbe992678d8d55f3a4c95df9f2e808141a8f8695379666a37a555527dc28f734e688080ac42ab6353380b821960e1fc947b052c6add2fc8f1f1fd9687acdb46f1acd5aa970a36549baf7e83095013cb4724cf26f88572b26dbd3d9755f7210f1ed15d670f1ec3dcd68897d247025d6337f049ace467107add1e72af67d82118fb44a496d6f5398cc8679b3a7a0127dfaf55788b457f4da74901c0a2ab847f59cd9a87b1b1ed1e02a0d14afe5668e5a32db764cc8f53a2ff2d56db13f824153aedf23f0af1132f))
(br 171
(br 140
(pk 8 31 0x7dae37a3ebcd485691472482f9a6c8f9915bcb84f62cbf5382e98f37189fa525c52146ff23cb23370570acc5e5b1561d2f51b1492fa2f2e5c695859555b9a9573c9591eff68e64438c82e13d859d31464fdb88f5cf1a25b7eaf21f159ec6920bf793d8fc4d15fa8519992e32e0aeab0a10e4f88718bd4ee1aa88d73d9f149054ab8c95a651e8e0fe82deb4545ad25b1e91d71939d3e1f149444615a50ad3a0c7b6e6e58827de57188bdedcdbd61dfa8eab22c34917d51b00db90e3f92e1f8fe7953975bbdbd25d96965691b99fc298b4c56b4c877ea2cb8ddfd5c15e7938ee30ba5e9a6975bbdaf93e27f7c528546f44d10a53b4f8d1ffb770dcf1a2625cc5694048e8f11aaab74177)
(br 80
(pk 7 25 0x295876490745ef6a97e688bb7c5521d55608f789ec8e0f4085898e87ac967004f5c154a3ce88999efe8a1dfd344ce9ded8e5882b214e77e8c2ad436a9c6601771641f0b00932cf6c8e53b1347e43d6307236db85)
(br 145
(pk 7 27 0x5e0df952beab5bcf506a6cbc960cc02dd1b92f63db91ce8c1e25f11ec2c423e773cfd15f90aac9f6aae88b04d43e0231c7855eab306ff98807ba5e17b0e4fa6e64ffb705932ee6bfc42a15d183f755219ae888dd13783fd6a19363fa764b43ba27f7cc399b46bc25bdad8ceba2fcbd5e5b059e4e802e484b4acf56fbea3d3656839ab54e1771d0f82d5e3dddd7)
(pk 9 29 0x38e4b5d098e7addc2abd4799264b0fbea272e4fb5dc905829b32b178bce51e0f86bb5483f06b6badb27c435a2df96d9c52b9708bc55a36e6678df8e4faacccf4e29dcb5384e5bebc439c917a36df79e4b867a63eadb07da93e050856d1e2b360d1f5d731d10cee4c9a70aebae8bc7e0f35165c49f315bbd81ba2cb595a122a211f79ef911538980a3d366f64a1716aa2aeb385daadb729b29d0e19936b973eb5718cb8db03aff9226f25fc591976aa289a6ca68521cf667c39c4b7fac11e484082f8d538980a6cde4727d6e7720ebe6d8094d5e0ce8b7d1e395b4d83c3eb73b93f322d8b61aad3d5fe0764a1479dd5ee2b490441d30119f6d561f17e7d42a2fd5a5b2fe2e3f59b55973ca50845aa3dc2a7d11097fa3ee7b7d4829bf2e351b9e89dc22d3607428701f5a0247345c58226025b79313d8791ace33bcc429594d1e38a1770ded1c3cc8836e964cab5c5be8f079dc15a3d2c9f5b9cd543f9921aaf726f782971d541a2a475559c6afdc39873f326ec2dccb7d1bd12be6d6e0fbc9d0ee837e8b83cb7ea93daec7e1ab78ded18bc9b41952d4eb54960d8a132a976b6c10b))))
(br 207
(br 63
(pk 9 26 0x553893074ab5c1abf3127d32f93bb8d695b872db0402d196d824b0e9365526165d1885e18d3b4a58469c335f98c3253a99f22a85c322207ccd68550b88c2c67c56b497ae154c817520ba596d0adea3c9f5d9e4bf7ccde899286df319736c27a96c2a85d543a56955ecba131507a99731648ebf9dcc64b8fe4b8a35429b554f655b08def76bae842964c467d0ae497e14c9b911724e84709a98edd0b3de5b058c86ab6b31bc1585838e593060596def7719e53e8c74bfe2ce7125a5b47a64f6b7164e3ef2398cee1a5e00745dd5502c8bf5c4ce11717e9ead50f82f0e9cf659e089fc38357e19879758cf3d756f2fcf6630d3458952e8a939b854efd6ab0444f65e7f8f5bb3602e0b2204bf42bf42aebd14e454c226161cf6aae48ce8e00bf4bd0dfd4e8c56cf40256974cf45aa4f8991c5b9b07f7cdf0cc6be93714d15d3a01699aadde4e33f546cee2aab48d9e744ced7d1539c4c88ad7725d1b748669f6a8ee4f81429ea62471d554f67a0f4892cbf67def1991dbe5cd36cac3e31266ad70091e0cd185069d347fe16698ba39efe7ea9928ad2aabcbb7c2b0fb44b4bc8f345834a4ba163f5a5c989)
(br 54
(br 192
(pk 7 23 0xf3b817b9816e42ec1211056c2df4b24c7fe7fbe876bc539711e49bc33b955ed98ee3dad26cee9674b73e23b9a677dcd6909a3abe247fb971a504f734f9b9992a6e24fbf6141bfdcdfe7d314c9eedc0fe48f4af7721f10f43cc61eb25fa627b27d9c37be97453c9350bd7a4d8f4774b3382d067481f2462fa1ef11cd3884ef77461df9)
(br 240
(pk 8 20 0xf2262ce11d89ea1d9147b364f83fa60cbb8b38656e4f930f5c904d30e58b4dee240b3ad112d056425efa5a2891ef82e48e9c9056c5820f256bbabd0efc80f4b4b4b155e8eb45f23d5b11ddc679c47cafadea93e896340fbaf927c774d85895addc4d419f76081e461a20a7bdbcfa3c61f3611ff02cf344a9d747ce4194f96ffba3990a2c9d171324feb71aad9fa806ccee64989fab88e96cf6b73d6be3bb91caa42c1e879ed6ee25f8ceb7362dfc865c96c9262387a047f2091862e5fe775b83e93fe51b262773)
(pk 8 35 0x4272515aaa7e9876412397e0d738ce8a90f9b32498964171649faebe6bfc140fc3abc0f0b5d9a30a4f84c86dc02e26e793a61eb9039aa68a16f4e44d0a0753bb86e736844c74994de4953875381c0b7739f22c0da95b81ce4b093e4cbbd5e81f0fc10ce850cd1ff0d03875dd57abb3e8f56c41689a3c38dec90b2e932e1973d6ba761ce854b4e200e8ff8df9c89b040e515db12de00f928469a90b5e426a426e43ab669f11cb15d93eb77b0d1698ffb99454e79b07fd6e2d2c11970acfa988a327c7f9910ecf6350ad3c91edcc49a273f2cf8891edc88cd19b344090eeb467db8ffb98f689d318a76159dc969e90aa0aa713d1b0ec1b3)))
(pk 9 33 0x344c0a2f2d8f79581d9223539927a31452d9043cb77cc2c891f09f898327776e264e88cf9185f121952b8adc95b84d4d1bbd18542315416af2e619298f4696d14ba5e156a1e878986b0901c8e9c4ae0c15b853697ed31312b0f1bf4259d761ef1088bbd9c46aa97e7fd691314f29b5a27fdcc31ba02d32fc1e17045b545324c59cdccb7b183188faaa28951f78953a30ae1c5fc07249816b6e40db9ceb449ccf536b8416171159b55b64727cbb1427c2cfa221968ce515935a32746172fc0f8ace1d4345c103b17241eb356bc657c5e37930882c2a87a3d2c0b1e8bf885417859d392378a3bb120ab92283eeb885cc7a644b46a56ab84c6d307bc60747acd324b05db8749890e97207c9426bdc1224cf78c7472ba8fc9059a9a33d00a1ee2547c2fc0f920b1539d707d127b0798c9f18cf45ffe1d02d9312d1b5cd40ef181752420fff9a3671bdc45e638303ce43e071d688f56c0b1e5a64223efece2d8ce54563ca987855ec0e059d12edeee6c6bb8cd96c59c18e83d4e2ab9f904b9185545ffb9ba49f345e5f3387462ef554c5d2078f1e505c489152dadda889af2142c7a4fb8b977)))
(br 198
(br 63
(pk 9 24 0x1f2622677071fae4afe023d64b4c7ea7f3b9095b1068b5de8525605ebf7194c5e00b9e0a299faf487f8f38a88fac942c4adc9f19c3a859602b4d937605bfc5e0f1cbb86a9c071844f81e24debe17b8aa434cf039dd73c7f44a12136e4ac42f123708847216a75b17e0b448eadd75bd27d0459d3ae8de5f8986ab404740216b717b8dd8e50ad365b8288d73d3689749092b7eb6f24ff1cd38a9096d761edbbeee6298fed7dfae2876470111c040b3e8bc7f3d25803c66c841854d0afd0bba72433bf857b41544e201736926f6d6e03d93b9addc6ec0e70f03afeb4be4f9b7716be77396a2ecdc79fadb1d230fec971395da5a47c4bc83dba0ae492c82b71bd39d095bc681df2298f4c42c72622ff2cce1e03e6f88892f1325a12ab0799d379584f6dfe598f41eff5b1f4cb0b808bf25c69c0fbb03cb639a7011d44add7653f16a44bf4790207237b)
(br 81
(pk 7 17 0x11dcedad99cc3ff9ebfae85c659fd2ccbc92fea705cfe7a1c82e7f3d2a69b2c8762f5a25996c5af9050adb4364bf4e48c5b17b25a664a829ecd8d37138bbadc9f3d430252adda6853d96e257d2fa4352a0d92775a50bbe239dcc53e69813cc48a69b08d1d0ab4bf5b644912ced3424b644dcf2fef6e272855d964790ff2c475f038093)
(pk 9 28 0xd01e8402c243e3f5c685698f66312316a1a49779f3f8b216c2dc8592565170a15764c0f02c98fd095bf48d47e6ef0fc163eae927d76a613e2072bc1641214fea97177017b9b885d0c9f56816f7f2448eee41f57a6e668d447e1ff090af67d5d81cdf87e0f0b35e7d7cb8919ce320a15a6639e1ee8f2f3d0bc999e05d4aed062a92cb66e6672eea42aa596c3d7781e3d6718b796178872cfcb78916c97b61783dc42fb71f89f0b02c7ffd13eb78487aa65a50926154b2fe1725a255ace320d6c424bdb7b860b1327c32d7355d87cce010f03dc9c72ca6671addb607a58a207c2439d5ab4aec82db57add08856c677eb6cfe05c180b0bafde78e899fa25e4b76e60b1525a3d2d8b7062fff21220c9b88aacb0b3f6b7e66c8574b5432e79797179056957931f5110b8a35cf448692b00baefe99bd3711180bf57fc9)))
(br 225
(br 90
(pk 8 22 0x424bc54035e7a8a26133385b2c8a2fff32c05040f5b5db5c6885c187a746e64c54856f1d17b051e7e4c87f6e731279e0787a5e5b4b4f3f2d02ca72ead4b43eb496c985bd14102c4b4bda6742f3f07c547f125d38979084c3c9668ad8e60c4b1d3f1cade2773056a75d778af3a45d457f19723874738836908ebe2be242b4240e0f021fed8543eb747aecd10f5b19697c427fa6882c04d7b8b5cf5e4568581674c67d15713568997b6fd69a1fc914e459c24b09976f4ca73dd1795e1717a142aec267e1efe82c7ebb6748785fbc8faa9e487f21da607199c27926587ade0595179085874d964fa3d6e35e2633d2a4425e8a57a5810f59274bfba4afc487512d71512d0ff91ebb5b7b)
(pk 9 22 0x1a2897fa73ab44fa09aa1d80e4cad4e77f91b4c6891f38ccad095b10a4651a75d847b605712e2c9208bca60cb8afa391a9423514277329f6c89d35dad26fa812023d20b05127f27c6b6ed1674b60cf3433ea94d47a7c86cc4a56fc49f29f09f1078a9dc4f80dd72bbc876d15b93e84aefe644b8852e134dcf48041d1ea2c67848a7678518abce41cf126fc3169f4873a15a8e98900b95bf3fada4bfd68628969815fd4a148ba17446756a1b276c894faec3d44dbdcf224d422578a392d12e87805ddc7c8b14d2d72424720b5155eb07a484db909656b9efd1fc7973dbe476591992d119e2adf6c11eda088edb0cb8a18088ad2b720a3c9f43b688468f1645627e665dd8e4a2e5134593ee902f88e6829f42b656db14fb60eff528ba83720774b88fd4eff65a82b2b6dc244fa08e5a8d6dd77b9bc82a08b1a05118461e1ec24a60a88b1482cc4531a0f5bd958b7f2e4d3071cf10afc4db8e76c3d0f5c917886fd2b11b6d6e5dcb0ac4b57b))
(br 90
(pk 9 29 0x1a267bf96ed36d91dafb88acbf80a7c38c343b23b4c053e7a5bf0932e45fe679cc4f9cd165bff85902f8aeca4460991f8d2a141f31a7ce415f9768ad2162f5b90f84549ceb6ff28a3c4ca7efe2bd38482b7397fa3dfa89fd339ce94d7e17a4b711c5665f13440b6d2c991f55de490ab7890096e0f32d3efd6d8f5742c3f131f392d852b7ff16ca852c1e108e3c3da2c1e91fa4bf2896c551ee2a2d2c1e8b23bc694013dc91cc4d5433c505674847ad11cb8e597f2a19caaad2dc5c0fa1cb3fce9967a13c92dcc9e458a97832e7d44c3d07adcb6d16992d778b7f2c94b6122ef1d0fb447a3faec0bb747817b65bc49c8ceb611cf426ced12db2c7f5b878b65f8e8a80fc83e1cf92f217f0f4249a197ead3a53e8763f89f8f07f4da2b7099d7e87ed12398d65de5da60f027fb910a18088bf536ade0b33d52d19f432831d4787d6c3f23c7e248f226dcb65e0ce8582f1ae8643ce5fed71d4496d1e7a16dc89fcb5fda3f2518a5c92a4bc2f15421598c84e9817065d4b12d8f5b909291a2048cd1d98177617f138fc82b5b07)
(pk 8 22 0xfa68c24cb6494e7ad11fc04bf23212b6bb4b4d1152a7235db8e79dd6e96803e30ce0b85a96987612d2342b856f121fc46472c201119fd744e15fa193e47713d658b08462b3f50145e6718a85f091aad80eee38c2545774e25c982efd133e5a3b9be7b4e0b346a43f9519f6ab6e9200e467a2188c0947449f51628db846f211b38524d770da07a0eff3e87df277a725611aef2d059a2a7a9155b96f2b21d80a123f884b511aec1c77266fc50525645964727cc627732185d92674240b29626b41bf205bc912b631cb053b981cc405a6b9e4b498671a0b3d068780b27c4772a228591d7f2bec93eb4cc54b7484edb98ae408996d4ecacd5f37f83d0b2308d2d45adc43f0a3c11d055bdfc29c1009fc024b4108dc23fadd1e7e50501c911da67d1190405931355)))))))
(br 165
(br 145
(br 146
(pk 9 28 0x59d380aeb4d9ae84fd3a1a1181976687b378cd2ca725e828383c07721c81c5db6aac6c0f25cec0af54c1d95fef3c3490369613f70e0f44859b6d3516295c60b1d44a362b3a94e8e08a5b5daa0b1d29996a102d1cd13cbf4f6d5a50573612e96a729ee9dfed8bc513a5d0b0edcb838b9c873d94f0d12eb39b336c97342583a659f19b55d6fd1783ce5c140c86db21b577e032d8cc45ef6a9dfbda29ab3474a75329f5dd7befd41711217bcf6aa80d3b19a2b547534d49625e9f13540eb33a96c01dc65b479a73b21e5a9a2d8b466fd41623aaa74cb43dfe891f2aa69a9b448719746c34ded70f97381c669e1ca48be751952ceab990e2487562e05f5d7e2e6865fb3985cbc3d101ed88759bef6da65336d09ca6cf7c49c20e32e3222ac319719885733ff5c0765c86431f0f2cc6f29c360f3cd1cd759dd29ede2732f2aa8674d75d449a896bf35e9d0c1b1dd508b82b8566eb71184777cdf5bdfe72ca0f06df6e28714474edfecad10be9)
(pk 9 33 0x1097103c240e0282386c45f2fc43b3c524cb566d179f12cffd82344c61dbc6571865259fd8af8bf5e32d9a5b3e038bcde3cd6cd1184f51fc65daaaf710391d551f0f766a55bd9f55452e2fa0362ee69c4ec3ec165a3447b30b037a665ad30f92ceb5c2f6d8eb7cd44bff6bcd2694e5e4771631fe9db16b8378f9aca6cf8896cf3239cb7e6adc0ed335ebd6f239e32abc0ec5a74e53f1421792d15875cbadcbf210396d4e7aa76f18a4e5a63ad557dd2181696e624fe894e8701ddc69daec36f8b99e331ead5196e8d3eb89674a7af14ed721d4a0711e5aa8b8d321f21e888d4a32e0bb1346dd558907fec8644dcce86b524ffe858a494e4b1d45b0c23b3e23a4cd4eaa8bdaa25715290ec607f29952cc62f05aa5aae223311a92aeb4669747aabf5ccb351ddc63058a3c4872587daf3606c5e5f94c8eb7abdfa4fb4c669b1d037be68b181834efc5db090ee2358ae16db4dfa05c306c5fcedf67701b45aa1f1ee690859bcdf7c4fb4ed5e3e21fd89fe2e4dec79a2af5540523b3c79e5acac6de8b190ee887d5a70f))
(br 139
(br 187
(pk 8 24 0x55a29c81d091d4e73a85f77fc42575a24bcb671c11d67e2ef2fbb0799b4fd562f2d9316ed60da6be5925b548bc5251c615d9ce50eeb982e2f1aef233cc4b45c40e43a684e2a1278f06acb35b653922b51f2ac23bcb445f5db243979b4ec4c0efb4d178b982fa7bdc4f22f87ea2bb0ff29f59cc135ea95f37d88da9443f17cee9b5d69da6b44461765b56722f130f38bac46896b8a6d5fe2f0d62f3f76e50bde426e3660df9facedc252f85f349b8f039c9f5ecb301f669b689671fef4daaf5b9969447c57e648e078bfb3725bd663970fcee39b36a3a86fdec1ec16e69d96c5e1f5be123b746a4ee196d7462ced127d123a0d91)
(br 124
(pk 8 31 0x6ae29b5fa267b7fa25550f26604ee35cb93f37df82ed475b142bcf184f22f82fc4e88bf531791265c896a2d09cbd1ef532257f5526d448cf0e2ed3694e6c33ed7526d9a3abaff4173ccec75fefd89679ef63322113a7e18bdd981c37937871a73cc652514cf3f65a44a39e79e65dda9dbed9f5bd1e074daa559982bdd95825b35198f83e9d833f1f681d67745555e6e61f513cdee2f4da2312eb7d9ef9db2acc0e6377)
(pk 8 27 0x4bb4434874d038ba3c9aee11a6ccc17a53af056660a424d61bee19cda4d5a1345fdea527c3594455f124da4be2717d2aa5f897fa9c982d4335b212234c9cdd2386b0b83b32964e36f2731326a568f2aaee609d4be77e1f35999fa34b627dc84f8d4d17d37125558c745cbb881d92273647c4992e4d4b67687a388e79128cb8a5fea53507b881c7f0b4f65b3aaecee4b9fb0bf60787d5aff17aed3433ca4e64ac0e770d538a03899d61a1ffe81c5e6b1709bb953a2688f8074b4ca29f5a2661dc5da8774b1973a558349b92a4e44cd123ba07c0e03cd17391fc7475aaf10464c72747eaa87d751c0d292e91e08d56c7d28b3e0a7ecc20717b7323a6acda3760dfb445ce97dd2a6d165dae0ab7abcfa229aba2f516b323c4b1)))
(br 143
(br 152
(pk 8 24 0x1e4d536af84b54067b17c3acfded825168db9d6a487b77e7edcd660eace323a9688d15ff28f68a68a3fb109756891c5f57acdf79260f9703612d165adcca2f2ed533a3c33eb4dff8071a68df950982fb59859d49f46c7aad366a2b3dcd4fa030735e9f869bc2b77e6542d1305f4c4f9679e6de9da7d6bd6e64168a77d24d515164da56481d663e1f5a90ad884d9dd037cc884d9a5af2e77e2b3241db9aaa467b2dd39f2c93e69cc6ff1fabc636f9f)
(pk 9 25 0x411ef9b537d81ff7f5be41b342695406f7932144bd444db86c23a716fe79ac37282aae67bc4ca643bcc5cd739ac2774ced7e914d6eea21449aa06f79735114da642eb29fe4be06cd1fbe6cb4f3226cc118fcedaf4ced7224496e7efb3a9ed4e5bcd64bdf0c5314c68a65f8a1fbfc16d98bef90fef653cec2bdd513b412221dcc7d403991ac3fb59a11930faadf440fd9cb31be18d7bc453625885be9b8f48e91a3dbd54c6b4dad82fa9b4eccc6ad3de74b7185fe23768f94e3a5144b25374aaf19c8f533188e28ed2f913e47e62fa2e369e5a84893d668a67fa2dbb24467d5294571c305a2f8fa9fa90a6ae37bc7b6287c14c935bcd544a751d5d5dab477b2e26c40e5b25aaf18fc89ddb9dc9462cab8e73d922ef209e5a67d71cf8ca2d378efae70a98844c7c3f07fa6970e729b246f5d87e85740f361f98e28e21f69ab7b4c6ba7d0398b240ccc2121df4abd768920b11730d6553a2474c64314a57593bca8947a6abdc2ee1f532bbb241c28bcbacfa429a37bdf551147))
(br 163
(pk 0 0 0x0)
(br 133
(pk 9 37 0x176fff9116ab6144ab50c8435e7bdc0355d399e7d19e3e41699fef99ab70a60fdf03addaa2c86a29adb0c29a6df20aeccb9bef3d0cd5a74490589a662f518be484df67b786282a75d9311fbf74df298944d0aad2cfe6bc46ced263fb4c3e42bb530d57ae9055ad5111cc334e6a2e49f27bf255e740345359883dd7fa2bcce07ca42f2e37f2a1d6f5d759ea454137c7d6eeed1094eebb00fe4bbd6f3c9ea262681aaa827d578546aaa12bb07b11d0fa29c0edefbe92df741b1d17c85346fc3b2fc1b7cd35afaeb0ef241236bb1479bbc9470dfdcce94b4f28a9b472e64b8c55e2d1cd3b456f9f04aaf153f337066fb57cd95aa1ab3b3ecb5aa5992ab4fa620659c519d144a1e5999d921b20dd61f7cdaa0dade0ff712e3fb44827d67d5e7c964418ab306cc4722b0955e7493056f4f328a28389d383537fe0f909caed03dcbc6eb4dbfcfa1a270c0f33dd036876c0a8fe4972683357b9fe3e535d97314ce9cfefab40eca7d3581ff93e8d3febc17c0f4cd50dadcc4846af687995dcbf454333)
(br 146
(pk 9 29 0x7b8d08e2fbad9d3671df5d9f9b6e453a711dbfaa656a7bee8cecab970b5a611a9e194ee5665322cdbdcd5c447421ffd87abc8a1a74672988f143622b6e194ee6acbacad106cd54eaf298a65f1d55b7e683f91c6eb888d135eeabe6c4de881d6fed0feccd7e763448c7e9b4856615cd2adfe2378d66e4527acb8e247c238fc6f6707b4d7512fd2248b44ea7d17c72657d6d84fad165448be0765a34cb4eaf268f818a6d40deed73ebc675478fc539b06c53d7c53075688c7334448775e2fe0c0f39c386a060380c2b2980a5bdcd3a0d1ca71d41dd23341ab7440187dd867db3ad1ee1419c90e4cf63dcd1119d4c346fa4dc7ee34158c24ba1d9cb7cafd13a94d5aaaa3c20d7b54df4d8fd1db088ebf11d0e0d8eb3091dbea64c17223e13539731799c7d5326a4b8c2af0b5555dab41b113b4ccea7be24caaa4d1719e98a613df699df9)
(pk 7 22 0x1dc6b380c9f16f47df12aad6ed1689f8cd148720ab594591d0bc30169f8d5b8ebdc7f20b118b90ccc5959e69b7bda6cafa7bc0b8f9f9731d59a28be62df393ecd37da8889f23d7834df57bedc26ff48bef78e8b2aabacf67e83d707c355e9b1106d9dd12f5cd387ed77dacdaaeb5580d34eedf2f)))))))
(br 177
(br 145
(br 101
(pk 6 23 0x689be6ccb66a73f737490b2b3da73c46a4f7df77f74bfe4a2a76030bb5474cf57bad95c41b)
(br 146
(pk 8 25 0x3542a93e88d9d75ef7b8361f05809abb633aa4de3090df539e5f8d6f95bef4d0695108f80a33b535eac0b0f0097e1a9a425b578b62e338781b9be73ee83df3ed342ce0f01e3a2424467d03e8b394df65d6ad36f8cfaa5fab5ef2d80b6c3e06114b55435122f0e034494b71b3a38fb3a917bc1b7b82c4e7b6020f7b354bf56becea9aaaba48e4b3a06c8eba86db3ab7daa0b0fc5)
(pk 9 31 0x58166a9f13e3e0fe89a3a6ab1d18b1a6d14ce26d8cce7b4b5b8bf3500df7aa3ddd0f8cefb8643a77407a26b47b8405822555a29ec448ace0b437289fd52eb1cd354d54c1fdb05ac3b29aadd1e5b6aa7668fdfe8875c21cd1fc04610be886bdc1b2eb1b55158956743db3a58891a1655c470b5385fe16be635728f289a3aebf9a246de9a2e2344f9468b1ab446106c096ab3c74d12a07673447c689f6c617456a8947eac2efbf8942d19f16a7c0eb7479e5faab9d956a5038a996e8c2efd0fdd11ca6fb011485a62b7039e44a962a5a8deab0e5a812359bb0937462a65a1b7bc378d1aeb98ccb4377cd5374ab9cf18d2c891129a2a69888df61107d523c464b528f8ce742ddc1ef8b0e30b5582071b7a9b1366f00dab54ab3bedef228f82ea955b8bde7b678e93cf14b2e92da3ee0f8d74588b7a7c55354086f1a0ba2869cdd00bb897f6719a2ff53a26886950b3882acfa3fa1e213f49fba4baf)))
(br 139
(br 140
(pk 7 27 0x9abfabf2b3ca3c74fd445aa9d809a2b8d889a554f90d7506173db54044a4fb9239ade365648d1313a17392a4ecd13a090fd6e68bbf596e5d77ad35c8e961ddcc51ef06caa1b8e8d11c9f67)
(pk 9 31 0x98a76edf318152aa42d6beab20b7cf24764a2b6c029f0058e38d6ef18df45f35f1d5a5bf34169e4774fe1c0e5689b5a15c875a9149f876569fc4b9c8e5346f4f8ebe65101feb5b9bdad9b551a69399c81cb73a25dc8b0abbe07c505ab7b10ff5c98a2ee00b14d87ee3090387da8f99b25dd6463123ab514e7ec7f18a0dd7b64a04f8dd8b7cf23f88df69b252265a1b85a078ffed525fe693680e1c3f4d632fc2a833a97e9cc6a7fc1ad8776a2dc1b0e03df937745a494e80e1686f26d3f1398d5ddb76995ee60b5f6d739165305b73d89f29b673cf77beb4eb2ed897e1bdfc5308e0ccf68c2a8d346f91503fd9dd5a4ddd2b46e3e5fc4ba6d065b391f159a310b4e8831fdf3aceb3fb726155b85c373a6a0d52fb2732eadb7c748e8877250efc978aeb577c8a8e6326d15ec9b6b1177d2e5fc8e54df04baced10526d3db29f81ecb5da4cfadcc0eba118bfaa474d91e54265fb91f60f6c9b41529bfd0ad1cd83c5fdb7c87f238d1e7ad76e24ddfcfa238214de5e6d3ee2b5409256073be1cd53a1cbac9f12bef6c79e215073b873befb2f847f5eddbe76358ab8ae9dcdbc38eb567))
(br 143
(pk 8 25 0x2a1f074a8de3f422980c959ed76074dbd6ba150f9aca61e7583d6d1e1fbbb5c9b2935aa1825ca032ef7bcfa8f03abc1fb64240e7f1c43e5687a68ea10fddd5e036309488f93e51cc67ecf84a8f1c8b63239738c69bc119ef1bd40337b4678da878421e63eb0250f0323d4499fe748aa932ed950a839d70c9bf63294bb88e459c2b5799eca070feedc494ee8a9af9a950dee7d3118b543b5d298fe637fdb82a3b74d9f40602ca471189)
(br 163
(pk 0 0 0x0)
(br 169
(pk 6 31 0x64b8c2837695f6f9c9a8f646061be2575a604e491d9c033ab701609044a420d8bd0c9f5a5ae1f31)
(br 173
(pk 6 20 0x5f033f14ff5da1f954ea06cd2388ebbf6106c3927be5bc911e1d8eb0daa623f9ac4a135fd0c05aa252dc493e1f)
(br 123
(pk 6 29 0xd1217ea2fb0ee96708745872ef554f646894d92b0129e483e55764c275e339be09470de0e03fe8475d1fd139356f79ad693127cd44a7739)
(br 164
(pk 4 10 0x12ecee4efbe0daacb9bcf3117d5e2f)
(br 170
(pk 6 22 0x3b4d6510143e9bf2067d1d0be0d0c349b7485123784dddc4d13e6edc55ef7909c88ca2c4b73f1fdf667)
(pk 9 34 0x191c1ab9abde7bb55a0d9c9520bdeab2ad5a043e1586420d5f81a03f9fb03d1c73124187e54613525d760317aadd21fdf17faa7b07dbed53b9233ab482d52fd55024f6c12143d30fdac0d036d91eea7626ddb6aa243ead79e477bd5e0f713b94d567560ae8e90809adbf3569311f43e56bfc042eeb4331831d35bdd94d4032a36e0cbc1ebb609ddaadf23ad81e7701db9120eb7ea7520dba15c2af4d9ad3b4e71e4c232f12d52394c04abc93adb0bc0d5a36c67fac0d5a02f69a25e76b5989db0d76b711992bb0f16c34a8a2d1e27736d367e6d9bfe49b449579334d11d60be43467c183cebab3e7dd1e85297fc3af9230ef8c9b379921b344bab70cc94b8dff92df97f5e7734788eb9b3f1f0e812b707b6d5edf42108541eb7a6e70325c6f2e8d1542fc6a690b7c55367e6a839f20900f89b7ef9238ef9d3b9ad9c347e5768689c9214d1f867db211550602891a61f89dc8eb49ad5e62b75687fec98768ae8989f4b9ad8bdf60f7bc1b55b285cbf6db550c3446184b6036d98cd1f804e8f11adbaaa7b3b83e847f3ecbf67fd))))))))))
(br 145
(br 155
(pk 8 28 0xdb1908f28fa544ac11a8a0dd974608fffde9b2d90935c84e5311a52444bf17d0bfd927d54b2b4daa8c75553dbeca9fe2acaf34b136541cbf9f40c2a4b8f11efa070c8de23316bbff54ca2d9d43760b2a25362a9766157225879f6c95fcfa02a6c2b00c1da2798aa48b54865fe158acfb460f6a54b4c99094aa7caaa592e472d8e9a20eee2fe4dea954c88c75b303f048a847b897bc076a3786f776b9553b74bfb25a64ff1)
(pk 9 26 0xf8ee3515caad1ac53cdbea91f4680cf99dc1f7dba0c87c3c7de25d2ed7b8b2a6ecc9b2f4fb24023db53ea24192f07cde449161df61643f78361fcea96e13e6371f2ae7192ef3def54ddad2fc028dc0e272e2defa805257fa1a581e4654fd8979415a93baac3ebbae5fdaed4ba57becbbae775580e3f92ed34b07c31e49508965f8c27aa1922dae721f273d950ce4684e7b9a1db0eb74cf8f80dae212756bf719e49fbf97fc3884a14ac2b6e0fc796ee79f62592bde8527cf3be1e56dbe3ba112b6cc4a90f5d27e649b4c88978862374ca190fa3ccf2dbec8406d34b6bae7c48e4ad7732c4b7c2f442f89128bebfb0e852fc2fc135b7c1e39bae20d5d7b30455966cbbae5ffec2a069f1bec10b6ddb96c9607d51d0687b214bcad15bc4b79b880b0fbb8ed58a9ca6c1a05079364374214b5d55b8be8327d25818a90b713db445536425ed763))
(br 143
(br 140
(pk 6 22 0xd30a9be615a6dd522aeef2e650fb580c95973d88a311856e329784afe0a8fd11970ab3aaa0247)
(pk 9 30 0xf2a6d3705af55bfc524bb2d3b9ea018780ebf9df7d367d8d01d9c9ba52fc075b15d102cb2e8882354a598389536467b6a94d822bb65fd36c6078a91d6912aadbe63bb035827bdb6f8586da5a6b36e64792ab8cb9e060b0dd168c05825b4ec7c413ec940e8f554a6d33d5c5b6036e29f458817a73e6bd15365f86969fb65a31c15dadc3f2a5b018615e6246b7d16fb4cbab6532380be5553d910558cc5a274ab6f8e9885de5d7f3e5738a4067b60982ce8660c53445784d17d91188a8f80b51ea106fe2a9d5be251e5ac79d7d768d84b6fa232e6fe9aaa02471054dae0461a030797e5b3bbc895b9a64522a63715da9571add1bd1511a2821baaad33d8091dbead7ad324e8824c8fe6c88c61a0202a3cee53554d6073da5cce339ae293098eb84aa910a3a3be2dd5915e479db03c321afb1d2d8db8b944d5622ba68ef909e19b4bb38d587f637f06a2b736db181926a53b8dfe2d3d10ab18573e29256e1346123f0094cdbd131ff136e8cc4fbdb453ed8cff5bed7d4227aa199407db0b92fa231039292b70dcf1ac767631be8fa1))
(br 139
(pk 9 28 0x9b5bb2be4cbfa229f87c0e1fb19a82ffa2c2a23798c3e028485616cdb73256de96f425f332f9f12537e3c1f3189bfc3bbeca8f232dc89be022c88df2b74da71fd2098c37650f18c159fed9fa3aee19e60bd8e92a65a367c3e0f41bfd4ac4340d4cb0e53db3fcab8f15f50dd958f93652ac3c1f54bb9094d81c077726468870d1f5131355b93654bfad8ee881345067ede7b2dff6aa73def064960c1b346fbe20dcacd44ffc8ad26dbc93fce9143e543444a67a3c9a94d11f83039ec556ced0f1f6a2022561c8b0a42a94e96dddc84a62021f16fc7e26aaacc178a2f83fbe0ff9e4ba0d95363b8366a1f729f0eac50a9b3f56579ed13e89db85ce86ad2d9eafb418ae8da43bdb84c4a856fb5de7aaa027ea7d1ff796932a7f54d11557717a7d9454d113b7220564d1c21ffdbb467d6f58285598a88dac265ef20dbe8ae342809641fc7addee2407ac26a3aabbb)
(br 163
(pk 0 0 0x0)
(br 166
(pk 4 10 0x358b2477bcb9fa312256daaa0767)
(br 164
(pk 5 14 0xd741934c8bc0fef9f9beee8a472e67b4d8beaf65)
(br 158
(pk 6 19 0xee2bb47e899d155e4de526d6c2a427f26def538bd696b26c3ff221ab38b50103f927457cd87c95b6b7)
(br 124
(pk 6 24 0x2ba50ce56f99a3ba2129254aac2851772507c7ecf3d87f1e4189424340ee2bb26535fc04fa6adb)
(pk 9 30 0x212b6ba075fcd6e165a3786403a3f2507a202339d14cfdc592857dafe56b3d9c67b319dad690c87d560a8b7e17c93383c985b9c546fb2685a765d1013fd92d13a4b8862e3aaf428cbaaa0b80d0c7465d87c92380fc8a5b9ec38ce9b5ef6dc83faef994a5d671bc5eff3daac16ed267727b46cd668a5c35c49808ced13adb3b8fe64e2d7084fca36e20725f469cf6ba0d0f3a2175fdef2a9ec064d5509a3a6c74048c262de4d365b214cee74467d7cc90294ea633d545b47324099275f2442d21373932dfbc8881db63acae7440725555cf1fcd6d33def85b0288d5eca33b909c781f93aaa6c5f57bec2ead657050e7515cf09e880732133fc7ceeb3266941f5b4bd65791c99dec06244ec672f8feaf44e48e86ebfb7c3e470135ab41e770b9a245a81f23057a21852b25cb4f0969991fd1252bb8bebadf5783d942d2dbc91f14abdbe7707b93da125b426480cd6ec217680a991fc874dad8612d85d5521df7a6ad06ed834fd5e23356fb543e02898a1e499ec851268954871fb28eabc5f3d5f6866ab38ced6018dc2fc57142b6cbbdf25))))))))))))))
(br 198
(br 141
(br 145
(br 118
(pk 7 27 0x1a74efea1bb2bcf17b0e1385a3fb7d5a5f809d536d57d8139f69c94a76b42aa406c5f21ceb4e5cbefbde128793c7592aa8b3a76255b4c373ce73c7d03edbad0a1aca9bcb199524403344f19)
(br 119
(pk 8 29 0x558aa1c07b37d894294faaa1385cf86c4d635feb4c2d1d1284627007117d533fd8b3ee40dbf61425848f52fd6d528fbaf72c7db927939eb675792fefb0f00e5107d5453958542b39ecfaf01fce1af4d7f6aab50a31fd1134d1cd3023eaebdcb60762a3a4a35fb31c75b0a3c4edf3f5f6ea06c869f9f18f1ea94f80e4f43766587f13d89a6f39e5fe23cb0f3a5fd4a463e9ea8d34f6af8c2a451211722eb48b22f8feb9e7557afef39e465d5aaaa15a602a979e5fbded509fedae07ef864fb3b92236e48615cf62bf8891daa659284bf6ad010c727f49f77)
(pk 9 31 0x65805e3f7010caa55b92ff21226ddbb78cab7a9e678d30bbd2dba791653c2d10f4d5b92ff9b008bbac30e5725c8a7aa13c1c4fb112c48bb6b6e2ef48def181ed56f56079c97ea78894f6201d5ba6acfbfdf49bbe46c0e5e7505e578bb7c8755446eb3965895b6c942b604e4396c2f745f658cc4ad54311974b3c9897bccf7590bdc682527cc624548973aefb04397ec91756a783dbe07e59ac04664721916d895aa9a1b0a8c9216267a7b54c91389e045fab489751cd7251793eee35ca18faed454f34e780a9aad1bc5ebb0d3266ce8ee0f19973bdc2ec39ac03dae20a4aca8f3ea6ca91bc2a96dd33428679f217ac3337e6b7fa7c8e156213e0727abc2d29e38fe27ddc1e6b2eb161c8f5517ee4292a4328764ff3b7364a1b29d09f3a8602cad73cc1b1bcfac96dcd0d4eb5c6f036aec1e7d3d72cbb11fb0d0b)))
(br 140
(pk 8 36 0xed1a2f0b55af19ac2e2fbdeaf0c8a9ab7d06569990674412ddd5fdf63f10cea7d884ed2aa877cb34f2854d994b6415fd36b4abdbe3f1d5cf07ec57f5cf4f8b7e713ef24a1fd389f4d0ff7c4e5d1fa1724071dd3edf020d27c5edf768794bcb5a4822c85a8dbfda68547bde1d32a5865f62f3eb1554756b1a95569968536dc8f1518e27cffceb3b701ac6dc9f3ca144c8eaab86fe5bc368356e0ed7c4347abc75a76eb6aaa794291c4682539e762bb34429f93e414d77036dd56d1ae8be12edc6fdeeab5d5b4a202d7b7d064ac2ab6dccb7c753966ee5bcdde89b0abf89b6115596b6ae7ba55569a3de752e4852af2cc1c29a542afe4faaae4b79b4f)
(br 165
(br 152
(pk 7 22 0x71425b3583c34b69692e5cca28f217f55eaaba87e9f1e51c6392e7ce4822607e9684f9a7078694eb6392e342072c2751fa12462db4f8e0786adb744ccbaec421257e96e6c6272d7797549e56e5fa3c4c7985ff2196d42265bc9)
(pk 9 31 0x1f20d85dae3fab2ac981e8444256b7bcff1fcb9df50c66f7ae9e6af7698e073baead8525b6a5cd2c2d16c987fdf16d0d6d2385b34ad37c99f4a2470d5d0b16cd7e414e53ba3d66c75497379df20b1d287cf17269f5c8d75d8826ca9a63a582c5e41eb830c36a05ad8653f3cdd6f755e8be1a12191620fd8dbdaa745de64be412fcebd57aacd7a1eb79093f59b13e41f368f75de3eba62ef18918faad83521c1b5de48b1490f4d1a9f54da39c74362f7985fa1fd4a4e58a109de7a70fd0b2952c418763fab4ad223dfafa61f9ae820be901e3d883b836e29ac4f52370a3f250eaa7587bca5dd754e0b4a75dee4344d553a9a71ec5c229f5e89a887ef7869ca9dee0f709a99496a78481d750974b64336a6438504d4de49f16c35c2bb2094da61887be6a917aadfedf039f4b6840f78d36a73e85d52411d6a0b3b81e2df8c1652bb869f7ce69c799223e22da9c823a269b7105b25c82ed33f6ab0a7fa6c35c42e2339791ca7c1f7c6ba52f90b9049f6a9e51c267739aad93e4da9869cd9a78b7b5863d677a91644b53568944bf1abc359de205ad95a1e1a3b8a7a620aa567d5a622575be6ab21efa6a1b7))
(br 175
(pk 8 30 0xe9530580937d866b4a3be50c7555928e44a026e5d3e653bb25a8a2024727eaa00934322759a84e16a36ff355c66caac33edac3fd30ad6a692edc6563bbfc81b4450dc994fc82f384fb979ca96e77aa98e5e41ef4cba615bb0fc0a63a1f5abd921ae23b42dae4c6a0cc8b9434b04b955a9aed0d03690552c971231aad811f9e2869b58ee927c7ebb57d380bc33f1325aaa9a259abfc6f17ab55ec965394d2a554d643efa11fd88b76a1917ab5a617cd88d765d83a3c6ab61a10c3e214a6c2cd39a06e050cc4b60b264327dfed32088ca684a3c5534f7e34e41a9d52427915354d723b98bce3ba9a188c23e24d7239d30dc94f)
(br 124
(pk 6 19 0x3e435d76c42f2d50b8752b0da64a56fdb0e0a9092cd1542502aa8a64fa784a7f0956cfb6f85d34bf2daa44e13e07256b)
(pk 9 27 0x16d4e4b09f1651f8960d96c16536bec3a6a1429a582cf2d57ba176cbf350a8d43207b129a11f7dc850b5d2df8721e17a74f214cd75f59f6993c6683130d1ca16bec3aad760f4f827e99040e84b6bb5d27dc41736279096dda331794d693a8e6177c531893d70824b6996d4e6b377ec705b13cae797e1a5bf91cb6dbe15211c932086a3c7dfc89a3d8e0ef3aecd4b6c4eaaf6b17e4f8103c1b279dff40d9fe269e4fabcb633058c7e4122a499be85f2bb017eb5faeb4a755a689c13827ab33ee416bb81877e1a104fd25cbf5877ab75fc94ed4773a84e9f176d2264b21f4c5de4244ab0d8ee5b5382c1b29fe7f4539c85f2dade072b346f015ee3f258fa63b9f96f9f3d627ce4361996c8ca203e6a113eeb2e71f8c205c303bdc46476f85fec225cb8596c1b036cf26c4199c935deaf4bfc25bd16fce0d92ceb26b977931ca75688cdce68162d7498e2db53302d3edeb138975c4fb8e0da82ba5bd10ee6f2e294b44b5366c3326a5a8867b890cd11ae3748cdc9d60d75f90fd4e077c937344e0ea449a274b4ed2daca2d1fbac96f1b13ac47e63663a0dd39fdb25))))))
(br 153
(br 146
(pk 9 32 0x7b89ab74eeca6a5f9ea6d7dd387baef789e45da3f16d9735f21eafeb4c326ef9bfd665ed89f0ec354d6abbf4796c3d221aed025ee32eeb21d9662bba6740dcfe1ff7db65fafef795aea27b5c596dafe175cf3ec3b4361d9c1eed77706e95e769b1329fc34b68f709d38734c8f61d0ecbf75b7cf55e31bf8b2f786be6d77b18f1177c338ed9879b55046dd4c246aa326d7c1ee5cd8d5e711a6cf613cf544324bb5c87478321e5b0d758a4ee260408ddcf7ca2b72ebb1279f21e0dc6812030ee1db602820fe45d6bfb6c2e7d33c5de5b45af93e8e86c43cd5787f569abb5f24bbdee7867848ea97ec04518ce06d961386b7d34f4ad4f7cae80d66db437b075354e4f6255a5c2d29f6c0686822788aeb2d35da27fc8b0b3becb79d12dc713c09060e74da9b4e1a22626776ae87b6603017bd37232dedef3aad265a5555d677339340ca774b2c1cecf357b905e5c064b945da677210d3f4de5dd616b2b2d0ec65ceaaa92e51149df82b7d6d1389)
(br 139
(pk 8 27 0x3d02ea170259f0e720aa55a558340cd7c89f7ca7adcce07ed96df639338bea1cef78124f67d3498b2af12f5d59f3b9a9ece9768e169131b35f13f34f6bb4d8feaf7c83c7e8315489ee07e7c425d4d7dede71faa48e0dab4cfc6f6cdb67d9e0fdd577a696e8725ce44c7ceadd66af3b1ddc2a6ddf37533b6ce56131f5c379dfba5a96775c509651ab95d8bbf3289ca6c3cb09ec891a0ee1e96b3fee1bd53ae7a145dcab75f9253ec2f7dbe48706cce622f3d5e9a1b882748e4a066121840e3d9d728e35dadef3933d42539197597350b8369a1330888fe7d3d47abb9612a5cbab62cd8fee173dc94b66a7ba388b383099c98fe3d3ea6875053cba7709be4fbb307ae9ddcadcea5b584f91c9325cce6aaa6bcf6f888364f4fb1)
(br 145
(pk 9 34 0x1cd58f301fe65e7cc6479ae70beccb9972e17e99aa8627e987495ddeefd341eee27dd465ee91f9f0bc250ea4b0ce92d5a71d1bca57759844ef34d55ce4d01e9e9ab325d093d9d40dd2e93fbf15a9fbe3bb3da8749e0784f92bbc3338c37aec3536b37d8ee7c25799772cb9fb9a6433bf2fa74d6b00e0f3dbbf253e734250db7c749e476719c6a87cd34d3c74774722636678ebee1688b6d9f4384f79b2c455edf6d9dffc6afa350b53495ada4b5941ca232e47146b8dfef7397499ddceacfa3db6aa8a2cb33b7a8f4d759f5753eab01c2d55b2a6d7f47e99968d529ad095d9ef5c7d8d459f481fdc5f7d86cfbefc06ba0ba1c8ece7bccfaecb0cfa64477af079ee0dae93e1901b461a3cda83d3ca72dae99df4759a0c7aac6caad6b4c7f672388e4a7a90e7453a797b1)
(pk 8 27 0x360f0364dfe234e86eb67568e9f5beb701868d7e433fbbb8c55a3a02b4c0edf3baed6eb081e06cb9b11d57ab6e8c6699f3a5dc34441e676fbfc6a06e47dbb80c438e4969c08ce196f80d56af20b4df29a0c878ee04fadb4f3e6db312f14e6b7591c2714756296a9d59f7f89e5b2fc77255c625ab4a3bc6eb65768fd9f7f813a5ca9413a7c2f1a27d35daaa84e7727db85e1fe5d70fd9c4f1d262393e0175df2dc0e241f92aedc574ced73583e6c11c3633bb8ce1ef7abca73a410821b56aeb7f6d1219d891db65ce9b7bc98d6a7f9018cebb6eb669fcd350c620f77e23fca1a694556378bceeb7256b93e3fcb))))
(br 159
(br 146
(br 152
(pk 7 29 0x6e600c556a836df5682d9c7e7f43b7738ce0b0fb8806e93080dec9a96806b9bbf0facca2d7ae401dcf9b40fa70a9c50ee60d95a0f156a1126d68fe8757973c7f86006ce1a43a6bda9bb9c2172035d0fcd81fc8b3bc89b227f0a1ffce33d559641)
(br 158
(pk 7 20 0xc889ec5e6983d7790a1e38fe5fd2b3d9e8850f1a487a5907aaf1f179d0fa28a17b9ec16c72df2313da163c07951d2163d9c850990d547f35f9af387a857947bb87f3b87614f2aaa6b4c4c2321cb1a5fc870e9b)
(br 166
(pk 9 31 0xdf3fbceaa977abc1b7bd6f17d6919747afeaa82dbef387b544c571d458a7cb8494e8f1367098c85c2f353a3d8ac487a3e577bc6df6a997133569bfd45904528f7ce32e8daf18173ea5312af0b309478e93f9184ed22ef876698ff73cdcc20aef23b689c642ad7cbfeaa3e0bbd099d1f8e3fbdc2eb48d4edd8ba543fbdd1e6a1fe5c11bd95ab389136e6aa908d1553c6554a71de45b4c825058761a79ca969262bd5cf0a624513ea79dfa912f3d9f4896db5459d2958f3d2946555e72b5d246b3698bf7194b351eee17790e1ed5534ceb4918aaef8973c3fd78aad18cb8347b3a170becf6d3bb3e2fef60615a2c0daef1ee1d882659d32e6d06c06c5fb9c7ddf0e99861261f586d21dfc7bb9e2efa2c7d4396b8283d2b48e5a3dc490eb9eabd1fccb54c77157054da743a66df0cb97c87a465b6f153e56f0185c871f4aaef177d168e3705215cf19e988686d5cf1f74c1b197891ecb09517dee84d9837b4b9)
(br 182
(pk 9 28 0x15e2c90bde4ac4642bbbce0b3d90bc4e3764dda4d8474a6225f8f237148bebb43b1fc46df2cdedf28482eb43baefd31ed0b1e0f0e88c69b0ab48b8b3e67aaaa9436c2376b8be424fe2f2a5c5b085bfc01917f8bc5f2dfb5d0db0d3937a669dbc4ac7f0ac25e5d551a17e84064de2ba848be710b02cbdae554ab4c647978d0f7c1b1e0f05e63e8ca686a77943b3511aadeeaa8eb4dfe8f773d1559a7b6bafe5a4ef73dce32d3a62f883f23d9051dca40f269b1ff0e434791e777cb461a2f8bbe1a6ce88498d7cf5e44b74c9743987538c23d058b24ad5aff5cf70846518a4aa9d79cf63bf972163d7f0d698bf122ef28b4d7914545a12f73570bfd1fbea3e544984534122ef3cdb43c9e90a1a25968dfb7321c7f47bfc664bdcf699047184a2441446cf9dc82d35b4e86fdec96b9)
(br 80
(pk 0 0 0x0)
(br 140
(pk 6 15 0x5ee11ee3de5d5567c6827f38dde70e392ea2c151ebc61aaf1fa55a437355bc68567c2ee52d98aa9d34d4e920a42a5155fe28deceef2eb4b9)
(br 100
(pk 8 26 0x739d30a138687baa43abdecbaa74b4429e905073e1cafa502e1b8e73ae1d35b50ec214739e86e428da533fceb7c2a94dbebbd73c5f0276a8af74c5f579ddbe179a7f14c85dcfcb8171ce2bd578cba08a2de5c7a3fa3cee2a94d4ae110a2e2fcea68699cb9ce932e7bee78bf331cfa6df082ae7910af4a78534cfe2f87f9a8db5f0ab871f782a1d8969972b490acdf9175a0e73ea00e12a204ebf77390bc8adbfa36be50c376fa9415473bcbcbadaee757930a61cec3bb9dc150ed6d0cde5bef6569312df2e510889684ed374a990ed517d5ecfd38af7b4133e413b9604f0a33ab5061a42f23cf7389be95299725c2685b687aad0d7b8ebda9c569509d990e59e5ade2a8194be5eaf569)
(pk 9 22 0xcb83fa17902d9dfe14b570885e94a15fd5ff5506e857ff97073a563f50a71cc7791f5f3aecbaf6346ff675d55bb9dee25dab550c3c427b261dcfe1ce8db5f19743b424f77919edabb3d8adcb0f6a89aef0df8a38e854d25c4e3c0795214d2123e5d2b47ce83d5f8eacc4f2c31cf265d674356c7cd87b3f87f5fdfe85dced5131a1713bde1abf8fa855c43b5af186bd99c876a9d35529ebc2a9c3d30a07afe2cb2eec3d8f78ebb5c67a858f01f57f212f85ee6a30ae315eef06a7d4531ce874e1f549872a3d9bf1646a35e27479c1779aee3bc62a5325de5d0d96b84a51f42673cb8d5de5163395a96baab21d1ed5579aa14b0a738d69f0eee15e81be93dbdc660aa7a2e108e71a0ec258e7b0d5de791773cf3bb8459d553f806e85ef1c84951d4d085ed9c6268fabd0be5c849bbc5d3a672c98eb48b3761d79e3ce9aacde98af1647d57f429ef0e61d7792ea741))))))))
(br 158
(pk 7 25 0xa8d6eda6aaaff4e1a7a27eb41fcf57e02d7c5b9ee1cbb3a10f4f961500d7596f72e816bc43a7bb4186978424ab2d5b9ea119d5acb5d87b5fe5c2f9b07c8c8f79c30e554e6b8e4701165e5eec864669cd8b6cfb4d9c3c679a4d937c8b611add0bbd7715aee3bae80b5148043cbf11b3dd520f0ef94d4d8986858d4c79b3f)
(br 166
(br 140
(pk 9 26 0xb71dde39752ab4abdd5657dfe83373a70a838875d03618337486bc7a676b856f9c4b6b8f4e5ec42b6d86bca70dbfd969505c9ce7f1545f79ed55a66b3caf7707f5a459217b5b9e732e27183966dedb6e79e700fe73dd9bfcee96857c1cb7f3ef88db5e8e039958d3b979d7d48534ee664f85205fff2a1fb70bfef31d3e335a48e11fe7578b81d9526fd6f0c91c66262f1180a345844b7fddd4e7e03bafa8c71bff39cacca8a417cac2977164f3cd26ee65d2ee3bd995905ef5a4d48e77153f0a87d6978d1eb79cff8f66560e4fa9452ee73b8ee612d8d0b16d5a372d80f4e541b239cbb9cf18a8f96f9f1c948afc70b2d30653fb96e034f96e4faea11e786f5a3d17c1b239611182c5181c84e4af8d0360de19eaad2a80657ab4a82ca2ee741b5c3243be21d7939cf41b2bea73786b6e7e3c63ef78be0dab5aa5b08b1eb7adcc0e1a28d9fcb1a3bf96ce40e7aabc166679cf60fa1390c8de8f2dcfffcba0b2cc68fd0603352f7d)
(pk 9 30 0x1a7bd0b72b761b0cbb57d56335555e5d9d0f67faf0fa3cee0dfce1a3386308be4307efebbc3fd54c7219094dfaa1c07d3bcb8cdbdba2daefcf03719ada2376747d31d6d34a60d8dfaaa33273d7bfc15c716534f55fcaf56d01de7877aa0a9fd4fef2e47bb07b39e816d6db9e7a3a672ef7cc3231ef88fcaa875a85867977b3e331d86e2a9150f72d01bcf33be566e47f555430dfc3fb382c873d02c6edf19be6b415e3723c321c5552037b8fa80abfaaa175b4117f5788eaa058380de72ced29ce476980a395681d047ebb21262edc43c2e1f01c2c3487579c5dcaf7b0ce1e4605e599690bcbff9fe67559f8ce075dbfc5f43b1fc2647660143ea9dcb8d6882355f342606153b95f78c6f598fc26ceab7ff9c21bb68ccb030ad3abc320b19b3e0f7fad82a845b0f1fbfce5a87d1778f4f661935119eaba378543c35fef2e3eb9056ed081fc421e2ee0b3d4b18e2a16030d5b5357f71211dd7f17ccf5bdfe7d07acc06a772353f1ca08740a269f))
(pk 9 30 0x1c84b46d9d080d06ab5d1f4cf0c1ebeb3cbfd382ba61b5a26cf4bc0ffa6c39ea6868cc8e2faf1fe1f9633b4cfdf22fed39b19cfc350a4ccb56935099c65a5bcb8a56d56ba50a67c72d9abb854d39b4f9a65b3a19c65ba3e6c745e3f23e99e6ec2aace6ae147bb95f37e12f1bfc3f9b5791c346a590b14ccf83422ba147f2163cadb9038df8771c9b535d933533e7f106e4cc8da388e5e1d230f6e74d0c2f9f5c482bb578bd0d099f3f27c428e94c8e21d3ea772876411fde743698fc05119096ddccaffdaab37be68695e5e5b956f9e40fffedfa1b5af98e163317c8e4fa5e9af8384e7797bc0b308fead9a5be1d73c47076fa9340986d3de47d508ca32ef3553e47e9b2d77055ec9fbf89a46df3eadde708cfcf62f0fffebfa086af3851ffa9c667ed7c5f208b2030381f3f9a1b9d23c7b79ede6c1ccd6ab876fd71868a5e73e8ee9f4d91c592ef5fda79f89268b2f365de1a3f97436ecf22ffc3fdb88f7fd310ebf83d5f9f26f13fc5e0b95860ffa6660ffa674d329a7c1a161a6556edbfc77f8e4a30d068382e241bd4c4baf17c5327ccd74ff86a73bf3a6b91238e74ddcf40867ff3fc2c9fdb))))
(br 165
(br 146
(br 204
(pk 7 24 0x639c9f633ad8985f9fd0e0642860fe72d74d8b96c66fea1b9e8a53d770cca779e3f17177a1073ad9dd0c7d0ec0766ffbd28f496f382c7ebb0fe120f1714e61ad03f9ec37b1345ca48187f396737c1b3d4975d80c983e35454c864b86ab5d446896be20ae2db)
(br 188
(pk 8 40 0x3ea21c5dce35d2df8cb86eb7bbf3a4dc6f792e2f3a8fe8da5b656fbdd45a1d99e28c166df096ba3de75de890fe2d55588ca723f82d75da396a398917bad1e5240bab1f2e76c43fd9b7ae11d540bdf26d14936b7dc8a36e6d5f762f60720d4392bde8a3528a5eddf90c7ebad31d0ba0db99bf79d89b6fb2562f1d6bbce7d43172758d165b6f2fee6da155466e3d2236ba4ea61449ee79fa4872143b119094b82ddb1cdc61cc27736271aa884ae367deeaab143b1d248d6d291f4d87db946d3e92b0b2d58882a68bca58908f5ce25243db4dbe63337782213b7db6abd166e5ec7f4dada8719818d37dd28fe07f1fa58da31d7198bc977cd1ee177)
(br 103
(pk 9 29 0x213e708c2deb64696805f70ffb9b5c1eb5de73a435b397be3887a7295e73ae12dccdf96d2c9f4f3a15de29dae4ac2bdf388e96245def929c85ae896274ad8829abfd40deb47a39ce9138175de664d818a7e94be99a6189d5c4595de6b8eb33e97398e78fa83fd78971e93a70e6b8f5c465c4d9e1bfa70f5c287ce4b4dcc7f51135af1274b870f4ad7c3f9198e23b6a6ca4294877bb947bce86d5de6a9b0a4fa945c2d346d07af790bcf46d70aefc7161a2ceaa61d0e721ca6af1a63a57a8d8b22a89ada0cf4c73aef10534dd47d4a229a5cd3448e9455eb68977521c8439c7a376f9d22127af19cbdd6f5b434ad06ceab6b7dc15719845903d0aef34cfab1b6e70b6c512af1fe1d856cdf9e6a3a77dae877ef710d538b684173d02d349737edeb33e96d4e748ee9b90f70e0d78def891a6d70d80c4e74ba81e9fd882cb6262c8cb84e30a6a1ce9d5169aa8929de73d5e5ca5512118ebe3ab43fc325c590d3dfc5c21fce177d30985a3eaa5b4b6d506c7265c7f4d11abd55217147bce75db2e33ce86c4a5aa85a138982cea9bfd)
(br 166
(br 100
(pk 8 20 0x6f6d6f8cc16f959d2ab4f6df1ebec3ffba1daef3733ea3d8faa59b9f05018178dba64384c330fffe2e1badedb0187f42df34cab176d8cca52642fb2cb96fba0f01acc167a1d876bbc10ab51b57792e2f9973ebd22974e8b289ee438665f0fecf05cf443bea69f674eb4233cd7a1e2f8cd6f4d211d29ffdece951298ce51df168973dcb7a11d3bb3e678b4371970bfdf8613e9986fcefede19be8f74e0b4b253a15de53d16769f534964bbbf33d39e033decd45db6af4198fb421baefd31f501b5de4265c4c8776d6f946e3)
(br 140
(pk 6 22 0x1efdfb68f47a49ea0d93986ed55c621d37b3a8a465db988c3ff9c1ed3aeadbcb971bb9e729c84ef0c162fab41b353ceeadf06fef197e9)
(pk 9 25 0x6ab60b5050140b0f5399c4675ae767c8dab6f1236a13f9dcf8e63fbceb118feb6e715e85a02bdd5eee8f36c371d19899d465c568ee3b4fde39c33876829c42cfef913273170966719733c660b3fb73295dc844d23e2aa8d1778e8692d95d63cfdc1fe1b51752ccc3fa9df4a0a5cc7436aa87668333afb5542c4b5d3eaad4ebb479ec77ca0bd73d0bfdb7c455579ca3415747e6753b7d0dbd23b80677cab6cf9f279d4eee57e5c7073f053aca5775792f1b47b4e675bcb9648625cfe161fef1e533c8784a94660b4f4052890b735559f639e0fe2e46758bbf1d0daf2eaa9dc471e63becce1ed3973abc3c1d1e96cfe4e64226aa8d0774243bdc2d15e9f639cfedb69b8289f1bd241df3c0b63cf42e1a37e46d79dddc4ce2cd161d0e8f6fa3fcaf92b42c4321cf43cfa9ef748ea29a129cf5ae19e392c1607ad87e42f905aaaed6b8d7b28b7718ef71e651ec661eb37fb3ef2ef19dda95525d71b6c2d2c98ee23aaf0d1e92c330b295df730dfa18f6cee39e3d21c963ec5c871156a0cce0b5d4df866100d6c7b424b243678d72565287ac3d00f2b5c84161aeb7d1ec050d0867ffb578cc749cc65db675eb3eb88d73eff28a1b46bb99dd1fe45c3b)))
(pk 8 31 0x1c85a864dddb550de7b6119868aa5cc5f171dee83c5e6ab55783ab9cfbd76a90e27373638be7a9737bd5e3a22336a86ca76a85a53dd9aabd1b32e4e6d567cfab359777e5ce678aa2f8cb9ea3f888bbdeaf4b10e3705e1d90f7c4b9a0b3d05321d5e3b4edf259ea3631d4eec3adf77e7f10f71b855a26d50e99d5879e39f534b663e57582c970d6b9c17888c7b8f6fd5415539d0e2d99867126f9334eaaa7032ace4960d92b21cdf0f4a5e347868e97e9b5d61eadbb4174b058fdfd4fe33018cb866ce6fade4c7739e9f504d0c7eba674d33c8416d747e3d56da053553d19729b5c870dc42d777ee0a6125c870edaf8867a7ab555ab689aac74cdbe8911945d4771658743b4d94446b692ffadb)))))
(br 145
(pk 9 32 0x4ae28523bf49bba5eeb3e8ea977d96d12cf90d7bdc664385c9653bff4ce2225d22bd0e870db6659bdb5e90fecdbb78c2cf9c997fd55a71d46896ff0b016736774757dcd021f6db0d991e9c35554d75adebab67fb69205f7e7f82ce8fac73cdd6071d57aedc57509fe66c4efde74dadeeb6be3790eab3d50a4f9df8d54b554fae0d144460df738de72d7aeb2ce25f630bce9a870d29d5e85df8e8cc89d76253b3cafcf8949f7e9fe169b713c8f821e521171f55d2186de717d5e4333627910bdd4e29c05af03b0d7b9bdfb79e177906e5257b937fa46b82c1d89285e12a5b5575be9ceff9a6be3aa744a1b5aaf75d47b7c87146293129cbf4ba8250bb715ea6cb5515f4e8f19994e95e3a17fa32a8ba51e172ef21caab1473ce67a6b5f4c0b29a7c0b49f79d5586df058ef17710e9c1b0fbce37aaa334291ca6fd03f4e62857ebad6e0dd78d6ec5fe5a9b0864b4e856dbd90cef743ee9d8bfd365cc5c861f4f813c3d33ec1734a7d50f)
(br 139
(pk 9 31 0x7737e12cf83dabe435e74d251d134d936250d1057912d58425678f712f9b5c3892bba19731bc75260f0d3307e774daeb286e4a70ebe1a89165c4eb32e970ea4ace4d8071983c89038bdafbe1f7516712ee4acf868ea899f0b5c45c3dcdff8a9e21a4badc75fecfa7c2fa8df755d0d5da7cce168b21784eac963fab4ce0f5bc3f6f99d2d03aeb1d4dac253bb914c86ee1a4171aa886ff531fc8229b38a78eaf5696f76bae27bddc4159f3944c284aaa85c9f1641e1a6b2884e6ff48e14aeee4756a05c75a899449733bcfc46a3e17dd806fcf7bcc2ee76563aaf1648ecb56f13551a69f8f7f94d0fa3cfa771a10ff6e23a753b8ea7eb72dac23fdc8f62fae5518e99956639f6b77b3f6531de7a92e71d3cf1e2c91d55136c24680eeaf4b3178384ede198f9f46a3a87acc4cfa2f03f109b886b3cfb0d0feb81fcadc55ec7771ec8f26e4b7d639529f534720e59bec2f6d16f8f3f02ef695936dc73b987cdcd5e1a1785c34e5fe478bcdfaccfa21e68b5443c76e8f3f0cc5c354a076bd17f9cdf3bf17d717577a3c4b1)
(br 101
(pk 0 0 0x0)
(br 133
(pk 8 23 0x4c537f8f92db6672389725211843dc261207014cb8e8f11c231a3e11835eebc1bdfd98ee7196cca6221f43d3b51f7acaf26c250884e8cd891e75bfc7ca57dcfedabcf365769ab5444660da18e9ff3496475be6c436e07b628933bde87107e4e5d679df36b66796be3a334d81ae99433c1cf725af2951cf279edcaff79d31e33d4ce50aee356fdd934556bddc776709c66db4d89fe811cd67b29348e8569805257e94dbf4e11b3997e65d9b32ddbac62fd128fa9d2482af3298d38c54d36d4caee756aea119975be9bf73f75f0f)
(pk 9 31 0xb859867e477681ce4743ed756aac35ceec5a6b79ec34a48ea5393381cf24c6769e504f74d30fd38ce061fb2a1b7cf2d753aac3eaf7d2de6c62d74104e57bb8ebfc8f3555429353e5b9553b9fde3a5cefb082d6322c745dae33214d431110e61d3098e88d12aaabc82549374edffcb7215100e36cf84b89addf642738d0fa629c6d341bba8eaa2355dae86a6b3e968ea2d253ce19837232510a89cbb90c668d8ee3eba63a92d595567d1c1fba4d69687c8ecf9c8b2aa905ffb665b3235bbbf13430d7167d75daab1efad5e298fee4cad4ca57b3e2467a9ffcaa913fce8e4744d8ea7f7194fa891373ae7c99833c25af944ca6842311c5252b92e7435786acf2847c407f38676e08fa7dddc22ebbb3a467895bdb8ba4aed093d4ca233eaadeee2f95da126754a89f3968a277263beb8eaa67cb289e39f2896a7bcf543a71101b6d05d2b714306fbc231f3af3eff4483f8e52288facd26d543df5f9d7677427ec52c1efd))))))
(br 177
(br 145
(pk 9 36 0xa635f1288f286aed0a89011df5c5a4a912254fc319eb48f347709d36ff21d560b5085f4c67e693e061199f88bb27c2d12cd6bdd1dc79c1cbb556929a3baca9f03b7325637a9467511cd5a3dddfefb3eeaaec25e26a85d730250a470b1dc2a9a6aff0b31dae0b85bddf5c5890c2a75d569a5bde1d4a835fee9710585d0a477bb3b59fe218ae562b7b3eba1a0d0b71db0e92ebc62d7433e99e06ceecffa09a2febeea429b73aaa5342b391cd5177d80bb9d5aab5a4026a8ce64a026add555567b2fdbe33e5aea525f6423da951eab9a05ae64304bfc6169a7c35ab216231f78c475ad0b813ee33c547c4ffeabc5b75f314b0f096855579e0d676a80beaa159dbef78361f0585aaa9e5ae62211aab56a9bdc6ab142ba90d6cfbfd61c08a9ba59d9f559758b89d4eb4d121e5fd4b9abc5f716c334553baadf6860f7bc89d306dbee93a89cfd5d03920d4d2f)
(br 140
(pk 7 27 0x8f758aadf5780eee42473ca6c8f3f08e1fcd1de0c2de317cfa9f18e55b8876edf133d81ce44eaa8274116913e9a144327edc0941bb416043f0318ae8060724260b1fb581fc79cae9081c9eb8621d770248247e48067e4adc24d6e02ca7d1a2f02d6e8512868e808fe2f91d6c4767)
(br 139
(pk 8 30 0xee3e8cf8f8a9361eba1ae24c0e771ddbee4947bc9a5a1d04877fcf96b2a40e7b55aea38d6907bfc720b933a8eb0dd65cea4d9efb079287669f4b6394fb109f730a128c71d351d65c9b0eba7d17cbf6a9d5da3c5f1548743b57ba9e5af85d55428cb9369f012891d34d6ff098254c3053a1299e6bb125ca66b9a5f8554b2dbed5ed46a314fdb81d0bb12d97e6bef92eaf7da6c9462a612a5bfc880b5888b1c0ee21ffd96d743462e49463fec39c49ed813435cf76b12b66b96bec39d4828517de73caaa534d88e48fb227f1b66d8792e170381ef3edc951b4b999ff93eddc257212937f8d615552a4ee4b83dfeb7be5373b46c71364a984c4a3413db6b324124767)
(br 164
(pk 0 0 0x0)
(br 143
(pk 8 28 0xd48b9161e85abb629adb5f7f85d550fdad1b463ae31470ea22c48e5335cd3b845d674dbc961cd7d7e416984a511691f64a13052080e717229a12b6ebb4d6c442531f8242991da372298af5d584a0612e987fae4c3a6b92810f5b49e5aaaab2595fe9ce751972084f4d6edb3510c30b8897e029733e6dad27ede904ee035d85d5a7d6480be56e6a3bf6710e70248ed55d29b24e2547e6b268b482d7d875797efb3f84c4a2fa18fe43aaa41016aaed5e0f5d1f9ac8ed30ffe4af67f8b281d6f366a899acea1add56e77252dd94e853db358ecd018068ed367)
(pk 8 38 0x36dc813a9be50d5af781a610dc1b551bceab155daa6f71547e869b4dcef790e0db887d5fb63a1d025699c8c72f2753df552614dcad8fb7297004bf4d14eeb0ee2b9e4d5511bad0c67db43b009fc120183fdb3b86c29c40a72f787bdbf905db6774b8176d97ea65971390ef7984030487c04db83118365b435d22338e4754f7c83926dbdcee4d8bceeea4a7c8eb58f92533e9adc3e554675f6db3dae78be8767d06cad9ad3431fc45cb136cfa229a868e3e8766cbfb3fe81c76d7fafb387c8330a6dceee7558c6b482020187d3405556dfeb4c8eb482fb4a6c75765fb5f112516fdcf96b1c8b89b5b86b76a37c7c2ed36d988a86eb82705c8bf59f7f8fdef3d45eaa80899dc138fabc97177b10986c0498b6c95eb8361905a66b99eb48eb4addbe2535a1))))))
(br 123
(pk 8 22 0xca7eff7c83f25db5d18bb88c62ce391a1888c0969a6d9d5eabc92fb3b11550a3a2202df13039adfaab7bc5eaf421318b3dbcfd7ca6c7c671284a1712548bda6752263cf55d18bb8175a5597c3a4463f21f8fb6c3484cefb4f9a6f3aecf67911bf55e1a0227218e443fe23129ad9d9f1bc671d1a95138ee2361d5a028969e4854e4376c2586e564ea84bbfb7c8855ff3604e2a3ea04ab619ea4f88b5f1d21c056a868f804ef74770b2cb80d78d496ad33aad36f7a3daaba0bbb3d)
(br 105
(br 158
(pk 4 5 0xb7c9568f88ec45edb)
(br 133
(pk 5 21 0xd7d5bd6e54055a42e29188795f568c4458eb2b17f56ff418fac91f05f7c62ee2f)
(br 143
(pk 7 27 0x6263e4a6c877f91c1e177d8fcf2a6f3c7e31678c29b5c217c88a6b9955a90cb8f45f2fc8725efe0d751d412791e42d54b6c948625fb188f51d9c3f0bbec7c53260f5622e74474121e999592531f96fdf6aa85d12bf9dc748ed32a84c3dfb1542ed61d0267c044bbe13ab)
(pk 9 33 0x3271c9ccfea791bacb869eb4d0cc98504f6efb1fb38bd064f8ce13c484a63e48b8c69c3b9e8fc83c9197311f0d7c7c09339d5b090eb75b435c3af0d13b28cb98a458c9d328abc5e1a0f1973127e6d1dd9232e0f0de106725549eaebed6e0f6be028ea9f7f90e7fb587db3ad30d56a979ec477af17a0c7ea70bdfc1eb135b8add56837f5178aaaf0b8fd0aba89aa94f5a1ac55747f4389410eeca7a8e19435438cd4916ceff3a495f54aac2b74ba1e09d52ee7a831785c7e04a9d4cfea2aabdf62f418fd4ead0b84e17d5afb57ad24bb84fed35548eb720910c95792ecb12834247c7ab6aecf6fea4f812b75d07868bc657127e1ea38273a221bab4082ae9837255fd5a3aa7010cba9aedc43a44341e675d239300f4eba2a0f1791ca622ad3113df1a868223e7ac38aa43abc2e830ad6b7cea338685d4c3daa993748539a714c44997494254f81d6e2f388791c7e41db))))
(br 195
(br 51
(pk 7 22 0xdb3107c53ba7adf1df0e6b3a8d1ebb55eab7bc3edf56ad88d9ea387b676f87dc5a90402e98273a714f8b6273c3355696ee813ed5a7d713d8ce8ed320b7d5e023a960f92d4e17579a9eaad27db64a2d87724981943723a4b110f89aec342c5d13a7398b2b4c9f13e163a3f99c854725a9e24569ac461767fd)
(pk 9 26 0x3d02e24176719d1c0b255396c4c13e4993f222db11d926bfa07389c291cc40ebb5b93efd10495b6d33e5daa7449127e390b1bc72d35bcd8f785ba9927a3393e3a2503b1f8682ca89f3139064f43cab05b6d6e511effbd86312c97e9970273d6980f121dcf51d9219eb4eaaf64b9c6df5a588ea85db1a7920bb5fc88ed34dfe81e62d34492dcf4196d1b768fc3e231fc09be4d124bbe439c44ce05c4ed7ccf9267d124b4944d92da4031e87dac5b44db87bb605febcac201ac44b0d9c4c25fb79c2d3cb24b68fdf6bb5ba9993366ad31c812247adb4d858ea585fab48531db433a8c56d9d5609cce4a39af1321505a631471c8102ecffa338aad21f25b50a9fd61dc434b6724a223926165680a7cfd27c5b42b3db896627509cd5ac1f93eeeb4bfc06ad2149b24ce1fe9973d1d4e12a58cec624677f579e2a8beaf56a248ed327c1f62f78098f5644a596c167acf))
(br 204
(pk 8 31 0x53b38616dad219c3e273d2d82df24a67c12b3ed86c13fd82a7a443d915782df2775587c2eb49d51230d688967c5ead259b1ddc84a4c13a250467b76f945bbb55ef03a37129b4e71e898ef6e1e8d3a83d5fade183e16ed7fb7c37111cd692df2045d139d224837cce4b09041b6ab46b9e3a8dd65c741b97f3d2f8685bedbe33c88cf26ff33a7c4fa38034d85d9d4c5b4942d209c8cbadd7f1650a4725a536b07494d6338ead93eb701fd328fedf2e83089c8f0d5a7a1d6716e4ab61e911788edf1d0b04ff21d2619cf54c0b27d13fe0959d76414b35f027533d5687a45bef920e49b7e752384625d7c17b60b5bed633b27f549)
(pk 8 24 0xea060f69976ec255b208cf925fc371ce1a2d27767c4e8e7da177d6e1ea7cc9263513ed35f225b899a858b6c9f93e427c51e0f5b85c9f7f9048e1aa7db324c95582db78ffa13430ee98880a59a712ff57a12bb5ff29a6b6b70d0f53ee212859a69625fc888ce4c857707e273391b6dfa5b8652a27a6771fadcff03122db394c7ab1218beaf20b4c05fe8935add2c1719d6fe45b2209d6ebfbe5c55e53110f9dcc5a82c6b3aafee21a2267397ca7c3ab1db1fea61f3155a1996245f8121a7d5e2f05b6cf4c7fd6782702d1fc5b1fdedfacf236cdb5f0ff76235559df6263dc480904ef9297))))))))))
(br 204
(br 141
(br 146
(pk 9 30 0x7e25ad88e872c539aeb2bda800ef2c2d6e2bad7f79eaf1993eac513f54dd4f7984fd2ab4812db1be1e3092de30249e2b4efb11cee11632d1df6bfb9217586b6c989bb6a725c616a97e02ad27b7ea29b6b6fb135fc093a9111d4e270f37ba797e27b55381157fa2cbe5c30e7554bfcd6beb4b540bd7e0dbbf024f556da48fbc841e2abfaaa530d2a328a6d3d1b55a1974051381198779bae59fb8a6a71708fdb6c02f4eb3653539fb4dc3117b8680668342d960ba1471969b7d8cd5af3a980ba8b365997ece4fd9b0b4a6229a7b0b6dc53d2aa5695adf5fc6f1548779e440941a2a785c4f86330089c13a38e33417b6598374e7e84ff63f1ef5dda6f9385212111372bf97784ecfbce9911b0e028205c9aee994f4e78fee94dbce55ad82e2aa1d90ef1812df86aabedee1a8aeb768cc7ed76589)
(br 158
(pk 8 26 0x6dba9f8beb97184b9889abdedb56a1dc31fcd65fc73914ef1b16c57b59f3dc7d90ead0135bacd9a9c4d65fb296d741b112e7db6fa93e1a770b02face2f7478a81cb6028d62d38105f392a12ea37bb5ef7d9449f0136e9c25cf91e6a1466eb5547f6901ba705824250dd7034ebb61538edcdf90e31bb34dbce531abb8091d3ca745075b4d394fee4f8685e18739dd94f3dd054881bc306d0a6b1fc06cc39c5967c64589f01b8c4a4761c091aa19ec8e7d650dfb0b2e91c9f21c6c39d3c4553429f7ae9917def6be3f825756b0249f21d745a4306c4e5d94e7d0d3bf9dae53650efe70b42e58450db2cb642ea4f2394c0f36333d)
(br 170
(br 152
(pk 8 24 0x3d875b76396c1e6a3ca579eb7a9691b639181cabd31d0cf74b7ca5aede225a1632e5a181c66fb716b99e8b3628bd7ce23f059e92d46ac8b382a7377ed51096090b1f2c16d46d6fb15faf8cdaafb45220366bed6e96c6c2307671816e32f597f211cd17b464275608656e2a1a35ba659f9f2864415f9304fe6c5bb532c8d360f0ca58c113fdb5c9b0b159daf932d523321d940ec72d8641e42e29b4b7db5c0d85f593612c7ebab9707bb56e84e585aad17a28cc7a5d9b32eba5afb0581c73906748ad4e3f65211050e74d98ed6427ec9706d3e26edcd461e1ed396d079f)
(pk 8 26 0x497343a0b75ebb29ddd24706d353ef7768b21903cabc607391323996359991cd526194d099855a65b5010b02ddaf7e20ccff2935574e5d25d9f06c8eca6baf32aad2c2676284ca7578be87141245fb01202bf8c28d88c67f218ed7c0ee2ca1cf34eb693e66c333f25a8d9ddf6273ec89aa3a860b10e25bb936ea869a0b35e59969b7c8ef115e7e25937cb04d6e21fbdafebb024b267c273eb0454751202264489130d80b3ffb1ac6ccb436e5fc04eebb69776a72072922a35193cc2c4d015d85978eb94fa079bcca0b43d7210de420f0b86ecf9dc4e6b84e0b1a07acfdc87c433172eea85568591024d745350d879e196d9f65679e59dde30c9c8aafe04d382e21d3a7fec33712b669d3d))
(br 178
(pk 8 22 0x211592e870d5bf2c05150106a58121ae6d96b310937962b0d61d1b5fc98cbb70ad66d735eb2289ae86a1d9110b2d3c27e5b936fca2435a058e69cd5957f21b054e4f1fc050b808eadc56fb6bab4f4adf909b7561cd6969a8af41a971670c1b1d724f4f89646cd64c9f0b473936cb1fc2b4789f65b922b51ca5caab5b7c1d21e189c39424c3f26cedb8cb3f350256f395693e424bebff0f5664f3905dbf34af13bb405f6ca65a5badf228bce411fae1c16e94f874fc4c13659fa177)
(pk 9 33 0x1050ab348a1b35faa834569f258994ffef94490466df5b8661ecd111f80efa45ef3d4163f07b893e2cc835e22ee9e2bddd1c4d3d6b26a587bbe25db9063f4d712392ce84644f9e289e4d0f7125a266c3e9ef5820abc8a2a193e471e8e855dd3d94ab3f4e7a6c4b4db2cbd06ddf9ac3d754226ceacb8aaf79ac7f3a91b224b69f349bae049377c3b6e1ea3974883d9b331389f44fdbb44da7c9ff2066414d68c9676dcb605e7de7ab48e1a7761cf50fe364c089f09dc9b7e59007c3db751d165da336f8992c4721ed8cdbe9b8a2bd2ed2e1059a017fc82b7cb29caf06d0d1636423d109d61cdbf7c8364286df09c9e8e1ee7c6622d9bb84f5ceee713ddd0d14868eb486b5f1d137ca6ce49cd962ccd08ba847ec1e9396331cf0a2790c4f1de690ccd3e173d13ffc470b9d6b489df2129627db9356714d62126aa9ca1439df22cdfc2d)))))
(br 159
(br 146
(br 178
(pk 8 22 0xad6fa190e7917b7e05dce6a68d9d0e8a0da140920bde11ad1fde45aaa3309dbebf0cc738309bd672a4febf4e7357fb2b00a5873839dbf3db68aadf9a165e684e4dcf157e52dfdbe03d117e7f99c9bad55bce842719c3c423e2fc0cba673d556860188468aa13bfa873b7e69ef9e2bc05154ce6f89d5502487117ecd0107ab69cdf35c345de30ae710f9eb5355525c994e1f131e8fe399b1757eab41b5c1bd3be4161e8f84eb9cb37fbb8fa3422ad17c661381d81dbef7b2d05bce3da90059b3ebfc5e7735439602d9da232e6d099684afedf5cba1c288deb4d4517b098132cf4cb599dd76322de315a7f7)
(br 182
(pk 9 30 0xdc519ab79ddce325a9b26868a9d2960f4217fef8a4def95f560f8c29b5fcf51042e8abf8ddbe5cbf4945c3b1cbfde3cb48553bfeccb977fade514dbd89b6aaff65f0e26d782e1b916fbde9bad2ad96cc885959ab0e56c5014ad30f9cb31b12350447dfd6b5e33d42757b8861b2e1a02b0e0ad6c507818d86bf5cabfd09734235ef7887a5be6a7bd9f3d41b3ba146bbead05936bde34c86c4bdcfe1e644770b5545ef76b8a9305cfdf129b9c090f84eaf79c4c6b34af7a92c1e79fd266738c4574a882fbe7ac49c8e76fc971342a1cb7e2e0b4d25bbf046cb8bde7adebf079ea5cc9a092d2ee4d02836aa90ed700a9a7f0f59b5e68c9677578545c7f3d55ad72fde7aaa438dc02f61d8c2f3c094dce7a92cb9ad2bf8d692b97078cb90eaaec22ec243725b89dd5aab07fbc2705e442e0b83b09cb4d7b5c1fbe00cba6abf8f32f1b8366afe897ef024d5df4d06e7b97220f05f0eecbf7384b5f90e7d12defad7f509c68443556018145e0dc5d5a0f337b9e822fd27e4421ea2bbc3)
(pk 8 29 0x6df84121d0cd29c0d669b26e128653b0e0f8bd3bde1b344d173d77c8d955b413afc2cd482f9684bb9bfa6c67e6ad2bfa645517c975b52f41e9b0d4228cafad236df579fab2c5f220bf491b04f3618bf4361dee1b3886e034bd25d0903999124ba186e28d0603a10ac3f1a993baf494bd7146e2833411fd5a9abb013be15180541bf8895fd3506ff2233a11a01883370e4dfb8e0a8d99cc89d206bfae5c5c17af26c1bc6e18510386b5f892ff875980c89ad426282a63a89c5be47355ee92685d16cd0cdcccc0f034dedc2e89afb896161e738168af633d542e34d8fa9dc5921d7f5cb9aebe1b9115b356d53d541b437cb2c9ce8556fbff4f78ce033944a6c293)))
(pk 9 36 0x452db2d0c6f1b024ce5fc4b2730052a214bff236cec7351bf4582c390ce413e89e8ecd06fd24516c7a2a9ed8760a0d4f348ecb2ea9d06bb67b307ad186c3ab474bc159a2ce060571b3f17e8a1a048e99c2df24f987392612e6887664baf65a68a09a3147e4d0b22ad8ebe44ddc14dc8f43c8e86069ecd4c9355e8a6a4fadde7ff0f4bc07a58511eade3616bb43209fc25cd5b108f534e89a16b301a1fc8fc15ecd0beaf3bf55c61d4e76bacb81c0961d7192ecb573c8557b616f8fe597f3c3f0b1fafbc3f3a3d2887f73e69361c6c1bdfdd31257e1c6146c44b3ad1ebdc34bbc09269fdaa6be9f5fdd3125799ae32984fea82e357f83f5a6fa1c9f896b868f6694c2c8e598619b0c059ea9c3c47acc7a22d7af2e62ffded565a532393e44dfdfe0fb972b48a3d0b53f13882fce22669d7c996931121a45beaf61c824387bd23f94d1572e4286474b15f3445ee7a8610b2594c8e3ab8de72107be44d6c6ad51fefeaa743892fdf2476b92c35e79a7eee04298093e1ce0daaa8502566165d87802167a1fe5898b687f4216596c72ce25f44f7b75a42e2dc2ce896138e707392e02b72dce17166fe17d625b67494d3ffefd61c7a479b))
(br 165
(br 146
(br 172
(pk 8 26 0x31d45825c26942ddf096bcd932968b7054bd16e367399463d1c8a31fd87cf9ef4ef99dc738fb7e3961c1a61ca6e5fa8fccff0533e7a97a8db287fa77dbe652bb8561bf1e6420bc5af88c8d9f62e539c45df7be03f7d4c3f9b0f43dfbc39fd5f2f705b5c969bad1ef4ece1e85d5a3e259dc1bf60f1e9e6df33a0c052fc2e2f1fc501e159df7c1f0b82d5f67c8af55d81c7a8d26a20fd1b2fe2971dd26ede9ad70fa103e380fafb3e3f26a9dbe2e53815eeb35cbbb4ca3c78ff26f9ea2fdae332f3982b58403b68bf06cd5aa3f7bbeccf093efacdf0f0dfe9d7c98d7fb0ce7f6be9bbf39c26139ea50542b68d01dd206c3612594d94ee2e956b7cca7055cfecc7266f8987945ade343779670e29c7dd674b393242966fe50d5bdb)
(br 210
(pk 6 23 0x9adf79def6deda28bc166706daa5cdefe21309ebc8b325796413b7cfe157a401a0b899b1d459ed5a03a88f4eabb)
(br 218
(pk 8 24 0x21d8971ef5e5b9b43b46caf3f839e368b6af96cf772a735338149a0bd0cbdd86605e90e8dd7887134d339aed36b9ca72d89f7c5908de38ffbeaa92fef12e720166cbd0fe28cd8f6e7a43ea5ce171fce4f7dd2cd952c5269c51992cc330796f6fd2e1ef739a065394ece860b6b8fc9bbb77e225380c7cee3387d55eb21b78baf793981857c0a2beb9def2ff7d551f53b9cb9c4ffd4b3019d5d634c743bfd016539cfda89b7e97019efbe6dfeb84bc70b4e4738879a7aa6db)
(br 178
(br 222
(pk 8 23 0x450cdfbee1286d5587cb0b7edde8d9ee1f018f50ec078a3325a64cee4726fd392c44cffe4226750e40c0302a1d9d4f7c5210f8f47b86fd0df4145b27364d9ec06ff53bed0ec5c990e61dc2456549d62dcd94ea9720fffc24ff86d09ac203efaa6541487447580f0ee13760b7f39f916b3028d11fa9c0b0901dec1f9a482dbeaa2d41532f78560ff38f6072107a369914eb0b97ea880ed177)
(pk 9 28 0x26db0841ee7436533cd55a9de31f537fdc7ea01b9170c2341700e9cf44d3d4225c51ca64b2282b90b8fd6a545bcebb00ded4e423ea03d0e2f9e8687f1459bd24664fac7df6a93e93982c0f5b0cf281e9b3eb91cff8ad0f657b1738b9c0c458a49f50ffdceeb63f7da36bb2582c1e772ef1fcd4f7a73a9a3d6423933ab00c66fb4daf1c9642e77277650b82e420d9d5d2f3c7d5ebb1387e7f8f8d15f09d5a33173b39dd65c8436de198b24b33c500c66df3da6c7f0b534170b3d1ce09666fb53818827d4ee8a3d97a650acb9d4e538fb06e45ce0e76bb872b08f937ee00778f0c06f399e7d7f5a72187d7e0dd6c169a7a11b173d00e6dd43d1a0ddf60fa5a68fcce84771f8b63e9adf77e396707c2c4b3d8aa25d8abf3dd7097bc7dc32fc2745199ab5d742e7a338dfd))
(pk 7 25 0x3de0763b88e30fa5376def57887b66df11a330b2ad2457a46c738557be2b7c3ea218d814a52e70156e708d611e75ceee0378d8cc2e616f82b26429b7d846060b96457ae44306cfaa5cf3c49122e725e36330ba120eb6a083fa5cf4639dc973f546d569399cbe5da876f3def7f52e71b165361ceaf74b7db6bbf7)))))
(br 158
(pk 7 20 0x1f159f79e1ce3aab1970f916682cb287869ad6caa8370b5590bcf0159f02c69303c4e6882cfb1397375a6cf41d42914b777229054d87dd4347a160589eb87a3e3d4b9ec052987ad47485d6f3c6c2707f6ece132bd598b8cc3a5b3eadcd5c5d63f3389ea8b667031f33ddb)
(br 170
(br 106
(pk 7 19 0xa22b42c3dd2c7cca16370e7237c9d6f97dd59ef139c53e1aae71bb5f0d7ba9e8b21eb8d7d5175d1453e7a7baa451cb5f2b303db9f3ed1daa226237c9987a131f08e2917b4d484ede213a9fce1e88d5eb342be44ca75684f56e43d5bad84b8ad77147)
(pk 9 29 0x269769a426b57b55da4380a1a1e1ed381eced725be409beca606d86bdf219e52985a7d5d882bfa96e4dd444a4aacca1a35a13563add37b65983a59c8851d6f0b84e3d17e1e1e8ed31c6e1e3dcd8f7e722fd9f4f7a9655d9fd6cd125b90cbf1b9787f340e1fbc6b3260b8d22a580f3d3783719fcba9b7e8e169692e0789aedf62a41f94fa9aba0b4b4663d25dafad98e05baadca216e37c776816a60739289302eac2dc2d754ed5170fd2cd62f9498a0f8cf3f2135549445f3e8b70b170d9a5bed91b21ed9440644892f3acf40dca6db06f34f4a2d521768b22226eb33a6d6e1e29c3c4c7f6f1d444161a3d448161e66749343d6e751391b12dd4e4d41e2f09c2edbf915e0fdb23776757d836ed1982c344d356ca71f56c16c113471584b8dcea1ce21296278ebb2894581b5181ce96c13adb8173484a38975b09c1f0d638b93416a725b51873a2b9097239cbac6f0b2681a9c3c3e94446de83fe51b3dcff6c3f8902cbc0b6395f4e7b9f))
(pk 9 29 0x3df20994efb1f8bfe76c0f0693030b75f5633059b714276f94eaf0be69e81e8a86213b7fe4bb5dbe04ccc7392e162f229efbe8b04747f83dd54e1b8fca71f6a9a8c9b0e32e2bd3384edb3fde76387d324384a5e80ddd77d1473b0e32edb47b54ce138af52d07d4e138af5b60f1583ff2fb019ca7c1092c7e0b2da0edee8a2dd1b719c165b965c2d14e4994e391f2105acf34b72f22adcfc02d5ab49a228a2e0d457bd5ae902c9aacf78b984b716ef75b4bb5c1baf0bb268a16661982f15e7909c80a39c3b8f89c5b166169a2b7f90e1709cce77df02b0f030ed03539f4eeb66bf2392dbfe9b3aadcf742378bc13ff3f22bb8fa06a229cc20185f8a175100d15d434911b27d26b34498fc85d6d7a4e63fa6c61174bd09b5845abcea39c9b20b29bd5507dfe0ac9944847e32eaa9ed2e3528bb8668b560d1ff2927ec3873aec06ba33265dc98fe19e7f346b75b74b07d3e02ca75daf1b8b9e6887224d8a25eaa17db8cc9bbe6f8e70a482d36033ccfa7a8ef76bd3e43058b8874d0d96e8a963a43d73d530b68a36fdac051190aec064c1e379de36d527cb8d87299dc1581a591b3d15ea3a259f))))
(br 177
(br 146
(br 160
(pk 9 28 0x7e9cce95cc610ac0e7d954032f9f3be0d13ae83fae220d0b1c82e2854f91a61c2c1b6fa6961db32d795a5f8f9e9267fcd0599d14033f57eaacf46f5097eab083e7c953f669f4849f8f50b5107c7a347a9ef8a8406f9e584739065e9091471fdcf1976fd66c5e0f436b2aaf532a93ef399095132d050d213b81f720eff4b8bf7c8971707ebfd6121b977937fb1c2ffe909bb2119cf5336d0f3c16fd55e1a153d84909bd3e49a5ea368bee4a3b7ea6338360b6fb6c9701a1ae37d9d3873f9f3c5af857bdf3406f9c3bfc2d6dfb6c0b8987a6387a8b398ff3d2427c8b1dd87215d0369879ae40d9eab60478fd267ca329b82b7cf50b05a1bc307381cf52ad4375b93ebfd71f3999f5481daf4953977056dfae30d76d053c8bbb22ac23901a12860b338f9035d05bc6b62dafc844e60361d94a95a865f94ddce5cfbe02f6281bd3b60dbb1874309f613d461355686e22bff9e218dd35873d57bf50fc4b5b9b3f10ce06d70243ef7836ba7c932d97e236be87fb0a21b5f851eb5c7f4ca6d2f49701a6bcea5893829b61ce024f495dbb44d15afbe55bd27de1c268ae90375)
(pk 8 26 0x2389c2b871fb879a01a2d549bf60b15447f902f0a44e4224746d535b4308e947db7bf9e210488fbe75675587cad0bb5f2d87c552176c84ee7c82db6d7cce0900c3edb1f83dee77df1cbe416dbab453a40674ed96d39d0e3cfc77536c8e23e1d2f6aafd2619f6c2fd4e6802b3868ce4b9a0245c03227486e23db7da3887dc6725b542ef77dc506fc4c7aa8d711513b94ff451752d9e801d6bdc26df670d59717dfaa61e954871fc2715af88cea13db61c7384d1ea99d5157f025be26ce236bec38fedb714b80bad6ba684e048289))
(br 158
(pk 3 5 0xf93b8739367aba3f)
(br 170
(br 106
(pk 7 24 0x132d10b32d26420709c139747baaaf17de351d7c1b435fc269732db7147ee240b5d65a37bdf730433d4faeabc97418fdf62616b7f39d6269a3e1e8f5d51fabc4c27d732d01d75ae3fb883d966beccad755acf83cf48c6ba7c5575c84f87c746e23078120709c880b89549abac610241b6ba18e8884edfb4768f945a6d59f76e9625b443ff226935b)
(br 196
(pk 8 28 0x7c8fc85db0c75af691f28b0ce95b4d6be4213ed8d6e96503aed9cf97b346adfd439c67b726d786f260a9db379064c8ac75fc39db7e6b17c3595ae7efb2985954090183f1559c3f26157e52c01adfcf12449784e36ab2b887c9734f45d93e105a2cf44dee3f7c8176e1f2585aed2d9c59f31c0da1acad46165b6bea2344f6121f93ff65d2f298784b7a914b2895f32dbde7b3a68122f9f81c74b7fc8d53e5fc6846bc4b2627eac87ef09da209d6c06353d1564b38ae8690cab3bddef3d3c6c77babda37122a7d56f9116887bb645ca6df59968d0b06e16a987a4f689b84ad897f61e6d83cbc01933286b3e6a9f17ade252d)
(pk 8 28 0x1d22de2b1686e6a3adb1e84d1b59c0bb72984e2fc12ca155b0fcb70c440fd4d6ef739215d6b81ccf956391c988b2a1a5803259d39f33896745ab711a829613db0e03f204c6e2d1181285eadc84d47adb0b62dd11109d96bc5bc768b9cd6d0d3e9ec5a030f8359e8b44e0729b6fca220a4fb6c8a68e7c822f84eba6b2fece1eec2db0d25b7e1ea98a69642f56cdb074b808fb6e25b3ff2e2cb34f91e9780a8dc5a2f1584eb72588b2c486b2589938c5a22ca5b17d4ad2434928b82b0ed7c415b7eb7144db134245a07adb5d4142616a59efa4046b09c05afd783de26b2594d956e5b019a132f00db60b61c056ff267e252d)))
(pk 9 40 0x7c930183d7f6aa29366b450f86b75478738f9456e4d14535bdfcbf0b97f32e35b38e8eb8e45e9d14e70367f345af8fec70b615551ad041f6a0fb96aabc2c2185954612735fd0a1ce02834cb914fe29a097e1702ce8b739cf5356a861ad7133cd0ce034556afe5163a1d8ad5e754b3e4a68a2712dc383f2da69d0237c7c5f1d5a4678ae2076ca455b57a1134fc09dba8b3d9fb5d0a835d2d84e0314aea546f1d6b6aabd39d871792e2475450587f450fea6df14efe29c28cba24754b4e761d5ae2f7cd5542a042e339d0565eaf6a9e813b921019a8f50d139f0fd158742ba57f6f8361686ef96b8ad02f3a287c987ba2ee0963d677568a1911ae3acd67c0b89f426aac0bb5dd364b8d53d0f0b179127e1d030e70b48926d135c4e13df33a29053e2183f86428d6be1ce048867f142399197569a85a3c5e0466a9699c9717babfc3c7a05e3e89170e3f9048a855e13b5497b647))))
(br 146
(br 160
(br 184
(pk 8 22 0x4113a9ab5bec38349a2a198730faef7be55ab9e2f8a8c7f5dd7cb2e2f8fe414356ae7228f46e09f88a3c565dc1487156af409058be3d1849b7ec4dce6df50176c22dfca6ad208a36be4b47cb90d1cefd4ee8946d578b3b7e00a2fedf6dd5ee1c2b717ea09cddecfae31651228d415ce6dcc8283e776fa85757ac38fc7a6a22fd46f03b9cd7f0e443cdbf503c24c3e7c07f99b7c49b627c8b36c4d87449b644ff57c96c864117e9c44e565ce7e5f9b79f0ce6461b5227113bfb7e1fc5f6dbe6517cb6fd870de7183f1be798edf32e105b6cf19d08be2e703451eb7dae3708c068a3dfb8d9af84636c7bb)
(pk 8 31 0xa75fcb643bec265502f612ad1f27eb7f2c909511bbc1cf8e770bf1b1050928c5ce3927be0b9ca21cec71bae3166120d90efb5fcee146374aad4bd32e03e3d5980d2ed76fbe61ce377dab41c028681d6d5feec8a1bfa0a314095977e8be187e44b4baec5b390300d9c5bab146654d9f1f2a7be0b1706ebf9050997e0779c844686bb02f4a24e3452dce151ae782ff2220debc6705ea1ab5fa854632f2f4035ce392c8a71b1eb7d1277dbf10e412e6f791b0b4bd7e973888f41b17df6ad5c64bb7cfe25cdf53839be4c8dbb9f32f45478701a59bfa1bcf0380dbe1b8a8c35bf9dc871519086e97b497f28bf58e0b90ef781706cb23e0bdfdfa2a817a0fae705cff95807757523d105522f8fe30bdeaf5bc2c973bd4427a20a1ceb48dc2993df67c4e2e761f6c1708ed2036fa65f68d8a88806378b82b5f))
(pk 8 27 0x10e3e197bc1bb65dd5650dd52015abec4e55eaea2b7db6f3bed323f53da4016be7bd0ab4f40539768fd4e1a552585c012e47c35524b6fb6c99aa86ad29809fc8311e9d324b7cd747f2129ad88e1a3b910b07eaafd01bb6530adf6072d932e50e361fd4dfab6c46e0a97a86d6dfb5f5cf79cf67a0bbde2f86485f6861ce298dbf9b7553ed2e651ecd9947adb0e76a92efb01c6e1c1fcf58506a1c2efb6aaaad7cc21eb6c1239428e4f6299435aa0315403177da18c24b9ec09455fce788a21854ff59c07d4ece765d9f4c8fcf56f9959f28cb4ff83e3d87123de438376df62fab59d0d562a92ebf9abf5696f87c07e48900a308f80c871fc1684b88692df2db41))
(br 158
(pk 7 23 0x25ab64d8a9f8ebc5af8375cedf501c69ac2c9b1395a06b72504a554ece67cfe5b9d54c9b4f8eb553ec36470116c8e02138bcce033a5d33aaa02ad651d19c645e848a022a5b5bca226211a4f933c55523a3c2777)
(br 170
(br 106
(pk 8 30 0x67ae9a3d75386a7a3e28f69a2052ff562fe17320dcfc6b9ee52ffe7bec3451e29f46db992e6ba1069183b458371ebed0cd5a359be62f8a884fc7625aee21aba6bd483de713809c97a2d95a36cf8eaa45f5a625e70d711707ad7d153ed711aeb91c82704f5ead7d8bed51d89852e87f1209013d7ad2e21acad5a2a656375fdda3202526dcab02c3aad1f892603b282d6c01abf9329aef987d32a2dc405f237394b)
(br 66
(pk 7 22 0x1534e270dd0656b53e94f764245c67b712e6f10ebbb4a72653c48bc39d11d5b85c2c7502c6eaf0d09cce7e2ed1b5b5b86e7533fc88de8ed837037b7d15a48d93173ba8ea583e09d6d36041ce263a2fb44ce9f)
(br 46
(pk 8 20 0x15ed742c486ebe0ffc82e1645ed3392caddb16cd153aec7e272dd2c5baf0a9aa0cfa3f5dfc8a61382434161325be4163e33edc6c6706abdf6c16aba87c742e13f10a95f1b3d43aed91b03ecd322f5a44637d110cd8cfc5ae0d0b3d0163702f6d129f1141397f5f6c2fb432d88294efe3917f09259f7b62285a7d4e3a0303736c3cf59c4bad9565b171acdbb6838673d05a292c672a1755e08750b1f05c150b2dd97078699c99f31bb9cc0eab3e9ebed741bff57c95f31ccf4ed7131f9f2ea2703e2704ecd524b63b4406f98dc7a0397b5d324fc48b4b2e1a42073904f12b7144bc4c1ef90af56c7f2581)
(pk 8 21 0xc72327c3c23f91789906e21605a6d7ff38275b00f1b654dc4896266707b889f3d56bed14d713b59c6dc0d3d7126c2cb6db46dec5fca868961e26f90b87a165b4ddd8673443c340fb36b9e9d1e85509ec1a0eb74c88e3633ad9ae4b7246c34e41b81fc8372f145bb4a92d6e9b7d8bdaf122dadc98b73d403a910f1576378fe361a0f6d8b8a23d6dbede7973834aacdaac14d8e85c5e13f12e78bed11eb5a3f17bed0ca6265bbf912b37117bb4963f7c8135cce8a3f137c83d3e6d97f6debe02e227cf4dbd74cadc2d2d))))
(br 152
(pk 0 0 0x0)
(br 178
(pk 8 25 0xdeb448a689e97645d46ce1f4d9a209158ba1f3d1a338b8ba6715930687ffc0ddcd7f3787a5e2d909d013b9d10ea14107a271d771fb5df2ab210f8e78a41019ab6fc2b6e7fdfc1aff394be881bb5d0c8efd66c3fa36870ac7d6d79e6a688192e116ab5bb5d55239643b8706e438122fbcf7daaa4797a6f8971b91d0dac159e85ce2c8129b01a0fc83f157d8ebe41f1b4e70e71975fcb7ff5559ccac7a5587c7f1ea11cd78eb7a417c9a8fd6eee961e910ceb6cd8992c9b6b46dd41735099d0b07a3e26bfa5eadcd5fe22f90581)
(br 143
(pk 6 27 0x8602ea3fb5465d7f209566df86eb77da296dbf8972c86e899cf6c1ff1d555ac8e261ab7d144938df68a86d506e1a8239f91e96edbf67011f5608eaaa6dfba85c978d8eb8728b3e7711)
(br 173
(pk 6 20 0x763d13bdee2ed1fad2bfa182cd12fe0b69c56274485193652969cf6ad5b99ffc4382d64bdcf87f1700417a2ab9c61692e26851649c64399d7f7507c68b6bfa2465cbeaa9be3d4fb5437)
(pk 9 37 0xba0dc2c7e9f6b802164c3d1afb2245caf7d85f7c4f8f489b7f7f17dd42d1fc6f85abc72af83538690ade3faabfe0175adf6385a89260e7bfad87aba3f2121c4d5e3a232db7c35ae1ec3038feee218cbb047f2e76ab587a3a8f4ce3597650d1d42daf82a9ed7817c5ad09289121a2b390b85a9f67d4e5c4fdfc3d22774b8b9c2e2fab04b626b488512d61a1b8be1e8a2cf76fdb09dc4c4684b2811f271b5f0dc7e5117dd474773f806fe2db0c5a15d705c7f048efbe1ce270992e590d12125d12688eafead0de132f54a4fb5873b7c5f503f12ee16a09be895cf25c3484ad3d2be1817208122226bfad365dbe3a2703a4dca256e7380fe045f513c4ab4750b1eb5f0e70b4595fe14136b0d6d109c6eea2fa739040c05898ea3daad64489cff5b3bb3f6e688e85c5925d6f5bafe5b01a14a222232da27f92ddfe3d608eaaa0f44ed5756713e268e055dbf656e71b8afef7ad2043416b6a6dcead1d17d55527193996c823fa148e036fadc024c5f0e77c8b26768e1cd7d4efea410d3a81b0c4e0d4493106ac27be471d0f7042e7215db89057467815aa0ba1cb64713139ac3dc1768546d434893ad756810047498587489a3f31b))))))))))))
(br 146
(br 165
(br 94
(pk 9 38 0x5b58b7d872780df6d53559b4d7191df35287c430a54c015ed8b7c8e9a4f3d05ab44d15f27b8f88785067bc9f74427d2f018293d0faac06476a14ded0c57ae96e6474dd334ecc770190f586206ff5a6fea7a1f1982df24f59bc6838f16cee47672680f6f1c42a76533df64f7b05bdd0ec34f43e15820a86de6ff5a944f03082fcceb06dd02b89458f99bc3e7d510af5f1ec3d319b1d84e6f6d50fbe6c3a5c03410dfb67da395917a1ae5dd68a9a0b7c87c2b27bc6db7d8051a838f11e7aee0bcf784a73ae3eccca835d3e634064f53b6ce1472df1e33671ec6f3cc82ca0b0ade33b87dc48ea56a6fc5d31505713d0187db642dcc2b10a899c530da2994159599ccac2cd70a69d341654dd179e96f5987fc64ddbc71bc82e3e72de69bf4d31f14dd2dfe31d4bc7533a8a1b451caad3c7060fa389e0615acdb7367cab2294d03e4cde86670ef692e1a7b1edf4fd1eeb837dbcef740d2daac612fdbed556539df3ef79e862cb5d363ad7d5eea453f44cea3edfc38fa6bc4525aefb189e93d0de7a72cd4e311f6f9dd1539c7d4fbc3be682599aa9df3288cc97032bd341bdb2303d23292899def05a1905e73d9669e4b9d4d38adbf89)
(br 176
(pk 8 30 0x7522a6d12eb151ab2ca417f86882856477c94c0f1dc864bc77094fe727a6cf47e4745657c89ec7671c2eeff1aeb31df49bed2908770f8429897f561c29ba8a477686b5c7c27be98f0eddbc427e381f48537b61ff413ca4bd249e53ef56a2b55f6754764b2dbe4ce2fab23a1ef5b291c87c71daedef4987fd4bd56928f38a643d530fae30acee8927abd2e21d93c522c91def1d2d87ceee0a97b1b571d160377dcc9769c74876e78e1d75ad87ceaaf0d7f856e28f1649732a3c5d0f2e6ed1d6b9d4825be925c5935e8d75b8bdb1)
(br 84
(pk 8 29 0xb3388593d1b45226677d84d7e1709c535f4e36dfabc970f7ea99c4173d25b7dd34144ff900a41474fd2583c974d88de3452171ca09ea68a0b119499782ae347946458d8eafd7da364ba6be606217eb7d1b568ea0fac4da8964bae2538ff2be5fe1fc7d43dca1ff55fa2efb8dfe5191f458ea1fe6682823e3dde35c167a6fc076b9733dfa5333bac7ab31f5455057ff8cb6b6febcd52ea3c5c8746c5f5693c3fd7a299c3c33fbc7a1de2fd22a1876c447b10190dd5f2e9298dfbacce34fb29f1f6c2eba71c3c75d62cbfc34eb3d5b448fb132db280a37ec5872de464289146db41)
(br 88
(pk 0 0 0x0)
(br 152
(pk 4 8 0xd520b5cb6d799d5afb0ff341b)
(br 72
(pk 6 25 0xfe31cb6fb3b9d0f1c2e0f935dea6df31cf31f6fc3be380a745df593c66fca4c7435b9c29cac534105f5f07b8e4602d6ef46df2670adaead2daef7571e94da8b44bf587)
(br 109
(pk 6 18 0x237f877427fd4d28b329c39147bc20ad4aff3a9328290e3f93daff49336d5d0f80c4ca4eaa63baa7f42a5d5e5c8cb094630f4a63458e115bb5eeb64589)
(br 188
(pk 6 19 0x1f2b6f152a73b5d1b505236e6ff2dab628c62237f961772956d533aca64f7fbc7c27dfcce9895169b3fd12c3be697)
(br 103
(pk 8 27 0x524deb344d2bdc993f9212de74bf5d26d5d6fd396d9a31d1d5a165bc84a263c4bd4df86d31f7d40bfd06fd8d1674d05292acb34d2377037234480c2b354f0fc2b9b3a4fa15b8ef423ff0fc29f978d5e3d3d545a683ceed7269050593dffc22ef86314b8a4956eece5def1bde31bbd0dadf545e8dfbbbcb0accd4a57d7592edebfd6d08653c22b5314a07a991f1cc7b8c0f1dca78823e91594aa4badda033a4fa89433a94ca27efff2e08cb7b855f11eb51252357694e9dbd7f86fa518bb9613a4534177301bd2a1abcb0bcba6b5dda4615b7aff10a9a24a3)
(br 92
(pk 6 15 0xfb4735e24577578c23b9e85f4f25c5cce8a3de95b61d89b6fc9e9b78d5efd25d4cfb07a0c47d2af4d769f484a4e9e2f18acfd4d3ebec0c03639dc16ed78ceb3d5b)
(br 121
(pk 6 13 0x1959c07eefd4f288a253a13d2948f1ca7df164515b456135390a398714f1c464bbe6ff3fd45dc7129d29460dfb88c77ff55bb595d613ca54a4df27cad94ff6137d85b1)
(br 133
(pk 5 13 0x7fbba0d75368da8b0185366f9b733fd45faaf)
(br 234
(pk 8 28 0xa2528e1ea523bd28763fa73ada8e86d3abe50dd6df5c71de8b184477d8192e4f31c8da3ab4b0bf54588f6d3a90ef88b2ff621668f4a20ab6a1bf497f7823c3b625d8a650b25d6d01a193c305291fce95117be7c4a57480c9731517ef1659c655bac061fd59df11dc49e20a6a1fca4e852e2a2fe4479b7fd0501646672144be67d7fa6f731c4064f18fc82d74eef9a6ccaa2dcede195d28a8f8edcdae9b7ea193df33b944fc5efff2e528a2eefd11d172a8b1fd5a11f5829236575a9c85123f8bd375605d8bd4c7033880d3d0f2b07484eaff4d948ac3ba39ae0b35ddd75fec4bf11ccc2b12c07d6df4d433d)
(pk 8 24 0x298f5e5d6f7105ada2cbdeaf6e63ef7c0fc8d88cf28870308cf4e2165be294d1d41545956ee892908f7a01cdbf5f37f8d54e35e9f2a6c8451807458e85051ffa496c442a28a23ebe2cb0e4f14be6ee353a5dcde0f556ed4d01aa5667d1658ee63ba9bfd134a1f9be74bb82d1c5eff25dfa63a6c6f17aebb4595594ceeff7cede3f4a56f7c8cb6fdf0a4ee02b6fcfa0b5325cc7f2ef9f8c705c75294621c0ca2d3cab0c7a5770f7fdda0be9296da7d014066399fec3da2dc4f1ba47f2313626517bc6379ddfef331dda379f5fe2f14cfcfbaca6cf731423bc4a0c07d7321c47ebaed436a3f487aa2debfc97317cd362b))))))))))))))
(br 155
(pk 9 25 0x547ac3b28df94ee3f7cb544ccbbe58409568684c0d1c5316a24c3fdbfcea63a6d87db3a40e9711ce8062fc37dfd1d146737bd6d46d79ef9239172fe88f6f0c241409068fe1fc5f437de5db1f6a63a866614c68351f5c26cf514354d2e06b5d4ec735238ab2b76a3c1df7ab4f4873fb82ae32d92ec669fa184979a87a610e13058e8ddbe457726fcf0e9547f214be3325d4c7487e989bd33d46c2e0ac5fd0f56f2da5f79edf078bbc999ed521c3b9d995690b4c1b622254eee0b9d9a1e8aa9c0c21df4948a37976dae369b0efd429ec466aa6838f71e13b3152de06891a9e2da1a74bbbfcea584e9f7290e14728bbd29d37f6547957a03077cc47d77d95aff0dcebf86a79edb61fcf5a6d845f0ed685fa44c1e679e31ea790e7a83a7b15be9a2ef2786cad2dabbc4c2e0d84d0e8e2ef6a89b7c1b07a6fbcc753a1dbed1e5b656b8ff7f2651e59622388ca24f9ce264a23f474d0751e2a36f988fae1f81bde7b1845d3a9efb6de1c189e86c99df133ef6ca2bfa1b852f59)
(br 151
(pk 5 14 0x1369ed52df4abdd65b23d650d0ad56f28868121f13)
(br 145
(pk 9 28 0xd3d55683dfeb3a72922f5d0b9f4ac86c3fe9eb246fd153d416c42ebdb0e5301657d8eba42e29f66aed998addb9a6d8fb7ce94b15e74991601d39dc9bf70d1f53a6b29ba62f8e8535a578b9a66614f10dd6d1ef5f5fd1b236a6b889aaf865d74e845b54d7ad34df41bf8d5611bceb3a717ef1c32b4cc1ceb54546a75980c34090ed641b77e17357de4d336bbb9d65c5f715cfb686a375d5b41b5973d4a65cc872591dc32e3336aacc07d20415225dc161aa0a28c5fe903853c4ad25b7eb4a374a03806f7fa3b82cacd4eaa1c6eff3e967562f568e8eed5968fea7b1b8ef328f2b22c1c66165cc07d72e8f810af8be3ab77813d5a60d9ab590f8cfcf0e80bd1d2732e75497379ead6bafe43b546e7f3cea2cf1bd951ec7788a2cf632eabba6560e67973357f9443a87599f4071f7115a70371deb21f65ad3712aede53a70d3d8ad2974ba75087f25b5668235d074ca945e0f5b4550d7103629e2b34e4b198ea681be947268a93a8f5e92cb4c73d5a74c495b873d40ae5c2d0c8b4d335983c9bc45f81836a72398f15f6db85)
(pk 9 35 0x13656847d19d1f2242df64b8a7befd3118b7e3b578f544a65f68ec683c9b4c79cec5018fe6a3deaf80c8f94c1c6a011f70abca477a51b89b2bd3b9e329d33c732339975dc8c9b8503ed30334f3e360b8d44c6ea2dbec4f679d34c446dfe25171e1bd523402152089a18ea1311995235fe993d80d77714246268cbfcf67d119489a3e0ce695b7877a4ff159b1ed87df47d681be6c0dd5fba047e159a8db8988685ed1a2bb85855ef4d9fd47c3334bf26858fe86e90126734d2fcebc60f83e0f36708d19b4c1bcc87bc7c66f183f9cba1af6049a974e70ec6c8a5f06e556faff12382cd429c25f5fc556fd985f450f34d8e069e1d2e90f349769a9cc4d5d2b62382d1ed36bf5813774d52b7d5a5227838ee8eeb019ecb68f07b2b8a9cc4d745599ed941d7759b5fc6ad3ed6c9947430753da6479aeb0780dad64c390a4f6c23b03d3d8bde86fb428f4b)))))
(br 166
(br 145
(br 153
(pk 8 24 0x1eef67d0d478ce9f4d16d16e9662b1ee9f3ddbc4f9bcd43a0db30b09f1a39a71196c5e9728b5d13e3446518a7673193e9a4f05ae94edeb92902c1a05fe6a672df7e1edceb9ffd63ff29cd287bece9dd63ad7355d397d8380e060cfb3396bc43a8d80ff622c74d17f72a72fa631f4c586367a81bb682d5e9a9c606c776fc8dadaea12e3f532e3a2fe94d8a29cbbf1d155e9af39d4f547a7c076993e04996988d6ddc3f93e72876639e4e315186e6b6582f17f4cd61b812ff75b191def06c6b1b02e28a90b2302c5c036d02fec8bb69a79ed3670f)
(pk 9 31 0xfea9e27adbdca24f9ac06875fc9f1ec3eb69af7453599db766eb26b936c685a751d26a100d5e9a8a6b333b8cf72e1525a68ebbf216b9fad4d60dae93e370cfecaf3b9e9c2e6b759c8b6eefb6b908ea2e584b5bd53b2d1d72eb0e69cce755bc46524d333ad6d1e65bbff8967ea6887a526a59aaf6b6e59739d263332691355a6fb7e9bcd7b7b6c7d9d5ea22d71d3db393435d252a12a1a79687b30c6e53e12d9e07944d4f01eea9cbc6790e021e2b6cc668af785ad75d4d3a90ae5df6579d2eb1c763de96014f538ccc652a68fe02b6bb914e8763b18ede2fe24d3ecf61b15e79ef6d167140935a8053e0b437ba453a37879ff5dc343771198b9fa4f8de0f715d7b978fb018ec1bb1b2d7a8668ae3aa6da591d9faea22b691565fede7e595a46c961afa93edeb9c6475fee897c46e9a9e35670b))
(br 141
(pk 9 27 0x4e7a69144def3193d09f627da05abe8b04334c63f7cdfc169b5e7654f80b4fcd5bbca64e37226db69808fde765c717f579082c04bbdc6b50edda337cdb4420b0131bdef393c1cdf3ea2a9c964fe909f5827b9ad65456ab70e22654af777f9db95ca6d13e7e7cf9c72463bf58c6cad0ece496849e3941bde2f53b888e69d0969e7cfd93e20f48cf6a025b6e3058261a7e630b5bd76be4e5943785a69ef4b3a52208ded396cea3aeb7cb8b04466782eb40473b676931795abbe7108fda8460b8a53b8898cdbecaaf1ffd913893cc7fa258e4e92e535fd6eeb6096c0572ef39b64b4210b1afeb6b59b7f64dfd3f87df94193e26af4527d98c65cb85be55a229d6a5cba59d2fa31fe886e8893c0d657588b4dfa17133f5d2e8eb51aaeada9c3cef3139a585cb99faebf56d1103e9cf74f422594d94824f06cc6df7ea0d740e2f539abe8b9aeb58f3930b1b8b675539f595c4e203d382cc7ba5d772331c47565d16add1e5d51b310a9dd66af91d3182dcb5c119309b937c769d94fa53fc822355e6b29ad94e3f6a20b18e4eb5b7a8f529cb91ba847820eb9d7ed1c8e8fea77e87ff7addae6b05a2cdcb)
(br 139
(pk 9 30 0x38abdf6ba071bc542e565566a4746c1b1fdf21725b90ea3dfaee1a995ba94f6c75d3ec3cc629becfc531fcea6976df147b2f03dc8b08b9b93bf21e28e9d27e2ef757d8bca64c472cfdd706fcb0b4cc2603b91d43b1fc2e631517a6a784c3b8fc9bedfa1aaf8967f16f3f0d258c27a8fed67d3f4bc3a1b7871b298facd7836a84c775d3eaadc9c5d5825b1d088e83633eb26b59964b3f83ae72974561327bac3e8a546bae7b93ff4071d44df766eb3e8e8a8d3ad1e13b38313def6f04fdd52fd0c92c30b50f3ce51132fad13c1eac852ee2ab8d1ee245393aa1b5c4e8a30983897d6535bbf40866aced837e47811d3d804a9f2b341cd3eb91cb5938c37f7f13fce4b874367560a7c5486cacad8fc0de08fe261189a3bedee25cfbcb7bcfb3fab48f8e05fede765aefd5a7d3533d820f5bc7f2d89f583fadaf3ccf23d65c8268e5b4f2b28b060ff961aa67d913eddfa285daa1deb31b2368e53112b27f7c93e524966733a569567)
(pk 9 30 0x7d887a77b8d7a444db5cc269e53ddcb0e999be5e9a2a42353b8be4f79c1b11c8c5903dac4f1aff2113e68ab39fe03b500c3ea735957c88c05b62f19ab2fa0a51d691535befac5999dc87f57bad0535f6d5c633a1dd259a0b04b6639fa78fa663bb8bfde752b50a89eee23338de0f06d72e410c6671bde7e5015fd692b4693c72825b0cf7f2207f19a43b3f4276f5bde71113390406741fa7db8438fe469a169dca759a69eb4a59d78b3235179d1e6a37b145089ea30ade357bbbdbea60a4b5e5cbbc546516e6a517d669af3a3c519effc1687487fd57aa2c06159491329dd6fab37201db9d2a53e9dd5eba03598464d825b31edf7a292a5131d19bdd32b7212cface788ceeb1d48cc70b94c9ef7888c635350bfc11434e71748ac42b68f98fe747899feee31dc44dee16ba946dcff2ccb228cbabc325cccb3fbd4590cf4c044267b69975ad77bad25ce59b91d5fd35ad2c9f))))
(br 158
(pk 8 24 0x713ecb61bbdeba9a4f8893d0b144f771489b2d0f91d83507718ec7df10f9fa5a3a878bc23038a28a1635a57723b9902d1d8b41ac76ebb63eb8bec2d0fabd4ed70293e2de980ef3b2b2d3b8c7344c5eab0d6bbec771f4213099f8bc1e0db55a663477d7961b67be3e5b5cd49f1531be5a6ea29c7cd936060587eea378a93e4dcd1d40da6f96710998ee3ceee03e9a78ee0945079a7c443dc643b9713d8c77ca319ec540f366980eee2d1ef4ff607abceeea07806bcc61691d142c7dbceefae4b4551e105f394d7181c2c7da77596c0b1ad74bd01dafa669fd90a7b06e7b3186e5f134f282f3ed3a10b38d88c84f696a785a6cc2c07f38176d3ee9cd7d3e038b451e2ef1d974ee01a79a61e8ecd3af21fd9991e0f2dbecea7a81cee0b673d)
(br 182
(br 159
(pk 9 26 0x6e3a68e681cf62a6ae4f526c543b0b2b50ed6d7ba17f9f50c43a657a6adc0b7b4b2bc163a7f1f8e49fac9348627ddebc0f43be20ff374c29638bd0da2210e0e51828d8eee9f7f8ef523bf11fe1ef7593895f593e85c59d7c0dd3e22ac897342cf40785f750dad7dc4af92c467a0634ebc74af4b6be7a8982c828ab6adbbd2e2335a4bf2cba9a144496d73d454d130f46e2fa18fe3a5b41be4163f9b03fb72caa4af1ce3afb7428ec6c4daf0b2684637aa111526a1db88371a28e93e0dc1c4145b4b47f1d83fb71d65a2927cfd5d3afab205916b27a8ce60906f871fae32e6169c38dd5a1650e3f8fc339a89abfdc36e85432df739a3d6360ddd22fa58378ec15e83ba51dacc52ff41770a36f365b8bc35d23f10e3e5b564ee3d9dc17e903f084f905f39c9d3e5c1ff4a5f4c2b4ab5f5a482236e3a3f10e2a3e151a4f8be72850389)
(br 151
(pk 5 17 0x13e9af73afb299440943118064c976b8cc4fcd92c3e63)
(br 153
(pk 7 27 0x26b4e247b98c9746def03bb9eca70f4f88d126aa943b3d5ef5684bc39ae177eea2c9aaefd66173556abc5f7de98749633cffc1b1a60eefcf9c37f9126aeaa4fa7b55eb887aa74f43ba7cfcba1bbdeaf1d21d1206392629d2e26037fad89b0b69ab534971ec5)
(br 173
(pk 7 26 0xfdea9633179055e830d12c0dedfce1a0f6542a165a9b2d8f40646fec0e25b90985ab5754e5c63e5556b887a1e2a5ceb9e25d7bfa8b2b494cd61efbcb63b858c6340f720fc6f0a18c6f1dacba1cd598d61b099135)
(pk 9 28 0xab891eae8cdfe0f23bd365a5b6cc3e1afbb9eda712355dcf57582419a07cd87ae4adfb26a3b0d91dd3830cd069e8bd362e9e9990582a7419f7560bf6ed53a53a0c3720eb8832f42b539706eddc4d6b6e70781c3dd353a0d367f268967ac117c76b48ed56464764391277a43d69f581bc492dd62be25dfbaee7ba47c771e83c9f42b96312c4b7bcb9df6ab00a7b11a6cfe1b35d20f2bf4c5f75836590cc96079f6c67a8ec20b1db982410b92c88836303adc091f2da10eb340bdd6686bdef70bbeceea73d2988bb50ec7f1647413e7a3755bb463fb5994c669a1eadffcb70487a45c63b0c28763f8b25335115cb90e1b0c675428894d4e171d038b20d9e8f96c8ed2e189b421e6375388c66ed57b5ce474ba85a19d5bc3a3e4dad930cc4fb19047e2c92c4c0c221b898897aa147f5b4442e6d2565e696c890b0245b8fb8bac7a7157e98375a12fa55e3f87c1b1126859d04b21b970f7ed7186e0b59a6c7631f58890e049c87e1896066b1b)))))
(br 143
(pk 9 31 0xab12e21dfd6df2cb9dafb61059eaaf12e6625e18f3e5c505dd4cb25d0e6938c7a05a977bdf6756bed84f505b3ada0db6fd696d883afcd7db9cc9eee9b70a7395a492f4caef6d7585b4a6b6992ef3a3cd46d3476cb019971e477d2414e71cdb47f1d25af625ce173b7e749464d111eed856216fa1aac1b1991c440b8a339eb540909a6d784d343c01e5fc8ff67db03393ffe9099deda9e659096d9a75e715ef972f674a95349b9474444c8a0327a696141057c2f3837a60d1d5b63b2909acecb1333e8b7f85a7743b750ee1bf01bae58a89996269e33cf5f6112799b04cb1e7b53eb3dd182871a19a69d0a9d4fa771d3583fdc6a3d9fc7606cddbb7533a56e4e32e7551b5f059ea47209dc43ba4386dddc4e7a61f01534fa21fce511d63c858e21e6c7d72a626edc8288757f052396e7b965b9dd353c4b93ccb6e3d8da3282db7f969a3d6c27ab8ad24e344dc6b689e1bfd375b7c7a7d4d80de7479ecd6751dda63d0d6bef799ef99350eefc9f6e3e5dd1c4159db7873e4b9ccbe9476d7db0abcea0b3d535f6dbf5a5b6c64d1364b9376e9eb6ae5ceafb0b4870a93c6b6e75139a01fca98a68eb4a3b5698d1241bf9f71b)
(br 190
(pk 9 32 0x3d03879a68cd594d99d8ca6177db2c4b996c6bf97399c87349bf67dbd55e5292ed77d9eeb27a538ea3b5b23bf9d323b4d637bc1eba170d712af2c3fa6158ceb686f2e9b1969712f34f431e9d29975957c5075347e1f007595b476cb7bf4d36e2a5260b34dd4cbdbf46c1f959633ec3ff7cd0eb575a6dc74d966587a3c533d1329a2af7038fa7a1f4535d32d83cacd79a6eb74990d99627e73ce32c4d0dee7eea16219f9e7cb4d32c2d8ebfacd5a7d718edf36e4760274c2b27a5661becf51f90fa55e438ef4db09afbab88ff89725647bbe699303fae0f74e9ce47f96578187acef94b8d49a6a7aba2ff326a3a8ed45be6a50190b5f6e62ddfaf99d0c75d6248ef2c3ef9b716e9b6f80d5eacb0eea1b10e21f2d4ed84f55fc20aff8ed4ade87ba8db991dcc80c6a99ac836e2723a9cb7c06bfc4edf91d85667448f5943d2a1f32e6b51a0c3463a5f8a942d3e7f8680b754dbed955907b7cce30255e20aa70b9e8415ec4e31347685c457c76e407690476e30dafbaa6d5a150d0b6e69f4c88def6f81272f93199c66168750b265b1651bdb0b68edf20b5be5a25c23a334d850e6955921c7ee2bfa36235b51e178f6144b40c8ec1c2b30e9f47)
(pk 9 29 0x2fc54b686e957bea9c1eff00739cafabdee3aff9b3d06eee27380dae3972c2a77b86effd560b5f20a28fc436f9fae80c55ae4c1b9d45f23acb92eeb208fe43a1858eeff26e51785c7e0d82d65c0e852fd95e36ad33de74051106c347a727d53c765cc7bcfda65978525d6d0d41a9c2e220dba87bae034f4162f9a1ebb83d149b2ef751f97302d3605ae9733fdb82f114d3d1fe994e0b02e2a6fa4721a15ee99731faad6e3f8e98416efc311d9dc0eb2e7aaddef0c7eab17b5cfb0b0d41bfa8c20db7c056bf5e4310f5e0292e5cc9bd31fb5f4f16e69cdbcf06d350633476476ba9c9f65c84344d5b18475aee4983d4f03cb165c16e91f27a68a90e0480c0b3311477f210cd85594273bebed0ca83728e9a9e89745ff0b87aee1f4f6643d4f32ebcd10f29ef367ae58ee4fe93fcea1bddc2e666ffc9fe4c7e156f914b299352e63fa0daa3d09a786836f92385b38014875d676f8bdda830d9aaf20b5d4e338583c7ef91d49ba4b64fdb)))))))))))
(br 180
(br 84
(br 146
(br 118
(br 105
(br 155
(pk 9 27 0xbe5cc45762a3781da31ebb4b76af708a7a1422743b342564bc38f5f64d578a2e64c22351fbdce73e67ca945e533ef321c5eb1d4aa721cecae31351a5dd49b871305f5108dbda3650f1b08370df67b7f114be5708cc287fa549fbf4414a48ee55bbde02b3eff111bc37bdc9654f301ca29e153cc644b1bf1c2afa3d32cf352b1c334e63a9c6fbb22e8ccae45c9a0ff283dee5f236fbc6f5b5f663951d0e93133da2f9974e5742994fc891b6a1acd3d0349657228aa57bb2d3c27c6d137bbb40e2ad31ace73df2d9fb732c45d47b8d1bccf078a8341cb6cbd34ddacba50de23cf87a11b056a317da6ad6a6513b75229612c68e936202f4b7e521c3a57f432b0e3b78647ae4f713639e61be9db0a68ea239f1a878510fca0d11dbd6e119f89cf1a54cb720ded594e47f321108fbc1e6bdb0c3f0d12c028db7bfc3d3796d0f278eb97371b8465b445f63a1fdbf296167d06eb08ffc0e1137b461172262a27)
(pk 9 32 0x154257372ac51e836379f4052890c7b6e9ead0baa506156ac23d85a303bc6eb1309f8e6a0791672e5ba95377e8d09ca84dd3da8d56c73ccacd241a9b89f15ef03a1aadeeeb0784e3d2bea9658aa99b7bb41384686156ad4a511bf1d6f7f8995d76f713f46625bc8847b468c8f8c5bde60e359b4e1e7875b4c5a63a83476a2db08d48aa42e26ed1e8fc641a9e83cb995d5a43d3885a726ed0e81155787a2e47634a722bf8cd15d40763a4d3a6e573129c3cfa57c32f732cf4bf1556bb72809ede234e3ccf422af83653d5a2aa42a4c2b343d6a355be88e7fb864b7f6b2b9034d53697eeb5bc661be582e7acd07a1417e6910f7ec5bd73476ab4dcd4a4badfeaaf682e872da5432dbc351d9490ba94caffd9f15fde1133cb0df34561834aacd21dda0f150c88c52da17382844ea3db6c34dcadaa8b7e59986454874d623fd73476743ec88d42aaaeb0695432334c8e83ce58e4c4f355bd3272c71547f6576a1814b))
(br 109
(br 145
(pk 7 19 0x4ca788d7fe169badfa69a6b38cf15372ddfa6a31553cffcb32c66ea450f6a2589e55454ddd6759a486f352799dd7764dac8076eacb00b6f4ca6ab24f62452df960e7f89c1d2a325bed142e0be590eaca1b4602447ffb9a8e80ab2fd4769be5)
(pk 9 29 0x1d25e7ff6e9e02c8dd5a81c4bb7bc6b302f4627dd8d4bfca0786a1647523ccde3fd3ca8ebda0fd2fac14a78c80e3ae52c2524664f5ba6aeddb3490fa6a96bf822c08cc8745223a96ed34f3128aed95bacfafd5989e556f0caa5dacb370960b2376b2c76005734f259d2193d5a3b5910c248e93ff6e1dca5be1c234b46f6c27ab575982877ed3492885c4e08a7c187e4c072ec0331282bb537769207eefeb74908b54d26ecfd5e8d40e958eb6f08cc8d46d532a57fa692749ca4dc2217996560a07bde028be9a22b78a8ebb5449afd111ef9bef46f259fa2e4fd8425b5190de3f07a2a68a89ccb10f85a32213bb4126af51b310cb512b1b806fa439aff2de6e1107052ea9bbfc95cd246a57f2f1cf00e440ed6ead01d9ef7266533e0f2f93244320dd5c6b7f68c2fb161c2bfa19cd1a97e5bf3ecf0889c629a74f7267b8afe5153084b17ec15abb9d0c615bc4ca2d853c3f4d067fd9f0146f2780c614dc162e1fa49f8052af71841e3782fd2baab3c2112598b2d94de9527be996623a269aee76c22a224f072367))
(br 111
(pk 9 27 0x23f65fa1b2b12e6e25bcf280898e934e6519ea4eb3e51676f092467ff6faa0c6f3e80a21b7fbf21c9bd64973133892092ce9600a556fadd3cca126b24bfb0274b8a7accb32cbea932de4669a02d527a299c2c6f6a05a9ceab77f8a44353ccb5187f4bca26ed27d9994248f3cf8de5bffbb5e71e647dded469a4ade11806f3278eaaefd1e6493bbd9ef39ddf9f08d5f508eaf46bbeb9665b3b5a497d27c612f2d4e02df2be86cab35646f1f79699eb1abdc6603c205cd32a2fe9d6873ed4e2747653a78ce8319a3b2780af19d13c704477286791f6b5eaaa0b1999fd63af2d480d14ca229607fbbfcebc719caff08e8612683cb2782717d9f5bd1d93def058de27fa7d197aecc076df02a88aa82f2c970a4ab2d44eed3ad44cb0f25a3b70996de3524997c663a789d5809daf6af416830148262d4663574925acdee8ec13a7badbd4d244ca2ed2a6519)
(pk 9 29 0x3dddabf35cb0c93c44c4271bed4b0bad956f4dc27768137a5556279300b4b3543eb67cb7878969e378ea6809be546385feb2822d69ca7ac8044f655be9ca2ab0b89c7bd382c9807b7d2c4477289bd2957bb46ed34613a2bb5963a4bc30cdee4b8e84e6267949eb149e39e078149db50fe4beef1a8d6185c05529473e11289bcb7b28ab0512e5bbe1931d59545feb386a3ace1b8cffabf8096121c22660119c53bbd89d76635aca3b09ceb27f668c2f896fa3d668098e744fac80a6bdeb13de6a731d9ed534902c9f561719d4f94cb2def355b468a6a0b6fa949fee7a671109cfa07e58beeba705a28363af712d6217047b5ee9633ed18ab4e9e13b31e89f5612fb40c28c28cf4960331eaccf955376fab50fe0295fdccf776b1e8b1aa1b7c756f7b9b22d2f5182bf4a3ab08b0a598a8b63bdd1daad6795cdd9524b0719c25f3eff4dd6f1555833b09e660afb1fca73cc05665ceee7015b0bec4eed5643ace11de98e224c78e9c32b7accaae4b7febdc6f83))))
(br 94
(br 109
(br 186
(pk 8 26 0x12e4d5e7519cea2bde93a1442b391059a826cef792cd76c22e1c61324e3f9737bdb09845525ca95fa3d874f1ef309af2c3dd2e8de596fcaf1b88fd9b66da1d9851efb659d5afe7825e4eba7aa3d2c5e9af3ce52f5aa8d82d0c9f73cdb3d0cf97d635d65a6fd00beb676bd5cf5d773b2a28f45ed34761ef0b75651d7b94c523087527d7cce6c3aa03cb1a908eb0e3d118692b9ed34f099afa7b0ed34790cbd06ef793caa109bdd6fb54b4d8711a3c97a551785499971dfe8ceba0b03b721305ad9f6ba44cc114205888614b93d9c673d08fd89623d66a9f50c97b6338bc6f75bded743fd1fe964de3b418a9d725b391ddd02cbc4d66d527e59f621436bd3355875c67927b4c44b60dfa9a19a2e0618b0edaa4b11e57a9e35dd499ca681)
(br 54
(pk 9 24 0x1aefb3f897df54b14c5f9853cdbeb0f74d5514ccc1bda93c89553aac809344e6b93159eef11f684d15ee5b29c480ec8ec7329809975ea289dd236659fd6ef7f87345672e334bd098178d9072d347a5f56db4c0457a166d8888da13f9af6f2dfee46d4f214d78285337acbbde3ad542c9c186df94666b94d65c74665cdd59cbbfc46d93e9b396f0146f35564059445740e31a96f891bc37cdc67425e926fc058726f94473facebbea14fac447559017f93cfeb3d7c4b555741625eb8af48747625ebd59ab2264f69897e0ab8c398398fe1465bcb25884d75e86ff288efa86f0883beb09f59025b457a02261cd71b39733620dc1bd0a59a96f45f7565550b87a6629374f70b32caa13b5e9ee9b96f5fa14a4a789e13d98620ed349a436f44eb9ae356289ff0f496043b5ee852cd72dcf14ccac874d61c0446426f256ca6a88ede5bc85ae75da14d0fee137becc171bf4ffd)
(br 166
(pk 7 26 0xe4de4b7bbace52e3cda8967a25eaa5c68732f54448403599496709c6375565e91233d9ee78eef33adcd138ce8cace0b3575889d4730f5374d8f0679657cea4b214d1d33aaf4490e7aeacbf42a317db9abdfeaabecfe79e554aa229e278133972bd)
(br 210
(pk 8 26 0x6b9bf2d2f44c4dcde3765038daf46590ebdbcf78de7420aa2f7137cb6a357bc517e33fd0e99c37e6faa80cd7b306ed31d45395d3501a59fa4bd26555925e8e4aa2a1742b5f7ea79376f565c398840a4dc4af2d656289bc8c068f0971fd66a36a6c2ca5b3d11b256bad56b85f2c0b6b8916637ade25a8ae3354480f2c9596f267ecbd2a9af590aa12e55d7a3a85224c2d335efeb5f4f32c9ee764581e944d45137e67bf63cde2a8a4db3138970e613758b625dd5ae271a5e5ebed31d41cf2dac333f85b272f44dd916273bf4dac88debd4feef11de72e1e85bb4968f0ea7ab2263f81)
(pk 8 27 0x4446d4e31c8e622238d8273a8ce2e5f525efd9bebfe3301698d5fe230051cd95a241cdaa6ea2c67511acdf997d7bea4d65a566fa9af28d426cbdf56bba85fdb488eb32fec87516aade929bb2b0dcef3cea894509c751859e4e0de9b88cc2894f07344aaa6fab56db8489513a995d166faf588c51d471b16f1ee59bea274dc169a4f6a3d326eb790e3567555749e97a2799a28b65427a4e54886f1113975ae2b1d8542a97666b84ee978d7c7a517b93d7192d6796d31542c35ada3cd5b0b5c842d02f4cbaaabdb63309c9e2a88cd25eed99c271bd96d42faf5854f44ac6fc37e56f49651a838d1e1edbdb98a3f63aa16f5b22cdea3c6fd971225b923bb35326e53449d5ddecbff9cb9749e2791759c8aa75269302973ac4bc9c4b8ce9baf912993cfefd)))))
(br 88
(pk 7 27 0x1aa6e01443a45ebd2560b37832c1496bdda36a3045e8e66fd7a4b3a4a9daecb539ef307326c1b405a91366fcac3557d95b461b8cda8c0de9faf54e8a631db5deedb35ece7982939715d4900da029bf3129bb9cc166e6f514c14f3105f38a76d81539fe302ffd35fbdae37e60af7292d7c44c572e8b8e7a1e67b942be9e628a1cd966a43bdc27338cd96dee9444dee98937dbed35edeb3)
(br 113
(pk 7 21 0x1e60dd5f09d34ceb6721263b564c726132deddd32ffc6a6709cf3fd16d1dea82a8edab611117d45aa5969e21b78fb6a9042e79a6b9b33dfacaf1acd3f6288b6dbeff339495bc6727d989e738e639375a242c3a393f4af6da7b55499e524a2890b37c1b56f2102dfa55d6acb2cbc0324cceaecb72c744bac5742392fb0ef7278a566fda709f126afdd7)
(br 81
(pk 4 11 0x33ed8a98a784ed5facb4dd4eca7d)
(br 107
(pk 9 27 0x44a606c3d232719b5479cd32e281b424e56351913d14442c24c6d0da36533c6a539e94c161935f23b6020f45c194f1386a52c46595cf433ae3905bdda3210c931494d8b6f354bb45b076456daebd2beb362ddba6e4926c4e4760db96bce4b54586452ce5cafa88d8e79838c2dcd91cfaf15fdf52bd3760a2da13e87e84e06d0c96fceabe10abf345246642ce0159681b45f33a3b214f15fa76a97e69be9e953bd01621b733abe60a279582e6a0c9ab393c916deb3c3511564ea13abe4f08b5ba6ef765a0b769f449861e8a617134303b256c76f56e8957bcf460840509ee7bbf5640e301c6a679abe1e90e56230cf8c256f39544ac4154da6f763eb9bcfd6dbbbcc1403450f669d51d9b69e89310e89da822d96a2a3684e9a49fa4a240dade87a477af545b7ac14cf36df5a301cd81cbe8c85ee678d76e18074e5437cf4facb41b452fcea4fcb15fca025b0c83a193d2987ab61ee50f63b4d02c36755397ffa6bd65b61bd9648b03b68d5267836db31114764f0ca13915132f)
(pk 8 31 0xa71a875fa02db09e9d5ed34d29e194e551104de3bcb6d87a2703b3561dfb4e9af356a28987a5e2a84ea33ef9536e351e66a4dc30140edef56a299d0e3b06d551994dfa51516176b8de544ca772db421bd0db6a71256f2f044e4cf4565a1f19aea71e644ce52432af94e6a72270bf7cd7d1a78afbe857cd50a9d59136bfb825632cab6f06fcfb37eba99ae349245bdcd4f51d865b67515f226b95014226b757a5844c496db198968796ac84ed51d4d6f9cb46a953899f56cb78f31996f7211b715656af35422f6bf68d4b7e5b6c044b89dda39676faa69226227563ff9958caf2ccedebc74e229bb2d0ca29ffee32fc7da2deedcb7fb1d365fb54329bb7c274ddb56453a16bfe886bd1d9f4d449ca0b))))))
(br 100
(br 166
(br 198
(pk 8 23 0x8729d950ae80f4dd6f422f7b864178e2bd0bcf179510eba34edeba2a843998e5e7417acafe19b2cc729878645e4c2f99d592be26b78be0c2f4f5d86fc929b4e45ec1adebf92e53a0cce24a1ccf2e9981eb7864987376956c7cfc784c9602ab20b76b7cf741e5afef3cf30c8bffc3a45edb5febabf8cda89f6633c5fcbe2cbc60f0ca7bdeb3198184c4b4233058d0ceba33565a899f56f3ccb6d285f03598d468034f131995475d39e8679452d3bfcaf8990e5b4cc97530bf7feef065da4b1fc341bee7d0929ba9c8ff713d2e79a94fa1cee89e539d2f8f74f5d01f7e258aaeb3c330d860194d0fbd)
(pk 8 28 0xf7bbcb99828640506ce5c178bd7f84d092c658b8d1994f7f0f59ee319cfede90d3ca76f44919ceefbfb7c67f66b0be1a047f4b820a5d3cce1a3f971d64962993030fefb29a7ade8f266cdce683014548442b08869ffe2780f7a6b219ac82ee775accd63b05806ce0dfed2e209d13f1cc72602f77bbdf643428f5cf3517cba040771971bfeb23fd2d74cede8990897ce5c163427a5c757199db43385f4fdde3301564a62a6f93638e8734790b51dd8a54f2b5aa9c63a7c35c612e6e583b97da11ac8443d1a4d036731fdc5b53ccc035645cf4e3af75c63376a3b6f4cecb1343df19e4f5c633431ebdc962a678f09ed5f6b8ddacb7ba183c4c2c777bc74e0f559e6425fe2f5f6ac94a4c048eecc22341269d571f779f))
(br 62
(pk 9 29 0x16d5d77e797b80c278e8e743b9aa73e8b24e31fc533a3314624934b6cb41b33c165f1ef72e80de6278e97c2fe999618798ea79ecec9d8f42fca799ee138cd340d079601cc9375bc32ca535976abdc06438736d84ecf8d0cc35962ca19f5756fed026064b8ce768543292fb6f85c75751db3e8f4b0689a37f740a30bdc8717cfa1353c185f65c2fa5aacf76fdbcfb478364b437b99e5457658bc54874c8cc0c338529def7f32c97b653ade2a7abed0c344c4ed615d341b5fc2732c542dad9f27c52eb28f52f49e1adb21c3980dda138cb47a18ed3dbeb2268d7d8cdef1e82c9def96f4196fde7b292c2edf7b9d13cbe12c6a5d8e13a1876ea640ac1b292cc142733edef719b1c7abacfc793bd3034275d6b01b3f1401becaecfbadb76f6f84e835dcb6714a57ca55da7146c717a36ada5bc4f2aed06c5199ecfb2b19b2d1ec78a9bb961ec3258bf1d065b7da342495f0d0e6a513ede4b76966764453258326c2ceb689b7c12ede3515a8c59436f9ded09c7a0d0b0455e9c2655562fff)
(br 86
(pk 7 29 0x459c9e4632bf6599c628d6d2be139ad958d06c6b2a3a1713430986dbc1927a10d76f286a26ed658df719c541b7d879967d36d9c4bfd8985d37198e9ab3e2a9b0793d8e196fa58af8d59cc74b3d04d2c0896860c9093565964b88e9c1576c19a92eac6adb130d2be5e15e6ea0a7d17cdf2fc0419d84554f12e1a6b6755a18f41ecacb0b)
(br 206
(pk 8 17 0x2e8bc9680c7f4c8a9499d80afb476f76a2ec46d532f71d5179f1340d754ca2c5eb7c1934019e63711bdc4f3fb6278faabc4cd6171dc38ce4f438a4ec5e8411173aed3cb7aac9c780af71ddf36bde30a6982a0c96bece91f1406b08df4f5599ca69d9f45e0b3bbd3b228667d1ed555a8b832e94c96fbbb13b329c3084903b79ba2aede2f42078b40feef2ecd29d2d03def9f04e0f0bede061ae7e0c5d70e3b3cb)
(pk 9 23 0x268be3a1fc44c38ba1d8be4d3a4d9b23c44cc3b0c038ad50fec3e9a7844a79ad513e190e9b08ac20140da6331d138877f260781168710f6774864eec611355a692f2c43e7cbf92ede5990f0665accbc790dcbb0c2c2206658096d9a8361cbe4d0b3cbbd2432f2b0b4cba658bc168625dd67861438cfbf8440c5cfa7df8eafd3705aeccbba6f97acc5f80d6611172a1b76da7e0a17efeee723c7f3d41b6a84edf17c08036acb57a1455271bc78703c835d6bed180c3237265d86018bf5932d87d309997065cc2fbaaf699d4f0bc4c3f81fb8d42b1e0323cbcbb96b7996533d43c5d3a2719774984b0f86673b1b9976950657c79be81e0ec050c997ee17c67e5a58f3cf974be7609e6453d7d081e260b137960597a684c4e3b74cb8309aaca85fdb2ec3a0dafe0213dd15339761c5098e84cacbd21bbf29f2c7532334d8bdee8b6f2de32d0e9c3c2e69b6f4b32e2aacb789d36190995427b8bcce260f036b)))))
(br 104
(br 70
(pk 9 25 0x7bdaa3b1e8bd3d1d8aa8616fb149eb1e728ce2eaf07e164ec528ec05ba998d4fc33d7e0561c3df6654bcb32d9c5efb259a878be2fe181d808ab581e221bc513c4f0dc3de330e55957f13e185e369a35a7602a5e8f43d022704e86479acf396b35bd1b4d0126478fcf2fb1142c9e55d626138cd3453fa13b310f671318a780a6bf40c22076b8c3387b161d340b80a7b9603b6a27813738d8cf15eb236eb297ed386a02f3c2e5847af18be1e6b699889b2c02cacf2ecd7589e7f590f1dd8f70b3eb7a6eab23daa3b17b2bace97486544b4561d1bca29c3f2ccb3f0104f3d0f359974e671397154546d3404271d01422d56d4cb2615fd03c544fad08ce5d33ae72e9481bddf3d568d80ec52ab7d0d6e814677e858960629225a106cbbda68aefd1d82c662e0b90fbe65930366a2633b161c7f46efe338a89cbb592e9d05c68de778c5da6fd1bc4cd59c5f0dd959633898f4df586acb3c751d8cfeb2689c43efd3ad8138f4669b82f2b2d562f11cf424b136d39f4d596ab2bace8ec9ee11f81d8de269bd7)
(pk 9 36 0xeb79d6f3ea94f35d015373f8b23f55bde5237eb8c9c6bfa3d2b1466b150d6200f4acd47f2ef146bfb4ceab8d1b5c15dde09a56b68da1d99c74a1ae39ec6760a47a6fd1b4a62c88294517a07f1ceb68769cee0a26eef271cec0d244f2c938dda6b7a4b8296d8774a1fe5e81cf0ec8717c5906d17a4bdc604b17eef6a88a1a5d4a5305169c62ddf5b8cebeaaa333138e76ea21ad9d5ef05a3b4dc3ffd85fa2caf8b6f556aaceef277f220b6f8bdaef776a767519bac270a66936e7a2f4ebca8aa2c65290d76dd069d55898a810af857cfea50f78c0ec2f953cdae14a8b0e6358ae7f398295fc276b1b0cb3c8b564595f3fa3686261a029776e71d3cd4ac573e6921ea39c5943b4e71e74e33ab9cd6d4b80b59370bc78455c9258401a9bddfbead4fadf0685bb54e1aa565b0f672e296228d73caea5338de300b1eb79e79f3c6294205a8dafec41fbac96d7290596c5e2a3a67659d69c7349034492965938cd76458e103ce6cf8dfbb73a2f52f4d6c3a3f518afacd83b5e76a53b3b5d371fade26eb24802baf72c2a5656eb3a8d0b338c863f52ade9ad73380dda02aeea316fc6598af4ebaf71d146b794e5f9537dde35c68c56d564f134d19827b7945e52a2c94c3f8f21fd))
(br 105
(pk 8 24 0x9bb2ff99cbb731327e264f0207561a96b2273e27e1d5e2aa5d461f9a8a38d897d60ff51fe93715f18591ad3bff11a374178517a70ad8644db5a7aebdc7596947e1bc9e96a70cbac53c322359332ed8caf19f93c75db9dbeaa77b92f2c1570d28fffce10232d9d343a2753937ca03d5eba19b74f55b6dfed4eb09d747ea77f864449e75bc76eaf67e6467e19abc61fcec9eb7578a6366df94a54fe1614d95387289b2b578654ebbfa1dd7c731)
(br 88
(br 99
(pk 6 19 0x8379ccac2485ade0e6db64b995c6c2fcb2ee53e86975887416ba05539e7ebde84dcdfd9b9e76a05b5181)
(br 93
(pk 7 23 0xdf06cb4f37e92c7a6f4c74498f943998e5e4961d9cb9610f75e8b6cb3200a6fc689f562c2330592cc44c9e99b7bade9bd1d89872eaca284e0e7946bdb4185e9e4d4b28adeb79b0c8f71a13aeb2eb8890893d94f4ce325a127c61dc39accaead72f74cf67ca204c7a719d064b53f596e2f6a0f)
(br 62
(pk 8 26 0x12e6f2a25ef0d3f2a4f5e732bea946356378540a13bc717daf676df5249bf09274aeac93e6e69a73227965a8d7f0259bfca7ad61bf4d7bd880b1d0e5d4ec72f5cf155fc0a15309af4554efa17f9c17ebd1a4c864270e643bdc54b602db82fa9c927d3131c7b94b0856dc359d1b0828929b32bdc6fb78918e5a48996c7f5774b71eb2b5caef70c99ea554b6ca224b3e4d9bd6f17b053296f95868f7ac4f0336f8592559339f66d12ad0a8d28a9db6ab83)
(pk 9 35 0x12c920b9b4959828fd954a9a6bd62a2cf378c39aff742e92495fe811056d85ea2eb092625404f3a60a164aff4ce496db2ccf3cca2f1bac24d2c1bce0ab1126e300cca4eab049ba2aeb06c326b1fa68999ef74762213ab24f010e64b672e9da64cf6e178a9a9373f28a0c4949d0ab7d461fc48d46a24a6cff3e2efed38352480b75e35594405d6b76a34c932b0b3e1e9a48c142be79b52ac49cab78171235139f867b74ddae67b6c2753f58c4490f578836a6702cbca8a3e31e8176b1327afe1d4f427b50f17898d42d0ecdf58900cdc6a3a17670ad1617e59d8759da0de3f732c3d6b32179aeb9fabfc50f63b00ec4f6509c4c0ce7b2d082cc982bceac9370f26e96995ad344b75cfa1be95b737741051789bc622ca112a0f449b6ce07cdc2f4d624771b3c61b8fefd4391dd5dd33d6ccb09c4d5903b457b90e7b956b92c3d4f33c3d0f0be3635edb5eade514dccad9c8307add6f288bc96d79b2ef8d610922a3f78ccf9fc70d))))
(br 166
(pk 0 0 0x0)
(br 90
(pk 9 33 0x1953bcb5970dc8717d661978c6b673f1fc272795d06a535010b36bbad1bb49986b7b3ee11bcf31517b5f01350a4b66523b5b598734cb3ed1bb5a9777a2dbcc6a5e0de0521d5f33ff4194efe864967e89338d4ea515bc544e599eb846f76eb8cbfa060029dfd3b59c5566b667b5d59018307e2fcb6da24ce4b1e8084ed195f3cc07d61565910eacc7e02cb4495f261fa78dee5a289bbbc5517a7990ed7c447f564cf35012b84e2ba789e076e5cf2b8792425b5a94d4059c67d8de86790153b3fcb565b6024ec4e261ffe9952c872c26793cfaa568c7a19152d82ff2c7a1e2a4dc4e3f9962b6d326da1a3b5b14817fa4b3ce4c26045992669dfa6d6465c4978544b729d0cc0771d9f9a62718fe1e9f741272db6d199eaf329784e02bdeb78640ec6f27898f75de30bfacfd2daeb4de365c180ec9d83dd61933808a89bc6de9f84eacb46a5b7c7328a87eca02264f31ca8bedd5e3dff)
(pk 9 27 0x6acb831969b84d6bc30baaf292432092d43c478e654b9a8c67c725bac44869e79acc4ca9973972b80fc7cf93b893f5288333c272aca1928adffe63ad9fa6a029f56f5644406af178086513da3b7f432ca65c768c46892d83dfe52639ebc607a37982b2adf39ea9239e191f6cd2b78c3ddcd9cb8987a6e61efea5c4fc389ea32882de95a7dfc27339d475961a48996d6e4b11e7c33ed444ea0b8f7f5591365ea342805532b96e1ac9caf3227fe4c80cd24a4278a56f1649594ff69461f518a4a6990144c966fca0a6dfadffa6b8d8eef0fff4ce416a9a48dfb645882b9ccd62633eb9ae96491fa4913698b2035bca2bf9dde2152bff67edd3499d8cbf71999ef7b54f33f476d3178f4871d42c545532f5ccb2c80a365b930c99f23fd1125f586727ada856aab2958b2d71d11a3600a7ea3124169d8996ed6cb758dfc48d)))))))))
(br 141
(br 158
(br 145
(pk 8 28 0x216aaa44f3bbeedaa7b8aba94c6625355d3a6435debdd2a4843654bd4b66c90e190dcc6426394d5279e5ef6d80ab466427a978869ed84271999e2f13cb776d42b1486ba990e6cf95c4a6a427d2ed6e9c2f05eea5fbacb7f74bf4e75c64bba74d942fd842f7ae585ec6b35bc3a8b8e62a1549e2f87302fb2ed7ab4d917b54f3873d8629779f03454fafb657527ab58952f73ac6a6c467994d94abd70c9f4c4363abed5ad36386536c3abd15aa4a3558c6b0d66fb29836af65ade1cd9f1b82bdbbb6167084ab7acdc2d90cd3f1)
(br 105
(pk 7 30 0x5fe2df535bc62f154a69bb84fa6306d55015d95f0ca647d1adb09c518b7f170bdd52524c62fd975b29144c54fa8355ae8bdc25d32bcc5463fb01d86cbbe785db6b7865d2af18d3c27d90d299f8b62dddb2aada9c432439b5554a7d78c5434a6ca5b6d9af685b76b2b54b89494dc39bccd4276fabdc35945e0e43a7)
(pk 9 36 0x34c1605409e62f6561bb3e24c53134c6906ea79b05656ab6c2db298cf2a116a92fcbbba7d0dd8e196858dcb345cc9e1b0693c6415e2822e6b2b5786ebb2af4c2e6c2aeec517de7bbf154f556abcc4fabb12adbeda81bc1a2becbf15657baef68c405e494dceb4b6d5f148fca2979e1ad4c42d550dc467e1361b53d59f33068d47f0c4e20c279bd721a69d5da26ed49a342c6613b5f840b1f93194fd06c63184fc46a2f5981c35b633554051e5b56f5b641bcd93f633acbe082b5f3f25602949598def7aecf3ba56d79f4ad75aec69363c62fb2aa82e0e2487f370fe3cba341bd6165d847b3ee11c19da05b2869f95647c4ca5d02c82cd8bdc5d64d8dfda418e60bf29f5c4596c9893775067e5de7c9b46c47873ad1e07f7b682485bacfaf76565d075975dbc6139d6342fcbd8c639b93735c7cf1b3369e05cfc376a8364f71267086e836527ad83cf371f85a6c879515562e59dd6a8360ba789e6b6a8365f3619aeb02c6e17f6c661f89d5e1feba0cb6d72ceb09c4f6daaa076cae9f5374d5ba7)))
(br 166
(br 159
(pk 9 26 0xa83def41f1578fea7096370509c59fcb08ead745e65838fa19124559599ebf82da996e3349008ea0dbe535bada26a7151f8bdb3dde06c356bcf15115fc049626df6cb610a50dd94a6a0dcf50667b7a7d058644d6e237f81f1c3056af78f1a806ec0ee33712f4fa845e8f6392f6e886bd6e219b82d6134de799f26579ea16cbd2718522b5504e5eebe83096370bec20a60db22aa725882cfe914e5f3fbe14a984efe5bcbfcbd6fc37212c5f79e02bfa0c5e439a8d6fa9c97b741a840d8f3f890b62e10a5a08d553a6430d69bccd343cb5fc5cba1266591e1fbce1ef96e67888fd768f69b7c08b61a02736616c6e0b8117def5555e0b5fcf469a1c2ed7cbb3fb61306dd6d011ebde2f88fcf34607638bc4db0889eadf23e0d754e0d5b21256248f6252e2e8d1257625879836eff2dc8dbe1542d90594bc415ea10717343cb16f4170579e53318be6a7d1fdc804897d3d57)
(br 163
(pk 8 23 0x6f2e9286475a54788f7d6589003c4aec47744af567dd64204aefb7b9749bb4c7f06c5f6c9e9950afe0dd7467b8fbd06b97184084237017bc5ecb4669baefb442e42feb03621f7fb2fecb125d9b2bbee8317b28aefc320c7a8957eb8cb44c3213a11b643ce195f549f5062ae284877660adf8ea24348955983763dae7e0f387c43f2ae933d743f0b0c3ae75dd9da734a1fc48363c9b2d3cd97120a627a5c576d95541a1ba11ee05d4d9a50241b80fbc1bd79b3a612b65c8e9aa9d009988723c6e4c74c7865d6f7b8aedb2252114ef84a42ae084aaeb55196fdd45f208372096e77a9c8afef84b65c752be66608681e2433448840d58ec34b)
(br 140
(pk 6 18 0x3f60dd7be3e195f343db8c4bff069dcb68c3f438a87e5e02bf98fae83651bbde2243bcf5a57f017f8e9ac55344921ed538e9ca420297aa707)
(pk 9 34 0x1ccae750b9ac5ebafb5fc82248a8888dd67aa9c960da181b67acd6e5b02c6b051e365ae571cb050bd38e52d66ba111af396c16023fbb002f61efdbd767d8a8c2e5cd08fc1b0c89634cf125ddeb305f13886a5c438342dae6bef908365b2520c16ad3eacbbfaada7a889736f8e2af7bbde6120ab5ae171d3d69c3ceecd0164a66570a8d65d4eefd5467aa369c8e8b21ffde3f77ef3dc68312b4217ec9cbdd8265bb02f574bb343da729ecb8b9efad3bf25f4cb8c943a3f25dda9aa7597119ce02c7e3bef78d067d5e93d21d2b69d6fc4b8efee39ce777c6ceff4cb7ed65383d96bc63a1785aea0f7ce23d7bcf79f869ea4b8976b3b9ee9ef1b9d1b4d165043a1eba96153905d63a85eb82e4bb6573dd2f7a9c1eec22a35cf568b2bb3f9ea3eaefc825bf572e8af4eb66c2eb609c9a87e37184d8764ce195a1ba9cefced54759f8bd8272072e678c6a0cbbd708ee85c3f7a90836a7177d6b64c3f208c22f9afef10cab953700ee1aec82cafead84f51978b5f22a917c754e6209eb344bdd0a7ef1b9c6e06991771844cc651a7a8fe2cae35b0446f5e0b8cd6fceb16ebe9c5c6431a308bb3e22e976abcb99d1f45bb8c972686eba532da0b5c2f55104990def574bcb))))
(br 182
(br 159
(pk 8 30 0x132f18a9fb518fef784e2f873258f3cf8f3d96983c4b1a18c6a287309d17adf190aff81ba5914224aed4eba0b0fcd3e145e82c55769b125a9b21d05b65be13db98d8257d7434ba44cf3e838c65702daa6a9dc4867576227a33e9b1e887fd06d57624b65c71ca707f9bbb6625a68e99e0edbade7e7aa0c5ec7112acf44920b7d4ebb12122cf321c442768c3dbb8e248732bbc62ca9c1e1eec86b0576418f)
(pk 9 36 0xa71e6a778d14fcb986451ed7fa1109560b460706c5e1a67aed74f5260dd36a8f30b198161a165c40e272514e4a7f07457d9268d81645fe6b69bde1bae08775865f036a7b335f03c783f6b92b4c1b6a891aed906c4e1ad7d767d2095dda3a226c8580f12cf8d4869c43fee33400e755e6c7e1a427a9adbe67acd1e967bc7475867a7587f8d1252cae25bc51475527e0df706951e7b2ab38b641c8a252244b0cfad30386e560937062f3dd956e13a6ed912cd465bd2c689a0c5eab4db649beb78e18539599464ff2a3059a8bd07eae0f5499c64ada68d87341bddc22becb28687f9f21be836f30f371418bdffda0e84437601caef30dba7f89417e507d70eab7bd4cf75b8485762a0d8ebdc825d574567d5643ff17afee27a06937761a28c23a26eb54b3e13e16ba364d892cf80a378995f150d3f095ae1bda452f5d87e1bc457d301e0c2c6cbff281c5eaa343b6be3a3d5083c8771365060f1d0b29cbcc91b890fd2c79e7da6bbc720cd33d259a7128d87a6c9d25b3e3f5fdafe3977d6c18f63))
(br 190
(br 165
(br 186
(pk 7 19 0xd7d7330b37a7f0c39d7487aad3218f4b6d3a735467ef3de5b4b0ce14f205f4d4e5f92d1b7a83f77e7a93538f4d4851b0bebe0b98d0e29ef1d4d6ff9e3645e0743ca3f6fed9be7579e7917daf9c4f24d17a17f4c2fc51c8b99669f4d486ec79af)
(pk 9 27 0xfaf8b21d7bc39daf9ea2d0b35f8a0585a1b06bea0c854e0b52c3d29d82b642493e20cf2c9cca75d307bc44e47af495298eb082dd30e7760e7b61ffb22f9f435c908df8928f60bb4d575762f41304d5d67e4349c0d5790535371eaec1ebf0be9ada0bf644b72db60a9c2d1fff9da845f85e280b20a5f938c39d5ed8539dafb6da6ea699fe96a73a5d4162482f14b68b788bf05f9e1f92d341b6ab616db1dbed7c825ccb6177f88c98167549cdbff2ca5cafa36df5b7de7a8361b82d4b0f54b11bdcd51754d9d844b15697ab5e1eae97efa34ee8789ba68225a2d395f066542058e9317312d60ef4fc2cdce996f1cc2f1b97302fa67ad726a5c1b237be4d6a437626fa6dec5e92769abc96c10d133c9088db0a73ba8cb46f3e8e836d525abf7aa75b517a832109c7a8b4eac11f904b234d5e3317d2c7e7d0784e175396f9a8334f548d918363a0d26758e858f5bfc4ca1cf6f0e6517a68927265d94190d0971b18c68213432fc82d559706d34c7149b89dd3677a1d4b2df040fbb20d0c710b1d43cca962eee70eb1b5c636b89ce382b302e7aab05ddd30de1bc2d5e4b716beb307228d7eea18e924bba675146b78b6841e831cc83258735ddb9b))
(pk 9 30 0x5bcbb0cd91cc18bc4617d6f213ac5197652c7e6f6edd6c10e83786b48bd758239579b1cc78e41c4ddcaeebb18742dc78c70c6fd375285cea02bad271cc92b30ff4b0ca3c6f1d1f4bc198307f6f09c66ba83230bfaceac63486436e10aaa96a95d0bf8ed71d179a6bb06a701c926b9f90e295e2401b27b7a28cd2c1b06b7104fc276318f542edf06cbb18e968a0d86eb70ba11d3b60c631170c1ca67b5827d639a2482d6669d3f100778f0da8864342138fdaa99479b7fa6c6c391f121875d666a433b5637c66ae24adaff0e65b4309c96850bb1d822f2dabe6b8c90cbd1e0ca6f748f6784e6a8c2f55fc1b0d06fb92d4e2b9347369dd8399bf15d0609c775cc61af703dbcb78870653ff25a9d82babb06cdea5a8a37e8bd12505c832ed09deed1b1cb6ba1badeb360869d54e4676a9d66c72599fd625a10cc164bb70430edc4916926cebb057434fc798e82c66a5269326cd292d8c99eb5393616ae6089c4b1a24acf898e0de29711e7f124c86d30d543bba603c481f141b7d9d4bbaeb6b18c6a54231a09affe6b9d06f135da85d4e7a05868cc5f3525861d7db))
(br 170
(br 152
(pk 5 20 0x730ded48ebc73156fbed2c8712e27178fb4eb326e0c1d7f05b5f02d2d67dae3f)
(pk 9 33 0x65acc276bbec4dc8df52b8be39abc162b99b4cea1ef4837b306f6f06933a50e65a6c88577ccb5481635c8af8971a6a5e659afd3066a906d76a2700a65a35525256f06a5a0caf378e5d60d94941834de870de5e33c341b60bdca48bf28344e41f9ec60e415fcba09c37b1add6f4ddbe197b839969626415fc3509a621631302c5daf760166fbddaac6b492c56e817ca630dca65b15428d12d06ec75e658ea2f1b9126ed74381ceeb2c1b8d2632d2d12d27060ebfaef5f02f3e01c17cbc77bb8413ada5e89ba5afafe576090e411ed385735c6a368615f2c2c3d2f6990edf0990f060f6eadedf2922a378bf2f699ef06f3d8c4389635d2860b2177c5e44ba2704f4e0e97acfaef7a25acf9f884fdf5820dada197dabdd63d111bd87014e5e7a6ab576a9450fe0c1a79930f30fdc2c13ccfa14e585526de892346e9631dfc699f8b834cc1e79685a64b69c3f431387e6f8df874e83cb059bea77d9307ee45b7f4c0bf1836fe431712cccdf226f4c7325d8fc4eaf83cd0c6e834ce587990e646f632df82c9619539b0fdab884fa343f25abc5f4521cbf151bdaa837da69ca64cc63bff68eb6525e585c469b5fc2720c6d9f1))
(br 186
(br 140
(pk 4 12 0x359447a5da0f6b9d396af4d53a6d1b)
(br 118
(pk 9 32 0x2631b7ca7276f0cb96560c5437bc1eaf305256ca7d11845d2944f56c2c13e84590eaf558eefadcb7ead4dc2a7a8beaf2be5bf078655a438a9e27f9e844353935693e64278c6df274a1965223ec2c248b2a60af765a55a50a751d0ca16081d2c3084fdf721627915089abc969708acaff76b1bcc9edeb04fc41931e69e394b9bf32a7439a1645f45653aa145c31b93317696259f83ce40e427987e2e9a1f85ab4c3e99da4cdf3a37cfe366ff9e134f1d5d25bf57bcf33e9cf1c1e589bbe1b898deeb09d3b292ecc7da1a4e8508b3d5ef17d5e171b88b4d5a258997e9e3dd2ed7f2de78e8929b8cd060b1a5bcc62958c22def0ca156add37058850c72544e7b9d965a85373bb256b70ca794f82278d264fc4918ca23f9b11b26ad05f59760bb3bf9a637dd34e1acb96633d)
(pk 9 28 0x5e31ab60c834f2de348a455e6aa9b9364f41a1e6ce50f6dd8260b51b2169a636be851468d888e937df07abd0796353a49b2c7ac1db1d33684db214b0cfd970b46ed608bcd5f6191d13a71376e57e5909f8cac13ef4bbbc437f0f6645374b05aa561b3d24c964acd55e3d7d83d6e9aca328f5ae97a95b5f5bb1b2c2e13db2c8ca0b3188b4c05b3d9619bed31ced9532db60dd8cb6df11d7ee8e8176608f2f5c6a0be56bbfda359b7dd61ea66ff59a36439f437ed4b13db6769ae597997afed94d0d2f51b15748cdee2f4dc2f0b82c49156a1b90e3d3dfa6fb758e866c621c88d1c8badb79adf36f747badfec117acc9732c6930a89e2ae5dabaf702f5ccf3e81972c635336d8372e0cd91ab2d3e9c434f6fb5f28bc6ed14499e79d57879a7ed86fcb5bc5e5dcaf725a36a712c6a107)))
(pk 8 23 0x1247b2f0e96afee125c5fedb55153d94ebcb672e65a2ba91bad6b8fe659153ca48ad5c38d596160e03983cd1390403e5908eb5c7f1279e3f260bae9275684edb20daeea42291ce6c26c9baa5e84edb449641079626a7111cd122c83f497ebfcb32d0a6e9620fd9b35643b7c1632c452d3c722e2f6a8bf8312ccb3f8a65d387fe78170de29d106cb9b2613139b67a01f2c55aa2f1052e5b9389ff)))))))
(br 133
(br 121
(pk 8 29 0x4e4a379e4867669d6432f710f1e334517888a7b33ccd68f0cbde365d018bdaa6c33eca6cd51ebb0b2e8bd36429691bdb2369610e9f4c324b67d364ca78e2c93c399d4ae14a60a3fd39f4a6ce21cb6a8ced482fb578d6b2350dc2c43355519bdc21559508d394d377babd55199aa58642ac712aaccf4dd763059d77954a65a12edaabcca6af74d05d646a47746a5e1ad39095f17865eeac96111a6e9e15de3295ad9df622129332f7e678cdee19e58bc67425da78bb672484ebf64892eda81b1)
(br 101
(pk 8 33 0x31869b9add68945177f4df22741b0d0fd9bbaeb265d1e8c86377dd06bb1364fb4fa7e950f5a8743b1e06d494cb4d761a12fb9fa795dadc45a9882e0763c4858621a8a6b12b8576d906c0e16fd7bd0ce4fd3d4b8077eaba25b26f469fa9763988f6680e69b3e8f0b2922eb2e7aa2b54bf5fdaa1824fecd9c8f595ab20bef46b762c2319b9518ef8178e0de4e45531ca68f595ab2bfaed36b05be7d6f6a44dda9c8afb9fa6a8903a6e0f6ed49a702ef783db1882f653cdb7e8afb535a2b2974e8943acd935db65da666da1)
(pk 9 28 0x43b64aed54dde3671bddf864cb759360bdeaf55869f5122244a8ad9d563bde1975a6858cea78305cf43e8d4f4d9dae411a259405125882c32ab267b4e1aa9ca6dd69bb6dbec74b19634ce9a8bd7ebad36c701d9e83390c818491eb509432e994d67bd34c96761a9390427beae838c75d9ddd9d4f7ba4340d9b0caef7353d49e05f9a438b4ea07419ab613d45df685298cff42527967fa7eb54789c3f69def9a4f4290424ab88afe9394e299577da1ccd00a8326bf6e8352e37a9cf24dc777ece1bd0beca60d8fa0e417b8cdbe6ad605ad6c749c66252683a58899a6a6b12d788abba667395fcaa8ccbe851135944a69b5dabc2caf0341c2ca6eb4d9d49ecf8e4824dc481d5cded3837bb068660e4ac77e9312d4906d552b59e33c6e5df768c5db5756719d13346783019055e3300dd6c495c4a033a930f5069e529a8d63caf028957189fee5daba6a244f7d1aa08980d074e27918820b57ac265a05b59b93b47976d5120311abc67948311f6976f729233019af5814d9d39f8e014df8d77d57761a574dc82af199769e5850b11cb1c07ed228d57a9d9f7eed95)))
(br 139
(br 111
(br 140
(pk 7 19 0x136d44ac072b2f351bbd561ce3c036932b1923f7a452a2bd4c5ffe3fc0b2d666a534eccec3e50bcd40569245bfd5c4ade7f19fe4f0bcd63c680286d46c38aa6e3c399bd5733c958458945374ff356b)
(br 182
(pk 7 29 0x578aa935bedfeb719b8b2e5ab46cea715723653143713d7e55ff9374132b12439a367add26ea89fdf8352c4b7eb113f5cd7ac91495be06cd566190bd312a9c4c435d2722dae66567ece23124916a7e886755cb98cda6c64d93d8edf111555931ade1978dda43d95d0d1291814aba1ec9fb1eb77f8bc1ee24c3531864d93418bda613fd32c784a96128deb)
(br 152
(pk 5 20 0x1fa8f8abfb7a4feef154097dba51b564669da2f5d66f498898cfd298b2e93aa36d464aff)
(br 155
(pk 8 27 0x54ddb7d555d18b51ac78d59ed94d8cdda5ba762bdbd8e6582eaffa05d5d4cfde12760b8b49457f3e5daebdc24e5505118ab1aa31ac19e38a66d9f76aec4abfdbbc3866fdb1b0aff8564afdb965bc6f10d76b290eb4ab2336faddd44915ce93d7f265fb14b6a36d6d9096c55dc70d657cb7eae6712cdd488eabacad947aec3ce2090e99e33d53b475c77b9373add9315db3fef223de514456969894974dbbf26dfaae6793deee13f475ac6bff06b103199ed11cb3eff49e86f70bf10459526e31c74da291eb7fedd9847eba8cccb7e85d5c577bcecf73d5068604a2a1ccf38918cfc7066175769cc8d38a63aa933be71bf8494cb1c662216895d20f1492d6aa9933fe184d33307aaabf85ca6b76ab59aa3a9e5f)
(br 165
(pk 8 29 0xae2967cc62b9ad9571b1c466c2f3851eca2eaf1840bc7935d76fe976a0a07dbe363584e6ca696413282ed7142b9b3fb95dae16f8732333ef725a1a764da9b1c24b3c6e2b90cc76b9b17c4616b3e6627795c21986fb2125fa67b51b851b164462e67c3cd463494fd265a6f39ac82b6bf595acc44a3d6e1e225b1c5ffe37dbd8f86a0a79bb55ed84cf11f58dde8bd35bc6c71483cebab124595b8977df14d7faeb2b115ca0a37e1bffd7569989c4f27d8dd0cc20b9255e451bf05c97bf3ed14be45311bf69abc1786741cda63a6211efd375511feec755e894526b7f9d7c29bf39975cfd4f1c4941e436207f9c824f17d5fbe26c7f6b8beea5357b895d1e249899819f16533f1ce3d61a8f072e572493d7e3286b8a762e1babc496fa666b5)
(pk 8 29 0x4f0e7164973aab2e24575708ebee4f4db5d322e2794916197e4cfdab269bf50c5e4bbed8b52591ee27526279d6fe05ce36ed576e94e73176ab84a63be352764ccc9d877f534c4fd2f5bccf437b8cc346e22a6ff4b7956fb64664b78f29ae6a3a56589118e57c6f7daec4abfb7c66d444259d8eac5e33f46905c24b530e3a8ff559135d6c8cfc70e6de918ae4b0d7689b298b87fc179e6ba4b7f8dc6686bfb18df45350b8decdeb9d09f109cd46c82b3310d09b2bc5656ad73c898d4921ccc6b798fe92dac135bfea76df256c7199ac266363865bfc51e137e8a434a4bdc2e3331713a7ee532911ab89367576aa98d1e6359eb))))))
(br 121
(br 118
(pk 7 24 0x33b786f26bf85d56f719e6d666a2aaaa9a1a83b2de6b7fac8abb79aaef2ce4860bb390ea95783658532d34d68d59137bef81a4c09349769c2b7bb4688c494d9cb1867d19aa78a9958ead446ff6f8cfa35fcc61e8127899a8d897756352a958d4cbd356454c626798099e4f5292d67dfe99c709e2ad58eeb28adecb2219)
(pk 9 29 0x1ef1207180aa447ddecad6e7d2c23923f2f51b10af12309a80827a8ea496c5ea765fa94638a678c463126af18920bc6fc0b923c5b8e5ff0e638aa2f59616a3c499b18b5188f3d021fc94ae8db6c95adc46ea1648672c47326cd4eac3a7631cb00c6c29576d9b22edc634a5325614ea318d4f48c7cb3511a24ce530c8be576dadc7ad618d490e58d5c961e98b7cae9e0aa7b518ab20909e53365315d1e4f260b898ae55a317d1466ce1af5d58becbf06d1bcb0eb4a392619b2d1b59ab38e2f80b582e1d40e7de443565afe38be57128ae049e8dac37670bdcd4e1ac93ce40cc7d8617b3d355535f025319ca8c6264f098bdfe3c53dde8da21c786e70f6de2a53bb11ec6d52580a2412e911b11d5ac68997b8abc7c3fe78d5667c73fed18f4323799d76ba4f32abbccbaab0c8ab295ecc5715c45c948cb8ee106c9ef71511b3e7fb9a513cbdda27ade34393051bc5e3d5ff1e6417e9c7867c753d9))
(br 101
(br 112
(pk 7 18 0x6563901455e5da7ecdc9b9bc4c26fd3a65f701ea5f645e98ebb46f45e882892cfcc84c6459abaaa177b8e95512d17fd6d8aa787bdd656f95c5496e98929a20acfc78e93c55741b1d4de72f71259f7f9eb2a3d32af131a53)
(br 113
(pk 8 23 0x4d03815666a22c624626b8e03892ae8a86356b9291e4d3231130324c92868a1d58455527d31b90ae4d4c3a9293f6c630e934ca18c66f6b01d95c322fbae6e4480e9ecff081164c59e9b3edb4f01daa2aa42eac94407e13186ade86b7ff13d593a8758dd6af1455d327239ff3fe2a18ebb636da928e5ae6c1ea3973a256fa95f450d6d84b0c248c80f67bd01d32ad2ba19ae4f17cd72501f6d0df613c5ce89f153267b57582b368f260de117361956b18495bf08536db51a47d493737fd)
(pk 9 36 0x1b736deabe0dcf4a4b549e44ea30368a80e1bc924d83b316a332b03b2bc484f4ccd982bb77b1e4dd995267b915f28a64f1d01ff4759e9e7abe5fbed9695b736f4a24df2b31a3c0ec2ff2faca93a65dd0dc1d5c3d6718d7ad41b9c96bc3a4c1cc4b121d66e4f6f55575a3d7fd3092dee7d32144074f137e9dfb54d8f3a9d622c432bc7a659f03b6f4ea7a6b98c749e3d77f37626980e7bc26580e4f4affc2786f3d073055fdb6754ca3ede0f262cf2bb547e519f571e9a66a9e585af7619ec44c4aeb0159f7fb2b72348f2640288b4d5db68ab303b3d06dda678945772320c49e72fd7692d65b6c4fbbe3c4a7514464ca3902deb6c9e2aaf13739b3e698eef3d278c27778bb115136dc79bdb7a241edda98d1322a72c4eb17a25b6eff70fb8043ba6196521857d9fa6f7723dd3260aacc781d99ef3acc5f25b12793ddd44f1059bc7)))
(br 81
(pk 9 27 0x2ec50d6555189552eb77e2ab7ceafb358e49a3514754b1ca79c6ecb7ba35b7c45c2755deb80e02758f356193022e66d64074d90e3f8bef78368a4f2b8884efec75dbadbe3d653553034a8ce3d54bbf1544929dd71fd03726ba5da7e5b846ec755a6c7a2272df419f432f3c6f06def452253dfa6ae25dbb276ed357bdf67506c4a6b63dfc2759af0af8368c02320d92dc88c7a7504c1c027a235fda35d87bc4e468aed720d3d6e8f7588d958364b3a8cfdbbe33ab39441d65a83594ead199e138f2ef1d5e6b74679cbb5f7962b9749e678ce543227aec1adccbca3701f7d341a04d62588a627c1b1dbd31e3d95fa3d12ed8320d4f17cd1911cb3c1933ec213ac9fff6861112c50672d04c676c41ae8ab95db85da231e8694ebc253784bef06c01c966d551efe837cbd9)
(br 91
(pk 9 29 0x11e44ab9a67a1e91039a8d6ce8714d19a99ddadea6b3e57653abfffa8175776aa8d0cd4d73b77efb128a56335af346fbd77587523ede9ba65119cb79ef739d225896c2af12446eb651a7fb676ca669892aa864eef5d8f31aded191f95b20177aed5d86a57d30e6cfbb66cd91baadb61871777e4397e1bb51ebedee4a6c99e358d2bb383d3535bdd5e75709a3bb4dd9f5bdf7a78e352375fe8253ccd60d6318e28eaaa174d017e9c93f4c4f7ee3adc33c47b1ef1a0d6f4d23d3c49024958656e58466c71105d8f894f43128050bb3e8d370353c8c1bd65df106f683a751a8933d7495b1c32d856ec62de26bc3508b7bb3fd9757794d1badc8960d4fd76208353891ad1a1ae83383dbc8c44bb4a14bb2af3665620edf37ae08b721bc656e68c1246fba7992d1856f62f1b5cc15da9aab41bed14cf4db6405378f0929cf26e1922dfecfb844ab7b5f1ca5419af6eb3e67fe835bf49e8db3ebfab77a8b6f0d256027545e988a38eabbb0de8d072929b3933d77d62de468a9b5daace49e2267892b70cb1f893)
(pk 8 37 0x25a786f26e93a9b2ce9cf6562378cd4c4ae02697120d8eb4ca48088cea576da28d5650cf7122c4d4c6613636da2b4dc211f6b38ce7a314dcea57353eeb8c514eb5e15f62534f18c9f341c6267133574f155b7c458e194d9c80e113ec45bb5b08aa3a4da8d8e9a48b3d5fd25b65fbde7dd754b554aab338be8633da9f739e138ae56f68c6a341aa6e107d9e632aed46cfb965a0294495adec71f40a6d56863794da3d98304602935bcfa9970abcd79aed18fba6c44e58eab6fe5adca528adea912d56626fe5864d5da899a8a03b3e5))))))
(br 143
(br 121
(br 166
(pk 8 26 0x37f7cbe049c6a444bb21b2e6a9a3d19d9e2a50b918ee88475e234e3551a81879e50201a0974e2e5820dbb4f01bba90d9701a737d75552a8c643aecd50c1ae257014d597431bb2b7c3dd188a9c557d32b04558911e1a5f353a4aaaa718c094c630480cfc865280602c13d63d8c7e5712a25a335331769e3d77e330d0f765ef1121cd4af5e479efa35d44aaca547ef8c1704426621020d724c5719e21baeec7e1aff4208b50d358f4491301bced9e2295085aefcf55bb294914ba8dfd7daa2f88a18feaece35fb6b1ce4d67acd2090eaf329970625ee21330117)
(pk 9 36 0x3fff6a36fabc49758c11a2b72d2aac1bc3c4a59b3cc65e376ba0670e9e17d088c3fc178c496c884a95f656df631bf0f7ad7556d1a2f537654d811be07a35af8b1a4e79adc495d1feaa3ad09c442d64f578fe0368c495da5013309ba5420368d755e3f67c7fc714ae2868d8a5b0b18aae4d3b30b8ff633959892eb4d63ed95f3b3fc35d2a61c6a5fe190ab050b8d4ed947dabd2a6c493cd66babb57b1c88221a5fabb056ed461fe390b1b5d39579f59576b6bec4f533a9ada8ffe152abd875d49d9f4dc48329e7c55c79a6d6ec11bf6cb518fe96b6d8d8e438bd25ce41f8dcf8ae1ba6391cd3b599a8cc94750f42fb5a1ff90de6255980d743cc94a4253f86b3f1a21c4b271ac8695ab8d43488748894c7f7569ab42e8aa5c731dd9371f4bb9a2537cea85823f571d468ea451b46a0da25b6d228b82edf19b58661a3ce285c461f115d153d9c708a99cf34494cd6b78ce32035796ff7208d55b469ba6d74e58e710d55a6ce537bb2625a26e925c9e9b1ad349fa6cfb5f8f))
(br 111
(br 118
(pk 8 24 0x1ab3aa46a67420312d0ae44178a2f89692b38dee1768d6d5552de9e32dbca26a0468631a02aafd8c615673318f7c0d74979abc6a06b38ccd56f015769a766b12e336265af21eb03eb1c33ad9c5f61d5c968aabda6456b360ea375542e3363b7d57d642c14d93057c2e5f7bcf30d5718f4cd3aa89bd31b9874b4b7ff3a5fe20a263fcc8679f15e3615c6cec330dda75e0d357b8ce4b896c3cab753bb4ae1d4f563335793c4d895f2adab71fd4ec1124bf15433997bc9b6a35bb3edf5eb0d2e679bec4ad6e2fb2bac5d559388417cb8e0dd95d641768cd4eaa98d8e9b2fc88669b95cb7e0d4d17f289a9caf8d6bc4cd397637da6c972cca627519669f59e3a911290e2a02df13b3)
(br 124
(pk 7 25 0x479a8377a31eb12431b1af1d488d7af5870a54c572a47c6c2edf06ceccf7b88fde8d6bf353a8732be549dc27da195cc6cb2246997b2f198ff9bd251eec6cad9125d6047f8d2be9bbc662536ca78ce24a760254c48eef63a8ee91e6257dfe65f0892cf895b2b78998de3c7)
(pk 9 31 0x35e3886c7bbdfe2394c761c08cf3b3ff3f3262cb6fa9abedfeb333b7dd63f9e63611aa6d757bc693a76523580ab8c71b80b7dd6ce5caecfa764a1100f494d3c623850813580c98708453c094bbbc066580bff280437133188de635334ed373063ccad6df75b1d2b0c58cab6b5d2789b3e1ea1ac5bed4782ff0153b11a6e25de9ee6a67b5c34a897bc73c6bddedeade9ddd817c79b0d7bbdbd18f5873014fb2937b36e16393c9247a6d9f351ffed863a2a68931ece3596d7486ef762debde659b014f18be59be4d9f1972c899463671259f8d93b65f09ee23ff0aecf892269947b1015fe253e8d279953654ca996ba6d6f132788868cef731aad2770a6ca45d85c459f6267b9cc6ef6fa366b4cab834aa104b50ffed936237bd32f1f2bdc11e549da8c49452915ba1a8d946b189892452a33ee9e68f0202933b69557562c38679f0ce76d464ccd8576bdb01edd9)))
(br 81
(pk 7 23 0x5d131341d824f39269e8fa5275811aed5d84a03c4d3ca5d5572c7ab5d0c455e4393c4def75bfc0f94cec1153ea828dde295b5fe231ae43b05db12675b4ae0e33fac0772aa9d4684f415b88895127abadda04750893e208e0baf7c67ae86ddb119ccb774e0d39db)
(br 91
(br 152
(pk 4 8 0x421bfe57d93aa9c820ddeb0e8f)
(br 161
(pk 7 34 0x2e04e622ccf0ca14d7c44af71bf29b850bad767a8d16f43eed933ddfacbaad7625124f542f16f5da4ac44c1536c676998eb7d4e12eb8373dd8c32532e63aa73d4c1466df0726ebc57ba0db7075d79294d5d555d3385c9bdf79b1c5bcd86c78ba9dd7a6e637495d8e3a33555beed70c4853dbcf308b0144607554042faeff6c99eeb31b8b9)
(pk 9 26 0x104af68d5d6d77ec7268134dacd31737c394faf010b9a89da785c36edbd715bb114b6feb15cd6caccf3e8cd8e3d752e91e355ec706ab94d4eed89346af29add1e6b9b0efd08d39cafb18c635542ea75794e69c8f512fb09f350c820628570201d33a2da3441d91ad54bf19a6c9e8913d08d7f55d4da9d1ed776812041b94214db1d3eec75f6752bd4dd6868a31d349c886242e95b80a34e515360d9a2244d7b7df6c7253fc2edeb4ad92c27d25cb7ec44a32b127b0ed51698ef3384e5376a31de81c2116f426a524490cadc5f1ac4c6215bf19faa25fdc9efb49f88d65bb5333473626dda28890ba5128d8cd3b708d56f454daf798dd7c4e3fe072266cbf1d7dab8d42e2be8d13be1114ec46edf19b663c095bed5c378f48e864fbdf3ab6fd1b4e5a8c0e3d639aadd1e19b582d63a6650e8d46cead5758d714c6fb1177e4f49da75567)))
(pk 9 28 0x3932f1626a9bbdeb7b2f282ec1487298ae82f19cb46fb49cf4090ce5fed32c50f46420ab58a1bec329b49cd6c632a1b1551b614db1c41721b865140949ca66722105547967563865364395cce93e99c53c6a0407379c498ea015732dacf2d721d3b0d6376715d39d1b4ec456d1d011700e453c6567532dee4ca1e6d5da215bf2c9ace6a333fddeebc4cb1231b2cce751d195eb9e7944614b507328f53a439a80b3ec133dcb132cc6aad793491194c2e89396bb2b68d6e39c122485c59e4c68e4872b8fa0e2355865ee01a7104f7afd7035352d20a4e5732c1d3c33f5e6c1ba304b75cfa487d246bddf672ce6535cb6becd4dc6304836dca48656f6a837af26e98c6aa938b46ba5a9b21266a31aeaf3181cfb344d829c9bbc3eeba9d37a51af360dd1abcde1190a6d5eabf3ec8e21dcac482394f6a9959da303899b22663ae656a35c132d7adcccca626ac13cf7c6c9aaa5be171145011327ade9bcd03bde79865e35bb89dde9909a98fa9e65676a9374c3d6b1af17b8d448cbb33665a713ebc1ae3dbc2047960e9b01cf4e56ddb)))))
(br 145
(br 123
(pk 8 27 0x34c64540ecae1cc740932b3aa407a73a86a57846b76844959ab5d608b0b30db17f95c9e154ac73b0bddf4eef750c855fabbe11a3288762375433ff896b2ba33856ecd41ae40edb8f00fa30b8c728759ddf9372df613997ac016795f5640ec7d37e8f6563155ddb840ed1a65d67db3e98864ac4413fbc2337ef77d1a5d96795c2eb7bd482bbeff90e415d99eab548ea113eeec86286434adf51ec712467bb759ff526aa64aecb75d58c69c99ba6a6f1089bb29394caef1864d7fe6c09cafd38fa34d9990a92bad3694e052cea48646db32eac320d6595f4daca6329eec27014ce1911b6dc8cebb379366ca733a1b79fa564ea5389f4d3596895daf)
(br 119
(pk 9 29 0x6217396d93d5e1397427072a295640afeb13181c2765bbf3ce514a55740c5d84e2575bbf03b1d11453a81cf2543995d32f756452d5c25dc1329d602913598f79d3721e39bdfd3298f5eea656a3957b3cba1760b85129e6f9d70eec65c76c98e0445be5715f07d332b655d03d995e18ef404f3947382e12aa0b812bbadbe37fa73232b193c55777f18d128adb708c6b24b495abde769a0978e4750ab1159d96564b5b6c6df2f082c50eeb36ebd567d59b8452c17ee7c31a18ab2d2fc9697b85df957a67921c3995cbbba03beb0559019bc12ddf102fe9b7cd669e594ac7b22a894509cce9935708dec1ff32b8a281dbc6af1bdc2072be79bf5d6bb4212ab26aba63756990b5f7b8d69734efe4b4e48f02658e700ae63182425af21ca78e4f0e65719cbb24585ccf0c877b95c87b2fb65a6332eb25ddd1098df55ec4c73c94daaf72b905b243abdb9c51c96f43fe3a848b2bea967da84e024f1bcc6b7bc6eb2dec70165b9317f8e5d78285c2ab009884e6b599d5c225d90cf10f)
(br 118
(pk 7 31 0xc803b28d9acb482278928a4aeaa90b905876a326e09ac75621e188959eb213d8db41bf67481269d6a1bc0ec76fa2b4644cf93c4eab3906a2a6ab4afb05f6a97592b391254acf84e622a80dd81f961284ec769bce2fbec0432cb035bcbbb331b655efd)
(br 107
(br 121
(pk 7 18 0x3ae9f77b2e1b14497e9b5bb7d876243864f529242b3353c9a69e0426c0e399c6c392e298bd18ceb271d53616867a64f61d3be923d6e398c54c62c13aa25a6c3a4e9b0d871e76d54cab21a4ace198e40b7ca62ab70dd5e15d94dab899d503b5b94c326a31d85be313aba59c3994aae567dd5e3199c6ec16b)
(pk 9 26 0x1131e4be5212943764e4068a1c9b2fac58219b3006c62f41562f7dc6478d3d977e6a19156253c7564debf66c9a0e314daf364a4d374afeaf6d94d7e57b7d7f3d41cc9f370e359395e626325055b09eabfa769e27cd188e631e563a3131e500e6cd38a0491e275640832b9b971c06f70d0cfa301b2d590abdc6b1753bf0650dbe75b0bde7d0b8cb63940e1b8cc339a4200f7e176f895ef0dd340e7d3cbd486b70b52729a78c6fe189d1e6b29a29a78d32c9f5e13e1d9b6c4d69afe878e9b7534c3b97f4bc17d3657bdee6a379a62e0e628929846280494631dcb18b38625e370bccc2d276cd96f6fe1d6a9aad85afa24ce5277cf521c37599aac42edb6b00e8f77798a5a252dd9485368f1168d16199c61b85db6820e8385dbe89129eabf93c871533c5e86217278de2d00e9fe915135e291d4f3f7adb6f9373cc84af838079b18f28dc6ae5ad6339d3519c34644c97896b91d2cc08ce3317a2cf7a8bd5658297f0697b2db67529864deb714cd57))
(pk 8 24 0xad2680e55aa08d4d8fa6f3d4392a85b2a9366ac3e8382fab9ea0d98a3da301df46206d5bd2f31cc6b235430f1f4350e0d33fdd5e0100e98ad6254bf61c63b293b7eec2f35314dfe94d3cf71eedbff2121d37cadeadecf895fa035db2feb2b3ce35358e0dff13c6b0d98be8bb1a2e2ed89c8145728b17529adffaf8376122a8b438fbbd0aef543b6f9d53b63bddb9b848c620665db0395054689204b1dfa075bd9f47acc64b71d6ea12e99f5b3767a9081cab85b6657fe57c5234d43203609bc47820acfbaacc0575ab4c5a9150e5fb06ec73fe45eec98e5267b2d278643cff0af83bc742d4051d15fca4f2b94bb23cf7a24a65fa8f2eecc52c1390380e6c62072aad6fb49dbd12b05b6176c80dbf5967)))))
(br 121
(pk 7 25 0x1a9f8fbfe57e11a339112a76cb5d04ad9652533f5bbad887ecf057862f55e159a410cf6f9433ffeb260b5848b6b8e0dde42b33f355d9b19d8e490637d5589b2f6ae892125a9771ccb594d9744e67b46c18f0c58ccf2b86b05da5e455644d965307fb09ddefad18be0d865f64b80bbf20abc5e3362f70326eca7968caeb78bc4976bfd4a2921a7)
(pk 9 37 0x28ae98d56c17587378cfc9de8c4945e9a90a4e25178092d0d4fc4acc66a363657bd358f304a30c6f5b8c4a0321ca17fbc5133ef8c63321d96de9d18de660f8c1a325d29ecd0649329157982d4628ddde9e1fbbbc987f3b05f1fce665377a9429ba751948ab41ef7ac60ef4dec40d874345dcb371332b5d59a69f59e310297bc62375a0cd4a61909f684e65677ba9c841c8f7692b12432676c2ac983bdcf93b082aceb9ae3ad6bfabc63ca6bfb8cf534532ab2b7aaa3309db085abfb3822da8fc69e357068bda8c643f9a5be9ffc3fcfd3755a5613d46a701a0c5641cbcffaf09b5a2f5e31243f9bc233c7eff9b0951e20a533598adeff3c675b5b2b319f8938e6f4d84a6413fede191881c88944f9b9a6271d651a09e68b7a3dd61967d946b1b84bb8eed4d8220e846731d38baab45119a80bff2b1c4fe13f2a0ec7a0c35bd09d9f338cfb289ae3621bd0d4362c3a78e8359d662489b2dd352a65ed2ceb217a131f84d39b2955c6a526a3307b5effe6383784ed0bd8f3eab3b4a84ac57fc2b8ed4c79b1a8d8dbecacc55e523fc689c13dd3850bc64de51882ed60cdd7b91e54efeb2c709c349e9b895ffbd3fb7))))))))
(br 146
(br 158
(br 94
(pk 9 37 0x3d670849e7a2de5b2b2396f1ec36a99d6c1bc5361f3c1bba85c87239b0e564368c9371393da674ed246faf23cb637e679d449432f0a6749e13b4cadd03d13fcf744fbb7b90e5d2aab6a91ce9d4271f07c3617a8ab43d2d81996fa2d908e95c04f51793c07343a37804747c46211919d44339bd355e3ba233fd9d45ead15d706f26eb62925b755a438c2860d87ccf07b74491d6e7ae0323d3d345eab6a19d09d59679f5c2b529a8f3e8e62de855edcc39b5e94406eb2dfb5c8e02a9178af680dce908f836af428553c1f2f35d45b986f1cd52ed1843c8f9eb3448b4d8f03a6f156e63321bb764778c8f13bedd62df819332c65a79ec761459bc8dae436a3ce83ea2fb7b9aaac062fca22857bf14fba8281cbf9d5e9e2be8f86d6e65719e4f2309fe72f15f286f138eccb1d40bc84c3d2a2e528de0ed4f9dee2494594b73bb23b470b3de5709c09fcf340fa3ce94d3c5d769f4271fcb02d9c354f09cabdcb7a126b2e3b14817b98775e0c4f41b7309d1da1b5cce2fb3)
(br 139
(pk 8 35 0x2391e5f89e3d11e756f249e5963711a8284676931e1d24b2c8e2932c3c6f158756fc534bdd1ef76c70ac7a693c74322eaf6596fc7a2a9e6a0a04dd11b7a9b87a33c3c5c6fc968659f1bde5d1fe70ee512d79d36b7a8533c8e03eefcb8a432236535f511c2e263980f7903e96645d9d7dab5a2d323b1e51b57183ee86628f3943ad34f4d0227aa44f84c75132fadae42a660c1e49243836af09b2c8e1f74149260c1260c7367dd62acbda13ee9d59635f513014d758a6aa1448f1e6ae15d8097817138365aaa3d1a37409351c7c264cc527934563c85cf3c170fbbcb352386b8e6b02428522e476ba64e8173a4719de53596fb28bb6808cb06ebfd7a150e7eec7bb02e753d3201652922b2e3b24853553f)
(br 133
(pk 8 24 0x31d08f4cb150640ecbb575542ece3d0afb90f744394c7512960c574d7bf6aac13b2c650cf34787367d66ad07bed96996c2cb59da3248bc13bacb04fef21108acae3e4523b526e538517669a83de780aaa1729867ba028edee8e5142aac66268a1fd50deed1248f3ce530c9bc7be3c28926bd869921ba7b8e6429790e740df0de45a3b24bc64b42491a8281fc2cfacc398640f992ee53d5f633c1907d65129115961389bac04fb8cc263e43bcbecf56503)
(pk 9 27 0xde2b52b6836fb353ec27249d4b4e88a8097e19ceea9c2a6d318ef396338ec53f55996acc490eebdd075d167615f6860d92ef71d55ccf0165c78274790f5e3b1ac17f1caeafa555892025365cd093da5d2f0aa4288542276a93c37fbcb9abde7c71245e278bb10e27689fa18aa57a7932be94bb9ad56513c278a7486fa42aec9b9245e546b89c090ad4261382767de3153e8ad76c397e02ca04ea3a22f239a81b232e624bc8a61e47e330dc9e9bb7a296dfb449918bcd6da1785ed1658a938f35c8b8e7a63806cc0da6a3a799f56f528cf2a6398e6f76e7d130525a152317813899d1bd585ad8704eea13cb0125a13d6f7bcea1877df1c01153a7b1e52b1ccb792e70efbc049e190571e76f2e2f47f9ee8f84c4387e4c9e748f753c84fce70a101830aa13d165becce7575aa40c2a1bd3c3f33d12dabb158eb155acb228cbde5b53c689bcc2ce21ca54818cfda2f13c7c211587c8c19b2cb9dad5aed0fe1d562a514559cd34f2389e3f812af23a9dd1149e86f72a493dc9e048efec155a4fc32148ac86495297323bb437a9932293c4f541f1244c050a61c0628053ccb5310b0e8e1b0f))))
(br 182
(br 159
(pk 9 22 0xba868a3a9a3f698fe4792c4c3d876e1fd1b42fc3b9391b535e43ad3113915f570bc45bc642089bc476549684ead0e61f42df6a26f9d1da3e0c1c7243b1fcd71c4ece1db2b78c32b776e746d6df8beae1288ea0c7ec71aa1292ccd452865902c8f3a5d3d0fe6613874be1fc0b3cd5c5f22f1965cae3f8a4b3071f00cb2073725db3698a43c4bb723cae113f9f87a4a10bb1eafc89ab6e1652c8ec64b79b80613ef81fe3568bc449117c5e334d09c0e571d1ea10a51eb74dc5909c7da874bf79e2fa287c3707971ef8ce18ac9a1bc5e2a5cc59356aa6ef18f8fc16ad1369eb90de310daeb3070571eaf97e46d938ae079b91fb7e5842bda52741d682b5a6da4323c6e591a71f8fa25168ecba863f352de3f1c735ad706fb713833c6521ce3a1044fc5eba72599907f8e9921ff)
(pk 9 38 0x1ac124ae76dc1b7599e2c8ad8eb9e5b02c3da323c7d06721fd5370782e3eec1b33dee99ba0a4ecd26d971347d0934523fb30571f3a5b4a75c9977de6a5a4ea5f1af4cefe4e0ac3f01b9fa4e75d157390780cd1ba492c268b3d3415a13471c664409db9f9095dae6bfe2ec55a5feb721d5adf06da62257019e8117bc5459133f1aa1d10197790e433a0af4c5b1357059b7ff15d0c7c669ad74b02cae3f25b5dfef205cf45565c8f7502cbdda9bb5d5a10cd05779dd19957ae748f0b2623ede86d74b3451444e60c5b452b85c753710a3c9ab45f7625819a3660e21aed87b736924b68cb607218ec136ee3a3d766b4dde37bdd6ff03bde187e26ae8307b5eb233d06585327f26884d77919e8ec5e0e517dcefb7582cd7833ae3cf76b82eecbb3f2ed6c1f150307931fd274707c47034547a8b1ad0c4d14449a2db5a39ae74e48654d71d1162ec459fcd71ea74cc6b9adda3b11d98738f33741e2ee3b59b7d323a5deb9f88ef7aada23090e1ae19d698cc331d8a5b26ee447070183f477a88f06d5938d6d70cc1cbe0998ec670dbe433fb541b59a69fdb81fb71e8a9ace5affe27))
(br 186
(br 198
(pk 5 19 0xdeae7d168760b5a41e4c8f5b1d1bbc7249797173e3f9cd12755b8a571a4ebb)
(br 246
(pk 8 30 0xe45da2c8e39cdeb943b11b5f27e1c845e86d25c495d9afa1da89afd994594c57a2225e1d866f23ce591c6bb9e10b588e51e587d7c2bdad21d9e50e7388f2732d64730264b597828dc7f79e0dde48eacd050f31d1cdae6aab3ebc69ba9425b748dce683288bd663fee635ed83bcbbfd7187d6dc7239deadce3fcced6b081327c3b49d871cc1cd4152743b4bacd06e14ca956e03edb7ae732c20f1f8ddef2e5289)
(br 152
(pk 5 19 0x33a785a939d59686ca048e6133a94c8293e8875676b0a52c5e25f9cc1cb739611fbfd87)
(br 159
(pk 6 18 0x463982b1f5d0add8c28310ef5f5a5371545e1649e82b4c4bdb8b7e23b1cf5f728f072dce1279cc73bd2c289)
(pk 9 39 0x2d1eb34dc5e9a170241d32f1bcb80905b9d7c83295b8f5bb079be064e7419bbcbaf21d24bedbd266a039e9dcebbaf87cc73c9c63fbc63d75adce59565cb9b4d155a2f330fe5460f216c230b55be0301e690403a5c5dbdcb264fccb1d30e2941cceb2c8e2aabdead85dce86d450eeaaaf4cf7bbac846110cd077f9be060f263d45cd53afbc27f617e74877bdaacab3350dc2f0a11e2b4c2e7a659f87e6a8ab9ed7da61b85cb0b0e8f01aec84ff1fb76b01c7502ee87e70547a141d764bbfc736b0b7a2cb9a05ac20f4480e84530c6549d0eeb7dff590846f69beda27d355483bcb94c8554a24763dc235ddbc62f59bac5465073d56416831fbff5c6be4333131d2b4a8380701899614b8ac1e131b8ddef2e25edc7e4717626df68a6a18dde3d63cc3bcb5f077f88f0a0f0567e6f7cb8476ed61a2d686b36b91ca23d076576bed6e0f0f8fdaf9252c16c4c1d2e1e41e6a247559273a39977a0f018fc88c3ae7c288c4539ba2edbcea6617351d66e2480c54835111b5c1c07428fe47ba85aa62df75ae352b7616eed9576cd9f04cd77506bb4bbfc6bdd1e91dd65208c8ed7f2b3eff075f6cb0b83b906f075b44bcba107824e53f67)))))
(br 190
(br 94
(pk 9 28 0x16e84ca6501449c0a6f4d0bddcb2e9519f461513134f6ebde6513bed1c65dded12e6a2abd090e13aedaa4dc559e0dad2f76fb6cea3e0acd055350b384e8ad41bd09f60de8496b9c1db730ba6e7d12cabb4e41ea1137bfdc57d37bb86258de47652fc8709ceb1e2d3351e6adb10eee5beceb1d90d7496deb2ccefb76b298e1091bcf697ba3df62b6f477aeb3269af965e1316c4f2c5e725ce2d97cd3864762e16130585f965bd9c67d9bdd1ed7830f4b6bbaccd7db4def184f52fd06f3d142eaab6c3213b555906c876f99d94268e2a6a7517818ba109bd6c3e1efbb2a38dda5d4bcb05ad2438aa68baf5428a8eab695f7f5428c283d7260f826051eaef2d0d9496eb5ba2c790d9c6ae5aaa659bd0d062f05a38d691521d14be75886d17dd1ce5bac87ee70f9b0a17d9944e8e218ec2fac9d)
(br 157
(pk 8 21 0x3fe789c31e8be7202ab2df3abec0b614e806424d83548dc3f3c9080df683cb297fc2e8f9d75bed522a7d4190b7bae0cc6145439a9925dae3f3cbec176947cbb69597184377daaf77a3f2603215dc6d1ae0da180b8e63953ea0df6725b01c9c1f55e8fc5406835d96da98e170f1081e437466fb7580572211ea6e748521ca652daedaf91c4672f2212dbef2c639feb8e7fc860763adb33c0511b50551c0c3a2f8b68ed7358367)
(br 124
(pk 7 24 0x7e4263a3b6f82c9641cb2986acecb2d81241476d5479d496660578e741bd0cd15f6a836af2da6ddadf8e19878a92d1e19599332e0cd125e8c07615fcb0b578be678cd1534fa5b1e83c8454d4bc4d3b94136590e0b259d7bb47b4431d3ef2ceae10afb9f8fb3f13170bdda67b46ca3752ff90c163a6a4b1f18e961f32d9c0c1f8e96c1e03cb68cfa58534cf21d7759)
(br 165
(pk 8 31 0x5d35c5b8f03699ef3acd567d3541c9ccbc20f974764e17725d8ec72d7564f335436bc6e1bb32f583e078e0fb288cf30b858ce5ceaf59719164e65cc2edf433333909d6ea682dee31d2cd5b7c760eb2dd709abb51debbec076acbc83f761be0c991bc0c728eecc8321eba51e47216ca5e0f9942c4cabd516f2eef0bb278e6754bed5911a651d8ad414fc4da3a2a99cfad16bc9caa3752e937582fbb1f2ed591e88d32cab2e7502f41f3f792ec0c93fd8b61f1d83248f76ba10e9f5be79b5d377b8f82ffc5b16c2db0bde7d3576bec7ebb25d1d8076ce84821f0f)
(pk 9 29 0x41908b6ce7983cbb1e37e1867d9b8443c7934ceec05d110d9d66473f0df9467558f439cea9b8bd061f79fdc439d08e2e674475b7db3abc1e7506c3ed393b7a5d2ee390ef7768b62b2fceafb0ea681b7957a0dda57ceafb2625b28aa106e1f943cf5f67559bac55be17dc82f1e9b81fee4326ed23c7c0541e88ba5bd0b3aac3e0d9d5c327174abd26e6ecc76503a507a2fd2c05d1136facffc26dd5b1d8ecd10bdca0cea5d33adeeb17ad8e58e54a50f11c7ca5bb2ebcc3ab390f455549ecdfe1614ace85063f0191e2b5d9941eba490f9ff351db505c679aed1bf151788dbd19e68e39e5fe3f759765eaab542e6a5ced323bde938fa3b3285a0f5d756cce8aefc96030dd5e794dc161917d942a8d351c99f467790fd14bf8e5d079e84d088f47218ec172a8832643bdc323f155941fc2137d85d15fd5dfa3b1fb7acb662db507d375cefcc396ccc43a589b5f443f2335ffe14d700ccb74165ce0da192cd5f68eed1787c5b422d82c1b1787c96d729b7a03d10851d45b555edf4760b6b8bd06262e3f297fc6501a3c9f6c3926339d356ba4f59)))))
(br 198
(br 123
(pk 6 20 0x747f9cc4f1d69579e54a158314c65d61bd5684427a289498f95dde4b83e260b5a4465117ef420cd5aaaf0fb2badc2ace39d338a4ea3d09dd2488fba42855d8a4b2d3)
(br 95
(pk 7 22 0x23cdece8ec9e455eb2e5bf04f349b5ad523f6c0fac94a70a999c939245bfb6b7fde3d79c27556dce12fab6c3baaf3d5b965db8439abd38cedcfdde049eef5a7cea0aa50ec28a5b637b73479fc423fcb8e2c92ed3)
(br 81
(pk 6 13 0xbc8f11853ca4e295288dc2bb670e774971dab254fb93d12ca654d5123c9935127f8e72d3)
(br 226
(pk 6 28 0xec7765eeab2671ec7a2426b6564de557b4272ee58e5e647c317bad948f1f099241268b3f0be067901e53a5ff25d7181f7fa996c86dc5cb9d93aecb729)
(br 179
(pk 6 20 0xb84e497bdb084eb2ed52e6df76b38853c17cb32cfd597bb4c476739a127e390ed33a0ee388ec69244f24b8cda6ea5d89175e63f659e54a705424c296ec6923f945c2ff29)
(br 207
(pk 8 23 0x8dabb350a1d3f7bbde939e56e423d25865c7099d49c5f756eff079344e0c1f7d23b3f16deff71c96fc7d1f33c82ca0f25d087497da69bae5884ea27b6b78f56c75cdd3a83c324b90e33de6b703eec8e30376994fc83ff7b8e0aa6755da738beace5d73cf23f92e3d5ba150ad2ce23ee87d9f17ad251394d3cdb6659fa14199332c3c3ace4767e790647ef30be8732fdda66dcdc77f8585293de8be2fccb2629aef17cb7f8ec3a15a635f172fd27699d1273a37876dc1e5de03212097d43a5149d76ff0183cf242f3b4cfe8937ed29e53cb6514ca8de1cc5eb75cf25ca2852a1a499d73c2719f0ecb32c4909d6daf92f1e0f134e9f997fe659e483b727c481841e51579e5e753a52614f7ac3b5f25c0ccb422179ceec249763dd5698bd196b7708fd971c496f47f29)
(pk 9 25 0x19c0dea633c494ab665df2256ff2ccb5cf8e65825eae59990e2e69e413a108f72d0a65b9ff32d2e558c227c785cf1c5e42ee743b3aa6e59abfe57d6907cf5a45b25867539b65c8910e596ccb139c3b3a3d0494f0fc8453a5cb3c8764e705bb0263691b6bd69428b8734a8f14c859a1fd6d870ec3b5a71c82124a7aa75138bf2972cf275db09231d9f2d6959721dda9b590cb978e0307abd5a4d2a048fc871962ea7997bd249d5683e24ad99e4bc78a665add9723d971d997fe56ba91b5b62cbabceaed5bab6959cb90517a3fe592e848b4cb783c49479e31ea3e5b1f89e1e1fa942eda0b9bdfedb02dd55517d4824c8f49db78e17449d4ba85aa0d99f2d0a13997356956475b2e26ad38f17a429fc124cd6956454cef73cc7e8913de9778e50ed325ee78bb70a176a0d747e248fe23093bd29)))))))
(br 178
(pk 9 34 0x2cd9c09d7de73abb5956e7d152d97e5141ebe6f185ee2f5591e4c471f0cce8171d95fc141c821451d1e0b7055d52ed93da20de1485cea4206c9a2b7c17457b9733cc4d34e8853eeacc1cbaf1aed1e4f5ba73d66cead2691d373ebddd6b76f99c9f067201d0a73d763b37383cca064d41cb0b60b1fdda1903b37ce87d6ef2fe747aedc2992ef1d662f0780e8f5699db61cd8e4179770a660c4f031491da8f711d9bc2cb69b743baa68e0cbb155a4d5d908b9e7db02d4443373935046b6e048a3943ae44d3a5eb37f83c065f01cba1083a5d55cb6da64434a19c7805ea1d1598970301fec9e3c9307a580599c9f772d95322901acf7a0fbc62a7e7bc841f6a2f418a8d241f5d015ee3a03b3a8923ad53e99c9602dbddafb4765bf2acc1f2f7580e541617c1a65c23fd7)
(br 111
(pk 1 0 0xd7)
(br 121
(pk 1 0 0x3cf)
(br 86
(pk 1 0 0x3cf)
(br 222
(pk 8 24 0x3dd7443b62a3fa286a78f2d09966672ceaf19f541b0b4db8eccbae3de96138f9160c5e3ce0b92454963d698f3676b944de1633d644ddb68ec5616a7882060e615d9879fefcb1143b5d816eab31d54496fb78d5f1e2ea141a185cce4f6b86f5be989e5e699512c9f141cca52f56603d102c426a799363ccbd77dbac6fcf40b8311e7a86d27b2a3b564271bfaf10db8b6cac8c2341f8c1fdefcb5110b9084cd143e3faddbe8f4d2ddd935ae83452a35548185ebb0f91eb76635ca284a4d13ab7de3148fe8f35ebc1cca9ce9e1c33213380c03216faee593)
(pk 9 30 0x17d961cd9515bed54760b3909c43ae658fa3cfa79da861b788cd51bc7a8fecb6bb38b62e118df9457e58587a0b8ec0b2a6fb5d3ce6e84fba6a725d13d581990ec25b674dd6edf0fa3b279ca588595562339ad16c540c6b9bc065bac9765bb305d743d8f2ed1c06725e3c97f74de4782565c5fb3d5e1719ca9f55623c1974b6728732c7caf41b615b8121f21d97dc3bae15ad03b6fba330b87d5714671d0da3b0de2d99b6c8e32d9cf222ab2888e25142337399675945b8ec096b858ce1dcb6519f5c46720d9b085a3b1545d51ef569ca14094542176b8379cabccce86f2e6af0ac328f471095328f96ddb10c76b74b5981fcb395d8cc3a7a5e6a8363b5916c5bf2a061d074731fd668925914f9395ed779e855984edf47a0c1dafba2a5d0b390f50187dafbe8e65ad93)))))))))))
(br 141
(br 158
(br 186
(pk 7 26 0x1966b5f15506ad2990e7aa15aaf7abdf6e205d39a955e350725d69096edc5e7bde1b85b649a0bcb21d96c972df8beadb42b8ad29e7bc5f023de5142b2dd1c668fd0db6cb4f42009574c4f3cf5a494989e5d8a0490b89e84d76ba9a4bbfaa1d96fcfb6b185aa2abfa4a94e2d91e82c970186155abef21dc6014f630a735963d3332a143d0770aed0653d7)
(br 176
(pk 7 18 0x187f7976682dacb781d8eecbb158d9071315ec31ef7651816320abb202438a9a884f41b85c6d01f28755d8390b3ee14c8654a5261c170b0109668c6f53672898bc0b8318d0e3917ec25aafb3e2ad714a3cfc5d7bfb9ee33ce25e20b9a90b880a790c162f419a837d906f15f6f3d56263d09975ae7a040bd50086c5d023d4f0f535b4b89b3ae27e9)
(br 216
(pk 9 25 0x594515af85dd4bb35d6caf704b8e1e05c3ca3136e9743c4ae902df626c603f68a34b414a5a1cf643cdd533b4d416350f2495e631d42def060f22e1cdd2e1c77bbb4a6659252e6c9b27acbae073216329b5c540b6a65cb1347817cb124c62ab8f64fc1741bcf21e5b7a531f96fc4d3c124bdae3f14a654a27a15d07351db03c7ee11256965108e6d7419961cf648f5b131382f0b038afb1a8b5a4494199c6e152b6789da6ceba0cb626663666bcf18e0eceae2a56303d75b4858c60b0d884b626e231ec81ca652078fd14325347b465b0389bcf17819634239856da17ec6fb3b4984c2d566a2f568143f35fba421cf6c2a749e4555a50b547a86853190b969e07e497170a5c3f756c9ac379543f19177ad99739cdb421ea2a78122e6ca6b8969632996ccc5bc0ef647efb129a8643f2bae2b)
(pk 8 30 0x3f476d90ed9263d7bc3defc1b978f3f70982427e78045e5f4184baa318f7ecd50d84c5d5a1fa150def1ebb9c2e5d76fb82e16d502c37148b663dd8e9402c6f75b31e1343d707a4928f6bc6374ae8c76f6be3d650b96c06fa46f136b85e5816453d6bed816af06c02b5f2d4cd84867e1b836796b9772d5e7a94c05418989c7a87a6b0165bcf5a5b61615ab436e2ad2190bba0d90eaf768bd065b02c1ca91390b5750dbd7c2e129087a0ccbae1490e1bebd96ebacd1768fc74f))))
(br 182
(br 159
(pk 9 29 0x1272abfa244d34c6f391c16b78f5a3716c8f3350c9ea4b46a79e7d45914321e74f082b4b2b42e264b7097d5fe85660af9cbc49f64162f45ea1aff74a23559add060b1245eb6218ae7c7f22f9d74a37623ae82d765b07b8a1ef90cd479a0d128641a19d35219eab8d56cf185cc8451fb644cb22b5991d743f93afe2f10ada0dc22bdd80b0af6dc1eab5d15bdf7316e849cf7566d94196c6410dba0d272c96cf3092d99905b8574877652125ffb7e5197a5b9e62fc7388f3426aba5d5dec8380ebb608fdb7ecfb1c1e08884992d06ae97a5b46d5b50db7ec7d91cc22ab82c5626f71d608bcb66784e0bea2bb701c77658e2bc1c7893f48163b6e5d0702c6eb2e10abef975be67b6fc3c0bb7fded923eecaf7f37ecc7a89c3f95d8c3d03c0ed4bfdb898e9171d3)
(br 157
(pk 6 18 0x6afbc6121e6b5f26efa0cf7b558279b1ba85f6be990d090c36ff1d0fc883f69aeeca3d6e4c8e219fb673e23f1)
(br 95
(pk 0 0 0x0)
(br 86
(pk 6 23 0x710ae7e3f7990ed36370db85da360908a4e8a8883db2154b2dde4b79a433d2de2506b3)
(br 70
(pk 6 22 0xb4b5cda4909d71129eed7f675dc26b9fadc250b35eec0560b4c4c433f609d35e0dc4bfa10ff3ec605b05744a5f525a648eb3)
(pk 9 29 0xfc44df1e6d23ca3bcee0aeb1523cfd1b4d6164111cb2b69d210ec3077648f687f823cd1623d447e5e03f24bce6b1581cd967ca2b79ac7335d04e8952f6ed6605dd01d6679f10855c3a43afe8f436fb460779b541b258af34225959db85741adcd61b8890582862f3abfad9b2027a5341b25ae9ad7f7d9eae2b3d301ceec5635fba26e912bddd6ca51d717a0c2df75ea4b5d9ae7a0b15131b2eb0c4a47895ee1ce0c1d823aa1078757fe2470e20e0391bcd06d7042f307d9478bf710ad65daac12121cf4d908d082b4328a3cfd0628eb8f4a31da2675eeba21d2c233080b21cbf25c9c3493f01e3c5fa29edc621d561fcdd39c5e450b185aa83017d24c078f7bf5f20afe128edd8799d1e95470dd2835bc1e4241295702b038eb8a4ec12175b684543ed1241b259f46fd1ef3b8b0456712f5da0c8f05a1b73516f75d92c1c0f4b5a629b7364230972779947b43a16a2d8243bb6999e2f1541a3f3e329d3c47a0b20afe2f5711c1644d997a71b6b7c862f125690c90e2683656092edcd60af4dae8f9963))))))
(br 190
(br 161
(pk 8 26 0x3b2c7305fc3716b1ddb7b46268c953dcbc07d306eeaeb2191daed1e39b27e6576e6cff802f9d6f4d0ca94556663e2014c2295afbfc39a6a14f286170371855c2dcbdc5e3f830fcde1c4f51bab8fc8e1765b6d09d61b0c6ff72424718d1596ae3f5ba584772270573f6ae59b3ae1f8ac19074a5bc78d734cfee5e18865dbc8ac5939249b23997ed50b478a96fd6ef551badb0bdcedbb79ec1b79ae6bdb66855096ee93ab4d8cd70fe189c42960927e0b21c373342a29b2d3710dc5c2ef555d1ce8cb0b21d82f75fd7686017976f1bee81615e3b6cba55665d2f12d040b755b)
(pk 9 33 0x37d76dabf86e57133ee833d45fd7e7afbc322ff5582331cb05b21b9d6e838fd33618a0d884d38f529e62c9afaba5884dfa5329ea3c322597d7f06deffb16f32e27e1eeb8ed1bad243bad2717c86bf3cdaeab6a92ce81da586330f63daeea454718d7605b29ea3f6becbfc7520a05ebe5722e1c752ee0afc457502a6805eef9d24a3d94f542adad56fa1b5c0eba72833dd15757d2507b20f4e814fa05cd2e8790d36cb875ae9ab6a36e1c653fc1172697e75597551abdc7cf06c4e786306e82dc5fef3d96de433a83125af8dc5d3b57fa6d73ff7c668a71f3d04df02f42e8a7d2fa4fbbfc86d565c0506c3ac39a4179e848e65db134bfd9073b69b2aeff639c95fae2fc5cd461ede8433f79b085cb7e6ae274c12b82ebfba2ba3a585b485874d60aacfa6a2d06f749c62c91c07db20a5bcf63acc1e5f9d5be5d0b41ade59743a20b1ad2bf90e6b0c541d63c38c20dbcf005d31d18669afb65b35fec8e27))
(br 170
(pk 9 34 0xf360a115aa78b4ce5e78deba1725c66bb06e0e9b9663ed90e0ac371388abb634321db0b6cbe16d3397aa7b950c9763f6a3186c634c8b6759fa1837961605d98eadf3cb050a832116574b617699cb541b26217da244ce3a69db6d2c8e0bd941df64b9cb4f5c8913418a8923f655bacca2234c91d82dbde89613124f3bdd7611ba9c96ccb0b18c164cd71cedb2383dd31cfccb0f1ccba21bddf6bb41898c20e0dd1d8daa5dd98866493a1acd719cb2cf23397a395dd703707116fa1ade7611b538b2c9d935ba584c590adaf8a8c3a3b7d0d8d0a51356bb82aec3992e7e0e60e64b9d571a156ebb7b8c24d964b3532d6c159fa24920f36bdd6596c23420ef2ee15bb88845f321e64315b182c5ee15d5d8736b9f84d1488c6eb03864974ecb62abb6f596b759b5d752cd402f7c54996c1e3d3517c44cfa443b6ae258167e13acc1f9f)
(br 107
(pk 8 22 0x34c264f4ec0dd8cb6db36d3c18f64b7af8bc16cb266d996968bf4f9d96f2da589eb4e9ab82bb6a241c8f0ac7f5692d14ce36be4fc72762713d96088deae3965933192c630484f5cb4c318cb67a0e1323a6d608fdaaad2792daf6d016eb8e13890dfe9996271ccaf4f070247ef7836d715d2c8ac63f80e8baa27d684eb6a25a6416de1c9db0e5b164ea15f6457750796de786edb419072d12d309d83271dce2d0738a0f4169b8163d37d0e9ed7650cf2c8a8e31a5996b60e4160a2532ae218b47a308b2d306d06f38a69e21635b5e788a264e13753cf8e13f49a77f)
(br 104
(pk 5 20 0x5b5b9f5d6ed74b3eb3578bc49058a497351f9c9bdcb10b1afe0f)
(br 186
(br 152
(pk 5 13 0x4ec9e9384f2a8596eb02ebc5b2f609a8f45fe51f97fd7)
(br 123
(pk 6 20 0x75a5a185dbe757faadc88dc25147892058a2e4446f65839ff0abf931ffd29daa728edd957c48e456433d1c92d0aaf110dd7f7d8aa252e25cdeb9107a58c071bcbcff3f35)
(pk 9 32 0x4d97da24ad2662f0992c2617c55e1911569f4b6769538c5098ea38dfca2e438ff79528dc71656f4a67e19758aa3d6f8265058896ceaf3d0c2edf3e847478dea543d92651075fc11f65be15f68bc2b6ecaaf12446243cf674626e43ad286991fb2dfe751306713d141419072d86e79b2d7b931bf1543478be6c913eb2b90ed72163c9d3e8f472549712f2bdec19a6fb8b5534050f32c0dca5dfe20f2db29452cca0e173e9962b349732cf3258a8f4e5da9a078684264b3e8965bf691f658241198bc57d2c188664e90f0eb2cfccb239244745433a77c22196fadd0a964ce0b28bc8676ec854bcea7d799b2df60892b7709f4f328a6e9ab7e13f3c3a4b333b52e367b45e83cb10d08fb964732d2da655ec9f8e4610be209ecc7897297a6fe41ba47e4b8f77ac67fa0da842215b90444552daa49d2a651e57c2bbd139cabfdbd479e632b3145a1f72ccbc06e749b2c52d57f9bc59c1d583c32c9a16a87307a3c55a6de9f845f4419537cc6f181da1078f4b6178613558bce5feb3c10883c54a6a9047ad259647d930eaf8afdfda325d66798928f0babd6e5b6f52c4792c1da8a5ff35894f)))
(pk 6 22 0x10ee4dbd95bbede7a25be0b12f34742a3adb8a45176a813fe2f3fe0c8e7f89cd74192ed1adc5ec176856eb2d888924f4791c7e0b261969639262d072762676a0c5e3f0b75))))))))
(br 139
(br 111
(br 123
(pk 7 23 0x31fac266b5589696bfc4617a9061fb68bac7c26bbaf3f4df3654c0ed8e4d52ca9384c94bbaf21f5e5b2db2233cd37258ac3293b544a2cacd3b016554bff84271e0e6fd49c8f1585adb0992859fb25aaf3f422c0f814b4ae53025697507ffc0b935648e93808eb7ad56d95dac6c2b8c7e244b6a4bcc7830737d80aadb66b2b8b2ff092cb15abcafb51ac52fdd3)
(br 159
(pk 7 21 0x8a34e2898125b5439c2f5798d0a79c49facecb1ab3b530e8b42badf2c7f4c864cea91d078be2bff6f6ffebb33b4d3b638a4021eefc8ffd15596af29aada822d6fc202e045e1f576383daa5357c9c0bab8bd15961ce5300fe8c7a6af6add269b2aefd07c04999f88a6fddb)
(br 87
(pk 8 25 0x23fea76b79bd520283d5e2a5b37654fdd3258335633e38270db69380a8284dd44a8954845abda65e25918c6e9b705f27d3996d80a4b3395f579d5e74288d6e2aa913092deddb58cb6ffe09ddf084d1e9d9d44afd1fab757d32de98d8e5bf584d1c551e132fe90098fb394895593975784c0523bfd3719abd3b0490dac747adc5d93d916febc4e5d95b7663e238d338e67dffb23cf275be9b84ce2bc426cb31c3d1404c7d331f642ac657db6fd145feaec522f3f72d3257de5d56db265ac8e2cb7a96dd157968933873ab29b8b201de3ba8bd9f4791c491ad5dfe5babedb1fba657c8e5778d56db1278b5)
(br 60
(pk 8 29 0x87b2e24bae325a748b5b7ef2e8f1257f67ca6c7358056058d9403b2ae89199524a6763b2ca66b328798f5f2702f8fa6debfca90ec506bb6ff933ff4ceff1cc74397f74c48c64a68ec8290fb896752657dabfab8cc7f449fed51e06dda693b2d5933e3b3e22a1c6a0a3f98c8eb4ba5b0bbf6be9a232dcb2e225149b20117baedd1e24b7c2ebf87cd65de0117a4e671b8d6d424e528a255ca6518efc6ed95c6af358928f2991c2ecffeb6c153c5af946ae0ac5ab6adc3edebfd875d3f7282d3ed5c596b0737f82b2525d7f61ca6cfab38e7f9ae4e0fec9c493eceda24fd0fadcd689638179)
(pk 8 26 0x56fd248b25325d3b748f3e21f38b50a5c5b263220940dd8bf0149da64b268b953b2df5fc45e92545d3a24547a185da2af0fb28bde5d458dfb3eac9adb8270a75db1a917f52775ba51e9d89b383a1fe2d9cb0496dc788c8f158a595b2c39477a0a8e6db42a763acae211ef4bbd96b3a453123a58eaf7471cd3f3c0514ad268911250c26632885d1569577102af15f471ab65db9676b39973b0e70b5b631d94638bebd1dcb4d35f6331d2d75aa358668d0e31198e048e576db588f262ad914b1d6fbd04d97af47f49db6a1c622d11a8b54c9a366af4540ac98ff10add92eba0211d5fa1c63aedb2b7a4a66ff)))))
(br 121
(br 112
(pk 8 27 0x55811bfb51e6788d0c6fd52e731cd2a76ae1ce69f0bbbc2d3b62f416e39da0dfdb4ad67175297fce2192a00b9358953257d1eb791dda1915ca7fa994ad30acaffa452599d527d1bf79d32a559a185acfbfedc43378b0a9754ab4f45e89ffa27bf4a89e1b25dd97669d290e1ce532bab2330b91dbe9394a39afe2c91559132ef448a9e27fe98f6d0b810092957af22780a4e25bfa79164499ddd)
(pk 9 29 0x4927bad56864702427952da191ceb744f37c3bb570b239822fce04839ac27534de7fd758131c4fcf9d4879d824aba88fd15b1c39845aa5b0baca208b4f0c9490d140769eeb13024c66723b2ca6664486776671315ed0496981b712744ab9d50aa5777afe330e72318ed49fc21eb1d591294dfa154f2b36fa30a54b320372c29906f44c6d7ddfab38e26cb23bb4597e976aed605d740967f1c26432ddd19a3c54f2c7029972015ebd026f34caecb135ba79aa5b0d8319bd0f5eaa5e74dc399e6584ea0df7e3731bd96494dc2d3ab4c399f5e73cd52d4d6992f31cc663b595f448a82b24808d63988cea51678ea17d4cf0e70b497a2d0a25149ac46990c805c90b3b34c39d280953124592bfb996c770bce9969a4e2a6bc4171491c4a57598affa230c8ae49ca1a946a9ff))
(br 101
(pk 9 30 0x8e36b2627fe98feede839b901c94070232c1f4cd3517aa166644f35812efd0c8f2713d961f1d00e0286bf1f587185b1e4357ca2e6451fd0fab9d6d6627c48fd3f63d3d95d48637bd5e226f3cd9689656a9ed7b853fd8506ed6ae0494f68baff405ae5bcc62baeeaaf299fa49450f9fa9e1d57a39fbb6b309fe76b8458dfb736a0e07307a2c0727e9839abe4e6b929fbbd01c496b709a6deb6c4a8f7209aa5a27bc9e6f6a83a24df431bde791c37abe02a6e939d23f4cfd8537ad6125aab8fdc747ccc184a57564455e6325d6d156f423d5c4a4985390123e4f9f00a3caef3db83e73fe128b76593def324ccb1f3aabc270ac73ff842b936b0c75154ba49e3a7d739addf0a2f80a6fe9b7270399f26eaeff722def32a00b55989a195dfa584546fc0e25d3269ee4c07fd548895f33e7e2bb)
(br 181
(pk 7 20 0x98d9077f8eb7685575bb6da604ab2139c9b6d5c5f6b09e584bfa075556e2af6a3cb6176f88b6d59278d69adb1d47894b6e51306939fe12c1a98b6d45bc993ca22549cc6536d9ac09ba16fe0c67b5daafd7b84b76b706e76f792c2b92a0f89aed6714f1aeb2713d13f2cbad409b3)
(br 81
(pk 9 28 0x1faab1549bde0ddd8a2209fefd88f9652ffadcd3e20f95f55eb9af34b6eb01cc43adf653b288fbfc9b4dae8f75b3cba0fe9bedae8954a3cb625015bbadc527991321cc95aeeb6d8f5a6ff33ea9fad34f09f749627932eccb5cceace8dc20add838ba39a68d726132c9f51e14e8bacb63e6ce8c2a47931ce5dd51749b5da2c38b4bbb6ac99c26e29e27c9dc9b225cf8cfbfda62a4f49dc94dfa37802e4fdd1128f88f598307d0da2d35fc73fe23129febb03a2afe5ff4c0725d907f6dee23dd7e8ff20c1d32fd26f720d3c7a68ed976ce372e859365762bd2418380ef28f5160fdb837d15fc1fff75937e8f4df8604ba0de4c7c1fd17eafe1cc1833745f6dadc7a373fd6f325debb58390765a68f514838606d4dcfafd1f27aa788cecbf784d2d5c93a6e50ab5)
(br 66
(pk 5 23 0x365cbbbe0c973c80ab9b396abd5168549c4923a3c5252ef4f35d9762b63976d44afd)
(br 46
(pk 8 28 0x3bfa9452db6d7f573465979c22c2d1adb61f3363866fea041649225170959ee24788b44f33ce769377148f3333dc50c557dadf4dc25d639ad52291253712b467995f72159aeb55b2dae07b77f657c5565827ae5bb591d8e028f1f2dfc4e2a9939e3e107c94a9fd0926e75245a50bdd36ca9d71258e2347a4ea0a9a72ab2ec7dc228d6e29d1ec801466ad49da261c6248459af52630cd9d6fb207629ad12676f4a6d13979a3dfa77fae6bfdab802c59aeb7f96ca95f3eaad96bbda990ab5)
(br 182
(pk 7 29 0x6b80e24b67b56e5beed943e993507f8a3c41ba9abecb6ca3dfd1b24f79bf6e91e151251ebfb1f641f832bea2d3228d6fa2938d75d0709ffa7306f2e03ee6a2c6ef655fdfe5de395f18f771e03cd01cdf975ab8add33a63eca35b9497576a0a4c3ef2e72938926b915165b5bb295715cf17d0c7f352be39294c86b932ac67141cd68a3cb22694759)
(br 178
(pk 7 17 0x5425834ec8e3d4488b2c57478affa7994401d5c7347dd5b80efdbb0afb2d18aff61df70fa3c2e67ebb1cb6add414f228d0a2928bad3279ff937f50b91f158eff2a2a977f65b7599e0e95338f44adfd52be9965905350ae5)
(br 36
(pk 7 28 0x834d196d683278fe896b9a8f9e6ca938efeb453496be9db54592380e296edbdb6170fb4d5c03c71bb5acd99aa0a5b5fde5c075d728507f8b2adc03bf6e8cc2e5b4d5b94a3f7603b8b50a9bb26233e8a306bf9c9b2051db6ffea1e60fee9a170f9a99eeb65d747974ba2eaab6c66475fcd59426d6d74d71c719da24f0cdae4e395bff95)
(pk 9 30 0xe7a497266b70aa515d6b7712181ffb15dca1a6a76f1945e726678af6f227ad8e7da2f08fe392fd28d71f08b7d6eae67a643775e584f46036b1daf94d7799aa4e01475ee5da15746be95fcbab6223778e41177411676dbc732df0c2e3d3b4925b073515d94aba3e9b83ab80e15c9b614d24492d85d0cfd1f5d87ac36bf74731bbc5ab70fd260f8e64df61779e4ba763ce1977f43712a6eae5dbb072e9bbd6ebfbcbba8335fdaf4b0bbbccf7da289e49578f0971cba5d5849e42b9174579a02fed1693adc5d68c9bece4fa8347a4fb223aff76c719baccf20a529cf112f280ee93fa96f6c8e66517a502ffa4f1995c44978a07373271bbd6e52e3afe0b9da4d543779839bedd31e0ff587983928ce3e3a61c87d5d8e76f49e4a5938feeb17ccf6542ff8a90149a3db622ad2580ef22eecfa3eb909aec5cd1cd12f28d63e67bfd8eebd72e81d35c5a95)))))))))))
(br 145
(br 121
(pk 9 27 0x1af91ecbf786f74bbfd2befb1183ed1ab03f15ea5d23c2f56d1abfa575bb7d7f49eb4fdd841b34e24822392b1860e3b19086789141545d15db4d7f2090f75960d99e5974df8bada3155f60b3751f02d349ce3fa6aae707cde1b89cd3acc31c5744ecb9d810ddfedd5b42caddbead4d68b4c094d3c60beff84f60bed1e2aae15d3c0866cb9380624a6fd2383e0314df2092b50b8bbfd3f50837aebab3efd69bbf2fda69dba85dbe5cc0ddd5ac2b39e6365a0d8a73409421543e397637b3c1491f10ea842e67badc2d547aa55c869e2123da24f63ddd9056e81a24e212b5c10550ff855cb39a64f5970b50c34e3c0a958ec67238b1b456e855714894ce53366760fff86fe9d28b7abb1ae9a9ff349aa64c929b9814ec9e844f18ca51c7bdadd21b8b2530b48e4fbb4b)
(br 181
(pk 6 23 0xd696b685daa476090b3eac8572bb613b8b2cd9ff3abf5f627b2db2e22360ab2aa84e412585ce95b121d938d64bd30bc9425cdd7)
(pk 9 33 0x2e02654ef646d8f83b4e8b5986557abf8920ba785613adae9016bd3549c61cb6f3d5d550bb6c27344d40887338ad31655544ab5b69d80a4e861709c9e5f23839a66b1683fee0392dd00c2bcf9a2ea0379a66f77499e4f23e3843ea88b44822560a299e4f53087bad10bfe85f43059bad311f74096e685a250bea6471a377f49b9fbb22a180e056e0eddd32692b3e0b7a20e01d8ce93676f715a4319aa4083b0ec144a153c636b6d971e5acd36a6404542e855fdee6b37a6eb34ed8235c523b2c2a6bd344b6e8b182e594ea3af7359bddb4481804a33570add5c1fbb056ea285dafb616ab296cf20d93cf5fd2f32a764d0b2fa335a1474c6cb355c2e6f7dcb775b6c7354b2b4ae5da587f5c152cba5b6cb3394c39d3b09a54a2232beae15658b5ae177b8390c5ea52952def2781cc5e0eae991ce5855a95f65d307d7565dae4f7970bb611540ec5194c32d92db2fe82e4b17adf3e3dca9face1f0b8fbaecb2bbdeea84521372cf207351f18c898feeb36dab2d1132ae9e2bfe89265aa2a921e208db251e2deb45c144de226e8b7daecb6a95d976532d66c9b3a78e4b82fd3e907dc94b6d011adb8579aa608db29729ff)))
(br 143
(br 94
(pk 8 33 0x391ea2659344d6676f8cc04749e63239088d5ca5d74dd6e698e88add37278fa2de4c5f33deaeb5b88bb403a20e7a6ae69b734112e42c7b22888c414e42be2125c5a8afb6b32a1a23eeb6b39032ed0e6c9755c51d1769ab882fa63317fb60365d79ad75da57c97710dc06eb210f96cc629266f50b341d57517870ea89afe7057d32a398fe4d865da298d5eb74f351b255a21cd6d17cd47f533464e364d77ca69af796c5545198123fa19284bb68f16f2d122d651d6d196fd76d98d5e6a55458a5423e215b5b9451eca6f)
(br 121
(pk 9 30 0xcd8d14d174b7c668a5f228e7131fc449e16b3e5719764550ad193ca527945349742c15988a85a9b36e68d6f2be9b9e6b3448f8e4d73b38446c12893ff2392726b5409124442bf493294482b2be8853fe47e9893a7d985f55b535a8ba6a6343b5cf938c65f33c7f2dce2fab64859f436aada9a278e449abc9a28947b4626c76087edc084c1f79abd7f19a64d439d742d6999c941ac02c78fa6cf87391cae5b4d4489805e4572552a765bb3a14a616818d6635b4b617457d888991c9e531642d2bdd84ddfb193c444d9f0b99eeb3dcd4af8987380af1a947c093e8b284798fca85ac71d2473e9ade5dfedcd095f1fc6bc3ec8c76d0e957429ab3e847e79656e6c749efe219d8466a1ac54f1302015110f9c26d9e11f6eb5b44c093e80bce87049906694d51b5373fde6035b50d9ca50fb0405e7132149f4c02016953b33888991dc8c631a19e66aaed35992f1)
(br 111
(pk 9 36 0xd1d913f647cf37f8fe2fbcb82bd16baccd4cecbe90cbd9231bf4cb7c2d79daaeb28b4fc63455da757a1676fd873a676bf9a78e0ad4c53af2da026cb191f299f0b5a62c9287fbcd96eb6bb04d5da518beaf31f291c977910f1e8b0521f1302252985a4918c598f1e7a2caaec29f4aef7a3affd8e25658504c73156da2f5af9056d49cd5a2424b405b21a26393afe43e380ab4973a1bed71b6fc84d42fb3b5caedf4d13267a74cde97e022b37aca590a3ff6b0f3133440ab8f32533bce9db2d5e24996cad32bb58896988f2c9e24afe254ef7a07e24055267b32a63ca96a0176bce9d9bdff2a4c805f2dad34663e229db847fd33393c2b17d44b8e12eaf9f115acc6d127dddb8cecb63b444c8e6a22ca9d873bfcff78c23fb28b2a31810a9453c997ff082b42b2c98993cfb49edf75abd943e54918adb8461f76b737f96fc13af845764cb238087c54f6bccc19bbfd3b08d5f35151279cd5ceb3187da2db0968fabe26f38af962b8258e2acaff4226527ff638ff23126146fd45b58d9862622b35be9f1)
(br 181
(pk 6 20 0x571d851de27f97d3b04caeb8fe471129624d41f4dcb112ae9e1368d99a3a67f948d99abb8e20a3dd6b739710309b7a4a2bed8d727)
(br 117
(pk 4 9 0x1ad5d76cf8948e72415b0171)
(br 118
(pk 7 29 0x3ce267fe5a8b4c945c2c167c1d9ce3ec3b3e024725a06d55932948d82cb598925114a8b0abb61537433cabb28327d4ddbe798cf1f60b0e2a290adba14cb3a8a03341f432966a14523f91dc9b2598fc9c2a4a1565b5)
(pk 9 41 0xd3099b3ae1315c546f347ced7c9a5f78d092d4c94427c269b936f28d7da0cc998ccf7b84d0e5935373eb4c57bbda3346ed78d95baf5e94c735c9c29a89a3e4f2975d82d1ea84c09b327ff55e9a745ae8671e2483a73b24dd0a073d91f654d559e5b6cb6b07c92c7073379775f67c4bbd23d8f66039aeb58d68f57599afaf93d273567c264a5486ec6b9afb23f8beeb43726335651bd876ab4d692bbde475d1bbd2712aec49639480e654980b1c6f67c856c07e693ccf7b8be29ff08fa5afb46dcd1edeaed8ec14c89293bb44a7f81b70a56cabbad6d5fd5a5ccc615daedc9bde21224f6da147cfa194cb5cb702c117c030d67fe2bea9aa8b5d49cd35d26ecb5f0f9e44cabd576d892853b6dca80c967fd4a855bbb5ef2398c4963a4e6aba520a87cae2fbde4742a607c67b97dbadae24aadda37b6d96c17fb5a8b29adf7a26b96c892ab5bb2c86ec0157216cb1d6c59932510e7c5604169ef4ceeb4ddb6d6ff432acb3511f758e291bcd54c722b94a10a856cbb715c959f0ad98c72715c4213798ac495d516790297)))))))
(br 118
(pk 0 0 0x0)
(br 133
(br 155
(pk 7 28 0x9c60f6afe9fb8e8f45239e656ec1b0e6cf9fb32e103f293c28adc3d081ee42b8200d5f7a0260c01977fa549e42835667621caed457d93f41bff4d6afda27a64091bd370ca76cad939b31d37a2bb1eeb3e99278b0aceec57ed6c894ea3a4c0aef63d96bbf70c75d7494c27fd6568ab2439c878b293a0dee5237ccf59bdcaab27ab2d1e3a52f693db24203653507)
(pk 9 34 0xcc8503abbdc20dc8e85a4c84d4265701838a58e1dfd21dd8e7642643136cab9610e6af0e70b4a69b8d537fd0f4f3f532f76b3dc49435a5569b9e6ea1d0d84e2513cf304f0cea15897e8955a220018f2ae55a85d555a6e753cc6f44b45664c2a1b104eb2b660d9f1d6fafe534ec4aba60b3c855849728b754c97f571110409bd014f31ca315edc52219565688de8f57838fda5126edb201d8a4055bc190f64d133daa6f0a665be23663e0089f06e5e711b846f44a64744aab68d95b20147c648317b2b5db64586e894afa6ead7d31c5e8aab21c1864ead15d4c95f6556a1273c6604ab4062f2b98e264e7fea15efba0ba101337380f819cf7ea7804889e26825dca1f34b34ed6d52b5406c3afe938891c96b05b2cf8a5bd7eed80f60aeabc7c82ca35ab9bfbd7bba4d40e7d1dcb047027452bb6cadecf80d8eb3ac9aa479740e295b8640630b6506ae4cba873506c3b32f767c85b6cbed))
(pk 9 36 0x2b92dd967cea28d1b4793a6d26cf8d5cd92a1deb26a9267058e7d115642710b385194cceb4cd76a369affae33fedaa2c1f91c295e57ca15cf7a0d5ead27c284fbd67c51c7843262aac84e4fe9114d67c06832163db8921089aecd23b2ba5ae1d4aecb2c1c07c1c9b7d941b5fc06424f2f3185e0a8bc1c51a8b565975cd4274304e6360ab2856ccd4bd18edc520e67e63e7cae4a74856b70a8398d8eaf6dfafe8fd3219a96f42220d80c5e1f47abcd99a7492ae91c49318790a10ec94c2b751e6727ab2750767d95fe7f9f8f30f02378c99f444545e6a9dbce6709cc7fe256f6dc4c8ac0e7bd4db7e63124a4ff2eb2a3c1d7fc74b80e28b1c9c09cd50c1e7ecaac827257689f7445ae3ffde3f6bb54093abcf7589594bc69dbcd03c9224eb723c560febba892cfa698ead4521dfeb7d3630fd274715c09c7edcea49f4c8e4d0f7580f93a6b4deec62b9244a49c8ab2cab8cb2436990485d65ba7bfc4f6cadda7143fb324e57471296e748ac882caba1cd0573f4f7924fae54acadd06474309db2b311208381)))))))))
(br 90
(br 192
(br 165
(br 146
(br 152
(pk 4 8 0x5bfccca0e358f8d5075b7f9093d27)
(br 158
(pk 8 30 0x721cfad7079ea11541b7f52e6d54d3a81b9bc7c872bb0ed53da1dbb4ea3343f7933384bdd3dbb41b4d0b19c1ba7a682db7e7bd4e29147a2f1f97369a6eab21d34ea7a82cbe31eea28bcf6491d6a5d617f754adbf1791492f19ef0707bae3d5a6ba68be1fca6baeab43d86d512416137576a6d7917ec2686e7533fbd5f75e31ead87afb3ec163d5586f95d61f3fa9322adb5807671f8f69e0609a780d14b7e7b178fd95bec5f3abc6e96bbacd66783)
(br 176
(pk 8 23 0xe67259f30b6b03be4778f43d0f17abc2bb700b3d1841d0cea9b5660f47dd1edc206214f0841d877c9d5c20f5b8fc06ff1f03ad60f1de1f33c66a5b7219dae32e94def23b6fc8762b93842ff5317c8eaf7bd4a3f3aae32776f121ec2c0e4380cce3abd50bd02ca8d39cb74b19f6fcba1f863093ce71c9c89295c78e13c7d34d6ac99c8f060ffde78cd76e1f8fb5dda072583e639af2bba14fd8968abaad17cea675b9e7e555bad0939d751e02bac96feaf2e63ced6eb30183df6757f9e8071e8fbb45e1d0b7ca3c06b71580583dd7d8fc851c1d63aea3df20f2387cfc3d5b9ee24962f01ef478fde6783e9)
(br 188
(pk 7 25 0xa8e6bdd4d34ce61b9e73a74addd14c765e8f6ae0db54ba46b37fbac4ba59d29e0ffc974972dc789e436e3cfe33f1745eb7ab5660e4f7c9e6f1bad94495b92cf39fbcbb0e9911ef4a50f3e48efb037cd3b)
(br 113
(pk 6 17 0xe9a75f203265bcec24e38772b4dce7b238f91f6b3e7ac5f09d7ab2298a5277fa2b556cbaced7)
(br 62
(pk 7 26 0x14a1fe5c8fdbf4e72892e24837a978c9b70eed016679eaf70fa9e575a25f65d5b092f2290bc6df9374ba995f06f125b7f565125871488eeacc1c6b2fc4dd65b0791d12aeb77f8b71485c16f1a76c70ebed1394871ed8f74cb57a1f0929e47ebbdc8ea67dd163dab9f945fcdaaad)
(br 121
(pk 6 16 0xcf75ac4c2b1af8484977f87c13ff1e6fea9ce853d4d59172ffeae7ff68b6a521f98938fab5f376fc93b0592eabd2f)
(pk 9 31 0xfd2837a182e74424d9566891f3d84f86897d9f5668ad54d37769d5be0371ea133d373a73c747cf68adf9a131d3d8fe5149c9649c3b0cf55bae132480e5ef999cc7f905a3ca51d23e778def380cf215e172725d35fd4530ccea693c93d49e927c38c3c9d5c93bfa91cae9ce843a93a18fe27b7e05ba8748c1e86e7788c743ee96ae50970e85a999c4d560306e756df9ea3fa195d947c46d60e07ce90b1e90ae79de0e642ae75291acd7b277bc169b4422b13f9837a4ed7073392c4c3d4f179377355a6d01bd81e9bc1c749e7aa8b1fd2755b9cd1277a8280e162f3c82b0564d5e0b2ba5d529b54d327b0a63bdcee0a4b88d73d36a672b1d1e493e7667495f2732bd90ceee8844dae9bbb566d56fa3cce0b7c8bfac26a13555ba4164b4ecd63f6e197fc872380d27534ec964f098f8f79d9ac3e4ff925c6b571feebb765127cb83b6e2b14e3c3b57a4549d1e4b856570b7cd459f849cae6f932128aa47f02fa41cbb14faf74c837dd6a0f6ee38293bd2cf7219da993b0356b5442ce2dd0aef68857532f1892233565099bc7f4356b593bf947acdf35b))))))))
(br 158
(pk 8 31 0x1e087850c3d229f8c497f552b64987f370dcc66b569f43afb84cf7ef1306cf267ba8c25b0fdd2b84d6fc4956a6ee14d8a3616c87ebaea8da02f5f7a60d87e2acb892792e607cd2143f6630939bcf1bf28d367bdcf222af4d2bf132ae87fc4f9d596de78deaf6a1de0e15ca628cf26a248565d5fbecb69a1f9303b887e287307f156f31984bbeeaf6b8dfda165787e57dd07a73c37388c9b84cee2ad319ecfad7356aa1a783af48cc9f6a93f64f42149aebce2fb28f626ea9af3d8709afc0f657dbc8eb2f48ba63da7c7a161e93c1cbc4d0f0305e7a8506db)
(br 152
(pk 5 17 0x83075d3961c96f9ad95e41fcad9527eaefb453ab59950a76c727c45347ae22f)
(br 178
(pk 9 28 0x1d635e984cf73042ed6d749f4cfc61c98d62d6ba5e9a8b2b70fe24ef03f6e3bdbf39c4b0e82c52333c89285dee516e8752a142cbc91c06ba728933e69128f5bb2a739780f3171dac2d272780c821f0f0415e5d2a55707b63b5dd57adce4ba9ed725904f435dd1fa2b4cce032db12575bba84bd4bc74237a6b0f019d4ae939056c1fdb8eaf21df4a2b0fc6b4bf90aee952bdc7ce5e31ac1f16a19fab8ccbf7dbdc744c99c12a7b426e4cf0e66889527e852c227297def671ec9b6e8574bb566159aad884e9453f0f1ef3f74c9caf1fef9bfae07c4d2cced74f1941f4169cd6b93cf4b72f1afe7fc677c93da657931fc181b8fbfa85aa949dbe577588b2a2bdcd5da4f09e16d74ddbe420d9d51437a4e0db4ccf1319e9e197896b9790c8dd22b390e0302bbab61056c74ce22eb8313ecdf2d907)
(br 186
(pk 9 34 0xe231ff93c065df9b65ae3042b3576a3d36889f3ba73a649dbe2f97faf87ff21f34cd6f90bf6e9ab8f89d2f2437b0b0f6d6ce0ec5850f998e7acf4c451e3d0f80fa4f3d1df2224b8beb77a738f461e910eee33d99f272af5e54ab756bff88977f93daf8f57e7fef57449578e90def3d4f23d6b34e687f0a961273a32eb73d42ead43112f245b555e9ac387c77f75080d666742b641c4e71845525c7aff55685bfc0b278369aacb5f20a1b5497f789cc3d5e856f9301fbfd755acbb36f49cf6b717c443e05878f7a447deae33917abd340628d0a24c49d4278999dda05cfc2fa4751343655bb67884e69c442c1e9479ed125e71f902ebc130b44a39e7816bf1333b5dda32ee0a891d3fe2f42e45b9fe1c1cffecef4491142c1de37bcf339bac7a17f31519cadc4c3a9fb2f176b5cce25fe43f0fce72deb5fe42d61b24f3f1242c6b2f3907a6b543e89ba4481a7d067f83c3e9a830189203d67bd39353e7fc856e3a4b1eb584f87dd3e5ef4e72fd3506797ea075b)
(pk 8 32 0x2e95e16f775a3c874f81ddaad396b83e8aba85fd4c6d92599c8a3ab64873cd5a9ce1ba6a3d0d5e37e9bb5feeb2133b5c983e5d134ddef0dc2cce1e830748e8bc3f8ef9bad39c3734c39e557a7c8bc5c223388becaa2df63abca68a3708fe158ccc635d3e3e06d3bc2d1e16826ac93efb2fcea3ba6f6ff3f269942c92134d17ab4968e0cf4c5e062bd3e63f901f3bdd45e133cc876512f6463a9cab36ca3c77b1c4b1f3dbbf199d2ea7d87c778bfc4c3bda7e712fd30d5d7ce073c8d3d9016ab3f43bfccf179e669ef1edbd3f3c8bc3cd33d07c7e068321b702c97018f6141cc6f43e590f7f8e92c4bfc81d0a168f56c1ee170de790e1bbbf0375692dbf32e5fa6a0d5a56fc90a7c3a47a7b4d4f8598c2b0f6f40eff338fe5bdf))))))
(br 153
(br 118
(pk 7 25 0xc6e6b74c06ca229d8de75351f8ae0b2f6509fc91c0e036390eefd4ba6d7c7f02e4e13755b5aa229d9d1da4df603651f9aa4e9f0e8f4553aa28880cf619656c89e7e7c933e50e0efcf698c165f27618102c3dfedb)
(pk 9 32 0x11cd33d00f47897bd691179e5f9d4c678c8e74640ed56b836863a8f5b9d5ef3180c9afead57a68bc3bdb27a24fcc26e41d18cf4472631c795a1b0be6eb3baed7bcd5ae57a29f8d30fc92138ab4877db8f42ce40ece0e9ecd01b582f4493c894f81ce7a4f7271b2aff226be55e6335ab99ffcb76f8bc7a07b96bbe55eff19e680e765d0f53e756a9aa24449eb307b6427dadaaf75993c44759d277fb1c82075b1a6891359dd2cc3c2fd702dd42f1d4795e68072fed3511e4cbacb129383cfc6a26b64789b2a3691e5ed359bde17b90dd341f142f1a87818089796e18be9a7b149ea19639d44d572a8e1bbf0b93c32c38aa2f91e5baf4f85e2fe998e0e3ac5ba6ad73d07a63a7cb6f7a28987a1c1d2f319a8feed6ba28fdac5d69816e5d6076089bb43d5b456b9a97d6865d7d9ff0fc4594873193eff5983fe408136bba3fdb0bc03ab9f4ce4f1157ade9ae40583e9afe4b88f3b7bbb45737a3c89b73a84f6c827ca7c52939f2448de393a5e6b3abdd74080ed463859fbfe0c329bcb62f598d61e93aad15aaaf3a904974ec3a9e579d4d6ca2481baeb7fbe4673f5bb6d5a83c9))
(br 159
(br 140
(pk 8 22 0xf487ded9229fb7c4407d26357872ff01c572464bb8e74c510dbb4ebcb7571f97321c0faba6e2f5a62ba6cc599797c66436acc42992f2dcfc665bffb50eb186aafbab72588c7a25f642f426cff85e8203225980cff6ab604216ca0d75d23302153a5dead17c9731b7e1843934aaf191d17c870beaf5710e3064924e33d45214edf8aa74ad8aea92d9ead34b90f7cd3deb1d3e63887a792d94293e07146a59d8df15ce81c16032d88ad3d2af1258e9d9321442a37f3657196c5e27cef47)
(br 145
(pk 9 29 0x6c8656e9d94c59700d7ab8a73b17c8e07548863d3f4a7a97e93b7cf31d03a191cc77442cf14a85cadf4c722ba5eb85dd3ad549c8be1b8de067ef7e54528fd584255dfbdd6e72b6bcf6b97e6780c74550bb39a667bf46f245adcafb46d40333408363bc2d74955fdf321fe9edc2d700da9fa16075bd9807884186177b8a75e698080c2e22796f48e8556b5f34fa55cd3fd174095ffa9f0841c02afb7b6e4eefeff2dd0dbec705bfab7f10447eddd317c09a675b0aac5500e3b7d6e533f48e02b75fa6859790cce5761c6121f4a6b555a410f92c59559ece5bd36442d9fd4d3f4aed3af2bcb269bddd3e727084aff98edfe234ff4c3ab88d349667397103056b70e62bfcdfedbf71639a6b342f486e27e189f4eff486a6043cfd34c74370bd7e2abf5fd4321552cce851e9b8420e17845accd5fa2fa185ebf4c8cc08aadf05cd30fce74b9613f402742c2999c82d73a29e9cec69c329bf58721e90bc550cbf47787cf73721abdbe1f7485ad26a1ffe483d42b5e7d6f905fe57deeab392f42675b)
(br 118
(pk 6 24 0x64afd37495da302efcafd917d14e9a63e1f804bda874aa7a8443dbe4b0b21297fd7f6da1a76fd)
(pk 9 33 0x1c1ee931e7145342855a5e331bfd823464c5fc55c6b48fe3e187e91fdba08175a10f48b83ed356c33914f6426b603579d324adba856a9eab36b9050c7e1a714f91756abceb0444163e69ec95c1e72639383a4aa9be409429731f80d5e173a9a2687127e91fc87f99151d7f15d2c57db27c3f2d82cc524fa6853d93e1fdb832525b0bc1c5d23b24bd1f854889812afc71adb44783f7e3dc371fc79778aa6ead2bbc66383e49b3c2168647eb8b32cc3243dd31d6654b617fc857461641ebade8641721fb67fc0be48fcb77a1c473da851c9f2e131b992ba63599abfc65b22df247e2a2f569c9ab4d0c662263876150b3247fc22bf25756663157fb2b5bbdb20b9a64cec7c637a8d322f90f054798f81226d75d1fa6a76a9699d07b64e4c622840a87a110eca581e06040f93fd25c9b992569a68a3374e1c2c2bbae112cfd8a84264442bf1a60b57165bee168c4c9f29a6ec8429617ff1a63f118597e26df7f88c188e09ec956b8bef1accbf4d21070a97725342e8527dfe42473a17ca6ffb701ffa072bed541bdd376dacdfeb611ee818470f059a8d56d1eb7c117f9d92e2f9f4741625cd5d49cff0f6bb967))))
(br 177
(br 155
(pk 8 34 0x7be9451ea77a6fb3d4442b1ada7e5d6d3cad25112425e9e38ae7d8e8f668888ff2a6451afa3ab8f4a4ca423f13b708ad51ea6f92dce6b8514dd4ca7aa176c472b9b26af4e9853da5d6ab711e143fdb36c89a69dfc855c8d69dbed1e5323a177a16359a68e57833fcaed30b5b7270aff26a93299d4f9db34d0e85650190a68380e6bba8898c4bffb4c2d892e83c872bfe8753774a161c9769b54d5371847efb109876997c17fb8a5cc478979e1f954473b9444a38781efded175a377e7afb0792e9dbf5da3f9cef90f64e6531c3c0c6bff2e3df569d44c07450b4974edf6160f50ed87e26dbb72dc07477ea6c1e48d85aafb01a3d063f4dbf82d276d8929dadd8e9f)
(pk 9 32 0x8e0bd36b5ba3daaaf3efe40b021718135b7c645933a1d0302dac06cae0ab769abbe51497439a010e8aa868a77839a65701711bcb98122a8540df67a6b9ada67e1d2f0523a4c7a834dff017a6ff2b8e9fcf9058bf3d74a1a1cf91ea1bec06ff17b0e3f2152afeea319f206147517a6ae9ea4142afe863fc169aba3bc5e74973d57f42abad886575fc7795e5e7aa53fd5bae0d8afc40b2617ce8fd3e6ba193e35858d71e5b1fc877ca14745a5d0580cb6e23a8321c7ed4105c55f0e7a85cbf025ef5975a50abf8aad55790e69c31fc8e5b1fbe4764e748be472730785c7e8343b431fc5521df24b2218da773cae26852718fec387ea06654a475fe247534df2df44939d8853444874ed271eed92f5d25735dac1e2f107e51e938096d148e2f9a8f47f21d4c0bc1e04b191d2f41b3ef89e9ea43abca622d5418feed4d137c9afe86b2b8532a42c39ac57e93a51cb9c1501830b5787e57abdb816a9fbce92efd434526892243d27656980cd47adbc9))
(br 155
(pk 8 32 0x8b6fa3450dd751455a342d4ea458f0adb91daa7a06eba9de4fbc379d154b71705d15a63af3c552fdf69603b9110d6ea1e45b30e8188f820793327b435f21c9079ea295df30240712f90bb941ed33a8128523b5a2474c72ad714849f988ad2db3f048b8a778aa173cb2b3907945691953b4228d52cad6679856f7be54bb645ed4dc8b6ffe151d8304b6bd35b48af27a8a569024492381f6464a39c80942bfadc52358b4ae751c95c77afe158a4ea972dffc53d93e41d6c15dac32d77d9ab54eb7f0bb6d12169ea3f5ba7c1778255a43974baa6ad6a8893e32030c286ae019bd66b65fbec19420dbe5ae6ad93d4126291d1e033ffd)
(br 158
(pk 5 27 0x2a4d6f433e9aaad75e7a76a9699d5b09eabf8beaf178fca2d97107b28fe22db)
(pk 9 34 0x2b8ae5e09751d5ea370c8ae1e0cc54fdd13ecf597239f60e43e22f81f21f13d650bfe63f90e071d0b17383e7cdb3753e5d2fa3c7f175ad1efe008f482d94f81c1e43afe3f91367b43d69abd2c179e8c7b3fe7cd767613e7d05acc49430b8deba07d9d703781559eb048776b5dfed41d5eaaf5fc82b2e2fab53e2b9123b8be6074ec7f60bb5140c1d4fc190c4f9161b610245f6b258867a044f9540e156767f911ad1c7f4185c5e319d56add0854de8fb54e5b29d80c164123ce8a58eff1de0f0b5dab605ce9f8af3d217bae3ac3116576b4c2e5b05506590b15dea1d3f029db6fc99c38a5bd638871a7cb9e0e4e317c7f5292c8f12c92983a05ef806d2ae04817ae41b3c725b438752cc9f9bfc839d854165bd90af063bd8ec17fa9496797cedc470f004bcfd1435b26b53b030096ed60ee4eb9d444a59da10aa23662dc30a5d70ada6751841ed9148fdfe414501a156e99532b90e29c3893240c254552be0b3c892a6074c93bd75a4c6b9ef990ec3c4a3c9f4b9f611ce85f1260122f4fad241434285ad36fa7607110b485b59d5b92e6a3f5fc065364fc91e9db5f25a0c7ef98fec3be5c44cae63db)))))))
(br 141
(br 105
(br 143
(pk 7 19 0x11d8c06dca65190ac22dd62a874c6454b40da93b2ec8a9954aad5118e738d61e5311d7f1fcaf90e075d06e1e7d4285cc6029e450144bde9a223b0cca3aeb1155e58a6d4cb358aad936996ebfcfa35c35fd34a61915db)
(pk 9 29 0x65dbafe8935bfc2b5d29a4e250c8becaaf3e9c43d6f22a3aacfc0e4da2f6e7146f025eeca1db79ac51df798ed25389dab06e9cc26864506191db151c863f7d0f3ca3cc1db374abbf801799449836133a8349cfa3097e8721a2b85fe239645a563004b190e296fe65303ffd274f8c60fcfa171bde76ead009754a4d062f8aff2a06e198acb0fefe459a03fa3e69f5fcd949d34f65fba432168bfca0721ce58cf50b9e85bd796ddb0c7a470653e27b60ef9a27edcd6195a527239376c75feab3f41cb6ed6a8626194e68a4fa735fc35b73d21957732ef25ebc91c27b269f094cf6350722489be22bf9fc17ebfdb9557b850eb45fa194ff4fdcb08cc8ad6afd1bc7a1e630055afd6fa24a6227b2afa06773010a75a5fb250abb3d90ffa4f91c1929b4def239a6472ab7f64c62991f2c028a3bc82c94e717910a9317f3682d010c8a34ed7f89ba05ef30c89a1bdd4adbbae439ad2734daa96fbdd12e13195f4cb2ffc837ef11399c50c43ef8d4086ff3ca80eafb2c9b51d32e13a1d1beaf55eca736598dc222bf94dfa0f3f4f))
(br 111
(br 140
(pk 6 17 0x2dc99a85c66d7c2a96850792e17c1fa63e797140f0d8f7ae07a769f2dc47f9a781672fcc940aeca781)
(br 165
(pk 8 22 0x77e7aa761cf719ac4ce27d4b7e993c9f1aaf26b61c4d1cdf2193e254579de87d4b22fc7bdf133b68289f32ec39d474c21ed823eaaf7914ed82ff7f7a6fcb8c4b47136dfcc2f89fe8749adc7bf4ecbbb28fb8cdbfd1edd5872dc99744f736a8b9142e1d6b24e2f88a1be6ffdf3053c7bcbe63431d558993fa4e223fcd6ef3ede1ade4f9a3b4ccb87b3ca678b64755e32e4f984efc27f337e29b89ad2e3244a7a9d5e44d5fb61b24de45f4daaf709abe444ea3b3b388be0b84ede82adebb111bf3ea05fedcb9156ee136676fd2796fdf6d8e918ff72add3b6a9dfbf4e9536992dc27cddec8d6fd0f075efdaf06a8cf9915ad272c9b6f9059ef176fb04c27e82de44f3c9d7be4c2f9affc2f8976f4189f13850ddfa29d1680fc17d)
(pk 9 30 0x10fa46fcf270b7fbf31aa4bf2ef0cadedf09c5798c2c137d1c27aabb16f28cc846f31e70a78104f675df609bccec3af640bb72633657122318b44f8504ffd4cc16a02c0847022d205e6fb38abe32be2ea23e08f3264dca8f3082671a65e6049922fb5ddb82b4b87de29cc8a87aac6273176f47b710bfe8cc04be693a7cdccf33b0f3c445265f9ab0c091840b7dbd4ec4576333a11e2ad2d4093958f5c94b7983321d0e8b7af208de1ae790e43b977daec0b5d1e9d9a94dfa169e466175fcfe2fc4d6f1aa253a930dd6e74991250a8f4dab769aacfbf30bd4cdf3ef13e69f328b994c6f3ff4537e998ca2ed57f6b0e203944b18ea5bfda9d91c663a4afd0b90eec2f0b478bf0f18f04176a23a7b67e443452a43ba4b5b91daa3379e2f61df6c1155be7ddb)))
(br 107
(br 100
(pk 7 18 0x2507128388b2d399301c0dee6b66bdfcbfb2d7e27f0e698391d144ad761d3996d7f3d34d9617431982cdf476b98fdec109f7f890bc0e535bcbf608a89a3dafee32d6d5a04a4e6bbd80ec6318593c7a1844fe98998d06534cec8f64f8f608a713aa27ed9ae03b18c67a56dfc6092ef89f8910f7cc683cb18c32891e89888361588b6df7eb3)
(br 145
(pk 9 29 0x1bf54a9111ee3e6a7d14d7d303bdfb2659247794c4a1a3d9227d429e44aa9fd17389011518ef598969acde6f75d96af02422d3e1777e8a077e996bfca22a7c6430ef9aa93a15d22f08b6fb2d435fc779ae8f52ade01410e67b3645a179df94d98a478c86f6cba91e3bf04d503fbd8c43009ac5f23ab66a2895d2531bb7d66072a2ff6f6581d828956a28bc398a894a61912477b27dc5fd8c3774b7d669d94d96190f00ef98ab044f9e5d44f81ca0f6a659d202fd164829db46635fd0ba660a38d9dcc77a7c3d83bf54c07226f84441577b4d357189312013a53e077ebc84f816998d12c11937c5f31abd34449a2204fd06d478dfd924b7a4f94c77866653c3ab67e6939e514327b60b0e07367f76ccb4722c44c7b088701190887bfd6a0f5491dbe2fb0e35330658c6e6a9bc2a22b9c49f54cb54af9b7a308be43973a7cebb211c094cfdaf0d3fd4fa15beb977b37ee314f611117ec62305f253cdf56abc67ef13c8ed84c6331ac5f7039a7c4f2a7b213944f9de7978fc122a3c335faa5bef7b048ef3c53b67b93c8e33cb0b355321b9779ec8f792981def5b)
(pk 9 34 0x3a82dae3cc161bb5535aeb326059348fbe3792ccae4eb342889174cc67560e58f6c18f37e249e32b1b7c1626751ad6d5a03910c8aecafe34f7c45144f26ad02432ca2aa62d92d8719aa5828a63153aafe22890f0b6d76b4f8664716dada85b61c822d8b7151c9a0e65d312cb68adfd9429d72c54df0952def31ab56926130480fe9891d4b62689222d88eab633ea6aa76cb5790e0da1812893e932c69a9f1b99f50b53c6b3058c0e9d95a4d1ed9355debffcc658bade0f478aa224304b54255b05c984a8706f5a9bbde1b0c5176b79e4d558999b6465ca64f5fff417eb783b28926e68eb9e9ce4bada5922d368de2f59e58b71e038ad14cb8729865be754d608a82d7f0bf254d21c8a54d55a3357afe5347b65effd35e193c4f6c4dd8caf2230bde796a812d947acd5a9a0b27d271e4453d7f357e81)))
(br 140
(pk 5 18 0x23b293edf578df57ae1d27d97bd13e544b2227e6a0cf9e09f48f4f013516cbc4a0f)
(br 143
(pk 7 35 0x93a19b6076b1ddcc4146b8a3088e526aa5cede935789b78215b3e65d37f88ec6bb30e20a6bd722a988fc3965cb8136e69279b4049568c20b5c8a8e796c21694ceb7c988a20ed81dc437ed70a68a865fe5301ad08fdaca8a4122bf83f649e6a25)
(br 113
(pk 8 26 0x3b4d519631398ed2629eceba6460adf8f0b18e949b6bc04fc8c6f90e97e58cb01ed5b1dbf2d77ff09156edfd181dab0cadc2df35a6b98df254159f5f29e12d9807cb59a3db21bb46191527ed9c2cb2388c2eab149ade36d89432d76a3fa81154edfe9f5fc132cc651e16b78abe43a9e0bb7b370e948f93bfe1d536d9da4f4ddb79604eb4557f19a6becc6edff4f87937a4a0c839356a3ca686f7be42796db3e53faee47a99a1b9c64b85c4df6f3c87250dcd4db0b1e785b89adaaf7cd02e6e151909356bf80b5db24f94d1e4ffd)
(pk 9 38 0xbc07798eaa4d6af19afe4721d96d3ed3b7054a8f63649ea17132a62927ad1ad6c13089bce8367d21d96a956606c752fcb09d68172f758cfe51e16533e4afa76b352a4e8f4f9bd02f8b91da3a8ac1238990e8f6327ce4a8afa64df26c15bde33ccb62aa54794c0e4ffb865ae6f8cd7f11b54a955a38d521c82755aaf49c475c450b4f85dc2c13b7e47be5be4399051ecf99624ebdd8d73b0cf913f9665c37586444543c8a6aa3b18c7369a619e594d6927cde16fab5bb7c455fda6ae095734638af903b21311c09d915597184f5396f85d5e0da288b2d433e8871161909d6e8c250dc65c04a6bfb46076b863ede3fa131aff397b603622379781c37156aa9405fa8f2394d5ad193edb13fae193d0ab0bd97eb6c2e028626073e8e82f4d03adfa67d429e5322602fd3df121c329e7eb2de33da3df300fcb526e31f6a14a6020db249f7e8f5b617431bdee1907b5c7f8dfaacac0b3575c87cb35c096ce2867463c13656f728a08e7765e60f75c6f7696ff4779aa0b0f36fe433567b929ae5)))))))
(br 153
(br 118
(pk 8 26 0x1bc0bbdcde7cd489207212e77d965bd1d6607125f36e6519b83a4ac11cc1cde67b8e53e4c22f71bc9cdaabff6978aff9598de321829791d52d4f906d3e44f2d3b5ec60e5abc8a8e86d579ebf8fe65e988e22748b34794d135a56ea9769288fd623aa556b33cc76e0e5dbcd349c9f3a9972a46e432a42e636a91d5622b7873952494345252ddbf965bf04bcfc2c3d1f8eb4c2f267cb91c86cb34f20e687b0c7c85b05277513fbe1eb187b7f708608597aa4c69a23599edfef18641e72124fc884a87020365099156f20293f04eff732735fdaa7e3387a6d0b3d9ca940fff306cdd667e0dc276e8c0ecbb2d1)
(br 139
(br 111
(pk 9 28 0x5a665120dcb71d1376f8d7f2dd8d77d22ef28cb48ac4fba4c773ccb57a4e727de4637b2fe69c48e89b7e7678fded7d5e328cbf4a388e493ff6ccadb11e292815f490d36b45f6f79051bf424970e6bf8ce63ff3fc8d823cdd8927bd90dde2ae76dfca6f879d2092edfc479911b0427efe972de9a4dd85683de89f7ccd5bb431845de4a995a484ed8415ec1cdd4f9ba45fbaf9d5eca7cce671ad2eef3f5339bcf7d9a9d474361db155e786e4a23e58ce0936ed2f26d99c794f85cbbc477187b4ff4e5137676585c4a99d31dfe5865ce9de652ec93a21051de758bd37da3fe27c75aab312ae785eedd1b7077bf3d91ccebfacc2b4189aefacbfaeccb6759b05aa86659bd74d43dac3a3cb6fe67b69b4573e3c991d2776573d1251478749214e8a8b15e094f9d27d46acca791e23278a4a20f5cf938eb6cdcfbb0a31b27425027e64921204baeac7a856fd4256a124fe5a6249f0883d3c8f8bd044eb0f27092a2f227ad24324b0e8ae91fca37f34595b3fe2d2ff57aa4eaccd5ddeeb07a2f4a224a257f47bd81)
(br 112
(pk 7 19 0x14833a365015769b7e797662544878940896cecd5453d6d8edd1d452398b30cdd3e8731d5bebcc1cf997fcfeb5613cfa1f3473f233d9596f984fdca9bb0156f433e87367f5c195d13ffd1422db67d5b967371cb5a3d6f8334c8ad6d55d124448a044a13b741aa4273b4d0e6ab6df6827ae02b46bb07)
(pk 9 30 0x3562f8c02496f5d6d19f32f23d61278045b1d44b05524cc78e40ed608bcaf72f09bdc9e6e6043d4a03f7b760103d5e86e64b4bc0c9c6b03b28040ee74c3ea9dc5e84a37c7b6cd6679d5567d60a25a203ad845837cacb59bdcbc012c267a28ac9e1ce93944eaca1ef232b0f3074f08b55bdcbc1e03b5f48248498f0f4c9d24b647a5a3ac10e60721a38cd61ba120388b1e69e4787b048e35b12df72f0f46f08b193293c1fa7f313b08d76043ca46a8bc44399e8895686d5e193559bdd96d1248492635ca2d866acdf07b581db773ee89e078093c4ca21058f35aac17929242f59dfeeb6d35f2b77b26eed1bcd1036f1c89160e0e8925b92a2a184afadb0759a64e4733744979f2320e672d3448990e9bb2d0c99ed1f585ed44ec7426bbd327b769aa24be3c03742bee85d3754bad6f769329831065e12899af5686d19073720cbcc14f37247f6bdd3212adadd839f04cb6d5395cf529eee8d7d20c81926225b77ef7ba69a5d73d343baa0e7ceccd43dc13a582a2d4a9393e7b0f1ac4e64d13593e4bbaceab7f93bc3051d72d11785f5239db2a59c22d6f68c2feb35ff)))
(br 113
(pk 5 14 0x93744cd6e447cb036fcb6dd792f76b9a98c7ed9)
(br 133
(pk 8 29 0x2ecc95df98a42677bad9403327b6f5b25fdaa0564919e4140d924b47785774efe6e1276425b48f3a235cd6728808fbf21bd3619f393addee1e011de25073b4339beec323bd5aabb78069e3b4a21e7d338731d038640fc927b90bb25f91f5239e57f3db55123d65888d4e9f334bbe960ab5a31de67cf81f661e6e81c4ab9ed55fc4317e1ba6b7c07ed3b74caeadd69b810977a7b07a3791ce512d156add379a9f6d90df412ddf759be4bcf7ff)
(pk 9 29 0x227244ad168d5ed34d0e68a07f99d11245c8db3ae56b130922c856bfb2cf9f4935450d276889514d61f7467f778dd6f91ac04740f76006ee48bc1e074f319b64dd927b1493c6f1389d732e09776eff0c73ffcca67558cba76bfe56f44d15be1d4727bdfd25fc7cd1c5f68a4eb7e93cb5535ef0f11d3eaf8915f13af85fe591dfeb76b0e89fe928c47db0ea7ba92483ab4837d17bc8e6327fa459290e892197bc8ef96b9966afe8f45278998c081afcf2b2d660db5c9779ef791dd7091de0f251ffa24f9d28e255fdbd35abc45f26375b6c49159f85e10c098d8727377edcd4a514ed3227bd878d5648107064021e6af7b31de066128a2565a181d92d288731de7222634c9483bc3fe6008c7f34dc073797e501f35d40bdce483e24f99ac89c93903b38112f12b4cd6deb46cb1bf5790f941291e04bd9627a381b4320e12b2cd01d96f676e80faeb77f9e8b311d0c948e6768a764fa3c3982b28d77a5719f8f56e24c48990189d31be8ab789338eaff34f9974f53d9f32ff98c7fb2ba624ba7ecfbb577ae2ef07bd99575ac0ef9d9)))))
(br 159
(br 84
(pk 9 30 0x2e87afd5763f7c92cd93a89107b219338734a54a61521c91c9e8856cd9d1854165e154b7085e1e08b6ac10a83cfffc67dc9240a9fff90b66dd1e7ca95327982f83478feba849e42c674f92e05e5883731214c2f5f276966c85ec94d0b656ab03b5bc32d7cf4835b1ca0ca20288c7596a9558de2f2beb33e92df2bb1f818ba162a8ab7865a35d93b677c80c7e29e49752c675b0f0afba891fc784fcec7e8a3d2a448183d5fb0e1e41ad8a657f5f2e97596e496f95055a4b647c1b5566631ff4c2b077a11ee5af064b16d0906d47ec15b80d74c7b62b724798a802f322632bf74430d6f179772c3d8f23cce2acbd5054f75c47dd390323cd4850cd3d783373db066cc5bdcaeaa4afb2d1e536d92f64c91370529a15b686635b80fe42f6cad83914160269e5922cd967abce5063ad18d4f407c48f088dc8f2f299ebc6af31a1a2ade0e058025e17452a492e946b30bc993e5780c191f965d336d856fe135b4d5d8547ad7d920fe45b033655e855a4c63bc66db5fc540b673f10f1fd)
(br 204
(br 158
(pk 6 17 0x38297f19b397f00f0ec93d2e8f42cba7f418b6178dcebe7de1694cbf2119779e3301b241e175fc982e7e14caa8f19711549398e82e7b9601e2db)
(br 118
(pk 6 18 0xbcb33c0696d527c0768c0672ce32d09ea0c0b8a25d99a30a13e7a5ead0e90f3d022bd2c84a997f2239d)
(pk 9 32 0x67a272b77873be41ec1456c9a28229ef5746e33ef8e8837f0eae5da2160e60b4f874fc1c8e7c913e398eb65824116874676961c265b1d33b7baf833e9431104c2d3f71874ce19c2d97dce2ab0e428e1333abc74d7d2c7e864156bfc0e70b4fadc1e3f89cf6d93f316c4156f4b0ed11d27d82061793e3a10e8e49e9aa1d273465a3abc96308670b530a85cf4b642b4add2703c16d95bba4fd497f319c1c19753860f54eb4264b85209b22da1db2699cfe1f85f858c2b487390499d0ff720b1fa983d344e6ce3d5bbe7933b1c9d29a8aaf4fb2527126240489a4c06d95d60adcf5ad6f82eb7579e9a87997f92ff6fa139c78707b92661d86471beaf3d484f5874f8762820c1bfd0cf33a764ebe6218766c83aed8701b55662a0f5b09fdf19bde4711977a288898fdf2bb479456ec384943f9dfc9a0ba103c0d152cba059d6f92cfe0ba44a9c849d841f4297ad7d39d0ecb62b07ce5071e28c111f2fc15c7a28cc57c498300f8e5c571ecfad2799a945060ae125457d6c2284bc1947a64060fe492c46f9abedca2d17640af7248f48850964ff9be0aebc7eb69199f8990cb7c476947addb2425143bf97f4fc481)))
(br 216
(br 158
(pk 7 25 0x19c6f3eacd562f06e7a0a776857ea32e1e8e61570e1900ebb4241e8517c6f7180f245b13e855a84a3d765bf136ba7685bf843adaad3b6a8fe2f8c2636b93e675fd760c0fe599cfc27b2e215531d68cf56ab5cfa0f1bbcf2be6a9a5b4199dc55637a28fd9616428f4b667711704c6ff2db)
(br 118
(pk 6 19 0x19e32e6f978de8a03354303d2f4d069d81e84336fa1a6931f89f4341b381e3f354199c9f17be567a23934f44a8e5175f1d)
(br 198
(pk 7 19 0x13ece19e58b21f5bf85b033d214269f70b5d08f6fee718a455659082df23f8cbadf4c1f0b619ff4d14a7d6f12698676ead708cbafe7ebf314f64df569a67a0e21912feba70aad17db2af171c96d7f49db27c83b7bb60cd39abc062b54c7df3449d)
(pk 9 27 0x59688439e89f8368a99a30a14c49a77187a27e24ce791654b63f917b6e737f2df65270849619d69a3b285eb7c744df20598c5e7e6fc4e98556e174f982066cad80f422a85f8a453f224bc17938856d064521c913e836c94f2cd33ad455aa2665ab47d4a3bc9f05a4e28c5fc1adc43823a5b34d97b267fe1e85d14597c8be3a5b2990ee71a2507a4cb32e02655455be994fa4e43a3e688b9125e68adabc17ff89a7c5b9af91d272b743921d3a3fe9393e3a7a058ec19740d7637325a25ba9ed95aa6df658362fb8482856aa4e8ae7196ffa4c6af3fcf5351205f5bffd065be978d277055c60fc2aec519cb65c2f93314cb2176debe02b745fa625a3e72d7d13d2514c90b1e07d2a8b27db6bbde892739b5f0abdef3ce4a213d7d870b90b4c47dd01abd344928864f47c43698545d5e9a56931976f98c7df2399060574539c65d37c96f98c7d22c7782a3e961eea855a24bb30d32acb45344cee9745ce9f9326ed66166be26b60e619e5ed9a66b85ec884ba14c9a14c6db7ce58f9be41b2c4c7d6d76032af45f96c2eaf5bc97b99e8b6658e7666597747642a27aa9707))))
(br 60
(br 240
(pk 8 29 0x7bcfeb34e71975fdc5696be473386c9d02e22fe938a588e1f1d17a125c79a9b6c74a59d2b7a25296f82a8b0996cce9f03c865e0fdd6c9e89f0eff934f54a0f0ce9fe217dd1f87bb2425c52c4ff05517b9843c506d902c989fba4bd19a2713d031969790ea913217c93e3f29fe87eba39178fd458a42f241be5b1eb455ad3115fd87023fd224b654ac94d138909a247f6db6486ddbd)
(pk 9 26 0x33a594d1e1f3e98cd13fe97127ce5063a608fbc51e16712d92ff21d2d898102ff4f9b8bfda21dfd27ccbad38b907909785e178088abf89f48ed36a92cce7a3eb45b6c394c3990bf4e7240f0eb659653748592c365aff4c24778dde2cb82892029393ff33f69403927374d91f8423f2f41b25b20624f98f4025ec90bcf987e24c6cb1edb87bc4e5fa0627f7a1d21e856e4f8a3164212b8c7cd4fe24ff010b07d6ef9c12263c673d016db3f07ee357b24c61ba18f41e5e33ad83f6a2f318161fc49f4c6423ecb1de678303c7ea60ac849f9240b15707a2c11d436598c7a79bdc1e67720f96e5ee17c81b439899f2b6d1b041e72633381843721f2f1f92d920587c6f1f89309148ef0794d4b74d7c7fb213e1e1fa38ce160207c45873d212f2dc981674470309fcf13ff7a27dc45b3dfd3ea259c496111f07ae9ea3db2249c5c8fe5bf52b6c8e2fdb3a20deff68c49259fd874e768adde4719720a9571c488ece5a4ad3fabc5561dce319723a95a2740967f158e8f5b2a2c09cb0e9ce176db456ef738c65d7f52f0502ff5bd29cd))
(br 48
(br 252
(br 207
(pk 8 24 0x1925e16555797e86f9457f9930674973a4fd4bf64b3906b613f98babb0b6c98d5af96d9faafe4fa17f40264b3aec55639e5d91c3c1f05b51920e57817f96df3a20af4a180aeafe676ca122c8b6af2f397bcc6476b95bfa26843a025b2093e0f6cebe74b453b2775a07010f90e632fd5e5b5ba583e179de217875e37fbd55a9d976a45fd976a8bffea6ab8999c45c021e63009117e8e2fd2c43e790caa7bad88fb2673d20cff2a0172260af7a5b49c15db8ef0b2e920bffe674ec9fe51882ba4989)
(pk 8 22 0x2fe9fb70b07b9c65de41e9271a4e9ce2484c1cd7d2c9ce41c93fccb9ff125fc8932e115bcf4276e4491d6c1ee71aec429f25865d1445ce3ad20c9f1eb0c455a17dd1f92f440884815fc5e1cc2677bfdf23f5de9885d17bc49238b3b61973661d90b7f5d93ef9fd0d59c749f089ebf42fd17cf11a6472621c90a83c963f6bee2ce184877cad9b7b227ca626475fcfd4ce6c92ef738e1d9272082dfad343b3a165ef738c8ed30bafe4fb8b2408670f366e8bf2f2090f89a67485af00e48f35b3d07e2a2f4707e8f0a32e5de02d35bc4ceccb6990bb6bb3509b4d9c17e23a72d1c4b01d1f5f2fe4bad2296c1e6357a1b5d08b7fa699d10cbce9473d32c8ed32ffa31229b4dfb92355481c8e22630f96f95a29a2960fadf4d761ef113174f43df21d07ad81b97))
(br 171
(pk 7 20 0x7f3ba6bfa94977e83ca67eec9face1fd6c07db12e4b4123adc2f154b7c24075b70559afed95b8a41e7a2b4b29f0fd57f02d725c7f6db8294c7eb4bfe1e8593afd2399c848a97c442416f5b63aa57051657f7f93fa2124ff6f8189)
(br 207
(pk 8 24 0x1cb785e0e3bc521e85ff409979d830b2104b81848a624d3ff1665e17e209a14b0be3a078a8abf2718cc7783bc1d0b6ca6fd05a82bfc23062617ac2a51d309271b5f4e7528cb9047f89705c92243a1bd097ad8e473756776711ea249f41db82f8335d92fd11aecefc847017c9049908eb443e23c48f764d1b2496155fa9fa2686d3017f500e8ab6e312e2885fb767e8feb6b70f)
(pk 9 23 0x2b03743e2f688e25e6983bcf339eb5f0be2f48a524b12db65506674ce295d909a21e01ad05d2db7a3294e21fb21eb456cd143b1fc9f69b6d5a17f912e69a117b893ffe12fc4f92d810091a949cfafbfd610bcb66308b4cf5f3fa017e909f803a12bb7c9790e05e79a601e97eb47461e87a2ed7dfabf297fc02b0898aa05dcc56de48ff03121e8e27a11ca83e98fe09b4c2ce9bdc900dd805f2fd5b6d887be47131fbe5fa9f2fe74a3ae38915a5e3b6e4183cd40f2d9564bf5c42e3f679d992b793b1d23b6cff4f889782e47748e9309fe85e3a2fafe2263238fe04171d0103ec96e4733a584f88212f02ad078bee2675baa4444c96f3db2af8db0b8387c9f5dbf55a2f5b8090b26283ebb68be47a3fad805fe1c8087c519f492db647fd22491d4ab789b97))))
(pk 8 31 0x1de17f7aed740773926996566f91c87afe23c0e89d3bd60877fc02c637a03ddd306ca84f6482db27c8e69982e5be47e234da2c95fc7f27d82bb07bfc2d9c3f8180482475bafedb27da2b60bd39acdf20f3d49f5fde7b89c4b6cec9fd00b65a2c923bf49f3390eb82ac920aa5a36b81d08fe4394d1e035b96db27103e8aed2c07433d5820f5fdbd5c625a38a7fa5c6e9148efd30bffcffd12083efd4f82ed181f89afdb8fd1de856eb64d2381f64f4197e903fff948bc7d4a515d41adc06dec483e0f6c81e69839e87a5e21c4db2741e8bca84ce84d9d662a9743cdb5b0b0f48e3adb27c1e82396cdfcdec4843096caa5a31549f1bbdb653065d4fa56ffe0bdb2260f224f8efe9a63d0b8ce9674a7c8fc409ad9d7e855d3f916ea7933b))))))
(br 165
(br 152
(pk 8 25 0x4eebc5f6c96da3fe967fc180d74ff6719c9be66c96ce4f6492cd067d350f9c80c67b3b734d43215d2e9de0e03b18ca7b60b0e5b01a59b21f2da95660727f7a1be0ce46342ba0fd6e7fdf9ab05874dad5516a57da581c7787e0648b59a73c3f43f36bb5842519e8f67ca0cce4b1e9f2b6d6a52bc2b4265ba724ee4eb8c52358dcd0a5abc4df272258fb541c156eb55bd17d52fb7cc96676bbb506c3a3dbecaf91f8fd67734725b2e939e3ef98381e48e46b1f6baebe6cac16a98cbc3dfd)
(br 177
(br 140
(pk 5 16 0x9d9f92ffd4c7ad9455d4180daa93ae37cc4449)
(br 216
(pk 8 29 0x1e3bc6ad9019c87d747787783909bf0605e99f36716e1b5c940f85f13e73e22d6e1497c061f0b83e2f85abdb0b7c1f7547885e85924e9158cba6d6a8ea0cfc295ba981f657c94d2c1e29ff5185be7903ef41f4331abdbe3ad75699c5326939c83e16176ab6141b8ff8d6631d3c8be757f541b7d15af8d665c27f21709c349e14130b09e9e88753f38933929b0eaf6f5aed54f8f9dd3d0e978c7fa4183e0635bbf0fa98835268ef84ce8a6b77ccd686dff3ce9171af0ed521fe89714bafd3d0de5ccfa17451faada26b8f83cceb7421f7e4b783b949cc3896033dd3c9)
(pk 8 25 0x238f23eab1fa293eb74290ba605895a7c40b1ce12b4d0a4b9840bd13fc843cba211f5b0b7ffbd098b77f14b4503e3cf10b2dde474b09a08fe0fe0befdc222f64a0bea4a8ad61fd2e7c82f45fe03feff885899bf0ce30a22711f8fb4575ae9f1142c0b7bd308e0ed13452e3a9910bd83c7effc9b8c5f9d43ef996c75b2e2ff3d18daed971339ae7bfa12fcf27dfe8519d4c8e42c9095f302c3d6cd93257fa6649d0de0efd0f2165303bf47d50a3090816967b267e83cf6761e9149bf5c4756376b04bfb482ad651d64aa4c95b12dec5fcda0f86c9b56fda220e99736f83c6f97396fc4a76dcf26c11da0e8549c82f9ada64d57b6980e7d5c2e2172e7f22dbe80e26ce222f16cf5fa6303)))
(br 187
(br 118
(pk 7 23 0x97a44c9785f5766233bf863089162e2287ee60ba73a385ff6265555a82b2d0b9f40e79354d09a64bc49095611f1a9100ecf354bacfdf2071afb44cfaf660be5d65fb73015369c9f40efb137fb385a0cc642ca3ad1)
(pk 9 30 0x2c9a5b03e4d370b21d94e91716f54ceb8dac650b2910e0b9d89d939ce649e8b9e6c2ced543b64a6ff3890cf73e4e6301f359321d823f99c67ca17b9018762b646b5b10f0abb1dfadded64ec7c2c173dde8e9f785ad7c65c871fc1ded90796c9f9e3cd7a28d9b3353d85ddf9f4e506b796cce43b595e847bfe324d7fe4e34488bfe1721c73907ce305e1dae96117e973fe19667f0191d7641c28ac3d8f56fffc2a61e50cd41b7ce480c44e73d51fd273250e28a6ce2985a16635cf16e14ea42d90706b6716b615ba1fcfa43d521cc779cbecaa39da6d110b02decf91f19c0c0eaf419090b34b7a6be406235b81d06059de058f90933a4f4bbcf98dae130fb5c0ed56c26afb7c80cc6b74190978bbf389212853a80be96a939b9c6af238fe85797115cf1de248d797e635bda0d6e633f250ff1f0b1ad35f30d9ee27b0816ce05eb9d22d1eb54d4f70326a1419740b0fbb0d6175e3a42fe4ce61635dc6ed4da83434e70d241eb70f92e35cec493bf7b213abfd5e35cd1101bedaa37ad6a6169399fa7c7bc0f05c31e45c9897d91fc7a4229c4a4e631dd1))
(br 140
(pk 8 30 0x65c0b01dcf065caf64e3df9f48bea3ea1f5c68514653056d556517087d6667899fe864bf7a12c911e93de5e427205eba68e59c8e835d019fe7a1288adca61f215c69baf825d4c060f1de8f391f35cf45f0f7e61e948f3cfedcd3b9e250f51e76078fc4764e59387e1f8d10b69b7352b85aa3df788ffb651506035d12e4e21473e7bd3e6cf322e79ef799dae835d1175a3ce527018f5ec49)
(br 197
(pk 9 39 0x215f609a598445c4b7e64be95ab984d0ea908ec835a6e4cb9c7df37fbdd5235dd2df6473a0cd4f60ff58bd56d510e96d54e796fcb9dc24c0337b2d7ccb9a69ed527d35608976ee21731fad0c227fe23979f75683f90fe180e08f656eab27d0ad1f941908bd744b271f3c4be75304848e30a19d43618575c96ef92e6c90fc7c44479a5112437819d5f642ab3917aee509878444ed4cd79225216730e1f1783686750fc3e28ca962230eb8f6227f9b982d8ad6d7699f5f215ec8bceff7ae207153f6d48b8704a9165355b8a181d924520a2f4d7dba8b7efd340e4b6b9322add76de86f0b5ad1f827b8cff9723a87fb26b131bd822374308a523b4f8d05471b44133f13fc7fcc17d122e73d926a23cd1829acde3cbdf7a3fcfdf2c935127284c611bf3c85bae79e4b4d616add2723cecdedd93bba71071f0b192160765af183daa2fbad526743456b9ec0b6b0be1f1783f29088b8fe9ee4b6cb85f6ff350fb0423c41b038daa3ea11087f5d66033d)
(pk 8 29 0x26b8c08b2b2a765bf3f231de21bc1d6696215f6e71a5f48475e15ea09b2373aeab467a7cd94ec3c4ed9fa67497c9c4ec3d6ce9038bd8732e25ec28316c0e4b5ac26136b0f9d27484821cf92de83f21d742c5f018aad54240b1d4b568361fe52e5c5f673256c21d6cbf6a905bd64bec3c6515ea5f102db23ad50f81dc58c7db190484d4cf419ea6706c872fc75a6262f9f51ac4cbf0798d06031f5713515485aa5f14209af242135e4fcd660307b653b3d))))))
(br 171
(br 145
(pk 9 27 0x2712285129ea8a5c74ab73cacd0cd4653282ce58fd51466a924caf31175764ca778b08c856cc3dea879add390aa10094b8bfc022212d02547783c667522676115de60b64a2991dfc4c119264056c4df0728ea2d267fc656aab426cae91ca47c0f9791d1e79b7c7bcb41fca6a190b4f80f637db880d744a7aa19a9e56696429f35fc5b6cef5a6fb364cdac2f2583857a824cbd4060dc5e4ff10bdf6c60ddc44bd95fce6b4bbbe17aeaffb668c2f44d1afedb3fdb29f5499e2a98d755fae0e666d6b786293d552416fe8ab5fe85456a8bfd350510fdb0e891d3d91dafa76039201cf9e53aafe6a542a07354c85684fb292fe074b8aa8a4c8f3bfa6d70a3cead62b56c96893a9a8e81b3e68c55019a939b543c699aa9f70895af640719845083c9f0b49b42d6b366fe9932e4790f826c8aafb452d81ecc756ced85432fb6c96cf3ff00c0e0f06d66ff72359a354bfa99e7215b3e379e665d942791251e07356eeb83725f167)
(br 143
(pk 9 31 0xb73d50a5cefb26d759a3d94a66b9996c5f5783e63424ecd62fabcbf1fc870dc82e2b332e5bd6a184c8afe173fcf2b7078fc06d718c9566bf8135c74037a87614451c0143973bedfe2f85d5ee2bf8fe5347a188a5ce27a8171f7d9ac1dfd24078659b7eec2cfedad2d1f63bbee24156a1dc61f83c2c5fbec4e1441712202ee327388aeefcc86b5de43e32f4d9ff1741c7eff4dd39c7fb5ec8be410bb9c6c3888ebcf7dbe6df09b7c2e065170555bc8add36f57576df1361cf241bfe89c4ab3f5d1c23e84063ad42679431980ab54a8f699aabca7143595e0376f1d12ed6ce20e5dd695ead559738be5369bed0cb63323aa5c2bfad3b2d7d3b60809ec4477e4135298439daf88877a5d142b6547adc4a47578931236485874ba76addb2762515688b2e0613337d85d0dac5b2f8b68453ff0d6a7b271472cc1cf9db1d1167)
(br 139
(pk 9 35 0x18dc45b31a97fa83f9b5c4b65500e48befb579a8f26b3aa6d6b96d6627dbe5f4ec0efb0bd14f26b0ddef3cd52073931b463ad92ccdeed347ae0f0aab2f063dfbff66fad87e2e4c664a6ca762f0fc0b465b1e61e2a455a53b2c87c6fec83cc62a8f23ef40f72156a5303dd8febf8d77918d739ea860db29669f2dda86b4fc500a396e76b43cdcf4ec750159b66b45f2be6d5ffe463db07e2f092350bfe41d718fe0d94d6768beac17e21f0f22e4c17bb1d0a8bdfd41e867917d6c9479023f54b8cb93e535fff4437cad24193e8526e47eb725c7f7e9a9101c3e35e9de5e1f25a2f8883adeb4bb4a27224856129b8cc076b2137f8307eacfd4fa140f85de7be5b3066a72cafea1b8cde41535651307b7007b3836535df16979ff084ade0d6f7cfdb462f354e7b2cc82e1f5bd0d7192e334250adf5b84cdb9315ff6c9f87e1317f989b49b9bcfd0291efa991deb31fac14bc8376a45b3ecac523e0db4635b979e598dc1fff3cd524185ead95f35b37d6e37b73c7d5a2925a072ddd84cbbb70f1dd11ecf2b8c2b0c29f15e9fb709c53fc88942c9243fd189)
(br 163
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 182
(pk 6 16 0x1242632ebbf255e033a6a3f8824a2ddb8235b73c6cd7b7cea22429f21ad2972edfcf68a89)
(br 164
(pk 7 27 0x10686ad007a2852632e895b276442ddd151bdf22941b39ab5c9d998fc846b0adafb5de7ab465d94873519afe43fe0fffedc8e23a2d50b53b448948e5cc5559b5c7ec17f9a8beaf6555be45ebb21f99f2bfef8978adb)
(pk 9 43 0xfd2d2b7c902eb6793d57f0a81be621bc8be7a97ffafb5d96e1e0c20d85d6de7bde4c8706a55b21dfd45f7bd969ea5fbcf42be6fb5d8b625caa438321df379e4d56b707ffd526f07ceb29feb7d901d04177da1e9854fc0de035b79e6bd01fbd39e3a5ce7abe6416cbfddab71f9369a146fa2688fdef3ca15abbe0cdbe7ae49075f04f2482d39d9928e3de4c07b602961aac7e0c377f57dad906bac979efb26d91d16d740d94825ce7ae891da6dbad04b80ff465c82b9ef98fcf60f6caddbe853926ff2991da6443adb33c8e86a96a0d7747c1f3bae8a32628de19fc80e2e860f1d6080aa6f6aa140ce41ecb4873f7440e195b17c5bcac1598fc76e85fe541ed85b2491c0e378fd1e2af91d4deedb2ce1466fbfc1e1ef1d9dc254ad7c7c1fd91eca4deada656e41530ada2af124448f1201cb76b2ab4d0a5b911d33becfaed54a28beaf650791dbe5b6d9a8bc13895bb6dfa7ebabfa10f96b07b7ab4be6b69daed32d7d56430b92e43abdef7dfe90a28f23c999ed6e0721cb9df67aa1485f32604d6de5ef17969f3c5f1d21d5e7aa15956775be6ad71f86edb25))))))))
(br 139
(br 111
(pk 8 26 0x49fa4224a33a734edc4253aca5bb5fb24f873a8894475068f5d29b2f7efb01559be4c25b72dd8cdf5be88751e6524ef40165714192dab6e67171ed3b1331adc17d11de8fdba9098044c3eabd11127ffc264b344efc9afff25db3a3c75c43a2520fed1c8e32a12ebf5825f929aea3db66a235e10e67e6e2d541aec3eed1555aa4054dc5f0ce6b8d9d1dfe7cda80c511c9f0189)
(pk 9 29 0x68b730fbfd370131a1b64cf391de648de17d744bdc989445762d2d7448eadc98f4078a7d7faa4e4ff03b5f25d3b124042b27d92d71144a299db625832a0e7fc7def3213c11ef2992d4261133e484ec983d286a3383e4b4c7319c4c043e4b93e8912b44d74656c53460f41f24d126138a116513264edf55f48a5238c1d2d3c91feedcede352901fb45c7a26735451298d0a796b1b6df1d77e939c8398d1536b557f338949f168d10333746b0384c744e7a233911298c9f326764555e982257a6e8494ec7b7f19eec1de4e65fe15d760fccc9129a98c46bc72352bc420d9f7fdbabdf6f7267d0ba1aac9169b576bf837094e55e478311f65371ffa26b7186bb3e92c7c1f0275cbf8551fdf49c0141ce5b2f9a4e9db548ed7f6c7db7d0dffb2514dabf8126785d76eb672ac3ebf94db66b395d8be7d01c10778ae8bfda8cf94bb23f20dc251248eca632e9459fe6347e40a248b82133199ca4029bb9009111e4c056e4e6f95fc44099d9a28933a7dc40ced68ff31fdc4e556ad5b98d1233e8995a3f24f9a204f99d88ec8c625437baaccf75bec0515438da3392ea7cbfe8922dc4f42af7ff0f))
(br 143
(pk 8 36 0x17f23d8c6a45630dfe3b27a904b8ed2ab47219c58cf406f3c6bfb3ec7c6bb0879c5767671c3806bf1547aed71b7a6b79efb47208d62d3ee147f17f670b74def01ecf0c5fcedae1f3f1ad4d6e0717f9202892d8e876893b2d76098d0ad328bad9c1eca173881bcf7d9a94d56b72da76021ff90e8f4cffeaf2763bcce5519e43d325b1764a9ce85e939b65c25ceadf90ae0825f94294d1e157c9ded324f9d911fd7d454614287fcc1f57a17abac907afead026feb83ffe2beeb03fe4e92ed0c23eff013f008fc56dc184948efb6fa14bf5294acfc469f4b8b186b5319c4e61f5defa38471fad428553a02256ba135e2498d97cb3905aa4badd5a1f7f8f55e9db276c6729894751202b70f91)
(br 118
(pk 2 2 0xeace7d)
(br 145
(pk 8 32 0x34d5a172d8bcbfba534527d3b1ae1b6c4a0217f77f43e2fc5a618be042e79649921f7544becb7a20798ff592d7d2727c44a6e91badd945f83b4c87f6027ecec2919c56eb6996d6e07169920f3097fdf03cbc3e84039d5827bbbef07ccee461eeea86a87b2b3ec8a6631284b42d025718aa850c3e3097355b466b5696f44e4053b6d888bc061b09c65e0f410541e456ace9b94c05b62fff0672cbc315c96fa170afe431f3d93eff568898daa72d9d718d92b774a4efb60a24e5b2ff6a88927673a5daf)
(br 163
(pk 0 0 0x0)
(br 173
(pk 5 15 0x387b59cbfd7f6cb3ad2023fb555a2527c3e5b)
(br 164
(pk 5 19 0x4e63f23b3a4ef996e24d451adc3efd79e2574892233b01)
(br 170
(pk 7 30 0x36ce5825bf654ec09238c5acaad6f5b9e88e8096fd3b1f1307f652701fc9a3377bad86b86cb321b887f3aa472fc1e41e09418497b0920f996f427f309a5a4183dac3083add2710cdea9396cb7af9badabb601a4e9badda8aff96561590bad6e9397906ad7ebe61ccf6bb2ab67ca397ecbda3e66b0387da242fb27be03d0f45569daeb7c540edb2fcfa477e86dae2267)
(br 169
(pk 5 16 0x72fd7fb381c820da1b045e0f6c9080b5c3e5b)
(br 140
(pk 5 19 0x73bcabc2d7bc7eb4b82b6676b8c2b7cd0cb624adda25be993)
(br 105
(pk 5 17 0x17b0c055a72477bc7cce4d94b7920f5ba4edf35)
(br 176
(pk 4 12 0x67015682d837eb7d27f920a197e7b5d)
(pk 9 52 0x5a5a23e027247984b9c5a56c920e9314c6b32d2e73a8b4987b446412e63bc7ceda92e302ff28e88b8cb4a95e789223015e31577e3ed529ab7b50bd2e6a939759d344bc2091e049a7623b70e9fc182f76c1f90b49d26eb0d8b8f447ed594d1326dc3cd16719c014fea6b37a15bd3a48be025170aa5aae95b9d83ed42f41d4196fdea2f8fe9c61df71b496a0769b537038ef2e62a4115183c461719dcb28fc5e016483e728f7cc0e5cee14199e3bdd64c7f7bb28fc2e09adafe9b85c3a3e6739652a76b50985d372f20d92b981f2646325e504392de4cce8b07e4bf56ae9f40c07fb41b759acb9c060f260765355732eeb4fb5602d33803f9d13e4fc16eae4933560ef8f7906157ebfcffad011f0b8339c18fbb4bce9514dccb6ac03f6bb0fab61ff2ca1be881fbeba1367869382dfbcf7bcb9c86092075bed1f5339876adb5f9e76d48ef1ad1e67379e541f75324f54794d2edf832170e2daa4374ddbe75158a4e745f67b6beff339933b6afcb2be6133f60aeed8df0393655597e1707904c9ad0e9f9be3e6a93ad2db7d8f33b4734427fa0701238fedb78df67b54bacdb6749cd5dabb57bde2aad41eb813b9ead025303ad2476d9b61ffd49dbe6bd9)))))))))))))))))))
(br 165
(br 152
(br 141
(pk 7 23 0x5ffc84aafb31f9dfc301d674e01c345a5153a3db29635fd3f5663f4da43f5b5c5bcfe9f7cfcbbd8732eabe467b28adcd0603b506ff8941b824325dd32506e473ae75cda6cfef68c9a73d3040e4b6abde0f06fc8922f17ee4bb06c3898e69c7b34724d12a5a1)
(pk 9 34 0x467bf556f65185f648b119c82d60b132ee74e59e4993df9aa34df0d9e975a997aca7ed2ebb4ea0f53b0ece33a6933244e6d26a9cc40c253bf0d4c978be7586d0a332fd145243a6bed8dae5d4f01cefccc916d506d354e9b56e0f4ed1ff21be5e6307becbf3d487578ef4d649ebb5f22cf25f5ee3ea3c0cc99b583bd2ccd4a7efd873aa6d458308cd4e506620da1bcf6f9d41e2f27add3698d82d735767fc9b5feed13356c99c9e84356b3f06bbf0c7bf33892633ebdd56fb359d53484e0996e9da9b6e147ae3d369f9abb994e0e60b2b75d9834ef0467ed903ff8d7ff3d01df6ed55b0e3f4dc6b99c90341df2439f53536b0efb01b041a7ed43f64bed350a58ce86358325ae93c4c1e5da720e6d019ffb20d20a9c9faa4e62cf2f584380fe5bead6abec7d250966e7f87a29070c9e01b55a89ccd5d967e9d75c9b2073512ee9e807ed4eccac50ad8c4866367c778dfbec461a42d73dfd))
(br 177
(br 117
(pk 6 21 0x12d0662073a48fc5bc93eae9c2ce4f4293e1deba7d350781c7ea617e9646649103cf4745cc77f41d3d2f306246763)
(pk 9 30 0x7596ed64760e0d75adf249b93d0a35a9ad8977227a298c967d7cf7aff12cd788ca1a8317a3b245f5ae9f4d5893e7596c37e77f44f324e94ce4d3411cc768a4f894c41eb7bfc8ef6496e27a3183d9c071de6af9079e556c1717fb643db7bac6b31245b65c5da4bfcfc3d7d4da1607ebf3ab7ca4e25fe48e993fa072e92c99bed625909ab8bf4e589c4c48ccac93d0e2eb762f96ce4f9d91d13358583a7a265e6fadc615d70be4f907418981e25185275056703cf44f2f14ce341724bb3e6d45e05b17087b9506fd365927e17839bf12d92461cee6673e754ea41b51785ffae14da3f7d32b240e5585bf47a1a725bb7e5b3b196b29aa0c855e263f17cec72ca0dc1629cf7089222f9c484a5db5b615b928eb0ea0a7d217f92e73c5bd039b99308f845e5d81e3b11d92cda7bf2493ea87c82dd3c4942f69839f50fe0bdf07e169f276df1aee3850feb75323bfd0753f7fb552c5f4513364d56c8532725c6723fd55fac4efdf23a35e1cc626856e69b425e112d6ca625a127cb7431d55b5dbf925bfe84e2992fd671be626703f7e029f42c633bf0b35b0e5b136a8ebe43ac4839b5c8b49da0d820fc962d62654222e1125f389ed))
(br 197
(br 140
(pk 7 23 0xe45f27898fde7a0c5920d985f5d51050e59c9c61273058fec41bfe6fc6cb8e682572ff790e6ea0c3495b247e52276fbff42312782c89749b8d3cdd60f64ab2f74ec164d3f14a0c847a24db89f2dccf34f07a5fe25f98063f0de1)
(br 141
(pk 7 22 0x37c0da693d0c4ff93a97e79fbf9690c6b744f433592d357ea75bd9934dff94e60386f08c425caf9233850835effd35c97e335cc9a710765c484f4f7a6be41b288c2eae2996fb0ed93927b256edcc5a4e661d7e230b1c93)
(br 170
(pk 7 25 0x4ec7a7d1f9051eb0e077b922c4c1b21d0df359088fd6e07137c98ec85fae651e9abe4bbc463f3bf6756ee63dcbdf2ba263f6bb7cce9cc1ad95d71118f7f411874e37e9f55c25db30fc2fd91aeec0b1a17be81cb726d770b554eb3fb07ffb35064203)
(pk 9 29 0xd56bfb3d215de4b3ee269ff8e12153e4a0db2c15d990f59583668a06d0dae5e29f243cc9260a74d14067e1ea78c96b6fb389e43b71e81ce376836a8bda87a4ec454c03e481b893cd44394b5dc8fe3d5d4b06daa2259c507a9667a712c73a0d7183fb54f5acbb1fd158283411f64e35adc0c4b4243fb21b913625987fc917daa21d313396f83e68b30b589667af3cbf5687b146b269a57d41e2f2137c0703c90fe3db706296ea5fa9c1e2f6ab53fc6b3ab16c85a0f178990a76c99a4982a717b6664eb83d7ce16a94dc45992f4c7ad74d6b34fbf6fe1c4d3aadc8a4ead06cf94e6efc4bb37baacb3c10f6e5c3d862ccfdeedf6a90a9e28ea3fa288a9c0c1e7226fb23228be4f6a87ba60db5c6b9ec30f6646b9aeb353135c9fe89626fb6a836d749dbe4f6be673abf45e0df939850d7c977ee1608bcf5b089adceaf7b7d35f26711d64534335ae8bd82c38be0983b287e5ed35b8cf968cfb20f60ae9bf1d63d37ec15d6be9cc5dfd993f53b18fdb5388fdb23d22455bcd07ffa46189177f591893cd445c858aca769a16c38d5eed61ea73111bc84df07d3b5c1b1ad9df6d559a4e032789be5069f))))
(br 140
(pk 7 24 0xfe109ea293c53ba837203165af9349fc149d6e27322c9d882d2493cce43c17f8bd347a8a2497e26aa9e50bbe4f8b21b667fea849f99fe72dee99ae24a156ea725276af79ef1bde93895f31249e1b1b14d1b165f3e1)
(br 192
(br 100
(pk 7 21 0x777f4e636b99df225e6acc4b80f669e2293db29cc2c5b9b4caf9e24e74763d2e8581f7c1de9d51b3d31b2b24f2212e0e490e802bb57190fa6e0a8d8b5beaf1134ecd5911c9c868a260b46c0b6b718529c744d89aa2f713103)
(br 60
(pk 8 26 0xe94b35f6749f6517a3bccf130186c2ce236382864df4d923d418bc9f13e2991e07d613e973d5289f6c92477e7f62311edb8cfb988dac0f34dad927d4d23ccea7622f12566836a5bff8ffed420ce7144d8a6d3675566675bbc82b8d39d274327cd9d312506c91deff292ddda25dc66cd9b549f5640625934317e7ac941f11ae3634daf8475b2ec8fd063090849293666a1d8ef0c72f121a988995e49f2780c6be1fd)
(pk 9 24 0x26bf56e073386fff46d718c78a18536e93bf5738d71b82be51b7e8a329ae80c6f078bf4c24fcc62e3bd34c5301f4caf42bd3d02d3e105d90f439b104151ec1de974d7732487ab13f63e94dceddac1856e163d27cf9e2032df0e8346eb21adaf83bf4fde2ff46d27c919586b53240cba149fb128b5db0a9cd30d599af5925a9c067a038a56e5b656fa9fac3d1ab112f92f980cbcf9f0a0c073ac7ac764b7117ccb8d92866b133aa0c9cc1cf2e19a27370a10d6b31a26c106b16fa9c0769af18ef0a6ceebac6a313d4dc0c627e75ec9087f22a64585116ebac16865b1bc2f5990daf7454663213d2cd3dc2033ac9fe995b28320908a403c16be9f37e76a692e0fe3d66a58b74bb313268389ffa3a8feb999d89b21e1feb218eca69e8d79238a5818861429e123)))
(pk 8 29 0x654ed36ecce5117ae836034d049115b3f8b7ee630f6b82d0b0bfe4eb29cf55eefdf2d71ff7a3659eccb8e14319782c1c0b231c849f9be5359f01949bd5782c9996be40e23578f4c69ad5215389f13e44c1f6e3e8ef8320cf742722f1ceb9d61629c467f21e2713d01dc484d7363b1a85f11f16baec5e8ecefc5f6cb85f6b3eb0184734fa427e33be5064259c760b1e50d0bdf86feeceb3f21cecca29e114ece0380fda8f4d01a6dba3f70aef24b326ecee1476424c3f8e4928760b1eb056ef3ea73b5f7492f3203b24c9476e4847bfea62cf7a6c9eae35642987b390ee21ecd6b9b3f23f094bf13b3f8659c51e914bd7486442d069f0fe93974fa3b0c86b605910b3871dd3875e790d6d39966fb273671dfc76730627312936ab1))))))
(br 141
(br 140
(pk 7 25 0xf5064189e26a622df1315ba6e68475c87307bd13e4119a0f2d759343d6e0b5af94c1652f099f87e27f6c411e9f742696c50a256997f6bbbf698945daaba4b4f13356e642caefdaad312837230d5518998c4e8fc23f634b313dc89ff83f4f8d81fe54f89fcc74afe9f0213f34267ec925f69663ecfcfd5669ba6af5fc4941b5d4eed29bac1eca25e1)
(br 145
(pk 8 28 0xd56602308e1d7fb1acd1ab1014873f436197bc6aa44fd58bf2f57b7c449afb21eb8a97e196335ce87b9ef177fb645f1a3562631d79e2d3cf9ac155aa5be9e1a9885b7cc6a90f0d5b6c475920db7c8757bec2f81e9f34444afd31865ae370d66a10b3cbb26c97c510885fadffb33c5eb31e796d39827bc9963434ddaea701cc50adf57afef998d3cd725305f34f8b4432fc9e2d6bafe33578893e2fb518c9e2262afd92e302422335ccb0d9211e052bfa279bccb4ef578c714fdd923dbd60d982783fea2bc886c76c8f129e53e3193c0e5f32a11b84447b5a7d5ef7983b6014f2db646310e441c628201d3f266822c6d527d7f59b296c63b6e6e8341ba790f1)
(br 105
(pk 8 29 0x22e113c2dd69dea75bcd09f34962314db29bbf0bafe03922dfeb7c3962d64d5d264d16e1a374f3a390d1cadc9e3b358c0d63079b5110ccdbb947d0449bf49586435276535b7d6e3726b1f113eeb1103bf4b6ca3a1a7163fb0c956a7afe1d2625912b5cae89cff5949f9a25989cb58964a35b195106f32e6a9528dc975fc99fd11e27588b3df2b2dfbcf218114ac6250cef904fdad21e500807e25b79ec52d74d4d9db36f2426db73652b65e29afb6486435c22f352988b7d4e745d9a634f82557d4a7377da608681a52ff60973fb06dd90f64e112bccd4fb4fb6c9e6b3f)
(br 50
(pk 8 22 0x166a74f84ffcfdb102d4ff0513cfe1875f18aaabf85c67d28ac96981c0d41b1db5d2ccc60ab1f929c1d157407d5112508a197e8529aa5f6d33736364a2b54e8d36dd69947529e1fc8348a0c665b258e84a7eba394f13c337f621892db83f62fb095adb6bb15a877e62e37ca0daae12521a7a28101c598cb5df612c185882c65dbb6c84b4e3165a74076bcd0ee4930341d75b7fa03c245b5258d6235075bd377cc6bb604aa44c3127d7f016cddb5d377cc0ec96d8134efd009bb3f3e607b7eb)
(br 200
(pk 8 24 0x9e8abb79e316ab92595ba618495f302ff4971ca2a193c5c2d8eb13314f7c255b8fd7572ead0246efe5df10e8758b7d7f5d27b1846e30e837f929b24968ad528addf3014dae156bf47e9299affda07396258517acfa3c7ed96bea56f5f37fa369b5aa535fc9fb67e8e573f6d4a4f46dfeb76f94d7f016f5c6cc6fb5c1fb1f925648bdfa7903803f2c93c8d094e69c63b67cd98e6b5b3d6454d4326edb65c55a21b1451d724b0c41cbf46d0ab7558b2f3c96fd28b18c7bed312c0afff618b18c5fab7accf562a72fc376a8e8120da6abdc5f331fc8fd6b1431bf6eeac95ef087f2e6b571837853cadd7f6b)
(pk 9 32 0x69a7be63109ff96b1d35c9b4d88ef6f8cdb66790ebfb253566796aabc9a9f17cfb065694da6b7abcadf9070993f146244f90f04d35156f5a527ad3b76cffb318b4fe462524b95b1b2bc1d976413832fd5e41433e4f7882a7d2af01f5f133106e74939118879b34e3d5a64fcdad25d3c05e9905958c08a7c41260b5ac27694562d33bfdf13dea8d92e85bb09fb20bfc84d8b24630c972e6ca41b1a17889e225388b102c9dd0d5346a0d4e337bd92d55fc744c6244db8d92ee2d305e4e8a636ffdb90446817e819845a8d0796c9bf6c14c9af75885f141a4604b7c31ba651adcdaa8dbe7b6043076a5e4b9457432d759bec446812ab451ffe835da74038d6300fd7c2188d03b0498d46ab6236d89bf5740f4e0330b9a17fca1d838ef2099e3f1d016993ecfc1882ebb715e0e1af9373620b9758a7d2f427665bc3af9624422663ed8ed8ad5df3d1b1561cb65fa9c443c57efbe40e43b249eacfb6c9f2dade1d4113f6706e40fff4f360860a446b29da3279f6e73d6ab4dc4bdf454d0a8e0df2330bf125))))))
(br 153
(br 140
(pk 7 28 0xed4fbbf3aca20307a4e9bb3e6a9f60ade3cfced60932ffaf87987b905fdad22d3e342693c6c1a1eb9250fc08a50d0f1de025229f7bb98061a44ca5bf047ed703e9c9e2272026b6613dce49320b5bc446fdd6679a8083cca06d7129787eb764afe5bb5f08b7c506a785c220535beab2887f94e1b76ba9ffc3964a6bdeaf3ca3623bd83)
(br 145
(pk 9 27 0x127cd5af8376d326b2dadc0b350975c1b7bc74c64f18439b3672ccd7caba6519265a8d16cea6f094cbae736f02d839f1cbfcef26aef9e03bd454dd558b804b96532b555b07dd888fba30bdeb7bdcd5be3a5fb3e378ef43af00ddabcf557fc049f62d36f85c4a72abe2030de9b9e33109252dcc5181d81b823260b59f3b7094efba35f73a77aeb1be056f721cb59d983a31cff86aea02aa93d82f731b7c2eb7f118fece2d1ec8d7843c01ff59b6c4a3a076192da3c0e378ef69b04cb755e86e1a705c4d07020f01c0cf7bf8478402df4dacade80aa90baad4fc514d6dbc918d0ce427d88e81c3d665529d92aaac92ffa6df18e5618ce58c78c76c8f01d881432b9b937de8d1ae3c9a057b93ce4a7b309383dde39310375d6116a0d6512bdcf545e81d85cdecc9cb7c44ea19078bb331e0c815d633da9bdcf8584bb22480adf32c93c38f73256678de4dc11de193e8baf7997054bd3f542439727b0e6b0c8ef0b6be9d860cca68dfdd357653b06cba9e1dfeedcc44684a5b070de22052e3e175845afccca0d7299ff0c58cdedd3e8c61ebfa6d4ddc2c912adc6307032f)
(br 139
(br 155
(pk 7 17 0x1176d0c693c74448dd62dd99767e8347907a308df42ec422869f094233f5dec894c4fdb2b779e45f27cfa071debbca0fcdf4f9bbff4c3f55eb51add0308c948fe1765355d96774ffd9712e6d7ae70514867ebb6f812192ed8bac9e310d86b869f18c89a9b24f93dc89f5cc8a4fd30f)
(br 50
(pk 7 29 0x6fbe7ac34fd2596eb966d553067d72514dd6f099bd7612e8cf9f75ba3c25c118e50af26e6e883621aa2c1812864f925a69bb3e5dc15bca2b76faecbc5d6aeb12b1ab794432b70f01ed7e61a928c63cfc29d91c8eaec090744d887fb69b5aa12f9e5b36c124969ade099285d5e636aa1a693e7c899e47f5793ebb11a6e869ab7d6b4c6ed95bb7c0cb5f9b5966bb7f)
(pk 9 33 0xc47e0d1f99e830c9792a1b5d5645aab4d7f094837c92bdcd4b98bd1e375d83dc57425f3d56c47da08b8c41217875664eaa1783d8c8b7f23e19f28ba65da2bfdc4f2aa99e86bfb4c0922e56f288831d7217805c8def768ddaca3bd76c15bc2e0f1fbe62dcfc4f24abfb4fac2a8898ef87f6e0757f110241aad76177055fdbe67e9b95ba787c8bc67a7d5d6a29a845915c492b789e05f304a04bbbc0bcf5bc7e755d9acb6e25cd8945be9f0bc72190bfad3688d741ecf945ae5fb7313fbd37bb24ac3be643bfc73349e4d2667e3c7fb6041fcb96abec458b647e8d928c789b7719e555025be5d389f8f562aab7c725e795284bbd5bc0e35db8abfbfc3b5a6db181762b8cf2aa80be47ead11710257f6ff587f6e1d4f00eaa80b89d3188adf4c03a0cdeec8e90fcf3abe47ee2b736de4956f6098d35fea5555a6bf90eb5bed67f)))
(pk 8 32 0x13988e99d55514beca23524b0eb7653a2600c73bfd2d57dbcf5fc5f0e910bad89d9d9a092efd6effc910c8b841cce996a8b2aa85d7f3f8267de4b7d32c3e9acc1ed943845a71b2abaf8ceaf4dc4d3629353b43748bedf6cb2ed8671d2753f4c59125af9d5ef57a284c0b2d6811ff72f957a7c6a03b901adc34941fc9b8d67623965559454edb36eb48c670653d1566261a4346d56fb6bc41bae630699d157f1189adc67e2db3f18895d2f7bcf0386efb57ab5a6df55a18d4e868de39f919f6c869a176fb4d562f015766b66c96b9f33f19cc7fd6e6dc511b898dac8669878e8bd5a33898ebcf2503abc0435063f0cf9245c4c6d7eb))))
(br 159
(br 140
(pk 8 29 0x2d2f1537a99e90bcf8c95a551e876330117fdea096f2f1699391724eca3382ad87245e8d169046ef21c11c809bd8f018a3382dbc5ea72de5a60cd0fc4396def058a9b0dfc078285c3fdf113f83f89a322d19b9291777a2949c0642958cf6f6120d5d0bf04523f013edbb1429342a8fb0c32df0ab914a9c064780c49f6153b9af10e0b9a60adb106a11e3c13f2fe3f2f014f83ebde9a3a4e6d545e8b2410bb9599a908fc5eb79de996fc2034fc0c6c67351cd9aada31792b5b96c961afa68af7578ccfd44c446aac5e3bf241616ef768c778bc6ec7041a5431146e66a9c9a5b9f5bfa62c93e62f18ef059fb2dff23c47859bbcb6fff983bc225b0132b8f13e16a7b31482f342f150323e4ec41ba09e56e8564b851b2dfe649)
(br 145
(br 100
(pk 7 20 0x53d5b2d7ba6e7d4785c325b68cbf8d19eccab0b1785b86d42f0337c8c034d32d1a426705e484423033121a137a5e54c901da6de99dae049de4b50cc99cf32d7d2a42c03e48d0af4874c4f55782c96b7c060cc781cbc07022994877d9dd)
(br 60
(pk 6 18 0x37b74bd928bd2d94a341e6a47fcc527483f840f031af1210c4be69b08bc1e416993ef9ba7049ab360ff864a68d0caac0a9dfaba79e1ed923)
(pk 9 26 0x10ec929b5f20abce0ac44205e35b892034dabfbf54e0f1f4af9a3899e043b92fd3f59c69fabf55a9d0a463bc030d6f536989eabfbf55e4d0b2f06e1c3a9a85578fa0dd33f94d83c20a31b1e0888c6a0d237e864ab0e2f070781f1e6488f7a14c1d08efba0d0fe85299055e86226abafdeef08d89769c23c49fb3108852c62078d2314976cceef677105bf50eda6c38825e4fec992d55fc9f4da631d1bdbd7b93457cbc77b542f0313b0b2abfdd4dc127e6de8ef3858774aff39e9b92d03761c82a617010bd0e3c3322e9071aae8dede8ea3c0c69742983ba4698c1ff27f5aea527f5f12c5eb603d38411bb21fcc9327841c5e4fa95d2fd421b3a7f30f0a7fa221a9d83c9f290885f5e43b3ea5382c79057f07b11042a1b8899274685475368898d7f21c630b57dd3f5933b0cfe9621d2900878356cbb4e1d4ed08353e65bb30ecbfa6ea757a188909ae0805e98894cd4376fabcc41d36afe0ce080f6e0d5b06fe83c8f7eb0f754f6621df488422b70c82c681189e7f50ac107919bf)))
(br 155
(pk 8 21 0x8339025968febb7bb46ba392a69b50b09737538357ed90f304f7724b68d4e17da83d6c7260b17d1c8550eba156b342a4b5d897b207394207885ee35b27e0eb16d8fc8c6a2a72bb030e97e8a1761c269f7ef1076e80d3b4783ad1aceea3f7a3f908a4071a9126ea85d7f08819aa46b31a01879a7f302e647e69f08420f875d837f8711889ef3abb4cfe845a7c4d1bc60f59bf42e23a7c9)
(pk 9 29 0xdf9fe0769ab42f14c2f0644d1eaafedb72f9977f48af18acdc5217d98ad72debe62978e65c27c80f1075cadeb378c52f9dd96e7e2fcf911415d49ccd1b70561d6e3f43555c299710d668833b14b8ba5370275aa176d89afeb31a710f1ef0263004bc88beaf198329f3e76d14635f84e3c209101620be73d06af2ea0c9907551ab4ca42ae5a351a0bc6ffadf453a1f2045527c9cd1ee4a60dff466df6d86ffe6175ff0e164d4ec3a011d450b723f35ff50a624606935bb65c29b44515faaf1998ad92c07032698ecd3875c3f59bfa1df783afe9dbc7927d3108c3c7e01bb06bff658208b11d7ef12686a9dc8017e83a17257f165bee9299ca6dc38b71d9b321fc3b6ecfba57f5d9ea0f259873bcc684bc61960993c45ce1d89732d914dc95a2f8985cad229ce622acedbe872da115abf97e35b37bb55ca3dc5320288dc2f9bf4c582df4da633ebe5747e4b03))))
(br 177
(br 145
(pk 8 28 0xc49a4f85b841a8f5281c0b6205a7ca81774d318a6a7efe27c5fd9ca81c96449a3a654b631a936e908c7b6e1473c26e1655122567caf84f8d6a31f08541c2a77a642ae58239d7cb4d7189d4bf1d5ba6d016993e630b44b84449652650313e2a034ec96db1d29895049cf33f11742c608c2ba1b8940ed96b5708d589d3aaf7bdc1b2eb1adc683508d5b3f6318d78818d52c633a8953b354d29add041a3edd7ccce6b8f0f12cba9faf27665672bf5ff46a85b74841b01a1a2a692cd36a4b3efdc1c7da5ffc852abf80f39edf0b4c3c7a763bf3b75328936d75c913969f68961c0c3a5fe6b59d59c73d20f1ee47c4670b0e81c906fdb08c21b8a9f4e50cc4634118efef701883b774cf57b241b2f)
(br 158
(pk 6 28 0x17d1e2153155f222eb6a9f50601b54302574b792339d3e6b43fdbaad696d988bceb26329792b65ae63)
(br 140
(pk 7 22 0x1becfbd4520abcb624b2475ae4105b82ef59f25c7e24b548f4f8c17056e4c5e42e11ac8a844f9f87f56b7ff05ae937fbb4d45e3d4e81706b49080d95345f3ea4e3fb116d3494e10fdae4fe641911881)
(br 164
(pk 6 21 0x1be8529aacfa2fa6e8a9a166a4dad579c58c5e36d9ffc6362c3808ed0b4cbfc5e0d8c293bed3406632239d721)
(pk 9 34 0xf90d503f97ba4e4ba3c260e863f70aec84d56e01e52d9f6445392f9b887fd3013110eed066a72ca036dbed1534844494c605d15a37f84a127646a24a2a6939a1789c3d66cea9f81cd917d094d9c7c9fb88c66a85885fc920abc356722339d0fc98c667711d7cadc4911131de4164b466aafa5389c477bec94c6061f80ecf7415256f5b23a3f26b67e49b93428894caf8847f1d25ab118b1dd937358f4b1fb28deab01bb5b0add5a0ddf6d843d0adb36dadfe2a072a8c05ab35af9059218d09abe58abc67226c9d0fc9aea595f510b6c0622ded2a0cdb724633be444557bdfe04ab47e185174c825b355a56e0da1a4e231aa4d96bde8af7351f9055e0ded8e809898c4a342501d88bd1e3aaf39131c95355fc672263098dd704a1d1a176d96df7f2ff07f12aadaffc84bab5a4b26d6a9f9f605742a8d8b955b7db65326151f89c51b7f3358ebec43b7ef9b6fb4e69b44903e766d8386bd96e6bb71529ca3c7536b7c98354cdb8522e9b38cef931bf8c576025b7db4d35b2ba12ef911b603f7e9b8d64947812857db8b3afe62b7114d1d630b)))))
(br 145
(pk 9 24 0x6a59a70a32a663db29f306fe157286119f75c4df2d0780c3237d9b247d478076b7cd3bc90adfd660d3cffdb21ce4d48870f034a83c0c463ee08490398b053b11b652cbf8f55355444d3851af245fdcb077a3598ecbecf2656194f97f60fccba0e03ca1525671b237af006c7c470b8847fe308940eaa8d57b5c82b314f24e14b0370d6770b2b3cd52ba0707b4c4a2ab74206ddf3dbe02d4c10c8aaac5f06d555e3e83d8c875461552c6a3764b7c2def6b4fb7c7446eadc16c780a9d80cf51544896b9708820e6790ebc1a6a196f89f1b85b25fe425e05896fb2fce705f36484b4ed66bf21cc59c06392ab76f9fec64ecc42ae63c33b9d72ccbf4557dd0c7fcf24fadc5452ea6082c32072f1f46331caf7895beaf17aeb556e790586f20a7f6587db)
(br 140
(pk 7 20 0xd7451790ae9333abc67ca0b40b726ae5626fb28a636cfbd3f3e9055e6a0b26d13f66d5620cd554e422f0f04e3c6b722f5b0167e33b9ff22ad22a172113314b18910999c07f323edc536fadc4aafe101)
(pk 9 30 0x3ec177532b3aaa030c40e359c4961d552fde786ee2a75d8bd5737f904a16a735711c53ec574bfacc0dc9ef12be4f57dabde7aac1b895cda472462ff5ac62d9104a2fbdefb20aecc6c4e8e56929afe17451c92bfc75f3717e92e3f2602e44b6f7a9ca6c38a615e892fb8a1b92ed6276f23fb91cbfe14fb039e15f62faaae3174d9c16ab1dc913e27dc8eb55c2bfb0e31a1da5faba260302128aa0f7d8be8aca2a4e6af0b80d4e5b2766b3a8aa7c4f9fae8fee131affbe10cfcc41ece72f7975a88c456918837da2527daea71d0155b7cc68423605cbc7e4b06bffe99e225254af9bfdc2df07b2b04061a42d931aedb82f3abe5820e296e697ad767d3693eb30788ac506bfb5d0a8da6d72261abb5f207fb68c5ce2ab4f7930df9517d9c2606a71faeb64d9632650b0fb62108c5ccbf5a4fe2fcbec382fc44e617c6ed52fc844e70c949bad82ed630f148bb6ff35c2b382d5efb109100c6725263a0df4c1bb19ae6bbe6f9a814b)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3.result
