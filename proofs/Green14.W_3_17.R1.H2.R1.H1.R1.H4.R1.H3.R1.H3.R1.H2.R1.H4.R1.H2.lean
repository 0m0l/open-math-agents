import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2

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

private def cellTable : Nat := 0x4001a6001b9001008007d1f87de001e67d9f5800769f47ce0003d0001f8000a1f07be001e07b9ed3e2f61f27acfcbd5000ec8001a9e879e001b4799e53d2f21fa78e00157000573c2f01e277e00165000d1800181dc76ceebb5000bc3b2ec40018a0008b000d33aaea1d674cebba4779d180036c002e4e7b9d000b88004cc0039a001fb0000280004c00458e3b8c721c5800859c470e0021300106382e01c26fe0000b0000037ade40002cddb746f9b9392dc4003bcdbb6c729b58006f1b46cce5b64731b139ad8400282000b06b9ad800301ac6ae000c7000a2352d41aa69cd7b4c741a58005ac00310d1b45000468001ec000d0cfb3c6819d8006299c66cd0b350009b80011400084cbb2d0010180009c00452002206499180081c00080c7b1c6418d326c619462e001ee629898006e98861ccab0d000e430ac219860e000c26098180058c00306001aa5f97d2febe1805ecccaf5000ba800361785de001c300033800194003d6000385c9712e6b81745bcbaadd000d72dab64002d8b5ad45d96980056c0030cb3acd000a38003ac000e2001ed0010a8008216057e00021000038000095c56e0020e569598000695855caeaac579558007f400408a9aa4551512c2a816253cb1a9c5914d2caa616852cbca94691498005bc00286000f7000db28aa214650ca3a85000668005e9404fca0a7d0005f8002593c4ee000d5000642729c13a4dc9ea6d000a480048c00092000510001880008c0004897a5c4c12d262961324ac99a55000702529413449e0019d0006524a9212648e001930008b8000d4003948fa3d0002e23a8e12046e00088469192428c4001e6000f4459158006391444c8ba244891126a884001c6001524390d8002cc001d2000fe429092168410c41e000a70006e20a824003420011e409018004c4000aa001e300016800770fc3ec7e9f43f8f98006b0f83dc7f9ec400f52067a1063ce0014b000731e2784002b8779dd0003e8003e8ec3ae001a43a8e9800534003a60004e398e58006f8e438e000f0388e11ce700e837c769bc3c8dd21e6e14836e00095000771b26c40011c6b9ad000ac1aa6a4000fe001b2348d18004840003e002250010c19a6640041600010328c9196640ce31e001f8318c58000ec0005c619850000e182600c42fe0005a2f8bd19e5e4003285d974340b9800294001305b96c2e0b51a65a400122000782c8b1800270b02be000d1000b315a560ae2ae00085000398007cc003e05394d0001b14a524003d05194500041142500a827c5493d0005e8005f89c26c4e9342a8991664c4002be00197000e28004b89424e0011824891800754000b04791c2408d12a4609622e000930007c112444002c20017c2188510e4208a20e001690003b8004f0801fe000a21f87d1023e40030a000a01e8798002d8781dc3d8ec2087512e3a4000ae000321c871800128701be001e5000e80da3606e1ae0019a1a8698002e86819e0009b0005a0ca3206618e001990008980014c003ee00019001118008705c16e0021a168598008985815c2e8ad001080aa2a05e14e001ff0000a8000385013e0000d0000409a2604e12e0002a128490a22405211c2f88c180458004904410c30885000558006a4002141f87c1003d0821e0620ee0014f000bb0721c40033e0013a0d835800430340ce00075000e3062184000d81785d000c605a160320ac1b8540e8298002e4003ae001ce098258006c02408e000ac0882104e1040010e001c00781d80017c0009a00046068198001881805c0d82c0701580027c001020006e048110260801403c0f81d000548004f80c02e0019100067012044003000380c0280501a0202800c3980436801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20600500000000000000000000000000000000, 0x58040a88000008000000000000000000000000) ∧
    ClosedState 279 (0x21400500000000000000000000000000000000, 0x58240a00000000000000000000000000000000) ∧
    ClosedState 279 (0x220400500000000000000000000000000000000, 0x59240a00000000000000000000000000000000) :=
⟨(br 139
(br 125
(br 116
(br 82
(pk 5 21 0x27fad97a3122ae52ae38bd05959a6d534fadb43ad4596175)
(br 71
(pk 4 7 0x82577da1ce6ebbda2bf5)
(pk 9 30 0x20883d614426a6ddd128119123ba26947c9fbda1559ad8da57467988b647db2d55dee1bca2dcf44dad972430dbbab348a0bec35a1c8247799673667855d9f2b997cf750d9ef590feeb54615c8395962968894bddcf5abad58c282911fa221b3d7ba5adbc19f5f959aab77482feea96aaf2374ef7017f48fdf0dab3e3695edcf39edeef8482df59bc86e704b145939b6c825771559ee577d7b550cf44728fdaaf7745b70ea7d4cbf37724123b2371bfa1340755dd294625b3699f7225156fdf67be908703b65b09a317f5a7da5fdec6ab3c2dc4feb55b77dbb5d5c0d1bff36d7b1b9fc8ed84c5b822257bafc16f6ffeabbaea66ae28bb78dbcd6ad988d14ff534c9c62c94abdbfab961233f5aa347faa266dcbafc4045b81c03326ae133cc29925b6c7f6b5b0a659ba53fcdec25743b2e57e3b725e854ebd7a28cde2ab0fe950a96e66a94fe88a0b6db36e51f33d85eaeb55d448ee08c68bdca8545fdeddc593d7db280b8cb95ed4aeb97b973f028dec04bdc69d72960ae133c473277f891abda2abb890fc873b3d31411c47ed2a08135a87e873689409fecf2accc8a588cab27e3d06ac28667a44db72f708e1f6d66539f4f)))
(br 113
(br 102
(pk 7 19 0x167a0282ff55aa25797c4bdf207fb00f591c225a575a756ae28f86d0405661e5efa22962f515e722507b7f25c8e79598958bd65784ad56fbec05f48366a3affceb8d04bbfb6410f0d8ec58a312b151129744da313ac96096a862a677cb27585b9e6b)
(pk 9 31 0x6b4df5912096d0287a2e2dc2895bb714dda052d06fbae7295a91a35a376dcf29c819660183872d9d51a5b46dab516d4a413d393f63dbd6ed2cf64f70f35424ea29a557472b26b7d96c5eb294a65b2085c2346f584d0790447ed70c62e253569dab504bef481ecbce53fe75b4efe298a4a66b453fcdb7fab4ae154e96faeacf743b4dbfb9d56a88c5c5a4ece24e75dec216b550754ffdb6c2657ef8eb696dff8edc4db8d26d6ca42c554a8b2773d5ed3aeafb0591a8c0589fec8e797b9a5153ec35a4b67da064665efa5d8bc47fd34879962e33f540d1f7566e97107be658b89d3677cd0dc7f1ee7262e0f9acad0b9fd1384ff6776cfb4ad9d11c7fcbeb3ac4ef5e505843eb77c16678b51760a548e371dbeeaccaf61c5557a75563b609ddc416ea873d46a287b1aa7119a50f5207abc8df6eabd8b29d05a54cd42405a38f6ac3635db2d277229dfee9199a8ae1e02f7ebc0fcbce7b8d64110fed171391cb6ad3b8b476090b634a72922af6a539))
(br 110
(br 102
(pk 7 21 0x55a0e102bf3988aebbdbdcc25a1e438ec12f72916c6735aa2d0a7eeb3753a88bdd938310483eb1b0b4ad7d7c93357e81c36eb94a5c7631049bc341b12cffeb1d8258a891bdd7ed0b5c6759ad3e7366a57bac5abdb928c82489616c9c9cd278342c3b3bf7fd4adfec759ff843dff23b43beded6282c3609d22abdce6bda1c1aefbeda48b8235764976a9fb48b72283d07cf)
(pk 9 32 0x1accdbdd59126c49d7f99a3604170a8f35e6cf7c03ed1d92a551d3fe3245d7b1babce69756e9b77c3a1523f592acd440cb7efc053f7f882a502013702b35dfeb39d9ae102baf49d61a34d5b8c754169fb4855707e37821e2d45c760d3550479f70f0c61cffbf04a34de977539b486ae6aa2fb06b4a3e4159ae5a65896f0b52fac6161366b5c7681c52b7ffb55d4453208a352eea09fe8e8e125d05fd3996da6997355ca35d496295d73a40ecf334890b417094ad31b349e41a99609ba3b4e86f9c2c54aeb049bd668d33dcfed1fe63064eabab710e6c1b95ca14a81efdc6adc3a3b75dd57b697707eae4ab2c6b08761e7f233ffcd51d03516dfc8a8cf41fb91b362b94b30b55729f37cc9ff660ac38b97775691daf6363fc22bdae412f6a6536678750eaddaae24fe4c3513ab548aff5747f4c7b8d5cb61efbae8d3285b819ba650b99b7e6a817514a01836f2d97b7932edf103973f598517f95ac5fe95e4b6d24300a2ab8cd74c22abb4fda1c2a78617969e7399bc4ec141a558a49acfe74eee8cbac3c8fc142883708aeb4cebb356e1fc0e5ab793bf6832da6f295c13cf))
(br 102
(pk 7 31 0x231f99a82ccf37baa5df6eb9cd8af6b8c4b164abeb03f9e3917c243f5366cd0310fb54142ac26bead60d40f1b059bc722595e597b40f09025df8c8dfcf1b707d5a6c4b379a5ef95e7201b37b48fad041f66b11ae0ac20d41733d7b6967f5f719d62a5ff351d94ba9b65afb77cef92c0fad2fd575e57ecb14259f059bd823155)
(br 90
(pk 8 21 0x15fea0dfe55343fbec8ceb873fa46bdb78b2b52fd4a1aafaf6b09c6aa9b0ef5d9820eab4a1deb39ab782e07aa9aaad4ffb9d766b53ad5eb7608471ab7f5582d9fcaa52bb9b6312cfac1ab05c45911bb874caaa1dca9d73fdf36c6af1aac1a2737bed82b7c2a87410e954cf5ca2994e2ca95079aa6282b911a2882160799376ccb379a2a9f766313b996b5a8070e9d7ee22fefc4b30b354fa360a9f22f5a71a545956b38ed52fe0acd500ead33d04fcca411e644411b56ea42af2ea855ee0ad297e1e5fa941aaf61d09)
(pk 8 33 0x799fc1ea01c09984fc2baed7b40fca2eb33c1b81cc9ab34da0987a26130a3db1857282f681308363aee522d57177cc28a8220fb4ef859859ef774735115980b77ce6fb4b9499e83b71297bad3fc24842785cf398b73741682e8b6c07b550496621d02aca1f369f790caf384c28c36ae0eb899a0b0177d0594244dbca7f149b4895c91ff6d0fbeb3fa7e259f504045743a9122a3eb91a734eeff5c34f99eb9d50fdbdd10ff2832e1358a6d2bacc4a149b107887ff6f69ed67972fe9122c9b4e3aae8a45b6f7c2ada88e20a66a88855ee1e134e6b30e8fefd72b55782d8403df55835f6ea8739af66f077acfec88a5bda7703e072099ffe66be80eedf0a1f6c79ad1889d3e2caaab7))))))
(br 113
(br 120
(br 161
(pk 7 17 0x12f07ce18a3a2c7241abad89c456784e592cca79f2f33c12e7b923eb4d49a7a5309d9ce9a6767546298d1f4f3964e81636ef19d5da6c98e783d241f2425d516d147c9df746d2e67b92091d8b246ad06df51a9d73dfe11012fb2a055e91b2e5f16408f3d2a58b6412d57f91a09d4ea8e0d86907512311a37dd34eecef69919f3a4ef69cb725ffd1)
(pk 9 27 0x41858f9d2416d809ea54cb1afb0e65e19eb56f9f20915d29068f211672766a663119d23c50e71bb7456613ad88b2c8aecf0cf06e22cb35b27bde953499a91dd748b1e345396d060266a698741db80287dba315cfa711f4c0df697bae909aba359cb6d22b7573c8b28b1f7ddd11cfe7711642af71dbec8c36021b15995d8ae2ce0dadb4a48ea81d67db834bc1d698e5663d45aafae2b756be79baf723710d95bd7013ae3b1a46caf741dd91293ef3d9c8c04cf2dccc0894ab4c4010dbd6da5e2c89ca76538b6c6267c1e69070e4687d57469e59eec5b5999c6e975d99ead0cefa0d5a5337447dd500ed877db718d1899eae3ebbaf2870b0e78357a5c52cb14cdaa0d50e39672edf4ae5b6da29766c472157382266a27438c4360eb2924d12da22259dcf5a2f22cc53286a3631833bb2a45392d23b4bc8efb3627d13b294e878d21d1a8c5dc1b289c8cb639106458d8bbd74a85548577d4cca523cf3ba48c6b9efe86c62ab2358e723395d5d94e43be872166064eadd6c0fd443d9ba2bb0596c1d67b6cf2ab20b88c47b1a06367d48e5be78b7f6545665b979b7ee7be9ff))
(br 108
(br 91
(br 66
(pk 9 28 0x2ff582e7764e9a095bec107d6acb3ae39e4d5382c8ac9d9eea514d66a1e757a11e9b2f19a8778eebd73adec0b6d94e2594d667ac73630e2382ccd5ef69c477abac5fc1107c767a7b507514bca54894eb4ecb07a1ffceaf2dd157d771174760973b2a0c273aeac2c27ea775f76a757d915f4b52382f04eb7daf8eebac1f0caf23cbc21ed968aa590ba169ad6a3b0f20cab2d2fb1d9a9ddbdcb857491473884b11e460da6ef60620d9352eef79058cd7ec97f3e45755e7bb3505bace8f7cb8d7f84783b4e445b61454c29f58f616853581f554b6ab9deed94baa2cb35fc092fc8957f63b237be2c9e9d63d9d61c1ec2d2f3aded544eb6ded3ba441f0599abdfaca5439eaf6830aed4596e9ce9c7b5a72d3b6c2ee25354e5787bffb33704e863b8ee86d8a343703cbe86776082f3f87483092b79b155d63d8c183e71640941b2bd20dd60f6584d03ffc43eba46d38c743fb3be41d6e7703c2569cafe538967acfe5573d7e9)
(br 57
(pk 9 24 0x6da18ab96c748b9ca734b94917d99aab8576b70ae95bbe4ddfe0a2f0f5991c5a860a2f970f69d32d5bdc8b237be73de9cffb34f5c169b8114ea51b40f5534ce875363924bed5c573af2ef20a2fbd8488e22d76fc84c091ec91b320ced3acb5ec470f966a700da74393a55d26dbdc967563a75e5ba4e8a7c5fd66adc756e95d0b46e95dc70aedbe1d4dea8bc2e22acfbc0ba5f45e29de4472b088a505c2d024b8efae73f4bec6eb4aacd177df69de739e5939e3db646b0ee1c7736f5897cb0f3ad0ed3fe0db06450297b4b9faaf607d556aa22daade0d1aad62b954e4768730391752c6d6a5f1241e907213512377f25dd44a0956edfc26b4ce9d48dd266bce73b7f18185c8d02552c8176922dd6d30260f70cade45bf84d9b430d429623d7bdd2f5686c77eb20f6e8d05e093a8e8e1fdf3c2729f64ebef8f2e7879a22e8eb9dca4bb6e9d0e8b408dd22a94078ea5c5d6546aa366db53)
(pk 8 23 0xebea2bab7d8ea8b2daa57369ba1a8962bda704a38575972e56fb63627b4aee925c6ed7f59996a675244537c95deae9fe4094714fa83510325ab7276a26f98fb7dd3ae373ba5366ad2b309a1d762db717597f34a755bbaad387566d36d9b47b0748b75d516511e74e46d69545c5edff2b70aecbaa25359b6ddd0889422d54ca4b4b875ce57ce8b44bf5d9bbe73cb2775e8eb97ab26c53a750dcd4595589cad72bf8091dd5cf8e25f9f2f0dd2e2c916ef8b40556121652feab011689ddf75759eab876a2a99940d3fb8b5df638aea663ab5cc757f5287cb2baf5b3511e1fec4fe20d5d3a125315fbad30e8124a2ba76b715cfa26bfc0b94e0f129bad37748e7d4565a515bbc161179)))
(br 110
(pk 5 16 0xd366ce8760cd3e7aeccdb32299b7b079dd3b17bea288ae562f7d46cebda740eff)
(br 95
(pk 8 26 0x4a6827a844635d69a1b6dcae0f0ef74ebc4777358198e3d967764724517abbddd4da3457b3650d886ee9c805b43a138b2eb94ec573d06ee5995e2b25daccb71dfda57f14a3d852dedcb4483684f57b8955b8b70ebda56fc4b31ed966dc721b71bb5f9a88121ecf6e592c1149fbaf21c90f36dbbdd1ae3fe169667cadfeb629621cbadedca6398e1eca04ca8e638498e89096ee010e72f52ed8fd703d9749670e652717679c76956e1d77f3c972c86ee38f6d3452ddd225df6a86caf66021d529ac25f6ef6f5903878250675b68f2c0c6dff3dcdb5125ddf419ebfc361d3683c0807ae36e929a395755)
(br 71
(pk 8 28 0x3be476912134a21602550e803b74eb2d4d6d7758cd4ff3a54743b4b4daa4e875aa574cbbd93a83cd149e4f977959381636776ccfb913ba1cdec3437694bf4e7743d8cd74cebfb2c5b23751d2ee73be594bceec18a6b4c0cae56848a4bb09e799a59bbaa4d8baef64ea5ad2297903815d959a6554886caef3d42b812d8abd941edaffd5f6b4e25538575a68d774a5a457a68dbc6e6bbccd2515b2c25795a7134468976e4587256145ed4e86cc9ab308809aae7c8dc2c1a0596ba9fcbbeadd9a75d531fdc795288977de4bdec03221c8d98e4a59c39cf2cb48b31b1be59bca942bc0ecdca1d636f2566b)
(pk 9 27 0x6683be2addbaec561b36eae7bd342702793ae289a7a71c4258dc1907b71b175d546b9a46e0108f585b9818d7870af4d7902e7bf6162438338e51385173becb275bae3d91bdf3ef9fd440e9b1b1eb2bb57ab9e52a1c1f6629568d21eed4e8513c9d581ad3dec8333754b39b71ff39a8eb8fbaf28965573b1476fbeebae52775d6258ed950ef457606e297840fa63706efb9fd576005ec69573a83114ada62591b7677788aec0d9bb71dd2b9fe428a5e6d777d0ed573d77d6cc13d6b8aec561b59e58a6b6e5756e9b15f564c1ef26a809aa726c9a0da9476a89fca22fb3b9ba14b62477de38d8acfa9d64e59c395be921fbe5983f89df2c977cf359dd3aa3b7f048ec832d6964ca507baddf65dec7a66f504874a4565f41accd2bc8e1bd41ace5eef8f5df755ec895343454bfb23748566bff91)))))
(br 102
(pk 9 27 0x8d7a69db9f456144ea6ddec188e1c7a367b7ac75c7b0646a93621b33c2a3d46e7578d7464cdeb29bbfd44a0466807aded12c3658b046ba3243cb5bb171eb6a3d3aeddd7cf00878e39a252cfec7675e96d9486ec8e953624958dbf5fb8befe4cd33f54db8d29ff85b82c1a85b2b3e57c8e973b4831c9e4ae3bef857cf16c9641f524788cb7a837177d2e121e96518f2363d8d244eff546aac6b86dcfb307a1e0bdc941856cfaca77b1df43be91bfdf62d5abae47628eca702cac2d2a3df52536d8eb532977fa99aec8bee4a1c759e949f21609125d667b8abcb61e0b8e4c0c121575bdaf9ef843294543a2e093e5afe7585519d7aa3d53b937b3acae8e4ffda9df0d3d3ded3a64d7fada1cecf6edbae3dfb1fef63443ff8163a08c702157351696275a9e7f489aba394bc8e3b7b8b4b163d7bedd51910764536a896af40ef6962fbb362804c7eb2394c02af2fcbaf697a1dd6aced064deb0f3647b5a7756382f6291df63b3b582af2c40519ef8b14623e79d6562315bbe7699e3975465cf521195bbe1277cb26b)
(br 90
(br 162
(pk 8 28 0xaa3b2b15505ee971b8d8516082bad4d6948691578b5a52f7b2f6f2ee995cfb56da6cebff24414cf14b738743d9e7be337adaa37cb63bf682890d367929c1236d54b6155cdb0a29d0d82e9105f10295cab410ea6ceb796da0777582e7b8a297b46558c5361d32e54ca822a8f64637dcf0d895551138ecd0dffd361b15cdf02ecb410dfbd8f3667f5951f59ac63852d04d6e2d27f2871d8df0570cb63c95a74ff15d34f48cafb71038edea549deb7b56ae2599acf2ffad)
(pk 9 29 0x154102f8e3b3afbe8c824a73bf5ed179d6cf46552354a74bdc3bba373b89df6d20977d5e2b7fb1c090adb2b81b53d75bfce56bae52dbabc4e550d9daff2d85456efb6412e28266f5bd3beea275ec560b5591cb623c72a94e099a8e7138dcae05f1d56ff7aa8b055e2b6da1e5e3e9e5fead534b62b23abce79b0ea748d536ad8e56b8c95bb2eb3b46b71e78477b57b9eb129482ee82f3bfc125efa90ef435f9e768e4f3bff64bd9d817a4e7c74bbecbdac4cd4abeb8aaaef694a7570fbe75c8c5666a3b5794ae7e94ee358bdbfffbd6e32a69814accd44aeb7f4895980a56b6534f49c1b911f76c820dab8820d9063413aa0acaf1a413cb56741f72a37d641ee9361b5284bef84b2bedc7592ca556e270595cdba096ddf4eb3c574d8edb74eb4aed26c48c6854e91af276bbe20ea8516dcb7ed1052f545aa2b1066d0ffe0f4ae1c8efb33ded774ae792546e31208376659ffbdbd6978b2aae2294ab05a5c0dcb0d893454ae8b966f247725f63e8fb9a6e1f50d67abd6e194e2d359d631c17ac6b1b3acacf435f146a5e16de9194ab38745e5))
(pk 9 29 0x1522e1b6d37952f12b4ca45ed1cac2b0906cb7254d64d989c9775220b660e94d558d1074d2ab8603ce46f10ebd68774435fba5e20decf769ba289296946556a8b72393706315694c9b0ead82fdaab19bb6b54a9ba64d04455a69b7ee718338f748229b8e959a5e2adecefe94dbe49b6da20a306caa6d94c37eeab34ecc8cd247df0dbb68ebd95e827bbdeb29a72409d80dc8a6f3435a24043a3c72880ad94d5a56717b566cb5ed5a021894b20c6d4d7ba90f0c415d6af7d82ddd6dc3afe90424fb635331ac6de2ad0c5daab299be2d7ac7b7ac4df3dd15f335f52aeb5cafeb3eb3a38e2b3ab122d1f65ceaa4af95b46ddb06b744afd6cd4ff7532a318ab5e9d7dd31c6beb936773353d1af9239e22d4adb2f11a47cfe706dcd158c55a534ef5b1c5a52dbb9cae97825df7248a45bbb06296527037d6f60d6317129a281d347bfb6569d1639891b816379775cd6d348accb7d622a931d4d3352b14caa377dafeb4cda912b94a74cf712dab76e4a9b7d7c908e43f729ffc453bb9ae2228a237762d28ad1736b92d32454effbd80bdd1afef775ca59ab92e2ffb50f79)))))
(br 105
(br 124
(br 116
(pk 7 32 0x7bf599e40c1395bf82e2eb3467b8dc4ae47ea773aefd562b6094bbe4113de8d22b8471e5733aebc0be899ff65b6872fdd6e3951d836ed92acf1290c95135df2473532b33790e56b54f19e7e24f0cb5eb1da6b299c73e71e13ac36be75d7874086dcbce43cbd7b)
(br 112
(pk 8 31 0xda43817c6047dc56c20a29766bf0af34deeafb1d8f7eb77c7669951cb0407f7d0c3f5237719bdd5f69fcee272ac4ff9ae22966f14c72e26f7187f672abf38e915bda77ca334094b8d6a6f7dba9cda58a2757b04be413b86a078057d56736d9c67e77ecc56f6bedd4dec5609dc4eca121e471cd59af8783456bb7b5c6c1628ddf6ea2737afcefb26dd6614b6d158356711cbfbb4a85bbecb2180d7a222960d1db0aadcd41b5fd29ae43d239a58aad69c67c0ebb52f730ed8dd737b4de677d855d44e774919c146b8ec561d5fbbe36817155ba2f69cda5b2c3c30fe5e2fc2a48f7d9a1e610896a5667247a220a9439cd827737ba89ef6308afbed259)
(br 176
(pk 4 11 0x65b7405062b290ebbedb95b7b0fe87)
(br 166
(pk 9 36 0x57529724f227fdb738b71bd05aa15fb70a5b3f0dd9f8487913ab6db5a961074d288a6ae03c2f44617553bd9d380bd0da99208fd9ecc61416948eea6f445dd6dc6f9dd2fb90db9169b3d699abdb49bd8b76053b82f29569e9bd7e5a57b3443f8132b79c4ec533d77ed30ff40bfd5967971962d2bf669a79cbf5385c43db8be1ece339be7397ef64cf6201f701f85a2757333c74b33afba44ee0b6ab49b75f03eac4fe894445636e690403761bb3cad7afe8481482369fb6cae4a074dae29a3af6a6422dfc09b7cb203ac46bbb1293983bcebb05e5d8483a5b96c5f888cf9a4133495fd33f04054c896cc5685ac94482d221decaead4f2ac0e94e9a5b5448912b6ddd07c82b945ac09c39114d67ad2df29e58051c944e1fb5fd0fe70ed4cf6905ebdbbfd633532252082dddb32bc866f09acb04852b9e420e15319d944f3b629b9c09894cff68b667052719fad822ccdcde9e07e14cf12e16a93db64a2e896cac298ce7699eaff849e6dd22083da59a47775d5b6dbbda5704dc81ffdca30aa2a727f695aa64e641051d3739e4ed774ae4f12b289b46dc4d338c2502275a99e7ee2575c8dc67eb2f8561786dcfd9c24888eb483bb6e896c824f9f)
(br 182
(pk 6 30 0x1ba0b6597e8e2e834ab5f026b562b26d960abdcd50c7a592bccb7b7b617b40a04a41d7b7dc761645fab016c9d63a3b2cdafec51ef1b0c39b2e66af38259c67d21cb09ee5)
(br 102
(pk 5 15 0x1aa076eb97447eeb4bd117b4afcd1d94bedd4dec1)
(br 162
(pk 8 22 0x3af6c430d20b64a4afbf4bc12873dcdcdcb5fbe52b3774f7ab354555e978a6e6b52afac08abe1b893cb6e2b6daf8effba1c72dfcf973abd2133c94d9a7e3be8653abce1c39935945ed535b6ad3cb2dd6b3910a66fc616d246e5f6596bdf0ae936e66b2ce453b6835ed7193de88610f4d7ca6d6b494cb676759c92b86c92377391c34be6d27949eef437394bc67731cd6c67e319f4b8e5166d33be8253672d9a6530d158223b4e3ef81373517436cbd2473995e2b7b)
(pk 8 38 0x1bbd6d17f59bcc0c2a65aa471d99416fc574d0583439247431b83a0532cb0767d8bd648e133deb5fc9235132df93afbe2dc56f5fb487410a6fbdbeef9f229fa981b09e59675e517efc8578ac11d9f93fb2dfc759f9ba37209bf8ce32ff38ebeb7b2b94815e68110fd40b851aecb4c86b9c3a1365fdafcadf2afdc1fceb6d5f27a18de3b9fa92ad0fdf3343475ab40fb4ef9d9d6178c5e3e70ad4d69aa20d77c160b7b3146e8760e506ed46cded4138d5de9d68773ab5c6c55997cc9aefa9a577321d5ba43765fd56532a8bbabdbdaab4fb49054c36f4deb27b9c5977deddb06ef443ad2343a775ad9848ad40e6deb1ae5685e57291b8ba368167f62995627314b27b4b6443bdbbe09612af9ebc439ba7d66bf27962aa257291f9ce5ece5b))))))))
(br 120
(br 166
(pk 9 25 0x1224141d3a893c6f910db89aa99b53639a744f25759a474a1fcb55049fdd54e30320a22b3b93ab2691c547357248f5ee972269aa04ced59bbaf7313556616104b26d08892e1d690e1356c257dc12ea1d38b3dbd769b2083b6620a6cb717e1d7257db693a9d4b240ccb66e7291df67c604fb967b605c030f961dda85b9055ab57be92d4ee9d392e97b9a6d3b4db618a7f56986073dead6669e701795cfd4c2048cea5a94b3fabd8a7727f20b4dbc4a0b5378c6d59849ed206d29120cdd4471a8acd8aee876f7252478ded38f295165889c359a396b1513b38a0903d9dd9f91ab8b7f38881989d3e4c511255173a1cf634e24e516dbdcf20906c0817ca2491af0da2272a2d5712206039a8b5874c3c5bf96da55f1032a31a9c3416d97c1356711a6be37710952572316786fde38a4a4504cb36757b8ed8ae498428d446cb210cfdaa276d97dce09ad194b2a8a78d2a22ad17f495b5134441e29fcadea476d8ed91278b7bbbf352cc53f7b5c491c9fdc35ec92ab389af7749bef2a24a77e16a9a63659cc99af6a08731f8ebc8a8e9ab8416ad458a574cf10976e2a3b771ad67)
(br 103
(pk 8 22 0x13d32b54cc48dc8a99e870ecf4367755924a4de7e234a8ed6ab9d23dfb1385f1d89c2c27bf29e2698d256bcb9326aa23fb30f5495df60d5aaac5957a5492c12fb4b98cf0f9bf267a705ecb465261e713dc5eaac3f23b31e938ef1a05755e45fb5166f61f8edbf0a21bc3b8bda2ba5edd3e94de98f4b38d673288ed695ab8d22b93f34abd664a2916ab39299da4f91395d329173ae536bb64d30e992b561dbda991295d16b1b92892522d36aa5556289cc8c914a9cdf6de27575568d6f33bd3cf3c87db)
(pk 9 28 0x7e46e28dd965391afce23f016d976318d2acb3c039aad872fd331fb04a71ba9329eb4ca764c057efbab151e494ea4f28738fecbe100ec13f1934dd6a71858ce1a256a3d57271f443fbb7b976a8855d5cca8bfc9dddb3ed93752c87eb6244cb73247ed9c24a46a27e7dc64ad0b2d99b1a39ed81667a34f7a9d4e67a877f91e8feef9e468f59e5e249c7d50e997d91b220d7b976e697a3b332ce4b8b6ec11282dc0cbe0ba1d16b3f5a893d48e44a5ed55f8ec593aa3bd8746fe669b6dc16ab2ad1897e26b8aec1441af1933d4b3574c37ab1aa12c9ad5944a5f62ddb705a49560921e697f5e8d21ecc3e5256a0b55b6cdb379787353bbad37dba26890db63b5a835d416de14dfa340dc982f65abc59bda797b0a74c8d8a8cb05335782c17b6d3ca76597fd38fc9fc4fca3a73f48b4c4e56bbec89231bab61deeb533e9)))
(br 166
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 112
(br 110
(pk 7 27 0x6d9baafac5ae2dc44a1afcab022b6a58a594a9b40e20bfa0a97b9f66950e8db1ff59d6e6e3293aefdcf60a54c25ecfc74f739a1c1a611fd991395a43c02954da072aebdda1b3876d5ebd9dad2fb20a0760b9e1a8e3ca55f7d8a15569840acd03a6ccf60abd2a9255f0ce88875e088e79fae5d177daa76b6e3500a395eff2fe85d70c566633ced0ef7473f094a99876325f9a2ee09)
(pk 9 28 0x54405a6b752fe7971923d107b0ad4069e5ba730e89585eece0b77c74792c48ce05a68b77183dc9744dc75b269d133a67dd77c463d90f934bf6c6f6ddc9110da929ae8959969b129dfc991b9e23e36296ade9789df64bfa8e2428bc88b8ea2b5716d0c5117201d69c5618d59ddd171c261793095743794712da3161f6996a8a44a8b6b381a74d922ce313bb886c144943a33ab503ae48f893919cb22fb9e877bb0ae413767e0227ffdb527f6aae4146d39f6f394b93b2cfa734ad5e499764edc2bd9a55c855ccc276ae495dd048e3188585415aa7dc38aee6d23b5ec12db390edfe99d7b5cfb4696acbaccee9db2b904af62cdf9d661b3334a6e5df165038113fae5df293b476d20973eece1a66fe90ecf2495faae8bff6cd8146c99f74b30d9c8728759a665f73c15dd5cf14635556cfe7938849cca8be21dfaf6712fb9ab642caf9b0877f56873995ac55c64da340e1e57e540b2f77e3677f040be7895307bfa5c673ca2fd7bb972569cdc3e4c4b4f852885af19fd980be311da8e61ad2bfeb2cc36c229bf050266b39d636204ca37e79db0f41))
(br 181
(pk 6 24 0x1653daa448558a6c4a70e0b3d3282416257113fbae499c87b306a94e0686771dba9deebfb19f6a239796736521d6919f321b)
(br 108
(pk 7 30 0xd973cbe82fb015f9cdc4bab9ce7afce6d3950ec9b8644a326696456134c3aaeb4f882d5533687e3a5721c08d355ed577caee1b6e9f612991082a51dd5f229e1f8ed918886d9935b5b715a7ca6f78170dc47e5720bd)
(br 96
(pk 8 26 0x37f18435cdfded182a044794362ba820dda8de8e13411f19bf57aacdc91e86bec3d0af1acd727306b4bbe650112aacae5058264ebcb22355835a5f6efca92a1672948c4f42c0b165ed35fc8cb91b2e709826b68b759b8c3881e1ddde88e3d506ae43f9a541438f4710d690aaa2e8a3ef813565fca841d2bba57291b834e6d55440807ec01d2922e37e312dc09ad8b6e4aa20b2936bb8da56ab9712b00b557eea66f4e5b61db15110d9b0381365855c4a32e9e444a6d298ae62f6b88dbd114d3261b91b7889462b35b073ca2e8ae4f458c3b28bc08bf02c9bb601b5334afd53d09adb125cca8fdacc24994895a94eeafcf5f601ea3559fb72f)
(pk 9 23 0xa619adb66612b2985133cd55738667f746786fa266f17b4232116795cf42a64d0af288c4b91b714b59d6c2a8bec05d10dd98b7ed3fca0accacf0e95f0b0476bd8b2d36a7b4ad70ee3692b9f895ed489a5d53b96ccf2a228afcaf0a949ccbf52a1c76dcbda0aabe7f2a3d3857528138ae49367950405acc82732d95d2a317b52f3d73da5c72ed90e67b686c591f855379467f019f33ff14de286ab6b3d36890db0ebf69c997ea455d34d4448959edcd40cdb5fcbdf60daa2448749f99488bf5b9b2bbb46db53da3f4c9032ba5ea8bec2b916aad5b784db266cc71df9bd95ed2f808ae807af09861c1459e0acdb9e1b414623678adb65718b898aa50eedb2a43cbc67f3e8075797d194ab7f73d2d6e241a72bbb7283e2c894eb0fc2a0b24b05c728ac1a70dd985ae82d95599ade5304c36b3daac54facdd3aac2cb797bef936564dda95c9b33d0477ecc17c5ce5309)))))))))
(br 120
(br 161
(br 166
(pk 7 22 0x3f2d5059dd19712aac6b9dc960f9e87b362121ef1f247702f1fca46e07f77b5e70945a16bd04aaca777704095b1c0df51c1165cde1653cbc979c6f49c33b08cf5f2ee7469d1a8cf76312d9779323bba9794fcf438fae75f38c3f25ca8121f95c12ec48be73e74841e35a85bced3a637a3)
(pk 9 26 0x1c486d91eb263eafc4aad75a4b93914f9348dd85c5fd875a9c71741238bf69349f9146f5ee483409a2eb523a5e874f00be7724e7092d89c86f50e2d2bc96296b54becc0c74925e89645700e58abdb268b0989c8b611502481ad50e8b91d84d2f77704c99bc4e38c257e159545c8e20f3a5e58ad5dce30921b9dc03aa28218bc9cf2a1fb797e1f0de1f97334a58967c91d1745647b8297ad5480fbd09a0b378d7026152d9627cb644e4704a5ebf5f348f5bcbf71ad41282cb22d19a464efcbea40949ae063787cbf460d60a5fa65a9165f3b9643a7378c6ac09e309499b3a196c117b4c262a2b5079cc261a04b042a2d0697d0fdd25e5e46f44b1c42f4b09162c85e39cb2703248172a7c9b1097743f539cf930fe2e0d21882be8d438094106b9de8924e2963ba822ec4a167e57d239ea2d3a63783ff389624896c994ec3c6726d41a569f8c452c4ee075657a5d6c528e04a319e5fcf))
(pk 9 37 0xa59945592c4bb4e653f09a57677b6d5ce35ccad110408941fe50b91e0c20b384d5447e252b8224746f3c20da894de9443f1c7067dcadd0a5af816a52dbc173c894ae15cab7d5fc7dd09e5b4d39c343ff739fec971649454d344dd017b8b5c7d7104de653f461bdd7224268aeb548a57258941a4a2297d119b2fb66529a419745c8cbe0d7bbed0c296db979cf23251871c72e417dbbadb3382e3e9287eafa4db05e377485a7e468d096de19cdeeee7fb4d25d22f0e71fd88e5e03a6694bbae8bbed1a56f3d6c5ae975c2a8bbdc1a6923414bd1afb4387cd23727a5cde0d1681f520fe4b206157bbed96fc3de3691196487bf6d96d8261454bc4317eb4ee35c4b1f47eb36912b6d9cdbf10ef84beab7182fe31264d74bc8e81db659810279a18ab79cf4cb829b8302654d234b39640b49348a29b3819891bebf8590bb4d03967b611a4b7f3cab739c68e321520c128d2bb9c867c966820f8170b6db9e12afcafa4d2be0d197cf6907d565245fb1efbb0402f2d03e506bec05a51abf232d1157e8d97854464125f070fdd27))
(br 95
(pk 7 32 0x19302245fd4de5944530218b268ad039f5c48cb532a5edca762831b345711e7be2d74e7703e5f2e52afc3ccbf5813069bc537b4ce3ff715a1da45fdbee25f5aa81d2a1b3be6764dca09083851ab5fd09eeb29824c9a953d73dde665b26687239bc4ee7afdd64129a0d2f9f0d6ae107342859e7)
(br 122
(pk 9 28 0x4a1352e7f904a9759be8a5cd7394c620967eef94e0dc90b53f808bea33d675a0f4f0a742d7d850a5206fafbbf20c5b2fca38f8183eefa65f64eeba7d7b049e85a32f1985a4060cfc839787fd710fbe5287fd632acddc869d538b33f40cb366a6fecc27712d3aeba6c2c4fe05dfa5df6eb15b4c1344ba4d322e293bd710e1c1125d0687b31beb70a611fca94342b59b4a8775c1ad2eb35966d33e1e6cd5bb92d29d23afc9dd2b3471bde734af8e329cfdcf0666e4c83eb06dec71bd7d82d82f49cd37e9743962cfe5ef260bcc3df06c085aefda8a6b71c6f52f438dda57ec991deefb60ad4be02a705945c4e04d5e7bc687ca5ee070a5ca5eecc2889026d9614ba225f64dee0d5fa1d9aebb49ac3de3c54f8f2e6a58b15df163c4ab71f2ee2beccdadba758a474356beb17deea6afc6e574bb9c47ec4f76e9ce4e77f88dbe14e81322501c7eeb0de530cc92e253293af6bf2b96fc3e902f9f837d6716b85f66e9eba2d312a6c86ee90375ab738cd659dec4e9f465ec115b)
(br 83
(pk 0 0 0x0)
(br 182
(pk 5 19 0x294cdb3c9857be12c4ae473c88aa5ed3678a7d9d8a537442c9fa545247466dc5909)
(br 112
(pk 9 37 0x17e77ecc6c9b36645af7b42a8701628ef9fafafc3655f5dd8bb3fc5fce7f24b30887fdd094036673c22bcb09f20901b33f0fc11588379a59f743cb309fdcf04d99fd4414057ac2dc94394efb013f378b4893aefdcd58ac12c5cfbb3b5fd46436f682452d03a6652a55dd3ba98d553d20d07b15e326f587f19818e3bb3f38d4e0d1df257c9df8707b71e93afec97e497b15b552f7e165a50885975b7976b30914f75fd38d7e870a8223f3acb737bbafea074cdf6c504b048ca7da2ff86ee558125f62dd9dc5607e9e7862a50a7bdcaa08317d7dbbac5fdd12b7599dcfd5acc2a659bb4361fa7f668114725e1412d1f4a1f5b492d4b18b3534e6942247e26944dca1dd416a882adc2ccbbee1225c96284b855450441bd84d2a3aa538a7ec524ae4834416a95962a6a2807da29a4b6d105a5bb1d6fa877b9b46ce2ae9f2072f641772fb091222ddb2abcbb6d2ef9e1b7acabe1aed0e2d164a583ecce2129582af6574fe91857b369f76ed4b65057b4360939fc41e3bd9825a2aceec593f67)
(pk 9 30 0x14b9e56eeaf6b32cc2273d4ec9bada53d56e3d4e8f786eba1ced026b52c47bb27d07ecd97e7bda59f59b2a504a1a924ed12db2f694a123e8fefc25fb3aded02829b1eb9df608b05d625275f4054d25ecc26c695d8a1ef1bacaebf6925ff14be60697a1d21373c6fcfe91ba54a51a0b5f93ab68bb0a9a571937925786a1dd74bc77518445752aac87691746e9ce302fa76115d6c96ea2874bce3ab7b097d7b7f29058b37b75d0f6a37ab5c099ab3af73f0ef84896b52950eeb96cfd326d5343fd2bdecc26becfa0fd7ef766b892336baeee8b9052f165c94ea5d0e04f6a745b9aa414bf193a137ae012b4bd0f3e2bcf6f64baff3582f775d0e9791d8aa6bec059d3c47235fbdc81becfa023e74a7dd73bb2a3d87e8828bcd54157928b4895172fbacebfb4bce32e45c7f0ef71fe44a712cc683fa01c3f12a754a874f1dd5cdbad96bd13890adf91e5))))))))))
(br 151
(br 125
(br 117
(pk 9 25 0xa603fbe2d0a90cda39059dd953eeb7d9ff37e8b8d80f1b5fa7996b65fc6907d435f98ca2168106dcc726b7d86beb004d6fb8715d17773744eea753a3e68737517471f657bf7d169d7f0e570896f6c57444eeb93993c2a9d6aba8eca487751b3ac696e440b46d1b66008146e505b5d4abaceeeb8d89c35edf98053ceb3770a7c9f5b3a77582e472957a56ec79aacb5df01cb3cc17776df0b5c0c6df313ab9aea1c874ee5010493d6a2d73fd8fb01f3303337093d3e535df50029d2a5822c80706bfb2973a0c1e53adc28928403a84d94ad77934ff2873ead5ab7e14bb13a5475e1ca43049dc6e3b65b5d738650ab9b6fdf75a54863b0f3560c0f16ed43e01b7cbb7583d5c7e1df0f57eb9f6eb83c7eee9dd1be6237cfa86b755221cca1fe677fecb63b27aed1f61750a4aadf255cd5e43f58fb73ca29d6ff625bf933556a362d5cc4e77655dba948b5c6e3b022fadf7d95c861c9add4ee2d72905c6e3b64c5105bf41)
(br 102
(pk 9 32 0x753acf2830786d5ac26f0faf375efaa378db269f32ed441ca8a2ea4a9b7bf06af709bd6fb06f7e0bbed2a4a65f5c5affcdbed20ac38503ceb0a9543d9807eaacc95418256a81c9e0d5a41e76e942a7d5c0a5f5acc9e3141b9d0e957d8fdd4ebc214c37e095aa7fbea6e29b2b57cbf027d083299139a99264f3ff2c2deeaebb4b8dd6453e8790a268dfb6b7ce61fc5c795736b9d60b66056d9bd96520939fd8db12dee953037458bfb9244dbe2dd4d39914fab53751787359d17169418041fb6147ccbf5a861bf77dc0dd39ba3f65853582abf7373bec35f18363582b57ab4a2e29ab82ab5c5853efabd2a557dafd8b46a3fd70de15d42b36257ad8412e79d0866b7d86beb5f82a6d1b0e75b4b5d3ae1c1ee2e7f30d6bf6acfa08d744159b2dceef9aba417b35727665969b5ca4ebc5cc5ffc8a7ec6ebc9d73ea69b35de3439cc9f75bbf061f83ddfb5712f80b6d6c5f852de14afef92aa961e2bd1906a454eb26efa9b9e0cbfea732e78c959f43a340a053b3742a68aac1792b3eef9559a0f5790cfa81fadc5365f01d3)
(br 186
(pk 7 25 0x2b2ca4ae6e91de68bbedeef2417139a1dc6d2656c8d757a2ef36587b6097ca5df0171adf710f468732adb0aaad45ce6476c8097d5e956571874fa417ba45b6f3d4c38b3681f363b)
(br 96
(pk 8 27 0x2e4690f77d17297d9a56fc2c14682aee37cab8c36873982bd505666934f8cfec18eeab8a26ba83db87edbc68cbfea94909a64b76665c27bb087a1cd747ed2ab9bcfee692df612d4a078e86cd50d5a426a356f86f3bf07ab960ef5708defbb3438553309cdd416b37d2e50eeb2275db20dae995dd3adb47c052245710eb0cf8056f0f418d76fee27d48bec04bfdb43d684189cb772bfca2dded62db61d1067dd48b3600ab41f2aca270541acdaeb4c161b55)
(br 81
(pk 7 42 0x726b41f58e45d0ab1582475797cee8379835d743b4a1becda911899eb35bef68251714d5c4ee27d0f2aaf6acd8a9d36a0c37b68d0fe7c1c9ae6dc61ac087f5a5ca9aef824a41e7cadf1b8341f0123ab57ed29f6148a2ee33e8ff5d2db1614d8503f596ca5c6b941874cf7b5c4159f2fd5453096c8a61e876ab6c047ec5a6f4c573b)
(br 90
(pk 8 28 0x19a6b535c939ad3afda543b8d32b3ca2937814766f0f1befcf3450ab5504bf3f1043e2aca57db8cee0b35848820aae105361e6f445ee0b1ff10821634e375e98b3eb9f087950ee35ab8b6e772581453e75a23ab41e1b71eba75c5ae8b4b4ddf294120f36e6f160d7d6374f2f3208543cee1d3cf341af2c38bf718742a3b0f0910755a6d751ac586d5475c6914debf5c8ed85aece882275b)
(pk 9 38 0x335b74e8c4cf751381457bdde63df36d4f7eb5f95c2a661eea7507a2466f5938dd5b60a997fc4052a773ab681f958a272f94a1d3b962020b7248efb45dd718baafc28e139a55c66d9ce0d22411839a5f3ba5405660a361b5f0ab863c3026c4404e61451f59b0a45b4d6011bc05f6e30aa2e7d60949d1db0d68274593522b9418a5baeaff905ca773681f2a29a66fb3bbab6fccb6d313b8fb4db209b4a6123ae179c69d60b3e34f357e73169f7d74c95cb6020f08303f55bd7eeb84b1beae135e6fb53469e72a04f52d904280abfeb2f8095c12c1189399a410db09620fe303c8aea1ff1bec057e73615502b3c099f3adf41b1d48837df716deba06ced3f14b0e9f48902a959a45d53ec202224d65535d4162fe7996edb46d686d3586b2db6f35c6ead302f9a353e279b)))))))
(br 121
(br 103
(pk 8 29 0x4a9949985cc272453af6fb87d6c16993ca500c393f0bf6ad373719d7a46f0f01db26efc1b9d944fc47eb36d8c42abe3919dd71073933b4efcfa79a0e07ac6741f0c0f6eb2eca8d3673ad86fd2ba4d2d74e7ebe38cfc675a10ae878cea5d503c7f3a571a90be4880bbbac4a392ff8c83272e67c4a385963b213ad4a6dd6cb9725fc9d58e3921d6483d27354af3ea83ca6b4913afce0f83569cebeba3b7d8ce6abbd7d51acd73ae5dcd5750784ad4f13f89f20ef275e00d6cb7f5dbf3ae01a0e55d100cf8be4e75e516caee64227f183c67524fa545fea47dccebc6db2db283d03e98be0f6527bcd5a018a803650a8cfcee4824945d5c60f2fe54769f46e93add707adf37afc76e2723ed9d9aa59d)
(pk 9 31 0x3ac2707a74dbb4a0d7ec20fad4682d832941fc4181ab91fa73b379c7aaeb8aa3760d5ae253d59c61574f1d75a53150ce1cede742a6d6acc89d671ccf93e152941ef39b124cf721d875dbabceae4de8d39b0854b652678e49eca9b444a5018be5f97337aaf3744a45a7357719c745dc194a035be5cb4f266dde6167146e12cfba0b726f35705deae3151a6cf3a2ba786588a7506cb2bf58b412c26d5da64a5df09a1527a5485c73e2941eb59996fad45d53184035fc19543acd62b2c9f092e79dff2312999e4fc69c7df32c3c2ae8a6c0f3904e3bbbf5e86cb60915c6018553c76306a44f999c72a0dfd52bed5d4af77a4fc2d1c94c1c941ad9714d809cda55348acd1747eca5f0dc9bb9229f5d77453aeef5884740493e934db4ebc241edd3e2156a9872ae13a94578389fdf078ae75fb3a873d7c70d9eb5baa23a14db483eed330e403f3db))
(br 104
(pk 8 33 0x36e6fb39d611d23d609d5e771b816b3e4be160c7e63f5c0a47e70095d82b56bae715d1cbe5a07e118397671e4e4e7d26388e39eb73fd80448e159c5fd37d8054a5dcebf2536c99e2d69ea2759dd70aa1c73c60e5a49dd654eb33dd885ce821c9ac76bda04d160b5d0a9ba25578f32e52bda150e2dc03d665eab9c05c7e7cb88516e0d43baedb8adab6a4ee988e1f9ac6ed509b224119f4b8d2a43dd878670d97cb119cfe0d5ec701f995e9edb4fb096c8b)
(br 117
(br 97
(br 103
(pk 7 20 0x6a9153f3a2e8346ee734bdf36f5179f5c52ed9d7152ffa9d49dc28d382ee9d82cae4a2e976dc19d5cc4f272743edff5c7def9abd889dd385409eb6a5bef313bedae9cc528aba87c1530eab6c3c6b)
(pk 9 30 0x381bec056f9d7a509ae9cebf989d95d8a5c5a356d56fdfa2e29bd1614699cb7d8e6ea36fc7206f0858c7bf12db739852d9d2a8dbb02d842bd398eebce9776b5c52a9a36ece9989652a7c2b8594401ebbbd28ebf501ed96a2d5f955d535aaf35da2e1e06fac09ea5283c8f9adb70a5938db154323f3a089d75d745aa1fff4037d0837ddfed84d2abaf35dbaba219fede68b8d8edaaee83e44674e94cebbb00c1e044d769cbb41bba6baa66abba361bf8daee0dd699e12941eb64bbfa4bd9a44ebd28c37fc0caaeba70ec0feb96adf2fd2a40c3d91cd89c0ed4ee2716b8b5662eb28dd2eec7ecee9f57e113addddb0dd2997fadb704a5fa92e65fbf31f60f654aa3808ddd4ebe6e9cb6799581e76799685c16955da9cbbdb469d9597620b95fdd39895a9afe6c4023d9d6b6d74ebfb3afbeea2d13a5c9e0973e3812475a9afe5aadb81b08220bb6ceabeb7cb7c17affae05b6cbeb57f566d752ee9dd71c0b9895af980ba3969aa68b4a0b97c116dba75be3d864dd574eb7c43db75bb831aa452fedf4bb1c02dbc2ce317f4d50f11cac3743d6ca63acee8eeb83fccebb35285))
(br 90
(br 158
(pk 6 24 0x15fddc5acb7df7c0994e7c851f949cc4e094b816bd9c2a5790db2150496233a78781f822df0f952d81405ebf31596c4a3b45d2e4fca5be03)
(br 182
(pk 6 26 0x2ea1d0c6e3b359fb2c54d4682bcdd3ba9aca2e8eec4c481adae50ddbf6bf8b79621994d684ef86ff63f2d8556a0eafec9729d735458876ff593c12e7)
(pk 9 35 0xc7653b0fc373be76befb32f98764322bbedd6098907354367eb2ff2becba522d0a9732a105f65d658252af7d8565997cd1716a5d1ce9d8e42e8948b52e2b0865f0a57f5aa5c85f6efdf8d76596c2aee736dc8765196fcdb7332f1d173babc1a955bebb59886362cbacfd98fd3956099f76a33bcc512bdc345359209d85d2bd0d0887ca7fd66b0ca862965aeca57acca85cd42a57bb916c12908b10cdda6abfad968bbccee8edba5ce635ac49e0900dce1acbf0c7ae43a29033ad625b4e86245b7c5f154159abcd5b92388a7d0aa075cbfbac9da4fe910e94abddf5f1284a3615ac5426e9c2dcb3cedf38605d5a1cb52e95e3fb383d8be3b437f56a2b65bcfaceba08a65467578b1550da565c5f55bfac2415f8835e955d9ac28ab1896c0b8d8522409bfa73208961ae570408f0e35ed476250b4ba42559ad852e142f95a0841cbfee502a780b35a5cf36e9cc0b8b8dfd0e1cab15106749fb61e06b215950ce6d53eb396f95acc253f611b14136b95ad9e05bb0d795eb500e0f8252e424f9f0436e8dc476506aefcc6eb9905c9eb16a670a21f339855f65d45d6665219f8857efb578bf426e6ae9d173994855624f048069773f5)))
(br 158
(pk 0 0 0x0)
(br 41
(pk 6 23 0xea972b1cd15ae8133e75edf25cc54d27f593699cebe633cd64fdd93efa209cee441253af671f06c221348ebe8d)
(br 188
(pk 9 28 0x1f9ab96fb60b55b736b08522b3828b545a450f02b5935997ae8470f970c69a1ac1e6ea5cda2e80f0ad29f5d76712d99720303dd7954cc3eeb2a136aaccfb7c8c6ec2685a106ddd642a5cac134d5158561b75af6615d3428bed2e148b06e2e01a66b675f332d177983e5bf7e0f3ec89cc5f98e140a2067f3acc397f5b97e7d851ecb95df441b02f21a2f5604d9fcb13ba661127cdacf02eba537afd6097390f2a018cb0eeb8b4c7bf33c8bcf9a21ae5fcb65fa1eecbb0df3956033bc186b2b76e8b52e7d0b62e6c408ab7f30fdb3a86b39c39bac71cefcfacb75c1df5c940f4a8a9b7170fd6c1ac9429aa9f3b89d942ac77539cba097e36cd73a5cfa2eb6e689ccaa9d1a2e7db0f049148b13c1916973986c09b9dd607cd39b42c40b060d4b9cc5d550df0c43273afbe6df64cd3b825ce1b20c3e740a756063fb306d12052cf34dbed906a43fb9c2ce02948d988830f679d5b73336c6767f026c50eed4ee9d4bba89c29542a31d7435fd8831b1b4d72a0c709cc12953b89db72ab5d4cdd56cc24565a5dfd6ba0979a74751b6c825fd6baeba7583b667ad48615019960b10bd6860d5f66d74456679cd2a5b619f1d)
(pk 8 21 0xeaef8430235878372a054f41a2e75b99b60bad42a1ddf6a86d11677df981f333acc40f7382b3c05eb3aee6340ad59f0c10a539f52a3133fcd72ea9f3a2e63745f5d02bb63beea8d36a66cb4a8c5ba1b47d17f333c9f223f9f3439dc769f47c28d742be585d6eabf0b5d52bacb5517279ccac29ea84ef92786b9527fa23e5abae8170beceb41afd2a7987a7d52d17488ace64a25f5d079cd221451733d3329ad84a03))))))
(br 96
(pk 3 4 0x4a809bd069b)
(br 97
(pk 8 35 0x759ddf697629f405df48875c4369d4694ac7418833dd66ef8dd2e7713ba72d29428862442c1a3e8d4732f583405418471c2385fb02361f599897394eb5298b4f2c7717622e87b7bbefa814b7e0ca546f5d9c830930605d6c720edf31d4a3628947d1a7903f5d6d3ac1e477507ccb6a8fa347e44acceb2775ce4af6c8e4cf765d83d8a41f3b2ad5d1d232633e50ab5dd309d1cd3bb4a87b5a7078e5d7e30d59115a3ee8916678fd2f0624e9447e329d8eec55e157ba340600d7683e679ccc76b94fb087e6d3ec970f41ba9cda40bd6993ed1ce26f8e2dbf9bc87572ce11fec14e41ff5c37c6253dcdd64c1f23ad4ed4886c7e0b765d95b09ad7e5b)
(br 116
(pk 5 12 0x19fcc6df70fc757ef2e1ae43c76954f96c03)
(br 110
(pk 7 34 0x8a3f1587b1ca541b8c8906def56776bac127f24825ce6a997a60ddf11486288d3060f2ad06aa79757df0c6bbefa53be1bb30a20f87038490a2b3f05177dc60973b6f1a21a9425fc2a18258275ec83c740f75692eb391a21e0cefb2e934fac8dea758eb8d9c6267a6c9c27f69a6794ebda3c9f93facd0383f6c83e679dd9aa76b91ad3ec25b)
(br 113
(br 120
(pk 6 25 0x1ce1895a3ecd334a59c6d2e097b5a53c8516ddc48b1f92f766781b0283067750855c66939578baf7)
(br 112
(pk 8 31 0xcd3fbf67233a1c268941e8912d07b61136d34dd0a29704a5506769b61ef6bba0566ccb3cb3031be03d94e78b8c1d020a3ff20223a5621bb0cfb64736d760f6b272ea144a5c603ce5c603d736f27221d7f702d1d227f908b266d15aecb4e28872dd62fe521cffcbc9760443d0e47e8867f7375775b8da6712aec0594d874bbfe4fe47e55db71ab739297d0c7671d1b1b795d7744b10f633a6c561b75ba21e953030cf83bb71e9122758aa56d93b511217da073eb8903c96ce67a55ed6d835691d1895e0fedb0dabc62ef87b04ee2703d4a21e3a54e5fd19ccb66f594a36d0d0b89e4dbd292ada21c18963f1580e514d984b9b0a7f4fe851fb2602078cdcaeb9c86fd3909147c8129dc70e2b4106523b3a955e2eadf33c8b668acbe66e92085075ee052ae8b8db3c3)
(br 91
(br 108
(pk 9 30 0x19429d3007ae49f76d82d0ccdea2f8f658994cbace9b819ba2e896d90787beb475be0ee08072cf777193f7090865f3be9d79949cf7e73aa1d0857f3e6a9adb75139dfbe1b94dca3f2165fd956cb2e5983c8608bb13ae75b6ebab729c0f2d2c412b7d2ea510887d78e0e954cb3be86a4ee70f1c67f528e3ba15789d2fae9aeb290e5f29c9204eeaf1892d01702b570316824be88f500e3a5c7e2192c0137606b356f061c37f911e0cd6509d4bb9a145e1bbd45a8d7dbac83c775c227541d6e0760c16a9d2e1e8d56eeaa5e407da82511488875e377d89c47eb0fd4a972f995d78e70ddc1574d0e82cf2cabe16c887b5d14b5796242c16389df67773aa83ffbea2fbac8efb1b90ba916c70eaeb9d1a275781e52d2e5287421f5bbce9c8a48729c56f23962599674be24735ed49831972faccb9720c83caaa17caf77cbf9b06cfe1d73879d63d9c3294ba746fc6e9)
(pk 8 33 0xf394a534516b3b486ed706ac524a22d37530375f7c6c0dea83722ca34d69479456dbda413ac7973cabec95874d839eb294209295d12b76d8d03dae81598e1bda450590db209739cba2db4183d54d3043ca094bc68caaf75854627760b5d73b1d514375103955a89cf2aa529c85750536026065605a86ea274194aeb3b88f952256f6bba42606f77d80ce803d0db66da6b5d7f49fd66451b20a7405ed250abd6974a896134a504416428377d3a6d0aa0fcd2b09fc971a1d017b9f9ce8b71))
(pk 8 24 0x1ae8559cb8f280f585bfbbeceb4246ce8f393693af8d67a652e2c71c74cd37964c16b300afc19df34c89690632e0f4ba96ff59f907d73356f8ad0652e3718767067cd762c7eb738e5b21571bb1066c50dd1290f6090ab8e6c17e0d95ced22d6390b8deecee8b34adc8a0d188b51afb668adaae2e8b69a6f269dd8d804753965b8d0380f5adf3bb5d70d04d93ba72c72916824bb834b88cddf39dc47d7441f529d661d651fbafc6879510eeb59b2ca5950623a0d038e45d0494acf4d9c8267a6d4a0f))))
(pk 6 25 0x1a61cee42023af08ed82771f9c8bfd40b8e094bb4b9d9d55d1008d7d7292ee543943962c982407be2abc94a834d96d3a15))))))))))
(br 103
(br 155
(br 137
(br 108
(pk 8 28 0x2e50e0d555f62d336973825827730b9ed32abbc1f62db23745cdf5e527765cc9a1cb9e8ba1cd62bf4a2e526f3b8d742695590933097386d0eef93c1b97ea12ebfd68723556d3cf12adf1ec56b75e12a8258b07ab88ba668d628279e0b77caef27772c0b316ae17df35e8b8bfd7ece77d98beb5a1a787be52e74b8d7c63ad6a1ca62527a0766a66b7ddf29738d642e3027db1635a94e74b9f675e2d7c1ed08730732dba56879c3027dab887de9988dcd4cf9e69e33cbd)
(br 102
(pk 7 20 0x1e210e4ec35c0b9c5485de2daf8968d82378ef9e73d848c5f0f27b0339e69a305d78eb39fb39f2e73c725f95838b7a4e7a992a4658b8c2a874b87b10f7c7591ec9befb4191405a4d602cd6795714cfc81dd73617e44259ad6a81c458df3)
(br 96
(pk 6 21 0x58a0e058a3f608def51a759b711da3058761e554b8abde62f4a664cdc6834dab94a15faca8097a1557a1ddee34cd0697016175ab)
(pk 9 35 0x37a54769b4ca0ec2115d4de75f0e0e7d59a54eb2f8dd6649ad57a64cf18472225c314b56acf9ab17ad2a25bbc83a935815fe96e22b6d818c5f1b3311a8adb659e855a6ad20e1439ea05ef79a64aeb63871a6f3d1f3ded30a82ab5667e6af11bd8b9b255ce52d2b3536874c915da610a9e8fddeeb7946dfc75e7a555ee32bad4f2ef29a6d33ab43845145bb6dce22f4c8e408d79dc52daa047bc4241faca53eb8d563f8d691d71b8b20ee18e765678499b49be311ef9873c413377e1b6d8a46b3de63f16ed2b3710d6728d827a75fd32ab4afb4c3a63d092b9543653ef8f31dc2ad476ef9ca545bb8dde5357a0cf29985876efad41aaf7191bbd332bdcf71a0da70b8ab52e7945d365362c3c387c039de6e8edc6cb998548d87317c6532d930b3c41d15258a41f6ced59b4d1bcc1e266870abcd1894ed59829f9077a308fda68c83f5026c145df6974a9eb16f373af95462530d6ae1b56810eb4707079f566ab2f9dad2d32bb895536531ed7935dc87f47777facf50ee7c1dcd42bb5a40e6b0e55a58b0f74093f114beb5ae67ab5b2c574f47f066996e779077735dc4c33335664ed4da39f))))
(br 125
(br 117
(pk 8 36 0x1fe5ba5aea5d890329dbf9afe29fb27fbe0fbd611ad6a3621443dcf4185f0deb1edf95fcbf373ad564ec976d775ae1ff9340f75afc1fa1305ca96e067c82c0d65af7e952d85ae760d774d5f2690311b75d4f5a640ed5774b61453356f3e7030f9dd9702dce8d23218fdaa08bba3debd11f45fa337c6b7392f841e5fdd8f9b7fb1571ba4aeae5817d3a1c6dd1b65df2bc28c41e1fbac08db9caaa66054e8d8720f90aa43d0e7f755766b0085872bb418d7079dbce77cabdd1ebaf5df3)
(pk 9 32 0x5797c1a6bef879b1774a5439d6a6e7a0ccbd271ca9dcf5f63cc699bd4d77169f1e9c6fbeb1acc0d06dfeb4759db8c2c050f094d8759ac7ca9c4b4b9eb2ce4ed1d8f9ad0e7dab946873d51f1df091b8b1e66c1279b2d1ab7c2bb8b16e17149f21e6068cd75d48cae044e87cccc22b4e51b5dbf1e60b0a574fbbe8d5f80ae4a699b0ad9172fcbfad66a34b6ee84683ea8bdc9732a2b6354a74e2bf99b08c20b7fa4bfe326d4a3defe2c8b9f88cec529eafe5cb977c3cc27df53fcbbacfeb52a5a2ee377c4cf085e615296a1ec54198555729b574f0d27214594aad476461b7b45bbba02bf7194d322399a1c47cf5ca0cc299b161fce12d2a1ff5697dadf658e7d580cb9cff32bde8efea94b1cf53453cdaa47d61f8e4f33cf3472b532683d3366e2d75724caa9e5876e45cfbf306e5cf6b72074ecf8ea7e7ac2794fab93cfa3efa91ff32bba27d739d6e5c675cf83cb78b0a5bce6cea01b974e9f1dadf4b86cf6fc8307b04bee7a54f48dd6a8a1da4a47677fa737453cb7d8fd2e7d3c850767e9503e5da5d5cf0ed0e8ce78588bed1d40813eb0efec2ba07aaa65843672bf0edd52ab0ab966f26b1b7f38dbb))
(br 121
(br 175
(pk 9 29 0x13a3d8d2cea2db962af75810deb5c48ffd9cfcf05fd6bd317a746998156223af33a752aefa78f6f3cdd14b77c3b59dea542a46a419fedeb1c845d4abaf5d09ec737d5c0082c1abd9dd8b645d738fe79e33eba1523c22a86f33bd69a548aef85447e6a4aed51b9c88d3629396aa55061ca173dd67f2c2b63ad18b9672cb091f0a1679e525ca44be2e93c8d848a6f8575aed59181ce8549b391176e15d47c8ae79fca37ccbf017391b9ec2ff941ab89b464f7b4b14a8bad9710148bbed5296dc592ab9e8d3f961055b2bdcf2da9a7eec11c50133c455711d6a2e2fa06cd469061641b38837758b5d1c804b22eabc7b2a40e3031151dcaa2a7266015f23db8eebdfb1033d7de388d7aa4b93d4219eddc23579c12fbe780c8fb4d8472d957bbed751a2fd9fac5aeec44f150ddbf0dc083e3d7cb1402a4e76f2fc24d52dc7bd3becbfb502641be893507d68cdb7d96b7ee70b2fc1f9d35654094a8065fddbec041f6bac12f8eefb0173f7cae5d3ac721ca4873c318a669d05aad08871c0b885e9890feeb39f9a97c67fb1f71f9f070720193d1e9)
(br 196
(pk 9 29 0x1bf961eb38af7e2e96273a197ebe73c1cbf8f906bfafb91b77e4a2b59ce45200ebd3cbf41c9e73b38f61539e5f175075b2b45fbfd746962983ed57b3fd84373bd04b4962e9c3db2c032145d5e156dd06590283dbed9ce72ca0d33299f69fdf19caffb73cae2ea94fb13f80e54639260c2ae707cb7de859ef881fd96c0b9a3d2dc9195155dfdb97eb12e75d175330200c05bf7acb20ff6d74fb392fc547aa40d0205db9c7bc9b5f4cd18fb690a02febda2e90b9e5fec80512db2d95a720179c83e025f0a8cafd6e30aeced329dfab4b6420bb2dce2bf18b256b7a0e5f83069df8b92ffb205fdb5d19da57f1a6ba8337a2e42f6b64045deb3480b67ef8067231d9d49f6eb05d56d96a9bc01e3f3c8300d5a9e1534c8aa01c1484597f43a7c52983ae53c41ba29e52925f3beae1085fb1599ed357788037d04ffeccc54721cd6873d68f097e01d50dc42f43927825f62dd2ab5bf2ff08738ee33af4872bee227ccc0183bf90566c248360efb69ef30a9469d9f)
(br 203
(pk 8 24 0x33df90855ed295fddbac890a87b7b597a4d3838ba5719cb2d743fbed3b67d18115b2fda5d89481519c9ed8b8595280bf7cf1a57615dd0a8ab0745d332de388caf831cb04ae8b854aa5b4cdaea78078c0300b834e8558fdd3ba05c5b2eb5d8e4eef18a5b131c8cdf0719c72838f638fbfae84fcd64dd68f8ba0b5699dc657e92db8a2e1cf3c4cfbe4cd1e3b5d422d99f4c012fa067c9d10a9d7583427806bf3d10b6ba6f37440f8c5d3ac5447df7e2f9a68cebd2c734f3c39b32b82c114efde1)
(pk 9 28 0xacc7d3d84b117596c741a5518f4594add949c369422369b4a3fd6009ea7ec8571660fdd08fdf9851b2ca60eeeaf8d25751f5695f8c233d8390709391c5858e53164629f1871ddffb19efc0fd214c9a1ec8469b3ebae327dd68c8935d5b27ddaeeb0299f9e0f77d7e276e4efc1de71f27d1a5adb6055334aae5b559bb3a29b4cdb2021167d3366a326d1acd2db041e25bbf7222c1cd2ce5888f088f5d294ae9e6783b6c628d79a6664d77da4a6ad116a2bf7196dae93e8c9d4f39fd1274b720f7257ee89ed22e96d768f8cf7e05376590b141a6f718b2577d815194a77cfbaf21069bdc6465b6ba57eb2ec0f67e7edc1bf5acd19c4f5507b6c62e7224431b0702b2e3114637647cabd10ab435ed2d74ad67c205e789fd6cadee95c53ceb88abe69b39430e4e7ddc5c03))))
(br 117
(br 113
(pk 7 22 0x3235cf75a2b64362eb37ab86d288d539a23dab3b428d51b16e31695df1db76eb5f29c037f55651f05912318d0db344a2c95ced2fa77ba33c8d40e45ead29da2544beb3aef86d9aeb18ccc43ccced5597cd602bacf905b6c6f8c4affd1086c9444b2d9e9cb9ed34eb86dbaec861e08a6b0f049eb1c592b9dd2efb757b5543b4695f5d)
(br 163
(pk 6 26 0x6b2346b5d3b53ab507b9c7633f3c6e7a5a9c8d8e10532e3e656781b4a08ea94bbefb7569ba7)
(br 97
(pk 8 27 0x7446bb7db2e7756a824f4bb9f6ba0580cc9a5b79352a46b7cf6fccf7934d7f0f695468fcb6464339f54be156baf90240b1accfe67eb7e5d99e9f02f46044184a78f46b2fdbe010193eea089201dd894b6a75eba0f1f26942f0b744a3dd0546bb6ff7cd88134a956f5d4a573fec4fdfbace816832061ede4d237356a8f96e9d62a6c41a52b9e6baf5d5a6ee0af7385b9a91b64bf6a256d8dd77699e9773eeb7eee8343e37506376a2b5354948c04a3f26816be6ae99f7cf17df73a77c3eeab7cecd31f83beb510694ac983d2a468d6df4e0780bd7c0ad4af77d1ae78552a7b6f96cea122df02ee9ddcf46cf96feba6175019cffb7391ba7c704612fb07d7e5e8f79e3197)
(br 73
(pk 8 22 0xea6f012decd4633e1027720f4cd1f210274dc0d2ea8f3c4e9fb4cd33907216626565a6157c5f11a54c29729d7fa93dc0c62cb73d621b8e4e533052782f231ac620f6f70314ea134303f2c97b540c39005bdb247764f6ba73f2e7c3925f9ea9673cbee71ac72d17afc8e7abcaa9994ade1237b9e54d36e899b7b4d1809ea52bbe049bd19b5dd89d9d891df92a698c5beacbe4059b16f70c0b4af3cc35acbb6eae411232d952f4a4b91b9efa013d3bb9e9577c8cfa972ff1cb25f9ba0f2327d09f41173fbca88be2fa187b73cf5f20f93b6f9a71bc065b1eaee9e127d19853fde7d25)
(br 81
(pk 9 33 0xe46208cedf2777b429818ec62e78068d617b51f044513ebfe435ccd3f8631a70c5b11f4760a0d3d745288157fa610be41ae8a3e6c58e7dec427f3b63834d887c7b42ed8360541b1d1f06ba2ab20f9ea28c48fed903ee83935edc4fe145dd1f835900e3b8d7de23f763b3a38445e783e16fa6e19da391fb1c469e8d31c77aecf8ee437204347a62513973cbe69d09955d19348364f4c367635873b625185acfb8c845e42c4835f217e86f9375cd6e29484c7835c886f52a0a2fe919f8765f3d1653fdf1ddf44183fbec71f9eb451aef52115544f1a6070bb854c9aca2175da228b246952935a7405617f2953d47d1a746bbc2c0f23fe86d7774a8d7dd30ccce79884f02468d1ae7c0595f7e0f809fe429935564528a86c114eb1cec8db96f3bc048d8e144f946842f977d8eb9699df4e0ef1b729983dae97dde29c2fe95672312a8be7c22f3b54440dded8b6d1f97)
(pk 7 26 0x23ebb6dcc5fe93d1a538b97aa4b9c98eba2f0a01b7ceba134e952c46c252a07339891acde8fafc47d67246a3e5d2fe660368fa809fe58ee74a836950fe196a77c29197d2a590f7a8a52c87c7a2c9bc1f5ca3404ff2d75d6623a9891dbacabc98a28fab7762359bf9e3a2110e63e2b747fa8ed3a0f97f73565b5c524e9652ac2e7afe7c9f1f79fdedb97))))))
(br 77
(pk 0 0 0x0)
(br 113
(pk 9 26 0x6c95eb461f97c8cdf0edc35b10c36e23fabefb35a77345fb514f53db1a65aac866d732696c172952e07bd63bedd54e3be3b7b40feb7145ceb0b57e694a310df5881eb6fb4ea35141557f191a5382f214bb1ca42a6eabc7cf7ddcab59a6caee22fedd3a7746848453485859ab5be46efbd5a9cf3b3aaf81764eaef8d95dc79c0fd176e229c95c73c590bb9a66af9488aafd4843d81db20f3f3ae6ecc47fad2e4a758e5df6132f92e5755ac8930321db0e4c4207eb664b01fdb90825ed3d115d67275adc06af7098f7641ead61ed996e7592ce8a7fd28cdb391337887242fb30316eab56b1b7796a73c73d607a111bb4eb1b3bc09aceb06c7e3b714dbafac6dda662f87fcf31d4ad94b817465694b4391a14e7f3323012114e29e0747de8f6ec7755a67ed0f514a5876e9f343d091dc18d22f817a834399f5bf51d1e245233bab506bb40e1b588b329345565f4e8a5b67a9ce36e2723b5aa9754494060ffbe97f5445d695563a5cb6141ab2d2ae3237595dc436b3568af1abb0100f5d)
(pk 8 23 0x25d9cc9a5b2783dd382dae8241f36b84bb5db5c3662508301bbf848cc29e694bdfb5d04bb814e88fd330db8a546259697b45d56b5d19da7b7550952f3e15403c297d5003e9d3f0e36f9e5283dd67a99805ce0f7d90c5defa562e3be7d5be0ad754a2edbafc4a0072e0f993467ad5595f825aebbb540185bc93e0a64d7daaca552e46d2e7dd82ecfa66a6164e78593b6cd1b8c0f977dbda4b91bec40c179a8b84445e180fe2db3e4168762908b2375c7df6725f484a0a2f9bf25ca47f5a6b)))))))
(br 163
(br 137
(br 117
(pk 8 25 0x309039b39a80e588a58c52a52c12379c8a75bd3962f386846781418be1740b66ec395286e0fce57c77cdc2a661ef686b61128289d3ee73ae0c2d75233c093f7215ffadafe41bbe25a663f64d827b00713fd67aef9f93ad7e593609eb9d0cc224cf88b3373af9d6cd12d936cb0406eceb9530bbacd4ccb6916da34ac0887a33875ac92f369b6cbe339ca074a8fd3b94c273e70f667996438d2d9ce8c57f6596c09b9c8e666c8ad1b3e19eaeecca430fe7a95339196e19f287f3c8d014f)
(pk 9 32 0x671859c63cf295f795c69535aec8ad33acca52f356159bfac7692f8bfdf7afe9b3ecdcfb15eb2c52a6b3d71914e42c532c27776ddf3967f5ca0c14bca834d8b7ff1bed3608a7e7a54f5c53e8cffe70e7b3e50f69f6996dce46b32b3557667896e2db9f873f9ce4bbeb8d244359c3c22b228fd1a8c0818e15591456f69ac42cedb017396c7ed3ef3be1e4f008e932c16be15628dca55637ffd936cb8cef8111f5becf43f95386d88ebc26512c8a2b398fcf51ace95e78e79a7fdf646b34eae5e794076e759968cd608acfcfea2519c6b7446e151f922ba8b5c0567ed03d3cc227a39f9985987ffe254f8d673e7a56668d79aedf602a6798fc8905dc907bad66eeae53e02c2ef2999eb41a206a1e69fe6fb0ae6df67f738390f7f99ee2c2be07f7996d46273ac5c6694f39c9ef36c83eb4d3bb15a863145c2a5b79f58c7ad1cc3c08ce4301569a7dad96127bbfd465399513e7c7a08ccc95531d6ea43fb5c8b76a90ba72c48a2b71b08099d5a6b3481e35af90dd456e722bac85c625044a6f38355))
(br 125
(br 110
(pk 6 21 0x3da56a67d7ce0d41854a7362e4a2e5ff503d6f81345dc93b03d9b94a5f6044e2fcb73fc3df699bacb6f6aaca6596548345115dfc132a94ebe799635dd)
(br 117
(br 113
(pk 6 19 0x19a09a377d56315db926af390c8d2dd6a9d05b916ec08728db5ae3bffd5dec88d1ad5ab277c8acaed031039afeb4d3a8f96cd88e47aed0f34a40f76ab2fea660af685b810b)
(pk 9 27 0x11028d1aff3e61463911ff4022c8e5b2bb00a34f4e9843cefb2daa2edb4e93c3ca505b9eeb3d4a875e5c21ec9cefb5445e8c0be7c275b1b5d86eca136e88fecc206f45221ad3f96a16238b9176c4ca4e0db353e9e2d8bf6a6c6ec9d2dfd8a2e77306bb54f8728d23375224ebb3fceaba4693d7e0a7cb35a69eb4e06f74b6e77abaeb34d7273bb4d395aca5c21ef591bed27bba6c4bbe4b74ee9b10f2ec620baa04189a5fea45d107bba5b0227f4eeb70d9347216f081374eee99ee1a347227f13fb746ecfee9c2a44aaeba2288326bfcdc8160def8d3bf7c859d53fb1a33684c1133c7f3a6e07e4d1fe4e6574feb4a289aa763df05b7466dcf4f6a0534c153ccf189a67277f0b9eeb2e5a61130f4eed3285ba373aec9fd3774d287eabbfe3289d3e359dae69d188b6891cd213cd21b9c35ce9d1a74e427b994ad382e372d8e48622f1d87d5912fef6b0f3ad4d896aad7724e7906ef90d330b6cf4e0a32a5fa79426766ca3675f6468263345140ed36517457e9d054190d56e482c7699917ac953d73c9efebaddb7b))
(pk 9 34 0xf339dfe832c435966f3ebeae79ccf6cab648d9b3afbe7b5197bbfbb48bfa5fe55592fddf1f4b2bb05aaca51fdffeb0510a3ea2a5ff08b341a545913bbe455597f4d6aa655b0a775949ac09b052a2fd1b64abeb79b89566544bca5b3cd553a7f455eb8d2add7769b05f35b07fa8a1652bce12c8af6924d13b4b6d938aab8cebfd2b5dd646f4e4fb5ecbb1df5916640e57ffe088968fe539366450e6df015cf747987b0a976a4b7c3572c3df39afcbb61724ec1f709ac621896ee7b9d2ab9774d5913ccab03b86f686376017a79b08c5dad317e6b3d18a54bfc2e769bdabbe2b3ff0d7173beb69b0f02dd75a4f27c73bf29efda522e4b2bba44ba8ed820b7b5f6e794a7a957181e053e3a385ed4607cd86c00b26becb722c2e29e6134a9ecf19a1f660a91f5ff984b7171edd5695d7e61dbaa289f7b077731b33)))
(br 117
(br 146
(pk 8 19 0x11576eff393ffe28b4c111bec2b517cbf3a77aef8a227117ad51811db2f6d99d09d7a8360e6b392a037d816834cdbfaacce098f912a66f7d8e689195acfca799ffc678bbcc67019065294e10f945d9c034faad8ee723799388cd1150947bfee9c2a018d6c2270cffe2dcb6bb3d74f065f79a18117b6705188d69f2939eec5ec116da660bcf3a3dee8069563f3c8377de6c7295f65246ec5d3a1)
(br 160
(pk 8 26 0xc222f158a2c16297daa5bbba64d35422f01ce867e5057f90d51c73bad5420531006ed387ed31ce4eeec91b3e4cd14ff0f1aa49ca44b3fa7ce6c722bdac5358099a784dbcb34ffd8a47e34eb7b6739cc5671143eecbdb3f948ec6b6ab1d177fb2c841e04d197b2298fd4144eee97d853ad939ab3a7c6b1d99472bb79a1188ed99f586142cfe04d3a74f9673ca7a372f9da45119ff99b64e7bb32bfce61e03f2958431ca572cf83f8bb6c09a75d3985fe4a730f63e5b796ce14ecf7bab)
(br 174
(pk 9 25 0x2f69f70c58811998e4867fb2d3dce375edf7df09eeacd4fdf9450b5ca4376a65c99d76506754cd7cefbcc5f66f0c722fc7cefa132e9b6c4b2f65b854a722b3cca7f99b7b67b6c0d7a67f256442f91dbec3750a914e4c424b7e1725acd3ffa3e7a257ddf90a2ef3d1781a1f37e452b22d7762528b85179daa45b656037be0adec6fb2aecc4a7cbde997df7ae91a0999fd7e277db64be8fb4c2a3580995ca8b5679140d8451fb93fd5aef36d9aee99073e345f066b337288df22e8467fb45f04c3722b14f9659629f7b46bbf23adeca591f2125641b63a7c6b390cfc33319fd4e99872f99531d2b77d63f047cd722b278afee6798bffe3722f17f4d8a7fcf8c165ad4a564e9f45ead76d854fe81146f9a7d72cb6baa73cd3e8435c5c154f8dd173e5b6d32506ecfe9a664ac9333e43e43506c9a2e1ec1f5f19f3e52cb62afc6e153b3349c7c8cfdb658563e79b4d3e9984e0327c9595d93d17ea0aea982538ac1b35a7d1f0aca81)
(pk 8 23 0x4aeba2739e5012189608b348bc69a237269f5deb3af2c376cf991bce12c06359843c0f1bb3995e4d5a90ddf296083c0f371b254054a658544e5297fd77b4cc74e7c912cd07b9dccb51b7d8d69991769b38b5ea33e9822fedec48ddb358239eefbed51fbfa9fff34c3fff33aa2698453a2b2527f2c0ef4d9e33fa89d337f828c7cc4d390c75b393814fbabfd94597b669836bde118a6695e1836c230b3c37565b6eea6633daa734cd14bbbf7f406539b25565086a73e41456d2abf399e7febb0af09d13b74db61e27154d11dbce9f7afb3cccf3a638262195af9a9629d40ebdf592a03395f))))
(br 77
(pk 0 0 0x0)
(br 109
(pk 9 30 0xbb2c9643ffcbb029534fed3afeaac887ce769a2beee9c729b25d12a1fc33667cd3f685bb0a0d824515b65dd7b45d1fded1a07a55f6d95f80af66c66675a9859e1cadb719145699f3ceb270cd2cb9e01e19ac0df252b7127694e7aed1abf7380b8c597334bfe0a4cc272cd987cf392894a8313afdd6bb21dec59af6ffe1bda5becdc2dbaed55b63ff868b9cd7b32e96d89dce448bf77a6ce691f9a5b74a99fff5d266f6b8cb62505c057e3f6d8ac8a5f9644ed3468e26b4faed516d8ad1ad3c28c55023ff03d1692199c7e9d5d9641ed752a9e36ecf5a1a787a75fb4adf0594ab4a5b6db4dcf35c8ded6dddd2b5c6854bfbb0b2d399ff235675a06afcff37569b15452ab35594cea88a15e16ac5c14f749c8dff6d893a6326b62139beab26a88a4f32bb30d4427ad7308ca4e6e259126b53c4a9a7ba4f2285aacadf6999ce7939a57c732c95b7e3d528a76096306477b0ba5fa3294bf9512917fa0317b5b77c85c6026ba37eac6b6d9183c15fdf3)
(br 120
(pk 7 22 0x2d8dae15b93d4ff3b06c16b0bbf623c7254b706eb4999646b8136f7b3880938fa5bbfa70fdb94fe92912d74768f83b3774decdba676f9c5a53a6c5d47625375c922f3fbaa69c70fce48345266593faca97f5f0b20440f7b12b6f5a0b75b3e4caa774405b6e32b0b)
(pk 9 25 0xaa059556daebac691b1ac3f3365ef5d4666c69ae83f8ccd6bf8ca166f9c7ec1f9ac36d53db1afb298c4081e3be6c47e1e6ba007467f42c8935fc6fa6df63b7ad7c3b43f9e469642baff0867e8d0c7be1f958f4b21676f9a19bd3e5ca9df276d9fdfb1edad717da546e1b115540bdf5b16ffff19ce1ef3b752a37ea1e996559432c42c2a53babfc3abac133f9dcf2952afb15bfb7b0b20dac5186f9dfca2fa371ab4d61184b2aab6ac90914fc1ad77b5b61ff243f4aeba1facdedb5aec7155964a2dba8858ff4dc27659b04e8e5fd3bd6722df14ffb6c4e58ad5d5c65f73ceb3a63b29f7d4c7ff2c47bdf1752bce0df0a1edb8eba88dd2aad719ac555b2557b71eba7285ac7f79e7fb8625e5cd71b9dd57b1adfd2d8aa8a3af354a75ad32ca9c92aa13fb1ebfd7b41a575d1dad74ba21965333f3dbd135d035655b48ba2557c81c09ed2ef51e87b8c3fb7c393f90ba6e1c9f923aa75e934e392b1bfe40e1aed5f6894b22f9f28fba8e48aeb3beebfb419f7aedec4bff59daed771a0c6f925f6452541e5b8db038e25b49ac390e43c76eaeb463a8ec86522ddc658d5b1cd9db87e6b6931515f6e247cfbb)))))))
(br 159
(br 137
(br 187
(pk 7 23 0xcd175a515c507ef99acd8b7993367b4d36394f9e9dd1b7f1ed588c35fdbe0eff6feab6977d821b8d1eb2b179032c4deaf41b645d0485812a3afbb1ea0c088eb4395291a4602d9652953c99267feea73ecd5efb2c4e1e50227a37206d914b1ad5a39e30177c362e9bca567)
(pk 9 30 0x2b3b9db24f0102e8ceb0663e4c20e8c099d566f1d86c1608abdd8b1e2e34d1f44d362de75a233781f7735fdd882dd667578ec175883447f65283cd3e334bdf3263af3d360f7f94ac9baf4ddec483da2e4f13c0bbe0b7796d5aec4f20f8159caa99bd117ea75fb659bc69b7f3c163b3bd8911975c6efb1dd8a0645c1f044370774eb94cb2cf2ad7a45d1a0dd14d8d64eb794de699bb11bf166241ae305dbe13d8b0f9199c6b312d34cc77a594c59760fd32294a1f2ea484d3d3615de6ba68c5dbcdfee1a6d1c1adf1bdd46fcf1930883ec594f4a3cc8ab9d31b09d956fce88c4776e7cf8d60b2071e6abeb39079578e4fdbe23ad294ad41e0c39059d9fe795d88fccce0fe795a363e4d58383ef33aced06ad73f4c29cf7fd993b332bdce05c1bcc8d335cb17a464d1a0e232ce7ce5a6ab06e8e35ce1b0169dc33307cef0f4d85d550f9ef058291536add72d51af48f239f330f7b46e9f59a348a02d55320f8b34dd4729fd1b5))
(br 121
(br 171
(pk 7 18 0x16fed88d4721a2707cd2dab6c818861137907ea069f27e1ca9462776d890c2f94504a7c0ab9ff20ed406ca9f338151aed9347f4a11bd00e6674ec513d783cffeb02c01c183dd69fdb27d727675b2e3e9015d645db4fd5816b56fec7068ec9f16eab5aa19bdc9ad)
(br 73
(pk 7 27 0x1c8eede7622ba0ae807724f05d67d11ca3f6a54b3fc57469b547c59234facd070af91bc0b2799d5fd9593751f1c9f2def26aacbcda6d7d5d3d2d43105bfa4f4fa3f07eae49cf05868ec40f8c27b7bc9aa13088e8dab8da6d38775a7476c5d9fb6d6d17)
(br 187
(pk 8 22 0x4cc48b7d9a379e2e8773e7d02a48a5bbe33bfd722307ccd3e49d203f4b9e2eb9aaccde8d02e927260b142733b058af4de40daea0c1e6eb26fb295dfab010cb695f26f9e8957240c76cb64c1e24853876a8dffd2d97d96cde161c99c1ec72fb5d90f482e6f6c8f406d74a517469ff0f01009bd199441dfe14e499f0cde3d2703cbac98ec07be3d1c8ba6974914fa46fe6df02472ea5283e74836130e50cfc64e5ab7924e3998144e8c672300ee423838e67c0971b4f3c016eb04c16fea593a9e9560be0c390d20f5d2790604675283c67d2469fad)
(pk 9 29 0x9e08aced5d6b95ae5ab12bb75b9a9eb9e8b8edd4de8d09f6a6f7575ae625765d96c112c95ae467b720b2eb750b45c9e7e0453f070d3068393dae94aeb63a2f6aeb3a5affc83f41da6d517ef13b6a271da2eea7a8382da5a5b4e6716dfeea9f3d599c86fe88fa254f81fd6b52347c477273d1a930759839839d4deeb46e1907b56ba8a2e79ece41dfe0b7533e9441d6bf67d3a96f1dfc9df2e7283ee720e8dd4b2249a534b6a7cb791596f37d8e4fc41fecde37be5c347c723f206cb56b81f3b12449efa7d7607f9c1eaf0fb5e0f3d07df23e518b57c83ef360b9e3f13bb1fb1d93e45ebd21405277385b6099ee9c29a5eb5d01efabc83f53ab5fd946f7c8fc6f75ec5c68b8ec1a57ba9c59346776582d8e2bdf74814e4d369dde0d45de6d75c6b3b5312dd06fb3b49253e01d6967c9))))
(br 117
(br 193
(pk 6 22 0x9d01f941ec4e8ddf4e9df7a3ddb375d383df98ed7268bdeb9a9146e6737aacd8827553aeff53af3c3fadfde3b07ae5e69d52317f250f96b7bd30d82dd8851)
(pk 9 29 0x3281e0b29148ec361df5e6aed3fdf02fccabe700c4e097da741f60af610d943dd8a3ee9d8a77dbc4e770e41ea534cdd3e75dec7cbacebd307dcec11b86f94a513d7b5d00df65d1f21f8c4fa67ff6d8177b4bf806eb7a75adfc70b50abf37b6407adce0929ea8301ed7ef91f2a49477e9b89ff01a84ea8df821f9e896e1b552421929dcf5aaef13a2ae4ef3fde9bc4eb96386d5fb61bb6dd6d51bf28445abe7a701449c3fe7f912cf50b59fddb33ceff4ee19b5d5b8df72455590a21bea37bfe6616b5fd5b2c1312b7dd6277d9bd9306b4a7ad3bd86edab45e7ac9bb1694c4bec3d83ec736c963e00ceaf6bac2817fb4cc7385bd8143ded9d7fe569da55be0d63f9a33fc1e67617d918945df50b8cf061adfede37b120691f7815b6161a7d5bda51d82cfaaf653d06ea9f60deb1bf1f9e6d877c3436f909e0d237e46b7cd7f1ae40c3fa35ce0937035892ff64a50f7fe776090604a0efc929f5be579ac162717447df09ddd72de0efdbf7ffe453fdba08ae58277145f65a9ab7ebb7d87bc7013dfbd9feef8dd820d6387cc7e780221e500a306bb5c16ded29bab57d97b23ef8513e8aea93ffcc0ff4e59))
(br 77
(pk 0 0 0x0)
(br 109
(pk 9 29 0x17b4f9dcb2e1a2eb53d0781efae375994d665f689e1f03cbad744feb35ecf94f83e5b1c35f97efaf6ccdc4a37fcffe7a31ddcf5ed9cc2b4e1b7dbad3f76d3328d3b52cb048a0a5b06d51817aa231eca514bd3049cd58b88d461f14974b629bf11dec0613bedd6e1b28fcb3461418b2851be479a05658ddede2bb7d00c12ee862b6ab29169a7cd34cd9c7e8d16c31ff714fb4d76fb3feaca456a7d052bcd68d33dec33bebacb6386f6ffcce642ba5be36a87caf6ff94cb8196df49748e7b4cbf694f967fd968bacf6c3e949edd33fcbaef600da6460f6abacf5f6dbb89b31893d3e2505ad3282a0ca52182405aeafd5ae777c1e1af4a995eca6e96cee314f8dc4e8b8fa37ffb2d1773834e2a57b2c9a75a5599c1ead4ccfc5faf6672ca2ef26bb76fb1a61fd67478cbdbd06edf997df0f63edd97e15c0cd34feabecc5e6e67ff1f37b35de32efaf49aac267db5534ddf690c56dd6db8b6d35d9fb6c6b05f3)
(pk 8 25 0x1cefb01231d6efadbfd5bffbac819ba8acad387bd565bedc6ab469188fa80806b3694ea1cb741afb45dc300d331bbfe5de92bfb8d667f6a115dd73806ff75b8c760a46ea02b61caa5a35a50f9d40f995907fa9c83d8efe41fc87fa895aa145b77f81fe699e5304f53fc3ee7b260a8d3b8caff6a0f1173d64c1e7e3dbbed3a60593f01b5d64c1e7ad2bb5ec3df240ecb1e7c699e1e9d79f560d329b8f78ce4363d0b69006ab5be8a71a95ae87f0600d18161e75bb01456f4ab45d46dec0d95dadc1cdec4eead345c392cadf23ef9c6bb25329aceabb02235ae162559ba83cd75a5cf68bd3300dc566f4144ba6919737beead37db9eb30a1ba165b99a52cd2b7dfe4391b14a05e7c680804f51ffa9))))))
(br 193
(pk 0 0 0x0)
(br 171
(br 125
(br 121
(pk 8 29 0x18a0d1bb8b4d7612e0c5b3b6ba2aa9b0853721e4a8525584e39997f489c53014ff5e54d99e5f4fa66e2e247680aa9ae8f61bdab480b068df62a97ccfbb157260d42f8350dced17a34ee4b9ab49bd9fc21336257f6268e10165bb99a51534daa1533c5bca23f1fcab8edd24ffc67b431d74f6ddb882b268ad73ecae3f03d62d74b1a2dbda67b09a6142aa8b546e5af19d1733a20c5f3aba467ab8ec77429cdfe51aeb147fc237fd3d944f99bba279f99e270529a94c2eb73ba2430eae924ee7ae2276570cbe52a0e741dad3cfe7f20b3a214a7fc0bd3b6d5b95cd33f3fed4a546914b68fa74e48d2ac9bb8dc569c5b522dc477246ffcb9257ad)
(br 117
(pk 9 33 0x23f56ff29dd436cd2b87574592c4864612d1fab24aaaa352ff7656bad41bc2271190fbe6cf58f4b7bd85bfb4eaeb05e5f6a8dd6fabc766f07d8a53fd11be4d52abdb066c8f73f8368ccfeee8330ce8376a7c95ae9e2dfeb09307fe15230d77303e4f970f9756dc19b5df61546b0b78f92316b8d70d87f7d97ffa529502fbee4811a235873d4ee7cabcea173af2602e6febfea356a05a4984960916e540a5977cf4a446f5a3ca05125f5a63798433d25a57b5b68d326a7ff9fddb9aa5b9ff564d56065713e66f90ee5ccdbd8043e6680b98f95b0517faf65747daaef89c8962a55d68307ce60935a94539e8f73f86d06f69dd3a99a35856a2ee541a4669764e6fb7247699ad4eec5af02c083e7cb2f38de522a881e1ff2b87d40ef6d28760a2a45204fa15538f999835be7fa3e452fa6f3c9a052ebd9030a25f6c4694f9362ed0f849bd95c53339d1bc2b6a3d148a94eb93621acc5331eed8223a37b1b2673ae62d7fa40fa539834c3a6551e884cffdb1cd252a9e5be6c57b1da0c6e4364d2f1f0f)
(br 116
(pk 8 22 0x2384d2bc96cfe48183e3ca93e40af4584c303ff415238f82a31613c9f8f903f0ea99a7f2d5ec48f8d80f533a768f9c98860bc2c3783c5748aeb6abba0fba384f939a94cb1a34af5a48f8fd6b7b753babc0e04ec9edca9504b8d5281474b72724a5a5aae8fd55d1cdfe577d02a8fb5c01fe8c43d21303f880930c0e47f8ce652ea97f3ceaba7d02cb2956537ce8ff736aba95d0ed5ed205dece6ea7765484dc65c369e3da8d933d65037fe1e0be7)
(pk 9 31 0xa8bb25ec87f1b4c5b0f4b83e6f66bda9f291db8486aac5758aa6bbd7d405d91fc52045dabfd80aaa127db9873af739afe97b51d6c9abf5d270d3772a150121b8db3df006eded2d8fdfed2970feef948240555af2bf9caf25a74909e4e0c20fff5d77354ab2613d55add809c6deb7d06699e5cc79ff92d5b5c6c14bff4b9cdf60bded0496ba5dfca2c42906d0d7c97f1540e1ec53fddcbd965f618f7c4e95759d6e3ea3c849d41729d63e0540f52be3994baebc4e297711e577c5915654e47fe6c18b53c8a8b29507a0fda7f40faf759c72bd89c462ee86d06e307cf2b922e4c3923028e7aa5d9506c9949f839c2837f42c75ec8a6315507c5515398aa52c552dc734664caa1e523994ba82c596a9da47845c8a27fe1056d8d9df2f957d4d929af3992a161549bb358a4a96d506bcaeb40e0d4c236ee99ffe8fa0ceb7356a541f02ce4127a8d529cd4eb1513b294a83762e2772d9aa72c982dce7b364f))))
(br 121
(br 158
(pk 6 18 0xde37d6b395d818aeb6d6aff1c892b601ca339ea543c5b999143b4aadf468e48a0313cb1273beca7a834e80e68296674eab91533e3)
(br 162
(pk 8 18 0x1129f86e3675db4a665da31859d5cbb4967f2666955d56db69bbd366727f4f028ed83a74e43f34a0bc4ce74e9e5311dc88f8cd298856b9fab89982ba53784414d29fd239fc27fe272db124efb6c8e6604be862f811bc9e2895d2a21e910c7a5f76a0c04dccd01d4b028157c7ce4c552dd2a2fbde9c035132698454e28c37e3d313f9db77fe3550c9ee4948b77195c2df4c49b9ad)
(br 164
(pk 8 24 0xe4629f6957248e99d496d22ec7356439ca65b5ae4bffb4c3dd326ceed23e41dda5b93e913fd95dbfd19cbb768feaf08dba6f6283e1099b13459abb5be3b3b99d5f8e1c99fd9f5d1cc8fecdb2ed7d2fe5b669c67265d33a1b86ee3431742a22ebad93fd180b7f9839c756668295536436babb3c9a8a6f5f2664541fa27fcf8cee8bdae3059cceeaf175513ffc9ad9e188a726903570d3a72af33e99a68d4fb5d5d9bfbed45d05efb1badfab29c5bbba6ebbc5f7a57b52b2db7fbfaca2bc88b5296914661232fc5acffc73a91a34edb0feab3994e0fbbd33267fe7febaaf338ba272448f288c54d72ec8f8c084fe8cd2eae3674f87384b60205b92b8b7ad)
(pk 9 29 0x371baed049a2eeabcee8f8fdc3d2eaab014e8b1ad34d03228554f9f34dd99c58ebab50e4cf278c5e9e02399f055a256c7cff206a71df3e8a7fca89e45271151ad964d6a777157a5404cf12bfe664fbfeed183862a033567c77999ff5e00fbced09c0aed1ab4169dc23880cae56af8ae2bb3a28945f3f36eaa5becd7afe4e1d8dc29c457678b58ae0bef84febf94573095d9c62536d99ffe2f88ac356d742f0afb770d9a8b5b28a596ded48bfadb18c1c2baf816b5ae9a69fdfd65716699e9b7196e3e0df1f5fbb0055e7ceae896c8182b6da65686a4feca9e35551ad6541d6fa4837c9abcde74f8a7f8133c033e0a21c1c1bdae50df3f881af91a93fbc69ea82d68374f629d5e97e3e02c7eed18ce5727b34b63f3d5db29a7c32292c77007ce0bc4e3b0b3758ecfe5318b6d5a27ce9c49cf96aa1828f91da3119bbbe57848375389d9caa7f8c23105497399e5557bfa53b56db26091253f89ccf94463bffcf9fea5760df2604a2a7d944e52f461ff14e6e80db600d196b7652bfa60c5d))))
(br 109
(br 146
(pk 8 33 0x293a2e7946527228d719f0bfc0b0b882e5271339b8d70fe05092d6777f124cf8a07cfc809e2be30aa98ab4430c7fc6cc5c9c1877ed7299f64271520c6283bd13c2580c1f3d3be7a9d6709d49cd4a5af38a538cf26f399e83ee72fb6c7fff330b577c0b02d9554cd3cbf3e00f0d063f41d1843c52930b2b9252c98113c24f48cbf5e0075e9f1b918ba0d73854e3efa74272507cf4019bb3329d21f4972b7fab47e314fbfa99855a502af295a5b26b308d61b71806d27b761f26faf1f2f45d2a82c4e35948f9ef93ae8aac2abbe3296f61e78c0395)
(br 104
(pk 5 19 0x4e89456e2297089c47c68d01b6e2aa3583057583c18aaa78030ab0e99abb6079aca69f)
(br 177
(pk 3 2 0xfadb03ea7)
(br 167
(pk 9 28 0x20724be4163ee1ff1f987866781f8ff95f06ee93cff2c291138f4114501a16b122036d70a73e4bec203adc34ffccecaf913d1754c2d74148aeb9f18808ffa997b14a54f594c4a61b468f5145af1a55d691773559c4f9f6199800df285aca7a136a91462531f3331f96ca9640c75be42ba99e94bedd1f39fc2ba1156fe4d386bdb4af68fc668798824cee36ababb358cfe3083d766b049e86be242baaa8d7d103ddb2ad74ffcce67f3e9489d225dc180c1fffba2676167f48f747fe9b6bab7b7c695ff6abb0f83f5b29c5de996c7e4f6289dfd7d97c71306030a906868d29c7d9f0fe66079887e55ebff27d33e1a7f0063f052a8aeb4cdae3599cac41ffed8c230f170ef60f75855dd7f4d370cfd3e619993d1a53188ab2265339affdab564cfe5dffbc9a2718a7d95d65dc1803a131ac5b5383e5f6f6cfe437f8c53ebb2f66b2df194c141f2508ae29501b0aeda6ab2eb07a0c14a6db9d)
(pk 7 22 0x44a7bdb8c7e1fff98548bdf1e25b6c55d883dec317f4e7e3fe7700db623406c54600df253d3118aae2e718a661e5d119c4ce1529a16b12851278794e1446e1cf883a32709f28e7bd9f2d75ed4e80b28ac2b2946270babd87ca855d32eebc56534e9e533118af580f7fe46f6bfa9d18915769fd311dab8c8670d4e29df22729c18f229839c4f3c35da7db66b03d4a0b)))))
(br 158
(pk 7 21 0x15df3d675ec8d52c70799a9e725773502b030f97a0364c3fd035236295b0bac987c4a95fbeb11f3062ba3e998a8dedb9d001817d90c2a52f94a89c33ff86d3a6e0f96a8a99ae46b39af659)
(br 161
(pk 8 21 0xd85b0887b9fd5c3b7fd5aefb0b293657cfb6f15af1f0e6bf3a64cf5d8adf2be987d432c82eb9da62cd7da87b6ff7c6f466f5f5ab262777cee093d7b52a2574a1b4f9e8b775ad5725cc7eec9e2f80df62c89553a31ebafb112b760f9d2d43e2a67f00c81c1b055f13ce715770fc849d66f3afe5d13d841f24d1f9762fb379debc4e1b9f5ea3006ed3ae74aa52174d93d7586c9eb9bb158072a758bacd5a93c12efb3fb3f5)
(br 162
(pk 7 19 0xc77032337857026fb7c1537e7f4e8dd5f15ed46f5237dc8511ea55f200380dbe3fa49af2e854d3462399805bcd3230df0c1b5daf86e5f3787c6199b3422b907ce990d33249b1cfe2300395ae01e1ae54ff85d295becfeb537cb85f2bc5417fedbb6c15359aaf914e463602e706cc22ade3743754ebef4159d73)
(pk 9 29 0x16b34dccf4cdea66b4d7cd34fbb51a8ce7cadf17dcea8bcb11fe7d4fe9cbf8e1a7572cd43449d46e9735e55a03f5326b102950ab1eecfe8556f836e7cd4ca7fab9eb818876f9ccb10b8157f52e0b7502c7f68bebb339d74cf94abda4edbe5dac4ee7bb20ab5aeac86dfc629d36734ee97379e92ff6f8ab2dd203d596d2abb30ec9dcba0ab65f22f9dc6bb3f8c52a15058d75e610da03beffa755797c4e7702df562735c739017fead45bb45eec4a96772baed932067a19f03bb15f905db68f90364cd5573d3bb75c0d2a250d7b7d8e8c5d8923bd31accebe2aabb74e61b1bb1f4ef5579dd935be752edfe7f76cb7d3a86ae1634ffccfc323e66f58d39fe15f293f6d763bdfc2fab8aee6d33d64d3ac770357b7f5be1f76200958ab9b89c04bd1387f206b51fb3fdbee1b3457eb33c360a9d7c8ca6abe55d720a6da33123b63a34eec4575b2536eca4f97081af8e76ac996bcee49a59d6f17e6d412c557a744fda82e09016dd37abdc91ae05f265088f90f997263586ce67f9bc1f18a7d7c1b5b0ce04bf760ad0de8f94659830debeea56bb2b20b399da9d095894ba9)))))))
(br 187
(br 178
(pk 8 25 0xf377406187ffb261b0ab4499f1e532efe38f2c64e3d74496732e5933c1196436105b17fde6151caf80f43bdda98b1ec4a33829ddef3fdea54b562c3ce335b5d2d3b0c359c80ffff33fc5699ad8e7f33d38f78d77b07b4f7d375e609b52b5d6f855964f1652aea07ded197b4157a7feba41a3059efe30d64a670cf060f3dc5dd994720b6094c6b2197d8b04994ff0b91ae598b79a37187b1c7fe461b1757b64d82f3430f164bd825e9debd8d69525254beca47067f9544bae8d30f05b2d7b6bae7045c6cf9fc4633bd4ccca4787591aebdfb)
(pk 9 33 0x2d8ac4a17b1fad80d8e8d6dc2be3007a65f1c64f943d8d62d8575f339e954f94c6b2a97d8eb91ef1dd803c25ed3c00dde00d1ba563f3cf4dd278e7fc32f3d766eff824be73a66f58611a123def5a97ef66794f5d073cffffbcbb0037f82f45c657bfab7cf63adf1d96fe9f993dae9ba17094efff461caed629983536e6ab7d96915ec4a56ba7405ca727d56b0ae4567fa787e39950b0ec7b0af1c8cc30f0e7817ff63d0996d96026f6f46b0e428ec8c3f97fbda35b8851390f1e4d0f6e8a5f983d0b3902c3d1a04c8d158435ddab74ea66d3994034cae536534f8d6ea39235a77fb99e61ed85de531ad69c8cbe955deb273c037f98604c9e46d75acfd98e3d092fe2c77aed3e253f65611ad8b27bfe43f0184901b0aec3df45a6798add5fd4ca7585ac9861584da71aeff9866257b05ce6d674a7faf8ef21af6ad0db2cfd2a9d62c3d8aa9e99399861ec71840615dc594c36992a8d65f07986ea8a1cfbd1c180a7e7f8294d5a22b8df5a6718f78b3fee5d4ef733175b9a7322b03f019553305e9596ad69dec4cffc2e7782bfca6bda6635a449407f375ec174cd8a9d4df3d0386dae8b227fb274f5760a537d9243673f79575967))
(br 91
(pk 9 38 0xb53093c129f1bb7f22c1baccb9639b51a5ff3b3e9935a6db27f07e2cad46add72995ec6b1587e176aa5ce72532cd45e7d77914e76687c5665ba9fbb112f98ce2bfac430f9d7f117be47a818240ff7dced74efddb1d32972aaf64ffb00fffe2cc59cb2c8d2e54b2776cdbbb34dba2b02cfc69daf5336f635a66d386bbfd568ac92eff32789efadb12b094d728d5dad8463b10d9ceb23c2cb0498577061fa79cfe707f2aa97326ae42c3cbb75addaeb235d537581f7da34c96b766523359dfc587c87c3c9ec33abfa0f18b67738926b14f069f5ec1e62d3cc30c324e2c0b359c87277dcf759172c57e7dd3beea954db59129e63e587d68346610f519cadf1288e557230d1b9ad64618791b8b0e5540f5330eba62d9c49ef1873262d3cfc5356955d61c90c929f12f7d1f46b0bbc9eb60543d32bd93d8f7662cbdb3fdb120ddce3b5d87b0bec0d75bd68dd41dbecd62af3ff81ea67f8e75d0161e8a75f3cf31cb169705bbe5573c69d6567531e0cc9ad75df73c25fb07a3e971ad9c3765fc5a90d2e5b5f0f3d29c2afb73fbc7f895f7df3241bbd3c7b)
(br 203
(pk 9 30 0x6e0e7cfabbeb961339d38fc41b753bd42a01bff165a70f98b731934bbfb79f79cf493edd73e30e2d4c9e7fcc995d6aa11f7decfebcc55efab49e7fb4c8c7fde9b09e8e665df3c27a280c018a7cf8d007d483d64018030b39b54aa5377dac959aeb0f58f3232b77daea35d627659df75aa9d736993bec34fb09cce56caf16ce4bead4db9eca0f9cdacb4aeb4cca60695642cae9916fbcd7f7741f15d34f54d3d2b2d8e73727fc7faf7e6d34cb4a7638ef6564cd953c7fad97b3956e7d47c56ad1fa6ca6cb2371b26d2bbac240c1f4c9fca76d3ae4c9b0c6b33878f93bc0339ef67fa1d797d1f1be57f1ba5c3c4977dd9ac9587b638bd9f8a9cc721635d01938f90587c5f6187eff5de2c00cbb61c1f503f8c33c56033e94d36d55dae5a6314fbda0f91584bb61b591c9cd8be7bec2bae4fa035db1dac8ad7b0d93c72d763477c6a308ffc6ecb04a5df6777573b8c2a0bf8c31fe116c7e834f8dcc32a590339a5d96ea739df8cef2c993058e7ba8acbef29c64fa3c585f068e58b6287b7cb05d5c6fb0abdb7665c73fc3dbecb662f8d3cef3bfff5def8a69981af37353e44b0f61e8365ae4ee272060fa7cff07d067746ea9772455bb6bbd7d1)
(pk 9 29 0x24eb2741bea5de987cd7f77f99cd846b4ccc31d8f68e55bd78b0125f7fa6dc5b75ca7d84ab76ad4cca6162f6ff1df98aebece6ea9d616a977dfae9d69994d87bae49c6eb3f2f6436d9f52e145b712bcfbd6d72eeb9261b16d51ac7e3b0f13a1f0795b283cc570646b63bd6eb5cf7fb92e37db161f01877587df15bec4ead00d9476ea9b6a8fd8b4f0e3ef018e49e5530d7b4d9cca60b3be6640f8b7fb2c69063d418ed3b8b7503fd62b05cc4af62ba279f9541eca536703da63b6a8fd1aeaeb3ad183de2d94ef67298d60bd6477dde07f5a6dc96bae7614681ea68f9df761f6a8ac7e27e2cc5b398be88e4c580c73078ada6c599e749f7d8a26988999a6ca6ee8ec16e8b17ac8d67dd29d44ee36b20d5ec76757fad8030b98b8d1f98b33b294fd60f73e62d5433e2c16a679f44bddd83bd3d2a66359a6e661da7)))))))))
(br 155
(br 95
(br 120
(pk 8 27 0x2fc841f45c5a97694e81f8315d9d22c72fda42c36a399ab521308cbe1df36905daca66cd37afc364240e697ace4f56a6ccf71ea1dee79c60d8eeb85dda54d937513d18936aebb267aa95357cc4b8b3cc7e454cc9e46ad4dafc99e67871f62be3b64be6e8082e4267419e48abf37f53ad791b593aa36b49e2539c048c171291c5ad2b358e4537909ec1d0fdd0f6f1493e8ba950141d560d4beb3669368a754f0faeeb30d39e7ae25f4bb4afc0468c19b5d0d76bf5f95bec5696993c1aa559aab4de2c1a5f229f75938f44a89291aaec23f0d99ee4a5)
(br 121
(pk 9 38 0xeb278961d41dd917a68a6ea9c9fc9aba675be97f8eadd2f0e7ba375a70b2831e91a7a19d7cf0dd6a8e5d625bb5f3afecd51d9f0aea070ea743c891061d07f5e1739b7d76b49fd2976d64cf4eae472eb0443b07059bb045a7df07a9d73c15d6d39f7757225955aeb9ccf0e82307451df4322ab888ddf13bda5d79a2bc1b85c22dda43a0eab5a7aca543531de08b9db7775723d3963c1c0a592ed5462e21d4a95ca6f6c684f8ad9f6951a7bec892f9159b7e0b5596d963bc5b8e8a2e45a682c1f9f41c590ebd22492dbb3408469fdf02a9f4cb5d7a52a55cf4e835aa232dc596d119c9076bab98d34f38f777c592fe0c2a8da53a1d63b9ee71c97f1ad969709cf2b5d6f58091be55eed9712d750722a7b4c8971368745946bac72efb096d5425b0b5d532bbb857a78480acfb88b6fcbe8d1ae7bac1ee75dcd91a27a9977d65da3416fb7eb068558f5a39eec6eaf6bad2bf234abacdbe297c3f97aeb045a6777f5dd8306ea8a7df368ebdbe68728a2360eae1e86cd85bb55062b6fcde55bb10c6ad3b3437d69c936b136b08c4aeeff10de8c057eebd2f50b2e79eb9daac72d895dd2952a574dbadd41f3308d04ddb65d7d5ceeea660f6ba25f3)
(br 77
(pk 5 16 0x7a551c93cfaca22dc7e08a7c9767db9d49fd646e67598690e6b3b94a25)
(br 117
(br 163
(pk 7 21 0x7b41e6d73b5d698e49e04d1a9d374b373a98051aefbaeecce14dfdea9d1cb2d8e6ef98a6fe46eb590889466af897ad812388d03e6eb11f4afb5348d19f9e0f7582622bce7446cbeb739ec7528a6fe4c77d9280bd0cdbf5d6428bbea532efcc6b12b2e543d6691a0e5e95ef)
(br 61
(pk 8 26 0x7c01573ec29f54260d74e4fe233ecde311ca661b762f447cf1b8341e52cbdf2013ed77c808b42a1d74445e373fcb920d97b4c1f36b85c17edee7f5a69b5cd75df571c919f49fc1a0f6e8de4bcd64f3b8b26eb9208dbe07ba89a4bdcf75b4a5293fb8182cbb2c22ab837cc4a739199b761d07eb202e370aef93fbbae892f2d36bbcdf6e483434d0cefde9f04a669d080725f766786df24bcb21d47c26adf12a1)
(pk 9 31 0x9fbb75a347e7713f76ce011b79bba41bad7e0f33c3afe822b4eee8fcd60125de82e86ce1b15562af1eb45b21577d7e43bafebaeb33c58a9a542c59d2fcf12fdb80bfab34bbb12bffc8576687b15fec17671c8441aeea585d8e5747c2f39769e00f9aed18aab344468aba54dbdd9afa92f1768c0bd6156ba2dc7fd58e3add919f5931ff3c1e5d0d6029adb71fa6623f3028a8dbddb45e99a549ef7a86b9f19a146c8df5743590f4bd11188e5ac113ebba677620bd6f9dc5aa6b4a0f7dafc34a69aceddae9199eeb4e9a66dd9d2efb758ba46e7bb146ab86b75e949d0d3ee129427a06231e964ce3dd740bac8bae761295d60f77d2a4be0c6fe79062c9ac97b77b5c0b8447ce99ff27c89a3be7a83237037c91bce7db62e9d3a0f6ba33b755c0b906fb97b9e9f32696dae83cb3359fc985f6d755c2685a5fbc5be6c709a546dd9779453a5d826e9cb60d25)))
(br 116
(pk 6 23 0x30cbdcf0d68dce2ca5412ee6e9939f27c85934b69def25ea621aab1d1f0e9abd4ef577750ecb)
(pk 9 38 0x3348c0b978a5ad39f55ba5c2c87d324ad98e5e58a7ca2eee9bacb6b2250eb1c14aa044dae2448b4a8b4cbd1777c591690917f4b8fd8a6b0d7667def02acf1c35eb23da595519a43dec9a09a05efd3114dbaa0979ae2503b4e651f0d63a2a8d64272ce9d5d81ac09223ace9700aa87b7db8ab718a740b76efb91bb366fc92235ca9b75b19cfc8cd65e49d2af47a81691415d7d440f7766fe8c483359ee72d9166025f36f506b64895a756eee9dc5d18f38ebbb0f0e9b7c9a7401a6aa9aa6d01d74bb461d777d56c55e3e6ae1ac1c9ac143586b2aa2acc5aeacfe619cd64a753f617761c0e9c9559e0eb7755ccecd0eb81909546233edca6855f919d3ff5778bf2e74b8496873aef99196e3407b65d79a02d3234692f29b03dd95c3a8f99bdd7f53a6d6ba75552d90e4a3f611b06a84dd9dc7a0a3595706054248e58b59cbb2b87f9816b6691acfc394659eba75bccd8aa576156e9d2da548d2f9f0110a0164d3ba7845d0da6b32ba69c4b16eaf06b3b894a9ba0f2dbfa448fc6b46b9daed68db903ddf9894f2c20f69279dae08ba2870506a25690e95cd69f6ba3724b5953))))))
(br 87
(br 77
(pk 7 27 0x29ddb54725b2a5b2c161146d2a134ce0a833d11f7c187875414d5358dd47d5efe824e5ac8d3d56720c8cf53e3957a54ce9fd41ae1d2ea96676591bb112c6b29a5d865ed37934a9664039bc26a902353bbe7a6c485fd74ebf3785c292c1cb5f732de497bf9083a9bda6d71ea358e44ae36b2675dab4aa52f7b3235018a717488a7329b)
(br 125
(pk 8 32 0x1125b4eacdc435d6879667595e4b53048055deea605ecb8d1714fada6b35525519d102428795a31521e4d60bb716e2acc84b337ac4a5276f99eb8dd85da3ea6179c1ac3fda1afba2983ca56aef9ee524af516e9922a22efdd86c8cbe1d7139c3a5f45c8d675ae33dd748b86ca6ee2ed32a68d369ba8baccbb5756b886c5bbfb3e3afcd1a1d45d66e8b54534d6aee29f0dba9c87229f39114d02cba070ea9adf09a0597ab703d54a52da7c8d6657c203d4caf33085ac2ba8ed7d92aaca9a8b95e0f55b7f6971a0c04d744184b5dfebba355c055781c5b9b7998ae363542b8f0a98a6eb66467a9f4e955229e6ba57299067ac269f5f9182d3d965b097ea97df6137ae69aefb4eb6d00a18a53bb9ed50935de711f98f4e4236167a54365253059ac1f07)
(br 117
(pk 9 24 0x1aea7f47dd068d7895159c3997f02c3c62fe9f69753106472f2ba25c517d12f7cb79960baa592fb508e5edd0b2010f4ba0ddf1294dfd2d91f99065ff035be763f6019f7cf3d0697f2f16ab93e128865e375b86f86f95c1146b3a559a27f1b30306f089785e88a75b86fea8afb700c8d3369a792f167aa3551cbd56360dcf8252a531cea7cf19f4c9f39051fb0728d6700fcc979f7f602bf671d84afc99e461b6bab577c67f58cf061dbee541b9f36ffd19c4bfb3fda9ab8a4479ad4b698b16c55edb99e9f0494daea553cf3616a92fe33f0bcc6fb9e674babb34a69535f508ca516a5cf5330794e5eb33be3677d7c0a8377cb230cbd6aefbad2afb0b02f3ce791ea9c0c1e97822e9cdd559725aa0d59a552eae06cae8a2b9883766db94d9a2c9ac7ce9f78c2a673c2d61526af53cfed9cf3e891ab777872358733e0a354dfee96a1e3683e6641a9801ea59a966bb3354ecc2a5128d93ffd1f72f4a83699a31c80667b4d3e534f87)
(br 98
(pk 0 0 0x0)
(br 109
(br 112
(pk 9 27 0xcee7b48b229ae3052fb896745431be314bbed5d5ba5453a308b41912efabaa88d8afb189160b75b7f77c4ae4afdc62cb4a12982f87a1b48b252baceee7bec8d7e165a5f7087badf5f9be0d34e4252ce11a2aa25512a076acbdc4b34a64bcc4081e02671b7f407e1ad22e3177dbfaadf69706c835f2cd555a1e235597c4b7dc648b97df72a07a0c5753eb1f20b7db54de464297376fc7d30af91748c204b20957f9e71b9e25f06a5225539f660acf761f2f7bb5be5be56fb86c1416e4bbe05f652b9e7d91f59572aab2feb8c387746674a9f566234cb68c5cf56bfad3ed054952eeb43cce56815f977df0b2360865a0d7987b4aad43afe5e01e85e51976ae4a91afca61575a9c315691e4ce784a8cbe57c519c8d7e5f4af115dcf3ba548d5bed2b555fdd9)
(pk 8 29 0x8accba999a479e4225fcf061516b640483e3133772ff7c3ba2fda10f3c5bc910f592297a310adf224b571a2d3b7e20c8ddc77489129d75a2f342945eba5fad84b0f14a978af64c1f3346834f3fa06f7d066d70d9a3103f6e7f2d32f8ae861646c5d715503c9ea62cfbf761afe8a4253f699165cf4188b7d2bdf6d297f55a765e0b8f7dbbc84397b759d368d66897edd3d2a22c9ff89189fcf6ece7311549fd4c558abe78b5df569f6f5a4830b295d63ba137406bd9cb64653f32d5c5e653129b7fa2b5e4fa3cd5b9e6257e5f2fdef6a972d5b16933524b54f230f0a7988bab4c92fb516957f6cd7f48c0a9ed53decc25ccd17718069587))
(br 112
(pk 6 20 0x6ea2eeb760d3967aae31d7239a48b3cbb421d0a2089d788be14f7792ecb35f7f4ed57244ae876a919c8ae3b5144b7f46267b352aad7101552ed4d33)
(pk 9 34 0x1f6a6b6e52a0cf7af5aaaca7441b497cd5eed6ad49fc0612db48a22d6ed3d2cd9c3a45235696caae37f55ccf1d75a2967391495e662bda712b3442670abdda58a832bcd8727567876ba0f1d7baade22bbc8391496d6aa25f2b4758a3d8375aac8acd71369f6aa2d5547daa845d4eee7baddf73b140f569b5ed0e9dc3eeafdd5a4a2af259fc94d1344aa4a50ed55295cf41a228a045819f625a11177f1228a22b03093ed96ab5f0740f45076b426811094bc8ed3875a2956a606445da113da268f25925c9674551fc92f743dc8424a4b4517826b864396b8517981d459c338e787360528668d597dcd536771644397f7a52bac1f2130eb547d92ccbd5145edfc145e3d554445930375a5fe74e1a426d575810969d303374223de75e47188a072a8744b12d4488b5488d44aa4bf811c3550f8367237f50e9fc2939148e66cabea4dea94adb916e2b614ee98a03e8805ad07b9efb47dc6791551bb775b3bfa33a575d03a1ec50aa0c0a28a2ee3757f5df294cf69b4a1dcf73a6d1f4535d449d7da46e68af66e8a99aa67846ea9099fa94c1f0389569c621dcd8be13ababeeb33e07ea0f4d94d5c57f512dc45b9fca294845cd91bb)))))))
(br 117
(br 159
(pk 9 24 0x156ec6e0b8dedd338f902476ba7a2bcdeb307b151960c18d105de9bb2f2d42dcf1198286ab10cf92d11cf8370bbb977ae94a3b9dae0576234379895e93d3e8d6dd18ba7fcf6246bb8a7dd03fcc2ce094a6708c09f6df6bb6a3cd1f3d48a486ef8b2471adcf16abfecbfeb20c04edaac71e639598dabcf4123bfb4abbb6dca6674341b9c6b8bac50e8d64505bac3f9dddd612363bede7cf2ef5d009e9b2b96727d1b5d2cc6c0933e298fce0df99cea6fb1bd8a308167236baf329edc461b469765e3d2a9dc62cbdac8d8059cfb3906d62d7486efa7f531c8c0b297dbd6c896d743a23eb10cdfcf13cb346eb16adf37b1daea3e1d7717f76d977caaeb233bf50a71a8375608c4cf6c896553b4dad77863e9c93e2596422bd375c35a96270383295ae9bceab5d90491ce7fd9ce3aeb77c22fd9c9df3b94a258e41f3e48e35d8258b65ce522d7d9641ecf8b)
(br 175
(pk 9 29 0x17d3ebb63bcc04b67392fcd3d6c824bb493563e9f762017734f5d13fa5fdae9bad574944361739f1af37f201fe8aa536a9bcb10eb02ce17f4cecb10b83a6b19db51f2d802cf843639dfccbfba9739ebb06dfc9bfec36cfb0a3ef5747236f9acd72d3544faf6abd768c7d95fd7763775d231f7fa5f981cf8225df3c1b6bbdd14c72e7c68d3eb459488fcd8e5d1152f33bbaf36a9e7fd47c7db37dab93c6063039797c6b2beede62f813e8c0c09e79ddae916358b5e65d2d8046c55e98c4fa2e86d1b6b5c75ddd447d1f71e7c1b4609fd7d9c367df9a5e47dd14ffa174fa8fab8fa1b11aba7821cbd077e015f1747bb20da3e8d1ac70a69e67ee824eea1f5d0eddd3ba8f9e4bc095f175ed368e48d512b8d6bbb4e63837dd1cabc12535b689beab56bed9174552bafb77c4b2c4aed74dac2310e911391ecfb9e089dddd2285597973b2c7223a66c9c82476c210f59e792ffb3bb2e73f164475d30ab907df677f4e7957cc33f3e3429cbd3cbb47b703d090197dfb08bf9785a1759bed194d2ae7bbeeb0065e35b751a4694f5d2b88c051be6c3)
(br 183
(pk 8 30 0x16ff75e8173d7e5775bb1232fc8fbce73d73c2c089dfdf73c098ce723176952c4a81237c92e23ebb5009a919dcfeebfa3133de646c0c618c37a3677c437b3e15c22e79daec0173d5dde54b3e5760da94d6026eebbe953630e3cc570204dd66f65859d6017ae7e2c8d944e7aeae97e5d30c392791d96f3611ad4a013433be061c458d9aea1ceceb296d6a2059de8d8472293ad70277fadcf051976719dd6d2b9e97bb3be7a2c91a2c6ba0bebb51a6ce15aef65ec7bf0a48b4bbb8dbe85286492b9f684dfd39c2de92e7bcf33c531a618c53eadca962d0a9bce7a98f7bc0bbf5d98b3bf598b774c36bafe94de62c91cbe6f1697ea5026e7be4f33b3ce5479a1c38a5b59d)
(pk 8 27 0x18b16906338ce594fa94abadcf2ccec8380e73c4b0e8f8ba014a8b54c9f978776766b9e6f57a5e534abacd646ad9e68735d97accfa2cb546cc3ee85aefb1daeabd85ce6f7583d2a2e90e3ecbc6c9e164ec67e792aa60db0de6c0c0491defb9fdd52c58ec27812f9dd6757bd5d362b4e8f83bae9e8e443e7a34c0d0f8e1dca98e4357bacf52a3962c76b61101ef8b4121557a55d67a0f61174bee78c33b3b8d6f31c96d2f37823510878b6b2978b6ec671b120d1c09dd5b73ceff5aec6948b17413ddb7d69dd8ab92fef1ed369be1b27f174724f303668af76ec4c3616b2d5bf))))
(br 125
(pk 8 23 0x7a12528aea1ceec1b5d53714f25ffaceb3913d548df33cdaeb2ddd48b9e7d69452379c3034f128ecaee76948bed04bdf69ee38b2905cf35a1b461d6a6e3aee692e4f2bb9dc708aeda1e7ac9f36419acd2ad4d94d7eab010f181825d47ec35e907a5e095a81734b16b5533a95d14e5e7d9ac1ee9cd2cbadfbf2ce1c4bfdb162bf62e2b7c17f7cead2a42534e2d2f14fa9a44d18b4dc4fbb33653f34d52fcd6797d13c05d71a9bbb)
(br 121
(br 108
(br 210
(pk 9 32 0x17e00df85acd96521d02cc1ef879625fd6572575d8a69a56b98197d667c8ddaa7d7ad32465e5fd44c72c97ed7f3beee95d3596c40f6f3ba91699625762bbe97a9aa502facc7e7854b64d5a095aeb22c916615700e3a0ceea94e1b03762e2bb6aae45752f1bfb9225a23c7c473a7f760accdecb2bdef8e373d2f8b43911e44818b4d7f69a92446e6f6bab114b2f1bcd7f2c8b5f72f8dcdfd6e7da72fd2257278b46e5365179b175ae6f545661115cf5cec9acca565981917f09fee6e31237538aa5a0deadf4a8b6ee252f7cec67c0b913fe4b24773c571697c9fd667d2078e1512557297ba9902e97b1cc10b14a53dbe04c53aa5962b5017d5f3b1497d78175f2dfef8dcec41777db76294e7d4fd969df6b5156a4114bc2edbb887bf6e707d6b8e7deba314aaed9d0d45f8edd38af9c0d6a6f4bca45a9f1baae0c2c53a04725f0939e059f3f6095a97cb13bd7855fb6bae79ba5f02fddeb1ddd6526bfb5d57bed4c68b655e395ab5d05d3c6f1ea797ca6b751f73bbaaf3b17755c3d5fd645fcff7e2bbafbfd4f7418175e3dc579b2d82978a74f824a60b57a93ecb27da38a79eea75f7cd118efb7a1fc5aecfe9962a5e7d5ab04591ba0ddf5f91f9ccfebe73cbe831b87e9)
(pk 9 30 0x2ca5ee88b26c52ff65d6d26f5987d837b9cf222d774a759b1cde0952807dc59007b5cab5683034fce5f20d158af404acd562d3783eb7cc0cbeeb5c72e77d94e3d795e15fedeb14bf7e589eefb2f8e4f7abeb0b491c77de10b92965a29577e6eb15eb3f95681b0abf5d0f45957badb729fdb3fb15ac9aca13e94a8310e12ff7c35cf47a1a74f9031babdd7a5dc0b23e2ca169bb1ee7a52a5e5f05d56ee6f639da588ddeb6141aef9e162c7e798ef777e0d2f2f85aeef8117d5e4181bf20fac42bfd93af5db50f58fce4f813f673f3cee7dec97db7ab3eed4bb5892fe6ee13efba62f598eeeeba4bd3ddf309dde7964ee8b5570602f064bd09bd9590276e371687f016aabde03825e8ddb7026c35605d7cdbdf9d6bf5b1404f9cebd747b5e115eb3501cdad74c52c97dce58ad409825a24bcbfb205c5568b65a6c56ddce2d298dc9eaf5fb5d2bf7c0b9efd81ea0f))
(pk 9 33 0x236693b2f3b94a37d5e05ad84aaeb2d8e535a430de5efb2d2fd3f9a6d457453250ee042ad971237b52409ef9a59525f5630bba28ad021e56eba6909ffbe835fa755652884088f5d7b5ac955d09a8a4bc95a53784b8d1185c9d5b1f66fb4a37b529ab4c0fbcab115df2a8160b4b5d34c3d2a7a46137ba2e6b51a45668949fd22eeba223ef699b6cc5cc88efa4d55c8517451f27f423b9bee269d29f7df77477539f0d521bf27f297bb1d0c5745fd269b50dfcd559ee41d78b4a42ad75b2a648be863f69513faab32b7eca7d617f5a5f0163ea93faada57db35a7a8ec4afd6596a8ad7546e526b2dd7db79d659cff3c12eabda591f6c7756abacdfef8d2a6eb3036b213425a5e9fcafefbec436a7d8f89e951e812b75d25e595a91bbe256175c6dd9f66ba8abb3ebda6d4fbad69d5c169f4c7459bd7e377a3d0956b2940496855dd48b4ba8dd2a9e3d551edd94d7698fcf078de4f46c24e90bed77d675af84f7b3e724e89655f3))
(br 113
(br 108
(pk 9 29 0x7916a169114df2162ff960d4fe42ae35b2e39688e6fb99751569b4eee95a6d536f2e0895c2177ddcdd1d8b5a645de48c39a484ae884943574fb895a6d2bbd22c0c7be9a68d7f63bbeeb6dcd8a5e05d0f53dc5a910b4d1639e922a7527cbbcbe21b50ab9a6b0b41e5f1ad6bac8f69a23c38525f77cd88b5dacabc9fc59557599aef9e523513dd4fa8eff754d21606970208e4b096c0d4e454b80f23e94bcebd5d14e0447295511d4cefd59e40a52985e6878a783375cf7588f8e1173749acab5818a9656e93e5d6efd3429e457cd65e40b571512b859b146b59535d6ab0297ee87a2ba9d8e52165a43b5fc2914b51789fc8a122ff5812d7f15d4c5f6c45bdd4bce7cbf5433aa9a059082ee258a5e3340aa2ef762e22576b9625397e16b56b9ea4a6a1951624ad72bf94d912b981a5ecc0958960ad5b2c50494a02b3f73b13afaab82cbe472bf8b3c70a96f57d8a42c10eef582cbd22fbe4b117ed46b349d82d77bd48ea47c9ebafbcef3d2d7acaed2556398ebf2e59ba8b27bdf1dc978b22d705dbf8247f36f95cec42de8ec0beb298a5b13ddf212cd6b525c17ea5be84bf5605968a421e94787fb)
(pk 7 29 0x1186ce786e897c8a1cbbf22d516c2d5102d16156364596c8cbef75d7588c088ad7715063d554eb883cbdd748cb6ae3c8f2aee2021e1c9d61e5511ab9ac52fb7c8458d2b8d647a445bbe1ca32fabd560b2bbad8a8320d8bfd4e95407a81eeb53116a68d6d653b0e217b40b3929a74e18e79c39c26ca2a8b17f2f8ae981894ed2d83dd75a22d1ad741e12d5af4ed2afacbfdeb3))
(pk 9 28 0x19c97accef88a8b73c8c6f99a62feab53e6d5db8a111e1cd61e52f42d750f5ba5c3ca1bf12e2d2366ab74aadf5f9e4d6e0697fd92f20eb7d20dcd657078ce979dd6f94ea5a446ad46adf25ece571e54e8607a5f4d1e4252e6123e71196f8d6ce22d0a55fd5f95fec7d4beba75d9885ba694cf764b15ad2477596a850657109659e74976bab625e85cf4ba54bbeb696baa64f12adf27f74ed650c175a9bd2e97b64122d3741f2901136255c0719ddc17488c53ee3f66883e6ebd164fb95614183c024bde96a1ebf1bfac6f135ae92fbb25f4d0dcf5df253bef712b86e29f568b2c2459150df6849107c39d12d38b549224ab37d9666e5a7134424fd64b4e97ab8597697adf164f52a134aea69df77759766bd27d948dc2a2d6177c8edbb8687174592fa5da5b2d74625356a541eeb5b55)))))))
(br 159
(br 91
(br 121
(br 108
(br 102
(pk 6 16 0xad374f4ab41cbc5d0b6d472c76c873df1ee91b235fab49ef3c7d41f38de8fa0d6b6662f3c259fc3fa5eb57dbbe2d63b26d2d92c803ac8edf683b3412818373da7acaf206bf690f)
(pk 9 23 0x418a77a978b2ff0279e6940dd675ec9b2a53dcb5c707c7bac9ae89d1c5a3d521a3cfa4c1293d6c8b47aa70ba68e931dbc97a386eebbd79a7b9b5b216be3b4bac8366f0f9e638a7decf2c52e263a2a5f7e3b881f3d067af74bc8a4f638afe526ea0faef535d419cf1394a12b10763d2d375660be5878127935ecfb2969c5a7a883e77dab2afdba7fbe917a0ddf6505de6b565645959b1548f4b452651eb3e40705e117fb8b41eeb3f2b5ee251dbfc3b3f538170c9a94fede3b381be43f53bba2a5e381fe629ff6065f9a5b91fbab2b21eca43f799685b2f56b88a9f03fd56653bbe6f838407cd452fe7ca55a53aac5ad979bac1e8e7516b283d9aef949eeb2047cbabdceb3d07fbed23b651e4debb53be5a652c81714f7f75b679e5a89c1f52acc7a9f32b3d54fd88ecae741ab455c1a920f8e42d683965ee6580b1cb4537e41896af229d54afca6f7ef906b3e27ba5ee7b8914fc2539ea6c7175df657127f164cafa68e914ed2012d639df4fe7d0f3be3eabfab1c7770f48721643a8b4bd8e9445ff7cd570d1f41e0d2fd29c3290f6b2aa6c80b283c2c9dd8375b591f869d7e97cee1))
(br 113
(pk 2 1 0x46b5d)
(br 105
(pk 9 27 0xf6b780f5ab59d61e57f6ba3f3b43ac23ead9b45367b2984fb1a08beb48b3e84d6523ad6ac7dbb348035a77e35f4d2ad71e81f5a6f57f35d01fe9abeae8397dca253f93867d017dad4ed66b5d128fd94da0f9ed0129a2ea2aa5592f3f657b551369184d5d9f74a36f5ad2a78fa53e89a4b6e8b4acd2983e7bdf87455f695a9ea8a5fb636dfd3911e51f6b583dae9b453aed56d74047e7741a5ee7b4a77e34e7a0ddf5aa9e10e9da70d9e4f838efb348bab2a37e46d2769ebed48eb394bda594a6c98ebbbe79d6ca3945fc3b6ede87d45d6b0e99e2b5ead69df658d311e954050385383c26f237be467d33d7637f3ca4610fe181e7e4bdda2a9647a623784af586b52445b4b9e1d56b6da535d248741e4feaa63f0c5b34a9e34e887c495211f7c8bfb092aade2a9251b2f279a965da5e9227dbe52b146f96c3a275a9aee3dff1)
(br 110
(pk 7 28 0x5df026f62b05f6c737411f7779a6b5b6e75a89dd4ee156eddf30a48b4ee2bf2e983092eb8582d912e0e2bc3db2cac77bbedaea9c27cbd4a01e9ec2047401adeb23ead3bb2d990775b296c7fcf1865e8a00a7b0bad5ae7c6b8673d06779f)
(br 87
(pk 6 32 0xa56a5b294de2d454f6bae765079b585ac8c45bbb73d1bde2c8751f24b8645b4a13572396aa7cbbff9)
(br 180
(pk 4 8 0x55a7e5eab4f2d895662c9f48b)
(br 80
(pk 6 16 0x1dd18eefe6ff8a37a41ed4717bf6fb08bb8b51bdad384a536e597589ec1d7408ad88f86257fcb9ee7)
(pk 9 41 0x97a353e3107b092f1aabf0c4b65e469bf9eb50e518ec921ecbe7c37e0c2e52fcd4a22d5a9f51b1f36f662373df60b669660f7646f10db8d0491a7f2d8ec1e8f9daf688cebdbc714e9e97bbab515feccfa09c9448e34fa57dd828bcec1e23e714aeb0236c45eb5b96f6e9c566eb2529a59dd9f62d63d759d6aae27d079db8bf89e27c0e2bae74bddd3b41f945510f79c1eaf5ffbba9e81e72e255efea78ec166f2a369c6bbb76064198ef55e3b73eec8ddd47c29d3fad8f92beef591dcbf490d4bf2afb4b95367c25da87452b6f6659a348cf55e0d788debb250083daeb2cee27231dad4deb3eb1d69fd1ceb12c8c5778608edda6beea847d55e0f41bfe45d11dd96bec1f755acb9e461341ab874d1f525662d6dad53b86b45593e35cf5a94a0f41894c0cadee91a2559c1c1646dfaa216e941be9ebf1c95d4fa9031bbc2557f53e81c2c92d936099e7adb6ba77045c5c320e9ef70ef7c0b905d11ad63a1bab897f6adc32d91ab5bd2bf0874adeb04fef53c08c5663d41cfb34d77da236d714587d11c72db6dd0dcf0460e1d33dc45748b139dc4bfbd3c45f77a20e5fd77a357616bdbf69582118d57a4635cb11284b058ec9bdb5a8b11f58d2bd239f097bee7e9))))))))
(br 117
(br 163
(pk 9 24 0xab471bb645a0fc275e9aac67f598faca3bc9aa13168103d818513a8dca5ce9f778b5dfb30b3d36eeba139a60120f4d9f345a6ab030df58b1fcc23be45a10d1ca5fedd5280ea3ff8d6ef0db2d34145671f01e8e5227609146ee71699d3e4f0f67275fd8e9fbee711fa8e5f62dbb3d14eea0f804d671d1df67c9e803ac969b267949b86ef5638f963b2da8b5c8e457d9ac85c6e05dee09acdc997a70dccb66612777df6ef62a7c727b6e577d68c7aff95e4d1bb9cab433d39c7b4f9cf765db29141ea447464691f99c0fef9e08f06e727307be1b3bfb2bf2fb2900bbfe62d14a35cba72c8469fa81009399635763f09d49d4f97a3e5b647fb1ebfae73700b144547291bda8ce590d1ea8c3734f289e478abb0df9c3722f0dd48051c372cbfb7e011b8786e75025b2f)
(br 175
(pk 9 29 0x876522d56eafd74145e60255ad57bff6b28e5ed3c01672d7ff29df23c7c43390ba02d76ec699bd7b0594c6b80eba126bb8e77fecf4ff0e8cbfebd986bde6eb3acd69f5c95e12762a5836a65fb3fdbd76db96a8c9dcc11b168126e04b7aecb9eb0279b59752b2ec53e77300ea1374e8c83e04714927637b32ed9972b2fb291f25a57b7f7ccabf7a14eb536eb7377cc7eb97b56665c261d55788b4f06e7c02ded32beec2e8d1916b96236212ab469cee22f0ba35509b9cdd0b5ed4024e29c50b44ece13b6efdd39764667739cf6b7b31433c083ebf6557a7ca51be43e6afec03aeb1c8e345d8afd7b2403994b5c2c8cb78163cda2911a2aab37f4922aaed3ecacc0775ae05d883f43ca08a92bbc105d1d7b3bacbce27d0dd114d003a29bdce4e16b84e04f4ec5bc6feb5efe0e5e0a4259c8de71398f95e61bfd997acbb4339d14ab3f2311b78472fe034e12cefb738f7cf)
(br 73
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 164
(pk 3 5 0x1bd18bae788fed7b)
(br 179
(pk 6 22 0x206776f7cb45e3970315d29a7f695d89f51f0e8e5a2f77616b0b3d6b952d7e539eaf6e9db6477dbcc1f)
(pk 9 26 0x1ac8945fbe481b78ab05bb1830f654b2066e83e8d979a66f2e86fbfbb02f5d09d1984f9ee86597c18781e5a87ef64197e46de6e4bc47a7f61a37e371294ac129d7b07de88fcf32b20442e379de4ad17952d4265da314e9ba61ba54b29cbc1112bfc8250dec0d6fa51d31f8900e8ef90d8cacb7f622cc4ade7cbd5d1f2c0cd7f68bc7eb92b737566657ce99178ef4721b2a7dcf1ad760f2377dff2ec5dd27f59bebec0df2cbcdd3fc8e5df6b2a136ba25f66ded32cfba08bed736a2186c379f7a3e4819a5379f4110f645238ef4807bf315de7746b9979ebecb333e995d3291abdf62746f98bf4779ad5f6efdec8337378d6c53b9e80a32947ace4bd256f8fc672333daef98374599dc3379c897f6b9f258ad47cd9aedc3174df5611c19ebcd76390f2cef65bea68df27b09f26f5d9623451f7d7e55836ca72b341b860df98748b468fbdd3108b468d2957e6f6564923119d1abb97bed7b47195fd5f8ed4d12aecef06ef87e9454c5dbd617d91f3c1c83cdebb7389c6f7ebd9dfaf329160d5a54607e0874bfe6a5514dddae92f3e582ca40cd892f02f467e799497b3af6250e9ced114c7b219188e8b1899ebb2dfd297b100e657ae7c1e9ffa9)))))))
(br 77
(pk 0 0 0x0)
(br 113
(br 108
(pk 9 25 0x1fe3d2763ba9dcd9eb11c2d0e5f735cf0592fa8b1c37e9ccdf73dd4e7f94fa4ff60613b4bba6063743baddf3d7b81753ba773fbc1d4bf6c526ce6bfcb1d6473cff529d37dacb6cc0d5a139609a75f3d7b2294e7eca04a3459025e8b48a613529d6bc091b85b1c1dd64455263a1c7aa70bc97a1f9c35879510e9145ac11b8d6d64e186e3adb8596d0d9140fd641d57b1c5a8b550abfe522d6b22684a8d234754ceed6e652a3eea714951379d11ca5ef69f34eb3d239bfb293bbe771db1c97f299dc5d2286d5eeeb1d2f23f53aeb2c0c37293dc4def0aa6eb329ed8119a56bf57b817d22a58f46f426f76bae7bbda48ebda9168a5d63f3d73dd4d8c3b1fed3a1d5eea24516bdc1e5395fc14453ff3f3a8ff55d1fe43e1bbd52887ed577b114b0ac8835285ad1c4a3ad099d8fb89a5448ed322c5a144a707351ff373deb7638ea16eb7feb23fd4eba2a2a4a7ef79)
(br 109
(pk 5 15 0x459e9942c044efb5351aef83e4611c2d62d1ffb88fd63745a0b2d949b84d16f59)
(br 105
(pk 8 26 0x157df41b9e47154fcefa32491b6622cdc6ee538875df2ab9ceeab60808ca3f349243db2c8ea272370db96346db3017a25ef77f11a3873cf1b46f06546f656b4bbed28ba7f93f97badf65836aabd97b4591f5d52009e8fdc536ad5be56ad91a92ab1c6e1e59b48dc1eb7dd881eaae7b2f5837475688eaa491554ecacbb163b4b5dd50edd6c703f66ab48b6c8f513c94e64d0768ba69fc925babd8b5eb370cdeba899e5275bb9eb6ead0ebfc99445f175e947583d964e5547f9296b31a2355a84c17ee3699356c21e508e373d5eea2f7466c59592b5d8e6bfbb111e9baa46a2302efbacb50b7d89276297f260a9deebd9ff506e65521ee7ba9d63aa63fa8d22c7e2de50d91d19da59cbc76ab6a9542c9c9df2946e1e6b2f71d82c4b8e70d4ca696caa5307b1f5d87)
(pk 9 28 0x16d820b14a387e5ac70f75a35d48b02c8b1acaa9d75b684316b05485129f5d0a551ea136b70371af6b7f558d6537582d5a6e117948f5931faf55f6a137742d2ba12f0dfd03d94d62951606fac8ab675b2b5d1d89dce3d75cd83e1da503c8f59117bf807eb7372b5c3d85cafe7585af4fccba4438d95fd22d2997aca355ebd915f63fef8f41bef96c6e1afac8b2bfbed1a1635d16918a6d6e22d6de94a0f1ac6c5b3f11ddad2915491a32a2daa6796c8d2da91b1161646f7d9a4529b69ded07995244a1bff5a508b4ddb1f92c22da48e2e895aebbe653d8729bee7772cf70b6a94deb35d75ad8d89c12055d43d37be1eaf228fd5412e35ac8ca473ba96394a32a9295ba0f1ac53ac86beb1b6ba457903de7fb2390cb607ea92c87eb23519d6574eb2941ed51b096f23af3aad691aeb9d39))))
(br 73
(pk 0 0 0x0)
(br 88
(pk 2 1 0x3f4a6b)
(br 109
(br 124
(pk 9 34 0xfe83d7b0b014f1b9bc27b4a2aeca6832d2f60b8f65f7e27651f3df3b5c8a9d2da1d827920c09646b14d76621dcf65efb298944eef8b33edb0d307769f0a22ba1374cd345b862ede83c6b7b4fa2ba7706ae18953e3716426af627ad34c3687ddf587ab5b09a9af69ddceeeb2cb67943bec6f89d8276824f4458b2dad7404d362fbb1e83d3c0fca25fcbcbbab0a722f2aad945ff2eeb050e273d1bea6b2cb6fb016bbc300f445a4eedbb041a9dba637d2fcd5314fadb6ad34aec1e8748b04deeb40e53251044597f46b2eeb4fffc34bbc1ab46bbb75edea323d70f046d58877d3d97d906128b7ad70220c979c57b9c3ca76081e0503b5d37b447a0f20ed42e2338728257b59afb228b76ebdb65ceca9d36b5d1ee9458eecad65f66eaf73e57b86ad65d2acc169228d62d128260ccaee876caf6e72c8e783271eea57b69175949eff5d8831c3ff12e6b9f0aed3fa607eb23f22fbe2fd0ed8aecd3d1789df63f69eb359db67)
(pk 9 31 0x3ba2577d06eeffa1d3202f68c52f12d456630d9b15fd1880b4b684b790c4f2b35efac67189be66964e28d5abf328e19ed46d3ff5fab4ca4b6ff84120d5ce56eba7a38a37b5115ad73dcd6da38e9929d607c6e53ee14ffe8e74f0ebf21d7fac9dd7a12ef60143b05c4b2ce09a6b271387a7fefb4d8b6a2699897b257f4da47a5163039f09cf25691ed50ed27a3d9f189a7ac67d76743d239aedec5904a378373da57b3ebacd64bc3d32d659db6314f95f3646fea28c27d5ec5956b6a5895ed7956b483575b8c699ab3bb17b0cee2ad7f5b73f9ff45a9a4574e2da89512a35a67165cf6f3feed0e545fe338465e70c94a8b4eb24d3ce87d14dedff287458c4112285116894ae99abb993f3dca5d88b2bd9eb9e2d54859b365bacd3f73df9e7ad2776f6fb6700afe5e34c26a2d18ab3734b4cf2a4942519e5eb3568786797b593f1bd9b7609b0efeb6eb7234c395aea7d6c6986e6b15d6da6d3a8d6b23f55a7c5b942d9786fa4c35a772db9c12d7576a64f))
(pk 7 21 0x3c3173c8ccead6d9ac67ca277face7d986b5381ee7badcf0e70c735659cd93cb6650dc1ed2ad5559a98eaa67e1b59e370b267aab378ed06754f3275a0b0ebbe01f695aa500b397e7acadc71664fcaad08efde966ce56aa95aa70e0dd18ba475ab1d5a3170c3beb3934f4a2cef99c67b375a347eab99))))))))
(br 121
(pk 9 24 0x1361644f67b8a6f541d45e89baea8e22cbc97c69de465a747acc2ff93f31dd1ff4fb0a3894b699a75516b23f4bf4a57a7cee27657529506d747ea60ffbd8e1d5cda731c8dd63e60c27695729f8b87f2f374f5d60ef30fc1e76b966ec0891994b20eb741eb4e018fdee7a2775e90de107ffd1f7374c9ba83d72173579a9768a5dda7779d6b68e3fe79667f8062dbd296344a2ba237fd36db8949cde0f611765baa9f27d69dd2b6e5d16a9976e4f379abdf1fa0e16cfb09d66f24ff9c9074d9d754a6ef0dfd41f138345a52d68270bb81858ea9fca56577ddec51695a1769c83e940b8f9d5e88234f87bd1ab45a110727babff26a9aa4e2d62835d3bacee0f823a4eb64c1e529dcd3df169747ff12552aba4fe6f3e536bbb7c77eed5eca998ab1a73743f089149f2d759fea561753bfb88d7fc8a273fe7caa2aa991ad693e5abbc73fd366dd15331c899e9a88168d7a84e3a69ad3895311bdc1680e2e91c1790c126d41c7299b667ceb762286b1c5a1391aff8354b2fbf)
(br 109
(pk 9 28 0x1daf2f1d1d314a8348a7e5e6987c4707c9fe2e53c23baab2c9f20da55ee79783e5902ce9bbb9ecb1349f5b0b3aab30b200ce0611f73a2a960443e7c99359635fdba5bbf6ddb24602fe9dd366718a353e27f1ff12a8b0401c896d196aace5e46a674f8b2e246ad21a9574ffcd30fc065359a7eb49f27d1b04055e0f5f9eb4bdc02af657383cf5232f18b54b4bf4bd82d31bbdd96534f8b5172a9bfd6c3bcc0c50c05b25280c01e5712db803466179328220b287cadbcbccd466f77d172dbdd3d3a0072fd7405e564d7591a3759b2cd52d2cd14d3db8b71fb8927b38117fb4d545516bba8d77cde6c46980d148db7e22aa2e6dd1b9ed26709156111e48a81f4fcd3641d2f73caaa61650743bda97cf91a67016ba2e94a3f75918225319f6e9bad2700a2e6e846e496afcdd41c22610b2fd9cbfd25fbe4e887cbfeb25fcf03d06470e1bd1824168760b9e33812c8f35a6b)
(br 85
(pk 0 0 0x0)
(br 196
(pk 5 15 0x6f55366a9ac37e60b2d88ffe6f11f593cd4d72b4e48f440bdff5)
(br 98
(pk 5 19 0x7f94f533c9b4727abb072f9639ad5a9b4ccdd45c1badcce6c56f825ee91)
(br 117
(pk 8 26 0x338ca36e7ba200dcddbcfa894978754268f9ad6625e6ffe53009a6e52bbed1782e721d12897bfcefe2c825a66c56faa58dfcbfd1786c8d770e6391d2f878fb4aa688c3ee7acd5e6b2ef4c15d472661a4a2491ba5ed33eff8db9ff670e1b23e6b27f3addb085802ff2cf39ed886e476dcb16382c6b095be6f6e86e06efdbb72083466b2786d56e73ec0805d7d5bfb2a670e33c68466b0f9bddf8b92f25fd48ddf47c8e2c83ebf599bcb40d8246b53573d5d15dad3bcd6f895a5ade4406dfb9ddf559145ab32ce34cd3acd7d4b34bf593a78fa74358dab73391f5345c29f5d311d3356e1d47d177f25db744af9)
(pk 8 28 0x17ebb1d600cd5bb357fc928e9d3d56fd4ea46807fea89ab367f8d5ff8d2a896b322d35c53a68bceb69b8ffdd84b5bc38fe433edc4ffff0ee29d21d6ccb3f5a7697b85834d0ecfd53633a29a649ff1936cc9badda645170f9a6bb1b01fb88c43a0bb2edd0ef481d1f5692df307597d12341ae106fba335bbaa67678e74a3569bff22c92204d64741cea9fc917a68448f87c5db3644cf0e8e5feeed449164d13faec6f69c97d99fe2c62e4ad23f1196f99acbcb090fd12cdf23ab399a73eeadcd624d68ff3599caaa67f99ca8f53ca5ef75a7326a3ed23f16ccc87b9))))))))
(br 125
(pk 9 28 0x8d6ecc0b8afdf7940fb90e7a9403e1245f49f1d247155b82a64697fc5fe101553580f35c19ab5a7f9285539419b55ba65ce5b434e86cc510d5435c1ae4959f20fa86bcd008d90697ccab4759ac962adfab72da76ecf73ef2acc720f56cd88dd5fd5c83cdae72ab0895dd2d82a7d33451540322e48dd5100d5805fc9aa1608b8bed5b9153a996129b7e9e232a9387259aeffe34caeb234c21e500f760ef598555ed23368b647b90d7332ed3d1756e75ce8111bd11ad9ebf2042605332379b28dd35bec4e3927ca815fe500fd69d1ccf80a6b7f84479b299eb90440ab73693b2f2783c0fef86b25392fbca2f45ce69f231b0296348a2545df7945e040a36606467b4d6b91cb0c88dd45c4ad280b1a557d877fc86dfcffcd006ecd60d844bbadceb013a3768a01ef9766d0f1153c4f27ca256e534c5a1347d5baedf295284d5ba3eb9ea9d3fc9c4a088d11ac726d07a55fd27822e62d705cea377f07)
(br 117
(br 137
(pk 9 27 0x119a50d67af905228eafcff7f2ca7f9146e723fcc8b1c111feb97f59a1a834dae2ba4511d246e7747e392dd99f2dd3a2e67f8e4dd9f1dd35b28548f1f22b31708c36b70dd7fa60d6e7c8a5e470aa7c018d79792fb3343f234aebba0afad779369a5365e135f26de451f638bf2fc897e6eee9f2979191dba6dd951f678bf9123844fb2f8d64aff99d8efe433da317245b74539ecbd8802f97747ed17b1cd7f2bfafc1d6ea5e8b8691a35cf9d3a2f7273cce83532ec5b81a978d9a2f677749e4653adfa9bf8be17f282df90ae868be8ae70037f947ecddf23b74ca1aefcc5c1d76bffcbac5d8e6060b8fda50596c1afb535dd09a251bbfe05b3d1791705b91941add77c8df60f2493dbf8dd975b95b92fb91ccf816cb23a3ed363822d17835f7d11877f4ea348dd4d3ff37f0a477f265758dcb123854dffbe66d6e4f7397e4744f3ae6bd4191be4835343244ff05d30d9cf359193ca695ef27c4b7743ac77fca45df1f91456d311a7a751a59f3ab7115a68d051bbacbe4be7fbc258357b46e449151a7356e054611194e55435f983a4f73d4c67a44469eff7980c7aef4bc023ae73bbcf2c53eb92794278e536727)
(br 109
(pk 6 18 0x7a4bc1efeaf84bc9e4e73dfd403bd759cc4e4cd67bfff8dc4a31713e7c16e0d74d4d966fe5335810f50efc8594669cab9e9d)
(br 38
(pk 8 25 0x9f5d9b41eca998b24f167d515e6530be3bfe668444565359d4468228ffca635aefac464e03d2fe89b4dd45cc0d9a4f164113f0d6bb1644eca4f469b47e25775fe8fa7c20d0f34fe595d614a6ce4686c060f676bafe9b4629996c035d9d6347a365ccf859488d65500c37d135d67bac35ca8ce4e7fa549993d9e271646b5da7d197622b38ce9e733f9744032ed546d9f17e540b5b923e64fc686b678b99133de68e3e4a9aee68da5674406218d83c01a7847c5f334f8cd67ae5bfa2e5559b4aff94a9fc8221b18a7df66b1d12f0aa604339389e36dc82aecce6bafe4a7d4e60dca83ca52e414b23397d0697b294a15a3ff3b5c97b6875773e010bffe8d7627eb04c6ba3a274f8b2bb9d0ce019ff9a32cad9e3129aed3e4fce88c5919e5ebb07822adc28267ff58d7cf)
(pk 9 26 0x658046474d66188e815330451b2add255f233c5ceb17c6effcaacfa86c22b39ac044152acb3e566eeafa9a135a62cc7c7a35cbc91244ac6b6dc36cf176798ea5e35f57036fe14aab53426be52f431e6f9d31644ec765bfc11e884ad34bd4c23737ab4d8ecb5f08077d8807979ffe6eb294ff2fa5fa6250b5fc853fd541b0500e54ff0fe7fc74dd45ac3697acd9e4bc0a978b48e1ebb3585f7517f4c0e880797a553365be58fff27d8cebe2b558b48a999766b09af36596572054cc2cb3aeca61b1adfe47fbcd56373035ca9a8facdf6250a112e415962c99f5b9662c84a9eca744062265e05f373938598bd00e06c6bfe9ff8a8b89c59345191a6c82a2eeb3f922f2ab3696eccf7753361129d44ae7a98564e4f2446ce72cce835ffaac5ad359bec114e89d723fc8cbe314a814cca6344d6fb5cb0846a397c0f35b445973e8075d86fa201adc72e60529a74cf758f9ff1f2b15ca544a36b992f2e8e8cbd1d173a2fe4d77fe40a21ff8974c02590075d3d278b2957b584d4d116eeb70ce05fe35b0ab7ca69f3cea2746399f))))
(br 116
(pk 7 24 0x889d6ccaa7de529ff823f3ffe7afcff978949e31f2b69e61e019557ee3fe250d81e6b298da9e16680727a5ee72fb9eeb1fb8b2b1cb7fe0886c6b7d31caa8d29b6e6d2b689ffdd0d7853a9f0c7ff56eb7fcd9d32b9)
(br 77
(pk 2 2 0x744d6ff9)
(br 98
(pk 4 8 0x3299c6b696bbde7786aaa95)
(pk 9 31 0x17d065b0b26b59bfbde18b7415d446d38d0d6113df1c358e86b7ff13be553a8f966599aeb47f887a68f874113759dced75d52a5b5518555a6721b0d660ffc6ed996d5a0b3605225eed32ddd9de5575aecced74922b16a989b0a40ee2e6a1d4194d25ed2fb6b24711c0b6b8bed56396b21da8a18529bd59d6b5dfd1dfb72dc0b3a3ec05069d7f4284fb73aecbbcda75606cbf68d2be15010ea74aa1e1c7dd9cfbae91a8cb63d01ba26dcfcc7bb06c0ba2fee573b7f75bbeab2bf8d765b65f6e23f113766cfb415de46d741e25951122c8752ad2e7bdcebd51ca5e888363101cafeb64ca67695bee21d18a45540555fb31d1872bbb32cd767eef06cbfd135831358947ea6075542365554c7bf21a92b0b5802bfbf9d1cd3ed3f9a7288da66a7f18b8bfa3f830756c244e5544ffed5dd58144ffd1530daaa2ab4ba3221c852dbe87ed7403231ac626d5dbfa7f975b1d226737408d347367ffe61384e597b83577c1e46d752a2194a0f6ba460d47f5a6747c3a39699baea1b5da6c1129a785a23155667beba5bebff228063cecc4b2dbbb1abf3da01a34aa0a2d22810abaa7e59e13cd4cf329e99b78f9f53a12caa561cd6e1b5693d32cf))))))))))),
(br 161
(br 119
(br 120
(br 152
(pk 8 29 0x4b99a9e58ced21799cfa42b8f95da63f19a8b7457b5077f9e6797f8e949562ba0928ff27837f4dbb697fde714c9094bbce3ce831fa0eff2be1096e33a7fbbd9a412b857aabf2393ca653ad316d923f0754bfa3612a642afb4bd06570742aebfe3fdeb6b96c7e73e6932a415d5bec3b64afc171b7f66c2fdfa5c099f2d90a8ecb16691df6c13befe4d95c1a9d7bba8ed061b66b04ab15bb20c97a5dea32776109)
(br 162
(pk 7 20 0xdfc415f7b896238d82e19aa765ca4f2c60ac57086397e725dbc5f83b4cf745cf20ee2e5f5283ca8d33f25c2cdef720fd9a5085b6383d2cb2ed9a9e507217db9ce23f9515dbdee9b12ebc839a5063241a30725b69a931bd34cf24129c8d5a691d9f82a5618ff883aa7fab856c6296483fa1bf)
(br 166
(pk 8 22 0x1d4ac3fd28706dbc3f7537a1cf32a4ac6a1939777ab11c76ef4c9072b4bd6c3b4a89d768d51cc482f049588f5642d30f8776f521deac472b04a1dc51ae1136ee8a04e1de2794aa7585566b8af5a3f6334bfd933dc25926092eeee704b4d0fbf8c68c7712fd23356336a2e09738347ef719a9d919e597c4de4269520ff769baf0a49dbf8c657188fe29ab1bfe929c7eab2b379cf0e1dcabd)
(pk 9 32 0x2fc1ccf2b6c88c6c1abb61779163ab3dd395ed66a58a90e1788d4e3495e5b7fff1da83813af00b95ff82c9d1c5f41d6c993b7b8ebf95a67a2fecad2dbfd96f7ab06ddecd4d8c4fa0d12db2eafb119f96caef76484a0b0fffdd8b2d07524394ce8a4563f794bc0ca0e0bc1a0bb544ecb14b248b970cf839e68b451963ba3b923b4b91ca948355e66aeaf74bcf2de668a556771c9e55a1b954e84d2da6c172a5fdbfcff8741d9fc1a4af53f3ed15a52f05fa62325caca5044175297fb185687d4b4bfc53ce392361136ff23951d2b8aefc4111cac2b9b33d073937264222c1906fbc3f77df9ffd4ae2fd169b411492e794177b8a75144da92139c85ee0b9b5d51ff2248a0bd937795c82396301910fbefdd10f6ee8a6ac1f14a2dee992b9887697c3855a93f12bb1236aba82e1cc39041f2bed65fb6b6f08b7e5fcb958625783bd))))
(br 117
(pk 8 29 0x12e833d73b2c8d9356eff937b34f213badd391dfdfb95419eb9c3265d1895fb6f068532edac1ae7419e9bf264a9e4a5ce2766a14318b88d6ce723411b1288fde05ffc3c8eb083c1a46567542275ff2a3705604d1ca5f66484d48bfa6f229da6c5dd3d7f8c53a36ef20c399aea2b0afcdfe22f7aae5e613afec3bffd3335561540eaf1b99abcc62832d861f59bcaa2b952f95db721d04413ca9698941bff078759e324013fb36beb37ad38514d6e2ddd1619a71711e1ceb0d0552bd55e898aa64c19e814c223f5eb4612987944310c7ed14794bb3534a754522ecd55c2ba388e1cac6f42438cf3197dd87929028c32b8134775a22466ffb028792ac93361c0b2f3aa54ac6c85ded3799f92eef3efcd0e427df54eb094bfc627a8b)
(br 105
(br 163
(pk 8 31 0x1199fd62b0d936c969188bef464b6237d76dfd820b41ed6ab2ac0b83e76c84aaa11f9e5446952a99e1b7138d6b7f0582f6c88de98cc906ba33b64c542311fac622c7ab4ed6cfec156b2d56d9739cee9e54c61725447556f0fb7611e572d48b7d188cad06ab188893b3794e11bcaa95f7116824ab2c8c7cbbc8ea43aad3247f7e4191cbc55bd714cb0813608ba830a91cd3ce5bfd475a3fb8f65f13)
(br 171
(pk 7 21 0x361e62e9a539b501c2ff10daa8369feb1be0ec4c5b209db3630bfce59131f2aa0f0fe2f8a8df65ab754159514baa547b17c7156aff795caa33f55d456c5dd845ab875e43183b8554c2829515de47ce5ab42e5dab4360b827559544d92175a4827923a12bc5f7a1b7782cde05d589c2b2f0cf57cd9e584360f12a3)
(pk 9 27 0xc183ea0b77aecefa6bcaf5f613799261f73492f835d9bcddb2738a82a0f939e497cb0572f7572576997b9bc1aab4bbd0f34cc1b1992f73b2bc4be27d4be44c9c76dfc3b7a6f55e98ea8e1555996c65f739bca96539e6545f2df58c61e25f1abdccf5d86cde75a8bad18af0bb95f34db091959c5161fbb51da67a6488b3ac8b6d4a9c6b4819922b354d2f59922b7fccdf518bc569a75db051df447f71ded634808f169b260b91215488e58cd8cd99e1b5db0b16253ca098b01f1bb1be41e2e86c63ef55b05ce07c9cd3ee23f58c67ba675996f76b0258b6f03e5b9703ac7d508c916c978990b9c1e69830e6adee67cd88eaa17d6eb4f3eb05d23ad90bac81e2c362fb177679b6b03d9240deecb313abaf09a4be970a986ef0daed0495758c9097531bc8becb2520dbc3cbd20bcdee39714585b1db927cb641eab20653adf30375bd34d342113f0373903219ea65c979917ee7926e5cde619d6c9c9a9)))
(br 93
(pk 9 23 0x6f1dbedce273efcdd47e335ad4bc79c1bb105d0916484d2af40542fb058add59af35d97c2a95eb03e0a83213b53eeb6133c97959161d0db8ce9199abb1599aa0c6e7a43130190aea66aec4ae8227e0dd67a0b57a548b052375545ce151b4120892f2a1d65958561e3f19aab857e6ef633bc3966a3ac96b5ce116b68256ffcbcd5bb4c08b6e20aaa226499e9f0235a5df78874cef6d09764adbec8a45bdfcc45f3989a67e45c6c75ba915ce7242458fcde08bbc427a37f597d075a1cb68de0db274c3693a7f760cb09da992db9caa9f22b0c9d56a650428f415ce618c4cf617122caa9d4fb34726d229bcebd31d0d70d795216590cbeea21e237779058d49c4775f1b8975f52066ac5f0176f94ddb4c2e904575a6f15c31adef1055ac30ad8c3c151bf50de6215270b77baa75bf8544ee73bb88bf5a05c31ea15413a8329f2b2ec6c1ca90a89ceeea57208fe1c8ad8e54af422b86d52141914fdee9cde4fb18acfbea43d6559b42b6397861a975324c63789839552144c893695c561b6699e7d1d38a3bf)
(br 174
(pk 5 13 0x82c5bdd82eb1f3691c56649bcfb970fcc9dad2f)
(pk 9 38 0xef14bae5c3bc5d0fc2895224b759054b3f9f2152fb54132a036a5a5647e45dab0260916eeb957164c861561724ff6b2b88f1f2a92e056ad34e1ecf92da7d1705e1fc0990cfe261572a8b824ae4718bdd9fc96ad6c9834e0d4be2dc1e4af1209541f6ad792e1fd172fbd0125f2ab565cdaaf1d86813061068e527e21f5f53eca5bc4aa261b3b595dd61b953f2afd9f7c9753dd30959a820615d5172f9f94954f46e0fb4df7a46252a0e7dc5d3ac969d21b4a0cfcf482eb0e1132a9baef4775829e8fdd65c1945d0e564b92aab06b490d84beeb67f05ee4b260f049ea5cfc2e21db41543d84373a12bea1d484b69c07e7f8f87ed2157a13a195f972742e692df4e01ebfb29b4e84a17186a5049b0bc0f16c4b9fc2a20f4e3f4d8e9d86474399e7c8ad1f7d2be4c05e829d14e7f1595c61bd74fd61f7575e8738bd8987def30c620cb16e35b7e106fc5391582eb9744c257a5fc39f6de66a2fe3e56831ea5f48973eefcdec5fd1357a0cf41761a9ad5065a45614699723e1569cbf4a959f7e683adcb2bc9722683af0b20fdc6e57df82b3a44eac6c5bc9bfb9792e5207df95ede377d98beb1ef9905a4bf2ea1))))))
(br 115
(br 117
(pk 9 33 0xae3d05dce4744d06031ea4847499f23734823b8064e97debacac7bb211c7b71ca8f53a36aba78ce668ceda8c6f96c6ee1159a7fed92f93cf2970a4e9b446f52a522a278752ac30b547735770aabdb23bca856f5d6975319cdbbd2944d06618ba534fcbc5f19d9616b53c86b0a5cee1ec3a5f599e47e8195fca707c3255e8b9fc9a7112abfa2b0f2e89d131bde89efea315534e957f5b48b0acf634532b874167a5f15035860eb8e7c1529b9ccfd43c84767d34fb2d2a33a30a0ec44579d0a92ef47b1a4f8f2f5848dd586920793e92821e9112b1d6ca5ced64d17209e47e03d182c8e6078b12cd3c2237f2fe882fa4e94b0a80c00de91cbcb424518544c56177ac67370ee7ce77a69ec85d73af8898ed7dfd6ca75de4603124fc8211b6a791a6d979d67a462b0e25db45d11c3c1d01bbc8284ab025b41e24d2e8143b064ad6b5792b2e3cf624a8592b34e4fffc92a478892a1108f2b1a23b0c4e2567dc6cb611facc0fb5762fa05a229dd93fac23705a22a60acb4be97c98c344c550f152e4889580c33a367585044fcac3b35)
(br 120
(br 121
(pk 7 22 0x1ffcfd4e3955782f04ab4e3830fc821e07ab7262fb9d176c83c120bd934195de8e32da0a3227ee44c9be32dbf7fa9a6246e64a2e520b4e96cc9afb1796225adf7b9068e76303e253d476bf7755a9b3fe347aa705e0b8e593045326d239785748dc6d9754abdca744ca456ad5a72c6cc1ff1b351517af32282e474d95a3f2d5fb8cff5682e774dc19175a7b320a1)
(br 151
(pk 6 13 0x132e30ebcc5656a0ad95a6de7060a8e6bc1797082b7962b7cd085af2871e7dc4bc4fa8e2798395)
(br 106
(pk 7 19 0x2d835490a1c43a5d7ddd50ee705a55ed5bed291da456ad8314c640898bd34f06395fa319c76afa0b644bbdc84d17afe3f2c98b31d77e77b4f21556b20a32fe8358985b37cd21aea975be7f85cc9a110e0388477ee21831dafebfd04d3c620a343fb3778ac2ac5e8cb8c735a1fffd7b456394136b3fa9aea834ba320c8334d085cfb2f05a8c56f6ba8e52f7bbcbd)
(pk 9 32 0x7eff14a248a0ba26fea742d9764c43420bd01c0d15bfd7efe914f356716d77913577ac2612b43ba8b4ed1de5fc8417d695a2bd304f5a573f1ae6dde4c2db99dbfa3514b4d3f11e8482bedd9d34eef04b0a288656bbce9eee3c48f5eee199db404bd3e9a2c2dfc3c8ebb9ab82719d77b2687adc4302e84f205e12289cfa970742477e2417d5c1856898a80ebd34584fe46fd69bf8e1ad8ebbaadc7e67e24256df856f2ef386ae6a5a75164ef12084d84c8a7923b09dd1177a75b79c420365dce4736959c8097f9d4f48bbdd7fce3cbff095a1ddf1315af548dd6719e74c39356b09d0c685b12f978d16e0c8a2d9c82ed971bbac261aedab32b4e9490bbc7f9a05856b346a5dfd2b82ffe795f9ce7ecd1ca765416bbd66eacbe23934e1af0ee2b3d831cafd190647695cbdcb120e54beee85584167b7975b2b076b7718cffe3397cf5480d537efe8e4c105d08579a8c8784c96ad95fa44baddf981b342ad3054f20d5a77538dfa5517391e76417775c68741))))
(br 105
(br 159
(pk 9 27 0xa703b9b437a6f9792f4dc0e3d0abf09c8e7b1317ed291dce3f251609be5ef910627097355cadf611b927a9c4f429c7eb95bef66d136dc53cb89740cabd41a4bc29e90d060d1be4caa37cce0d44305378354a7d72ebc340e2974572d283477dc03f8cbde289cbf160ab07ee7a5b0febf13d34ab6984757a5fdc25ce58b043fafcb61e57ba975963b888cda7ceeb625eaf5b4f02aa97ece3cdaaf72c8365cb8e35e6d658ed2f84c29b1fae4861e218f9cb1da1f2c5828d615f8ba0f1d1ab87dc0f93e90f309136d284a064d87c1af4d10263204cb134939256fb65566f4bb16ebc63ccdba069782762f6a849fe41e3a0d7a71e2cde05eaf70a72ceab6e73b8165e6771b17063d37c5d12f8369e1ad0dd36f3238ba41eb1fdf336a039fcb8afc7ed204ce72ea0762c9e2739)
(br 167
(pk 9 29 0xd28ce8d2e5f4bc6bd44da95295f874951b5ed8313afc710b4dcb2b91643cfab464c6a5ac35ce2ad1381474517b54cb871c549dd7e916d739c3c8d518830a1115b07a63d0d572233d7f47e279f25ebe2fa1d01e5436854aaa8aaae2a95bc4da561a28658b05d48e971391c6ad80f3f4695522d37f4ae35d123ce6cabc6439e9c99699694e38c9dcce7f4f6f13f1f31a394138904830a23bdca77517596e35503f9cee2724a350f845797de887062e8f4e487ea4679d84928d2ff2c9b73cbbde260688c3cf5fd27f2254d1ca35229933afcb28b179b43eef03f4cef9f22ebca131ae991d90c127a4582ec1755f8fa1664bbcdc74fc62664d06ee2310eb582baa9a1cbe40957ff4ca21eef325139b7b83ff388c9c5253ca8474697bde1c528705aac9f2e896c1d7125f852abe9aa56911c9c7bc1db521d920baa241cb4f)
(pk 9 30 0xb5d6c7e397033687b74eb7d2ef5063cb782e370682ac5eaf1b87b4b82445fd4812839a7e302d624bfdc770ae1024e32f271749b10c797bc4d10690417278a47be738d24e27bb17c191b82524f3251c9b3d04b9d7c89889474194fd6137c53e395683481a92259638b453c4f6d16f1781b6f9245797c2cf937a45935c844af9e548bef43c525d1f985a62ba7a09362b050ef5840cf2579cba93c3b3649898f4b7e5d72520f61e72d5920751373f12489e82eb27bf1d47b1f3963f4d96c1535d5a4f418abc6f759826541f24f7389dd46f7e3e4352e828d3a54561d4641037b7e0838befc55ce3f0565c1aa71eb9e0d1120c1214ea8e0ad9bccbf64b2dde5a827dd18fa3e81b227ab63907473723f90886e08afd184de9adad3a0705cfa7cb2d044605e5b0334a7597ef4b9461a4cea82e489d8226074d11fb8b7cdcc0cd8bad74a9892bf9828fa88c47d5922656d062d905182a55667e2bf98916d494d3f7b8ecea8c6e3d87aa582471d9033626f5bef775978eb1520d1e187)))
(br 108
(br 162
(pk 8 33 0x472d15c0ffa597c646b33e4055766a1d2bc3239af2377acd22d30e83486473e519335b5559c7b227dfad8cd42e375bc8371d692e5d7595ebe6934556ad6097ebea407e5c8e43232ff2ed38afec15ff39dec91a53e2e290ecb52273df906c90b62e1dd99a43a4f219bd9a95e47c627f79a4b3c9c44fc23bf57b9cbf5f4bbd39dd62baf857f2d973d4185a8c824f71bc84329d7252af2aa0da4ec167765dd66ff71a7931bcf35e65c6447177045b3f025063a20f2f48e2c162d36b32087b2905d19699f306cb6caaddd569aeeb03af2393e5ea1)
(br 166
(pk 8 23 0x13284ae56f2f2192e66bc67ba325e193349ceef799a46e1a7de4a68f4432f23b9aabacc4ecd327260b5b4e8b61916d125355446f2c2ef70cdcdb8df21c34741db93ae2c7e1687f0e66a0b2123adf692cc467fde217907643c41bee4125cf3a59b04e7a2d4b8a413de1da1acda5237bb4ddd0a4bc91e2b3234bb4b362171237934f1616f18155c796966a38ca6e73f2e2c599ad6f985b420b6595ddd4b9f41de3669188e6c2d7977887dc4ce10e9f59a12d0d96f777a33a4c18749)
(pk 9 27 0x12f693065dd4cd5561b9a28447dd3aa5fb2714bc7f119c65e8602e5e66a23975f14d2bbabd3ba85b2ab335e325e4bf48a764c1a7946cb10cb55604a1335af104ba6c842d29fc52e88a072c5561d3352715fd2e27cbddd25fb2648ba71d589df4977751c55b4e6d723756b4ad389ce29e13a313d5cda23ee8bb7fa49e42ab3c9c6fd8b04ae52e2fe9b6f95c39ad326415f075b4423dbdcea8cb7fbae01c5fbd212734a991f9c43d332a7599f44ec5eb6219ae6d0f6f704bba5a825e4432e572f816f90691b04d3c647335f30d3e6718693f7e274e9c684d2a607f5b16f66644305de4d92993f6e4da09b4090e53cbead7c45b3cf4ba9377e97210f6f72f9041bce46f49a770d3e798fe04ecaac4f05cbd3a79a5ea6471ef19e6845d12f4f11a094ccd48e43ce64db2be7993f4ec27e798b6f5ee7bbc8ba6d4bad4867d5f8a57c5b8726fa91f5884f72179608865d845d21857abe30fd933bb36073491cd83ab343835a5d584a47ecb21f38a5f416fa40952c143b6486e77745d55962b623af354d37a824733549)))
(br 96
(br 153
(pk 9 25 0x463de20ae139151a2168b4b9594d803872e71fc6ecc813a453b4afda6db9b9a7041e95a2e3b7b91d4ecb692ae2f3882ff4915308c68f161157387f696dd9a793f32cd162f0f6d31f9e43fa1054131e57e1fc38dc17ab1a5488fcc3991eb65a4a4cfe3f8e5c03a0382f2c7895409b0cf8f4e37e6ca14bb8cc3186fac2d2b4f7804bd0ffc43d3f0b86f7b936fe771bc6e7964efc8e3476453e2f0768d7e977523e902671d58790942233378f3cd8e2124671d59548e152ff2ceec2c1119bd78eabf21237a1db2c5585a49c421af5e6f233450e23e72bf17937560aebc8f089c79c1305ceab138e9b74dbb95ac33fba53dd37d42b43aab8e0c37d58252ef716b8dd47a1fc9c2dc11d66dde097ba648e522d15388b4d212c5eea4c8aa32770572ebcd90abfa374192c16f1048f6711ba338457f4d82b97cf13)
(br 159
(pk 8 24 0x71484e641105ce3a6977ab17bb8969b548b46d994d35c5b16f1957855ac0d435c606f5efc55a55dbe9098c2b337089dc6a93ba8b52ed3c629b5a4757bdf667c09e734cadd95305bd30fe390ea2f320b843f744ecc1372c5b3fa19d5264f5a78e6c0a83c59362c6b504b7cd27bbd9b44ce332c5b09f8155d7a47579ba5c8a419929aa2d28fdb2c5822b30dd9ad20a0f833ef69c99698e58b59b69a7bc71ab764826c89a3905ddec59b7ba65875b2f721abc7bd682e0d694a70fefe914da412db2da6f4aac234deb2cde1fd9a5b6fee757b04b123b4a9bbc3c7a1d44db779)
(br 93
(pk 7 21 0x7146370ac0ca0cb93e0a619d8833216afd494dde0466cbfd338847c4f7fa0f739128d4e87532d30536bbd5cebc68d0561881dfa5cafec5ee9da62bdbe45dd51883361d4ebbcfc6185795079da5cda1d15a6d9a81f1863b9544cfe8a8dd8bdde1d6983ca666a2b4d858410caa8bd8bc8195fcb15bee89928bad4c0ca461c899ae58cd5b28987b4a85a168b8ab2d0f29f7)
(br 87
(pk 8 28 0x59a9a831547c5ce0d12dee9713abce2207369f62f13bd0b5dc1ed482c9b1fc8b854f43fabc172a41b35119ae74e1fe1c2dbdd93b3a8642da9abbbca6b48c35b7d19a9b2d9930f7a774a936e27d7389d18c31d09e277e08e5a74fa5b29521cd729a81d69a48c6bb0d9a9726e344366a13f86aa27d6c8f6ef9908e327744d6f81ef448a0ab58630c2c4b69106c3231cb4ca9933d5703e74156a9ea2e66adb9151b324da651a956ddc53efa4aaffbf8c0f6e21e972bb3facdd5ee7d233275a8744c6b8753e273be1)
(pk 8 25 0x25f55a56565ed7f51a15a2ab7084c2bd340e9d48afc0f2fd044e899dc8c2d5fbe9e81215ea15ca97eeaaa15c84cc35ad1a53572571630d22da0b7273207a902fbdc70458d7b1791caf62f32f043d5623cd9ddb21d9de54cbbf03df24332443659dd190587f1ae09335152549c092fc1ad36a8c5af1065193bb9c2ad34cc4c9732d56770685471bf3b34b688f1653b503fdf8dd36d962f4ce4c30f2c243dbd06186457536ee91efc61f78ec12910ea9ad31878b59a656aa42725de8af134af545c5515a6748557f43c7f4d90ebc2d154f94cee0ff130b41a8bc19dea409ea45d167532f49386bbaa312ba4aacb05986dfd2e52d907bba157aab07f2311bdbf1a5e82a8d0605e4ce4d34f7a6d6607b120ac4db2ab29daf1ad92aef87)))))
(br 151
(pk 6 18 0xf72fcda34974207aab4d3642457753ac21e69a99dc4e5a9f15f37d4cd4112e5f7994d56542d4ab0c0f75e302c18839f0557)
(br 101
(pk 6 23 0x25ebf20ac5ce834a92a5aeb16e44916534691aae5ce29220cd9c785e60f08272a8b6b8c0c7447225fe9876bf6d)
(pk 9 34 0xcbd42978b47a2d145c66d75bfc44283b34a9d5187e6d75f051eb09272491450c8910ad9c38338c07389be4a2ec4dafebb4b35be1fc1b2c2e3df4ce2723b4ab8c8f4a7504316bd7f65e6f755beeb79bdd096fb6b8daf961cf1c4c449a65d718e6e43d426d736b8d5e4a27683dd6950b5192f5f4464421d79c45ae77a295f3242a0f4abac8efc11f982fc34bda6166cf7258876eee88514d39d5a761074e2497a9112e3a888ba58aaf64beeb5791932da56e2ebacdae912f9188ded6d59cd892219b7591bb4bf951097e1ca1492338f54cf747752f46acd223a4bed39b4848f8c44d064271b336966179b759248361b4c8ab4e7e13a670cf8993ada736cf8dd061507b9de642aa22642699be7f43fb325eaf60bfa85a67f42dde3910349e205116a1d282cdad3966da2267e431a050ec89c3710e9288b72f986d31cb6fe611a0c1e863964d13698aba276ddfd36bb48a25b0bba554ee6899257acfab8324ed2e5a5745c1f65b4c5fa4bd5d36bad3bcc2cdbcbdc66c430dee3b5ea0d2aeb0a05adda6ec569cd8b8d48dbcbd85d60f424bfa8ee21eb2aab72b8abd45b896cb4bcbaa67b424f13941))))))))
(br 171
(br 163
(pk 0 0 0x0)
(br 79
(pk 7 34 0x82157510ea882a4ef8b3f91f8228886d3a4eca89c1fb9ce6ff4f07b89244e4dafaed1a55bf937c664f3416ea31214119cad3a5240de91c1187bef1629dcca48e25a755a95535110e8acdbd620c4d963d2b52536a61c53f17de7faa87aaf75a269523ebe9a75351136e2ca6477795cabb598b979f44a7969)
(br 103
(br 133
(pk 8 24 0x1282abe950d9dc4e712bbd2061da4ba629de452d8b2c5fd934cf59676d6b1605c1a375ab2d368c0695739620f2f8f9466d67bd43d53cb9a6a53a74f8b11fd80c2bef01e95cd7f789e4620a7e36ba78ef74e624f36bb2ddd695a60a737fc9f4171cb0c792b5e95d2a2b4db4b4d4c0fef45d129e5080fc593633a37a089e4e6cfe2721754ab6b65894fb1f269d36254bb2c6e0d0aa55de7deb)
(br 81
(pk 0 0 0x0)
(br 71
(pk 5 13 0x2d56d9369569db59253dd391a0ac997b229e5c05e16d6be0c7ff9dd1)
(br 164
(pk 5 17 0x8cbf8b17443ea52774b89c9b3b454b5615d9cd4cb4ff60c66d16952ee74855a79)
(pk 9 28 0xbeff6d640ea6e70586ce7527f93b34eeea3bcc5ce4367f05cbe5d94c9e151afebd2ec9e8c76ca9c78ce231550ef2f94bff7314c3667a07ff916c511c8e2679f87f36cd1efb4c9a2da6d9c9b0bc67d9193e9da6cfe674f39cc99fe5109cba218112f99d18c46bff9930a27fbb58630fba3ffbca652eeb66ec9b2faed69c15dd15bfcc2ce7226cc99f27e8db24afff18cfffe9b3b89c2a2d2bf99ff8df664ced5c14e2d7a018d1e28df6d90fe89aac23ff3351af57c465d1149fdd118fc162d1db342a7afb29a35860fd1bc45adac4b2295fc465f2bff4e531d8ddf66966c03bb15c45a36d6ce00c47c51a5539118f4578ed71630c4907cd389ceee76682201b08ac9e392b9dfa5ff245ce846e88acaed9175726182892619d81e034a97c7eb60bb2c391fae536d33387a9e95778fd6f8d2f5a1fa54bef6d55e40e6d93175b23d3712d84e497d5e2e903e22f8596bd4e7cfe2fb98154caa13e6ce7ff899b5fd80baf2fa6d5673739d38a8bf9fc76a98781ecd9d2749c64d1b09cca6feb17aacc4bfe534e4902ec987d69fe557dcae2e3e5a8ba58a26af427dad49a77379)))))
(pk 5 12 0x7390c1e0c8ef97c4d9656f5894c5ed6773ca6c8b))))
(br 93
(pk 8 40 0x41cbe39712a9771a9f27b921b7539a263b65b8daa83379b27e55954645327bbb0895c4be274f874fa29ddbaa26734189e7d5cb4a831b744f3754af18a4613b2d2297d062744dd42907965c94dc60fa0d133ecfbe60f2d9cd77076192a03d72e2c25f725d44e1d3e9f8a7ed86cbad14c36c91e6af2e36b57671ce2d39ad41748fd99c14aee4b2cdb3603e0e840d9dd85d4a4fd32e89cd96e341d04f30a6830154e55324add9cd86cb1cab43f057ba57cc5d3641764c179cc3d1f0ba859a95abe03c2b39077dda8cd66d2fd641cac0c55c7e53b5a6c56eaf75cadf4bc4e0322dfeef16a83bac3fb883c03433125b29dbfbbd2e371c82e8b82dc6eab7de95a1923)
(br 151
(br 83
(pk 7 28 0x3f26dc60e97c5a53950fc64a999c2d83398788f5a0f9c76a71c4f16469282837760ebec36e23f239174dd738dc5a525dc6ed72a4364d1369725ee734189fcc257cc866f174be73751882a0c563bbb08fc78b4df5846cd81eeb75673ec06618bb8b12aed6c674255)
(br 125
(pk 8 25 0x1d6697cc4a5565a0c07b8d953684ff72a66f5905935a8548645fa957846c06cb5d704ee091391dce67c1a9a75e59dd20dd8950b3e738382779a92b87f6a0ff19d63ae0ea61d2ab8ad8147d20c1c83c689532e20daab8d769e05aed1a0f55bade68fd68fbd95a90dee2744dd506dfd9fcaac2eb724e688b2d4d745bc1fec95506770e97dc51f4889d5aebc58537657168ed225b0539)
(pk 9 32 0xae15cffec4e0a55fc67e1076b026cfe9d2994e551741f9539a0f1623a7b2c144a973ac52372a89a1d2e092f8159e9f254ba3a4f2d6eca6671b82fcaa5d1d66cb29aeccfe675b6be30b41a977999e4a8527c1abc2d75a08ce0d837d69f298acce151707c6e05f32578c2d858319dd68267f2545b068d07c1b5dc4c06ae7501b89fda2e911ba752a0bb2a8b82ed6cb4711d49041f06cb5064e21e264f0d94ee9d968373839d60a27c1a102e9e7c7b5ca9da9d22cce3b1382f29d132ab2c9e254b8284e84e40edb59289f41d4b959a28e5f4f92a4afdabd8596830a1f974fb6715eec57411b9ce0e2b87c0aa4a6219b1ca1edf01457fd8cebe0ba2ee748a38361f9596ca75d9922e94e541f15d04fbeb09b07210474b9afeec43dabbae0fc6b53ecab0dbb10aba733c1d2d9ff214ad762fa0837fd14f662f89b0703ee9acb33d1c29060fe61df13566c6f42532a8153c112d02a8272730f104c267e151744eeb7396c1e4f22cbe9712d692ba43ff7)))
(pk 9 41 0xb7dd36ef2d82d172c56fbfc4e77750251f0e87f45c175a8b5225b7a3dcb5d4ba3d01e2c7aaa1cc4d2e2b4de1e3f0fe0f8dd3601baddf06d3420324e1ec76fb4b855d6899ccf5ee9547d4d2f919c9463b049622e99d567739aa264ba2e182d06af13a554d32ce55a1d23ffbdd9a7ba916bef6b1197d8bbb00fcc4b9e962f713a351337a17fadf39bad2a5f232791601928f78cae2b30c79b9c4eefdacc98975b4a859186d3a7a4bddbec14458ed9b00c7eef6112ed616a99fe2348a390b0afb618e30ba64c49da0f73b9279a1051de992acb2bf83df601b8d4a081c3f31f82fb58d73e55ef45d16c3dee8fba97c289dc94ba9a435db0b4a5715936830188ff6d3231db8d9c4155061cb8b44a43231dbec176d69b71a09169e4cbee1cc9d23659c92f34dbeda52e6f9782fbedbfb65cd56151f9e65676a749e33d2a0344c47d6ea3b41c38ce2eb9d2efb2904b7f5582c2a89b651aaf139dd2a923162dff27d0177ee260b5d4a53eeb5dbbc4ba70684b547d188e54be970a0351edf3a9dc4e23b382ed9778b65e17c149223670d9dd8b18a553a9f3983e7d41206af5593c3d948756fa5ef4470f30caf07))))))
(br 166
(br 119
(br 120
(br 151
(pk 8 25 0x2b779704b34dabb4db14971b183bff12fd487797711d23501ea71af2fdcf8e2b8ad777d1d82654c21b7106cfb2ac78f8fabfd331d7e0935749358bc81b8a7b6fe5fa162aada2615592e8e5268a54d71bcc61baba1d1729f291e55a395b7e47b1b349ee6d3f85773f1453a92e774715efd8f1313df17998d36ad73896158dbaa54bfca77327496f8955e4ba3b09c3bf3b5c4574ad64b3447454ab295ba47dd331)
(br 101
(pk 9 26 0x15131e5ef72bbabccab7a64a3e2747e32f2b89c7bd584826880aacee4bc3a621be7b367792ccf451152f3d4daece7c2ab12c3a6886a3afb91c6c46b56d17a2e68bfd0e80f9429e5ef79ed2a1153d99ee890307d228bcbcc61992f8721c8beeea21e7b65b4576648697e0de09e8968f88d6fdddeeea27ad196e06ff2086bcd936cfbf206f327b649df426d29ef32bb39eb51f0cc2b400ee75fb44f7a93db2d2f874a87b3d9e68e326fd5eca43cbc8d7a8eeea8a48dd8bf97ab866a77d009141783cdd31264bdd5e8ba00ec5e3b4baec3375239e8ee62a2bcdc365b04cfec95d9c375caa7115bd2a8c77d21b46c63cd345fee02e738bd3353645cfd0e979e4da571d3a88f7e63b7c9955c79ce770114b1389620e1322447e1a282462cba5e4bab9e413bf84e1de0edc0ae366bf0c4acb157e51ecfedb827098b7713)
(br 106
(pk 8 20 0x6f7e62a2a265fd59564bf6fb136c7d3fad1567e8f83b133792ebf3ead48515dc452fd5da20793d8f43ed37e68c79b58679a2fdea08f47e4ca290476913452f69b35de6d6327b6485be5104d3c32356b18b3c7de18350cd77eeb93551cb6d29795c972bd6b6c9fc56f7b491a5e3455d760d49fdb62dd9b7e7fe99a7134788bd59a6de325fc82d1311f4a44e351921a326fc31bb3f1b)
(pk 9 25 0x6a8feb6759451115d559a270c9635d94bf3ca7b43a676e40f1325d14bb0d42ddb41f9f556415de5678adc2ed2b47e9d1d1153a689dae1874eec2abd287f9a0b7bf0cc9fc81a3ebb3bcfcfa7933db6992ba3c3a70dab5a5b0b77e89ce827ef62f1fe6897f79c4d78b70e99e996d96d1e8a2df9f101177ff95deead40dbfb4c0fe247def05e3d6d1f79da4fcef8d381f1f23f3429c6f2c7d2bf981e7a63837e61995b964756b07b893d7d1f94aea8275fa39e9ab320b62a55e6653fdf4ed0e9ea5e046faf1ed5a3da966e4bcae471ba541b028fab6ec02dfc766f2b8577d2955e56913a559203deaecae3cbb4b13448ec112d143f25e47235bf325f4de29f3423e147a292af435f4c1dd256b49b80b453bda2909b34456f4a9923725857a8a3de681d1f1bb548a1b325b6ad05f56ee6263))))
(br 102
(br 98
(pk 8 28 0x712ad6489ae0d48c05193d6115d209a6c28f4b5eaa74aedb9293b5a3f44407fe31e14e2c933d1d56eeaac800e1fccd55a5776b917f534fa0d3a749346f84bbf9eb6e88f58ab0391eef48bacc50ff3a4e85fd0391e8fbe9228f6d7f95cac56b8f310510ffdc67ff9e5a67d3dc49a4a2b467881af58cf573ade8cf0233d1ab6541bbad57111b70a5eef9199e4af1ca10929aa14de9795cd5ad119ef4ea2257453082b69a6889867e5a71fa22eb314b588a4bd22d35ac8da6ad187d65706af4dfcae5633)
(br 206
(pk 9 21 0x16e2972f1ec305e1fa9439ee3f420fcdf1b7a6a5816b789309a396233fb0f343d4556efe210dc64619114a92ddaf942c734c3678f20662585974795be647e99ee5629c595cc766a66df8c5b0c1b57699ea28c599f1f569f43f3a96c556b0fe8445294a9e926800e88cdf5911066f4ca6e1fc8765f3352f34cb1933e5e34d9e8f8df5356fb6cf20f4bcae889867a1bff0942ae95c66ab2129be8f98b81c199581ab353acc91f8525efad313f8fe4643c360cf2a2784452558626a3e10995c574574bd94fc7d474b8fbfe81cdf2c4cf001d859fcc3bf852c7a01f723b0585bf9bead630cb70c32dd1fff26f2a5461cb8d92f6502b0d22412bb4dbff6b8f5ee6f638fcb3fa5acb164ddf60a5503ab5baeb4c4254960bc85fe889bee25b6679a960f5890e954b9bc6f095aa4d17f03f6b9b6bfc58ac6198b095d2f55)
(br 104
(pk 6 14 0x129ba324b9361a33d675b79e9830071df7d66a609872662345d6041fdd60f01bf06a1b986c902fe561581fc67d675814658215f108662f4e23764a00ea7)
(br 50
(pk 9 28 0xdcb171d2556523fd6790137929a400e100e47a2feed711ff723ed5d40ee01cdeeb6533e6c8f93b1ecd4db690d4973174853483f5642328a45fc9463e0f639eabd95933350555980398b1299b36fa0c94fe07a288b361b8f9f4cf3c82aaca30fd1e44efc147be64908fe1a66cde8038df423f2460f98b7e128ccc10f4a8763f95ebf66bbe090107de713113252bf809ea9a8f9f5e6b90db8a763c89b69e40f6140e12f1ff094f26f2166a8392a174c05f1f2383523f1e83a5d2a1fdfeab256172371b77c8ad140ead64a2f3074b89894e02c45bf012763c3b372ff1607fae2857827b81feabfbf26086a0b1bf048ef15d4062603f130a5f92efaf31b8fe2280b6cf21b43a3c14660b711e4205f5a24a2f40ee22b312327ac99abaca0280e09001d9a0bc620a1fdbe5e369ee330c4295e198fe7b9bc0fdfda723ca4121fda4fc45719707e176e479e5070276f2a295fb6e47b45f43f148c65d2f04afe0715462db9b9933277e0235746cf43c4ae5464aabf379e8d7759146e4b96fd46f6d81a77966a1a2620fff34a19ad46ee896d966f3ac795f7e0fe1e66a5fb24bf97e2c250533512caaaf0d701956505e09c26c3)
(br 159
(pk 8 24 0x1d78a1be059fd7e437f047b5e0f71465159ac599a8288bee8b824c9c53acbddf06b3f86f828c8310c7dcdf0799ab4437db96c35d4efa3dcdfab225eb7dc4df1fc451898071f90787f715592ae80412af047311b71281c97b15c5144b401d7e4c9759c47f37f6f2a9bfa963155ec126c6d95b70feff37d5641748e23dd39b0c748fb8431c592f1fc9fc315520b6e66a3442f6b8370fe62d27a091a3df003835)
(br 218
(pk 8 24 0x10cd7d28c919372b92b03baca73d3c86c891f70984aba40f114e9a61b32503bad2aef9bcae6d6149a0dd1c7d973ca74964e86a0039a45bbacaac20a2b315f4a740e573cf6b88e622390edfc970b752c6264b96e6fe76310eda23737cbc678c44b255d7df713acd73ad9271bf388668f33d935fda81be7e8b5b4ad516fc48241a912eb33f7f163194e9c46d3106a9d3be6f896951b097d783cdf4aa32c9825d6f45f9882400e578aa7a6c4944c5a5001c896fe444df6a5a5acd53ea54b733506a2aea0705fce32e36c65d7daec3)
(pk 9 25 0x6e32b6b0c378fb1dbf836cb931867e36f5b44eb451151c20f583dc4aab132bff497e0258b1cab2f08a1b02f55e22810990cfc66f307c7e41e37b6d69d1e79e26d0098cda5cd5a243ff8accac939a86cdccb0ebfe7f47ef8f71b3242fe036331b8fcb1cdf0bcafdfc6483eab8219bc5728f011f9327046e8d48a7aaf5f940f2e0aa04aba04c0303b4b7f064e6b82bf2c743ca80fdf9c4dc76f31f866029526e3c8fbc8c3838c36de5c7a555714e11fac3e713f24be3215d4f8430c3e36362d10a51e2644ca70137abcae61ff985d6532e15aa83b475a8252f0d8082cbf66a9725f7f1bfa2d79aaaa649b9d886dc4cffdf38cb8fc9a25395fcce2eb1bb0e8ba5c372ab11d67e55e5703e977a15a75b74a987bf9c45784473730ff80fdf9d68e97809119740e71c262712356d1fa5d72951b0dd2a618d70dd4aa97e2395e3d074bb351d677e54198d83ec344c0fb44288e3774e2dc37d223a24c1f70d76d40e88cd9be692509466095ab041a8fa39d7f050daacb89a26ae81f465d6c311cac8f62fba775e88e6b837eb952fceb2ba39bcc9345564f66c0da2e3a3c5)))))))
(br 123
(br 106
(pk 8 21 0x6380b75c4c6fa465cb77bfca50f7e7fad58ec9558c9d310cdacfede06f974909eb9d5e69971b6fd566f6063d799f9561be69924304a32777399794c76f3d1ec06bc33d329b8c99f1f73fbada7ee464ee66e39b58a974aabcf594621be0f8772cf79f11f6d7ee0969f133d1335cd327d4d77e513b42892f563f3ad4992325092efab647b35de39efe9a15e53b99b22658b9c77f3342cb72f9fe1ed633ffad5192d3a6624e1df9a7de0a416d88276f11d7339a38b29bdc95bb6b8f1a6e1b3c9f996d82b8a54940d296f1de8720b2f5ad4c92b32b27e759d66e53f98c95f87a3)
(pk 8 27 0x5675a65b5224323254951e15b3c1be57c409158511b8a088395e11f84a3be376af116eabf7324252b488e2561351755ae5aa37978fd2a8f99a3a4fad809e4e22b6a9b4e32f697994a44f3fe8393ecf6d9c5055415cf9e4c366a44a5453c52fe76b09bfbfe6e9f2556c2b4716d4e9d4bc9f46da18b3c91cd616d8fcf2074c60e6aa092aef0d47d8f20e97b861fc8e1415d9f4fe11fbe4605ba741cb6dfcc92b0c947a9a5be1988fa9fc7d1fd2ad5074dd1f10e990f2f3c8e18565651698ae87f23a90dfac8fd3e6218e1988ac7e9ff77f4e9d6205f5ac3f83b1a9a241ab0b7c5071ba3c8313082325b4c5fe4b993073cb0cf36591dc53a83986cd46c370c3ff1f8c9839e4b630d18e1a3716fe95779580ac34133533748d9c3250f))
(br 117
(pk 8 30 0x114ed033439bd56ef915bfa399e431d3cb0b4c6e524212a1d960a64adf63a5c8fbd2f3fd2f03e8d2e37308cda53b166aca425276b4e3c954125d1e97b54de64a223f239b44ac303f61c7bbc7f4de15140a7e97f16f2f55bba4123c171cab8b89f97ef80a8fd6330ddd63f8820b2a25e33d2820cba2ec352186337902972f694663b6feeb77ca556374aab75b32447cbc6e41654ac380215b6ef80b5f5b54a4c933cf3e631c66ab40734482ca5b2b12f1b591c29f65dc0d9345d8e523333c8a29f323e1c75c3ca92ec91ba30c33251747c632e0b63a1c846e1e0d10a2beac723d2b95e60f325a5572df1d83a8736a552e77f2b268ba39483c4761b351b)
(br 105
(br 106
(pk 8 27 0x309a19c34f86f996b6362b5cfa1996434fe4cb4ad55a8b7318fc82b9768c116dceca9f7f6d4df5ca541e87e22967e91ae5396b5669ab9c0cdd4b834099034c9b83f54d5fe86ed129500e15fad4e64d3058e971bb244fe3267c895a95d386eb2dc5ab24fc539c3876ab1503959d4a8a96f26522ef64c7e6d63461926348895320dfe1b6be29f035afd68c6211dfb9d2eae42c2681d117d36b0ac7e8f33d2ae8ad8634d3044aa251c388de8c9225818892d56f2c4ac3bf911dbe2d928dae9a87129e9be23e243b6b233259667a5752c46ae3a47a6452875f98c1d648ed1b6b4faac8513f71c7487b3bf2daa468899e5763bdca734b245605f55593e84de120dc371f9dc36f306a9d18eda41631cfa26ab212ffbd0f2f)
(br 98
(pk 7 17 0x3b48f368cb8795dacebc4cb093cccb1f1535c4afdde52310c5926a9b8fd6c0db69de1284313891bad95c7e12812b7c52d686189abc48f2bd4b012563733ced1f816b0ae5554953863f324aea6ed615b69090cb784c2541)
(pk 9 32 0xed25181a1cc90f345ce367775b6c1b8f0c3a6ab9e50398b2b09972c5e121e65d16dcfe90f329fc1bbea3c74994aa9b111e4ac1b9864a2f31617447e1d47919e5320f27f6d2b45a8db0cc64fe2b2087ce71b7c58fb1930c7d37eb457250e8fada2b20f136e576947e1d06d86cf091316abe98d1ed361320b6d322533dc47fe63b4e29792f5b64d6a7961189b8b61f0e9328f2b0871f56713dd4b14886321e870f43c62890e7079ba9a694561f311aeab26409e48c44b3d2fe34e9709518f7f43a3633f09994b6a88fda507c0f2b5590ea3db471d523d0e625b6947e2663cac251d06ccf44b17b588f08eda6ed2b298b6e4792b172d61e98894a8f14443112bb595d61d61336b0c1bc395ac93bfa44a8f1faac368da931b09f9f0c2d5b4858e97e2c1f32c941ec2644a073b52271996d95c62df456e187f73bbe7bd7b49289df08dbe61d5599e790155097f3698c56aac21fcc5ff41264813bff14898bb92095db63f0ae9a81ced0afccf21d613225b7014799f13)))
(br 93
(pk 8 34 0x4610dddbcb64653987d60f5f9a7c6b476ff4e28a914eb6cbf570259e051b02c7c11f0eb79c21bb63c10f594815beb4ae4616f2ee74e915a5c202a14bb92d30c7bcc3fd4bd7e9d33db7713f149923f2b9bda6bf22b4a8909766a0a8c896b7049fca0b76aa186d04414faa9b7758146ccf12f983243e0f60f79486c335ca54f34667a3cc33356d0cd4ed717b8db6e455a714b68368466acf534dec297bbd3a3f6992f316de68c91fb9daa6f60b6caebf22a753e37d9a6d0d8e8e1b8a3eb45fcbb29570bc9a0bfa7417b347e6d22a7de656230a7c733527f20b6efe9da37214647dd5759867f4feb53a448cd7346b954eb9f36a57a84a92af41799466eb0a6d74b592a3f4beb702555c58497958331fa5518de7c89779059ae763)
(br 106
(pk 7 20 0xfc65bddfc57d34a4b1697bb1c8f7e1ba30ef7e366fe527d2165b4c8deebf3b734ab8c9ee5afc8e97b4adfc1f608899a2d2a5ef69a21854b58156c7b196d8edc5b358cbf4111ae68dac5467be4c23c52ba321fc1f2935c52c5cb19a528e97f56bdeacf76d701c6c5a2234132d2e84cb11fba1f58f7dad2f29a8cbf0bc97b18eb9f5fa5eb52be9608cf4fa9ac11895e5)
(pk 9 26 0x16dfd0a05e1b6c8396477252fb588fa6b932d86978d8ae417a2dceb7691f633861be3ad37b95e647e30c191f95f8845464a25c191f8967d9b7e016b9702b6a3e560eb4b9599a856daeadd84c85326f9b47e888638fb2a326d4ca2eeb768dbab3edacaecd12ce8e1816a96dc5a661a5e76a757e9f4c8fc4a1d15b3c250ac744542dac46fa13463e223cbdeeadc2b6d69ae5ce3f0af86a899e0f6695c170b161146cfaab0133586b4e8f9c3f7337895d2f06efd110e9da1ed847e2b3118c1461129b8d5c2e24cd5f45b8f8a70b3a14f84fcd2ed30c768ed9747c6e1ec772dc8eef8818786a929dcdc6353e11dac3349fff4e19864642749adaf162510cfddfe229c770eea737c9dc9b55e68f89c1e25d4ef583c3387192b3547d2b1fb4bbead6274a986cf0342be1895a9661815eb052ae23a0275425c33e07f84b7c37f40adac7eefea8d84377757bb4b1c4e2159695922fecb14f852acfe0dbd6511b92e5bab58d27edfd2aed4f9891aad50e5880b1d213558fc9da9f77d2a15dad680e6784a311d61eb27c0bc412f58e86c178edfeb16c177cee12e13095a3ad))))))))
(br 123
(br 153
(br 105
(pk 9 31 0x1221a42a5c96916e53b6d3eb91bb550e73677b5d14c8058f59b6ccf4c8ac13846e2ddaa61b930fb5fd4f9ea98a662338c5516105ef14d3cbf16fc44f01478ac84c205bf188df2949c58cfe61b94e2770d1e6ff3ec165218df389599d8b79b1a6c3718d092fa5dd6d835d1489564e31e511ee2d8e73b98da7357825ce4318b0f798b39aaf55941ecb925d28490a3110ea811a5ccac62958dc8ec106c3ad90724524c60b71069d16a8515bbadb4db7922731cc2e9913d227dc597f0e0949ecec5c64c5c7c67d20a39bdc76d28721958a7cc3e6350162c158c0d6f14afdc94f8b70497e9e6781a561ea983b887d19c49a56dd44dfd959e5b12408cff31a7cc6c878f8c3516334a3e8f40e0b39a1d5688a648979a443a1b264adb69b673ceccef489c754d5f6bcd666203)
(br 98
(pk 9 25 0x371ef4ee316dcfa252b26cfd0399e553098e997c4ef024da3d32ef76817d6b3bfda4da7856491f954cf444e64f32f7e101a95b6856b32da30ae0e03da38eede6c56a8f29d845b4f6d06643379f2f71bc45ea4521f03f7e559871dca7cfe8c24812db0f4e21b86e283accdc0a6dcda928f816e46db3092163d9fd84a71b87416b1250e5612b98ef8893c178b63ae19c32d91fa6a64e66f6d9b0856c43cb39a5d841ed96da3f919578eceee2405b741c43198dce6e1b093c4b560cc88a3c281da6a0e37d243f2b1df5bcd84a6e0cc93840bdcc9f84c0cd0c77eddc43f85276700ff781ae6564db7808dc240ced4a76513dbcc3a48613419cc9548f1d10c9fc499370dcecb514b2a7b14a76db863f02a1b347c4f2307c057e3f6191e563bd3d1f5a8ec3ae22b9b0ed61333c7b29dc9e372763)
(br 91
(pk 8 24 0x89821c4d954e3debef14c94dfd3699e4f10ddcb644eb596a3621bb48e6d8b41ce1b383606c7d989b0f9d81f61848f16336874cf210d83405ee0dbe99ce32e4d86cce8e0699f1cabca5598db7664661f99e606c3ff9b393c9c47de68898c25c2f6d5a6c4fca6d7f51e9d189a244c6c63e2b3198996699f36233b0946c8f2b13896c580b0835ed4c243f0d5e8b58aebb5d369d434bf81a7cd5ca984b0dbb86080e529669849d4c6246f6c1c3a0ef98a51f0a58b6330d31c2e09ad3910440d21ed835c35f212d84f480d27421dc75b72980abd37a96bf2648e6f29acd8ebf3e46bae47e4a4c93fbccb10d1852fdc2bbf62b9cdbe09093c1a7368ed67c46241767f6febf876749)
(pk 9 36 0x407676555b45ee9c3f8df30c672559b86d3712f69551e01f782b6dd4efa19a44a6e06af672ab2803e268b54921b14cfcf93793fa26713ea750e19a78dcefb334c019592e132d5acdeb307d1f2a8086c56e1bfa2500e64d26f1fa260fd13e2d31bfdecaab4d3a3efea64a627d9b1966cf1325615b1b16ee99e0dd3c6f2b5318c66553b0032b19ecd6a7330ccf711d13c4f1f954030e8aa361344ad28b7599ded2578481bba8f8ecc40237231ef4791ea61d2a90c188cc6ccf398e6568783833318dd667a61a3e018924a310db576c8999ca7e6338cee7491b8cf076d808a5bda3f4d3b86779251f1fa98c4cf034ac670c4ac06133b61b3e4624ad35999ebf1f8ac67c5b2a0e47f79cc32f866b80c9d77b6d94622be21fb6d8ccd298dcf96555a7e11249ee184ac59ebd7f3739a0e81d94625333f8913c333346c6e27b39ccc689798256129913b67371308acce3de277b18dca65b4f0afcccd0199e6698edc4f2fc939a2b00dee1d62d1f06cc5b60df989ec66782562d0de6cd33c6206b98fca9f749c5237927bd8b3b413fbdded4efbf1899ee2f723e56879b))))
(br 125
(br 110
(pk 8 24 0x23b4c69a5b70c6f876c798c162506b9afea3ddd76a55fd4bf8b73b9cc1e5b4cce81fb713cecd5327fc31888b64b05b22f2265e82ce68270d9eeb27d9a7310c7f0945102d697f46a0f45cf24fe131b25c0f6f03efda4c90583676a499b3224e5097e6386838d86a0d83c7f32ad89ec665090fc991b06abf40e2198a2207eab496cc6091bd3c499f7a66bdc86bf337cfac284ce57395fc8ede632d949fd1b6686ec934b7e0dc44bf0fbacd3e60f39b35)
(pk 9 36 0x16b9a4329db67682c9e64a3e325b4f2140fea5dc7e36db9bdb5a2e9102b1817bc1b9d3494e0b3184e8f09f482734b61d3cb6cb3f3e20db98143665c7a5cee1d188dce602feb6efc79a2215226f3c85114b68c425ccb6b47a7412bf0bfcd01479496ded276dcdad318f7a2e4a09d4a2ef73c9194e99379cda44b710eafddd6781894f783e9739824defeb4ccfa6815de9739bdcf45bb4cde8c0448f786acdd675c1cb6796dff814da0d993071f9bd3ae2bf3fac65a0541cffa6c0e0345a9183bdded4ea2edbafda5c4c6761df83988fdfd33c0f2d269cec4b31b6dd6b34104ba517599e6e6412db89e4debf1d98d9a814490172e3c0d911e74a8f92a28814929d535c6ccd2b35359a91fd6c6250c664ad84fd20fa30340897d34d016c6c0c635265c8897d3a5ef2fdcc6318d1acc3637c05d6826941b6d31348e3dec9ff9f01af968cb2e9ef0fe3f12acdb5a2e5fbd01348797f2e69f71d9bc5783d3d1947894cd95650fe838ae8b75225deeab5fa783c04343f48b181507eb13f9444b2251147d51206b30697ef4419d48b6c778f3c8098c5745bbacdc631d02a0ecd4cfb9))
(br 167
(br 105
(br 134
(pk 8 19 0x3b8ed923b5042e327a734f3f8c9c98173275484bf6fe9573a5df4bff71f2e63e728177b8163d8cef65b6c15c5ed15d16ebf745aa1be82630b016c573ae4a513e2f6b2bcccf4ff7cc22db39cc36cabf698c90b877efa365a7847c4e06146bbda1ed726dc36caf6a7bdc4fef19fcc05e1e59c67c5b5333cd33e99e68bdad2ae53e1b3998f0da8774ab0b24435fb2cf7bcc41392b4a773d6533904c603)
(br 152
(pk 5 13 0x11d7e3185c81b54dd1da1c3b2b2fd92eb3bc878f23f7ce62bdba1b97)
(br 197
(pk 8 26 0xc918c089cdde0bf143912410b6c67716ee3320b151e25bd59b77c9f3fa77fbc5b82f8b4d969e6a9076c2ddc4e24aef8748236236784627feb9bf332d5421cfa99b677f14cabc82224e31e9e2516c8cec4fa7937113875179a3e69a25b64129b6e86ced336b2c8916ec681dc4a2287209cc9fdb6991be8fbaccf0d94dc30e9c367c236d9cc97101864d351e4df16d99e36cf93c574a64c80cef416131)
(pk 9 30 0x265bf806c99dc651e3de129de12845a54abea3ee8a5ac6ca65514f088c2553b3d928f1cd0eb6a8bda35dd1d29a2e9c3f94d1e43611f4b779f5b6c018cf0df5a0836cfadb19e6389e2957d0a324034cbadb6f37f4aa6794cc6574129119b1c5b5a5a88b7de0ba9d7e51f13a5acaa4494db61b30edce282ce23d9de6314f954cfef8369bd526c32ad8a68736312acfbdc67c20182e985b14ece632af11fd0a7325175a3fe647a7f4c3cd9ddf75b6ea716e7cee7a8c9f5334c0600f6ce1b3daa34bde6782b540331d4b19e23daa7cfa2a311f7051f4516aa3e8f38b18c931e106d3e05e1b389f08b98cf4f86c63a963a33ea670d3e0f7131aa958c6219a55391afe6c9b688c47d2ba26d4e5b82e2326d0d966339bcfacd299fbec26d80ce20a4a047553f8b6ef399948e977b9f2e9d7efa4fa188c3cd333bdc5bb54e66486e6c9fe06cb4f26cc62514e6326e656d85fd4b5b4ccf6d8e274b3e6da7f26d0847369e0459c3191a7b0c78361ed51c5fd2254fe639da2e6078525467f3551d))))
(br 113
(pk 8 24 0x129548899f2d4d33d1e5a0759ea266f0319ea670d54e1ff460a19ae5af78ce1d0efb105c1aee270b4cb5568b4c5311e3ace6d33ded18a6d952428cb298c55acaa678947e15d61d02b3c0e23ece712d2999fb70c5b731992e8bda3f33c6b9c30359c6d9b26ffa27189379a1aed132d9edba5c2be86ab38fc56ef45ccf399936a04c4aca27d26d8c0ad175a3388c9249380c1b1be770a2ef02aaa3e8f40e5300e2637)
(br 109
(pk 9 28 0xdc4c8ef2e0d375565aa530af89aacd31cb1ff0c0af2ddc4e61648c4d170309f88fc821b0ef960327eac9856ccb464a3753c272e421e1bbf3ea88c50d8232d1925188a5920d2089ca6ee10dc4a63f0893e9201b2c1fb711dc3d51de5c4ff0c254713a5c1e0b95892219bc6a65aac5c711299d3e27cb300e73e564cb6899713096acb818dd13cb83c28aa46b173e8aaafe2ba0aab20ac4d3182e5837423841412c53d5f8355eab2649f27e44e4907da8ee1b91cf8249388ccf3e4a63cb1f8e267f6e4796c77bb9dbfb2abcd12094c363f13e119c36c20ff3e95079589f2e5922c7894c94cbc20f144cb347541591c92cd1b82e2e15992268517afeefb7465cf8c4c63f374c9e066115c6a14f976a09a718b8db33363b8573ec113cb84798c4dcb25c952a14cb5537c089948f6a324df13901f05cc0bafc7e8f1582a648ba7d1cc657fd3)
(br 203
(pk 7 17 0x1990363144e6d17ae4cf1cca74b9037b99f9609aff2345e030ce2e39c780319d1c875644316e7ccf698e68c039b36e3bd50b63f33c4d398064f2ab0b440495fc8182c179727dcc1447b066824d80c97c11cdf2431e8294eefb447f0b4f70a1e47982e6050f53)
(br 169
(pk 5 24 0xcb0bb6c373e4662416f729068dcc966bacd88958e8bbbed53440373803c1)
(br 81
(pk 8 23 0x26c4374e8fb0cff580613919206ee9910f8919d36fe0b444418f91e7e3b67085063509cef7e20f7cc910d3e46626952bf87b23775b711b441e32406275f92b02e0b4f852a2ce1997e5da14a95919f08c92942f727cc97b959f4970ff1332a65a211bdcfa92f902ca8a7371cece2be9c0a469b0ccec61717bb053acee88c4cf2249e953e8acd10e938929b5b1dc0661248929f5327d19a24c80d072c9f387c47e3145c9e5448fa0a98740369f030dc19a6d2a41294382dd6539a2239fcb26c222b29a26d3db)
(pk 9 25 0xa71893d7e41664a26ee2baf725c864b8cdeebf659f22f967cb6cd12081754c26110c753c4381c5bae44b712ab19aa3bcb98626f75318d2e0307828a3ec2019ba649a22063d8b969872cec6687e0397479fe43bab2db745a64bad90d1f3e9a2cbe9c144cb04ccb7d34489b6f170678467a6c060263f4babc6b99e4f2099454c28b091cf83300392f9fc6707ce89e9d368ec1e68a6c3b4df132e2601b189a104b53e23ddf45cb4439f19b45e6794d2a4e158db368f27b6c37e7c3b40c0a1241028759c7b1a8268efac531be41324ceeec70a7932718c9f43df02a3c33208e2159dd6f704d66a0509b4d157be4718c7c771d80c18c784ecb2b74ee26786c829b29a759ea31f9b7479f04e64e58ac8faa31b551304deb3b18c6259c07170cbeb02815dc4ec664ea8fdd38066ea7f818c4952cc9a9ce4d509a3519af25d6cb0cfbfb75ee44c8d96f73e814b70437ef9ce4e3356feefe59799)))))))
(br 174
(br 55
(pk 9 23 0xfb361d98d36438ba3207dbc91ff1bf4c95ca37b9937e619c5cded56d66e9cd6a249bbeec58ac198ad6a12b9806632d71784544ad07319dbcc12c8ffa38dd799f491954b85015253eca821bab51da3ae51f46a777f905e6649b8dd1fedd31ddc149f975229493df27b624889192dd3896de2d1f724dc149f24b798b4f9bf1c20dcbe89bb9eb31664f4462e4572eb15a7f86379f876f737ed673b9df9197be092acac111976b3b9c3fc57f5b66898228bdc25026dea9c4062b3183f0175b2b6d1dc9f30ed245390441498b9b5bdce4f987b45df61c2b4f9b5196d98b6d61532950ada24fe57f4cf25cdf366d64f790de14ce364cb6fdd0af545b074147e56dacd17f4f29f4ca070db299f842b19f080c3178b3874f28f6533c0bb70db922b0ccefe63059d1940eeea64ee24a786db667a6c2b9f05412d)
(br 62
(pk 9 24 0x19d485710ea640a839484bb34f8d814a5df6a16cdafeb8a5ace7679a159689f69856320ecf0cb1b31b6b0a06dddcec9b0456058f9b06c3512b6ec261019b5a2f2ab93cd9e01305dca7398b4a5193257e1b232c19b037ad9df400d845a4960b8a54d10d75bfa9bc59c4bf290a33cd816e487950970806678a4173bad4c67be65fe2cc5949a21d6100d94cf4c9e52a79cd968439f59c29bc034f9cc43bf3cd36ee839518f21d8c6762d365a1a034d11b82eeeb4a29cb7cdb5a2eef4cb4ce6bf716126e7c6c9b4fb09875072d93732ca27680b3503bbab333cf2c3c99112716c147ae4435a86b344b657f4ee1d0a3b6542580c0acf758ee710ad10ac6d66778356ab30e99e0a2bdb8f99f27d229931bbd7e8f669f43a529be48cf84fc3b19c6f23caea233f7d5b98e1719fac1b2596c8f839f467630b65d6615de2d86cc683e10ef84067330c3853b6b671ba0e6379a6566cafe9e41aae76e3392eee47a3a1d6647c1c5a3bfd6a52b3e33)
(br 69
(pk 7 19 0xf9324c67fbe8fefc369941c034f8d1dad177997e67c596ae6b336b36b411e466b3066c620c5ce3844f959076e6df1632e2c361d31a3ccf4db6c0615f9968def37f9cc374125392ff27d04db1b16acddd6ddd16127e0e4a9f936330ad8c477fa54c60f9b10af336e0387)
(br 103
(pk 0 0 0x0)
(br 76
(pk 9 30 0x35e93e83855d2b677586c39c8928ce7e0353ed31ae589a2920f4a8ed6ae889f496d69a70d8ae0e33eddfe143182bb90c1e9939a3c5605ff5f89eff6080badaa995458ecde49fe5bed8dbb3b0a640ac77292bf324b1013e9ddb5b2cf20f9cd2a279bbacda2ddc9610dbfc5ad8982c501f6777352c3c9f5c894560f21d256af4ff1596e1bf593e3604b720948b0b6b59a3d9cfd2ae8a9c0da78158ce6991f897fa0ac92648b5dcd89839a433376e373456a6d6763bf447fe6678db635cb3fa7d2bc42b0da3d6a6333c0636cc62b7133e4fbe9a23253e0d1f78934413fe7f824b72e54d81c9f5cda92bc4b93b21cfde62d9b18c2b4f07637c118e17772658cface20e56d1207c258a54b311c940892017ade27f1d1aa2e871b93e4bd62196204cd169a5566c112f123bff4298390d2a2395b346c9fe219f6e030943b2b3b9e66c0516b38252a253c80bac6eb3717f537e633)
(pk 7 20 0x6da2e27a6cfc48b7cf828924a05f336c2d9f2937093b60a951dff8e4edb98a4153e9fc3f1dd98ffe489415ee7fdfbe85adb4a82e73dac0b827fbbe759250c9f0b817bf024c6ee3757f6a23bbee619e7d7ede5a82ee4c5c356a5a15cfa0e7936ec6135aafea3c364fcdbbc797d248362db3083b385f31f41bc24f4dae62e4f8ec94ef93ecee633))))))
(br 181
(br 62
(pk 9 25 0x430f90c0b9c35d19c132596e9c7a767d1f81a270b39c0f9f53ebf21aca8e4fdf88e9973a325a24d654645a0b0cc6e939b87e378cc3710e6c7619a123995b7ace01ffa4d9ed599435efcab3b7f4cada1de58b41982f9cca27738d765a385a05cae70d7bf791fda88e430221a9f26ec5cee0637d7e4f22d399a21d712c4aadb804dc3d2a1d61d00c3684764fcdbccc667432e51262f3afeda2b5a8fc35c8c938684fcefe8da9f5a93e1f014aa383e2e64c018165286493989c09bab51248f822396bac7f87bd10c6607ca8dfcf8e0b36d07b4468aa94ffc7e74e4dffb6e675c948dc999f307ba4d9f885240a1e12a9a180f37cecff1bf280c1fd346603e37433626e8edc47e6d24866c5f84a6806891c4366743758ddc90cf3433a1e70072b0e659fe3f0f63b1380ae585551e30e4c2132c41f1fbcce62d5f906fad560f1623a0750d978260f16706d9e47b09cf84979895c50f29e5cfdf)
(br 69
(pk 8 23 0x7a198e87053494a83edd2b5ded0bb6a8881bfdf4c1022b333eda7517611fb55d104f24c3dd62c0aff63798063247eff60b6e0f07dd15c82da9fedb013991ddd07a55e6018586739ed94d8b05912e71ba55e63f45c03271850e7e953b3e850b4ad8bc3a1b12925e6fe9a23702edae5667947a1d9462059b318cc1b4f99c993b3049c6f9c51f1713f363b0cc4eb36dc3af203e15b66acdb18ce338cfbe3180ca6f993e9b26e65aa636177c37250502e2c9be8ffa1)
(br 76
(pk 8 25 0x4eb041a9d75bda861ec293e9efeaccaa688a74f86dfd1b81092ce9d1f9da54672781e86b579b18f486021d878dc6b9a29519d55d6daee40d854ff119dc5dd6d9b53a2b5ca7c271da493c949f15bc99e0d988791ea1cfb05e6e79b2e42d33c369b2b018cb3cbeb8a7ccf1e53c9f0d8aeccfe844aa95148681231020369ace3ced97e44acc8407fe19cac62679a24f249cd1e01e1)
(pk 9 23 0x27ce71955ba76d63b6dff876160f8df2ac5608aa0a9b3d1dabd82f307c35f150c534fb099db5a5416b1232338559b16ef79bfa332ad3e3b47156718ca1a54e668b04b406a4b14e9eac0d609bc7e8e2187884dc491df24491b85afc21a4d55969fe248dcc5676e8dec5431fedd599e4c61f32ed73e0155815bc6e79629eafcc56486e86b34c921cfe55f588f19c5e1b8241a80e491ae3b62f6683ec560aac1ed1c98f4627ff130e53fc6c64d03b90188602346fc5a3b27a7c53338d7278b5c4e2403cd62f80eab10e0b9c924e37ce48f46f93f5ec9a32589e7663f3e9250dd8b0427e70793e345c9b94464e24e86dade60fc5e12813ad562d07a54051c42038b8c6f6b893c63feb6ecd1699e6dfccc2c9b8b04364f2254d62b39c582373452a679e57e029f2a93f7c61199b5accec06beff9842cffbf149bde40f3fb5))))
(br 105
(pk 8 27 0x356d456670ad3c110366d8b12b99cd4e6c90ad8b7383d722be444e7d35ca8b6b01bbec98033718db5b1686520a69b24610bb927d00793db1938f7e13c6ca414dd0465ce48fb516d60b1f15eca3b759bf4c4902c9824030b149badb1bac931a552eb5538dac3416736db1f2c7592289b757eab2e5bd2a35c3411181ed9b6022131bbc930858ee1c43f3b041e0bfbe4374434a6b977b16c9824c93ba5c91524a858a5d16d6ef62daa63059923b4b92551ec497b55798e4e01591594c3412c7778958b059f5cc1d39bb1488451f655b)
(br 83
(pk 8 32 0xad24494f04bbe27444cf33575954fa6d0cdc403066e28c83c9e99559f41985674ae2cdb374786cc5cd86f3e18b0a5abf0ad72031397f3e0cd4c63307cadaa5371c207c5a53dac950cc09b66ede0ec92276959ccf478acaa7d5a9b5e536b9f2dc1c772fc05bc761ecb6018133ea0e4a0df16dafbc66a47a6cce8c957169904a0ea419ed4332b2d54cb5ef2bfb6d3201b169b12b9814ca4e04cfa253350129f33042d199dfca95759dc4e0f89572e4808ab674db89251ef31d94d9a8d7298b856c583c6e22f6d60a83bbc16f34d87e2b2d0f30b4301913cc2deb5dd3bbfb6762b616f24095ab99175f9ae01ca058f6c9)
(pk 9 30 0x21c34dd12c4fd28949737f2d5fb544ed4532612d444160f5f8096d9c67872a3d624b24ac2b4ea54fa4cc793db775a44975b6119f54280cdc3772b0180cd0e56288ee49694dd976a9b51e2d9fbda9ddb7f4cf189aa888949f870ad8cb9b59b00a7d5444cac639f659aa149f8f00c4bc44fb381130e69920d52a252b7145c6c054fc79f76b0133ee66770d828f8cd220f8cec689bac052a9d3346caa1292b4d4bcf9b734e669b6cf117f430cb8cd2afa0a2a68764a7d5ab694d31154cfaa0131a2efe9f4b14e8c436950f1b8569f22f4d8f27c0b8cc6fb589fb57333e0e094dad516ad5b624891648952fc30512d12f3402b601fe893d886fb1bad131b5f428a685128df3f1aa14c463a5c2aa8141b5be26ff03866ac715b4adad0ece159da5dd631db85a0333ce69bf3))))))))
(br 127
(br 117
(br 125
(pk 8 27 0x3b40fa5eb31db6b3cbd1da76bbfa7f717bd27ecd729e3b5b5114889e8f07808fdb6e74ba5ec15c8e815df570c631a3d3dea227f4749f6d1ef191f9bd4412dc7a6247a38ed70c9f1d9d0028af4deefdd8efa0be8ed0eb3511e2e7a28a623f694e366a756f0fcb42d3b07fb5bfa1e76b48ad5144557694add4b6ceb72228dd68beb72a5cbc4f36b0bca88acdb30a173b59f46f80857502a79cd174bdc68fe680a2912573caecda9d0f42a9ae336989225aea1302b622dc3a2887eab23b2dc6a6a74ed1b4c5fd9f1b0f4de1bbdf23f520b4a36034f3eab09a7d22dd96da6631bf268b9cfac02ebb45d729fc6c7edbbba5b3cb5486d37195c940a254b5c673188adc2cb9b5d1f02a0e6ad396da66dde41bdb0b5e85ba53352b8745bbda81daa3ff3)
(br 153
(pk 9 27 0x176ca3f310df1a27e02858e18535d007509b4a618739a284442a282e7365239f1b8d8694a58db6db74ebda9fdfd564f82ea812ae4bbb165b9c1a46c75f93e8de9235dd3b45e2a59dd1cae216e81ab61ae029f3786cf7ab382deec27f3169426aed5bacd3adb7f46e371e16ade7f7a91e7ce07851e89b18114a5e6b9d3a6139f3d39fa96d9c0ddb3caccaeca8f778de35c1629e060d4891c0d89a74daed299c6e9f1b2706caeea8f3b576030fe42b4afeae5c6135b633a7c67456dcd1145a6b302bc836dea1356e8b9cdaa573fac60dc789384031d14edda51ae42376773b7f09e5cf276b98c7ee757b7f2905f09c68c6773035a237bd0f58e3ccb5991ec794c26122b2cf2ee272d51cf806b3a75491fd30547b2b0b7461638723d82610a67ea5735582c54fdd80ff443f0a7933b2acc6e75870fe8f1b4f184c2bbd76313d7516e22c78fceaed65c584e1b02cbb4c8cf485667939b8cae81d0eca6976ebbf3)
(br 174
(pk 9 25 0x4a893df0d89edbbbf095c1bfe8923a62bd3a21b2bbbdbdc483f910ebfad299b67c330817fac5ec5cfe09e5a563f2aba81cad34e135723f62f70dfd59a3c2ef377b68de099b761254952d2b630ac0f4bf7c3a6d7d314088c836829ef3379b91f12f5856689b4de3dc50fbd7ac0bd98de9e611b3ada55702ea5dd8de75bb019a634d242b8970c754939f34140b6f85a08f0c125637e2c15b86c12d1342df304a927931428136d98cde5893c1202eb1d0add4f405d6e705d4b3863675893d4c5fdf7d0edd5e66e07e93d482d298cb6253ebac37944ea770d83a9e3b05b90ac4a5bf1fbb672cccbc2d30ac36ef31b68561b3f0ff893897d7b57638784cde8b595c4a075b6cc97d282f3a9f851cd2e7d77d2ae37537905115db2bacc62b95a3ed38f4088d877fa339a6c60ab3478ac82628ebfa68bbe9565614f9f)
(br 195
(pk 9 32 0x9f631153e4e8d731e14bfbcc9ecef6bfa7d0142f76310511b29adbbb5d6ff94b85b944acbb16c7025a71380cf35b045f2e7d2518f8c15f5730158b7753f98e3c0a205dad8e8b96c25871b2796aff927f63a2eab2068a24916c95dccdfe88b1e43edb540d852da3d5db703bcd0a05b92d95c6e7fced80a1d9c0a1694b12bda871d95c0bb69518bfbe644d2aeb7322ed52bb18d58f659b44e5b0d99d8a731962d2b1395ce60b580b6e254abfadb9f1d01348b0969cdc604c7d571ba8074390e9e3b672d9562d465d6ecdb9fb6c911f93e74ab39f582d3795fca46b9cd9c27e32d813c58e6eac5a5408099cc946d62d37a755642816ed082d248df70c04af2984da4f9f1cd8476429d7b50e95651280dfd38d76758e809095c038f0873e27ef0774d3895d60adb2482d769fc256620df12a1d9dc61d4a809ccef9f6518b0a3c037685a7767d565fd2251f1fc98755fd4aa3e1d4f037ad1777806cac66dc7edb05f3d3)
(pk 8 32 0xe716204b7c9d76dfdd61b3d7241eaf6564da52d9b586fd4b6ca4197128b4da58f09e976318a3d94360183ef35d92f3f1736ede699d59c161b47d766f7252e3fbd58cd7f799d9d704ded37353751764c4f0947b92ab6289c2eaf4a88c816ffb7694674112b29d4dc77ceee4b17a33d43e37a544e2569417b2858ca9fc65b624ead31daad8aaf478dc0b87c1edbcb6d2b26afe09f6e4b8ef4aca819a6e623d62c5578c66705017b403e705e6c449971dd0447f58bb4a755b1b9cc1e3b2076a47ba9f4578e2d)))))
(br 120
(br 175
(pk 7 19 0x8882c8bc5a7977717121fbd638166b9b59056623aba28cd41c28f0ac6c6dcfeec2b7191cb68f2136b357697f74774bc8c8e35d943604c508704b4b14b81fd8916a9c4516b3f85c538134a2d273167937670b7159e4aee2ee99d2f6325e3f2119dba2d6f)
(pk 9 26 0x718b4f594ab0d3f2d2920b88dda59d5a1fa388e4fb7779b742215b15c4b2f6d867db95d2f2156bc8cf1e0fd9d9a9c3568d956dbbbcc46dcad8d363819ae0d657791f19c8f4531eacde89a391ecd56669a3d4bb9da0dd9d36b37bf395a9b296a82d8b6d9bc4b7790d665b5a9f91e82229040bcb62d087ee3e22299abc9c66733559bddc58dc48ae7956966c63c9586c8231a7f3862b06ba6296962677721dc9cb69d29778fac62518cb9bf85a49a35d9c3a313e837decfe62eea3c6e689096cad796952f2e55b5adde349591f2cab290b8da2bb32b53a82386ce40d1a929b705bb7ad6948215d9895d11896e3eee0b5a5668f3172f2082485ddee88a28ef3c91b6c67577715cec275595acc5a7320d78159dd7b34dff168f3e8a735d9fc62efe24be26139a507286b89c3fb1566cfedfd1319a8b5b6b33c91a3ddcfa97b18b3c591f069591ee61f8d857a53353bd08564229e3c6e7d5999a8c55a68a2622b87bff11190a08de2bca15b1dae1))
(br 121
(pk 9 28 0x613d71aed3e5eea3b2120858ea76d5209862726c4f2f23719f80bbe2b168414f45c6e0d3e9daf687b3d0118a65dfc623adeaae52f69949beb44f23bfab36520b6cda317bb4acd228fda646e195e3ce88863faceb0c3474f5dba9f566214113c8548948f3f6944fd31d95fba0278acd8a21ebf307f434f1e4fef80887aca44f6f0b4ed9482d2b348a6d128fc29e60ffdcb4735b12bbc822b09fa62d2bf18b642d54c84d1f8951f1587f698508e8481d6809b86b5ef1e217b98bd6a522525e5771bac9d94515f4d3ee814b6574c99a91ee4451584597a3c851f15b4c29ee2b2d8e185deeaf848221b09f5a6e32da3c820d307875a23b989fc43e18fe2bf087e47457b93985ee0bc124110d6dc8e1bdcec3c42e34f0151521302c78227370d848277cd4dd587ee1b0bdc09b6aae2d13b863c58a088f75f72b108ae76149785aafe617284269da7a3bedf86992791e5a297d2ac0877c621bbad5383b474bc82e75be752751e3deeb9371c62d773d658244ab505608173b0136f94412f0e5e70ee4477d05a76de47f5a367)
(br 102
(pk 5 25 0x2d2b3c909badb56ed2b35668f23e82ad5a99a87f4e93c623d12f79f4369b056175)
(br 115
(br 108
(pk 8 25 0x5b4b8142b49cafc60bb748a7834e27edb15e3c977189e8596db3e8fc4f3e690b8d285558155a3807779f1f80edc80f1e4ce28dc6c7895784476690b48082c9cd2172663f2f0a65e2682d9245ad30a7d36b8514ff17751f1fa0380da826a5e545095dc453b6f229c864651b2c3fe063727eb55657ef11c56edd03a7925a69f6d9f4e3d2b34268b706f50f3c584c8a6d66a07535aa0d2251f695d66cd287718f28d1747c3aeaf72b9f6e43f6941a8777497d695aeeb6e0284425a22ed95d1f2b65c0af2372b5f5c7e6dba324301276d82b9d5ec1182afc5d609f8d2edb0565b792fd89a61a0b984b4578f3bf0e3065f48ae8f69b90efaa84db2bf992ef23cdab35)
(br 96
(pk 9 25 0x1148c8aeee1457e36133faadc244815b4fec0e168ee3b61ad45bb7f0a2cb61321912f47b56716105db8efb0c78da0aa76fe3f213790c76612db89ab0a281ecc61a749d8f48b2c89712dfd192541e35c8971b336e5123e30db7ad2736e148dc63b06b5a4ae516940ac3629f48ae2e25a64e939b744ccb28c25756a1f8d1769aad6a271da3e719d34d1503accac978288a0d44b0e9662be2776134a938c3fe8ec28a076df34ea3b6579097f110deb9c8936fa55aab77c9dbf985dcca97fa8bccdca21fc7713e291966ae62f56b7f06a95659d1ddb7bcca1575fd3b85710ecd8ed57922d28f233de99158868aeff10d711e5b323340395ecb2f12b42b250ace5dfcc9cb58ff2ad676b82276b90d862715a28de97d58ed06ba604efe3179d85e66b5d1bd3179190b48d246f56c45432388ba6dfddf2c48bfbb8a469ab255752e45fcd14a8475663cee9d93a94586db309939dc66b5de8d1ca35c844e1a9bfbe8af2c69d9918ad329dc26a82bda61ab59ddc4816b10e647bfd4ed68978f5865891f2a2b697b8ee8e5b1e4284ba89c7736fdae89b28b09a1b8910dc64bdaa76bdde48f5b744568a4a9bd181fdb196ee47849b6d1d9f)
(pk 8 32 0x4d9d9084d4bacc8a7f55c0b2f25d862724675b62dd36020d71bd46517053854bbdb5489e584cdaca6a952cb99b56d996c4fec31bf5b88c1475224b5b68db5e535c67e27fee91e7db62dc7a8a3ae5d2f2bce93e45990f595dae72732b350d17857399afb40597bba66a3f47dce06d69863a4fa2814f297ce9365b8c316f941d5713bbc7896386fe53e59868fd9708cd5fd23dba071e73437cb648bcb6d2fe7f6b48fe71d9667ee36699a91cae056d13b6ec299e27bf993e79ef0d2473d658f43e59bd2ee8b8cda4540e1d14e473444e6aa1a1c47c60ea068b59b5d51937acc8b58510d1503cf89b4eba2ca798f61314e473790e7de7eedb8ad8feeb4cb4e7644b34ae8f896567d)))
(pk 8 33 0x1d169a65691c876ee235d966dd496c9db636bcbd3663cbd968edfd6f824f5df3357b895a55b848a2e5997565581422116f2f6b69433435fdc258a32f470125f32d2a18b5ab970516dd22d2be884b44bd244a8c280297484d84c17348ef2d4d2195a7ed28fa8cae15c6874bd4e2d9bb3acc82b94fa3c7723debbe139f8279b51427efa5d198f0a29f699f4166f1b1176e232599bd647f116eb5e687214d8afbc6dc4229dd882edac70f6f5ace57387ed4a85368cf360529eb0ec9753b7f6db6b39b295867dbf18ad1d3125fa2158942767e2699c50b35f34793d729f797561))))))
(br 115
(br 151
(br 175
(pk 6 18 0x16efd248f424f4a8edc69719e0e05be18f41cdc25c292526b8d867c36f35618aee6af2075865756951783e0195ad2619e4aecbc4aa9b)
(pk 9 23 0x12e373c82a0e0f4784fe66893a82950fc152b3e5c80c4785534646feb2fc3a6dd3c4efea7c151e9d46788c993f3516b290e479b993e745d6a2249c0ade9b19c6771c7cefc78fd6213e08b125f26874d80cbf6113ad8b1e22d1de540293dbe9f0fe5b62f43ad6320ecb48f4e9b81e1a1d80c6f2791e051729e5c8f2bdf9dfc14aa3210a1a5c9cc227e281876eff5d689e479096e6572715f908871faa713b80c71b785c1dcb1dd0f170ef16ca27d080afdb76115e99328f23ee5b74f9f8c9baced1e4cdbecb4b83f9241f77266bd7e56f134e2e6985d9c8f27938ce15d6b2c143b6a6ab083e3700d6a0ba1c0b8bc1c1d0085f33b00d9c5a174c9246e95278acb6eb1152e0bc4494ca9803ca4a9267de67171a0e8f82ef327da8ef1e24d27326ca9513a5af9aaba38d747b926883eb7d2689ddf45c35c0aae4bbe9a79a3723edf4de4c07e3f2c02eac7abf87e8f698446120cbf621f8588f57018770e4b8ec4e432b0076a2196a433080c4ff4d7f51f5765df865cb8ff3d204f37d520f3b3ec5ae4d28385b34a6ed8167e571b4290cfa2738d689ea616cc8ee922a94c3de6c3))
(br 121
(br 159
(pk 8 24 0x7b865e648d6ae53ac2610a63e75b75cb28c1ad59f1669c4fcda7bcd9c39782797a280c4bc07b64ebcd04670a22a98829e068ce5bad6fe35c820c8aad12c4ad4da74b162f7177d930106b05c3430f193ad27f00d2f5c9049ffe08e5a0d612bf8cfdf02b7bfcd162f4bd6f962ea73bd4642d2719358d9baeb4da3fefeb7c5a0b3dc2a3e09c5ac1ad6ff3a56a0656bdb14dc51c9d8cb34b6f316d05fd228d712d94f79b368fd2507)
(br 171
(pk 8 31 0x64c6e4f8f48ab5a652b7dea076d91f8416f72b8f448bd8f7b9032396203d5b75c95a1437cfe0dd055a3b0f1e87f2b09f1e27079ae4d9d7890572d3244fc2dddc91c205dbff87fa7bd478ac6b98602cfe76b683764c371ff86d3019472d2bf2886e4ec505b9357e7f1bf879ed58f5146b88f3777105c51f36ce159e91f9d57ae46b914da3de23f4919c963fb368f0864e49e394ff2463c8a6d774e2649a66d912b0e74ff1edb9b572c33a2b7ba8f573fc8d041ea348f15cb353a410fe573f25e8fdb23e6c0606536dbeb15c9e97882ce2591456db5526c15b6571374d3f53)
(pk 8 27 0xe6a8fea41da696b16fd4a968b95476dff9a9b6d31da2f9334cfc8b84483a2fd8a3b2c64f091d22838fdd517e302d0ca79c76e6d75954b6eeae586126b4cffe0ae3f71065d4b5035be61b78cb07648eb30f552a3f25300cae555884f07881a3b2d17c99175b30c1c0caa5828be48cf523c2893409c6de0df57fc6764bad180397a6c4716bad1764ddf2a808e9d9dfe76cb4bfdc227fe1fa48af2f4a8dcff27c78032f7778fa8769b4ea0b6ce3168691ec30ec281930f2cea978065383ae5e8ed11c672d01a549e7bcd88d4072f2df7b8ed2f371d51dce97a4415fd27a6c6ee8ae476cbad2b434c307bcc2c4625e3f83b7a8c0597ce8f60e589863fca39cd654abd41e60fba9)))
(br 101
(br 163
(pk 7 23 0x332c1fe7e6cdae1a64170c96a26a3e690adb357aa5f1e7527d98033b799bce485bd2914bdb77d0523e2696b2aaac9e536cc7161613e4cf8d30fb9ff08faa97b28083c26acc926f1dce8ea8e00c1e8c559516bccde97f18dfc0714ff7386955d66fbf13d2f62401b2d3a6d610116b293d9a7fefe534ab819bd6fa2edb649d52f4a94c954707)
(br 167
(pk 8 24 0x1b4cb8ba3e47c287406e12d52f9f4bfab45b4f9ea3e4571e19b43e298789ccb1aedb8f56b3ecb2d5b5cfc503a641e0c9043e29d6b4cae8fa7984c8f37c19224da36f3e44a7b4ffc29c7e688b91c534fcbdaa3d4f669961f1e5711ea703f3e89912d3ff6513ced0c8f3691d2e576dd9ad347c194cbfc1e77f0d7256e15aaad460ebfdc52ead9b0d73fddf2e8f13ca85a0dfff16d6f98a71b7755be090a2b93ea9dffc4dad28b7de29efc8f51204c4d9a718f0f4766c56f1f747c89a6d7e5a03)
(pk 9 23 0x4710311bbcb811e3466b44771f35650ec8e8bab9c61647bd0525e6f103977fa7a3e1f6a88b2f44d3d722d4a91e3cc3c336e927102ec135c450b616511f6e2d47cee0325c2f508e55847b1f0708ddc5a3a74f13d1fd5e813bfa3271ca16b7f47d5ec9bbf091fff03f2f25fae7c36e9e8e997989f2f55184b52f759544b2b82c5783a985aff0b60e7f95d9a58acd255a0f00d32f34bf4c4741d925be4be3dd6024ba4a6425f8f53d068ec05566482d1f0191f2af307822cb0b76fdc0323a01bd0df97ab497eb05bfdc4c99b3ab090caa9b2240b80c01b682f73b6d5e05879eeea71cbd134f25e9b53118449b41791c9754dbbb262395f2f3ac4cdbc4adb901016ee6f4fabcda35cf29227e999346f737f0f0de1725f2e81da6e716e23ff08beb48938e694c714bd2e1f3cb4d1f4f008343de985c5923692cf7ca009b777ad2b55ecacb3bcbcf4da71f7209e462f146035865dfe778f23f6cff9b26f4c060289dd43ae1a7dcfc4daae07c8a1ffacff70d3e8fb4ca65755bf)))
(br 106
(br 105
(pk 8 27 0x1ae3aeb21656fee48fdfd8747adf6fe0fa4d1668fa561c22af779dcf487e300c7bf248d5d649a5ce0c386b83fd519d41f79022148711c87b30d0b9de3f8af55fb9f424f704858b904a3fdcb658adf4b94dcb718062ffdd9c8ce19c59d5aded47924fcd35c807038ed234f16f9251f7f56a0923837dc2f263869f6534492e8bcd72febda8ceb3d1d56b911e9d789d4ed0eec4176518a6f1b87c3f91bf9786e9f2497fc4ce8205029333ed2ad876cf9be75e983d5e2dc3b67d047a32f7ff69819daca5b16c2cc5f5ac9a7cfe1d2a29705e945b8cf1197de9f61379a0769a3e547868f6707eb629c2b69a72d64495aced0b7e27727dc59d9453c4101e9)
(br 133
(pk 9 28 0x34fdccb0bdc324adf12f0f69e494ae52c42dc43658f56b466949e3a1fa5e0f82b04df0b7695d53237da64635c82b30df1d794bd9a0a416db2ff41ac114d4f3ea56cc1f69adf69493c4ec48cd28e962ca0fa5582b6317e29182f32c7f06874cb1e3d4907c1fd269629576855fb82f06a111cb83ec1cfe2ccdc7fbf8f42dd189363d038f249a3aec4bfef2c5dc7a871ba3e3232fbb26cb2da1c97bfeb108dbd55f8ec0bd0e59bde6972d3a90b6c1a37dc32674c3af3470290a648b9f96c05cfe5e2fcfd665b4bdd4b33746796d88d3c5996e5e45e2416729a7f50a322482f73962c983ec18f4a8f48c8ec9bbdddd75a33b290c3fb7d5a0d6940a6f92fcd208118b97fc4a6a179e90abad4bbd57bdc7b9fc09dfc1e21992db34da23793df818d711ef65e3dd265bdd2fb60fb048e70d7237d9a5e37cf241670b71edf9ca03)
(pk 9 25 0x7b9a8f91cc9757b4da7691a5d7efe96c29b8afef125b66f10b72f3f0a5378dd13b5c1fa30890c97e9699a7327f532e38fab67c9796e7446da68e9a5aa2d74e8f91c77a2fa45aeedb59bdc9e3465e1974a5d7eb947daa15fd16da9d7d477ad2ccb71dc74ebc645c3ba2cc8750eb32ced4297acb2f3865acbd729775df94deb3f1e14dcbd24391dcef797897e93b10dbc3b2d11e867769483661448f8eee4c116cb85b3b69424bc3f13fcbda6170ff89124bd6efc1356659ea875a66f13fa65e4b9688ced1f20da9665f90cf8b4bf979078c06a320f5670b566eb7505adb9f051f94afd6a407ebee6895addc7a6fb4cca5b99c37c47c3e210deb7f33bacee37c74345c519659f545b647ece5e4179109e4791f9d99703a1c1ab2bfa7bfb5d6d319e5eadf303b71b27668f3bb4cd3df72414bcf203)))
(br 120
(pk 0 0 0x0)
(br 96
(br 162
(pk 8 22 0x326f456e0b3aadee5561334e11c77f59bdc8d5ac3a7bfd37f1fcecda8c9198f3e883bdda50cae8f4b81a757a54f27a76618d11d4e95a671fcfae2466d23d193cff467550a8cf14fe571d8afbfa548cb45ed401d56553047728928b09e912d3154098c875c6953dfe85584b051ed342d2412ae95eb327f559e4d1218fffe339e8f58624df7612ce32ef213dd4c431714f4c8be92cda48cf3fe19)
(br 197
(br 99
(pk 7 23 0xd50e9b5517f7fd2e8b9a65e6abb9ab1f30ed914ad911dd3f324fce93e3b8ec1c8b90f78ffe2ae75355de235774ecb568aefe4a68fa751766e9489c983aced45fcbd86244b6c37f9c7d55a571f70b35044fbd15f0b049c46a0dad312f75fbbe3b91b38fe77f45c97b7ce28e230b9972f1ea5e7f3b6416536dd58619)
(pk 9 23 0x7fa655e46feb269fca0d5bfab50e4a8f9298490c99e32373912cd13ffd16edaf4317a9bd0581d9f6d3fa0bad7703fcf8326d9d0997adb5fa4569d1f69d692c7906bfc7fb6d341a73361c3a7477f0583fa7e7417c23d3ffdd6a8b94d7d613059332f069efa40bc269d446d2dded1ff3f0ecd5514d2743665a60b92fb3216d9e59c84eec20b6d9f41969ad7453ab505c42dabf2ab2917619e7bc8facd85dead298eb2a5a57f0f64313a655c4395b3a5332ff5fa0885ae64ce4f93f2fb32748cb6d371bfb5acd08b1959e102d2ec330df92fdb6d0482d6a4fee71689c86eacd71a548d5130db6f20513fa0cbca2ec343b4c85043b750ebdd4d2a9b47d7bd6ab8089e50ad4afde215695d6fad3bdddf022fa462bdef193d10f7f10c2cda67d2cb34de47a7128c76cb3790c39a4cb0d2343bbe79527f44e2acfa088e547a90994a57a9bfb2e26317c6416979bf8dcfffc41d869dc4fa323bbfd4ebb60b209d58623dbe979090c4f07))
(br 176
(pk 7 21 0xcad8ee8f289c9adfddf9f2b95e46ef90365b6ec332f37488ecd561dd951968461d0cabdee35c1f77cae52d27b1e478ec7b3dde4472329a77070ef8c4fa9a12ca04801cb3cd13fc71e055be8e30e35103534f2da3bf3ffe6f017c6fbd40f6e3cd27)
(br 180
(pk 0 0 0x0)
(br 211
(pk 9 33 0x1fd6959a8b9dd0d36bb289b6da24d1d097845b7843b3e3ac679a83ac32b7dce896e4fe4139d5e2b98a8ed48188c2e751ec1a62f195affc9111cfbb40ab3430c4e98b9b64e049233e9959828121ae7530a5a083b9a7f96ef49f4bddd7566ad41948aa2ff7622dc826d6725e4bb0c091ebb99d8a279f1dc3243186aecd369a5c2db9d16ba825cef5171e8feb7d6a601ccd272b71d7f446cd46a64f928bb2f178d10bc13f1b1273b5752e1382526bbe3d4b86861f55be97926c4c4bd9f04ff649bfa397eed723bdca9604ce4d7798073574cea40d21a7c768b82409a3532596c9b7f35c35dbfb14a595916eb110c4e09292c5df6fe4716aa8f2cd1d83291614fb6da6ff294bc8c1b5e4bc8e6f0656acb6fe6258bcc91bf8e321876a1ae0a537ee4b2891cda4bccb4bcc0d844d9f5bedbba8aec10eb26db955bf91d4d9723d3e4e0265e29bf4b93fa9a5ff7c1a470772c97f8989dcffe7fa5f327fa5e9d25fde19d24fb819174bf4da4d129c9f1d2080b4bc3b3ee377d2fee7ff117d32d03208f793a7f426b50f1)
(pk 7 23 0x2921a2e25fa47fa9bfc25f8f63b9ee5cfa2eb32b96d85fe29668bfa2384a5f4d2fc5bc66586497c388bbd43837a81971cb81deac98ee5a04ced716fe037abd57a4d2ac4309c11dcdfffbdf23245de99ddf272324badf4bda4fa0b5a58f38934ed3d7189c862ddcee24cec153))))))
(br 108
(pk 9 25 0x9aff35748192d34ab9e40be5e5cd5886cc974bc970ca992f25e91218f29dc0c5a4bd32b6d325d1fdd47c53bc885a503928b4ac527f3ca443a99036cffc97a9b5613e97bff88b74b6d5d070f98a31453bff487d822b96b6f5e06a3db697cbfb4c767a550e9ffdd4cb69bd0e29d1e5d4e3b05bdd97a556445525af5bba0d0ec8e3be29685b0e9925c53c0c9c42210fa1eac32d1486ad3e89f491e972d4c9975669979e4cb43d385aad2b91d984247e259d35a6790eaac47eea673438684cb4c96caa7f9d28745531a4474310cb78665dbe97aac12533c8ffe62fffc1979b0566db41c14edf7e52c13b3de5cae7b8863b4723464196d82cb40d60877ee845b354ae0b7b9dafc0f8a70cbddce0d973868ce596aaba43c8f6aae50759f510757210ebdc1dcfcec85bcb623d2885e51e11b7df85b0896a00f4eafef9afe3f4ceddd4a8f036950713fc7adfff10d983bdbba73f97628f2b51fcc5b14bccee84dba9d4d38e90eb6d1f5c9eef283e5884b321324da3b7badf2980b6fe66f755fb4c52bf34f4e8f65b4d6fff88d0f070d05aae698f30a12b40acc473dea47c966123bf0b5e5fe1749)
(br 110
(pk 8 29 0x13b2f66b0b05a572571662d2bc7b6c77076ab4c9d9f712db89782e03787ce6f4bb0b4c8e1f451ee97b4c795dc4a3e6b92f30c7b076da7cdedbcd38c31e7e03ddaaf23d868c82ed32bbc8c33c9bcae87217bab4f756e4c8e924fc0e3b4d33b2a47b0cc95e6f932b330da6dbbbdb69f229bd039e4ae95125846fa5709bb9853e37d03a5d2f696d95d3394eabf259d50e791f90f5857455509782509e52ed357a28df2b86faa91c424b6540e87f3)
(br 66
(pk 0 0 0x0)
(br 124
(pk 6 18 0x25f85e6b30ea26e714b36825fd0f67b72d213329b4df4a92a37acd2f4bf5695f9082f21a667c8adb)
(pk 9 30 0x37c3bf5976903f2f48c791e474911ef63e757903eda1ec7b6e6069940e37da5c508ed41cf29122fe77233f1269dc8786b3484dc4b7f14b4d396d329d386d54722ffed7f4020c96dce2738a191dc4bb416bd475a08fc7924fa2769f6bd3681f21afda501c99dfcda463a62bc9bfa0f2a8b59735e3f35c8387a0fd5c793eae47f123cedc76cc81f6d0042f4bf91c86e736a4b856516b27d07ef9df89b8a35546b5841d1825e9ddeed23f4bd2299239a426bddc48e3f8f38cba2823e31e3d424beb595cde3b5e52a47569dc0503c64978ae26874fa70ecf09ed36ed90aac77e19bc8ee9d5b3e97f613738091a07712456dcda695a89d82ab7742694ed32bb6c160d37acc3e993ca547ec3de03384a88192482e876a84d13e18f69ad6b9519516d3f957a964a8e92aea8fb3037c52dfd4c8778784ed7135ac60fb452ced3096c868cafd4e776acb4cd12a3321d59f1ff087b51d90c35c4a745ac258b4a5582300e04c67261e0e88f5b34d455bab58f4df2b59f8f51f0d197f7cc756911d030ebbed55c95e3c37c7f23db4d3326941b0e4a9f88e0e6dcc3f322b0f587a6a95c8e0e8f1b72d252f4bbac49b3714eb8637cef944b)))))))))))
(br 151
(br 167
(pk 3 5 0x33b28b92ad02d86bf)
(br 125
(pk 8 31 0x9559b55d509b81b6c956d2ef6b74ecb45ca42699b226aba3f92a4a5b06d5c2da693cbb36e957925492ea64b09824cd4f035ca14bf5b0fecce7cb0f21f228892b07203f5a992a1b7d0527e7732750f8dcbf24a08ef9044f07730bb479513d24e66d5fab78c24babac82bf3f07ab71671f1036192da14aa735dc1fcc37914e6091bddd174c95cdae4e9f8514fb6eefbc82f239a55ca7c89bb3cfac3ae2299daaadb14d0499c580a3e6dd3)
(br 83
(pk 7 23 0x15c4f5fb39ccd5272fc06c1756d688ac49d23f5b6f96fab5afe568dee4bfec4bf8f29168ce48e12277229b3c957715c95dd19eb5d613ab78a64dad938f1c6ce31780cfcda2733f6e47edbcd1f1633aa82909e53ebb)
(pk 9 36 0x5fa4bba3385fdc599c9deb0d58f4707bfb223bad89e289b69ddb97f72970ed68cef38395acf17f8532eb18914568f83d9a7699eea9736a1d84d07e197f6a249db298b1db3fbab28d777788276dc1c8bf55fa6566b51d9046cc37675cf90eaa16a1672913abd2eca8efe897cc6216c7ded1d9823d96d2a9924883b098258e3a8f9b5d44aadd94b62b33c7a74cf00cfb88369ebf615d904288386c021e4959b6d3a9933c74c0caaa696dc53ec2bb20b167e05791844ad296299059923f5c825dc8acd368d741c41ddcdebf33a646cc276e267aecf241dd476bb714cb165620ecedfc77b75a90420e6d77338253ac9a3b6e5b1da1d6a9933cf2bb71208838b8fb280cc5cd89ee33ca3c7ea60039d799f8087f6fba9f433a3f1ba25b6a86c478f1c42201aec52c3ad50dbaac57262d053e97050363f3eb546e27472542b8c9e4ab6eec9d02eaad8d28fc14c4b100c9f1e228ae2e0de39d416d47700d04649d71ea6238ec03754fb1c4e4111d62b31bb392ee302b38b7ce0e41d6a0f904dee8afde5367758428a076dd76b54f9da4f129e47697324560a3f10341ad57))))
(br 159
(br 124
(pk 5 15 0xb073caec9e273794e9f16a65a5b6f70b482d21e37)
(br 167
(pk 7 22 0xdc5193d0dbacefe58d71294d7e0b00c85e182e0d7ba65b7962712f99f4a69d670f60ce1923b8182ca4a71bead6dd6a3bf3bb032451694cf95f976ce82758ec036587b5f9b9b5806bbef106e53ec24f)
(br 121
(pk 8 28 0x666cff0f75e4da57794de62af27dd5c9924df448a725f5c0c6f9df4926c248fc5ca5b638601d516bbe3de8bfc62fe99f1e0b24ad4199d297f44ab97f99edbbbefc8b91d6c1ea4b8eaba2b933c12bb1dd48509cd533bb9ec891e2a31ee1ae59cf4fc9b63eb0bfc159fa70b41a430f19c3fc64ff7102e1e01b244903d920237dc64e80d176f3de6c8f138c4cf4075999c895d87b7036101eb027168567f31244f47eabad82b3338b506b40c97e86021eca5de2d6dd72ea0977d763b7fb094c9e14c28321edb3f13daa61ab37f53369f5deaf229dedb33c8a035dbdc01aedea6c5ff4e80e4a20d4cf27f41dde3a72913a4a9a32bbca01c112537c4bbf33cd8201abca6b9138963b4db81815368acf2f)
(pk 9 35 0x6d6cd32fdd9dc45a97218c54d69b2bda151f115951f7b4b6a66785a67568db8ce2030c76fcc05aee5d42d85bb6c1efead4b676b867e1ed969933c7bc7d982b8992eb298666c3f0fc678756617cda56516e6d0320651e6cbf7680b5bc4f71b07e14dac75c46e01b3b8ffd8419fcc2dccef377d84a71e19bb0b4de0b297502d0a01f9bbfee3f79019ee8060f5a6030cc794fbc3382f8f2fdc7bd82cb2f4f93c7555cbdd636b29650a4bccebbff45fcc97cf8369e3fa39c02773f964d1fcd06aac8df0e35dfece76a3b29dff353497a78a6cf0a27c792f9d00cf9e8c4f292699dfff1be528b9bde69d0daed9462c921dd40611c3e01f78ef6d6874756eb7daa6e10c042b268c8ed5e8b87c1c4399d9a1b579fd7acbe61edc65b47d847b50f07db5d892f35f9e86f4cf20fd9fdc56acfccfbde4f36e7c41c29ef1e9102d6a7436991fa98cf3633ed6979280c807e6bf41))))
(br 167
(pk 9 43 0xcd75c7aec656fe1451740e732ba9a003a788c772d87d01c45e3f21fc6e0fbf02b68efb715e8b3e47b2a75172286eec41ff0361f7b94bfd7205491b8960f5346449e7628c5763f222f74e40db753593445fd3eae5c41a1ff6b2b83fb267e20ffbd0fc835a3feff6c5da67bd547f8fd24e65756a3e164b89cee2dded40e8f9b5ffe63ffbf549d01a17cd5d9f441992b9dedad506ffcb6efb6fad8647f247ff99d88d5acd1d324ff2b08ab929b1daa418f6fe11ca4e7d6cd0b9e6521461dd87b6db4c9ebf324162b1d928974f714a8ed32f356b922b0c9b5cdb085616c32ef3eb8969ad3f15dbdd3a770335a769966cda8fb2c8e1d2b587fcee9882db61b324064bafd039dc09bdddd3e8966d4eb86ad159542bb9107bc49db89dd4a5fecb2381be185033b61d29b4d3e4f6708f1e36d96adf327f7b9483ceb47324ce1edde23c4ca69f1dff93c172ac387c93c2d70fb2c45e1fdaa3fef19b1eca496a8fd4c8fbb56a2eea5723ffdd3b0b4d32731ba6caa0b00ccf2f)
(br 124
(pk 6 27 0xc5f7b1667a7ce7762548df9b6fa62cfc5ac26abcbaa9a888acda677b86f074aa65e6e1a5e57)
(br 110
(pk 8 34 0x11f9a14cf36b79698ed570f926b81b541a3f1db1623cc4dc0b8fda6678346ed54ba4b0c0ac5ff89624e532b9df92eff1d8fd2a9966f589536c22b33a0814563763a55c97592f9d77c1cf320913ea41cdcc292955341e993988fde2529065365895d8b3c9872215a792f1cf2fea4bc1312b07c5eb7cc9a9d3c9620cab58bdb01e7b7ed37195c761eb0c328c89394ce9f614d8ac9ef341dd48e5af7)
(br 171
(pk 9 37 0x1c7fccf07ec308a6c562509fc55c045a9b828fc461a870fe8989c52c1f169037a30c967ff58b177187b5a7c1da4ff136bcd1fbbecbde2ddd602bb206eafe99ec34d95d231e2be10b138a33755b2c148189c567312c1e2d670e277329ff7b0cb58f8ef366767f01186f4cf614ea484edace6776abfcffbb75be8458f1f8da0b8613624da99c567347bad1894ed189fe676aaba09bccf26f6b67f4e8086d3e7fdd98b0a7dd305b77139e9138b234f56b7fca69c1f07b9c043130e3c46672d06196e588291e2c327323fadfd4f9f44f9b41158fd2ebb7fd68752f7b91cda79119fe27f3f0ce8cd13b83d56dfcb13fc2ccb3648bd012255a67a3f167d73a09cf3a20b177622a386c9d791b716b2dfe17224ad9a23e18f47425979c52f568ef8b3244e57ef2776ccbee2973989b5ab65cda03)
(pk 9 35 0x1761ff9a382e97b6d72d5599da45465d66d7b5a6c2feb2aee3c8f997108fcd9e9d4f93c0df7c03f2f0d15a546e046b81af4ea4776e480def8e8567e23019df4653cc297aed3fbf92f0dd588c0be62b5df5815feb37f576313786131442cbd5b897bfc03598a21103a37944ff11c64e51469e127ad00e1892a167ceb3bb623ffc7eb345d5ba5ef36a93a75db16acd3ed53fd934ac9f0a05673b74c0de1e153e864b0708ef301a5e8cbadfe6793c16b41d3d569bcc49f4c969a32e20aeb9b1138f3b51f654dbbe6f36ffc9e0b6f9366700cde9793d3bee479b699979c9e193c76cd82ce18536d4ef356b8fbc3a74fea4711dd46e67ff27709b73e41ed4032e55a7a4f5da7d94c4710188f026f06d6801c7b2c1a6f168dd9d3a9f27864019291f363bf1f6f811caddf75f516adf4dc799de7a63281e33cd5bdfb58ec755ab2d34efe99eca9f010d892561287a551eff79c1cb3eb3b55a41fbcfab7c629b41)))))))))))
(br 151
(br 152
(br 164
(br 117
(pk 8 22 0x1d8dbbecacb1171505c6fd59a878f0cc0df7dcd94735f4717caecac63be3a871db2b8cae6d8d035df42d9055163982f99170282ed9570688bc57ea5ab9837cd4cf652f917f611c4e3acab52ba1c76432111a8e95d8cba0502beb65e6296151886cdac16b413260d38faea58bcce6ae37d9a437627b33fecfb0a0df56c817cc27732db8c0b766361805751f9dfed862382f9a3d4c4f71f11e1757c7)
(br 123
(pk 8 26 0x4fa1e137d96c0eafbc9ed40e9997f6691336ef8869f3901774eeb311d364202bf267fac262593e8a4493e72c60babe529959834b61527fbefb39a2c4d9e6d456cf0573fb70e504210aba76c8acf394eff980afd8efd06667b355631013694b2b1ce6fb0a86f0819ef21d63829fa0fafb4cd86d6f91df6efaccec6f5f9cc8933c82cd3f49c6d61b160f3966df6619f661b9887a4eec753)
(pk 9 31 0x3ae38f22e32a188f1777c4e7709c26bab2c69db1e4dacda61457e6fe35ab1814c4cf369162509f16051b17eed038c7b7072c784214706f28df225b71cbdcae6a958cb365f7b9dc4f7e62d8ced1a68fe69d1dd368b2ac2f10e5f8f12c3a52413b48532f77989d3a77d90b784d03b1caeda0d8acc64702c203f9a08fafb3c34e316cf0d4373666f7c04668efe54356c72c4be37c8291692bf98b17911dd41746ab5219928777debfb082f63a0380a07150f38abf6dbb7e85d6941ae307c8ebf65362134fac69b22e571e2964785e252b82e3f20b6b36a07189cd773e159c61d1397def1e1b2b916c58cc3cf9b0c417eddb8c842a47cfd66588b73b5c312db77f53e9d469b436c2396d66187462770cc8b2654cec1fb64cf5db6c827d0eb0c3645a6ccdea8f1c9b503b09091d6a9ffb)))
(br 180
(pk 8 25 0xc6b56d68f45c12b31597f8b30e6d877e2b36ae44a8faecaec5b6b1cbdc03730949f73410265c7e8069ed6a271da7c62157d8fd1e61b9c82be31f7c330836a4698618abf50af867dce77278223980d3d96a618d857c3061ed9e556e6c9298fc14c7070e6277dafa5cfd0d806c58ed7e777393d6a5321c70c37317464bf7cc9b26ce49be23f6db4dbfacd849f6318c723101a34bf1b22e7337bed663ff75a93c414fc1ccb41db5dd94c0db758e2d3e4162554401cf6624a5b70cdc941c8ff746bec7e3f6d7ce1c57318a67ebb3b9f4dae2198c682391060ef3e310401b1aec65cddf8ee56056e86301a3d5c01989369e23d8c664b9f877635af186e19807b598632e7b530373dbbe630cc7eeeb8d1be614ddc7eefbcd1a9f33466019e76abb718c7d476925ab9e9)
(br 106
(pk 7 25 0x756597da44263f2c986d9afd57a3279e701bd24f1fb64856aafe77d9e409e0a0716e2ad7d9635d19050dbed76793b11fbf579e4336fe35de62d7d829740757c5a3b464b1757d90b26af3aec85bf9f39e50c751d79b65f6870527aecf235dbf8661bc510cf8558b39992e3)
(br 178
(pk 8 33 0x479ce0de94b95c3a648244b7e894b607e3d3db4d72036f9243f9bd662e91d0b6ec23f7d97c6187068252e422ebecef0717c728b20f1a4f6762734befa9072b8ccc3083a4ae1ec04c943a7b6310bc89ed8c377e41cd24ba4acc47870123bc459cf679cfe43c0e6f10f507c057964a0ec645907198c5f60cc6d773e1a48f1983e0b7720ad44ec61edd42a793250efb30cea36bb63a788716750daad6ad333f8cc31bb1c9079ec4145907c593dbf8257efb7173)
(pk 9 38 0xbfe7058c51abe4f5757895936ab6b116fd05bb86377536fe55658820b8dd176dcb4e7e200c6d6a00ca677a4bf026f18d0eb50d8efddf64200185dee4587b8f1db647e4fe7055a86cdefb015fb6bea175e43f44594f490acc1170c9e57e70e9033cbedef8e4f6c338a3f8d762bd0c2bf4cf6d32baac04c68711fa7ddfabb169e5f6b56ddc7e63b9e4aedad762b1ddc67b9f047f1a7b188e4b61eddc3ae2689bacb00cfd2932cb56ac71286c77a46638eff160ed7c86773f53e5775839924f6ea41730ecaad9739a2e21d0d9cf8e01bcdbf8297cdd3b9fa648a8472a867c66f0599239005873d93ddf93bb29f38d3c55c59e611c0c1db2394bb169edd45d7b8b5dc55a7c9fc6391757ed97bc789e9ef1dc48d799e73d8ec7ebf23af96a1511e2e45fa9862ebdc5a45e5c17f4f6c9b6486532a8aebec6015fbf5ce0258cf231f53f57ec598f3da127)))))
(br 162
(br 119
(pk 8 29 0x1039b676b898b86f2996995b1eaf48b4a75b65db0d8b6136fe39521daa5190192e9d1b739771f316c6f32b8ac0d8be8fdd82e3b496fd17068a65cbf4bca91e1b4fe4be925d2892e1b4525c2b5e4b97fd7465820d45d5ed34aa3e63114ada40647bcced874123c5f8c71f1c8ac76575f714115c061b37bde6c53883369d64c1170c8bb0c8ed37b82be67bf59be7b186019b24b9f45636ae3b408d95747b08d7175192f80abf862ff5834a50f071ee73d695aa76fe47ef9d631bb1eea7e28c9d6456893db798c27b53fb813acc77e3798d933741c034d9df092febd081a9050e9a77b98b0ab6dafb171f297b8946e6ca09e43ce2f6d026c7df52f777e088be9502b79174c0bd25fff439697b7ccf7e18828461c1c2b6355)
(br 189
(br 70
(pk 8 24 0x9055eef82f18e2c9e530ea54a7066a4539629a1697ba5c1412b26d2a7532d312d5ee22aa74ac9ed2ce3129cf64bd98cef2568ab765fd7b8bbe9ec3a5f011cb0c953265598fb8d82b9014a8dcf3560f2be4ac95c896c896135c6951d352d3c5fb32ed56c37f45f312554e0e4e93d071583a28b4c27959cb160184d13d5da467af4a9860ef159bfa18655608bb5ea629f58a63900eb42155ea9b5c9eaf21e755a56dcb8ca609599572eeb2bfbe954163)
(br 77
(pk 8 32 0x1d6a65b429b5f884e5224769ab712ca601b398b9d1295c561b316824f19c665217efebcefc38039518f8c2b0cf49eeaa39d9a7bca825c625790e8c5c472c597c05a5df618820a09578097d225736b8e51f15a1dc6d26d77c033390dd8b53c897ae872162cefb1c1c557bb896c7280e018aca641690dab4ae00efc3956a12927aee5ceb2acf7eb532a97c5f673dcc3b30ac08065fa08ce0194cdd15955aba44109554a66180949928775acc856c952f96f1629c1cc9f7e7b)
(pk 9 27 0x6720aecfc729910457a60b60eae23f18bf2e7930cb322a75194b806feafcaa39698d93c64de5174e96c4abb75a0e70f16a66999eb44ff7690acebabb16990eacd96523969ab485c6f73c8571b5a7699bd5e397b93d86d2330744101a74aa64caaf200cac67eb3faae4ec1c83b354cad4f0f24fe70ab16573790ab40456eb71c64c5e7bb4a5d4ebd8caacb33d2a25bfa135e47953711e53c532aafcbed5d318e3ed2ab2326cc56521b5be252097e7919fbe12e91e65c475b19c9d415f0f9f7b3149927921fb3dc19d5904f2678c52a067b0e53aae2ff2c4ab7caa7f2b32095fcaef6866d22931a780b8bbe3961845ae759a9a7445865f86a3124905c4beb347cda429715a6eec793697c5aaf7d825cd52a550748b9a9d15eec178366242524112a3652c3182af7d97d14850e41250ad9e4f18657254c567fd19cc3cb1929533b0a5d5ecb538385)))
(pk 9 38 0x1f62d8573f20874172065530cb41a4f1041b3fe8bae5239c383bd62b96cfa4130eec576329c1cfbad1c9f7a6e487e67e31e7dcc9e90c6a667209ccaf7e420259c6267c1d76cb30da6f7711c8225a9d56904c62ba78fab6520d3cd0adf4f60cc5f83bda3f3c8c5851f37f61ae4a135720f6f8f2a5ee33a7b8907bb2d8ae08959055a63ef856de4f64226a6c61997075314d5a57f2b85127bed963795d86415be42bbbf0b4e9cdd3e4daf3618ac826375b4dee7bcf69b569becc19d1cabcfe3b5863f47cdbab8ae620dd09969eec53f62e8d7839f73d967ee7dbdfac83ce8ce720b60e9edee8419d68adcb509ba71fa7b1cbcd93216302c676355203d79df24a78c6ad30caade3862a0add99cb11744a8f2136e9ecd04a7b60a98845a4f9b06fab552c5d65b5cb6d934790b2c2aaf18a6c9ebb18d4c82ad02bb2025f618c6aeefdfa19073dcbf5f17d8202fdf4714bab2330390721975cd4553920fce12edf6727b4120e6267b88869ebb0566ca65fd6b4e1ce194cc6d52fb2c06e3d0fcd84aabb30f4a552e158b)))
(br 164
(br 123
(br 119
(pk 6 18 0x4fa6572210571e6c5be9cbf1d699951c5ff7374252b0760e0175c8eab6977d2a4565f31b5b2f999707208d9bc076551c9bca4d95b489c6d7b45d12917e6bf21a683641c241d8679)
(br 98
(pk 8 32 0x203a54e7a6f74d8778f3dd8d95b4ca565d0f7b36d3de544abf1b71df61bc577c0a7d158c5942f25acb66347203a6c8e4bffba990411fbebeca8d5f695838762b11aa992e919205ea60a9907566c67320b0c447da0a8fa348e5b40e45d31157e6d2202771888a3a991bec2ef86c7d0eb39a62ffb91ddf6323f48c6dacbf134a6c275b91eadcac8fa099431470cc370714d860541cc321066c677ced72ca41298c6cd0c19c667dc1ca6864e32baf660882ccf0d8296c289cca58e135b5a54823139)
(br 91
(pk 8 23 0x471c8d8fccf22c4732eac04face7d91d4c68c1c675f11cac23fdca9a77e2fa0993634d956996296c362590566274a8549b45319a6a68383da39d83b5c8acde720bd1a936da839f728330eece3ac53ca3d070a8b7364129a9c4513e906602539bd7e3b7b51f615c96cda634d837f617e6cde6317456f22fc1c8270d4cf3d36a46a4c907f3cd0a8ee179b4823931b0cb967dac4b1dafc6ffb1598ef2c56521612d98c33afc1c67411a5dd4c7d3b48a97f6132d9051a46af8f25b209c99e6cd347cbf6607f6729b36dfc11617daccc7839060706d866cba73e8088bc726184bf30ef8e3f2d91c4ff663a120a0e79af9f77e9b69cd43)
(pk 8 28 0x7bbb8b9f747c3b1ec562ddf2d984ad663094dfa091a7259b9819e10ae38f719e357eee6362d8e4162a114e5430de4531bf67b9899e20acc59bb90d4d8a361cdf68e02956390c1c83e501a78d1586d4fdc8e15489bcb3ef97d94cf1881bebb2c1c6729a0b1641d94666d19f1da42b62d8c675c8ac2a4586ce4618ad8b2a76f3003ee3b7d907619cc6d8b5f8ada472c52350442c646b09051615edc28a0720f723cd1c82b36726456734ab78f31bca4aa359e19e0d9bfb9ccb99562cb3b518b4a9938dacba6d7ee4766b1d6fb4b2d329562cc642c5251208359b))))
(br 117
(br 125
(pk 8 24 0x7da38deecda4f91c4a6495d1795719dc104ee3e6d5988fdf71b26fb65f5ced04d3f0e9d5da76a4c9efb9275021dfdacc23f7dbacb197f794ef993d13ae1fa3f18c5dadfa0ef35769d0266d6c80b142b932562e7d8edefa18d9df6545c6edb1b7a85433488fcae7d719dc3b69c77cec8ffd9488fc66d0e9da3f5b12a66966154b9a8a5a752fe9f1b1db4d10e34e8e130fe03ad396c9c4abaf3ea6b658c7d843d97d82f658fc81f5d6614c6ff913b26e353517533ec4edb29375d7225c4a072b905ed1f9ddfd228371a8fa2e6d71aefcc9f73)
(pk 9 28 0x737d905e7567698db395d51e67139126d0667375c2afb6cbcc828fe6aef96244456414b5b264755bbef5fc9f679124699e635acdb3be14563f479fa3179e69d48eee1da2ce48ef1c42535f4003f5c0039d50d9c67273a9fa6e46b18661fa0a5f4bf8df7f4046e8fe625613ea2e144d8a071bad51cceea0a3b59fd80bf5730eece45e0fd3a53b098db8670cac626339ca9b62b12bcc14351f615162259e23d0c1bea734a886573e80e0d8540999d1ada724efa7dd46e630ad161547296c99c4e33a119f96753b4072e8330ae38e8ea7decf5cfa6d0a8be327be0bb7c6e5beb5c71d6d5d7027d96fb6bccfd13866c4a2e75cd9eb1e7db993ec2bb6393fd78c0a29ec97467104fd8c310dad41728160ae9c05c94782ec771876b10bcebbd7f026c56ca07050676a7310cba39810a868f1ba94ddcfb0b5c55b405ea6f7ceed90146b563ae333b3a8e757940a374c27df55cfca997ccee8a96c543270360bd5a57033e9168b8ac4afd4757))
(br 108
(pk 8 23 0xf753476340eef8a67629df94b35d58e6997215082e756d398c736fb1287ea69a71e46ed6ad5d95cbfb936b9b0bf11e6a4ca6cecc713ce9d747973b5bec76c77723d3abbc9e2c31a1db19b3ac281c3a394d9b53e0a8b2ccc5ed6bf6d82a7c4a7929d8e6d2b203a16d8ac149d7221f722ca74f95da4e679e3a7463e2d0c275f5a857dac84a5a62b3b09de4f763198c2daddc76c769293e89d0e9939beca60a1b41)
(br 99
(br 183
(pk 4 13 0x1720a74aec2375db348a3f46a6f16f7)
(br 119
(pk 9 27 0xae377454d77437cb23fa4be65a9173ee04f6e4c6a5dd874e1d6da731669cb5e6b0a38ab1b9497cd147610a90ddf11eb61c77c03ee31476111c7b290bc571f66c2aea5f61799ddb4029b653bf5677d14cabe12a934f9b652a1715a05941bbb0e93f2a276166ce8f726f2a5439ea454fa776b2b42f3698d84f2ed21c88ecd6e177aa2564cc5a6e2eebab48b06984d4a398bd336877e06afe75e9c32f53eaac9fc6e8f1f355a68b89d8b016c4f20bd6c0addb3faac1790deec9834a765bae95799e58a52690fab7e495b8e1ab3b5a63e2cbb572ee7cbb393198e8b176ae52874446c5623cddf93ac709fefc8b1f6c813410a1593170ccf0e9da75790dce53f5a4561353584dacd6522c7ba1cd887113288b8b3cb199a6d6fad522afc1a6d7d49dc5816b6ec20b547dadeecf245a9be67be3a1)
(pk 8 32 0x9d3c97da52abf4db15d4aeca532667cb66ac5c0e8296d095c7e95b36318894535f96de656cd5d8294f7c43b30f62b0aab5c92f80895952a0b9970e3745ce6c73696d7ebb4dbaa7f6b314859596bb799e4a41763b4d66ad3be532baed5a9b75daf8c1d65888b182916310db6b48b4d76ad4384ee82a7d046139b1c17ad46a4a9621d18f515a3e1cb08dda6820bc8a3f79b3479b2a751720b4c56198dc9dd635769bc583a4d8dc9bca270fed3429518f8d6f9484d299aa8eeac75f86345ab994a656bb10a082e7312b6bb9)))
(br 122
(pk 0 0 0x0)
(br 93
(pk 8 31 0x3a953b89d5b95d8c5314e5fc28c34e99e310eedc6305adb58a61395f6b6d98fcceeb6e425c9db6c664d80ac3531b0334da3559b8caecb4ab1cf80561a54eea63aa1a5fd3e9137d8e9d225b65756e5f0ea6c33210b861a9e11b59bcfcdd45d960f8ddd44e79bafb27334c4f2a1db64bac35334f6c84cf010cddf028e97f3436e8417dacc67213f6644b1db59ce6d84cf05c178c4facd2bab63e12ac37522a98a67e12ab8e46e9156e5f5a8c4fadb47d3e9b0ceecf32b4dacc2261bfadb12c8a8d2bafcbcd8ecb75276e4b92b27c13617db8ca59a3133c36798ab6b5db69321dd8653d71bab71889566428f8e4be7d4da080b8adb4c95ccd41638368a0cd3f8a5f53e266b4a7420bbb76d061ddca976fa4299ca1b4752ac6369595be6fd)
(pk 8 26 0x22a0e2c8f9594a55a4facb7e8fefdc663d68fddacc5b0d32264fd4da6427ba1ca5df56b1d4df31369510a094baefd610da227315db53223f9acdc63f299284d3e6e3afdee154ea2bae952c5fa20f75a4ae5b26d7cc9b0c0d70ab4a63f3eacf6c75c5b6ddf79fd8f37badf37b1cb6c5895223f59a17d9c676331f60b93b2aad3f4fa6d0feefbab0da6a6835188ad1f212f904bf9b5986614eb94d112d8ac82b36d699069c253f71ab5df39bec339f)))))))
(br 178
(br 117
(pk 8 25 0x2b0a7c9e7d79a544e3b31a5dd4673988e4e33e7c4765aadce1982e601c4e867e8ebb9a3fa92e8218dd854bb0eca8315a874174ba55d4f3d7318667620a351e8b5f37f79a100b58df18fb27bccfd479c63680e0b992733c8866263174cf1dd90e34ab2d1c8b338546efb38fae2eb1475dc9fca23a7c8231eb8fc4e910d8ac9f2d856c633599cc1b13c7f182abe2d1c636dafa9d4b50213d9274f84ece37e305e755f73be827e5fae3ec7dbf8e129748ff365036ec5cd924bbf4155c6aa0867d77448e13f0abad3a7cb60dddb6fc69ec02be8fb9ce3ea75d1163653241bdb799fa0ac3)
(br 119
(pk 8 26 0x32c820ba2ef75bee76c9bdb5ae4c362cae250de21713eb2482f221ea5f9291e6498fd7712dd2a5fc3873a45763613ad10b6b62c8a316695d8aca8e4b91cc92b00b5bba0bab4ae971b697b4be2fbcf99d702977b82cdfebc860bb269529bf16d7e8e4b848bf96ea20ec9e4c5258f2c71b0c7eba546e71cbbf6994bcc12c9388548e61a7c330c63f29d71932ef76998649ad96d625b291cec2b23f964732f6b0d9bde63b871f51f63805150dd897429111332eb97da6f696d7225104ac6541d2bf3c9933d91e57217579bae3b32e1c87024f77e31a1b64c912c3a8b)
(br 113
(pk 8 30 0x3ccb825ce8fe3b6b12d22d34a8e18505d5a0566386675343aa891615c41f489034233a3bece6699e5099ee29564c62334bb2d8ac759b4ba261f18858c67db12e3c859ed1f7195bda59909e4fc79572088e14a5c4fa4659f44fa47e1edc76b208095d2a14dae6996b569e5f629e3599b5e2ce71e1e78c331f98d3d99213e920da88de32932566dfcbe27b42d29771e38c4cf6d95d2a7320b2c0eeb9a421a6b4d6e21a399fc741be8bda339f85f23a1d44dafeda656e4a69bdecc43ad7112c830ebb)
(br 102
(pk 4 11 0x3b2b8cc3fb359d2a8f30f52f992cb8b)
(br 125
(pk 6 27 0xb30fc72d3228543bc6db36f6e0ad23eb8a0992cb4c9a67b66a78af66c65f01054ebb8cfbc89e414f6daca4c98d7d9cc4a1b)
(br 115
(pk 8 37 0x64d8a9e3ba3e7cadb3668751a3bacc9ece11d0c2973b2971bad41a2d5fb890f2608281f1b86ce888ba0b7b82855823b8155a359a54b238749c4f124b61546b8905dd1fae4564555b378c5d7ba5c3a762d8ae7b1c8c3a54e3177e0257f5f31654bf62f5057c7948f94e59e56971b81ab40bcfd8a21c78dd4119c6eeadbe71134e3b55fc3886271dbaa547253b14de8bae53202b334cf6c913d5a4138c83aaca16e6595562d2fbddce1d433756a3b19ee4269c70e0a718ec33139dc9f66db1d8cc8345a414390edd62e3cc95fe59d771864adcfbc8cbd48fd927bb164dee4fc3b8c8762c9ec109a775fa5c1fad3adbe479dd8b45c4e7907d2e6799265ee2b78d2e13572b39f198d54f24a0a1)
(pk 8 29 0x4f0ee9edb9b7271cf1b9d725f39863a2f8c0457dac7ba2c7bed1aad4d3a62d31efc7e6962d49b5b9b2c73b323c29c70edb116eb8ba573e9cd05aa14b9870cc046efb0963dd72e76b13d163bb74873b1bce75fb33df880a4f3eb0c3b4966ee7205d316d2e145566897c760212e387f666ea2e6f2cf6b9f62cd95993cee5613d1c9c27731dda47652fb6582aced67b671499db6571597c7ec523cd5e36e94ec739f513da4e37ec59cc4b22caec559bedb6c90822b5c643c31e4797416b9c58827ef74f8289759b16410f65b07f1e7b1bad98709fb5f523f6da61b42ca79)))))))
(br 163
(pk 7 27 0x45c17698e40adf3795fdd3afced716d6b32086d5a9b298ab473eab4035dd5959557cf3e72af34a4098baf720b4d5a0401ab53f84a6e0d85f839590536bb69568f6e9c2f9492df8be5dd58134cb791ec6fd23d1f48b4d7e9b2987b1ef4db3e493c0f6da80ed327b4ab4a6dad76bf5b27b013f2af8c2afb)
(br 165
(pk 8 24 0xcc27cf9e58c2a1b299071d1d83abc164948894373e12b34825ca7a99a7f615619078f11c0639186058c6ef3fa40198eb5769b62c0962866019a7f641fae6f02d557e1bd558d958e760c764cd1b71187958a312aa2383ede0da24ca721556afd8e4e16f85d8c63a1362d769b47a0e624b16920e8e30fb156b6b0d8c30481389dc36555db6b62c8e61e2805fc24d94f630d96c8f47273ec8f7fd48f4b8128e63f3)
(pk 9 27 0x27b1894635ccf6392a6c33169737875fa2f9e4546329d6936539fa1d0dabdf94802bf0725c1301dea0425170177e854ee5356866f341c09825eeeb8e25c3a57c73c80895ee277569ab47e3b30cc62a8be5d3986d8ead5be29ab98a9e2fb162bcf90331e6da60193c4a3f299e6ec3f6ed862bfd89e634f64f7e5d9cc17725171fa7b31bec766525dcd7e0e01652fa6e7bc76dd665348b6d765731e0e588baad7d9866369b647fe6c92fcbec5294bb1c768b825f7ce5f805fa19bcd0745df609470db7e20b18635f169597f1e1b3b9544f6b6a6ad14cab01c648fdbf1fac655299748b9488f80dfa7d248b4aa53e70fd20b566d32553b94cc957f17efd32401b1954e40a7e29a789ed6d861058d5bb701a9877e09bb02cc90db54aedacc3568663f6ec9ed8c7216f7f8f0fdbbbf1fa9ed5fc530dab4725745dde7c7ea5dc9325ce63f30038fea27b31ad93e9)))))))
(br 121
(br 155
(br 119
(pk 9 29 0x5c93a415f1082be84b3efb89d0b220950a9cbf3733485147141466d2fc82372282f16d92eae491d1729535dd6186a9c82dd12320b1c94c94af997f5a3ed8695ef08bd6953adb25746218eaab45b466ddb34a4563abbef6b8b8c4f55b907ac05debb5841e771163ee26d3655a0bdf98bd445f715f1dce2091d96c7d5184c74d59529209dae77122ce9d6ea41d29b594907cc75bfe49df354eb9b4570c773ed6b893fa1004fad1167baafc82d93b82a65b66d3b43afe8c5e6c277f8a758ee7cd1ceeb4abceb4828bb05df10f51ea936b159a46c6231dfac73dabd18bcc29736711050a2b14ef91e3b04417b9dcaef6ab716e40cb11748e67d5a2e3c0dae253a6df77e5fa10a8248de8f4dcb1275aa8f56b2acb7714d9628c95616c1f705fc031705eed9a45b65ce6336485cf5a4718af7a8ae0aead2b34faaf6a886ecaa5f0591f1cc7c32f)
(br 175
(pk 9 29 0x12a4682e47cebb189cedaefc05dacc6da5fad868a2ad4b6233729a922d60a55ee8ba78dafbe5fda97e172ff9d1704ec91f6620a983f3af8f9570af071445ae58a2ef72fe54471f25607609bc839bb6ec24add883361bf7fecbf19f6b41d66bb2fe546361db6dd37c9067e77255f072956a6d3a953be9d8f730c37aa65dbdc9e5dca80a83df552df1b962025f362d915d534912fa9a7c9aefb19f922fca9b307049ba5ad7a2eefe298afb0260918d074647db6adefb24b7c0480ad4161562f3bbdd225b1153defde396a4e90073bb1787f2367278cf8a56c0ebf375c9028cc0313ee401ed95416b396db6fb5302dd9b73619f9c9f077a0cdccbf0d978be5a77bfd8dd1bbec170df14c3fdbf23e5b8ce8fac0aef8037dbbea69cf836f9bd662d2066c974efdf8cf8a16a9a6c47bbf58837625e762126f6eb6e4df13eb9c7b663d5d8cd8204c5d20647c5df7ee1ca5f5e83a1)
(br 196
(br 77
(pk 8 27 0x6d66f7bb55969d63b9cff942db108e67b5995c03318473dca8ce3308d84c32f8ba8f91f9ec1203df65a54aa01a2e52820acbcef06652ef9bc1a00cbd961ecfa8402aece9b36c066d9b819cbcfa9147d189146824919eccbf20834aabe47d8c5f39e6d7e46314bc420cc87dd2a0b854e26fcde5f06b4fbc46833d97ec37a8b8162a44c95f829056ac7290ab9c17659033032db09622eab48e61a9821979bc1a45b6ce74f71a4f2347ca6f60e5f956ce5f00c12c52ff1d9625a6d1737bdc25caa5e198dca4aa5341ebc1998da677e0e4655c7d174a8c48220a9a6c4295598e48c8e839363946ed88d067b2b8a7adeb)
(br 106
(pk 0 0 0x0)
(br 84
(pk 8 38 0x27b8ffa56edfbecb7bacdf6254d39128bb358e31a113c8fbc636f29106bc05c34e8471f1a5f82f2f2a8efaba3d6642ce106b522ab23c475adb55dfaccfa029a770ca5ee6f7dbb5caaef63a74544f0ccc481c84e44f21319053a19cf627b6b31b69b580c20a337b1c14fadb00c620ba7b47d6f91d2f838c314f5a553eb1c053a8faccae393bece0198c23fb18aad1f174dee48b60e0b0ab242ba08667d7f462db0f66d71e396598d6605e0341c64fd8252f4eaf883e9919093272573db1f4e98655d993ae18e6b457c5234c5fd0fa151e19a2fac9ec6ec7724be493180619abd8a8c94a0fce69a0e56b6753)
(pk 8 32 0x18647037641d4677c05914c4992ce4a22d78c9ef6db2c27b3a313c340d6e84a829531df9ed4aacde65529904c34e9e85c59a65a5676db6867648b6af1f1e992ef91b6b599f4820d29eb315d6c777c4a2d47c7b4d73abc5d427dbbe34a85e97e7b2229a871cdae7578632a56a339d051f14bed7e9e1eb39865f23abd2a46413efad7e8fbf91ba8b39c95fb62475d688d17d11c3675711ba2f323bec363c3dd9de90d5eb3758cc22cb0aaac5d23bbedbb86259bc165a7eb34a337f48ddb3e95c471f23e829d13f9cb38f1e9688f1d5e23ca8c4eb5302ec643070e7677dba2624ae3947db2ec55a5463c9e0b86f8cdfd1884b2abfaee8c51a462afdf991ec313f6deabc1b2f))))
(br 176
(pk 0 0 0x0)
(br 203
(br 186
(pk 7 30 0x20eb4e8f9b4afeb324904ee9ca3c188eaeaf8bf5af69f6a73efdce2b666a797ec3124ebf93cbe8de91d8428ba8b87e47c8feb965b1d172c56f91dee29a48dc5d7162b06bc77852790b044f3915d7c6e1988e0e214723fcc7b8e8bf7c2357b4d84c30a5f2bb92589f72f2ad6fe3a351f2c48dcde4723fdc0b721545c5d018c8faefa5e8b9bd076323e473d8ce03)
(pk 9 24 0x1ab1e0d37a0e0945cdfc1716b8a9cc6ec640488e59f6462bdf98fac77a3806533799eac55ab7be6f3e91b926d7d91e3e27cbcfbf73be31758927d18c68c6eb0ce828d0758907ab19d663a1511a794e7b3ed7f8e2315c8c9f7ef7af13d8eeea3e9116bab4ae41558dfd6cb1981677d3cef882ce746fcbff6279d18fad3bdcae8184ffb6d29cde7dc1c7acb16bbed0737bdc34bf57b64dd489bcfbd384377d565347fec1f37afc4183835dd6c483c1c9fd1762088b7cb1fbdad69c58b127f20f9ba2eae4ad0b20ede47c897f2f0b857838cccb3743361069bced339b3073654bbe47fdfac47fb9182f25f578e41cd3bf47119dd0d7b8e5222da782d92141994afd196ca2eaf41d820962a5e2921aedcd58a1d56b17a3efb29ddf24acc1af4090157b6ec162f02649599620d6291d7e6f45f2ceff1a1))
(pk 8 26 0x14f962df7b8bf8ea5e6618c55a72c5e5b7a2df2f82ef45d2396c8ba6ba22ba3fbe55e081e8fed8a7d869bc07e5becb40d7bb65921921e7b7619fee3e3ecf76482c72415c866ef92f58c493d5a46eb489de8f6e95a48a9dc9764557365920b58e6f2b5c17ffb05b15d646d305d96775ba4117ee4ef809ba1a0693d220b64b395bb60363d8efc02356b43df60963a2235caa8c80b815c8959652fb7a77d625d9745363facad199ef8a2794c535bce2bfd7a113ceb4165fd94a07407325cd49e8d57a3e7a9d659dfc73ed5cb173996e746ce63478c4575c8c6ec4763a990c1c02848def79b8ab4c66c569c721d338cfb2fb23e3310929b3c3229865f0aa1d6776883b394da54cf38098d33aae3de91c1b2f))))))
(br 159
(br 153
(pk 9 25 0x29a487f772907c3fdfb640936d78a79a99218eebf63cd97e553e9166d4c82d37ce31e588b2998c082e811d87b4cb1ca6091396891635a8967d63b2601ff18ae48a0b1da640614e53bf2be6e7b18e2e199943355b053af745c144e557e9d4eaa66383932028f29c0395b2019fa528bf795ea6f99560b04b140517bb3289dc4b651f3ff157e632965bcd76fb3eca57ec50a8b82577756da3c45e21b6cab01938cd278cc29d13893fd8ce8f79bbd322511798929d761f450069b006ca538fcf94dad6ac32138bb07f144e8aff717e9ce393eed1117a88bc5f633a902f3f468948d2709f291e8b23d070cdd595f63f53be8c7ab22dc4a63f1f23e6ad9c46d580c2700ffcab9b0d14355e2f0084f564379a6cfd295f98c7eee00686531ff86715d82a7b09b6e83f9c406a75a82e52198f1dbab92750581cabca2da7b338a2fb177d4fc0b07799698a5dd7bcdb2092ad48cb8a8b8f63b87bc71d976173197e5a0fe532738b29de4e3b7980c2704e593df39fe7f8f68b2ec62e2db03203053a7caf338aa8db632d26d4c76c714c9c8b4389bd1c47cecd780915327fa48320f8ecbf0b22ccbee018b44e5341d170d)
(br 104
(br 164
(pk 8 35 0x29add6dbfa67a3527f8f0cc5d5cad4b63be318f3ea35538b7666482c0243c75f949bc43ea3b2751aa03bb8b7d0d01de80a7d7457356339f46233598ecde17912034f1eb32c536352e3dc32248bf8c53aee81c4b5c99e7210eacc905a2ee06416d99e4feb31c949bd3681db75c956b33b0f23d56479c9bc9c3dc631eefa0387b6389df6431d8e57264d594e4a08e43ab2775e32751e0f5c8b733db63159e13ecad7df5f8fd7a3b9d8a7eae35cb6ec227bf21899e7b8ee5d12ba94b0c791edad84b6e8b81b1c1e3759214eb6a47939b7dbff0238287c0ebf3622df9a45b23b02e2e948ec66b50a616cc628fab5f956bbb)
(pk 9 28 0x63efe81c9f93138c45b81292ea29ad58f1c355b387b198892712665dc2dbbedd663310dfc905ee2e83443bf1be19c6796251cb9c962fddcceb10cb01671992704772259fdd4dba3db66333a782cc0dfe7d3f5323a07ce705e0921acc4f8ef71beea58f1067e605bc5d572b533cb6396dcfd20895df7eff3e95fcb7f05e619a6764673256ffd98e63b3b88b701bb1a2c7125aa1a9b1385a860fbccb9dac03d40de9c318680c77e3e2e7e88b711984eff4d8c5b665a9a438f278fb7629e34bb47a2e3b059483e414923c0603396d527ba90d1f63b7c0b81b968faece25a00d0efcb7ca7ec47a4bcdf64347ed4b6f4771ba744678ede27aac162792dcd5368b8525ac167083df05d8252fb45dc4358ec2589938c9ee8b96e67f0c7bfce63bf41db1d19598b5f2169498d0c82199fece63dc9faf4d93640b3f9f584fd6da32c7648f4bfc7296090cd70f0ec31b7404f7e3c9cfa1dcb5058bce8abf94e8c82c339dfbe2d11d5fd171ddbb8e1dfa36a639effb9206756a5d4de0de3))
(br 181
(br 62
(pk 8 30 0x26c931a0d7daccda0f1cbbd367726f27d68cb65ceaf07afc45271e9bec29d44dc63cde09df6f406c12cddf716cb6e5a3ed37d60f05774660331e19ae415ffd47724803006437a62e8972331bd7e64cd8ffefeb33df675878b4277fb045b1927bb323dfe738e23cc6524e9b713247a7e1450399e996cb6e19877ea31e2d1cacc28efcc07ffaa9fee70e8b44b47dd15c8fc8a7d6a9a2b336b64c6f34da2e678ed16051f63307f58198f713ae6c0c82677c1a8e32fbfb581ffe1ee58096936deaf0b79c6fbf08fd64ec1752addf07ae4e79ec8f04ce7271924afbc767335d677224c0d3a25955c58415e6ef7e9fe67175cec15781fa513b64bf4931fbae899e59cd8fd1353)
(pk 9 27 0x2777c0c8034dbba9ec760b5cb1817cc05b5bd6dc31bdea04d63bf16736995c9f67e4483db6c50177d3a67b6fd6c24595400391727328bc249e2eb9d7e1d879b72d2cf148d4f7df6087a3345b38cb3e99d723f37cef9eb641f4d6d8cf848f01ff98e14837ec32e74f6c255fff5a6cce527fcf6648fdb2af5987814ec9bea2e87f1700b18190321e5a7fbadbd82017f9393667198ab7e0522c7d478c47a8b71ff3384f67b346b094df3019f3fb3cdff76162ce33ef9c8fb1f829b536997f49b4ea65fd60bfe3d17139167289873c41d2ab1833612a8448f31f9bf4a67f93df5aec7acac91647758a5663c627a23d0a22f117ea5a3cd36bb62b920916abe2e8185aead973be43d2d3e43ceb04e53adbc2ae3e2e9b37bf57e1578af45d07b2d5ee70ba5a3babd268f40655e52cd0ceb589fe75a19385a9200dbf265d8283219f2d8c8f7e8cb8fff067847a048d4919dd658954afe027ebfc67470f066e249279eadfca079fadfdf0ab8f7ebcc8f238647675f524fdb063eef))
(br 90
(pk 9 31 0x333087a35f63ef1478c43e87ed9fec77e88e8f7f8fd7d735753ae3dd8eb176af28bbef9df0cd9cda8a116ce5a3180ceb196ce31ef84516d5b1eec7e99cec6ddfa550e82ed9d61f3ac9c3387f39dccb3bb1d763b16b86af73c688feff191ab1f305aceca77ffd3ceb1758f36493d23dfe17467efa2a6466a9ccf1a3d22cd8ce1e339a24edb08b5547d4d7d8fc4a317f5c453c6b6cefc79fa9b31d37d126fabe8a70780c8fca4da791e0abf4ddd8f7868ac6197453d8957e1450382c76b91735bcd99c332ff6b6dced19c288b7e862f33f43d84f3291fba2bf00cc6db3f4961e8502e3b057edb744c6aa13806bf319fac7ca02c7a789e09fd0e9a459f51a670f6eb65b6b0583fdf61ffab01a035d9928d6dd7eb97fad58486fb75138ec5d279bd82936f877ab0064e9b738daeaf179033beb1189c7043f6bfa0b2a99f6f85d73f3502d6213f629d3b90352638ccefe08b7c67d4456e81e55a2b0792af1feeafb318ec637245d1d99db2c10127b7cdd37f5213df81eb15a937d7c0c134bb7a7e04d7a9207b04b5c65be3e97ea476e363d5866019bae48fc9395040ccce1eb53ba3536e6aeaec4f3dad1165b3)
(pk 7 23 0x676d9d66716b1c0c87f9bbfb2c707aadfd718d73bbacce03fe3ab1924fb3a6dc1c8fc231c3c8a89ba9251b727fa26ea496c9120f313fde68b3093d9e75a3c662abf4528bb88b5824f2ff9ccedac133626fab8c3341c27ff6c99e35cce03)))))
(br 127
(br 162
(pk 8 25 0x8f1e83b071caec9e3392a1962e74a88f5985f731c33c1c0bdf2782c4a6f4319fdf2c2797707774b686dd10cd36756bad4861bf5073f32f9270cf72b24bdadb59904628fcf62adee4f20cf7727300dc6c2053a9ec2d20e9b9227869eabc1627fd9489e924ee384fbb20d99c7fd0066204cebf7148b6b44161841dbb1c672d4f7e618ecf3da0e4fb90fdfa7663b5596737ba0700c720b37a7b0e99cfa4f598b5c63f9b)
(br 186
(pk 1 0 0x67)
(br 181
(pk 7 32 0x1d122a776b5d95ded6533d84fb7e857f43f316d9a652313ba544e0246db47d94af1ac719cac0ee7bdae6c7dea31e7b5df79f76608e14bb7e987b5b297c9bc72754a341aa881ffb13acddf1e15bcc768b11b0b1eb7acda3900c274f725962d25f13)
(br 164
(pk 9 32 0x1a7dd8f224fa9ec73ab4ca3896db9594895f6187eddd7b456c79ecc31ee3ef13dbb948351e8276b64839f81405c676b645d1dba87c779d3ed8efd0ee9b6dd32db12a38ecf53a52d93980b8df63a4dab8e7e6458a72fb4c4614e8c4e2e9bda63b11c1d3aee9b0bf84d36fb1b96fa8e19f60ec55712a38148e8bbbedb905d53a2ea6caeed02915f65737a65567e3aa3ec8c356e6756d6417da7b1d8dd565320bd8b1f0d3473f1de3e618f3b78d9c2b1371e83a19048b40705e79abb34c40ae7b718fddd3ec694a3db70507cfd1d63c8e6d9e1d89cfd05ba800eab6ca354e8c48f2a3badb9faeaae46520dbb002e9ead2aea67acd3ae6bf6768744e73719dde6c3014be2e9862775613599ce3cea272acbe7dc723f6b2244b4716d3ace1493a8edadc6318f22566ee23eac76adb09868facfba7185e3bad)
(pk 8 36 0x4bcf4ed4a8348df66d08c2d4799c72e49b105f0bb9cd17058c35bf600a35b2b764770ae507b97845ab5dcefe59daab6ca90a5189ebc4bf0c4cad2b49c765779b0c569dd491f747d7a003d3db9df2d47ca8538dd948abb6389f5a8f85cb677c2fe06bbeafe77db13bf8bcef9b43e019788bdd04ec705dddeb651330c61caf5e303489a9b908c70caca47745a34735a77f64452b8760e7689e766cdda6de645ddf64d3ac56393ca45aecb4c96c1f774ed2c51e3b671deb44edac76bb65a0e3b8ec00e6cca9dbdf465d8894c329069cd8a04cad1d01ab3ab1c4e9512cd705a023b85e624a46ec564db276a57bfbf9df3ce541aebc439c1e27c65f4bd72ca8e05c7a4be269e2b37bbe0bdb24716bada84123279ecfd05)))))
(br 123
(br 157
(pk 8 26 0x13c4c0ab88e8283eef24a319fbe77c3bf70f017371f9265411a29f8f67f8c5e644635c5ee33f794c0bcd8776bc311bbe6326fad077999c1e7bf7a556afa75a5522db057f96d8487a655b99ee461544c86e1bbe736514c9c76b5cb02aee23f7609bd9556733872a89f24c77ba74dae2ce3b33c628fbfaab650a63b2c6a545d278917746855ee01a3e3b9f8efa6491ba54006a7774af7bfa67a31c346eb391a7dee602b3878efb69bfb1183c315dc6e0f13bedc51b382e238382cdbab6544d2a5339a6cb4373bcee5ffb24874e6ee854dac0669e533ce32a8f9c4e4c6db0fcaac74e82958c71311ad5139b058556777b1d361e15924e6e3c917c914931f09c989928b8637c040eed80c4fee8898d2e59c6dd35540217fe339371353bf)
(br 179
(pk 6 27 0xd04fafb2399e31534053bf341c089227edba69d5e69a9552341d1f11bdecc4b3de7429b482e21da7b9d9db6155ee3f0aa627c787ad52f22644e749d3677)
(br 162
(pk 8 29 0x77a74826327a3e83bac620e4ad0729279d8f43a74e85435f60a038410abf1076fdf29a2ee7f45d5e4f0354d7d9f5d606bed48dcdfeee7673dc4f431ba558ea67994ce1fb8e54d16eb91f956e8f45c5d07685c7555fb2641ab0ec7f29b9cdace3133c0870f1d7d6c0d5c39b14b1c060171c5f0fe0b014e855555e4f189c35345ca50ccd9b4a8dc03470c7297bb2676ce24a7a6d19cc639196c34472206b782c46e61b5551e3102232901db044436991924aa5f1d82efc520305504c72099c3fafc92fe8c5ed71279c8a71fff)
(pk 9 30 0xa76cd37bb2d171b854de993e9ed1194c2fd9070b0a6163e5f8e99e390fbf70a467ddfb3ae483ed8ac46a3410837ffe36b0fd0447fe394ab2dc9f4de8bbecb736139ff7ee7d6231cdf77e77158a7bef723c827e77c826240e73249df2882cf1cd4c6f7bbbead629ee88bcdd7f4ee493685854aa01b893d5ee7c2613e79214c1d0a678dcdbc24695ae4f795328a949f6724adf91b1e411dc3bf79b0a7991166dbc027beca541765b09051fdd09dcfac3dc0f58edc904b9d958acb137d77e7d41caa4f20924dffe1a3ed1a77c9d94be67918160e3939b6c73ff0a8e65395a54ffbf2fdf71e48a358acadb119cca416dbff9b0dce6534dbfc56b7d6e4a389792fbf70c978e9fef5d6ef8b5ff472d4035f0366d1f20b9ae4dd2194d77738ec1626291ba8cfa5b66cd88bd6a456dc563b3627347b0acc15f67da47bc0be679a3ce61dfdb38738d4d85904a6ae4225c8e7a23ed19ce0e06a9f588e97bae2627c7))))
(br 153
(pk 6 28 0x23c4544c9ddc1265c571ea62c645a0eedcbfc23b0547f8ab451889c79b5e62d23618d12268b9485511275884f962269b33bffa8591320756058171337636097deee763835f60adb)
(br 119
(br 157
(pk 8 29 0x1bcfbbb09617d56efaa93b96258543c7fea8fc197d8087456ef9532e99c58c61a7f1df8645bf2fc7e7d37b0ad4aecb1be3b7b8e519da2ddfe15312573bbde55c3228acfad31543cbf32aa9f7bec15a98db59be3e254b56e90dee9d6291df8aa761fabbfa633ef5799c57e7fcaaac160d078e5f6f79b073df2711a2c95255b5ffd6808b0d48609251444dab62dcdaed7ce1b8ae4124a2aaca5f85c3d9c9b503df495e8ffba82915f78e375fd34e6c8b774eec7139f41202f30ac4c3623b2fb260d3b875de76a907d96ad69ad584ff8f9d516c7eb)
(br 164
(pk 9 24 0x7214a265b4747c8f82bf652098eaf77d4cbb66d3a0ed9b5f7b91cc4bf2b14f98ae2df0c397b5a62ddaaea9fcc77d33f9b92a15da79d1dad915d618a48231c9873ee544831f1f4eddaeb43b8c6fd3ac7026450bc33c3e397b8c447dac178dd2b4ebce22751364dbba3fd51d94052aab00fb8b61c99fb590d335a412d72c390f31c620237cade19162db3caedba54722341bfff36b3185fea5b44ffc1e02add329579bbc4b7da74fc22d1eea8e3b44d5b8969d2ba3ebf20bbc7efbc24cb7936b9b507bdd3a4dc4c8fa2df8bf9b3f2fc8e0d5197e3f2dc7b5ac8fcd26c8ec70155a7414ec1525bcc377d11c341f9c98912deec71055d3bf67f914ab12cfd49ee208f46ed8fd9178f9038a9560f012395c827620ff99fdbcfbeac31f7567f8ed4d69fe8f9881864b7f93f8a6b6fcd53f0ba2e45fdd8e5fd59d5f45358663f5fb95bb)
(pk 8 24 0xeffd82b8ae3eab2923e29552baad8630d042f986579d20856197bbec556c6d38345fc7bb70dce616315eb6419bbf0fa4e85b52bffb6aba2c347dd8c4c7caed323318adc34d9fa907c563f72472e8a3da60d48e6338aed6c44bb4bb0b608c6768698f85c337bdc71613b4bff723a2b26f2bfa038bfcd4125fbd6394b08f4d2d853b7bb95219aa8fc0e2ff3aa808bdca7464f71eb4477dff)))
(br 95
(pk 7 33 0x1074aa6c1ef305dce4f188b739919bafe822d333d2a714f1cbaa37fd3a534dab4c601a0e273bb9d0419049b4f375b2411f96392f904aabf1fb19ce030f79a6d5abb2d89dd4e65a759cdfee7658762603ffc9f8efb)
(br 115
(br 171
(pk 9 32 0x3a834a68d1c95c05bfb65d66996d04d567054e9c5fe161742b117b82def856bdce6ddd71f09d9a467e09fc53a0b44481bad1bc64a2d95584d12ca7158b572532fe50551f02ce4eb8f73bdd5f3620b2a35c49fc1a6985c563f22bbe2d114ce81d7c3f0a61b657265dbef77a759e97dceaf2a5c7b26c5613abad514627e52a896134562aab1d645e0d1fc47538adeb2bb921358a55651f9164f12f6427ef91e8d889c7fe535cb4fba77dfe923d1df280cd365b2b866187f29954a476719866d23294476e56d44a716ae414192fca80a3f4f2a20090d54aee29b27e98ad721557fba7754e3ba9e9fc0453c7e8924ff83f4f9d3fcff7742e5856613f530ecae0305b4fee3ff298addd48a755a018927e61b0a09fe5b3fa831e3382a9b01ae4ffcb27bdddd23d86209594c321e34c03654723d86f72fb9ddf055cc4c462f89e1bfe7278193a3f81a8182af7207d44e898b603119d53c1a25954a69d05b52265565468d3e2e06b65775249037bf7c4f069a64fff9526c1926f4d5b8aace4512c9e9d299867ec9)
(pk 9 31 0xe3ea6e839923b05a83f350b5c527e100d365bc6538297cff64ab4a62aee47ce83b9620b91c4eefa74578ca71d9fec952af037b13aa0edd1dd2b76eca650b97faae4a41929cca552fb8ff99246ec41654efe4c3aa3118abbe9be3055ba0a30d07444beb9064148ca51f2a23c994e05756492a3ef58e4abfe7e0a66d1c85710d2b9074f07d5a0c81b1e4171a6d1f0f0768e61a3cc36a206ee0181f2a206a483b244eaf1741965ab01142e094dacdd63b9bf1f55c8328b9b129ddf64c17a34a9d6be77586ab7a1d8e8c798682290d3bfc7961dcaa54b6544584d882f07f1877ea472c4a71d85dd8b265f5aaac1a0aa902a9d655a969dd924a954a72f9bbfe3bad4a59345cbeab06bd06452af654a82fe271756b97c912a7ee483e6c593065d4eecb3d56ad3bba0d7fbadbc3b2ff382d465f2977c4b14d55ce275785b2acaee9ebacfacb1661ecaff8ff7061caab45d29c1bd47ff535fd72e0668952c1782832c994ec1471dadf3d2f89d94de520f03f2d56f773858e29b75f577ce3ff3240305562718491e04bef755b9d9713))
(pk 9 32 0xb7ce305f4fff8d1e6894abe6d8576ef115d6ce7f6e456c7463dab1ebad863d30dd652ea0cb98b458adf39c4c3fe3cfe862ed9b4e808fdb261f58ad7c670c323e36a8b7297b5d11f8b4cf22b35760c82adf2f87fdf1fdf151457194cc4896fe835a6ef8b49e39b0fec8f1db372a77c05b9b837fd3c62c7579145a898c32713fa715d9c67cd3faf78d3677edf4ea54bfc4ef491365233b991e678a987d6efa555efb24b89741e903ff2c5d6af4a9cdff2fb63aaf8cb59b74e18814e8962b26d145a49391893aa9c8ddf63a55363706951618b41a91ec29e338b73de2b924d69d4168dd1bfd9abb1caadb2898b1e3c6b94eadf30d680c248574c2fff9c8ffe2c2259da8f3fd4d867f92449ab4f10d971f2b8cfe49ff69ca839ff94d99facab33fa19271c16e46d37195cbe77b54d37ae482d0c5fca2730ba2bfecd3718661539d0cf1f4a918c4ae1db0d364f2d3a7469c675386e53ff8b17c82e491f93c0253618f946758a8039d0c8c3478b403ad0f09fcc31893ca6ad248781ffe15699c4be550a914cead588021f6fb6b65139ddd486b523e7)))))))))
(br 171
(br 133
(br 119
(pk 8 26 0x27c844225d698c4ff7b68ac0a3d4b9f2c710fb85456391f3112e52faa05755ba4bf4e7bf5eb104c7df10b548e3620abc78b62da3b54c309a3f31896e9c569d61779bc3c7a794fbbd5e5f2b9bd953695e256b25a40781f36f7059756e1143c9630cbd795ede0b70f0dce8c303e3e18ceab52a7920abf2c952be28afa4af054212d3a565597da6397b91d1ed2fb17e6cde3712e510b8cf9960f46be6eb54867cbab65f6950693ade9f159b5a657655691a6da58af6ec47a7494de47989b5c890feb73195bdeab21446e8e4ac6f1361c0f0556cf5ce0b8755b896793de74eed9369924d9f89d8a12e503f4936843f6f0181bb4a11f87f754b8adf646f50e4737834c55f05f9b46fb6c8dcee42c5ca109bd58ba1526f9c3779126b4938f4972f)
(br 157
(pk 7 30 0x11e121b6404f2b96697d2a8d338750e4ad688e6c950f4448d3c949fe9e30f26670e428174843d246397759ab96ead82069efa5b233ce587e672594c77ffda5949e8433cbce8a406c6316a894e657)
(br 164
(pk 7 24 0x62b2996d7653a0f5f3dffdbf8dc01f2ec507d4e1548864ecb8e85d30c7f109c48e417fe1c21ff7c936de0ea6dfdeac6659ab1e2a299182ec79566853971ba35d4a42a135fef699ead4d918fc72674110a6c86f729b6bd2fb3995c4a31)
(br 125
(pk 6 18 0xd2bb3c84d13a55c0c82a70689d2a4775972b9bdb5862e6c50ed844b312ef49bc3c16270d834d3f6eaa6478eb2ab4ee25)
(pk 9 42 0x7f8ca6eadaa20f068670a955d23928aacbdb1e4fea882c1a153382c1ee76cc3887466eee95ae535ba5b544d32da90fb5a0fe247ff77a7923d11ee9f3ab912d8c23e4ed6fb02b2faa22596c28ad5ee0f6ac380c767e7f81aa55ba74289e2b13c3dbc7d0781e7eb98f92a9b37bc9df234a8914f0f03c28ac4d11fff41082030766c36bb3793ddf2e07a9824b0b88688e4e4f1683c6e9b03f4cffaf656309c63077145beeb506bd3dd4c82dad0826f8875b7488ba0ba162bfaad77c4b229b53ac28d1cae59a4f10d9c4e9503d5fc0f35d8c3dbec8c9bcabb6d62b29e91ff0ead069a2c2775789d2e0f10fb988ce1b8543a58b26776cabc56db873c447a5853c1f3480cf227f38c71ab933c3621114ff0e6fc91bd659c74c033faf21c93d1fcd10c877f1e51262f8d1f63d8d72692b7d8366c42622ddd8840ba78c4f22b738f59c05b70697eb4871e4149efb2fbd2389e5f7de537ae4620def1bd8a4f85696515bee747914e5ac56dda54c10e3dc933ba9bcf90d8c7fefb15bd279791e29cadc313a758aca1d638c55c11cfe3dd38ddced33c840e1ffdee390365e62572d25734a6e5cda4a4d853ed6ca978b63df6ea2773)))))
(br 125
(br 76
(pk 6 20 0x4bca67dd44e37f19482b091ecbefa78954f648c2b9ad0f03fac4f75c4cdb556318bfc4a1b39b6b)
(br 96
(br 105
(pk 6 25 0x1426fac962fed53e4b60f834e265e3eb9904e220c7f187dd2dd93df77bc8ff70d7679deae5d853be16d33576c413bf4b9c8c366f4a8ec3ce2aaea79)
(br 115
(pk 8 30 0x1c67e29d355e3969a7c6bbda2dc57dfd4262bf032aa752a15fabd14c28172fae2082bbdf464e53aeea15f8edf6d82bbdee526496cebcf63f15f4b9f8853ea3272c54e375db4c2e38f32c7bb71e42996aae4b6c1a1e0781f965a8f65277ceec9653afd45b27971eb55df6905898d214a6759f55a5c475e75ca3bc4c0bb6dd38b5c5ab7d6ac5059f2e73c918dd13271ddb6af6d9780f3f6f)
(pk 9 37 0x16a0ba5dce9ec29bc1af4059dced06f5dce135966f62a7bfb615799ed52480f95fed43da08174305b146ef72063dfb0791eafd75340a4ad5774979eceb90c1f05bedb5bbb6f8ee57393840be94620e59bfbcef9534a9650cbdf96f7059f23736b14773f70374e3bb282dc46bb7f7bb159b2edb8f99ec4368816ee262d4cd03e4f772cdefbb828efed93ee26ee8a794c9b625bef3bf5a050f034f760a21b56cab4d921ee2857a8cadfd5ad90a9e919920fb573149aa8273379e5d78c0ad54eb6e7a953ae774136aa9b5a5cb68f8b4de6d1c423ebbddf6f4daeef7a2b29df3bb24d2cab553a107af76d316cfccf3aeaa20d69e5d67ca6a3c823f3bb4c148cb6ad0378c64e91cb9cae553c9389707f5cec1263d3aebb7f239bdb22313f3893955689854ebf1f793db99a42c7b760fca7d7ad69954f2eb2f25efbdb)))
(br 153
(pk 7 22 0xebbf585ce52ff196f63556678fd5534d6854a64793b4db6393c9dd7b1e31ff52e6d73bae2ed3e277a2598ebceb859762a797519bd75516d94e48f898933d88ffc7ebeeac8e14697fc7f191373)
(br 86
(pk 9 37 0x1b5fb8b55efb5df5c75d8bc1af4de476cb142a0b3b9a27bcf615fe52e30f7fdcc411a21e976947ef683e3dc5694137b9ffcafd96d69d12c8f09602e72905835a59668bd37b4dc429d77faf89420ff9b5dac69d72991ffee75797c8e259b5dc8ddb8b9dac269b134486d5129cca4ded2cb7fcf7de4f641105d769345f2c53b82db5a9a76107bf94eb99aeee339b2b8bbe5f953bcef294b82c148ffbd2f70155bbe66b981b7fe955cf6695f73847f3e939c69e4771334bbe80e679c7c52ad53e416dadee0a7927b47b9b9c9c7ae705dfd0a9d71b2389d9585fe47f1f538bae3ebae6d0a2b91b7fbabbafe83d921150c41ff5594e86c459ed2a6d3267c3d0a9a281cb60aad6fe91ceeab1e879cc4eff325854eb43b0edd7416912bfccf4f837ee1c5491df6b4f763f7386ceef76aa7c169562f7882f91055dd48fbfc7e773bb2e576489cff2b8286dfd4ee506cde0a64895ff3dbf43f11794b4db75ca9a792b894dead7f9961e72083761b057ea7b13ba99e393e9e51e7344d1bb60a67e9fa5dd4eb1f129d705ee9b5bbd2fa4f205d336ddb2b6c9d5a9f5b66c486ca68a3e47753689592899d5cc4ee755)
(pk 9 30 0x47992413b76b4e98c25ca93a4e55b6bef05ddd66bfb1e20dd9dfd70af5ba8ed1f23cebcfed60d05b889cc91fb6fbc8fab2ea3b0acb8269052ed2152dbae289de5df5c4cb50f3bdbc8fad2bb5446a0ff99e1b03d6a0796a4fdd92f9af4b110faa57ae0087bee7b256bc0b81f6ad12d74805fafd64b9487b4abc0f7a76078548e2e949bda55e58a54ed7581c4b895a4268b58b1e9533c4be73342291b863cebfdf587f5ab9d2a81c4b57bb984e7d3fe03e957de6938d39b94fb27b5ab9d5eea570fbdc3fbfd76d9899952ac925ceb134ae25b1a98b5275eb4a54a5feeaa67d713bb9c4eca89bfa45469b5b663551972e89954aed53912a7745acb3fadacfdaab93ecec174b85afb73a098ce7ea758a8767795eb96a9247a925417d799a4e9ec7d9bfdc1f65a5daa410f3372a9955137f9f5e475d053e105dab4e4747c1796d289954dae2571f992ef1282591da7d6d50feb7578ae95553dc1f6a87957130aeb24825b2ac4a0f8f9aad28fc82ea8fda7314cbee755295058a59247c4cf7d24797bb176a53eef7162b267cbaa3efb6ab2b79d7634f6fd)))))
(br 123
(br 101
(pk 9 28 0x775feb1d83405b221cbddef5cec5248ba39b7889ffa5eef06b15ce7e90d9305319df291c137136eb188ee75e14fad364db194ec9b143a554e93c543dd2ff25e4e0314dde733121f0f42e2ebe441694644f1c9b12cbe6d7f8176a13b9abd8e75a33f40ba49e2d2aa77dc0bca96f829ef2e6f1bd8c037781f4b9bdeefd07eb7fbe39c3ff3987882cb1293ec6976539f7c056e80bab4d393848b7ba6d3a57f3123f29bbcf73ecbc0a8d5b89bff29f446ea5e450aab7129ccde11392237d744ceef4d826d6e539f3ba3f3b1f4a6b751f1be5e2539b93510e53ac28f9ccc6827f905945c944cfa9d318fca7b644c3f3b019de23cbd723758e89cd913ff7ec3ab77266db2c9b14041656e01ca8ec4e60608bbac245b889663b2d9caa9d1f9eea63b8ba270ea1e266d957be00db29b017b854550f4a91adf12d3aaddfa0948e0ae49fab5b7d9677c4d1a51d183ce697ef09d2a7f857be3b5a9fe8c1ec6c9)
(br 106
(br 105
(pk 9 27 0x65d273558ba15579da951c943193a51f1f5fd913f491db33c140adace75117ddb4d3be039a58c5264e98c9b5196afd284e26498c2a8d63ba295390ba656a59b5b9b4dd1eb057396a855e29c710b1bbd2a48b25e4af17de43c0f1bb1d0e3e8febcb4d8e0b05dac433cedba2d265b1bbc4a7343f59b5da8bec91be7efb843f13933da5134101103ba5e8d733d2a79a68e53d0e3a7263e0af0d513861113e44dadb1699fddb33c2886fee43ca8ad77b93d2aa8b242dc8291279bde48733dfa20e9056d4e75ab6b73579724f0f0fae3b5873b606ca93c56bc38890f3f45f1c9dd055e727dc64dab4e389e928cc51a25ced68cf4e6ab1ba266de91cf4c64a132fbabc1d3d0d8791a67a080c2306b7f175516ccbf81595790c92c75f90feab2f98ce62137c40e268fcbc4336ce6e06c721eb20695326f4c9b4c17069ae1fcd36a8720a452f53)
(br 119
(pk 7 22 0x393dfa5a61d1cbec8c25769dfd38a71c7cda885d7ee5a85815a6dd1ef5bc7cef3be26b57fc82c1754cb972a2de75e44f71cb867d33c151b4488b4b8e4be8207fb70e12918523e826e981a5c4101a44ded5b9226c9)
(br 162
(pk 5 17 0x91f71cb1d2a4123b488621b79a24a20af89e8cfa2d1bca6dd0a3e9065c0339a07)
(br 98
(pk 8 26 0x25e1d1e91d6e46538d717b4293db6d30ea449446c94310b74c677a1d130eb7a5c8273035de0a7b91b1c1f0fe135c912d34e6870e904d34289ed631ca82556b9d8b46d97283b5c7c4387bef6f8dcfa7711b2443899fd2e9281ba4cb5e6f39fd89e737b43faad8a532190a5cc96d76a56e3690c8d2a1d713dc5d649e9ee876b3de5cd375c4c97325b6e656b75a98ed4f7923e8d054883b720d11f790f2f0585d423e9223a23db47c94eb236d90981a3e7a4fd2411f48d22de5b6d2af209cddff604d7a5f44c435e731f76b1ee511b252a8d1e52f632988d04dfcb)
(pk 9 28 0x192913e4463addc77345923cb75c41abe2fab5c5d3a74765dac8f3eb2835d1209bd485f22b9d5e7ac9834037720c4c8477364862e8549f9363b8806e757b2919bae8fb8858c41d2129bc0365abd94c96d689995183511a7f78eb97d945d57b4bb8546abcbdcc6ca0d77f5919936a7b894ef521d1cb6c172f439e51a5cded56d90364d6a6305a2608bbda6f706905ce0fd73b591c04df5752bb5e6a26e887d47f6ba68dd631e4c66e85754f72536b0f8732e0b1dd8e46a7ad5e0f26d68757d6af237a6d82595dadd67a899d389a6d6fab50a7ade4de4127abfec4344cf421928ba4731b81bbabd2e65b756a47a41fc8418bb5132e4350d99c8e861547dab2f3dc727f5726e887ee8dde6f44c97f97a561c29ee1f9185749e5f44d952aeb22d2e31239bc1104d536d617bdb602bbc8a3143d347ccf11a08954676044061d1cc0e73)))))
(br 96
(pk 9 30 0xca3fe3d132bd4c3669496d61518e1cd2ce12f5cde31abc3c42870798dea1a54ff3258ccf4bc7645371689c77495c8fc1a3199f480dff1537b6b1932a7fb984bd73261e368da3116671721bb191474ff8f5455b83a4ad56dd343653cb0494246c707fb94c7e7d48bc88e8f4383ce61340d461b60639e68ce632c5bf83d134ab6594aa67a75223f0d9819c8362ce0ff744c0ba4e2762722cde395ab09cfec89a5e276690eda64855ee5af5c538fceb984ffe4c88552fe110693f0e0f1dd2ae49eabd6ac5ee7069f24bfafa518431310bd439cf2cff1ddfec9b92b50fcb1592056ee96c83c16e9d9a75dbdb58550c23e25318aac8a9f4383d1305a749fa6e94d292fa5818c97fa7c7bd70abc8c975fec648dd5e8f0a92297f5ce60b4383db29506b2d1fbc252dfef0a89d95134a83cc0db5a5cff459858d967941)
(br 86
(pk 8 25 0x23d5ac8ad3f74aa44eb899ff2f16a98ed678f24b25e03007c4aa6d81ffe3644defc33dd920da54c933c1584f2efbac1e3a2240fd523bf4649fa53d207a34868f6db8b9cfd055f11688b54736d6f7c21d7b4a8853c9252a0f71390e6029524ff9e585aab92aa3489a9a08088828b489e7fe7cd30555ba1f0db5817a9907ac21598d475e9e6912e706c9f1f9df4fbe2ac4c34df7c3ef9fac9439fe64e38c980a1aadcec53ffbe6f63a13af5e0aa75d71fc5577eb59d69f953dc3668ae4a65f34ffc821e75c6e6f39855f6e76503cfc4ef923d6f817fe3f2649126d66b1c8e47f58ef92bafae65a4a544281db77112d8452c78980c95273be959707813dbe4a7ead7ef488644df24ff5cfd224da4fe591301811c2ec47ade61248546cc27ea9c5301ff2bf1c8f2fef)
(pk 9 35 0x13a5fd94bda5b6d36a8e422c7f3b1c873243e534869247ff9818925478e13e9cedace65d792f212744d94325723f6a9bd9dd6dad1829685c522d37590443b59bd3ecd3892992468b27de475ff9922a3642ac6aa6784a364bdd6d93fe264be1c2a60607c2af7c2dacf264b4d4cab2d373a7421f5a98baca4633e3a26d2fe9d6ee273dcbecaefb2453415a9bd5ff60d837a63969744fadb7b4da9d5ca3cfb412f91875c4cf172e2394e973c3256a8fc52da4ff22a3e7d231fae44b1d31cbef73ffadaaa89922d69379d94d6eabdcece31daa5c3c36bfb48a3cc6d51fa7572cb23a99058eefa1dc4bf2a216907bf43e7353ae1bfce243b59b44b7b4d207f1656289c1121551f6af672aa77087acf2f39e263de3d4c07d15f689bb81e5332595ed44c6797a4864ed6429d5c94c4b24c68924546c0e3f654973d0a84b649f7b5a7485fe6d643c55e2291625bda4fe7d2a8fcda9789a1cfd538536d641eb255920d5134b909f69532c8a46ee7da1e9192923d9786d95e24aaa91edad3acf3e6992e1e7ca1caa6f7f9923276b44c0f42614699e5e41abef)))))
(br 145
(pk 0 0 0x0)
(br 115
(br 101
(br 120
(pk 6 22 0x1faf7228ec3fad4c91395cde3d75e30a9b489e9579c687c51926587951922556c4b8757b8d18afce412add45d73854176a9065c1ead)
(pk 9 34 0x2d3c44da2dc1169a074e9131d5691225904aa5371612d99355136ecade366e6ac88726dfb966f6120ab4fe44d73839795ca6cd3530f3641e1b7ad69d228fbac7f44b4eca289b6c92261e5fa273ead53e0d7546af8353dd3617e6c1b4d4af591e8b03fbe654714eb4eb41778f2179711d2e5a89a6d2d5f2ca465bd27532f92eb5cad723b4c8257f69e3021d7b2b9f4ba90fb2692762c79a7a20b30f25ee168aa5e5e573ba9f15d85a6718987c7a62f18b55e5769a5f6497f38c5e394d4b8f9e4ea9f6d25e6f29d18de47f244edfd2e53153be1544d923be46154795f8cfa1352eab1bb0f2a712aa3c3ad94a87f0f4f12aaac529d515ca5c5d7b92ac93bfa45bc2464ab8c3e32752c8f9793e77d546e9932abe43a513be4ac3d5887888f7871d694b9b2d372db9e4c969a078992246c4cd57161479c90fce466de189f2dc7f588795715791a5b9dd0389f954f6961ca3d5ca55c6eb152349fe34936f5a154555a8932c36b9cc443a9f48a35a60a547140e9ca25ce792221d15fa4df22303ad8fada2f919dd933634c5fc272f756b16ee740e1d27b261fcb69a7651224a7233ca455ab924a6c2ad552bc9230548ab5d66f5c927ba6d0fff))
(br 106
(br 119
(pk 6 21 0xe31365b8904e4d35b0a9959289f1214a949921348351192ad61d2dcc5e1e821556b40e776509ad547c3ab9fe885137127e1f4e6441d448067fb6839a6c79147b65fb60acd)
(pk 9 34 0x11853433b89fceb845c64289cfcbc2682699c5bba26f0a2d51fb89be23c26a1c8182c1a144de15c487863dad698137fa25e8464a344ccbd64f9f3db510b6cfa62dc420b8e885d77bba993c482f27b93f9a2cd219fca1cb6b5208be7f22683516e472299c1ad571b891e8ce07d47638de74d5a1db913d2f13da5a73f03884e4233c88a26a44723bb9018e267c9841e32fa5c7e53fd6990dc33c9ba71cbc922a0ad6b16c2bd326ea7c83e4924d58b7f3aec88d8bcdeee314c57b0f944f3916d1c36f54b9e948ecee399501365ecb7f572b7de8e483564a974eae2443cae5059dd5ae5ac4f21d1a8c7279448be23a370f9dee2788f9b87fe3051178ba477ba5748c54bc8929dee3b7a775a9197ebc14a3655ba889f439ba8ceb720d0fed2ab27ad4790b85dd96fec938b8da6466f4a9a2538a474d3391e51253435658e3fdd4b70c3c7934d051e6734c6bdc0d1d051cf588643ad9961b96dff27755a1bd208df1ebc80a872f00c37e734a5f5e1b87925088fe9916175e47e69852e6347b5e1cafb9ccb1d076b58725f2255ad8a2dd1e3f11c2f5847eb27cf87254597a4ff2474395fc61d3255adde4127f138baffb13ff))
(br 120
(pk 0 0 0x0)
(br 96
(br 109
(pk 7 21 0x375e51a7f44dcec24bbeb2bb5c4e1571978de869525fbe0f1f497f5d2a0fad1b7ad1350e4784d4b92f13a269f1bf105c1a0536b96c226f3cda92f774f2e36129ab92f1c78cc943b689fd6ce313251774855649f4be44f28dff)
(br 105
(pk 9 26 0x25fded1f7a2cbc6426484d0548f19f5ee1ec3a434381af12550ee2f79f2105a683d9fe2b636b8bc88dc486ef84d053c8fb23b71b43a8938b2bbedbb7f73abc3fe10fbc43c671c9c4ba7217199cb7c4871516f9c1363e36d44370f058f07482e8919b7c2f73f916d1e1453f8aaf20a44a454e25ff8d4d6dce256c5545fc8940e6f09a64928b09e51f5730834c90356fe9a5e416dcb6792bd5a3471b152f25749bc95473e02ee3c68f2084d2511ddf43f8f52b0e239791aa13702cfa0d5a61e03caf461d1ca5ff886fa64fa513cda9c6f7699e41f57fd02c15930aa5e913793f90bfa05d58fb0e0551a9c23870d19297e91fd8f1ef129cf242c23f897bd1e8378dceea2738ed4d3648f3df13f9f4b16529d1ac984d489e5041547b8992472abdcb18737458721be98281b22699b2206f769717f5e9de9a77e55f436efa15aad322d1a915b1f709b2673d9f23dc50d688777cc914b40eab3922ceee72251a0ee14898429e5a713)
(pk 8 25 0x8f5682dd4a6a994eca71a094d7be93af5cc5317b15194d560b13a5594292f07b8f4ac9a65356b24538ce5a8f02a9b4c8a71a0ad81f1bb6f13035f8c78ec4b6dca8f5c3a556fe134c907ab708db09bb77f67d5655125e9ffae2364b9c4ed334c5aeff19ee1e5715cad647d7413aea638abb2c2e23151a6f4eeda7123ca4694e54f789bc8f771e4cf929ca43fba83c576d94e7cb6472b7c8e77750b854579527d8596e3138565e7f2caad44c841ade87)))
(pk 9 29 0x25e4be3c5502e3f537b585df3255c75ebbadbc972bc4c7737a5c0ffba0756e59d6cb297157b69c4a65fcd3865769a3f722aa27aa1c626b9d264a1c7e2bf5ad88728a51822a99fa47de10a2aab4d1f6ab6c535a1d0f14faeaaae7e775ca7c3ad3489faea05f14c58f1ebdf2c5f3af5a91381fdf4bceb9572eb7dde1beefe285deb139bda60f2982e840f4610cdf8992ec923db4ebcaf229992427d756d91deaeab4fe41ae2ca8f69b4a4984f48d0e97bac0bd68a81e339a6a687a5e57791391a262265745ac7e8727f4bcdf06ad53b63c37df4796d157d5d3aefe4cddb83594571532a4b6d5a7214c2e3977cf44b1931a472065571569bdaad23cf5c1e87950852f5a9c5f56ceeab7583c3ec39d624e906a1d0a4263e84487475a3e90928a42649b5ae71d336e1857c3d21357f13d13aa83743d5492ad47bac8c3a72074f5dfe38a0e5572892dbc4c4919287e2eb6544d03c69976f8d2aaad95ff)))))
(br 106
(br 120
(pk 7 26 0x3f0c97d46d11772bae34508c746e6abf2fe86a35c1b430fe48d584a67d6b06f9c46b13bf7f192be0aa09143f76abcef3250ef723579a24235c3c413bc3d94fec4c69ef4210e5f71fe76a0a26f7257a7b913872175cc91d0f7fcae475790f2f77ec85b649047d4677e91bb4c41658731cc929ad95)
(pk 9 29 0x1971e574b59188d2a1773b64850ef41e33cb71764abe12bb884edeb3752eb4ee282544de7e21d05b5cf73aebb7583d5c7dfbe5916b14b87724b7cad210a1d525db7463abb78ae2ba6f3fadc4382aec724a973751f36bd34898f5950b341ab5379135f1755e7775c2ac732a36997847a9c15b70e473e55a0885137a3ed297534ae255783c82561f62722438acaeaf7b8f789e902fd73690e7e710f290b0cb2fadd2e47a0bfa6f2921ea32eb764837c979f923a657adce3b2975a723f783f7d33c9fc82392b8f62689085a682648f7bd6c1dae31f1c85170c3a3f690d8fac94697a2643a110912150a2dfd1e95294b59ab96e9e9a5348fbc47ee33d11368c43619e82723eea8faa5a49164bddde2265e10e421aa086deeef6a8fcc9d31abd6c70dabd1107dee5264a45de6d8992f225de9feec63904a4fe61d5ada522227bd512bfa82dee978df44c223252a8fa3cfab93559e089dea452f903cfa311fccf8df48a2682022be4feaf2920f52d474d32f5b29a4144c4140e31369923f2fdd8df4bdc4ed57ff))
(br 101
(pk 8 30 0x10e64aaea97291236889c036c83bc4472a2fd592a5d10f14952189e7cf911806efb65c45dcac9ff077a8390f0a43f58c9ad2ec79078500dc3044361d23053d6a229f3d5f3eb89c36fe311b03c2d73fe6abe48e2575ad9aa13d692c25a29c5aa911fadf368e7d5877599e0b1316e3cbb4a8352a9161b1cb8a3d5e7773b144e4ae5257ac8a9f44c3a08ce8b7d9aeb479bd5a47fdddae64d354df5c8355593ea2614426ddb9c03adc255c7fcda3f649f2adc3f91c1e2505daba49d2ecc96cb9c6f9b47eb6d212f0dd64534c4d3fde23ee21d6cbd16fbd8e473babc5d21d1a5dceff3cbdc4f2f1d675ce88a4b3d29aaa36ec8fc95d201ddb864586c67cf91f75b860be571007133aeb4af97baab803712ba3e8741)
(br 76
(pk 5 21 0x3664a54be7921e447d018fdb6450506de8ed46a89feae544951e9d56e2595513)
(br 120
(pk 7 24 0xa6a4d7383e97f7ba992270b61f22af4a8b6be251c8c97933c1ef0c7e9794e68f7ce8c921ca4bd143d45db03cc90db48dc8ac54bdd40fad57254d125a3c62bd56b4abc55d40ed2b265ad6e25fbb)
(br 86
(pk 9 24 0x32fbcc925e15511e56d3ae225b2a44cf668e51eea7cab74f84d7d0555c15aad343bbda50422d05151f3adb40e57df6eb43b482e4747dce9f4ed6ca814fc9f7daa86c3f34df46fad1f65c7d6d5cb48728a77b4a45aab9978fa3747ae4258522c7c4a277ccf7d4bbac67d6b22d74d5c96fb689deb8f23cfccaf52f57042681d0b5b4ae4f264bac1ed4b1b9b5e4d4b82ed90aca84a255555ccf369ea5e61eb4451e799f104144a56f781fd657e93af3e3ee547a1bb05b56fde679de8935495d5ce3c9fd6a75a4ae6145b28e522259543687e18953c8dc727b96c6df5113d4bda485b70a58e778dd6a3e639c8bfa4adf706ea21e06df52fca292f9a6e5b6795bee71cb1d2ada11da52f5da1dde37c4e1b3c8b16e7d1e17df436a89fcbdad2b9411f4c9345a4f5563f1b9166d4bd1ee29f57ff)
(pk 8 25 0x8f31c5748b6abb63eee87da7f505e4c906b5a47a2b288711116cf7380fabbdaa6b6829676b4aca64bc9165736a22727b5fd8fad7d89d5e20a33e96dde8883cdacb84ad77ce884828883d2a4b13a4bc50388fbce68ad7f5b73697d3af26791b4a5e21256695d8acae2393f0fd5bb296d72e2888969f694dacd228d9de1b89954356541e5b5f75cd12175bddc0d9a2b6557242c553a038352c96729fd3ed356ea884ab68f0aea3eb4f797d584a8fa5e5b58956cd3363e264ba5efa0e5e5b6e2d34fa09d695ea1f496d35690a74bead689b249504b7d75cbf56c5e1fceb619d0359f257a92f4abda6d3576d54ab47c4c5558ab8fa4fa26b140e9507854a79a72e4cdd33365e2583febd58fa2684b4bc4ad35c9b4aac29f570fd4e412d886b513efbb)))))))))))
(br 106
(br 181
(br 119
(br 145
(pk 8 27 0x8c2377716532b467b4faadaa0d6495cbee71281af32ed3db65fd6991b923b22a7d2a5f069fbd1c964ffad47a955af5193a464c4cd216471fe254fb4c9ec35d72b8663f7546ab0eeec7fd5a1334e470e7b047d3bb3f8b83223da8a57fac56523304d76976eaeb2dd76a83265c711f5691dd08332e9a675d1b1d268bbcd735697f94a7b65da8724d3e6c47ac7d9505d975f04b9c31376ebbab4bd1efd80675cdf8f0c9a9d8fd6e73d65a7c031595ceb9f8320955a556a5f756f)
(pk 9 28 0x6fae7b06dbc8b73b54ae6481e34acd0dd1cf62bad57509abb1f95fac033ed9275b19beb73a237929c8de0b293ea391e64f5d2e10e7bc9fb5dcdac534eecbb3f2a21e2ef59d6723d37c12e760abcadd8cadc0675ab74f62ba636a8df2ed8900f287201b041e0973b28fd12758163dc5161bf3e1dc3219bbcc6135e6458df60b9d5ebb96b1dd5eab4fb793da6426a3ec54f806eac104b25098e22d0ba8e47ade216305b352d62b978f48b17cd1294bdcea1331c3c0f0b312458dcf47e634493f87d4255755ac9345676a5fc3a6797dc355f5a7ffc753fed74b26ab238f65e21c72f85baae1c018d8eecbd6150198f362b51dbaa1c45e917445f3bcd2ffb0141db3f4c1b3977f58df2bb49b5ed2287cf5babd4bcd35aeedc4ef2bb48587fa1ca3f62b92f35a95d2e8b9fe0d57c67fd885dc6f977c43ac901ac79dd775f13))
(br 133
(pk 9 32 0x2ed1f43a14abac6f918ed4d1695c9e1683fcd65b2601b4bd608556a472f8f62665874a99346215cbda8bb2c727fd1f580d42c1290a91c56658f72ec611f43e6574bfd860a123912a6a260b34eefcc563b4bbbdd12b93c945deb8bbb105bfca4fa0a256a9d7940b0933a1468fdb5855825f5aa548cae2b7dbc83d8b446cb56bda455c9b58aa8b6d1314beb45cf44a57312dad8e97326776291d82e7578245a2a3a50df6246e3f2799db5bbc01e506bd18e1ccb8e44eec4a84eb233d339894b8fcadf71e744d337ca6f16d96794147eef7d8942d870a97e5e21230e72a54f4be09738c6160258e5c01e93ac8bc6367578851c3d42d90aad4bf2f63aedf657ea75639965ede4b888e9829dd82973142c8acb1fcf5813b68d7503cbac7420d1be66c3b4bfc36257da991ef373)
(br 127
(pk 9 37 0x10821797a42a71bad4beca672248aadc8facdd378348ec77511c765627ed84d2b886cc7b2f10a5fde66c4c3172895e80c9790a3f2ceb95b92e74867eb0e730784221018e5a64ad587b5aa1cfa8fb309aadd6f82c4ad984dcb159d7dee49bc8e75cf69799d2e4f6379879109191df6d2b2a2c1a25eb338871c42ad70fccae639c9e6423cbdeb9d72a169155eb7df66f63878ebf9cbc575c87b1dbcc720bd231a79944a0b1d8be23e99a26ebcc5f43228cddaed51f7db1fac426f884e443a4eb2b27a5f3d8feabc8e89a2d8e6f0eee4ae8fb4a5fd431f5989468acdeebbcc8f0fb35d85108f76b10e9a63b9bec566f05b4a1c12a127b8c93d91fc4ba8edfd3693de38ad6bb59a62137895fd7d99da75b852b88442739ed2e47ef12f5bb18c274d45eb11621eb7db1c36e247b9bbdd7b30cef68fdc4a077a19def17f4c0c8ab35355a67875a4cb0e9e10f2bec5ad2734382f04b2d2f5f1088d3d5680e2eb29cebc6f18d08ac168737c9ecdd699507b8ac745abc36e3139f)
(br 123
(br 105
(pk 7 21 0xc5eb69420d0791ed60899684daf6da71c760780c421673048e2956569a969648018250a06293af6b5f124c937c0f75da8899780f4a8547260637738ec8d130e5348711a1be909eb2c720b694f3ad962518887937f4cf5aa5e874aa983ef5e4c3714fac5be56399e64e5ce4a30e8df712f82ef0d9275da995cc9eaf4a8861e2b79)
(br 98
(pk 8 26 0xeb4a9b55ecb638b48c639947b6c169a6067d3294e5c5596396b1e41a46658b8b4125f0872de8eeeb9508de584ded4782cce5f3dfb1f6d76b25594f55e9e56e75973b63f05a5477b5ba26347f5c657d2039e9b596e2c54c8255e849fde759732fa446eb871e5d6e621068fdb6b943cbceb29b5b8867bb66d7238dbc74663f794d3f08fb2d0fdafe9152f33d4cdb7d2ad564de997f4e61b71232b776bc9b58dad8eee67f5cb58674673059e4c97f53c24d434bc8b23398eec9ca3d10d6e6f9a47e762c52d6be4b5ab7af19263f591cdecb3eb49cca68795251a4227c91cde0b128867e792b)
(pk 8 29 0x1fe94c6219de4adb095927f2cb6288bf5d340314a31a756123245443ce34dd7eb2e98e8bcaabc3b5f7710cbcd56d6c74bed43fe20dde97d2adad8eb5ca318792ec991c128cabc633b6d65f650ab1c8c1e9786812bbe6a5c1e2b6397d9401d374a1cadcc491c7dbbb247e97237769afcb2cdaf81a5d560fa90ee85ba344fb428fb04ec64c1a56ff66ef591d2e773dca2149059c5942455bd2d19443fb1df5af9aa0db508a3dfb2133d83c36d8552e49169f78e09530f35be0b1d9bbd680e0d7143169252e2e8274817ce14c8daa6791fac85ce6f66c38ab394f0f7ed6a5f29b49be79d78eb435ab9de66f4388625c727b4824fbaf13d18a65a18af879b5a35560b06f1c3867647fbeb14e1e879518c16c79785)))
(pk 9 29 0x1e4c97d97d6ac7312469519242ff23bac2ae75997d952a8b9fb920eedb482ce689a3ebb0f508f41e0eef2f594d45e64b48f4068443d4c9c4cde21cb3aa30ee1c8e2bb92553c670348c12ea23d28df378e4d2b26f2f46764a5513651034ba55a6f3d264e1cd23f5f1e67fc42855f5c2a5f2d5ce4704854be7143688baca870a0199518ac772f07ef25f6d967d4fe41a224e4f915b4a1c42144bf5cd143835a486d9b57248e3c82e589779535a584dd48ece61389a07eb0ebf5a314de97d5e239514f24dbcb6511c38df1928e45c65f6bc9b4c0c374f65b88b41a534df0259ccb0e847a1be8443965e13d0e902f89cf8150ed96427cd34c9bb9f7ace701996818a6d52f04abc088fc866e3973a5e3b054647e3ce2d44a8806090eb0336b91a7449c72caba69bcbeb53e835e9d486874f035d6970f19200e27a487558e485a69790cf254424c937cb365ca8b31dadf3ebccc900c1e956291c4f378737a5e527a4904a3ff63)))))
(br 191
(br 119
(br 123
(pk 7 28 0x334a4e497471d95fdde87eb608df3ae545b0f628be2a11f6b45dcf4d0490e033ad1343bd5792f94cb6f88b107afecadc12cfba2d50dbcce19155bccb6df7d636beb7a4f85779123870e5622cdf3bed41e6d67241465588f1dbc89e9908567aaf5a8252e4605ca8161e3e5da44d081d02f0cb687d622cbe0f1bbd61456a625bf829dd1f486ce50ac4ce28b2137abd8f2f)
(br 120
(pk 6 24 0x56f1e5f6d64490755de624170e44c0ec4cacc7fe31ad9ffc945c0b692537bec3b65648c99755abc649121dbd12becdeadc7e68879a46355bd238ba6f5783d088d1f2f)
(pk 9 31 0x251e8b61b2190f5ba9cb49bc89bae296a6f75324547a6f699be0934d79d67a37e9879d65d0b656d6ef5a482095117a8b0bb5e32f2a3913c71ecb899213d6ae90e486be658a83d97497475df58c7d48ba1cd1318792e1d0dafaaadd17d244c9487064ee150cd5bcb5abd5a0f2b8f3291cc261efb225b582cde64b4c72ea3b73ca8cb05d4d0641f77bcd23d6630788f972b23c2f0979c8f471f8e4766f224ebdad185371fad8ab7c6d70c7c3393d628dafa61c9ed5908cf2f9e956726dbb1091c2297898241598d5713e734d9663378e8765d34d7863215d87463ea08bbd93379137471d5f4d96b0f58c7e7686cf90ea5c89639dc43ea4582cde2e9920937c5f951168ca688796153120b8ba1ecee33fa83e8cf44676e4948a65c43c9f593e6f87b4d1cb9d2e3f89996971fd582c1bf0e5634c3b4d9275a11eda88e4a94b4f5b1c56093d4b91dded62ec1ba6b4d121e17d1ab6501c8697ea256598ea5a2f7990884b5d394d3ce69af0874bd0c9ca12690f1d6a5e6af312d17825d51ad8b687349a4974611eb34a11becb1c752ce4d31341ff0d27d8f5de50e86ceeaf32a30542c2bc7224de432f)))
(br 133
(pk 8 33 0x1a1b9cd3c55d874362169b7d2e72dad8bc81ba803c504bd003391559865434687bd2090aa3d76cb55d3400f4f78b45d36b69ad156d9058b5d626975f04450d8f4d785d23ca91bf611e3b7acfe35ccaffe49fec4b1b6b7791c3a1b2fbed1876de4b9281ea35b3875593c5a4105adf636d62545d2e6f3bbbdd48ed2af670d28416c54b9055acd7a33b291df62546af16f988401e9c708601b2d762579bef2b248747b98cb37ab43db1829ff63460b905d52ecd7df58878f97884f44afb6953)
(br 127
(pk 8 25 0x8bf1bac2b6f9bdb5b2ced0978c82ad3ae7e5690472456da908fbe5e77daa1ce66df527b63b90f52e0372456cb77bedd76620dd9d48b11d8c97cf6d356a8073b5971e27bb963b4b6d7671c7b2c824f3aed620ad9cc01d983fef97bed289661ef33aceb0f7ae22390543cc79146b6b9edd48996e3c45d98b6ca4127a26f33f25faead3ce5ebb0b2f1fde77750490cebfb378df69905b58951323abd2aeb8c69e3b25cf475f4fad6a6e91cde7ded66d63a57958b5962ac94de95879ecfb4b8be8dcc2091c793db5f18678c412773d8fad18e16e7b43f79bd1b6c148b2f9f)
(br 123
(br 105
(pk 8 27 0x893ad2a8e77048ec1e4ca1948baaf4b83a876dadaa2ca4244c7a935bfa1b27951a67059dc7b8aaf14e9887d64f0e8ba9703f97dba7700e54e6091a2c70fd222456f34b5a352ac7390b68b9799463b2c3f593c0b93d12345959c51de5c87979bce614ad85476bd5aaa277057acb7c3eaf39a2c0bb649461272b64123b23981abcde0f0aa5cf4e6db48a5ea67590ceb13d160ecfbfa77338fac0ce6e28d6a091d83a031ce2602795b6303393ae5ce1d4495339dc760b82d6a977137c85a7b582da561d56c74b9cc2aaf3baa26737d1307bac0341)
(pk 8 27 0x77a123b9c2a9137b2c4377f5a54774629f5c2b0a36a77cbc7a1e1fc38876b208dae5ead8a6feb73b2b1c6b91c0fa30a8bff6a68f4df16892fbd2af0ba467591f0c4504d1321871de5423c8b4abd1147bbc2a1aea54d0f0d743cbcce0ba22bfd6233f2636a9be1c1ed96fe090581636c5699d6eeaf2111b488faf297243a3699baaf378a88c1e5a169bc8cd38f2f430a6d642d2e72365a5e0f12a1c4656b51d3981d697dd35b60b11a90504ad42b3b14f2e27a3917d321dbcd3dac82af18c412534f6beb8fad3439326e91d5e1bf131daa657e993d6ba7bc2fa375b98ebd2ca44dc325423bce66f46438af2cbcd21dfad0e8c56257d9172d1d824f42b73959f))
(br 153
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 110
(pk 5 13 0x32e3c1e152258ad366f59e9c60f23a789fd395f61b)
(br 115
(br 105
(pk 8 30 0x4f7a0b962c51fbac383c4f32b2e9a411bef34127a7c819b16505e6e4913c3c1f460b2e482d362aac1f058a7cadfc3fad87b3b995920964ccb757243d82dbfb643f9dc12c997cc92e891cb2f83cc90fe090f6771dcaabc46de21c1f24a3e304f8746ca09174c4aadbfb64be953af59927737b26af4704375a696e1d2fee71743dabcebc7130e48e5c953db96fe9dcf6bd55abc5d19c3d6f91d1a6f44d2ee30188c0bf2db2d3739241f609561e65974d3649bc121ed2e1dc578d487284ea62e5316548d7aca1365a932d925f254ba74ecb07c3f8282d93048ec8e862f9f22eba83e7720652e362824372f83e40cee091ef1cbfad4cacb67f0e83e40cf4125f1758bd3b9d18147bc75e2314af878f5955e0aa89123932bab8c1482feb4e269297012f50e9)
(pk 8 24 0x3894677a7b34f4c927eb4eb2ea26ebd983c142dcb5be71e92389e33cf875a6ebcc8f49f537483d092e4111d9dc8eb99372e343b487fde3ba10181401a125faa26d4b20b293ce4ea562b6cc3a990573fa42b2d32a54f46fbac388766876cd947e9146abd1369b57383c871fae5a49fd3214b33483d962ee716abd09a50e8e0fe43d990b2c75b3b56a59da49074ed43cc9c886219f0228c1eeba1d6a2137c17be3c9721f3))
(pk 6 23 0x1f99e7a155582cee731aeb50f6cb31f8d054d087d684c916c74d3c323ff8eff6951047f76ad)))))))))
(br 186
(br 162
(pk 7 17 0xa67b7f9bc192127819ef27b7922819cb7d9fe2ad4ad8568237a17e816315aacc1915bfd9679778521c5a52b3217d8142cf20cf99a564291da1c28ae19ab39b4bbc9effd9c1cb3996be47279042aaf02deb8b4b181953)
(br 152
(br 159
(pk 7 22 0x1e669438193c8e5ff2f32e2e69dc83afd64c158cc518c7514d2f37f9fa9916ab71cb4cfa7e657622597ab5ad47e4bdfab90500de92f452c45dab3cc3500b2f7fbd25fd4b118cba19ae48a7ef1006f365829faab7116a384f3f1b00631f56f1bf1c63bcdeb4c03378b73c817fdb2633ffab05935795e5d2c48e8b)
(pk 9 27 0x16b95560b64c4a5a8db146ed93fd7c476f3fde876cb3d8be5a12b282e2e8b49f961faf4a4b6ff051d91c8fea0b378b49f2f0ba472fa32ca1b00c6200c35798f67b391561d00c72be624deb5c723dfe2ea5eb118cd5058e828c7c4ca3d8063fa650ec764d5e889159fc1d312999e565cb28079a18c16ee4f638283db3d930d381d05a3ac60e8582bbd6b3286a8c80502fc72d2f631b6c6031fa2e05198142ce4864fd6d600fa81676278f6f4c50ad0c3d8ec16ca67b88320aff16e5ae587f27b5b4caf804475fa452086622c7a7b1042833317b4cf1ee55783a9e18d1ffe5ba2c79ad806ff479f4191b1e91caed31fbbd9a65c794c9e1ed2f1db6b23c66f3058dd223dea7b1ba64de052d367a87b00d82c706601b351ebe15ac4ff7520b34032dc5f47298c70fce2886be726bd4cab5813174eab1117820b23b28cb0f6018ec21302645b445d6097cb145dd4165be9114e4daf1eba8be86b50f67d4682d94a60eb6b0cca6450596eee6f865852f8ba3f45f48b52e8c8b746832ea0b86cded955a5ff679))
(br 172
(pk 9 33 0x97bbd0c3365cbc2dd3827486fa082e218b819a1c710eac573d886458fc828b83357b819ba0f94c923745c83a7cc22f4ed64bc7f949165e49d265c5d56155ab184bd3d85d2d31c8dd56e49a7fe9a691178e694bcddfa0ccfdad0ee12b559b6b34f99faad31aad8e8b8f60fe5a9b80c42abfb0ed8a33886c60b94cfd2792748adf6c70c819573149e8c97aae5c3f749c5192567d4c731a7b0582ebe953785f6c45f3b1b16f278dc9ef34375200e54019192892529565278ebfd59c94c461b9fa8b4a9578f1e3ead557a61b98b3d85c5f55fd83f5fad3fc539da3197c3752c983e76a1bbf2dc927b7d569ff6a3f1f432c77d895170cc377e9ffd47eed7a4840a7e8fd3716f49bca6cd1d97c0a9ed9c8d6631a786627f57d8b365632796c8c56ff778c4a6257d8665f0e1ca5e0cba8c78af2086849ec61ec68ad8c6f23f95308bc06fb02f3d815f69ef6b25c146f8e4ae537dbcd3da092e97f513d8cc6f8e4ae460fa1ca52edade6ad217d8064a5794e5f117320b8ec57eac8f6305a5efdeb8d3fefb75d72198b6cd4b866fb75d5a79f373)
(pk 8 29 0xbe0aee3b1dffc5b9c9a7682785f4c648c98f866d63a39e08ce3605757f8dd893af8e16b3db398d252a755f3aefd462f859bd561defed918c3231b2c8c0aff94a3ccf458bf6afb750cc8cbec8dfa0eb1c062300cfd6394864109b15d45dd9119f92993c23277c4e4d0ccfd368940367f06a0cab5a3546a3f2615919b33d8664f29bccd135748a3646a31853ec761740eea458cfe8b31ff9fe3b75064368f46a0b8756b8a5f0ec66cf0e0e4be0b1295fc8e0aef298666f19efd0a93f2c363f753ff4c6301e508ab33ae922b31a5518327e8173716aac16dfdb2cb5e7921))))
(br 119
(pk 9 32 0x29f1c4f66e0267b9fca1bbfc129f56bb85d1d648b6764fcbb644f9da69ff1cb647e15755441aafca1d93c48e4fb4b1229f7f1282e0563eff96e9f06a3900ced56b24545e27b7d8061d56b254260fe5127bdfc5b4ff10f6629db645b9714ab70b91c4abe8f21eacf48b91c5f2b472c93d478ed962505d4b546e1e3fd3d8bae2ea971fa7d7c6ede3fd6c1a9bdb2ad23a5c3a393d07b182ec5c23a369e51daadc944747d3fbccde369d95c8f3d9732b25b3f078fb9a3ea24695bff06bad87f3a7fb5695d9a0fbf22d9c881df6ec461a86ed3668fcaebb4b8e55a477f85cec45d5695dfe8705d96aface2523f5d895d68f2b82e6f31f5c0dd1a5c623beb3d2ba7b1f263d2758955a570b2f81fc4eb9f27cad04479f1bb179fec94bb8a327d6c1d37c37cd6a83a7e23859172b03ac95f0750f5627b46158f88fa647c563765e52b917658ac87648fc8bcbe921dbc239f19ba8ec64809a33bb1dd4aed3f61fb48490e2f8e8fa8da5a66f21cdc82574780cd2f443af94e089bc3f9f00cf4fb3255cfbd218a3eb45f759df5c2ae8b99ec2131d96d8eeb9dc3aad4b59f71e01d5ba90ef5a4624672751f61cc921ceb0d9cd5afc94e573ad2fa4f5c6ef6b)
(br 133
(pk 6 21 0x1c51e3f05c8e00d1eebca209778513b49e3b05ff2cdd5c517059bcc921cbe46a89e8ec13fe192768707b8adf45c1727e916b19b64a00eec8f973ade487fb01ec68253)
(br 163
(pk 7 33 0xe6a1fd191767d662b69ab409b0472f318a8d7c0316ba9bd5631c7da5c3465b2c1059493e8e65f999646bed317ce5d5ba328ff9ae57f378735615ba80cfb959abb2ac8d76019bf8c9ec66651532c3c4f652d2396e93da39eaacbe0f0a9bd9abb0a75bcda60bfb64f4afe35dc60f56a9895defb)
(pk 9 31 0x71b4aedd63338fa93d3eff23e793782d5a5385472525f1dc062eb2876c907b0a1ff5239721e105d41f3e962ef34d7aa21239231741566152a5aaca74b97cde52290fff27fad8c3ad333e790a86675ecd8c56ea1b3494e53ad1ce32d25d7c14e6290f6d71e0ccb3b9c77d87775b19e5fea60bbd64706fae095597c5b8555e75836478d45b1d6c9120d4c71bed6694f00c6b9a424c53ae7dded5668060a026362278646a922b31a32e5b582c0e31facb70c70a82d923abe00ba3eb53fe75a0bb8c922eafd2ed0473ec9e20dd9f027ff48be164f489f492324127c97d8a91724dc82dac47f63bc5cde971caac3b82e93b411489f472795c8ac926f20aad17c70a86647ca3bbd14878c6eb66e90482215206af0adacf2917241f06fae75a0aacde2369c718dd71981556eb878635f05c36ab759bd5e0fb6b6388de7fc648599446ed470282da6ca0f9dd22471ae1563b6b3cf4e75c1e07e380c4f9bd1adf63bae29eb6945d5e41059d633fb17de9d856ebf95d61555abcde52477319a9f3bbaecb20a33d193a4b67b)))))))
(br 101
(br 153
(pk 8 32 0x1f0a98d0c767745de6ef21d190f32dfc163a94c89ffe9339e4051777bd1eb2f6422f153795c15b911e556e9e53a4556854de7d7e87e8afb9279ce7ab1130a93d861cc1f70c4065724817d3919df29ee152faadbf82db65de51db65d387f298b4de492a9cfd55a01bccee1a156fd00c866f4f70e8e23970a63d4f1f924f3ce46312034b99cee1932b980105c9ecb45c8e436fe1f0a954ced93a855e9ce1c435aaadd3b7f05ba91cfdc206e27945f9d2d524fa79226de774b95e0e1858d17899cc197ba0e7ed79a5ef8e10f9c8d8e4ee3)
(br 181
(br 123
(pk 9 25 0x19303ec78f0598f2a6d2322a3e69f32cc54f23394c8f8ab4d1a50f1c5cb4aa9d8a72e37d985034a7fe79a30fde4e2ff36a74fadb59b4b1932030c5a48fbc3bfbec74aae5feaa9d745a5fa1e01691d82c8e3f29e299ad26f5353d96168761e45d1b24ab6ca07739dca602b50593d3ee2019a4bf2a473c91927281e6923c765138b596e623912e9c12e7016512a5d66271d89f236286b342a8f915c416d2c69d3afcc9e7916806cb198152993d3f859a60f103ebe2cfbf947ef38533f73764ff730ed2463798cc77c74ef85a68c9ac48e79aa8d9022ebf455726acca76e70ec6625a74a7c30fc2577e68b4c99db92b3535fe4f3987804ffb3018dd0ff21bfe490a8962cc66763f6d829de7fb25fa27e5066e68cff07b923b3f5d7a44f9b472f300c896683dba00caa5370d67feef9587028358a274fbfcfd3cd4e1aff74e9f05ec5379dc68a1810b6d4cd0909e1e3302bc8065da5dee703d19cc0365b2bd)
(br 127
(pk 7 21 0x43d9b1ba75be0d753d39c7aecae251fbd64eb3977b5bcc8fa343ae21b56916391e59c8ddd59806f339b2e5c625b591625d2078fce67a9e32e3e2632cb944f871e1b33912e9c4b05aedc92b9d68ead69acc9e0fef)
(br 93
(pk 4 13 0x18fa82bd67d4794c7ead33b1db5bcce6cb)
(br 179
(pk 5 23 0x43d69569e0ac744ca6e068b855d48e0648fe6bb22c16e9cde5739954c933b6b)
(pk 9 36 0xf31fad2c6c2c7569e82422cf5fbce271c7cc323bf0f6a463a313470334d0fd9d0f1b6ccd2a7960d0ea2a1baea4379b9dfaaa23bcd1e99ef83e3180cf30cb6c45f4499b387049d518477935fa2ae88c99500db70e0da33a28b3126ea9aa8acdd3b938e0b255426ad00d7646c73798efd7987b04ba70d3d0c93a7327ce26efbac3da54194faec86b5d211e1c8734b1b6de6aa01aa28f74e0b0f29ff89518946efab5d12af348b8705819d2c73d1a4de0b5787b3d63230f5da78697100c3eab0591c9ec6d52b919e977b2649252a0f0acb99c00c8c73b6e64a91347b0a2e6f599168fc3ab4a6e9d9a7a7305aeda40333e9822dfe556156b1ca797a41a6bf8087b2323875cbb4abd8cabd49dbb23c32db157ba67058521ddd6982969f2de60c94e952982cf43d6344f49d90e0c95c3a992a9e82b4c368f22c3b4b9920307ab4ce4f5994cfc43b19241eee854ded918d1c9ee9d766739992575682da67eb6fbc8f0c6eddd5586c1a9966a55c48ddf3d65bcc8b2a99ca601b4ce66977cc4916552782da653324e713dac5d91e1900db69f87398969759b4c0fed6672794c8b4686caaef2b9920b25)))))
(br 186
(br 93
(pk 5 17 0x17cfa3f6da3c3b198329556b6b656390cee2775232d)
(br 163
(br 123
(pk 8 24 0x1071d90584de4f47cf41579a3013318e524cb7d0ef865311c8219b929dc707f2988e769dd2175a4bf94199bcf4fa3f776cc4a3d698b8368391ec66793dde0194e26730fad38e33c9e8c7dc565378b61603787071f55483d994c7d3e4d27d1cf741133ca658994ba3da1337c4c7d44c14a7b62af86b33bff08b9a7d0517c094c3c37951794eab2e48c5d29b4e7f9503f907e18119e8b6110406e2d2ca23362d20981f3a3d00d8a45c4c397fdc809c7a548997c8bab11bfc5ae08a3e8b9df72fafd)
(br 117
(pk 8 24 0x251744700cefc79166d0785fea331d00d5f8fe19968275db7559b7572a137032a58b5d84337251737e98efaf9d8030dbf419955193f4822ff5175b2cb6fe530d99c13116d30279423e271a77e3e6680dc30a94c1eff6c8965536b188f5f7319abe59995112af529aae34ea55313f49e1b9519c1d8d1179639c7c8a3b03b961eda5129ccdbff3bb9456cfd7a3d5c97c5f9a7248062d734159d1a014678623f86099ff2a1171ac68c3b25595841ebe439d)
(pk 9 30 0x6523e3f586747e38a75fb1339ace3c65832c6db5b2512cc7f84c00d863d9e1450383989914dae88963133d8a7363acc4bdd0fd22b0e5a26ca2539dc8fddac1d31a74f5dd6922e3402f1347ea1b2a80303b1ed911f8d5b36b158c8c8dc774446f9bbeab4cae4dac239dac0cb3ce2397e83196b1b18d2ae48548cb68936bd3047b0a3ed603188e4892d86cfc711f864fddb03a1da6bf5d10db6b22384e44ad31fa44cf6db28b14b69a718e355400dfa0da25a67647d98362ddc572c20b8ed2d6e48068f0fed3488fd568d22cb663adff03c19530a619ef1d12457253cb4eacdb5bbe3c8d275fe6d6307b1c720ce9774958f87b3ccfcde0b7538bf436556d8ec2848b6dd4f47fb580aac8b1ec26d05c1ea6b144b22566531ca7572551d916ce0440fe7245ff94c3667a45b69d544765574572dacce251fbbd3c821fbaaeaad07a548d724ee3912b30a281ddd32d3cde22d9c8265ef129cde633)))
(pk 8 29 0xcb1989e38a2eca2e9dc39ec668d63209541fd4c191d839cb634b82c09b74da251f87b16e8bb1d32eeabc76576d6410cc19028167b0a39be67f9b48e2e9ddd4f38d2099633058ec7b3d83f8d83b8a31018be17f0806334f6b93098db60fa7b12a55728eef2d42c0193df7f48d3862e30c7a0e2e89416afcb17d070060b977e8158ef42d3393c3269ff0f18e8e0b6c83e5f2c56f9bcaa53779f27a2fb1a2e0d7f810a73d8662d7323)))
(br 163
(pk 9 27 0x107630f723197f947c17fe7fdc80d3bac7ff3d89f630a22dd3544ca23c1c666133d9f07adf67f45c4b29d8f48b67e41f6c16bb18b58e391f851235a67b5444b59b6c28ee8f683aa9ff765590718a06e2391f88f3faefcc08f0797f598fccf8d4839247eb32ae13798a70197cff3966869c41dc31fafb1566890df9d3ff6b208c6a631d68721779fc331be56b98c829d69cb1caf803ff3e7fec83d878025f40ecd318ba259042a8b9cd59fe0e806ac1e2e8548d5fc9f6300ccffa55100a244b3cd5ae9d0cd1cdaeb4ad11eed5b976da01bfe3c6955230cd3a410b88c3ad2ad05c1e7faaa74fc0d404826f4e81312c170d846174e88155a3cf8e83a030df0d806cd08c1dfa27d1dc94e8131f94c1e019045a6546b355ab78c23bfd8ebb23815f3d0da84e0e23aa8e5a43fd9ff4dd183b486cab9447ef82b6c47b7c47e320e82ad0aa06c1d7dfa1f3fe1571adf6390517278fd5abbe06239075f1c8fd01813362d24127adf56b8f6b20ea66fea2cc5b0183c63fe2586d3a5998eb4537fd3c4771f3224f3cd3cc9eda56dd8c60b696daeddd0a48928f38f3f34fbc477e9e6a619)
(pk 9 42 0x11d1763197a5fecfebbbf2d2cb12aeefc9bd033c9a74cb12b98075beca473ead29b818540345c9241dc47245d54f56f92436153caeca6019a4b55bd44767c669539c7de3f18c2b6ce623b2bbe0f9cc2a6f70329cf634a9f1d56dac27f189416d91d91a6598e7d1c475711dd78e4f9f8e63611a3cf663f7b89e4ab6680c23c1cb4f44ff1e9329c9669f411baeb766985bb5d688391a7806bb1755a27c7c4a3f20ef401e9598034177b1f6e7563bbe14660ccf2db3e9cd1e6ea7b0513f98f33b11c5c162eabce1e93d779f43c3b155fecb6347a0e4777af84bbacf83f7e4de0263a5cb6a73120ec798caae2019e49f9ecc7ab3d34d6bf429cfd3d0f751d7a7fd96190c623235df94fd0fe316286ca6129faff9f9ef48fdc0c92b3559a49cff0c854ffeb77c3f8bb64ef4f5d9bc04f2838d33db6c19752d06e5c07f486827d2e64f61ec9)))))
(br 176
(br 120
(pk 0 0 0x0)
(br 96
(br 133
(pk 6 28 0x56bde1c8da44b0aabcee43bd45d8ccb1a65a982cde3f1db1c8707b343657058345ac94bba894f2412bf9cd76fb)
(br 117
(pk 7 23 0x319ddf66f77c6e9ecf88f173eb0c61f5187f6752aaa2ef0a91c361118c7b3fa675c8372186c619ac4fb2763c9c9f75d724f8cdf669a38ef191efb2bbbe6e851d7e3c70b4ee8c31aed19cd92028dae4c67b3d995d7fcfb29b4d76465898ce6477f89e3e03bdf2a95cf41b9edfe7675cfca6af2ee2e75c2dde64962468f31878634675e35da3e6c5f69d87)
(br 163
(pk 6 36 0x65984e9b22c5fc1ead68f084c8208ab4d887b4cb888fdcf415567d303ff12cde59a678d3a233f77b188c66b912b3576fb6d653)
(pk 9 38 0x651724b0db4c721d47a39ec2ae49e5bf87f5582cde0d3d770c311835c977eb8dfd8f482e5dce234709f64b19d861e5bbcb631b24f35a25da5925a325543afdeee3b37956690340be909058135a6f1ccf95c7746cac6374b42adaf8c1188fcbe3659f32eacaccaec646dc828cc7780eacf2dc58c77e9551dcf86f8db5a7b2973993df0a5a5960b026c56fedb37955c63b61b9c3302f7c8fec9edb21d716abbe19b8caa64918ad63cb0f02dd88be93c83d76cb11f27faee8b4d94f23b16a3754f907d1e1378cae257d8293fb58ee33411496d3e3f20ad333d5e8f8e43ad92baacf436470671ead38fbe416d954068c49320cd89d577b2cf8965369bbae89aafa5737f1a7b2955acc8f373c88c2b182c9c11d8a7767f6595e7a3dc529fbfc657f1ae71e98823d86ca60aca5246db7b9921d8ee8e7b05bcf6ad050e9563577a4dedaffc18a1a553e8b566363175684e73c6cd1c6c49d85aff4facd1779166abdf057b9bd8dcefb6d6bb327a93d8dd0dde361f78b5d5cc7146caf73cb9d96fb6aaac8eef95db60abb20b6b13a3c721d1dba83dc6adc7))))
(br 157
(pk 9 32 0x362de0f663a91487dde5dd35965c0bb1c0d7fb29da6ef3751c1f6b12e1f0f6dac1eaed52b507f315c4bfda3e6ea741aa7d8e5fbb391f60cdd8ec361a30cafd4c6fd4694c2bbcbcd1a1dfed5680edb9da3f05b64c7ef3ef4de66c41b072fb88e1bc825bf41f775b60d46ace5eb457ea3ba4636017ddd836ebf87f5a7dd5bbd32c302e4cb0c5d04a998c9729378edeef369875c35997dde6306eb4a61e1f836f236f998ce7ae18de68c160d03fec192d0befd11e993ec6b7d72997bbbd5a0c8e5e70e25d3e8d47c12cb068ec7ef75d97ced711dd4faeef568e419250beef299f61ffceb8ef49a634f2abf36398efa3bdcbda09235a7bcebd31dc753a66988c38399e34b0c9cd2725386db59f2976588bc1281ddda6fe99e3937874764946069c1b83ed97c70ddded1d8241a9b4725f0ecf922db059a54ffc53d51ddd6ff6336b29f89de65a999be630c7b4ea7dba139dc46a30a87f0177dd6cfe36c54e98ea622f17c2dfe6e87c1b0a46d197dc5a5e6cd1cb55fa1dfccde634b94cb49f29bbdff0e20efd1f986537f97d3ad531bbc3e7b)
(br 164
(br 125
(pk 8 30 0x6d61ec8280e8d094fd66e9cde0f07ebaf073aa3907025592e4b7a775049d3fbb12d7219bae9f3abcc1c828f69acddd1b2eceebca9823c1dbabb6a83e22f0a894f2eea314c444cfebb29ba56bf6dd8a5191c3a6b8f25320d68761e1fadd6f0b87e97d225eece41fb2e8fdacd3c0c1f3e4163f4944fe72ad5981741d948c1f413aef28d6a9bc77960820b971b76b6a89ddf0a91c2e298f9ec8d0ed2e7d208e46d5a5b6da3c4e4ba7bd3e64f62edfbb5fb8774fe93f4b64b9f94ced56854def7ef036ee3cd4938ab778d0ebfe6f7c72299b5ef3e1b60efd0aebceb44129239bd6697bb177ee53f2691e52d27935dfbc53ebf62cdef3d96ffc8f7d864464763)
(pk 8 25 0xeeacc26cd3b8dab4cd277f9048d61dd48f0c95bde41d3d9e48e97636911e3683a313da37fbaa3ead637cfbd31f9d77947ab5a48f1a4f677d8ce429be61f63eb4e4cd83b896dd8afd368ae46198ba7947bedd50e4f7fe417bb48b39efbc8d63064cb03ffdd16d641129e51a976382efb7791d68daad4ebbcc6fd2b4e54e1a6175eefb439f5076992ded0963636bd4bad7ed5acdd4a6ff69bb31c25dac177da32389ceeea198fcf5df69c1cb4e3f411048e99697bcf661369c69078f21c8e9ed8c5b2086ce41ab1fb598cdefd208ecae2dbcd688763235dd99773a6d6cab32d82c36d241438642d3f5cc6cb52d20b23e1cf42e91fb9a7765dabab7bc8d497f63539f))
(br 162
(pk 8 29 0xfd20e1def97cf4da6787eae2d6dabdee9d189d730d4b626ffb69b2d1f2b8df070c6758e77caafa0cc7faa14c0e3177d7dfa15746ceba5d041b2dbb1072537c3836ab8f2ec4bc4efe936404abe60f4fd189f9bde5a50e4765acd8e6ac7d698c23a7f6930ffc7b8a77e8abaa366ae99bb68f639bdfe81d3a3131cf636ff65b3cb1d96b36d905a50e83bcd1e9ecfb65acdb7e263ef03f4f6c33b37bbd1e2ab1b1c3fd287530f2ded543b4acc5aff16d66db05c1641691da5fccc619)
(pk 9 31 0x4783f0f9efaaf6befba97ca4160bf94edf17dbd97f66d1dfa70cc3ff3468558af483ea98c21337418707697acb3ca74a66d00e28b4de41f54c6ad0262e8541241fa85c3186f22f3afe5b711cb4ba7569fbd5ef385783bef1c8c3f63cfa8e23ca6bbedb7105907ffcdaa8f96c4abb0c4ff1d3ff4cf6a33b53b0705d8385c6eb9c17ad046875bad583ed6991cab4cb259f32bfd3e1453af71cab5bcf35d8fd839f8dd59bcc65f1ff01d8d3f5ba8c4b4e9e6e747ded4cae5512346a3c4b4e96ce4c2639db1ae598969d3f6b59ac62f8928e55691c98d5af75be6fea1f88e9d6591a7e0e993ceb4b69ec83f61ec1d3da983fbb4f7de1fe3aad5994da7e625a747d7fa447e9d632dbbda416db378ded5bb0cc380cc0ab5c424dae71c8f2838085d7601297e8176ab121faf77f39dbc023f6afec8d41da523e38ab1cbd29026e7175779a3ba0eb312dc4fd2ab191cb89c3f3b))))))
(br 133
(pk 7 34 0x559b8b735c97f4c0c3db6c1b1e618ec26ab5b4c420d9f779b20dff1df877d3be1f32e5d84313c4ceb4edb45c7fa473e516d03c558d8e44c87a94d035ea35426624166f63bab6c9297856b468a1d1865431e875319ca6ff74edad826f7512b2a2667a3436570a924faad2377bcaedf673)
(br 102
(pk 5 19 0xb5eba7ddd6aa34efe93c8ec5ad32ab282cde899cdd5b6c3)
(br 115
(pk 9 35 0xcdcec57122d9a2bff7d19374d14790c164b8f6598c5f170ebc8dcce537a83b2e71cd29b1e27c772cef9c9dfad264adc5e53b2e4dde3c9b162ffa1069bdeb0815d5feca05bbf84332b86bbaf2e3f30cf66d1de9166f247f56164d5aef6906a2661ad6778cdfe04a18338bb1409af1ae58a32556171693b83513423764ce4d73d34d9c12ba5cfab53e4de4727197bec903327dfe6c594d105e19b9d6a3bd94b595587bec529a6eef758722677f08a95623f347aa6d2152eb5713358629f799b944ae0e8a676f247ff4324de0da6ad5a66c7fc24d55c65fd57a5ddf7fe10f03476eea6f29c68e2b92e73a94e0bcdee7e23b7914c9d1e5589d8b9666bf97f86f95eb0a1cc22b2f066735439de7d824306b92086f4ee8babd199f7748780eb507d833d9d73b238547f428780a626326195cf2c5e1d57e13150fd4775893b9ea5e64d17fe4bdbcc225e7b9f6082bfdd59214c3a3f293d93a3)
(pk 9 38 0x119ffd835560b9eddf29f7b651f1c8744636d373abcaa57035e9f605ef6ab34366ea5c73e13ede8d74655fa42a4614c286c3c0a8e6f18a9ed660d3f05a7da4cf6cb4d923ef483d5597d7192761d95d96d25a75f6c1ecf66f3c83fae577248ecb19845fbe7b3d47bbf8e23c16dbef07a3e25731f67c8dd174f6b9084cd106ad596c373ed63d1c9648176d1b349eebc193f73de95a91a76e7266cd1f264118f29877eac358ee27d1b8b5d7696a5b6d1f59ad5944a6ef6587875f6d5ec723ad476d59f0547dce5369dac46e6573cb3847f794730cd1609f73b3f5c776f07c8b7245a530d82c15f6573cbd978c91eed938f52fea019b3bd7781373b043385059bddf9a338db155e6ca18ced24f3d843138dd66e755b2d5e0d37cf653a69f7947e5cb886d4d21b29bf6c534586777cf61e0579117ef9548bc2ea841efd918558e734783db697f5c86b41f647df4645bb4a5f3d8ec37cf8ed7e5568fb4f261d87bbd9c10d1922417f05e9d77b49abb3db38d773b67140a3615615ab2ab5d4a70e1268aae85187290f6cb69037bcb96c58446d2c93be1d87be449a84173d8848de93dbc8ceaa239794d30f6ccf117b58cea6ebfe0cc850f13)))))))))))),
(br 120
(br 166
(br 115
(br 104
(br 172
(pk 8 27 0x1517bacc853fe5edc8d8bc8940705c4e9e6dcada627ff697c31356ccb6adc893f9138acbe27ff6a0399e3e717f90adffe67fbda379a7352c9fc2e42ff4b948357990c5655bcef618afa00fb734d121893a039185bcd38e97b4584f3122c891589cce8f3fcbda8fbe8eef136efad4b3ce5cce8f97e743171033978b1b75ed3d1e7d2241aa69da6f6b1680e16f3a18f1328a336e8b37c095ed1a9fa80e3705eeb886848d6fc4f06ab7d1e44a3e048f8251eed26516c5a944ba64ae0b95a5fc8933bda76909b14e83a4483dc4c42bcb13b56312f8ee041ebde2f8614b1f1be4f9b)
(pk 8 26 0xee9d0ee860f05e460924d67f3fd7c4fc40af8f0d661dc2adc4ef157808dd56db59a13b465b8bdc5be127475163b97e3e43ff46f6b05560fe1b2c9359fc04ed387bf89d34e44bcd1f1128b7d0e270a65ee914ea2d8bced7a8bd945eaeb043a4ef113abd3cb32778964c59c675b62cb39a45be23557ffd5b89657cb9da6abdc3357213a95e3e47e758279d9bda04a78992b2f65891a7adf103972f684b315ff84fb4f2130d1a891ad5af612f68571f3af8b2cfcc424f9d7704e5b45af8a3e02f68ee198e964f3545328f80a5d9f6e616962f90c3a890178f0f7182f1bee2c5988ce1d75389c26ffcf5297b0e97ced3f4a56dbda8f9b))
(br 84
(br 108
(pk 6 24 0x18ba717b8e663ca5155956eef0ead333570b93a84dba95039f53d9b41f4a562ccf89e7fccbb32cc75223eaa21d62ace3c4e09f8e6b4cc5db)
(br 101
(pk 8 27 0x5f9b7695514b83c2cbf7ed28d4120f23369ab75179135b5997fc6adf891af3511dab9648a91b48fd25ed1cfa7f938d4584fbc5ff70dbc41e46ff871de3e75528172394e5f4be534a0eb690dee5285fc01dfddecd18ba889e90278ca7227d5dc03cd4c5873683c8dee529a47de3ca9e713358bd6f823c9535de756bf96c8938b6b87408ab98bf7f2427a584cc5eda69cb2516556e8fa1dfa36eeea265b70dee8f6556e40d96fd0a8f26fcfe5acbeb6c4be2fd26dcdadb0b8efd477714f354269f5321dff3ac7e66022167118f79036abdd0eca5457db6b347e7b)
(pk 9 23 0x3dc57fbb2681a1113f7ea8d42de96b36abab8d69c2c319ec8fe9489eebd97d67a671870bf7b38ccd9a9917f55d40bd2dc68748f125fab765bba21f7064135e452cc95674a4f76648c3819a7a4754d57f832fd8f3fc0b7b88bd53f90cd0f51356f6d2c8acb6b27fd9a3eadd32fa34ab96d13713dd231eadd96219912da67f90eae2cd292263b670e74711675166a7e59fad31e51aa38277bd46f66fe5f6547be9a7fd2e6d4f79e1a34e5706a18decda9936f34cbcf484dbf97d01dfe489acc2e71659d7f25b27862aec54d3a650397b25b348b06ad33f5b627c4dbff123f92bacdeebd9e5a67e9f5a4b65f6da3dc514e1a5deeadcfa05d7c45f1049148eb58a8e5529ff222a74878967b701fc7a89b736e936fee6dc962fe5024c5af97005154a3887912314eb54da36ed96c4be24e8b57fe67de266d2c7a3e4f1d)))
(br 174
(pk 8 28 0x3fcea7d2790b1f6e1d7b7fecc7619b48c7dbb8b9f2270fba756515f1dcdbccc6e53b4acfec72fbcc2bea8ac59c4f7ef13c677b13315f79dd8e2596d8b0e8b71dbacd3923a5b6ce2ef3ff4b6db16ae6dc567d06a6dd144b8f859a661ad769917f3443aca20d4ef45c512d5e5d5d300e2c9feeb94ed4481d2b117bd1fe244cfbc1db33c8663b0a291065d5b6c5b381dff8f3fc19228663d3bb9e19f52fa2c6897b3710ccded29c42f22b2f9f4efd2d2c7d22c78660ec8b6e6c71c5eef2bbcc71ff2b17ceec9b04af00738a5e3c8b629febfc738eda451f698b2fd)
(br 184
(pk 9 26 0x136796dd3ae37b426889d082ee4a7b6136dcdaebafda45669138b202588df25dc977417017ac74fef1624391650fe66da5e67648a6d66ce6916f4a19ab88d53d948199d3699a6477a5879ab8962cb3462d2d3dbae76199f5669b13cae3e77932d37103e9ec7766c997f17b924a2e189f36779be62fddaa16ed59113dc6fc99b397fc633f981b5c22afa476a1716aa7b310ae7ca65def708bd03ee99d37a5ff8d10110c78e94db4b7b99dabff1e01db0c527a13b957966db73eafc43c5a4f75fff9378b694ef9103522b89dcbe7d26f871e692b18b47da50de3d0ab710cd937d76915996be5271db12c8b5bb988eee2479497cc5a522692b37c7936f8b3881937c9d2c3211666e291698257b16f98f7b34594d83b22eb7c55b9e4ac1b863332f9f431f369f147862ae914dff91f47ce8b66d3b42695daad28968fa45a62c86afd)
(pk 9 32 0xe8bec9b68cd4b5e56fe274f22b9e13cadf265779e57f8fcb7f3a8eb1cc9fb9d79e16e04eb136dc773fc0887d431ca0e849b4e25fe9e36c0edbccc2792c3a0d513270ee3ac9b7f6dc194507f6506a0bc8a064244edbaf8c15281dc6899bdd76d9e68433012ff5f3b8de33439d735d97a8dc5f32795cff70324291ec437f50cddef77638e653fd9d4a4d84b4f188743f9bfa949c133d4486557744fa5b0a2f36ba44312b010ee3b1ecd69825b681c5f4539e1e08aaf3304b3522d37f20d4ed32a945bb7f2673a896dcf5fae215e5dfe317bb2d3db17b7fc729c8bf8da5bb1645bd31da23d9b1ee4c6e29431dbcc819ab2668e11c128f7128d789129b899b722a6644a07064e2d111e6556be166f476455583516ec2625b896fee20ca1916c1344d734a63bd4cb17aac8e49a3d8b597db7658d7026977a45cf2facd1edb1aeeae20c8b29b6712f8e4f6ff3b3794e89a6c0bd591b9b79955bb852b397cee0b9c42445eeaad6219f16219887444cce743b04baa7536448d70e856090ae667695dde8f22c629d4d8350199d8485cdb8ef2c6bb8bd2c44b3b89d3f144bb4b438663cbf4dbf7a2476ce8475f0790dbfa5fb5da44e49a8d5c4ce7b7b)))))
(br 139
(br 122
(pk 8 24 0xfd08d55eb446658d417ef252b6cc25f31fa0cc946c3f6f71f1846c133d911016148b4c2567650491734cf27bf347d8bc9346d1a87f559eb04cf76b9e4ae889a2c563989e784c3ed699d9abdbcc3197444674618c7d84c1b9ecd10bc12e12a21f49513ef374d10d27b271d86c81a45e667ab51f613775d63ce2774f0ed1f37949cd7ef73c9ef1e670ef297b76833970ed23a260fb2c76570d0c89c574890369acfa89f3d83afd9b)
(br 108
(pk 7 29 0x2cc23c432d296c355acb206c2647cccda8fb920676cdbff0d9b6f26d8a256c0ebb3fd5c66beedcffea1296c258f05e793eb35761b36bbdb65793ab536330949bffd3019f7b4a8892b92999246c51833c212bc8f2b61b56acc0b8ebabfc19bd8bdedc8feafff315bfe4fe3712d66e2d3229f5e619b6eeb2248b6c334e9b536b37986d76b56de7b)
(br 113
(pk 3 5 0xfd57999ddc5228f)
(br 99
(pk 6 15 0xefef4f33c369ecefdb13ffc7fc8d44b92476d96ad3ecda3e77b8a2937d4eb76756ab0ccc8d443713d13f795c3a1b4cd36ad5d9889e33)
(br 171
(pk 8 29 0x1b65db1f8a35252db6dfa0ba5fbd36188d87522c2a8b6e6793dd471678dd44c513b8be366df79c4e510253c8d666278e9945c4cd985c34cd8a7a770e97c3607fc48bf72c189eb8ff97c67ccc4a1d4ea6c36d53eb2f590fbde4e38f7a75d5224f0c825bb2788918abc8dc4bd7f27ff8352a3843a545df331c487f28a6d5c096ec4748afbf46e0cbfd8e270ea6de4570c4219887d331dd3c2557745a627ed972925d92fbc3a67843ef44da60b99e4f9b13baa45142a2b9d56d86cf45746efd027fcef4f4dd6936386d64c4cf2b809d4ee7a9e2b92c8b88969d246b4c5794cc19229f503)
(pk 9 34 0x11aaec4cd87be744eea3b69874cf3f47a23af64dcbad417af6293676ea27133573cbb924b169977b6023f43533c12a5fbf88c777258025f4736e10943231ddc192bde863848d763b7569a78763a8a4cc6d221d9b61ab97bff8fd5ccf60cfffdb712796dd3abb56e7d59a643a19af66b336e25b89d2515dfa436fe096dca5727713a7476e105c9e4a3f76fbc0bd9e1d2e44b364db4b1f1fa9bd315c3227b4e7b19e6d98ff84cdfa3f4c7549e1d4dda70fd571b06d99a3efd3dffda55a72677b3bc6677e582e7fcf60f8ef3f53a67f119ffe1b3be7b250c4363ad3ee8331c756f68f86d3d874762706536d37fcc8c2eebdad3b4d1f139b6190ea6cdb970dbfd3dd99b67ef5062147fc8b226d8da36e253acb488663f6ed5b8ef365b87ecd83157aaeec9ee1b899ec218c6a07ea21d47da962241b88cd8bfc49ee6e3f6f7fe3f53d8c58532330db5dd5f75c48a1b4d397c62717eb86bdb4d362730af67ae2b4e9ecc5e4a9b0db6c25271ef12bb19f79de7fa35eebaaf61d49cd6f3ba717e97dd4771986c8d6f6e247a777198976097dad))))))
(br 127
(br 122
(pk 8 33 0x1e48ee7b26ab6089cb105e76a69cbe1b4887706aed755a269e769e97c4ed32444e3b36e247931128d3577e98b1e5cc441dee66cedf69140da25c33997ca5c227e689fdd15c9f3a5cb09bdee9724d67f4eb9e7a5f3c94b320493f891f13a074cb0990ba889794bb38096540705e68b15e462306b55f6e2bab5cfbd91f3d8c23b46d1c31420dae67b4e8372e61a8bdadb8a72f82f213b593478946247c42cab8977ef12213d451151ab389777ad3da7ecd92f7bef)
(br 104
(pk 7 18 0x3b5c4b391e85b613a79d6ec62188e9fa2bdec63efeea42594d89e795ecfd5a97bee8c4597b83e47296f11e05d13f41f04af6526f978f75ddd3eba2870d9fad33cb6c9e2c8ae8b718acd371f)
(br 108
(pk 8 28 0x8f69cc5a3f7297712129d9b56dee47eb75ec6dd334a8188d7b7d571124e2f769f2ce267b444e24254e852f0d0b4d3203863c8f69af67d15e3fd438e18f5ef3475473878607094975723a7b12cfa6d488e97b77dd8844a47e75dee20bc28a65b769a457627791d515a54b9f43a1344ebdaec179094a1d9ab9839a6cd1b264aec26bb225c4875d4fbb611b4cf2ef2284baf1038880993dcaed7b9b)
(pk 9 28 0x3b4a689cfd3d5c88eae5c85ee25a6bbef752ef04761d6d8da30813171b7f05caeb911f7ecd9733a2b9dbbadb907bd8049cc23a385d7db9da0d45b9de4b1aef71daf6c144c3a9e3bf55d9769b6d95fd74c95db7401dd4ea02775ee3543bd45016776108a9e596db4fbc22e112cc44a8887b5f361d0264dbf734ef3b89c767e874ae972147d69cb7c4360d91dee8a7a5f5ed6607a909e1c25ebb4c4fdb0d84bbbef0e8b9db9b1c330a2f78dbb6d2bf42ce0fa5753f4ef474ca6e5ce269ded96bb3bdfa67ff76943a9b423360e3f66cb72bc4ac5613f5111d973b6eb33265b6c2889fa1350716eea1d2fa6625b4e754d9a68eb53034ba4569d5c7e95bb2ceb869096f89e1c4f0d7bce2bbcd0e8fd9b0edef4daf6c3665ecfd2b8edd6665d895d76f5483ad3a26db3bd07451170a66b94d86de4e259ae53d945dd15d3bc94b9d2b896d875ee1b2062dc76bb9edbc1dccdd5ed3d6feca18bbb289df07613112fd13b341a8cdc2ca7a99b4c3aea9e2dc8c3665bb8f))))
(br 123
(br 119
(pk 7 23 0x136f30fb94f37457d5e8996cada6db3d3baec2fb351e5b6980b3db6e2adc6c1b912470a743cd9ebb872c836bf23a22360f559dabe8d58404f58aaf6db8aecff7d3b9887343cdc5c62522deb9388a76fe7d2512b38c8922da3eb6271b930d5bfc02b9484cdae6f6fe5bbb2ee74bbd338849a44a1a9765927f0ae269bef)
(br 105
(pk 8 23 0x2fc2ec091b98dae52e7d01ae6be5389273138df285f2bd26f1cd9cd2bf47e6cee7a0acfa311b33c81cc45655c45b77147a2e649ec2a8a6c4922f892ceec66c8b79220dbf184ad9d497691db0cfeed542218be5b27ba2b3466f1e9d8a5d1711dfb9eebf23e36d109e05c5e6c102652c53d2717e2b520b6aa03ba7ca139777f136d8369b1ba262533ced33e9872cc9ed36dd94457511694f5aa116db8684ba4de0b82d0e57a127a27c41653d66daf69aa7b7633cd888b14ed0145817d9abc866d07bda4f5d97642de620c452da09126bd9bc5117b52227e115fc6ec7dd370c8d586b5973565f0c6263d9b33df8d39a37de578bfca5f9ef51e292446265a9b9da46a4fef4fa368c59a769f456044feef71bb0ad84b25d9dabe714790bdace2f8ae3f8b)
(pk 9 36 0x62f8b4d03a6d9c69c28f4d95ba259a2225045c92448708cfa4917330e2d0e29ad614664624f7746f139aefaabcb4fe08b494f7246b131be653dc31aa7acae21642d3dc34e9b6ccb9adce38b2fd0ded2d9aab3250b29dd304e3340b2e14f07b490cc431c5fc09f89674a2ba25fc86fa0bc1e4661e19259c3e89c6fae4ed14b4d382f4b5b26460d4b231458899b41ecd2193c8be2e1aaf890c418c88312ca1c218c44c3ed30a7bba3e93fa5d722724a27c424a9022a7445d1398a5f29944da530a7a1f4c78274f1280bdda6c5fcc0d51335c4b608e13d2f99c53e93fc84ec26591c1169877c2c59ec6b517d438fae25b438da299e253b04be8880bc2ce872c811312b1dc9f37de0684ea4162fc39cd1aaa2e2536314eb17b667833958b77453aad677a7f7b99e134e18c6656a4225e5b6dc5a6b327a1d363633b8936564221f733c251b279bddd3b086c267362c6297f2249ceedbc7cb959dd93a06fbc92b37b51e9d339399e1457642dbf3)))
(br 119
(br 122
(pk 8 27 0x1d424164251c68b16fc8a5fe58df1a8d1ca0378522e8b551dd4cf347341b4b88fdf073bfcd5d7fab1d2ef5fdee8d3b6ed2dfcf42cd685915cbf86c770105a067308e1b44aadb70279415e13c84863e6e3fe3442f1951cd162a6c8a0bd2f84c7b86ffcffe22582f22a6ccf461db0703722efff22736c517eb4cbbf9eb8889470e0b7877f8d77b825c9745dd21d951c194baacb6c78f88e47ddfae3fcc55a79713d06d84b2bda1)
(br 101
(pk 9 32 0x17e59ea0d79aec81813578ecee0fb88eb220d5ec81bcd76e21602c937565cead55b02c7b1e5eb26754b8d8b7c8cdd65003c3858ba772476090f68d7fc86bf7544f4922878f87bd148825c9559ba16ae6dd724f59307cdf7e0bf9dd1f638efc9a11df9ccc48968f8341f5a97e52b209f745c02ca773d21c6d17694628896cfa7356b89e55e970bc87695f8646fadc6daed85d41f2eae14e6f745b6f312cba1dddef033ead1a9dda4c4ad74a6a8d976ae31523a503d55aaf64c0cefe6f11aab9dc18e106ae27791228dac3331288e986266aad95ecae9d3344cee7f3d8b260c95a67c446aad8ddf8b6bd9fc9f44ac98daae67b4cd862027a522ad499d5a450070132734b951114b46a7756abd96bd9cd434ab0cb26dfcde53f4404d228d4eeaf3780c5cb4ee895fdc18972af694ba9a5fc2d295efd76e25ad45d1ef314cb04c7dd5610656f8ed5a9b2d74bbcdef7874711443a25bfaa243a339a35312d2e7abd111bb564bdfb0b8b3cb689ab78f)
(pk 9 25 0x874cc4a574e88fd76d9d55b8d88f2ecb095fe99c795143b89ef196363b4233512ad55a26253dbb1a7bc1dabfd75706a05ed8d8f98f65c9b1d2af098bf84703deeb331eb6e1cef421dd1de71e10f334b90a440a6d76cf0f3512bbab6d229d4cf8a283c8dbfd767f9642ca123eb477cd79815edc5365b84da2ab43683936f4629b451b86d9a77011db6977561b81f5f0157a39ee849bcbeb99722ff06b4c22f44be2fc1c6e7ac513c38ef7b1ff5622fea75976f3bc2cafbdc45573bdc5dc5f1b835cce279998591b0790ff79dd94f90586c3a678595783a1c15e35ad778b26dd14cf188be35e6c4cd1f5e0d138b756ba8328622600e0187114ef256133c3aa88b3a50eed2f7bdc09296e2ea871b99eda4ce26276bc8d42c52d8e6f3e50ee062dc4e1d75838c5998d836c571bb133c21b5db4aafca612fabdc5379a8e0355736cb2e20c99e55b16edebf81f698f07459088591b7509459ad3a8331a7970595c95d2e6f0fbddd55115d1ba1daa0b23b63531387d4cd1b5687afa25bb2e4ae9078791052cb29fcf73b66ccdd23575aa07fbe660d9f4b72ee27fe1e4c41b2e789e7bc25eda6cb9068222966786cf941def1e871b9b73336d1fa40cf037fa1bf)))
(br 99
(pk 9 34 0x83f515b4baebf11b2f791c1c4e8897ce6992b99ed2899433319b7ed297f6ba4e1a450743f5dee2ddaa9d19a62365a8ad1622f5c262e3e3bdd77713b4c561d3a89cdf6951f39dca5ce2481831438b717b9ccae993097ca77b5c5336ab4897bc360e86d333bb899e992b9cdeeead259316a89590f1fff1daca574b86eece1aec759d6ae13b4be31ad34cd82bff62da5d7f33fcc2d222d56491ba6cbe998b70e8945667fff123d273be2e1893d953371438af2cc29d5cd452e4393c866487d53bd7fd747c1893c8d1106a7a76a1fbcbe75f8b548b4e8943a67a6d15761bfffc8f98ef45ab9fe45ae57fefac8e3fe9d75d1f6082f14a14daed9c61670155887a95c36d522d2eb975d0e7610333ed90e4f1272b7f629949ccf18a2623af8255a27a3579dc344729db6e63b4870d247fc1fbf025eb9f59dfe75d16db55b62316edbb15ebf0d0354d44cf61c1f9b3aeff7ba75563d55a26ca9e47ea20675fac7d2e19ca4926882edb5fba2cb8b7f874460fbb1344a5656d82f9b0f3368b2770817f13fd9e27914ceeab90eb5644c2022760a7576e1b4fbc117bccf0eb4abb1ba6efc76c1599164907b9ead314219)
(pk 9 35 0xd3bc9d9ead239f2cb4ccf4479b3386d3a66b593b5d17bcff0b5347fa922b7f659a979a9d83819378709ebc0cc5d2ec70570e67f70570ed333d3ad6417a4ca83dc88ed643683bb80c82f87993591886d3aadd32ef3bb4917cce61588a2b83997592963aada4a539f500dd65d1535178722abc3f30719fcd2ec719fa819d21fce677d295ce2538b3bcff41c4aee86786f59d2c399b8b0efde8a31686caab1b84d3c89412bb2598bd262d24c5926b4ef6720e5f6523bba566b32e732bdf9fe651275912b2c0c87afc848ea68dc9133513c25f83c39de6d21ffc8c86e491c4abfb7c1241db1335dc83dc923d4532e21f59992bb797e453787436d640cf79de2533c6eff05afd4d87035c5946e6f065dcd6484595ca9ba6670331f4b95f54313acd894e61d1df895cc33343b4a6f3bd9c6a9cda56906f7936ce77ad903658943241eec362fddc0d0ceb25d86fba22f9a3fd7)))))))
(br 146
(br 158
(pk 8 32 0x749342a2e6fc9ecff49a15f748b1657caf31d886bc1f72938ec054816c9c56fca55e5a5f95f6a3b971efdd57bfd84f76142521b79a5f6cbf62e0e6101b3d8dfd9359cf6a7bc038b41f8cf7fb18c4cccbeec66f4d8a5d78220fe72b1f99c4557e4dc455a4459c3a678ab2a3aa0b22acdc96347ba267874af223ba56b37fe563745c9291ae65153b4b133caef35699c8a1dd35cb085b99caeff61430df50ec8f56f564dbfa0e1b6cb8fae4d9bc4589fbc1790c99816dcdfeb436c9b64662b72d455222716cae632aeb7ea9ec747dd0bec3337e53bf2c3a026ab26d90131ccd077e8488df58b8976fbd8af799bd8b33f5026ad629146efb75d3db7f0e85405b38273)
(br 180
(br 185
(pk 5 11 0x3dcc62be352bf3bdfa4738cb52e19becae3b)
(br 159
(pk 7 30 0x1fe7f98db269bf7bcc121a2e45e57da8ec8f7fa6d6f82d66c7ea270edd5672231c1cef5262f45f65988d16266c7d4667f8fa7ef52afdd7e7762ea9258971174818c73d8e576f3444cf4e86d075a91df60b29138ed72c28b8666e14c1cb4e9dee9145c16672471c34bf293f419f59706eb979a5ffc63b5fde6bb4ea00e2d0da5d9e64670937ab1e2c6362d7e45e9)
(pk 9 38 0x4779b50ac2d1f4796ddd27acdfe993ffedc63f5f23f7097e6ea222746c13a3e6431d8b58e25d7e9147d66e64f3e9b17ff504ec6a5933b8338b82b3d8ff636706862df97ebee897fa6add664f47b983582c9833527702cb40b6701afa0b238b4fd8b98c8671ff93de3bcfbc9ec568f2db1d72ff23835f623f8d4e2c63054ac6fe15858af7a44253ef988fa714dcb34ce319b8390598c571631ab85aff05a7437d48f77ccdf616bb99c572bb0d8ccf37506edd5777bf413cc7fe2adb96c63d33fe45722d3f533bf0622abb79b1693a438b1a7a44ae7eae53a678e5762b399a708996348c7bcd173ff1631a74ec0b0d293bbec63ea13e7b49309697f5619acebc77bf5fe99bcc9eb34c94b166715fb82beabf4782f29ccf64df68b9dea4085fbf496ef4eba25b4c8fd8f2d3e9acd1f278c722613bb639d42b7eff8b7dd1b12d0ccff673c9a8b9dc17b646efa0d117b99ed8bd500b4ea45cc8cab7cb4cae8bba77bab706bed1e1edd14f6fd2678b0b58cce1998b319fa19a66ee495980ed83691d7db6c560aac9fc6e99bcda6bb745fa4bab9f569d1f278e7fe0dc7b26af21b1d8b3ba2e0d291686707)))
(pk 9 31 0x29d0ffb04a5331583e8b8551aad476c6571892d3e81a8b1dc2a3194bffbcef99a221bd231e2c31a1db7d87d458cc45f5c630cc2a1b22d1ab17a80bbbb8e0e2bd089d82ea09465b23b7d8358a157ea1cbb2df718259305d6aafff114cf1e678cfe6eb95dd48c81d67ff6314adf7b95dde3f2bb33c1a8babd936aedc990758ddcdb21755ccccea7718fdc83c5cefadceab621c98ec7542a42b8b1dc423ac5a0e618f4cccf2baec667f8555e53b6c33c7114b7eb5334895d762b7e819c396d2eebabca58e773f494088ba13eb92eac58541afb109682b968386cce45a1c2b7edecd178bdead798c566741c12b7ca436e36f398bd93657999df07af3dc2b0e6ae90eceea732919f1c377e16c4e9b875f8adb6b93bbab1617f07fe914cf3e4eec9babba02fd364a53df5cc5b38057e8b9ddb67eb1a5c3f6fcce9ecc6173abed7f7b2febceadec75f)))
(br 161
(br 139
(br 119
(pk 5 13 0x3d46933ef5fb34eabfff5d91b3713078c4deaf23)
(br 152
(pk 6 14 0x2798ceaef12f99ddbb4d84327b18228d09d63fe3d092fd4e22a2fde9b7b89cd15f97c2c36bb7d09c34431b425b233)
(pk 9 36 0x94774f3261b7ab16cc44f2519f7afd3a0c9e4c6ff10c630e7ba46ff8ed495701c523313d5c14b525f62f5584bb105c29d90cd9371bfc1705fcde3b21a9c2c0cd3d1bd03e928a97a0b1bd4e5f438538ce2e3e96afcc7de8f91c17cb0a8f78c7fe9b7187a33afb312c14fdee4825333bebc6e520ba5c76d318de452e4a5d56bbff3fc6de8134f02e152c86f55646684dd882c5382295f0a7923705cbb555ffe9b4ea2e7c866b637e591c7b7e930b6c6bb69bd744d1527d47c176a86349a79f257a3a2e7fbcab712c4f9d22831cbbd7fa6da6e4a2fde3fd3cbe0bacfba24d02ebf8cee915c92d3fc8fee57983c94622876c6ae132b7fea705b5f96319f43209f2fde4625fbecc661e1f4ff318c63a577a1699ab712fcc24d3c8d3af9f24737afd3ad379bba2bd1e59e6a41943869fe2792ed92357a2eb68f9f4e24fb33fd52cff49a279cbb105c195c8cfa6577a4912c33ea15ac6ef7ac98ec1da9ff326170c6397acb4995d36258352e470cc9c7d7182412877c52ee4bd798bfd55ba745a9b779d52f5e75688be1aa49704c52ea4e15fd5492c745e948dc81a64deaf72493cb326eea314ba926ef06a9cae1295c4b1382e5b47c67cf)))
(br 143
(pk 9 32 0x2354b4c2dad54b26562705c1f745a47143de0d2fbecde2fdfa744a7971acc42ff4697085efb9ee43690f65b1d83e2784333466f23b64ef231db55666f10fde32278586e4737cb9de99a9096ee82677ce84f4ee91caccce3f81652135e1033e4251156e43232784a7874ed2ef7378c51a64d191aa18f7b38c8b6ce9b26567df51148629efea6dde8a69a5c2e7791674ff14a781746ff21de347999bfab30e8e48dee234f45cce21cb8f3360bab50bd1fe6ca7a5cdba10244286c137d6b12ede7cb04b69d21c070262e7f92d42ef48e3b346ac6c9c5dd48a88a97148aaf91955ecba71ae80e206128b8dc8de914ee9d3620b89fa44377a6cee848baa58f5bc77972f91c2a4e6a95e5657a188fbd5b896266be7409bddb257bb94eab0af1202e6f7a9999c4b02658b64ee46270af1b18c5824762dbeca5dd13ca918c2e1b4ebd23952fa84768b92db8ed322ede8ecdeaf1391f88344afb7b8c76669f191a3fcf38d1769295fe58535a4f57b9ed51384d36a3536744a5660d5590c9927148785536312fb9ed2e3ef0df228544ed29f4dae784d4db569a2285c639d5c8b7961ea92514e2d1f198af4b89d177ba1275e44afd)
(br 127
(pk 9 30 0x469166d85ee6f7d83d5ebb4f236269d0da66ae3d05b4582c4af5d89f2a5eee88a5896fb078343d22d6d2fa5cf14b7b8c4e3dd3234ee8cb54b89757bc01645a97a04d3ae783daa07b35b2b95ab8dbc7a4fdec591a8dd111e9ba90e94254cd3a0d71b483c3ac5ba91a9a8fb387bde46d333867d33933c3a77ccc5dadcb8a48a1d2d5ebad991a37d99f42a37070efd94347c76f70268d1391c3843a52e46ea577e8de5f4f4ca661d1382a9fd36391b86f666d2f95ade694ec9b0bba24d8541276b6e3177b8e9bd14854de2cd0d797c3c7a15a1782fef665131397c8cd882e27d3749324c8aacc4b16d08a5e244e0aa373e5c5446d459b69711346f2f918ed6a9b73ca5078f6bc1297d52b536d32b54ae3ee349b6678c10bd43f78c4ade309a0b05fba4e96c3a259f5a69b56b5472ce22949c66307042a54b90c8cef36e267ea27b8dde898c411775075763)
(br 115
(br 159
(pk 8 30 0x3b34c6596f37b89604c86466935d36659182ec99bdee538ec6e473e4f30b2bcff9964d37a4af8b92ea5998e1a6c3d9c3f705a653a322dd95595e4e1d02efc02db1afeab7caf757716cda251315589c0fa7817e969a356a9f382e9c6b94e1ed7e373b89c4f18b55de88b9a9df6481ffa973052e1e3ca35a757fe22e1bb621146267fe36bca9ad2b4cb6ea47e610e344fe2468a56b798e8ff36f9c674724cca452f2ab46b39e61701e3ae89182f27f09a0cab74c8e431e22aba9e298c9bfea9976fbbdff5a02f37cff3ca6686ad77b4c9705d99b2a50df462714f59b7a7534cc88dff13d1bfd5682ef4ff46233d397124da295be78b)
(br 119
(pk 5 25 0x45c8eff2dbdd3a8d69bccafd59613dfc4ca705e090a913d25fa9533189b55e0f23)
(br 167
(pk 7 16 0x326af6587f21a74a4be1feb6179b105c8c242a5ff1569ffa52b74cc43fa2e521571ef14e174f0251b130b68dff05c6d9d437a97239feef444af4e8169ea4efadcaf0b9191529d2e1e2d3bd4b91d130c43d5a9d2198197d5c7fb7f1aeea0ba7948552e4727)
(br 201
(pk 6 15 0x1dadbd3cafcf7bf648e5a674d8f53d1721c54bfaf7d2cfa257f1887ef74507238ed5ec48f55e1eec417)
(br 162
(pk 5 13 0x12ea4a96c9b9aa6ded716133a6646aa713c2e5f)
(pk 9 28 0x1e8a57d38c8f131bad5c48d1151f676fd171d9bdee139dd433ba2a363c679238509adb4dc6e8be9890905c1ef7b089e26ae5a57948decc89af81c96bd3394c1c44efd52c5290cd17750e5f1ae09718ef9e41c057190afccce21ccd37b2bf10c54978d71a97a0b365dcd11e85cd58d517464b32d072d7f153ffba7749676a667f5dd3bb259f9956aebf09dff851b1310ca546aaf471e7b26746446548a95d1ab8cb61fcc1ebd52c4bbd5f1362b7fadf4eec95d851956a354681323817af34452f1365ddc627e79070554a3fcd927c5c8d5f29741d4a75e680e0bbd1c54b3ffb4dbab84f5148d95210f64a4bf152d1ba2ef73787b3fc05706a29bd92290cce888d8d6bcc5b169595aae46b1a2bce9b2407fea2e574dc4c2b83f513db2febfd669d41c3da2ef70882a5a8b7ba6f45c2e13f661de8ec8ea707b078c9894b9bdcf57bdd0e6eb9a9febef33bb5a674cd36274611b549e0b94af705a1de6ad71ea088273fc551a99b26872b609dc23f5f729045dee782626703538ed621b771026ec593569a2ab295d15b3517a1d1737a0e0b91d8241ca4124729417af3c886e7b544b59a268b91d2e676c4b4af64d1916b9bc17239dded4eacf8cd9f72f8ec2f))))))
(pk 7 22 0x32094bd5a26d929dee2b37918f6ffbc8992ccf2b85449a04d7c15bd2948cde42addd145dd4bf3169c1c0f8233a15c54be4244cae0ca0eaf04939bca764d3ad2bf77a3815a391713699bc1254b05ef7779194ec9f3c73c9cf5b2470e210f17ed20b87c8e87cb)))))
(br 121
(br 152
(br 158
(pk 6 18 0x9cab7aa4ff5ffb936167ff1b9e7345c2a0448d0a95a795d337129b36f3632fdb51fd442430f97ee30139a66eaf70d0c7b72d08684d322f50c9fe767993db70672cab234042e33)
(br 160
(pk 7 21 0x8e2d75312f76995677ca5f43239949c6e7b968861f06f96039d6356385a178f45a37652394e59867b04b193d869cc47232a4ea5ac71c7fdcce21f0c72609fbfdc7b634a6f16d8ddd163315df76629eb658e27169ce6c27cb4985a52ef2bb2dd129d768d47834dbc63b91dd56a33)
(pk 9 34 0x3cc2d0ddcbd46e0f9f311048a748ba223d4d7f4f63fa589252d60d8d748a97fde3b1a53b94126d77c6aad8d6a8d4da0bc867c8bab977b2c12c11b8ec1a8d4f6dbd52ff2634f5614ccda8396d722506997bc27db1d859c6bf451dc1b173cc6213daa6da5cc47e5718eccaae13e948dcd6aa0e430a908cc77068b5822b0a97fd7dc1124e53b6cda7712f7b491cd22a6e90cd2bfff1ce6c7665ea63498eeea2d2292639df8da9ad71b4ba7354271963567185ec5e1d2fc241f34868ec5883eab698b84fee4da9c50c7a46339b264347329d9a4345a520fbdcca857f8e3aafc8e52dfdb27d4ea3ca73af278c1a5cf7866f338e35b677a4c47bffaa1464ed1de66c981349b43acd41de6574780b548a6319796fced3baf8ff1538b990a2ef7750651ead63112eecbb09efde65715a352e42f3e91bb66e96a24ddc17a2e05e162d765e934c78cba4a556cb2fb6416c63fddd0c762d34b643321f523c32f71b6775a8b40b36a7ec9d5ff8a47f8bcd763b017c545126178c63b1689ca51f1a6cb2d56b94453305c459b1daec3246a3cda1991476db710eff50bd)))
(br 158
(br 127
(pk 4 5 0xdb8d15d9c68f7ab48d8f)
(br 123
(pk 7 24 0x4fee735fb6c458f4d83e06f3c49ca5cd5a36ad82d373d328f1db920f15abdd131d9c62d9077889fc67370c4e5596ccb1a8f89c76f4b9245eb867d218edc66737ff2fc0593bd71b9e73cb)
(pk 9 37 0x7244cdef50e8ffc7a326d47cff838e517168735a46cd957def3033327f96fa97d00baac4db065c3714ca0eef1f7fe45097eebda9e60ca285452eb98aae162fc33a67b9d97e4e2b33b6e74405c9174568b854a4163b1b8843d32073951e3f22e82cc4b93d63dee0b89e12228129ba6744c51a33fc7a191f1f64c9b79e2936178f3ea370590c628dca0e95bd23e66673b47f7292eac55e5db9d71ceb6a0ab648f4f5713c9c6cf57449ed34cff94d03fff884b40ec71ba2ee88083c85d733c1c27f532ec83c17a2ee8b2602c775f8caf1d6af29ef33589d4f7e240cce0bb656a8395c7a2aca47817d53fbfcff75e19d6df01aff9bb1cff212723cb45dbf631337aca40da62b0a9155e0cdc821218b4a717476f70af15369999d1edbb8963d5170164ce88640c8795e5281dbfb26e2022a365e99cb145c2a688dd6a0f01c10458df6b90f836faef5330cae4566741df6dbb2e59b2cac7750d0eb8755a31174768bd5b54b653b1cd9c533dc4ed339b41a27ebcf)))
(br 160
(br 127
(pk 6 16 0x33e2b1da515d16ecd6a949c449ae496b5ef5d91fea1c4edda75a9da33d45aa9ed1fab2671e615ca141ddd)
(br 143
(pk 8 24 0x3547f919ab7a758d41a71ec7d76471efd95baa4d94b5b3a8698a4b35562cb0e532cd5b6595b28ddd11b6e4add313895b65db57fc5fc9bee2212fbc1f0ed961e7fb2b984fee12cef4f6ee12d1d115d9b7d4766d823fe16eaab4ed2b456c60967b77d6e56ec57a15876c4407a97bfe4458daa4765ade39f64652d53d31fdcc7ca219398f964f6ef1187d963918ab43427e89c94727b03ec52063147d5abb238ed57ff6a2db6e632d1187a1)
(pk 9 28 0x16c1185e3db74dae57684f51f3688419672affc561f4e3de2bc721139de5a2df35127540b878c4f19cc29dc91d85de811f73d428f65a2e733bc35b667b09b64e471ef5c5b2d1db9307b55eee3746ae7b05aeea9d327b158f63569d1f6c99dc6dd5a832f72068fab10ea80d42172e51da657f156ce2b3b89deea5d12b8df2805deb92465899dcd50f52ac2b77699b6e6d575ddd078ec197525816eda13b4fa0fb2da667839c911e672d6142ea259d60e8889c375d5089d85071bb12470321e41ffc77e310e38ee4222f07bae37168a5b0a902242b111ba97c52dcd55e0c87c21968843d85c6c98a590307c112c5fe53bf84e0498b94d36d9695fa817b294e39aa535e373ab2ad3bfc5d05ecb4f6b51ea92baf9ffd123985e6e48dc5d45cbecb6999ceb074df5dd89ff931e8448bb15d11bab7750c85a650c87903b28aef1d58ea6fb08acaedb11d8f9425f131df5a647eec621fb)))
(br 162
(pk 8 31 0x1094f5c16574885476cafb6124c56471a58f14fc4058dc92baece2ce1903303847d5865e68f95da794fafb0589e56144ab4984f2b79bbcaeebedd072d2ae7b0cc3b7bf74fbe35c9ccabc701549e3972848d45bad7a1e90a32c23bab1b87d072c5c646afff69126731094cf61545c535e1df1893fb11ed95e3316817a5d70d0ab154982c05ded36a99cf51e19abd17398b5a5d70ed8cd88e6b10c7fe1f4e832274339647fdd075f)
(br 172
(br 133
(pk 7 28 0xff714dc79b631a8ada47884d2ae6cce4f6d9579421b124e02d28effe56a329a18c7e291e17427d3ffa9fe3bf62cb7b97cfbc936cdda6c626e3c95c50becb6272fb1442ce6c536135a6bb694177505b925299b29b5feb9bf19d22db3ea84d6aeb82d7231e9afd7625d247ab8ac8f73)
(pk 9 28 0xbf63879eda115db794fe44f15aff4a62e9b04bfd5f6498cbd74863427274a57692d738c170f88556f32bf62215f8876ee4bb36f4f11dc944f47dcc391dce333726ced80b8dd45b41d5c69ea1f09fa2bb3496b8ccd2774b9424e2d15e588c21a12372b4a5f0aa4404155fa36db655e8fa237277f98dc5a0f98d773d85229ea84e6d31e2134a4d760fe7c91affb1109835794e8fd98a12232138f568c9b51a75bee2d923628256a8faeebceaca04c71513c9417126bf29731dc094f631ab2723d56392af42270a93d8da6db2d71a596fc1772405b29edf6af21893ab139b83747a453ceb57c63382b7f072fd7ffc14eef8ed3230a899b2d0c8fa4c77ca4f7f412af23d20f9c7146347a2ad4499b98a5a5f139d81632a147ba22b62a665458c31a18c91ffba8c1b949b4cbe37169feea372fdfad4125c903f62731697c9c4bee2291e47a907dc40376b94dab4576745c1604f625fea00a37fa8c0b96b86fd7becd29685392b8fb99321bf13da35776da0eaf015dbccc68f169cf1597d7))
(pk 9 29 0x5b22b449253aee7b12832371d8b5077bbfcae7f85aef721a7b168e51ae1064771e0cdeeef5206a7bd314e7ba3dd16541d5e5204fa6ac6ad32b8ec6eb5630a8c642218feafb040fdc6e88b1ca77dc7bbc1769bccaeb975eb9d4a4ac0aa7b45db70ea66ee0fa32ea42ff57e90b463c27bc6973337dbab495ed38e01ff15ed89ec3402998cdf6d2ea0cb985385d7c6aff84ca78a7fe7b74ebb6dbecdbe8b2fbc4f2d1090c056a394dba24e1df6eb76996cff6331c54774f6d316a2e8f8a5a22ff2b1b596be7fbbdcc29774d809afe2d756aec4a2b69ad7dcc73b18faa4ce6aef18ed15bec542ff29df63b9d8f5db3eeb5291dc9c45d31b8ee634794ec513e90ac92376de5017eb98faabe212d093fe76ae55e5f15398d22d6301757753340eebf18c35e228abddb6390e8ac27633fcdd767fcd82745670578610fb9698ebe739ec153fc854bdcdb7314ad84f777bb744e05fa9974c150293bf))))))
(br 116
(br 171
(pk 9 29 0x4bbf4523f50bed2e1f03fd73fd03317a89343262da8124252cde032e4a34162516badfaf3b8b612577de91267e9581931aa2207fe7fe94f1cc1608ba27d6dc8193c56fb7fb14af425287758399318c6225ff669fa80e62cb90c71ef4398d09aae2674d93f89ad63f5ee1fd1e5209279b772d3961fa6dd0a3da2876a95da593c4f10bf45d43b18fdd93bd4924f73dd171462bf5e9d731b4bd64527bd405dfaea5743b551e43077f8af3d52889ffee255cbec43d41aeb926d5398b7a58860e87a89d4027e90d08ba57bdad60dbae37069bd726795cfd0ca311ab151b551a77ba1d074e8f53c16ab21c0cbd39e591d2e55f123191a1d08d38a68a18c6ea090641643712cb1fb569723c564d25d0dd8a35cb1318ba25d6b0329394633f4717b51744fbc20b317dc7eb98fd18c97aa3293d8ec20d37c6ae3571bfa8560463d64e24860e3d1761cefd2e2619725361b18a34cf1744a1b91fff1abd7f469caeb523de9bd720d7db6c03e81b1f5196357e8a60e3d41dd7ae7bbedd12947833963f5f6eae63180a2a94768733d0b949268f20f6af7696574506594ebeca1dd55adc4bfd3a9723af8c6ef2f9dccf63a748dc6eb835f64249a3db689a0e732d)
(br 201
(br 133
(pk 8 28 0xaf89e4ef0f05bdf5eb52f91c212de78dc766de56336c2b875cad4ed6cb7996344f3bf6d1969c42f2b915b390e319e50cd8ce798f8949b3ca74fa15f3d1a1bfde21a31f425957267ad9948e8f9e5fa0776d365f3b49e4757ad43442ca2eb9e36fb8135c948850d56cd0b63413131fa361eb9e4667a661c12af29d2c7e9de4f4c99ed3b4b7321d6677eda3e79214cfd8854a1eb197d5e7f2db99ee21b3eb9e0d7da754d6abba5b4391ca5279cc4bd7)
(pk 9 30 0x4780ed0bd2371b56e5f633238345a8718b0e77869171683476af423bf181e877d08c3de421a33782e470682c765f6571e3e12e4847713076160d2b39814b2dc8cc5afb7743e127ae594f92f82daca74ed45c945361b479d83c8e5cb082d08171339e90ac475e2eba271b4e53e41607a944c2d42c77b9cd2603dc60bcbe873682e0b40ed2ee93d367ac6d67ae38c332197f09cf4b3bda598f6ca50330782c5b8513439e86c57070ac17419817315995078721b14deaf3ba38575b893f73d1e4c5238737bae75c95b43c8dbb47a44e1dd7633dcebbd52837d8d5e529bc050846da7341c796da39c5da39e397257bcb6d9a8463898c246b6fb7b9e51343da995f6a5ef085eb542b9b8f8e647d2dfa444774277ce8751ad539a1da5a3e9933c4ab33bc96703d6424c4b842e3b87c8f02ec765c261e259b699e3324a0705aeee4834e69943875d133cac31b39bda5bba2b24d1a7677a3c2f23e6cd2f6e839de638ccc6d54e9eedf3c2bf3))
(br 181
(pk 9 26 0x47e9623007b5dd73c82c93db63a5c73b521f4bef34bea3a30e563b2b852a390bbd6a3690a4c8fadcde45226430e12858f6744b3571c87d2c239155faefd21da5eb207810a069dc17ec6ad41646cd9723663b791a47a2f51dd48f4ec47a581e470e14b4e89675db5c986d417b047677c0ece73c478f4991ae2ea3b599fbb71984205b75a9bc166dc388e936968f8ecb4ebe60df8f7129423b461fd6ac51fadecd03d930fe5391d6b2e47f50482d56750ec58905eafc14223cfde24a38a71049fb426a68ac71c52788bd5e76d910b6f566f10813887bd03dd57c7f9faeac70157b3fbd315c345d932c46b94cb8131dd8ae1b08ac768cc76f2fad48ed2c1394ff2e9822d4797e1c796512d3adb5349e9b1fbde9325c16c723dd6aca41203131a26d7f8627f9be3bf11d8b41942873fd133fd0f531cc5ea8e206432e232183ca4ebc0c098997d8a370de5cfea3e2bbfdfa17819a68ef283bff2b7e2b3762994ef9f3c42b53281209b9aa265390d173623123bc5ea478fe63f5cc70bc6e63b78ba5591c3c0f2d2931c09c32cf6eef711883215827ba790cd1e77bf42bff200fd714ea42d997aa563)
(br 191
(pk 8 32 0x41ffc920be1dac93c8486ab33e522ae4122e95cd66bd1775c932bf8cd233066e620e19b4b9e38ca932e0b5c156b70c92db59adf07d2e05cc19f1907eb948ad6fd2b46857a5173b9083ba101ef37b8ce699444529320fd476d2d144f369891d895364299778fdff599feb3d2c022bdb8723c9369619bfd1ace010cdc60673293693be1dd7067b67fa1f4b25da59dd45190eff6962b3f4de1903c563b24c4684b4e36943c4c7fe97e607847e56394ec521824ed7f86d2e89bf4dfd4ce2d8139becc351293aa29d7ae579d8b41931d0b8de6a508d38cced43b3bbaeb99eb330c69b5b62d7536e0e0c9a5ff907426dc6412f4b4382c1f36e6cb68f7e8b68ff311d2eff5996cca30779948b5ac958c736bff4b2923c6633fab8ce6546347e958b527cf)
(br 160
(pk 8 23 0x18d2e67e3c4b5b69b11e3cfd05a8f6c52624f890d8b1c64673691bedaaea49bfc8c749ff893126179fa85f44bf78328d4fd7fa324a12a5c1916809ff9d8ff256f264315741c99c2e8b6e2bcd937661298f5431b62de0cf88c73b1f16d240c8da23e5d8c3324c53fe24d085a8efa491d8aba7124a31b7e5647e8d669a63058c676ead89de1941e34a8c69e5c7bcfd05eadc5b8c9875971262f8fa0edb94d3c8640bb8c17ab757096eb928ec7ecd852c6349ff924b5c7d469b532ef12b6e67f33fcfd1d4ec42a55e7d17f082d8c0b3fdee68637a0b499a5b5979cca0e0c984799b712305c5bb34166d23e9b36b3b6e83acc6614b044b4ebbec4acd16b8cf412839faea0c9273a774ff7eb787c7a61498a59489399032112b85a0cf7bcc63db41cea8f9d755fa492b)
(pk 9 28 0x75c664983ebfd8c1924bede7de57a4c7ddb1264a63bf4ef5444f8fa5c173f466744879749a7a9a41745c5a3657ea9d5426044982ef3598b5cd507016d9fa0bdd729d8ac9a2e5ae7f8c621926c129c05d75987fbcfeae40466d65076d9d7297d79819d7a84df6fd1d7ef5be8fad4b62d745fe020f875321918c5a31c7ba25ae4c8d98a67ea8446020b753172957f67fae5bc3b14e4f71b0416a48621bfb8e23f30653a7e8750fa31f97245a6b2778a314866efb128272e912686d7ec693aba8ca47eec956193aa78ce8d253aedfae790c91efd7456f9483ec77753adbb595ca0e339fa7758c6646a7bcc3607d1e7e8192963ef157d572ca0c8136c2cef498c653fe6b2778ccc655866648d149faf30175c5bde0cbea17a1278ac72918d1e527ec691df62d61026651db17a8c649ba9b48fc6251fd7a1d85e473446bba9622250d87484a047baa2e9be2609e769947bfd8d8436ef5a8ba13f0bcd72d64097e87c4701d9439276f4eb94a5a4de2d79abdde1b5cf18528cf43223976da0e472b))))))
(br 171
(br 152
(br 158
(pk 7 23 0x8388f04d446e8fd9238ba37629a20b521fe5aa564e21e98437a8a29e245ac627a6fbc65631e93fb91a3d8d5fa779287a375a82c40d1d1a7228b58ac63fdef78ed77b93468ba31ac53631fb988863609de9da0f9f26d488bab97547bfc36254dab8367e8106c9ec9c3a7a9b73)
(pk 9 33 0x21ce64990ed57fb4c8a2d3e4930d9cc9d3ab911a56e66f3e909f2c9938ba3143a353690e8614a1b190e17de3bd3da7aa2c982ccb72fb66909f6d4ff16b2cf2e6a9d5c82404f924ce61b1d27b2510e8776570250e27d2c0b1151e4fac8d93793926b5697ee7791a65c5544e6c983fff36438ed39809f2ef6fecb275d8ad70ffec983e610b36474faab0495d73073fc84c527994561d629382cdec6158d9b77632ffe961aca07fe579b22927d432b1a164d724986dee9b18f5918cac71f7cf65716895a5bb8da0a2876513190fef36e21b638348627049f4ca848a770eb897e96a29431744e24d6fe09ab2edf43f72b592532d8c1b6289dc490e6c7e4c28ac98745a775f27b1fe7e95f2b92db3745afb2ac2c6e27b4f09027fa3f6347ec6a5f7327b776b283b4b09d8c526e91472b907c16b50fe1d65bdc5a27426cb79070ee4ec5d9696fb229bcbfd4d946b0e3fd8daabb24d3db4b38bc9b2e3de6c959fa67f25079438a5b95d0de8a4657a299ec56a8ff82c9b7eb08efca0dc13948e9d176a2c9914bee258e9716b1e9))
(br 158
(br 216
(pk 6 21 0x2c57dbd7f26c54ae558a7888c662577ff533d93ca21f1174122702b94ddbf9248a76874ce73)
(br 119
(pk 7 25 0x1bd95f627724891c86c0072182e57f4ba7b368944f941ab8bfaad126e28242adba4bad8624e117c1f29bd8a254bfb6f64c529dfd56825e8fa3a2a3d3fc2dd116346b6c4a8f1f55dc5724b8b77a62728ae768753f8ae1a8f634ecb1d4ae0eada88eafbc4846af4c594e27aa1)
(pk 9 35 0x3d3c8053d9bc4e2d5691d96455a99e2eb5961427d2b82a7c91c86cb62b591bc6a40cd1248e4cf5becb139155aa463f76389648f10b6fe0913127ff827c8ffb6e397a714338938b58ccf2be50d99d720242a1bff36b35b2e24d129658b48a6527114095a426765617113bdd564f25763218ff7d2ad1a0dff9eb8cf65a7d645a5b2483245310858f4fbc21ff22b7f174f91c95ccf07052c640de91596c712d846ead57e5c6c22764ccf65b1455ac8f60e796fe1b33f24311393c345266bbc5ad57b80b15c5dd032c60f914394324ab4ce33ffc439ec2d2790d8a67b543b84498386f6a008664509072e8a454421a578f7d847bd48896472b8345d37867ae56bbc63912bbae9ef6c4894a7a3dbfab4cefb5c9e4ae5396d07732a2568326894923fe7fc1cca626a92c31c23153f895668a199c5d63032630fe15218fc95f8915648ffb186cce79d64152718ac7d720e9204a2f504f270690c4b3fdef967b33ab4f25b2bb592531500716b4ad65072b9845ac9a789ec2e28d913ac78c5ee70c7d02d49aed651e75db658b5a533989ab0c61d152b86cce8f39bdc091422a5fa99ddec9b2c45839950727032ad69792b918ffde85a1a492b)))
(br 174
(br 106
(pk 8 19 0x318bb64ffd3c4f539fa367b14209d0b38345d2c58e25a4c5d4eae8dcbaba80e63f62b7d6a210b9ba210d3fc9d5eee39ab64dc4ac845eb1219bac9b1d5e601cc50ce538c2a6f75dfd39834fee5ea319686e4304b269a76282b8e3fc55720cbdc6ef5dd5dcca3ba2cebf8baff64d8e3bb3cbfe5700e4599c934122e9d7f62f62ac4c5e3389dd3b17bbd782582a9e421be4d5ec7ca450e86a696423ecf6bb1b1c3cad5d09d261169fb27b96b445b32f1cae0cba9b16c9fd735dbae2d5f)
(pk 8 31 0x6918d6cea5d99cef9ed1a577533d62f7064c6d4b12cd2ef9497f838eeaf90382ef75bf0e2771b4ff8bf5ac37449adffa7b1d1a729debcffc51263b93d8a99c1a27d22e8875eca83bddab8e6cad53d84237fe6311e6336cdcb724b64ae6cb146c39b4b68ad4192bdd80ca4f790767e5315da5c995d7fd262943e4c65e524dde4e0572926bcc522dc0ca733c36fe98a932492c637f8e81b026cda98db6275de2f3dcb48a063c36b9449a49ff62f2eae89cae43e4c7e43bc4035aef1506ae522fb129e484ae1f9e9c21369b6d1e81dd4efd65a59265277fb91ad21927b2e526371b114193ea2c3458e0e692d06c934f692345d4f7754962f0df5ddc379f3de3ba970327b376b23afdfee87316ecae7fe96ad0ee6ec631a3c4e19314c7d40c96bd4f))
(br 188
(pk 5 13 0x3166d3a5385f4bfaab4380a5c2d84b9869c50bb623faaf3183a7b)
(br 117
(pk 5 16 0x315de7fb1b8183e523e9b91431db84e566f36fd738d5ce613c386253915fa2d)
(pk 9 29 0x2737babdd5e2da4c8b8a7fd5863ff3cb3f82456db5cadf3789c8aab24da5baa901fc56c410d6c9d39d598889cfe0976809c521ba98d933bcb8373d8fd27b37696632b7d277a7b4998a5798ffa5c5a9d3661f28623f4c7bc363905a1dd576e06538dc5a21a6cc64d9c86c321709de5fe629dd935689db3b72b5beb6cffd285a46a6e0c5c9a6d21bd7fc509c5b9357e531493e255abf3f8ec427ef6b28718b36193eb4adb433fbc5bf862a7c5e36fd8b1572d2b89c6b5fedb24d3db3f8ea126c46ceabc378d5ebf817f8d38a7253156a6f1b9e4fd12a4cc5e2a2f2dd0c21cb272beec6c87419435610d3619696db4f65a26e1c5449849a5fe563f884e6ff2943ab5a47bf122aad8cde56a3cdcebb6bb1a7fcdeaf7ba1e7b14e87228a93d8c68a424e7791576ad37baa4c0cabd56450a9bf4b0cbd9206bb4684e6bb4b1c92624fbc367f435578a71506e193777f126e7ff5fc7afffe127fe6f9dc1906febfa113d59b393ca6529cde0fbdcf204f5c0cabad436bb02e420b656974e6f0a83fde9ece649b4b2d4f1b738f2b2c4b56095a8565a870a995cca443958c44acfe4b832e6430acff4f7576be533e281))))))
(br 181
(br 106
(br 133
(pk 7 29 0x25c8cf41a84da4712c9e52b4c16e8995167b8ac994e3b13962cb218a46f942a2e9dc7d16813293443a1e25864d0b127a8c8e3ac7b6e5d8c8f57052c76313eb199d1a0fff8eecade752b1eb2894471a0b159bdfa284c1b9764ebb99d75f02c8b55e963197cdf0e3d213128d378a5c5438164e2d2f90ee643e9713)
(pk 9 27 0x3172b18355a8d211748cae2149a4dcf9ece9eacde0b75c5d02f89b5969855dc39467a98e4a128bb2e7795dc8b5d74f6ca8f7d8f2845a4524cebeb237dd8b54569919fbddcc6277a6b2027941a3deb948b44a790abec6babd32570a28f23467b932ac52e334f60bd4a063e7e5216cabc2893d13044ae7947f5128ae0b5a8b456f44e9910cf6760cdcc31c4e1c1987b4b0a529a8ba3fd369fcd9b4d0951093873db1951b519445e53baa3da684222afaa34e4699217d0f4c5a689acc4ab5297bc673e8ec3cea8e3194b4c2cea2a21873988434ae1896314b560f3782ca5de57d646fdb3bce776fb03f4bff1cf7698c3666959967b18ffc5f1d097b21f71ddc6f8727b22e5c56ecbc77dbd0c48def5d99ed36db2d088595f6e062e8ec2a0927f3b98957b3f89d8a8cca4598cdc4f6f4c6272390b34cf2369a3c168a6286cf52646b54d339a2c57199158e03ee6931160b12c93b536fbda5872c677a106e1e26fd))
(br 96
(pk 9 27 0xfd342d93d44cfa0795b8ff9a5b98775ce7b0b3c9a5ed9ddf62d753a28d3e9eab4369d159bc32d65d72b91410809cdeb084e5aeb81a428cb923771bc3e7b6dbec7ba58db420b39840f6c844216d97d9186ba929fae151381394432e899d76f15867bc2e635d704bd3bdcccd0f755d8ec661dc669d4cb1c2a5281b427d3b8551363b5939baffa2c75f15848c7921db98aee3db50a956478791e8f2c783d952e092909a6f5ab590cd320b3c9be62c4c7a4e1383f1ce20655a84f2d3ea0049c8b62a331e2609688841ec2ca89c0e3d5713f884f2d34f6990ed9ad469a127f0b238003bd8981f8e71ee9f412d2c2bfe064aced828b8748f66bd0fec983e1513ad459956fb944e120b7cae4d3fe7b3782f3fc08dd0f1c4271cea9ef923ff34121602595babaf4ca1ea4638157819092d00ab42131b9b13745a8d6dc1795d8e0f3456a58a5d8477d752b1829732707b83de02c20d291c86d6a8c8e53b28e9c5a624a582b946d33ca26af1bbec92ee3089fbf1c4a139e9587f4b8ec435abb754980403930fe3b0aa7b6dc1e32b0c7b6ffc4b0eb88c6c48058a89b054aec0fad66966cf1ae06e264e1394ec96a276f87)
(pk 8 26 0x39e8cde73f142ac1079d38a5363d50e6f0a868f0c3c3ba2db281c1e624de0d5b68c0f755f27b49305cceaf47a3ba34b97d27946998f2a1ca70a9dcdecb3989c8ac5472d4ee7305e090ab04a5078ecb5fe0c7cf3bc2e7b750114d6e468f6d95c9ec3ce600b19148cf4e60f7e86377f3c1213d6e0265e505e7abb569fa6ac7dd5278e559762958d0eee984fbdf3d822679de1618fcfc2bb09a931da3c191cfd925d4ac7ea1b1eaae319cfea52eb366054dfd4c555f3c8dc260b21cb708743f83e6f1758a157254a0bcda2965ceaae55a1ca5026c53691eff8d058948afd1fa366505f8e32f3de98e1a43f7ae41209e1d48af763f5ccc7751742a3d270e86c768fa5d2713)))
(pk 9 28 0x25d5b9c68f9ed19da1d0d82206ddc27e363875265b4b88f5912bae5f1964e5b75cef46c7e7817d277b4bdb294ae731dba8de6769a34da9ec9e69b9e8d2fb2f791f6675eb93ded9140fa7b0d82f59825954a6cb98bfa467720628d9ec8e64d044ef8f444e6eb729156b6ca51da1dac958ce1e1cd261da93e79c794166f156be1e712ce44d33a437647a88b73ccf59c38e272a12b91e4590eb2232b83c876c8990aa267913736db1c765775d534b24eec5cb4f78c566916da26ead65a59cc470e1d8d1671ed524cac651ce273d99c56b31dabcaefb7552ff815c4f6446c4cd946f52b9d65d7668976ad69edfe8de79bf8d82a8c9ec3da4d26f94ca2de6ca4ced229a4367683dcf5f56856db226be1995c19a1a34de4531d186cd987691d04be79cfff11b165db29ecda695f2286ddc37dd9150bf41fd46c53f61df669151b85a84a517ca77058117c3e5138d70d914ceb3169dcacc4b7f1df65566db7a5d9302d7d5e05b988dca76874760913abc4aff278dd664537948b54a2f9dfae19))))))))
(br 123
(br 146
(br 158
(pk 9 33 0x15e589e9153fbcc63b1889ced2241795e121fc1f1b9160153f2bde6c8fcd00d4fca27b36fffc637787f609eb2d3a3f2907c8a311d8ad9aebaa871f78ec8b2fffce33d630490a78065cff616dc14c7649b7726dfa31a18578b223e60fccb0a4b51eff57bdd2e29efd0784154f21ef3bfccf38d18ddb94cb367fe69158be21b7fde6bf41cfd6105f68d61e6c68c8ee6b159ef842b79bfde81659e6b605f18a66c7753d36db997fd96b93f4852ec3b21ec7a6f167223dd76a9a2b516a357e270dc3f82c2b8cdd3dca7bc0be60477589067763b18ba051220b214d809bc1b1c5b941f53637e346a0bf2aac9e2e8eca7725b663628090a5f646cbb83e37087b23f41c9ec72a8ab0b7c8d76501686d896c28149c0bff10f9266a9dd77a6387f940af5c78b149fe6c851d9146e0fbd4bb923b8694e273150e0839026b67106b334708b73633)
(br 166
(br 174
(pk 9 37 0x3fbc5b637f28d745c1ac524d7120d4af3b1f92357a38d8cb70ec961de091e053c0b074443d7fbfa9e3a3184f9876ac69e65bf12acdb6de718c6760a7e03e1202dd1b69e8913d36c982409b149f35c3acfe27c7ed242eb9edaace32ed0ff09849b7f58cf960ae4deb3056d8b7c41ad55f0c7948f7ae1bbcbe8b02b1687678c69b6177bae0f8fc85bbd47b28b14db8d46bb26d50eb050cc599e0ad29b2b0879bbf27cac8b7e8479b8358e9e6f3fcec0d35d82198ac92ebb3f97d8b6d90cfdcd18c6fe60f9b51fa1f4ff7bfcef839debf871860e9f19804acb34cbbc5794ebe2c2bf3bb03f28b75fbd0779a6c719f63017708b5aaf9d72f81116cf2324b6da7c458eb26771fa6de663609ac03665dcf56a015f4f9bc993ba91ba37582624178702e84dc219964f287cb92ddbf1fb6cc586bf3d27f886cb66773758b41c563f6d96e07f1c1bb742fc39db1cf4de1da7fdfae7f8286f66c1778fcbae9f4f099777350dc45ecb15f62a49347e49e6de116e1d60a2ec9b54c990fb9ee76874967)
(br 180
(pk 8 33 0x1aa579329b23ffd3c4e43225c6c64de2cd57e88f638386f19f78b6bff69ab11357089fa515eb5d53453ef73f5a4a5dee9eede6290eeeced4ba039bc8ebf719d3c6af6bfa4fe1317a4fc2fc15b566473b8ed320127a160b4b199e7eb4a3f77aa9765f2b1d3ff5162a83d9088bcde3b5a82c422ab754816a713386748d58bd53fd8ca6a791c49a614327b26c1d26e41efcb344895915600e274db38553f4c972046fcf9dc52dc4a35676a912258cfc319e3d56fe8c53a9b0280a79ee99f693af73b01416ce566d9dc6e8f13c679f775961ad545c845707235db84074f4ba2e527771ef27016b9523f6df8c7b81718b77b457fe0fcde9e333dc83bdc0501c6235daa1985c215e2c02cb71bba276dd3a31f349)
(br 182
(pk 5 21 0x37fff3bb166f85de0409bcc6b6097c62679eb155ee29b0cc89)
(br 119
(pk 5 13 0x75fbcf7c28745c76d2c14b9d77a8f15bcc4b)
(pk 9 35 0xdd1fe063512cf40267804563f9f357fc4b79dd8f49bbb2f9d86b8dbaa813fd712cfe6f70d3a67810fe45813222b180e17d664fe15c1eedfe55c2026fcd6101c929e053ac2db3ff88c4be7fe2ccf7991635e6976669ac55ff30c3a8938a0e48811ade69b444f50c3d345ee1fd562b5506a3b7981322c894da74cf1acbe8889204cbe889b122ccf4d8d6ed2c44b21b885e3ffbc5637d5ad9fc8396e588964f8f6d43db8cde1d0cd1ebb15896c29e4f9db899e04f998a869b6d0be61ff03191eafcde5af790d110daf55e9e25a6c6bc99e69b31fb4029702bd188965f33c8b1ada48782771dc02a5dc934e4d3790308be45b68b87f0d1d9dec70f90a1c0ff5c6f8c8dc3692434762396ba2e04d9fc6bf7008eea50e42d5d01f973f262c36a4fbe4cef614481a488879aab0204d112246b4eb2f0491bb112bb465936385fcf75f0fc5f0a53b92489dad5c33e912ec40bcfbd0081a3b2380552c6fb2c3daed84c64582c02de610bfb8b1d6bef01c15643408959305db51a8aa8ca7886f4494489604c8b1acf69266d3ae2bb4442f07d434df7a1cbe2ab15c5361fd57ee7a6b91729d23780554be0d214459362a6dc6fc77cba64be80eb167)))))
(br 172
(br 155
(pk 8 29 0x59b16d5775b727fdd0723c4a8bbf438a6ab336b178a251037764c8c5ac6c1d1e00e391cfb49c6abde228fdd6baab559af773a358bdeec41730dc49125392875a9f23765b26c14643ab97ba36989accbba73e947b6cce45a787e47c8b6e13e7c2d8ae76dbccfd777641ba3157c92a95fb28387ee4da9036388f6e7c27a36c446d9db9b6bf11edd3b8a6c8587246b36db031079f1559cc37112d664fc788d32ef3f775b74308ccf3eb30dfc737912f6b15ddc647e6b49dfcef3630c567779b18c634f5db269b62bcdce33)
(br 181
(pk 0 0 0x0)
(br 119
(pk 5 20 0x3446f76c5e71d89d3e465506f073b44e3bff77c3ad42a1cec9bd2e0ac5d365b65)
(pk 9 28 0x1bdfb2de62b0df1605f7a2e4640c3f6f07f996389c0abf04b319b94e18ec7c6bbff6598bb923d52c63952ca53c9aaefbc1b85f33bc9aa2a2fce295fcd86633bcc9c5b9f168259b8555e557393c8b099370ace5349aeab6e33dc8ce4a2dae71437bb27c660502a1f989e1baaa7de64374e0a71adff85bff050567cce2d3bf782a2d3bb9ca4334f93e508d9979a3cf9656576b9129168b9b9c9aa13312ef09eef9f799163362c5626a2a0adfe2a4ff7dfa3d2059de0b2a9b58b29cd3372352c57fec829dbd485517628ed72ff1ba644e4c915369f374dabb73acc7655758a8b94ed29f84f8b911ce6eb315aec45e9f2069963bcd1762c76296f022353507e778a02c764c8951b3ece30eedde83bbadb47a18bebf41d33fe36e65bc4cb15c906a39434697c3f9553a33b6f1148ed3da43eb39b8e576839b1464bffeab7994b2d174c9ffdd265bcb9db1f81749a4ef9c9f278c676cfee9e6c73b67fc7354f3b2191688a6d8a2a198e9d123350e35cd57e0ce0ee3271e604dd0eced3eb39163e938d894ffe1f429352589e724defc377fc1c5fa6a9f4699d365f138bfe49bb9c3705cb7a4524d5b7f31b39633033277f97c76d8b1a387))))
(br 180
(br 159
(pk 8 29 0x1feef2ee0e635a98db615aaff7798950986e5ae1b86b1653afc37b268cb041a6e624cf3f4eea130cfdc377d1936f05d22bf0cd8b4918cd17fbf99931350564e22b55f86701c39357e51913a90699e0b8b76091e336a9268b5c8bd18ceff3dd8d165d8585246ade7e82e6ebf3eaad85de31ad86f7646f982dcec5176bcefe9c1b9bc5ae2dd328d57e45a32079b5db16492a99e49adfcee625d38baaf2d0233774e35c16c6141a8fae5d10664ad2b545ae57e2d84fd7fafc8b77e91932e5dcaa8399eaf3f5e6dfd6f9b8ec46de0d608b58b1741624a9778114bdde72e0b7ef64c5d7382405e6c5b093513ad49f19adf05c762d859eeee6dae59ce9e0e74ede16c66c60cc8bc8bc7)
(br 181
(pk 0 0 0x0)
(br 177
(pk 5 15 0x2fc57bc153f27cad6a2d6d9fae9c6ef3054ca9a67)
(br 193
(pk 5 16 0x20e62593ef3b89c0b152e66cb5bb3bd350d29c9937044560263)
(br 167
(pk 9 34 0x1366d37f13d18fab62def33c722a0abfc7e2dd3a67b6d1fe67f895ab1a77a2c7d4f9dda2f6da03ae4f33716ebc6629028f9469ef36ab6c332bffc729211f7866db6abfc8b296064f854ef4316d8d1e459353b8dde74d0dcaac565bbb7edfcb67793c2ca51f4eae51a7138b5c863b7988b3915054fccf469deefc6022f45e9d62fe40df40237efbaaff90cc551e5b0513cfcee8d05fbf084596d8c15b6a6ae47e79a961f693e22f68bdaa4d476377fdd86d0a4d5722e822578cda56a9e7bfbfdde22c55ed3bf088b3f312bb24cc91a98979bfd76c2b9e9cfd0dc3185aa89c148d85d3b5572db24bcccf0cded312af5d8abfe9bc59fe7e955decb052233e659751aaf14b168cee5b14917843fd8c9ee19164d3b0935ef051f9faf3151351ae433bb145ae1a347222f1db6eff71a9c2d765667f094c68f799b105d9688afcdcdfc9c6e9dbde138bba2f23e748b67)
(pk 8 36 0x5b2cb44e15b2dbfeca7ccec982eb55c9894656fb2d8a6f138dac7c453c7f7817d3853b7f445aeadccf46817aa16816c66762a37167c81605f794e37709f2d522dd399e8d33df907ff5d81653bfc4b464f96389e6c15f79bd1eb31387e2ad564d727c8edfe9202cff4fb4a8d3b145aab139dd3ab7d19598a9bfbc2767479c5166793f364fb17d3a3468986c5aac73aabb34cf941c5ae0b59b4ac23f6a8edfe92021a3162b05a9f31220d2d99f8b46a076dd764f4d98608ae566ff23cb48b5f9b8459fa7c52458acde8d0127d27bc4459eede6e9c673713fdf363bd48a53d8b7b472bbee8fac6ff99))))))
(br 163
(pk 8 22 0xb376b3f9488b1fb19f5769946be79a8eaed6f919e3116cf1cd477dd8bce6a6b1baebf8a96e6a4e46ad9c107ca78ea7c6b5d8d73f28b9c6a47fa78ac5b9fa4533de645a35debb04d933dcf373520e7e5ba41c7ea6a78c51d0df4f13cc85f49a5b817c98ddeb8b7fae76ce61168a8112c2d0898c8b5be4c811690ccf422b1b62d431e0b88789efd7132ff318093209a15b01fc53b1820284cf272cc540a98cfc9191d7130c5cc66641d2b5d896bebbdd170af799e9e0689c42ffd9bf2cde6618959a12c6e6b02615468ac9e45975743a67a9006cd7d35)
(br 188
(pk 1 0 0x1f)
(br 200
(pk 6 27 0xff3ffdd8cfd1f902f35d8cd0226a5ba2e3f245b389967773fc9ebbdb8c4929d7258ebcc83e4f22d77d8a22267ddbc68e4d2233e2d1a82e843dd3501671f924f796d070cc4f26b5e15)
(pk 9 25 0x46a32cfe312af1da5c4ec20d23417f0b94e25b1c1716bb45ee36329d42662748fc92ee2b1dc8653a5f640d694581a06f1b1d5e0422c1f1b8292485482e3be3926969c66cd7a6dbc148d6c541d6742619bb809bc54af3782ec522c4dbbf164db267eb8e285c6538dd070eb14d9537e3e46335874cf3bafc7e463af10f11bbe621378dfb1639268ce4f8d604dfedbbfbb249a3f25b47a0ebb6388b5e80fde57e918cdfd71d7bf150a78f169a8319acb94d5c445ef0dfdf76611acd73f43791e376c9ac0aedc488884cd9e76289d9c6f09c0c6a6c7fa9fccffc59249f1988cd7e4ce8a5c6ef318e1794a2e0964c720467633f412ef16835b3d7798d89a2a729054d4eba342fe19f17e102a6c66747b126536ff62de6e2921ca1bb804126c4409a6f67bd16842bee00f18d9ef0cc4ec9b8b4a4d44d4de0cc744b1389aa96346805164fcd8a45b89cb926adeec5c47e48b673dddf170ff1d023f267b26a74226ac28c82bfc54760dc2a2dc3345da6db12c5ac62b24b8ca70ea348b33e94f))))))))
(br 121
(br 162
(br 140
(pk 7 17 0xb62af6409116cb8c025bce4442416ecaf868c471c4fd239f5fc9345bb26678370d53d1a962f701ca7a2d8f79dc6890e756f333ded36b86371698dde1ba7aa8e187fe70e8c4634fe2719ee04e62fe3ff433d26e180a3)
(br 105
(pk 9 30 0x76461a46eb5c45ee06625bf98c3f94ec9a907d195be022ef02bb18b6dfd21362e24624f2b041fc7304538e6c42ca5106a41f724dc0d2341af81bb22915108be8ebc6086f56025297d48bb0155c77a2f9ef77ce7100728698c11e30081322492e77f5b23757b2a39cc466543069cf48be1da07d0948693cf94672555b2232f8ac094e1d844022a1571c76f45f41f3829830d2123f710d5ee70b0859f288defaa7baac62ca2aadb195602f75288646318583501c116a809b9ee8e24d82536398c3a5565d22ac2f8dba1510d6d99d117164ca5608541c873761a73ca36c2cc739815f034e75e01d92b1f4cedb0a2ef7a08853a72216ead081a2b41a310cdc4f231dae6796e5f0515b6c7b7205fd94da5893c28b6fc40af13d1da3035cc728fdd829fb71e6c2dfb4744dad8ac724f2fca329b3871054cbea9328137499ee6097dafe4723d50944dd49912151ba561d2a8ce1ba47131df595064f52912390b48ce8c62c641ccf0acd2faaa7a4f2946e20f8aad8c2b319889fa615a98cf23c6d1)
(pk 8 33 0x354b4c6aa6a9592619908dc4b267283a52162ec4b2155836da3c555dfb4832f849edc1156be37803911a1307788becbcf3294c55cd35cf70a6aa49a440b29742a6084b2aa0d8e42db0754d3b5605848aa04be55c6a157a5d8a5275e1bac40d16d268c57b3b86492c4844953638b42a5fd23b4a6630e97db2627b89327eaafc909da630cf07c42be7bfa252ec8fa74afcc632fbdc841f24ebc4f310472d09a83386bee237670b53d7629a489ffd188f719e98ac630a58d9d2604919a2f34642a2b638b4835fd214ab00af8dc9e492ad264eea892842a31b93b11a76714ebc6e6379b09b8f9cf79b)))
(br 174
(br 143
(pk 8 33 0x9e41b753ca4cf4444f0a8d34dda2e46b189d3e6e2d7b8ac7be52ff78c75b804f49f92ed3e86222fe813658ba40c5a0d45c76277b9babcf7779b1dd5e5f0145c5a7a2762ad41a2b77e093ef71b89c1acb296dab71d8cc57e92f917853b6c5d6e90686f756e22f31b294e383ed931ce486a657e9f7b948b44489f53f799e3926428a7fcfbb24ca288bcd9436d9b2436d8e44f36294932dda10889ba965b04ca844215aa8b8b47619ad9de7bb08dc1b325b0cdb69b73149c3731dee6ce9a8eed964c0af5848ad36d8adde05225b2c54fb4c56bb4cab721a9ace13917936923f136c6ff138ed8ebb06ad8cf946de396dcc678318e762a59c1f39bbc67cf1378e5b15)
(br 171
(pk 9 38 0x6e06abe5dd93153d27eb715d73e96332b5fc4eaf2196b06e18b4be054903764e3d713ca5511c89e8fff044be27488dbb65ca266c531a3fed59feecd25667f5abae831689cbfde2d54e3775c4e04468d71689cbee483404111179b93575d5ec76702275d4ecfebb15652c4170565b17f5be9e7c8baaf739d748e387ace2b715da6dff5123c08913777a6d495b9f8c7b21362a9e921253c6e63b3a6d7615ffa24228af4f74ebb1f9223d3fa492029bdb138156375d7c75dda9129c04344970d96db67f2f82aedd74f8acebf7815762b671fc1b74c77187c1db22636d9355d8adfe0aca271f8b938f782b145aeb5dd8bfc4ab7c1aee74493944fa46bf9b58a275239aa4c1a79d76707d0300def4f29bb6e638cadfe8d1b89fb6bb07d2273724c627d8faf07106af3bed89f95dd07cad77245ac77799d6a27f736d6a61196ee77822f709a8fb6db27b5f3ee75bfd73656a140d6cf0c43ff1b3ee75c4acb17412d93d62dca0eb7da5b6374354e3167c6efb969ee0a83aeda56f8b41a52926c8355e16c0729ca2193a1)
(br 106
(pk 7 27 0x4232b1b1c2da685dd1114fc92b94f469c98891a1a278cc33d6ee3ef0af656cbae774649e08b398c2e1596b2fcf8f5b5d511dd6c6d85cac37448cf9a06f38e44f21398b5cbee72702ed31597d22db5c837fd76f7)
(br 213
(pk 7 27 0x29375173e5fe1a5f249c7b206cf8dc378d045b6630aa0c41869178ce837a40c0d1b8298c83527adb0453cd907ccf07127920e30d1283bcf679f0520e0efe8cfe65f6ab6c661dca4538e1a3745c5a1541cf409066e9151a2d069350a9ef5c6cbe43323ca58ca739fd73afb60ceec9f83067e6494214f390313833cb73)
(pk 9 30 0x428d3b59a3de3033e9edb89d8c4f44894149f13dce42c64489c17a23bbdedbd4442b6e193e721986ca220b1e15631bb8ce70709e02ebb34b63b71bba3c33d30c56ebbca5d1138660f9258287dc4513d1ae1b170b0415b2ca1a0f51616b509855172905b91d742feb34fadb0a2dbb1d93057396d1ae7b8f89c53f063186de973dcf1ab8dee83835353bd0b864313b6e3b051cea91fe667823d3cb71ab92b5213921f15d637188405484fb23b8cce65f05a9e4219f5c2727fb8d5420b7229b5e52f7051f95c94e5f0d0346eb960bccfa0a5f2930e939c18423306804ddb2733bd3cb99183b3899267be7c760a496ddd98205351d20a83c6a6ea130a5dc55ee21d938c693e1abb2fae492732376ffc298316832e3cfba45adb29c7e43ae196c866d79b9c54be8d7bb1b9e7e01148e7061ab941c737a088fc0d2d054e1cfe903fcf2b)))))
(br 152
(br 102
(pk 8 24 0x71bf1250b8c16838a65a8f32f99ff3667f3d5597f068f0abbde69b3897cf90ab8c768bb04e37af3e724d07f29589ce83e789202f48a948dc7a936390a2e24f3c125f79e5ed71a20a9e893cbdaee6a834e92216cd73d35f7e53371f927944946a3f994b449e3915b732e10260b816acffe302dcc3779c1899cab130af868d7811da25b8efe10a48548358956f50739aa843690fe04cac7383229273e24daa0a3fe79be2fcdc568b82d8e4907c762d0a94d568390bcd362a89fdae79893ff37c4f15014648c82f8d823d5fe711dcc0b2907ce6b1109cf9e0124cefbf1a2a6092fb9e7312d07214dbcf2d59)
(pk 9 33 0x57a2ee79dd071f809c4dc3377048a924dabf7155b9f2994ece2149fdb18e3c9f838928f4231afcabfe5f329393edb2131c5c0ce07e79fe3b84db449ebcc16f3e999b1e9c6a6b6066294953cd00b690cc1ac73d4dbbc42939f7994d560b95cff6956e766b8afd9e2ab1e0cc70661576b8f90ab8c37d8f9c61d38bcd23a34be50bb92695e837fb9c76251be056896de9ceff0bc0d5f8f60e0e138f61bf8273a6437830a866043b80be301003d78ec4b26b5c9346f875071c6124e0485fbf82ae70e9ebfa498c985cea61860c52120bbf1d83e49acfe76a32198556214c2adba7f8c2b7f8fcd8ad47653af3b49345ce77a058258f640247bfd8c1604f7b2d0729962a52e596d2bf47cd8142b31f182c9f9b0a78d246e198168e02d8c1a579f9ae659260718c7b02db4c502016eeef15f183404760a5a1582f1c29e7498a437e3023b2b5bf38c6fa8565e87e0d271ffc60152bf2e65fcbf08b6c0da6962a545c02872a797e2709c17947b9a5f1265fe5b51a53e3c498acafe2793b2d9adbe213b0a295536f373))
(br 158
(pk 8 30 0xd41589d5e050777bbafd9a99319d1e35344e1a9151e2dd0757bae9ee7a0ce65343a244dc73453dfaecb158b53c1d43445e9977f23c49cb190b5de489ccdc93b215892bf418df28ec9624bb42b31857deaa06db9ef7fa79891a7ff18ac63cd65f10aa2b0be65c9fe63537291bd773d06732e6fc5b361b9cdb222cdbaea6138160ccb53b119808502be422fff93694e1380a2bd02cec81b6e7106614051e3f10c8bd362b83523dcb686276557f3c53c915f06457b8ec3406b28ec2b819a2e489c3b529bc71f44e06e51dbdd8ffe1dd4a3c1a271f71c764579b88eee9db2f7ca589977e84f7eb814f4b4689824ee648bbc0dff0583af35f93cfc5233e367)
(br 160
(pk 9 30 0x3eb98e47341db63b419e9079f15692f73dff1ea32eba9dd9ce7e5df996ae339b54c28453499485fc3de679e9da14b9f13551b1e126a6732ef8ca4664192449e3b8daa3f6d093fee2e70cdee722989fcf285f65ff06806ddbdfff1d4d65a7ccaee450df272e4fc5a5dc19ffc736657190b184fcd9265fca7329ec843473b915ce2d40a86778345db21ed265b3d29c1f41c76ab68b921ed762eb9d1a2eee5c90ccdd0661715b74f9351ae58a3d841a27578cff828d5d9628d585b71741aaf22f239ccbe2fe55229f5cf72454e27724c55db9a0e5a628dd135ef64d4e77844c35e299f239de4e6ca063a7ca337f9567e4e75341c7f93c18337314ef78c3b22f95b22d75dee9f42196ee07d7d01d3eff47b45e3f275e0c4e07d48b919a039d8334794fc62b09c6d3ba34be2d0be6ca8646bfe6cab7321c767)
(br 172
(br 108
(pk 8 26 0x15489771f9f4be43713a72b46aec6e39e344bd2c5e3b9db1dee452fa197f5e2da3394772d13d06e70ee29d3b2d083ed9083b5cac121d5885945ae9cbe375f810ae3008932929c33372fb1c1f97741e9237888fe562f63907561fcbef79b0087cab65010bc432d2ad089098a6af8d5e2dd99f0e76291287a57e372d97f5ed93150997c64e2fb8dcc27e9bfe534e77a3e91993e97d1110c6a7ce68f0502959c6a6719c662c456f89c983ff9ee12b4d728ac95fc6b87b418e4c8a1ad5ee0b1c903ddb8e7d5141cef3bb646657e93bf9de7d7)
(pk 9 24 0x37c62db0482c69c57724d01d9fddaef72100554e6f34695625b6483c695866698f13f1eff42468eb6ce4499ccc6f326b4d18aee76bdc844fc405479cbfd721cc1c8df6a9aef03faab144e5f47f16df391a2a9cad8b93167f2cd88f15c6ae5a4b99b7140f9a2be7fae1266e0280e19a33065309c124d44e37c626def2be3c0b530fc9d89ab1a0703e151419e51b7a507724b60b18e448a6e5596e6cebb2dc7b22da0d26739b69fc93369c71ffe3af965a29a1225649ad74644ec52ac09cb49a3be2f0e83534491390df0ec6a1578f667c5cb6a97fa346e2d15cca0e15374a73b84d53ebf399d1f75788b6a8defebb6c46d342abf292d9fc8ad958c4ff5e0c29bd766a165398563c763f0dc0beba3f8c9f199b22d488863d7e140a7b881993b5da3de9d3be2237c150a3ae198139b8a2237af04a3de9348337ced7779085ca32e916809dee6437ba0d72564fed93a838f1dfa79c019f5f22477a28330b070667641c550abda37dc42c7cef8d1ca6de6035374cb926549abc37315270614c1be9c704373985486be41e38ec1276a24f2b44aaaf1c8ab1aab63b8c560224c54e2e7ce39fb9c61f182c749a1ffbb))
(br 180
(pk 9 31 0x499baacbec102cac49fb91c37bf736d9324e433b8ed9314c2831bbd51a5329ec64caecbebf09cbb49b9ce8d2a68d55efe91cfa7771afce65fa69764345655ecb39893ef3122715b8c841bc437659893b94d56272180a2eaddc6f721068e26f7e2b77f4e3ff557f7217e04fae2e3ff6e9fe23b99f5aa6374e430706221a996c1a0a6d94a46ecee732fa4c667f98c346fe7da60aeeb4aef159dee71e293f2bcf76132bd4afcaf0b401c113993fa40a4e4ca9919259b908fc5589642147e771394e4ff79a71ef6919dbb049f6d2f93ce6448cc5f2189ce60993e5673abf8a356727c6fbfdc46b8664355b8cd3191b57cff73223764f9d89e6c3719cbef69542f98da77939b706edb3efeafcb3fa3227ff0af05a4d209d3fbd96931b44f553f1842abc1a716e8caa28fab581555c4984e7cc273a1be4b7f48f93fda2a90c56e758bb5c4f76b054c77b44890ff044b693130af9c6cb1b97c4e21e12da5ff887f36f349)
(pk 9 28 0xcc2b73203df89fee7fafe109f717fdfa35026066ddc7226ef494d074d82b3f9b6be4dbe80bcc6eff8dc9f6302a4c9f6daf11e32122792c2bdccc65329cfa99025dfb8bbaf370dd7c497191cc6e25fc72d4c7d779aa91930ddb8e4c4993ec62b465fe75eadd3924a70ab5e1a8bb146eee5dbdc92373b2fcb9710bf7e6e5b0fffe7fd78931e6a8ccbfeb849bf2d6ee0e27b18ede61574be779b70c8c9ee495889637d4cbf127fd190cddde339f38936a9dd1ef31f98cf70a1279ebc632594f042a833af00e3bae5fbbe14da18aa5fe17b98de67fb9b269b39c96e29f1dfb405126a99bf9dc84338398c47ef1dc6be4dc33eaad3f8477c5026258e75ef6a6d82437997c9c09e7c7e41fd4afd76ab17e67dff1f5e7241bd709cec7b8cd2225291382dc4931dbfc560b8e13f989313e0877c3067930ed4e373096a6e9bb1cbfe19ee7623b049f9c19bdc61f75f8dd1f48b1e7ca675d8c0d0cd8e14bfff1f8c75fcf81bd78f159d72af9833799d94811575e3b1b98e37628ef898aa727aec964f9d7f742126738cc4e86423b6594ee9cbe2be7c9349363955977ef32bcdc3de919a4eaf7b86652e723bcc179b1717367))))))))
(br 166
(br 96
(br 196
(br 115
(pk 8 31 0x499c4473ee738e137049a5cd828844ff697aa3f27e0e9d46c2d2a5d5e27638228d46b82f2c5b6e9daa31738b337e29d018f1c7fc37c28f13937cf9312c71232d829e9cf6697559bc621f10926e31fa5e3c044ed3de233e9c7bd5118b6daa38f7f38962335ac75a6206764fd99df1a93e15363314d375520e9902e3b528b9bd930cd2e4649c370cd6c0a178899b0272c557a1ec7f3bc49c783ee30246f3e022761984e2c10f89c0be33780959de6f20f7e9b2328d8a8bb9c9f8f3deb817124d93084c7e5bfa5d820bf88cd72c4ca2fbf204d1ab55b683acd9a230bcde6086a449549be73147f02f564f9394ace1b825cee26d691ae58b2c40d124680e369843512d1ab288c423e3e2ab689d39f9ffa5bfa33aa86f820f6a515e5)
(pk 9 32 0x14e5cb39ffc45b8d95fe8d7e0cf540ac39b59b091e47074e8fe8cc0892aa0cd94b324dcb261b4eb55a6a88edc4954f68749f0236b7b04f914aa9226f966464ce0aac6fe6a7428927e334eb2916237ad2a452d608b4b61369a7c8e7d711967c940af92e4876c3645f563c07f40d19992aa070db578c9b02f134a330b01664db4cae6476e248660cdb722db912d2b8d670732ccb0a02ca003abd3e4e46a2971f39a5a334b02c986dabfece0671e0cc2b8dfe7f82a3f4b30d3ae9c0566c25541c246741fae1251ec986d9d3a839584771b17b056a930590962ebaac529d7e7bf2fcfc49a1a8b9e98ee75205ada5c3d81f6095e537e04c7e8c24cc433598fca7c14f49f550238a4c7b3e0b725826f2b1199f76b8352244b2338a55c6aff0979d66e241403d3814a6cfa6dfee9d3bc4e256529559cb94f96c01696e482c33c711f5c7e73dfb3972623ae8f4901ffa31ed4930588efc624737ba7e233aac0982ca48e6f052587b1565d3a1b490330224a4da4b1158357e73854f94b89270aa0d196de931494eb665e90dfbf4919772333a7e22946e36171394271967eb67a6f3388fc60bd5671b2efc1a1af2e1ec7fef))
(br 203
(br 152
(pk 6 11 0xc1c57a3d0901009eb9e3246526aecbb464a60bdcc274bb8ac402612c53d12c36bb13efe3fc6d2447b45199b)
(br 182
(pk 6 21 0x69cc701d5ead6336eaeaace78c99ae784af3f2e21fd3667334140b29da9d614b58b76fe5b0d8df559d7fc261d490df37f5887f0eb3512c10267ac5)
(br 172
(pk 8 23 0x1ec114f8aa45b19b1d7eeb846331ae293715a924c17b9d94560f0cf88a72cafebd983324fdc231ae140b8a4fe5bafde74ef702966763341cc51fcc37f8d10f144ff317891de94460f5c809666e1994dffa5a346c331bb17753ac705e0f74ee765306bdbf8d28df238a3ff11f5e3ceb9bc76d2ca3d8a734bcb317a07c6231f2ca14473f1903d3e0dbfcdc7db30dd8ed2ddd3799d32c1ed72ff923f69027ae1ba4d540fec52ac3c3375fbced7531d8ac49a46ebd9dd86f90346596ca4689)
(br 125
(pk 7 25 0x479633c596ab0120677b75075d99675aa3b03e934090baf329951b8d56cd01c99c62e2bd26e63f2056781e2da4a039a277b2f166efe053bd18df66b54cac667a2e732589bcabb73512db72dc910545d3a361d)
(br 200
(pk 7 17 0x1ae7f4109a3189126dff1cc93528bc109e68cd495532e58069c282d6cab5e659661436637f9d9197127030d852bd9c3ac53fd57099de1de53bdeffe638f62068c3a051b6fed115fdeb32986c8b1894e2b008b7668b75e24aa8aba5643af7ff02893ef1894e458ac159ee8550201497b8139409e35e3f0cd0762ab599e022dd18967f474493b3fcdfdb81ecaafbb)
(br 220
(pk 7 27 0x27c72cd954e4d484c7e4c03bfa75fdcd47612c982f2c4ca1e55df86f0f49639969b34409e286ceb94ee305cc65230a98cf9f5798714ca8b16e2487b44360bc08b101672bd8b2e4b9bc74399865c7652c7469c80eaa57b3a3531d85c640d5e42370d96ce692638ec3c081362a6dc5578bc0038df1fc65e3a6dc5561ed76d2cb19)
(br 180
(pk 8 24 0x1f5776338394eff249099c930145d2ebf1a5c678cdcf73dc159026bb73824168b91c5701c1bead7f87a7126e645b2694d36e9ce6550f602bb24d7195ac378ca6caba35c0982f4b5cbf996b65593bd9cc216cac8e656cbd229696760795e925b6122d0704b265374e718d765801c9345b07cd8ab19dd868af8d45549079ccdf1326e41c1e317bff91e3300c070c593803924494fb2d1a8281a8cfbc49ab1b46cff24959de9fbb23507a039c9aff53148ddcc199c4dd162d9de8d76499b6886300f7ff825368cb2c1abdc37c28164594d07068fc56efc2a5)
(pk 8 31 0x5fa5d54735219a3c8c09013e43fe14f8e2dffe31ef185aa12618cba74b8471902c6010135f98c87f97f1be055b232552aca32de59c4ef55bb1551cd246575e2a8ad9e4648d2e3a1c68c8e8b835ef19c9823127c4aa2baf0fe014923393ef5f876e4af2971bdd931542714716325893464d11580918746891293ce0ad548cec630ea2c5505154d1ff1b92476362bda632a6739bdd79b162e4800e75fce4d026e71ae37d9375d7e4a6e9d8a6ae94a1fd56551d91c490672e24d5281b7e57c0714b9980715632235af317e4c3a6df148b46059c3734b3b10abf28bbddc923b265b75ca70f6c771874afe704c6453563b0f))))))))
(br 189
(pk 8 26 0x2440cecc8b5356b2cdb467eb899458336969b8abc1a7613678f11eb367695dd716125244a72cc66167f585bc71b322ffc17a440b7f0fecad2b897f4d1617f89d84c133e4facd547fa2c6c7abb669919e3cfc45849aaf020155009ae1ed822762b8d9c12dfeacff116af8f1f851712132ff66c8f61899264df2db4b9f04dc2feaa2d3264145f1e1453d51bc87cac853199b60738f258e6385bae67719967f6602d9e093253613100833ca61d5885821d21d865ae59aa9a4b30bfe010cc1e473d13b2fbb181e0687cacca6504d361b7166b1c4ee72161628363385026906ff987dc35d18a62a8133c3b829d4907e37ccd9955c45661dd845a6c6c1313)
(br 200
(pk 7 29 0xdfd24b7ff6299e1d12dc486c7edd1ae77ce813189122345bfa0db445cb3aa80986e73078e697052ab1dba8b9484e9205d70ce0e22db100d347381692971cb007beec13817f54c6880b18ca6b885198ce2ef6883512d9655af0e28ffc3f82f0cdd70783557b2de804b6270489713)
(br 108
(pk 8 22 0x9963958bc9343db4d1966bdcf91f93994c00ead68cb9a9d7f43a648b712e74e8920981628740d14abf2fd0b1c0d0f892e6ca458131f8c3f805c6f769644b8a1cdc47a4476571244b146e4e15b9c351f252b289c17995183c7b203b9c9102439613292e24e25550e0a27ff058751706a3e7140f85e25a759756dd1fec56e926b3437460bc04aa230f59bd3178740ec658bc148cd7a339aa32f4a6aab7f1b46d49aca0980ac96c16b0085e18bdb6bc3a55c261fc0356279f)
(br 182
(pk 7 21 0x3366c84c67b2b98e73301d5ac1bb479d131f962e10fe9b1de04b1478ac6fa5adfecdc2701d3e9b44c02f6896f7e74902bfcc6cb56b4da32491d13b9437020986ec98fc87f32a4a6d1962a0e1d66a24484d9a4301d5ad8a99001ebc6887f1f96287493481a32afe2629cec5e37258bc9343dbd)
(br 217
(pk 8 24 0x3bc8c09aacb10ae327189833026fe1a72bd7ee38481976d2e74cf2b58eb6cc30f6fe0e372bc9204c1791986e2ca5b97e8ccd9162393291265ccdc45e945b4a52928a5deef5a597fde3ed78fbc0c48b0a2e7d8e009bb358ec53d6fe0fab264fa56618e6ef4c86c8e92613da45814980971538e7191277f898bfaf2bdcc047e48181acf0eb268988e1c838d88fbf7a5ffb8f7990dafd510a28b127a5be4d2c65b93714af92388e099492351234f8fc7fe5fb0a3c5307127de1483b2a6cfc0ac0b291252afd23dee73d75c1e3733c3acd6997e2b48b8eab4b4386c7e6a8555)
(pk 8 24 0x326bb0b07c0994b267afe1265466e1d11b4b7a01716ff8a65ab30996edce5b1bd1996ad7ec539d79854a3991e383faacd70945bcbf1bec6e273696aa29c370b299e875c428916058dd32c7c629c37d7e6ee9f48046e44a3265f5fc02b6c999518fbc635ca50dfc700e28741be5b91bbd8ae21d7a1c728426e4b14e30937399ebfe923639c7193dfa707c0a92db69785f231c8c09cc1f0265880524935ee01ab4db886e23e329c81ba70f60b9879252b4c645535ce393c5e1b5deaa734794c9f298c456d384b9499de317d1bc24c5e238f78b746299279332cd8d5551d37f4586804627a2b1b0f413196ff13))))))))
(br 106
(br 162
(pk 7 21 0x6f3457cb68d4e697651edfeaf976937b2986e1b1c6e5312662dfd561b437395e57a182556f4292b378dec9a33fd3d18d950c109c01c29d7d263576bc6f1ae6251a9c9a6b6a5825199a62f5bf680549d79c35f12c3af6a9ae7b2b9c6b55b388f718c86d955b9f456198fd56559df18d139d262b5c85756670491835bb0f6aeead19ca3598633bb436c7739264637048758bc13)
(br 108
(br 174
(pk 7 21 0xc5e5ca9c635b211dcf47a5f0ada6f18d725ba643729cbe360dc292c77eb9cc6d3be51dc0a4bfffa1c76dd0bc7fc764276855d889ae5593f79a3db63b96e3ff36648940e921b8dabe6b0ee93e7824d9a14b696b5099b5c5450ffc49c01c003aff114bdcec6e8f40e35d791f5c8516d8d63a17ceeec34fbdfe990ff895b47c1f997b5db5b61283e15a96e26b71dcbf7e6f9f)
(pk 9 29 0xf6f78cd70fda57b3597894d6d401cbe5b43a64286c3a03512858f9df2d632d7cf92ea889657e52c4dae96bd2c66a1932efc5a61ecbe109bcc1a7438523e564a296b61340e1b0ea7dc69202d463c43064f87cf94cdaf4b5b098df2fa484b1b093e73dc51dc749c13fb59a7b49215a665f33db8a2b46a1d028d94d6d27f8d191b57ce77a76bf3c0b5ebb1b62d75b8ee1d249b4772b449de39dc4d7127dacd3cebc5b668f610d261d765f2bf9e24aa26f12cdabb2fa3c932b0b11245725cc4406ccc7a070fcac9944833a01da6f3125729969b8cad7144cd047dc055b424cb18577676579c622e347cca6f9579abb4389cbe6b23c361582b6c99e35b71087c51f47a457ee30ea1dee6d0d9cdcf3dcd0878a49156b649aa8e5712fb3622124b60fbcc561fd8a86e31ba451e7bdcaacbe9f2e60721afff))
(pk 8 29 0xb146cb1fb1c58bf411796e696cbfd3d6a9968eef0ccc6c7538935c98e643a6576994c66b08c564b24c2876b19e7951e07cacec74e3f6a8ac8f2b14be3766a270e16fed6d7103f2d9dfed47da9643c4ed39c96871da64afe7ab746461e52f8130a1b16e6a8f52616ecf6feb904972ed10927c4ca563d8b5911cdff000e12cdf16e3706fe2a4d9fcde3d49a37fe2b13b51973cbe2fda28c9bdbf8df2934e1a9c735fa0966f8b748bfcb633c35628fc3176926cd32fb6ac8d45b9bc5624e65cf38d7b2a3196ad0074390c3f918c4d77616e7ef6e54ca45bfaac8b1c9a931586c7697d6c2bff11bb83523c75c48c9b68e5ac471a715746d159163f3b63e31926e2ff05aacde45a111a06e25a966d744ca73e27)))
(br 101
(br 108
(pk 9 28 0x92022e2af45deea8b926f73d665390cef87544f86ecff629323d3e7e717d27f48dd87093849c069b73f9f27e1c9fd208b934bb21c0e127083f9adb23c92ee116b68f326bdcdba25c6026d29957fe649d308933e8f7f8927e7a876d83da665aa0b3bdc86eb99543faec1f0a67c93b504e93725826f6ab4a5391d35ce433bae41f70b9ccaa2044c2bb4fbef12e63d0e09493cac5e436094eb9d2249f93be60fef15b836927ed20b07cece271a69dcc3aae18930faec3a5363e70d3eaaef4e827cae760b6dc6e65ab2a7fa71cce7272767c7f18526a232919f9d94d291fc79b7e60f36fff4b0921a0b17d26db4fa64b6375b74d71009fa482e4564344eb31038f65a93098341e6d5da753e1fdc41699d2c49b1c16f40b24c1ad574e475fbded452760448caae9c047e58481cb81e08bdc1b0e06924aa6d71697e62924f4976089e9260d61ef0a52640d7e871f9d38584d739951db6d252b147677703611392c0d2676da68f9b44b2a5a0e9d2f9070b6aa5d66de4b8dba4d8f32ff39d8192e45ecb25d1c5ba8822134c72f80a5d194a4bab5c02818aaf4ffbf2e42685a1cde3b0f85)
(pk 9 28 0x739f4451b895444b3bc368f6db4d7299598edb731875566dcd2cc636d838abe1b4b6ea69d0fe714918807c08ed6a7d36abf9caf9d64c47cf2f9dda4e6226a673ef0c61f3108dcc6c9f0dbf708aa5f3fc55291beef0f29b6d131b3b8b646fd4e8c44fe64e9dd84db7712312510170d130fe718da7d163cc0a0eab60a5c1aa9a1fada8d844eaf1fb3e89b9e0922caf5367867b69dc4edba74621cc6f098c128905f9f6d155d3a6436d55c89f898512e8b4b1d99e399fa4947ae48bff2fe0e6134c878da83851e6db0e01ad10fdbc4a7367f43bdcec76ddd4929412d2a663ca33c73d2c6f0a9d1cd565cd82af05e96b40ed2ed4f43fb3407c25fad31a26f9bc6f3f79cb525f79c4fd16e67a302f2a811aae7070afc239f3c25958202678967a96b5ca99847a5b44ceecc91b9fc405950c533b107551cdeecf64cf50e0bfe0969d33ddfa96b90fbde9d9a73b171ca2a8138988aba19efdff02b8d993a762aa98791119ec57ebbaef71f3bb))
(br 91
(br 108
(br 162
(pk 8 26 0x3889235c04f0518136fe473795fcdcec35f6c498383aaa25bda4c8f62da654d12d071b00d999ad4b01358028def190fe1da986f3a1ac7637ab12205f4f69187b49897599e8fe2ccecf4bedbd59f49341c8eec49578af73c346e6f64ce292609d97c3a528ce26f9192bd2408463b6d04cf3598dd074c8d63f1b2be743f809d5809abeec5dd7a999a70d1aed8eab3d3557e00e01027ed2ac046f5f24acded0e834eab6a57bdc8e0b011b9827bb17cc985641652c74936e49a76e25bf8528d5edbbd37f3d24c49eddc3058ec7a6fc4ca06a5deee24f78b1cd707b5e97300f8be7465646f8bc92a606c0aa8047576248135f912dc4a7576ca3ed0876d700f94a6c5ebbcfe2957bdd2ee01d979e12606ce956bcdae1bda371fc653d55ab43)
(br 210
(pk 9 24 0xbf30526a4c49807559703238936e9c44986b2c8e13665074baac3edb27c46c507c04ee8f47d66319117bb7329123547370dd374f8c2c67b3270fbf487a6e7603729e8a97ee911d81b7eaa0233e251499f92e471d952cb66eb09c4dc2c37691f974e3f13c3816638dc3455ab36e222acc96a6c518993773d6a8713b2822099566daf21defc0c1d1f93f1dcfa8e3be9f316d3e076acda372b712ee5767d6998789115b111adcb73e6557a2d6c2d39d1265354db6d33e96f4b1ee1f8fcc93ec3ed27f866d9b72e7ad337c1caf4fb1c8f22068dcda8fa3dedd522257d5f98378f558513780b0b865b489575147de6633b198a4098226eb099dc6b91d8ec99b764d82e70aadac0c360476f12cd84f08eee2615544734d2198e86e7743874afec712a30225249ad80426822875f8ee93658c4ad82c8c3e66b6e7d5f91929557946b955ed22fe4b009b74fbfd72c1c26cd531b47d9f1f82207d6c9fadcd283edc5b3b0d7a88b69f251b46d0d55453416b222dae769594bfb36070dbdae465525903a986073f84ebc272461cca06c3bdae715ff2629c107dba45fd6b5c76cd0ef1c8ced5a809bc7747011ca371d9bda5afc3a8723aa81befc349)
(br 174
(pk 7 20 0x5bc109a853e499895212fbb05a5afc99874b9827697f70cdc5f5795ec137654cf981f1be29510ec936dd98fdc312dbc3626f0fe381f24c764bcfbbca79e6127dc664c63ddb4784bb970d51307cce7c1cbe6f19825c653ebf3afe57f1d97cb508b17b15a5bdcf7c107c25e38859494ca8ca65b6de8749)
(br 192
(pk 8 24 0x2641a9249b9cf5a5b797dfe066f72a5a1372661c27f35f845ea4270b01a4e57a10f60b294baff7f30a74335db34d723ca71c80e497f8dcb683892a655044dd5d87294709c766b23c4740cf363ae435de20693044974206b0e550ede86e6b3f237a5c3e0eb1ded4e9d7f23b9d8aab07d778242f6b0a491d1e215330d58930711ffeebf87be0a157f3cd7c42f3e4038aaf483c7c8fd510cf886e462fe550cd094989238fe6452f7498a4c9df9260b844bf79f7892c2c51da3557b7f5594abf0fb74971087c1632a4a934b4990724e0398c6e29239bda5a3ec233b5)
(pk 8 31 0x1269b97c3752919bbca2fe298a4e0f838f0cd721ca7098136df295fc3da7c996d09dcf4d628b782f74939c76276f101f29bc6d1ed8a57f39e5ccb1abb865e937e560853966ec51bf26871b57deee7833bb4b83e8e611ae9773ca6bbcd08416c53e59324f9d0737b6d726d4f8dd9a57f65df8928cb17b059a4faf93a6b85e1dcd7c713224dbcdc3d82f4fb3582f40bc735378889590268d40071ae25b86f698675e7563b86b96b85c5dae555d9b4928cf39ce76dbaad3e32dd85e61ff0dcd624e697c4f5e24d7fce75fdcd51a9d3d340982d7e58bd9fc3d94a65c17ba49cebe37c1797f9a57f1f955986ec80e611edee24d541661c999704d2deec9a1c16bf66a489484ee04cafe6e0d7771fc47c5196d5fe57f1d9badbb349227af07f55f3c3b2bfb9e1f33597e6b1)))))
(br 162
(pk 8 30 0x157dd67761d69bba9712d23aa7fc7ad442a53a312fb4b3d1bc667d14d767e14fdd6ac729186de492fb4b3e86636355bc7ef77ebcc1bc340dab3f21ef690965de6887ff029d35433839f4fd798abde7f9ae14eecfc5d9fad836921607436055ac17f653691f25a00e35f6c7bed0debe12d8642f6924fab347a74b6f3e22f9543d809f4e25570d0a9a9d34a98fc3338f7b6d8c02964babbb6933ced0e96e22fe86c345bca5cec9b7f69048086d1aa999a92464bf5e0daee5cef29a3c052e76a3531911ff7a66a32efda93)
(pk 9 32 0xc6bf03df1329c566aa3b358b335b35571e7eb4b18d7f0e1ad1f326e47b4a987f96c8c991bca2925401da59f572619facd37498e26b13b09b85650b5afc4acd0db288ae986b93eb54b67ea0effdb0c66e7e5de1fc2221b7199369f418aa86c3e9d6a86e316573d66899dcbe7d716ac7ba266bf4215983e133c8f9c533f334226de3f2f9f4dad3c2363291d4e3c12ca22ba69b1826ea91bfab971198386c5fd3b947e658f5363bdd56db36b14be77c2ca22bacd06c0907678c48dde9239fbdb7ed14d07d0e0b6d15d4e981ba70487f2da0e370cc3b532eea3ee9c6fa3d3a5b300ead6dfd565f13e5166dbc4e27e485ac3e1d1f8aa76c1dde1fd8cfd0d94e7c9f616da1c31b35444b63a45a416048ae8cdaaf705b491dd3e5356bcb3e79ba87264ec99898e4d24caa042aea9ac999f5ca98f749b680d8cdbe0e1bb0c218fbf2cc995541ffcd54612663de3bc3efa30c83c7bf419bbcfcff3798677a362acc769f33426bfcde125b6515d1bb578dd811c7bfcd61b6df3)))
(br 76
(pk 8 33 0x172a6eeb5534fb6ff4441a9125ca314ced7e1399e744b08d9c77a609599fe1efe8c4ff6d094fc8cb3c8b2a83ba339b1d2e8d3a3ef74b59e90306afe955669d059b77e6f0669325299b4133e19d1300a9e16d8fddd3683c6dc4fd0949f33af87f5590c12e271e788e35113197b46da3345564373cdb84255513a2677358e6c301b22f0f3c1c231acaad324b39b5d10ccfab50a2dba75dd33dc4db744333f139fbe663)
(br 81
(br 108
(pk 9 28 0x914c87f8f36bcc8f35b4db75c81ad23f0fe271ae7c9f29a36920df5cd2d33c40dcee64b9876979447c3ea8c30ed2d3e88b55c4b646eb9b43752d3db04eaf80e61e746a0bcda46e611db649026c54bf86d324eab2f6a22d512cfad31f96cdadbbcd723315e4980e997105e39a336bd7f1b7cd1a96ccbe72af788e97475449455643fa351ff7a64268960cf6cef4906cecaa8fb4c1fdd7359b763925a68f9547e376ddc9dfe636b8d99de49545ebf9e87f2068f8dde6556dc37fe239b75f7f8df54e4a5ca45233657987fd2c03fde19814fbcd8a1fc9356ee389ac9281caadb0db6e1e4791e5b2cd1cf833271c4c78446e4fa76b70671f0791f32d32a20894f6c994fa49ed4e9f932ef81c8fd5444db47d3bb707f1f1b1c7bcd627cdf544a60f27f881f3a3727f86544d699234f564198369fef5fe9828b4ae63eff24e88e3330a3f2214503b55b71acb64fcc9d8af9f75d8554e1b8a3d725289d8a976994caaab6924a3ed51ac3f9c67db71b9c66491db0dff9b6e23f299f5b70d6369df343)
(pk 8 28 0xef3ae3bdf80a7d4d35b8932d54167a7e8dd1f3e77f1445c4912a8896f6a5fd9a67955264e8d73271e759b696c8b2995ac008db35cf7faac9d668fa9a26af39d7cff3bd0e7ccbc44fb44330906d3e8c1be32cb6ab2aa3de3777033459d9c554d539c7345bafdedbbf49959916cd2347b3cef10a64d37ea44a71e678c4531b266ad13599af08779adbc2ab794ffcb6498781b0f2463d3a67916536dc6d9f1f92489c333f1194c7ed50c43dc4b2c6135ae63e23e27739c669d1273e66a24b6d36966ddb334166df3))
(pk 9 26 0x6daaef5793e1debec146adae6e71b90f0712640d1f2daad1a8ec8959b5525b646aa79594818edb76a925ee47eccfd712a8ae4aa9fc29d3f20ecf157da2e4cf7ea7cef5559922ef4394ff8be931077324d0f9439ffe9675c050eb3653f182e68f5ca98a69f991229fef41c6675c333bbb0dbaa985fecadbde2dcef425dc79daf6a75b6ca299e224c552fdfb6d22c2b37b556d512f289c8ec1734397fd72fcfc556543713b9ac71dd957cc88896611b6dbdadb8d69929acce78f2ccec5f2706eaa89a1984663f9773d24855efe20be36c9a3501e757a64ed7b4f51e493b94c6bff79e68cb2aa651ee7cae25375c1f79b183f0b749dda0e559be5b013bd5ac05e8446ef2b04115c8ecfd7799eda16f9a5dbb4c737a227a363ddcd4174e834ee75580dd9da7f46d7c7ef98fd8f0fdbb46a71d7b867d7b493c4febbd1ec61e23d7c931bb3f90b4c1131bfc5bae4a6a89c72836051339ecdc49031ad3e8b)))))))
(br 171
(br 152
(pk 9 36 0x1b212273f46b0c7af1b9bc5a0d0e8ee4e126c9df5e046be323d8c7c9bc4e8431d2c3e6bc28ba3d31b889d0c3984ac471aeebf49a57c73874da3da501cafe81f0b6d9443fa5c6eff70c048605532f99e1b8d91683bda7a18e3ce48fbb05aee5503e1472458ddb47a628345d05b8a16c9ddc736214901585560d37f7bfcbf72059dcdd3791cf93ff8ed435c53c64e217eb4b06c62ef298fd29dd9c4acc24a2c4be8d66c9b4907287b22fb267ac56ca6c9cc29e09e3c08bbffe387e70e639a7815289e3889ca6b51b8d7b26cbd3666c45fb58aa8bd7f1038d3f18b44a710a6cc071746c9758ab513824630b9614a71bd215aecb691e9b1ba1ca60a2e8d67eb0bffa71dfc69f117824e36e9fa68ad45d69af0dd36635cbfceeaf3654e964d8ef9be353445e1062dad2529daf6a3c3677f1f10c6a4dc371b66f4b4314bbeec68bfc4f53159ba8382720f6a162ea03b2df462ddbf4cb252d4d6246edfe2e8944e1449f364e9f76dccdb0addf071cffc4a8721903bf4c65277050214add13c5b93b9c8639b494e9d211f82d0e5218cfdd8ba345b716e88962278da75b40a9d24d7fe126ed452b4bba4e5)
(br 158
(pk 9 28 0x10c56f59fc7a3a05ab40e55ff98c5d1acb132f085602ff859a8d7b82f46ac54f2191f6a47b39de922792893b73d06eab4f47986dfd72250d8431fde0d33b6c5633a4b4bff1ee838b5dece4f6967a6320fb60f884dcef0b2e4362a14773bfdfae7e9b68f3589e8d501d4c0802618b41f2c5eeab4f2290c5d46e124b888b27776287702f4fd6fe531acaad9090f42cd9fe0491a9489f0907397b4a6358a86fb0b382c455935f93120bfbca5b429d962bc4010a850d7a5986cb37184158d53d8a8d29a03896551acce47c442be2c6207368c5dd0ad2dde24fbb8ba712f8572376d8e4c635bfcb1158091648a9aac550ccb5347fb1916e22529b2cdccef47790ddc436719c9cab45985fa535abfc5563d9388631eb915aacc2fa3bc6dc4575ac68a99240ace063de365371338129252c83bbe076063bcc337d7236bf4a6099bca0b44eff292984f1e33ed814d8d67eb98041ff7e51ba0e41d8cca05bbaa26246b13a91dd9c0b6c43ee56299d4e0a89c04342d73e3)
(br 174
(br 96
(br 140
(pk 7 27 0x917ad956ea68e5b76133c838da3452144a6710fbb4b1170e1bea9070da29073f07f58dddc6d2cf47e7fda56139917890747dc9070558cce47e92b054367c9cfae0569499d7652d02b0c6573bb)
(pk 9 27 0x29debaef730ca73d6d99c75f48fc93ef46a448477a96ab646ee6bce30cb47c8686f14043e50fb8c7157b8577108ee1f290696202ec4637c829bc4265ad7805d76e8f7630abbc522ef4f7b6e9b5ab0a488bf2802cb6a7c9eb9829efe31f90a777f739893af0a7bf48b54929c1f7b809e9fee62a1865afbabddfae75c2af71b9d719d8c6fa4778ac89d70d14ea576034a4d7fef1bf18a70ab8da5e99e3d739f10b7e2f18c4aefd2d0e5799d941427ebd94a5b3dee720e65ef3d73b6c559322dba31b0daa75e4435d5ee4b4cc33e4b1050ab087c4a1b041e7ddd718f6315ae44a494d84531f5d8a0f91f8ec2629a72b20d15739c90fce94934a9ef0ac6c2b45bb816b75088497dc06b2cf855b6e60282dfbc5749088bc6ec9809e8919f1df158cca6f628b5c1a15d90dd22150f82ae4835ccd31b054e61bbd4588b379c937f7ff093ef16bdc6e0a634de961e854153705ff876887e46c8692652cadb026bdcc0d3764da48440d516da0ec9a6ced3667c8a491b90c38af7cbb994d9e36326cf924ad4c63f2697a14e3216b6db9e2f10b78b473f727))
(pk 9 28 0xb0eef36443d6e2eabcdd3ba90d29c9b2d2fad43661c297cf49a99f141ad564fd249e9869b25372bc92890284e253b9351ac8f6353a44d55e633f22926c96567753624ebd762d31b92e7011f924b782b637790efd39d36d97f55e3ba6a4b0977e58bc9b12f14542582a563a148551bde26a9f762bb2b212240522d2def8e7ba1cc61f2d4c75a8b54d926562d24a372aed9a3f20ff7994096b221d31d95b2c629618d637e30917d46859b22c36a4a747d7625010e8250bee6e8703f2d6af1959d2671ef3896d74f8e2152508acef1571ff8f58e35c72911de4ace5f1fb6fae21c4d4eef96d32b1903294789dfed30e9dd09eec986b51697c7e375fa3e4d71594eef1dc3a3f29daa917797d24de1b834558e07ebdc6ebc1c02f777ad4f91b9364b26f15c906bfcd583b178a78dd773))
(br 155
(pk 6 18 0x83dabdd1e6f6969a6c4a081b9205220b694f773036697c8642d777de05b0db677a3db6cd6584d47daa673f9714d89ec321b9d8c41cc4e6d904b6d961d30c4afd)
(br 102
(pk 7 26 0x9d0aaefff4f24c49bf59a0c7fd35731fa3c84ca1437f71fadb779591fa586e15374629f7f93d8bc9ac388dff1f926431aa49e2aa2add08964521d863995b8e6c0a30e02de291fae655578557ccaf737b4b4d96a7d9ad5084cd89b45a456dd6f9a26eb4ca7718c443ca14e2a421a29e3121e3fe22f39dfbde3774e2bd21bae5de0d854f93d4cd2376d9ccab2b67)
(pk 9 29 0x56d93fd070adf7294ee2f689c931f9b2144ee712c8b71390e634391b063feed3ffda011d37cd212db34a0e736061bf2fe31a0f9a00c1dfa4f86c935c371a699aca4386fe539b9d4d71c1dc44fc1e763cf705b907d3131c1d8602c55ceff4682a070139b17bc31237bc368f1aedb7b4564a29a8748b6c4b62bfc6b909ff57942bcd9b2982b10f4d634d44ab9112a69b778c6ab771356f2e415c557b27a462dc9c69af38d11de6fcf8842b3fb4acb9ab1787f558165a9737815e3e77bda89a8289ad5e69c49543a8d6ddc930d94c5e30aba45414dedb24c0586fb181297bb35a594d72651574edb468545e15e74d9126e31bdbc7fc1cb9d8a45398df8d9af705abc149c13f19cced7117c73e2d668c6c5520ab345a270b26a5342b4b09fdc4d40936ef423bcb84a780df1b8ec8dc27cb6909dccbe6d06f811729fc6252bf8d75348913e288428155b8ee561d6d83fe92989487377fa0e55433fcff8f8ee8a6a2f3493c2abcaa73e767))))))
(br 106
(br 191
(br 152
(pk 7 31 0x2c09959ba35c45f0e80e39295bf85756199bcff144e3490ffa73bed477859bfda15f3c6f94845b9714a5c2a5f5790dd9140b2d39e6d3e41f4890866f69bc9f8e45d2e93014fcef2b4ba2e996fe19e93fc25a78acfd16a7c361d4585a97696397ca50ccef9a73)
(br 110
(pk 4 8 0x15f9ade2b0f39b9e1d6fe9f)
(br 160
(pk 9 28 0x67369dc9630e7d0c92feabcafcd32e28ce3159c8b259943c76339f8332719e7d18872672b391dfd049943fda0565393da30dda19cbf8152e05468d438e45605228753e654c9159eb701497039be3381e490cf284b3b2fdd8ee5d9764b05a1f2b6b86192c2592b3456f396b21c65b97f44edb4661924b95f0965a8909725dd91bf421c97debb1c9891fa3c16888edaa6519bcf8cf7737f92eef0fb74fa8d932f886db4c9327ed2e5cef0fef6bba9186ff3b85b5446330ae2eeb9fe3ee58729c117a9cb1ff0e4e0afbf8c4679b3b990e761179607234740a3bd1a229124db6ff677b67c05ca731959e7c1e61bcdffd38ed057ead86712ca48e970a74fde1d05bdc9273464be0919c3c3f5220f6e916e30ac2c8cde624bb49ca798cf1c5b27e5d8a0936d52871c94e49463fabf245a355582c7635ece689333dd893126155655c3fb9fd6cd793223ef4521c47323a43939b2afcb10c9377f1192ece5a3bd9d1aeb87f2189c12f6875937baac1623ca6f770922dca3287b3875238e058b48b46aed8ecb23244d67ef9a1)
(pk 9 33 0x8794fa57f1a315f97641f1dd4e2e91b68ad1757b7f7b5567e94e395d829bc5434a3cb960b1ad931d82a0ccfa8ddaee1a64461f7b43a395db278e63af849d21dd97c6d3de69153492c19c89bc0ae9c71acafbb1e4d4605c130a9867d559266bf82cded90a0aafa927c865a579fab9d2c2dd7f5dee650ca8cdea5aa3bfb8ed9d176fe4586d432949994eef31ae0b9161ecb6dfd238eab11b642453963bd1abcb467bb05b26846ca30acb8a44b312dfc12ab05b14465b2e346cee619ebf9c97638adcacce528a6ac2d958a833d517e2e44709e57f4338b72d795e8a028a71d7d260563abca54643373a2ef7cd3780a2d59ead223b37e52946b7f59a4b2acd116a2e7eb1c1249a111dcc63893e01d7d171adee6f6c90abd19943da79dfc61e3bd5e8cbe24b4a904ba702926c5ee9c8adfc5d65abc8685931c6a4b42ad2dee977b45f735582dce4e1765b0a12dfa33ffe51acab42cd718164289229bdfd279cc24e56c83d324f15bfacd3f51a453e995fecd1acfd2145a387))))
(br 158
(pk 3 3 0x3782f2c4f9a97)
(br 186
(br 119
(pk 6 16 0x11ad25db9e382fed91cbd0ada7289c39e3a33482dee862db4be787a37a36569ef138e508cb8a272f91c38e64227cd09c569757ad43761f4b348b24d8e4313)
(br 105
(pk 8 22 0x4653cd3b8645b7f4b9cc93a4163b90d0aec621fd566f2fa1c719a2a5514b9bcbec724c10d9d8ebb18ad9b13153f48faef2531c3c464f762e9dbfaac7c9ae19f89538c43f8d1bb4247c4fef6197647ee126e34f1f56dcde903b141ed221e1b28a69c8b349889ede69c72497f288c845aef74b9bce696b279dc73e32386fe5271862d71dbdd6f9162349a5c3faac466bb35c65f37f3c5203571bb4981d719cb1916d2e2666ae5ed53)
(pk 9 30 0x42d2f6ba73e42a4775dbf9bd2e437182c171286607f39f8af422715c3465f188ce93de39244e293b623464be5d3bc0bf1b6c57131de93059bd864be9614fbcefd20b217b8a48f9e232e8a89282e0b1fb89c88d865f10d97131de9e875b39e63a32b2714e0cf4a1cde976391da58eee323f3dee4395766524c2bd22ea1c1705893d2c87257130c333b0fd321e12ce9c18b44ed7c53172986cfe8caad0cab35c618dd56efbb0e734624d105d183752e9e1de88dbb4f3487f6393c92ab3b8a87a6eb5638ec333b925a59263f465f2212d16d7c0e50b4852ce68b74d38e35c9e317a729ca19bd7b8848c5a972fec9dc9cde470637792f49147aca15cb07f4f668a5f257a396b560b5baab8732c9c2721f29ae2997177a71c27216f8992e2d05dda89476974798619bd3bb289d0c5aa43756c4a1fcde274213b2c0736c6d5396716597f0d90b436dc398a3f227132843e19a31948c9d765f4bf9ae0ba5b5e47e786dd5dd97dc30d93c910d5b21e1be0f530a73)))
(pk 8 29 0x5d821e2a32395a9bf2b1c9316b35e8428d1db1577cf4f8d77255eff12652dbc72d72a5d9c52e65881332a9ad51b8ada58fcc6499bc8b0e97cbbadcc524c8e5f976c9dc4a2d090de12252c46beb8ba1505aeb94e8ca5c12c70aa18131d85b5ee4ad437ff028cc7e29c85fa63afbfa1e65195edd9cd3c3a743c7238ba6061b464ee5f2c52ed939938c55d989ca37315bc2aff1393e1c5cf5db6c77241e7f8d6db3b9aac61be64336cb2ae5766e0a37bcd153fde63189e1b6c8b2945db22eb2d76f30dcd60ace02cf91684cfa3125a12eeec4a48de4e8407a79f80da1ef7e9c975dcc39ed8fc5a5614eee63bbc4be7abd195a89c429212c66375d8ecfd365bc6f4f3985526398660f07c2a7ebae376cc3a304af5fe1d1dbae730a8df6543b9e49b153e2753))))
(br 181
(br 96
(br 158
(pk 6 16 0x1ba003b1c0bb854677329986d5821a3fe6f8458ae51ecb8ebbb90e59623b1fd57962e25504e6b6c3c7327)
(br 162
(pk 7 21 0x579320a0aa8a04525a6f4b9c4fc93594ab38dd80bdef4d5b68f0def50e7d39a5ffc3e85a9a779fb6d5e49169581a2d3b008dffe8c654665495341611dc817387f0f49a815cb2a9aeba5c16198fd16bab00919eaccec2e7fd661fc7e054d5aaab3e68b46e1fc6253478b724d6c8748f3b2308c08f697762e21de55a834735357f8ecc5e8de9d7af63)
(br 105
(pk 7 26 0x4a84a4051a65ceab6682b89713d69a356ad2ca5514643b12ab2a9b86e463b62abc4ecb2eee87ab937a12e6a2e2af0df6640cf93e8ac8e1b4baac9c4794e2517b21bf4e608fe724541161aeebbd1b98e7cd0b1194ee75591ca71c55f7dd8ce92db)
(pk 9 35 0x55849a04aad937b8f798cca14090b4ebb3bb9bd947b38b9abcb93ae9ae29163ae179d7319b594de49d34733e778d884049366a98e7cdb5315ce7646b9ccb73270088d8f6a93509adc98a62f770cd82ca07bc45a130df8972920cc75b6678b96719e64289a8da11b6dd731dec4bb165b26c73d4f82948b49c7eb51d82702c98ec671b33c2b0e59a2c19b6dd18f3627c93576225b4db659f10459afea35b72cd33de6dd9cefd54277bfb820a1b82a2e4e3b5a84e8b696522663e1c599bb6476d2d6a53943b15630719929a6a34ecb7f5d8ae4b9ef42e483ec71697e58a736ce08666529d2431d9ba24e65b514e8b09c147e363b498af423724b4b069b4336db1c67fd90cd95b66d630d8fd6a0f855bd195e0124cde01203b89bfae9a8ffbcb1610a8028c9d7426eb4a490cfbd1a3f69917f0a962c9b055fce5ab4d72490a9bc7f950e0a3bbb1199c3f83e0b74eb5066f4ed9ef29cca6ac21519d4e631d91cde772b))))
(br 143
(pk 7 24 0x11b29b76719c2b982824c6ec43e7704473db38a7d4e2ef9ecad9e9c9d77dc8e3b2762718ce4db1fc2311cff3f2c46045df3d4ccabb4908dd8ccaec944c9ad2daa73fbc73e9c0fb194e02770fe49c224a3a5ce7bf4ef15)
(pk 9 29 0x73737ae9c1f2b5d2e3b049b12c56a4d42ad90a567459b68cb3872cd4e23ca2ab1dfa2314a050ebb2fb28681a7362ad595962d051d814fc9ab64fd0cea5db2f89c2a53a1eac33814714adb63125bc4bf983e732c5b2bb0b393ce239350281368e4cf13b32475a9bc4b29b86088ec7eaf73b38b36757b1c12e72c42f651c30567462fbf4129de7ee181a1735d8912009cbf4cd675511853339f78673cd43b6ffc3bd5734161d73b2f11a5aa8288f3a6dd6ee88cff32ccab32056f31d66af2982b28beabde229b6fa4b12eaab3e20579968fa66edb9253bb139d3567bb38b188626a55155bc4d54c5b9a0500edb269d3aac2f7131d343c249cd1bfcc67eaac8e2d4ba74aa0b299dc459fa39b398c1f5db9f1cbf840f8d91350f9902ed82f762f3365030532f9a0bd8a77539b6cd7a6562a3d58a40f473d0b3672c99227fcef7e87d52d514ecb288e1680e0f73329eb781e676c9ccfd461f48e390fe0fa979bfd51044a6c71cf29fa21d35163d2acfc8cc7459bdce0442db623739388f09cee65a266adb20f2301f32d932ed94c8b7783ece654714f6622ffcdf0e1485a7ca6c7cf)))
(br 162
(pk 8 25 0x1fee889aaaae5de1b0d10d0597c2ac140e495cad517578100bd379cf3d37c38af4bd79357451ea58e492f95436d2cc77a1535c8e87378531c669caabf452c737a1d2ed25371a693b9429a4d3ad577abcefb924932e6778967ad2c9379f448a7fbbdf51700c398e650d37b492eca9d5f714d38c4d2d26af7e868933dedfd120ae7824f47d5594d552e6f4d6ec2a9eadb8b92476d9b50ecac737b18e68398dcf45c111fbbc5263d253b4b4381ade7bc624cbb0b4382f2d)
(br 152
(pk 7 25 0x54c629ff2e51669cae9d17069bc637fec94c533b24a0e69f318dde4e3bd261f02a43771dbcd95d3b365c45f3ce3bb34bf4614356b1be80ecd6597cf556d93783e6d309ae69bb13b28514e9611c55e65dbf43bff37b34ee9fbb24f14fc66c9380987cca27498702abc87270277877151d9166241718ffcfba405d39244e7eb4bc7)
(br 134
(pk 3 6 0x1502af3b8294e87)
(br 160
(pk 8 25 0x35d9785cc764d4ee7a4367f7f813651e3290360e67b547ec38e72eca9914b8d26432754cde0a2d1ddd98a8c53b50734d48cf4762ddfe537116dd82f98fd29bfd6ae23f897b5d911bfe8b0db324cf11cf4b1d89cef8f01b2e06c7ce8a66d5d9153a7e297a30ce8eb54278703e379f5d3ec853650e23b98581507ff0b614e6e326434d2d4efff3013db671c6d9c245b18617d1fa0f3ab974503bba0a8f33d1abb1cc14937e85a0ad2d1ae189c176a6db1907ff34b11857f98cfdf339)
(pk 8 25 0x126d2ec526fd14f0e1b21c2b64de79f18fd3b365dc7e829dde63b6c9bd0fc4ef459c4fd22d3ad9b93bc8b6ce689d8d270c54d4efdecb1fb6d2e5f3789da7a71fa3ea2ffc5dbf414fb0700a990e0ffa5a5933fe736714dc62acc80b34f367696e06b35589cc5d94bb1c6d6f07cfd2fda8f302aa9cb6c0fe6b15b2654594c9ab18d91a51e890e69ae2b64da05512ee6f84f566fef1cecc76ff0e8e48b02e0e2254cff0574b18fa278709e353c7303454c7435981a870222ed4694599cc4b658a0fb9202a430a2d0e2a7e80bff86a9c3be0643968c4938e6154981f290086b861531acc772d14ffa0ec7138a7481b0fc606b7a3314f3d224f8cf30b0fcda8f6cd56cad902c540be065323835822daf)))))))))))
(br 117
(br 127
(br 146
(pk 9 31 0x22ebd9f522d505658dc3ac71dd8c53ed0a97c27a92067c952d22c5b559a1b54f7a2ef5182cae47068cb056f058ba52259ba0d45d857b23ddbec1fa042dc4bef466c47a8662463bdaeccddfd5662b788c9c8e3dfb8708759abc868bcf815d82cfd2bbed8e0d2390ae4464e1bdea1c4ec75ef9c4b613901f462a5919f48a0566bf4a4dd17586edf6470682d1ebd89d179707e52f4bd8f5bd2ec18d0d70b3125defe771742a0d7d9144e4763908d8de10bbabd8d765f7d834242914b1b7f1755614c7c59f5f60b4b91d17ca35729bad3694b646689fa467aec132a188d7c451235f94c75f32bd035465996ec132b0a1c8dfb7630e51b0e93e27d1b144e490e95dfd6f43abd568f048093cfc46229fd9f4f6310dec0222e177028de365f4f995eb1657478c3450e9958d8e622b84a29e1fe1ef1bef61d05118d83bed99c193e2706a0c5a78d7e825b2e606cc78d23aacc79506bd9cded5281bbd9cda65b75cf2db2942aaf4cdb20901439daab7b47b7683f3)
(br 121
(br 108
(pk 8 26 0x3091a7c466225707c4b1cbecee7ba6911c7d723c69d54a48e3908ae3bc8f3c456dd4d5917f6393b06a132175ded1194b31efca34e7e12d387b21d28e7d592c88a3e8d5285b5aa9e06233739ff6309c1b9efb211756a52a98944e792cfae193d3a5ca3f068d694e7a3998ed19ff9c6e520bc8622218320fae5287b017db4a445ea280fb9f1106a1444ed28a582f63919dc9e42e0623397d80cf8527c6dd31ea2b65aa42e727b2cb6bb48f791a83239091bd4ea8c9f1344785f6e3699f956e9c8c8fca3725170f61fc86e70ba2b27689d513e9b3561f91bd41f50f5491f18877f39d064f77a346e8b94b1223fb0a6bd4a2353dec017acac7239ccbda30f)
(pk 8 25 0xb60a14e2699922f489e57d9d1e31ecf9a51edecfd3c45db234863c44d14efcb7db685346e5431e913bd9b764ef5293fcf197de8cbda3d855c27d15def51e460ae7b2dd8830a8eef3abd30bbae5a60a8a05461d33c3563c15a58399815de7e3d75e34ef898b6d2b4d22db20f8d761d13de9ce8627c6a98ba40738f45e7ac71b8572beccafb45c8e0f8a70460f58318e52a7d7133eb134257a7dd417a261d65236cb9dcc5314cd589a3f095ccf2f8133e8d2327294093e8d3923d7b0f))
(br 116
(br 108
(pk 9 27 0x7dd5ced91f8b7c66f32f299634e6467a56ff679079093cb4e3be59dfc4ab593ccb8d79a932a74848e8fb9db20f9e9e5aa0f2bb6247dd5966d1fb6c9d52426c49db914a7b54f29444765ad3ffc8ea2339bacf8a76c88bcc196260f388fc6d91dd4a37f02d921a352ebe29507949f47c1f79bbcf3cf34a841edd38c836083eaf4e90b55b23f79f520e7cea9e5a78d07b9c9fcb115e5567ae3348cf5f7b70e16caeea3f60c19e9de9eff9295e6615cbc81b1a0f3be1ed446adbecaec24543a0c874f3b4853a52b9e5c8791ff3bd987b5d4d445aa7d5596d7382964b64f862961597129d6fe57a2fe610790d4ce06420461460f2faf71f32c1a176f677b90fa8e0c433641ea6e797dce1d074a5e1b8920d1f0e9dd825f017f2299be47d193cd71d409b7cfed18bcf41b6c160d5ec6ffb29e94fb75232902fe79dcabc207b43a693f28da61528891fdbb9c8ab922fe2e842b3ed1b50604be0baa4b5296021e11c1e9446eb34e31e0f8913c1f2131a5830153493291bac68778d47c52c6d456fe696e5ed7a65128a1ad49e3f2382dd76cbec84a6dedd4ee028b5cf85)
(pk 9 24 0x7e9ddc60f94aa6c68a5c24532850cf021ee789e3f83234744f9f30969c0416348d3f70d3e2964f4642fd07d065f1d5bc7f9028dc80715744f41bb95ae7d6646c7c477b0febd4fa0c9444b6d106db946b8ba296148d529d4fd4490e6c8157b6f0132d127e8f47dfd0f1cef4e6fb66af65891a9fa1e8a362227e0065d8e15d43b1eed0153d85a55a7712e19bd3a8d2356c4febaf6dba7d5c0a33db59adfc3fc2769aaae1df691a1bd7b7aeba1ce6977d9728d3c8d432f6475156b712768c7830fdf4e8dec4b439cdcf297087ae8dec8e7d3ca3db6d50d878730d3fa1e6d98bae9d3bb0af611c687c737d11ea91b56768eb879191de4c2aef6bf421f2db6573c96c179aa6d8c87efa43b62c2fd545ed279517724b89ca0481a8d5689b9e6ae505b895ec1f9fef02a3c893d345845ac19cd820137c25e55a732ef67a1ff1a9a77e69874a9e5ed06e37505925827a861fed96a73dee34bdb9fda659f53045fdb57b0585f3))
(br 161
(pk 9 30 0x9711a82c3d766254834524efb1b237d4afab1d79d5643d9565e653975a95e275295e1e75bb65888eca45e8d9af07a1035a51392f57f6ce07f18496ca3e317f428fcde5f61368e4671b5d8cef4fad294e1341171ab8241eeca2d64959bfa1518a0c1aa26770d8242cf842ce6e9f56ad296ab6febcd1830ec9a686975594fb3852db2c7e091bd19853ed36c83c1246fafeb8d1777accaec63bb764fb394cbb1b68bc5b9bac266962dfca5ce091bec2fb29d78ce7aab04bb816263d52bbcae8bb8e3446468fa830a46ce777a26369acc677dab99e1251a348a1559cf88fae59de69118bba67accafcf3cd3e5b9e7fd3f2147c1ac2add171be76a5fdf66e8f7351a96283775fd224cf5985436575311828487313042cd7a862e825ce3d1ed848c2a67b8df61e3a1e6ce35da6ef7ae7a26834faee1ce739de8c68cc3108851835854e068a853ce277743dba3c624a34464e1fc099482d561504b0987fa23b323fcfd446ae3d718de46bba31b1bdb2b5609966fba2d346517534aec204a30687827e302653ba9d47b05c670d0d90a1c6fa5d854caffb187abee262374c14e76f0691b0efbbb4f)
(br 96
(pk 9 26 0xf5ce588253eca6db8c796f1cfae7a6c4dd11c9ddd2136d48df69cca02470e745223dd58f2d4ee46b974a613fef36d86743bd16d4f2db2bb04f6ec37069d76c175db6456395d1e8991bda9f2ede9dc28de37a996e3286ac22dc7e8f3bf51cef41ec23a478043f90fcf91c8947a3e58a5d17187ce3d89807091f97abbc0fefe659119af7819bf9cf9513609e8749c468f60a1c8e1785baac3f91d0074b926b819bd1a8281357b2b14dbe0a444e47f3837da75ba2e40d95aa9d65a44143a8fe102abbb8151e1ec61b49fdba76e5c4994ebb3428b6d24296aa644837c299aee734519aee6ea1dd702e39cd827ac5ab27f8c0b1f0007739120253494fb140a934f55e4e249148f81eace37f52b9e4ce7d59a03b4ac987c4591398ddc0c62f032e29939d5eb0417918fec0733b4a1dffadb9a37e502f3f0fe010f1b)
(br 115
(pk 6 19 0x1397f9f0bda0d4f4c394da56ed58f8245f0f14d5cdbb32441f1e47cf91ffd1ed9f3db1e8c0f310aef)
(br 76
(pk 6 12 0x668de1230f488ddc3444bece33a28063ddddf9c1ee7a269d3cbda8f491b4c424b3cf85)
(br 98
(pk 7 22 0xde2fa3abc0f90813ab676fe650b32849dc0bc6c05668f18814fc8c369454d13b7f2faacfabb059dc04fd598a582781bfa023cb110a23f355095658ec0cb657670ab37f51e9d77a48b719d1119db4a62dc1abdafea3c36ef4561)
(pk 9 28 0xda3db657bb489e572ef07bda8a25d252e86ca24b795f7e4474221bd4e857f69b9957d9c123297d3ace1e2db6d186d67eafe8c4fe99d13638358a5f2b9ba0235c73e11e87a28d8c31f59eec0f8f0a2ecc11116fcac98875e00e129669abf9d4a96e7b0509117acefe99a628f0aefab0889ae6d11a223633a4bfa23c215de7e19f096d13309bfa9127ac5345fd48824be2fdd91805f411497d2b39eddb188502e9a84c28a2e5736ba1d0d6615ded67790154cfc492241246feaccf27d16e5f5df9bbf6e61009bc8a1468f7976b6db81674378591062366fdb06e1da637bc9820bc855e971b9cced56ecb1e18ab8243f4603d17cc45ab7e80b15be12dae428bda9147d9cf433d6edefe851b684d6623e7a15426addb77b4fa794e8fda647b68b8626d57028b3a45ed4e8cf955644bbafeaccfdf330f7a3c12ee0de362286cbe9d114a5887a5012bc47ca3742ce150e0dd991f3ca747fb60d7675739e3c1bef2249c2fdd873f5c1a1ec6dea14b472db3918a6e12da69c6ec130cc153bb1bd7c1baed9de89224e1f6bfa5d98851fa677906ba9c7987bc7ec38a67e9dd5)))))))))
(br 119
(br 146
(pk 9 37 0x1852fd71a541ddabb2a44e71c835fcddbb2daac86f5bbbd5fce6d1759a589b68ec22fdab2efc4ff190ab05f6d92fc9c0dbfe46c7d4a25b6cabdfd912be740be34c525b81bda0dbfce45de2e9923b60dc79de6affaa8fb3e0dbbc9cfb46aed5c9f70ce1c88967d2b3097e677e06d237e57f5a769bda7d9cab765b5516c1ca3afce2765e8b983dbf22c7e8d65a66cd13b648fde04fb076dd8d69f044ee151f827afde2b7b59ad979a3c4e14021a008c546c7bbd224568bdbfbfcd882ce72b0516e75dbeec5f37c37fb00ec96a117a47610689d7e59b0e39a0e2e43a11e8b7fbd1e5726a27bf65798ebdab28f46e915ed1b454f91ac2f1ae6dff82417bf724a13e72d4dd3c9f5b28cb92c13e48181307cdc3de739f163532b12273af5ee615aeb51ad7de640c1f609dd5e7c8130d0d71f054fc7986a0c47c6ba713855766e913e825d72badf022d4f2bf1b04aed331ac7eeba37ecebbbe5cfb018b86b77a111e4513b35df0ef691e1a390a9f46b5d91ae75bfd721d0b29dc032e4d55ef32b8fc56fb0a2bfae4d485bd182a57609dcde975789d060905bcc847bcefb23deca5)
(br 116
(pk 9 31 0x1fe898f444efcbec156ee6428b8fbcb871dfab9c0b14bd4c30e3d6f2fb046b21d91cc0d872197fd44b7f82f45c16f68c53ae737bb47343857b26fe9cbf83ca751fc8356e1f0fc8a420b9bdabcf06b46e13717cf29f2068cb9283312c1628352ee639dcc0a3e2a2e7fec70a28b8ff543289aea088b5c36838f31236dfbda753f6dbfe1c5fb9be81aadd091e0dd7e2badacae9d5e973caf65b47ffaf68fc8dab2a6982fadb3a95b1c28a743f78f3f677b7a330a0ced6fe0bb646e0b378acf4fa3548c62db0da75cc268fd1f3b9edfaf652ab9de0f91e41816fdb4126ae6b923e7bceaae73e3b2c6e6db2d5e6aec95dccbf63fb4032efb0f9bf65b7a33beac1652f5cef0c30d15b95857aa65c79d1c24eed88db7de77b56a21595be15502f0b9402893b4678bae2462e707ffc5f4523cdc3ffb11f3e1c0b9711a2f5e41e388a3f479a2ff22e622b7a45dd73ec2d5c0d29dfe2b652311d1e43ed987967d2ba0cf25b73017f77b0f)
(br 161
(pk 6 14 0x8db61c877af3012f5170b239cf2e52a0c8635c541454ffbf46358560923bb1185d0bf6077cc57cf29447831ea0cc7a8fbbb2fd1f78161e77a1)
(br 166
(pk 8 26 0x5f919673bfbd4c4b047a12e9c27373ad5858f2ba44bb0b378fc738dd55987d4458727cfd9a1468d7f5c91ff650f4adc367aa136f3446f0e7947bfc8a0f9091abd2ec73e878cb0eea378b803d4122757a3243a3115e8353bb295556dfc3be60d8368a47abb553e0f7317697bbea0df3b985fddb98225b8113f22ef08fe7a2bf2e696acba50f6617987c5dea9d59f1e1d30aa88f747a84d0455b8fcd62ec36db57ba235b9b2d8e97466f0788e65eabf03c7f139be1c3aa365059b61edd03e0f54b00ea87f0a23e1d2e4f8174e4fad83f17177d55cac2fb342f9a25b73df86d85aa4539d3ee6abebdd8fc0b0f139aaee54b835170c5c3345bfbaf0e07b2afd09851f7994ebb28243a46dfd1944d3ae68b)
(pk 9 34 0x2752222c3a34d91a52b5d69d0b5adf7620a746be5dc4e44467a021102f2e659dbf0bf7eec43e230779c1d89b2e3c15e8969f9ee60f39c39b75dd4fa3354e4c19d17f289cd17e13791c01735a9eb04d10f09dc304c8d276ef9e6513281500f13872b3927242ab54eb9eca5fbd6397e1629dcf0d07c3db2cb60f2395baefb217d17dd7ef23da5069f23abe40a5cde36c755824bb4d4c50097cde45eb8ddb2febd39d54ab43cf9cfbf9fdc98238df3974ea6b21f290e4e1ef5ebc1ec7c3bb11527c695e9da5b06b1c8ebf25fbb4389d9513ef1d773b2dd8df6ca446e2766b08d616232ae1fec472bbf73c100eadfccca1e14189cd1e360d8546812aadfc5d64c737aef07d4a015e8a57dbb1469bd969722dc0ca74f8dcfb1b98e5bf639033755e09fc564d9a39657035797c4f7e14819bac779b92cb1ba5df6458351a4410f50b1373c16ee00878367a3fba723c3e0ff13117b2438a88ede9739eb67d8b8466e9d54a148b46bfc6e898ad761ce8ca7bf6089dbf9b1774ed7b4f2bb651b9f2ff55b4d1eebbecff7a4744dcc739e4dae1d09b7eff4b9bdd5d169a26f3639dc1a160f45dcf57)))))
(br 115
(br 155
(br 160
(pk 5 16 0x30a19f46833ebbcbed927cae5be422d29596158ece6f15cd6311087a1c37c2c467e97)
(br 146
(pk 8 28 0x8db1f9b43f02cec77a150495c8cf225a93782c2a096c90d962e874ee5f3cbda6d4d462458ef63ad49ef6355e8771bba02f6dbd08ca5e9bd8e0bc8672535056fcd9af3b4098b2929d9c02fc91b9f2f4ed57af8ab7d6c47a1f0fc3f47062184f7d02ee859060bc267c4d4363b6f4163c3f0fce4ce6b1de4f3bdbaa1362c11762889bc72ab738ef9360abd3a6c54afd8e2e82d08ce6dbd1746babc3d854a75ab92e36dcb177412a5)
(br 112
(pk 5 17 0x2faf41dfb92520b43908537b9252add11058e907565fe5b8c0b8e050f6c88c545a97)
(br 121
(pk 8 30 0x238f18a113c2f233697c1d433fa72142aadc08d3f857c8545a311bea88555d9f7447547cf896e718a3eb56af74eaa72344d1d63c6f517243d9f0b08cd567407762f4624f36b4adba355127e0f4c19cdfea9f5702c22cb13ef51eea9d63b9c62dbbe808a31ca3c6063acd445ce5712f6c0be320d7e0aa0fab8f08859a58b64861557887ce37dc601c2a62993dce57338788d1a33e8cc74d4be5d156770aa5)
(pk 9 28 0x75478b46e577f51874aa0b0046742dfc120d428fc3a11f794a8f9546702e3368245b87514675730c97f06a44a228f8776dfd0e63c9abd0a9162104211676fe1d05d960d51e61b8d8a091dc17a37a0b5182288a75de674b82fda2e840d18ab0cf855f530c6ecb6d8ba0926a150aa657918fc3f0bc455556e7695cfa21b68a63a5f0da94467a68dbc0c7eadc52c3ac33e05f1e31d9f9c9f0922e0c05c19482c2bb12946ecb045c6ef6387c1dc2c3eeb5e233912c5511ad59dde0b6f005dca72675c106fd7b7447b241f38053516a5c772326a9f07c16e7578a9d61c52126cff53e94cd882f578d3756dcf8fc1727c6e6f16a346b34dbef02ab9b75327de4ef5281161df85fcf9e51a0d5a5362a895eb59966967df5de53b5154934de3f6082f232babfba05e6d96a5cde3f2244b2bb34f29a8fa0be31182a7d06619480704179b10e45aa765b6da571c797fcef53c3d23430f)))))
(br 162
(pk 8 25 0xce148c851723a5d8e5f3089ea627c8908ddea5d9c2d2e89e12570b4c44f2b148512b8ab171ba9c4f1519f8caf37854ae2b71a310e0cbf7b15e02c12a9e99c2cbe0a63115d794969edef9c790c4b4be026d2317d9cae5565a3d958e9a821af61ec295d4dfd3693d1e42539c6638b14ebd90ebd9196dc64729d8b6715ff85205a7816577b62d1e317d02de711e5a9e9a962795791a5d065f378cf0fb657b9e150155b2d0e5f09afeb29febdb551771aad962d536cc835315bba5395d1edb639acb55ed3174a771a2e65a7825665f0abfa311599bfee7808851b1d951e870b716db39)
(br 99
(pk 9 30 0x2b36dc63d912f87f26b7ec138c35a9cb48e29e266c4196454eff65c3f38a73707d5e8b97e147aee97638a7cf0f4b42d478b36c6f0603e02464f0bba76d9f43a27c2f8b0724fca8708f13bf21d7ea01c1385820f9350e83a8c2777011af640fe889c68f1629b9eca390ef38c587d269b26c97efe1da2279cf0fea58563d5fa268badf2388b5ff3acf8ca6358a80ff0e4d4ad8b3b9743448c3a589268d7544c4a324740745dce2744daa9e3ba744e9f23c25f17cd6876db2c187a9e3f2875fb9ca66ea2e2d13abd95c6e7855b25f469351cb0b0fa9c6051b5fe2b4b987aa7b6cc2eaa77e62cb4ff2c856ea6b3ac1a940a751fe2cb67c77c23bf4e278fe474b85b5e11dfa2c47b662f3814c4dbc16388c9c026e2fc174f1c90e2630a3e78c29ea509ef44e7f252af4d5663be7d1a872c8c5a33fc7a5222f57baa79db7e9d774bfc2ab4b90e6227a9a147cd9967ce238d17e9edb3ba35aecacaccc4952c8189dfe47614ba2e07293e2cbc913651b949ea990e368535845e0508bcc3b69e6ed29d5890fe1bf3c1a1)
(pk 9 35 0x13c68b2a2688b17c6465b610557a72274eb862e9d5958ec591626719649d910e54a295d792563d27acc14b62c98b6c0563d39bfca1de332e2d01c8c68e147da54b91d131767c7a575ed84ca9ee7052ab4a2ea2653b9261b6fda18a7ca5725b60a45f782460da646618bafa4d57b2940b870b2a746dfacc819e44f82abd06bdbfc8bc239f3d41b0af62e94a0596edfff8f6bdcf439962fa673c047483624caa72fe5c0a795ecc479e7423d43b8c09bf65abdcf2d3fcbd85e2ce736f062d571dc9aa0c8c9f3d27e0c0a728d42af45cae3116b2dcee7b17b65f82ceea3ea3745cde79658754f477e6bfa5c865b2394dec2bec4bf872fcc4be23e71e8fa6f9c85ba5174c30f78d8e5fca7f9ce16c71807ca472c995fe873f21cc32fbaf24232554fbd8b247726bdb608bdefa94e0adb4f1f90d4a2a27ca5bf13ef7de0aa0ca7659862d4facc724197dcf058aef61599d4a419897eae719fbba6b6d))))
(br 155
(br 99
(br 171
(pk 7 26 0x8d1a935df09e95cbebb1ddfdc5a35c39990c99e130d72678c576530e86cbe1417e661d7f4ee4f69b6d8a4595d1ab90da33dea1f3065f23e711a6a2c84d56a2ca4d3d731ccbe1d4cc851592667a5db6215022a72a5a2b260641a06737de2c7ec2eb3e1f90933ea6b15f8b16b2c6e474b854bedb0d9f45926a771acaefbe065c9d51b6d5ec5a7c1106cb2359c87cf79cd06a5)
(pk 9 34 0x185ce02fe1ae66da9f26a1d04933c58da5921f64c5a10d47d1b1d2e0536bd30a1f6c872153bec35a31ad3a8fb54c0dc0dce14178c58516b24893c643bbcb4615259238865df67e36c694a04fb5708d0a8733d3ed50290ec8548d7a5727d33c5a32949ab9efbf69f673e2d891081fcfbf8168163b9e155cb9d2e7a4d43eac6da37301adb51f0a496ca5dce624f27d062f6d021a2d747c92f690b9e7aaf00bb88562217d62cc1e74f98999a329463d44cd0696b6cb6fbd3a1b0ea5c02608d94bed3a77eacb00435561d20cfeb89534a546ccdac91c5a9d0ebba5c03f623d920e1d96142a43bab65cd5931bb1d96528c9224bb8af85c0d1ae302529cdf63bcb852d075e15b53a9330da339aaf9c316ee2961401c15594fab8db2cb73899d585e737a6596b07bf9de7762ccf65bedd43a6acce7c4960879334fb0a9ab92b9cc0def2c8db7a427329926ba83d829aa7984418d9dd3d160574d58b1ac14b28cbe439cc0a7d5eab1893c1b7a0973c1eea7227d061adb7d86c83eacd60935188db2caad9a314b825ce6c596b97a35972b36945a2cbbd0e3123a5ca49abec283dcfbb))
(br 95
(br 121
(pk 6 22 0x53d6969a8a27a4b04163bc689f9a2588d6dfb5d3ac112eeda61d2b8f7a8e4e677b0f3c754f5301bdea51ea6a0f)
(br 162
(pk 6 19 0x66ccc8efb33b1d2edbb4d76392b9de836d4b8555a3eb9224ae9d0d6a6bb1f8e50c12c35060a624d49ee7)
(br 160
(pk 6 25 0x5d1a9afb30347c47d4e7c214de3f31f3412addd1042970a58b3b4d5b935049bdcfde9d33ce6314394c6b19eedb239)
(br 86
(pk 4 13 0x126f52190f3e2c9351cb646b33ca52ba668d)
(br 146
(pk 7 23 0x1873b98916bb2c7ec73789e00b3e9596b926af40be61511a1c7ec70a9bc6c0bb72eebd3a27da6b93b5d357aaf36edac20d02c3f79de135523f670ab2db7379ac017b7e2e88c4d4be0b3626edfb98126c46d7dfd5c108523b38ce8f90c16c74e8119cfc6faf048cf76230ddf816ae3d2c53c3582dce0c015209658342aaf5fa74ae730d8d6a5)
(pk 9 30 0x11f50ae89d42cef152fb099e9d0e86c426f3a9dea5426059645642c1276bba9f20b04869b7697a201ade5fdde0b4565c0c17ab77451f0e826fceb0e3f2cfcc0aa667a748777baa9a0d1b8308e0d5c015fa1c528e258345afb015905d197db2ce972111fcc25a9a184f63c19a506bba679a2574641f56143f38120202822ce3f46bcccf0da3738142cc9a118a2531d17e1c5349fb74e86de8cf1f119b2f53aae3b8427dbd0a054f528f95c16ee86ca687d28ee14a361ef14c5ac5286094382dd47e5fc6cfccc99974bf3a88d9e666c596e7730bf0a5f24b07ab2cfaadc8acd29439cc831bbb01b73703558b53e9d29a799cae9a83abf10d79078596fb16aac5d43a5db24394cccbe41ab854e66b0145306970db3afd5b87ac75fab777068b52fde15049cc6b7454a1352acbecefeafc8545d1aca5ea7339))))))
(br 169
(pk 0 0 0x0)
(br 160
(pk 8 41 0x43a36583c999adce76b8da8d82375342e5b3d1682f47cbeaf73bedbf91f9710d1ceac74d596ce75d93c824626f4399e3aa1358cea619c358b0f31d062d439eb2db235858a68dee812c8aeb33673b41e8f95c62297081e92f6b34cf5c9335311a666b439f850469997c8e3f0afb3cb7f05b3b6596e8bba3104b0906df3e0767ce441f5bb27c4e89705b3e136a19357504ae5ed668cf06315db653e14cf231cbe8ce9f39c0d6c9dd3e3f3c9865c1643d5e657f23b2c29bc0bc7308481b76358be1e10858343d58ea3efdb92426f670c2b3248aea03bcc6b2995d15922f52104bba148e5b0f6e49e6ac628705a374c8b)
(br 91
(br 166
(pk 9 27 0x16a67af00b79ba33a35ddfa2b205e935846b2f8bf8e17ce6a35814fb14124302faf19f9d764faed6c34d8a91df8fc0c52e718b546b37d34236e83dce5f16a116776254b3e5c0d7633a9c588f82149fbd17e33b741ec747cf956e1b237d0f97e3f23d4414b33df8d60f613797e73858694aae639bc1a4762fba774d88340bcfabb639e9befd032d424df933670d559e40286338784cd9362a3ef298d65747caa596af40fa38f9e701ac9b1417bf3b91f4a40c39c2f2182ec5703bf24859c0edf115bc7e1b1b8c52d41a051abdce1151b4467358cfbf8dcf231781ab02f761ae9a57b78f50c777351b99e794f874866f4905a90eea402cf8206924ee67d542345e044f3f05aec3f6f23c38be3de71f86e9bd0eb31f8da3799cece3b8cfce863b91a48d619d56f37f4e4d214cc2e6ab353e576898b771190d9a9236f2fee9d69deaea780fad9279c6bfb0ccd03ef9069dc6b2fdf9821b298d67e03e8d76c5afc55672485fc0f5)
(br 158
(pk 7 26 0xce4cc46bdfb773efa8f4fcf2474b9d56a97378dc8e2e86efd963ed8e8d548d723a5c1f1757eaf2c8d618ac59b4591bb2c05ea5fde9da4536b1ca9697248b409bab45ec5fb1ee09d5bace47774850c65d7e12fc54ea1a755887db0bb8fcefbf4f4b8b2cb21835e6ea121acae7cb1d8b0f)
(br 162
(pk 5 16 0x6f658d60868e66ce1a4f5dbed48cf56c74bb9c29b519f16f47b0e33a6a15)
(br 173
(pk 6 17 0x73812d94903ab2cf9d9d828d417d4f297317f66f19c99fdb9ddcfeedc77461df3373b3fadf2bd786c9a97c17bf3ef2c7dbd295f964425d)
(br 172
(pk 8 35 0x97fab2da9a2302339be02f691ddbb105efb6c9dc3a6d16bfa314cd3e1b06fdda7df5ce4502f4a5704437d595e6f688dcbe2d4b8bfd89d5188f9cebf63ee94058455d9c152fbfa3770305ec5368b5ce0885c778580825c0dfd668c53e1b298abd4fefc33bb87f18911ab7f43f9f0d94d481206b563b98ad968855d88fc6cb4519d8fd82f7e0e91f394d3aa329a94f10f04bb048fd1a4f7f48a10b4edf46b3ae5a53919f2cea19d09be153656c2d7c51f79c421215605085c3e50ad56f96bce152f82fa53bd727d69b4a22f2dbfa575da32d3b9c5db9d9d096d4821bf6897cb6ec5a50a9b129844e7ee8fb963719d4dfbc59ed0bf7e6aa36ed83d4dd774eef3619cf0e149f88767294fafdde6d1351b1f53c02e7bb2efba161b59f164659)
(pk 8 33 0x3175e0f804ec7162fd0f78ba25da952d93316178057e566e705e2ea6a7638b0482fee6a678741f1aca961b3bb659321bfb7ceb192b8037f8a4f81b331dd25c0d931ad495e3bafc34b2292d1bb2ceb2e19fc593abbbb126a3b12cecaec1dc5a90b25ad55fa11b8ef9317596e70b8111fbab361c3f3be0817817f2a5b15ce7ca3252973bf55f2bfec1b5be4d412f35d95d512bd9ddd465822d4b8dd9652c48b52c8dc03d486c98cf10efebc436f8043e5455c525d60b9df65f65b786ef57db166f5be52f315))))))
(pk 7 17 0xa7be66f32986c150bd821d33ccca63384b5357669b4529270ba2f3ea3bf09647a25bbc870e4cca73e2b8b2722b87aa584729f2cbcca6674d4c24d5b28d2953321bccaeea9f36896439c9888dde2c94a873382cd60d93d06b93d0f))))))
(br 97
(pk 0 0 0x0)
(br 159
(br 99
(br 162
(pk 6 16 0x1850616b6ca77faac5ae0f9e849578dc4546160c0816b745d227fe2ca68b8dd6795b24557b9ee73d29d8e9716ea935)
(br 171
(pk 8 30 0x2dfea2732b7501da57620bb262ea5c02a56d91d8e73b291c72f9069de27f120861a0b9ba9755ec85364c48aa499a7c8b3682e0f9d53ca75a8baadc1a45e052c80fa3af168042d7a3f865cd365dda563851acf205de71beca2769b6c17ea79911f9028fe998b41a0964ce77b1309e1f77b34178d6790690d940bf9e0c1d8a91dd4a49b3314a6b118e8fb130aadc7292239d5f20d2488b06ca135b7762e4594f1ac02a6bb1f494428b48baa069b984867c91c6e6c8dcc57a83020b805481a4755aec058b94e77934b30e30b6814b6dc546ab068e44e4cd249fbb1ce863f9fe7bd1176f4ea15f213ffd4a33c24dc267a7e670677a2d8f8b)
(pk 8 23 0x267820bd2230893966673f9d0eb94f89c8cc593346eb4d3b5fda917fc6b540dd1d7a1c8dca5932bca0c43057f91c0bbdafb63ccc2f57fc906eb224ceb745cea04634cf4ee2c2b5c3e4703ea76387f6cbffbc7731582ab41ccc6f8a434d9af1643fbecfc1b20d3c9a938ba0c5c19fa458e92971860c8df66798980e14a4917b9abbcab7a1b438df29d4e787898057a9e35a940d2489e1351b64c2efc594f540883c210e369d836ca7d3d1373cff6d1649aa2c445aa7d1b94a5ffd3e6783569d5ba746b0d829670e7945ce4117aa1c0b2ab705317aa1b6fe6541b6cb235935bb)))
(br 91
(br 134
(pk 9 40 0x337fcff3767a375238ba52b4a1fd8b7e27d582ec9a960b548a629845fe546a4bf4764d8220cee0d1bb740b388cec6fd660d509b0486117f564dbcea0d2d1dc699acef06218159b26d960914cf4e939d48675771687c46db598fc0236e573530337b38c593558bbce66d35f620fa867ea8fcc6719d19c88ef6652313b34cf27e2c358cf9474f95ce769557b1b8059d8bcdffec99d704c5e17837cab17986dff430b07f98369b3bc9958634db37846a55665376ab1486a6874ed1393e0d7b1699e097db16d99f0d6559c3cf2feec011391bbae6a04d8a0921a92d6edb21d64c67777f5d39068e29c11acdb2d175cebdbedfe5900073ba86e76299ee7e104906f2c11744b0eb657b7d8b576a639c395db6d8a67a7c3a037e5532a783e4537a323eb6caa9f770babbbdb9fd4c596beda5294120d8984300aacab6f609160d483ed51745ae77daed7b0f0836e94dce0f23e0f59ae41aba2f574c0c8c4b775a5db1d60d23aa33d5a9a89984c5fd1fa7435ccc66e4d3c83551c92ff3e8d02f176ede795f62cb9f0e317cf44dce0f23378b2bfc7)
(br 162
(pk 8 24 0x8ed51f73dbf94a37ced2382d5661ca9721a9a35805f7e41fb55d8df5665431186d7e514999acf4156af29b861532aaef35a3063fb821afbd560bc4b73a44f201473bd14721b3d294fc6f15ecb336694d7e4f46ebb73aaed47e4d53c87fb39f8e37968a476252adc5af6ab7ca960f8dc3d8b41a6eaae5c17233fdedec4cc8df6ce395c8b5b64f5de2c19dbc1786c6b76209739f5cf5791d7e46e973d83d5)
(pk 9 38 0x871dfa8e576c72308c345d6504a0efc173275e8d6293522a34ec5e5fa1bb123b05cf16a1c21dfa32b562915d8b9ec17a378fe5517d6ee707c7e02975229a133290c9aba773d3344cf2026f7dbb14bb1c8e1656eec5b6875782d2ec72c86beada1194bf77b08e66328120c07a98f661ecadfed9c02a621dd5b634877da5dd8abd8e23ff2c852eca0c8ccf0448609bd809ea0b63b9e0d6db280a1ce7cc670ceeee71fecfe6d29e71a4399883ea3605e9a531c877ea9e2d1f7e7d8aecea297eef62ac0bed1c872c9bd7efe402c343282d8a52b74864757b05f66e3595ede64d3573d6a22f0fee777405482eda36f4ea133ec3e3f55b1cee338d7d43268c12ab378082e2ebb16294a830fedb60a1d4abc6b3bb1cb2f91e91486caca5dd89bd7b73c8e5227175a62d06a1dce47de0face6d22bd73c7a045a0d1657b23c58cfd5)))
(pk 7 19 0x24ffa789e1c5a07b34d7de6ea7e66296c4c9a77124bbbf22e2c09fb5f1687fb308937fa65f9c89e278f98b0da0c35cccf262fec74491ac9987d6e1d1fbef7d0177e3599c8d33374c5d6e7d39f3a4454a7a1bea63964ea91f3)))
(br 161
(pk 0 0 0x0)
(br 95
(pk 9 30 0x24b9aeca6677f59fc6d1b2188e36fc8d2d774e238260d99c753a5d802e643bf81c36f5312b7ee8e711c9c06fc2a7374e9dc21b53c92bb144d679e2fc6b3134f9165133b9e3f379231bfe17c1b943a2765135863961ae7c3fb95246b2197e2ae9d3a97f01138b4ce24b2a37dbcdcf77428860a37eea5fbcc0a2e359ced102bcd19e75b9e64e6f17d244701309d3d3ea01c6b02afc6b3037f5dd2dba2311447e22ff3a93960c2791c04be6fd6511369cc491459444361834ef785d853d009ac28b9d3a1d228450a8e0c8f4f7d9cc5aadc3c537fa341bff850dbecff79b0c3f9f6588ce647374560a394d6750d605f77e11b29afbc61ceccc1bde9ba044e13e511eb3b09cc6b06b6e89c4b610da3486673ff3f9cc47815f7da300518076596dfc8e6f0a9cc86099b33a59)
(br 146
(pk 6 17 0x4f2d45f86afb04171581329c0987e7e474a5933d0a98607df227028c53bb4d88e77a03f63dbb004f946589b183)
(br 183
(pk 4 9 0x38cf4e67c8defc899391b9e0f)
(br 191
(pk 9 33 0x1c8533c6b4895a039cfb2f374e156297c6594af9ac8a9ccf9175934edf9ce8a0dd1b4eb343acfe4587c7e7aab76a8de0d3e3597dde52731cb645a1b7541f1cc9985cad7e3742f36b8e5ce36dd9162661417916b95dacc72c2e73ac19b5c6cee88a0a11158e57e9122d3c1d7f0ba2875b2e7e9d190c355ba68c18c4a5933e5d53e0bd8a45e50210f080efe3fc01c28bba71b87596176fe6c48ebb83175b25f0ab9d8a7322805d7f22c720787c5b5603c0fabca2eb265fc071f90d87f0ab140f05cca0bff86c721d23b440470f3804d1ecb2c5a65a2ee9dd78ce77fb077f22c7f84456e9dc66c8536886b0887ab77382f15ccc0f3f23103d3cea5a9f1cafc3f813f13c02ca8c04dda4e0ae66bf8d037ce76849bfca659997f0641f4e7388b1b0f8915f8c53e1beadfc6b4cd968d1d0a976be3bbce5a73898ca534f959334ee11ad7676917cf)
(pk 8 24 0xc5659c617d18087f07ced4e854a4f91b996677e5c9225ac12f8e4a69999e8db524626563739f382fe1654e9ced4c465191ee88e7d4e29f9e14f6af5062791938f90a5a82c6d5b2358ae265add8dd46154edf8e7b599823248baab6ea276ae9d7c24c4c6b0d96b8ad34e9167a5f8aa3405e6e9f296a99be40247823e4738ac5fbfb51a28b16b8042e1f2487f2d6ec07c0a399b5601271244947cb061e959570717122e9daaca6c4ed4e93f9c9bdd5582968ede7f5))))))))))))
(br 108
(br 127
(br 121
(br 160
(br 91
(pk 8 28 0x149b791037aaec8fe2b2da9d7648fb0323e1a8344e21e381596aad3afc8bb52dbb289625768dd29915b0e788ad3a187b13beef616ddb5a3aec713914da9105d6d098e5f0878f561e24c431f5afb825b6ead47ded4314b1aecac269f5d90b9e0c606b4e1ef4a5d90d944abd83ed97dac44a28f93f9b63c109dab65f52c506af6312dac26f71b55adbb4abb669da275792c4a21095b60c258954d215db4a718fca55878d8e3d447bc564fa0ba3c9947cb76a75589099bb26cd68a6f675652f8dc4fce5787e11e9564f46e6bb2bb5db74f87b7d9075a97f20389355f56df643dcac175eec83bd82f078b5cb8ea6172e2933e895c363a0d5ab6eb90b4d7b4fa3)
(pk 8 26 0x1f8f34887b07d1f6a95f8da75a9db08a6f6ea6de224caf71f2131474a6452512ac93f9f51c47d5ee59ab61f829647b70ef9e98a58e42ea450eae584e4830af1f291cdc90894719fc458f367988d5c3574353584841d475a296123eb83f7765bcc8abd8954d2dad7bc2161e25ded322cf820f0a1b2ad987aebda6d9b7669b290357813214cca536bb5c8795a22c07c4d1fb6413597575b8348f3ead661998856c0d44a3e2da2b4d518f31595a635daa1d66894723155f09d799779c5089c4ddce580d4507b4e3c3eae78639ad38dd8d13d1391beef62ba98a5c55ef77795d064699f3e7))
(br 158
(pk 8 23 0xab3eabd173a91e769dc55852dec972daaf087b3d5ea920f6e752bf64347a0165c194dc96dfdc055b65875d90ae4a9328132fb91509d484869dd902e5174a740f562dc62664b105ec5228a6041bf63aeb5218fb9428fbd4cad8e38dbe53bf1842ead12d39ba0c9cd97306b90d3a47fed9fc1ae3d93649cea1a9b3a505e44843058dd3a2e8359ae37dec89e22ef29d065746962f7bd843bda6d1e8b80abcaef763b6e73650f)
(br 162
(pk 8 25 0xee3e425f10db60cd97a14eb8a24460702fb488908e8830b221ee8614051caff302dd98e0bdcef3213dd1c837d39d68a6adcb6ad127061dd34d8f59484e40bf0756176e2bc2a7bbc1da39f8af2310f2956be31eacbecae74cde885959367f0eb1c8cbfa428fa4eafb9c9309a53b8d332216d7d07b777a6c9ea41be861edc964d1955a2e5785dce27e958443eee36dc5d0681ae3fb317a33ed7ef62f84d8f)
(br 166
(br 180
(pk 6 19 0x2ae229f6fee6a4f1d82f609bba90c279b009aacd284f4ee5b750a2ae7d518f3073fa6cbfd38865f60aef898301cab0262582f21c6457449eed252420222d7d189348e35)
(br 192
(pk 7 18 0x5f139f9608dd6d1d9dc3f24af71851dcc2bfc7f53144e893091c4a14ab7ba118a1702e8677757a754f82adf65b8d171bbdca4ee3b3abaef71f94869cd188a2467d1a740d6d11e105fc84f58071edd5748e525b05c153a13a156bad02c4a12b1d1c53da9cc8477ea31c4f1e76c1115ec07)
(pk 9 40 0x126e06b7ced6135aa3e0884d7258e3f694b60d05ebd56c981fd568e76371201c4a75fcb6ad63f3ba75ec2392c6e13557ee730ed1e8fab7a98bcf74739e288ead5398a84050b7ce3f94ebf2c5e274347b92774f9cfd596ab27b1485e8afcb62aecaf535c51eab56bc9abb2daf6c731c2e05e775436aba08996f5b7c11cf855abb2946582737ba2217f304255b5f2ac9927800e253ab62c4ba75d81a171b8c27cea480e0b85fce78d4ebc91fbdc84af7be59cc5b1d95f76c562f55b0443cb217a5aafabf856a1d79eb1c0bd59c71785dd79b6767c6b8132b57db73985e219c51cb6b9628dcafe62bd5d97cdd213998fd5563d62f79a3e97f12b4c5b9baab1ba2e0d399085c9e81db72be7c4f82c89026c53bb4a1b1cfac28bb6e0d39e5891e7e4f5c29471ec73a388f5e21a93987b1cea5e987264ff5db7e30d88934765d796d1eeb95e6e10f4b2f7f2bc3f82ffa505e4212f182e21ea53aad825daf8b69e56f3e13c0739b6eb13156a7033ae5ca924e45a476ee3b8ecfabd9278227f1785e24f26f73a86e5baf624f4b1c7352e755902f5d7c29e360d78a50a3)))
(br 195
(pk 0 0 0x0)
(br 161
(pk 7 28 0x55b2efaa9bcec107ce7769b55ba7c4b2d4fdee44a35dea4d8a1956e70b8b7c92d519ce460f94bdd3d8429f7211ec4cd482c437c9331fd36539dcb1279190a6a42b09dd83ce57559d893fb0faa78c1a21e902c3f521ed323f22d76115c7fc679f536a0706bef4caf2e8a41656adabdaa0d7dba8ee52848b2c49d3a5f)
(pk 9 27 0xa4d2a138faeeeb516dcda67d31c2df5ed5824f938ec08dc1dbb90e53aafbec38d4ad8fc9f8f5aaa2eb869331ed712a4e61cf4b1ecad39f73a79d703fd595f614e73acf909cf498eeab529d5b8fcb6930efeb9481128fda6b51d90cefee2173a92fa3e3722853a82ecb29d321f7b8d215dc1102c882285420502a6aecb7a51942b122bc28a2219f18914e29f8b7de6281762d5aec53e59968c22ad938ab0b221ff792ff3ef7b514de68647d5c0bca63b51e99b20102ee2b68fb485108158bd6cdf7243d85be7bb02a30163e7712c87ee3a85169c2adf02ad89637da4ee53a187b72517a6888a9cf88a9f2df78069d0bbddca64a122b625b4ba9cf9a14023db92bb02a3f315ec50aab1f40a9f40e0bad5ab140bee8f8174a19ce5aee481494048d17cbeb8053b5f1da50955d2d76993eda00cfa31390cbf1e2e49dcc3f2ac9ecb29cf96dd773f1bd)))))))
(br 116
(br 160
(br 210
(pk 9 25 0x2d84a9f6dd7b974e8768d3c446d15d28ae5b134a25e064bf78ee2bdd7f838f95e8e6dc251af83c23d57b8c8d872cfb38a382ec38a25d1532577516e76a3e96b4e9837b616dc5ad3252a232e41abb2d8adbae51f0f2151e571f58b85d5b7471731196b2356fe529b58acb6dd1f5ca235b88f4be3ba9e91af68d390365a22521712897af2362a6c4609bab2891e7712b6af716b36e1285f30f9a5615ce50b64bd6f065f14f5719e8b69d3dc502e53f1f51f56b31af688b34da974db6dde3f3159536f2891110ea75a54d8522470d5dde792958a99c2cd02edc0bb66db68af7b274aeef3d1fe5b51e05976967cd2ca72d34c5277dd0641bb9072e04c2fe7b8132f835f641a33d4bbaaac79f0c8ef7ce650a6e51ee4e38f79c68878dc8e41b2fb98bf6972e41325ef636a30bcc2ca6511f9865dc63bf52dfbdb2d794a61689e98e83c502826464488e0a889da3fdbb3488ed8e1856db6e571d0c6f325179269dd1f2652615b4db3cbbcdb364b)
(pk 9 25 0x148d7ec09aac8966837afc32e80ecb2fae4d1628b90571688b746a77225e877c62fc39cc1af06f705e7343becdb83b0071db35c3c7016b79f20d12326da873cbec1792c63b441762f6b2ef799da0d3c8fd48dd149bb1df6f73ca115c2d86a142bb120bb1f09973e0deb8b50bcb86d88bbd84179622e9a2e762b6c9f40dbc0eabded185d3cc76797180fa2dc9b79d9ac2235c8fca702a162eb22dcc197f63f518e15c68f3d11ee42b85f6ae27d9d8eeb10171d0e7304c4652f50163e7d9336e5d10073be70138306a5c04d8abe3b82f308b5db7798134197c17b14ed1aa6eaf290616bcc03b3f9eb2afc92ebe25835f08fe32f04be4ac86bd59aba41b28778e39a5f045f6ae873af8d600e2fa4d3041308039de11099de228530aba3da204d8f71bed3a2577bcdb44bc7e680a8b36609ceb9688ba8d4cfebe9b7995c742e91eb9c146db0f))
(br 158
(pk 8 23 0x4b906dd4b8134946a0d382f4b5e5469a2fb0133baacd105efbaf0050c7706a14f7b936d1595ce500b8183ea5e6793dc3f1c7b814b8f9af2e98e03e056a86cb8a14d3f7d8dd2e8d4ee026d096978d32e285225e854443a9d4db819ba8d12c773d79779ee1f40e77edc1ef34ba12c40df6a770af5953a6eec886ca8f14b2c5b20ff184b730af9572e01d15937bdcca4b1759a2bbd18b95b2f214bb9e4f60cfb6ca4d1ef032c7a9c55e77724162dcdd4e8d7612c45d2b835f6f771a0dd40a1f7b)
(br 162
(pk 8 30 0xc633452c4d3d6edb32ef70d84c7e2547c53578f34b3a444866cb91449e07cbec13798dd77914c4d0b6ae4b2d5a527c0ef33eb6c8325d0dd73791d6b060bdf679a947c836d34a1095e479f7658d161475e05fb2c71c35b1d18bd1b1c08e1c44da608bf06f7218f63bd3484d2a2f36db6aacf728f46336c447645f68c3c355bdac10ea22db3d3b5db4aff3258763696d253c2b97c1a52b92dc1b2de620dbc9341f75de5f6022fe3b6483f7308ece911223ed0b68b1eab9b0a0a7a6bdf66243db2d1171b6484da46f7293d0a614aec677e6bcd377b)
(br 166
(br 210
(pk 9 24 0x16fe136573815b5eb52cf7e24c5eaab0fee196fa99122382e04ea3685494e876b7d1e0fbdd94da4601c9e177836cce2b099367f05c16eaab4923a75df1126cda44b1413124496d1b533e63b0abb84eac3c30dbf0f0b18ae3b2965bccfa612b8575c262b91c6bb8689265b7de55924c6ef1dcd9d47603c6013e1895371e05292a3b602d547dc8920ee16562a6489791852eaef33ca3eca04e75dc7a976feca0ff29dd2e0fa355903612380b899f15c9977291aeef31912888b729a7ef6028af1eebd3470d5c15956cda36cd8962bf102b1b6c88b89116d1575c4cf93a046d2233edb15c291225a31c34ff788f4feae25d5d8aca8c92691cbf9c3448fdb65336e104d3ea072295d514e8b731b6ca6cae225cc825a3d0395e64171b417b930f0ce1dece1f12253636cff6b8e2148947c05c7e61bf86caeba6c8979af)
(pk 9 28 0xb932876beb6ef63a5fc2135f97356ff6a1fd8bd56c52fe130a24e25ae16d1843a04d97ce00387f2fb17926b151a8b671c38eee16ebef66d96de957b70da09a35558f66097c09b15b72794cdf31c77c671984bee337926abaac3da5fcda7bd4ab6585e610a68a92b902f8f893c48a609b1480f1e62f38b6c2dbb289ddb449f330ed9ccc2e7ea30e2a244f47b28b17bc086f88a158a2593ce7c2387cef6b15a964512c8977ce98bc2f014c8a5849e1bab14b64f608a582fe261737915ad95aa40c7e8b5828ec17f4444ada578aba17809e99f2e4328b68a524294ee3776a89449ef0dd5ce26d24bcef616c2ea5932571249663013b3ccdadb8897b448caefb98f315b7842d98ddfe68f0fd5cc702a3ebc4b845bf0ce2ca5f128eca72db55ed5ca5d826f0ebc9957b369e9c3c5eaf3bf8cd8af0b8132f9bc69687e01d3c76d24455e17a5c77424442987ae374d2f728e38f40e7c9b36a7c3a2dfaa3))
(br 82
(pk 0 0 0x0)
(br 174
(pk 9 28 0xd24f770e9e549bd8c6f3f40f1ab04c99bc1796cee8fbd6cbed0ef75cba9cc1fbbad4fa255cb09afe81dee8431b790d6fdec8f829bd84b68f174a58e7375971c33baf6c6cfe4340eeab92493d8bce718688656e6f46895fe476ea5714894ae148cb2f1cdb3e4de65bd60bad6b1b486cb8f83e622143febe69716a976535fc7ec26faf753d4275733cddfd713ef6171cecb3b8c57a05f5e588f79c0fb2d6f9f23b5c9e835dd0f4b647e32cec15545e9e1df49abadd1e95d0990d6d401ced05e7a55921a2e0d639daaf09b962bc0ed910f9cde791fda82185f2dcec9f19ceaf3bf518cdd77c38e63ff73594f8b7de250e8aea3e3f31b6ef33c9bd82ea84d22b909e5ddb67a2dcf93dd464db2c5e491e632a58e140b83d71b46366a7ae6f6c480d528b8b79673544f57b5f32b9c3ee11d8a6d4b5ef27a076de91a72c55d378fe7d2e730ae9fd415763c35ee29c6defbd807f1f4b29bd96f706ba949e42a4c3d0bcad6ea9fc9f0a27f3b13d976f885241d1de68f57d2e2482f46b079c24f5c4a80eea2e8355b912db5cb2bb81)
(pk 8 19 0x5ebe3e3bdcbbc17956e746a0bdf602ad6f38d4443bb05d55f5615fe2d7ce2df88e596fd34e7fb32ce7cba42996ab7bb2cf873abc0e6295dcd43d82f5aa1cf21fee51205879e765cb03ed2f8d0e6cedd3e1edf605e05ee76292d5094ef647e5949acbbe388bc3be302b8cd2efc30ec7f1a79ebc4a2feb932d2a6479b5db732e3eef75c059a79b562f1daed28516fe5a994ee4b14935abed96ac7983fcfd4499e6ef14cfc5bc5e6689a71d922572255257bd8cbe32d997d736ea6c5e29ded2f3e1faf6e2c5e8f5ca7c76c50c77b53f743)))))))
(br 161
(br 113
(pk 9 29 0x14d2da5d1f2289475f6c9b2c72db90a64778d06ae7abcae2650c573f46ba83417474d73031be69e6bddf6af537119643079d5e8954c4bda7ad3b4ff2144da491da900e3d913e56c7e1ff52b7c9a2552f7169cb6f52f9a2bfaa67ec07894b1139ee08e77a57c19f2cb4b9dd1595697d0dd51ba4697da5da5753dc156a228d07c52b2f650850763b91b56ad526cab51a4e5aefef5960ec3835f61489dd42bef9e5f692c47b0aedd8831d07f5a63520ee9077341dfb07abf8c0b8af5f90b066d73b51f4bb647e0bcf929d933349542645b9e5f3628c1d15fd2ee48147b1ae128da3548b683e37baecbbcd11aad4194ea4ae0d5d85e73ac41e14d695cd8b9d768d5f16d5a5771aeebc0a8df4e20d5968d1c99a157e4f91fb8c3f348b6f5c6539f5f72256fa6444ae837de41a499fc95ee8d0fd0a99b05b29e7bdcc67c908a7a850e9b5d76cb20f350e5790c36bbd20760c3ce7f1984d128d9d)
(pk 9 30 0x296dc605af14d4e4f857a9912ec95f930f607e7f695a6f7086f5d4b173bda2edd9f4ee2d9169efb6138c6f71e9627462c506a538d06af69522c277139f4867a47cf15f56d2432be0da5225851a7d3b93ca59d11f784abe4458548f50796428715a9e0a4e89f469e44b4a8897c14fb5deec922da5465c5b29b4da55aa75932797ca58d07b13d6f8c4f879903c25f485295c6d9239936be1232e241e4527ebfbc16f8a0712dc3298e6a21ed3e0b9b72cc2055b294dae1d30a7f4aead3234238ada0756ed57191276b0874a624e9ae19b47205d30cb4f36b9e432516169ccc88995b535aacb9f2ba2b9151a1264332d28ac852356c8cdaed3488ae89a41bbce24cb894b5ab66d53427adab914e3a6135aafa36ab4ae2d3a0e6499ad230a212ba2b89a9177b031324fef585c646d54b9082da60ef538f79f89e8d29a45c32656c3a05d31ce6b184cad9160f233e8748946a45a6d2bbd855d0e423fb907e4f631288d06ae0f059b))
(br 166
(br 122
(pk 8 33 0x6533518edc4b4a8f9237227a7c8a5370d5c4f3f27dba3bc352776b84e1fd32c5449725b69a647f6a5cd6a235bb2d5109a7956b4dc605651f46a97f5c9091ca69d3da048a1d93c8bce4fb749fb527d288a64e4ca243b92e6c78762f29e3a655444b1e53f098579f3756a277394d1156912cd81cc527914cb3b426b4c4b5459a2561322c8876ab43c7c7944a220a29fef3be070afce4f3622536e1bdacd445853a26ee5863cc23bd44745af6ef3)
(br 109
(pk 5 20 0x1c4da21a28aba429736271ad6e244f3e44b35e68d5760f739baad61)
(br 106
(pk 6 19 0x4f0fc361b88734af497b5252e3f36a3394e70d4625195baf99a435790d585f313d8b3e1158a7371927a93dc44aaf8f9e61e055727e3daab9)
(br 71
(pk 5 19 0x8b4d6d4e8b61a8ffcca6edb4a5724d1f0a4072942586d69cc0bc4cdc21bea9867c4ab9)
(br 175
(pk 7 21 0x39c878e937394aae55a95bed509fd5d5aa65596e223694ded2bf87b4797daa029273a785156492f926ca3f7179b0ab9b63e29cfb8c80e52b9ca72fb6dd89cdc4535af26dd12bb0b692c39a10c0b8ee421f99e4a72fa7c5ba3)
(br 99
(pk 8 25 0x70dc4da4f6130e94e1359a6967db615e878486c784ebcafb9069d5abb0d88abbcd18e1f292bd1d7e674af6fe47ab2650852644a1b56bd15cb6cd4f15e494892f18f4931d12637e79727aa71da12a28b770ded5ca22e78749f3ea6264047647292114b0a1d2259adb7702ebe13e3b02e089c94dd5a924b9f693c0a1340b72d530f0cdd1edae6a995c8fed911d33b9b5c4bf9429515e4e24fed293f32cd6da3)
(br 115
(pk 8 29 0x118f48dc309b5a5a7ab5b6133b4469e79f032b69a569fb4cc7452747f844579af9213275b79179169cb7320ba4c992997c16e1ea8514f4a152fcc8ad56d15a4f6942bcf6c5b1dd03b4c3a3b4f7b48ac26d5613684d9f0dd126d97ca6a8b099123f27f264a66d7613045c63f27f45e7499d5028ebcc8ae1c7c7b854b88d1740fa4c0cf2e48fc4987b75d0c3b85471dd954268b92643c5fc5324ed405adadc5b9f225a52b4931d36b822e3573cc8ae355a643ac26dde4439f6506a5f2249c6527f0adb81af9a640a792382e6d49919876cf31d29c8971cd)
(pk 9 35 0x488761d531765b010ec6bb4baeb524b4a3f914babb34af3d694275a73de7656383c5f02613ab2d5a4e1ad99496f77b404574b4e269ee4a9223925113f2b71b9a5ab971c4d70df292204c10f247aed2a1f3124f77b5b46eb50dd0adf1fa5d184707d5a2249d509236c44467e5bf314f4c88f137cc8ae35d2614009eab8137b4ed432443573c88e556e1d309a22933e015624a91211fa2299b90db89d72ae1d02b5124df1b7575b026cb66a7d3c6dd5e4927b86f6a9a74b906c29726e135c324db6ae6d3cd14889247448abda97dc48cee798f91214d524ca9a1b4c26a2257f0c998aca03876afe1ff032c4ab42e245ffcd007658520fe1fb452c4b90b2c7ef6d585e3748ef7139bc851f27ae79c3daec8c28ebedde44fdb2d38848d2e3f3c9da27021d57b8912926dd7ca724d3f5a055a731796384d2e45fddaead09475cf5ca7c7e6ee1))))))))
(pk 8 29 0x85168705469cc75dcec70a425b658a72495fceab23b1d9645117ac706d595ba7f29a4b1e47e4246fa06a48f5cff739fd70be673b9e5b4535947f54f36d8962ba27f5b27a3fc4460aaeb9478272f9b55b9f5eee2ea0d48a75dcf12d5ee41a888f27d2295cfde68b9b10ae66433429247e7706a91223b68d10c793e6c46ae1450392825f72280851639f5a54886daad65324cab7632bcf99484a89088ab6232581fe7690cbcf72f58e8b5791281c9ef3ef4e9d4cd42a631b6dac89d94e62510f79e50e4922edc06aac28964327b4b2347d1e3188a9e020df77787863ca3abc892eeb90ae377916cb2289db2a561)))))
(br 115
(br 146
(br 158
(pk 7 21 0xd76cbd478a5b1238177e66ff80b7e4e7153807920141a11487b75cec4185028116ee4962476513bb9fe837938b2bfcaf8e03efa5241a116ada2e0598ef45b66e53fdd7792c7a852dd78c4221835fb044b71445d4d6337648e834c8dde6e34645d2c582437b)
(br 202
(pk 3 2 0x45da44337)
(br 166
(pk 7 21 0x17ab1db6d29d5f82f2c42ef71397d9436e52bb4a3c86449e53a6e203912873bf57b94b49f46e1fd8a0980664690265897c2f363aeaa3f21fc1f4da3cde272fb6da7b13b5f890e75de8bea43d22f6f7b9ef8a38cce4c05cb76d02f824cc070dd7eeb9499424faff1c2dd8e9902214f8aba020d39123f32e6a6d3d180bcf81705ac89ad)
(br 172
(br 155
(pk 7 23 0x31601cdb4e6c44b368fcdbd975aeec4528d32c72ae3d7e77acd3d3a143d9e5c6cb0aa36b669a37d0dd891ad4dd3cb1699154d9469e5355c0be3b4a767cb336486158244a2e015571b2c8e0393a2327cfb2c80e4be24d911e21aefe55659b2c2e3f91bee24b27c6fb9c4bad2cc9f8a6dbab1523a52ad8b3a19)
(pk 9 29 0x3f59b4a5f608164e46ab52ff0da292dbda79558ec50a763f1ea31f8f243717b3707d669963b93c79ce707f526e8d77bb04be1ec76460bff98ffbda64116395dc979f62752a87e5ac51bb1c2e752fd03ca39de7d63db6316230cb8d33c51f22522c1ff14e9b9255569bbcc7e4375187d8e29ea1fc290591fbfafc9e2da30ae30afa6391fb8646f179ff80f957fc4f46a7388679cea7c82d7ee494e35c6e0cb8d82554507747967c372183e3f6941705ebf3e53646c1bd9c41960b4ae482f750fe6e2e0df2ba94ec115d05a2e8f23d6dc94e9549e234c8329dc51f87f2d05ae8de6e311865bf989509b161bdec160bc3702adb2a038b5d0c6c44f2d75ec17cdb1cec81d1e8b8b582c5712189f972c3638acb45c7652c13b8d773af64fa4f332df8138ce32cffcdcb3ab4c9331e5ee6c2371f38ecdec1559553c5382d49c653961493dc66e3f1f90bf966d89d385e1b85c3f087c5d893d487b232678ce237e49564f0b8fb6f829339a489673e0a55089c648a9e3c4785763e662acc6fb8b87fedbd927d1eea37cc98523d487f329d6d8117bd93626d85753ebfda51fa587))
(pk 9 36 0x37c75dddeeff7f9b5961bccbcd196289cf74d41714f7adf776247e41f0c48d69a8a5df6427a6a1d4c8d6c51fb160a27c114c3a10146b7726ac137c6a293bc89f4ca87bf1da31dd826f43aff9c163baacb67d2182c4ee4e381bfbb16f365a6a9b46a3b5a83e7d05d7ec9dec11850dc320f8d6d31f95fcb6c58466e874eb1d6a7cb15038d732cb0fea5bfafc4e4f05af6ff0dc858e4f4eb921fd1ab7f05b26bf13b2d3523997046be93fc3fca7911e9293342cc10faf6c743afc3ff532bae35b65aa9d05a1f8c461d2ab7f738fc9bd9306b6094ee771a9a8c87cb6db922d774e1711bb87f07c4e574e82cc99bb1c75dcd4df6394b28ed0ec982db7ee63b9ab8d6f94b2b7f64db60bbf020a764523bb741ac0fb8dd2d16e9f13a115143323b692d80add3f23b80d344d53ceb94e3b29c96f4623570a51a1f8cd37b0587fd28ee424f37b2887650e8c8de875ec9c1ba3c1264135586ca34d47e81f14234d41913a1f9c0f814e82ce2ca872b91c16c5fbb8ccbd43fbaf170094a6593374ee6f762cac75f)))))
(br 121
(br 162
(pk 8 31 0x99957b8c9f27d291f47f07c176c81347f190c81b05975e5b29dc95580bdcca7147a914c3b03ee21b2c760f8539f48bf7b14c9e556572405975e47b494c325a48e38a6c765057bb8f9e2f6471d97dc6cbaf2bf058ee780bde0c8327ff84f033071a94b2a69cbef729c05181c829540b56bea1a3e4602e487b2d47bfde85a08896e5f11f84d0ca0c5b57decc1467ba6647fe2db04ab02ca2eabd4a010f6a2778e579194e4760b2f4a113c6cab4daa42dcb274edbda3e27a7728502627a6a739eff917570877baf31f49968c4331dec185a7913e8510a0a5c8adb4a9b267112bab74c8ddff6dc9ab2b3789a60a16a9bfcae9dc293)
(br 158
(pk 7 21 0x7702ec98ab13bb1fab92270b50abc7a0456f5e3f3365940b3329f880a3b7a84323c517d910cc84eb17bdec43063dbf2f7fe275490a0cea94584ca70b4fd4d71c7852e3d90f681cb146bdd1e65a6cd8162d2c582e7a2e2ea6481bdc76ff29d5e026e13aeeb502e2570a51e5729b1c168bbdd828343ebd7)
(br 160
(pk 8 23 0x192136728a7525f7f8849c9aaf6af238a7087e819d7831ba6de7174e7e6abd97c4eab0f54cdb549b42b614856289c960521eb9c98338fb89f534733794d9530f56ce3076d90a2ea1bae8d52f72990b2f9f508e1f79aa2089f417bfc871cc53d64d96eb94e02bb85b93032c1e713a139dd486222d9f9cfaa3d9b10ec9e680f94eb06bd8ddee8c993eab53e2731788cdd3e270ffc46d71ca3687cbe29ea56a249f9b1ea3522dedee71138dd8a42cb47c575324b298f7e208c1969d378e93)
(br 166
(pk 8 23 0xd23fba9d5e6176999b7b2289fe7d5fe6c53b1e06e499684197f94ec2bfe73e8e3e73275461dcdf57b04166d14b9c86c17bb0abf891cdc695279abb93a52bd56c171a2e477b89c858eebb72fcec7491af85f9d26e27212fe5122d2c9f4ecd2d8960b11a7bccbf372ff14239fe244cd98a42bf0211cdd5ec55688bc7e5c92b71bfce218fe4235d9656a786fb86ea8c52f75787f63ba89c85978bc47231178fc87f5790b2e7c990f642cb234a202930e214becb61d253ba92136d1488f882f4a47f6e0594aad095f3e6dc08142de9a1700b9f92e302a3d56e4a3fe6230fb3f4d14ba85d325fc6d2be7d1806759a62f4f87b69b178b8d569e5fb8901c088f9dc6afd7)
(br 172
(pk 9 27 0xed95ce29628ca15b58e44ab762f05e5323431f89d36e33158a436d6fe8ce973514e2f03e179c67e5f0dc9d8e69550fe539f1967c5123c4f375fa7ca774e5f11a4ffc0a21d6a3e190113fd765ee7f8c547c595360223455694cd962cf8ee9b2714ec1011fc4645e76389b73b682c7627650674a074273b2cf960b15c4a77bb92144170f65b0110a310e51bb65c7e647b65c6cb4f9b2192f8d10b0337ee4b4c8671cd9c66ee523f4a16b04a75a97c8732755727e9a47be936931bd594d629a4ebc46ada76905e7727afd1e73e5b44d2430b34f6262baa12346d4f13e663970c6e5f3e98190d1f461fca90b8508615c94c8474d4e94d8ed290c89c90885a6e0b275f446ae2790f4cf86d0a9d22536a686fd68d19f274e4e74f10f89c7143d8d215328c170c8a46dd3c7d7093e7139f20b5fb26c10b60ca757e2d85baa90aeaaec93eda6cf18b68455ec9096c3e278e285b51843c42e0dd53d5ee5f10cecae0b89c6ed26cf191f9922119fa13eb4dc6431113f3690bb5de644a7c3da649e1fc6b8d4919ff9b0842ea77b)
(pk 7 19 0x6e24f29a714d58b80b9abdd3c489f9fe7bcc9331f51569233ef3f71fa7c4eb7d9417798ddea57f5f8569425f0fe41f425f045963b1ba2eb63aeabafc6718996549d793575e221330af31cfa63dfe7d2f96c93af7b5c78e0aea7c90d964d57e296ca6bfa6cbef31fe956e34e2f762bf1178a5b9abfc7e7c80b289d0993e37ba9))))))
(br 116
(br 160
(br 162
(pk 6 14 0x934071af958e7a0bcb4b893837b9c35f962f60a1222c2fa1eabd941a997dd0684977d0c985c6433c874ae3f59ff821ce9142bfc1303ec23f724a7174c1428cadc19db)
(pk 9 28 0x3cdfeef66a35aa0502a30110adad5e21b44d11f14c94d67847a9771859844da179258f271ff47d336a0ef8ce80a8c9d4b94b54a6ebb758fd41d2dce32deb271baab91e8320c29ed340a8d4788cd122896cd422dd6a570bc2949b1435c2dc605cba9a476394acb7d16299538930fa8d4de26e81591ae3ef5c161fc47d4794a20bd37c904b56ed536857f9267d41b156624e9a9d718b7c2602f5ccbe23afcea6bc86457033c4e7ebb6234791bea6a0d1f0a25fd4a0cbe49b87ae23716d628863c8d0bc0bd62adc0cd99854d3a5b0ee6dc670d83fe1d974a53f3a8b69343bae422d03e5d9f08ecc17926831b94c1fbd93646579d73ebaa97192c0a83db668f7143779883c279ebce9d5c67d3682e0bc7f6620c833beb8640a3a852d69614506668656cea2d20faf3e20ca7a8227d0582f64c6e4a3fe1ba799fa93ac1dec337aebd832f48e1fc191a82e8cd4bdb1772c3ea382f4bbfc7e5b6f736f2f1c4ea0cbe2e9b93e7babb1dfe4487c8fc53863cd366c574a24caac9693431263685b49b8c8d2e539f47643326df99b94d8f1261788432ff2b8fac525d082f79b6f88179fbae5))
(br 158
(pk 8 27 0xde53a94c8dc160f4071e50ec91deedb3e81355885dc29a1df93d8e75831eed2d7e797ac28d71471d94e82f7b8ed851a04d1a9b21ec55347b2bcd722e83e303cba16bddd71b94e0f63876164cb08dec70791c2a114d77bf10949c33b2195c3e31def87924e9dd7e0b46a573441f3e94b0fed40ec4d43fe04e35fac43b3b962db639c477c32bb8cd93f22b243ea6cb8db67d74fe63d5fd34c2af8307e5)
(br 162
(pk 9 26 0x334e1f12bb1c84ef712b97d07956641b2c7f336ac68b2fb95ee4d38be9935b63d7acb60a7f3eb6c1ab0849a7f831969fd191c5764d1272e4195ec3d891c5d07d97a43b03ec9a5a32c1faf726934e530bc2d1d8ba435659c3881b6fdc32ce8fcd5e19575366db51e6da5348da58786c7212795eb67b94b16c7ef371213485aa1a75987ed5214cbde226395f06e7212dcdf10a1d91d1771b1d0e2d3e918ba689ba65cb5a8e4df70200a9093461fc7ed29b8316cda02d53d1c5c7c316ed536ba5ad3236cdc19bebc7385873879a3d41d59367db32cdc34190d6a5f1fb1fdcab4fff1a259926f5aa1d1be2d2fb4a9a317a1693863f816762257386ef3f03b88a15993d06471f8b5a6038afb315d6d4d691bfbf88f8c8885cd52cd6c930d49d532bdc6d246830e8792bd7f0c175994c6fe103e66a9accbb7b0b6157b02bbe0c30abe0f86d90eefe41e588a3f9d4c9971f0fcca2470ed4b0fe2db32753c37de46d1fed852db6bd96c945a734c2a66500b2cb446cae727a747923d9017a304fd86bcc5e1fd06e77b53a70f2f11cebdd7e94219)
(br 166
(br 174
(pk 8 25 0x3cdc58bd3eaf5ec19484c3a6e1bedce35acc03a0395c1bb1cf21d4fc7f0da57798b84f37fa25d462fefe2bf21db8966dcdc8fa29e5668f1d9121d065846dc878a3e77a5df405cd45f7a0ec2f995eda3716e1de18da8cb6e498afef7b78cf83749a3c05e643ee2924dee425f1b71f140bd43e579f857e51713b8dc87b712dce05216dc3bc323cec375f91d8770ba91f9f13c09d582e253b0b1d19066cc9fcfe05dc57ce1a27ae0ffbded12d6659b691274f8aca999b)
(pk 8 24 0x893683707c2ec179812fcc6a2f985d7d2a64d2e08d2f0d83eae8dce1e567f4df3996ac532bcf42e3f8376d4bba75fa351ae1ff1439d14bf5e1d4da7c9358ba961cf8786534db14df3b5cebe11b5124f7fa7c3fedc1d70fb057b7f8eda4edaf2f8df157536b30dfc5e7e2017c5e8d5b501cb6a6a6dc4890fe65c10d47731f87a74e2f79896d57ba75b739cd3b7ebb9279edd79d71d18bfcf14af79acdb6c544849d78f7c3d77995f83dae05cc5eee6e62912c11876eee6f8c55f962f0b9e46fbddce3704c1e6fe5ab5ee30e8df756d85e6c368a6f5fb5d3a021f92aed78dc8f59bab6ded55cd91e893cc74f24c9bef4498931fd3416c71d9cfd76d98bd43cdb5d7af67fd229ada8fc11bfc4e1e5431d779a3d9fcc5f3a2db6d7a32c15f9401c3f9e4d3d8b52dc46f97d1ab2b9c2f))
(br 174
(br 155
(pk 7 25 0x63d78b4a75be85b2b571a5c7612c14803a1520b9bc77bf0847f5e0ba5cde3be01c5f943ee10a3ebcf4c482f82608dda536ba354badf2905cdf8bd3e10cfb6c1585ce0b8eecd0e0fecc890260884b769ea4fb051f028fbb776b9b7bf65b698bcaba793b4ae4f9f809b737c777bc649fd4b12c6d45224c5f9a36c6b9d3c6f5f)
(pk 9 31 0x3d64caed1175c5955ffe3f6966ff716b097cd9b515e8ba170cdae8716adfbd837af7245a025f61296512d264310cf98a49bd46c8669a65852f63557e91feda0c926cb62f3882a3570d5e05c10641730748fd0849b49b95c863fbd9a57c7ba197132af24cc49ba9017577349830e1ba9c866f7516eb33653d7be70afa4934818d7175b6f729b0e05e791fa112d5eeb7e10d82538a526ee9f2672d7b725a59890137acd0e760b5d26d943b2ccbd261bf7993f66ff2cef6ebc61f98a2d3b8b5ca5adf21b9d2eeab537b8c6fbd994c5e7610262d72c52e2ebaaf687d262d98ee6b9a4ef8bc2fd6f4af809a437435e168b7a57ba691edb24da4ae3f3678baa792e6f127ee7b8b6f6d2e71de69d8b8265304dd12d42654b206b7d962d02edd09cf0e5f0b42e14405c6ebe7d393e4dfbe39d4155de7d2868c8b7824f0259c35b5237658b74b92a681508ffaff309a7fc7ca6cc9bc764f8ee2e69eada1082b690ef673ba8ba431dad4ded2ca45a02e094eea88e9970a4875e6f7562864e221bdb9d1a822a695cdee33ed98842971e3b12c1102df8c4b083243792bb1cdea68ba527df7109b566995345d4b81314a58ebe1f))
(pk 9 26 0x2bc06417ec8ddc5203dab6d9a7dcb1dbfcd9ea0964e8d1020bf5cb6c5ab71bf222da5f9f78c3b08078d1823b1be59b42dbfca6577197b23b2f9c6ee3a8be2d647a25a57b1c7aee307f539bd196569638151a1fc194795f86ea38f0ffc4d865a507dff56064154ce3c5032be57a9ac5224174e8322f85e8d03ce1e6cbbd819ebabdb620392fa9d78c944eb87f9d2fe447fd9a0227bfcc9dec196ca6ca7dae47a2475c197157f385e46cf9fe7746afd3ecb5a9bc7e0bc5af37574ec1ca213440bf179120aeabfc5790fd4a74cb9f694ee65933cf8e47c0703fb70224b65299326e02a3fccef4b64e729abcb6792ba4d2e2d91fe1a7db73bff97f5674e22f0c9e605d2776087feaf70285b3f4687fa4eba508ab6937f9a7bc697864b52576a9d6ccb36dd01dc58bd3fdae59a9decea796dd1e8932ed815b67d66a7ca69d2bf49cea714c533f4eacd6ae3669e6358e00f3f53871a93a6d92c178b5c1f73afca629f5d909665d9a24cb46a49a53b26c70653eefd743))))))
(br 106
(br 166
(pk 8 24 0x23cdf62f0ca26ff3f6b9626d06b8a73bc9efcf6682f314be6297c1a8b777696c998bc48fcbb97ce4d67f17c6bc5e27e4d0ef30b91e52f717d278e27f899917d567340b8d7e789e27bd1fbcdcf70db5182325bafa658e31d7c6e49a2e8d52eeef734f398fcf46ca2bf21fd5627ec41da373e03cb8fda74b9249f78d245e1a313a070fcd605e3c4701cab0bc1f85f0986ba3908861d9085669abadb47928b09b3fa0762833ce1ae3e07da59bfe0fe58aac4ebda787a0642ee4b3f81377b55ee8c46b16d9082d84e7cd30559b4b2124db6bc59a78d680ee1874d5d4b4ca3c1fde4fadb4488cabcfc895f911cbfa5ed13e50765fe1879accf28f852fc867288fbfe2328b84cda050645ed0f89e48e80390887fe6d5f902e09f0ebcbf394452f9ac71af23cfee7b9d561e74ea5)
(br 161
(pk 8 27 0x870b1692e6c86fad82f4b896218ffc48a93169b15fb8de85b7a7906566971afa849b65e87c2d0fe5ebddc62db30f527186c503174b6168babf3c85a94075be7e02d5b62f3e4deec5485bc6166d12c9323aff2c174ed757a1ade92cc3f4b9be890e70791249b9eb6d4b61338cb9ce97259e7566c9387efe4d2da4ba1d7eaf2ea9adc112d17aea77693e9153e0d4e20f751aed4b62f4f9135e2746a7805d99fba9261703c4e2075ea503c1fc29ca225c479d1ac5e79cd38768a9f246ad01c3d82ecb3b9b2ab64c94426914fa774f06a3d448efa9659974d952a9c77a4d0e2d1fbab497c8769274d3a311157d591c2d538f4dc52b781e5d6919b5e2d754bb3f8fd3e8cc994a4e70c8cab6889f9c91b7c46ea3f6fe52ee1bd3e8c351e437de89d121dd1c69b29aa1)
(br 171
(pk 8 22 0x3bc77f4e27ece509a279f9df2d6369c875fe8fe9db044c0c268fd2d6ffd65de53a60548bfc28b549abab4c26a3eb61ac53ff511fef5121ad1f26a77ed92c374f94e4fa062d12c9fdb65a109f7bde42d5453488c0a2947a485c67c4b1c874af10bd71450c8a882dd44fc302d28a5ca709adb0325a57974bef213cd1375c362f2c46b34c1713f8bba33f90feab26a5f21f5c2df79c37923ffe359154a0d63bcfd7aac4ee76fe5f26aca0bc7)
(br 181
(pk 8 32 0x13f355f90fe3f07c17b17915cf1d86fe2a7d6a5f139f2f4277f24323b4b1e83243eb88f7afa656f39d9487d447bd65c73ad345d0dceaf2a518bd5ed9424f2f81bf165378d6847f6665bf27d45ac42ca7d0d4477397dff8e55d34caaf528785fab1954e6c5ceff312e4b88dfe7996844e66f587086472c55e2773a7c9af3dd52609353cf04efe4de59cf8fd09f5b61fb8f51c342271fb4b5a9f477fe3fea2d65195a9f71caf64c3c439439fd3bae3745db2849fca0f75464d60d177428c89cba75c6ed17c3a3)
(pk 9 27 0x4472a5cde193433aa10a3f9cb53462853b02c64ab0f3ae62f0305e3955b6c321be57a32d5b157cc5317aeee75cde8c97d0e0ccd38141f8e1bbae523f911028fd1e862e97c43ca1117aa5de9a768bc9347b4d6dd5ffa4ab4d40b6590baef6ac8e3b079c32eb89dd9fc0a3f8865cdb22cd383fa2497af126be43a9acbc536c8501cded2d1723abc5d168a2059e4a46eaf3fe5c1e7729f28ca476dbaee20f87f431bb5eb329c84ff57f3ae6bf510ccb2d2258a9af3c0c8d3c379a3c72b64f0e9e62ff1cd34d348ac5087ca7f21479991139a21f14bf3c4685cb26a4e2bc3e5990b14930a6f279a71c4243276ca2e7fabd2e3b169bdd4ff3fda253ccf3c693d02a175dfca513157c0dd4a2e97e79f23b0fcb5d73ffa94ec72f8a205228dc5a5397e1c1922e8cbaa1ca72ea31a43e498fcd3978c42629128d37c4e12f4db602bd4bd98c5cbca75e317607)))))
(br 96
(br 166
(pk 9 41 0x2be357128745d9a3f28d2e471dbdefc9824ac8db9895f82c8e0ba76bd2e6f1dc01c21311b05d747accfa25653b5ac9b7f001cd5d06a2ae9b73760afcfa49b2dc4a3c77cd7f876141ed4a328c16f74e94c1a9abadfc37da571065fe6d40e093c10f132de6e237c800eeb9abbb70dc937732f7f23816475f9abbc75f8bc17f119af0219306717b05a5c48975f01c23ca3cd477464131c5c75e3f9d735c17877c5ec147813069c0b5a5fd93735001c1ba328e3540740e0bd9ac261fd622039b6bd3bce11923537735ca37e584c55d40e6f3bba813ca36b2a24ca3f73aa8499543c1a896d30267700c7acdb601cd2c459aae53ebd45e56a9817d7ba807ae22d6b2b47f613ab119149263b535d3b8dd40075fa5ddc0982e700e051816b655587fcd4af75fc375523dd7c266deb43fcf8ad37026e24e1b51a65661f5ffb72902eee4bfccbdc4e6e35c0cf386e578f27cdba9dcecb1be797122352e306a4bdf93575bf8d77034ef10a7ebe0806bce31ff14023f29b8c4e44b346d4cedc3fb8baaf6a5)
(br 161
(pk 8 26 0xf77388c167afe8e2d4072988c2f2911d09dcc5f9635d3e4ef389d5652d7afcc10b43d933e49345d7e5fad45a8dee53b9f643fd0926d2e316afebd3e24c7f5587c53d50e13cf89d9bc54d0feab4e84eae6cbe884fc3f87334b4cd535f849d5a5c895238a9cde3e72dc60b91afd0e53e709c2c55b35bfb2d0e2d3e9f3b2235382e3b29afc16e70bc0f6cb229b75377f6b9975a29e339c2cab7d12665153a307b535545b66acda624f894d0878ca28dceff05e1fdb41fcca44d9e2a53893e1fdc63f05e2729cce909c8d3f3f57a3dddd6f82f6fe525364c3faadce9a8f7669f51a9a911fb8c6f270df491d7eeae72982ca50e1fd56b1)
(br 186
(pk 6 19 0x3b8df6383e62bd10fc6fd566297f947aeaf01f7bd88047f1e87f80e56a9a1e75c2eca5348c1ef265d240fc67ba6a3d53)
(pk 9 27 0xf25395656852c3c32531dbd3af2e55ed8041300a6a55e39263ca9bd4569cbb8733e55e28de5f962b65e80b89264d4bf26d1ca7d9ab5755351e003982931dbba038db2137f5dc95ababfc9ab28ec9307f9a93efa75f1cc5e1e8c7103cfcecff7d6dbaa943b26a0bdc4033ec560955961c4fba8dfc61ba14610fb96849bee9aa073dcdecd12d930c9eeeb952e34749d74fb4a074bad594a64d5930bcf70b06e8dd4041940e973ca90de1c75f146685e2ea7fc7a071b4a619315b26d05e9d712acfb7f36dc55b935798a3bb45a965302008df957a426d166b17bfd951f00ef438f15960c9e53e35c44ab42f1cbd26aaf1fc13fdeee790646c4fc9c509c58b9fc4ff5c9aa3c2f439d58a026b91e6dfaf934653294aa8a4b8ee2aabc09e41ab8d1bd7abbf2fc05b3428d4fb6ebff715d2ba5d223b1f9465b40ea69f5c03b4b9a9ef561fdc65fa949c7ba94609826e5249b29557ec9fba453ee06e6a3b42e30ee1c46428707c168bbab8d6649b818ed83b2067488cde3762d797e58aca9f04ca61fc1b87f57a13e5171db267d65296943b8c9d56b1))))
(br 91
(br 161
(pk 9 30 0x234b8b57e5b3eab7127a46995b068c0fbdc8e554338eab2c42195fa1c7cccb2d932f9bd82bf0f6af065ea91b55c2b518ed0e5247830d4428192f666e545e4b3349bc8846932390c9c52e71d8759673abd08ba5abb88efc9a95c2adea4e5c3711a15a87b4e9f7dc7a5a5f23a1f64797fdbe38a93f08765a46f8baa616732f53a0bb2cae6d1f9c60ce3229723a1ca7cf15e2eb9f88e74335d963f3c8582d4b88bd4d219f47a81b091dcfd95fa944253d42183e79659f2f7af08bd50ef72bf903169ce05969ce689dac5ebf22d1bb9677d21fb5fdee73f51f65d0c52f25f942f4af73a4596ea8e4d47abe2e8f23d754346b2c689df493829ebb25f1d8f616897fcd1f8ba27ead1794c6e3ba3b7f41a945510ebcd14451a1ed968726a5f6cac47902d7a5f53b2af4b957d4cb58a0f9e418ad83755359652d786a1bba5d51f98466bcaf4364d117ad9174c1cfe57968f45bce67f5f304dd174f9659f5223f1d8b5180ba103f2e0c94849b479c5d25dce461fc879fc3b55658b43ba44994a0c1a954c142c22e82f9a8eb5d48c152932aa039a2dfcf91b82e29a5c5adec22eb9c7756334a6cb29d28e11d08ffdc2d7b97d350f)
(br 166
(pk 9 30 0x218f7a9de865f73b051f659c7fd320ce973c5ff71f2c1424fcb9c0d1c766f348594a022ff51a55290d587d9423e908f9905d83a518cd4ecc9328db665f6ab582e8f2a3c4b623d271e73ca10ed77acba50c9923be843328f886d387b2d84f2fe52656d267fc997d11f12d65c172ba4c9d712fd1e1c6bf858db90c4eb51d949b10fe35cc82d7eec499cb566e2feacfc117aaaa3ce7ab2cd5f9026974bfbdc035622c389c7525a352c5cf5a2fe534b2d9404dd5e1ba30decca69b76c7547139dd948d51a1f31d48f431f29339f2c5fbf34da9ce7662f9705bcc3e02dbc708d66876c51e0bf8ecaf0b693146ba12d5821be6fce4f9bd8ae71bdf97ee74eaf83742caca5fd564fa0bfb9cdb858d75997c08a4f2b3c731c8d7e170edb6cd46a58a3cfa4356558ec3f1baacd885a947985faf5c5227595c509d8f50d6aeb819f73e98907684fc3746a695d2ec71d76fe472b82d835fa4871198bf087f23bcdce1d63ab597a57c9129a86d3b6182da66f1ca21fcd6026a9b4e05c7b6973932b6c71b4d657c78172e42930f)
(pk 7 26 0x7fa936bfc17a5ba3f2062d4ba19bc5d6c80b6dee65d588da5aa2d699e52e6d174a46b3dd351f2d23f4b8bbfe6f6da11573bd45f273aec51ea1b6dc45d13a94eb909d7475e2ac05ce376df7aaa1ba38eb8b71e6f0e808b5ee8c4e23438e3ab4b6c2690ab73aeae5296cf2f49aa985a1baf7494ad32991fdb40e4755b1d5e3f75ca2fa7c6e4787)))
(pk 8 23 0x34ffb9db273d352e69a348a7ea41efabd24d845d23046f47bcfe6c223ad36a7c9342472c4488fcb6374f8e3f32752b7d3acd24c8f9e29a1fd68a5bdc6f8322eb0bfd3ea4da9d24cae46fa3ceac8d961fc5d73ca516e5891c3e02d4af9329f37f669e7cca5830861ed96f4dd1bed57bb353a07ef6229d4bbc9ffc665a36967f612b8be76293294ea5deed21fe0c3c0f43aa873bd445a4848e8307f9822f56177b5a270647b32d9611746f9629f53)))))))
(br 121
(br 158
(pk 8 41 0xa9d9658cb058ba1a215dd8a1edb77f914abbd80853b83e9962a6d3a8d714cc8b60af66b8fb9548cb650abdd7a129c65af6450a7e658d73b2b8169a3745c07defbb9214c796a5aba9dc16caa46ead7129887dceb4d1eab91429d7dbaf7f6655897b2f6b6cb725f6370f0da56b89a2998f67409ec80853a85dc929c0b8a5345db743029bb356d17bd47fec1f22bdcdab945c3d82e02c5344a65883cb6dbb93a60d016cb175328b95c6ec5d9016feb52a3941a0587887f6e4814fdd394e053b5ecb4ea8f272645585ea53b92f7e783bad40bec3da3d4d297110f99b10683e0b85078edcf6513bfca7757271c017b856394ee4bfc7627751fb2c19cc1098ff75147af6ff5c9b34d75418345d292c44e15947f7ee3)
(br 143
(br 160
(pk 8 24 0x7d99496f43daed8596470be5aff0f2d391f1c4cbd4454cef12dcc73210fd4d8fee1b949cc1f066c83d94be0d4451f1eda9155e27239b21f879688f8ecb03e0cff3718ef7ece6b62ac3caf0d0fec15a875ee771395ff6e762813c6b2a22860d15b37e7229338af40d0ef1d7c60bd1d835ee1d4fb147e40f6d7db0abcbfb23650d56272fdecfb138fbaf5b63f51511b96b85ae7e525775533283e0cf77dac42852141e422dcda0c8be08fc89c150639529960b9253ab745cae6e0b54e986e76bd84ec521fb0b5b20d62e504d2d935078dd32ff16b9621bc1af6a960b54a066cb159537d4fb41e3906e610ffb2d93218acaed356e1f1482fba3)
(br 162
(pk 8 24 0xf50688a9639cd9614a1b928b9f221e59fe1faf1e9685bd38f5dfbf95aa726a2126a6dca65814ae93a56b7aa5ce73c18b61ecb5dd388794e74d465a1b690668af6cb069075ed25ed18863d8b78e3d579695a46a70da05350ec8653cb159a88864d46e81c20b2f854748358e15950602a19e9195ed17daec1f65996767d90ef6a4d2bdab4763d815fe835f0ecf55e5a27aad35bf23feb5497b429b6c8fe42c5f0f9fe6e55e500d7bd2f68c235384ae1fe16a21ef1c57def49ccaffb169953502b64179093ddf96a962fca0cef8acf6bb268e7f95a863f45dc55edb8ba3d3b658344363c1887a4e65ed1ba72447ea710d1c0aabca2920ffd7b5f0855e14f4b4444b4be02c724d10cfc91a6aed)
(pk 9 31 0x10e51c95c94a16397da61dcbff68b94b2f487ea715ff77e7da6a8cfb7c9f63f88c36b9f4afcf932f282dee0bffd8f7a705dfe8645c3b7ab61f8116c8cfb11d793204ee84277c935117942bbed196b829f3a665777b268fa357a555589c9a835f677431493ef4b42373935558ba0dbddf853558350cb10e93d9fcdba6218597f64431da651f1cbd559f2c27dff156fcff2794fa4e7ca695717b7b824d4d252ff5f6583447f6052d17469bd8b8088ebc524e05f7370232b71148ded76e9c1f5a75fbedee0ba7c8c4a48a7bbde89d966291a455ef76fed29f3e89d097f8e5f169359b0e3b2ff0fefb05c8de8f4a5f69e02532ab1d8acbd416b566d7b94b107c3d9113df8ffab2c41f7d2ac2db765834017b82f761753bd3573239840402d373017b6df8e776362d2bf4300f246d05ead6435b1cf2c84ff473090cf4855abb46bc475027e4732654aedd3ad6bb2cffab235c5bb1cf747278fc8e77eef15f398a39c2bba2e5f0157919ca5ae4c43f710ca4bebde986effe08addeea8cbb1ea1ba8d72f90b2c7f1f806daa357908868ec765bdc4479d96f777a900be2f4f7e444dc5f739b83)))
(br 155
(br 91
(br 162
(pk 7 18 0x16027d362cb4190a9568dc8ee741e08f72d40c113dc340d5f1ef3c3d55fb14ae41f3eeaf1c2d017da6ad22662d0b6941932d2427d14b4eb6e99efe4cc3499a79a5892ad781a5f464d89033e58ec99e80a3)
(br 160
(pk 6 19 0x1d89e919ba40c4605d4ec8a7aad88bc8195d5657322f705ec98dd061cef6acb9468443964cfd899fbdfc8e75c7)
(br 166
(pk 7 19 0x465a95d7e05222f914abd485ad512b897818ea072b24cc964cdd5bfbe9c0d17aafd32af05e40c8e99b2e9a0170373864992791d7eb12fc86fc81629466e3bb08340b3bd79cebeeba4421f90dab01abf6fe1fcab22d4b05aad3a12dd9f40cb03203a988ebed33e0a973e453d60b2f495f8e2ae29cecb5263811b9ce8c770b81bee3171fa817ab43)
(pk 9 35 0x2a58ee77bbec5a7351a2a5b35e3455fcf26a7ba762aec178051f0cd58dd961a3e4d12cda9163bb9b11ae1966fd79dcd15cb4bd8888baec85b886e170d9428fbb1362fbab1bb8a9b5645b32d6a7c82ea4f26ccc5253fb3ae3ab40b9b8526eeec5e72d4af56b36a3c0b148fcd1542e73e5a220b451f2c5ec575579d7dcae3773a37a3ab1242dfcdd62f4fe9005ee8403d562470054bdd7e45aa695c6eea1a75375c59613ee519892bb488fec23425a23373642c17238f91b82c8e0bb1cfbf716baf384a6ce586df855a95c8b79cae97f12c35c5b7a046e0b2c47bb23b8f58e0c9f53e2d62fdcc88dba0d1df49d882eeaaa472c8afd927aeccbc5695a805fee0d63d446ec9bed1962473bb9f04f734aa4133dd352acdd1ae0b232c41a476cabd7c38df82552cb40753576572a38e46b4d1eda9f31c6e0cc897fc51ffb055d936b54af69d1f05afd8a460255d37a9f43ea902d55a254522a6291ba8da894d8ac8941148a3c8c17e9456b1273b2e74168d51ebf47ca647a462f0b3e4dd639cfd48fbe9b56c3f92f9dd1a8f989478a71fa9bac9b148d96bf362088dc2ef48e0d43))))
(pk 8 26 0x3b434853c8411119086981ad4c2b24b5b26cf8a7819fc91894a51155a2abdc33697dc6a22388d02a6a97d08effec83232f91cdaaf71398370409b22cd3f9303044faaf70c595453a5b2fec83edecc96dde135aa8d5781703624af1bad97a468609f4d9f27d0cda7f231382d9ea1be2ca65562d216c92891b048b3ef39c485a6c729e78843ef7b553208c8b8074ead386e937084f458eac2ab089ec1a66ad79b4c269cee79164723615b34b8e7dbeab84f46477d9f28b9167327c9ea49f624432c907ce5f7560e90dc601c9fd92c551ab0dc917aeb8a3d2c93abe0360d0caed24ee127f9e1120cc19ef3e132bc843c64cdd5b5fbab54734f2ba745f5fe90096535))
(br 159
(pk 9 37 0x259494d5a9f14dfec91415ddfea26fe4e8881fb685dbfdc9c57e3f9f556717391864460430432a48fec22938588e073a964cba506148edf65a40c1f74eff40e7c87b5be0d2382cc1830b7dc35df60bdecff29465ce38af470262eae4470b6383e1ed9647a43c3f290197a7dc1229620679c22a669f716cbdc51747a4593b083407dba02ea7a16fb805dd32af26419054574e48fda33ec8d844e2d06b9f281f0689c8a1fc6ee50325b7e23c71cef5943fe91b41923ffec718916832990ed4556ad0f03ef71391d82ff6388fd4b21b7058a9d66aed561d9dd6b5ad24589c8a9f838f0941f88f4cf9149f270b7a89a658653269a889f47063ef388ab609a7d9983d9abb9b1d40b1c819620b8b2775ed9506650d46b5d9595be3b009685a1e6bf91b74c0dd6b9d8abfb35f6f70f60f9f6c15208fad7bb107b1c7da88957b74e996d1f5d4593ac1b1d960216652f60306d91683d8e8e14c487a15974aefcdc9)
(pk 8 23 0xaf2fdfef45d45ce6c12f9fe029bdfb29ce0cca8b17d06459a2732720d9589274b23342f556e1dd3356ba83ef43a0a21964312a77513ba72bf2919ce0d8e23ef0b28eff0fc8b6aab409b7f4e87f4644ec2662462bd8d53c22d19eafcf8c4816bc3c5fabd18c487a6a39e0c089cd1e0dc6ea521d2513685ac49c669c591fa7ddf3a41d6881df98e8c8affc2779186ee54c8ac8ac26ef37faf568fc9ae12d6fc9e7a1fa3e915695c4e1d3d4ca349ffe89)))))
(br 133
(br 122
(pk 9 33 0xb2e765bd238346d2cbab4b5ccdafded13c47368ac31ee2230fcb3323e90b64161ff55b70863cd67b8b2cd1290c09835445848e996965f06ce84f7fdf89fd53e9d7fca9a88b08e5c5c912a645d05a2eb3911ebc8793d9bef0e8acee571ce0fbdd0e7d233bb2a5ca4be4390cd81a5903fd63db7109ac3a75570043eb3164afde3ae9656751fc871295d2e796ddfed296c1f997240ff1e7e47d978c188594f43a3f168dfb28723fabef9e4e91e56cb6529cc0c57453928dd1f09ab93d2cc4e2d653d99724f20b11fd9a5e942be788cb206ffbbdcc228aeea42e74688bdaad2970d3e9911cd9ddc584c59d8f14e94f26965ff53741f64c8e523b2450a2ee482c2cc3ad8e24dae1c7a75367e4d92ca60ae9e996943b1f929cc234658a043403d4779b27efcc789f570673f3c3bd70ac2d4191cc94c47377b11e9)
(br 110
(pk 5 26 0x750b9e8faf66f218370f0c4b4f93c8a2d6da7532a6afce67a797546bae57)
(br 112
(pk 8 30 0x43fb81e89459b0261d46a6260c41a3022ae6ebc832736dcd2e7b969aaee23bf21f4b8f0581ff623f1ef23ac1ab8713662b696bf87ff21f486976f07de1fd6e03d663f32d3f2fe993c8df5dbee3dbf82c6ab3576b92288e6c8e12cc9ba13c399622e31e26e3c8f49695a87f0f094760c9fef421f9d71f92bece644bfda5662d6972204947028fc1b64ae4d52e59f79c3ff174464e7756ed25934b34beb92c4275d1b9253a5c1f6cad4be6f139cd950e0b7dba8b5a5f3c537b)
(br 139
(pk 8 31 0xcad532b6fbd3a0fc1bfcdfd7e2d4ba3408bf4bbde0c47b75e2fd243f83eebb0476b63f21b0593830e9dd69cb6d5012ff7f06b645a8746a779275c283ff73ddb1ef5fb55c4a3e5b26ffcef0d3ec1a1c3a239b10a2d6ca653a110fd2f6f9ff9a41dec275c414fd2fdeff5faf6f4ebb9c2cebf3c23db371fef73bbd71175943a9b46a641a3762afc8723e7a5fecdb20df47e73cad5c57cdf527452fa75468d73)
(br 175
(pk 2 1 0x1112b)
(br 179
(pk 5 18 0x52b6374b82df6d2addaa6f09ae23c967eddb36ba64ae60606d351f)
(pk 9 30 0xb33891e562a6efc175e057a05e0a35312a4c102299930f3c09bc34d3b1708e7c2dbadb042afd324f3ddfc890178911b35f84d3e9129f2de940a38aad8270cdbf615b71be4fa8a1db136c740ac21453287022b69f225661d3f36badf42cd2225b3df09582d8442b871f26c3af2d52ba751aeb90e3fcb593c85103495662b37a96a9b5d6f8f6b864a2dbb54db5bf6b969f4aa695bb6dacadf27f1f8adaaa6b4ba447ab21f2db2d8356943a754d0ab7c7efa07b6c8d69d0e454eadf36bb554d3791da51fb62348b27e36e8d76b906593f0fecc841ee24b60fa74345e44b079fbec176cb9e9a12ed39f6da1fdbe12c946d3b53d669d2db6c2a914895a52d83e9f57b6b8dafcf043830a1af5c5781aa10b7e0b6db9b0fec202c173d08c152d28bbdcbe6f1bec21e49536e4496975f34db7db9e7a46d9278fd5c3deba2ecd14a36954d3ebfcf76f1bd1cb60460486e783ebb35c4342337b6404b1c173924beab1748e0dfb040fae0b7d85bf0895abd5f834be47026c2e796c926f3ea9c0afbca00daf7394a7fae14eba7b29d7fb7f8b6fa75c2e53a2edb10d7c25b7f49b205fbc50882df0f057e02cd29e5c5b73ef)))))))
(br 137
(br 113
(pk 8 27 0x1d76dd48dee491be5299553a02e48cd875b1cf375e11dfe06a6b0e9b5a8ec3c05856de3835e38972e2b70ffb16dd5e937a4755582e49659144a147a47320f47d08e7e7abb8c22a977b4beb9b6e73f1a5eddd404bd71da7582caca95f9362dfc53964743a1068d8e9611a914834f91f82fae57535a5a1deecbe781773c97e29d0586a29a112480bdca442178e10a3d2159ae302dd70f9993a99857ee40ca76dbedd7149b4f29722b8a10d9351ac216389cf4fe58aca3f4eb4ae28d7b85ef2bc784336a5)
(pk 9 35 0x79c31c43509f5b48921f3442b31d4f91eee24edca8a9ce7e96e490ff6210b38a5ad7e449f66d8f332ccfc24a6cf2cd71b4ae43afb9996fa91eae697eed31e40561248861e4f5b6a59b5d2d63d4491d2e8b8fd51264da40ea88523cdab6b356e079eb2bed8e6f230882c529723bec1ec5fcff0f82d69c575f40b3f12eef173a707efd0ccc3d0f9583ea399e9610ae5ce5f36bb34a5fed2ccc21b527c79337d26656437d89c9ac381ee7fb8b99bd30428dcf52e2b30f6474e90ddc16e494e1180a90d7da1c1e4f8845b7a6d0a8b8879e8707b55a5718f14fb81fbf34b1e5f53ae766a1c1e9e1085079fccda6b911ace6d8a4d7afde0855e7705a5da6d2e6d8ffe21bf6594ee4b8cd2fabedd7693588414a135df96c1ed927a943db3357b2b0f3ba9248f0f5fa34a55321cf5decb63908367a3721174bee743bec9f15a7dfab76910bcb543a575504bfe2bdb))
(br 139
(br 113
(br 116
(pk 7 19 0x534fa638445afb3d36bb3404ca83ea3fe0c16c775cfa9d46a95a85b08a3e9975df6573b01183870470d833d4b8176df7bf9c53ae62a35175d0e257d844da36edad42811ff02ab9fea52130b7fedae29ebcf15ba769a3b7fdbe3a9d7882ec5fc567d09a5729a8a144a522dd99128d66b6e3c537b)
(br 161
(pk 7 18 0xe9c3d068d39f23bfb89d2253bea1ca529b9207b0792a4ae373120b8173b2af4d5ef705a5c15e9060ba32442b055305bbd5547ce73bc192252f2059725c2b52fa73db120eece7cd91f501a47e7078b473d072e86cb3033e5fe07f24992dabc1ef41ea9e717536529627741a9c771ef7f)
(pk 9 26 0x657331ce61ad8ea48c761e31fddb351058a644cbd465230f6dba89d8a45b7f059898703d5ce9ddc462b8b68ca69af3c03d57dffc7bcb86b733dc2a1c0b5f02235bec150f944ec5189466fecaee16f9ca7a9ee0b75579ddcfc732a94e784cd6eb30a116583605e7b27227261cadd4abb0f48bec28bae0b1da5d8a7713b1ce60ec22f6bfc72bb7df3c2752856bcbefe575b1de238acbed5e2ba29d48442bb0e2b295a6f7a681160625c3cc56d7fa1ca53df09ed9952e73d6cc0d6af72b94bd434c73861e73abcda142889afbb144e5292e53d4e659c39cf4591becd80bce73ffbd38ab4f21b738737971ff599d55c57a68ae3c8976eff27f59ed9c65c6e144770b7c4f257c8bda7b76d57ff36068dd223c35795c97eacbab11de48c91ff00b698e55f50b15168bfaa0604475977bd591b2dce49b365649125d6d32af658948f8197e4461112b2d7c29bffab031672e80e25abcf48da66bf9b17b82ecb3cad4819b8da2556e532d967ffb61b81b2f6f850b7ce6dc0d0a99475f92b9560b6c56a4d9b53a996d87447c266d739cb8942bb4e8fbe824f517cda113d036adfe1447624afe3feae5c75477fa061d9b8c4929494edb8f83)))
(br 95
(pk 7 26 0x3775cdd3677edcc0cb68f8744a77ab937326dfaf0675e359a9f1aceb9ff064d63cff73d7e8b8b5ee56126660a4fea7fbd39fb2271497f94b6b34c9bdd76ca2ec157b9e77bd7532a0e6c99c7cff4f2fcb40b8e27528b70e2bb99fe1e53)
(br 93
(pk 5 7 0x9e0d3624ef64f0d6d324ddffe03d54fcfb53)
(br 105
(pk 9 32 0x76a2da56250a276b549fcd285112b5786971bbec61e1bed8a52d2b544d30c7ce6cd0fe7c2dcf84d05570acb716cee7a6d23a653fed998f65ac994f0fd120f6981f84456026b614fb35ed0e9eb149e8346a64a61ac2d9a455a068a62cc909a5ea26f12c1ab586a1cc0c6b2b95a7e9a74c856cb8c0af53e0fc36e302e562b060d5e06fdca54c87b555a21cf874529adb2390fdeb9cac370782afd2f7b056117bb98dbf612735f61357e7b6b4569f4f5526c768cd9b1445460e22b6054f439b7c266e94f42383b52fc56e244a4f36b6e2967aa437d502b5532c2ae0235e2dc9e7ab57b4da9939d98d6d309e358449b529966981fb81a1e8d56f102d94d1f6a894dbc3598516e99999512a3d493613d7ba22d562acd1bc53ead698758371a666656522a215f69915753e2b59b4daa1d14eb5b893f2ac3d231e418927ecd598d69f2db4c1eadef)
(pk 8 31 0x9f6d521a4f1f79d2ea6b929d2bc18b5b2e33ae7ec199b29070e4d43f4183e0dbd805172c51e437bafc03069b27b1582caa50ac9c1fa34119947b8bd20c1ab64be6f23045d73445d16bdc4797e11837391feed975cbe75d1adf169b14eb7422c18236a63c84d3e7a06a1f8442c6b2677b11e7f0ecd0a26d0ee33d16b1c8cd8a74a4a76dc0685eb9842dc90ae7e66bdb679e3ae7fa665afc770a9743b9e29e70294a527a865fa5cf53f8f7dcbf4bcd92e873d71d9ab53e46d326a27fb18e3b8de7ed28faaea891c6d8f8331f8c6f7a39d177ba4b659a6d4dded3f331ef2499a0d48c7fb9d59b4d261f4acbf5288c56ebb4c4ecb0979d94ed8316f9241edcd381cc27e09e6d3539e6b132e341a94b95dc90e2a4acfef65f83ef7fb4597b0f)))))
(br 124
(pk 6 18 0xa42d23f71afc66b8615ee39d0f1cbe32a7dab4b79f59456d31fba729c8f7e27c8614891fbcb8cb94f915b72b91da5eee3699e4d67339c7f613def706fb)
(br 162
(pk 8 31 0x12c5a30948966f3fc95ced15d712cd3cda82c110a333694524a9b2d5bd4ba76fe2d697355597d769d3e5930978e3870620c96c77cb52d76db9f5b69a764f28db9a1c383cafb1691b1ea21f9581b363ed49f37b096ca5d2f62946f4af2d5ef38be04c3f9a240cdd60b26ad175f69b578b48db2e73de78359eb78b53a2bad2db0b0a124bec2db1fabe0ce7665ed3c9a80a119fa65c4c1af7512786cdadb6dd22ad59ff8d27383d3)
(pk 9 29 0x27ce2213fe0ca51a7c4b26b3623fb13ef76425a197e477b0fdf73a20e4596c1b31194e942b9fc0e1293ae31f9a2ce7c7e5a34e38a8bb86b91e99e712d7e14c2891edc2e34c9bd7e6dff02bda17b6c77db9977b832f67bf6732f7b263cf8161bfce35d969e1dbf6739d2fce77a848b9241f608b5f615e3db6bf3dff1721f0681f8356e2bf071d96bf7b8510cf81acb026cfec173b922eb14d145df63f6f3ddfe538bae765a2efbbd951609bc86afd913e1f3d12cde2d4db678c4df4ec163f3cff60b0b98c18337afa3348aa2f773496b91d7eab423f20b2197ce6e358ccc773fc8a42b926b364fa1afd3ba62be3d173794849544be4399894fb32b34eb1dc926492c705bded39823f8925647119689993d3a2d8f3d7b93529730928f3690d7706c72156f7e1dd183f85128b456f73f7db4d2227021dc2d2946cb5f97c5d218a74ccc0a922b133b57bb99b3ce00a8622f527974ebf1263cbe9d99aed3ec3061f949a24755926835ced915f3d22d326a27ca0fc3e5242d7a44f28b9ba53b6d575bb0ba77186d4905b0b6cf38e158ff06991ed4925829cadacb6db9279718fd77662d32e908e8f8365f723d0906e6d97daf66b)))))))))
(br 102
(br 119
(br 162
(br 166
(pk 9 28 0x3f22394d5c21bbd39b1cfa4b8def58e359083e7349884f77a124b813c130f3c6181db6cd7bb52cf43b7bd69cd7cd4b56bcffcdb9727d609fbcdb604c9306a36f949624defa8bc4feaf23ae41a8967d30c6e9725d263574beafc10d9b4abc21fe2da4e63f86506b56afd4bbf23d23afbfdb6adcb69d399267a25b055b56af23611574d4b6f11f1d2ed26d2b1c4a70b7b88ebe19909bc1a99e73a5d26cdbd994c31bc1fd2891d1e6591d9526be01e707f05c01c578fee4d15e6f68809da49a1b30f3468e4c73c2d96fc8d8bdd0e3b696382fe474b86d0c6533cd21fd7cb7711586f04888de35b0c3fa5c8fe79cc6bbaed2c776b8ace4d3b46eaf04c39a4c040986e351cc873f75c7a84ffc77b893973092d9a04eac7a6184d2db081526d2470da5ef6626fe8c986109926e6a04c17f1ae73700e05df9638dfc1316e43ac5a72995186ee784819b0f3f9bfa2d7930b7223c57b0fedfd5f8256e361555e3f8d7657a5ec931ae623440cd3934ec1048c19a7af6fe7686c055655afa285890d5aced0eeacc436dfc128c91994139b)
(pk 8 26 0x4992cadcc9ab45f72cdb0449bd73f1cd287c249a6d95eb48d5e4d9f839ca5f9d1cc08d2d160cd38b12fb08fc8c72b7a1b73d5f0070568724f9c8c28abc74b834269897fbae37f7035d6c371796a87638661340be97d93f8ddd730c4b5b9085ab45fe3f0acdb4df68d517439080abd5ac2469a71eceb79ee3f886f60af8e15fd7d8bc3fc396d5e45f49cd2e5621f2b4b1efc9947edeaa75c217d0cc1fc773d5e8bb348c6eff1d83530df62d9a57251d26609f8f6f65ed8eca47a4e78b))
(br 174
(pk 9 34 0xd269c50322b7374ecd1fbfdc4fa257d8545794cb361be961ae5d75bf45c7aea25679d190dcbf8246afebcaf2ff493546582ca199cc578e09bca5fd237bf45c341d58253a6a6ebdc565024d8970e628b736ca930171c9b2c5cec1c5069891653e3724d2efff70560557d6cf5eefb7369328d705644dd62fe0f8bf5e659f317a86e15ef7e3f31d278b3140baf94e7d1bbdc9301c989b0bb9d0ec9a7cf4cbefcf02b9ede1ae1d72dd7caeef00e4ced1f8284af45fe212b78de7f8124c878e01c14bb9f8a71ca0b7ca3f5f8ed2e5fbf21d7f68b9d835e1b4c5bb45fe2625190aba047686a017d62b08ac3f0bfd6e499dffe3d979f38986365fb34e4d46a62595cf3798af66c7a75de6e9ce661b04da07dabb8ac277728dc6d1f86d2f7e58e401ebc961aceb5db11bc350eff0d96ceb96c4b0db2bcdfe0dee9cdd5a48717c5f732bb68dd8437ff050333616e7e2fd7df8e6d25617fba17f4b9660c16e9343bcd5e2cdec41aff152e8bbed36af693161763834c5e5fe2a33c4ebdf900e0b9e01ca57afcdc5b357fd2665056f13794046ce7669f5351f44d4dc199350277a2b168706faaea3f438fc8971964c365903ebfbda1)
(br 180
(br 146
(pk 8 27 0x10f520c09378adfc171b4c5f5731ccdc27fc23b4da3686bb9f15f48f3766bfdcc6d12e347326ddba967f9c8fcf74a227f4239d7dfbab6dfe5b47b9b04059625206e8b16398cd17051d8fd5ec31b473eabf2fcdc7368a2e0583010d42dab73a95aeef744aefae64a20a56669865f46b788888f8485e70661a2e3ed79bdcec5468697e19828346e6f2acffecab1878a40dd1064171da2e15c197ddf859ffde6d762de6023f0f60ac1378e61a866eaf42eabdfec59f24a25f85a0f49a4026e5b0ccde0cd08b7d3883c23933cf55acfc73fb9f)
(br 166
(pk 8 23 0x1b8af19984fe7c6fcd6960afc8c16f06605853e5f061b797ced6119a35067c5fe67dbeb93127f4a618f3ba2dc22f6f7f8339721269d828e9303347066151e8d5bf90b4e2c4762dcc2dd3fcd4aed2d1105e23aab264373a35401cdd5652fe7ff745735c155f7e1f86235c21346ae723b263f0493fb7f6683543dfcd8fa49a6d3e6f2b3a72fc9580f98036226f3f22293011266e24c351981aaf8ac42477fa5d220d461b79621bf82022b0355f1b88f851af4ebf3a7608dc9306a296678d63b0115bce3caa4db04bf7fc4456e61f91125f082f5790a6c6657dfbfc1bcbbfdccff5579d6bab)
(pk 9 36 0x1cf8a731bb4b0cc620b37bec0ac33776aad5ae3b45d2ec74658254ac8739fcf202f30cdf6d2dd4fbf72fd09aa56b90347ba28cb1c858219bab4b7d0dc84334a2050b7bf0d4bf3f3ef9e6f7a46b177e4c5af9362ddc5c038c4df9a30cfa0b3446efb2357c343af3f4e6243d82a3d961523efc624a2d256315a6fdcf37a03b3f9620d1ea19f11c14166bf86cdad2d1ee77166835a65f0ba73696d33c894da8f1dbed6c2a5560a5cde62ad5a5aaefc8419e381ab165a4c73aaee5d1374c5cb4fb3fbcd191c86662f3da5825f7b81361870ac8622281deee68f0d76fecb1fb16d28b9e8ddcf9b3742a0a8686bd7e2856122c73417256619766a358b57b98570980d65ac56bb4b4395fc043d8efdce8adb288dda7fe8f9da0a3f31ce7cf0354b86d58e639e2da5b490f37e639eea3f62d828f084ced61ab1b8f74b1c930af38e62ff154ef68ecc58756b14b695c03854734980b3669c1fe120788abe7c2562cff77a3cf2f31da00ec104894163493014f9367e840dfdc9bbfab690480927f713)))
(br 186
(br 152
(pk 8 27 0xfafbabea2507c15c3abefd36374bb9ed28322203e55c6cd92c8681c8917babaf2f6ed700e557b42a0bfbd17b550ab169773c858ed283344f752c1abb563f479daf4850e4763b4a0c07ccda1b710d37e1f60a3224f16239babd2e20efc937a43f7556419a6fcd700fdff1016086fbd2a9580b0f81f438ad2e7974f7ec1799f90df42186dd7106bba0b91d5ee9d07cf17fc7ef14049be4b1bbed1e437a344350a81346ac1236bc76e7f1e869d5acb116215f1a6b9c9a6fb3f8e48d5fe22187cd7b9abbac58fc86f1a9af84a01d3af6a07026f72164df68d51c2bef6372fbd1a26bb0d5857dee34152b550b77e9b1b464bf022b5c4584aa152fa4c7f)
(br 160
(pk 7 24 0xcd22afb0a6d1e0d7d9fc7341d6b7755e259d536ef1bbdcfa9a907d70e7067967f21bda4a753b20c28578b37e29080582e3b5b10a4c569d317ddc537bd37f80e3db37f63ae8342c26b86fab61c986f0e2146cb8bf7b)
(br 172
(pk 9 27 0x1e637df68aad12a36748d971d91ba5a619816e3d5a58c318d6ef6a36e4123b71668b88aefa4792b4b7512efc3ab4e2bdcb2e219ae58b69b4b0a9f98a4451a25b17d7568350a3feac1f6fe0ba32c5692fe380b478ffaed2bf9b15a594db79a5a4cd2d7e6978e5616417f7622b65e4c4bfbda37444968f2ac350dafc620b0e08ac334468f15f1361ae626f159b58e29cc325bb5ced7e38a3c88b6a5397ddd639266f1b862041a76898a688c46e49a76226f8be1a83f801c311ba3fd6c1906d2d56155be4da4d0f7b076810280ad56f832ef2d5a37fd734a65134aef45eb86c769a78d02a6cdc3783464930284d4df6897e4b02dbee063b04b168d24f143146e0d49304df98a3f93535c763912b20bfb1f896ba4ec6f6840ad56be37730fec7698290c2aea0ad7e2b7b5a9bc6c61c7e43fd82ba4378355)
(pk 9 28 0x20d834ef34d9bdc5a2375f218ed4776b861b98bf24d7caed2370f9bcc03b1c0990d540dbae473b4c35f6ae8ebaf98f846e55cfe8d55e14e6135caa399552629e75e66d023729a37c049304261a722fe57d6b3b4629b45154e0637e2e6a1bcfe1ae03930b7244adfc93699f2b545dc449fb986e0605e91f8ed0e6f0a8bc0de1025537b8f503eeb96fb9b1da46f7ebf8a38e2b934344aa39f131159263706aafc1184fcb757534e88b8abd1a9c9b5a2bcd73574d11f964c8e1b85f628df0df8d72aa5cd5ddfd5ac688d9c9ac1378fe2f8042549828fcc34d8e6aa2a958b1af0d835c71449d6b4b0632159d7cd2288ae6c7378dc7361473b447914aad22b3176b8260ff5a6087faf4644533c566f7164c6fb9a9aba638d8d7116fd8255c52f6688dd89389a28cc6a3078a32bdab46f34e1aee4d80388a4db0c62003b3fbcd195ec6e4b))))
(br 190
(pk 5 27 0x17ecfe0f9148fe58247e9705fda4d143a26bda229b7a8c8961b7106b26c2c52f962f7)
(br 202
(pk 0 0 0x0)
(br 192
(pk 9 35 0x2e5f90e2d6fb2cde2547bdebeac5be01ca722fe8b5b9a903a251a3046e86b501c3998a6a37babed1aad4b965931f596310505fc86430e07e5146e85fe6d24ce61a884c5f5ce6aa10e2cc305ce63b092e4312b8aa768548bfcdefbbf154871662c5fe7fc556ec9b2d6f824df5e2ac3d6b1d742f724df68f7f9cf1de90e565883584ad4f8c51946a13af6b4ed3f61026ff3ab988a75f09da0f8dd7e73069bcddc51cd3e0a9d1ad1a9bc8ce2b69fe5fc71da47867865c3b7ae9762bfebc4e86680ef4da2c9da499572e6382673610d4730340d245cc6b55ab5d7f26b920bd7cfff745cc26ba3503e098662fe39196f4babc4d38297c560d38b7c537b922f9651331e3204f7f096b3f2be89a69c3579b051cc206bde0aad3b501ccf15f843e8c9bf8681f49bcc6b4230cc51df867ccf17cd6b9569de63d71b4f25b9aa1a56ebf7318673e9c7ba3bbd262b926877f9a5ef0f8c2689a3ba95aac181adb4ed44c5922503a3de6601d1a9a2af4d3a329d0cc8adfe0f340c56c890ed67f2f9b516b3129aaa4521466b58ab2d69d314e6d4bade0d01c7e41a8620426e01d6f9bcda375c99ecd4073574ebfb7f83001d9fc49b379a926b44688269d06a0530d551976bcd3b28901f1798a3f8c5399f60d9b03a268d1b)
(br 140
(pk 6 25 0x2f4b82e8bb16aca7eb98a6e0bfbdafb73c4da1e6a3b7a6f6097d9a1bd7fee80f8ed2c2588b2210d)
(br 166
(br 172
(pk 7 25 0x13661bb162c3375c4b24d4ea45a5af6c745c760f94e19b6262cb82f14e84c510995e562fa4c972fd59c554d703dee7afd8d5a26bdbcc3345d8e53b05d534e3b3687f2ff145395bfc936ae875cd763e29542fe12d3e3b57fb771ad)
(br 188
(pk 8 23 0xec67494aa4f9562d60fc2df41a91e3692f127f091eed0b747a4cd2ef61567cb6e7b057e584291ef32b4d9d71b175efc762b2c8601d8e0d4d85fbf91fcd057fec5c907c3d89591ae17836ac0b559a5866499fb4b7f0bf89340bcb2af0262565820bf926c7732b5893c3d4c739b818edbfaada456eabfc517f8ac263588b3e16e591cc133926eefe5398b8e1faa87eaecd02fab15122514663ae9b05b75a5e6372fe3e4d8978936ed2bcfd56228ccab02faf1b852bf362b212a6d2638e295e591d94e3ce385baa8136d02c49b747b37a38c1732fcdc375ccad364d8b6e6591b4fc376f669367dab34b48b7ff3ff)
(pk 8 30 0x1df8a6d026689abaf311fdc6e601d9fd1711421eb91efd8ecd39343fe975c1786642c712c35c5661bfc5dfcbf62a5ceba390b3554710b618563ae6383f7fc4d7300e1fda6fc8d23fd68d12c93edfda5914569b0cc59cfebd9d73920fa1ab1bd78aa1a1bb7f0dc8a2c8663bec456dec3564523a7d1e712562c7e4eb965a5a268b8178a55f4e2b29c8f975ec7bf5dbc0bf30cc1a7e6fe6f3895f3cdfd5ebf2abc9868845344d71df102e7cc5f5fcadcb20ff56bf35eb7deebd8359fc6e5395ede5549a713dd5526ea093711f8d60bdffee35cff75c84dfd5e673668af9e9b2a87f166321be58baab5cf16417f46493c1)))
(pk 8 31 0x4d9eecb0dd7bafd8e9f81d5e6f8d72bf3f8aaed097da40e52c3e7dc7e619da30c1fbfc533f85bd3ef08732b4d75ecaf9b7a084176aebad73ea2673d8673af568d737bb449b1fda43f75797d132ffad730c172267eff1d9bd824710affa98be78ac7ae626cdf4bdee342fd6c64d101dac305faf7e42f77a2ff3f14c5bdc2fe08994bc5f3dbfb2d7bc27dbae970c362cf2d348895d6b82e737fbd53473373ef146aeefec26897c8ec98aefcde7dbaf8eab563dd7f8a6ae91d5ebf2bda69c21334788e6acb5fe514d3a6c43579a610665fab0d1eeaf75e7ac459))))))))))
(br 121
(br 143
(br 110
(pk 7 22 0x751be110d08b47644901fa90609b140ffbea52cb2190bb5c9ee77b82d2729cf32a1c72759fc54522d7691a8a60c9342ae77b81362ba924081e53a4ff0356caedb1bee636c2b8484ed1fc4c888e70f4185751fa7d8aca2975e7803069341285f703cb4251dfd9fee605a25e814ad057f37b015e8f6657b3986f06aa3dbf)
(br 124
(pk 5 15 0xe7992db4a7d2237753bcb77b4189e563eab8574fde8862673)
(br 109
(pk 8 24 0x43d1650680b04d2b9a2ef74f7fca74f91ce0c65279fa743cc327d1c5ee479e3fe0c8ebf46af87e4b39e460f30d32ffc20a5e80b29fb8ab572ff97743d83e2530c91ff5453efa4f8fc6947ea5c7fdee9b8988cf4b46381efb7a847e1fe9267babf15d084358f0673a0d19dd4e8977b32a789e839f389b49420d4bbadb894c4ad49e0343df2c7a889e1f61369242abfff10a0c9ee780b2c4c28f91e9967dc664c323b0895ff233)
(pk 9 28 0x830a616133b4e783129ed0ab636baf676a5ad7e253995c2e3a33a7a998f8f45689111e747c18bb60c4bc444ed8ed3d5ec4ac114c19f60476dba7d5ac5b841c642b7fc247420c43cd287b1e8c17a568dfe26e8563a103d7c5b8937eea73a89a5db0a91a24dfa24bfc2078521e891bbabec2a5f4739e38bd39ced2fb0878be1acaa405abea7636a3d42668baeae74614e540ec16fe7caad93058097d62751b9f37b0dcdd475f95a034bea48922b26e3dc13b43c1ff887b5ec0a7ec5200e8d6aeabf8339c3b5c5954b09187b15d57e2a233d65225cd6ffc1eadb0ab5aa294936fc7fdef0380b8afd72f748b4a1351aea496533d8a6d0a3d7156a33fe7c8a3883c2b0f445b03deb2bdcacff654fba3b63b5c5b74f8c48edb198fd3cb9238edff2ac2dff96eab239aff1c8e1ff452d62d87c445738c4726492fcbf431a0ed24af91155bd40eb6f723289e78b66c830ae737d9080b7b0f15d5876d683c898c8ec0f317a2e9738a27e08347bc47eca4b26dc409a34e3cf6dc1a25b0a74168ba7cff9ea69c76942ae8bdc5a6975ca1effa1010097bfee713))))
(br 127
(pk 8 26 0x8a799d1bdbbc4f12baedb2bcfbd6dc7b5e8508a535681c214e0f28f4965eddf9a2df173c145ea940eee97dbf82ec57fc835f602476517b41adf5744cb8416fcfa9d54f3d3e613d0a8f3f22204f7bcd9503808d723b7f6db4baee25f6dd1e73618d01584869f7795eb5b6e2bdb3403e68c63855693f8353e896bd9ebcc3c1e8a4fef60f715b23650f65ec3e25b6c8eff946895bfa3dd79b)
(br 155
(pk 8 32 0x5cd6bd1eaabba0b0697dd11298971b9212ae4155e31368e76c8d3a0b91c1a6796215ce6d6dc8c91135d123d6c4f2512c91e2550dc0a61bd18ae4b106b9d848c49e2055f09f5bd7546abad6b6eb902f13697f6efc915723d0642d502bd05f79df190042aa98e5c5e97c19176fdb6467dcd2b4be83c132d8e42dfd8a73a18359aab2ab6c196147c688323b9db65f0246bd2c88f7a0cba91a295bcf2fdd13ea45cf46b88eb1ef66c22a77ba259dd9123464ed7140fe656832213ebb51eef0f)
(pk 8 32 0x86b67c7e0bb17f544fa3b75113cae7a0cfa24804b43d7b232ac84d5351f12c9eb94c82e2d75e25f30d3e150a0191698929c3c7ee7a26bdbaa7c16ff36b8a12314dc45d2b51b8c1ee7b7f05a2eaf2fa48dc2a21efd50e31303d4c5ae780fa3d0f50abd986059f05c0f85ae4be7d0a817bce65bd28ae8557f93ced2d530ad283225d45973d1314d24cf3f5f83e0d48c5b8b55be53835077e0cb54cf6dcfafb0798916ae5320bf103c9684be731be6844ffd7b2db9a9629105f89575ae373ce6372fc695c835f83d1336ba9587ed2bf41a280557e69b1fed503de893c4ca5914f98198f230afc1ea17235e65a6516a3c9e04e21439c21ef95248a2d12d06c28fbf3cd1f194f87ebf532357f5a84be2bdb))))
(br 113
(pk 8 30 0x3ab6cf73b52e3dea534653a188ed751bef4fc9d559647a046971b342c3c1a859db8e77aea67895b7e23b5185ec7b0e679656a73b34e8d78d09b097a3f2325907bf8f405bf83d1a3623439858c4c496cf45ae0b834b283eacb56e256fe1f81ca3326c8a31d649b6b26b0061d353a3fe06d7ef6db75d0eb7c5ae79da25bed5e0f04853eaf42cbdffb6ee28c90ee7e5234f5352377f1ac8c074b1361f7287f36bdf52f64a38cda287e62dfc4516632011b19907b646d6e1ff7a12363c9901a65e72c45f8339ef4090241edfa8da8fc88f55ad5e37c1e4658dec8336debdc1a0b3dcf7aa348ffcffdfc2dc4b3580f7d4397c1ae7af64e9ebdc0597a805de8dfe9a81a916ffc74b0be9a9cdd48d84d95137116a0e3ddd11e94b8fc592b)
(br 112
(pk 8 38 0x755f8d3ff26a5517dda470a45329587b8c122ea2e1fc1f44d2e2d39becd2c5439e5bf57f79067307fb9957f0e0160cf77316bed5e87ef0240e15f7a32ff592fc2b653991abd2e1b43c1b4b8f08ef75b88d7b44c8eab189ef2ee31b835320ac739bec89bbefd06d24a1babd963f7dbdd1e0f5ed081ee7b597ded87693565d2e6c0183eb90ebf308d123615f57a3e977f9950c1855879196f3622bb415e5258de09214dc4cbfdfc0f4d4d2f9e1b11dec323aedb06e9749ba8512a6d0f06156126a7da1d5bb044a158995bcf579068d7b6191e0138302d225b26c11748675dbd560b07ec2046e737d9bd96c36fe1b04b1c845659)
(br 95
(pk 5 13 0xeac74316e8f37532cb3991d263f1ecfb9e0f)
(br 159
(pk 6 17 0x8cc8a498eba7fab03df51eb3229199f8320c334796dfef7bc34c66f49aa32c9bfef6e7a26462c8329b)
(br 105
(pk 7 31 0x15a0f4b73c498a42a4c62c74c94e574bb93063de794ca8e93997ff62dc7e1882b4b88374a8d744b6917bf78c30637249bc5babc2a144e6d50d99e9b4c95d1a2b74522d37ba79237b223ac857d4fb8716419)
(br 124
(pk 7 21 0x1d7186be7beecb23b8dce27a4dc6f5ac96d5e1f096f64939a5fbc15ca2d7d89fef89ba82a497b91c34f5c1689a5ca587bd8669e72b9cc43d657b26a75d07d491cb7e3d7b879acc3b4b)
(br 101
(pk 0 0 0x0)
(br 93
(pk 5 21 0x5330e0d1f368fc9ed2daa8d230ab92fb89351db59065ee2caf69b)
(br 137
(pk 5 13 0x18f84de0acd608960c8fcad2259955dd5cf)
(pk 9 37 0x283d9a870295c0457166ae158a88bd308d8146e6ea07610d473e3d5ecaadd038b7279bc1acc8688dbda3b1fe68ae8a4782cf92212b2cff7c19eeaf2915ceba58ba58b079c0f06bedd52eb5296f0942456bd259d55ee706b4bec2a1dcf61bd9f617caddea2e0b4b9cc5afb44dcf07b2867bc7613e7a047fdecd738ec664d489abfa8fc76522d4bbec83ef0fe228c95fce0d6097dc7ae5fc39112c81320f283566925843f468983dcf0a066598d015069707b9e8feba9a19895f43f20dcf07b8ce6874fbbafb1682f7d981926abf9b14c2907c2a0d12d87beac1707bec8ef6097bdf62c918ecbda1f55d5851aa6a6d66de2bd1e47b286dc7bd1a9b16f7e4f610293e7daa4545c43086eb91f5fde5f44efc4185ca6ea7d173f399063326a3b752361c46a32c14bf797ef60f4ce90147e537ec13796c1e199cc1a67b9e9920c143307b093537f785f31bd8df0e05b346d6815b573948dc8ee317405aa053d12ddd6dccf6a83ebf3e55a715aa266d47b2d8a470686660b9dd3a3dc6bf23e5ef0663647a5cdc3f5f834d89e9a846a79e14a6d2e142c7a29ef06b749b8b81428b548e5267afda54d71b9e15ea77b988f08ed26c3))))))))))))
(br 162
(br 143
(br 166
(pk 9 29 0x233bed5fe594a6992b91c7ee2cd2f8cc7638c816847ebd863467363b9c5fc2472de90957b1bad47ede4cc36a47e8fdcb2e71a66b5650429ec67e86eb594cc362ca5eacc48c6adbb35aa5b699b481876f11f70aac933b4ec11b4ace1a2522db8fef1cd56b1932d548b4dcc76835c602cac3a59a5b3c7adec2d247654bb9ca532ab16ec63198a6c04cf48a78fd2da45a5dc94c7e9f8ca7a9e9b1f8941a6e9cca7ed34c8ec318d7b1bb48a51b29ccbe8ce2ea20c65aebd97c4a0d62d8e6e9c5fa73c2c118cde4cfbcfd0e8116d5af47f53c3a8c5fd2cf6b0c6326795c93782b99d79e91c7fc657e69c6cf1e91b9cbf37c48ef48a3ea25a7635ec561d2f86cd66537b86d231abb6c2b5b47ae5c49991dfa1b18f4b34b97299ccc38f8add2c13d6395e866f0106919ba3f309edc5808fcc5a356817ab5e875485bb5572d4c66d01ef18e3c7b54b0c432356b9ec10133c3a7a6d5ad76a59861f3fa5b9b34ae2f6e681f013d62dbf9f2579974e14f0d861520f8758e3f9999e1b4d94de4a88a468a9e517f1c6e2931b7986970e86cd63bd483e3586ecda585)
(pk 9 35 0xa5dee39b6097c05f6cbce731de0ac14bbec377bce9b2fb9e7e8a5181b8e3b14bad481b2c7b9ccc4796c3ae20aaf55ccc634f5715d9e1ce6ce452360a435df330a9fac9b0c63ad1edef4c99e912b93d1f0a8c39b533920587b6b5364356397f47ee24f36bd520dd0cc163a6ae7b8fd8a7089ab9e8e01369d9f7a4b15786b817a48efb219b728c652fb6c8fcb17157b2af8712a5a5a240d1f0dc54be6c4fd731cc2061643714cdcf2fa957bec76ca3f210d0be145bad69b28fc90327bbdaa8f167108cf58ea66ecc05ef21159ac733f74b38a91583e392338b4afed4572f49e6cf3ad5c926cfc46893c99bde532b87ac6de4cd7d848e0d7d8ef62dc5375e7f56cb94f232fe90f43ed93e5ce4d48e5f8f8e2d282e2507cae6d1ca039bddef5f6462a27e9634b9b20656936b6161e48d8d5e67a6d3cc11bbecbe7aa968f9362a696ae7d5c8fca72e1b3eca66b02c232160f99e9e9967f48b4c8eef1fadfaf219b4364d4a960d37bec2a3594fc6181a64f9778d6c2e32363b311dfb7b))
(br 115
(br 139
(pk 6 16 0x2f66b1d83e832958201ad71954bdbd3053c6e3d38d3e447a564b91bda02573c8e5fa2341e5)
(br 165
(pk 6 27 0x651e3fdbdb6e2b1ad364df0c62e7556170d8bc7e31444f99986f96bc87a556092956a46e4b65cf0159a0cf4dec7)
(br 93
(pk 7 20 0x6eaf65238a5e508072f6723126b02ebc8e3b0110612de653ff7232028355b2abf9c6a9db9e2e8091d94dfbf92e699b8511c3a2f507ee6e3dbd8ba0297521e8dd7b1adc917413eed91ea18091cdea520c1f23809bcd352e7651ce08f405b7488e45d1db0462e1b2b7fc7422b)
(br 159
(pk 8 25 0xc214059b9a4374672824f48ec1559826b85830a4de47294999b8502396383509f66e221f35026e787f725b2e20957a5e662e9accd8c80506f32ad5ab4189ac2f0c49ac35b7a30c247c416b89ad1376c8ba1f063564e477ee3bc37610a437b9e984091aacde1de394b3348986b5a616f49bc04f48dc0d22db94a539facc73c31c3ad27806663d4cd6dc5855e66c1918a7d38b25c79955ea32914373935611c93c5d06e8c94ea13175b21f46ab3dd06de47133c10fe7cb7f4b91dce6f26a609aeab278baa405466b232370493dce5391d8247a6f60ddea66fe8c49e970eb9c46d957a66e789f07c58b1ee3b4837f7236923b9f295ea59b)
(pk 8 31 0x764ff06b33e8bf33279194a37578b5d2e476383ec5af614f193bd19433120b10f178243f8ba23c1238872e41c3b7f1075edfd93608ad8b668e46b35ccaaa1d00b735375fd43daa3333232aae4816527c90dbfa1d8bcdc8e0917446e1957269720c7f06b84832672e0b2aa226e91d8b0f89991a3d937c91ebc354d79993f9bfbeb4ffa96b40e02ea2ed2243a66958c4475af373c18e52e9b21af86168a6d5a76c1e3854715681f2aa5c3fb3f8bb843b0fea46e41a38d62fa31cb0423fea7d7983ce5382ba7d7b9c7e5390c56f627a6ba460a91b8e4a50adbc8eaf16bb1c1f62c08a73f5c92957b3127a976393c1647ee3f4f76f175827a9b07c1615ad8242a29cfde7149d9951d8b5ed2ec7ab)))))
(pk 9 32 0x657e86c612a8ee1d512b9cd320fccc3a523583243adacd8e531fb1ec59571f87c111fbb08a59e4b6439dbf43f8f4ca4447393bed4add323d49efc41f0594c998648335a11fbe630c7eb205333063ed6137100b691e0bdcc5a94de7e1b698dd0ab472db6aacde63598614db032de9e5582f9fc3865acbccc31bc3ffb2307c16fd1fb8e43a996c42144283dfc6f3f42e37bc93dc73616cfc15057993fdc7beaaae96058f74b30dc646fbbd8ae23e2cbe0c96d7bd20fc6c679e43356f87e6e23d5500fb80b9ba89ee7fa5811d36b20adb1fafa2949478fd99aad5a439728906a8f5596d332952e0a53841c3d34896d555a314db8d5e1a7a97294dedb4cd4cd647e91746cc0d2f9ac3dd2c83477b638999ae524ce1c174870dfabd82b4d55a4a58e722d8543229a787dd20b8b2b)))
(br 174
(br 96
(br 115
(br 106
(pk 7 18 0x3bea211285e82e0bc766a5c8884914584445b8be84e06a8728f47b66ed0eeea1f2dcd653f91f7b57e8377656a5b9c591574d1e2769a65b997099ced37f45be28b13e903e045a7a47659a138c3b223d3bec812599f3488cf153b8921393c6725bc3a93388f97759b4b1da449334828b2e9c2e216f3a7ea1502e0fec906f73b94b6484de3b9be5af)
(br 99
(pk 8 27 0x16a5220662d4d474b17f24cdcd3ced2816ccb39f7741f3a4dc19695f5a5ba9d4ac6e2d77a0a625a58a742025ebe58e1037bc621d905c93015a204eb82971a5ea6a29cec62cf9d2bf73d797fd887c1bdabab1da58acd37faa27d5124f4a67bc76b8935468db8a1d7514fce0ee0a656602271d86e85b2ef63964a8868ccd3e3761710f8d1d95098737e4a227639482f3e8ac76b5697ee218731469776c9e949853534a9c5bdfb9c590b705ee76115db477e25b29945bba0b80832977bacc540a89d5e3b25177b8c17d2a8bda2b3fb06e734a0f591169391)
(br 92
(pk 8 25 0x7530cfb168cadf4bb9cb7ef7a4171537bdc7d5edee9737acce50675873af7497498f73bd9a1108d9feba71f973ded95933b9bac76943e095e1392fa5dc7d7adbd6966761dc57c6a374ec2a64efffba4e4a4ca962716c93044213526f32b2bf42971a716bfbd860a139f734c3b9c526f26a1532be58b5ec85ee87c27b9bd8bc2a9705eb51db8ca6ccdce4909bd0649af65287ef0426e9d94a4f741f5d2c127fd22d3ee24c58ae959bba5f8dde30aacf9271f3a5c766f2fcdedb2f739ca55e975ed08856fad5b252e756b0b894b8557b579bfa88cfbb4bab9c99b79a457046f5ef4b183eec515b16b5638552e7f57bd2498ecdee756b6585a5a6a215fb9da559b1c15ea6f1db64b21f)
(pk 8 26 0xd11c9bf7eee96dee97724d2f73933ebde93794dfbbda5a1c9f27d7b458b721df4bd9d826a454e6e32a1206ee96ca716e797534c6a7f1f46e8d1d8faa7a88291f74489774acc199acdb4feea590ee891ae937b4bd28b6ca02b543516e97f696eae35f8e26d4b30bbab27a565330dde43a69d2bba7d6d21f52fda3ea457b2453e6e42d2a0d1baae9ed054998426edc1bf67dd8ac5a0c1d3d2cbba29999a5df3eb5159f4b34cd26349ba2c1ba4f8cf7870b29162dee6f01153dba5cc82a38c56fd33057dc99ee9ddd1051a3a40b07ac91a1bb0e9ab5a537b1d2e837bbab6e99b4b57))))
(br 83
(pk 7 26 0x24516c5fc57532d2b34ae731586cc482e7dd215c3c8ba7609890115d4cb5471284dc2a3b3982e2b75744aee4b486492619946e793ea3db2fb1593517f8b734d86c85c6932b5510a8517b9cf6d7b37b4b)
(br 122
(pk 7 25 0x324661c2a6f608341a2a5ffdb263775608adee2ce56a91f1a438d83e32865d519378b2c1d90e80d871641f6c875ee9ab8cee5703506774c92643a40d73711844fffd1d18f06c89cc56c1710e9b551d21bad89f7a84a1324e65ef8b03f7b)
(pk 9 32 0xac5af6d23b2f75e4d423c5afa5d1c5e50d89799b4bd126d2fbcd2f65f623f04178e522d224fbdcc5fe96c5f181a2a7d1273639b9c4ecafb718ed2ec99dda58604ccce3d26f6f7822d2a6c14fb4ce9647e2c9aba262c543e2a2d2cef6180a7cfaad5cb92d56ddfaf6737c80d67f1b9cd22274d80e54c83d8349b278b2a3a598b4d4c5f44d2f934f1855497fee71348ed7b7182ee48b5f163db8b026ae969b48ba21a5f1ccf65f657b99d11b00fb857a97e696e299056999c3824ccfa26977e190299e1b745a53e5eeea0afd2f9bf3483e1aea6683ea4492dce3327b40755c92fcb7726dcd81ffbc58936250e846d029df1ead59b0e344fb3c8fe2d1a1b12722e250e2c9f42a0c959945a509799b8d8afb266e6931f3aa3b62dc604c1281d2679578ed2ec56c9cfaff438e2d27a449a2449f128d20eb4729938b6ba29b127227d0abdc1957349b214aefb1b90f9bac83bd26991d8b715ae53f06bd9f28fbddd17dbacccbf775d1724a74c83456b9294fb65f6cdd2c2ad6522e36f))))
(br 84
(br 75
(pk 8 28 0x15a456d2b6c4a62d26d50eb5939832d2dde73b16fd34876347e964d2c3125df039de52c1d889322b5ee1cc5b3c716362c936d95ccf1f8c66d6c9d5b26d49bec36c6a7ea01c490d3ec90becc359b6c268fd34ee8bdac5e159052f15192f9255ffd034e9fc3f678521cc6d9249cc6f95c3ae159d2849e3aa3195dc67c63ef1c30a63888c687269d33aa5707e6588abf86c533c28296d949ba23f33da5fe8c7df16b31cc7bf579666614b5ed8b778b22a7d8acc71543a225b81d6362dce8d40e2ca2c5edfa8f1b)
(pk 9 35 0x116a8afdf6d37e88be2462fec938e23f8949948ff3110d826706af36b86d3e1f8f295eda68d1fb6cff2bf62fbc8f15051acfea0d49bdff26e92621379a6326ea221f02927d3b8c5fea479061f1fad4fbee65d910886667d48ab6fc4e07f142b5262de0f9e23599f38da891c9168da89a5ee567123a2330699b9c2b44a7c3b8e4190e2cad15631fb1f132c684ae4497d22d3128d7514782e1b77a7db68d22c9a9bdcf757d9cc3a2b62c2a190957b8708900a17eb8a64ad73779897db49068b05cde3591e196386c2a0a5936d1e6d72b8328777bdcc6c7568e5c53efb469162bd643fa6b4cc2af61ad8b93718861c36ef3e8348b12906bdb4cac2bd6425498fce6492f62afb20cb2dbb330c5eecc055f8766e8f1fbbcc75119ee66f5994889029de9329d93656d8fea2d5357fb197d84985312633fca3e6f7dcc9c9a31e6ccc7231cfa374b))
(br 78
(br 75
(pk 9 34 0x73f89f4f58ebf5ed06577451e029914bc599e151f39854590da7da4e28f6aba29f07cf90abbd863c857c41bb9745a4431a3f7e8327147c39332677e9719e05225ff441f23e99052b0def6398a95c7eb32977a374b1fa715edd120efd933cacdb6c702a16923d8634e4dfa696f53236f4b0c8e65999935316e8c68fd15a88ed334778919e492ff8eb26b23f40f9852caf2ca323b3887d8bf8ac04afd970d22573b5a63f77a642a21cb2424660c7e71bdcfa3ee24fef99c57b214380b65de1be52c49d98ad324d5ac855e6c26911fa3ee24ed70c280b1a1da4c59744ae8cb65c4a3e9169a647e15c591b110286ec986f911caf5cee790ed2995f0b7057717e4499977867f714bf62d3e2b3f51148a37a270c766d8c8d052caee72cc758c9379f1011eafc3a4a2f14b38f16ed2346faa3f7bcb370c1a93588a7c437b40e8b)
(br 89
(pk 8 33 0x1eec9b92c60249719eb1c0fc38dd3231c885463e734b0d0d6e69f36e056f4453291738e4cf02cd9330281c3a1af8924a7d564fa0d12b5942386c79a1bc681a426563458edef0ca333420a491582e24f50fe1d721577a7c8b47dc906dec420f8fd1e154d916144140a9ab8ddd18df43f9103f8e22e65de67a5d720d39964c14658a67ad5892926ae78750feeab21444214af8305c5322219971b1c08666c4fbaf7c97740eccd8ee333e3c358126df4e62506f9884fa9177bcd7b4cd1a0bf6db17b6341a4cc3)
(br 159
(pk 8 30 0x1aac591f630dd9e834889f63d3779e4378c894d9bd8c7c47e3f5dff64dbef6c374991f0c88be240c9ac633f51f1c8fd679350b31a3ced9b293015931a3e32778d8d626cdc328923d249999517ac89733cfe5c51bee81d9ad252ab20d3e895b601d67cc14697889345a224dbd40eb91288b7d33c76a071bb6e7933dfad642dc32db050f8dd82e79e83435ec96bd435b12025fb3c14b0a9312622fb18c166c67c7c637e937727d3dc94054dff4939902a227ebc8c6490c97fb6d66663dde595c41ba960b1df6149b393ead41a256d99e7ef997b4d43712948322ff3503e2c259b33c9b3f5d49fd8b24ca419cb1b51)
(pk 8 37 0x99bcc597d863cac122dce733b8749a86cfd4cf480bddcf17ca8816a288b45b6d2cc3127cf1d835eec9abd94bf360b9bc3702445cc5474b013ca6493053798e3e47b6b9b64da247e6f31c64630533cb21661e665f8c0d8ea88df14b999268f3b9e9e522636995c7efd05604b11d0b3de10e66678fd4cdfd4cb89449cc05a6ed0fd2b12bbd32d31f8d81b027eb4828df40e88bda69617669ef98157ef69cced798ff88eb7e44b55931b87c94875a6e4a5c76bdb197caef3756082e1bd20d3ccfc3f87778c619399866b1edd2d8b445ee0c82e67834bd534b0b3336bb26cf62da649a776502f3779a63661a4a7e0c831a6c66b798356dabc72e79261d011268b1271a65d2c2266deeaf77438ff2d2ca41969bbcc379a347e367a4d44de522f16e29f06ef72d6d9))))
(br 139
(pk 6 43 0x19525c4e6db4c926b263b1fbd7f469ddae29696b16e6347d366fa8834e76ae503895c4875cf3b9ec1933bd899fb54b35a69f03ac76605ef20dfa8d0d97b35883f68c767e62b)
(br 90
(pk 8 34 0x1eea58c1d1fa5f7680ab5fd22d664d5c4378e0ad51ba651ed39b47db6b346a49949a722fea0718c7492ad4fa320d06404fa4588d4ed18ef7517128fbedb65fa4a7c296349e2c7e8d8c70e14eb35cb6e6cd65faf67d40ee88fcdefb249350ad64d9652f64e4580f9a13641ac3a4dbb83ec59f58c1a4d56bee6aaf7d436fb2b8540245c3b8ce621d2db3d05064c32c8dd39bccfd06595ee7a1b69b8baa1db63f052b)
(br 159
(pk 8 28 0x26c63928fccf6d91efb8b32fd9dec48dd0e3f4b2c123e4492993161d653d438dd3204db32a2c6e1923cfd24baa65aae28d4cd0eb6b31c4c7a6759093335ecfaef69449e29b4cbec6ecd59a34293359a22ef22c45cd9355ec5935817cc7eb78c7a88b23f624fd694bdad93349aa130b252b7d8a6f0bdc4f1050a5dfb4c8b58de52eb46f9125100ad3bf7ba47acb0679874083a8b0fdc3c581f62e7c0a6b1d8b8a36fd564e7e1b1c3f1d4ca448b1386ede48f3cfd035d318903efebdbd9a41f9f9b6302881e2cec4819bd2ea46396b3641afb6393fb6d7244b4d7e6fef22d3e6d713f2d66332a2c890e935e241242e2df6b6b35ec40dfa07e3e93)
(pk 8 33 0x13794a42dc3d99a4c4cc2b19cc7735b28997348b1e8ebcc930624f0483e78c3024dc397efd06ef43b5a24c257b66137cf7bafca4171cf63449ec8c649cf824c8bc599ef3c71ad3e0abda6a386c5b6ecd637db2916bdbbcfd4cc06666cf2482a76a660a3d631fa59638c70543baa447652c60d62cc36a8c3625b79447e54591e3acd73e6c0b937d4a5668747895f60d6d9cda522fcc3f5e819c5c6ad8cd49933ca274e8b32b98fde6f35227608edff2e71ec7b28fc4a690ad54c9d716bd834c37d9cc83499835a05e7ad995bc71b158dcf7d9cdac98645c69320f91625468c77b73c8352737741afb6b261d98089f5958d7f0e46927b61162abdbf435c5912835dedb16f16f360bdcfd4cdf66f34e539e39662d855ed3532a4f1)))))))
(br 180
(br 84
(br 146
(pk 6 20 0x18b3f5534eabfe5fa48ed9333aaaa47a27446c73bf0fd8f5734f78369f1cb6c874c9a76a8ac8b1f9f4aeb699051578855dba3d3e15719cc5b82ed315a49dec327acc19)
(br 152
(pk 8 26 0xd646a2b8b0511782fa42b873ab128d0121eacdedb02ae7d21b57a4caf4cc3d9892060b9f287e9c99e96008a97cdfee06a94f79713322f6509b275f746b8f9e21294dee36922cea93fb08bd2db37a34a635b9ed6484934cf1c5ca14b854a50db8cde35a498b0af4b27b9835e962b7b924eeaf0d661b99f4937191e0af73eb8f78a74b1627a668d298b733c3687691caa235a104915a1cd6ef278fc2eb277a2c2913b1486af40cd45e8fb1835e9623552c6c5926618c3d522c366e3ee3efdbf)
(pk 9 34 0x2664994cde2b3ae96ef30dcec771893733f4c6733f42d936313e9445b6ab01117de0d4bb8c7e6f34807819bc1baaaf89dc492640c36efbf1acc58fdd2564b8aba4de147325df47e6ecc8377efbacc62d33a43d8d38b2d5cd261bc79ba3b1ae02e3068fc56f70da93497fa9fd0a5b693335a3c86ab445323b37436d522c1a253eb6c93694273564c429e53778d64ca2cdd069bdb62b1fba86463379167c8321b7b95db69948eb2245c5eee72189d56d5069cd1e6e29958ec36efd2c16e6429afd67330a913ce9614f4b4f032ea85b6cfe5f6914a3e428c893695367f2a97f1624c7ee24e62cbe4995da652d269d645b83249a918f0074b2d4be7d55f71273e752bbdda4d61b498338cc577fb3de1c18c52d666e9249441ad337423f15a44367d06b6327a664cf4b34b3f0dcafd385542d36963ff7bf34b1feb24cfec5598cd602525cd667d4831aebc2163970ad1a63e78364915f1835e96eaa66960bb631a2dde7e97f8e61a947112477ea425ff034bccc72e7a95b6757e86dde618d6459cd0e59fb926c5ec86e39598faa718b6cea53bf492fb068947ef794cc315)))
(br 96
(br 93
(pk 6 26 0x108dc37c14695c76eeb8daaeaacad38add383b4208ba70acd97f22996966ca4d8cfa7b4292499a99cdb6d64c3)
(br 75
(pk 8 26 0x389bf2b948dcbf731b66716e3294fa8f0643624ea804e64914ab1d2c24716932b0a8c3d23dd64c5cd8161cd94da1d131278b45852c339a1c61c686fccfbcd2dc5328d76bb49f522d377986c5aa8b20a8ddc6164e8a45c68d3705159b44fa4bfd2d324983d7036cb4efcdd09b2d215898b3427d699b0dca48e2b1daad2e04d8a57f4075989da592622f63b643d9ce2a9a9a5b38244dc70e24c9155026af719f456877513b48d78363)
(pk 9 36 0x419eb4b56b71774367d779bef74d855337450e24c7c8074b37ca52224e92fc553626667f68d1ea2dee7461c720ae8b37f590df5321c3224cb937d871e551a244e440acb4ca4818ec3daccd8a6489cd8ad334a245fd1913aaddd24c45e05ec8938302f4b22683ea6fe30561cc1e9deec63ea441c58c2cf4ab7e4dc19b3334c925ee6f835f661a940ec3dd26ec5488bf0b15a5137f195d5ef729ce38323a66994dba76cacd8cb21dd8d0ee2d329ba76c87b164aae74d8c61938e2d09f68f00a4c2b6c4ccc17b8aa7284762b23f1eeea658c18cdd334cbbded52beae46082c76f5132389d8b0231c883ded9de9336c93fb04ddfb1ba70d8aca6997da95b68fd64421a3d7de39c5f70e02aa8131d8ac5502db2bd261b77baa1c6bc19b624c2a328fbed365377a5dac95524fb24d864cd8b3d065eee65f9060abf44c8377c5a1c196b22b2aa6663d24cd7e2b054da0dde6cb1e96e7048df9bd8ded2bf858ed729763abc1a497539b6da5f661964375ca6dac94b26318586dde99069863dd224fec2b31c3a34e24dcc24cde0c923658f4b21d22d2aa2fd32c659e3cd)))
(br 90
(pk 8 30 0x26c02f0d1a0d57e8f224fd0666c93069378b0da7c035abc5b4b593c927f663a48d6842a7331662df69948b4da51adaa3f22de60a55b1892d979a19e508f5e699578348b3730da5a9424bed0813ec0a850ed2d546324f8c2a8ab8b5fbd2b31b4b4ca45c68f4f989e9f41a250124c1946aac1ab9cfd464c30abcc14bf0fd10f8bcda6a296bcd0a911e734cafad6f231f19240d512619c61a15bcc6e6c61bb4f345c4c4387b2155854623b78ceec69f7b43645809544adb1adf66183493b3316731ccddc61162ba41baa85349cdc637c1aa247ecd8556966a358ce6fbc72f885241ff52fb486c92374b835f673f3056cdb60c98659)
(br 165
(pk 7 22 0x126d27ae711e3719eb7a59a58e662fd06c7998dd1a574c854e6ef695518caa8b237cc49b0f4a7c4a99488ada6314da0ca530ca7249cdcf7db1f1629cc5d2e1c41c78061c34ef05716d650ef339c4c374194e67a647e1b77bcc4a2b0aae22b631559924e60d7d98659)
(br 93
(pk 8 27 0x49a8337468addfeedb0adfa49559117b642a898a5212c82b8e26605cc3ffb0b29b2915b4df41ac920caaca65d3c1b78fd355b23173f539a26fb458b62b49a14dba80a0388bdd394a5506463a13f6662b3abe9367e358562a1af4b14b13005fae6496b2db30c618548b4cd26226fdfbbf0ddd39258e992b9cca4b69177b5930d564fafb0ad26d2f9e18c633742e9c196385435a48adf64998624e26ef2d886349a86da585)
(br 75
(pk 9 30 0x21928bece6899e95d222cad4917edf87e2963b1b96b83217fa5ccf17f1fafa33c7e14bfd24d81666847da3e67ac97e916c854c333c7e89becfa5769214985977c6888cfb88a58ed823dd90f5da2cb898886a546b1831e6a6df617cc3d4cd720d42151b9267344d06296fc04bf678c53629691c580d2c9377e8d1f716e1a1cbe693d43fd9269f44d1602a4db27379a6d1e876966333f9e4cc8b22336310d9b3a592621e2cd9e789b8f8346906994bb1dcf18832c5a7d1a923f5ccac6ec52f90dd6fd8b608ec0b2aa4a32f37d8f5d7f26da4b72d48bc297a8691cbf2b1ecc9de5d06c9362cfd6d99e5777857370662c31a96fc54d29a816bfc7316d2dccfb15e0c9742d2732c93318f1631c1f3d490ba855f60d62c9ab1d2e81c1933d84dd1696d2022b2ba229918e6c3666eb2ef2a2634d8de3443e614c502c4e1c7b)
(br 66
(pk 8 22 0x14ba863eaf73eefd3601b357a94557d986ef24c6b49126637bb1f9e5fc3bedb31373567f2c4afe02c179aa2f7464aa5d39e4943f3884038e7e8937e591e637a135b169b832fcbf24d323b58e0da5886a57dacd13370b2ea49b55320c859630dbbd0e55d22fd8b2eb9e2cb9936803a35fd26637528098b899cc2b45b9c590de0c6224c6cdb96b7a62cfe9519b898c7665c988b77138a2c7f6666894aee4465ac05febbd113581b9aea288bbae2c126dccd14cc1884b244c6c0aef1658b2a306920150a3cfdc5b4b7998d0397517b3ca8f443662e5ae34109b8be26a6f7eb3296100ec7751bfede6713b2514c876cf3a2b30d82f4b9867ebdd7f1a317c5247f429ac2ce9439cd547b)
(pk 9 28 0xbef161492ef5cb4cdef31ba5d06d64c5884094a6f4cc43360b82d2e2b3ac1bf411cd6851ae9d8dce05ba868f7fb0ab9c5673520d64231ccd1a2e949b86c56e29b6c854e77e26d7f1300cccc6e700bd871ee91f6372490e669177837e629681ceebf1ac1f81715fa94c68d2366c1aefcc5cfa5824e9706731f77ef437fa8c65900afe1c04b1a1d7eb96b2f333dd3b6536e28d4243e91ec7e8c0fec1a2382b3abb7e5f85374a40a528b731856cf738c51a9bd2c7ea191341c393513543e902cc7a6635b4ccf021ec630a055526dfa89b65082b237f3c3171ef7fb1178ad3374e00c7a49cc63f30a537d2ed2bf7eb9dcfc731657488b74dbcda51ed2c1457b636e1ecc6968c8ad2e7eb4c8b639cd1273ea27a15694b598c44b9ec77106d073322da4568d0ab166f98b31b650acdce93))))))))
(br 96
(br 146
(pk 7 35 0x19a0f8574ba8dc69528e2f1b1d56b37279c848e589bdeec138de536c61b10b8d82ef05e4939963331383442a506ec6e387087637bb24d43db0822f35195795585ce67b69071e05f18faae31ccc27ef18e658e970aec507d330541bd37b6ec2555789c87a9241a05b6fb5c9aac3)
(br 198
(br 152
(pk 8 27 0xf4d75ec8e6f421eb1cd7523d1ec1a02e33a2e7629b4a4c5a4c8b0f63b3065c1ba46dd8e3dcec72d71394e0d3cb6c3d80949c51e93378f65ca647a2efc5ed4abdaa029137ff40bb7634f85649b1f16533168b1ec6469638fb6cdb0620f489316f17c44ec31de93fb23d2483246fc5645b55cc42159e9a6143dbef4864473d3680925193783419639cdf683f723f59029072ef718fbca6fb0e8eef5ce7920e457b24e963d117cefb15)
(br 182
(pk 6 23 0x1e40b7b4648b6b20d77b046e21bdb168dea319bb9237dc62b1c71ee37e293050a4c37d649fef15f1fa5e9cc9224c87ec3d42a669618870893db01)
(br 190
(pk 6 25 0xc68cb1c92373b4e697608d3fd6cb194a6b8f301c53de71550f65ef168f579cdce1b9a5578cc5e394debdc31deca6491ba5c1489c20dd8e6f75344e6afbf02fb06b6cc3)
(pk 9 33 0x62d098b49874aad65c647b9849a5e660b7537b4db6c9b05227966e969b01ae6f5f9e47ffea7cdb5e1d4cd8e0b02f4b71a6d197525d197571b548b1a66c2d9323eacd10f66f01770d705fbb183dbec5b5edd127f4cd3e7474a44fbd3694da305095a76c57bb4c7b10812fc8b4fc783d85f1646481a441652ebc647864bdbc899a1d64aa4182ba82d7b3cb4db69146e96c5a32e7568b5daab7dde7763a5f89baec4aee4b151e3b93538ad9b4f21d8c4fbbdb828f31d4e848329ed45b7d0866c5af12bdedd8abc2cbd893059dabd8af7d2c0f9fdbd9ef822f6858bb2ab2f7363cb6e7d48b04563b62dd6babca5aa57c7ea6dc1ec6eaf1cf1bf04d7fa9fe3a41bded8e7f66d8a36728bd8bc4c51baa8a5c98d3f1840f8d5e499357538f1cc5d929d82e9ce7374b8ec2e1b9d42e0b293bafd8e058cd2cc5a4dcde87b361198f7aaf0771eafd974e975b013926e2a86b1c37db3ba31cd93fb59013eb6de5324cc8f1bf12660536910766e8f4da2c630a7d157dab9244ed0e95414a7a64cf6daca101fe3e665f9b94c8b5ed8f84f7754900abf8c0d01731eaffed4a5f933711dfa473c59e5e9dfc647a9a4cdebd94ac3))))
(br 192
(br 152
(pk 7 23 0x10e9763abd7e5323d161b36b5939c358b25caf5fb19163763a110e9986fb20f6cef4c8dc8b62d262fd8d4a6699a93318e4a6c70a62d0e2a2669323b92c74bbedd5d1295ee0c8548b731cd5e5252bdc0bb65377bed2241f54390fce1d0ae966db4b49)
(pk 9 30 0x9199bab4d82dba13b9e4dee482c4cd0c19267508194ee482dcef71d9bc1e96244198f06a5dd5b724caefa02f4baf20f6c46667c605550dc830934794bac18150b44c1d938cade81b94bd464aa0af6ab59bd5e848e0b697ee15a0c161c418a78f23b8cdc83ea9757b52d56ad66fbf25c6e17636387a5cea9f666af1c82f2abbac77ba1c16d348b6dccd920e3c3463efd2ed649a83239869dd8e6f10fbf788ca3fbd1a6f69a5c15866967524ce60c98642c77bc7a988f46af58a0b3bb9c8e47dfabc1ac2e36380a9337c586e4cd8b2ac09a0d8b0da2db6b96b20a841a7b97f1fa597fd38c6de2458cae459f665c6c7035ccc35289322dee296ffec1dd2640737a5dfd2b5cad4ed16f545bbda613531bfa580ba5b6d823b37bdc2f738c5dae449f66615864696b6c291698d82be886dded2a7c62f68331e7966c18eaef669f5d169b1707c666fd81926614937d9bd1a1b4ba123f5930d249f052a5631a30eeaaf63df94db661a652ef7249cc54618724dd5b6ef249861fdb2157d93527))
(pk 9 28 0x1efc47f35740fe1f718de2dd5fddc4e790d81737ab6323b9b933730c5244985127bf88b76bcd9854c74e464dddd0e44b4b0e86cc3cd15fcee491587f22d5421492328b31b8d0ed2d3329c07126d37e49bab1a6ddeb959969ef605b9922a61bf331228fab5f7c67329a651fa60c98b2969b0c376b20cab4a6fb3998699a65e471b1babec2ba58c6d2aa74429c66b2c661c38c6d2894fa8f065acb167d85423186ff189d66fb4c919cd7b48f8e83510f1231d69c7de59cd82f11541647dfba94efb639267323e6c190530c85a59c98bdb34b896ef6a320a97f6130ea074d8a59c5b4ed7cd348ad22b3af631b74b06a0df9936a3cfa255f8acf939a4ce2218f36a6f16db18badfb23dc58662d36a69982a2fe2154077b5c49cdf60aaab6f4e89337179c123257378c5c7925322b4db6d1933d3329a0cd70d8debfef18645affec45a32192fef61508b6177a66196dafe1cc59163a77b17c66dbcb591c671c7e6bda5b0aabc7a478578cc43d8fc686fcd8282af2334c42af68778b19d40b334da34926d7de960c615d3c67313))))
(br 146
(pk 6 28 0x3aa1cf3c556fb43f3a69d3273249d5a7cce73f0691cbd80e9bbc02c32faa8a58f34850f71c1f57af6d948b4d3273779860a0d7dd9b6c8412c9b14b683)
(br 121
(pk 7 28 0x847db9b4b347e0a29425117f75656955a2b9714fa15ec71555f8094fc66ced936fb639cd26f5cf5f909f556f741ba99e3f6d80877b244d264cd1244f8c71b4c4e3c8b0c5c3ad2338e151c8935315ab6ef2a5b2642831bbd7f2279e15a147f1cb8d1a7696394db24e5f85b830a0b17cefd447c182d128f9077b0eaa7064e5ffba34aa1571a48936973e77de1)
(br 158
(pk 3 2 0x69656bf2b63)
(br 72
(pk 7 31 0x927dbd73ce5c6796a5986bf47c46b89cb89639377e7330dc751364544a227e61409924b6ad6291231d99666f6aae5c4cf693f5944b6e37d986ad12afd5455ef38c19b42f6c64982bb3132db1dbf9cd5a2741a3d36e28b226a6226ab4387c889d8dce64966ccc999338322cc6373f40a838f387c49849ce66d79854f408638222d35e7)
(br 66
(pk 8 22 0xaf9de65fec8ab5e310abce81ea2768e3550d97cc352b32108b636a8870e374cafda4c324c9231a113b8ef63588b18cad171977a34371ebd862832af118cdb1f712478523575e786ec3154362963948bbc148b2277bfb14c8b27e739c8b744a5a566530ab07de0c8d661a66e623caa29ccc9a9a5cc9b489f10d9cf9c4fb24189dcf30d2708e19b24f130d986c72491276cd88d5fb884f360a79aab1926db38e960e3cec6afd97f51a550f6fb4261bd)
(br 60
(pk 8 23 0x711cc7e31831c9c79e34b83ad22699a0dfa6c8a99e44c6c41a2d5431e240aa61cb0c31a2fcc22e320a0c98586d2c70c2a661d6318cb6fb56f3d5ac83e251f0abcc9ac78a5c187666622520dfafb30c83458ba41f53995fc499e30d4c5f0b1cf9e41dec2a9318b332f8d33330cfd24dc31885626ca22dc4a45bcc83e799e18a66364d5b40a619fa8cb1de649628146ca68981326ad9273ccc737ce109cc17e72f713129865efcc9355afe82815558e79fdbd)
(br 183
(pk 6 21 0x17b876907c16c98c58e736296dfa06666e7accd35529913d2c55d64c261d2b32aa44fd39a6cf58669f3e7)
(br 48
(pk 8 38 0x17e088b895cccdd50e49b8c7abc1629688bbd6c9a8e70986133e270bf48373e1a3eab628747177015aa888ddcf8399a3e4d5326215c686c8b10bd4b5872aa4cd06c7579867e95534eca2ef010db049a9e916da1edef641fa679e556926ad9533894915454e3e6216127e70150cd845df91e1116cccc098dd1ab4c62ca3c30106a7762bb5d5e14aa9a740e1c8e9862dcbe7a234f86348b1557b4c8aa3e7e85442e12a9e854f2da4c954638de22aa482b365ed367971697e7cf13)
(pk 9 34 0xfdbf0849369687053f76471a2d3649578ea8b3f5ee972fc446bb88fde18351246d03a344c8e81898690b33124144a9157f0c62888b744e0dcfd2d8e0ae0dcf1beb2b31b422657c4f2c5fda60b8bbc359912c602ba2c66b263a263f6307f44f4b744bf570af546e31e9998d5d2c93494895136b158e5b5982832cf8f12554a8913295b36b8dc85bf95634899c906364cb5924b4832d36d8fd4c55478c63f6accfbc71bac643a428fafdc5167bafcd35e4d5cf77dec05bf438ecde4d5327148b8c777b227ee4cca7d4bda2c93b21a6f68b7799e250686db67143bf41924c54d27ea35131bbbd7b6c924a6459388b116931ba6556c557a3e52b30ef0594a4dd18315cccaa18a9933491cb4a1db24d44e0c8551ae600fe999a1c1946c4c52c721b48af6ef139542a49599cd87879ce7638bdc4d8efd0ac2a6c3ccac3aeca2d1abf89a07e33cb6e56be297f4db1bd0f4ab7f16b))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2.result
