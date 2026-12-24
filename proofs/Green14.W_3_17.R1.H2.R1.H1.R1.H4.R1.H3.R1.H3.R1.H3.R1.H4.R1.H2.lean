import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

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

private def cellTable : Nat := 0x4001be0015d000cf3eafa1f67ce00165000df3e2f840022cf7bdd000b03daf61f27ae000db000a53d2f44000820002d0000f3caf2400074f1bc4799e180014400070efbbc781dd800179dc76e00108769d9800449d875e000ab000ec800791d474e001fd0001e8000cc0045600228739cd39ee6400404e5b94741c93a2e44003d0e3b8c749c53aae21d670cf3b847a9c18005fc00262001d7001088007b9bc6ecdeb75000e4372dc400388dbb6c6f9b537eda400166001766c9b1366d84001d6000ac6b9ad800514000a6001d100026352d41aa69e00044699a5356d24002a4d1b4500069342d01ac67cd7b3c7019d8005a40023e0009e66999336cc4002e20018a659958003d19464e000c46499132ec84001f6001ed000ee31ac640042e0001a629898000818861e00208619858008018460e0005a60981316c0400354bfafd0005f8001b97c5ecbeaf4639798002f4002f0bbaec5e17531eba400182001a1000432e2b81725be0004b000182dab6400092001ff000fd2d2b416a59cb5acd000402cab2400334b1ac5000612c2b016e57e0013d0004a2baae40037a001190003e2b2ac15a55e000ec559552b6aa15e54cb9aa4671518005b4001c4a7a9d0004d8006614c52ca6a950004580024400086001f2519458001814450ca3a8452141800381404fe000bb0004127a9e4002849da75000c22729c13e4dca4a6d000d38003f1344ce001c04c931800531304be0008d000038000040044495a544b1298000892849e00028499258007e12448e001ea489218006d92047e001e70002723a8e4003a48da344791925a8c40018c8ba2c4b9158004ec0026489a25000582228840019a0016a4390d21e8611442c9aa15000ac8006590841e001cd0004920a824000ea001c300033202801023fc819fd000d21fa7e1063ee00187000511f27c4001520017c3d8f51ee7a0fa3ce000f10008580078c0002a0022d000041da760ee3ae000363a8e91de7440041a00027001121ca72400018719c4398e11ce704000b06f9bc3c0dd1e26e4001ec6d9b5000798001c0d835e001ba358d580067400350699a4350d11b26840019e00163000348008540004865994330c980018c0043a0020a318c580081c0005461984310c1800158c02fc6397c320bd8001d8bc2ee0012e2e8b919a5c0ce2dc6796c3c8b52125a1502ce000a7000d88001e0b02bc5895d000dc8001a8ac2ae0006c2a8a9800398a829c5694d00077800500a428e001890007c142500a227c5293d000ca8002909c26e000890004c80076c0039c4b92c260951324a09a24e000a1000c9122484002cc4791c2488d13a464002f60018f000d98001f88821c4490c228858005d4002a841904210818008140005e0020e1f87d8000fc0000a0021f0010d0f23c400432000161d8750ee3a07a1cc3d8e41f0710fe384003e8378dd000c60da364000ba001f1000238000d06819c348cc1a8650d63240015c318c50005b0c2304003060008e1785d8002e40035a00120168590b62c05c15c2f8ac200551162a4001ae001721485180057c00322000550003909a2604e12e001561284909e2405011e001af0004b08a2240010a0014900086082200420fc2187d0008d8001903c0ee001df000fb800074000220000a0d835800880340ce0021300007062180320be002270000c05a1602e0ac1b8540e029072144003c01384d000ea04a1203a08e000c80882107a1004607e0016f0003d8006d01c06c0e835000d18002701805c0c82d0005a8003501404c0a825000c080072c0038c0781d0009201a0601002e0015a0280980032c001a00380c020050220201e00c298042c801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x80010400300000000000000000000000000000000, 0x8068000c00000000000000000000000000000000) ∧
    ClosedState 279 (0x8000010500300000000000000000000000000000000, 0x88068000c00000000000000000000000000000000) ∧
    ClosedState 279 (0x8000010400301000000000000000000000000000000, 0x88068100c00000000000000000000000000000000) ∧
    ClosedState 279 (0x8000010400300080000000000000000000000000000, 0x88068100c01000000000000000000000000000000) :=
⟨(br 162
(br 140
(br 126
(br 173
(pk 8 29 0x19b712f5052d5692cd244dd0badb2ffcd260f6bad45e51bb4a6ef250ddd4997e82bf88c281f0c2587946b57697e7684dfbaf7d74b4bf5f49644babf8962e7d1e685dd6535cfe1343c5642b2975ecbe02accbbb7f2e8ac95260ab5dd570d0cb7f8641488137f172fe2c41651fc95624b0fe13b295a2d0f7c3599bdf413adae4abbba50a093d83088c896dd1172c438c393f74ab9384e4f43d73d90f7c1723b687f5de0c4f3d04eb39a5857e21878c9db043a59386c2ba5abb9d2bf346ca27c9f8c05cf5144e5fb5c4a76e9818ac4516e9ef5932865f5aee826e20a2f741e7b1b8fedf0b)
(br 179
(pk 9 29 0xdf3b4b307d264feb10996fb2d6a588994ec5392fbc5c22e824ed873bd176686fa87669ceb70a9228d16df0ba4c9bfd44aae7b94961cab84987f319786b422dd3dc5fb6a1975d2ca2eb55ae501bc3855ef99565bbdb0bd36c3b3b7e54e29cbf2e89c5eab8c443ffbba689a02e9a44ed72a9961f26dba4a48a35aaae32f8ce10bae5ed8f6ff292d248f0e311bc87db5ca4797e65b149aedc3bc4b3aaeea3497bcc227d3976a5183609edb6987171d618d387369461282bb42326aa4ed1b3fc242f233b3fcbed72aedd3135d163b2fc623ac2718c79946c24c38db4b4cb76d69d4ab98a777f13dd4bef7e1ef073fbd5e4de9e4ca87be3915dd26e89ec8bf432ffbecd8f3be66d4e3978eee1102e44facdb7484a175c1b1b75cc4e15ffacf203e1b2fee109beb7976d26250a5fb7c6e270b0b537fbe1b5dc7bef063fc6dbaed0bb0e0bb5dfec39eed39b8eb3b62f260ba5895ecb385ccbe33de729ae831b928924d7f92de30e35886f05bb63177ac38362e1bb4e1287c1776c58241b4de69ca488cea650586d077f6b)
(br 191
(pk 8 23 0x337afe317b693417dc82dd9ee3f82ece76d1e23cacbb76eee2f0377f0c8c79a30b8fe5a85d05f73effa2c163889c7af29327aee12370991e190ba8cecf27bf54b52ccdae122c5de2126582d3921dfc6d0b653a86dee2f26d91ec5f33ccda621fd8ac391616f75fdadcbf782ace9ca4dbedaee128b78c2348dd48f0c9cbc4162f15afe17f0af8c518ff76eba5e4d1ad564edf8cd76286ff302edb21bcdfc2ff7d0c96d2096eb298ab6dc237091da2cbcb39d66f8db58d717ee85f7fbb9657f755b63b3298b7d3d3ccc557)
(pk 9 28 0x5909a97e3179acdd0b29c07ceb251fc3bd73c77735cbfdf2218bba45771fd05be4e6f893c64d8604efb48b9234de419e205ee857063117aee78ca48bd2d5b63101f5ffcc5d5aa31dbdd8285feee837882d650deeb6c6dbffe247ae7a416e8acbf88f9bd8ff43179312d04f7df7fa1a78a7107ae4d48de247987f318994fd0f05864d62e3d34e82ba4dc5dc623b175fc32b2f13742de332b9655c1fe409306f7ff7d6be35875dd793ebfd26f1b37dc6d191957a358a347dfde679c33c66dbb8db0716317c63752c3c7a1225ef8f1f9b28a6f19edb4f325b34161936bacf1b4e4153c55cf1df2583cdc82a197b162ae3d3f77cba17931e66b78c6c9e3884d23769e627f94e11eed6388642e8e24a923a997dc162f1245f7146c2e130ca8cf188b7d7c1706e3653f9a4c9e824b0997c1e69311ae0c478628b8876b83d05dd1ebc8dfdc2686b2193b721e7ba6518a4dca0c7a5f1fd16b3bfd7f85))))
(br 166
(br 188
(pk 8 28 0xdc4db15f46f310c5d5ca71d9d260dec52596d83e03e9ecd08c4ff7a38bb40b64618c11fe4fadb37c3866c626e5256db74f629a3d323fcdc7a1d15d484702bd1edb432b1463266d5d394901121593d77195297e0b7facde211d796eb7d04cd848cbdb66c58b1210d66bc4379342d1d24dc5c3a9c6191356df78a7b530e712598c4eabea293ef7f3c98725a4ca4bccc945b2f8c534584aca310dd4efe31e6ec997a6d2ced3bc8cbbe61fc6969f42fd1c6202444f9d2ef4c5febeafe538a73f90b7d8a3620bfc85770653f16e6f3497a1b18bccdd78dfef775b5d2d3fcdd0cbbb75da72f76ba1a789603eb37a599d63f816f1bebdd8778c886542d710f561c9f6297f990f063d57d17697c41dff41799d4645393f7f11e5a21cc54f1c82dd60671d27c591fdc6fa7f8c128b6d63)
(br 173
(pk 8 27 0xd0db75d2c5d7269e71693938db14352d2c23f9eec453978ab90e6bbab8bead8deeccb145a3378649f1ffb65f40d9794edf1393faee91fd166675037f5d7b3ad4b3786dd9a2d798bfbd06664625b60f3d2fa45beb3a2d260df8c292624fdd3be18135c1bbeb14a4ac88c1b1c96dce507aee371bfe9124b5ecd2605941b0d41afcd73684a0c6eecc38c5f870979941ad424eb178a48149977a96ac82c581eccd9c3fa7904cca8ddebeb26a4fa8e4460dafddec3f68be8da09778327837de8b78dd6fe390b)
(br 216
(pk 7 30 0x1286eeba0cca0ff14583683b209633149dc8e6465dcbd673c7f49e667dec5da82fac66f7492ab27d3951686f77a2f3acdfb75671fd873294e4d13b32a634963e2655dd6a968082d1886c7364f76361e0a1e46cabf4a462f2ab23b7c91b1a2ca653bb49a4f590b2fc5fff0c8bf7f)
(br 179
(pk 8 30 0xf113a9a2d1126807d16b141b6fd5745916bb7e35886f61c828b571b3ac3afd019192306d7efd6505b55dfa3696bbd45bb6b161ff94f322c1b4df991bff8be53b32c558b0e1bd36d3579229edba6582bf552417fcdab517b0e3fa46ef42345a5f875e2a48c5d733231ff63105473c7873ac053c7ff88bc7f5aba9fabf7d64d530313a72b149ec394c0ec60c632578dd42c5b6c555c9bc9eff61dde2f1fdd4cc8d8a4f4bbd3aafb4fd74c9855c16234b30de8361d05292b6de3bf8d3855f5ddb22c9d1c1c67bfd20a966d13dd691916f192cc6655e916b6ffcc3c98d38ad06657945a4cdced2ce4948d6c1bc8c7453ad5daef30faf92c9a75874b64b7ff7)
(pk 8 33 0x4197c6675d6201f1bf94110f328d9aeeab2ee4d8b46be654935fbd3acf311a4c78f5c270ff70cb99b25b6cc98831d78247d7753aade34b5056a1bc66918923893416a4c0558f0d9d6ef423ed0c89cb994158c1883aec6e43326306221192937fcbf11ece7b8583a6d07b8eaf055b6a60b0eef9d696a0a1ebad41a4c5ed911b3ac07fc60248e4c241d8b3b6b60bc57ae7aab96df5166fcc967798db296d874324d6ac376545ff894ff8b41632ce1570b7998c945ea71ad564ca6d4de3346d2c043a8b1b8645bb6d26c398bb7bc830ab8a7aedd3dbfcf74b10e661bd056acb675acde0b4c6474b4621202ac7bcca9198469bc7118fb7bde3bf9fe0ad8711c3fdc63ae6bddd6a7fc99eebf01375177f0c9de163889679949f680b6fe2341bbd4f)))))
(br 171
(pk 9 28 0xe4729e0f5ca02e2cebc713e889eecd085b6363b47c296808f5e33bc76375dc17fe1ba1f8e518fef327ca659ef10817babb88474c40b631bf17b91a35cbe4863f93eba2e94eea7a01968e7e30c5bbfe2678de6a48870ea9062cd2f16c74b294666290898b75e52477c10dc755e3d16d9ba7dbaf3318cde2eb8730f7703a8182c3c1da9bf8425b17a5bc270e3aa544efff01f012f47af1b0e4426b63d26f77a8548c246ebf8862c9f62876da759164fae9ff2d78c47632fa5e03efb74e45bfcc643eef4be2b578394da02dff23b947a47511d22cda667f8e56c5f5227d8e8644f1b3951e6c71359ca31fc71117f98d6273830ec4f1e8ef14311d78cdd0f03c7ae59ccfe83147fe374b78afd252c4fe3b797fddcdd7f9d6107ebc10e1c8b1d23d2a8a0de207f8d3e6ebc8f49f5dbbd8c63861139f31e3dd2bd8dcde864b4084b0e0db1d1b9162b078c50d6c0fc521ff8a6d20e9cbc69f0096c8c117)
(br 177
(pk 5 20 0x3fffd61177686cba3bb13fd3c5eb4906ff4ffad1b8761b7318fc4eaca6d27cf15fba57f)
(br 181
(br 111
(pk 8 25 0xa9ede5ae22760e67654b75a0f2787727ee1a119efc213172889d8b893f731e289175866ad69c042236115fcc4ad45af42f3b6310d8761d8d912f50a17c2d652ab5fd646bdd04f629ee97f2589cca221a31e0b97a4c9e5e80c5862798b51633c87845729283d267347f5cb28f92d36bc0dac84c2d3dd34c65271c163db91836a58e11c5b7c4e02968303a276dcc170168cf60af939b7c3cf23bd71d)
(pk 9 27 0x2e50ca455919deea47745a4cacc49c8d4c84ba6e5f231eb808c445bbfb6b62d84a88dc048a656bd79de8456ad84a4d45a318fc626acafe0242934f2cebf92cd190917db2ce624d47c36c71a35c409170a2dd4917e3108907ee8dd57ab4e7dc242a6237708f703e310ec7207de372c963b83b8bf70795e31c7dd4711cbcef6b90f85cd98c45be1768dfc80d473d9c843f907d78fe4f92d8ef1bbdbeca02cd16311dddb1fd44dd653aa8afc71b7cedb43b1463b19fb8bdc23dd1793698f374ca0f2f8ae0f8662abd0b27d3142bc75e13ba4b3295af2bf507c5f83c4657a98dd0f79ed8620f4a77ba62d2e87098acaa41e6eb2d793e760b3376bcbc62ee89c38c63d0431e623b6d2a4f3e3df0ec1e2fc775e82ad7b1b031dd42975231b5102078ab8466c5411710f2e89b8a36cab1755591564048b5b3db7c7f32a1223d879aff191288e808dc9e432d))
(br 106
(pk 9 23 0xf334a4601f6eb2d94bf0ab8df8d648f4584f055109dd632a111c5c2bc5e92475aff289e2ff0ba8e1fb66b97e05a2ac3bccda10d38d7aadc52fa07c2e27dd6623a5573ab8cc55da17197c69181384169d602f39ca1876d22d74a131328c5edf8c1b5fa88cb394651c60af0e653d19436042f4d5c247a1718f2380ef9996ddd17bcc9a6bfba2cd7ed9a50c0d9897c56b2ea65433acd24e96884097ea222dedb5c8eb5512fdd2ea6fcaeb0132f8c4202b57b8ade3753d55c6932a1bdcf7ed8d20517fe35c6deee238478da35aaa558f08c62ab959c62eed4761f3e53dceb43517f9d563348ddaccd69b41748c0882f0d9bcf77685c0f9ef8ac38de5a97d538c3437f71b27bb42a46ff71711e6929181589c6e7b2fcfbee38c54ee97ed718b68318f86bc89c9e7b31e03eee8e32475bee9a484bb4f4e5b3918f8b2a6883634adb749a8f11c7576d348c79a34589d45fe54be5071aa6b6728b89aeda7b5dde463cd27d7f856254417653463d2b436b60b98952ce2f0df086e93a39a31eb5dfe4b3868c306d1b593915a71a72a1813b)
(pk 8 33 0xa92595316adb893fdc36cd18d3ad89e4b29b1c36da4a9b397f1276cc78ca3bdf2fe9e3d79a83e68c4e1c65366dfb86e9a7a76392c25050dbc38d3fca0d17791b0e3df7932ce34b2d321b95aca16a5a2db8455e66279a6d8257a5fca91657d87de662335b6e13b7230dd958eead23d3b4661f9697d5eab49b636498d18d811fa5e808d09ebdbb8cc3b199b977d8f35d14bfc1269ee18bba0b5cd568b4a34d56253936fa4b45936c1686bcc8637ab54cae54b405acbc2c5a20718bbea147af17b99405230d2e5d71a3c38872475242cb496d11d288742aa931647163489247d41d1b28cb49e0ec363)))))))
(br 143
(br 151
(br 125
(br 169
(pk 7 23 0x3a8ee4e180a14072a3766425047ac4f82373984662129891368e4b7be390d44e4ab45acca59ee82cc37fe0599cc31fd9b6d8113bfff31a7c6013974d10ffdb076e6172ab9629fe277094ed5655ebee433962bbc7f36b750adf1b89c62229305ffd9f)
(pk 9 35 0x485ee6189ce6ed0ed23696f866a643dd78ca35507dcfac2d3c62304fee76d53dfeb74e649abdece17a6acab05aa706f1433e87eec3ebe9566afacb0b36c675d8cc16ff9d436e94348d35556b102d77acc9495f46667d169559d44cd9d62d85d2c38bd762e37e1706f373c751b1d9fc55ea758fedf678cd76730d9c898e4e6be0ec6fdc9f45367d459e78c35a5da7b898463dd6f150444ea2e7b85d58faa03de0bc44ecc555c3782f5426df31068dc947f3ac621f4cd3e48c39864aef40e2cd2cd16bdc5e1bdeaebe9efdeb1551997dd253b3f84c50db567ade347cf7071bbbd0ccf4f928677227f7cffbb5889f03db15777a12c394deee167bfcaad625f06f15ac014a25090d44a07c6df7ea155e2729d04be78deb08ea6a26e7578c5fba0efa80aaff8761bd557117e78abd4362e29bc69ff31be333ebfccc98bb63f836c53979af8e6c42639173173cb388a6a313680a1b0e1baa679352aefd7f8d98bee87ba0fa4a02cf4109aae312f0aa7645368bc7f7be29fe6675a6a86df5390cf7074f95))
(br 120
(pk 7 18 0x412a48fa55f5564e8af3f0cfd4b21ae50d50497be398912e1f0aceb053c47d28077db4839e2567a0ee90dd59f2d20b759e338b374ca6912c12693dbe5397c880587f56039948a4a2b28cab97d2d3691c070928c5ce6cf116693deb)
(pk 9 36 0x1ba9dccd994c7733efd13ba52cd1651a3e7fc3159fe945bbb2ed348fb911fbe16dcbaba5a6b09c2d0cbcc45351541aad2fc506cac1b9a8349c376d250bd34abee08c7e186e9f3dc47c9c5eb653b91c8e5cf7ca88e39a2826d4d4662f27c0eeb0a33905b1f024096d16cd03bb50ccfaae28cd5c72cd8649bba7786b0e82809bf038e21182e36e119bcd354b5991786563d4ea5499a5a9a82f04d6f33aff88c185466dd6fba9d5bae4eb1302ef15cd0615d7294cebbea460bf56eab7dd9a1bd5423014b5e66b0ce782dbac4ec570bb333e4603a8c9fb8cfd9c230481f327b8988bfc0430fdec566b323899f737523c5b7211d52d59e2b09b7c5462228661d6748e4c05fe6e076c3891882d11014d42324eadf46d626b22d58a6a67d5454e7cc727319066b113aa9d5cda75a18adf6ae229ab3ce7d9a366fd1613835f0071b18aca51bb62ee942bbdd99d774dd72759687762312ed573fd7c48249d9a2f913dcff8f8656aea1a4bffe55d0633618f328ce1bfb0d0a247f9a712cd4291ceb11ad11f1b2b06eaad81b1dbb3779bd336753706d1f2fdc5d2968c92717d03037d9d684fba38a46e1359d9f98bc491c3211e7bb5eb)))
(br 126
(br 125
(pk 9 28 0x554b433891541c275b21aae1ffb64313263721db6f1946c51e3aa3b199c913c70453bdc4e2b5f5d46e7286b8bc62aada3845157f19b49550441aa84c4553942a6708b754d2d61fd8aecc23068d8c5ab3582d09aed62bf8bca63737a22533d4f733ff3dc5b2aff84a15e311338cc6b72bf90c451c27062a8d9caec9e48e15e30f2c98a342e75afe593b0ce0967a887b6bb7f80e55d0cb6720d869463747f71e34747f7882a6aa11d6c9f3c126d5b61581d0477ba1f4dcd27ea143c53ff1073dfe6b23cce0bb3d1c725383dc26b2387d3b34bfc88370609d51f594e1233226483dfacff1f99545533c377ada1846524e6f35fdc2ea55dde6ccfe72bb07731270ce476d06285366ad33aeddef31dd65d57f39211381c483112bfa98130fc63b7fe6e038c4acaa37227d6c555111884f231c42301fcd7f3e8bb721b097f87885658ad60911d6f3caa0d6686fdb1fc26f71b835f)
(br 120
(pk 7 25 0x97db03f759a5f81bbf9102597c906be56c7c14ebff221cd3b69db2aa0e183ff4ed836ff5c84b179310efe17417e887dc82b917a3e6d8b3f47b9a74b459c8487a784bbfa5afd66e79a5713284705e6170cbbd6d909db53393f619159a094a9683644ad8b22c56bd03dd615b68273ccf9307)
(br 117
(pk 7 24 0x3bc3bef5fcaadd4871455d35066b12efbee19748495f315fe23137b4ece2cd8f38a460ee2c5c48620b89dfa1b2591fdc32b2b67997c2340cf71397c2e2e227cc32ed4191dfab2e45b45d5)
(pk 9 29 0x2e2250dfac32beb145e2467077792c4e73e5180e270d8e45e42914d9af5d40e76e1a5a4a1e07a9c1acd824ace973e848b0483dd9d986d235dd68845307220683d160e5c6ff648b0d8881687c7c47c2ee5ac276d06c2707aec67419acebde6f44d5194d54eb767effe246f3358649ffeef0d2ae72078c7afe2723c8b0c44672104d929aa80fff29aaa4c86148ed2108c43527ba139f5c591d877e8fe4a3bba94eb21e092b1cb58d71f36e68ab8d2850f29acf90683437ee7239fd7906c6f41bedb4a2cc5ecc7d6debb70c6ae7312c7cc52147d0ae43c0d72e7ca31ee1ed62f447697919ca3bb0ecd3d6ad89656908d220c1d526720ffc6c426219c4634a79b1e96349ac3d267bdd8912ea81883bc83c4e68a3531ee67435b45c1024fe50f293eeb2eae12183ea83771027feb4ef55c5b310346db4ef8b2ab58bf427b83dd4626e2ff34177ee36389d64f34b3456eb8708fc3ef158c487c2b2ab91ff310879de8379b5475b4e19072a8346c32233fcb64476c1b0f29bf51f28c1cd6b388dfc16da49d0c278f84621ddb109ac337696b9066b104fdb5b798dc446c34a37b9d67ff667bb9afe721383214bf0360ff7ff08d1686bff95f))))
(br 166
(pk 8 27 0x95b6697db3bbd08de6cc92afeb885cb6aa830d6298a2ef2ef27768cc4380aa40f1ceea52ab3e5fafe842fb851762dd2fddabfc11cb327597e1716c3d055ffdc01ccafaef5542317bb4e5c267cbf0bbcd7f03fdc72174b1f3841e395f33eaa3325df4b4a603766fef7374096dda67c2f9e0356c66f329bbc6d161191faabfbb5c219178a6f7c5256e9342ffe1be955e0c41e16a3eaf1f5fa866e67d354b4d24f72666a94e2ab2f317fc33bf95469fe821727fb836720db039e5567d93fc1f0634b755445238781e95be665a717dd6f720ffc310ba0dee34fdcf5bd7)
(br 171
(pk 8 23 0xbd785bef23e1a0caa0723ca6bb6ebab914e5e07ba97dbe866d4190c17af7561d7673569b4be830782252699b1fdbed584a18bdc21356bcca758afe83ff157a495baeb643704d9157bde6c56f84fabc65564f94d06739e2d89aafe7ba934eaa71fcbfef8beab0cefe93699f64b29f2aa50a3ea5e2517b92a1e02eac55d8a7046ee17669198a07f5dd377c9d77c036266c5dad29cbe013a9558b856c0bf528dd2750741bb3178fe53ac53cbb13bbc44a7790bafedd1794d064fbac173ebc5726ee7a1)
(br 186
(br 111
(pk 8 31 0x2f959357beb0d59c4e82ed42a199b17f5de45e4d25bcc44df6785e0e8247e1934c97b92622d221ef9a5299e8286df6bb366b97c0ecf59c9af7a211f4ca5f508fa59a9846538557fa934bb4b3266a66439954123d99bb24e8896b62c735f61ff73242eed4292d8a29cc47106d262f4c5e50a8f06c8a2cf7a218e64d380944bf6728c274d4716658b5e75130371f737b157653b5cbc694d117d50a22023fbb58a0b42631510bad48f1c535268bfbc5f7b81c035e2f8d9462dbe547bc7c2b4462d7cf5b19faef333d4c968b26ee8360701665e6131c44516eb0657bcd9941808b622864a37bd46c327de2c9a05fdd2c4fdf1ee96df459351e7997836230f)
(br 106
(pk 9 27 0x4a8955e830b8bc848f2cb280b0ead34c306d2d8234ebb462b60e289604636fac4386ad6cd3201e235959c9bc6c5e2ac3bb4722aeafd40f03f34a68b10e2f238e3f180305bb20b452300e6478d671b5dbb59a91b32ba1f4628864c87928d9465d21b9823721accf8d7682a46491debe69299466fddaa2f333eb50b91e4ab2ea0f91d75c4be3df00b3534933e8b124a4bc83d45d560a8394917a19a3199075d51795e81b0706ca94948c9e2f016652d2591d67793b047f378d9f5b95aa599af0507847aef4857ccaf43b235c6d099a439345d0e32983d0c36c4768cbd06f0e822ed69351685270af5d474593cca4d189d86515f8d0d232597a045d01ccee8d71b5f5da4d33e2f4d25233e50bdd24794e30d29cab84769417959bd5afaca717a3c0fdf3e22af4eab1b0ed46cd5d3c8c59a34eb99f2a2fc4f165f59925a1428ba9e13abdde4a9ca9a4a0ddabe85d23269491559d0c850a4f0227d15b)
(pk 8 25 0x6f5be6237adf035753c710bc98ce8b258719261e6bbd389ed3bb56c8b3aeff8c3167dd89ecc9be339d5cc5e64fa0af1a994d24a6969a7458391f6d096e68ba21cd3e47a0d6717b5cbe53792bcc5becf2599f16ea25ee85e1e033d6a4d6cc45ba943790c77c9a4aeadd0791f4b4b46cec34f45ba270bb5d992f92cf4e2cbaae2c465681e141241cea551f19c5e86ef3b5f5395da1359c2ef03507c7148c2bad863ba47f3236c5b7c3392bf56747d9e2f21756e94dbe868bf18da691519cdd3124fc6c933e881)))
(pk 9 30 0x2fe6696c6d7c369a356abc8e968dba45e272a688c43e937e6952ff8705647018f9b81acd2784617179f454a618c116cee1fcd34421310b95ace15c3d716c072a8fb3e25095714273d7df0be5fd0897a895cb5c1caf4ab06f141bc3ace2f346329b99f36897904e21317089923d2cc5ee95975d714c93bcaa576245ff5d64313b7917f988e532566935c856962af161ca680b2827d787ba0ae3f846e106c3792cf1453ead63ee189eeca02ed99f08c26af1a7521957bf9859fcdbd692a52c0db9839c8e4ceae1bb467602a64bd23f6d8edeb9b5d696b0e36b54366d8599aadab5881d161a11d48883bf71bb3efe5708ca156ffa936c1b0b4371fdc2f24b1381d16650dc4dfc8b57f679881c6c3e75b8423459b9d48f9af81a360d9cdd57de51617478b6e105a1749bcc94345f7bf523daf448f8ccbc62fba6ff8bf0bc8e2675d2d03ac9d56761cd193c725f57ac8d97fe11a39697fa2ca05bda25173abcd6708c9e176fb3fe3))))))
(br 137
(br 175
(br 141
(pk 6 26 0x21cd5f24bbd3541b964d54839926d5d1621ad06c468213c1deccda88cde31134aa85281236f71a0791c626d05a8afe1a371d18c3a965102bb)
(pk 9 26 0x19e054f70ccb0ca143a3dafea9e46abb2a8781fab278e4dc8b3182e6f78ceb0797ce6c71397eb15ffc8e58e3ad717fee7902a927836f61a162566b5d1f2781e25eec706fc686c642356e149afef75db351f549162c8ed74312bd952c604bda2d0c1e9e0673c34c45f98c9cf26e007c9ed28eb580d0c46c838eef0b26d94977abf79bdd9efade2ccb85067274b32c547c54a30daecf010662d0a579390dec2ad70f066ed2754841c6bb326b93d96d627318d7e31d9ee348abf9740e8551638a9e9cb1946c1b1586f185f198d8c58c3d43bf8a30f843dbb2c4c633036c6bfee3c636a18d4f6ca34744f1c58c4829a0d6bc6345a9486435118a2e08398e63bb14e659149a724a7a57a8a1862940e3dd7aa0e44e310963428da2d45061dd50a83b1c1bf75fdc225af0b0a7414be9e87b522507aa55fac5faa535233c858f20ab7d61acc8f3f57c6b548c622b805ecf1a59747bb6c03d5bb4206909e9b8850caf05a692c9505f5a4674b18947acc97a87ee1e1e848c6c8eb52fce501516b18328cdcb1aefa4cd666abc8317371246791b70b338a31c59ec1fcbff1adb5d8c47a846642d374184e0b2fc7a1ebf8f7eed6358c91))
(br 105
(pk 8 33 0x1352bc9a2bc885e38542d09bcd7f18e0c48f1c74e6e9038f4c605cd45693f745abb2fcab54e9c3fc1916071d4b30742d08c05e6bf8b905c9bf0f5082e27a0c56bf80b144bd28505be3f8a8841cc69a854819071c74e4643462a20632830ff8e3abcf9d245d245fd2a468286c5684df896bc4a8379aed6711b53303273e303244f5160257839717b7e816c6f21d5e842af19690bd05cf509c87be472c627b4817351cc13c7ae391d6b2a5556da4c96856b8d735458499a0e31e38cc3a2f90bdafe2a1372dbf0c0704c3717d577370a889cf73f915fcafeab112692c91a6f0d456845e85bf4862e19956fa6ac50c827cf243d31a18cc22d76b6f98e32f21df1)
(br 98
(pk 9 28 0x7a57bdc562736dd80bc87bbfde00ef858572d4580f2603b24d2188f5acf23a2183a98a79ea201c6c0bdf67ba4846b535c11094c0426e4bc87504d6cf193a425b8a36410b2a830c856c40b8def80edd95ef0108c0600f784c6c773d2ab0c6d4a71ad09b4b6e18d7e401fd6b1109ad07ae8b299aee926a2e08440a0067a531d3bc3abe7bd10c8227a763bdacca86531da8e787602defd70b720741b393ae0e32e7a2c0406727c92cbf02cac8644075f1266525708386d8a9186a4d0597e3115b3ce5be84018c90ce4cacc82684360199661cca3472b6d7d15ad4be3b5fc8557419eb98664f5c934f7952349e808ca3d26f6dc9579b4e4c3458da44062b1dfdb05d973cccafa724f36b921d7d682623b01c563d192f9ae539c8edc94588915f5a3e5f20afc2c55deed735)
(br 183
(pk 0 0 0x0)
(br 91
(br 203
(pk 8 21 0x35cf278fdc56af3360774910996a325d1afde109e8c856f309ad6a95a367bb5f1c223d6b9e73c3ae4f184ba60832d2770f60c341ed53d82cda4b77acf15874d2ca0efe3328fec70d41a464d45836895a243a5d3dad426bf104cfd7459a42643561817072137e130c82c2b7b3361af2b5e483b7de323a4c7a8281bef871cf4ace02b13ccc3a6b61638eeb5588db923c7ee073da3c0735c6c8f0d5e5123c7423c5c9a3dcf2a89643feeef20b91ca3c2c3203)
(pk 9 35 0x20c68d521ffdcaacd565d08c04cd937bcf6f25aba4d9ef1bf5ab2170f86255c1c96023a4aae8559b2fb8e3678daf06167bb4a5982e7a1e8c9eef18981b77910eb3df5a59864d2d701091ec8c8fbeb09ac5045842d960d8f6540508d05768ec01a3e3d2684fbd236650e5a0dbbde36650549ace6963a184f967bf984d059d8cde0b4df8fe6902c75d25e6b3a18462142c6c0426e5a0efe1ec5dbe0bb1874d29660bebafef30cb32c7e49ee23c2064ada96a2acc96bee2ae0bef3b655c0edf434d0d8778d914301d715769089e8ca870684058db58653184d2334a15452cf211120ae54cf82135d85a11a91ee3a73d79a0c77a466d113b1918fbd0630bef1ae0a9abcc26835ad88d70c071ee0e7696b34274d430ea468f844f46d32a1a0bd96aa49ac0432098306c172ad7293e301b9))
(pk 7 20 0x17643a9459ae0e32e7ac4cf9690d9fd23301a0cbe421247afb5c3a650b92d44161a2f8145a0f2478e095864e481d740925a889e0b7de3f25f84f1a65a5a0b576c50c9c8ee83213d))))))
(br 158
(br 141
(pk 9 27 0x273a839ec072148de44702d933b3e159bdfe0b3d8f71bc32eb01f778f4e05355b5f2a89d344307387f94f69a86da5afd1b1ed287585aa8e62be50c7593d9a75aa4b42a2c045b918887f2aaf05897ca13a8b53ad088ab62691817e5fa05d7bfca70b4868f16dd5622a327ab84245d7e6218205ba5d50e6a1e1ede516ef1891e194182d6c0445fe4d3692baef8eb754d4364ac62a41cb6517bbab46cd45bbc432379330ffbbaf2db321300dd2458be7f09dbf059ee2bde01ba5cc5b637e9be941f1f1b41bff19d552abced80a193d5f5a96b347d189100a12294dfae91fe45ee1e829319833a0c36aa499325e9b4562af32ad123e18094ce7c860303e081e45760e3d86707bf40193273e107c1d76af3b847c99465dd1254101299383b23a50d6300f92db0d908363fbeb28e0dc204d67f70f10d503dbf06cc7d2215f947c8a30c851e139ee7f553b8a21bfddda5384d6d8595a692ff140db150fdd62033b40379708d5bd7)
(br 151
(pk 9 28 0xd1c847cdb098aff19b7476b882bea6f473760fee34ef8e434a90decf42bd259ec48fb6976ab9ba323c63e8f0f6360daf0b06d265b57a1c10f4167fa3dd73c4a0dea8b3a98ce7044323ba05f48973c4f116fbab12bdf8c8515808e83d06def263131bffaa09d7563947b3c54930b0723abc6777a13278a854f5fe932bc09ede3246668249f487f39860da3c07cf34e94753dc50a34139fbba5670584d5558f04e44946c6643114f0466b5e43f1926f181009e844c46dff20e7ee8beb91fd9929d440b42c66eaf1034aba9cd79ba13b1bf52653b7c66cf7f927049417ee3feac30a7d58a02937691e336fb563167c2b62b65796ca63d3dbfdbebb05b14da18811dd71c8b6f6ff432ae57b3c05fe67c0e8b43dd6f94e33fd4d29a1e34f0e355dbd587c45995f5db2c247d6c3de92ae0b67805fef36f915677b8ad9f767582b183)
(br 171
(pk 8 41 0x1d6bb15a5a276694cbf7d65565f1eba9c2e6f285047f130ebe14d387b31c404ce6fa1cbda2521be53306fbcfab587cda1cc3c7413524be97ee133e524db2303c9a44e1636782682c5752fd0ddeed1ead413f36761cea2782d7676b06390e44d359ec3ace1e8eac444ec0f1d98d8759d0691ac7fc03ebc4c27539b5870eb34ea5f7c6ed1fc7a53a11b5729245de8efcfb20e90bab9055aca2d2fddb04cf2f876e659ed4841647f90f4b6cd4589ebeff1136c8ea99e074336a1445e361d67f31fe166d679358731a189cb6758e60f03ca71fc4c9a919b59f7d314f564661febf549a76cd377bd10afccfed58963d4eff100608f4c6225b6eb35e300a85c95)
(br 111
(pk 9 30 0x222baeb384c1bee11070f3e9e4b4296526f725c135dee95642fe92716016b9991b112f5656c77a13931d92d2d5688701552cc8a9b462c935c747bebabd0c3a1e0da37ae73e8b70846bebc506130ebdddb8a1cc6dee21de251869b44497c9ec3b1cfdc017a7933df6176b32118340aef5c34443d720adb7c4e4af73d87552074592de2f39e628aa0d341a8f006bdce367ad5872fb96e11055f567552a1983beb20b35f7416284d5a16f2d34d56c3ed842adab2f51680fb140526a3601cf0360f048f8db21d164275437afa47f564f70c982b44b5a92c2f0370bcccf92b98c50dd7b8402343ab655076be96682d93b7a86bce46068b8a9f53e53987764ebe75e7a750d7b8056c2b2625f30efe91f3186875d9a4de25176bb3828f2cb3c03397cf786382ad416beb768ed8a9a84ce64a33ea2268d82db2f30ed8855024f2596e3ead16f3c55eae592fdc1e8bdd0d739aaa5a8525b3c4c675e2befa4f42bb4c45552578392d225507f084f09eb89c968b03b85b4cf64855ab33e3f641bc38b6e167a5a22b3442a3989a68cf85726073dbcadb5496d9145fb8441e59a28b0280e2301e2611bdc0e8b1d0b)
(br 106
(br 181
(pk 8 23 0xeb0c6a31b146846215ac787f8306f07c2b1a3f183d16f24b18a5acd3d97e0741d787f78a9c1b57af8f033363e9e7dc54dd42b6d95607bda0c0e311b2c58dd986fb27b96db34b6d8ab8959a3d7258f957d16316d51387b6e596d93b85d9a46ed396cd81f1fdd4b44b44da5f3c60edf2bded9a3dafcc60503c0f47dbab236d70dec55b2db2bfc65f2d8f4f4409ba3dc6fa437a2cf7b6c4b9a0dd9629d99d6230151ad)
(pk 9 26 0x14f47d003baabf8c3dcd1bb1f66d88e484a7667b41bc397d665db4403eeba577c25178d64a27a47f71881bf1acba49462693ad163332329a35dfb91ef11515742b38d1c370af885ee666cbc5c21aa99796fafc0703cbebf18a8bc63d07307fbb352d7570db2988be351628c5e3ae35c0e1f4ed8a238786f1de8f7df708c62ccd90bbebaec6f286edbc0dfca1b70516be9e33aac1c5fb293d0a311d5d39689e351189398f01caff1b32156657e0517d1a8a8c49ab3b3204ad6b9b4eab1881f0a4b6677486cc8ed67ed1086c02afc028f52805b8b1466937934eaec386ff1bdca4c5a3dec9d863ba4b00b45671cb33da6f843993d2589fe3034c876ec89291b5efa51119bf1d929edba3c6168e335ea496b5d055a6d3d8477613b180f9a4b00884aafc73e13c6be97ea3eed1d53acf572faed35f3236020d80f1bbeacde541b160107a68ab39689d207ceb5b))
(pk 8 29 0x1512b0396c1bf722c74ef2c2656fafc35e4f19640a2310926da7f35c347f3dc36bf28f931bf5231539758bf150de0f3adaef291d9c73da3c7dfc207bc68b2dee8a39e56d101b296b32655c5762a0ec56f807759a2c811391eea1a4b6ef8cf189f27da336e1fe806146278d5af76689cd39703ed8b0a9dbfab6458b7aec90041dae8b2c2721e768b7afe42763008e9e359dc2cd6f96cf1ee8b39584c9aea42814a97ca3eef26335c75fa16188623431d70147dde57d119b45ecd7f2578798c6d1d5fd5))))))
(br 173
(br 141
(br 118
(pk 8 24 0x77ac914b2050dd7c154b0407b2d795e5145270fab88ce3433a4c773cd15de079380eb883ae37531aebe3bae812cb06156642e5886ccd2db3b83c9562aed205a26eda8eb8f6556a0786f7159af2e2de9527ae0af894af5eadb411ba8f99e68a1143ddb1fd710e9dce37d389c5787acaf965deaaeb045f1b617029ae2fc9811147af5d1e4b32fa09154e1864e68497d54d786a88f59b86ecd9280b4a8b1f768203165116516ca2cd81af8645f2a47c14994cdf944a326ac2aa170af048a5349928657119bc166fcceaf16a69bb57958bf0619f5c7358ba934abad5d240cf61b6d850420fa2d2296123e1854bbb3debf)
(br 170
(pk 6 21 0x942f2b01115d868ce5f2988744becac542917982d8a451fca23a9680aecdf897c878af0f410d55059b5db018b778ca33bbd8a1319bd76afb2f65f89d2637)
(br 112
(pk 9 27 0x838367c36c62652b49e4eed99b1142af85c0449c3324cd8c4056608f591c312227010731317a46bf0c7b4166c2b0d8bae8314532aa47723dd82786450133653349460baf17405db4a009597ccfd50d249e6afeac6e239057ccca985d8a311b890bc0e9c6dce3366275f0e8cde07dfc2f4a478be0417ea37d70486d8a02b234130be262f7691e3fba887eff0c442e22e28baa6bb6b86999ab44ad35cef32515261a938492867b52ed5a771d63219d764a1e74a0676c16aa1acc8c79cc36ccfb28be34e28feba2b57e18cf9758a850921eb8adec1154f5cba0f25498102eecc06fa2347c97f2eaca460f0e80c58ca830922d691741b20d8ae9655f2064e228d0d1b2f92aa52c85f691585de48aaf3387609ee1d014b2cbd9041b3b86eb8af135aa0c9a177520ea9ee18df9c36ac55304c1713163142bb32a9d75dabd6d8ac324b28d17de398ac94664d769033d92dd4271a7671668c320b3b3c5110155a2bf)
(pk 7 26 0x48bcf5baa0c6d2389510f19866f59e64385c125f1b65d06cbb66182b86e90158a5d2fb9f1b515047afc94cca25272d102ef174b2133d4cf8cc165d629b5de25a303c0fa2014be33ae29eef59329ebd58a21eb20b3680bcc59e5d564cb762fa8ac81ebaef29be9cf5827b66af8607dc56479c34afa70d29eb971120b62aec88e641eb974bbb2bf7b))))
(br 126
(br 119
(pk 9 29 0x76f524c360e61fb67a49c58b17912138d8962e53721e82ee47187a720756917673580f87a2379b4e1101fcdd6069e80fe64b4145eac1b0b2a8f4230b994f2e4960b3afa44b0d668241c36b104f9d92e54707aabdfc45bb626ea1185ce455d95647a473ac440bbf86574f28b22b34491c8d8add221d0c649628193c9c27093d0686c2ec5bf82fe676dd7e315739847557f549ad7d0e7557db2e10b82ee2ef06b24cabedadb1cf143a74b306d88eb2f048341c2e168eaea676d74124c4cc85568cd640b5cfcc370fa5b7b1e6482d2717977a99eaa0942f9b9d710a8b2299424c54f1324e15c2392dda1712eff8a01cb9a4ef2850bc5dc482afe47459b89605d2ee23766913b704258d859e67a22bce197f2f4641ce293b589fae08c2e1b178ac16193ac1c220cdff5b63dc2b384c9a69c8f5dbb4320b2722c1cd76b4317d50f)
(br 103
(pk 8 19 0x12efe322609c895d933cb49e488df2f8919c4e63c1b5b06d14131604dfd269e0470412367217073c81cdc830a1944a157a1afc6f62ae5d4713cab2641c28baca41dfc7bf32ae7a3daabb633b562b4b445e622c289e2703af849be6e722f3292c3c1b0d1e64ce59e33f6cedaf4129e77f091d58f04e0c08c68b89e9185ca491c498d2520fb643fee48c4cf19786faa41848dc450a1e278497c0f850dbf9e3419d68289c26d58cc075e8c96d0941f31b43e916bd7)
(br 139
(pk 7 23 0x1253414da22aa32f9a4ddf048e0afe46e8306c9cd7b115835bb2599ab2831ba462deb846be2dc58653697c49ae2ff9158648a0c0e932792ccdf8c411ba461bd7c1aeb98b54ca78c64f1b3613be27a2cf3e313904b624472209866fed75d)
(pk 9 31 0x6535c530895f8c6704b0e3172d29e66e5ff21182410735e149e0bdd8241abc63742997c81f34f181d16f679239ae446eeda2d0a1e4b12849c97c444a55b30a832143d164f259956cd779d741e2ac52cccd86f099bf5aaecc976cb68b0c9d74a4b1b8363519449c82c3227afadb0fe1fbe0819103fc619779a7258cdd213451896d2685216c81d760d449e307a4c3277816859dfe30b9146eb123d9222ddf93c6cacf271141add9edae1917acacf0ed3ffbba49c9ed6a3ac8fca8a0e19778bcbe22ebf5749ae91d911d261beb9eddb30e19f20f78c3f911262b66a15aadd44ba407b23ad4ee505dae0bd8af73af5c3217ef3b6ca0de7ba4d7b2b55b3d20a34a288e238ffee1711d3c492b6b838ceb8209125165b4131e194f6cd56b5c9625a79589212bd2d47a450385c944e824b45c98241e49b296c4e23e56574df2d89cf227279ecb678fdc5b52465071b8d5d0a6917a3da79a5050a4b0f197bdae565d87d459dea6078d81e4958a17ca0c9624e92d44b0fb8864d632f79af2cd9e0d694a26ba97c35078649b632a927b7f))))
(br 166
(br 175
(pk 7 18 0xf18178c0911b8759e25dd12e68f4e16e8f53c038a2ae344509c2d157f24a5859e1bae0de1f462cfd7ef385aef35aac49aeac50d8adba0f8200a3648c23c50b06c5f1d5f8f1811ae1e361ff140d2688cbe9fde6e18b4091185d52a9359f)
(pk 9 27 0x279ab023148fa8cc15e2c6e6eadb62910f79bc4f250f03c5c379e49e1942d2266cf66e90c9c661e78e5a6900b75064f34a4637754a238899f3d21bbc23d41637df7209c7223990f77a37778f4a63c60505ce51fc3477f8f7c3d1bc028cbac138f427f1f08fe8303c5cd567575fc3557a407911c99463bb041324599059465fbca0846ad5d82e0b72026d45b569329bbd4e0655fe3254148c8e37cf22c745a81b01ea2f1154bb6be81a8eebcc9ea0ad9e33bc4b550da2c37b5cde39172a85afe67f752d2ae530660f05f77327a75df3ab14339e5570b320f35586afe1ef55b0da04ed272b192330cbaba5deeae5f82ecc80a8b78d7f33f0c2b665054e2461c241e94ccd5a91782db09d653a08c57f2ab588cc9e3d0d5b0ad4cb6f56550bf327737c36e107a0cdc47158dca65383fccef78d168eeef4aad14bfe2957a41e8b7e45664bcfbc1edf829b338af361ddeba4942d06d99aa5567d7f0dddd709c83384377f5b10ebeaa86e86e9d71973c518c7a97f45bcbb6f629c98b6930267bacb4225b0f1af0d16ef44e2def80a78444fe30ccbfb28dd2d138cbd5260f0caa9e92367c86bf5f))
(br 171
(pk 8 25 0x44b32a55e941a51bb9bccd9d62d5d275b77c6028b5103814d29689bc878a35b00a66629a5e4dd0f5d3c96cfe0381e94012b547f7929976183d6275936ca3768e178c9fa9638a5b1529975e7752d4341b91cd0d4e0140e1fea8e8e5d39e2fc4f86399fc661a88a54a68e5778dc24e5e77c8691bb36f8fe11857e35f062555f5b0ee25d45fef5124c743be786aeaa940b5c8e7e300af18aafe532ea2f74f28b03bc65c4ac33c296cd5b4878ea93aa750297618ecc4d560e0976831fd5e5aa98315f708cfbce5d207c30bf74ef6ed5793d22c86c542bb47f0f1ba56aa89dab517b149bdc2b3f51cb3e5f9d57cddf25fd6c155b091fc6ea703c17bf9997607c38c5bfae80293fc667d44b6eb05dd5dfbe3bf7c2f33fd554e4f453c191)
(br 106
(br 181
(pk 8 22 0xe61b556289e0f014041c24075d578014fe1aba28bca3090b804cc4b5a5615d7f8c82d181e5d56b5d6c15eb849b9c8b65d1999f01298ba622f595166bef807dc8dfc9db515b6721258d90b34583caadef84622f5532bbc11b98e40f8081f232ad9dda2e21387b91ce28081f646c1b478caa603c6d8bae628befe0901f5ffdc120b546150bdcc5905c26fd622f05ac559c07d7f76a59beb2d85d871a22c2d0d5ddd)
(br 160
(pk 0 0 0x0)
(br 186
(pk 8 22 0x68d64725dd93cf9a4273b4f3e67d9468d7e2699f28c049d3afdda17ef37537a2cb344ed6b98845b283e4f27f3b44e308b60a2b65671afefba4de51e15f42ac52694e0770964460500a2e48f3247f48f6918f3f16bc66ab398b5287ad194e363ab8e3512c946fa91811d5d1e0f3fba3ab81fc6df3d94ecd028f67d6a2957e2cfd6f3628bc37a8acf4c9473217e36f1f52ec3d5f40b3e256ef6872366e8a8145c2c95b77c6271f42576532b4dd530b80b7c23150159a79f377b64162c537b664628f7111e3349c962fdd57a5a5f7c69191d991c8b89f45da67caf05a8209d1f74313395ebd42a888e975cd70bb3202b36d054495ecb8ef85e83a885dc27a1e1d562e35c046efa6fc34d75f93dc2cca2ccfbb437a8879fe95b)
(pk 8 19 0x55f75647a7587ab6d70bfebee97f0d3d35fed5d160977d7b8d86a2c2e02b61eb3e06efaf3b38a1eb5d28958a1f487d995b766759cc6345d4651e87aa30c664cddbd70e32b4c45b5e816a39ae373d9a5ee6faaebf2fecf83764531a59462042986257aeb202473686abb3292d17ba5102db60cc9457e1fa9e83463ae1eef8ca310b4d72728c108b4f7ab3eed80533f0cf3b233ebf19f35ecb0e40d5be4f333cd2a02b94ca7262a97487a2afae1abf9f40b7b606aae72c5f73dd2c3570284f165d80d9dd19f7bb88051bbdb39178add4ca15b49ba7a5387f017a4d776ec97ee2155900bb7740b4688aedea17158f19aafae4e5a9b6c6559c533fe3))))
(pk 8 20 0x78dc78fcb2b3c0e512783e2c4e2cb2afcf1a2fbc78e2c37b62d8567f533bc0f2b01fc60535ca9533a40a2f159f5d97b8169576578ca98b1c8ae5d06502890fdd194625fef8f645adc349a147f0d5164f0756d92df2a41c64f8c5bc50cedf2d958bf32badd9e3307d6d161d36f902af1f492dd4e5cd9a5f94e5f778480548ca72fb7c364f798619eeee251278751647ba8788b4cbd26b958628b3153d6cc5cf33cb7e57112d17e328b3cb64f64916896058619de41d8b43ec8b889278264c029e7cb8b5c1c3786218eb8540a937917e29ae2b80f0a18b5d6c33958775378c328393c3c75707c5eed5))))))
(br 179
(br 126
(br 166
(pk 7 22 0x2f4f1c1793dbd3b34f19104fe9e31c678edb023129bc128fb34dc8263cb6365569c3d2faa86d92c9bd1cef47a96ac44e5fab5da25f8dfe7cb2622d171fd8a12b3a0af32f80fa922ce36725fd59ae418d9f287161f0de829d7e37685efe4e5292471c5dea2c6e5b78c37adb49ad562bfbab14abb93643778c2e6d2da2c258755f7)
(br 103
(pk 9 26 0x8f9a52d27a4c1c7a038f4ef03f5fd02fd5ec19cbd13fe3b6e6c4173975df1d45d1cb3bfc9cbf14ef28f0f7418ce3d077912276faae7bdfc5fc4d914ee5d2487ceb08c8e451396c0e2237ab8bdf5157479d534fddf76c53c19bfe4f3f58c3fbe4b29c13adfd74835511c6c0308c4b00decd8f7ef50bd470d92d1482671045d1e0932f906c89d4abaffba2afdfe30673f57a2255c3e37228da46720d88d6724d74eb239e32ef9157b10bfbc1b2e9d7067d683bfaf83d1df7bfde4ca77f69cd06bff2c78d2347d26e5bfc128f0b94e3625999dbe2cfdb5f72dcc338fa1b4f0ce349dbf4061d806270fb956225f3e4ab78952d25f17b93dc8555dd4566d6e8bffa4f49af40b30fa446ed5a5ae5ab4ecd1bbd0af1a38f73984fa49cc18b6ef7500d0641ffbc6f608f3b6d2b64d05d4e46d03f6c07968ff0bfbb85671db49ee265f863fb412099325369a4f624ae8568e0fa3b6913d1c77a2ef77fc989213095b11dee2b220d81fc62397476eaed29d06708d97d50e7077fd7)
(br 180
(br 61
(pk 8 29 0x6ba0d5326075a94cca7a6d56881c2a3e8276f9110c9121a4494c8a27399928f825b4ca329bf7a3d35c8ff87b7f08f2ae83d737f92bf9bbd504ac79d77f979da9ca9648ec80899ffcabbcba46dc959229cafebe1bfae48ffc6ccacd1e9e28192cbfa7a1f04d88a642ffbd8457e6e853135a61d3d264b20bfe1dbdae8fd0d77de2652289fba8239f9217fc477b087d66f1241ebb1426e101f0efb496c38d9f5dfcdfe48b9aeff3d8add55a5d00c518391f83259349382418070a41bc8f57dc97582e55c0ead17fbe5ffcb56b2ff41a3e7b8b)
(pk 9 29 0x2b0ce0ed592803126fafc5fc28778913ea8a676b24b3adc2367eaf914328deacf693ff0bd747e8917a9ee93fd748a0da5043ffaa52d4cb56cd566727b3ac8e939182b12fff22e5325ab5667594ffcd3b34e4f6f24a5e979f2b2383726414b5b24647fa4919db150a7fa59d2be20dd6cd5fd7488bd49c58ca27c8ac4deabfe6fafc124ead06d2c4f0be1c9472ffe140183826c9ecd391c6280e762fd7709159c171bcff7481c44dfac5670debe16a45e646ba48e2cff2f9ec0e5dd59af9a329dbfad0649e0faa9a745ace1bfc66fbcb5c830a227e8ee466bf246eeb6d1e8962f77aed09bbd5404b46b3fe9572522888bf827f9cb96b3e50a4b1a35b919921dd9bc9181f0e69fc91fa8e857b08987ed8e4036525bbdcb3bd7c563cebf25d6096ba159a6fc07c4782896d39570491d3dc92fd0f8eb1979259526fe5919cbe6572c56f27feb96a7a6ba53f406748cde9a1eb917de5aeab8be6be6806c9157af8cfac9a3bc53b63b00c8a8f1b69))
(pk 9 29 0x2aacebe3b259de9cceb45acebae93fed42bcd1135dec47ffde7bc2bf19fe94d7019c2e5e6189aec38ebde16bcc2eb6c7cbc22fda8598bfde87feb84899d876c5337640b4abc8c6c3b7b2923cbf46d672fc765242604fff5dda17aa553b6abdfe323e17f2d65fedf19c965fb28764f3acabafe655d0948a36ed0b9941bf2df3df24f27f8ad7296cf6736fba60a69d21ddab91db3d1386edf17eb9facd91467159344406d21c5aee11886ceb79a15fe0778f74726f8129a6572137face761fe247192ace53a4d168566d693cd7470edaef62ed9092135e92369c24f8cef5f00e5e7279f18894ead2fbac5d1189a91f9bf7cc993de6b2834e51d8ac4e45ff6eadb4b47d66896b7448253c2efe513329e5c82613ee81e147ea781de7c66fbd85fc2a51ed2c6b8393cdc41f8c0e448538448fa7b6f88b34f3e3258f55a784cc9be51b6d))))
(br 141
(br 175
(pk 8 29 0xde7b26844ad6c5f3f836a22d89459b47bafd8e099f0fe2b19bc941615bd89c041c1b01d95610f7ef049a1339808ce377857751323f9b31589c20f890deb6cbd5c416515f00a284f5ffe7f96c0436e17ba46012a3a2fcc615bdb5807af37ec55818dcde99b45a1a7339920b0137e267fcca4a2bffd7e2065b638f971083e2b7d38cde2739f7481a9acfff722a2c6af171339cfa8abd613fcdc2b1d15e560e37a043fbdeb8364bcb)
(pk 9 33 0xa80327093aa19ff504495b1622afff025b49b7fd05d26ccababc31019925f893724c3769df097fc74073492ac353cfe8af34028b7b88b7e3e7fbd8030ffad3d99c3a55d297c7f80cdcff02e91f48fae7b9ec1dff4535c12226ac273269cda9377a134a3e9bf238ffae533fcacfd372f19bc00d1f1fc9471115789830be2dcb3968b11ef0ddee4b47c4494036566836f77f939fe2a3a0389d1f0ec13fd7e6b9ff44a68b66888adecff6b8ca458c932545094aeff51cc934111cf713ea456e667d16373b121bc5f27e69fe7fb360db6097f92a5587618a55bac5f06c8f93a47312048189e8a17cebafa234bcb24ad1d62b945149a5f92806f63adacffc52bca983d44a250dfb96119d1682d628309d7ca329cd6374109b140413ccf040189512557954084c6e42afff926cd29a8947dfc8c601aaf4952bf006f61888aa9ff5c5f15806ff1d5b))
(br 151
(br 119
(pk 8 24 0x2599963b636af0b09fa9db2085a8b5795e16519ac47c9fa9072adc9da15e92f3fc560597ba4e53a7655946cd9162b2af8cb8aaecc9acf1f566856192cd1ff73e8de8e42de31661b5c9ad5ed59895e00f5e866bea3581275496176cf4139e9b4d6737496ddb7bbfd9f0495e531899239d69465e720495426bc8e2f3b0ee4cfffd3fc47147a73682d2787391d3b2ac9bddeef52305955b9c66ab28d875b6c5e9095b4a321f77a9355c73effed80e2636278ce4703a14a66d11059bb633790fa2d3fd47522bea5cc5e1eb3fee29a0937955bdcb6c53bd67c45d2c3846d676ccff8c23dcf9cc0e37138674f75112a5e333e49d8888d495649aab17c3d7)
(br 112
(pk 9 25 0x29bfda718b85d2cd048d8090e4d5e6b45adb0ec1317a916fd3866cd6092ac37adb74b7a437b2b424ac41f6c4e6f42728c04ed728329fa875d22a7345a55cf4499ebac8623e9e7b3d348a8ac53ffb84ab9fe16a925056bd9a17708bdee5e9a5d4895e3b4435c1df08faa578c40f910923c05264f0faaf329358996122bfe538d5beab27bb4f469a2765e90474d64991d990b3111ba159a138c264f7447d76dab47e1847f705c2d0ea4c22ff3b2ae11e11c40c0cec6c68dde5429b5a8a3edf579ed0cfa4d7b76d836c3ba916ff867e9151ca5138bc86338bcab8b57c39379d667c37bb7dc73c2769e836d6c93a9469ca757323c31270dee905a7b14cf4542f7bbbdd21b3d94e3d435852ac721323a252f0b0a7fe2997a3e1b39398d7043a55cf61f49f175c8366454168a1e8c39beb99651b14d729939eced8147c33ac28b158cf978eab3ad58a65946d58a82d399ecf594d70b0c5db29ce5d516cdb15996090d1f831d7be1506c089fd)
(pk 9 28 0x1fa077fb992c8b416397b9ac76aaf180b34678224451f3d9e356bdcd5615c4e694e9d2ccf1c7cd6b8bf599578d239bddc946b1336454336abcf7a24d4b33d83bfd2905351b816b9f3d9994d659a74ecab0d82d3accfff94653b14e504aba182e69f19fef65565e7fac258817e327d71585e82651b80b34f62b188e9c20e355c9ae1c87d524d5463b5533e7599b228aba9cca4d3d8e6cb2c22b3d25982d4345ab10e8a36595729c164ddf3f5060c01ee3ee4d01628d5cda2644e919ac6585c04d6ff769291427246037125039879367c932b1b8d6df9e96766c1058a2046e1eb599b36a1915059b1f1ff992f3fe2c41936acd66d05a3e8b37e5e99f1ef8c1e3fd1ec9b929d0d244adf9a4cda3e20f8f346fbe3932474091b978a64e6b393fdbf15e4f9a1ea1a9c0db93378cf8c4238b4af19f3726437f72aace27a21380f8cff82369e3f7df0625e6fc742f3df7dab1b8f43a5e83eb81b78c05169c91d29fe37a0d8a6529c3baf159991257b15169950cf43da26bef9148f5)))
(br 166
(pk 9 27 0x51265110d86e723e9b9ceb8e5b570f5492286f04a30f5fe2bf75684ff7630f4e4ca11d77ebd809634a1b29c62d1872694a9619ffd57c986e4a04d71d458d76d1bfef2284a09ae444be23fbf44aed6650cdbee49f7a37f161ea9d8be32c48b46d8733ebfaa86f7b874c67b5f05fb3b326d2ffee7fbd890e9992f58aed0df8cfd8b3fcdcfd3d92bc68bcd3c627b3f0c7b83abeaf20887aa647d95fec55526bdb49bc8ac968b41fb8ca1b3dbf55405db26ba41bc52ac1ac56b9913dffbe299db0c75c5667c27158c46efd0dba5996f4f535cd3dd677f93786c03993321fff56aa74e535fa4fd4a6bf9124335f7c968b15c104858cf8eacfad5d32361f08e36f32930e8082d7f33236aabeb611874f698d8a6545a6b86ea8e278c8ceae75a59ad4ad4d4172ccafe18a4deeef46e4b27a2d04447ece512558b451e1cc63aefeff589713967c395b77a6d41437f80bc6371131eb804378bd4ed3c69a17ba7513c8287acb6d86ddbcca2d08d2cc7abe65570bf64d506ee20dbbfa56a2af62794d0abe67141b0b3159f0477f1ae5ff491ed9f5562fbd9)
(br 111
(br 181
(pk 8 20 0x1549324c482341f4e9d2cddfba3f8bfc2da23e6b97aea50086cdc5d17f5de6f5b2aab402c8d491563e75816b91fd5b7ee923cf99f1100a5009b877de27ee85d5f53d782f9331929922eadd117cd793251d16d3459cca67c0862b61d83935161d1b43a8b26b243aa52dd53ad2d111898ddb448b54eac026e01dd2ce3b12542aaf35cdd26aea2c2e736ac24bc31eb8d8cf9ba5fcdee10e94e5f7b0a854ba19f5cc63647d925241b1219424c636524cfbd5f563f9cbbf95e65a2e10ed9)
(br 186
(br 169
(pk 6 18 0xbe820deb85c17ebad47f26ae874cdadbdd9929f5cbe8b0113934c3f041b6efb86f5c4da1d51259a81bf713c4df7dd06d4e022a1d5151bc9ec23)
(br 153
(pk 8 20 0x828fb68d9ec9e070122d8b2cd135c748fef8df734d4961d3a3f9b66f8ea3bae75b2d20e8d3a7b0eb632404f401ea49a88e2ba8b22dfd0ab70bc874ef7412f0f48b8fb5dbaf35e47dbeaf96642ace5b7d645c8c5bf705f269e038495eb6ef5ef39491a1f2cef94b393f0f8d387607327bd961c936f8f51f0389c446717ad483351b35c467b5f0626711664955e7b6e833ad5058b5daf712536f9469663d4d)
(pk 9 31 0x935d062ba0e2ba61f32525ee34644da1dd7272d15a9af04f74512a5abc1316e66bf7a39875d24360dfba0cd4df3d0991f5795e6914dda4d4303a8a2c7f3249f1f5d7378d267d1ffd29c8b5cc69df24cdd1b35737463af0e9a545284615ebb1fb227efaceb6264dfe92acd2d10ea251a0a6d08c44564ab256ee89ee637a04df1d57824b7fbae1a5744e15c3a4d5929c83af4502f8fee837648a2ed79a4b34423b8827eb915fa8fad9bf2629bf5922988ce6b2029e813b1e8f81cd25b6fb5cddb8bf51707a9ba41b5d64362652be9c68dbd0952e2d7937608ce098151653bb6f654916350bb051f930d5627f4174ec6c080f87008985d12c93c978e61b2a4d564df8bd5ef1778885fd5bfae428e9231101189e99b7441cc6d0a0dd9bcbf9326f709bf3a978751670ace6531937acdf44a48ab0fb0e716650dbf0444565325a148af2af0e32f48682f2af61f42b851726a2278c57e0bad2363d47d44a36489ecf9ae2b0913a2d21f22a15bf2b4a876d395ad72bc6d2ac3156a888b528b34eaf22d8667ff429c662a267cec086f0538df7acc88a8e1c931bf3b33f670ead9ae2319f7b5f)))
(pk 8 26 0x3dd5e094f1e9ae18953287acf8cb1f0ac9a88939199f12511ba2877ab35e0836094ac7d4709d24ed3c34cd46c3aa275719f0230f352a47e08e5b48557ca34b3333c215bf875442e16ad9232d5c37a598744c1b17d6c5fae761bc3a4d4e5499ae266bfb914d5807a934f56231d13f4f73b5a84f45461edc4d78200fe8f66a7e876ebae8213513706e5f4f13d6c5bad0f5141396826056a33f395c2c9758379ae47c8f572d5c379ae97a9d67ca4d0ea4613118f3ae012a47b9611ee8cadd512f875ae47d2bb6f623e829af558b15e4fad625f8b4a721d11e84c3ad703663cb12fb9eecfd9)))
(br 106
(br 181
(pk 8 23 0x176bd6c25e327ace4501f5cb20c7d93ac95603e6509aff2b895e945ba6062e2e3611955c863f8415feb2ff875895e8bb3862764b13cc9c6e6981857b956978a84659c600a2a1b3adca68af5d56958aaaf77a156dbb663cba524eb1da98189e8565b26bb84725e13de3af18b846c6cd94040fee84b5e128fb5cb345ec15876da531c9578f748a4d511fd1edf2bc5b78ec9ec2edf5f8e439dd2a5b2f9491795e0e6e0d83b1b3297c5565f58278437bc6b12c40ac529c4aadb3b68fe753ebb21186f76afe1729fbd44b64563)
(br 186
(pk 9 27 0x15e57a091e941b25269155ebf0eca876a73dccfaf804adbe2c9d8a8395e5fb7cb2c6352cc33ab33871999cb670fa3d958f48f1b1d5d8c9e762a5242e4deccb0edf76838ece33e4decc8f4351eced1cfad7a18815d20f8ccc87a7b05dd5d2857dcc6255f8cbe75c38de1e94e630a73d1abc65191ec3acedff23afd61dc148f010351b1ee86338db84e55e91bab846f1d905c6f3c6d1831b2f9487873becef1d72081c734c8ba1ab0fb5d7d231e8c6f60ab6cd9904f4c0c8f4a6b89dda5f8accb23cbe35d7d8ee23c61bec8d1c1506177694647ace16904f62b1fc6baf8d4b5831ebc41b0b5de3467b65ace47934738d7d4e51cd7a4417a978e6f2b12cd753ad74ac836c67b328ca7a1193c040518831fd42e65cc8242ba653442bdc593575f1879f2a0118acb466bf6c68e3e26a16a2d7919c9a78c9c0b51e8fb90add50576831fd51d1f1d5d8cd18080a8b87ba2d4628e43796515946826f9f2b4c481d78a3b3782fcc8c5ae2b83e4b42b34d70faba06d9769c632ef9f3b1b0f4d22fd7a2b67c5d08f52955e67c38cedaf4dd27159aecdad41429e7c86cd8b3328b413d56cd1759f4f01bbcf9dbc0c2e91a83e8652454080255c25e871d15b)
(pk 8 21 0x1d886be3101734eb05f7c8b0aa6a75d72b08cf668dbf1f14eea5f08d1f19f367d58a5194edf657b5c44a560afae00d79031537218d4f4d735faafc16f32f73dd9fea4b5890d1e28d4e2f74b14bec65697c5fcd25f2437b80b5d4a73b6bad802bde640de55c2bead08e886e63009e9ede44867edbf19ae08d7c9a9e31b7d7d5e56253b143be58657b67c0146d8a04b14129d343d579b86d1b15664cf98891a6bdde6ccaaf649e519587687ceb58ad42e31bdd6364ea9a653ad9c7a78f966295fd42e4dcc9ee5e0d94d628b26823f1c30f5ec8f0f5ae55cd7e5b35e358a3e5405adacc8480a1dc31e81dd)))
(pk 8 34 0x2a2f76bc1c96930ad6c052d2c96d7e7b6f837f92bd8c2da2ebe4603917ba12d71957e3131bcb7db42dbabc979fca2cd1d13c620b752ca674b468da7415f9f5ca2d814281b6699caca647d0cbc59314a18eb8629615bd80703e310c04cf44b22a595f814021b5ca0941ad97e4b18c990c3f89e54c992c061adef85d5b269ca0dfca2732c6dbe7b7685d6728d052565298bc5b9334e0395826149659a3ee0d4f1a52bd6e2c7b218086c0507096d37d655e2f43630671b4b40510eb8bc615dae4b252cfba2c5e31c336f90da62188925a4cc6090289f0d1645f8f74a2b2a90d94cc64b013d80a176fa4cb63b548f849b5be76d6de52d37)))))))
(br 141
(br 125
(pk 8 25 0x1461136824dcdfa0a18ee7ab8eaf8731a43a6723ffea8a3ea799f475735da386eaa311175413fdbd1991cabf78ffea0f1b8755e04553fabc66f45abf004bc3a479cc6e584ab82d29cd29577bb610b97d1b0deaa0daab1d86f8a1bc10ddd6098f8e68f1db2f4ebff2ae1bc66823babca7553fc5e956c522431d7780c2251a989c1cc07263162bcca60161f370ac62a24437827b056a377f51299c370afa9a325bb3ccbe1e0e06e4bfe8624690ff2044f6b1414bd4d2bb4315b7e520645779d49de55ec60da0b57d5339ec1b4731d9)
(pk 9 29 0x458818e84bf3ed8f5680aed5e91888fa0291dd24df894069305acbab980e03bac301c09144e220388bf6ed641bd122eca4e0bc0d5291f7889a43ae920b58bb47f1394e869186c4e54d208dd972c8b937e8dc6f44bc886257fbc82790dabf5c6e519c33d912418b1124c755e458124eb4831f22fab9916ba22d9b4a2bcbe07731388a18743ffc1bffab51f11039283f7c0df7b18e92f0755eb102d1c0e17fb879b5cde398ff6473691cd7f590b84c249a079cc2c05626d538e7cb075c32f5f3a4559d273bb3dd64a6df1dd5a6d7900c36cc78a179441e5381ee66922c50606b495f1452d8181fab592cb69ee2accc53816c8c91cb32c41e1631f3781f542fcb54c6f36ab1bfbb0df878ab59ea1ccbf8aeb10597ef21ead6281ebbea59db5bf16592ee89d5b5759cbfde4b339695dea37b))
(br 151
(br 119
(pk 8 25 0x8f91647c16639e23f04b604f3f70adec54a38c69915c6265bb4a675a0abb5a91ecd816a9d58628fcb32e2cf5d8b32a4951f5d9f447f3fb618d89def61565845eed7fa4c4e37cf0c8c4cda09cdb1f5e2d916bdc5e25c882679d71f32c8bbb17f491f7300cb30480b903aae24629fbe7bfc1212e7a0af37323c4eef6aa14be91e6e070c4e7c89775e05d88556365e1f58a1bdee966377eae26d0984adb49b9062da9303ae65582d0b32ab0cb3c568b86095b46c2426452f5db3257118bfd766bc3410bded16b568b6311c9444a68b15a4c4e457ea080f8c02d65865da2f1ec2f3c2b18914305e2dfaf181f3486658e4cbf73d)
(br 112
(pk 9 29 0x19d7a6a7599b5aa195729c9a556479a58a5f6ac49a3ed2730c73d5e1d432a4de090dab3ab8c43acf02d69568099b5d8656d9d63354a996a551b15f5448cdda75e6886e507d5c1cc3178c55a24c76247c669a916cf4a759559a40e378875f4417c089dda66c6e860bbb6ed52e4f41205a5011cc7ccdbb18eceba74104d48044e659eb33230491663fe2f91f2732c5eff1ea8809120bc42e5568b4eb0c9de164d23c3aad66a2838c122fc3472ec74658514ebc8fa2b7d74e239108d663150c773486fd7498d599142b928ad5e3604d4d685651876da088e05ab2a838235e12ad4167b362deced80ea254e79db1741013b1881713bf714166fcd5623d6929d5eabbd088e75a8b5de8f036167b125b091eed9572a92e79463fb32169353142d012afe2398bfdf0c2aec59a9d5c1d5ebd53351d5da42d779ccaa3b177218bfd0ec4310dbf4bc85556acab45beff41011d126a276eb06caf3323c24979d669dbe0dc363d7)
(pk 9 34 0x55010cbb45ef76ad2d1ebd5c4e75ff9061ab4e49a4578d9a6504fe8051c47b3c9a379fe723a076ac29062c0e17dae2ac8a43a93fe0a2ebc121db0f169d6721d0993d9199ee7bc71a3e66c0b6c4aac7f17ba4a91275b35e2b520f8cd286828648a4c778e37fb3d99588bd0c6344a20534e2d4ec74cf47de38b126a3ae041d17bbd2cd9e451cc7d87650c5231c9db32a49353bf5cef72f32c4bd995abc55704845ed0d9a1d7fbc6df1cb29a4abbb69a67a2cd2ff0e80a6fb5c7f348759a4722abccb7ea1bfea5de86582cf6bbd906ed2cc0b6d41fe08168ba3c1b2a42d23cd28b426bb5a9574b3c38161bb102deecf5d95723d34172ae1d3e64d70eb3d0c040e2af764d393df78e4641b6b905c97b982ae36b542808749ae59e7a94271e9cc56e922bf4735247355c1eb2c32463a18c58088b7d620c992f7ff1a30707ae45991f3e8399cf6d441739574e96ac433010ddb62af16bf41b5f405be2f311dbb6c89eeeb314628fd737)))
(br 111
(br 191
(br 119
(pk 6 14 0x1d5b5063e3aeb8d5d4c37f75491f6491f630dd5222d5a46beb5cc7648fd7954240ef626b99d99ee2dcb)
(br 66
(pk 8 26 0x511713759515549a3e3cf8644a2df9f1ebccf4056acd22f0d91eb2cf499b4bf0e91f8b0bf728922f7eec374a4334ad8227a370f763fa486267f6c3ac9146c60dabff476d8aacdcb5b69abcc6fcecdcda0976c8f05a50c7a84a26a89445be85ad5159027b6aa31e6f989a749a8ad8b08fe2f57b18363bae08b166e58bc8b565336dd874c602c2f34b1917eb962b4aeda997b0884af7d48a47b563135eb435349cdbe64b3d65fa932d8d778b2ad4602b7c9a2f349b8f70d9f)
(pk 8 35 0x1568a8ba87496aabc56accd38872f56516ecccfb0fadb5f6ed1f0483ad1d68f4630eeb91f0933e5e9d66d072a99628cd6dbd80e3605d676d45ab5998528a2cf7ab37daea26e51ba77a718a5a4b45f4f4dcdaf257c7cbead80a632ecc516ad3d963c45b5c652dac9bd435897caa5e8b0eb2ae886c6ef4edf6ac62ba74b408b94d70121c56aa452f4eb44caaf4586d89402b6c29761b1a94e6b9eecbd391658f396be2dbea7a314b4a25ea5a21c62242559163c36317a768ca23156ad81b18bcedb2299405372bc0545917646e31f244221120b265e825b6ec3a0929976f5c7acab0e811e2aa9a8975578747a050dc7a1d47de527ab2bc83562c12b6c22950c8bd5ace2f0e97c057b167bb0e95a958c2f9d96da9849bf415546bdb7be1b81442db65b6324d7a1ba4f563723)))
(br 233
(pk 8 25 0x412996ea19bf2f9962fbdcc605d4f72f1886e4cf765887456c19db775e3ae51070c7ae6534a1a2d1f7b37cbe7ba1eb87999b215b7d1f54124f9471aa8284dda864de48eb5993acba02cabf570d77319bb31fc7176b338a55eabfbc5ee91acb2ac6f16f0f8dc37e7b15b74d202bb7543b578b4321f3e5e653ad5ae634ada2d650dcb1b9123e7b6e9960f6f8f4a772d7f7894d6534b943a6ea9a881c9a8b2cbd9bd318ddcb01af06de2ccbb426758fe539ec6e4d5923efab1)
(pk 8 24 0x314e64598ceb336da11513d815be20b6af9abaf28a47e4df24622f61e078e8628f99f2531895eeb48b49927e51f12a2decc65b5185eaf07b3c36df31ae95a4a1889012b59f06f7cdf2573356f6010f0eeb85f96c5b3699c4e1d7981e0e225c5ec95d4853681418c18f8ba2ff9af17d5f8619cdbba47f7dcc7a18f09414be8bba9226d4d246c855e905248120995ddab50a0b932a40fa23a18bbd21b694e09a96483aac88750fabd833b68a6477493414453946720b452333e1d0216ca3b3a18742e3f94ecc9b7c473e5b3a4bc5354a8fd739bd0dd4240fdd4d441405cdec9a4c7cb71619daeaad76135a86f4b34d505349495f55e0d815cd87c3a3898d997543b3540b00aaf736f9e474a36799f31ab41daaf10497ba8dbba863d19)))
(br 106
(br 171
(pk 6 18 0xbcda730be082534cf90c3c2f75aa5de1c6d518139ba8dd621a8ee17a0675ab50c0ef1ac83cc5720147a8675bc6b1079ca681639bbddaf)
(br 181
(pk 8 22 0xf943fa14bff70917baa8b6bd954c75a568d47368de30f642dfd8cbeaaf10d58bae3dab58aa3e47b555e8dc1e2afb83c6ea2652526b9590bc0a3a91faa5d132f2a2da5f096fbc60400b1f428add20216b97bada36bd8daa6ad0ac1c6dd71aeda6e3aee9786ebf3cef8e6dd47cf632862baef0978d558c6ddf793759b26ae564e90f18c0a94d75f1b35cf65d5b16c72ca66f13b35674d4f6e58052fdd788aae7e478c6d7ca273d20ec36b6029146ef15181c4a655f954ef5f86366b45b159c97f16593919ca6f27b3ac0540c6f4940535ec81af)
(br 191
(br 61
(pk 7 21 0x2fa86bfb32ed2fc76730bbdde5cb0ac1cf73d6f87af26e298c7dbd73c98dec73087411fc8a3b5d81fa9ae8f35f7c6df21caedaea682df7b0ad9628d8c63b22afd2e5a507a653731d9c330dcf437e59786ab32c6dd22f23d5988e9a62b998ae5042af1f6b91eb50b9d6eab3e63a810b81432dcc59ae1739808bd55e3014627a31bd917cbdd)
(br 72
(pk 7 23 0x19bd89614d287ae48c9d1617c116cc780ac643016884ebd0cd6ada6b8390a2766a1ab544a3015f95283e319468fcdcc4a312d9b405430b8bcac66a8ad87be71a5628c5db72cbd3d21894f456f1b5c626d4586a75721f98b6d1cd4264ca472f5763d1db968b31ee86512b1996e58c46ec9e337595163ebb63d8f4cb0c62ad16e8a6853374ac7a85d737)
(pk 9 25 0x6fb6feb39cc63cf12b0baaa6a0dc15169a49db5fbcdbe05ac61bee86e053336402b68eab0c5da91abc36dcb3b5f4ddf715276ad0ec6de36714daeaf2fba407120d962dac672cc4dd206bb2b35cf76315d691fcd3e8b66d03ac9d5682b34c5bfc58c62d5efe5e3d073ad3b23de063167caf299b5673aa08f682538f94ee59ba627662f48668fc591fad4d1b4b35edd0281b39ddf1beab1eeb39bbe617015f55af49cadd0211d280a8b861b9646e6699f5baf2a46ce5a5129f44e821e96daf0c3e979ae57d14339acafc4a2fd6eb4bd369d4cbbe06ced0c58f17bc0d9a3707094a33b0d5675480a5eac9670f52bdc5e5e8da1b18a2771635ebc6513ba2d87602beb21b1768e7a318916cdc0e32eef48e5e29cbb3e33cf9ae4372c052fa2dec56452aa2c1d767bc5a6bb906abb632198da33347716d2f91b4977c7969159b30947dcb17994bd3cb181cda72dfc52bc07d7371d58b1f5923cc565863aee5ee894e5eef8c3a619cc9af336bdbc9a303b7ca294e4f2c6299a4e4e6968c5cbd73af8c5b55b391f161bb72cf7ba31b76c8a29ae58c5be046f4ab)))
(pk 8 18 0xf1879eee45ac10bccaf7d473352098d611ceb9d45e7f219cb32b38fe0506fc41cafb9f496be41b3a9cce4053cf8ac622a516ba73cfbdd0c7d47c17014ba53459e9f346d0231755ee8f70df51ccfe9a80a32d7bcb15e2e95185abaac6c755b2d8a79a6b3364d7435d3a09be7f35ee1c60dc29ef5a67d16a2b618f01138ac030c0512f9b5629cd676f9f29c0456a28b18946b60e33aac3c2dd1158481b6b67a072cfae3aac3ebc2d8b1e63d2d078718080a3145c12a40b56c63ba7674995455a011571b1785f6735e194e26f9415f5ccc635d6cdfaf9ba0502d47c3dbb21ee9e609057cb286c625d7720e56ebc8f03bc66d756ba8da3))))
(pk 9 22 0x1541dacd572c396a5eb3ac49a76cbf159a50c3a33a8bc814cf0eef87bcb2c4fe375caedbee5b199e62125b3bd7c1f7299eca25b267b462066d246d1bdde303e29ee7f3dde3df123128b631bad1812e57b08b0f918e923015175a511b94475e3578639e67ad86264bdca68b2deed49e36783be4a72d67a4c4fe5161dad94474739a8b6bf0777cd71ce884b341ef19c8389a1d67b7ce40944bf459b5ec1d269cb5fa88f4141eea5e77b199ca68f8bcd3a14c67b15aa516072dabde307ee8cdef22f75d24d252622d111752cadd731fc733931b755224d326ebc6d18567b3931b75e342bab8bf5bf733988966a5a03c2867dd7ba4c5b5301f7cc9375b45f86d92b7c09ba051b5ecc61d78c6ea8050e576c81cbf1cd450a1d59931797cb70cf28b16d7dbe1d8e9675f8bf0c12a2070201f18e7ba1fc5ff2eabb6e8795ac60e95474e0f0eebeed28d8aef33f74632f7dab8606df2684c815c8cc1)))))))))))
(br 126
(br 180
(br 143
(br 122
(pk 8 27 0x2ede7e4a269852fde347c0f11e8a5c8f0dc321f509d3cf18d3c99d264283ffc933706a3e06fcf7ae219498912e0ca395727c34989d760e3c5428dd659a127feea582c09617f1c3a209d2d442e31e9712ffcf06ceb47dfe0b19ca3093b63526b62fcf18b9e50cd1a15d55afd2fcb2673c77d799bf3c6365c13bb25d6c4ded2e31f288599ef1c9bfea812361726ab9492f7c869150a4f25a3efd430b686ab98aed8649ffc13035b4709d465c865b3691d2e3e8489d9aa3067f9fe435ff6da4eda0e993fc7d0d1665bcedb350d6dfe1b54aa0c89f8c879e2c4690927feef391b84eaba0af1b7e5bc4e4b8d9c90ab378c259a7fbf4643d7cf18869747fc6348789ea896adf319cf216bb12c49db1add7fa5)
(br 186
(pk 9 29 0x9cb0dce8b34eb7926941621fecb82f0487c9fe32daec4d3f307c34bf5f307e46218b82cb6d315bc89c6c0fd41fa30c38cbd459a766839408f065ab94961f62c17bd1fde62f28fda2d39458f31e91a993c6da5b070bf4b036b60745b9c17b7bef34173bd64b3559b07ccdb97738bf03f8d169e37a19fd47cbe324cc27853c70407a22df905d6fdd358786481e6d8b2daf882afd1ff288364ff182cadacc17f28b05d6c69bb05f74b8ff82ea311f0f88e566f2c573a2c17e3b78a28bf18faad255d93cb6ef5f607afd1f7fb24acc2f233b0ce4a24d6cbd27128792ac5b166419d397e09c2e238d8ce3f12a78bc2cd9eef12e6782b613b5b481a9e17b26ed69a728ee8e60f91c8f532d36ab078fa326140fa213861a64cd56826b198b6439cf8d234bd5684d9aa23533431f5aace0a07a5f747f0d199cf92ad168bcaac695133b3d9b6166d309c36e86a238782f598873927f8ca62064add67958a71a4e19465e93d0abb6d01786b521c182ed56135d9bf28f6c1785475665305de30f2b3fb03f340fa64acf3c1b8249b68fc1cedb3c8495f68285391b41c1e78d3c07acd763f35f38c910b26b61b272d1ffd7)
(br 112
(pk 8 31 0x36d22b5bd0d1d5a72518876ac7d06c068521a88efb4d38d2bd0edc3d741258f86287a3cb83726c3ab328fd944cc10878da4df682a23328de59eadcd0ac9d1fce6266ab2d5cdfab4e559bbcf9487d2e03e8a0ccc668d9f4a49599d787274fd235f06d0633b20271b41c358bedfe9756643ed66a1587d75941328d358362191c69ceba463e8bd9ed332b145f09a36961e0d95896ed9a8508e968f82ce57633bfc63cd386a8b3d0bda06ce57dda66198ff1a724b699bf26b5636cf1dd76cd159958aa312d2e2fc99a437ac8ecd39941f042f8dbb506722f19a159ebb66994560335d48be4b80d8a69cbd13eb5a60f094067d0079a850326edf6033327d135890cce55ab7aa44f56f697a9748cd63f8b)
(br 120
(pk 8 24 0x4a250cfce89f7ce73e05b7e2b06c1c976d1b7c94534797ef6d1f25e29e7ba433afe80c258daf8369d26b9bd43bece6b2ea365f88758c3396eafe341983e6896650f03601859eb8674a2aeda0de9897744b7d2d7bcd5619268df81d6a4a1e0df947083475a9a3269084b761b34a1fc83d044c4a6b85d870c83d066529b56fd4111f9df70c0fcd39c1d8a0d8caa6338979ed2b59a5e9a74180f9b425ed47dab669b7b32584b0e331d9065cf943b333072d13961f368662fde568d2189ade5bea458f8b288ee9a486c63c826547c2494321e8b10e6d00d3c4a0efb48ee70749bcafe75a874b9b6b3)
(br 119
(pk 8 28 0x1524345c2b359ef27fa2c49160ec3825fe36ad10e1a4742b63ce5fabb27a4ea4265345a870de2779c5316c90443161e23c25aaf8ada187121b52d655713bc8c783f15439981b6d0793c8e1bca6a1da685648d7325deb155ca4b4d6407d055fc0e6b0c8ed161bc1ea1fcc861a8b69cb9b1e390dbfd2fe6b9440c6f06fb4973f3249e1fb2ad1cedb5c378d06b3c846acd29a2cdcd30d7bb7e9f413db21f27beda7fe0d9526eea4d4ba1e78b08de13d325319b2b34f341b4742a2dda03)
(br 118
(pk 9 26 0x24dfe34e2449eb97632c1278ac4389a906c2b9c3729e68360dc4b35fa8fd4a0b9c7669d7fcf2a43c411b8961f19c1e5eb562741b9cbfe60eeea4556c339e09ce9eda1bd32acc1c61fb4f440da4e0c9a5334bbcff0b04f3b351f41146841b288dfb641b797142e920f385ab8da2d8676632be00636a2ca1760354893b1525f1b7661e3bcfa0194c8694da4d72ed330c91b1dbec251b0f19c342e3fb210cfa36ad34e855d8d5c673e541b3ca68fb35e68e17d7642930b9c9460b89332f4dabf8fd2323c58343389c829a704c6d1f293057c75d325d959db3b0b92b4c472ee2c3cca45e7837640fff1bc6b8d530d6b93c6e21c4ea269dfa5e8900c695f1f469930ef0a0dfce6ba2883da9661bcac2a46c4992d326a5997a190de6abff06d9a1926bb43c375be2ced9359a8b6d0480669d262b06c257c091b0bbec9bfe41e726d9c86f57c3c079bc58abdfc132d5ced8d8438bad4ec1b83cfd563b3acbb01b34ca833926ab5cccc1b66a0d268556946339b59e5f47c5)
(br 96
(pk 4 10 0x6b9c9b52335cfb12366b9b935163f566ed)
(br 226
(pk 5 15 0x251bd0e4790b140f27592f90a09ffcdc9547b6a659a21ebaccb8be8e7ff939)
(br 74
(pk 2 1 0x13d7)
(br 92
(pk 6 19 0x2507f6b14342f7f18f2ff1f5bc75bfc3324ef5f07e0ce7e19bfd48928bac33833572620dd6da369266f87187cff4cbd)
(pk 9 31 0xd57e7fe19339fe97044b0da8c818fcd3977da7fa0a990592721778a058d9034b0c9bf699c9ffe66e24324a6e6f0b349c11a5156a781abb4db44bb4dfab3548dce4bffd19467cd22905e6772ec19d12ed2cda40c4c8a704dc53cd58a74de8ce97208d27914777e93976941b55a37fe7ff6ab3228a65da59b97669d3c4f5e8979a0d4b1f036a9ff278691559a9966a08dcca563abccbf8d06ffe47baba4946c4a5c4b42730c931584f415d8dc16166f3123b7057666069b33ef50dd4956604a5a3fe15d325f8411bedcb89c1f7fce466430c29bfc8a338d80bff22ab34b668bc4fa676c3f0d3693d4417fef34ec1eb8370d9f4bb431957624d6d585c0e5a296b797a1e34c0f19ff8eecd4be2f9176beb4d1fff3fdbf19dfa6d3ff565ea5cff0b3eb271b20d8a137d64db61ca62705b5ddb0d8b86e3449450304a78975112fd5675a45197341b3b9fa0b86ca333532ef0d279582ae6fae9d4993d29fe7526999148f860df69c80c1d8e78a83f31fd93f40346d92413761f48d7f06c6eefd73b69e549fab5d4df9aac483743864259bbf51f430fff04e6ab304d14b9495f17c64891570b90f8ec7ed30d36ff86e58f0cc3c5f9197f4f8b)))))))))))
(br 140
(br 122
(pk 8 24 0x3a50cbf7ebbc6e270ae09ca5868caa4834c7857ba628271a3295afa0b69bc64f41dd55de4089b5ab2726db150636fd23a8949f31a6f6f1869057e76fcb765cfd3746bcb34f32ebd21bfdcb629a7ba82f26718a6d4b1fd0666cbf349050a8a0abb7e825ffac59a17349b46decb12fd7a2ae69f22fd444effd3c388af305a0bfde4952e1bc28784e2ae364cf2ef3fc691c6672a22b1b11569ac66729ca524cd97a4f4291d1f25a1bfcfa2fd0887fef60d58fe86cfc8581a566b835f34c425fc354ab444f1c12aecd25fc81730fe4a493792c94abbb39718f588ef262fc6d8bd21c7ee995844fa3f5a4566e3b68a793bae22fd05949c32afcd345831942c1bfe0fdf)
(br 226
(br 106
(pk 8 21 0x3b05ab98f3b9195a6ea5b9c271a0a31e7dbcd19732970376643e3391e6fe297c851a42bf5f456c157d59c6ec3e3b3ace74c918ec2c0d91ff91c03ea91381f1debb9cca5aafc68f0e5aa139f846d7f9a319efa23ca33fed7b32fab5b135c3c2fd0ad74c5f0b1a328cca3b727d7f6366ebfc3248c719a5a673e0e36d29231e09a9db4c71ad5c8ebea0aa2524fa1f61b8497fb1051b10ef268df7e31233b8b1711c1b03e51b0fa72a46fbed)
(pk 9 28 0x6bb7ae4a4279ee8ee8f9ca198a438aba461b22a3e5fbf46c28f705e44e2afbe11da6560f3da0bfd2331e766da429981f4c9fe1ac9136c667242171f58a5241e25939ee883f8d3a673eb8a4c4755d5a2aeda36fe503de3a26b8d0ad4928f997115e33d94678fc9aca4bfd7c5f7b4ff0d2d5dbeef0bdfc26e159bceb2fa4682a5cda9e0bfdf3da184d0bbce42e6b59bc07d2ef26d324669192f058b007c36d3aed1b163c9e69c66a282e1c06c56f6df499b52306c3d1682ad65c6d4d4cc1bf2ff1e90c25a389d055a36f26df193c59c5fb4ec2386ded0a4f4583cbf9e837fabb1edbe3d21d706da34120ae45e7d1cb52c78873927bac0dad5d6b3a2c4393cdaba72b0ff79b5e4d6918cc4b9b68fdf3834ff069c877efed8eda686a3e46ff939430d91c96a2f4e0d16643420f30f8ff1332669d526fcbb2b0994db532390f139263ef9df21c283bf7e6eb87209969ef3a8d27509df4ceb91493f21fc3c2b86fd3d0f485942b0d199ca2cca450ae5ffc82c960f517e90f38f3bee9391da9915929762cc9642e732c137))
(br 210
(pk 9 29 0xd7f679289df0bfe970ab26d9ae7a1da28adef70bb52ef3ba1dbd9d9e1c87dd27f878d66741e2819fb733be4625c269686655fd26ef1f44b82b747af228cec5ce90daecd463fa1bc6bfa0a2f1629b07df665431ebf950691b922c96866d739c9b8b128dcaa5cde4dec5247cb7e9357f7faae51963e5fafacf6be9f6beb92697ee6f5fdfe26f70f52ff8a65ef272befb4fb3f939562326ef0e48d0f9f6459944fd5da4d3156aa9269fcac2b58bfc9a370f3bc2c8b5d2f2e10d5fcaed29d624d5f49b691a1bc44e651fc51b9058b8ca0b9fc5effc1ef9ce35dcfbe27669d9c59e42cff21d7f37ff4dfa8945cef679be86e5600fd9cfa91f797e8307af8b37fda46c1f1b9a732bfdd98e46c07d7f41b0fe67661597e3d18f37d940fa96e8dbec6d2fd9221cdf5fd0a51ad51682dba2755c0f2af165ffb44b915897eb310dec1f441fdcde564a72e958a15760f2757d8a3d830f41ebf89d1615ca60b51329b9be41bdb74dfaecbf709947a51f9a1)
(br 90
(pk 5 14 0x7b2211f1bb379414bff0905cded4b9d6c397de637)
(br 82
(pk 7 21 0x4e953f6328bd519cafca6fd78dce65ed9a33964273a6414d4e82ce7338ec7bd58dd7968c9c6ba183016d3df6e8ec5cd72fd6a6fd8a976e8dc9456f2ad4ea0c76271a0ce9bdc243ff6366b)
(br 102
(pk 6 26 0x8e27dd76c58f3da4da65f82c1bfa826e81f337b31edc97fa645fc6d4ab309ce4dc83fe37cdce7cf69da931b8b97a2b51d7f1b9d8365cad2b3976ad52b819f2b4d83e5e9ca4e46ef)
(br 172
(pk 6 17 0x790d3bf5d877e8856ba623f38eb215aba0d2306da0dc96a1e1b8ce837ff08d864d60dfd9f767)
(br 194
(pk 9 26 0xd2e3ae7aef2597a5f81e84caad3d8ce64b74107aef63d78ddb4729bf4c92f8dc165fa4c5eae2648dfa3ad5e223d6efcb8bf820d19fda63db2a5ae518f1ec688f266fb24be3cf8fa329ea097add8612ed28e86dd4178c9c0bad64d71f237e439313bcaf3ffe20cf4f623c311c9cca0b7e94cbf1d46b17fcefd321afbcc290af2cd13aecbe3384151f34d18edf6df3e3cf8fc7d18f56a4f7d7d25bc63dab65d23e739c1a4eb15d97d060b2fd2362a0bcbff5637e34be2af8a833463b0ee183c2e2b1bff8f5e370a5da6cd239fefad7c3d2e8f936d05bacd0d2990be48e1dbff07c28dd059a972575392155c0f2b10bb67a19c56f3e312c4b1a8fbb6ef12e46f2973b0352c7ab3063d9dbffd3d71fe3576f2e14b9a32ef35e3412f8dcff864e06af9aa35a92bb57297a53259957668c6769f38be5c7fc2ccd7383d23397d9571d8abc2aeda682bf35cd735eed2a3e5e9c9e235db35f9c1dd1c9c42ca77cd2504f65c46ee7f25498f195deb50d392efc4946e6bbda08d2357913cb8bf329461625ffef91)
(pk 9 33 0xc5738c9970797e6541bfc1623896950de2e90d7afbe457e96ba6cd3283c9a781f937177be53e73c44e1ac529a148ee70f837724790f96a966b059bf06c507a6d8ad1dd6abee1f0f5ad7f2683dbf10dfe657383cdfb34de08ce1d8ebce35ec6c7ebf6611cade5fe0fdd08e37c61edae27069e90c3d1c4737298b890e4a9d07a0863d46bb138ce6505efa100f897261b9d8b8341a15603eeafad1c82b9afaff05987d085ca9414fdc247b49306e1be1fb47634cb97e34161b8172e7e0350fa0a44bd698b9d7237789bca4887ce79756905cd7f807e14bd23f6415be3a8d211fa0a73dfdc22398f34e4e59339f07c472c7bed2324c46a4f1a7bc8a30879d260b13ef85d066f8790522652992cdcb14b369afa5193505e447fc03fba2fc44e59a9326c2f688f66f20aebb81834f6ff05a0c8566f5f)))))))))
(br 152
(br 122
(pk 8 30 0xac68ff3af1bb30de0b62ac4f95deb84eb2cde1f2e51130b8cdda3d99495ba58995fa1e863f86b4c6d177690d3c6c66afbc62fcbbb49ed36e81f17c8f263f4aaba21d525e9ba4eef32e692f5a9382946e5126b6059a1bcb3dde90f9f292ae9575886d26ef13a3ef105cb9e5941fbe04e3633414dbe3f324d44fa416ea1bcd0536ff8cd9347cdc0b195052392bc483ba335d7f9db934b)
(br 194
(pk 9 30 0x357fa00f7de43d8dbe7c7ce36c99e34f3f5e4664a936913c1c078f80f0a435b12e07470f2580bbdf8c1e56038acb60797fb6933f615de4a0ba917eecf1a1c100bdff26e3d81f5283fe6688e23d5369392bfc0fba0dff38391de52e852596dba3713aabfc683754ac5cb9c6733f469464ef9268a35af785754473bff4cd7bbb09dfabd05c6e661b84e8fbaa65fe7a5f699a5ecf34a3b05bc5deb9497533c6032ae1f79d1f39c9cf3260572f54ebce3eb0e5501ef9fa2b5d97a3ea4c4e4a7943e742a390d2e01ee9526fcbc125c95becd2145c9ef11f5ce1e12601f6c7778b74be238b31599b4cb9ca72eb951f41138fb9e2a40619d3d76cf2f52e53629a7e44e238c0cfd2791d4cd525f35056c4772c2ec525fcb7c4e2dd325af3b84f431ecd36a74a71dbc6aa78f9d5ae101f5f5d9998b12fbce1ad25a63f93a56e14105c18b66d0e33255526536e9a6032f47af2dfff2ecf18acf6fd0b9289b6033cf4c76da4ec190c86da273390a7ab9552238797a00d52b6cd0af741c7b07941f475321eab7b6eb365d062d5cb655ca35aa0dfef359bc667cac39d569ca4df55bee74bd7)
(br 186
(pk 9 28 0x39f38e716e910ec1f7d8eae68b60fc9877ba1a22decc1fd742bede06c3b360c2392d16ff2d9dbc0d9aa226ffb2f5de9e39a729e32c7b24a28451aec6691af83b17569271a896aedd79a7282ee63aba8cf943b1bc9bd83efb4eb0e4ea130f9924f26f7d86f211b2e258f42ff911e185ccad32592daba87b3b05ed50d166578c060cced92768d721335989cd7cd19d1f5da0bf50de3336e507a0c63cf624f5fc0f9c7df3999742e648e4f03470d77976e6fb0f53c15a7f8dba11cc7d69ce3d67bc65332bd8703158b9e31bc01bede5932e6b8f49e7282fd3cbdc28d3ff88e6485d9af1c5c144bb9c5e4b566761aa2d376937b0f4c8e416424ba9c38cbd0ef75265f1edba93ea78c873c68e4bc1138338d044a035e7f5c5f2705974770d4ca78c770f7c474b25e144717dec84e64b27c585d3b1aff6d)
(br 82
(pk 6 20 0x1ec76e749a8bfd5bae73bd9270a43eecd161da4fc62d5d5d6be18f0e524d1685648f607328ec07f19238b69ccc6e78e5c8e4f)
(pk 9 33 0x1fe723c0cdc241f2c7a728eccc75d681ca1dfd92d0ae1668e301c373956bfda719c2e5bed738378dd0484fd720de38dba8501f0ce2dab31e06f415a76ba995669e6b8dfb64782d1f15a092d9eff0d27afa1479d70067a7d2ecbe2f1592dfb0516cec3b2ae837f93c17be3b75f4ccd1666573837c58ed5b5d6e9da4ff1c98c1f3334e21c9e1770bb59af61ba765c07d11b866e6d58ce254f066eda23707ab41c82b6cd0dd7c768ddfe7ad70190a968b1e656860f2f92d1607c19bb4ad04be4b4345cd242b1bb759a8200deca2b68621de9c7efd8cc672587a8495ba8f9cb1cc2eb86f043268ae947c7265197a9007232f43abba84bb562c1407dba339cc05b98abb99187a347528f07cec5b0d5ded0e626b9ed45a5da62e109cf494e539b74f943cd189eed1cdd53a524eb9ca919a30785d051341a38750d2ec141ea2ff0b9a707a8f0a2c796fb5f6333ac476484755c37dd945eced5258741837f66192e63d6ea0aecb6fb1fdbed58693d0506806757751986416bb07b75d9b5c2fda54963c1a96919d86499c59e475b99da340b42172388a1eddba8ee864b6fbfd1f4105a8dba6e73cba1f)))))
(br 173
(br 119
(pk 9 25 0x4e93eda599a1b750f46aed94cd0d2b3a49aef15aae089b52e262c6788acde4eed0581d1643e97aa1103489eaab3cda37530f4cdaa8e110daa81439331e95a36d586f24d6e524a6470f46f0852554491c7a0b016c824edc5b3c44f645795fd0507a4e238a45ab5de453d9282f342705b2ac949e5962d30de93b3d5a69a2e1ccfed09d0c68ca13e45d4725c058b0cc05bf845da277d96fcbf188e09cac492d9ef1f9856f2265db19bde323962d30ced38b58aea3662897eb5f43782d3aed1b6ae7896e42b4f13c69c8e5664a4d04967de298ae5c24e2d489f836a4edf2f5cb886c0a5e84dab34e75a5d5387196fe7d64b330964f39191567d65d85f0e07c4b13287c264c3fd63f2789e6f160da6897d4eac385c07c360b0cf6896b88891ea8266afd84e4b5c4d9b5fcc5da5dca1939a2edd8cbe608f376cd993c30f)
(br 103
(br 125
(pk 9 21 0x392ef6606aa7245c0693e68e79da49ccd1848cc158563a74a671ecda4767f38cef3b643e341ee49e6b50ba75064f7b5f6a45b820d79b7a33e0847cf919063ff244e7989b963d8d1b9e31a92e9e0d55515b16b2e17ef3c65d2da2a580f1a67eab19bda59ccc915297e619d1096353ccf3706c2e5ed508f4acf1075544dacf7b0693835bd12c3de32b34c2aa6f7b4b418ade44e47eb056939186897c974929ce6e5b9c66cc1a1bfad7db112c9562e42a5a47b229309a5992373f0ce331bb9d04562647e1b92e6d10eed0de7f0ccabfd8670f74fd673ee581b83e719cb0bf79de34f6dce54f683de687c6d258267f5473955a5079a5cb366ef395841c63f779a557cef9de5fdec9e3f2e2369187f66c6ab5a99bcf3547086dce3ed8ae0cf24ec1ba9cd2370bbc4caa245a859ae2d2956270fe83cf037b9c64db139558d8d5f)
(pk 9 32 0x16221e89b7c666bf97df61a1b5506f6b4c0df1aa84c36962b2a9f962bf19241afef99e679f8adda4b1122bec5c83230368a46f32fb7d7f2fea41f88916a4be6d0737c440e6d1ccf2e93be661bce5742584cd48eddf93126d06ec91444dc2fe6523e30b94913b4d231f97415fb5be2fd53b75683548add4960747005125d73a5c826e8b554f288441b449be4274f28f9bab3ccd995cb3d0ed5575074f1ea88795211cf5534444cd83dcb328ce120dbf80a4a8b2fddb3925a0c297f09390d89de47aa285591597c41a7878be519106ccc9607c5983f556c4bb499405048d9b3238ba444e170328e225e9f422b62390e37429be9e27a58ac1eb722c1760a0f233adbe2eaf9058e500e2e053b537becad9700a170db2dd57c65107aab7c3375becbd19c0146d8cc5c8b5d1757c0f918f7a473878d856381a5c36b2a925937856ba51b12f84c8db72cb39d6178319c69233ac0e6d29a15f60286d2e0db328b8ce0f67f6c5d11e88cde319cbd2c40a1b2ff91fca5f45879747a2f8d17ccbe4ed52421ccc587937f7b))
(br 139
(br 191
(pk 6 16 0xf2df0b376c32d37094d16e72c961f1825beb6792d8ae098230e8a2dc5ae15aeb813bfe607)
(br 223
(pk 7 22 0x6fa8c1015e685795897d06aa8b1f45615a0d0501494345f7351551960ac8bbe4e7345fd586c6d34977be1a8ad06e49290720f97a1923c49649c536fa89c89d07ae2286cd21a956c96e19f18b50da28654425679cb1398e6561222c19caecbe1907)
(pk 9 25 0xf215c7e17f7c4a2bdd99437934325564a351cdbe9d0c86fe112eacb63c94e3532bc6d30cd29c8cbdb9a32bc6121a1ab4daac88a78cb65b9aad655424ecfa47fe49e692b1d2795f4555092dd6546082420f94c193ac1df2c9584514cdc531689bef3e3fb1e34986f76b9c563ad87ad39b5d71e44ac86f06ea9d68545b5fcc07f66085cab869cd94560e3921f0daa8b7f628b87cadc5f6916e070c8cc07b25eb9cda25ae386c92aec8a79a222eb926be34a988bce418b2c8493cda076b95b4571739a4acce329e56e075c48ae73175fb4113939daaa8956efb45a5c964f03f8de71699566902608ce07209fa5c33a525591d95ae20b2a28d27d35db30d2cb760d5320c5824c3a2aa82df5b0fca534586a8e53365f6ba74fbe17d14cbce32acf8c32b08b28b5daa9cfa29745ddf0b88ab091689174b0866fdf396bb482cd6e5d8d5e3e9225275f58649bbe5d5142856b61273128d4596f062c47e5ba89b516e7b27212d72792d76df27)))
(br 115
(pk 9 20 0x2295aa2ca5b092143d9e299a67556b291c6e27df01d23f3bb187df19275e62b92f54f3ef15a8a20a353b44436cb76778ae1a5142b9573f88fce3bfaab5b09a710ee976a8d53bfcd0f8ca1148b5cd25b247df5255d5421f9c2451f91949c69065b2998aab763ceee8907cfe64776848ccf4e5b0d938dfbbe91149d83ad07f0b946e71a468a5b5699b5da0622be9dec3d9fc32ef669449cd240ccd87f5b5db9f0ff9e1bbb4e9075513971a2668d947b33360daa89fcd94ac0ff6acf2b0baa80e66f364453bc01f45b5ad1b8bb872b5944e1700f88dfcab441b5b28d93f0668a55c1ec39bf065b37fcb84b29d749571a73a9865760d303e91ef9475a3f9be4a2ad444f1a22c29a7e65bb50ac9466f2535d85e7e53cc458a51ab30c86af420d14fef315ec43bfb61ff3f90d9bf1dfdbbb1572b5929279aa06ccd546ae12bb272ae79e43c1b835f)
(br 105
(pk 7 21 0x4a69cbd1388a0e822391091edb301eec6e852dcb65c44e1c612a91b96e8537ad709ec9b319da48a97116156c168202ae25912f3739717b0ae23a51b8b8e6bee8bc7e4a25d03bcc4e33b29462c82961cc9d7281daee9092d9529563f3292c6e5b9cf760bdf)
(br 109
(pk 8 27 0x3369116d43251bbc264fa029492fafe0b2ae1a96e13f5c9c675d848dd9e229de36a2eb824abafd236a4dbf35ec427bb05f903febbbcd2cf2b13cfc454b2dc246ebbd3195261bc3fb69a4df9cf7619195266fcf559a48f2fdb1db2dc9e1bd05c39617688bc676e9ae85afd6e7184eb995764d28c3237830bee7189c3251ba70e30ebe519c91c6e13ce9664d77845ef4db10e2faae1b89c71aab4c2b75ddfe4aae73eb2732934ab8657f06ed40528cb7093f88acd8ca43835cf2b3eb41328642ed3269461306158581f34cd78c40c9329d68fdce69d73b655d923735d3cb705615eba2b559063388ad5ed2cccabb4729ca5)
(pk 9 31 0x1160b824fe89e7ae096d229aef6592dde68b2991035a4a6b67686c8fd335c1347c65c41abb6b88dd65ce36cd7c1b0b0be3517d15cb7dbb46e4a6b88fe320ada1f328447e8512d3bf8daef2dcbf7612bede3b2ecc32e4afe53035e4a5590552417c399a8a0b7688edf9674c730d8ff5c69bb1bde72706ab25b1ba0aec728b28c439e356f996c341694f194c9cb2e4890e4d1b569adec429cfe3d92ac4445a20da4cdb9e69b28b33fc9e56e533c9384aec5ba2c446a3daed6c0d7927b679af557f5f114164ab0d13bc94fc61edaf65daf25f00ae7f19e44aec1678c9ca31673b920f7139c7f0b72e076796e1bc9e4ebb25c49a6320ce2f780fef74514b63cf8dc91f47e4e69092dd9e0b6cc0bacb937119cbebf86a4badca2b6cf2fe1779ef2c8583facba82d52f65341779574986a371178cefcfd716de49e5b939e4a32dcb65691122b889b42bbab9bca70d4356068a78e0a14dfa4d9a116d4ced33662745aecbe370b96ecf2d84c18f679059ec37e304e7aec672e27b4108f8c1c8b272db29595a0fc8c13686f2ec1c9ed7678da97257b1ed656e33cb71f8fa2bb52d994944eb24be9f95d)))))))
(br 210
(pk 0 0 0x0)
(br 176
(br 122
(pk 8 18 0x410360af906888945717b20dd8862e27252fb7d2e3da28ac3c0b07bfcdc42c35125d6d76ed0148244f6e46919c933b51e8929db0c4bd55c57a4b9b81e5f02945d569d24fec93df11f211f270cffe0b7ea5c3c651a4b49b97ba079e41bbf26476b2a82dba3603edf43394152eff349ed2c8e8fbf4be02e79e47d69705246b61c6dd13c4bed042fc15673e517a7ca5b91cb905cf5d)
(br 186
(br 144
(pk 6 14 0x3a60a073d48d9e7d7ba0bf79e448e6dd27374977b1a32609c9289eb3ff4c5ff1e77dfebf3cd9)
(pk 9 40 0x10aeae09691df463d067d61c2e2f7bd346a659ead09d1c4ffd0b7af26361eda636c3f381ed75f9875aae84d67769ce5dacc5b73839a745a8829a6bae1bbe97d45160de1c23c2f7d1fe9c61a4d2d5df6510b9d5d0c8e8569b74ba0b9161ece6b96abedd11269cc8c1a4a4d6ea46a64f7de847512f5ecb6395fb9dbe1f2e2f4693eb1ff5d8a58506fb26bbcf031722fd2792a4ffe1493ad3932a0b7cd38acedcbab305e2c1a87ce7ea0a1938fb3ab95749993ae73414313b9cc5df724e564beaf93517e40788eb85c9bba3b6f6e747d1c833973791cd70f7fafc7b6ef6821b277e5c1e4b34bfd741ad77fb7444f6828b13f9c1615f6ec5afd7dbb42f0a0f071edfe97a23caeb7436918c9d723e7c145f514b93dd210e9a43e9ca1cfcb5dfe4a3622498e33148f7f97cb09ce0f8be6567bfc322b1131edd25e2c260ce9e43e21d5a27d1a49af692b37b07cbab3bb5394b6dd0388b9cd234241f32464df5da58f1344de364a8b61d0646105976484dda91b4e0dd32249734e26ae51c35fe6f95a8f061e51dfe91c16e06850911d6c82911068e3643115f5debe41523c3a993bd6bb07e8864c5dd3d))
(br 202
(br 160
(pk 5 13 0x20dfc8ea2723d24d6c54896924d7f04e29a75c322fe2774fb2225e78b7c9)
(br 125
(pk 8 29 0x431e9d7f2fa7a7359152d9e371ed484e1a38ca92a46895684b37df0dc1c87ce25914352d76d32154c0e7b1ebcb7c2e27158d90cdc24530ff3944ee1781ab4719be63cdf0d61ca672d256f38c50d55c1672836990e444b08298fa9738b38c96171f77c4e454f037ff2ddfc9e11e7acc1a437dfc3e73e5b1e7ea59ead69c549044efa14a4b0e090b3370df9da6e606e49c94156672cdc26a661f739b1fbe5b7252c853e952dffb9304cc3bbd1a49c6412e06452cc5ecdfca43e1c631e69c6f44b12596a3c9b9dc8a0f1e2352bdf37d59bc99c6fb55afc3f6d46a3536c1afaceae03e82beb85874b3679ad0ce7c262ab0961acfb89cd0d5707f6c6abd3dd)
(pk 8 30 0x2affe6f62dd2e580a9187dc5a7ba0793e182e0f720b8d4ee83c0a8527839fe43853eea281ffa0175600b23ad739fe72d241acc457fd103cfe23c339fe9705cb513917ea3d26ec58369b6349173b92341ab11af75ab434ebed5a8b73f91f7fea612c7f82f2ad20eedf66e99c3253cf117ba6e8151c82bf9cad88e1c68b5141417c534e5adfc654db39397baf2f60b8ffc11b867862b29b4c32725ca21fc83c49d56f11cde7ec788918f03994772dab467fd06c7d5990d1c8a9d3def8b13fad5ba730fea334c15f9ce42acb6a2b5e9146e969e1c0d3f9bfd30673b9628f36de3fa72c3c3fff96272f74df723207ad5fe5378bb6d309a6a73418fe6f8d27715571fae73cdffb3d)))
(br 185
(pk 0 0 0x0)
(br 90
(pk 1 0 0x97)
(br 160
(pk 1 0 0x1f)
(br 194
(br 106
(pk 8 25 0x7f8a955fb68315791b85be1158bffdb314349576a61d4ddf169f2a589f5c853d591dbad35c691a5f6f94d64829edc505c2f2246baae6eb5c3401f2280a3dede1ee2c53e54ece520c9bfedd2549718320eb4ac5cb5a4be73fc357f0baa5f6825f89c6ed18b66bf38f65cf23d5d96dbe4541a09ecdda94bacb28833d73a39aeb537d1fa62f8ff4b62beda6b8bd80a3711fba0b269afce6ba52a60b96df0f)
(pk 9 28 0x977b4292cb6cf090d12f5cbf7f81b7291c4737f5dcf87c58f07a6e63c772d8a72f26238382675cb6122dbda78f61e7d23749eeac090d015ce2bc3ed7255ca076fc11a38f8ff55c2463cf6075324f4b87d6bace7b56238781e8f69ee8edbf6096d65ab5327b796e9065f3d3743dae3ec317d23ad10c3dbabd3751f03c8a176ebda83e518699c214df747774a0a5c0144e7a0d65a6bcf93c130cbedf1fe3b7bf0da66be799405253704eea170f8c3f26d28f9ba1ed58ce5e81d5a5b648338d32a0c9b67ffeb3cc39871a91ee9145f774f43d7b1768312fd1706bf42eef22935cb2f4f6d21cc344f241365a662a086ebedd72c95be1e3eb86b61293228eeb2b5716d3c4f15c4f42bf5c91a0d5f8aced838677ea083dbe694abb1f2b9f20c93120707f2cbb2584cef9ba9937c130e5c259286b7ccee4b152e2b03bd8f433b7cb69b606aae7ff6dc95308582e1f72494f65b48c129b75a698fd33a5e7833e2b3df620aabf2c16d3ddd7a9))
(pk 5 12 0xc577bf94ab891cbe1d66f2381e051e9af066ba473a0144905fb))))))))
(br 194
(br 125
(br 112
(pk 6 14 0xd2aa7a723a5ceb76df9f419938dfefcfd6ac8ef4edd4a0c339f4a9d8f76c3794b92e4dc279006ef69e4855c93ab0ae156b342506e4bca5c4ebd)
(br 66
(pk 7 20 0xffd69ca9affa4ce592787863570bacf6cff62d9bde221f6d36ce4e5b17bcc514dfe13cb5fc2e35723ce5d60bbc669a6455c0625f973a62f50e5c9932f19610b8acfad1ef1283fd47bc52e230313c13f6da56b49d8f612f1f247691d6926fcc3da97f3ae983)
(pk 9 27 0x1f4a7872ae23ee54b0fa9e0baf463cc91ec59896da25a3887ea84b592650526f2ae73e2393f537dbb4c856a9bf52f7cf89685cdb375c95497066fa182f550682dd79f1841797de0191e72417eb48cb089dd42cdd678807c904b51932ef5978a156a133e4244725b69a79c6d1bbfe4ccd429573b67d6da07934b8abaf45ea78aaea9be8e4790c6927ea1b77e9915775f186d3ead7c437df3e498dbff0678f9213207e709c8e66c1b92ea7fb499a6d33bc4d8f5f905c9033922eedcdb396ed9a4e77f932f28e57b25d0a4f7f94dcedf3f5a41a5c9ea64f65ebc6ad1b49c83474bef41baae01a4627417511390dc97ce83e11fe6fd3a7f2aecd73a0ab43b4eaab9ceb519d44ad4c388f6b06f255338dd4e9eabc51e13a0bbf920cf0de211c572564352b7ffeb09c6923c764cab5c2b54192f871b715c9414f2b0a7711924148f6cb8a6d926564ab4b89dfae908f38a35aa3ba9e7c56413a8fbce79d1469d3d1deabdfc86bf2e25ff249d8309aa0ed53a2723c33a745abe1feb20d1e2d77955d55f)))
(pk 9 27 0xfd1fa37df41d6906da4a5f7e89f545f5ebcff89c5694ea5c91397aaa0e247f892b7752e5ea1910495233bcee89c81a0959fe2b797ead9068a66a384f2afe89d9a7db68dbe482440305725ee929fe327f63e2412b7db036c4a3e10594a625f9f206fd4b916a7564319cda64b7c8af203eacdf8263e974296c8ead931bebf00c950c96ed6ac078ff388f2a8cde2fd1efd17f34e448bf220936a1444820ee596d9b2fe5f26bb4e52e86dff201914ff2b2a52c95a403877ba1bfaa5cb6fe522b85f64db72d8a228ac4fc97973d91a4dfbb4a3218bbc0c8f2517c891465dd17cadfeb700f0c9697792ab159a5ec694b97a3f45c2b81db47e95f697c944e7e9064c9fabeea33c305c0e5f1352dde4f13b360825daab88957743bbf80334f247ea38f4eda5ff3844a64a25657e8bf6d499cf9f19fa56987ded1f655a86fdb06ecaed94c8fba1befaa952440755c691bb7e2685fc82bf39d5537f3a9ecac072aebe61fff3d))
(br 182
(pk 9 27 0x6bd1795b21c6749f389f0add6692c4bf19e3ad19b45a7105569ae4cd393794935d6ea42798fa649378d921da73ef688e3192bd0f477bdeb97ead4ecb8f76476c146fcecb9da9bc6f5e2b155c9791aa40ec55d1ce031e94948cd607ceae4dfceb0a3936b8e77b35f921715bcea3006d1957149ff1573d0e3096a393a2515d288eb46728719271a740eef54cd51bc49a5cedef5eaf449bcaa64c1407d8ae5bbcd649c8d7f53275890f5e303bfc7620e1acbfc833d7b159ce0ab3b2aee4a599fe9bdf5b995bba214e72e2af7f0970b24399ee5ea891bace638c7275cbf79324819574189de3091595bba73259957a4459c1777a27b7e765f81c975438cbd34e4eae9e3937084c45a077f29dd9bdeae4de759266fc4e3d8b97e726c47b479455772c75ae8deda13c4f86a3115174913cf455ffd64dc828bd5d418bdf19ec9505442af52b41bbd3e576de4fd77abf62907621be5dfeed0277cdf82a2dd47dfe5b93196c9e3e58b179f196f92b7)
(br 174
(pk 5 12 0x3cd571d947a4b966b05f92724897c3b2fb879c3acbe3d4e934df0f8deed)
(br 188
(pk 9 28 0xd8f1ece5da12763d88f3bc3b143fc186e7b7fb5c060d48af240ca2f61580cdd657fac84d52cf24a21275a5d87288ace67676a7b147b115cd67924b9cbbd3bd8296aff478769a410288e44b3c91ec719c973aad2390eae49bda7673ea4b23c935b3369778dfe39fd32b7ca651824d7913f74dd4519ea8ca3bed835e0a8e02ba88a08871d8aaf07dfec3d51b90f934ea038300e4b0f3f351ded1ed2d9d6b28e23d49564627c13b47a8243923cab3b63e41f56e88e329e88fae8297512251c3bdc30f18148561e0bdeb07c7a73b39269cd922380a4f4985783e056f67361f6fbf5162266db24bb5559b0ee1588be0a3dd49d6bd12e850384d50efc651825ca8acdea917b85de97a19276b37bfe4c0508e68c2545e3325671bbd5d873b2275b69daaa239b707d1612758dd876b1d676f244c2aa593cbd7245eefbc99ada4b97add93f190530ed66d552f49775892ac8c525543784ddabab7)
(br 90
(pk 5 13 0x5c44e5b3280686071e8b74f7f837aeb5dce37)
(br 236
(pk 6 21 0x1dfc9179da7baa3378ed351aef68f22d55c1dd541405239d69e23c091da7d55d5895534ede59da6e3d307c55755c98772dde13789cee4ab8df23419466b)
(br 242
(pk 8 33 0x78c0a4704b22768269c8b707dda118280a1d939054b8ecda378497e13ade462dcf7fe2ae59eaac5db19572358ad4264f3b2aaf8dd1119d6a9d918abaf871c30b7c1f01f1de1c97828cbdac541ae831e973f97eea599aad39437ba5675929d75db1eed45d5f26be22dc773a11ef1ef9661d55bf35c76e5bbcd77bb10c7ff897aa9e4d7245bafcc387757f43b59da70146ba38abc17b6475a6bb74caff25849aef65b59cdad66ba5cb7372ce1fc8b92ed3b40aff3af38c4de5daa553b1558fe3b61c2ae0a7faa80de673cd455d1e4d336c506c573)
(pk 9 27 0x24fd36ae9c827fd650a23ad9be8fcb9ab1176a437c8c866e0de77a5f0be3f9cd52aeba51c8c724aec44eafb58bbfe41b209ed5b865551dbb5d4df9d6cbfd16835d7b082ae85faaf95ab9184bb41c14e5ceb5d76c5bd893476aed49168e7f9b8b7b22383b15cb0de6bdd2aab33d937bbd72f07c3786755e48be76f272aced7255e7097f8ab2e938cef146fadda3df3a3bab2ac07c6e1bc078212ff8288ee7a646eb7dfe7b75eda92b37389e6f8716ae339494e53b1d5ec55479db75feb13e52f9a749b9672da7fb75d72335eb8edd5dee120645268bd674e89c292a3149cab32bfc77051aaca326be53fd87732c6c807dfee1071cafc12c6f158bd62c39dae9fe695b8ba8500c762b668718e65ce62f7589bcb71201f1ef926561d55fe5b84f680e12dd02c8cd644b11744cf67f2c1b85ae07738efc61dfcb35d0dce549cbdd6b839e3fa27146e4aacd4f088935cdfa9557c06fc3afda847fc650eeaa5c256e46206d6833d))))))))))))))
(br 174
(br 173
(br 140
(pk 8 27 0x366170d098dc34158acd4293d765f89c25167d66ba1932bb09976d7621c4e6e7b32ef8f55a66ddd59b744b4319775768321878dcbf6286efadae435fbbde32395977c3d3a3939be7d67f259ee82dc2ef25264244e9d1cf7b43d194bedf9be56668aec506fbe7f0de2c24668f5149c3786926fd38c2b0f37d7a22ebaee860dee867a8bf1e8cead429ec8e5f45bc67cabbb75922ec7ae76bbb60f0992b0ae2f5dcca6e665668704328cabf411eef88bae15bd92e3d15c371e87aee0945a0a5c94ed33dda90cdda1987fed569347bed9f299619ae1ec545843b7e196693d76bb8f704671385cbf091bd1)
(br 160
(pk 8 25 0x1942356aedd99f2934ab93a11896a4f68647ebe9f586fb3a0a5aeeb920f6984a5e0f2791437baa0c24c94a5d992c1353160d0b068992979278873ad057d87f2ae76c1ad45e038f7ec4df20b1b4422b3af916fb0599225af84ccc1561d79a078abdd1397ea2194d3dd2fc37b7a4ddd713d05ae7f1c92256ada0a2c244e2387b3fce29d5f67b1fba4960ff153a5190f4cdf96bd7b4226643f21135d1cabdf4336496a15b292c9e8b1f50dae0f5f46f09826320bdf)
(br 165
(pk 9 26 0x34d063f0cb84d30b44f761a136f93ce71bdbc655d0425aec50e722118cc2411d5cd3154d0aa3e479e72fef04e8a6e07024573d89cb682536fe79bf7103cfae0cce0e7553a55331612289c6dbe29aed9adf1591288986815fc89049bbaf7a0c1e7a5f808eb4d71b278dcacb08bd9ebb20c2b8683cf41b86cac439ecfc6ac9233e93bc1ed36284dc2709571fda652466b38de779f8e7ef6ad0a55c6fcda83f93aec1e2233855a0ba44575098bd673bc6f6a228d0cc6e8375837a7945ecac2baadf8d782aa4323399b1f9be5b4f1ee14a24f8227a5b5678c76705d754db6258d808e888eb8fc328e5119864336917bac70b4a2c36d5f93c95ad24f971e5ee5a79569ec47139ed92a678c250608e89ae3634738de67d5198470f8558fca251ecd87c7b64954fd9e8325f4946a433bac22a91b35db0b7a1a435a2d5f93f9504dcd5c0dfc251aaea276ac361316da47a3daa96d87caa7e1b3668bf2df08f8ca2a67942a88d07f1b61f0c8cdd60dd49441e6e8a103330cc9755498621a99b30dc9c1e1a8ce29a399e24d133cd354078b2af8c66b66f1f9228b8903f1bb32377)
(br 125
(pk 9 29 0xb522a588770becabad4673f8dc0bd6637514f0990f094281c5e77e78f72cc7b0cc7e2b68d54b27b7ca26e1219eac856ce1883df3350a37275f856b7cfe8b8a510cc57bfe455a22b2fc4b22f2779a4bf39e6955495a82d1c23f385f54f4aa1ff9c3df913f79cebf5321277be50b32c4abf6dd43f9e949766e49e6599de954caa78d7d5b6ecd0e08dd8a4de0f4150b771b1e3ddc6191d9a3df782c5fa983543f2779e8d0acf18a666126cc96a96a671bb302d2292a59f4aa56d8cdee58273c0f29a55837b6298b305c238b5d5957ba12ef9442719eaaa5ab0919c337d7a259787fb6cdf4196d7e03dddcb1561e7845cd6ad6d8fddb73e28c35ddb30acf43f8fccd2bf276c0b0fdd0460da5bb55a9d3d93c2bf23f5a9ac11867b67929effadcb1790a2cc4a670bc8fc9691e546a8f4abde7b0f5be339fc959eb55b6e5a987b451fb3cbbb48f417b56e88ae78ba67786c67e286da99f77288b9dbdd37ccce141d513)
(br 210
(pk 7 23 0x163be15e2d102f92b774e69700aeb320fc13352c0298aeb7b053bc9591df1d77df1846ec3dace551bf1bcaecb6850ca522e298c9f1a1496bb1262bcddc11648c1f61f64d539bb5678b2aace56b9b75f5afa17259ee5989bea4a2b38aa055dd16df6e93788cf18954a14b6bbe92a8818150c957762b7c96d5a1576a9510f07b45dadf78c4c3d37)
(br 230
(pk 7 21 0x1e85594c96bb8fe97157709fd674e85c9a1ff4d7722be84ca7ab7c6368290a3d111fc96bb80a37844272cc23d228c11f1e9a0a83014264903e2c4b325168643e135dc4ab304b7c7a5328c051fc44d682cf37)
(br 70
(pk 6 14 0xb78a1b2fab38797b0dba5fbc98a2609c5aefe3023f183d83e6b966649da3af152e21cc9d35481e052889)
(pk 9 33 0x15424eff203eea1b0b95bbeb53a40151d0b0d6af22a96fa4f4c566f7836c921c592caa34f2242e2682047aa1762bb43c4d5acf299292d2e8b110ddd3b6ee7695446fe51e46976a2fa5c2230e7f64496ea493e513d45d6b102f9a17cb957797d82af846c1bf0cd52797a5c4888c02a773475f0ad47691dd02db393416a5c1ee13ab80facee923fbeb7f2b4d3a7592e34fe5222362ad49229ab487d2e4f3dad497f602bd6848888d923d90f9d56f57563ceb01f5a8b81561a55d06dd2655a123acc94f0fe2e66c7a73c31571979c27c8da9c02de9277cad5a64b35586ce6ea278cadb5184a0c1b02b144970851d5095aa0c497570b14690c360f415ba02bac2e2614e1b4b3258a8b793494c23be7b27b741e14e9d62a5d9a82ace169d5dd4e6fb27b0f86c692f07b7cb895d525827d91c96c525d3d0434c9bbf8c0aceb66bc81496172d857bebbb14dfed2a9e869e566f2d5ceb0ba8c178b1328e0f8872afd8f9488de0bd487a124e63f1167bb60a5194c0521ef869b90c2ee904bc8ad14f9c462898fb3afbe3259d376c3e43328f4244c133faa1eda826d319c1304ed43583e23289f947ec27b4dd069e9b83795b56ee1977ea549))))))))
(br 143
(br 117
(pk 8 25 0x389fbb317c6f75269474559b563cafb99172914666fb0b90ca68b25d7c26dd0bbcf8c8b2fd49f6cd4b1053beaa7496bed8f594a42e8e7966a095592365141a52177d92ca27eff271e47eada224efed1a6a283cab6c78e06ed994e61a94926a523b629577da09b8ab96dbf68b344b372b7b437fcf90cbfb1e219a60ab3aa5556b4c7ea677a382483b882d03024dfff5c0d9ba8bbc766504aae2ff9bb48e8b289935559827ec132918a245c5fea4dbb)
(pk 9 31 0x7517c0e1b0cddda1be2827350a09b14bc1f9bc197a0effeb437acc85aa752f8ad1c070bc4e372394c967e2ffd6b10cb613a87b15df452e12d45defad87db099bb359c3486be7f8791c47cd329110fb607478442cef0dc6cbfce3a817a65e47ee98a9a13dd984afc590c5f693284a0a119f5f9a14c5a251aadd25a2dd9d904f430b9a41ec80f4e8cf9cdf8718b5f01c6ca28e47ace4d2588e5e13e90820ddc52cdd1f6e91c959a41aa17317a4ca1a08ecb56334accb2e414d17e2dced604af91e2f84f1547c8db5dd915ab54995ba0b0cbff0476836bbf59a4f1dc6b8f90cd6b8b5c772f252f4a945bb3594e8ceb4374134836be5eab5e6c906b8b08ce63b70bcdf6170d2784dd51f2fffd664347037fc8f0a512593d165f23d06177db350aaccbd239287827ff2889f209e906cbb9e8709a670da871f426d32f92d2e4717cc5668da5ccaea4b0b883cdd70d47cc935d2a09ae5e06eca691089cf5426b52697c2506f2acc3dba2f83e2c19482665f22121345f53b744a2238dfe9dfd269a0bb374a2c8a137ec1835468706fc9347dd0e8f87e3))
(br 140
(br 119
(pk 5 9 0x4591c3c7d03d1dad0a1bde606c37ac319ab3)
(pk 9 29 0xac4914ca41ff42952349e0dfe81b829a04ffb24158d30a0fa927934f51638b9d0c2e5e74ba0dab37fb4d197a6b538cdf4db12e5685cd037be7119c3b1721a590d3cea5e258782f5d164d477901bff3874cb0eb84bded36918bae76454584e3b1a4d3fcdf7fb59467a758a2c7687e41aca0d8310ec43c218cda6ef13ac8deb8d304cab129c16c541ba93516e65f4661186f0c9e61dceff3be654322a08d88705345e753cef8d37c3d2de70bb3b9cfe4941eb6c8a4d3c93a088abf3cc339c8737fbe8b1bed286831a0d2f32f48948332da6197f86a7adf34a083d0ff4dcb892a185e3689de7a33aef9d167506d7c770ddb06c183c1b94843e71783c77473f3aaed348704a2ca198b9ae97f20b0be3e4191e4b328ee820b4a268368bbe06c328af8f5a41ef3b34343befa2c96864a0b6b05637522392e8347e8b2405a36d3178e20f418fc4388fdaf2337daa6140aed62f5d928ce0f7997d1f411dd16335925d6643ff7b01a65df5c51f0ca2cac1b0c8744976fe690d349e2707a087125f274fd9cedf7e9e8345f599e4cc25c6e1b35622f0caf3eef27a2de50466acc5cd7e3))
(br 164
(pk 8 23 0x1e51f16205629e7de0bbdd95d837fa4ed9cb12f3bd4c871658ef99a06cf7c85dd21e9b86e251673d928dde01517044c03f38133756b7d0622ef75269e8d03d16ef05b56cd0d04c4b17742af643def28c35ac1b0bbc98a7b9e11cfb436e8f4e243e268de1334b15d24f76c6a0a8b668cdbecf5d048710dadb5919c4eff221bdfa0f3d8cc94531e8686c473b92946c97fce111c6184e3d39c69b8ad1bba1f4244e19f388734e09a97e87a126e7d626d58d6374704f927d7441b07f309c35444786b60486ea36b0fa831fd59f3bb30dcfc438e71b47229ed5a51b5856770d39fbcd2199fde4351affce759d6223046a48b08468372c7f7fadb09eccef7b1493f0acb1e709cdc7e66895391152670c1b0721ad9777c7791cff648fdba7bc5cfd7)
(br 210
(pk 0 0 0x0)
(br 179
(br 166
(pk 7 25 0x53367f18d9928b0ba59826ca0a08db574e8876ebf4f62b4e2a490f86f134a4acef19e39d258eac9172747b17acea8be524dc1b0b846453dbf4379ae7d6ed48be75d7472a4fcf1b5f566ebc7da76be5)
(br 103
(pk 8 28 0x1da742367aa41a6844f4a29eef39bcfc23520eea934eb7ca5e8524712dbb3b7daefad3a4ebadd60c9bc53f8945d22ffb09bd94463b5d038d9ddb0754475d5885a0bd176c9bd2cd6a118eca7399daeb4ebbc3789813d73713a267571155751b1ffae7e8b73aea2613cb02ac4fc823d555f764b5387a408d511a72914a49eece2899d1caaba26fc3e7fce93ab3ac4a739b2ac7f2ea8c55a255227e11ece2ce71e11fc5e43e9d832af7906eb12efdf199255c246cefa9088270f9b8711a35e967228306f519f28bd4f11d0f9d63d99c23ce5c3e3f06f5245e0e3c23f163c9d977561f0dd5091a60bc0c524df9d7c05b5436ef591f935d2823bdd)
(pk 8 26 0x7e8c5ff74eb8cadd05a74526a9677681de06715d3ff562ee68ff5d76b92aa107c6a76b747f329575cdd8fba48caf7e32d45fff1b14e3b727bcc519567ab9659751b86f4eb96df7d7fe1d975d2edeb8eb64aacbef1fe1baa373361bc7f1f2fd6ef3d9157c1b3c896bbf465efe49e308aac14d6925f266de21eab52fd28f96a1241e1f792b06c7a8a1eb99e365429d29e17fa49e2bfd5892c227e19cd28fbc623ba51f1f97cf4514547d59aaaca57b3cc117e2c0265754e11259b449436d7e945839642b829a2f9e32a8fc4cbe7a828b17caa26a29741096bf93c4be37d9c3967a8e55685584a2c362282cad72f97845e4b2bebf1ae2b994beb24d2fc9e4b11459b88e566be37258fde223a6959c7c29fc64447d709dfe7)))
(pk 9 28 0xbaf6d59947aecc36437dac53a3b3a3c24ac5328f4366b45019fa6197d144cbf08319d76276294fd22b0392934d341a156713329adbe8a2f2e878866e25e217cffd7fe314f43daa3db964b3135d9577250497a43fa69a6ca0b08fcb2f07a7728c35d458e5ac4f4b61e7da188e37be2f83dade22f86ffcaad3268ac3572ce2eda74057345b7c364a55ca6ed32bfde2372ee7f906e02d38f4a7436be1eb58bc9a21f2f8bc244cc3fdbde7914e7a1e89ee858e29e8b85e04bacd75c25ed3aa56d4a14aa253a2ed9cc91a67f2e9939e2ab2dc972d4c5dd582ee1ecc8325996b172c169d7662630fe79b9479c39b3de2dd279da9dad59c9234b3c96f6372a5aac7cbcee5987cbd6ad5993c16ace6494c4f147669624b58444b091a7b33fba56927574b89f5552d58d844e11211b6c3bf396c0e4f06d0c4d2e74d665dd49777cb397a1319253287442cf3c3ba0c889e37e7144e2eccc9451473d0f887eb32ced61bceaa4111264b56732d5c4e11e5aa4f69d2db131b5fd7)))))))
(br 144
(br 164
(pk 9 39 0x28a756e590568432ea11d11994d36ef0d7986bb7e8e23121b4821194f5d8381e2526cd47c4cff22098461ee8bf1e79bc37861e34ff8bd1f058d813ba071dbf5de3ba3ed310afc037203f88dd335e8b7ad1e46ce54e345816a12391576fd59c346e2f2782619fbab348371f10fa2c4c9437a742064eb70b8560ec3b680f388486f0d163c43888dd05e702b9bbc85683c2a91361c5cba74d763f03e796405a3606ec8794961f75625f9dffe79ad1de8d9fa741316e723b58126b2ed7e2c37d1c53a130391e0b00762e47e2fd085c95fe2b196a48a5ba0a1ef8425b935ff0c173f8fde59add3586c448f7b1cc1944139674dd4a3393318be4d3fd6b3ac86326e06dab3255aef5db85ad1cf343dd0eea2ed913741cd3ff0e7cd645c138db74fc1b2ec647e7399b744c3f3cc88bcd6cd7b10c6e0c2739de22634f4111f86c7bc55894ead1321aea7b23)
(br 176
(pk 9 35 0xef407120b292172dc82bbda239637fed5a74854dbc91c9e0b1dd764b7ebbcfddd5ba086d265b60e128f836bd1061ffa2c344c8626c67b42ab2c948427e73c470d96f230247776ee889a5fa0747cbf7210b750a725b92c9407918dc3c16658877fa5dde1a22cf25fc978438e210d9a2975664761dab7669d48ddb5a08757bd56a768a2c497686c448ef3ce2a48ee91f5871c487f74ef1b2fc5669434ebfdab0d41b58416b5f8eefd47d59aa59e452515bfcb7430def9fa420b03a8bfde5c26b4b88bd8c39153ad585ee548caad8f2ec89dcfd1793229dec35d267a462279f6e9ceab5a08c7cab9f64dd3dbf435de3676827845e3885ca77786a0a6481f11dab5660709131da44bb2f7eab68826fd435d8c84df68f3e129c68b75523729b3d2ead61f1178f2cf42248c48350c1245ceb6d5ae92593c09378209420767a3ed58ff1aef56b3c3743521ea380e22f63648c85ab5488c91923070d3c5965f9ce16118e287cef46f3a47de4e4356e67923720b5243d79211310fcd15f)
(br 172
(br 161
(pk 8 28 0x1e2f61b922e70d90234383e0ba982f8722f3c5bd9c78f07cf5ce55c0849ab753aecbf174168bab0ead5d8bd9ee7d3375c88e7a19fea72947fc2f659441c173c67a43d502375d336b9ca655cddab28ab38d9e2467f08e6ce6594611b0fb0eb10cf660bc11b93dbc6aa6639c1f59c8e9ca7616453a15d8ef547acf177f91e3b32d625519137a8921a2f61d0576687ce7436ac3d2f0d212de4669b844976d599359ee759cc1f3b48c87c8e5b9b5d601e4da24b3252d2f53948575bf47b0c3adc23b2f47afd866d475d9c89236d52fdbee7458b7918eb0706f21f1fc76832fdfabb39125be8f8f7b316eecdfe75a46bb41cf192244c0921f11a0dd48434f6b16aceb78ce1336b)
(pk 8 26 0xf6131104dc9bb64aa87c379e3822e6e838497e8413bb7e82621fabe4bed5a3e29c171aef5e4bf01db5fe0bd89e36582e6670f6678f4c861e0689133b35f34c2e01bbdab41bf4bf32dfe19d5853cf38d85b8cc8e13459b5fa73e30b719aa9350a85e3f219bb32208c482e1e0797b9c0effa201c6c1a24be1bd1f10912ddd6157c62ead6adde9d6ecdce3b47cbe43803a11b05c3dfedd39bbc33e110d9c1b2f03d4961c1bcf06db5ceef4768f9b9e359117956a89e836121a0f238dc27df3ac96e79ed1f1ebf4cb7fb586e8497dbee4bf739147f42862dd544d9eef1e8840fbbd10e1d5a3ba3f23))
(pk 8 32 0x17f9f182dd25f26c438dc1b0f23b56cd56937bf5ba0d3cd0979220b26d2e851621c6e4767b5610aae0b587724425ebb06f4c3239f1330de0abaa0be2ac6c378aecf083ad9fc2e5631f0be36b28fb350f906b2cd0cbc45eef01f10eecdfa65e1f1cf7a5565a6c95a6b15db561b29a2dce976f99e3e938062b43348857e34c2d663e78fe9ba32b397c46739360b7b2c9c5fe2af8d623daf8d3757d78d541fda1144b49fca0a4d5a8bf1bf576119e30f679edde11fb3d36accb7fce8aa23739edd98add4eb59dfea92c9c9bac427093d888d3b46cbe193d))))
(br 141
(br 151
(pk 4 9 0xb9ad6dce1a5397d2e3743d7)
(br 139
(pk 8 24 0x1448e7e17d74693f1fccd4d87f2febd578994eb748fe17098dad8654d878be6e34a0ef8427fde212f8d0686db40f7ec59f64150d2e84be4493867e5326cca66d8a8b6adde0b0d7d9b5716683fc9479c1b5a8fdac1186cbe1a108dd9078df373f5dbcf99ae1b41ca4415b035ac857de6fb5b8f2341bf6b27da6c3baf84c0e55868b23884be862dd36b3e67386c947777a1bcc8681fe9e5cc4d823fd5d1cc3c9fe3)
(br 107
(pk 8 33 0xfd3f2d99b668ec2b8ad77545e9d7d833e358ba4f6ba6562957cdcee104cba1e6b0586c45bcfc65d4223ca307b15e61b29dd3e2789ee520ee5a03e758cdda93090dbc47705bf44fde04ea90c97086aa39a74dbd9ccb675ac5d222e282c649f87e8f1599fae9e6762df88f729d716cf1f184d292135ccad64d05b84683ff984e096b4306cd3a0a38eb95b45ce7e5c4bd9a09f8c1f938d3c42c3f5d5f)
(br 99
(pk 8 30 0x6f48a1e2ec110e2ee69b47b0fd04b51fd9aeaf686881e6e3cded6e16d0ba46e515bca41b220799a17251135bede6aa1b10b34d61f6a3b96e27bb03cb63d97d8a33d10b746ec16271110a2c36532f55a6d7d8399a77b11ed4603e189cb74bfe8f7be8f886ba3f7dd110e6d7ebcc6770a5af63703e5c34e32aec8f7576a3a2e88383f5d8f8b64447b3609e68975d692992eb70fd8fc3df1979cd69b01cb25d2fa17e89114fba2342f849fa52fb17f78f3aaa2e14e9cc2e59c7b427374fd89647389dea619f144bf9af89d7655039f957b46e1fc1288911c886e6d39bbc4ee1411fa5c24459a361eec86a73e125f138bf05063433b58db29d7)
(pk 9 29 0x410707e64a9979a4667aa3b4b9e6da2da385e9942e47072223f8c82a608c7e9625cfe259f8891d7473f98fe23914be4f0f7688e7e218305d94973accae976f8ca60e334d1d7d59d3aed32ba47f44414fdda1719bed7476f6356f1bec77417eeb8fa8f89c2e215b096b0661b34bbf5d231f9d991949aef3370baf1a8babd8ed291297b33111bc587e8f83dde5fdf2a9541cc94a5f6a97383983c149e3d9d8cdf6458bab7262ecb86729a216d7496d24a4aaba53709113e3e799b8372e87ef9058517448ba6fb488b567b29a8a52f303c1474bba484c819d63b54adb75595891e8328dceecc9e0268ef65ea5955745e91c1ce63f01c8f2670ca44bf1d7356d61b5e6f61323d8bbeea92f523cdec97fb788646722c33207e621c4693a2514b9ce0956b497220bb4dafc69b)))))
(br 153
(br 152
(pk 8 32 0xd04f55ba55d75d4764a851bbb4a748c66d3288cb85f60ba3c1bab5abbc3623f5c33e5dbadfd7258dd16b5f30971b368df34b719b565b411fc327b05bcc968b3acaadd56ad66fb281d1f22eaa8a4c5b09ce928abd9ca67585c8f9d81c6bb377a3348c3b1929c3b47ac5dee16ba14365542fd9ade637ff015de61ab945e7bf2da0da25baa48e5d0e3168f93c0fe33c864d55af99cee58d278cdba8517c9c1bbeff3ec9b6fa74be6e336a8e4be6ed6268bed6fb1f2d57fb0e7b1b1e66edda93d)
(br 140
(pk 8 27 0xe74b9781ed691548c455ffcca7fa51792c6d44d38368e19cf6476f92d6e034edc264bf494ef7fc6cb75114c7a5e4b0cfd842ff9d2c518a1433ce75a5c8bf412ad61d6e3d4591d7a23837be0b7525bfd6af145ac86476263ccb937b0e855dbf504caff3f2a469a6b739178d8960d97a2c7192f598362600f8bdd98d9493734e0da3a8f99a6ea4d0cb143476fb17069bf0411dff21fa6c2eff45afc3b1e44529c353969efa77ec2ec3afa360d395aa689b3cfcb2a2c5eda708682d2920be1d8ab6d7d4ea461334e931c516e91dee834c5fc8f46d1c8db29affe39b505f75e27f8cbefcc978b2fa4dd23b7782ccc09978fdf6dd5d)
(br 165
(pk 7 26 0xc55413e70fbb7ae6e36ad20d49879187b673da3e1f6b339d7e1ba923846dac24a08f97968b22363c6cbf19c1b23d987a11e73499b5dba5de5fa39048fab034abbc7c9141bff35adc1e9d39f54aad624797e2237a27e6d17841691a759b59a451dddb6994682ac5d25fbc9cae8cc03)
(br 161
(pk 9 35 0x1a095d77a8b5b0bca08ce538dcd9a0a331ec7e919d669d042685f3458eb0bff77bc48fb28a7192f23fbeb89e3ce79e987779b93ccb56bb4de25e171c9f975fe193d39c3f47e93c917c63a4f516ff0efdb0592ec8ba3fbbd645dff115d81dd20b1fbb4b6fb39fc6bf0f46e8b0978c661774bfc17be68518ffbc65ef10580dba1e91dbe8219dbaff0cf04cafd66a3e2691c36c819ebc440f7ddaef829aeb532bfdeae3bdf354aed5723e7f6ac378e2ed7785de25b6f9d876ef76b3526371fbf5be326ef8c6f9facae9fe5bbacef3a5ae5d788647e47769edfbba8fbc6df4b1fef36432f1b7d05cefd8b35c06550bcf1ce230537e338bd0564a76ebcc7269e78fe5b8dbbe531204e7a5904cb6a35c77768fffadd01823ae3fbac23e32ab0e1df72f328d07a964037b006b62b77cb8b28e54e7b1e6d5b28dde3d4eaf12f2b6c4f3b2769f9e92edf6ade319d769ab3c65123fa0a2e3e47d26311eff8e5be73f8c8ebf6b)
(pk 9 26 0x6b86fc6df5a59a89d837c2c3e2ed9de20b77a75d238bb41b78cba1dbbcd56524f6e75aba5e201eb86fc2967f60d8da762e0dd688b0904e0b9dde01907c978bbd2e177a9ca5b9461708ce437543c6763d26f1b0efbd234e9492aec3e172eaad9076ff5d25923b2c3a75628faa48217092f01f3ac17ed415e370b9c369a2cbc5bfae584a30c6c44526acc4f05105d7374286fce34e1367b4fb482adc6fb9d9e13d73d96e36d59ce19f3e88462c8fe479206248e398db2964d7ff391a34e1b78ac49a1b1f1675c6ba6d94ee678b935dbfd226db59c2ed8fe31b12a9be73eb3aeed7dba4b6c53951d33a53434d46ac7f39ad52f648c9a398bc26a9e362a93d9ae9c673871b7c8e6b0718922768c9e8ab84ce5649ad30ca0aab053eff947836a2bf0fd1bfee96b8365d52472ab1e88ac4bf5d3f0e5ae1903b4c45e7149bcf341c39afab29ab4b2729d2694961d231a4778c72030fe2c4b5d22daef35a8edd4baad35d511cf59bba33)))))
(br 165
(br 160
(pk 8 34 0x1652eb72296ae6972dc8eb524d37bbd0f1e1e0c9be746b0fac483be96b58f23cf23279d35978ba8464659cfeecc84238602d1af128cabbaa7558f0794c32d32dc8523722a87326f14723ab0c7f16ffe55c3eef566f058c46bb308ce4bcb548d063154a748426d7cf0f1cb881c98ff0c8566f563ddeb0f9cac57d11766cf08db425c869e8f92d44f6826fc56d860dfe3bbc49beabcba91e39bc33c37921f1c4ff4de1470dcea8b543aaf67f9884df0c26b71fc4deab9fe4b61c71189571fcb6a49e3c3e0b77a3423c319588b68423066476f069057491d6e0b1117adef14b81f2fa3896f218375845b83e0b5f5a72a6a72525672c23f83da61921f1c558f77a11ac484176f04913be89bc0fbb310bad23111bc51428299a87)
(br 166
(br 176
(pk 7 24 0x1673b6972d98bdb11249af637d1575ab8abdd3b4dce3611acced9b9490e3871af59f882c377230fdbef0249209766e71bdddae23c250e6af5ca1f9decff8b2d5352c272ef588e2525065b8d09247d6e23)
(br 194
(pk 9 30 0x78f8c68dff1431f5848df1afdc270f6601f333c8790f3cb66be9885ae39330464f438f235c2fd3f9c305798929a86f1c5def8d1f3363719a09aeb6cf766e950f641161ebbb37096147ca6823fba4e5ec2cebbb31ba119961749d6ef5d47f06754469d1b32f28772fd35fc42f1a8ff793ab22b107c2724defad0ba6c42c3e2b27700cef5929cab8559463fbc966c4efbb0ccdc354349869e81ed95a8abc17d6595f9d4f6b6c5e375c4aaa679933ce986f07c3423b806fd748b0f8df45b86a0c6e0f679cafa7b5515ac96dc21628711aec6e7b07b857d2dffc8304e3d1b84fd9f096d3b9a8673e4b7bc0baa11817db25be603ff5f281704cd1e957394107a18bcf6a939fc633bb300fc19dbbe99a233c6164bbe52596f5c3eff92d76d55ced73d9986dbce13cb356496ad415888cabbb647c11d55d92c859aecc3fa3ad8d3cff31a79a44d7553cdcbb6fd24965a7ce229fb5571410f16c2bd716fb69699e16ad11830adf58164cafc832b56e76e083de61b44b9f1b88aaff8f95dea871b77)
(pk 8 27 0x4120c3e119a0bbd1b9d9fd63f7eb0ab829af6ac3e0cf852e230cdc275d9c77722dfa8e68717d7211afc42d77e97866191bc5b13ba97f64eaa1fc5fe58858e158bc47d333e576c37b4c33b27f2d9c17de17bbd6f5dceb41bc50f9067114389293c39d611ac5ce61ce234c1f3c696ade538d5ddc23929caba5a39b7b8734bea13c7dec3e0f508d7ef4682c1abf59c5b98f34ed856f5f4460d7ca1c4cc861a26a9050472e709ec07cbf12587c87ca35bc233334eff23a87f3)))
(br 172
(br 152
(pk 7 24 0x78d37baaaa5a362c78873e57665244948c66555b87dff07d5ba5ab3098369755e72ac580342a993241e6fc8432ef7ab949566c3a2c492f41c1b37093444b8f6aa15de9568a2dbe03e91ac46e0747)
(pk 9 35 0x1b4bf03a154bb311d37a08ad1f7ea5cbf038c5a654893f2c49255611e1178260dd436f6ddf54e7118d88b4dfac52e2497faeecc7a51f8c04eba15248355738468b56682f7a37e07a84df89aa01bf5deb93c8fd0d9e2f292f1adc1219e46eb30e3c68611ff2fcc3847f5957d7179c2c5f269bbcaacabc8d063648c24bdb9a1c03e212dc87e0a4383cd0e758f5ffde5183c492879195595700c6dde94967bc554a1f0e37824ebd1024d0eb3b3dce1921e12d5cdfa2c7d08d44a4825439499734e6e3bcb6cfc6d9e1bceb36806191787f91bc6f57292215b9de6fdaec3d50493f3af8442d772265106d16fd6b52d7c83607d43bb30de2d5ceb70882851f42aecaad6a450b45fb4e43077499187b42b08e6c4b12fdbf39ff459919e816a87518ee433fbc5fe1900ccc41509040e26f22fd3fd2d06361b92d5a11a2d0a48c896e7ea20d84ea81e1b471b4450a8b513aece69c2fc6e5cfadfe532c50b0eb3aaf90492e3712e362412b723e982706aa5503c5885c2ab473c9186f0463623ce0daeab2365bacf0d160f113f7ca88b77306dc81cd380e8e59e8730fd98855787c777))
(br 224
(pk 0 0 0x0)
(br 140
(pk 8 23 0x9326f19db1e5e8348906148e42417b1b39137ce81b93e18548c624b3e521f77af572929d1249efd59c26b4d387b423baeefd97045a443b56a64c94eba5167b569a707ab3f21dbc520c3385ec34c55fac4ef42360dceadc1cdaffe7fddc8e2b06afc421e7fbdab46d6276c4de6bf8912149bbce403e7123c30395491260a0b0e5ef9aac346d4c857412110e0b2fd59a4d77432466efde751)
(br 176
(br 194
(pk 8 33 0x4296ee77924c099895bfcb68209bb81da7267a724e187acf3cfadb2f6fa24c4d48edebeac3de7363fb33aacbba6f09beee8e1e84bb32aefb572fbae7a778f935de6e9cef426ecd6ae5f506ff67827870396fcb35dec03e1c6e1f1bde11f43270e3e9aec3f39eda61bc1b84f3ab34d6e3db5f3c3776c7af21ae7123dbb61b52ad01c7a8536c86cf26d8926986afa5ff7ae703d51a48315b14d71243bbd49151f0790bcb3fe9906aeeb703c4ca909b979e6ac1e8fbd8b767f92aaa5e50cc78b2255284428e09d0f6623d68f7ce670868416e92fde4857b5491c628f8ad773e97aad55709dbe60697738691)
(pk 8 23 0xd713053b31bb0e492381daf77072ddbeecc133d21f828fe8447ad33daf2e09e982c5b2dd7e2dec42dd7e82886ac8caad747869a60cb961f1fca70d247c2b12130eb3bbd21f54b0f825055ab4d92b173778b7246d7123d589ee5d3a3730fab766550d3241eb2d3105c3acf87cd75e849b517151ad50adb21f34c6482adc4e1882926b777aa25ab4dc28577adb3daeaccf645a341a0f54cfd58dd3aecfa42b313434bb3d446e5f9ec0e43eb18284f385badc1e42a133d0fc884ce1bc8daf7d399491a7c389ab5ce1a0b04f84cf5926f48c84b706e276a2df84249cc9bdc2195dd36c161aad738cf265e9c32e2dfa5e207c474b91))
(pk 7 21 0x663dcd19a08f583e019b4491dc8e4efd10e0aefd70d78601f6c49668d84f3f406bbf8c2cf1b7cb63d20a557ae3b8060b132e215a284d06d4337ead7c4427377d10da3624ba84691bc5dea3fe09282b7ee9794378c8e970d8d10eee11b7c7ae1794159bcaadde0b19)))))))
(br 81
(pk 0 0 0x0)
(br 177
(br 186
(br 160
(pk 9 27 0x47840c9be6f47cabad4e6f1b6f01cfc17f1157fb53b6128cca113b7d69775093aa3e1b6125b170d41c7f626e4c47ede751a33d10a77b2dee61e09e363e7b03a883cfc5147e0afd1372e3b49f6ca2754f55c652dcc93368f9f644ed99e082e0d4695b26ea2727b0eb78488eb68239b24158da64649fbef5e1ac917e347ce21c63eaed9aa212ace3258873a5164b4711c88b73dbbd1715a969a3a7184b3444962719be4bf8c35258fa828b4f25d7a69c87260713b860e4334eef7edb45aa6c7ecd136b7adc76275da2dbf9e29c7e1dc3268e76f0ed3ca2f62b393d70c9870520ab72dff61fbf73d64821ffe37cf18b91c1e2211d36b713ffe1b341bf65b5dafc47cb64d7d6b54b826b42f7a75d447b59fb6289fe7944976f16f0b56a22b3f50e2b79d9db37e4e092ff70cedd900b5364d38adecf7db6aedc9ae1595bae348a4d1ce729aef6edaedb0977be5dad50dcbb43efd90cfc17eacf3d)
(br 125
(pk 8 30 0xbea743391124cf9704a1147be7b26de3437573848ccff1a36852927f2af42e3fccef6416e5193260db7a113e82e961b49b6796d4e7616cce4bbb12a1a142e5f83d26ff7d64bb2413a4cd4625217eb9fb2d5fef13eeee64afa175978d87c5f598e1425dfc678c8bc565fe4d8c97fab326cb1e1221fcc735dba434855ae9274bd9f6e5658717d1307df60e518f74af3e127b20b2ec3e5eacdea64364b9cf8890ccebe9295a5ee964892e7177e7acc1284fc78d87cdf82eee22df3d8f4f1a106f3ca4bc45ee966868e28e10d9f053f39c8689b487c7626256789723d119e190cf5be1db84a489293ff092daba0a512ee6707b7de22727f8c5dc16992e416ff1c44cfad44842e828db0a49d66a644927a5c8e576f)
(pk 8 25 0x16a048397f050d4eba8ec820fbbbb48e2ae9eb55385de6f100c7a7da6c95fa7b3ecd673214986d5a821df6afb0c5dc6cd6be8eddef37f8c7517499571e93d07c66fd16e72db7c1a4e2f25aed4e737fdbc3c61bf1e6d8e068b0d5e30dfe6fc1655d9abe9fea36f04c4a9ccfed5d9add2661ecf476cfc0e5fc379bede3751d9576683c6783d6a7eea43e71d9b487f67495faec86033b5ad361b2181b0c36f18b9cde035a957b780f1ebd84a112cdaad8245c32ffc68f889349539587d761366b9cbe93bedda389ac227e2383dddc877a7e6d7509b3505c868ccb611075bc36fb05bfe1442f49b56aff6c20b2fdd587c4f1b5f4bbb5d93a4f68f)))
(br 210
(br 172
(pk 8 22 0x179ad6f1e2722f3df0d896f51b14594d9b573ac84e5cc6b8a372760b5e3671edbed77fd0e4a56242df5b96f4a5feb2c561c21f87eb0b79dacee5fe03268b7b98bca743e850ecbb90a1b84dc4c8294978f0f86e42e495be074583c8b0c94bd894c339a5c881eb71c9784d646b96f2fe32524badeee5daf45ed0e78dfebb1d75f3c9a427b3c783e824b50eb6c26b2da1cca47b6f16f0a2e115ad1ca3af4947c7a851af4e1a523f89c0f071467bfd39887ae519bf0bb91085c76277e9cd94075f8d7643dca42ee16294675b5607428ed6427fe1f6ee3addc0ecf6fbfd07e5569573ac6e3d0189ab71b)
(pk 9 33 0x84e967bb317ba56f7ab9d6a341583e21c717d8b82fda39a1668eb0badc6489aed747da5992372dc3dc20b742567b4a4abbff142dd3673b21fc9bd73ec7fa1c36590e316d620b2950e135bd9ef1b91e90c6bbb4241e5b9cca7212b3ebf13906f6f1469b109fc42b74a61fd87b2dd36c3adfc207e28ac78dc7177ab1399575ab142e5675b9bd5aedbf5c2bed0e7e9e96fff1361eb9cf1ca52bb0d5c2e6f62ad46416394d35c84d7723d9d2872775ce50c26e10bade9778ceb1b21aeceabf219ed460f328bffd3c49c876f058a370a6cf1c5109fc51909ec9b39206758fe65a1c22ea2644e7a70befb44db156fff6b0b70e06eb206c1f25e0a2e1f3f29568db438260b67ab552b54153a76ed2189bcf4b9ec0e2255ce6d75bcb6c5fb5ddf05d43afa6285c6c2651ade723b25317770e74d6206ca2e5e23125a9d76df45b56eacd36dbdcdebea752d13bfc1dfdf682cea2e7dddcab96e03))
(br 222
(pk 8 26 0x34c6c69c1a427a499bbcf63cc921efba493a718a76adda67363c7d1bae0dd69261334f44ef57a8b3f04c3d2123cbf4baee131c4fe8710bb6b334fc65684c2eacd9ea1c4b425ea5dd999249efae8379351e7136f30db6b7cf63d7f9f8377d292a2cd78cba758373ab38362e7985d773adc2a30cda3b415164d910dc376f065429d2fdfed3a5d261b5b9aeed3b57eb3adeecd7d7526c162f49837bd69ac41b8a4b74b843f828718b79b583d3d8d87ef37d7aeb38ec82ce93cb6accb70d4585d44bb2906ca70d0993c711ba8ba5da03)
(br 160
(pk 6 22 0x1ca6d4638f69f97ab493b68776626db487d2e1ffa451bac8bc52c6de2de74ecced290d117d84fed17)
(br 192
(pk 8 25 0x4973b3d44dab3adff600c019eb9007cde2dd0801b5f68ce3b4068e730caf1e9417f8065be28019a685e2ff2d8fdac6cf1b5c7f7731403173edcb37ecd6ac6fc6c6751948e9eda1c0dba7b45e971d9d682baace42f1adefb1a39118b593b323833bebcf88f456719ce9018b77598ada49dbcdf3b45837b4bd1303f3d937bd4146c1568482e5d544bb96e2608b59346f29287170d2880c78d6eef42efd511052481c2efd474d835776bb9876636d7670c8d713fac1b3bf3)
(pk 8 25 0x1ecfe21132fcd7ff0796c13860afa609fd650f2e0d8ba59fa74760fc267139909b4eb0b90f96e229b1475ede0da87948d63f510994619789e836130b96eb3a74856ff19c9da67899af3a7590f87fd27304d085c72754e9af5cff827587e2e0f215a94e131b669ae6bb7887c621324fd3a1337e651eb956ba9d61f8b8d7a6f1b356f74c1429f5c131b3db4ce60d9e9c86444861bf1a87fb1082acfc6e82f18484d9aff0bbc56f7de2ef9a626df627059497fdbc2e13669e3bb80c3c667091ebb5d7ecb789beb73796bd27d911bf01929173983743b0f8bc9a72346b1d92ccffb39b22ee393726dd98eefa1b8982705516685d6f5900c35e38b0d74daee6ead60f90f806597b19ce6194152911f3))))))
(br 186
(pk 8 38 0x6e8bb0d448a8f09ac8f56a4b278fe8f28c5ae7c9b7c8183ce466f61737a1434ebbda3307fb5769bf53b8487e6e71744c237d9d36417f18fdcf3d0bd558730d7e9b33f143f2eb9aee679364f5d903737a15da3d738fbf19785fb0b0e78d7491898fbcf1ea75cf26b3d4d61264b77796e937e3325fe7cae92464373395d127d5cdf9a78ce6cde331c9749b5dd559db8a26cf50b6f1cf789e08bf2824f1e8c42d258cedeb3bbd48dce38849fb00dc91613ba3b5e315b7523b7b3c4626d9eeae6ef2de8b26c1f77175bf0989b2f1cc2ffe26ec8bbf6e2853aea3c0e435fbccec3b0923dcde167534ede5bf07c6b4719816d9bc5bc927359bfa48d7b09bf7494e3f8fd0a1377a1)
(br 151
(pk 5 13 0xf184f5863aca49cb65defb96790ede91937bb58728ade223fb9dbecf3d)
(br 172
(pk 8 21 0x1da6b51fca7248e42f0f28c7a7fe7bbd26f9190f96275d31bc2f69d0e14f43b7c8943d9d6f0b87537628988e1c77bc2d65170f8c37678465ec37ab91e919250a7377aca873a8990f85c37ace6bfb1345e07b90b8de8ec6729da47344ddcf038b7b79f620677e373962eaf128717e6f1cce4b71ce7d9043eacf440f7c725f85c26cf09b3d59d304adc5baf437b79a61741a1c1750ebb84adef1c3b7ce769f8cea374b9348a75dd26ce6338fedf0f868533)
(pk 9 27 0x4d88fec8f77ace7f08491b578a62f6bec9203e7e26f76b350a3778d43e0f9a7c25b7fbc82d7739bb6918f4fea1dd49ab384dd670ce8215d593967bbd330deed60f8fa13175bc58b846e12758cce11eb9c578dace1174c41e6b9484509803f6d9b45dda0b9f574d6e1c3929258cdf64a86f25fb0e0713fc7ce288db29778bb4389987177b4fd2e60f977297ab93c6e471c47eed17374ed0fe10dbc2e45db7851d0ee16b2c49e85411f9c936ef05a8765ce384cfc7166792350f160f19ff745c23d12ec9ca74a1cbb8a372528e147163af1494a875d04a5b4ce2c1e3d03eeaee2f1322d8b6f0ffda760ff3c20a8d0c8e2e53ab5da0b16f9e9d1fade3d5d16a6d41175dade9d70bedcb756904cb5332d537827da272fdc2ea0b2d7ed09a7de07a777e895bc7ecd77b91cb581607e72d5e5cb23c16f1778eefd1d8f3f61fd7ee74d9cf8c769fd6a26f76c6e2b4d97e43ff35bf4e43c07f69e4eee6f29c8f78bbc3d72f18ef3bb597effc5df))))))))))))
(br 120
(br 141
(br 139
(br 161
(pk 7 20 0x421bfcdd432ad86ef23c423505ddf350d0336775fb3ccf3ef37e4a0f2e9324310e9a5df6af0cba951a64d21aa1afbe92bcce0d1f9aa49a475688906ba61cab840f193efa4e70c34fe1ce0d997d8ab852cdd24266c34f30f79651ec96c9e69d1088f9ce6f29c53c183dd24fbb105a6fc967e64d1ec6bc96a84abaee92ad92a9f70c2eeba63332e6de16b)
(pk 9 30 0x12847dfca5a57494693279a5fa070991f0229cd3be79453de8fd811f7fbef3ec26af0b44a47e70bfe47f01731289d3b7f0d3be833281c4a449bd457a5127b9e7ef56258b37daefb5af985f2211d7b21159633bc4b65ec19571e96aca66b8db9cdfb17ca4c04246febc9e9703a0cb57dadb29a2dec1dfa49c02bcd55164d238b8a53673a2291d5e1a9326513805932fc321b4d54aac4aca8b2e97dcc2ebdc9de607699eec967bc2c30dae22938b0d91dc1c6ca66faa1078767dc9aab9cfbf758192632fbb98b193d73f407a84e7780b0d0802350f81ad793a959459ec78f9059ec87d4d2af35d613c4d634f7730c9d36473652c816f932a1037ca3d287b864558181de2585fa8f849944e1aabc3485de0afe4298aefe5552f46204d74eafeaf21550d00f509fbccd896a488d81b3ad30982d37ef11dd7c438e51eff4675787f585e5e245a06790205ae627328795))
(br 151
(pk 8 30 0x20b5d3a7ea7dce97df589bd20666d3519a3e2f511efa62f78ac42a37ae6d092dc2a0439f76dc24f86d8ae66523c2f8bc9f73f75a82e3403ae838206c6bddae4d179b4b70bf5219de4c02fd77cbed39366535198eed7436b3d5fcc831663113d8748d751991c81fbbf51f73ac4267b0dbd53ae719bc417ae7bcb345808341a221b70a6a33ccb59efa68600a1869790f9a5ae17d891e0b43282f12a06bf305aa84c23eae700b99ef5d064d11fd2691bfce4f4d54445160282d74f9d426831b8e946b89a5e1af175931ddde98c9f5ab85e606c9e3a2c2e227bef)
(br 123
(pk 8 28 0x973bfde39b42e0ae54b776d1ca66cb90e0a521a0625650b732ba9b528d18e86ed8a91f120a284e58bb68707bc97b030a2b971c37064c152985cda4f8690322a8a5f5c96ef32a39afce75154bd790dde4f1215a3609cf8481baeea9427dae448706ec7835bd06a06111562dfbdce0b93e5f5f4716b8ccb777ad189f1197f4d024c11b2a74a196e40dde8eb0349abec8d997f1ee6b25586dc3ced341f49ce9f05c67125fec4bad74aaf2989454ee69ba71c4ff7bd869e08cd51e727b5cd243832e2ec98ee73a5a3e21d1af139b4b224fb5beac820b5529d2f8cc27b163bc47736a1b4c165ddf0f7d5662c5b9458e5ba0abffd8bc8e22118da2f2dc8e9680aaf5f46c1593867b4584f9)
(br 103
(br 158
(br 161
(pk 7 20 0x5d197a57d664eba623d060510f8134d08bb1755cee1065d9871e13874c8281220a7e1236225b4d4f546757ad50638bb32e82d7d6b14151c61c8b32e1f31d3550642e7130eed4bb45f5a0af3588d1898bd9692f87c37b560c8937d664a2c919a27e2558b709992d34c08475dac799db3278b2bc9566ae595464134255b395)
(pk 9 31 0x15454cdb38eb9aaf4d5fa1bd04a32d5d63995588d567ff7197a44703f08a74d72cf77508a4b32bdb350b84d3474d444835c405c22a224247d77b915db1fc81a6afd8372c35156f9cf9944cb99ae9a86ae5d79af0475f78fa2d28fd97047aeb97a21c3545b5893d755478555e76d0f7904cd42214a226b458c866114b91dc21190ebf98d235f50c92dde936681bea8e825f68944e3ab085cf446677b06b52f95e82118fefd19798aae7ee5121c361512f9bdd55d28e8b77899266995769455508886dc2532f443b56152508c2b94e328b35bcdcb23fc83f9264ee5a2d9908d6a65eaabe257ba4d253b4c37915fa64867eabc5d2b157a6a42ea1fc99138875b60e306d5e948845acbd0881d70899b542309b4fbcad19fcdf22551e701dec4bd1d5fd9167b098576adda6f48eaf1ed740e57fea4ce6479f647afaaad5bccb09089f5c275b64a4b4147602ae9c23132214732b968b26910c8cd27f10f))
(br 161
(pk 9 24 0x183f5476b14eb320b4711a6050b86769d525b98ba178550b9a742638999e6b1398a8c85fd2b502fea5402e9f493cc2f641917f66097a681ab5d98645e8f06705fab15a9d6ecc8f06f1708bd56fd91f3ec76aa0eeaa39540b5a47c4c73d77988180a82b327989ba56a9d7891efb4b88d460982617029dbaacdb5d385562942372c9a5ca69d547c44ab5ec3e56cb5ce159d08c76154785d05ae5e09f7a83043ba8b84c3209e0fbecd32a09f66ccb5d6234c0a76558334c7619d9d991509a5ade855d2423e7f301cdaabbe1d3de8beaae8105e7df9664944c8dacab6cbd10e059aa96ac968b6b85dc2d63613bfaf9b9d2e79ace38b0fa65545b0673bad3a550deb6c05b511c0f9f6aaef419d837f66be955befb5d10905aa55c38d33ff514ca71f50b5e673fd85fcb3a9dbbca96a43644bc15ce4b217dac8c936ab56d80a0506d59d6d76b12eda47e17b)
(br 173
(pk 8 21 0x57fb8084e549676215175fc0a2ea59d2a31a54c2317f4b4b86c07ec7082f16d9f3334e793d31b436649bd29b4cd274a0a8abd14af47333dbab4587f5b611e05826d578bcca534b34a12c452cc8f4a7db682205739b67443947562ea3b9bc02b9873936905fccad39ba62fc82ace1b221de5d2a22243ef30bca8544eaad5975cd1611afebe2066c2ca4b93878472a2f8d87f5d2ae64f73335afed5965efe67b8fff67badb0f046db3e8261328e4b56f53a87f79472e97c4612cfe1fddbf209f311c097d5e41271aeb896336abcdf6975b63cfa525ccdfca12e9bbc169953afa74b8d5dcde15d4ca2d9824fa4b8a3e95c56d8ca36050ca94cf8097aa223b465d15b21fd7d1611d951ca40c8a071962c65af0f7b)
(pk 8 21 0x2fef6339bfe473aa55ef37a3cefc9844fa3d84b05e5cde239b68e64474bd97a3e0534c2baa91e6947ca778bbde7f44a7b34a3e5ff7d1c02ac5d2cca74017bd3acca0a5c04f6fb19dcc53a9d78053d96172ccf89b06c92e4bd50f17f557b5136aa5dead8b0f7d4057bbc567cc29c538dbad50feb6cfaeccaa04edb7a59133abdebeb83ccf90fa6a4786405563d8776dcb66476f70192481e4d6233fdb69b5cb5709b96e68b2aa83ef63ddfde6f15f))))
(br 91
(pk 8 26 0xc946058d88f5b90372d8e822169a6ac5be7b00a190f0467b07b9c4b3b04ba2477b5683cee1dc9823066740a014096235108840ab72c5cc1d390f8bc23540535014e6367d82d54e61933e134d4778e0542fdccf886abcc5e9a2ab850a0a3cfe7db1cbfac509eebc72c739660d4bc47d30788f1b4f82e9a70a98574b53acc8da8afe8b34c0a7b8c95a3535c08471c0b51cbfbdc8b465cc335b88e1df9c3c39fba3d09d273ab6a02cfe4d398639cfded46a4b3e105a56dfc3ff3abc685e028cd814b4daed81b0b15c96f09eecf817ce0785a210aee733e02b86d4422a1adf4d4b8859ce26029aefe21532b493e73680bb7cb653322f23c45426b2b4d667d9445d706f49114ca42d75d4d8ad05eb9ce2a69b5a6dd2197b8f7e91a35b9c3cc726ebce90aed39df1)
(pk 8 27 0x1714b6896e5448354d45a0a746fb3e578cb5c88354b6acb8d81b1dce2df8434656b35fc417e5b4c9d3494deed5abd452d41933f3e6b27145ee0ae367d6d6424eb50312725f8ad4cdb35db34841408d68bf6e25c6c0c03ab09f9cf1df14dcea24b93006e2df65fb1361aac53a5797c549d5b93a2c02c6b5e2dda5044c0c7f0d89d1cabe913d8275cce1443682eda4c6ad7099eda7f65b8aac0dab062354996e1b2f934d6824e474b5162f8af3849dc32abc3696da80a8b090cbf44e7d93bee4745a5a120b23c9a1b2c4a90f799b7484e7f73b565f09a4ec7258091dd29f9572b9d606b51a44e5befc987d635fb4ab69b99e23b8b7af04f3b3412968265458782739846c721fb154599477239ecb70d9cf2636814b4e70f45))))))
(br 151
(br 165
(pk 8 35 0x3bcedb63d06d572e17924df84c25ce2b206d58c465cf0e61848ae8ab42a02e688212ad014dfb0e0b22907dca8c4966315cd465a7935418bd44fd7327839b4455dd040b84cd31f52deb705e82e672835a8c55a6d25994e9092720aefbe399aee70f977584096f95073f5774f218135d8c65337dfa836565bc05aee117b34cfb0f8e76bde5dd6f543f6dee47d3dbf7dac9d09ede7b26cc8468b04c37e6227b)
(br 161
(br 144
(pk 8 31 0x1454fe68f9d6ecc235f56255d9e337d6e932c21cd6e177acefd28d441568e58addd995709ba45e758e3a63b1adcab41782ccbc4165197d305a2c44cd9140b826d7ea72ba4954a22e6fddb332168205d98fd2f518da2ae9c34b8572a97adcaa010b45d68be979d6cc898dfb4cecd337e0b2a961058bf78b70bd9e86048adff10bec4d33cc5c131ef8b2c6d7213732ed80fa2d2c2389d66fcabbcdd25de82ecd6265bc4a3396b2a2396e9cad849a43e2f156185ce63d53b855a75b3272f105f54e93caa344d5a8edd9ac5a655396b83)
(pk 8 33 0xbab07d0501f0385f32931d8761d8fead83227599b9c39f32a3321bd8773f99ac92754de41df5de269adcecd7543f10d6968ad050f48f9b9ddef167c2217118f1331db9ce6beab526758461bf84229e41bc674799573bc44c3f7c4e59669178e2e1754eba50d068e67b74cf09c19060475f55b8711a098cede7520b6f748925bced6a53778462a1ad769d5055edde119cc9e721bcb71988994cfb85d4342e16073d5b3f53252e32ad568dbdd2b6cb761f0c98682410704dec96e6462df0b1a22b4992c0f0d9973bf51c87d16aa3a44dce04aa777d3aac072ac33f838f3f99573caa0ba920b0e43eaa44ccb4dae0c571caa8f))
(br 119
(pk 8 27 0x55b1bbae282ed4b3748e7c29d05daccb0996119c5e3d39665de1b76c6588253251385bb6bb81605df9e6b79aa8f50c86e45e54c767c341db3caeba3e158666d1569f6c2ae90d05e9905bb5e673aa20f6cebfa6392f35d747c162ba9117deac20d1382dd53536a58b6ea5deae2fd76d164b158f4864e2cc2709d0fb18949a1a7b2f2a42717d50b33198bdb1ebb6de412c24f15954bd1f76eee0d9ecd6c3bb554cd8870ac7d265192c2b0c4a8b12cb8cddb6f29b1c6d2709dae47996b6ca6d5c1cf0362d77678f4eb67fdc2a1b6fa1617346274e8daf777d50ab91cf98a732dadc255eacd22d3cf75502c9516538084834ad04a911b52cab5a058c8f46b8605)
(br 91
(br 210
(pk 8 25 0x36c1f77689c0eef02cbc8a54bbd962b1ef1c65d8816df04b2d34a27306150da1f08c1d9b60dce8b499cdde7bc1b7855c162f2ac72ab5a9e6b79db84cfac5a7ae2df0622b735ea4cb2a5c84d3a3a77790f8ac96b1798bd0c9a67ddeb8483062e33e4b7689d0506071584a2c2e0b1e8899602f5209540a0b1799f7573811c827fdc755112dd0602934cb059fa57c4512df04825444c71505d50ec0ae42ada11856599be7a7bb2c9a1369ad59e45193351f071a1c121eb93456194ffbe0c9108cb706c09eecfddc22510915a2c44d638d2cd1f336d302b9d92cd68ffe93407934b8cddf114b9e87a0af4c1cf1e9cf7a266cbbd849c676cd5abf75c195b809fa391b1782cd676dde7b66fb82e05969f)
(pk 9 31 0x13e5563d5ab85162499516a59865441d3e9bbcab888684d8e2f3b35ab906d37dd62415dcfd67eb809edde1305a2f0d26ac4a8f706c6d489b624b2c74c0b5c9efda1c464cf0b097ef04acd7d664e43238a8f7a208d2f0aac4162f23fbd9635fdd9f177258aac761613f769a0af30d0666a2f1574daa3b31b05a8b3c7f0aa6b0eef50d6f66ba4823b191ce657709833c241d50d72adf03b91385e1639059ce0e8bad1ce65de730e4aaeeef5c21ab566707c87ca94d59626a7b0e2689a0c97392ae4d499279e67ef8fe398325dfa7a3693a196fecc65b0e4f9246c72aa65b58f619d1c33a7a0c93278d89f166bedf71c82d06d70d61c5c1a0599654088ecfce8cb2085845ca75066b3de3e11df0283403afe20d16a1b39aa4f639541c27452dec609e739ff41acf8cfb1e2c824747c38c8fb837d891f2ab94b31789c0a6385843f6f478fdb788235b4adee599520f8e6d2482262b739b46b3e0c41b96f9575ccfa2d2ccdf8f91f0223770edb789c0e73738480888e21bccf92c26e49addc9ab366ab1cb4bbd268bd9e45191acf463ebe98e7f765f5))
(pk 9 30 0x3f50ede4ebd5c1b6b1a3b907359e13fdeee23aef167b93d2cd6a13678371d1611905773ade26bb7f69458c273d05fb6fd1537c74e3319dab47c966fcb89fdc5e6d62a5aa24127f3cf732b3dc2a227589b45e472283977022ae59e0c32190e0b3c051e12f7d9667cdf4302adef78667da61958904a99b22ab4e64d15b14cb27cda6783a3e0b278824fcb89f6f1dbee344f47189b4a9070acca9741435886a3e17bb99fdf39d2e534e9d6f779c98c624743159e826d3395dd6e4728cb2a8595033a6f84ea2e45667355ab4bbc0cc747c12aa0628c3452de620d47037dc49b4c75b82de0ef86dde40c8a15d52968e59f32cdad6014ab8e0472270706b36d3679be82e921305946a24190e4f20e78642ba5ab133e7e7c1c24da5b80ddc1a7bd64c4325dce2fea3393ea26d32cef49c9e4307629be1726156323c23638a267c32293ce7076289f72c713c9c5e7b8d19e4c16e6146a89d77189b56f93278d40e61b7dccdb266fc16119ee34f71a93c4ead19cc624eac715f135bcc04ed49b3e23ae7b)))))
(br 161
(br 144
(br 158
(pk 9 33 0x2bd2a5c968fb7dde47869a49b55e5bab578ba8f5a669ba42314f992fa87c53925355abeb10d920d9c43870d45c33f96c455d354ab1e0b03f85b85e516d5424de0fa576713da407cdf92ceb156ceb711f863790fac48817d98498288374a0a8facefd28dbe8b7508ddec3e1a19867105b9a5d24ada755e5877e8f5ab2c8394d62dd5abbc29d08cbabc49a8b3302dc80e03808f44786d35ad56ad6d894c49321d518b7d6e431bd9a554b2fa42832c2931eb865a8b0ad3c4c0e272f1059f2bbd6f83d164b7eb76fbc24f0de331eaf486b50af84b5701f563d053aca36708cb721f2aa5896379053d16b1ad0df9992b2526bbc23a625f91e9a70cd3ef6aa2daca24b61aa48f61f04efa76059260e039e016ad74c87eaba935f13922c4c5f48457589caa5612ae1c6642d58a2c2c5561ff615aab1e4d78a0a7590c4c76b10c9595)
(br 166
(pk 8 29 0x2fc56ab3a2f69809951812ae93ac9ab392d16a941df424d882c55214a5e22d58c5db024b90e568599a9e02d15d7e05a5c8b22561569a68665ff7815d1620f8ff64ac786f1a13435162f0203ed38320ce217b917e2fcdfb6b4deae5ea0a4dec3f7a0af541d895a4fa9cc907d99def896416eaf16589eecd83e27925161bf845f97d2750a0c4f02667bd06d90eb3857f96a9542d16724b8d32dc24b6adec61c012bd6a871b9407c35f5a0996b1f3)
(br 86
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 170
(pk 9 27 0x1ecbf9739795caacd5a1798b3473b13696e4b96e0b821ce095778bab4c162fddb426697abce4ad4119dfa3b3494e6d3978f9188f68926af56676db4d2b6cca457ab83cbd10e0de8e5543e3b336c5f2e05e9688d1a1f1a39736ae9d9e6cc5705a31025482fa28621dfa016daa12cf1eb0fb7c1225a99725d55fb74e5601b9555871ddf4df85e2eed8626d22b75447d1d39960b21c117168d0fbd5c15c6f2fccff217d68e6a5be008b32fbdb09b1155b4ac724736e1f25c8e658faf6a61582cbf082892dceb59cf20cbcd4d372ea5484ac255f30999eccc307b87c2b8b8565b9cc1683872a86a5f928f505e4560ba220c37496f6269999aa4de6fc2e5e25f0e02332c282b0f806b1eb57530f8b9e65eb126f3ac325aba112f8761f9311d4434a511c3e5dd9a4c1772393b15f0db436d154b7416cf47d04bd5b85ed11317a331fc0df65a1e7ccf435f587cf631396ed4c5838c9ab1548f456f147c4e58f97b7c1612e65d5d24a30c85d08cad34b46217dd1cfb3391394767377bc0c8e049a171365d62a95b6ecc87e26586402f03311f4e6ce21a08ad1f96879870583547da66d25ebca94a69d88c4562e05b4661cbc0bc30f5b91)
(pk 8 22 0x66b71c4762dc461a3789619846729a517ca132fca27133fa82f8730fa75432472b729d6d8b84621c17316ac0e8b22db496fd6475cb87c6999a0dd50539307c8e5be7d48dfa2d32c34e6b10b9a79e725e47c5e0b9b0a0ab537eb10c9962361c6d1c4ed4e0bf0956cb7c897031c487c760571188f45871c4e67b21c120959282ee6a8b7111dd4957f426b95f82ecb58d9c2c297d3ef4e62f21f29c972b796e82e1f54495a8aba6c3ae2b29a832e0696f08538bfab8dfce517eb1135b684d33961d62b51d84fb3))))))
(br 153
(pk 8 26 0x6b27ce5058759c7682946708e23ef4ce40e03e799f5266c3f99f66b5b99e5bb9c4ccf5aac4eb2994e4f8c8cfb2fb27a74cf72c3d105fa7fece7a4ddb7833be590ca3e5bb3cfeea2f16e3fb75457d61c9a2f1dade130c9653eccf78dff2dd1eba8fe8b5bc33e22cbec7f335d2cb9c7147155ba8bc2c5aa8ca739a742655d047679df0c89f79a68d7dd720b23e79b59a7f6586c8764de93c8eda5d415cfe35ba8d6f6df5f9e20b4e9d043bc39cbaac9aceb16e9e72cbcba9e9f68251a74e6e9269bae4161978905ef3bf7c8b3f9be7a2dd3f9e54f25b8e23173aa48e09f999f26888d)
(br 171
(br 158
(pk 8 29 0x9bcc79999d4cec5de92de611bbce5e24d45b3f84e169a09c4bea113cbebbd7ab81132fa6273f910efab7a25896ef378a384d2237847be839a643ba278056eba11a9057548ac856255605b6ab3950a8573d9f1aaccf014583de487055f675929c5199cd37ca41c3e77adf9d489b325805d4f4cfdf107d6de755562ebbc56d52d3a9e39eb2cf8ba4f114b4a733e03d2750734d0d5)
(pk 9 30 0x3b534322ac9eaf6af111876aacab87d3aa1dc2553885dcf2796e388762667aab19fa7d43b2f1705c3bf34d00467366df4eab5439db879bc332699f5f53ae6f3cea85daa76f117b90270fa4eae129dd2aa72bf20b842feb620ec5c119cea8bc9edf417094e75699bf7497e5562f72b1b7841b78bea8ba17eab11b6798ed17ab04c2ebeb84cfad53a0776603e332fd63de27c7f13e26b15939758173334ea93e19da99f70bbd0844049f00e796e5fb7ccf698de511df09e6e45bce84b3b4f2896e2fc8d49be69d4469d3e0e1121f1259f0e4ed6714e87d5a61df48e6de5f9d50d5fb0bd5a156a29693a7759d37c77041fe0872779eea09a8c75025e67b99097f54137593a70b8ecdf82ea13fb2fa59ce565d26fcec9afb1780f90e749bccfe6f779aad1694eb12fceb9a8cf34c117e85be9f2a6799fe6e92dc87c3786a55dd26aba69167d350e7328c7f29cbf03975bee926f70c37662f5f49ab7a3c13fde4f28d6bf626d91fd0d6f25a2dbaebcb))
(br 81
(pk 0 0 0x0)
(br 177
(br 122
(pk 8 26 0x23e0504b38eb95be12f10d1abd5acd01aad5aa9cda625e1578ac1e23db78e63b56b6d76fa3e92cc766b856234dffb2f6182fe661f1bfaa9d7980f97a93a93585619ae96761f26f1c587078d5d0576cdfd522176aa79ce32ae167d80ddc1c43426828ba756f70b1c5da24b97482d536a4c9e0b011abadb678fa129d0b93f7d275ae5a6ac6fa5653973795712c974a12d547512f619e61feab84b7df55e032d3eeeeb2bf)
(br 218
(pk 9 28 0x471b3a26d28c9eb38dad6ad15f8e446d933b3b0304c1b6accb6157ace4d4a5aabc9ad329dcc6ba1cfb39d9451356f70abcd6819571cdbea1ce61aafb525866e122475f4df9d6aadb206e6f6ac0e8b45078febf16f07958892c0b416d62fd344b6fd6594aaa2ea6b3d1f64d1fca76982c265f6a955741370ac4abb5d1f1a2aeb573386872b0890689b516b23fdb7d2359785611d2a2dec13c775cf04704e5afd412fca34edf47f01f1d85d5acd45d133c15daaeadecc8fe3d8b86866c7ea5bd7e8b03d512daae145b0fadf055b61ccfe53fd501f58b1fcc556d2ad163fd99e4b9edb516d5ac5ac59fec655e9a0ac8cd5784edaaf99956ba1728b925dac8825f5a2cf25cfe4d49b7c8b7cc31f0517a74265fa2c9bd8701f5f458e3a39d257d45a0b54d62207e71e67bc74e9ac75b68a3cff69331d1cbabd86430b82ca326f61f27d8722a748ebe8ad05993eea8fea1c729f77)
(br 216
(pk 7 23 0x3e573f0e38493e639580d150e25b46dec3eecc87d996fa2cbf54a74b37b585c02664ea95ad168cca5b78eaeba01e918ee917adee932ee60ae2c61f666a4049666672a5789d9d49cac1f33ee587d8768c1ddbc04e6bf18e1de64acd632b90f10c9783e655782c9e073e561c730eedeba6b28811ab8acbf931cd8e844a3d431701568e53dbcdf82e7f35acbc405460b5577)
(pk 9 30 0xb50bfdb32763ed74fb3985d6f5842ad394a31792c14aafab0f90f327df7ae92780dbcca0af33f80455dcd74cc99bc5de92b37dbf175d4dfda8563bd26ae9ff1c1ed746937a0ac3e422628c335acee4b528b7e7a6fb5d0c17e228cf677b8e6fde25f9ab83f8b8e7ecabad258e42e93998e5659f3267dce13195bf05e782bcf0b8f4a779a74bf35936cd5332437b2ea4d62f3398e6ccbc49a2ed350e03e75bb31d84d8f871f679f5ab7731c17c21b5270cf302556758d5c01d74ba4d55167d887a247c8a09941fd75f6f140cf10fed75a55cacaac1f059d60fe2ee17558c4abb987fa1ce48643a2aac90fe1ffed7a12fce02589fd17471cdf3d00440c4404ac4ba28ae6f550e7be5d4eb844bcc87ff337c5e18b539d2ede92a4c5dab0caa7f07b7c965ab9af1c6555c3b3e8c46483fd5c72fe2c75bedbf05667eabcdcde20644f7a8c73fba6c8043daae1664aa2e96ade9d2a93ed6727eef9cd160bf98da4370935995a8eeab24969afb30cb54fb01f863bda365e6c3e6bc7cf1e6864404e516e126b3ccf7dd56aceb09a75cf7733))))
(pk 6 21 0x31d87059152d26b7cd63cd12baa2f0af7447a5c886f549ce8eaf2ab698e7a7dae90511d45528b1fcecda67e65ba74fd95a5e6b1c8b952a8d))))))
(br 166
(br 106
(br 140
(pk 7 29 0x6b9bf13957252c2823d0c80c1ba45e8685e565ba0c6fadf549d6cc86dc836164e9247d637e2ef0d17e312792e5fe65a6249993378bbcbd1c58e2b872c5afe620d37bcfedda414163e0bcedd7507b4cca8305a0b344e4309cbf0f328ac72f11ddbec5ed9af0495ded31e9afba750b9776fb9d454cb9a3f70117)
(br 119
(pk 8 30 0x1b399736aa47d015db5c5d25fcc4bfaa9478a559661517f88e7b30ad037d9db5b9621ee11c89c6417b95242b55ad10f8e46812a59655056af53192e1e0b97857ccebf6d770afe51b321681abd1972e028177f7497678739c60b29c328bd300a25bfa092cadf221c1b2709d5b870bc6aa4bfc5853e16643617386e2d7757269f99166f5e61e5b89e04b1387c9cf83cb721f5492c05e7db2ffdafb425914e47caefe0d81e84a857c42e5b9a6e5db00a2f5c59a174b8e31cfb8850f843805820f22a5cb7a92fef74b7db28314b49cca4b48535452a5bd69809c2f573ab93c7141487067c83764310caa4a86bcdf6759704976c0a4a4d02da95a863a68b37e05f69c3e20da586bec0b97aa13fb81faeadc7)
(br 105
(pk 7 27 0x210bd6ba127178ceb5789155e8516fac772547d350ee7f3365b7f4e338bc4cc32fe2e63b905f5e54d78e52bd95f9f1c9e81dcad3d64542e05e3994e53e1ae9fb8afe72395eb195eb709fd75fd5e5fec484ca7304cd00a5f4d5c89fd741baafebf)
(pk 9 26 0x548cb5eb127c32c2e315fe0b182c82af1dc075cb15f81682d77bf91cf091f67cc75f1a77d05b5d04ab8cc1af2e9563c7ae1aa5f4a9d6fb0b99f43e6cc9d62afc23fa19035696e9d5885c9ef1387eccf8b1fb412ca7c7d33e3227f5c5b8eb73ee555f0049a8b6f950147a5f98c9e2f93f5c5fd45502f1137892be59f201509346657d6e72c38d05efe1d3de5f79b8481a5d0c312778ac5aebf85c24b8596fbb23ad571b02b5f40a82beecad5ee5f7c5d5621a0deb862eb1ebcd673ec65c2c3bb71c6a35dc8059f2bd96390ad970465f9208c9ae19f33f3be4b8099f2786fec8239d778c185fbc950b8051b4bb4daee127858ed9f7ef2e6bd78ee3f995e2ed77bc8644e75029540e384bb4e6abccd96e2fc09c971b2ed8061a0802b10290f868bc96fb05f90b88bae3d420cc6c2e9aac84919bac71bf83fa686417ad4cc35d2276381425aab9f76b8677f15ad763639afe4847a5bd90cd99154e909eab12436ddaa95505c67ec2b3b635021c82c0a97010bbedce4d5fd94d7595fd8e1a3d834fa5))))
(br 122
(pk 7 25 0x750acab0621cad3ed33bdec770d5db31ef896c82b8386af1ee7b4f1215a1a13f49f578c9fabe3b6c61ecf3b7ba37ea8103c430c046f50c659e5f96893420bf2258c9c3adb283f2e8286c3221d2d24c872e1b25d53dd552d0d86506fd06fca18934c92d0689a9069fa569e414c6aa8631e3efdd541f2e58cb4d386c5c0d86060824727b25efb3d2d017961da6cb)
(br 82
(pk 9 31 0x21865c9926becf2fc35efe427cd336d73ddec025fcb8430c3266d6f7d97fd4f2563da7bf79cd3b743dabde4ebf70249549fbaf4d3a5a151b016eac9ce841b830af8adb0cc6415be9c427fbf78491a19fd849f30e3876642f438b355ba3509c75eebdcc60511465867cae233a3e7b2fc4f4b6642727b1bf4caaf1ec489fcf7bb74d380a8bd59e402014690bcb85efba76d2c2442f7fb0cf81158ee6373abcbf432fa2857b740b3e312fcdd6300e7b9fa9bbae432f86eaceda19a756dbc4bacc1580f9df0bd1afb4f2b5d5ce4b2785d1f336af096f97ef2b78065e2c65bd825e456acc8a6527a2c967b4f8852d6ba2d5a276f9f7ce933dfc93cb881664367901755693c43915aeef6657c34330be1e87530cc2b5b70d64caf6fd0bbbce4f7ea4f86a3b89f6594d5f2e213dd55a74b07f77a6a2f32a1bd86b5c9f2156abca92eaff109f9757e784f69c9ccfdd498eb32c3696f93dca1cbf97206ad213d393e2c8315baaa8bc348408961785727c0be9c6ae436fcb8853c0343b3c6415021767c15bb6055d50bf32ea1941a16f8137ce2216fbdd2c439a9725a9e3750ba8d37cd5c5c5ba4f814bb363e15cf02a5)
(br 170
(br 34
(pk 7 21 0x49f3a870c996c6be88b5436af17d87040bfb3297db258ee81dd8d57ddbbae7e9ef4ceaf7f12b35b6040f02dbb065a35cbf6799555ba0ff7f32a8b8bf9918cfbe765cb99f04f2e8605)
(br 102
(pk 7 18 0xe4c7fd0bee9fa265cfdb6de59a37da7ad05fe55edd1c989a7e6cd028dd02907c85d3a54d79159a81819585e63f935a64556bc4735599b234e5fbcb759a1e5e8c797e71f9fe74b94dec0e31ed7e31138c9cd9776d0e2b4ca31accdd5350e32c11581)
(pk 9 26 0x3744995f9f1e8e7de413fa69c02a8c1bd7a655e455e7c67eb3639f60f41f0366a8703dee19f4cf65f994b51bf9fd434bf4b6a98fe2253debcca9318b4dbac60857e943d2fdc814be1b2b32737c727a4167bd967f3e25969e7ba276599afd35d298c7a0cd0e65b7c3f996cf50eb26332bda087b969bd59df6fd50e1b49afaa92be79704bc83959aa1cf4e69c38ee50cd7d25ab2be9439a3a90d996939733ebd08a1a85727dae3b9959e41dd57848cb0ca9fcf9bae77b1eca9dfa1c9d30f43af8e7ee5de54f7456cc86afb7496fcafcf90e0a3d6f9a7792f432f754ca32fa72b3b74c786af79363c4c985605299ecc537b39d0317c75f731afaf369bc4beb9583fce69de52d76d0e439be272065fabdaedd33e0d9144ecb2b35e8719a7015439c0c9d1e5289ad25de456dd065281026097adf4985d3a457913b34213d07b7c2fcd430ae7b8d6b8aaa6f601dd12b2c65678a6d722c307a5b5222b182e633d86c4e0202887d96b18205c37d7c4310fe0f82be298ca75f726a5498f5baecde25f32f0f2ec9)))
(br 140
(pk 6 21 0xeafd12bd88b0462dd12fc8bedfc637b3bccdba4def15349a55977b5653738fe3d125e2dd0d6685ea41aa0811b1d78724c87fdd0c328b)
(br 66
(pk 9 36 0xbd18e73032b83329a32debf76dfa539718856050d4bec98f42e596584ab7afdde4beb84c98bc44bee1713d9f13c64fd6bc1049065c6a0c8c65a6f8843d2cdf18e4d4c0f13cacc71933ef7e73a8141a33fbe1a84a5a531580a7b542c32e411ab780a658c77431e4c5f878fd973da4d041694f7ed892d325f5c7b67cea37547bdd18e1a4f90a0c5754f4cbfb15a493acd7578ca842e34f6f7386b1c63cfd826646a2fc6595d66159e8d3ee9bb79f25a79877a70e32de3602f68b6e5ccb7790bec34a6fd6697d82dd03267c3d6f0d6681ff6c3b74cb3d87180bdaf320fbeacc739cf4f701422c19d38e65788dbf47a67c0dd7bf49f6fb906774c721e5d6f330484a1b2b096fcbb9c7b9e4b8345c56d30599642b797a5f98e058b1548425d776cc621c9a42af348eecca0a0ab15b696e3cb92ebe63893ab258941ed58877a73ac18dbe68c6e5d169033901f4ea0a75ac425db7b92d2b9cbf7dc1864cf8875bccd9a25f1d4c7533e824d2fcbeb10bcb8de20ccf94edd9735d7e31eb2425f58b5634fd05c35ca08cc864c1abd2a8155a63f6c3)
(pk 9 31 0x8ddd7d8ee4f98c9ddf0353cf44162f34631ee3804c6bf9bebfb88634f45afeb22e416937dbbae1edbcdd66e78d3a5af036688756b3dec4f2989c3d02fd06fd8a70483cdef737f1c4bae3ddbc5fdcfb5c856fdd3f5be4513bdcc682dd9313e439f2e22ccaeaf7393db75aefd5bc2e9e6390c135d6f5f8d3915af79f0f31d7d4588731c0a197d9edee7d9281f23a4931a25d30b9075cdd0263b7487970ce8b2f3759f25b6f2debfaf8faad0a72e960f861ef2e34cd9d3bf5c87de263ee9ef1663a29ba84c76bafe6625f1ddf641cf59700bd2424397f1c927ba8497b2f113fdc5ca67c8a739092eb8e5c40a5331f3c381f38ccc49720a792b76de7973e682ddebc53558bab4dde72fd13fae0f5093f6473d21719d3d9e0990f7b13da337c68940f76ccb0d4fd59ce6679533c89dbf040f256b93ee75b6d5bc8cd5adf41020b97d9a2f8d9305840a633da08054a9e6592c4be4a7ba7e8f48ad36ba6acf79199ec356eb576f0ac9f0ce05be0f2c8b9dee42482c77555b61aa4c3564071c2b3db7e08be31eceb8f4e52617be9ae1be23db5f3c31f555255324c96de3adbd9606dff765c6eb3)))))))
(br 171
(br 106
(br 140
(pk 7 24 0xaad43be5bcd79082d0dbaf27599a71170aa9c4fa598bd486f20f5f0a909fc230edee3f94eef5a89fe595ef316179c4f2beea179d124269d8113e79e5fd9f63be1063baa24f9f7e484270b23876052dc70fe1de2b849d8bbb8696398bc8ad0c1f0421453ef1d660c82177db4cbe5ebc9964181f3)
(br 119
(pk 7 19 0x1556f5e68f1c2eb6c314d272f431ad45a66d89a622b2f7c8029757f32df6875fd223c0b3bf70abccbc5b9071d8c2afa727b1c3cb88a98de61cd7e3ba427f732c992e2025385e9a8b2adddb4864f0128c05258cd3abf85cda6316fefcb3ae98ad69bdc9221c1602725b97487c118b9a7da0bd5b7f239cc04665b9cb612ab21faa392a00a9fd95405c714e0fe5a1)
(pk 9 25 0xf70ae1754a7d8e6905a67c830c4fb963ecc655ee05b8fe44b6918f047d8667c6a33e588bccf9dead6359c6a79e722c7297f0ceaa10b14eb4667d063f98de2d327afe1731fdec909e97e2c9521269583577af9e479fd86aeb202473691e5345bcfc8d50cbee7bb82ef713b97be15a187654b0a0ce62f21ea319142a5632fbc7a6d73967ea2f22d8e83e467d077c39aae1269378fe15d7f25a19beba4b3ea756923de6832ad9bb98e63f9e58e4e7117dce73d4eef87715cf25ee584fbf80fd8dadfd33ddcb1ea5c04dabb90313d90575b04659cbf282025f94c569675e9f2abb5f613957900a623d738aa56fe11dbe55f604830baebe9c4e2a175a8f40528ce63e7c56690ac9fdf43bf9cb1c9d0ae8e795b88b2e01f026ff5d34294f7638f4bd5dc015140774f3fa29324f97a5dd9f458bab772d097e0ae25e6c32198d1caf1392fc6269752721835348af35907d8e34a6a089f4a338f5cb0597f5e5fc55e68647bdceb6398f2e75271d6bde70f)))
(br 101
(br 122
(pk 7 21 0x10c058a723b8bd2e1dd0cce5f37a4fb74b52117ba402989d64fa874b2df622aa5d49551e4b8790c48569e55152924d5bdd50f7c2ec32bc3dbe4b4492c9ec62c4970c8f2c8154393e6383)
(br 170
(pk 8 21 0x4aaa2543d253b9bcbe67a1d900aad2e94c2ccb38127e4dd9964eb0f1c4fa4f9c163d162b7df3d0e4baee4f8784545f7b1d493b1a6a532fb3d8a4f9bf17b7dde55077e8ee02a2c1ee455b2a1ca66498c87262290eacc867cf8c76a05a52a814776f8ac1fe4975549a1a877917916c62b07a5a0292e940427746e9383cd233bf5ce0992f22f904af9e77cdf50f771a40a04ad5648be688e60e7e8131)
(pk 8 24 0x2ee7e87a2d2d43193ce3bdf04e7bca196f722eadf2d03de50d6aadb3789202afe022717ffb15b0fa4c49252ab0badef7015084cb797764c59773895e734b47108df6ef216fb344e0254f6bce3d56ac2aa79e9d2da96ac66df138719284a2d0c263880afe0e0b9bedd07b1de4cf4a0bdbcb79397707178034953dfcbebb94d26556b7bdd0d518e42f75bc35aae4557bf7b1d66a1c569a41cbbf94eba97c1714ed24db25972b52289df36f0969508028393e5603e39e62c5dd2810092cb8676311e2fd90ae4531d29a485d5064f45b3c9c1c5f62f5af93493d2d63bf45642bb92d1683a1c931d6ae3ad56241956e5b786f2c463f9c45a1c539fc4b49a14e977532ee53286fe009757faaa1d7c7d82d7239c7117bd8c73dddf6a1d1e532cdb318161d1)))
(br 91
(br 157
(pk 7 22 0xf63876262f00c5b74abeb13edd174e98fc201436d31c57ecc75bb9d1cc4e7c7f2556264d999aa607789e61b3d168333f442113399b42efb2dd2c4f9fc2647a3bbc77cd37685c5ea2e11c5069d02ba91645a1167c826230ba5dbe029f7889f3f93c8bddbf9bac763)
(br 117
(pk 7 25 0x12099c75bc53e719c5e3b82c4ee463d53a958b2590956d41abd5cd798aa24f47f3aef863b97d8a9d8c7723d4d5cc9add3ac474b1790857f21c957edcea923bcf1cddd347884fd047e6a8cedf79dfc12d23bf1ec877aa3e90bbceb155ffc92cd2778aed8f669e74d8e7da3d062def3217d8a91fe57fe754a5cb8ef9032dc569f)
(br 109
(pk 8 21 0x31ceea90153a70723e690316e962dd9b36a2c5bcb87770b4c8f7787755f74b95b7f1c58e690eedaf14f00f810eef15ab1c2e8369bbd0c7a7307fe8777e86a866d39c47d54e82c862c39d6b363692ccfa9897261503e5b91ca03e047be42703927ce5bfd88f0590a0cbbb349e4739b1d0c6d2de47d5f211f556e7493a0dc9144f89f773973bcc232dc710177a1ebf906725b80a0f076e6a89be655bf8996a86d258ba5e4da551713e6672fdd3fac83ea63)
(pk 9 28 0xc47667c514f8fe397bd52ab3e9363affe5066398f716366d88e4b6acb73f3eacc9a67c8a278b593ad06932780a6363d695e045c7ecf2556f54b1cc7ce152b698b10eefacf28a9fb8bf456f10f144e702935c0fc85774bf014566369b68e41cdd392eeb7a0e19545e04d56695907b4fa84e7a550a87faa7350e4f0fe56270aa87efbf9c89f3d09d7e015558c73fd881eef5b8b14545a39f6ab3497f6add1549fa827aa697793eb55dce427150f3a774175d0b4cd07fd3176feb57666ccfbc7f25febca65ce4e439721b4c1c4f959a49e11fc9e95f438d3a657113adc8b43167f4e0f5dceb58ab49aef75098bd2cccd9cad4e7c9f578e7747af20bb890cd9b774c2ccf9f069d57cdc44e45ce93d5279138782beea5a0783955971ea6ea74d2d30297e28dfd4384a2ca3392fca6dd75bb98855bbc369a2c4e120af5e0f27c7b063b4bfd563f95795f2d2c49c86565f81e0e4f2a80fddc27dd03fa8163f9c80af26e939743f8797e66d462c22c35dcbf13c19ced231fc9e9aba1))))
(br 96
(br 140
(pk 7 24 0x548bbfafa02f37097f119b49b0c72497d84cfbe597733058e42abef363ba80a5c9e8b273b97d8e53655b0fb6126bdd9a4f45ad4c6f117aa48e974f855e4ac474b867770f3c9e8770ae2728d922bed7725d792e0aa297e1bec9f70ab305aa4c7a2015f9527a4f25a1)
(pk 9 25 0xc64fa5d549e23f79fa21c63e4aba8dfd793a73da27d3463b23a9554fd95bcb2abcad48eb79479a25fed3e4c09f37f0afd9bf56643df76b96ef57d2f8c49f26a28b2ca7c082a26b939c997e867da3cb54221eabfd818542ae4af73569f7da1b7eea8128f77754b93ece553ed3e232a9ccc1f68ceb08d62ea09bf90f08eab223f977ad467264f08d7f1300e9d08e5407aae62063784c07ed2a40f90d8c132e093be03e7592de6b41df7d3d664fdc67ddfcc158e5d56f7eace7af7708f25467cc5eee15892cacccc9eed03b998df6a90ccfda979598726a38e515f4e5da19a11d9b53ac3e63fbade4e8977f639e64f8166fd98e016d932ff5989f53ab1d66693ef227ff4de9b1f0dc92ecd79fd9dbcb2aa2c62f2d58492c357471cc301ea407fb17fe9c73e5a061157740f7caa42074b8089d5984d7f337ec714f2fe0bd3519de566a9cd1d62fb118b14fbf48f755aac98c3daf01e2c239dfc809d5e50c57c70f))
(pk 8 25 0x2d4055fc0db3b87aaefa5c0e9f25bc43d2713f45d40f1e8909f56b25563025f6af3d31afe57d96afbc3bac90b91be9f5175fd3b5d5bebf50e39954771fc9f4b971df0f3dd5e378497d46ee5531a870592c056388713ee81e95aeeb2d5d10388ea62ee4c8795f2e5fb7c4efd3ef74bd0de04555dc4fbafd5bcbf3186f27c5dede43beb213e3a892c2702a1e2c51bba872881f1c4e8b6f9c4aa6ffdb684f879daaa832acbddc97dd318c54496b7)))))
(br 106
(br 181
(br 119
(pk 8 24 0x4eedb9c5ed3b31dcf98ec61dd6aa8ad7f05a0cc2d2a9586a556759959963a10cd558fa669afe3898d7a08f632875325b4d54ab8fee119875fd8e84c5171b2c42e5563b05a63755563f08338dddc2a55967f6318bf95aa27c59798a16ec61b75acde8b22e871db6811f5399468b4169353a3b62992e15b6e917ac8d3eb410232836fe17179772fea60b6a98c43167bdb67be99ee566d5d28714654e3b32ac7ace36ed3dcec2306f84da9d0b80aaf895e4b1165319c56a9af0ac4ede897db1ad30efdc6d6372d961ee85b0ba46c1b542eed09c2758a7284fce31b62d1b5615bbbc15add941593a115e43978b0a38bd17b24a82f6d02151085a2f2780856c4cb0d7092dc9efcb043acb2bb69a9610565485ee4e7bf2da6038e05)
(br 140
(pk 6 24 0x18a69fb810dbb7bfca3e15273a43d049a20f93f9e41e65934e52ac85ff2ca79cc8d7395977bcafc4b3b78949170ecbc03e34749dfd86675f0ba8777717f0642c7)
(br 105
(pk 6 13 0x17f31ce69fd7211fc732bee0832671f5c879c2a42bd1156e650bdef0439e38bc8495db45b975e1eebf59e937e2f4157b9)
(pk 9 29 0xaccb0a81b5be52cc9f7f664e4ba5f015d42a561741d785fc76aa36721766466356999f41ddcf24f6306d7723aa9cf38f3ce832fd7725a08afec151bd7b2c38bf8d153923ece0362a730ba2ce5524b664be02d90daf31bab0edf6baeeb3c728632a41bb937b32725e3b4055abeb85777785d990d9c8d58773935a6841bf70acf3ee2a3894918b4d060db1b0eed59dc2e7c715a778d9cde25f91c2b22a2d0886bc1b0e3f3ee57a780bec3473bdc6c7f1e592d34233e2faa2b4599b7db4dd2772582befde778d2a8d8bfb258f89efc35a6f94c088eb21b632bd3efe2afbb687f06bdfcb2caa32a8dc904cad36f89ce4c607db8abc5e5672840a831048e76fc85ba4e34527fb868a276ee2d3f28443f656b2c63b202970ee1dd7eed86aabed452e0245548ce2731f39e416b9d94238db696465b681456f9af17e4f0156abd04e62f6fc19ae3695f7f32c04352e69fdf795a7f41b9c4f652b4f9042b02b4d9a15a3b9d5ef101397dbc86e3855ce5fcadd42f1a5323f2cccf8377c2e06caa1708042a5ee7750ab3e172792eba43ae15e642b6d39bba5))))
(br 186
(br 119
(pk 8 23 0xd9d5de53946856a751a138a7717d83c9d0a6a2a028228e3e29efa5619a573523ea6f233ddc53836551e7d884924f0d754b04e8b4222d0d6e28c64f23a2cca17532af0564e9756a13461d90e2dcab1cd74b0850ff6fdc3a8d7d8d892d306eb908876d09c2b1a6521f19ceb7747c75bf8090bb65b9536bcd52c74d3b6e443056b342ef0d6fe5fcce08e2cdfbb45575ef322d74ad3897f0cd0949fb21b1b3215664491a125b4bc7302a16dc59937e43eaf42109562df49e4b3b6eb8e05ebdc8874dda5fc5468840b7149686be935d266ce435b4d341a901ed3425e31c57aaa53ad33925a1c7c726995fb8141572c7f1)
(br 105
(pk 8 33 0x195ef0624a598fee169b9d357894e27132c55fc8f2f92c5e6397c2d31fa97f17d7114467ba799a4a0568e16a29bd0cb0ebc7a66d08735ef75d3894864bae632ff37ec1fcace417dc7dd3e0993f82bcd2721b293e2fafcc7f595e831cd5e9f08ccf8569e4b3917a6865af17a195e13c342051c93eb731cb8a12bcceb497492e22b9613edeed7e925d3e8f8673b9cc11712557b36d79f178957e578d4be4c8ee5c41b5f653ab243b97f2b099476911cb897c8ad72b86532f0323b3e2fb90d5c42358b17d6e96777)
(br 91
(pk 9 35 0x2750b0ec3e52558f7920d9cefd77d6ed5a885aee92f1dbcd3506d7459caa3c9e23f4c13eb88c2be100a091c9ed3158ceb539abd352e887853e210d91eac793de6ef1db84234d2fa71108abe9a581b2a119e75dc202154f93c5cc3857ab5dda55c711db842e1192d3527c68ad1c62147513345ba2d48ec212baf0ae09af2e4f11d5e1a82b56996e4f8aef20e33346c8ef24f47838cea369627cd3ea5fee5a95ed7eb8e54ad58e2a2727de43b3b93dda45a3bbde6e4729d2ee2bd42367c3f9d516b4cba4f9af2fee38843ee2ea29662c2e6e108cabb1c4ffd9d6ee0a86f57dba66a0267ce6c872cff88fbd72eae26bc7dbe06b4c135efa39bdc2b6f8d7570a28f4660fed56d7015fd5e84825a995153e06c2d33e4b27dc887c86841699f5136ae02cd3dc37f62e8b8bd3a72923335efe7be6674b527d05d6c9f6769fcb37f2cdf6ee1ffc60c830a9db1702d273bfcc4f971788e730201c73a4660e39dfd095f351e9169a74c7959d0b914654b98f91e578d307a8d2039b4ac7af203be17fee3de2d42733a05)
(pk 9 28 0xf72fae90ed7dd7c74145f021190cf782f23117fbc6c9abf836ef7d85a7b8b945c944a99f0b8a0dd3ab4da2aaf3920e8b0fc3bb8f3417dc6202a2844ff882326ba4351f2795e42367362a0ce49f09f2faf34216f92a7dc0b57e579e81442590d82b0fe6fc92a71990e5c043bb3e74beb9660de6497b287ecf75d104620255c71708464234877f5c57d4b35f108142fb0c4abf7258ad2cc7f7d884df816c8bebeaae5376e38119615f5fc1bfb1fddab3a6bde1950978bf1e90a6bed7f2ec33987d1171cd98c75d1f05ee2df2998ec608d34f7432145ae2c710d789c6304046b8d0b47ba167cbf93586be0d2f31d5e052190837bcba66c052396e4d5f8f7a85f75b26917ace67d996f94e7da1bb821ea36b51fcb2a733e7361c5e10fdad4054b91d87c0e5bfb937ccf76bb341b1a5b99f63846ef4786640a15fd5a21af6b86a75d2214f887edee0dddd5210fdb989f2f00a3ccf97ca85ed7f11ee54967de393eea3d3186aee5f7235))))
(br 140
(pk 8 24 0x19636f28b2aa2118e71f9f57ab9fcbc2cc8cce1fb0b9d65f25928d31b2b2068b2dc9f17e685654bd06ca2bd39cacbeecc2e739517befc92e4b824bb28f7dc73b2ca925a5da66d7386fddc276298ec31f16f31f46265213dd7a2fdd1f2a785bfbbd5dd99e70505a153b459942ee14730e5f388bef2d354ad4f3443462476ee38973d3becab1d58f664361718bcc66f03020af3b0e2fed)
(br 119
(pk 8 28 0x56212769bb7ef87010a857ef3519616846e71854538aa15926b4cc6f730e7615f9dfc3bed04f7f1712da88466d366465fbf08542732c57584752b47fc44213fbabd94c521dfc65b6ab4769ca1a7d557f708ddab570d88cb436bab4b090d48f758e1ddab2e178ba9614d42e8fbcccb4b0a81bbf815990d1ea3eb12698dae31fb8ecbc428f3df962fea905ae118846023453bdc6c667bdc41b6d2593a5e31c36991ee5fd9eefb32d35709945e4b7259430bf5da7770680b0e8bc7)
(br 91
(pk 9 33 0x32c6635c9f25ba47ad316af6261d8ced98c347191c1b67dc5e36096362f1da5fddcc731708c9ebb808f7d712c6c0af3af74215b489deb1f06a7836e601173c88cd7bb8ec8f86a689f0ad09e8361da69ae9fb20cd0f49e4429fd3bf865934ab3e4d42f33e55c8423b00999cc71278477f5496ecc85da7da4f0dab1ebb9b573e50bace352cc7174a74845eb1766cc8ccf7732dda667ce5dbc25fc27fddcda6723885ccf846020d2aed36642e67c54e6c96fe62ffee5fd8c76119036c2b396e1c63d0c7eee4198c4e53e364bf4b4c32c6ec962bff991f67c27d960577fb106fe4f86a3c690bdcc69d30cd467bce8f5626c2e4cb18e6a414e85e3e36655c68851e3192cda3d21ea0508734f747363f9c818cd3b873f28f5a8f9b47369103172ffe623f513eb710a7869f70dfd97f32c6a5c0402ca27cf2da050560be9a17d99669951ea3e32ea4b70133e8a188ac2763821527eefbe7b8cb2bcb3dd7f0ae9d748f53547c8f068ea37dd2ee9d73dc669d8657a0669a2855e4667f32b97e27b93e42ad73abde21b06c9de5da4701c7)
(pk 8 30 0xbfbdd8ef27097f1b4140ad7698b1f7fb5f42e727ba11eff6665fc2efb739c95772dd242d758950a82d2faa5962c49d7e793cc9f83771965f67c761bfb5fd710b9ee543b0b47af134859904c431af1cf93fdb3ab282eea050a7bf9f606d8c69a47af26545fb80aab8fb1b59ce70c20b1a7cbcbf8aa19eec6332ae9a01796478b166bd5d526ffecf715349359647bab961c15f761dcb17afecf8f03f742430daf81dfdafaecde48e029163796e1bf770bc58776e38592f8ddfeee35))))))
(br 181
(br 96
(br 143
(pk 7 24 0x8e54da97025bfee1a4f1efbe0ef2fb5fc6c36862548e364f5ca837db467bb92fe2a4f7eabdf6d7414bd0ef71b0380e552d36a3e4eb9189bf9e421a67d5e7bd97ebc92df6835fea8caf2b2cf22846b781dfa8336aac594397fdf2fcda0749aa97fb20415ce4df3cf8d5c16baa3e977eabc24013feb85992e56837da5)
(br 139
(pk 7 20 0x5925b22b27c0f7f78ba856de3dfb8b031c5e294cc0d15f2597b7312c582b1b0f03c9f4f1cc9f2614efe45a5bdcefb11dcca4d69babc42bbe832f8770fa1c597b0dbbde22b078ccdab106fdf8415ccab23ba1036334d53aaaa2a1cbe2a73e63f76f99f3dacb928ba81)
(pk 9 25 0x12f791d64a6837f0c543939b4252a27f720c9857c4e49d25b78cf9872a1ab797d05944b8e2380f8c5077c475561e2c59aa1a6581d06f11ee8f8e09b793e63c9b1422a3efbf4454f79410084d12b17f4aa1d26c52f97f2706fdd6f4e9b75666a09b433b7ccaf1594afd97198dafe9d596ac7101f2115871a218e3ab4ab16a901bf778afe2afd4a9d5154a874741167dc566d1545a744b7f4113e79ae65a79afd52e073b9ee1560ff3e4f9065541e3afe7f25c9c1b1180873835fc47b7a0a784f9dfc5e4ad4388ee43c32ce1214ba2930d9a62a1dc18ccca10f7f2b33ff67484e3fb9683df19c9612d59cabc454f856c9e062b8da65fd995162fef7a1ca1c7f29916c472cf8ac5e6ac488a968b2383d8fe46539f394a13994a1f7d16c725751a239eeda33837968311cbfd11592aa4da2fd5094572a19caf2acb418da5fd0744e457ec5843e5c15c549f1250e67d065fdf7b63)))
(pk 9 32 0xce5dc7fa93add994395f70d8678b43574fb1d066539df17b5625d0b743c22efadd2d1885d0f8f9de5b7ba4e07890cb8b1fcb71dc972b4b5be12fd27bd977021589517ee0e2559328bd770149d12fadf28b35bea1dab10ec70d89cb7f74b457e4abf6178941d161b754980eaaf2514b6ad438e62fdcf77b3de0ccb24c0a7d8852891edbe25a2b184236c7188e2fb15b21d41efe5f32c24056f813ca2cb7dd04357ddba074b405064f5a13d7776d2d199a36ac56a4a912e150e271898de516dd32c7bd9a27b9db0f5b944564cf3f60ac1e0c03c5b34071953e892dab6e83c377f3765c51bb96e06bcd5856d12ea14a0aea316fd06cadf6095525afe02a7ca625bba2b2586ad599c135f419f6a37719408aafd7d8a8bf86a5399b66593bb7732c0527c55684aaf63f84b27c6c84acdd4a5de0c3bf6d44835b9ccb84a564beee381aa7d9ab94562a8b39216391e5301413d4941c25beea9964f9e12d5159aa529ec53dd97195779312a0c3c625dc55160f67af952cb13c1c4e1245f93a84bcd11547656f2dd0de2bf76f))
(br 144
(pk 7 26 0x2defa5102c50ae5cabbd668464b00f9a4d52257533456ca0c5663170d8c53a4ba7c1e799525774b22a3401315166b7d264f8ee1a9725b93c9530f1c2b6ea7bb466869093e722decb74362e0f27b1c27dc59a2212b07)
(br 165
(pk 7 24 0x25c327dd48a3b994365ba5c5d13508dde2751878e5f5093f64f25997cf27a2cf641baef8be9765d1f45bc93dbf771ee35072cbcd8e04976fb7e5316f5dc349e2bae67ae927d4656fd1602079d0699e35bf99e0d55e5bd92b23e977ea2d6f6398cf725ade670939790f)
(br 107
(pk 7 25 0x4669d2d65e685995bc356a3b6c78e2092fe81a7d26478c91b0c516272a5fcbf93b5dba5d09cc58a478246eb48bc725a47b1e1823fec6a171507b75c9264b7e7d5a11b1dba438956e45bdcd268d3ae777bbe2b)
(br 177
(pk 8 28 0x971088724f1cb786fece64a2f66fb9e06674b4c7ea7b971392eb75fdcf0c04a2972b1458cdeb358e2719dbe025fc3696e7650ad3c62018b35d0c1c4b8089cb737e07c725ede4f8c5179e12b1d5e275be886ce6fcf908c6438c6deb9c33cb8d5c9f28bdd2ef64bef93c62071bdcf68c19cace45e4b090f0566932baab3099c83db0a2cf64fe3934c6cd37eb4974afe17b21d265d7f4d52d23dd572bcdce256bec79bd86acc43bb51f1881c9f1269f4f1281cacf3027da1e7a2c4b6f0352ade03fbb3dd54777)
(br 174
(pk 7 17 0xd415eea9d773199e956a6bd92ee9a5d4bd92e9bed56e6f74936d87c67193bae71a7681c4edf67b9ca6bebbd3e19efbbbb463f94e2f318acd7438a7521268854eb21e047de42266e80b50a9d1e45ab5f6b2338052ddd0ad3e27d8cdd530eefd3284b7d5a63668add5ce438c6eabbd122d9ea223c3dec479bfd415c5a15195)
(pk 9 27 0x1225acc3fc363ab329974df8ac63eb8feed9a4273e4c5e5aa78ce395dd2cb8861fdade2acc849deb9175a456ef329bf279d49e1366894c897db278bc9f329bf7eb3d771a893259a76ffdb0fb322bed01b45757d629949f74bbcdfacab36313cba3baa45565ec9719c243c279caee9564a64f8a6739e7533d2a59be4b10ea2acc381d493e5dd964c97328781e3391e1afb10e328fe47a6a9e7b27cac5c9347c68f355a692190e6573bf4771534e12acc949edf270946fd4f3cc62b07ab424caed76cf7ba13d52ba21c1b170e32a64c93ed24e8927fab721bb67310e24cca4f86f4d46d749724b9d6f1bf774f798bdda4bb3dbe0f2b1db17dd2ef6427a5d750c1e7317b75de4221c55460a9a5156855cce3328c55cf776f89c950c43848718382edd27ade15dcead63a8867a522bf4493cf8cd3aad5d3349c2b078b)))))))))))))
(br 144
(br 115
(br 161
(br 170
(br 117
(pk 8 22 0x25e5e5d973547b0312695c7caa465d7897e72b3363ed5ba84af3a6e6f57a3f7647d76af0579702132238110e1d54b568f91f97fd063ce021aef8052f0c3281669772ec39e35e0325a020db4a132061d1fbb50c4b9a67c5dfe3fce455dcf4c733116ba67e1f80c96810edd4cb5939e700bfd94dc09e9928959f47d5e9321fe9e4774e57e90e01d58cfe6a5c022e33f5279accd31d7fa98032e29)
(pk 9 33 0x57b32b03563d41f04fb409b336726806728fce569267ea9cd6a37e26b593ea702d691ce99562d2ae1cd378a8c2e6997bf49a85c9f56ab1e59f3201f0b0dda6ab1ecc9d9357fb4c07d99539a6d2414fcab64aa260b955b4dfa3b099de9ff3097586a99f6b147da28db0bb46eb11d9ac2f8714e333d291a52b16ebfce921e6921f974c51ec2ef1469a5f1f0cded345a6b3b5ac6e312d5d1f1c5cffa40c0b53796bce377a698986f232ee5207ac2b174911681ff0dc63baf32f1fa24cca4605ba45bde17913bf9c47d46ff26a2d3bfcd6114758f089461167ddee1cf332c31dd5195cebe84c62456eba4bbd237abb0e3b107c4d17037a9ab1e970b9ac77e22d6edcc4b94e227369a46af45a131dd5c71da76c5a91b4d452e3b09df42ef319bdcf51946516172ccf51962d1ab9353527de5962ad785f427fa539356925fd476f23f7393e17193a9c9a67e1925b55fab3ae207ba8b996e72effc74f25f6aa52e719ff358a463b665871c9f8cfb9fc467ced035a33e32130caea32d5206d6e92684c6ecb39c6ffe73a7c2e1ddf))
(br 158
(pk 7 20 0x19f19ac864347eb157bb4ed35c36ac93077face0ceaace3b418647fce558515732d5810774372d054ead5de1a55b233e920fabc8647377446b1cb86cf49a160c6b67a7467d5de1b871e31f246a3cb0de3320c65bebb590a68f9e72d9e38b2aca6ff0de7e6489856831f8870c86ac4d6ff1d)
(br 164
(pk 7 25 0x67aed39516ae2e91db34df86fc3da91bbc2e7f8c871f30d13bdabe934d6cf69aec329185de7d476f543ef1064ebe613333c5d46f19e6764597569d1198dd07cb219ac53979b5729247e465e91f14f76665119f38ea6553b9c4b96358fc2f6488cfd309739060e13df)
(br 166
(pk 8 28 0x47111c50eaabc7d1bf0ca01317eddb96fb3c47be8915b3438c987467f9d598d3943779d6cd23846f37f2892c39e611ace7178a46ecdc23f0df2e533ab19f79aad48667f51694678f57953222cd08dc25395726f6bccdc3c911ba2d08cb80302e4cc0d03623cdd516841f652ae7ac49a4fbc8bd9655ff1fa41787c421c29aa3559cc7dd26cc9d70bb5169794e4ed893b06388a3cc9766ff6b3cfc25c6d94dcf1f04a5f3c37d5a2d2aeaac38f5d313b9e15838f3c0b8437679fac55a557f9b349a3e7275ac4a74197e52292dd811a391f22cf86d9)
(br 175
(pk 5 17 0x1a67296e64297fe799f5ebb33dbf20b1692e3a3b0daa9d3322e67998ddcb)
(pk 9 30 0x5c06aa4655675b5677b9ceb1999f6a9ab11c9d99f7133ebc32ea57b3c7282d121f5c0c6ee158bb325c5c13232ac30a433d5d9c3419e7ae26cc87ce6b11c4cc0ccb0cb841aa3e86a72e07d47316bbcbc08ceb1de7956ce43eecc33e11c56ab10d55c77823aa5e55d9eff3ac1183b56310bc5273cb5d9bd5d76170de918989f678dcaac90b94e13df2a8881c496ac3e82e6e9190f9986eabae255df01d4e3df382744e738ab5d9abc370e7f92f6a742efd0c4dc56ff0de78811dbe29d0bb853471cf511107ac58729c0df3dc20b4cb58e64a74b96ae2ef322314ef648d55341e5e157b577a9d7e8bcd56d58cf8483db1fda85516e9b31129d63a6357da22aa0799fa2b129dfeb509e73b4aba6dd511136153c321b842e4d1a1faaacd87a5ba0f61ce6519d5fb5629a94e9d218d26f2c73d484a5ca95361ca7737a155988ef8d3aa176f94e85038c5fee71f54474d31933c5ee5879e58cd10d6986f18b751f6f899f9556761f1d9d6d358bb31b99e2d4dc052ac5cdeecc2e9d01fbd05a0183ced72c1e9742bb31b8e2652aeb139ad7a4a71cff39b1e26191c91007873c5994d39d14e584c6ea28f866195474b533e22b1d33f83))))))
(br 151
(pk 9 28 0x1a14fe6f773b4d5424e61945a1a27721cdd99687ba43ad47cd5b7a0b4cfa5235623308c04f77989865a6bb7e9bb9d5276813cea9e3b0a6aa2cab3bd0d5d9ac3bf333e79d5b38124e1b77a68343794ee8740d1265f7014d7dda89bd1badb73869948b90686b1a0d4d77423725c5ccbbef1eee444a719b2adf4e11a3ed856769b29ba8a7b8b8762d1ffa80de6ae4354e7361c361d4335b61257e8cde271ffb629cbb47c3ad372273f03b3b4cfdc46f5110d3733e971384b4c4516b84261779f6c17aa2cf692194edd835611fb1f4a3a852d61bb1035fb3a7e75d85d3061ce6af173a1bfc658fb4dfa658fe4a272a29dba41a57b3f47b1fb2d3a3149934e794852538dc7306ebbe0a7ee2bdd55caa2695cf19f3982499ff7052d6130a8ec6c3a834eb90fc6a7b5f)
(br 111
(pk 9 27 0x1bb96f7161178d1815f27659bcc63b2347d43ed697d1f8bd9e07aa1b88cb233fab038dc5211435935695fac5089587405261115a18a4c5cfc70aaec63eaad17967969a14d613addb0e81c2948c32ecdc21308c5ee5a7401ea9d6c253b97355917167961a99212c548d0a768528593153dcbec528c762a4d54e45798ef02eb3dec9926e768bc36ab8bed64d552bcc93de884807c0955bf31d9f1179934af6bea2be89fa0e2b59ad146c86c550a2201568fbd4d38c7992b030d526658f8d0efea2f678fa636c2ed9d611b1dcb0698dcbb2011ba462f72ca7518fcad9daf69ca493513f28c5e175fc559e370fd5725146b674aaebda615aa7eb2c9a778a8fe2f13848dc442fd4c72f8fc949abf286f169547ed348ccb2ff99d6525d8cb7dcc02fd229347e758fb360f)
(br 106
(br 166
(pk 8 25 0x11ff75daceef551c423766330da528337473eb1c574a0ce4abe98e5767b8d5f3ab28c52e372a18a19a46ef55979fecc495fc1955f2d5327d5999a83e1bac893746d862dd2b5b675e73cc2bd4231fb46087e75b6bfa50ce744fbcb748e76eab24bb255fd06bcf848dc52042ff6daa4d1bd8c59a01f3be06a9f594e95e7e633dbab75965d864eb7f0f1df7697013bc0ae55ca51fd67794186ab211afee14e8bb9d3f12846359f)
(br 176
(pk 8 19 0x374f3ee65298fb775ea21e075f763f878e5bd1cd28ddaf8f9ded214576a7253559570bdb661ebcf10cafe04c99d3bf4c47cdcf14bce13f54e11b34bdc8fb2cf7c7b209b653a15d4c8dd2e73793da9e19ee3dec8dfb6e70dd7f1a150f3901687bd846be1cd95def1318c477739debe42c3012cbee1947d0a9680ee86224d94e8290b8697ce9b34448fdd465cdd3741685c231fd46192693eb139dfca7cb25c73739a4b52a941ef105a1237df)
(pk 9 26 0xc77b876f74eae35ef2e93dd3e5fdee72630b95e36d373ac4cf8acbf642b6706965ea72d3eb2720b3af1946977e472e5bcabd9f397e22b589eef359c694d4a5db78acabc34b294f2c67fc8ad15297614e54bb948fea34922853d4f76cde453f486b14570ab961a5f4a57f2f162bf903750b81d77ee353dc54a646d8eaf15c30e72a2faf00afb842ba6a642b6417a90e4aa7c72291cdb6071035dfb9d4174fc33dd292b027a95ebee59922b27c69b8bfd797fea94829725795b1c050da7ba19f72b3b7d87698cdce1949fbb1fdde4573ba8689fb232f7457ee0dbf8f7bb32423015fc6a12fb97966197f0f37da5bfaf0125a363126bce779fc3fbab8772feae9628e61e5dafe9f7889f39b25f4b22ee733eb38bc0294170f6fb4da32c8d06c97c84578ac9570d27de528aca76581e3525abf996d301dd2cc32a7bae2e777a180e168690face6e958a952bb57df4ea57dd81332bbed39d7d76b4de22bbf8f542af706fde5df9539e567c7135ef645dd7ee8bf0c944d17aceddea59e58b3ee2f69b74e52959de50c5cfcfaef7c86c919)))
(br 119
(pk 6 23 0x373294c73767b091a9a38104c98971fabc83c56d6851f81c1bb5b63cf6657907b1d8a3faf76caf55ccb0dc8fcb0dc0e3b62adb5da3e7b638ac1e19f71944ea743)
(br 166
(pk 9 26 0x36d3189b829af55727eddab44b2667d7f2bd29272a5ab2bd293f6ed9e944894ac4b8e86390dd3e04334bf495e7e27cbebb4621b3189267dcab5558e2b014312c9ce9be028a0620424e46ae1b37e451bf527d7f0bdbd0aafbb6b2341bac995cbbd558ebf86a4d0c74970f25c331b8e596b2275cf790363e792fd225b114eec048ac50d29cbe0ff2392fad50d6706365671dcb224cb5e31ea927caabff97ba46037d5bf59de5de91b35ee1565afe11b63d873734c72be0239ea03ec3bdccc2a57a388fe71cb2f717dc87875f707bcdc80a46be84679c72aa7d52bfcb86ebe9f8363358bbc87c716f8ef19b9ed27c1abe768adbf521b9f86fee0daa23e39565e779c3f99576aae911f41bb43615f9ca6196bf99f4a7a9cba53acd6ad952897c854ac27f9d55d2721e01148ee03cee24fd29c37b)
(pk 9 27 0x7bb9ad42322ac4f226398d804e6b1ef698377f1ce3f2a460bf646d23551a1577af9f1a7e437f697f0ef933cff908d23769ccd4ef1c8ee1a31370df9661fa71ab51ffd00b63ddb44936adda1bb948c378e21318be6cab52f3a2a64c26074bbdd453acf9ab594ea8e38f75f72c67cee1e19607849f279f69bb51db1e0783a4676e3a5c5fa2592a9f3cbc4ef5198c7f26a1355513199f3ae473be8f9dacf83cdf2d5e7f5645436a2455fc7f5d946e639b3cb2e5967684a464557808e763c3657dd9ef4e372c39cfb22cf2c3c2fa28f965de553e07773d2b51fde29d59c72d60c7b93bda2fe59cd5454af27ecad43a4d1a944a4bf78968a98a9238abca884fb8dc04aa32c9ff729dde7215d5abde259c1dfc5cb0e6e32d2a0c275177d34c779e909f3fac558f1c404e53508d06e9b23dcfcb1ede58736ff91dd8774a0c9f94f3857cd7bfa8e463afbb3c9cb3975e763aed54c7fd2fcb49727cbea264bf47bf39bba8725f27c67ce833ae385ebc33e59e54d5a3a7785ce4be5e1fa8a521b9586327b952e5f3a3e5fe5c97aa850925ce6c526b4ce5556a8e73cb434a59a9ceef15c7729d0c4aa65f157b)))))))
(br 105
(br 170
(br 111
(pk 8 30 0x1b332f2516bb23d6aed87ebe3348d54398e716f248f750ae44d6578585e42859add60ef47c9a3288ef2622c7ce745874770ca1aa82c3669fd14e433f689a49416e7ab28811711ccca3aba76fcaf2f60eb48f7fa25d58f67747d0c3293015b8b7272889cdc6b1f8648fc9b4dfa13315cf74738921475ab11437505a3eb087e515b6d3220b1ecbcd39447755254b474ef59205a5383fa24ba66f5db5d39951f115b8ea2f1dd58455ed2348108a88915e166e97b595e126e3928a338bce657fd399b3926eed9578617bb6329b3cd543a2217432df7c2dcf744479b80a3ee745c1)
(br 119
(pk 7 23 0x14f0c86d6cdb25b7122bdd16bfb349c563f1dd1f3b60baf17876199695fd40b736c05a4eaf42ece310dd38e20c6be08859475b8b347e2f55158dc3282af6b0849f4c5542585ce35b68f866182e0bf517ba6195c53644472167c3ffd2081)
(br 122
(pk 7 25 0x42a5d9922bb47e2db8fba8659953abc868f90d134d57219dd74eb039688684d21d578fd0aea229453ddb7c7b632f92e630dabc443b04414a3bbc97c8a0e52b2190d084dd43a733934bc93bf425a2df07f1f56daed351799688ea5a5179275888baf24821968ab31d11318dcbd393fa72eda5aaf0b10ba97a8279e481)
(pk 9 37 0x34caa25db3134b45ecfe51ac7813e7f3592c23dc5a286c5e72ea9376845c1511d7517288599f1ec9f05ba9cb18b8a2c288e0462229b9475679fd0912d39344be0ea39adda67ddb12d25f225edfa691ba089b7ef3b563124e2cbbb2ea633b9cf1f03bcb98c9463cee493816aa73aabd9acd25847e9aacba9ca5a7326c844e44591d22d7b7525c82f66cdfa4a314d4ab91e0ed10da146e270947c443253877632fba816d37576a148f2ae538653602b13f83b6a2c9f98cd6e4ac432eafd3d937ce1dda57e0323a5da0d518bddfa27514584f90771c043613179c92d6947cf2d60b724beea350771d724beea5382c8af376bf51f15a6a15cf75e04acd2b1d4297d74e6b69ba9c809a4bd6ad1f45bd8dc24449b65134171cfabddda19d9f5fd6a214d23c69a6ce4ec2d591d626b3360d9a9c879281954a7b8bdcb14d135bd23ce93d4bc76c14361335ad5a62117393d59448e83ef37ba59ad48f55269ce6a08b4466538ce29e5a6932f25233597eb54f89b4d7f419d4fdb02eaa9b5fdee9ab6122ba5e6479553f1f34c36bfba84d7c05a5e9aac4448f5a93e23e3eed9fbd8dc330c1ddf))))
(br 165
(pk 8 29 0x4b81f923b83faf86fd3f79c3f82109fbdcb7433addb6989c744f96ebb41cd0657e4512397104fc74e75fc6c9ff257809d187c97928b241bfcc07accf266829196eeaf617bdcf6d648fddf9f664370d3519acb145ef35c59a37138f60e03dd8cd16f3b0d3e197535a097e444bb99ec2dbe0e86e13e51639d11143ff218578988c3e497e2fe091e39c1baac89f190ee650b02685c922adc86d61ef93e4823adf0b7730d88ffe38e97086cd6bf09bcdbe827b2dcdfb9)
(br 175
(br 119
(pk 7 19 0x13dffc4e7e175407f7317fc311766ac476948cc88af22cd1ba52388cc26b19660fd549a85360105bffa95577a605fdc17e58c89b7f19a44653708c580ac58e05d7822ca9b792abaff80bb8bfc051705ac822064432d37fbe9dab10bffdc6bbf9ef8e9613833cb01c2eaf1b93c329b2c20ccd44dc7c4db599f5fc66fac3)
(br 122
(pk 8 30 0x1cb4d8ad9a37251d34c26840bcb89fc9d63bd17aa45a0e22c3edf3ec73f655a6aecd9accb4e0a5c4ccd31386652579545da619f33fde46c8fd889b831cc7fb98dde60fb826c77fd7a04d09553622cd26ad2f25e8575e1b1378e12d54ba52052d41f489444823a272f4d20effb4d06794db28429b69a6a1941914b8a9dfe731444c9e22cc86f96b17b89e1ba894d347d3626f2d62274f84e139127bfd8c1d2aa10db9)
(pk 8 26 0xb98a1bf24dff92a3e97113968a86e9240dd2089d22fee94ab36ac62972c79cd2af4f8aa9b63b1529015886d2e7b9bba4b35d2d60ba399af2e5d484215c4272d5d8cd1b277f92d373ff96e4862f974a15621909bdc36bf82ea27d8c690cb90aaf713ac559865c2e59ff90da5a33188bb568b058d8537457f1d13dce4702f1c87c114533e12d35d9fb1dd5e6e742cdaa5f8e4958cdcb41bab34b0a75620b2fce62e38864aa725db1985e18e734c7e5a0c4273f3218e8084d2b0eb9643769b09a42b129c76c50ba0c16ea2219a273b994afe578fd54165f9c9cd3258ebfba5291b1c270a6f962790f24e43f1776c15d5ede84786a238c4d90c71e68643f0b5880aed3e1599aca4519529088ad2e732608e5b4dce1d3285d37fe5fdc243f74a4323f3707)))
(br 180
(br 137
(pk 7 23 0x1442e163f699113b19c9cd1669038c63a4b0b4fca4ab7e8acc6bb2ae411d34b9c2b94e6f57e336e211474ac0e72b71babc227b2508916d5941b8ea122d6a37df0889eb10704437a68bc757844bd06372dc5ace82fc934e6a7e108bea9d63372d160d9bb1d063a1fb19c9df246d70c1d45a089c193731f9)
(br 158
(pk 7 19 0xb77f954943655fc96ae4e4f4b7c45b10fe133c90ceb5b12c60a6aaf29dd5cb419d3e4caf62888e9370a883995be2293bcabd0656791d0d5d509fee5a0a0c3adf0d44ef2c674d58319724ca3f8f7a60cf2c191d3366f5db0d49adf13a135867ff8648cb6c1905a155e9e477f92c8a2c27333acc908c179dd)
(br 166
(pk 5 11 0x7bf2dd411c9ec8b7c3aff218de3f9068a11757)
(br 173
(pk 8 20 0x2283abc3bbd81df21757a53929e5b96e124be4b4c2e27288eb29e40e6616fe4377242eaf42a2d2e8a322dc5b8bafe123500f54b713a7eccd112f2ca2de9c9333966eed89c2f0c0cb927f37e1b138584707161860dbd8cc16acdd651793d8482fdb821cfa56a758fee5a757682190589c9d3987b58438c56651bc32f4eb66abc1cb13378d2df910441633432539799d60fbe72562bfb7c9ab513f516e122772c6466f0d82d5e652ce9a34d362d21f22ea7d705098966619bea9169960bcde77401cfe886c1672bb1d6776f88e851dd7645041905b2acb89f9c91cdd5e22f5e7)
(pk 8 26 0x15f7133e9745a4d0d96e820d83b4fa5444efd2fc56f23f8ca3aff06bc93cf38a732a2d2ab6998b6a55c738dfff926295599436edb4dec9a3a60c196ae433b935e066e2b545a4ddd39c1b5582833f83ff6c2dbee67f81d052e08ffadd066f41a9babd1f3972cc6df6934d5444328323c6f0c828634fa5ece47bf2411d0ee87ce1cded298cdd16d83f4a5cb89b9612f4e5d7a15ce633761916f9e7fc8241dd26f3a5ecc61d3930dbe116f473f2bf2bab9da5a8389d2e2c7c8dedf063e97b22725799b69bcee9c98622bc8dcfe6e9d2f6b52f43a68de4e52eb79d)))))
(br 185
(pk 8 23 0x5b8cf9db5455f30b3137429fd785eab82f35d78c8eda6ea269af1c4fba4a3dafcd2df2d5bac6058d8636b4f837e901c6544a76f9d2b70dba91e6fd063a02eaf22113f198819b8d6af1bac0c2b8ee02eb0419c779dd4b8741d4ab56f9a5081776b343612daf22708385a3fba3adac0bebc66b3f0a09953647fa8d6054421b89392dfd3774dbe4a32afcd2f2839490485d41622dfe7)
(br 122
(pk 8 27 0xa647d0d9a737ed9c69d5b6936ad41f0e8cd8e11c7eaf22bfdd4668fbf61a19fa521d751fc5e275dbf49f197241d0b411c24f424fbf51f10c10fc2d263321ca55e5663a257874c427109a7ab861b0d33f8b47486f9466eb0a428ce460e863a6df5d113bf5d54e387064ea9931e685e68c236656a9186d9a8541bacb5f221a78c5a455b883e966f96a6d9afd6ec334a461bf310a08bc0e96a3e41dd6fbc81)
(pk 9 32 0x8ea295164201cbfe2b34a6cca244e010394ff4f25668cb8f447f5a97e26c064e28322a6cf744a2667ecd243b963d233bdcde710b488aff668d96a3f8775f9a51c1c0732a7c27da5922529b59c9f47cd1ac58e9d07fa744d3173acc914e45b2da22389325f59f8463db9a46174a429e0d3d9a1ff39d60e05f4dda3d9fdfc5a93cfc643967e8fd159d7fff1069b55c4df51157f0fc3f63b33546594a46514a536ea6689fa487f6a5b7ce2c24dbac1d0a176ac3f8b421f91f7573b36aa144958bb3459d61bd230e3290b90b57e605e40d3617a2bfb56195ecdeabd0a174273ca52345998deabd8e830b97eed81c6e1807426973bfe086925ff63908e5ff909dc322718f908b59ef8e77b7fbcb180e2397e8513b922383d56fa0bfc4e5a2076487f062ab84aba0c9f37af282af62b7d233f3890f80e160de2e34f161ed9268cc6df73bc8c907bf858f639244df511d44c5ab3ac5542bfdced5a2efe661f8d8e810c4d563a6c050a4b968cc47d589d7f0095e4da3a15ab669d6174f7fa528bdd)))))))
(br 100
(br 170
(br 119
(br 111
(pk 7 25 0xbb315711db2d7fb28fb4c1bebde67b7a368c9d59b1923465b3c6ebf836fde09d6463257a5325e99b3664a6548d74e9688864080624d1fcf3f2ecea37023f2e2cdbdda6011906c16b3a8646df73583604ea947f62fd1bd2ef15625e336023f37a0d6b0bec42ceda152d34ed5bf4297b0fcda8579b32b395747c769b)
(pk 9 29 0xcf2e31f193a6f233b373d36bb1dd0a6793bf4ca5500a6ccb539990b02f0e30e3be7996bc2f4219755fc1df3caa191dafe851dc65f90649cdef6c357bb0febc3573e7c313383f05b3a75db29483e0cf9f72c576555d390fe41f3324c671f31c13aabdfaf2f31dd8732852315e8a659e04367333eeabfbf618ed93633a5a1b6932c9889b0b21756988b4c5922393676bfe782cccb0400f3ebc32fd3f4e70c754711d0814a26c8f895694036fcacd059716599a771586ecac539afe2532c1578034145bb1e66b686ae3119603bbcfa909b359e2e958a14e4fcbfdd908e46431fd1e642e437a8e70d29b62c25555fc35723e15f3c4cd4a3b56c5414c6857ea2d05ec1dbacf24a5b4dd763dde27e32c2d5d908d7a63197b2862bb1f938659ef76eb7ab84e361de2381aa8fcac10eca65b4d0a4254a6bb632d78571398ccc32fb9d35f7f3d8ca041bf2f653c9f9cf934c6193d91d7a157edb4cbd138c96d1d8bc8e3f18c591))
(br 123
(pk 6 28 0x147a5d50a6947ded692b5789948fb92c23da15d4d3de3123bb61a947b1176c630423642235209f903197e43f931edd6bcff86df)
(br 117
(pk 9 34 0x649d7deb56591e5397c3f72427b0c93be5fcb996714761cb3f713c58a5f27ceb553da98092d1344b54e5e2166299ab713b34d4c3b3cf8564b395ab34f9cd3868b26a027599b47d64e51699982e9955b613ad657129a3e4cbbd59cb0bb3798ecbbe7329e9d1cb2e11cc91dcb6b4019cbda3b6c0c9a957bde2d59030d529e4ce72df47c40ee2156cb0828be5ba6b8b9ccc8bd9f3b596649cf4a6c4d8be67d26ed1bcb7a8cb128adedab189946e67d16cd753957bb752591b9363392babb608549b9fdfc4e59198f69b0b00505cc7e55b886fd258a2f997bd1ca1dd7155098ce361ba4cd25f298fce7cbd3364db9fcab41ac589b1ddd55a82dea3e5c52964da698ecb551a6d712fbaafe19e09db26c6733ed6aa4abbb3dff80b77a6cb0a39447af2061b1edcc33d5881a995ed28b18bb66d49994ef370ac092e4db14a7013d97e08788fddb4de9a5d05ef0c26a3f4de9bc4a72fb1465d7bdcb0a0dd89b0dee23b25255b17fcc83e4e03)
(br 111
(pk 9 28 0x28c0cacb681ef3362e55f6ac9b68394cdae9c1b148dbab1a4fd230ff9c1ad9c21db32cc3314bdcc5db6d49e5bd28905b61479ef7524c73a91f7dc05444d2f4b5624b5b46d2ed0416f5754f79bf75016b1923f866e413bcddd433b7e96666da68ffe86ded9139d7694a64b3447e14bf47a74b5a3935ab139e4e2c02ec79208b29d35ef3369b765d9ce0a86ed3bec5d2435eaff57f0580b4ae745935713f9169cd6aaa5fd473c52c7cbd97106ff5233f504e61fec78899f371ccecfd247ab1bf547c1bc1755fec8cda0d69d4e6d8f0d9a565297147ce66f5c976d04a72fbcbd8d3321b6a9bf297a8cbd2a954eeb51caef47c030c4d8204d992b618ed6a19299bd76d907d46df41fd088bda473a47fa861fceccb7b2fa28ece9347fa490fb31923b7eb99d50c48cbcb3d5fd29ccbf32523b332c90b0650cc9b256a1a09fbce7e22d16b981bd5d29125394cb47ff4daaad69b)
(pk 8 26 0x432a57f324cb4175059ccb8ee8f99f1f4cc5501a082ccf8fe8889d484e54c336923a53ada8690c6925e1aec163b289fc4516f5428ee33e9a0580c425605979ce9fef0e4d13901ba82c7e225f9d59f2ecee69428e4ceed86ae56e6739c9a3e4722f5d9bf05888ff162ce2f724aac9a3965d504b0523ddb8694ad4036fa2d29cc97785ee74c5a979cf69e401c5a7615a0a7f0bcef74a1bb7a63f9d29a848f858829fd9a45abfea9b)))))
(br 165
(pk 8 28 0x10c8f857d1db321a90fbc26bb13b3c1c05e6388882c030ca0319e6e188d8384c38d10c7f4fc24f924de461dee1937e1192386e6b38bcfdbf907ccb8d8823bb370fe884c6648c26eb06db7fc679de3486c865d2fd6b171692fe1beef309866d6ad239b5d2b38bceb21578a443219f838653e0d0360df2a2bfff864220359cda39fcf179b8d33f72432af4140f641a1b70abca374b583f074f8ce6a0dafe4751198884de6bb00c33d40ec063f07499093e197935bf5c9ffbe437b)
(br 175
(br 117
(pk 7 18 0x299e16d6b333860aa908505ac6c4287cf33b06d1c1be7023ef3fc395f5babcc36c5aa214a44c79d53cfbdd4e58a021b3890c04d655829f02fa46bbf907dc65864b17cd51382c4d83808aa950f74aa0df9f73cc13cb5bfd160d9b86d86fab3f)
(pk 9 36 0x6ac36beafeb147d2d749188ee0294bbe09cbf24f2523b3483d240ee20a47ff9ef25288dcbf3364a349561f8cba48ed27973e2ad1ad17a9b0d60d1dbcc329b3367372d0a69868d84c66fdffdd2da28aeffce5a8f90ed3640d9ae923f38d60b47c94dae44f2a86a3ed69f18a4d9cc361bfee482cac1ae5a0ce60c99b4d9037493f0c49c1af2103bfff7092d6208d9b8d72906aab963f388d6323282c341b548ea91f92b906c3cfd542368ccdc51f698ec16a974d50ca6c6d79a14bd5d392b56a90a44daa86d521483729256b5fdee6636d7885710cb963754a0afe3b86708ce2c0b1de76e90a46d5e65bc5997b8689238805ff54aa9b0c955051b846389f9ef1657dfc332c9aa21c50d5c5eae758358ce169ca4ef709f955490c4643ff76b23ba0aa4ab13b82e1798fc6a882febea9121f1c4f3332a899eec91929f108fd7d73abd56187ee437948269b06626f7190c91b7f37456e7510fe1a2c1994855757af225fcdce492413727ba7c2ac172c16376ea4d1f5d9f8ac055a314589226914d82694ec53faae176664b963fa11c3ee67d20e97))
(br 185
(br 119
(pk 9 30 0x3300fdb75010fe0aed1f67b2867ab7eab445a944e3b57b14365e90a38fe5371dbb3665fa75887668521b2a9131023e755b427368dc629e26c66165519154fc169360b2684c4df98d06bdd8c61f7bb56758e23bbaace132f4661bcf3693c0f2626c062f523125da09c44cf9349665ed49bf43242829f8494f00c2716749effcaed86a5a4b5d9f8c6956c510fda4f00cf72255cc87e5eb3ba8559d6329ef9ebb788068b194898c5eead3918ec32426d0d8cea4748dbc43296bd5d16210d95778bcdfac3ef5759cc6d58eddaef4ccef4fc1ba92784e5222c1f9394923eb0bbdee6591796507e1b09d086ba9145b566276d160b51f3dbc80a5a4f072b573944f45feb3c05d51b8e23302d9fa618a68699fe20dea9b2a88488c9d406779947eb12a858086d86608da4a21ccd865d4f3293b46aa55aaf3d82965b187e5582421a794ad591d5279f70dd3d1663930c4e11f9d68e6d210100d9f6b)
(pk 8 25 0xb8e7869082c6747d606fd6ad06197b83f7787ecf86f7145e7bf404328f82d289b0707759d36330d8ca6e6b05a8312e7c13bcd643d465a0dee779acfc36426d517ea3e0b54865d49e2282351ac47a6c363b6293dfa1947c45d7c4d34148d06ea0eea55c661abcc458a8f94e67da60baa20aca3641a68665e3481459b4d60301d044576f127c84323f35bc93811abe403df19e64cb51f0d89d8ae727a0ae20b0cbf5d552019b5bea3261ee69754a6b4289ccaf36acda1abc4324fbb666df7963))
(pk 9 29 0x6f5e29926b9ecb2ae0df2ce991a3e6786c87d55d5c7490fb4d8a4516136785ee97f6eaaa5cad4abb099edce149a7820383603e0737137dfcd613d586e6992357aa496e10b7e9d232aa1be298aad1488fcd6c44713dded1ed5423dedf3190e39a588a0b9267ddb3abb74a65a7299ba1436dce39b9dff16ad2f4439bb55be97319efc9fe1b90447b88d86f8a5a4b24862955dd7e94d2e7e86fffe4e97f29add9f7b7cc726791b8889d5e930abb97e507fd2e63a21240d9cdc982e5bbc1bebfe126bc7300e1926bf458ac6d51f27fcb3358cb41aa3666d223932cd2a5c5492ff8fd6a0188bd87b4a37e9047fd8c5fbfcc67ca24aaabc5601a4c7f1f2e293628eccd637e9340379569b45fc95fa36548dcfd54e63b7ab37fe862a6b5faf61fb59d491bb797162bdd1a1cd9e6b0c88bb6947713b960b29c07932fd7675a3e15de2df31a7c660e9ab0c3695d99bf699546443bb667c16253ba2cda221f955de22f61b628657e0daac989c7385e79a61b371ec77f2058d4331247e6d098dc36aa1f93e3944f1ab9583726cf3b70423e6a9dd6fa1)))))
(br 165
(br 90
(pk 8 25 0x17f7f82dd98de3884657a0926b3fe14a5d3574889f8cc09d78eb3bc1fdc334259c938e2ece7ffd486934f8438e03852970eaffdfab09f070c84638b32039f9b9055e7ec718b4c6764f7ea7bfe9053e7fec20d4989c568576e966a5c6e2f5b87fe6720ac4c0620953d5fa399fafad311ff45823d43b5ed845eb3ba52e4f9c90950e4c98dc3ed957b4d6e851dca68b0cc89ffde2f2ed679c236743f224ffc5ec74b8109dc7f70e91e2f4182ce6bf93a6679421a63c3392eca806f37b)
(pk 9 33 0xd431dcff3dc9a8fe360b1a38d921a7c6c6e11a0a8359c76cc86af115a1a46d33febd7e2cbbd0d8e367bc8dffc206a3626069ba0a5f9d6ff09dfc820d7fddea47d4b3e66b01cb701238dd8a971f64cb266727f467c5783e3a4de675bf49f4b8dc4e5f853760a49fcf33dd45f8d2a1fb1f7c0b721b8a82a41046e178bdd267b90a9b3c744efd333709d3e39970a4f71aad6397f2106e0d96b2753cb725a2accb1d5ebb22708686d7f62a0c9e2af7665e61348dbe8b39afc49f91588854dde63bbbd6426e73599f5fd168287c909313cdf921986cf6f8337614869c838bf0cabfa86e1a274581d26179a138c7753977867dc62bfbccfd3f3cffc8726438b0dc9db2eaef49a15667f938091f470725a5c6d32559bbc32471b8e9faef0380aec9f0c9cde67242971b8c56e0db599b9e77a5c9f390e9ccaeac1548c4feef31135b3c050d5e5bbfc7e9d01815ef4331e74d196e4b23de7fe35f91580611e48bfceb982cff3f7b))
(br 170
(br 90
(br 113
(br 161
(pk 8 27 0x20b355a9686d88ba9379d61284efa8497f31dc67ceabf796914eeb1f4a46fc97be99fcc8ff235e179f8955534024d47f5fa997670c97187ef1ddd416bb1121057970573f8e07543fdb6558b51f178b873f550ab6d1684c83767526453a6ba5ce0b1f8bc74f36675673937b42689bdeaf750dbaa133bdd49a23e6b4c89a3a75b56c3bb4ec3cd7f5403727250c5b7c92483ff39f4e15c8a3378ff0d2942218a74216f6caa53b935a551abb485fd4e48bc496f43b1263e5a9f9db21110b39203ed59379d621cc85dd4163b1d017cef2b39343aeae74ce7256ac2b0b32a3e76c89cbb5e61597e15d59723f5e11f2cb)
(pk 8 25 0xbfeff7bb178d30c539fcff651712fbe9eec68e52facd9c9774c9712fce58a425b84ddebf506a8e63e1548ffa0ad535206421a73472b92a656068b336723fa1a682fe7725ab970742c02de4c326aecdf86ad4c64173f49c83bde8f838dd7bc4cbdd5282e90d2559050c3269a52e4475395f60adce490d57ab5604e495845e4f939217f55f5ab34e96a5c3a2b3b839eb4b7ef0ef509ace2f336178d7ead48f0774de7fc822f4377ad4cb01823f2cdd52d559ca769efdfd2661ab118dc84da6171ca685f29037c11d0cdce9486f24821d2b3bd08586969f24e4d50d4d5d2827245e85de479907d395290b10fac489cef71167c0b659e5cb9a52099f3f))
(br 173
(pk 7 28 0xf22cf959dab49ab58e0b33057d355be8bc17bb1a3f34e534e524deef4f3675b62d467f32e2feb5d29b167c939d634fc8bdde99f5882c32e60feb759563c9ac39d6d582f320c9b8f357dc6652a4d655e313481549c92b45b9d7f75)
(pk 9 30 0x7f8753cb5261ab71bba42f69138b765b1417adce61abff24434dd794d0a23e42dd763b0c88a6b93651f05ba9c939aa41601fb9e79c3a591a9a77e1ccd8cdd25a6ecdeeb38bcaf519c93be1893969b55b05a6e64368cd59ab3fe7356b31f25a86c91cd64b30f1c29c119cd98ee2b47eecd31f9b86ffa3a946c517dd911a765261bfbf939222336ac32d359430e85734baa3e94338fc32558b60adb788eb4c7d04d94e4958ec1dcab19376410b2db8f91f2f0679c37a56866fd07f4e775c734c39f9ac94de29a2f1cf8c95f907c6cf63cb6cfc165db244d6ab2161912a485724acc973d66f2268bcdce482bbb37355ac992fd3f42d1f368f2dab7299763a22869537fe1131eca7c11b2ea949d6be84deed5a4c82b70c82c415bd9c33e916fdaac792f35178dc030eb93922efa8570597e931b8bc2647c9a264675783cf8069a6ccbf12c7eecef2f17646b32b59239233a6ab345096ec647252a14dfab3329bdfd1ce95faaf0b4d833fe888d1fbce1aaf09792da3749f91d534ca7573f07fce4ec2727a52e7204a909474fd1f2060edd8ca449f4b89c1d8267ddb39018b)))
(br 119
(pk 8 27 0x9b21865eaccb58fdab01f1b892664065e817e8c405ba81271550c36c6204c7042de4c2922aedfa013599892c3b14a72f55283fe156156f5ebf90fdc86f6016b5389c2e91bb5eae36958ca762f541fc3ace139f4a9b6c9a855799a0af2d0edd6ed1af4c94815b662bf99a17394289ddbf72c496d7929362b1b409a70bfe335b4bd55178c57f0c4ad0ac6196a4bd188098d7f5316e36b0e7d7ba142f655d38b702a95fd5e6e39f0da5eca15c6d531d9ee6b4a02d3eac4dc53270ce538219b3ed7853c545ab6c1602561b7dc9a7b753954b4d557f42b1998a615a6e19113626c08ad8e0b2c2e918b34b729d5ebb629c9ec03cf)
(br 161
(pk 9 27 0x25584f9c06648ee5b8f6d5852df86434d239e71634dedda47099d647ac82c9a3794c86019d9b4c3d79be5fabd96312bd0e08a65f8c4025fb2934b08ece4df8995df549916568129bccda02dac6f099af414285b8deb23f4d0bece2c26519295266b41124aaea8aa26f51bd16cb738e7ef57853a69edd247fea0b4d4cb69ac9dff869ace7bf3ff058ed5487043532ce7ad1b77c2b9d57e724718fe8bb34edb16d915b8de1317b9d4c0ceb1dac0dd240d716fbf526565696eb385722c0fb320153749cb57e2114378ba9b86b73e9ae2af1db7c2e699a7ce2f58b61724abf78f69a697559788acdb2e3ce2c16653ffc456299fabc7b0199600cc48e93335166e4b56e0ae534b4d267c6700ccb7e8ad76af18a2c086d02fd578ac629366d50946202d5f39b59a472dce7875a7237cadfa02017b97cf)
(br 175
(pk 6 22 0x42935606d5b1846edd247568c6d65842de0afc8a18b9ebd2612ff810efafff419a8dc2dd048959a6bf827ebff0caf8b18e5c5849fcf)
(br 179
(pk 6 21 0x138dd54f6225ef6823bea16fd4fe751b7891516c3ec7195cba4674a3fcb718a1b0fb3467414bfa2f64c7e018ac9f)
(pk 9 40 0x5ef6450d4d1bc4b767b9286aa3d95a76dda5c67fccf0325584655b8cbf4e73c2bc4351ecfe3bb18cbab4d43173e6ac087b226d0d4d1914c70cd5c58bb3ac8a148a6d0d4d1b7ffc28c8b4aad42809a56d98eec635e3597ed5a2dc84bfe3143fd096695be8b5fbfe8b0b8ee3f9950c4bab0135b352e4c863a56f9b7ff3fbc0cb9a91017eaddbe5f9b821dfe728b0100c7e67c5e0b457de4fb3d0e4c7fa159e5b8dd2e3bb9286abd5d5c0c0c68ebc4ada6b299a477228b1a6dbeaca1766bdc81bcd8a339c8bddb0ae73a7d8cb18e525ec0c15dcf96eaf014b463532b6147716d916a5a952377a2607de2f04672a5269c2ca6f3569de296ad606c522ff97716f6318d44a36f3fe865634b4a65da5a94aff6dbf47be705a3b80bfe08227b66da14da05d69eeb757857634b5faf10145f489c85459d5fe636c255dbe6d5780a0bc51695d30c05addfe5600addfebb29a5a274345b9d71698bd8b2639ffd0ccd89cb70ad3ee9cf19e229f39373fcef636989d16862be484b85b7ca682f67381349b5ab1dc5669add26f145bf5fe865389cefcf7258a0333))))))
(br 111
(pk 8 32 0x2b22b924e7b99d2d04db49305d5cb20d8a146e3ba3e63b363dabdd97122172db114d8349b4b2c4cb092349bf226dcb4ab026725cc169a26d8afe370be98e4911b3e702039ccaabf31ec42ebfa3fb0954346e1bd62bfac23dc4f2acbb08b9694808ef5ee13ac6e17698f322ad70b9d36795f81cb04357fef1def376b8bdc351f724d23727ba82d28e6725557f58ba8ee4ab3668fb4dcb19c614bbc6eaf13a692c31c905a6cca2777b961fd7aec493ad7f1d154733894e8fa7536ecc83620b754d5ee2a88c5255ccb8473bfb2acb0955eee15ffbc3a1733)
(pk 9 32 0x7e196b7393dc893d1faa113889f41e720ac61957a905e58e42dc2e4936251289c371d62843fecc42f71716f29109c9e652e4a185cc74d998208feab14eb4a43562b732de24542b9fc8eddb47dd432e4b2ac710aac64267defe537cc4d9b845761727bdd5b7f0e8231f98aef47e06d519b34cdbb0d507ee31827b8e856413891d83eecceb66f089b170565b99214c1f3276527b834aefe3b8c707f8e3f5a4b365385d099faaf1418cdf2c338ff4bb6eae489b191071c2e7620e3afaecd1f414abb961bd3a3370b92493dedb79a520d3377f04da7d2b1c7ec90fdeebfaa8674e184dc33731c31e19248444ca472785d8a3f255d519bc62bb2539270705b6670e35d8321d96b35ce936295a3e331899305cb5c436105838fd5eb6c49278cade885a32eda44dc53ccc4969b79d2705716acb6e3ebf3663b89c960fce5a7a0dde454120deec95b62747ccf9638e26ccc76418c957a89e3f5ff927243226c6f7547f4c1e187d418f30592bb3492d8a6cd1f255adb136f2bf5c4794dd79e7dccd5e7d3dd4aa1620e18c8aa5fc141994164e7bf24413f1d0670727a195adc86e763428980ef779b1c26b94bff24c73f27c581fd542bb07281)))))))
(br 132
(br 170
(br 141
(pk 9 29 0xb6d45de6d2992884d6ef2fe5e4d5907f50fe73e252f2b3ecc55fdd9ce5fc5ae59ab2503c8b284497c824bf32847a46d79c36388fce1a0969b97de23a2fb8ea249aef1d92ad5aaf792117e448ae712b2a6c512f1fddebe26f7dede23747c42d547dcbbb32ac9345faf39d368b22fd22d29a70ffab499728fa5f42a4d0db45ff2459896469167e43799926e4583cbe048b5d3f44dac8bdde75b68dad645989170a07f93dd921a9e7d986b8b3f1b9e4f6347b1dc1e34e657c6f4089134d7865d458943def8e005ac3515b4dcb8f8e61e26c4efff9e55e5345a19ac8ecd51017eba4849c65596aca342974da57a6d5a01cbdefd58191ed37dc332564854daee88dc7312399f8f3868b59552981f7f58193643ef3beeceaca5f7b0bf0da457c31ce862cd19398e438b8f83ba1569ec89550c2b7326d5ee749a507f44f6340fdf0bdf322eaafe339b4aff73255ac50e75ef7c71eda5be57af8c91bfe2be1824f7eaf651225db9d295f1f7f86b7cbe7da1bc5e6584ca1ebf07)
(br 111
(br 180
(pk 9 35 0xc910ae71cdcba9bf976bd4315afa91aa9ac164e9f8c631a555349cde65f7b2157f2f86aeccd18fc7673af3abec6977e48873eb8ac4e75afbb2ee7560642ddc7e248698f1af0a47d7a65139a357bf5e5770f6e876a90fa6f88bab3d4cbbb94b6f9de6fe6e1527eb9599324eb375b0f6a65f31b7c566576ee2690d4b6bb9cfbd0c341c67e1935838ea86d9a31ed7a3df3b75e5fa07127981ef3372f7566e89c8a654357a147d0c9ad3a690ef9c13ab039295f5a37766da6ba0b8e5d9ae47eb485bb5791146cd9ced647ec0cea34bbbbbf4e7071397c2224bb68c7bd586477c29e97635325d98e76ad543477d71c1a7e14f1f3686825a9e7d79d39cbfe46b1fee9f6d25b1489d0736b4e39d0a1e15cc92981ed39b5ab3bcfcea0fbf90a12293a83c6a73dd381f8e57a52eed6251a5b1bbc9526d4e89c94e6c72d8dd5fbaad8b)
(pk 9 26 0x3a9ae16639afbc149afccd72f19fdf0cef0aff30ba995f7bc1e0b09ea9a315aca3569755ec707f933d8e0f7da3ced23e056dbec51ae82be399e7e35e1c7ed52f6ac021e0ae3fe7333e46796f1f5c15ce709cf3d0bb160faf16de5deb0e021db7c7f4d7d856bacc8bcd68bad4d98a6b9afa8d1d67ca0b7396d9f808f73af21a824054c3f2e958530b6f8af0f8fea67b0cf96ef09079cd1f5519c9a4ec30fd1e1f858379c69170fec6299ae34c7d4bcaf29dd85bedad07f86163cacec1f893f75c055ef27b6e9cc07ab9f7f02ebfac9a47e7309a7534eb8a6297914cfaf568cf4dae9ce3fbf4eb0f1d40d52ed9fe4c603de5344d9ee39d5accf5dc2c398957ee8e70c64137519afe246b624a0aadccbccad3b0ed9fce498ec7e03548fe385ef635cbc3caa2f498edf297f3a8dcbde66656f2ac2f1f8c86dd7498443cb73a091cc4cb776178086414d7b1d2355433a838fc4562455d83cf43f19937cf36a1433bb179d6b17380f8ef27bc3e0bcb083c27aa4618e74fcbbf36b5f))
(br 106
(br 113
(pk 8 25 0x36ba8b56b071f7a89b528d7f6e74e85295443ba9895cb63459eb18a5350979a2dce853311ca66347c163387a5e2b9cee65b663fb114cbe7dc65053448f9979cc781eb29f6c7ee3f72d7a11e9a8c791d14772119de57e05fdc243b1c6348a414b6ab465b59afe4fe3ca68455fb5a6c470f594083ba3e65548f4d2b502f96943fbdfec0b32a74e7abd422a58e53dd0dfcf7511b4fb0c8b46315d0ab6c7cfa19cbcc3c75ef358fcd251e77483c16862f795f1a414cf6bcc665a396db58ca04bf2bc3c5f868b2db01a2b65fcea9a7245b5bcdae42e5d9)
(br 123
(pk 7 30 0x3a82fe2f2e91fd54c92061a9a4325b2f956b4ca8fa2c25ac72e751bb2d4ee338ac4ef20b2ecadebe2251a9766b23a47d98e56ddb1afb75ce73c68f9947a4a2ca6b9fd16e5fb829755fc168548c325eba70e2dc30e7dd877974bec8a651a2d9f9d232f5ec8bbb25b4d2ec3c3aa5d7328ccc97d83d0a3f7486864352f)
(br 115
(pk 8 22 0xd716c726bf54bee7bdfcd7c50bfc4b894ec5578fc05e2d19e6c97f0d55a02de95eb2031f3bf9616efe84f13cd8ab8adb15fb9ee94ad519afbcf772315fd8bd4c5c3ac8a7cb14ff3e42b9ba45fea96be6b172d64d686ec4a21629ca9ac8c90a1a865b01749356487e6212b1892894bc2553f26bf38f7d75d90a8b4772822b2ce7d5da53841f45a9abcacbbc5eccb5de2e590a6c19bf2958aeabb1ac6bf29b128d72cbb5fdf6e7422135f9cfe3c5371f0d57ae3f935ce1a5da12bdf3cc3f5b1bff70d4d43fce8bc2fe59cb8528c347c25cebe239d5093626cca4aecc66e7516c790375afe5f0f)
(pk 8 29 0x2ed1f079c82c323f179ad5a1ba980e94da5d72bf7734ab32f4439d66d1bbcdce312ee5f9cd694c0f5d09d087e96ab5de272c784e5ea2c484abb97d6fc0ebc5f8dc6976f10c80f8c5e6758cce46ebb9a5871da6c4d975def10d23f77df026ef0af23983bb7e56738163fad4ad29c8563511d6d2d37cc44a91c2976da3587acaee7b8ddd57f5dd0894bd5fae5796d0b0c2debd49aeaf73848352f4cb5dd65e2bb15865d24d17abccbe4628604217a72a55a31af336bb80bc8fc2196ebc9b29bc809d97a19c5282ce5136944e8510ebd1))))
(br 96
(br 171
(pk 8 27 0x1dddd7de2135aafec51dc2915b0e2ff9011cb58bc9a17cf5965dfa82dcb3dc6e0272fb555da2cfbbba10be7a14b967e0f64ced4ef5797dac8dd160a6eebbef24c0e22ddf7cf2422ff1d169b0f4bec729a743b4d81ddd3a3a53c4606149dfd4da073ec9c6e0ae1da6cac3ba10f4777eaab2a97e18b29d7e8dc4f8a02866abbb8258b7f0ee5fc27cef90d775fc29cdcf37cf2be3d63)
(pk 9 27 0xf6bf8bfbdf497c4e095fcbfe41b95e79e77c13e278eb89ae9bb8c67b7897908726e273d98c51451dce59ef11ab8dc33f90957aee8b288395596941fee47c6e5fcbe0b0f7912437d711f37cf08fceddb2c5f57e4c4eaf9967a1e81ccb05868bd166361e46196ad733d98cf7a3541dfdd7f11d3bbef34597f6326b552694273da88f45e4d3a596ad0223ef79d28f6afa2512aa5f1499e4a1be2793d9e73d776bd93f008c41ec3bb40ff28f8e59633430ffc4cd011493a6ac63fdd8a7ab9e83dec7b928a4d1b4ccb48c8e02f149b68cbb27bfd8eb1240f82f98c6238662918a5793dfecbe22c99083c01d7bbef81fca3ea8e753da747f658266a5f71ceb0c3d025f2764c5f33337c977fb3dc3cef39f1aa5491e2dacf133c85dafb3d17a74d717bcdfa2ade5703cf47c4a0552fbaa3c6abcd1f399fc551267368dc1e3287af2aa7736ef87aa61282ac4958f5ecf13c47afd9379838763f17aae1cdf0137c77ae2935de21da469d563ddaef63b0e317d90b962f3d67f53a57e3dc5aee9b))
(br 183
(pk 7 24 0x47123fa3e6d61c1e6b7696a6312d6cd36ab5446e6b810781cef1916f3c51b5c9a2f013d067c826b56b96ad64daa11f3c16cb35cfecc9ee658bd9e3b28c0e8bf30f41e376bef9ee7572658d23ccf1c8fe1ea8c4df2c7178268a1406aaa5871883dbe370be2c0f5324dec38cdab0111e2d59ab552d6016d4da5)
(br 91
(pk 9 31 0x5b947cf62f2fc3f0b1ad8d6ad73ade61ac48a46b1bee2ae5b69116d7a635812e29b0ebf7078f4fe04fb8f65b8f82d8f559bcda9a53a96b5eb86a882c5f54016b45ef8dfb8c98ec12239640f547f51794ebbdbe6fad89c47372a8a416f76594c798fecb1fb560b6fb5b1f3c6b038bc933f4b50a02a945d68b6130c3196cbc1ecfbf8f7433dbbd6ad330eb6ad1456f5dbe55cf375decb26cfcbfcb435fddbabb8298693013f77df5f63b4789b31b746edf0c77f86cf3bf1cbf85aec055a77b2c66b23b69f2c20a159e9ec0559dc437b7d6d8f71f638258d5a39f57ada1b3d2d04e69abfb1c8781fae09316b4281d446fd40731a143577436eb5db41367abfaa73c624d59336a27215dd809b5db4301d8eb132ddbfd791b8d71629858d6ab772199cbb9fcd21eef87f058789be59eecf17ad5dab15d935ab72f74dd6319)
(pk 8 34 0x19735792c2f3aa317512422f2fd1f0781f8e32c193d72dbebbb3dae8f9942704d8d448e7d6d1d5a77e691c6a3f31ab59e7b0132c5266c2b6904bdd5a9686ebaa4dd3dc7c02438ee09bb8473d67bca5aca3dc32bb12021a8c4ca3397ebbb76bc93013d97e11cf5e44aa4439951f5dd7c6906811dc631f923754718895dc276547d53ab23e7ebd97e2dac16c53ee5f8649d661969b3298d0c7bd597dbada0cb7614723d17b3cca0ea62d8085ea38871586becd3ab56db7c3d312dbdd0d5ea652631eacd5247e2c02dad6018510bb5d2b23f7d85cb60e0f450cf123fbbdae7b56a159b541ec761c639eb5d1f36bf54d7717a2cbfa218d8eaa932fdbe8b04e6bc9144ed70c8097c341ed6166eb3cdd7f)))))))
(br 106
(br 125
(br 173
(pk 7 21 0x5eada15e6772abecf43f02eda229d791c5bbf89c27014b84ba93d5e621df9cef4d90e0c1ca9809cc8ee95b66d77ba97c6bbe0f46a5601159cbccbe4f7541abd650c62e7370fe5f5513b96a2c579a5dbe4d82c8e1e5fd45d45e3f9cf86a0c568777)
(br 143
(pk 6 22 0x332eb325e7219d7d5e4f3e94e3b5e7c05de7201b32f32ecb6be9723d9cdae92fe336b0fbbe35b7c4824bfce05d1)
(br 134
(br 161
(pk 5 18 0x8e564b1daa5db00c13feb6d3a69324a61ff66a2cc974daf3)
(pk 9 38 0x192b3a891e68fedd99b5992ec352b49535289edd8cee406690fbaae6155e34f95887ae62b0aceac6b141a28e6b89a435579dcbb73ffbb33aa784a1deadabd8ffee7d8e58e187dfbd53edac7f18e1bfc2fe67508d990bd907b25f7590f7ee13be4b00c9bd7d08c2ed63f8ecfba27323c6318c491e2556808467b61f48c8e73e7aa31e67a5872a8d67772cbc32dac79398066ab3312bd8bc7f0b91c9feecc8e7cca723c56ff62b97de73bc8e683ff370571eabce6ef34bcaf837fb4b93c962723d65067aad41f17bca1992b6557bdfccc839857576afb5587dd9a4647779b4666493fdd870cdf6d6bf85d2d9d157ddf6e585de257c185816ba738aaacc43bc57f5b656601aaa1f769cfdd8fe4ff772d5a867395247996ef4eafe271fc16fe5f718e1b96947bb1bec95e6ff19ec965a6b392bb37785c235f4cb2fafeed4eb58d34e996970e7b88f2f87dbfa0ce7ffd2e12f296a19b93aaaf32f0dc971a55a95e54d0d556cfc179c806c512bc9b923eff73af985d063dcfefe7b93d0d2e8525b322b299a6a8e736fb86a525da835fd2d279933a754eae83d4a7ba238883a27ba99ade285fb3ddfef2e917bc56579f3d92c4e867fd6ad8d))
(br 161
(pk 6 18 0xd65ddd993fe3d25192fbf21c65c408b0b69c23b198b8914eb4836920f32665ce533f079f2dab4dacca39f417bd9ce7b44ff789b5742f196d6a203)
(br 210
(pk 0 0 0x0)
(br 176
(pk 9 31 0x69fb73849abee96a1462027b25d55bfc4f428792e34ff2507d792e3d7fa0de25e4bc3247870d4a961dac24fbdb6ef788cb578de9773fd8bc4f6b60f954beb2f1919cffca38af58718a83e17a3eadb4b55ac63d57b0e2fa21e7d54d694b2e735813efb300a15e5e21c0fdce7ce62f73aec945e98f21f124b9ae760a015d84963078f55b586aff3dd324192ee92c67b7f86bbce602c3a3c219541e70fdfbabe0a7909517086f7318af45ec390f9290538bb32ea7438da33ecdca2049b6c43aed62a963189eebaa32eff435b15aa2533581ed14c31a6aa7d2473b1f92061a914b16b2c619eee15f2c45ee7f102fee9def0be2b4f346f22735bb47762a3e4a97578c552ad738bab6b6c438dfa41ddc23e83cd6173efffdd5bbe0fa4f72d062f1fc92e60dfdde50a2b253e505ac1f3247f78bbc6221c685d2fbc0cfa4dee1699adce710dc42fdfb869bee624530d4be2bab7f)
(pk 8 21 0x1afed7f2f8d7d2097caad349b587c12e6649de5ec3a74778f76447bfbb44ff14a73e25399a4d99649df664b7de55e3509c067221f56806a7ee7f95edff7371b38d79f7f92541f0b8d67b1be1dda29aa46347359eab01aa3e92f7f32462b655129ff64b7ee6489f2ee71b809df7f86091b9c4852fe7b36d5239ff652ef105ae9f60224a0a73157dd2eb6f31ca8cabe2552f16c06279490bce8e215f258705d1)))))))
(br 115
(br 161
(pk 6 17 0x3ea0c7e1779946bcd300b5b0e4dea4bb2465891ad06767a77611e0c9aab993ccbcfb1a698cac954323f19ac8a71f5d10b061aaa85cb)
(pk 9 26 0x47e0a16ce68ef655cf70cf93c85729bbefe47dbecb0e6f7cb0b7675521b5a8b9d7c5b154fefb432fbdaab17d7f792dd32793c96fdcb56faea3e64b972e5fce635ada18bc6a2a924d6fb288168c55dee2ff385c050dd229dca3ee5d9289ee7d752f974cbaf5b76729c9e020aed6691fd4c562f05779862791c56536cd6d0a0bacaa25f18c8e76b632c0a5a32f3a15ec6ae27dc44578bfd28f14a242c925ffeeede58535f1a8b6d29e79cd98ac04277c68cc7542fb80375a2195b61a98dcac5fe5fbb1c8ac65278ee8fa9aa4056dbed2eb679e916c68bbf70cd9147ca295f06578d7e52b96239795f0c6b7507eca5798aa6b6b2122f9dfdc451ddbe6534fd9d4be5e2dc30bf9631c1bd8a439f70cafe1e5a9745f779613ecb6ef61c353f72fdc5f77937323d998353ed95de74ad93abe2d9984dfc5b5562d9df7faa778d7997679ad5da2fdffbcbbd45b7797e18653d8bf455a2b5b79b7cfe2bd7c245fea194bbedced63280aa9d6472e865cef306fd8c5a32a824d519fb9ced6fb72ec85f450af7c5b86e783065647f2fb320cd7aa87a1))
(br 105
(pk 7 25 0xaa03aed791ed31750ac87ebee7096842f7f15e0765458ee4a5517f710aee73e66b01cf70bacbccc9bf8ee1833a6cb6d7ffc4d8fdee426e1d6bb0abf9cdcb7dacfb9bd05936969c8c7871923b6d45d496427bbade67251c9476f619509c9ff77df1f6e745510e363)
(pk 9 26 0xf94fc76cc9d6075dc3dbfd4cad5993f318bb9960198d44fc29bb384f723f0cfc5eb64ef918d77ea1fa15f1ee845c7bd91a3dde5b1ed84cda9c8aface41603a110f24e4f99e6eff67bb9231fda539c85365122ced25a24dbd9da0bf205999541c148d3caec664da3e7674dfc75853fe2be3e4a192dddc514db68a75fc4e428fd8ddad843216cfc522b0381ab7fe7faae5feee09b5e7f76332a8ffec8fa50522f0d066ce9b2c86792d20ac1cfb5fcbe258a56d161aea1fd905936841598d6cbb1a58d5e429d7e7c7e1c7e4f236c634a21b6d2d4342a3e4f975d1e5cec6ff5dcd7be371f7e4635d9de248d3b354511486a47f6f7ee55029fbf7196ab946e4b5855b2f6e5be2eda41c732f18c95be077fa152d330946f57240d992eacea9512380a151f3362f25279cdd40e351cb68e7b25d11fc978865beb89641d365d8b3e5ece432854180afe2732b7c35423bdec3f4af132ba8693626c355d13d78793591d0a027e3ddc95fda30fffdecbfb2df03b0e389b567178cc855e72be5927abde6b38bcda6b796f97eee5c4d26d239b89))))
(br 186
(br 90
(br 141
(pk 8 28 0x348bd36b2f249114e2119b42e591aef6bbcdf66bc9ab4d77ba147c3f863bd86b3b324d26cca7b34e2b45bdc35e2ef368ef1c3f7b9370509aba8ed71878e6d238ac34a63dd9268bd5e042fdcc5bcc91c7108dde6d17908691e3b415657c130a6395e7e850bbed2602421e069247612619398eb25f7785cb2765d7985ef73f15e569b072bc4eb24d974041ed729cb8be25d7569b5e64d09bf51603)
(br 151
(pk 8 30 0x21d7bdc1a752714e1915b0bbc5302b65da521853ee451fd5a8fb1cf405e3fa027dc4efd013d971e2270e57a6824bc166d2bd7696e79066be7a6cf78535dfa63437bf38af3d0599b7e95a9e560fd1ef70a45bfd31e99d46435ebc66272aeef61d0cf472ef179f8ac2bf731f98059e0b79b323f131343fcf17bdc1a4d8bc57fa27136b60b070edce97bb90cbbada140e022f73a747179af87e5f8b)
(pk 9 35 0x31f3c13aee74a5a90532f9ec89c5dd9632fc3225479f87eba43699ed7ce721bdd48c68a851679c086c2949a2f61cfcba6366a165a04e7acc9a2c3f1ed2838f10c88ecb31a52f9559ec4a767a39790cb348a172eb1d4c6663ce9f75e791a88e3d0f48a32479345ecca190c8ef6070b878a31c81c64af864d4595e0735cf4672998d9bce57cea78e7a8bf052eaef194203bec867e4b299752ed70179bb99e10fd89f8e3f23de59e3235dd52daa5d6cbbb1c8f6b8bee485eecc85dd4ba161f897dcb69336abca6429d752ebec69640eaf3a8cbe6b2f10d0338332b0fcf8e7a8b08f5eb63da0d7e79a9aee35d96639e9348ff21e967ea3209016d0e5e76423f89f82555974163cb9190671c97149dfd472c774ab51f23bcc0e3f4788ef6091ec18567b5b25d760413525314eef9e429b)))
(br 74
(br 160
(pk 7 19 0x19dd2cde7ee6ee947663f71c5bef24d3da5acc8bc3cb994c8f1d9d5d3ab63bacbc47f75e498e16d7368695e146832fea4d76d768f95fc9392792f696b9ba0e22e994ba14d1a4daeda76c15be9b)
(pk 9 31 0x5787e67e68083284f4ef7cc79e793d5e53d73cd7c1bc933ccfd742a2cbe0f726c885b4f3724daaf4d33242cd2f0e7bd08c2931a75263deb83f9cb5750fe3583e1c6ee1d79d77ef60a752fd0979f148976fa74d19b5d4f693cdc735d9a9666c58063e3e8356dac7e92fe456158d593d9e92c7b0d070ae3e31c581e84af3925f00d528b3927b3cd6459f9242eef47c7642b67916cfc3484d7ba2fb7c94d6cf29b9eee1c856b64f3d038575e2dddc84f68525fca2dce290e5a47d079b42db5efaee7305207e3f38d656f273bd803e4a14875fdc437f00657ee80619726ebab91e5a85a255de65a6df13d7cef693f3332d3dff4f7ea0fd26e54cdd2f3dec8c6d67bbc4325397dbe632df93683bd927b340335b7d5eebce6eac96cef14bd85b6bd70061606ae6b3c91c9ded6b51fac967922573116d6d71f98f746597e4c3ff882c68be3f67acdfc0703fdc32bf967c8e67a75dd664dd17efe7e47a10fef31f83ff89961a77b6484558722adf28dab81ddea9c35d32532132c5259358697e55770337d9e191d94e4794cef65b5e4c01acc18b3b9269dea9fa87ed35b35c3dd3e606679094c8fcc964ead7c94d89))
(br 58
(pk 9 37 0x3dde47f9271f07392f32eb3ae9fec696a144db89ed523dc947f5f163df3b7c0472d65dc0e8473897eebf34ae26b16c0a5a8522d297797159ee977d9a7c89ebe12adb939c9cbba109d9a132eee84dff90ef926af6699b7f415fe1a7c74f6e9ef160e3973b758c3c0716c062916cba4db74f6b202f22b25cf1c82b17b9e5d367b83c1ddb67afe5f1d464be4daca11713290321778ed363f0985253df00626f7c692ecf17c52bf92f266793a5a4f17abff46f8d1753633ff00ea6c735ee85d4d8edec0a6bc7eb55fcf64d21178870d15928953613ffaa59eb637a052977fc82604f4ff2e91f076fb6856f7128eb1685d7f0d26d5ad63fa0f35e23f0ffce932142ef89b2f07b755e0a69d01fbadb3c9326d8ebb67f99713d26cf7964825975dab50a93df6d4b497e499e04f7ff0079c85c9414230a4b6af17aeeef42afe159fb35ee26bcf8fa7bbc89c1ee49edfeba25fdc4f5ba9d7)
(br 118
(pk 7 18 0x279de76499debe0d5d1e8d20f4b5ce7e20a0faf121f83c957f7b0e64f1ea4ff1d8657763a4cda3d07ee8725a70664d99a9422c8979974a98b428ac49f38796508cd994d90c53c91faee4d9ec3bff048790b7dce6d0cefe7240369d165e89e291589e99)
(br 66
(pk 9 34 0xbaec237786b5df6df1ae86695da7916762599324865d34ab516bb5792865becc9f871813ae5f59bfb1ffc84e59a458cead3d56cd229a4e73fbbd781aec7d82b329e75bf8eca665bf4c6654b48b06936bd5fcc69607a56fbd8badf31b1cd3a190aee4b2542b9db409ff931055fe2cd6b24d0262ce63f7e8eeccaeefb6382fdd2624c4c3216b9967fafef68f89b31bfd26454b43ca7ba2fe1e21a7a4dba49a132aec9b1aec892cb4a83ebcf92d5a27ae8faef466ccbdc31e1a7b26c236f9e9c9438cd3bf5babb5fc9676b62ee79ce3b625df12c31dc4bfa7233f385c85770d7dd266fb298f5e6bcb4c90b7ee751739251dd764d90aeebf9eab639955e854f1f45b4b31b75992991f8b14873936ca93193feccab412c64539dec29781a7bf51f1fbfe019edba2659e0a595ceaf865da5136dd56a4d72c2b7de60f63a5a7a1adae5faee457e9756cbe19349ae2f8480d0a63df5786b21f7093758d9926c6745a157157b7c3c53968b7c92efce177ae5f5dd8e0335ff4b6dfcf0d7fa26d4ccfd76399b429fa6b1a34a78ee4559136fd27c9836ebcc6dd1364add0f0480626d932d03c1a03007bb0c5d8904a6d6cfde73d97)
(br 82
(pk 8 24 0x3d827759edf74aec952e727b97c0619fd329c93de22b4b97e4b25429a76389f16029b35c460def0ec5c842f3ef7006778fae1211bbc849be712eb242c3b3d36dd47dd494d7171f426f72ff99ae779346872d712e14eda803badf67bfd3a4aa0fa4d644db2443f7a09693ac7c7d34e0d5f35f1cc7f76b35c05260bc18649b6eddc7515936cf9733e192d0add39d7dc927995167bcd)
(pk 9 28 0x6359e99536dd6b98cfff7216683c00c5c976ec366becbb262486d21e90d8dee654525e15be31d68273d69c4f31a5bc9ec86279e93635a5bcb7c4dbd90b74fb9307e9eeaccbec5276d96f35681678974db759909aec19df6797e4786827dcba755f049fa4dcbaee5f935bb266eb190dede45f7bffa98cb374347af36389c84c60cc30a44da999edd4301cb9edff2d13cd26e86618ba53cf0789ac3e04f609ff3b0295f5d82c8a63ff8fc9b079fe4d89da44f19211f4bb98ccaff4b006ff1f2b58ccba6ba5c036fa3e6519975e4968a27a6e4c5d3c33b37eb4ff095e7c9abb6e9ec9b6f92ccd6b2156bc90e17cbc847cad6ad020965b3d6c2102971d86936bb0c8857e757b13fdcff0d018cbe4a6dfe48a63981f51fc6b1a9d595dcba9ecf0a6fe3586a0cee82ffe6e817999b8e7fc7c9b6642db5b923e291da5c72032ee3f26d992f32c048a53dffee09531ff0d7463ad8b)))))))
(br 98
(br 125
(br 176
(pk 8 31 0xfa5fc29df2ff995fd0514fab071d49bd70b4c2f8337ece13edff1daa78a968ed29ff96d3c0920e1dfd0fa88a72657b2c53e4909360bffbf6eff38ffbfe79bf2e09af8c38e06294996c62a2cf72487c24be97018be65a0de201b3231512db7c0bcc33ea49712e590803c53fc4e9e7fc31583de4fbdf2991337f9fdc7f4b401eadc231e7398a4c04ff3dc977e0de60a414d328283d2e696faa5d2b2f209fb90af80526537ba5f927b96d8d5c52efb69b145baf188ac4f69a3d0629979f79ee90af92426ff3dfc13c142907d1248248a4e9212792dfdc932c5fcf3fcffdf252db75990bfb9f764bcf939ce0305f8653bf89c0379b24310261e4ced0149d1049f70e35fdc979bc0c052d498c65c6f)
(pk 8 28 0x7ba7a75de3882c81808d1dc2e3debc137f32d065fc2d79ffb4b51f369def1418ee6d4b42e1be63c407ce7dcbba44e099fbee1b7dce7fe17348046ef9d403007ee17ffd6456179d3fdcf89dcb0e3067ff9a8903860df20f1fee589cda8665a7ee9fe3fefe65bc42ef739a3e274b497bc03cf0296fb4cda828486f515dfdc165f4980b9c268307bcb3cf7138bd0d47cdc9e2f2418079e2f61ccf79659b53626d0827ff8d49a894d1f5939f5c5b1e3bbcc845600c0bcb9c81aec1e87c9))
(pk 9 26 0xff23bddde244a07cb4291f83896b938afee7f37693c5fc9b0f67a58c511fcf3e89e57767bbc7179838ccc04cb217249b5301f966f456e4bbfddd4da42af4e80b34e49b3ff741638b9c69fe39ec8394c45e4a3e724d808acbfafc95def21a6d8b1f63f073ecfc924d3259a68c819e9c2631e4b9efd13838ffc2e389efe6470126c0633c7e7243ee7b9ce4dff84602177e9a4e4843c95e77c0d00dcb54b7c5edd0640386ef05835dfc912e03cf33d36426794dfe02bf9994ca89c4bfd912b66f9c93c960b5787fba4d39d0a3e47725e5de53252db3cf3149e6426d4d806378a65fe18031f81fce0e138597f3888a05e6246bf9cbceee1490e789749ac846020f2170aff773310c7f772def817e40f24e180a0a7b998e2f347dbefd00f921c4681a4313fdca6cf2d853773f799b4bff787ffa5fccc5eafff5f))
(br 90
(br 210
(pk 7 32 0x2638b6e77662b31b347bee03593d80e39fddf6bba2c0e16cc8a4c7f3006f1593d7784b2ac5ebe8fec382c2919c97ce597b26bc8e4038e7b7977bae798fda8b29b329b13684cb106f74be3b324d992fbe48439c9cc230a49b3920198fec6f3cdcea93cc03970a65a31f92ef32d0570b322491629594184638809373a12826efeeb2f326c762e1ef929d3efdd990a5775d)
(br 202
(pk 8 33 0x1cce59aa97da74caf1c74147f31b3de423879cf39ec4a93d70c7ae190b1088bce41a517b3dd4caf1059e9d39409ae670feee739e27e4d17ad42642a923c17de3d98d2c03990f5ce3402fb2d97e07435dc16a61089d3e2c1ef3ba92d6acf4582c29658e703d2a2c4aa67e61ce26490852758321df3fdba89094fc5c0cb97d98de4f68fb3c8435740798f3a96a15e4f4f6020d5a6f154864bf29d773f19c7f1c8932c195306bed74bea58bb161f8ba6c5b1e4765362adebb3247092fb5d1deadfbab5ce7d8fc3212532585c0885ee0e6b8de48830276c9c4bce2f269af9e3bd030a149ee0e0f40bdeec5600f3b3cafcc8bca732c9a9b5dd1603)
(pk 8 24 0x3ec321e96c95168642173cc64fc191482c729b3dc19e723a5b9e0fc322b23fec168b26ba852e480caf67b5eee1eb9cb60231f482c8f19de463b23b0b91de68b26f8884cf3f00d7c5f0f49b01838490a70e6b9ae3fd73d6c255f9dcb77abc2aee4065f4497d9ae72249da9cda31c65054b403cf20df65e4331c079906426cf409b3b96bf38bc3782d994b53bd43ae7b90feced7f31c8fc131ad36791e1e8c82d960f70de7afc90e919e1099b4f6cf0a5991786b92f35dc035f31c357726cf31ff3b93873cc320182d8e4786b929a1d8b9c4f272092713ccbbc5527e61d0aee1a0ca6c76f75d)))
(br 66
(br 226
(pk 6 22 0x136edbf87ab62c0efb01f1de676a9917be9698f260188bed5fd2c66aef244b21a5d732d64df5f03ff7477d98d0579b1cd197d64bd49853ce33f5e5cf73fefefb85)
(br 234
(pk 7 22 0x49ce6a463f7d923f703bbd01e4c624b1f4d7391cb2ca777a62fb8aba0d263b268fe35d4fb4d8cbc93ec1c49ae4b35c6bbd04a6d5ab65fc85be63258718961f0c727b87ba9361fce8eddec58f57fb7b999ee7bb924dba8966a0b9906258f72485ae691eb3c96ad2d9d6cc82f3f26c9642e4a3bed740c9fe3f68f714cb89bf3)
(br 118
(pk 6 19 0xdf1f93ca67f9e9ee3487c926cdf018cc7d9ee3f683f7bf686a2ff9423fb8fd7f698066d1716c3f124f18f0a476fbccac97cba43ef3)
(br 160
(pk 6 26 0x27e291706beae0665a467e1c65ea4c07c76758525dd1d9e725dc64c545a13b792c76641bf60b0fd3697)
(br 242
(pk 7 33 0x9477240347d9bee637f94926f4e92c7afb212d8244e9ffbdfcaf3b11f3c0bebbac5b0bfd64599f6ab413fdd99ed0e386299b4ed8b22c3ceb437d6ad21853b49e8b48ceb04a3f38d6292b65d65e66faf825b6a2cf7df6e8f41efb33c7)
(br 250
(pk 6 23 0x39d7f358fc84621ad6b6f7739ba63192582cc5cf13dec9b3edefbe1f8693785c38c84f4efb3af32e4983e4fffed126f9ec7a6d853b618521770cfb90f6c5bcd2eb25f)
(br 200
(pk 5 25 0x4596daecd6ac964f61ddfeecf4e85c850dfe75a5de604a6db58e23f24be5e852fb)
(pk 9 29 0x22c91a2d8efb0a7ddba93279f6bf127f6f70a58e177992f7a76d07c25878cd6c5b198642e3d798fc7d9d92c38cbdf7292a0f852af863dd9052be6bcb9169723b1d7f7dc2916c90fb699d6ffae5242e0fd1df7ee6bbdf7c23faba0afb21269d6eaef26cd6e43f6acb6d3751d8464dc58cfb443803e7e9705b47724a67e01bbc9bf57628649bd87499d63b7dc8cbb5f59247e6245fc7e525f6242948c93ef433c7592fbcced1ffb87ebfa0aef48565e64f63853166b84cba4e3047f737cc61a699e8064d9eab6b9f967fb3ecc44fd59eebfb24471719e8e175b04c9825d64999f6807cebef4edc7594bbccbf70309392598d0c5db6ee915fa853d846bf852fb079993c8e3d3dc34e5ab3f3e6621c2963bcc7fce0f4eb5fd27ce5ff5d0d2e7aacd6f3592f852fb10ea49e66b0d08fbd25c73da118fd7f0a5f741f001fb936dd7fb56c7ed10e8614de7c7bc31984ad8d391d9219c5ff285fcf41e7b6789b4703d8cb609524f7ef4526463ec4a0a1777a9357b3d5a9412e413be49c319f6884dd0f3977a5b26c2e336ad662de6c70a4fa768f64f4585df6936b05c648286b93b406e48ed9d0ba2d36149beed31bbd2593f1d64bef3cd))))))))
(br 182
(pk 0 0 0x0)
(br 160
(pk 7 28 0x7b3c56c956509152d1dbf94cb2f4497898f745b1bdd4b582886ee4b0bd3641bc73212fb90b14becca5a4b1db90d01f178e7257f664358e3d4b49b2f4630a8e0b1984dfe1c4349b5fc7e420e97)
(br 82
(pk 8 32 0x1e66671ff59188921bdc97997a4704c033245ee4815dcf3efd70bb597ea1f3ebb92139d36cc8d5af78463999bebe5df3f3447f3dff265ddceff6652c35c9b31a4d6404cf9e5cff3dcb49ddd18fef0a429edfef70700756935dc5ae53569e39d8bae65798c4378171f74bbe5e8c4357fb560bd72180bcdec233dfbf1c83bb9093a3478f3a6c20e74bb8090f8c5fe67ae6fa6d79f1f49266f08e726d0611e3bcdc3652666a792c8fc59efbad613670b59960b77887dd2d3ff74c66621cc8e44c919ac6a4c9e241491e830cac90868d1f9ae517)
(pk 8 43 0x16d8cfc2e078666a735663cfbc0c36d2666d069d72d99025c8ed3a1903b9696bdd62c35dde3e5de83e0b989f5aef7f0feab8bdd188a40b74c040f696f917e55ae767807b5eebd8e13fef37c9514c535b9ce73587937b32846b32dd59f2d2ee658eea67bba82c6825e251865994d8bbf396c8a8f92936ef08d991885f342d937c47696e38067b93a27adbc453dd49a83e313f1ba7eea426518a9eb6e48a4a3909df2fe0e6e80cd31ff7803094d9beea93778c46ebd5fddac84cb1a0b663c2124fc0f8e272dfe1424a995fc08830bd9e628290bc4fc13ee0285cc8b62e7a7507b7c96857385d1f3daffc91de158d6b32c1beebb06a501ae7a65c28290b5b933c0612536385ade2be99635ce8066226ddfc933732931c978ace2be1c71ac08d6e48b97f85d7))))))))))
(br 174
(br 102
(br 140
(br 170
(pk 9 30 0xcf94ba99f2532386aeecd058c4f224f3fa55c05d412ca8f87fbe2725e70fcf6375f40544c6ea8faa48a27af1ed7e2b2bf74dd5d0656c61c66ced7d2aeb62f3292a8809ba160f7392f712b50a5f9cf2e6483d4462cdf2790ea8b19ba4e8f8e7637b334c605b37be4e8febbaca3e276fb7576088f2f89d44ba172db74e7198651146ec6afdff504770ef5e5af39774a127bad0b835058a5b32c572bc9c739ee7f6a8fc32b576310e877e747cb38ceb7d0ada93b0ba997684d0c9af94769f96b3a61f241f47c2e5e7b9ab0ac95ef3a3a1fc280848c57d26f90489c95625b6e9ed71578dc050a53b15445e315b68fa1a99be5982ef47c1d2b43b775c45e2dd784af84ea703bdecb17c7ebebdc9a53f90cdee3b410939c4d3576934e6167b12ee8c0c2b66a429ffdcb612276eee71f8ea992741de726f90983a2e2a7dce6ef5f7b4f761e1f6c25af430bc6bc9eccb0ff0edd5dff1a6dd196fb9dda66cbe860f3da1)
(pk 9 34 0xaf3e92ce6ea8fabc233e54190f85d4e34a44942ddd5277c13ffdcff9d76c1ac6cd27c84ff4a1086d8dea9325770f3bcbd210237c24b7fe6316f74844e8f83cbba516dee89dbe8f8083fa46fa8f4c12093f3406e1f6ed4b4dd242272d90f8ec1ecd31fb9ba6baf2a4b7598e287da0d7ba298ae736993ebb8a6850a8f842d61fdab6d9a029485f485fa5d9588775ded7dacd335bad3532f56c2e2119470bb84ffabdd2cd4fe705e97c90544c6861d39864822eaf2db9ddef2ecc71330a682b64f1f5ab47c6b2709f2faeda64232bf5dc653fcfa475793f0c34c650a59ae2b228dac1619c7d0579aee94830a0ae4bce32cdfb0f90ba9fe4e4b30e3a3f47c6883292f93a34943a3374aec9f47c849211cad87d79f058ec4ee75dd5e0402d9b1d0cdfd6ed94ca74185d07fc7e8f9c3e7be47c4fc3cd2ee3f0f1286285e7259de6624aedfe0e8d0b8cd974e85768c757041d35afc4bdf12c35166f9373b37f834473ac3e725a88ee2b6e9928223a128cd241a58f04ff88f5fda5117797b))
(br 105
(br 170
(pk 8 23 0x375cb268eef9485cc2304279745a1115c94dd027f80f38c9017f97e164f9ffe47fddc9fdf13eb67bb19ffc91545e2213c96ebc98c539fc9dff058165b7fee4f394446bce7824b90b5516f51cdfe1564fa185dd3eef639dcdd99e6740304ca41bb72552c3e4f8e887c9410ab793ff74f741bb8f6bbaf91f03bca7cb03df3749d7b63274df4f8e89f5b0ee7bffabdfa8f89c442755dd08bfe183a957721838ddbe5b733f)
(pk 8 25 0x57a7d51fcca4d118235f0fe94ddc3e376f9eced0b0ebdde5ce0461222f61d0c81dd7926b218bf3a7571156cf65122d5a6a126e8757dd4ef4bcfb837aee9f0c6ff9d3a50775a6224f8460b7b421e96ed53fcc65de1bcae9be1d0de186fcec1f418497a27d528912097eee115d2a85ea7d10cb56f7177b46f5e7bcbb9863156dd3b7a421864fafbc47bff12835098ea5fc9e4474c13fe53caed89f93a3da8a0a5eaaa445ceb6dee661ef8ae6f414fd3af30899bfc7b9fbfd0fbf94f957735baaab922e1ba39aef5eaa1d27d6215626092209f6675595eb6557570b9f9add466cd388dd21fed04dda7e2eaefa6f251e90b87e6e09859e4273a54af463e70dc741d73999ae520af333711750b8167194b74f64a6189fe48f61193c7b38b590eaa1453fbd9))
(br 100
(pk 8 24 0x86fd4a59e4a7922a2214b9d777f85635e4abc4a9864f7e82dce74ddc15c9cd619ff9777ec7c8f886ee441705f912d5ba61f9d2573c0cbfc76fd2abb9ee0e1a5b39a3e6b1f8464fef4a2def8474ac67fba587c341615d9e863f279acff5d0ffddcef615a7e9485d486ad0aa1190cdda53837faac9642ebee698a7f7709eec52f3b469dbcb1bdbb8e21702c7e5421f7196533ee7ef3bb175efd4731fd5222515cf1a6442a4b76ea518467b67857fd5a4fef1fd57dad7ba5521b3dd52966b0fae0654be7b29955ff0fcba9e15e70fdcfee3313177f71ffbaea427fabefa6356953751cffe49c925530e6ea54ea8e31e13e72f9feb61c5af5608d4b847bbe9292b1e54293a8de708a783411a685354197f8b9dee16b7bd9)
(br 90
(pk 9 27 0x1d27ebb08d6d2ead015c4a604694ada78230719a09921fb18f629678f7fe25129ff93b6eb7702cadff793d91c6882e754e4eac7b5ca7789d1db947bba7bb432b439405bffad4974fd99fe047e3feef3c39f51a99fe42b1f834caf294ff976f39e56c13fe3e125a70740aa4c6940a7ffad057af34d1f66994a68b56da689c31fbc113e56268393aaf66f920ddc7b75437686442db1c6f643cd1f82c566323bf4bbff0112e7ad9508e431ab6112a43070179410af3cf29415ef410d436ac95e7fccf5d8b9049f772bd044fdd897824fd52780e3407bb8e8e5f67ef64af0acb6e083896e2272ee7ecd34f3c2a4fc333d0fc9fe9e6e4e89f24fdeefd15a7874e4f6657b181d9eff41324a91fbfcdc4fcd4cf25a1f908f506e47111bc044faaf234f9443ab3a822c63b563d7d34ed343211badb76e749daa027fa08e9573c4f81e7ebc889273e16bdc269d7539bf48e5781678a79a975b392f28663339504376ecdfe2df795059d5ffab0af242a350a810b655cc9766f9192233fc0ef26e6611148abd47e7100eea0283ff34caaa88908feee0d67d95f)
(pk 9 35 0xf2c901fa974eb6865467dda7c9dbb9d7bde6e102fdc5b1a149eeaf56eea52472b4dd15bb375eef64eaf92986df1346a7bb193b05108d7780bb3b923aae755434ca5d2db7b39f239034a56dc244cf724dc37274c67b27508deec35e6e1e7068a9c4825d98c88e2bb99e6edd4a44667869744d2b6426f119f2bdcefecdce3898d3c17a16b0b8f65d1f8981ba8bc2d7b86a330ba522ff7ba8ee2b8f71ca852fc564a3ddd8579dfa0273efb560b16f9222d29fbb7cb70431489a71dd6ebc6e0d6b5dc2bca911b846023f2e9ef7739e182bf242af1433e7caf4327d7708cf65e0e2bd6c66ea0264a1576fd3dac9cdabff0f6bf21f472bb33abbb627239957eab7eac0cc96f9ac230d6ac7e73252e8ad77012dcb83b9f9ac4bfeb2733de783febd6caafd562daeaee9495e1615cf6ac03c912f3871757199adf286fe71f33c86ef7380b7d9eff12a987b75206fd19c37fad8b75e4157f24d71f7916ea80e6e7ba11d32915dd19acf2a42f713ed)))))
(br 96
(br 140
(br 111
(pk 9 30 0x18c1a365b61d5f1e9298959f98fa5b6969660d8bb1ba919d394490c6369a846fd7dce854fc1bc381a3f348dd3254978fa068ad48fdcc0d4c0d054e57e846be06c749682846137d8f47e27790110e4d1bdc2f365b7c6718d5c27876a5047d6f92cadee0ce963baedfa454137c6b5c79f18f31bb7da38b0e56be2f7b9aacdfadb099771a5ff7894fd73a433f21b5c570697d4e4d059bf0605a1f8abdfa6f86a5189aebb417e97c5ecb13c963babc4c9bf04345f8a034fbae7a3bf63cf73bc6c9a3790f8e21ef08920d99a0c94cbf30cb4be4dc3757bcc3782277919df663190f27f067dec65ebb9155e4f1b896bf0ff0e129c46426a5c7c4a3797d1dabdf654ea3f2f4689206a6f0a7477e29771a4e0d0584f8abbb5c3bf55797bee2098c37ec15ca8647e9d06f08353c492ee7119d0a3a0ccfe273986c334ce10e29e968eed9c67caad7947ceb25b87ef21f09e378a9f9ee963d3999df52121c43a5e5693d8708d52fade6746ebe3ac6e3efaf7f9d1)
(br 113
(br 101
(pk 4 9 0xb2c6338fefd2895a19acd265)
(br 196
(pk 8 27 0x6c55bd5dfca3b5f4233ad9ad75671ba816df631ea3a0afcf90ccab5212fb7c2fc37f29fc7bad65c7a862f0dac485ab15cb496311e52ea540fe3f1597477e7d1f0e8f6a44711d950c3ad596aefcfbeb61d29c1f18a5492256fbaa0c36a91ea3e6fd5fda0d8ad916dd12c2c1f214a4cc4b9b36add29693e3383571b6f8f49914eb4c6bb25ebc951dfcafcfb0e828cdac150dc35947c161d6fb07ee50630b4defcf8ce3d6fa1ae50dfd817cbbaafaf71b6282c5382ca88f2902fec29c6b5de5d2757058c6546bacc1b68c2612446159660de2fa8c2358bada817f67f1d51cdf98c95be9662afb05f68118592e7f5aa0df673b225ca99a1f)
(pk 9 25 0x77ddbeb7bac4a66f587428970b4a0f18ebc6cefed1288aef3ad7d238e29486b1bdc86880b7bd3a7588bc2467592a77b488bfa517ea5a6cdbe1d0afbb56137694d291611b35f908445ef4a46c5e21dee334e52b1b347c1b70a88fefaca266949cdda4aed8592fbe42ca1154eaf5958a0a9663374bc8877b8a7119e8e92f3fdec3a284d62289c3de8e9761c69aebd1975623d78cbe447c1f12e9b633fd8d70d3fac43d0d6bf78ef47ed115cfabea419cb970fb4fb4bd21c47588bda2ed4b309abce2318ca4961d45054e50ffda12966af58953f17d471b83477db4c427f25f0f8ce852fbab06745358bc5fef4de1271f0c14ef13087578fef22ad7ed3f4b3798ec156c53fb4c9bd3941be154b567e31899c249292966c38ec3fedf732dd41dd6a8bcdd5cf966fb22133b504ca123df5a3e34cfebead53947170bcb35e621c762f5f61dd4661c68c3067359d7b4168a74d92890e358376734a2b1163d766b10fe41b798edc2a21d091fb7d1f06cd6b110f2e966343f517517bca3f0c1ffbbf95a663497559bcb572929ca9486f1c4eb61c5e1fad7b4263b2a21334d)))
(br 115
(pk 7 16 0x1ae2a63548d7c54193407d1c42b353ef3be1fa1279be3bb35aef21f9322a23b1f687e1bc38c6a9330f73ee1cc53f6f9dab835d336da3e653b98be403fe64d3702b093ba1aa508c9db35f7cb09ccdfba51f0d32acad59694ac8fe6fc966f71a196b2ca68d666b51c42306ad252ccabad423318e3defb398af5)
(br 104
(pk 4 10 0x10cb954cad5be658eab351370cf9)
(br 109
(pk 8 24 0x6cafbcb5833c469032ee95ee2b6a4fcbb97dd5ee3f09bed0a3fa08cc94efaef254952682598aeb9383a7f0919ddde5d506f132c670b431ac35735a153a4a3bba6eecd27d0476708fe16ea0f23d9560b3b91c2cc7d20621cbba53bc7e27cd5cac2b31e0fe7f6d9e2bf750773fc11ada4ef7987ae2c24fa990d66ba82c774156635b63fca287ed765a0cdcca208fe5d8fe8e2a8639f3fd7328d6356266f963)
(pk 8 26 0x49c57097c9f357669cd2d188c79ba522c7bec2597cdd2e32cfaefa168232f3463c4a42dee9f37e5f4ce1d954e8d87e0dceca8c85468334c44f8cdcadf94ed5d761fa587db5414b4dc63d5e33bec36cd18de0a9ee36165393505628e231efb330375f192e53119c36cacc3af46c786463d4c9346f01f1d82c87cf941cafb6ad2eacc664382fa25fab9d5f6c42361dc29484ce90591427de51d70d1242a7e1522bc534e19682b3b83e9de8b0e1184c9c0eae166ccca6966cb950d7f2b07d72fb82a4b7a47f2e3793a3f1d0c4650ffdc257d4b5c216b29494c495a8fe4b95aec6c32c6c7e9ca24ad54ca0a32c464d4d249a49984c45190d163d761bd2c19cb9764b85d102c9dae3f21c77afb5e1b183f85ab8dbb6388375982cdcbd18f4e512443864373f1d4bbddac151227ed))))))
(br 105
(br 170
(pk 7 21 0x23ae758d934166fa06e90ebf505440dafaa839bf770c755c9749af622b82bb928486bb8c8f12b7f8dd47c89f3d3a9541c7af2045f827f924cc32690e15eeb6cb6d0a56590b10b658ce5a18926b5e39ff8abff76514bb93e4ff22dabd83b8ebfc4e224a3d039e75c97862f35c9a19432f9ed6ac617dcea93a9708b3be50d3e4303f89599db07bb977df3f)
(br 173
(pk 7 19 0x771fc7f55d75172467138ce1abd7715494f69d74b920b29f5c2b4722191c9867d7afee1dc27ef9594ca7c4f2fc32ef76669ed28266702cbeeb070dc3103b34acbba20219ded5e3a1ec7e4bd75134a08093d76fb0eabc770997114451bafb150576af5dc7715c3dd155e327b2147be93f17dacf4971d2770d9a47f2f9eb5d76270e8bb3b9b8776fd7725f9)
(pk 9 26 0xfc553fbb82b25550ae7eed85faa0d8488a0dab2f9fddc23d4f774d101f97ae02bafd8a7d67f5abd764d25bb877fd1cddab97757ba934334c836eb396a72ef04551bf319ffc7b83aa80e9f3f7fd2e3a7b97ccd1b074dfc91c7b9ae44af47093f19ba9d64f632aaeef139bfdcb23c9a0b4b35f4265764dea4f090acff35d8c0e9d19e891cfc32230fc08632593de431a2bca39da388bdf63ca59fc4763a2510c76a5ff752474ebd517d76249f3f669d6ea337b0375f431dcfde2ff3d17c2fd103b7cdf1fcddccc621faa398ee8e11fca7d0c636faaf49d22b898aa4b415dde4c63f8643ab17d61fc2c0456ff09fb3591ec827c4dcbf2a91b81bf23a02eabb278474509b668bd8b26b758ac5e4b1f4247ef11bba488f7040b070027127d1318dc7a8623fe66ef81669b1b92b2113f35947a4bb31039766e5d8ff7c33724d69f3aafa82f26309813ebfe750b1fc7e365781d71d7feef29)))
(br 91
(br 125
(br 106
(pk 9 24 0x2b4cbef1f285b4c2dd29d94816a487bdf794e998167b8d4b0486fe7c51a06bb06fcc3fbbc35763d434f8be85837a50d8759d3a479962302dcc637b8694dd7922b58c65ab77cf28181b33435aa7dcb23d762902d0696619f50d23ea8d377ba99ac98de61a658344b58d30b339fc83e791794cf6473d0ae13890d43420d4a4bf158352e7b1dd8c7aff25c37bc1492e43a1a25d9f58e6cb778fe32d1e0a42c4fa1f70906f6302ce58d966299c443544fa763f29f81f73505557525bcccc8f41a59bfc7799dda155e9709238feee23bfde069701d4c7aea42ce837c834fc1b7f87f40df67b1fef9292737d1f090ae533d8bc7eb37605becfb1472fd422cbbdacb18c6731f9d6aa6a8f0698cdf0b2990f2c869aaed16bcf24f2429dc8e72eedc918bed4468cfc3daf4f950a66fddcaa1abdfefb3d56f3419add2b24f81)
(pk 9 29 0x1a3a0f941f3f5dc715537cd221c3ae48f4f6971eb3c6e4b3f724851e7d7611aaef9ccf68313f0e83e15274c50d06e97d6b6cf94b944c8ee4ece379972852070f8373cf92dfa7b0179ff8a66332c6ef37feac1b7aac457faef441b6acfa678f3e2421869510e32ea465ff834dc9af24f30dd58acf970f8fae9518fca18c370f9960d9530ff250764f2e4bfcf7f6ea038df099f8ee5f9baa8ff31aeefb3fa269bacabd4d58dd46c959a74a66355593dcfa517ca55fb0df56099c5da05915f6b29f19ea3d37523fbcf141b3d1cf723ba893c9be5321cd2372ad818fc47e58e25db2cffa242058d28ad53e5763c7b84a6db4dac2061a168672425d50bdc15fbc1ad651948dc6fbaa3a5c2485f6a956852377b8d88435ccdfbb02eef9a0fe668dd03df6ac40f3c241b3d7f98c3154d692915bb0dc09ab7b2a9577de59e73015dcb9e2ffe580b4ac1c1dd2c8ae589d9a375da745505097fec6071e8093f443db1903398dca60242f3c901cd7e615a16314b8a80aef7de77733))
(pk 9 29 0x1542c296c2ef3dfabd9e4a2f77794c5eed7510e337b016347f75fb0f634458c1bfabb2a6a8913aef47c8e38bdb857637554f8b14f9f629d32881bc4f9c43765ec4c7b0220ded0dfe3a3bd2c25e64f90335bf55f9e2891bb8364b3f2ee111a85be7f9451f3db966706728838086c2c0b8f80ee5ce81656ed8168494997de21f73ff7c4a4fbd468d2862715aeedf5337c7b57ffa18094d77c90ce08c315ad4d1bcbb6bb1b8c68aee3babd3e724050c742b11473c9fe273c23ef6274cffe35a6514fa9913f9e1d23aa8dc24fc146e5b92478bc16470da7d0a4419c2c7eb57509160747fcbbaf02cac33a39a4657ff25ec65efa1b1851f95dc69070e8fc05be03a7c64a845190d1c46e1b78abc6fa1ef0107fe5909f867290ea8ef6afb20d41ac4323372dd2c6165ac6f9906e5fe9de776f9ecd221d9a3fba7dd522b76c351f2bcdf96d59aa22647f31bb68a06927bf2cf76518aa8847ee5e99de5e17b5a0d3e07719df2aea24778b3d651f2991f6310978e7c4ecf29bc47717bf4caafea10d515c9d779f95a1fcff965422939674cb5b6fd749aac16a3ee5aa94c2506630ae7eea333ad644c3fff3d))
(br 98
(br 125
(br 153
(pk 6 23 0xf2e7f7fbc9f1eabf2772061dd3c3ed78087e962f74874ff3ec68ae77fe98bab47d9ea2070bffe1f9dcf415bcec7a3f047f91b24d5acefcd)
(br 243
(pk 7 28 0x1030fcf40f3af15ddfe8f837bfee4fbcc9606c88eea61594c2d37ced95fb3dc863d3fc967e44fa5da79ee6b727345dca909497d8fdb572ecbba7d901aa374959cd538dc91557bfd0c7bd42314c099b9e7967baa3e471ea0bfc964fd585c4fdfe2ab6c160729afbaa3e4b6f899fe071ed13bca60b6ac0e7902e492cbf348575957a0806180f9e3d37cf74bff33)
(pk 9 29 0x37ffc133145ab240cff3d6adfa13f7c7a04c6cc4819dcbf3be1833df5db56963f97eb277fd357d92dab3f2db0ccc496bb2fdfa820b66a3eea2bbcc3d18863bfe43d37cc5ee3a0c7c8563162ddd4cf70ccc5ac221df7c3ec3334f44979ac83a888f9e8fca6bb91d0c9607cf0ee1dcad0523bf5f61a07f1b2b25892b52c2e5a0d63be863d5d8775dff8661f4a480df53a6d5ddeb576b4deed626da7822fff726dabc777eb3d1f0382d69bbc532a1de88f50d065f9fbcfc443ff150d6693e5347c2fc307239fe96788c6c9b301d7fc9054ee7ff2c236690329dd8d7e4bb778ff27eb31b2b34ef8f2e7ec0dab03bddffb66b208c572eebf1df771f0aebc05bfc9f41a3e69df827fc337c0856f22aaf1dd050a79358d8e8bbbb9ad3cefa279e7877412d4ade6cf4341839fe864fa522c284bf0fbe79206f79093cef020db59e9fe3b916c301793dc751f26bab3c9eb3c3da225a9c7f614c35fee5fb82d41ef8df73010d47d9e3d3c8ae074374b144cfd57)))
(pk 8 30 0x14453430c808fc2a9f0779967fc19210e86882650b01159a5e615f241c038cbf4770661d10541cfcdf3107f0c7779ffaf87713d9b0ccb6f816365dc7e1ff263eaf35bf43fff78fb83a96040c6ca80838fd76447b8a8cc74e6a2fd2ff352d32afac8524f91de62fc34a435f6fcfb924b011f9a445ffe4ef2bc8e35064e8f279f3cd13f3acfffd30fcd465bcaf9f37e39a756923b3adc2118fa43e791bc5e4f1959668cca64231980b348af99b1ee293cb398d03e3bc6ca5f61e51d455e1b3a010eee64f0d31089989f169573adf684793bef8190d1547d9fdea29f13fe65906d7deed615011d6848e8b44ffd6ff53d))
(br 77
(br 175
(pk 7 21 0xecfef55748c86c4e77916b93414b5ac42683ca482ca4a5ec9497d7e551d0d283774f8ef06dd5ee6bd7229757a0934f2321d2fb187b94848e994d1e48f6e58759e135126a750432b4912fc8ce0279b9aaa14bef7ff26a2c355f64fb9608fdb195)
(br 189
(pk 7 27 0xe21d60f90faa4eb2fcf69d0c9ac292a888dafac4c69491f1715f7e84adbff72c3a2fe68454c39af8c89dbbe29bf29209eeaa9d768bded8cefe4951c90fb292bf615aee63473bc35f79cdab097b788921d7e81d9f7723de85157bafab6d8a6b578c49efad3a5f6ac96fd17de760623ee7f7c4f1d25277ff0a899de6bcd1ffe697012991ce6075a89c63efe48df2abfd7)
(pk 9 32 0x15b1a7c3acf23c33de1d9e433ef137c17dd9e1d59ca90beb20d8b770ac137c490a7d7428bc2378b2c0e15ff0eb3c1d8231f989fd3708e77741864c54354396558c2b1b5a823e90c8ce1d259cc0e35dc21b41b4c8ac6195aa08081d3e43c90fa11fa23b8c4964fb7c2309298c643bb61b01227d70afd15aeecf6af5c321d3f06ce5913c9de6558a8dfe8547d068afa5c9aac7bb5cb1257d7b635b6191dffe0422f25674afc8b4ce730bc1d4c855ffcc754842f55cf3347e2f2699b0a5555ea65ab7250432fd34b3c820e9f0a2f7c97f8e831a2bcd1530bf1ed3f1fdf0caaaff72432315cb5a11af7e94608c6776ac859e1d533523fc44be3f4bc7c33772a7fa78679fcbbb552fd0a49f4a4bf3da38ff569458c8b5626fc3ebb90f856971a7cba93fcc76aa644e1d67b5631038632344edf245fa99bf773929f2a0d8c78982f5a89fb032a585061378ba562538466608a7ef6df5dc05fe58f0a9ff52e914815221db54b8c426bbd506d3c052458c9ef21d03b3d77cd08855ed1c11336bd79d)))
(br 176
(pk 3 5 0x11aa567748e2091b)
(pk 9 26 0x83c905864a2448e03813287d5101ff0073c7d3486fc8558c1f6b49aff36ae470d8688c825f7fa78e93f81d2e2597f2ad522496d8a438df473fb32dd40a652aa6651cf2386cdabbd9ac77a7437b3c32e1fb61f5dc9e7f8dfb8663a7523844684c632ae48e63219b590de73c948a4118addcbe8446fb8ffa94f123d8c6349e2fdcc7b94835adfe67899de14a0b92be82c9ff72b31d15d70e610ccdedfe1b45770ceb59bae192fb0f98a5cbf6b3a5fc8524dff72e5f81c7d8aea68632a7cbef67d9ec26b38ef3c634d3ec6424967b95cc3b61c267d1eefa543ffee888c7248a148ee5fd717c2c9f5dd7d2fa54b81899342a32c3e7117e868e5786a52124251f2d766aa48e7b3d3b47a473b46412bec3e9d4f17c5f3d798fe8f86aee2fff9cc6727c8e0b027bb58ffb818f60b06267fe0d6b09d2bfe866b148bec517cf508cf7fceddceffbea5c0fc8d87d00f9df7035f5ee7301a29d1cc4eb1bd8c7295f473ef23e0e0254637fafac3e02070eeb8630b794f9ee33f32520cce2f7a29604c6c9d0b5f2197e0d6347678bef3319e8f74ed12780b3c2b97d522a323c89f070d1c5eae160d2a40d0c8e03772fa4b99829a9292f70d6bb3ab)))))))
(br 72
(br 106
(br 103
(pk 8 30 0x3f1a1ed142cc4e1b4ebfd7c2e106f6348e94efb232b5834ac5d1a884543c6e3987ff89c8a069f915283497bc1a2e4baeb3456b233750dd2e543f9483507f62d92a13b319b58be0e47d73b6370ac5f7b5b3283df67a1adffafe63cdec84b7c90942e584e7c8a3369a5de64b2ebda9834be530b8a8ddc95ca2ff99e7af045d157997eee05c3ce4d94288e8f8d415da320d323b8082eef228aa74047eb607f9a5c5dad1282e68ec84bf274cca1e1faf8e4e9995742acd89469de5d2fc7decac7881ad9468f92d3aef1dc73cd412380bcd5a97d708f85fbd6d4c5b05fddac5d2f9583b83809b9f61dcdcef5b1ec3c2b533d4f9cb668f496323a8ddd)
(br 166
(pk 7 26 0x5683714ba494710bac9da94bd86bdcf73f013d17e097e3dff81f7714e3a52bb69a89c6ddaecca666474e91f13ac9d52e6a0ca49e1a0bfb86e7e1ea13fca6b65d8789433dfbb9598106bd8847e175dc346eea9a8eeb2bfd7)
(br 173
(pk 8 25 0x778d2d2d374b7c9f114525ac1dd86a0cba879e92cbb270ac1e7737d7695044f2ef24e4bbdbe3f5f8b94f4974425f0e7a4aa2f61e8977c353d39ecd18a6b6166e4bb60d5debf1883f5c1a46ca37d839747f7703c2cd70d7785e7bba09c9f25ada143d1face9d3369504253dd72cde25d75f8fb9d0735c7a972599a9784334e8fdf77706a25bb2fe886701d8a4b2d57fa61a87bdb410efc90fae497fae68fdc41457b12ccd6baed4cabeed68ca15a2cd097b5298c9e95707b8734f78d2d18ab82b87b349653377d83facd9a1b9e9a372c340fae22f6c0f0d42cbb5f81895eb8f43dc3831d7bb8abfd83dd496194a0d9af8aed8fc322e87ee9ec769eaee177f281c6e1b833bf9371)
(br 75
(pk 8 27 0x37dec7b6506ff83c561f8a91d570fc685c3fd32d837aa527d0fefa9d037fc5998abf11f670fbd2a215bfc3d0609fdc5793ae0d2fdd269f7a69beb27254e080fffbb929f31ec3707854ac9efac0f3fd71ed95d21fc10cc525facaeebe3aaeeb24d5d8357c1af6357253a63aba3c7bc50ab4632daf7974d7299aef723fec0e5b699ecf73296cf6be9d3f07faf0612ebaee1e5ddaf9a0797765821ae56657f8d3db7cba94f24cd2f8cdeeb5f31b0ad7719)
(pk 8 23 0x2fddef15ac86a17da8ce68c2f173ed94ef5f8f7fe191ec5792374f6769d415326572496f3bb0f4517d9d89c9682df727bd3e6b93e82dd5ab843ce591f1a3f97dbea31f1dc4e6ea9b7cbf159cb56776071eeb8a68e21cd76ea787d6e93ce7c35bd03d0335dbacd8a21e8a0d652883e082ba74a69f2d4a6f67e0946b922baeef7d9a30d466a215b5c3416e4857bd3e0d15bb8b6965dcb6757532ea82b157668ca704d3419a3725ec1f714eab708edd50526bbc66194e8f775e605bbdc91daf8dd3f07e7ba61f4a89d3f6eeb867517b0a9da08d72b42b352e7b13a0a3e9d51374ce34dd2fcd5c535a92f6c76ca8493e998675af24d19a6037bf5cfa3f9eddb7997c8a6baa614d74b377ec4ea20de4fffb8b51ad31985206c69dd9ad)))))
(br 141
(pk 9 31 0x72aa47d25d5e175f4628efd0bbf7441db947106ba4fc4fc7c5fd703735ad2d0e29e2daa5ae8fc125d6614949523e316b811ed2cfbf316f7ca26e03f15a666c69215f17e88a8bedf9afdedf17b1f0a97ecbcc1c2a0def74f5f484e6a9346211b5b569929682e84def16ab45e0def944921a20e5e87cfc294d2e3d83ca89e5ddf01cdc15dae5d6ad1f1786ca62b029f06e36d74b342a5c045e2484e0e4e951c535595f25224bc50aad156f807338da9c66bcb94c046e7e0793efac2edf4a4bd0129a5c3b87c21a2177da52b2324b253e70c61f6fabd441cfb1a19ed03c0d215f41a6aea0d1d7dda9bf0b88bae1bd903e52f12efbc82941faf94dde0db23892c1bda0f272086bbc2e53109bc1482591a54d707bd8cd5b3def83cfa166bb455e2ea174a5f6973dbbc961986f35f86707f457c01ad3e5432a2fe1f0ae6fc5fb206d6c7c2a1e35c7fb1e7b4b16d7a0a8e86d5e86a994837cc1bbe5dff)
(br 111
(br 98
(pk 8 23 0xfc0d3ffadd99f5f79345ef74e8cd52177da52f31df5982ddb0d17de74c899bbbeb2bc696cfa35aee8505b36fd1dcbbc105f27bb836182c62b88606b157a98d25a957058d69aedbd34d2d0e2f8ea37cdcb5da74667a258fc62022f095a5047728d6266c5e415b07e490d92ac961905bda1c7a2b87e035a49c3375863bbf3ea925a1ce6cf1e951d47713b4e87418659e6941df02cd71df0eea63d1a529db3e7c5f07667bf4c9db4b1ae0caf35988946b095adaaccc493e9db2f8fa34af06abc5e953af73586253df12e79be7bb1e363deeead60d99809cc76fb347e7ae76dcb2682c7a170cc329635aee45752fd79f216e3be6c7867ec585bd2bcca55043c72d3a4782da60fd737a3ba0a6499f8a0207dd)
(pk 8 24 0x1b5bae3647e085d2906c52ecc263d5604a9dd10e0d83c0756331c56c17c569254d7d0798ad9289dbe697ba19512b2407a7838565a1741dbe860e518f3249e313d3c281e02851d057b1e0be37a79f4045f94aaa4670fa9a9683cbbaa465292ce490be67410137ac57d83c57afa6d9f8fac354e35f7da085ca71a1f4a55283078625449b944aeafb778c55fda0bf2fb8bda6339521f1c4263b3306f0dea9970d693d7c9bd7285d060f76ced13f45e98815efa194b576af1d29ab4d60cb753d0a9600d1f3))
(br 101
(pk 8 27 0x4b80b775dee6bd662b0b73af78f815ad95cd00a87f570ae1f376142fd677d1a33725a5a5794d3cdd27c3c5675a0f7b0f62bacc964f1d0c59235c599beca2d879ec4df9a0799776a4835926bdcf6d718908dc96a1c044f87d117c2725d1128cfaedd4b73c07068d6eb3569eead34bd9520e15811a553771b03c6f2b4e24b8b697338caf657ee950ce69df2b36ea15774b47b9731e189a592374c73c03aee2733bbd355dbed43a14967b01a26fb74bf50ea26e7e1b96c25d7cf35e877b9951f16dec1e02d62fb5c7e50f44badd194a8ee18be13e1f444e76d4d0c87438b63388b44a66266c28d72e0aca813b6961d8e82ba24bcf01cbfe6ed3377cf3dd19)
(br 119
(pk 3 4 0x37e5810b2167a5)
(br 91
(pk 9 29 0xdf75129ea6e18adeb9949a50e3d756ad2cc37f701099741e846b9777dec0d1cf9bef8eea61614786996543d0bc6f2f050fc546b8a9fa285d9a1f9b884cb76dd5646b311d8d9d0ac7b8da0a2f09abca67b1542479bf75ef03c15eb9f859de436ba1331ee7b06d6369d76c4e3ba1cf6656993c265d1ac0963645d4bc300abc3c02a9851b1f2edf07950fc56169f054b66b9ba7f3c0f1d02b05cc4e59d863ab4fa14f42a1e27ff4672fc2aba0aea602861d190fc53470a67e4f9ba5ab2313eb0f13e661e94c9f15892b233021b868cc2c37cd47c1c3d9f8563ddf430107eb6211a65d0e2876b37ea947dd40e1bde28ccc1abacf008fe1e0fe56af6785834a87aa98507f4561c9bc67b4df0a1dad1c9f0a46543375b05b56850ea5835297b86f4386e668503befcc074f4a323cab8dd71396040fd732a0d651f4f89f861ffe89f1fbc5066513acb5f3c1972dd51f6b96cfa158582ef61ba18d2ed5af34ba26b83cd702a1c0b19066881f5e9703dacdf1d25acbcdd50777)
(pk 8 31 0xa1ca1c6fcdfb49f1c51f0f75d7710c6484dd3aad75597da5217299ebf48777259dbbe06f37a947c13511ed0e00ae7a6b0ba17d6378c958fbb87e714b92c3c277b3423889f3f4bbf5e2a1d652932aee5b2497712f9a7a5e8ce4b124048fae1b87df72fac8e234070b4f09e8ef60cd86b66e664a5438e86f9e2bdbe2dc30586a5d0a1d32a79ed7e02e0e977992d0a02ed50e325d058cd598759e7b54cb41566bbdabc9f0d67aee3eb6567b5e74d7373e51884f8ae876ac7a668a45f1a8f9e3aeb6431d2ee5f021f53d65060f1b15)))))))
(br 78
(br 166
(br 140
(pk 7 23 0x75ff172e9d2a0875292b1fde3f3192c249bc36cf9449049fe15afbb77d37124f03975314d7d3d4195e1e2d98f2e9e993187d1b80afa8e0de0f66857d2d37992dfa12f20b7fa53149516ab4d21d5c5d26483c246d8d186ffe9d45a970107afa43d4ff2fbe65a157ff3d3a5de59a357798098c1f0402bd1b12e4714d056ea50579ee8dd977f97a1929d664f)
(pk 9 25 0x11088ccdd77bab3c6e520d8db2ae9d0a554c50522df90b8dc8e669544eea1597ee9894894bac884dd923b3948f33d37d582e1b1a6e9f87d1ea0d6716e743d3f27827a5fa821be7aa904521b8e8dd2d415f52e4b2063f2780a1090dcf5353ad9e565f9dec6091a0df5047644ef95486ffaf9be1d2792d2e02ff3fc48361e47749281fbaedbb8a70d1490ddd4d4cf4f97d3a69ddd293b4fdab06887cfcdc1190fd90dd13540693dadab9291bc5f1f94e171b18c158d96d7d2210924fa370b86e87c1be6b746f2742b1b2fd904b359234c6f3c1baccacc4fdf757d98ed1a1b2797fa828fbd656af117dd80bb30ac234b98aa68b4be218309bf3eee5dcbccfef19f35ea2fb7707ad5cbba0dde2b66ba98c9f759ba837fad406ce36016add49bc44c59498e742ee46fa9d755c0c05de2ee0592126d5d87d671090f549484acf5a0937d08c521b8850f852b3892ea75bb35d89f5188a92660d8df3f374eac92b3466aacbd7))
(br 141
(pk 9 29 0x3c4a86b56650ac1d0a020d12319fbbcd581c6d9aeb6f30fabe0de117c559a0f035822483ae09f27f8123a5c96f305fe58c633c0efa441a4af23b995d32cc11c1e4dbe9f81e56c527575f6b2b679ca45f56dd2074f8efd70a8dea778cb48d8f3f3fcaba44b0f4b91c8fe5dead0d4bb564b768dd1f94dfb344466b2b60d170aacfd43206c6acfd8354c2a1379948bfe6128ac3baeacada7c2f9557447d74bad93d522a82c75e17fa4bf27cbb17eca03d7a33f95493c4f27092d6094c0bd7fa6bc09eed7dbf3a45ff29f176b41a8772fed75c5aa7d2ad8ca3407b29519a6b99aa453124f5b00d10aebcbeb28b704cd22ea2bde84252423f27d5a0f2727adb56021d9af8ee2c78870b35b2b13d2bf44f1317c1eb2330dff956a40f648bed7371d0547efb1b22ac5a64f934ba4a0fdf)
(br 111
(br 117
(pk 7 21 0x92d975fa5107a7faebeaf778519b8cf5c675147d5989d6dd4954c6baf92f90480a8892b237fb0dfc0c0ec4d51bbc0d445c82370957bcca4250a89d7dd2b31a3a25b2fa58e65f552c3c22cca7cca24b6bbec0c8fd7c9a6e511d4eb76ee0084dd830337df)
(br 124
(pk 7 18 0x1ae1a85253844cbb94b56b23307837b25faf201510b833a3ae33b566b8ade54ca2c942d0e2871bc6709b5c969d7ebec95e40e85bb9449e0d1bc1e6492b1b7c57d10bbeda601d75dc3633aa0ae87a9)
(br 89
(pk 8 31 0x5d5d708974546864bbbbb75d98ba9614ea99857561d899cbf26bf08b70a820a8d37079c20f5f12d0e1e94dae65aa45b3b39bc1a4ae5a0f5c1ad5653b75f64de153376629fc0c4bb276e52445ba1cab0a1f41b439b8350f09bbcca833f32ddb755535d74ecf961f8a42a3587ceb3bc46110b4e8346e0f0a55aa1c55e9c661bddc538de9c0858f3b194568f92ce7d0b52be3bd7c9e4b5511e11b35606c68aaf8384427e629c624ab50a948f4ebd1b63176a6371e8d987b76d5eb8ee82dd079bb1f23e3d5d83c323f4a1bc298c2a629475c5437dd18c44de879f8f4f3a163c3676398c857ec662f8a42e506924de77295b14fc2f3b391f0a9176c26bb6adc24f42a87411b8cda987e96336320f7981c4b023bcfaf3709cc1e8350e7a09eeeb22a15b177df5cb4d)
(pk 9 26 0x16d7a63552550e7e7f0fcd9c1ac8ab07f6539776be287f4d161cab09bc6a35cb2fa837dbeb3aac9ac556b973a0993b067558cd9564d3b06f069cf1476f306d5698e349832eec928664eddfec73154787f292b274be8edcc755afa7e594d781a87658b092c34bf2ab5e64dea766a1f847e9baabcca76fb146ab253f048d4a4c5bbb4cf030ec4898a750e55d345f478b647cec8a4a2fdddfad703808897a54a1c9663556ac244467d4d7159ef78b6bbbc8560a14222b26992fd42a52ed041caba60ccb7aec6d580daababbb141a76d596c7e25c2035757716f5cced85cb750cd8cabfa198af7b4da4d5aecd7f285325cb698cdd413774b1bbcc0ec6d8ab6b898b7609370a8a57d5f0771584ebafaef1b809ae2abe4d799e87608efa1519846f33aacc26518553577259293cad32cfca216e1a1cf33aaf4bed772c3cbc121579beda5620b0bb963d1906ba91e11c572de619dd))))
(br 106
(br 173
(pk 8 22 0x199456cfc5f9f41ebaea17255dc3555de0bbec48dc0f03a8937aee540cbecfa5d20612820f0db5df34f22ae9680f8dc36cb65de1c1e5477278fa3f06574a275ef1fc02755adad47e2d9dc6e4ba6778d3d07d0db3d0af34961b890f574bf2e377df03f4a5b0cbbc353ed683f3ac5fa27aef754ebb4162f85ea8be24bf3b37d8ddd4b6dabaefc22395435e5cb29cf4675f42a1e4f1fb8496addd1bb556aef39ba453c5057ba96af039d9a79de7aa27d93c1281a51a41ad7ad9ba2d81970fa62eeb0fa993add52e5b4ed68b625fb2aee9d9cebaf09beba552064f17bbaaf1329d2d879be37398ba72fca5d6c1e76f74b8a53fd7)
(pk 9 28 0x9d8f8ee03a7a5c8323d292c6ef3593bd6cc541b964d7084929f7771a6516bae6b89ccbdecb2ecf4949deedb5d6c3d3f3284b966bb2d77f235fb3592a4ab4c0dd75d3c893b3330fe52c6155dcefd706f3e9775d7d61ae1ea057ad0eec69d329d3e4244f9eba85cad1a4e83ba3f5ab68214cfcf42efb0dd707d20b495ef09d2b55de660f7bccaf10a8d41c334134ddc2a6e66aee1e3187a9f27a52f129c6e17778c99a6fc15ef1a190383d7cd71e8ee4d0cba8dc1e6558aefa65e0fc343fc5778cde4adf697750cee854fc6dad9cd9a9699b74ac93d5a553313d2c9a1907ee855a4ca15668380ed74f9bbe616caaf81e4a4577577328557c350cf66252cad5292b3285616b38eeba0bd6c4e4d3463b83d65ae5379d117c2b0c878b2b55c5f6bbab59a1a3529ebbbc2fad94daf451f5f97656af97440d3405645d1b28f79874be45aafaa732cef5d95596a227ccb7da2928cb3b98a2fdd16e0f5c13e56ed063b86a3edd32d34efb20d6e8cdc2b294f53a8c9e2b3cb06fcc298a8ec32c3b84668317b36d4ef1aea5577b7eb20f5f3daf))
(br 101
(pk 9 29 0x2fb99e4cdaccf2acd1f69aa1386aad0b15b54d1b28362f569032bee576ac4974c85fd66941d955a4c7bbd659a5dd66a1cacad10ecd2b7e92a3e1247ec995ae15f7b4a872982c9752554f2bc0faa1bc84360d8a99c2ba95e7cf0354f68d34c81fc2ad3f0bc2baf79375b06c26e21bddc054442b4bbc8a47d74bea6560612d71fc8a6533ddd645dc56a9dc2b1788ab634422b0b1155bf9f1ae5e9f0bc695f19ff442bb86bbc25d564329a212709df63bb565baf7989dd584ca72da9835df37d0aa2120f79ac89e9f57a5108d3d5d2fb1589f44a2945fb20f03d345f195f83842975f51ca65096accdb351f32cceeaaf5950e191b957cca7ba0bb2e70a575aa15d96ad5ea912bed3e372ce2bcc123bacaf99bfaa20965038d2045d5b2989c5109b22afb4e9de3392dc21329bb6a9ab271a75c3475a771dbf67e139bddc2a750b315b2accb1b92ebeee782fabd7666dae0f56657d94b4a6852bc9c6a4b0cfba6522f947c94cddf63)
(pk 9 29 0x690ceb66ade474548e9a6870a890745ec609bc4ba9d6f89cb79e098aab32381dab50e1bba35f63da62a6fe1f3701374edd1bb7c2b5a4df87cf4679533fc9f88a5da92a8e89f2f7e99ecb4d43bf2ce1b1753d0aa0603f4ff7a167dd80e690e8797656a7d9e1d0784959dfe24b19e9fb227d7e1de2b138750aed647e9f4ed0e79bb854ad3ddd3a86ff33180e2f8b53b3ef1dd0aa1c6f554266cf45b0eafc210fbbbf4175c7745b6309c26b42d43ca60b5354eba94ef13d5ddfa1beebecc7da9e32078489f03a37beacde55d06eab147c25e694f44f8386aee63064c7ba032d3c96c6e2fc436a5f012993bce63f19aa52e5d014f87ebea1cf4cd1f496a1c1f8af10eec81f57fbd52a1c36c66854bb564b79078e90af29751968e59ea98bf770a92e8fba0fc4a9f5b63798c84e3fcfaf))))))
(br 141
(br 111
(pk 8 21 0x754e3278dc2bee6ba9c75e75846fb0dd2dfa151ee54455a4be479338cce24f12fec9216d7df6377d7520bd657d0a15d728c9aea4afb7b1f655641dd78212aad6994356ac8a2741591f9a43ac6075f6545fa90959ef18cafa9171075de405fa25a9124f712349b846bc9d5f04bed6c39fbd90fa732beca080a68d05fae4b1758c63fb0febc5f7b866b9ef67ccad098fd7664bf495a643d719d8ac396cd7318e8092d7d093cc3cbb29)
(br 123
(pk 7 24 0x1ec7b28f14ad3eb964d1dc95d43bbddd952fa1423279e23425935bb159a48d90492b1d0ae525dacd79ae4f89e350cbdcbaf251a5c26472fa14556064557c3097ed0a867e27ac890571dd2979d59ee652684a5235e526b8ce94849f929b30c4f173df14f77b0bc68652ebb0497bc35519a525d7935eec12f62b59af0133f4eaa46f3ac66aabe4a4aabe7b8d1d5b)
(br 172
(pk 4 7 0x117b3deca5a3ddec3cb354be37)
(br 118
(pk 8 28 0x103b2be934a358bf5e2ef4f837aa90f864dab846bea7c31ec4c24fb1a27c35413db9bca36aceb7e88e36b40a7f75f44711a5a4d09a7e1a08780bcca43e4f415a69ffb3342d158f762552d5c9bd058e586ba3ed754cbe3357cdc0e36ba7477fb1b84c765323bb57d3d39d6c903f142a86f4ea7e184c6ebe94612f727b14a65a8d17037ae82f65de0bebafa53628ecf4e5f388be2cd686fee4f8be14ecaf71da7ddeed7b8674e286951097eec5d7493abe37628684c38eb8a936cfc7b1597c32a98cf05e27bd91cc237d8570f2aa68be2da186bf)
(br 112
(pk 8 26 0x1de77abfc8bf6a85f6176bb63c9f0d035ef1a304d0abcb50d534a7caa49e7e1e7a4ee818bedf809a5f64728d5e451f5546719dc2ee593e94869b37b09c771d068d086ad8f0d17cfd291157be552532064f01090b8745747cf23469f25a52c52faa49e1e790fc053e19bdcef2fb15871bca93723953da10f550849133dc5c5d9492e34aa24ac420ea7cd71a94d727c97c4027b17fcabca66fde2ef4a4451a37092527b284d1304d7ca6b5418eb2f75049beb0ea94e8ce7e5519ce22f9b8ed4ff787e960e6493f668c89fecc5d948eccd2a9a327bddd47ef6119eeaf0f4a5de3b1623329ca49468b492cd3dd0a0d297d6ebaff635d3e029494c322f0c19c612469f753bc4264ad34a4e6d72fa9627e0cabbac37379d2aa9bc3e7d34cac51ec68f6565f5dd9)
(pk 8 30 0x12e9f02d32c32993e541684c96737d9143a0b568bb6a6541a5096b83386be43af3dc4f8ac8e82f2732a5502d721aed7c870a0168c2b39f05a531234d3e0f2faec8a113e2b0eb96df8532ad24b419a562ad5db3a4fd582bf7de77ad58bd427dab53beb095a8ee39a52c26f4268305bab5dde4d57aed8a5fb277aa90caafc4293e650f1a5ab4db3f03b0c7d1137ae925fbb4df92d9a7594cbaf2d75784bbe52092fac8d7b))))))
(br 111
(br 164
(pk 8 27 0xfaaf0daf2ab9505098cd43943a6f39bd8c633d5914c0411a0b18e81d47cfa0ef08f4fe59c3a3f411ea749a63c3943df46303ac7ded23155717594ce0fc752c0bf14e6ca2cd79f47f61c96760dcfa1dd70a8fc66b24d18e743bcb012a602657d60b3d8cc6ef24dc5779d43a9673d31cca718cfbcabb4c765d0ca0a3f860598c3c19cc6ba0d53a8769acaee1d830b296ca3f1eb5d3ae5a0f3c3466e7791f3)
(br 234
(pk 8 26 0x5f02f02ca4de35c27db1836bc1e157d8529d2f83d05641ab60354f9412d51528c378dc3b612e9cb27d2dbb307bcb96bb58804529a0d7dddc59aae5ac49a0fbe837bec6e5f72db080837d9d76ecfeb3ef3c67bdca8540b968211bccc64b7093c64277dccab6e154a5a0f1f41ca5ea3e4a4b093e556a0db0d0e064a99554c6be92c76eed776bc434153ed9c5b33ab4d243e06eb97a08b77672d34072878eb3c8334ea8fae5a5385349292960781e57b30a462afb5da64b1973c1e866e314545e966e587bc49aed25298698aabb4fdc7beb89c345b2214a0864258cf70e87035b708dc1f3a0e82251a74b6e1698775d77f7329cc6eaf431fd9eaa2ae7367ae8f507f6209c4b64d79151bbc57641190d47c26873f)
(br 66
(pk 8 18 0x524665d1504eac373197d3a7a73f056add8f62b5b76f31e92cbe1a45223e9179a19f2889541a74e666cdb06e557cba63af2bc7d70f5de6821e2b468fc3f5f070ad90688afd3f5b0bed2634e96de61bc560f1f55b4383487d4b6831eac877439650d8c1cefa7e1e50eb29e3a113282e9ca299faf6ca32d0fde20b7e9e32fd8b63e9f98aa4834966ffb45b7db5cce5dc642269c3a5b9d0573ac2e1e10e0ce2e9bcfdc346ca1f9bac929cc1d4b4199b7ae5dee520aee6725be65bcf)
(br 192
(pk 8 28 0x7eabd54b67b413997c74f668c9ebbabc3de4329d35d4c39c3124e838326e09a698cfc7ab2f705b5f3f09c32fd41791fe87192240e7b9b8c69a2f97bcd57bc5f0fc5faead257bbaac9113ece2d93463a1d5aea62b9a7459c61ed53bd546f0ceb59fb4b38dc5fc388a0dda2f0e627556466d349d3ad395fa7ca73f70463f419b575de871a0e27eaf434eace073dc8ab4a1c6848f564d86afd865737d9f706f759cf)
(pk 9 29 0x2ce5d1996dae38bb355d05150996d05de09a6f3f35cba75a08cef2118522b7d5ca1573f7bba846be2bcfaad1134b3deed1837f98643e96d65e6fb1a31a82762ec8b3cbeeaf342a086f7b01532151785e11b5fecf95e66bbd89c5bbea081c2bde152de1db083426732f9f9d5345bcf23e27014a1cd6e1856cd520d0c3f1d79a99a1c18b672a43e8556847549acab0ebddde3f9d2bc042a86ed5cab0aad2bc1c5b5d9121b49552c3e8e8d188fb86e5d913d12c46c8d18d1afd0e55f32099d945b1f415c2685259fbede64d4ebc8782d9fbb423750d0d5ab19929784c22ba7dd90bf6117534bb3d01f75eefdc343532ac8fcd25b34e541a4ea1cf35e0d86138e9761e5f60b196777b0eecc26330cfdcba72983a767583f8faf354ca16c6f1a0f588dece0159d744e912d84fb87dfbba92b3c8fbb089fd0c34a326f09874e602abde543b7d8346f1988c59fbfac72caa5ebb7919ca85b7784d8ec4237992c1e9a396fb3b3184d3a5d3ac1ef325846322d9870eced0e4e967aa1a2f258b83361fbefb4e37a7)))))
(br 106
(br 112
(pk 9 23 0x1dbf2be4b3293cf3ae5d12e8a3383296215369419557e34b9f47c5d349389e941e349585e4b06d56305df69f0bbf60f3285cfa3bda6520ce2707eb8588477bc59a7a215520632778657e010b103f29f6c7805ee2f778d1293d66d9a4d183d3cd72b3bb37a1a9a5cb058ce5fa98956697b07b54ed8d158093dcb653bc32276c793e836b83c8a5cacd10e7a0e51ec2c563d8d08c9eb2bf5e10af5540feccba10feeed4e9eed32a837f0a154ace349efc2a73b5ee4b1c5c38a63fb0874d1a325012d5d553c3d766972a7e1c45476d32791e109f53e5d07a0c27d7459deca8463389f0d1d8e2ef2558aeb8ac321519c08966851f7561c8f179352c7b1c43c53936c85e9f544fb1b963bd54a99506b818bdeee17d69d27bb32559741e63595f4a470a9da69a49395eef67dd57681e7b2a4f09fee832f924ab0a12485740470a6f94843beea476da31e974b5729808ace9fc3)
(br 123
(pk 8 23 0x2a5d208fc7bd6dd9f6233ac5df2854f85ebe0c8fc5cb126d9335d275a750a96aa878f7b29eea7d90576b17ed3a21c25525305a274115b881f0c68dcf88f1a9feb84fc3948356910d2ac8d1ef5a1627832c9ffbf73dd297a4f69dda191e5f06aec1638a522ad3b241ea28fc81b0c81aecbe232edd70e4b5f6867e19641ea958a47a6f782e07f714bb964382c3fad4ea54a50a3bc2a9f32fb8571dd6507760f7b)
(pk 9 29 0xe584cab4875c44c84816aed534bcd64eb623b72d2a15765dd78795d9a529bdaa5e13e7df71f7660cb22b3a435df6caa4fb0eb3a74d98bc84543ea572d947bfda5c344286ba3b994553aaf3f055d5cb4a972065ebb6451dca721afc24d2d757a99657c3bd0ddb5c53fb9356265b967b85445d32e8cc53966be9cc2fef1dec5fbf772eecaa9a212d7ec653e213f95a419965577a3e3f4a535589962fad0bd3454422e17812aee5a7d2895a4f242e594e18aa85629486bd4d327defe61a69f32fb9350655dd4d22b4a6c8a709f5384b17bc4a84833f578d1d4ca2c3dee1418fa38846b3763f5f3d06684b35aaf2f85884befad8abb57884be4d7b8fb154f85eec94eb4a44f9f9eb5cd766a59ee16f3138ce82bb878453c46570a28f7fb13e5471ef10f49ee7d3d3c53427fedd4ee822b35cce2eddc0cfbd9bb3a5df0c5f8d20a3e3b9a5cb7579a52bb779e656531cfdc54abae0b049f97e17ddc6a2e27a17ddcbab27b0f55a4c95b042a4e79b29e77289e6699e19ee2466b2bb6273d8d2b54c228d5dbcc54ac27eecee15b4a5275ee3f5f0eb4f8f5a6b2552799219865f15058163ff730e4df30f07)))
(br 101
(pk 9 37 0x1f65ca33e791e51996ea2f7e865e65d4b8ce33c74ad2852af17d09d23425c3d747c4e25b4622b7a851289aa593dbdd5e4f13a3eedb142434befd0b2982b1feaa1afdab0d5438dc0ca5aee4faa874168aa6a9d0d0657cbf50e7e21d5178a90838cab0d72a5a551294fbf70cf76737a18c82a3532c8432bb5307f5a8566a5ae6f47dde530c94f3a70e290cdc87d4860b19d55d57c33aee550b21baaeb147f038c9a176c355a4aa0bb94ea819ef7627deec88a05b2aa8248528a7de1beb832ab646519cd1d79ee9a5586bf1f755afe6255da141996b36d1f2af99583955ee3f0b865ae454b8be563390bcd0a4b0f02d2e74a55902f9bc3f19f0e29aacef9033d0e4396943a2f947c864e4b99994169d551561d906b6727aec9429d52f99475d4793f1fd0c8f6b9951f093c85b564aeabeae5597693c2927c37dc25f92547c9e1e098563)
(pk 9 35 0x16c3d72cef554233a3e9b6212f2589a07a7dd5cb1fc1a713a7aa56d76969e9d9b63eab52e06b7624aa4a044a77292850afbb2d87f5ea7aa52d4ba143c5f5f92d08bffa321df5e3bcbe37078bc24127742b14f48199b19c9666ad8087a4a0b5df6aaf42f3197ea3ed73d958d72fd2b15e60f27fc42b07ef12b0db1da0e9919ca67a776c6e277ebcdaf9e174b8874e7a271b8aa178a877bbcd626599eab877e58689b63dd72df93c837cf62abd3e5fb201c1e4f26a52e5aaa7a178a750696ac41d4b33808dc8e53268ab962d879f88575de1aea8fa535c3343ac8f42d9fc67124057c5faf3dbce18a673c7eb177b5d8a5f42869151f578740e250f4189c040386a56b959ec2c07f4f5dbec23198234f848be4eed8ce3b798c83b5c34968547d06970580b3eee00a7cb61d5550e4b19c3719cf63cfe7a3ebb156535c2fb96278792d2ead4f85d0dd424650af2097b63)))))))))
(br 180
(br 102
(br 140
(br 111
(pk 8 35 0xba703032783599b37e9155e3b9db8fae5250d935e7d349432d86f2a0d6327399c98f3e49b7ed59b90f8d6869e511bf906872987c55927b0dc3b2d8ce8f8d05864666b48c8655da6b88698fbcf6f331edd12315072afaa2764e59d0acd2436dda6490fb84493596de06e71fa149e4448c89923318f0996d457a15a53a72a3e7d59cbe82fd5b61b236ad70360fabcc92790faeeed35a74491fe64dd2b4348a0af3ebb83c2b8ced59b36f8dc9e3562cedb28c7cb64b73d480de2c7bf467538c55267d32559aa5449e7648c2c7911fcc66611ed1f9238297a6b170adef2f90f9cdd56213336fd3b0d038ceca8ccf68682af4ea0c9ee73bdac63c165ee382e7e7c773e57ea095983c36db163cace4cbbbb63bb56732289d0528c164926ed5c0d8b61464a981ca85f2e72a31e4f1d)
(br 202
(pk 7 19 0x1ed26dd25bcaee1155da7ba4fa0c7f5dce5da8b6c62b56f7de4f60aba3ee98e0a79e73f1ba7b29b4dc9bf6a3f7760a585ce55c4e63071c8d3945dc9cc6d318e0ab5532acd525fbaa469324b58277e97e8f92c1ef326a2225b3dc13747f28cc64b6fbc8bc2ebb96c63cec2213c15ce5fa1)
(br 86
(pk 5 20 0x3e6b415c2a966aee17766e741b0e919b46edf1d8f03371d2f42663)
(br 106
(pk 8 25 0x36905dd3b31f70e4b97eb536b4fc9a62babcca856ecb8bf5b36bd560af9e7418f2bf3b20dba63c3bc7c2fddb1fc355d3bc0e5ca66d428cbcd47ccaf30463ad8cd232292da62fe5dce423f4143c76f7528835f9585f9d9bb052517e4941791b63d9ae18ed8bf2af64a76d6c5665a46f25e8b80f24a5c7642334a95ed623a1f56a5dc2c38cf74dd8266c8c2adaacdce4e0595e4b5f8762b9195591e4e421a3f4b996579519d6a31e48c962a2f1fb8434cb4b8beebc0d9a0fa4bdd249ac4b9ad6af24b0a8b82c5fba35afceb0f4d0619af4719e466c383d06651fa0864565e8560ab81892c72542d10ecbfdf)
(pk 8 29 0x3b63b41b4ccb2e37431247e95098cda62b4a31e6597a05855ccac38fc96658cf043725a5f219ea50632cac2a4e15473b6fd199571dc3066d68231e1b63b13a0f7c2f929944f264b23aa4b6421e3a2e582da0a7a65247e4532c658255c762ae1654059532c975231e0fdd1ac2747c3f76cca8299b0ea3eea0f5ac135b4c827f6fbcc5e558c1dfe40f9baa41e423f18f0db638a98d0c4fce25c823a03ef32a1ac385c1c70587d7d2f48ee72af361d0a1acd57b1ea49a91a4d0509a19ac93f26d419058d7e3f4172fc1782d64d76617f2e07c971c65463c761add98cc07dcb17abcca550635b1acb742c3f658d6b64b7b0c6f61d129fd1)))))
(br 105
(br 111
(pk 8 26 0x5ab9eea5bec3e4d7393c07b782e96b6cbb93e4c63c6e1901f7982dcc9382116dbd7179a8992e64ebd897c8e607c166b69cbb1d274fadcc1df2f305e646b221e6c4b178af82ca9d5c9e5543e5b0de9d24fb4b115c6e2ef262ab124fcb32a9c3e39aab396f619c3a0ec12ab3db4e2bcf6e76482a4ceae6ab3186f2da8aaa0a3c44fcb789dbb2a7b0a8593519cfd646623d9873ea4784e5bc496d9118fbb307c2d05cbdd0e70577796eabdcb059040f94e77aa91eda76ea08a969d2658f0cc39523b7b9c3731e791d0e6321bdba39ddc730e57688a18745c2adbdcdba9e76790b1f547cf9f297a8679e7278e76f3ce64d6e11ce4631e15de641a90de227bc7)
(br 106
(pk 8 21 0xfc8f7527b1d6a6b1758ee5d792e577457ee8ef0415dd3b02cdac7e0b4f92f4402cacb9c82b8e07c3bed69b9c8684b6e744751249ad057b11d0a4b35a08a8574ba8b2d131aed05d46619950586447dd2e90dac734f994334b93897dd23c9e762e11ea8fd058e651dadb0ee8a3ee705838c6944a2ae03afa7cf6730bba99a17fac160e382153249685418656af10d494ca5ea1cbafc4fef82703e3b27865763b92cca4aa20b414b9549a0b25a097aeabf215b)
(pk 8 30 0xc97ea95bd0cb6e5ba8772de07aa3f10abf7eaca5c96a912d26bb5b5b63a1ac11d41cf3550d2e153f42b3463c87c0b4713adfce0e7cac9950c75d59aa92389dacaa9723f942877acc6772cbeea3a8f9744ea95bccaaf5d96d14f2aac617e730599576194fef8a93b975fa85591179c8f81e1995ec7b6f81c8f752d89d08930717a7edf35bcddcb78e48192e09b347dbe86039f89cdc1983aa82f7405afc8f7515ebf824213ee88ec64b3db9cd61d90a09ed6f648dc07ce7828b673df4f2aaee22b196d0c7e0fc658e5fa0a9e3720f9a22d98c16426b396735eea82bb37d04aa0ecd1baec92f234fba4989257b7dd4bb0cbf76663375771710a7d054f13e761f9093d77e721abc47e751797bed)))
(br 100
(br 112
(pk 8 22 0x49ed61d2ee15509297cc8a3331d8d3acdecc8cc522edbcfda2552af6c765f85594552a6655eaa631e23bb4bf3d88e1a2a653d8c7bb7751f2f4655366d48ef7b7b31d6ec4b954773358d7d4193b49a8a5298b7a514bb30a95243e8fa8a500fdbcaf54b59bd0bbb32de299a82f643f1319266514bade6b18ffd10ca9bd57bf5da1668331852f77d077542a9403d4eeba9356b59094acd242a975f4ba1721709997a31e47e5932a6e50a6466f90a4656859ac76cd18c0356b35524d6d4cb212fc8f1cc69aea87f645bdba0b3db32435547aa781593bb6e89f54350ca3fa498a4a65e829adff)
(br 118
(pk 7 15 0xfa0aff0d00d74e2484ee4112a69ea8660b6ad74eaa946e91125da0b34eba77b0eaea2abb0ed3329a77facaa9f83f470b366aec63e4c473a888d27c47bbb563334e5dffd6f1fd49fea61511e7)
(br 70
(pk 6 22 0x678fdce634a865463ca67b33765c2573477e99ed6374af5006f65f99ea65d0ce8972aa5ce31e5eab4d39ac7e85ff09869eea39d5c6631e73f5513cff94d52153b3fd8cff7bed59)
(br 117
(pk 8 26 0x192b9415edee937a66c9632575fee13f2adbc2af94491c0c9643e1319f92ab4d3e1fa13addd5e7b48c5d8fd286da0c03259a75dc9f3db5b3447e703595936ea8bb3748599759927c2e724297bb6d0a94e8f974bb4151f65babfc967fb6819f5211fdd86688031ab344bcf52795307fce6b3daeeffb20fdd5c66d32ea0d443f8e60aaae60b47c3f6e8394de9ad2319aa7fca639a7c2a76cd739ec2bd577ed)
(pk 9 30 0x2abb8f3ea94d463cbd0d319b4adea9723a992ee4d9a40c1a9eaf3fc293abbb40319ba5ec4a9f213ab90edec6761f0d4349e91bb416191f9a694bd0fcc7977de2f3f76f24fbbffabdce2eeefbb3db691c7b2272427949d9127764ea65cc15ff1fe8525ab6ab352ebb91fa98bdb3fdadd99c95216a64a93fcffa9390cd576ca9b94ead64b4a3ab82cfc1f8a4eae751a9e25420e4f77157a15c30d24bd2782e658d6992c1a05ac49c961970a12e06aa8e32c292488574bb2f7fcff156b2993f22198292a19581859b0eaaff1de45546b8496135bd77029228424dcaa94b9adb406c14f3e5d0934c96a3254b2dfaea755895ac47858cdfe3b0fc7654191fd575e7eb89543285fa05908baee1f95197d419861a1fff8a7b44f193fe5eabc0ed4e328eb215ea29dacff27892032a9989455d56f35bfc2cde9b64c17059559d5d83e6d1d87e2a35d56426335bc852fcbdd1cd767bdf)))))
(br 165
(br 70
(pk 7 20 0x29a09faf6cf791529192de4ed5a371fff8bf970df341d80d1c3f1d1ed9e451fd32512a24d49149d2723eb65ea4de59a3db580397274742a7e7947651edfeb94e49f793aba6ab2c600c163f8301c4e4b569924749864264e950a8729ad9ada67bfd27ce515d)
(br 85
(pk 8 26 0x275dc5716fef209fed3950ef1c9f20a7e4ea39ac29bb0571a7fc38525b9cd9ff971bbacca30c16fcf9030f9f6493ecd229ac076d23c982365d526c620bb358a4614dd9afcc77aef76e4bb972ee411ccf9f1dc9efd7511ff0a4f95e6474b9e6c7be3bc67feb79cc96727fb2b7dd2972df042a8a47bf5ec369922bfea286b893e473de79fea641371bf047f88fbb73bb88bf4f60316f1a4baa526cd57a08deeec72a51caf5e829412257a7c973f13dc9054cf65bd8c2a1a15b11bb58a61566d8fc8fffcf1de9f08ff9aca67b03c35b)
(pk 8 27 0x3296c365c24d927b1bf4322d9086afc265def9ac5d37c6dd519752126740faaa632a14adac8c7b4e155e964ef7b6d3b32eddd0c0d5c852e63229924426b601f2a8e4e852b7aeeb3050c777e42ed5cf3b64ef666b0db18f7391cba4f9333d62866e1b8d380754a61905bf50dce159323888398e110a5fab7abcb13925f9bb0aea5771ed5e18222b3a8a5dd81905ec161d0af3cf2a641c980cb1a7ad904dc5b1067e3696f1d99325c2a9111a6ce385198c7041d43e13c6b3ec95eca551672bdeb2837edd835de290ccdf9b834af5b5d8536f08853e4632de76f675056ab98549f52e10ce7e150b16c64291bf370ce0c4feceeffe1b893072daa59e372aea1320fb327826aa7e5bd8c44557327bb32ae47ba88a6a9d4198d07fcea2901d1)))
(br 70
(pk 7 18 0xf6afea67f396d0d0a932140e73b6c118d1c6b0effd2951bf3719e434a1f49d04ca25f22dbdba87b69d0a5b49877fca8f65b638395875bceae9abcb1a0e88cf8f8340697739b46ef219cd6eac84c5d0e9ec8201ada0dce05e7816634300fab7437b277da88361de689adce3234e935948cc96eab5e43a37ff33)
(br 80
(pk 8 24 0xba73d806f32e69c4eb9609b4828a398c91d0cd607097a3041ca31e191dddadf1ed74da860723832d1bb01ce88fa2a0bbcd655b379a701f2f49d148ba3231eb2b6515d9b8031b8521959918dbba4140fab6034151d8e4b03acb7429a90df9caa00e8a7817dd04e1624bb5d48e85e505510aecb1c3509d2a5d2a8a4da722480776dd258691dcec6156e81f1ba29219597e650b90d1dde159505d8c0335ad9db13a0bbe6e8391)
(br 119
(pk 0 0 0x0)
(br 90
(pk 9 29 0x1915e797eb8914ca1d4f9cdcb21390d579cb11f5b27c9aad2aecf01c33bd2705a1477a0e2b6a95915771faa469c6a858239976ca059f4665dd48c95d9cd6da7fe324ffad5c4a6bcfae52f48e1a914d3a14cbe4ff796331c5b12434c74a69d0a1aa4d7283674c683fe4273d44ab6da65e93e6d214d55e73429940e3e96c88535b3f422b6a64d3cbae2f269afcbbea32ff92f040e86f60938e0f3e5ba97909833de91c5b43e9d198ec549d837bdc713e423fcc99e4fbb887c2f06f3aa2787e3222ef5c0d3a241f538d5243e828ed99198de0feec76ef678ad06861731ffc16470d7b0644905a0c2fd9885049456d5cf549143a5b97b23b48a4c3f41cf05cccc7b27324c1d0a0ca3845ec9323ad8329e5dd5444765517124668341318ef6ae39effd744116c0613b9791c85977feea3f2a4f0922654ac8fac3afa6683373b37f9cc661969a0dde2217e1)
(pk 8 26 0x2bc8e452edf0cc0f04bbc280f0c82d641fd298065d8ed5dcefd2f5a6253e7cc57524cbc8fbbc5aaf0f9f7ca1a74a1c7e653ff0c52233a3873d5ad26b94bb3b34e337fa090d928b4af973fede5354ad80ba0bfec701c7f264fd50576323905ca5caaaf395b0c9aac70b2990c8a5e852ba74d253ab6c960b414b87d6342b7c66ff221cc8ab345aa929847fdd5be33ed5d1ac3307370edd49f358fcba6fc7f82d2e66caacae3a18bbbbfe9266e533c55ee4ab648fcf0bbdd96ffc07c164fb1ca672470a4453c396c615ff2ab0d9d0a97e830bbbcaace6662db226b6fbf4b6e74bdd962c655990b9c9ff04ffb7a394349fd4a61174c3058fe1d82c2eff0a48f414067fd97b)))))))))
(br 96
(br 140
(br 111
(pk 8 26 0x2eddb4ab5f3ec68394d199b12d0b5e2f6b5c2362f49206eef7cdf153aeaf25dd9d896a91f4496fa14dc5dfd72624d2dbe2486d90a4b5ebac4b3ec348863d263f7f2c14872b57639afae56f8ee21cce1d3ec339de1a43bec745f22347871a3829527ed9c60dfc23707492eda257816ef1d630d7221905875de7b33693417a7c71de1b48dc20f25221abbbf4379ed83e7781f1250506659343237f33ec2262af47e2498d2436dfcae11b2b32a2590e381bf422944eed5149f9074eb4eafac531b85233584de61b25b1d26edd586eed4f)
(br 113
(pk 9 28 0xef2f845a4e7d5fe46747cefa934ec5ab239b48f821cfb9722beb1c8fde1b25c23448e7e33c3047d72a8e50d90e8fe83f87da1fb2c3f1a7bcef5ae9ac4dfa0c7f5f8d70ad12fc85072e333696aef41f5769965604c8fe7af3aeed8265ce36b5f8d7235a56b7e12435733a215d58d71ca6fcb76ed19ccb346af5317efd6b90a395da1b08b2e473ee8bb4fd281fc37ae330fd7e7db6a2b56c67ab8544b5d94c89f8ceaf0eccdfa414ef093d55a21cc72e4be1cfe51d6b2d59675d5bb6463c8378a6593e5f3f1d9b5d4d66341d9218cb2f43f5fabc8e33a0c439ad8e443fa23efbccc778c78924467232bcd7fa0dad467418ccac2492e66c6088d8ce835f4266d638ccc62b7e8bf597eb5ce87e1fc3edfac0754e1b3f5d86f199b45fa3ea22f5d8f48beb0d6450d066ddf1afaa69de1b2465e8a86ca3defd2ab60fa0c84d6b510e9a18be7f3f37e3336b29647f41ad4de8bf863b328cddb042f391506cef0d8756721f2f58e66c62ff51157e423f23d6251b222bbd06afa90b)
(br 90
(pk 6 32 0x8772ef228583cd9a3e65252fc563f124d1b0e82a09cdfa42bba194e5c05f9d720fd9873c999a37daa4497eb855e828fd7a83278dc63c8eed)
(br 115
(pk 8 23 0x3964f9fa46733963a737ec4562f3937ecb5aa0dd51f77909ac374bb34438ecd8f9323e227031e65d7ab6c2f48c28a9519adc2131251c21d3f5c3f125341f9d25ad83ecab79419bf24bd5d5e57d9270363735eb996273a5941124c348dd5e27de68496fc4782953870fd3477da4bbbcb1df4193ea909937498ecbe8db1c84c64d0c95e4e662a4d324bedad870de3b2f4cb0dc4fb2cc632113309fb4331b084921d791169ad5ae973f9d)
(pk 9 31 0xdc2c136c6d632fc2ccc65b5c937d1b46f04e36b7d88f908d320d18e8b1e03e66375ca0f1f9e9d6dab436d5bd561b60758eea42160cc75ac328f8ada6658fc87c4e5faee9321c3331c30742e7298d2559afabb8ee3f79cb86c0b0e57ab92ae07e587507d050c7030db0c60d8588f97aba992ec926b436d1b9e43ca93c63dda4754801f1dccc8eea0f54858c7a0d6a339a4f57077f2164ac391c49548fc3bc493b9b4eb39f5e9108b488a2c21676b5a3e4ab1528e947f34afd07ae2fc8e9e2106eee79f1368598fe3c4891d7769b7e55a8c7f787f69114950463cd2565c0eb3411f348f784dda1a1b517c9a63776ddc7f3156a5a9dcbe7e359de771fca3698fdd5c946b825dd1e23a10fe0f5c9a567f2bcaa425d47e4fc9a0b76a3ecb3343b47650df84c959b63b21f5deb88717d9adf3e275dcbbeda66b8e9c21cac7e05a387ecb02ec42a3424f693d8c199b52e4776eb86c6726c3df)))))
(br 105
(br 111
(pk 7 20 0x3ba3e79d792d4468cec0e51d58366e1f93436df25bb84b13dde4dcc99bb92ceb5dbf55e197f5598ca97b3b5776a88dd3ca23d82c1c6ed749dbc0d93d7aa2238e1cc1d774298dae553b25a8863d3e0955f5a46df25b1c2b5986c2bb5c74273df9)
(br 143
(pk 5 21 0x2d5598d8aa991ba89d63347dd463c761daaaf89e5dd5821def8392cd615470ff2e8579)
(br 103
(pk 7 22 0x154934fb6c0e8f935d5db2fdfa7e8360eed2ff92f635c8c289f11f1f34cd216a91cd184950f1e4fe8892c775f5da974299c3d93e7e1fbb4661db6c7baa63f09d64b19e889f371140fbe7e98edfd70994f9346e33b580e4d13489e884449ccd6fac49e27cfd8c76ad508c80f6f)
(pk 9 25 0xcd7b2ec5f0b5de3bb46703bd97654831f8ce4b471b9afbe74b580e3266912ecf75e58f89e36f24e09ae9f2b07e47226fdda3327b7cd61b3ac546b429176ac4964f789f8c7a4c8e2a5875cfad7e17a8ed585688bd264b1fa149e1622d78644582b7b1897f4a20e93935f119867138c745772eb78178e22a7ca2b2e65c5c95576bb633da8f7fa2c6cafc78a89291e5c97e48c624476bd71b337f20dfcb90644e0c838572558a77b0d935e225c4e8a370ae853f0be7e3376b35cb366af349659a933486fb7e44ffe8beedb59db727a2ecbb2a22a2424f31d15be2299c2b9a15dbc1cdf372388ad62786ebc934a3581bd766b1c8b189a0b578458d169269504df475a8dc5ee4cd972a4bf557dbb615c844efd16172635134615f24af4a4735a5c74a2288aeb9084f632e370dfb6fd2b35f866b5730174436d5bb6fd2fc96e135b92bd18cbf578cc32510b35d531c363f0e908c66619b99ab375befaedf2132ed3913edf2fbc5645ee59faa9a4d67a77))))
(br 125
(br 91
(br 134
(pk 9 26 0x6f91b511dbe3f27ce58ed642478d6161fc4f858573577ab113aec5e7266111ecfda30fca675c7cf37d9b61b9f88fbb0ff3c3fd513e5e3d8afe4f1af218cc4e4f8fd6477120bd7645e2e90d23ce5de346b5ad0c7eaaa55c9f32c77bb05bbdac1bb26f9f87712af0ad623f23ce45eb2f60bfac3630bc55e276a76a9b48e1a1b3ac55edcb1c660ecbc2cb53f428cb4f85e72e61faae4e96b76f10d2ae39731995216357df1f7764fb4d1e5a946ef4293e9d3f88b46067d91578684bf7a8ea0e4fa15fa7b861c8fc7f3468536ef90323a886abcdc1fabc8e0b2243e4e031963577784e31fcdf0691589ac870fa7e5da3d26b237ff9f043efec7835b43ebbd623fbd84436373685728c2c21c3305bbd547e703631e07766d0fef603e1afdc73eba21fabc779e515d8906f9ff)
(br 124
(pk 7 25 0x33429cefad5d54535289f8031fbd83bba80d6546ec3f2f0ac9d9e3463f1791d54ea670c0b198dc37c8f6018debc870606f0cdc9bba892d600f923dbc8df8d57a15be3fff19aec2b9b40e3b95721f6380c47bba18bc7f22a159e2725cac65f92125c7b1b621ce5442c7be48fc5d8ae856fff95)
(br 111
(pk 4 12 0x55b6c063b0d79ae51b58dbef4ec77e88751)
(br 94
(pk 9 34 0x2bb1836518df738e3f019cc6aeb123dc95bd66ec318ccefd32ab724330b019cdd4019fc1a0d47b2f6179de2bcfca6f96ba67375738c8eb895736776030d37d1e77afc5fd8977c92105ac95ab6db1e5376de068fbc42b9fd2acfb2d6ef9658c19763e9cf61bea1d3bbd1fb9231dde466aacc164791f6d632ed53be4ec18f7cb4998e3d9531e6ae93982d65e6e491ebf1eede5d3a390a29606b29a88907be239fd2656b4a3e53178da21c572b09571f0874700cf4a27737c2306e58f4438bcdf0194c6daa751118f92b26b507ddf765129a108747cd16a4728d5afadd5066b0aef79e5d9ac377711c7b01b9251c70570d631af3dcb1fc3106ea5323bd8c73580eecaade21fe7aee3bfe831a28e41603239cfb96f6cf1dd77af0061eccc563ba1b0f8f421fa955dc844db3f0d6c788ea60db1b594988ec6cd1215724d6df5bdf6ef58e6f9ff9)
(pk 9 31 0x18db55a0187d13879fa0faedfaaaface4e69a4903226390bddf4239a8e13bac35c31e8e061b79e551b4ed7d2586ff571b59ead66e1c1e9103e3d8b6c92bb61c548f68459a2718550a43836fec4737044060b433dbf3ee492c2067a86bb5b6fac7767ab4968e6da908ef65791089e88763d32679ee8a4c18d26e941beb1bbeb8407de6114fbf5f63b5bd8e6b10eed5167998e4806b210e446bed474982af6cfa22880ede337d895dc2a1b8f3e85a92589d6bacd265ca93a64be887639a3499e9d061354b680305a0c6d872ecbb27c061a479082dbf2a0c41a38d96b774335d5255bec67be0892c6db1e4f89d0cc6df0960f89221d8ecf513f0031abb964fa4d7611835dc4e5d9586f1b0fb851fc9ef95a7676ff401bd8cd22243f089eadb678037b0728f67030066e21d4caee2b63d7a8838d61b77bf46b6d1d8dcaaf10d858773324f0ee49c9a23d39ff9)))))
(br 77
(br 111
(pk 7 22 0x7da74eb0a9b829a91b71cdf3f6347cb08ece69d79bb61f80cdfe587033718ee9c75bcd5a14b9f2b4b6c538e443f31c523731bcec80363853260a433df2f5da21ede09bb9fa6d099ec6e9e57ac0cbe3b892018c6018a4fb3f5dd6f638299d72d728de88ed5c1563ac8877240378d24cd857b944c914f6da6f42b447e3a2f544238e336faee12ed5bd26374b)
(pk 9 33 0xeabb86d874f647ac5063570ccac149392c69aefbe36dafd579bfe4bf17fc9074555e27348872fc5682853546d12ed3357772d5e5fb921da916d9b41541b6adb7b72d8c07d875688b521ecafe9e256123eca8459d018a46923ef7d46d3b857771eedf2e18de4f6d6b7aee1473ab53acd1b1c961376c6aea92f53557bf43a030947074d9a3eea451384aee115ec9564b5bce51f751dd8cbfa200c1c1201bce79be69790a4e49ea937eee5f89c0eaf15c98df01b985455c77b0e9da63d264b039b1e24fcd30563ad6a235741bf55ee4b3c2b9e4fcdc7d78ebb8ddc9b20c6e7c77ef20ad6e718f1f2df418acfc73e32af96ef4d456127f6a72df69f0e7d8c52359c86f343bf6d5e3ef7c7e47a6a33754199ad9a3eaf7b17d3b8d63b887df512e2f6afc714c8aaf0b334bbc573c8bdba7418ccf64f9a7925683877bd961793923ae9ca9de2b8eeedbeb7259ae93a86cdff1c725cfcbd5f8ef22ef9edcce59eddb724e7c292fce6af2281ec9f67b2f9a45ee91dce7dd248eef638fcfb1b5a80c24bcbb6837255e15cd2019b91))
(br 98
(pk 8 25 0x37c34a586a7cdfbbfe7c5ecd7e94c6aef2e473044544df1e85f863d31e425168dcb6558d5c5678f940cbba18523b1abbc866112b7941347b1e75cab51ef37cdf00d45f6a34f06c9a80ebcdf7e8f5e6d4f12ee4780f3d063f95eae153376866290f46806e57721f590777936abd1f7ebb4df8f49ee5eae23f60dc3b58071b2799b7e88b14a603889586abd1f799b300c9647e48d8f1e9ea44972416018da88cde6f2088ee6bd8f14ff87a2a618ee8f92ca6df6c79b1f3b26794d474df21cb6c79f0737cfa507ec9be07fb18f3b50c9eb6c3d3b94cc3e0f4c9fe86290eef28f94dbe21c96e5a99220ed13f)
(br 84
(pk 9 29 0xdf0e48a68c81b6b6718faaf7eb355a663d30f9f97a768fc92148bff209473fc7fc909e3f861231eaccd25347d0a27578f5776383bbd6f5dd8e22bc963c83598fa39856d7eb3407c7ead3928eaf18f11dd56a42af7e8fc4ebd058f6d7247ff6239e80314bb43b9a5fa9ab96630ebaa5d0d06af13bfd3c4f1e83856864f7f9feda13e18391f05806ff3363d1df7cdfcd13fc9a9006072a77c7aff3913fec7efd1236147522b410fbc957bcbfcff5af5259d57a972faff42b68fcd18cc6f00b1bf222ff93c549f9e836290fdc907b2159f9972b336ef904d29e6fafcdf8337d1d5e6f891e60b196a0316a454192c84342467bef3da059b4bf0700627366128fa0d5e51ac915fa47793d36719e5b5a63d34cfdda6ce3071f46d1213669db478621b7c24d1bbd770d47db55e5670bfe5ca477d86b347031d93d4cb4c0e6cc36dda63791384a5c53541eab58e120347d70319bec120eaf7561cbf11d8c12565dd0e09f612456fb63e5c0ef3b0443a1bede3e404b9cb8575e7e1f87e0bf2293cf246d37c29c71f9dababdfafb18f56ff95)
(pk 7 22 0x54cb8299761f3f6689c8906274f07eef2fd5a21ff080f89622a3ef63b82d7d3b09e7e9f0f424f90a508aa7e61f5f60a03e0b1d8de7d852da3fcfc745524bbc37b3c9ea28e4e84905c8dd60746954fc4c1fbeb24b599ef2b14e82dd242cddecab7897eff1e98ccc226d1fe76bed5115ac82c611475789cb10b18d7e4b91c9e8f9ee388f77)))))
(br 115
(br 98
(pk 7 23 0x6b2dd564eb19889fad6197795e1a0e0df9566b90d22af84d7bd3a7e6b1fdf76203a8f98ab80657e7ba86c8a1c0c6b9803075d46b3607725658cb737dac9ac44fddfe41aba747d3c79f9d3006072ae658eee5a3e82ac436dedf0ee1974cb58e4063b1123b0e0cd130e4f1b4f88e076f86957065c9de45d5e6f28431e3fff)
(br 111
(pk 5 13 0x128d1549bb5540323e9e0d4b5e3331c3b444fb032c837563f3361d49b46639291)
(pk 9 28 0x9302bab0dfd98d549e513f2f91c56435e778cccda4ec8593f77914dfd7a3e86df1a19b58336f41abd2329b1c54eb0d88f356ac241dc9f522715318e07f6550d9987f0e4d440c9fd910e75ad3e5899644a210f26ed7db1d870fdab19726ed1935926543f23e459358adf6cb5881b593fe589f019cb2272f1cba74f3c97dbf13e27229cc360188ac74c9369aa88ad5cbef0eef3be0aebc12541c937d9cc7327517793444031a569db444507550d434c8df434fa5c49b9f25ad101ccc829be8ae639499d89f11d64dffbf2595f15938933cfbb4c3fb1e5eb1d9a6fddea2fb1a27a18ac07606162d31df38cf29a8fe83ed97c36331598d1f28a6d903806699513fb5ec1b3d8746ae1211af6acdfcf37d1c2b8f72e06ec8fee969bbd8719a4f961f67fcb552aecf0cd101ced0d9f8ab2632841256a3a893815c8f6c473c65c845eb57783f63a386a0a3b7d88d119f90cb3defa3eef5963a0c3466d6946b153d8032257838d69e35d901f1cef00e88cb17e990f508f0c477973754b812e663d5993a94eb44f6430cf2c93331c848686d45e4f7f63a88e255999b93018e53d1ffd)))
(br 100
(br 175
(pk 7 19 0x588bd31915493d76e59fb141bc97d8d792536a397fdded37b2a867ff822fb928fa0887279ed3e31bfc2c0b6988a10fe19557617f762b31e930717ad592a5c87c113f637f9d744ff3d9fe441bb13feed2677a3976564a7de9a182c84220e291088ed35aaa43282073f3ad0dfeea3bcf0ac7b0b4167a189c7582e898c63ff3302c0ea377)
(pk 9 32 0x2ec5dccd5f298d92e089c6d2b01c698b05212a6bcbb21cbba24f6f977148dbfa581c311155de826b39212fc5f6fca77622af25b7dec00dec158fdec520e51106806aa2c788711ff27286feee8e792c07cd2ec0e4fa3e8621c46a443e4227faee2c2aa034d2541f6ac7e0e277ebcbf3e0e55323611df3fd3c32cbbff31e1909c6f275a88526b0f67622f2a24f25b34eb0db21db7ec0c0fc8da9f5bc3ffcb9dddab0d579ffd47e865dd3ce17fa991f9cbc86b7dda8fc17e99f9a0d8a64c396507393bb00c96b11f8eeedff893ff0d57b35fa6b1fb57771cafc7b053d6199effdf155773c8a7fd4c9c90356b355eedbf4a97b2fcea1649f247e03e3618f3a85233867fd269e2122d19447e1b579961a49b98f6034102f7d0c3fb121afdfb2e498fb86f64f6f88bf57a49907c9d5c8fc45bec624faa19ed1c7b0874d25b0ee109bbc7e1b32c21c2b474dc903bdbabb603007e23d8d01c9c3342239dc7d852f6cf76c4e9f328a2290dc311c872ebf1ece58c0186ffaee12f44297f9968fbd93e721b672eec363bbc5771381ff4972edc95dd1c2906fff91d2f2ea8f9ce7a5dfa637fc9a5))
(br 165
(br 85
(pk 8 28 0x1b0d5698ce4ff936793eaf7e92cf62af6af5bdd21a5327ce5353fd7e0b19b7777037feeb433fc55cc0d26f57d59cb3d9f857920e27d04f67feadfa4b68c3dddb56a976d771edb44f2e417f87280ec700c56e95819a3679cb34c6337be4527dfa7b27d6618ffe3db1dd80eff3b67a1d11fe1b01f398ec0327dec899afd2eed5876df8564c1cc6e58bd35806d5a1bd81ececc6cf3aeeca8ac43a1d12ed9f2e2bffc8976074f998ef5dcf66b7eaaff8f7762b390bd8dbe3f1cc063d911ccd4520cde235e3333686b0321c11a3970f7fe73e1366dd9fe565f863229f0afbbff2fc668327d0d041ca0e3de78cdc981777b25da08fc440337)
(pk 8 23 0x590cbf39e67999bf2080c9e75bb2cb9362222ef7de58c6fb2dec0e85f6c2702c747f5a9bf2edecfe5113dd88c3b2f7cdf113d8ccdaca6f80c0bbb96233b26faef3e746586cdfcf3712fe7f50c0b114990a1ab5524f756fafc0677eee2ec556066d4190efb2904dc34e4c324d3e49feabcbb82c4ecf57959afec8037b17e441c31fbc373dd90e999d6de4f0ddc90868eb599d0de0a7587674294bb344eef4b577986f59d05391c8c806542bc901cf67e4313a5fc87e44828eeaf2c440e7b00ce56484c70a4fc8f5bc7b75966ee3da58bd5f8c6e5cb829cf10a7b2a3affc263f591d3fd6f4f2398e17953d91ebbb3cbff2039bddd1))
(br 170
(br 90
(pk 9 24 0x3f4e49357259e03006e4c3059c965557e8974a1d58190d7eef550cbab0b11337b3edfa3312c32f4bf0721b3c44ce00cdc1be7ddc15c5319cbb99a51bf912e45559e822501bc8ded465724166cd0afd1dd1f2fc3aeac73188897fb7baf07d3b18c0d1d4a22b17b1eff467797997a3dc284a29c71b8bdbb8effe12f92b363ff9c9abbb8dc45a31a4d5ccd8f68198c8eb9529fee6275dc0ead47c63c6742bf55e8222f256256396305038c78744e0a7fd0aaf4126d8898cbd3f33463220ae6ab114d7eb7bb5cb7b0af3c633389c77b189fc844ee39bc9effc588c77d7ff927c85fad18030037b2b1efc908eefd34d94235e0a7b504f24e1925f3cd58ee27117983aee0cf8a65b4c7b24aeee5fffd92e65ac47719cbf15bb4d227473963972ec6693989c7b149c91d0af3c0e68c4abff4a3b4cbfb7247e8f1467794cc6e4908bdec1d3da5dccf172bb91d9fd41d37bb)
(pk 8 20 0x4297d7d9fe7326aa18fdf0713e93cf4b82b9363052edbfcbf039b5ec4bc997f52fd1106686292fc56068a5e6338fbfe0cde9de286ff631b46314a1a28a97b1f8dac70a7fdca3dabf56117fd66df0597eaf72d3517b0ef6cf78bb62b97499ff771edfef15dc0e73fa94634baeecf6acda5fb96fd1acc6519cdfa3280dec3d8cee583b1c447b018458c4e36ef80ffa03c9ff9be657e806551f83829ff13c1bb3cca6724f8bb22c6825ddffbe49c37e872c72e67eada301c16659ad521aaf251137))
(pk 7 28 0x1cbf28692a722aa8ffdabc94df97eeae482decd3cf2a83afa2abd9d963063967e7bff1ed1c3cf2c167eaf41678ec0e731301c9f332c5f6198382d092e3bdec29fb7580a7fcc6cd0399b3c0bf219a7c9caeae423d93ee9212f60a248e75497fb20afb0997ab13f23e396a1dbbb820f771624ffb7f8fc743dfd8f67e4f0ac82af7fdab3adc903874689e3f37))))))))
(br 84
(br 141
(br 112
(br 137
(pk 8 29 0x21a39a50a3b8b1e01b5df66484e33f1d88f5abb0938e298b31be7c0f5574ec397a36114fc3601eac6916da386c2cde496af10e5f8612bb2bd4cd70188fbf729dad607a3e55a2df1f94c24d63baeea434a5596f83c49acd041211c6c47aad58496b6920f06fbc6b8dd88ecdabbb30bd3f7db24d61cdf6949b66f4764ded28d7923669351bddeeccd61b5789cbe47e906df6eb1f6378f0d3c6ba51a28a7a75233586d4cab44a0ab4f6b9f95a53850fc9eb11a5509c6ddf8e11dcb53f2d589a93ac92d66c65119355766b3304adc0f2e8fd8e4211574bd39f2f859ab33988716f521d7935ab6d48f0d9a4af8fbbc348624032980327412b)
(pk 9 31 0xbd25b9b494c4a033f10e6339f28d5f575c563e8379a0783bcb568f8f21abeb718cd22b00da60b7f94d72b5d2e24690dae88f2bc684892ecdda0f250921fd78875da5d4e3d7668b775d104f1a652283c2b4b5e59ef1a75cd71d5da38551bd72e836db2ddf75a1ded14f17497c81c27b0feb91c32c91a60c3198694716a9e4308f0d3d7653411b00dfe55f23fd747c6b99200e0d59735cfaf573bd1faed62afc3a83e324cc43b560d83957bcaa0758bfc684a790d4beb83ed5fe1253d76ef01f3ad634458a8af8bfe5deeab7c712e35ac2b516292cc96f914abe486537906de66aef0e9f81a256e515d04dd60f05f4fd3ea92e087ed62dd63f63317209044f87aed587544eb00f0fec8e5b9ac67521441f76bd76ce7ca61d18e07e1b84cd21c87ab17e5339f66c86d214514ae5c2feed943fab56a8328d28692c5fc109144cd8a1a821fdd2c50792c341beb543ff694d2fae254329a0938242ba23334b5c1ab092d7294d041e0baf0ac770934b1c355e4f2589c956e06f7686d123cb95d6d59728d8488e1e56c12dfca1))
(br 118
(pk 9 26 0x21df65d428aca70913d4669af1dc947f10a07e6a176cd2657ea2a3e079b8849c1203336114ce272a86c339f9d6ea335690633cd2389cce29e89f6d211c6edb7088e43e38bfde17865b627accd31f80c1fd523936d3575199bf566ecc3617ed3690c7e6d47c2efb370032fbab4ca30068ac776bec671244a5e2786ba72bae2fbecbaa666917145fff23e371a32bfc8e537e81ebfbb0450f66ab447730fe991ce465191e3368fd8ce181faaa9c9a51698626c2b8675599b486d731dcb0e86d1f26a9cca107caf21d60666c335523c2f9a433b87e26a5765b83f864e433703fa3facd568eeef2290887471d1f08f0c9d5990cdc54b7ba7152fb2ad10ff960f61f28e395ee7ca39a7da9c34286757849396e9e1a4a207dc221d64a29e7319c30fd1e348d9640dc376ab50607c662efe90ebcaa4384841fa95666d4296e274a1a9f0da0f47c6e1a274f99b77ba97e2bdf)
(pk 8 33 0x258da4ba3fe36ef93c6eb7217e854f21a66c96631bb697a5dfe93cd60d93dfa3fb10cba48e42676f9bd0b9d61ad8f78a6a8fbaaec2cd042b9acc62b54adcffb8abc49abfb0b712b942cd0a2b22ab5715493c0347d04bfcd147ca508a68d54de8fcd6373498c96fbf231c147d719710877212fd1f25b7d7a821e04993fee9206fb56b1c1e42cd866fa8806868fa7ccd2fc0357bbc35fa63430636d82fac964f1f97a3386ffc742f8d06fd91c6ebb4334fbd9a334bba49f21b20dc670d47c95e41a3f19de448cc371b1b6effcc6271b65c1923a4f0d47c942bbc86ffc456326db3553f61b475764f6683cc6ed47c4e3ec2ab4a622e393e4247d7154664f83c8e7321f2ff5d)))
(br 151
(br 125
(br 123
(pk 6 21 0x45df9713e8baa6a5c6d466b94d1905292f0a4b1a4fd5e4d42a7f19c4e13862f1922bba5664a4b91c9d0aaf5a9e959ff9ba412a4b6f9ba7e552a9fa7bfc48bbdf6d)
(br 186
(pk 9 26 0x21b982c7def9289c3f9572ab32d8a5f0733bb85dd24e5872397dda1ab7b1d0bd45e0fc5d53351bffb3a1fc9769ddda85e0d97dd00e66672ee5f23c36ed9b5728ff3c6fb2443aa4da13e19b552aaccd85720663a2a3e5d3874ee6fe0f9d535396393c9fb521a5117742925e886b046e9cf3c7a8fb7c4ebb3932c1dd319c8e1a9a5a319f0427fd6e84dda6d2523a584f89c6a038b3affd228fcbd5ca5310e54c325218fcbd1ebf44e691496f17ee8732e63c97c756aec1a133053c14c2886a9c1f0a4968f84e94669733814d4996535662cc861a5ea14d2a20e06f690eb1d5a87be25c9e76d667e9293efadf4e1a8aeb03229faed9de092d0add1f4671eb4c0ea36a0fe2e13cd583eed21ac247f753a5139914ce0be28bd8e3574711d44968fb14d2acebd6c82ad67a3e4114aed8e16e18b3ff15fba5b0ae5f1789c7e1cc30d9d73c5e3f61d2e94771b319c627254f19b9e530d4db044f1b3865313bbd12c1098fd8aed9fd761ca065357a5c274f5d9e9524b4728ee1aef82cdbe821a81d760ff0dd4dfa797a0b317c6a4bb789fba6fe9fe976434f36ff89)
(pk 9 22 0x135236ef91c3a5b21dd38da0e2f7689c9e2d9a56f0e932a0f8751f1384eb6507c1d9f0c16628c2e6ead66d91dc3be05268c9f0cce178cf83e15346132789e1b24837a6683e24dd0d852bd06f7d8ad1299096eb684351d32a96fb07c6fdba6368dc67ff0f5fa971f86f5dc8a4dea2ed63da9ba861a29892b6155e048cd2355d5ac7ff2286e869e39f3d5c6b1c666fd9e3d7686f25a89d83381e1bfd5986f781a14da4b4a298253c9c6e9cf9b9f87ed49a55e6e4d53c94743f4304b1f5167c36fd489d6cfa820934dfe4c9514953f589429fe378975b82049dfab87b4455f366ac76f84c24a5c4f1b8904ff8cb8269d123fec3b4b8ddbefb330dd9e83da1e2264cdd31f92df4e1a9a495c8c3e768f9ac3289cade5f2ae857691694f0cce512ee6e51821a698dbfca2dbc22fa89235dcd2ff37e4aab84d8e63a7deae39a3c1bd306ffb147da355a9c667f19f2e3d0393d0c1b27af88f1e9328b4d8fbb13c0e3d4f90466fd14f764f61f121dcc5ff27b7d0dfa264335f2beec13171cc524ea7cdc5382f9fff3736e1f9a9b1e863d28c4c94e3412a3d9ee6ef6fc5f7fb3ccec7048b707770fdb)))
(br 115
(pk 8 27 0x1473ebcca2b32dda5d93ab30e824944e0e85430c3aed3e0fbe970e6df72af27d0a651cabc9facd0ff4df2d4561bbb579b82b53ee90601fafaf6f8747e67f6ca6fd4f9576ac9e33ebe89d25657aec524a6fc2ab41bfe8d1bffb2e5b1606e4e64f8ae1977bb521766e9f6ad3562bbcbbaf514b9cdba5b434506837750ced5dab4a9875e5b15971c719b3570e7f77d9fd4df2e3d7fca254d7bfdba978f80e0edfa0ee4cb5f)
(br 179
(pk 7 23 0xdd51130dbec57d9466486fe0a9cbd09f7c53eea598ca37fd19c4a3ec756abffc03d529255c566fccb6fe6a152e09d04d7db47c492a7fcff2a34b2c2f51eab647c6f0fc296f91c0fda1d)
(pk 9 33 0xa2433ea08cd87db2096cda4e76e1497dd10f3cdc3f398dce69913e0e15a1ef89f16622a0b29ba1d23b190d07f41f4e747fc1dd7727d95ba1f858eee982aa6cda63389f8f88f86d588683828f82ccb2f9e722ac119cd2166b956cdd4721aaae29665eba48e72dd07219a6890c879ea60db9f770393826d4ae3765493e36132b16c9f1b86dba89d077c2d89d054ff41cfddb461986c326ee6d5dd07cdced5c64dd39bd0659b2e50710ed5904c9138c19ddcfb1b19c3fdd6ac3f0747ea4d3fd2f43315a254b5946aff816cf158fc0b0ff3f74dd66c978212e0d17fa5219f66e692a88ffab65e9ac6bdd01ee29e7f96cdd86c62432a091f2b346fad9a6900e7e9496376a4dd458ead2989f3c03f541bf5d9bb4964fa089e1a143a0e528fdd56f7d94970a3e257712c1a148fc361c63c868a6556682b604a389c66ed5d8750aa24b5666d416315b47febc13abd6c562aad99bfaa304535bdbe830c3e7c6eaf4296c3afaffc09ff8f8971bc1cf0fd8c415b4521aa4ab44cddf3356dd991504c399a5437a89bf542c076904a0c7c09bf46d44378d666ea3b29212dcea9765b8fff83654839adfe131fc1827cd33669435f5ff3b775f))))
(br 111
(br 122
(pk 8 30 0x2fd0e6382af28d969945bd552f4a2da2bd2da49ca1cac5f33915523b945522b19d544b6ccd2d59b477638e8a1c4e30ec28548aeef43a74dbbe37eeecd8af3ac6b5b77709d0592551948d6f5f2bfed6c5df7ddb556ad5e5b411dff4bba509f74a22f97666ddf551f63c5add16df29d6ed9945b822db184e94418fef8b6d5ab335d69537d5e271dcc633b1c3a4add0f0dfa1dabbba89be350482c6dd3469e03f1d45772ee0f6399b39bf57c274f77854359eed9b4770b8ce66d237e9f42769548bbd1375772ad3766fcf9590bbe0e20a58acdabd8f0795eb60b18e0939b3289dcda336d43a5b46652567bb7e407ddbf42e518eefb589b377bc9cfadeaf37a778d2a41d45ba6d37)
(br 118
(pk 7 23 0x4ebe34fe2a2faebf3e4a2706c6ae9c653f298ba9f7704e371c7daad69777ca3fad5854af2a8fe168977ecc2a365dd3e1bb41a2719ae9c7e45436fa8aa4cd9e834cd93c487e3eb7c9eaf069e9b916aa427742afcf8b1e4d255d39144db942bba4f768bb1557baddcdd44670f07d6ab6d)
(br 158
(pk 6 28 0x9fde89e2b3afb0986f781b85237ab892a0f9ad446b7c1e82733d3bc0d3491be275107a7b241dfcf946de2fc8d762aef0a4566b56bc887aa335b25aa4dadd)
(br 68
(pk 5 14 0x2948c58f1757ae17e7d41f198875b68f8b37efae547c57524b3247d)
(br 82
(pk 7 23 0x2ce1b2a2ecc9ef12457cafab388709d568c757138cbba91b89048586f4e9155e17706e51d37d1f2519cd7a97976ca63e98e14324682d741b157da14353a29025443654378773331853d986e66c10f555376b6c32630d1d95592ecc161bd3a85b787036b)
(br 107
(pk 6 21 0x1ecdbbb629f437ac44e9d0d318259e6e76ce647aee0f07d733b6a24ebecf72c338d6907e24770a5db0d0d9b3d707eb70a5e9ad5e09d587ebf1cb3f4a25d0e1d)
(br 70
(pk 4 11 0x21895ca8f9770f214a85688ccc61d25a87)
(br 98
(pk 8 25 0x16f12877735ade3679e9635dd8253c824e6289da4cd8e6874383fbb879ae79f097de73418c8bb67af93d43dca19b6b8b32ee1e23c4930fb9b4b4d0c3fe58a1f5e0cbb8cb3f7c19afd1314ed8576b97751bb2299977fd287b943788f3f279f42fa35dd998969866324f06689af439a50d4c6fe780fdf6950e13b59052dcb6fc1235f7c24fc0f4f1afbed21f9cfb461f3f4b05dd970f96d87ec78fa6fc9e3648c650ce1d52531de8712c26897729ac49e863e945a41e6f49cfe50e3e7cf41cd7e53ad7ccda0c1ea282536bd78965dc4943ef825bf04a9952767694e74df3d2a4d67d3be88d07e4efd32b4c1eb6d5245336b7825b327abc77dd)
(pk 9 28 0x174256f037bc5615eb8360a7ca24b4df64b09f0d8dda54998349cd18bb7eb3f5c1e246325864165f5dadea1e0e88349e2742abc521f945cd52852db7e08a2541eed9342b43bec94961a1361f48d3a6b288dedfbb9ae174e253d1f1e8fa0f679a56d0c26a41666d9eb8bc0c951f699a54383c4f77276e5507c6654e28277d5e1d3192c6c2a27a0aee21c7d19972955b289584e291525eeb83f7c966b50f598bb99209c74a952341da7181def58c638254dbc1abb9253968b7c4f5486ae87f1f0f46c2ef7c362fdbd5efcf8fa6319d6c543c779f8e61ebb9961a8f89f0abb13c87152b6bb1dcd983cd265adfbe5bcd2af251ea3e1a21eb32bc570576fc103ca9765653d7067d741149047e963246bd13f35fecb387c822e91bb61f95146734d13d28291b104a6338c9fd4f1a26a8afa9dd)))))))))
(br 101
(br 186
(br 112
(pk 8 32 0x8186a51ebadeaf34ead4f3c693645ebb229944f4322a83e692eddc5df277bf9f336668bfd75321b60b10ef2bbc76e8ac27c2b9961aa0ce7d9e1cd3e3a43175919915bbaf522ee51a7a18acb56506dd3227c776fd4887ae736f860669ccd9bf22bf4162b56706af19af821d7ca8cb6b164d3abcd29e4a6b796e8a8917d7685d3e0b32dba2b7935eb31485df7e5e3e6fa3e1d639a5bab709e9f57a5c3c10ac9d74f07b355a27dbcba8f915e4f4e2b6e8adca0cd4fa95f8522a54ee97c568fbca99ae1dc741e132159567195aba6bfdbb4d6cf5ca86af4b)
(pk 9 35 0xcd092512fde90356c35d38833cc35f0d47fd7329bf762b1dc5e5d3ddc4befa59bf728325cd4477d75caaf4d4327e25349754477acc97b2755907ede97d6bc37e8bf9b61f9598f641217f2733ac18775dcedc34b9721a7c6909b68c943b9421d2e69159b529973cdf792586b1d776b0d70c9cdde3fb7e5e19b4bf5925d2abd7640c5615b36259dc8a1a8599959b522a47efb15cf51975666fc56170ef770d3992eb974e9f1937282ccabb1dbcf2702e27519734e66c94cabb4b0eecb3cb697e636f8e8950c7754a7821d65b4de86d8c786a66cd3aa47e08b0c57aecf972529863976786063b92ae5cddd07e27d486a64ebb1c9f5caa2b21665d163cc66932abdbb0a2525f743c319fc5d2feecda9a8bd06a927d0a271dd64ca871f3c9cc96b27965336259dc164504fe86d4b0ddd548e6df34a7564775f8cf1294ba72b3ce393c1e094f8cb2fc971f0ea156e374edb9633599516aed9afd1e7de06a96390ca6b39e6fdda6582cd3897a23f275663b8b8cbaf9cc949e4fa1572a3e29))
(pk 9 26 0x347e565dbdb6696ca9187f2b7121dbbbbb494496f9e36ae8ac5b8f8962f95c18fd83d720e883c0cee4ad5f9418eabd713293cb70f19e5be2bb43a71548d3a8529a3eb11786a2b27a5cd75bdd16e6d57acbc9bf74eb94f3ba850eb18a93f93e83df5903a41c3ed9b89f76c973cdfed20c5989e83435b14c53ae363fb6b76ac219b8a94f5cd21bbb79e795bac890b7f2274326ab61d6fb28a94db5d1beb7090a5650c9ec66b96e3e3cf6cc7444f8dc3badcbf5c43c1286852d83c9e972dcc7ba13a8944a2c72e328a5064f2ee39f9db07e3ac732c2eed3694dba850b72709336c6cd05c3fcaa4bf0c6277c12ba31c8a1496e3b23fc87688c70609e892c4b27c491e1d2f96f9e1504add6c646f97eb74eac8e4cdda1493c6e4fac552cf5dc14ad8685b325355caed2992ac92fc9b49e6fb1b3d0c14998bfa93c9b99f77120dc5fe1c96d5aa42ce8775319961ab24f2db3c74632d94d8ecd4b86ee897df8f99e0b833f4b8b95dcbf0f6b))
(br 71
(pk 9 37 0x1fc3c1cdf01c5b60eb8a5569b36f952ca2a841ded9e066e01cdeecef539eba87abe07adcdf09fbe53b562a6903247a0d7653879f9cf97aad28c670777ba874bf7703256160eb180e5bee9be340f8f86ea65f9b43483d8edd6697e849aa88fa9f288d1528c7ca3dea1c7a533246eea5f319b6187a1e8e994d39b51f6b007ccb50efba9569a456c71510e148fa633247bae516b97fc8952caa19df2fd9a518cc554433c71d8b50f42a8936aa537a0cbf5e269c7739f27c7fed90c3f86433efa5198addd8a13e1efd6b9e8a22b0c76c5e596a5dc67bc1475d2b7cfd8c3433ee87e476b86ae3a14ab7cba8d376515f6ac0ea5755b9444a27f2c3d5aeabb6bd788f5783e3e796535d2c0f436b10b5de54c28d1cd614a88c79bd29dd4bebb2dcac5179191fb568f83cc6ef5ddbad72f55e16b621790d431eaecbe6b47cdabb8dca603cad4fbbbca19527aea631ade4689484cc6b3736ef8df1f86c76a21d41ddc1ef2166b8f4b747c6e0fdd0696c661b1547dba6d2ea8bc90b7a4b97)
(br 66
(pk 9 35 0x7a00fb5d43ade1e5b4a1819bd128d4d773e33a3e0b2f45bfd25b7d0aad0f54436ef0d576af5dc743d0d54cda13e25776b00e9f2db28429fa3e6b28dfaea0b19d438870d25a52fd6e0fd2e78cd15366075bc352aecca3b6295e1e6f4a6a1daefd569b58e85dd00e7a659942eb7874b725a3ea2d705b3c197eddcdc1eb587abacf3696e4b1d596532d8912c7c279e8b313e8718f61c5b47d7efd516b87a211951070dfb51ea559833749eca27dbe5d755947c6e47c52dd63abc36d70e81c2c1ea7a873b0977712d7b74d6fd0f2b04719f5dcb0d5c45bdf094f1323eb5619c526b2992c4fa26be7843d7ab40f85288e91cb1f3f26d825ae1b7521dd63b3529be212fd5679471c3a6b6ac29193686baa31ef0377b564f97d1f6b92d0a6d0d849980f090ff7c476b4a5f63abcda546b37007aa9e7b0c862ee76e19f86a6567efa3ebb0cb74b6d59aebb12250f36a89be6e35b7a4b97)
(br 115
(br 94
(pk 4 7 0x32eb31b997f4f3aedd18f51)
(pk 9 29 0x24e3652b1507396e84e35320f73030a5da21dab7ab892867e6b5100ebb5bc293362add192b3579ad2b5ce06f2239fa5d32c34a6d73f778870a4bd431550ce0632c389688d7ab0b3155acd397a8fca2c4653c61dac5213c66b30e0774e1664e212b5b0479d595551376e2df7da873f0074a7ea2fd39752f8edbfde558543fe53346ea55bed5ae238b85d47515932d7854b1e514321c86076e859995db6bf795e6b0b33298c47515b34e0f288b93947cb7ca30a13e720fa213eb6c56e86b5cba2b03b1c9251f2df0fb0a432db7c0fdf7281ebd0d87e639c8fed47625b7a74843ffb1ac688fd442367819ad395deb7d7141487aa3786b3b43caf86dd1901cac21e15be1b31e1cb2135a7d0c4e27cfa830a5be32ead70d86b74dc1583de481a870da152998578cb7434366ed1830fa7a7cbe91acbcb746435fca065bbda8e6eba9cc81950551c6ed6238d894c6c3e6fceae75b75fcab2ea1348c6e5f6f86cd77d0fa4a5f6fae5153589c6299372398f13c362a2cc6327e83e333a8190dad9fa98a25d07a3894658762b7cbebb1993d41f1b8c7b465327ab9f8c78dfbcbd28a6aea735d864076e8bc9edf1d97d7611d3c9484be72321aea703289986c63ea89))
(br 61
(pk 8 35 0x20c3cbf2e8bfaa478520eb2a1d2e6b7f29921b01e0e15cb70e77d091e5d099a4645eb28319d43a5c64ebbbca30d1f6eeeae5a3e47daed59a311d3d9a8575326182b859ad292ca27d8c9ad4c2dc8755f6b2a1cfd2e63aeb344a4932d765f8d616a0f97a6d5119aae21bf5439ac353cdc7e8392cb7592f8dd76bb93dae971d0a73bd7c1627ef839d9be0735aed5efd3692cba37650470f19dd07e6bd51ddde4b35b75599b4166513a547d76bb96e372fe7886d6070cb147f199bd2594cbe5b89cb7e781ecdb5cd72dd9f444fbb15e533f4f9940727b759e1b752fddccf0d97c0e530b13cdc6bdf368904b746b4bc336bbc3adf63)
(br 56
(pk 7 33 0x6c23d50d86774b761c1e94c62dd7a24125f86f0d8a9751f56bca1b3f7c5cbe50c4cba8eec38fa66cc60f6fa58ccda049cf2aaa3b0b310e6597e5d253186d4c53278ea87033be0d6b04e783395f227ae8c61e8f92e5c976feb8b73bade332ab206ad6693e3f96e6926aca74cb2105bad533679270d41bf41ec72797e6347d76af1bd1)
(br 51
(pk 8 28 0x275b84e1e42149929e21cdf5f875babd7ab92d0a5d03a19b5da2a0da50d28634839343c4b058fcd2ef0d28cb285d528324ac607ee832dd0e7d1d286cb799263c63df12752fa99b6a8dc14aeeaf5da14ba707779098c6edd3305baf566df324b7aa9716f9a333697a375dc7cdf13d6e0f5ca37a1c13a7bc564291581d5e0f096ea1eb8248694864a27ddcbd0f3190d7e2565994195d04b58bfd5762eedd152e97d938c35773ed5ad90ab42c56abd6dd4d20772c85fabb37a864e5dd0c5559ab4c607df128e8d25ba580fae6d17433adb74c6d71986cda4b971afbe6e2d9ac7e370eb75aea616d2a197cc61bef89e0f5b89f6f0eab4dad72b0dc96dda1e99)
(br 186
(pk 8 30 0xc6b2869e078396eb56e8c95726bbdd48455ae8f9b496211572efaead12fafbedd3f496976eabc6ea3c7c07d78603d6d655e438f8524b6329937d1c748fadcfc439a6d16dadd52872730a4b53f4286c3485ded74f5f039928cada185dde1a55cb76ba7ba8b65f77ba91e1abb4207c2a5d1fa227cd66d5799b5d9096ebb8ba787ae5fcf12ecd25f5d2a1456653183d76692f96fe442ef10e97324a66b374d6bb18dba07217d88723c652e6497ab61f90868af42956ed712f90575f44323b269a732506eab21a9aca6cd2ea52114d0361cde81dae66c9f5d9952f9e37d3ede3ca8821e8e7a529dd5fa5f6b87e194f4b8d6c635ef8c788e19dd866d120a4762787b5c4b9ef225bb96e6ea3ccaea1b0b)
(br 42
(br 194
(pk 3 4 0x19e5ba5c34ba7d7)
(br 36
(pk 8 25 0xb707a1f95dc26eac76fb5dba650d35a50aa980ea2078cf68d691975440e0dfc2ab99e25f22d9a40eabb7c1e51862565ed9ba514fb5de58c130fcd7db06359b90c94cca27627a88755ae606c72e91c4b0c4bda513316f6f13cde74b3a46678c6334466199d9959a5f6bf785be1a79ad5a124521b9d89e3a07baa8725b5de565ba3747b94cf6384dda632d81dbe330a4765d66875aeb783a1e1607866d6bd)
(pk 9 31 0x4f87adca624963193c963b51971085df6c7075ca255dc344bcb638a97dae43cf138252c25edb94a627cb874fcda13dacdc5f330374ba7bb5ac557294cda86336798c0ed7df1439b91c952e6d516bacb74b73283cedb18efc8be1fa550e13038d6b71ad3dae3bef16f0bb0e135ddbe7dd99d5d59992a29e0998a214f98c35afda6ef664de64bf94fdd564092d6b77583235a9d9ee5ba89f70303cc7962b570fc4cbf671db1c66b61bb0e1497e472c56e61cfcb1c3e13053da27d1014a99d5cbf239b59ed613053da1fd1d8f3b4bdb946b76b1c54960943ec46ecf3f1ae5c67eae78aee8f03fa8ec2c76d10394cba1a4b16e7dbb40fb3c4be5ba5f3f16f2e359b8d7438d6a1c74ef3b638a1c496b2a50e4a6615ab49fae6d1bc02464951cb7da525fcab2c3a7a7d6d6f13e0e2af21ac76792d5a21d6e095e89f59894d6eab24b2f5875677286f13f342b2e0caf8d6a63753c7e3f8695732bcb3cdc2783d6e376786ea66569996077592e6611cd624526e9d866da76ae9bb43b5e462dc864aed7528c34bedf5bca621cd2e92474f69d8b71d0a44f97368b73709f0d4a542bcf128b74b9f97fc89fae339d)))
(pk 9 30 0x24acc3c37bcb562a058d3bf41f1ad3463c1d470f32f8718f0de070d89c613556ab3c3b56c77dac8aa87324be9d2e9c0c63c561bc641b23dd38730784e195b7d86ddeb70fc2cdfa1c03dac8e3e86d6f598741bdd429d5c84296b974c95e9e5b46e5786334bb5fa9e3e92d6c191d0d4158e0eeb884a83b0a9747c5625072e9fc8de88d66b93edf47d06af3f6ee78f2636e9cf8c8273c3aad1586d5e853585203819a2fd5b0e8adba9e6d03cdee5274a1cdad66619ad6cf578928f9bbb4565f8ec366333db48e855134d299f2e35af4f3ae13851473f258ad2b560ca797a331dc36b61f41c6bdd531e40e8fba992c3ab59aaf6e98dbe9467d119141f1925997bd0a06f31d28ab56a0fd148d6c37a51c0c9a3b31b7c1e0747d43b755acd5793dde64b0e8509744bf03b7d64bea1c6429b946667cb86bc3892a26e31e6e84b689ebd0dc3)))))))))))))
(br 106
(br 134
(br 77
(pk 8 26 0x3ab1cd27dc1eb934de8ee7db2d9932ba4be69a9a095eb8a7cff6397de6eb6464ba5f6843e8b8518e9c95ae0729ccb13a0b93fd1f541a96aa66919ddb0cf5ab6c552e4bbd9671cd39d2a41c33f497cfcfb7fb5dd9afae923d62171526b1c66b2ea3b69f887da9dd514bef104ba28acad6b375ddb0fd0abd0d4819cf93a77329d2d27df91053fb27975c72cc120b93685d8c633c9e9b323c777f93e41a12f8c8fbaf32cd2339b4fbff138bc770e669af652ae47cab8e5f7ae694a0960b5a5e9f9af8e569599b04be03)
(pk 8 27 0xef2a8b87bd719d5af279ff98ce41a9f94c7b8f8631ac1035aa841a8c8067e42b15b66d366271dd1f5794c32ff038f4e5168062b863825e1f95947f64ea783dfb0399282532f94663279efa9f61e89ccdbab9150dab8f79642d54255a697b043eb9f83fe987b544e33a10c6f4ea92559a424498f8451c61ab5c0e731f9a46754c111f2f0e9cba3f25591407b89a47a12ca669585634b1903436ce34f0c6335559329744976bdbec77ff208f4dbdb14caccee822f19cda0fd4eb7ca51d471a08eb6a56669dde5db3ac6735d5aaa82edce9dffe4eaaa729d6f366d920a75d7a0c59ead3285c70d7fb63434163a74e6ea3375c568f99b4ab37a8331ec8e61ab48563b9a50c344b9ae7c7b264b24e423dd799b7e4a66597))
(br 94
(pk 9 29 0xf71c325f72c3416b89b3336d76f5a6e48bd339db578b75473e497ab8bcc37ab7afe45b8f8670f1e6bcd23d650f52834215b7979a996b83f34ac56b7b0ccd1c619c0f1f869edb63a8ef5e864a25d7018adbb5796ce062dabc2e3319d5273e5e86a2a648fd438ee5f995db13a1a99e576ed9b32980621c8a8f83c69a1d2cef12cfc551f0babc661a5df2587418bf434eabc55e754f2b2e4af8ab8e7a37a434b1e878d9bc82d1f151e9157673eaf6512d4c5e92ad6c5b018a6b6c83019952bd8d197e4b04aa116ecbb018bc3919e3fae00cf43bbd819d2d69fc7be59f64e2b5cdf77e43d3d806bd2b4fcca86547aad2cd75b1ec7e5ebc4ca6979391a1cb32fecfec820a1f56a5b6c4a67298f4be569599a4e35ed5d5def100d351eec838dcf9aeeb0fdded70cd8906e6ecca39f2a64568d15791a8e5de1af2d2795b3c97c5fd715878e05b1df6aa649af9a272f4b619390f63)
(br 80
(pk 0 0 0x0)
(br 192
(pk 5 13 0x429d414abbfdd442b67f9f9cc1ea1c55c6b0ebd)
(br 204
(br 112
(pk 5 24 0x1f583943272af555da875e7cb1cc8ac92f57766b3fdbf9437bb4667a7779921715)
(br 34
(pk 8 24 0x156b951e8ce01994c67a71f565d98924e9947bd20e335cadfe7bfb0ada4ff648560dd9f634fb39872827fed72aedd98f4e4f6acc929e1700f761ebfd8e368d766832ef5c5f99d04823d4f9774c87ae6b4ff1f4ca177aac3935a9d328f3eed806b947a494f18f653a1bdda0e50b8a9c9e9c6d8cb7baf1f631d88c61a9e732bffcfbecc9213e4909235ec7dd5727df7834adc71f46722d495e661bc56becc77654fb1768caa63eb81ca545c6db68d04242e27ebc3cd72a7be87)
(pk 9 35 0x6fc779ebfc9a4f9572c2eed3b6c7079db37fae75fd8549a4f92cbf13b93c8ffbb0b81f5c96947d9f7522539751ea74244a3ed49513e2f767dece35325b6c3e387ad192de546098225b1cfb10f9555593ab843e3bc9f2b0e1beb41e176302b52999cc031fccb4e30915a94ca3ed49525ab38d8e63bab95b3a2b5e9ceb5483a9931da35913e2ef6087c2ffe66c3a74eaeed39665f6c70cd0e2fbaea1cf63f8bc30359413aceae68d3499caa0f9929d10f8de381a99328489d6d8c7728f69662f906fcc807cd72b8e15ed0a92b97a7ecc5188a5496ccb0eed6386a1d6a94a65791f496a647a768c51fddc46cd5a7baf390fb438d0f6540379158567b39a0d3e7954eb8bc9663952fb0de54e5e47b324cb39b0e75703bedaef27d2584dd863fdd519d91eca0f9993efb2ebcb1c3de385ec8c70cfd5c83f61bc56f2438f4f7285d3b7687c2532cabcceae7ca1bc2ef2b24becc9cb4c95343b6851bb379532a1e08f5fe17639438aa7d23d0672170fb9b601b9254e3a576a997b01c546a50f5e54fd95e1f0caf27de4ccd90d410de9d198faf1dd9946af59146074fa7433f631878bee39e8e4e3bd9f673da0cd0e49)))
(pk 8 27 0x1f564be4b0d3ac5d80675fd8035ba9124346ab64fc2a429d68312467a9597919aa868f6d1ce954be8317ac4df8fec54334663258685d67a9c91d752c3b4cc631ff8540617124758d05953547ddd9ff4920a14e7a852d89c6dff43318ffede45b6483945b7f8fd0a4b32aa90e1aa313e7dbd3d3220a697b7da757d552a193d1ed7e27791250cdabb322c5d6841ca1093e86bed38d996485c7e1ae4bb1475a7b9ca18fb7de0b26806863f5661ae554fba93361e925d42e45578d7fbff0396c6a0a856a47f179bf3361c4901aef1fff867a927c7a6980c1bc9fb2a86806d7ea0782977395ccacd74e13f76ed8926cd4e5b1f4d74b0f08756b4c34b654bd8923ea0e870687f645e4d2be74be1b6737506a24653d7f2a87079d69ebd))))))
(br 141
(br 113
(pk 9 24 0xde874be4727d64b666906081ca751bb6542bd75909f3339a143c28fed6e752c8e4fb2aca3155f4d282bb275f64fb0ebe95a10aebd061513eb7da27c0f4176d5e433af32597c3695635b9049786fb31b463bc74c668ffc07aecaf5b21257fcea17c8cab03c36284c7f1500dfe63791702a07d58ac5323a53473a2fec85dae3442972382ebd122d8944fada10e96e768d13eb5713e5e8963a79f6120b2092d08c61ff5da624905860b4e52a215f86541a131aefa8160db423b25806df8031dff87642d19d7bd6a161211703feec863b25f806ff42a5de5065397c683b2b1fda6653197aaf754b8769775fb25965e468061fd7eb625a096cb50f2ddd4845434037fbbd0b8f54b2121241e1d136d6e0debe098911d7db36a39e1ced6c786f42bfdf682f21dd65f6ff2504f9258794e0a865a83e5c17a36d9b61e0bafab3ad8b634a60db4a07b36e5c8283de4e0603a6f20ac7540915ff6774db14d2b4d0dff6203eae3aec26db9953f)
(br 118
(pk 8 26 0x31c6617591f4671bff9594c3996f64a3768b1fb2aeaf3299ab7de3952da378257acaf427aee0939f69f5c46ab2f10bbb6cd298a84bf46e019b55a5e8eebb13eb882e694828469c6e7e0eb0d82676ac6ee958ae2ef06bbd7e4acd007fa19d089ea65da7c33eb8ee41271f4747ed4915043999d94949f7fbcc3cef2e9d0b5d8e5f8aa3954aa2bae6b9fbcc691d69e539da7e2a9f14e3faf07e3a4f82153b1543c66554b8e27c6e9d0dec756bb4547ef329fdc3)
(br 112
(pk 8 27 0x2b29bccb84c2e7586504ec6651a9ec709256072ce8560342a5c09c6d509d3e01908bc2bb460de12cd7d6ed346d742dca159b83de4a75e2dd8e5d07ff92956a4c71a42be8ce12ef2dd52af29cb80f85ceb23c9f1bbb44f8de0bb1cc782b733b17bfe6b836ab4e23a7b49ae4bb5cd724b964f00c95ff6a19caf5ed895e248fec3bec8f5f9652e346e3b6bd54ab6a851087bbc03e4be424e0f8e68f25fec248a75e0f21d73cd9bc85a94db06e38344be46e4783d624fbfd6e7e2106e07cfc76fb638cc0debd75c3154aa86189e7e1a430bb289e94cd0f09f5552cd751dccaaf3aca61b0a39cb8379b89f332dc3fbb3ed547eaf590fd7caa34ac1feb9280c27ecb187e4fff1d)
(pk 8 27 0x57a59f8961e25dd8ee57938fb1bde3999857b3ff1d20a24a60ea7c411d018548acd410d4a1bfff79806530e93e6e1542474b86d1f47ed5adcaaf3299a4f34224962dc5c9f778e6342bf62fab7759a76ba14ff371df9083fed5afacd2a4f9a3211e4a92f056eeaed2e848dd4615fe49f0d34bbcd992cbe8f9b56e818a93affc47974ed68950507bff1cd7788ee6d5ca4734e4b0d57d2985bceb5c96d1a6a170d2f994baff4287e3a124f92b183a415b97ad71b93e47214f00ff5ea8e892ed0aef3198ec27fc81a09d69756b1c8e4f90c3))))
(br 151
(br 112
(pk 8 25 0x7691c6e01b0d1fb44b27d705743e39becccd7ff13bf67b431dbac735f3fd0e144786af41bfdb5d523a19cb8f65f2b1cda65f3f09f33127697ab9487d2e4f1fe1c5f08e245f5d8be769e7a3b9ae47ddc97fd54834d2943f632a5ec4f88fae5f336cd57aee579ee791e539e9c327b47dd466af7692c5eef48f893b21f2f8fe1976afff4282eb7bfd770d47c7b5f2b10d7df64f9c85721f2982d763d4b8ed51947b2b2ab20675a140913a7d28dd0d5e6b8d134a74504e8abe1d83ac9ff3b31b868750c20f9a754a984d6d5877689d2e9b665a74fc7b0b16a8e08f0f5c47bb33676af34c7486c65513b34d1cb8327e2ed49371bf7b7221cd52e2b1a5bf67bed9a7da5c74c675a3ca9ae8669c2b8fc56ef27cf66b8dc7)
(br 115
(pk 8 20 0x4a72aa94ccbeaf1229c9eecca3fb639f67e1aed4eb3486bb7b2aba91cbe9d22ac0dda1a8fb34552e567dc28942e72730d751d2ec0efd76d1f0d6b9c9a375434b8de6b93b76197e8ac5da7cedeb9558378d750a6a55ec39768a699dbd4e6ef7da789e74865cba8689f45207066bbbc357615cfcd3f3370572f8be6e7ebec4e7ebb42874fda92ee5c30347cd78627d14fbc7158d4d763abd7637ff)
(pk 9 25 0xde09b7ba434a49c85c4e3f1774355cabb58e3b70f5c2a76aa17b5c259b66bd4aee0d49d8e5186f1f8fabb6afec39d719c5b666954fc11b867651728e3126ba3aed29da3995568cdf61767d03b9abd06a86e3783674339f8198e319c48ee272f4beaf4ee6d9f66ba51d63ff89475d7ff27c3a11f5c3a0b47cdf4cad0fcab4d8e5d8927cad2e1986ee6971dab437865833aed0eda7f6154a091b9a70ea1a7c4147776e913a182c8f0e97dd57715d509704df8cc0baaea416b55ecd08f4a3f34876ecff3b86f7711e399b97e1eb8ff2b8f9e734bc319b14cb7f9341668c9653a3e4f29909f23c69feea9cb4cab6f4a1a4f33cfcbd127d89b0c745f4aeacfb397fc14292e8f8ad940b2694eff6ace51f34625873a555f10677b6f60f7546837bbbe9f69f209ecbe1a857525a3e274bb4dc8fc3ac776a760cfb7f8247bfb23e0825cae527896de4b1fb1d0a5f7689d0c357563)))
(br 111
(br 124
(pk 7 22 0xfc34253e8fc4e542e0dff6d31168d0b75b5f0aeb8bbafa785f23dd6eed732dd81ab6bb8ae125f6d387d7b09c35fa96a9fa332cadd76965dc27657582f95730a72b625babc2b9d61eef1fa144e2ce35dd7cca0db942eccafaa0f93da683437d816974389e7b630a8fc7a27d0e0b4e96dae85530cb41f0d09bec7e4f5d943b4e0cda81c634b3687f06066c97656a96d87c1)
(pk 9 35 0x1aff635592f93599039de0e33ed64c682f20f0cd72dd890ab461252ea8ce078c8fb0719c9668eee064a9b857b30dede760f6557a3775838cbd9d0e7ea98ca64b6642e0b538dc2ecde435529d5b0bba95184d772eea85d3950a75becf61a37972aa424add0e0afaa64bb32507b32beac455729d96c1cd192c16d7793ad0b8e2f96d3a0705865d9adea1d6d8b7da37428fac7299d69e07fb354497d824a9f9524b766be84d063ac66130d732a7b477d4920f98c4faa3992b3e0a19cfc4be45bea8a1d7c7a4a09733ef968f9f85556740fd70be7e6f4dc2aab044e8d07274cc92194923317c1cc6f21fd950e85ad21496151a3f2550ef6d389e0eae65eac86d50d1ddbd95534daf4e7d9249ed5867aef655de5de5a97acb27b4cca53b15ab3eec97c7bbe8f69ab13add99cd6fef46e2559191ceee241216ba71a319528dceab433aba0d35026479ec6ed34189fb3b58c1a547a7a73f638bb090d06d92512504d3d51b8cd74e0e7994c67324349e656ad6d8dc550b52569075674520af4def13dab5950e68cb6df95e3f20b3a35fa3adecfb1f8cc32490784fe57a82b6c9496b7))
(br 71
(br 181
(pk 6 13 0x1315aa9543c8276657916f1c0fea1484b82ead5a872d93c1ef6415892bda871d8529f32bc55ef2d763209438ebca0cc67b5f95a7b53)
(br 191
(pk 7 16 0x26da097ea8958d0a20d8908c865a56ac527590594953e4ab6ac824e5b757991c7d3ac1cbb8ab052a75ae3d2d98c9e7632dcbd316ce58c886d7638285f2551fbede54c252afb1d8cc2937)
(br 196
(pk 7 22 0x27d3c294342bb29c0f5f1da0cb739b14643b822fb289f1ef903c7a5b6318e95ec191ebca984a9b6c72f4a634253396eccade1a4713ef66321a8dd41abe0e86a47346854ba12ed4c1be442b63daa417941bc5d58a4f1e9ec419fb197ca647d7)
(br 201
(pk 7 26 0x4b543791f05770793dab76954cceb07128fc1e4f7b069b905463dd0e41f2d32d8f437a0f82d31eab49e593f12d0e2cd57b420cbc9650f2c72d2c7c7bea1b906875316db0865d44bcb63)
(br 211
(pk 7 22 0x955424a786af328cb641ed89e6e215f896874b85b2b0edd89f5b8869ebe211a41630c7046e5bf225e580fd44a55b20f2addb4dd484bf50e5f1dcb64f72de5ec827b530b6bb2fcc697415e41d7b2f4fd0a53d7)
(br 216
(pk 7 20 0x1ec0f832ebba144a0e63a7ba84f42bb8a8add4f6b63f194253d54102eb6b732b56410f2096e663b20bd8542f4380fd62d10a09b894840f82630fd98181ef619a8c4a7b416396e1da1c333d7515c4b27bac372da983e7d6ca3159dab92cc77b1f482c6159eba8cceb29a175c2ed2a169ac58a5396e5f78b5ca6e5f9)
(br 226
(pk 7 32 0x825783c65644e53a0a8576ad4fbc4769aac58a6591e5b9778f8b119e5832830dd45b5f16fe64b20f934dcb29dd4bec51da0aaa4b9e97ad189f256316608d1e6a90cf54c215b038ecc7ae27dcb47d5a1a2cd5752f975dab12a838ff05e4b6537b)
(br 107
(pk 6 24 0x65b158e0f2f97a470a476d327c84f63d6b87ad762b85a63398d5a5ea192cfc26555b0efb44a662dee578904dd0a53)
(br 56
(pk 5 17 0x396ea8663aa130d4d265150cc157b5c4e371eaee418dc35767590ba8cc76b653)
(pk 9 28 0x57550534e7ebb5d3869ea8fcbd0f2e9ccc8387e507369049f62b96bb2f93c74eb16fab752598c832ea1c3f591d81c7d76dab5d99a1ed3328f4564f7b043558a4b31aeceb15a5dcb2d5c656c3f413f0798c973d42b965f259047e3a75badaa872092d6f1dc7e5fa8769b96ea1ab7107056ae270f6c896eef10b7789f89e330c1d1d9d6854bade2b435bb492a876149a74b80e5b8e92e096c2d9f9526a6bc1632aa785faa1fa9c6415a53d20a5cb733e7187e824b372aa87287738c654c53b1c01f4f0a58756a13ad4389eb71503941e5bc101f065c255b16c1d2ea1c4a5f4152eb735ca8dc34c78212fd8faad39b56a1cb62dc35957bd9deaf4fcc72ef554c415b9dab94d763d2d99fab98e55038a9f96e3d13c7aed2aa11519b9682415ab8c8b70a0c9f69f372582b0ae865e9fbd80e19ad3ac83e656a0cb9054ea412d52dc1de2652998ceda1cc75b1397c7a371097c5baa27c363a871283a5cb731a08c803fdd50c9520864491e8ed6ae758947f33755185b0e90aec9e1c682a5074f59a851b97a3b3965542a1d761f9b9dab741192db2ee42324150b0407c131e1fb246e4176cc97d96cd38fad58dea41c07f3287533aee5))))))))))
(br 101
(pk 9 35 0x148bf33ab41c2a4950e850e82599c6a1d76adc655dc579e2dec8caf613995df8e0ae07057636694c9612cc6fdcd1d057972cab52e56856b8b26f65d6e0c764caf6fd29b5e3e5d99c4a637e8789c4b34e1dcf1dac62934a158e2ab490785c1d764fab310eb7909cb5dde1c6ed94dfa68d9a1492c4e12971a85bdd8cbef679a73683fb193e655e7d729b49636b4e3bb25f89f4a478c61e856bf9176657eac0cda0be68692a99150707da799c541cda4a2715a7c3399ba829f312a8d2e68ca64b07bcddea8974ab2650a49709f67894a6f572852652792eb707183a16a8327349e9d778876ad28e894f7d4a614cec439a35b6d592d2e1d1a965624d23d8d43c3074965b81cdc1ce390c52bb93e39a3cbbe29557cef27c5fbbafcaa15c1b7a0e334e1e0fec83c741de604f6d4c0edcaf323c560f768525321f373ac9697029b2d59744eed12b560e6ad7777334741c0e19b91f9e3a49ca1cb92ff58ac8f0a4a685633c8755a4b678cbaaed13955a0c8f2797e8503adc647b27ab50a14ba9bd0d4be338ed19baddc1d8e530752c072733c4b84aad199f2e32eac37fd0dfc966872c56e4e80f65e4c6b17577afcf25bb1c7e975bc843caa8f0b)
(pk 9 34 0x1646712491e7cb6158ce594d40ef14ebb73d438a9cb67ad834f4f2bba3e2a1e8e3bdec342b4f7e82c0ecf1d1651d3a23a107b96a1df64f3cadb5e181d7b7e956ed6286f22d8d970f43db27577e94d357d892f28f82d9e33a75521eeacb8a43dadc29551547ce7d0cb61d5db18d39096e5b20f96d705ab59e150725d6d8a71c1a1edc59e533734c34e950a0c4a1ef1778adf2766d138c785c7b58e834734eb2ad36d895581c1ded3fdac8fd8e9f27c247fcb2ab39bf4d27586f6a72c7707bb49ba627f3ccb41bc528778a5397c253baaf33d2d57a555acb8cfb534bc50a3b7e8e8094f96a84f59ea616f4ff78fd62736386f65da0b4183c67210d4771325bd795e42b179c309755de555b3acaadcdec750e3769a0c1e1a9bf78bcd8a215382cbee450e161daeca69e5fbb81df926e7bcca65f4316a95087b62835dc52278c3a16397c4f863b2582cbba94bad95576fd37a0b2f9581f712bc0e8505a5d4d7e27df67582c1ea1cbe8f16c3ad3d3ea1d8efb198a83bcb2beec2923d0a2b4309f5523d1d6e97796319))))))))))
(br 186
(br 102
(br 105
(br 171
(pk 8 24 0x15eab253895c9fee622ef96f437f9288b9dbec3e12456ce6bbb8fc2fca834d9fabfb531d065c556bb97cdfa6a2f69aec2e3f4182ce7d22de1d5f903429153e410757fc8beb7a117ef2c61781c4e4102ff5bc16f3ba0e71c5e3f24bfd717931a0b742e97010ea3c2a1d41ba4af3e1180aed042b5f52a2ff2fba4662a73253f4e618476f2bce71d7131897c83a4a63114f8e41c29e1adfba63bc9e5364f9f2adeef4257705a1f398fda012f3a51ef33b)
(pk 9 35 0x3da090ffce4a9749e112d4b7fe07699f9fe16ba71ffd42363b14ba637493e720bb7ac9d5feb7b59fe3a595ddfe0be71ac8a8284ff1ecb78762e9e977980b9c7139d6a4d72b29b16d3e7fbb5acff1d146bc2e9ee0a9b39739f835822ff489b427f9fe7f7724d9a5d08a383876b535b9d9aaf1feba132fafca099f9f2a5c38bd835724f9bfd2438e6f85c7e73bdbfd8e0c5dd7dd51e27c22ffa21d2505b7de6b79acc62d5367f73f8944121d3667b23fffca599fe2f137d45d638a9b33e903324670db5493ce6f108d9b444f47bcc2e093f17b0a63944fe4ccd0edec7723c673573aef8c75391eb666cbc33f4677fa142e9749a46b578846df2796c2a7e47bcec0c54c34b07effa2ea5f58192c74072d91e3fa111e7b63f09a63daebcc5d3f97e170589ccdaedfa02432e97c04760e26f7c2f4a1d15ba71d4a8bd5e0b78955ad494b615ff2f90b58a2bf825c5ffe792dd))
(br 100
(br 165
(pk 7 23 0x3fce5ac7e13ff6199b179925d0ff1b7fa34194fad8a666b8aa43fe4b9c72b8b9c9f73678effff22227cd6ea3b0a6c8bf420a6d64f7256c14ffaca1bd8b653753910917389d9eff07)
(br 190
(pk 8 34 0x193f4a533966b925d052c97fc8ebced993927846ef5647e1d85a7f2bd389e63cea710d0db32c9631668a6cf0d1786dbfc58f66b4e1490d92525c34c9d42942e739dc96d16e0c33d36e454176f414726597465b4e1b66d11f9c322b7030dbfecf76967ef2ab2060b1ccec2bd4cf77ef8818d0ab90fe0c84ffb793cc612951f86adeb6178ed65c2c386909b56fdd39c0bbe806537fade3b14c98cc5a8ed36e4b4cef2a42731f99214b07d05f3)
(pk 9 34 0xbf558cb09b65a39922f82a1c9889f9558f3e5b359c92db3c5c474b85e0c72593f4f87383e667f88d9920a08fcf4c87cf3ea9182cea3f190640e5b4226856d642f2df4998c0e4fafc5b67a3c4bbad937d96dd1a1994c32a933eec967b48ede4196f65bfc66d317b9c445200c829d4bf3d9de80d7123c6599a0b2ea37d129f43e8a414910fb4c8eab20b7d0a7fca6429e704b7d7214859ab4e6f2df3d94c148b81d715d3a0a22e7472ce4da0a28efa0a46436d9978a6f1de1b6472ee5def92124cb0b92e65df4fc4add1f83297336b8b373c19171786d9bad6bb73b92796d6f8f37d77aa21a3fff2d49f216e9cff287ec632c1e4ca83da6cc6b2191efa5e20b5ce55ba7253e2eca903cf13562ace55deba936e125bb5c846148693c5e833b1d45eb57891e3b6f9263b6d3fc64169b3192eff57ad80e1779b23c8ce78cbdd2bc695b6f3911eea0b28ce642dbc3f151cf539abc641d97f24473947de59f0d28769311d6cf63f06774d3a78324411eb41cf64f6f89326a6ffc936d24ede124643b22cf835d)))
(br 85
(pk 9 27 0x3a93c7f2380e0407937495e7e4f836bd0dd24fbbc57269cf9201e693e639b1dd5047ee927c6a17a99fe0affd78fdde4f91ecb4b9062a9721f277c1773e99954e910558e3f0b332ddbd8f69a481f9c8290d0532caaefa648d767b2577aee86470a5ce9700c16f149b4de76f39257f53db184a3504473b29877c927aee9708956989e8f010a56c15631dc44230c9e03f38b60329aeee431c2f06ba36f986ba87ecb0cccb75749639ece4b6552e79f3d9003208db7fddb611fca64a1aa4cb62f15bc50ca36393e556bb9fe35ac2519bff2db34aade3b6384dc1ae9fef6ea6b433973aee53cf33cea75c7597eba4bbe78ae2ec57b782ba7c4315d8cbb3be2d2eade1a867cf927be5dcb9d5fef63d9f87fddb350a4fbb86b9222074339f2064524cf9f417eabc8b5edcc97591f3efd27ade6b411758e498dff319edf28eaf6072ef3d0dc8633af7a7291ec3e11a465f8fceaf76595beefe603a98a254a95131a791c44b7e39ec7e556015eb920aed615cf08b90ad4c2a7b67abc2932da63f77a0caac0624d740335b4dc9861f9c99a8bd052e8f5b5f)
(br 90
(br 165
(pk 8 37 0x5d8fd9ea327c032abbbbc352eed3e1c5eef2acd1dc9f213bf3d04db26ea4ed48550373006e43b43e0ee64960e508cbb3fc69a741c709d276f01ec92607748bd773967ae8cc951fb84231d9f2b1dd2d856f27ce485927fac8a40db2a042b977915abb70b3211ff8fd2eb2724fb18ba73bbd8c743ff1cede2f2fcbacd3921014f2745eb24244bb004addd0d9afd74a75c2119774f2ed5e7e1d82c54bf7257a989ec67ee64b52f0fd74738e31a7c27ebf925bcfdc70154b35c2c391dd2971f9fe3a724f8d0061a3f7b0bfe4a119b777cf07daf669093d8e5e915b0a85509c8fd0d675bdc247f3)
(br 160
(pk 8 24 0x3f4d80e7f89b19cf318bca9d5ecf114f5e4b2df2426ebd1c152f05aeed3590cb98cb1979ee5062da788fd23b1241de20b432f263679c92e94972213676b61fa799f771ed2e188706c38bc6814e57a618e4bdd9c3b3974e79d46849c39fecf038e06d8573e5cb6bcf92ef94b3ddc8634d399e04cf569f82f870a339950d5ddd25b278ecbd0f82b5e1ede49e5b4dc30595a7e11d0abbe4abcc722b3a093dff0625027fe78ea9bd979912c043d8bdfe31e173b2598d7d1f59a1cabb03aa445b40be789ce61a83437f9ecb656c9a149e136b68f6f)
(br 177
(pk 3 2 0x1ff8e21f4d)
(br 112
(pk 6 23 0x27752a2b31b1c75ffcf00caf55c9f0a9cbfc9b0b3b60b5562f33e184509ec9ee48feeca30728094c2e456693de2ed4314e09a6c658efd2cf517803b78cb7b395ded42a348f)
(pk 9 35 0x8b6ede481ab574eb2826fc628eafd7d74960669cbbd953ff1ceab2c65d9387938ffa52581d2a2f0b9ec684e160e3d5a6172c2ef13a5dd2634793e13626f55969ba52e6780db093e54cf7b2596528e616632cf923cb38d17b2c9e1188f32cffb20282f2632ce7b1cfc7b1ed36844b6f1fe3a5f89d394a6241f41432793791c293d92c254df2e0ea5d7719810ab3cbfba7137b18f78ef25937e7570d058bcecb03be9e6dee1cc89e01b3dc952271fbb64f8682cc6b791ef3258bdd297391a815e482d361a73e25dac98d4c86846c729d0a4b12425fcdde24a6acee108d964f2c9f9c9109dd57640d658e1492d0d2ee16691c39f508de63f3e909cbb649acafa0b69ba89d9aaf137c10fb763abd4bb4d3532c937bb487b677b2c03cf075d5e6c7749c90b3d2e04b2c64f0a7798fda6249f4c645c923c64593f1ec921abc4235d9c9ad369c87f9e5f46456647850323f2b5a69d74e24afa3e846e1548e80dbad2a851f435098cde21943e32c19e4f99c9c719e41e499ee434a9f2bcc9f5dcf62f3b07)))))
(pk 8 26 0x49826f832e72c7137f2464c997c9369d747559116d9e6581d26a488ad81d7779324daad0d576dd32d9e72b79a73e926b5432f4aac8e33e4d992da6cb95e9c7b3e91e1a6640ebea9137910b9531c52638529e1ed362fc108c445eb7c14b786f087bb575018bf03f985b31e05e786d97ed660f8e49c9ccae93c925f909c82c323885ceb053320e499fca4b84839e14c18daa90a56416475dd0ddb7e97e07e7)))))
(br 90
(br 141
(br 124
(pk 9 26 0x199594b864fcd7d328dd20ed2eaf5b4d9f7de15bd9647d1389eb6345b026b90a7e2da1010f0bcb6433f56a5d0576027b219d86a7c5b531d2b68286832bf4baec0f075f0061b4d764a03d786a384a7b23a149e6b8ce2f0aebb4b93c4f9ab61a27ee296aa4a682c911c9f0d47707fe85f94ddeb6bb13a0a33869493981c4c0d13e0f6445be9bf0bb287e01cad36af37e0b13b340b1a0cefbb20f018219c5dd48f7eadc7d9f9ec0627a19f6f6c659698b60f2566426b2585f6af0c95f552677e84d36ef3bd1a7e6fc83331671b4e301efb3f0b97df5b15fa47adcb277fe105338ee4f97e1e1597e82584aac49adcfe1f492fd13abddffe473bc061fc311e23ffeb4137ff5a761bf2b01e08d0492b00cbf0d7b095760303d7c08763205ef68fd44707cb84dbd977044ea60ad66ed0c351fb195)
(br 173
(pk 8 19 0xd5b1fbbc7f757d8eab755f41f64491510376c15e6825f950b8052c49664eab5f42f60a7e2745d3e0ac15d7ec5f8fea6414bf11e1914cafb2d889f42fc0bbd77854938e1f8ad7c656397c6bd8578f6543f4f0bc14efeb0d8a43191feee0be65f5785c6721f24d3d997d823c72b056f6d38ca34b62241608380e12455de229760f8940eba3c1fc772af3638fd9900a5d948f7797d2669adf9)
(br 103
(pk 9 33 0x19c3ddae38cc234ebedd47631c83fbd7ff0ce243ff13a6c865e60edeca96477de1501fd1af2612b304399d89ad72a3f77b0e0e0118fd224b0e2f9a84ba9ae54ba4d478fcbc9a5f8edda5d5ab4de247a0ca30ae58466ef7d6ea9d29bccb3f64a1188c1423bd96f343f398656506fb2d8b8321251e7b252685d051d8abcfc8767e899346d5d1f41711157d8d73b25a0be63f7b1e6749559c9af6f132952ba47864482f476bbe9c819159a4f63879a6a611338828133277e4f323c281f2623c9a6b91dde732929d41b323bb50b85e4d1d84df2877670673f122ef511efb0f11e690bace32b639b32118ec3b0bb06f62a9af485ec8e619ca769a0e0a08fab3217591055d154d31c7e8f20a4151f5d041c3f092b6f3c3a6c5b77934669d751dab449ebe3b18830ee9601994a6f69d788648f3a6c89b592220af300ca6f63391e5f9cca8546a5f01ca8e1e7dc9cb88f16c5b3f664921182312c19d8e6bec39e65c9a1f85da6f63989853dab5c3c2ea6c7ed36bd92cf988f2a3d83cef6c95723cbe111ab5c9b49c1411823ad13cecf6171f6764ec983f1c2a1ccbd8e495e883c75f17a7e4170e0e9f)
(pk 9 27 0x1d87377ff8f4e440313a5cb378edecc6594f82da61a543b11823a6d34b6b5664266606d75f4beed08e9b832cfe20b1745cb2596fd7d2e94c9f6b85c172cc83058ae1c2d8b69b83c70afd906322cec749c1bc564b20b96600c65f6aac174aff98d2e5b05bed6a836b94c0359ea49934fb5b7ea5c25d49b591b5e664e93b7783d0508c2e151a4f8fc1cff00bed7a7327924fcb727c0e226d2d60c02d7973efa80779114bdad78e6767dc141622d691a035367e334e8ede20b3689837bc4d8c87ef21e0673f5791dd477ae1a6fc320b1184deb8edf6ef579a69ff33a9d5bf24c69294cff3b98c31ffd789b39f780e0f2562f4bc4ad3bffdd47707a3cf20201ff25fa81d7d116d1cd7d0580ca84152e55e4cad85cda60b418649f7890fb32b57791e3b08de65b5f2f))))
(br 153
(br 152
(pk 7 25 0x7679822fbf7ed76ed2994ecf4292f93bc641dad6c257da8bf045fd709ff0ed1c832e06437fce4ba9e7da0bd95e19793d3fc7a5ba14123b995de5fba95b61066d43ad36ba6c124769b75f3033e496821e9589bd72f97e63757ff38be29)
(br 170
(br 124
(pk 8 24 0x5b9ba9b0b320c9fc9f1ea2d4d9de8b81c1c6044d9f8e74b3a666c86fdec044eea7618e0c985613ffb5c1c6056c4db3fa42fe4c94829f0d564b614f9c05364711cf48285cb59d664762dc6a4cbbff3980cb561ce632417397a4d929fcd4e4bbff578f4087fb09950a4f82cb38d16e5d65d5871f52659ce64ab2724f93803e923c4dafcc639ffc4e5b88b9b6657e98ce52e4792c10a7b09341d61)
(pk 9 30 0x533197c164fa08686a3f49ab1ef339077ffac2f15908b93b4147e0b0d4d3fc1a9ab70c75e4dcbb6108abdf6f659caf63e91574ba52bc9b1280c166907034ece601cd4b220ac28296e7316e7d4998ca30dff136560d9af50c7d4fe25c1493e3f0d1398ebde5370e2c3ae4993649fd9e93508b66af63f82caba144f672d5e3e65842b6b87ddd866ce820b7563519710bd45b76853465df984c4f6735d29672486ff8974dbae1c073beeec8b3bdec259d030c6b0896ce5fb9177673dbb64a0b2fc35b0b5d872ff907febad6ce9b06528572f9e8b2657b13bc88a140740c161a7903a0a1aa939b463d2ff489700dec7a82799c86bbdd71fde44d99ca65f027f8f5b0b0eb39fe9b135ded84a6d342b14048864ff9c00f79e47aa61257c5875c22e640cf6765caff933eeb1e5a8db7525f0eb62ce0369bccb08fef128ce56415d93f0ce3ff21f89b2b4eacd20f89c2501bcc10f40378ae52f8acd9a4c2408e70cf9590ad577789ce6f3dba406399e832e426cf409d84a035b0b3b0959ae0326935ef1efa4336a1f96efd5d96c4d4d9eddffe02c332e825f03808a43be5f9f0f9e3fc57de58434bf31bc96ed858735e4c7e1a9d2b68f))
(br 160
(pk 7 22 0x26ada3f1571fd7b611cda8b3d78fdcc733320ab529b61fb33d6c7fe7ad528dff520aaee9977da742c7aea74f6867b51a3b6c253aed9e1927ccff11dcbc039ec9f1dccab37841f6c2c39c9c4b6f116fa487c66eabe37e753b2ae539464527c0367391dde2c39e7a44d5faed9e2dafb615ae641fce2fb4289a851df4d93fc9aeaf23b915768f)
(pk 9 35 0x1aeb211c48881cb7067ae73f6b2e61dd3444bf1fcb726a5e5b0394e134ea14e251873b22e9b35c2dd9fe6e45e1328ed4b38a67f8872ff26a6d647fa6c4c352da4cf3edb613d10fe1dde1a33c96852dd939d3e5db197e3300d6717f4803f3a1434b2c6ed28dde450b86a9300fa5677f8bc521d39d9e1eb3dcee43a1a67899e4f11aff1fd9e9b2ceef78a53be6a27c9b09b2aeaf27c3a2719e0abb7341136d4e7fe29ae441d8577d90e6278713e539462ae1aff4d8443b041a2967b614d0a7b2fb28d7e6bad84d8921d038f5d25e23beb89b869270e7b15352686a4a5b6c2824db2f3f39c342c33c9b7f8921f0bac9db0e1d178c8b3a6d876c21780c9a5f93d83e1d74bbc710a4163f0ce98fb0a709ff8f5a640dd24f35849e1c5cd040e5eaf392dd36c396d26394d3cc5dde1d05ac853d4e741250ea3cb509b252dca76691d76968773c2927cc65f86d92cd7ba894bc2f668cc06d305fd5c2b5791d91c3a7a4d0fdce6482bbdc257ad8261db2ccb0ebb6991e3b5a8cd3aea2f5f))))
(br 165
(br 112
(pk 8 35 0x57ac2441613beae9c9bd58f77acd1f42a348f75b3b8506c39cf9a7239070d6f4983b7ca12ef4549263e65525bd746493cbc22230e81d434f4b85850611957429edae97072b610e94d87bed781cba1a7ecf2bc7e9d2ce5a9f8eb32118ccb241efdb783ad389fc21f926548f6649206dbd16b8576936283dfa5a9250a478bc1d3f5b9ae7e8dc735cef9363ec21245fe42de56ede4a94f1788723c4f8609cf3cec2765bde58e3f67926495d02bdddae868363b3d990ffbc9abe52dde45e119740ff86bd9ebcff22dbc7b1f8e82c3f2b4186453cf2ee8f199e92de770c4f59bc77de39ea03)
(br 105
(pk 8 22 0xa8547e0e025b87ef617ffbcb3217ac259eee15754215ae906de15750b30e1e9ec5458475e45be382dd565f5b98664fa6bb090587cc85567e23106bd743b3ae66de435bd5984c9e11a0cbcfac7382a1be8b56319608f43a1ea17221b98ce4b3e559d070474af7b699fe5e2deee63f5788b0a3c1db21ff99d56509af3a1163ae87abbb93ab1d2e11ba5e2f3392790955976de490e7971e84bc577b3a140e5b8756f0eebbf3791e862f2119)
(pk 9 31 0x39a6b6ab78558e7d2c51384d5ccbc24e289dd2d3828774f9a63200c32e4bf2a39f0b0e393fede15bfce4960282854f73cc3ac235c7a6bbdae2192a5e5bc74bfea3a577195d7896f831f83a16ffe5bfbcbf0ac31e80b6159fabc42a8f0a40374a0c4f726b8393aba3f01138bd5ffe158574b356f7ea5a473fc490e5c02af5b83ae42903fd777ffa7816ff073fd742a0b4192d2d1396e9774e38ff01b94033974b35777089d0697278525d2dccf3f8203803afedb980e8266dc34f8cf825f91e53f32620f78776f1f88c4107477fe4e97951f9c806e17897507991de5487d8ecf238744905a5f852e949ade86bb8647e556849d0ab1c04439f2bc82a26cee12dc66ede5c4745d2fcfffdd242343e5be94e19638881ccfd3198c6aac230462937e0b01d7e211aa75990e687cc2fd0f5064743d93082b99f83bde830ab2fffc43ee96ba2d2fc9e22760759e7e930586476ccddcea3f0e8d2ed9)))
(br 177
(br 160
(pk 9 27 0x34bc2b11af03c944d6d0bbed941bd47db29fc23e21dd920a785e328297e410ed641d9248a5c2e0f15bd8ce47669047e51b1bb6415b9db3d20fe85b3de393e3faf1c8cc3087f6c70b8bd767b1391eeab9496af823fcf1056e41cf2ddbc014f858c7af250141198b639d7f53d95e7a0f5915e4960f96ecc83d64f7710f634dea1f307fec870509f26fb010c8b8e6826f432be92becfd760b67ff86712c328ce4ceffcf208b87f1a678cf5e4b8c83452707f1d9925cb3c1599be8c7cf55667927054d4f78700983f9fd45ea4dfe2211ba7569297d5567ca756646a589f1b615e264d5a31e7b2f52d01d6e69d99113e84170f0d7e27bab07d1c38b3d349303944408fa072697eda332041c618f65cbc4f3d8f4b71987b9f6f08ad39cab5766d49926434d679cb320e5da0cb92ef60d66a5c673d96ecc8394d1ad92663ff8101d1c86b798f9e7a3da1afc7b1eba92f873690cbd0433e78f6bf7fbb65a1c489242f2edd238d9c4bb78715b3e52787bb78cd673225edfb09d2e428ce22f01412593cb69a0120f49c96fbd1c89a046660e3e7887c43f675bc9e2e769b)
(br 125
(pk 9 26 0x15e2481c029b4e51379e03c113d8c2a61a5929cfbd8cf3e7df5ffbabcc265dc0e3d4e50bbbd5f59e0b5990e8969b7220bf63d0e852935f59e5b1efa9f63542c38a70a7417a4893e27ece7f8e9f7de89b13664e926c8a27ece9b67daced2417dd781e5b038f5089b6ffcf053e62f56a1ac603852124b49e850384c071a2786023243c440a43b712d5c1e13871fa256c235e632cebf19f050a5099c6656c53fd8a7e9738928f3f2389b5a89919d2a5bd8991983c85d4f94070877b222786bb1ec45b4e73dd78e95a8fe42eb0d79f2f576975b0ec5396cf41e6d23fc4bb5abbd09bf4b60f6fc4322c66656b6459e72d91e2721cf109bf0d56ab263820929b73bc44466ccbbdc3965e21659c9ca04f948f110d667ff1c068aca38b52ee912f7d3aae18fe7fe78f4c65dd6cffb491dea9c2663ed3f3b5cf999f1538d9a6fc660b2f14e2fafacecff8b4747b972fbd27fb7e273c449fe291c267ce7f9f2b1599c7029ff0b31e089b05898bec305aea6fcc65562773aeebb722dad57f6f)
(pk 9 34 0x16a31c7643ea1efb67a5c59f1c4247c68e282f4ad4cc877d3f67a738ee12dc875ac1f1990f8e29d31cd3a1583f9903c7476979687e7f4d80b4fbcc92b9c5e4d19bf94f4889c2174c327c7f1905e146cf6572932290ba91c9a270c869eda48320a48b184d72bf09f86338889d692210f820a75f63e39eacf33c1ce9c38749a7a82030644d87dbc2157b91117baa0b9d6fbb98e756780f15ca31da76fa5f8cdf589ff805a7ecd6c2137259d55b858a9d2687a2b1790f9d8b3b970afa43e82998e5f76a5f5051fad256a59c7e291ca7ce97321f538843f723472bf03d143fbb977b797dff8b4415670c9343ae56f1fc3407b9115ddfe01f50e506de762e0d0f41bdeade1731f3c32e40f43e2145178ac73777fb7e1fdd42e59e6a4f9cd7717b0e75420b998ec87d6ff31cd990b5e1e9415692028566474920f4c3208c8bfd916a6ba8e7ccbfb233c3bd84b093e134eafa4d750bd95bc2c8f)))
(br 169
(pk 6 19 0x12585e2c7628ed35cf29d7728c16d855a6d01fec2e92ea6ca72de782dd5ce6300d7772390f0a43a2f)
(pk 9 31 0xa6080e14f7d8609ed2d9cc2a2e29c064b3b3cb9cee29eeee45e67872518bd9cdfbfc674e953e533fa5c21ef6846678e9c9733ca94f8ef35bc5e765b8e41d3617e541773274522fc503d318ee1d2da1b93b0b6769b1793e1e029733196e6ab2d93e0f2ae6f2decf7689f0f37e8563acee4bba9c2c009da6dcde678749614acde1370bbdca1467a6a0172762745a0b2ff1cfb017f85d7d05be531f141d3f79d9698fad64bbacb9124b3a9c0767f487f7f898e71d58f7684967e29d9cc7ec38bd74932d93e14ffe82861d1ebbcd565fadeed33d8e862eafa7e2ec12fd6f79ec237ff65d8efa619ffea6864f2dc36d0a3bb1d6f79853cf7697eaf33c75ce3573f39a8c21f9538f53514f6f769a6d564fa29daf2bb0f1de7a6ab5bd872dd3a7279cd2cc1e2e9b1f70ccf4fa7426156966ac7bcccfc5428fe5d69d91d3662db517e1712f6b14df8fe0f427d84c8a1d17a6a270b82e5853a28eecb713a6a77e1ca98e1e63258c39ef98cfef09befb3b91c8aa10f4061529bceee3999ee41eb3853a741654ec2a84869b178536f05d6f08ea32c29b21a796ec717666f73139b089dc98a5e635d04ae73ecf5))))))
(br 200
(pk 0 0 0x0)
(br 84
(br 141
(br 125
(pk 8 25 0x25a9178fc2627210127c3407d4ad87f2fcbebb39f47c4e3eab5924b31c350183261adc28b617a7abc1ac3548fbfe4327ce7c56077eaec342baf1210cbeb6adef46633aed41f532132589c5607548e96cbaba72fc37eac85c9b428d5c4d9590c48712f21ac93e1eef0d0e8068e090978e4fae9097e271ab8ee85410eb683511f0269c32b472856ffeaba7548c4ea4e0e9322f8bcb089c9f788077033fc845e5846ae270d4c9be83a42c3e7cab38bd521e15ba972ff86a1a7ca24867761c6d825425114ac1d4c27970ea5ec3507d67548cd0a317f87e256cda971754c545682c614d0ddeb6b388778bec5e972f5fe6d15f9)
(pk 9 27 0x6f96c33ff95e969b6698c238796c7d7fbec9ecd6fa144e0183855bffaef15bbf0477838425619656cda6b2589ffe8201b7cc624430e952d808acc69f00e03fe421d669ac5fef92dc2172d82e7eed1a7f8b70f199ad5a869aa748efb4298c04b7e4208d5d40f2b4bb7d872af24b2d8d642326fb1e38cd2b0b65705fadf07bc81e327497e3f422ce7d7056c2e93684c1e5577d0fcad6a3b23c9f126f89f5b6b0a8d07e8405065849f0fc6acd0db2be63a74ea27250d10e9d566854147d5297792a6b7d93cc931a98455b13e27ebc73cd078a7d4475494c8f1aaddab8ed1c2be90b9929b7dae9d6c970c8643afc38366210c8a56fb18f1dd6cc932b487627f07c04369e03dd862afff040d875b86bf20aea6fddb13b7d8756666c761b66bfff4ad0b81a486c4fff15823986e5c2b7fbc4a63fa186457cace172a0ffa6c4d892990313ba49f3a849a4be4b6f992830d2e09f2da59329b5044e2b09635d))
(br 153
(br 160
(pk 8 27 0x76a7d673cbedf2fc8f84b1c1278b70a026bee815e78922ae2023cfb7c5f92b4a3e5e864fc636e93d4c06afde56c251f3686c2bae4bee98ce685b78be1a528c4fd9e7a0d93c63c16d85d2256bd660e324ef5be851f4d9857318af5d04689c8abb6d0d2da9636d66569f96c5baf10b59a781a9e7342dbc6bdbea4125bcf1aedbba1383ff89e3f4733c9a6bd920f4b4c321ddbc974f055a74e3b86dbb4a6736eade159727b7e0a0b3c4fc0e5a9799a0227a39fed23d4b935d720d9dba071a2de3badacebf2de5180e2f4d57ad5ba72bbea9b)
(br 170
(br 122
(pk 5 14 0x2775e5037f96c4103f4e1d3be5c4d1b61940a28cf132d3ec1c830a756ea3c5b09cd)
(br 125
(pk 8 24 0x136cf3fe09bec6ea8539c5219c740d9769f2cf19d1f77ba48064dba9cd0a67d4b68438fdd7bd2b56c825b1e848c45b6fc5e95897c836126667eecd45f00ca7764d4ef4068e26c3a0eaf33d2e5b2ef9de4c6ad6c26fb63d5e40cb6cf824b9fe3a3d4b3678b7e2a32141c1d4dac200dfff623f9e19c74823a70e35dabc35d482365f1fb90362481ab4b636dd874dd973923dbc3cb69d57a00c1c6c5ca7a7d56c5cf04ad80e290be36c912a3bec15e7d781)
(pk 9 30 0xcf2d882b609bc8dec15a8fd9a82a5c474a0c0d1e6cf3cdd022df50db20b1904c67789bed6fff00641ff15adfbe5d8096d2e6497aa6250a0c9ffef398ad717d9ad6f748fc671b5cb359e1a4737d3e3b88eb6af8f83032d9b30d23ca6ad42a091f973290bbe450fceeaf7e97e41637fd492e35adb3d2d6ebfc0452413747740c181c16c7e786ba952ef47eb6b78939ff4f263ccdb5f9ba4e206048a7996b7c5defff87f2065b630e6ff2fcab96c8ab0a5a9d4d57c57b3d6a3f5b334c640f9fe9ce90d568fca3318fee76fbecb65f479040d891b46ff97e094aaf5bc8fadb35e0636ccf06cd609cf56c12994ab786d96fdd3e9ea48a96cb8670a621ccc78e9d2fb09ebc347f3933d3e1d6e8382ac2b014d86d5e1a974281d73c2efbc9be4dce9cf100d7cb554ad8d7d4af2fff8564fb18b572df76dd435fea675dd3d)))
(pk 9 43 0x39875de87224d8f3d0393d2e7578280331d48247d7898d4e15225cfda6ad31a64db61f0ea092eb8da3e09338821b12071ea5cc7ba6b9cad9f9a61aff098a4da26feb4bdd19ca77fbe9d1f15bd5c36cc65b1e81c81b9bd5993c13ce55c125b27d4a14fcac7d68829fa74520d91c6906bc1b04eb96cfa0d6d1deeb8ed906afc6606c489b7273a924d424ccd20d9ea74a729bb567179d87d26c36d431d9cd752a43a47368bd2d2792a0a3c6d0b2ceef34b350a5f8bd647e478c8829c29b0bb973794ce1ef09e7ba60b0f63e5fba86cbe8a5ace939bbc9f6f81ced9d23448356ce4da2f668cdd53abe3edc8d63d2d936241305fe0584bfcc95d91c9b13036d61d42998efb5196eb5ede3697c323ee097dac12cd94e331cdbc7d69914b7a783f891320905038fbfddafa74291eb7)))
(br 165
(br 151
(pk 7 22 0x4d426cd1e94977af1418cfd7669bf1dc828982c1322d37e5609169d99f2cc3bb904feb01c52e60073f5d6f0903a460b1d852f1330aaded6398c867d4a152fae020a4b7075929743827e2a02474303a0c2923cbdbb8c94504b3cfa03e699ed64f0c84bdf60a1b4c0ed727b91c96a584290591ffaef47d9a1953029038dfa9950c474324f3b5b3bc9d1b2b272a461b6bf5)
(br 111
(pk 8 23 0x1789566b664c7c6c7128c839e27dbd0d2321802356f82da18c28ea193109c25b79c67c7cdb5e41278a43a2ee545e4f6399e6d5d0723e148ccbac75dab31f414ddc0e1d7ed48545ddbdbf70ac86cb8e39ac7e0d071bfaf0529ed3ef09c75af398cd692b25f4fab7b849fde15ae849928b5a67a16c1977b9868929f939c098921f39577aee4e86de283b7827b6751ed661509a90fa56951d1cd3c1261ca9f9357917adeba1f86d939c52009884aa50633bc8bd0d6c77314b47148cc937a33bca08e7c492cb27e09b7aee6fd0c5b41148773c8500b6a9eb85df20cddc5e6b5bc0e1b0775c3c77c5a1a4ed68572ef9e66df5bf5e48232b7)
(pk 9 26 0xe60f09f07228087a5429179d508c82594e7df5bc585a6216fd6414a7dd20f7af7b580e0ef3afc6b1a6f8582a12560f75d735c54049a8fc1c9697324266bbb866aed6fea9d33601130644a3eb2090b0af5c1d3fe7cf164f5a66febb185a8c81ec69664bebbf4043fcf1f473124b90e2399b8f64193d35d4c158eafc2904b6f3993e42f5bd74d301549de85e6fd7426ef0d9d5deb84765fa0d648f0d8fc48292fd0a784fe4351f6b854ba161f73d6c1ab78fc26b71ded7279ae560b2fd77df036caac994350c98c969697e971d06aea5fc33be3e5aadc1e025f55a6fbaeb8570147c3aaf2dcaf5f816d601148355ca5fa785bfc8570e9ad1f3296f7d2fc1acb938691ac311ec75abbc04ba861496e0f258c92ea6b66686da58e3f5939bf3eb955e270d75ce70ead257df227c2c2663b36531752cca35977315b218110d74484edf8525be7c1)))
(br 177
(br 160
(pk 8 31 0x19e4b39baa3e276386acadef132a145eaf07809056c47d6cacbf4b47a07532049d7862f28d598339eea67baa5ab94962b5783c5e4f09566435b8267864cfdfb399e876f09f19a65286ae1967b6856d70b0093c3112249aeda01c71cefa4d16d5980c10ff3c3207ff0ac326d03295c82d1c770dd23f5dbc4ca66d1f4147f3a75c3559c1e2492ce95bdae949a2d90cf4ac973a9e9784f5baf2de620703974a33abc96252bcf12e7b2d05c9a9ca312b4fc1efb4157b3c0832412b67d6604e7b6815eb82d5e959ebe85db08992d905c385fd41cdf269bf6f15865652d5f85eb39356f16d073cfba913d522471049b5f60ffe9b)
(pk 9 25 0x16a2ae73a6d5e7a14b1f3dc93e630799ffe27d9e0d5362731bfc36a71cafccf170581e6b31f3ec80a5ac4dfd8bf1d721761c5e1b597f914e7d4632da18741626ffc26c767c10f4156148f50619361722a10f4263433c4cbf6fbaa6c163309b3f420d8f85cc7cd41549acda1b3993e562fdfe6bbb8b25fba82d36730b946bbbb48434fe1e96d671d8759e13428e4521ef38265cda0badc16ffb78cf125dceacf4a864533ffc49fb192bd049c429c48c6319fc5ec94f1f5e7d904853894f2b1922d4377d37e3b54892edef456a0f80b9f1c3e84b9c52738174d9f45e0e0906ffabd2d11609caee5fafa6303b68c931c56acc491da6cc74f0389b388cc1eb29d7521a10589e291318e4f98e0936b21370e68561df380b351c04d4988253ccde718e0813fedaacc331d04a38e65ccd0b33c7a2b5dc7f1c5fe276fd7))
(br 134
(pk 6 17 0x757398dfe2f7d93dda6b3edc82f6f0bfab3c9f2b76c9e0e07598121b2400cacbbc8422fea3f93ef224b5b79e90dfec5738bd6f413b1ac5b470b277348f)
(br 115
(pk 8 26 0x3163e780ffeef3953189cf95eef4759ea23b99facd877f52cee71c5d2f0b9f4cf63a74fd2750198c8a15ef8b3d7b58af53f6cdff24bdbc72ef5bf1484299569bb4bae90b88734ea945e1d97536b7bb6f3ba2eac8bd8a9f1f8ea6780aed6f69ac0cd9abd4c4fdf22b1ccf69a7d3613eef518fc033193d8e739a8fe75c545a6f94fc99e53ed9d6c9e5dea71acc52afb2d8fd6f79ddb5)
(pk 9 26 0xc6cf79216d48f039cca94f3fc18a6dfe5ddb73c5347429fe0e394f876e63fd364b671056c9eff23a158a6db7b48b3a9a18dfa6cb55bd7ec386d8bfe97927ceab38ffbc248a7be82c2a2e4f37e762de49ed1be7e1f811da3ccf26aea4fb07c0e0b1500dcbef4c53011f978b78af5420a3be85596aec56fb358726f19bbd59fabfde5db3a6d49f70b5ba97b3cb09558ecbf748560b14164375dd198b0b9a2d0a8db61c2a843bef70bb44c4f99ea6df0bd0ffd9a5adbc86e4e6af31894a60e41dd2de4a5b471be8e3b4f5d123ebcf5db14c6ef27ccd9032ab33f1dd4166b2fd0b643a436f8a7b5790bde577b098dba5aa7c4f859da2a1397effc703b7dcde6c202075d179bb0cecc726d0d1e11e9b5bdda720b5b908ba5f89cb703bfc3a584dd13c572f10eef355931f50f)))))))
(br 165
(pk 9 31 0x18f9e0eff98de424cff333eee1a35bcce4843cc1fab3cd76b1ae59e69e4f64207be9777ca4b8ecf61d7b0394d2e584c66ab39215dd71366df13877a93abf17eb3bc9ed9e26b3ba614e6bb6543df513af72e312593c29b78d7ea6b01f3c8fff807a91d76ef3e010ef3a4e914735cc64fbc9c9959aef78a0c8564bf00c4c67ac9ecca072b7898bfe149de03748ede49f39137634c491c44fceaff1f9e8ea75cdbb1e8740464ea1622d2b0e904bbf5698675fa183856c65bdede259099f819a15e286b7afbbeef47e82130895d77976dfa7b01451bfd2b2632c272b7858169e98e6393ef22f79ade0b3b754291edf435dc646b9ed7bfe1e049f9cd9e55c76021d35852132ce3d9f9615bca323fd279bc56735fa411903a1254ec2af378bf43acf1fbcb90558d3e47dd8367acb)
(br 153
(br 125
(pk 9 29 0xee2a471b7c9fec61ec1b7fac9f70a7f2acf206118480834fc01b3dcd2cdfa4f82b89f2ae4123f7e91efff22f0a8fc4c1ae5d67397d9577a7d9f8270f84c5fa6941525fa806cf7d855c89f2b1aeca574bc45f3a0989f3ec06945e4786e6897fcb3b1fdbfc8ef6fd629ff3537fc40ef27fcebb61d67951f854b0d917847a42a1522fd17e984495c9f66339a7c2c239ff8992ac57d6ead37993e0761c3a538bc771f8dfb1b3dd2fd019faff798fc3f7374964ec8fc3e1ecfb0db9f59ce6c3ec3bb6072a1d5e9e6396b7905367342a2776292f31dba9051d9fe2528f4e68213b78b3da987ff61f668bbead62d7ccd764cf3d03b01f9978d7d200c51bab9f1dc7f77ba74c692c2e4132d4f6de135518a3ad3969955bc2377ba7c47e1deb584fd91dd24a30161f39a4677a23890380bfc47ccd359e926ab3e23c6edc93501cdfdd967ff1e8f62bc3e48fbd3c7611066a3a5f70e3f9e29f2a1cf9dbc2b17bc5da7e1e7d6f1f9599be7b4768c4e0a4b91c76359511ee06a645ea5fec05fe6d1b60b0fe4b2131a9b)
(pk 9 25 0xfb8b41639eaf61a3fd2d819a31f9573fc9c2729a153e3dba97e04ff2b3abfd36820a6d6f6f11dce63f158c6677f8693ec5df37cff1a4db34c45c5d3760e4b89b2b7fe792ffa207be65ef47c168267b7e679fc2933ed48f0d1b577fe1523fa47fdda9cf2442abf3a4e65f838cf20b99512bd9b43b0b7e89b53b7c45fe5da3c0626c5fbfdec96df698bc03ea0caf39ec3ba9512ff852df278ff7b27b341c7b47b0308b1905778a93e4f0a56aea221a757b1ec6d8bd778387ecfe6f12c1b6236b1efcc82819e4777fac0c654fb1d912792c868a3752aeaf157cf0efc9d4572a753ebb52881dbdd239538b53b96aed6537d0acf132033ef617f855da79d3f10e73cec532c24d0ef5003d337a4f15cf32f0558e7c45e7e391919fe764fb1a9b3d3c5be53bb603f3dcf7799536f10d12c3beb05a087bd4c61573fb2ff03a751f0feb30e7612ec56f2b5778fd343db3a7473e90eedec3951462a3a1368e2913))
(pk 9 29 0x2ee4d9c83616025fbb426f3dfa455bcf61ac398c1e423f9e9761587ade3f210d0ad36ed5389b015901c4aee39f32fd6f7f82fa8bf6d2a4942f4cf1d765d8a49f3feee20f5420dbe53af7a1a751c45f5cccce5e2b29b18fd6f3e3b7a80bc5de9c82c96bbaedfe2486ae769d5970fd8fdd25bc29dcd364a970e91c7fdbc6c4dadef94b7853cde21ef4330ce1bbd56aecdfafa8247e908bf779f3fc1b860da16b78ac89777010ec3ab380a5c448e19f0e390c69f67e562effcff414d92908fcf1723691d5a12cd798965c7ebcfbee197777cfd731c1256f63a74eed47011f94cdc0c5fe696f14959c7d3a9b5d8728e3f123956666b20b1304e2a87d5db6f81e7793e7a727336761d0489e5ceacfcd3fd5583bfa0ea5c8409a629063cec2229768540b34da0e098f302c77fbbc59bfbd0dcf526f3c9a9519bdde071c9398c7f179d93c7306254518fd6c9dbe58a26d4e39b798a7e25ed9d43cffdf1a79eed4f84e84f4532de1e1620ab58725755d8083a194c9621c9e6d318bddf116691c840f975f8240e8f19)))))))
(br 141
(br 210
(pk 9 31 0x2126c43e631e3dbabec6c4b734596fc2a25d0baa5de5913e16542ac679e55965de9bc08d13b6f82d3a11bca0cbe137996cb76b8fefb3586fc4350746dfb414365b03992ccbcdde172dd7a3a9cca97c161d8987506d77d9f6844236968849b766d6708b952d382eba7d2c93642f32dcc445a1325d9b32237d03a2f099d97462f25b2dcd642fb191360bff709cd0675b2e935c5afa3f9087fd70d9ce156292c7f3586c1b3debffa086a443b5306c2328c24dcff0270ad8b69f384064133425d9bb4353255e136acb7c27b631e7c2ef21566273192a186a4d2d9745547c863d7566623dab4c927d0c352998d9a312d8e81e121d0d9a59a1aef8246e6d348c404d61d078c96f290093ebea75ae969086c26171cfc32906dacb6a25d5496f260d701fabbc7b4d92a4de4936335e5f9c350cb7db41fc2cc99279952dd44ba5bc7)
(br 216
(pk 7 29 0x15793abd9d3056a47b15053b0efc40bed0ee180732154f85df8954d855d5649e5b2f93e268309a5cb67419d86f4eae9c9ecc84c5e2c5e5e8c4840aa6d3be21339a527b59d0645af9096cb7c70e9a44759211beb9294585dd996ed6591b0acc27cebe632dbb3664c976b5cb73f)
(br 222
(pk 7 24 0x5d951ec6f137e215370af985488ea7673828765f161a83211cd3abe4a46e834ba0a4223ae1a72ae72d82c8544bf8e6395324d1a5aa91ba742e2f41ff98c0e5d212db5e4c622e8a9ec8f17a0c352d1148d9939a74d242d7ed3b5ac098e96cc966438d2e1231499f96e751b)
(br 84
(pk 7 25 0x4d855743aaf1f9ac9f238ddda57ab49b0ae383b362c2a191591cd26b0e80e9f0f1445e76972543096686608be8437d707a0b84edbe4f9c29b4a52d2791c62d7210ebecd63f4de1fe54bab2fb3b6306fae126b2fb1c8e360d8c7ae1aa8f92cb5d7a2eadaa4b7)
(br 234
(pk 9 38 0xf037d70387e3bce091b0b3221b1b96c0e4d6293e4d9cdf61ef5d3a4f18bec8437899ae7eed29d8e8f85f959d75de43cd5dd9836b1eb8746ef2076f96fa43587b5cd7224eb199bf673e396c2cf4c0fcc8ff03bbde76684c4b44b7c3a076d06eb306cc4b6ccaf422be7690ac9f60e325bf0824a87be1210d8dc0e5e8c43a3f7da1b7c32cc97cb6a666a526d2f4623f7dbb4cd372ddae2b7eab066a4355101b6b48dda5b8dd991f895114cf09cc7e1c6c81df61b989c38ea21b2dc4cea5415a2c7a90aaf84f838c9a328ad86a5e83492c84c94a2cdcb71522c4a89163a2f31ddad65eaa43b5f0d8c7d7151a76b5c367e5909fddd39529d5d04ce7299d722d1d2d76bb31fab30dc4cfb3196c64351ed4ce75e843ce9684dd99d652da5bf087ed7c72cd10da23af0676e640f3116c7ebe0cba950bc6fc45dbd6a4d725aecc8b5952ba7d13a559923d06697dbccd6310db1c7363974c72a025bab63e150eb84d6d776807c5f65b86cf370e388e8b4f8798ebe39cdcfc2f157897cd61b1a1b88a2cbe86db)
(br 72
(pk 8 26 0xe1e3b62c4d9a638fd7cbad70d9d4a8e12dbecbe769bc70bb43c54bad7f153201f231bb1ddb162e8dc4d52752a1af857cd277bafeae06f5c457a319899417a31d711667859560303c9b0f3ad93db4c3a3fb0f856ce3c6cebefb2e8bcec9d70868aa992fa6f03cc4d209eb9ac37fe1fe07371c51f4586cbd7665b6648b23c2a9516559d574c72a561742e133b590d1f9adf642316686daf060389f5d21596f9ac54d2630e8c81fca8690ac8bf191f9ae2d9a5e9a5ae1bd32313bd1b4183cf8ad2a735890f94e9a1776b4c5e765d7dace6b18b3436d721ea45b5d37baac115f1b9acba7f9cd04f6966542a0b419c25e1d7d86b63d9ab26bea4231174547e6b189cc87b40f192f4d2d7524b7)
(pk 8 30 0x13012530e21f4c9ad8ed5a3feafce1b0dd97dbc9fcb765384ca61bd3a0f6f83644b6ccaf40f35b1c36ccf6811d72b3255997a6d639ae1b3196fb599312df85956a226ca88f9d83d6485e65b8d63670a7cb619c625e9f8621bc7655af83b5def38fdf613f570d836ed6ad990983c3a649b4c784b7655a88aa6f1dbe22fa918e9b298bd741ffb58e423f3596efb0dc180251ba4841f1ccacc6d85fa7b2a1aed0ac359d233b66c597ad71880b2ea684c62d30deef76a0c343a26d90c75cb794837fd9be367097836d673a101af38b288982c8534bd5496c625bb34d2d359cd61b6be3f50d427d6dc2b25f1f9c38efb152f5526938474ed1527c041cd6769882684ed525e4b719)))))))
(br 192
(br 90
(br 153
(pk 8 28 0x7399e323e96d67fb067617d64782c77f38972e8b0382c199d278de968bc39a6d343a5950eb724c556d71e8e86f4bb3dd2fade2ef58a743a4da6d9f296ecc867524b29a2f50f0539c3a4d630c91e7e26caf3f08d041619092d9d65b89b63ad30775dfe935abec9d26ced439b8bd1fe3d79679f98d8a9d2d8edd5e3af870e978b9123d20b43864ad9361fb455ce5af6f12d63699f69eb2f31709b5d8fc95e67dd0fcec39345e44d70ec5cf359caf3d914b516cca6cf317d0e0cf4ade937782c3a9d3303f8d2eec56a3b751986567130fd3e75ba543bbd6f5f)
(br 165
(pk 8 30 0x1ed9dd2b79094d6a863d9776607458fc3fff0cdfed845eb70871c9273a796c5b8cd6f665eaee7c380f05a874596c0e5b8fd2649ffe383fff248691d7a4e9d8749d59c860ab2370de27577136ce6bb3da0ad7791b9879dff2ee1acfb2c73f2384175ce21b8d3921e70cace1c7a8bc66758bbffb78ec4c3fd6738b9c165bc75dc34378bcbd221117908ebe7f3274061ee87415fe1a3f05581f398bd6f0e2765b3ac3ab2370def3ef)
(br 177
(br 158
(pk 8 29 0x655bc5370c2b4269b3259efa3f6686889c84d84465f68466e721c7c8f80fa4ea59e185a0cacedf84dd9ce2f13d0649f1fb19da94888cf0e6d0f5d2f168c7e7376866238786181866eae115b36ad24075f50963d497136843035a4abc44acdf9dac3afa229716ece335d845b55e1c562c384dda0f0388f3bc6d5049ab1eb9ced7334b894ef6fd86194145e7987136331157eb84c34dbfe59c5f7a47e539981acecf7531a0c37ffd60c9ce474980f0d177d0cc32727bb81857f5a093d2e3bb782489adee74d0948bae1673bfc1636b1d0e0990d2bfd6ab7)
(pk 8 28 0x1ce1a9b623daa082465ae39828499d20b9c3383e0cf24892d89ad24ccbab9cce276c58e9d71d0644d875055dc4cb0b9c3c33c9282b90e89b601b1434f41dd73701ee526b71ccd42da6dd0e7e3b4b9ceeb019b139f390b32661e89b76c7e1a6386bb9d3439bf7884e99da4ff9b652737b150524c8e427ea1c03798b983e3375125e679ad5051f97ac526afae9388673a26d3c72322f732253da19067fe87109965cd3414064479ba4f6ff45b329d3326d90fd621726ceae6d3b6eec3937806cc81e26164edbccc9d996a7e68cb713685673da7c59ce2163d82c7a6d637f9993375137908c9991a59cea7a0317289b5c96ccdbcd716f644f9f9cb339e2dc0e73391e96dfe191eae7a03664343d3f37fb))
(pk 9 25 0x5de3f389c9e4204eef8a22118b1fc964f8780614e3f0f638ad6cfb0ac3c2c077df2c0196abba1806264b3ad26978226c94a68b1fc9f79f901fe40f82395b72d8c3f79aeffe04e527fe298c744af3cf25213e85e56f2fd77058785d9e25f323d63a6629de732edc9d6530deef4a71795589f31c5f6a262dfa7f684c73b0cfcc711297296b9bc9bc7f2682e9b3b47f4f94e27de21729ed5fec5cf0438efb538e716c47242737d85fa849098742eebcb1c9776f1f935d2c3b4d9e4501817b9af69b19e805f3cb63d26f2788ec24d5f44f83b4d3696667b903d7e26cbf26f498c31c126ad4827f8a26929cf0ebfc561619b154e318ffcb19fe7d6c9fe31fd92aec09fb8231b68ef630ef39f62e3fe090dd24a695bc706729c39161de393ead348c42ed336b0ef373911ca69ce5e2da5284fbe59e4fe87))))
(br 122
(pk 0 0 0x0)
(br 102
(br 100
(pk 7 31 0xb6dd5979435c59e4d8c81cbf6651ccf4a0cf50e3298ec34bd00de6e54397c01b75cb61d06b2f33b5adbe0cff8857cff7b01dcfe2441f87eb6cf414034703bfcbeb3261da3f94a871d8c86ac806f12fbfde6262cdfda2f61d6767ac8236b0b97cbd65a5caf134994ab40e91f397d055d3bb4c94b8dad61332ccd6f)
(pk 9 36 0x38fc1bc743fdf2fb064717e0aef491e64948cd6cc924f356f2cbcb58d60b7f8fc779e41dd37639ba4a5ba0b211f8fe83a1cc75f793199bce6eb362f0645c50fbbe616d7e3edf3d9e63f09b43e3ff894a6ad5d4352e17211fd93cc7f0517c31e66ccb587e4a4641c888ebbabd291d85585c7b631fa092bc9366fccabb93e325ac3c35c8fe2b29a3e39ea639ec7f1586915de0729806ebde943a9250e6e50e193318e0b0fcc9298287493e331923d050f47da61accad4762ff167f6926086521c71f7526975cae72fcbe1a4da0c5f7b0ed0e370deb7ac98ed6176d374470f24de60f1790afa018fd7d6f0ea5c7f9bbb4a4ca40eca45ff3b2074dccc5f6bd587b6ebaf6a469d0597e8fb3c3781cbd591dbcc0f370dd7de250e661b8ec16c708c346607d050e9da199bb3e520edd47ec505ac9b4dcbd49ab332506f2dd3da0accac5e21ac72fa3ecf0eff9291988f8e82e68176f00c4c3f1b8dd3f6ad2347ddeb2b3ad42e8ecf0e9b48fb5adecb))
(br 153
(pk 8 25 0x3ec361bc70350e9d27925f61a361d499364b238364910e4f1798824fa79eacf3ef4261244e9d91faea1c8e1d377686253ba419504929b63137143a6da3a4623c8e670c49674cf681be582de5767b6f910923206c8c7c18d1c92931c5eae0199449f8a1c018346c74fc232e0b09c383fcfc96bd91a1c3acf10e0777afd4993ca1d1c13ab1f7439eb34261bd7a00c1bde25fed36d31e7aee44de1db41b8e97b7f97e826356743a4ca1d1c37cf08c311d3f4ebd5dd4da30e6e26be1dea3b07c2324845f2a3eef7d87e364f04f381a6dd5fcafb12115e9dbeae66afb0e3ecc587370de6d6b3ec9b0581625fe5f61c7123c261b6f)
(br 165
(pk 8 34 0x77a2b1b09369b57753bd0859e371bcd37e77ada7b36ae9cbfcac3b59777348c72a4a741b18d0e0d82b3767a599ad057f29f2e1c625311c2387158752ce870ca74fc47f570fc2bd8739b3decfc031b7ab846370e9b4e21f9f1d678a7054b88ab5ac678f4bf1d36a9915a5f5dfa6ab56ba5ac1e21227dab90efb96366310bd81c1d21dfe0ddc8c8ec396b3df53cc069d60f9cc1b38a87331f5d0eef5629d0eb564db3aad2cc6875f52118afdead6f23b41869f287f878160e21de476665253b599cc324716da99637fd0e0d911fe38421ada2c4fc35233ad1f37ecd27c666e261eccd9a03e82a5c7a0f1ac6c1b127ca731bf08cdc37b0f6f)
(br 82
(pk 7 28 0x87330daeea1f5d64261977a464a4e53b8a79908c537ade6bfd826d26474bc313934320b32c1e394c4d8d1fc032ca87631edfe3a79886439986dfe729d2689c166500d9e1950ebbef86f8af5c038350e4df89648343f918e9b7da521a1b4e839e2ff00c8434e4327fbd8eef263039101bd70d09bee0c033718c6f)
(br 54
(pk 7 18 0x78dc8cf4cc372906f35de9af770928f0638bcaed23f305e66d73d93c3743bbc346b35d43bc91fb5bc20e87414d6f244fc50e378e08c1806bb82cbf7f28759efd35c7a363bbcb901e8e136321a4433cd13619a1c19fad871dc4df5f1088de13)
(pk 9 26 0x7b29374a488749bd0576adebeb143663218875d6a4f6b02f1c4f9d00fa9afd262806c75ca630ea5f4ca1c36ef4032ee663950e0dba9bdb600f36b33ec4c1b1cf5b2252d6018ec498e2de94b1c92a1c26769c577188060bea507cfd1c37755ddf6019ad1f4105943ff9fe3f0d9be161bb583d8e1f9ad3c24bda5c4531d731cd63750eeabba0a12ee4dd93cc1c63024eff8ba95ffe86b282b14cd633ff1f5c22eba135eee1f8386910cdd33ffbd3dacc3f1da7e8e0182c6623f9899586e239e86deaedf21c12681d3a3f5ddfe0182cead7215ddf5a09c988033b4c44e79da769ff293d252311f8cc1c7e9ebadde83d94ead8e5e7c7b9a7d8ff3394b1de9cff27c7a018c64c4a4447e0e1341f15ba663ffd0e253658c139cb631cf510e39fd0f48462d6ed82fb56431223897ea1d1c639713e311b81d59b1d657697cf00ff23f7d8877378065fb3cdf0713e7a6e631d1903119ca423034fc4c94f894dd4360dfe66e6fc8c445f48cb9076f0ddad8e1387))))))))
(br 188
(pk 7 22 0x1d59e3339ae8dd65438e2be80636a875104ee8496ea574e16e87136eee56290c5726af577572541f68e785dd482c71432b87c8764336298dbe478fe1e0a88b91e9f0f83dd9847da02d74bc044336aeb3d79f61f31a4afaac786f011c46e73232fa0f130e5d4eabb2921f17b4c261bcdaa1dcb4f2883c74656f)
(br 200
(pk 5 23 0x375bcbf7931b61010b16ffff1748749187b75645eface4ba7fe3965364a4f26a87)
(br 164
(pk 8 23 0x194a1ffde2ecd95682ce9c8fed339ba57d67b1cdd1518cc73a22530b77806a9146c777943eaf744b29ffebc2a57ce8380e26c7fffe71c9360f3b6a75dde6189bdf27401b928c2327dbc0b3b44cbc5d83247e6153998ee5e683cf19028c2ca76284de226f533fb33fe873bf0e059fcef73b9950c50b2a38a191e4dbbe4683178c923f33d5ca74f120e2320b134a86857a4f14dbbc5841e2626d3b43d90673b1f)
(pk 9 27 0x9a4d8ddc7135bc65dea1c8f4e82c342259c5b1da1d236784c256af102fa86f6f16e18b7d1074174393b8e05f501287e72cf7d2a73d2323e0bf1077c90dec0b13fe27eecea9ab924ca6e44e457fa0adab4da58404586bc9d1d431ccd45b12e72bc88b7b9f10196f4e875d21e589bbde50fd4b19664d976b49e9136eacd8a3d33cbb40e4d82d5bce33e8e38ffe7021134efae773025bba6e933d7d76c777a86ef287135be4650ee73698dda50e73ed93f3a29c730b2fba59e2917c76ebdce164d93ebba1a59879ce1d13e9a585675bc9b09c24064d5da4d73c120b180417e40b76aedd4a1d340774121d5bf7cbbb746d01f282181e78034452e451da8c9d7cca87103e465e0415b1d796799e25cb31b750cef096ea1937fe7793ec54d3a98c7f092254230273d8fe6324f0d47ec82a67ab50ce66d1267a46b25b27c7f4e90fb0e9b13608466ee3bb43a9572b20b26d79f0f5bc7326de211bb7fc645e4f0a35480ac4b0ba4e6071f41e6325c8857fc645e4f08e8a3e4786ae844238e5f5f4ba1ab78dc169d83)))))))))))))),
(br 143
(br 161
(br 165
(pk 7 27 0xb8cba693d69692d872ab679feb1011b9eb4ef6e69d2e4eadbeb78962da1276e7e76ee4b137fdf886dad3796559c3b0bb65d4b8896cd9d9175676988a0bb73b9b0ac476c3adc58a9d09547eefd29368eba93a3ad263b76f0cba5b1fce9efd64228486c3adcb3b92abb71d16cb3bce6b057e3bf0979c32cea70938767e776e5848477790f)
(br 172
(pk 8 28 0x4b2fd4555d5dbffac5db41228ee17a3c53dc4e8d635e5d94d0a02245fc5ac86fe52b1417d647ac9c8dbafd28d2da36f3673958bf2e3d376ddb805ff5461fb7c78db879298b38f473959861122c08b85e8b18ae32e3d3739cac91ee6fc8131b66d25bb6e6c493aac7d70946aadc1776e0beaa2dd57e2fc043ce731169205d6c4b3bae9f8c595c42f94c31a4aa371ff4ce7d18c3d8804bc5c38949fac6fd56e32c5dbaab0cdc8e7ae785ff523d65db254145b9c6918fc6ef2c3adb97)
(pk 9 26 0x2e3b94a81dbbf866d213fabd9fc7b4c5cefbf08d6734e4de6cc77754bb4d297ac0bf7e72d37526f4a454e3efb4438ab5e51c79fd4c1179453955d16ccf3bfe8cbf3f9743a5b94d1c3ff381eefc7672d326f29cf28a87626ebe30765eb8e7417b3d719fd3bc2b238f3fa3ca2ff751577e5f9fbb70fc238de23ca749bc8e9bf5c69d1b79fbf698379524d74a2d3837d90db9dac4bc7ade3edc470df9e4eae32ab29cd9ae2bb125cd82e3f47ac896b8fb72779ce8c95648f14fcbfd71f7e0bdb73cff7466cd766a76e9d023e1075ce2f9d3bfedd0a53b1751fa106cc054e89d474a3d1946141e2ea382f23d1cf0bfc65b3af39eb21c58bada78c857194c5b3b568ee5d9d077bc45aea3c2f0bcec490bf1f670eb268221e18ee6d7922f3c867d0087f8b4b0ecc43b7ac3f1d13fb73c6b73a34377eb22f71f0a5933f8f0ee19296e855b2ca17a489d5)))
(br 162
(br 123
(pk 6 18 0xd612bf6692d450a3b9c894b150653ff9c8ee5e36f65cd95a8f1afc81747aed8774a52b11d92a89765eb6251ac9fa311db44ae8fc617f5)
(br 105
(pk 7 20 0x36e171509a08137f755892ae284b1aa58fab8b6a3376bcaf8b07f2f758450a0237510913f992b85c4ee6f7abff8857c1dd558a2ef33ca58f465f6fe17a108f5b4a207fe23d7ed61339bb337e5fb351636e2fe64de0bcfffe12850bdd1ee8b8e2d6cf1cae5f39b422f95144ec94845ee8de37fa4eac3)
(br 177
(pk 7 26 0xf325f8c5e17a9d7e17ed226ea94ba4dfac4a70217f98ec6efd77e550d79b152b8bbffa30a74d479fe948e27336e1a2b3150b9bb8cf37217d91b4442acf2935448f77ee941589eb395979a52ad1da2c9ce8dde333977ebeb59d4bf1d8905e8e09a5a2c8f0d59069d6f576aebcbeb5ad87adde2f3b58a2c3b75779b7410db6acebe8c17f34a4ab64a3cf)
(pk 9 25 0xff375fc37092f9e542c9a88056c931b62daf437a92131774c5cf2096c33afa96899bb16531cd494aef274694ac73c6b67ae3ff314bcc52a2a45cccbe3aad87f32525b459284887428bde53105e479ad8b876ebbf23859a2d7f30e2ef58845bc3b3c5fbd67d33ccfb1e105cd9b84949ab22f60f892948dff991072442cc23d1c35da0847d9c9bdb3a37ac3ef9591785e627791e69c51b795c5c65ee977ffe2dacebe3fc4729a5704cdfa304bd6767abc548c2cd670ee5e8b3fcbf718fa107c3175a1e78be257c5cf519dbc610fa4beb58bc3484bd8b1acbae117ba9eb15471b3212f488d63b171ad7e08a3f4611a22fb27e334e366f19c9a762bc8bf4b0bd2b3c5fb2412723c748bafa3b1df8742e29dfd123c425e49b3d4574932e9c86846d7d1f49378467348c492ab58baba31db3ddf8bc2622ff0577466275b2f1ee8106cffd650587cf0c44c5e1a4273642b2942fe12192552433e82ed6b6708d7dfe66280b3c34c56b7f9a700afc4202446d857900f8c172f90bd6011da3c012f4a59bdd4855ab8c4934e5ea0807c6ff54a8a14f5f462bcecd61daf91e2f215bb3d5))))
(br 160
(pk 8 25 0x25812a809085c0255298b76e9725acd10e359392d7d18f174e544ab32aa9201d59553c12a28e093885516dd1b66784d49bb2f7f06db6804aadd25a5d5b16426d220a9bb54d6b388ab1f1603e6308c7148c2e69dd1b3ddb96cfa0920247837fdd431eff8625a8fd18db446d18e78d640d0c9bd2c870a432f1cdf42f6333fb7219fd5094bc982a43ff4b6fea65523e83d0a1748c7127a4c96e8cc6972396edb33ddbadc5c8c327a5d232469a27d484d87db08c4c6e8d7105f3ddbafec3848f3d2e5fac849fe462c93aa3f9170ce45b391fd874a2c2c6e8ca926d23896e0a79e8754ff12972d89a94865b4f2cee8c1cacab6c24d4bb0eedd292263a20a869cce5879d5f49d029192d266dc2e4f33e8aa4c651e8c97691c4f296f6d8f2afe172f3b)
(br 190
(pk 7 24 0x273d63bc5356162f750797e4edc64a25a6e5fd2c34bd18b2437932181ff1dce13d625ba67ae3acc3715314cc965f80b68f59b70d1d9342f2fe2dba2a28d0bce1c37470cf7ac7af0ee959c845e6e693697a9315e8c371d2fec61dad9e5)
(br 164
(br 112
(pk 5 12 0xb330db919d97a709886f7d9458c7e6b2886f795524b)
(br 126
(pk 8 33 0xedffbb786830819b85beb7d9e5219133c49fe0b5fdac8b750f20dde4af9ed3079b5abc50e275865e288961cee2f89d2b848770be73bcda2f14f0fc8358582d348bdb5ffba26f0bef2d11b97ea90dfcc46c91e02afb7fe94866b47314eb77912126ae2794a7757361bc794692bf46e87cea95b67d8bc848f4437ed9cf7f147ce79e787089d881c1b74799bbf495e8ff92bbcc10bd8aea4247879f4e479c4ff9302d3fa3)
(br 119
(pk 5 16 0x43226d23d04958705a635484494ee2cbf810ac992c379e5)
(br 174
(pk 8 22 0x245ed32fdd3cf71e7928bdf6167961e6a67ce909acfb41b21997ea95902ffc5ec38923a4b369f460df3c66b23bb9b4e929add1875927469d59860de6b45b1468b9424c58c4d66e41388bcc579409f6372786935248d9c5d6601f0de9a9461e299d18143459ac951c1d3a3137c859283d873a4bd16b29d35b18c6943aa24d093facbc5718b8f3cc758f210d75178cf279aa193a63e8c2f0f06f38b0e51fb2a30f9e3cb65a6118cc1bfecd663f3)
(pk 9 32 0x2187e5f90c8c599e62968453c7722d29e7d1854bcd242fb35844139e1bd0c2ccb6c3c62a97466b7948e1f516da79a2d599b5f66b152fb3ccf13e496258107d33737e29e575ff8eeb23669a422f02ce2442294960d6d17e565d89410489c8f9e0d2fc797a31b93d0564174442533f17ccff30d27ab35491c6d81bd65048ef2a0d8717b4fbc8348dac0b59252594c7736c58a695fec09797567ebfc4494a92347867f9ae325794b2be4d0d6ac9e9d45a46387fcdc794da661a3cf4733488a9ac848f861792bc49a428348dde1a4f13895c886de288ed696b56b29d058a91eacc6e6d026988bc4797fc167999a2c3fef3bdac43f3fb09d1e2a4bf3ce3cc16c519ab35483c8f17a779c95264f48c966b15057fe2d8ce17d86e62f94376e664b015493c8e6b151d)))))
(br 181
(pk 7 23 0x154e39ea929a5a511267c8c4f02452fef76318fc62af39e548d3ab3bddd48f76cd9914b6e635adddb88b277ad2b8d666ffcff223853cda9723c6e5b94c7f35f7e8259e7435db96c3a58544e637ba7fe13a984ffa515b8eb631611ffc9e4883a7708f8ccfb8cd639aa94ebea461dce98de32fcc53bfb9feb8fa95)
(br 133
(pk 7 24 0x4330ef767c34d58a3b4bbeb23d3a137f359099fdff39671a3f1534c04f29108878456e5fd3c118b5b135f336ace91bbf2ab1f91eedc4e2a5bf21b3edd52b6d2d7ea149e317389f3a1bb591645df8b6d3afe4d52c15317489009d6fe7319bbff3ff)
(br 139
(pk 7 21 0x17f1c68a5cfd169d16d7f48c8f1a21dfcdcf74716d0c8ebb07a467adefdf8cc1af72da5c7ef1393fea90fb777e543670ddf8cebb1dc569694ce49fe307567259e3c5139e536e7204aafff33cc48256e59c54675d9b72dddfbcce5ac77e3a8478d55e285393489dd5b0953d6426b2d96e44f37b8dd16c5015f47161c6233359e32aed8489d043a636d)
(pk 9 37 0x39f3c7602ab4505e53aedc7e91abc6e6b4b98cdaefceff721adc3a5b157bd3c44918981886c0ce60f037d5079cde3563ca9dbf7e3cead93cda72c892ab3ca59ea7f9f84eb11a59d16b3c7ebb792c238bc6d84eb1fdc20dedcd380eb5c376fde43ea43013acd39afcc764e86f1fbabbf01f7378495d3538a70d1dafe69de7f587304635cde76e843fe11b4fe10d8b6e3b753fd629c4854ee19a779afe3b99c359fe51aed5e7593cc63178db376ea211a46ea733b73f789e37ff7e0d7ac8b0d6d06b6e1276ef29a770a9df5bcd7f9a9c99e3f7b98cf2846919cece5ffccd391d2e7ad58f2098967af36a6ab21229903723d67bf3f922c73ffe69239b5b73fc3cf75bbbf2fabfbdcfc15e70273a0afe849c393cad31ba75233ffdddfa6a4e15f20f212dd2e636b2ce45e317d7b99e2344dbd8b85df908fd6c1ac9c62795c2e6fb15fc278b7f9566a72793f13fb7011d3fccf093ca11bbf7092ba13d65b88bfc7fb12ce04b16dc3a73ffb71f87779bf8aae7cde33699dd71474dfc3a3f1b93cf59556c45df8696e8f)))))))))
(br 139
(br 115
(br 161
(pk 7 22 0x1d2737877d603e73ceb2551d096dd67268dbf98def53ce0c09aa8487de211a77fe94c38f865a9faabdfce6f5cdb4ccddc622a6a0c87feb21d9a884eab5ab765c6fd7387daa3bac8eb8e50ed4cf3ef21f490886bcbc738f8f699355a2f6c2aac83e65bf5cefa70dee24b3269bf533610f1c36aaaf1d78aa85b77fa6ab29f)
(pk 9 32 0x693d2b8fa77949f4aed58cc9e27e71ce6ffa95dfa4f9ac8456a643a5b07dfd0ca602796db13ec916d9b88d6662bcc5f761bc98dba573e9eec868487cd8e21b6d5bd729548c2efde3550dbf38cdfac559d069378c949fc971d318dba7d71a18bd766b2aea04bd69729a157f17845097f4fadb5d39d2fee027137236f2bac5d4229f6ad6a434f73613a11cbbdd48455df93e438472d48875b713f0ed59cfbf3aec22298879ce79a89c7f7dd50efbf6ac08423a0f397d8e2330111852d884234d65c2208f383dcda3b565acb856d989d0c6cff576ff2df0847f7f334f8e1dbaf268ed7194c2ec542ae2aa02e91a836c2099786e5348c5e4d78ae36b77ba90ab8848ef44bbc6aa89eb620c6b3641ad58ae1af09e1895eabbfc7422bea9b73ac7f6ade6634307f8c95c5b423a57b1c12c56c284c795c9a2f430993fa14888eaa217f8dc357513bbc68ee86126cde6e6c7f69257779ded60f5d8bd0ff43775551134ae2519358e537e95e9e9aa0d8a853c6aa37198a85cb9489357f13fbf70a10ea7f8f))
(br 111
(br 137
(pk 8 32 0x16cb15a5a311b952e936ed85d2f821122e08ac1e59eec232b9a52d3662734e3112d6ef31b80af845461a7f793047dd35c78794c56d93f1f1ecefb77e3f34adbe109bcc2ad99c3ab413cc9c797b7429a7014b44a4beb77f5497f4b1e2be0f41e3c15c1605b1d6d8a96a089cdbd53c535bb2db031e55df8688a46c75f7da0ad9231c6851a75e817522dadddb92d07ee25a2e4ebc4b1fbec47a85413aa24930127a52e3cba4d9bf32d76947d39db6cc9cf10b0904c1779294da570e296095ea149eaa4a71c13d545c9808dcb893526acc45547eef26d8e979c0baac5a0d3a5d0d19bdc9efb738971c13c5849577e1883d7d41058fa9d738a92a0cdcb72a97a45296b)
(br 161
(pk 9 24 0xf2bc8be734ea31a7ef23954caf693361a6e329b4c1e4be629d0314cabc0a155ab16983cd240ccde385e7f0d14e4a4759d978d9878579cb5b103cfe0c25edb89497e9935b255197d1b4d71ac7ccb39f8e7dd3df86af8e769dda28afaa692fb1c1ee78212d8eef0d6cc8a826fd57a8d3b8d348319d54d23f9461819b741367db088151209315f41799a6206d29683553a47f41f7857d18df87abcbc829a450d6f4eedbcd466f29bb68b5622bed4aadb84d4e36fb09542f672d5f4eb166ce96fc81b4c5583de39f36fe65a80bb7799a4dfba4693519b1a8b4a336e17738c1b71b61749fc6dc3ce3d05ce6cc1eb0824dbd6cc96dbf53a4cd9bf09a1a4995681b4cb0bbcbc53ae3411bdea9b0cb517ebc5653946190d6e13117a90d67821fa78270a27b879c2a103aa534293c623fac8bdc2be1acb251d)
(br 179
(pk 8 32 0x3a30598c4c9bf3a3f12d9766a227b573cae7192df5a2daf19c2ac1560b74b9cfe57a543778c63c56734ee3dd188b9f0ab37e9486a794268b6bcd56d8f19d4e29c9ced92bacec6efc0474e7ed8be96235e3392b8b53e7c675f69961737874ed98edb18d43e9c46d59575e6ae110a7f15f6ac96265e6e719b3861e2875e7496322cd5bd3e9ccab95da4f143655874eb5746e71b4c6933a52d7eb18c9c633f95e7496cc2c27ef6dc0ab16b5ff4e636dc8194ce92646714e4f62086bee7ddb9766a156b145a5847f2518c2c4e33bbd4663974961253699aad2945a0e85e289a98ddfb9c6276dde66cc169d3ba534b38f7e8c27221d091fd7c9acb3b7711eedbc1ae375)
(pk 9 31 0x4cce3ab0826e31a4e7c9ce74b2e32f18ebc63091cf99cc5bb6c207858c68b2e99bfa75c6458976dad8becb17c9fa498a6c2c5e922ddc64bb518ecdc30b09fcf7edaec7e0b4a55eb57da9c3bb22d97c4ee3c73ddb1a520af5e31c309da4315de916b8a7bf48cde66c4b658b5fa7862f939d2d273dc65ca62458c56c3bb28a6ac8d12a4a63c596e13f769b8f3adc262f7e07f49d2a3798557ef550639c5b8efb9f9eee72d71e140abc7b262ae854b51d2f1745df63a4fd39d2ed96e6f507ab94859f8f6c25d32d292585cebc50afb8dc9491093364ae93f8aacb1a82adac5660728eaa8c7bc0c7d0baff167587ed397ae8c278549bbf1b3152bfa3e739e5a73d492c6b125bb1caef10742fe3c30311662d11d8217a087587948696ddaacc7860ee99ce83d21a9db6cc45cae151d69a1fb9652b929c76b05cc531808979c3030d4770ea1b6f6239c3b2b8dda66cd623b9150d8ea3252df8a66f4c69a3a61aed16315937fd46ab09a59dc4948139484babdc536b5a9bf820d3e2caf761aa9de22ce3dc631a096ca23ab8cb3929462563e765863bb83ef))))
(br 112
(br 162
(pk 8 27 0x36bc1d8d7792c33a341fd036bcc43177bf4bcc52b4194cc336e475f4942ceaba357b842eef411568f6c2627db657874c4166434f0ec58d391c2f1d7467d20d90ec3534e8e0d3637e59afbb0ef346261761ca3076a869898eaa3ed325aaf826cd8622b9554c1dcc557b61155e6c4a2bf13160cab0d08434f7368313bbc7f0e8571ae8d8c86584433f82d0126ba5b72e25efd5d8e95ab6f5ef10f)
(pk 9 31 0xdc2a2fa1592e91494c4314d2529e2485e7102e551c2faa27c311d7a1897c75ee415b68f77f7f01e3aaf1ef55dfaf9a48f03ff56a2aa92d4aca66283c4e2faaa11ffa30bfd18d13fde3bfa307a6c579389f2b4511485744784f292ebbc9b178aec8be211cf8134cac29b66dd54a41e26d2dee638744557463de189c775915af09fee4b712bce2330c5550835e508605d183ea8fe3b8aab3594d9ee167ba6d1c705790ceece59cbea93e4d213ac7ef72be5cbd2e95e2f1999b0e523a4eee6c8a17444e8244af6dd1f1cc92283b23779cda6c83d4a6a93dc682ba132c259a3baabf85c8f268bc172113ace335f4abee5577b2c26cef5e638d43ff8896fe5b647b22f18b6a3f84aa89de2be5417dc71d1d92c7d095689c2ecd5feaa4640e188e432abf934e211d085e3baaba1dca45b75e13eaa0d6536948378ecf2bbdc297f71291da92d4cc4a84af156684938ae885db90f41b4c7d61d5a433b21d50b923152f2109fc7551d85c8f41f72bd7a658af4a42ba445fe52918ec2cd0c7d1728b8bc3485368323cbfa46422f138fa335f378b))
(br 100
(pk 5 21 0x39b22692f49a5f779964d9acd3a5c8e423149afee3dce8b4301)
(br 120
(br 153
(pk 5 19 0xe4ec85764fb1495fdc95ff423cda5cb390939ce567389e2ca9345e15a6de647afe63)
(pk 9 36 0xbe846d6b5882d2e5c64d4d98eddf9fa4eedcab5e2f5f79936192bb4d1e0117418ce25b4b9b21a50a2e7c857c6734b9b254185ed4e763253d6bfa2c6354249f42ac07dab3ada6831daa487ce339a4c6e8c6b47bab6e4f0dbd78bc671fc4d6bc5e3fba319d7fc4af709e562a75dbafe55f3058c5a6423398dc89e029757ad49495f9c617578878e466b93670c16e3c1373a1253b81e4ae953eb22bc02db8dbcae313192b98477259615f6282c53b8c86957173633a0c79d576e3b1f462837390c7192dfa1334e4ab24e4d2793e8a05db709d09e2e6ece14eb4c9f1dfc34538f6b419358af37b85c876a3fac91e95dfa9195bec34aa94e03e849f5ffbc23bb71a42e3cbd1547119afa30b5814b98ae77b8bcd68309d08769d6dc5f76e07c94a81eeb1b769a0c5eeab23bbc5dba3c3b9b7078b8db86bc485dbbdc942c4286e475abdefb222988529cf9bf7363fac92c2b21749c7a2be9c8191eb2447945848ba60121132edcedcbea9167608f44ab36c07c9a795c2130bbebaf2ab9d4c126ab852319abc76edcfa7d62643c2652c34556d73636afadb298fa0f79935f4e5b86f7e517536e2f298598fa5e80f8892d9a7575f1f0c211af469b))
(br 102
(pk 0 0 0x0)
(br 121
(pk 9 36 0x11e0e9897d2935b6ea2fb150c4a4a14e811b7418ec2ae3fbc8f2e855ac0287c931754d539e464f66cae254d929722db0fffbce95cee01852dc4a6d779b8e7414ae772542bd64d04ce7078ecf2b9b029a81f04724a6edf81bf3b9f10626d2510e4faae7af1441e9d278fa532ac9cae01f31b7794cd8fefd26ce5cdbc4c63b934b73d635126e6dce044dfea093c2b449a6b31ebc4a26c5e353be5749887aa5b9de6e09a0bbf25427ade36a0bb34e7a70798db71503cddf4e3e93f8f2dde72b9ca8abcf5935ce4e4b41e63bbd6a2173e21cb733754f28ed9a4a0db77a6d5e21f1139eb1dcac6dc6e749571f9c94ddbec2e3af397d362f7893784727e83b8e3379bf5aa461aafbec2e4ff703caae3e099b1a6bc0f0b3bc6a9a9de0d4aed42a32cbd5e1a9ac4defb35b1c6daa4f42211b75f0b9afdcaa2fe3cacdc2795c794eedc7666dd3bbc15eed041e2ac2f7b9dba1b940ae675d3f360c4aada9d69b9d0a6a823f83dcdb7f2b86dd0f8910d69189cbe6f441bca53368fe41f0907449e271f4e1e3c6dcd25f3b222aefc022881e3c33c99064cbbf73885b310938defe96e5d32ea89e273717ccb27a0fde57757898c9b1a1dc94c14ae3f7d85c5fb50d4bb7f)
(pk 7 27 0x6b4b929697e8dc22be65b1c9b2689b257426b27d8e56533edc2ad098a93d2e42aa4d8457ccb1bb1cd6621dab554d38de09555eef228446d908dc5713abc6ef336613736532576e7d5f45b86babbde566a0b85fb0c3f855b611f749afee3dce1d01))))))))
(br 137
(br 123
(pk 9 28 0x2725c70aff465cf7f19bf29c17d6854fca4ab59d2bb9b270e8ee6cc0e9aba295dfa3f78854486af9149491e2bc7258efbf9b47e6ccd62b2e138bf65965982e6f9fc91c32fc8bf649647a5215ddb2ea8b8f54c5877ea4f2dc5af8cba94155fc2b29a23cb6a51af63974d63179def54c924c16125675e4f5b6fadce7beac9ab52b357d18b04cb45ddfe14595c5771694e7094b026a8aaed04bc3b916e74b5204b5f1eefc6597dc2b7ff2c879a364ff3bace158b5542d79571d52537364795e7fc5b58ff0b1a75fc66aa13271d85ca2550a7ef9736531586b148ff71eeea4b1e56b2985c8b5d429dccdb4d76e6de58a4d15a2859a24eefc662a3a2e2315fd52126b2dddf9176aaa850b31f9b23c5fc2d74e92f5d816cb4ab611cffaad5bbfeae3c3a95ce3cac5e65974b8ad929c7f6ceb2ef73d)
(br 115
(pk 9 25 0x2b0a1dd8e1227e729bbc5322f19ce9b3c62e1b9ff7f0927974478f18f6702fc7b5927542bef38fe13c6145b474bbc67d3915697f532525e57a6eec2bf8f15397db7ec72c9cffe1a8622b87409ff7d17b84188cd8e531507ffca46b739364d71fe31ce6ef1a5d0aef5aaa9ce3a6bbf89b0884aaff8b88a55ff5b6bf93615f4ce3d0a4d348bd5a71e0575bdea7785d62d33ca9a8ed5ae138f1d2cf8e08bcbce71eba2d9a7cf541d531cee69a1565f6c77fe33bd8a2e3f17aa807b71f4aa172287b84b526f4c03ce2d45d57b6270be521298aab9c7e5317dfc16caa16d45e22cb0a82fc788aea1164dc3193137d371f59bc782ac67621ba6cbf8ae98ef25e3c572ff2d39ea9c7817e8efd3621e3d4cb55ff5671e71e256daa5ab588a96a6ed65f52926c05df8db12625745d5b1547e37356b633092acb11c6cf8f3fe4f1c4d80bb777ed5afe6b71fe3cf2d57f78d545565a3bf44e8329bbf790b83cbfff8ccd65b10915dfb8ff374ae1aef405e32164d64843a70ede51f877c226c2d698bc0362ad14c743759c4e851254c97a795e4a61d2d8cc2623ee011b894af3804446fdb9ce42e113cb)
(br 99
(pk 4 11 0x34d36220ef3bc63b8488f5b09ffd060f21)
(br 111
(br 157
(pk 7 27 0x7d9b31c4549e5d53244625cb8f45db9d84d673ad0a794a248d8e44711f9e50984e54224a0f3ca13781adb6ad4c87e6211c708de7c719ee0e33b1fa4c269613e9c5926b70dda4225179516e154a577e93c6e85639d64ad5a5a131f92f9cf751125c2e75e91604d3869c6e6ce88512b1669ebc62d33494784056c2a158b123489f8f)
(pk 9 35 0x70d79d645db1fb299d0ec4d6a69ddbbcce7f72ebbf25a4cf7bf9e524ea9296dcd676e2e09731af8f289ee559607fd81e4a56f1c45d7bcb56fb63bb65be7a2dcecab5fcad3b2588709808debd5993cc954adb4b5ab34bbf71ea293090a82f3b29244d273e7a1526aa1376dc7955ac3b5b1aefe0778ebf9d6efde6bfee7723946ff613a8e9d35bb39dab348abbf63b8f3592d7f7b9cf5993c12b6ed9cecfbb1764514130a5b8099c7375d302c22bf2b8e3c4b9e08bb5b8326d90622086d9d8bcb794b8f1f446c9ad55ab2ce385f0635cae5fc3da68531ecec3935ee1dd978a4586cd7ce769e29ccf6ae05a521318a15df9b6edcd3955742b62ebd0a7398bbca65b8dc6061b3a2d3672bf0e75252169a09355ac4d348def4b0eefc4d5dbf95e3b078d45663bc7f718a6936e54bacb2aa52c5099a7315ce6fccb3b76eea4db0dffd386a6934e131bbbf1fbbc2454e765a6955ac6cd740bd3b213ece69315ac94d9e3c9c77e7bf41e1a9cdeec771eed82ddc7ca4558e5d0ab679e1e5fd6b0d41ab367e8781e9a71eabd27e978303b8bdc2b92bb2c2ccf22d7f1177e76c37cf49a179deeaa2c653c7974af1a8fdde1773179956d60c0dbf5d962cbb21e4cbb2e3f3dce519b34da5))
(br 112
(pk 5 12 0xeb299a73483d649b5e03e0b0f7f228b297dc3a6b)
(br 124
(pk 8 24 0xfad05fa1621d290bb4c04e7188dc9c390b78b1dded3530bd8e8f77e1dcd2e6c4397a968c5e247a57013666fc7d09acf1f16c74a4d3b8f5abf42ccd2478bd715fd5ee6d2d2583c5701677d58b2da533397f973c48bb29b22c23f8ffd13a5a7943f8522e4c2b2e021bb0e479e50db011fa74541e8577eaa97bfbdc39d9e71797f7b8c45e553f65a500b3b951fb1df602edc2ebea3952e3170b8f3caad77fcb)
(pk 9 34 0x17fc6479d66973651e14d97529366e589c8a0f0cdb2a03eb5ef23cbee1798fd29e71f625e5129e3e721c949e3a37f252122777e960bcc7bb7222ea52e6de24577ad4d997c4a3bbc48ae6d674d92d7ff571ce971c3ac8b9b5934a4ddb7883c27e709af02ebfa3f0e1a7aa22d6025e2c5cf4b68b9b07afe6cdcb2289c4497c786d367e3139cf84e2bb8f0d44cb0eefc229b7892c24083679e3f0396cea222029373694bd0af3b34af2e5cf73b697cbfa525d2fdc4cf1fa58776b2525d25ad4bd01c77899e82edf7b14a3cb12898b114e706a966b1571e359106a5e5fde5588ffe30efc5870792ac25350a3697a13d13c754a31613c98aa778e116b1f5db292c383d0bee71ec384808065a27428979f562f82216e59dc276fc7266e59928674534b4c4acf13caea64b48a4da2d04a671f2b8bd8a0b49bc5ee6e97)))))))
(br 153
(br 123
(pk 8 29 0x5f77d958869b73c82d5e1a4d0d4e672056fe73e6c967eb20a3c9c36e7b81dc5bfaf9b5db915db4b4a7e45f47ac49e775a95e09cadc48ab28556857ca5a4b299ee9fba0bf2e4bf727aa56d8c425c2b15a9ee8f5b8ff0ad9f2fd0e66dc9be42d624523d6a673c82c6b347f13ad4a63bbf576b104fbc3ab8f39ce9a749592ce7478cc9e4741e8cf75c40baf7faca52c4bfa6ae9fe41ef23cbcff02dfb168506d1549fea6122b077a2bb0984ab7c9745e2547ba35b05ff7206ef58bb759412294cb1bb09f563357a5a2f23c5f4b28adce8d3517e52e4f2bd28584adc7c63d)
(br 119
(pk 8 28 0x7bb141ab174ba31e84f0e0b57d211fc6d3dcdbdabfcef3134abca6188d42acac4763d2c4096ee8cf72245ad81686a9ef6d8769a4597d156265762b21f10a6d9494126f57834ec838af7f18b712691c5adb78ce648cdbb9b628d70fb955eb766ef006a94ee17b9eb2d88946530dfb3dfb72465b01389540437cc11f73dfede69a39bbccf3fc3a3c762a62d5a5ac391435e5ee5514e2dd52b164b4280a5ca63d1f5e32105a07eb17d60b21cf1202ca81684fe4d78d2e1a4b5696bee51bcd28c3988ec7dff062b7d193cf5dfc1d9b73c8e00a3c36d0b543b67bca19a11ebb6caa3bbfae8f58f7223f3b77adc26934e3d2dadb0118e1c79f72e8ab84623fa573b0fecf7d64d62bdfc7cb)
(br 115
(pk 7 26 0xbea8a7bfbb75a85da684d2fd59c5af3b0e34e5e4bf9d934e5a57f18e55f8a25761d6d9491d80f96ce6feaa1b79e1dc85391561253198ed2e03e376ae4c3a54e71179412477cfc221792eafe37557ade60479b49d576e17a12e9d6f30dbf38bceb19bb770dc67d3e78f5eac759d9e7e34d9ce224993ac506da9b3e72a11629f43bf18e7e95a94d674c134273d51b772f3f7)
(br 173
(pk 0 0 0x0)
(br 107
(br 96
(pk 8 24 0xd5f09fbed5443a0fca85299f68f7b9f745e6184540de2a27bdee39f34294c30bbd59a3c122667a5bf9ee72f3588e7edb4b2cf25058bc96e59b72fe8f39799365fc6bac2a0b23c3470349ab37b9b5cb3fcc2bd19e94bee5a46e136a4cdcf37b9108894a89c0816795ab679345ee10ed1e4b12a8dfc2b8a158b7b88ff30eefb5ef8c12550d3ac47afbcc266111e3b09bece24d97a6d11428ddeb2571b7410b78beb258fbe11b935a65f4794e37e9aaaf788f933bcbcfb1dbdf960d06d513057bc73f70a8dc51872a22a203e2f72caac8f59cfce5aec07df594e0db39df549a8253258bec46dcbfe6154df4697016e5ac45e7718ba31f9c36709ea8bff7a3c3ff10dd2817642a3b15b845e3f856aac8c48f6d2a959c5ff8557f132a82de51d)
(pk 9 27 0xa4afe58836cbff08fa1376e023092e78a94c961a2e3313cf3d343084c663b87074cf23cf298c5862e16d17e4c1ae8dcbf19c2f18677f3cafb2f3a334e370de5b875cdb3d2b9146123d7f29a09b33684de64bee29c64a13366adef0b84ca362beb5936645416afc64bcf0d06a684b9fdb2fe5e28dfde50ac98375f258e9450564a3fee8ca2965b25c89452897e3069e8cd6fe78db3058344fdc2a1bd74fb1f697113362709b9b95cfef585fbf8c23362f09d8cf5d1570beca678f148bf73c7e66285d1e23defde76e3f1522af9dbb14f284d16478d06a69eeb6198a8ee9a571fd1e4b1560fba30eee405feb3bb726c4436d6226e14b13974b68e9479362a3e9eb0db113b0ec0417e8d719eb7fa1444b726c2f5fef13868b8f3c2f85af0bc8f779361a2739532ce9ca9366a153a15edde61336669c94cf8bf70fdde91bdc54d3594e9c92ca7628bc4a9b2f8c79b30fbfe530ef4cc588f4998431023b2dc742e3b39ff5e9ad17364a7b91410eadd5))
(pk 8 36 0x5af8975ef71cde6fc6778bb75a82dd19993d3a38ac9a688559d8bc2494ba3f9e545b8409fbcc4a9177bdfc2aaf3f4195df645862f5a6ce1f319f044b7ade670c5a4e992ce08afefad232dd8ab8c27ee4d2e9e5175eb3b26c68271899b4280a2c68e8be22fdd05b71fbb722c27cf25228cf5fb2b8fbcaffd171ba35f5fc04254c8c4260b1a0d29913cdbafc11d0a92bf476259d746dcbce8d6a746556256f9ae312e78699f5eef4dd5013779505ac92c8aaf1de55f7cb114c32b8be7e2716065fca84d2619eaf46d58c2121d0cf71257370ac5a1437abf99b95d54990ce448a2b13abc95dcb4a3424fbd65cb2a5192b9f89eec7717c2b641704b51d8bd649536708c201aa4a4d578689d2b8fdf6f7f3e7))))))
(br 123
(pk 0 0 0x0)
(br 157
(br 119
(br 105
(pk 7 33 0x758b808a94bc5ace1269c8ee8c9e023896e765db17dee2af33685010959d2d7464f78e4cf18998aaac8b2f39a74f18dbfb95057a4a3edc78c8a105f8462f8fbf189c242fd42bfddf92deb11c878f16708fbc59089622f5bbf3f05c7de2d461f9fd1e2e8ba4423e2985fa02ff11fd2d2fb0b3fd8f426613dc9ce65d15214291e038e63a18bcf5f5)
(br 204
(br 187
(pk 4 11 0x18f1e2ef10c7153a13199e526f77efb)
(br 51
(pk 8 33 0x90bab13cb0dee338b38f175eb094b05fb338fbe8c49a25c8f16a9c774648c5e2d3a73dde57d67bcaef27376e5d2393dcd8a84df6efdd49bdc2e3cf58e6f2bc573dd0d719e577b7289639425cdc589de4b6feb24d2e132b8c5dfba8d257692dcc271eb61a7df14c73d0da3693acaa4ba4b8b09629112b912db431122c719a74998565df9a47af3e32599e32bac849379cdf61a4d0b0f71c6c723cbb164d05babbf7d8a9379a564b669c8ac5cf)
(pk 9 30 0x12b8098baa599b7279347ab222efdd2f70132bbddc799b5912c5f3de55a919b714f5ee933ddef75195e9e0e32228d362c7bc9a75e25d34eea9709917c780b85dfe38613683fb1c2b91fb6e12ea525bbf71ea974676d3cb773697532691e8da06db08b1fc618fd97122ddb2e91ebc7a025b092596ee8c45df8278f1a259e3c71e86e6d8453088b5668c26448177bc5bf5debed8f729a5cd92c7777e5b017465bc31e51996e1378d2e12733dd2cbae122ecee93df3c163ffddb777efb7ad5e2736ae37526946bb3aae34719e5574379ee44264d24cd0e2d6d9a77464f0cdeb2dcb6e10c24d43348f5e5d1889eb59e3cf1a58d3fd916e10988fe374691bede5fe4bc722c594b16a90591152bf57ee132e85dc2fb78dc79624b4aef2fb34e6cf3ce7ce9579744eb94d9aeddb0ae45d96294e11f1835ebb89fa4725db60588adc30861b94e7d5af269cd99a37d96e7ac44c5d18f45d866919b05ee34ae7ac965388ba310e18bf49c9a45f9437d96eb25d34b691686b638c09afa0b1c62c2e6dc548a69cd268d72ae30b8cc20b76c4e2b99b34a53a7cb9b22c6195df612b6e3897febb2dd52e8c7b267d)))
(pk 8 28 0x15221152c4038a2eea1a62efc270c44bd671e7d217b770a5c678b84cd230b9b3caaf29c7a2f4e8fd1c0993867ffb8f282a27f749856462afaddeafa13264d23dd45e6103487dc929d1c4ed8984437bca76e7957415ed84cbd3f3dc663e8e213e1c3a5c7951c0402af6788b2656dcaa911e3d662c3f91c9622c5f18664f70a5ab953aefd525e96c26984c4445f430f0ae53154846224d437fa46eff8f3dda73dc054900f9a700f89bec44fa2197c7)))
(br 115
(pk 9 30 0x24c759ec512db6730792b989e47f3098bc23bcecf2bc89f9d761571f5e5d3c9b73f76e7792b98b842eedd52d599b5dbdd2e4f3cd7b8ff195eaadf64ae3dcfef1beec50936ea71e1f4378b84deaeef3142a5c1be4c1bf8523b3861420bc1ac4e6c62ba9d76e3f6992617187dc2a0922b89c2b87f701e70c224a1404d3862f21754f8fecf711ca6cd4284dc7b84b686f776e9341a5da76779423e9aa5266fd621756a14b6ed9f2abc8443e9f1b0fa5c3bdf888e747111b8c52669c13d7f1e2142bdd3c7b9fda5288e4b9f8dc62c385cba73d78a909cf062468b3ac487dd18af3aed525b4283af28088845ee5b5dbcb0e42cf27a534e0134e2afa7736935db355a3bae504f564a38a5a73a3bbf548cdc242f712e0618843ce7211c52b92aa5ee9e23e31d44d35112521109a71bc7e387f8cee6ceb4b985dfbc9df84a4c1337861f50867a971e1fb9d1c12ba2235eb)
(br 111
(br 161
(pk 7 23 0x7e879fa3f206ef74ac4a71790d7455c7ac7f5e44b5a315195b0716076547f163a45a99631cab243690ef85d4af751fb842e9d39aad3aad41a46966e90ea89e528f7e59cd5c68fd28e2f3c131576fa626a2d6496850116d1626519d41807bf38f1dc718e133b11061eff84933fe7)
(br 179
(pk 8 26 0x30c58244e9de703fc5a50d9cae6fcd393bc92376c132ce766137e6e3cd68df4c4f1bf396fdce72794cd217058c4ba3f7d9102acb64ea52e27f8b3484ba950489fbf7da4fbd67837d64de1d8de0df8a3d3ce8471c1bf9fddde8467942b4c9ce37e12f47955fdb9c262127dbd6efe8859fef9c08d99fa18b9d063d39595d2d1bf3664e15c3bbf06f3ca17442769cb673c29f605e4a2153ea0e2c741bc13355ba4a7af2cf060e955695fc2eff8f145ce709f424a61f7b771e1ef165b255dca1d9323ebb7c3827a825e065b1f6ceaf288bf161033b49f39e571ed98a604af1dfd2e3366677d395e94ea2bc3)
(pk 8 30 0x1d39c0e527896b7428e8dc24bec88131564ed31d4196e679b899569ce9eefd3542bb65aa588bc426d3ef24d8e97dc246dcc43f1e5b562b1f84130276c6218a0ec41eaf0aaf8920ee3f1e77e2dc612509932eb1cc5e715758303251f86ceb4945fde0ede7c157060f73b3c1c6241dfd2b4ce515e8ef9d0212b6e462ced95a4e226cc3a5f595a8bc621334f6f2b81739e8a15a65eb1c4e5bf739c8b8f0e9c79c7e3989871f88b4c2efb31cef84185c78abbfc761ca3ee77ffca3f3a54939cdd558ede2adc389ef7187d09224a020f12c747f1636eef07745160dfa64bee49b9cfc622d45dd3c7ac855dedf9c78d5f7623dda6edf785c943a31579e51fbec1fdbf918758888eda7e4950c7f7d92deb75)))
(br 107
(br 158
(pk 6 16 0x312751e7f1874cf6d074dbfb9ef0a788f1d84c316184049b189e5973c72d008c7afa4422effa32e8e603e165ab856c22139a79d2e6d4eb0e274ede2c39b709b87a30e9a7ee8b2e8d)
(pk 9 31 0xedbf1b739c779847446570762c5c6d2531dca336e8a5b3d78a4aecd827c515ca64309efcf8a69c4ea71fb4cf492ba9212f8c9a4de0b36e5bba30e98a6ffdcba4d96ddfbef4c3514e2938be202fc78faeddf62a931d778579d718492a89f644527dc8b1b84a5c76f7251151a71837efac0b4c16df95956969765739bf7a338f78c3a121327070f472bf3bc7df9dfae556a5a4aaf111f5446a3dcc2e3cbbe20a62b44942611adf777e1d5b87baded5d1bc5eb1a7eee3d6c6825eb77e133ca1770a74246e973b7368b71e0213c98b71f459a74e1a46b5585b9f65700f3803623089c26bebb70b859ab45fe339dc7834b7166963b7473cefd5a8b1d0e2770f58dcf288ad42ea25bbec5e8e3014bbb759c932a1f4d999b26f29b0fbdfc6738ea2c696a4a388cd7d0984a58713b87cfe79774cf75b86b2257e778d44f596ee8cb61e34e754e31562acbc45eeddd98fdeebe888e986b2ef7b9c22b622269c249cb17bda869f7fe33ca05c782bcee8c2ccf746ba78c76d3788bcd3524162212b49167f1bca694b9df83c24e63169adcd38cff73ca0f699cddea5deb3bf389e3118f2b3f841266739f86cc626de74d56435f59cce13f1b37951cab941669c74ba78acb0e794dbf1e615f))
(br 161
(pk 7 22 0x31c03444415d4fb64f67f1e1667953a74ba3e7591ce52545c78cdc23e85c97dff8c0ec5c3a12b39153ae123cfeaf0f19e13e3e2cf1e99a6f59db09afa7acfc1bdb8e7f1a5afd3480875d1bbf1f937a74a4b0e76e370126f71ee7746524d29d77bbf593bf3f9dba9516c6176e02470d078a88ba35d0fcbab7)
(pk 9 27 0xa22d6891e8c25ce75a5d26309151658815fbce739cc3d22d74d2ce66ddc78618b39ece184bd2f2b83c309ce8b1a51e57114b92e4e4afdb9dbadd5e840b3969160f699848b3eba8b95e43836cae97e7a3e32e8441e51b68cae2710fce2f2fbb70bf8c96eacdb71eaf023c6308d1fddee769bd60b7510f95ca64b2c240ce6b128d8e4f45915de1a3a03a8514ba7940416676b67465b1fcd2c3ed856db8f26ace9369b9c3a0f7780802b68b185ce7ad0f6c51011fa5a308746b9c1eaf3d7fa5ab9ced9ce8bedd2612e723f6d282e303668ce638b32f945e3692c79b1b49e5739c3fa158475ad5e5076a363b9f10bb7638edd562b2de84a12edc76e8d2d26a8af131d1e73af9de2ccb0caeea81877c7962423b74258fe849e50991e7f2571665f5c4d982658cd4d9ad4675c6b2eade8efe751b36d4cf499b02795fbc2e43e556b57576e3b128edf638a9963a8c12bee61fdebcf))))))
(br 119
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 193
(pk 7 24 0xbf9cf3cd6795c7a2d6a7f18454bb5a9ca9819d18c2770efdbef2eec82b93a5cef395b8e7c44412fdfbcb089d7f0c2bff99ce24d23f3be526b4d417fe7782d674a5231f84612b65ad7f93ca52bf8aac8ce53348acb72db4c1ee6f4d4bde321)
(br 161
(br 115
(pk 9 28 0x3f1675af3846e1568fd1c5af390aed3ce7ff34e0538661e75ca736dfac55a69cec2e3bcec482e33a2d589df85dcdab47726f6fc7e8507f6ba618ff886a4ff1d930c21d1d9f4852393d6c0b812201061eff9c9e3177b8ff186771e3b67bbdeb11d0c2ee3cb64302731b745214a66233e19a718f8c4453ef08ff9def5f5214f5bbfedcf269749c7967aa31b8d3a7387fcde9bbd624d7fcff830c23a024369bbd6a85d468f2862172bedb11fc7c794c7d0c3c2ad1b786b12d587188cce552375937e19ffcf2f3833e71857669c6f4bd23d31d5a4b5af1dedec3218c39e7fc18611ba5223baf9deb167472d4dba46b11a4bc09693db8e21739abe6f1ac59e4acd428acc2b2ff0e31c2b567b0e617953aa93f4a9a70e86790baa2887567ceb2092b5e7d333ffc67f3d485695cd9fe1e69ea9fecf77e872615dd8d3e7f20879f4c89dff98e6e1484478f2d9e271e33da977fe09cb43171fab38f9182666185e5057cf04ca82b8d5df971864a159fa4537bce77fc783a949af8a3971b3ec8b3bad52226b558777f3a2cfe369c797cc08611b7b554bc9e3e3590ea4c565f1c09178254d871c466ad935495e347d1849a55225b4b90adb5d)
(br 107
(br 133
(pk 8 24 0x2b62dc79ce944ae1d38b1fcd325af9c95575662c3fa50ffa655e117fbf3b0feaaaac723f47945a338f453b7968868b57af92c09dff39160271ed3b9fcf3c392569d529c9ac3acbcddfb8f349a757a156b8e2b7b71d914b896e3d5e0b50c547d1136974772907fa6308d31c76efc490d19c94b1cda3f154eefbce3ea4c6e0d17b4f8421d9d9f55dbbc45e948dda6df944545c86ba4b329d0bc7f46036abbc774a5e62ed9da62a4b3ca1517a24d5b8b2043e8bbfda682ad5b)
(br 121
(pk 7 19 0x1a617cfd386518354e7c86414b1a9a6a704d7439f3ddbaa048672edabc8183c5700f79fa861d386a823ac5c5e0f2c47dd8469d4fe633e1bcddfb850477c706a76ff7fc552f34f3eecb531ffdb3219c8d259f896ab3bc42f6cdde6ab36b34d3789dcaf1a84cc33fc742ddce6abaacf0ea5255e3ce3cbcf2bc61186fbe99a118eff58d3edce63f95586f8b47ad745d5a8d5f)
(br 112
(pk 5 14 0xb25e1d28a3f36d5a4777e97a5b84cd984b563738f532ec341)
(br 165
(pk 7 22 0x21ace5bbccf5beb2ebc49d41579a72ee78e79f7102fa776e851ba0874d278deb499e3af28b0eb70c3db8670cb9ce976cc25add76d41d074abc65af7e67f98617acba973cd6e5e7d3ff89ac3185f5bbf2ab58ad4b51d399f95630fc37305dcfb2b529acfb0808e787e2ff0d4a70d7e893c630ac4e4d23176d292ebfd2ec391)
(pk 9 29 0x3c651eddfa9371f54964d6980b0e8539be71bc316e311b8e8b79720a1c590c49b0b0ee71f5165183c3bf172ef36e7014783b8ef36994d29164345d578c9aef7883b644df3027cd826613cab3e38bcbadb83a2f35721abd2677fe32ebf4247d7ac08f30d50bac4748716b21fec245c122cfa45a9935e643a22199deb2abcbdb16a2faa7adb31142f47dd82582c71d23cd99dce6c77a2d4ac7799aad1e0bec2737712cbbc05c9a65e66cd20c2771245a6dc22da64db855d51b772674d473b0a7e50ced39d1b734d678b5df85c0bc59a48357612688fc389a93247979fc1d380bf5cdbb677e8f1848a6dc0fca23d2ac074fa7e625b5588f372ab367947e4eca562a63ebb551876aae13ca33c78619c8612e1ec21d36e478bc9ab39fc16bbc9565361c13c728fc73c678678ef8874e1566fde7b08bc9b650482357e8ed94d2615ccda599b334e966a5522366d25183ca7ff01d4514e5b81d15de61377e4d45a7f8623d29a7e6c47f897cf90f20f9a5deff1ab8d)))))
(br 105
(pk 8 31 0xbcdfbb619dd185c33a136e1fd7c43e357bfce6fb71b7efdd45391eaf264e6df5f488f6f474f464d0b881ff9610e929b705ebde32f2a87fa219ffc9693738e7e31cfa3b513d8eff5799a45db2eadc3056e8e1bb6c737e69caa95cd9617d67368ff12abccbe9373b4c617f9b776dcd91e4a774b496893d52b6c62374980a5c45c79cdad9ff8eea692157b9cd3f184cb615f2d5b33cdfe771a630f9fd61fcb72b4541a090ac7bb16d26259b857239eb7d61613ffcde2be33a0c2fbb34e15cb61af46746770d3e8d7cac2faf092517fc61d23d05cdfe9d44fff41a394db97c2cc5b4abb413b730908d9f8caf36682e6d9abb23ae242e77ac366f10933645258ce7f932477d647c33cfc62d8ae35741a092b9b5dfe812ff8677014b887fefd1d8b)
(br 103
(br 96
(pk 9 27 0x3ca334a6e064536e732d5dde919cf9868a3fe388ee75b84a64b23a148a5c9e69892a247370e5e54b9f8118179b0e33279b49375a5fbf2c44433919d8fd94c581bfeefd04a66d766f31301e55fb55884bbf3fbf09ace4f19a5c8f11309fe3f19df493228e8f843b47e7889e9d0a974133c0e3964a8b94daebfaa24999b5e7c5858eefc58f76d62936d3bec9c945df9bf17a3c08fa120c2a28f9a0cf62a247bcdd47d2586927a631e24db6d59a3bf13240c09cfa147d7529966d5a3bb35451fa33bf4f288d2052d7992d27fe23a4e2c229b409d1c291c89264f3faa1fa6dd323d64779e823cb4554b1efc350a6927bd62ce7d63313c723c5e9d0aa8b4d7d1852d45ba8be4b5c630feab463ea82f02b39358e58bca69f0a4619f66269c7cce97e9d5496c249d892ecdbcc30f08e2019d33d34d243df9ab012d65e0f8c2d51c7d70b36a8bd4b5d50ab6c70a7dcaedba3678051ce6d2f7e2f90e91a2c66d5a5d293bf371165ea8bbf4176621dab1be79a565fe94951d)
(br 186
(br 120
(pk 7 24 0x3bf932993b71e4a5339ef337e2c736c6df57edd7d14cd8c1a2fda645445a26484d71061a65451cba74b4871a657e66cccf516924de9c95cd98ef32211820458ec23b4b11c962e061020147a2fd736f03299edca2b7103932894488c35e7ac022294235a1183670bd62edd094c11cc205a61741166124fa059fe8cd1563f94dc792d44c2178b)
(br 126
(pk 6 13 0x5bf5ff2104f3ce3ff44b8245a79ff0a2e9151cedcc22ee99df8b88ea26d34ba341930779eed89)
(br 51
(pk 5 14 0x172ec5bb61843ea3e79a405d1a4d2d428871a425b504b7)
(br 90
(pk 9 32 0x5fedc98ee6cd3a1b668c81805146cd1de667bd3ab52d7d39cf8e7355e0b9100c284894b5c72f97a475b1a4bc02cf116b936ec390abddfa756a1bdb05d6c5eb176e4533847ada0a985ca973e2c1d128756cfa05e08c2b142abc5e2364037b772f46336cc27a74539f1cfe6ab4d1867b894d2d1f444030a01f37d3a2d6482531589366de896b36f3c15d4d5a08723f6d5a5317a57461285591bd8276fe6af5b86f4fa0d5c6045f1d590fa21c349496ad29adc366ded794e83fe12d6cd7d3539f7529928874120add164724f1c22ba2f892ce452f59a1d5b00f46129f4b7138cc759c7d7541215f3e00c5abe9bf18516cde3d3c258e8556c30811f86685c74a93c535b23cff3f25a5a222b8556ae71ef9415e743b24cb64b4b59a8b4f95a62be386fcec2fdf88a4793a0d23e6ba630bbf248b69691dd19610bae83b5b13d2d1d66b662c23b3249e38888872dc2370f6e33ec411f4d92e21852649c1ff4b4b28e1a4788e2ab61259e96ae806bc48028eedfcc022268c34234b55ecd0db39f70b1db699)
(pk 7 23 0xcf0c26d4110312e6c15ffc08fabcf84f1073c486c9b25db86db355e1d4299b2d889fe23f6ce43ee78ed266dd9ffeb891463dcd9dba585c2a7d23876b61da6430b687d852bcbaf33685c8849cd8b0ede791c6702cd73685110e96da41718ae0ae81b9b579c9b73681507c7d32496cf4193e8cb7)))))
(pk 9 31 0x1b33fec62ddf85dc79c7f4645c98b6b8efa747cd89e3a115d4e9e5411845b0222ffc2e71e9379bb70cd8e7d7ffcde8cf16479a52f8728f460cdcb4b62387021d9747eefcdbb1de65f014ea4dfea49cac9877f9b74d22d08b523e2dd18ef6cfd00459af9783ebb67948ecd05a725a984bb16f371e76f1c8b121d81cf2c56e259ff160d29c29d29ff1fbb70bb3cdee1c5b85a5abcc76cf0de8c694d391a51e42b3db0b317bd631cc2330d45bb74e9eb708bc7f1125a885fc66792bfcd992c263b9bbb6f5ab43786e610927b3494adcedc2a5c13392e9d826b8d6a343a7d3bb67ee7f46185e53ccf2a38eb6693d3a47184711d974f28f5ca489fbe30ec2e723f591784a5d2d110eb34b774654799847d27874571ce13b7e69d1133cc24b1f8cdcf7949e1af18f2e3d11c3163eadb1122f1c1379adcc73afc61ca74cfb73b7373b73f04c7e185e5471feba3f368de4c1c9dc5950e8963b19bc62bd1d3211098c26395022522ac7118b5bd3)))
(pk 9 31 0x45b6e5183665ebe691d85fe2132edbf2edb7399b0e79155e67b9c743b5b2d59fdb19f8e94f32567a6d91df907ff5d4efc34a30ac72f45ad85f4eaf39f34e24bb72bda43a6dde06265d4c7cf15a3a772b309dd8931d850ad281d02cf5baa515b87e31d585e638aa53ce39f9913f4a25569c085e9e4a850d25e447f0d32afcf8f39ddf8663aed9fa673ceec265b96c2be3c34b5c725e116a1df1ebe71fe66fd183030d4d84b036fc76085af0b8f2f55011a63b2ef9c49c7ad89497912edcf5a11ed954eebe59c94b6853385e3f957cd2c11aac1f01f3ad0a37017997ac3b4d4c179d929cf2603163f4e3dc376be9d746968ce3f84cfd5ea524a77a5929f312d145369cefd5585408562f8dbaead48ab24b3b71ee769be9eae79e69d13b573ccf69f0809e534f6e387cc2fe3d5ad3298eca34d22dcef377e5e88934d273c9a0e38b5fd37e4a528db8c6cced9baca4c762b0928c7f45840ce6f571dbb66955e8c9675b568b22aef3cab04e8c773386935eb)))))
(br 77
(pk 6 19 0x4ab73916daf707dcf4b6d7b8fa9d5fd144ead4b95ae7227fd6611ed93b9a6b28adcb7e7bde321)
(br 107
(pk 8 24 0x9630fde27112dfb967edc107cbc1bc55ff85f2d097e6d67fb486f5dbff9f82317ca45b4a59b433683b950c2567ce31791e3130b7a73e99e6124cb34e737b1623c25b31f7bc47b5927fe5145b8f368923766a587ed35fd9b1b477e766105bfc3b4bc700827fc1729cf04e7ba582dfa6977e37ad65bff12c6b5b1567fb36973bf121a935f136a18d1cebce949b8f5fc1e02272ebc5c8f29bd4992c626b078bc456e55668a86ae232eb4c1562f7d69aba48feb50e9efe4a5490def799bacc3b4a64caaf711f6a2a9abeb1fc16d56047dfd243af3dc92058087303ce94e388f779add224ac2e3c3a42da6776c2556d34fcd35178e16d217ce1b8f2e807c5c8493f1ac0b55e75fdc7bdcf7ef57975e237a3)
(pk 8 31 0x755f4cf6d1fd293986f429a93ae46d3b0799ab6d317de8ce763bbf154a545c7b69e371f2d07ae24f22bb68b4b653fd1b7b33c6b734fccd312395d1c789dca5a518d5c7e5b592991486fe67afeb2e3c54da932288909843fdabfe18fd13e99cf8079d0a3770f464d6e57fbdc8ae3cafbf9746186fa734e6cc6f449a428ffca63151746264d633b4c4e5d366b6012278d6a846fdfed309957cd5ee30afe31789b30940c7fbc7675a861fa7110934e6ccd2cd9e38b433ac233616515b8d))))))))))))),
(br 143
(br 160
(br 123
(pk 6 21 0x46c94eea5e568923cb22ed584517ba934b8ace639af0c3ee79e8c47878942f04be6e8d2b4f2bb6ddf1cda89b5526fa56e91f1641136f)
(br 132
(pk 7 18 0x3c85f057197c22347f0a95aec0b150d5c7ba57b68172b85edbb7dbee564a737ab897cc96c24d4ae56c1157917c31be445fdc788c2673d571971a7b74edd360b42155cddbc8d3a4268ceab4b9d5c8a5359279d7ee10c3cf)
(br 105
(pk 8 22 0x39b72733664a4f8d3d44f8b9716ab2bc944c9b339baa8cde9ee4f5526946ea6f496af8255269045db71d49ad247ba31fcdea0a6cafb8c3bae386755c66dc7f554aebb2f5ee0491257468203cdc5830b8f76a749bddbaa808ab15352649f755def89b26ae57cecc746838a4c849d1c594629f7c17933710995f01c9612974b4264aea8b8619adc265be4bedd5e20625a57e8d5f76252fb9f3a3f26f83322bdd2abd2d6c2f3714fa13aa2d1de069471198c789e2476a7a3c4786257a73565f188e2b940f87189ebd2ec9f262de5cab2d04dfcaac56f9512a5782151289072a93c93a650c93df6ade06968e2ed5b6f211f476f)
(br 186
(pk 8 30 0x53babb758a6d04be95d9b70c412b3574923dc78c55ab29a82c67e6c9640c0e4f45aede5d18b7258e29d4d49eb2f2bb05dc505d249f4ae28f145ba3cbc57d9dd58a2e2182de9594e94cdd5c7355dafeea4f91ee4170ff0cd3bb75fd3a2fed11ee8d2b888a70ab7d6b8c8f09bac30bd35059f2ba91e8b9748d7f6dc9aa2ca71ddf58bc5695d2e5196e38b148a26cc282dd059d1dc6b39e2c5dbbac3730dd3090fb6e59cb2763fbb5de8b83a724a75dbfb9d5ba0b6f8fe47967868b4696dc2fe6aed1fcdbce88f4f8c469be727339f5663bb3cf2dd434bba34129d2bc59be7349ddbb42c796e9729a0a4d3ceb4431512dcda676f)
(br 195
(pk 8 25 0xc7a36facaa73c8a308616d1b562446d5f94425ba2b76824566159c47a854cf3117ee8d674ea6eb4494ebb5cdbebea3fbcb56722f1cf460bd882dbab8d09da4b45c270c344bddacdfc1bcb70c6fa9e279da61b79164dac93e5c7be1dc2b8b3a4e857149b27d697cdd595c64727dfcdd568d166185bae8fdc968a84dd1b9b22d0d153a6d4b8eb48c4926f769daeae44b7a46342a5938dfcb7a790cb76fbca74b8fb7de9900f8c43137cc22ebface3afdc4dc8de5)
(pk 8 28 0x9d333493e8433c50b91eeab24d9c93c4a610bf136dc379cddab799ee5642b07144f251c6ce67a6f19b5333e4695c75b9861df33dbe9b09b31edcf2cf6912b3d674f98a67a6c612f1cce9170c867479eb8d3a7f1a59edb831238eb16550cc268d7d6ad87c37a5a5b8e2ed514ba749f6f128bf43519b76790c77df0662e4fdbc72f105ade43e2fad0ace8725526966b25bd34df47099ba61c51667627c62074ebb749a5c66a2225e82e5ead59c9a4bdbc4db6bca6e8610b628bd2e5b9a4e4eae4fa4d3a2dee359f70c2099dbdd7c2be6a1342dcfa18fe4f84638b56f7208ba4676b6e39ba899d9672694e691f544db71908d71e10ca88a517e5df5855a0b3dee2f5bddaa221128eca8bd9e62755c6f767a1abfa30b1e9f7f))))))
(br 161
(br 162
(pk 7 31 0x170130ac5ba173675483756f4e8d3d167462cc7d2a93d160e746aac24eab295719df84d65dbafdab2989e9641b912ae3518267f22dd62fd3e435c672be27c5e3e94cbd2597de60981f3ad4902fdfb0fef9e6e6f28c7f27cbe254239df0f0ce2f21a6a3c3691791a60aceaf212fb3d9f)
(br 172
(pk 7 16 0x796ff396e77a9c4a15771b56b729ce473b08b73b34d612f9cc0e391981865797e082f5291e98a70f33e0734d7e29feb34d44bf6dcdd36f6207f52abb3825e75239cbb30b8e2076c22629d0fbf2e31a7f9f5665ee8cd841c4df87c6ae03a2971aab34c5c8639f476255511c4e4aac862e07b24bb3f9e2a9f6cf85ece82efce6028f)
(pk 9 30 0x46a736e41f6e389db7cdae924f25849cc87db9559298429d0cdfba4a2daa6ddde556737f6e5eecceb10f7d719cc664b15a0caaccf928bc1eb1519d395617026173fec2592ef7c5ebf0bd4c132ab594d1b745aaa51b7c2faf679b34f8edd4e5565301f74658ef928fe843b0bea8236dd62830b99f73f514461861d892787f5f99fbe0c2cf2bbb13c84fa5c66dd4cb30413f27967c49bab3e184de24f5c7fa5c6864213cab16e421ebe3a44f76e3b135693fbeefc5fa9c4f979d9a1f274a7aa36ed859e8767ec55538615bd9c13557229c74c30bac4585cc8516bbdd2587cb3adc737354a64d28d9e0128ddb9c9d6172f0bf611cfd89d3876b8c55971f6e5575451ef9be07cdf833512ae3efcd84aaa7589d3df93484a65562f3f85b809493ace5bed857d86ea77e7908febe414f856d59d27c5f552dcd2556b14327d08e20ba8c8657af94dd51683dbee46713a87612760cdf3f8bfdf9d4b7395dabc677465ebf0ec87625f929d6d849b64a877fbe1b78757ed165181dcdecab6c255be89bc255edc07b24de4fb0f8bc2e8f)))
(br 162
(pk 9 22 0xea77afb17b7588e8ebd8b673bd7e247d28f17c94694629dd4bc2f6dc79b936e4797eea1b83e7694ee15f457f5136ea10467371805d2ed59ddf8b871397add495e8ae314ee61ccc364eceb61905e6ecc8e44a3089cdd812e52b8ad544576820e0bba9777d2a411584d3cad3be0827670d7506f98483e2e77f7e75420409a505deb19ae367bab5601f38b835fc2f91cb7aace5f29d642ffd0884952bc1c07df0bd7e629850317eaa5fc7f2fcbdbe4f9638aefddbf69167eae37253aca467460e5f8c3ab2e37331443da53ac8c2df5f42e5fac5f4edb9cdb7d163b846736eabd9a595f25722ea49d51cf9861130c95cd21a4bdbeb2942faf3aafc08e4eadf79c32face4d77e828f0f0e5ba6dca70797e15eaf25e0ba3dd1b7d8cedd52430c39fd4356ade46d4a24c968aff04449e62a5748d7d2fca8036957895e1879d4bc412f7997d7677e7936c9d4df4a2a34ea77fbe84394b2104cdb8a578d04ece5f7994c87becfb8c1728d762a127517b3c840bc83f759f)
(br 210
(pk 0 0 0x0)
(br 201
(pk 4 8 0x37dcc0e6151377b535753a4bb3fb)
(br 202
(pk 6 17 0x7bef984eb31ba33dff4475fa5acd0e33a3311d5cbc846ef39becf5dfdba09862085d7f4f66a5a863109073dd6e1da0d1)
(br 187
(pk 4 7 0xfb4198dc20f5fdbaf3)
(br 165
(br 152
(pk 7 25 0x6287a1d5549b4b729da6a2f7001cba5715bc83d8be6f583d3c8e07f3bb33dc6f29aa52d7886bbcdaa2919eb4bb85e68f288397f0c21e019c47216398eceb37c3c35354b5d4715143933aa198bee544bd502e4cc655f79d)
(br 180
(pk 6 25 0x7f09ce7f2c2ef30ace6fd7d11f231c80c72ef0d31fe84ddba5c30a1b7efe0ec7f73071cafd3a06b9a76a8e62dc3ca8f5858bf3377d3a6d5167c0ff301c5bf7d91d6ecee3)
(pk 9 31 0x1851ee6f0395618fed3588ec38f6e1a8adfc396fb6eedc72eb6ad0d9565fcc4b70f00ce75397f1335608debad1eb0b0c6e4672c26cde2ea7329c1645af20ba94d8b263ae4603cc2827ac231b739f392d76975f5db82d5e918db93ca739a462b05ab1e5b93ebb57f5efcaadf23ddb888d1041cf4d63f9d5e549e669118b2ad87de20b098df82ceae919e5edc35c2119eb2ec23bf9b76acb79d0b12a739a96105846795c21ab567acdb94c358a47b69d3de3b31c5bee5232461e43e24b56797cc11219b5db9eb1a8b77aed27671c8abbc2795659f611dc23be15a783ddfdc636e41bf8cde12ef39513681d670d21f6e77fd42662aec6dd7e8b55e95d26539844f5b8e6f5c7be2b77a1a4ea8a703ae37acb8e467d3950277f3b7ea8295cdbac2154f823bfe508233abbdb7b2212a8c4a48f3fd77e3b8af9c7ad0dc66c273aab16ff64bb5796eb1794ebbf316c9e7523394e95dcc012de1a290db73bf5ff7c0326215fc62aaaf516ac0e5398453ae321f52a3d6aaefddb808ac96eadf5c616433f59b71a5705a98a7155fd8a0b824e9031ce1bcdab3d6b2ea03cf)))
(pk 7 20 0x5f4237d97fb38a31726f3088731a0c29f7ced2d2edd18ad7e9770895df8596ef32ecefc9ebe81fc29182dd66d0d37c30c8c30bca637313fec258b4b8870d62bcdd1becdae77afdc8205fd9cbad13ecb81bca1701f41bbcdac570bcd7f7507)))))))))
(br 151
(br 137
(pk 8 37 0x71caf8e6b6b175a82cd9ef9cf9030d544a6e6c8a3b98fc28b31c1c58b584605ab37fcc9aefc5ecf31cafa955cfeeedc723c5c85f7dab19a46556b59d3bf1e80b4c0e344af26019de582bc71312fbe544437ca9260e731e85e742adb84c35ab0d5e63e8c59675157b407f7b78d9e78ac2504df3d1cc89ee2e0269f2ddb98e269d3dc686fd2ee444aa046276e39fa38d6f366156d6458bfdf0d505ee228a6f951ee54768222f31f462cb097c75bcbf4b5464ccb178e79e2b01e083b678e336b9cbf13a7504cb8b0c52ed672c882e260cb3b2bdb8099a501702b17563b58ec4af8e58c1010be782e35939e80295346b6592b996daedc2bcb0a9acbc35815f98e22cf49b34d65fbb70941f7b25563966c4449e9aa461a55725aa69cf8f)
(br 119
(br 152
(pk 7 29 0x39b0a8d7a6470772bb4cf773433084670e395b562c2721c17931cde9cb431985d238ac43455294d9a3e82d9ee4aab1d2f1696976c71567a5a95f9b18a4d9b0a9ee13e3c5a574995861698abf59aaa660bb4856090c47c5a9c1cc59b07dd43424bdcc2e498d1e82538e25b8cdcb155512433d)
(br 146
(pk 8 26 0xcf8a9159ae1865b64796720b15b4c0402224aecb3929c56b8b9b6d7534cd302d633e5e5d85c737cb437539a3ab4073d0411e5b19cd9b702fcb1539b184ecb7529ce4346d3592c16eaeff4c1a197a638d1e39694d6ea35d929ce4737167c6b6798f09c67dd60b45ed356b9b67af433ee611b4ce618540c582254e4048637b705ddb93c963d5699f49b842647894761333f9e7d5518c637269d6ab384c34d293090111e0b75aa4d1e954273f8f0d62e1262ddb84c12049e4b708f554c402013b5a9a78a31b59051ebb2fbd4162292e784487c7)
(pk 9 33 0x42377aecca35693c9a335906b9011aa648f5d97e50e9d956d84a326b140d03fa2253a2d2d08aecfa5567ce6c5990ee2057f5e6bb3ca1a92be2b86c4d270a758a8205736ed3b59f5a91eebc934d54f42dec73c221502ed01f33eef5e6795c2176ac8f7528c9e62d626b186794f624de02bb473ee31bacb1556691b469502d9e7d1344cf2b85e667d961136e7369a02631e9467211beb3cae156bccec0d65ac5d504d217748cbcf178f5e687db8678c5964d059536e21d2d4993c96ad349ee7667de602223d4355725d4e5cc0ab0872d95c8a7636b186bddcd846eca8bc867a43525c90c40b8f33fcb1cb4b5c9012a0dd317d1662f0131b4dc2518b8add416727dd04473d068991eaa67dc7f7e361efd5402016ccd3aa47a4f11e933d288b875a016911764eb28d9f5a98a91b5904d654e499fd52323ecef304c54d6e473613864d1521b93994e6962b96e48d0eccfaa8cd6ae4fb92baec7a3fbdc4e02138dfd09c5302fd0bc7)))
(br 179
(pk 9 34 0x9ffae6cfd49feef99b22ad6a937905e57466fafdacc70136c321a59be563f5ad0d4e133b7dc025478ac553fa4186e8dccb7bdc068895050f9cdf0db798ac819f4f0c486f811cfc1366d6871610daff4051d9cdc2efc8226eddee5feac510102eb507f487ce2b0716ffd43478d644258275726b6ac09d9e0c2cc073e90d268a756d15e3c6b3b4eb4985c1b71cae3c77be265c2f376eefd45ce137b93c233982deb1c9ee9e972508d8ea213c3739bf6f13233a6a2a733d0577de6cb72c37c94efe761bc796aa63f25066f5e608b4a12e8f9607d3b78dba4dac038a6fa18f1df6b5162946e42503809b5cc2cefc1672f376e8f1cc6b36e0b09b1d2c1167aa795de8ec16478544ddba9c8b43315cc2e7591fee01e6c308f2b93dc88e25beaa46efd44b7e9bb70982deb3dc49f3a8ab4ab2caa39f49ac17c7cae4d)
(br 185
(pk 9 42 0xeb711984bc481adb7693c273b98dcdb5a2c6b75aa4e6f75696f47156de765dce92eda3995df51746d588bb7a4c247a0ee7178b72c4a88e2dfd529b7c72a8a84deee8cda174eb61139b779b98ad83df18618eb2635984eb0c93076ac161858c2bd1b14309e84de62f5f015db8932acb0e6544ad659fcca23b9d1785c09ce7399637a04be3d41950ecde97e538544e18dbf98bc1d73b62d617016764b528dad76f1c38e8f081a512e6c73028cbedc23d8ed85dbac4df86e66f5062f35b9b45986571adee4435f539f1e0ed6227e979b92170a985db9960bb235a75d4694e8ee95c2a95ce4bc332f7c9d757581c16733b4ec261b7c708d164acd4e8c21c669caa9d6b3a9ac558a0b74a74cc2e65d9c5f4985dda6b19fb8940a2ff6e73f982e9d09b85dbbcccbb20136e175d9a73180a758abaf1e76e71e6b2a5e03a74be3f77c2411b4e8b23de675a5aa94b8968b566383f5b7c112e2af5736df59ca717c31840ed5bb4769323c459d81d06abee758cc7b6f09bb732c2445c7bd64d)
(pk 9 28 0x4e1dfb80b3f7cda5f3e862de543befd9f03b4cda277693d47dd28bc01338b1cc489596155f21d884e01ea8bd6a55cdeefc1615ed2ab3accf996837d73a1df9858df4abb5ee7582af74aaa7599beb6b1a6aa3b2f95769d6bf0ccd62f279121808a81ceb629dfd174a75c213059efcb31c89b08ab097d62f2f97f64b20531f8f3d67bbb58ec52f80b85654444d63171eaa834782f1d954199f709e5557997e556556b71ef75a8460284d64eb3d677e8f171ac35b6e3b2a659d68325fdd9e2b1bf8e6b09fbfee83178d76f18d962b439321eac31c0e73f76dd622d5060b53515946b1c73ac5e65954a33cd68317aaa19517095d26373e3c7bb6e5560b71e6597c818558bdd236e542e2bb263ac85d1e71e6b02855eeaae4b565388a1f6f042f97acecab6c2b88c76f596796f8609b1da4b7ac84cdf82ddba47d221d95bec473518ac2e53f5)))))
(br 139
(br 161
(br 103
(pk 9 27 0x336faac7a0feedc9a5859b5a2aa9c052f0bc4d2e2c3161327a0ad495f1182fa8ff466c8b11a063d73e2694928d26585dedb8aa55dfbcf9ce4934a4b7c2e53499b75b62ba61612f0f3f416c186cc5d124ae6c2f4b1188a4d2ec9e4aa85cb0b4d06fb739a4946fe2c35e6472bf343e91cfeb79c90f0fe07b89fa3fef8bafb25bb7157997dd3d4fb798ab7fbcf357a69d583e3fa9b91b71325ea4cb0b7de602b63d2e4741a285eb6cdb8feefc611035f2e202abcde9a4e740ccd95e44fd5307197cd22b4d55eb894d149917c1771e4cadb22f98db9a4a694f32fba908d0e3d7c943b22aadc6e490932e6c47015fa30869b5df0646924e9034d25a552241a5725ce129fdfae772484fd2f36a39fa168d272e93697d0304cf254df558b6dc7aa8c2e749825b60cbe53df020fe76e5d1566da0706efdde1660abbf0160d6f45334fa4720c716c2b78ec5eefcd56966ebe67db7ccd4b79dc4a6228693219bd31fc7d73e5c6337075e1d56f45834b369bbc8373ee9299d4bc6fc81bbc9483455c4a66dce6ca2671d7ac21517274e7f02ecd8feb89320b917bfaa34adb6f94c35de73ee455e91cfcd426f32995e5ebeb7)
(pk 9 28 0x57ba4de9b456278aa750bbf5b63669f1d26ceef7c2bd42b15623d033a94eaffd2bdbeb73ed9632ede09f34f7a12eeb496e8ce4ab5e6d4582f0f509cf9df88dbeea1d3ba4d5798ce4f99b3acbe566c2b3a514e5d57dbdc91a96f12b7fbcfe1ea696f17b926ffeb5643cd8efdf37cf4a628dcebb2208cd85dfbe9c4fa0dde1b7beaa19bd46e4dd91cef08fd8a7e3d553d087a09efec78530abbf97b551649b086dbbf426cf7ce78b57976a30d39df55a8bf44c8d3557da177ee74d5d4a33bc394acbb5f79823bea67499c0b563a4c1b9bddeba5c2ea1727c38f7bb745837bf19b9da6f32e8a711a68442b02156d5aaadcdf2d6a8ccb7256ad455ef36981ede0133404e3cab6f4f2dcf292f7d5ed5f365da068a2f847dc6f577999626f379e7de566f4d5f36723f93e40c96c95e2d756fac7f73bb328ce5d45647ba4bd6f0f))
(br 137
(pk 8 29 0x3ab4ed5ce0b42bf1459546a85cd8682cdb9b49612d58041c0772bce6f42b86a3fad5dfafbc43c95c5c35f536e42e6c56b52294c0f2a074b5a6f7b7bbc3d6585dea0f78bbc3577e2a65ef8ba8f10bbc2e2a63e3ce7079989f645f5ab4d5e95c42b56f82e753534ccc634183dbe0b09fa9b495f9c5f6b789516abedb8be7f22ceae6c92ba3c43c78e7c0f758b6fbdcdbab3669353af105908b96484d6126d1f4621b6ed05b7cdb98d9671fde1a443f9dba747f15b9b155d3582cd25c7bd35066bbbe4190f1e21723362b699a4e977eff51749b64df0f37c682254e79c9d778ba0f6b69a8849be676f38f0cf7c1c637368f4a0225434230985a3b8ec2cd965c58dbe8301550793c8ffb)
(br 173
(pk 9 34 0x9ef75d78b5653668ee175dbe24e2a04f3a05c2ed253d70cb8ccdaa7ac0307c7804935f08d719eb265de6fae3725ceefcd6aa6671e69498ee71f0c95cda064edbc27658661189c7ad3d610457c4f7ac9506a339277e5b9c9134e888f5b6ec52c2be0b0a838c5cee6d0633fc78dba0ed45d3321a5176de691a7a31ebef1eb658efb8d8a45199ca0c4e7a36e073bd78ba5192677fbebfbb402cb1588a2c662f81506c59d5537f8f06b8f20fb74eb84e3f7cd6ad515fddf9c887c95f1acbfc3aa7248b8370fb8df33311b743e7039ee833d32c03ea3def58d6aa255533039976f218bef5adeef32dc797cae29883dfebbeaa5ba89ee91917513eb1e112f2592bc99b55e3acacefca62337c6151578bc6d849cf9615f17cee09fc50308b6bdad5955e20e5f5e278977aa570b9a481bb408a3333a8ee94559d177a81ede09bc8ceafe75a4cf702946cb1962fed65380bb75a80ac533ef20d5433ef4aee16294fc782ef76f98bdae10fb7f3dfbf37dadd26fbc46d8eb77e2757f39466f8143555257e3caae7c30846170706db2cdf40dab38fef7ac5f15928bcdbba341848be7ae3d8ad3175a555166b1dddf71dd84af55ac232dcaa9eedc0ea20d22bf8092c05fb)
(br 182
(pk 7 23 0x5576ba31e81d465732cf5888bc5db7d97ee19996aabb7467ac96a2478f445c8250312bb581c715177e2b1ea7844b7efa1a28d6b7257021972e5ba892c0e220202ba4b8c6d79cda688f30ac84613)
(br 179
(pk 8 29 0xdf7acdf78aeba9cf9c846752eb9b41bb409a5ce4793acb71eb8c0e06745133719a4451aa2c945c7e3c7a0cc75e2ea684b51010984dc62e3e711489b7184af7ac6b8b47f0e5eb75271eb35fd393bee35add7ce747971c187ac47c78e95d2bdca5269f4fcdb7e1815cb708e74e7c8f09039fb0ede35b8f047d5c9ef17555442ad5e6f9eae9e55fde6efc9de70bf55ac73da316281dc977bd673654945f41f1e0b10dcd975eb8b01d1e37ec5319a4eb0c79b6fb9c55ee4f39f72489276f39cf5b2c40d0ddeefcf2bb587cd60657)
(pk 9 33 0x37e579d659465bc070894dda54da124a02bcc038a51cae4ef89e37117e742ef1139351329cab842376a2d2c283392baf38606715655558a3bbc44e695c4fe0bb6f9d7898f7ce95bc2c95d6f658632bde62eac6d1965555441666e4f585d3dc4b558a1366a6a175fdeb26ade096b03ccddee4c52ebbfdf26a330b5a914169d6617363eb519d77e4e9767490e756a1e0b42eefc9426a32bb9bc135d2a26a5d5162dbddfad7b45d1b605a1325628fe6b09362170157f059dc76cef8954c6b7b15141562ea8dbddfb9c44b778998d7ab3dc9d0793d7f6b62bacc522cccc21d8d56bef592bf782a5f0db13bb5f5ce8661675b9b6ad263d3d6cb6dc779fb0dc97dbe8317ad4a64517c8dc60b9b71adc995c9af72fd92a9160fe90aaf84dd181ed3976c6071e92dbef30d5de02f52de07afba48fe75a8ba331895cdac82c0e025f1584cae22ef3d6b8ccb4781eb25da5731b7fbf8f))))))
(br 123
(br 137
(br 115
(pk 6 15 0xd6e777b14ebc794d5a3593c89352b8bdee639ace672121ab2be2fb2c1a51f70a69436d2d0b88723cb2e2bb07827976f)
(br 73
(pk 7 28 0x6b1510ead6b7939a8b0faf3e5eb9211d929827c76291e6b32de79cea5e1b772dd5c7b1ca99844d62e794b046cb69cb597536e970ab597ca6ef3993e74561a7392bad427b27339b4f298e635e59031fdde11c731e5cf747bf45611b39ac27f612fda88addee3dcd97dfaea1a8b127deace79339edeaf)
(pk 9 29 0xe7827244b9b336b6d2d5491c1aa55d80b6f495c7a79cf2e25206df955abb2393d2f5e39765b4e5fd67bdbcbb2f1ce4e828f13f144b8d6d495625c4e27fbb8f150b96e2dd743ce6c9ee496a8adebe096f5767df24ee0aad59a475db9b5e7dcb0f0957b9d465725734c4a98772e29514a295ca63bf79c797c356f56abd0544dabb6291eef73607b9c9cac0b88b6f0f095b6ad6684fab3f51d52bb4b9044eb897aad5dabd7427e3c9665a89b48f8b2570ee66d2b855964f4af10a9cbf7b21745db2daea337205f2ba5594d42e17a8c9e11badfc0bdc92a95e367097ddcc156d6dcf71aef7989a368b94db444fee1d892570b137b7e5ace97fb1cb4a72ec9cdde1bce1786ba85df7e5a3cbb5f057279b73966a5a2a1e739282ce48e5d76b4c59f713d691eea9692d97c771e25a2aeb10e4d36eef76a6a334e89c5daf5e612f2ef016c98e532599b4aee736ab49ee3cdbbbc8f4a0b9c9b76596a4a532282f777f2cfd8e46b591)))
(br 141
(pk 9 34 0x25e5eea4c95de6191545673b386e6f628febf946124a2df75dbaa7962f59752a19ce59b378b7416c5592a6edc46266dcc43dd1186de5708de62c4ae579c229e0a9b775d189df6e702fb1e9699152b92c677d669cdfbcd3562ad5bbe45d73bb05776085e82131dd8a0b19c95d1bcbabddc873e5efbf4793921b9bf4ba39f8c988bb76fad5ab596c22f5f2c8ba588bcac34b82cf3d193dcefbaf24c57bc0af26df736122065f274b9b3112545b75d50469ba1cae985ac72fdd1e2bc53ee9c8270495fa372ddfbce1b9c35fa0b28f924de554e5d186f77e5ba5de6fd6e82fecaa8f2784ef282dd4b4164487bebb02fb6e7dcaf44ba47863b843ee9c869cb270356ec3f2fd08859e77cfb57a79e79cfb1dc0558b96e748d9a972dce435fadd2782f567ddd847a3f708877dd57a0aec4e47bcb5e3830dc55e5797f95c15d29031d91436cdd30c33b51e6398bbcbf8d0cfe430e6ba32fe4b7cf38248704939bbfa09827ea0ef8730bca32a6ddde5f398bbb1b43193fb08ff2d5aa4a6dd755b8aa9d126dae66ccfbef799dfd423861236afee49dc5274bcfb754786fc9c6bf57636e94f317441a9f6f)
(br 157
(br 119
(pk 8 31 0x430729b4683495493433656e2b259c71ab8994a6ccde89c399512d6b1ca711c692b8d55244b6e39443845a19848f3464a4e1359f34f7fb09cda15ca72f4154b71972194e25cd368599351ca3e97a1aab51430acec72f55295c8a1e12c5f360d12b914c3ee4d54ae25c43c43338c1e44e6fec0521add2e9615312e32622d8e0f39984276b62c684c43a78934b36a5c9e4b2d0881ca22b8a51221b36bb5c4965d8adb625ad18a3942327bedcda4c6d974b4438483cbc2e2ad30afe3e91e2718b9bc4b0c1ecd73653b1c2495ea62d2d49dbc434b1139aec24558e9359c1eb7f9)
(pk 9 29 0x1e225d93aa42e5b976da3129a5a7de382787671781a45db91d163ba5ae7a24b1bd309a71161f6f03e5d606433d16f13984319d4bc98485a91c7b239c3d6759138356d1ea395606935d844c2e72b8739324c49f46550f9d711848a518e7be11b9b1352cb72e9e2c1a30eace753090bc884e95ce75fe887675a6f0939f56f1014963dc8ba31a0ab9947262fe4526e6c6dc9dab3deec27df3089bcefc688ca20d44e456ff649a8a2dd194c471c270546a443b68cbbd5936c8f257f72f80a058612ec3c70dbf4cb4f7171784d90a89c3fc9f67461e122f26b7d3c7b8f75fc835d9d34e4f277ec16341acb06ec790f612199f592f0570f4b46dd2e8b157682cba937d94cd393c1f8e2757f1a3363becf5599669c9f6724cc22708f456063bbec66439318afe69c4e8bb79f666c48e6c72989cf42736ddcae4d6fa575))
(pk 8 25 0x1695d6bce19be74a54efb78e73537f141dfcf464d1584d2e8229f7cc5724a12f38596e5674b7ee829eec561ab5e8cbbdf5bdfa15dd6ac9e1aba56d02de6bc72739fec8dd2abf80522b24f7db5823ee3f9b4d63b94eb2d377b7d1e2d4cd95595793ee23d057c9b74aeb88692c8a9754a5a3d0f7a3279ac457c825e410f2fbdfc2da653b611248eedc6ddb427af5bc7613dd588e5ab58bdc6befb22f6f97cedd6aa2b26b9312dbe4f58ad4eddce44945ff63d02c956f7ba6afac7ac51a61))))
(br 119
(br 141
(br 157
(pk 7 20 0x1516f8b2df2eaf5d638559f014f74b278efefe691a0d4321c6283d74898a2a5e6386ae3de11fb0cc458eefd360fe941e078b8a92e2cc7e6c6d119a61ba87f7360fedd7f21c984517e44a9e21c589146f12c488d116cdaec9eb2669a65763b99e41eb8ac5de2aea7356b1d6745a57c530895ede123fac84d71ab4da63c325790d0165a2e85714056381)
(br 160
(pk 8 25 0x113b74d85c850fca5dcde0e5578093d1ca5f1662caef71b7b212a184cc253aca575c57f7b90b93b723cd6919cd3af7594de23c6f0177944949afea3b78e217950cd3a74d5d42c8bb8c424597ace6b4e84c436a2195c210b9d3a6a4ae436f3ddcc95ca96d8ab0a93215538a78210fd78a76e76e56c8e51e218ba5d3a4788908aa6c38dc67f07fb78956f09b6eb39e50567255842ad6433b8e54d769a9d4534d9e254bd8a1dce42c1ae1c5dc60c28b87da29c5ec52c64d6571bb74bfb8e486617ba3c72edd2ea8b08e454fe11a6a790b3dd086b2656a3b92c47a96b625c78a5c77648caad68fc7)
(pk 8 33 0x4ba4c9f8e4b0939f014ebc47f53afeedcdac53bf3cd7f3cac5ef789cf946aa00d5e935b35dba3c1625fd85cb78d08bc78697399b445f6cd366690d05d78238e84c731e19525d16f2826d016285d7f25c2c4424cc3a51eef7d8ae990abeec3f8177191eef47686f37225a030c4c8b436dc01420d13413cb9151d8a3eab1348cf932bb1d5df695d05dfbcdd476b508d2339a3c4788f86836f02db74a12dd94e5eb20154a0545814b5de5eaf25c4aaa829766aa5625481a2df5ab619f66103d2caab8d9f1a70d2eea67d638e1a22c061b84cf85d1e0bc0b64012f7df6e178940b1cb7110ab6c22181239e525dc601f6ccaacff9829cc2332f790b91626f32dc358e97588af7e0bf4caa24b7b7a6c8623f90c2443576b8cdbbb42ebf8bc24121a8f59f7)))
(br 153
(pk 9 25 0x17392ebb72d50805b969b598869985ac2609aeb85dbbdde9c175fd3ae178ac91c2609aea922d74fecd3359623b7e585ac53fbdd7032a0cf4de24b59099c8c2edcbaf71503e098611eae3d372f36c531666997d2142a4d9c2426b131590ee9af739b3d79498d604a9eb27beb72c0a09f30b78abe6c3d2647d05abc9a42e58d1ac84347f4e85986b250ded3312dc71769eb2ea464b0d0b4315fde506fd8309fc35491cb3596e6d5486f3d64f7d8e291bbd2e92c2d49869f5c235816b41595cf2ade09e90992de6b8e08b8cb5cfd321411ea6c12b91f71afb089f41ba62e8aa5cf44bb08c423ee33929ca35c57f5db969a113b9eed329ce4bb8a2e3138d5c4b6c0ab23182794d8fe258c52a1564792e5715e7839229b16f5ef7f31b4544cafe7947f62a5727a0834c204836f3b0f5e55acd098c47f369ac4e8233c16277ba466156b355e2b0d95ddb94c04f30a3dcb206a35c673f7593dc5c71099c824347f2b1667962f2bb72785c8f023dc6ae89e1bf613cf416842a9b041a929fbc597a1367a4cba7242471d936fb4b4bbcd9f)
(br 166
(pk 0 0 0x0)
(br 157
(br 132
(pk 7 27 0x18e352bacaecd9c5b352ee3cf7ba7189ef672e9c9cd18bc31ebca74376ebf8a8be2c235d9a3156f15fddb91c5e2a1708d9a6d0934dc43b7a9366bfc5beb0ab39a8c26615b636c98612681257c501b5e6d8b48cbaef63a4c62e3cd21329d2e9e04a79e804255e5d4d90c964dabf3c308573e5a3dca709d789cda2aefd2e4567a180a122c8aefc558e5792cc23d4ba1a570f)
(pk 9 36 0xfb2572ac74b9a404c7cf29c9b12a7826f58be8fe558efb227dbcdbcaf014f45d1c564cdbeb01f7094e977366de2c8a7f34bbf0c38e59220bac0fdccf4b9a7152d315eb18feeedc7f4b9a42e9e3d4982cc7b8c55a9373622facc2bfbbf4b4f5bae29282a2acbab28621df58893cdbbbf7b9fc498a117ba4d52e1c70a8b8f4db82d345898455df85d3618e618b1539bc534ab49b4989fc826e1769cc4ebf9b77785ddfa59df81430fd803e45fb8893032784bee4e1273e731ee07c542ace6efdd4234aed981223ee7bafe388aae90d6e119cebc2dfdc2addf8af921bbf21f9132b54e091eb25727a504db42476fbd695ea78b21c9807e5ece057166d25fcc4ad433d058d39b1102174c2fb2f0475fc5c34a75a9e577a8dcd8e25ba75dae126f7d8fe25d3946aede4a8b893e2b1cd296936931edbcec732e824c5af174897f0293602c7228f508432d2a05bdc44deeb38a84a1270497618f297423d1108c7122fa50ce62713db709e91a136e477681442b77ac22cd26dcdabd2ba5c96a915fb2bc4dc51e89cd9809177176e389eed2e9314fe04ebf1c862308a1fd8a98e9b31fa916e6610738b139852f6f0f))
(br 133
(pk 8 23 0x11ca0ab4a3e899863e92c4b9eaf12094b6b47e815f3e013d34e5c01864d2157bb35f5f592d146d1f53caa33d2bb7215d71e2a03165334df58c7fad6e2a42aa2cc5312ba5f58995ca794857440c871782d7a70fa445d06f5f4fa02f3279345e2219b25264d994c478b0993e92d22e6df593f4c235ae3c0f84f2659e239b6178ba1670e09fa0225cf3102757bf0ab9e4d1562f5780fbeb152a7dfb8f12e08da72559f)
(pk 9 29 0x265e564d311ef2ba123134cc2b7a5a693664f57934048447f57eb612e89936ef17939bf3dde58a1aa554b34c0a67a6d8156bab272d35bc7f3b33dd7cc4f34cfa422a07ca94e80bf5827df9784be79a5e66cee2cfa53a91e724d05a3fbcb4cdb9bd222e8bc84cfc139b539643c5d0ae79f5833178b157dbb7638de8fa343eb842e874ccf02efc1d39a6cf641f737da9c9a5f4e6dc4ca2d6c2422cc7228f3ee23bfc7cdb31ccfd3b263c1053adf4c45fab88e2e3ddfa0f9805a60516b9e47ba97430e39d674e26f6dce6dca09d45c679b75b9cd8117609395c9d56a13c7cdb11e2cc2c3d53a75ab1cdba6ab94fa3f3e8e4b71ec733dcd9f42cc5dedcdb80a9d41ad05dd36466cbe99e6119a09b7e9efc2f0c28b20672532ba02a5dd4a7cd80a0afafd53826b3ad42e9d3acf882f0286a8f313279cbadd16fd0f8608f7102d3766726ddf4ef36688488a72e214f5bc02b7a01c73d))))))
(br 115
(br 137
(br 106
(pk 8 19 0x18eef4af115a5769bed64a482d68d09886a968ee255326a0d4554bb5f11f1eb45ddc4055a5f2b6572f5f6d629976df2f8aeb4ec1a96ad850bc5653666879e23b971b9453a2d32dbad19cad4d80296c966574f167bb1b74a6b2117cac595faa55f73c54c73e15c3cf3299aa3b7d8d764a4e38b5f71559832edcb95cb26b17bcc2efb72c8466014abdda3af3edee7be3952b3a612a8c5e544ae44df88e5a195cb2d6228c77c4dafa5a0fe7)
(br 96
(pk 7 18 0xcb51257072751cfb73752893965ca5c274f0ab58e6a8a9934d24f4e75bed652e477ea8e3944b3cb026391cac010391e4d7c3b97c67ab159838defe93c043c6cde6edccb34cadb1e4f2b4483dbe029b)
(pk 9 34 0x635e04e7d6f358fa972e9ca0da6f75699b19d3d9a7316a423569abc4f932b6ac1e1275e8319d3ccb399a41ec5b882bf92ec26ebc253ec9be6ccfe3eeab4c1eb790938c70d53d2adfa4eb8f2bcbee3d8eb7bdc1357b35626dd2e5f1589ce61e9e2fb58a4999c8a835b3e25495e422f26bb4662112623fa744f1662b790576b532889b5b60f7d996b8b8f1fcefc7f272ee8a4cd9a794c53696799edfad13ca68e27eacdffd03c4f5e0798885bec535f7ac84e0ef28a2ab8f189b34f13af3e73e9697d5ecf5d89e25e40545665724c2ed74265332d3cac1e07036c255a6ccd25319cdbbbd3c8b5e6fcae07cb97fd585c54663b5addf8a84fec6207d9793b86b27efbe9c2acd9abcb881e96a88480c1bc89c34bfe986aaa8442d20d484f3a6723b091dede2e284776c2d5bdd6f2f108bd7f13946fb269a4e60b476f75bdd5a66bef2de4da5717cd46b156580243bedb977644f77e54bbd08251c540f1ab8f10d110f92bc0f2c2c7c99745766b0b31f506af4ae32d2b9cc844bb706d8ae5cb2658c0c4af2fbe6ffee7a5)))
(br 157
(br 161
(pk 7 22 0x5111c705715d0ebc441a8e5180a10d7868381068933663f36098786c7c345113379a22b249319bc757b9b07f911529e46a069b090e389f89f6c7215beec4a09e38c79a849dd9015fc4eccfb8445d371e53b9b07aca782678f390bebdf)
(pk 9 30 0x439d597da8afe6f79cfbe8c613c52802b4644863e8bcbd33e3531eecbb43b7cae2e3026f44e0d5ff9d6d815d9eb2519bdcbbe273736220352b3f2b8effbc55c29d76ebf89c67b204f78b30be24ee1845cefc452e69c94256466cf17935ee2a271dfec1277fde95d26b2c73e9ab095939a5c7d039eb118604c57bcf5a4c7d23a5733ec8bc772526988440a39b1451e8e18348c183bfb199eb4eaed8ec5b7d78fac7737a275b6835dcaed859561d86b6e197ce39cebec612984b9b0d56f27d6b271b36c4b9e4d349eb75df0feab834a5309088a349df1fc452a7406575799e95c04443443f3b56ef0d4527c4930c3be12cf9ce330906b2bc30e8c6b152ecf877e2b81e709112569dc6778fe86f5a12ec7f33673e86af6287830e98d339b95c044389ca4bec68c46630f39ce25d322185a6be1885fad26f7b8a8efce95e896f3d78a2178861c5bb39c638e5ca024eddb1c05ad37aeb536c5fb2218d0283bf39ce530b35c4cd8fae6cd3b56ef015284862a35e73618f3c986a186ecd322015349d28fdfb8bce723c315e7788c6bd61559cd39471ede25b27673967c76287f9))
(br 166
(pk 5 17 0x32c612c954ae8324fed6f0af68f765815dfaababbde61ae3d76c7)
(br 153
(pk 7 22 0x3dd7526331dcfaddbb90d42e2ebdd08c2f37dcae03ea2214a6f5715a8873c5a9fcde934353b87f66ce8f9b06fe92bba329db75780a73af895e7714e4a85d1debee30ad96acf2af679345e1aadee10bba466d5bec45df015e6720cfcc05b29b)
(br 95
(pk 0 0 0x0)
(br 202
(pk 0 0 0x0)
(br 79
(pk 3 5 0x1c7abdfa2ad30ab9)
(br 175
(pk 7 23 0x11d5a976ac79025e4d2534ec9078adce2f25f3009340a43722fa78e79b3ccbe2f26ddd90c7af3fd5c33b9b21e7f484586350772d0bbb77d974167dfb9b11185ce4aeb3c95eb8ccebb79e3863b6eb8fa407cf7d39a74b86f250bfcd2ac6dc0f5c78ef32f93576dea6d8aeaf7)
(br 207
(pk 3 3 0x7e8880b8f)
(br 179
(pk 7 22 0x2984cd7c35abbc8451a2cdb42532b77cb7beb5f11a4f9472838ade4df21c4de9cfa8cf204f28b72887bf3916ab7bc52f8ed8f32707dd2578538639c72f99b799a86a35719c9929918db6094f1a667e6a4d5b6038499c9d5f6f90c5a7d3885fa9aa28cf976e305f8f77b4ce6dc9470621ea9b36e27)
(br 193
(pk 2 1 0xef45)
(br 63
(pk 7 22 0xef1785ffd3caa84c950b9b05ebef25339f139bfa41b6673bda443ab054c40a7949b34e6187207cc84449f55f6725af7ef1009dba456072ebf495e78e1772ecfef85e9a5139b4f257da1bcc0e17396fdbd36171bb15adb555bd364a21697ea6af27286271321ef7)
(br 161
(br 103
(pk 8 24 0x1174d2eb88accd926a677e2aa9039b34b473e693e73bf3eb9b17de63ee680e02804471180a74dc6015cc0ffa016cca2de84cf900a567939b9402a230992166a65cacdb9b1ce68677e7d2653336b94f591dcdbcd68f2970238ac49db955242b785fbfaa04ce461aaf24d6ad9a47014a23e81cbb5ab6c73e75e3a8e7cc8ab129d2f7137e66c05366fa757b9b39b4d218342fb569a4a2442cca63e944eca362c9c6fcf94977e20e8b4d2d34ff4a60702e6c692c4e3261bd6788e02cda6571a2b9b11ff3e34c988f38a226ba03b908a436b2e58b4fcc39e8d519bbfb7e38c96c79bd3bfc70f)
(br 144
(pk 5 14 0x418aecdbbef2ee755b5e69057b563934e41ed3)
(br 184
(pk 6 15 0x37de5153541935e62fbcb7c87bcf12f20fa429b7c568a73e3ee79140be9d9a3e9922273e2f79bc93d2acaa536ade669268bcce5537d37b56f37339)
(pk 9 26 0x1abf16994c04de81c45e739f7cd2af3c4ac2b9f95e62297d8eefda6f3ef7362c689e6c771e05cedf568ae78cb82b89392e378ac4facf1ea2b8a71b73cd7d14e7830ab31f4de203e170577d97dbe5445faed4fb77ce95eaabb6731d718f2f36ff39cea6366952e4f0579f5e8a95675115c2e756ace837d9f62ae9267da78e09c8c70a2ce88ae6b49385c7f7da85c3bf1c568a17efc09bbf29222ef85c255eef7376a0ff2aa847daa98e5697450ba0c9e29fbcfaf7c30f7e7789079cdbc5694ceb37f9dde8a6fcfcad59e76f57a68a6014e8893d7183c56be00d5ef336f314f625c6956759c978739be438ac1f6a8af15b65c64c93400f7fe88a56e6ce672139e017881592e1f6a4a3bc755451558e2be7936ec29f1cce0ae8b506cf215bda672a30710c28a589583cbae6de25c79f8e5a9b741b3d692a326a74e6bc39ed562bb3ca9d2efbf452ef4ce41338e122b4ba0dfabb71ed33ad3a73de5d2681f6f10b7c73edba0d462288a579e1171cce5abe9ce7c2bb3d2ac6d9e25783d62b8c9402a7454b92ace5cdeac472fe9))))
(pk 5 13 0xeabfbbf2bed4eb42cd0bca975353969857f467))))))))))))))
(br 86
(pk 0 0 0x0)
(br 103
(br 141
(br 161
(br 152
(pk 6 22 0xb3a3f99171ed5e2cd1784b9cbec9bb33cdcb84f3fadcb0ff3a1da75cb6f8c3f62e81f31c33d59717562e622cbdcb5a8b9f68f3ac30a4fbf)
(br 178
(pk 3 5 0xf26124cbc1eb217)
(br 208
(pk 8 20 0xd36cc87d7d49d13cc1c26735682f02955884554088766807cca34b374d129aa5162b8e43c974597a93015d01f7c7258955f22c2faa47ad5c2cd3a4e59bf6610be02af3ecd2adf0a9f5ce1840bc0cf5b569708c44abe7db8f297483b51d97c1e6dde62eb901f7d64229fa963f6e5b84d8476d32ebaa46cd1307196a04ba8b7097a1366909871ce90040a559ae745855a7db8e5ccead234f36df00805cf992eb8d7c393b6f97d740be544dbee90272e6c0297ebdcb936d)
(pk 9 28 0x14036a736be2afb75588be050251759663caaaa728b9f177b324d2cd2014468b00f982b9a45cfd799cf97466f737abdd99468b5537eb082669f9975231523cbf2d93b714c0ab608443ce129d3a794263b37efb17cfee4bc18430899e50ecccbc556a76e2a6dd6a794e6b70f801b25efb588c217699c856db0ab75ef385062edc78e69b98f3a6174154ac4beaa9d76e2a5d75450a916737d66dcf2a8d6a824de396925ac8fe04c09d69d028055f23dde8d3020f39f259bf2f955ca2cfb309d80773c26fd884b5e02479cf992b8a7403be6f40281beb4e5008febe822f9f2545b92bd610051ec85f17ecaf9f73009077dd9bb7695d37c9776eaffb01c0a8b0797ce4463ad5129de1d954b32108c0515c0e6fae3722609fd80e7e8ae8f2bf85627e8782611e684a8a69b50995fc7e9))))
(br 158
(pk 9 28 0x1be5139f13857fd3a946cf064cd9bcc26b065715699ca512a57e8c735af93cace83017792bc984cbbf7573e596a0ae131c20ee5054e8b49aafa5719c33b6e6cde639a51d6e07d189c4be6bc25ead60142fdab9ae2256ccaf69961ea274277e77f6f184448e0211ba52bbca3c6f5068b9b7e9291e616689223dcbd5c96028c91bceb28f3ade58abe5c4ae591698b53089da6e59d6f31c4379b7769caa8355a9123d6f95c1323c443b1255ae7669d622ed69daade02f977e1924af33672ed673a4d2e22027287ec1563b9e647bedfa968ef2b91453998e5d61ff34fd028cff7e0cf2b89cb08fe6fc7739d8ad4b536e9713284539cff50f2ce59c168fe919b7131cf49088e050feefefc5d41970ce83be59f9637ed63947bcc7491c035e0f4569da8955ef323bbf0ae27218b0a9134f36e3)
(br 182
(pk 5 18 0x1e5e6309d85dcb4b937ac4266dc972babc2309dac8554440405)
(br 152
(pk 8 26 0x557ace6df7ebab9639a2b3413aff38e6fe071cc101d4529bf2e6faa88c7b987562a97a117f17d1fcadb0babf91ef58cc54d6e4ad9d3f65c51f517fbd9b1611ee4d7e611e2f19bb4a3736e766b7cd64257dfde6e44e9777e1e2aaf9b708cd67abf2c9375b34734795e8e36cb88f6cc746dba514e4785cd6e5deaaf03358faed25736f5adb708abbf7885ce59ae7bf86141df2af992e2a175ca1e1fccc843ba88a91ce4ad6d7eaa46623ce9d6531b52838e5dcecd8b24c662657)
(pk 9 31 0x791b75f0e337f2b928af5d8b155c6eaaa8412f913aa8bd09b77529ec45fddfaf88c747267ad0651baae36f46dd71ec78a3057cafae329d03011a15f21c1d9084fa56aefc5ee101fdc23755fd1c58affe81eb8f342fbb571420f556c7846b8c81a6aeafd45591dfbde57e592b83bf776ee13cabeed17afeefd6a4b7508d6557bc5f3cf2ddfbe4eafe3b58beb2c476bf846758992ab6e91bb745af2facbe3f93a5eba15f7175d5be21cdbbc95599f76afed658e6acb90ba09b982771ac4e8dcb17a517d0950557fbdf592ed636f65d5ab0209ac8bd6ab8c95d5be11c112b8abb7213cf2dcc5e1ccd2aabab38bddee595589275a577084ddbbd60988c95c5a90afb9903efc5fb2257366beb3bf50562cd6fa6a046bed37b8edbedb8db90bc4d2e602331525bf83c1fd554e74d885f7f150be6a33597259396b3085f720f0e65f720f26f9190f9d6f2bfbbf25479cb595abb717ba9d1b97790bb310310cae79e5ba9c8baab71a8c2a83be395547bbf2ab5afe2eb7c08b8efc552376e9a8cca741ac92caeea2f3bf708bc669d25f2f70eb6dc8e4561f0de389ac677f1cc0bf42bde074108d55da4785c0af3)))))
(br 157
(br 161
(pk 9 31 0xbe84c04ec8f17adb76ea92998ef345728349956984966c362e3c661dfb7df69d022f54f39531f34020e172e84cb1d6e3375e6f876358e7d16ee12991c96735f5e587d9e3face47908e91a38898fbc7795be06d15d3ee744d6f8b8bc1a09fdf6eb78dfea574cedd5e30bbf0fb9aa3161d9a6a38e3cae6dbe7de40ee166f398f162597abddba76c851747f68b49b7cd994f4ddbabc0e16622e3c0a2747f2e8bef1e26056f198abbf17d1377b84b784d4e5a84c571d1d138815c4df60e33615d74be9756ab13f830a29b31325d69334715bf4f1c23e3a580413308cc2e0756a75a7be25d9b37a2fa3ba2264eb2f466b3aa5f6df3bfa64471cdfcd0b3174b1efc2e22fd88e95677fbe974b31c26efc05db85d3b5e1d9f4fb3d6be8156e3bf00ab70d76ed84df5d1145116de74a514f5ea3833ab4ddb9756f4e85c7f766518460ab40cc7264b76fbbf0f)
(br 107
(pk 8 22 0xba95d2a883b4a9689ce6caf8b7ac5b9cc4f44a6398f59ceb5efce11d28139d1015a855a3fdd137aedd17ceaf2982e847ac8bdcb79d38f1ab8fb2b8d17a73604963e85712ae88766937ef84494738b1a803f6330ab2f4b7a3e39ab37deb3b9441bcee3c24e73096e1aabd7c5a8ef1c96c811d2b1c24966cc7da64770b334e98f593ac8142a04fcfdf8d01466e3c43a89924de5113b9f1c238d9ca17ce7dfcae1b56f1394dda33e7518206e6c730bec2e9d1989dc7974438b3097df9f4e72125638be6101466e3d445584edf3b83425eb93)
(br 95
(pk 9 26 0x6133e04711385d6f2ebb433ba3099695bc4e96abdcdee77f0633f9c04710bbb77bbca13f1e09dcccc271324756b3467e7481aa466b7916880a73a8c308dbceb6dda029d26f0ab325444ff671e473e9dafb530cf9871d2f265bcc92be2c9602184ba02cd578a634055bdb43321e3c166b734d1d2e368e68e9778a2cb78ae73811792d337b8fbdf85bfbf6d1b6b7ec1663bf47e71f56f2a41d8ef77d96ee3d17728cd86ae03cf44548d69f7e9303a5c256a8357855b1dcd62b39741bc7b613a5b725f3d7f17bdd9f4a22c1c3ee98f3e68c63d3ae73eda6614b44e73d10617367c77220e30ee455e111329447308614b4b4475fc848f76e4be70c267c4e934b7bf055b63c615792c8f76e691dea407fb126076dede5b8b7cb5f6275a99f970f1627b9da5ae3f1c3bef2d5e531c4cf75f08c5e639848f39b85f6cf76e9d0bafe02d9)
(pk 8 27 0x1392318446990d44bb8cb8e5a03f28fa8b5494c2cc1e67cea2263dc68b0148442e6170efed3abf97f51ade09fecc22599f66c23d28b77e172f89c93e8dcd84602a276a94e95a0222a253846c754b3e015327509d1fbade7498468769d15b273796b8e1e59078ef309d85c044a055bc7d13adebc1140ccdadec7238cd9a5b8c20dfb3ee0c674b334861b2207d44bd36f441974841c4682d7dbbd6f13adc2135771e3b5fdcebcdb8469662061e69591fdbe5f325a6f587d29a2c9633fbe47e7))))
(br 95
(pk 0 0 0x0)
(br 161
(br 105
(pk 7 16 0x89fa2f5ca1664b1645984fd1c979321327f1cf9a11b1dfae6cdb99c753939c18c233b63c2317bdab88bc7846d35bfeb32440d75d58e15cd99a5e9c5ca968bf344c87f3d388ce62ac4b496cbf55ca113092ebedf10932b711612fd1fdbe5b9856f738bfbf)
(br 96
(pk 9 20 0x1450334d9b3cd1c7254cf5c72d3b7ad2a64dab781a2cf32f5696b8e31ed8f3d603efac6cc8a123397e8e987cf91e6f407df5a8a0622dc410f5445a20ffa33ff4b099b45648a473d3a5d72a4c4cb682b8be0e730472512a03e4784ca3dbafa932b481cb5e651c7f225154abcf358e972225156395bfbdf8fd1f3fdb926775a03eeffa487e55895a8e75b07c46922f91f36db1ef22c7bf23ceffb77d9e6de6f4e55a34c109bdf9cadefb23cec825545e7a89a7f5032ca6f12d265af93e9c75d32bd392aa3df622073bfdf5941c73089d0fe1a77df9bfa64de7209ac5a78e07593577d28bf4a6fb3917bb703a752677eda54794fea677c346f50856ce09a9c3b9d5c6478bcbed93931d3788a38366de8f28d2136e2fefc098ab7a610477188b4c855c88af9a65f3909f98b3911bf59d1c1ada08f4c6d56985042a5ad9de4a673da64de119cd108b452e07c3e08d093a5e28e3df4b52ff6e4175679a627e61a340ccdae5799153aa3dfd502b90e09eade0696a4c63c696d1bdb1272b912952c409b7bdfa0ab77cd5838d26113467221788b7c6115a9954e587d2308e74f32cf8edf3f9981)
(br 186
(br 51
(pk 7 25 0x8e932dce4a61dd9309bd93256900d88e242b7a7467df8b7a910e7ac2f4ebbf8b093a62ea3ca9211a2b48674e11b8f228088729a4cf59a7b76685d699a4e52d23d6a585c533d704829d5f42e053a433ae92c8e96b9c6af29a2d9ad39712d26029bc458093a2b80ad3ad07)
(br 42
(br 152
(pk 5 9 0xed161dfe7c242e5bcb55ea2fd974991682efc23c7175cba3)
(br 215
(pk 9 25 0x271a4d626799b37a221a9757899028b126944a044b138c44f5a5b44c725a4cc257e4e300bf7f3e63813fb3a701366968ce348149d3a3b27192d275a39184eaba118a7c745af8be02b8ec9445fad05734b7c7f4e9c09be81806e333eca74a230a38ba67d10c20565cc0223057750769a28614b4256701552ad172d10215cbb7c442b3aaca748f39f17aa425f9f4713225a8b5aaf4ab734c93228c29d76eb344452d71f9a0495f66988c118ae015182673dbf11e61127fb5ab236b3636697a90c316e6c93cd1c4023b61f03a2ddb8e2308464b7a70099b69ba31840e5f5972b10f4e044ce380496252659ab70f5a298e94d98faa9348892d16cdb941dd89cc9330a7292718a846d31d4768ab21188812cf9a3ecb5b8d1564921c43895eddc78cd8140f4455804be76e0e0292c5bd8b7c02df69823d5d234592d39526614b923257aba72bb709892330de7abf7ae6cc92dd4493c7029d3b73984d2e9d7e9c7bf)
(pk 8 32 0xfe694b377a3309b4c614985d3a2a3b2d574b38e67d6b7ccf2edc63a39a8feb281e1f0d0153a777e06113c3e5d6993a35df80af35a8baefc6132404556927cbdbb7e4eb8f7db8466f05a6dc7f538d566dd1e012e5156cd76ec72e5efc45ad05fa33482608be819640e9484b28f4b329c05d844b2e09ad4ba966b129da65ab6fd47dbcc268364cd95a03f9f36634b6bf402e6a2c512dfcc05e5055a3088c6cc3091eb176e5847ffcfa8c4a5101b3df80254584460e5ca4dea94166a5c38b6c9b8f2f04cdf308cdd8a2d16babbd114b8cd8c25ba5dd451309b445d18164e3498614eb6aea702604cc2066d5e8b36dd5742a0e0ed745ca23692b368b736973669331ff53a1fcabb7d318f4572a2c4734f300f1e9769b1ca4ba8bd3a5d5fb3869b3ba32f88fea4b594bb9)))
(br 173
(pk 4 13 0x1d3a730999b1852d5c60211afa172f96fd3)
(br 68
(pk 7 28 0x77bd2cd0d17ae061df534a2d176cee108ddbac5df8cd9a4a71f574ed9afb7ea2d4e570ac558f77a1f71ca312812cb94e8da694e8091d059afdb38f4f261f41cb12f83208fb6f01f4c158302ae5)
(pk 9 29 0x38f16e2493369032dd5e4c8b74b34e3f28e7db9d56a4b4e9da6f359170142641c26425add26020ad175098071da45bd79d4719d24c156719f94c1f3a9db96684b82cf132612ce9d16f6a12f3b78b3dc6b22e5783c1bcbd387d0171eb2fb779b75c6265faf2825f2de232f077af4f621dadeb2614e9a430f6f060c3065e4eac8bafa96b4caf17a741ee5096610179412fa5afd5f42fdf873f45fbd266dbd6c2c723de5de5c6711327312b920e74e5c6db9de51b536651e8de4e672be746b141a2d28de44c92b6123c60fa3dc99b3662adbe5af51ca9c5f1ce7d93a59e5ab7a74d98219b23dbd39057b3cd8232f2fa39b6e1a05a416fbb70de94e9d4e4789919c5df27365e9a905bfde7378b85edfd301b4449368cebb719cda0d9690d240c234557b7c0ef13f7a31a44c817933ddfa3c9308fcfa21a8fa2f9326941975beeb6726adf1737dcc17699753a76c269b8c932f9f9419e9506d5744945ad859a9a8ba0bf456e64dad8947cc665ab1dd74c8225df825b451d6e610c22325f7ce6d2681905c8b72f7476fcdb)))))
(br 177
(pk 9 33 0x76e66e10048f987f5a952881423c7bbf162a9a25dc72755e0e29c7f6c26dcf2b3ce6b1779cbb73ebdf3bfbf71e2a71e2eb793f29bd150bb61395be6a2f11c4b5f16b261066b788fe6b719cd988ee55a09f7ee3c0e02a4deb0aafbc79031d9de2e7acba26d370bb719ceaecd1c49d1a733ca3316ff62dd2c69f3136c340ecf37adf9f941adfb78d30b8145ecfb2750d77b937d6f0bbbc545eb25b985df804d85a4a711f7d6562699a6d3673bf52469e8c1ae8dc9a7e6068967626a919acaceba5ab6159df60e29c615c66f55f3f2971ac9bfd73cc3f6fc71c9d2a751e6d95a16e6dfac5e614eaa430e69e6f59f5c581c4b2e336424c8553a7ac726171eb79a4defe8e6bc0165c96f371ecd03a4e08c74589f7e67a0abc2e4a8b3903974614ed916637cabec8b3320815e6417d8bab7014e80a1a44e17d96387f1c9defc131c8a8bf1e71e412aefcf396d496aefdde0ed4e63af7ed6f39069cf6e31ccd74539534cbaede2cefc5c13e3c3f97ac984eaad12cba22fdaa56e7371ef5d32206421c4f373d45d5b84ca292d2df1c0bf571efb2223bd395f728f5d692dcd77e7d)
(pk 9 27 0x16a729a7217b21565391e1a2dc57b77d60bab7fac4c6dc88b09842b5744cac4e79e174111779dba69b7118176394e225f4584c612a156fae6a2585d729fc5d0d9d088c2132f1cb7cbe1ab3b1d6238f5512ce2f04ceddeb490c22a155b8b82e2a710e3db8389d9b70108ca48fe9190d68172a179db937cedd7f36c3b1a2cba8986e38a2be3f868894c2ebe80afae774c187b758a7434db85cb77941fdd2d84db8ced48f41755f4a721e1152518a37d3b7ce8dbd5cb4c82ccce30e986115e0459adc87cb53f94e059b7ccde98c29617b6dae55307fd3b269b90479d9871cc72239b21156514d23c4d53acedf7d6ea823425e99f7ec3b1f417ade462df610665f2d0e74d3496a920980a7970f8a2fdd348cf2abdeb009c949137348ef2b897db09e55791088097c1d0471f371e3ca3ca2e75afa9d19bed26e1b780fe92a0abdcd94d8e93790aeb2974b5c21a016906ce8bde63892d163f85e4d1729d47bf)))))
(pk 7 19 0x969c7b1fa3358ce77a9d7bf4afbf9551c73cd2e98e226be8c4415c9d3a35f3b3e7e9aefe5ffe9c7e855d9c66f1133ad246b8b473b3fee578fecd42057e8d746804a6b7087a35696e4766bcca204746db52c773b7c24bae4421e0d35ba36fbcc5fa60d5fc38b906f787f91b36ceb766e7078bdeb)))))
(br 137
(br 106
(pk 7 23 0x3df97d21a8a91e272ef38abdc8f1daa8de7217358bc2b84a0bcc1764348472ecbdd071c95c8a2f09c6a3131ec8a75e45b6609d0b1f4c1a810086bcd8ba82e6dbe2f7217951f6206668405cdbbd64570bd1e5fc8e95f9c8b01739b5ac5d155941358dba66ff380b9b7bb2d2b8f3dd7cb232f61739b36fb92b3908e5a2ace9bc4be9b)
(pk 9 25 0x5324d65cb569dc6cdfa534d9cb15c7326e09e3c91bd7e8789b15bf544d6530235a55944da9698e2b8cfe3c8f02d74d99099640cfbc710f2ce5cb33b8739b7ce1dc65975c90326cbc552f639ccd991fde174a3c91a812b4498afcb58bbcf2a282bb96efd30f28ef9e66df36024533c5739befce6c6a358586304659571e0d5cd9cda3c16f7aa0d4f7e6c3c476782ccb15228eed9d94a738ad6999b0eee4b90af44e5b69ad283cc726da60fefcfde3d2cab16e73e9c65e7d10127763c15d9b00d7a50cb4b9b634e9d3e7ca2e58d43b206ef7baaacabcdacdb71ee6210f1ab97c66d90a507f2477f2d228cdf6659f745c7a5bc58a590e6354a8f128c5b37372b85472da335b9d2d6d2295a7d694bf646d1a857b44bab77e4b16f6d7da3c65c171e2e9d3cb0efbc95f61789cb6fd3525732feb136c8e7ce2eb92f8770555c79ceab8e7bb9d556747d1289cd65e215f3e28770f2712bfd63b8a8718ace74b01f5c4e739d1c274b4a73a6dc7807bf0ae26c48ad33dcc8404626b3699677e9a512ceac0c2456e778c581ac5c1df))
(br 141
(br 95
(pk 8 26 0xbef737e5f1537e3b9cd0bdfa3258c20f4593a27ed1eb2249891d1a1184da9415f715a7f423d6d6efdda7687858773d7ce39ad416343b887a3ef0e6345481a75de6fc977dcd84eef77e3b9bf62b9b5db613aba6a1734a3df639c4a1286bf6e7f737eedddf82df1398d19aec9dc537f9b06bb083f962bed52cdb0bbcbe729a80a53aece60d6054a257ddaf4613c99d1e29cfcb1673598ef8028122746f162b7c4e763ca6b478e7475116e4e5eb7c732202fbe38a21615c0d5dd1e597ca766d82531f14797a4b4a68ec5129262b9cbbd2d6eeb3159939dc3d77fe8c5fc57518b24dbd3c58bbe3997dde9e50ae3bb9d7f56a2c6224470f7376f)
(pk 9 24 0xa87f46222728dbe0bc16ba2eb90ab74630b9b4a5b8083b814fafa4a705e38d634b7b7dcc4b3534c3ac278e1eb794e5185584b8edf730b86811dbe758a6fafda8555d639ddcda6a5f229cd8b761177dd19c9ab3bbb44e40deb39b079cd1e3986fed58e51731a8bca31cdb739b1565ab7a0f0ef8aefc579673816a247927cf8e0d399ee350117f2c3b9383523f62bc4789174bc265f69dab36c2adfae700ef909034d81ab17960217153925ae2629387af7ede2ffe976478680f465bccdf673e39be7476ab8b9d8acdb7316abe3ba126fbc29c6b14ba72dbe39a3ede0afde7785a0d9d18b6f33174c5e59ebad2de2dd6ff707ac5d18cfec23edfdf962777ac669d37eefdb0a6a276283d6adf1dd760b13174bc5bbedacdf0d62b9174a955ee1339421745529d1fb9ad8a0b3eed4fb028054239a6a4999bbf2dc3f1c7db96f8576390a6cb79dfbdcbb479855445d18a81f8e53778613b96f9d21179ce9b5ff1))
(br 153
(br 132
(pk 7 24 0x10545dbd182c4d22fad65ab2985cb2968b59c2aba4eb5abc5f2f3efdc594128ca8542beee6faf143b2fb15f58bdc9f587fe8cbe2f24c2c250bcc0b02d2beb7bbbd8a34f1592f975e68f)
(pk 9 24 0x512dd7445a8ca87393c51afec22f59dbf8ba42b64b14d8b390ba6fe6d4d58a4d9eb7d67db96c57d69aba5264d9eb2dc571af309b2abe5f57f08b58bdda0516f2a28953f82e8f0d7080a5bfcc67f6e72919e57091e13ef13ada5b8880a1718416ed23dac2a9d1adebe93b70d512c4fef315fb3bdd1beb4d9ab779d6028d9a6c8fb2f71745d3f87f590148e5b95391d68415edfb56f146edfdc15fbe93151e228d00a42069915a3101117981f12acbbce7c61265cd94c228a2cf4cb385529eb26de60ae7fd9f7d27d634fb22746960a8158a391a5ffeb7989bb21569a7d8559757f2f3bfdc4dbb46176e76950a93201fe8ce5f7bdc03e2a4496fb1661379e592a1b041a277997ede7609d3e2952113cefb8a8c2c5059e509bb729af9bea32fee58ec045e42edc6128fbc4af3a34bf8af88818bc964de5310ee13ca473f8e8c688b6fcae1564b7333615f1274e7f7d62f394a4eeac186de6dd7f47855ade6253bc1aa32baef967bead04166b1787f47bcfec30827edbe23d8a9def06f6837a336bb7253ef4ca35a222fa12dfe6726b7ac5fd7df5b9b05a09291e412b6425fd915e6592a9be7))
(br 161
(pk 9 29 0x965f36673f36cdb7e869afb9b6cc84778c50ab77c51effd10d78ce69a50df91fdf9e23cbc214dfcb15cef73079c82fa25f19bce61237e819de95cd9dfb6629fed5df59342f478ce28a9f96c1f078d42c4bc2e156736fb4fbcef6fc1e47f38c40c8ae8c956532f85e3528ce4e6e6c6773e015716989bc96e3c54269d36a10a988ed56e559c26f4563f39ce0443cd8f55fe89602d3736e77ee6def9be6703509bc5767d4e01333bf5f0b84c1ed3e8ca27465f1aaaa59b9d6f2983c67af34dbe826ddab6c2e8d2cca6af77a51dfa88d44adf4256b6634b3eaf28f3855a69ced325bbc2ad05452d6ac25d1e7873649d1e396e6cc45156efdf6aee71b9f085e6028057c6a5e14e3547da89a8ae5f2558a889c842bf8e33dca3dde0d447fd64d77fbe15a28efc610bbbca489f2fc4cf29c1257e3f2cb579f363668a8211f9e638e9c3536ef35799f3536666df38c9b636e5ee58040a26a0694e5b3f612fd9)
(br 105
(pk 6 17 0x4b2b8a81f392892dc04f5b9b0d48a6c7adf2b830b993acbec2583b30c5a5012df1c23f39a56f139eb4585df6fafa32fe02214a05)
(br 204
(pk 8 26 0xede723fa5de530c3672ddee789ce8b15763b8cc0de7398ee30bbc2e5aa6bdd6f2df7c49b989288d44a73b99a45e3678a44932bd2bbdd18cf5609a583086ccc2e69d0c215635cda50c2a64ef46224b5129d8b1674630926557cf70299e25e734ba339db759d6f157b897bc471cf7288616de739f612ed34f7269106a59cf231ee27be00e38e2bf94e9d25ba3cf1792b9cd231994eb3ba305b7ede73ab4a35da463b889506817ec51849ee137d90fabc4ee6c8af10d308356e78f7e09b4e88d38a314ef2ccad36647746a734c884e057ac4d1167bbdf66fc055fc16122f3d6b10bd9)
(pk 9 21 0xd3b99844e70b46bf8e72d34a6a21159d00a5e0992ace2ffb2754e174a684a76280ac7225f3b717cc2f5854be45dfede628aad426d5856de49f88a778bb57d198f586dfd6f77977db833932a1681af5ab56f01779765536c0589b56e6a24785777f488675cdbc56f19937a50e6f288aecf58eeef708cc9bc524344fec1dcc2ed5fc556065da149a6afacbffd868614a23d6fb8944793c7e718ef7e7b277877dfe70ee4f26338bd161dc48e7c0f842bf82d23c956770d4b606bb05a6dd622f2502c9433b100b3a84ef9a85ea4cee4ae60c52bec614e9c5e22338b395c0d7780a4eac699425fa2008d28c9d5fd585df39844e4aa202868776fc85eb0ee014dbbbd0805731cd7c0299d6f39f1c4234d1830b991485db86bd61ddbd17e6d84a623d6fb4e8840a4e9c6a6a5f01f45655ba4a5991f6a3ed7f0150833e8d2aded5a6a7ac9b6c72ffd610bd61b30b5cf145fb2498858eb7a749d38d23ed5679bd3))))))))))))))),
(br 137
(br 144
(br 157
(pk 8 26 0x1ce4ebbd0a5489b225450ae57b4e76b6e9694dbf5ee7ce15c357eb152d299b71fc7776e64bb369111fb0ec759cbe738d3b444fb95c8e1d23fa5e76ad26b3ce9d642998445ddf87f3712abd2bb4cc776532bdcfde115e9fac76928bc90a25bec39d69d77f5a1bee1bf69bf7ede273e3a6cff0ff9d7f038af77a5470d28a6c6673cae7dd9ddb967c708e7ec70d4e85fdc8564899feb2c7e3c3b86e9b1d)
(pk 9 29 0xad26c2f0bc4cfc6e7881135cc94d9c2a2b9763fd30d409d7a2f69362737e53255689bbb255aa42b86aaf2282d156934ce97889e395fde7d6e415c76b1d64a4d78e72171f8bec9fe6b61c578f1289c5ed3788d5d5a3f2e29b1dea65bdc18871d97794d87c267369847dce7359531cd78754837e7659fed2739f8b3e27377a696709f1e6383c77b60f195f1c4e21c7ef3ceff7ea14225576021484864e3cb9ced339aecd2ef2fc05e6ff4d9f59366e4aead34bfced2afd259482a3fe77b89897bf1ac27c7ef8850f144881cd3a573584a1407fcf71fd93fe5a4a4bc7bffd49442d158d98b31df67311d5ac76a631fdc347ef13976e96ac8bd520b64cffad14ca3154b85e621787b1c7e9b3fdfaf295f4c0729bc9c8eddfa5713a5c6e3a4a4b38e1c51c4d9513634d59b9e2e40f1bcb3bdd142a7e579c94c79bfb672b80e4793e75f))
(br 162
(pk 9 26 0x2522997f0f5f3c796eda577785c4f5f5deba4669348cecc6831076748db703c9b750729504e5a7aba142f55526c22a4d2201113997d2bae82fa6ece3700ce5f6d0620ecedb89b2639a5318a8d0133baaf3c70ee638e1fd47f779d5ceb4ae4a4ccef0261cac172239d497f4183ca9067789af44b26778eed22d6ec23a521e5fbbceb0df0e778100958981e8369114d85f899f581eb3daa574f70af83bf526ea8014d988548a4ddfaab965d348fe95d4d08df85dfe2e8d00de2e94aeef19b59d52336e6fdb0bc9cceb2ab4a47f4198ce7d2bbbc79468eddb93535721cb4da6a5276dcd917c3754a466b346cd4b436eece5e5543b0d9c991c844ae6d5bc41b72dbb1cdc9665201891544d0696b56b25d3935806044a071f403554b436d144d4e7daff5fcc5ef2135cae0b8a809c96a846b0193288ad36eb3ab5691e38fd02019cabc95e52ba9e7836e67a5211348cdc37cd753caaa77aa98531adb00726252a05aa9b2510d5be850f04d3642a5b8e2b31d7c31136af511bb561b668c767944d230225aaaed908ac098d2366aa45526f2a6254ae8a756b1d)
(br 174
(br 191
(pk 6 21 0x1996f3aa1046acdcc56b61d09b9d2bb186884e6c38ec663f9db5799d53a0ebe274d5bed32fd8afb5925)
(br 72
(pk 8 19 0x3563bade72ca8e53d6aa92575f13dac535d13ec8b2974c5b29a294454ed291feac347d32c62692895134dd5a2fb597476b7ff80f12baf9b93cc3815bf566b159148fce2b44a432ba9ae21a8edceb23707910ff7ef3a5089b9c86efb4f396b7bece6ec4ae58fd6c2fcbcb13c7eb579d329d3ca721e12445cc4f2ec8b352bae944e5f4e99ac17b3ee038730f22ff1a644fa1d0cf9cb2cb3ff5625b787defc3e9b96ff385)
(br 96
(pk 8 22 0x139a53ca131cae253b93dd4c501274bcc6eaaa1a2672cfc4a1b9798dcdeeae43f257ff658cf4adf211985ff60b5d4581cafcb1be07ed7d3bfdcb75453dcfca9ee30ff4f2b909bf4b4057c4508996c519cf28fcc6e6f95ed472b51b61dce5fbf89ee4272d63ace52b84f4aeeb39b965f3701b232c6e7359392fc29cb2573f8cbb56786bf405d54d3ce4e6ed8cd2b8e4a32bab4057c2ff11d26de53642f0e2be9d0d794107fecebda17c03d495c297a3be7cea7e79d48716595a02154a4ae6e25f2b3cb17cd9ba9c8be847ef37de795a7572c958a8a1667242f1012711c4ae63de2b154b96357371393ede0cd7ddad7ab39675ba59a38a52fcf8dcff025ad486e03f64a6c92933551139654253bbf5e6f14d44edf7bb9252d67893ede01850f)
(br 76
(pk 6 25 0x6fe47eb791c2eb5548aceb0383d9aff29a5cba5f358088ac85564e4c6d34a59eb797d9aff01d586ea29e7fb97767f8dcff0f2585)
(br 78
(pk 8 20 0xad046b6570db012be5265a17508f2c3148d7cafda4aebd2bdd4c3996d3424d796155ef3780ed23b52bad555093d0a571b85df634953b9b7099fc0ee134fed1d16d5437b5cf252722aaea7808dc3795dac15edf126ae5894e4cceb4ae69fd9f7295d96bd45bcf5305aa15b226b39bc3c6e02734aebe0bcfeb52b4a8dc9bc3a95cbef1853e9cabd59e1d2f89fcb11b21551668cd526369a15cb0781cb6025fd595415ad222daf8becb6f92b869a79656abc1c5b6b2a73ca3ab13c7d54b96ecc665d9535bec2efcf9963bbc0de6649b8ed94afaaa6b2facb56043aebd5a795e6df85ff)
(pk 8 27 0x1137a850f36697138090b54cc0ce43bd4cb34bdd6faaeae6453b809c86bf4d21dcad2e1d3fcdccc0c6395c7f0bec89d7c0f0fa07af974ee840f1b88ae5e584bdc4eeaa940f03c8a5d54d3db114774aea62f96f3baabec94f7ed9efcb0eed22f8e976a672e572eeb404ec7ba79675d19ad42e07ff8a9ca5276c27d9d6cb50f5f0ed2ac4fb2079796f57b96c61cfbfd846b44afcb3dc5d28a673545918ffca6adaf2bea9cf53b6d2139a742b560f2989eb63a2daa892d58dceb757da1fa71298a85cb07abcd2b7f925c073c5bde4a695c84337daefca79c570bdc224ab03366ba2772c53fa7d3))))))
(br 180
(br 96
(pk 7 18 0x49d8dbcdd47965e8743722472ded9928adbee922f03959d0d37c250a5ea8a789e2d5c55e6e58684cdd7cfb19b927454456a7e06c9b99cb152292bcd8a75b7ddbade42721e2d6577d8eb4f1983dac223723d905fef97d16bed659ed35889eff6b21aa2f8fd523c51c3c439aca94467ab11c7)
(pk 9 28 0x4f3fced953f6a5a7fe4269e59e22e726b00cfd83370a4bd3ca54ad8d65baa13d6d7e23ae86b2a5dfa78eeff795b532a88e24859e39acdbe941739676832e98d54e4a64a5b3305449cbed04ff8cf560ef961b8d29bb33900cba1b8b9f67e4d554a83827077d954be3b120fc4953ef7c01999adab2576316cade4d337658952baec859e15df00ca610e5b6ad9ae135bbf3ac84bf2712f917cac33e588e0f5780fb97538e0399631ee597d522b11d3c83139b83c74c72e9dfaf8b7cb2b3072a9777ca9331bc298e7f88ac6094f4ef2c591df2d965f813cb1a85397a6aa77e778481dd99cffc6663d95f1b7b54199ae598e0e151231cba854f6dcc74a1e09e26b38edde173cafb5d8cd06722ab64aeb0b612fde59cceb41ad406cf18f5986a6f494c7bb2b197e40f76bec54a63379552fc561512e5a11da5dff838a431e0f3c9e69cbe1395c579daece4af31ecaf9f79a1a5ab969414b1dc2e5ce98eeb0e78e5f425b2f4886636e1a42274ecaac9bc84d21bf60fe585c42eb3bf0d7323806724ae541a29419b8fb3761d526594dde131f9e55939bbf19b3c850617553ace4541e2b257018ed1))
(br 190
(pk 9 33 0x4dd5077755ad50380fe3b0e75152adadf4d311c09d987c0639acb2ccd4f13663ceb1b868f1d0a9d7944df9b56fb25a330380fbb31f8086db1e525326790ba9dddb10e0180bc5fe95c213fd59553d870385e6e3376e65bec57b43fe592916536acc2e83229f6767ca2ac5cf2399c085355db7d9f28c789ce9d586a4534ebb0396f1c4da98c7cf2e3290d4c6029494ad4eb0d0b8fabebbf5d9922a331d853870fddaf325268c295a8cd76bebbddfbca3b0bbecb52a5e63b9e5a1e5cf658db8fd3c751ccdfbbd16b4f1ced5fb34cb17d536e0994beece1f84f26c94fc55db542e331bbec7d1d9963a0db89fad54a45637018eb77a69d5081bcfdf65563b3acdfbb45f03b562f59cecc5f703699d4fcbf06f1d257ed36e4ae8467dcad3790789c36c0f3a0deed6acce5208c71349c89dfe95de47f36e556c3876fa768eea92b877bf34cd313bfdf5a6a0b5db36e5f3cbce215f83eca6ce73e78e70f0718f0e325a76078a71c15d8e2b1faed06030fd97c2750bc523b1ba15deefc438e1734e2a03cb17d248e6cf0d393b2536ebb440e21f4ddfabb019487196c0efb34e14874cb72c2ebebd5e8992470de51850db1dbbf2e94c56db)
(br 72
(pk 6 25 0x19a8e8f3bab7f8484445e65acff65f239df230db11fbf1e5170bfdff37808bca9ba233f3385c8e7370eac80897d5cb64f49b7c378ec8e2291ca44da98d59fc286ed65d15)
(br 96
(br 192
(pk 7 21 0x2760e57569adf6335894cf29b71d7d437ca4270e23333fb4446f2928dbc5e4a5080fbee5de392467ec38c6f297a75388f2998adf693c716219b921c7aa0fd0ac4f28bdf58eeeafd399673de29b3b555a63f1594d7121658b1fb1fbb7e598e09aaedde6b223c983d233cdc98f2b92b9b9dbb1c661d498385eb518b96b2edd3cf33f35926779b83c6f5f)
(pk 9 30 0xeae978a573465192d112926d8b473c69d1019a752752262dc4cb2779611df21f13ae55265ad46f0d9848880ca526d58fd6a0733d36a932c1bf9626c2d90eb2972e8ace72cf4eaa5be125ab9988e4a68a5d6adf19dbc94ade4da15deb3b96c7346b51149aa466be3348f6e628cd06f176e1afb079962209b388ccc60f5f28cbc85348fdde95d87d35486f1969a69938676f6ff98252b8cd524a19d96b2757d1d9fe3bc72c6cebe8bd6f932a1193ddb996ef47d7bee4eb640444ea5f3f5e7cc701a267a7435d4845e1dfb3a855de856cde20717f4cc7b21fe79fe942f425aa6af1df0fc9fdba6c0e86da5c8eb54eafaa222597ca366071c7d0e77ede1aef4cb68c0736efb217abb731dffbe2f5bc843c7791c0536fb00ccb4ae73e62764c1eff32c056434232fa36ddebcdac3b12091e4ef6a95de6154a76e0e2700df6021ad2b9530fcead326f1d6a49dbc76edccb09edaa37))
(br 90
(pk 9 26 0x2d53526946c51f86bec710deff16c3a3707bfce69b77e9843292f31db7137e667bca36197efc7d3e79364f11b23bf42b13ca1d17ace556c71ff2c3cb65cb2163b3fa965e6cb077df89b794cff31fb1c34e4c7424f0dc74c7b7af9d485114af5ead13c0bb61fe7a5cea8485148ba77e63fb0e850fc4695ccf170a49e697d8a9cd8ae921f57146179f8ec35e61708ce6d31b604a786d9cc541e4a95ede429363a112572124040e1d77e2214bec849eead3ed17ce66fd6f0bba4844e5fa6aed77ec53969f79d4ef5fb2679d233768491527aebbece4dbbf0a4bf0efff4d49ebead76ddeb4cd56e936f6a972d65a724d5faea1a98d6a074a366440364c5438f540af3d6404e61b6ed429cd5750d28c9a1d33e52257110db76a142901aafa736e794e4a30d1dbb61d4a5062726e9b9603)
(pk 8 28 0x39b3fb4c1f6b5b77a09fb0db4e8ccb79d89feaeb2edcff2a358a45d0d4ed09ff4d85647454b824865a0e6bbda1aac9152e968a8be6a5bf7c4d8e8b61f9cddbabc8a95d75967683864aa454ba47124577ab313ce55a5d2286a4a7793b3c775b0a8e9db3c52d2ebbc7767d332e0d7ca98baacdf6e90d0db359091de2b272ef2f9960472df150185ddf6994d2d2f9a6560f1dbc92e9b34c524709db32de94b7e1c64a5cbf1d19bd45d5fb3964bf5e4be780f4a0e678cf075d0a4c910e2b70b7cd7fe3fece045f475675bc294b4438ac76efcc96793d5295cfa75438e03bbe945d07a789e841a810741c5bff3fc06bc2aea0385)))))))))
(br 139
(br 161
(br 77
(pk 8 24 0x76a98ceea5197c56e937e2f94c6063715ae26f46728cbe6fc3bd6bcee3b3874e1560f6f85fcd98eaa76e2a89efb1fbcdf6fc2b5a3d6a304ebcc773e6fae866f33eedc4456bee6d0971b4c1eaa53b9bb220f7cba63d5137b3e1eb71e857de60f7363b80a72b2350a37199fad66d86a931b84c9e37ab8dab19cb8fa5a42f536395a73e0f1b93db36fa3948bfe14e5fb577fe82b079de26a81dfe375b76f)
(br 109
(pk 6 24 0x17e57494273f4971a68d22b8cde9adaae234b661a9070a65906dfa395ded8f0c5bd5bc1ee6ca6fd39)
(pk 9 36 0x457536605078ee754272c718e5c6853ca5199f71e7afa40f6f4629366d1ca357746db85645265cd8b89788e2655b71827cd8b8c1e267704ccc029f4b8d7467d3d6f1b772538e7f1ff4e6f014a7639150da6fa70b42d536ce506a41f05ae8d1ca4d159cf9b337b719473519b7360f63b7e0bcee6ddcd86a6709a932cd27b9b8633a9808ff4d3b0f6acd199bf1140ab5675bce7cc66dcda2d4d7a4839b8dfa3368a6ccba51bac339b8b58e5c6de9356f21298ce346dc61db7e719ce7c5e2b268dbf507a0c855d19b53ff85300a74cf8c403cffb71934d3874d2b7ba8a69e5542d33ab7a63b979f78c739f9be977a0c9a6f4b8fcd543a9ad906b494d16adb3cae14e8fd621aea3e9b33eb0097932869266066f4e47d5629c31ab88d24de99819b322da8c7f5d190c3c0f6dc9a8e8ce326a0b7e9c6fccde179dc6715935ff1b7e9242b2be1b786ef1dccd00a27c99eb86accc7e3c9a3b9de2f310ee122f79ad43b8179c3bae84db3bd90eecfdc615ae2e6ca6a3077b8cce0dbe3dc655b39a7590140e09f995adf9b332c59b8cce67c6ae8a8300b1d6a5d4226ae7c4c90cbc6718ce8e5217490e7cbec9caf81d6588b0ddb9bf3b32f0159ff20c2671cde90fa5d24b8d46021cfcd4573932d7119c6e6dde338daf)))
(br 173
(br 95
(pk 7 23 0x67c47bf76b84447372716846ed0c4f3a39cdfced516abed6552f2aa4dbecb34c545e6b31ea9985e73d551b7a0c97115d3dca2cfeacf7ef4a4df5abedd23093dde27430973dfc5fcf576fc86eb5f28dd2ef39c6b7d6f0cd96fb49a0cdcc52ff1eaf5f1f42eed869cedf22116dc246e27419966b5b62ef6b56ef39dde1be522bd7e1929e9551879317bf5a191d72b857fe3deb)
(pk 9 26 0x38f390ee2629dabdd292e836e04a6cfb85eee6c4586222c5b7aa0ea5c44ee2a91ed90df4e23ce1773b6ac5390d4cf8e5796adbf883faa725e74936eb4919f0f5bad62e11159fbb089f52336e579b84857ce0dba2d7f6c2b6f433a5581a4adbf2c5a6deeccf8d4fae18e7cbed57c021273c31b7e6ca32a99cc72b179d254d9b0dc4f36e67c66fb3d6e11eb977b86efaddfbefb63bd9f532de97ab7618b36581f38adcdef8af115b3336966e92e8c860abb534b9f0919c6789b95e04676dc4ddf37ee6c66d4dd2518d3617497e55fd3f28578b4167be474a4dbaa8a377fdeb79cfddb9c34eae986338ccd8565f4a57f3d6df0d5539f5c66714d6fc517b9bd31beef456ad26fb390de7e508b3a75a4df6ea267db3e123d633e69fbd2d7464f3c56d0aa2778f5a289855b31d71dcf8626ccdcf112c5bb0d38d4ab1b31bc3219acbac52f849b3747a611576df1ba7868626174613d23d6afe72716ac53d62728d29450eb13ef21a9c71e44a8f599b9cbbe121fb81a8acd8346ab79c9c7d583))
(br 189
(pk 6 22 0x1355f00e19adc8e42ac03539e26631ecf95600f611c9cdcd7a4e7309d2396b2a1bb9df5590c864fc78de9ac740d6dd74df71f0615bb2eceeb51afbc5ffa4d)
(br 179
(br 109
(pk 5 13 0x1acdbb58c200b5c1fe8dcab6f739facdae30f5cafd27da98a6d24d)
(br 95
(pk 7 24 0x949ad0d6dbbffb4e98f0a638ab1eb22e3db71b757d88f5a4c44d5c539cdfda8caf21c9b90479bc51eb2706bfe0238f57d9ddf855acbfdbce6fc0cdc7363d62ac5df75bc6bfb3b754cf98c356ddbd0d6e3d4e72c72e9bdcdb39b6584c8fdf70fe129693de070deb014284ca990c9dd19b3146ce4327359baf8c66dc629737a72830c4dd8a023ae9)
(pk 9 35 0xe727f6dc9677aca3879481df635954b8130ca6bac542b8f32c1265fb8185df9b3157ce4f45a3736e5c6d5bf2ba35f025eb2529e65b8f4bad803e6c0199c092db6e5f2739fa4374993dcdbeede11cdb96c0f0c13e95bc476b21c28cefb62b9b18a5f1ce721827ce53b8c4e6f59b61abece73771e5b34ba408743c6ceedd710e9e57ba9cba6b74945a21a9dfe69397460d3ce8044e6a1d73a2d264f28c753b9f35af9358a5c7defb32c277d391c3a6ccc64d5bccb6294653bdcba338cde9c93562f49057113fe184c897d825ad8e4e8389ddf86fe7e27889ff4d2737b15cf8552908fb8228b718f5f1e1d269afbc2648a3574371e1d2d934d2ff13816dcefe9e3d264f746315b6c3ee7091b9eb3597416ace7bdc6118e9227b9f7d6918473559dd1af94c055b6ee7cbaf16f443ffb118edbe28dba8c435f33789e9a2fb2c0410e73e5315c04beff338d7145b6a4a40ee742a5c24f1fb1b7373d64d71e36f1680935519acde89ccb0187e6ab394d60c36ee3c23eee95bcd665a3949bf4e11946338c18b6ebafde6c22110901a2d73a0c05712e3451157dd267af)))
(br 185
(pk 9 38 0x1f6dcb38e07747d25f95e663f490ab298dbe2813b8cbd6f1380600d8c3a4b9f0197cf935f59558571afc466f2ef6c1501b2c1378dc4c58b4df94e922a37019767708cd6b145a51b2acaadf58bd7c1798dcfb7e00ccb78a9c31ee3e92f806ed89de25386831e38e94a19566a63b18bd06f3ef0a71bb7e014866ddeb0ebdc065312f599bb56831880ac5552e9ad6f42ab5443a15d59a5a33ba4a5c04cb9314e441d2734f3a746770bea26e1d177dc5eb79fc07ced9ad57bc37f2933e156590c443b8ff6431fc5c2212c631f4853b1daccb51748beccae21f6c51e7c757ba4e7f73bfa3077948a9a5ee5587719cf6f76e4e8dc0676e2d4197197971cb44e5bd55ef76746b7b1cc627f6d2d6b25a7e7cc62755e7f31cf8e9a90ee32dd49db2db1d4c5c6331385cd72903d719bbdd52ed557ac34667d52265f5aaa5adb877c72e37ac4e6329b7a511b9eb5bd76edd7f308b8ad8c2278781eaf13ae30c49c32f2e52e52d9513bac30dc617a19b9672cf0f1ce8d7189cf2beb1b7f36b5f048557d71b2c0f13ceb3d62a6312270129806575dfd3f46b2a4f0aaf407b89fa6677b1ae3078dc6b7acab6f184449ae7df)
(pk 9 27 0x17aed293d69d08ceb3b79ad9d483e1d1dc9a73e4a4bc53d937a73fee28cdefb699ad6f1fd0600a11ca42de2e3ac8232f3b6a75579976976309fa4636b3fd7f0afe21bc3218889fdc51dbc1562f17f6cdad55d293048bd8ec62eebc235a85e6c59f9b1fb1c060aacca714225137007270c769b965df2931a158e87c79ce73c31d27576e1429e539f1ede28cea0ccfb56855bcedc3098756d9dbe708d91384fb8933b66e5596288dddead113acd7290d435f3776aac55977e156f732deb0e367d5ca55ebb3700d6a367658a3ac744555df83ab3e397f31d273a1275b35dffb8f5acc28bbc759c033d6222f77e667b9ef763f82d429cf0ca96ac70e9c5e6f49e2701f0debfbcc2565ad7e5704ac808a9671d295bd74c71f46f68bdc3bb3719db866b7ad762ae8c3a2fd6adec73bc09152d17d3c1276cdf9cd2e6cba632dae307fe9718fd35b73dcbb7eb9b17deb6dcfbb798f9b6739b997be0af59c537ef131bedfab8eedd2861d2e3e71b773fb9ef625c6d6b8935a6dfef5bcba61))))))
(br 151
(br 119
(pk 8 28 0x62e6d295a82edb96d54a7390a8158e53158882495c1a7eefce6fb553993184a622c715fb98e1398fc7d7a5202e5af42ce61af15ba5df9cb3b7ace3d8e37ea7b8c2658c456035a097bb3eb272c7ac29898a9cf1ef732ebccf8dc053453e98e6e3f96269d4b30ab74b6128c610af7e4a54ef37d8fddbac40365d55438fd85673b72548e5c983e380552b25b094b9a47f269b7356e126bb729d2fcb67c09e3a52564a4f58ae987ec70ab2999f399c889346115bb769aa9ebf78604dd9df8aabc726e77e240a55b8923f32ec0205539a6735200adb9fc37519a6561380bcd8948178486ab64737a62b32d2e5a80b558ebb18447dced8c5d5e504fd403763fac94e188924e1bdc56cf8055a8359fe3c0dd332ddabb1b8c5eb6b39669bd76f)
(br 179
(br 109
(pk 6 20 0xc71d06efc6de395b1e6f44bfeb36b6c8a7bbec63cb01114a5c7ba9ee6e5bdeb02a439cd939c7bd64a6cc3a0222371d39d7c5f4e265ac6589796f136fce4d)
(br 95
(pk 8 26 0x20cfd4a4f5a2d78b7e1ac26db9f78f0c86d983a73679b678a0c9caf43e3c7bb6e8335b36f147de996df68f585dace3e2d01f1c61276179b1c7c19afa4e7736cb13ab79a78e2ac56dcafe3c13272def151ac4e3d26e48b555b36c73ee65b9945074402f6c13e773670989bac0c353569e73f81a5a7f99cb79380e9b89d3a535691cebf7439342a5c044449fb80a24b7877450a02839ee09937947695e3cb9424eda78e269c3ab7b8f7309d5ecff2c2dfcb32ebd9b672f4d06e93d66b0e9ca5)
(br 89
(pk 9 22 0x58d9c6dd06e472c396dc27ae523085c738b4e173dbc72d61cfe9dbfed80af684c6158b6e83b38dbdbc3a4dc57482ac67ddfb1f9c6ed18cfc331ff3e267d5639d556ba3356c561d0cf581315613e2dc44313f10ed8733edfcd4c3b1db7055ae2d673a52a702aece8b5626b0bb0f0613a6f50df9c81d2e6927b9c2645ae69d5bc4f6bed9bd3d66732c2dbec9d65866f731ce2d045ccce83ed9eb5bfdca91c79b7134f1f60f8eb79acc7308e763c5b2a36f5a553f2ab2c9afbf3639c4ce18301c6e3fc389e24a73ca02a5c44b6ad5bc4f1dea7cd58e76d4ee93b7f5887f14c5a41f1db9ada48b63ed9bc1871c6061bf51c198ef2ba306e4948d0c4424eae270380f9e52d9967fee76d0ca20502739e54ba196dc79ee0e023a29bec558e3f3ca225b310249386acdee26317fbbf4eaa48e97112db3fcb)
(pk 8 21 0x72b793dce7adfe5b251b8611205deb014cd90d466b948e78fedba43a69813b88e45bc71cf1ec3932133a735358ed63b983ea145cf543794f6cedf1e519bd252a2896d2e5819b85fb6ff25428db891cfdb093573b76f31dbdf704eb5ac4e63f569a455f527146deea314baaa0c5b3b6a80ae3c616b1f872d7ce8563f367bae2737cecb1cc86534f0c4cf89a7451ff82ef73f73661e5ce6c9ceda1b9ca739ac497d3373bf1182629890dcfddbb24e8f8f3bf7b89c8745c785734ee6d2f8e28fbad8070971e055885729c9367cd386a4a5b021bbb47ee3c74837f848476f31c05dbb9d3afb1884d62732bcb))))
(br 185
(br 95
(pk 8 27 0x2907dc79aac7e1728c6e14935b7841f022df9a9eb336e9250bb6129b4c995d8b7ddf372919cd61aa1b9b013eb0bb5ba44f295d9cddbced9d805df074a893e1c72de022928fb877c790ea8d6c767db71ce055bcf29eb5db8f33eaaf78b40260503edf5c0d54ab2c3b71d4ed305a8b5bed84a31fbdcdf85259dae0c94b14931d0b946f313beb32cdf6bb12522a737442933e0efef1dc78176dccfd9076c5bd1cdb5ace1d4373ade71f8e3ad962aced89d6f71fdb92904feb33e15aa5bfb7798c50a59d4c3bf7184edcfc376f8e80f9ee2971e6b5f)
(br 83
(pk 8 25 0x33f677480e27aa2b8e76db75db9b2aef833ed78f2e00f5189ccf2b840e2a611bf8e3a0c3d42a26f327aec4e75e9e3c97f72c46113af8bedfb780786a2e13caf779ade6f5cdf39e6795d2861370aaa896d2685629d6b17b955ee5449552ee937aed736df0e8aaec2e7e1558adb768fde61d3ac05be6b658d66e1b8af6e58bd6510ab9b1d8ab76c6bbb13928cbad0eb7c2ac6e3df5a74f5ba814578f5c3e128b6e33877da3d6620949f38a4815f9f56635b9c08d654c674ef8546e4e5bc56ec372d93cf5f1f29)
(pk 8 33 0x36e273c4573dab9631699b66d8606c73303355ba8a6167f4e5dec262a5591ca2acea945fcab0be7675ac49597d24e8ed24d25db7e4fca5f3ec67d56136eccb5c79b4316ce962b6e6709d465d93212963fda750f9b2d841f4729eb66d86733792add4cda6a2654e36e3b055860eea5f2d9a73b0303c5029721f983a6e3589b492e2e6f9cea71fcd9acc262b3e02653692e7630ed0c20f9d667cc602ace6fc6fb1e1322fb1b36c96c3270abb5d24d639acdf8c7d437e6ceab6b7f4906dca9db2c27eddcf97675aae3cedbca1102971e92c5d1a690deb01ede31cf28fc3ab7f6c542acc6ebce3b78e33b3ef71eb550ec4c0413151209f1ef30efdcf367d7c17ded956dde675ac596e63dd6f4bb9f9b1b9ac044e8e52c4dbc383)))
(pk 8 25 0x5f3ddf6b5029e25f59148e279466aac5098d31bb58d73ab2e5952d544cfa50c3fbdab9954051705f4e8399f69a5c2e224f59f73b3fcf7a27df3b4d076f1ac14fdbad6355b08cc0574ade11bcceb769e57085df6098a89c3bee3b6f8552b9b5561cf261327aa52eed7d89d6f69d51542bbe47074b89fdc039f5db13b9b3ca97a23cced630cf74eb1567359bf6a389d6ed5884d9f0cc67fbfb237ab2471c107c2bdae6f19a15e66b0a80aff1b9afdc9e3dcace9d67dbb6c5960e7672a271ccecd64fe3cf586e69877db1f80d1035767c3a247737f38666278d66c50cd4cad2a359d6443be3ced8a4433ca2ee3d598c494b3fd3b56e729de2beac4d7872c84f1cd3153cbdb29))))
(br 157
(br 119
(pk 8 23 0x3bbf847308cfbb74f48cfa49a51846937c78cfa572a33257539c7b7a33ef292661efe4d17f08b62cc441b909a74993ca72d81ebc33e84fa2f109fcaf330aa6ab4c409ed1b8a8cdd1aec61110eeffee1dfb9f9ba5abf8464f2eb343e83876456d95e6297428d0edbd0ef9b5d8cdeb5938f0119ba32db0e968c2221531c718e2fe3c3f7acbd5bd0caaccf86dd8e77ee638a5f4e091b809eb69d64c5eaedc3c77e26cd1d8c49b59c2e22337d8cf83fddc7b1c224a04b295c944d879b9db5a05)
(br 161
(pk 9 32 0x2c3868b46bc4859fc789ac428e983f1df63b7d6715487d699b84b9848eb496c273746efe1e71100abe80529275e3cc3f060142498b8ddf62609bece275b49ed3ec059d1f69e737ac43e3d69269dc29d1134ce2372f005f13eb1a1d213d64d36e108998fe24d5d88fdaa4e11717955ac54601443e3c4fb72740d3bef17b4c134725594600b4c6e1560739babb71844cd3aec2d34ffcfb6fd4e0d76dbc39fb402ff85d7d7d6f3b08ceedc62748d3f1ce76ecfbf1a62f2689aa4cdaecde90bf5c798fe2387c4053133dffd2470e3813d3fb77fde34f1c7eefdc78c5fa7398fa7de42e6d4e1d8d4fb6fd4ca2e3cd3738dcb3e388a741e0577e660ec6169bbc478474992c389acebb1bab43a22050bac4ee3bfe73d609ff9bf1ebef0e8440ab7ef90c7efb01879fa8ec4dde96c66c3ac429114be3976d37ac3f57beddfb84d3a9c9a2f06dbde51761de38bcc7011bfda742f69ce71f8e81494418140298b9da6e14ab04de508bd6cfb24198f659f1da3f6fade34eb4b80afa61cc222333ca854e94d8e2f590bae8cf843df8e211dccd84bf79c3bbb076c8770cc7331f95)
(br 173
(pk 9 25 0x2ce29cfeef65585da651fb82a5381dab3f86b7f0939bee57078259f2fef59df764ae260dc26e9bf94deefb0c494cf9dcda149b61cec74c19f3c99e2edfee570c46a498e72bc18133f0f1cf2ba749ead346edd1cade97f2b7c6ec22bbf09afcab497493994969b0ef59871ff78a63b92f26cfef8312c52e2701e762ef8dfe76fc8e74e9a89eb0ddc2732ebefc50c1fe41362f1e7bb84f5a88833f8a99fb1239cfb8f4378aab1d2f103d2dfd4526ef4314819f786f1242919c8ea7097492ab1dc439a57faf2ce7bb3e4a7583c6243e7629ee7f09bc5def2e3f1c39873e3fc53a266fc4eae313ef1fc135c63fdfce1fb30ef59870a33fd68b613c77d89ec7f131e77dc171a789b3e27a5336377d9cc67348a7be12e6cf58d4b8c139d5699b115cd2ccdf93a7f76ee13d6fb310f2e633f71823e3fc4eb589bf3d63f8eda78bb15753c61112e8aaa4246e77beebfacdefb0e9dd26f5be49b7c259b5c67ac4b62e8dcde984f072db9c94cda5cfac8a747da79b8cf81096fb9b833ddf612efce637f620aeb17bf0863d19de952671fd6d9aac527a33a373428e763ce0990fbdd36c09f0bb60c2a73f7ecf8cff1f2b8d)
(br 107
(br 179
(pk 8 29 0xa4ac57f5bc749f86fdcfcae3cbde26065b63fb8f11dba68b8f5d3bdce622debe2cebebff885a59dde53499dedfba43a72296dc7953a49d09e75c6227acb6cdb7e94c974c057372574ab8ce7d2627e7277bcf6ae515b71e73bc5f65b7794963a17dc3525777a14a6b8c050b8c405c7a4cb68aefc95dcd89f4c3f7ac29130c26fcb6b785da6d21f423dc7cf729159a66caef03133f59b28cb5c7837e79302d2757b9b2983f135fcbae6d5e3b69a5af59cf0a04e89eb49855b0eaf29fd38f5cb876149c399b6480891925145ad17f30a4c52515b39cb76f11861892b9289ddb77b36f9c2abd2de3571e5334ef8622fb9b7b85d2d0152622b4e6e971d)
(pk 9 31 0x12ba18cd5ab8efebb2d85c30d977bed6f0137979dc38e3bcac99dec7155da5aa2175ff617db7ddf8af3813e751aca5a5b1b808718bd76bf8483fa477f3ab5760f2dbbf0dbeffda5a17593bc4dd60af380aab3bda739d4c48f1fa317dbfdb85564b2dbf1e0c37f149deb2fb37eed61c3a1efdaa2eff9ddb9fa5c2e5334e7dd9dc7852050fca6e6d5e5b51597db1d0c886ddee36fbe7e32d7fc5592eb4cef3b17edef595e73bdc5428ceee371e698171d6f00bdb8bc6dc6a5d2b79b5fd64cb4a39e57349b71126aedc79eb66d87e2b8a66ddbc95ebcba5fd7c353efc43bf3be1c759134ed5fcdfb14a73ad7d198eddbb4d6759e70285fe771e3a31c3730852267464d61c290bb8f1bace051176f0dcc2fe169d2617d98adfcae185cee1ef17dbebfbbf3bcfce633975eb3bc0b44c30fdde860534c3f02d9b1))
(br 179
(br 83
(br 152
(pk 6 20 0x4d4d566dc2ad5fd24b3f465b588e2efce651794ff7ac38c19da232febe5d25762bbd3adf4186e13394834a5b2a73e38b1125b63)
(br 109
(pk 4 9 0xec99a4bfff97ac3a570df8f1899f)
(br 124
(pk 5 12 0x31cfae7f7184e6271ee7d738fcdc04a2b639fdcabbf71e63)
(pk 9 34 0xdd44e63372bac48e4f19c0e13de07877d8aa571844ecd2a4579c073b7265729b80ee72922731e3cafe53a5379eb6aee339c054e9eb2ec2c32889e73a38c295ddb99b4b4544e1aab30c3ab7fbec474a26370cdf4dfddb25a620bb4975c781c082b91d938cf58dc4eb676e15e9ad3fc185fee7279b71eb66c4cede98c919d4c0298f19b858673950992db563727807c0af86a74cae247ac0afe2a92e9ebe900a294c866107d87fe74976b438ab53bdb97f4b5e14d7186af63b35f5b14ba9d76e2b2e69c18f86e1250f5c3bf863d7f1269ddbab371ec731dc7ad95fcd8e3faa7559938f2cb887dc7bb7289fafe1bccd974097f2fe03e389826243500a5cc6733d6d3d5b842eeddc787ebacd309ce5f668be833367e6e4e92e6f2b9c27afecedb9dc7806bc7e836395b3825de97d52c3e43e1361d2351ac0dfe837acc64d64c2e26068e50d4129571813daf13aadde67cc62486f039fab3024fc9e8e099773609270457f9d5fb64777a184d2e7e0179da6cd370dcc654eb06f0ca6e6d0aff33e8e531ab4bd0d5ab139a74b81c37132b8571c015ce6e473adf62ac9c6861bcaeedd5a976398e74122a371f55e67d8ead4b9eb5bf7))))
(br 89
(pk 9 29 0x3a45ff9cb6537363723a572570de19f4377fae3ed84c8917f86f58984e751ce4c6f0cf58397f639897f4a69dcee3cf2cae7accf827db83ba27df7bde4a39947bda70770c0f8715b3a499687fe66c879a1d8e77f77951cc05b0c4c557f33789d34fdea716c542bab3d63e99f336cd6fc76a46014ae61387ec491366f899a472f6d3a5fc03c7b84f5b340ebee6c4e6acf599c94050118fddb89bbd37257367366ab4fa15c70ff9a89aa4547d33e734301f66bbd03cae76fcf8713d26e6c673497cf8a929eb257e725589e95dcdb9dcfa1426618909ec71fb9ce6518985597f539559e57513da33fda4eae11ac44e9d293d217cc27ac2ad3bc5d24b2f6730ee9057157896c3169dd367431d2fe2afb25b78c53d659e6a2633e17eafad62539bf0e92ade738330ee3c7ac48f5b8f074b9fe54b3cae76ede03a5c08c231115d07d658fca234e1d41b9b43b6d9a5b726ad4b8481ced7ac448321cf1859a83d735f14a29211cdd261db4e4aef9ab63d5a62c199af590dd5c7d735759e24ea3219ceef3fb8c1fdc6cf944f122b61849dff11c711cbe2b6c8e28cd4eae7d3fd2837ad9fecb113ff9dcda199f4ff7)
(pk 7 24 0x1b84a7b7cfa7589ee6795c780a71a497cf99f0df7393e706ac649bece7a3db10e4fa325c889aa2875abff1cfe273b1a51ccade90ecb4d59cf2669fd988df137f86a67d2e4331a5ece2258a5057ad2cf06ed9a75be74e74993c136f34e77e2789e88c4dced838fb4f3396df3659e7493ad1ab4f738e83549812b489ce63ff0dfa30c7ceef2e8c463f74ae7c51fb114b81cfb4f53)))
(br 95
(pk 9 31 0x14430e1ccc07b78492fb98a2e5bf612469b638bb426efce1d313a4db698fee1f7b1128b33160cb785a7bbc42ad6f05a8362cd41d92cee39d197c2ee64985e95ce86f767c4e9578bb77098962f77941bf3743335a4ba45e3f874be4f7899f49a0c3097dcd8eeff8f01d6709809efbff617d67ca8ddf6133f0959f1483a433b093ad3576e4b64af61cfbb398e3311f771e74f6e2f3b45c3f69caf14874eb02964ba43efde2130bbed7656978dc3301e892647e70e7c57589b8273bb2150ae03f6d95ad390e5cc7595e876cffb863a22ce7e2a73e70dcfa6fc2adb188e9352559ce6df7ddbc67d8e388cd6f39bca39c8bb426171b99f758cf8892beceb5bc53ceed25737a15be3f9ce66794a6e6c353198b767f93eb4bd77e07ff737b78c63fb85dfb99bebb173a31d2de2939e186eeb2db18ffc1bd3a3f5798fd83f29c7f0bfb98cb3fd9aaddf86e6673188520b7c41339b3e150ac3b37f08ac929d7c780edf19c0776bbf61ec576270febc132f4b4075334e123b3eb22973ac371d218b87fd184452b3815b7)
(pk 7 23 0x151b9eb1856f19a0ceb71eb8de21777efb4d417cdeec45f6439a81cf5b9d71fb87e41e3f50a76f037b3af95185f673edcdcf5ae375398742e224727a6ab95daefdc7bed8e184cfbb4e6e3c2e3f7db1da73e9ee9458bb707b20163a74edd9f0efdc233d6efdf63f1319f628a4ed49baae33b5eb34e31254b8cc87c791d52373fec9f6effdc2931c88262e05)))))))
(br 153
(br 161
(pk 9 27 0x7efb14f5e11451b77308c624d4fd7c3bbf79b3c56beae5129fb4e565719d28459a245111d9c94e1d5c61a97f22e9ce7d52d5c2f2455bc7759f3274fbe79578b33b6db16f27f0bb359ce65a95269d6e976a741a2676e2a761fdf455ad7943ffb392a8ad9214b5471e5d58dce4d5cb9d653f30a8be8afb6f94c35bf28ed65e672079c42836c484ea8dc85e70b70a8e5bfcb7cfb79bacc3fab9ce3fd58c93b2a9627fda74b926af235eb0a7aa758d9afb9bc84a37692b7c79a2ad249e2f33eada94cf3fa6dc374cb576efb392aae8e7cfdf1bf66cabe4b573e1feacaaa65a8d4f25e2fd917cd5d9f3108d67cb8ca7269b7799dbdbf746dd645e5f59da65939b6ddc8af2ae60d36e0409f38e7ed64442e67cbe1f4ccf3db85f5402f319bb4cfc5a74e1cb5b38f25fa676e54ed69cd6e3057c8efbe05)
(br 160
(pk 8 28 0xbffb927ba0b565fe3fba5db89f2e24eb5afb80b6e4aedd226f45bb89aad16ba37f9262dd55f09f7c473de5cb6e8c9e11b0e3f8c406e316dbe7bdc7d234b8deb34c451a9a515fca491c3fbdcf5f6bc89da63dc6bb73d69d21f766131252323fd6846dd8a425f2f2d5cd956e317ae2df388fac896c2ed6551eb7fd1cf03bb99328f95785bf17ad6a61d0aa5fe451ebdd09f56570fadf5fc2ce145f635b607b79be7ad6f698ed2328d531998eda528dbec511591893ad656b3e35dc64af9e2d99f4236edfff3195)
(br 170
(pk 9 30 0x126518fe3161c3a34314e80fef96dd24e8999b06f364d9a87bcaf62a76783bceb6e29dacb10d4e8092b868ddcc1bfe76e638a3c7dce7f21a4b5e315ac770986bb71b92b93b713a34d67df6ebeb7e84aa2b7dceee35906dc686a63f761c76b8d653539f3b35f4444749a8dbca26e36e7161c376f4d398d66572573f92bb246659cc495d5e06d4b51111f9c07c2cc6dd8cf1726b0edb612fb9ad2b8feb7b0eb6caa87743ee888b0fdb3b69473712a8e9456a841de8cf7b8c76bddaba39e1bba35c6be737959e44ab2af292c5cf552aa12bf74aa42c54d47f1f9d5634c54d3130e11ebcc48495d7c07c5996d98743be4aec61dadbcaeb88b6beb8ffc1bf933c6e6dcb5f795c1bfe25022397c95cd99bd583496bc1bf93b837257b573420ee573fd351adffb5914ee4c7cf7f0cf0d5521fb13abc49d16cd876f91c08d62495c1cb54a3f097c9e7dcd24d0d66a3efdcd64726b9d5e1fe6a4473c5109ad6c3b9aca32b9e73ff478f9b8caf0fe6b95dc98b64077b8a6d695f759f12ec5edabc35d278b7e9aa5776e359b98ade9ba130dc6ba5f4e4d0e8aed409e739cdf9b1ce6ebe737641bfe394a56b14dd6b74acad5ff71862fb1b91571ad5ffbe05)
(pk 8 29 0x154f5946451ccae299ebf11bbfd6a21d5962617b807cc17395bf744230ae329db73147f758b7b56c57bbcdc9ce612da7466c3dfcc602861efe1a919f8e73f187dcecfb72463f513cbe6498d4308e8bc3fe7746f3513d6cf1d94cb62f0c277f24f76e78b957bdc4cf75fd08f27f213307ef5d51cbc5acfd0ade425ab35a46f7198c3e279b7a73e215eb4506b6e1cbd6f7372ab9dbc0ddb742339be771595f9e9a8bc06d4453b745a27550d0d5e22f4272df944e71846637e210db519ba3f73de462b0ee4da6313580a6e39d506c290af73f39c887e73c287fe6b7bb7116f8dcd6f59554c62bdcdcf598dccae6ac1c4dc68cf6dc8afa76aceb35beb933dee31994d4c8ee632d96f0daf0558ee63308db988a7b111ff5f07ed59d762e97d9cd9))))
(br 95
(pk 0 0 0x0)
(br 161
(br 144
(br 124
(pk 6 14 0x5881dbd0fd0bcd9cdb939ab4b8d90fd7c2a1bf36562fae28a736fdf279d31fa0fbe2faa928adbe85ff)
(br 109
(pk 5 11 0x3c99f668dc7ee9429e2de826cd8dbff8777233735)
(br 103
(pk 8 23 0x7691c094ee3dd19eb1d8996adb8fa0f04e0df4e41e3ac7a95e1363f360104c3c5c56bcf3617b25b7fe5a85e3a7d304c79b6efd0bcabb779e77d3992e3ce7c731d2e377d38b30c7b1e7b898e7d1e74cfca20eaf07af96af2af36ef171e0f7576e17595541ba49ae6739d18a6cd888a91d2ef2cd15a8a5a099326e9ac9e63f1708a9a830488cb374ef302056e502a24d00a29570e5ca69096e99b1dd8e63c53649eb008b927fef033c0c52e3c4ee3)
(br 187
(pk 8 22 0xdef3f5655bc8b88e9c5737ed8f1e35ebe2ff79febb73e274085c55ff719fa3be98b8dda3bb61ef721a95bcc2acdf9a7090e9d350383de435253663b9cebf64af397fa9c17391103971e55ee8267239b2ea6fd761a95e775a80f63cd99214cbffef28b4ffef00bb5b72759f06aff6ccea7e176997764ef5a8ab3bdc8355380774b269952b22223ff3f6e557b9d2e1725ae4dd595ab3ff63f09beb3ac2ed591c62cd4b9cb9ca6af797a706affa3719441afef3673677690b8b66ed0d5e26f4df9285545e272b2afb8c4823293d5262e32a4ed14a4a775025975e700b4de65dfe247718b352697746b8bbca6e75880bc4cf81d5e66cacb273cd86673955fad)
(pk 8 32 0x3bd8758ab58e6cc5728db1ed84e64ab39f69934cdd9c8a3bad476b1ceeef229deb55f4fca69c35f26f4fac26b56dc2fdab49ce5c6dbad44cff971ee97193500b6e07132774dc799236e7e73d69353971fdb9714d155a824564d5103b4dfee7c1fd204ed4bfd415d710ab7d6e975079466fc9b060abdf677f899febe51b9c62fec2ad28f4a74e22d13450a5d4b8cef765c65d9b72ecafb8cdb9cfbd7106dad9cb8dfe9a0e367d3396e86aa709b60b6bc2ed3418ade42acdf94eaa4ac73fc73d781b8ec87601db7e74d5061af2539cf9a4351377423873f6d79b)))))
(br 132
(pk 9 33 0x34c551169f96e8fdfee978876f372170fbdbbb5f65d0615f6dc77afc5a1e6dbf3b7a0b5c7e7279bf395f3398ef3e3ece2bee34d1e79ae978a75dbbbfdf1ce33f4b75fa73e53792f952ad91e771ac9fa7fae2f10c3dee70cf5ef3594e810ee7139f66af9745f579753c7ff7efb11971b9056a9fac4bc73abde6337a2d1f9cdde4571ebe5d748af4716bfabe5322b75de73aa59f1c34b5df17d4e4d39ea1fa54e45e33f386a6fffabe0c114ce4776eef37a77f8d9c537255e915bb1741519c78eeadba7420f9559deec2e3d692be70a8c2ff573e693af7857a6d4c72999cef19fa37d85ccd8c72a5db8c74dde99f5b7eedcb8ea869e21dcbe76fdf9db8d425de85d5eef36e4ef89de8db53b7155d1bfabe4172f0f7e229fda935c7beda6698d74aaa9c6fe2d0352a5aa6f28d560c08d7c9e51bed6778b4cba3f2f0aaaeea10096ab8c23ef7d395675f5ace152f2ebbf1f86d9fa09e70bc1cb65d57a8f6954a3293e2557214f4dffe6d5847ef3aec83f179dc3b8c44857bc1b7c79bedf81c72a657ff93a8a5b3f4ef73bcd1523188612a3cee3af0c7fd26df3fc49e32e04aaefecaf8df9df92f8bfcdf2ab2f32ad9cf129bfd74e707c7cf)
(br 126
(br 165
(pk 8 26 0x4515e0fde3bade5b7e8632e107c3f5bd2e2f34c304f7c86cd71e03eb6c263e849840743524a26e0909bbf1f95a4fa258ca527ce77fab9ce30eac64bd5d763096263e41fd881ec8310be53ded59dbc3095bffc5bccd30bcc266fc24e43f07aab6cb1e706dcb86103f0a2b6aa1ace731f8cc20fbd5d744f0c4c25d71eff7585577e36c8af57b57eaced5884c2213f739cade0c3fb0cb7bfc850c1c42b79c8bddb8fe14dfac8789f0cd269db313031dcf3f4ed8f3f6c0cf36f0d7fba49fa3bdd9c977de0cf0dcc3f39bfddfd19bf3bee32e3581e78ebdf3a4bf5de456f486b54267d9d3)
(pk 9 25 0x2796f5193ed42339b774dc7bbf0cf6408e19cc2ebb3b030f366759c872e7d3e7b613988f71ae8bae41faeb3ce555876ed216eb8f73f50d38929dbab7909270c36ce5d447e73e8b7f3f6e1b7b55d8d25e42d846653bc5fe12dd593922092cd05edeb21242ddd33b713394bc2bbcaf2eb4dcd86aff6e9a4b534ee31dae56734c8e7e0ae9e79f1130fbdf82b946ba736fd7912094d863bee369c5db784f13422ef51a17424ce1fa38347e26ea19fb722dfaddf9cdd96f471fdbb75de9abec422128e0c68cc1ae41a5d99db0b3df5a6f0cf64db83871eedcdf0e7efd63b94e1b60f77ead2e86e9e77bc90bf44885d622971260fce147f5b9176dfbe5a83f69978cc13d986b49cc3f348df3c452e28e7a28ff2f5387fce097693f34dcd4957c37783ec337aad2d615df641f965e511b8411d51b86f71eefd8734ccc59b8dce34d576b50d7e94ee637aa333fa955d5c7a3da4805b7186f28ceb29e18cdd24e66fdcd85f646f70f86baaab91a4de9e50d26a4645778effd7366ddd1ba4aedc955467f9b7736f2455aa9c794fd5f671bd0df9b238c273ba1cc37929d2342bfc560f739fe2bad5c4d3e6c8e126adbc12e7dff3))
(br 162
(br 186
(pk 8 22 0x9863fea2cf48c23246ff1228cbc1190e2f9c409bb2a23a8cb5db83ba2479304e8953bf0f8b3958b5daf314c6223253a53cb3c8c5f1adf288e8104c24fa1887435e6edc236391ce6a41d953922755f5dbbcd645eef1a76dcf2bb493026788c931d3907049a71532587ce6c74376ba4268561cbd76e511d139688aa19457a9a49b0b46df0c54e755b7408261d725ad93081a2630b615d9b76eb84540e556be8bd08cf2ac3875dfbbd17)
(pk 9 30 0xbe72119849e730136e1cc265b269f406d4545f1ab74343a3917377a5fe0a3edccfef791857cdb8ce472ef85da4b41a6170afa3bbbc764b7b7130357cdb8ee2ad85a42e3a8ee26227eafa177c61f3b7c3e7f99b0a68bb5fb4917dc9354f6e8e7a46fb7e0d75a528b5692dd4204fbd7d2922a2ff6ee13b36fd67791594e5b0ae6ccdbafaa4ec1848eedc0a1456222aeb14ee47728c3a42e978b742eed2f3112605da1a22ff0bc31e205e6e177ea92392bcb35be39857365b1161c9e420743c702aeb77875e4ed0c2cce48e4a07185cdb1ec81762bb51322e3ace4d399e51cd961c712ab4a45e16f1fbddbdf4131aa90b92df33b703910ec3b7685efa541351c180aebb4226b39e538430bc8996a3aff37ebe0ed90ec6783390616dfa967f31b34d2d45c17949e7b709e6f7f445d2484e6dcbca3948ee96ebb42e5e0e8c222ffdf0f))
(br 119
(pk 5 11 0x11cbe1ae32650a3480f0cfa0f2e229976e31f56c5c68fe4edc550843e71d6f09997)
(br 96
(br 109
(pk 7 19 0xff3398e26b504e0c7e37214a60483ef3fedb0cebe1dfc803549e760990838611fe6703bbd3d2e471ba6a2290ef213c203b91fee6e6c77212a22bc8ce27ff81c54e4775bc27985f58aa17362b96a22f097c767956f397fbc80e799e098115f1)
(br 186
(br 107
(pk 7 19 0x3b10c7715cd990b498769846f19d1a5729b355612f32993f1a7b700a8bb734cad6acefb7783cd3a69745a6fd7d6c2556c1f1da74e276e433f056181185e685b1187130db89a75a5dbbbfed18e12edf4ede5f4dfb9)
(pk 9 28 0x3c51c7717bbd5aff1b3789461928117c744ba62a533924bbde2fd568cd874c2ff0d9a281850264a812237cf9d9f447123f4af81815c0914841cb897d7185737a1273eff17ff5cd90e076880a79d45fb8be9c8571bc0c564ab507b9b1dce7c9f2e2d4defeae33939909df8e6ed70edb88469fefd830fd7496dd7137ebe74dc68a671d371d90747621caad62973f40e298aef34e81590572b7364a139e0ac744597038bde64372124b913f46103bbeb333ec897454eb07c0eed390ed10753f34cd1f92d39f591dc622657288718f19c7111ceca81e21c76851f8ad2da91c8900b499e0f42ae31f8e3fe4f334acd53fa727d1cdbcedefcace5e4c5f085bf15d7180b9b3bdbd255822bffe737641275ffcf0ed6a6700baa985eef3c44b0ab8ed426f3c39e20ae5617c0b3ed41e1273e09ef7ff7e5963b3d0ae8cd9ae33b85a8fc77a658713edaf1141180f4b6167869f3ef768711a5788a054c69017321861022f94caa0ce63ead24ef01acc1ee6ff4033a57a16de515bc85cda78cf2fdbc556737b7))
(pk 8 34 0x2121dc6ef31ed5def13947736b7a753567ab31d888dc63c3ab8c8729ed33fec220e67d882bc758bb5deb798415c57df8e8c4d5e3775ff28bbf26f3e5edc5e0981330dabbf03a9c7f89ad2430b9f30eb699a5e24b9de3bb5deb78dc30b93318717bdf8ced45ef118f59cc7972ce76721266f9837bc67f7ffe932c47473db8346f6f3fcd37f99ca4ff1fbffdf9f9dba520ebe17e52fb77e73643cf3579f22c70bc5246f4220571a149a23f339ae5167ef1de203ec263ce95a8e79f0bb7384044c63ba9c469cd104c341b6ac39345eedcc20be2ff9d6bed7294c38e3d1b78cf69b0ee942bfc34e243ea93f1a4e4714e8e54e63f56c294b0eb78bcdb9639e4ded00461795f499d5de53aca3bb75886b0e4d74bb56fefde515)))
(br 172
(pk 7 19 0x388ea4a295562ad2ae9b1cecd6239899f59fb1d71e1ca7e121808ed62df89bf0f8aab1b50137e865e39b4eb49008b859dceaad256d80569376c71d937bda696ac59ea97f9e52536e5e69ce6cab1f914734d63d907765c8294bbfc776f)
(br 186
(br 84
(br 118
(pk 7 20 0x7ebf0c4353a1108d108877d8a91cd3e68e7d0eb6194eeae976bbc770bee21a9146affa0bd7d6a3b9b7397507bf4745dabcae14c7069b3af0eff88528851ddf10bbc53879e5db3c33b34a6b35fcd83f2f396785dd552b397448bbeac3ab4e43453af6f92835081)
(br 104
(pk 7 21 0xa65677786dab462b6a0f8b6c97d944abb718f09e47860f04c7fe229af5d2310db3efbd64cfff122106c367e388a4ff031e2675c759b27199b61a265e41efcf9923113d1db31678629d14b45425e61dc6eabb1ce78e4870e73eb319f2d566af366b893d77b0852150931568beef67aede2842ea3bfd44a6ef7d8abc89e672fb94fd57a53bfdf)
(pk 9 33 0x252e856a72e73ee8cf32d25c9e62b25a9dc532ed3d9afd791db3ccfef59126f99b158bced29ddae3ff25ce6c7569b333c60fdc625d1febfd0a17de475657183d9e854586346ad1cd95b35877d928b1e16666cd26cd59ab4a6b21b6eaef78183d3c8a857f8c576c7af10c8a42bba659aad3957b1d520929a193dfe0f5690b1e8ab367ae5428a4264968e4cef1188be7c8725be59acf06a94864f2117b3c2cdcd8c5764af20f73e2413a62bc4d90db0ab4fbd8e853362792b7de5151c4f06dae2265f179cb4c2eb7dcafb77e425d67c31556972d6669c33988853395965289eefff3e15a18bd9a42bb5bd71569c9f42b149fecf15d490f9b1446757a786db349449522b66c85e8c451144521dcda3947725a2855662b5314ca9ab571aedd190877c87d0cf1d6686a9aede68aa506170b33d3a1462b24a215c43c4a2fdbd75d190cad1c5153975b)))
(br 60
(pk 7 24 0x5f63bbf59c8e57ae84cd38be3a07b9594f36eeafb5aae339f23a6ad84439bd4fca722f8656a18779b2bede43cf0ffc89e5d184717dacadeef299c97a69c488a473ec530a769e74d650a2257ff88f761dae876c95b094d5c1314bbd0af22fb4e072282986725eb3ddb877f4475917)
(br 105
(pk 5 10 0x5efd538e8a7b785d0622c37462fd92dfe478f4bca1)
(br 33
(pk 7 21 0x2bf1c896cd38752e4ae6ce986127f8108ac8e9c6f4b7861cf5c66717ec92a6a8a0385636cb602121d853c4cf455d8496b67c8becf7963ba9d285cd867c83e4a1d579ab906455c69a908d1c80f8e03ddf783f1d09e8a34eaf6cc940b9b79075cf9e9c456f4e41db25790dd845864367ace38756f3b04b378445eb7296a2e4d45f2f5dbc85c9561d00e799e95d1b9bfd)
(pk 9 26 0x2b590bd6fff16d1c943a08e392e5efd3c89057bb0d423fe67a29c825921708a22a5ee9f3cf5599f72a14d98486a040d54922d68532a6929cbe75ef4258bb72fd9036c0bb71d8e9885601137f699c0ecd109133ff5f4ef24ae6c271a5de2ff279b37362b0db3b4b4b607110d4871c01c71135712f8e1b68e2e31b6773bd31e72b3570303a5fbc524485baf184c97369725239cbc8775a12171d84d2526d436de52e4aad0902f4e2133d29b37e8bd5ae6c17f7b498e6739b7ebc9a4ee09b78563b74e19ec8d984c1d1d8de93c089d039e115b4ba289e0e1789867782657c6716a073c8402bdca06197446e35da5d14b3d661d893bd59979fa6f5b09b334e678e81d2d566af0ec8ade2f5d9284ff8c3da8bcace6a4a66f686dab52d09f2a74c84e563d8daa75da08a8e1d249895bfe0ebd398f83e5aade8613149558eddb82309736bb5bc95dba5c71efc1dbe80f0630827ece42e1fd9e1)))))
(pk 8 29 0x7178ea2706ff1b76f477788efd7d0ac48b6aff748bcd2b7bb4e5f64a471abb3eec9a177794c215bd9e9d7fe3bb4e651874ff948bce5de19f6e177de99d5a61f79b5c65f77e341bceff3c9bc442e4d652fb36ec72d5dfbbd2d8317a74ecd319bec722607e3f903ec88a5abbc67a63b6c269f49a70678dd92941f6e57d9c94978bf6f26bf62fb91a64ef68d5d2eb63356a5a1241c9db7906290927d1d84524abca7252927ca7222f6911871c067a78eefcb5b134ee34272ff31ede2f17cc2198ed664d03ecd3203a26be795d2424ee39c98fdab204c6f768cf3cc73085c9a2f31)))))))))
(br 107
(pk 9 28 0x7b9847e1c5557f1f80852bb150a914973ba15150877f139f5a49a4c221e8c8b4882befd2473e2b5e0ef45741143c9b6a315ed5a615694884a37e9aac2acaadf593b5e0b5a6346ab174e6f1214fd8ee3d087e061c71fa2bc5db848dca4a11dfb875a46118dc84e68a7ba8ca2ba027b99f6cc4593698d2fe5d949fc228d6b17867d7684316cd541683de212fd498eee8c5e6b7491a9e2e70e9d356c2850d4f1f71117b93b67e91c7d56a5a1b44b6e3c44451dcdce71be696a430a1d99f2e5569ce7e028a5cae635717b8fb885d33fdb93086d73ce3c026ee52e21510ff9ce4481f3f8769a46948ab61185d189b3c51b99753a53834e449ac9497ad42d288c215d7d1f8dc04e79367a17c442c9d78e7ce189688989eb428b53f1b8cf92ceb37493b9c80f3885acfc4accd63539e18fd3f210fcee330dc5190ae53f429eb6d5c1ad56cd0a4c9568a96ccd22bb4ba28f330b9c2167b986b9d290c38e5ddf5b1ef74de2f2ecdcfd3f59ef15d908bcc21aba30272ad386be88a2052d35aecd3b7cd9849152e373d7261dc3bf6ebf9ac84edc055fc573979e9f79db8c26b25f1ccf94d9)
(br 89
(pk 8 24 0x19f7f4ba8d241e67c042ad0d1424e46719f5fe885cf86e77591321845e22b85e60b45f7f25364bb6b00b6700f8a9915c279565ee69cb269ea9eb0acfa970939cf109ce45014f2acdfddb35acef73d6016899e5dae5c396b545eb267d9ddb0930ff285677f63ba98425db8a96dfba52029c9d85334e6f409e6f72212cf8cfb3dceb3264a618efde184267f5d266a33e43726721ad5740afe2029e5708460b4cfb8f5fc9a9eb71e09b8f5a984b3b3e5d866b77908d)
(pk 9 31 0x30f0d233fba491516bdc54351cf7fe867fa70783f9cf9e3f14d3d710ee6eeb670783937b3836187cfa9ff4570f2b945a07a2be9dcc3bdc2133f9e5551d89939dcf8e7c3c0f3ba2a5986aead339b6105ad99d194e69366e6f7d7fe109b30d779fdc7bfda70fe1d386a7586f29f32fe3b37a795a63eadb1bdef79978edd0c7fb3f88560a777a162a2b9c6966727f33ceef119c626516bff7caa04cc2aa918dc30b5a4deeb38bc6cc8a53de7e8ae028ede6ffbb0308bcfeeb0c3f9bba48e7bc290d5fef11519bd16b3cf14224115c2bf95a5c25be29a464db158d48b7b61a0f69a133fc4fa73f92ac0248d36c9ef139a15b0b158fce37f9c16bb6311db20f8569b60f7e88b8a2bbfc6f47f865db3c446e2b3558c5d18eeef6c20b476ff4307b14e6faadd4e7015da8c671819f71ef709a173ba883e3b96d2e2a7ace6ef366ff62a28a7fd73e2f4b3b50107d3a538fcfe79462bbfd3c0fdd956055bdff48acd766cab08dbf74906f468559cd956797f59e91ba4d9db081e5e37e7222107dd24a84c9cb84f2b15956d85d25aad3a719bd6a863f76e94aeff4bab4917bccf29ccff6fca7299a73665697fe7454349117a4a74eb56fca0f158cde166a3068d5e33559))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2.result
