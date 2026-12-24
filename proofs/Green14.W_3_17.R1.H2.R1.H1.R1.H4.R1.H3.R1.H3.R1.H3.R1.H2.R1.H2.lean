import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x10006d8004cc000f4f3bcc7a1e580033c00294f1bc4791e180019c0041a00036779dd800149dc76cefbb50002c3b2ec40022cebbad000c8800201d474ceaba5000a68006a400386001df0000b800881cc72ce6b9500000392e41ce71e0003c719c58001c9c470ce7b8500049382e01d06fce8b7c781bd80038400190ddb75000bb372dc4001ae001426d9b536eda4001f2000866c9b1800259b06be001890005d35ad64002c4d5b546b9a9366d41bc69e000e50002b800771a468e001a6689a134ad0400160cfb3d000568005199c66cceb35000518004bc00290cbb2c6619580054c00314c9b2465191332c840016a001c50003b31ac64002e0c5b14639898001b400214c3b0d0005730ac218860e001350007e800814003ccbfafd000f82fabe400076001ee5e9792f6bc1805de000445d975302ba40033a001b05c9712e6b84000ba00051000ec8006e96c5acb6ad45b9698002996859cb7acc6096531eb21a658e000cb000308001796057e000f65795d2c2ae400166000de569592b6ac4002ca001785595580023400308a9aa4551512aea84000d20002d0001980081c00034a5a9500116292a414c51e0021d0000628aa214650ca6a85000238000a1404fca0a7c5393d8001c4003989da744f139800491384de001664d9358005540032c99a65000b026298400262000844b92d8001fc0036a001d30000c80004c0000a002170010724a9212648c93a4500101242904000460001e4791d23e8e12846c94a344a9192568c4003408ba2c4b11525e8a13444ca7a25000b98005011043e0011b0004121a864001e600055000318000940002a002250000720a8210640c83a05000fd8007d9003fc809fc420fd2127e4001d87d9f4428f92167c10e3de0008f000541ea7a40012a000cc3c8f11e6780f63be00075000dc8000e0ec3ac769d5000d580080400038739cd000261ca7240036c719c43a0e11d2704001886f9bd0005c8004dc003446d9b4370d91ba6c4001320009e358d58001ac0009e0004a348d18000fc003c86799d000f019a660d032c69995000688001b8c831c6498c350c51ae620ee30c88984588c180056c0014a0011e2f8bd17e5e40035a000aa2e8b98005a0b82dc5d96d000a2800724003fa001ff00010162584004205795c2c8ad8007d0ac2ac59955000c9152540b429e0017f0006914a520a628e00199000be142504002e84f93c2889d16a4e4001aa00035000181324c400412001f2258958000409424e0002a24891800024004284791d000f511a4609022e001ca2288912e444003484390c268858003088420e00187000248006f8801fe0007c1f87d1023e40016c3d8f420879800634003003b8ed000ab0ea3a400112000a01c8718001e400134378dc1c06d0e6360781ac4d8d5000fc8001006819e0005a198658007a06418e001ae188618002406017e0016d000bd0ba2e05e16e0018f0003280073c003a2001e2158550ae2a05814e001c0148510b22840013a000e3000de09a2604e12c278941684980031c001dc2388d000b508a224001d60013a108418002f8400fc2187c1203d800564002bc1d875000d98004640038c1b86d000f680009c00452002220c83180048c000141785c0c02d80001c0000415855001050521402c09e002190001704a1202608c19845000ed0421003407c1a83c0e01d8006081c06e000bc068190720c4001160019b000eb8001081404e001d40481102a0801603e0016f000cf01a0600e02e0013f0009e8006500801c0480c0280502e0203c00c3480430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1010000304000000000000000000000000000000, 0x6b421c01000000000000000000000000000000) ∧
    ClosedState 279 (0x10000344000000000000000000000000000000, 0x1069421c01000000000000000000000000000000) ∧
    ClosedState 279 (0x10000304040000000000000000000000000000, 0x1069421c41000000000000000000000000000000) ∧
    ClosedState 279 (0x40010100304000000000000000000000000000000, 0x1069421c41040000000000000000000000000000) :=
⟨(br 141
(br 165
(br 105
(br 119
(pk 7 26 0x365eab7567a8a7ed833c9419cbf317b78d6b388f98abb6793e0a075d0cd5e019b7a668103a42d9acc211871bcc96bbd13d71f1bd3e360da7f542719e19fd0a3e5315d1be6645c326c245c99c1176deb7090db14c50499a595ed6921d396729d40a7c331ae08bb03465f488e50cd866be23d)
(br 143
(pk 8 27 0x6e87476b081e15a866e2311d9b63c3fa6d6ed9dd13e5b2a36b0199dc18486f871e7d463b61de586e7db71b0199b864b7538b71adee13fe318c7da31046561bed6f6c7dc438daad453459fe53b5578dcb389d818c75e31206f5c5170eba262f7bcdb2d50bfdc267c0d127dd3d1189fcac372757dd9c4b7538de080cd8bda2abc4ba6b5d86db6af0394e13ce375c586c79f4ac7b8d92cd6e5832d4faa77a9eb6e710cc1b790bdf779c53dda0975ff32744361705ce8a782654c8c7643a0a73d79af28c4174f1b91)
(pk 8 31 0x17627af057336b5853e97290b81def29d03739ea5bab7fa48ca6e35f4499f1266df04199f631e16274f60ccb2e821c3a07170f90359d4609b701f4dcecc2c518c33378c331485aefd82352ac6b0527e0431b5364c56e27e9f4fe312494b8b5502dee1185df426ec7bdcf33af019a4c6440a5ebcb331063316a0ab7066f563e57f5d11f55815bc40fbfec57cf12165d5611b20dbdc03745ef7dabeec11a7f8a3231a49fe966e73c6f75d465f5cb6f7abfcbc5607dad3e1a7a9e605320bf39bc0de70cc37fb08c0cd33fa73f13de0ccbe09d8274086d858de485be93ab2284673d7ba26e2b525ec378cb5437d3356d92c0ee26b72de62f09e9)))
(br 85
(br 158
(pk 6 21 0x52755afb65197da63cf66e15fbf4cbdc1bfd9d465be4659398f12517981c3ad2185cfb0c23355e8dd592ff612659440aad1d48405c7dd16a94e2f)
(br 166
(pk 8 34 0x1443db6d76cbfdcb3645b37e92922cd569357ccf437070d3aa7b206dd6f1a7ec24266aab48330d61958eb086cb6d5eb63d085bcc21dbd7a0fbfcd4b8c6f557ecf79b9775640d17f949e84874d3b39ef3d85253f7913d5ef61b0b0d76bfcd71f0441b9ea9bfc271e1e070d21245e93530b271ebfd8d581eabc78481df6e8b96976bbc87669fb8426a6db496cdf571c4f4d5ef4b92edea7374ed3784888a5a47a139ec21ff6a9aab7dcb302b1)
(br 124
(pk 7 21 0x197dca496515ba58667afb290e8bdd1f561c6d51ad37981b3d5dab5e7ca1dbfcd5a61b7d9381e253634a52e5179bedeadb7380a1936f943a258fbee067036b06833220c6427a12e5e59ca738dab8c557490bcf7ab4d83cad3a526b1c366328b96db0e379f69f61d2f72b593cbb5b659cb30286c3bad2f5a98ca222e5a66f36f)
(pk 9 34 0x7bc659ebef373d58c0e03a9d33798aca5a5fe7dc6e443d121b86fdae97f9ec06796a3adcd77a3897833628886c21c38db29729038c40ceecb381c360fbee8189d3335113194ab72c27ae3029670870da5f064c272d8c99f45c4a4b35d9f6cf19e45bdc5e0aa8aaab32d3d266b0cd6e2232d48bc6586e28d6c41b2e17f1f5158389e527b29df70569fdbef690f60cccb2cd36632d8bc7572ef4f7b1e3b370ac332951dce0740ca62f29df71a7debdf36f1caa39e5bca77d96c0e537398df735159492dcfef09364ac427a319bcaf543b62ffdb0299dabed9d8f60c9699ecbcd7ad351bed031edcefb9abfdac364b838463112dd0cb374d5606f50ccc6217986df708da79637394fb40c422748595562226320635d1f08763cb08b1c65f9846ad485845946fb8d2e199839981998c84621aedd9cc1ae35b8b29980c3b49124f6d259c01e99a9763dde9d21f7f8e9bb0d63cdc69072ec4ab1030cdea6593c7f5eb96ff29c232f3cf6c108438f7698a148b73866e2220669b0336a216dfbc0e1d9ecf7b1adc24620cffc5e29691a4d54e7a74451f7bb13def0c235a3b95fe7be6cf5b607f99cb217d9bcbb693558a923757))))
(br 95
(pk 8 26 0x3d5ea3ab4af228153a7c2e1db953e01ab4accf7392dcf1ea5d88cb73b950251616d707c7529e6633df479176913ec4f6fb7dc823198ab4912ca7abcfb55d24b76b96ad2b1a589240ee727ce5833327cc4ec69fd44475d22fb9c0e4bb714f023d9eb572987436ab989581da8a755e324ffdc22e514f3e76d5d079ea4e59887a397a73518a9f555df65efdc886bcba383436e7f29f79f12ee5fab48c6a37accca37af69f77ac0ece2bd4e6c8db3444d297249d357038c4f71aeb43d3a313d84609cb99f10c67b83e43ec4444e3e7ee9903f051914c1d58d60fe9046f333d4e0e374d5c9f63db6e5b9e1b55c9efb95751f48693e627673dd27527c82a7e5d50a79f2f6ad279587b7b5e4181ff)
(br 80
(br 111
(pk 8 30 0x18f27cf5f5a94aec3db0b657ae793e352b2c8a702b0f4b34e8ee8adbd0492ab95f2e05f41cd9f6dfdec327def55d86ad73bb4c1dbb1856d5a642d6add868c9dbcec4c7aafcb177ef69266d61dbcfdd39ed4efabec7b198e96dbda7cf26b72d7a6903e6b6e6366a07d4352b4bb64c653dae5b9435a3cdb0d0282f5a33dec2c35c4a41ef8ccf729e56ec3a65d1279667bdd1e972deaa33598a07fc74b15ba8c4e9b5798dcf2f)
(pk 8 34 0x274cfbca76688af5a9e966c2c8b349e4f56a3a7a971b8a7ded858d44e0a42de93ff5a73d5160f7d488d796811a4f629bafa4dee0fa074ce91a5c54e5e13bd785041a34f2d05473a67c7bab85b3fa99a7461ab4e4f1d538d6dee117c1f4b94cad05462249d70a774bdea547191ef5682fa6b40b4d47330a6d58cf542a070c7bc7b3d7a89c3da3413193d19ff1da3731aed6e7abd40a66ab9ad05cbe734e5eb9637464ac9e45336165b1544e9972a04d6e7378f665aed366941070d4f4cf02b0dca2abe9a5ba7387ad5ae82271ab9d8d7af329f78a72f0f7966b9acd9cf02265d2bb3d799bdcb2b1ed04d22717b35868131fa9ce0dccb59ef34875febb6c9e8a6d332a9c923714cd5033e387d6091af))
(pk 8 28 0xe50df7857ef82e22b523ac1f63d5a9773cc40a538bcd5cb1963b4e3325d916294d79cbbd6ba9cfac5044fe789e1f144ec62acf440cf6ae1af2fd86222d51a6e29e32353743717f3ceedc3d07318c5bac7b965dab207571794cc6069daaee7957e502bcc5e4c8748ab4e37a8514f872b549ca2375aae45a8cf7defb0c4af96321d1f996a96c96071a6eb7e906877761d3d5680b874d9830feadcf6349b5c4e22337e8de5b289d6b9f4b6971bef266fbe518f63e582fb19247572af47a220e7d8cbcc6f821bfeeae1d876d5f682634b1786663c3b0d63c966e35b094b6cdd822f0ba5ca781)))))
(br 105
(br 175
(br 143
(pk 8 29 0x1da748ddd66b56ab6c147dd2d55b667c81f29ef4e35c9d36e4cadcde2acd71f515beed53cb6472b9729fe546436837ae288ae5a6f351d8f25ab72c8b0831d63ab9454fa9f29a06e5af8890c93e2335db98485b8c4468662d88e3adaa719f0596e0cd364540c45cad5628a9e70c38c0c9cc3f5699868f033e92067fc1844b6e5066e2d36a90f9c93714d914722be5ae5b642f6b9f0e4f8939f157d328b723f6975588be231dc8d419f3926445b53857da720ddb3a1a88e651c95502c548aadcb6a90c965b2cde6e88bc2e99ff088e819a8e1713d44add172c9855b3fe7d7c8166297b59d1066067266b1b88e5b033560336f2a27c0eec1d4f1c87dc3e531c9e58379b0eb75da7ab6c8065b74a06351d6c9e5e639112ae77f89)
(pk 9 29 0x2e417dcf3d36b729dea23bfc5bdb091786f3dfe5a20fa5df72e4e9b633ee488173dd0c6782ba23fc4a49ff6ed61cf5675b65b0d72d1e0837a5da7de7c39eac57d22baf8bcbacf4d85d2e4907ce9ff2183ae78d21b5902b950aaf817573e9b930cc08c15ca8df72aa3819f48e5da6b4ff10bdfe7fdcba26f5dbb5c6066ae5932db30e34744df38edc947fba7ca64cc0c055d8664cb19c4f7a0a7cc6535dabfb1f65d2cc0a4935a870cd775f158b9cf191a62efdbe8159e8cbee175d9774704eaf95ea5dcfa07cf2641994df74fa8caadcfad4637dd4681b9c9c6976c94b0e018529222b0e992a6a5351d3e73fdf9e20656ecfbbd43eb71217a7c1d82e7b9419a64138595562ab1b8fffe76197721a9f616db4b9bfcc52116b01f2ea5d58ad9e0d03fd25e4b15f2c99e219867866e3f415aec2915ba22e2fbcf9832922a8df41f7ddc48fa1ce201a3247bebef9eacfbb19e6b749fc71768668641120fec6a37dc86e2767694cf2def0369))
(br 157
(pk 7 21 0x39e9e25565326f6c96737baf3b04c6473c4be47772059f272e325b4c92d2eb776c28768c9fcafbb26f6d58299d0cd6e2281805b637dc8da2b52970872e715a4570526410648b3e5ca224b4b833029daf5696d8eb2cca5196b1726b56d92f06cdecb)
(br 170
(pk 7 34 0x62b5066cf61d468c9660523c1f60dea99888ac47ccf5786bf4ecfe348e9e5119888baa7aec65b141cab269d538e983973ccc7438c4583271c7ea18cfe8ac2717de9389794e25d9ea23b65df25c95073f4f223bb5ceb0b9532e95788aec489914e99a7b0e9f72f113ff41609223d614878a0755b15031174fd0cd76b089eba2a7cba2659e8cb63d3e524cc5cba695857702ff)
(br 109
(pk 7 29 0x6da7cac72ed7133cdb09cad3e5543309cec9f76ae4756a40d670fe5e7a1ff68f83fab2ea7c2328e0ce97c9666e076a81aa2d5824167ba22b178b85ebd9aa1e97ba25a3e6d93a1d31a645ed9e782a75d29e79a93ce5c2b3a5edb60d1359b6974b12c9dc4d472e97689)
(br 161
(pk 7 21 0x57819b7ae4207a4163beb68fb4d599e37aaa3b0ccf5e24f0dd036dfbc565de78976796cd6818f76989ca85c3baf0332a4bb3c76f56daddf7578d42ae4d63dd612b60d030460cba177d0cc1972b1eb91ac8b6cf4e8563d6fd9)
(br 205
(pk 7 24 0x4cc1ad43393fb5db3dea1b242d5509df216608aa86559666e9715a58da3e7719799d12e35a42edb25dac13a0ab81205e6a45234b2ae5da6a17121b8de1b41296db9558cfb97dcd64b4cf1)
(br 173
(pk 9 29 0x204ca5699adcec24fb8b8ac0a4585f64a74b94b6ce826ed6e225b0d98db62d9388b1a6d8ea24fbd786ea5033ac2c522e0ba9d2f058f8d6e78337bc0ccec3a7563ca7350109d5e171ac4aac94ec7b0cd64c1d435ea3ac464d6e5eeab2db29dba3763eafa7c093a6b727a6d9b7727d9d73c2e4cc0b560667a4cf1e0259eaf3a9353a5cb92d8ea554f935319735e3d5ba4cdcb9c7f9c37288f42b330dee31b59a5b15d41d9b8d144b937af1766e750f5376582cf3db4f94a5c814cc997b93ea7559ed2e5da223d20a921b487a409b84889a90255547517dca52e579aa9caf991ce235e0f848199da64a8a75ee9f5593495f12bcca7961a7dbc99a04554e293dd3d09117eadb73de62d11b9d4f3066575f03e3d42165ca9c3ad26a9f4b9bce4370e9eadd329f73daa4f5d8cb0561c629390d8f9943d0ccbd9153e4f930dd9e38a9cd6bc24b44de6be9)
(pk 9 29 0x8ca4d9af371c8f72d80453e606c0cb92ed61c9e92ed20d319babcf9064368111caa8760b729ac2d8336f7370dd8de61ab904e7a73da066d25cc13a0f4199a58f3a976cc98b46ec374b2963eac2e1d3261c98ca21183205b1e224b3646ab3480cda65c75926021517799d0464cea4bf29486dbc08c09bcafcf6c998de998dc1b4dcc7ec95572b7b843868161e88de6288ba05595fd13a7ab49ca170d29cd4b6c7cd20176ba5726f520b1ce4f3db0ecdf2f3e24ce8755e0134c09032e5b1e87a364bed85c3ccfa663734b3436e78e5d2659bd492ed65cabd519474b60f90d6e22205cab70ac8ba84622cb5c83e564f3490c72514b29c059f2667a29c5c97f55d9abb4486e206743d5986877ee070b98ca7c3b94539ef3d219748a639b7ab0c3d6a51f158f488566efb20c643daf85d863b0cc976905d76014f86bb472e90dae4dea4d64b4cf1))))))))
(br 170
(br 161
(pk 6 13 0xe7b129c4473cf453f484f6f69e3ea76fbb85cf24dd869713bae711fcdaba1db2c65d7a047b)
(br 95
(br 143
(pk 8 22 0x13f03fb3317574842535ed78a7e7219035d0ac72a3ea079526f9e5ed846a10fa9134e9f2b5ea97285257f9ff45654863ae2e929d61b9357ac53cc20521958add8440b295c8eb2c617ce1b39e81a644761fa814a779847893e0b15ccc99e3c01658cb5df6d5c52f32b1d6616e787bb4abcffdc9f1d6cd2902ccb51cf911cb60f5cb9dcf6240d46fbb343601747c4757bb442391dff)
(pk 9 28 0x9b03e156a39fa159f446648325937ca6a82ca3a7e5c27ae4a57bf473327661a9dfe7f94e4366b9fd202d2e7b627aae4a39898c637229970ea59d8164db49ca7aa923df65552ee1464defee0725da67c087d42ed70648b9fc3003b9e70d3722306d3e47039bd348dcc932b90f077ebd24f9a4a401bd5cf44677229658e5c41abbe359f40c033b73cbd8d48ec338af1eea2330eca99673a41b122c97e96bfd0938f585c5b66adc8b949521db183bfa42273eb50ea8876ed9707876979f03ffe13f4ccd586a34c0dcefb74fd27aecfbf7464a77fc0840d8927d49e3d83cf5977094d7a07357ddf6e7ba5ceff221e3669b6058a7224832d11d58f05f88465b0d2060add8ecf9f514ffea449791249ea251dcbe6971b3ef027dc36c78ea555b65b28a5dba020d88878769908a043fa5720ae68b89174e45ae40cf47c30869a444d4348bf2881dceb8463235fb8032f3e2eda98d8703a6653bfd025b5cf6972e569c3be79b561b1d61deea5c0ad9cf5f326eb42b19394894c05e93d4761e7afd9ba023c88d1c69fd58c4907fdcd572cf9ca31f4ff84e071dfe72294cc60be7d5c3d49372a3ab028d58c57caf30f61e814f888ea437f94e7d97af))
(br 107
(pk 5 13 0x153dfa7c94c93bae3aa65af4de3a3455ba2ad249f37263f950297)
(br 173
(pk 5 21 0x7aaccf278de7acc24332c27525df48a8aad5834b91e539d33340cfb9140a32d7)
(br 90
(pk 8 41 0xcf6b1d7bf699560fa439f245623d18d6a067602e3c56a663019ab23c0e36dc87b872194e1dccc55e68cb5cfb30b276997b5e84659ca25d80c560e32e8ccaab843b7c90aefa5dd263fb15dd633cab4e530cd871546f990ac0c6d09b81dc89dcb330cf2ce4370a66e951b4e531b5aa19828d756d407dc8c6de679733315532e56bbccc46d3d1baad71996555c24f5d98b0eb410c1fe7848ccbdf13b954663105e932c556bb0c56320de236e8165d351533c7afbe953853cc8dd5c57f70cb464e7e1dae27aba06506b8dc5369739ff723c436a3a4403ef58f33d8a4f4cfa4762b6afb1cc08e79a90a199d91e4332dca67b5c44551949)
(pk 9 27 0x56e7d5c8ad507c395bcec0a43bb1b4727df062b1db0665a7c3c6ac62240d835256a9c3bd323c1b4ad76c58369b84f6307031dff86a2aacb3b4caa94e5133dae631132c8647bfc7b492cc2e447ab8f62156630bed47247ba4a702839d253998ac330de3d95fda06dd408896d3e0cca5aa4397157033570332d5a119246f55c6fe29f4b948c1f49d1f2b3f514b0d9ae93181c5f4099e792988dd9aeabfdcf50da396f6b86c74023b4b847f60ed3cf6d27d855c465d5d02d56903337b0685bb207eee133c86379a48aa31110ab4acf243066e7a15d133c8f071d3abfe34bfc02394cdc247939575b3d5f755c75cf13bfd481ef53df98ac0f20644cde55c8dec5ae3ceae74b11ee7c79e780a029db3fd41beec0a3f8853f5769206b95300f325c9db94d2a32aea66791e2a3929998d3b133ca69998cf23b0cc0669f2c9769fdd0c22fb34631b7081998c029b4ccf3cf14eb8d4f64fa3c0f5c9e5ae47b868c0ea3c29cf27f0d1673d3e066c7fc819d3d))))))
(br 158
(pk 6 24 0x1f4a703857552555616dbcd5a2c90c53b2c7563c72692e90326d5b894bfcd607998a4a7114679cf5ed2661e6afbba47b)
(br 175
(br 90
(pk 9 29 0x55c6ad5df6e4476d91e1282819adf60d492b1d8f0e94cdb069940c2bbb17b6d1932dbd9b721bfdfca35e29cb8635bea18d38a62ea6f6ac8cee503bd12486bd6d98dca9c674be45cddbed74678f7eefd60c864fb71ad5c6342c13a4375612fb19eba971aa49f7368190cb9abf3ce517d8355d0a9b31a06551ef2499f72ed51b0cba8cb6cd6430955f0e0a6d56e241319014bca9d82a351d0d57ba637bd032936d6c5b4b79876d62f49fdca71ba7d354edc8b7ca1d2eb1ffe83da857737a7d6ff7b9e73cdc472e76ce30357d571ca47ed091ab598cf4fa74ab02aaaf9e9b21bdecf713e4dd2e4907c27beab6a3a4170ebb215cf631d30b1910d2f044b20dc9f7da5307dd2bd7bc44e96a434b816ae478fa2f2591e3a3a90cabf4b95da6302f3cef94def464a837e993093bb3353dab06c3a8c8b31874aaf4f433)
(br 146
(pk 7 17 0x2e5768cc0c862a029d94c56617ea43467fcffa3bef0405ad20616fd5cf0d3b21bee35a394ff47ff69cff53d1ea029dbcca7b7a4bb1036e9dba6e7884241f54641e491cba5c489cf7d63e5b56837b41ef360e5cdd49a064317ce922a394d2efbb4845ea7b)
(pk 9 32 0x5b40c52ab93db27c95511dba5b1e81697027d902c8e5557240d4842b69755e7c82926ab3c76c0c6ab02816c3f036ec111d6e431c88f9f76fd0f4a8af6ced7d616bd5696d7221668e5463a9773da8af9ef4fa94c961caaf3e9a2cd2f773dba09d4f293c1199f927f541a255532655615210ae7d6c1e492ae3db94bab482961eed877b5d3fe173f475769f0ba3db0df7cb3029678193c9fd453f481199521a324b691feacb6059f7673ee6884f91591568e411668344f957577992dcf2934a0fdc0d7a88bcf3d6ec2b032e58ca1f8834b905a339e1db929715ba8fd274e0fe897f5825d3a7fc5c9f934f78dbdcd13c8a8becd2e79e3cf58e76c0c82e7cc801dcaf727d722ab78c612f49c6c3a419eb6e27c77f9f47fb820c75c5aa40ee48a5cadee9da01b35aa526aece65068925331198651094de31a11cf54f80f6cb9a30bacfe925ab34e992060fcdbeb61aeb2f51479b7669cf2f92db6a315b5e53b)))
(pk 8 34 0x5b6afa9c666e7350788e555cf32d8f0d1cf11c36925b2aa65b1e1b470ebd9f55e89c8b28804e7f396e664370becf553a32b7b909fb4d43b693671e14f7347fa5276cbb6c81abdfe490781cd48973ca2611466615145b372acc780c59144e490645814758894805f6a4937c47529cd25bf2b598f34f49055e0f352aac7cf89b826c94f7239354b06c63feaf4d6389c72e2851a83cf2c7bcebd61b92e6097481f3db603ca7631ee5b9f389128ff73ea7d4ba5ca1467cd6e7bccaffcfa536e658cb1f766e52cf45cab1d57a53b1edb292e5ce051d6f3290794ee5e2658a7fae9ad18f9f25d24d27b))))))
(br 143
(br 155
(br 146
(br 172
(pk 7 16 0x81beb250a19a8e2a585f7fca70e9681d3ac0d7a0590cba2aa2c5389d6121989a4dec974af763875f6bc628a111b1ba091b1dbcd365ec753127b14bae911d8fce3a74ed7255e8041b99f5)
(pk 9 31 0x1ced8e3ac356e6ddea654700a66560cc55040b1b4de6eb3420c5e4f63c8a3ab9c55378a8161fe1235ce4f66909ba0b07910abf2d9d474cc850cc3ae6c85d8ff408340f6c3f3adf77a8337fb1e455e31d764e78e5883ac346d73da702f7504d2f57faf1914db0cb255e9930ff71d5476536c539fb9e99bfc8a011d419f2819d7dfe19944b5ab9e06624cb3487e2d539a745114aae70378fb7084160fd4effdb144c78bb9c6d6aa6890c751d62c9a5b2b440229e6c51febee569b6d94e7f8b9c8a77ff28d9e5650a8ff63822dbff2f145aa56e902c54026aba73e08543c1454d27f55e2c86c5181bfd5f2b72ccc32fd62316f3a1fe6afbaddb6758f83ccae702a8e56e8874b2d8ea26db17ab342daa71ca514423bae537a6cd93ab9cd9d966914e86e89ba16cd953657b83c510ccdd01048ff639581f0465b741d4748f17fe95ec772ccc3a94eba4a28816af8f6ff2b745cac52cb70254e44198da0916ff823f4cbf3084e473ed8aab0833dd147a26e808733228849963a8538939252f779a652c4baf9fe7b144597448f6dab2e9ba0ce6625a8e3adaa368b2e8b6ccb57c74720ccba99b79fe5e25a64390cca7008d03337bd475b173))
(br 166
(br 197
(pk 9 22 0x3645aad656deb2c929db1de60da8faa2be52178de33cc04a272b78f32bd515f28f6211f994011d6216aed903d928cd86eeb242ab0dde30af116bde34db4da50edaa2be508356994e5f30d068081a43ef3952a2978c7b12cdb1036b8ef18abde5140df5d45b420c5900b94ca62472144702daa4a3cf29165328868660e32b588abaaa72ae323b1e36ba2799f885b1daaac6f3ac0237944590088c21d93298f3eeac6d7c7bdbcd494118778fff046d2ff9215b2c427e78a228956c9884fcf4d851ff7d69b6cbdf6ed7144ecd22eb7ab08e2ea2bff6c8e30b42d81bde1d6346d108471c62bff9e551c193f2db068a438eb2298caea1641969394ec966615210b5b88434ff56d9364b7ee73e080d6f1181699a9caf9440483aa6a8ef639d3843a4edd116d21d97ac5153804758764c45ef622d8ff36aa14d51b35ca71a15a5e8855d16f3a22c9bdd63ed86d63daa6ffa758eafb115be92bfc23d7cde621a3bf773)
(br 165
(pk 7 17 0xe3c775e640e09689c7a2c7c37561b0c311876b5abd50436cab08ac77642b21fa252b32837c56e2d117dee91da0610d6b97aa09ffc4f53a6c5a554e7fbcac138f832f45ba9b217d6ce56d76cefdfcd718718f6272aab09f7dd20704abecab4ace256fbff8b48842c79cbe6ab866046a76ab941963e72cec3bff06622f78233aaf958d)
(pk 9 25 0x4608c8437edf446ed8ec7dc4e8f806be6a894b2ace58b5d1f7fcb1e538d9985d107db383302dc22763e2d1ec6e1b2b3682d1edf7065ba1b57b1f51745b6211c615fbf646f29c1bdb5695b248f82396a234dd14e235848f6492b10dea262ca59875ca6b9576bccc3aa702c9411ae32a6aaae3dd036dff908d23a199b67312092d1b6398d9feac309083316b1fe8816d7d1664fdca7348f6b8c308da1a7bce8084adb01c785d3ac0214e0b631b9f7bd046bdc04fdca2abba446794ce8e7bf4e7beddb3805b51c6c7deae50d0db28d55395a66f5d8e2b62033af9aa8a22bc634eb838d28593a061066eb1c348bf51544b863a99b25aee10398c5f853d55fb1f8f98318d798db1e2ead94ddc66aab2164936d96911cc44f6f0af48fbf334294421ffd73fdc419ba4cb98434b55c6ffe126cc963f7019450103314ffdc56600b546d4dbee565a357fa660115429aa5aab2e21171ecafb89144d712791e725d22d1a8b48e08ee7d7d0a20cb31a8aa78dec798b6dd2238079600755146a67a06f3368a2d5311b5cd4e2b15e3d29ac81b99fabcdc22237a9cc5f77bf63fd)))
(br 170
(br 118
(pk 8 29 0x4f7157dca1a1fcc7ccc5eaf9455556875551394d32c7b955f5d2c8aab1f613ef38c1195d438ce9559cd5e8c7fd28ec988309bf246f1df3ce24acd56b65cf64f09719b499bde63dbdb21de221266d2ab262ac3b69884860eabe4e9eb6f6ad69b347f633851b5b2722f5cf122eae222c5316c98dd2f79cfc398cc2606f53c950deba11e2598a8bcdd053e59236f4481b246d165cf56808e9b0b259a379967caf5d2119d92bd5b257573243a56e8b25a9f9c421517bc212f3e40b0e7e8b43a02c6609993139fd1ff)
(br 94
(pk 8 18 0x6f29c1e6aabbfcfad2ab8b70cbad9c6fbd7445d0717714863792958dfd16a1ec3f546f0eb6a3a510feae1ddecc45788426afbd5fcec957b512dec971748cff79c4774c7b1036fd75e8d68e1d17ff9b6f28ba715ebfda6d5caaf2ae5484ab8254e35fb9441ee9087de2a2d7f86437a79c7e8d51421569b40b38ff932e3bdb95cf15f5118a3bfc84d7dd559251eda636aae379d62d3129c6f2f73)
(pk 9 26 0xa2145be6c367de3ba2c3ba3623b1e0bdbf6402cd258a2ad7a2ea62bebe496640ab79a4f9311d7e4e46f0c6de39991d67cf4472b7b349432c903aaf06a8816c9dd179cc2316b7928e439563dbe9b42a9aa396f2be78152c271562ae199cc8ac75d25b6d5a7d36816e8eeaf4747d587754413cf396ae40ce5924214ec955f95eaf7be8e4adcf3f0216fe2e9151c8da1e7d1aa2b89f468eb064949662ad747fc08cde360c8a26f11e55b2abbfc846f0113d465984b0c5ff8c4fe11557c9c4aea009b58a2b2e36f1cb64a708d9ae7848f2546fd56f6c66c3299163529d5e17fde1da989f863782db2d531fb8025a6b9aa622d61c2f10d48472c93c98ca761d1cd8c63afa35d8c4729ef4c45e598632199946a6391a9bda5d22bff2eb25cfd38bd7d51fbd9a1c97cffd3b9ec957b995f0766ccc24237fbfee5997533267759a57f3cfbe49cdc5d25519277cb47)))
(br 178
(pk 9 24 0x40c4125999c5a9d13b9b0342ce9e067924186ef482539bc34547b3135f5748c475e78af411ed92011a9dcd9d075a94e4f1ecf2f52d01b39545a86a76dec3316c9d153a660efeeabb89e4a83acb2026aa5cdb9f47048b5cdfe3986a75046e96885cffcde3ffefcf0d3ff8a892f8c65380c2d0f85a9e0e95a1c09fbbde3bbd1cdffd118d46ba30b0d8eb531974f2f7b666c73ce7b9864558cdd638699c6dec5a9b49fa877941ee53b9fba39beb56b9d13b0ecfc2ff4aae63e7b71fe17aaac32b50e0963373378a8c7cf3c8e7ea49cd877cf6e99a07870ab9bd5e13acb0e1bd389e5363e5d37b5168d6dc37ea9acd8c7fa21e2a57bde16e9f38e734f037ffbc5e5eec96b84ed2e56f6c38b45789ca96712df55ae2b47206e739f570caf3a2d5fff726cc9e7791a8b4165a7c8cc2ddd1216442ac2d4833246875b79479314fce3c978d4f625d5cfb8ea4830e3559798f69a25ee1a3ad8b991e70db744e47b1f16955092b299a456763157bc5742a5746e95b85d4cc86557881dd2bd153cadca7ef354fc63ab9effb8d5af16912aec3208dfa98ec7)
(br 86
(pk 7 19 0x4b174e71fa89cea713ceb09674bc25b7c12b55c3a57b25e8dff589fe6f7a833415eb342e3adccff2f70ec038f6caae6273451a3fd43a164dd256737bd8f9947e5a0677a1145077758f86cf7b7f38d033f5370ff95cf25)
(br 186
(br 118
(pk 9 24 0x28fb4e324a7031384827fc7e56d09d8f8468b117ea7facc762d6f6287fa15391b5b2537172cc8fa3f1cb94a656d2f9030d35f51d7bb940b63d593273822be3ac780606458eaa16ded4729c985bce8502de71fe2816f7a43a06af9cf34ab945045eede3731e37289550b879cf8f820f88ebe93d71b958fa8f8a8b5ce36f69366a0b9ceb0dca6fa822f3171378eb669a6458fbde2d49de37aa8e57ce2761c9d05cdfcec7cbc675bd6146611bd7ce2758afd68728ee640dce51cbe3ad9a0230ab85934cb958733dc43bef0f58bec322c2bc525a85a4385ecf55f9ce2289db0c2e07d386ee290e7c81cba0c9f8560b2485121684ff8961b58f88339c56386131853ad2b2059a763f21d8a51e485b86499d3de99a3af1d0e18a74b4892634e96993a88b0cac763ea16c794e0609d0a82423b22dce0c8b532e625b1ff5dd)
(pk 8 36 0x992bc760f11b558f7faae17ec98fa898fc872989e6e0dfdce11d606228eb50fea6ab1ef90dc1e2a6d0841e72411c8eb2aa7ee531eae64c774c7ef49605abe5eb64ac10996826b97881978ebc5b2369598b947333baaf92dbc1b7292c32084ad5f258ea2f73ef78ef4c5cb3347648c79155e05ac22d74fd35dbc7e514117b65e6e53fda7c4e3570ebf79c588376a1e3e93dc2125605b0c0ec511af41972915fe544f62b0d3245f5032afa58568e44084dd16a09c79febcc1ed93ac32c9e5efba96cd28e7225864e3cb32bd57c0b0c2c901021d3350df89c544c4de7bd032a28879100916998ece9baff2f77a8bc144e9473921649bb347598bcc02821773))
(pk 7 21 0xb44a82bccba6abf93de0e34e9b74058216f085b8ac9e23901f7a9bd95e2c3155011cb1e36b84a3f463532ae7e799fe5ba355e763deadead6994c7e368e54e4515fc4658e40401d56b8fd7a29c49c51e1ff4933630ef1e743a73a9fee3a789455700dc2632595875fa91)))))))
(br 160
(br 182
(br 94
(pk 8 23 0x393fe8e65bd88a4fe928dbd8aa09bdfa8908afbfee79a84eb9d2a369132fbfe2a271168c9ed55bd9a547c41ffc665557518f6d391ef79665d179894e6b9498966ab94ed237175f4b313a7dd22b13fef218ff8bc962a823713849a42f5d3a6b82af332e128fb1991e7a989ec5f2ae6e3add9b265fe1989e1056f5cc5e57a3cff8a7e11b8331e49c69e909bf01c6eabba4ba6bbce488a9909166bc310196adb9d3ead34f9a7047bff796e8f7265d224345e5a1aab259f7e06757584a26a563a4695b55c2829b60cd7de2de7)
(br 124
(pk 8 25 0x132792ae1ef8dc0335ff7c6072677b18a7d055727193e1499bb08f45b73a455663a44e51f1545bff78ba4fb728b7b0281d764e36b2c3be333c57326abd72fde7669e6cffaf6489faeaf88a1e7fc6d5c7320c8611d431451a7f809feb323da715df8ff67c1267365e9368a6a74cceb8545ed75d3fc1a76f34cd7e1705cc4147357f518314c2fbc53b3dcb2ae56e59db6c8513fd2fcbc67c103314ecfc39acab86ae32a5fcccab81f2455c332eb6d858bd924515d70cff7a3f9c4b266fffa82623abf17c9be729ce72afac99bac99e4805e9af36773996e97fb6ca53eb7310647439abbc89)
(br 214
(pk 8 24 0x311b27397c0f8d832d72eab0be26fc340ceae6ca9cd97d513ebde5d0d4cb9ca73918f447d0ce09f57ff4d2e14c9145b6a512cc75c2a66d5310297e35926e7bd923b0b8e438d325e2a22b4edd4121b5e153d8baa309325f42ff79acf7d5ca36260c31cdcfe2bd71877bd15167bfef9322774a145f02b5c6ea335d76e14f46cf0382608f7a70ee2833ff1fe6f6a32e81c8ae7bf28a093c557613a08698bb49e24bec50653e3a42fbc7b2d)
(pk 9 32 0x1dafc2cab1febf2bd497cda34cbf92379c8211ef962d8d2f1871eddac5abef2159215d5dbc5fb6056557168ead57f99e593e4dc2aebaa421370c84e2f4b3de211ec5a79188661ad5299f1fe6e512e362d7093a138dc55fe739462433fa5fbfc35fe848c25617295ba7d32db2fc13a5fe397d2fd46ac9b2d39c469f415798e1aaf5ea99d386daf9a767b5cc53d8c51e822a12c9578b419b750adce2b379bad7c57b22b297f91ea5438d44e70eb218515917fce731cd3db84f7c6762a2d7a938c4567add329b738ebeffa1a1d3d5fff5ab060774aeccb744d2ac5672ab2998aabcff37561cb475412e31d5fb64de6ac78d6a9f27ff9b246b1d49fe966e73b674d16a92f6c7b0211a0108c7579b54deae351ecf53d7e9f5e49c6830a7f920e1c3de3ca421af947c4dbce335e331ebc634f5b70b3d63bfe5933e2ac9767b9c8da0df9dfef7fd2be3ddbcafcf837fbe60dc27abb25fe45d3b233c7cab8b2541bf39d3e87db8d347d42ea167956c916abcd9121a3add47bed1b))))
(br 162
(br 118
(pk 7 18 0x13e9def127916890619159b4795d818f5cdc52bf362fd6f9cbf0bbccb27d1b589cb0ebf4c472de40cbfcd0b8323f1a2b358e463f774cd0d31c9027d3d18e5f578c4702dce34eaf74e85f0beaedc2dc0d5f9f)
(pk 9 35 0x3df6dd155c6ee932c5593f55efd8723dd22f8abe944165aec51522d0a5d7446ffd4766ee8249ecd51c0b22975f1865583dfeb13ee96dc45b75a781836bddcb366be02e546abb377f839f7a06affd1b29c750e5887262516f7c192f71faae17cd1ffef23dd36e1ca53e664cd06e065bedbeee76f396759b6b726c6fcc0bf6ff7266065514e6cf475b1a7d4139205446b6690ff6571af188e36756053ca6ebe7f8912b78a20b1efab3f4a71ea51afb126cd3fbc81edd1c03253ad96514dbdd3ee7bc9c24ff164b40b1ecbddd1379f7538dcf97e0dfded91fe36585ff3ed73f2ff9c0b566f28837e62a85e3b757c0b154cb1cab66a67d4b7539ea1ceeb1177bbcb07eafab378ddcea3c0d92346a27d6fb2539bc6d4cc542bb722b4ec5bd9a785f79366e157f9df18c29ba6ef8ca7fb87fb39f4720b3ee550d7dfce74d3be8c71dbde2ac7cfa5f077c6edb152d69c761fdc6799b7fb0f472dc323da65ea7bd32d3b6deaff271b9d8fc0cc3b6d5f63ff72ddb634d3a8e373be1845f18e81b7bef56ceb64caf7a3))
(br 207
(br 166
(pk 8 20 0x35c89afd36a787eac7bba2127f829ef999bcd27bd49388a5654065e64f5739e9422fd14e2413b60cc74a4ba0efdec7959a769579f847fbc55286a6b91ff7986cd36fc2117573d8a711e23d5fbcf5998330aafe06c91ed5e6489824986ba7416c88bd27fa3c079b14c98d4f603b2ea2e9d6d477d0cfbd860cd6e130a3df04742452a763c682a9e29c25575d64413033a253bded4f7c99ef29c539f9aba2e58df5713d28255de8a75b9bcac5f6c9a614a5fff7)
(br 146
(pk 7 23 0x6ab67eeaf84a9db3ba2ff14664a3f99f4331ec53b2c34067fe726f16c96dd0386b6e661fb6c13f549586614f2cfebcce10e664a75e89296d8f61a5445820e95259a8cb125653a53a2af334a92d045e1a6a5699f389e5ba505f7e453f69)
(br 170
(pk 7 17 0x16111d79b15126ab080cc495e3dfefb99bce457bfe8f34f6cbfdce5ef57b09bde611ae3165d16d8da6932c7b0d3ac7d124563cbdce7561a9a22f7ab9f5a5923952648196f5d0c7867f42413fe7dc2c7cb6c14f789ea2d38aac2d615b744cb0e5a5925d2586ee85d278d1edbafae788b7efb9bbce9b2f)
(pk 9 35 0x1f4190dbf410c23aec8a9f544fa3f7e453f447b354cd574f6ceff02c5137066af9f73cb645f1ca8ee78e786547b7499f903230b9c4f4589f0a960b94eabb345f320671e0bf4740d263dbd5f7119b36cfbabcfcdb2bcfd3cd5b38160cc1b4706c114666ab9611c9b8f61fac2998337446e6aace9579a94ecd2dccbfd8fdd3e8ddaa7bc32abb1e2cabef351c04f313cbcde017d55c7b7f816afb1ebdce7a935438cd9054dce4a766846171a0333aa211c90ddbd574dabe1799611b356102cde01f3354348b738e46ea49b1d1573c0b34ab02fe7a5cc8f6ba12fde2a396aa1421c232ccdeab959a42e5386cfbcfdfeab869227ca8eff539ef7fa88ad8fba25566c6d367391537ed9ce5699b5dfe598e7e87eff02d7b8b732f357c6c7df64af17798f6cd57c6d008ab1e6f36dbad966b1e5e822e866fa993ac2abd1d666d5c8f2b1edb394bfd296e29c72797a854eb6f69b57de6a386c8a145922c03a9ccf74bd47b37e9cad32658cb4a0cd8f12112b45))))
(br 197
(br 90
(pk 6 21 0x2aec47d31bf352a058d5ac5e08ec9f896471b28b34721a3aa662abdeaf81d03e783608d521c330a7afc90be6409b701dd29251d)
(br 78
(pk 5 15 0xdaac347ef7ab1fbfc5d4f92db1e368057afa7237978eb15a531)
(br 166
(pk 8 26 0x82adf4a259a4d571f8a5afbdae1123da482a731e279d27208e94e346f5783302e487e1a9fab5d14e3a24ff63ec96b816dd00abedb57864b21b49a6cbf4586ba253b0c2423fac28ac1d45a6c93f7c16dbe9143622c8e06d167e7bf7b24fd5ba1f95fff225bc28696847a0645747d8fbcc0b2564bd4ddc796c230aeca2d88825bc2965cf22c45270b2c3abe6d922d39e345f499a71bc660abfc32066ae9305a19120fe09d6521529dfe52f331bd0b6945b3bb3827a51b56df4043fd90d3eb6504a7d7354377434ea8da2d0d1b014a7297faaf93f7)
(pk 9 29 0x6df9fb759a239aaae191506b24291a4eaf23cd3f09115fd17e447659beb27553dfbd97a94bf821f9682db71d7ac70227f969ca0ee9879252239ef3a5ba50b5fe3ba340fee089cb1054cd6272c79a73a1d797a88e66a51240c1f8bdf435f71d4f2dd2b67290f247ff6c4b938cc3b0324af8cb5ea05948be5d850fa2bbbf73674e3a4ac95e94cd96e0dab7097bc6e9c0c964d59b411b2371998cc377b26ebca3850323a92b55ba7bc69d96e61c896b1f4703fd3a78ec5ec91b4545a52cd0cc0cc7ceeb9e369bc8f416cec32f5bb037ab24a5160fc0d2eec8a949bc8989f7fcd7ab89f361f89db11c9419abe758baaf076ba7e479a7ff0c4a7794d8e49454a2ff0fcb619969474991eb7459b6226169fba2dcec36c2c6d3791e5beda0948d06e4905f4a72951944345ee1138d27e8513dabfd5fae6e87ed7355d6e8949140dfff76b1a76f66a56dd1686d576331a4fc8abdeaf7a14c53645a287f865ae7dc4975473fd176eaf9ba348af540c7501))))
(pk 9 28 0x1ec516487198abf4716f35573eec947411b20ab5b98f0a3f4a8daabb64ac321d5d0d1b87b6bb34bc72c24322f526d869573b4cb2457ae4996834481618c0dace4093908cad059a28ad8e8c935a6669428ece5ae1fd58d069d64ca91894ae82aeb979cb1d6668ed1fde25b5c74af5b428fd0c9b6abe5ee119591693410c23ac75ef6683336206725a1983ac57c32957e62c94122cd0d8e8e4ac62372b1a8a189f96d97b8eb6c84a3d5728815aa6616cfd2e86c745612a4367c4a7d63ccb57cb71b72c321848a53a51ee9b0955d8f72c0ca09a4a7584464123ae3209d6a9aa3629fe9f5be7c75128e419157a8b2e7bee936691504b73241254b27def7dcaa378ebd49f82453d86ca9cd939258efd1eccb74557dd116ba2d9bc6947334688a99dd114aa9b1ecbc3a6e026ebe9abcd5729251b8bdf96af9f664acc4447e6be7)))))
(br 165
(br 105
(br 162
(pk 9 26 0x3f8c55be8ecdc1f745c59ad327b0da96fef03aedc3b3a5b6b471a6c57b06b366e360678738ed9f7d46cdba9c31b51ab0ca2f7fd16ff40607df2315ec0fec81b4ff50dd74a7991ef29cba2fadceb7a8d4bb8612933a566171f5ab1d8e7d0d837ef4acb6ca751db1eec4f518dc587eb64be6ea53ba451cddd129d613dc2fb139e4c73a1472afb963a37ddfb9477476c35ec8c4ddf76d8be63d8e033e92f36d29f70dedc3249f1bf081afcb39ee3b3fbef8bc196c87f5ec25a6066e16c87f3b0969a8e742e13814996ae97df0bb7b91714fac1c7b3ea510a776c6a071d53933ebfe6d98833ca0d971868326e28f91c19b95b6a39943b7aaacba4f90babc36b6510f7318ca760cd03365a5d3f43fcb2767456d33e9eec45590dabe452d9455e7f728eb84f90466d903a0640e6db7e610e1b823ff029142576e2f78337aac262bf4a1eea79f)
(pk 9 26 0x1fe229f69b0d0a1b22a877bd36e77a83b6ab94bb8a9903b9c3b3dc36af79b53cdb7d11af6393eb64b2ac80fd11acf715a7c3ed912a83138bc25506e12e81cb7518bed570959ee2773bd4ec35eccd9836a1d5ba850cefcd37d1a92a79f2a20f7c5e9fb095bce0817bf17e1f2b08c3aaa987ffdb1b7b1fd4f5618b6a65b8b697ee1bc163e6d8dcf895ef27ce98d1c5330bc6619a64dd7dcf2cd299b3ce24ceba57e1997fea1d6641ef7e3606776366fe0b5b29b385ffee963e62371fc3774ee8fa3085c5f25a062262c30cc6ced9c9b7ca5bfa83aae7c3dafd16991a27c4fec7359d9adf96c34bf0cca2c2c0dec706f7be32c68330e869f2d532de65b41554d8fea1ef847d5e4f511d833a9b9aa37066069bb5e71b1f6474a3b6622f05fb3d25d8330910e1e13e477a916fc74a2e9e59a6bb5f843a09960181fb2159278be079ad792a9c9f748f55d174898747b1dcb310d374232e86928e59a450dbd5acbf31bde8b11619819c0c62a16e9251b8d8e7f61b4c2b210e1b9d8492b5067ce363b50666c76b72dcb325f97fb1c4419bd6095e6b519ab9d03363e992a9c410cd326b1d116dfff1))
(br 85
(br 103
(pk 8 23 0xe115bc8f21e4598c5b83a6c1fce28f36c973c289fae4d9385509e6deab3835c476693b436ddef31f49d2e73709de7a517de2dabc61d9d06e769b2c871b5d867bedc8b57c45f2d758552b03916c67495b108a76f572d363703ee85ea4fa42e637689c8b1d69fbdaec9853a47f70b4cf87f18daa4da76ebd4ed2b9b039ea29d769708defcee913b848b66fbc930efdef20d72caccd0f0bb94f3cf3586cf3fa5da3fb898979c4a46ed572dcf390cce913c93e9f55b97b0ea4fbe75546e127d46c60c257ce1d71316ed1c708df28be078325b8db0cc63ae717f6ca364b5ec7)
(br 124
(pk 7 22 0x296a15fa895db9c6a56ab9d885f559c59c3c38c3b0edae1995a781e3bc90cbea19c2aeb72c5f21514ff79298eb240cca5576b8e4ec45f7819a2cc2c9dce35c0cf53d4335b8ec1ead55c364210833e535c88e56b8d99e9)
(pk 9 31 0x10a2cc0df5ad164ec6a0deececb74f25b6cacf563ea7ded72ce351d736015ae28d74ce2279d8dc4217690d8ed40bea457df4994d6f86296b133d2d75b83e5373a9cf7f086f470e94ff7838d49c991394dcec626ca6e122ba5eab7f7af5ae44e74d957e5b6c309adca521dd1ca7006d3032dc6bea227b14e072ce56e9126db1efadebfe7f81ea4a2a36ae961db6fad759e42e1b22bfca30540cec6a09da9d9e40e3d88cd9fe57ae1fd370a7fdb916e72176380a17393a4bcd763311a6bb641b5295e8d4fe15e9b10ecf645adcc66dfffbc6c7f7a9ce9571fcd29b2283c555d93c0e6bb50d219815ae2742b1f4d9156e7631f619a848edff24f63c69d6469e5e9cd5517c642cd87fd715b1914e979f51e4f5628146e074d9e60644ff351a4ec440fc274807e303538a6c797ad4f60db5dd2630668b024ac4f6a459abd279f516444d22f81ca6e1d8e0a21ed5e95d6e5b591fdea9b1aa78f635d30b33bbd363913a4d5d8e0e74bc8f235f5272affe37bb5e101c331adb8564e4df2e06066aba2ce963f7cf8d53ee930cd662d70cce91261b191481833ff73916d8e014fe449f097f914a76c785c9)))
(br 95
(br 133
(pk 7 21 0xd114c8cbb1c741eed0c54f1af22d461a6b76b97327cbeba4f207c88a67d0547ea307eba61aebc2a3a7d46f5bf363a7dcf6ce534c88b65c2e7ab8c39a7c7d53c8194838cfb71487bef659cc6ed2bcb3a0faadd5769ba546fa3abfff13c4f6a99138f738f4a065201b9dc20e307d7)
(pk 9 25 0x66c936db1cf91d046d681a64346a198d43cd3341b35cad46c35d8fc4d8e57041d8d95cf80e35cd07c961b078f6e9412b2218cd75c8b39f323dba44e67a7fd54b0b1481ee2177d27afd6ed5922bcd03fa629fb83ddabb57efbee7b6d8f2d83c56411a562324335bb6395b54b45d299138edf77a96121391a6d5f7050e2b8f6387607ec70cb9eb7028c79a097e9dd1dba0eb2c38c0e3dc94333e86c347b13adc19b96dd9f0ebeb112e489fe20cdbb03069addab74f8a763fddaa08e544fa290c6ff2ed6ed79ae53f7caccf2d84f17a33326c20f3241ec46311d31af5e0f33fd6fcf5c2c0a51298ef64997d676255b1c86c3a7baeb11290bab274cca10e1e3c34e594f6ca30dc7cd307c950a2e73d8fb75f8a67dedd7adee828561916fad322bf1e3472c605f1fea6498fb4e50d0f79f1d768567b96fa57ec92962318737a524ac94fb85057fc7fc0df576b9612c6f3d3e03971a6f1e1e1114fffdc066cb63dc41e076a71112281fb25207d8e0eb0a63f3631a2b85cfbf27df1915cf6357))
(br 80
(br 166
(pk 8 32 0x1aee963dd203a9c47ffc6e5540a1dd5d5e9b7695e709da6da844853b416caafb1d8c551b1cef0d8586c7112b6ac69e74ad9b1d881b3b691a40d108d95bb45f2aa7e4191163357065b0ee08a7dd06c471e116293bf2bdc23b7fb0f9ebb2fcd73b2735db1f7b3a2ff1179088aa1193c1a776e6331f20b9d93c6fb1dcf5b9b1d8cd8e946a458f0edb1ca779f53a57601d8efd160d276d8e75b7b22cffb718e5b60dd2e78aa275da4ccf4da99d2deefbed35b9a403138aac2cc6bf1fc274f36389fd4f245b9663ca5362735072158f18f3acca2a8758dd3beba92837b1cadca42f2c653a374eb154cf5bb969b530b3570374ec676194e95e42073e58592ba2c7d2f58a644f21dddb9645877ea6ab9c7d222febabb4ed1964ca1c61106b7ef)
(pk 8 28 0x3a488f62a93cd2ed07d996affdd3196e69d5c8fbc35237a1d9d223ef1579e118238b499442deccf07b844e0dff7385ff7bb57a8522efc6b8dc92fddb361cb23cef7d78626a534c97faed32f53c7b74863bbc462ff5eec198f6494eb0b49132bb476d61b9f7fcbb2c3048af4a761b25571add37e9ba307235ed3e4a27e4b677cc6d52572ce922065ae64992a9c54afce5bcaf4c2e0916c3f50e9b3da2963d571d73def1ef960dff95f6a85c5ea331328f7c4edb733725041b4c993b21845eff6e9445a3e392ae56d5bb9ec7988de507476bda63f85d86365662ab87ae34cb5c167c35e0dcca7b147bc3eec5bed5ba8cc63dfbaf8d3652bd519ad866317cec22d2186b62d9daf18db17d46b8dea81b3bca35e4a0ec7))
(br 104
(pk 6 18 0x17fef5d945872ce07310ee6c0d67aac81c95db926d946083dd2e17dc53cc9ca62172998defaf0eeae37)
(br 118
(pk 6 18 0x19a42b1b53e4edca2b6c8dcf7eee49f2ed1d0e9f2591d43bcb61bf17bab95793375570501ec7cf325f5cf1cb64c6072b034ecdd4c2abba5e1d0d4c86173d89b2f7f087f825f91)
(br 99
(pk 6 16 0x36d576694ee78889ce78d72dda72c35b6ed3151f29ca74db1113b5b24d8e6a8d88df863a2c63b7)
(pk 9 32 0x5f5e4ad502b8532072b189781dc2bb32eeb8814e2d5612895ea532d6579b94d5773dae0f8e5a614e537e13d4e0e6fe6c0a5328e0d76c90a7075e6718bf634395e231acc97e6ff722c08ee928870c0a5364b9e3922f96298bcec5843fec94e6ab1b74d958e11945cb6cee2af0be44a46e45fbc53b65f76cec972dc46f46bd1ef1b7114ce9a7cf51adcaf36fde0df16a13ebc89c71f1ae4988d57e3a076b9ad57578b9ef991443b5f92d42f895adcf91a51b75941a6d9d96ca66b0b9460f298c07c3dc1d6bfbec8ac3d718b75e0876794946bba3b7aa42bf90c9d925dbbd16d5e4a5663526dd5c6deaabca4978986abb89bdf9441beeb5571a8c446b0f64b8b9532ab98d8867b58a407bf55c7beb301f4c0a57a79f7d70eb6507cdb36d66ad15d4deff50477de2ceeca217cdbafc3375895ed5e50d6dbbf312d16bb4c1f06ef789c4a2e5311eef78c26dd19298caaa9c0be187186e9e4b2b046c4c60ddf937461bfbc5f0ecd79235b6c44db2fee971f283f98e35c9b7437312ce5542ed50f05ef5ac836445f2564f16bb1c65abdef2503b64ac6b7dc765b2b7bc95f6fc6a6e3a63ed))))))))
(br 170
(br 105
(pk 8 25 0x3eee8e5367d53aecc45e39df774afab5f93d72622f22dbc0b3a4df470333a03f643b739f6fc778816d3e71d1a54c3df0721974e73a8bc69990ccd971a3933459335385ec4994d86c1b536eb8e0cbee45c31a8f21996ca31abb61fac29f71d0c2f7914a61aaf40c85e99f265369fe52fda6449f066db4a2a11355033970bb4229840b799e42abba398ba40523c72949b29f946a2274d9071abee61faa673e51845a98deb72e7014f8da83e56e1738a866739a6f2e503ce4e123eed35306e107a521433bf00ad5c23907c03153b1210a5316e65a9f5688e5297b3149c4a1b5aab13e19b10688557e978940cd8f6b64edbf0967fa235073646c2b59d460586dcabf1d11038bf8ff8c4e2624fa51d23c55a8019fff708bcb0dd8a3a67b)
(br 95
(br 177
(pk 8 25 0x36666d30657e3923dc2111de4974998aa9db0d8dd2111a77336c2c0a6253ba68c3a79f8c69f0e0645903429e7d427aaae383e69912e877766c9b2aadc877c252bd99d90b1c7b2e81d7e5155dd2539bcc5985c40b22c4740cb657e18c2115cab3846ecc9db9e73f9d7e45a0654156a478e59281916bffb830889a7e7abda669df8a8f6698afdc08e667611c5d53be4e394fea11c30b11a7f5e916115e3a665262afaae514a1da06d956318f3ea7e6e67c9990361a64c6e2a31bdcedafc637ab007c2585922b81b9c6992ab571ac7bd18c88761f1bd92722aaa4d39556266a6637e4aeb9c2b2514eae0f9d98f9e18cefa47692c2a649e819897bd273dd20ae3a8fd4e164193c5b5c445e6637a8153254e71573efc33)
(br 151
(pk 6 16 0x6631033b9f35cba3ea71e7a457d46693ff90353708346a555c2a300b379495d332e714896ec21dfee7a7cec4a0052a9c9324dff73cd9a56798df68a770bfc19b9d921c6ddbf)
(br 173
(pk 9 31 0x350f84707c941971c4f2a28decc903e79334837aafca4d55cf709c21b865670a0655ce71dafc4c7afdcfba7f9c9107747ed0e46aaaa9e486392b51b9ebfa3b9e142bfabc713ce4346baa9460225cd061ded466138eeac9cfe738e2281af664ff5670b5cde18463d559a012bc78a55649ec7a0640dbc8622a673c9e81bd57e5437944e59a53ed0cc7acc9330339c89af7ec92dbfca54e6b8efa41a133c7e9df7384a4bdf5db3908a39211c37fdd61c795a516deaa386e14c7cacba41df1c04d5793578834554e38fea63e06fbba516008bf7dc75b6de38696cadbc32586e39f09f5f5858f51d0adb139db9ae92db548b4fb11c76a14fa908effaecbb630837389c9eaf0b1cdec79565fe521f3b265d25d42782a8cd85abd93ae00ec819a19894e738984ee6615f3916fc0ccc7f7c7f94914ef848b3ccd47627cc950d4ed7ef51d627a303ed77a91b9)
(pk 8 28 0xf37fafcb628a591e62109d3567c4b72af86dbad95c6e2561a0338557c775576513567cb671f94cdc78cd7090a99cf352a63d595e0cfef98a527f89d234e795f566e35214fabcc9c625b138eaefb48532405c4421a27769c84f5a928ae3189c83faa1a272b2eb78bd12cfb50d916d35dae323cba7a953d832c554b25291671c0571896c2289d86db22956253907dbaedfb84a1ca907d334f589cac8f2eb7cc9a6a7))))
(br 90
(pk 9 31 0x1613b70876fe4033a74de6564f0297fd3f4ba5ceaa74a297e5e318145e516de9b0c6b321be22931f3cbf4329c066e37e996271478e9bf22e48c9e28b1ef7108ca63b5c6fa524523c9eb9562f99986b94cebccd2e58f285372944cab819a645f7152641844ee928b94babf3b648aa866579109caa067d32f8469d32cd0a9891af30f242a1991610e98b0fbfa463cf18fdc1523033e8a9328afb975cf3b0a3f4066dec5d25ca9c17b1659c7ccb6308af0ebc97bc777e5d15289e6a475f7d91a37488d9282a760769a664a47bcc99b2cf7f0896065d7dd5b3c2f34e3794b67eabf7265b94073914d8c362ceef8c6aca332b32dd102c422a91edb00b979e099999dab37a52bd9a1b155c22779b95bae795ae3512e8954e12abe0f97437960640c54aca26a53b89105fbbf7d70a98819819aed4bccbf5d9a97bb85ba0563379b94da5fde9f217caa2cdbc17d499e57de42a98c70dae29137cf6e95dc8d5d3ca762fc33174ee6602afdd3a719a94a724e79cf0cc537e53632fc6c17f766473d7fa644520151b24c6116bf72e329d8707da732d7ae7b24a57e4a53318abccc60757)
(pk 9 33 0x1ea0f3ded43c10abf5219a57e1dfbe2cea591981e34fe45c87a3d8581cbf312971c8f3494ebac3b45e9851118c0c63c9176a59e03353fe2a03d5bc806675770a715cb58e2ea7ca0642e486c1951dca22cb3fc350f2956a614879ead5fe7b0850f0391ead475cb94458653afc71c331d31115c945cbc454f21ed4b250333dbc3a07789f21b5d8687c2b248a8191e53111572a8eff391e60f52b92d81d16d71f25cbd4cf7f8c7d237a2c2996749fdaa8ac7c3019be6065cece1fcaa5ca2d9a0d3d50315587a7e53fcf7f4a989e537a912e5e47f866bf6da397161dae9b079e4a9781e3d8de0728f13cbcca5477290a19888370313fa4e2637a1dbe4632f0ed9ed77fcc87635064f790a15dae3360615fb7b34a27cdc8c321630edefe799a70dce1c6ac414a2fab0d7a8517cd4c672a9a64aa5cff8d57e6f818557b77469dab5c55d2697f910a5bf24f79ab0d0369ca663064076f1ae3cd23b3cee4c5933e17a81f4a6cd7de064438ea4d9531a8ce92252d39d2c453724f9cf15f553972c2e661da065b02d7fda08c4477921f57))))
(br 175
(br 105
(br 146
(pk 7 27 0x6982e7d3683da7262f61d76af764db2e382f5f229e46d3ebed72ae41e111a0cdf70bedefcc3430daa271498ff0a1ee24b9066dd728495fbf2e9f3ea1b6bc11479f4fe5d7aae41992776392a1d05efd29dae24a12a70c2ca96e7f3146a19f48748fd1787b8286dd57442a2ee5116fd5f26447897e97fc353a7b)
(br 118
(pk 7 25 0xf5ff13b57441e6f07dce396f77df57c4503c57139f0c434a3517068282e4a359f1ca4f4cc1a793e6f5d1df17c6f1c83c6f5d0bb8c9bb5c7319281743ff11175fe4373bcdf81ceab7e244318b26b7f5079aa64de9b7393c4dc9ae953e90da6c7c2f5d15bb)
(pk 9 38 0x27f63b9ccb79809659f0ebdb5b258e82e944ae3d0b1d437f38d36d3e992e8a86d1cf30f0b786dd66b1e656c8163928958da4b1d0de539ce74fa64956c03151d7bc23113736c5ef96757f3b95b1dc70b979cbda0dc56fee442fd4871d0950b49816e5377d547769aa3454a77fa7f893e7b5148750b1649fa38163adce3a9f4eb1ee394e22d5729960f0bbcd9a0feac2fb6159159ee0a3e9923ff94e051e6471d6371d438d5f26cae7d3222cd378f771fe83cf7cfa964fdc89f937f9f4eb35ca498b83d6c511b438d9ae394e0f25afcb7a61b53e560a3da6ffaf33f81757a7a0c3f9ea516c7e900cde59c47df9a43fef76983c2eafc18fbee88ba2f363e0f3a6659ae5769bc69323a7b2fc48bff50785f899af325b8a50d6d278ba6160d6109198698c6e511ebe63a17ff2d9670780fd35d2e5c54e1fc9371ab23a08cc37ace7bb54566d3ee59daa0fb06171121bd7fc36b55ce3ab71eeaf34b1fd0911b514c6ed330dfed368360c7b3183e7c25ef7161cafa6d16e739c89a6a730e642b7703)))
(br 90
(pk 9 29 0x95c429dcafc5905f72ec7dd0c2451b411b94e2758d06f68c1fd2236f532a731a2bd478144e35432e5d157c2f7e2f54e0550b42e1c24a5aebc23e98ed0a71ad75e3769944c313b22945974053ec989caadc122fca7151adb1117b255e0d9957f744d9d44763af7ee363fdce46a08f16b6d8746975da45adda62bd22896d5f258e9ad871136f638e4a558c3d8ec657afd93030d40b29fb928bd7a3722cc6e972f3c16ee734236eb95030d76b54aeae3374c5d2f25307da1aaeb18342ef35c66f10cbc5d0f19f864f73c6ee5c92ebfa31938352676d5cc65d139f44db8f2272a199727d55c333e91c752ff958f96ca5aa4b17803367dbb56fca5b3ba557142ca619a43f69a77a3a8d2df6ce5216e475874a028ac6d0ccdc6e99a19948d0688db276f48dceb1320679ab9d3e22b55c1e1acd066c6710eaec6911f5a7721846d2280b712957b1c52e79bc742eb8cd5f45ba614c90cdee78a619af4689c6bf703f638fad573b602910bda610289d74c65419e746bb40afb83d32e7aedb65ca2d7a6f7d376dc67ec72531a3c1b0308634d8fba0d6f76a6db75fef)
(pk 9 24 0x1aa45221063acfe50abf23cfbe85d8e11795b83e7cc64dd1c964f8d21724949b2dedbb47f9f72ad5fa4a25511ac817ee9e250f2f49c3aedd33ef9225bf1ec05d5cd8e224b52267d5b1c757ec913f29b388ae4682fa15ac9f53dcf63ec2cac7379b1c8fdc1eb91674283ddab915f55fb24d52d94a59f0de2a6c799f5397b4947b09d4b25460f1d14d7aff8b50afbcf946fed35953325164abf9f6d8ace817d32576b1f6dd1c7527e6c9f0f0f65476cdb751dac9296bf71c7b666063cfb40f2bea63ae7daa96c94f5e39aa4bcf389d38a59eaed71fe9320d71ddbff6e7df4d93dea40ce95085b73ae5669bc8b717693d777240c943536fa61f6e48c77e1988f1c83e6a535c65d2797e5439d303ebcbf52e9129d0efdc3dd4e5fff8b92911d03d51c9a87b9d3d58fb8c11b91a65355bc992a4f05597ee6c7bffa6e9ba7b8746abef32e5445639527d81b0cb9d32be1fcf6b)))
(br 180
(br 95
(br 159
(pk 7 17 0x154cdab72af9f7f77eb8ec8b95bfd79b9404f3172b0330b83dbc73ee4347f75442a94fbb60bb6cb240cbf07384339f0198f589d26fb832e2b0a8594c590db06157997552519c2c61da9914bfdd5b88befb1cd71bf064fccc55fea7)
(pk 9 29 0x31eb999933d31bdc40ac910e5c9d933067ba658ea011c8adb2d63ce67b65b3638de3d72d90688167c885aa10e6f64805ba1a3a996396d9ac365b510161b5399232c4f56d57e2e57536d8e1680c052aaf998d97d733150f8d3d1bee0cf0e1add88727f6ca34fa9fb4a3648770357b9df732c751cb6cb61b06daef4d906653f3c0d2dcecf7585ce2d073fea231e198a3cf16b8afdace915113a819f68bf3dc761dd846311e785544e793b9ee47095d70557245adefe6cb707b9d973aa2a81abce7ded4547008a3c451226aed9c25abf6a7dc76535b8163195145ac51e714488e42bb3b1c272f5030cc8f1d59229ff9167dfbf57804c789e8e22f8936a3792e79c0ce15b61531f5e07b30816a6fbe51eeec713c47c0cb6663506c7b868b4196e9e5cf70a8e220fd785a5429bf3030b68cd612669ee90aff903d753fd1a8d8faa7aea6c701350f7e8f8fb9088d7189cd51a0d0cfe8c6594fb9472a4b7144232d8eb171448402429d547066e26582a23b91b7f76f079f7db733385e7ca352d385ff7e07bee015eb8b6daa2d2cdcf37bfd72bf6b1ed29727f9ac77dd7e22bad2605a0639e794e0c97fb1c1b6a6c8b8363900b76c239fb253f98d6a54732dca6f2b4b))
(br 123
(pk 4 9 0x4b6a2e7931e5ffeed42b8938d365d)
(br 172
(pk 7 25 0xddca35d8fce436c9bd04764f5d81c223776b0e1ab937845a9b1f949b0726ceefc11c52a6c772a2c4599beb7c6a38bf9b0c2dec446e6f046d5337c6459b7dadd7286ae40e3ba3133e724ce71ee9993c6f63845145435e73bf784606359a6443314e223b9f266d8ec6ff)
(pk 9 32 0x384dc63999d2375d0ed964cce4377bcd46a99cff70e5ce4afa27066b9bf17ff7d8e29b5837b091e5cfd3285c9bed1b35400db94f75aac7ae30cc0b11379ba75a8e11aeb3723c2e0331a3ad4740c44512a17fa9b328d8ea3da28b5961029bd470876c7d91476cfad916436dd6c7af97fca2c26f3e179f4a9ae086bc2940d6a2773a6c3672b58d7639f5157e47987a376a8f332dcdd63c21c0b7d356b68660796496a385c170d4cd0337597da0bc10d9479b2dd946cd1dac8244171a93b54d67f930f460df3ec711fca144a83332df4b44ca955c98453e1b3fc92dca1a07f993e954707d4e2dd261a826363322dac866db00a8d7596e3ea99afa4bd8bce9630085d048f0fefac8f009768e146351bc87ff78c68a63e06498bb03c38d4850ccb7c3914efae6872dc2e6b6dae4c6a3bf0765cc1b762a06e51b385f5b75461dad1138bdb535be3fb879d37dc35b92517a0afdb76e2e5054c5ec2d7ed55b6dedac2bc28191ff))))
(br 123
(pk 4 8 0xd5281f3ed9411616cc162ff8bd765d)
(br 109
(pk 7 29 0x1182b593bee8188b0c0323dc26b257eb55b27dd0cb90d12cc240e250dc9e09b7d1096b9822e4fb8a06e511214fe3601e0ae5b6e215fae899a82e51c939d23612a3e7d747ba86e6ae918ad4a81cb6d56c85cfaf5820d120f44991fd2cb96baf8edafa0b6d5837ed2561c447279616120774a28b71ad145c4e3a888866f7e5cb6cac0abd97e85712f)
(br 95
(pk 7 27 0x17e03399fd6f224a457c6532dbb543b6d4cadd724ce7cbf0cc21c3c0fbb12a89338207bb4690499ef7271448f8bb53d79869b0509e8ad54a7039adc2af384aadccb0d08773b5748546f0d76df9ee0785c72bb288aab)
(pk 9 31 0x35274db55b66f0871ad7b840e1ee8f2b0b936bf37ae89f99a9c6f0dfeabcbde418024cc1b8df10b9b1c059a65b513f330cdc7019ab1a0da7c34dfaa4cd6ce3a5aecd6559db364def332666ff465b54e8ff69581d44af1efe2f516d584dca70defcf70d4ff730a1b8bb03ec776ba5725660e8ca36be24f8d7298645c281fdf384da02c6ac34ccc1dc8d67dce26daa7c5f21b9d32f55c8095ac22166651118a3dfb590a1997e728188f13e4bf368ddf528dec18331b9786e47c12fcbf396dbd4bb6e2a38f3e9b51af1b9c7535fd7686b65b6a2599da4e250d6db1734fa1a36328060906fc53f44edb8cdb4786e725d0ca1a02961b978829f51173a465866821e37ac2820677e1b6a8f728b64b66b739944f87f6961174fe6e253928e96db567bc1b9fd33157c63673b586a060c235e38665671d2b6cd52551ccaf7b19af18688be99f1168a351af54cb6c83cde451b95a06e76dbe30da31ce4f9af63b56d8e48976d8e5e08d3e395db0ebf35b63f6f193))))))))))
(br 163
(pk 0 0 0x0)
(br 146
(br 155
(br 172
(pk 9 29 0x3fe4c3bf732c5966ac3021b6e938d874d8aa8cb63abc2d36f63beeb09962e97a6c860ac8d52d89118beead32c0ea313b5dd2b09b46e86997f4742a2366ac2db0df39fe122d97363a5cbaa1c8b42b0b32d6169915ce9b0ac0e48fb8fe444ee774af592a36f18b923a8574abda41388a3bfe9b09649be8c229384b279c5e2a9335e694640ac8bf5e45314991e126a59cbad6d00bfd470dbd539024cfdc3a5aaf348bc552079db1d927649b74af2792c1ef32b15629cfa61236f9f248fd8e74d1c0e8d9d8be31d78d5f499148b0d271de947a70bffcd3330758179ab53d6d30ada0248357c590236afb916d94cd7a53a85b6c0274af9a257af71a55b9269c6c696f189bc37ba18eeab264be063785a742de92b6e81674fd34c4a8e748b7fd0a8c9ba7611c90cc0344db489d259d55a510eb2875ecea16016d86dbdbac71ba4437344a715168cadb0deb68af17b4db38057f3adae4a5636cc875e335e9330245f5)
(br 180
(br 118
(pk 8 23 0x7e9e563e58f1a378640a13cd98f4139a5d0a72833a659085a64a75355c21d93a091ed91115b1e63fe1b471cad56f5c7d11ff2e4a9b1525b656ef540da651010976f28ead74bc69bed1c5e5a0eac434deff0f72f1f875120134ca3333531eac632e1e3064e39e4ffe4a13faa6d2efa40ca6bd4ba3c863f088b4147fb15992ed2316f0a9e48f5e8893cde3f07518d3c0c5ad4bd29a8e146a0795998572528b40b009cd2e7f972adc2fff28e6cde34938a7a659b0ed540edec54f2f53b17)
(br 126
(pk 7 25 0x2ebfd8884af8786d85896b44f8261d5fb64313f247fe9b0b3f0aeb9126d7b330160ddec287e8346387fc53a9974c4db1d43c53bac5a8503e66a31273b78540441222d08f3c64d38ffa3a0b241907aeb0db6d24192dae12db37abc89fea64e692bc24025d219bce6a1d36a361fee0b4248a4543be342b96dc29de8b55e62b73b)
(br 158
(pk 8 26 0x29d45b25ebfdb2af288a3030724ea72f514fbcec905b03e78d4a27e2e79bfcc78722ea70e5a9f75629c579c538d349107aea2e22a2106bd1ecd25ea9d28ff6c8bab5e6510cbb23be73173f6c56617b2d30934cccbd2983e3f34816451123db699a8dcf0440db7fee7bee79349461753a662a9143212a35efaa757d8f7446d32d5aa31ede6119591e393eed4e71eee89445632690e72463ebd9269465d27e0d7ddce760d99908c4f92bd4e9628971b1047fe1f96272561e5e8a70c8a3f0318ee89df0c22d6f6479cac7cd9753362a8cfc8b26a936d83ccaff11f5)
(pk 9 24 0x5bb9f2e517f85a6aa66f1648b498ea62258f4773fee2a94e81b9c51cfd2e3e8ba5ffce906d2ea3a9c84967f885595ad4e7730fbd1d20c97afb9d87417aadd8904ad2ee9356f18fff2e90dbd86c656279259ecaf816d9c361d54e734b92fcf3447fb134c4879440935e7db14e7314e750aedaf47b0375fff02e82754830a82cd963d944b4b83cac0b63dbc63c6c1be7e1c53eda14e423d95bfd5fa38f2dbdec1f9393994ba73c7a065629c5cde74b2d1934a08a61e7f9785e7bd384e97299a43a96b514c1e4337a5dcf35fb864886a0798f1756a8e51d88c4e5ae56979a6a735b4165babfbdff90357b78ff313fe5db282a6542bce4468de5d0bd8fff29dea02194b66614e93e7b9d8a531040f8ab9f267f98185455f5351ec0b25d0494c48b73cd476e718167923c4ef5bd0b50499edb24d57a3be73d6bf361d8f63f348b4e7e9ca66ae7466dc9b15454345a974ccbc9320b579fb388bffe5))))
(br 176
(pk 8 23 0x727fb65974f9ea3738a72a9a50419be4fc1b3a8a2851d520c0b1b41cbe588f90f1585b0434ba2be79720b786ef3d58de19b638ac3c213a9b1caae607907fc76da3e819a421dd28c857d4df8f9cf11f05ca0cd466f010e719fa73c5126ca3f58832067fe4bdcbc7d10d8421b58a041902cea41690883e5a20bec086c0453a664dfdd8e6c70f1b3f5d11b4aca200cbabede29c3aec72f74cdd107b9ed700bd5cc6a0f3791e2d2095e7af25da64bc0832d792e248a0402a70254ed76f72a8dce079021247bcdffb1e660cc3f5d35c9)
(br 178
(pk 8 31 0x29b2606c388cda05aa1b79b5d5aa740dd257938bc811741078a76f14ec422a25670b55b8e56a7d813be70d79caf40c7be569f19855e61509d937be881e71f9a4a7ba7d5669eb24dd1ba587206f578c551f91064d97b67999057ad925633758ee7beb0ed9c5420d6e81f51b2e8a67ce51f6335e36cef58503b2a818b5b3ce11bc6e5411a1d122f569ef1b9546b70c81f9fb02274166b9fcebc6b7064b6937472bccd648485a45d28528a9c36bc6d72bd58ed6ea3d8e09e455a431d8a989aba52e122d7dbc6c3805cf0db0d26f55ba8c5b54772a07fc8cb1f03c1b12569a25ee44a3e6f31f3ac10ffd1cb7851558cc330ffbcc47fa4334a323b2e8b2c937a67b1c23ea06404827b0d73)
(pk 9 31 0x36423900adcde79bac7008daf68e4ce3c395322d037dc651154fce0760fb2a8e7281bd402750ca7251cca4334422f3c7c6a5508af734f5e1b6dcde399bc5490690b3e42e758212a193fc457a79ccf639fecc21ff465afab4198bc14e4557c89cc17e7c78daad698a72f1f432ac8199804551cedd472661985d3b73876757dd5ed64228aaf95e75856198bdf70f033819985cdbc012bf32670469d9843bd729c220b0ea19875e70ea5bf4e7f339afea237ec88564992a7fe5380473a31fe8bf4c9fb95fb714e5ee3db2b7e702ea73683ed7a9d78cac8445390d82c81abc8a2ecca663b6f1f7225e6985cac5e36a321985d40c428ce2b49cf04e7412d971a18fe70de72ff40aac884cbaf93c5a73eea09145e3ac0237943fd47e8b69a55a3dcf92b1b59253a512e1d9ab9ef454ca817f9f7205a847fc767f99664bc76e3ac3a867f4225a0ec3316addcefbbfdbae657ec8d7446f0f0caafb942332c6d28a6d02420f73ae337bce0bd42ee7b1)))))
(br 165
(br 159
(br 95
(pk 8 22 0x6f25cada433519806c7dbdf74ca14bdb9ee71394c5199a95e83e167fd5e37b677f9f2fafb17cd25211b11a72497052fd5ed74b8df5f08cb455a99a64360cb1f73df537c714983226783e5316f8efbbec7663b1c7fab7d8c5484396fe611996ad6b8972e1e57be1e6fc32118ea8ca30f917638bf53830a2c4cfe784b6d8eff98a99f71754bb48f515c0da40cf8e64ec77fccc8499abd7e5db15b9670871eca4de71eb4af4cf6387be0c231bfcc4560de60e561e15a930cc42d0faf5ae998156daa5130c6cbb5983b635e349d64cf641efabff2feb445066529b5e33d6bfc749)
(pk 9 29 0x17ced5e09c7b4ca2fa84fcf0bedcbfd715e8a92c9465f6fb81c2acbede6513783e3ddb3a7b25191db9ec70ec0c40b1584447bbcd5ab76a9781e63b1c65e53645caf58524e56c76f06dcac3ad8c7cbc2e4b1877903c5f22b71642fb261e6c652dece2780cb3958d91b9bba6161ff63a6c3e13c8b9537cf0b61a57ba52e636ebde68c9496c363b03ff707bf02f38fb35d6fb1efd1900ca55a0f814f97981dfef597075b62fa05a70d6f713b979ce60183e57a92bca55933eaff20606f399832d66526ba959fe586d397bbe832dd7986a8e995189e6611ff5328c3d91e38d7e3845a65303a662752d240deaff7d89c3311de68c35cb7e814299e271ed864529a65f6818f20cc7b71de61a529929910333b288476c1cab63b7ef231516abccace552116ea05144efb5da17d4699986cf7ee8bccbf5299790396e765108fc76d9338503ea6fb96efba644e5332da594465e60f2e7df3c568188b9532d502844f7fe3fc5d7656072494a5cd2057da648a99ec714b640e2233e67ce61d763291af2d))
(br 123
(pk 8 29 0x758b4de502e15e9c2d2124b2cde4451d2f4088ae393b19dfa148b12664cd71cec0f82805092cda757a29163fa656fd2070765eb74cbcc0ee95fe8df60b95b4d5a616d3111d85c47dc2a3a149ed20779916ba66958e83ae66bcf5854870e9751a5c70cafda9ba23192bd4cbf8ba77ee388ad244c0c37893e4bfa36d95e7f33ce64f2cc6f5d6cdd80bbca480f84dfb116ca5e6652898bedd20503b8ebb4a85299ab55c5034c9685f917489dea532f0ea4b956e8508968c5cdc74cff8925f88aac8eaf47b8b54bfdc4535a14d58d22e11bcdf6ad5daf7640a24f1c49d51b)
(br 119
(pk 8 33 0x3ae56d8b7eae221585c29bbf258e524cb0e83bed031db5d3253354aad2eba416ad8a38b98a05f7139d13c84a457cef6b6c345d65562fd266610ea824baa7092244e3fb15e6bf2916e6445f6af0b86bee818bdd100ce06d8ee9554d63996b8c2576b714fea0d2dcc9309a81c851d490338cbee5b86df893c75d05f470d6d97b93c55253503abd76dd6c711e2de1d11248b5a761abc190d0f249223ae26f70dfa6653450494e99dfced2b16b6c96972e84ca9f5493d4e9b26f70dfb638476771dc40871da4b8fdc6c14ee6465748a1481896c772a057fc9)
(br 171
(pk 8 19 0x73874a7116b462dee3913e9bc485bca08fdf242252ff7df9e2b492defa9b1d42b5fd4f50b76c2e4b092b29354bc09ceff3b4e539abeb6399d2ddaa5a5d94e926aa5ec96e4574919e7bd114b60c8ea90b78c655ae23a6f065aec9749abecadf79705a817291765aac42d1218a486609e3df9b60cc710ce15b1dcee3a0449e53ecc86bf771d9b7f363b8ebfe11fe562eaf7d2d3b)
(br 83
(pk 5 16 0x1b1c6dba975baed7e6c7fb97f7fbe45f2fede0ca04cb61624a9833)
(pk 9 26 0xfbb1d8cc4e857db9cfb39cca5c22922aa6c6bf74875d944e3bedbcf2389f764a79dfefb24c9d83350940d7b7e24beef92ffcf0a3ced5e505e49792ffa74da158cd7fea63e041d6a96dce925a40dce178466c8792489db026daf79e40bb475f50844eed32f290256fd399ca8ae771dd2b65c1de7355d89dea73cbdf9bd4e125bce389c232b43e32811abd7e9762e2dfd8198d5797f81932e7b641f206f79c7c833e90e96f033fb2e33abad9cd9730bfce066b4445af7d2f1bccb73df45ec3a0681fb874f52f2d0bffc17f3c13ddfaba4aa8e7f4815bf385efa726c8904b51f4bffcb8d9a2751868321c9d74b1efa199d262cb307b1cbb57c0cd4d9a2f7dd030ebecd9fe13a6af229d14cf9c450c97bb1c132f7f2ec625eff2d395fe30bb70cd7a9939ea6af266c27fcb8fed8efa066d432fdf122dfb56c926dfebd1d39873cf7a82e5a5fd8f32c3e362d924352e73dfea362125137ea85dab2f71df4b33d4c3a8ec514792d09cb3c085ffe26d5fdb5c73dba6c3622faa06e3833357dd9e17df75ebefb85aed3b8e7171c758ed186f6386f59e320b367b2cadfed715fd9a8adbc7f4f0337af48f7bf3b))))))
(br 160
(br 133
(pk 5 18 0x8b0e3ae79f74ca55b91601ffa155f40c63ce9b16975465109)
(br 157
(br 159
(pk 8 27 0x76bb578db5742dea15f3db97220cb79339e142feec776e066cf218155e5a7f9751b1d5908427b0aefc17312d4bbeed22e79cd2b307b2d8c82a5b363dcfd259735f0eb13fc3cfbb623e140b817fc559e08cf6212fda4fa16dd961690388405a528bd533363b7abe0f25ab3fc9616ab348753d8da7ecbfc47254b816b0addb65c9d16cb2659aac4d552cd374047b35c96be2d8ea589eb78c8cb6f2dd72a25b92d2e360335742cff40d7e7fadc0a449bfbaecff4cd7846166f3ea5bd0b06654312a52228558bba948eb40d83067f42ba6425b992fb97e7522b94cc19b489)
(pk 9 27 0x26cf60cdf74cb1eac28ed21b4cf6b9e5a110f7f88188a8d3212adfe0f1d46db9bf27bd5cf6480419ae47532a31d5191b41eaf7fa58245aafb1e850a9d64884732e12ee75c2fd57d05fbcb3c72ff1e615a75db5c81893b41ecd6f25ab01484bf4c9ff73b2065ba69b703cde769d4bbe92c3326c5e6963c74de3ac7b51fddb1cec266694b8da8edd5791647ab16dda7b5eaddb1d14af8eb50b02daac796db6e8f88e3e41eaf8da2da5b6dda5bfddd5e8e8e4216a8545aff3d8773236846be8e1131e3aaf6395e57cf178ee5da211c88ea163a86fb9affa94602af44a64cb22c96bf151123d2681866c43fcec19b9efb88877ea7ffd0eebc6f65b63ab511a4bf2dab288199d8d20cedcff2895a063bf70ed795e0ce64db442759f71d37a64023b5b9a7638b61da39479b3d8222c9d402b740ddad8f5f4a6e831768e4de99dc9bbb1c1e766c70dbb7eec35609229325e7))
(br 161
(pk 8 27 0xa39ec5c87ba5b62d2fc9ca3998883302cbf2eb7971f4454b9745f44e2d02db2f34cd42db1d6ea3a2abc7b972d2ac1aa4d974ffa3269578757ffa948a8b5cfb97dc5effb4e69efdf72e41eb32664dcf221ed76bd1d73caa2b7fdb8d96dbcca55cd875ebd1fa5b5c60f32d8f4873e4f29b661241a4ca40b1b5e6dbc7ca388b1f6eae8ad616f0dee896c0b50b32ce8da3a88e48366163e0f10b75261995edd173fdf73490d36452e8ec7763b100cda592af168d4da85b1f6c76e83484032e05e5dea1183d32391ee51f6457b6623a8334d9a4de108eb50b79805b6cd3da5375b1d32b761d834283e5d2189d3317eadaec902996cd078e58fa5c2e6f6c73be7)
(br 105
(pk 7 16 0x1e601ee43d1900bfb659a4bf0f1ee99bcc944996af31026e68ff4623a28ae43d583a5d5e6d55213ee4d2e75bb1f745471b3fc5d9d56b90d97ff51914fd895a50a25d7cb6af173cdfea16fb1d9a43a265cb905d79c88d)
(br 95
(pk 8 29 0x1bc52fac5b1cafc7c561e087eee9f5b1c04591895b49f662fa6eec73494a59475b805bb5f188352cde756da8e47af56e1add10bebee34b4f254391645066a3bf19602af4c919431d822953113968fd3efe6d5578b26c757fe119b1c1533033f55b14bcc2332ca256db7d1b076c4236cefb0eca8f737bcd7e57c55e6a453ce07bea8deaff99874330153315519bed8337e49f4faa75c45833692bedd37528a14591dadd197fec7b9)
(pk 8 30 0x15823ea968b63afdf6363beea35e3dc1efb1c2eacd8e97f4b9853ec0eb0acc2b51c02f3b99b165d12324b658a4aebe744ac756f0a257727c96d42de6b0948b2e89bd5f1b1f7fabb1d51973823f4140eaf367639b37e2b3dd6139d48b2e89bce861d7ab46476d900bd40ac7cde0ab4e0740c8477fc597476c24cab5ceaf336395df8ad5f02b2c6f4b6db9d29f4bfd8f2e32cf37fdc8d019fd86dfb63ae5466e897b2ce512922ab02a5c8659b06c383e3b17e2eb937815321190d2e51af0bf4fd8e43028aadd323b3cfee0cd47fe7deec0d938c819c29fe9949a85affd5889ed72c2622e259d42ba25228f5f4adb2fe5d33691e605465889eb311c63b67acd805ae4a692e54832dd3d8b0914f67d988f6e8ff8b9235ee73fd5a5cdd067336c70f))))))
(br 105
(br 133
(pk 2 1 0x289d)
(br 159
(br 175
(pk 8 34 0xe529a8e186f18165ee2da1063ad86e391532fba8d2b23acd8b7ba2bb90b7baa3ae48854927f30b1d434b97e79af92e34151390dbdc2e67ae774f323ce08df8334a5f97fa63f89c0afb0335caec8ae77458fb65e647abe4b1fca8edfe6aeea5dca58469a604e7248348a06851ddb5785ea16af7dd19028cffb2490c2a44764573b0673df8172f12fdbfc0be67989eac0a2ca85b1f51d5e4913cf0a3e45fe4306ed9ec5c92b5b52f323a9ca96a161ecb23adb40875b64cbec5f03cf1cfe5562d91774d65363adb5d91cb916e6542d78db6dd0f1c7b940b6c7614259911fffd41d57efd4643079bb023b10c49fff771ca2af22ec7)
(pk 8 25 0x2047b0d091386e055f60d985cf0d2aa6588ee76514f442b7290b6c8b0dfbd6ed4717feae71fccb150d86b65b1d141a5e4bcccd90f054bc7b25ed8caac04c0a55113325125d950782596151bf457c09440ea16af919e8925fe79895b8d5fbb1c7b3eab3eaddca57ea1335173fe8a2cad557c7b2b744bf4cc3d9629691642aaaffad93061a4be7ba23d95dc8b44caff1edeae52f0921e259ecac5640f7d00b6386daa65b65d1249476c06654a5ceb09257645518a448f66939d6ea3bf10c89f764e8ed8a467f3c24b4561348f6230fca97445900bfd6e935fae5ca49f5579fe220a348d224ad2d291903d96172fcbc011a6903433e8cb9d))
(pk 9 29 0x16efc206d2e55d8889069558a8f67288fa92db6c79d0163aa4e21e09510b08eefdb67c86d8f28ab970bb6224365118f10878c97e25e26d0199df3c622b4a1d3dea82469568cb2cc7849147b3be3a967fe34875ff2e1196c0a3b248e5dae52e83e2ab90ac8e4e877fec7994ff0f6dbed86ac343cdf9ec67815cfe9126ec3dcea34a9138b38755bee067021a8189dce659c73b4296ebfff0ebfcaba47971c0a1190d325340c74f62d8931d7a3e75c763e3b5db8bfcbb85f50162affe7b11a493331962a18cd95bfc35cf7a915cf7e0c97e6d74ec9780cdcf2b15bfc0f2a391756c978cf658937e099994433d5cb89e56fb5db9d331758115e0c2bd94a1d6a76e979fd023f46275240e27089250ce7d7c279aa152528926d0d895f77636c74bc35a0c867c89c76510922b8abe553318f39a47baf)))
(br 175
(br 90
(pk 9 29 0x7debc0a092fc93affaaf8b2119f2396fc1f1b4a41bf7567d83eb750b1db67170ebe705da7df88af8294ba1d8b9e35e1156d4030b76bdcf6a2123d6e35fb92975aa8292fb85206a26c72886b95f75bee9f5caaf9b069156ba25c9d0ee5ca41ae5bd15849cb9ef36a69c992b0ed540efe728894bcd6e4a9373fa42bf95b1d9e3cc99376efba65d2850cf56ba0bb8924ba9913b63bed0308c0ab97491252f0255e0f3791eb8e0ac21702846397d972afa4ba5c43f9d9450a5d5fe327d95f0435b611bcc1e510bcecfa1f74571ac257a3c72053ee322e60de807d7df996a452245d60f32d0300d7b044e8c9f6241f08c0a443576efc05ee9b7b24b63c7211916052195088bc596eb955f63d5a392b289f2ed07cb82efb23c38c5425da0508c723b4bb6d282ebae2e9812049708972163c0b884642deb5937836a5d0a531acf03446b380b7925ce979c529c5458309351f7dd49af3749c72a7)
(br 133
(pk 5 16 0x38af49efa0f22c356e2769ba57e8cbfd46fb29)
(pk 9 26 0x3e9bd8f56a0676158f3ba8ca4d03fbaa3923c99e515f99ed2b43c42dcf10477283db248332ebd29166b21ddc9e4940cc3c8f32c3b8ca98d5cf5bfdcbb37b4881fdc4787df8af9907bee44bf23294d43a9e7b57fa996537df2336ef334b0679bfcd2dd7df2991e8a45a0625a39fff67f9d84474a24589cf269c3eaf56585ea4a65e9899f5197f67aab6168c91681b4c7654457f83ef31a55a8e81299ea45f67da190a69fd76c439b60da63c83e59a32ff4db6df4a6553c454290eeca38f247ab2bd9679d1a32ff26fe86a8722cf545bf1611a4932aecde3ab740d37f730b298afee6588a8e973ee54942a237d96fa6112bfd6327aa185f2e7ffba9ea8a22f9892ff19e8ce1adf063c92dff3cbb1f2b6fbe3dcbb118ec3a1da7fd047a62656cfb76547dcc94df476cb0a274b9e539ff4d3a96f77dafdba1df5798924756199fe976d89e7532c7dcab9379e546271dec7822507b22d49938e713bb91ecc79d4b92fa9036912febca6e9e5c73fe8e2f91685058a5ffb1c3a22e5b702f9d877a756c3297d877ea2281b55c4943bbb0cc359066bd6a167d5033b29698692b5486277483eff11a30ec53bb40fef7f)))
(pk 8 33 0x365febd465f7c448627d79a95fb0884a205a57dd24a4de1a07892d3dadb124a2d9297999624ea8683df788d2540667fdcbcccb02ca52ba5ca225febc119087189d7186bb5c4ea0de9e927b0f6566cb4df9f45fd5a492c02f31d6db29728ea36259740b6387d4f5d9a6e40c3eafb94d02d8eb0833087e9d4b94516c55035da895f831274c57c0c45ce0cdca52a16b77989060145e78b6fa693d515965cd1cb0ab16401c84a8f656810a949f765e77eb71777ed25c8667d051bd4c9b5103ca2cb1b373fe5fd8453d8e9432fe925ea6467fe1bb622b4d5e1aff60c199a4492bacbc1037e9a44e520f79ab445b1d7edb408f78f1c5bc6949465e6d9296db63a0496fa977dce4a7))))))
(br 155
(br 158
(br 104
(pk 8 20 0x73937a66610ea7de7db310d15fd93b5e79b64865d047e4a65ab4c5550aae614831cfb7cb27dcb350d416613e4b45795168779c72e5f44faf3744f9d9c4bd7928e4f904fdff396316a90bcd7482691c832ad03bfce7893a58ba23f7988c39411f9ab1e1086d07ce8a8be3acaabff4d2e1df314f96593963a7dd51a7fbb6f34b9f40411cf990705924be24139f8f6e9a75f4bb95ce1d5543a0e4a1c9b4fb9a6ad5c63c439012ae36804687403b6092aa2d410d1546d118bd9b738487495e6272d09f198aa1c928874c4b87c6aae6330d7fa5c43045dfb9517)
(pk 8 23 0x51b8a288b24230d4111cd74f2e946248b3ffee51969ef9998351e981228ca62e5afb825375e4dfa95e5536c021ae3cb04c295a228a3cc4d5ce5b4eae18f3f78059a11b852e2679fea2a62fa0339733155c6e555972daa6c9b5a75e36ebd298a746c7d5f7875935a2be5db2cc23ae5888d1f801f79c98845f49f666d7039748f64ba222c66e10b8a88c270076425aa625a0155700f57ee114ac1e73ee4993bde0107dfe7dc067dca8bad261abc481b3f5739d897a1de766e99f731c915b5ef79298b4d93c4e72d15f9b3305775ae2caf435a6aa869a388bd22ae701c5d3611129984f125a2338a64358cc0f915efab5))
(br 166
(br 153
(pk 7 23 0x13eae3f7d0a6aff9eb7194cf5213566cf90ffad03e258c47fad79a69e3671245c2c97b73d4348ab7352b7741303623ff54ad1bef0d5af616c985073de862f449135d0ab71129ba2c922d03693cc42e59b1c8f64cbadc9784ff0d2bd1eb7351cb9e6f710de333755e57d7ce8d6b1f40cde01710b95a3f5eeb803cb06de2d51b273cd5ee8845a4de390d1aabef5fff7)
(br 160
(pk 7 20 0x72c5d8f3957d2e2dd3fe8b4248a6c7225c6b44db6282289b41939ea38f77ddbaf34cc6d153a096db96e957988d3a2699b38a8bc0d8374826bc22fa4a9e5ebf2a397ad9cbbef5b91406fde8a74f3da673feeaf15d43b04071842a34244a4509e10ac0ffc840291057ee2e0141169a557097486b968c82cf30d8b5041f7448a05b558f4babe011b71f)
(br 104
(pk 8 25 0x71e909fbec7c02d540c86c2430b1f270add393f441b5aa019665574e0123ce5e2e71b1faf84fbd82382049e58ce35e1b2bfaa9f20de5b1f03e02def847df12542a35bd41530be0f92654b4276a84d0e04f118ca876f42b8f86dd11551609f0ca64798c8b18787410baf4a84e0eaffb9aed3f70399e15d32611a70b1af0b0e47b94abde916790accc23da7f7c919f5e0afde4c47dc6621528c138968a679147f9ed39937a266ce7804d5e22157c74c3af63e4a3f8a6540e4b547c53d391e23a6d7ff)
(pk 9 27 0xd9c0b02f5f1a0833909feee892b96396575db4d8ff452cc454792e4bf9d79cb25ab9575d3266c825a5b82e2164b9ec6241ce931888beb8d056ee13489cbdf564846325536c74ba9b093480b99826bcc41a39d3116dc174ac93fcb42f9a4512772c02506d6427ff0fd375e4a2dfb8011fb95ef22b549c1f34abc85e9357199fe5a4bead42705ffbb68faac955229f22710a32af319cb0b9553c91de6139d5c69716a0ab7a21a12deab93d865323cd5c38699e2259bffee34ae8b4242709af0ffc36daf18e8b757639fe2d03a2cbc76ec51af863183a28c62d7908a127955dae5d27807aab78c8aae97a95068fb9570762a4da6515788dd2d4af93be848b5719287608eb03447ea69cbd22dcb150d5697b69dae9b6306fd46bef72928eb147e4bfaa648464ae55c6826f450e9aad774637dd8f1))))
(br 170
(pk 9 32 0x317afdc8a6ef17aba2f8da6d740c40debbad32189c73a73e4f7d5cfa575709298cc8e3babfba20c8e50355cfe37a58dfb6ad027b7abe5139afee5dd250e34b92d9a1b991cab4da1393c94e9c237cdf3c40e6f2412997d3ef57628abee87dc46b92af809c4c322fa9330338954470089472cd73b675d4633f258f55d19bd38496279033a465bcf964b9fca4c91cdd0cb673f38a65924ac39c4aa5a2e78e4991a627c803f420d8f06668813f75bc1ae38a27f082ec5f1cc9cb36cd374055a4a33775c21851956ba27edb26ce937921ff3cab86864eb0fc6b92da6db7d71fb92b34348a39316a31969ae8f2bc485b3301c6b32e2e7fbc15fb9ab49ae3bc255cd4d2122ba8af48d225f126fdf7f18d7f27e4932e627f2a334711427fbfe17baf3649c86e905b865efb0b69c4e6a88708c75d2d303b242de7265922d81bfdaee1120aac0c5c094fd56913c13c0c4fa81712ff3a5551bc16d46909bf9aa27117ffa2093a3aacc2ad1fdce7e0da1a6ad9dcabc6e888c3f511beb4d5db669286c96ff3139955ab91)
(br 80
(pk 3 5 0x105667e0c85deaff)
(br 178
(pk 9 24 0x3c95e63e25933640f9e070be8c5a8cf2bde6361c6b6e7ac2919d9c3517d78d1963e2f0cb0ffc35535e89e4cbaf7b64c6e71cda148f07ed48f0831d7743f2d5186bfc7503fb82d139742fcaaf27855bd7d6495ed4c6e90afdc3fe7bde15632abf3813ffcd3a76ee72dc49df1545eaf40c3557730a8243e10b9c2faa0af3b4e15d5819aaca0ff9d20c0af39a781af1b1f3ac96fb947d471a0b5d2173a4b51d9a6561e1c57f3de8e7befb3b534cd5055a1713f443e4fdd3570eb25050374b1f7dcf3fe411fba56ed335250704e422551744d34b74920dce7ddffae6e8eb9317824439c23417abb99117a5586a30b55fcae719378fa32c3a1788af34f88af3974d5e95b97ac608c24888c89f9dba5d4d88e0ca0a8c7f920c7464f92f62262531398c47288ad7fddae0bd5cfa3a38f3d7fbc3afa98a314e8ff54638f7dbd8068cb1f18f25f7fce263209fde3057fc5a6282c93fc5dce7fabd1912abb9ec7)
(br 171
(pk 0 0 0x0)
(br 160
(pk 6 19 0x1b413252c6a8cbae740c8481954a3978c91a758a390988b5ce516ed7c1b31c78dd258d010374757b54552cc2ec573c9e191f71ae71540b16542ccb311792c027536e8b1f7d)
(pk 9 32 0x4644a4cc907585fc7c12235e31a696cabff55a83ba1507799b1cfc1d6bcaf02fce070233dd241854e823369455bb1cf3334dadde12bc1b407cca25905c03a6363efce5e63ed4f79578989c23ac0ce2624cabf031d4758c739ce98602e789fea29b5e517a14aaaf181ca23f7d75485920d42c593e55a1d7a61d6550680abfba4b9d1830bf1f3728e4c5940d3a9463bca19082558640daa5102af19aac227b55610f84edff4c7c1661ff987b22e9fcc3f52f74c2f413d606c46aae2bc97d569b347282b098994681737816d91aff74bcccaab8e4a2d37288dbb5f12e35aa7e443a6a3f1d46a510088c5e625198c1b32aff1a38127417542f3944df5e4b9ca0808cebcca3951fe8268c9722f59b0dd1a8332206de6506d072eb9e6baa44dd6c7798bd03010462f1d503e54da587e4b7a8b2630baaec7cde65238af17de9caa39d240c498bcdbc5ebd98a30b551471b00a795fcee17c63506875a3bcca397cc9a4da0dc90dd4fe22f4b8e52c819d17a34121b6f65c56ebbd4e8347785f19134c72d973cdb9f7f0eb0357f01c065c5506a7b9f5f04237e97ac56a2ff2fca4292fccdde708589ce5e9bb7))))))))
(br 151
(br 188
(pk 8 25 0x292224b75d15402e56b22da51f08363304ef6fb22ca6850f73aec92d511548fca2271962e0c9fe64a966112319f0fc25bc0b2e46d24b74de11e71bf94ba9f2a5ca503c94bf225369c0f13b78169f071ea241eff1f9ff92e74f0da34b7bff64cd367953ff605c3c9207b576afe35e563327cfc0f4f08b4847ec6f960da73dfb2422ba116f1be7c0f249f9f68cafcd2550c7911201b6412de058da9f2e95e5add06b41b0d1e79423394058f9959a2106c3cc5da4a731cadd47f36c7)
(br 170
(br 95
(pk 8 20 0x1ea557567dc24f839249f2a7998df681cc9d37622b7c0d869f0e3116981ce61715e78bdf32f5be6633c9e6f1509de40e5365c08a9e430bec36dd2079e7303a8e13cf94c1613cd53feae163c0ee97deb899ff7ab75c227a306efdce05dd3037f93dc2c1e48bbe9708df7e9f384a7249253690ded574878be67b5c0ea31d3878503f4e078d9e7ca5c93987f7dc251ff83623ea6abd5d33f19)
(pk 9 32 0x9f11649ca6ab79cd477f8f7b99bfcc739f0e60e1e4cb1408dfba31296c9abe7728a79fdd031b40b2d124a6899e3ad3643cd37b941b4de67f4871fbc36dd1161b5c55924650af7a6d32e517319378bef7e8361b5eb40021f039a66cdb0d332e724842c81a3369cde749101e3f8cee9925459eac85f2adf8365feea07ee5e8ab5d869b70a658cd46d94cdef052e49940eedaec315628572436465afcf4d82bd244c9e57dc46465ba0fb0c550a37fdc8cfbd368133c0a99a65961299a0ed30a8e30ad686cde81dfa8d361befdcbef33d92054cd322e74a798659da6d4f363e73ee17cc329aedae0535315fceb5c92ba5034cf9c4ea384fca4660437bd5fef8d3e650a9ffb1ce8108db2226302f99a86bcff6bb00ff73273ccc03f9afc38fb42bca465894dead7649027daeeb5ea73204f7d69ac0ccf3ec14f559dae7adf83e2ac9e92b5ae59c0ec90bdfc6a465f7bf4915bd256b7896920f07db39f8cb17ffbf30a87b24d7e917ffb056d1f197a63f07c9c99354f56bd2fba0635d71bf24e973695d))
(pk 8 31 0x85cd7234a480434d50f15b96e944ca1a010dbe349916fbbdef5298aab742c641cb6468aa632916d6da438ea05f99adbca6b3c4de1ca540a59b35a3ac2e44925474105d3cd2fb8fd2c552e7cd8f37b63b94caed4f92b8ab4c75f22b9c1cff54112bb5c9759234c0c5cfff331bde59df73fe32431020b29fb0493f9c27c098c8abb79beefc27e48964ff5299abfef7bee59fef9f638cb9ad0d342bcc46d54859a9757e69fbc9eff7abedcf34a8f029f232e663e9378537ec7995daa3a7db6ff34a5069fb1)))
(br 85
(pk 6 22 0x353f1551aab45eaa97b1b41f81f2dda5b6d932d59708c4422756e17b16f15009cc6f428a8bd24273539dc87f02e1)
(br 159
(pk 9 30 0x16cd8e1adb6a8da99a5c36fb8859209697bc95cc2573ff1a78455034d2e64a6f71c0386379cf5dc44f7f9f82572319f98becdea4b93ec5d261b744a4690d254996d32e631db2e78bfce27e2aaee061f82efb731cd89148cff944e71a3fdcc733a6bf397303188d3fcb4bf016e7332dc67ed9677fb5cfc5c8ba939ff6241213f6c5a1061b22240a6db4bedcca609f500c5c90c0cd8ec63caeedc5fbfee47be8a363ae44f3903e239c88d2e664552a0246b124a5c6d009ffb25cf107949aaca091b1fad108499adf1c3e5cd2fd4f82a61b112092770bef9670392824172bf62a812c6ecf55fbe9c38ccc632038979d3c5f9080ea5033f2eda4030205b21db40c480712511ae39bd729f05f0bb4c4c080496b47af1def311d1b1d02d96db0d88d95c8d5b205b622b95238dca556f39f5a4e2c629fb08c55fe012f)
(br 105
(pk 5 15 0x1f5cb71c36768a7cddb5e65fae583c921b3eb78a5c78c9f9f6dce2e5adc5ce3722afb)
(br 119
(pk 7 30 0x1252db624ad717976d7d531afc44b62bfab8cd9ab730cbc8c8909e0629857ddbc6f490bd94bf97149d05ee5ea81d7f08df740f884ce1b7a6d6e09d178e23afe11a7845031a0ddb14b125895d117b99f84287cea8b7f5149e81b79ccfc7434fac5c2fbcf8bf89206df7281)
(pk 9 33 0x1b6c7be99572466be72c0e8c9a9b1fee9f2935605c711cc67031b2b6ed294fb8fc26cb99f9aa6db9ae503ff032963579f895a74f31792e5cdb71799a832ed2937b1e652d92d6e9f5c871b8e391d03abe970f3966a96d8bb4ca6f3ff74d91cd888eb8ca2afb1ed51167d326df28c7f6e0481524fd68a7966c9f2ad4f879f84573b9396216e58357cd402e5a06e16df3f1088dd1d65eb96c98df7ce7ca7cd9817a8d0c46302b9e71d2350373816e58053699b547ee672febd7cc991bf79d76f7e16d8e52e59bc2eed4fae4fb434dabe3ed86e5f3f139cc9ff2d98ce53f3e53fa6f540cd5e651118455b6dabe99bd5b1c236ebeae41f6e58f3f149093f45198d7550688fd241e1c61a6550b13b6d3ee96c740d694bcc482306ae5cc9281b95c40b40893cb2500949bd2cade387169ab5fe45398c91293cb2e40b7bcb9ff2f1af6823d8ef504cfb118f3cbd6f0a5886849f85fc7bf86cc9195cb0bb14cdf640aaa732d9f52496015fe5c40d6a321a55402730b96d72398486fd08d2ef37d81a1700c9265716271b972a6d2e81b840252ed79bd5025e76dfc2fd50232f6f4cc49e586ced79c40f79addcab92d90d263a217f9795))))))))))),
(br 145
(br 119
(br 141
(br 158
(pk 5 19 0x6b56599965d04c48f7569677d4cb0dead55e93cdb0729beefb)
(br 101
(pk 6 23 0x9e227e995c8af16c19dc23446f4b3113b3c0d313f2cc4e993bae90c09a612a59dbdd7ad6017d1553e41f5)
(br 114
(pk 5 14 0x3c93f8b16acd5db4f83e5db1219bcb5f4eed70915)
(br 69
(pk 6 23 0x3955d80f2166aaaa1b27bbd7ab96181f5b61624b2c77b18973382c58b675b2fa6512cd5567e5d)
(br 91
(pk 6 27 0x6584af7d26532886a8c1f12cdef5dec4c220e9915eb93c0301f8914b61b1d1596c44767e098b9707b8999672b8ab378d6c5724d0db160193c7524c6fac3)
(pk 9 36 0x29778170522b751969665308ddadc4c9b77944b3a646b0efd52d07298cf4f4b16e5a0203eb83f5dab0b814cb6b8f77c64d176d65a242845c759bd467e741137899387f5a00ad857b6c796c426f51ae8076f0f90d7a2b0d96719d6e6f28d6f0c01ce5566f2d06f0c9eef26b4c1f6169330b0acb41f37b5911ae64c3276b86b61ab25b55260fb5d32022595892eeb456b65d21af788bbc183e59adc0ad7289964309d0a5983915dc1695915325305c9c749965b5a8c65895e90cba59cf956b101d77e61f8cf3896b5cb8ba04d88cf976f70096d7b06e41d04c8e22c363cee051de4e650707c86bd2e986b6f35ca673e2b26a7fe82d60d8593d758baf2fa71c3229f00b5c8a535b904490d7a772d80c4f359c44c233efa1a5307c97432e8e89c3f7756af4025bc59c41fab35b8ab492657787f8b21a5df4aa1867e3a37becccb4c5e64b21ae57a97116b9dd8c561ee2db898b06226f0b974f2657d56cd32c1bdb04ffa362c9df66a4c87ab86155f5671be5c757249f5))))))
(br 153
(br 106
(pk 7 21 0x36af8802c772752b1b4b370bb957613ae48a1aa45e3bb5188a4c8a37490754b791bdc7bc13121a78771199973ec4e4f1ca85e6436ceb82ee21b95b689146b5cfc279fa0890d7b957f43725c6e013cab7d7313df67ce505ca3eeb4db2973e47222452b1b8d63cc4e13ea85a63741284b24e97111c98cf8e205273e4057d014b91843c7)
(br 75
(pk 2 2 0x624efb)
(br 114
(pk 7 30 0x26b8e5b0dfb19e253ed50f75336bc6d52aa1a9a2cb1e971b5472dab26dac2b1b8b7289be2363594f593ef1c3f9f1ae7ee39253eb3bccbc61a3ac44f963d42f34f934e66e6a8deb4fa56c40fd9ea5ae555bdc0ac83217ec731c64329b8ef32ce9f5698890fc6e62e50da8ca6ad09da2d46b5984f23)
(pk 9 31 0x2abbc6b0ab8dc297310b97781c6ab50b5414500ed6dc3569d0bcd5a394bb8414c7d19043e08eb8cf3bcbeb8c2305dc50b5c91a742c91fd718e492d76f770a186591fb158ac5f5681da9aac46beac9ae301e0bee7ac4d9a5da2cb9158fdf6d76a33f25719254622cd1761a9662935195561b5d2f054c09fdbc9f7f7ce19934ca6c5bef9169942b55c22a9156e5662cb8d2cad42971725ca29de262b1cb554c692f8cc4b9912d723625fdf6a6ebd068dccf9993eb3a462da4622d32281d26c584b7c9143920dcab0de4c1bca25b5b641c9beab16fa0d615aaab284d34b4199b5ca4dd5cc37419f014533f838179f25c8c590b3520216b0a08e42ead0280a6e4dd1b5c88993851bbc07ad5ba4c52457189b0c8b5e986d5f611791df9ad71cd23273ed673b8c7efa6448171a589b166e970d96704c3ed404d4d6e6ff6cd48c8b3ca65aebb2cd86435e9f73311097d63))))
(br 159
(br 106
(pk 7 27 0x15f1da23f2d10bada8474c52e37155c60b9581f27521080c1727d48dfcc27db387a261828a5bc171864ea4031b9f1828aa852e1fa5f6cf42a05e38b6174b0ac9efbe2ca8cc2ebf156d99c6cd375e171fec1bb90590a919f1d51c756d8b4f20ac89fa78565c22db4b2ce4f80844dc2b9ae62849f177325c8c39a595a487e13a981)
(br 121
(pk 8 27 0x95a527ebf66ab5eb8e1b5c942e69215a92b948c4c5527f448a745723faf4b3a464f159f2f61ccfca233bcd723fb4c8a53210e696b91ea46c522b0b6f1584b56899f93c490bc44f5b2fd8d3225ae5c48b2e5cca0d42fbe6f271ab760a33c54de631ac9cb3af5c5324f2d9dff615899b9b63fa307e9f8613f0c212939ae5f60d128f09240a019144e13898f50291826d69f2d)
(br 103
(br 146
(pk 8 27 0x155408686cb60d730e6906133ca48344356e1b79b8e6222584fca5f61fb8526c1adc47dac941b8e59eb978c7535eb3f1d72fd62e7d65a962c22632cfc34b471f03f133cbccc5aee39614831ee3d4be88b61a278a9d21158fc5a521ff0bedae1acddb35c26db69bee1221c912c67a91cc68a4e6677d625ad174502cd1d0ff24c92915087dbd51584d026ea1a1cc4188e4f2b2f96c74043160c4cb4425027deb877859257722f7c171ee542572fb19e12cb2ce2d97)
(pk 9 28 0x35ec209277eb0f7dee00d6888cf77b06021d2558967f360077434f41c67908619f84ec21bb44130d5180faebd2480fc24d9b8a8ab9208fab1faaa2be9656130d1d6d101c85db474ac17d07c4579a11212833cbb86ed50d2b2833b8840710e36f998bec071de856ceee2106cb4f26279ed9b47ec67ab36c04b459ab604e48dde6018eb00becc492b8ee451f2442fb1fc0a5c6b9dcaa8b7880eac92f309884bb8102f5f1b90d204aa1b76c1ab624a2332b3f05c6d5c8853d62da31d8d17df6f7154ac9c56c555689ee6b21644c7717f5c4277ae444ac13db7dc67968fe4b4541cf8c9776218f565d48b092c7ba589638d8a2a9551d6d5dd17798163a5b2ce6adc94968811ebe50dc86bee6f685da22e2b212cedb67cb08fcea258fd6179888ce3a525a25ba3b34e11fae5963ec273e3a7de5c0464cf8235b2e4042e7911d71996a38cecd1d71f3ec679fed8b4524b93773))
(br 98
(pk 4 10 0xe177aaaa4b47be2a8a806fb6bbee13)
(br 114
(pk 5 17 0xf23fc54b9d72b7b61b6dc72ee7de62a6abc46ead1e9dd23)
(br 82
(pk 5 21 0xc194d9e2748c1f711ef806e1155aa933b8dc7ad740b4c0e2aa3)
(br 86
(pk 6 22 0xc45a312a25dc6171d495d651629e49e4569815cd2e5b090b4fc1304c7a96973ca64c54beb4d86f2609c30c7776b8effb)
(br 84
(pk 7 27 0xd6258a89c24aca0c7f316987f64bbcc90b828962ab7b8152407379f85c93a9310b9b7f7d5a491bcfeec249505696f33fdd8142523e11304ad8266e156b85c7ad31bcb8c18aad6c2d3f7677dde31caa8462f9e40ac57d63df69806c92788ed72d84bb93746649bd3e011b8abf6c3)
(pk 9 28 0x5d9ce6f06494f5c8d60a9eb2d1ada68a1155fdf05adf2e0755b5bb8d6d3b8c6b1fea92e3ab64d9663a453ba90796f523cfd891bd85915c5b447b86ad16e8c2ea658380a17c5aa49c16f15cbecdc259acbd8985ccf04d667de165b04c49e58792648b6462b0ac97a74d8387e7f616039387e0a2936807a348c6e96391622c5a331cc3ec90b4bb3f48cb3b0b6ba829c196a462956241dd85a7e628a41e178987f7ce148c48a5dc0fd68bd9c23f4fb7b45384cb69c1c77e146b13b8a8d721af8d0a2f8db9b526380ebb48c14fbe3f9488cfbe53aa7df01cfe27709167717c058500e65a16ef7b05ca47b8af7ba144b35cc522967ab47a3709e46cd090f8984e9e2ec8b2d0b49d4652771bfdbbc3f0b52cc4031b9ddc45bc3990cf5ef8488a0efbe03ea9552917507d462396c9ec3d70d7bacd311392437051cf246d09c8ac92ce45a97d96dc76193caa708aa9189dde2664cfbecc4ee7f2dd7c60a62fb288964ed670f140a4cf2127dab0f7f4c053d1e56c628a64eb80622f0c566e1da3088bab4d920e4f4c95)))))))))
(br 180
(br 146
(pk 8 39 0x34ef06fdf97008b6bcd424d289bc9ec90991924d497560cf225ad5379ab14281c2d45aec49bf1df7ae16b9924ec781a9777871beb5d6bd2cdc2276996d5a52075db5cc424d57fb66aa4649772fcc6046ffb0de6a2d97408aa45807ee1dec5ae65db39357ae124b254cfbdb836961be5c7b82d23237d92f42bd5b94bee7dbb9f750df925b6e6716da06660d13cbacb0ba21c9ec7848446ab5c24d88b9b6769dbdc0ebd09ab2287a9b850f5688221c6ac03ab65968190d1e8fe1c659c0ec96d944b37124bbc6f7fb9f6cf099df425fac2db7084659c24ef16ab5f673b8c7db55f86b10cb10d092434c5c26556a9068ef2d5c7331f69e2ceee136f3f)
(br 160
(pk 8 35 0x35765d27b5c4e2ac97dc2502068df96884d37409fbec375b08e297fb38b0badcd30671e23b7499d0b2daf1a8e5a26f3f043969b3024f6689c0b04ca8f7215022a05b56d13fdb543517faac777443dd36849993444ba59c75156a96cdef30d213eefa0240fa8ef8b63ab77ea15b39bd8f088d1650372071fd4081cde922b5f9963779b5542fb2e09c7e3f9ebc211d508ae9eb7a5fbb847ec5cee920d7af51a02f7eeff7562ffee033e05b9f0e7774eac63a5c0a777d8a9f48834fcb96f19c920166b25de40beb14ef79a7d4b6cf53bc44f5970b2573e66f080af527d14a85524e15d1dedb69e4bef230ee9a6f6b69def54f80502b94b)
(br 155
(pk 0 0 0x0)
(br 169
(pk 5 21 0xe256b9098e48a2a0dfbe6e16eab5c2e3f729bca4016b1c4262d5b69f)
(pk 9 29 0x49e496caa94c4ed31fc1c5a1e82ae337574bffb0b71e5f9531f337dcdc6b83b25f72294ca2779f81b92270bb34ac884fea33d4802b92db1612b8d9afb7ddeae526b78a76c50ab64ae356846fb88bd5b69204eac7ac59961710b1edb71e11ffd01c6efbc087efb5849a7e35c6bee476689daa11e042382c774ff11ae7e815d0f7630b52c6f76cead7abef9fad8232d92c36ca33ee55b6cb3810eac5d8102b241cfb56f981c6cb524db1654022f184623ae5025d56391f81cef2e7d571b24392d1b4a45696db490fd8b0d6f34e266baafc7befbfba2c98cef5b892577277c006acb46ce23455f6229df0d8c71646fa309c922aaeb3bcc7a75cfa821cfd7a1384f2462cb49b133382d4d86c7f2d8da566364a2a4c89eaa381037725c67f04c1c442349bb8192280e39b13c5af5e62208cea1a08ee4459f1f589af5b3808ef3d164616a10d6a89d6e26c66ead86d4c5315447dc2d556beda0c0d8e318ddd7aa156b541ab7d06058a73e3f40c28a64470ab0ded10ee369f1d63f9b038e14b4fb00aeb1693fdcdda856097aa65faad7d975920991c11a49babe12210b4fca424a98424ed55f8b5eaa35cc087eb66f6a2aa8b27b1)))))
(br 163
(pk 8 25 0xb6fb56bee2de2fa269fc38ce3f63bc8e69b5588a7422c8972e39046676a7d2a9c4ef4c867131fc1c328d80e965548a5309ed116d58adbf18c2f84c8ed536d1d7885ab6c917ba77e328751bf697046676a2eafd2ec7b848b5e9dd327964e1e2c0d11c4ca6565986cba5b6486d1e2d4ac2326a7c8bfb8732e4b3c9de0d077a8870194b490d5950a2d25a8dea56a48cf0231efa5b3304cd5e2de64bee33b4e59b84c598b2d1a4b73)
(br 179
(br 114
(pk 8 23 0x9918b3faa63eafb9b1ee1bf6ea845ac7843eda39bc9bc365082e9ed6525b19fb6b670c2d65242cfa8e1b729f7b61ff0cbf622d21072a524731a9dcdec51a229969c5a79c58cf352acdda6c255ad647f27943f69916ef737ba30cf227d9fd76d33b974c180d864f154d679530a7b44db5cc365b63ca55a671a9b6345a34f6dca5d279151d5a6b19d94db4fb4cc34f6314cca106bd81)
(br 105
(pk 8 30 0x23832831a7db629e5264ba319e7f0fe492aa63766f28f7b806e12ec45a349fa8d58ca410fea227f961da0cd51749a153ec5a58e4939941e1821c4cc36300c6daec0328309fdf6ea58e73ab37e2930b67cc82edeefaa131806934ca58ee1121cfd4a57417e2e3d50ac29bbb2ff4cc48a04a5bddacd3242efc25c2c18f5f4a67acab25b35a78733527a6fef8884989bcc6e16194976dc6984efdb211a290b33cc6b0b84a4de5d070fedee525ec96c2c519fdf0701da8a58c9f35a29f7edcbfe10b29eef1b6d61cc8ef6972909a0424c6a308dbbd7ec1094ed8cefb093780e1ab77306adb161de0f3e03f2892034084cd733)
(pk 8 24 0xd7ba778be457dadcdd1cc617713f0c4d09a04ce10b18dd46c1739fa85f33d26bd3ca1467b9467afcd45c4c5f89b6d22d335e9e75914bbc51d9e8ad90d74c8a52c423865fb18db17409e447f5258e033858677bb8ce33c8914c546b71731b64032f7cb440e9e2fd3ccf5d2ed7eb7229898d86bd3bcbabd89ed35e9154622d900caaab4c4c6f52e90ea8c6526b320ccfd535666810911531f7ddc73f529994c4d70198c8a5ecba67b7b9de1147f2f88ada2a6338d4cf39bbdaefb1de244b937a85f37b51b3c7f5fbeda69362806239de444c678d9efc77112ea14bdf6cb9b590933cc6a303bec5cf55b298fe5ed3c678731362d5a38da0c9ede344999)))
(br 187
(pk 7 26 0x73c59886daa5322b68b0c4c2d4c596c5c8adcb38d6f4679ae4b7b85aef5185a16b5fa7dc75b156ea3113161b0b00c8a2a85d763df7d967771ab185ba35b98e6616838d6db0388ec798994671693473fa33d4898275a398c32d72b550ab6ad2935f5)
(br 106
(pk 4 8 0x1117d535709484c9273)
(pk 9 31 0x4cbf1a5d0b4552894d76a33bd3d320b839b26b619dd7a523b8bd89b772dfdfd700cd7599af6e2cd308970a2d13f844bbb1942783b652e8cbb70fd01a2fe5480ed6fc225994ae85ab38a5924f16bebbf545d195ca85258e5777e17fc4676c839440a3417fa52974cd683ce9ed977f4d56aa32ac9687f1c66b2d119d2ff70d46a5a0e18bae0989b65ebb68ea974d785116a4ef316f2352d2483df8cbdee124b666b8c079928feefa099a616679bf34cb48a09c29759225b535fee2e4d6c844d64560c5a052eb888f54d51772548d4f4242d91653d564bbcd7fa88cc0eb09aea459e52e7f37e52497440a29c9351e427ee355322974c977a646a5a2acb545ad9bf71c23354be9b2d9e0285d336bb68be8b6236f75541aefe4f37ec90294197ebbaab8df710a66dee99ad1de130ba8cdbad7196d407ab235dee9726c273319eb3ab4c68aaab46845b03b88ab74efd4616ae97b4c9a94d925b898ac9de817d5dea8ca33d76cb24a93ef9fc6a96c92ad0d524f1c6c43d0396d4213c17be0e7ac79438bd32f7aa5227b135d52e03b50b6677e16bbc451316cd5f731dee6a85feb186b38fdd0adec42cf3efb444b131f767ed8b45b7308e73fa50c098dc2adfb)))))))))
(br 139
(br 114
(br 101
(br 140
(pk 6 26 0x1f19ac5d7e6210ec7948de34fcfac63682e2fd1c3fa11519cf22d9b9f2f30dc04f3bf87fca7d4d25c7ea17313528257f31a16b43994cf2b64313b94949a368aa85e6addb)
(pk 9 38 0x214554746fc21d32d065a2708b9bcc627bed855945c409d06510e35199677df10ae332cbac45edf7f4cb33e9bf64170527c060951b89bd3d8f6daf7b5d47fab732c5573b066a019673e4425d679f948a87e288fdc54708c8b1fcc780c4fd33a7c856759616c361a5356019967c3ae66cc040a6e37b6cca00ff9b26f108d00dca10994c73e47b8988dd287e1ac7569f1290b6c0323cb32f7efcfbfa62b5b156ccc65c734d9753e59a8ee52886dae6532c2e699e4bdadc63217d4c94cfc56d34fb6ceb8814df422b158dceb67e63785c47668bf2db89fa7988078e06aad286c4a5cfa35ca9f7befe4f874dc9c864f9ffc5a0dae211521bcc25b66f0bb8f5a82713de62db3a9f3365d3d67bd94373290c7f4ba854cd9e0ca43bf4f21fc4f46c7c6519559f8cf7fc114d7a125ebee6beb0489d45461de70e950cd3b7b7e7921a0835065c1d564594467258f42991b454862779bdee62f022145c9a6560c699139a04d4054f293f1a99c8f20951a85fe8733fbf0d43a7922527e2a1d623999cf9e763e218486cca2719dbc737fbcd0528733cbea8d280822c1bcc0ad723cba9ea128c49289c8651955ff1023c4fd02714bc76b))
(br 109
(pk 8 29 0x4e220a05653e627e12c7bd23dca534cab4f59f2d33535a8e94173dcfbc712895cca8ad8cd3bf82fb327eb46bc46b821dff8d870f5a8760d8f9cd053ee302085cd04ad1531fa7027c82fb33ecf95647b9fafe06879e50a106b73557d8f8f7d5adb3127b6632cfc0f256cc84cae2275fd582ec6ee241ae2ad1f35d5906ad799308794c4a853d603f8a3c133e56bf91540f636b203daa397995b0cf95eaddf7d43834f884cf2ec293f6127efefa509af04f96ca7d66414fb6df53ce2bfa0966c4c191e0f20b195658be9fc155121596ea4c78dac9cdae28fa98fef79d32c0847174c47f226f23)
(br 112
(pk 6 27 0x54f1f92bba6dacb347f12acc8b3c876f43b8a99299a64437c2c536786e54371f829bc5ba30065c4e825123d233d)
(br 103
(pk 7 22 0x10269bb81aacc6e2173f1529158acfd28c18b91e5986df47be63290f12f1c25e1ad411207ac2e890da642b75590d1ee6a23e17158ee99aea4b0a52dfe81a269cf879f8ac57b64a0f39194427cb3424ce3c80b8e359f7c9fd329744673f1b454955b04128f3d0e64bc21dfa2b812917d862ab14c66bc13f92ea846a6fe61d27)
(pk 9 40 0xd98fbb371314fab25efe0f12f1c73255ff4da9e4f731a8cccf0283ed468ab47c31e83d98085956604b60b8d55a7b887bed107bff5ac1596ba8cb2b10e71c831975c22736f367ab6832cc46771fbb3378e3159bd28ad83213f3ea912060d5a5cca32eb3024a25735fc1707e998da8a0d89e44966d9c2cbf80cc2c812fedb2d8048b3792fd2ffc73e878e9489014dcfe4c546601bceb423232470586a11a9adb31fca45543034e63963e0132b68f83eab27087b7b3e4955aa37112f1ca26282919e449495215b602be95641e1c67cb54cb0db9c7b87b908439fa643b85843c70e951ce34c602096f1b67e3a3c6c2cc43d6013e59a3dc6d7d15176a51075aeb9ce99616fb422582354348cf41bfd39a0542bf9496691a0815464e1ac9f262d76a9f40843a65b3206b4a5e640a9b0e459e44b8e678c64e5bc8cb307d4237278aae8056a568f)))))
(br 112
(br 155
(pk 6 26 0x2a08bba7b648b6b94df583c2e4d2cca1733a22dfce3050a01375dec7ff8478ef573a8ce30297)
(br 143
(pk 7 28 0x1283c0fc267b88e43fa5afc748b2cd7a452fd361b2cf9ca27083e980ea635a37df0963529f948447e1f88ae52fd0fc1a1b34c94f932c2e7e23cecd29cb81aca2511db4a67cb0e52350fbb1c2708de77296c6d51ae4a56e5060fc11fc9c304a81be769d8f66885e4522afbe394d9bcc445a6a15db947f029349c971fbbc353ff5389af1c60e0ccc8f)
(pk 9 31 0xbfa08fc31173286100a8e69dc80bfdf56a84538127e9b4180627798057f1b20185278dc54ef63f04f36f4bfb081fb4b3bc363f521fa14ef9723c374b861668be1b269ae7f7e2daec3cf32da52086c7e812689a555bae13788420d71b2c759a5b79b9c1b1b8b25b269ad691fc43a410b8343c8aa3afe4df31659a25cb844fcbf4ad3b98508fc1daee16a4f3750847642e3f01f5d9ad53a7cb9d46211fe10e5ed0223ed307279a67e6a1febdfab4ff2a1fbfe6635efcf91556a87d46b9ab9816ad5ca830df886e5dae5cd33bf94976e27f0ff665d8fdfe9411ff4086d1e1fb14b932536c80669b3ca0cbdb1f37ab4420113ae413b51ae99e6aab0ebf60d420184e5ca9c2a5dea0dbb8427e298ecd9b83697115f806e53bf880313827bc63b0a2e54d8978e5dc604bf4a117308a5f37ed5801351c994c411e0b5ebe0eb078945aa410f1f63fc28ab55eb022559a58fc20c75934ef22f1cc18a64085c9fec5f6bb893463266f7a8a23639036ee660bff6cf1abbc53478ef0b9aff89327730dc3bf644237f05173050f1cd28e681bf007344f07f1c355c6b75f94c033797be0525fb509f20f6167e7dcbfd)))
(br 106
(br 95
(br 154
(pk 4 6 0x28cde9625ab52933f4e13f265f4724b81)
(br 194
(pk 7 25 0x28fc29f288567e651a10b2c3f97009f252ad3792f7270bcbcc7a1f86a58db3d25c10e92f04972312c9c82bf856acb117255455e6919e48b2f320690aac4ed5b45d4f25231c7b93d8f6ddc8e98e693e971f878ab2598439aae332da0cb6d5b438d2e827cba27e210083d5a2779ae533b30683c4e8f)
(pk 9 34 0x1a273797f13949bc751cb98fc8f029dc9858f99662650bb68bea46dd1ac0923fad758df862725ce691a0542c54caf34b1a5fdf99307ef20d11d4a2a34c9bc3277c590345c4249cb92ab4a273708584fc9f9964fc87adf6526f821f93e7997aad940239165763ac9a092ecc15b99ba96343c93310d2da8e1739804590ef273e0d4a74824b31a7c75b448323208fc56f29f00aeb9b3e482a3671af4eec325409cf6c82650d6d157c75728e83d7a7722b664a7340dc883e6566f2d8e4134a31da2478a281ad29114e7f4ca2b09929bc6adb44dd561251d6624789c9ef31d6e6fe5fc638e5865b7f99497db29207e9cd963be454b98dca0bab2896ca4c497660d799e4263dd048b0f1ee68fadb328ac68ad2b355bc272c17986f82b93d084272335d729627e463f399d0fcdb22b9a0879864c2042cbf9aea0d4652e50d1d275d669b0c8a6ea5d00d7590cf2ee229cc7528f866548dca9b1ccfe64562b17294b968ba221078e5ca274cab5e6b9d991)))
(pk 9 31 0xb8b93dae7a5f9089eb39aaf26b8297e1e0b9d4c9bcfc6b72ad799777f2fc9c4b2acd1ae5d5eb0cb64b5c88df91442794c8d49c55cc27822fc7e8259d5ad39366c0b8e3989d1e5f9c74f1f9dc8b6b87e5a27340b8eb3b84f25db5db3155fce3c09389ede2b70b1f8281e6a8ffa918d727834e9960a963a7ac053df01706d99280a9fc2c39fd5691eb3a047ee385cf91098a084e5091f3e69e0cf90dc698db61d4b02ccf8b1d8f210b068944b4442577f06f1f2845c370f06134c88b2217300a4ff49fe38bda0c082ec49f0a83cf2ad3759e47fe35d76a323e3697b13b66f8dc20f22814d79187a8f4cacc3d6cca22148c0a860e9b34cc98b302e52d81867c699b720d4b2937b4edb079281756fa812cccb25aacb4d7f3e5724ae61b71c4225c109d0cba02b8e4b3d04c8f079bc87230051bfac5164f25d06d8cb9a33e5c2d34084665a655a56919b81e7f330991db9278dfaf9a17fd7973109c9e6e118c44b0cab2e7cc6ccd13105ae373e3be9ffa0e9df57b33ccadccfa135f9e4ca012b4a3be2792c5cde7e41db208fdfe3ac52e5362647aeb166ee5d1de65b3314691195fe1f8bf1c18e18f7a654bb6f34e69b6ba658aa3164173f81fb))
(br 158
(pk 7 20 0x1d0b3f59833ef94391f147c16befa77cac124f533be656aae7e3498fe07154ba1308fdf91e74af8ad126275a8cb38eca13452be0bb54cafaea9315454eb56d2b5c9149ddc13ddc74638b9e59a4789c6ec7dcc5d01)
(br 155
(pk 8 24 0xd94f9389a7db2c7b5c9fa663c0628789525ac23bb344496e62843d1e15d092dc6ac8852797b2b23cb34cce9672134ccab8c8f0b83dc711fb64b03c1cb3ac35a1b823421ee50db8ead10db8266c93fd2b4ac7222cc92d3eb7619e44e4794c487bb5c1ed935e855652b25555ab0bbcf90495bb6c60b877e2373a7782337d624fb88ef42fac017315bbc9e1210d682543f4ab2c6fe5086998e144c01eba67883402e60bacc9ff327ce2353d6e2794c02634fb5dde0687d84015683d2c177c8e66e9d4516608cd8c1)
(br 101
(pk 9 28 0x71db62a98fd03bcd42ad171de08efc466a7f7509f1f1644585d8ce3ae6d85dc75fc0422fae6210dc6382277d1df73b90887ec6d75f8489c436e3ea789e24467982f04f335a131b662125c18ee3bc8be8fcc6737c9044f3771ce6271fe99a6d7153bce612cb0fcd50a3713a089772c78a0d8d6e7399306d980e414ae398bbccb711f9f2d302f04badeee3b4d4c4f03954050bbb87ed308c1255bcc83fc1276b209a67efa2aad19c4c3c8eea2ec677099fab4e1371833727668963bb062e3f288426ee225b2cc4273f84ecf83b441117cf2ab2134cb997f02634ca59c369d2722336215a110a4b1a3a22652e9dfb31defcdc3bf5cadb17ee694124f358e5a213255595081d32d333cfc289384cc6e56d92f104274ca133ca65985f7d4262272837100ab57e2e0852e6ab)
(br 163
(pk 7 27 0xa779671131aacb68f9f282a13132c05ad109a8a9757e1593aac8d4055b66eea997df07b59261485a8ccfe46a8a35decbb42616cf15559c4b05285f2139f221c016d18279b2c3a0870f1fdf932230a7b370afe4a5a2bf41ad070447eac07ab7701dde6308cf956be8d40aad7d1fc1a25b2d13eb3cf9412e8a9894201413e49cca21533eacf3e14c0a0eb3)
(br 95
(pk 9 29 0xb21ead05c4a662155d33f37b65897e896fe70df932dbad34c82b6450b8fc59e3807564f4d13e4cb4161a65984f2b8d5af360d73b32b47e155253f3a07dcb8e19696f3827e4b314fbeb1e6a073cb34231c9cccb07affb4479c15fc4217cc23667d4b5af905d3e735cbcc514a591e6733a11beb8ebfe0c7d4f336e5b4514299d13c4235b6b966132b35c4f2995663ddd49e215fd5a9f08ff0b665ef9aace173c2ad1523f7eee7d25885724a59de635ad14c12dc45c1eefb4608969f567d99631dd04a2b8d327929b0d6ee262fabf96728371c9c56d94c8f7728eae402650d068ba25a2533e4236cdc4c57f0e9399ead4790a0d4a53568f9aea3df375316cc0fe7d4da9f6b5c70e60205ba2c7d7f0871eee50d85ccad9ae4c5c7346a1e0edea3c2b73273cc5b4b713107b68843914a67c9961782ef)
(pk 8 32 0x4e6ca85b61a0f1b4b3b9846029532c2ee3aac9f24a4fd698dc47e59884c57e82165b62b3a794c91e2709efcb3b5c9fb9009052896bf3bc5586bd49b3559dc10eb3889688718af6445c14c87b5c9f139b21e33871a09345402741de4e59944543daed066aa10e327a640a7250bcc0a94a1db02e1e821677ba267935b6f33cb2c6a277c97e23336fe04c5cfdcc354b02803b442ec6353bd3fc738e4b07afcbd96da617ad15f107)))))))))
(br 143
(br 117
(br 114
(pk 6 19 0x27835298825a7c76d86b4f32c6e7e250f1866e4ed40a53a096f9c9aee7e3be2de69f22c5be114b0d3ef370de9c244862712f1c67995cec43bc98fcdefce3a3c3f5feb94523)
(br 103
(br 159
(pk 7 18 0x54e1c679adf9eab8f0a08731cb0b5d490694559f3173cc25961ef3d63cd29961e043eaee9617990b87541ef338808eb11cd55270e18356c1195d44ad665886b47d62fb4f883e795ea8daf590cd617e4d8359c046422d8833bd2b64361760d9e6a89695e649adae4473706c35b66b6c80ea46e03879553f)
(pk 9 35 0x35494568d03d5baa717983d614a251c909c5166a9b44718b3cf2350388899b836d9712dd7c9b11849aca5ae0948fdf3568cef319a9a608cb6979c624a7b81775423cfaaeda3ad591aa9355d38cc3abae3bcc5e1864d531fe76ea0ef39dea32eb4e23e0caf60d728be49ef6266aa8b0ee2e4712de4db2919c84dd6db0cb64a2c86d265236d0d0deaf3895166d898590c89a426a9e3683085f23179851864f739e4d4c4ad4baa6e6d98948ce59c361a77b2895b6370982e2e98cdb7cebacefb0cf259cd57ba663c4bdb0d8ce62bd619de53fdf18a9d54c22d807c18ee3622338df54d425b25980ea4cb0f3f01edb68c38c75a565b3a8e77294b1cf2623dc8ff333c24453e11b6c6d63c57c6763ccaeec3c5b949a37bf9935b642258652b74b6d7e386a0f21b59376b9e4233596ca6e3021f549e3dc2ba9c9ace35a27f985c0fc5abe67b5cc4a49c72f11c81662d31b4d64d63db601cd))
(pk 9 36 0x1f6b26bacc5522d0a7900b841d8adeec303c0eb5bbc82a701e8f89067c774a02e1c8c6bc8d6738814a3c7045230d9676165b61cfa2af4224ac32ced70d1ac9d8f32d0c4338a9e4c1d257df2277a858f10b8ecf3cd4c1484defac4e60f5c865202b5cde6513f9936f2930ea2a6443a36b146705c2b638e96f44a6dc8dca0d1389d648d5511c43118040fa33328954b5c37860864b7786887052ae4b742c3bd4cf882a60e5d12303a7c1fc54e29b0679e709ddd8f12d309dc74f04f3fcf16c9dc031558723698681d729f292da651e14e74ca0fb7b8e5a6c7b64d5259fc5849b35ac4914a6990d6a90dce03c4d29dc82b61294b88901b4c59c9c5570974059f62c0f33156421dce3686125164670d83f55862e4ee0a451c99e029d2739d7a41e2222a92ada4cdc1724fcedb61f555f51ce76ba84b38ce3df61cdeaf8084647b0b254fb0c26c584b187f0f7e2c8357c0ec5a8586930969b5c430398d8b61b4d2a6434a5a8944708c8f2950848243d2369b13161ee71fbe6ae3301c0603a93543c3df0b222163c5f1541a0f499f24b6d989294b7b8f717da897a61162cd574d53705d9627bbc36993f)))
(br 114
(br 103
(pk 8 26 0x1b009956105e7c24acc623b6d22c4e1ad6578e7c754b5c9f35c126843b64f0d721525b4127b778eb8c974f804bd89c1e4f27d59345636e1359a906eccaf35384a6b5f13addaecd6cb74d63aa38aa3ab9c671df8ff461f1ce4c47d69928baae34ff0b0c56fe4fa4ad4566741371a694256edb5ba561ae7498ea3c63d473e44475f76c0be9b50cf776b36daa175b0858f6a9f2fa62b389e38c1085d5d68b78f86bd16610ac98dcee508f0c2c72cf6d610e335988e52e946b1084295ae7b808d955988f732d484d119b85a1e341bb9b2b6d77382337290695a50ef29b22cd4cd8443c1b97c58426a635e885d3c3290ee964d8a0b93cfc8eb07dbd8d52895d8f7bb8eed594770874cdcd30f9f15b54afe2c1e5217561b7b0c23608d34b6673f)
(pk 9 40 0x128060fab53cc67e2a8dd8652bb13a148647b8e67b5ceebd058f5f4f164f932d42dcaa38ea368f7744c45d421c42cd268cedb09e3fb94575a6b8d698dcdd3accb3e3aa8e2b1b1b6ab7d4d1616ab4c84984f9db159d1f3288d8d1146880a2b2fa1639a66e10e02d689e36deeb38d311b3ccc2d53389ec47b9f8aca88e6b27c04b0be9f55928233f02c053cfe8fd9a221fa51a1ff28adac034ac86c23f154f250877d4d071b162ab8de6fa33893eed87e4ac4b084809d12b7834d3d598c0a16ea9f8438da3dd858ab34f900bccde2e7d62c7e1e0e83c4884ca6f1fdf4c61d013e9bb6e5c4a2500ab4cadb6aab12cb885487e4ad7078a8567cd31188e626f6a9495f963b6e84f7a3ca135b6c4b3e860e37995f084484389f0aee0e3c1b4e1567816d76985c86db4c5ba5be381e1511cd66f57daaad1f295db5fe8493b50d4fc74accf3186d5a3937bccc5ef0d0b80542479483d2e4313a9c3a13fbe46168248c1))
(br 112
(br 106
(pk 5 18 0x154c86f2634360117f273e9eb950b064589d873ca667723d2341)
(br 97
(pk 8 29 0xe39614f06786402e516e2e7ce3df9c72738e0c53c78dce38d86ead3298b8b759a1b4b8d27c8e3e9b88eaf9f96eb35c75b38e1a225311ca53e56dd14cb99eafb95429602302d842710efa7d2a9737038fe4a47b759aaf85ca4e9aa08dab5a26d6f163c964506adb944d4b326a965463a256a8dc36cf12c43834c5d6a8c119d7444217531335a471327f3dcfad5b8cad6610da846e1eb709e4b22b169fd55c6a12563ed383c743be9e5198e27914f83d6e5d1ba66b37e1352cc47c7a7c421dbdcef2288a74f8d37a734c0a6e259f1101cf72d046a4bac77110368e148a99d360d8599e3dd6e5253e10686ccf60d9065dd687be70e999e3f8754a9e1b99e7b8ba4f2394f38b72e7e1d0d87469589c0e0fb9)
(pk 8 27 0xa60b8e91847c8217e15b836569b98975f46ba8e24f53a6c3679d33f14e0233f352e6f707a5c9662fb7203d2c74da25c6934fa6e623f4bce0dddc9c070b7c27793cf8e703aedf5ade0a5df4c4720f20a53c9964d19e7ea44127e3df86ea60df9d23415197efe5f5b7b378140e3f94caa645b73a4607478141c96a7931fc55719748f1bce41a2e71e50aea29e0e0c2ef38ae2ce37215faa13ef8acb988accde24d5ca512c8e384dc36fa1ac5a84c42e2328e4b251c846fad91b8a9aa37156f63d2e25c10dc8f230e9ce03a9d8f08f4c7b842952e3f9f85f5d8fe5d0d6991e271500c8b49cf807e3c72d0952e478fdf5a6cfcdfa46373ca64a625eff8e5509e3f13ad88e974d91)))
(br 155
(pk 8 30 0x9f29c9a1a999583f547f7d5c61381dad2e53a849788e33302e99e40f9903cd385c313d1e45356dc99a7da64ac64dc99333bc950c53950d60777a4c6d259353e2a1a3bf745f6986f331304c8e039291e6f1c94e2a371183fa9c539535847040f359e48af8d6e629f4103a5c72e11210f5402ca84a5d8d16c9881e3d6050b9c50cdda112db94665d1fd8d1c192dac6b2705e0874dd3e4493f52d)
(br 105
(br 165
(pk 9 26 0x3d4b709210d028ce95565aae89942e6317d3c21c314acc2559255625c19bdf542601843adda83e28dea94476a9ac034cadc21c1e0f8feb398627b581426d50bb7b83ff7c02a507128676c839ac4ad5de5596a9288e657a87fc31a92b1e22faa5c1f0466b6133bc1e6e0281cd4d337099de6c88700d744a18b08d2b55d86c1f6b3bdf7c6e69ea8d3838b8fe7b8071e0f0c47c0a0183e22eead45f1b8fe5de703bcf7fbe11b58bef531889a996fa16cd70c963583bea5085f4c4d36a0f0bf38238331078f73857b2f7c5fbb36c3e01f4cd74d26fac582332af5884d7509bd444c6bdf73a7aca7252615d9c2215b83e6a1c6fabdea885c317cef3184b9cbdf13613fbe9331b9d61744e75ed9060e9eb1083e3a2c34ab38e7d3163cb1c3eff1079de1c60e7dfdeee10bb9c42c8303d67619a8462d91f5d02c715942b30bd4d56ed931b54a72f7d21610bd4d56ec598daa5efa42c2c74a5d3bd3c0464207d3068ba2fbe1a9f3543cba90b3710a6a6b0b1d2a83bf)
(pk 9 28 0x967c1fcbaa658f70658f16d449f1b6dacd1d547128d32805326f1c8ceb7738e860c68e2233bce8ce39e16e4e71339351de2f88ef5116ab840793219a93c394a0a08daa6b7183dc9533152b3a06cac5f19f4c0e2ad06d5860f90b3062a9989699aac88e1fe15f7c1bc34fb55721e13046949ff4dcfbe4a3691472850764cd48a33956b095ac721a4d279bcf20711c6b3a631208b586c26368f7c9a2394434236a81cac159f0fa111451147aa7926944195b936ca96623ad3321915ea9422db7113adc47c32bf8b0b9c46c18a54ba58eb12b58a846faef05d6f8e1a6222e092a431fc2197e12835d8ad282efe49bc197b6aa662737bd421c10e172833bc5625e20e514c91401bb1df6a8990c1f138fe27fa88986e709950b654a0dce245066f118248e0db83485aec236aa5f854e370884d3368335b06124a10e0713c7f68360cd6ef5c82c1))
(pk 7 27 0xbf09b4cfcdee0f2ced52e6f509abc730c240b04134a414305c507aa1b4bc496c7b6d76ad6cee5328898fa61229fb19b344be38dad46f821ab8e950406410113a798629833301ed4a80fd525d3ea5ae2396d1e2bb9))))))
(br 155
(br 95
(br 153
(pk 8 29 0x77a14b929bcc5a679b1e3ab948ab8d32fa51b8494bdbe8d284e4155e234965cc4dfea69a5df495ccf53156914968e7292ab06e2cc5b5845347786a9836794f9cc0e6991325294d2c10f9a3171fbb4c968e6b3ee352165ed3338fd1cb658f15fe24b3e7aef6cc20cab4e2ca719703641a3f16611367cef6c8099e69939f4c49514fbb4e6221499c4974cf29f5b9dead32e3e6994421dcaad32ae32566841a85b64cb63d4722a0a5c6322f9964fb9c48fbd434cf63c1b2eac69cbb1e271d4a23979804c7fee2c9f67c96e62885ed7fee2ba95fdedd163cb3b062eaa38b21c6f3714a56fa7d39329a69a7db8c439989f1b5a39dba5f17fe31e222c8967d8517be11b3982f264bbea2fa84bf5566b2688f94d8bd7)
(br 98
(pk 5 28 0x1c4a6253a820e6f2598bea7c1f3bd7a5d3b94ead1f35d5a623a5dae2ad39df117dc26f5)
(br 146
(pk 8 21 0x4b9f4221e1167969e42d69a57c62799f867388ab12a98aedc861695316e28540ab4e6a75e894de5548aef325e6a12183c55a69993d6e62564b82770422722ddc96394b83d8f00844a65d16a650486c780eefdd4a2ef69992344dab24b1c8ac21c0a1e7df3cc3e42c0fc7c0f628103cae08aaa8e539cdc7010a6ef33c181e01168a6ef13845cda7b703af8ddce3c2f100b1e970eb9e2c6d8b7c6dd16b7b42b356e5301ee69714c97164402270ef73821de51cf1e8171d1451683039144be39b644a740b1e4365ff056d0610a52870f141f7503e42cc5ddbd8afe2d4c658151d041de239a6502e21e825907ace667b7b584c1cb91ff50b9d47f7)
(pk 9 29 0x1cd04ff1559f6e93f044d23a04c9971dfe13241df1be94dc4c42226307ce22825a3062d3a0f508e7fe021dd717569f7c1df770f3bc4e4f51d3ed90a908b410ff92e09bc02db73518e62615e703dfe153a535e9dd906779eead6bab19a153fc8965a4784d59dedb02be3737386b8ec93129a527c79221a4a7f916887b1e0d9312c043b03ea03ffda773847d5c4ca3a09ffc1e739692d5a7fa525e8e7be11ffe033fc04a6a3006e71339d7bbd9ce2bf56186dca6527b892d476cab5066609e489615ffe0ccae24a7fb2c26b09758591e5594c23991c97539ff9227b9c055bc3a61282bfed3116badce8dd77cccf285378049f2790ba7ea3d67c9bf18c7fa89b9b94cae72984f02915b9bc3dd68b7b83e4329c028163cd3cccc3e7518a847d5f181cb43662e3a28ff6487add86e75596c971d1d5a2e3dd00ce8718e5564acb3804dee699b0daed956a85f4699a0d22940f23a5cca5372b8e1b71c581dce80634d9e94018793e3ba7f4cb2074418d07b77162f4567f7bff73b98e67b94d46d756a8ff7))))
(br 87
(pk 9 30 0x18617be1e37311bad7c4ba453e01408454e430dac1c156b5cc32abd3b907de5183d5a535bb5c7f619dc441c03155c2bf86bc353b58b83e6b1c96517d0507b846e90b2b1533c82029d3b8de8c6b133060e3bbe461968151e6b8e67514e2624b51dfc0529b0dc700a14d655357d43dff7bbc0ff7f155de137ab85f76306e425a3a74d635e6a10f06ed8d34da385d564cae50db8e3dc6b1ac15f71bf1283284d70240eb81e6b09bcc447bed70701cd6a1ad0cd0f73729ac17c4e0436e3b888ffbbd55a0262c4830873723dcaad00ec87aa043c45cdc40fa14b04263e85baf3731b7b2023ddc2ad9f38b1014db04d42550f7f068107141e18ef2277c6eb9a284b1311f4c732d36c3cdefea2a25945acc60803038076993ff1c29835d6b8991e6ca78c1ab7784b2b55bbd6704c0227cf9dfea2cec43e4f72cff4fad729adc6ef79de32b12b45bfff9b26207155b60f1d330b599ed7015cd2681598172b30605d37d06cfe71a1174ab9486db06d4e5a2b2381ed6ad05c630f6d8e5f5b27c92ce62eab0ffef15455de3278c10f7efe60ca76190d04e6bd1556afff76b8ba63770b5881f02029de4d4081d04a713e7)
(pk 9 30 0xf2e81d3e971acfe478478423dcc438172ee9ef73170cd311119c4966f538738392d4f043703be4485add4eb3905defa5a1a6421ef84d2e44b4ef1c846f37d3ba500c11f8111f3326692c304c89ddae86ad34c1711b10298c451c2e38894daee71ce0aefbbd02e27c787048f62c770185f9305e8ce720b9e981ac3056986c458c73c2c29a9c1df731c90c4ba821655eb0f5b7b1ef9fc9bc92d53e5f4b4c2da64a0598b89be840ad73bab40315507de4c83c0f01ae61ec311f8cc43a6468d103dac23e2312784decb46f77329c0edec962ab8468d14ba6085752e2e11169ef95a074f8f7c77dcc6e1efb8e94c32d59df4359092dbdaac85c0f07392b49f259cd2be49ffbe35dad8645b84e60a31e56db03b1f6ce2c8e46e2b4b7336f88e6230b67c0d16b9a51cd4f425098df7007b45867ca180311114db220e1ef8b44cdd399adb60b0469a3d882253e997b40a7c6e25734179be90cc69ffe24be8453ffed702903c269a3c1a556dfa87a88bee1708ccf3f911fd36b896221a172511f7df6ba0bd68411737750be5ecaa118eb14ef94c4c69b1f2ed7279a695024c2f37125be81dac453b88b12dcee935e94df7278dc8ac303a1ff9ae4783c74c5ea13633bdceb3)))
(br 159
(br 95
(br 179
(pk 8 25 0x61adcc1b4c261efdb941df82e9e4a485a84a2b0ccc2a737081d8309fd9834537b96898beb03ecc07637c657c3f0a8788e6f13b35421a997326d47cafd1937b31335fd647315da2330bcafceff38cfbaccc24dcfa2808f662a4a8a74893e28b9972b0b58d67e811cd2cc40c8ff6dc460d7ee6022e56c02a70fc21d984b67c0221669e5427d67ee50dae4a0d02ad1ee0f713108938965a2e5695aee739903c47dd10bb1ff8a756dfc4f17f21f35842e79a914df84fbf5065fdbd4212dd14f5382d914f3f30b5096894e17d99e6ff29d7e510ff51282dcfff9fe341a5ad75d89c9f9336c8a6575b9cd603ffcbf17777336d897e1690a937801fd98d3e52815308766a35fce7e3f7)
(pk 9 28 0xff25b898afccf079e40ebd3ba8cde99b25cef51ac4b53ff1168eef3fc0e444ee728e26d70fb6b5b03b0b5c84dfe542aef8bfff802b6e76314716d969f6614f58b638c4263937e250052d3c5b03dce6613d6fd4155fd7f3d7f7fbe4adee88cd72b09484c21db6884a24f3be632281df76f167cc65c0896525a26f3584eec25a7e984a6f28a047e9ed9b24f70ff20b03a04c45b1a5a7a8b7f73eede4b3e41ee7168efc903a858cfd9ed13061cca87bbec541c232d109b9dae3fcf7c900766965b9dede5ba919742c52421cffc7bed7228aae4a2e737a797f8625fa8159e1389ee0d2a97398427bea3b94e10112edcff0e7c23d6d9dc986a4bfe73ff0661bd5bf688f56fbf96106b9b66399d1d616d960239dc8e72e6f01efec32ff9c1c6515263e60d9dfee2e2ce5b2e53c2a4f6b0ff8efbedb13e7c278d7926329b9c237dc85286b4bb35d9ea6b5fd2c454ba66c36db9ca57e2ca7df6f5f33fdeb02798041e177d9fed6d994e6f40838c952bf9e6d6d3131f7ffcb45f617079fecb1eea1616d707c0e3f1394e99afc237394aecde13b7ad))
(br 91
(pk 9 30 0x8abff33fc0502f782e0f498fe437bf9d3667924dee277838b4b386339b5b94ee779b591bbfefc7f2f607898844e6f27a8cef0fe179f50b248a71a6b00db6c337b996c1c6a4c5bddc4c38105fe104d020d9353b0dc53e70fbcef27c6c1c67806494f108778ff76fb967242c889def40ecc6e22ff9688ac65ffaab1dc1713598bdb2414bb998cb03ff38d1ef8e642e20872549b4406bb2cddc261c951084049e139e4a277949680239adcb5ea52262d9dcc651299de0e13c37779aea620f4c89deab718bca8cb4ee14ecf73bbe9994d7eac03cc8e69e5356bcfde39af42e59a6d32a3717386fee324a7e70beeee3a8ca6f7bd5770212d6615410ab4f802962b1728a7b98b33df0deb40e6340ff8bb1396a849ebd5bb8e070897d7efb92f02531660f14c0b83c7ba8ccc47f5313a64cfc2d7bac8be01afcaca207ff13dde6d1776bfb)
(br 65
(pk 6 22 0xb7fb69b5dce3b83821e7dceb09cdb60f2d949df311ba4fcc65b3f241739cf7290789d3d7f719e6b51dc2370388c35f252e431b49ef54cfcdf761b1992b39eb7649)
(br 106
(pk 5 18 0x1e629f3bb3b9258ccc6a31162b4cf26f7d761b68ab1b8b69e2d)
(br 101
(pk 8 23 0xe2ffbc7bc56ef073198a8c9c076b19fb44b38dc94db113197bf594e9e33cd649cc65508c85de9ed31558a01218efb73b8ee4e9709cdccd79257bcf780c850f4db990ad648b1b996338466b51c0b9c35d364f730c42ecfe7565ef89c0ddbeaaad13fcce7da20edb8ce7319e5f13b59761e13b189e17d03ce6ff713e661ddc4477d6430796c1d0238b18080e71e17df61659d021dcbecf19e42cb16cf281370b3ed11385d552b42ea41773c9)
(pk 9 29 0x7a6cceeeb0b6fccd76b10dde139b52c47c27da231bfc1e2c85c7b8dccb2ddc8b7ce25520eee74b7d63dd86bd172418b2a31b8db0253b88fc1c45a7846039ba3bffd2cc52e2da044263e2e975c86d9a4fad1646fef01f4c92679674cc3ffb8b469ed821df59964a01ff2d9b66d079fecf36c8f9a62d6b307ce124b44ebd6191677641befb989493d39b2c2230119b9a85a4d36b0a9384d3ff2d9fcb06c8329569f94652d51558ac33cadd2612f2f3a7ce611806bd318fcee22a706834013b26b91de7ca169f1b24fbce1033e99e5ca932d10836a948dbf598c0f9b2d26f9d9a16b3c4e62bbcee60c889802ff07ae421c926e17d6e3f2496fb6731de7c01cd13cced384cc60b91d735dc2a31baac9964a7f879fc847e60b89f37be1cd3db45cc659db660def490092cfb87d0b1245cb1678041f6e6f71384bf78cf42c4720ccd4dd68c665ae712706338b456cf2134a3fcb0c177f2bd311aa92507a69b0b49ce7ad359ddae5f26c23e4933d5ab92da50bea5b63f3dee10bd334f20c107ae770709cbdfbb847377a8c441e13fbe14fbcc41e4be77699ab))))))
(br 103
(br 197
(pk 0 0 0x0)
(br 171
(br 173
(pk 8 29 0x7e3be2dce3a1300c022d99a1e192dbcc0bc593ea474677385a4d018344ca0112065160b520d0a231ccea269f7011f89acad604b99368e3173e2f934671d668d0052c2ec43968be1a4c217f76a858e084fc3441fb6078c65acd998ac02c5fbcdb5593b95a747500b30b6d6c8ce45846f7a664b11f5f4936ee411db3667fd43f1480449ac1effe38dc77bde2daecd6c2c348f35112f5ce9e124598c0cb55b7fba8c4f66fa9c777fb)
(br 182
(pk 5 15 0xff058439680ec690b0e9a83b9d588cbbda292598696d2e9f25bcc4bfb)
(br 179
(br 157
(pk 7 26 0x7e0c79f864fbbbe53b6e26d99db6b1619c3f736b0fcedd983ff0b4d69616aed161afee7791ecd6d93dce63770b666629ffb63abd7d6779dc93fb98b7df0f94d31185bea88cd86731169d42b71c81c27769b33cd75499ac96db475858bea323c9ed316b53545377ef)
(pk 9 27 0x77dbfc21352f63963c556afdd9a651d35d7c6712178318c30f0808f6d2e5a7756b2a8cc7fc8edefd9b7765da830d61a248f8cfd515f428eb6420c6e2c3388fb849ae762c75f5838352c6a3b8681c4837ee7cc5bee9b7392c9a3a21f7983998efff3f27d689cbc49f0f06adc6773809f599a931ab77df15155bb279de3560d9e26b50781e8f00bec49c2f27d82c3f3bdd97a4f2f81a03866684e3ff713d7647c0859e5db5078df7976fb5a25de9d3303c5ec2fddef110853cef03cb42c73cd68844ef23e1e57a253322c47d860213ff08f8590c23be6916668643d7ac369df6224f0b5a8386a7757cbb791658f8274e07ff8162ffdc6b8627eda77885bbf7a662d0b41c07353b89cf85a390046d1c092d024e84601fb8da5a233d4821d7b2eda82402ffc58b44d5c20e7f8d43d4e183216ce25a62cb64236aaecfc79fb027fe3f3b9ad1dac2aad919c2b21957cb0e681966808cf2a7da92ac8b1c6d1cb540ebbdb73070d84723f12e622131cc8f8a93c2111b54b44a5ca6afbf5))
(pk 8 37 0x1fe1c7179a10e479e41ec3e39f2ff1d10804357a3b89934ef51e4992b7e63f31b68b4c2f62be7f70b6352f5a38e2c0e77b9d0a77c7252c18e93434e6006358f6da05ba29722c750eed667329adbc4b4542c1aa38089e231c7c5f28e674963a698f98adc919dfe52732cd833f2b5e67f8056d2c0d73999f756ed112d8c4896e3fa82dbeecd00ab59625b983fef6c196f31bf66e7dd36a11c9490a34fbb9b55b44d50f1d3bc9af59f15b8b3ee7edb268e3d6b59c773934540e479ac96733bfd9e447ccf4cc27763efc5247094fe6971b948e7f6353f24884cf3efffde2d))))
(pk 9 27 0x1e63f6c8923fcb43cca6ae721b277b139e6586ac8fd308f23ae12792d8a1d77a8cee998d4b773f7874d5940ff52072439ab3e79c45cc6763efa7bd35027951d2e1b0680b8a7cb665c59b693c1ca30389ed5cec93ffb1ef047eed572507f670951c3f761924c7fd330aa5b369f7657abcc262d1181b41fe792217d7bc27f508cc52ec35980f56276c9833a118da7238fa9e4adfefb8b4267d9f80fce196e74b847f6b3618e58c0025bdd6c95f9bde64b50f248e479b8cfb59dea0f7caea5a2d9f8b09688c3a3f40fdc1a6a4b5c84662634ccf90b60e2b922de73245b8607ace84f7827fb717dd2eb949ad9f77abcdd109bfc7223e49118b7f58601ad39ce6224f5ca8c86773c82d03c0b3bb9d61354b1cfe444347bf4210efb565efab49e0e5987f333ec9ec2f84a14928492e15e9dc44b3358ec2d864f5688fa5c86217dffc6beba61d07b83e2d3e88cd335c99342da24b08c924d2ce3fd5)))
(pk 0 0 0x0)))))))
(br 140
(br 103
(br 159
(br 162
(pk 9 24 0x6f6c4a4765b2dfeb7ddea37ac68ef3c898266f6efe2715868cb0bef0a5864c5854893ec87ea13c4b7c5d81c54c6134c2b704de5f75b6b88c935bcb82b522def5bec9bfbb25ae2324a5c79b97d739393ff1d4cf2508cd229c95d937ae0dee926df3199a5535fd426c335b44f1b313d426353edd6189f26793598e06cc717cb67661c265b0ddc9ba0bcf99e976b8ed92c66deb5bbd536497d1bae5cddc1a168feafbcc2d495855a8449623bfd8a7246e334eec3038d15d28c65c66cd81df6fb9d0ec9fea2b41cac952e2b2fe2096f8778d7312b8b242eb60915a90d279de1358572dd233f73ede0bec6121842fcf86d366bfa81b52575c8e9870942bd7340389dea2ab755c9cddc2b69c6d7231eebc9ea775b13cf2f531c497f8a84b2586bb6bc993631edc2177aca468c762b24929326ce8aee2790d8570ff726ce6779beb91d8a9c4ae2709fd5f59e5ae5b31831f76dce169bb8980c4bf0803ad1bae4ac67ac25876423edf02edf971eab64e21fac937987e6073d)
(br 146
(br 160
(pk 8 38 0x37ac6b4e935d618426fab8d43a852df5b0c4475364efac2b749b4e1ab62da916578cdd29a16059bb9a61abe3b3c84cc712c2e3f7995841b78a4b699b8fb674d9adb7a57cacde923bd36c317c79fbabe0214af1832a1696c315ee816c7c02bddb43be20cefa38448e250d1591c7525beb1bcbefa670fc8987552567384d43b675e8bff5fe62013bc67b903209b346e29b23bdba9a47e5e4762fa8e5e88dc8b25b77)
(pk 9 33 0x69d856e694b8b8aa51fcd76af354bc0b5c80349a53aa106cff10ad15695755ba92e43f1b578bec3af836021fef632d2ef2bc629c7c1204dfe449072e9b4997202b092e5e1bcd1dd613791cbb099b43bae423170950843b1f79fd3fdf572ac9757b4caf7452119ddaca2164beeaf1a8702da77f8e805aa95bcc5e3f6f6c33bd6c2aa06c8eeeb97dce84c6d50bcc23b7ac2498378717cef61d7cbdd2b21d05b7b6aabc6c7cb6796e861621d0097bb745f0df292e12135196cad86fa7711cdd5262f251f97bbee3409729d5b8b4623b0d0abf4ad2e0986b4aeb6335ebbaacb34bd778de5f6aac3338b639c49484df70c4a9114a4c360184d7de413d54933a49ef6a31f868794916ac2fac34624751ab1f6ee97d315dd6374889c9e01af1caf2af69d7257eda3a89c34c3836ee2e5dd18ee7401dd7b21fa8dae69093786aeb0f8ac160c71b06c4faaa8cee106ef0aab749ff82e37ab4d90dfe4877702c491dfa2058647797364ad763f19cfcbfc0b90b1a5de35cf2d388ee8c75d89dfe0fa6c035e5f4b))
(br 166
(br 202
(pk 7 22 0x1e5496f24dd2a9a42f9d85f7f27fa7bd5ddbd98a262970bfceba93f5504ce9ba6e94898bf0a4287c42a4dc45e52af96c75def47ac98bf8614c9890be9b7798f8b217f129259e4b6238eb5b58c6da5f7e4a1292c21756afb88852eb91b)
(br 197
(pk 8 21 0x1e4edfe3ac5f5e9de77318df8503e8515259e4de2a98cee3b5b0ae855545b730ecef8aec3398773b635e859f502b2e6ef12b756c0f910c877ae5ca57214bebb18c267e3bef42bfa9baee3bc98866ea73223c8df1a37aa07e520c1f2277f2bec7685164c62ba904ec4de1a2d770d958ef53ccb592dedfe1a2ca4c551de57520d733067616daac41f0d378f7c76fb70a78e8f994d09be0a89ffef22d07ce6badbd816523bc2bd4d277a591c2b68b2f30d5c8b4775b15465aa631d959d)
(pk 9 29 0x79bf9cc3119eda2b238161ae11595d423a2b2c98a914d69e6b916430b9436a1568439b40d1b5683a1aa7cc552b27b9446dd14ff8a6e330cacbc4466a4ad427e6acb81daf52972aadd698bd611f98cee79fa8dc9edf35d928cbd7ecb908dba2b239738f8165ca5b4d2ee62be7e3cf2bedc2c9120d42dca22d9ddcdedde9a2ff908f2b21d72816d9c4189063fc7dfe184356c116ead9f6df3983e185c22bbfc32291d0645f16cf21b3d70cee1d77c2f8c2133d64e146f96c8852b611abe77b74de3f1d6f6d9c94343663ca4858bd5f2795bfc252e0ec29f845498e214fde652e63cd490a13a41bac73c8f71d60cadb5b453aa0eee979b3bbc2791398eb116ce13bc8a582b691c7c22c305896fc86e4b6c8c22611a2b258d91c36ae4f223832e50d95c842c8acfc525e184573b0362f62816564bd55c856d1eeb6af8ef12ef7ca03e5a4477b75149d2bdbe0bd8cec85314ae22937d637131babbf1)))
(br 182
(pk 9 29 0x1b39bab716d490e915e89c9e2d14e499f5e3d5d817dd136aa2a14dea42dbaad4935c2488fe4f3dd310af2167f232ee1fc8ca956155496c8dd5fa629249b45da92de705aa7eb23273a9fb1553cf74e71b19d9a0229648245e5c8c85c6e2d4bfd0addd5ffe334fc83ed7710d2f578c1f710d184025605b551d0c785e7017bab750e77b4efadbd8ceb657b065785ccb7f2a3aecac6d2f5a5fe3b9bb4c5221117d2b715b16f4e3b99c52573cdf45b97dd148499e79e483859d7895f577aa923482e7ac195aecb784d70fe54bb88b15aafa8ac435d958f40e5b1d290d8cf8769dea27b0e0721d182da5f6684c0417d58dca45d4c77d85fbac61cc5bde56eff1282dbbac38adac52fbd4ff1b2eddf2d8ef8985f33bb82a2e523d7d7d96feb3b38bece2de2f5493d6e573b929aa76713709c9ff44b097dff35cf313976f87703afd01aecdf2225d7b590bfce4bde801fd6aab1df671580988aef2f53bc342b8195e97f7b07579c506e8d15cacbe01e72718107ce63b6d7f84b19a877d6d3bd477b73796c2b89c28ee6da2b225b6b231de435ea77b7b77c6773)
(br 194
(pk 9 30 0x7f808cfd25fe746aa4832369551eeb0beab39c6d151b2b66ead2aa1d5662cd24908ad5a3dc6d0b8acdd9a555ebd150876de2db48ad5a172d892dea5863787e42df05c6b1f1499ac54224b48926e570841d176f9cede69619265c279d57d5a07151b4ad8f8dc47316ada6ff339dd1f585aad91b5866f8f71eab4de2bfaf32bea42d97158c21d5b6cedb59a021bc35ae186146ae18876d57df661e1c02c57dcdf2158cdb5de3195a8e171090d5a694b805f73a2d87f3b7730e6c2d8dbd3556181f1fc68ae498086f7a185ca77a6f9c51bf2d7520b675855eb94e7a329009e307f37c571d5ca5b628cf77e7009a5a77dcef7a948edba849ad108ea1d3f0ea965b0c2291a2b2d0a76d9592b4a5bc49e51b41ca3ab4ac6d259bcd25b296191e211c17348ecf6b524a42ee53b365d6a3dd01ebea1d919beb1df1986847d3bee11f57f98c68f9de2b80fbd82e1f1682f86218eece728e8612aa525b008dc750345dc577dcc623c4e23b7a73eaa67)
(br 172
(pk 8 29 0x158fce5bdd7dc5449ac263ce3f7d2f986df5696f75ada2b95b543beb18f96c20d2de8e7dd1310dbaef30ec602c041be6f3f93c2e2d09584b6276aee87f01d5417f75476b6b4e930998d4673decb9f72158c26e7184fb8767f7db5eb2184d26bd6b24a5230d8cae61b4eda17ddc0951ee98726c53bb1994fa90a217bab4e20c6ef382d43bed8ac662709349bdbbdeaa33bb7524df73a15cad6f258dedf0afb387eaa9f75b219dc74308da01071dee732c764315deac7c966f0998d4617b94756ceee67)
(pk 9 26 0x1b5b6978c0465ec8f74bee9ba472d9be17feed50be25e4388302df59dc23c2ab4d5fa0251faa5873ded2e05af5b38e6dd4ce0b847c961deabd568bc7efb420b996d97992cb6d3a4cc5fb9d0d9c5dcd59b2c95841c587ee943ba50e80816a3bfdf47b996cc2a1728462f568ce3695e686ef3beec38ec1f1753184d42cd2f572d84ae36d04d0cf3f519cae50bd50ecbb640b3ef5f05ceb51dada55d4b615871b98e8f7cd728da3f52252b61948972e071967fe89885e6ea588ef537c6d398ef2b85eaa959aa542f715bf92b8e8daa43f1fca97d8f44a5e17b14b8db7a1fce602de0ead8046d007cd5a5b85785e42c0be70396cdfdd72b7be51b18544c07771bfea960bab30e3cf252c637aff2b3bd87ada4b99c313a5b15556a473cb8eea45267fa1ffe664808438565aa3dc5d4942e9637c0b976ce5633beb357a30825b08bbd455984231fdd11ee1ee3fcfda9178a7e95c84339bf1f)))))))
(br 165
(br 139
(br 114
(pk 8 27 0x3caf479c30da6df4e16a5e8962a2166eadec1d6140ce9f39ba55594211745c63ff7d3794ab1bda7aaed947db46a309b673978f5f6a127928cedeccabac35fbbd05f4d2607090bc6f56f37339f1469b68f93aa8e1841932a4d2cdd25f28ca5e4ac79a83ec7cde0729442cffd771db6aa184db06c33ff20db896caf944f2f94227b2a59baa8edb48853ce0ba8e4b1796cbbf673e983e4f7f80e444f122aa762efd6936bb94e9b2108bdf555aa56a103ff9b6a0c677d1fd2e0f847c2e50690e2eaf37d07d8f6aae637290af6dbdb686ed5d125861b70ff7900d5f50faf5db81dc2255ed4252d7365bd5e6bb6deb30663b0e6ccd8dfc4ca3a1dc50da4fb40f94995f4d5c4b69361addca6e8d378e9ca238a0ded6b)
(pk 9 24 0xd9279e488eda71705d2d2e778778dbfddf1acbe6d99c652b9b6e67d8bc2f9dcf85e5ecd42677b9c1717ebc6711fc7cdb3d2f43b1bf53fccb3739c77f41bed05cbda506c590ba8c7506ca475c7c1b3ae26d95d470e9e30c227bffb56e3cbb85f7ab98a4af9c1bf6832d9dc476a3874b7baff1305e131d16389ff5b5c10ea4fad5ffe38ec9d8191794765567986c6135d3e0af5e197385dc5472e35fa2935713d0f4dc3706ebc9e2ff6f0dc635d3e523dcd6d309d792ba49e17084ecaf0f82e97e21e49f3e2b9556d9ac76de6ba7ceffe7f976dff4db3d67c6e4ff1256a38cf93e76ff2fd531af5aed6495b6e211ddf3981f0cdd439c6c19c339ef5a707bdefabecae2aa56d6d7090b7ad92a97ae707c0f8a5ef4987130af6e5b88fbebec9e12bdff0db2bbb5d14f9daf47cd797c29f505ef56e077117e4c5e94ba2576db7b7a9d16f258d78bfd6ee9098e99c3b1bda0ce6bdf357443f91f03bb8de60f7ba5c2e77778d))
(br 143
(pk 9 24 0xe719c5b2341bc78bc1bf40dc7cf738a515d41d90ab036ad2c1b2aa5623b14b8351be12aa56a4ee34fcbeeb71119c4223832c306cea8eaf9e4b0ab5b0a50a362396c4216ab0645d4f9e88a4423bca6ebd4597dd8ac31d457572a5656163caab28756cfdf1f05f540c9d745ca6bd67b838c2ea39612f748f7554ef04657506c7549c3c42fb1f19df41763ff7291a351085cb40b884322f86ca45aac297df645a217d1c857529d5350e32501ca55b06d75ec65065c4432e06ada14758ed9aa258f71b4bb1e38ea99c1a75959550891cc7864613d46bf5b1e52773be2603842762dd792e2e1dbd095d976e1221dbc971eb8cfe9388eec7eaaf724e24b90968345db5d7a567b8dc743dc7fb8e141b8f08ff0888b41bb60cb59f0ec26857a98d76d725f843b773886d19eb71817b09dc34c6976badc799bcf5a8c196db50eeb72aad91a5f3e958dc2e655c6c4efed)
(pk 9 32 0x65623463f7708acce998f71f5d58b55bce8b25f41935ab5426f70b5764626f732eef41aef367e23f8de44d92d0476ce6338195b3f23af64674d9551eec7c7551dca6b5b9cc2ec18efddc4fbb786732b6d8836fee2ec56da1854693d915dc4ac745b118f7313b9f7316f85068ae6cfdfb4bd57bbc59967699a7765a37837892c45360d73d54a3558a93645e9d4a529739b1e3971428ce1de19fa252ff563bb6569750eb12bf24ed6f36c8563718d63986467d51895c061087567aea7631d55c62b8d833bbc75c436ed5ebd546774287c9596abdb6a42d6ac92dc525a0c8ce261be158b4a483dc611bc364ac79a4c6f5112d0b1d2e318871599c2d348837380e96ad30ee32cc39fa0b66bc23663e766ffb01da65bd5146cf1106d257a7716f9c118b1c16f6a8ede2ac64f52d8fb464eab5614b8b6962d99c67b295a233771f378d5246c8cea8364b690c896c313f6d2b2911d8aed378e73188bd46ce9e4275e7ddccdc16f74dcd59331f168dbec2576626bdc61bd79d2d21d8d0dcbe0b4ddde1b9ddb6b8d4252c357abe62e55db5ce644371d8d25bc4776ab1e94d5179f)))
(br 162
(br 139
(pk 8 24 0x1772647803d7065f66315519ab37d44d89c2fa7975ba7693770bf6e2794893a3fc4139785f6e1207ff077cd2f26c9cbbf5007f4bb7f2070935131ddeae2a12556bfda613fd949b87a175bb0b93cdea150b351b8db2fd317c63fb095bdc67d7797659b6d723ae2d71b5d1f4f58f42e7f2a13e424375e1748f499dd462a177df633579afaba4c3633bd6e2fcb9f75d5eac27ff399a90c8f155096fbd6073fcdc6a94c337f118e6be1c17ab1beddae4785cf2ba379ae0323e5cdeb9b2dc00edd2e0fb84870a242f134f22f9ea5e4c1a1285bac3d18f8bf7)
(br 143
(pk 8 24 0x1b869cf9fbba130dbbd734599ee17ec8322b2c8c3e25a34ff48e11dc2ad6998c54ba77372d9dbcc095b3ba6cef1b06e5c4a6cfd02c553ee23779a5cef3195574f91b9f96f6facdd41b39218c761db38aa6926b34f2c909ade4c4a5b07310bea30d88525168c7e6434d88c4fc47617f346d02793d1047b642b84365b31c471af92998856103996563b578b5c22da50be6d2e8945ce11b0bec69a519886cc65b7087ce20fcb8b71398fe84c0e432ea5cdda8393cab6f601aeb62a6c5f1db85ae070935ebff7)
(br 157
(pk 8 28 0xbe633b23c261698e2399a746b1b0b4ae66c985f6aac6d1cc5b0a334be6a05a4c1dbba14190eedd46634d4a349ccd63bfbabca3a32599a55e4a6e2b3b8acec8f15d5e2b697c8bdf534cdc512b2c562e431b434b7ae9f7ad6c86c21372cc7548262b6b0b4ecee375694abe844cc236904cec20f89195deb807399486d5806fa9323c54ef0b99659a32afff095f7da8d2e6371ad7bfdc5861784d5f51885c5193b15b5b106e5a172ccc5193bcc6a3669dc9e16b5b24528f0191db7fb86bfbefb95178275ec3054ba4f691b55a63579662fe17fb5ee3)
(pk 8 37 0x1b877fee2464d3261beda0b4dd483271b8cfbc27debc3bcd2784c4e5a6a2ac34d8aa16db827266906e398cfa832178366a5bf48cbd588ae038d273f723cfadb7fe3eea33933c548f3efffa67add986ff428a974d40ec617d786e52afb8c13cd56d70957c3b17dc46226ad6ba14b6931a348e6adc55f090d0bd8bed096157bec6ad2c392626a335826a45bfa09ffb5c42afb3437ccaf17126dba30980617cb61cc9a6f8976577dc15f8b18dc543907353994abe1294522fb7b08306435f59adb33528aeef08c86c9d71ae5a66e31cd2af86894b6216e95e6bb894b6699b9a9a493731a7ee12d797))))
(br 180
(br 161
(pk 8 27 0x4ffdf76f8358a6d26e7379f73d1892e6f88cd48fcb767c776b394d39d8b23d058936ff139c26773f9ea3dd643ff149edf7a95994cf37925ce8c98910edce5a62d0992f509959bed551dca2d1dced6e28e441671fba51ac6731065cad529148d06ee8df234604dbe3d00dcf5e1ebee4970aeb1fc44d638fddfedf314b4ffc665ed787c011ddfefb319bc5bba6e15cdb75aecd0986836dc445a0ce76a5fe5bdd6af318d77adecdf7dd349737cbaa1314f9489a7a373d5ce44d63b5b02619e173b09b17ae6a5d5e7dc973c6df0f4fe37c2100d483e177457ad64fbffbbe6da8d7a0d6fe9c5aa125cfac558fbbd5e77a63085ce638163789a8d6ed3a5135c2e709b9a95244de2108af88f4b2253eb6fc9893dd370ba2d9324c3fcd89becee639f85)
(pk 9 30 0x6215fa1dbe837f7169c7542b2239778f5603ccc1b3bf28eee534877a7314988d1823358eebadb24d35e698a0b88ccdd585172af5b46b2c81191e235e9c6b1699c57f7294a12fd71db026d2777d970d573c4e2ac9075e7dc952c46529dc9adb56b7bfc273568ca4494b38fd329be5bd9cd42b2c7ac2bd38917f81c192d9f43fc65fe36909f297292326a83a498a1ebe89e15fe5a7109d58b4af5998f9c6c5b37cd46d2916bccf37de22aa4dd1329d4e2de038ce7d032275c66334fd55b545199d8a93e2364982c1bff011192207064d267adda716bd4b66a851bf4615d19d8043d3fdf2563772112b1cee718510628e4c721060caddada2a90ac3e9dce3eb7f1493012b4acce266a9c2ff1dbb8b45b526324deafb4d9de167c08c6ce75bab4bbfcc66f25fdcdcc193df72e9a84d6e4bd7090d))
(br 95
(pk 5 19 0x1be852b6a6b9a32c39deaf4cc5dd10ef2b6f9c8397397648df526b7299572e22d)
(br 157
(pk 9 28 0x5e866e42f8b9d52e72457c25cfd1c2760196776f5325a5dd5b9a7098a6dbbe6a32444cde4b4790f2579aaf816ff93503913eb6ea260b99a2d5795d7c22cd0de44b68ee9069a058066e55e3c4da16099d4563f37211d1c3848b1fcfca1790eda36d56117715a698c21dcac573bb948ec65dc8f2265d968268664b9ef55b9aef9aa111327b0c7570eaa3c9724f099aadd9e6f72a8c0597d8f9c2eed615e681915bbed9865aad2cb7b08adce6131674e399722b2690cc507db5bbd5b23184392f5bd0be0b04eb734af9d5a72edce31cd5465e97d6e05b3c36cbe7adeab0997b33378469719a5fd9c21d90bf5f1b816198502ec38d433b7f7032385e42d435b81cd48a15f70834b0ac9aee2f568ef726b1d45a35898263ab0f557dc966707d56e613296ab25cafb98a6c9844adfba5c3a9652633934ac5a05f1)
(pk 8 29 0xf51dbecdee27aa4c99ed823dcc47ed90be93d835639133678b821db6249b783473c986d851137fee2d28e738d0589a02c6bd76d0daaf885926b9add8fbcc598b45a792420de504388c446d2b7df37f349639ea99b266b71771949a378e4192b63eb71a4b1bf6cce2b3ee5a2058cee6e269f38f724dbe3689a7662572f38bd46abd45b76e72b9cc44676682d936480c0d2f19dca17717710d92567734be92daa995de7a950389976fb521accd378324b6aba2258c2fb8ce37d94b651c1841677e234bca55f973cc2bab03bee7c0c9c4b44d52fb2c3f7087e9b99a08c05f11a371bee7629dcf2fa2622fb9b64d3394abe569f3d0ae221bcb85d9abb710ed58f55fb9)))))))
(br 109
(br 139
(br 159
(pk 9 28 0x1da039fc0f4b33c05e8b1f07cedd708a79610114c5c29fd75e29bee2429b199c079fcae79cf9afc4fb7231bef7a7785c5c4ab59846d22d3d4389e026308eb8a27f246f227f7579844bc09531fd43fddcbba861164cb17a46fb4f9bab74365317dae029fd8a760bd3dae17210bc4f12010b6350bcf0b13c13725177824aa878190777048fe6311f5c89745af58daf32cccf7d6c515caa97b698ddf69ed703bee0648a855e54683047ce81da7f61fc893d26c7c6d228aa2aeeb7283579de00fee4e0694c3bfa0cfeee3c6299ddf1fd6e293214c7006bd961d38ef4383f99ddad3e1cdd2a7150b5c1fe7d4771210b91214ae6eb54f969abc2b3720881dbd98c55ae7f3ceb277899f649bb93e44d72f08e1611af5e89e9f6309cdc4f1122a4d86bd31b0b1475d2307fd09d9e1e68a22a782996ded85abda654fa37768a3aec332c9f2f3b0aeed0058d3eb928330c8b556f6b30a988ec513f15cfa9627ef74f95b8589ca41e6589f5068475080a688344c9315d239f1116ee32bd44246e6b9f971abd88b242fdc33d1cfbf6875fa033f47516c3c355ed528a689f75d477698ae47e03ef62c82e23f76b73)
(br 180
(pk 9 32 0x34136b3b5da6b498ce9eee7689994b7271b417c79da34f900fd032967d1555a27e2c181751d31468415aee93ed12ac0e9f04ebc17227d8fd48af2bf4c5224fc4e629f5687b541a67f2883ea1533f5b916e523ce5221b69c3fc50afb543a840236bebdd15e3c534b08f156fdcc2d71f98ad150708376ba5ea7aeab8cbd1fd8a69aebccb9c1847f679878ac561e36bd4a55ab8d141fb06f31549064d7dc1445859f25663f43b838ac8bd55ab8c9efb9f3cd6627ea9aa0f708264e2a5994df7af3704e45b65bb4c131a0f22d261fc9cfb42f490b8708a2b103df7ad36cedaa341914ba07d3c9c1e11e934d663b66bb801d56eb670c485f5ba44211a0d338ef8c7cd3284277da7ed34e77ea5e11196172b5686cd6db39287cc8500df7c02233cf84f34b329c2771ee227e155105d880217fa0988bd43c62f31f8d669b66da9fdc2aac43b3bed8c74cdb271eead6a8441601089de7c21372f1833118939107fc50093477f1848aad38c6f477a10986a1411dbfb8368be323)
(br 166
(pk 8 25 0x15843836ade65b185a0cb32acea81cb39f8d9566e0fc76ade62f48c84217d7c80b1ee3079fb10ef6d1677d11fdd5bdbed236db420bd67270243c6e0790b6d509c856faa1b8c0e59c4e478ae6221178d0bf5c03cfee5164ff8971dc849fa9e7e84cc61fcd54cfa36d31deac0e2cf5e1ccfcb27dd736dea5e29849df49972362c81c6eefda3b7593b5e5722b869f2071163d2372b56b4530c277ae40c83b94fcab425ea1b01)
(pk 9 30 0xae5b19cd6b97ab6caca3ed8f7584cb2888e39247c4fc6ead19de66d87ae4a4d54b2465703c9cb8cd556392dab496259fac22bf5629486f7203f6dfc371fbeddac4fb15ca5b60fcd0dcad5a91beb19d75b158379a4cbd1192c8b5ffee1b8ff1e2f4fce3232295bb468571fb6e846c31db03c6967358ce4f7d8e5c4bc0c89bb6c7cf951c5915cb633b6d28a85216392b57df6b97336ca2339b2b8c3ccb2b13fec0f9187b9c97a4f6e949159a24fb93876129180825234d31425f2358bd9436cfcec68db652cd8891dc66e9d98f106b89b61e570175cc78ca766af360cc44ecd2b009146c3f15c9e397dc4ee26e35ad03c37427984dc95a56a7ba4cf1f9670ed66659880a278b9797b1661ec19598b422cc58e11f05edcfbe9cbd8907f772709e0a1fcbd8afbf503c4e6e16df76b5cb995afb1eed64acb3b5c555b915d25ec120a279bac20f32d836bda2b4c5b2c650ad836163f12b1118e4663d2c02733b40b7276972e68a139ba0222fb6cb30beead2fbffd))))
(br 155
(br 153
(pk 7 19 0x364e133150b94facac90d4b9ac63044d03893e92f04890aa2962bbd1b1d93d9262c5358889d5f36d560df997a0b06b259407a136d4d12c34dd58a2ffbc4e271779dd5f7a958346df472c79971f325f4c44472e8b1f2b73)
(br 159
(pk 8 26 0xf509ac26589dccc6fa344bb9d78e8ec7bab54256e88bdca3f0d652e21485ac23fee81c3bfb8d375ba82647c455f259aaaf88ef038fc5e137448aa15b88b65e78f8e276c4710b9551a2f50adcf25366ba223bccc4acae008a22e3dcfcabe6e9d05d8f88561238ef3bf99aaf53ac3a17e10ee2ed556584013b3f942e66c8ed2ca12f1cd8836f3971cdb6919f25c2eaf92f9a3ee4b318d23b0c75745cae23dc1aac1b3af3568bc1ac43c970eabccb7d1a07584127e4b138bcac2139b1357a204caf992f5a28bee361d4213a444b1d3b07b9dc76273a2d0b4ef431772b1f6b)
(br 165
(pk 8 24 0x57c69d8feec786e4ba45fb606ea8bcae71ad34e13c2a1c1b869da5845070d1096db0f71b3b3bc45d261e83124a2565733c6ed94f325862af28a6fbb74511b248dd92744f04ceb6542e53be1de9c711b922b8bd2e7585324ab4451b2b5b944492b3a76cc267b64458637d30c6d52b179dfb63ac8a13114b98f1b5ec1302676eed93bc4714db64bede9a6099f1ede484d7816674ec6d42c50b9255e2baf5cad964ac2472b41e3a2f0d6b9dc11a24b07d5fa669e29d27f34df2629d827e8b56e34c88988b9227fddac171147f1df05d4ddcd3fa82e5f63e2e96971f49d89eb3b62ba789eb5e6798f1d376c95f979f)
(pk 9 36 0x39924364b09c5492514d09713886c6fd36e5c1a1ba1568d7a6627484a42d5ec3165266594cc63dd5afa0edccbc926525f54534b1de12d6568b2264b8db8e48e234364b62914ac1c4b0d8e58a6e1df2801390b214c07767caa8ddf3e2e515bee3450f1db18cac9b5a3b85a6e921cb29b656010f049f8c7f1563df586c3c96c79673148708300c2ed566b6c8a64b4197bb8681d8c6e9b92486261fcb42477f88ee7c7ba2d1e37150ec3b1f3ebad8a15563c6df1a2c2d03db853db0d1384b1ec39161b5d6e27d78ba70c6491b27914dd5a7f51a76371169744e2a62dbfdcec1af8debbd81de7d4c8a555f59ae276b75e8b20a3f58dc58abd13a7f6d262aaf0efee47bd4aa9707244225e3153248471ea1d876f6fac1793fd5781c2476430486d150a1a7d32e5d27815aed909be90c511230771a981c4e71221ee5e298d11e923b770aadfeed6746a86dcab088e2f63c37242605addea57))))
(br 159
(br 111
(pk 7 27 0x485befeb090482e77c6761c8b4f8ef8d8ef9539a78671303b15f62fb25dc15facb44e073be2a2bb4e2a97b699253d906c66b099e598b46e2fb1427bdc67978773709c674f628af4c5e3bd0b69fd400f15bdcc6125eda70f2c69e678aa99f5615c9cc7e777a83ca4c4cf0cb3733cb327fd8b454fe32cc60bd84ad5adee122f3cfdc0bff69eb92922815ea13039245a2ad543)
(br 107
(pk 8 24 0x5b3f89c548a03c1d66f309310a696ed6b12f5463bf9550fea179829723bc8a630717b88ae799f75b7f0bd897ffb8134b6b38aaa8629bebc302686633bc7f527c602b18be456f6154c613278bec577b0cc6d3a87e13109b14f2c3228fe4fab23bdac70bbdf6c3270f7cdef6112099504fdcfac8bbe14c267d6c67785ea42547b0a7c927e1729f532e52c1f028feef428be1ffdcf22a81732dd1108dcaa86e1e0176927844bbfb1b14659aca83f5309c31a75e8145f6b5fcbfa28fec504a9385e4da3f3ee2359144c5bc3232e2f5debc679151de7913335f719c47224b7318a26b91d258c77d813437da99e5f7096188f2978c30f5cdd58f84d7451149dca70899cd8a3178586735d61244275fc8a732a86e132a4bf5)
(pk 8 25 0x187b30fc658e815448a6b25a7b7b9c6fea14f9f7f41ec19a6176cceeb8c8a635fd83627d9c41f86ad3dca4ad366864f60ce60e1387b91f5fdbddf5f7ca4bd9e444a0df707c64c330d3c23ed60757c62e633f84275211f7909dba84f03bb80fa75334c7bb663bef729c18622ebf9495a1729515840e0fc3961fbab196d9cb8b32b31543814f27303853c51301c4a4d6eee7d4f17c53fb8fad439580c9ec64998f0c03e9968ee8a166452d8cecdb8c240efbb0daa913844f8c88a25f5ab4a47453f7ea039667f2568c914c4bdb4df72795439c65e6fb21844d69e7de1029489e07709b8b4fe17d42c14f4c2e436f6e8a4dac558cb0cc64535596456bab45cf27c806e1008aaf53182ea4e6426a82b667d9b8b4109dc7ac486e53b7972a2f)))
(br 141
(pk 6 30 0x6166a1978bd52e562bdeae6b442598aac31f83c3bda219fd8a047aa0f2b9f12c74670795ae5eae9d935488a74213af10d485efa63262352b56c9caf2a6e126b)
(br 173
(pk 8 30 0xaa0cb3ba7b114fa45a6a31271ee036c62ab84e83da71380a36fb9cd3eb91ef9663394d6899427e2b6715ed8a6587588bcacdc05bf8c4489fae761f7078b444b31b5ea7d8cb67c9adb6170d178d55b25ae7e279a9f21a569f292d9ac577f748042e0f24843b6d7ac9ad19e5742388fdae766ce366b242ee4030dc9c2f59c927c85c4f1fa7d586a855f6daffaa16c8af3616626e7c8062d0b86a84acaa5d19)
(br 169
(pk 5 20 0x214dd7a6ff715669258ad716806c31b6d9ccd61aed64ba43a5e9f)
(br 95
(pk 5 17 0xf53b4f5c62ea7c8e58a6610e05465f6a12915d7a73)
(pk 9 33 0x5e9f62b1ead1d876cd1688af5ea5e9a8d4ed4fed4388605115ec1e7df4e57e3cbab75c98f1308e2826224e1113a4cba53ea7d8bddc5a6ee510dace819c27b5af6a8ea524207de8d789f747328c3222d25977d4d38c985f99b85eeee5359f87e0fdb013319d0ed3c7e6550b0c0f9f623436876533e571c35e772a1aab5a6a11f9890c1d35f307ea98bf61fc65718b407dec6a9e1587b54d5ea59b4e762f376d93e771a6be9034da3b144dc7ee60639a764f2da663dd42745ac310de67d8efaf4f2aa5781fa5613847607d3beb3b8237dcef8a158c9b9ace7da0787df5eb3f9af14486655b311545a59b0c54720781eb656767dabd481ed31d828f3e171328e4bcddca0ef993c5acd157dcd6169d93f71b5c1b2bc5ed03d7a56573ef190ddcc0b3fac6ca4726e1dfd86fa0d8a2dde9adcadb0473ef33f0d3f8ad3b1d2939e48fbd784faf0dda8a95ed6a16d9dce82e6d648c4ae731c87dd8b141edb509cebd922ded0ec77354f295e9cd1956278aebd925e921b8b906e4fc4359aed0054c96796b91f5e077dc6ceec9325cc25a789c72d921b592297542fb828c5925e8c8ff7f))))))))
(br 139
(br 114
(br 97
(pk 8 34 0x256bfd50e2710abe933e46d33d34125435d1129bf68cee2e77992d3d7a0d1e884ade633994a60dd9c946e0ca8ec79adca2798d6fda1ba5b4cfc1735c344e12af968fd7292de65e84b4cdefda7e1393c3e29a6d75ba25d3e3eeacad528df60723c0af35b950df9c510105d2946bde27412698fe7a2a4aad21becb87f04946173d3b414c69e5d3b65c67258045d1af30db95ce0b3cc3b3f76b54af62ad13974243cdb0dfeb5d697221e928da429f58da6b7ed2ebcc4f070febf0c3b769da31a4cf58f19c96f33b4dd3c4e4357b4d2e5d0397c1ffd0c6ad63feb1f1b4a26b154b6e8958e987c53ce37a33bcd2e4b6f03ebdbf9f407fd313eed9f4fc037aed73)
(pk 8 32 0x412526c10da5ca43fdb10ce43fa15d635a98dc5e4d5ffec1ed3904fe1f97cd3c52b037f6371b5420f2917c7f2bed19c4e36cfd32e52194c3ec2ef24372805ad2d8a375fc0b268ce5636b5ddb5e29adcc6bd1a07eaf651b40b5fc756b89c1e82fac55b6912f4befa0f90cc613c46d8fcb3bd21a08ce630d6bbb70c76a786dce3690dc45f36dcd2361a841e3710d8cec385f67ea325ab4946d138abe910afc5226e016b8bc7db8b5c54890dcab700aeb13a46d64d0fc486b29adc02bd13aeb37fdc12b0d14fb4221f1d9d09ebd2903b5de637268da271550915683c76ed5fc5e5691ae986bfaeb19c96a30d39bb4ba1d67a3d0a93))
(br 111
(br 106
(pk 8 28 0x7684fed0fcba8612fe59256695e742709822799d42c578fd9364bc63f650ac33c6918031dfcd731f46ce64f2e904ce5406f0e0997528c858f39ec98c86c331c7317808545e91f28ef86c7e4a7351a59a7669bc745e36a8c178cfb38776a47b61f236b91d1e34db0dac8b273251c9167c61ab0921a6c2e1adb1f80282c2e3f6b21ae942b4daf8a7e44caebb3f18cbc865d0f5ddc26585d5a0d283fa35c5750627387075e1dfbb00b6dc3871447e255f30cc704a158ba7141836ecdaa3144b21f909b6cd69d3ea31d3c65d8ae15cbc591fa7d5ad39747a12a3130f45e82670f55857c78aa907f708fca2d56ce153aa30fe09665d6293c6c274fae4cfd388a63e92468676a14ef898265737)
(br 121
(pk 8 32 0x6a7d3f35d4b30bb64f8f89fbb59ab729a8c4e25613b5a672093d1ce58e1ef0976ba3ef6829f6b4e24a5e0bed44e1a12dd0dcf9489e3d371d25d4f9180b61a7cfa35c2584f4ba271c966919fc31e6a7f775e61a462f0bb6d8717c1f1b816562a36b3572272b82eb76fb4209b83228be9ea3298aa059666ce9adc5e36abefe06f9cbae166814945f29add439147f016e63d0fe8c6a743f9b9765413d2ad0fcbc52c3af36cae9187936c19774e1f82e3d14fd1bc9b718beec91eb8a90c45095d83e37e1d9845486d79f27c2f86eeddc53a335eb40207b8934ce2149a01878e5ce650d6b8d52be356a845486960d364fd46433b987c46d50e2a1b0fcce149f8ab543c3fc8d43b6586fe3ca15870fcbe564aa3d3b192315532b7158bf5ea315c5)
(br 54
(pk 0 0 0x0)
(br 97
(pk 9 25 0x129e5d0c6769fa986cdc136f13efe699543f1fdda77d7f2187c07e7e6c306a65d18e2a917b47f7606f3f0a4b2f89f3206c7eed0d57cf5f61ef4424de07eedb6cc2ee12d8d7278c7d4f0875c6535d950bf6e5d83e0f1fdf44a5426b76e97b618164d1bb986e3f253e82cb96f61b6c579c4c875e73be2f8ce7e1fb28c7da13e20c21acacfc9abf8a8d84c78dacb6c672532914e6ed5bb7ba1cbb26b78855a56626509f16a9f52ae4fb6d86d5e6d12dd604d354cc3b736c7f4381636eec3c132a31fd60b83e7c02fd3704fb4ae3594db30ba205929754dc4fa05370fc6ed546c31eeb07f3f310699dda121fdd93e54fb9ad577cd6437438fb1e8cefa27f580fcdb348af8c5435f5b591553cedb73a0be6eb8d0ad5252984b2295fd298bedb3f0fc6f7f2eca9da4f3a4289a3)
(br 64
(pk 7 23 0x15eff7562bec47cbb9b0287f59cfbad061a318d76a3791e4a976768fe0aa32e88fa7bb9f7ae91af7c026f4d9664f7455a23e5ec77051390c2e2f1dd75ae1f3ef8fd050b6e10bf6eedb15c676f7c4fb6985d4395a0b3d86af)
(br 79
(pk 6 19 0x2f6985d830ee27c4e3236ba6cb36b2991de8cfb5d7398dd20289c21d615fd9a7318e338aeed255d949fc3741af0e53ccf)
(pk 9 33 0x48ca5f5ba1aed4119c6e263c8145680dbdc4e1299fb006cf28595142ce99cce33e9fcfbce0d9b82737531e43e1df01e2a479abb63363ce69f4db4c1f015f66e18fba074dee53e29ee875ad8cce70a34d4c6114965c4b93599c4ddc1fcceeeac66dd39ae53e0f848aa2852eebacb322a15aaa65ce671db80a456db1e375ecfbfac77c30a42e4d008bdc49478eed3ea3307c671df0ca0ca6ad2298ffacf8d5f1cb0ee2db07cfe4c4b319da61dc6e465063bdc63c629fd6115dd2356fb618c73f8f25763209ce631729af3747700cb34877d8fe3b9d48375859ddd9c6678ee1f3ecce68331d8a3663d156e655781a4d338dc4c773190833b1e18af4380d05773e3e107c7718e8b1df1f99ee14dcc8eef218f6e3be19f541934853cb0d32d54cad649433ee9db9ac631806a639c495df69e1e8133f9f9cd5a2997885ce919c71491becdc13d062ec4ca0ccf109661be12f64f15d746c88abad33e87ce247c62879b8ba3fb3d3271d70f6b455dcc52bf49f63771269947e1504c104c8c453f0fb776eb7615372b738d813f5a99f6ba3b8990ac6c3a3)))))))
(br 106
(br 162
(pk 8 25 0x159d236e94f5185d7ec4e1dcd16765ae1360cfb0995cfb478d715c07bdf367673075e3bbbe35cee9e386eebc055d9768a45f48131ba7306af0f306fa4e35c6c9f3e279de0bbce9364defa486d74128313a784d46478f1c9894850ef4b04acdd0d8aefb9638ef229ee2cb5d3c2b80c48267d93906bd26a4678142efb2a0f45e033ba8c78d26452e9f69ec54cc524e00fa401a3c12ac0289e0d7987279b4930c2dd5c81e373e13dae246d32b06622f1c974ac7e27fda66c57491e0da0cfbbc1b1d2be09295210dd5de1330e7c7f42a4da81b3d06ddc55472656ccad3996271d7087b3313cbaac1baf14964273bff67dc137)
(br 166
(pk 8 19 0x24c611643c151a2395d23179de008944c9e6e0887b6d11f946ea193a5765060d985b7dc66332223d259814a0c8b2ce998487a5cc66ef08784bd17293f0577b48c576da8f1ccefd705713eaa1b31b0d7a5cb175cee0c95e47498ee25bd83f3d4f8205fd9aabc250a5c7d257d4906f42e4f1dc251e11499df543f28fbace93564cc787a0a28a46e82639d26a47bec255f5c8fe4e3a4888f93d385469d)
(pk 9 32 0x6384c4e520f1eeaf93e0848cead1e958d9ce99aa505b20c97904c6fe0480fd03d046169d260030ae63956be832a3b94160bc3df7ada1d293f18ee81864e46415fc7e02c6119cef4b03cfb853e442d5b4cc304bfebb0dd12195cbb278c46ed92596cd55abb57ac2e17d95834fc2e31fa1feb948428f3ec9ce9777f669426ccc8fdf4a5e625eb8243c6f04cd7d2889704a4c50f03e42cae360694c28ddbda8e5b00e3e7d3671b877ab3f3418fcae1d79a360f71bc30ae5e05847940ca565159de2b4b95cc494023ad91ea46746b40b017ba6cc99aff402d7b1b145f90bdc6b1e2157de63aa8e0172a92d86d3bd2dbc2f35c4297bbe693dba22d386c7d731256a117a9e339ba9d244fc1b7d52214fcafb67d378daaf153eeb8772274132757d764f077624b8dfb1e815aed52be965c65b124ca57d04915ae275e825de2af34f0e9bc102677a4821e4cb5c8f6293c7abb2507ab2fe278907b35ca6550928a9f634ac638dc650d7781b8a2657214348a777d06457b6b999afaafba41e392b398ae67b9)))
(br 100
(pk 8 23 0xcf76e282b789977d237a997fdb4bbdd108bb05af976191bcda33c6c5682a881ebd937f61ef0871e17df3994f06e9bd1fcab1bc2bd0955568da6a732595a5d232f63dd70877624131beedf60bfa7ef8f9d5708dfae533f26c0e2b848a8aa454bb842f6bb3f02af572a6c66db4db7a4d4a1d71381ee635398d2187edd6b695f2fba44e3717b553646108362814e91bed09fee7c52296ba19885f719aff60f144fc0285f3f530bf9ce75cf1971ae866b8283c7f9061c5bf06638d615e7cc18dcd84bd76da6bcba7c47198c4e7974f83c2ee6297d9387e37bebe0daa9f1a9ab48a2a245ccb8a73e238973619dccdb49daab37cc3f370265dca2f37be29b04f69361e9f34ea66adbf7cc50177b2c21e9f298831ce432c701755311cb3e1a7e0cfbd9b89c1)
(pk 9 27 0x1cec350e5ec7f04eba64d70f9b3d23689df6ed739ac8a2b94d3e073f1b8da47856365337ebab4e656f6a876a05e14c5a6918ce6ba9b344e6718bc1670a362f19cfe52c39d35c0a372ccad3e3689c74e6eda1214aab5c2f8a350e8c7bd678173a2f4fa18bd1254274d98a1e3d48dbd849cc6750efacf2260df15c958163685752792b487326250ab7ecb670b9bef89ef48f7293543b4e4b7684efe0510970cccf9e71fcc47ac33f0f4bc8ab93989c86bf83e9f768add80a21a97d848dc2bb20c05211fc9b3739868cea1df589c12465cb8c163dca6a14de7067c82c41ebb092347891f15641fb20afe47a59343afb5ec0f17cf2f3584bded85f4fdd8bf89732083c8ab09cca4fe5c6bfa0b41ac2526e412f0dc7f372826236b542fa3b942f1c25e5b3ac7cdeb93ca5c21c45820877f2db55f9f0462f6b00a6f426994c48bdb14d72325cd6b9732e78905c6fe26172b9f22b0cb67cb74453154f85b689b137914d86507ca09e3e70de81f7673711d4caa39aca1096f36dc3ce5d8a4e85da77df2d9c38a9f258d8bd1b990e96db688e2d94abe2fbed4c7551cc836b4c8d60b8da5b89ce09f91)))))
(br 121
(br 111
(br 106
(pk 9 36 0x334a33b8d1bcac9659b55420f5c98e458aa924b35690d421ad93a2ea915fda35d69b61a64d3e928c9ed43a672d8de8a22b38d5e3d1b08aeeef822e8d8cd8f25a6c8a77d32e591bb4a4d59a49398f49e3383fae3bbe938ee3be37139d15586995190dba1d33b19b2e233891478ac3db1c4bc363f89f725109e367a0587a1f1e31140619dceec4f18cfebb22cf8941b81715836f6c350861165c2bf89c86d707928ce0361e5a08fb5a0d7f288ce4bc43d7d523c746993e9c4bc7ad72884dd9761f3835db7486d917928cf46960bb3f8db6e158c33b99477217448c140f5d56f12198d11abb17929873fa312356712f31b6492fad41be306eae6c1aa41b0d5091605ae5dabbd70dc9c9b33848f18060faeb3a1c46c6f33d29fd380f0d13ab2ed2b0e0f8753748d75ae53e57)
(br 98
(pk 7 20 0x1b9b8aeed0b9286e7eacb327ebc2b772f1dc680e1f38958feed2f67a2a248ff5c6a2477351fefe430dcad3e1a2f095fc7e4a39cfea62f81be7094fb5c7e7e438c5f2b1e34b6181b6e9be14e7d555f32f1324947e571dd922bd0e1d43919b2618c74d2be92338a86c7e52e22b9764a918f55ed93e3f15c5ebf8378b64a407375dbb4ad424ba7)
(pk 9 34 0x27b25df0d9b20f9f834ae25ae431dc1cc92fb84e21e5d3e8ffa5438a45f3be28ce0172327ba54c4e64beb532494f456c5389a9ef683fe72907c9ab95fc7236bb494d2fa05490fc01b52d9cc5f358e69ab91a83e52e23fed0f56700b5dd22b94436ecaf618e5c252fa0f974b3a46ed26b4c0a271e978bfb534fa4dcbb3e89326465981daeaf6299ee91b9509ae2dd2b0d1fb86463386aee6e1386e299abdaec3f6bb8a877d6c3be37d709166bdda48ee5ed64eb4e324925b5d892ac919f83ed9014df9c4e15ddb519ea648cf46bda39349d205fa02dfcfe3b892d45fd3c4b4f6e698ef928ae29684ae6e9178dc7e17f748605f1bc28f5a8bc95ff2185921b95083090745f4f3a725763d1ccbf342a2ae2bb837776f6435db5cc3497fc995722f99c2fdb94da74509e3ab08f45eba4d6ea872f6b76d96e674c8483793c946de20590b6130d9e5a1eecafe619b8f1b1e7697f4e2919e6c5433bb8a0d4c11ffa5ec1e59b17a4861230bf16c895fd7252431576e49864f490a0cfc1e3a3c6392561dd22fb243dfa452494d7f21a6cfe64a6492bf9a4fa7e12b76a0eb9c7e1ad48bbba309c7f0d1fa4645ba5762f9f)))
(br 88
(pk 6 28 0x1a5f65984e830a226466b2ef0c5fc5504c8fd60858d27f19ce6e7318249eef0831b8371efa8bc9c931bf4928beb936ca5f6ed709a572d9925cf9a256a27a99ea740e2a79)
(br 107
(pk 9 33 0xf371bd74891f128646d3568d6c924d30724737ce5687dda39f8979831158fa4ad5136f0bc91697f26fd8a9a9ce253f28948950c1f16b1443fb39d4cd455b324692de0b4944b7bc5b6d9a6ca2fb35152294ce6ed3685b3f39c872307c543f48d9ed3bb4e86b919231d6db885235bae257c90686cd67e48dccd4d94f6cc6769dda243fa64a660fa4d4249ebf9a66d37ab0b6074a2d9f19e3eef45ff898a75364b15f9c6d472f534bdd397f60d3ce99f769b9ce4e6915a3a4f17f11bb6671354a5b0bd4d72359f0bd4bb4f448f845f1b4ad425ec92072294c1fc8f258a4f4f949ccd5d22a276cdda69d73b462f49d20e2d7383e453b4dcfcdb0d4a0daf416290fc1c54d67c56bf9b46f32b6d278161b18f9ff4985eaa6ea6335154ff11234a244abf81e24920f93df7dc392749c387ad12a7db3769e89cbf87ff7c4faeef354259b00b7b9a8fe554f912ec9b7cfb35c6122f3c8ef3d128f7343d0f4c9444e6611e8d0ae3d24c2b5eecc56a9ab4c1e2bab44943229cd2ebf87e24753efb178de369153e7a429390a6e61dc2c61eeb8bd70ab40b3e49402e52593efe73919b3e9f5)
(br 117
(pk 6 33 0x1cd9b2322ae45722ca69f2d949acf2c79ab9c6bda258cc5e157a41a7ee14c9da4ed32181ca21eeb8ea152649)
(pk 9 40 0x3be7e491d15dda9714ae9b34784b48779f83c74bae1919ac37d3178940737768bcf477a288bf196c5b730fdc33e22d26d33f83fd1b504938f8cd4fdda5b3b6ec4ff59a9b72b6d42d3af4f43f9730d29b6671792d72037b323c5faa5700924e62464f123fae4ba27bf8923f4507a5b5645804476ca848ad51f92b6691cf9ae3d23dda4abf8b5488a27c98fda72cc0abd17a466e07b87764917afe3748c16afededa57ad777e297f3ef69291492c5699741ff107aff231787a6e34b0c9cc33489eec0991bb5a6bb2947d18a3499fd85a6c03295eb66bb27b5ce86e6a4a919257f1791fc3ea293587abaf2317d44a92272f6feb923cbfa29a73707f26fd61aed8762b848a97295e9e9ea5e519ea264673038bf32139467a136e3b4572717a847e5b61afe4a0769c6dfac8d8c27cf4bfc8c4a5e5ff148a7370fa9240e3a275ba194c2ff38e703877b59f8066991ae4574f8aa48dcc074ab0bb4b639351a6d53e075b98c2fe71a40e9a6e4782d77ecc37bd5df489391b9db31e9538afe1a5b29addce635d90c0e2f1509fb)))))
(br 106
(br 111
(br 164
(pk 7 19 0x124366a5db1127e90ade6d869782528c7234f843e2561a9f0370a0fe1beb5d66784c1194432e8161a5ece957326783f8a18c9cdc3726f5ca886c4bb695fc2f4ad36b8fcad3e91e2848ddd227357d65d13)
(br 54
(pk 8 33 0x2e848c9e9224abe22bed375876206f12f315233c64a2b5234816081e7a2917fda300c1f13c82a16f72e5bdb6d54907cb607fe8aebc0f974938618ee97886947b762ea462407eecb6622733d23329758a1a2f2efb421c1083328f55a5b13bb4c6e494bb2d1742486591277b39beb990ba158d9f89c60e47c4cb4109d8315c16928f7260d0d5a137d1ba7f3d17d183e2b4ac96b9098bc7b4623874fc1f154e65b61c28614fa64dc5db1577a461e15c259d5e3d2cdaa83ca41f139fc63aecc4519b91cb67c995b6361aed4f80612f8c5521916c601e5a827cae46cfb8713b5df5928f53201849cc5e0f84c651ae931b6cce62b0eeb)
(br 44
(pk 8 25 0x49314af6c17489c7a6abf9950ac780467cd1b9c2458ee82c64b1383fa4b4cf9669899e1ac521c29a8d66c452d4c8d896526bca0d120d730ee3615c5e22911525a619cf449628521ba477099b819126abf9cee41d628692997b402311b12486599884946e4854b124613983a8a9b2499c415203144243e6a41249f8acbc1be27d1fa14f424ab25179cd8f19dca59bb2140931bb91e7ce93509bac6b8f6ec2edab6728ab46fea8712715046a2420ce677c3)
(pk 9 32 0x6995885a334f141aeeba1d1b91686af1ebeba4c612248862737152d1b8c1e0550b1990bae6f1fbb4355e99007d2153dc528da849f485c55d612432d30e621a7d0d6563e0102d8cd8f45023e2bbcf98dba8ed2a62bacd4ca39094296c341f6d98d4205e6827a3671842b7e2dfc6c945e2b15ae81665a7acc6a100d329b21a7c7a59c352eab31c59c3e188dea97f2c863f481e92c4956dd46cce307d869f398bebc625496ec1baa64140537014b58662af28c9c45d728f198559c657a183f18ed2c3bb2ed8c622434b17d093183f346c121f8205bc42d3aed1260b559a3651aedca4bdd2ee7c34a3058bfe0d9aaf6eab45e863780cbbe93143e215258cc331b52ec4a7947065ff23a8513b5a5b092dd46e2a96d5ae918ff4308213701728efc4724a3d1785e4f31633354c8d02405d2a11f8f4945e185ca39d54820a9246ea3b5dd245a290c264a747a2f7c618536e231d32e5dec5ca2b28771b2387f952626f08e920fb88ee6ea16b22d1d456d728e45ebad724a9666b984917995f5b7b2f6badbaed8e3bd9c595af8667))))
(br 153
(pk 8 33 0x21cb95c024b11251fd8a7304f09b842cc57686d322b7b9fc95a8cc1f1304291a4111e24556a5ce2c6110d9f84449822627893b41bbb6a6b9aab314adb94a35d0c1f115d9249e56019af0861a9112293d0d83271147ee191d79233792e35da52d950972c5e62f7d95928fe8c974726d17a1478a85aad06362245389fd7bb47f09b14dc12fb35fa3b665a99ed5619de22acee5064a0d8d7d81572a3159387f970174e5787d5aa104c8c6e099c3f6568cabd7615dda4869472ea3300c522609267127012ec1a571ff29c482d356928fe929e33cd5075c4a716a8ae360dd0a5c6e860da05709661b13aed36c5991aeb8368666c106b99f6ad6239d1c3f4909257239720231dbd8372624a7deb4800ebd8928490d768f)
(br 160
(pk 8 30 0xcf1f6d22486f315c235e79dd83cac3bc6af444b64b19ccd775cb7b2295151aded75b0c1e9192c1f175429dc2665f608e42a93619dc8224235ebd04841aee64afcd99b471d5281a349562857cf353e0dafb4eb9ed2e5f495f69e0969a3ced19aee541e56397d6193891a5c695be85c8f337b572c4ba6a17304ea239dd26cd19d8f2548c029208c8f6c0d972e92bebb4fc4f4f8fcbc15df5b72321a8ed73500ae5daaf1ff49b68ce9337)
(br 97
(pk 8 30 0x1109efa9ede2511d889f3d62ef8b7506ca847778c5941b2c9f5766231d7590d5fcded63c446717649a7f68a85559761e49a519c6b94c319f6c63aa08ee52e0dde804a4967a579da2704590b0657ac78a8ce3f23e9e4ab9008a43c1b4b378ba867ad31cbec9361888ce4b00b547ed2498ad5e8a0521bedc4c67419d144cdc24dd249969daef9de3f065a55e2f644c616e1bec9e6e2b158dd769b6ba5ca426db22832227e4312611cdd5f5cb5cdde22d89926efa5d8d107e14270ddf24a2d7c6c67862a634db6fb477dde7b3e07958436bd7eccae428fa36b91d709f7c7e8a011697295cad24ce19da42778d2555adb23c854f6ba487688d4763daa529700b9496b96d847339e83c74371b5d9248fa3)
(br 99
(pk 0 0 0x0)
(br 157
(pk 6 21 0x1ae4c8db66bd385a496bc692a2bca9ba85f4c4ba8c85d914ba59da487c25a3b974aa2f6da93851ed308a783723)
(pk 9 37 0x11093675fc53ef30b8e5420f7286b6ddafa1104cb9de23ef32b49af4c705463fb5cef862bc3ede6182906ec13192bc4cd9969b6557d91e3cdb337270057d971d442338af05e63f2b1fcaab34471c8464a436c86dbc50a2b90cef866e07f94c32a92db63ab976b486e57986339bad86edecd0109f97168fd6c6e4b8088b9477db43f653b48e2d8b4466a99db67a24c6777355bb2a1545b4fae4a24f95d2812a130e324508b5e26865d868ce7f2552ecfe09154f3c52a62eada6330f8d71444cab0da415caab0849ef041577b85632ac821e1505421e1695858cde704cb0aec856b53e34a51ae544a84b44dec3fa03e3f3193b8f733c7f28da4030961c127133dae20af9a57e184c15ca7d88224e45bb5466f7d5e98d32770d958c5af33d26547b8e49f2b2a9b84e09cdd0c77996bfd8ac1f3ecdcfc04e1c12b157daec4e5a47986621222131b92d7247b34f54852e14c888c715c525a4f6900a3247bec37e18907ae8cf1e81b5e13ecc1ec1a4f0cee3f0cfafd3509282707e0b148f5d8fdb7c210ab0ae9e2da858a4f3bc72773735fecba4b8dcb4bc62f11b805cadb4f91ea10793c4f23)))))))
(br 97
(br 105
(pk 8 28 0x42ef76900cef5b884c659c4ee71a74c862a4293cdd486db0168cfec325be3fb81efade17e92c025f16c7ee890d7b15e6ae46718c6c3f3e9baddf19748f13e0c37e718e5c3a4527913bcf44f49b98ae7d00b9369490f41c3b5e34888d2742e0f8bed57392846bca3e900c54e7d33bc4e430386b3c2118c289158d3d2e27a4c5403462791739de7a1ea18ae49d98c331804b38a81d5e433730cf575a872f61a51f11dbd80d2fa29740e3b0a77cf81b91455b9744ee76cc862a07089e898fb9e89)
(br 111
(br 143
(pk 8 23 0x2616f6cfc7b8aae43e5bc511eead4ff47c6fb0b674f58fc1e5a2d5fa6ea58559adb017d13ea6b5456f6d853d6940f99c19cfc3397f88360ded92dba13e7136366acfa7ac1bdb52568f72b529748f86a650a3fb84672299e0188fb30a7928a27bb54bab8c51b0ba2e252e75603c14694f583cbd89ee7e8fb5467fa4fae9493e3df15d421c2312f9c78dac9f8e71b4de273fe0c3f4a4b1df5d1f60c25fa9e47cdd1337)
(pk 9 33 0x37055a46e5162e926f34cecd7c85dd1f49317dd297b0ed7974bb4f12f2994136189d6e4a1764b3c5c9b9c9767c87896373f1a56c5b250be986e63aa3b8463f3483e5edc42784c36d3634d99eb93487f77370df0c14335a5dc7efbb983f92cea42c26369bcbdbeb2c146c24bf4e24f5b189f9cddac18b2a39f5a43a1bb957fd8fbf7659df707ae3698dcb62499c4a965df17281faa651f5c40b299c255f71ba486efac5576b0b5bb5494bb05b4976ba155b9145dce74fa6d047fb54892fade08e0f61816925dc2b4daa36b987f18fdd93c9524b39c99afacf39c9454a66511f70b6dda63af15e6efa527eac375d8de7e76b3d924a570ff5c243409ed2d16612d92d5e5842c6f3c6493b515a63699e51388957ab1bc0373334e2de94175d1f1eeace2c4e6b0945bdc3445edbb2799ed7029762417eec3586d72285d6102bb49b5e0b1f7621b3f18f442510a78d5eb92e56e53450f1f387fca4aadf62b1709dd8950dae67a904a8c0ca5c9027e87c2dd28991b67addeec2667b2413dee59c1f57b48e3f66f7f1f4dee731e497b15c13fb28e6e0efd9a788a75e561feb803120fad3ed5ed32517c5714c4d361d5602bb9f677699f))
(br 107
(pk 9 27 0x14c3f15ca46e43398c4de93ce34892a6c2de663e7ad64c637fb86e569d398c7da2b8be1a4a6b1e8dc0a4957c9efbbd2f58c1f0f6ec0ebfbb7887e1aed07885b33185c749e23ee10392ab0c66e620f9c4ae6cbde11fd765e9e97b32e938ae434bd97a943f3d5fc9b532f4eb879c06d306fce624a8607cfbbd69852b5a656c185c352e29804a52e7a2a4790e7c374f874539f3493f76bf9f90c8976997d6f8c9aed2194d3e1ea7a280a0f81dc21ea9924ad7f668690dde14dda5d725699669cc5739c69f77f14a19ff23f2b1fca29229afee94c8f5a5a60df867c1fc454f0d4ba877dd727ad312eec3aac5724ecd9e31075c27ca7cc64b12a79defba5cf4fcbd9aced56b915d5a25bf9cc52052ff2e3a9f2b6f1217a9f14a59bdd8cfcfe5aa058da6f3d0f70b6990c24e62b959257fd7)
(br 143
(pk 8 28 0x30ca7b607f8c7e776a836a46725ae5d25d22a8dce2277a7c5fbb15a49a53bcee6598f68959ed55c92d3e13f48decd07bfdac4ef1312a90efdb33e49c2316351f6847feb3cd0c0317d8f0a7da0fa8f6c0e15268236f4a1fcdb9c4467fbb54969f5cba53c137e8ffee678caa4679d698a974b08fc35a6e72ebcd8f6d9ddf4a43c2298fb5a6c796cd24a52c19dd88acce4b5ca7c4ee93f9b6bb4dd13112be20ce9e69290d8617091462acc6e2e94fde86b6defde5c0208f84fed3f63c6d254b9da193e8194f2aaf31fb1eac565b4b1954b541e7d278089fce065bc93bd01d3d7830fd8667fb90d729f3bb8ba4ef37)
(pk 9 41 0xa826de338e40e5b798f763feb0d6179974b63392c3bc4570d363da14f34721317eff761fc9c313a425d9b558ad9401874464b19ceebf944571c9bd32ab26e5fc6ecd09d8a8719cbda8e6f778267e710dfeaefec2e313373a81bfeafe9a12fb1647ea385ccaf32d8ef6e4b543e84d2496f3144ae653796d346ed51d1fa52ec4b92342b32b0d5f1cb885de6521c6215596689c35aa6f4d39893760212cac8af32ddff9403f689a00d37762fb89f7225c6ee77b2524cb7996df6d63bd8f1f8eb618ae991b42e3900813c9bf874a8d6de2d9bb565c3751315c5fc4c134a31df5832d5014dc4e1a64eb2a6338bed74ca8c46e42b678eadda6a30bae323cee63b609c9bfa37b49bb712ff93f70df0dae121a453b9de364b9247449ed6b949bdc48a3fad00aa47cdcebebcd2e5b3296715291b4ded50ad34e4570af7f25097d8e634fb5f19dae1b9592a2163bc7ee450fdde5fddc3fdb35826e6f4391f8feed9f10a7fe9690793db3)))))
(br 117
(br 143
(pk 4 12 0x27fcf849472fa4d6d8bc24551f87ebaed)
(br 85
(pk 4 7 0x1147ebf849496d76ed)
(br 99
(pk 4 7 0x7cee1323508fdda51)
(br 161
(pk 5 15 0x39c269725d7eb896ec923f98d460527bec8f60cee3f)
(br 155
(pk 6 22 0x15e12e70bb7ab4ca4d79b6c9e22c498950a938e4129717d7a270f0a1dbc1424b37751835a729b943665450ab195e2709c19045fa11bca6cdd70a81f5e922fecf3f)
(pk 9 32 0xe62e5f4424b4a920352dfe5de64f1dca83e1dd24ed1a76f113c48ab1092d202cb8a83e576ba7cad34924fc311a0f925467709156bb7892194197bedeefbe7f2d64b38267ad906c551aec55228fc6f35b0d858bab9d2e28a9f363318b20c2337be2a6f9c73a1adb0d7f12dcc23f330b6f1498d84532f865ea94184623e0bb15db3cd72ed4e3339c5788c7ecfe4c3123faf3cc52c56617e8ccbb15420c5d58a62e2c2c7e9733c948a2f9675fd8ccb301811899dcb3299fc5790c21c23569f2e27f25d80d44b315ead5137b5c4a8cd610a9fc234585afec663f050d7518e3f19ec45de62b8fe5ec4700cb3e0c298b3d7151f86ebd240b97c10f8333cb373a8c0a770f8574bbed7a0f8aafbe451ccbe096a8ae53616b0829665dace4963360fe854d3893b88e5d8cf092a599dd4d7f2ec132b5ea33efde88bc314cee1259af48a59df7d5a6aa9584b0d7f08c31222eeceebfb8ac2e1579663f0514c0a7f1c2a6bdfb04e16d304627c654c6fb0293f5edb2095c83c4258327005122a914a6af584b3017cd8cc5f13c12bc3e0be0c7e650f))))))
(br 88
(pk 5 19 0x4503a7ca649337e35fd4c68f8aae9442d8cd6e4507cc6ec8b18e436299a53deb51a87)
(br 107
(br 159
(pk 9 21 0xff15852e27eda4539a7dda6e37b4f62bb03ea64b8d1380719d10b6f67f15cc58a535d898cfcd0a3b6b35da23b9434adc5f6a467a84c7ae0ea966b81367b646e21caee55a1b25cfc00b9a8837ca4b1d72572c3c466167b8949cfb524bd07d83121237371970bbb496db424574f986d75c8149ed3a980d2ba5d4c7e7b4ed5b2e4dcfe47ae514d2c6dbc22acf8670dabfc548af884b6a45ecb601768d19c966b238c1a9359fcb125d8adeb1b9881cbdb8fd8e213b92588e09a986d250c5129168e66f149bc4eec9849fc512c149f0ce96567f0573f2a4afb4510f54a514878a5b33714473526f48c0acf0fec40f14ee462ad24e739f1536451558691b5405734f92ce7d54d77c6452ce2f8dca20fa98b65c4b977abb348cc3b8cc4974936d524bd7cb7c4d99ac4bed4395)
(pk 8 25 0x1b32b3110d244a0db1385b334bef8fe2d159fb6c623f6ab9c1f2c738a1a4ddab4ed3d0f57abf8c4fc3e0998b663f189e8055a977c8c5b32d995e62f15ea9283e1a0113ab47a9e15a7e1a4d02c022739afe4b7a43319186cc8b6d36d56a12994572364b2197fed1689ce613372f52313890ae492a39969fafee7253666e50878e26faa1693d0cd99e89c7753f62b90dc3e01568d94a4362b66251eb14a6a44c6234245b00ae4c6453594ca41f39cb4e71369c25db2e1f90d2ff62b314a6261a9184956f3664a624bc8c432f134366e91cacdc1b8d8bfb4218bc6ea60fd4c3e4b9fced2a075b01ca710b05fb3010ab9cf82fd98fd72270d3581ce6560fafe4929d7))
(pk 9 26 0x70bb55a6e975084e86d98fc9443598d643050dcb66f359b4431eb84ac7e07eff764bf487252e11e9449576cd0d6cc7e120e2996ed63599c8635cb889db8a70cf9da82570dc4486ed73149e8c5678141c73919515894d6368e706ec7eed4b9766b6f1bc14d9a1a8769d246f1b86e4f3f6aadd8ae73dc18da2b9ccc197983bb2487e6cd240ee717b3c4937c8c739ba507f23256cc68d61fb987f2ecd17a461ab773c12ec7f48ca8d2860144b6e92371a43e5da1a8c3728f4e0e2f1340f230dc567cba10e5cde7a15e713037e282ed15c351873629bf38681cd64e209240ed201c4c7ef373584696cdce976183e7f60c37839b8d24edb0aeca25411ba18bd4968261244bf44c6d2ced50160e97748aa46db1b313319f04cf4bad21b5e93ccf4786ff6d7))))))))))
(br 133
(br 155
(br 153
(br 139
(pk 7 19 0x15c488a85b20998b9cef27f8a8e31f31ee2f38ab17b4baf2e9cc626acf93e723f508368a57fe3892c9edefff79de34c4bd4784c72f32b18b781cc63fb5c964f7aa0974da37837cff7)
(pk 9 33 0xbbbf8ab5263f0bc8add462b8714bbbf249ec6d72093c7b8aa36b145ed3f538e2cc93fe5dcc094b5e9ff42e23dcf90b95537cf8f513363fe851425e4a7dc57417f993feab31de12e4b7112c6a3c959cad3bcf93258dea369bd8812e3938588296e2ff567df6489cfe49e23ec51ee2f6b827d59e3550bf1e7134eff78552b33daed31ee3f3bd8b0bb64de7ff17bc1c02b19de8606fa9ad6ec7a8e4562dce9f39ccce2c598a7c47d3d659ccf1ee2f1b5ae478e4e643117fc7f6281cac4ce7fb9284bce77b4d337bdea6350b6e8eae569c2447ab2783e25ff21816270d98304de90d9062f89c8f099bcbdb4e0fbfcc6f508627e769c26ef34c3612f54f1429befe230c8f21bd4b3319df7a4f1386df226eb4537797593837a6f57bd42434b39cc653110e351c77eeb946f6b7dc36512b7f84d5a12976210ef413a10915b12f6273ee96e638fbd86270907c43630a0d8c03fe1304ccce773110af2f8b15af58b2ccbd83e4f2188f2713d88a626a39c66cf38a64a29fe1389228a3c2509f929c32ee223fde31090d9cd2e344f097ac29ba70a14489c4df79faf))
(br 159
(br 139
(pk 7 30 0x8bae65843aac94402811386908b47ebefb4ce62ba7cdb2f1a6745cdd97023e2ffea162f84d36e89de214b8ae9f2a25c744ba2c8317c235858fbee4b17d69b613c4ff0bb100190ebb78efa1218db6ba7915f1a05a7ef1b45ec8ae11b56ea163ee2532184e66e7)
(pk 9 50 0xe2e8b64463dc0b22c36bad0a3aa36f7616b7a1d8a598243e45253bcb5466e160c679fcbdf11f0cf2a7a1f790b7df2aad69c7e0e533893af40ad704ff8273e7380c2d7fa66bd6301ddc44550e72a2f9de26e39153e09bb8888ebd6186da63d13877eeffc9094b5fe9e7389c2677a66b08bd5a15ff2598a19fe37b165b191ce7d272d7ffbdea2858d6d85bc4c615778efb08ae05c74f87e450aabff0b50cd7113d18ef41e86e4bb8ef7f95412e70186d154f0558cff2dfb85a4a2a958be320299e439987a3df6b88a32fff7bd41aff165eaaf9459ae3a7c5e45464ff7aa32b73bc347aac1a941bf5023d7e804cf2181c945421ff648ae32e8ab53e33c7a567e31cb9bf6c563d31fdc1adb4fbd6841b8bc31bdfec94bd5048345cff56fbbde2b1df09172d05caec7cbc613b604e7ee305c46b0947369a6c49f3164a32d527002afe8ef2a8132e569609bde8a3fc5c96fa2cb1f22b6e858b73))
(br 165
(br 139
(pk 8 33 0x3a4f26dfaa8c449632b8fd13ddee71aa14cd2e396d915024b51966f55b9dcbd779e5a623ef1e41f6993c5eaba854609fa984e969aaef936c96c7b4c0ad7adf1bdfae3bd46775b930b9cac8a238a379f4f4b39665782b4f199c714ebc467caf1bc6838d91aa304fa88994e8ef03914456f31adceef527fdf1bc753e1c6217173a8d6ed70398cee266c95e75f5d17df307c5a669ccc9ed755f84278eeca7c72f33bdaa213e4f30dd5c3b42fbfe2f484ac96fae2d73ba8423a62aebdb1adcdea3fb8e3f49de09bd5d)
(br 146
(pk 8 25 0xba0f1951d6eb8d864f7f80e09ff40a66c2ddc1244e7a304ddf1f213c1825fbf9259add71b0b03bbcff4c262c8c89e108cc946e72d258fbecf37a66acdb258e8ba5b420904ffb0c92e39bd42c955d143a16b16a1c0342b88bfd2bd08f86bb81d5704cccbac9d3142e799ba4e7114f284bce2260740929035a4be2c8a63d8b3a739fc17c4502977f83e0774b30a146e9853bd34d3d863fbfc1226999de79e11dee7c6630ca64f1a27a5a0664099b384ea07e8ef071b163adc7499e5b6c30d73912daf02276bfee17a0f9d25b2412a6c31d613210d0b4a663c6b2472996abcd422fbeb0cadd1c5807130836dbc43b4607edc03274975e5d74bbc7917fee773d)
(pk 8 26 0x1c4652bf163a1b2d117558ad43f4e2246856e706edb8e4d4648a813753fe642624a3b1efbee39373e1a4a32d68a1db71d3e452a9f606bc962e95722094fff8558c91533365295eacef0f7de2ae42f9115bc1c9980325d688b57232ff4f3253e7a4faae3d3795467d0897ef495a920a73f5ef784dd24d3de0e2b1ae3bee2f541b02cebf164911b0cab95caf0d2295b5c246cc7ce61b7bd4af4667ce91330c3733316d52a827fee3178fe4aad2f74cf24b39d8cd37131ccd78c73ed75baaea33b824070dd5ffc9f3bbfc7f13068896674ff554d5492e80513ea99f0811888e9aae23ad42564b1d1b24bea7cde61af663af5ba8d196b95555dfe5dfb8a315a7bfcef641e19f2c5748fe6ce9933a12e8de0e1334f25ea8fee950a83267c27df3d2511f2497b2d)))
(br 164
(pk 4 9 0x63c6a3262f7ba41736adc5a4b)
(br 180
(br 139
(pk 8 25 0x12e24369ff5171a6fbcf78d4fb5b64dd132832778b2715c67c8df4856351e0fbd3ef1bc66388da4fef9d24d4ba9834e236076d85caf346f26995b277b4cad3e17227de10982e549f09fcc212f2b04e984cef2aa71d90e5440b1db24ff4d35993f421170659d42511cae369b1ff05e44c7ee4f914229ae77bda70baec826810f902b33cef4961378be7c4d95327c47fc386f78934bdfb9899e1ff199583e137a92d3eff8574b579ca2599581c4e2ac397b4f83e810a89823537abfda7c833a46d1889bfce6e535934a64b2b779ea2986c46f448544e05091783e452418344190b9894c44cbf467a4cd6999dec51ee9b7f9584e77899a6bd92c3df4e7a9de24f3318104cfe0c137bd025372b6c9a6f258567dea1a7aacc9f138faf)
(br 146
(pk 9 34 0x17939556c90d379aa131154275377966099eb4e5d699c4968d263bcac457f94c0ed70289cef09977a45e444bd1ccce93bc0f7a3fc915a6e913806ded4387e715ae052489d7b2e9162c8a3229e66cccfe5f1994e236bd299de2a95306562d6ba66d35189147223a804ff51984dae0172cb94d3303a1435c7166f07f99712ff1de54ef994552785c4ead1b64e5e56a50265c6cfb024b1e8ef62af4ce33750da42ccaaff128e4ccd250769e48ba1028a55c50a5d1ba839689d46138a81dde3bd4c22249ebde70bc245a4289bfc2f11a38c84fff39c6b84b34d9747a7784e2c99e6f2b259cd2e25467484b9c88a62699bb8852d111efdcdb4c27c8048605b648f152287ad906c5cba872f6623f93c23f7c014bff8ef4b1888b9cca012b4a496331388ae631e2175e0dc216b8ccd4f77beb15536d32b6332eb699cc9c8a139123c54cf77cbd13be9893e047df232616662276c86d2e8afad8307c9be21a1209cfe4f852d266778abeb113fcef2525beb5513befa998899fec662d5d6a1df1a6c555e89d02e28549a67a71cea7f7af)
(br 216
(pk 8 28 0x18881e73bee86ba2c5994de01065b6a3b1e36a8417626da4b998c9a2685cbc19744dec58e6039a327777b3ff4e00c8b4b3741c6eb99de7c106178c7a5b70afbeaf94502122aff13a7c96a631e42173bb9d9a6f2494cb2398045e8cb5c969f1e8aa8dfe4f839dc45b1fdc621f993733bc4b2f6b692449b9cf8e6592a8099f7307c95730dfad321994fa5e009e95e92c5f08c6b43e7eb6c6d0b8b2c798dd12b073f76e8719f914d58da7ccfb9cd96550b16096f12cbcfa9215cf85cf55baa311b)
(br 160
(pk 9 33 0x1d69475e6b6c031d423798cb4ba1a8e6ceda5d1c908ac549af905fe8cd10cb895083456d2b627bcc5b7f718be938fb8d6695550989df5b4e11689afc84df79f1dc44ef4b04d3e4d79846971355a8e272c8af930af3a32bd7fbee7fbb8efef8105c10a54d1392c9f7e44a770966c0f4456d77f84c248a810c9fe128ce9c0dcd1380822e749825dc54551a4837d24e7caf094f898ee228a7f84e9c131107c75955739dea3b67a20c8c5ef3bc085e9bba1115f38abeec93bc222a26d73b80524113be9b64273bd2c49019aafb8080b69e6854ee77a18f931ccd3bc48af4bb67fe9c1c2d0d3bdce4d0930a98dee684c692c8a0c9f96a94715db04fef229106e9cb8c4e22139f0692b35331b40b15810ea272c8f39f668fe010d6da04250a45a665d1389bce2a779690f4813f44e39509f928bfc02f32b134bdada2cb4f8b)
(br 90
(pk 8 33 0x6d1e8ef13464720846d62cac7253af64faf932cacc5a68e13adf950b57c1a77d9bb60971464af491b00b4a171c9586be99aaf298892959781b5a360d970da1ba10a836c5cb8f713aa3a50c26046687f1b972878875a54084889681700716a106ceb56f16995f0239112707ae22f15477ef4a602c54648f6b93d02a3138a98cee23f7310af4d50bcd09bd262e2435ebd0b8f702d8f3a3eded900bcca2390bcda6683827f4ac6abe42ae31b36c32134bc36dbd50878cd2406fcebc44adf784316bf895037c45ec551b5cba222bf7388698b5e323a46c082624713f83e6f0da9a076da8472fac7848a85d36223dcb466ab45e7e459168dbc4e2d35998f1623)
(pk 8 28 0x96a395a85b1e9f1b22eaf9e82e569f1b468493e4421db334b24fee89ceb3af342efb8eac7a439594c53a16e557c274b0f5293e44db1c6092aa3ab0b72abd8f51c2e3ddf70e3256cf444b65167ccdb6cbe4af92d7a4d113f2368b2656982eace493108fc9c86b949a177dd9b5a28e1adb5b7e6366e84e511b729355b8b1ab3e1ced8f585ab5bc4d0085bc43ac6caa92cde39493677137bfe5d11d5b690b0aff39f56a8920cf932c591b612653bf9d1cd5679e78b7295a9637ab6995a9a3fe7ca2c7885b24317049c86cfba488c9f35fdea369df71693c96392b0981))))))
(pk 9 25 0x20c7cfc53792226afdc0283ffbd4e71441cf3812198d7839812b31abe5554226cf989b41ee69890c549f394bacc6a83f1c4d35725de016b4863966b64c93d0c7f9d9b5e8c90def7abfc49af8a6ef5b80ed9c4079f269de1c6d9055d7358fb1eafe4994a622fb8327ca046989d67ddabf469a7a585569a327df792e6cc0958db5e1b754d3ff3241c016acf833caa4dfe47bde4b11af287eadcee8c95f3ff70733e86e6508b2a16a386df35689eaca13a93f8f29841994018115be8da73d500fabca4ff1c42997559ae77dc331450adef7a88bfdc4cb3e7cb20dc203f1c869766b64564b8d03b0ccae3859d3ce625a49f1c91cbcc9656c5278efe90a89adc13a304d92441ea86bcc523c9eef1a6c9c740a84a969423dfb823920e748ad5c2adb4da848f55ca2c51c92d6ea31695e9989f4226d8c9d2ee56aaffe436b))))))
(br 165
(br 139
(br 85
(pk 6 25 0x93f55b994c585914c65e5a2227793c24120abb4ccbb0927b79b26f132fc257be3caf609b3c2bbd1e9cd762213268bee3b53d74dc43f8bd9a88755db307)
(br 95
(pk 8 28 0x1d20d857f33b857e73555adcd9e0d02a3bd075d259c9663b34cd573781f0b0ad8cee2bbd9f1de8b3fde4854f8998699bcc572b37f3bfc1f319e53f5e5ec264595e564b15c8b0d9bd3d663d38bd53778e53090a7a099b3bb5b916a33b8f4efe10ae567340aed3325cc9a69e6cc3a1e22e3bb4ee6cdde6cf20cafc32bf1f2bf8a7c8b5b9085a04de4f518f7fe8d3e7bf6b9b20effa5601ecc34576515aaede19cc665c71bd48df7e6785771c35a8de3d21385c76cc34985b64f9f3eaaffe4c878d9a7b5c57288576f07903d2e3defa86b86cf4cf37fac1)
(br 100
(pk 7 19 0x1ef06eaf77e7570bd897634d53d7ff48cb0f70f4bfcdd56e7cb06631c83d4c1ea7f39666162f359987ab387aab8389eff6ca84de99ab411c3ef178de9ee9bf0eafc4ca10883fd2749e81c1e87bb4d3bb4cbf426c303a997a1b21284d99d7c8225ec43e6ecd40e1e33d62f38c5bc02f4e831f7f84bdbbbfaf)
(br 90
(pk 9 32 0xc45e0729228e80ff71ab88ae36ab80a598f4575de9b5c9ff45f799fc9b31ee7f3d37d7834bcac57298343656c55722d6e2bd3366d503815329e749c376d54ac949e395bedb5c69ddb5f79778a7dd363c6698f31ab70d9e34d80e3a7515a535f781ee25f0d7f7c51a619792bda7b77e35febee2f0f8d4ce5d85717beb14aa92894f56e6b3f937aeca6fc0a0fb5c9e45c30c7fde343ba67dcbcaddc3abf34c74c4cf02be9781cb458ad735279f2e8aedcc10842bd5da4d0b7f5e2f83e7bfa4cf3531810f45e8119daee13503bccd5599acad7fa334c37ddafc0ad3af35748d66a6f6293c357e360ed79cd423d35256b93fe9483e616749e8741cde56abb4dae6bef220d82fbf69f115c0a0faedd227b5631765dd0d7b4193cac0eabb5d4657b531cccbf0f488983397884fba783ed739abe2bbea8c0e051133d024509c1)
(pk 8 32 0xc48576561c934b8c3d48d9bdd6de7ef26a65aa1d9f19c4d7371cd602c08e7a4abcccb3b0d7f2cc1d3dd331875f5020f19fa6a135ff18bfd58990f071fe2f1e9347299f489802910f269f25ecc4a42f87d8602faa140e9992e1363356ccd93f84664bd3ba9d351edd9025efd366d4f223ef3a53fa618ee36cc3ad9fd2b708d9421e70bd96faf03a5fff0514abfdcf3bf71)))))
(br 143
(br 146
(pk 9 31 0xfa074d93ca6106578370a4599e506c383ed3a4da64f5f9d4cadc960e2d6e8aa5065ecd40ac317c8b366a657a7ba58ab725bbdaebb15f760f2dadc5f6b976a7da115d09436bdd2c55fb29ba5f9107cca0769e8cee5f889ce01a8c1f39daabce8bff70fbf7e5a260d856d0d80610661c3d463ab958333d26530384dae57b53b974afed5d9d2bd9586e8a2987350b5a65322392b0883b5dd27f969d8abf17bb6420c750e328be8e86163c9a4f1c95b746bb42f89adcba77c586c949d2143a985f5f7cb39b21ee93c83e9949de846ecdbe89b78f8753c77f6d78e7537e35f3085595e52960a7cf5eca240383abbd864f4876d8c7010baf56aaed32f6fc77891e36b99e3662c98757493130b74e7397cfb464a77e25793089877ba14a0d46a335d88f8ef59caf0d3f8ef0f81f5de16261bf6997ecf6b8457e678f707d861b07251de9e355df8cc3a8a2616a03ba5744a42f49c825da4b715f8b377b0c37ef8d7ee99c9)
(br 181
(pk 8 25 0x88cb090e86c08cea6b652e0de3f5e6d885f24baaa1e6bdc472972aab392e94af9c263ae29707ebc5f7df69c8b16753090eaf92aa4a56d777874ce094b04fd4e19f3de57f39de564f89b1f4cb5dea8a09827bc67b508ccb4e56ea9cf8657ad8f7f3f118f8475ee11d411c9551ab722c1a26771cf5e6a0216c3318f18ceb722efd473c845ef11cca1ac35e9dd7f3ed72bc59ae299fc96cc79c12cb4cb0c137a0faec12d4128a0dbbc22135f81b0c8e8a78be73bc221faf16d2e49ef1efbb22d8719d8a220ff39efd3a8d6e776d9cf92579a8980e0dddbbc1a625edf19592db6d3a7d920f9fcc933efc1363117d5ae7389e9)
(br 188
(pk 9 33 0x1d0646d8631cb447271e8b1f06eec1b6536c5ba706efcf29302d216cafcea7ad5f1c9f3ca5d15ec7a8ee50db5d5ab8f8488cb6e178b4a6c7a5cacf90d8781be2656d8d077e1edadd76af8611d5ca4d2999cb73ca583633f686a07bbefdb3715dd19dc653b8cb7a1a392d10781dd136c5e396aa5655f0834b945b39955a1ac7864dbbb51dca5e8d8ce4b76986a0cbb0ffdc4d06e15ba4f19c59d4dda790896e2c120f825f81faf5ebb4cae2fbcf99853e07e2c73d79ce1e27c8f9688b8b30f7638c9f42e3e6517fbdfb477adda92cbf39fa5b2ed27f1f1690abd9a8d06d26a376914a6220acb6674969f07da62d252eacc57969a8efbf5eba74e269ab13fe5a77c64d519cf2662f74978fbc0f01c9f2273df98d7b5cbf123accf0d27fa4d9ae9a9dd044c01dbaf3bef9a8e4cf27b198a2ad499f30a1b03df7ebc0fc31de7dda619dc457a341a2ce25a70494bdfbe492624f8b53bc960c86b6cff91b63e7fc99c2d222cf04bd0f06d94d3af4aa79f5)
(br 195
(pk 8 25 0xa360dcf83605c7c2d5a27c95ac2ad0e32ccbdf0145a1e17b2d6bab4849f1dfea55d3c0f9680577fd141a56b85a7bb52fdf7deffb99e195c426a107989f2ad77928bcf5fa9faf0b6097e7d717df2dc581304fef9e48b29930a645ed73bd74d74f2cdf757e487b8d4b5aef53c85b46531abbc3debc6aac6bc2240aebfb7baa399234f27bd4df72a9f4363ac1b9f7a842adf18aae493e309c412471f06d938b63c3bf6db699ce563e8e71328d2ffef8631fc5971d7d8f5e80f925eb29ddae3380e265efa9ded91d5141b3661e07fd6da650c255426452b17ab4958f8eb18b56341a57b67db45a0da69b6979944fd706eae51256df1388bab1e7)
(pk 8 25 0xf7cb3b6dc2678ce62ebccb2bd3ce7c30b43e2beecf7744bb69f4c3ba6b4e7cc1ab6fc265fe495b576b8ac5a01a64457e9ff5366f52e9597f937a7bd5bde6250667e9a84a67bfa41f5e9de0dd5c26d715fa957c93664d315f8b593f5e62ed69b334cb5927b9a6d9fdc778367bb16fb8b4cb5f98bcc9eadaf2b41ed950beb0c5adb1ee7785aacc96a649f765a78cf35229dfef374ca6ac5868718a13df32d866522a994221338d5ba7b8d5775a5a26cab43438c4d5a213e35e7bdc41efb88ebef56e2c67109aa83f24f78d9de0d1eec83350e3af2299227d226a8586d8fbe968a645afb8f72b63ce2325)))))
(br 151
(br 171
(pk 3 5 0x1ce39dfa640a57f3)
(pk 9 32 0xb39ce7383b252679197aebbbf73bbbe36e889347233b7bb4e5de95098cd413ad4cc713a79c6fbc07ff149ce8c88571b0b6bb940a5d1ffa48c975d2535b8497e1bef7f838a684b31ee57313cdf729b25fef53cfa4e2276c19efc11afe52577a8ab363dfe6a1317fb24298cbde11a8717da15f5d7fb0cc7c5933e3160ea384db662ce72d141616e109beed715576c91a5d4fbb492a399662db8cb986ea096ebce345f010b07d760dc2b5d8cdc2659669b6198b354461bbf10a0e535d8ca643cd757e269974af7efa66047c7ee6481eb4d4c5ba7fdace93a47c8493442b0bfca2bfc5b6cc5f58ae10e5d0af5a65c64b34dbd74c13748f9c5b3c4f8a7fdaee732cb333da699b2576c33531a8433d6e2dea628a2ecc6572cef53df7ed70983d92d57788caf72571b5d4617730b89481faabbbf2617bdc2993a7ef9928a2ceb338cd819df3d259d32f7a6cf274aeb787c9675849a3421d5a3dd564bd8e7aab8dc259bbc6aacec615c63aacb15ae7e94cb5536599964562e6639fdc45f51671dec660c9dccb6b966c5e4ff8de67c109b7f3e5e7dd8b1131b649a0216ff358f7c6739a7c8a26bccef4cdae5d7f99ec93a3aa6f2f63982aedb25e7112f54f))
(br 85
(pk 0 0 0x0)
(br 159
(pk 8 33 0x3e323dce6e38463fa66037ce7357db6846163ba2d54d9fe4c46fd572909150ad75e989dcc637fa94c575b84625597b7107a91bc3e1694dde7bc5ad9a663df19657194ca785af57c8c5a4acc038925e484c90ba27312e14647f6b9de5988fb24561e7cb8ff8732dbfd5a5c65ec9f20967a84a3a61f5d56c5722a7da60732c75598bbd5098945924f3bdaa736cb8e8125846e2493e6ec2bc5afc1f5d993192321e4905752e3b78af4eb42d9672d150ab58f92c3755765ecef6c8428c8cfc92d171db6f1398cf5623e19c3fe8cf7f828b0ada8ed56cab592d37107bef9672f)
(br 107
(br 175
(pk 9 23 0x129f30f5413f4a436971a9d095aa9825667acd97a2fbf9ac2b44b0bfbe216336992474893ee60939bd53e299798c7f408781f7a4f12bb2b7d76a4d3211f537b88bec57bc69aa731d42a5d320f4094c57c9089cd766f0d7a8989ffedb0189566223f9ff85a5c019aa9fd20d17e49d2538a0ea9e4190a4c2245da7b0b0dbfc244ab31fd5a538737530b4289ebde33314bd6b0f14d922607a2bbced1de791fc95a6d629c34cbde296a2901969866b3bc0f73bf1a6bdaf45ebf56afe52c52998fee2fc3d02564d03cbdaafa40cc835bcc95255956948d82f0f64aec9efa6a567469874bc6ab4a4677283d324a2bf106cc395c562bb28e6750a6a5ebe46f1d6b0ced50d8109e5e3ab1ea11ee6bf450bbb53f71bdf740b8abe0f2b355591ee2b86156a65ab718b8cf725006a493d3352de7)
(pk 8 32 0x1f4ef05bdb09a1ab6fbecf3bcdc47551c3a0f7e4b36e6c2dbbcf2a3ba426e716f0d592c32c94c97ff5e619df21ae600dcf5a4db645edbe51c79ceb13fb410b9d09f4ad1422b9cf88a77cb9e6d5810d94f779950a7929bee0890b1f00cde563b88be8129a4ccf30f0649e70591d117df64a0ccfa11cf7f2e4095994cf108b2d5e969c77ff875364b40d698592532e74530b39efda715d0bfc4dac387eecb9c3586633ed0b88ae7cded52d3fccaf3744b6778b6733ad556925c4ded4fa23c70739cee6db484323add299569aaed35c4f940b8eed298e7f45a6f2b8649dfce072b8719f2e135711ee733592c9e9f6988b2e577f03e59526e55633a14e72ba04b316d96f337b8bb6fd92454c94dd23a9f16a9))
(pk 8 26 0x1090a2b8426b3cb6feedb4670ac5ff73a7ddcc6f179fcea8e703ce3bb9cc5a6d508751966634916cded515d026ab9fd3242fd5099dce6b7064adfeef1196483b8a7cde813999e62a4076a5bfb9e42c716f5585b84b332cad8d1698a59e5ec6b493ef367f90ebded473eaf48419cee69984ddaf5bb1aa0e24b59cc442c71aa5b39abbb71c4931a58ae520876a59a438ba807e894f9849565b3ae22dcf8f91f5a917cc1b51162a4d86ed3bdb20be9ba6ff5660fcc51839d3be26b18baa7c84d9fa2aa355b6f2d)))))))
(br 160
(br 139
(br 114
(pk 7 25 0x2cefcbd9670282e6d4d9440b1c8a9a8bd4f070e817e90a20446fd2a6d6e9921fd87f9dfb6242d78765c1a49b5bcdf41f23db6622205350f0ee173ac31c81df67c368beae02bee843a56af99ed7153ba0496478e54262971101d024ffb5d27caefe3fddfb476a786c1)
(pk 9 30 0x3966d722b8c9e7c8e515aa116212fbe09990d5b89d5705c8b0482024185509f7b4fa1217e99a66d0381f575089705f6ee11f1f7d2bea08bb5dc2e9039da4e5ed420f09df9f6bd7083cd4fb4a1355d4217eb874144a0e2e7ec94348a130875e085e8f01c77a42712ef0bcaefe2ce45699283c8117d5df4563a25420b3e77f4115e7c7dbf10b0c8f19cbf13314b8c51143c3fff9142afc02339d0882f22fa1f7a2b92c0bfd810243c5fb65ecc92e132f6623f85e75323417de66ac1b54a27cfd15c967d27044eb121a5c99897781e7d1325b6cbb6b0da118a5d36124bbf9f474132f15c5f316ff3e1585ffa27db5e6c84236c37fc42e736ebd3611fb08bbceaecbdd96b842acbc727f9fe9a10edb7395aec94d5f6625cb5c0351c954473f4bdab9fe1a2155cc5b60fa105ffe7715f3a844e6efd0658fb5d570dd1bcedb0f69cd3dca5efc3a77a589a0790a688b2b8c4e99314ba6ccf6b945b6b92e4da572e4969726dfc7fe6976278ea5d5f9aacefa4c7dd396c30aae8a2cf689e3a2c973bab8c721a00f3a5e043edc86a7806db4d915cf07de5d))
(br 151
(br 113
(pk 8 39 0x3a57e82218964af454444efbb9c5ddb35a045e325f38b3fce9bb97a8a07c9d6e13155bd8b3d2dd2f6d39bd911591f0c74cfe93709d20a11dee1dc8bce2749952cd3673b7bb544e130739cb8f16d576b7b3a6e4bd852cd378a794fa0b0c18f4a7ade6c3341871a09529167aa1676aae6f4fc8ce0594a4c485e26abe1167271341f9ce9b70be2713bf0ac1c0189116283ebd648aae85e9340342cc4a45d4b313addb66b79f38e7d329138aadb6a95038bfee2f5b79a22dd41f780eed095f966fb88ff878698ee56fdf74dbf96bd633b65ef5da0a7cbfc92199ad62289845373d62db11037eb33cc14bdff4a129722492c79356179dfba4ba57)
(pk 8 28 0x1d8b409746701f6c0fb9292f62f6fda72eaedb201949146a0fff565d952fc160d1fe4574ae30d6aadb6b91388a1edd9f3de0f7f910bf0707fa49e0590cd4544eef0eff7d09f7079de45599dac4e92b8aefe253fe7d76058a8281bd37a52d55cbfc59fee1e9b3a57eef3dfb648582df7c571767cb36b93ccb33c86bb2f4cc1aab387bbd769f21bee4f7fe48cd4cbb89c40cc9de4c2272f66ea1700b240b5f8790c0fdb1ee7fb102f8b658aee75fd335d8905ec50d5ca04021e624a7fcfb6c866599e07df8aa6cbae74cd7612263ee4f1fcef7441e450441ca0cef3be5b6d88fff80624f0ab21a6659814262764c1))
(br 85
(pk 0 0 0x0)
(br 95
(pk 8 24 0x188fb5e878d04247e85f8a96805b2bd02fd07ed85b2e069695c16fd15c2e9e03d58e9f76ffcfa6259d760533d3327bb82100c8b164574cd589ffe7700a4cf99f09fa656bb0b969f46109c3de48b5d69900868ae9319c5699774b0a9831542b752cb3b9c5d542c57467242b857bd1d116a8053309e2e097f0bdc12cea16c833527e4bbde6265f1a6d7ed74cdb62d26663b260833df9aa3226413bcb8a49fa70cf725fcf85a7b9ade7dae9)
(br 159
(pk 9 30 0x7dc7d876ed6e512d0b76c8a4907ab76ae4db5cfd2cc0a7d2dc47effc689ca2e8f814927c806598ea2bbea8ebd00bb5cedb5c93df7190beeed70ad261a011d2dbedf583dce3389c1f2d038aa053b898adde9987cbbdaaff15d42f24099e5865ae751daa976bbfd924500e2c0d0b89f73196b88aec4277835ae77bfccf30df71133eecb9fa16aedef31930929eeeac1ab9598ef3fc044f173eef27bee48b69aec4fd704b17294b8d2cd8fbeae576d32da3279220f3bfd833fd61522c1ec51397dc2778aa2ea1690899f4b919f7a4a778a8060ba91285de45ddebbe45a66ac62ee6d99ff6d7e728e4b15df62b33cd8bd560f0b6338b0267fdbb0cb5ef1de9e271569898403fb9f4ef62ddcfab33defb8eae5aed900d42972907966bb139dc77fdfbed020d862a5a2b900beeff7bd7a7708fd83daeacbb072cc579fbf0a88ca5a79dee73eccf27769158b43)
(br 87
(pk 5 20 0x676dae57f51d191308bb1e5b03fcc0f6b3c9f2fac1b30abe5115dda4b)
(br 107
(pk 8 33 0xbe0169a9985c676daacb55599a3a63020ec0829ce1e15f3de362c77a584607f7457128da3aa4c962b846fa10e52f32ff54dbcc2bb11dba1890805e61890ffb74e9fe211ddb44a09af4ea64024b81026c685c2457492d326b1c47068b754732c02521c63696ec20f79b558b50a055978408797dc89a131108c21d473580526c91b42ec792d8b4088eb9af80f233e189d2b4f83c96b997285442f15df762efe6f601046acb64c45f02c237499a008a503ef6a9d2f430c2a642666bbc1592bb742296421de89b249b107d321e1670f5e34acafc966d3642f763126b54ad2e011b68401bf9780b5fee42f9f62c6896364ef3a65abe05a2332aa33aac8da9542c515db67d0f6aae578d3362cb433ae49a5b7994442a107b0c6326977fa65f70ded)
(pk 8 31 0x968117b02ed6da10e2100ddc166eee9f799ec90b8ae358305c0401958b37a64b3c6d31e7035de8e0bcd859f9dac0d67ed9265ef3c096e458a06f3b8421c5915c9633804453656d58c91905979ce3e4cf5601885c254d3af89ad917c2f7640bb49a59897197bc425a06d2f96b25f5889dc5e261692cd444ee00c443b97d269abd4f09b06bb4cc1c73c645719c26e95df989e23feff616c2e5e2b92cfca8e9b154f992d6ed97291ce0e77c44575dbbc4086b55191733c0309ba5920fff))))))))
(br 105
(br 143
(br 90
(pk 5 13 0x3655464ca9c5295be849c49c478274d9dd8be4d31)
(pk 9 29 0x2a1a0722d8a453c8f71099542c3c5cf82b3e77b1e3386db64b6c935c4e989adb69f62c7436af21c29ac1958b58d727c4fa0308b3e1e1de3af36aaf328ce471ac3e28daca81182c54a3d64d63ac52bf8634629323d42431eee924fcd32af7d7dd5fc382a6bfa0f21a7c577ec59e576247d315fb0efadaccb1640fb78be43132bcbf6a28b2df7c2a9fc219d28d9d9dc5b69f378a294e24aadf719d6cd94f8460688ce93d764fad874ce51090704c935b805f089b656cfa244e1a7bd89ef9919c5f0a0c55acd41f0d19c0e2f84e8c6b5bbbcc624dacbb5b278ce658936b6209d0ba53e07253ac6b04f7486185ef1640e4a08e7ccacd19c366cc26072517cb6ef4c98f8817d8e144303afd87135d612fac362fedd462bf70b727ef19c6afb3217dde474d01c560f6841099de0ea33a4d359a8082e1d17b5bab57b58743a45ef70994c78b1ac3ca32b59cc477f48d694de119f00a0cb81e4d0658a431ee1aa1619ded91c9ac675cb6c96624a5f9de5d116d83e0f4cc7b86db24b268da626b7d353baa768d561d329f21a5e2779469a9711ced2692c4700b557624714ad683c7))
(pk 9 35 0x2eefc0055944c609c3f4d980c4b4962d0240958e5f5f7c6d4cc1faa7483424d38b58d6e53cadcd77ef8d42d349ab1f76b19d2ca282394ef12663ab93792f6c56b60bb17f9f468d601a0f68e7359d7ac080f3e2695dc74a4134d59af0c39d59e442e896610e0f3e53d6c5a648a0fc102719072f66f20d09964d521a6d522bfcef768aee89446d616acb60e6db11cb8e520f62c55f5a8d5313a832e05c3bdadb311cd43665b11576a499425bb5253434a4b69f0960f05fee3904ae57a88e462522bb672e31a162d0c3a03ac310651296cc9ecf827cb649776c599472ed078af8486378a97e0ec333e321da1359ab8e4d119049bf64134ca81cde4b3535935aa4e0c1f38e9b365b3cd34f5b96713b16e12f60f2583defc1ce12b04f515f0cf8fac5f3d09ce5771c9b32cc5f52eaf9e56ea1ed178db6d97d98c1f113a019e49ef54cc5761b79acd49a2443e927d02edf3))
(br 175
(br 113
(pk 8 35 0x1a633092b6c3df25b283e9abbec2576fba5c363afa61e0821a5bf1596ccdfce4920b541f00c698bd476a96cde1b0ac90d3e2bf4b0bab966bdf1fcbc9d2bf1d6aab1392c119724a5e0f95bec24921b7d4b8ea7c2e502fa5653aa4a12d307926fdea0fc16418971e41d9813d54335566b38498b694cac53c8488fce0b88c77fbb5441178112a4ba44b46d964904be8513adcd501df83e9f7abfcc3d9a7845ef63cde5b26995ea1b7d61a7dfe436cd2e491d2527a299e1d38ad80656239669b229b22f2b748ce1b2d9452e1baa27328b91384f3a5cb30f357e92c5708c3aa5ea9faf1c8b9d55d1576bed)
(br 100
(br 107
(pk 8 26 0x1aefe08d58ce26220f8be452794d8612337683a47fc6b2739c7acc38784eb389ec64b01ef91132294d7b7196756dfc4f7fb30b59112284ca6acbcbfb512f7f0d13afdf4741e2bb8e0cfa2410cbc4cfb179d10944c66a221d0f258a257738df7f0bc577f885f6ac4315ef52e12df1ce2729b0c1ee937be8be7d0faf4cc376714f1ebabfc96943aad425e1b6d944d58309d506aae1485131fd9260ca6bd72b149fce0f49)
(pk 9 33 0x95ca7967568aa45966f796c5e3fcbd465d229fe6830db7259f687f98f9a74ffd9bcc1257114f56b7c3baaff5b979969b6160f84914eebb1eed5155572b822da8cdf6a966ad17967c318bf6a41bfff04fb2f1fd4c0d6a7ab7d6eff09e913d36ad3d4fb825d6d979447f4b05e7586ad07afebd6b0272089dda4b8519c456e77fb0cc3f64ea135ff1ae1628c9c8abb3794892efa4512b8243e7bc4f36df04e19775a1d6b3a5048b139ddb62bab41f1fd7659d362137a9fd05ef52ce17ffb7d5a65a5024276ad98a3d986c8ef794c95f7c7f62b8f69dcd6d529079e8ab95c963d3bba5866b09433a65c15c49dbfe6a8f1465fce1bf9c59c3cee1227a535bb4ffe923d2f7e1be6b76c551a5cb372b6c27ff1fd05cebf8be431129afc4c7776aae7387948485b3d4a4b5fc4a5704c14be48ed2f49))
(br 99
(pk 7 31 0xe8978b7ee4b6c7fde25d6d318757e2759c3d338960442389d409e7984c75e0da11a6df2decc6cecf6ced89e93563b958f514329e95a044e01b89bcb383ebb5f89897ecc9ab9786f9c81256b1b2815f959796d5f22b241f2e6aff4fbd42afb307b179df5f6853181f5e56b77fbd4ae1670f2595becd66a2bb66ba6cdf6afed)
(br 90
(pk 9 34 0x94b71dd5cd19dba2395948465e02c2df12dc5c5773764316d3c4f5992608477236924aa8eb0c26a2742a04a447508ea651c86c1e4d2b8255b291397d683a5ed62e7de2113fd1ae5de6408461b6da5c9a6bfbbf04b03f6fabb2cc4a5755c86450798d05be6682307b89ac30888d4bb646755cf41a17b8a537b755afa5d13abe5140aae6ab04443bf155c1e6f41634b9248abbc93e846994b8710f0ba4aedf445ac9e5b2eccf64aac966fbaa5272a513884de3d0d01a0b1d0ee616cef3d6d0ea9207883af8a68bd3a49fbc4c2ab25302fa2b229628bec349910689baa69de806ac48337943a5139483ccdcc233d0d6736de4d3632f1f4ad24947a1b8306b29f6845728d795e6f02cb6af9ac3606d2f02cf24a5f0bd7a59914f27cadd8a15963db23f9492e683e22d323c3697519744e13fd98cb8f24ef7282abdfcbf03a5f0a0f40885431a53af0f51621dfcbbab97f6fb6682275bbec1f2e9a89992822b89)
(pk 8 28 0x7695823574f9f6f66789d03fe27eaab46f8792cd9fd37a844f7d569d6ffd7769aec6fad888ae6f25846db1ff5f56b7518758c86538276857dbfe8f1bed9132088f566f099f57a527ac140975a6f35683c573f2df2180c13fb4f582ad19d46b729888e89f02df1ee6f2684c1ff63fc726f9aab4fdfc15deb7c75b213972ff9208b0c8a4f5ebd4ad90bbf83c7502fb5e4164beabd2f7e05caf5471f564f69e8afed116b)))))
(br 157
(pk 5 18 0x3589ab712993ebc42f7a512d44d9b2684ba4788e118ada9ddead7)
(br 195
(pk 9 39 0x7bf9cc72f708dab0e6f12988bd42f3396c96d9289925b974658b0265c6c17816d92f3e464adb2db257bd763d748da0e251eb592e4b7c6ad379adb637e7c6d32c945ea58f3508cbd608927a05c5ef17a664792b9cde6ae9d985b9f56a322a9ab9cd6e97bc5e4a8a1925e95ea5c9d7bcd5564ca65ba4a22ea90e0598f89e9fe8a0f52a9388d15ac91754a9637e5db303a321b6d95b16814ff98e27f82890f0ab56dc465f387bef3df76738466173263209524659b8b822e42e67b7cc621712900cad5ac5b9def1eecd8f749ba5e324ee1a2519973a4aa6b3d5a9d0eb287592ff354a6f4ffd7dc4b8ff434a4f3784600ae5ac8be185ba3a995ca6cc6f16c87a4e4b71cbcbf560cb06db06573aac95afc35bff4486d8b4fd786cc0a7fe929c972e72b0d358beb763d866a9f62e8437421b971cbc540e12ef7d2b6cca2af86db6a162d2e9f4087972e384dfc5d9334a25712cb74de2704cf4532bf78227a5357bfc34a724271e99d425e930da32fba68e233b8ec36daf55f88454255aef1b436bb25a840e10e5157db6390d6cdf77bd192b62d029f5fd7557)
(br 180
(br 114
(pk 0 0 0x0)
(br 85
(pk 5 24 0x1c4bc45c2e710b1ead0db64a23933d427afb4f92d0256d9b16071afbd19)
(br 183
(pk 5 16 0x2097afdeaff259ac067b7e971ab1dfb3290e73d77908c9137abdeff4ac7907166a9f)
(br 100
(pk 9 32 0x2dfd2e4578cee8e694c6fe41a507ae3138a67a00dbcfe4f92f3198955e747d665e2b9276ae5feff6b0795e759550e3165dadd69c23e2af86cad1ad9289feee2afbe6036fd76fb1397894b75ed706571b653c135f9bdd26351af5f6e26b4cc8f3bb5db22a57e4cb80f10bcdba33a5cf5aefb7f890df7faec5e6fed255686fb9c4e0131c28ce12ffe277156becc6fa587a0bf88e976f11cb67348a56bcffd6100b949a2c86c1e513e4964adf11f7976af3eb8bcc960f775683254bb7c5424853d563fc2faf6f8db3df35db644dfb250d8a84be977b325a9027d902996526f108ce2c80436bd07b95e64a0dad6f92fd40e278f40029fea2233fd3ec575ff0175dca1a53366cb366f792f0ab442292f09cf48609bf6f97ede70f384c5fb7e49f49e54fb563fd583c11f227915afef5790c672937b5)
(pk 8 38 0x4cc22a6b36b2aa35e9c0b329be7a6f79826d9816dd5b7f804365dc44edb5d93c230bae6bd3e633bab50276e49334b899b7c4c9e6a630d6bf6b93dd27bda22772f7ffe9a7464b04d5bed1904c13071de4c0222f8d7a1095aedf7da6e13edbda735c4d26220f98b2b190ab24cb25806a6150575c90733ffcfb19eefb33edb3568ab7c8c8efc2bf37d3c3f229fac58eb21ffa5c1b0108d46e74651403b079276e2cac9ec699c1055a633a5cf76b95926453bbed6151ccf0d7ffd15008cf05831ca5c8f744262e7e93af4cb50b63c427d52df367a483b62baf351da33949aae4ca21fb02419f197e61bed9c1ad04edf4f83ebd294091e1e6f71f5)))))
(pk 9 29 0x1cf9a97888e531172b74ad2ff5711c232b9d2a453b36c8bf86ae42311caed980684b93386db62a7f892ff718bf8e4ae4e0ff5257355fcbf7f86d5836b35c65f890af735757b27b42fd6cd528787f97a556aed718e44ee212bf8aa66d99bd42db6b2599a77e385bed2bdef5e87ae319c1ce683cca631503abc650155c3605f112a88955702c366bd982f66ad81655455cae95c86c262383fd401078e5dbc718c1e6b11873e4a5770c7575f929ad5895485e965d893d1725b3592c55b3294ae39bc3ded0dae3971d26a277d97f5e64bba84af977bfb4a5ceff0d15feabebefe5319c964f4cc44bcd6e5328e4f960d4207fd2b52b8ef52fe2f27ff85756218d823e5ecde7f83cbd2df805abcbcf4431215c6d0d89cde33a66a112fa9ac7a56392e43eae3789836210ba8e0135b946725ae4266f5f9dc732edf)))))))))
(br 139
(br 155
(br 159
(br 109
(pk 8 28 0xfa74e60d12d15bac2e57445ead1f8ae2118d2d8fb6c35b8e1bfaaf064c6db39ba22169ab431fd4b15c177d6d9f82e2115c7e63b71dc2e45c7c48174f63ecc22f5fca21dfa73222be9f1717b112c347e4e888fe27eb22fb15ef57f10eb773cbee17006c22532506732aa7d6b63e0e625dd14635ec053f80ba7988910fa89e23ead0f85ed3f5cdb318aec56bdb933678db633b9cda63a45073075e1ee7a9d93bdf0a150acf88d084535b98f771db690b3ccb20d6350ab457258bc3c0f7d08845dc4ef56aa04eb1f130e696f53d59a2275c43af31701c26b4270f3d4bcc4a6ef)
(br 111
(pk 8 22 0xa262a13fb6ec831ce1fc1813c70c2ac6719701fb67e745c5bc6fa16098b88a5f38f610a84f08e38246c568706f9cf939b20d8cd9a536ba858be3145f0577526150b0175c55c2b71377048a9332fde80a79016de7d31176b27d731dce7c29e2dc54c60a4f37b5d0c2583caf31a8fc7eb9474364f13dbd42dc26cf6171c3882b1abcfcfe5e9a74f15c7e0f71fd4171f8a83e811d50b71c36775b88a9fef)
(br 61
(pk 7 22 0x99e2735840b1e33115d861ac16f496e11b45f18cfe9895e739c45261317bfbdd8342b0c8abd585858574dc33612c887cfaf30fc845ef062664361015bdea13d71cee2e1099f8046d070a9c79c449ce2c75e4f)
(pk 9 30 0x4e3f0151ebf5991ee53211f72290c558f5c5ec4c0f5b5c541475c5c27a7abf96989641b198beb70141ff5ce23e0fb06077bcf5048abc9a77798dae3bef4f31df438892f9ca61b706f78bba20594189da758542c44f8dcf7a6df1c1f3cdde50ec7d2c9737b6f88249bbdc180135dea987922e7d334ed3c660a798774ec66bd6ba849f8171cc51438ee8bb5d8cdf1943bbda6a16c1e41805078b9bc4be3b5c1f717f207814e7778ae624b6dbde5e91017065f2f60becd57cc65de67113654bfb671224538b8eef35e842fd85ea6db99aa013a3897c5c810dc661bfa1448b6db22fb8bee11e70998de6210ebcdde28b7a873cdb25106f150be83cf99989b22778282224f7c6bd60e7c8f350b677b99e1adb378e914a0c898d43fdf1cfb66f2f0488fa9fd782a157789c9840085e6cdefad0a157789933c18db136b8aee699026ef710739c276109d4c3bfefbc56a5c148810e44fc27ebed777a641f6aa59a14475eb07871dee715927de48509befa9cefe6bc23f73badd478a7a9c745708aedb7381d3bc4fd0167d6e2bb0b2ac7c3ade23e4307c4ec198b881def4f))))
(br 153
(pk 9 29 0x4f1f945d1008dc0ee52bc4deb98a87e81c860572a8cee4fe25dfa3f07d2e535b8dc0b57a8c1b7a36875fbd3645218e4baf53b38bde8f06bdff71884b9836e12ea847515a5c766d63c9637fbc0b2b95e1d99b5e42b1f10ef75f5b1eb095ee64b4d098c4771b9891e55444ef578aaab1b2f627d845e2bb59268378f39917fc4f7a814a6935b816a37dd36e515db24d2281ce6f78888a623bff1344cfe15edeef117d015cc8aa33b9749e57fa837fd477dce2f7975fef539a8cef14398d3efa9f49c09f591fd7bbc277c877421f4961a25eebc2477be54c53c5266ee7a9de9e1d81ffac450ccc2c895d0b20d999fc12afe24cdf7c4e128f266c5071c209272f75e22fdf0683af48f27b5c7f2e910248f72916986fdca134ddca12288fa8272122b65cc22d0fd284ec397d12279fc138d6263e7daf86c57744119bcc422cb4d5b718c7c413f7ff9f)
(br 165
(br 166
(pk 8 22 0x2297914ef618febd25d8c77faa14216daf4c60e3d5df33047d5b63ff4d787aba114f3d74d570bd913d61449d2d537bb8278b8bd56764d3d5578fed0650d5c45e934e14b8c84ef01cf23ddd2d3708901d5769ebff8eeab8ee341a2132aa6f4d81f88560dfa9ffb64b4ba66c6c7c636f6288abae23a27915dc1bee9f19dd4c4cf5af4d85e8dbcb419308b2537ab8e24eca1c763f80ea17d1b8fffe67abcc184cd9aedff7)
(br 173
(pk 8 25 0x990909edae30bb1e4b70f39143ddb2740581af5ba8c506c609bbc7bf0b379ce25c223aeda3e22bb9553a44b63dc7123df50ddc76c8fe1efbc037df70b5d3c57b2be4f52bdf3422f5f7ebfee0f29ee93197b1df5e7c83e663f8bdaffe60dd24b1d4db84b3133537ddaec19dc1f0d8ba9b3e3c65b289ab449628f1127af1cbd9fe56e3878afb8ffba5ac8e8dc9ab7739143ffbcf7d18ee269b06fbbea71e38a2e3b7828c7fbc7cf484bd5c7af3b)
(pk 9 29 0x15e2ea3b1e5d69c4d637f8cb5f2f1c281e4705f7443b6318d0893dfe6dabec64de25788e286390e967fabd0bd2147fdde7fba478cfe69beeff519dd9e1eb4d3617579de9707959ce77ef0961199de6332daab750b1bbdec7c9a211c8a3e60f71d5e972b2f4aeb44ff1b95f3f2a32589bef1ea6c77c41ec7b8ea1579d46aab1452c37d48a110347881c1efb845ef1addefb9c46b1f5e1d97876db7dcbac6450efe22662ae3f51ea76f92bc7677ba207563bc791b976f40844ee9b28a5cdef533d5e99877cea31eb0a0f05c9ad3a42db2af7aa88a2ef708a3f71fff72224d30706fa6f904824ecf4262f4683c455e5983719f481305388443fa43d778a3ae7bd3caf73f09d20f5d133af3bf59364ca0f2cffcaf07838eea3fbe28533b9e84dea3dfcf5e0dd9cf9378e23764e20f2226b28378407fb847fcfe3a5ad8f7fd09d)))
(br 180
(br 109
(pk 9 23 0x6b4095f09fbb14448a62e3c5e7c99f98fbde808dee42b77bccaf340af618de80401e2acc17fac4f9c8591772805b61b1dc8fa8d3fa84c21d64e12240b99aaf3599f2af3709d0a1562af6688b84fe1adcc628b8d798e647acc5603428f757d5a121e06878fc9b9355f0046c25b6a2094b069942781110900c12b331f421bb077a0ffae96da875b939672cdef7d605f14a622ee3f8459e55437ad579aa9ff50de14773b08a4d6efaca6776db344c6bfa5e05f8a13cf9df37684c5cdea311b778e95d2142f778dcbb7ac66798bcd68b00e12ee9842b43827ebeb0ee25a6a29f2f6d65a70bde0c6e4526137bc7fe2113981a6e727d81716d86e1a2195689552660aa200f98aaf447c9167c778e42379b895574979d11bd68e2259e14788bd88767768300db2562709c8ab5e671398915950725e8f33c7ca8908159f1d877f5dd8a45134e662e5224cfdef336d312f27dde0d167d436341bb9a6452662a3cef28beb15269b7ef6b3c4d307174f)
(br 111
(pk 8 20 0x1ef7a86967d3c5d239050b8a92ee17d1209a325edc13a706ea8aeebd2b3e89f505c567f5d1ddf2363c6d644cdc7756e4d3b8a85c4c77748a848575934cbd9667c84af49e175d258b3622f2f456bc74c0fbcb8c267d4c137300bd20fb1e3935d4c5502127bd3dc25d09d7aeeb73144c578b8ee24faa6d3218b8c6be935364f1dc9cb37482854c1f49c827c2efe689e029502c9abada735ebc77a35b8dc87f7)
(br 85
(pk 6 26 0x4f9b9140369958b21b1170faaddce53519dd33315de56879b28f18a78245c1f26859266368103addcecd2988de8e9f5099571)
(pk 9 33 0x39c5e99b89dd5ad73bfa56e17093d4593a40a9b738f5a656123609175bde84c39099f1dd26bd4d9ded3bef84cac2e9f221fc985aa916456bbef89cef5321447814fe7795adc2f9a1ba2234d7af9455a99f491e817129a8cd6172b098fe9b5ba4dcf8a0ddc7a41ce91a637ef299eb8a132b0ba6654fbc204b8bf38d678fee90789c5d4f309c6cf7b144f832174e155e73739ca9f7d0bd3c4173de8f810fee95e94c2e47c98ef017dfae113bcc58f2f62ae1123179c519f38aa562a4539c7fd93e7de0b86481531cfb2d59985d684a171778474e63c3693b28bc1bf1620ddc4f43c9989fa110faef399bd8f1a63f6f145905ce73e15937d6628054c9369f198479cfa453fa14e700b36a12a3fccc77a6134e2b439f4487a99af61549b8b066793425ce0fa3c4c051fd7a03c6c47e9b615c53bc4cc547fad799a1a62725140b20dae018ddb25ed85be8a27aad4cd9bd2d305e7a0a6b8bcacde1b66864d3e89ea537d2a0d890af09c2ca288fe2cb3487c4f50d8b9ef18bea2b842e443d0711ff7c4e9e0179ff9fde11532f6a1c56bc7bc148f43315df7d6d3a7c3fc2b856e4f1ca8ceff7))))
(pk 8 22 0xc8ba1b2b889dcdee8beef7de8fe5e82c1b6df1c569a2b3709876af62973bdf58a8ecee73d5c0b81c4fcee951c2de98caf132f4446d3be6caf1b5665791e177dc4876bd844c613708fe77e9cfbaef1034df265ed5cee6b1344b6c26c7b98c1957211bf1358688e791fd617a91457ff258f57389bee932cc8f1f71e876549b27e21db9bd427575e630ec1ff8b55f7f480563e24b70959cc2ef791fcec57488bd4b3773889ddeff0ec96630ecf56e2413094513435c70dd0fd)))))
(br 160
(br 107
(br 100
(pk 8 24 0x3642708758558fc4b821fdf8bd5627fa0cff477d2dba4d104bf7f12cacae15c34d6a16e9feb84e5547e050f17e7e678030482a235b1218b85b6eebabe82624b0b83daa8e88857573e15d3e5e8d13843abe2aa273dc3f5ff083cbf8fcf7c2e2a4311122fe2f6aaf57217d594cc9c2504963f2092fd7fc1f97b63e516ba8497fefa6f0088a7fde87848c434962fbb3e92cd92f0521f49aa83bf4b6bf16cc70b98e6a7c17dd5c82e67ed3155f9f06913135d58041b4723a6c550ae628d852ffff25b2282b866090a756aa412bdb4bf0d31cd1738a9b2418a9d2097e4fda2ce2a9150a9b6b26d0a2a98e5c84f36826b76885fe3a6713)
(br 95
(pk 7 26 0x9a456b7ad9cfbb2019f86bfd1fde934e9e4861fdf8166c9ef97a4502e9bb43fbf88a2615e09361f2fc884d3f3cce83d052ebfcccbf1ae0bb586540f1fafe6aed03cc47fea1daf6bd419f3d51e2660ba4bdff840de8f7efc0a274cafeed21b850444052a478f3fff7)
(br 90
(pk 9 27 0x26eaa17a5d366b6d9a6f24d1320bbe03a640bf626dd660c76f4fad46f41c3158ae058dab90ebf43f1770b4e146c98911b8165d92d0a74bbbf8474d4283260e8fdb234675da84962bbea09b23f50e851fdacb90d02c576185d43a157a750bebddb2f53476cf1f4fde7ae15de8fe025c85e04d75fd0cbd3f94082fa69763c7f1b884fe4324b03a4c75b240ee8bcde7e0dcfd9a3689c02b940a857a3bf48f1bc813aa0c3fd7010fba7e5d6758d1379fc9c3565421ffd91e03137262721a85ae266bbe8fc2ebd837e5f8748780feb559846d2fcbc2e0bec21dfb7a0b8ff67307d128324c63cfdb667a85ec8ae554f9bb3eb5cd6843f0d6242cb97636dfc49fd0d0117a3608acdcdd11b907f3b0233dae8ff783f0fd422715eec6d3e5352e3e4dc42c50ffa6d9c862182d7f10e0ccc4b3597b00c47dfbeaf46acbab11eb33cf5c0f25ed9f58934826e317dfb3ec095)
(pk 8 25 0x1d215b469d3c9106b78ac616da0bcefbc2ff542b5c4b9d2c813225085eedd22a479a874dcf23ac98740477cc67fe1350e68ac7e9fbf87ef799a3a8789a02626a370def476c57afd1f92179b84f928b654209ee8a3f4591d9d4cb6d5fc4e856bdc8af8d338f53156338c527efed02e674b8dc0b63e015ca7dba23c364e04b98226c4d2e3b1390c5ea1c421fdea0bb4676336b12e9f222776b0c861b6663b1f9dbd2d7039a8aa057a5f))))
(br 114
(br 95
(br 176
(pk 7 21 0x3ccfb7e6f1d93536a1dce1e53daca15aaafce1c19345c25ff5615dec3b5fb5c8605a0dd615fb39da841854f992fd7b7c673b6cdefb3b9b698eef9b6eaa0bcdbc84f4137bbe2383f0e0f5db8f2d6996b22f7f18e82e431dbac34d4896fa7)
(pk 9 33 0x174f88f9745605fa11a507d2ed544e2bbf2197488066f6b9fe4a1bef7e8f76e8ea2bdb4c41eabb1e052e9f97f3d6269b6e3e5b6b89f4c2b699fbe45b932fd574b9893f9c6f9903c62e9a2a019176e1b69558084d56cb1f7f6fe03d5b37cc07c1f7e62996b0b77e6b15ed02f7b027d7fadcecbd334743b7e3928a85ab3eb2c177c82e4be62b3398f9d463c2ea31cf93a994a972fcfe057f0e8acfd7f2858780532340796899e27351dfa215fd6c62498c4aab07db22c807da2dbcd3e1a213540aafaa8567442238f3aba5df6fd877440307dacd96f772fcaa9f23df0ff5c4d136f5ae762522cb60199e6f7d2ae4a977d9f1eed7708bdeea67b52ff36187ff2cbbe7f9367ad586a7bb2c5fd5dae4ae17d096f5dc86dbf32fcd41f8113cd5466971e361dc20522cbd9b3cafed933cba434f5806257d5fc472cdc201814ba63fe2dc2c76bb86be3457da3581fb1286aaf5c8b57c865d930b60f11de7f5dab700d572197435ff322fcd55a7acef83ec3f393e283bfd31feee6a970797b49806fb219749ae76b853ebec231d5aa21288faef837458f9bdcebd19dda07ed9df4f8b22d8bc1))
(br 75
(pk 8 29 0x7e6f25070b31fb4efc5b9f92acdfebd22c2346fd327721ae32e83e479fe5d73af7c5dd1127ef2709dbcbd978560eab957155290cef98b53e89c146f1282fa65e56760166f4c8ed580ed4c4b3ed0141d82ff953ec127cd317a2ef27e511b81662033fff46d18b78459e4fc109a5f1fb58b70c96f0404ff7d3a8f3759a6472dcbf239a10eb9dd5f59d047cde679f92b41de97b7453d677c8b4d806ac184bcb33121a09ada64b7be142efd7da135bc27fa35c106e69efed9900a3f63e2fbd1b46e01b1e3392c33a2c51797d810fc9a81e7fb)
(pk 8 33 0x1c0113fd9aa156e996190cde3aed3b8ed260f4f5916d749868e48623e4dad13e401de959672f05d2d8f4f83a5e57e66f508212f0de9a6b11d7a7e40b0fab834dd0261939a88b35cb325916258ef22e7e6b0cf02376982e0227fb0fc6e6b25a6cde0f83d26c33b8172e3b806fb4f966932df6df86efb2a1dc89a8283b13935582aad03f40e3a357717bde365a66f6b9f8dcfa2137ab00b0d573ba4c1e207ece8ad5710b6e7e7706c9847df2fa59c0f03cfdae031342e74577a0793835bc3ffb159b9a7025e0792c6e9f92ab0fdf22b370abcce9a7b61bc09f64e0e69c1bfe70d30f60dce5e43409ef4b02cf913a7d366267a85da6f4b9a92be815f68f)))
(br 112
(br 100
(pk 8 29 0x1a0f118e4424590d420c989fe9735b38df4706eda0791cbd3a3f3ec4a620f2b5d97913fcb215f1f08d7c23f416c54695c1a1e975081e4e62fa2e79c10886a58225fa701abf13aece85cbca22ba843a7eabafe25c157c3f3122d57a382ff58fee8d7fa7dbb3a81bae9d7e5e75049677cac74ac86163ea157c377d08c1db4565915cdec3c2bd5cd3c2dc8075626ad8fd573746ae7b477dfe824add01)
(br 94
(pk 7 28 0x18fdb5d575089ca1057a884db6a229a839bdd27d6934c9bd7f7d3be4d6da59f6b32ec3cd3e713c56d6eb35615c66585c6b6c7e23c46bd07c9ad700c197a8456227e93ed0cd30f3ae709dbd76fa5e3efdc1006379b)
(pk 9 30 0xd7742f0f916c5218dc9a2a6f5e9f1b9c8bcd0c2794ca0afcbd0feec1e7903efd04ae3e95b6d024b5ca0bbeff62802b50fee86122d32373cc28bf2f7d76bb83b7e3731cbf6baae777fdb97ff486211c85d341f3b84b90ed6d6ce6fe715c6aae5e26cccfad4bf00c09a6b38bf69a699e774ca66ace9e888b373ee9cfb7a7d2a1addf687f057fb15064c151ac7ae4590c3ea2ecd323ddf17a697f025ddea0857498ea67e6b7229b2639f415eaed69e6c452b5fd044e172cc6ee107c553302bfc8f35077d8facd17378df7f0097e309b6869b437ab2c8af5cee3ea6a8abe2bab802369b8570d4b0afa72e36200817bf00a531cfb1b5aafa3a92f6cbbdd264efa144717551cde9335c68de0e15f4c6a95d32450c2377458fbe42b98e5fe9cfcf3744c4de7dedc134e41312bdc97e937d253785db60700a0bec1fcbca201bd5ce56bd1d6163e68dc4a591f9d374179303abe4b0c2c7c4a577d8683080ae6042bcd61dd26af53cba251379f9028612da648abb498a8dc1f1f94d1f974bbe49964057d8c7b9ed4f)))
(br 111
(br 106
(pk 7 21 0x5d9d2287604ce25050e56ddac5278aebf2cd040b0345e7c2b84a0dc98f0ae2586c19e53eb97f98e2b154b0cec798f3f629672cd8331e5d58fabe0ba589fb66f16fb5729ffa3fd0a242bfd62e9c45370eff4b4e2b9674d85766a042e3f6d8ce1fb4fb3763c8dd8a05132f)
(br 54
(pk 5 12 0x5e01afe5e5f6baebe96726c35b65b7c6d36a4d891145fb726f150227d8a3aa041657)
(br 102
(pk 8 28 0x1e4ee452666aaac2486bf0065435bd9dd10b33434572f2fcfd7fbb55c571790c540350afe4ad7bb2ce36a877d2d86b7b06a28f580f2b914596ebfc5434ee0557cb6812ce12fb3e3065e2a435bfd615c77fa4d9f51417efeba0f9332f2193e7f7622beff9774381edb1ba5d0239bf851dce84ba617beafcfad47f765d828a9dc24779c122bc105f5d4f8dc75fe821231fecd3221650e4a3fd5475dd572dec56ed047fa0ae5aa2beaaf8c145d26cefdbeb26624ce26cee2bae40bceff6e90cf2851d15c5)
(pk 9 31 0x115f6373be4f0286ebb3fd1aee86f8700c050f9f4a88a4fff04e74e113804941e6f01ff44ed5250d6b57d9a675fc7f99fb4fab64db55db1ac6125ae43abbdd1726b2d91667822e5a77bf69f1231f0fbb435724b358da56c6609019a7f1a7c4fbd1e49eef8dc5f6298e7d8dd7afb7e30c7ff598405d9eeceed4fa566376a13bb527b79662fe3f56790b807f60fcbfd1698fb7d2fb0e5983e6d6831d6c8dcd3a331f62bb5d5815a6bbbd628c5566386717e08c30df869c6d6449f50a1a395ec6d5d6373b8fe1fcbe3a450eacda0da682c5998964c89c47c8ad063ac2c9ed73b83e22828dda6d456fb721aae5bdb23a1da1645094ae591d42ba5890b24b0104c09f705df219765c67eab8dd2ed06a336a89c1e31c8659b140a3aba0f0b976159ac78ce7cb06d7ac023a3b89617ec17811b472058bb575c8069707c6e5983f0785cb3408dc1f853bfd1f43c9e4e60df4ef06fc1d13fe892bce6c934cd122a05bfdf62b815a65de91a7ce052ce07dda6d86b72cc2f9f79b8a5ec774f268169f15c07cfc15cfd57850ff6459e83217ec6e816b8e9f630ccebacd5dbb8c1e1eb21b9283ef45d7db853efcc39feef33173cf7f2f))))
(br 90
(pk 0 0 0x0)
(br 106
(br 95
(pk 8 21 0x2fe4a0c97b155c856092c448a0fefc230557315ff645cab51c969b77bfc1c92ee41619d9a741db92eaf3087823969d8f8fc944737b34db0f63c57fa0d5f92d7f3cae433fd0125cac74b2250616f4871753e57f412185c745793078c61128fcde392222878aaf4ef10c1f0a2b8bfa5c130cbf852281e3918402b91a15cb23f22c9d9f12618f9ac7cdd48a7909ba4194a2577c288d010acb83664673657a1a993f13ae6041659afa3913caab6d9de77c3a670cebf1650a05a4d32d49fff3eb2cfbf682b9ed)
(pk 9 31 0x173eff3a1d1a56010846106e6979d35705d897b2e02a7fe843b625d385f7f2f447ec1705e75b602670e830c2a59021a5736c9fdb58f15c02338ea23817dbcd1be3e1793c9622a56dbeb789ffb4202b4d326f5d977b61afb5f8ae2b22de8dcfc177d5dc13a4bb999e4d455f43c228bc7e42290aeb7d979d5d914092d0a06fd95c4f3523d2ebf164575633dc9762ed6c612ed58dd7259afdf7da5fbecbf2a7dec83cfbda59857bb9b09fff378c51ebf6ce339a7b619f64bdf63bab1bfa847dab05ffe44fc13972ecbf1a6a3392e452c0f7f95c2f749d3765ffec1d63457cdbd1517e0d7f9d5fcbc7e6e5eb1e177f8ab647e1b8d50b1f5d8ae015cc09f631d266bdaba278163bdd914bf93ee44f0515733a8585f6a09723bf45ecaf145654973125411576a187572a11fbb7a496078eae40b37b4efbe61f686349e1d375fd4282fa4b0102e479f2e4b2ef))
(br 100
(pk 9 23 0x386fc9e621b9d01e7ad8715aaec33b9161fa28aa6277e7c47c27fa065da210785cdd4cb50916131388fb4e7997b5c9160f84389d571b5a7c1afe08ac4ebf2b8bd56bf6a988ad3d67083f53cc41ed3afc8f59863de8e483f52b592f6222b25d397add4fa1e1c9388bad1f35d47985e7eae20d5cbdadc74cb7d35d52165de12aefa9985dc274e9cf7c4cf4e8f2aed388727acab91fbf120169f56359d4f5b0613fd0ea16e4b33be45e28b73e93ba2b931c96671b5c673750b772570af3e20fd25268e9f56d3e6ea0222d721a4d00c67353bbbe27e1c5dd642b8efa51f84347334471b45751fea7ef42b84e120708d2c71fdea8409bd1f92cb303dfb14ba317717c5c048cef4256e9eb2cc034f2589e5f23f617b1f90928049eb1770aae770784cc505c2fdcfd914bfcf83e7ddf938c642c8f616485aaebfe908401f4e1c3a658fd8584ff4cf25052f)
(pk 9 32 0xfa9fbd88a69a7966bac9a74f25e4c977ec0d4f6dc10f29e967dab0e9f7f46b8279f489c82f25ec962457ae104822c9d2087b57518ed619fba85db6853c8ad7b9a1d22247f629f4bc1718a28484f3afb2ce0f6da5ae363fa622959df2cc5eeea2a9719117df73e41108060f00a14f2992cc55f63554f120a7dd713c13cbce93ba5f63384ae80a22c4bedae092763e991fe05dc4f3512d5d7f50b344f824583c12224e852ccf22ab7207a4ba990ea3df62b8385f7d4135588611d42e1a3e4e4596db64bc45deca265bcd575fdb6ae30bfe81cd58227b7bfb0e9f5e4488b42446715ee43be98449c0f0feb3e96b8aa650a17b4c4e2a9e55da84e3b4203dfcd322ace0bfd068ebefd9f609b41091f7d0bdf770553f4d6efbefa4f58248fc124cbec5508b9670bd7449bbbe87b5dd25ec5d2716e2e2785082f2a11d00d759dc889dc209b92f68500fd8ee0f7e09765593f423687f376d8aefc4e03e7eae1bdc87e5701e045f315fceeb719d9a1a059f2368ebcc6e6221499144498543b0ebf99eba3f97e45277484f8a4a5e62817e85f82fb1317e3a36816ac4ffab93bed38be9904c14fab31b62608257477fbed))))))))
(br 165
(br 100
(br 109
(pk 6 17 0xa1fa0f22c4bd2e13e46a57310b20b1ceabc1e2b8905e09af7e2b57888278ee96b0bdfd6166b27806071d2cd054c632dda89ea6af2ff5ca222963513166af2f134194fa0ba4d757)
(br 166
(pk 7 25 0x25f48d4c6bd5d8d41d5f6ea3523e5e896c98a0aec0e57dbdf6a6156d533562bbe35e39a71e67a62fb41535080fae77c53e3cd9f7c7a37a9b0c07d9bec886c6a3d09414b8ee8301fa413f50a60e32b646553d39a712b0aec83f61b3a245ea05314baf08bd4bc94724f)
(br 112
(pk 7 19 0x167bad94b3126d3c625eb8daa1d82378bd7e074cf889ab60a2ca0def7367c95cd72e32b8d14e5cdeebb038c72586f489efa455b81c1f02b8442d76836a0d8891629537496d2e7a15c0a6f179a80e4a9e55419417c6456bba6ae04386fe89a5707b848a28eb95f8595f3a37ad966253d12978362faba5fb417e0dae599f615f6b0a081dc3c7)
(pk 9 35 0xe3fd0d0d97ae3f98cb2f06ce8575d3cf41836961ae24c53d581e7a6beb269dac86ead77a1f37647c13ea7286cb942de318d85112bbc38bd13a0c125ea9f08a588d6154275915dc4de510d8df6168382208f75da0dc2bd58447c1c03cda14072f83e37d84654b30d8efcded4235c74176930b5eb4cc63a877c60199fac86cdebf154ac717ced25cd83e2991f618c68a075de160380f378a229f4f19da7ac2cc45e4b341b581fa42616b0dbe8c71e8bd364b5faec881bc4a623e7cac2af96c6718aaf9676f3e7b41926ce8d67a971906d7042bf28a3ea264b80ed74b35209e8a61b526514f997e34d9561d416f0ea6ed0b17cd442d995cc45fcf5e2c3ae6f2af5b41b0cc41f02be322be8498d7a6eb5545b38de44bf15c4ce703a9837a46b3ce632581da8a2d066247d344d81abdebb84c697010b0285f37e418c6e7d063780c2fa6c89a9368200ef54deb5e3562458a29e7089fb))))
(br 95
(br 114
(br 103
(pk 8 19 0xf21ef0bb98c77b71ab85296ff6d394bcbed261a338e9a83ee3ce3cb4eba1362ed39743575a4d5de8ac47cd55e171e947da770ad847cf2decbd98dc4957a8b19c84c610e076c928a4670f7d8e77926d3475bdaeb4b8b97b579a83ee296379dd6ff478d5beb8916d640e4a07dbcd30f3edaabc7c929e97b0222d7b1dc6a9784bd6e83ed35bf3c28db3d32cba339bd0af35ed5c2d8de9ad36b23ad6ee396fda8179d7)
(pk 9 32 0x328997f629fd709dcbd678babcd2e6b2a0c7a5269d7946d6a3307d4397a76812f4ac1e638569c6cf3e5134d3ed060f4d9f29928f077a658adbd7f71cf8d3c2e0f57ccf534daf417fb1475cbd0bece5ed0ed5435a53df13f9c4f635bfd09f7a0e7d4db5918d3c0e1f1bce3b85f6bd744d64b6aa0f5ba99127df4a34f07f4e03e93bd3c627983bd428b2e7318eabdaaa7da651b5f11f532d34090aaef6eb1fc9adc2e72989f0a35f107187d6ed55dda8499df6761cb322dc3a0d365ea88ee7a4b145aca322073eb113bb4ca23d31b0e3b4f1b14195b8587292d99e0fb8eafa6df66b25b5942bb502a1c76d3bc95ebd3efda046f3b8226a143bef73ebd640e99563becb15a2c17c79bdc0ebd89f57e64f84fa9911dfd32cfbe625d994ad83ade9dc6c1dffa9a1b16e147557c8b7921456ef4382b775ba64edb37d63df296317aaf4cd340d78a63ad3578066795a4c36b714c89dc27c8583836a228a16875fccb4b0b7f1bcda618e96186084f32b8fd79b1e119965107d5ed65b90a6b7a22d674eabff81a172f7676c8ed7f290effab2598cee6b5d))
(br 111
(pk 9 31 0x1b6bd6aa3292ea641e5b4d6cbb5a75d8ac9a36e3b89f59d39cfb796b159ad58e15c9e0f0ba88752cd641785811e417adabd4b32b2e90a5d35bb6b27a4c8b634512ba0577b38790d564b71135c4ae19e05f63d71dfe78cc832680f6aac1b3bb59f7c75ba0741835c292c4b0f28d3cde363c62c94c670d7171d02516b3aa1add9dc0371df63c6d06792ebff84e151870a05a8bd67140ea9461e6cfa97aeeff0f4ea89eb719bdd32d3a8c9e07f1cd3fabfcb7bd298c7faa8cefc2f27a902313aa2566f711a5c615e646f1ee6b258eb9e15368113f65c2137a8d5ebfe26878e14d6cbffb45b7af1f5902830fdeb0b6a636bb1ee1d07f43295d02ff72b6cbbe3bb465e10aee3bb45957dca52b446511bedd171108bd15fe96c96e5717f8b9f46836fe3d06bfca57ae26f3a947fa295f6184ccf291e33eff8e5f6812590b365d532146c45770ac71b70b4e13793fd764a52bdf538f1cdb0f9f3e89eee119bab6dce2eaa162bb1f32c266b1dc3c9b998f4776ce683e252abe0cdb5edf6af37c1)
(br 109
(pk 8 25 0x563af37d4283753505b6745b6b221df315dc2d4950ad51754cdda0f79fd1adba98ad673ebcdf73445c66ac7321e6668708f48c3d9913e5b28550e52b719dc2ed6db555ba457412ca04db42df8a62386270aaa2ee22114c32747091b8c1e07bc9f59613c5c1e216ce0877ec0fe913ddd7cc7d4f3559c2f7f4efddc13df5c263172b2cee94cbb88f99e0569cbdafd1629b4e0496bf2d8b9161b50e6ea9915e9d718bf56d62b9967daffe9335e0f3ef497ef27daf627a7d7e9925b19f476df1e2fc94af571d3025efd2fe44dd4fa98485210ea59e4572e897a72ce0f2e3990ae4b7d07c1f5)
(pk 9 29 0x56177ad32cd438d5671d0166c6af8d05f226ef5e4d771379aaf585dd97726715e9488fb592ce9b67853afcf97ba71a7d73549b41df90a1f0d70df5b88069f02aeca2d3be333c1f3cf083b7ad7450d5a0f9ccf07d3d623ee122a0a4c0fe9ca7327de916726c6bdfe1c8a5302a4da62687de4bf7c9b30184dcceee140fece0d67b8898d4db82415320cf9942e2f6ac3df4db67761ae0a7f0cde08c7bc4018b3bdfa15e9df9110bb6810d55dae514f13cba8cbaae532d5e1350b09ebb2cd477dfd2e80bafb33673e5fafe420d3d15807e65f9269f026bdeec80c37b3e338a23628f69ba510337f0228eccdfd1065bd00f666f7447bd2385952ce93a7e8782e1b51ccb72a7db6d757af41e5e9e9be09dafa8249c09b26706fa26f2511990f4677483cbf934c93e2ba8e8dbb4dea437afc2320868995a906f670bbe95fd44c82fb63931815e99c66a8d96d3337ba41e0babdaa0f4cdf6bf083fa7a912f6f8c9a4cb594d6fc7))))
(br 90
(br 112
(br 103
(pk 8 23 0x698bbcd2c75b1f109bdb62c896d96da5cd31fcf755ca5d12534d552b1b6750b8f755c948f97b05c84f40bed978ba6df57a071d442f35bb9526ab9f21b3794a0a5db65707ad5a64b6b22f256df105da62f8100e9a6f71d9eb5c0bede9aae6d9785e30875279ddae6ad543ff081f5ecdebb05c1c3af91a561d15c42e885d36771e9f728315f8aaa03fd181dd1ba7f5db1a2e8966d7354b9bdc4ac2ea2179b674ac85658d138b5379e331ee2fe47108cc2b29761cf937958d1b9af7a409786b262e37a9af)
(pk 9 33 0x1873af7496af9c57b8de5709bbbfa3a366214b2b15c6e071eff5b30d57daab08dc42a12b33da9f71e1fdc5bebcbb4a711d554fa8a3c81c5c50fdf3366f32f16657a669815769e5858f251d6981c3aa59bd5f165e7d29a6f707862bf915e67f3795b5a314d33578aea155cee2783a8cafd75b95e63e485fdcaa9f2b71e8d68c6aac47fa3a2f3b69ed8256f4d1d4b81ceeab874f4ac29c293083df72781f6dc257e989b4645bd00a7f1f4fe0d679bc78c8b5e17e98745c45560fe96d4499d4f6b8655dfd165ae0757c97c4895efad94b9bd8f312bf6652a155c4b31f269dfaf3b0309e91476c7cf27c9974c45070b3af0d3b83f332bd76931083d4d744f9329d5b9143dd3039bd9e1d987bb172bef4cc2b8cb8ce92d2e45e934cbbdd2789ad4c44de932ed8bbe9a30342f5eac079e94aae5a2172bf32ed4232b155dc2d32b8d85eaf1b65e74af17519614bb6c2e67b1f3d2f784aa95e07566f61e8af5ea31d259552b55c45c37612dd8e8e41b4b07cf92b6bca6e959ba3b1763e57908ae0f949b3e951c08db63e0f31f1b0343ec2973746137834bc2bc092e2e40bea298d783e4f51c1))
(br 114
(br 103
(pk 9 27 0xdb02fb65e258d9b6342f3f82f2eab8f38f1b826a597d8f3b9551d0ede9418dda8750bf99bc1b17f103df61d6bfe84b850db0cf18fb6a5ecdefa214a4da5be5aabdae5f2b5d65b9d629dc0e0782f9117d3135c56637a955c6f17bd34a0bbc9c42e3bca50b63e6357de6aa89a5ec388cce225e984d4b292557bf917aae1ddb6b9ba99c6f55d40c85f3c9d477c38f29a3acdb70caa929b3ca17c746b5835db729f72e338b8060f8dca6041705d582e7a6334d7be5062585db6c78795762f9b0cdb2f7d37884bada84497796a345906bd2f7df652d71e31fc3fe832f5fc95641ce2435eca19789b2969a2185d16dac79f4e3438322ea3ad346beeae51f7c46c630190aeeac783278c0de18d0366fdb43f9e5aaeead65347b21c03f1b0859c42f6b3e40ebc6c79e4ad8fffc81a977589be26730cdcd3178f3f6076f7d1199f96613519d2e378105d038a1e9667407159ba05dcbadacaaefad06c3b5c78dbd98af2077d91dd)
(pk 7 30 0x7daf6b98d863b79aae0f874f54613c4fbd57b5494f4d36789ed6317c8bee26f388298b1e17d8c6e4b0143ff4cf3e4d63a6dd193d6e60f4caf173b188777a23f61d0e9e85cc5c4d62f9086fe63bb6e85576a698ec2e635d0d3fb70de8062f83e52d9812bcbc7707005fecebe9bd583e05709ade62f3bb8aae447a3bc51e4a6171d61a8727af4aa83ea3318ec6740c1))
(br 107
(br 121
(pk 7 21 0x36847f286f7e9f465f16f228ce03ae36f69717195f21da91b942ac50fd018bde20f5dc10ae56e24df31a90904de5e315076c5fd900e525deca0a5e6dae963566141812095914674092c5e17d3374bd5314f4d264de2a08ce5ea29d)
(pk 9 28 0x1b602fb6e29a10e3dd564ad363fe98ead670fd8f470f1d706c120b55ba5e0d37293f9bf33cbf132bf6a87f8557db36a1d60a8788d7edd2056c81fd970c1ee963c477d913c97e2ff45fa09aedbe417c9a90e5ffd0f61ccf6d87511e27c885bf7128878c8958ce363511038b87f654b2fc5f0ea60f88bcfe067654252c79e5bca66bd6376c37e3780ca26a59c76d7045bcfe17d86a0cbf5217ca444031db643c6799c28b2dca65261316ca85b337b55326a9103a0f11354eec6f79b0d2cca62274bf4daac8ec42623dc0652e658babcc367f2537e3aed8cbc42f9e8d6645e057d76a2ffa6db3c6bb336e08c4b442695cd6db37507b5416cdbc22a635da9d0d4762e0f316cd7659b5c7f1bb64a4a25ecf2073782efabf038f18612d129abe9a28bea56536d994b594bb57ad04de07e22f33e16f4d99942e5ee9a0948edae1fcbd43a28ca1b8d6f4423ce3d05b2db08776fc74bd532981374de412b8476d0a329bb5c6ec0bd7536cad9e6d86899b6a41590db1f1d96717de69715f89a62f45c5))
(pk 8 26 0xdb05775e9ac7745409046af9fb05f145efd8dfaed53ed8c1eacfb02978456298cf7a56e19c0f3beeed5aa7cb6d8cd0a4b3c8d94d026311608be2f15f4cbd27815a6d5a30e8dc1f178a67a524d2f6e22b8be265982ebd0345bc1f15879f2cc2e8971a8df7c4fa742f9e91502abdd8c6a30f6ecad322efe95c2e4f0f74d8a82598bc8a81c314c852831b9f65f3e5a9e5d22f5d05c4d217eb50cfd1164b305f2cc6bd31bf63a0d0de146c420f12c3f8d8befa216d98cc364c2d738e1a15a9e8a0c790f2f05c1f046195c857938879308f4963a811867f3387ba0dd13e4e3b2770ce6ee9ddbf035bd0221258fe67b5c9e6a1769a6479821b07feea4b63c26347daa9b00c74b33b93c63d7408dccffb33))))
(br 80
(br 107
(pk 8 25 0x2f7ebd5a63d11f1d40bdf260c8be5ecfbef0eb781f7caf5027af488f95f69d4da8faddbf502f35086129b55a66f5127f14f57988f8341fd2d9b55c228a99f60585dd8c60e7abc8bb6a2dfbde6c7cc81e5ec1f37bb49a07299d376670f3f78e7aba4bc3d67c5fbb1d1eb4d2efac9f6313133ea810bbfe0874fa2610934bd8f875bc0c8c263ffe5b684ffd7bdaa1bb23dca4f979b285fd326de52e0e89ab14c74594b8f7ca4adbd9e55fa109a5e75367473663617f1d32442f7e9d354acb744297378fe82c376a05336b)
(pk 9 31 0x7d1d3d40adc45b2338bcde9e32875f5b3798e3fbcbf41881fa62946517cf896660d8bde7d109a3676fd513d53244f50e9e908179d57c37ef4cdda1e616019dcd41f0d944c45919d3ef34cc75bfa4fa3d61659cfb33d71f53ebd6cb0b17a78b9e4ed29130cec6827d109b33a33b8e1aab9f6089e3674f69058cabaf617ace74c09aff875f5d2d60eaf4f55879f495fa9fe5d9d2f4cc7f5d0ed4a259f5c60f1a9fcfb3212d1a889a671ab5857f604dd791dbb28fb50226b29da344d3ac39da5f19c0362fd1a898a73e16daba43ec35e9ba2d99fd4f7dba5cf55d1ab5894dd71febb82861c5e758a6b6c31652e775e8be3382b182ffad7ae39ad8f4b8fe6af551e9817fa7ad198e083feba66811d5bbdebd0168cba1feeda631c135acca3aed5f31f3dcede38f33e65868ce029d135670feb309ba0d8f28ece56d33e46c0d0bfbc631b5ebd4f5319e4741f9f036c69b6293fea4d63def77c4ab31970caf97d6e7aae9ef1da327dba9b3c85dea260e9b8365665b55aea15d85cf77455f1cb15876c948066b2eb0d7ba72ece93a6727e09e9d9020a644d4f24f3e7fcc6a30874cab55c1a7a6f07))
(br 114
(pk 8 26 0x5ec79384f23ab4cbc2f4b4f17d6e6ea392b3b941916c65b97bcb84c66b2796fa66f2b1715de8d64f3a10ebdf8c669bb8da64a61d22698280ed4bf03c099e62a30b3bf745834c94cee0f6b24f4f9bc0a7632ceb1cd63b5eb6d587f9eb306553183aad6cff4b2fe03204963f97b1a889bb073e3c838659d81dbcd92f0ac84de3ac7562e1b01db66b1e336de58f0d9f5ad94b8e4da58cf6e6bb19f5c08814f6b7e5fb5c854f328b6db40bc97ec60513daa65465311f3fb)
(pk 9 35 0x699f2a39955f2d8b2338ae6b2b7c6deec794ceec2c4c36c30885c737865872f1cbc8f35f0d1fefca66a4d8ae59addae79fb03f418a37d85cad862a9a9bc57bf0dd653234f7f8a5f83ffcecfb17de9fecf1dd3c1ae193e6fcbd8cff3fcc65e0a1bb46339350a9f0d0feee3e6defc9f794c94cf45f9467f14dddfe172cda0cd06535e9785e59147c3ac86729b15feb72d8bc3cedb3499d0bc9e6cfed572210bf6991e6ed2622ee67934fb1eb4e93d35e8ae71e8cc6367df98130f4f889b34f07089dccb31b063d5d8de7f3ceffa4bb04cbd86935bb0b55de659877a64f7d8e9a8fe995e8ad8c373308f8ed461774b0e3e4bd33350bffc743bf61e9fe5e443aed3e6ec5fdf222de798f4bf9f116da90b3df95c6f1d8ced3728ea7d8aa33c81576e94cde8671b9abcc570cff6056cd33021094989a861029e7f6a10781e7699e384f851a9e83caff48ae799d4758eb8476051bf5))))))
(br 175
(br 100
(pk 9 28 0x26fe9b30d0626bfdbea6cd5efbf216292b95f5d251b824f471eeca8bc13d5b42889bf2218fa566d4c60d425d519390a59d3c854357c2f278d167279b8ef8a3bc109f8eaf29fd827c5616dd33d869b7de24da083c6e4aca1985ab3e95f9c276e87c7da9b9c8b3b8268f2ecb86715c4e437983c952ee7711b9acf54b13f8e579e8554c8f3bb501556fd09f5ed2590de652d99ea572ecbb772f0f43ce3a504a3c43e27e5cfd24f93eac7a720f7d3c867d854f378a2ac44346fbd6ce9591f54486a17df2ce2b22bb08dea34d93886a49bb70aad401a98a6c5affb157383aa3e3d210cb3b9c547247be94abf8ac2b31bdd9e33fa55e598ae1caf7dcb8c1b53ed79efbc3d095e971cf8a45cb38af8915d8af7ab27ce41f0494c1f32d7ab35fcd65c65e83570acebe808592c57798bc5f07d2b23ec9d8a0f92acec30dd71c37f62bfa9f6b3b41928bde288a794188fdec228907eb4ad7d83d8c23f6e2fe2494741eed50add8317c8ac333d8591ed4127d6a093ab717a984c2bf48add384e6b7b5e1dc4b7b29974a0dd2b31674f8279fb8c366b74a842757ff)
(br 90
(pk 9 38 0x265c4deb0b0d42bd292189d7612f36da5ebd5ad32bc83c4de4c26550a5dbdd77f6565ec283bf483f6ad79936258f72a5c6baa241958d07cbdbb584a486c3811f656457a3fa5c1f2790ca5e613830dce440aefed28affb2189d26bb3eb508f1bf976c617a822f9d8b806c2cb3ab4ac6e4bdfd26451ab193cfa1f2190255e62259bb9028f0482ff7b30766e815d0786a54f43f91e392ebccde7725097d83d2fd2205b66d72b15614b90c9e6f74934cabb63c8f569f694a5b32b2e95c3b35ab867bb8ea5da6a332f6b722a4ca0cdbaf30f76e91d35e7f20e187f4307c299daf5283c62d79e41f6183c8a7caedf5024ab72790d1eab8d33b5d5198db32f03a34ca710f4ac955584a4363950928855f28f48827f2c2a4de33d1f5ec785eac82478ec54572b971d2af67ed84526ee1e9377a6eab8d9ddb53ea0885b64a479f437a4af56e8b1f6985c7303ef05e49fd2b26afe47aed8720c0a148b5e3d55c94277d916856f76a83c723d3708f485edb56a052e4515773ec9a4a5708a184b660f9743a40ddb513)
(br 109
(pk 8 28 0x3ea17d7b59a33b8e0d129adc74dbfb89e53f58e5cae23c82e47cd9b8ed062bc58722b6c3a1a2e57715915acb58cb8f5e95be63ba58af3a76939158fae5323e46bce04174a0e435616acf83e659f24a81ab83cfa4d254f95c7d13cf95897ee0f1d227d799023b9d1df6cd58ef31729adc77fb9f489ea7dfb5b94688a41e40a2e610fcbec5c57d312d8cfbb6af19add1779884cf0794197b36fba98d5edef0657cf381abc1)
(pk 9 34 0x2645fc4e154621798debf86a7adc571a9393eedfb3ed283c0bddbec27042830d3b41079294b190c3a45b3057b45e94d3de6b722cde9b4bb8ebfb669ffa4369889e5046a45b0e9b0aa997b79a044e5b219c48af52e4a9f3e95dffecfa79633e8896cc61f0d7b4f4ad1aded798f55d4f69df63d42ccb56b95471753e47519c74d60f2dbcc9496973b55f5b9963d22cf26f33d2ed30783e4a8555dc77f2bf9b3824335d4a46a76ee28f66e3a094abcfe74e27ef43b02bbf7148d49e5310b5f1de42cdedbbb0ed8fe8ae5997477ab9328697698eff6a3255eb67833b502aba8db30992befa48f00f9f219280c9681016edfa76a95fc59cb95e5714bec1353e300682bdfd9da09c1db366bf9dbf5053c3bfd10de41e5d209d84d4654ed1555db35fc4e0f2537a5d86721fcc1139a884ca9f3e9d0ae851d0d22ecc7215d59748f15dfc1e3dbd09ef3fabf9283c573ec0884bbc7f5))))
(br 180
(br 95
(br 159
(pk 9 39 0xef4fd9fa05b7baf48a6ceb9735ab8cddc2d5eb0ba265fa80467253d76d3e7d973ea9079470d73ac2174bab494672921a7c36076d83fcc2b42d6e15d70632c844b13fd6fc2bafdc2a7de1fb3ed83e25f9960f7dd6157948056efac2baae4b9f52919c36e20be0ccb6d973e60f0afdd5ff4db1569ac2ed22a7d4ffcf33d76c4cff364510d8acb88ce52b0a7c94237389e33a2bec27f68bab8a7dcb5aeeb8cfb2edb7a9f596af09a859d817294ffa8cefb7f996dd25bb572e23b24e8c8560fee0c73679a2ee73fd14cb10bccc1fd983fb88b76ef026f0050b8575a1ddca6d39da8c77db37ac21dceef4b75221799f44ce1433844bdd585de35d45489e623f7128efe1bf3d02197af07ac3c27b06d64455a106affa2baff9f74a1316c9660c3d2e767fabcb24b83d9a2702abdaca858b642d993c8607ed0845d571bb4a253d11de22d95f90c23fe4fb90cbaf6f084de53f67dbfdce2715d57299aec267dfdf36b)
(pk 8 31 0x2e650a8edffa0cbdfb7494d761d9e339f5914ebc1745359288325233fa8c7b9d4c35eb72329aae57b334a626d39f73eeeef5bf02e671836bf77dba426bf5cd182bff31cfbb5d46bad19e73e453d7a41def78528e347df9af67fdf9498ffa7a98f3bb939d9b767ab9d465a2d3599fe1dbee67bb90dcea34d9832155a6d46bfbd30b3ef7e9b147e3d337bdd9fe8a42fa831cbabeee72b933344c5c5eaffefa74a32db2ad2b5da8ced2651eb2d389fb23b85b776b27245ff8e14f3a99a1a53b928d7b28d9627a28ff5783267f6e912fa0d737e38ccdde1314ebc13145deec566db5f5fa4b84664bd0b1ead66fc846835cb348b49fd518553cee27d6bed6e3bfdc42ffd98af0bbef2f3e69cc2efdbc35cb945481fb44a7fa9b4e5613cb6fdd3edd4b))
(pk 9 26 0x4f1ad84033b8eeb33ed5f7e29cb81cba338bd974b37db9def04ffe9e02d088b14fb362b018ef7e97371597e6e1bb523c54ed537488abc2b2ed74f949dcf43d2b2ec7b365d18e6a260f4dd719748f1cb66210baedf6773b78a195ade7d4a5684c06cdc9d470d3e40b30bd9c4f1752ce3960cd735423e5484e02d67e9bc1a674b92dca69e7c864bea09f5c4b3ef5d6104fd44f5e31c09807ecd8234cc3426b9e202bb80a2fddfeffc77ff70b0667b5cff272f659d6111717bc5537f5f6bf4f3d67cdd072bdae866f09cd7af291485c4ca209b7846c2773d820832ff5b2658464b7fd78975a416f03904f4faee6ac5252e93de625dd9fe1e56e2d6087f621a9ab47a21938aefc639722791e25fbf25fcdfbcef8e17aa6dce77e147a9761622d738f4827f7b3c56a6711182bfcd19b76262b749ad3e854cc26532c8131a67388d73398cc97f3cd214aa866a965b68bf1bba33dafa717e3383ed38d7df22b1730877f9d8abb29898e1433c60dd2e266f715f89de6671b66fafb3177b9138bcccf6dadd6615d90c44a73613ab27dd2b9f5af1aa972bcd74a7ddcc519ca53e0e4cfeabf0ce47ee94da711ff2f))
(br 112
(pk 6 26 0x2f29569378944957ed9585427ca0abe0d4120ccdb68e547ab957e5078deac5f95e6cabb5157b9972ae365c9e85ec1b5d613e436af8f5078e6ba09b397fa12c29b95741ff)
(pk 9 29 0xc5413b92fd89f4b20fd1ae39158332a52b7542b9ee5ce69f6e32e84ea443ab9f4e448dd2e04f5f138584f4238e24f4ac823e67c5762898b9fa4b37885570b8bcdb67cca3704f1cac4b1a6aa13e9c8f72ebee6638efb1560868e4ad5762a5c6ea1350f44c4e5425127757ccb56b64a2271b5f43609ab823cf86d58046737a0ecc8215c4cba5cd5c6e2f3378ec50f2ae52a14ba7c135d95c364b6b89448978fd23884cdeafb30b954857057d27e842fe395a24fa1e109f2d938d0868bd2c7a098261e6e9727c57dcb3fb6996238dc750d66945ab6b9c1beff7257508261e04cf8d8cefa09e38b9d74b823e9c54dfc6720bd4ae6ba585f5312e5ca137fb01fc2acfa65269067c5552e5e508b90404de0f2bd9d78ee4fb8ff4d6deec1827bab881c9f6a7da12fe824b6cd8b5e562b52b1504bad7038258a837f2b8eeb04dcaf74978d9939dc265307ba4251604fd7a81cbdb7bba55ed900db3411b8bd8bbd8039eed5b447c4f3ed76c8ce52e2395c83d5f5c603dab3e2f02d5a085ed757ff0862125be94183e0905bc254256e2653949b36099b9167771c432b09bfc03273ea7826ae5ea5026ee725d17be9bf)))))))
(br 141
(br 165
(br 119
(pk 8 37 0x568115d1b548b15db293f52f652baaf176645d792cd7a53c30072ed302b5c67a4fa42cb0d156e61b15dc999775fc26194d5cab93f335b9bd8b7d316b2d34db5cf22d137dd190b4a4bd988bb2e0526af4ef11f7dd190998757748912e7786728370a9f52675e5199e5aabbee7f157f55788f8b44662c5531bee514645a9227c5b6f28a08e8f466199a08463a5b4b778ac92c5ae85b8f1df7a12b755cee3f84df74641c074b917d8998b4b350e1a5ec4fbd266e1039157a4586986a7764d8280f46637f48a64fdee74a917a92c522dc252535d9fcdb228985ae9977797a4f6209dbb5c6f777d8487575197dd8b6b)
(br 143
(br 114
(pk 7 20 0xd7a1b2795988bdfb769eca213a254b69c5da9c5a8c48a3a6096dd5c4f0e30703fda27968fa24b3b30ba201b161b08c1f55ca5418524fc5aaedb2f8a65c1208c5a0700d3c0abb1137504ed89f7ad9def6180e5f9f6ad909fcec5410b68d3e227737)
(br 83
(pk 6 26 0x144d7af8f7629ac5f7994ab5de01b1f5e935b9362670de8d4884a8c3ff3974ad76820f9dd57)
(br 71
(pk 7 28 0x42a83053755dbd94d6e22c5a8dc5b2bd61c2f874d58be76da7fa4f3ef0df842422a786d8b70aae599894db29733c1f5e80c0fb5b15ae31bb0a0dcfef1083df7cb399eba42b18fc95413861341)
(br 107
(pk 8 24 0x17d3637228e9758364cc3123a4b2227ebb4e114551b88f384de826e2d7a7f95149a15aeed533e39f0df3b4e23e0cb754763d5f17ddadb258ff2e1fdae129725f8b3092f7a4f63357ac6eb67c637f56a33f657603577ced444f925a7d8a3ad3856412c6d94160de659a5d49f423744b6184afa2b546ea2d50445b235526d9ba8de5cd7c3b14035d8b41b3eed8e87f5987f0f3865c2e33f979c5e9a8dbe8be824f6b778a5ea261b85ae719e135c46994a6ed1bccb7bb4e9f514b85c0577b50fe6aa577ef)
(pk 8 29 0x9f555c0a536b967251546ef78a20b1c758b56837c46361744cb341dd9aa0a11833a8a508a65f7974ef2ce6e0bbe871928466316853678898c5a6e12194f6b836f7a647f5dab5aebd62c9b576a38b556d8fec592aae85154cf22a8d76b761af5a9ded72ce63e70b65cef3b169c1be27d377442d3dcf7e3c5db5b09ce550e732ad977de9ec53eb8e2c6718ec81ec5cb8ef9f3189e2d2239c8a5d01716c1966c563d77ef2b6cea9ef739de5998db6d9119aaa322d5cdb55c23bd12ed57ac551b75dc45715e8ce3ddb677fa8c5afa41b06cc83e703f3e2fb1547ef16445d38bd94183e73acc93775b9e6ef28ab4595d0903cd5cea31b99f3d65dcc837bdc53fbe63112ce33a08066b619e5aea43a67fd44c05e1)))))
(br 175
(pk 5 19 0x828c8b4f9769153e4b1d7d959bd5a5d73bde4a739b8bcabb5)
(br 151
(pk 7 21 0x4c6717fe03f9ab5f76a8881546bb065bee253e9708c0b8b7bda9efe76d91907b894d8388bd2052eaeccf2db9d46f78dc6c8c8982e2d83ccc12ef233ea1495c6e057bd3edb46609196f)
(br 85
(pk 1 0 0xfb)
(br 97
(pk 7 20 0x3e98b1584742d5147e948ef07114dc5636e96b9f53cdc8a11c6c7b9acfbaa521bd0bfdae12975d8987175a1092db6ed15d76d562c23fd39c461709358b1c08f0b204eb6a94e61316fae7096830d8fe4f046032d17a6e204deb4169b93e7d984242fa61356d42526b6faf)
(pk 9 32 0x1b639feccdd10385c12ef0489ab58f1fd2e0f249bc0a6162dbe85ce7491547f14cd925b1fe717c9ed6258d69210b3df497e217778c3d96339cd9125a249b89297050fe9b0782c782ec5b795a030a23733e0a90ce779acfeff7998c345aaf96d8fa67b61216393477b78f739f658f04a91de034bab0b66db65a0d2542ff00dde521ff5dd2c7b4d5a12fac475e2297819f6ca66a96d8b37ccc245b5e4cd3d6ea3112aad3318060fdd8123764185c0382a309b4d466e9fb0496c0eee13c4abd8f58401ab8c829d793c5e177daf4c63fb6dc403248aac383f70b452db2b9145d4193e5b2ed024860412971bcf8b6742ee0e184df63b4241019bc811bfd17fa8316116b12d5099dea14f8265df6076bd7fe4bccd8a1d30e66bd9cf7619fe9336f133fe97f50b7859b8ff6b4912ec7b55f69fd96de998b4ba86b449698dd332881ca4ff5e2856d5adeefad763fa6d61111ded6fa492bdbd6e555ea1ba91cead1b81ebf55a6777dc06941b8974ce085c5762cc5a5e719e7f290fe8376f50df85f49332902b54061b911a7ce920ae9223af39c3efb3a5f7ffef)))))))
(br 105
(br 109
(pk 5 14 0xdb12133be0b141c1762e91788f924824e4d35)
(br 106
(pk 6 25 0x5d0f526b66e3388b35ca97626a8dae497ed2492e571f70ebe33e084c27a095dda5ed7624159ba8cf4d2f32491c562b6924ae4de37524cc464b808a60445e9151d)
(br 121
(pk 8 31 0x1864100561e712619b86e5be2b612b773b6d9a4319d724b008846d72b54ca3950ba495a8d982ed4f81cd5f5aa45932bd9e79a7cae7d69096fa12c1a5c0b7c636b0dc5470bba4d24f4f80c088250b43f34f9bcd542375202a043be0d1934d2fbed52ce6781dd2af6b15a480763252eadccf49a0536dec0315749dad4d249c5905cf5eac862ab919c49f3b3cfabd9341fcdee55cac3ceb64d896d93cfadb6b1adf7b4e3a704f3703abd59cf262acd218ce3933da85c413df304ac2dba139d6ea3319bccb0b84a910c2536db354a22bde058063f9748f357695a8cc6d395eef970fe07e91ad36d22b349acf9293549375273e20a2e2cd326dacd40ef8dd21734c09d07a869b15cde41816abb53ed3b160c2cd6b699a4923713)
(br 159
(pk 7 26 0x1d05c5f0c492e76f76b5669c1d9e73bef11acbc57159e8552e262195f2e623a4f60fcc3a0d9715af6ab4c6396740a6e4c0a1e87caf058962a4e2b95fbdc2a6e0692674ae1cc415d0255b63d13a155854ad02c58bc574c83e276795f835d927de152bc309)
(pk 9 38 0xd4e704d27bbcdd9ebb09aef1a479e477a289a5e9931b4ce7fb835373abb2217bea7e5ebc4d57b0d424e03a87065d285769f2917da71d49ed50b94494360f92df4576912d7c2b69f32bd4254e7931ce97af3589848b61b8fe253a45519ac4bf762b646aba22cbc294726002ef2b229d256981d86b90de71c74faa4d8e9786f2ff306a173a458bec34fbcdf191e99e2fbadcc68612c9a5c893e265b8904dce22f362955d9e89a9f4c8cee71132d615092e2c0ced2509a5346792839a8aeef1ac843a1b7c8ad74349d2208736874dc77ea8a9bc8216269362d241b89d6e7a451cb89ded43d1304cf9bd7209432cd8ac1a32fb79f6aec3dd5179aad234b3c1342a4d74699719692352f1a5ccb748f5ac8813694a1bf3856e29f35bbdf7095b1de49521b95c3fbebed8ad546444a576492ac49b8139c22f684c8ded17b62272cda71efaed8a4b931367dbdb65e606ad979fe45dc181d2f974f80b55873d3ccae493ea925db3023508a26c9b4c779d51a5d6ed44fdec6a1f3d07be9e860164e7c6a93af2bd9ec3b0657c08032a526fef)))))
(br 200
(br 157
(pk 5 25 0x2bc1e6f76b5c36e88acaa5cff4b1c989d7bceeab91eef2688f137a975728162d19)
(br 90
(pk 6 34 0x531a0598bbda6071390c1f18e742ea3113184c27fd2b19cf24a42b5d2c0e6bb1889ac2fe6933b98712fbb1705720375ee8b9572fbc131e247becba6a4ce05d2ab93519)
(pk 9 34 0x6a2d8460f99e56437493c51b5f7b14ed266ed668a75e4307dae4f6b718237d09da4b8eb8b6c8f628893dad285674ee6b3e2dfd86bdbeaef0eed716316ed3adb0d92c2284eee368265dae997dc262a1746608bec57107b5ba543fe1762e6f61c0b11c36451d7d90ddb05defba65a73cb148f1de9ee9356b46477fabebdec4091b533748aadd6cbee4726cc6459e4593b8beb94988966d34cdf79f62814d21180519417fb175709fd51099e3f9941eac941f7d4b90cff6a6f2aeffed2ae540a47882ef7d693d44676ccc56ff8c9ab5e4b808c5da3d379ab5beec5e18ef265fe212cda6678146d37a66f7b15735718f4804d6695093ff762c26fb25ae987811a46f3cda718e27029664faf259fe87041f3fc8ae4133d74a661e8781f572bfedf7464d4bac5a041c817d384ff1d0e1d7f32b09bfcd6092761b94355a150dfa1d4b19ebc09cf8ceabb6c75a4d3fa8758bbcaf0a9ea6789eb02fba32b98220ffe2c62ba62daa907af7b13496d1900b1652af4d)))
(br 175
(pk 9 38 0x77a783d6a0aead158eac35a9673ca65d2c55180b451a0ca6ed3fda09c1fa8fe1e8d44aed5c2bab529dab32afe61ecb9db724b15c1330a0fd3a79c9233cbc2f5e86c922a83a60addae2773d2efbd261341370bd1efb3584ec312f0542564ad67a9bd0c568f14ef18a48f490d65332b9483b63d25beaae23ed52d8ae76a2c361567c1312ef04e5cf29923c0ff49675195088064313a782b9674d9270d740ae9f86c60d626ef5188b4d7a933ca64a65d2798f591d2681ad4df7b5dec3318a8ea2beda4ed564f952cea3ba2b09adca369db7635b2d4239291ceacae0bea9570f108278857ad0af2e2b5d25bec92d5866f2523c5e5b41348dfee2ae25da478bc551b85e0ff492427191718ac507875707bcddd52e67967255c8e875b6d6ad122b3bc4e792ce635695546457ed27c4e5b5c966ad2521a28ef5695a919e561727a58ad75d22a9245e37ff)
(br 85
(pk 5 19 0x4fadf684b0cf45702935ce4b0981cd22f0bffcd6ef7d925f7)
(br 146
(pk 8 36 0x1a52d76d76285dda6f824a1b02dce391b5f6437109d3d7a0f7d0a3daff13a66f36aab4dee75098b27805b6fa3d10b5c4916451ee3f961e70150c441f12839fe2e2aef1df760d6f187afed1df6e9319eff25ab12ea7f73fc9e09dbc49725693895aff4a31c7f259a9bdae97129523d248302c50a647c23ff749888f475be83c2e274d915023fb15c4dea102b5d7647925ce697704f4a8c6dc18c85852e242eb913bb5ce9b82691cbeb8a84ad766f3ba328151b141ee9fb3a20ff8e41ee2ad3fd58dad56cb066f50aedf48f07c4e3d2f)
(br 90
(pk 7 32 0xaf63e2c92c5e23b60737959285e086c1e7723df6e2e915ba48f24889962ba8efe24582ad07a840d9bab728ad2b1e17378cf2f0dd0c99a6d42c7944566e36a59c52e373d06b6c952e451b5489526bc1fcdda8ae4cee743fb6c5efb07b8a5cae0342150ab5832be233c9cb6635b9b8a949248ad7499dcebec4b761315d35f737be2d72aba3281)
(br 143
(pk 7 35 0x5651adcc66e2a2723d8760c25ae014ba08437182e909619f2391a9bad95e553b7d4ee4cc26ae4113026ed27ba48f1fc366f4bf9bd5a40d9b91e1299826020e1729804547f07cb447baec8b584def7c10e8df333e4cb1b49cee564b3484d42651c826941e3ce7e5c8f749a9346ea5de4be2c7694a9fdcf32f)
(pk 9 34 0x3b81c96d3a980e9ef51dc9db707fc1e41977d74a66578518252d5744cae2ad2572a7f849b0738666435091e0f749bcc3709f666ad1d1498f5c364f0982c757b6abba26f0bc116c5294671d3dcdb07078a789afaa390cb832efb36daa97ff728ffab948b2651d06d5735fb56ce1fb01fa41e1d979f219040e09b5e088e345133996cd5eaec8f7132a9354166d85cda2e382f512b6d4b8994d2e54cdd11eeb61b2c342e90bb136906c0ffe21eb8845b296b93c36db2ae913d5c7f996369aa0e69ab9c83c5299816dd2d163e4f6a92a87e95e4fb4b959adb717686e5cae7f90455d2a557f7f98dbf363ed532c670d2f72bc5274cbfaad3cc6c1f7121a5c049200e0327a5c72f556057bc8659b55d2526e10c7fa92537807e62b04a23856e661b07be8a65c4167bfcdc8f3fca53e391301fa409c16924a588639423ff1bad83ebb23cde497497bbc7d4f924e9097d8b2d5728febb1ca7d58a9dc8f6bbbc4e816a0d4dc42db4d8460f92cb36b9ddc4af011fdb243155086aae7ca576f33e8aed2ab9570aeaf3e71508fe7403fe25eabbcaf4962c372f465f74d)))))))))
(br 143
(br 155
(br 121
(br 159
(pk 8 19 0x388d5879c96865307c276ebda6f5348afd52d12caf1a7f354a6551def50183882d84231d2b3b83ed36bf3f082587719b7c7154f99202ed8feaf278b5c76b8a874341e13071f101b8e4b63eb09df54e2b442fe49583716a1fa31f081e029d64b942771805631564cf9616486fa23372561278a8b5bcec164b0d07d86d3218ab249eb734bcc5a04c54d5afdb6da368eca2a10d0ea1a758bfa6dab01a0b2e3ac979958b7841c61a05af5c721b24bc3b776b)
(pk 9 32 0xdb649d8dc5f4981cdb1b02609f397b56a5cc6937091f9a51153bc6f2d325c35e2ee9c3bf39de2f55da77091e5d3f8245a0e0efefbc650fe362fa4ef412af8bec9058d6138be21926e35f4ab97aaa1b9dee7152385e650d8dcc9318beaef7ab4aa88e36b1faa518ed27c71f7891e779745d0709152b4b8bd2c5a45134992df4592eb9c9a124f6e9ce7f0d8dd7ac910cef63c6d0efe7971bb74e76e8dbeb7c64507d7a2b5e11f9a63b4e1ba5d4c136e178a90c6e69a33b85ac63bd467763c6d9af8e9ca64b648395f3e0696a7df1a6daeaf07c249a2ae73b98ce271771df148a05e68c77a1b92e2e4bfd2eb24772f5312e0a71631bbe8ef8f2e86f92367613788a6354657c99dda7f79d1c4ec347f3c92ce3c709b4c554991fea2bc27aa6d9dbcc1a74aa82351334efb080ac9c583416649378e4da58da3b8edea130ef267c169d9fc3b1699ef7bd4aa84ab01ca6932b3b84deaf7a3c770e8dba379abdb6adc8bc72bf34ad3e24cf3bc3b2f8aa4784d27f44d0029a779d324c93a4355c41816bd2bcbe563692f9ce12c235c76dcba5))
(br 112
(pk 8 26 0xe94b87f6a8d17bea7c2e2aa5d3a6e01adc6d32b5472764291ce3ea499124c9c429d1187b8519de2769f4bbd5bce7af0273a02541c854048611b55d1e92cdbdc443ac51fd3e224e1702b64deee151d1cac3421f5dcaa506e06cb935ea776f70bac22d5ba8cedb2baaf3a52e223f92d3e779aa38dead393c37af0df7b95fb22a85c3e5780db67e12894372e239de376af3ac26a9f86e0305dbd42277ab3c0f389c4bd8327c9fb1e511c95a5c68bc024a171b41d9fcf9d3b67493a8c27779beae0b4a99ec18061181daa771fc12f49eaf1dfe85d884ccb808889dea7783c5a23a7daa8f)
(pk 8 29 0x4a3686c24aaf592d917424cac4cf2188e3757f12790c63624bd7c95c2009b87f566d90da71306c8e57954017710d1e072bc48d6e72a7464878e52e3a96312b4bbe8a8dccf6be18970a82e2a03ce2393c0e60c4d7846c98260d2e623711c6bd73bf1c0e9b85d5ad9093bbe94542db6ba092f109ea8af2b3e01fb617af3f1c4a6745496d3856093d7a71af7d64974ee5633cfdc29f1bb480b8486d5f6a8b0e6f10f03c19713f3efb283593f133cd2d91b45fc2d71b87f3e6392431503d5cfa36cff54ab9bc7500f136e5ccf218a92c6d1dc9b97584470910bcc9ed91f90e0855298fa9c437713b31259c43c3bdb18caa9300928d)))
(br 165
(br 103
(br 105
(pk 8 24 0xd7a60d560f9285d864f0565880e7b9a60fd842318a0996313dd6e5d134841710e74e41842e294e893cbae14dbd43e1ad2cb8be47ce21c662708bea8746c294173dd41813dac65ad84c67b098dea5d176c8f7739675d97b749786f7b0bd536fa59d6ebb1fd7be4a97744bb560be9e3fbef9675da833b0f739c0e5d1ee426e2b59c21d4660216dee1a174f5befae80e58574b32ce76506778bdeac1834fe05f55b2778fe2f15928cc21cac2b2c18fe38c9f620fe21c49b597f483fb5cb983749cfc24b31faaed3567c0efaf3370f0842c5ef9d81e7fc198cd2b09964a01fa78370ace977985dbdcc1b855807e9846b7e77d79ac3d24f28339da62456130703ba64b3e41e17c184b7b93c5f4fbeb109f268574b06339887f799baeb5)
(br 100
(pk 8 23 0x15a476b0db0ce24f09c1af319af635895dadf7b2b2bf5536d94db5eb0ceeb72e916e92595483718db35a7ba5a46d9fdac92c28af82693a2afb6b9c750649625b58465b11ca4ca3f8ea695e636baecee1374cf87f2eba43c5d8a79daf2c736f0609b5dfc961171fc8fe370f3baae5d74838d7da35c5e19e0bcc33ab1d5b5e73cb826442f3675c344c30f365ae4f56b30839dcaa959614a359ee33eae28313ec25ed5e4b1ee4df383e0f13f65ae5dd5026739febcdc6bffc85642f58be6788444c67f953c201d3c1b55ca4529ab7312097c979c8b4f9ce5569ddbef)
(br 95
(pk 8 26 0x1aabc4bc38661de5f597452c92250655d3c63d708de83e3c8f229afe71e529f7d575c60fb853d34d5445041eee5638765e41f6f7047aab5963da749befb1f095dccf458f244779b315208fbbb58a7eb14b518c45aca831e75c6b7a7085c4b2b0e30bbcc84c4d49e29d9c53ae4a1d33823a64a3553b66a8793f570ee95576b20fb5fb537ee2835e9a83ed927b9edc039656e1179130ddc3af4229a339c517aa4f1e614d5068cd7f5)
(br 90
(br 178
(pk 8 23 0x94b6976e99eb7709b20f92fdc5bbda16b718ef3359e7aa2e6c8ac96f4657f2239a675798fe0fbbe2555da8afe1c1f338b6dd257d2b350195e44ab82355fee0f88e3dcd634d94d7ade49475197750a23abc1b5bd54b908d54d63ef79f468066b11d88d32110a3ab545f752e7fcc87312f9c264b58bde665a5cadef820eb5719c5e9730c67af0f0b3af1945f678883d4905ca3a8e92a8cef8efb2f1)
(br 159
(pk 6 14 0x8b0ebd0ce6e71119adabba5ee584ee47088b92f7a342b3add19dc58f887673966c4b374690aee5633811f38c7633b8949d07b9d6b1ae5c6c6b2979)
(br 146
(pk 7 23 0x9a75badb5bd65b0bb0e0ffdd92a326f7b0ee75bdb6d715d8eddf1342fc207de8966abb07d7a45862cf5e12e186d308ee471f7d32931251db95e46e9aa58474c2e17dcbe71317ee3a934b6c3196bcf38b)
(pk 9 24 0x3898b0cf92e56c94a6b850a56729c5943c4d6279078c2ee2c901b170e3db534186564c933eaa5d2cff92f5956c1b3c913e83b03d4a58f76bab47f60c6d574b8eb2aa11fdcf786c96c54876ce22fb9f2e57fcee81c7f70f7291b108c4ad3c4d1d4446e52b64a32c4dfbb749e259b930929584cec49ece0d13be339f2224a5b51f2a5ce9ba4b0eee30dcf799e33f542e622296c5a6aae470edef4296108db23394b67fb9e557046258ce3dc38d34acca08c671718c38d7b12c6163e366996c881335114b09a174b57d2b2ee652daf4aab75576cea8cb86190fe52c7daa96c4b1595690a6a6338b1328890b86794d1a8bb164a0bfb69c46cce25995c65645b9709d783bf75c62d85fe27f3ee761bb5365c5df0af16a4e2231cb670b8eae5fb90bff20f5e33eeca62fe8ee1948711d7b81e184cac417dbde2c1e6511d6ec33177a672f4c7d2b23acac75c58f186131716e8d8308ce2f5696c26708d8470f06c3262ddab95730f16af9b3f718b3fb674877dcc4191843a94fa3bba9a328ddc49a339baf9250ac89a2e960b8191d5b2ab2e25ebc75c2fb9c4940eb6d31dd2c88d))))
(pk 8 28 0x16db64b79959494198b0ce37ae1d55b98d71bb4c9038b80e42648d9c25efde3a6a51b4bd44b13eab8395859dbd54b9896cd3fbdea0ebb603f14b9892c7774c91da949821db3c80c523b2a80e527c8e8dc78c9ad5da3f80ef7f0c281b6deaba4ad5f5c6211d05cbd9d9a99cfbee93a5a48f80723b6d09ebd0d11e35bbd5aea309946766da6ba0cafeaf58330a1b948ea1b7c89ee96b88f9ab286a83c288f8bdf7d43aae976b9962e37509ece0bb5cf7c29d0a3e0ee9338d3c224c4cc963064c5f50be676b89fc21bfbf591a1a80fefe92b1645f00c9846735b0dc200e6f46db17daac362d3ef79aadcbb1b7a9dc5c636f242846f91667f3efb2c1bdee07d8bd27662ace518ec8b16d5a26410baf80e21d2160d8bd26633562d5a10ec5cc26a8b996f31fc1301c278737c90f)))))
(br 112
(br 111
(pk 8 23 0x185abdf1b6f4e42cc9acb3c78c62e65f74f8aba0c53761bdb932944d4b88acf71dee71a30360db3c68a3bdd2e0bee92e9627edaafce317f77d252ea7ca6bb776a071140f356147f71d3be9f5dd462281ca27496354d1379dcadb1f2fac58eedd2b7693ce92eddad7155cadc7cad4d05f971843b46342b1757b1a1e34506a79346f71f48176a775b81d773657a5c95aad0656d96281d6ec1827e14974ee2e70376e11e2c96a36a9741629baecb45d3bba5571768df1bfc807df28ae70392d320da78e7973f9e54674fd176ed7a175ba6c5ab327c53764f6d9e57a82a3f5)
(pk 9 25 0xfb1981d8b52dee2e9ddf5846c53712e6463d77545d4f174c5f3d5cabbfc92e077786e0faafbdb4e2db55b6bb155ab8e30365d589576d9f939f758cd325503e5afbd2f50f7c9e038c5c42edbd55de98fe4a141f1ab9c49af37d1ee4a3fab4aaa88adc4be168a301cdd747be9e269a7374513c99d35bb0b50622fd2aed327dd88c134f728c774d6e5a5308756aae473a4a61ba29e30dc5a34cdfa43e1d0ffc4748d9b8ad4f4b13f6c37c2d906678352837570145d6e0d9d26e3c6554942307f4caf9c3df1fc1c63f838b40ab77793f2e2289a26c994cac94440f9fc450751f481f2c9cf2e3177a6df752d434eae071d14f313ecc82333733c21c7f1ee4a1dec5584f5dc2c1a984ab8780e5afbb56c8dee6eab83e5d3bf9ca4b30195a3f8bdf7c9504ac232d9663ddb2c2d2e522e9309665eda7317cec51fc5dbb51aae3dd057ad94be9f08e15325dde936d9e532e925f9c5a62f501d3f88d15aa10ec83115283f88c9e4bce0439fc8e1bcb932e7523f90739dde108f7294f85dc2d3e0c33d140aa6f56a0a438cc79d36c8350b54ef149ef94c9e03816b494985add8c7d2fce14da8dc5f63e8a8255af))
(br 106
(pk 8 24 0x3593258b4455d9e4ee5d2545d9c7db6d6d3184cee184f3ab3e392b15a90a2d4ecbb30ceebb4d9768b3edb1ae8a7f2b25beb671ab0bc46c9b51914ce69d5ee9099713c36564f93c6751a28b68b620ca4dc13d770c4f4536e8cee2af87764fa90784dd2ef0eebb3b099de9351abf1445076ba279baa29585c78dae097915fc7d45b38d8ef22fd36de26a99d337a1de45a6cdd4eee9dd499d2a4c33b728dd0f456332146a64ef9544582389682145ded3257c3d8adb19cc322ffc9c7ea2166ea6cbc9744741292591)
(br 97
(br 114
(pk 8 23 0x6f73840a287514fbd3197ac4173c62987c07c1bbd4d74592d53b52895a63b69dae0306eae26bccc95bdb03f8b2981daf8b42a4d32629b69c4dbd108c52d48c58b562450627e495d18a4778613cd62355c9add312b6d97c0ed34e99536c5af4d3e13cd5871a8c2317d9262c3372bc76561ab68ba69589084dc61f384659daa56db0f17c11e2c4ad62892f6fd0497b349c35e4b61a6ddaf8cd60f8bf2e519862ce5f3f806e8adc2fadf16072ac8ed3c0f892d0a50a27dd6d73593b6aa22e133c57a63f23ddc2d3aec0ae881d8c49ba8a76cd644d23e52d3cd83dd26257a1f1b8470c225f9f)
(br 111
(pk 9 26 0x1dc0567ba42f86c0d89a5f856376994ea6c2ed557b95b699c63d55d218cbe2670eb93dbd86ecfc286c27a71f19ee0ca6d4cd3995db468a13516dc33f84e117db158dd52b549eaf0d8a30ca5cc6524f19c36e33d60dd5c45b76da610dcad2e0f8dd468ce538cc3ba2b16c329b5931a1536aba5ca41f25b8af6642928c2aed7a28f856736d3ca3ab8cf51a61708596111a228d10f18b1c67cc8fbb75e25ec20b1eae533d62455cad142c77106efa659f91755850a970cb3094aae22cd85dc4f99eb0904ed8783dc71fba7a30984826125dc58977d6c612c300dc67c1f13f6cb4db2610363615361730db75e2f93cd6d4a16f6c37aa0de334c9a0c373fb741bc590b574d8cfc33286e745117374f1835294f10be5c77a4c86abf86d7633519af5a7151fd069d36d9b0bb6cce0dfeb165a0ee3659d34bdb6c1b6b5d84d2c3a1a0f35b957612cdd7761250bb6d58343acd61b7add16a6c5f97e7)
(br 107
(pk 8 23 0xa41e6517d7a8a5b7114c2ba406c2de8a25f0bb779d3617d0a9e717d038e969ba96ed0be39c6dbad5b43df0c99469fe4c65e8ce47769ce232f74e6e42888a4bd3bce99093e33dc251a1bfa19fa2211487a6c691739d2da7137b576a66b876e318d4b546e2d27aedde11f6aaec3a34a451631ef83ce72d0fe476c3a1fd5a36d73bd476d994ff20db1bb43a346b179734e079fce7bd5692a6cef3eed9da1bd70dccf4f14868b5367f956b741e26fd57db688edb3bcce6ddd88b2e17a559fbb693c979c4f2d25c419bded836ef57dda1bb2f1c3264c6bd0785ca61d931df5a1ee44ad6ba87be0c241feed4b6c95888a1b33c076356994076ea23aec25ae972905f854999e2a96c7b89e254c53db5e85105654eb9343086d8593d8d1641806622d1b83dde3bdae85e99f)
(pk 8 29 0x15c2377d5bb6c47e8d3d69307ce945264c1a291f2be9e7d8508ba6c63757798bb725d5658669db05f22260e30b1c4396847eb4a6776baae1bb3cd38374a5a0e0718398ba52e67b5d571ba7ad74014fea1ccabac0ed322f49581fc59de17046c436c312cf8765cc6133dce1523beed7a6b8e95baa2176d5aef1b8f74f587f0f31999c4f1b4ce483dd4605229296b4d36776bb0ccf167135ea5ca42e63e70b4943571b84670b53d2e163b5d320f039589))))
(pk 7 24 0x3de5dac2e829f4d806e11ef9a586ad256a81dae679487f2d87f19fd2c5769965c1e03e5c3dfe117ab50a3fbe98c9e070f8c38527b11361fd50dcb42f99faf5e07a6cd37620cb893baae189a76c6da39ded5f5591d50a656836b20d83c0ffbe1717ed81e4d339984aa2d95b5f9f76d5cee07c0a773f8cfaf41c9)))))
(br 105
(br 180
(br 102
(pk 8 22 0x1f49fb48f5b9a65b24fb6fdb3b7b20d19a7fac939f215743bf8c8a429bda8c5738e57eef97e6381dde2dbea69364dc580fc12266b10b694d3d7beb2be5cbf22669d8e799b786b59d7411b113f7e34bc70addcf2e4d20edb1e626f2e88e014f81c766a5485385364781497778acb380677aee9c862cfce2b222cec497c593393011acfdad454822a0fba4d876071a647c0ad42f9eb0ece46bf18a3bfc39a7c5ee8778ae715111abbc7e4d5df37)
(br 94
(pk 6 23 0xd79dce56c18e5c25d519ba0b553befaca39b25f94e72f5d856fd8a51b5c98d67c2405c1f936ab91535a28d6ef)
(br 166
(pk 5 15 0x12761499b84bee05154dafd8ae2820bbbc8f178c7)
(br 46
(pk 7 29 0xe751b6c0f713bc6d7d2598a5c2f0acd0bb36d603892517fc47f35be369d8a56f793c67518d7f5770433bde35bbc8f34f3321be37097825145fc2a8cef19dda432eb18372eab69c6707db390c941a4de2c79ad8b8b04fdce91668c6e5b6cabe56821b2792f75df94424a3998f7c8a7bf8445c5be328fb5f5b1e4362bee0181e4c41935195)
(br 58
(pk 5 16 0x999a9a73707c8af792b6c869785178ce17a5def3560c6e43411df1151164df7)
(br 95
(pk 5 14 0x4f039bc99c12598a5cfb97f04a92806430179d7673e2c4563)
(br 152
(pk 5 17 0x9b7e6b7d61b9da51374d9357dc41ec7b954733469dbba719725317eed3fbc4563)
(pk 9 30 0x726efbf262f0dcd57886e361a958c46d042edb859b03e499ba8883efbb26c6f47ce24e6fb44cc6c8f2eae5b65197bb5c243c526cd43b17f683b9b11daa3f9b96c6d0bdaf4e357099c824dd19a952086cc54d8021b353ce6e15b635a38b2a3073366739f5928d162a57b58367397a08acb8db21cdf6f139c8e08f4e4d8bd044d6f7df5191617a186fa0c3751729ace1db1b754d3adbbcdd7bc7605df789bc0a0fa665135c1311de670ef5d2189c0ed9da8ad7c1b79c7607152eb26e695a5c36c7b6c6eed351a07b8da6fce6fceac1f23cba4324cda2a39f8a69efd9ce7971b0f710ea389b93a363dcadb252c2371a1364d365b2f02ad4ef1dd18bd75806c50ded0eced356acd96dbdae4efd383ad1a919b7ac6392b4e5122d8f6ce016dabe1a82d62e99e871467d2a9b1c81f2f068befdaa47b140e6b9322fee0d7de0700b9c9e7d822f93452fc1e31fd46e970b5542b14543757ce6a7bfb4516b93229ded3b6c67b709d7e4f03b1835459303b892662e12e9c255aac7a5c964adec02374bafad48b1c8edf7629bb957229198f728b15efdd6f5ae463b676f7a71741db74638a5daac50081db64b46d67dda7633ee26b59787b99feb))))))))
(br 175
(pk 7 26 0xf3ee9b0d664cf5af9de7ddd23b504626d58adb32bde36befaa926367dd91745d2ad90dbee0319c2eb0e4da6af319de45cd05df4670dbef873c83de8ef7ac26b08a7f23e3ddb659c87564de0feacdaaf6a350184c9617b4ed11c676d92cca4a6be397f2e0bbe97848e428d84714a2e395c65636beea85e4a975b037f1358da4a1e176ddf8a92d5f28849586df52e39e7)
(br 190
(pk 9 26 0xd44aed7e24d584805f7259f032ba5f99c6f2b73975f5ef656c8bd72498d3bc720a30d0f3185c76af0290c3b21ddbeb7a7cbcd467152b090d94788ba1796c233af16afd3c9f20586c1911c676dae38da5162c6e9bb26e2fb8abde1e7399c45aa34934c24f08832f7b164f2290c540e5b9f37316bb178e6846b1f7ded56e630ef31ab35b6c8e211ca846a1e5d8380f630d994f2c3b65837bd36e3cf8da288ce94990ba451d69f35b58571038e4a2d924cdc94671a127d3b0d64c1ea11b86929e4b6c31265bfa90e4a2dac3e210a7f7169a85a928c24ddd81c7609338278e2d9b68c6b2fc499eec83578438aa849411b7b8ff4436b6a9f1dfdc379dba48623926fbb597f684dfd03b2ffdbf28814999bca2db3f24303ae35ecc5aef69f5df174e402d50edda9f08a5548f5642b7832076ab6da876541840494bf5b2fddf0f3174225f397eef1362ce765b2cc2ed92d11ee659285f37139372643bf57a84bc27cbe4f9bdd74c71390c0e4dc9dfa84a376129b9113)
(pk 9 34 0x8538ae86e652641b56db6ebef0afacd11716e3ad8e30b2e714ccca4b8725c62d7697886df4b0f1c0442bbcbc1bf692d5f23807a67c71967df46edb0d2be3aa2e4c1a662f37ae4df8b6f9c567d976b06b8571d9a65318ba2311e223805761ae1716e712f0a35cad5510052e5627f8ccdce36aec5f4270c1152652eb08438da4a177d23fb401e19158715f570b7b3d66df70546d2b2ef6afdc29b16d02d8a7addd1b944a02b708e4423abeed1c89b22391d52beeb700e2c4a96003c528b7dab71daa3ea289ee368e78e386fcbce394496390db65ca3686958bd43aa4cc4e6f4d90cc3bf7ac1195c5d23921a155f22adc9641e3b16fbb5817f78e4bac323c1c252f01a7fe22da9595840e434b9b8371a97825137f3c99f4fac5bb52e27b5b0e071a80d2b9cacc58791e397df6ca089ee3a09ac55cec5ccd767081c1ec19bcc5a3d3e856a9ab9cfb06fc49b61659add1122b956dd102d8f0177266abc05c4de716c83974bf6ad51acbc5f20b6d7607712e9a8af39da2396c1e6e35e2c37417d0290d7635f69144443c585d7090e66250587bfc5b6c83038ab51a01c0b0a453c9ba11f4f336280e6a0500bbc54467c45f513))))
(br 200
(br 190
(pk 6 21 0x1e31e38d7efa62323c2ec477878efab8c6fdd2563925ed2fc99bbdaced070c7da1329064726b69026ef5d739dbef008ed8b)
(br 85
(pk 5 18 0x748f5625b3198b25df571ca5cd3da3bf5463c72ae0e0104daca33b2973b164b)
(br 80
(pk 7 22 0x97e1e14b9ad864f0380e87045b7733c27e6705a4d71fdf4a8a55bbd8b3ea5d3e6a763bd8904760fb55bae9098be53e707548ce3a86cd6479a455d21a4412f3f57bced748e4d6010d028ce99bd4a58b1dd5c7989411dfdbc7)
(br 75
(pk 7 27 0xf5214c6e33b99e0f90c557e4a0cbeff682754f327008e1af5f9d3deaf82032d54a0e2fda5adde1a57f39da723b7e92fdc7a96fb6ae1de5bed1135ae300813c77098f5419138c4ea6435f703e4904ec838b)
(br 70
(pk 8 33 0xe705751d6386e7fcd475237ed8149f1d09da405866bf1cf3127380429a9f30907f25df05da3b55eef6a00847ef20fdc13a9f555c3b44b9c95abef89c1ec44a7699e170acb14aab6c95c4ed10b6dc6bcd5ce3963ce8a9589496db00b64721b19dc5a532bd3b9dbf7312fd5e397df8eabb58d4ec6b29c58a604dadc5f5daef4c921d05a7fb95f861d76cf95fc714fa9dac5577bc772e5ff99d52175ea8c44bd93e084aea74baba21d65942e4c65b3c0afa77266d2e23b7ddeb0477d0bde3bd583e6a626555c8f07933c58ef39d5)
(br 65
(pk 8 27 0x76d7c1071b540f7e6595f6120f1cee03b4a847bba4cae27381c2153e629fa6500ae5ce4b3ef132cfb42ef12dac6d3a393b588ed7d0d25a7daa930acd787992823cca60ba48f1ca23331bf16c26d26a8ac9e7d12bca8c7b4133338b9d5efa0ca6455261a693fa5026d723c191c9941eed7780434c51c2a5ae1262ef1c91e74bfe9053af73bbdc76191e992091749e546775b9763cbfab8c34177fa8d61ded17d8ac371fee2be5d92faed6f6e90988e2c6abbfde3b)
(br 60
(pk 8 30 0xaf25c16db8846fbe0f1d749bc72a119e4aafed0fec425f9f395bbc34b8e6256ef047da1a932a882eff515e4fa93c8e4ee6902a4dc7f30dc303b04adde4a937a808d734848e5c7778382c857ed9d531cbbc3430b8b8e933173ad89f521b00a64190d078ed5b00a4cecb81b377b5debd04cbba5c7353bb597f8b1da82e389fb8d66a761daadd262ef3571fde291053327ebfcc3371f82a5de3bd58ef621a37e2c77fbc779c9c76a0fd50d67c95cef550bee1a0135b542472971d94b1757)
(pk 9 31 0x70beec79556f613578889eb156ab6c56bd483e3cebe667d693e4536126624db679613f84eef04723cf6c969f2d1749dca2d50f15e0e1314a591e397d0eb5b9dc5bdde3b9d907d483ef324fa75ef7aa6586935fb53cc077ddef823b73ab36d7680496e97bcca3971e385430daf6ac2faa132425aa4ebd1cbbcb652e7623b6bcaf6277739f7c585dee3875acf207bf28e4b1e30ddfea18bbc77eab517ac7ee3b1c716fb5dee71dccc77fbd286db0475daf79f241011a505adceef0d4c9dac463f71dcb84e02fbd32016a84e25eafb86a84779ca5c7653573ee76b892b9434d6d3ccc45ce6ae957b7b09e2c01305f5fcc5ca5654e0cde6b14c3f5e0515fb6b0849ae662ce12f9a92d83e61b5b8e48fe4aff3973067f8264875afb4ace7f79ef0491679afeaef0b6fbc76231ab8ec31d789dc75186a4c45ea3bc4df71dbdebf6ac5eb2768bf822ce4b929714fd1dd9e41009677d0e894bada85c77a9a9ea99879eaac799afb6bced6223c1dde29e720b9fee3b3b507de293b58d5c6a7725eff1603))))))))
(br 175
(pk 9 38 0x28cbdf42907df703cdefdf4c6296a08d290ce8e42fe88349594670dd2c1dcbcebde90607b245b4aa8ab94d6ad0d92a565e6e8b1f7dcc29b1921fb6319dfbeadc5f07df731b7f385c13c46b085d5e0f9d67bd746e26dc8eec6650eaf65ef31c96cd49633423c9354a1d2a13ce6a83c6ca4d669e21fc975a8fec9510ecb80e97b4d8a792988e4f3b6cee2715359448a694b899ef567bdb622130b98c38cdefbd5d422dcf80f5264f1e388f4b89c37d46b6daae4361d2165d7a8e4119ee47f680bce84d37249669154d42e737252b6cb9510d9c67ce7395090a6a2bc71afaa5c24277107f6851c90f7f9ddcbb0db8e9f1ca845495dbef0cb3e3aa4ed0aa5dabf4720f256b0a217c97aac2bf1796daaf794b9d2e4a39ab8f7c28e5ca6561a5c8f2d94b54bb7a8dd7a9b23d8ae51c84b0ca5aabf2756ef)
(br 180
(br 100
(br 117
(pk 8 24 0x7c69be39add748045d4370842e20009382bbf39146d45e65d17ae48a59d85abd7e1e6e2e9a99efa3711fb46328a98e12f2210ddf11266a6260999e4b08a366efa6ab67d73d085e179092ca635f16dad919ca26a1b52292befd33289aeb85e130f71bf09ad61289483294af046bc4d859166307c8abd298a33afd700cb0938057dfe17684ddc10f0b4983bb8203fb5f5aa3974929493c4fe112291dc245ddb355300cf9da3bb51788435539f5f8ce55)
(pk 8 26 0xa6264f37518ed38ce220c89c369f6e899e3379f0949fc844fe2799cbda72ed4c3612b5b9c4e0c86f6d25f74436f75b088fe050644e016cb55bb3e3595af072d6a25f89038a445a75f814bf070aa88c74b93c2a0b9b7e6266797eb3307c499828b36b8a78cb8f30535b79b60173b1983e3386ca627641d84e2fe49e38f3eaa4b9bc9e4515219acf9b7b89af0440f5e9b04f9cde13ba279fe0825aee1715090c4ed4ba5fbeab0b7c257a94b8fe09b514f9c13ed04e6601164670d83380ad6bdba0718ed38884657b9d4697153509888ce4f60d33e1e2392e9b8638dce2172aab96d93cb66f33efc94448f4f94dd229b516ed74e41970ba4e70c291ec1afdc4751cf684ea4e92ff7841e1bf2e8b65e377489cdd53e53293577))
(pk 8 27 0x578bffb9962fc172ee3da0721b5405f16a1970992dc40efbe54e703ec8769e02de97e5150846d99f3792836a470f39bd3eb927af5f715039acae08e439479da1df9ca609157a3bc90afb574a38ec4af328b1add8b0d2909b6fe98321316134d8a9dcfe56f2e7de228ab823167625d8ef486bb0183b3592bf7b476e2c9e2e09ff7b4e43b7689d764f256a76ae91e417992816932e8dea6bd6418d78b63c9a6a4f31e480f15c13b9f1defced079983b40f33fd649dafcb7330397fce41432f64dc2fb8faa0da8d3ccd8323e5cba0fd197e82af5e83ee27dfa34f8e4ba2a4522e9))
(pk 9 25 0xcd5c96c6ac9e7e21e60c8e6a993c7db46683cbc842f269c89bca1dd2b5961f786c7bc3d933e709aa7cd65b7293572e77bd48e24a6ff41beaa8870a17541e9454722423ab6b86b3ed903c5c1b3917b0cd64d29668cf570ea0f51dca130086dae271cae7d44fd5ce3a5a11d39209d784beb576cfa61ccb3ba85d243c936dd2dee27156a4a085aefc578afd25f5389b825870f1ad58a38a3513816ae3599bf53e4a0f5f89ce955c6fba56f557898366b390155e5d23c1e0e2b22b156e35a356a6d7fefed0726bed041cfcb82b5e1c20e99b26bc9f6da9132fd33156b27d7207c50d24ad72164f1aca45b5f81c9e970921f0bb9b6533250f0cbb355afe71fc2aac53ef172dbaf19dda4b7d16e5c2a426b00c7f27c447f4bdf81c9e772bd71594fac1)))))))
(br 121
(br 155
(br 102
(pk 8 22 0x1f03fb26db6487059a259514ffcac838a2d228bc3bed85324957447e561c62f03fa79b61ce9b26d07593638c2fb23b36fffe80f8abea09dcebccac1eff17cfabdcca2fc580cb17876eece375a45f36ebc241d3e6bc2e5d228bef37faae2ab7349454dde325f5066db3b35b7020e9df2e2f9dc6b14242e3a31cfcba23f27562c3c5b5b6fad39e66485db6b73bb161e56517d06e3daa7e7743bb392e597312cef1fa5efe3150a0fe69ce5f21beb4984b4e64ae85fc585f73bbf1)
(br 100
(pk 8 29 0x3b2ebf89f041e2c8062fa7acefff9f22a8bc2e3fb0b2dda5429b12f7ae8bbe0aa64c2ad2f6a10b9a76c23e554029e349fc0f4d25df524971f81c8a184692e0d7fed9795f509b410697e20fff77b81b410bedb37745f36cdb413f6b6935b68078e1fc5ee9e975e411a4fdc57f07ab45f03a871435953db09e25d3fef32685c92e25780cba47853821e071b40b2befea134b16c2711159a249217178361ad51fba22ab1f6eac2048a90ed8bc5f82bf8349a1e1d6dd680a9607c9e9b628a9748f51be414f59db36df22fd09b27fc9147127139ce94c035e5114da45f3252ce97c8251e5d3241e54c2c1dbc298903bb99212692b22d5c57cac7faf62adcba4783ceeabbfc242fa799a5a6973)
(pk 9 41 0x77dc259a65e69336f4e3f8161ae77c667b65c5429762b0c039d2a5a6f29b1669d4762f245f1a73aba51b4ef457575fc0d3f4c9157f40b89babb875b2053e571a656129b1656018be3fb5cdebd739f4ab859304562a0537beb240e9616a18389d94cfc6bcc77fa678a85ab321876ba1d51bfc817d22ae7621d1b8e5e07944e889bb682ad0d3f3eb78972e74505b7027d41278b32a74837f0141d4bc91fd42496ce6500c9a0b15b6cbc6f71ff0f88a1828660c9e3f9c2b32166c993f03816c32097d7fbdaf34ee9076ac48aa4573db97f0d691923a81af2e8b41f55cdb40b145a679349e54ee31d6e168969dcc145d11247c121e410b0503c1c07ab8a6558a7c9df03cbe11f5980585d061cc8f84ae8fe490bff9fee962c7f69cbd8140e7da3179bd7a5334b25428f)))
(br 151
(pk 8 30 0x56244f1f83efd0aad1781efcfff328ac259c5e120f1caf5047e77dde095303c1576768fd264369814b302c6d62c1ebf1307fabc5b98fcde2f0dae84f77b1e338bd026529a64bb366a0fc4cd4246581d58bb8a02c15faf4ecff209f95a04368a769fe127e3b9da4d33c41f97d081ebf209ff397f4609bf81e59c9e6f51ca2495c86d02ed0bf885ecb5fd055f06b8d6817241d975a592ff97)
(br 153
(pk 4 14 0x4c5e6f7d51a6d7192dc2d573bed5abcef)
(br 159
(br 160
(pk 8 24 0x5fdd6684259fd1d6d83cdd85af3ea783e25a5c1f612b27b0b5fb14b37dfd22c564e31ddef31e665becacb393c8a673c891ce5433892ce4f13bed7e31cb42716b487ddd6cedb1de73f09ffc31c25ff6e19d72936cecd9909ed2053fc4b9df6997702fd7aff9ce75631dfe3b89349db4e1589228ce520bff43e77314addee71593812ef07627e8fc1ee8b2c690919dce2702befb7976fbfe609c97f90df67d34b1656fadb69dc76ff7db4c5a3a93092a093bd4219c5f50b57e96d7231dda796d8350a52b93c9f96d8323a9614f39fbebaf13)
(pk 9 32 0x1d1138c594d8313798e7432d14c540bfb2b28d550b43ebf628fb36d9c5e0fa28242aaa939d0ae1be317c2b1796a784eafbd3eb28e6c1f219a6276e0b409959bcf9e75d84821c66bdf22b84db4faf3a2b7998ee397fba2f812d7acb39f91751092daafbc9154accf28cdf75e55dec3f3a85a8e7c8b2e88f724b1665b4c86a107a5c4fbd1df5a6f7982379d7c6fed39cbcc5dd8bf3a2fa3012efaf5629b7b095e79ab25c5a523f2961684ab0efd875144da4531551b6c2f973790d5ebf7c6bd3b0179d6a92c5aafbbcaf6c7505a12755ae8b1f62c1e563ac7557d32d569d85da452be5c76fac862bfe0ff534f3799e24b3825669b6291576a37d8bcef8be3fafd261304d6124bed8645278eda5ce79770242f7d79acc85ce515d8262b24a5db2cb7fb547185337b967ae429939d3d76ff18e29894987f292fd79ce0f84879870d9676f1bddbd2e758b33b0b3e74c93c925a1bc420fcd9325abd17dffa7024d2a7861d5b63dca22c95e366f2db571f15eaf96cd3b63b56bed76f307f1c07cef3aa364add7ac32cdfe3b73b74561e77452bc3acb50ab5e657025792db66f1a03eff6ce75bab72d825dd7f8b3f))
(pk 8 28 0x1a1f9d71d7203755ae658ab64ecb8dff6229da046fed314779f8368b0a79f136c9dc2992852ce92d2e8d39f9dedee1dc4f77b5cea48a7dafb61af40929e9b7740b4b89e426d316af52efb6bdf85ff41a1e2cee90b74e8c7718e9369d320f71519a94c8f073b4764e26d2e937135728e476a122b4951257a168bf38d53f15768164f748a91542bb6f761bbc0b0da5c3532d5691b58b5f89df6fa0f0bcb6bc2f01efffc09ddb0c4ed932cde3f93dbdc932d5ebccb391eff7daeab09)))))
(br 109
(br 155
(br 114
(pk 8 31 0x31610c3a9e62bf91f10a7369e2c860ae89163e33a4e1cd5a5ce9663aa4c51e38b317042c1ae37f25a1c62ce6c382e34442e2c3c9322d6e0eee0a3e75c7c5a98a3cbaf651c77c5f7503f4f3a67b8e7302d0239c12f65907ace69722245f12b8d5c5983c4e8f0ec533c62a95a04cf1385c0ebf90c5e7c92cc40b17cc5a3c5574253a8125b8934f90b8bdae7323da62a2717f25a712aae7f0143a22f8d0251f57d3d62fa9a8769c7f0389dae2aa4c8faf10cef8a1571d02a1d0a972186ceeab91f8610edc73c32d)
(br 102
(pk 7 18 0x764988a44e98be9dc3b2f85f820065c2e491fbea0bbce92ea58ef63c9d570142faeabc77c43b82abb165d6c89c96344ac7ab2c24a77a5c02d55998be9b3847352675cc4517e043f8a76e823bc1cc55985c53af7d657e4b4eabb4c77b61134f6e932d0895)
(br 100
(pk 8 27 0xf7db7d4a39c188383971c242e62f7068f30c3c5557b12e7bb74e7922413b22ab147f025bdb0d8a2fb23337524b19e0d0c10ef90487be7f6c8149c4b3d61ee2e03a084d684fae0fe7b816432f6554e6b092443972ccc4bc3a3676d04e64eef82473221b56b5c7f0b89dc70697c928a2f55bb641c9748dee0f81fd223ed65c3b624bd87b939689b6c431bd74a18c5f5057f2f2f40e271f9fcc3eb95a7317b8824fc36bfb5f747d411f992032889cc47fdb0bfc61ef801e0f245ea1c82bd9d23d6c663fb5e5c7313cea2d7992171781e8b57)
(pk 9 25 0x3a40e740d927aa80ae95eb8e94dd6872981c5e8d97bdd4a3f1cc1ece775075bc298362c4e3ab75e8f58934180e25743a4eafe0f47be4e9c509cfe024c64d45d262c920f57d29bab41b1a2eea3f837750ac55e927045f71d143a82391fd8aafb6c34308249d4ba0abfaaa145716e6712e8fed755d2e3f2b6082f3ae669b3c4f7f25989e532ae95bd96682c32a2689fa4745e490d9955f716b29928f941a5c571495f5b7b09e08fcb4d6451f3a2bdb311b6a3f4735982e3b0e1d733551eb1ccc5e1c21db32ab4a6db47571f0c1ebe2246611a1b5c63a6f61fa986d04e7b60f5f105665df1a4cc3dd75e411f1bb9d0f5907596b9077b023e3924815a74c90a9fd613ebce6f36bacd75b1f02d2ee20f64857e9745a96083259b6279f929898b0f5302c27fa3ab8a64dd44fd544f156bba5834656e3d66bb997cd362dcc486cbd9258ac934e5c4bf57f02dd300cf97d253a7e0d34ce9894d5f0447989fcc3a09782d3a14ceb75058f6ea543aca11e741cd55ddae10928e62f0f03ac21d4d1f994eed7e918f3b5a2b5ae62970d8d03cfeaee3a291))))
(br 151
(pk 8 34 0x1f7098c78922ed3bcfcac05822a1da255ba4ba369955a37b2f7dc4f7e3e4fd883f5ffcd7e943f170275455d31905c079f94f98ab557f25668ce56db1b41fbbd9a27bf248161fc15ca041c4a458677dca526dec476ea8ecded0094387ab74889f75ec23a7216f572240b025ddae6589cb6b9112521df824c5f36bbbc3925585216496cb546d02ccb616bfd33b421f34f19641076b82824465f9de59888594a27fdc5c5613b63160e59cb3628beb8c1f6d9debf13055aae90f25428dad702d06320b81fe662fa49472119f879f6891f83c72171b5898b134670e34c8e4448adb5e9de1e4302cbc2fc973)
(br 159
(br 100
(pk 8 24 0x12c9c31ce625bdc5b0504bcc7b9255a1707179142aa1a79cd6ead154ef8b27c9581c1e1717a53cc0e0fb0b618af06599fc59814e6430383ec224849141e173f129cf244f13b0c3a7f02e749edebbd6f7158ebee0c532f89fc2117d90d0abf096b252bd73077847327c918e330e8894daf5b87e30bca612ad5e85c927f5e0904add3d923754529a2c5f9e69e3f83f832cccb56b1987415dd58a17229df17d6e2a8bddc22c483e453e9f7ce9163f8fd5a65bcd4c5ebf3bade5c4514ef587113badde67da2f5c2294ebc4ed721b19a148b629dde6b7315e60e262d)
(pk 9 31 0x24d78bdf0fc993ee615cd797eacc77b6689ccdd36aa249d017ccafc1a7aeb057ed26af959f259b244e3f79e2913eedc861f92ca58a2a0f5bbcc86458380413dfbb926495c8ce9eb21b6c475ebef1901df676e6531cc964de6ad7d8a8f707ccf6f6db7c69e1963b07dbda7a28765c535ec99435f8658aa2e48457729de83a106deb11c9c61eb442d919b85dc86bd267e3b716ec3a28bdf4f52330f5aeb3756f74c92c4e5468b6f4e13d85bb89c6399e4e36aa39c9add32afb4edefee13d9841a3b8b13c776cfafb43a863179e0cf8ced72a66aae61ebd647d6e62ddeb7b22a2c3ee0c9e5695913d5f612bfe6dee6d9f8023fc59f73a8bdf455e916a6a3e13c418ea8100bb58b0da4dca028ff7b31668449ca64590f0c4981e3991f6afdc73273efa0d721d1b08bd370915264f029524cacfddd8613ddc41b8ed39877c6bad8732bd6f743893e814a452f92cccb12f98da11271fc2e431d9b6fa540e2f2d0a64f159dd871dc0a3b9d4a071dd0c1f1e30eb3c67a2d2619e02432576ba20f03dbfdd8629de82b297b90b6c78e2571f6da7228916c295e57888eb98b55af308df8aa32fb13))
(pk 8 32 0x9ee6954397b4290a354ac7a654da764bb6bc45131c87e050f14d0dae47add193b83afbe31006746d22fb63342b85b69859afac191b5b6a652ea6317da643ebc2657e9d8ac91151e56e2dae17eddda74bb9783eddec961c7babc765b865aa4318645832ce45a4da6d521ba4eeb71dde9789319328efed56a7b5c277e36ebc756e2100d0a0f352991e4346476991de26ad07067924bc36bd74ab5d1defb6da64a6223b27128e486b757c464763dc723f9665e05113ac54295ff66a0f1cc1d2ead1394fee115892bee278fdaeef6a81c4e43bf97e54ad3b9f74a390387ead6ed55c816ed08e490c4377892c25bbbfccc51ac979f7734290d2975327d68a6a77814544ee9092d))))
(br 103
(br 151
(br 160
(pk 8 31 0x1b69646703d5e6a85aedec20db6db9df6a8bc191fa6a09290cc405b7b1a2b2521989bdbd99cdd7eec505d72075d8daf30d585420f3b8fdae52c517a3244cd07daf7a2e93ba44d02cc47b90cb3b6c7e824ac55daf4ed9203d49e669aecdeadd23f4d2dae4c5b67dc1e1f0ecbae122db6540f892eef40797e497a6d957992b1618505b683212a9151b578c69bcdb623a8b47740cece05b1e0cf8b1b5babb252ce9a36c5d9605f74fcd656e2aa4ceeded6c2260cbf72291f81fe6b96996fa4e96697c679c3f1e4ba65b6d522aa179959a453da17df5958ec0294620b14bb8984a279bd8a920bd8417d505c68ad7431d48a7a47e279bdd223b55b69113ddf00e26dd44b92d227508bc1eef)
(pk 8 27 0x7694bb469bc9e49065cbbd934edcd11ccd5d6b9e44efb8eccad51de1e14fdc4b25420bc3c13820cb34cae1648494b8edb16115d99477db849dd2e6ea45a325ef4a8c3bdbc4c122ed19de26123b55375c901f19851aee48487874b292c65766f3e48cd69c7ccdd27b84bc5f11f9c17dd2bd5d06dc79f16290cf32929bf9c38c8be2b7047da251062597134bff701b4dfbb74b6a307b2444260df38953c7579354bb6f06e2c03f39b6ecfc4173dd429725279d8d50e31eea10d5d83c696fdb465e6ad0bb6d827e0bcbb490bf395b592086e98178cacd425d26b85b6b349e24bcda463dac9038c44996e40aa49779ce7792981))
(br 159
(br 160
(pk 9 30 0x153675fec6d24b844e070aaf447daabb8176d8689c6d79d7df63f8c9f6bd3b3efe9275e0d2b1df8cb85836688bcd762bfb92f5e24c9b2457f40d2f82f7a7e0d05857f75c36643a872f8f1ae4cf60c23bba6c560316d0640b0ac177582f883d54fc8ea5f38936bb4cf20733f9d5e690f8d6d2ce355f0fde4ad484b6d9e486e11faecbef303adc1a78d36018ebae495e673e87c7422ee260268c9122cfe43afdc47c1e73bba90ff644fe10a9cf7b5e14913cf9c54237dda792116cd5b37af54700bb4ddb912f6d12eeb32c79f311c744a341673abc2bf7099f7fac7bebada61f17259b06e73b8058b79668eb19c37ec48cf2a21629a5835c84bcb19b4e4317532cb383e4f30c9cc50722cc30b9df5da32c52ce07e734e78c08edbc98e69e871a62487f59564ce0fc4d8a4f24ca8ce52e7b731673a90b8fc1fbac293f5b95805e61f8d768ce238efdcb4279767fce431522d8af35b87ed2112bc20cd2cf00bcc1c57b3f2456c1891381397cefd783d79a07095eb148b6da22b71bfcf5c17c0722d7af095c96ccd3a45adc5a258960e12fa17c90e975e2d339938a260393dc2eeef)
(br 165
(pk 8 18 0x435a5b293bf38419aa5a29566c8d06e9dc8fb3ce561062e0b55fd91b2477fcf38df9843672a9248194fdb18fed80fe656ad09290be3604e735b48de8c3e708fca771d63aece37e2c296da5e6cde0907c8b675d601bee259885db3966691d9964f61ddcdb11348c73bed3a4c9f7a56af3a2c2dd2b5ed1aeb619df6d0751208d7c8e0ca05b6f1c041ee8335f017dec8e491b2908ad8ea27b276d1a52e4da5c20ebc7b9d14968dd3122cb6b75db0c6de62f949fc0396b5db685f8e5795e520ec90f1a4d7c91a6837738ee50d8687f7382b3ae63b6deef)
(pk 9 24 0x4e4dac23386a8d8a01bcd6e267083e2c2816df9967178d2cf52e3976544a678afd2d0262eab777bea3216f9b4f65f6498aaed5e2aa48af3be755f5deb8b096ee8c9b0916275d8060b99cc2da45979b783bcb6c27dd56ce3dd7afac55b616a97d9bd583a0eee0b54b16792c3f76c847e5ccf37ae3348b792d71c392ef0b59270bb9e754bd7dcf2e7fb0eddb4c6faf618919ea33ba4d83409bbf4b0891dff607c7f6f175bbf9d3c271083cadda4f3785da612888beb727f38bc86a38b96c866f71c1e3388efadda1a3a27fbb17ec40a5fed26095260c9c76bce77dbbcfa09cfe3bd4b6c339d37bebaf79adc4c2b3bfd9f7023f9d8178ca8e56c1ac20bd79cff4a4fa33d03cff72041b3b1fd5e1ab9113a33ddefe42bde41f5bb6caf9df578d8f8ce2b3aed11c8cbbbee2119e9e92292486b4d2623af5f605fed3da4fa2ce5dab524f19654fb2c72edfcb4cbb490886b48a4496b1)))
(br 95
(pk 0 0 0x0)
(br 161
(br 119
(pk 7 17 0x7cba3536653755087715abc2e3ae67e4bf712e6b888f24b547b83e52e92eb899e5b9d2d05a6ffbf689fc2044fdc7728ceb9714d994753ef51ec364bcc5f1554221a78c1def497a7e5d0fedcb7ed0fd1623f84c66e12f46bbbbc5bbbcf20d2ce2fbb4de86af709ddd2d713)
(pk 9 25 0x693cfc771c72b6f3f0b9c71dfb924113bc46a9f8169717461578835cb128c9dc2c9033d19d2d0672b6c8b3e9f385d92e10afefaeabc5de92bd66c309dde930f3889f6d09f343f1bdcefa05ae4ac339d49b1291161b28c42610add8b175296b9fb6d668cf2d4b8c4e887d2c9a1159f72d57a5c743f2c85a67668f749ba7b5e63bce23fc969a4cf2b73ba323b10feebb409c519579872293d917cded536789f87502dcc1d3f2c8773a670ff6d7987e652dbcd72496d9dd59b72e3bbbc933148d1241ba4933f5b85f3b0c35b1a44d5369dd9e2ccdb5626adae5871d1de6dcd384357265717dc6d81e724c2cd0ebc193ca32775b8ede6622623cd560d3da6773c95a0526e909add197dd77f7c653bdb2e1165e6e38438673bf06816695811959039a339dfcee623cef130f3889e75467162735b9c3b200726ab2e29ae91269a3bf474b3d6eef08f10f8338f1c173eec9419f96a5))
(pk 9 26 0x843d42f96a8bb0c9a9dc20ced8b293e4fd595e2332c07b16f0b4c53c81ad7101f6d07eafb4edcd3b7e807bbb106463a85c251adcb41bd38e6596698bf749889d2e5b6338969a26820db6a05423cd7daa63ce63fb633b9bfe46dab2793734c56a87e56e6af519d39c3570b983c8f7fcab09adc74eebb5c9cec58a3b0183b9a2be719df58ae8ca32cb8e25e4dc503f738e3f225a3f23bfdc1f5a1d2bdb61311f5b85fbb62b9884ee12ebcee9ff528191df6d7d7fc807d57970820feec1b1640dd84f30d2a4c266ea0fd28ce5fe718f1af1348e09e698a39bb8ee7e3bdd9d03faf07b1a10b7b5aeb30fba8c266abef761593f73b880e5a1d2a1f87ab5d09fce1d64874ac7fc245993f7c57f4c4bd0f23c47d2b15462b2d5bb5ceeef04c1f2193447aecef35498cf62aeb35108da6584c883e1de950c67e1968431307cd52679e11e7ee03e2654e1bd0b44a7e9e508ef2d1f87f87c413ad094899efb9de3682638c86106b8c4756abccb155eb1378e177ae8c513811b6e6279bc87f71b54259929ba84cef7769)))))
(br 100
(br 117
(pk 9 33 0x77c55298be3392d7255c77688a170afd730d52a0aa2525b21b0659aedf6490692e0ecbab4734bd50be9210accfe46b86cbc8e082b04a2d9292cd76d500c3dc70bfda24a5086938310c55906244956d0baf125343ed610d5d6258ad7616177df00d0ac1894542f2e59b556a81e55016463fc1f320a465e1d156bbecb6bb79bb4862fe25080fc1972951aedf64afaf3179f89291dfc12ba1fb0b4f19e712a124e1503aa6db1b50b2f235cb8e15732794b8492bb7d89dda24f107575231f924bc49478557649715115f2e47b8e0c8222cb8906b7ba847e47a52477f05e3ac1ab4688fabe4d28848a8cf5d04d250da41f84e465686797916ad691fa865c4e1fef725c496650a921f48aaab585ae332c5529509152ee117884ad17138d559c4e02c8d611f83eaf8485d5a97252887848c3dcc9a11a2e527a8e65a5ca252ad0db894d765b2a34a48617d21e671aa176bab4fe0afe12ed27e27ed1a50c0fb9ab812bd66b5c024d19c36a3738d5c6271cd2475f6f37d07b5)
(br 107
(pk 9 24 0x297db10ff2e5eaf945832b3571c6abd3f1bcd4369e02cde2d0baed8659afe368bb2d03e2f0f13cbe1fea996bfb169710b98afe659455a6a1d3f1fe5590a0b5ea505a6918cb1eec77c4c5f18e9735deb0157a65959bd8642a9b5453add642f98a185a17cbab5413620f2f5a97aa635574292085c5723f977dafb16b160cbba118b785ad417d0618b54ddfca23b58afea4499713fd3b5f44b5c971f2210fe492b69093a0f03f5a5ed0efa2712588be7381ca6d51383e0d9f9bc0ad7090d4f10e84bdbfc8ce15d868be2d1391586e38494dae5460c7e21af7ce4507c016f70621c8c9854c3f1fcbe2921b10147f4380ae7219681f6928710cfe6f014fc3f9a5487f451175c4c624e0703e50e8624ac2126c0aa1c8607298985c057d61be322e1d56459eb84beca85407c4c1743627f22d6b8fc26ec5db3dce349fc53555b2a331a4a9890c19e6c228ae7428d39a56536b8b31ccbe544c695103e072d25c7eda3ed550beab42e73d0ec329b5d7a5d524258faefaed0feac95b64344666292da3e23e918684a7c1)
(pk 9 36 0xcf3a8221882c50761a5c134304edcee038d814cb490b58587c4324b787f1bcacd7532d2586dee8b14938af8404d24496285068da09163f3b9d154adc26f9194207c0b23e9189c25ee924348de6a6411f8de3f0d736ab88adbb05a5c9b6236996b8c621f48eae2ed240a2b22076f760c347e9ed2d701b1124c8cebb46799dc717ca6d7569bd575d320cbb1d1bfcc0a2712acd420f894741f13bcf6cabea9aac441dec0eedb72ef89065c8323093760ec8c4eab80b05df2b3378405ddc516975d226d72795384bb051f95b06709d48c54485ee90f09c4b1ccd359c59192c984895844672a77124aa45b8433f699c62c81c639d6f7132eb483c366794dc774b5c249e8f05acd29a486ab4adf306f486d2e122707b8ed40f88f2a052494bcd6e6abb1f84fe83aba5251fb0c60907b52e3f48efebd)))
(pk 9 37 0x717dc4abc4dc592e7f3b38a923c2e43029da60feed27dc0b9fba2368166f3b4b1a6e47d3f5c7c70fcd236ae41b8b4a5d839da3a234fc860713317c262d7ae3ae496e29732c2e4f02aeb344e2781f5ea162391b5021b5290326d712b3caf4f2f59657e983e2bd8d68c4162b57dfc314a87ce0cee78b7681f13647f3916bc63be37d6312221057362245e7a118a19cf6e740dae5a633b9d15c77707f76e75d1595e74b42fb0ca6ad02950af84de6247a64c5968ee531eeaf17c9587f7156939c9e5d6345831597dc71516d18adf711103ce317733daee2a3169dab57f10817e9c42f8e69496339bd8b712eb9d5a0b1f8b94537a90b50ccb15131154677088983a488a1144da5f7c92ecbb1cd8b1f8940fdccb0ff883e292a348b9765f6184ebb071cc7ebd8258b223484a28472423a71a56e0731153f826f459c5415461a514240b1383e2a261f773569e0907f3812c40e453eed2275e816b6ae0d8734d047c4a44e2abf90d461b3eec572db04f3816ae8171d92975ebe957451d16f99f75e8c497ceb90fc485ca4fa95c72181c4ec93b592d2f3fb1ceac3f254b84da49ef3e9))))))))))),
(br 145
(br 141
(br 139
(br 107
(pk 7 21 0xebeab438c4b54fa977c8b232f442b564019490c09030a739b81d2a1c66f0995ab65c9ac39b3ea5df6d52d94b4fde25fdfc4e709799ac77df0e3009bc6d0d10b95aa9b29d9159b3f46f3e7d2b63085b2f30bab43ce5be88bec7f61bfd025ec037bcde0bfdf6a8dc12acfc73c087fb67ca6ca42e01713790c237986cb6634fc1)
(pk 9 37 0x29ce8632b118cd93c6830531686229b5bb5eb3fc80aee5ec2337b95ae3dd6885a8d606508f6263f00d05832e966f37f99a650446872227c944bd9e4cf07265b568321b060a61657e8721b2e4b9871722d833b9448457cb020b884fc0285e07cc3f2c83465f9f442b45cd6f360dca45b4e0442752b4b442ea45d6faf311f961e3b9ac0c088b9947ed06792899e568298f218179ba2012907a6d6e973a3172fc481d90fde6ad62d6e32caff81127a6d5bfc3bb3814e4cad92907b4188121790e606e88fe7ce7698ab5d6ee888ef31cb0b0145634599f7156b18ac7256cd2d8ce3b8b6d1f3e49ab77290d216b0b4da91e52d906894423717999e211649fe8bfd03568ea949f35c113efadb177443456ca0f3ff88e585928aab5e6e5b1121aca61dc79f84c346d72b1f6b8a64f562b6f7bc0251c260161b94362131ed65b4c86b2936f7f10de7c62c632b89a84ca83a2e37098ab96db05e7d8f804476b9bdf4434269d68550c211f8aa5195c4de637bc6f2e7fa7e0bcc096a2af7855efa1086b4799f13cdd0482132e72d0c6a97e30215846d979ab5564debc6e7c79cb8172994c39d1131e757bcfaa38bfb))
(br 123
(br 119
(pk 5 20 0x2eca4fcaebde60fa5d02c58aeb700b5cb37096d4640c0d0a5d09)
(pk 9 32 0xe2e5a05b6c8332c2e9f1fa84d776188c54c0aa10a6af5f964a975b8ae7c40c5c21cba5b029fa085aec499e77cfe46ed52d8fe4a5ecde67b881feea2ab0cfce5ddb5c43b44bb436a35e985b8fe4ae2ac65816b99f77ef12b77bc0a810d1a935aff5826875198277bb0e40fc64585df3a7c42d49ed73f8136e5300cf2e722d74b79714f6ccf159364f3c8076ec3a7c8b6bbb97786185ddd6a187f130bae995c0232045709e6ab4f82c7d063a0d139d3fb38575b25716ae88ea07ed1358e52b84d3eda2a10d3c8e92974d690b62d34b892a35c923f26d5b418fe129591eeb08d8af787fbb6a0284ae8232b7737b54cf0480c1cbc78932c5502adc94574bbde11b54ded4a95a86216cb4f162bc18377115db6e5a65035a30b2b2ec4b560df22bc8328351980bbdcbb204488c9b3c9dd8a818aa991bb0eb721320e8456a1c32ec2574cf14c0608c6e8624d191615b5d72b74d671ef568f79966ff35c5726aecdebd39cdc37a391e132b489247e814fb54a50309a5733c6eda24bc09cfc58b05e7c44f7a909e99a6d62cdaffe197859859b9247e9f0894f4f0c9b36768a187e6ba9b6472daa7daef3248289af))
(br 119
(pk 8 27 0xc67ef32216c08e5425a8179966b7099dc106bc8e183edee01dd8e475ae6314245025457f5495e4329adcee2a636bb0b1ccfb16152b8c7ef0aabafb0903956fb3e811dfde167810d94b1f278eae8fdcb0823f3fabaf14ede1fa48b426060aac6fa4f0d8a3f3ec31bf96a33deeec5924245ab64f881c15386857c31684b0b21975cb37b1649011f6bb27b96accf38a486395c2613c219656d50d944a715cf93e3b42c2c8662da79730f5a3931626f3209bcce1f959346875246ec109b1159bdff2ad316daaf0d328ef122108cb3a9f11c25ae395098b9455dd036b)
(br 173
(pk 6 27 0x1ac99b90b1f2d9498c69cf565ae13358469f093b83ccb2b075c4ca6e81ad62c6a7e4fec8d7de4fa9ebc72a131)
(br 197
(pk 5 19 0xe7af207366f6d10263bf6e2a708a1b9eff27ccb6b15b139c4c162c924d6d83cd5cb)
(pk 9 31 0x1ef93ffe2b65846812ce59811a39442379b94758467dad02bdfb379df716d8ae2485ba05325b95fed2e42496ba4cab89df9cda3830d656ecc1a91bd8def09881e735954128624ea9f681ad0e84c0e08569a408d2f65b24805cb31e49d68af960d2b8ac27e9f75816abb0d6615afd9a66169ffe356aa5cb6652a42cf89ae2e589a23248041a55fe5b4f9e70c0d63d02d56a1e40ec86a7715d3818ad3a6573a198f72d967fab712b9ac35b2e5d470993e449a08cd69f61d85036a948aaa48af0604b2e42c8635d24212ba88359f08535b6976d1358aa10ea384f4c447b9251e2899697d909879c231ee52c30759656e5b54a48a065ecd4f900cfc6587e1bcb3705855a6945a7714da7c7e571109a8ec2dcb538c656c5bdea3868d4ae970dcfc47b895b16db5d996d71fea8ac47fbdb3030fdac1a23b1e9b35a8e22d900675b6e5a9c6b13ad4a738a8566ed4021b40c26e56a9cb49291f95ad6db6f097d58115d6924dee2bacdb1184d476d10452b0c32c0ab4369b729fb58a404b6729495d3e2b0755965d11d4cb56a5cdee781c127d0214e9a9711cac439f40c36136da04aec59858972c1e6ff3af))))))
(br 146
(br 180
(br 166
(br 133
(pk 8 27 0xa82742626259871ba2976a9947245c8d4201bb8c50ca4b610e1de475ad75f8af734b96662434a5d79823fb5d92305d4c2679a84ba0c8e5c4d426ee522ecb9232248fa3ead18dfc213f0eeac7e91b987356afa8ef35db558a852dafc0439656935cd39b1abfe4d0a59c05e287f5e4302936af9ff2565d76428ff95736c57f808132d3be3c11805666265079e8263b8b96d7f29078fd7615a127)
(pk 9 30 0x15b7cbf172db5576ad0f639b7d36d7156a5a20f5d91e1fdfbfd585b470f7656aab4b652f33d0fc2adf40944b6563d94d78b6945612657d846bf2d8e7e6ad25e8afe5fc12dc3d578bc8c21086096cb0b285c3f3d222b37c155703290af9a14a62108ca2d951d5f2505e46825bff96c044bc4e2130b1ee890975c5596de62b97159536594a47446d6a3dd2f235fc2cc12ec244d96425c245bb96c77c79cd0ab7c395a11ace48c5608e47365161ca5aad94101690fbeaa8157f6a2fed52363ce6010ba8575bcd6e12796b9ed2e59b2413b547923285aa19234f246970fda968ad23d51e4a5232a5c6bfbcc7ec7a5ce7fe398786a3bd0b6646970f7fe0f1fb7c1704ab3481737dce85aa6cf5a5984e5a04b7d75b2a39e57651819c95e9723c563d5690c3d7f37e579752bf20c1fdf8fe9e57a984fbf818a4724782604a96e2297fb2dd7eba0fc1411a91553932beda43f0a0f64aefca2bfe3c0fcf45d5bfe05cac7adf7f8f72ce0b97556849495b7190c016462ebf092957bfdf63f1bf718f4465685c7e723edbe3d56e3c349cb28ac7187b2e0f5fdab1))
(br 158
(br 175
(pk 8 24 0x37d5e19c6fab2a57884babf0962911bff663ffc23efa8615115195ff7cf1add95e658792306759b9ebc6f912bcb4def04c79776405bac2b7e3d8b83e9fcd4aebca48427175faeb5dab54e7f9a9767f7d9445abf3490ca70d2ee3c6fac26235fc4fb08b48155e135d85566a1cafe79f5c280b7590b872a8bb04ddf644f3cab42b2c83352226ef724dacef595e2247a84862d7d8dfa340d77873155e2d222adeec7a7a066fbed46bbf8cdeed9350f10c27e1dde8702f235d0ee53a689ebac8bed76e5e71dcd4d20f8530ef8dcea351f07f5e0548dfefb37d5a37da892144e337dfe53b199fcbbb9cfba3116aa36f139e21579be513c8fe352235579e422df776c83d7e8269e8821badcf084aebd8728816c7abead5d8dd31be8b)
(pk 8 32 0x51c67fa1a65b55876c83e6ca1b5c6d213fc4aecc3e98066508d5a578d293560f1d4551a714c3f3f113469e2bba10421ed714ca806119954262f156917d839ad15556568bbec39a106465b0b9e2aaa1c787fd9015cc2bd10a90b7cc7a8e8b09d42a41d78916fa9226889a4920fbf0a83cd27b72a095e0b8d342cb27843beaecc79a558427f3fc2f7582e72ad2b4f610df8ca172982349ab9e5a34a49aa8b43cc7a2ca73f))
(br 190
(br 165
(pk 9 22 0xc1b57f83e60c2dd33e369aeebcba1260da6621f0d4f75c3fb4da439b4be331fb384f1b7ac89f70a2ec99f609cb4f496dc1393dab4cb33cb9c24135e7b1cf3f9e4d2afdee3508f8575e9e2760df56e279ecd2bb1aae8c448b33922deb08eb95f87770b4ad18e522d2ebc3b4b84d494a757b5928f975954c39df9cb7fb08e69bf7e819ab48149639129c227f6aa37f4dabec7f37cc55abb7c6a625e2c3812a7265f9395e8184a8756b0e2735eff9dbdc35d7bac6f85d74819757e793d824e3e468becde6fa859492b95a690e5d568b26b6e079eb12bda4ba73dfaddc415990e35c79c55a240dd6a900a7f2cc2efabb095fb1e21c3d351edaea02abca75c69390fe62a63535da47353a8e523d84ab4a3032858b295dc775fcafe716b7b85cdf7d6c97d976143137c7b5fcf9b)
(pk 8 28 0xaf9b2e90c4ea1164de3a8e4230d85c23d47af08f1648e40f73918e35edf01f231cc9c0b0a816944a34a6d428a539a4ffc7715bf2910ce6e2508d4f55a1ac3afdfe55462a94db445d7e88f710ab99ec211ed7656bf2d8e43d298e40436ad10c5cdee2a3296d1d705df71e63dfed729078ad2894155a5b247d16d1298b2bb1eedc511cae315fd0bb7b8f6c41fceec7a06530bd7848d6ddfe5bdf86bc4af39ab1cb1e2b3d945fe7f95444de55246587713c576390bbe89d6ec7dfcaf37fec3bf11169))
(br 206
(br 198
(pk 6 18 0x109266efd266a4ada22d155fc6b2307f772e8326f0d32a9dfe3c6e79364dcb86aeb69ccab09bdfee7c1364aacd)
(br 104
(pk 6 19 0x18b4d2e392eb5348937ec99b04e4c9b255393705462e8a924def20fed24a7941bf834eb9745d5391f36822751e9c691c808265a61f67)
(br 74
(pk 5 23 0x4dbeb7bb84342478c0a51f5d6d76a2a53afd9a2d61dfed9dcf3c8aaa3)
(br 92
(pk 6 20 0xda2f3ae24866f8f7f19ba9dc4902b53eddf1fe4f185a126f898ef96488d58a79168d4fe491ef4ea1d8cc22d3091e8f6c79dd8cc92638042d851be8b)
(br 60
(pk 5 20 0x9ebad58f363c6fb28f8492b3486671bfc23fff0e4de9cc52a8048b3cb9e2d)
(br 94
(pk 8 25 0x213f084d74c67f3cc59190c0521a514ff620a9b0904ce306053f963854738b3177f06b7847fe98737f1053faf3579beaf18f5c26fb9ebf23c34b3092b7fb89bc02bc95973898b0e37c7b4b94e65ab4fdc2349684c470d7df0f77f7fb9e122aba0265c53e993d7f02a466f2e8f6f8de75c4b1cfdf1aec3f4d9e5c27f9d32526dc65c1b041331ceeb7584bb81fc84fcd36219c5ada2ff5fcb80ade3ca505efe69f1317ec3d9beec3f4bb4e0fbef9e42e4be9b8576ba5d6241f8b6af7c2495b3b68aeb19d8373cfe5c4bbafaa95e1fb4b8b85f4722d7f84b9ebf1549)
(pk 8 30 0x9257b54135d287f133674c8b0f6f2ee12155d94ec1b689a478c7777c1e8fde6bda77e63c066c77cb4257748c8f029be6aff73c7f7c663beddd45f952a8a75fcbf24602263d80119d78c8f56dfc10fedf1a788ee7ef8df6ffc38963b4db2d07361ecd2ee2d219e49e5d7fe298a977dcd12a872cc1f5fb3547c35efde4974e05505e41f2612eb847befbe0523c4e31cdf35699a67f822ea1b7985c7ad3068afec5be8fcfacb7c6919be5fa9dcf14e2562e23f1750969d78926a1f0498eee62fdcd855ae3dc2b25d6994e368f6339bd2337cd44ee39a0aca8f97ed322f4e152d2da153ba919b4e0518e47bfc77c57d9be27352e84ece11f5e27410284afc56eb)))))))
(br 172
(pk 0 0 0x0)
(br 175
(pk 7 17 0x6ce4108c6c955a17173dc8948f6b7378756ce65ad63c94fcaf490894a5dcf747c6d1525329bcf4d5cf1e6fd8aff7d6bc67e73db3c11b4153dca23d9255aff9189bad4a05ccb6eefca569be2394afc547a5124fd2ed231a0fc6d2e348b93c1bb7251e9bc92e71b19816c7a6f0e1ec56df7f)
(br 198
(pk 8 24 0x7fb1fd1569befb2b2531fb44a731d8ae787a175d96cac53539a58b629163ab1e73efe1eb24b68b7ac0401578b23d62c924a6583dadaa1c777922d8bac8132cc4d8b0128924533f1d5762cafd75addcf6f5893b47eb49a873c955ce0688d4b34a29970fd05a4971f96959445985ca4de0f83d4ec782ead270906f20b1befe2fcfc957fc598b415dabcac4e2b171592dfca23d80833a5499b0d4d7507ef7cba4b8b9be0f8b32a0acb9aef71a98ebc62702c77d9d7e26d2c163d7f248330326cd71fc34248b3c9fb164904d2a09adbce73dd6ff1556fa7)
(br 202
(pk 8 25 0x3aff9ab15b44a61ec11edf62718791b48543c6a241763ccb3784615fb5e3c82ab7793dbf28574fa6b7639929e4428f6836e57f5963cf24ba0a7196f7e22d4e37ca6de3edbfcf14e6fc0c37ca77973cd4553d05c124f45b4c230dbeb9e6abb2dd1cb9a425f681938cdf07dcf35168f81652c788ec5826e6154abf51ffac2d0f66d148dbe6f349119b35f6d950be9283c8f5da9c4c537e3ce2f0e190943208ffefe1cc13fa190ba4be3)
(br 94
(pk 9 27 0x1f879490c237d7d750ea0f3492fff20846cfc5752d16a9e87e90605b670ea53b542357cd23491f443db643506b43af9afe5f9372e511f83c3f692475efb065bcb9b9e9782d50ffa2ad5fd421f86b7ca14b87f07688aa9ec5c3ef9fecb297582e756f0f71ecd2fb02c6737afe0cb3f3d17156a9be919640f7d490de7e0b9edaa3dbb1aa46bfa5ce6339688429241d9c49cd02c0f3d12706b719742cda2dee895a963a5d76bf8febe1e9bfcc594a48c693fccf3d286fc555ecb6a9bcdf0ce94a12cbcdf7160fc7537a5e8c5506c393e3659f95e7b7d48d4c1e9caed6ebf57bb96e6a1590f5cc2d52d53795b42fb02c54ad232c85e35397079dc7ead5dbecbaa70ba1a2a87faca460fb6d5369da4f4df0b608e4a22100daa122aad0ebf46fa7872ac3f5d1dcf657b7b9cd79196e1ef20d8352ed65aa0f578a873659583de4f4df0e685237dc59047f7f0f682918a83d2414fb214ff7c7b3ab5ca2972eba167eb702f689f48e7d2db559aafb67083355b9b20b328f7585b446c9d4fc11a914f2e56b783685afe3ba49cf2c8a6ad8b4a19)
(pk 6 26 0x12835cc3a99c59415e302d5f2e97e32f65f6bc6827fbdf07f3742dfe49ece0c9d656970937c595fd04cb6d11ec7e691f4337f873292542cde0f253516d6f5dbb9e923315463be3))))))))))
(br 153
(pk 8 36 0x136712b7991298eb00b9504c5f44725098322bd8aecba391fee51fdaeb7138055a43235095e44308f69729065f4faa117719f1433efaffc789a52e3b68e2af7fbec8df63da0996ad2924959bc7e97728323605dbad50a3f90c7bb4884230d945aa3937988aafa0b899a7fe34ad8478ebb7d9f47e5b18ace137dd7f138a904c046232d5ed21b491a6b4e3a572b1e82752464fd095b9cde4b8b026223991bfc7f08708d5f32de6e5269894929f25b5d94c133f08804a4dec794cc59f936bd7591611738e45500e1add5a32c2ff6394fcdedd562478bfa823463cf)
(br 159
(pk 9 40 0x15e5ff2a46c4ee52db502ad0c48b49374395b5907cf8d65cac928fa8708d2e5605a8f3f78c63fcbfe2b013944236728b4a3e857f891bedfe8108e7de6b0ab459255095b291c2990ac251f00a5cadae6972ad89fbc61908a5c0b0837f8d1ac99485aebb51c5b459065b39e5cadd0f5a8711d0a29176160523df6bb5b86c1791b16cba22abe6516bba3ec96da3bb4832ad584239dd58c528c7fc61d94d534ad95ba3ead6bb277479970b279b10f9f01eca035f189d423afc7fceda21dcfdba32d8596188d5083d61292b7f9a5aedb4cac97299c772defc623ad47ff095944a47220c8afbbc09e62fd956e2d0836ea15611be4729897febe5bde30cbb396c56d758efac2b2797fc920d361069a2443096e0279eda0c8ca1ea11d73e2bf3f2fc7075916f16ec4020f3ba152e3386889582bc6b16bb0691ab605e60c8c65c591e8aa56012d997594db9c979e19c661dd65191c5f3b9a47eaf9e5b44097f868fd421734949dd3456d2319cea4425ded0a69130ce694c808759b088d81f6359659c32a129164b4bfda2e76aa5e31305d767590b5f25f5cd20b9f847db46908fba670d9e6dc1b9f73)
(br 165
(br 139
(pk 7 26 0x8d8849ca7a3a92b9dae73fd389c9f43212ed173177d28b54f908d471c98b68b9cde5d134eae7a5ca55f2de3c12facb368884dee8beccb31567d0daeb6e9341ec7b8a061351dca53cd388e4e3b446865c798f17291585d8826eb519bfc653ccf8ace6042d89d6e5246fca15798b4dc4bf7df295e24db5ba810653ff4724bc7)
(br 143
(pk 7 22 0xca79d516cd9ca1957a15031a890f68194e79e8f9aea61aa9ddcaf994a6771d67326a52b42672b1ff9f3ff2472e71109a4cb9d590a85b7536fa397fb1e1306c5f34399ab1eff73e2d0abc6b7317ba64dfa8e0f72b1f269894e651a26889a83c94ea028e49eff3298b1fcf)
(pk 9 29 0xe3bec5b3cdf84df629b538fd1f7fc86c308884f9f56aacb54cb747d95ce1979f88b695887f909961b5e32485d8b328b5cfca5b56d76da2d8659a2f70d85cad02d96e8daf2b684af39f88e5b6832056695a7d8bfa1fdf61a4df3bfc9cc937b9af7e5160c1f07b1f5efa45836dcd3e7974afff2b46df66d1562b81122571c920cb1ec929b35ca793e5b2e785cb6d7092b62dbc6d108a6b25ca72dba14a6b6391dc2eb3db6b4d960da9dbdd5a3bd790359cd74f1defc5faecef43aa390e58f11ca4265810b695f7285d424d1aa1da73c86ca72daddb4536acaf1f253ab6ce3926f162d28995424de9d926a9128432e2859f690de579d5b44758ac6c244d1a05221a5366d8f40d462b9928c4d6e26ee8c31b519ddce3963d6e139715c083957996d51ac91707bea7dcc13d78c4176893e1b1542c18438461ef8ba4df7ccb2ecfe5a704ca7f7da4bb4abaccf396bda9ce6a69018d2e7d32cc6b461235509cf86b4d46e7b70acb681629fd42d3251c9753e12b77922c796b212d387911e3adb343502736d1257130ebdcf7e14daa84b58180a7f3fe7b)))
(br 119
(pk 0 0 0x0)
(br 143
(pk 9 32 0x27c35e6352d0285ee7321c2fd58da165a229df23357ba16be337cceb0b446352c90b8b0354ecd3fc46af0682a5c1a726cea536cb63e11fe82357cea0d268056dcca60b614b73e1d68e62f941ade4f87a50a44d1aafb6d6afa3aa8edd12911ed924fa98ee7257c4dca97a11bb5fc78b6c7b28355796e7d5a9af3291fe795b689aa22d6eabe32ff9bc4bf485bc629cba6546cd1d473c7069949a5b7d1ec6c51c65bfe54761c50b4d62c02a3d7cca32bfe5dc0be3a8d035b88ee73cdccb6941ed5f15648e5032da562dae510d85e84e3a915fe59719a38fcaa694ee1700861110d8906e53783ceaff951d7b826d4f95e6a340c5a5380528a76e4d3bbfd5a1b3368e2385cca7587583c654dfa196771656eeb1c1eff92986132b952a5d59cbb685aa386c2efa56e894ec794afd2e66a68d33774ce246afa54b84d8f0d95b9c726f7d2d86b1)
(br 171
(br 155
(pk 8 22 0x5383d5a6571c6a5562c9f05b9e04f4dcf2d110cec926ab5affe23d6669a7d8844efc46a0f2f6f37d24ab592052189e468c28e9a85ff73bef8b56e7f867d3429e49fb7af8e5c589872da2acaf935cc7751dca3aa5db44c49a563451e99342647b06e7112be20e443c58062ad4acf3ae72867ff0649a6211b8fcf28e8b122b1af29f223c0c23f89dca2b0b246491737f875846b5472aa0c83f8e1d5c7e5195c67ce3b5433a886fd3e9cf9e085346771c3af132a8ee515cf9c58a9ebf9c450a132aa516ca4d864d3ce7c4d73519dcb369886a3ff317c4e2acda26d122135e3febd8a067b)
(pk 8 36 0xcd36880c5aa16ac8b08d5a1351c3396ceae53ee7cc4797de395a0791dccd751750833a2923ac5950b1e5260cbec5ae75d94df25fe18ad9671ceac7c86747eb4b337a6857d5510a85916cad8ac05ca15996a78b1268e71f4e1172bfc4cc456e3ab42b23d7e7ebc26e6f10508831d4a75a0cf1df6992da8dce3ac9afa5613650cb3e33abdb44c46a299debcaf122a7ca178e2d88ee65998bff3d857cae3b8a14e72e1584d3b8fe47a4c24237596daeac85b20121d78f1b68adc751c814758baebf162b3d94d8f994dee551df55ae2342be57f978e53df9350a5b738a77314e4738ff40eb6596dd1731a53028739f3938fb44e2c4339d7cc7379a7cf31e73e059f211a061339d7c7594bedcefacd1ccea4fa6b68891cd59b44698be239cb88f62df))
(pk 9 30 0x3c9524ce3a67112d4d309b2c3984cacad08d4da8194c0534c0ad56e459684422727911ca6650de2cd302b89dcc92aaf7d29ff98b7fabd2409b2eb4ad0d08b4c856f2e56848e7ffcf3fe4cac646e538f1ce7a877fcb54238b82e0bd78c5abe82f4257e489a73d78918ff943b9fca1348f5b23048211ac4191d578df55ae5658af1591996d506542e59718f11f208cda6ca014af98ef8a672ad0e44ab024ce1a8b8138e81bf08f765b0f223c0cf83971919230b8992427bb6c94ab4496219c34ca56d339af1c094d6e312a1569891cde423c0cbb31bf38f1c12bb5785d5a0c96c366511dc74994dceb7c598f1508f8b71e7c6a50b1e573ec5f29ecaf9c89053f973b0c7b2e9550b8d685b247826a35bb55233f96cb4ffe790eb033edf8256123dff5e34d5b64fe117f8df6e1350b9f689fe6d73569941dc8647c4108e5ce5ccd4ff293e1233a9842c4e50491f8edf389353e652d86d8ffb))))))))
(br 166
(br 101
(br 139
(pk 7 28 0x1a2fee50106e2cc647a5129b9741b2e2536948b32ed09c72229ab062f5d8fa2c7bfefce571ca942632b4296dac9346ebfbfde5c4c784b95c7172216e75f0da8e9b6cb6d2e95963cb44f210f294a85d17c6368ab8ead63e172b62744acfc71f9604177d31695940d58c0ab396a117799cb0505eb40d10c9cb0142b8994b6747f26542c1)
(br 119
(pk 7 28 0x6ef1268688edb29d8f1eed93ae52d8842e7305c2ec0c2cbdee640c9ce836b611cdac7dc46e1b89d5f0bbde02351f8ab1823b5398bedec36c7d42355b8e06b9cb86ec439ebe2c577d0ad8be55272e187e622bbeb283a6f9206849efc2da6e513b14c6530ff0cc559672febc263f92a7be046e09e215c91cc899608e5b89bbeb177f)
(pk 9 39 0x33c8f4f56657107ab5e61340b24e62fa8e5b2d132b8b5c7502bb2cea712c753b857695920f7458f2ed758fca77bb4cbd6a3c91e7153c0dac8a7598bd4aad745ac95ab74f20c0ca90246fc2b8294c316830a9b3755083d8f17c447edb454f23b7ec638bfd2f1c30d36adff7ead40beb105c4f732d0ea04e64e5d16e2b40c0c8563bf1ab28d49c5a6e41350ba05f4ba2d63c0a0189c74e686bf8ade5846db1ee1c6976c85c02fa239e5ca2ba04accad73fc1b7f6b88b8ee52b3967e7bf16e27d650fcbfd7317131cda51a8958afea47fab5c7296a656c9e4c453c502272cd923f0f1588e5b799941e011fc2e0bc0944f2976c9497f4a7413b11306e44b431c315dc78208bde9447b5d06f4d4135389c53e1b9d782571efd71945f58313de86be323d85addae4342b7b3532949740a22e10994d7f1689)))
(br 91
(br 159
(pk 8 24 0xbf9b6baec6e4d85b6f86078d987e6169d62b8ac5dab5391e4dc8c7a470d143d7ca1818f6b30a7d50502fa8a9cfe2cffc53ad8f23a4def69e29dcb78c2d7f8adae3630c84bdcd2d73cb1f5bb761601af5ae599a48f3bc8c3a2609dd82e0aaf2fc36517447f02a4613119b16e065ff99ef3485cae29c3dcc7be061a524f1e759812040aff0832da46ca39e48e8ff89246af07b6d2e175479c710eb8c02b171c487b3671c2548a56ce6df)
(br 171
(pk 9 25 0xf7b8e2b81edbeab862215e6dcb62cee6f883075e2c576f6026f9662253935aaf7adcc5c7af9ca0b2bea3e357e42ce011edffca226f83f0d4c2b9bef20e5f6bea42b92362c9e1a7c84c5ad5f57615efc52249197f8be1049ec5ba998b527a4d9a84ceec36fb28f2e1269956c29c0b91bde3dafcdf2d8e41ee2524e381976af1e9b85b011a8b4277b48d5e4d0983c0b3babee637cc590c91a2e3cdafebe798832870c9b370eb3d947ce395ba2620f7294521ceedb29c6e7a1478ec9291ca6808ebee3934722bf378b6af7c8c2bc45cad9c5b4a716e8d7d6c91beb1e0f29c73030ca429190c24721300b84a2570df31fd317fe521bef37e7f9ec53bb14ebcfa6ef786f86355795c52fb0329c0150b161b2318f2badf2c1329c577f9765a0b223222acdf9c97e128b2bc1453afd2377014f6287eb7c6f95ff4c37d2d3d13d236b8f6bff7b991c91891964e8d7d475657c75a8f2e7ff2c53975047c4ff6272f24cac783ca4df1b9d)
(pk 9 33 0x1ecf47586daa2babe12329e5b686806bd8b7d0f55b846e1139716af958698c1a2376f9cc3eb7dcae5b175e052067a62e395e572fe043d3d86371c7a62df40c5a51f291bed4491c5db529c12ba09ff138a708e42ad3f923cb38f7daa6252c3bf0f6ca5d9b8255bf47fbe91c02e561aedaa5265598b4e43d1c96605397cc81a10d159b5a8bc08738f09a47d6d7282ea21fe599190cb3118719e629d585917a12114323d50472cc8710348d156db6ed7c6ef99d67bd0245a6c44f2bfa386a3f84bbbfc456e459e58c0d48446f36aadca63c6d0651919e4457f5abb1e6a70babef7ab54740871b1e2daf1a46add9184ab4457656ff1eb11a8dd91a6d5944458f79f2c690285cf60eb9b57def31adc2d23df1a992379091affafd471ed8f011e611af64639651cc3c2d04255486bb4083ccad47b5fbfce5c20181eba6e3be562bd310379c0bfd2312bf102b8c4e3c48d88debc31173d07b7c6a731e872c439650e36a8f6bf63c74646e588994c5a542a383e5c34b98f4df3129c594b9942ee5ad8ee164d5ef319169b2f796918567f5388f29f59818a75111e2348b549d0dc3f849a6e6afa8ee20172e46227917cb6af6f6c3c9)))
(br 86
(br 180
(pk 8 30 0x1b823348fe1fdbe054b843e68216d064ad57e3d2b71e0c5be6931ab3f5d839918eb31b65042c78da0c2e51169e425c2bf5d8f4045617318b57ebb63c7a63aa8214646e60d4dc7aac9421745ccdf310ba0ad9050ad54b42b1c5c46774d96898cf58f2cd471cfcc0abb1c98ba2415f8da62051fb48eb1ed8a6f8055b37086be28aeeb4b27088805aac7988e47b2e8919eaf61a9eb49342682bf651583f73123acc55ad557c3c3da91ffd1349fe737f)
(br 216
(pk 8 28 0xe39cabc6aebe776d86c34a22d3289508eb1588d86621b8eb2b8149b38edf128ddc7af8fea16b98fd1ab8e2e1887bffaf94ef7c8c5fe2c3df1d498b3d072d4df6c83c0f37164366a87a1ee529d584652174d15f12797fb0c7b3170ab6159e8e40061eacbaa10233963da88fdf99e170281e3d2b48dbe2fcf5ba1186c0a1748d4e277334823c4e3d7fabbf0f4175d82ed259c02ac95d148c0a2ed59683dcc7b3fc497ec3f31a58c62df2156e08c4d3138dfff093cc8d76520979a51be6e3d894af7f)
(pk 9 33 0xe6afb48f65137c6ef3065d100dfca57656dd7fc8ac256c42c105a8434c2b7b31bdee894c267a0fe73919c90b8f8727c85c0b4d63d8b088a714dac298b63e7a108565ad4cf0f7de2f6729198873bf538833de53988e5233bb1e5356b1fff909a7a0a944bdfce7b6837e15fed7312990de315f122be3db1f562e3ac0a62cf4734d3f1aa098b6f8144d3d290f1377e2b03d107aaa56a257937c16e19e542d70d8b948d391dfcf7820c9403378b09a249e351fb7cb329def7f84c6fd0e055d89a7a5fc5cd3bd97e011e94c7b48def0909bfcdf822b356be1e71d6ca1c53bcde3e5012cd90b7b3f1c86f28041e1b42857bc65e3371bf04795b48c4d15efe3ad8b18463c132326cf4c5a8034242ad84c3d526b93ef19cad21e879ff0429353acae246d34a9a5daeb2891a55fc4a865237c3c5a59b8586271b81a2d2790d2dd8144d079e89e963cd862caa11d6d20043c39653c94de339fd)))
(br 180
(pk 8 24 0x142ad3196dc2735fd2e4a010b902533c91e59c4e39ae8498c1253c17f84f69578f73f07f5e9417bb1ef730107b771f9c872df560b94ec190bc2036ae239770d5dcf772c0245a4ca660c03bd1a75d6d4880370b644da42ca193c63206e679121ecd51e23c73fe016066b5e2b415bf2308e6fb540370b64a55af7afc7ebb412563cb635af6510aa71f859730b2b629d3c632257a98a75990bfe1225005cf1e1676aca29d487edf3d)
(pk 9 31 0x167579b688df84b48caa737ca2ff098d38740cf210a84e4857371cc61efc40d2da065131b493ccae3bfc5c18daa995556afdb221297991635bd23dbe2b80ae672bc97f031aa198b7d329118f244bfc631ec9e437d29dd8d3c7aacab5b2c321b16735fd78f313feb7dc21845d50326a6dca652931f2e733d043127245806e17f8f6467997ea44748df40a5305312d666c13f5be328f758a4323f7126f958ad545f0eb771df4cafc330c8b52bcd4dfff149aa858f8e2fc10ab6a7a136491e9340d76392ecae057153a5136238f68539966351a63328bfe89ab68ff0a5111aa14b332b489fde2fc51e51061b713289c45ac94848696dfe2b30cc3bf9b00bfc34ff069ec29acadb8ee213b286953c8c6981af84cafa8faf19925f8054eaf09a06e61dce581ab13888ae817132fbc1271ebd236fc10490a532521b1e4d894454c86258a42e98fc91bb8d2036a09e391e0c90a299baf40d7630e158c128559845e46a40ebfde04fe862febcc72d247abdd16833c9449646d92467b2462150b64a4b6c5b7c37fe91087230871ee52222e4703591d0b4a9c0d91bde6fc10f60d63ffbf8a10d28b8c8c127b3978ec794ef7bfc69279f843966655d)))))
(br 101
(br 171
(br 139
(pk 7 24 0x4d5595fcd4230284c7598c7551cc55a3fcdd861a62099cc8434c43d6dfc242abfb16af962bc7cde0066423a695f22b7e38a21a2eab09c710e56b719f94e3b289a636696c3788c72e39c10bf6332909f86bc71508ccf7f8ba84cc41a252c798b971fed8c5a8eff098689135c71fe3cacc6d938f420904f1ca947651bbde39dffd)
(br 107
(pk 9 34 0xa57f15c217331f29d8f81642370053cca32d4842b30ff062d218ce6bb79895c75b64d1220d1fd7d34f78ae3aa14de375fce6230ae14ac23699402d715d5908ac3d0abf8155a6f1b91c738fcc4b308caf8f02a574d3131b1f328b4236d8ca44758f37ad8658b4b66243378cb374d6df108898e61cc6afe432201c58c788edb1b52e11a0afe51078cee556e26f1b65540223ab411b98b28ea15eb47521d8b9b057057bfc196d7f11c0a6f4d1d62cc59163c5b6272cbf9810ab3f41a39362b9378e0ae51f8fe671ad3888c1bca53738fc619fed8e627b4473136e6c7b6cbddcec311bcc65a6ab5472b06936264d261137fefed736c9a7e312188ee8997ca1ca862c90ab4ad2b20c8fdd11d57e23936265771c5bd930d5a04d9656471d5ca020f3de288d59611ff1f9087f360dd70fdca118e945ff8f15b5c7ed9a38054d1d72808a63773bde7362c4d3f851cd7f7f898262b87803c7d315bd1f6b98b7f2c4d71ce742d683488f71f9d1f1595ce6db71c7e5517f4330ee62639ecfd)
(pk 8 34 0x570ac8b9945b450afa3708ca5ae5bb3c690c72dfb56496882d95655865cb20f28ea62358f1bb68837e9086d1bf2bb772c44e7d13971f37961650de6c72c5eb1e6b1fccaf5645f6c99b610784ab0aecb7f96c1bca2b1b6b42399c53912bfb4474ff37bf7d029bd34152da6f13974709b3131dfaddca65210d39857e205379f81184b89511990489afe31bcd8a2c8eabd699e40a5325f9532221316e2c651ccda27e116571bf0b406e8b241e57f961488e4265714d368cba2330a7009aabe521ab4e5c584c0a6fdb3cca5f5cb15c56b53f4cbfca3c7)))
(br 186
(br 139
(pk 8 27 0x7eacfbef6d10e88911531bde2e5be59b78f9cb239f208f943acb02e7e6598db458fb6c6dd3368bf90fd490c6f6255997065c0ab4b908cb2065ce7040216d898d2e2a21e27f90606b4e539bef99f7161962702ab402fae23f4b9d6f6bf4c8a95f04c6653738b6d2e817298b1ef79076890c546e23b162139d087f32d5a5b79814863ab68beb671c5a85d346bbac38211267b4c6e3f7d39742fbe44dec58354d18ec3807cb21e3c430a732d9c36dd3eb131100b16056a5262ffcde10b8cbae84e4362f9eb7396e6139d38c100a4e821380fdf7f)
(pk 9 33 0x30c7e008e729aeccb560528bccf937d78442d817fa8cba5331b9601d918fe874b6c4afad09ffe4e7f8e9520724afa3876dc72c56e75e7e578b50c266e1ff294b5c24121e270831f99578cc633b5c02195b82e73d0acb2bbde07b9f752e2df10fe74e7ad1cfcc733ac53a951c53c08ad88573a81edd51d5ee51dda215c4e08bf7bc745504c53b1568111394fdc60b858b72cd5f44601eae0a04c68432c2221e6bfccf6a136491e3fa5de6c5cf212f7da0caffbe0c89f96d963e6f15c15f8c12b44e3ad5f63c365b79be9d2bdcf357d1d012bc5caf7321716a12eadefe290ad4faef7845cdb241ad1511cc426b99d6483aad5644ec96d11eead11cb6217998b57d0755a093d86d7810ac73d7729f9f2ad1b442c91ee2adb15dc5f7161cd58b6562d108ab3e8429ab5ba0e16394ae022cc757e2bb0b648840259de6e23dc55f7842647f69ab33d46632718d6de1499d64af598d70c628657f296eb38b38257912f4dee67a09672197c4dfc62cc301bf944de51cea057e6541314a6445a2a6e15ea62a56a37d17c6e4419f7f6497c86d36b8a8aad642f5b1475dd5a916da22d1369))
(pk 9 39 0x37c3ab16cb94b452e72e844e10e7cab5c46d2179b16c7df42e010df111f97b805c408b1212d12f1b9e2e508999a6d00d1f9626adb166a6963d42d590c4e3dd42da3e5a2d939621c6fed11bf5a09715b00b6709c251651c32c7ca3a5c5cdb7cc6bf3f17ca116a210ee23ddb38fcc4eadcf795efe2a1be65871846ad79b25cee2c445fd29cd58b3df7e046af3ad22ba5cac3ae3f0208a69cba1731422ee251d8b1e27155f9cc024d5b8ae3f1b28400da55655a42d7065e6da2c5b34b6017286cac0b445ce56a9a2a397b934690104ebcbaacc6fe136d2acda0ada58fbf9164d08d5aaf21042d34210e2a63e057fcb15d8f91ce58fd8f19d8f8aeb726a041911c021737f8e0df813f15dc7650cb3f7df2ce5311c4ed9329be1f95d79cc5700b162af30bbeab76c55423799345756adcd63930898596e78cb56368693f6529c8f07ed24d08c2f422390c55f57f6f388af6d2ee39166f8e95e5521def2d8dfda21bf02475b87be5e04afcce62b0b8cebf7bc8b2dadd5e5708e976f0086e08472bd8935cb5084c8b4873995e7e7c9966ac5add8f090f)))
(br 66
(pk 7 26 0x90690405be48c547af7bcdcb7304dcbcd1be5ee751cd0a631d59a3a02530bd64e3648d5b04dfc132dad3809bdead62d76357ec38654764954ee5bef583b4731c2a15efef50324786f8c7f8b5aae291afc572bc70ea1a77f475d9bd2339f2cbf538475ee2bb8b9ef7cd97e156f815cf6197fef0f4ac7e4915c0bfebf834571314f0320723e5)
(br 86
(br 154
(pk 6 19 0x3aca3ab58f4d0c23f72833f2934129b5d846e532c247b4d2990c45cac58aed9f6be6523b50236ac8df7688a39340bf5aab4db458f728fdbe3e9eb68a9368abfe6246ff24874d31be95d7f)
(br 178
(pk 9 31 0x3f6a1f597d4655a9888d865ed3d62aaac86a8f219474c3df7727821cf6097f83c0333c9f83125fe3f9445561b849fcf159354731912cc6a2895d5394118d3100cc6c3f38d54f232919e398fda9241e637e1f995fe3ac1e6f41249356cc5b7c3987fa662da2e8f8356cd3837e4f2187e7b079beec18b53188c595fb1e65b65ce97379be5b41398fce808c4c8c02091332834323f1add9bfe83d8e5ab9d2e90b1658b3998cb32794e820ac8ffcb63f16aec145b16162ca5cf850c8d63e5137b98ce18b731a950cffb7ac23a68acbe88594c57aa86acb3ac7856ffd365032c5cb8af94c60b55898b74714effad0f608cac9a6253b06584f7d2ed41691c23a88e475cc4787c8cff3535768afc758b2db1ff44d9ab2be8d4b4ee62137fb55110ce75a8e0537c5f7298c7b3f3d)
(pk 9 31 0x3b85924816012cca4c40ada274cb798108abdeadb45f58f028fccb733d03c2b53ac2fa0f23847492418ac611cc1586632372865b9ec87e735b02602570ae3ddfc569d373787a6f31a8e52483079247e56721cc727a537bc6ffabf9898dcaad1fb7c1c948a44a85b20f563d19c477d57d471bb2865c8d2ebf37ca5e6c7ba21eba254a48653abec790aec029bd9517c32c78087b26f30b67adf142e4efc05133cc0275b987bca0870252356e652bb02b943573f31ced1134726e4148eb42b3b7f1f994118f61edffca1226bb8ef0a371e6a73fe4e4e652217fdf8cf353f2090c14ae15655a42d5a9abd0472302a084dca0f00e3e2b0ffa34705712de3b9be3d28e9a3ffa17c376fafdaa9bdcf1516ddd8abac10623b9d759dc5ff794c5331c1291d1ca38a6267595fc78bfc28c7deb39c57e528f7a48c892335533b1e3eb730119747099dc58d)))
(br 190
(br 155
(pk 8 21 0x56eee6818aa1eeb8170d872cdef043cf5e2d28899c3ff091d0a3ae4f6981405ff5181e67969feb340caf9b175b9a066a72b8eff224e597b5f19cd5414c3e719e4747a6561ca34718ce6a35790d0377239ae562cffcff6a39969cf126dd1cefb38ffc328f37c43cdcc74acc6a16e59cba3b948e2b8980f7311efa657129d4265b50eee6a3f315cf315dbd60cb0ec7dc4ca3501c339792d5004e4683dff0e424691)
(pk 9 27 0xc7ab00b8a48aa554a77f966af96de65d95da61aaabcc2432c6cc8035a10e64f17f8cbd50254ab7689e78f6d8eabe0d26da6a558d532ff1578e1d6a8afa9da34715a92470571259afc6b361bcafce55921a92fe07f44c95c2aab715b3fc8d79866a6e708fe47bfc92ad3d9fe99296ce3db1e2fd49fe247be5b9c723a819596c34f4c7a0640c57c3ab40a37351e8981e71cf321241944ff3dba3cb099946773cb6e2561a3adf186579454212c929db3908320a7f321648b2aff44758033613cd368826f328b3d92d71ec3dff518acb4053901472243dbb2385700b67c7c99094dbb8f3291a135d60d12d1065ce33ca6d8f87ce6c871cb2c52b60d3a9e61ade3a57dfe5a210665a857e3a8e920caca2c7c6fc3fa1e996f37dc7834caeac790bfd7ee137c72ad763b8ac4fd378dc7b0f15655849b45cb2890fe8f6a1518aa5b2612cc671c9bd76054973))
(br 154
(pk 8 22 0x64bb9be539b27195f324f69aeb9b36d8bd549c62ab596d16a222d384a3b51cb24487a19da8aaa1ffcbb1a9ebfcf60f48abd42c3ac196fa46f31e6a58b33817871444d84f2c751162f34514928fb458f81734414fcb23b34753529a8c04633ebb8b532226fbcdfe3dea932223db16013b84759d9c3d9458b154025222af937caca33646da23cd23c365083e20ea3d80532239957a539b6b2da24e315f33e1de65194f978f0af479094e5988e012884bfdcb16bdebb5f8f657)
(pk 9 31 0x299d10c527bd6dfe3381607e6875d7cbafcdccc58f994de3d9115f739751dc4bd72ed10030eb3d37b994d8b1cf0e77137d17ad44f3acd430858564ac38d7f3611f236259f28eea3e4e32464425fe7f9c95e73c8f0ebb2939d6c23f43550ee12ce4626c78552462639083328ea5b37c477f8e797238b05b577e1131098902a465d6c328e551c98aeda8254456131d4c4b3028e9471e5dc17f8f69230ec357cc58991db44b63a80189c8db39ddcc56c58446a1213530bf5f91a8c3d3e5cf6b8f6bf1c98d6cee16814e78607ac47c30831cb8b3402af8baa4c55278be6f62ceec7e1c918e65c77a39cff4e7a1c11ed11bb626467fa6e091ad785747919af5f247fe0a6bd6a13b60598938d32f328b166467ce226f2d94aff94995fe3cc79327970c8ca62640cdc118d3eb7c493d8c30359a45ef2393d75bfc370d33944d420c0b0cb552d8ea1b40b0db75b0c2242110f0f73661ad9be758479a2011e5378f73e59bd600af665f4a4e67bca7397fd7e0c8dc7be5be30070e72c02fa772961ce6bdcca57)))))))))
(br 140
(br 190
(br 141
(br 157
(pk 6 18 0x5d18cec862f8a94d86225690a0f68376addca7622216a3dead868ce0c0589943ae930c53ffca7db6ed71a957284d581d6163c865d17cf222a1253489)
(pk 9 32 0x218bb7bcf6054645ee2ff621502b18b46342071aa51445f5f26535840e1db7155a9fd8333c51432cde65da56cabc8f16b5dfe2f61daa179da6ca4f4ed0d54cc62d6b945fe3f9e804d6b72915d4e2b1ef3c7fe18af7a3187c86d59299e51108eaf463fe396a8c8d4b45db5b73fd746a5b9d9455aff61dac929e58349b4c0a8c8bcf6715e90dfe8c996c7fd96e5d9ec0ed5464bd7bebc2b3a54943b26e2791a81cba2ac7367f8ff5b98d8f61ceb964a6f3c8e5367a2de79b896530acc3b107a438f4eced6ad9d26c78aeb719c97cf0f41ced3db95ae3b4f45e3fa5713b54e76d7898ad372bd5a857a070ef109b5c943de5b9edb35910c5cb07b5c0ed5b2c383e935baeb2195af2ff50b88e8be22bd2f4f63d120ed4f9638489bed62d5cb6330094a8472d53cb9e0d1799adc45e2b9cf15c756e1a7c8d44b555a0b8ae3a29b0c750a376af79bd1956a106b965994849e86be7979d8d4cf5386f33de64784fb75d7a1b8ae5b61a85b26b17a511fa0a6ec72e26b1b5421b1d5e805aaa7311169))
(br 171
(br 124
(pk 9 34 0xbfab6ba8da6bb2886be63696df472435dabebd145ae554679649e97faf1d41daff5c53d79787235b52c6b2856bf3e55a2163c8662bf8cf6fabdb26f2d91c750c253328e8bb94cd08f2f2c6a6dd7d7fe386ab29a8d2b85e1e0bd8cb379a32fb57f68b4076bbde636aab47f70a6cb360d0aaf5fd190b56e8c87d0bc2b53b516483db263230bbe9cd446f87834849198ebb61cb34645aaf2de6c23b8ec65b3ede8df2248f6473e5803ed3b5f5ad9247988b7737dfb1cc2e2131b96af1564b8ede05d5a68a8e9b078cee586b9474caed7d9ad4852e60ab98bb96c3becc63a65769aefc21c78ae246e1d1589066f24655e60ce1c72e5847c78ae76b987b5f7972854afb97dd46956d06e762f5fd2c120bb9a46deb5fd32e5194ae339f5a18692cd6dc1ea46d46f8ec34176983cf4de651d10cbedcbf4783fdfbc97ec65d8bda6a65b95dcb12c7b7fb769df3ee6e14312f0385e7a6fafe37a31308e2fcd48e6f0797fbdb1f164bf7904c8c7279a46f7e68617312cea6af2896ca353a5b2159a654d8e8a94d876b5d88537c69597b249b5fa8fb5191ccb49195d7f0e457518bd19108b4dc03afe15b6c94647572b5c553294c5a2ba46c3bb486a3c393)
(br 103
(br 60
(pk 8 22 0x42deab27bd2c754969b0cdf32b8e66d7c3b3d074ecdc3be5824ae0985ecbc43717fd8de3f8dcdf23c966a5b890495cf61d85f6e53b6df662e58484de60735291a21894995a32136f91ef37081d761e84da9b26e5bb296fc707a01bcc2e679940f6e9361eb9c74950e2791e6f0d714da4d76f31e97bdfda1544b248920329c23959e8ae2fb70736e4781c96263d82fb7fb04cddef73)
(pk 9 33 0xcaf33919cbcacb32205b963abb4370c6ab876e2b985994dc36f118e875d62d49861b7c472f1b90cd5377a57d4e6ea8858df3a1ed9e1d5ea48484c5f158a406d915c9b310067626538d7ac92ed71de6bd1d9bd70bc723ac35e8718aee3acc07d643b112d2dd3cd71509b7c1729699890c722bed71c7b7d84238c57120194921ec94bcc7b8ae53bedef72b6dc71ed9e00ddadb72c5771c6ec65d8bc5515e4c1591cfb09467b46edf16d7de43f82410e263d8ca57797bc2fe38aeeb1fe526bd099b57dc4931a098bd4e007dae39cdc247b8bde37350d098966f2181dcb71d75bde5bde91e373523b7c565f02426e390df6baeddef0d61997977b12679007c2c91c8564bdf4a4c477c74bdf78ce396da481bae47adc2456f2338ace85e984cfbacca23cacae248be6b09f286f89e38735f049f6392dbebccac57b749b240bed04c2f35beca5e6650196fda09b7c136f3115ccf1cc8abee3a9cf7b6d5f7d8690c1bdd58715d8f340e4df1363c2526d52908ee64b317921bde3de63cd23c6725994191a6ab75b9615dbe1847bd2be6db98ea1323c86392211d9a5e3a373d))
(br 117
(pk 6 19 0x1f64b32bb546e393ccf7119c72d7054d36a623991a9cde0a6af05956d8eb1cb8966bf98a485227871e58c91e18865e3d)
(br 133
(pk 7 24 0x35fa9b3d71c5737924a5c43dbd0389e736fafe22478df5ef798c5e8c8d76f8e8dfc7ec3a260f6dc8f715fda68cbde018eabc9efb35b4850b136a9a99e9262d304cbc357a851a6ddc715cc6bfbde5ffec85e271e8c69d7bb)
(br 112
(pk 7 20 0x6aad317c558733d4627cc9f644bfdd8acbc1a7a373eda479af15968dfc40173376c38be47becde9b3c8e8991b9db7bed323c0efb17c7ac6bae14af19ff4debb51b1e56b71b9a42b231ede85a0996bf4aa78e924d2bf8d6ec6e2b854bdc536bd6bc9823dda14755e7b)
(pk 9 31 0x1213115fd61378fac554f0990b6e1fc155e3db891e4303a4c61958c719c8e0df0d949e5bcd876b49bafef33b5581c9eaf38e7a768d0ef0d4eec18d3d6148ca57f248f184c869309fbae0ed94df48c0e47924b70ef0feb96870492787a60efe95a4c26eb15e12490ceac570d37d4d2350e632a5b93e8c851f43523531ba4d469e5f1f1a8e1aa60cb1e17c85bbb73e3132de479a22123d8da37569a4c4571e95db99a032de6ca3478ea15d958f2794c2aaeb99712df0da622bbbd6a027ea7aecbb5627f9892d2e27d651a50c7b23d19126bc5a28c8dac631dbc8018ced5eb490a8ac86b88358a8c7b61c91edbe9caa447aaa71bf923bd0fe7ac79bc6fbe9bb64f274632f2f45b288e6423d98c263f86b4dbee5007765fd88a2d20f328ab88de378990bf4c41ee279108b49e6e15cc2e6df5acb34df72b5c2ba78b4da04813f665af697a5e17a7b2f6c94945f47669090d5d8ce743771d9ad7affb))))))
(br 153
(pk 9 34 0x62cd0d8ba8da43711d5daa170ac399e8cbcda671373581c4e936bb55b22f5086e1db50bf89ad6e7d8bd768cf69c4885c92af3a6b8554751efb0e3fcc98de6ad855d62271fb23c0e2733dfeb737d2349fbc226f97462348f51aecd44e2aa656e8c8459e0d3edcc74a3ae931beac572be462bdf691b952c74c4ffed2cd362b8bdcb3c96f461b5caa11c975b21b94fb546918dee6c7c0217394379637acc57133b1daadaf9e06a2677cf39f5f6ca4c1bc4621f1bea4ac51b7def2f248d5efbb1c4edac274788644231939ffff46b7de48d426711f696260763e67b658f6aa842f7604c6f76e292298d835acb7931475c1a93c33dea70dd26e26b0da1856d577f4af59b243a45a4076f9584534f5ab3b58b886ddab45bb7ab5c5adacb540348daed4e3fe6f8adff7bd5ea32f2ccf616ed35181c7b57c29f54daa6fa46ad1117d75b5df6d5fe24e235feccf1ab73557d2637ffcac2492371a9bcadc4fb3a091a7b0f723bd)
(br 162
(pk 9 26 0x1cf0ed7e2efde7b2fdbe11f9ea4bfc304e1485ff49b89baeb6b9ac374f0b8686f9e97455cf0f29c2dfec25466b5868ca63f8358c6b59c13830164da89e4deb9f25d4ad479c7ff076e7a99549b131bb7c378ca847d9d9aefc6b56b8e53b962d50966053682ea864789c54a72cd422d31352b0acdcede6a4d76f7c6e3684c636a7a3de76d729d866bbb0dda7eb241aedd466a52630bbe94ef78a6ec8f09ab312cc1bd6829968c8db575e0536a3f8be485dfabd5b58dae2f7a8c26d2c9490f91dbf708bf13379884d616c8a8aaab1efdf8f4f7dddb9fe6d0f732a3299daeb0de62a4fe1e6fdac16c01a937b84f76e2d4873fcf4ba9b5194d338604c133dbf712d9ac7f1eff4afc91ad9a51872260fafd762ea77cf15a9c61a439e58c4f5363326cf2936197c5347bde2788fff166292b0182756ded31748f8dfc71edf87cdfaf6258e9e7cac29b21a4c260d586ffedb9ff463de9f32299f6211a795d66b6332cd8647a8c9e216bc26af9edf2f)
(br 164
(pk 0 0 0x0)
(br 180
(br 161
(pk 9 25 0x259e8dcaf119e95e7b3844da6270b43daa08fe9fe96a42a99db682332df4686ede4296672284f7f611c97ba0adae794e42c43756918d7bf02a326f48cd73d958aeedbdc1f2fcab5913be305df492052ebfc0d1372fcf6d748cbf5d951389836bc1a3cfd6560513abc8653631e4ff171efb5966bed5e2d28fb7b86a439af0bef06ed7bf2b6f702a32d37c6d655e2dbacc19cf13a33b71188553b579bca33d87b856ba6dc5ac1eda6dd2cc9ffec2c86c19748f0535916da115651f0d043fee888f0f585ae016166f37ac2e6d9ed7ae89580496fb7e1e8066390edcbf5ec6430b220f91ed7ff218449ebc1127bedbd6af2effaf4861ac1a156ea62fc69ae43cf02b6fff4607bbf1ef8cf6e2751b597c676023212d137b5c2e3d69ba26535dfa32a3930d77e8c92df57594eaf49975cf7bc76d79b28f8885e78c57445c2108bb8beb5c85ff1386e9b13806e37e26df)
(pk 8 35 0x5184cfb6e3d85c1e3fd5ad400cf74db5464bae12181c195798c9bfb6998cedd4d4382d3d6a81cd2af2d98d270a2ba361c73ca9113c45876c96cf628d3c51fb6f90a49bf08afd0bef077fefb1e33498d71beac25fa49bdef79374b1f4aedc3c8eb7d62b6f98c2e7d25df9d94e6a2622bd49e3c1ee393b3fd3c0e6fb5576e7b1ebd328f7470a22322296c39cf7f9be3ade5464879b63c69b708519ad0864c4608cf4fbbac11de9b6fd28e67088d8e4dd92a42a2491b5877ae35f10d))
(pk 8 35 0x73238e66e6252766b1ca73f948cc2c0f637ff72cc47a6d7d1e5bc7df3c4c6f56470e7fe133a9efbb2f39e6dabb1b5cc68fa1a132399c1a0bedf3437b6653fdcf07b6a6e2f3b7bd864785c44a2523c950f6df498339dff8263b7f938ff3737ca273d58f66f290b908554e5de991c2f1eda6ca39f2312ad0f6567a11dcf1a04b987a5ead7f239f5e3d9fc8694e12ad27fd89fcb4b39efa2f29cfe4677dabdfe531ec36bb3139fc76b02646ad5d8d5fe7662925e9bf887f979d945b635e592310b65e63423190ef8e9339eff1216bfc45ac0e3505b886c179db89b94e5ba486f7648cf635b11254876e59e92317e9af5f672048f776e7f28ff35b9edb919236d98cb652e25efb14b1c9)))))))
(br 102
(br 146
(br 97
(pk 8 22 0x1c558fdc4e323096ff2e48c687fca74691fa9cb64297f3f2fec49402220fbb3899ced122a007578a74bf90dbdeec1db712d732d237f8aa487624a462d6ef12e94c56a4349266ca6c7c1e1a0eff1ecda299239b157f929488fd2469907c63975762afb0390d43bee4822bb1da4df9da3f9c4edcad36ba5c67d983fe291be90a7f0d6ce05bfcba2a12df3950a96327eb73)
(br 60
(pk 5 16 0x7b21ff9dac253a8e752e411db98ba1f3ef10052cd2af64849bd769b)
(br 172
(pk 6 28 0x1362480d7603d8543b2532458c737dfbfe40b1b592d98e57f48c929749ee8caef84fbd84ea70097b8d751a2d2fdf5b35fc92012f70d29d0cc5ff6da125d0e9537bfac75)
(br 84
(pk 6 18 0x192b329c88ec5aa3ab4ac0e936289cdf1be497f950a9256e31c7b37d48df167fe1f3a08c871bebfa464a49768eb09d5ea70d1a5ff2e74587ff14af6f01848a737d7469bb)
(pk 9 33 0x26c6c9661764bccdf03eeb294a8efacbdc86d7261c38c76f5a4c3f9b1391e2b7e61d6cd9f949b13655e4af1247ee148da4e100d2e77c4917b840ead1f0732cc5438ed2e7e15019761f79bf7d91e112707e8376274b9697e86628284efb23c0a43769fc8ed2350edf017acd367f07d2f7e0550e9181c7601becc70b6a2e8efaca100c0a3dbecbfc548c6f2a6f8df0f22d26a1cea1a25cdf48de4bf6f0789d7f0113657cabeca719c4e47adf7be31c03ca742b4adca62f3bf008465ce868c5befad9afe0b053f690c67b716644430148c3b2e11fa1c4ffe0cf042f2a419756a843ac497524a0f80e7b37b25766fd18c39244937c0108d1ddab6743fc7b246ffd3b50de5b35fd230d19c481d799598bc9dba76f804447206525b307afe53877231ec670d7fb25745fb64df07da77441d6fc7b2b57d498bcb6d11c0b1d6a1dfe3384701208d4db9817e194979b1e516c99494763d98957948c1ed9afe3f1e504720f6cd7f0f8c74d16f635db2faa1699cefd6e4311c7211d9a4d2e91affba115d290d02c5dff4b)))))
(br 162
(br 186
(pk 7 22 0x366b721558a877b329c09dd6ffd6f30560db9767a073bad78566ffd6392f34a985eb3eb93487775dd69d6e3d8e55f0f5b24e62a8c755b478cd9d0e39eded4c99dd49a14a703d1afc3c78a3ec5a1ee8cbddf5aee7b2455ff4cabd76690b50a01b4dcf7081cb77e5bb18490aba4c95c38ad2fd7be29a8d56e63a8c6ac39539e6f96ca66b4717bb98578a5)
(br 198
(pk 3 2 0xa66e8edd)
(br 192
(pk 7 22 0x5f874a98c24bab739fba9bc18defeec7eb70b41c2bfe630a892fd747a761dbbe39e17accee8c3f315381dbcf3c24ba1ddf94e3d5bf08558aa36f825b35f97614f30ba14758fcef947d9c01ff9475d0ebbc65dcd17c6e23a058a73cdb98d6f0e5335)
(pk 9 33 0x320cd2f32b1d8b5a1d949585e150979812fca9793185f8a295398adf1f9852ae8f85db2bf84b066942bcca7550aad4ed1c1898753473a90615d1f66668c23f26cedd1fb5eb4d45a3f42c03e53374795914de30823752ad32ca3ce36f62b5fc7e3dafc7a375688342ad8ff161c397a5c0e314ec7f03df92ea4e97ede51f5b4a76ccd6dce7b7be94e62dac7ca35b9583e9b5f9a8abeb6cdcb7d48737529b3416374e81196edd78d21c5bd6ee8496e0b31b96992b68f0e29f8d36311bf3c442d4677cdee79cc0b7c6ded338707a6dcb2ac7c9b1756e3d34b746e6fb9e61d7f0a07214167c7465b8ff3cf2d9df519d94ced1cd466e1d21ca655b4d58a945b02d6ea329b1543956d354decc3494c7e37db8bce83c2e5b290972f39ea4e7b5499d0ee8762ece2da51f56f667363faa9ada5b4eb0bf3a9b5fc01ffd6bcdada2dad9d7cafb0f34412b343e52bcc8e6c95b578df4df1f83de4e7fd611e859b3d9ce7ffe1c5b40b31a4d7b8ae2fcbcba1553b664a31dfe6a852df1))))
(br 186
(pk 8 30 0xe69138f55ec518efa00b74e6bfb84c51da1c8ca3d71ece633fef0e2a801b77d51c0a8b074ec1cfad8c8f5789cfaca8559307b15e08f47e2a15f157b96e731548f7d98e15c925857d9977fc8376156f1830ec1ce705b3708e682932b2f19e7ee58ae5b01efe0ae75a91cc3dd9d2694bf9cc3e72c7b8a00a65745b9cc5e2b929bc0307cecc710ebf9e0733bb7e794bfc7b4655e338751e0772dc532933189c24d9d2b5c55bdb7c7d62183e0076e5b96fd67542e7e29a6e6e10398a943fe592cc547849744e0f6df259312b18765716e941f72b8b257b80fae31c56fc1cedd8a760f15db31552331a4c5ee95ae2a31da96ed5532dec82bf803235d94ee7877ba6f86f8f55ffe0f8ed76169515cc1aebcca7252f34c5797f59f5ecc6f7ba96c553)
(br 66
(pk 6 24 0x6faec0e2f256f63d1cca85766fa7616d189c6fcf7d647a321d8f7fc25922cda47b01e021eecf149b1364280f3cde3f7d7fb7c7b0934fd9cfdeb)
(br 52
(pk 6 24 0x3202223a058ce523b876fa65e5d6386116d50e9a23a81655b5ca29eea5db26ff8f3bae9c385be5994e47807ed7f8ae78f20cafe55b445cf69b966cd453b31550a53)
(br 60
(pk 6 19 0xa77dcd928eb4d129d46c555b5b317735c49b747dab6543476f5929cfd99b3c387f53b8eaa1d2f26d872521be94edf2d85276e7b66c97d16d3523ca7fe28fcfeea1d5d9292efc75)
(br 92
(pk 5 10 0x1fd766962888f66f848bfe1f9e0ae1ce62dadeda74cd0e53)
(br 48
(pk 5 20 0x243ee9c92afe6ac66991b8fe8e88582e1969c3dc521bba8e7956ee1ce7b7df43fbf6f5a87)
(pk 9 29 0x136d72529c0e0f3755fcdf1384d92e1c5d2fbf097f98de4432190aec6d039df71078ba7b314c98ade737d3484a6fec52ff2442953eccd407a743b6f9ae94bb375e315f0e7330fb307974750096de79e077362f6c8bd60bd7cf4d10641f7fb66a617f8f6cdcf716b29908f8a47942d179df7dafeff6b27337cd424baeeae7aada271894248bc7b473abc62b8a404a70bdbea12d8a751c8e73c386fb30a70e9b4b298c3a5eb23ccc8d556d2a3c98a6a631ec24a61acd8f4b317a846a7e13477d0fcc7f3c945e997d39b7c3961d7454ec2f37c92731e4fd7f28ec38fc0edb4753c97454dca771397fc0f98ad592e24a299529dfe3ad6c85872960bb9e3573dbe2f055be9939beb257f212583ca7717ffd98f7119cb6ff3511c6d0098f124b7d1d76673ce79a8d6ecc61263d74a637ca98b4261cf67639f47d985476c571fb06f36e7abc7a5b39bfc7b4bdd0d254afe79aafe7369c90b1ec26ec26f146edf26efe5b0df01a6de4962a69094c9cd760f71fb18adf157e91d54eea77db36332def593628e022da25eeb94ea68861065dd49bd9af184e47832d9e298d323a9ce87)))))))))
(br 94
(br 146
(br 214
(pk 7 32 0x651b37ab4a262fad758be49299e41963cacd3816e7ab4de560cad807dbf8f413ccdf73ebc2e73c1518b4e7fd9aa46390e7fcd27e312a7753db28df0cb5cd9732ed44de39f05fe92058b62ebc52cff7dbf839e242f041765209edf40b2894e96a37d61edbe5fffdaac563c72470066253338f27fc134ecc37d94f2c7afe33a0a84ac1911cbd9a97)
(br 160
(pk 6 16 0x3c8cd2ad97d60594bfdaa879447b8e58f02dfed54a6be33aeb6aea75518f3b6836176aabecd63c0b2b7f8e4bdc5e4a47)
(br 238
(pk 5 16 0x38ffc12eb9e977d2b73b663f5fcf2db41963c365b)
(br 246
(pk 4 8 0x259d5cf6dacd0dc8c1907b65cf7d17b28eb)
(br 204
(pk 7 22 0x307d42a16527e563d87e1e79eb685646c7875d9c064fc55231b06febfc0b03e1b1bd422da7e48ffc7b2b5422a5251c7a8583c79253fc9d417fa7382ceb03eff508f64a5e743fcad43236cc7b24656934725c3df4ce6b8fd8f064be65)
(br 230
(pk 8 27 0x6f2f6658858f0ad11b7c4b5ed934b660fb7a84cb3ff0e436dad5822cd1c6594726d8729de4fd6f5f5fc34c1970bcce6282cff1f9be4607c65908cea234e462451cfcc433c11bc32510fe46d96da2882d946c8bbfca29237ca7250f0d95d61eb097930e63d1c0b3646f9fae302d04ff97c55187f5a517d6414e36f5adf671fe5b695f4b42c1fc8c92fb348dfd907cd9d95b3156b8f6bb0cb6fa8423248ba83c5c970fc3e0afe36741f8ea510640b218b84aed8f0835e337b1f32fd094e8946f2f3dbeb1edb41957c3647)
(br 176
(pk 5 11 0x71c92bf83e2b37e08fc49ff02c53e797efb8f01f7948ca72eb7)
(pk 9 29 0x30e471fedf0cf6ad20bfd9ffae2a7c6243f0fcdf473dabd762b1ede77e161c537d1db68a63f97820463f3b2d9daa52c7d1de651f6dd6d096b42ff5abe6f9f8b47dada2c8ce2383e3d9ff7f311515b4afc11b1ae922b1779826bebf80391b7ac970535ddf7d61b14cff9e0bfd07e16b1486424f5d9241f15174f6db4a7476f58eb461f8d751b07bc788e48337ecbea469751878c18d6462d7df2561f15b36b92454255ebb5f9df6dbc4625d6622c8338f3fcb5b4a4672483cb0a5d37c4de5eb73a57d6cdb70c2467fc119e6936715872ff4e7e4a1f30416d71bca8579e0858b873fcd198770979d31455fe92c7e8e3ab8b0c418a65f1cf06f539f8c1df815b38207c7e1fdfa4afe2f19e01948bd1c5b6fadc07a8e7e2ffb289d02e2f3a4963cdf48ca39febb1f06925d97d03255ae758f2be4834ac86c1f52090f0e979d40fe08a9be74ac36d9afe91b1f079ede41a657fa27e0a3466f8b6702c3f241816338be08bae6ca9d1f369d71c1dd3ba3ee2b61bebf3f292b19c7b41d70ce470c79f9d39a387b2b1d5b205b8ecc1dc5415d6d98a94e6a3f6b9c7c3090b5a7a33c85d76748c57cf14d7ce2b6946cb1e2f3a9c6deb5b8750f7d65))))))))
(br 154
(pk 8 23 0x209aa02c071aff6df4b9243290f04d56ed38e52c28b7c37b7ebe2c81923b7d7e1060b04cd163ec79873acbdc29afed80679654a74baec92f348cdeafe6813f6bb29c2b05e6212f748d943d9cb12d41d654ce37cfc56e1c47241a46fa6fdba50e588e33cbd6ff2af9f7e691b1fca0fc5c42e53794dfc728fd8f1b5b6e5bea8e9705efe1fb28dc727287fd816b635c430437c2f7ead50b0cbf652febc6713a463cc13f03df4e58648e0ce6f3fe5097f6ff10c393fbf25096ff546fb54dabb0cedb9b3d8019eefe5e57c69f0c0b03a8c6ffd9a8ea7e4b6885bde2fd1c1e106bfa4381788348f95872db17557d25f1)
(br 170
(pk 8 32 0x37959bdd2b746edb59a2faf47b379551bea51934987ad3f3770df447310de5cc3b99b6f2837217d310ed0fffd94e0eb127a1c27ea38dbf623b54d23d2b5685f5c1e5f83d8fdbe373150ba23697b96c960c9fe473790f0ee53fd7fba730e7b7d873fc30967eff27f86fa3297279092b0d777e3d319ab425f8f6dfae311ec3cff17add2d93d7ffe4b1b4e805ffd5431edfffd77397e95866f2a5e0309dd543fdb7883717c37c78bca8dae56aea626ac1b6d6eb88e5fe150f348fd243f1fe7a1b9ece8486e9ebb7d07b23aedca977161b5dbc862a624934892a773cff2fd987de2c7b5c6fb8b0b3d989ba6e2eff8df239fe27ec937f)
(pk 9 32 0xf59a3a075b948f6393298f0f1b4de1efccd5fabf07ea46d1cb5d6e62fa2d5f9ab4ab5232db882b527ee5708f5230f37ee557c1e3d2a2b31e702526bdef2fda9f76651f88d4f6940dece4b32a8e36ab47472972da47ba5eafc6d56949bcca0f716f86f86f9e9890da64261d94230f56c8f74492e275cf5d9bcac9436774a47f966adb88df63eca7e35dbf3d6299b151966f712f68c92aec6fe98e71b7d6d3674acc6fc568fccad92b25b1f1cffb8c8c1bffe746f80d1951aecde7b04acb866fb0b1b59a63cea6dc5ca7f35e30e7f9316c8ea651cb7c7a4ae5715787894b4094eb6eb297e7507ca4a7862a0f7bcc196f387b14bfcfcae85b32f0946f3fbf6eb643bc43db17fbde5d219cf579f85cde5ee56ebcc21ca2af849cf4b196a4542fe2798d8da1792fd21ab43fefcc4192f0dab4ad30ec4cb69b061b2dbcdca2e02fd6c9bca2af99e430928ead154ae2745342df0e8df4b2e0f0855ea76cc7fb7da9a7eccd335863ad877973))))
(br 198
(br 86
(br 154
(pk 6 25 0x826f33ca2d70948736fb4470febea385f5a6d9e8da414948c940b0429504ce3585b82edafdd83ed8c15b5681d23e78d5f77f63c1edb457)
(br 146
(pk 8 25 0x1f5d767016af8bb23349b6d07936fcb1e2fd5b9e0548db24a05946752c4b7f9299df649411f968bcc19561732becfb5163cde0b8785562f926cb212d24241e2ac7d5f1ede6c79bcca41d9904cf76056466fa0ab32c19744592cc0a695d83c2ec7f4c1a525abed8f63e6f2e94f7f083ba63ad9b68c72f1b2825f95ff9a84b2949a542bf924941e2f9bedef94fda2580b6234016e8ab5e696d92ab04a47b0bedf348972316afe5163cde539abeb012f7)
(pk 9 29 0xf7f98da151715cbddb635760f8be525d02bd85b636fd8f062ff6b945b6352c577d81652a706536c7cca18f2118f311bef3a53b64d9c2e962b9b78f856ed3625652f2fda87f8d2f0f09705237d86748c5cc474476e96c4adf064821ec7cca529be79b3944947f29d78d8f98b1e525ee48c4bbf51c5e4f05d5f32a46743b0faecd99be2f5637dcf29c7c1a521fb62ab367999495f691ab45e5bd90aaa8e73d2f6c1ed9ab4b65d42585f7fb6bb29ca29b3492b1ed9241b6d57d235689642652d8641a571f7cf827e20a585efe07b1a3394ea3036fc6d4c90fed36c797849a988a88ed5243f9afe654115d2302cb6de295fa8e2a83eff1798f9da49b20f7b237832af83fa2679d8657cece1d91c243b07306ba6a079b40b2883b6fd999a925f8ec93046941539b641620fff31f36c6b7beaf8b6a6c1ee888e513136f6702cd9e0b7c4111b6fcc6e9d8befe126cb04259aad15ac2def9aafe4907bec166d86b7a924c761ded95cafadf68c329c5522c24d4df1afad7e15dbcface897b22870f353cc985f3614e0f3c19e097cd917a4185f058977f36d4857db42f4901)))
(br 54
(pk 7 27 0x7bc1ddfb6db327b5cbebb18e553be5d629ce8f49916a1df5b0c36cd69474bf520536c9c1f21b593e4bcede7b965d22dda019975c1f73cd671434c989be7c99e5d3fc97e7b2fcba0570b7b273b057bf03975cf479cea2d9cd9ef2d3cb8ea32eb12ff)
(br 109
(pk 5 11 0x4be79a6f3fad66436db7ad1e15dab14af4f246765d)
(br 78
(pk 8 24 0x4dd1d7599fef2194e824f38a5bba8ba8b12d1e7133f4ca386ecce3e1b24458ee8cf78b536e1249594c1f61b255e5e169f69e54156cf7494576ce91983e3f3c0696ef59bec78bc8b930e58af8ae3ef22ddd4960f94e2ac95db9ed64358601eb9cb0df3bdd39f057f71ce3a78574c49c963c8b1afdb5db33bad0e791239e6b365ee3d8bd91996c1eccee7f1ce3edad74986b585f26d48f59224f3c2fc8c6741178ae15f6bed2325f126f96d938b7c82fb1ec83861ed3c6b92792a07776d40a791787c6a8616c97cf69bec25f3e09bc670bf75b1e2bb890dcb27aed462477cbbd548f6ce791564937cf6b2ba17d37efe7)
(pk 9 34 0xbb64b9e3fb149e3db883e19ec96b2a673c14f3fa277b6013b64c78ce7e98570c1f7162b510c3ded1f9244b758e87fcb36f144715efc35cde826aa5fdd6c1a328321cdb2dbce5f864be3ac53c88ea3aec8f61979cfd9a870e92c17c870da3bb395b962b832e7ed8777ac6a47f79160bdb3ef5b586797cafe78a5ac567a4315d04df29cb322da6d917aecc72466b1ed7f4137ca722c862a2fe38ca6eb6c65dec4a9786d5d4bfaf84b1e0f9ff25f097ba5eec781623b35ac6736cae359d0570c74c797f960a8db960f1595d92918e92f6d036d6076688e516ccd5f63aa707bfb148f4249062a4b05c7b2f06e098df92876be2b9bbb6f23ec4b5c923399e2a2bafe933ee092abe478f523e78d63fca919c33a52e8fcde6eb6dd900595762ab58f57f10cfb2a741f62f3c7b0db8e37f9657a48aedb39ea74984b25bb5fd831f89fae3b628be0f75f24c9fb0a82ce1e38a215d5592e3896a38fcf458bd4c6dadd3b08fb33b4166ee3c4b2ffbc2f08cafb177b32b6d37502c0e3af7b97c66c5aa3)))))
(br 206
(br 70
(br 162
(pk 8 33 0xca3d3b69cf20c87786bf9bead045674b30297f6913b246fa3cbf125fa195aba0f42476696dab6c8be827929f668cabc296a36f306d521bfb032123a543376c6d24b858fdb94e2965618be1ff1c861d2abfabcbc1be59ac538de293ae5b0cd61b36d7b8d69ec96a2dda8914e6a8679533ec51f14d580c6e77c0abf71f9e2bfaaf11be0b8cab74a6c978ed4389c1fa97969efca20f8f327e1951e5df5fc79433ed747dc2fbc17abe78af6bb336624bf72dcf2f97611f178eefc5f1479e0f90d7f2fd756e3d1be5417d289149d0f7678763)
(pk 9 35 0xfc326dbe46aa7e76535fcbff3c67649924a531b42309356ab7e697eb7250c25e3b7c68cab41f579f9a94dcf29c2497bfabe5fab3a0583db7ca852776606dbd6fe3e5f9a96e6932db6b646756a91b4729712b103b0a2f94f967625a10ecbd7f158a7e8b655ac93f490e97a636a9e4843b8722dcf1bfde31e3c6cca6745524a26e4870a7cb3a3d56af4191b337c397e635fcbc8b57ca202318744958fe4614c7e61efc6de5824160ff961950e04f2de5bdaeb17c23fbc2fc904f3d5f28add2c4b868265065e79460832918da492e9a8e59aad0cb5f2882524d59195b9a5219fccbf3f4a1f9bec4deef4827b0f66e09972f71edb0635e9bf9a05a57d9bc02c325f2c36edca5ba011da098efdcf25978765db5bff1c531ba4766b9c6850b884dfcb6c9e4861ef3cdf5fb0e39677dec7c0b3978f5d66cc7f7a72e5ce5af5bd8612899c3a3d951f21d9d348f479bf9be97aca29691a0b0cca3610a7fe59294e9a2185b6b8e4b15289f78ac317f88fb2a1d09e7924a2153d86caf538767e1d5d17b5872d2b7826edb348cbf8da847e72f245e1a8bf8ea730b29e085788471edc4dfef35897cf99))
(br 86
(br 154
(pk 7 21 0xda965e9be239fb5c258fab5aade9433a90f7ef092a4475b0bd746f96c537e545f8da6fb35bcbad7a1128fd4e12d958f80492ad1db1e6a058e59a3cb1ff05e96f78fefe04e471ea5848bfa5a91bab58f66f3c21255fe5c4a626f9a84b3455f6a1d5f0fcec57ad21c6b8a4b97fb4d51dbcdfe3f37895da1f88373cbc2ffb2b7fe497b618750e96bf8057ae78ee0a5f6d)
(br 202
(pk 6 29 0x1fe9750a09bc7c9edb38a9e58f03b645bd9948b60b57c242f56537bcd4eab47dcb95a85ff22f19ca2db20d0ededef3ca5924dec8e6561afe37)
(br 162
(pk 8 29 0x247e6cbfdef50e2f85bfe562f9799ed991e63bed7637f1fdb1b85e862b37c6d0b9455f1bbfc8e21b6db3071ef6f657980bde76cdf21e1d4205a08dca62fad86fdfcb82b2abb66f1b4bf3d6f91e2d5d9a4a2f36cd052e6237249fc1b9d96d873184aec5fe105ffe5b57c0b5d8b4cad9b85e6696cea712e31fec777f2fcdb3afb2188e650c76d94e9737fbc345f5205b56ad1645ec7f6d5f11cca3282efc9e41378da0517ecb840bdfb7cb09b855bb21a53fc1a2b1785f4a3da85e6afa08ddf6d5463948166537ad88f7ebfb7be0639d8d041edabef34bee88561d2e5211ed86ddd08ede05abe0529b7f0c4a37c7b378f1bde52a1f6c0b328523b37b6f0e533a1d968c397c4950060df14a5fe5fedab02855bb4284bcc54dbfb0eadb5)
(pk 8 36 0xbf908aa5cbcfca43a564592dab55f63c6748c30bfe5b685c0b63e796aee9497b8b6b675e9247202adf319e97846156f33c242f5607f667fa4b542f1ed485e9607355fc6f96de6ad2b1d9874b821871eff868b6a87341debde239799e4957c25aad9959a92d7f41173a31042311c996df22cf23dc925ea10bdbdb237f1e6ce62a449d9abe6909569581cd4bd9194ceb557f17f346d9d1b5860736f5476c7c6737924b6059486ae882f7e53abfb62b971d617ad8da6f05cdedf6c8ad4e69d14b11c73ef60afe9491b2848c1dafc7bff2f3856c1f38549d6a85ead8f9237c8f92faec5eab49db17eb652bfab523970b70ca707b0738fb7c976d5f5fd8f31f5b19cd25384a46ad2495b79b696185b68df04ca7e37))))
(pk 9 29 0x3a94cf239064476687ea71b4ca0c62d6f291ac79787f9237c8c2536b8b84ad8f924c39d9befe2b54f0461c68323ab549504df4b20f3cdd2588eb6d9df19b3034ec570e3d3b3675a691edae2488d043f3761ee8e7fc6a452c3ece1f9785fe6430f4c54e61c3dfc7f615ee9484995f7426ed7cf8c2d07ad8df6436184e1cf8daf114b9f2e6187583d1a4766b25a7096cf0fcb17bb4eb60ae1def629afcf13c1c2fd9dbe06ff3ccf5ee0da3c39ef9591b9445ee7b16cfcd9d84fc8bdf8852bdd4eafb966a1d7b394d2f6882e78d14a9c0d2bd61eceb6aa3b32b676e92d236a670bdf9e1bf4623997e32eb345b55f63c6717cb6d617b89344674a048bd6afb8dd97ae27edb4190848e25af77be179c4a9aa7ec796d3cdeff68bb6f710bc0beddd3897486d54e3ef02c92c7e28c6bd7de482413f7042f12c944b346eede79766317ccf29c4723d86bd1ec274e19d8757ca71bfc5b6832cd11d425d5fd8f69d2ed7c7)))
(br 146
(pk 9 35 0x1ae6cd25d8a2708db337ceaed5a020d5ee12ceece0dfb3ee84d23dafdbd631cc57f4d834849cc322380a85ada34dfb1ebfa8598a6897ba48b7c7328ce04a5eb154ffe79a53679744af0e17caefdada0ca5c5fe0dbcbf2a9f6ecbb494b14cce0d242cf92da5aecf24963ee62fdd0c532b8fbaffbf28948ce2f2d1ba5b4b16d6ce9b19c5e5342c1e3a2ff4c3aff93cadb5b4bf7fab3fcaa521ff2740a1911ccb73fe8b23794b28e6973384da5bcb16ec5e11f8e023fc6b6d079e45ebde08d70cf0c8d07b8ec79a526123d8b2bb5694808ce627584b29cdf16906fc345f7d7baa17d4ba5eb034ad2cd23da46622e5ff7be0caace7bbada32e3e492f7078fbbade2fc37766897f363aca474fce7a5077ba1946d399beaf8f9067652fba0d32c13f26e82cddfa4a491d01d3f250c8fe1205846fa435e36b6bccc70fb38377be9a26abbd77e096fd070e5a523eee98994b66e989940e734b9483c853b040ca5c1e5263bdf16d0fe7b4d1ff0df764a0d6f837b2a5efc94bca4dd2a5d82c69cd376be3797cd317a9cd9cb6a6ceb016e8936caff5fa5cdf2db672483ca49475af6db8ea1b71)
(br 214
(br 86
(br 196
(pk 5 27 0x18908047b8e4a205b65d14b94e692b1d21d8fbcccaa10b8d5fcacb679568dc924b)
(br 154
(pk 6 24 0x4b024b62dff60c236cab5425e90eaf8da059ef0128c112d7f3723b34312f248438dd04fc65f3194e4c7dcfdb31f2be49ad0bd97b4ed97)
(br 163
(pk 5 11 0xed5a7aac3bff3495bf6a10f5bebfa5ce6f3)
(br 202
(pk 6 21 0xad344fa5b083c329d4685357d2fffee16cdef1fe47e790594239d50e967d179d67f8eed8ded9a5cd99da871d1cb15f55b1f1a49)
(br 157
(pk 5 14 0x15bda2f49b5ccb36eb5b373cec672db557f569739a464b41)
(pk 9 33 0x7b9f9ac7108e8a8da0f5be65ba262032652dece32b13f2aead93ff663e9fcd10ed08b69632ab2f3672e0ec5f3f91890e7edef31508c106c4196c9d2885c3f3381cd5b6af1be85ecad511c0c8e944c4470bd956c6f690bd58ea13ec136d58213aad0bcb9f60b05e764617dfcfa6f73da6bb7fc85c919ca8430afebc60588f21c2d9e849a47b315f9cedf4b8da313a9181609bf9236f021973169c7fc3b5c308e958dfe794c97071bffe3382edea337acec5fe1cc750e15b4674bb6d744543097c97bfc10df3f5fb508e179d6aad9afe2f9ab6ca2329f8df972dfbd2c5fdb696d2d2e0abecb69705766910585b345d4f91d65b1b4422e7ddfe843ddb12e461b4bc2aff625fc16e62ecde7f864ca7e214ba478f8d0aaec3d3ec4e05367170abe463ef5e33fc8e6de698dd16faec1b054237dbc82ca2f86cfb6dfd91697874fffbc20d03dfffbb66f7441a0b3ecd9943d2abb3eb6608df2cd8a691ee650baed7efb627d432e8de07bfe423cf46fc2e3eb6de9ec27ff09b33637d0c5fff8b4a9786f9b7f595ff9b4ec3f0720d7c179d3195dfc07c5bf4bf8f40e3fd68ab5054be5cbf847e618be849d877047b076c5a81ca74b9a7662b73ed))))))
(pk 9 27 0x7b091fab71e4b0d37b5542653b3965ee37f7db14cad550b0da6d74b975a47a0ef8c8cd4c6340e535191e97568bc86a12e84806df2fe6e24b98dee5a7b24fb2158d46478b60896373382efb6489ebaf9c5f2a2ed07ed4e715fc47324a849a8e4827b30cfd8f0ff378e048b4533f4b37b1e35d8d837d498b4bc929187e3637e782d578ce5d6181c3d849d9a94e3f28b96184685b832e392ecdc39493ceccd718be91c24a70afd9a877cb6aae71944e8f8d8a321de63efd9bd42c916a0a4c242f3d97f691e8fbc3eb8df733de3537d04a2625638aa23bebaa43f750ae1b84156fe1ce6431ae3ea11a574ec6fabf9e1a806e1279d81c5ad9c05952e9cca7563ee09a8063d8f4ac1f7d2e9be5c689f5f3e958c4afc69ebb00daab52ea08246583cf15a494e071783db2ba2ad02c7588c6361238e4638f83bc7c2386abd9cd9cca373f06c87798d47682f7f14b87f5d93d87e586abb41c37bebfb3ed))
(br 162
(pk 8 31 0xd957874b9bd5a2b1e85a4394c6d6da090107b392434bc53be7655a658da3dc7a95f6731bdf8e704db4317e1a201a0b6653950b3bff787c86ed93f42df8bfdb123e608da2fcfdfee61b5b38486de3364b247ef6178f3b674bb533fc8e6f5b0dedf0e6855fad8bc4ebf9b66d56b5b43b21f676db9a0bf6df4db1bbdf39c65b411cbdf4955a6deccd81bfe53820cbcbad9929ce3041958ec72971b7e2da56a15e4e71e6920c476da838f885d9d9a6cce8dadef94cde2daad058d9d7e5d159f827841bfe690956cdf07a85c26308dfea7129b4d9eff8716cdcde2da7f96c5b538f66fd9d7c7d1adb44702d5f2b4e96c3d02efdfe376a2ff6c9257)
(br 163
(pk 0 0 0x0)
(br 186
(pk 8 23 0x6cffe97ff2f012d9a9d3fcae5f97c0f853ea890abdcde73cdeffc726f348f41f73208cb289cc671ecd2ad2b6da39010586739a5ca763e369bcd6464b8bf64dec17f9c052edb40df2ffac05ce74c35ee732a005b391c851858f02db2516505c2f15d05bd8ea5c2e6f4b0dfbd87c6ffad9bf97f25ce632f3f673f3642b95518e73bef016a717c2a0a6f079cd2807c1bfdbd958e637a563e3681efc7a5f9ed2312e9a8c9187b56d36f6ff1fb50bd745669b5120fe529adfb4c47c1e9195c1d2f2095f6d048bca87fb31f69596f41dff05c5fcf29cd457531287cdf8975d42d987f683ff3fc3c5a5e48c765712b30b285fb216c7b7e6948ca712fd0edbc0ba56bb7cc7ce46aa632ff9fed9154b674563879f86f3910a464295a573db)
(pk 8 28 0x2b5f9be276a97ad8ed9486f78a814d529f4adcc653d8ce0918d5a466aff2ea490a6d30ea22b7fb54e6bc742010f61e73c36ffecc530fdcf5b7d289a47b0c70a339cc38d589c2e970ff1f48c84d57f8e4aa9be66d0b10804b60fc7837cbc55b3e3d42c0e12d928820cdf5b6ccd26ad508c92919d378fa3b3f50925b269356a85ead42ccd91a5ce6d9c6de7198f97e96439b3a1521d34421e71d687a739792a597e3b646657)))))))))))
(br 139
(br 95
(br 175
(br 124
(pk 9 24 0x15ecc026bdf5dc2ca9a6a24b05cfc7a76dd609fd0a8f5e6033ed787e2fbeb58814d885574c9747eb33b74d4929b331a3c82479576f66dbaf49a433f2b72eb352e739972c1a26f8da70fc2fb9cf82f70b947b495f192d2e5d995b9b313cc26cccaa38c77c65307b1e3a4b72d2eb70982c733c62269bec085067646bd6a23d8f8c882f241811caae77c9fd98cb3f13f7b84f5361fb49b41132dde60bc1fa5e939194b1e4a62750e2ddb9bf5534c5323ce1024f00c7ead2d8b9ae9add36555e669b59df4a5ea3c1d58f72a6d29033e1a72b7815f52e27739cfdbcbfb05f0bed575f68c7f2c3ced813bb0e078a0dcb3be7e7b4961c93e04a8af64269af6e9af45616f3e733afa2ea38bee5c8cd305e06090473fab60aaf4156163c536b5e354a147c26a373add35b2774d806bd3f0ab965d7d8fc957a0f5c0a93b)
(br 159
(pk 7 20 0x3c8a8ab9577d43a461f5fdceed51996ca4d9fd630e8973e995bb94b622ee1dc0845ac2a25a7996bfe991e0b847ca858ee8943a831083cde47c645b16ff58d2323d02861502899a7a703c2593f4c74e6918b947e6db056bec631fd0edf56c16df3197d48dacb7fb366635857bff2324095777c9ef30dbe8b97b2dadef479af7fd61256548fc0ad38ec8faf)
(br 82
(pk 8 28 0x1e35fceb8943869bd4663e66d46459f85634b623a6c76bfb982e8ca50b69164339b0b3a994d9345ccb1afd2e96c36650d2a7d69f1c57e60774cac5634ec8f11918353e79584ad7f27cfde6224323dff5e05d2bea90d6fec2d367df1d025265ab4222e45abda60b954ba46fa56e3cb0ab4edc0df2d3e1e1ce7c74f42322f3e0dae9bdce5132d5ae2651ca46b71e9593f7f291fd5c0fe7d58ab0b56bcdcb1c83c952fb3)
(br 75
(pk 9 28 0xfa398fdcb2b48d57171661e4575a8cc8b46503015f4ecfb2ccb621398a2d98bba2a336983d3e7d83d5aed4a769e80ac60ba7dcb919f7572a26b782a1db5b5eb2b7722df6223bc6557e20ffeca333b129525b4e05f1c467968640da72f6739dc7eefa6536a35ba7ac3cf6a648b42b8e6f1f89d8cb7220f1dbb3519bf966cd0c9f1d3d0f9c74ca4ddbf5b31f9296dc7141c28a6efa58e73f8c9fe5856873e331da6e23e9f7b5a66792d2350e4ad980bca5557428fddc7d733466314f9c9180a506153ded398fcfbc77db9e6c57a70fbf7da919cc1ee555c94769b699f47adedca3da4c02a5c2d0314e216d39ce7cbe4c85477eeb7735963367a0c7a506a30f9a64d7d55db33183e7722d46b478e2b77dfd1594fb41e1d2da51f5dd8ced03e7e36e58e2748f1fe98556ead79b96baca7b311e76fde38a6814f91e63918819f3e4671f9289d6f5708e9ced298767ed992cc872e57172cf5d43444aa8ce5169c1e4d46523253b605325fff)
(pk 8 30 0x4d98fb4ff18cd3863d3f6b53992916932f91e430f7c9478d4c39f692814c645b54acf8eacd0ab4e520fb0e743b5fef372d7f9f3192aaebda65e4af7fa1476d334ec6fb4cb2b9c6576d182116fa74649abf9ade55e1326129874a8bff2fee7d46443551b9427a72ea4c864de9b0e4d9566bec478869d5f963b1e83f3db700bcb2a47878862f619e9ae585c9844ee39139843e58f528edc48f9f22c3b05a8dbc5d6cf96563f48c7afaaf00d870bb898c5d0f8564c57956b0ad0e522dfdcfa8c8f739bc4e991db4e0677)))))
(br 154
(pk 9 34 0x3ef1eafa53cd6d469937500b1e81e56f63d429cbb69cb5277065c5871dd166bc8da62965259fe22f37dc11c4b7f4d3a919c9679a56b1ad3e393952bcc3c8281296bb94a3a505d23293bcf9058ca87f6e2333e0f2d8cedb1d9ad0205d5286f40cfa65af2c3bd3896b44b75916110796db65453dd259afe944fa9f527fc15b89e9f773291c1bdcb5b83caf954ac2dae5b2900b8b75e7f5233589607349f51ce177ed1b66a37847e867e1fb0aeb93f0a94cb0a9e811fb19cde970eaf1f6950b1931a464585ea052b53b0e5f69f0c2106bc6db50aaf9473a96db6e2c3b6722cc7e67732addda6b41c58471f936459e4852e94b84ffec23a663078f254caed12db8b7796b08e96379e8f304b777bf1abe9f7e63a9bd9a72f0e5d22da6775ba0bb5c4977f)
(br 189
(br 155
(pk 7 18 0x1d73ce7f2c6322b70986b73fa69eb83604e5d1c4da789e1ad6d38be173f12c7e13d90ed6836e78162a57570eab4c66555d021b2e0d398df5702a043c954d9d0388de80f04c6b9a8ead72c0b23c73fad9c5877c2a265063dd8301ffc6b053fd859d8d9c84ded73284e327465fa3ba3d8b1958dcb3e17a9b1638e73e4fd6b5218e7870eddc3a45b37f)
(br 160
(pk 9 30 0x6bdf84c012b5d6dd17ead574d9f0da0605d371e5fa2c85e5cd8ea3a113505fb4ba2b3f2ae2b2bf4b97eb30d67efe3bf64faae459e3013e7becd8f18ea3a69f1e45aeb3b032b70ba51d8b2fb3eeae5d0dafea33c8addc4bcf238fc354b323a3a8948deb673160b13f7f27eae056da5c0850356c5cff69573a9964fc6474b61f396970798b37a51a36eae269d9e822d3b6702cb6d42ff3d8f13c23cfbac4f791368d032dddc0f129597efce75bbcc9c6d3a7cf19e6bfe593f870d4b045469aed63ec1b167769da63dff1cf3d7696d8b1aee875db3e62c689eee7dff09a0a561ed61d0fc174ac7de7f434962aba6119acf9109f5969722e043a0f27c1dff4f8ce4d6b0bb6dcb7d8d63dfb46b3d1abe4ff1c662d960ba5fd18b0f0d95937cc3e45d7ebd08de702768f4ac68cd0f7fb56536e75b93411fd8f9d5b48cbc9667d554fb036b84c7c9d81e8b1dc8bd93ea59f64b5ec7a7d4b97afa2e269e84c145985cff50679fd8f4bda6c26d74bdfa5171ff807ffc5b9e19a5f22c5c0ff362d369f09b5c1fbf289960b9ed5c4c21d9ae5c9a51a5a063ab6dcb2ae3a96dcb0d9adcf6b8e8d40ae95)
(br 165
(pk 9 28 0xd6e7cd8d6f273fed9a3afac4d268526e8cc0e09cc85f1169f9c9fbace789bfb229e39cf3af7e1ac6b3f36d91e41f13a65759a1a523b81844d68cc18577ed97113be36ced7119f29775bd2f46bf4aab4dcf409ac7cf996cad28e5b52f63b3e4fbcf2e9b388cfbaa72d6ca3eb885a65eb2c1720487cc815202635aa640e79307a6bfa6c1a44a495582e32fd2969a069608a6f9e9f15fd0eeeb69b58cb35b45c9677c95f575a4c9e3b519a07b2a64c83b0b92f3db6ed40e6cf43b0f5f4157a1df28d702d929115fbb8360db5c7ae794cbd86a59476b1afb4debdab8d77dcf89d321a811d9ac0a8b05de6bf81c9f3ea5050d8f7daa03af67d3b1ee658d665928ec0eaca47a27e9a8708e9d575fff9321e9abed7ad96aa5d3b57eaca57f139ae6ddd4b62f7fe73d7fa76e0ef9c9445f1bac7099a663949cfcf06cf9b625e75635818d9c97eb9c7ac79f59d996abeb95f2bff56c4f8de596fe6699f919de6132d9bdcb04fe9d49f4584fb7cd63)
(pk 8 29 0x8ed7717fb97661bbd1511102d7fe81bec8b136875e372c232e51d5b3611132f4bae074e35911fa4de274de72dda1e0be7711fa5e8a8f911aac9dc3dffdae11f670ef55ca05b65d163e2135c08d0768e7d1aafb55ca990ebedcb0262f1eb7e7afc1a6b72d367a56a32564d40a91a85dda7e54731fd12d948ce959206c213317b6d39b77e5ea2c7976f3c1e0137975cda53b49a9b1111c8b63d8c6ba52f1b94365cd7e67d2995a5cca967689b995e9f488454917cb3bb549ab725dfc0500ed7bf9e78b1a8fb35f325916ff69dfca4177980528a5bc170dabe1e4740c2ad737b9e4d631d9b2568c965c463d295934234640f227e44a2ed72d805c4debf31e23858e270bb6c9a465bc967e4b6017129fb73d03e50fb237f972fead3bcb769967d57))))
(br 196
(br 165
(pk 8 23 0x34d029fe799e134cb9c9a599db5d7f2503ed7d3a0639fae3dafe3b253eaf6e76a334be818ed3c7961dcabfb5447cbdb6665a65743bff3960ea68b9e44fd313ffcba65fd91600660d74b36b9d9572245bcd6ee71489f834fa647b03fd847e876d7af40cbace7a0496073e5f44f9f3976707a6cbe27b29833a276a2dcf92e888a3f3ed9df5b2792f84ca55e81f750a0da7cf109ddf62e80c8b4c2bf9aa111f69ad5bc4d6536443836ae1dd79b2f906ecebf8842fb2d7b09a2e0bdd6933baae27b2b4c8b07add32bfffa98f372ca2941f367e875eb9749fff39fce1b0610f5fc6521396239a32b35bcd3a2ca42b9fb7630cbaeb7bf)
(br 103
(pk 7 23 0x5d2702133188528d3221ed3adc7a9b584bae5290e9ace72e6f20595e44ac5b74023d1adcd5e9b351155ddc519bfdb63d8baba25994950a8e7575b9349652db0f72b5df65f12e560601e55d8cbaf281a04de47204e8365dca659f)
(br 151
(pk 7 25 0x6178b5849ff3318f4234a5156847d5f3f92aeaad6ada11f6c91a2343d4607c0c6bce13ffe1e658465113fed71b5dcc39716568717187e3e4b03c6c4aa409a7c9a523aa6c1e979e0b959cc0423e9cd3a7e5cadbf8a6de65)
(br 98
(pk 4 5 0x891cf33ee714bfc877f)
(br 160
(pk 7 23 0x9b8b569ad322cee94670989af38103c85ae09b78056e17b4a05d2966f32a3d9f06723b58952d4381fa74b86cfb0174f4ab8ca9bc1e9b12a6b5d6e01205ac26a340da71acf43662e5ce8233f7f0a22f78b0872a23cf5a70d8df7f358d)
(pk 9 33 0x2e289f62e0aff02cba99463a784f2aac3e4ab54a3a2755655a153edf6a7fead22d46819d07d3f66c7c2a28e2c84ff6b2f8da645b9426a412a9884e5f28143d6bc7f7cf39e2bae39e0d75774a54e8a3ee5beb6daf1a9874c583e53f19d44fd99cf131de061de763e08c85ca09b671a76095dceb40c42e5317cf4395a3164a77eb1f10af6129d32c6717cad78ca54615e2f66459dce8f299503b0874ee9571ac20c9491c5d5b655921288ce0e3ad50e0f996c7cbdaf1d7c4a7f9dd3822479740b72ce89eeeab2e8ac2ff2908c4225e7b1fd514c0dc582a74f96daac8155a3d868ba065ec025b06879bc2dbf5282307ea823e517b659f09e11c58152cc9a76b0f265b5db6578b1281f3e5d7fb0b2b32ca481ad6b8042fcb0eec9ac2337f9875fec7de665367ea582a2736b7166d39ac3a767773df6f325994953e1b2e7f85f4f8c5cff9b1f2d89484de56bda87290852daa45b4d6e7769efe0ec3d32522613aa1cf4251f4e83ee792c3efe8b9135a7b0e1d794997b72c081781e740c1d498b898173b4382e4225529979832b70db1f1ea6c1e6f4d))))))
(br 203
(pk 9 30 0x18b8137a6dda52d3aae7f8d66079e51c358d235fc743c77a4de1c8b25f2c6cf9ed635e262cd69707dc55725b6704633b605dcbf90235058735b1f32adc293b8b07a46d3b8aae443a6b2af7f5b83d05c7cc2f7ec88fb09b9c456e9369f3da99fce3a5eddae551d02995b8d6eb03a0ecc8b61c5326ff86d438d74ee202e97b3293787c7d910ca634de7877fd7f14fb4de73dadc7e8bd3b25adcd63db4181c360fa0d199f66b07d05c57b36412ebe7d5c22c7decf7b98cbda9b8a8eff0db0ea1d6ed3ae97ae7bb9f9cc0efd8179b8b9436435ba6cdb48d6e5b71318f52e14766fad631a1c112d7ae62be8731ab5f63ded0ea955c7d4b96e76e2e59d11396f2434d9476b0a7b35ec3b3d25e64794cadc7aad219ab883fcc81733b4e65f396411b572dc77faa385c455791e2cfa0d0f415bbccd676930b9b5c62daca4ebec4cfb175317f52312f96b8ce58d03608b84b173d3b6ae7683797b33b549dac7cf0ea46e5af5b355d34a8813e879586dfea398c2edb2a1ae53e8e696c5b4e9b09c13ed69bc0f52650e84fb483c4fbe59347a3f1ae7eb77688f9ad8b616339cc1752810ffccacdf57bf)
(br 86
(pk 5 28 0x15f3bada467e010d888a944a55773daabfa0b1f1ee9b7381625cd19de6d9ab4174b11d8b)
(br 141
(pk 7 39 0x6a948b4ac816f36e9345d8f9940233877898daa752d8752c17e7952f761c26d386d36ab25d6d3abdcb799dcba7cb677fba2d322d04818d9e4427e0e5c0b8b55aa83e4b3a8db4c9d68709a564bdd5649a55363f5239fcbab95ed614f966b28fb0ed388aac94a6f1639655561354a994db0eabb9e1b1f8ce5b35964fa1e973ce7ce5f69cfad2b)
(pk 9 35 0x51c767e4f84dbbb0e7ee74c9d88974a57ee7f4448d872594f45bc7be1db9e994f91e43bace75fcb8ed2b3f1d434a6ad27e46992e9232243d70fd33f44fb5ce89d9452fcb6cefb8b03b2b2925977a3cb1ac8c9bfa227721dfc4ae5a46fadb21affe63bafdae38cf9fa65161f8ee09cb2ae661813e40b170781900b17811ef54fa7fdfa683404674a5fd1dca1020d6abf1110b960f3952c5c269402744b5b31abc0d11d5717ad0d89949be31a86eb21eb739ce05378b5c6398eb1f69a6c364d25aae25396ab9f2dd1a5b12a6ab5d1f1700b97ecc5b28e639a510aaefb08dacba079447bb6703c6b9ea3826d66540c8c0f55c3497881a4b1735b961b6ea8eb8dca656c83cf4251a7c98cb6e29b0d805b233935b60f259ac7be607ac17e5a557a90d663faa3bcc4b171ae6417d51ac171b235c67983d323b009affcf3398d933ca05d2b166b3ed2e0474716222112c5d3610eb8c6717de6014cb56b44a4be20bd5c73fcc8b50b25b89dd4c13a95f067b439f5f29e59967ce5cb95))))))))
(br 90
(br 155
(pk 9 29 0x4d1abde6277628c5cb813a761dcc98c26abc1d4d6ab081643153b616329e98fd0d91ec5854ea7950dfbcdd770efa27bf88be10edb0ed39f6658f933cf3e809bc4d73c8f2f4b02f9550ac3a06433b98c4d9902c36762a1df3c2a8f62f6709a0d99409dd08a6811c4e73697219bcbae885c774f065b3a8ceb143fe7b16d61c98b9ee549932542a8f5eb41b0e2f05e544df7b146b7b5e06f161c759cc75b6c5b157aee21473f58b2eb9e77630f28481311bbeb063681e9ad73b0bed635a3c4d2f076bd5f178764cef364cb1b948e18d365d3b5eb94cf498bdcf3ed790c4ea313d1e538ab0e57c0e185e02dc40f57a68065d6281c548f6b2261b4cc635c5b9e2bbd1368c86352a81039662ec0eae4d82a9717e05610a910bba2e23f4d90276112f0f947b0c0b7458329ac23f17f9499116cf7b5e3bb2c4b6329e086220588dca6ee22bd7458b628ee5e114d69dc21553d7ac25d32c72a355e327bc1a041a16647536c1a686d865d09ae7b161b9918de94c75860c3ca25cdb53b9d98cd1e8c88dfc1d1acfd34021af7b4e47b149ec3ab58b6d8e75700db20d37134bd0519b7)
(br 160
(br 158
(pk 8 32 0xa97e818ecbdf63ef17f69606f7af1abc5e752b2289d9bdf36b5c6b0c2f6b3eeae62ebe5f8dd2c232e1161abed51bfd3e99c0eb8b1a6257cb128c2661084dd7b82abd3a3397b96d03e158b8472f4a6250b36a43be842fc82f860ba5ed83bb60b91c6ec31b4bdcd6c78641c9b88ed381d5ed928b5d21c2f2aee875f62f7d350d17c1f086f4fc3f37be47669ef61c6d978ad287e6efbbdf0e33aab8752c139ddd17e9668a68d600cbd519f27405fa36bcc234aaf8752d2e66d5cdd0c9e6342b8b5782c2cd2abc766b55cc52e376e934173fa10ea352f4f31b8e77be746872bdd5f0dcce0ba683937253682294af5877cb128bc5eb08668a5c173f08a5903d398babb74d6c3e89b64d09a2e2f2386da162c0b19f1f)
(br 214
(pk 8 34 0x1509ad9222aa858d0f7bc7b19caa937034b97b6cf9311e97e6bfa26d08d6d40f3b207d16bbec36134e4d638ba9f2d9da705c6942cd64b358ea3e79ff236359cf1bd1068c27d3a373f07e1a1d8a9d0efd84416d387e361d79ea11e76d2cf7adcdb4d06a58346cbdc7e17cdb6da16112c847abccb0281cc52e1e4b3e4670d816d64207881adc3c447b1da85358700c7ad974546626afb0dd5caf0f5add11d8af1a2f04238471b0f79e2f668b33203a326a563b1d7d57dfcfabf05f9fcb09a226b3f5fcc486a1151b4ef8f9571a803bf6b2ae5546358296e761aefcf4abfbd030ad78d5897fa73ec7b32310de59dfb42f3caaea363c6ee59dd7f01)
(br 175
(pk 0 0 0x0)
(br 112
(pk 6 21 0x35d6f7e17d7895441a5b8be995f032df061dc3a850a179fbb43f60c991a1c6760d6bef72befe1d8bd7e7b1a81c0aa369a06af27206d357a4c3f2f1ee6c453557)
(br 70
(pk 8 26 0x2f987db30dda55eae3f358da5f769a786619bdf9db7f17e2397ccf4657f61d7583ea7096ae861f828678b9db263b1d2a05df653dfb5c55190e339f5f4f1e6554463d277e7b34cc677e8f4d175fdde9da1cbec55869ac7b50d5df30e56645387e5ebfbb6bc1faae9357c6ee5b556e1da51ec8f1b58f07819151265e3d90ee583d97b5bb43fbacc78db7aca700df9571c65f8fed57f4d5ee1578c8143ffb1787faf1a0de5aa92d5f33dafcf5fd3436db22175e0c38ca7288f6efbb55f5ea4e0677)
(pk 9 29 0x28cc740e32c5e55ceac1b5fec8f069ec3d8d957c2d0a178a82a8cee1d6bc1a1b2fcaedc671d28f90a9c6a71b786d4ff91d6f4c36688fcb187db2dc6af5cb2a86b1a4b009a8b2e58cf3261fb4bd6982300fec96c2cfb0514e2a445e2aed4fc1b3d83cde09fece849aae1ee59792c6ed71d5f41a7a17fd845ae932a699ec69db9f86da101d960bedce85915edbf19a5d636dcabfdb5ca3e3ac3bb546478f6bf816320ebb542bf8ffec53dbb96f31b5858f40abacde3515fa158c89e7b0d3ecd6b729c7ed30bf5c5620c937d9ed4249ef635adfb42f5d674b785bf0dd50b75de91e5507f2fff6a70be55875e9a0d55908c2f3fbf2586cde479745474cf1ed2657b561c563a1b35bcc96fa6ffb30c15341b7706e2d467d8aa71817dfe6a8d8b1db72dd9a1a1b9a201c780bb5c7f7e0572cbc86e8947cefaeb1d58f271a8d7ac39dc54e7adc5f27195b5579d8552f43b7e3f029bc3647dd63b6f5be8754b35b1f0308b0ebd2ff7b51a07a7))))))
(br 165
(br 107
(pk 8 23 0xd32914df9889d043d1dad30cb94744f7e42c1499bcbc408be4de1bb5b397b4e510399e9962814a6bdd7103872917ca6d35fd7bef15b5d7aee02b4c96e5a6b1e019f23d2b17c426ff7b1440b517f4e205345fe5298d6f4815231fd782139597ad5876aa630c2057737b97b7d934bceca10da09bc42137de7641c3038acc6ee1780c6aa73846abdb4d8fe3f66139ba4d61d8d17116786819dfb575978a7d33f9102a7138bf8fbf4c8275381c5f71223b7d99e76b89bf5c776213a58eee2970bb9478ca0c141fd35a85e0582536b)
(br 111
(pk 9 29 0x9938a058f92c590bb7b84732659661b12cca6f9b40a6adc6a77de2f9f70d8a26dea09f79e7d6b729757e0acf18dce4030d66cbe73d8869c5ac6acf2fcc7872dc5bdfbe9a868be3f9cb15ca5d4130ec70c6bb5416c94a986ee7b0e0a35d4db3a6c0ae786ef437314bebd9905e07ec6aee3189638f6852dc3ec563e6b73cbddfa0653599fcb66dee9b408d63ba290e2ea7c8ea0b95025ec59ef72989ce7cd9aec6d07a617c5eda607d41dfaae1676fcf03f07de73ef4bf772064de9a057a7f2625a25332b8884de273bae90335828b327af5cf991a6c34debd6a330be4e8189eabd60b1f889b5ec2fb0ede21711393d8a535d0aefd49878106de81533f6a32f1329b015a96637f798d4635b76194b0ebd62b5c6834ba061f279832f2aeb32dd8d7a07e1c4d3f8d47f55d030e5fc87f632913cddf9cb0481b584d12edd57f78bd8a33b969b1ca8f9e0d773d)
(br 103
(br 94
(pk 6 23 0xd305fed04e88ba6cc19fcd9c5c31d29712ebbd6833b83e61d7a0f91f109bcbc4e6e838d60bd5cbd89c424a7a6981c7bae7db51afd)
(br 158
(pk 5 14 0xed09eeb16389b8626e99261fc34992a8cc1a25231d4189adde8975de8ca2153979a81def)
(pk 9 29 0x34dd33f68346752769d6f357df58f0daae0bc5d2c2f3a0d37032bdc3ad61e3256d85c6757d21c9661cebcdf52d2cbc2ee7190390ef32b19c4b875d60df68d734db6f12f88e921c0f4bfa39c617ed19c173a90eafbcdf4976f366687fdb47469dabac17fa6586d5757de66acd25ece136963d63070bd47c769dbf7355719de66da96e261d94178189b85259d0a161755cb397a43abe0725bcedc5989c2efaf3fb6f7791e43bce3256f5e8ca3bcf2a8d9cbc6f3b58f97dbbcd4e1e936e7874aedc5f668ea0bc0cbcb71aaf81de630cbf892dac258f6d32ce56cd2f26c9cfe4d438c69fd9bd033cb18c60e5bb594e1b8f4d0ed35259e70e6dc5f4de17038191a6daa70871fcb3e92de6dd18fb1e064e8fed72525dba06ab9ae23ebd07ca5aa6571d32f69dcb1d437ef1e63d3916e364b72eaec8cc49d5fde3db419dc53bdfae1e8683cdee23aed0db96cb3cf1e7dab158f5acdb08dd11752507b6d35949b65bb5d57a3d8649b6569c5669cf7a6033a63d8ba94a589a067ec4bd9c7a7cb657a65d06c79da3df2cd38553dc0c7c8dfdb26e240d7ab76e8a7dee274c335bb9bae2ed10b964bae35c12fe5)))
(pk 7 25 0x26c6e34424f72dc45f003a16f683798c4bdae0d8beae0b8f18bf9e4462d37085ecb79987cf2ce6781d377a4d9386ec66985f4f13aae27a5b9e63397c4e2d6d4c193fe9bd855e786c672ce67a8ccd39b7d31a64ba07c383f9eca259c4e6786c3db2df532370398e09cf1ec9f6e18a4d17411fc42440e2776a438329781fb1ac7496f798c94d32f8dcf503))))
(br 170
(br 158
(pk 8 30 0x4a765782fadfb1e4aa8706e1d037bcbdd71a9d8d95e90a33b611dd3a1de185243ca9a269c23ba2f1da597a2321c2226d7b9496f32bcdcac5e62d34acba29755df22a23e1a5d13fd90cd55edd19cd3db1b8a74d7bc252f7c85faad71d82f57038946e7212a9db20bf44a4acab8d11f578ddbb194bbedf9ef02d3455f1549c6def90a036eb0c2500c01e1df8170e017eaf60d5fd0e1780605d39878a3577cd93ae5ed0e5174a3a970282cdf84279156180df4ef8170e11d56d0e9ef29f0e5fcbb96bc3a53b517bb36688776c96193664aed55e842f415a835532cd322ac3a87c7af44a723b7d13fd836bc7d79bf3efbce52f19d0da10d48fda97c58d9e1a43f1)
(pk 8 27 0x3532172569804750abca1b1caaf5edfdc44b6b862a4f5f9bc57e197e343c29dbf663eeff2e2f469d077940b814cf1d4945ef78ededfc1eddbac425d2194ef7a4385c7540c8f57abe5102c36fe3abf6cc9b0fc78bf9b2389a6e28afebd57dc42a8dc5921c3799717d6f583734434a3e2f89e2b8715437fd84731dfa325feb937c423c287acf2fc9e2f713e4c44f67fd0fa851b321b155fabe1db3fde9a4de2c74c3e7f69cac7aae3a522f31a06bf2525b6d190d26ef45573d87d3802e470d4d19dc6fc965e373b46c0b628819dccb4e155fb512ceb1606dadfcf65f8144f7100c5e3cdf94e2a50b3cbfb11cfbf97f53d5c1d3d99ec5aae97ec6798ab57e2f62c67ecebc7161df9881db36cb0b218f44e566aa155d5ede0beae6a1ef791))
(br 158
(pk 8 25 0x6f73a2c727bcc051513a5ef4bc9685508166787526b6d8f1c97a7401e2958b9a72b2208d66a14af1f74483c4e2d06275dfb011c1fb5091ed3b147543a8c1fed7bc867703e77251fcba564351b0d193b0682ea8f02bb4a486b094e4256869da85a712c5cfbc52f45ed7a570c3bc7897c4338446b95c43fa873a4d0871ea117daebc6b3bb1e9592d11af1f74496289088af43ba6c350b882e95e6abb5)
(pk 9 27 0x2bfeca42ed3bdefa81a598e09324ca5be9f6458f2f394cec53ef9e1ecb68a66c1abdc758de7d8fb825e17fd9906e6893632a64a46da737b670d7102df5ac82638bb87137ca552679e55d8fb57a58410c11166157b758f2f1ca855a176cc1e6a632b3786df76c156e958debae785f0a63fb0bd7ba4edc771ad3c5e4b113d035cd95fef21a8cbc97ca07b2b1ac3fd83def222ddac6c2fe219e47e8f4d43ded3a2099ee3f67756bde17f6854ec2a7a433512eae71f30befe634a3b40a1192c7517b9e1d4d85f32c7846af21036678ee92897e611d6ebdd7a0f3b4f4dc9bfbda525d0bb6d42d991e4ac3966f35fdc4d3562f28ce7d5c67db92cc6152f50928770bf6158c82e2f3d9f63db892aff0306b0ebc1fcd61b294285dda7b0dedd19253666b6ce4b109494e5990c4e5d61c5e8cc9afe7df3d5e1ae274e78bc1a7b63eafbcc670bb89bc4b8533c39fa17dfcd6aba842fbeb9e795798d0342f695461b53ed032f55ef4378e83e5d6168c89c865e1b5d6d33ed9efae78f5ef34d5e3d6a59914d))))))
(br 85
(br 155
(pk 9 28 0x1a60f60dc733c7ea155d466699a65f0ede9a69627b0b31ab8f18dcd33f8a76789fd35692f8e536a1d1f84e4c72d894e9961daee38fe530fd9e0297ace29accab88511cbed65384cf20e2aed5ae3a99098fe598bca67902938a68b1cf278fed66f29c0ebd23c4e458d76ec3b8e132dcbe8c238d3d5ffc659f6335d858d79f3af3028dcc703014d5c48b11f37a8c42352740c9f4b0b91e5333cc6fe079032727957c2cc6e7a8c8f01efe796b8bf0c55d418be860dea7115e9d61afea38c86bd73e372325e6bff2593c7f73d86a36b91ec2d032a3b89a47393a3f9f35b6c344c9e09826c4a62f3c9166e4094f1437d386f876190213990261a4d0561ece0344da89c962f00d8722db3b0d32792a8720b1ac5f460c5ecea1d36a31377e23160b7a628acde061a9cf4d0550ec361c9ec55e8dcee3bb14ddb946993bb7bb149e62d4ffc3a819507606b33169fe3947193b)
(br 160
(br 161
(pk 8 25 0x2cc2659c56ee5b84c03d3311396fa7028423ba7ac557ed31355cb33b069b87fc3987e88bf393c884549f932fcda3a93ffc130affa3c3baaeff498aa6efc0ac3e1877321b7277f7aa313ef2d547f1d4dee791e7722108549b7e47cff27f4dfc8359a9909c0c5627a3255aed3b0b218ec1f23c4fdedf89a2a26268a89e6c0f80a56dc5bdf9358f098a8d0a97ff66e153cba2372cc4e05315197f6f263c81379812cda770b0b5b8689c8f6b911026eee3b8c2c3efcbf2a0bb10a9097a7705139f62a4445d1ff9d135cf4ddbed92c13053ef0c4d6b0ee049b930ed1971f44acc43ba6274c9f7032fc3cbf771101f7ffe7fbed7ec7e7c216cea73f0ac74ecc47f7989ca739e8610913371f05e32096569bcf0d07db2dec58addcfb8191f7f)
(pk 8 24 0x1a4b9bc75b2adae2707f9fbf96647bfc766237069ac69a9d5bfca12a5097f56d36d9aeae995e8bd2867d4e624b63cde2bcb15df82e9e5fc13edc58cb25c5e8cced1c9b9f18dd2e3fb7b98a64637a5fcf64f05fb1bcaeae6b50b0b11518a76a050714eb301cf655fb47532c7410f2e47988ec3c4bf69888674773b79847166f0682826720d370ebed2c8f06e9f2a07b1ff02b3e5384c0a392791e1e37e5879fb1daaee16b91f7f8c9e70213fede6039cffb1715df8966e0faf4bd538cb79b5c4ebd5f95ad9e7fe37be98eda71fd7ed72b813f))
(br 170
(br 113
(pk 7 22 0x130866e2f084f2bd6cbfefe562fe0a1d2137d69ff467f67dd185ef8b99e13ab9a6abb108f1c79ed0e93d4e09a8c5e070f06e44569dfb4b955ec2ea1da76286d8b713151b8e6f40bb49e3761c1e22ef4ec0a655e78a81fec36d383d3f8601ea72f4bde58a1a4b71dda8561df9fe8f)
(br 161
(pk 8 29 0x3e7061a4c2ad32d8adee016cdda538e8dfec172273cab883c017683c42a307db31d93586993184c0fd5c57fced07b10c78e9109aafff8595a07c8567081085379e6240d5dca01fb3649a626313714c9c4895bfe73ca83f34ed27c6a05b36ab4e10a78eb88dc47dc770a195736ffcc64e7689c42222a993f89e0fc77f7cf2ae458583ede4fc0c3f9379a66c0c4772af4d37dbb5e4819d69c3a13deb9e852f6e30231ef263130a335a37a9eb69d8583ddb8b7e5f88a068f)
(pk 9 34 0xf366ff2ae5543cbf23ec56dab01fe75a0c73e1e8b08e963a390ec093e6e31b4cfca33d815c707311adfc4e47b5c7650823b31b295f80565836b4024b728461b90c59d99481a6f8f3a1726f9e32dbc37630c7dabf27af44503570dcc79d3a86e390d3cb35aee563cc62155c2e6ff327c0505cad4cc7cf6832799e3d81cd55dba6c39da6e5080c769dff001537a62fb274f2d7109127cde50f3cc7e61ecc673cc6cb03d5c391d4f957f3e25e98d024deb957edbf3f037c79d2b4ca847555cc651fb42e9fc5873fb47556558058f13a7d42a706ce78b9d19750af4453e50aaa3aa05882fc773c86d5706271ec53d739f0a1ec14528b1cf62eb3d139e13563b41b34130d3a8a64d259540e31e1bcf22ce7cfb189fd97926f0c5381a8ce7deb0e9905dcf62c86d74caf5d1710391317fc50be4f3ad4b9a6ad4e4d8898df5a06a33c97b32360398ca71b98f7286a68f6c561dfe73d7a45c532cb19614f7a79113e58f21b9eaab4d5aed6229c1ac5425eb2c7eed66b5514e7403a9d5b1652cf1378f7ffb)))
(br 161
(pk 8 24 0x26bfadc1f17bf834d9583daa77d355d5abfb25a8ca0c75872971dc57a7daf5c7297169ee3278cdfb37bd1ff9cf0f83cecbface2dc269eb2b3e40468a919c1e90b3b9d95af7060ff3da0cb398dbc772727e06279fca7d065063931b06772b1fdf7cbdf7096e9e3c8f21ecd1dd31e5c271d164225b6c1f2919cac347f51993c748f9a62f7e8cd3726338ef44da14c6394f596711fb75ec63819262cf03271f5af67930f86bd08d268197be23e772064e57ae37b14ac424f618b30e8b98cb7e8cd96faee23064f9b818f24d9088fb7be90e3aaf62ddf7d0b36e2deeff279161a632a96fc7139b6270b885a0ef4a3381fb2dc1c97f4cb73cc287ade6d713bf03e0527b065991)
(pk 8 26 0x96566bbf32bb48b10aaf3e7df1590ff564cf2ce598e821f4cf3ff2940b8e3db6653316b89c761b2767dca4f9c988ea73d96370ca531db4db2cb51c753e73c5c634f0eba0c658fec46b034ca689fc7cdbd97c84f4d73c6c3fafc6903e2189d32cca31ed9a7b309d2d3d61b36cc6675f831e59f63e6c33a7f0e27f1edbff2926439318bf6867370f6bd4f5b4181c9e9b698ed7ef5d481b3d598f618984c30563445539f831969607173665ee0ca444cf2781c84e7eb9cfc7cff14f9fdabf81284a13ac19fca8cc0e6592f87089c948466c3bc453e51bda8af5c1727dc50ad4f5d4cf40b643652c38e807da196a7febf6b0c4a67d7fc7fb)))))
(br 155
(br 113
(pk 6 24 0x825438ca2e107b4f3615220711eb329d61428131dd43c12611df9ed3b0d836293c82a736d657a19cfbf916390dc54b33b5b8681e5efffa8d57)
(br 75
(pk 8 23 0xfe6b40a0a7d8afbebd0389f14e62d6e23717f4cf79af4e0772c882fd38d6757a4708b4ed65cb50fca26bc8d31c9133c4e932f6052a1110a422a7926db8e5cb7dc30a35ac635adcfe42350ee591617bc83dc42f21729f83f747c887e72bd02cc454639fab80e53945e62f0c73f5722d6efa6791e5695d70e675ad88dc0e7c884373d72c02950ae9b9607119f0dd9eff07a757b138774efbe15c31af5c272f4f4fca3430a22f9bcfc7f0fce40b4b1dc21701c2ffe6bfbd85988ad5da87519d9a2a935fe1ad388e9940b95cf5e8eb0b0e8efa627155ae6bb19efd39a785b0cbda318e644d3d18c057dc2dfe2a879a70dcff8ed4866b98ca9ff04816b9e5a715557318ee4e0f61a64052a4d3deb381879630db73b)
(pk 9 30 0xf24fa9cbd8da4b38a694463f55a73d05c2d545c9f73e8586542a09a6878746da75fc3bcb03fcf97b62df4eb52f57f17c8f56b88eac38b8ce9788b0db21d60997ae3e8be081c6d28a7da760d0a396bf1c5317de68540ceee79e45e7e3173d759a8c58b0e7ea0814f23bacca855c488453462af69dd16ca645eacd31ab4ebcfc05384ae19c286388e357eb80a3550e2673ddd8a39271f608fdc486d7e38113bc49a1fca874e4e38a4347b5907de02f3fd70bd79aef2d31b55ac5b4e13f5faf7f27d1e390a87b19166b8feee8197b056161c6a158462fe42ed389f268982a0a59c552694da6779ebf9c4fdbdd4666ba830170609f0b8e59b0c2a3f5fda710b18550c39428fdc37a51fde5fc9f7770872371dfa991deb454270f074a935ac3fe398aa602deb53b39e37038be1d6591ed9156686a9a1e4fa9c2f99e4322db27dc2d729d8663ad3c8af9d289592ce647b35b37f71c5e82f7db876616d7d37117bde2689b7b85dc2626783f6a7153bded773c035e9e49c55b25990cc757)))
(br 158
(pk 9 28 0x6dae329c7bb0d576ca650309ddc5f73dc25ef9fcbdeff1723c86c34c8748acc17a32b2f01a2f6f73f9bd05df5916b215a30ff4ceb9699fb0e95eb9fed3c2c698b35063a8ffec0aa2f33cab198b8be44d3776b8ed461f6c55763c86c2cf97d5f8b9dd46d71dfbcd381862abb5c87f645b0b49a06773e9d8de7acbf61669a9da9573133cd4b44f9077ec6d353e47563fde81b0b1da4dae77e8a50271bab3de7ee5947ed5f499f2bd9a6f78d6ae0e13afcf908cd42f3f57dcb28ace168953ca063ddaa212689caabfcf960c5de6773a1d13fd616d73e8bdfebd50b1655f3b2ce7daf67de587e3702cb3a4d3ed54c9f2f3138af3c0e0a2b17e974c866a3b138f363ce8ce6e2502bb8053bfa0afd91e99458d64c5e91e7c4a0e3503d5f160c7ed8f07c5cbf23e852fe4c0e7fb5b5c76c30168cbdc64259c82f75861064a26dab05c9a5601b1e47029cf3eb9e62565e7e05ceacd6b05e7c6762f1f)
(br 166
(pk 9 27 0x391e7fc91ffb71391e616d669cd8f2544dd502cfe48f7e29d2814c43c63c1da80bf42f3f0d455860ca9c44c5367d05179e56e271ecf417e9b198a9667d053b07f979fec35b87f792a074d8ec7b0f219891c0b1918f0d3c8da02fcc45aaa4d1fa52d8a7db14ff4966f14fae250505d88bfec2226ddc4e69edcf203911edf87ed40f0cb5df7b68acd53ecfc47c0e392125351a8bcf4fb1e9ab78acff2f1640e5fb7af47a6a44072501dbfa263cac2ee8af4bf5b0117e5908db2623b350392879f61f91f37ba211f273502db2050bcf7cc10ff959bc7b21847ecff620fb640e3d0bdf65b3b02cd52c0f379adf64b8c9d1f615cd97eee15bd13bec7e5e1fb515a50174e75f6063ed8bce09fefb4d8722bfaeec2cfb6277d8b3fc142a7615bcc0c69bb98b50d54efad923cde3b3ded)
(br 113
(pk 6 21 0x77cafdbba5b6c366b6b80bbbdffd76ba25eccf2523c7468b7db814bf430dd8897042bbf3b16e4aadcb359440a3d91f3615a3)
(br 190
(pk 9 30 0xbfb74b01dad46818f647b96c31b8a8ec3b35fa25acc5612fde0adfa1476434a7f24ccd9ac2b57176b83d953efbfb46f76846abf2c5597bc8f42a55b81d46991b401f688f8ad9ed72189c562353894abaf5718ce1b7d518da394c9bc5dcb08c043f09ca71b4d63915219f22eab908ff157eb5da60a25769b9571f8da6ff3fb03b0342b535aaeed1f966791c9032709d7b7ec361c2a446a0e1a91e8cd77d42a8d1e1afb4762a4799ee89bc0aa3b71ecf4225f82e47edc958590c114ac2c546e23e56d7d361cfbab9f6de046756c864aa92e9aac8bab0e2100c75ef73df47e2737a143c73c36dcb3b1e43138be3ac99f6abcd87e111f9d3d035fe7dcb1eddac90c34fff0c863d6f6444e8f30b089d3d9fe7f3327d828b31f9bc863d4c814b79b1d454ec3b461512ceb5def1da8d37032f)
(pk 9 37 0xea1fadcfb084b63707a534ce8d2f35519b62ffa0b8d895b75705cdea3079e47b6dbcb14e0e55c5e7a5f8ff59e6bedef62cdec7f8a8da6fdeedc39fbd8aa94a7429bfec4e34b77d9e4e8ce337a1496d61b6fef07d466e8916f8d7a4b0f3de47cde6790c4e6b152fd4eee14ff63f3a80f6c978963dfa5378dc047d9f8d957a30c58bdcf3791428d668ce775186c022799015618dd31d4276b6ba64de6bfd97a8c3607479f61fb6effe854fbab9572f51f2c17b6dcb1b43cdea37d9ecfb5eb5d8b1bb96c666f2ae1ed46c837d95b92c574c89f6648f1ecd40e0a1afecfbb7827d9ffb6e89efc5f685e15c30d96e1e823ac3a65da45b1f360dedca72dca9a97b363d814f4321e716ab85e377992c159ce9a58f6e5bfd1d47b7e159b0dfedae153cc2ff704e8f97e72d701208471762df4ac6c354bdcf1f966851a4c27fbb9f60a3a8ac6c0e3d7d12c7bad2c8b2fe4ce78097ef29b3a3161f3215e59f60f6a06fbc7d9fa08dc55a6369dc8fb7157bf3d7ded04722f783ed3d1ee86eff8dc866b7c62fb0c0fbac77c66bd2f61cc3519bb33f6c2cb705311528da897cb35e6ced03)))))))))
(br 133
(br 105
(br 101
(pk 6 31 0x736d86ab1390cde16e0a59489826d98110f418779c832e4ce19aca82e4ad98ced928bec140957458f9941e9772949acde45c5c715d6116fcc074d72d83317bcba85)
(br 141
(pk 8 31 0x1f457fd585feaf1fcb33cbccfdf48f1a959f0fd3d76173fca0cb4586e8c10ffde227a7f8084b3d7d6f013fa973d3ef9805aa2133c9686e2812927e32206f781c8f8161b9cfad5cf1559f33c9f40be909bc175b3647a7e578e3196fac3520127f54fa671c8765c4fb9c0eff3df30adf5192b0528bb3fa11a8ab9cae1758a9d428eab0b5442130ac64cb378fdcf4a2ba493e378a9ea06012950b8bfc57e586b4f69aedce81b55b2137f968b1)
(br 146
(pk 9 35 0xe3a56ab88d35321923e724d3dc4a94874e42a261d34f43032868c113a3451e9e33af40cd32ea538119c3542e28509bfe46a16c786d832eec95e38e99d1c86b55f58f50b8f2e48c450ac784d8f804cac185ca472e24f5197632c5286ec15918a373c8f9ec50d278389bda350198abbbf7984ce98ada77e8ca46949eff07d035194cba25073f15878bf3f48c11bb7391e4348c9f8749bcdc50ac52bdaa065da9a8cbaff6251bcc349e47a7ca65d5090cb6c18fc49bb0798a2c3e9d25b89c7a112ffcc6461fea82e0ef31b4b6528caec1eed5f93825d357bef9f8060730d3ffe435d844e593bf22ca31303a26ed2989c38cb39f1ca84ca1724c3c07bf27ffcf3bb2786b0dcea306ce6c78cea14db0c1972a5c27320b912a51f1d0a7a27c9b134fefdaa30fdac1b98ce1fa58da22433b58bfee39e83f3d918a6264fb8f0a4fd0815a3113d7fafc4f3f2971fea323b48fdd89417566af32910a32d548d884a552491b546d29155d80fda1327b7)
(br 165
(pk 6 33 0x769eaf69a94edd3994231fd8a22e12e93dce506659f21b1aff83efa6a9383d4282524971c5709d06edb2258c8074a65a32de25416cb10f737b4dcf23)
(br 175
(pk 3 4 0x27824b7e5249)
(br 181
(pk 4 9 0x54a0c8f33c45033b6333e111d4a6f)
(br 196
(pk 6 19 0x9f5bdfa3281944d9af61bfd5f0d69a5de69f0939f3d074046b64961e97e0b9eab4d33d02e694de2712f1c57)
(br 91
(br 157
(pk 6 21 0x2bd231d0d85daa21ca17766a390793d5a3e3ea5512090806466fc136f68320b3c27a6b9457715e3378ea044da38f70db96d92ffb5230ff5eacbfa1)
(br 162
(pk 7 29 0x7a0f294f4471302fdba5729df50e6f1a7d118b61e0f67c41731caec4cf91cfcd5eac799917f27c206dccb7864135a3683254a2efacd6c8e4670d935cc2834a75906f1abef8ca69970846d641e6bfe799d0b61b1cfcd476db94cb3e6f3e55f4ca8dcf1d7d70a332e7de72ef9667b88ae81)
(pk 9 33 0x25930d8888fb1f1385e7c059e61a56d3af569751c26d579be90c7310c4c3fc0ebc07be7f4a59c986cf484216a90ce440ebd418ac26e891f32896de0161b3f4249939462f230e87f3dff128f40313a7d3ce8a85dd89317b134a2fb1f0bad9abc7084ae48f0c1e06a4dfe9417dd01e8e28b289cde119421a650b9b4362b25f287a40c69d15f25847231aa2e6f1cd4475586c91e19239715ad87304cebc8be3cd7c799b11206a649e1aec9e7b3e0067ce60994c9e22db3be3a8f46878c2dcd032b84a7a650d46577f5c7246976b20f25206ae060814e06659f7fa6e46c32787b46b768307b509f0d82cd4b82675cdcb71c5770a06fc8173d7e48e0f389f27d5f6d89dcec381868234b72e460f2d93d7fc4730a2bd85c35ce05c369efe9a56162cf4259c8c7f20fd5d9769e73c9efad448d0299d34f9bc036165b6abea865c237e25e59cff313a32cf)))
(pk 7 32 0x2df576ac132fc94a20f8b62e47846e53292e7c6d747fc1c7f04b97117332fdf208db85ce66b50e567628439f3591aecde0bed5ce3fb85da216caec1f3795967fa5dd0894b61e5ff1c9b2b61a79e84d72ab1ceed24829193895237fd7c7df27dca6a91a8ca22247b858584d280e91a19da363fa8467139e923fa4bedb645be38e691a593d1909eec57f3)))))))))
(br 155
(br 70
(br 107
(pk 8 29 0x1343bcf89a7f40c79bd61674fb9a11f3a89abd02f94e13c88fdd6798967c4f9234935a6cf1592b4d2f4727d5aca4fb50767e84c7cd79c2cd299c65c3134ae1039f3bc4a8fc367d3e951a659f3a6a7d43abe75d455dca65ed0a1fc4c3bf39aea852f61357d477d7c4eb5427116f717d3e5ed4384ca6819f87ed44b8609e49c74e085dc4e56851fb0f9e73ce72b4209a19a773efed64f88ea139b4c4ee70767d4496c188bde6a56851fed8540ea1c4ebada64369d8ae7bdebd27a1583355fcaf964f943f3df4c64f0658a109788b857adb219a8d67fc7)
(br 113
(pk 3 2 0x27269cb07)
(br 86
(pk 6 24 0x72935294d7a6560c7a3f12f1e7c9ffa1fa5a872fe361e3276a34aae4434dacf9dca8ee8f738c6dee78fe4f41)
(br 112
(pk 6 21 0x351a4c6a2d06799f39888a0c9c5f4ceb9163d6c8fec3b9c5e479571d739dc363f41711d59ad94cbe8f606bd)
(br 119
(pk 9 30 0x6355ddcf96d889e4a6131c8be59c53932cf24d77350e2f61c984319985427372d2e48aa791123d8d126111f0aa0a1d6b08fd0e5995326fe05d8622fad44ebf86c740b5d62f61c036ce29ae133cb0e59cb349aebd393c02b994c7ec3139fcd700bae739f5fc5566bef9f259ef46a3aba0ab1a2c25d70776a39219b63921deeb8be939f23c272ae518e6463b7b1548b17bc3358d488fe2f2794f4c284a9163baa2709c102bae637172855dd8abd3a2f58ae5b4e3ac670db94eb35b6b50548f3aa6decf215678c9152f6dee173678b4e743b8adecf2d64f874fec96c8158a62de8da2f0c8d79fab89f63179afa67e35879c9abcc83aa6c3b8aaecd3ca65bdee82f73e7532a1d8a1d6b17c3be57644bf4cdab8967ed38989f2a15d750b4ec91fa2c6bb55edfc9fc30da2f2898c7ebd0985fd764a64758303)
(pk 9 36 0x1ade8e5aa98c961a8b8958f2447dc2e7b9ce66b2a3efb52584e842a44dee2bb0ee27759c0701ca73f862550ec84ac32a8f1ae2a7773df57aa1739eb3c1d35c1cc659c0ae58e4f53cc43565df45d5267317cac11ae0c13599af8a739fc6bb841cd6478f7c0aa12ce59b06679cc9e535ea2c72d3edb2a3a53113142af575b062ab0b2cd8a933997985ae8076a03b19383d934313c260e2ac1c38dacf8a686e160c447f22dcf2ceae3189fd735a08883a4ca6039ef93eaba4fef96733db21361dc75eb9c7f22c5e5d3f1dc5436991424ae56a1b71d32bd6f6db72df5b150a3d154c52f92e71ce75ac6b3f2982ad70c6b221281c55cb35821f9c36d48b60c86a12988f8fe599744e2211d5c4d2f41d30ab83b7b669ad8ac37d6a34c47d323f6b7a5d17a0c0cd719fa77f))))))
(br 159
(pk 5 18 0xc33c98ffcbdf60c86817289c0ef78da3d08d468cb9d03)
(br 75
(pk 9 36 0x27f0f5eee3b91628d23f9e40317d26e77771df7c0ee285629f70d75b25ac47808467d29fea630d2b9e7a3fcee95a9a6795d64e5d5e9c7a33fce47f8f472e5924bd99e94a303d9f6a6f3a8171258ae49931789cf20ee43a63df33da0cbd80611b5492f337be8bdcb616557248659b0ed90e913495089c76d8473e2a2aa05d172c57717f8f72584346b09bc92396c8bf5c34cf5463392c17393e40b6ac558493f313d73e3d072490cb38aea59b06e79a6ae3ba2c359f0238e994873e7a2a2a9893ed21a95990eb2f4a2188dce2757b186ad5cd36b1fdb27a79ff83dcd5ce42d57d33dc7af0f4d96b6b9786bafe25d378053557b65e6679e5ac0371dd11af1f3fcbcdea1dcb715eaeb34f9cc64e490f68c2f61b96bd2f6636901d167e0fcd6afef04497fcbaa3399ce56dc3b19)
(pk 9 37 0x17466b4afe3a991dda6bfb58d6551efbef8d7758744ea671d2c77636a05325662e978fe0d76b696345b23c63597d7423deaeb27f0c550f2d26b99174d6fe318d599273e53f57818bb4627cfcc673179663a4461c69e22aa85bcd32ba2eb56cb8ebd3199e228f15773b54307ed4f40e354a11c717702c366f26133c4e431dc860598b84cffa818063c6a1d8cca6d39a8bec36baf1a5161dc44c9776f5805b6f321b7b616d733dcb1e94df45502b50da29b4f241b0264b5887f43f9ed79aac92200da78694366f12475f542bd065ba47b96d72f3258c6bcfe7206d24b08f13c0e7ca8d20bf3ebd338dbd62a90d574c8f7df7d75b5519662f5fc940beeed75f0a251534db81d719f31afed955dcf5ebeebaeb22c7a4a075797b6fef0c6544ed91330b086550a74032f6e7b4ec56a8fc4ed751d3ebd25a8c8b55cd2395bb0e32ff))))
(br 90
(br 143
(pk 9 38 0x3585cadf4c4de0f1593cdfda17dcfe52bd1e3562b65b39d61c61fb4ac0e523a4a47b15a6ee5df2c3fbd186e78055e653794a85aaf56e4783c74a8ed6b6b989dc8f03b0e3fe48bbabfbcb7a306dae3a2add7295b6da65dd5dcb37bde44a335686df41ed535b746b2f859668fd8732b1f3356d5f0dbe87ed73bb9b3cd5b68323a8f2551386995d13b7e9f70ed65b91cde17c6d7447252fa0132b9e670b77911def3bf69571b7d6a96ca467622ae7e016a995f4a4ee2387ab5340be9a2396db3da7585f29d385617c16c4b6ad05f62db29f36cf2976d30ff0ed39bd5f0d629d023ed6a804e7cb2eccd1dd8ac3744fc676b222561b977a2b084197455a011b42e396ba57d37994758707b94ee56fc2fdacfcee0fb5c670ff6d46478edbf7362bebde9937ab57ae58065c08d363f256cf571db57b7630751fb3447311d4d72c0c3f094fd3c253fc928f5c86d530c7fcb12950fc02abb9a640f225ea3c4a99157707e9a61c8878ce805b61ff957a2a8572ebcbc3ba6c5f73d340b72d863c652bd1107e75767bfb5f42e012aa059bc538f88e368d5aced77af5b8aeccbf17c1)
(br 214
(pk 8 35 0x3b4816b7bcd4357584fc350b14de6ac96997d324c88ece67855114d4bbecc5bf9cb4082c2797dd173c4da07ece6496aab47e078fc6a99617714d744d5e58053c4df30fdccd3ef5987423c65f7e5f9f6d6d43e4cbfb058df191881e6223116a8233cb1526b76ba06491ca32e15084f11b999ed52fab3ef66ae5f873d8b8b5d7f64a8c8fed7d356b56adc6baa860bd570096c6736605d171bf56c107c007cf0d87c172d6ecd0d19d5a012d99472d535a84cf00efdca6f6b8f340afeaedeb72925ae93179bd93dae247932c6531be066a7702a5df55e542ae7ecc72c4dbf07c47c2a80c92b71cc8d5dc50276b196cd63cdacfc1fd5eb45dbfa8ce2e5804b6bf939f7b3029ddef40c8f64a5d5e0e20609d)
(br 151
(br 160
(pk 8 30 0x73c547977db62f72c5750afe1ac7a6a6575b0c17d75a64a92a6140c858236aec01de34090cee33ab4d1172c5d4a4a175f0338f06f981c3dae391399e3f9278eeb331618efa66a978b89a33ac2db291ee0763cc450697ec0fa11dc6a88cbc3642010af6820c9845f6e5bdd844b72b78cb7837e699f84f4615251133d32c351aef2453ef03d425d316a889df21afe4a0189d92771fb5)
(pk 9 32 0x798cf5bfd8016a9289aaedc5ddbb0dacb70cb5d8a2ed9ec3b8b41a0fd987e5af6fc521183d8b886af45704e52f1f836edc2d56bdf94cbfc52fd0cbf932a89bbfd38577fef519f61591ceead6aa85b3b1e491f8bd6e8215d2dfb4ec672c5f030357ad9afe3f73d21d87cb3ed2b671eec79ad6e2b0785e2e678eb09d86c3fdb15690f4cfb3ed366482317d9660f6daf4ef8f70bdc794ca396a847837ed99d149b6cee960413e99ad32a3218c6b3a06679ae484a1180f56b3df9cb9eb1797ed66f743008e5c0b5f547ef35ba8e320c6feec5e3f07b9aefd3cbf437bdf6d907c8859b4c2ffd84e5ea119efcfb2bb66d733c53ed3ec6c4f630bf9e27e4802d4a82657e34f2c573fec921530ff647110dd6fdd1712489e0402d55197ec65f9fbde40c0f965feceb70aad6827707))
(br 141
(pk 6 22 0x204cf1f942743f6f1540e04de9b72b06936b99e770773c4442d97bd192790286635ba531)
(br 159
(pk 6 25 0xe54ba79896c67378e89dc4554da656e1598dfa915f6afe012f2505ec754814312fbc624a9a290e0cb6700a6436db8181c15c5694ef7e81b98b75a63)
(br 87
(pk 4 8 0x30c3f9b112f629cc2fc08aebd77)
(br 107
(pk 9 24 0x9a7e2aa65c4b623b1e22db3987e7c968945aae20f64c087f2e1fb4d96713685de62bb961594435c5ac42656aa84a587f4563f4b90db6e58af5abd135cbbf87e69a06163b6543a858ad54ba645f72bb9f4e56b1d09e7534032942dfbde42deb2438a6bba1475b6dcb50bdec7af5985bc61e07ecbc5fb9b646710e3d5f28a85d1f0d2a668cfe6e239b11f8e59df0c2b02441786b9dd60325f2e111f8eb4cab40376b88ce9b3106b646724a4988ce5efb067cbeb0b57d660585d34d43291c30ecb892812b0d616c18bc67e512685ac16d8e1abef31d1530c8421d832899e3e4811671a5e33b06850f1b5abe5133d36e61197430c4c919a7f30fc37e64e0cfc626d21874ce4dcb9ab5862d7c5cb02d32c55e8ae9834ae397877f17f714d3cb0b4b8fec561a64449efabf0ec08afda5)
(pk 8 26 0x9a5d8bab24758214b1edc5f0c9f22232e046bd91ad680eb7f3135bcfcb717059edcfceff57ae2269664f79be9cdca3acae13f642e73668e4cf15cc6f34bb10ef192a6bf2c6884de6340c8601a15266c9b2d7328ebde9ee89aa7f0269cd9a669b5d3caa6c8553f37805bd6210877bcb26cdd89a2a99a7e9b5ef9758b78731806ee00b0c3f6b91bd1340b8565ddaec38179b0e2263379514199ccd15155d159cd74db0cae0b9bedc8197047618ebcda76db1f00b5c7e21731b4577698d76e55630ed690edb79804345789782e72c0aac90a1e62e26ffb))))))))
(br 85
(br 151
(pk 9 31 0x26bed021e3f925b2e8f917cb6b8e4cb2ccc3bb0fc47ed17b0ea13583e6272e32397c5ae747dada635a7a846bd9cf36a5bf68bb1cadcc756f4f3058d7ec7976abbf07f032ff55190b88bb48b099ab4ccf5de49030693c46d53288472f33ca07662fcc1b53c8fe45b4c44e5839b381d551a93dadbdcb767b64573f0426f07359885fccadf6d26aa189ffb0558199ed71d546d37970aec9e69747ddac92a31e4f13b4cc6819a82ff6d9354bc3c2fc9348aee8fb5c049f185ab4f9ac7fb1c871b54dea131178b3e4dfc2d1072fedc2a5e5ec644e99649a86b3be996490c3627354c26903b97da76d182eee1ad30b2cfb2dc26c903f6e1c4faf7ec9e1a6949b0d6e77355d86d32c9018099ad461e4b315a2fc81e2dd76135095bf1c61969a7e00b669adb61e8126adefcd576696cea10d6bea8d42bf6441f047769e58f72c96bd6db5c73f6c90dec81fef0a8553ed06c384d32d54fcb67ed7669819f6577f73)
(pk 7 26 0x27dcb2df55b31d40d466cfb48f6b888b7f623846015085efb731dd6e970291e17138e532a12988b66d66a6b96dcb3f96d8dbc9ed9cc48b2f32c02712db5bb40ed35ba8c8f35da8c5b34b7da04e6b386bcfc0d9e31a054245a8c27bbb58d76e0133c44e66a2bed17a486f2f2b206e6f35695))
(br 151
(pk 8 30 0x186d422b712bb8d20fd300eef0b7e3f73c361d422e8a7d299a022b6931134e53225b77bc4e7abb3594db0c2b6ec3b4e2a89dba4349aed32e7bde4cffb97da768fc1b23d19362b157affedcbf3f2ffdea36ea05cf5dbc8bd17bffeae08d53dc9129d14aa328ac2d90f108545cc40b1ee6a43088389d324701e149f691e6ec3612b6d7186c7f56d9288af04114fab5e99e7c832e8aed6e2708e562e21db4bd05d56423227502e12c5c8e3a805286d9622d0576a30d62ed3ae34c4613a2cefa64379a0ac476fda069e585951d42bdacd0dac2bb6b8b74a0e62277bc07f62b7d966990e319c340e35e9dc8e162b7f2b732daa59c863d747d46692ff25aebb2f)
(pk 9 35 0x9c611f69b6c2f69ec9585f621770d788f99e02ff8160fb0dac6b31c922bac8b1c89479c2fec7fe1af75481f7986ff5ebed0c3fdad3e941c2f2fc7ed29346472e89240243d718881fb4a00f4c8b25a7c4bae93135fe3a868dad757c0a1b21afc45ac72074795f762fdae494988bfd760521a7d295094fd763690ccb0d6c98f689236c8b111fdf90c54bd99e07232925fb5893da0585e6d4f815287e47d7625fbb72bc5eff272ddfe7f862adfee8f89c1e5b171f9467c69f781423f4755d854857fdb88be9e44b3a89fec853a0a8162dbc83eac6d028ce27ed02eff1f83c4e51117467c0afabb7782088d72c02dd12e0925268512a051e4d1f81c4ef7ade642f2646d18bf4ad45f951abb81c4e6b61c3abb66c5515b0efa2b17221de7f749fc331084bd32bb1b21fc8b5d7834354b3e2ab7404722b1fdb80eb7822b17b6402932df753e1daf28ba29930cfcd52cdda300323fef3d))))))
(br 141
(br 105
(br 119
(pk 0 0 0x0)
(br 124
(pk 9 32 0x5d33df52e33fec82548f6f59ce4db9d75b949ee5f6b162b8a69f6b028fc922499ff09ea65d11953179542a8f90aff7399fef135769fc31efe761c9824ad3e94738961a19ce42dd8bc86937fbecdc4c93435fe769f4172838ef831123f508ce973b57daa072525ccb6df647a8ee5e1c123fd387517a6897b8eb064f2d52551cdde707e8c79bb744421a2f96662fb69b140a15535184b942f9705ff6ba5d959663df4f5b15837db4c0a071737bc58ba9233cfda710ffc3f134487c092b04ec944c2f1ca0e6b22c7f51e6586a31f857fdf6d384c2bb64f14c079eb17b06e8bdf3e05f339d8c0f3cedb619500c73895209f9b066362c0a69cb9bc6f047f1f9740b8943248bc9ae5910a61359e376b332761b8298b2a59c8f2eaeb2790cdec362a8cc693112503b5)
(br 185
(pk 7 24 0x2197b4c934a36b3d2963079700cf8d4c9a223f1203ab28feb10cbc431533f0c43c5168a7ff80ec3c783d6b621acf4fe055789a850a9eb16152f51b8a05858157615623f60f9c9f81881a8958fdbd365d)
(br 112
(pk 8 25 0xea06219fc49b5157df6aaa6d390c2b6fda016a854dd87113d60c935985d676bd0360d8722d265d5b98828c4bc6b46bb0a8f608457599eff07d467922cbab73f1f64c745706444af810a8ea1874dc827e33f166d98c286f832beec5b956aa84a4572e925c4cf1bb063f4de77d90a0d1f90abb4d992ece85eb20474c538c408bf9eeb158dcc5033c8ee9cbb7694e6c8b3ecbbe71d2068c812a38cccd875c60640c162f0e17665461bcb9a90c1f264a917a0c813533da0e7c0f9ce375d51e0c5617e0ca0d466e70bbe9a926dc56a35d8a9e94635b7ff3b)
(pk 9 27 0x67a98c78b158be2a4db725076dd0cacb6119964a0fe7dcb176372a05322f6cf268389f4160c94237d6253c33e149ae598898928215318b9787a6e18c1c31acfec5124cf2798c251e098fcc486531fd8a4d526e96e740e32e5d8f1bb974605bfa9f616b73ee9cddbdcfab3a87278b7fb462ac597b34ee72f69b31732051b6a69e62d2481a31276314ed0c949b7398bf1b0b728cf62e65438764c9a21a7b4e4c9fc9bd313502e54fe198593c4a248f21b188f3154e075e254dbfd0211f62e9befb0c556e4d278387e2fa5cd39f7d3134c266e27fb47e7be3193379367462c1c7662c49278a188905978c4edc1dd321a8ca7f19daaf1d6ced3b41b95ce47adc0b3f926af698ec85e701c876e130fe06129a0fe7c532f8fee70bfa70dd6e9972f143f02f1649b6c8663f8eeb05cc44afa931ffb56e97134c5fe42662d7b519507f3e2a624fdb86df196e75ca4d1fd2e1fcca8ffc81a8ca6e74c98927f4434f15c33d6a00633f4ce74b8f7df4dec33d5bbfda8bc3abadceb707c926f2184d02c1bed1917be94b64dc6a9a1eb9cfe1bb10f608d654880e2ababb)))))
(br 95
(br 119
(pk 0 0 0x0)
(br 124
(br 143
(pk 7 24 0x9a3dc53ff33c25534f589b941722bd6caae7e2682b0b4dbcc14cba9bfcac769b6160318bd57288e970096cd63b3cb0b33c3e3673ffa07218a85a3e4f9d63a744ea0c93efc8a22306ef6e70856c86ff00f2c055d69b616790990c55cb254bb10cb4b9d8239)
(pk 9 35 0x16dce49ed3586abed56dadc1eac967f944fc4c32e76ef7264eac185657e919e8b160707c11009479b3ae50b924597447562c5703a56df6daed381ac6643b4cf6c10c54eb4971ad04eb6c45a76bb1742412689b56497081c5708cb7da22e88eac5e161fa5dfe0fa8e49c78456eed3ed6ca532942a854ba8eaf9da3f6aa85356e4962da8c457963fc82a259857e91ebb2eba20f21b135498542e52b09355f07c8626ff9ab16fa299fb55f2d9dc2075d6f372c44967c6272d04574fb1eafb1654fe47e224307cd4963ab4ed770bcc944c739f88e65292b249cb9f6161ff68ae14456ca971f94a84675d8ea1b7386abee882e963cf2ced49079d92b4d5af36215c06ae105ce6a355b2a0a9da7b7bbef857ec92225d21806ad799acc2c8fd35db105396135bb169f6d93496017d7d6770296c073a3f35631caac1e4ae8c815bdca2a1147e9496c2bea92cba15f9649669db118cb8881de64a6339))
(br 97
(br 175
(pk 8 27 0x9f560a2579f2594cf65a2d532d5ae7144e93ed60f9777df72cf685bb4b976db11f15c42d572bed7584ca6e733c3b4f3f0757295ef465837da9f1ee00d7a5b26948f7cf64fea9db769733dcb153d0ec3d95cf18ed4f218ae27cda8546e213cebedaaa8e874bb96ad7384ccb69f5903441a991a763aa386d03ed02d6e525ecedd38e52ebd3b4ae5e909a0dac8aa5c7a52d6518afc49b51cf187a27f40eeec039b151eb55c4bd96dcb77572a062f98fbd4b8bad34ae1a13cd27dce442bbb43d9f4a0b93e27f6ab13d96279ee4f9475576525d9e315914b976ed3f0ae15e7d2d5cc2cbb0f86caa814cf32d423daeb341a7b59112549)
(pk 8 25 0x97089d39736d55e372936ee1d197dac62f4f417164b1475be2c65e3c96136abea571175f2d3c65a68ea06a51d4d757fb0b5852e14eacab5cb5769c7b8120496499581baf169b31a5c765b2686da70f60a40d08752f1e72f5500a7b65bb4d6b7490cb4a72f1e2229c0816ec4d3178f2b8157118de5a506ab55916418c9b255342d5c755ebde5814763dca48e1de57d32bb43a7b9f0f43b13fa776b9c9a4b5d93cf4ed15eae5b0ec0c9f5db7b8ed4256e75b8855e223a36c626debec4a7b518db9f0ef163d9758f6ab877b4d65efa2745dbf631ece1b2f79ca43c77655c7bb70bda694b16bdd75303ff4fc56cb875c4ee4a523dca20df6bfc5757d58a67df55739))
(pk 8 26 0x410aceb545f3ca919a98752a8c361db70ec2933571e852750a2fa8cea29f2ce5f29571e8760912095805bd8f56e6b17d57a1da70cb3a1ddb16492e22b874ac97b58f1d41de2f96039163125574d0eab70a8e9d8fc638f7d0adeef43a394bea11e8e9df1e4a03e9d26b72d88876f43b75abc3d5215e087ed73e205c4e9c8570565776b88fc92ad3b5d69ee597b325be9c4b27d5a652e2bbeb6327d4bcc3e3aca23bb5b7b2d99e976d90d7a522b9f259bec2614f5094a9a32f3617043b5d603251e8b6bd88b1))))
(br 90
(br 113
(pk 3 4 0x8560dae3ffb)
(br 83
(pk 2 1 0xe511)
(br 185
(pk 3 4 0x157decc663ebd03)
(br 112
(pk 8 26 0x6e1bd68ad88b7858bd46637d1b64c9ff29b6569f8aee78c7e8966e0df131f874d15f3d96c576aae53bb06bad8bed1eda9faf4b30fe06c19ddc5352edb76b16746d9d0dd2d03810143707fe9e58b2cd9e760dcfe087e63ab85d60f10a6b50fcdd574162c268ded0f6473d158dccf2ce59aae2f5d0ec6b768641d70ec3d2ccf6ab951767b0be7f2ed0c3bfa02d19743d2ac393d832cc3dd3416b8bedc33ebc3d297d1b925025988c5eab9746b7662d71522134f459cbdcf5eaec570bd2444c6828f)
(pk 9 29 0x3b1ca4dae1ad392b5486a323c0ff74dc9462c0b814d9ece5d5c816795e865799e54bb3d14da6a1ca3e63176c70a4d97c9bbd1770b320af53616cb1aa1daab675db4c475d663359541d9ff3c3d9ca693726d431e2a7b0feaedeccf1ea4daa0794658f6fa4a3776806e52e93edc62c50d7a058bc79660fb4c7f5361dae00d75f48f5d90cfb3915220e58f3d9f6bac0b0273cfd6e0fe052e59b4ea35bb958361cec07b22d56e1776a8dcacb3d2bd1e73d8c54e83b72d85bb59ebb2d94b5494fb375192532434987e7db3c67f13e55a1fd3c67ebd62b9719e372ba4cbb27ace1eaeeae1e36b2860ba511565f3d115e8dca4edbb6a8af6cdb5b251af89dbcb3b6ae1fa58da97014ae7b2edf63dd31da7afb0f70d7a54bb496a30cf5f51e0dc75ab1b1053af69a4c94440362dab841f1c98d858ab5d5704d9baae7e2a3daf53532c5abc727ac3b06432e87a8f2cddc1555fee08bd03)))))
(pk 9 36 0x567bdbfec1f3ef967d9976e4f9b9f7464bc08e5c4a4920bdbef0b4c874fdef85699f1d19f6cf5b97626d43557aa760264f7bd426583ea361cf376693b770dd0c6272c1367befb2c0259c79c2c6aa546d71c9dda64356d5c306d2c32cd76fbe34c0aae2b9adcb2ce7f030e3ef22dae791c8396aa61ff0bad29e16f78d66daca84b6793b8c5676cab6a876a4f7f08b394c4d862b6b499ef2ce13b71ad199e72c064360cb3699a4f60c53d3ec51fd76b735949ecb3698d2036a90d8b70910e41cabf991e2dc729772a8d02c78aebd09a64369f0f78b3b03eae29e181c3d88760cb321957f33b8894b548fff13c132750769ca7cb117988453cf6abded7ab9da8639159d310291ec60c787d5c925b1b93ffc76533140cd2bb0295038dbc620fd8f3d85b06dee3181a5cd2763fb67219671bbcc8f112f))))
(br 146
(br 124
(br 155
(pk 9 29 0x2a0fedd8b0952e64e662c1ef202bfce8568ed393e3f60e6c3a82d3b8e796169b50e98d3ff5651eb8b31e97588905d69d1ff8aa7fd1e04772555c926790da749985cc8949265668edbb5c4b8b39a06147fadcee6f0b89d4cc4f2d71dc14cf00c7f6169b2e9fe553c1d15129fc9618579c3d0f528bba6851fa856e42b5d8313ddd6e73157d253b28d0c0e039389625aeb4d66833fe396162ca5ce6494a5b9d40933470aab0f416299396fa70847ac43971ce68162c3c48a6735bb4ec2cbdc9201b74c52fce0eb10ed4efed47fb8f8b15475364b618153d677cc4f973c640f42541b0c0e9abac883b3a5e3e889341ec44be392b850a817fac22507b514da63ac1b95020f50b8585b4e9b1d9320a226f18d848371b5c4813c7c904588cbc7078ce854c9cd02566aff1738e6a92bf93e7e0aab4c9cd0a0c90c7eff2faf0145349d782b03a6579aa8ee579941890e7062f1884a727f5603b4d0ac1804caba1d3f1340e9d8b80e952e4b8128f948634e8d4712fac81bad0a2f629cb87fe2988e2c29957d7fa4d8ac33fe0812a67ec3cf8765361a4823a69958ac34d916c3b0b69d9ae54c87297c72d)
(br 153
(pk 5 28 0xfcec0afac3a6536520f9664915dd85d5a32d2a7c5ec9464440ee3bcd0486ff6a91eaf)
(br 105
(pk 8 26 0x7e3a2ff0e8182f317b143ba0c4a9a3c633d021f2241c19a974495320c99832771c0e0ad32a69f1664609878124ccfbace7d0640aeb29a6950cfe73b0cf5d2050cd40e9385267fc5340953157b4d8324c14bb7adf1b0ed3a64e63f3507d7e15ba2624960e0a65a64f02b6405af2fcfcbac3e450afbe40a7ce6622a764d121d61d47605da071396dc70084774a1e8e4969c1782f3a4bc7b19887fcd465e39d87795ce4da3)
(br 154
(pk 5 18 0x1053e654b8059ae560de6bb63c4823c15bad8b67a3ad8640d18a5f4729a2f)
(br 160
(pk 8 33 0x115b844edfb0d5d8883c24034d0688ee86eae3a17d2c791d2b2791e7a26fd0ea23e2cbb5f6758cb972a3f1e4822feebb5880f0a18dbdd616f572b460f6dc3f3922d0a3a90df6a34b83276aeb4e760e9586ddac5873e3164414a317d0ac36da0cb25195084b34755fa4e0483320289f2afa851f815025b9e892e8ebfe5b8579da862420f0d9585c7e8162d83af0c77436ed1d1d66f2503abc194902fb74c4a557b75d61e79ca4c56c752ae46fc8611c34a8940437df8ecce0565287190c54340262743b0a02e9ac30f1b6df9f8e87198cd87e1fa53ac21dfc08456e3b4607a051e992648f0bf7ffe6cd78153b579d9f2f)
(pk 9 35 0x104af2a970aadb4d764d4f8e4812888530ab1fc45aa6f6f71cb0b2191ead159ceb7fb465aa4fbf144ec13f494222e0bd0978c7572be9442ea3ad8133d629d33a76bbe0ed5a8da74c9df56bfd190bae8569626f695461c56fc76c2eecd373828765f8951c8f17cad4a4f5ff9750205492aefb0e8902a0996ff125df2d8789607cf868ebb5ca23ed3a4c3d6992688b20d8f364f7af1fe76d42f712a3893025d39eae2dcfcbb113476d963e055bbed4647b1e5b19c94bc8265b1e3962c5e7a26c2a8e8be5e9adea12b0bb7734750d86b1ec5f3a7c2ff29ce96810bc889706fd2e532fcaba9892fc5662fbe3dcee4f28311f0797945f504a4fe29b0efa56cf2eca6e896cad2473df87c1dd5ce449a32fc73d5fec9c3a12c36bb1e991107c72c596d3e1ac9518bcf4bfbac620a028f41f5fb5ebc26448155e9f3d2e9bc720fafda85676b756916d713967278533d6225ab8a7e6177d4643b04991ed1907ec0cd7afccd2fff3f))))))
(br 109
(br 105
(pk 8 28 0x8224247f76923a3fa40c1729a741a1ce67669ce89e8b2e825064c4b8b04cf82a9a3b7589f5f04beb4324c83a62634e46c19df00c9847e2f5187ace6d5585b4e0f814ba44a32ee289a48e147f117685477467d7a7316c1d0e27dd6c5b7088456ed58f399389a3b070763f8896e55334648d34c50762d3e4f4285bc8c3fc1178a9d899a612d649a3f916932e91e2a86baf0e2505f6f0546cd2694d2e491fa15db862dd241d09b0b22f0e2a732e89cd3225e137e26adc34d3f690c739f72abe29e297b314778b0058b3a21be898a34ce2a7d75abe4d49b0c7f23c270e62cfbe13c8ce929118b12fc62f7c8a987ace6c3b0b50ec32a0b1c2e11dee3b04c1d8624dcd438a7e64361950a8950dba11e86232e25c325c7796470439b55b72f7c55bdc24c307bf3d)
(br 95
(pk 9 26 0x175beb6783d572ea8ccd5da3a3181bacce376910b4fc387acdd4ab555fcd3c2cd3e51a77fbd6415b413a394bb551fafeaba15759aa476ea3975e0cc3a04146227aeb820f90df58f24aff5e2defcf42a61e46442cee2c7f2c2d6e239343640b9a216e536726bef6afed5665ddbd8bf62d540ac917bded9a5f175c2e9c85154086c8b2b61c99c2c740a40eb240b98557b31e2a9a41b7a307509e96052a5f12f1e69dfcd33f1d2aebfa7d8b5d6d55dc77313d355519dc9d6e3bf1c892efb69b1e433b9249f1d6ae3b18e45a4c1a4b19ddaf8e64119f7c69c657f75ca31ff1c08254f21a5d5f04229f3b9d20e4882aeaec1afe1dc584e36491f0b322852f64c2017c6937d4cb7513d0c813b22e47ac89e91a08d592c7afe495d644afe2d2e777d693a466246edfacc451f113a9f17edc34e4648c9276434f2af92251d79b1eedc18c5f264dfc995b18d7a68a3e69e4adde6624d3d53)
(pk 9 34 0x18583a7b256c8e47b97ab43dc15d69771d8a535bafe1383dd2a075971c92d92698b0d8a45cac92e996393249d3c3ddb8d35b97caa88e655d69357a8f8531ec8b4e59d6e1dd3c1455709166789cea5e464643d975074eaea1c2653e461daf4bb0b29c287b48d2efaceed75b8987b34c4d0c1573f62959248b8afe4a3bc113c06af5d6a1d0a972184e46730710488f1b19aeb428be3a45a4db2c502bcc7211530ff6e57838771eed1fa5c86ab87b1359855c8b0d6eed2557dcc0ec509b8f7e316071eccf6164f62aea092be8baad32f8dc73b00075ebf22e6d7728e5da3a851d90c4e134b9794d7f71cb341fb1280353313f9649ae74d38f672c36832f625432ce2734c1d8f616f32b769e7577db503991be919b71545e491ee432f68f2bf7ec78f605351dbe32e891e69130d2311578ec7f63c86b312bec76bf412ea872f907b52e08a7c96d722c224b7e934c8161b735d6c941329ad5c55c89754c73132a17877231b50a135baaf463d)))
(br 97
(br 155
(br 154
(pk 7 16 0xce2eaf49711ecfb8a25c598b1c9f8961926f95d108f3e4fb28671d69faf8bbbb293f422ab4e058cee2991151924ba3ab1274f9aeee12b71cbe935463392447259890dbc25e50997)
(br 172
(pk 7 19 0x6b87f1367f6940ce83ab0b109c88aa9e9a2255ee51cba22a34281c9f9264890acc53f9c7f1162510acb5d922a12654bb3587022684ccb51c7e17fa1d98d1519d21b4c4a543be70ecb9680ecdd1c443656d2f8c020f4d10d73e2c56aba5cdec59a5aee8fee86294438c5c62de2eac91f805e675badb4bdc36abcf8d26f7d094fa5dcf7f)
(pk 9 25 0x315474083c7e3694c3600cc5343a721bc6f3f0052b1f046ca1b4d4b85ce5c50e88f2b13b15592f71647205ce9954188b0c16508e92d2e62afbfcf8c4cd2ffd062393f87f05b30cdb674087714ea7d62b2c55c7e1faeb1532d21a810988a8c9b27c909a63f403298771593ce17ce764b5c9fabb0b21876bc65a534c1534629f3d0173a0a058f5b38774ce64ca068c539f629da78c45317c3f573e4fa589f397d4b9d02f9cd1c1eb09247ba8dcf920be72cb5b89e6f313d126bcc93c6242b3963e0f0d85d325a0b91e777080a479dda65b8760587919a88765c81d71553227ce6f302cca3962e126447daee75121a5e6c4b9d1b167205890c2e9f1ea5cde2887fd0acfe261d0efd2503ae69737fd0bbf939d32db6043f899f19288303d0e28ff55e2413920795d08942e1b1bf9eae1a49eaf1df173a2b0f61b254292541d7d02b4d75cda7dd11702c4e1a09892a27ece3bf388b14ba7342854153a85c2899f95289c4a340b39e1405a79cbb3974be4d9689f2fdfc7f8b)))
(br 143
(pk 8 37 0xe87b313f843b5c96b763ce81cf930eed341bc57444f9f09bdaac4d2b078b81f369ce8f0b4e723d8df8ae85921fb9c9ff42d57cb85be60291e7709aeca85a15ed008dabb64be92d29da4f32d2ebf2f8624f254b9fb84cb16b5c535d9dafc65e4971951205c8f1d622d3383b95a6b940fe18be12b0b16f0248f57ca868a67ebf367c5428be6fc5812298795afd8f86b1632cf9f8a8cefa6952312dc54752ec7fd1f7b5289b462fbcc9652220b0fdda4a9732c21d2c7188bb06c92b79b0b348cf5727c264d61b1edb5574bba2a11fb55126747e4373adcefaeb7c62261aff06a311cb45bb9c1f05aae6f4cb249abb28327a8cef0a2ecfdf49e5662d2afd571b3f6ba20562c912310fc061d81b48a33aa5cc07b14281ccb37abe67b15923db5cb7c7)
(br 151
(pk 8 27 0x12da425ae728b884669ec718f734c550b935960d8de72216225a538bed3c393294f9c13758243e7e04cf9378b7392d859a40b12d4f98a958ce0940cacbb4294935945d8550b4de67ee11444cd8d3f7c73b134a50279d3c638cc1eda76d04827ed46470e57612851b53ed5412bb85812c6eb1a44e1c61b9a297387e2412ad860fa98129e541707c1fb45342c087e1bd88905da6974f8ffec638f62c0e561e3b58b5623b2426948969bb5c24b0996e0b19e2e81b0da44adb6848517c6d63c671d4347ebf296217c0b51a78bb29649dd8b39e7090b56243e2b2685c670d1d403290f20611ddd6ec320668fa8cab98e72ec4b1519aeb3cd4cbb963a42c21d836987ff6173b59697649a462940f7f)
(pk 9 30 0xfb3792843aeb6b94b4d8362cace8f989bc127b3352825bb3e5060fabc56f6828ad5d4df1c964f9082789f8a22e1cfd0cfc581ccb0bb4e4b0d1fd8ac97d37b1e0934929d8e5c7970f662fa2b4fe7c0b2571c7f61f98d231fa07568b712758d128300c2e26ab79d082b4d0610874c9f8bf3631c3258c7889902d8fd158842ec59118f99bac590ca5c472232e4ba5e707b2ec4f1edf5588b160d92c5a5c63c45a24e71732c3d9bc5ae51132c1e750c4ed28c5c5b6b350ac7856065307ebc3d95e554976ba072ecbacc5b72ea04e8aafe2fb0d92d22bd863b62137e5fd763df1cc7a153d362b68164c21b50ea15fcbdb67710ef4192add8888b57e5de18b7ae0773ac45f27afd0371ebcfe2b5d0e8387f1115db96f7f0f6bae38be17618ab4b253470892ea06c90fe1c6bb038f7df7d759297625485ccb1c9760a4f16cacb4bb0f85ae7295fd781fc305d7e5f03e4b8b2bc3b6930cb4260469e38d265b755ac5b2427c44d25d73f048567f61826eda457cec92bd3c12af3a83c56122318f3bfa25658813b32c6d0d9b3d7b75dac42b08b176a79490d426904f167b30c5a7717c25ae3bbf7349))))
(br 105
(pk 9 28 0x1b2d325283364063fdb89cba62ca87ea48604cfb9825245e0904f38aeea8e6787a1cc4c1149fb0e25e70ff4cb769364bc8644e7374d92f159b4121abe67a8fda0a9cc25e1cbda58e23f3661cf43c686afdd9368858382ac3b65bdfeb4b1d196b2a0c43d325d360310c3e01f59ca423e552e755f699297b95f3f81edc2a075d07a4b76c38060fa7c8898a1edf8e0fe6c3d3b01c25cdc25d249489e56059485cb749508ec752ed8457ba26c0f8760c7bb48459eaf90d3426a79596733da6249570b592e90ce72521a5f0f260ae1d8cc9ec1849163b03b1e6918e134b9ce04e39047f364124fb5cc825e7e4c1864d20ba50bd24a1c7ac4486816b23a89a415636559e926549bf3167a0c8120c9b112a4d279c3f17f1232cfc3159489d6e260f91e5d6e9df1fb162292111b26d9450e0333874ea25c187f6786a041321f112e184587ac84a5fceaf93608fa6edc0e3face436cb7b93c4fc189c132234b3c67e18779ce761c0c114b640e5d71f3188b39f8bd041ef36c93c0e4a339e903c7c5)
(br 160
(br 161
(pk 8 26 0xa9dd3cbe07525229a776e8f656976b2f2458756689cc48b19c343ba51d8f4c486c197c219fd969c26bbb64676eb34751ec97670f64d931592916d3a5cc4773a3386a841f812dcf37589a1d28fb7ac6781818673ec0f3da6b75a7252b6c9754226becac7b69cc4fe6c6c92aecfcc2c8a6cee2e9513f6750a7f0c563aa5bde3ef26f5d610623a919a698b1e17acce32ada4e369c3792734cdc790220c559254d238d34a63b26eadb5c880cb7534c42f599c6c78ce4e36f6d39e318cd36dc107439a64e33a26c0c22796da313aee50ed76dadec1f62ca4750363361b4fbd61aa87b75aed9374fcac174a9a1ecf18570c0ace3e65846d71fb4c7adeb7d6eb6542cac2f9ac5b4e63362b5becfce008eb6713)
(pk 9 30 0x27c3ee7d344bddba097d85ca95f19cbf052e4a11f3fda1a3ce19db031dcf2171f9e8965b63daaf382a741ea16ec0b10cf124a911ec4957b5d75b16deb585a645b4e93121ef1e4d9f854f50300b673a8623da48baa5dc2b0a8cd8379b4c7f27ac923c7e261d601f791243ca916ce971fadc63bb53ea41ad92b4d1347b5d05ce7623d00b6702dda562c8376e31812e8373e0ba6b1e2cc8115a6f3bb413920ba7b7b125884d1762d4878a4feae3109e544e1a11edc13ae930abbb4e7d2aa067d1382092dd8d5d9a09f681bbbce0d9216cd1ee3dabef37db8494acd9daa4abae892d91d6f370ac2177d064a4ba1e0aa229b564b4d09296047d0c9d104acb826dd3f1e612952edd76b55049e131f9e957c7b2c4ab715f47ccf4f0c23a88e598ba885616ab258661a069f4b5700c74796255c3e13509ba791d60c84d923f3bc11e49a0ca92df6417c543aedb7123daeb23c12ee2ab0c4f81a498b317065c772dccdab8eadee43008f6f2c34fb5592668ea33b5496970d508e98c0d744d6ea7d5f19daa1af34bb1f04dde0482492be82942a13570ee75520643e016472562290c6dd247af340aeb3a1e8a89e5f1a01d2684771d099f4b9169))
(br 165
(pk 9 32 0x157254bb55f4ed1ece92d5f69bec752f623ee10c4afb475a6e161a6b5d92d234b2ae85ef6e1916e9ab61ac59cfc4e33e0942ed76f4d6ceabbe87d69b36d56266a939f1673ad910b3bf1334743237cf89426a59bd934e3aac6f2b6930ee27c89b6ed38f33ec78325b1d4550dc32f0e8bcd2a3303d1c4f34e0eb3534bd99ec5259279d3f362703c0c668460f7d1d5425262567763c7761dae6f2b3a61eceabb15a72f0da5c3a9255c32c592f1980f1f6b0d6e1aaba694b163d979240f758565852989262a92b34e83edeb18ed9d3e52facbcd3021ed5e277d99e4b7107c2fabaedae07220a488320f97b95bab7259252eabb16728eb9b03c11a493c70f61e66eae265da6c5f07dc5e6252922db20c81c1f17c9ec1dbbe99669d041f5625879c5d5db24d5deb9767b8927b1a7ecb70f7056cfbe70278ba332096c9bc7578e8d5f4c4874941fcbdf1ded08cb62b4b07a8ed5110b92a7c2645b10380fb14f4b8fe71e693d)
(br 154
(pk 4 4 0x933eee5306dc7a5d)
(br 175
(pk 9 34 0xac2956d9dacc1078a74ddd486772dd575d3ce845ba4aeb2aed3c0c5704a48613ed3ed29051e3b93d6b7f4479363a92248988fc2cabaebeb4d8fbb2ec7949af1ba5f11cca478ea1a67928ce1a67535344bdd5f0955dba1a44ab8179dc3b55420f02c1f21888472fa6b1423eeb0c156a884a5a78f7d8f19d5d6aba8716d218aa9a2ed1d535ba95963e55c1626d7de44d17b0de61a960477041995b233b5550b63c6d2cc7511c0a8babbbe8ce3c65e7de2743b4255c88f3aa17c1623ca52a69c40b5ee6f7af8c7ccad546d2cd340b57c677fc88e185aac78ebbb362ec5997b140bed2321d2f57cb6f25db3c24ed4a17ef1bedb82f55cc365dd40ceec52f70e329256c824bb97b7be74361214d5d5874ca9c66e86cce2ed7cab8d0ee9c7754dd9cb6769e4a5bdf338c9c633868e9dc96079457bc834ace96fbd96e5c4a1258646052ce51ed262f96c674d1769dd870d12c12923a9dd1906f94593edcb5e24ad9363fb289634228f3ecbf74499dd2fe936a4bdcfa3a793752d86a10237d911706f684733b96060f39ce159dcd6399eab213ced641294faf22709aafda4b3d)
(pk 6 25 0x94ef04a52b16554832e0fb640b691a6eb08f3b4e1a24dba065640cb2154d3a3dae22b9f15f9256b083ecb20fd1fc9e84b9549c798f81)))))))))
(br 105
(br 111
(br 109
(pk 8 22 0x3b52a8ecd1d0097b63d5f1d4364b7284a7e82ed1d55f7281f3a412a531a7de580e530dc95da9181db2822f618bf6ef8f140dc561694a3f692c02e518d47cb2f9068cc2fa080d438578b25a087c6ee9ce98b2a072098ffac38a916a1fe31328cf8fb41b0454fe258dc099d1d55f7d1fba2e115318d2501d86ed32cb3708bc943df2a631772efcdd72f8e0f7ed63c61de40e72e1a15c22a2f82e95bdc7fbf50a690442b19f9a712745232b00cbafcb7a1c4e353a29b590fe5f1e4b9af2c9a352a355fa5cb32525d8c54277b8a67f1da792525bea15862fb7128e31e4e96f231fc976a7d17944a96e8b739f)
(pk 8 29 0x739b82e61a644e09e2b6776fd05f91828de9a70a794670a789fd11ee9700c49da4a1229cf8c70bf43b55f58df231dc58fe12f446e0bf0ba61bf086ff47f4d98b8662da772cc87f4d108f7377c6d31fc37dee7f9745a0d360198d6172967269380a9e2dca65f26892668c61a6b17ce7e385378ed43f396c859cb7fbf830261f1bcdfe8acfe9eb0ff9c3fdee37884ad2859cfda8ac5c0edb9fb6c2e632ccb3ac23fa6c9c569e2cfc22dd36e13f09b7b8adbc85970e5fcb8e0f7e16e0e2f18c6307b08dc139b0dd77c23fa5efcbf018fb836f40c371ff9ca2055184a670e7d13c495))
(br 91
(pk 8 31 0xe8730edb84c506f38b2f64d312dc6b3326431d65eec3b1ee3832e58dfe988e9fc6ade27bfc4927ce81a50edc63b6dca60f0a3c29e31e4ae393feaf60981df5e4e1b8c51f7fadd8707b967f0c57b3b3e1719ffde5ec312676cffd2b5c6c39b02e21ff2239dd8971792ffb842f838fe79c11fff73e1df85f9ff9c731dff3fd8b079bc48941d03391bd81c21b712cc94c4323e4f938dbb7c3ff08dce2f37a0704e562c0273268eb0e4fa08fe6f0ea9dbb9d034d93c445be1b9efc268f)
(pk 9 28 0x7fdf9bd2e819fee685498fa5f1cc8500f0ea1d8a269ee23efbfe00d88fe0f01e6df5873077d2ce5102ee67e0500b0b72a6c1f8611ff7dbc3f027ffbf0f83df5262f8147f5d944dfef30d3c1fb993c8882e7231cc0ec2c450cc37f9b843ff164d2e38fe4f48d36376183c4784d38c4bf349f9b86df323c2efa1ee9a7d1fb985f1b86ed27f0dc86fe41d3721e160fd5d087795c73b46e6a9f84b8e1e9737b29b142197e15cae3935367f2c2c36829a647c1c5f8392c0a5ed8b1fde6fb90609b785ef9d91b517c9a565078328b0b5d8eac2624f30c05e9a3c6f372fc6a5ffa27f6df41437e10936923c0ad4fe095f910be731d62b30b67384dd7e62c38e4447f43123798e996630a4284e1df4720906412c3437372b147f1104ce662b08dcb39551b4add1bf1a62e05354dff3fc9bc7049ab8ebb278fec5991f4be056988b0e4f4103d180e69dfa65da2fffd358723c449ea317dc724e6fde9432d3c1f378b3ffb8e09b844e0f373fc8a460bb10ed850d13b1ea1efc854307cde9711097fd3ee6e1c34d978352fb0c0af7a500a9a86970be7ac93179b983271bc6e0e21ec87e1fe7b7)))
(br 95
(br 124
(pk 9 34 0x6275a87eb73e1fa96f6071ae5b008c761623b94f2dee7ce7d10eb2c751c923e38cb38ee8a6994b7856a1aafb95367f838e6751aa7aed458f3789f4d95e5b248f1c856fc7d6338e0e1a0f23d8f1c9bd37610d53e07513a0a32339b1ee5b278585a6ca63923f4c0e80c8c365cfa9737b1e9f5b1cdc723d88db314bb0ebd1ca6edcb67e0b86b550a6f72c02a3a7ca6e563cc63a988cd6d955bf1cca3a5b9fa94a4f8e93f234d803c7298fe089a5b85f3f1d4726f3b9e4a57ac3b1682734da52defdcb11e706bdff39f8c59506db88b75421b72dcc2a1e974fd5ce11c8147500c1f398754c96e392586ba2253dcde7f2e6d90ecb814970f04e0950e69ae5d5c4c84d4ca5b6d39376ed961c0313c3e1cff9f8029f89934e5cdb0b154ce3c2ab700db2974db0ec799e520f96f8e7f9ac8e9958b03945f41edb37a98a88f98f0de5a08964673299f3b)
(br 109
(pk 8 27 0xfcc4b77376b8e39829c5f2d3f7ad34990dc27735d5dacd7327d347332ce9da3b6e54a1d8c2a4bb9df85fd389a72265ab12641592943999e5447c0ac91fa2cd38db2ae6e5a587ebf76a7daac2dcb11f64a144e13b109d6fa718b2a0ea33b54c7362c7ee550804750da5d0a39c8dcbbd01ce68bab87432d2b98fe09a714765b1e943fe50fce43fa1c3ad5f72d3ea1e46c2c634f9d39932534d0e63b6e9925957e59514c63e8a6609aab0b269d49f72d6e7d4de398b5bb96537c6db71df53e3a4ded3b)
(pk 9 29 0x734a1af3ebbb77d5e934cb3f0fc3c6598c8c6ba57d0293fb45daf4cbb7d331e62e598f12ddfd4b99625d96e8e2c255eb9a9246bb4b2a08c730998fd7286d7194896ecea298bf925b87e13796246e5e99f83f244f1b34f1697799776e6f2b094fd4b18d53f0faf4c94fd373bcd2ee5bb576433e4acde0f99e0594967620705d92e66498e165d98bf91292339a7ddbc2543fc1d5c13d4d8b5bb9c3a9f9b5d62682af54663c1b8b2f98ffa7e6f0164d37a7e46246c5a52a55cde52970adeaec31e954e7c533aa3e58956132c0b378ea8df7b4668ee745f2a3f4fbb50ae6762b3139839b19f3a1508ecb1d4e1970d1f98d3e15e72dfa231d844d626a943f0f0e694b6398a92b258b87b479b19881673008a9bc6a86cfce66f154d291cd3edb729bf1629561a9ff69aa622a1e2bc18a65eae175a7dd1008ce95aa1abd524f878427ee70af68e79607e9f9b739dd8d7a730f2533e9b6255f0e3b4973672e581df96e2b044f823a88bba23dd2eb092d46c3a65aa45adcb722bb37b248f294ac7837b23838e65a99b0a4f5d849f05314a47b24f2a325b4ec38548917cb0ed6cf3ed3241c7283c7)))
(br 109
(pk 0 0 0x0)
(br 90
(br 124
(pk 8 28 0x25179fa8475c36e9b1d4021b0ea2f0baae522717efd867bd76394b3f0ea0e7bc8e7bc6a84f787a6b0b2dc142f9294a5de732729354cab8396ddf9455f1d611a54b89ce6056232c7259bdee61a0521b0e118bd34370f134ed423ac1962d2ee52a16e355f7347856084c9f9d90e8c398deaf9217928dc6d9f85e371675542338eb5c4e07150e88c474d0fc6c8f00b1697416300ad4c47d6a5536c3aaec917c8c63247ca1bcb30c55bd8aac563ec5989bc1ec926eed8594c0af791)
(br 112
(pk 8 27 0xe88d5d66247a0834ee0143c94fed47252554201ca9d0556a171d652d9039667e0be1d954c5a9ec99c387b47b4d7a9aa3128edda823f5da5e0672d38c6ba709a55279bd46bd4140c54869331e5056f48f76b06fa273b87faf69d05763f2f25c99ddab8e887e9a918a9d9ddb647b18294d6f58e41efa6f178feab947c9c6373b1509635bae61ff0e2b827776df83e9d99e7e17eae91976c4baceb51791e7906ee0f5561cfcc447c542b2613cfcbc3d602c96db39d5c8fbf0ff476e5b97e4a372aea6da59f9df42a4cee2fedcfe17ebb07d8311f27db9fa4cef21c6339b06430fd6ee576dfe996e5e37bdf99e6a9639cc321dc0cb79191e3d8ef5e42cc9ca4de5cd976413f91)
(br 94
(pk 5 13 0x6e97944ad8a773f6255426f1ed9357038eb5c15128feaf7ec91ed5f36c2ca605)
(br 88
(pk 7 20 0xe9cd2c0eae6559a95422feae7e08fb46247264f615f4bbf60c0b5ebdf6f597e7e1190c1f28f95791a85daeea23eb84b63128fdf6fdda2394c5e761e52f0e4d10bd2c6739bb5423a392194c0a0723c47c95eb67128d30f034d)
(pk 9 29 0x61adcb712cb0db97aae25b065f313b4dc4b2b526c988ebf433867c3311b30d6c9b25d199f85f058b3b43b66c75391bd2a6b4e82e612cc67e17e1ece6b8ac6f6e679d09694745e0f412a1547961cd98daec542f2c319897c8e011cdb5f0ce67e2a67895885b9f9890cde9a678aa0b676da91861bdb8aa9a3a994c463b6c476ceddab947c1566a6d8f8ed8b08fcb2ab0ca3e6aad7b7412f96e9c65be9eeb3b4966d8390c96fb667a69f2fa6226a596eb62af6e367e013b4760733c54ac026f1bf2cd75b91c63a762d041f8ec5e9a6f00b96770e3b42300cd9499400f0cc4cf5199f8c6476ce61f28ea823b5f072dafda3b1e31590e625f1b878c160cb7ac2b43841995bd85f0a0165f218dd8cd73a9a012a8c761938d8a268dd2f9fa4ce6d735c3fb1c285fe56aa5d64e678a4a91e23ceb16dc68c45f2dd0a4f48c4d36cfc96e5a5d8d5c4b8587b61a98c495cb7d62c75493275029369962c9e91adc742e29bf961667be8cb0560cec0194df5a7028cbb7d73987376fd61956a0d72f4d1fc54bacbec56165d8aa985589546aa3e5d6c18fec2c0a822f4e361a6c6599bd)))))
(br 181
(pk 0 0 0x0)
(br 86
(pk 7 26 0xab934c639139892c6efa729f90c85bd385dc4aab9512910cf9a82005a9d0fee62f73c2831574d19674ac548f89d0494df7e141d851ebb02b847b4f0693f9311523f7e3fbe89c0abb18a3cde9770b7adaa8be3dacc3ecda5d8362cde374a1a82ed1c8e83e6bdf99ebb1573c73599571bb65da59b9ebf0d33c1f5d9f9da654613)
(br 65
(pk 6 17 0x4e32aee2bcedf5bcc6b0f3cc4d21aa364b548f918f60b82723ab8bfabaec26971d9f8d72f51b0b02bde9181d574b84c6baae9e6f1d5083e8213d50791)
(br 155
(pk 9 32 0xc6679e5873283cacfcffd23c7b8aae580b3b15c28a23b99017aa28bee192c7e1b378dc4d964cb6ce2a8f75193e4b26c9b9f4781486a30db9654171fa8e144d9f9b9d18897264d9ef94c50fe7c4c3f1ef4ec907e9f378da10ea21952fd1c74bd10fcf72591ec9d76ad91c81d9f9cce3f0cf8e5f59247b64df4202b5d43b061b72d71876373f079164b21b848f39be8e65c27648397937592dab9587325ca633e0103a79cd8322c63e13df4213899867b218d4ec0fdae3b1bb5009cd0366b164f9b37b48df464d955c6b08e6ae6ab25f4de3930c3c267323d3e3aaf2200a76a2071399ea337be8e4e5a7c4c44e3bdec3253188b55611f9aa16bc86d92be5cc592abf3c7bcdc6d9cc2a9b9d4de65b0ec94d35c8855a4ab9c9ef9f0ab10ff95b2344fcda06230470d790d46637bd8334b24ab9fc8f112f)
(pk 8 38 0x1ef1563d92391791e25a64f2cd5eb671b46a175fbb528ee6b86a319a569557238d4682ebfad52af44e1a3d9a472c95fa8f840d295094a9adf9541fdf9782a951ec3a687fcf1cf2f4db0ec2c69075181455ef223525038aa436b89dcf23cc57e235e04f7e76f7a4dcf23c34444b5d64afa55b617eebba938c75b0e45a8da731769d410288ed38ba8fe3686aed71ba22703a89bc81f683ed36dadec86853c88b548b585863f3df576c8ed6a76c912b48d73f1a592948f1d03e544bf6fc3f25af73c3a2a5e5fc19f))))))))))))))),
(br 102
(br 124
(br 111
(br 141
(pk 7 21 0xbb094d83ca6e55cb96925b269452161199637a396690e0507bec7ec652d9ab96b9487fa02bec0e2bbb1a18cd16619f158c730bec5c458ae8e9f2c80a6ea1bfc92e5978c45e22fe924a39ba438ae2dcfc1034ca31431fe1d5ae70698e21cd974eee522d8fb974626c5eca2d6611649956cd28e080a03146ca6f3e5d2825172cd58f89d9bbd975f5b955a125bf5)
(pk 9 29 0x6235470383ebf8e5c22716b67288570f0ea90ecf84b94990639069845d9970a7d7e5e2730e7e2d6981c24841d72d426593f0720d6c53722e8fd585ea3ad27fe83532fa0f1f848b45502956d4fb52bcb961d5a0a485e5195e4183684a20f9e492e5016b4572db96d30b41d05f5161dca49a2a4269b7c2117846598b493c23f414a07ae8c27d47d5fcfb0406368e4add1f07944218d10d4884fbcb3efa9295b12fefe401b5208916afc56ba7d0df018d2950b353edf8ae4a7e18d78d55a485d44d6f8de2dbf006ba5faf610acea333157ed9059a6bb0f87ef52e86d19046fb78845a0f50a914183e52ac62925e2b1681fff062b1055a91b44fcdfd1f9296cafcc221969f4ac7e7702d195e52a313996fa74fbe70b7964fa2ca39479b2b7d709169f747c0e3f73803f5ad37))
(br 139
(pk 7 31 0x315762764184fa6c386e553d6a31ffdbeb2b00732931b8689c0aadf533db24d153194ce19f27de59a0f0aa650a532e298215698fe432f0c54789cdea38f7698da506c3ab43753eaa17610dfa3e06dd9f854863072e3f018dddebc47a4c9b854a0dc4e47ab4fe5875790dd22aa31cfa81efc1f3d49a05ba434575c9b51ae93e0f5a949928e4a0df6a3157d2683e79126ae7)
(pk 9 34 0x3f20b5ffc3f63dd5a542a55378144e1eb141817cd7f8a791d2d9c336633854cc3d0b0f59dda75e0f8e7833efec12bd59042ce0a4cb3814e7c2d35d95a8583e1eb60d7e0320a9c19ff65705765d89765c5318a54dfe4c26f3b816bc62fa8570e05731cd166e5d05e31ae6533ba5ebd92fa0acaaa6ed5a2f29cbac42bc95fefb4ca9f53f08425af17ab504b65d46e924115e42fb7312069551935cb0bfc7c767df1a6c9a5c878aee588266993e65d4906541f27ffc9ae586d1c1582572e65a90aa568b2b4ac8e0dccb56b24a9f65a07ab1cad9fe4e5d0929c920e2df4815f74ac946389e0a6cdeefdd3ce15e5783a928ea229972bdcd4679a2cf3e77d824d9385f42c195976a3f520fd9f4ad4e5d093d524493f74eb85b1ba54b40af5826f13988aaad11dd24dd98529fbb738b40ed994c35aefb6484b501a27432484e1f33da67aa3dfe4d3182e2bbb9a65e61de4a75ed70dc1cba6a3f9177f)))
(br 164
(br 190
(pk 6 13 0x6a7653348da7787ffb15ecc1a94776e6f4655e05be34da15be14eddfec3afcf3aa988d5242fc9)
(br 106
(pk 9 27 0x37bb7db31682cee7e4b30693ad5ebf0199bcb1d4b3169f91ca903fbb8a1be56a9c5169966af3058e751c925cb9a23157f352bbb5f9bc3d63d1a2a435e66f1ca42c2e492b74734fcdc98bf5bfc738c751756f9a5b311d3441285d5beca7597e34430d2e99656e5dfc1be35f57bafe7b8f186f9d682bf8685caee4725fa0b15f95272d72d9a68ee84952d4e1350a5a6fe1187caf72ffe140d2dcc5f5be599245b8ae59a9f92a14a08bd94837f63edde2016df13abc723f79b66369662d092e9257e37ffdc4d4d3ca38435f5be3e4fe4d8c5612ce01bcc7e0f248b5b3c56a085be7e47bc103571af73537d7b843adddd735369756a468a5645b53458f8163a86a75aaea0de5b886f9179ab7b93f2a47235136c5be37dfcba7e4726d2e5ddde0abafd0bb845a0f11c2f6f058c79672a480baa9caa12563e058dadb788effe1c4ebc572d8f85d48cd5217be2e614d163e90b72945ce356b75c46802f95fe474db8fd6629c8c537b94925617cd08332a42c8b1cbeb7fdc9f93b)
(pk 7 25 0x16ebf416542942d5750bcf1928c766b9c690ee594dbdf353b8efcae22cdfe37561ddc6fa98efc4c6994986297b781cd2bf94d2efb315d16f974a27db8ff8c7dd0dfff8520a174e346ec1d9806839dd5a5d52e2defb97874994c63adcaf465beb9355fdde1bebf659b17efa472da0d6dd942db73f1852291ddbe3431ffd7b8eae5ae5f1897256e8b)))
(br 84
(br 100
(pk 7 18 0xd5ae0f0d9f1a50459a9d984aec698cabdcebf85baf4649859a0f13b7c072d208afc19f374689dfefa90e5b90c4e4c2df167af6b0f55e2d2f693597b4b9054e5d0d6d7bb72f662d2dcbc073d1afe95e8612e91ad3ed4c836f937ce54d35ff32cdff04c5ce430950b350aa4ba57f17974723dc9)
(br 133
(pk 7 26 0x6a7a55049ae5be958e7e30a93bef8fe9b73afe6231cd67707fd98f4922dbcdf55f21b5972c34073d0924892d4496b2a5b8b380cfd7f18ed209aeed2d709218c75bf4854c5b732db2a1315fca4d6e9ff2fe5e18eff4d9afd8fb6bb4c64ba359fff6e72184a6d6e5d6f82b3e156fb9d7f0aa7c69369f6b07c63b25a7af)
(pk 9 32 0xd5dcdca7141f6f66782ae2a8f938dbd60321a65f1b552f6eeab71518e1f5accacaafe6ac18dc0a0718f4a140190a17fb7d1b9f6d40e3bab6f8019adbe598acecc71b36a158a80cecf7fc1a0f5de7d6e31cbdbeb038ab783b3fa28d631f9cfb14a7dacd8d4485437caffb064fa6dce37fe3fb3edbc9f7c69b70b553b25007b3358c7af1f58fe767d7f4077c6df57e9c35564a3eb3b078557b708c73152a5cd3adbef86b4d04f5ce6b15978fefb09579681f6b9f7fe6b18e7ffd635e9c24bdb558c9364f99714275bfd1d18e4ffd6fb6b9dd7f5c600c68ded6d2350a39eb50f468d6927741039d8bdd2af7d8ae483b3fbfcee1de4a32d3ae8492a077486afed9508f44efb4f8dc1e822f6cda65d1dd42c6393227f14d6c1cd86874c75b8a7edcb6a0ea6880c0a074c9e47f07c3511a645ec1cda85cbf8c9b392cc6aba366d4ddce7626c037772c5f5e15d7465462dbb)))
(br 54
(br 72
(pk 7 26 0x1d9c2fac3b4934ec823cf8f66e2a9732e1dadc2f3db7c3b1683b5a08aabc6e163e0751cca61cedca90ee5d0e4fb98765d7490cfac86175e363eaf9ece6af5c6e5ff07e773670907ff5c5df8f74d97c62e472f328cf9ad361732abee5ee9ae86309283c3bd98bf57ff9acd24a9b2ea9ca48b)
(br 214
(br 100
(pk 6 22 0x1be62b6a43b98fc6e1fd7cdebc73e37c1641e50df9f23b96e22b5f37f15b7f6527cfe3d5be5e3d8b43df396fb3)
(br 109
(pk 8 38 0x2d3b1cccf9f56599962ca8e61ebead0b8f1a8718ee5328e94e3eb2d3bb760dcb218acfe1e8280f9efa8766b5b83ff4f527cefe33d51e3d68d8a4e399ac923abfbeb648ed7456f34fadc7330e76a3219e91e27454655e3efab596f63f89c3b452a8493b22afe6fa084e7b6b2af3d7a4ba5e5193e4316dbb18defeb3751548af8de6f513eb85676afd987b006df628dca23d6b2074fb667393)
(pk 9 31 0x13096edf138f622f0849669b6b22d1fc0e16988bc592b05fdb75c81d04b73706ec196b592388a551fefc92116fc72c1989447f6b2051bb7c45ad0de8708ff193ef59b2efa4b76313849d82f37c6bcd71b844e3dae82f1a23f38b71aafb982fc7f0873f2ad82bfdcb958f8830d6da05905e69b74abdeacafac9f2380322a32af1fc7d697bf708140e3f99e1243b76f8df5d6b0357e0dbb1bee35783fb140ae1b7175154b79321b966560dbe5bafc92af60cc5d979a4d1e10edc9c5bd687a4e13b4b96af371241f109bead1ac9c21478f4ba1097b064f9bcd8b7d48ae7039ce146983504ed718f6afa170ee130edf17e2f33c8669851395a6b821a41178ac7273b70fa9ce8c61cd28aa3d70d6923d0ecbd261d876372df506f387f6fa1493bfb59e21d2935fbcdac5e629b2df1a3d1bf043dc4a8c4e51f1f5039ebae2d30fce73a29cdf18c3fa8483ed722b245aba0b5ad0d4e194dedeccb2eb5dc22f2b1e9a5261a6ed5efae25d51c28abebb3)))
(pk 9 29 0x1a424e29834379dd8493ba312eb904b60f168bd4e42938039723c67ae8860570a8c4ba45b3df52285b0fe2efd676deb7172cf97b9c3ea292a88bae7adc6179ec4e5b96dbd9e32dd8c139dcdb9c5b11dcc691fc92b76b07f1fb965d58a359e374a140eafb9c472837d669798d76e7372d1df852bb07d94f5e272f2df58935f2d94732a8dac8a05b9c0fb3114e97bb960f975c4bf3b16d1cf52143bbf29f0ed549c6759463d8eefe32e3efad5f1d465e53996d3e63154bf29c45c3db917439bd9b68eadd78d8f88e07329d69f2d9cfe3314e62dcecbc7f2e82f139cd5f32db8eb2f77ac28863deccd9f98d63be96493f7e2db183bc3a2a32afff0184654ac9ff2fc9d635f102c9d6cbadb0a0073d6430788f8b4eb7b17bfd6390ebc51f9e539fa8b7f191657c691418434f57c66f1ed6c82a4f5e51b8428c25efea45717c62b6b5b5bf3e13e271bb7d7f3996cbdc61165ae1eecc7b5f917fe4c1a04eabeae1196ddc49f0705e9b186fead291360fb3729b36eae7155deb9)))
(br 24
(br 254
(pk 8 28 0xf58bba52e2629ccb2cd329349fa1df1c98c727f4d8722c15715f475b1f48718e6a73248dc3286915aa0afc6ed91c9e9c3bafae551b6d1d504959a3adb39964ebe6e94bf220c9d0ee21aaf7713f29f06b9b75d2af248ca6e3bee26538964fcb94dd0d9f413d11fa9bbce0dbf8f377cd7ec167147f5d9e5929a2d751afd5f7126a43a7cec82d9c33609e6cb263950a8e3b57b0fba32964d4a72fc594f9fa5d7f3f2e2493bb589350e34592687b66a924f8926ca3bf9d7f2f0bdf35ae9fb93ef2c629adb69dcfc88ea31644ec7d21d7f39b8abebff54f96d)
(br 264
(pk 9 38 0xb6bf5db674db963adca470483bf055bf773b6cca77d8ab7ac6e6a68b7b13643937aabe350e9f1f99306bcde1c8b18f9aa1c1b21d3445b823740b3be34fcc9856fc2a6cf559f77beb3674996493c5519ba05f8a75b77eb94bf2b1c5908cdd6f29ad3066efdbb19afa155a5149445c5077bee29f51734eb1a0c51aef8eae50ef77d8b741e1eb18f9a378218dd869f6a4bfe5334161e3256f0683e08b829cdd9c72dd18ee10b24adf1ca8a34cd77ab02393af82fdd6294dfce65df2df599aee6ef11be37078c716d19c546fc88add9f05ef8aad6e8682da0361dba5d77cd1bbeb63eafafe7351a7ee7d435156dae5099b61df2f3241b308fc752b1d7ea16d9dba5cbcc8b31f3510b50e15a348763e7311c01b7592cd61c5b4b21a3148ff59bb5f4f97eb66ef1335f92edba936b2a1cd44e3957dcedef8a8b69df6ce7e477e7daef54da8d8ae2ef172a75fccaf2776b)
(br 274
(br 141
(pk 7 20 0x35853045ee37bbf8a7957c473bb964dcd24cb26ed0e7a8d7bb3e3124e7ffcafe70c5fac3935ff9a491ba0974f2fad43a68a8c593b3349afc8a6e34da68abe4949a7caf96493e3ea7783bcd35bf249839e546372e8379cee1df3b1b9f949a7c5935b5bb)
(br 163
(pk 4 11 0x8332bfe4472f75fc7652a3b96b9f5)
(br 53
(pk 8 33 0x13edd12e69e949269249d0e00c7677b0ee7292e524cd458f7760dc90ad24fe4994cb849cd4fbf27a9bb3e523f48762b97a61ea4a0b6cb4cd4ef6be6935c53e2c9f54972fc85d796df1f1bbf4706dfc0e5bed5b7d431cec470ed29167acfa42cd7a38769a49ab7389afc8f6f32f1152704770eeeffa9aa85fe82e2c3a43b253ff60595ba25ee0f6611c9ebba515f8ef1a3bfa3ef3cd00b31d4bfcf232edad9ce623b1f3d4ef9325df91f9a3927438ef90e49d7cdde271fac652c926833e776b)
(br 229
(pk 7 23 0x13e66a924afe6f996b4345a31d9a66a51fd7f249f926a8e52d46fe98ad6a3d3b0effadc8bb77d0543b147ac49c12b5be0d69713f2af24b59ebf627e4c93525e0692fab9ca492826fb4df63b0eb24f755e495c8b26fb59e67abfda8fc935a27e4ca4bf20dcb)
(br 31
(pk 8 21 0x62b57d8bd87016a7317ccdf2ebfd7e2164d04ef87aef1db963bd28bfd4b937b96e282fc8d62ddd1d726b90c7af80b7e5cb2698bf61e97976591dbe493fac57f758a7e67c6962a43a0bed3efaf24dda31a5dc6b6ebc834ef1bfcc656b22d874119a5726c3b48efdc8ca1b926efd66ef11ba479f38bb9e74679bc831f35f972c2332ed7e23a0b74af9ae4d871ac876486feecf86bbbc46b61df91dffb1df3b1ad3e5ee5883)
(pk 8 30 0x8bcd6e9f91d86b0e4999adf41349cc5b490b48306a54bd6523a8df3acdd2c8cb5f034bde4e7c926edfcdd02df57f078b50492d9348ea3b29398eb9a2365dfa39bbbdf24f887acfbcb1dfb924cdefcfa87a932f3746397f9a652fcb6b671be77abd055f0f5a43a8cd3eae251df93cf0e359f6f7ceed60d2438d56b1f5fb7be9a23a928eb79b524cb237ebe243abe4abf8d239cc3d6b9f50adc522e6afdb2af9162c9db0e2e5df63e7357d7e826902e8e7d1a9fa5d7f648560926d27761c3d6496b17b978af91e7c32c9f13cde418f9afcb961199ba5fc7eff4b9deca4583c0f717341f7249b760b0e56c8703f24cdfa2e4f5f57f4163eaf8b290e761534fd8d65e3d4efdd37cd279319dd36eea51f22d8718e05bec5e1eb1dae4e73e1aee87ad8722df63b1d788d6c3bf2e5883))))))
(br 208
(pk 9 34 0xdfd514b9154a2e5884b8db3bb2e55bbe5cfd0f59cfd4a3e17bfa8d4876e8bac1a6cc700306e1c75b96c545bf1ad6c9b9a7a9646cf345ae94e317431fd53451609ddf7f90f1b148b61c9b43a8e3666f8bc926aff28fafdbb9a65238dfa30edfe6aa362e48596efc612f597baaea6b1b84977d4594d14875fa8eaf96c9aa1d876dafc863cf853ea5cb5b30a4d47269ebba668d4b9266fdfc93373e3c915a4214eefb487ac77df91bc11197a977347f7c62716a6d92af0f58f65e08e1b9a6af8cff2a1d8a7e417b8dcd6b51ecc31efc6fb24456ce0947c7f26ebd4649bfc8effc60762afdba5dd71f99f77933f59fe15ad4cd6f92167585c063bf8772cfcbfc6e1f977ee4e6bfabee3ea14b679a6f9f95fcc6a32d81dcf04931289d27ea35faaf96df5b8b58d670dfa08dc6aa4e5bf2d9e997e4858f71cb20db314b5a8d8fafe7e5c7d5cb2f2684cb14940a976ee684bfdc547ea372efd9872696493c951c0d939f85)
(br 278
(pk 8 27 0x1953eeea491bb671d58fb96b92da8e1a458c7374efae4638d79ae58dcb60de26577877bbe930d9701ad66fa6dcabfb5ddef8dcb1b96dc46b654336677d744f8d730b73e591a46b66c9bec3dd9afc453b0d6a49b7477e6c9b3bfaabec6beeaf8c77a6e8e2c9273ea71b31ae2631548a3aa8eded0aa35c9e5cb2d926e665167fc35359cc75dd77516d72d7285facee0dfcd2911d323572144d5767e5bb9a2d22aff8a66f751df2dafac5cbbeeea314a4cd6a350beafe31c7563e2dabf6ec2877cd79a23a8f6d0c773397963771394b3ea4f869ccb67e572a38ee87)
(br 117
(pk 6 26 0xd6ef351f8bcc6772eb4ccdbf50989343587209640e159f2ff757f20890af4bfc77ebc6a7a30f21d8a76fb)
(br 159
(pk 7 22 0x6bbe98925b319dd57b0ea38b277c8b24da49b3eee96da62c916651a4ab67233b22d61dac692d8567c5ea77d8ec15106ef91431d4b7427346b2da35bbc4ea315ab5e6fb0913a8dba6b2c8ef6c948b2df24efe6ef1315ccdd9ff518ae2af8b3eaee24f148a51bbca3c1b5c0e771165b43d67961cc7fe371eb8ae22ca43a7df9)
(br 89
(pk 9 32 0x35d9afabf178e4a23aa8eafb94d6655cb67cdf550edd13f266ea12fdba5fe68dcb466fd12fb1bb3e1a7761dcefb35afe2f254c83c7adfe696751f49262d3d86cda5420739a8e4d2d8f60f168fe7d873b96435fa6ecf94b7c77fba82a4d1ef34594f9be5b45fc98438d3f4df27dba1bf59266e3dae6323edf9d93e71dd06b96b913e6b4c1ad9b4becb3894b469071be7b0f71909a639d831fe96d2be4d165dd58ae25b72d722dafc9266e5d55e1a5ac55aebf8bc7a3bf5e57b7df63beee5d34da8ca6ce9f9316d24b96735fc34638dfdd314ca78ccd90ec3927c4dd37f502a1a4d28bbe90f9a2d6ba8dce59975c46ebf3b368932a371a5ac9377974dd2d7d99b5e6a3be7622cb977cb69ba7157e7c35721362cafd7be2e68d7ddfaccd7783d24bcf3459711b9f916b96b9b8c77fba9ba1adefa7cfcd0e49b999aee1bdf1734b68dfa3f56f)
(br 187
(pk 8 26 0x62b665d3bb5c7f178eccda3bbaa87090d7d22c93715fcb665778b68e2a724afe2f3b9ded662b7c1ded6d9c98edf6778c9ae456a772e89c25f6d9cd3f2e29f1a4cad611f74cd1eb1315265d72c4e2c9941b3e12df24dccc5bf85ee544e5d0951afd3e7637b8ac7b957dcabfcd2da314fcbbfdd4db687194dfd4d9be30ffba2d22c1b8a8b2e2d4a46ff48b5191ab48e493735fd4613ea66fd99afae58dc9ae20773afe5b57ce690ebf164b688add6696df5b88b6995438f6796b314ec6d1fcdc3af6069bf9a656da2c9144e630903b9d7f35a43abebf72ce65b50ee237af)
(br 201
(pk 7 22 0x621ac99e85f7e17968f2cd4a1ae4da4dd37578eddd431d7e5b45fcf927f449ee9697fdd465487a1c77cb6ab1ce557cb66507b35873b8b69641e8bcdf4da32cd3493faf261656c764fb59bbeafb739baca62f7561cc3c8772c8e9303b8463bbc4e15a327198dbd9468b1553249964afc29e4c5f8cdd217fe7eb16d61cc5e7317ed7b)
(br 229
(pk 8 27 0x6916d25c5cb07a5c5fe69fb657f334ef9e8ad9f2532b34b64d63445b5dd47f2c99a691e84771c5138f8e4cb20f1273e7b62affa431cb94b6b9745c49a27338d985a6dd5f877cd7d40f3b164bb8313feaeea2da3b7db3720c0e16632af2fc7adbe1bed39335b66fb1d8dfcd0c7bf16926d237d960d33f26fa15cd24c9c77cec2a5b589260eaf366697d8ed875fc7a45bba8b6b34f69847adfa7d5e69253cb664596c63b0e3ba1c4feed09f19ae2bbac557b4df6853be3b0ab35f6990564f157f57affd4fb4657cca5b26b3546593c84727f75f7eb2ff0ebd89f3bdae0acfa8ef45b364dc5473e35b72d722dafc85b7d9337)
(pk 9 32 0x377e8c70b5f46e6f8efff18f3e15350d1bb1a27d77a873bb48047c52a2f37e7cf25b1e75e4d9aa39ddf90d33efa49eebfceed63bff6af1df3b2ff0e66affba8efb157e5b4c56a1afadb2a1c1e6fba4244e5d317764c63836145b43d7455f6cea1dbaeeac688ff21d871df1fffc77ddc65a318b9aef5cb96e21bb3ef97e41ea8c8a8caffba6fea00dc52a8c9e4df7fcf85734fa8b937d8ed4713efaef7d6a15c96cca4f965accdc689dc9362fc6c38eff751df3bd7e5b4128f4c5b2afb74dfcdfa49cf87a6fc42c77cecd6bf8dd9fe53371a27377516d72c77ee4dda1dc47cbf257cdfd508580b4a86bfc7e5173e651bff59b265fe98effdabc767d3be5b43e775f477ccb9a329d8ef96d1befc9f684fa6eaff54c23d4f5bf7d06a7a5542c5ebf5fdce73c52bf43b364c758ea35651deb63296d1defac65dd50b1d475b35c5bdf3cd438eabdcb62dad6e585b6e49ac3a8ed6398a6cddefad55470d50eeea06c9b67bafac57cb64d22cc73e5d22a8ecd7f964dd3748e6297735726571316bee1315f924feb0906b8ae4ca45a64259b0a37e8ce6bffa8628eac7c6ee2bf9cd5ffbea7e4595f96d0bdddffb3358a764fb74d49f62a67d47b1dbeb349f5ecc932cafed65fe1d7b))))))))))))
(br 14
(br 234
(pk 7 19 0x77eb1b9afd73eaf9946b9b0ea6e8c83925b9e88b459326f34252db665b5bb720f6b6a32a329acb62daf71aafed6d22cbdce65b5b8d3bd5f6699b73ea0bf859f66abf26652c89b77cec77e8efb)
(br 254
(pk 7 27 0x1aa9551d6e31ca495b377b7ad2ea1cc6e74c9162ca8cca1a194d64a5256d15eb11c1073ebf7d61951469168858bdf3547f506c29e5723be5b4741d3bfb3a56578c56d39ba29a25eeafae5f58ddfe2aa33bdc4caa1d3e2ce1dcb)
(pk 9 36 0xafb57081cdf15eb5fdce73178836dab73551a172652daef6c8ae6938c3d64fbfc9df61d2b275d4cd3bc16347cafef61cad9c981dbdbba8b689d8773b97aa8c75b8bdd16059948e3d516872dce861efdb39ad9bfc3596d169549bc834bf52defb676c9dd4ebafab88dd3ea1dfe2a7602da554eb731a43e6fd84737c3bebf583a9f72c996d9a3b1ed4761dceb72c811ebe3d328e94fbab964a8e45b3587176d46e8245738f424c7179be8cabcd9ff937f70a1783adff5729de7922e8c35c2add36cd3c8e8106cd328d1d51befd435e696d3365eb22c0ef295e313b666c0b6b7ae6dc877e68ee1c2871a3beac97135a148b3c9bb875cece37bdd22abeb73cb0e3aef7dcb115bb470eabe5903475475cfacd11f5b58e8745638df531addbdf61c5476fb22cf2eb1c5b4bdd475ccfc91997e2f70ec9ae44582c6e8275d7d5365cdb8d576ef96e2f73b6cdf6374871e322d26f22defd7b374d63ab8b96afef7c9b6ce55fe66b8bbc3a59069df9208a6593708ece66b11f5babfea5b4db96c3ae6870dd6a2f6ce3d81dce7329255cb0e3b5ba29e6688a71adde90eff4d102c8aa1c3459e505eef11cf2d981d6ee231df6458eca40b1d2dae5879f1caf5dd64ae7eb1de52bfa6ce74656d)))
(br 4
(br 234
(pk 7 24 0x6a6fa8d7299f8df59346a6f9fd768cbecee3bee8a7357fb14464fdf8efd1d3637ebd920abfe4d47732defe243e69d875b74991a1bdf9cd3e0e64d6c93e266dc85e744291f1ee4f9d717d995dd543a8f8f8f3537470596f65bcd1d3bafd3e377d6a33bf50563eeb28dfcd4c86beb2875b1dfa38efdc83b273e776b)
(br 264
(pk 9 41 0x1d94e8cabc6d415f97542ce6c7c5911daaa43b886cddf599f642974c9f29eb2b0d2a4c96b2b96450f583e2a8f18e721daa87bd0e62eeb88dfd4839250fb68cdf55c98e6682c5b155cfdd4292de68b5438dd722cdb9342f7315ea6fa85ab5369915434d2125d3ace65b72dbdf6e934c6bf5bb9dbd883f5e66b2f790f9aa1c47c39bb3e66fc60b36bab5a6deb4998a64031e32af8f357f37c1f3572c8f1556ee56e9cc93ded7ee2e78858f577ddc68f936fc859c6ab468fb1f1d5aa816e596c9a31feb01deeae524662da6ac529cd2defb5d1735f19dc156bb9cbb877754d13bbe377c62915be274d15c84efbec45a6eab042b90d5bb77345a9322ab42609266fea22b77eb3767c1f9cd487738c59715b869d6a3e0867731cd39a934d3a1266b398aa5d5d9346b9dba31ceebf7c79a3c6366639ac07b2388e4c932ddd13b9d873bfaa924bf5b035279ad541ac55ee4d4db9534447650aa7762db8f5885f2cfbf438d1f0b77a8f52e75d4efb5964b9f34c74db15cb3296d43a7f7b3f2ef059f5375ace6facfcb6da3)
(br 216
(pk 8 28 0x3d4a737cf924c377b1d8eaf8d8751dcb0b42a766b37d36936ee6926fc8dca3b0e3f3ea7a964a2d645b53eb71ba688b5ba75ce7757abb85b56c6b4983e5dc9268ef98ea31a3e7abeb3669364a84ade67e5475ba68b97146e9fff18a4fee9f966c9b4c4e5d5bb5c76e596d47738aa1d771a3ec3df893c535b2457ac5b5dd40b51c349ac38c74db2b551ff266cfeb6e95ea773bec34ee0dc561c6ababf125fe6fafed997b253f22cb963d3283e07c7b26375fa7fd5930a366936b9be90ebf26c42c1bbaf8d3e62a8fcb4d83490e9a2761ddd45b5cee5eaa1ae216e76f69b31c6ab276e347cfc96ccaef)
(pk 9 42 0x17f37cbdfd71542dcf26bc61a2aa43b1f4fa21631c6f995de4d01b21d3e3d9ac86e79345398d60b72d475c96d8706ea2e1d321eb271b29eab90bab4f92f700c7e620f3ac7c9acade66aeb1e8edef904766fab43f00f20c5eed46bbed64f5359fcb592a87adce736ee2a438c3af7d54266567d5aaa43adcb6910b493179661d6dca4991534104aba94f2b22da6f974ef739475eeef87ac1f6aacaa16736b2dd18ee7192521dcae59366cc525668ec93996c9a05a43fc63be0698e8a9962f7513217adaab28ecdf6f7c5b4e6f8dce36eb94b6e5a438c77f9cd314ff5b5bafddc68f861f34ef3bbbaa7cc775d415a1f7b7d6158e9596ee68d9c9bfc3fe4ceb6efa947c639bbdd5947adcf38dbdf1eaca522ab66fb398b6bbacd104cdce68595b6ebefd49b01816d9df5af71b927c4ddd546ff2c77f0e4d082cac977513ae4d79a775bafdb68174701ae69d62f5fd42db3739ad7bb67269cdc58fb6d18eac702df58d24e7e14930c549c2e6a87f535a7c593bd21dcaa37e477063947563e6ae53441e65f550e50b9f26b74dd3ba7edc2abfc3835c99356e59facc39dcef8d359dec28fb3b74ef9aeba96e2ddbe6abf34abd720fb88dfd5ce6e934685b939f3aea18e50e2ac9b5c29d))))
(br 234
(br 106
(pk 9 32 0x183851eb7cc5f5a324aa33fcbcbf451bf8a32f0996315be2eafb885e764cbfb90f593fe65fb48952401d79df07a3b266ed983d9f1d6dd1cbedf5a8e31c71bf3f069b47f13eb66e4916f6666dc926ef6a1fedf936ebcd424aaf8a9dea33bb14bf6512f15c927b312a4abd32d617dfcb72ddad5f250d714f87f5f8a9dd6de6496cc6f9b93ed2d6d3141b3e658463f8d9c9b5de7ada66a28e41756377db7493996a49b9978c376ca8cee994da1beccb316b6b74ac72b0b8f762af70e9aee456c535ae44f7ffa197157e766b6933260c6e735c528ca5e498d194b216d3bad99a74314ae69de5b37c1f39b88dd7f4708e5b1d4bd73e4bd7462d86a8e997db1454594d8efdc8ca5b6cce69feea375ef76798afad9145e436b69f4f70f5961796c4639ab79842bde4c934cee87acef8cadd37334ec3bd98efdc857bb7f19462b2eeaac8464fa8fb5b4ef2d97bae4eed61addfa3c1)
(pk 8 24 0x3cefd3f2b2ca39710c75b2686ba6fc7a37376ddf183fdb86a6d2e124adf1bf7f22db39309ddf24c2fbf6cc7649fc66fb35dd42a8b432fcff6fb35b342b257477c0165a2a177fcf849bb6b315be35d5ffb30f6364c6fa6efd9222926d3aefb1b377ceda8932a24f5c558b3e64aebfc2a35c9974da1bf265e358af7516cf2cdd98d68b174d7ec35c9db868f8edcdf57afc8b7db36145ba6a6e8d4e5b9ac0b3fca8726a7dac921c9a9f453fcb9eaa359a31df18bc75afe02dacd66beb72bf438d7c49f1539bfe55f66ad9aacb96ecb266ce8c4fc98d79b362fcefcfadccb8a347c45a6d3eafb177b7799277d7ed7151fc56d50ec5164d69f77))
(br 254
(br 180
(pk 7 24 0x6b52bcd3354e930758f4ecfa3bddff034eefc932c8ef5f50e1aeefd6b92c3cb04d62823d508ed3e6564ff9bc7649138b6dd5e821db78b6b89f9708b29f1550995af7e37a4d4265539bbcef35fcbccd6b)
(br 159
(pk 7 19 0xcdf314ecd5f3d6e41eea594fffb038b9cd6fafe7d3b0c3e2973f735f59dd5ed67a9645c8eff572b30945b3e696d334345b5ba1ac778a31d5f334b6b846fea49dfd8f926e6acc7ddf9ad95fde66b50b3b9e4592b6b106a951c1e972f1ace61b3e03ddf7e46e97f1)
(br 117
(pk 5 13 0x121d10b1a64ccabf9ae7a3bcca873f2a13965924e7d0afb)
(br 187
(pk 9 35 0xc505fbaf5bf16d1d542d72af135df51ccd6b1bb645ccbfab7adbad9b309df8a31d7e2fcd1a4d198734d2d6a163a98b475ee08643f2a5645788ee5885de31adf939856d26b954757f88fc85bf67c3d652fc65faaf9cd5ee551d734397e59126c44ed951d721398e68d5f5f62f1ba916abc9307739cd7ff3318d465239c5acdf2939b34cdb91df13d1c77cb699a6bfa62dfcc6359bedd1a14b53b18934590d3767caf6f9bb43afe63885ab24d6e2a6a352d06b5ae40efb090b5587acc212fbfa2cc7a62ecce649485beda493372febc77ced308df1fa32af398e5f556669d996499bb8afe669a5ce3b6eecc77e8e1e98a473be6357bedcaa169f7157ce6bfa8e34c53f2e2af165ac0d6b291ed5e2d1d8b6afe5e0d715f1bbe779f93c8dd7f42b6d50ea357d7f72bd9b2e56eb34c6bf8afe6a7fe8a44765a8e18f726cc7a3f07afea31a6e9486925b3358f60c7d98fc7a3537039cdaea369739ea5a6bb16bc77cecc649dfd59ba1edb3935ba858b6bccbeedcb)
(br 89
(pk 7 21 0x35dd38936fc348c92beb7d5e37f3455adfc993e5a39a4ca8d26dc645927a61ceb81dceaf3d24afefb0c7353b14be8f60716abc77b33ce8c5fc99f4a2df5fc92d62966926cd6b712fd94c19e8b6b9d7f334ed5e5e1df6c9346e4a9ffabf57ee5cb)
(br 47
(pk 7 24 0x779a9f2d3dd1aefd4385a638bcdf13ed9b15a62afbdd3594ff8467155f9f429657f19bf45951fe31b90afcabc76063f4f4dd42cfa85cb6c91c2ca91a7855e6e8b277c23cfabefb3f2df14d1823c99b9cc76bffabedf945985b2af95b96b97132b1534437f365cfcafe737d6856ba8c5d5438b387)
(br 33
(pk 7 29 0x1b34bb8bfdf1935b2c3916d3175709e6730d6983c9ab99f51ccb18e13e34f5b3693660e24f667b73becbf2f2fc7b6b2fc3ddda12497f5ebf9f4ec2be519f6a735fc763ab96b932a8e526e7a807bf9322c7a12fb24df78a35d324ca93f42d5e5f9d87ac6edf)
(pk 9 34 0x19647dd6cc6ef8c949a0f932951c49bd6fc65ab72a5db251cd1a3e7c6faf23bbf7c6facee854d16616ba8c6e514bb641e56c5c6881bba0dcd4b93f5f3e87a8e7d658efe345085877c9a4aa3cf8f52ea36b1cafb6d1d914c6a16658ea3d2951d8f8bcfb9aff91bb9adedca75d542db39cd4757c697f8d13907e67d8aaf916d932e4c34ba95f39d093e2f06b7c7653c4284e6e2a3e29367cb26dadd628ecf2bfa1c08ca5cefb61c76b7fadd6517e34fcaf18b2374691ce6e23aa8e656b0c47b26e731abc7551cd6cd4b87c91c693e5e6e9b86b9329e25fb2affe60d35a7ee5cb17e35ca1674ac9f24a0f288e4a48b18edeff29ccfccf8d1f5193f0a4faf71d5473c9ddf18db64d7f438ef655cb9657acbf31453bd5ce4db339f6453b59f5498dfee5a5c1e491297afe2ff34ed5e24e7cf63edf95b171a23e47b6cc3dfaaf1d99b8d11383d32c4f524c9cf2b912ff7341e3da65cb50b6f93e3dafc7ad932b158d172d725d462829f56526dfbeb27de5c54645c99cd5f72d73438dcada0df5c8f711d6e771d8bc955fcd26a875ffd4f96d0211ecfb35b329932483cc6af51cd9ddf134b27d6b056473be7d33ca72abfc4bf2f1df7707b9b7261f963eb93a1c7dcd7909b7e5b54710b))))))))
(br 264
(br 100
(pk 8 39 0x3de13adbef356b966ad9a42c68b6be34d8a4bdd9472efa85987c91bdb9634a3ea16394d9ab27940ee7399ad5fc502f4835efdd56e90edd1dd521f7b31cded6cb74dcd056cae52d9346388f9a1a6b5ba68a8d21eec2dcc7775cd62df88a358ef8abea3a8b6b7bea16bb72b965b4b8d663be35bb742aea75958aab76ea2935379a116e596dcadd268c7cdc95fa8c16a1c68f87b3d490e6b1ad987f23ed74dc98b377c93f8d87739bd8aaa1edc1ed7ba2c35adcc72dbaa99afc86a118dc7b60c5bbaeea1eb1e30ab43947d875bbe33b914e6458d1f2902c9a5b9f)
(br 72
(pk 7 21 0xfe9a166776f7e6243209dffc8b2fc7acc71bbfe78dae22ca847c5cd499871d5fcc5439f9728b69ddac939f0d77e0f935f6c18dcd2436ba7c566c93d99bbf1976269be9b2a0fbfd21c1695fa3c6a1c4d777c6dd0e98ebf410b5265d1532b1543db9bb3ea7)
(br 80
(pk 8 27 0xd375ac5a77c63bbab14ca3bf9a3c643307875b974df16ed57745b4bdc75935d2e5616e135bf359df34a8d3efacc73b1aecc8b078cef8fed998d4623e2cb5f0e0d9362a7ffc77e871b9722935374edd2af1ab7c05879fe4e75b33767c5de6f7512603a1c1d5bafe3d39a6c5537b9337c94ca347cf1878c3dccbba2f586f6efe6b777ad463679bdd4eba845c9d0e86172692f772b67b20f9cf3443931a3e07e8ceba9bbf5a87172747f2ef8d1f4c8b6987ded21c939f7751be934c24987c45d0e73018dd6cf65fe2daeeaa1f5501f9323f2161d7f9bb9a9f1a7a4e53d37d7203fbb87390ea6cd5d2d722f14c7cdfd437ddf77)
(pk 9 38 0x1cb79b67ff875c8c38d6f91e27c5092e9f1a6b9410b7cbb326330eb6e749bbe6ab75fa43e6a8c135dd4edb32a98e3c62daa1c0aa762d0bd6e73aea347d21db32f6c932b591fda6fb6aaa1cc7dd3366dbd9461bf58efa4df90d495726275b1f442d5f50b6aa5ee5b71335be1aff1543d6fac7572add345bdf50e06e2a5eb18fba6697bb9573b3974ee2cb5877d7bb95365d3ba2c36720b678a2a8b4d6591d47e370d654b83df4e605e6f8d747c55399acfe457ac7ebb72af72aea3aab4599656e9b6ee68c763e66bb9cab63144716a5cd659399dcb734466afe6fc99cd43c871a9acef5f713f218ebf9d0697bfd6e5824d49906df399985ac3d16b53f90d64336e5852efebafc7eb7cd18ee8deef8a1ed7c638dc93e2fad467e45984126d891e6fbbf9addc5518de5a4dd78a796373a1be756c1ddd2507899cd3f1e81efcb6d57dcae580ea9c518f9a73744036c8d519261f377eb1bb89b2b776758359537ceed999476bb3666b9b1ace875abe30f598afc8c72d9163c6ded6f9abf7d773ea9f))))
(br 274
(br 106
(pk 9 33 0x1723af343aca2ca66f756f7c62fd047216732935b773520d5af31d4cdb9334eb2e71f2aea375ee18c9c873e85fec2b1cef9b04316e4aba83c957e65cd5787c920f35f6bf2e5b33d1bafe8631734bc9356eea90ebd86556386f9573494a47539b7bedece46b9a23be5931f2fd94591d494a4e63ad734381eeec99cc95dd521c0b5cd7c0d254d141933594f100e3c548592abf9ab971165bd7f4701f5a176da3f2b0d798e7967e4491d61a165ac77e8e9707fddbf8acd2774d17e43b37dcb50a9334bc3aebccd5fdc8a7cc6edc66e49b145e1aa3ae4ee7e46f04e81d3ac4377c7a6f1af9b7735425615668afe10f35ba5939843cd6b1b9266be2669aee4d5b57b85ce68877157d28016ef9cd7f8abddbae5ae57f51a68a438d00b930d39a8e51d490d7e2f2ce312fcc73b251b9c97e2577d26e22cafe66b5a8e0d3a3790b136df715fc6ea3164e7f624cd675729a25ee0fafd055f18e373bd462cb8bf3761be3708ea24a3f954ef6466eea114ab36e23b35949cd8afb22d6edefbac716d3b947cbdd475c9f99f)
(pk 9 31 0x3146b26cd3a9f2f76ceb9154cb8b7b6b7d99bb328ee591cc5432567e37fa8c35e6f7527d46346e7c76e35117eb5b8ddf1ae86eb492675e612fa6ccf5d249cf8dd7ed45e3bffe1ae77dc29269f7e48b26de43cd346f6e9d4b9a5b3cd2f722df1a643bdd4d9ef65fadc8b6b9a46ed982d0a5f8f6d98dd92ba9b077fd8302cd2e5addf950ec5314a8b2fad469f5ff0e1fe3b9ae715349aa6c948b3b39afefb6ccd63fb14591bb8a874fbb83fbf5b8b6a8d8a6a2ca877d603775ad6f263cfc606bbeaf92b8adc595fbb9fe8cbf23c951debd3e376f87a6cc6cf366c953e2ca4cbf45697dadc525a26fd63c8930ec5d249c6493826f83aefb16bd0a1e9ad7460dbe2aaf3579b669f1effa8c937d8f263a8dbbf181aefbba9c2a8f8dfe4932dd348b4db962baab8c876b9df3289322c9a9bcd1badc8a0b355a1c3ad72a3adf146cc7bd567c68f8ef99ad7bd863bf2ef))
(br 106
(br 89
(pk 9 38 0x29359a9bc7ef335c683dcae596c9262238b6ee32964651fa8bbe3be78c5b1eb0b3229a9be5b00cd60d23bbeafeaabfcd317742fc161af8f34c71a3e3ba6c3e62c8718bbb439bb3e077379a7363e50eca90b7d8e4b63c60f84ae5873aeaafef611feb05777893efc88a6e28f9a692b5099adf1df743f6a1d682926edfcdd9a26edc9ba590c749b8a68a84c5ac45dec6bfacdd9f24cdce828e28c7cd6e9262da31dba5d019b36c9bf055f334ef8d0efdcbf27de58cd82dd5fcb3ba452df578bce8df3d0c707c5d542d917f0406253689c6a1a2f3a0c752df129bed9f48df3de8874f186cf4717b66995cb9c69592f7745ba12e91eafd6e7307cd79b8737789ba1a5b17be69f972d7297ac3d4a252f0c4f9c1967164ff2eea4587acefb7c39e237cd332c39ba2c92db8c766a382cdd3715f1ba5eb63e2c85d583df5e6d97125169cca4b6b951e7e14650d1f57231d5f652d8690416e58efc42c31e43e6971c8d11bf3e0d9a237f5cd99e8df4a442c63a2c68f8c5cddec6e7e5de35b6673290da3)
(br 159
(pk 8 29 0x5ead155612ccacb63bcef9a2ce5a37f842cef99be62d86886fe2adf0e3be3d61dec8377df91be37e4c554647a3bf5e3be3afcbe46f8df932928d1493122d0f59ef8e19357d9a1ebdec56b7c37e4edcff3d24d87bf0dfcd7e477c7ac06154f3e11e9f2af16806aa8428c9df5b9f2056e857fc77fec6fbf2252d1e8c53bb74a855b71df7e4b09e80c6f94aaa3be535e5d4156fcf3af1dffb1befcb745a3d093347ac46126caafee8b2499d2dcae15f599aefbcd725b2299aef5787acfc9ddac937309c26fe015268522b5d19578b7356ea30950e35d7dba1eb18e49b353ee21a7e4defa53eda09bf854b7871aefc9373337eda400c25df3b2be0ef956518e5ca9cd0d71016b63d14d788577df90a9dc4eb73f2a33bd98fadf37)
(br 47
(pk 8 26 0x18a0b273c537c65dd933f28cb4cba27075b164d475c8b44e1a743b5e62fd6123b1f910a55dd1d9ccb6b90d9f18e3ee286d186a5394b864c1ea324a1326df0f4dc97afeb0d61efcbf45027d7be2c997474a99b3612d72be4e628dcba12d7bf18bbbf581fcea8f92f5cf8aaa3ae6dc3d9906d182dc5c38bdceffd34d14850fe74dc475c96db2731692949f97c69b9f5bb66fa49e6a647d9337ca55ebf39e28c724d874d89c638feef07f93bf92f5d1a1eada3749bcd629dedf799a435c9eccdd3d3768cdd3739136dffb)
(br 180
(pk 7 26 0x1895bbee719145b4119877c22709748ea1a34a9df40b6ee6afc2715930b3423bf7249dfc3f17a5c54a402c2a532f9a17c98cdc50f13ab4847e6e4fffa0ee7f23d739abf08f8cc987f27568effd153fda9750f590a1227b76f82bad93371ae8cdd9f)
(br 187
(pk 7 35 0x352a7b9add169665395975e62718e5b1f55f4db15ae5d6b7e971f94a32465243b2f03e24bfeea314f643877cedac1ae62ff35c5ba3b0788e90ee589df91bacb43897a5f61dd79ba732974abc773e317667e45a153d616d742848fc6e98b33276e1dbb9b3a1d4627695fc93295b8c1dfa4d15aefb3b9df0f5b14bfc831744fd1518efbbcd5be0feb66537)
(br 201
(pk 8 22 0x3432e6e296c0b69c9beb229dd873be4f87b9add0799a35b31797ed6d32fd5f3b13abd7f37e42cc55c96c63abe66bf237374b6d956a84a5cb2399abbab68dd9f564a6fb96271511db6b896c6ff40171642dc4765b5fca4efb292657ac77cb699b21cbfeeb3d60dfc55fd96872be49bf21a731b3f4a20f4b9299734cd5b2915b59245ebf9be1af741eafc97ee69245ebf93edf9eb3dc2f751dc4b73e4bd6cad9b35cb61cb237c6ffd348ef9eafe4925374dce427fb)
(pk 9 36 0x5baa815c53bf268f2193f6edb49bcd22c1e9916d50e11c5a6b1d8f47ee12b5857eafaddae516e9252e6b39ae714442ddedfcd6da9ffa31c24ba2724cdf2532c1ee909db31dabcdf32dd20f3ddf56eeea2da9922d8724f358a37219d75451a3e01b8b9a476ea654389c8a1275d77b08e3e46bba8b68eaa1dcb2dae7eb03bc52cc6eafb8915ff2db543affea7ddc49cfbf21f5ae68b68c77133ccddd2d9ad7f3153edf0febfeea499b834ca2db438939f2c97f5f0a0779a45c56e89ccb18e6694dfb4d197d8cacd293667f24cb2495fc4ed25fb7684dd1fe1a53f7359067d0f0f5adc932736665be5fd78dc9f42bf25d4fa2cd1832fd90b024d51536b71e83adae28c4352e52dd35c9b97342de1735a43978ab72d8c7cd778638bb33aeaaf9cb3e4fbf2347c32ee9b837eb15aca2f18e885bfe48a990d6cc941e52a3b96e55cbeb3bcb7438885dfd19af7f334b20b)))))))
(br 100
(pk 7 28 0x1abdebed7aa8bcff6f95f97ac8b3e6aa6393f43ee99434b599789b34d7c63f36e3282cef8d78a5b9351d87292522dbd8bdcd649178eb4ba5eb6f7cb6e5b66453966fbba85ebddbdf03b9cd4e6afae4d78ae515eb0df77cff2454b9ad47deb16d5fb749a22cc74d88ac5dec5ca2f551b322f5539b15f1a6cdf61dcb126bdcdf6b90e2438aaf8f555f816decd27762dbe68d1f)
(br 133
(pk 7 28 0x1f966974ee49aeda86b9cf49f3f29b0d3bdfb740ad7649ba4bf415253e57f82e72f20afc485ad66cfa4b7622fe0c6477fec5bffa4d36124333519bf09f5cff772535156f86b2615b911c4e076babe650d411e9cf148b9a62b77d6855183e7718e4d9f9f5b36fd7f1dffb690ee6977c55423d25228efecd3ebfaf)
(br 139
(pk 7 27 0x2e9de6e0d906fadc49a2757df9ab5c591dddf22c45b7151acf2c382298e7f35cd335dffc0ed4b5c941f579addd21cd49ae2058cd0befdbda68b5c1e7610e994640b42e1c591dcabeb49a8eec4664e87075dcc3e9987b96bbe321a5640b32b9661cab97344b95d543b6aef91661dac5b43d6bf5bb7714314a8d9f20ddddf26974ffc1875a92a322cafdbab77e44664e7c9337)
(pk 9 31 0x16783f588e3724b9daebf8bc9b453ca8c34ee5b9d9f5bbe0d7d69f167ba99a77cd492bf8f1b551646ffe1bd6ffb71ba6e4c639e57f6da657753b8edaad0e3fe4f660d54eceba3365129798fc5aff4badda81d21cb67342e6b66d9c78c0b50e9fa399bf662bfcefbf23be9326f1521cb6e24872cb7be3aa3136c51d6b4399af26eece35419f38b66e551bf26eff9ddac2ca2c3effc5254d23d24b74de4ad70f27d6f0e8d307dd45fbbece22af71bc164598ec515349da6f34e62fc163a5eededbdf4db5c8b4cb9df59f951b14593c9dc55ad7f1bb66a1d3f870ff6b34efdb33175cca7993669dc4fb662f933287ac762a7e48ac5155bddb92732357fadd3e2cbeb62f751dfa38bf1dd7e1383324ab5cbf6bcd5b8f4d2d9afe374fe1c3bf871e9dd16076dc7f9315518c7318ddb6afcf27e4ca3b61cef43a18fbeff37b961a2d4c89c1ea1d46fad929f508f62c9d9a877d7e767324e7cf4bf1edadf6bf8d76649953fcdd74d99ff3e8cabc2592bb33c1f3bea3bed363fddf10edf14c95d3fd47c6f7f3475c572dd2aeea21e1c5531a6407f42bbe74de073992aef35dcc94cef64fb66fb1da65727718ff5855e43b45a8fe3))))))))))))))))
(br 78
(br 106
(br 206
(br 124
(pk 7 20 0x32d248448034792e0b0929f76270a6befe10d68ba8a5a8243ee382e54566ff48215fdbe4aa715b8eb8d6107d42d729cdf2913988c49e49af4b8bac10cb041265b1188d2d9bdd259b5c952fb335c95d2e3f980311e3456a41f1db8e0d6b9515cb8b4bce90cb0aadaf37)
(br 159
(pk 8 20 0x3690fbcc3ee201a3ca734f2e6f835c7ec6fdd66718ec35b15094abe4a5fcb7c401ecd7206734481bbb3706d1434cb94e4a6f89c47311bf1ce396ccb6e00d860f94e377d8250c5ac67995f56375c877c5b3dd2e486e2adb2ad72abeb91dfcd491e94ebac4e0db7c6fe2873bb3704f1cc6dd4e39c73bee22f3ddaedb45677daefb1693dbae3add5fc52a05776d75840afb50bcdba9df314ba871b77)
(pk 9 26 0xb4a26f9f972c66f4987b7578abef141ae65b08ff6dec6fb19a90c8a47936ad31129e27950548eef89f9a090f855487f42d702d6ea16b5a7f14b8d8d685b91739a9415aba37d2fb0c2b73191e2a9722b5c539a7f08fc19159c67d84e187a251d97fe23d6f0fdbe569ba66a14b85aa4b636f1c7751ba8dd5abade6471b770cd28b6558d8a86eb7798b5b2a1521f80584a9bf9dc566d16b480b3296de62d1557c6d39b5ae5c45fc6e04b5359cd7f50dc62a436c8dae41a1fcfdbede1bb67661b3371b4a721b966f83e2ad9508d9e87e46e3f8b4867350b646d72afb8a48bc0db66b96b6869dd0858fcdec40d6731686a216ded439974eacd7e23acee362f1846f4a6285a2b373997fcd1e988da84e2389fe15afa73cc7a5e1bd95cb4a69f940be178afe39058cb5f2c8df05a7ea4c4195c9c416179b4b8d478e12434c476366bdfdb2af877c4bf9643f97b8e31d9cdeee45acdddbb)))
(br 214
(pk 9 22 0x65626f5139eac71b33f868837c720994ae6835dabed73bece5d969cb9bf6af0908d94dc36475656b49f78e49f28b59a11caed4adf32b684ad05579c6835ac57d6b9ddc8ad1b6cf961b988eec556857d9cecfb078856b134a4c55429ddaeafd9ae329c6a5cfa13cd237b282658ae1ff88453b6f2b6bc82a0caf13da4243e31413b9445771e384f2bad349b8ac6e5799e59b12ef3c62d7bbbf876375d86be87624970ed2f5abb823573cf96cbec6fb30ed332dc30dc138d848685cad36636c41b3b66b5da9f231b950b9671c0ddc613eb64da8a3aebb24caa7cb345acc3f437d38c46f861571daed3c14b9e8511b11c09d92ebec513123e1d78c7e56cb837cb3079ae50f4257682977d3659a65510183401d6996171cc29946d61f4e90ed9c56d9c8e09932b75c154695a4773ccabb30e6d510079a0b08624ae07f6b2612e79f6ed42e599e3b6b885a0cd93182372a3ed6f1dbe1987645956ac2c7d58ab646927cae8b0c7bbedb3b11cb967720989dcae0ee087de632f1d42490acb87fe2152d2f)
(br 173
(pk 7 25 0x1bea54a0ba4692a62ccca2ef8c577cece90f8610179e2b491b69df56184ee5b07cce315f3c62a2d6292dabeb707c1b0d059a477a70ecad8f9bdd2295c6366bb30dfe78b7052834f4566e738d3699ae357dff26f9478f722b8fdc526cc2ad)
(br 198
(br 191
(pk 7 26 0x106be118161a2ba49286a4d444a4a9247c102d331700c722507b7c3aeb975d1f7982f7f15a972c83c44907cdf2971621ab4e2825e7b53f06c7ea172c1e4a2ae26fe913dcf07adcee93219744e659bdd2051f9298bccd3b320fd89504571d979047ed974855bcf477144a97bbfe44257f6d0d6ce05b88d47fdec1f4db9e6d)
(pk 9 23 0x4a5048a9645ef31b25586bfb7c76d992a09245a39522419046c16ac5fc95598aeff2c5657054bc7ef72d2b2c32cae4576466059dd88212a3b14a4852ad284aadbefb279a47ab39b3b140baf8766b80c1ea116988f4fc2f2511608f4571a36739fb21682c12d772d5ea473f7bb95677208d1f87ca207baf764f25e200cc46d73c9e2a313662608ae290f0da5e34b962bb9e478b53317abd246515c5fff218b53d2bcfc7c8f455b3248bc6d5c9dc01b4988e46ff3d07647a34597885e776cc7aaf8831dc6993351fdd22f578ae3f73c5a1fb8c5b1a5bc17f12eefe822396d26842cdf164f337cc45910abe360d9e87b890afcf14a8f1c6b04a7ade6b2ad38163f7115c3f118692a9224ad948aefe151f94f3c124f2bd4b7cd06e787ca123c47b16c94e4337c7a0f114451b367cf120df12bc24ae57fd855de09c47a3fe386a49359be52d71b6ce15292c8df32816d72b87bc75fc9337c929423bb8a3cf36e61))
(pk 8 34 0x470a4b8d8b7f108ec547aac69ff9c3b7528328dfd5f152483e0f0d3775e3b7bd8a629e8d836ce300fd68f4e6274e03cc58a3630b962b2b95a77c576cddcbb1be696cd58f75c2b9bd29bd84896ef8e148d9b87a6997174a4cd2ad3adc1f1bb8e2723c24eecf0df856b8577b06b5d9e018b46f95ea5c24a29450eb1ad9891c7ad3baedae766bd7ce3ad9cc092283de6172b15338c6cef9ddae080d13d44ae0b5d90637f0653983293983e392dcbbeb122b0927b3c13d22ea096abb18fab310296dc75da495e6e6bf9f3ee47ee293)))))
(br 112
(br 89
(pk 8 23 0x3750d1fa666e75fcc4922f0bcae1c5393987d721adc31cccf504bfb48f61ecb4b76a5787b1eb57d9e403748b546e7d9834ab519f9b39e8f636775cf15cb669d9987d73eb9e9a6ccb6b38e7a6879ae2bdfcfb822e36f98addf66f5087f822d1ea8cbc680d563d50b964771dc5ae3c979a81bccc921abf9896f0e2bd543f2f1bbaab38c2fe3b9f4730ed70798a69c47e82373552586e46f6d72cf470b70e9b15d467b0baa3c3bed36793515ddce7f2905f636ae5f4ee59edcec0bfae5b15c1b0a9a7f948d15c8b68b7d7d9da0da72df8e799f8d7d557b815d575f94b70c96eee1664d465845f57c54b96f3ccfdf5a6cb6772bc7fcf39a4c57738df668d0a9dd72fbb7c3a5)
(br 124
(pk 7 17 0x15f5e4aac5a37fa40a97799244a24ab371dd880b0449417499e152f73a8c5a760b4ef66166d73b1ba0fd1ac98c4526e8daf79be96cc383ee5798b4b60cb67051b9f85ee537df5f198d368b)
(br 159
(pk 7 15 0x3b2ddd28f942bce16e0cd9e142ba3cd2293da6cee5875d6ca5f1ae44e56735fcdf348edae77b767f3b7c0e3707c86f8cd9d75953983b1a2bbb8d7c390f4e4783736e3d7854766f9496c8b63)
(pk 9 33 0x57ccc7b1534876393d29c8b2d86ee61eb7c1fab0ecd4c4f5266915de65bd986ff6b90763dd1cc62ae73996c6a4732b1469d70ed7f798465b5c9bfc704f3b749bf5a2d22cc6d71b1264713ebcb31baf3946d22f7996c8b5cecc571472ebccb7d2731eb9cc6af13b5c4fd574e08f8b6e6b9cadd738c57e24d3bfdb782be69949b23a9003348aeea8da70f4a73986f60ad7ac1f2b3ed7bdd1533cb38b5260bf5a935c6238b4b3a69ccfbfac3b1b6f34e1ba3254f0ed4831d9beca3c53493436de4a970c25b0595eee51cfb151691774e68569f7ac6fd23304757bdf1ad9c2fa4c57151eb663b6b2e1c380649acd36af90ca32d2289c8f319ab55367e2d70eb2797c3795229ddc434571da6daf758570b64edccc257edf8e9ad3b143bb7c5752aa11b7b519f76e7d9506f0933e722925b314635759ddaea124adcec6956739367699adcf4fb749a51e1d9682f9b3933d60c935bb4876577da6cbaf8ed4e5b9ee8fb1a0dd9c94769b5191e2d3a74f720d96fc745fd))))
(br 111
(br 139
(pk 8 28 0x2439ac355a25c7e5150afd137f7749b3d115cf0fb847f39e6ea0937af9fced41ac669dcf07c55758be3694d1d6e43395ba0f8a9874732dc2369aca5d24506e8c86fb764d90dcf2f39c6e6783ead218ab84a40b5e2ef9fec1ae22aa1cb33955f3326f9ea3b0e019156e43c51abed747373d5f04dd0d5ca9827d6a52b1b436bf949746e0dd59e4fc7f0fcf4b90dfa7dd7179055afbf65df481bab41311b03c69496ca673ee5af5e22d876aea6abc6e5117cf50ed9d86b76b24539d1947e2ee0c6174f1232a29e59a1a2f948ba9f6ec2ff11bbec4f531ed6e5d4d)
(br 121
(pk 9 31 0xbe5fdf5dc1a7e4aac55039660539c0faf3d4f72a85c73c83b9ad24490c4e59c55039949a5d152cc0bcf014ddafc5179836cdf4862a5d03a84b371dafd25d673e1a6c8b4877d3716824a7ac24592b0d5b945a5cecc7e0f771d9ee89254b96e93684b3028e9e797b8e16be9b9ca7b46278915496cda728928bc0316974b3038de6e6cd4814434df2dae21f12bcfe579b44b4203e28ee1b169ed1c1271cd68cb9e703948a9f525babf8fdd3920ee92e91fb8e1abfa7a85c20fb4c032e8b4d360f9e5981c0a22cf49b3f8bc6ed390d8aa6711f9e5f58dcadba1a436bb18c39cf4e5371d8b6e3669ebfb4c47dac80659abcbaa11e90cd4bdb5c6ec516adda769375dd546b92696714761ab2cc7a393eb01b9c86c630f9f6730d4cc351a2c26a8c7b471b4a5b3716cefa2f1bba4ba6a5339f8643771aea276b0f4ee34e77d3bac3ae2198edc12d76f6b769bb)
(pk 9 32 0x293ba481ccb6688a5705f44aeb25126bd7f178adc75b39d942d3f93486151f4a97afe13d27d579b8679dc48b521c35d27e0362a368e4e6bfba4cbbaa3ab1b8145e452195bf41e4d5d61f26c7753fe19cdacef62a9869c7ba17acee50edd5f1b8e61a6847a395e9b01723a4bb8eafb1ec77d9dd661b8f4628f5aa1daea36939ea39b82ca8ea1d769b15ddd46e7a51cf1a376ccef92b8eca28b754703d349bfaa31bb8e7a069dfbabeb7c69b71d15a8c39b0be2b7665db51ee18bf775518b962b83c77af74becd23bdfdf4941a7a3ba18dc1ae7a6cb3d71dd247b5d7720be8d16125342307b25aefa390d5cb884191546db4a3d9b55253e989660761d36435092816d915411f608ad24ca2413d22d048b576d75fcd49b47cf0c25ce69cad9df41961cfca39dcbce7d3b582e5dab27a847b7495a7ac52ccbffd9a40e3b9b8dd5145ed72919968aae86a57d257f17a08ba39baca46efb0a225f7c7f248aad315d5e01e1967771a87cc367b148630eb4d6fb33c2468b4366d63d12e933c8a1a07579745a4f5c117b148655aa95a8b3fca98c312d9929244517da0d83a38dd8c39d41b15bd5aa316848dad77db7)))
(pk 9 39 0x11c2a53b351c1f39c12798b6e492996c59d8c7e371b34b8489fe86da6e3be373ca5a8733d152799e491fb85a6e781cb6533339e5e3184b652ed30394836435fdcee5775cb153daabba816a1cbd8fe2fb8ed394947e787e12c6e33307b3390e30e7302ca57f2b998d39cbc4bae3b8b4a86fb38a60d785588135e7b099b1a5c1f87749aae46e624523c62550486e714e28eea6df0b5a41dc77d71f8f65ed9b7b62986d5aa8ee3d2b06a5079246e1cc9ac377d5f72b75a76aae3b964762ccc2a9454c3752a8b5e15a30aa2c0d77695b98eec1352420ca23d884d26bdfdb303fdd8d9f836df39eb6977115bcfb9771dcd5f1935b3699a4a66d03beee7e36b929b9e9726ccc1b059335ec1df654e0f9a4d4e72f8f6e205a669e0279e2aee3dabe566539ea704e78c228e36652686173ca68a15cd69ce796b148346fab76b14e034d2d4df283508bc69998ddaa89c86d735ca7c3bb1dca860c6e7f56bbac21a436b94e09332d26d3ebcc6a3fb2edcf27ae8179247e5be79998c0e274b83ee7948a855f6c4af8229efe256b74974d2a335c9))))
(br 166
(br 60
(br 112
(pk 7 22 0x57b66ee631babc0eafb8e393722c1efa9723e6670c98a723c4631ff8bc2ea29afead6427698de4c0e1b8341d8cfb2fbf1cfa4dd17c5e453d1cf7b09c60db9e636eb8b8e4feab93992b593a66607579dcbffb6bb500691e4ce64591fea7abb2917a0b0efb5781cb47b)
(br 106
(br 124
(pk 6 18 0x538fbeba2a38eb7c188da90c2fa124e6a28eb8a455708b2a38ea5646e23117a4ac70e88ed62d14a51be53b63bab7de6e6b9)
(br 44
(pk 7 19 0x1b936cc1e154eb88680aa3e35cd82dc2db51cee25e38322f70d0db5cb391604c9a719aeee51f065474d8593a25e38dc8eb917b4506cb63a373ba6c0d8bd91c87262a832a3b6c93398d159fceef906d5a59d5e371d683ff71061e3837724527)
(br 194
(pk 8 32 0xff73d6d23b648f4bb6d07b6600e08ff266f10c3e284160fdfbec27691f35e23f143feaea6bb753184e37d5bfc1a26f1bfaea4db7883dc7a7ed990df60f2937147c3ddb4c707ca96cb750fe1a20fbfdc4b6ee016f9e38ff6fbccd5f6fa12af348ddc47e683d99ac0d07b7ddc6aafa478c73411fabca4d769568e72e2b6b07989868b7095e8f1ba892b372348e38ddb2a122cb302b4cc68247297d9a49c865b6281ee7af363ed991c1e08f7e6e976dba71af48a3300df1b8a84b302949384a5d0472d370a8f8d2d65a45)
(br 24
(pk 6 25 0x36435c28223ee84e6e4a5ee7d0d179d63e76c51ff147cb46f88a7ae657dac1aa45de3c9926ad799597b832d2af7da8e28b4ec61757652732f79331d7237c4777)
(br 86
(pk 8 24 0xdd0465b6e9f93d5c8f3239475b064dc5e71e0dcbfe5422396d472b0c217e832b1caf88e392b0d12e43c0f2da5064ff1adf3ff6c51f356299e9b3107a0f1cfcb748eb91e3065b61baba90412df179d0fcaa6184761958e5688f6dbe572c52180dc71b9c75b6f856df6b929543d2d34e9cafb1f2d817b928b662d348bdabaeeb583f23868e9be05a90eb7304958dfff03263fb6059e905a4d98169439d5d46a6e096da92bf471ac7cb7d47dd14f1cee59)
(pk 9 26 0x4b046116c6905bdc763e41e19322cbfc53b8d4dccf24c7c8bf8e1fffce3a50e9bae5be02db682e472b289cd473bae435492612d60ac9e4cd4cf24cdd8ad2af208a2065588f90c0b01694f40830c8c20f52e3e69f886b825ba38db937f894f917bff8edf31f6b8d1dcdceeb5f861aed88e4bd6d3d7c6e79f1c933ae2775cee9c74524cd62df1cd21fb7cafff139f269dcc6bcd9adfe71f0ca251f579a4062d87c6f8fe6e28f8b7c74588fc516ddd722da2a78de2557c1846b8b6e4cee349d126d2d635375795a521a377f9cd72df0775f148baba8bb57f4e6386fabe6dadc9927ba499b977472bed26d94cdb575159d22d8a1d4518e633b8eeaff1c83c4c313d780b1a579a4d631c6e73512a86a071f1c730fbfdb27a35db69c6e6b0d4aa513b26498fe127351f22c5e22bfc1fe4ce60324cdc95beb92e4b6ee22d8fa4bb0de577786973efa3ccf2fcddf6410bde4f4ed933dc716cdc721eb6aea4e5d98e1bf09f4ac1e1a39296dae5a83d019a7bf1f87a6ee2d5d463b8e6afb4a035b612ac7252e3a093a8f87b8a458e8ad1451fe9127c21bb51d065475cb4869936b06e69afa8e9750b8b6d05723a2f23d764571f744e3632d))))))
(pk 9 26 0x2fcdddfc617da9671b930a8711ef217f19b5927b0c63d7894c46e4334a095edf047775affb2d8fea63fc6cf657e49aec9c38df03bcc9a3d046d48aa1c9ebb34f1c35a79ff335db25c723c7b348911e71cf66b6e01ce3b539846c2cd66ea31cef86ffd9235a9f489b82c3914b60d26db9af9241fb2bcdc17ff26d6edf0aab7c316f591be3d98e619bedb1d0d2b4cd5edd2fbf06a6e56b7c5e47b6c3aee46fcbb5c94d93fdad8706bcb97fba724379e3ecd3531cd1e71d145f11f05926489ff73d766945857fe0f53cf23c6ad50ec383e3f91f5ebb2e9dc2af3d36578f49c5b9bd043e8f4fc349f6e945b71f4dc2e786cb6fc3d312f0f57e5d08d333792be8bdcfd7208bc7a096a29af31c9053e19aafc7f1e33cd781d87096bf5d765d138d924eb723c5bf62fcdfa43b9f8f1b849a129b69cc41f6180ea614cf7c53d386cd3ee85f7d9777b9baac73b9a93ffcc35ba28420874f5e3717c9ee9bf7d1e45c977c9cf7fa3c95bec693)))
(br 66
(br 112
(pk 8 27 0x3a4c6b63197d36d38ada1b6daf210fec3b6b8d73b6ea4789d8c308c70ef9e73fba877823f1b947c1d759c7c500eeef23ccd8f2faedc8ee22d8bcc69b7d6478b5ea1847a69168f9f9628b6f2b73a6b8f6118f5ff260e7949b8e52563a43b944e2ca8e774dadc3ac62b6bd40b0d91ee2e16da8a137058f5516123841b8abeef0b77794e6f5b33dc47436e79e526c391e9b74bd477bd8628149c69b7db4cf2538d9d2ee3f51c8e5b5b914afedab973)
(br 106
(pk 8 26 0x3908f6f949dc8e2f1863f8d9078e27d71a7c3179159c61de4549eabbd637cb394a8f8a4361ee18e5e6ff917914b231c6b89dbe1251748b6e330dc737caa24dbf5a63f2e71cdf0c220c0bbb6eaa12e915442c867757ced27c57237d72c57e52613863b241947c5538fc4933c65cd7c7257c7ba5c906593fca871be8afac1921876eefb3f2b63756189ebc36f915c5733657c24ceefb1db4d47c6c2bf8677d75b14ff2366ea0f2f7064374e2a98736473f21065b5c915cc6f90448861276ff30c766f939ae2759c3d08edf47936597d60993349ba876ff3fc97bc569827ec77f4836937334e13e1ef59b6951a777dd67f93dc737cfbd71b9a45ed35d6e9154e3314aa165177b0036f926558f8766ead178df5b16bedd263e78c5059759be932df3da75c9d)
(br 100
(pk 8 23 0x1a5875563257ae630d7db898624ee54c4532aac304e1370367e5366f4bb0d49edd214cb4f437279dc7b35ff8b620c972ef0cc312374cc9e2a11f0eb709d612a87b92152788c6f6b366e1690f6c94cc7a379bd5426f5515091578e970c2b77d8f9358d8be2735c5ed64546efb3baed6e27534cdbe0d9ff230f86b08fc8e6f8aa4a3725fa632c93fe4be37b88edf5b8fe99a5df62fb26be4bba5ada373785e5b8c88ec3883385a44dc65af7b055772612dec6f9ec23e4905a46f9fadcc9fb73)
(pk 9 29 0xc74cc470a90c1db7c24543d97ff0feff771de6c23bfc745f20a9d3d8c823b1517aecde67a6f24ff06c9e622a43632714d3318d04aa530cf3ff153713e4d8a3eb7e32569ec2b5be567637dac7a538f62704e7bec569c9e90e67ff9fee61ee4f4825047a5a04dd8b43b3d4657436693147f4c7aeed3ba4937309039affc5a9b478314eda623fd2534ccba177713bfdc2c341168efae678c792e54d9fe8f39a4f9e233048f33ca760ce674b5dc729b1505fedf319cf1b9cdae2f3799e8c86ddc5efad756b8e2fb8ba463bfdbe073b14c862abd9197f8dd8aba179ece7dd8769e179dbbb88fdc247b7b298ee6eb8d85b660f1381ca739e54bd93c8736998f383922d09fb048b603bc8e8f1b4ed54a7fe11c631ede4557daeb7d6d55a7299c33313b7dbd8a6fc926d6412d1dfe339a6edc1b8ec1e1a1857274c6d3a6c25922d618354c7a3bdb9cdbd9e5148c8be5369))))
(br 106
(pk 0 0 0x0)
(br 160
(pk 7 28 0xb47c742972a0f94be8d978ee5476d934724a49ad933c7c1dcdeda2dae4419047ad6d6b2e96da8e4d0836daff2dbdeef9054e0d8f6ff6d9f9ba190eedc8255138d876b2fa12538c737c7ec36ba669b7dbe35b8bf7189a1eee1dbf2e78e7eea8e5b45)
(br 84
(br 100
(pk 8 29 0x4d8f4b30298d7643138fd86d3b06fb093875c3d6b949677d80b2dc131d7974169eccc03adff919624d9780eff34e295ccd90d5aff31d79b8d533154655fd24103235433d6dabebb157da6edc6ce688b72ecc212ded5a8cadda48251f1e9aed47ee9c916d865236d9e555a05b75d23d49933c92bcbcaf0b7b33dff0b67b6e550fdfe121a396dae42d0472db8df65257b134b25a9075d2e2f14a664d13737b6c5ed98fcd2773fd065c59d075c34d38e4d486631b5bbc6414d8dc5470af677af129545543c4e499785f335b82ab5ff6f8b6930aa4aeee933daeff13704df3ee5dacd78d26fa327e094bbfc2f926b25e352d1a4dfb76b)
(br 113
(pk 6 17 0xaffd7975762f23df60f8fd5f29c6e0aa54a8d121be31b83e1aff6f80f266913fa49308705c21a691d9549ebb5b)
(br 88
(pk 9 29 0xa9346b2e5be3741279334b361a6cd8d935e6e84e593d2b50be8dc1274af2ad65a6071786f17fb9b26cafb7e08fb359b4a3571f1986823b06f8d3c745e43410d9e533633b1471a906bc8e1ee266d7207a50d08ec67de48372b26b378c72db21a908e1d974a49a277d1fdc2539be57e4cd83e1acf0f5b32be0a3c7d91e13360ee6f661a82d24137d5a6b17a5c7a375cb17fc4d08e2cb18aa855f34ae5ca15c95b1bfd21db4c55a90d86d3139e4df2cdae5b77526174d7b8504c50294eb8d040ed36b9677613aecafe7b84d58caf9980faf1da0e48bbaf678d5a462d79a4729990d928f2be539a89d0592e19b0d71586525b35b9e7908764966d34bbcc5e1723d74aa1e44b591a9fe4c1235137079e5386f336ccc67775e64b48f5d2091503da96dd21a63417f90cec1fd7d7c4d88e1b5e637490c947f1db7f7ac39e24ed926298ec663fb591541f29cd9876072ab849e099b649a43b270d6a412cc0a27038dc9eb909ff209375f178ab6cafdc86b592db7c791cb9e05097d936df4780357f48f23df299351f)
(pk 7 30 0x122d6cc031d1fb8ed40edeb6bd6625b4b94bedd2375d9b3c18bd0427b56f8fe7db254e366d4aa7f9138d74af749d2156bcf7db636958f2df13c0d16f8ba5c2a9d17b749be371fd6caf47834af97c6e3a7925caac90722ff81f1f18875f0d3b579488ffe41d77d67fb7cbba709c6619a91cfbdeb6b9332ad789c0ee901dbfcf))))
(br 80
(pk 5 15 0x556dd24de1c639cf3b5b849cfdd0db7b154d66faf1b1f)
(br 146
(pk 7 20 0x18f7e1e2729d718244304a2976cc729d9f97e122a2ac679e2d854df2eafcec1eafe1c093dfd6d1ec1d9366c5bc39df1b15edf999cf0d9df4ac88e308364d17b66dd288e9596d5f094cd1e17b67d21ee4c41bfb7)
(br 180
(pk 7 17 0x6e83b37d5af8f9e185e626dca8fa4dfe31d42d871ec1923d6cc5b757ddcfc8b30bc58ec631830ad968093b5791ee97737d42ca715b5ada5b7f9f969ddf076e16cf9ee927974df03a43abe479f969d6e55)
(br 74
(pk 4 10 0x23c8fff27df88fb703ba45bf7bb80e5ad7)
(br 98
(pk 7 20 0x1b5dfe0edddae0f8d3edaa578c9b671876243d2d34eb611ffc6c374d08e709f91e122aff5e377c6fdbb0c551460b5d718da8e4785ca55e2f34e5af31aefaf4eb62ddb8a4aa37c5e0f7f94bcca72d8dd3460cfc2177091693f1cffdb1c72bff4edb61b96945ef2b291dd3457fe5f)
(pk 9 28 0x1bf367755c825ca5d17f3cb911da6309cfaf1be1d7724df8c2ffd606c48da4aa16b6b0e23adcf4b756ad9d9859cffb1eabc24666ba94a8cd8ccdd55f5fff87663e3df9efb57ca9cf47beced8757df47a171c2c39b1b49e176fb4cb6f8cba1be2ffe411241479fe1e91c3c9b2726cad3717f3f8e4b1c2adf77ce7b668218e3bbf50e47bfd8bac87f2a43b6eb5c4e59adefc8f1c37e63974af11e172da8762b6cbcac6e1ecf40a071d95fcfff0fe79eff70975b6ef9545fdb91eafe908faf6bbe935d22d8c2b957c27dd11fc20753824bf73ebdc2708dbedd247add5f9981b239057e5feb9bee123f9e970dc82df1edfe77fec2a9f8b60f748f62772bfcbc099bd997e2aba55ea739e822772ae7591bf5f8c82db847f4b8a91e2d8387baf89f8f6edd1baf3c238dabdacba7de1ba5f7fbe33b29c8f036639df6f96eb63bf19154312b5cb5d05f196cec5b5842c3b621ef9ba90edca2ab7c2f47ba79f78c179dbe8f7dbd8062708c0a3d7f91e53a7)))))))))))
(br 86
(br 60
(br 109
(pk 8 26 0x7a138f405fee9cd393f53b8be2b96d7213d8fedbe0933dfbd2d4e6527ddf9a71a771659a5317dc76f8ae5b14c5f15c921979a5cdb0f1bf86a118ab29328b4bcfa2f3116a5c86562799e257e2b52293738e0e49b9c11bebf1683ccf2181c6e2709498df709445ab97985cd4e6072b291bd19f49e31dfa84a57f15c873324a680e526ac3d98771defcbcf63d45f49b7ca6cd1ecd7776b)
(pk 9 30 0x4cf74358d6d3badb07a0904b469d7374615f9cfd482a60b7d2a5de62a98c6e3f6d8df3d748df28fd618cbba5f838d48e41bf8a5e733094fcbc7be38a397220c3088e57eafacd5b38e2c9ad76cd2d9dcc6dd4ccbe0afdc9d6adf56eb9cc62f338c825a3dfd813fa95bd2d9bec16e38b542c00cdf03a85f6bb1682c6ddd668bc7e3d8be633b99bb69995c15b7df4ce3039adce733bb1f6f59a801fab4b677db34576dee8d05b330e95db662fdd018aa372d9ba9997492d9938d7ed22d29f5359d0b43edca080c1e3d1b547f53d4bc7e37f6c37db63f1d018d1ec00f65282dabf5370976cbe61f67133d9f34ee6a2b85ffb4d864238b6cd1e969cd5a1a4f17b66bf8ae6b7d9be3a9a05a9a7599486c54d86b97ac37d46ed0fb65b15bcdb21a52bf81cb62f359d30f9c6b0d73816e3e9e4c82a353))
(br 106
(pk 0 0 0x0)
(br 90
(pk 9 33 0x5e69b690e6fa67ba6eb295adeb164eb2d97e743ce696cb69f5045e6b3179576164ca4911c2fdd35df82335abe51f3acb61e9d1b969badb7e40697a5db77e6a526e96b0caed7106fca73589666242d1677bcbf95c74b65e1249cccfc8b205949ac95046fa736d8c2fb747bd2329295f998e8eb9b1aba8ae1a998eed8641308c4f65d2f1694493ef7481c246e9987f2a4324e6c1897eeb7c1b5f39afe1ecadac5f2925129cca4cbb61be357f293ca6cae19a5a5f5bc382b3333cdf56948dcd9c355f2d9be94d77241fb2ec247ea60d3c1ab57c196e9cd61568a7e81c7a3ed875c679b926fd332e85e2fed9bd7f6ccd6d9cb6fa0c94475924dfcd6b8b2ad15c3dcd97f33291b9f933a32ed7fd24cd8c36a6dae6bfb04ed9dd8931536a61b2c3a0924d637f6c31eb44f7ed76ccc6e90909c31f662d6b8f5f6660f6de6e6ba1eee9c3d849518adebf04387bb96cf9a6dc871b65f0c81424743d4d84fd14c2fb6731c165fe185f2d964fabb1ecde18e0b4d9295c2f9b8ab53b)
(br 66
(pk 7 26 0x3be38949a2d996c7602e6ce66bb933521c5f4731c12bfa714d20d9199ef93077d9f940b6466e3a4cc65726896d5ab91a4d15c663379a5bda6eec5deda4bd6ee5cf1ca62d5199bada3b95cc648362fc651df5897a38aa3715293588eeedef86a688b26369ce8570c818419b931c762fbde2d3f22a9ccb6b14d690e71e689efd54e71949ad8fcdb4e05b23315fff5311c31ce8fc90618e35262bfd)
(br 89
(pk 7 27 0x578f9ec4f7ee139afe7d8a47b2b2edfb7c139787c27998c67a7db3cbf690ecaa4ca65f9dd1e3ba7899b7c4877d23e8904a6d8c7f33d263db7b5c6d723df7b307edf3df335383bdd6b7904a52c7cfc7a27bf1ef9449212e129db31fd262a7300c866b2d006d434ef)
(br 119
(pk 6 29 0x2a9ac47c1f2e8fc923729ca6f22bbe84b85336cc344ebf9cc76e96f67dd1b552fcb405bbc5fd19dfa735)
(br 84
(pk 7 19 0xf42476099333c3b43410b55a19d8adac5ee38effb826a16ed8df3f9343f98c5a3de90fe4d228da4935a5c0e56370c9047b726f83d66cd1ac073b21968322cc0e9a1ff7ace9019e48a746ce0849e47e2d1d8dfd3e187ac186396947cf2d3c51be823b1d33df5a7ff9fe126b57cb6db37df6e3a66219db7ad864f2a359b)
(pk 9 29 0x178a8c700cf662d983c4ff6560f9360e05708ee25d2367a1c7b171dcec8f1b40e3c6679068c4f7e376cce7fe451047602b67f495dd466b39a79f6bf539b6c393c3f1ec6e07e39cc572d28c570573b35eec8728d064c3d8b40e12ba0c71ed4690f7e3eefc775bf51a8e5fc729d26de29d2e6f6d98dae9315d71b667d7737ccd0f70ccc51ccb469a223be9465f8e7fed7708f66f8060f974ed052e51a9f74e38c25b7d69315f4e073fe7fdf97bec7b22a6cba6f3f85997bccff82fa4503efa5a0bcae65278b7ef142f09127fe2ab065987addcdda1c51979fca3054dbeb359fe2a8aa6c1cd3b38c2ffb374b4c674fb3e8571fab7ec47d336f9f69454ff47bcc0e41565d699a73a69cdc2a5a08f69c5f27979be3bff3da4c6f87ea46f87b4d374e9b6ca2cd6dae31a10f6943b8ccac98504ee5e0efec8f9612d498941cfb5d05a76824ba6f339df825599d9740e1d828b44dfb1b8a97e7b0f726292bb7fbcdb20df84831d3c563fbf1dd21c196466c5184ff82facec2f8effea3832b670bde74e3b0fa71872fecc66adc99ef733d))))))))
(br 182
(br 84
(pk 7 31 0x73ca3dd37c955f1a17d56d6dbe34de9dae3ad344b618fc7fe494b9bdb2e719f95e35d92a320f94d1ba4a3e5ee69271935ac6b37dddaa827776bb503b6a0fa5d8a478f5cf411b9bf375e36682d6af6495fcf3fcb7b6aa5437dddcf22caf3522ca90d925d34a66bf8dfecaf8ee36563a5641915cca05b4e2d7f86bbd75b67)
(br 100
(pk 8 35 0xbdc368b4b81d8cdbdb7bef8d7ed65f6c53b8f61effe68dd6eb57db64d07c85d5ed63614faafd59fe4ee3dcd9bdee9aeff2f8358da876b6b149463a2c7b3bfbd617ba2d47cdb46106b297dbcc6d6aac7d5e3d268dedb344def4e6aa69ebfc706c45b58f43087e7d66dbdb8e4aaf5f8366e37cbedd998ae4120fd94e7db7d333bb7ad8a0d8df41128dfcd29d7e8231f9cd4163adbd9ccb6184575ee66eaa69ce7ea3415f9f67099e9cee1ac57fb7c2fe1cb67302e8e0d9b39eca217ad765b2b523363318e671b7aca3e998f46ea36aaaf8af5b6c5b5acb15a765)
(br 54
(pk 8 30 0xffad57c341b530a02cefd53373d190bbaf8dcf3be267dd4be2b96c51ce3fa8ae9b4596f7b37b083c528c34e8bdc8b7a8ae3acb7b317baada7f8ddc74da8e99b29c77939cd7148ae8ee79d924999e9be7a87d1ab4e74a73d7874f2dd15d92e7b9c825f24be33d66daee11213dbe738502ea762315c759ce347aaf2decce77a8e995f1b147a37e14ffbf4dfbce7877b33c92b6c5771daec5e9c38767b0696c6f84ac2737c682bfb6649297d69b17c865d1bbfcec30b8e8a7389667aa81745fe72939fbc94308aee7b144e4783ef51a85094ceeb03736248ac0a47be8166f8b609d1d9afe57b5c8a05cb9cea7dd0b6149b52095d04fc617ffc57ea7f9ecff22a564b6afaf1a66bf07c6114682363d83e4323dd28b6b)
(br 164
(pk 6 21 0xd9d3449abc679738ddc851a106058efef6aa65758eded378721416bc6bb73c3b2f9e59a1bc388263b3ee8f79e50ae7a6f0e9c60f987d5485deb0168b379245b5b7ce51f)
(br 30
(pk 7 23 0xcd3b8e7d1cefabe65077c5f37d5f7750658a6bcda3cda68b7b19bf6a374a68c2e1daa8288e994ff2dec5fa3cddd6d64342d914a75852e3bfef4d9ae7f016638bf56a5db256d22ddf0e61dae17c8a249277e79ef5fac2d98326a7b62e68f2e69a2c7cca375efce4ded82564c49afcabf9a5163ebac20ddf8e4e3)
(br 112
(pk 8 30 0xbffa90beb9a185ba6ad9987529a21b154cc76fcbac71d622c6af19cdb399bcf26c638ef7ac00adfe9464bae15fbe37f8f6071da6c5b8715758e73452ec35945fbb916e3938c36f2075c291e6a8baa8be1afc7f56cea386117dbae7d19eae39aafe52badf19ccb66551cef8616eb9ecd17c03428f7bd987d6415fba342b6933976baedadaa3367ba6ccf60caf73f26ce68b9ebf17e2d5db7b3be458f6d9d5e0f8a8d13c1a7576dd54603f3cf22f9cdae57cd13b4de1c9c6dbe7)
(br 80
(pk 8 36 0x1bdb9e3db248f3557afdba104acec83f5b364a5cbf3d16bcd5ebf8d1ddb3fa56d379b5ca773c3bfad79a4e6d9c97a4f53f81c5dfac647b649ea5a6ceeb3cefe1464ece731d7994e37c92d981c957f0a3dbfc1b772dcd11cfe7a32085a2a6cced7ec957f3cbaff1298e3756939ddf1ec5b776b00309f53981cbad3151d8dd43b676f7aa80b0d9adce0dbb9cc75b3a2c74b9ce7d7e7bfc8b37bcd338c0ea31ef1983be73be6ead550ad986b27b67ce555ea32ebff5935cefb9e77648368bf8c9a334cad5578c42094bea5be382de7b5756aa35c297c39ed61bb7c6b5d6aac66bf3b8ece62beae3a8e8e0c79c8659a32afe79df4d151cbaff71de4a39173787)
(br 154
(pk 6 16 0x15f51ba70f5bea7aa9328a8cbbd9c2f27d839a96c22ddc51d1e6dbd994ec16b34b68b998c54a691bb19a68b6d63e1b3557c9c67b6aadeb)
(br 106
(pk 6 25 0x1aeafe9bfb671df52f8d5f249ac6ee106ced78c541d6bbf2526ba30c72d398ae6daba863b29afbdafcce36aa185cf)
(pk 9 35 0x639df278dc75dc8b64afe2a998ec5f39b75bd9e46e97d8a6a77c2e82049be5d07ce78b8a9a9dbb89e15e70ef9ecd02c585df5ccad56bcaf73a3c1757962bcc639332f934cb7e39f9e6cebd196aacf39ebf57ef63edbe4abf3d9ce4dc664139d05892974af3521975bf0a316157ed215458ad7e3db4cd48f73d18f92534a8f92d6266f8caf832959329cde46c5f1bfae1def6696486ba4e9538b57e77cabaaeb668df02e2aa77bf16e699e64a9cbe9b6aa651d1babf235c28177731c13097d5e0f4645a3da6c2d53af724a14fca5652a8caf5f8dd4ec5abf8ebc8465bed68b14e6b5d1767bb319a6b6497dada0c86d42cac739bfe52b27e5ac85662bdde5463a6528834d93f28c8b4f2771d83ba1ba97c1635c2948df9e6b848f4e697748b57ea166797d460c8f1b5b57f25f7468e12fb7c3757e5beea3ad42d5f2f98e3bbbed54ca3a1b0eeeb0b5e4499b1bccdb7ce37c85e79dce73447c65b6bff0f253a877702d191ac9a374acbfca5f6bc65b1968c34e66ff3c3bbf649cfdec5ac66e96aa45d1f0e4280b1a5d50e42ef6a164d4ac994efb597d6bad7e7e578cb6af9cf57ddce7d1c39d5f3ce7bb9ceb65fd7c639df31791ec3bfe45b1767))))))))))
(br 72
(br 56
(pk 6 29 0x159b0927bedefbf6197486fb289df0566d3c24a3e0362b9ed707f95a76db671bb8efadf1ba526c394c9a2d)
(br 112
(pk 5 23 0x171d1d0a90e824f6cc4e6bb1cda66ff1ec9c6478b5d2d31549b6772916e7)
(br 105
(pk 0 0 0x0)
(br 109
(pk 6 20 0x3b85e9078f65d7d0da0b594871391e136fc5f0ef9e5d27b966509fe86f0cc33ba9be3498df4584bec8aa3)
(pk 9 34 0x30c35b0ebcba61ceca22ccf61dfd51d21d3475058a4f10b5edf1fa32931355ea6456aa128af862687a270af06fd5e5d89668be3a76bf9336b1470d85c78c745fbf11e8c5df1d5e2f848eed67b0d9abdf6e39d85f3dbb90c57c386bbf1ed74d7146764f1de0f28e946d62fb556f8ee8f2ecd6a70762fbb97ed6538aed23752fcbfc3334576fbbb558c986fb34a3247b5c0d9f8491ed7bf15e43869464e7468a1d848f4865d23c985192bd3df46b6fa0b552f6a73618699b8e052ed1db34290ce5124515dae4794e539b3483ee957e9c267375e4cfecba4da9d8ae9077523d8ed331792b97362ce571edfb6ca3e936cfce00db3318f18c72e933fb23df58be07da5f1b0ee596cd753ba5b3a2c578fd496ce690e456cd337386cd5aba052cc95c2152bb9c78625f5cb3673442489678c1d1c875fdae2f9b6b251fc639ddd4c8afb3b20955b382426895786d2b2f8d89cdae82cd135947e26a56b25b22877ce412ab581dfb1fcd9b84aaf0afdb34178251fe56b22ab6df1b0e456cedf134e5af51f4a4c1799a9a24f289c6e5b12b7dddce18b59fb5969ce5930ec4f3335c4916fc9b36dc3d542e9bec3a08e8a8de6d17cf)))))
(br 146
(pk 9 35 0x57cdb591fdc21add509593df58aa6deb4cd044f62823f921c696d4d4227629379229cbbeb888216abd66ea821a5b5622f5c4d4d84b5dc430a515ea697e90bd672ba77adde1bb06bcba4e3649a92b674cdcfe71343f2b51dc48b369326fe322df58a4dc14cdcf271ba547c826ce96fc57eee9c64d7ff97f46024af66a1138bd4c957f1f84196ccadedae82bf2fd3369cd45f2df2b3434a3e366af748768e65536b8686cc354247038bed75332a8fba820dbf66b4e55134568dc412a3458effe7618e14ceb941e2fb345b4bddc66c72d7a321bdd3774e4d128ee76972b6ceddd714e4df48a1344bec8f633296b9dd261b07dc5bd9de17d174606bb8fd2612d7710d8ea5df547d23366efc1dd4f97fdbe2d0744a9a1b25efeff1f868c7944d4e3178b5cea6fa28e778feaf49a9c16f59d6f515edd7440b219949a37d4677d5f39fa8efc44f5b147207a3ab3ed74a714ccca3a5135a4d45f2bc5f1fcca82a6cd9b74bfd922d49915cf0a28e1da2c8a51dae778934b25a79b49ba4557fafc5af51352e1c1b06f9c5e82c3a8c8b4643b2ae95fb342fb74754718ec32aa4cd2ff169ec0ef10cecdf4d649554c7b5fd047efa854b86d4751b9dea19)
(br 111
(br 46
(pk 5 25 0x116f509a3d19df50e2fabdf61bad1fdefad75b1457117cf22b19b55619ebbdb6d7e3accadd9b)
(br 36
(pk 8 33 0x1b9bf472983e6d75beb17cbac573c7b7bc75b753360d7e4e34dc1123f2ea666a710f6cd8583e0716e1a8760c9af788b7d9abde53c520df97e7b06bce998aafc1fc371c9af7b3c7ae1b9ef7b8ea1d8adb55d445fd63ed165f39eeb0ab66a166cd48c760cd575bd49a0fb8efadef238c5f5d9cf5a3976351866a4769f6d6aeae2c1f381d758bef7b67deb38a8f8683e794e6c2ad57edb69deae3935ef38dd6d9df58be9c67aa2f28c94d7dff)
(pk 9 40 0x39cbaeea66569c214c24d7d7363f6b9fcb85f7c4e076b2f8db3bec27651ec68f87d6cc8ed063c6732511f69b147b9b6ad381f21c3fbf3745eb39d21d7ee7e33033476466a3169170dfe39e3489e56466d9d5f2dba5fee22d45826b25c282e2bf771ecaa45bec5a12ff32a8e2164dfbc4d631dd10bf51cb01ea2c42fc816a126bac75d67a85eb758eb0b1f18e4d5d6ae8e731b078f6c66e336d3abefa2bb6cb6651d6dd5f956d6ce4e36ea1be3fb9e8b6d8eb177742f5956d27194478d43beb629145ad9cefb5969cc6e77a9d1a86f97d7677d8a1ce3bb537cada5b2aa99ceab68163bc111f9478c7731cdd5477d63a6307be634d41ff0e597c5519cdbf39d154389b86f50aee764b8816c34586173c36f7a8cca34e23e55f398db35a7271ba5a6bacb63ac501e83862ad98a666cd30d4ddd48b228c324edacd038f192b5752adaeeadbe78bed9f9c41e75d8f1841b4e60efceba9df6b688ebac5722d43915f58d047eebf7bfc9a3da8f7b)))
(br 46
(pk 8 34 0xc320ebb193d7662439baf1b8f46f91624ba4cda445b263203ff9f67b2fc70b7df7c575fd058d21fde64d1a4c8a464a9efd98aff7b6dc73490cba8c916bf61e9c17faf851e8e7c291505be2ac7ea1ecdf7780c98511c7ed9cdb6def7f8ea9a39893c6e3d13c8b1558682f56dbfdf7d42c8ac1b7c358d8a9306ddfaa83ed33a386a937cdd5dd4651a7bde77b66f569f199ae2bc258dbe1a6964bec8ad9dead9ee9f6c30d228348f4df4646d8631d5f6d9347b57cdbdea317d8ccf5d3d1dcf49b75cc5fddfa4e3ad807acd3ae4a2f165ba2aaeb62afe3d8c771c5f73d3357afc0ef7cdb0e8ea3dec5ae7)
(br 70
(br 160
(pk 6 26 0x1a506e31ed927752cd6c83e3d6331b6d92b6d57c774d375a38aa4c8a778db50aafa662fb7420c9adba3ef6e77d)
(br 206
(pk 8 25 0x7bd16c34111637e08f5c7d49983adfad229dee3a71773362a0ab09c276f8eb8b37d614943a3d122b2582059dd3c82a6569be5323c96bc22e660e7a915a4d77adf95e8c9579944eedf1d4113afc51e21b20f995e7e73de6c502ca2ac3f20a2da403dfc8b7994577331a505242b1ee8cbec423bea5639dd33371e63a1b1646fea692bd58e1451e1a213fbc3fbf2fd5e693f81f4e37d332a579f6ef531168237def3bb6e140b714aa471524b921be4a975fdc4c46ea38534b551d7bca45337c7a4e1f3eafb713bdd8951e7bf7b153ef25a8db2178e4d6fa0b240deac76147edf79a0b2549de2a3d0c6df255ff88ef532f07b0a272941348a8a5dea33baeb63346427d3852a6478c721b4e5d4cd467773c1dbd869e17bd17b30bc95f6af366d57e7b)
(pk 8 32 0x6f84677b73915163f90e6937bbfa4cba2fb15cf518f4d54f63be663bdf6932e8f6695dafea3f79dc2f531054e481d5ebf3532f297f316cdcf1a9b8365f85ecf6af2ce22f5dde3f352e9af9214774a7ec279df59a477a9b9eaf857771dc8b9988b6cd76e7bed5f3bfbc9bca3be8cc615fd48e5fcc5b3e71849ab0b6b8f41956a876e91e27366774f29c7f62a0d78f620951f8f44bb3138f693e73ef9e72b7c4d1afbfb4e068b9e7c8f65e2146e0cb5dbb5e271346efa567abf86d73dbf331de8b2287b3ec2bc11b945b31fc537c895b36569c4a5eef2ec1c8a09bf85fba0dbba14ba26f3e3220894afcedd06425e76f83df3868b59350385eee45bf2bcdf57dc4d5c71e9958ce7d18bdda773dc457f5c3)))
(pk 8 22 0xdd1ec9e5d3537daaaec7ad34cc83ba6e95da70feef27914476abdd5ada77ca467758f18b35ee79331500c678eedf1b8f477af3495f331be7e977798c83ae648f58a6ae90bfe8ea0ff986af06ddecc82bb1fda60f2ada35ebd75e4933e92bf5511dcfe7537a882ee6f904bc94933bda7451e8ef3d81c0f6ef16656327af4a3c4315698140e3bc9ffc6f9a47aff748f6077d6d9a7919c33fc694aa61bd7ff502ca66622f3c3dc973a2c3d37c66a51bfb7b396c47249882f95823db9f7e1ecdf7d24ba47abac17d7a52ecdc5fdddab550f53c6ffd65fb489632354676671d15270a55)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2.result
