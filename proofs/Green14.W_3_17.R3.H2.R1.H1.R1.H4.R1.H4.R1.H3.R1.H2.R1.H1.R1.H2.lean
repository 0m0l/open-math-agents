import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x40019e000ca7b9ed8003640035a000bc7a9e93d6f41ec79e000e10005d80016400402002090001d8007d9e077cf0bbd001063baee1e276cf1bb4791d93caec400392000770001e3aaea1d674e001a4749d1800331d073cebb9c799cd80064400190e5b95000d78001ec000a0e3b8c721c58005a1c470ce4b85000e2800621c06fe001aa6f9bd80052c002b4ddb746f1b9382dc4001ee0011f000208008b1b46ce0000d000278000ac004360000a6b9ad35ed61b06acd8b55000f9352d41b269e00048699a580077c00058d1b450003180002400022001fe6799d8004e19c66ccfb3468199342cc1a465cdab2c6d99580063c003720008464991326c819463cdbb1c7318d8006c4000ba0004500039312c418a61cc5b0d000b930ac24001520016100058302c01825fcc1afd0009e8001b17c5ee001785e97980079400244bbaed000592eaba4002ccb9ae45e1712fab840030a000aa5b96d8005d96c5ae0015d0002680079c004420021c599652ceb24003acb1ac45a1612d2b04001f0afabc5a95d80060c003fa00039001082b2ac15a55cadaad000602aaaa4002f600186549512a6a815c53cb7a9c6314d8001fc003da001e252949296a4400328a3a8d0007928aa240025e000d450941286a04001720008b000d927a9e13e4ee000c3000562729c13a4dc9fa6d000fa8006e9344ce0006e4c931800299304be0002f0001b25a9640039495a550000c8000112849c94a4d0003a24a9240010c91a45000d42429012e47e00093000de23a8e4002dc8da344791980064c000d08ba2d000da80073c0012c89a244511122a8840013a0011a4390d21e8611842c9aa15000738003ec0033e0013a4190520e8210840e00143000ac800441003fc809fd000691fa7e1023ee00163000501f27c400302001190001880008400084799e43d0f11ea78400334779dc3d8ed1ee7640021e001343a8e9800558e839c759cc3e8e52127214c38e0009f000ec8004f8e037c709bd000521ba6e4001ba001e9000f08001ac003f600207000121aa6a0d634e0020a348d1800148d033c6b99c360cd1b2660da32c6d995000628003a0c831e000a3000ce18a620c630c64985000d38001e0c02fe0018c2f8bd8001840036c5d975000a41725c40017c5b96c2f0b58003ac002bc599650005a80015c000685795d000ee15a5640008e002030001180007c0002c5394d0010b14a520a828e0001b000091425040001e000062789d13e4e0a226c549342a8998000a09825e0001c258958002209424c559242c091162480b423c6091d000d08006288c22e0017c228898002340039a001c3000fc10a4208620c43905000a7800658801fc408fc2207d80044c0028c3d8f5000bf0f23c40015c3b8ed000418006f8741ce001d41c871800530701be000810004a0da3606e1ac3a8d41f06911a344003a2002190002d0ca32400428318c5000320c23006617e001c01785d8003b85c16e0007d000d18005d05815c2c8ad000a90aa2a05a14e0016b0004c8004585013c2889d0005b80074c003de0020e128498008a04811c2588d000338007684410c22885000f8800718400fe00171001128000003c0ee002130001f0721c4000941b86c0e83507a1a03e0cc20865000990621804c0bc2685c1482d80038c0026e000d00a829056144002ca000e5000b68001540040a0005f0000a80009c000040f83d0001903a0e02006e001ea068190420c02205c1182c0901504a0a02604c138250006d80023c001340781c0400d800244000e005815000cc0120440018c0380c030050220202c00c3380438801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40020040500000000000000000000000000000000, 0x110108159400a01000000000000000000000000000000) ∧
    ClosedState 279 (0x1020040500000000000000000000000000000000, 0x40159400a00000000000000000000000000000000) :=
⟨(br 140
(br 163
(br 141
(br 123
(pk 8 23 0x7f9f74457a8bebf651dfa190789745348e9eb076344bc7ef9a4bd33844ba39851e97c7ca36c87cd5a7190cde87b86e6778a6259fff3bc5a210dc8edbd3831e9c6f7bdd7efca89d95f140e0ec685a62168f70c7651e1f6159d640ea228f27d3343e8def4aaf14d43e0746b6542b337cc8334ec2d27d81d0a6587b96b7044e1b9de8f7f9f5b225db46bd8ea3aeac427786db2470fb0af51ab332f1ca17f)
(pk 9 33 0x51b546f2220f0eb4e13d15eed275e10969d30ffadc370c51db23b10a34098ecfaff7e4ef4543cc5b371c6f3ac4c974a9ed873281eccced277a8fa9e4f7db9f64151967aa924b7e8b0d8a33f12b4a285e1693a22d51aed4c23a691b94634169f6674a7603c25c5a9516766f0ed6d9dec8948afa23f043bfded53ff6524f7f5e35af703c76629e4822cd1474fb51df9b6378740e1dc4464922f3e8ef8d1ac82a9351df4477d18368e7d9110b9f6ff1bc6546179aa5c27e235b1df869e0662c8a4cd76cb551a37e9dec196899c659bdea889055b2553b6dc12d2944bc78977c326223df80de832c27bd9a7a33e90a76fb89c62df19060122b184adf8edfe6301b11519f6d2068f35135e9285edf1f01d3ad4645a201d90bdec8ebf56c2e950497fa525a7254258b51ead85c0f7a253134e0c3e03c998fca1a914a3d3a55452896f4a2051abf3185f622877d4f7f))
(br 121
(br 180
(pk 8 28 0x25e215981e035c15bb54fadb1b64e1cfe2146cac45c28b0380f01553a28ed7b90511350dcd72146c858b02730916e0f9243d25ef475a9d0cd67ceb3b7940a4b80d43addc13eacc1b8106f6cb41e5a4ec65df21badc869f61511134384b2d6978255b0145885b67697c0befba8cd754e059f9fd4525a78d309113b272844a7d9a8252a179fd113b491683766b7519ddfe1de173704fae4bd69f3c4b4f)
(br 208
(pk 8 23 0x74aa8768c4e3b34825452a056a11dabe837b620a8874facf5ba8f6455ea877449a3c05e54bc0c97599e5c743bee173e8d765b68a214edf60b8f3cd590381807b06815b66aaad13edaa676c8edcffbc6d869db055c4ab7a743a3b4be85219f516fc59a2a5e1d51bee59a1a667343e9194ac978497ec87facb7f682ed282cf29e4306691347ab21d3bcd5d99f52f278884ae7a476578ac3a130705a8b4a337b50e67908a783a8c868f7bc1a5e257309bd)
(br 204
(pk 7 24 0x2f723a5e7f7d348dc4404bbf0bfd1a2636955535c17bd0863b4651d53ec6d8244eefbf5163ef5e11c7495a8ca6adbfb82e39a5010975e8b3ed7ae5bde1ae9689d80e093adaabd5fa48b5cdfe2d7a4a7ccc27163be1c94f7a7c9734e7909d799fa45e29ee68b4751afd7dcffbdd0a028437a61bddb6ef08527e9c170eb480f0e468bcfa3300e04758da228f32a2dcda57be5)
(pk 9 28 0x218140383b3fa91cba93be54ff5fad7a3288ef7fd1986a4974bc05d6190aef5f61de862b7e4fb514fcd6850ef1d446dc77a5546cc47131ba3de908740f085de23c5a1447ff12b92f79b6447e0896dc569780946b73ed452ff28f2de8df4e54acc778a34f4af2e9df70629e8725c0dd6aded50ddd69cb99e57ac2766d970477bea288ae67901ad54fc9fa38149fbe89fd3d424b9869debd3ec5694b3ebc1232cefa3bf0efd392e3be7e7f7f9caff483a3bdd6bd6a85e5eb4d1b981a5e73136ca5408bdd39e254078881acfde476a80fbd69bf27cf7a55a4d60e97b111b824b77dc3c3541d3c5a731a5f83623e9da5b3450a3cb383bfdfcb22256cf3de471ac9baf699f911321df47f710e2cd5a901e37db1de25e223f8ea881b9afd2701406bd472f5de1d0162ce4bde60ec3c331142946dc51c5fddb66db99391677aaa8502adc95f426fbb5c4759b4e8a0251c6e51ecb506e5fc29f6214bee7d66444d76c93c8e8d3b))))
(br 166
(br 137
(pk 6 27 0x31d3a88de3b43dea31255a8508f2c2672d9655c709675a22063ef715110627e61298ffab2238ef4b6cef0fa752f)
(br 180
(pk 8 28 0x4e8169d6fcb0f85c5b7dd1e4bb8f259fd1e862a78392f759ce5516d27ad9894e4251bf2db62d2d656c7cfff14319d3999f092e171cca90ae67672c62af2774e3ba9f2f077852aff1fb6916caf08cd4ce65bc5b3261b7936901ecd2ae49c4a7f4292e5ac5adb1d808b6aca5ee3b4e1f4eccc730f9303b82db4587773216d9d89cff0e1893a3a12b9a17f94fc253c9a1c970b8177c2becc777e25730cfcc0e4e48724b93bc7508b673266273d3862fe691f0c5cecce6df95cf)
(pk 9 31 0x4461cff7535a5f81490a90ee6cd2ae396b3e9fc7b76c5c330663e518f69251950e57e78a39fbe4fcaf25c2ef69ad1898b4f354cc13b44c5cf2cac99e51724c97588e6557edf71c1c108ed0e7ec1b1df890b9f52a91dcb4224bcc9d396627f6fb3d1e07730673016899f110bc8651d39a74a7f14f7f25c3bf326b32cf08f59df3cb39d08f11154478f4e7c1398b96e477074e62011ca3929fd2a177587f27330cbccfeb3871a79d0c59e11b4f662d83153d9a661f13250332d0ab72b73a7fbf1441d0eb74cdcb493f928c40dde03253b92ee7dc112f9e3bf35f89ef90e311cafc09dfbc72cb7262d83ae56606ac862e5b383ad7de38af7b085da73990e8ecb44f7c3c1db8aff6125cfa55a2c4d591c559a386edf73eb73fbb8d6f26795e15319fccf774e9ccef111ac76a787ed9ee58b69d955644e3bb921eb3cc6a7aa44ee68f063b818555971cce358989cf79d85ecc1b9967f01efe9c44476df5b81462cf71dcb01bb9ad47fbd5295072ce5ff7)))
(br 143
(pk 6 25 0x51f7d9aa51a4fcef35038d6b721a4bef1133d98c4734552ca031784d0e2e19e6951abed7a73df0d4c5be4b4618e9c6f)
(br 171
(pk 8 23 0xf7e9c421b36436fb8b542d398b6cef2227687ab2d28d0fb7c327b64af2ad1ea12774e8b11da76303b4b92b6d925fa316ab2d2879d77a3f93a0ebdf7b593e98c643e54fbe07508b6e79e189cc9cb5a8b6cacce8e4ecef5f9efd3d99ef15b4813ceb945af5be8fac9c8ee75b7a2d3310a8d0edf7f57a5ac2aff478b66ae72a872d4c67951afd7ae7cb34bf86527cab4591d1e15f2bde7f390fb3d0e6707f5)
(pk 9 33 0x2b166d39f4970b85e3fccceeffcf471db65cb3ac13a7086c87cde6ac6f25773ad11bcfad851e73b6ceb11239d9fec646b040f3561fbdc1db6c8e7ac37c681e953ecf2caa2fe23c1d3797b89d13bf51afbc88b4ea81f3d6ade32950bc8e76739d5ef7040f6d9b6ff1627a42d098a7636bb312989965083def7043e7f318d8417f7d11c47f5a311f4e6de3b3d657acc0ee38b6074ec242f47c9721fce73b905ef5181d2f6167b969f7c2b0ea884b3ec12d3b7d2f7bec44a950bc2e1be89686f5986fa13151e8d6fb9fc8e3f82aee999d42e17a0b09666204650fb4e277e254a85db2ff1bcef7a253f9f6ff0cc76212bdcb45ab6070bda733e1dbe4a8151025666f5b805a7bf096f7894758cb2a427d808429703c1ba11cd6c65a912c9285fc0ab713afd460918b4e4f986925c120526c27f6a89d7ae08086f4abfa6209e988807deb734dfb4e25a356f9bda692b0969d4bc5be5))))))
(br 157
(br 181
(pk 6 24 0x38a947d9307009e92f2b8eca50a4c96133112caa6b537ccdbeb67f3d8cbc6db72d661aaae14e8d05c04f51ab2431380d4a7f59f6d8326c7506c27f716dacd3f0bd0ece8f4e8ac6f)
(br 161
(pk 5 17 0x574cccafd3ea4b4aa57bdaf6ad8c42a6b50eaca75c607)
(br 183
(pk 5 21 0x59af4377a8de7151a573ed7e7f2ddde253b1fdf43e2718b7dc59a013ce3e5)
(br 143
(pk 8 36 0x1594f98cfe3bbf35d161b3ad1a415e9ecfb1bcd546573bc3efb8966dd142b869d4d750bd967d29a820b5e895e76ad8cf1a12d1e8b08f77bd8b82efb12fb20caef0759e8cd82e3bbf19d362f19cc80e2a15c8a329f855ea1b91c5d46210bdcb39e661d9ee49240aad85dcb25d7fcc75ab64afe11c861c05379cf8c039fc850a4dccdcb6d85c953a9273988763e510bd0ee59f6337a4c499b1dd7c09ab8c494eb428142eb3e1f15e4a29c55651a87df)
(br 106
(pk 6 19 0x6b420e922172dc6672483e632bed59399cd5c36bd208de874e98a3ce6328c40ebebf2387c25a744cb44a4e7f09bda3536b3)
(pk 9 32 0x493c48cbc411ede719d3be6904430df180dd6e591c42aa7013dc6d956c4ecd2f5ed7e02faa8bee790ba22a30e9aa2c361b84b362d0bde9fdbe6b9d654c28388e4e0d6201b291c5785e6ba2dc77157cb4eb248e1d8447a91395275bf88ef61b1949abf31286de65a2f683438d603f790ffde6b09049346e39a99cee179d48f591d6fb136aff12a333a8447154ae378a320cfbe64d9685ce725ceb0fabe5e9368ae6e325c3a8899d43c50e03931c6977d3a7f3128c68ca26cca88956f06ab62d06d535d0af143dc4e0f74725dcb613b804f4acd45d980b968ebbf06ff73daf7982ece25315553a7f1ea47a97170d0c529cdd6f15ab4e833ed5915d5924f1009e75b09f67f16926be7bf2a6d1ab3fe825472a77d66c26711ded7a7da6c63cdcb16e9b0d87d4a6285e673fe9cebebd192f5ec3e3df16acef0666ceb8a1df9a0b863364b85e1b9a91e4b8ebd72cce7d9050e273bc7952038ca4c07e36fb8a28ca8c6f564fb46a6d667b72cfe39a3804f0d8f506fde013c2e6baa79bfa7b0dcd57a3df142a3d297b5f13b6d1a7787c18bebf8ffbe0d3b33))))))
(br 154
(br 156
(pk 9 30 0x945723b09fea5a4d242df6171795c6b74db7c5c0d36d232e092e7b3ff3bd6a6f83ccf036959a559a055fb4db0adcab6cbe97bfee63ae5ce7a53617b8c477f21e8322dae69ff36b0192e8782add66d9451eddc23b50bcee2b11c75ef30d4be8501ae09aeb36cb9049e3a6aaeeb56ea943cd75fae5d552acf235b65eac67948edf27bea5ef3e3597b9ad202357233e3739aaa7f7be7e30a399ccaa96785d6e4a7f30d0dc67cbdc74e4f15aa7555b4c254a288ffe1bb6566cdd51ab3d3f6abde6d0bd04c2adaf4da22b96ca6c95f29050a65aa566cd0dc6c6f91c04479f9ae2e33f7e849fd2ce63a4a959fd360b9e5b79363a0c47725e8dacc17573b88ffe4583c19678b4371695795cd66eb50f54bfcd76337c2b8ef3029ed66cd7d1523bb27aea8eb7540c4db68c50efb54da1b1aa29ef6cfb10a9f93e2bfaa964ac3c3a4952df41d67453ec5601754fb41147a26072f972e024343b46e3bf1c83b461b8d)
(br 166
(br 188
(pk 8 26 0x1d6e6a6399ecd30cdb49fd2a360f592cc787f3131e1ee4e6c3f915b879836ed649e768e5f34da1fd47f6584a3647a91de1443f363007993b9b6e4d9c9fdcfadd9af280acebe7fb3d2a4e737959a65a15522d59b08efcf2ccf6e74f01ee41b76b649b88ffa9d6e4b9fc034f135ee778b366ca85c851ed4f6581eb0bd562778280ec6e275bf1c9334be74cf7f5cbf2d22dfb7a4abeff3ab082fea85085ce36877948f49c49fc44acf716145f3ca4be895de3b6a49b3eb0aa5fc13e6872278b4e73ebfd25e53bcfe9d614bd5fb70b79867a8e1fccfdf98833f5b3a7f73ea46171fe9e7df98c4a9d526d7a92ec2ff733e8f9768fb7e0b9de76a6ca7f5a311db52d3247d45b5c7dd9677a1d8c3ade672b1920bd3da4caff193bafc959d05df)
(br 181
(pk 0 0 0x0)
(br 108
(pk 4 11 0x1ff0e0ce7c6e39949545d2f888140eb1)
(br 212
(pk 5 16 0xef6e2afb3d9a1ba1ef51f56fcc76b9704c65bedaa4e76227)
(pk 9 36 0x14fe381e9dcd24d406ceff328ef17b54cf1b3e8739e9dfd6a1c712af899cedcca7f31036ef4a8630af52777cd385ea46a7cd96e4daa6518fef08bdf3ad48c6273ef32a1cee3217b448dc9b66a75a753c4dea7731a4f06ff2e312a06733967b0fbcc477bd66d4f6fb54fbfe4c7112ddda4a819aa9ec27b4476ce5b4d0e1b4d9dda7794f6db0dd17c11384ac45f74df332ac54f39e7a2c95178cb8e670ce0dcb8cee445a86207e9cd3e13bc4e8e0193e9d4589a664aa96ce3bf4fef3b44e4771b0be9e82ed398f8f1e8b72de55551347a0c5dc0cfefcb55cf4e6a35fbfbc4e03db719db7e91131d48470d9f92777dea1b9f9b73f91cc7de37c176cd7344ea8634b0778c4eda14f353bd52fba3b4c5b19222f72a273bc3c71dc9ab4e873d8956985fefcd29e4eb2679ec3708daa3ff36d8c8c3ef73033b5c17dd9ab19b54832f347b8edbfde676d9b7b91931139ef734f5a73fb6c677ce3b5071b4cd019269fbe7de227743fbc4e4d8d8fb0f19f4c976caa79f39929a8ff0672a78ef953efcfde63138cbe0aa6cc739e9ef1bbca33cabf27bf6d667b357142beea9669fe6772ea59b4642e6554ef8d61e2779)))))
(br 161
(pk 7 22 0x4a84e9e1b4dbdb8e9b08c2eae6d138c4ce3fef82f1e6334f7e3de927eee0cab9a8ce2e50e694fff39db6bf69c2012f74f356913a3d9a8212b5f5128ff878c0db4e7d99fe676d81e4718a1e8f6a9b51aaf86c657e0c351d033d905b6bf47f1)
(br 121
(pk 9 31 0xbf11e0e1e44402d488f2dc756566350739a5594ffd52565e9bf517a23e9f98d7fcfb71c2deee73070bc3896501bef2542e8f0969d66b08974a9b713f89bfcb45fcaa1e6b1364d7ef52fcc569656c80ba7350ebfcfb75efb995a4dad969f9b092a5e26cd351745ab92a4adf9584df3bf6580f7ac284bffaa76cedaa413e64e23afe345188d7e773ed1ed21d13af4ff32ef3097b52cd011ac2f1df2a0d83da5c4adf1a16fa89942fe0cd1ab952ff1361357a93b98421b5e9fd2f92e759ab268d47cf05d7e6d3ba1da704b2672c859e15c463bcad2842fe9b1c53e9296b49951a765178ca210ef30cff9a82e119dc568771d1ef68cb985f7a3d417445a74b7a6d427bda7d7fbdedb074f34ecf0c84937cdc735795a4fa4a32c380eeecd014bd0405e0bc279b4894ad1cd3ed8a7a3a6c1b9)
(pk 9 40 0x10f2ae37043a170388487e7825574706e850f5c88f5273630c6dc888570f7eb0393e272f95fafa7fc686e6adf9dedb01fbe71f106f9f05c129d15b8f956610fff46bbe5528ebf6683a646267ef93e7782e1dfc83ace8f060ea1ef2731cc6c749e989fd4f06dc823d57b59ee2aab7fde03bf988a15fad550dd17dd7b889d52dbd95fb0d69fc1b8e8f6ca1a7f8d68eb65563387d1b26d1d3aa93fc4472e35f90911db2ff8b34db1893b7c0fea3192e17af75f90d03bec3de62e6cd6fc9239b3a4ef5fb5fad488cfcf7871d2df71c64ff4647fbd2f71b6475638e55d3f0e51dbe4a17267dd57160c8186c4ed94bc2ff75fad5355fb6b826e22ead2031734bb8c8242f7180def956c946c1e60dff90f5c62b3a8b5fea9e29d13611c65667465c419fd2fe792ef2a9e7dde86919cfa3705cb2bceedb4dac467696da7a1bb928e9ebf137959a01c5afdbaf32afd32d0ae325d4203637e4e2a37911edc47313f37fcc7fd64e5c6579dc977f54f135f8cf66738cbcacd72e747384fb2bb8fa72c4fe4a45938cf46138d42a1edb5f9dedf0778bcab34109dc5e0d5e92ee66b)))))
(br 169
(br 156
(pk 8 30 0x72d555108c2e3b450eab9a86d7afb8d6e2030e86d7a359a82d5e26d3fe97d848220addbe20de952b3a29b05f34b795131061445bfe637d068ca30df59a286d0f238333af546c241ff0508f2ae2cd3fafc8a1f02f2ad67e4fdf63a95ea30dcbf0bf3610da3467355e9d8e72bbe1f378263db5ff2b03ed43a0747eddaad90da348abdc056adbeae737fbd64fd9c3f8f9bc7622a1eebc3a7da7ef20d89a361457c24d8ee886a0a85db18c0f38e34eae675a0b93820f875a9146f2b9f5d69eb02a15527375a0677076748b0fd18c6e6822b9e547524583f7c1fd901d986c1f3902a39befb18da4fb59b643744df2541552b303cfe7db64361fdbcf)
(br 180
(pk 8 23 0x12a3c92bbe31450eab99ecd0b2222f25dfc9531275398d9cb1703aff463381a66b08fb9e4ae93ace99e3b22b82273ea6c04a17f46bd9cd84fe39cf770ae3a273bbf5a7e17012b02b1d669ed7eb7dfccfa17f476af9d5ab0be983b454fd46410e88b9e6cb561a23fc772a7f05c0b0b8c162b6fdf9a70e83ecf45f3ac85c2df71857cf0b00ca9cf4e8a0ec699f7a7d4e82db7854c55b4a8856e73a6cfeff6ac373577a8d097a673bf0173db32fcfa8516a2c368d0dc5bdb6f74f)
(br 188
(br 143
(pk 7 24 0x1f49e1076fd1a091595ee3059ae39b72080ac28f25c5a1b1cb75931585ce5ec7203bf7f1ee2c65ec867c2b59661b11caf13455f9de7d988fa1345e6059eda88a068d5f91c820b1abd8cb1143c21629d8d7615f8e6dc823b1de163ed30c43e2b2d64169a152ae3469ab06e67b3bda7cf19e3145445aa69bfa2dfe72e62281a220b3bdf)
(br 123
(pk 7 21 0x16b8bbd1e7b51a89fec61edff9afe796939c0c777be99a1f3ace31aa92711af64c05285567da89fd110eb49e4fa3628bbdaa7adb28554b4f84277219c747f72752ada7047113522947c55226a26201e6356ee168751e7de355f3b4191e8254d180d0f20a8c1e7da8b9ef9f9063849c27727b46bfc4507cc4b7a883ec30f3bc4da747)
(pk 9 31 0x69cf604af718fab306d5a3d5f25c065a9d3fa2c3ef2aa5f70d9a89c7f0065be9c2dde413a8c66b9047ffc95df39605830a70399cea5a4a8b9fef60791e7787ccad39042e7bbf04aa7347b2fe54ecff3106b61efed0a8c2e77718323ffc06ce189e59d43dc5a71b290fafa3b7c0970a7615f7f471dafc427b7f43b6b99cd68380de53fbfa1fbe588a3b879ed214d86c070a6701bd9dc0647ff0203c7555bfadf16c29d1f2a72c24bf353ee6f31d4163172c0b6b905bfa63ac06a320dfb7c12e3d21ae10988777ecd22c9ca9df3fcf65a09719a68e543a1f26238ef099a3559832b15f013daff9b35a6844f5a74561fe24591e5b9e298b4e3a938326d6b473f2823b931d43bc613a7a0e46b28e5a38c52a99425a3caf1ec1e54188d9f47d8d6b9ab1d80d14fe950bdc64169131fe8c75771f11cf63b2b018ec8b0a22e6831b71d9e2a3a34fcc91a550a2a9163ae74fed21df19077c068b136ff0d38c87ca848427f04b7d5f0ec7d9ad5a89ef0b9)))
(pk 9 27 0x63074e2e903b973dab79e3bbcb6f01fb2b325cea1bf9eadaf413a7980fcb07f2697b29e2276238cee5cb0d8bc71756690774fa635555f634bca8e022d37cec0f18c2da62e5ebfdbef2d127f7e9b6da8bda3cfb35a7f30d98ce12170a8c4d4674785e750b855c73b8c4fb69985a9d8cecf69dc836889fdcb3910d7d7a04f326c0877be97b8c723e3da22cf30ef8c447d38f642174f02e3b837e7af3151efd6179a50d01e9c1d8880e8888838797a889523a77b34c51b3ec87cfc8f3fbfceb109c89b97565be7da1ee5827090f3bdc585be0954a9ecd72caf2089b50741d0657b9772c2a1747a3d5540e6a17b387593613381a1ecd35690382e770353f3c678303c9ca2668372c08074753d9e2166899371e69bfe60488f0f72f67dc4e063169479581b517b53d7e1f3f98abd3c877f2f4e31953341733594a17bcf3343e31f5ed27f23ca8999f7abf0b4f12bf45b47e792e267d6961df3568898de281984ca2e2d45b4e091d184f79e7d04a6c8b0487d37be617f2f4f688932237e19f7dae54fa71097a31ff2fdf9b3a79be3bc748e4be9703d164e174645))))
(br 166
(br 156
(pk 9 27 0x6fa55667b7fb5d0a0425b6caf1323c2d3a25d24fe5ee3397af8ce1771e686b86e7edb3db6536371c82895054707b3367a73a4b9ca98a2e02a3cae02b3b8eac81c95656937a5e179dd557187546fc9bcd054ab493ea935de53973092af574ab14f28b28a7e629d89e82bd47c81ce552da428d87637015bfb6428e93ff79851c9eb5b10955f33b5d3a45bdb88f2673bb8a8efa6c017bbf1ef48ced43a6dfbdc6070dc3dffa3831bea21dea5b6b371e166b89ec143a8533b99ae71e54338283153aaa4f9b77db61d7bd4436fbacde4ff9e1aeadbeeacacc75e17969494d9aafc3a9e8f83e6d1aba4d3ab05bca6ac0811eada654e2e73d9b3cc6cf33a87cfe3e52a379abe97e7569133d9af7b89736799fdeb659ccd25f83131bdc6173d9fc7f7395827b09c9846cebf5248d9a63790e42e5179f50f8f9614713dcd25d5903b48b58562bde141f58e373d53dc9f30d5554b0fa7a6d512ff49a91cf226c250b9db2f7a9b7)
(br 180
(br 143
(pk 7 21 0x6171c5a12c3701719ce6201e3dc77233baccf1899efeb70dcee2300e62acabe9b4589b8d6e1b9c50b26eb639ff1c63f6c262fbabfcc7fbf0999fbe72c0bfcd6b6c164a1f9539e9c7267019d3d52f42a553db30ce9fca89b4d660769c260f7b)
(pk 9 36 0x1fdc66aa28f495b86da40e870234aa99a3c1612d6607313f9dc1df7d287c4e19d2bd4c5e371c21d5abf8465979bee725ccb3fb67c256fb8ccb69d66ce73bd5ab4bd161f25d5fe39e108270f9abfae4fe0b2bdbe92ce4c71b9cd0a2f5a5056cb5425ab6f15c739ce51ed5e7b6c4d5f25dc59a97a843669dfd6e1f3affcff34d9c311b1733cb4cf610ba4813d82699b3cc4246119ce8b43a5f5099e371099cee49d22d57d9a02ff3fa6c1b727be6015dc4dbeb7189bf004ce6203516a2216da6d0aac89d3ab3693f9b23eafafcecbf6ac8f23e48b6d20235af7fe6c93a2cb33b0d867bf0dc36d589d665a4d8387c6247f95c63f9ef3c070dd594bee4d27b078bf46708d1e312f2a84cb315b829ff7e5b8b67939da43739d903cfe03bd84c627f6f95c9c0df64ec9f9ecf2cf669fc6e88040d98a2cce6acfe3726e0af73e806fc4e3fef857f2e491e2587fdfcd09e911e76e7c6b52c4edf3e9aa6d24ffc66fe7f395))
(br 188
(br 143
(pk 8 33 0xb1f18a5eafb8e2d91c5d1e59dfa1e998ed2a0177f989705d29d4b58987cce7f4ee79cc84212fecf4eb71672f57d1e99cd9a7d334ee58498b45b56c259aabed587b9ce796c96b72cfa929d4bc161ce9f3c9b7f35ccb1b7a6f9abe5be139c769d311c8f8770a7793d26ddaa460298ef8e786fc5e39a3c4431428b5fe57b4e0b3bd9e0c0326edce5faa3d24174b9d4c569efd164e8d8b41db364d1c26fe0b96b4e85f84d3f339e7953a96f2723b7b)
(br 155
(pk 8 34 0x3a23d2adc05ed38aaf99f3aee1b565cb7947785f35246fffb1b8e9b0cb8748618f0b4db8e43e9e271878c2e216763399fa5ca549b1ce13395e2d497117847772bc1667bbd1e92e7f9a7c39a73a6c8f871978e76b7c03b93b697945b8592b7c77c6881da53938aaf87e6cef0dbda076a91ddf257b9614e0b6cd49e272e5887fcff499d3fddc24c7a74ef16f10ff959e020cc29225d3926843385a4cd8c457ff431e3809ce3b23b4df95b310f7509d6634aabf78ae295fe714fa5ac42f68230247bba661b39d849771c69ad8775f87255439ed6714cb2571ded9b1e506e590e035f4be7935ccb548ee1e8474a4e239cec24bb8eafff47d1dc583ba547cf00797be6fe6f3)
(br 123
(pk 8 28 0x4a39beff9fc429d1325c1732e1139d6ad9aa427d4aa752f87b96b479d677a3af71692e2649f5233e138b71429ae3eaa5cc4c9757ce3b08b5fe279257dda75aef51df12e3be2d5f599d6a935d84fa3effb9b5492edcd6c9cd2a67033d9d6a95236ca4ab67f391335cffcd3c8d873b2c3a879de769f43603628f84ba67f71cee1dc3dd25c7176af996b39f134831309c7c06979dd1ee413e72a1293996e67f215f44c4b5209e17787c8ece3eed754e76b987cefdf31)
(br 119
(pk 8 21 0x13814e4eff328f88f66030507d6f2f9c345e5bb5c0746779a557ce71eb97acdc7617fbd55b12e93493047065ad0e21051327311a52c28759b5cf9fc2ab37f936620c2f10808987cec630762ccd0c5459c15ffbe7333bee2743abe8f59a97b7d0f2dc2f13a388eb7a20bc9bc84716c0f36e5b8a4b5602216691fbe733b0f9dcf6b59a758a0c46bbece876ac4d2f71d874e0f966879b26c180e74fe1318ff86731024919c0ef83f9a03f1c2602109db64fa4a857b95)
(br 167
(pk 8 27 0x3d8a2efff3e98c0cb32513050168a491c2a57bda628ef118f76e08d8ffc7de38f71e59e9bf139e4d39efa2fbaa40f6aa2c0e07be7f91c368b39c160792b567b2d1a75103c4c2fcd2d606d2fe6f82d3a5bc451607239ce17b492899fc7c4a764d988ef013df9402b7008f6819e80be547209f245ba3b1931d7e9b134cd6fa70b567523ac36f26b875be5062657936eb5a57e2df126aecce726e1c07e389541ff98862a11369dfcbf24afc0899fcc68b211abe5188b4426aa5271fc8b267d39f7ca13f9e5522731a2cd75be6804df1379239df3)
(pk 8 28 0x69128bfd97abd9fc2d31d0a276fa848eaf86dc4effc6a05ed3fbcaa9064f537111fca9473281d2a92ebf23f9662d380e4a231ab1b1da1d7e7b263da0c3b267f772fcfe3baf86242e396e31098d84cec42bf5169d859c6118a38ecceb3e651293d23f9e280c0a3abe033b131781ee8e7f6157c424e3feff30c5de34838a0a02f6afdf803cc4a62b3ead884ca8e7f939de01e28b069d1dab59ccec4d86cce2d2df1f0e695ecfe260725cc53bc3e1b3c89d5202e3a5ed30bc4eff82f7d873403d83d1cd2a988ec259fde501e8e778db7ef680bfa7ad5937c2c5b4e9fe714af61f2cf341b4e481da56f81da70bc424b8966ded08cf28166f371c3b8b05a7459817b132d))))))
(br 200
(br 174
(pk 8 25 0x13cf0111c5dec47ff3fc1b54ef5eef6a6dc756c15aa7f23a4b8c279a02eaccd54e2e1dbf7138d89c4c4e3b9254939e726bb54ff0b03df0ca07713ae7808b477668b99a475babef2aff8edf05f62999c77269cd9620b169fd7e2371e10777b09d3d62b30aabf7e5fe14586fb222c8e31251970a9f256e1bbfd3358818ca06df1197ef67f32cee87e63ee06e60ae0adcdac7c91cfe7b6cb5)
(br 104
(pk 8 24 0xe3673cb9616fac426042301d4fe39947267714722a85cb10b0539c5cf08f9e07b4cfe9d32d3639f8a23f738e732a339c52bc231303c1677871cb8ac584cfa21753ffc87bf02e9539c2f25d44d4ce27b7887a059b39c4d1d6efb9963b3f8fed71d5d688e5bc3a4b84c5d31d251eb0bee36251b953eff321424f924ba840c04c23effdf39c0b9b2146cdf23d97cce35919fbf2abf23f043ad4724933ad4bccea7f52e4a89b2b6c5aacbfd853a7ff289b95033db4f30d11eda9c5ce3eac98f2498f7ec210ba54dbc2462125e605f0dfb2896d0e5bcc3e24e2ef02f8614e63b57d7e470592ff8957e65a14ee0b3bdc53a263b61119fee3d3117c5b9e26ef975e2d82df73bc7661e2e6473567b3)
(pk 9 31 0x1d01807e303b701e1dfe42721f71d5bceb7fbcac2cd6f8ec367f770effee31d2b2ce05cfce32be847b4bcd994c24a498f170ec4e15a64fdbf9e6100eb2659b43b6f36f17a159ee617b137c88a9e670bdbb4c76e3fdc05f0fb7792140a6769b5c251d6dc9e85eff3493e539db7a9e4f49981c6d6771ccb7e1b82e99a228e8700e694f130d8bcbf2fedc184cb4cdcf3374deca780b7f3dcff7f334fea7b3e5f11c0f58ed9354911c14420b8d86fcc1f4ef6a828eb7f3f4be9ee33c580b3626079fdcf7c69db8f88588a2cfe1b73013b005edea6a4fde5779f43e6fe788f51033afff34dfe66f82b65ae514fdc81785f986e13df490eda9bf0acd6d99a3e5172f32a19e367d778eb45c7b78c072382c36922623e17166bee2e7fe99cd4419f777cf42305cb5b3829aa5fbe91dce222576d16760168b92223e42bc81bcd353d8fb8be103c0dc672e60340ad7b3)))
(br 178
(pk 8 22 0x95176dffe4707a49fd986dff16cd718e189151ec0c23072cfc925614bf03988230942ed326d9037b3ad3c174791f2a5a38a04a780f4b90e6551169b0ce80c0fed1ed75479b7ae242e11855858a0b88e27e8e0ba51142855669ce778eddfcf1d43aff4e99edaf2b9b34c530cbd2a57d8857f4bda0dcb38a7b3a8ea0e7f8b80a17b301e3c7bcf8739635955ef9610c63c1acfad85faaa221711911d1273b1038aac7a6b50e5f233ebdc1bb7bf406b14af94da3ca31c759447438e70eac8ed66e26285610aadf79)
(pk 8 31 0x780f6d1aba8328947a9ebf54b0fadc02a7b99b61e38a0ed3589111700bf11fe869476ff307cf44454f6ded359b960787ea86e3ca54a3b0b8abe7f32c457eb972bd4f19f36927b64ec6d11871f1cf2aaa0be1f310c6dd7e9ae2246d5b9aa1ced6b9fd08c9e83c3735854fc888188353dd5cb470567e18e7b63c6aca0c42ac440aa46079edda5541ce5c3ef1e2e6507356d05ba78c5ed2231e070c78f406a7c2e891fd4f239cac53ac60b6b371ce6233292e7571a115649587a5e254c45cb7d20f74f31ade55bec2e68785d2f0fff85798fb62207589a462df05bf22202d66dbc198911cf38c0f4f0622ee382f0e18ff5368457b96e3e5bd2327b2f9c86e0be9994c6da736ca22df458ee7b82e06f2b359e7b3286f0a9fac4742d81a55597dcaab8a119ed8a5b8d585be8f713179))))))
(br 181
(br 123
(br 124
(pk 6 18 0x4c5cd68d16953bc3e94c27b7f1bc4b8bc17770faef1887c198cdf3043a1fff1ff4dccc2bdd16617d189ab1f471be3ac20f2220eecd1)
(pk 9 32 0x3641b12e171596b7068cf6f4fa5eefb6516e7df704d173f5ed193f318bca37717a8fcc146abd97c416f804f85147551f0368257c04f555cf87df7734ab5ca241e32fd7306ef4de39899cb0a3837d9705166346b6d469f9f67d1bc3e779fcd625350bceefb830e67e264bb09f6850dc235eac773034f4ef4b23d7ab64faa20b9beda82ae398b9bf4552516fa57dc6b7a9bf46722b031d146a2df6de1468411d4baa55b0bd2a35beebf607111de25ffcdfc206999ecff211dfb6d30ddcc4c4bbf8ef1de02a57fd18186ee68e329bc47724595e9c7f36b4e187d57ed7ec7a429bdc1439df444bd782ff72b217060a3c34d525a503a667fd336f065ada74388c1b0cfb7d1394104a2e7fc2df399f86761e1b1e2ba88aefecb094afa6ee61711303c82bd1974e9f8b799677b7e8cd30fa35b69fcf71c528ca32dc6ade571bd2e119e84e39557c2c75f7a0b8db6cfaa11446f0a7b9fce7fc9d699d67f3babe2de35996a95092edb1320a9180dc81e371a74bcc13ff57dc828be361f20bbd3f68883eae25dbd250ee0b6d3dda74731))
(br 155
(pk 8 24 0xf2c9e200278a7e6418f439f657ffd3f24a2cef0f939277c9fb8a343ebf43abe76259d3281d36af56e6a714eb12b29de02df9b31a1fe273858957edfa102c251381c62df0b8f5b83eae1ad4ad4274702dc54e86c013dbe1b2381ebeffc227fcc5e0ec027b5459c4191d1a51287afdaa251b3d64b128f9b4e2f182135366f5b6636fa343e0b072a0764e94ac2b8eb8d6ed59b478aeda1b8635f47a0c4a6b0ef99dc2f3d46c577d83a3ba24f404f06d0f5105004f28b68d61f0707dc585be496568f41207009f4615d1dc6820bc773f726deff1df46710b3fdc59457a7)
(br 119
(pk 8 24 0x13a347b8e9b6ac576de8fe32081b2b5190f5744437a8dab5bbfcf67f1395a235146ccad94411f4ca378e77f2cce72b479d78d11518e8ce73a3cdb38e853944ac4b8eff3da7e757b51f330db67262f111e5bb826ff496fa54ecfed1d3f35aad9ff989be70e1582b4a314da549bac2b284ea4ca2ca17a1c1c0709105c635a8f4eaf9ea2396649574a6223ea95b9ee75f2f9aa1f368da1d7f83e8eaedbceeaf93895ae3af578503a4f16257ab824713c7a3fc471f2735d5f47a1ba328cae0a12acfab67f737f8155f476a7a838d544d77142b7cce3b51809ed383)
(pk 8 25 0x56e7a273ed469f8de01af52959abd88f5151a7e777be58743e1f2bf472fcff0e13f118b4edf6120abe1948b9b264cd29ad1964b96091057ab7138c5f61f6d5449751809e25eb4af945463ed5d2a1d2a51d095f6513a6f54473dac027f1875a29c241b1891c9b54cae310a6d9c1b1ab26953b4966b5625aabd7f63156ffc3b0ec8fe54935a57f96214d9ecce2f01cfb18bfc4f4e21d5dfc571fe8f1158e1d6c86c768b1eb706de81b4a623ad476a7abfc637ec1ba369c18d4dfcc851ed2b88c4976fb4e41619d2fd7a51ede739dc571d4fd421532904626325da76fb8b0858bf250b84ee711ff3b8751641713ac0eaf87da70c4258f44a0e87e66a77a4b1d87cb70b004f57d33491580de28b69c184a0f8ce6ca9d61b3))))
(br 156
(pk 7 28 0x2e060a9f873661d885e5704829be6cd1b6c836eb0dc211d356fcd47120b36c5cda6177fde8cfa9398158abea95e80d75a3786ee2b36c9a904cefe8388404569d3b392ceb27f39dfed707236067b717959acf55aa43ab135d7eae4fc1cf89fcae0507a96b98aff0eef8e53f0dc68598d9dac4c54f75bb3dbefb)
(br 141
(pk 8 27 0x2be68746f51a226d356cb540effdf87736a920b4e270057e922d0f72d6e092b5476273fcaa3966bf738777adf03befe2e3b0982638d03cfe4bb881584f675aa4d5aad934e43ea6f473ca9be4b17ca9e09be371ec8420bbf6c1bbf6364757e9392a10b099f4ebf6ff47cf2fd1aaf9d602bf67fdee738bd3bc7709283bc71a75fbc267a93cac14aa3ce276272f5539e5ea39857a3bd9d363b1bb130af4d3ed9fc97096ad80abee0a3d6e8d4dbfc4cb70b3f372abd26c2cf71cca87153d495d6e2eb12258d11c85fe12b5cec17772b60cc34223528ed3f2088475ec4de133bfc77bf4f)
(br 161
(pk 8 30 0x254fb208dea9ef542bf62baf46c975bbd9cee08efdb7113abe08690c9315fb7d661ada7bb48e37b29d625bd13b7dfd11d3a230d6b8cc5bea9e094f92c2112d6ebf33ebe0d837b64a4c9545c36faadd7a12ceabf1ac6f0e92958cfc45ee7bd8aebd369dd7e359ed597b4cf2b97927965ee694f6d92b352f0ba5572c6f33cac23d3e13de652bcce979be5612dc50f59afc2bcd57ccf358ca2e3dab82bfdf9f2a738dfc71ee3d361246dc1cf57cd75b89b351a9b5eed39823588f2a66df89dbee22386c4dc59b660c46d1adf69d04d3a5566afb6d9abf7171c31c26f3960eded3c32e7b7dc59a2b33dec4795356aa3c0efd99b7eff8944b4f3b)
(br 121
(pk 8 26 0x3fc75fe5653efd05ddc2b12c676b51af695b2101714db34af438ef3b53fcf0bc178d3a547e609a3ed99e4e0e81f7e6d8acd76c86dc84e27e6f6b905b69b3b0adb64aa39c8e49cff53edc72d6afcff54e04db5ff044aaf008ef9a1c959b7943bc5e8771ceb4935a57908379a54e27c85fed9cf3de77afd522734f471a54874ef2adead90da2f9e57e271dabb28ff1733904174fc363a1bda7db705e515bda9b97875afd1c5a1b085ca3cd43735dc4ff54e6cf34db4f7a5faa7351a0dbbcd52380577e9cf2e5d1f462ff9f9447db1decfbf62b9b49c6b9d83)
(pk 9 32 0x957942eb153c3958b998846794fc042f1e8adfe872237e0ea0ee35657ecd46b88eb6dbebdc1b77b4e6aa7926cc4bfe9d3f83a2ac3ae286e7f1b3198a8be155be6ae22717a4ddba55ee276fb8d9ab36ac9e6a79c9abff39d7cd9bf38e77d40633de71e99c712ac8553df669b4e8089d0f5f9d8e63b1b5ee63469e40acd06dde270eefcd76f86cf3715664a7a77bff4ed5355709e89fd63d3bc31d0f7bc570abd6837c1cf03a3da2f7a9b59bfcfe87b54bdbf13b7f9956d39aa76fd064797a39a55fbda8d54abf24ef3f9ff1e9d1d9ceccb7720c2b3ef06ce0dbfc76119a9c8deae03a78d6c273f2caab4e6a6da338c6fe387fb97335436a7a357ea959cd8ec19cf820741c7895a75fbf9a9de0166cda5aded704d5110e9de7f793dcb54dee265673c32babde17564eee5a1ea78d6b739c973f89de9abb6e3b091a4e8e41)))))))))))
(br 156
(br 166
(br 154
(br 190
(pk 7 27 0xf79ec4f84e4cb73017cae08e98c9432e131be9ef3e51cf56dbf88ffe1bb35c467da57e8d6aa9aed93de069b2bd843a7225671f6ccee71d64e7cfa6d6d99ce7482bd5fbb175723ae833735736a0890d5fa629564f8aefb9ffd40da245d2a7287564129b35da5c67deaae7ceea3df)
(br 177
(pk 0 0 0x0)
(br 208
(pk 6 22 0x3140f45936145a380b7eae316a4c35539ef1d0cf57476ffb4d5db27a36d91fe26db47291ebb31cc75be7b6ab6def7dd2ae39e566da2e1b8c4a7536a3)
(br 188
(pk 8 24 0x26c5aa591d52737d5b8098a391b1cedbfc479b77ce5c5843635e183e88f7e8c2bf7c79a9599ec36ee4acf44a4ebbc287d02809dcd6baf78ac219b9717b48e7de1d5d15e5dbb39a96bbbf11ca4579332bd292faf815240e2d0fa6302a5bf57bee199dc0e35b54fa18ef29e6a40ec5b9bca4ce76625290528572e62c5f1acf3b60137c9a5ef29fb143cf3cb361e109b0afdb64ae5dfe0554a3b64658dbde5b8955f7d13599e291c02366b79b7c1d57c14265a73ff1f91d3b866d297abeb31385615d17)
(pk 8 42 0x1482a7bdf98353b3d4be60b827680d1f26d6079aed5529dd6aaad947a654398c36018beb773e8b23966178c90f1e267517584641c8f9f93e3581b957fe967b0c952947b0f1044bad917565661745c75ed73e358cfe4fca142a772382452758baface4a9f50f23a7a75a6c5235a2de4f786704aeb8b540e26e7c477dfca7a8b69318d66c9f7e5bc7501acdddc754e170c77e49535995cf99cd7271fe275386b9e9fda42916fbf45bbe76c2890cd7606e7c63a1e17b350e670d9dd861da907419764670be55047de7d0da966c8e82574eb14a94ecf54b489c6e2ecc20eee7504b971488f2a9fa1e35805bfd23cfe50e3bfbc376cd192a03a34385d5503a97be16e05668b92ecf27e961d33aabf7)))))
(br 124
(br 106
(pk 7 35 0x35791adc13b9d64ba6ce0f1679ef64cb75a6d644f19f03d291d3f01abf3ad6d30d57c4ca9dc4422d3c9b39ef2d49ae49698b0daa94a6a3b932a73c9f13fc1fb8a2bf92726f1e4db0e1bf54726abf42ac743b547caa8dfbe555f7369e6fd)
(br 180
(pk 8 29 0x608b4173adb82e72d2a27f61b8224b823ace8701ceb2a3ee38e0b547c2a2d866d2fd67ad868cebe114e83e69c302b9a1d664b85d76ee7042ed4b74f8171d43d56cf2ac96f2a77690492ebfdf0748f6a8f2d2a5dbec97f46eb4d53f27ceb77cbf078d935a2c1594195caed9e95275d42e4bb7c7c0a2d0f99b07ffc1f16c967b7343a7e1ab1d4292e170ccf6954fdbe3f4b4111b82521ebf4b8e3ff3c33b4d6e08664fa1de5255e44b9a4abab8acc1d9bd9411366965bc585ce3bb616f8b4790ea3d689518b7ad06f5f5d)
(pk 9 31 0x23c2d83aed62092bdc727d24be4052c4c31c83b38eb985bcf178b127cd6ea0b64f8cf5f7951eda0c71c5f0e28dd427ca9050de8c3ed94962d81b9f43c5fcb97e51ef8c9ca7b8b65f2b1cbb7e8e4f90eba6965f9d6e945bf2e7c372e87d045f76f8537eb8e0ec38f96c818a88f35ca9a4671deb2294a9d566e5da68d940adf91d0e0eef8b8b12eb9e905e6fb8ab372458e90d37c8e4359c6984764713f92eff59a574c92489f30f7f4b182fbf2542f871ca48302fdf4d8a52a472c61d66752eabcd25782f67033ae10cf2456aae326c7f3be90b615061cb285b9571cab3af186b0a8daba2e06b8b51838a412d2844d74f8c6a3876a0cbb85d0eac82f66df04a55d69942f54b9731aa70242e9514994cefb98c1e02467c317819d5f7598a467953658c726ba322d74a34fbc8822b7791af641d9ee8547a3e61a43b18f90a7821aea4aca7cb7c26ba7e6d54e588290e3717b8a4149f471dfee6cd196ed95d1c7fbdfa3959a1584d77dce25355308a41e21ec23a2d93ebf0701d55df28cc351995624f98c16e33fca4d62ff66747cb3d5f54e5ee8e6b9b23e10bcaa90dc1e5fdfa55415e58f957c5b037181cd7b72c61c17fbb7f4d1)))
(br 84
(br 224
(pk 9 27 0xf785e0db91d4588efbc330319124a688d66d06f3ac6b4abacf5f71f052091f7afe425512639c261e26d75aaab9b291e1bd0efb994cf44333e9ec64ab36aaaa5847f50639c23ef31562f491ab937522a47c6f2f707a5f1c4a2d813c759fe9191eda25631339b38c62f05aba88d59b4939194ad547f093e49727c3bbe1bed527e54faa5b69f71f3298a35931c99ac52475b39cbddbff7c8e150d99a3339bd6c2612900fdfa9573ca1f3d89bf3ef09b37640a7d4dafb8fd121c745c45cd9bee62d9f44b62bb23bfd5db2f299a166fb97bc364dc3cf6ee7dceedf21e98fef05d769575e4fb982cdea92970a15f7def36ea8e764ab5161a21457fbcda35a4b2ad3d3fd5c734a57032a10f3a95def32ec9bc24378eb08368e2bc590bf90755bdf12bb2a5825f96ad25853d1f2653695c373642d15d052dff5563b9727f7c3ea21f23651eb41fd937c7fd59b07fde7590a5247db)
(br 234
(pk 8 30 0x12ae6a257a66b10b81a3dc74391dedf532d85f58efcbad0a6a41bf5e5594b14bd975aa9529d85f2f9bf1958e06477e42f479de1e1961c5355155f5bf44f701a52eb4bac2f855339d4eebf53d1d28c5f30cea9533ac555030b93ff7086ac4ee150b8e91d17d63b6dd79564f975f74a8f943cd76a7ab8b0bf287a55557354b6cba4f8d9c49514b99ad0a5590b2ad332bc5f989fc97fb6062ac27b2557697aaa02b17e4f6e6312ebc3a6d8b9f91781c390e0adee268e0fb5692c98e0a7f73257245f22fc3bb8cd09f349bf7dd86a4776cb5c24e198939931bc0083ef7613eb35069842c3faa5eba22f7059d355c86f604f6b87cbee946a1d058f8fe728be6ba1c3eebd4b0e9f416efbe2aa262907a74e4f36b0aa9e863bf23587ff59c4cb66b0aa4f58cbe6367e536095d57)
(br 116
(pk 7 19 0xd92501137181ce5a4757d2fdeb61851bcd70de43b8cd5a46f95878ce378db86bf5899465a4ee1bd5c241d8b28a7c27aae0bbe06fbdcf786735f7a8c3df9d939be9b53db1dbe2aa1bdaa966d1b9f21c70f0bdc7691ad7edb51b1d0695cdac89e1b9b)
(br 92
(pk 7 35 0x1b2691f4961413cfa0a52a757147ed4b0ba4b8ac2fafd35a09613a8ab369fb2dafdbf5ac707f97496434a5f5e52dc875a59927c4cdeb4b379a495bf3935831dea0632735537da85713bfa2368d97fc10e4d6a237bd7ef3d07fde92336405a57e81ef516ac4dad44ab36b08a42c752357a5bd4d57ebde3edf27e140fc2b49a8de35a6d44fa2a1c9f2f547)
(br 254
(pk 9 29 0xc3cd39337fc0f03ffe0f8ab987d39d9fcd713db566dbf17eaff14eacb36648cfcdfb17e1ac7d96e6bf731c0da162ff5a3647c29bf9d2fcbffcc92db8b09edcded392159cfcbdaceae323a8a3ceed235bbe45503a558a9c867197cdc703b89a91c5436729bf783efc9ac2dcf5841201122fbf266b2c98f7e75bdc868af0f62e4fee22f854af1f378d692a35aaf9a05d8b48a4e4bf07130e597c4e1af17981ff151c23b2d0b553f21275870ee067f6968f0cce73e9ed96c2d70e47c6ac60befc67a13c4bfdcb8a454e5d2e3de2fdbc4df1ba8e5864df7177c617b985654775f9d4de1af4835a3d187852f35cc5b3eafd8e70536df8f935d84d5f70dd4869251fd0f4dee47dfe19aa55503c0aa2e637061fdd5e559dccee6870613bf7392ad0eafa471c57b557fc8a58550e434d55e07dafe5a46bffafd15d562ee324b394f42aa1c86aedcd7ebf4de18e1bcbdddd0e1782c2ee3038bdfee31dcc7436957f97d3ef5551df)
(pk 8 27 0x1aec0ed209554530e0e8d245f69659fda11f7fb0b355c262f1447dd5c88b3e49b1b21aa292827f3356a4a21b734f9b24daef868252a750716814fecd2b76202ff6934805f42cbbe38705d28d64d8b404990e52514278f89fc37e0e83ee40ad96a1ce9fb8da2a4a5a46f32c7141f9b95738727663aaa149adf71a5b5c9eb16369a5cfeb1261e113d53e2bb5e23d4f5057e50e61a0b858da55e680a32e40eb6916ab17abb8ca5bb8bbf5378171d075dda7ee0ea1a4f90ed4155eb55df))))))
(br 74
(br 234
(pk 8 25 0x13393ac36035d6974c277251549cc76da2faea7504f0aa48dea7aff8271ecb5709f10b75223b18292628bd61d0a8afabf50a4d698ec37e5fbf21be7c758799e59bb82dd4b343744164ea5319f9ff7123c4efc43a3fa9845bcc3eadb32cc6cd54b883a305e925fd1be85f2727d7f465f93d5828e9b6154b52a447a31bbee0597e3564d963d49ab80d953387426522dec2c30dd9e1b39379c6952b3455277618eb18956d3a9b4382c4c9b35499d6139d54bb49d0ccc806d7633d4d751bef44a9c6f196adc59e43d33e75af7078640d46fbaed52c2ee3d5eb3bb08980af7bf570ba6f4916afd2a874bedbcea4b98dc6cd0938c5733e4ac21d3ad7b9ae1bb9df)
(br 244
(pk 9 28 0x1fbc3669fb3e2d84c66078777294c2b58e7ad26e1e3998ebdd2f9866de15d304478ea2e4cc112c903ffc0b93f28ba0358b94ab8e2912fe1cf11ded765132d62573b81802292c640fff2170472270e16f04c5be484f0913d2fbfd1ccb17782609e5bddb233e43d841e042e930ce11bd37160555736e8866d9422609ac299f5211ec404524a8f7364d337040bcaa51464d742d1083479c36ed86fcff2ec8709f8bfe98e4b7e72020dc9048bb85526b9a137fe05b8c0eb125c3693aa19c397e05e5168a58635b3d85f4db28934597ec1e25547174b8c2eb1c657edf90de1bddd463ae7cdbc6f9f976ab1dfee691be969d28ceda9163ab870b68b3e8afc432e2e34d96a1c57cebee0cc236e8ea53687198d5d1a540d52fb9f54b4f865765dd19d69b529d7eaa431da25cb9561d03a7efca5e4fbeef56d2c40d2aaab8c12d207010f5ddf1bf30da4334aaa5b6cf7e49baab5df)
(pk 8 28 0x94c67d6d9aacbf784792722151c3cc1696f9ca3afd59494386399c2a996c2f85e5d19ec36514aedab8b7aacdf943ec48b1b8cebb7f8a56662414eadf8c65d32accea57ca8ce3a16ccd189f16dbe67e30a97e4a97e52cfe3f7867f7a1fdb5505e477b4d70db6ca30a6fe8d4952470347befc2f43caaae94476fd73e238537f4b0397acb7469987465e37bdc735847eb45c154c10777cde01cd6476de7572e630d93edb45f2eafd51b4482fef397ab683bf7)))
(br 190
(pk 0 0 0x0)
(br 96
(pk 4 8 0xeaa7727d52c2eeb5526d)
(br 64
(pk 8 27 0x25566cf1db0c9f3947bee0c70e7b1db3c3ee3ca99df761ac40784efc5c3a5f8cce42ff79c732b82d54786edb2eb48589de90bb97f51be880ed2637b5f97dd55df0ed7f521bc361d09066a96d309dcca67011dc1e4b9d68b10a5f9ef2ab209250bcf6952661061d99ceecf5d9ec09af9ce252d12817f8ee3b32178ce33bba5498b3770a6881a084edef4be0362cd580d2aac5541a883dc9455f39dfec60cd2ab3cd0179aa2e09ce1b0103ceb57d160fb92549aa412198a61ccd7d0e4ed666561338ee127fc39864a67261dc3c2506378258687130540ca9fefaba19db44bfb6a9daac27d4587c761d98ea47d4587c2f33aa7af2c70b3d68952a26366b54ab4cd0e655885e75d5475b93972aae259f93e0bcda121ddf79)
(pk 9 34 0xf531d8ead9757ec86baf3699cc64bbfdf463fb87cf04f5a24fa8d554def80d0afbe4fa8c05eadfd36a5bdf16013e82c9416f7dfcdadfe07a89ab3b211ea76c3473b23d5c8d806f72a70493e379b5ef30d36b0da880d03ceb598ef086faeaccc675a31cfbc8f87a7af501aa94f70b8df4eb94382c52c359b3dffa412c5d546e6d51146c69eebf584da37a2d6383c5577d9a4f8def7986ed872fea37bdedb427a1f0ec328e78664a258f1ea8be5c8346fdf263e15234f73b1ac0551b5d1be964befa03e77daf166d517f81eb1c36c110efa3b3f08baab09f46f9f67e8f3d8a56675a755f4d9fd84069f2cf30d36b6b906875b21b4f4cddbfec3ea0d338242f511d86780f45a5c11da9687cbf55459f4da4a3585e7e3e9bc3e46ef7b6437aa4bedf0de1f77df772e3e9f2e0b3c36035ae01a6da2f0b97915c54c23a2b86d3dcc36f7691f0fad34b21a60b7d3d369bf46e5d44e6df1dbf4913))))))))
(br 178
(br 206
(br 214
(pk 7 27 0x479d45571d0ef514995a6f69f6071bd48cf275aa4822ee1586d33532c370ce4d62e323b91ae781c94f6e242df99fea21f1a470ddc131a1a35a8297e49a8853d7e4cb2092e02b339dfef5679da473186e1b7129089e669cd4ee2638d3fbd437df09b7e918d3b3128557292c86905bee0e11a844f8d2775924d66c46c2b0cf71f)
(br 110
(pk 8 20 0x6993dcfbcc714b8e759ad263953874c0a13ac81cea8213608824794aedce1c6793108a992c61f413d48d666b4c3d30dbc95f698aa43c26ff2ff478da0b8220e8954e2a507652467959637953f727bbca7c12783ca5c10dc5b352766c29c2a9c6f7a87f7c38c38986e43b2948084362bb16387ca40d76c30bd9aadef86587e627b6607130fa556fb57942c7d59a32f2894ee5dc77ac29c3e1bbee2a149ab4d0e1ba08e7625b37dcd86d90daf7795592e927b363dfe02952aaec2961af899a78614859ec4bcc63871b40abb19931c6c01b663e7adee03bad9a7113f2c9b7)
(br 204
(pk 8 24 0x7ce5abfc4c16f29ec0acd6ae6c2e85216cdbe02b0f0ab6e60f87edbe877b4d691c0eb3619b7356ec4d59eb1d42f255b03c0a85bb06c93cb7b354eeb52f8b7a3d37d8ceb5ee8449f03c0a475754867720fa53db88aeeee3a1c4c278f1e5d49f2177cb122785563817da9be2e0fb7c1d66e6a923c690f7dc9f21a428b6b7613c8db7d74139cb47e1038ae29cd3e3806f14f4d313b523e1c7c0f7329)
(br 96
(pk 6 18 0x584e6dcae8f1b16f490dc213c6dc96ebacf5f9edcd267a9ee3049c1b7580b53876b97d528d35)
(pk 9 32 0x4d8d9fc4e7dffedcd94901618b4ff5b06c9937ab7052f8f15c68f56607148ef0f1fb588de565d49da8551a26fdd8e7957c6a0765f98d0130581c9feed46b3cbf28536b678b4eb5eeff3ec526d8f0fe1758b3dcc9cea2d7f855305089b580a5f429d66d3ec523706ea712a1709f9227a6df746abaa5eadf5f9fe49356118d94a34335f85ced56d76e098dfd09e69cef282c1e616cc57e69fc58e6859fe29269b39c1733613f561cf6731d865d9cbd87b8f6584ccd0b61bb48d5889f94307d562f2f1285f396a0d9ce1b706d42d97059afee799ae272e08a4c6cf01a8d97c9d7946e36b3d4e45b6166c2ef925fe14eac95c7098b81de5182fe6f830d76213c22beccd32866ca12613d5afd7fb084cc8b5ac4c27abee429096c46f43abe7f1d41c27a6178cb9795f58ed0d75f3eb2cfcaa7f0abca8f71f8c2d7facd842cb1038da527fbf19c0dec3f94e7938f8214b766babf13a341e01b18e0ac6fee1dc6ece7a151ac6f13ae9662bfee0747a4bac732cc3268557d9e02fc8ba370c76a7fbac8da9c6caebeefcbc5bdd52293f265a1c2aa5398df742abbd5bebf05)))))
(br 230
(br 110
(pk 9 31 0x4901c92b32d96e1eb654aa974ebca15bfe49eccfea2c6dcd65bb565dd8d64925bffb3c29c17c877724f07af2179febb9e8cfa958bd63cb7c20d687b127ceaf532e90559adf3a87cab3bb518749313e13710cc31d5932b8fd4ce13c2328ca9557ea3d756ac31c37df1636e4fc7963b887cc7a4b16a0f98db2e0a3d5fa4f863944b8c3397ca423d947179871e59c566a59833db36dd3d3b9539fa616241c42ffb713338a4eb7091fa6599acbbf73fd6221cd6e30372da6d128be4f9fe09f190e566a060ff14bd24652f2b34870a597989758b9bacf7ea10acfee4396c926b763d6c2bf671ffbef6bc4c7db8f2ee97c2f629cbd19a6df34f55cc6fb0681b1985a752038a9626b9b18c9f9271bd6879f581aec64547aefd213feed5abe7b709e263c6a2350be92372cb39d0d64f8525bef8f7660dacc54b32dfaa48c35ace75d4cf09abebf250aa8f5857e8961e8f2915853869234ee985e69acddcac90e524f8d625b126cb6179de7a43f947d6179dd763589e93d7f23cac314b44b56c27b6689b7d7e82ba76e770bcd39e86bac85b8f415fc9769fb1c589492584bafbaccac870617b4bcac30c772f4621da7d46d156f86385e8f47a27f554632fc995f70705)
(br 102
(br 62
(pk 8 23 0x1867fbca15c64a3b0395cf60242dd9ff6697cbfd2296ac0e7516cc126b129d1acc53d8374609f56636a2cf933acf69b51c9656e499635dfc77d24e91a4e9295c6e5c4f14f6f1a4967c98e5dc93660250b8ca47fc324bb41392f2f284dec6bbd4fee1a75071e58cb15d8593ad3c4d29466dd89d622971bfb71c8eef515eaefb9241cce97ceb51bc8f2db7f99d2f8d6a332ced3049739cd52437314fe759303773a4d37b71cf)
(pk 9 31 0x16230bac5b1391f6e62ba8c6a1791d63eb6ae37e74cbb38d8b4b0b3c8e7b57186fe261abab4c637934edca192fc92f5bf1b92dc094679b102b6e92d2aebf2c42de51f5a85f05ac78892e5a5ee6ccd1331a7f0a1ce1193189b8afc232534e79ce2d0ccf76667b8d3ab134f11e708d6357c61c6deca634e929d5c8b1151c9b5d53d616a1d709319d1e21af20a9ac427e595a44eb5e3d33ee693b6dcd7509fc8ecf0c71e5258a315aab948386b547b5ca51ea346bf7496072768d48ded3ed3dc4a742efcfc6b4f4be524728d3bbca4a4b89b347641a7b3f939a50aa31542925c76854bef57167bc8cf855713f6349b36109e9966341a3cc3c29b5b826ad28ddb1e51ea71a76e493359f67dab214b79762984f33d29fde45dbcc39876ccd6327fc5466096ee4cb185ae2dec51b))
(br 112
(pk 7 34 0x698c73152aa3cda773aa3d7dc5b52608ed641a76a1546634d95dc10dd6ed42b8cb6794ac72c49cc123edce38672d4d5e130a8e84725a0ad749625390d27cfb03cab1ab63678a43e76c76a925d1aa379)
(br 214
(pk 6 29 0x7df4c5bdb79d53d7a8a5360dd49f67abb41b879a41e608bbc121e798d036fb8a9d5ea8d3cd890a41a2f1ea366bb186e27cba2b5d8a57e9f6870bc868553ced8cba31e4f9238d69ee97c4ebf)
(br 38
(pk 6 18 0x1daeb1d52bd760747906cf5c1319f68d0460532d74d452574bed9098e76f516b0b344d0aa97040a476a8727)
(br 54
(pk 5 15 0x43637fc9c059b3fa8cae2d016a3e436c2d51c8f97052f9823598deab779)
(br 74
(pk 7 22 0x1c9f0dd9ae28f57eb6f7e49f253994e6b20d6d97f621ae3c9734d7435fe426721ba36d2fc5eb1e7ad901cab6a650d62a213c9eaebca630aafdb2ab570728ebf42aa48ccb3186edb55a8c6b5fb141bfdc69fdd0f7125d62294f51ea1d468459ef527)
(br 234
(pk 5 18 0x3ee11a2fa7a15398daa4ebb72ba1d2f9667635a8c9f6dafcfb)
(br 44
(pk 5 14 0x2746a3d5fa7d93ea3668b40584ae4736556bf)
(pk 9 38 0xb156c93c76e08a4eb15b5759bee3bd97a9aa8ea31b32d526a428ec9c1dbc8cc549df941f611c295d523625da90d32c9f24f793cc1668f93b58273ed1e575191d84f21f2db31c7a8dc13dc11dad76b24f7e45bc4765aa4773658f8089b2214d9fceb25c5a6c933db9bfc7aedd9ac25d84427df93ad85f1745545f6897abca9b1846d1da57ebee65b82878d6ab6d630bc91dead547afb8d6a33ac76575483c13a52cc76ba49e4779537b2780afee4e02d93cea18efc9b581e7da8d74766d6a8dc3ee35a1d088639f6fc81e6db7518ecaeba47129d13d37c3499fc9cdad17d25b4481dc62dc0fb30f3678213bb4b7853a928ed522de444a3d5fafc9f6575185527cc103cf2476ac682eaac8691d246a979db2dcc67b3aa1dead3bf127adde4f236c7183d52375a4f9f65751bf2f5422c2659827681e6d6d86c966f30afba8ccb1b4d89d088724e7916f8d5d2dcf96a99b7e83411ff732d0a02bb1ad628bfb2fcb09e4b3bf619d6a9354a5ea7d91c2adb93ea32b8ed6844dac0f46cf709f43c9556e42aeba814e56327bb9b25dbb1b3501c9c2bfc8d58f03cb592e6093e6d68d2e89cd60b7b2d546a3d7e4bf79b151821405eb6e3635b96d327d563b571b45e2fc8349f0bcae6d607a34bb6e279ef3d))))))))))
(br 224
(br 110
(pk 8 26 0x7a8ea72fea47bd442ff75a521f5659af2b682f3bb4c86cf458b6b0cb616deb7b8df2954b9bca2785b223d9af2ab2d323c29d3affdf6d16db3638de358170721ec42f6980ece03a1eee6ffdc152a4273dfee4792e52878b787ee1c2f21d9fa631d650d11ec252ab294ea9f541128f58ca536e27c1889eab0a4acb724c91ff88696f1df3c6597eccdf7dd0f7a80c7969fd360e044af73a82d59096955e53da759a4fadcd5e1817ceb59d48da2a014de12cd6fa6d7)
(pk 9 35 0x125b46d851492b0b7c46b8353b7c0be36ed8c2da52306d233ee826ccbe54ed733eb7e5c69b6cf429c6f1ad04fe5dbe7d6a4660bf297cd75bb93c4fdc131b7d3dd7bb0d4e76b3ef044eb4d9f736b7ca3822b74f73057b9f2fd662906a3ce0b5548cc14f40e47b5cc6db4be03db8eeb3fb9660890a71294a1434fee16c0fb28741054469f8de0ab2a8d3d0d6a37d6494bf2e4f5b50d0859f89ccfaf720d209ae153053dd1eb7f51f27c6d1f2774f4e4f478de4f97c90dbf67d95cc34ab3d40c9dacdcb0c7376758a40525aed6170533d3ed3fcf1679a835b30a2edfe0b25130b8fb0c521f73b413c94e6173c6f27db77ec36c289d8e13a92ed613795be567cc73c46989c284ecdaa210a5c85e9b30ce5070852429287dc4ed2e59899cb8db8070a9b5d2158257214c3a6150a70ed666d2d95956e3cd3f539f04699d8cc85cd713f8524de510ac2baf2bd44d068ad8ec338579691a7e39758212ec281e6f97944c059a39b33fb8eda6d56182c1a3957471b))
(br 112
(pk 5 25 0x2370c527ac67ff61679c829b587dae8223b393cab6a44f014cf9fc4a7496a3439f6d5)
(br 189
(pk 7 22 0x1aa1d7fcb3293db998a770bcca1770458d9e6de9045ea92a53aa74fc419ee3e6ac683e4e573ecb7b1d3df149eb5a7db973157e6516f637a2b0d6a1a52266a9af520c745f15aa4d2e49c2a9d4313ea35bcf64d6bf61b)
(br 62
(pk 8 33 0x7a9f93b734699628f563da8d04526bb8e679c994f7a6548d30dcc643edc60d4e2763a7a4e021798ebb58994aee1ae09d615055a69d92444bc5305ea631f2df6da9acdb97c7dced63c2afcba16eb1c6bb530ddcb7a462aa34f50d0a498ac92ca4f79b3a93dea77ade86a21b6e155c72b9d4d64fa8d2fac754e85253846ab88426051ea6cc6fcbd552d93d3e844c15b86ebd051050f13a14b7bd3abd513c5b8218f53d2721a6b0d71d8de2b32c31d17cba6bb1cd3a951bf2db28c7d7e1557ad54be008a1525b93c444af4cad371a2fbf2b1f973ec363a82a821b8b610b3db70dd75c14d865cf415b6bf16e6b6293d6a5bd8e72782bcb834db8d8ed5dc89e8d8d6b1dcbb44afdaba697c4eab5fb)
(pk 8 33 0x3e14524cf54fa9191c42b9aedb9fccb1b55a7ba5f0dd1aa9cd73521abf1c77dcc69f4bc6f6de771662fa52f5fbca0a9b5640517b823b9ea7cc1af57dcee18e5b9dc1be9158ab693d44f329c9e27d562dc4f55367558ef5628d6a719a82b1daf7a08e4e9dc1524fe4d96f1b27b9a84467c47bdc0f4f74bedb31a2fa14767e75553a355cda3e486b902edbcbdb6364fa2fa3d7dd1a58e6b05d978db14be4b7e5d5390d6895fabf5ee99fe4ebf611f567e0da6551aecea2b25dc6b1411e5c2725398ad93d3dc8351e6908326f45553882d49ecfd1a7d95cd61b4bebf6851f)))))))
(br 180
(br 151
(pk 8 27 0x6a1a89d753a777aafccd1f1535cb78b24f5c87a4bc97f3d2487f544f9c64f3f0d6df6c5d021393e7602edc0adb95e9f2494a6ef42b8b89c765d4fcfb6919c33d80bcd4fc7bdade369013ac520f8e9ec291738d5c2f7822143f98a5e52bcb893a82cee1f074be1ce3cf097f53f97cb0beb1d7eb6fe3af4f28f08c3e7399c8f7f3ad0eff0105b345c75878ac8d7733e5e75c3b3614991953fd252e549fbecb757df1c695d58ff3f3577ba149fe91fdc6576a4bd2a3277177c5e6ebb9)
(br 139
(pk 9 29 0x747f7d7fdf7bc7f72ced5acc0f73b74f40367e6fc6894d99799c7f03d246b172737c7f1fe5c1f1b93f6ced8ffc752c0b9d43bbe034c502e0b59f716d8b4b77fdf670ddb207a4f5c8784f3f0dda25f73ecaef787f541d1b0fed57bb98fed771b091f0af786cae7d9d83fefab79e435df97b8c06acd26dc369b1d86e97ef413a49c93598b55f017fa1e7d37dae6fdb86ed96a80d01f7ae386c14db284ffbe9d108ace4468b854c56dbaefbafd50b969d6b4607e963f939d50a054f5a65727f1eebe93de6991e8bf5caed29e8ce4e4bf64a1e692955e97b677e0b9bf3f2f74c7f6a4aa8dad12f7ee31fdb63b3cafd5cbf75326f85bc43746a499ec3490dd1afeb3389383ec24dcc92764582b64a17c6c9fdf80a491b9b8da6def419b7693eb6d4285139f7088e77a0bc5a1e7da8465b6bf7ac1891d1db8c389576a0cc3d7e9fa140d029c76df6516899ad13bfa4acf6dec3478acf33a33)
(pk 9 29 0x17a54c373ab69ac771cae1b22f98ada50a052cc118ba1ed742bc93e048a9471e7da48fb359160a0ba147409d328e1dc77be7e072647c1c2ee393e877befd8dfc3117be1b69a1def9f93f2b6c8ec1e0c9adef0ede9d42721ad32bfa8e61384b7deb2a0a8bb4c27cf1596f7ea7a2b8e806b14ea0bb4d2b2f83b0a056a2cc5c3217070cb927cc51f4addc4ad2d94e64fbaf71a7e6571c2f7e23dc9a8b6dbc9f0a9d642e786bc35fa4b9d5a6574f40e774a33c4fc5d9ee5f9b49939bec771f27c72d5c6654a83aae755fbd495ef6730c3edf2f79b482eae0e8d91ed48f7dbde0fb7d673f0372b564fedbcce3386e7f172b81407bd4db4a3457924badf4c176f9e45e1a8baf53e4ce1cb32b87d7aac9f69b47b4f18179f98ae3a3cce6a570fab2d217a6c56ca3321e8f6781c0af56895b92e3585eb33aa96775fa7bd7)))
(br 190
(br 169
(br 154
(pk 8 28 0xcd3390586cf0118902b822b4e98ef4bd772cdf7066f8ccaff9461dea54feff397331cd9b5807be414aaec6b731537adbf35e536b73e02a13919f1b805431a7d1ddf72374c6b56c9b750b9c607a566951cb99338efd615d38987be1af9acd42727b73e4ec6c58f61d15aeccea1564fa1536a353a9534bbd18060a388328c8235aec2a177fd94a9560713459f41ae3417579b79b0917be391ff99053aaf92e9b5daa585d635dc6cd1f27f0eb989969beaa9fefd09b7f0c7326ff54b09aedfbdd9e4e6c806ef6c4af33385c0c4ec2c33902976826d6db679f51aff4738cffcf1750bcc05a457bb9ec8b7f18c33db074cb4757)
(pk 9 28 0x6cfdd5959bbb8caab2a8d7e9d7358cee67ec33b1b8ad20d6eeda62a54e30915935a715a256665777e43a753ec20ef8cd0f22fb44bf21d2b1c8315c5759bb85c411d0cd2abf40cea20877f36e3bf3e274eeebb168ce61b9ac2ba089e90e25272fe56576eebf47fd23914f5c8bcf2dc560c26d20950aa5fe5591c0f9938a8ae02ddc3122e3babefb9f1ddbe0702ac775de559b0b3d86617d60b72d045babbae655fa8f404164703a5482423bb0417a30bb7715aa84efc9ac58e0b0173c057a41df2dd5f499e13c23c64aa3cca770270cc319b8dfe22c9db25d61238ecc5e66ca14771f029d433572675c0e2bd9eee13e91acebf18c5571de8c5ac6b03b0c8d63096cf599d629411a536b36fae8ed1a6ca349d42c247e66909725b155693ab985c3bbe51b91adc67dc673f30e5533d55c708dcb47a3b95955fc8e76f3eb039864730e78e92ad6467150191c3a26cfff2ccce7ec3be7f3e36f3efd04f9e6b0d6eb8b88d0561459aeae619c8d73f19586a17fa115bb96adab28d4d9c56de8f039fce50467d550a055fac36acb89952a50f1385ca47703a667b1361866154a8af1e8a53f1add4157337761e9d3))
(br 171
(br 154
(pk 7 28 0x19c4dabfde72028f4f6945a6cf35d5eec215de9a6ed2b7ea2934c1c7faf7def5138b817f5df0537a8f4e97a567d89cfb9e7bcdf012546adcab03fdcf51bc590f66c38957bef50f46bfdf94722c7bbdbf48d5ed98ca336edcdfeb3bd6ff18f7875748ee377054ea6d719df49ef3ba3da32cdfee2c2df51afddb)
(pk 9 28 0xa5c7be674f804b6afa35e559b64f6cd0dd760eacc2b5d99e4de80e29aa97662b97bc87397bc0eb3616fae92a2a3a85c374a974afa414761f21a4395e36f95f50c9e72e30044dacfa0516caf7fb9a3a2cbdeb8bd29f790f4f9255c3abaefc875ef8795d741d15b49d787b6f7c6b42ed2df66b98a9ef732b9bebd4f8cc0fbd6ecae0521aa938abd59a547292df1595d7a5216d29be9f2ec54f7af42a8e14f5d8a09f5736d8eeb8aceebf42b3bd5431d3d2c7d2f7fdc07d8a95eeeaac55ee4faaedc951d47b59568b15d2e328dddf721a12ba949f74f8efbe690abfa55b7dc77e994d12fb8b91ae31d5eaeb92a74f5a8d242ee62b292e91d667abdb08e93811deac743cf6fc9f5b2db7bcae6bb34e5168d2e9fc3e047665eb8bde87a48acef86470a70b8ce4bacd3ddb8fd86e3b1386088ec5411679489d1a23f5d24766fde9370e13be97487e247fbd9a7b67d3))
(br 179
(br 154
(pk 8 25 0xd6d71b9973dfe95695db9b34a9b3255cd74af89b3fda7331f041d1fea44dec634f5ed3d9759a71dbbad01a7acc7bf4e6ef7a0146fa24bd30827eef6ef84ab4ae877fcfec22961b3dea02fa6c87634458e9ef4a95691f25d137fa381d38af2b347eef5cc35caaccf67d1877a8e6fb393f628df7dd12d254f1a7fdfabba3012b31d67d9539e1ec8b516f56139efb3c7c91c9c5fbc26304a4d7cfcbfabdfe2eb2cd6eb4a9b302f9779b7a7d6891387f45b4abebb27c9c333b8b40bf1a013cd5fbe2bd9cb3bf5ef3eef7cfc8e6db1c35ed8027f46a3c5a029fc99df7de507789ed9ab37fb6c7caecba3598a7e50bb26d57)
(pk 9 25 0x19e3643a0324578b77d5c57fbd7a37f3c4ee7d721a6939b9dd813e86e2b920b16b6c3e75ccb9e9f804dbbe7b072b649bbff0dfa32bcc55bb3c3a9f733bd881d69f558b35ef51bfe1c9219a66774bd0eff169eecccf066ca8f36af5d71580a1c87ff16acc98ae155d90d0a73299ca25ef2bcc547bae1d0b60f863afccae120cc0a1b9866b12ffb3566bd75ccef7a34128fd321ce60547a14c57be48949b7cced3952dc25bde67a9d585527d704c660bfb7351bafc4dbcf3d5ae1dc29c4153f1f5c59e4e12b9866cebd3ae2bd8e05a92a61c54decf497dfa22cd73155bcce6096b51de87d2f95dfc6b90ef5617cab47a1571ac720beecf3f2849c3efd77aa7ae3afd4f90d0a89c332087db47dfae77be1963e066ae9f9eabd024c48eef9851c413b0666b067667127d3196316cc829fa14a36d73f797a13feb827d46b6c7f6f77d3f479be7620adf09bec6855dc929))
(pk 9 28 0x5190c4f96b36487ccea21d184f16736b9a79e853d47ccfcb36dedf13b3c860a5ea1c2f494651d541543f3162a3d3b79b79630edf137b42a0a34c3d9cca7534e99fb026bafbbd46b28ecc9f78910cac193c9c390e17a45d6df7610f6f148b4caced351228ca58a18d55a3f7cabae572bc3a8f0ccee7a9edc4f3f9c88fccd65dfa99654bb7521f5911c2566d33d7de570aeacbf9fe3b6fbde4fa1d52d12268fe6055e82566af611c84f768f6897bca240abd03b4c1287b381c5bb9bacbfcae41e8ba4d859ee3bda13e645ef9368e09598e8e51e7b4756635bde69a55679e56367fc7603ded88df1d2ed1e0eefdeb88ca32a19cb960eefa8798470ec5cf48f23cfcd96fc687c877b2e24e46b7df46fe9994427d34d8cae276b9efdb292dd3f274b77167b7c2d938ea54395c952bbf8f8aeb128938a1d13669ad32a3cbb46b3b44af412acacc56cf770d62df6f738781cce33d64ca41029d7486fb2949fc8e2cca4563e2d0ca7fdf4cd66861aef42932fbcb3dbc3716cba37ca44db7a4f347b3485bb0b61c2b5dbb8ccf5176fed5a3c86bd5c476dbdcb0aa50ef79d41d47a51cbb89b7d9ed31582567d7e3))))
(br 188
(br 198
(br 76
(pk 6 25 0x33551e4aa828c85efcc34d2537e69e65ad9e05e6d2cc621c680bbe1bd53af23d4e7d10f6d2f9042f015f92086ccf8edcbac71d6bcc29ae1d)
(br 28
(pk 7 28 0x2eee64327e961aed5b3eb0a491d36babdc332087c658bb5d0ea6d2a19a31486605ddd47a46c1b41478f23f3d01e0c8bfd7a5f06dfc1ddf08f435d493fa6d7bb54cb23b18cb9ee478667d308bb693b86617c5f319e482323ed52ac1bbddf61d357af10d1defb700a14c60eefc69aa4f57414e68f5d8a423696aadd367f030cc0a414688377dae13d1b7903d2fb973b)
(br 102
(pk 7 19 0x2a76a8bb5fae5cce3317c829780ca42efbbde6188fb108eecd332698559ff22bdd7ca8645e0bc0d6391c7d846cb58e9b737cb791e198fb1b4bdd7c282f99cfe0367d82fc29490a7122dc1cf71cbc2b18a9cfb8597c8252c3697b08468f770bcd59f69523a34c14f73c5610ab97bf06e91825553f8bddd7ac77db19951885fcb89ca5f3199cfac2d779)
(br 54
(pk 5 11 0x23c7677693f81add1aa30cdd79d781ea13f8eccbdf)
(br 112
(pk 6 16 0x7d835bbeddc9f08d2ad2412545cfcb2e960bb79770299aa91ff730b4d1865764169671e5f91d9fc7c8cc8be4fbee670ccc7889)
(pk 9 32 0x6589ebd8fe3c1a0be6d964a37cc73715c8437eff45f4742a192609e32c29d33208d0efc574b398db0115dfe5a485ebd088a5cddee21b39f504fb73187c91cc6724ba6cfe827cf713da5cbee5cbf1ed76b114a159a19cf58650e79c99c05c4c60a2ee15a6e2721990e34fc814cf88612abba5816fce47c94b02b2c41a31cfe1b0ce7ae5cab19fdb0866562c30ffe67d59813850db64fa1da6c317046ee479deec9ee9033f2bbb751ae83b929c060d9908d773d0cc32870a0b6798caf5ee22feab2d1aa37e4579561982d9e2f214cfbec32c32c5a2e7f0bc0cceb166fe40a75bf92309eb2c1701ece2b5d430ba05ff76137f1863cce7f03194dd2311df98d308cc8bfa45d3ef6cc7638ba75e0a0c8d98cfa4fbf590bd78771f798db3d0cbb0dc691d0682182ab6bb0139c6cfa19a34fedb33e097f2863a2340b7f3dc0597c1bbddcb8d2cd0f72d67d56c04e40e178ad0c64c621c688407b6609dc333fd8f53821c2ae90aee21dee7fb19f9199fdd7a48d040ccfb58e770bc657b8fcbc9742a9093d4f96b24f6022845e546c291d551c498d7e9236975e65a5f3b))))))
(br 222
(pk 7 22 0x5dfa8f9b7191be398d9ca4bca5d3ea3dbfe4e3a6f7cf6cd1998cbb0db3a542f137beff03cc53e98cc81dbb5d263ea8289fd2771cc663277669f524c6a46bb6927ff58f50617669f45bcee178cbc882fca54ce629e41bbb148cbd5f6209d9ea85db2dcc6797abca7d4d9fc712db03cc575e05d94bebf)
(br 86
(pk 8 28 0x32cfe06279a1aed7443a46250ce1425198c9ad06631f692c10a7d421aedea7ac5bc16cf3125baf705b3ced253e9822df3a14b19f94162805686cb208c79e99ddc98e5bc281c690a2b2bcc5796adc44c3afcb8cfea332c7c16c2b7671c913613f264fcf3b707504f580fc2cf517ddc1d199cc2bbb43008beaa25619dd31ce4140234319e68f58ee3862b068159c3205d96cf4302fe465d982eb16188574fca08eaedfad17cf28e7aa7a47b198ae245fe4cb3b0465d4f8936e3b81d2a9)
(br 106
(pk 6 18 0xdf7771a55ea0cc1b09ec7bbf0497f670a6b9eba4858d238e75441fc87287134c74691cfe630bdaadf7935cc597ccb)
(br 62
(pk 7 27 0x4283356649ee93fa5f5f867551f7132c01b90114bde1180d9c7dc70bb4faaa4fa6985257a8a4c6191d588fb8e3da4dd82de50ce190a638d17e02927f031fcd1eef707f88667acfaa9b719baaebd1697d7b982770e243b0a65e781486e65d)
(br 262
(pk 8 31 0x1f641329503792398a65a342ea7a2e2b58b0cbb1e8bcee71f8c43a5391ed498d2f82f0ab1d6e06fb82d8bb8ebb158f58cc423dbbfc64d8379494a97dfc8dbe3d73e8f0cc29d5558ec303589ddf62eedc6399c7f0cce39d7b456067708ccb1f2a702a393a05f51d052197215857aa2cdaf6cbb58f7e0cc64ce773edea4716f36b1058d868fcb9ef852fe8d5488605bb03174ed647afb33bd5362d4be1f5f99f6a963e9196d7)
(br 54
(pk 3 4 0x32f2f5315f9)
(br 270
(pk 7 31 0x4355218999ca319bd414658c710e5f54a14dfa9d6398c19ae9f43f16bf0c8181f17f6a48c7129d37deb58a5e4eb385e82243b73af771d6a9e517c873e5fac08e4a86e31dacbb16b14bd1abf3b818ed2c0e83a4c16b1dc73baa40b6e436293e1cb323f23edf30d076e8f553b3c860ed2dc69527df63be9)
(br 278
(pk 7 26 0xcb1bfbe2de23b2d0c93d6e1f8b23d672e9c78719f4d63863976d31973e06fb5fbdefb80ccfe61e6865d5b9e4f1f5562c2e8267a4385251cfa187f4c87bffc8f27efd48eb547dbc9df2a34f8fc8eb7d8a0299f69)
(pk 9 32 0x148196f763218261e6835c50aef9146860a7f599c75509513dc6826faab1a5dae80cd13d877c5a6de8e16c198cfe16d55ef90867f23fe63c435acc3e501beaa4cac70640cfafbac7066524af558db8e3a3e1c642af156392dda5f318f80a67c1ff8e11d6c9948ad9a72ff24816116852fea919d2fe4dac0f22df457d8716a94bf1a02b97f503df3191d7f53831ddc74062dc185f7ea34f4ee32f23c8664131a8cefaa060cefa92f7bcc4ac6dcfcf1d17c0cdc62bf571c23190b91eec306dec73b96fb65bfeb54ed56288207a4074151dc7497bb2c656dd5390e82118f14c3c2757771842673dede64e3e3804e45e3b8c683a432d23e57679a5976f541161a3e066f56dbde8be07b547cdbb4a3553833413caa65f1c71ea19555d7d9469f06504074c81afd1aa5c299631477393b5c77bd76df4110bc82835ea797ddcbdb8f8a9c5e635bb8a1807be43190505eba2ec19fb47c8d432383fe28478b3f849bef584d741991c14df4a6fd4967fd432bb629be1f08d1ea53bb93d316fc5c97df97ab0d2a7950cadf4b57af))))))))))
(br 169
(pk 8 25 0x3281d593b8d7a4df3eb0e25dcb617a54773eb304759575cca4b9f78639ebc3a25574fad9c0743c3a9552cef84483987e98f13d0552c191ff910fbb1ff85d716d85f3eb67148c67d695036acea4be1864f95423194eeecaf23b8bf32e13e83985425d31ef93f7acdfd2564fc9f9e586e5d3d5e93f1d06ebd9541295df69152f3d783a7727314da2e3b8a8b6d2e3825590aaec0cea5eb29ca341c5667329c97773694b05f3ec5ee98792a11eab6c77599f5a55cb85da51e879ae4e5d9f592f7e52c2b3cac22e0edb1e446bf1accf3f43)
(br 171
(pk 7 24 0x2b2fd0d84f565119ea6de52ce15588e9594fa960cd76d5a7b5511d9efb9ecb62ecadf752fda496f7c78f794ac50f3927d4b38a8f8f4cf1b5950d5991e2e23d0c1cdf178861d59bb81d432ec7c330bdef0dbecd513a1cc68b2e8cf72327a1e7adbd1e81c4eba8f90d0bc2edfd2479be694fafccefc8754b0a829f7d7)
(br 173
(pk 7 27 0x13eb1677254e791e573f75e5f2159bf4267a5d7e58f3aab0db22e8d87c17bd5fba5f93aefb0d5eb975cbcfc3e359a5aeebd25b2bd43403ef8e8b136fcfd269657e50f25d7e9f6772662e9e8751e5b025d62630fcfd7ba6aa611d75d041d75f8e6f93e5d32afd9509fbcac8a98a4daf436921f21a6d16c2ef287)
(br 230
(pk 7 25 0x7524bf535aebcceca718952d3e256d03cb38735631cbdbf053ecb12704e0a1bbfd66a97ab9b65fad867da5f43c366d6313f8727d7627f0e8f27cff250f6cafdcdfe491b06f54fb7ebdbc871891fd20fa1a03e162573a51e5781d7ad70a9e4c5)
(pk 9 37 0x5d05007f7f6f43cff49a70d1e43d3e62d2ca5a1a5f21503bde038f0fd78544c4fc7bf5d2db40e9e8f92713edf7e51eb970a863bee822fd605f35dd790d0fa97ea039be36ea9ff5bd76a5b96b10dc27deb07dfd2cdeb84d1c331380e3e1350be14baef5a3c9f00dd96c369ed2591dcbd2a589c3e070cdc9e0ffd7017f9ecdabfd21991c3fcb8eb89e927e1c14b361c168f4eb83a3cd73f07d8a0df38edc595eff9f88e9f59beebfa588f866fb5d53af72f9432ecfca1fbc5cdf04750be4d0e0936cc49bfc7a593ef7cfd040f9b49f9bf760393589d42af793ec1a5d75cbe46b4f45de47969119a566fb027e16e692ff31576cf66b97be27e1c83d72f913baf7a8661f177bc13e2e059fa19f6ce30898528f16bf2e9b43e73bb07f0c2d87c125d23b3405fed5b08022956c416ca4f3f77bc41b31bfc7071d1d724aec745da50f3ec426b90f6430f34a9ae26db2081433176975c3e3636812077b576860eb3bb89eb8e27d2a8cfea09529c67f12956abfd663fc3af12e2f1cebfde863fa0ada2eb107504b37708c06e86d543443df4d99c23d269eba1f7a34d2cba073edef33886f243497dab1f6cb9))))))))))
(br 180
(br 166
(br 182
(br 124
(br 115
(pk 5 21 0xbf67c9134d9d6292b81dfe7f6ab0a48ceea9d08af735cdad667b)
(br 100
(pk 5 11 0x4e9ecee3b49574aacccb49a371189fd7e844d7)
(br 104
(pk 7 22 0xe52fa75843a8ed1d73b249e92375a6af01152325513ca3e26119810a5cf3b02f87fc91087cee739cbb23e45ab3133fb04c21bc29964fbc49cecbfc7c95ca33588477855fb21a198d9773f866af8e47d7ec42df0670bf72919974b4fc851b817f6c4a0b13a9c12f04edfd8987db58177e610f996a9d0ad7)
(pk 9 40 0x92394ecdad3a77db5fa6c356e76d6e65874334dafce50a4eb3a61bb8f8f16840e874e9e495a63e4ca33e9fbfa1e9d5464ba5f3556edac93dd6edaf70e9dc3335d36bf7acb7609464abf714a8d6929bf1e49953043aae495b8eceebff14b79b35ce5ad9febf36b0aa2deeb59e97cc10ece54eb34ce7f492b77e97c7cd775833b31cb3553a111f26b9b5a757e8223b3d69b599caed17e3963dedbe9d128583f86727727c77b31cb0c9f7de4874530a3ace4db257f0e9dccdbf2fe6ccd3f63ac3b953393e170e9dc335fc7acc3f9252ab6b7dbe215c0f1e4ad643afba9647a1ea59dc959548f7f0e96f7e3f65b1247ddaf2cf44925db2891fb3aaf70cc19eacc11836a712c2874ee5bdf9ab76bca29c2925d7e1f0eb35666bb97646f8f92afb8667712cd924b4e22d69b5c9b97cec1fb30ecee7bdbe084c35ae5e28f8fd946ea6cd9f36db593ad74117f80fbe05bb8664a9d6f63719a878a40ecf0ed71272b3e5bb5a3feaceaa357c37db0eaf735c2bc2372d594d875e43703acd3ae3131fcfd8f8377696ef65bb041d85124ef821c8e93e1befb50cf9e921707ce5c61d0bbfacc75b945abf7fe1))))
(br 108
(pk 8 26 0x38ce30ba5eaf9ca7582404f52961491a9f6e589310eda64b663df6eef0c5da0c73db44a8d1e8b4053f7f8139a3dcbe1896f25ff51eecc7ba7d6ccddf1fd3f33884e553cf607b6d31cbb03a4904f5dfa9ca32decd5a78f6667a2d35648cf5ff38e1166bb7d33b8221253945aa7b5584f65bce35f27f6396e1716fcd3c9fbe3b0b4f5e280a9e04bdb093e0355f9fa749ea51daf729faa18b37d407bbcbbdf5b8079eab99bb218a556e27c5aaf80d3c9eec86366161929850e5669ed4f14adfd447b3f778edaadf578ff6fdb8c40680b8acc92523b3bc9871c92558925ced56f57df4f687931edc87a27a48cf58457b80f71b2c5bb8fd45a9233b52f81caf3055bcee659edb58fa497aced2bc9508bfa5bbda48e84b76cea821f27d4cbb726df1df3)
(br 104
(pk 8 31 0x7f23c6a94af2f69a8c12f5328cee28131e871d34c1bb95dc7f259250ab7d6c0239474ec6472dd853c6e4262e28dc9ca51217957f95e37e54bb1481169ce728ed0a1b9dd842c47cf466778d690eae3586e438a833a59c51afdc9d0cfd4074a9c55127a9e55ed12a310eeafbbb9a270877d90996cdf4b897e3b9477cbe884dadb21b37ceda25854697deadbe0e791ea301a19f9460d1ce4c8f65b827d01074376e254beec25c6f9e2d396397d770127726fe794cb3b0cb4a7f679da60d24f13396f2b824a0709bbb8ee3048cb027d1b3ca773d0fa043797c3f86ede48c7056e49e26d74919fdfe63b9ca67e1014a9ebcc730a198331f1cdda0b6d9dcce77a5b3)
(br 115
(pk 6 18 0x91bb820207863b7d4a74be297181c93df76b9d871d0d73e79b1d3db71da65b0b44aa743d2437aa7d)
(br 84
(pk 8 23 0x12c3ec75084e9e366bb0116224724ae379586cd713fa6c8579012f6bb26ce57203ab9d625f352a4abc9f747a9eaf879367580acfb56f2a7a98ecd7704dec3ae2ef1f3ee1d3349b8b8c12c4482f99afb9dc4b4f71078fd6954cdf28db8d23064fee4e52bdb62869e2572f68455f794f58e5dc16bb09789adc3658e69e6735c1763abef2808b42ebb7fa5489e05f5231cb2daa078dcd506e241ef2afabc9f7192efe257218e071fc667a47a8930d76ee027ee3ca7a32724a0b572b7763cb5d2b4f4d9769e8f948df40241e92037bbd431dfee27939227aedc64a7d1db360b1ddf0e54f3b45b39524ef1f0ddea3b5e5ab42783ee3490586edb7d0102fa08a9181eaf948c3072897dce299c370d9ec2e295d937c64dedbca0ff10a5ca33)
(br 264
(pk 7 29 0x42accf9db7ab3cdad9a4bfaac2199fd466b9824bfc154e1d077658f8dc4afdc1e6dd233cb8887b833d0cc5249eb33b3821b7d0947dc59ecd6fa49fc0be6d61d77c830d99e59f3f1f3fb8b4e1e608760f124ee919c1d525f717deb4718fd29c3b1367eca08813851f57)
(br 88
(pk 6 24 0x4db26a3adca3e95724ba6caf16bfcfa47ed8270aef4393f0214d7dc60b79495cd2165f01ceadb66e7a089f7df)
(br 214
(pk 9 27 0x3b0eccfeb5fda4e16ab821df663d89854ed878f63bcf1f0ef7b57c052f88566e091eac775aafa3c6c1b9e9f59643c01c30bb632c65a1f0bfe678edeb68c76966d31299ce5a7895d6874ac28f7bef0a3b439ceaf8b5b6068b3e3faaf51db46e4d59ab1d0cf34034efe20e54f4785c047c42cb05a4a94e759da9eb6cfa1d6aef8091b25d9ecd717f8a536b30cb3b6ba8d4f3ed4eb353cc2d757de561b8d76876fa55c5de3b9d9d681a1998476f505accd7759da32df459edb068a43b97c1e1db0867c4a36f2aa701a19b8260d8561b899bbe252937f3c5dc2ea9befa66cbf48c1f395be09b3dae9b3addf7110b35def53b53d6dbf8df37d28660ccee158089fd466b8df59c2b0be155dc43e158343b7bfd4a32de6d8ee9198249e354e5670a6bb3dc596a53859a555b130967d6bbca297107a7a4fb3d2fb34fb8f8edde23f7cd703824529b529ddf2e5d1ed4e3e8eec9e35c77d1b35539c874df7d0865f0cdc182237cdf953beda1e2904a6c3aa33f887beee0b5614fe3e0341f6bcf7)
(pk 8 27 0x1b6953faee5557c291a244bb7b8992c7c1f8f4db98e0253ced4a8a40586afabcc11dc1f23c770b0f0359ae2124cf25a3d2bcef0a02af866759fc61a54eb01853b4d8777c4bc10ed0aeed3b87aa7305f76fe79763baccec2d045e50a44a36cd3db880a6d9edb7d0f8a566a79cee5bfd0e611dbfc3372d0f252f37c3e07936680abe3b6ec6891fd58547a6c85874fecf411794cf4a8a5e553c0f16809edc5b7c19ee0f99e729d87817d53875360b6ac0f6da7acd3dcbea3)))))))))
(br 206
(br 81
(br 161
(pk 7 22 0x38825d2ca75cf77b7c3732d0e2697d9c3e27049ceb3668c271c909f4a1cd4ea26cee492b3f36d59859adbc661ccccc984d5ea85288f9a4ce940a0fd994756611984edc12271f413c4a4251a95c667f7f44a14e539ee5a5eb737dc87c056fe18e66c75cdbb133e2bb4d9fc4c1292cd7f9ddbe75bf0263e7704b94d8e59da7190cd86150a5df4f)
(pk 9 25 0x599a759c9679dc77df729be6b51ee94d9a55c92cc9bf2f19f8c47a6f7c2a49633a7719c68f748dfd3906bca5fc30762116b8e19f4361b87d2fa15e5439ec62b30938d36312ba1edc3bce57a8ef3dcb719bef5c30c64a1de55f9ed9a499bbb19d1ebb693ef36b756412bf7502416e33bb0e9e613fb0c1202edcb7e30cf886e274d929494f09cd95d0fbca1e118e5ff478cb8c21cf691a73f7c230947b35c5ab3bdfeb07a998663232e956ceb67e19fecf3fb50ef67b29481fdff519d5ca78ee5769d29be0f7f57e978c477729c7667f19059c6522b8a78b34dfcf3342997b8fd454794bd5904b480b7dd4f5395e2a3db21f33bca9b04c39330ce39b1880bbacdef23c2528ca6745d3c652919cc9ebb1928e91de1cd44b460c78def43a8fd4677f38ce36739544fac64b3d271b58f45172aec52a335697ad6c2533c9645bb8ca1d6ed2ae188d2f7f2c55599a79784b351482a7f10ab9a78c4aca87095ca8113eb09687697196b190912ccc4a04315b808a66c728c4764bea395a77ae69319da73b42aadaf712f6773b8c12d5a666543aec4eea18984e5149ce02fea559f3fa2c854bebb43d438cb8c42761b8764cf5a7e7b9))
(br 185
(pk 9 22 0xe603db2f2ba7f93b35c61b0fdb8af9e5bbbc761d9ca5b1750e9f693342c07e19763ef3478af090fe12e501e9e29e729d4373bd75a792da40785b8cade7a6c0b67989863e08582e69b25c0f18aa701a77beb301cca72bd984c2622e8327f2f0d989d9a56d37864d8ef7cc3395fc3c1bcdfce2a4b08c5a9b6153c24f12a2ea0b1ca29f66f25769dec07064f1541169d3fc303c364b8c4eab33d82f4a1c9b692d8d23ef141b3102b7f3c983adfd9fb4e4b9ff3cea69dbf4f02adcdf0aa753d938fa3b9b15eecafb7d84e70fa6c4c0f5b89cc57e0b854ce1f5fe6877666153da75b89ce7135f85c2c6709d311f259ec64f16c04653332aed0eac8b5b9f1838c55f16ed679ed3994e4a7b3f8ed0e570aa8838cf4a72dd55b4aba4198f1add386031822cdd9e5a1d5916a5f599b39ee507766a7ab79ceaf8b5cd2f90f5d26c9ceb69c1b3107dfc3b0784c0ef6dfc20379fb959a1d9384f98ff36327b8ceaa784b9)
(br 237
(br 163
(pk 6 20 0x61794093c8c4376fb987ce50e397cce576f29efd4e64eca2e933bd457ee627650541d25bee873d6cd768f78b9a1338af28a51e2aab666859ad)
(pk 9 25 0x177557cf605ecc1d2f0fb35ea3341d1e9f808a2466730bbfce52f2fe15e56b5c6fb936ea7915d9a4e010640afd5f0731bb15ecd4bd5ff140be9c367799462ac885a536f53d81d661f2639a1ecf8412711c6b2670ddab03d6f5f04a8dfe7f109c49ca372e619dfc18e9e604f15f85c332659cbc21717bc09486b5fc106dbb4e7d7fdf017f8c22a69d316f8bc537c247f03ae9e282798ce198c9de1f16c2ed392c5677def0bb4a7c92e3cdfa319d2f6969b919465a688198f8a53f78a1545d090bf18127a8ba7f8b3984efa6c7fd93d5de048dccd1b0ced9b72b8f8ca19e99e2bca093b19cc9cd845c9e197699bfde5014bc65be6f8bb4ed26a0959b34aea30b1747943c367d675d9eae4f7bd95e1749b0bd415e613721c98f1afcd3bbd9467a3058ea0e024555c79320faddcc5ce32d7eaf150f4ccea32e4ce928b1eeb63d84a5e215f9de152bc16c3d32fdcce6621f059ef825b89bb7014593eba07a8bd441af29ea7e61e9829eecfba2dfc167331136fe13315dbfc7c5d014bc330b81c3e0bbae149b189d6320907e4b0173bf4f))
(br 68
(pk 9 25 0xfeffddc6619e9be0e678c974e53db5a7193f594d8d6ddb0ce292527bdc4f6c2217d862a9be71cf5c872b38cf4f19f0c9f090265f01c1218b951529c2ab38737cce2961b08840ea29b53d7e73a7690791b8371f45b3c4dcaccf661e1711c8c5a734f2f6185dc426e567aef7c690fd98ef862f297cef93bf4ebf1ae94e3c898fdb3d667b7121a4f996855fabf6177ce890e4261d9419fde9e8835e42fbed2296c8c415365c95ee378a0b0bb7c6e7b0ddba1e38a18824e281e9e291df667b28b943c36364c46e2cc530a316c8f879dfb75f8334f04cf40cf3dc4f63ca7b845c18ef9ab89ed377619696fbafce2825a256e6ba41f350d8ecef6784c170c32e7a9e1d94e9ccf137f47f0987d356f926f85b3cba75fef1d8e433bb0c6a72ed4f65812331078624f74ce7566fa16f706e9e8c4c52653d9e87f0418e799fa672bde3d07e890a6fdbdf9ef19e633d3be918621c8c7ef6e3b43e7b86262cbe05a53c4df18e7acc49314d89b927bbd86e1b2e8292415df5f9be765d7074e03afe1c0fb91f7269b69caf4bc3705d3dbe0598896ed0e3dacc660a615a7616fe7867cf3b7975)
(br 224
(pk 9 27 0x214f53958412854dab676e243859c1310bb340f0ceeb0ef4d593085c73cda6998c83fbe7b23eb26766ba9cd3672d48733848668cdf14852721f310093b0fc5cf706c1e9b1eeb2d9116769b3d8c5874eca0c8dc3c69842999361eca5f1dacf28d82c1d93704379e7b428623e339954f2bce5795860bacb3431df1bbb418aef4dccdf091c504b9472c38ce75320dda68503c76521db09ed9ac343b7c93cc5c9c0dc9c2e72aecdade525caf7fb9b086d9ed39edc404161c8dc97613db981e9ebeeeb412df705c4fe76026bf2fcc7308e43797df4728a462bb0b8fffd82fde1da62724979536e24c36cd3da2c4e29e673f8d9ffc50f0dc4e923fefb349b7b05296ec7c1be9c4a1b06e4aed4f7947de2c3669ed16278221485db9d683717d5969c2e0c5943304b37d5fd72c2dcf50ea322c9cfaf7d984a7bc9f8668f7ad5b00c28cef809b7a78ca67173ac5877c112eca63a1e9b4be2de6d6d3ab79976525424b8e5fc57d7c5a13ff34e763fb4e17608b79a733ee087f8ba66bbd903d3665f366b66d6df4d8dc3f84a2c9cafd9917d6e87519d55943d36367d5d)
(pk 8 23 0x10be2e4973d696193da7aede25b7917e3cd37e7be1ce538a1de4e3086dda629f9b20f43b3497fd4fa27d9a72dfa0d69c31129de9f1db4e8723f495c67d334f9a9b15ce28cb8c3b24f6719f4909f455076d3d94bed3aa75ee4b9fc044c057786e6383126afb4e97c4e9b6180b3516e4e67237309d4e50f1386eba2ea1d3627492fcec37698488b6789833bdd4f09ae9fcdac76ef3921c6e3bd86c7049a6940f54e7d7057f0888b41a02a9dcccb5d9ab9b169d661abf335363ac980aa713986fc0b73092534eba0a17415f7e09fc273b0ec65828dc42cfdf4e2af8984f3ccb3bd85423b31df))))))
(br 218
(br 143
(pk 9 28 0x1b7dd8525c72fc2404ca570c41d5f4582692790dbaf43c255903ae84e74b7296d82c0b3d52a9eaf70586dd79ca8b49276606e1b26f60b79ea84fdec9a5f18a3d0dd5f014cdc6071f18a7f4114f563a7eeb4625d5fbbc04ae8655d2ba5536fe1fc321ee63d9da074890ddcc99875493d2f9979e0aece91299bd5ef7927cea4d8cce515c5d2a01e657f8c0e3cb081612f539454729de5d22e485d7ac148b758c54f9247c65d505816624c2eb380bfd5b4db99ca75bb8e39c662073bb173c7182edc33e0b7e055729decbdf03f664a26259b1495def24b7bc24bb0704ccb39ef07cf64fa44a5e5d266572a4b8c653c82572b281dc6625739c71ddba9ec27cdbe0c4e2f19caf5fab91efd4b897bcfa6b5be7add8f784120ee3826099fb8e11bba74f26f8243a937b1f5c93ece139203f2c7a9392caf4bdc633a6c2c6b40f86185e5c1eef9c55d8cb655b7f8538a93f0c483ca80ec2315de8783ef6d94ee78c529d3)
(br 157
(pk 8 18 0x19e4d6e4ac36115bcf691f7dc9f564e533dcecd366d9a47cd6a85861b9284f0948299277acd0a27029759a7bbf09c2dd99daad84f3de503c90ec8152592935f8b79989244231794f618e7b0dc49453763a80792ae1718ace4efbccdac9760f25c93ccc34f987a4317292a9ad72d0ee30392e728c5fc5df3bf017d777cbb28935ae27f3c99cdf18aef3fe787eeb21ae0f3609bbcfeed9499e61ef93986ba14e10a584eb6f97526fc3af3deccf25b3d3)
(br 115
(pk 8 27 0x409c0b2a72b8cc377d7ec8b512d12170c74c96aa5f0629701ec35fc7aecc494a26d2673fb8ebb629ae97c93cee07996677acbb44f005fe48c925bcaf0140743f7ca5f13aee4480b5bcf5e0892439fb218a49f28840a775db7cc4795fc67ced6c83c927f7d24f24a279ced5458dc8b18adcfe3cec9b2e44da6841b27adf648a4ae276f816eefcb78780a7f5995c130ddddfd59a4b0d6f886839d4cabb0b80a0be7f744bde489bf5d26cba9267249895da2ce53967bf59e4377b09f98e3de875b9e4173edfa673be409890ec1afbc8970410c389b96c2791cb6e92d33d0b7fa8f2371b)
(br 185
(pk 8 30 0x13bfabfa45a259b72022b8f85d397bd3d6de123fcd8ce1bfc61dba6de5ad93657cd3ac7f934b9e25d4728559b6603e7f671972cd7942ec3f0c6c395755b3cb0c367587dfd7bdf725ceacd1b8e5c67fa56af4c1656ceae5a66cd2bc1675bd8cdb303c38e53383c092d6027505a1ceb3dacdfe2d77856d755eece366a1eab65789867573ebfda62d9a5d6ad8cb8c9bbbc334ba92e0b3977c3f938c9e5b79d4e734ff9ca0fd9984ea4dbe3fdd9a42c75aec3e72bde792244eb32b8ca6c67c2af9d6599fdbfab34baa1dc603ddbfcaf1fc7d3fdd8eba4e53ef0f44d6665cf09c87b761661b702d2ef2988d3bb0a7794759d734bac272acc5c87bf)
(pk 8 25 0x1b6cd5bbde8b3ea7e711f0121e125ba489e193f1387dad0efcdff1963621eef1ec9b5c073cfa99e029b5d86dfe29696cbd644887bef9a3710f3bc37c30936fb27d575d0d3cf87b8e912f785f081b87824cd3d67d7aec9a7a584094b86e43d75448522692c2cf0dd7662492ef4d3f5b892eabb57929945a4d8ea493153fbb19274afd39525f34755da49de1f049281a7f5762d0f995624959ad2ff51238c91fb5b89dfe2e21c2c95ec1eedc05c9d99556dfebb108109764f639f88c4426af34ef01a4c2dc24dae92a4a014a4ea0716808584aec828c4ef0bb09ec9d9df897176aebf33b8c4892b8fd8479a02c3950bb266c0bbfb8f56324a9315f092a62af6967ef9e50481d0edbc657b67b48a5ca4ab0bd42a013ea1cced2bb67abb9)))))
(br 224
(br 86
(br 104
(pk 8 28 0x54e871d81e263b4a7f04a1c85af89a6d8545e50f866577699fcc26489cf3abee577bca2913843efec04c169b6b523094f4673bb59f41f6dabe9b733e84d9f24e776b0fd9cdca9384db570e7ad51f7bca3eb069b69fe996f19e256c96b0cd9e210ee8b83cc89e67c2953f5eed27fa64936dcae476ce946be021f3093fe60ff51cc9128fc25ace72be76fec3bd31cc24e50e69e7c912ffbb5c17dcfac501f2460539fb6856ad36a2e6f29f404851f1b80546dcb73f8585bda6827f1)
(br 116
(pk 7 22 0x14e8f4395dd78e25a244c4a01439c8ae4e54ee4fecc2746014fc3c859124bf08a7a55ab5dac49ad879296f9a029336096670cd8672d6427d3f1985091da2592030fb76112ed97633395a246191346d580587ad3ad30a5b3704e5ccd4fc28853964484857b0e2fab7efd90c5d9017fad2bc58bb734f8959a214395de5eb53f30696f00476ff66a8eca146e6c80a15a69f8b785e3d)
(pk 9 35 0x308e5cfd4f61484ce492c57d562494d5f1b747a3647f3c1f2de0b458ede083e663ed95959e8925397508dcb66acce50a85c0fa56736c4d945ef4417d4f365dc87bac3b61669d66cd99cbfad639b3d782573d5f3ad5b05acc9688b7a1dab66f2e199dd16ae2bbd826143b44ce5cd0bb28b05a94ecf912145db0b53815933e9b59b5d2249bd9f54f525faddb044ebcc50a32ab33f8f9d649395bacd296ea9c67e09e0ee3e17859129b21425160b4f9afd684f95da6c2e6a78662d9ca60b44a661772dd7c5f314ee75704c1a519efdc12a67cf3bc28e5822fd67b71669b64dab61d13fb9a2d63a09eebd224d7f781ea3072a7aadab2874897a89d18523c493995131f3961e428d7eb5225d69b14824c103d46fbcfc912098fa561495b703f0bb62de2904bde069b61fe54523b04227b6af866fbbaf3ea9e76a44e7966f60909aba8c5769b5c913c4092ef34536e3ee6834db214976da6d0f3ac529531def7dcc3c16acdb8726c0d136e6cf240691851853b75ea31cdae9260d51b6d8a37)))
(br 62
(br 242
(br 141
(pk 5 12 0x6db344d452a72bd58516256169abe712676912698dc3bb3)
(br 174
(pk 6 23 0xf293723202af9d7e18a59e198b6cd33e5f0b8cda207a1c2ecff7872aebdfb608f4c6e16d31dd7db8378be0dfeec2255f7c295d3d)
(br 240
(pk 6 18 0x17ef3e8b35fe998dc3ad133a66ac85da6ed30f050a5d0e5a35fb87a2c6272c3490ba5f679ad4cde5698b6ac8dc06a15f7ebc2757)
(pk 9 25 0x1257406b820925c429b4be19b99fd0e42811fe2c4ac9632174386697cec9b3fb5c29af84b8476024af27019219925fd7639adb88f82e328cb2f12576542ef515438a4fef33915f169d03c33b71c70c526759b09ce98af0377f8852f34bd0a19a88e74d3357d0e6206ea3e6f78b793ebaa32a17399881e8561669c4a406acdaa027e2af292ebff6c1badc75fb8c5f5429caf7a66435c87c0cd95d793e87a8d3d15bb76dab8c59138612a377aacdca29338cb0a7ad51ced9334e95ef7a8566e2c29e93e6273b73af2d80d042fb38545b7a8a5ab394770f0c9ab7f1f3343be6728cd0a0ab34e54be8993c270d6ba03495a2ebd6e5b98936ebd0a31a106e0f12e68762def501a98ef7a8c62854fb54875125e4a43d1b945adc330bb0f6c7232c304acd2a170cdc47e4b261cbb431133347ca276494a4e51b95843b655330ab0b8219b5c0686348c72cbe8be8504dca173aa550e035464ae9fbcebc642f3d12a870abde2bdd5852f394852744337347b8fa92ab89874ce2a8dcd3e01a85b31d7c286eb3fb83b8527476924be6533e98f5bfa2d33db733b4d757cf))))
(br 266
(br 106
(pk 8 29 0x399b64d9e25e67f09e7bad59a6380b8caa5f4d87c21e08bbb632732e8b8e0ca8c9380d628e517655c959d319d0ec34115fb21a0b0dc43e9b4eb3f519489a20af6ad5a4b45f4388431f562b9ab97ed045224aff78628482d9e14ee086ed390d43b4c5b2bbb9ef09a3c6eacb89a7e6c299a7a3318a3993769ae72a48d3d2bbde73f5116d4ee9e95def27f0d3a73afa639ccb7bad05a5f67a883beda5794425725deb0a7bcc45d02489036a71cd9e9b496d9cb88d72a69899392fc895980d0cc35bb82b446aaf0f33d0e9982c642e0972cce254ac7b5619f3d5e770cd366dabb89b7a719d0d73d5)
(pk 9 26 0x394bc331dd2f19668678609c86542ebb6793a972df88dc4899864a509e5ecf438c89219a127d584e6d5f33c09e2ff96e27198cd93762564f169f6d31c996b1b6ae3e39eddef0253e9b0243eaf1cff8f580f11cab70147a2197c8f70bd55f2ddae034827c5b4e912fe14a54b585b99f43985dfce695ef1b92fbe8a11babcf5e09a240d3989826af56d1e822bb4dbfcfafe9db728ea724d982c0b76ee0b44fa89cf599d2f80d1f644f11ca752464ce0b7bd2270a14f50c89e7a1e89c57672b08ccc4f50a576ca14b3a6633db987561709c132a2679e941fc3195c83eee7d17ee88dcc217a6138728d795263727d0a6af785c73a65712f5a73b82134793eaf80d3961866668986e035c13957dcd9c2f24262169abe4f9ab82e2034d706ee66cd3e13b48f490b804db26c316e54131b9cb57bc9f71612ba162c874d8e1bcce59556d591771e4a84a6c37395fc868ae95a256c3f64a4da91e95352bc5987ef21e2bca944a886ebf64342e72a44c110cc05c55cb69b095d8ba7b715cb743cabe985ff6619c6b1b8af6af795e3d5d))
(pk 8 29 0xba1182e25526ebcd6ca88232a294960b098f12a72a15224985f96999ccfe395cfdc7508f18cab82132de409ecf62f3059cc932a72fe06b8f7f486bc4b3c65cb45f616285fee6dc28a8db10b53fa44d4e2449cc6f2acd45f4f42e0f39899ba8263cbb97b962bd9e1e10279ac0493615659efe7569d760b7705c57aec386a2e33174af0cd84e5333be98ff8f394bda6c33968872264e5d439d7d23248672be563c57b587ae924fe3e13870b95b7709c660ce16dd1e86115274380abea479e3f86677a9c2742cf44da56bb4e4936c9e88b787f4afa2558ac109235789b6d9f0f76984fea21613988513f93b0a1da7db7347a0b304ed4f45bc1e99ab986ebdb7ef)))
(br 50
(pk 9 36 0x2b667394eb1c4aa70480d7bd469126befa7e97dc12dcd56d8868dc9c4a73b47a89d66bb67d101a7f6f8b7dee5185e448cfc32f87dd8a436de9e7dd6e940aaddcb8867f0b01121aa2622ee89ea528f6fb34332b8c4f70a3e6f88f629ad3a939da87a5f5101a2de91244f35c27e09be3710db721f1eaf70784fcc4ea358d71ba502f95d0ead89c27fbe0f0b0c6dcdf0218b5668ef9e39268796e7dcdf27f756edc29d1e931ebe4c7cf2639ad2467d3ad2bc3d8a2bbb4b7435c116f0ddb62bd0f566173a86e4e33c29c4e584eed32bb6c4e873110adf6a332ce7e139ebde3e1aeed5b9bfb748c14f262957edd0458af78b780bb77d3b50ae0dee4fc6b7bc069ae87a449dacf3536cd4ae8798a96a7027c49ee166833271f69a91aa76d60dc2718edd1b1c10db89d60f44e938ccdf0664f3f0858486accf672a7a5bbb69e4dcce2c0259ac32bf2e434be53687bdeb7822b330b527fd6a7ba8ae83d631728b6198a5869b599ed45ffcb81e98ee2c2912cf36b354f5eba7)
(pk 8 27 0x1cd0a76573b7046b51a159e42932759c59c1e22bd7dfe022d3fa5f36b09cc40ccc4eb4199fc533f33e33cdf8f3961b5536093b4f9ab463d614985bdbf1618d3f6c33c52760b6fb35c136b713fa6c076e8868976e0229f8b7808b5f7529d33705246855127dd7a5f03c626d6d70729870bb63173df491a09ee09ae8be9127b1acdad2fe9c10b9e72e2d399f04eda8d9aa78af7f7301334e5cd9fbe6b9da2731c8515c9d48cc569cf7b950e359da6b8b7a1e913639a713dee26c13be97da76d8d6878c40d1b66f93827bf2262d0f4c716f429a7034dfe0af737d5d669b36b5d))))
(br 188
(br 242
(br 174
(pk 7 20 0x19bbcfbd3f4de55199a35996f7b9f1525053f9470ee6d530d1ef05bf3918895ebccebf0b9f5a668be028ea33fb99e5b33daac2db61d11ce49dec5df0778a92a5ba2070b86635f3ce252e7c7dc569e3efc1ed18efef9033618a54f51bbddf3ef43b54627cb653d)
(br 178
(pk 8 29 0x142a9b59c7d452d96a81e19f1aefc3ec558efb9840ebf563b6d0f02a74baa78a5cdc4f14c48a855393a84a4f8418e3125bd91262fea88bf0f1b1ad7ddde02b3a3ebdce7d413ae24f59d87b7057a3edc0e1f49717df7519d51eaa75fa157f58ec35a2916b3cce07529c77d19c99ff71daa7097efb64ebf50ef5844f5613d6dd5396e3e3b3997c392733ec7736b97e272e996779daa7b9b0d2ac2d2bf4c3489e6b8ec3eb758fbe257eed945f3ee3ec31497407b1d0ebf6f8ef8f57e8556abd6147314853ca9ea0ee3ab28f0c75faa31d89e7a367d4f5b7c6b310b6653a82d1ef12955593d41dc733a3d5fbef)
(pk 9 31 0x2f761efa150ffbb34f672fe8af5d6d9fd7e35917c7c92cdf22c5a976d0f4287d6e23dcbf8fedf198331cc3ceba649e65645b5d2a78f4d3bf07ef4dde4e34ef71edde72a46856d9743ebff78af176b2118d817f7bf587c360b9ad69b77351a742dabe7a154878ea97b29c29dcb08e3c65090385cfac2a93ad6ab30e6f866a7b3d8548c93dcd250a47d4e44ffbafd7950eef937dde0a1f0da7a5f2bf16c2aa3d1ad4651929cc5ea05585be73f1e409e0088e2fa853fdd2a9ad1f757a3cd696cf50a9ac327b9065f5b747b9afd3a89d3d6f83861d38be199f7a7a48022f54bca7859d445f07338ee55ce1e7ad19be37dfdea29678e242aa5f36b459f2052df4c6199d9fbf4f19c0e33390179a8c7787bc2cdb767b8b99c8e252b0f03f7eafbdbb54d6066d3050c751927ae84c78be653a93a3d73e0b4f546769ae97ccb67a2c2a8b7bd764479fb1e2c3dea2abf5cfa8d2fdf9539fcec0cf82ef9896e311b7ac6fa555c4ab20b478d6bf3bda67b6c9cc6c76478b64e5d92c0c76a82bee4aaec52d59ad3b525a48154f0cce6dcf5154f52de3112f3382a54bad34aa7f5baff7e742fe55712067eb3a727f854e4c49be620cc638639e7aa7a15405c732833714160935a7d6acd1862798331773f0ec5)))
(br 190
(pk 7 16 0x43c7c4e5d18bee845be3bd08e1395c48b89df1ac4e45f5d0a90f8f05014e24315eb2d93a1545f2e8ed3d07f272edbc3c71258f088f58c69fb201dfd63aecea6b42a62487f32dc159d0474f1adcd3df5)
(br 226
(br 174
(pk 6 18 0xf5956185d1e9c8a517cb7e6755646b01d7eab28f4b6bf53c77e9a7a8505033050b8d6acb97f7)
(br 74
(pk 8 24 0x9b6def9de3bb9f62d1865779ad7eb0beb70270f4ea2c1243f98022a7b112be62fab29b659b6c537eecf69244f4c742927b54ef37edfee09a3cb687b7e7a2bc231c96d5f565f4dfbf1ce4b4dabe738a5e559927b8b0afcfb8b6e46b5b9ae62249b262952db98465df786207bdb8ef60bde5b4eb557b8d819b9c953dcb08c9262aca48ccd0b3b84c7bfef1e77a55599d2ecd67b43c87aeafc3763818bbfb795e35d1877a30ccb6b1c2eb742a2f8aa2577d3a97ab2359d4e2a48fd427b3a77a310beca72558a3bc3c29d17c95f791ecd198ee0eb1c777ab8e6b5cb08f992af53121c48bc39592dc2c950bcf4bf628d6abc87c7a53e74317713ea7a9ac778ef0c4877de25a52a857aa1ff70c4cfa7b0d5f256ab89c8d8bb4a9ca9e60b112650bbdf17d74773aab28f5a462bf27d3)
(pk 9 32 0x1da2a8db9b0113e9ae05f52303c41b246176c136f951b6db2cf5c44a14c531d166d9adf77bd17d0f2eac72c7073a7ee365d0eec4f6dec53d64ddee7da46699ac9df50c4b96f5870581ec449ccc53d0e47c16e65d7afbedcd33a8d6a361338b6262953efc26d310a9e7f3bac77ddef43cf6cd3d462291df0d4fb72ebbc0fafc604f1f5f8d67587db81e45f2dd9aef2f94916f2de14b71deedcdb7a3d4ecf4ba3697c69617bc7c6277b5c72f597f889305eac34b1c7f878be5dc4a5f23e5b8cd7ef2b9a1d9ea3458c51e93842c3d6e7de49639acb1f9f10bca51c1177cb0be9ea1d1e93975eb0884bcce7d0da5f5f211e4d9e5f99e919f436be61e35a650be982c36f13c3e2f83a3d56764eaf50cbbff7bee6bea87ddc8b67532c5bcb59cefea1dcfa1e8521faabf53d0aa8be2d4d80a5f5fed9f43046cc4398db17d516f7d4edf)))
(br 86
(pk 7 22 0xf507c2b6e771d64edda57354f59b3cf572e6a32e8056613ad87f0dc405245a7ad0e619326decd3a7b0931f982cebb72dca4279e47add2585ea7d67b9878ec395bb0fa9ce7d518ec3b3bd820a80f37eb3b99662d5)
(br 74
(pk 8 24 0x3bdf71277d291eef3a8c89df7a2673e9a6339d371237c67f71ac950ef5f2d9a2679d6aed9f7255ff3b4f35447bbe761e24eff33649d5f235afd57dcceb7e2f945f00451edf23fee8b0598902d762967a3d18b7dea7243d2976331eb60ab796c678c4e59cfa070ba9ebf730effbdd8b6ee25525a9197e6b5f2154bbf53053af2b9beef63db98b4629272cf510cc3117cdfdd99e4e650b9dceadf8706bc3e548ffb9dcca5bd3dcd0e72cf11ff760855e7c2d9b7c7927b54db77cd15bb0867dde358550d631c8fe7d0e9eafdc9e5100f17c0c7496be48f773e806766389c92376afc98f84ef47b0f0aa77cb93cc16fae985aa77a2dc718bee13bf3042a9851fbe09e5462155bf24dfe7c438cd3a8f4127b39f5a3)
(pk 8 36 0x1b201331c2b48cd6846b835c1ec5f4aa740418e3e6593b2414e62414e4ac793afe1e0b3081f3ea4b05c7b9a481ea2778a27fd97302f93917efc545d0fb674c2e8a8a26b0cd25c70b8e59c87caec8c49d453d8e69cf41f4969ef9a60ffddc9e3f8a4dc4dd9cb98c4c3887a530e5452720b2ddb8551d818e12db9381ccb3b5ab5fb9abe32cecfacf87ea8c36ecf3ecbe8f44973bea05bc155cd712671daf91c4a3d393ccb108c4bf59df6407bbdbe623b59b353a2c43d2f885c747a0b73e5d18a2c9dea7da31eabf1899c624ee8f517dcfaf95181e8b54e7279f777b7cbba7))))))
(br 200
(br 86
(pk 9 35 0x144ef4da91b6df754ea30ccfee632d1e519b71e72b8e75a2e5191239779eb0bd4eb5de6218f04137331109cb5c77b6d371639431cb39127f7321dae4b85da626199d83e72094db0d7619beedb1d9ae06a7d0446588353d17ea7a9f773ad092fddbcbf6842e8f0cc0f0a67c92141ea46e6444a44a8c0a32d463af72ee3e92d99112ad9278e507a1e93ddbd42498f27b443b198834efc2e66236d48c760347745c2a3c0f3d45f35d224373bc88950931a6cf049cae6c262074945a5c9ea1db6a9cfac120352468be3bc2855ea912a382205d96a20be985233733c4d1fde7e6993d19a3d1ea8d8e27b2a76ff66b89f58406b56ac917c24fe19a9181c52ef97ab8232dde07a8ca20ae73f5ee75b6386e5f275b2244feccc7099b7c55f0116b0c3ec24dbd89517cd142e6e7dfaf65c87287d43d7d8e7303c33669ed2e4aa776d87cc3ad9fef6296107dce9db819617ad39586af89bf5b4481e8add7425eb536dbd5)
(br 74
(br 121
(pk 5 14 0x2fc044f9316a2c02ef1ca87d3a9e0999e9fa627c4f93fb81603766de78eb57cbe9aa3739)
(br 242
(pk 9 31 0x397966b586c2bb4413b377a9e090ba1c3369bbe4913cfb8fa702e7a293ee27bbfd79cd46449fe0b2eb7c33d39896a89e8a4c4b9adccb4f816a7b0acdccdf5d149cb567e6d9b675eba0b71989678b7ad254a114a9ea2e708bd6fc926cdba48cc4e23bcbf292ec2266cfc4aeb1d7864935e6cfba7ae4d3310c4a7e31732539648d9f76ade711893f136792e4f9842da729f477c936605df92253f5d0342ccead3939a725d53c2909718ff939e339ca04a14ff567f8df928be4f8a566f516adf6c4cce9b6a99694fb996f516f4bfcc72884fcd1301922ef35d9475bd42b76aa3deaebc6e458976daabdd17c72cf52fa44916cb68903c068b7ad34e9edf83ad13599607b55f77a93e0dd7e07b8e44ec86ff5b240f1301a49b7312540ee38242e4fd9cdf1b9c52a62d533484dfb77197f0e33b6462b35b9464d6f29fa616f58621469f9571a1c77a5d660cf4e7a19f7c67d371a1c339f8dbd93c4ffde6399f4f13ed35156c89e291318df9a7aa4f6f75b8e513e21bf3ff359efba2cf54dedb552563ec8a7dfb6dbe779ca9fae8e5b95c75fa7e155aaa79c82586315ba6c65d3389490e333ae9cbf6f866672e90f224624ff4daab753faf9d)
(pk 9 28 0xe7c9e8e3439ddc79eddaf933bee09897df7140c77dc9fc700f776eb305b9ecd977ea23d9ea7b8abb3bdbe4daf99125d9c4a52a5de7c38ee3bb8ae4922d819a9ebfe3bd6ef4c8f48fd967ebc370eb73f7d85ea2959afc46496bf02b42be44f98a371e7abf6682d668bed37893a8d615441b7eb7e89c4514fbafbf3967b9a4bee1b80d3bdbf7ec067a673312edc9a7b666b9d4e508310b0785ce49719e63a6211bb9e9cef75feff5ed1233f4f9f3ee610bade08f9efddcfadf7e495e8f447f5e6b0aa15b1c36c55313bc259eac748947a98e9b33e45fddea7d0dc3130e3c333bb980fa780f77953cda8ccb5f8d6d6f335ccfd8fa49a33a257594fc2f530b8b35cd7ea30901d2e3d68b3bceb18d0ef8013bd97bee6c27292786ed72fd3aa1d59f8a24c950e729249e1bc891c4b6c5bc1be8945acdc6579d7c2ecaa70aabf5be5fcfd1ea8cef5d0ee4aefb98a40e72afe7fa7)))
(br 242
(pk 9 39 0x3bf7ceb599edcdc15f8bfd3ea92f9d97e9f75a725d4891dac49a460cb728cb8f61519ded7df2a7e0bd4df856da5f23d4635aeb44c58fe5d6fbee3725f1f0a7bbf4e72758a53d0fa6dc10dceaf56a92eb35f97477441767267dce7ea24fef8ecc409518b6ceb07efb825d3e548e7e18e9dcf9b5d8e35d4f73e8f7a9743f6e1d6a151fbf1631ebc2885ceb9a728f7054f4bea37a96e3e7cb9bad43b9f5fbafbdc619cafedc0f7324bd6275cc284ae40d3987f828b244b5d66cf197b613fc60232c995ed343a8c3303cfebb09fe37e8f46b7dc7ac6e0775e75e706fccbe67073cc4850a52adbb751a2c370b04b2265412c2154af4be6ba3d03b9f75e8b39566e0b6d7403dfa143718e9cbf955db0a14af25c0e2da1da617058a5867aa8f7c90b3d30f1390dedcbf1996b175ab39525aa425b81a3891952274e078bbb6f2aa73d41638959b3d5381fc14581ac6fa775e578556ab82d327dea9ee8935d46fbc2222d3e313bd9)
(pk 8 29 0x9fe64ae68a6fd84bf2ddbb4c4f80f7fd7c8969b6c6b0aacf7d3970432ce2f5e3ea312ac72de6b9a6ef904899272cf69a153e8701f8f3d1ad7cb8277c83cc4a790fcd465d6ab4db684416cf668dc133977cc890aa844e2e8927a2fe9edbe4492ebf6db3ac52f12cf17c8f9cb4dc10dc2aacf9f19a49e6a7825595989a6d0b7edb3908c37f51593ef3ea36ab82db0f99dea2a2b26de679505863661503a0886eb1cbabe68863f747a17e98807b6e54cb3ad3dd361de0f31df704db1b9b5cfc9d1f3a9746b422d55bbd5cf9f20c53e7603f6e7d2dcba7d59df85765c154e57b8dbe77dee254ee2da7))))
(br 62
(br 242
(br 210
(pk 6 19 0x59b080b0c3ecd25799a68ce4bb225590ccaf18a2bcb604a563ce0f7be47f43427a4fe8a709c2fc6034a7831dfd8f0ccaf18db862e2b291f0f04ecb9e32a44f1c1764f273dd42745f067c7d3)
(pk 9 28 0x9d1f01aa206397689c4e7d4958be47a9e0772dc75d8c945952f912199c675d229ee453d78ca62eddb9746265576728a4163892dc533a4b8c5db174555987bbfa1ebb772cf0512243e87a2fca85d750f73add7b0a9ee5c74bdb619d8e0cb17edd0d1eb6b8e6d2a7dba8c333942a8b7e9c26328068ff4f9136e34ef526d8ac3395662ad2ebc5d3967accb6fd72a8892fc19b3c2a5b05acc06b4e2e05407d24e227c9209fea497ac5bc8890dc3ad15d38e2a9ae5be9c8680dd3052cf3d6bb7fb881442e0866e66283f7e4e8793bea0a87e44974048fb82e63707b87dae0344af366b4c5d6972db25425842e055a7c44201c7dc86ee6034a6dc0aaea740686e0b67b826972dbd3cc7092dba2878668b273b07fe6d38dae8866a785d7e9201bc48f0b69dbb8272acd9e2731128c2e5b6ba0b1b895dcd7044ad1210a73c65af8376d82c1ba59b033278b35cff66b88b68b3f95e8f4335eec2d3d38653ac5b0135ae3b96b32bc5bd468f4e5a37ef5005b67f394073a8aaeb54a2518af61a6e89fdcc335d61653b493c0685d150cc52070c703edc36dd6880d16fbf0b944075d5fb0e9bd4992257e32edbd5aa034ee11))
(br 254
(pk 8 23 0x4bd7b3c2ae524ba47ba8463b83866bf92c8f0480f761d63c0fda3dd45380eee03465cfc8929e5d13e112654e4d6b3d8697b6da257744bb08c7edca0a7195df2c54bbebc07e3b145d28953da8f6b496076135a759c559beed3b3c4e2e3175278f10b0acdd781d336977c9d79c58783f17c153fa2fb569c72a34f037d12d272a5ea7866998468f2bd4a75d33cffc709c1b98c7a69efc628ba1a01c7eceec53561510089d7823690715fc7349dc6e0dcc43121996f4f6a0df4e34baaecef4487e1d3)
(br 102
(pk 6 18 0x59b4adc42090a9ab0a3c9d952abb09e496fea188119412b7354ab346e51ac8f5b7a784e2e27756cf0b8caed25c703a9e6a1be980d)
(pk 9 29 0xea51310b8724ecd9509f4c3324f3254a26249527c813d94a3a6b378a51c20dffaba69610134d105a6ddc9126db29d52b3a394d329735ddf8e5c166a5ee68beafb4e02c277cf05214a449dc2d864c4a02e4bf2145946dcffcd0ddcd9ecb086a8dcfb4e9c0ad1817ebc1c98639d7c7bf5877ebd464e43d740e9507cd71598c59e489270b8aa89f5bbe40bebc48916c57961283afdd29cef943407f547a1fb01dde8c217da72ec1d45594e89d1ebd54603cac96c51dda78e51afd84aaf4cc3351933af87b51a7315bb34375f99e6dfc4d6b0b344b66bb2db283ea6e542efd6bb51912273b9fc3be905a9e32848a42e1742e026b22656dc7105042c575e7db713b09893de2d9e7377cb9f01353941792763281a1384f278267a54523109b954fdb4f8f58ed9acf4aa1edb0ed7ed3bd4fae7b7a9eac99e421bea86281cd51e6b52f66acdcae317465270918bc71968933d38c5496a29b195d8a4eb350ce9c5db3718aa3d7a88f72c25225c699a4b30c55a728e8bc57aca8e56debb7189cc4dbcd24ecd3ee7b928b3465273953cba87b9669c1c2a8e5938484fc729f84fa2dd8a07f51947ec764f996e2bf704210ddcb27350398e9af9))))
(br 210
(pk 6 21 0xb365270c54595fd719399b2bab244a88a92eb3e611705c667dcea5792e98e55d9eddccf133bf3244c5f36d74fa8784cba02bb43ccb3bd6f7e0a60d)
(pk 9 36 0x2dcefb1ca3a2ef945f3575e66e9c76b006addde273941a53e7b8e5c9ea2d3e6a9ec2b31492ecf71394fda2517d3dd0f7aa94fa63bd2254a759a7ed389d9e3b5906b6b3b47516c2ed33569c6e529f8228b1755b27869d4fb73e5225eae3a8cd76c9ed5479c89dd7a7f161384ba7109d69d01a0226b74599faa1fe5c0a747a1eebc5b4593b4ec534e76b34e8353f6c9fb615ea7a8c3e6ad93daa7caf9077f2ff761ae62a78456eba7d1dafc054c169a54ed35dc95e6d619a8d8e434e76d9de189f52c772bcab31dac835c11383f845b30d072d8eb3713e56e0f5fb98ecc46df2a170b5eda899694e0abb9f7b1d3f0eac26b689dc5217679eddf28bef525d38ef3fcc326ba0b14b3c44fd5936f63705c6609adf4fccfa1cdfeaf99f929d10aecee35c998895fbea87ac62f5750c5946241949d3662f59d459f4311b84ecd5127ae9c6ad224ed57d369d01a8bec2b7d3aea1e34ebab1ddc4ae9f9b9029d3b549b98b5762119fbf06605f3d86953972fee67bb995ea34bbd8629397ae9cfb8c67ba1e5d8c6fc4efaa50c5a8ef43d774c14311f7ebcd3a24e1c89da6ebd8aa363963b5ca276b355868375f26a9fb448b7bd52254a73e8ed7e7ae9c8350f60d)))))))))
(br 151
(br 87
(br 161
(pk 8 20 0x7fb8e18ba6c31a28d01cfb3e95cac7dc565e3eefc0712d249b46ae8170706ddeff1837ebd1eb050023e29365dc34bf34cd3ee54304ba66cacbc6b3aaf99afb15e66e581c1be31d8467718b3927483a71e894a9e14a885bca3be1d8dcc4a367c3d6d65e51d59f41b850a4f6070ee1166a4b7dde4279ae41429df7e8afd786aed306548518f14ebfb3543e7ed575d164b9de7b66b7f6c1b15d0a20ed848dc14690af2953b98e75dbe0e8d81a0ec069f4c53aa469ee8beeba551135d0f388ef3b3d9f6d29d4ab367e21bd7908b565836705be620a6aa2d112b9a40d75debf7cf)
(br 112
(pk 8 20 0x61ae23ec154e0572e6183c07c5b992bef53ccf1dc7c2e2d3f91bcc9d291eb43d56d3b8658925c06f1aff30113f86790dc5a77c3d5ba9f7a4eb8682dc673a14faada9e8d71ff30e6c7438def19caa2954fc3f7ec9fe681f27028c56e87a8ab9ea7d42addcc65b5d7ec92857043743d879ca1f78b0c1e50e682e4ba9e87996036f622468092fe2a79e57edfec356d36ba395d7a7e02912794442a750b82ed2073b169d65d066d2ebd2251efb853abe729d625f3f99fc60e6a6c53d7)
(pk 9 32 0x174f5841a2044e92f734fa359127fb95ea34f17bd36fe86e7d311cb1685139de2edf99baadb05ef50fe2719fa8435955d017e2f2c2597b367399a0e05ff95c071d0ae1603a54f14802d536cde66cb9e182e4e5eb822701a77a9e9f83a379e0ba144ebf6d81faa7171d2590d61b9abe4a814ea6cea2db487495bd53e2caf97b9a33063c42e2745a9e2972cac051d474ce2fe755d4b00d1b7eb15fde45cfdaaa7f19fe311d81d7e025d15b48759ea7b964879cf0fbc59e2a3e2e8e26757dfe02bf3bcbabd4fb0c53259a9b03c77d73d84af3719fcf76e414d9966a0d9ca927b1f4296e609fd9eef93dee2951b5e9a8e52de7d01a620a5823738c6863b65bbbcb775d2a796ab65379a07789ec3e95668664e14df8cf316d863c41bcc775a87b824f59685257546586ed70859e9fb0dc5c14c76aa1486b04ef0cbd535dec8795efc6acabd42a87ba13cc1158f6e54bc7575857956721e4231357dc520863475866a8cc9c25e7eee7711)))
(br 197
(br 158
(pk 5 13 0xd4ba1b21faf0e9a53e438aa8ce7f701c2aee6715b4c33)
(br 182
(pk 6 14 0xd433518ea8d0f3992e762b6d8d466925238ca5c719078a7a3db67733a08666b360b859f7355f81ee305ab9c6414bc6416a33b8d8f6e307)
(br 188
(pk 4 6 0x55e5c60cf4d9ea23b)
(br 200
(pk 6 16 0x145ccf6cd039eb6e5d75e1ddf512e9c7a64137faf794c3679c77ed456386cc6f41b2ec8935ce3d57dca7ca90f43a2b0ccce0ed14f8fb8b)
(pk 9 27 0x14f1a9d783f98aef4608f2a5d3c7cbdcf9354d406a74ee0aa305da6332f563b7efcbd2c7955d1a974355ed3dcfee07cbc0a76a413147cb54fb32d7e8b0290f35a8c1719b6efd11ad443b04d60551a44afd4ab7ca3a5b93cdf0f8fbdefaa8c2a724ff2e02af552f98c4ef0702e9e69dfb3c2b1f05c667de3c9fbf6244aef18bd79a21e5164ba6c04ef713dbcb7ad56db7ce51abf13e3e76254534b3ecef35c628f19b4b4f808856e0b1b188a65ec3716681da4ce468ef98525b23d3e29ee73deaa3029cef9ee6b77aa3ccec36682c0f44e62bf4e4851cfd3618cc979f70e438713ea2e43d250e0b3ea2c373bc2e8c506f3668a833038fb8b2899df3895875a4c6bfd36316914df8baf54792e92d97f9c4c51a2738bbc767b66afc1e03e1b311397476e40fb3c76e50f59ae3a63be2d0ebf3bb7f8c2926cc49453d21a17071c4a74fb0c15fbfc43a662189629cc31d34bdc68f1680a6ddc2da1e97fdc7dc1ea786662b377c62a9e198b617f51a74431252629a70f57e1985dd7b7d3e4eb8e1c6734e88c9a6d42b14c796fe53db342903caf4aacd2d99a160385e1c1b4fbee9b79bd1d)))))
(br 219
(br 43
(pk 9 24 0x28a226a4f9c8551a34d065ea366a1c496790acbc6a65c70cc450eae20becca2b0d4c83987a4955cb71c6232f2a75a52f728ae7d861b511a7e3eb7db8e0e469e64b3cad38b07685f18bfac792bd197e069cde53d8ac660cdeb53c5c8884b4e93e03efb4c5299bfd0e979cca8febf5743d5086db25d0c498b4ebe7788de6952d25dfe18b7d7f08b6c3123e01e3967312fd63bc6cd4df3b2ef115ffff28e40d2fcce873fb7e740b8ba7f8d0353a19b9e688de74fe32f4f598271f5cd46b444212777d9a726d66a7d469c7aeada22d925ee31f3d9c16687ce44236271d0ca89474dd77dcd5ef79289aab814ff77bcf288b4495cd57ec796f8c95cd7af9534cef4476ce336f4cae1d705be2de38a33159b7f1ce52f49d9f95cd4dbe2df0fd104fa6f6763d92ed30d9dea78835cc42febd053a6333ec13e9e91fd465487ae6f7cf)
(br 65
(pk 8 21 0x150eab80a1dab3ecd39238b16a3730cc5732eb8cf1108262e5335cc795753c5c20b9512223287df7371011594892d5f48a7a1d5f2a493ae3a2bfa7a5113345c62952f54f2933466f2817af9aa1c63cf8ceb9c54233e9a1eca9c5519f719917def7d8f7e9a87af254ff7b91b67cdb4b8767de22ae275c637e75eb312b8e8323338a61a97d2a7392e069be95a78ae5c4f31a74546eba542a57017f9a66990bae1d7f0677a727d25c88f339a8ef9bf4f29cf)
(br 54
(pk 8 24 0x10cabde172b84b0d83a664f80a76ae525cbc2a2bee74ce5a7eafa5f0e0db983c3eb1d95d04ef519f51f1102fcc66f29112b1a97bbe1dc470c6a1529f115195b022b1db0ffe72ce62fd70728cb2f14ee5462b06f0ce2331c939877af28f843e22ebd7d3aa79f56e77af54472d4733bf50663e73f2f18a7b9445a6217b1a687aa790854b58acebef9a6331a95e892a6a8880e564ac3d2bbeef2444c17d04345bea13ca9ee48d57c778d95d113d96fcf)
(pk 9 25 0x58997a8b4a54c14e83f5b1ac479d87c88b05473cbd1ad5e4467ee3297165efbce3571b2cec36a2bd1ee343c33518a42fd7087291fdc9b33af2d7cf2e5a4b2f65e1f61b34ad8115e564385b296945e7bee3995f72793db340456153120e2bdca171a41e97ab8e8df66ae243e8d3bc61f5c6b2ba22c11df7ec4237a1ba8a1d9a3d7befd60b93a3517d7e5783dc61d3fc51297f719c46657efc4205f0c67af34ef7086bee2156f833173947464d5d09119790e8881e637ef69e039862ae34aa1fca3caebd0ea32ba2d2f35618ea1f7e80f720669516ce5d68cb4c1c9715b1d45ab92b42f8af8edef9a25ec375cd4adc44e5053f32db6628c45660fdcc485a020eab7111eb72f62e2477a35b7f7cf3885a7f7786eff2dd117256dec5746e68facd07833851ee9e4287798d8e5e52147cb7cd38e183f9e97cbf052fd9aef33decbd7d99a42bbd7e7b9f86df6e97c0b9abf95037c9e3495e2c36070046dbf6ed339b35fe027b61f5cebc222de3546a3fac312c513af407955d))))
(br 208
(br 86
(pk 8 21 0x1a6cdd303d4f3bdcd9a1534ccf950c45efd97efc9ed12ed1836dcfb255cb64ae71735e9cb4a7e3b07cc4d92b8f2627d028b621087c566bb438b6e2e5e8fa62723b10b374c5e908efb70f93af692cd33dcd0be9b1d00bef2f7feb076bd795da72f14056e7b7ac57c3ecde30167a74f2719d8acce979ca67ca96e171133cef444e36e759c8a546023bdca7b66f5c88b4c1f19a8a9e7b6aadcfbdb)
(pk 9 30 0x5b9bebdebfdef5a259e97f34db49f69552def3943da7d7a22572dd9ad445fdc62ef223b617bd7b047cdbc0f75d7bd1802c11c95fee76b6e9e344b7d0d3edef5fb7ddd70a93e574463c07b346603efd45c6735e987a62b43a144e7361a22ebef911bf07cf6b720392fb90271738b00f5b7b37c42f285824ff2b9d7c88e18092f0b37e740b7b2bee47f149d717c347d95c162945b9f8a18b4d1116f42fef9be163adecafafc3e4fe4f1c78c9dd3017951e2b0a9ca03c2ce74b34394eb7dcedc49f7a45cfc1f312defcf3363bc422730dd753d36054477d2597a18af79db911bf01d1602e4bf7b22d7e163bd7ed95ee6bd6492f484040a7797bbe979b595cdfebb34d97d1ede28fa2c2db973c74a23fb938cbc563647c4446212c835088af3a6cb0d1a99f4fc43b6fedfcf38216f2936f6382f2ecf3619cef70fe5788aa7d503cf795c82278b145a62b0b81e7f4ab55db7a1cf0409c5de0f9c6e7c35c43a91277df9be214e9ca9b73691fc539fd73b))
(br 195
(pk 0 0 0x0)
(br 65
(br 188
(pk 7 27 0x275fd7767a750ed2679582e3334f182acbc4fb51d055e5c7c81562e1127622445e5fac4f47553af758e79a22359a7ecfa1f5c49be05def0f07f3b3f7b67335188299e87b9b5c458159ae346a8a1e311d139e41ed5021cf4782d16c33d8b4061467a8a3cc4fa7b3b67a8d668ee3e0ec3d24cd288aa925d77b6dfacf25c48d8305c6d4168b5fa0575ecf3f7889)
(pk 9 30 0x679ab98e81e0b71312f7af30d4d87de99d99b5b5ee9f8fb7be2c9bd52dda64b8d8e50a97acd6f8ef3c7c7d8565f03b44cfbd3500eace57387a3506fde1d05bca7b7173a106d7a6aba699cba47ddfdef6acba790cd366743b4c35e3717ae61b982c5c1cbe7f7318882e4fb349da105f7ccf512bf4ca388ca92abd33c7d1b4f1175f0e99d2f15a75468d105fc2a0b3af9e4ac939eac1ba24448417870ffbf4f0668759f03d6ed59ce67bfbae88a6f4ca4bd6985c1ad0d0c4cf1972e3056f4e39d45b7c1fa267f30c66c754f48920bec7786276ebdbea78cb1dc9227cf1f2082dc613c583ec34698f884ecef1d22cd669b5dcb88341536d59f8bd31390c77cef1db35aa0f00a1dc7a4a303c07cfd7ec2af789f47a8c6cdf3b3915ea3a72a03615cf52c1bfe82e55ef1392bb67d03c1b1d6c83b7ad520bc946e667caa1e0b889a5c667f30cc2fd70cf88c78546488cbca7ea8099fb78ad7eb4baf17b9e88ca9bf1646b0c5ca2717f0b02fae52695eb4c0beba5ec3669e57455))
(pk 7 21 0x677c33096954da5e57177ae15e69d3ae162b1a9770cdf5baf4cb519870f889864446c7c571ac45beeb829afdea743e67e330c2fa6356d3a6e22bdf5aa307eeeba3dccbda78c175c77be0ed7aeb9f497d36a1dabe796e27f281669e783f117b)))))))
(br 141
(br 139
(br 123
(pk 7 18 0x1b09e3d44176acb7ba61b6d897ae25df5991eae76251ae9852d2effdccacb3ee43f4e225e9a9118f7506d47564912e9b4bfc62d592ea13bdfdb7cfb84b3e2b9474cd5fd111ffeee09d52783b459dec2ff7b83062c3718927bd524654585aa276dfde8c0b4edc642bd5771a75594cd1e4b93ba4a3729a9164e94a3ab1fc0d34f089436fa326ff11d)
(pk 9 40 0x19efdab4916b8d2a913c57ebee6dbaed39f8ffa770544d41ebe26a771138ff94408cec15ee4abd108fe99a55fdb4814fa8b6ac2f1e2da1e753bd246874a98695c176710815ab039946477ff5a447c5bae035ab18814ef1d2f6891607af4ea8f49e19c1ffd930768c5ac8b27e0d1443b8f58924f12ceb48c5aa073281b83d7eac4b54977de8c98d24ecf9a6beadf0f47f9b0991b1e13d3a222d12f5d37241d0286e258f56d3ae09f44b1a13f069fffc07afd4592efba6d27087f075283e8434efe33a2c75c54269e883d1a6afbbaf6e1fc371da25e2c4b9d81e1dea9226348d98e212224e0bbf83ba6948da20dcb4ef26a16088b7f4373bdb62d26b76138d080fa23b75c08fa3eeacef1da3497bdc33c4476e2912609f6a2f534cfdab7fbe1820a889ab3fd29fe0f0cbebfa9db75196b28c975e2d0d74c4dde33c59d78d704bf9b01fc5b649e5f9d97b93d98e3b6479fd0a67191d1b))
(br 163
(pk 9 35 0x2f42dcd256101ef65ea237b8fb7d24f0d8eb813535d16758d5e6de92a9542017b0cb1b4fb0bbc5ee69ecfbd797e7b8f008dc1d8d0046d53b65aa49e88ed83a4e3bc3d811bfb97a1b312f4db59b096bca76244a8c86a3d0a273bc3dd25a1c025af34424ef947ac5421738171bec817f155959f3ec0e8747ff49806e1055e56103825b68d47a1edd7e51b35d1fd5d4913846a22d885cb19038d91b9dbad56d1ae386db61527cfad5996f55fa48161479de27f28c4eb50bf92a3566c7b544277895eccdf565392e0ea7cd9669389766a86226db361c02bf6d8ecba6de6a36cffcc23d61b9a77f4792e6ba489c634603cb5b569d494785b844e314ad28d095eb46ff832e9f342f304d75fa95a261bf508ef7c4af527442761dea876444c5a464fa4bb6cfbd9335ecdbcac8e92e2587a14f7a3652b8ecd3db562da1ea125d47d78767f6b83b848dbdc8892e77897bd0e8d8fee3c38df652845e9561a251b3cf002bbc9916955b7b3eb4792e10969961eed92d6e08ba042a7d6aa48a58da7cfe311770afd1101fbf4f)
(pk 9 31 0x3a9a77bcec0ae5cbab1d7a1af4afdd134876cee5cba0951235e7e51878796757944ceebe449467f698f3e2992f46754265703a1daa929f81f1e338e58aecf45a7fecf3d97b25d790adb1889dbe7b3b146c7a9c6a8fbf669f54d3cfc7991294d3fbccfa58659e354b172a678b86993fb32eca92ec275a2b743b495c6dd719eff1109fd2150a74bc2f496d33ca1d33518cb5607444069fc7419c5d796aa3e546b0e872ffd9cafa63345c70bc2eeba22497f6de51ccc0e096143ff4252f77e8baf0ea6d85c743a49fcb451698c4eb4cdb79ec2e912ebd9c6567cbdd5bb871c54a2ce999d60749c23109d9b544bce099c249b3bd25e95496df69821b36f9946ff99ea2d96db55fe912ebc365d8f37e1c6d93e4a8726cf0764bd809df88d3c9b09688cf4a0af959ab36f94495ea31dfa752e54d3e34bca2ee13baffd4f049a7255b9f51ee34890104a5effc269870389525a2eb8758412774bc2f7b254b5110bb28bd32a2eb9111dbf)))
(br 161
(br 139
(br 106
(pk 8 24 0x393519fd40909dbebf6771397f1ce10ae3aca7515ebf7bf8e920727e6abf46b7bcea31496aa2c36bd952f74e357d8427532afdc16da549f2be90e59e957bc617cbcb96bf4ea00d1d7aa35539ad254a9ae3c994069ae9eaf91f30fbd7ad53657ba70c53c8c5a75f2e5d5c873a8cb673280d5eb8a55b63744bf09baa89a9917a07af9971a8e7a4a044078b84b5f70d6fff499b4a8bf9b7b8ceb438ca8b8e714ef01a429d129a9d4f2ce7392e30f3c9cdbc0e3fe1b967392f42136509d9a6d7e01e6784e3e233)
(pk 9 32 0x1446a25d9f444b6628b28ccdf778e89c6ad1e2e3865a3f70ead3b2b901f7e39746540cc1ce5c77113affaf0664a3f6e580f0dd94e289d2aff170f15c8e806dba4884ef25cdaceb61dee768c472d70dc1d25cefbd07d86b6c57ea9f77c1dff0263477e7986270ccef6f8428b0f89cef26ff07f3d1ac1075863bc9a49be3369515ba512ae47ec620dccb6c230cc261360ef8964a1ec3074d689be60dfaf21f4744e929b57c60efb6d0fe2bf0c499f7bb7d7e4b846fe9c198dd2fbfcfa9538b3a5ea2339881367df510dcc1b734ea2e43f6651a3057edf8e41384eb9392e0f1c8cfbe7d37f54d435dfbdc77c6af59e3e92b7daa8d609be971d7bea7cb7c2f5bf97e209eae56614e11ab6258b1fe99b0a5e36189fa5d2d589c74af2663367b88bfd3a703313b7c75d7beecf6526664bf9512f0dd0e3afbbaf0aa55a76d866e38cafe9e10a4a6a5be11d0770cc37ea1c7c8f8151ae1af14d74aac703cfbe9dab46740634595330b81c7511117c75ea0353f672bc9556e33074c8f567e2713fa33779c61e0f8cb85028dc198ca8b4b8d17b61d4ca8995360cf88f5a50cc441d58ece51e38311dd37a33a1c0ee399697b55361b9ca1fd71b))
(br 157
(br 191
(pk 3 3 0xcea25c6cdc3)
(br 178
(pk 7 23 0x19cf656a79c4f69b72d9bc4eaadb29c973393e9b6680f7b37f0cac7b312b31d01e1b7933d86b22f707d64cac9f08c42afa9e379ee32503dc50d2d3a9f9e3ac329e3eb53dc772d639589cc479acafd66c1075a7619acd3acd5f6971ae83cb38c4624741de26ad399e6b0c4fad5f6fb892ee316fde3cbdab29b0aecced7e94f57)
(pk 9 28 0x4cdb5e895277c4af6bdd9a1acd39a7bd0998bec1d38a038d9f60dfeb1fb1dff771fd43b4bedf22c6f1a188ed5c5d0f0fb99f18fb0e8fb05f4eac929fb3ab5074764e01ef69f9e7106ceb7b129c492781e92d241b7dc0f1da4b1895676f71c427392e7f35afeceae5a744637c9b89ef4a6c2b856d73cd708d5938f1c7f071edd45b4db96cd6de64071173f583d719d47ece28469ddf01ce2856c10267176f3ad67c3ee0bfa0e879daf708f3c678399356e31b111324e6789669c4d269f861d6db0bab39e67bd9fcd5d39ce4badd7e67d7c0b9da503da5cb71b3415cfe4a6f08766d93f1bfe8461f7f67f4ca85c7660d3e1bfa94d7353a95d362b139b3841d1a32e2b30bae810dc26af53e9599d3f8ae664cf6f0fd8778cfeff63e9b798bee71b05258ad284e98b08e95f497a2be1a7e7b8d4f3f89b8b376f08d94e312873ab8e573adcb03acfaddfd6115c910bebf02e7708db781d5910e79d50ef57f495a525ed365d67)))
(br 108
(pk 3 3 0x2f68e9d1195)
(br 179
(pk 4 8 0x6b55eff9e079f5c566cd61)
(br 169
(pk 7 17 0x72c39ecee5bfc1d076695e339387de2862fac2e38af31ce477b5ce39ad1cf1ae18ee0f2b6ac3f9b6d73cce8b039cca9866b5c54212dfecf0aba8f63eb569d3fb08fa62dbcf33f7c57f2c27874f)
(br 193
(pk 7 21 0x15e3fe18ac1968e7cfcba07a9ec3f7a9e9e95d4b0dbae88815b0c6bf7b4ea7b4d19fa543c3ebcf692ba9ea5a1eeba229b14e1caf4151b58e434f7d3da68a8975e0d744bad43fb4acf9a66ca2e70d9ddc40f59b09945504cef545a6607)
(br 187
(pk 8 27 0xa78d26992d2a954f7bdcb4cd0ee4256d87dcb3442f8691da2f67783aae3dfbc9a2c1bec13bc762771668c4d11d7bd7bc60707401a71ce9e525bfa3af7a5075ecfb9e511c9fee26fb95ed161037440d4bc74035ec2be7bc8a2772a39cd117e7ea7b96bd61f7bf846b91d5ea541e074adead53f3ed25b96051e6f40fa24133dde956a92f4aa1e4fb9f7eb3c885f2503dcbab8792b905625b6afd15e8cd7787db6034f39e217c6c14e156fabeff72fdeb1d1607fb8f25718a7945a3d03b55d04e1fcf6683ad2e5cfbf598a7d818f44f33f2ebde217cf6573ebb84e4a1b2e9dd6ebd159ee961293275ce0701c1e870aacd63977aeebd11)
(pk 8 25 0x2352a9d6ded582b86fe9dcba414939c625cb439ad4d92a0acba6b71b0bfc4c5771154391e90d45f7eb5fbd95f2b1d3f72e1fcfa21b03a96bd75c92073ac16f4e574cdfc9fab3c6277f8512957a7f039587f656f8dbc0ef123f656c301a11a50ec7cfa4e93e78fe07719891d2669b4aa516b40eefa46ac3578ee693fe545b33ef411e120d10966975887cfd58caaf03d9b34925128e9d112ba1c95f7945abafcf458367dcba56af2092b33234d2ca77f9a958b65129981e3a3f8a711a5b01a3125127dacd36ad9044d2f438960e83bd8ee872890a81e9d2ea5eaf905c6e5b0ce4574f))))))))
(br 121
(br 181
(pk 7 19 0x124e6014a7747a672588533eba887d1e4a4a9f47a4b0fa1e54728e9042f3b9d5849a3d21c1c394984bb9d51e7d62b27c8d1780eca019b10d759d7ad8260e4a2bb300ee575cb615ccc270e06c7cba3ada8ee541d0972509d51e2b35a3aa554226c29f2521d2f9e33c745b57)
(br 191
(br 157
(pk 5 12 0x3bad7ebd1cb674f265ee684c9ca33a5984e34b5590bc2b9b)
(br 143
(pk 5 19 0x7ed7ca8944a51ca0e877a946ccfac234795cea9b0bc982456cf)
(br 189
(pk 5 18 0xa25d09848768c6d84bf9047f0705c538e5bf3b92e7af32563cae6b4ea3973c23)
(br 115
(pk 5 17 0xf29508cfacee9b26570951ee52d9119780ee4279e1785c72a7cea3ade9ad)
(br 217
(pk 7 22 0x3bf7ae87ce52a8852627392d24b2e279609cb734e5d11e73c7ff525dca3eb3bd7acf2893a92e888384eccf56792ec27535ae59cffa6c671ca79e5853a966b533444a240f2a570bc4aee3fc9a237e5eb5)
(pk 9 32 0x12825dbc5a671f5aeb95ea999ad2893ad36953a84b5995dcb340e849cad5c1ebaf4897fb0bd4f5a7c5d14e51275a1e9ed67559a6caed38464c0341c00d1d668092e92e55b944d386e3a9b25cae4fae812035a87cd3ca89fbd08de4728567293cf33cf525dfe22049ef06e277abf9eb57b3ce2944acc5c67cfd442371da74d9ad1cae5dc950270e86e1b3eb0bdf4292391f3bd7a12ff67a1e84e546a2749691277bfd45857aeb84b4bd74977295cee9b8f174271d6d86c1be9d7a13c78e5778e7ae0dc44262313feb4669d11490b9ad04bd4ae07bf09f24b09de4facef9f8ffea3ccaacceebf07c9fa27aa7f7ec1dbc97566d57a4bbae256680499de22253bc4cd74e13cf729cb1184d2a721785d2f4dc788f7293e9b59afcefc72cce5caa5e17ff07c04675126cd4bc9767bfc2f3ba3cf595f08f2cd4a824fa0dd18f37e894e39417cee9784c5c6b1dfa7479abae4bc891cb5a011254ca7255ca3c468e8156eade92d50133afd7a889961259bbc734488fa92e59a969fa553e4aff80f9ee51eafeff174d911d38959ed3f1d0d))))))
(br 182
(pk 8 27 0x9bfd2f0f83b946498339b7043754ea33e81f4f048083f9ae21d4c93e57bf066f2a6ccea3bd0bddcb7e9f95c0e1b867cc2365f41cf1de11b3c6437d38ced3a5e175f80f2c07cef705857e3b7bacdd735c93daa9b7f9384ae5339d44b4f27dea07b909c9433285cb4ef53bd9e9b10bca4bb54ec01d0fe6270fa74069cd9c4c609073c741f9f92785bb959e3a36133b0363b2b81e9b133fb4e3ae5f587ee55c7)
(br 206
(pk 8 34 0x77076f27d0f9de9d01a07c5ccefb066f5bfb25cf19b9e0b49a8495f627129de99a1eb20761728cd15bad01eab6a172db802fb945a92feab30e5d28959ad252d6e09f5cd857abfa7813173ec39eb4e8852f3533ab8198331f32cb59de72d3d7ee09f52f16dcecc6a6706e8856a272a5f6633a8ab8afcd3e1a717634ef6dead9361728e54facd3367810b586e2e8119ecdccbf5ad6139a7d44b327234ed42e52bff8a78f884c81593a233360f876b3138eeba2101f0bd5ca2d80e65333c54cc29c5b03a3cba758728cbc67570e53b7583ed48d17967d703b514ae57a95d4f5b842674ee40af2db712952589ccb3ec652ab6f729eb0f8ba5eac8acfac232633a7c1f45b513fc13defa7bc1d36169082f0e737575c2f2b82f4f09)
(pk 8 23 0x1cc9d12bc0ea59e42e0168a1a5e8087c2ec3807c3b9bdefbd2c995e1da7e9f03b9f975f78b254f95bafd905e487004ef2e8fdcfd8499056e4b8d94f3ad5b077283697af4c95c193951a0257a8c5b27dd790476e6f217815a87905cbae530995e92b664c77a70984eb28f75a2127cad8bf5ceb928253d1897dc82073b87dca7dcfd2f0bc0da53f9f4d68d72a3aee5ad876eb27e9532755984bd76a570ebb9585745df7a7a5732dea7751d3b9)))))
(br 116
(br 181
(pk 9 32 0x2ae51cbcc8232a23ea8b9204f5fb29cef5646536dbcd6b3a8d2a90d4393e3a39329c049fe69b69ddcc22f1cfae1d01a9d209c81cee7561999ffe53af1e075cd584fdb5dcab32617a8a49ad2537d850e0ecaad84fe35fed9eb9040e7da8acf8c496bd27ccaee32f942f3aa1eeba3d224246c9047516ae6c9ca497454b3f85e0aab81b4a31272e122d3e870cd7ef295b883a0aa7fa77eb489077af58e320ea7dc669e885b56c6cd907594a22ad3b519c9f34e2aa334f4437cb87dbc48ea1e124fc02155158fa7017d049fb4e035ca1a3bc33a735d331fe44add0b7e86afe1506e8ab8793e7e0a96d84ea4a77adcce3222c548686efb43d440dc551e651d8cbd7de93fe33e8124e45a7cd474d7df0d396d3f0f727cd67890350f516f99c3725886866650d9de978614615495ea1cce5122b3f67251a7e954525a3c9831c5572e4fd0d35a16ca251f1e8d78d7e1b95)
(br 135
(pk 7 27 0xe5a72b9abfa175127f9692cd0a86dc64a1ff9b88b4ef668e5cccca8666ad38249f2bec8ed16a59f5baf6d8371994b7d9b219a96bdcb789c36048eb7d0f4893bd3f47931de5713baf4893b9049745a3dfee3825eb75d5b)
(br 158
(pk 6 21 0x16c076b46b74fcb3d6c44b94390e7ed7e1fbe6396f14e42fa73bc3a8f5649892f4e2a8f5ff92270b955b3ab8825669b)
(br 191
(pk 8 23 0x3569d24f2f2d1ee3951efe77ec6ce9d0d014aed5c7613b8742f0cc72568706d7ad3d3e891b16ebd4b01c9f66926cc5c9f8798d614ab76fa8b643cf37bc5615244bde72fca49264109f5e174a0ab37091b4f30d9985c91a053be7fa71a735a1a0f2d9d39dea790dbd599cb52cce51e7784af22d9dfa71d099e58b28c3a8f6d9f5840e8ddfc86b7dc9de1534f22415bf34f7a120277d7a150dcef7dc1dd97eb5fb489a5839fdecd1f3f75aa316f5b86ea5b651a4103759bc8e9de3609f56ade8f13e626ac9053316cfacef1aeeeff7043a92a7a3dbe7edb619afd459b0ee5)
(pk 9 28 0x3a875fa7954fcd6854c87429ce62bcab3865f673668b924ef59d3cdf7d34e77f1ca269db64a92e381d3f08c9fa789dbf842b132f40eacef92bfdc749439dcaf1e53d251e1781dcca7bc8f23a939529e068af847f2b15d2af5a83c993ba3cd69ef7c892cc13e69f438b68f7959a3311b0e3cef89ab246b91f77ec4fd0d7ddef5fb5fa1ea27dca813b2ff1ef7d68b519f62ff6644a153f21abf437039ad6116f7bd7e19bf5a2fa1482434cfb2f249eb472912120cd470e06eaf1e48217c96bd5fa5e1703b0e5390e8d4b90eef05bd7beebf662b0bf5855224868665ed1dfd387212a28d2449302adc827db646c1fbd3899b2074a19b0b50987fe6156113ef8ce7317e9c3b8709f8490d7de2d46671916c777db9024a9e7fef1cf7c4c2b7a69e8a1e07785090bc4dc9de3635ad45affc74d943db62de8548921a3f671c2f0ba574e6a2d7fafd7ac277b7e9ee5)))))
(br 181
(br 106
(pk 9 33 0x3369c35c3c72ee8f5f8b36b446b0ebe5fac0be7d865d3a1a756fa7ebf4f5267f35a8578ac21484abe024ff82391b1ca7cef33cc422e35c938059f24d90db9ffafc851e2b618373f9ad6110a85cb04b8d594e93e0261a75957e2bf28428b710aa45fa99d1ed38ac335fc38b3ee4573675e76916e327730dc1b422829f944b638917ef648374e77afcd94352865066ea5712e4e778b235868c437df1d13f01a271d6c9b286afd0f5135d224ea955fb18f2e6f8550f3b8eea14cdc42a397f59afdc1478669b06fbe13f147fe9ca41216c2a94742379afceeb3d39aec8526dee5912275ca774b97e199ca7292cac2924bebdd40c72904a662b1ac5e1aa50fe3ae50cd5f43afc9fae5fa653a9dd2ac33968927ff72f90dafd9d76c9f59be3300451e879d74350fd793f41512b9f64fea82728b9d904f0c97d0b9e429399e42f2acccf728c17053f4e80d4f4ae04c2809d48d4ae49fa89ca02bf79566cf925103b3e1c74e5dae067723a7786e00d1d43bd66380b0c1d4a8260afd9fdc46d2247c1d389322d85e575c87bcdda67ff82b861b1d7820ca3b0f4c41d4341d4f8a3bef28840d3bd2f8f5d99b2b378a4bbd61cb395bd)
(pk 9 27 0x6b2f4b60fb09e2c68c7649456e5166cbe84fd769c270f8cfa2d59158dc1b8c40d07efcbddde13bd1d13f25835b909d6e071969c823a0fc9677af5b7f7105ce4c940ee4ef5f8cbe52ff0af431e6cf2840d1d187cdc4ef78967b0f8340f89d1a3a9120f8dde25e53bd7abf527ab2db1511ff7678b72a399cbfd8665251d6da3dc63d68f27459ded54a9e5bd0780e7683a069ce7ac4cef7322c6e24f6d6db1f25bbe9ae3283daa95df1d713b3da75fbca411d52d2b0e364a1716093e38c82cf27dabe80d03d7e4fe2cef1d33ef4e69b489139ac3cbe7304cf587c2f52ca53a7d7fb0efb3db601079cc4fca6f81a9717a4ce413a6cfa3104b9731cbd739e9d7abf3bc747af7ddc0bcee06fb2670aa4a1cca9237a9880d468e9377adb3bd3f4a8d8c109c2629256fdba7a3891b2e52f809da8767a0afce2ef33e34313160a99ddc563a439de27079f795365aed557))
(pk 9 30 0x1861873de5013931469a7e671f1c118398736b33992ca8c37972e5678ceece7319d139a5c128883b79c6985abb31cece5e7312e04fd81d6df2f015981cc47271d2af5ff3a1decce5be4a4ed09424c371a92c6862fe251dc3a62f5598d72d982d54389ece79be13c24acf39445d733ce4744aefd3813a10da5556f49cf70d43b96bf5e8444986de799cca813bcbf5a75c712e101a87075dd669572392d5f92ebd6f84879e6bf7abee4fa75594aaf4560916f95ca34f44674a855a82511570d3a533a3dc77050eb34fc33489e6f57940eaf95c1225cf618b9c6dbc336183a2f0392e6785eae0cdd60cecc829782fd39432a888945dd7825ad7158536778c4b9f27d594bdc60915b8efb95def390fbd4363c8e8332769c82eb99d114894aba836459c5aefe5769dd71fdab8c3a6f92e12853bcd6916db6cbae0907842a2a125d0a609ad4db7d16e0938d6a8ea8af24212cf8977fdfbd3d5d4e275e070171d2277d46fc51cfc2256fecc3f8bc2db8ec22d1581dca674a8c2fe2b33b5a0ef19d566e40b92eea0b92ee39c84b3ac0e871680a886fd42f35a338976bc671e15ff317ad70ad1e77baa2251c261923329))))))))
(br 184
(br 116
(br 153
(br 166
(pk 9 29 0x58962aeacbde578e48fe74f3a8c38f0a95ea787b9fcf6f7cea5e87275ca01617dc5bebf4f699a1ca24fe474112b9caca1df8efd6602bed03ab994c8668c978af85869550f6cbc94b13fef32b3875e673b153da435993988d462bdd782355acd0ea32c5e4da2d32a7eee5f9d8dacfa739f72e0734ec527cef13b0be879da6d62d3f85788f9f1cd66739c796f85f4f823b1c11939ef3161e43caf8709fe7c671dcce5c51e2dacd8a5b992cfa7cd60e255f7e9c35afcfaab21109dfe8924bca93c7f2dc9b0d62edd90e4d68e01c9bde2d58e753bcf7e9dd79567f5667a34e0a9ee779fdd7dfa5dacd94f89da25d79f4ef43afd1fddad386b55aa76fc58ec5daf646d3f06ce7f4eda0fe2a8f795667b21a1d2586cef14ee23b4db34048f23c3d24f16efe7786c76ed18bcf8479ecce0f6e119b5be7791c98e360dfbda7263140efd6b17befc57bda1396d86b133aad5c19ebda7a3398066ce7b2b310b4498d0f51ac42632e4e78647f94039a73e272e4fa554d8c994da55a8d6391dfdbe3b7995)
(pk 8 32 0x1682e7da8caf478b49fb29dd0f7281c9ba78f2ce30e9ec43ffbc2a9fbee9553699bda7758b9618d3b9472deca80e432b2f4655e8382db2e9c659550f32518c8d8c319e9fa7570afd39c9259562eda4d9173f3950e4f9dd6227a594f146651f2a6d2ac2eb169d0e7727c2d7a0292d1251263109f4f6a14aa1b27d7efb329c51386e9b08d469d390ca11956bf3fa66e6b1dcb944e9c9f35877173ed63b97369c86e7e2b275ca3287e926672a324c78c81623439e442b3669ecce87a5ee58cb87d70afa42bb1e3))
(br 109
(br 112
(pk 5 16 0x16e8b4d8b5cb05af47c8cb4a967217394fa1282d3dd7)
(br 125
(pk 7 23 0x3729d475121adc4c040226430384ded97d3da4561711ec40602a7b5601bf29e2b59f69262d248973601e6c4d6b76a8545a723bae6baf439069785c6ccb428e48497057fd7e2d459de0353d2f0b81136366ad3bee2de02ff1b6dd7a53ddefeafd0c170aa2dc653d144ed24c673ff9656943ca4afc5ae6ca170300a1b4924fad939c765ac5ae456e5)
(pk 9 34 0x12401ac7ca2aff05ec99ceb93159ec5a5bb4852edc8ba4d277b26c9951842ef23e1864fe7b10be84c6a793bc0c5a669e2512986fa27cef4bfc4a4c5a7f51dc97e263bb9cd19a133fabe1f689fe5d90ffb3258f2943ee2bb30a36931f66f6dccb015de39471dd11cd4f257954b3c80d153e9ca3c798b22cecd272fee5002274fcdfd16f4bfb2675f9a76597a8e7788b9a7d4338c51b11971b91cccb5f22a75c91cff24eefedab15992cd693ec546571445270632adcac07358f33f0b751837dceaf7904ca2b72e61dafa4115bee65a8d291da843e6d71ae2b66b657b99667d386773d70aef4ef1d80a58bedf894b406c1a1857880c84673bb346b357bdd75e9de12d7e922d1cb29339afc087daf80836b726bf25e2b811478cae28d65bad62d0665ea3cd244a874f3980c55a4b72b19f2835b119150b9b)))
(br 197
(br 154
(pk 8 31 0x14f396714826773e5753f98079cacd3bf4e7d7b02a1e25d63b8e672babd1e58bbb8c4d95ea7b9746ab60272e32b76329590fd269a59cb4a86bd22e72db44ab88999ceeda177ddcb98a6538d2c568f691b0959b56f25dcb38a6aaf9dd2f0b9cbcc3733ab27b1ad5672a5eb10b86d85f129cd4c5369c74f3b4eed12bf54b1cc9b97a43dbcc9b4b355c3733ff86bbf6071ce9e512735791cefa723dc6959d18aa5b0bee5a1da25ef2bca24e54f6559936574aa156e71b1c06afd98cc575e82260d4f70d7a7239b599efc1b7945)
(br 189
(pk 7 21 0x39821e6e54dca93668e5a37b458b2d123ebe33562f7b9566bf714d8592ace23d165e1ca955b7a8c2a65d3ac7961cb45dc05459dcdabd0da96ad9f5a3cae95a788afa73f2944adc67bc6d72eae793952f025f34582d1e7b39c362390b7d465fd647ba7ca8efa5937d728f94792bbb)
(br 203
(pk 8 26 0xd6ebc459af4e5f95da74509d1bda6b051ca82e7cfb4fc456a4a9164de4e7f73641e194a8d94fbd618a7b942c5647e900d789eb8721753c1699accfb72b0c56e34aa8a3c8fd27d4dc69a586578ac82a35fa9e9b491828b4b1e4e55bbb19ae534f347a354f0cdd8ad2aa23fda41eb30b3c51952d76e5c47dac9b3ed7fee2e6d4f69a52a6b69cd4da7952c8e8a4791ae50588a0e11b48ae076682c64ee8f6a05d2dd723f0c9db817394f5a6d2bcd1e75eed9a0b09d1986565ed139d3c2be9dc94b45df)
(pk 9 30 0xe40e6729e1903a5f63af5ef3d95fcb75d7af691c997be531a9fa7086cd0f72865f4232f47299425992b846d5e562195e45ce786132b718176d75f49c71e0cef92e1b6ca6c422d59b34f66753cf2ee34ee575efc572c4ef2fdcba772c79bf6397b58e6d4f51f44a22886e271dafdbe8f4bc99f562ade9b3bbcae211bc858bd75d9a73be8f51b56a79ca2b3d6368ba553f512bb647970d1b355fdd8726df2a4d5b19d5be584da81da407b3254f21792778edc5e53e8adb94aa6d2f03b89f4efcd11f8cf7baf52cb77924f3b4373bcfa3bdf5fa2897b900ba756f9622bfd5f4dec85d2a6fb291a954925dc7c3794e5f1397d23922db3a6963c8d92ad37a19eb9cb4bccd65395a6cc458143d56dab693ba3d46a7bfc427d52c25bd8a3a216bf25e22bda39a883f2e879f755b94d436ada6cda5747807e6ce72e4100de5fbce59cbc5a3cb5bda1b3536ab65710a6dec69f977a3dbb87b076f8ef72a9eff47ca872e8e9c361192b2f3692b366a770b52c33d739653ecc5ca786689dd2b8661a1ef12e7d7ef69ca4575cdae595c16954de9265b))))
(br 87
(br 241
(br 154
(pk 9 33 0x3963393034504d159566e35eec9f605f5fb0c57eb3b98cd6062b33815ef3e57e8cb4be20687936c64f85cfa036ae59b3a53a3ed9906b7d7ec1acd6dd4b4d93f7aad9de2639f6dc15ae5b9b3a40c567db4e31c4ab5d4b49606794efdcbda9cd93cb0afb9e4fb2919ddcb6901a97b8cfbe7c6c0d8e34bc89e2b47ca982df7f6dcfeae06796c9e29ed77d3eda70ddb4577bcd5a733e7dcef718d6bb3ecca1b8d29e6a523ebcc527d767da961b4e9b5a5040fb0f450bb4e6568931982bdd973e7dbee5ed2d0abf45bccb19f4e9b4f2ab087a1437b74520817c889496c9e41a33ebf6fbb7c89e7d827e53dfcd4f1df34addfa067bbd01bbd539b4a46fa798442b8d7a71b74aec88932956bf69d3eef2a583c4526f48acb715abc450637f9f18377ecb3bd2ac59db81e7d329362be54e745394e7a4d931f5e6b468cef239a9e6b159e51a07a71a757394d3cbcda82ed34e57335c6674be55a456a59fdcb56c0cd3a9e7d9b48ab703498ea599f2a77d3978d3cdf9febd6969c028aa13947)
(pk 9 26 0x6b9cc03d9b0561afdc4c34fb1d7e9dcb895579e59b45713ff488b16653beccbb2395a46c7d4286e07a9e0449eb36d6c20f95f73eda4ee7fa5c16e3bd34d99639a36bd4ebfcd5e54aa7d7a0ab501054469d2399dfe0cf2c5a9ec313f6672c5c1b2db4e7b289c7d385d9416f35c7565ca2bb0da7d324d2031539457e34fd2fa592a3b82b2ba5366d2355c8fcd59a5e3fe56882ce6f62b02ef74f114c395671662f4b02b7ae552f69cd406a75ca255ca2bc8f67a2173b8f74f397867bd87cca7cd8ca56f24c922665565a7ae43da752c45a29dd7a5ed2cfe2be6aeca5a2d1a6a52d3e15617cd3a244561aa9cf20dd17cbaf457d3d23296bdc3e7c31cbd69d0457f78bd72abeff734db4b89f54b0f9ad986db9a76939ddf5cd3b0c8aebd1a9fbe00ec80cf767c1b469ab34ef647208af976535624b0d59fa3360359fad88b4b019864c56e5b8f490886dbe69a5914fa7f06cec72b500899fcf90449a524fae6359a9b4578b52df63646e1b0116a49f47d9b56c8bdf2091d0a3b9d34872d1f2dc6c3eb925a5cdd73ed9b9))
(br 263
(br 154
(pk 8 26 0x7b3b56ecd9502335f2cfa07a346a0c4a702f895bf76393de5c72b8c56e399caf53cbf79fd38572bd4f3eb44bdf48c0529e17bd3e81e1ad576e8d1581b28fbb5cfa67c6b837e7d7a173ebc88dd3af50f5fa06f7b8cd3f3e7da9c33f1a5ebb410954d9add799c563974f7a8d3e81df9c62bd235db479470bdb72386e0dc6f2b3456727280e5eebd76e2079f4aed34b05d7a0603407fe01f788f1a4b96fc4ef71905a5b2651b07fbb508ec9de4aabf3e01caa6398de50ddbee2d36e18a6b0c7d38e581b4a4b27d4bd97101a65022567cf22d6f8cfa1159cf71cd364dff82b9701788dac62d493fadefc954745)
(pk 9 27 0x39f7680d5fb7dd4636c335e7def6defba75cbb8e8b12acaa1eb1452dcd55d4f59836ca33e1ec9cf95c8e0a6181cf6b33edf72ba354f58b966b23545f72bb6944ac799f8bb9503bd0cb87a433e25515a7238281e211da34039272cf16dcfecdbcab371a2925625b38c0cca8d058ae3c4520b8d2ad3e9d9125fdc51a9d58b99e4027677ace2c5d8ad86193d9e482da40c458f3bf97115173f15c8a9f8ecef3e977fe212388fa46ce615d1037182d9a8f3bc937eef454b111da6482c56566ecae36c682f3f71a5f4b1a7f299a03c2ce746a740deb564eee506c365fedc33cdb8f9f518ab9d3948e8a8d34fcb731dca3cb7d80ee30369c36e6afe901abc2ba5437a6b603b3723932a5ee34916c73a7ae4d916ef94fda726d14ef9c2fb4486388b4b13b89a7ae2bc3c6ad3a0d231eb56c8277a3516a59377a0b75ce7f8bb469ef5d76ac7ca3c03d9b52cfa4ad6dc5176ea78ebe97bc79457269d448d69fae45a3df))
(br 158
(pk 4 7 0xfac98e50b23f8ce3bb61a5e79)
(br 188
(pk 7 25 0x6c86b766aaf0b6ab02fbaf219b51456228d905c600c6de4f30482ab0ad101e922ecc696a160d83edce27fad8c71a21d4e01b7daaa74585590cef4f8dbaf15e5baad14779ac69a504bb17249168bb414f7326f7a2b35c62b5893e0b035da7b82adefc6569035d85c768d3bfee5bac456e3032082c768d5fa2cefd3886559a8af4547)
(pk 9 30 0xbf272ac346acda74bd4f28da905c71591df7588d9e391ef692d66bd1157eda92bf7b700beb0d4542c28dbde944559469a35f91d451621a28b8954332beebd0ba2c43d37628d7ab1d2591c768b953d9377672a34d971e900dd39a4e551ce8e5692b3648ac3734685c16493a2119d2687956434bce381a2be5d3f34e4341122242e2bdab8cd3d110d565fb4f97b53a2c8441eb98fb2e5d0a4adf9474f6e69ea75986e77953be8cf8ed1643451cb946f5664fdb956168d1caa2434113e05474ffde0efa70dce5d9476b1cd62cfa4b7bc83b269d96dcaf197ee473f583016fd0d73f7202af5b4d938d046c09f0d831d91d63a2b0e4a662da5ee5c45727290c566c9eda35fee36c696e7f3ba5e8f58e2b57c5a3b7dd6716248dcfc32a3d3d469ec56fba5e6d95262bda8272a1656407677a5ebee45177934e8b4aab67d46915f769518d705df)))))
(br 54
(pk 9 34 0x7187734d9db84dc3dbf303d2f26e7548cbbb123fb07fc3e7fa033b26e4b3bccd2d177ce2cff16d6c87a790f1a0a884082a8be269dece3f28068c018118b367f2ce9f6e2d4fcda27e8c2cd292c04afc30d393ffe17f70e6fe8ab35e558b8abe7b47a5e9b718d749b457bb16b0c9fb741234e6ff1da745aaf34f5f297c6b734eed2edcd1b3658a097666830b117cd7aebb8da7d2192be2e060b7712ad23b8d05b94d26a4541169f0cadb4e5ea2c0b8d6e9b7f08abde69ba7ef8b1e5a1d4b0d9b4e617096a5f199b7606bf633a294f23654f7b954b1585c35f7b4ebf6bf4daa585cca0d5e58a57ee8639697a7e4fa1ce7ef1caf2cd0db2bee671bfccca3dc6ad99af299766dc0f6ace6f63549e019d56ced1da7ebd3bc451b468b4da339968c670b1fdab469b5bf1e3ffdc7fd32aa586adf6505bee396b28f56dc7d73486634f68705bee97b8ddc75db3a495359ec5a791711b2a8b71b4abe3b4e92e1b3bc162d66ab82f66195c6672863d15f7697f4ef1daf4162d9b1ecac1cb6fa72bcce119de8f2193e877bc4519478578d590b6679516f2b862b39ef92ffb802429b7bc2c9517a793)
(pk 9 29 0x20b95a51e6705b3dfe5ad89b4e67572edfc57397a74cc65b2729bf3a73a3c576719c9b91ef13d95acbb2b56ccfc626874bce53c81916f5af73ec36a5aedbf4f1ca06a7a3c07a5762bac9cc4ebf8e7fd5cce72be8e316eb62e69ce7e5056ef89c42cf28ff061b5d82ce521017b022d2c874bcae5def3c864fb71d1ef7b933a4e19be0157f66c48769058ac2e7d5df5c72729eb5fa3d4b3ec16bb06e0c5a1b5eb0dd7cd3f9f4e749011691c76b3efbb9730d2b39adf72e269f0cfb1f576f669e7e61b6a965d97759eb80d4b75d7ee217d26f99ae50b2b210f674f4f0c9ca9f8073476e2d2eb8b46e34a791d6e8b25e3213ff7f6ae0201ff80905163b518f97203199980fee0b3ff48374261a5fd4e22d897f7a12487ded25f83d93eee5a8d2562e7fd02fae3974f030589ad67f8b9c739562bd75c179b66731cb8a7bbca7b5f94b450965ac84409ef52d7e96b471af1802e735660cbf23958048b625d9ac072f208d7ee2658858ff773fb88ad660bd203718ed52338edc6d7bafc0172b34721c2c1b26845be71a1b4e1f40ae4af6f806dc86cd13455734fd79b))))))
(br 124
(br 166
(br 182
(pk 8 30 0x253b49636ac6372b90aacf3da8dfd89addcd9a3bb89d427e28550634a3aabafdc3c6b0aa2bf8ad3aa7fa76cc4a765bb9acca6fc9bbdd664702e57555f3ad362961b3c3eec676e53dc951db6b33c9877b2e669b75ee421eedc0d1c91c89ea361b3d5f731366add7bb534a6d66a9d9e037087b3bf28f92dcee4f81d1e6a9276b44a8d36c2e7f7c67c3b6b8ada39298c6e12b93ac97690aeb7394bbe3915401ad9fb9d86a7ef347b394ab94cf47a8dbecd52d85f12ab85336eab33fd765de692eb7bf1a25c9dce53eeea50bf92e17277fd66a36f8437ecfc209b3d2463b7b7c9e4b96eeb3fa6d2fb0a38f82a8ed7dc0d310ed6ef29fcf5b34c336e26314acc62ef)
(br 210
(pk 7 20 0x87985f45b8c0eee1ed287c2997acce59aa343c7ed36212cc2e7f09bda6d2f0998a1ea2ee6b348d759098cf358a5c7368b98c262a7261a05d650fe24c30d6634beff654a775a3166bbe585f59b7c5cc55181f2e0397fa55914acc87e7d464775a06ca033180c7dbe475179016ee6509)
(br 218
(pk 8 23 0x30ce52fddfc3315c5b2bf7f3d97e8ecf1fca43976f617d66e7c541505e3e4b01ec43acab6f679ca67e98721e5e5b892f3ffcca9b04b657e0be19bf62b371aed0eee190b87ee5576873adb7acc525fc90089c62d854578f4bcd3b7acdc8e2c2f824527b73e0f6cb0b44984c8eee4578718bc9a412655881d2a3ac5d66a241fb01a3e36f16bf8a57e052fd2bfe4df1b71aeef3341e508dc26728e098a9cb3d9ae21e5ff6ee33b92efe3a8dcd703cef4a3f8fe67395ddcfaff0c3c23eaa6c8f69df11dfcbf61a31007c94ddfec936477b2ddaa8b6bf3)
(br 224
(pk 8 22 0x721fe54524c944a0c0f733186b19310ed315596f0e72e72f6e150dce4f43db21f39957f1f3281e8b0aa50d199e627501bb8d503f7f99ab6657d8d8a16e7e7c946723b22f7d7c8d1363b7c628348b1d80d2bc4cc11ac6275a31769dd0f36a7e6ab1ea71f751995be57e5c76b75ee72b081e6336ac7a24a9ab5131a3dcde51d928c52f0ff2ec26a7719039583797721f495b831dac07a0d617d1cfbadd165786e559a9b4be45272e8e3117)
(br 212
(pk 8 29 0xb37103a54bf2d3af290a4c451bde799efe9f84ce572ea3ebdcf8257edc61eb4ae69b6158b14b7a128d67643064988cd19f18bd607a8bbc5b82ad618b8f94b744f01e633e4ff617367bee3121248dc3e51cc202bbe2cb766afc52b3188375fc96791d163e314ec0549599ce2157ccd1f0158c8340f4586ecf1f272e8e3bd51847c0a316a0ab3f150551a42fd7a66a357dc77ecf2d6fbbca1b9a8bfb751778ec3e3e53f61a5116e93cb925bdbfd36bb2af65cc8342547f6546fe8b03ce5cec315f21362abb4aea20a6328b998cfee325473579ae47f0ff258cd239fb92b4452a53b6485365fb6a6ac5a7e72e495f8858c8e76395ac27e50149331d7ee5cb5a8db23b085ca6c0692e623545736a7)
(pk 9 28 0x2fc29e86fc54f604c3913cd7267ab6e844cd60b3c7f4719647078ec6251778ed60547cc6cf03c627791d4506803ec9282c0f878c4ef5161a61df0cd875f2a1038c4ef239d5be3b55963d4e252adca2cda2512a3a2c42239318efc478787c6277adc091f72d83193a8d5635b91deb1fc7d3a315f9dec52dc4d562ac76cd6fbaf36953830fafe1c43d851e92c31cdad17cf92dfeedfa207f7ced65fb0d007736e5bcebdafcb9f23faf4381e8b3d6d5b4b9a112ac1fb87250c77e41692d17efc63b3cb9f71f28b6937faf1ca1d1cea315fb99de7737e89a97cb93c0b035885a2ce725da49de3be7781c4d5f09f95661709e18eb7eeb79209df94b3c98fcc92df25bb3d92a23f08aafd1c10b37c52bceef2b7cda6ba49634492130e2bcea6fa501c92f900458544c53bc6d0972788e66b881cd88f45cd0f01e4d9ee403ec719f132c760927abe778e24be50e473105))))))
(br 106
(br 158
(pk 5 10 0x37f7f3c94bfe3619aa213bb29cacc72bd9a66d2f)
(br 236
(pk 1 0 0x10f)
(br 266
(pk 7 25 0x1ae346aa5ec308cfd92f17357dcefd6a4afd538c37ac17931a49a112fab51239ca3965e75ad4ee940bb32cebe047aae7d3dd36d900d8ce5514f9279da978c62edf57fd45da552f0b81df9ed5f13f299eef189beb36bb099e25f081b112a746c5976b79)
(pk 9 30 0x2c4eaa2bb6d1885de4c66a80d6f84b1e4c6609d450eaa3fdc758f18effad068ee7cee41694bdc665a8b7d7e7ddd5e4f30d4da1e92e1f4a6a80d768c73dc6b98dde5d87532ee5df18e55784b12bf9f7952eda25ae25ceb1e02c85be63a220b9f45f651cb3f6b331838d07c61b3ded41329c54ab4819e5f71acf71af56175a01be55991c4a473d8a48d1f7ab0acccb75a066345f797545c7539fdf318880c7958d7e070b57e2925c4223f95d6b0befc9d482dfd52f77f2bc7dd8e8c44126b8c4236fc8f111f07ee3faf61235a9de223aa55b93d5c7f8e476f124b1aecb5c69fdf291a59df9084ac7f71d57e570b92ebb7dcc17947e2231e18bfd57b34bee06177e46b27d866a069ab845fbda4d8318f4b965fdd996235d40d1cb482d17df71f2ffcb11611ca22f65fb04d308d8e24bcb7e2924f16139619a8520e5f93111eb7ee15792fc19c0dc8c786bf5d9ee223aafcaf424440d3ad71d504c697fe5615582573115998ec8420f0ac9298c2a97ecd8e3b590681e470aad543b7cab8b))))
(br 96
(pk 8 25 0x1110fb9469a499d439d294d3ab07cdb44c31630eacfe4ab13baed9e1663fbc45b5464fac544c575e5f21bafd03cab4583ed428d9b9c28d6de1731830ffaa261fee521690b81d99d692c236cfcdac0f58ac714a6cfb7e0f7058f93102d88acd28247c9fc3e70a2c6188b289209577dd85d6994ebf28fef63fad6ff58e311334cd9af3167c8494d385cb032d6a115cc7167d18828445e5e7a57e8721cc4bb1ee14f2cb597642269b0550ee509bda5e73d7)
(pk 9 34 0x43a3d6ee7c77cf13737b4a24af0dc626bd2cf26ae5818d6bf6155538373cb898c0ae6bf5bf638c124806791f1acdaa9dd68e582635d92793ed6c7393c1f1b97c83ed9312f7150f9779b586aeb1a07de54bbf652f97296523305963052793ee59edcd0f518b67946aa70dc0f57ee1b7eeab37d9acf57c4c29b7356fcef394bcf68771f5c0fea9bed2e6650ddcf8d677f5e7e005df3d8d64f83e4feed90dc93d1a7279ded5d74fd46e71607fef9e4e4c1b1ab730506d2d7ec6fade977e6372c26bb39eb9d76b8feca358e4ef6c92ef617eb68f9d53bb966539545b30e75fee20d5b98263571834193f8b078f158edd36d2e1a92cab619ca48330c5a11a4ea8f919db5937b2034878160c7d9e5b9302ce5a235d9607304a260a4f2cddc0f830589b3c5ab3c2154bb7518e8c0342b92e3ec2f16dd369fbca7551bd83e941f1b8658fb0bbdcc6311))))
(br 108
(br 166
(br 182
(br 188
(pk 9 27 0x2b271879c50b80f962ae557a843cb699aad67ef5ba5573255d54f4ca99a75ed55846fd6b318e3b02c07878f82daac0653f0a5412119941c0b3f68721fe40b81a1fde7145501e7d778b74aa0c0e7504b48c465663b3fdea3e257abea9e037b40e153ab487e1f5b12aa1c18ce16e3b96f6f3e396ab4a95b2ef3455f35985b0b02583f57b4ebef3d50f11b18c6a7a1e97ced059b59ab66c24b808c40f3ea387b79b554f305faedc0f1d91cef148c9300c8fe67b3dadea2dbda11fbc042efcb9678b0e730929fc73299c72d567d66543839d40be32af0ef5585ce2bfd76bdccafcb96c2a2f15ea3f632155cf9ac18e068226773e5781e5e1cec2750701e1e294bc11a1d5e06053cf53af1464f4bd0446249ed3dea714f6b496954fd632d2478793d872bc5b87d767f072191d0ff9b3e38c11033f643f3f4b)
(br 112
(pk 4 7 0x1aa032a2ee73d1d92e63)
(br 244
(pk 7 24 0xd57b354a44d67c257fa790ffe3be907cb4952128e14e94f0902cc4642901e9f361481d84eef691c4ce57fa9e97183407a4ec80ef6264aa52cff116967db591c33e62323be60b85a9f3bab29b25f34015092efa9d61735ee7ac97a7b56d21766cbe6090d0a291357cd51f1068fb0a75731485d47fe6a968e2b94c210a39d89b51bebfa7751733044c5a729883eefb3)
(pk 9 28 0x4b6ebb10a8dd44bfe72a5f03c3affaef350a71284e5b724ffec9b21db66cecf82d0b04b8d5f0390be669d6d9a4ff4d97f1d6ff3ff65fd497b1d5b2998b47607aec52b7497102394996667033896e108358d63b0967fe72adc044d24f66b00654caff23843b2620bbf13c5fe653f8ec0f29013a8b524427b66a5c3da4908f7b28f0a92e3e9ac7bff19db58fa0f1f5fc7f494757c5a4db658c63290f66bc27786b3b13a78934f3db4b08ab1fb148ca8dd44a76cd26ecc8fcd0442b7909679ae603524a7bdec8cf804e62ce740ecabe25f3482206967c4b720dff2ddfc07b190d25f4f5598f84bd99d9dfcf831dba4a9eb310c3cf6c2f52278cf92e76a143e38a57350898b6d29202ff613d9ca18efdba90a5239dbd3cd505d9829b797d47b25b83c10ca44b8ff127c4c940d2aa79ca0689514db90d662a96e07bbc07a38c7971f5cdaa97bfc86a78faf6b3131ce54ff7b691890d4f366cd280fcd17))))
(br 218
(br 62
(pk 7 22 0x14336d57f9022154a131725cb7b11ec97212df34ff13c23d8c69e130b8180f321cf63d652035854f7f39dd8e79a2be6ac5cc04eb5b8a61df4624a5bf3e0bf11f4529f7eb2c52e71d3c4f4e6f5fa95e4f5290f0f7eb7b5cf9cc5453b78946521188a54f9d1ecdbca40d3d4f6d23125db7982f14124a02295b8fc9)
(br 2
(pk 7 22 0x3d49b2bbac977f5624e704dee5da512f326c967b8f642860cfa196c1673a57170d56f32dfd3bc42269ee0b0861c5ac12742d6685ef8eb66dfd3bc97251373e35ab78a8f6a7acd429d3bdcf8d69f17694c414fe4749)
(br 104
(pk 5 15 0x21814cefed9ce89aed3ddfeb73f81e92e647)
(br 20
(pk 5 16 0x5ac354f7114855cc035cdf4971fdda5b886fa0f106a50110d1cc13fcef211293)
(pk 9 28 0x354935b4e81bfaf533aecf64befe037561c94b1c201a2a028525c9214829570a9d58692983c40415ff2c42b8415a153dcc957b26d2f6e166bbd525c7c8450db95dde14fdfb773490aa8497305b2780d10bad07861ab753dbe0367b92ee7cef4f8a7ea9d6855893049759b4b99da035be4a2b99f10a19aab347176ae9d53dc64f8559a4aff3fa4b991df433ed52640880f88ed57f554f61276cdcce20f509aaf66a982a10713d33e9439ccf81e7b9ee7302cc5b3473d57ef7c8f616a395fe24bc3c7d3ad5f2553eb66a89ef66d203022cd6f90fcd5b0a78b0931aa5b17053c5cf9f1ac26e3338cfc44ebfdc5c516abe49faa719ac33eaf39b545c176a8386d49e65928d61b76f2cc1dc753d9a38f6f2bb352f3f6738638fb63cf5fda11ff3a4ecdd6c4ba6e7b93dd2a6508caf5bc269d078d93c2f3dbf671e7c7b476fa1825735755abe9ee276e026cc970c5950345f4cd596913dc0ef60b4e809d6e290fef00f147966524e91ec433f42bb25c33e2f3d34a777c2188e0f3d1308ccaf7b7cfaa1ef93dbea1ee7a6b34f3ec29f0cf867fad151be43e2078fab79d0a70a9eff349d6a6eb6b12f659a3857951492e1771266f91d762a027491e7b8167b26eef36f705)))))
(br 102
(pk 5 13 0x19aaf6e7692b8c0361dfe7b12a490b44a8ce2029792bfcf66b397b3)
(br 154
(pk 6 19 0x1cd0e57a3dcb039dd2f75eda3d8b825a4be5ea12d88a4e526f98abbb358139d5d82f9a559adbeadfcb93bc618a7c214705)
(br 62
(pk 9 29 0x336dc53e681497014d995fe9d1fb691dd5e02f8a5d85899cc24530ec2194f5ffcd2bc549b26debe2735db89dcab3f8a54f059ed293a07895cf93e73f0f53cfe7129086b60eb0f9a1660d6327498cba112bdb080d13616a17cf612f36e24f815fe7be671a1389296ce6420582b624ddd93e7504a54e512e4c1517cdb7f781964e75cc14f7662cc853676711279a9eff3f82edcc44a71053d96675cd1db4fa247304d6ce7c6f122add415c26a9ed28eb9a49496674bc2f987cd3d9fdfe022da9e29612ef8887578cb9f613b9ec2c7f714ea55707b92f129f727acdf5462b216194dbe547da1e7240972a75fe2d8315fef7ac546d3ca93ec24b9dc92e52dc5c95e315cd24824eba78fa4eab22da1153cf5a5effb7291f412f6058067414014a4ae6abe1eedf992e7f1480d53c9842764932898922bcc4272bfcc49d3942e7766a9eaf8ec0692f666b)
(pk 9 26 0x6304f34949e95d5da70b6f7cd3ac0903be4dd3c523355ecdcc4ac2a7b9acd764204ede1dcdec625ee8e6fb4f31c39eff2e62a7e2a9a711d5cbe40bebf6e5cc5519be4a77279820a1343c635727412160953f7dcce2f614b9c2966f8a3fe1c52e6634721ca1b3af85a4385f0d37dc4f7845db9c391c78b0fd7a85c3546bf6c2fa4e93742af8a5cc8e7b59a50299d01b69674f7a90f76ae9fb4ee61347151bfcbe8910f05b167b826f78db0e9fa8cc541ae5dc9e0a6fb8bfea8d22d6f85acdea4e93877302c0ee2f6a323db5844ba511edae4f6890cef602062d611cb9a3dc3b8ac4525b09df55f2c11b5ef04bd40f18b0bad397d3b98a93742439c9e273f053f99f033e62e69ee4a630bb3576df72e727a84ab054f80b2ddca29013db8ac5cc4b760a7d3589d02d4f39c77909f47d02fec9654e504c84127292b040ccdb11eedc525b8a78897e60861ccd33f7675a03f98adaba54fa729df9a070574e094ff7c4def9ef9d14b9e127b96677934705b1cd3929fdfe2db8b9f4f4068a42ab08993edf189ee486b3b))))))
(br 106
(pk 9 29 0x1a57618275baf7babe92eb4dadfd32f89ff7ca5ab39463079a615fef2884054f0d94a4c259ce6f92cbcdfbb169b204d9af827b30e75db28f078024324e20cadb7fd42525d5bd9f29b3e2894df6309e66f87dab429cab153dd710bca068fe9087d4f7a80bd9539ed1c632a71f005fe43b269f1421e59ec0c31e99b239d7036cc69c53b292e67d93e46b691bbe727a7e018a4e5b33faec6929e2a7967d28bbadbd8c7e50b51d24978adf941acdb2af8ea39d675b8d0958fc51321e1212c6bd90acbcc3ad8c52093aa8425b4e728f61fff4900963ad885ed3d9979a9e43d3da3967c983f6742f816a50fbcb5b429c66cfe56c2475bd90b4f07ece918e511a634bcdb2719b0f884e7e52b6fc87dec732d14d9885f5096750489a9e72884cb94e14c93ca1f23904ea7114859dcf06839cc254f37c997675bdc78aed3a71bfcdc566df3593c138d4f4e6421f4dbcb2f8167118f9825ea0bdf4d884e6fff28addee6732a147c29b33ca9b697b0b5668f09f1117c826527b733ffd6224702576c6396cc5f363fd0e7713da5e269456b143995fd2ec84e647f2843665994897977ccce218d69c8de315b56b1394cbbfd7d505b66856ca481e7b71c279566ef)
(pk 9 33 0x493d9b45bbd8c40a9fa87981612c2469de4c395efae10b2ccd7f10fe50af1017aafa0b9ca25ee57953617257b193fdfc5a0b85817622493a782a53d78f61502df5669b05c728369d2a7bcdbdc7894399a94f60a9b7d7afbb0fe3fdfb54e6369cce7936b469b4afd78d3ff81a49fc0f52d847cadf55367d72e86735d855eae7cda9f1aa75ebba59760ada652f958eeba4efa221d694634279b4c1227a7e6d688bfb25f2a6ce71f272fa4d37a4dc3d3d84b0499409096729e5170aabe0a04d9f50ea80da634978241fcc88bcacb355fc9bbdc3fb7b8c1bce2297c62a102be97b858964fbdc4d9cfcd4b59f02a85e532c17aa9231ff24a1e909aa1cba303b992ef711028304eb1ee0dcd0d427557c070ebdc217d01a1c653f7f10d429f92e9273848c42a034f3480e6ca4bdc7bd5c232ac484b01493ac5aa125c561714b4af498d3cdc672a1c56978cb967f6110898a417d7084fa1d6b610ff754f14550d3abe29ca7d3bc14d2ca4a13444b1754dbdbd700f4e3fbab1152fd4297301446f4213c57dc04406d384bdc26cd1ca5b48a566497b1f)))
(br 100
(br 112
(pk 9 33 0x1954f00d5dfd33a342aa748692c9f5172ebb2accd678cec333ccf61d6c2e0766a55bb30c13254f078d78d18dcb8f89c440fc440f05a8d3d0aabf6055e956c10540f51a8dfbf71cf83dcb9fcfa05495fb359f8030b3fabe9c69c1487def5e02da46567deae5cfeeb4824f9f69d5da96ae20cfd7aa38b2fdfbc1969231b7a5b970f863ac74fcd49f678143adfa0b83ac475775231c6fd6599c9f444c68f51fbb4494f7682eeb73546d3976889d48ba7ac772ea302911333d0aae27504b48c4426357d853a52edd440a253b4e0f3505dd640f7f54f6b829cecf227894e8228773e169e96fea53c33fcfbe80569429f5ae2a948d569224842ff86cf0842dc48f21105633971553b160ab7f7fb0e1986948f895b9d3e807c4c6af85bad148dd79e87bdc7f7a9eb9e3fa840aa79fe4c1ec203e880f61a0aa16616b99efa26c14139aed3970ab0795e4acd7ebb719f25fcfc44a267a8fb4cd773040b9d288aa3eae65a2206eb46208f4e45aac970ba9e7d15c1e92729cfddafd97bcf49fb73abd4cd61dfa38913ee5c5539fbb59a7c2cf689510c7f7a291101e05908c4ed0aaa34538dd80f4125d44417f3569c452b682a7b0d2536c603fde106a2f5e6d68d196e7d8293cd3d7)
(br 121
(pk 8 27 0xd53f22827f56e52969569c7c9efa1518ae9e3225d20b7454b4fcd4ee5ac083f9e1086e0f285fc982e0ccd61a51bd5d930ba34eea27f7b5252a82694087283e6812070dd368d56df43e3ba9ffe1cbff2f3ff961cb85254f0651de92a72f9469cfffe72e91ca2b834cd2f46943fea79d64701bb00f12ecc34f3b254adaba34a1027d3fbe266e9c8ec225758ef3e2266b3c16e58ad77d712e5701493adc466ff79e3f908eebdff2b6764be4cd59fe0c032b6651848a2434f8713625f344608c09364dd3c980649cb4d969caff25e66e7bfceb012bcee2b8ba9e2b03bb12ad778af2f126c8a1206c56eb04e143)
(br 117
(br 158
(pk 3 2 0x3945eec87a3)
(pk 9 27 0x1110375a413f85cfb2bafd05e7e22284f95bd22264bf40d7a4f9053fa2445dc6d466a031d61e1b4963a8a911571ea750b8d6c311f6911e5afd1aa08367565422511fb25e5c0a0cdfb446f51606c1af5562ba34b69ffdc0aa1c9bbd4bc56077632e595cd7af2f74e262f7af0e58725c2e2d9377a365fb44a24cebcbf6f4ab5ee1f359a82aa5fdcbb52d7ed3e5d9a89ab84c6bfe642c6315d0ee7fd416dbf8ac23b8a8cbfd9efbab8d8d7613286cb658848950adb9fe5b01253959eea15edc5c60a1eccb721e210d825664af3e2a519e96efa492da7f25845fde49dac01b159eae679ef00fef1bebc54b7a206edd565bb54fcfe834e7eed624a555c03364ac2094ffad186b7a27f253949815effebe3cee3687a18d700ab6eadfbc55e51b3d6b304812d4b303719568660a7ec349f1cf812ff2a322b8300d24fbcfd9d2c25d4b15bcf7f8d9625b2542aa1ab836e7d5bd16eb4cab16ad5f25ce54ea6d26cc12ed51944bb59f49025258c0ee31545a7a494f8e57724a1a9610a515dfc3e6b3fcff4aa1cfb88c0786e5aba5e3226e30c81e79dd467282aade7a395fe2d57cfa4a329b4ed9864ae97254c6b3358ae7d071c7f5254222e0cabbab0804fe131145))
(pk 9 29 0xa068775c3b88ab79868ca861dd087c93dfe2d129c369e8ae591129718ace1a57218301d89c6323bd2d5e100ff68701c956c5aeb8d9257ebae35b051a0bf41c932bfb7a3b56cbd1f3ba9e26457f8b51cd58a24c53854b56f5184f481ea78c40c10d1477848f3a60a1c5a6312c90291e77195fa926118ce37becd28c85d0e0c173bbd34f5f3c310febc5bdecd1d16ebc0a250123b3c6dd77d29e25c119a50d2a7ea3843746ab692323b4389bf856e499c62af8234a025716834d80d16fafebae276e6ac51b8da6cd1ea79dc654449358b5fe07e9dd73fdeb09f44c2c431cf4f25cb5911e33fb8715ebd75d0e76a33b8c9f6ede533c8702afa35d74589d0608cfa7dac1503a12081c651676db9760b2ce85fa23e5b83cb784f06c43c1a2a18360b9b33deb33c4543a32353a0b2229bb728ebe637f2dc06150584b43947fc65173a1705c6d423fd376e7586d0efe61c2780c09eb18346037ca4681e58a29167ac0a759f24760ec7c9f1))))
(br 192
(pk 0 0 0x0)
(br 84
(br 220
(br 158
(pk 4 11 0x2edc4df2958b0d2494e5cdc67dc1eb3)
(br 96
(pk 8 29 0x3195c7e6c3fa728f86e8a297f027ee3ff2c0f0cd3d443e6be5087cbf81cab53d5f06128306de53f81e92afa290696b115f479514241ac94e89e4b943e29af322209d519588192a48841b291fcdf207dee97d0f4eae345351ca3e4b911d250f97083f8626e9e228f837cc97794993a053fb981e1b1ffc5794634ac3bb184d4731156c33fe0dab30d3cc2691b0aa1c89ed12f14d5ed7f799cdd41272fcb13b31cffcb5bca262108a73ab84e766e5ac7350fb9c061e506979884291f53c6b3f8b44d76c3bd0be7967f514bc56ff0ce9185c832881acd4f955e875bdbb7940901f834404494bdb34be6bcc977b18cf6bb5fa29252278b542f28d6cdccb3bd021f74a77b334931091452a1794fe7d0b)
(br 88
(pk 5 15 0xe5cb6f3fa8764d9cd4530692e9eb9beea78157a8d)
(br 216
(pk 8 30 0x142d2e42906c379566397b66aecd4351345512511708e5eda5e5d96f8f8d4f6cd0b34a7c758d2f91a8290c0f2ad5c0ce3b5369562b8499db24107c1cad83cad933d70c5781f095772f14066f85e11be06ae94df4b81607394be4dabf655d10a43297bd1cbb97a57e66faf40c8b24d2df7898d11455ab376ea51032bcee67395cc977b1a95c0ed5abe8d049d41fd24b9deccbb05d3c6d15e250701ddc6415bf64b8fb8e0ab3815691f2919dd407cd4f1b888c5369ec16328d6907da97c90cab03efd)
(pk 9 32 0xe303806fea2d5809493bfeb13fac351263f825259d433363fe11d67475ff24bc91f0f4d232a143d15dfc9b904627e500ef214ee5a8b919193c79578645342feade7525ce7795ff3dc76898ea64e503b0b8c3fca84e68dbdc99c06ae32795080e0427fe4f80d5e4bbda2af47dcc0f2086407a5c68f33ac471206c0772ae9ee397b1cba82a63a11d64a284f98ce5c6268a4bb4bfa89a40ef44a3c9ee4fe155725d9afa4f58340a0307a22da0359f0ab1a02925f633a82584f6d27fa54bc0e03670532afe43d891e4c8727e8f149394f79455c9588a96773f9fd7289e6a2af47c0f46acd4f0b0171e729dd862605e149691caf63da895ee4d9ebc0af8bc9ece539697f02ecc3cf5b7a3c83c7fe6195175ebde58fe7b3bc685e8f9c80abef2b8b351e3659ce8323ef6e67f086d28feb58ce7d7a7ba34a145067e45083b1da9674fbf606cafd9b966b7edd7af936475aa7a7c6d56369dc927ec03a2b90d4ea8b111d511e5ca125da46b4f76c8aa6cb89b2e5114f701efd9ab49b7d47b354a2b958eb4ade8ebef334f68883c4c7d925dc6bf544d49f4454fe7765ea8511df)))))
(br 188
(br 112
(pk 8 28 0x323c3556ca51ad2d507f720d5175e0569c290fa55a74454f195166afd0b1ae2657c12951ae69d54392e95499068fe020c940a92f9af77f87d3a72ebdc020a1f3562241a157eb4b3995e32bdc247fc256f33b4c9c3156c31db3a8b0173789cd21dcec4356b6ab45b91fc0fd2c5aa7abcd5447fe5d08815c358689b33855bff3713e51130ce709cd940a7519071440e6c620243d2da51123eb67f03a9e09012fea1e81f8a9f2a611705c99fe642d14e7d4fe9505808a4aff178a4acd18815cda4d2dabf4d331c8880a47a5f11d5274538c5bf4dad27771bd65ee86229d649fed28febcdac88c68456bd8e444d77d0fa88a28f8fe0527cfb3eac78bbb)
(br 90
(pk 5 13 0xfff7a272397761acc1b063fa738ff8a3aa8dfa04bd9f54f73036420f)
(br 104
(pk 9 30 0x28a0280c1294655b4512c476406fee3e639ec983a71fefd36894841c7cbb3cc9a7469452bc2ce67f9b01edbd6b4dab6d28f04a482a0c88f3e7df34391ead96bfe9fd3a322108a9b43d9515931b1628b5f088dd859ce3e2d01c4cf5b968446d4a8f71abe3f8f82c0b9d691cdeb0e6a7ac424a0d24a4446ec1b9784b43b8d42d28f3fa755b23c2c563998a95c607833994abffe39b9f1979418d6795cec4867d13148ac5a9d3f8563f8407bcaa262817d36bf4dad387f0c9b17736fe9f2028e11454122d93e92433eb8d0e47a783f9328a556cff928a078427ac4a6512e14eac442afbfd15249204646caf886ec4aaf580b966503c94c1470cb4a269d495d99465808b8d113520e90c504a1de2a4b0224f581eff19455d905c69d7d36f438246d5ab30d73e608efa4fb1f06c1f45718c8cb470fb1b7fa1c4c9f1920b8f480e22844d5253ddb402244c4b2515fe88e9dc84449b479555b0f98a0c6b1690cfa0dc935059b5a7b3)
(br 102
(pk 9 23 0x8e23c44fb4581c1a08905c60a4fa0d76af72693fa631b3c9a4c9a5ec6d4a0ddd9f458f116bc47fcaa7d33a4a1ecc7f265de687106e349598c89ff9ece2e73eb04d27b0cd2c16262551b579c9e306c7ebc979ec978301eec8346b3653e60894f4431ac74aeddc39473966939658d8e70113199416128ddd872ebcf27d6d38906c2383d2633282d77f75105f388d472ee4116c23d29265058e5ed459a2657dfa28e18b48f26d27b58aed2487ff12b191de51ab09295b5893a5209a1054981506f53525608bb488be89bb1d2e451e264f0181c64ce032942a4b49470ac4ff617ddcb0385d76b14be3ded0b3fc4c066aebc2d84634a50969daf2911c34930c5544bdeeded57d147baf35193d3a0b16d5b5d95e2d7fa1c2e87a26c304bcaee163b5064ad14bc0bb118c1c757701dc824d5931cb65869226fec39a8a52c613e81195d99cff7b24f1dac83437c46aee66c923acc048970a4b566a8a87a7d4e904af71b927c4bc6b2a7b450870c997656c5)
(pk 8 25 0x69153e8d5a4f6d5b8c567ec0f04a49ce268705d0ca7bf9842c8a53e5452bb30a2256c6c04a79ce4cf56f909d9f1f536ea13091f53675ac5240567c7b845a7ad661079e4fbb06d8cd54ae473963e150986a492e183625ff091e116b4e091b9558976f59f06e1c43aadfcc2b5b1122adcea1036ab8b30a6c6b0222fc1aa79319498240e6d67d88956f496acb5ac429d4244f0b5a702c20a22a49ab266341a048981a480b4b08f709b506ffa3fa2c05a7a4a849f0a906accff889cac735227be84a3e755e2a5516ad98ceb02acf9ec4d0e027f07f3009d23fcab4e31d89d6968db764dbd87b7fad8ab75f30e62eff1fd25ff2a8afd6794eac715b8c658a45b0835efe5)))))
(br 171
(pk 0 0 0x0)
(br 212
(br 96
(pk 8 21 0x7311795b7b9710c45cd08eb17014daf743d1fceb7325c5aa1a7872c5908059b6329ed525ff4501295a24eae343b4e8fbd182fa4457bb6f72f0445122517eb8c421c09eb57cfead9f79bae2922a6c9b5e9f7557b8964f9bff01486ec1187ba75fe2b4389af7458ca6cfb6653c2c3fb90c9ab194252e5d7a628ac45a222e195ef28982c7c9b048e573ff01438052e2b2f6ece54f222fa2ad3de0893d6a43d15a9fa77b)
(pk 9 27 0x30dc700b94dbca57ebfd5ebb43b48fe4af552d84eae5256605dddedcb84442a92da58dcb8ff4b4f5141bb1431f12545f5fb1686e1692c2445ee3c2ef64ee6dee59a7915ec67d6ad246c96cf33d6127d17af182fb689399ec66a7a269d0caedeefd9963f9df4e251361a2799baa2934f139aed0f4ea7bf2f5e03cee168897eccb1f30dcc8688bc4a1e9e4974e9d4c52bc56b112a8883d7bdd9c416523345c95bb7bfbacef44aa49cbbef7b95e9ee41a8a60af4451b88af607814be44a77369c03c2efd41134eab02eccfb58f4451fbc6816431680b0d8452dc4abebba79110af17f289703b294f7a5de50aa1eeda76892237a8d222457f7f79888bfbb84bbca7fe744a12f48afea5a22429b1b792e55a8a6cea4bcca47f4d81d62023e948589b450f52145256ac164bbf931b7af52f194db56034f2fed1222b147cc324f3c269c4d269e6c9447d7a92d2759d2eca15138ca7933f9241c9765144a0a03e22e4bdb331))
(pk 8 26 0x223f73a9d6b33eaaf9b082c4d3dd16bdc56c0e14ddc447b61ad938c257b8eb04e6926c70a5b5e5bd17aabbf42f6228ed488af452cd35db26a373ec72e6a7e9c3515ebc5ef32f61de511d9586c21b8041e2db9626e2cd39eb94f38803111b0ee97c44e54a0bdfa19ebce6579ca0bdea8fbc4a5a23bea9e6b76c26203cfb1a396e7c662f9f9bb3285c0b28ddb0db79d4a2563ac5cf9949fe5cfb3502f98aebd7e8f8193bddc447f1f458c6d488e9c0ae351315a257eef8ca0afddd7baeb34d86e8d22262e61082d1c3e4336b8e96054e6ee2e0b58845f17e6fb9ec161f6fb0c5311395991ec65df19a9cad3e9)))))
(br 188
(br 44
(pk 8 36 0x3967906913d17d447ec0d66e65ade53ebd59ac311020b9133ef3ecf5166b0c447da719f11a77aa19f1557e9edda8b1cf90f8d59f45f3cbb622b31357c977a8557335daa764575a7b4280982bf4d585a7458b4fb53985ccf69d011320b55167c863893c87a89ec93c21e90b3d862dbdf0c44778730d0142217bcdc455f25c045ac27b3c9149f4226a761db047cbfb1da86261dc69111de9de5397e652e2d1c8d197113111147b08c45f2d43eed66a963b51431d0a7dd908eed05)
(br 60
(br 96
(pk 9 31 0x30aa7308b3fccf6bb4334bb9cecc433da52220ce75b511b2cc439b3da5c7fa1bac41ba730d0936c622f33ae6cf62b0b81e0b319dcc28f1179d3c0d62bb6184c27e2887fc3de192614a3549a4a1dcf3cc2fa0a39c8890a8a2780ad4049331cf711121a29660c0f05a3c269b0325ded44c77b81f7981e7ca1982fec9442a9c4dfc870599673984865ac946d1a624448a413157ebaf27cee7f513543a7ba48f80649a79371e673ac6253cc9fcc613e68a3b95b0667193fa2260b69840f9603eecaded407ad6308296b03cd5b5a34fa1628b36324d833f88afa59f4a3631822a554e266501e11ee835cb8c47c2113a0c8b42c210ca812ee327dd253c0dcc3ef61c776e5b4a3dfd15a551a31ff29f1135730f72d6d5131f70862fed39ed3dc314ae7721a67bb9b558622453b12a25c5d14f6774975a2b035880a6232bb10bfceb319f57b8ec3fe5)
(br 228
(pk 8 31 0x1fce78e7834a8c9ee588b0e046da163252d8a4124abc7f2605efa350f27ca5861d2bb22b88d89a3c7d31acd820d9920b6b7faf1f18abe408d0f1fe5c60f1816920a02d8c1e02aacbb25616ad4f3b9fcca0b0a8e43e9b4aa119df49a62f9ae3226436f98a62390553103d1a84486053eec8a9d8d84f67f4690f4e2282bcfdb087c8b89034a4d9fb43ef8f2851b45a59cbf2c7f6b8542a8d675209f64fa362c00acfdf7d4518b51870f6fa9e56e5e265f24fa346275888cf38d28da5e8d2224d4c138f64d71327bb97328441fdf133bb2b6523205cbc60b28ad908d5a4fd8556ad258418c36335917e5539bf586d143ac3e3e2231b141b28d3fe1c3cf2411acab61306220f1a95716251280f3c4ba4a9eb69d468d81ef2b7cd4c42ad7c98d11428c51ba73b)
(pk 9 29 0x392ad28987b9cf3c21c2659b78315cc1b921a2b8c03dcdb4abd23987254e4e7a4981f724b76a2361143b8d8578d8371b961bca1f314f751d90586d218df118b9a32d8c31b6be83af4acd25c07aad441514fe793ec9fdf157aa04c1423458b0da621f8d2c51aa7b97037a98a11b8b98cf451484724058b6a9fd440563d3818f2fea4f95efc8af35a9e065597cc44513960caf888b68228f18ff58c7eafcafd19f0494f8c51577639c49ae260b3046da4c6fcafd7eb6d3edd798a078796d75e0798ad59ce7f25d85c4be5368d447546bc5885679c862954f1b1ac31b3289daca31a60836c341b5ac89ed9314c6e23166d16ab398c7ca3d40ceebe563baf2ad0acf36a354417a76f9d9112bd1ee6a797c89f28aecbba7b495e55c4488b290a0f5fa760552c4446d4f612bd1e9b13795be1f3680f0b1ac0a2bd94c46d44417c0f8df5e8b0ab3bd3876c5411a62d11222c6d4439c98a87a8a9e55a74678fa9e324dcc6d16d3a34d40f52c0a437b)))
(br 109
(pk 7 40 0x6d1dd797c81ea9d08a223e4a7adfd7f994af47bcaa7911e6e24b80f3c0f2919f4a59aafa09faa9d0aa2388ea78a622e2835cf9d66bb640a8b019088ed5a706c1b6972621ca3b4b3d4f7b0651d4f2623862359cef2c45a70289d10946daa01852223e8b351ce9cec267b0b21ea7a186a1f8b0aa31df)
(br 154
(pk 7 22 0x1cb1cdb4cba422237cdb26bdda2c053f347a381d9e2769ef29305ddcc665730db968eafa5e188b88e93c0929618f79eaf45365a8f6772bf4e5df3e7d9f78559b8b34fb8fea4607855357bcda889951463be71355c8620147717f516b367a14fbe618b286392af66a888f7a76698fad)
(br 96
(pk 7 26 0x15b1fc1b31564f59f34818892e84f3a89f304f57cabdc4220d1898dcc12a78e7777d34dd92787b96642a218830ea09a46f65aca78e77d8f009b5a531873a9e7ec06f71b3493723f8996b794889880af710eac0c6a788b539c5b4e7fcf70777d3ab954e63458f972e155ee12b9889ceff13516ac7d6a3e1aa1f3db3c0f04480ef76ac4d4f5118c45a73b)
(pk 9 28 0x558b6e61545369f64f86dfa5ed5fa62c9657bde4f88bab69d1116dc9e2bf9edaa63005318c40e444a9ee6bb4569f7c1f07e3c62d381c5466f5a5b27ce2360d91f1606d39a5287d766592c01103cd22a094445b12bfb4e63eb5c80a889c62c42f2acc05cd38a3d9a216327c2c72f7f737c368f177be7f8b6080f0f9111b873ad1a66c424a75a428f8d81ee4730e31a2f7cac9e2101313b222df108c4be445858c415a9a702d151122267b935cf6bdc7c6203c6f9f11125313f898e0916cda118543efc95e6262a298d160b3db3508b55f4ff0f90a76b3e090eca4a7b28760f697334e1f7f3d9312e7f5d9b51143d3d58e6d61cd09be974580b99d70a6cac74d9fc13d7a1106dbfd687c83c7f55b4e6a1ae927dcda7053ed2303ee536ad8633a3c572846be3b82c98c68a0d83c720a06c3ecf727f69c01135c9757cd44dbfc6d42fe82abf92e42b9c888596ca29f33c0e8b076427f4db89369c543b4da2c4b9371098fa8d9fdc88845cf1540f096adf5a099da9eb305848628b0298d37cc85f283ef63943e6a4f))))))
(pk 8 25 0x194076192e1cedecaf6a1c9f0bb96ee3da1a487eca488911794daeba6cec72bda1c86731e3bb970f1d78c72d1588268892f7290c9f47911176543abec367a892b8e9e0eb11d575dcb64970aabe6bb8b0ced7a17097fdebe7de97be4440e25d6226aebd0ebf4ed4b1f3e8754bcec6c3f7e525ef67dd4415bf5294f07d36ea4a7b25c62c30bbca8e4da3c95d785c1bbdcdbb02a69cf923b4cdfd422651684cf6e509d3cee1a9db4fbe710b9d544f6a79877cdf57c4c959e5214b8f1852cf53ce53b853463ccfcd889bf620f88ef60ba4884ed66cd3349911df58a969f1f59fdc472d169870b))))))))
(br 192
(br 116
(br 119
(br 124
(pk 8 25 0x6a06e72a292a546181d0e4fa295e8a5f3b51a6dcfc566ac5e4703c98188a22d13bb0d5f0ac7b91de0d22ffa76b8244f36b05e1222eaa79159acfcd703f0865f49b16bfc9d45a2ef84c4217a4b827d25031368f857622ef8e84a8a76931d1d767d2bd1a07a8b690fa52a074d9cefe8dc3e76c9f4be49eeb4cb3b5be2b3e92a0aa895f552084c5ebf585aa7e30917647426dac0f23bf9174b)
(br 112
(pk 8 28 0x153953abb6c64e52aa83a77bc8f6bbfca2af11ba71d33708292794f97c8d2ab9ac115846b5e48cc10ea63996db6a35cf92278d7e0872aeda48afe8b4feafa74f2d70e8dc34d8a53bb08cf86e32f781c32ae0f52c0734e97ae1285758e9e366d24da3e40f227a9669ebaec32af39584fe33eed00fd732aec0cc695511f2e0b6c3a056d600ed2e50ca2818ac2f235aeade3ff3490220b4ee6321273ad8d719f4f5f072e9c0abc04d7f080eee2c8b610bc64567d9d78d7d)
(br 88
(pk 9 29 0xe58bc5198e1548a6773e33a71580ba46b80a25d38c811cb164c79e838af7d1fcfb2f9a7feb82395450ec32d69d69229083aec9868b589dd28cf817c259ebd3a962d36825d74fc8a73ed8944a042581d866dd6d764aff4020515b6c8a87739a73fc92896c961a993979a2db8e66b39f729d3a7d68f496192bf9ab739ec4ba4f5ab6bb43a8a09240421bb7f45a73d7cd936d0f0736b27ab1052bcfe46cfcd2b1411063c457d9b12b9606871904b0c2580b5f26d76af169a78b10f322d1c3636689f425b340c8a7da57fc6922c0aa2e6f799d151a0796b0ebc5102308a5d3931d8a3eb1282b04729abc572c728aa8d3053d0e92bc88bd3cbefc88b1e6d0124a3ca04567dcc25eac2f8b9f9a70cb4f168269fae6d8d8d3b945617b4b5cdb0ce071592e947828b437361a9a5dd14fb34e0e9b1ec25fd7bc8b69096099552c45828ea5f208663436ebbf2179093)
(pk 8 29 0x9b41a1ce76edb484b7faec8ae6ad9a4457295dccff1d01eb584b273d12c226133ee093d7d09cbe69fae36584126d67ddb7f34e8e0434c9a5cafccf70865f4e7730c8d99d771610445f3f6b81eb097b6f6e73d0d916e706ffcd4d70235d8d9619603ed829a49b0a918cfb2d1eb6c0e7693e15bc8d8fb0890e0f1ae1b630140536ff130dec88476d1e8999686b823b4076bb552c3598e6f98d27aaab493e8446b47aa59e486aecd5b409bb495e7ae11a844575572e07a960e769b665f5dc197c4fe8865dc56af3ae7769411e476f5db6a29e857eb4ed056c81ee0cf701b98e4fa8828c56abf5cba96435089e4828f0f))))
(br 105
(br 143
(pk 8 18 0x266178b2960e570bcda3946d7a096c8022f9b1b22f2cc6d141de2f6bca97b445568936c339766649f30dcd36332a55bdf2899caff705e51728389f3962a87952cdcb1708ace120a3eb2542e72829e4d7014a329582bd4514e528b28effe8a86e3942c33edbd8af3d0673f1af31527782953b2048dcd71259f0c65e13da057ae65b254921336266ee72994facc83772c4ae58cc32ae213948af3a7)
(br 135
(pk 8 25 0x72c8af6bc525d596b39ceaa21ed72cc80a8839ce5b3534e2a0aa8b3ab632a88f2d57a1b950f344ca1b0b6ae1d20c934ffe6d99416d49901495eb986c8f851e1ad84366d4fdef0e8c9f65486e470aaf28f2a5b2ae2dbc50efa901c2acae66a54d1117c55ee9c790a9bfccce276c87634e75b178274546a7cc2f958928a0bf99dc2451e59b5a7257b5ef6de7f0a93e6ff3357f8b93f0db64d769c4ff313e1b412aa454685e171b8ca095165380ece6538b83a2f3fd041dad8db4b2b96c73e59f0519457346a960793e9)
(br 95
(pk 7 29 0x1e43bff5ab00a48cfe9b5c68f97f4164ba1102db5fbaf52f22101fbe011287cd4ade916bdc2339ab7b090acf6db250ba88654be9deb0744be9db633bd99bd70582e125b22ecc1ba287710c5928946ea2845be4e251b72a6dfe92c9f71)
(br 115
(pk 8 31 0x27a5ef8bc5b96e5d0f08c9f0cbcbdf3f34b527f552a5d71d255b4d2ee4adee5739654baebdd0f369a9f675dae5099d254ab9cb771085f1a1f60e873b846f7beef69ab96aa8744257d3a880a0c82a3cd42f0a9b59e4fea237450d30e799534a3464fb2bceed4aea59fe3a328cdd7d91ef3570e37510be6d8412ec8ba5f4fc42879a516fc773fb1b99dd70906e03d10b88de5a6676e9cee46bed7b81e06e427703acf9cb229cb17f28cc5933197e51eff3ba89f65b1f699e924a35cbbf1e49990f5c7b690934c38a110a362cc10dd2a555aef146a3d6b891558b31203bbbfc141d6d622849160f19e9669ebefb948b4d9ca8e0ba89d732e9190a82ef21e67e05728ea8e411b)
(pk 9 32 0x7691e550e07a34da6a7fde95cf216c8d72d33450aa371cb457a474d897fc72cf4e2641ba5c67eb93d572a70811caff51116f73fbbc24cabaf9a9b717bd5b7fa67be08cffa2dbd36673fc3e9c7bd94ef510da7e6a8759a08370cf25ed59b0a045155b3edc464242d79ad5b082d360978af28bcd392a1d7a3d88afed978abd0592ea14e8b581fe559b958536ff0db5c22ca938326b36baec2f958025ff4edbc940a41adf16d0e6d60435859a89d66178e9a74a9a74a8175cca4f95c2f15a3c826dc946df82bcd7f61543825e5250bddc13f411d02bfaebacd45cac2954868e5033bed3343a7e4362c9759b9409f595d874e6d1eddc0e4f8164a956dbae2b03a4a35aa3c6a0b322717396094cd258ca0e8785eeba74ee6a2b1ecea92473ec4273a5f951919e6c75250b9dc564fa6c7aded9fff90f5b21c9c33c5bec3a433)))))
(br 112
(br 117
(pk 8 27 0x3251455ec6994d74e99dc7194ca3c87956dbfcd3a2b9443b6f169b58103d7b5b114e5194aa960c06ed3e84ba55ef43b962c338cb56e5090f588aca875133ab60542574904a6c0d84ed179c74685a1232074a8b97ad3a2c129b77019588a33289847da8b2a6dcbd39463c72b55ee75e176b9dc2f194662b1a70747a0b06255cbfe05cfc6a4e1e2b940a6d25b0bfd1ea24fdda458bcfa2d45b105e3203d7a8d2b6ef35f4e56ef72b9da496073e8fd89d7b86e7f16abe8a1995c313ddbcfa4f9dc0e879aa4b328ad5b4da7fd71ed1727f452fa85f3c9b405064ffae27bb)
(pk 9 27 0x5b94d38b874a7833b85e53cc95c56199b68a7d71c202c972ac49f555d736ab786e9fa1cae9b493b85e45158489f353e9478a67a4b138fc7fd5b4a80a95bb4684ba534ac487b76a35f12bfa0c6ba280db58d37a675da7e1b9f4e5078feaece543d075234aa1d1b1621ecd8288d7280fd2f148ba934bd6926d396d432f17fa3955e72e89a6ec8b7f5528a0295f0e689eb80a0ceb9a73202a292e192d80ece22835d916e56ba6c951ca0f22bae1246b4bfce2ca571940ad28a4dbbab632a79a6ecbda30f4086ad7036917b5f4b916820519f3115164e13fa92f68e9d1e0956c328f58e80f3eddf4ef6afd2ba97a4dac6bc69f4d37b8946669db4d2d403e9cd4193d5784b7a9f153d1155d894e3fea91095e153a5db190eaf735dfee0e100bbc37169fc2dd7d146bb0938a9bd31ab675fb6928d2355b0cd044e6d67d5d915e70c05691a4d73bd2a95470c370d3e951c32bd2a05bd36b3e82464617f9f4d7054be273bd044318255277a58f4f21b8b4fe8a3085d7cd3d7458ac0972a1d368d9d))
(pk 9 28 0x9524b72b4803a72ce542c6b9caf61987b0bbb00f944734e174f3493817abf98728bd041d0b80eb314516542f422579459417c5936ce328185e57874e54237af685cda0a0bde4b10e57f4db8e06bf61cd30d7c84437c309b67cd778650267b3014c3d96171ff30e9e7125f99cdfd2ffca4b85d856672b8a9e33136ef71c77ed80b5254f943361b992ec331f4e11414dae295bb2880f640ee3abe8d52c3a17b99f406e55d8ce2e6d27011b948fa7713ed8536bf732bbf287a3c4ea78ce2f092ecbd339b414ac673ada20b7a274918acdac2e22b52ba34a92ec548299f779771a02fa08e9f413a2905869774b07467d2adb517055533527bfc6c5d894d4082a2ea7008754b6186d7a7da4606d527d455f91d1a35a9e639522551454aaed4f263ffabe02bd5f86f646a07338ac0d4b5e90d878bd22a895c12f78299d768d1772a170e994ce5704abd48d246da0ad46aaf699482879b4d67e5ea2cd945792efae9f0746a82599cb7a9fbae7fa29532a1068ce82fa4755e9ed2a170ddd7470fed2672b91cd69152b3de2cd2db0911caf2b3fc18d21bc5805ca45e6a6d7e3da38b467ff53c47a2496333b74e15e8bcd78a238304b993c3c9))))
(br 166
(br 124
(br 182
(pk 9 31 0x3fcea18898fe315f91dbe3dd6ffde5669b3cdca496999a9ddcfabecd7f48e57b3ce2bac72c780c545a0970b34db7b3adca679883a7b3ad24d6e21bfaa3172f30707507c433ccf6cdbb07c705ca7173caf2389bc9cc5b363c847076789a1dc7193b885cdd59adf35c4776877751ad1ebb5081cd71b94336e472ca97e0b21bca92af91cff726a9ad36e7cd70ddbe77b18e7dddcb93e1181a6cea956511e0ded188aaed89b08c4673dccaf4e99ecafc817edb0bc97fbe734706b73bf6339b5c0b5f9abcdb5803eaddb3c0c62c25a778d3b6bf7336d8c62fcb0bfaac9dffe71df70bcd73a9c55d8b6822fcb7c62e4fb818eb9f571852e0ff0f03aef6ccb7e46107470cabc0be6dc1111ffd5dccd96307d43be1d07e6cefc301c9778a6afe8b6115098d5f39c623d693c976cd52bdf9b6b59ab9b087e9e27288d7b9ae6a8f913ccfe08c64297c1d1b9b3cc13dbc33bca40957b6538f9d593db24e6aa55f71148e67472ff3159f0cc4aed31895d56c9dc299d3ddf8ffc2bf57ce4eb31a6c95528e12a3f335cefb3)
(br 206
(pk 8 21 0x21e7b0f4bbb3df7555fd82c18ca123bdd80c5566190aaec0c1c52250c49db33d9cebb6fbb807d212e435ba40f2415564130e1dcf647193c1695453a576062efbe0c871488cdfbf0fbf2ae5db8e69654f864f1660e4cccae3ab29f3be9169cde53d82eed0eea066666761e91d418ee2afea1da8ae795cd87a45209039ff9e151bf3acd5d81db2e49db32bcf3620a99aca154ae49629ad36ab267ce8cf9d066903e1926c4e70e9b30dbe2d849be153249290c4121f6acf6e1a6cbf98dc81204d64522d025bf86f22f)
(br 230
(br 62
(pk 8 26 0x1b62906e3a986252de9db06e429b72bf548651ff9ee53f82587a53e328cc18b95e47281cae8f3eb71d9e2a39734db6186fc10a4cdb13286efc8551ca2ae7d770e6a0afb7e96688566acb821bb9f21a870aabf6704d59599d5cbb863849716cd40e9239e21b9a5edab7f4797293735f84c2d36f28ae2101ef39a49e08bc0cdab7f524973d360b5d8a62cdb394db82a93543b987bdb717fa6687029c931ffb7a4725ac2a678b10ca87f6939db3b9d4f6699505aedcc7386f2b8221326d81e0c472a54ded896ccc2eb7225768635259f0472f63f8dccfe667ff865b98f47b73e1618a6ce61d7e0c39d2c361036787ad2bf58c4ab69543b56a17dc70bc0e4b8254df8944b4e82f13cd3826442391bea9fe51cd34b94e90e4fdf97f368b63)
(pk 9 25 0x33e74b3c3b61cb3f0a3943244706399b00f4739e66f9b70ed3fe09c58dcdbcaefe32c8e8b6321143bbc6dea9cb9b821b9fca96350b6b188c2329201e4dfd37b6ff0999f851dc121cee2a6d929fdfebb19e266b18db2669b31fc0fc26309f136ffcb592a9536e423bcb50c60f45a6c9b0b16bfc6732396abf5def80e0b33ffdc169239aa2d8536bf0612ed9ab47599eb56c25bfa062dea931a9c1fdcb9492530bf996133903deb36b0cd1e3906f297f0f5396b4da384a7e09a826bfa9dabbe1b9de89e1898cef36b2545b5c9f308c243eaab833bc4d2a6a266e4656257846ac9959c7289e136ba7e3935afc774fb5416ff5fef98d5f031d53e877956613290c6a586134707bb7f9985fe2849eabd8dbcf4ab0dcced57cc613477f9dc3718b91de18efb5c776ba48f353952a26676f8a924874b9e5dbdbe26198152677e184f3c25d1f980bdf3bd8c9504bd99e6fd8819ca313d9cbb8bc147241a634c708ea9844c3155f74960adf0c7bed70dcdf1ad0d27c41aef5fd1))
(br 242
(pk 9 28 0x61bc84665734f45273e2a72afcef0984dc4279e397344613211cb84d6b960df0c7f82bbc759e82f734419f0f72f20c1de72bf33ebdc42395b7a3d77ca1e4a9e8c7640e88034ae4120b5f95e119de213efc73685eae71f3ca33f1e596c42556787c191f44e7d3a0b315f70aaec46ae3cb6b6f01cf53f0aa729d781b8ebb396fddf00a9ad1e9ed1929544aaea3ab29de92d3d392651df36baf43461a2c33d67782d76673a819924944bf87c791e95dbcf614b8a75e3324dfabb71cdbd9c2311dca77c38c22cfda0c2f77c863a7a359deae62bf2bf4a30f4fc8683895cf05d891fbe7525329f58175933bee06998d6aec37eb3af0dbf71ae4b4cc4a233af272a8b1578f458c3df747ab30bcca7536b0e88946b08e6395f3e4cf073dbb7a7e157483280239e065cfd9d5dbcc6c358afc3df4ab21521ece473bd6627a2f06df4f872a2d62cf61e90486edf3bc8ee7d7e8c819e781925e1a1e72b6f17fa41cc38f46509ebcb3e39167f3e465873eece434c53c95e1543)
(br 178
(pk 7 26 0x1527da5cb0dd7ebe76586dbd1e951f207de58a6513fa255381e757ddc75fa0479e1caca292b82a1e02ede3cc782b2a0a89f0bb105732785f94b1e389573c86b936fe588683cace19acdb6d4fc0edf)
(pk 9 29 0x1913060d6ad25e47c62d12e38ae6b17b9f7eb03317a1c2556b09b917bf99e521cab8331acb643d3d795279e6479d7a1a512e2b22f18edebb5884c66e650e6929a5953e15c9585a49f4da876dc147afd6d126a4315cc419a58c73e0c6bb30170e5493bf03147c7a18fd7bc49a435bb8ee9f23d9530d0d7c86b7503439b782f8f05e7707438bff6836ac3cdbded2590f2a431910be99af90c86385e970ac8277faaaee3835c9687ce85b4bbdabe58a3ba7e7a75e1192fe42bc97f713d3933d0cee3906637dc2a6286fd7f3e75e770a8aa0ca3c9f3eb129f4e8910e08d7cb44857af27c2f9ebc1d988f72faf73e77bf218e87855b6ce35a9eab2150bdcf90da8844ee5bd7b9aeeb552a5398ddf218e8f5f95fbee2f921bbc8e9e82f82843c3e72430d766a103e35b9731b86b3162b9f319de475f2757dda40befd67c966061e52e29394381cef2398c5e4f9d50d0ea92c235eec4f7b40e6b195640be9531486831358a52a628bc2a34bbd0cebe1cebefd76077e8bdc7ad3b166b81ea95f8959a267d6167718afcb39cb0615ebd760719df3da771900457ea3d767d6e392a230c77dcce0b782f894fcf823fc9a93e75ed2b156464a9d0dcfbf2bf4d49f0de3d0aad12da2fd5292f4994b33121b3f))))))
(br 108
(br 102
(pk 5 20 0x97c0452afa668f7f4fe16636db340caf115dbfc95c5b2927b)
(br 154
(pk 8 22 0x3fd3d66e218f30665253cd5b39502744b6f223cb93eb14f54f3fb7d2a3bece22e5d6229328c8391121eb375e4fbd5cb839950ed38303ba7034114aa3d2f9bf4ff01ecc7be6876fe91dd53b39cdb68e36decfadbd62df2573488f32749524a488dd90f47570ee4b3ac2927f03802957d034389b973576decb3132901ef911e6478448231175afa53e745794bfc76b305c16ab971eea7548edcd59b892fb35622d016f95bf98a5feb372e60aa770552e35b222c34cd277b90e4d87419cac25dd4ac4123dca8c4573bb4a1e61a7be66daa79719da788af293343a7bd3b6b1ec77d39cb71396f6f6a1d9adf92cd3b7ef73055bc0f01a9e0e0327498c55342693dc7a0381992747ba7b35c5cc5295578ae8e73bb05)
(pk 9 27 0x10ed2cd7359994cef5617d0faaa88cfbd9fd3a579da1fc8585f55f0cc2dcd7ab9f6f8a5ce226091137df78213d4ac45761d214701e8791def73617d8cef1aa67c3a77b7f9739f01716d615b88ea98d868f543d8ae7cae27e5b27f7c0def37cb10b69513d85aa2e51cb4f02dcb2bd9b9953b551cd25271bb9e818eb3a259e91333874ca62bde39c5e4e94b98eb0133a7e17b9bd93d27a42657bcce179ab3f305c14739bbc38b3699ea7e1181d36e2e6f68a4b347192b9ac14439ca07733bd62bba2df0bc5524ff5984d665258acdb78a5ca77054ca729dcce0559a541c6ad4e094719b27090e0c54e8f4f1eb243a155420511c9f30e58708c9467a781cee0106f627ae7d84055ee292ccd27bfa702959aec422bf37d3b6223b5986982262cc98280e490b32aecfee22320509818ca23cc7392444a5ef25f82f6a9eff3b9c10c8d617663faf5aeccec206217b4eeff53cdbec4b60fb3a167710aedfeb3872cc1692e5d91664efd04ca42935b493d15e5433193fd2bfad38b4ee60b64ce4dd8d997eb9423d9e153ea731)))
(br 100
(br 154
(pk 9 27 0x3e19374f1fdc23366bb2cdcfe780ffc4d8313bf452312fddf2cf8ac4df7135c36ca4453d73f0e1ac67c3a87b7d7e8c48ed4a9198b30d0e651882797023c33ba2c61c448e579d6f2a089ec62e5cc575ee28bbb32a1de2533588a55c7b3df9a471343beee2cf050f6e5b6b03bee35e69f4268684fca0649c30ca1f664fd4ffe8a46267acf89c58e221ad94f7a7e4721a070e53dabaf27d1605950c4e219899cae3e7887adf6225c3149c7fc25f3cae6bef86fa4fb987af4390d352bd3f668552a475881c9f689033efef6708bcd6fa4a0d25248d82631886e4e924d667abeaea7b0d2a811e7e683ab2e74999aee2b839d78d6f645dfa6a66b89ece292e86936d71c7e7c2303bee6ba3d1adb6df2b81e6bef0530b7c079a2c4173c9d4dbdbf592d0867ce82afd1adb6212503a0b9b5245bf804e259edaa5be0aff37f0cdf6b80a42073f87f82ead8607339ff348b7b33e9e66a5e5c8fa7)
(br 174
(pk 8 29 0xd21959d0e65b19282232781bfaf12015c342ffcef9a8f49592d5f3b4cd0753c5266bd8c43e52b0c8e15e1dc73cd7610cf4f678a536c31e25fe0b9a30a2ecd13c8b871899ecd61a49fd06842dac9b92c0504a6cfe4ab3eb34aab6c2f643b35ae34ed8242f6ac334cc5233c498168b137fb09d64ba8462a912a16d2b3e32999d66556c2635f34eb32ffced1af864960e66b9401578b24bfa2bb3a7a9fa88c9a42c97cf33cff0b56d3d7bc3ac22672a66c32d8280f7fdf)
(br 104
(pk 6 22 0x33e4444ecd5ce73ff13b416af92913c889ca6b38cd96b21df4e2d73073da5cb9ddfac869abee4fa7ef785edb2f9098299c06d725d11df33d674f09f94b321)
(br 264
(pk 6 16 0x5b0e5261309abe6994072a3db45334f84d9e1d3d01422af91c62d9f0cd4f213bb499e7fd1c259a9efb86bcd9f8280b2f9a5efdf)
(pk 9 27 0x13a7bfcd4332b8b495a4ceb11480528b949a1c2db392e5716aedec0de5619873c21dcaff0e8ca6cca6773f3f04a237bc0f3f951973ca37659d890f2495572ec1e694f6121f36fd27e2882937eb09abe2961b3cfa1fd21388a5fe21fdae78919f53c876ad3f59f21ffa03a78e5578c9a936bb4fc9753d0eef3d335ae0a1f514477c690d6aa932aa0def14f9e90bda77329ef3a98d461cb3678a4cb843f7be0a670fa2206c9b5d3e152aadf43c42921d27c5db0d9ee7f342117bcac219ff2399a67ef93048a433667b05e4cc67b11908d5f89253e6782d623dbee0e4342aa1c8ebdd3d27d3fa236d5c2ac3c2967acc5b15e498c7285e21bdcf66b0c81d60d4befed056287b09a9f3d0a8c5b134ff89b9eef93dc2bb7dc3713eee3d8afbe64875168936fdf27dcb86c2acfc36f3d4f795855d86afa4b3d90d27c8ed121bbee0c2d15f244ca3fe16cc9d7aaa17b97df2ab3fcd0501229598372e15452c3496a2e23598d6607d8bee7b612393d2665583d7f9a82857de7113190353cee7b73edf5ee5772e3df3d697a90d3527c37874be150fb0d2ce23889)))))
(br 220
(pk 8 26 0x1fed5473fd0db22ce22e67f4f2b92e29fb62a39555b3263fbc6d8af2e4f9e5110fa39b686d91a4146f093fe080c4349a1c437fc9f3f9e51106d0cd4970f8cfb65ecff631f5abcc26386cf288aa77e544feae02c13c7bbdcd4cfa94be1f4700fbddaaaa93e87497f9c89a09e1ae6c94d4e7e69eee0a91bb416d7bc4426362b81679da6b4c53ea7b92acd538d61f705557faa596cd06db2d736f89b637)
(br 228
(pk 9 41 0x75e0a630ed1cb2f4edb130bccb72def47a7a43ebdf726c66cda51338e136fc58b0922361d3bde774790db42de67c1472fa73b9910d834ebd82274165f57354fcc2e3996674a9a9834a1769e25ca43fa8cfa9d2e97c70d12f3f53cc6f14f785ed9b6fe97c122f3046dfdcc913eaa24a2d4fa9cc6a125d85f5fa45a180f33efc9825f23b59a8c1e9db52031921994618b7322e490d87a77fa5f1d01182f6f12f9e571633de5d2fb44ed8cfafd0e81d6dc5a1e90d383f6d7ea08a7b90d3520d227a7ec345230ae634919db3ac1ec0453a827b56396166b89d6c30116b99ca632de44f0b6c13068920f3b6a4974be33fa7219a875e4aaa4f10691632dc8578bcf6133d2e3d689e0a07816fe02eab3dce5ccf9a76098342873dc74e07afda924f016cfdb97cc260bc8d3163abb19f168602d3ced7384433ea78b3f8b5febb61a9ee641a61a97ef770404d4e03ea5c13b5f43fbe10cc54fda53aef931edaa5a73cbd5667c9161cc5f2e3b598241a218289a5f1f21f2aafabb693698ad7045e78190c5aff04aa4159a97d867930ddf1bb6467ed81e43888d61b)
(br 104
(br 188
(pk 9 26 0x3b477a957c5a32d7667c4c64970993693523b40da5114f5284fca430b7a1a50f724f2d6ff43885362d050104c061d1103886942acb048d1c54c448607497d22212e5f0750fbfcce5c5dcf466a7db0920dff7632e8b98c96267edfa88765cd8ee0e01f3aaf9fdc377ccf0ef9f3d1933a6ccf9cc7ec6424db493b9c53b5ccdbe6c9b09039f529ef3b99c0e4dc83606c9d4a7493c735f79416d7035e788dfee6921b0a86632af82c0dbea7824635824ce0b49b13b81f081b54b6cd70aa499dea79264761398480be530be90f48efea4bd409fe9ddf05b9c6dee46df36875db3c4c667a73b7de51f060b93696f32caf9970e6de86086cb2bc550382e6c7af3889ab73897ca19636d5a38d5ede3e791e52de88e10f59b4ce11b4e071961e608e23520e776985f2602658290d11df017ede88a1d961556585f3cbd5852486df7dfc867c0a72db1ab2483f6def32ccfb156dcc0e73bfc32c0f5a54911f29ce949d4939338ca896b732a528cb60aec14f2b5f64924b36611f10c87889ca63bad0da076c0e7387df473953249ebdf11219820cc9895039eb6f3382ad8bbe48671f4bfc16cb1b03e43d997c43c444de57a90d8524f3f90d7a902eff1)
(pk 8 27 0x3952a6ce90bc7382bca7d35c6426e5ef57caf364e5ef2671e093e7f23d12a74e010536f079f47267ca22883f89eae4734fa9c64790587de24e4734f17ed81226724269365e46e53cd474e201d232727f2b7cf5761ba19258e73d2ab308c72b3d2aff4dacf4ebb1cbca643331c43f50993f44d73647dda130dd52ee129b78dc2f5167b93eaa43a4705b2c92213eb48244ac35763247085afcc35dc12cdce490cc1a73d4884e507283f3d66097330682ce716bfccf218cbfe63e11660b5092e43a9659ccdb07a4f0e507b993064f61b336c1ebb3e438325ccff9ee582452f50592be24cb6d654acdcdfe955dabe7357c1e6bab2ed0e570409c1cf7d239591f07ece5b3721bbcb11))
(br 88
(pk 0 0 0x0)
(br 212
(pk 7 24 0x16c9f4a987443955bf09aa57a27b3af3c727b179ebcd7b8193e8e13b80798a9844d36e5c2a7a8e67a774ad576cc293c4bdf251e5c722a7fd52675209d4f327a89e3982dee0e554bd499eaffb717a71ed84d5626508c2a7f7fb9bc9538b10501799fea4741c93359eb2c3e8e6ba2243)
(br 224
(pk 7 29 0x116c2d3c59b6fe33e3b7ad5ee45b1b6f47b06864ed64e9ae83576929e8e283c827a198254f31d2f9557d222c343fbe54a3860d4598aa26d496def916ee54a39cf6f36f9e9f269dabef072df3d8196ccea2cd011f35388ff9737136b47aa5113683ada9f4ea28fdb549b5bf3cb88ec11cb1810edeed1f263078474397cfa61a5bc2de36d9)
(br 102
(pk 0 0 0x0)
(br 182
(pk 4 9 0x1f911aed2ad254fdd3d11fdefd6db)
(br 86
(pk 4 8 0x13d138767bfd6615db7e4c3694351)
(br 62
(pk 0 0 0x0)
(br 82
(pk 5 14 0x54e2cf8cedefbfc9352e2e73d34a18289eef90e1c2a16843094fb676efbde0b2f9834cb)
(pk 9 29 0x2a5ebaa4cce15617c93cfe023dffd55cb913df931af773067137f4eeaef982658cf9ae731eb67c69d56acce924cdae5de51cc3931ffd5227bd6865cea4aed6a47a713da7a0d03f7c43f5b9a30a4f32d1e2ae2314cfed9e5fc9ae6083ff4ed7df6924f63050db26c149cf4c17e5cc9b1cb3cbb11ec619a9f37b64926e6314c8e5dc14fe5558344a3a024fde11835ea2bbe09ed8ce9309ca4f1be3fe6d4e758b5e514a9ee2e7531639136e382edb9aed8895ee673b8ca8a3da58680233e7f57dd69841ed2bdf7c0b6b80a3a6d68b97c25734e4c613777fb0d9f53a5f5d9cd1c76b3698689b196c6a99d5d91df97bc93d2fb9bfc1427aa0efaa18060343a3a5f69f539dee609b580b1632659dc2f005ef82cf7de6f90d8d045fac65b0e9c9e90db4d73e426399b19ee64d9a2113ddbc324dbaf9368756d4f130b42261bdc72d7304db078336dea8e4f6d12dd95505ff841a391fb349dc99b545cb8750896f491913cd2860a60bfc0a9edcb08c2f954ee13d2df5511c1a0f2d6f29319f8e01df905e5cfcffe9d2f8e47385cc977fb6b32d1c37ea7d39b4dfdb53cdad2fa639ae61afe2557347a39835237f9953a2dcaa4dacfedb66b180a43369f2ed)))))))))))))))
(br 141
(br 112
(pk 9 30 0x22cc354b4fcd54f3957a3195cf21553d1f3aa05274586e62a7eaa9a8c5d72a4674e2bcc75efdc5549efd155d2cd0282e2969dca7767bad5fa9eab2a794b32bb2ba22c2fa097a57a229f7ad59fc624aafb3c4c834bd76913cdacc35ef05e41693a81a885da727cfb7fb44986b534f167d017ae9f87dde1fef51113b82928b7f87cef49e04614e9d3f3b52a0687f5e33b4e9f9caef0dd762099511384eda8883c5567e49e3eb2abcf9de9e8fbac6a50e776de9e85eff57d3a1e4357e93f3e5ef2a745f5c079069616b4e834fb897ebb4e87a67c3cf5ec3511db089e57778f9355ee6d67d6aa2d4b36bae1f444f207a7ec1072bafd5314f29fd4904dacfa8887c0f5ef7e00758e9ca54f3bb388257d208cc9f620b515d11306ec0283e7e306fd07c19ca583d7bf01ebf45a4f3c832d2294f7422a17f54f5d9069b597a0a5735137787cc467cbe8b71338859a7f131892f8dca9e48c7f61aff319284c1e1305271d)
(br 105
(pk 8 24 0x72d1139aed945bd97e8ca889df77786e6d8f8f2411b33427ffc208ffe77e9ebcff1d06e145ca8f3519610485e028e1f0e95decc12d1882deb9d702a26d18b65d7df8955f96bee1d238c4cb4d9da67697f875ff4be6bb4f677a395fcef457ab3e170aa96791ad117f49734eaec2d91ca944bd78743e315f9dc3508deccd3cebc65110eb6c3e6ad3a8926f4a45491127290e86c297792ba716bfa17f1)
(br 91
(pk 9 30 0x39f6a4bb6f2736f577bc88c3df972c0ea7ac4f24463cd2fb06287af53e8b25d1ee5b945de9051edd3d7b8e7bc31011feec27bf223b6138fb353ebd0dc5c47c444fe973ebd3575cf2a7814b60fe93c9d52bd3575def43d9c3589d8a0b95c17311387d7eef2542ed97bdb6d52bafcf21f2f5aa23442381ebf338b61d279f97e97658ff4bf1d599eca9cf7bd7b9fc0f33d1d44bd2953c5d04a913afc3ebd5ee0786c3a6696a9ea201678251c5e0e87dd736ab202f78850f08d62cf53c7285c577d8320acc77b52fef4b12ce7fe107d7a0ba0d12885cd5d781dcb33bf2f251678bc547f0b807bf68b3d1118947895cf6d3a71fea9bb4daf4f653ecc12cf09e54bb09e57485e139051ea7d122c3b3f33dfe51cdd399a571b3498936522fe54ea9b71c3a016a75ece1b168efff66f187)
(pk 8 27 0xa2f9b05bd2cda8f79e7d3fb65c1794d5cd5232fd97c0185dfdbca0acd3cdef5e8b17edeb687783148e8027b77e9c8f573afb60e8f83b3f00b35ae2a735fe1d270a45aa3c4cf03311de575233f87dc48e311b1eb7e6a87b54feea4711cbb7f73d98d367d7fafc9c3747984c2bb0bdcbd50f91f3510b4e108e982fba38fabf291046b03c5276b9f43c3aff3cde88ebd68936b6c81e7966b8982db35e88e2623711))))
(br 151
(br 216
(pk 8 24 0x6bcf15c1d9b52779ed0f8884af56ba1e9ec96cf88b66b66fb18d634c52bc10c0f0552cc521aaa8f935d7bbbe2ce48ed575c447ae6acd3bf6c476d0f88899512385c3ea7875d718cfc3890e229257afd46bae1f393123b7caef207c1fdf6927cf2210c50cf63a6d6a873aa8e6b8d6a53f19e5eeaf1a470ddb6778c423d08f8ffb25ee323a3d91d7ba5e223babcdf1ee222e3f81916ef18bfce2dfcf01eac313ff33355e45ed8cf3f832b3923c936dbe4737cd5cd736957cee6a6b88663110ebfcef0fa2d293f21a35a96435ee6b81cef188f902875b20f27)
(br 178
(pk 4 9 0x1aa1f66b8b7db26b86c1f6cb7cc4bf6d)
(br 226
(pk 8 29 0x1df160366c5bbcfb1eb18957618b884d73b9ca0e81707cd326681885ec4583f99c5175504385d5c74fb554eed23619e6df3ca5f1acd76091753805df73e7f7f8d6793d8ca5f66dee1ae54da734700cda417a81dbeaecd1acd7726fb6f540feed8d2a7476d1b58c0aa830b9dda5b48e0f6f9d7abb6468dce65a03c14e2ef35d7b8eb168e8c49c34bbcf6e7ceee672728d67d8c8eb6cc350d0367f8e8841a1e3585c564115393c96a8df27679ed2a1bbdcd71de794960837b67f43a1b323e21a1ccd033bbfdcc0a6d07ceb0e0fc90125218b8233231556fc33dda055f81d5c8683e4e03991590c1f174aa1e1bb6dabb207d1caf252085dcd7b9ae2b711df9a60b5)
(br 183
(pk 6 17 0x21df88627b834f39ae21f444e501c07b8340733f922e7e39464867d8860efc57b509cbf2bcdb63ea49358aece3a329d50fa50f)
(br 167
(pk 6 25 0x8757d572ee38cbdea7b6f3c85c27398895e5f838e4c42bc362f9a2183cd73bcd5b28b11c7cce4353f)
(pk 9 30 0x1d0380e7a8e9d60e06877fa9f24da49292483daa4467e2ecf3daaa0755325f67ad6407725faee0e475aa7e879d4fb03afd0b992fc0711210c84743cd788b357ca2cf238903c9f124749f08fd4420edfa72773ecdaae679163bf35cc5cee72189de0ca91b80f7e6d031e97aadb12bfc1957e6293bc629fa39ae865f8c4d4373bc2bfe5553c90d1adcfbd4d4376a87cef8883b9a5fcfc1f726bb041701cee88a750ea96790c0a05ddfd7251d03c9fa083e175715cb11705d3e0bbec93d4b1f221b040686aaa1f13baf166ba1ed56def871730db70690d35a673cb8367e3585dcb5f9048b4441c069f0180f27726f8cc741d876d9be1d1dfd711f6cdf97c43dde97cfb18e21df8434583271de6271c335ccf1f11cda4f9f66adf67c383a837ee91cf8e8623693a3c86a93cb555c1d9b038063ba53f37d042720b94d26a9f9040eee7b43d9c03ccf15d11317046789e53f57c75e500abe82d515c850e017b2fd084c90734370175749479cad2779ea967920baeaabf58cd5faeffc9f6e71a074181dc9b46590dea77a38e61e6bb6c0eb90dce543c82173bd9a6d4fcf6471f1b))))))
(br 121
(br 206
(pk 8 22 0x72b3416994eae5023fc8388911998ee21ff01ede09c1b52229f0195b8e670b87f67bdeb8a6c04fa1b1fe340c728f8e50103bf07d1157335de70d13ffc91846606bda78d59e9fafd9ae584e0c2e2b3275bbc4e1b2bb56177f4272a48b7789cd3e7908cc72c96c99f7a4a0270dff11c67988d2127529f595efc7f9097b7ed3e90ac666c779249c5a3e4c1ad3f171c1cf326df7e32a9eee2b958efa4322b1194f67b6f27dcbbde29e23e7dc40efe830ad4206cf6def793e57717f7fc5f839b088deed384d4f65996fcd5b28b0df30662b27e2e6ae7ea0feedbdd529b1d7fe2b91deb1132dc1613bcc34cf079cefcda4e8632c0a0f939280b4e13c6b9)
(br 119
(pk 7 19 0x1ed93b0b5f50964a69f48da6a0f6df901bfc9c8b97c3527e6eb8ae2bd6c124a6aa8d9a9e1b1f012d3b94d5d74ccce874109b9c32ffdd773028e037b606fc85e1f472549c26094e9906dcaeb9abb4271b886c1)
(br 216
(pk 8 28 0x504e9f43cae8e55765ef52c3eeb9b65ee5ee4bea86eca4a77197f43315b35fd8855b3ad2a1bbad46ece79b3fee5b9c446da22079e9b53dcc05fdbae6086c373fd1d9623de8d55551190352d7abdc3e88bbc3543c4e4c9f25415cc0d7ad711c3ea5a7ebf5cf95dd730436bd056772e0d72e22d927011969f52f272c21473d6223cca9b7b94cf49e04ea51d9bb66909222cf2a7445d7476decb15c1e9c3488d366b29ecf327bd1c366d4fdf97a8ac1b878a792a3ab937c4f7ff803cf694d9b5c5ff1a472709f984fc143)
(br 226
(pk 8 23 0x26cf19013571c04cfd551903a5426d46a8723e9c177709cadca1eb1719eca4aff394b61f5e8ac015ff7b3d6d99c4e6d0fa7e9f27e4fe1e96005276d4f80a2d4b6cb6f3b8b6afa449d395572af43e6ba54794a77b8e6a3b99678f2567aa7e9e29ed39ac399f7a99b97251cbef47a070f9aea58c831a76d2ae6729826286e06bd4954882ef193c8d83bd53f71cae199cccb3d0e6788ccfd28793e2b9caee254462773e9550f27da25a57e9dc17c473b9069602fa551a6b89cef6da1a5e85f64a5b4e0def1582e36297aa52c9d9ed29ea35ef0c9e0db6f478c8b8ac6dfaacafcbdeae435cfb4ea9cd76d43)
(pk 8 28 0xd3bde7727c2a90d174f159fc361714f2881d399e55d715c1886f532ffa1e1f35196f43ed4e795b2fc0819aa8f301b6da7678087d299e25e6970568612039ca53ecc233eb159a8860c1384d3aaa7775c0d4b046a287c44d4c8d5e6c22b67bfcca678f8249cd2693fda59499ea69dca42953689f8797a0dc70144da99a2f4e5e5b497ad4ef261f3681b97a220bae365113678665f8333f6ccf778af2a0328f2e9e38a5ff37287cdb209a7ae370e2f5d7036d93ee543c41a21b3579099de06021f6b8ae54b2991ea1b34c3ceeda2bede8b2097a35bd40f4ef794b0327c23314fb4590d72fb62fdb53d7bcc53ed52435160f296ef354300b9dc33cf668860dc736cb44333aada072562ce50f8057e5b544e535cd7fc9efd)))))
(br 171
(br 96
(pk 9 26 0x1da05368579b7fa22434ebcc9ca3ee524b38b22f9886d130dee4e6224db85f248661967d39a85991160d1f1f2bdd0e306f307d87fc88b52ab7e8149d24054b1086e1e1f26a054944493c6e1da94576aa2f98b3055ee8b394d4b31f0d81f88b99ca3824ee4d4c4052975c2de19e9f09a78703e3932786672a89a9862c2e8f49d04f2222798e13b99c9ca43da8aeef9e3b48473a71266cee9d679a9cad50f885e54580b6e1fc51cbfc6f3d1aa4d936b3c27283ffefe9283fe29fcc6e47de221de673bdc9c720f98b08644f110c68af745ab8626a878f930486a961b75d8a39212899f4e1bb2c0b4daa7eae152c42021d3e98a97cd5164961d3bae31a934f25fd4799dff0e022147aa58c9ca1d23e224441cfe797084e9f21cc47d19eb924a54fbf11f7e36e22a7eaa2d4b7bc621b432f710f0bbc3567a430112fed60bb051e65a75fd3befcb5b821f194844387a9e25cf3fb0d84372fd6711bd)
(br 91
(pk 8 23 0x57335de19dcce4c10fab9ca07b6c58b34e511f5349c8ad1e72beccea3594a0c5d7abbc84a3bf34db5973430c5a7bf0ed1da3659edaf4a934fa6fd29de69293551e218baea2d545af79a3da5286c3edb350dd9a778ef7305f28d5118788f52a89ca67353bc93c3e339caf2b49a9b5111d2aa0f2772c3139e9c651d391ed2788911db0d82fd784e0a2aa88d10eaba3c210dda83ace5ebaed3946227177e915988baf0f05d1152d0c1c188ce312baf77f51a05356ebefbbc778d9c90f6faa76c3e18e11a5b4a98887c9eb25896936cae62583d628aef2275df1a6a9384f0f1de0786c3344f1a5de88b550cd3def10e74e6c8290dc13e86e1a989b5aabf4ef2758910943fe0bde97b0f3351ad9514aa7d6aa2c3721af58257c6c3e3541fb6edcf)
(pk 8 27 0x3b8cd4ea944584a9df33f64d49c4260af4c55eeeb9b7a70e8739e3e37d7ba777911bf0dbf9a71ac4438d573c0f368a4671d69c331954ab8af0e2a52f35e80fdf096a4c293c9c9d4d95d66f284b0146b8a1c4eef2a6fcc4311afbed3afdaa21a4e396e5d5dface29a8465f2879dd1ebf8883892f4eeb9a87d7a77c5857722ba503af414b1478fe1d46da452b31935a3fa371619f9f9b353374e08d66022d8c96b72dfd7169d36afb3708841b33c7adf1d1de22ef03a94ee77938f21b52d1ebaf36b6e1e2221b7f073fd4fbf43)))
(br 96
(pk 9 25 0x1a72224e219a8e886331613ce985c8e47c36eb985cecc72616a9f86dd752f6c725acc175c36b17684ffe0e84e8f88988d52a97c0a43bd0cf418889c4d16ff0dbcaebbbc4443a2e0b9ac567213d14fd2a9f2224aae5c9e1e21e4e1d7eb21f554be27a368f50c82ae75cd3a1df864f21af4826a2b0489c38310cc94ceadf9e7f1ab526592f32cc412b8761efcfec9462b315a5466f4bd1b9a7137789f16e1e69e91985ce5f08f1be68b77c905a25cb90d4fc373bda75eaa50d87844275acd629b15929de7f18bfc6dbdcd57e5f94a1caaca9873c3e679aacce514a1ea72703aae430db9739562a5a1d2a0509c4f9865dc1f4a434276a4f74ee7af07c0a45e43ebf09ca1913950764bd49229171cd984a7a27a99686916a22dd48830e459cb5184d6549c93d3814ead9df8429b26cbf950b96b0221a561bcb7a1fe4e13994bebf5eacc2f32a880bea316d098e97a86904278b69cd40ce1c9f139a8c464fa4b53cc32929cfaf5efd)
(pk 8 27 0xac81186edb35a1e9b10da7bf76f087522ec236febd36aaa7f4b37c9c69c9b3d2e30f8f94aaa966345806f4278d7ff3398c55c4fb0d4b3952a7735cbe5b2636de0743c3e27d04419f8d820f5edf5721ad39ab937dcfae88edbca07885d7b540e8b218c846634da343e18a968886de5779b7f3e2f73c86970a5ae723d4e622ae6de5721f34fc4450e1e61a66f28adfee2e6af9b4a98d4fcc61ba3ce5be254ca35f2ecf27ceefd6ebcfb1f2a5aaa9f9ca3cc641baadbcef33c4ef70f93fdcd91de52262182333d489e78ee671702ecffe12de8dc3e9b3fccbca3289bae7da34bd19f315236778a536321f6fa7a99ab93a65098f80e65fe4a079393d0dc0f75c368b257a9cad3b7dc84e563a6de7d56d1e1f50a557a14a537f08525675dca77bf))))))))
(br 182
(br 166
(br 154
(br 108
(pk 8 20 0x1e072bce2867ff34b95149eb617c4c0e1553daa8626a70c4d8e19f0e7070aa38958e64f479c52bcd60464a7e5c52f57f5807948751e18ecd1f6ec8e9554f9d1eb55038557eb4bc11f2e2784487732ccc9eff01ca4bb978db076b48f0f1becda94be311e4f5897ad08be976cd1779a6507599eea723857ea81d8cb34bd9b3b1e9363c9f4b7d7f80f76e2713e948c349dee14f3e1c531f33f3762546380f4f2bc0be6701e6333aeec7aa8d563822047eabbe5ce5c6b4116daaa527e79f3ab6b)
(pk 9 27 0x8e7dc72634721e26cb35c93d2ff34e99ae229779ed5212eef33e16e0f196f2add528f3da3dee33e9b66852ef1de57b3c31c2abeed7067dde474a3bc52e6bdce68e724c19f778a4e44a07df2beb2fe7dcc4dfa9c10bbd84c6e5847c30739b2a1d669b1ae5267988ccdf355beb77d4d928cfa15539ae630e7cc36dc1e9b266fbbcdf3bd84fbfe9d1ab55cacc77b55ee9e394786657acdc59ab71acbb879dedf73fb629eff615495e8e822791adf773eb302f88f638746231f101d86b70ba480a08e69ebcbb6b39abebb391cbe81c5bd2f9279da8f43367a14cfa9d91843372dc54f43ab60741132cfbfb7ad12f3e32cd77f066620cc6257a48b5a4f5b0bfd4f7b5c55f14ac4b6edcb7bb58ef7bded7eb1c4863bf2f557dcfbfd27a3d7f5785572c4d3339d0e758c5feef148ef23dcdcf53cf5bdafc9e5eaafbb48e03a5e32e1e8f30692790fa7b56e7d0ae4e2c6010cc93d6eada6dfe3b5fe623b6ccf2fba4b9f6698f98d8d9ff063e198d539e493c8e23b967b98c4d76f9de1d27))
(br 124
(br 102
(pk 7 17 0x65866cf00f0ff6a1cd69e4ea615f9fb3eeaf1e65e067b79f0950387a7a79f6b50073fe1878d6df8e4fd9fe8f58e35bf26aa5a4aed9e8228e43dd4c49259b386cd43898666188c061625299d02dbc8a585a497837b7ee35a1cfb83afd1e75a25d96e0d5f130b9870c52cf251d)
(br 100
(pk 0 0 0x0)
(br 222
(pk 7 24 0x8f197dcd5060dbc95ef7e5fc2959fbf1619ce9b3d9cb3cdbaf927991fab16fc35278cfbad7ac8fdf04b2baab74d89bee8e0e3f6752b6d5bcacf6691d669b9787347d55bb67093347e903d835659fb6fb997b249e57982a53913dcd7bbf2df23b536544c46379)
(pk 9 30 0xbf046f6ab2a5995c70e8d6998c70428e3bd58e5d1c0d63a961d4da15b207fb824ecdb8c724b1b48cf88fab3ca51aa8eea19492d54bd5f5ee6d6471ddda677efb8b41d8226af3ea4257eb4da550ea08b9723a960bbf063f94eb1e0c6d5473bc300c6788cf6b1d17ce5cd68390a33712d817cf239d3f701cd6a5bf5a7a8f00d1f9e0ed2b966896ddfe33e03e231c7b519784a3d76e66f5ad5ec9558f29199f23a96627cbc7edff6c0a71ad2d9245552d30f2538e40c75eab9a15a4cf4bea51e23b2bfc077e0851cb71347a7afd64757c4a741102fa9188f37b61dfe4a9ccae5a08bf5817de54b510ee1e1108adcf693d90e913d7b8cfb9abe0196dc7bf67f3e03cf66abe7973ff75b8996f1e3f6c44894e5f205f0599f044fbadcf66585d04548d9e25397c817c7ca94eaf24f305f9366a43a44f5eee6476a05bb7fca2f9e5369e8cf9a875cfbaddf1ab69353b43d8517c31d1efd6822a46b752dae3c99e1d37ea4af91dc419be3349617319ffb831efc4a731))))
(br 220
(pk 8 29 0x7314e329d18ed53af37aa5eab08499ceecf27b927a361304a5e2d53c0cf573b62939e18e60631fca2ff9b6c12a7898a5e5619c80faa941b792fc0c3616238d547e672f282d861b73e29c24e8c4b98cf135c263b5b1dcbbd4ea4aa58e2feb2962311f0c92e5e38939f353ab9725389e8331211dcb5af6942f838f8476925722383b8b9fdc5fcab092824eafb9ab4d2f19338e2327bbf4e86df705809c9daf283619e734715590e4d848e071977db87be9e97a1cea1181ded7dc2aaf97f9a7682de500e18076e9b4a894e118c8fb997b9ed1cfd6799ef638c2a975afba7b88494ed42d8e5297d5e33c7a733b216cc389cf)
(br 104
(br 190
(pk 7 25 0x9d0cf33038e87cb890ccea6b95e26e23b6fa15f7659de23b644ced2773c1df5a98f43eee71d72d044c20de5196d695ff9267ed0e65983658d619d8ef5197ca8faa96eab04fdef51ac4a3a1701aac3301abc55ef8247666f858b723b7c3e05f7a83953f679)
(pk 9 25 0xe76c07b304a5573197f82c148919c5567e5c925d981b9701fdcfbe780c6627a59846625f73d6f1448c94123a73bbb1c19874e6960ccb39eb6dfe8be5787412753bca58ab0e0ef29e22d1db0aed9f3a2bcf68e772b30b9941c33388591e0c35e7e22473e59c55e0b3bd5935aa5acd0e7ec4a9896139652b30cc2e57fa86731233e1fd50a2658eef16c99e10c485963a1ecc94e6e71ce529d019fe5b1367b6d666571c6452c20fb38fee719d2b90e7a2a59dffac58fcd5f2f1da28f310db9f43e97c8e0b3d76ce766fc887073d4288e4aa2fb8d673b921f3de46caef99d68f0cbe60f4be08d1cef0cc0c76c3e504f99f49416cf1b33bd687dd6b9be9ded32749a8525f70f8a73d708efb32cefc395facd6efa03abc4c165f8f9892dcadb91f78a84bf920b1f6cdeb1f61473d93e897ad0fafce25239a12770a15666ac2cfd8ecbf7347009f584122677a14163b738fa477324f56c4c7fcf63c265247b0afba49fe57fa9de253b048f082c239df0e8f52585eafbe78d93dd31de4f50fd855aa9ea45f7aa662172c970489b8e11aa7aaace1c871987ef0a897ee7209f0a091aacaabbc0dbbfefb7ef0ed07edc48db6e671872ddf4abdf))
(br 264
(pk 8 25 0xdc4a55690ab07cd5f1fce697ef70e9828e7bd2fe2108d836e4f78d6bb0e8f85b3c4d2de5496e7d2a956d235aa45114e5585e5ffacf6f7c875e6b8bcac271e5e260229619cc22034bda5865da3ce8c825e6736313510bddf2fd667f7bc933038f2a9476a319334711bee4f44901df67b765dcbda4d5df2a5817dfac646a3333847b629fdb0a99a74237dc2ab0a3dcf8d6f7a6381edb353c9aeef91f9979ad0aad2872179f03853a3dfac659ad7e791f06e48c47a9b1edc76cf)
(br 200
(pk 8 34 0x3ee397e7c9d01a77f2f6a638fdfaed4f3fb89ca48dccd5b59f4367b41ea27b40cd6cf4fd66738977c85b4f61c411e5819f5846ef92bc37551fd6ff3fb68be27a9b7f8a5c50ebbe7dde5551ce64971e0b6d8339ea1c230f9f5b9773e2a8d6a1cfad2a8e24d40ff50185cd69ea7d62a9cffb4af2c709251d254cebb0b8197e16119556a7ebc2f9bec625351d03edfe7f6c2dfa91ddf28bf332aaa29ea1cfad17d1e1d3bc1c8be2d73032385556d5935aaabbe7ee1e4f6156cc64a5b71dfaff214bbc1def9336111f674ff8f6d91d56033ef17d7ed9157f93eb7eb1b363fb48f155b6d57ae22498e0fa8946855f33754a24cd555ef95f726af3794fa7b2146c29a46428aa474f4e5cd6907a7d629037b58897e5334aa9eaaaef945f12baa5586c3f044fa6af2fabcdb82a9da3d)
(pk 9 32 0x6b2c71adcb8fa9601b6e5eab0d846c4481f3ebd54b7eb5544cd72b6e7ce283f7d539bf4455e186cdf3b08c15663b3c6ff3f52f20abd6855bcb0be05f0fbf5875639aa2faa51ca272e28f2e53444619db8c6ab4f40be06f3eaeb493d5260bf596f4b617c2aaa732cef350eac725fcfc111e539d336c85572e63713acfed70da8b0d9a92db45f4bdd687c8e15e17261397818f5a5033df02f846727b79436f202f8f22392c148562fa9e7b0b07f6dcc6a8e37cd7b1c652ab56a4ab047df20bd11be230f8a7b7067a5ebf7117ec70f838ea077e00e7a57846f50f80efd840be1993da208f1136e31b5c7b7d67b8543a510ea4b112f6b8e151546b0b7cf93d73ed5f713a4aafb88c0e9ebf5aaa0d687453b0b7efd5679b735c6b3679f0557686ba903e3ae59c8983e2a11b992927a540e253a7a822a967b52a51c214755f238f8b7817cfafd6aab9f4f4ab1bb1c77f906adf3eb4cd5e6b5df29ea4b5652f4110fbb40fbb58dcbbf5b554b03d4436472ac827fde3d0e7de54b25eab391def85547a47aeb5cfc29cd851c3bc449decf5f81e5f)))))))
(br 106
(br 220
(pk 8 35 0x5f8c736a2fb973894f576b357e4bb3f6b9b0cd8c0d7e7b2d654fb6f2913cc2fb6b2cc7cd54ac28edf4f4fbbbcd55f92bb67534fdd84d4ef61a6d9e75b2d76b36d7fb2213d1dead59a996bb5b096b6f9dedb67b565f031e35a62131b0dbe72c2845b677c28df63256d87ca46c8a6fd8697d53a6d5f6f8b43a6d46d49522d6b8c3f7350bdc6d219b0c94ef3ee3e33c5f43a3c0631f9f2706431dcbdfc7a399b6ffde11c726adfb19b5b0a3504f491a7a6b93a5f36b7c631d5dac6d7cf9def27a63aa5ef47a07b651121f75483222567c3a7f3bd1e636c9293cf70f6df1f773a5526a8f494f415694c7f76fea976e2c3e5063a5e1d03acd86fc6d79273643ba64977a3deb436058e642fd8e92c6b5d8d53e3eb05f7948e97c2f4f77b57eed)
(br 224
(pk 8 34 0x8f40ecf21189cd82059333f4ea508acd7b87c52729eb6c31853d8638076b994ab0d87c2a5aed5ed4390e6b5eee5cab6f8ab1b45f32bb431e890a6bcbe2af547683c4ffa8ed63167eaa79b5e573ebb72c64f77e4448079efbc6bf5a471ed2d9ab85a68f517def49188f6d8e145bed3a96dd8eeb42fa9c3e476a69b19520f28bd9f7655f947d505fac6dfcb4e08c0b4169b96e7cf651066714acf92bd40611f5a0e2609ee7cca06afbf8e51c29bf062d6ece7e7a0319b55fadf927)
(br 174
(pk 5 11 0x1994f07167ca59dcfbee3bdec160eb2a5532779b42371c16d59eccaa7a7b2f)
(br 124
(pk 8 24 0xdb6637ddd6855bd41dd8cb1f23c0f7e5ee8e03ea823fd60538323afd2aa7a7389bf58466d1ac83a42557f1cfbb8c2e3bca46602d5e6455817c6b023f5e5c396792f67d9168cb0a4a83abe7f858a4d9c30f7b2cf565be0735cca496a0caa8b7b6d212dcb0d5231168a5be6bb6b304ef1cbad7958cbb582ffdc45f63bdc55d8e0c7bf09b63e5d3d555b6a947a20c489f6b5a87ec4623fa893ea471246aacdac261071d)
(br 70
(pk 6 23 0xb9daa781c1251e328cbc5fd142e9817cdafd665554cf29fceec4296fdf156331acbffc85e8be6b946a465f7)
(br 264
(pk 7 26 0xf57c74a7d13da3dc527a111970ce33602306a56d8d7eb6a489e41a67b4ab60b47b0db6f280b0929112846a725f729212b90cb9e9d7125a96d81e43fa9cef280a498821a9bf5ee6d8f87e5ae41a850ea48c5046985bf304e63408527c2b193d7347)
(pk 9 37 0x1db52b33903c84af82d25b1f3c0448d24e702465bc2a9ae8f6ace742c6895de59cd8391b3b52a37ad2889d658e74afbbd4cfe7f656632d7ca243b61af3e8ddf05547866d30e514f55ff291c57f6495da51852159b8a6c4adad04f75a7b397949ea176ce6fc9b70b1a0b7b6cc421a932a09e26727bc04410bb764f1cb0d214061136d532f8312424b3dc852ad0690a1d1f238f6a2845c5de4f76c8370ac633dccca8f394229233136b4c71908d04f7dc8348e97d13c5d9eda62959fe6fcd3078324207a350891c95d6a6cfc85bf989dd9a91309c2b96b34d87c2197d08bb4cf51db2ec29fc8ed857273bf0cb53f7176a39e175397fbe7f8ef1cb9c2affc53281d84cffb837e4f0c849d6f728805d1cf34f8bcb528573053f9df0b6c3f72a797c05f727dd94bb7781efd6d713339b38f6f6b4aaca78f42a8e25ed36b972ad5519c46bf7eb4785fa4e2a2cf39735d913cdb42ec946a728b3deca2bf178e46cd3311de0f34dafef289c62a51f69d4bf6708dfad554ccd305d3c27d4fbb2d0b57eca33c7a5505da6f60fac629f0b863cbd128b19479afd66fbb8ccaaabf5e9f541)))))))
(br 206
(br 81
(pk 9 31 0x11a219ec8ead8253653d9e3105abe2d3093b35dac93ccf76aec69213e90ced4bc1218a5127c288682697b31aedc8631a3bcad92a1f11b38d48832f8737be9c3edef7ee5ef0cd86d24fa6d244d7ba1124f03ce2ed7a9ecada6c4d86410cc65bddb89fa90c6144ba719d1e1532a1d36a9433f31a67885367b119c70f31ec83bc23bbe24713f28e3bb429fd2584167b0319f4aaf29f52faa4e411ece699a09ecdf9c9de4761270bb768636ea7b3d0fd96136b318e51cef598fad97b54ecd6a468c33211afc272f0a6142f27a0c5da090dcb3cd3d3976c327bdc62a3be51099c9891d863dcbe429a447a38504f4d8a4c2ef4c71aef9878d765102c1b5b6e0da530a89ad2723d4f4460fdcf56389cce5bd3c2f188a4c386bf0aa643565a9e61a205587f27d79462a5dbcbc4cc2c97e98ffa4240185e52e35153c65f93649c278678b776e34dbfdc18e27bf47a4b0f10e35e3139ea5518928e5851caf21ff731a3df51f)
(br 42
(pk 6 24 0x6cddaa54f0b6644d85a5c486779b56610efdf410ef787a89abf2f525429494f47618fb9e6c9f4cfa5f69ce44a2fcc4abe4a33c50a6244f18ea7)
(br 237
(pk 9 29 0x10c071a0b807e601ebdbdf7e579ef3dbbc32c20cf297efbfe11c1e60866f1525a626f5c310f3c03d1c06f6421ef9b0c249b3ed981269a1b93f208d0f4e5fc282ed35d8cf2f2bc2f11eb5a6a64d3f147af385153a78413e632f195f24a784882167a832ff4fbf7b8c4c2513d7498b96650468623932095f01bb2b7a6731982cb73fd6b7b0c6347b779840d52d223bd9daaf82df40203af8ff9e7b05a344f89ef7e50f0121bd59e7bcd004afcd3d899cb9c28d86b635be77b09b59cfe783307517aa2fb0df72713e0fe5bfbb08ccea7b0d8457f99930c6cbb725be6b4e0371b0dfe324e71a19539e263fe8abc32d1197b2ed5f92300add7ee37d0fb9e72a79ed9ba63e8cc6a8be32721b22fffbd4cf11a1e5f939ef494436f553c1273bc51367859cc18e4e097ab4ec609dad049a84ef61984e8613c3c39273f60786c6a87a880a6ccb767e5db1bb253c657e720b21e8bfa5fd19c553f34459b2cb77b29ed6b34fcb4f0c41d25197c5bcc3be53e14c2e4f2c3e85f30bc508d2f47a1e2b690b8c9a9fb285f0c703994e5be87dd82343da4333481e11fb5db69ed0c4ff84c3a2bf0ccc12ecfd93829c624aa4e57bee18cbda51e98fd461e9091f)
(br 191
(pk 5 11 0x1ea6a0c7f68fd9561f13fcb9b5a771433038245b71d451ed97afe43223)
(br 181
(pk 6 18 0x9e853bee559b70a3d76a5b970d8715b4ffc33dac36b61e719fb0aa43c2487c7a1c68ee2df699070cef5f8c42ae59921e6aa21788ce3f5)
(pk 9 27 0x549050a7e77de281aa745f0aa3c5323e4a091070823034bd1cdf0fdbd81a7a15493d2faa4b74725f7d19823e361f763e8cc9c32191f311ef0fb9854235dc3c93c825b864c55236523d82e3125e651a71a91b4298c97ef8f77ee3138647eeed0c52c466f823321ed665850cff618f2504c3c8231078ce4319318a462d3d388e9b9553315bcae6af85c4c823530e8abc2371c29b30ad0c7bd382fc78471d99cfabdad0d46af7450e118adc74f5a72090ffc7b69d87ea6101b384627c5dea20f1b8e7185d45a856c3431bf469e38ba7d30f7f1a8b5a0c7417e4ab21e9f5484607bb1c7762b05d76a7e983314e53dea67d38045e7ec6d1ad11b099f680627a21781c2e291abe8cff6ef9851c3631289b4af13a3d9c92ecc36e132d3858420cda66297c218530a0b881ecd6fb4e7b42e86737b01aa7bf08486635fb4e520c1389d30cd9a57afd9c060a73dc7b694436164bc0cc9a9fe197b0366b8afcb70b54e8518be8d6b086dde37dad7a85525428c4d6ec7ddc5ad598d7fc8efc899debf617a938d3a24366a1ee60b3d9849c73bfb3e093501862bf137fecf0744867f8d9442fda19aec6765eb))))))
(br 108
(pk 6 20 0x1ed36a178a09e6db168f62df2b4c8d21ff92f323d811edfcd32621e11eecc7f9385a88330631)
(br 216
(br 178
(pk 8 27 0x248cef02fa2fbde8f5e5350e46c063617168a5766b8ab079de2467ec0e3bfca477367988ef10dee2df667b9b6f2b998277c2a1e30c3619e6b33127da60b1073cf6476db3467ea477b350a728793eaab6e3441df08546b4aaedc6b47a827927af74c754ea8e626db59b09940cab4691d9e7262f79834161ad4adc0fdf3daf77905db3e85de1185416afb4a3d016cf827b3531c942aa3d69b181c6282792aa4a297a97ca0892782d5f61695d9a8c5670a3ca7cd939353c93fb661f9473b2c3160a1edf1f06bb5a9693dadd85f7a9cbfd84be517d0f01d52f561168a4a9e6eb59e6598c4bc0e29d59135543efe4a7f8590ad932ccff2e0369989a7be778cbb64f83eaaa397baacc127)
(br 154
(pk 6 17 0x3de2398dbe235d86664ef0d9ec4caf149ed6a797656078792fe38d9bb7b54b0cc47d3fa93a5db649c8e659ded4715bacd9e4761d33539ccaf298887e18ce9)
(br 104
(pk 6 24 0x123b713e6091f10cf94cfd3833b365a4a918cb739851ccf1f6da639ce14cf779b2e6927793bd4e67120db4b96f8d634060f)
(br 66
(pk 5 16 0x4ace8303b8e578f6be6db6ab66dc31c2ea7b4e791921e33)
(pk 9 38 0x391c16bb794424acd7fbf2bb58d7386b89af0fa90e37bb1f5a1f8d614c74226585eee4e73dbc9efe19b2d2427397f8a708bde1ec2d2920b98e614a32d667b0ce9e3e92354b34a9e63991b2493854b3489c0d1ad6f720d2af7c14b50cc4e9205e92566b1a11b70199330a3db92817cfea9422ef09b5692c3b65eeb76d98484f007a43387d8f6e136ba3447a11f548d417c27e6dacb1289e00ba9df87956779299f05b6935254db340b35d9ac71a98eeb4cb6db0d4e07165fe4da92cdb71f49ec449be3bd1bf9523138d798eaaf2ec2cf6d2db411cbdb866cf2bc529535c95e4f24f31a9e17f51a4181dea4fbde35a2371c11bd45cbb9782701e1979844619b499d509ce59e19a9e4bab64aaf927aa7013db344dcd85ea658cb1570f2bc4cc319b34e1a27cc7ba7bd494d2836e32c070fdb35f64c21d63361df319c9774f00b53f9757d24be50454b318f908e527bd41186682208a58890c713aa731a48cc357649e4eb96a0cfca46e6928013267257a9ab4bff7c4cf7cdb70a7a9639ec7c0be8d4c735d52851638fbbdbea7b040bb49a41a5ee38ca2fdb853aa4416967bbdea362ec1a9ef292977ccab27db2290cca1138fb6de44bcc847338525b619bdea79dfa7)))))
(br 112
(pk 0 0 0x0)
(br 181
(pk 8 25 0x2765f30a771118f6b4f84f442aa3d73e6b9da2ce8a48c4e137b13e27d1dc87b478f30c4f9a36dca25bca30a13f0f77986174aa9eaed1e3309f209f5d116c4fcaaf289cef73e35a966d0ccc45b8f8cb9aec2e8d6a7a81f58d8a6aa9fa28f4117eb5ee51557971ecd60936a96e7d2784f61e364111e36a3ea97c41bdcd7429cb9f0cc1e23d2aa3a187781fa26236430cd822384e545ee8f86171fb27c4f8ccd74290cc2d47d0261778a576e23d46c9f3138edd49aa09e1ef6b39c38ca5561a3c1c5f)
(br 141
(pk 5 13 0x69dfe26b34aaecbba23132c7cfe172ef883e52c218e7a9e471b)
(br 96
(pk 9 25 0x145ea431ee3ce6ce73b32ef3cbba9c4359e99a9de1f23de296e3ebdccb2ef99ce020908737848f19512772679869e8d43b0d76330cb7251f14af04acccfc2a97944e62338c847a70b719b3c249bb0146984c5a72c77d09c665989d1abba91f576c24bcc8c54798fad418a7a1be85c4e8f1959e9946542a02f2b0c72c0ef7bd51e7bb7013181e0c5103735394f19952079e30a9f9ec328832a4cfb439034cdfeb3c261a2ca8d10c1759e13bc64330161b3c6c0643511cefe8f03dd832bbff0ca4b36065d81be8cb02f58337d65df94f298972c1981e03ed04faa92a24a5d83ea412192de6f0f3bb4cc566547a54fe2167b0d24d407a68701938bbfca8a7bbd495cd0889dc8fa0f469ea86f2825526233b8e327311a346277e9d7c8e40e7b0c4f6d390f3c04d319b0dcc32e6fef293)
(pk 7 24 0x2dc659feedcb0c4cc4bb77acc8f1cf76331deb7cd145a6e54b08c04333be1439cc7081198a5ecd0fabc77bd8ef51a7833515d93f6382a82403dd9eba6198c4bdfcb92fa593e0fb6aabcb01c2e18bd6294ccf7fb45b52cdb3d23c33126dd852468532d105ff954b3cf6f2e7c8f5d990f60f31aa47353bd50c4f6dc868f584e61e1fb43a5e739f5cff3))))))))))
(br 166
(br 154
(br 179
(br 87
(pk 8 32 0x7f99f957f4fea55da19a918fa3a9e8fafe636d1f26d66bb640f458ed27b7fb62e98ae5ff594b59ab63624b6de794abcb00cbc0ec3eb5ea2cc77de47a6375a27067b67ebb753d7fbe5b9b7ee398dbca7b4711f3c57e4b3d2463f67f3e848cdadf775ab723bf58cb6dea93b46ce7b2bb794bf273102acd61a4615457f2cc3b72c6ec3e69e0dfbc4e477787d2c71963b7e8f75e9eb68f969c7126d6d57bd6e6bb6c6b7dd163affbf2ef5397791be0abb3db56c8bbfac69cf97791e1129e69e7927899f66b758bca290ffbf86679ed1ce27b1ec9b4b3d8693cce376f580e32f989c048fb100dd9cf0c5dcd33553be66b7d7e7b7f77)
(pk 9 36 0x19e02714974742aa4ef1dee5d3ce7feb733cc4b58057487678cfeb40d99524c028b1367f113873d3d0ec2cf7b06277be8a59e2d89cba7b1397b0df738917cd848bcf12fcb9aea93e974e6657fa919eb18b6d84fafe3b5867d868e7f753d9e7736bf5b6c0f393def2f90aa67a9e61bfb989d5f1699ecb2e8c5b74b353e4e7ccaf8b7eb0ccee3f654e100fc3e2155044e4f2f9129ca5d8ec09e317e5ef75e6ad39b4077d4cc6b61cc36b80f45a27a5e1db714f26e6197cc0b4d7654e1a5e0a7356cff7fbe32c92bbad86cbb8569cbbb1598eeba737fa3e54c315e49bfbb4ad497e6b4ee7b78a19975cdfedb27008ebe64ca93fe797f873402a78bb85c40f318a45de62ea4f4bd868b3349df767ec9ccba92697fb09744e13f37f22d8c5d199cdec054e280d6cebe6af84e2d84628fe5))
(br 174
(pk 8 33 0x8e779ae727867f356e7f659c98229795667b6698d4f7124f4be6110a9e1f2e27b4a98c217ffbb7dde19ff2fbf33c8c6119aca9c8eee3bc4e14b1f5358b0effb8639a9e5ea6d3b98c8ba9ea43bd6e293932deaa7b9b5eaa54f7e5faa75407b54f63e76ca9cc476b2fc62cd5baf73d9aedb61a5d095b7e66fae84dca152f9969d0cd660cf34cddb3bcb12e8bb66e2dfbf2cc951e81cb5addcc427292779499b527a9740e72ecdaa32e74f12b9a555b71db6cd3983b88670a9e7386393bde529f66cd6f93b6235b0d162e8383bd791ddcf54abd84bbee7d48c93c5b134be7392e2d717fb35ccf6473bf3c14316dc0a7a8e81ecf3ef528f5cf8e60afcaddcf9ecf2db76b54c68bd9)
(br 208
(pk 0 0 0x0)
(br 173
(pk 8 30 0x8f17f9b36d231713db98247b1fc5d1761e04dfcd6a88e29f98ef8b336c48be223b94ea4b950c55565563332c4af4968f9799ab1870cee5c5e516d7c2be5594394772d1619a1525aa5253a77b6c9b6da755f311ff8948097292079579442cd5f98a797bdcb5552f43a668b238d7b3e1fe5754cbcceee1a2d548661d61262fc7d03cc73092673c215e1227cb04f9b0afd5f311331684b3a14ef09a6ce77cf1473849cc9a147fdf3bdb6e3d6c71ffb5204a66259cb61339cabf24020929133475892bc32ba12c9792c313fa4e745ac04a3aff9a75ee9e239cc98b6df27466e23e9fdde7b3578e6f8c5b2647b6f938ce95cdcf)
(pk 8 27 0x174df61c33e86cc3473fcf6a935ac26779566cd1397818e0ee447c5fe7cbb3153c8f21e523f60464cd5c654ca67429675202587cc474a4e3972c63b795f7fb18059e3be4d529fd6e92d9d2a3ff3df11dcb6fd884eb1716fc387f27b66de3556f0d1e87a551b6c4cf873d8cc25024aa1c9825747204f36130d84e5f37b59cc3f2962bab33dbbe91cbcf47b96ce92b123bca67ac49cbab33de931bfa47c38a57695053a5fd2f3341caf53dde1b7a2f994330e9dcce4cd6acf48efcb57c129781d76cd2bd4fbf7e5ef)))))
(br 161
(br 174
(pk 8 24 0x1eb444633863f6579879a6b40eb3353dff8ed5557cda97a66c33503874f60e9b60aef45e79be138f5330ed07cf1c5e25492f2599af69b3aa1d663333d1ccf238981c3a1998811d13d866075d38e95727f8762e75b34d696b2eb569b039ce32b3239eddc198a39eca6a7739d2ae10a28ed59276516617f3bf3d360cf89b6e472c625b72938966294cceedf61ff3ddf8eb11f3c26ef30d7d6258601d1d9ee4258767b319ceb7851ed85743b71d2b2464653531addeaa2f6b9636cec1c64ef4a94853fe49613bcc2bad57a8baf5a29b7f8a864e467ec9da4988f77f4f)
(br 179
(pk 8 28 0xc337ddc92ecf995334a9fefe61dbaf74390fea4f4674967e493331249393372d243ab3e2767255ad1fcd4ce99a5eb73e92ee2632d65d059dcfd9feb34bdce0ec6b49d2b9ef60d9743ef15b8923ffb96071334ccd9b86714647ecce31491382cf6a98f01e7b0963fcd7346adb67d7b8fd9ce771d91cff669ebaf8f64e3af964ac38c4cf766f9e4bbcd1d8c4cd8f13974bb9265598cc366edea75a550298b9af6acccd26e23105a5e77bf3eeb72d663253bc8e1f031b36d7b6fd866a9789ca4293548e272eb7d1ea5e7b999ad09d959a627d172d256ebf47e1)
(pk 9 33 0x63721768f0758909f0ddc776b42a0b30d5e6472cf4bdab5d81ffb33e841de664e3130eec6b55eacbac31fe84b1fe48c3d3fe618c528e5259ed844d1e6705bfd8a1860e5d3dbde3133bbb0b8accaf4cc66bf23d706bfcaf549dec371e3d9a42e7b5647e1fb8c4bd465a50f33dd52a833b93dfddc74aab1cea11bb96fef4930fda0ba238e0e154127f2539dfef780ea2bf66bfdc4e4db76acbd4d533491d7a52f9e854cbe3c97e689866b3059ed9e11a7a87b0bd4eaf68153547b34d6dd997bd2533790277f1d8c748d474c3258f3198a7909855706cbcea57866bf598cbde07292ed8662866ebd4b0eafc31cab339a9cb9f4bc646a32559ad4bd1e4e6d03b29cf95e7535abb355b9ce7f254dbfd1e3be1bde12d241247cbdc7149ec15675f974ca9981e9e1d63eee59ace87bf2155d986ef4932a9e33fbc1f3adef44a33d7a81cf2e7f961ea779e775d9f4badf4d99ef60b59b34cf5dc923dcbde074ce1c0a99ee5fbccfc3139c4d6f699ed69c61e47052177e5d393d53d0c735a35bee926289f3689ec5da79cb558ab99baf23e9613c39b4d4ce0795)))
(br 189
(br 84
(br 139
(pk 7 19 0x380e0c7c2a9d0bf8abe03471301e94cc2e249f4ea274d81f8df86657c957f5d9eb13b6436e226d5f3d5899f5242f7b4230bac1e93b7e99b4bfc3311f99b3526273d383313bbc061f1cd10121)
(pk 9 28 0xe20654ed3885eb6472e9ffbe17a88255f4bded1f4479b00cabfa51ad80c9c62d910b7cf695f7e47d7cdbf482309e61685c5b4cddc4af338a3c183887b4e17b7cef16e553adb1682d2f3b87c757b261be9d4971e1f1fdec04d5ff8309b8ad2e4f7bff8e03168fd9d421af9942629dc708c27333bb48cc031705dec5b71c071e1780dc80ddc072f0cf34cd0ebff16a13caf8f795a70b8c5fd6957c0e3bc62a28e510223f353354808538628eee0f98f8e66817ff7e47a8b9c7251fffc99a2d4591cd73a8cc3e813d525c66c3300ef8137e3110b379d890f03a2c47e611809cdffa41f9298edb0b9ff9a855490aba199feef3fc2c18b905bff88fe17266de39979dc29c0e176a8462d0cdcc977b1b1da728b7ff0d793c7ecaf16866df0aabf5b2b72f78a5ff339d480f96494b831f8e66ce80dcc3eee45bacbf730d8b4ef3acff1f7b1ed450f4973bcba8e3d734076def69d2be545f8387cc4668383f16e67b7f811ef0139a383329e5aad94e89ceb7f8c43eaff940318e485b520fbc9fdef7f407349b956de119d6313b9ec2c16e6afcba1f39c8e77794feff189fe2595f7acadbd80cf6eb1473462b17f812be7ecf7874627f0b17bb))
(br 181
(pk 7 18 0x63989d793e7afc7ac5f08c327caaaf9ec9573c92e08925ede8e1fb2fc2357c9cbe4ed35d0ae7e1e7314b9f0aaf5014f48231ea2721889f3c33261ff6617bf1314bd408c4f2bc48bfbe51cf0b0bff56df62e7dab5573eae59b429c1fb18f0f04cf42e71447654cce5c31ce2a666d956f89aace7cacaadea11e2249b05518f638878ab6f7b4ca715fee390fac9e28aa999b7fa9aeb1cdb4a7)
(br 108
(pk 7 23 0x28949dc2e05ffaa71df0ad90338bea3c333fa4842ba02eaf01859dffe19b8e11a668f3291c4c0ef6496086ad8abe6549ff1317eabef6cf41b8e070cf349b10a5f1d9f466c916a3d2f9ddfe3b239f754c1e61f015fe7f877ccefd3ef8d50599bfe109d6f67739ef974148e2949bb15254dde68ec57eec153658908991cef0f936524e497342982ff1387c0766a931)
(pk 9 25 0xfa9b7239df0ba56b615fbedb02c582ce652f285888d451e2af13bcf61eceee385e02e29502f3e77aa5eae3b885e9276658769ded9b60a75a69ddc2db88331356e39ecef1e1eb0a7744851eba7df778aa3b5bee62e6f9da1792e7b1c4b9f3bdf73c778ef7680f9f4a8c508d2fbb249db36631defa491b37f892a04fe3b799ef3b5e4dbd51dae7343bdfe78a049b093a82892cb6a2f686611b9a94e6d45f75eaf95e0308c079fd38ed792be57c85aeba3b4306b14df3115516778f8e7dfe290ccfe67bb9ed1e9985e7208d950f76933f24ab049c4791eaa9c506669c80f8a6bbaf2eddc6be9ce6120bc9963c70a4463bfde1387f3e17513abd462eb69181c214d9e4ea1083d16d5679ffe57a8244d527f86c040f0087b82f30cc8f2ebd5fce6fa3d843fe293eb3dde97c9b01e1b1cedb7d72d59887c061093a885dea1f69cef3dbcae6d53b47))))
(br 203
(br 84
(br 74
(pk 9 29 0x3f20c721fa5594781ea78af19a5e43dc5523103c160cfc8b9dec702dfecb0197bf345b345dc33ba8aef7c02df29e4d7b8a59b3af56a8ab6539993344dfec2738c8a407f32a575bef569bf18658fc4058419cb6708cb1e89dc642e8b7aed9fe1ff7bd8ea24bcc2ec44913c65aaf54706381a6cce61c7b49dc333b47be89dc9b0afd4f389899452324745bbc97a638ab3133a2c4cee4ea1f44cb01fe48783b54ca32ccb7dc80b3bc6d8441bbf44bbf13f728d49f42a877d13591d7e5d0fa08f0effe4d5cf9526b5fe3a33afd17e1e3bd3a5d04bfc638312af4e9f4ab43d626a0795066e629998ef6525e9d23b8e19a54ca99fa86253a5d4db7cce770c732cd4fa8bdb275be6fe6a54ff5d6db54624a473cb854f0107ee3dc89b32bd6710780f32eddc19cdc4055265135f82ecebb3bce74f149f45c4ca99629e0d0bdd5614e31d759a5ee6425ff1913df34b537ce787f266af7778470677ca99a47256f8a45c5eeef45f2384718efba27b7e880dbe7fd13ff8aecba4761350c736ed8b10b14b99df7e4e6695b12e17be92313979494923353c5258f3137cde5470c5bfb614df80ce2f9da5585518dafbebba7)
(br 62
(pk 9 28 0x314a9ad4bd521d1ad17cca1accaad82c0e5599649bf62814e0fea4a8c71862f93986f253cc917e3c07fb8039ac23130f11f335ccd4367e56389d75c47ed845d669d64b89dcbbc4bca8535a1ba97dc1ff539ac49897ef6a111886392bd464f58e8b8759d5fe9782536ebc6462fae68c40418d16a8257fc4e2526a7d194cef28c85f084f86a7ed83abf7accc97bd51e42a52e81d2a92e473eaf497f6f68635f2ec1d3a7592f1f0c7f6b30ffc0464334f01c65cb0bfd36e3f712c3c2a9e4cb429f54f3b5ef57c0436fc8adc3c8f95354280aebd5563c89d37167107c631e02326aa7859fb580bfdc4644e07f31639a05f138f37ab960e9953efc193a3f867fc4d45c75d6130df85ceb09c2c12195135a929e720b1f2aab1e3c47b2dc73111e83d54b982cab1b773092a0613e5ab615574526587ced4582d7e05988264e99911218ec33508f8aa40bf5d2066f798aafbaf5d3ac9703a54ab1ad367f71189ef6a18fa8a492f5e64efdc31db01b905997a7)
(br 108
(pk 4 7 0x30d6173133e83a160e83def)
(br 50
(pk 9 22 0x16231d219e6732971329871e9782cf26295e61a7aec0e2a755cc31d7bbca2906cc48e1f23caf132561867c467924daeb49be1f27a23d689cb7b58f5b6c3e0e5d35a673ca666a6d47a9e0995309d632d261ffa6697899f497f948e794ffcce216291ce623bc946ca95d2c75127170071b478ef6b913c835e50fb967dc9e8a2cbb58e5d56d566a6d733c535af53bde53feb65d139dc332eea4d585cc5f34cd58e22fefbe4a335b47cd2054f1af339a39ccc4cd491b2c754a75fe6519515d06fd466abc167bd16f6b6f3b8086df955aaa47389892f61ae9869e47f321efa2afd48b29e3e0b6af261cbc6297f8b35e2bca470efcd3d77c62f59ffcb3fcca84e5e9e020dae9ea65e623dd66a2153c043356c652a0e0d1ccc97462dffdac5d24e6ce8ef107a65dd8a0c45e6b0d8531ce29452a7bca21731fd1ccb6da14bba7)
(pk 9 31 0x2557a9e6596b2387c420b4e9fc41ef139fc2366506f8e38fcc1e2c71d47b930bc836ff734ae68238bb8e5d1b3932c5857d8efa334f22e64ff02cc85d85cddc34c941a8b04a75ea6519df041ebbcb1dc87ed63e6bf2e383ef2f78b1f35560918fde1157b643d1c8795b8554ae8e3aef30550c71d1b6fd1107baa107a196133891acfbd51e4ab248f25649dfb7a66e7cb1f48db7cfb551be32e6472ea6c12a9777b5a4cdfcbd489e7f35c62f7a8b974ab112796afed637d85fe7f793c8e1ff485c7c1fa25d1d35cf2db4ab549c3261a1f3fd8552d532a49dd3a32a16d80536ba3630dfdac1d470cd3c7706ccb3ecd8cbf28b7ed6e26107721764f33ee8b7a855255487f7c3d46f6f3bc93527d6fbca6203cc349c192f986bca4af14426d6359824750975639fd529d3cbdedb18b9735daba7)))))
(br 119
(pk 9 34 0xc6459382aef6d5f1eb0267bfa1e09d55a47aa32f4ea789908d9fdc018b609f7154ba02fbdf97a87773e559a9b58149da718e19f6a98d4f0aa93cdf97c35807d0a2daa77033192b996b4d93a9e5ee15516baf784e8bfc895fecb4bef53d5ed71cce7725733052f9774e8e3d4188be8e8b0aba77e5a5da39f01e4f539dc476088f2f8ed66fbb4baf20183b44eefe9fc89e33e9d2562cc35becf2773e086a77a98d27809741d7688e87bd5aadf0ab2f9d8f58b038edaa61056b9cf91cce658cbe8fb89d24055f13176919f493ea70e816143049c7c06797bc0a3b024e9db096d52d69b318851656f4a49eb61101e6379271e47c63658a2632724f75ec50e87692c135fee15479fcbd4fa19769eba7d935531dea850553b0fb9f1da155ae1dfdcc132da46c091b7d961f7bc85db7a9b798a73b4e1dbb7ea7f2a7df33eccdf6d990f8246dbc6c6deedfc8aa97cfa32cdb22fb2c6c7d359623e0dd0a5f4700ac16d97c939a77931)
(br 91
(pk 9 25 0x678632b1fa4ef304c5057ffe68b8744a622ecf78aac9ad618255f3b271de361f388aa09ec40e1b1487d4f36f0cc5c20324f0b9b40a3b0cd4436a90feafdcd5794845a5620933b96c2f81939b6faad9de60a38476ad486c76238ed83cc19f034ebda6d0395e44f413d0898d7baaa617e2c3ff7df1ce54e73795c73699c553113a4c5457bacfb3548dda36f5555e6d3558a91bd412878639d4333282e8ef2731b78b80f48843e4e0bb141ddf7a9def7df877877c226d4c731e693b5504f3cb7e14e661c7a5576e39d68ccb3e93d9a02a469ee00c06ab3ab8ef58281c2efd6796299c1243f4afd74e2cd5640452c308c0bbf7334a1e02e6cd42c96261d4aa1e41f2d4f0b6c534e79feade9b735780cd5f956429c4dcb08def6523d9c26331b425c7e7c15e12e5b3655fe510b67855e18278e04b963a4adf9ef6dee74f0399ee21d7366a9e2e510ebfcbfa7fa94f3ee1384955f9492a81dcb199ed59f0ec2dede337f9c5061279891fcba7)
(br 112
(pk 9 26 0x3085edfdcfbbad8f148d8af5737fb08e8523d385bbc73f53bc845f057f859f2028962eecc23e40aa9d53ad3b2edf43e017c497055dad8a21429e55207fdc797f6a8ecfbb0d0f9f5ae0edcfb4e0550a639112d5fb9967d314970fbd4ef1547954cbe2adcf948de44afa075d335ea8f5ee7d0b80a154f36818ec3ee77e3343e1d3fb8b0a6c1b98a1eb548f0c2371cce30e192e055fae6eb40bbb2acba2e0b9cf9f25f241a61af26debf0398b2a5dd543b6da9187d85fa26a4e3ee3fd236784786653972ac2e66ab15fe903ba734e2a81d1e7d0b956fca5402c5f1d9fdb6afa14f20c1de5daa72eda555ae61a1f0ad87d844d5275abe9b793f9df63b97554f915744a2d3dfb48ea678371cca1742a66071f2aab482fd5da03c678582bfa3d6eb25cc35f01476d4a6dfd3ac971eba79fe16738d7c22a80b0a03f6cfa1f31)
(pk 8 21 0x674bc7dfd5aab1c32e11dab61f73472549c1493c29ea2a8c3f7791df7e67a54ba955ea1d5f995ef3ba9f1e4a9df0e89a86742e59dca9c353dcde5250aa3c8f247a176896fcb36d9e5e531094a42c33cbdcb6de4bca52ac32ffde1483d890a59e5ac054f239743ecd737f08e0ad423bcfa8bb9f33c5d795660b71329dc6dcf4aa89a9397e04608c79bd7483be9f8447a918a91afcbf953fb99ccfebfd90bb0c65b9b0df74a0b1debf61875cdcff10edcd3aad82d87362579f959a611efa7bbcc28ecd619a9e552e6bba7)))))
(br 119
(br 231
(br 171
(pk 8 21 0x9b00a39ec03c448d244e28c7bfa6523e11733db48b6774a251d8c48eed2cf3c4713937be253b0964d98937fe0964a0ecf01c3aef2f1e40e3b92cbd76926b48ee7c7ccf6d0dace0a7844f5977367719de4d599256144233d9987ed36ce277677b46427cf19ecf09b7b0b296eb3e65f51eef7cd9b56223ff91fc4f5d2213fdeb162ea042df6937867bdeaf69b5e276f3fb9e0117874310a74da3c1c9b1ae69f14b6eeb3ad84e01db0dfb5594ccd6a6cc51ec309c7cf151c964f5d085ae6ada525b7959294a6d9e2a3be893f9f215a7f50c59eed09d868b6aceb1d5269e3be79edc4271fc26de8f52f517ab288ef16de749d006ef892b09dc645a6aecc270cdfa7d0faedff363ac3e0bf0a4b88ee05ffb89cd)
(pk 8 28 0x11e619b5dd6236b6c25ea25e584aadbfc3e92f58fdfd258bab8e69dbdef19c1cc31d2765e3ab145540dd8cef21092949954f00ee39c56df4f7bd626dfed37cdf7372f0a2fbb9ecce93a71dc189da6c5bccc1d2425d3c0798ec44d84e691fa4f64781ca4d391fa52452ce2f01c132a258f4aa7b735d8d602cf19fb91e3ad5bdadbd24ca9543def0539bfb6321f010f7b694f7ca92ad6839a77534e8f0efde2a87707cd19c1796c652a7bc553ba3f96167deb077f9f739e3d86f7bda4af2db7874f265f509c4bc8e4ed38cfdd25eb1eb4d1))
(br 87
(pk 8 21 0x34e3d99d2b088ffa4a207273dfd69a7ac945a5ad189458a7bc198406eb3e8c499e94dbb9c71d289ef845333575ea58d6e7d0f0c745f8f285f47b481d9462a3daab64a47b631066dd17dd6e6df123c5267e58d55591e960913dd9770ec985247cf288a2ab04899de3dcb73e65429b36e359aa964e0ec6276a9eab59f73e879ae8f44d9e09396eefb8dbc948cf20fa3b4e0973e769dcba1554f0eececf06d21db30ca0cf20c4d36e5b1b1ab38a29c14714ca3a3883db1ae9cd24c067b6d838356706d2ee18e783e2dd9b68ed6d91d364d98b9673b9f7dc7dfad427938edd39c59d)
(br 224
(pk 8 23 0x174ed238bc98ed2fb4e1546203d562de1ff905bdf90d993cd7a9c72c1806473f6999cea7a09eab41132fab9f7dc878c63d09aedaa7143e671dccbef0a6d975eb16df00c2f0c73279b4d98f5becd0fb9f2accd4ddb82f61a4e16e87a151e8d9aefbb9f6f9868313a58238343dd562951385e676185598974761f75adf66aa78f32a3da243c653a75b7ce736f31492aa99871207e10d6fbb6f75315ea7f43f6c30deb49c3113a383883db8f43def7ad1cf)
(pk 9 30 0x17418fa0d45a52498f5f3ba6cc4dbd38f5db9a75d3069b7aa6d9b75fc21747bdee588ee62e715fdb274714f309498d1c247386cba0569f0cafef95fe23c5079a6138b093974df7f37e9eb38b012c3273b0cb3143c56fc5054290b6eaf8fefaf535c08364c732edc1b09314ee3e7d6fdd8bb367f0dbfad3a494754525c4a1e3b71cf61f2be8e517380e9e13d992f6b4bb0d6750a732e39ed66ee6fb0e3c7509dbe9553d1e7f7eb51fb9ce76b0c046b45f01ede18ed3ed8bdc4e0d2f096d50a51dc701d884f9a6db0e9e196559e11760df7610a759a55c7f50483817b381dea8f19d4fc24cffcf6bb9ec6551d26953d2f29288ea642f0114b4bfd372a33e6930148e78afacd1dc7d242f693c5a26f91c5a17b4a4a8f93ca3b6fc8df776b48f46b36863beef7874e73fa8bf3847d6f8edae1fb71c06edf529f0f1dd45f76f98357b9cee7c0d24770a193ab088f440725cf83ed73c57f1b545ad27cf))))
(br 112
(br 231
(br 74
(br 135
(pk 7 17 0xeb67aeddb275d6939a5967abbcd75fa0ebdeba49e67de91a919db1601f7beee5d63a964d938b4db1ea8976b13d49cfa75a4ef631b6edbb2c469c25749352659258c937649768d5c9a1175dc273a69d3ad72768b56dcd39dccebf5252a07167e3c1877dfb760327689ce951399d76f5865f9277ef2463b81a8ae2477e61ebc22ec5)
(pk 9 28 0x659da733ec7a5573cd2bd334a81dcb71c9d3275adbd2f1b789cecf1733ddc6dd33d23d05e7a4c97b3e9e188632709cdf97bd74dbbb599ea25599a0c05594cc2b3639ae5a66273a47bb9cefceb78a9ec519f24c37e4e0c509f331bb445cf5757e7b69e66c231e9dcaba4621e93a15e0d01e62a106598e785dcd27ad25cbb5b9b18cf9d42b092e444a481e8444c95aabdea4b1e9e77fdc47adbe7a066d52def7df9f1da9232738ed132ea66ff16b3f98b618e15fe9ce6335ae957e0b93513add21ae75e685e0969b3e4ded88f5d323b527fc139203a71a78bc29d09ea8c6dc7e6c52a754791e833f2da11aaa773af8be7e6966e24954185d2a673bfbcacfdc2ddfa36f4f5842f9e620167a7ba5441881a51c4aa5449716b34a9ca9fad6a92fb6e7cc6427db82f7e16ca80eec9c175d8ef9ee2a7afdcb08cfbd14abf2c524ab6327152aa2955366338fc74e690b930b))
(br 50
(pk 8 28 0x6285b9db9da1f2dd7676d6f36ac49825bfdc1e5585e215175a33ef53b5f94f4caaab6cc554f251e94f1af9ee6625b87cc515449079560b6df3e7b413dee0f4daaaa935dab421b6dd9afa6119ec2171e499b30bb99e337308ccf326ad1288cd547acfa5664846f555546ede43ad2b6e2767b0c3326c13cc9352a78076f77160f2643ed2c21603e49a4246dc93bc9925d63bced3100f92a9011369509aed5c385026024acd35dc747ac573e65d2c2f69554c69e9b563a1544ab5d)
(pk 8 28 0x7875089822549f54d735dab6edb4d9eb42a895660a4b0d2f763126ddabccd2ef01e1d31c59b6928f5f75fa2c9d1d628523629e6b6608242f69319d6fa30d3ea2cc122c9e7a34a13dcedc4ed5e5c12aec3aef7f73c076e7380fc27d7313988f29d4d9eb6ad08623c9ded751a9176ee9ebd5cd2a72f4a89e6aa5ba2d9e7780afdcb8c4d724d4b6d42d5d388b3180bfc67d63b4a55362d6d9b4f22735d06ae8135faf5613bd3dc2abc9e69e162d3d1daba793ea4638443b7713cfa5f1d695f9e462db30d3b58fbc5afd2f81e41a630f8c51e7907615b66bb55a4ec2703d08b0855308089edbfca4673d3aed3af7f3e13dee5489dfeeb5ae4b8b402ba97c03f9f853fceb4264ff7737a98cec9e988dbff16a6d529d1d89ea9cc07989e5fedb31b35da69c3b27bf0c5f6a7)))
(br 224
(pk 9 29 0x7f92fd3db68b58b9f5dd2d86e6cf16f2dfad304a470a5b939d6c7a05f1dace7d8cba08d62ebd16857e5aa97c62f5a92eeaa05c0d6e52cc4ba83476b31862cf4aa17e5dda73e73ed75231b41e3117807d3d86c27319ac59e6d8c43e8b9218bd5fcd52a86632a5b6f588c7c5854f156b3f876e35e3d25e6ae752589588c4c6a7c90634f54ed98614e39e0cbb5956059cbaaedcca6a11aaaa5938fab730e1463f7bda7ad2536f5bb01a96169639afa2704a6c4d743ef534f72c2f619fd36636694f2eff9feeb23cfbcd6216d869b0f9fd1f76ee52c769cd9a06c3589a8ff2f15eee130bb7629565bc29b4c371632972f8bb1e95b09ea9751ebd63fbd4d584fadb39d25d63b6a7139ea61b35531e856149679842ca915492c697c4e76a3d75a0f1b67da59ae6aa9cc45cf92c72ddcd5f31982a14eaa7543e2de557358e31a46925d3ad3b3b51ed106b8fff749a583d04f679834ba19e97baf9e83cc176a3d1b60c237bf9f1562f75a52c7cd4b7631ab0a5d47aeb44e3135e88ed3b61a1f7954ba6d35a9d044925d1367956b1f985bebef5188ed6fa7)
(pk 9 30 0x47b8846f687d5f2c6dcfe3b4923c9c6d13dd817c732bfd5b08f1230e83029760e4bb967f939ff25842beed89e954c80d942371f3401d46a734646604ea783a96715e2f19c24179329ecd77007a7fe44d17df77a9fc76ff19eedb7b892f277bcab1707ca4d3c4ebb759639cee2032701eecc4ffd2328dbc1ffe9c8f0bd3352c047ad8a6a7d7a9b42369da6547d22fbb4771d9de7d311dd8a549c4bd4650303c924fbc75a163bdb014af98dd80ad3fdc10f5a7d0cc3f7b8ed60d0ee95aa1f45a4938273b6680bad03d85f19f39cc1a75b4ebdc3e69e2cfb76b34e0f93995ef01b179f02dc5844a6266c939c054b9eaeb12ad3c9b54851f1dafb48f3c01d9f53eda3d2bc7f6339f5d0bad2cb6e69ced5bd499e5deb4a59375b614f4d3877fa494d828cb0a319385c27d20173c58fe079176ed715b5595e67130b9fceb67a6ffceb48bf6e64324ae380f8a6cafbb80f3cdbe8dd80f917037a9cf6edb7f3b50ad3ea842796a550bcda32bb5169b7428c6768e8f9167384c9d63bfdcfb6d2f87daa6ba147f31a16a73bc3)))
(br 224
(pk 9 29 0x67c87b5251db27049b58a4d3d996b1d5ec17a553d909aba5bcae68e27b8691a09e6a8f88ec107e1407b0d2155202755099d5f7369f640db470bb656752f5358b7a96e24a0f19f413d0a6223b65ef36a2f99c2f516aa7afc8b787d0a2a862365d09cbbcf836176aa2c3ed7288afa8b39869469191dab3acda8786cff0245fb5ab863d83c3e0b2a45d87a881f4f1ea2fc4272928988121b4cdcb0b92462f2c171ba936bee0782fea54e9c72d8ad3c58368ed5e65133b9b4e774bf36dc556892a2f2ad330bb4e54bcae68be8b7feca14e636e7cda5d3b02f254f43c52a2ff0596f86cf24eaa2c25ea50f357a9d99a67d18506d567366cbc0df39990acfe7c4ab841f66e7d989bb77b39a390acf03d0f669fc52b3055311ee891f6cfcabe5ba54da9e2de1b2ac1b6d4f548c05ff69f98794f8513b6f24a78ef6c17ff30e891d749e974763e42dfb218bcdcba9ea9d247ca88c59e47a9429aada1ee57d74eed)
(pk 9 30 0x2891dc4a242d2999b5aa4efe9d9ae8b0d9a5df9e02515d0e82e693b77266037e72c0ea139dc4162d36b4a51ce62678f8ce999ff1ee7f08c5188fd9abde155a759b6f47afe8628e332fda66c7f93e69859a9b0f97462e2e7c957e7b01c9c33651f9cf28809d5db7b08db23b4ed09e32c770a0edecfea90bc2349bf1522eba1dff4ce30b39b79e935f19c2eb30f58bdf9b4eb08d2f1edddcfa50cfa71770cd8c3a71d8152e190233f4e056b82aafcc4628fd3c5c49b44a750246eb00f45ded361f1d59cd3d7e9ee22718b35a6dc7ff28e7d944e7f0cd9e739a7db1fddd5b3acf684a6d2a3bab3a5c46d89da7174d8effca28f4ab2bdf736a542f4785c034f33b3c76d27766a6dc4c8273bd52886665a54c34f1d9fceb4da39c4758249c7f0c69ced6e312fc6227e269d6e316adcfe138ad643dffa4d23e0cd0f353aa9e1d7bd2a8f36ab262b4e1b4a619b29))))))))
(br 174
(br 154
(pk 9 42 0xe6a7f2c89ebab76da94e473ba3d39635b68ce1933c5f77c9def73dac724f32d6e19f5ec2f9cb1548e35a7a1da476fc7a230f71e99f7bc65fbafd08becb7bbdfed73e29ebabf7dccfc71d1e5bdff25eefe075537e956d67799e729553db7160baf2477ddf9b1cf911cdf3bc67d740bec522ff58a7dffa8ba3bc0b63b529e3969553efc3c89f37b465c75fa7a199ed4f8d5d422b727bb65fa7c8bdd75fca7b6b3bc8e738be5c1999585cfb35528532cef71ca9a79fcee6a6d315ae2a78d314d56eef97dcc66d992dd94ce7f4d9965ba9f53b21c7a792aa919a23b10f2669e4af1cb373671b3cca7bf8ce333915997f7e58b71d398777db61a9971d3d0eca46876c6ef9827b3661513cfd6f680abe0577aebd4cd3d84663733f9d6b2df96db7c52bf495f5bf23d542ce2f0b89ec0cf0cf6957fb0e696f7b9cbd426ff4d82377067552e983be00f779f2fe7f899825d00fdf619ed9efe4dd3ea70a7b5a9cc64a2ebf9dc231e7af7a9dfb6132e9cb3cc125471be52ff3bb36fc26c669e15db31b8bfc2e11a151bb3a6309a77f5534f9711da62339b4fee676cea99ee7d8639f7d2ab339365c5826f9c99f1ccda1d7e4731)
(br 157
(pk 9 28 0x6db7d5b3bc924d5f16cc35ad745a58f9796315f9639ae2b33ac8e6181d367f4ccd57e311691f9a1df90b8a5eacf10e2e8f2f587615bc96e5969cc5403ffa4da53990acd9af685b591d916052eaa76a8ef7dcbdbcb79980f2b3965b8ab5477867f59e77bd9b41def990422d829e5b27278ed556a33f8b38321c7b30b0d9c7961f33ad0e43fa84ecc53cb21f3cb5a6e9e149538ef02bee49f5f0323b077df7c9adc071dc6b64b580bb7867e4296b331c54b8526bc43b712b238d4fe835d0a66c3bcbb8606d5713acda2e9abfa6f3466e7d98efbf11dec38a5236958ca6d44ef8435df71dea0791daa3f9d9754442bf7161599ee48214d9d699bb9ec0e2b1b331cba7b33cca8b53092e4756d36217f8e1dedb7bf503baa815a948f6bddfd3c999ea23513bbaf36876d4b59759a352b4917d3)
(br 139
(pk 8 22 0x7122c0c7dc2c15ea4588dc702c2d991ddf37e48d3c20b470fe0633be9ea4a1da60f37cdf35cf5cf5ee61a91cd99f7856ad3dd33553d0b11dab8d13fc0667c34f11cd799be59e9df8325b5ee3bf4d0e72c292a26bb54d5b64a7667e78852586d5af76ab0e99b70e9b011922daaa95ee856ac0ae59282c9945ea0f2888c2bf3f8e13e6515f8e8e59cc292d58c9abf2e61d01e2b7d9)
(br 178
(br 62
(pk 8 24 0x3296c0cbfd30592e2ebd81e1570bb6cf713f94f0e8d64101735fac58784d3132de3b217545bfe58c011ac63d3bc249e6b66863b6ce6b13cdf9cba0d49f91dabf8752335d04f24e9a5f31b6d6e9231a77f0b1a1ef5d32d9ee22df17c0ad531431cc61e70955a969dfa3d46b6cab1534cc11dafdb6f283b0e6212798904f646b6cf2635bb0aeb915faa8d6a91d99618e33ea5e57bdcd263d2dd8c41fc831d8a558147beabb669989cb51ccf6cdbb5927adda66582a4985b5794f0b588ce0edc4b5b52324f75b5530a27996a9d74aa806059ed318d4edb54d363355f9728dfb9fe0367006e70a55b7a1fdaa936de57b0143bbf0af3f5)
(br 106
(pk 3 3 0x7a9dacc35e5)
(br 74
(pk 8 24 0xfbc222e8a7c225d017b7e51c03cc15ff11d8c844554684202f88fcc1a1d9e26658e50ef60ac6909ec108e2a73b278fbdbf96f71f7aaa0d08e0447b742b35c513ca9cef33e4ddf88e8719d37ea5ad9e9d1092a3b97714f41af73297e4166b8d4a34cb42ea9250e623ee619548de66aba4143a3d7e4ab7a983be6b866db8a8c3625d0e95660ef84e9e7b2a7cf2f79239f54b7f285b87175867a1616c93865ef9e35dde67bd8cb8477720a9cd3c5d8220a8d6d439a9d854f35df9b1c09786c2618ba0803fee5d18afc8fef3b846c329f045f93afb4a9cea1572c61fbfb418c5f537cbf43352a7a6d86d737d748e08fd4a97b11cc2428546ea9eb0ebfaa9f73d6f75599e72df19f5b9debf1dd3)
(pk 9 36 0x17e3b6df73daccef6847245fbd9cfa8dbe1f963cb287ae1062a21dec425d0b04d7614cf196a79873f54a9c7536cd7139429751a6561e98c221227996b75fa39eac3aa5d469851a3a4f5ceac61731ef6cc34c12279cadccb5fa394f5f9557232f361ea9555d2a7b1d1a6173619747783d21c64c35d15533cf9d5d3153e9d8e2a6aad37fafc8363469a3afce42a8bb6e3a29c003a9dece5d9b3eaafb995a68ddb2ea39845befcbf6588ff9176f73eeba650381ac4fbe7b9b3563b6f79473b6b056fd39c3b8afc7347f53d7555ee2e8e8ed68279ab6e46b0da93eefca09e3b58b79069c9e8d2e875565fc287e7550e8e2dd1d6206dba9429b68d5d355566d9627ca15ef39fb91a3bcb96cbf33e1c8aac922fbb5b71a844424ba5f4299ac67f6a9834cb7a9b5d4fbe309acc45bd4982856f99676b55ae3082f350edb4d885248ebf6f974f6ef1beba9ea3d6da5f175da0672fc9d5ef1892785431d7eb5))))
(pk 8 20 0x4aa9fce555e3f6a53a3d159fcef36fa7aeb3cee5b9e54706fcf5e0eef853d2f267f83ebdbe076785842955ec06a78c4231d87536471841dca5500ecf1df5f0a08c8407df5f80c57ffa65bb981c23168e5f39534f3cd39e9cc07078636faaafd6e7ba79f972df2a4f979174af67b8b340e0533f4cee15f4f061de0d4f6cb3c545d3651b6fcc4132df97232cc410d4bee38902f9827267b6d969e91cef3b794656995e7dc1efb5)))))
(br 190
(br 62
(br 116
(br 22
(pk 6 20 0x3096ee64e8226096f0afb8e8fcdba1414277954e065c62b43822253bafe5a9e150116c2f619ca8b0b4af9263c7a73f8892acb7fb9c65ba1b9f3ea3d4f40a4e7987a2ccb)
(br 106
(pk 5 8 0x468090b253dc8d49e2ed6f3cf952ed09d82c3137901394d89d1ad7)
(br 80
(pk 8 26 0x3fb86dbcc73c885c4c13ea3d057f75b9f4f2923432090ffc804b796f0a554e49c013ff3f28829f54805cc2587bf996a96b8b716f0f98e2754bfe982c6b8afa5209f4cb4289d526b8045ded05b8eec65639a35d240bb279d6871f0d2ed2b89a50cdaedde5aaa7416d93c73856bbc53e96eedff0836e629f4b72721735b2796e8d6082cb721a8f127d523a3fdc9b27a7c86fc90ad71f4b785bebe027fb2d52e4f)
(br 216
(pk 8 30 0x7c340d17d5f215e5e4f61285cd4fa9a269ddbf241aaac7018cc56430b843aa90563e9b7062ffabea90cc9de2fc9820338d1158ccf730d5ef6e13e118a048243428289353162845011e6d2198d3b74a6bd548239c3d0d0a797951748c19512d82d1e9052f1d23462939a70a1d5ee0b45f5a58e269f079358c4d14cc0a0e96cab794336975ee7c9f45bf2b1d1eb93db27aa732c58f6e7936b222576b47a396287fcc7aa828cfb4c93dd6a2ccb1e6a72a74f90495a9db)
(pk 9 29 0x7d08c644c16ed2de13e82255a4ec9ebdd554f73148d2598e02129964f76d0c4e6d832df1e805e7d31e1e13e87c7ad7069c3ddb1e85bf6de421fb673abe271ec29b6e7fde2aa5f2bdd3dda6ed13a144ff26946b0405a936e2c2bc9544a7d6c27cdd44cfb4cc57ef62b0a142d8ea2a35a66f6a76089efe33ed54d30a8ce1e0b02a3cc95eeebd3ac5a90e38a89b0dae3178cf6a7bfdcfa7416315854f2573ee4e5d1fc894e3167a7e44ddf20741121e4a9b6b938e49ed1613eaac9ee90fff91cf8c5665256966d550c0cbfb8d855f7fa6d1a98ed287899cbde82317ded517e53d138e93d0ca1866253ac77279529fb736c4e8502a2d1a6dbb4cb49e15b62927cf43afc9b6c26d621eb4277954a2d6e6180b9ac5fe72e353c0aaa9dde25ed27d5b694690daef78ed3bbde1d491a2cd73cade91a14139cedd141)))))
(br 46
(pk 7 24 0xc36e34edd24fee44bf4f89fd050f0389a88668f4546162bc8b127139a1427b4898676fd7abe3ecf6c9ee6182e5089e5f72c7d2af8662167a4b9b184e760e2cb73e625259e87ac73ba3d3c8b78fbb48df290cfa0eb8a279360aa9)
(br 154
(pk 6 17 0x30b4fdccb2ef98664a0bf3c05c239ea43b78c627887fbb46f94743fc6aa6a739a3d7d3131b6ce79a7b)
(br 106
(pk 8 26 0x3c89ec22eda915fd33ac85fe49e7380e798234a5e27fcd952f6723d58ad2e27bdb0759f0a20aed2f58bfc4a73e7927888918e850173393d98344827c3c23d0c772a91098b2c36d27bf24cc13ad1e9281939b621116f6d0f0e9ae1393e412ed6f3520b266db2c624bf715389edacfb5619a9e29fb6d33dc3a87976b8510982af80b9c91b6e4fe12dc494c5795cccb24f3b58ce234a3ddb554ed7dce7cf3da6c04c66b98297de573eb47ddd6a4bca19928857c819d8eed6bb79431c4d0f27794f517ced2aa620424e49e8be9ebca44490686626be52f8e9aefc84e143160c6827cfbb95db4c945bd1ea13cf24e20c284fd694f75b248597dc76cdb768c64213b04d71f)
(pk 8 27 0x399cc67876a5feeb45bd31d0a94e64c13b7013ee95c9cb4a7494d70ccb5dbb0a14972a73d96397f16dfec2a10969386790125139b1c9da853059e024aa9bb0fe424e250b0625a6d59eb13076492f9da9e2493ad0213213ca5fe507f216782da63a4a795bc69895b42e6a2c2a5282da6adbca2746988e25851e9055f67b34ed7d319fef51c93a5f3b4e71889b57d25c9da4f7d52f9045bc39d2497b7271e29289c96099a1675a27048b7a49da0b253fc68e9ffc409b8dab72eb53d209da93ce77198e58e76a2f8b7a5f79678f8133fd1ae4ed1f60bd82649e295d929fc9f274c745fdb)))))
(br 26
(pk 9 32 0x1f608e3388fee4a5667119bc9e92cd066f669037706b9d059ecd69933472d6dd8f83e94836dc1dc2cfefe96f3a6303188e93fbe7e4823153d763598dea8be06e7c670c49aed9acf37e9e63d373a900b681383ee5c74c98f24f632f34d33054f3f8b6317785482e64a13efdba35450a89e063859bf1abb18c7ea71f217cbad188e76593e060a01d4a89de4e54b6b3044126c045b5249ec666ddb98f93f9ca152471df0e9fc1494f1dd31dc2d441f05e9067677b9a6b161e6abe1afc585808906913cfea21d3100b7bc68ea4a05bb00f4c4ded36a550f92e62747c25b90d684e2eac8fa8a1eebdcdbe9fb7fb8ef7dd0c21f6e4332c14956953d86208157dfe31a1ef9ff8431a0bbcfea3527805b58865bd8e8554aa77940c4b39169fd740a9cbd4ef1c9382edd24c113368667b5daa767a388dfb9f769dba14ed36bdee7d48c8621aeaec6f8b4140486c637c5a0212d8faf3eedac37d36bb05d305b998831012ea35d6d490d7753825b93fb93c3da3bc8ed3b09f6d8752f2aec52b367bfcfe60d7aa5f5ee49e7b1c6a59aff25735d9fcf6a9cba97d48c9cdac5bced20d3046b989ca4a7a84486659e50a3b6d99f)
(br 78
(br 74
(pk 7 24 0xc2d32ddc45bfdc02e13feec54f41741df794b74373bdc14e14f85a66cddd9a6f676b6c1d3ade6616284ed3aa913c0567de53caef09cf64216fa9cc68e25da68d23b0472653d7979b4d4f3d6fe92a499cf619accfe93eef57d0a9513aec62b044b89edcf151c65e15d)
(br 206
(pk 8 37 0x71bda15158e5dc777b433588a576022577dbbca5bd5469efc22a4649e8d3f2853bf2790697c96ec672ebc3277939dac2e82f8bc41a2713d93c41a5d7279847fdf106aea27805f8f5d7afd138638bbf75ba7c29e822177b9b3d1a2de726596e8e7d7aa165f398ecfbefb043da389dbe8613eef616fbca1506b1c4323aa4ef429040be1853e8e0b3fcbe3b9e9767f698ec12f54e8940c9cc6768f81eddd9adf3b598d246e67249f6e273d69d1d93e0bd6ec11de8e5d1490d8a2e9f709949be6456e31df4cc20cf6bb273b53a695dcf4270f9065f11e7b97baa44eeb4c67d1680a1476b2d2f9279ed0ca9846a7)
(pk 8 24 0xecadcf99ceb6144e698731ee58553a7db3cc88479198319a0e112a44f2495419c7ae7dcf7c8234cfe65dc7f23ddc2f0b0ef8c69a0e910bcfcf4b702729fbb981ef927a7b9da54bbcd3db09d1c148ba09ec4f45c2f03d22a77cdf14884c649efed70af96eb5e53a7ac167737c1a5407a5fd8c5210998ecc27a6779becb3ef25742dcef03109eec701b4de58ad22ed4e637a8b7839bfb5ea4eb7181b6c4292bdc834c1523df32d3d19865a493cc623bbd3d13cbe7c83127ac5ae76e7177a74e23e844050a3b182e53dbb27c099efb344fa62ff730a3bde49e7df4af743)))
(br 106
(pk 7 34 0x31434d82311799e0ddf2878ad2aa2f2f7bf2f537c31cf737e4e3417950af58f404666a544c1a97bf287bd40de4f42fdc54eff5a18e1a642f2d4a4f3eecb0fb5ca918cbe7b37dca7a09d4928fbd4d11881a14e49d2485630ed4e42bbc14905eaf2eb40d450f3186398a49ed265911227db20d18d3e47)
(br 30
(pk 7 23 0xbf566ff4eaecda878d6f79777c5a29e82ef2fd3bc9863841a927276ec5d0c798e09ea7ee66a4f18adf608ba7d21019b157752627ddcc4276975c9e0a0cc62f23ef0f3bd0c12dc87dae658123adb)
(br 206
(pk 6 17 0x85334fcbd5ca34f5e2df60a5f23504f50492a358c63a9ccb314ed6f6bad7dcb726e241616fbc9e76ac732db58e4c4417d0e4cb7d6147)
(br 96
(pk 5 14 0xc1724e87b5619bfcef7d3b482b705279b73db3ce4065bf098c9f)
(br 82
(pk 8 27 0xe7becf5d90f05066cf3134da4b119c3cff0527cf7a0db953cf9a42d1aad8b79deba54c7a00a824faaa4c7016e76efe9de8f5bead9e4f9879eb46ae8b7bb4879de69df18f5e15283be97cef4687d8c632edee02f5a2dd75cdfedf1887cb70575ec1077a5615982c0c976fa9ee68d16aed23174ef65842d98cdffada6d528d5d011895560a63a5f0fbad32ea711a4adf32d3a76add8536bae4251ddcc0ffcef53d845a256f9dec24ba6c034ba748c87db9fee5759e8d5ee023141ad7)
(br 92
(pk 0 0 0x0)
(br 90
(pk 7 27 0x8f7c5a7133c16ef867c404d5bbea414dfff1de02ffbb7334c8626834e52f7715b8c0d63b4d86156689ce6082c7be040bbb4164d31c9b272a613da60a210980d7d6e69878044b213cb441779cae89f21a9e6339737fa4f37da6e61981a886382cef42baf136087c77988e588ceee6bb390bc0c9b5dc27bfc3e3104bc89ba91389884e77f92787c62fed7)
(pk 9 31 0x17613c31c82433aee0d6951095758cd2054247a2e97c5bccb5dbd45d2716876aea6dde105de93c69ae8a79916b3d4453be18e1614989cfb89be12efe9dbbca18eb337d862d7949f697158a0817d6862d325cf24f0c866b1cd336ecebc9c65a1b98d29bb7305fd09bbc05a6bb1390c5bd76a469ebc245d2182c604fb798e65bd44e3112c14fed73c8cd0caea7425ff14a9e3167e98ba8610d75cd8c713110bcacd5db998d48dc9ed73f9ec699ae2e53d753a7347ca984ba0c064202992a61134c0cc487639a62eedcfe739ec624f8faa4bae643609520b83e77e98c4029f19b1c945d4342218b93c834c6daccd617934da57bc9175c866b3c9b2ea509b3dde734ddeead9c8d2ba040be9848ba9f26c18b40b6085ae4f12a6ce758bfdcccb01033931056b9e524e6a79dc0c06e6673b93e796919860aa52ae6d72e824e4f2648763869b7b1dff7c28931f54e4f90cbb0bf7)))))))))))
(br 206
(br 102
(br 124
(pk 8 22 0x72853f8257edf3db9f20afdf57687b0b68997b8c8f6291637be96d2571cb11982c3f2db3deec4a65bedb841a24f6d858d37d6e096d60c35fceb50dbacfd4bb0cc12d5afc623bd90b717c35ea19aaa58c9133397fbee382a64875541c231fb21c5c871780dbe7384393de909f687db8c767b6fdd8c3be3338ce51e9074a3c15e3898c3727f320a88c198c8be745f81fb5febb04b8e7db4a74f68be99a415105ca4b322b4385e7f4660315866bbd3257185c6f8541ac59ff704bb8c2ce75e06bf20acccba42e39090ed29d780ca51ece88ff734bb82fc72dc6387b073d01dd8163b42b6577c69f234cdd9386b96132cb31325608c2cdd95fbf955d93c9d77a5f43cf63082c0c06f6d3b778b7bb7c856c9da3d23d1)
(br 112
(pk 7 25 0x1a53d7bc64c531dbbf23adde698d065a62fbee8f5ad25f198ed7630d31fabc5217c9e04c5dee20d6d54e5ee926b5c6e3a2d36b7613acf694a740b1797be934bba09f46246aecef4598d7ec151)
(br 185
(pk 7 16 0x32410ca9ee562e30b93d060c77da1c3906d2177182de5618eeec66a2fa0976f620d3ca7d9d117ee3b7184d6ace2f9971d8a2dde547d15ffbd0ae3b919f485cd3862d01304e70cce3bb794166275e15e629f3ec8890c663a7b862c50762acbe189098287e787b41690358ff7)
(br 178
(pk 8 24 0x27a21d55b79d186bb9d53fc52dda67127e7c9e53ca17f36493a6266fb435aa7a0d9869b5a839e1ad9d2ee4a9e2913f9e69fb531c6b58249aa91c6258f11fd53fc52ec53bda19aaa11a1e2a33fc5267ec417b5c8a7905861fb7206f2b34f76ea9c0ce15f934e3c168788eef0bcb7067b1b1c9de104c9e8c7b7dbd4f7f80b0d1e67312598396ed913f6bc9e36709f72f90e162de7fa9eb37789eceb4c2353d8626154aa07397b5554bec1678ec3bc6d1c313f747a43bb4c7ea189ca5)
(pk 9 22 0x3042e470a65eb319154dac72fa628b3181792a0b49f6ef0728eeb4c59a7b4bea46634296f06de2e820bcbc56338330bec551826419b1548c23907f33dc41b2fbb418931307d460b0a2242f9304cb7176bd41b348c9ef19fb4e743b887f1b9d1cdd9827d46989de20b690af63be5f98e428c48894932dea7dbf43c4f64b24a3f4c6de651e5b438da230561e589edf67782c8f0559c6d324ae33beec8725fa7ea338bdc702a59d8b68c5f711fd4fb1c48982da7a458becca578ac0e11866670667bc21571c07a419a09a45e09054e1ae4c86404360b79576c308def0cc15c263ed01819f1e9a494f871abbb728f08c7264154121dec1226e396207a4722f9db702bc60b5fdb9ed9e8720e969887e93d866f2a1c197f3d30472760cffa978ce8f45c673afd37619faf1186b6280608d86063343faf1fb5541297b8df73129f)))))
(br 78
(br 154
(pk 7 25 0x33c30e658b7f37e54f3fbc9ef567a394f617b3e98c959ae2853b552679529b0bf082bd3cd16808d6e180749a652b131bbc328dbb014c166b4dea09611325d1aafa6c2f549fc17defbed9076ddbc9e8539fd330404cb2a7eeeb44fbe17a5f24f0d9eea71c7e319fa6ce7b239862f2f)
(br 185
(pk 7 18 0x63297cb7391ce169b7c424e090aa0662347cf50e0ab76139873d139cb7d753605bbc12d3b74684e76fb1de1df813d9a736e8701a7cba03df09eecc105d282414b3054ca1c76d32535a97aec2aa0b8e0cd1e77a747611b8e5791d661317fbdf7)
(br 81
(pk 7 23 0x8727c27d0ee7c33ebc4dbe4e23d25cf5537661326dff70c8a8879ef19be4713fa80c4e324389ff215b1cfc89c63b4c59831553d13238fd984a4146423048ba94c3c738fc6a90ef1bf50165f0e4f05549f5767f60aaac5014ba0dbbc761791e5e328cba52592a7a99a3def58aec2ad34bc6504fb)
(pk 9 24 0xca45fc2f51d917e3da6190701c39a7f727bc77bc134705d745ddf698c8ccb7208764f76238c70d21317caf19b1c7b5defefdb825527b0261c4960aef4691c7615a1c980ece7a6721d76826521f48e50edf7d80c823f6aa82d2a846f5328c8a9ef7181da5eba605b5216c5ef5198180dde09125930af316e0e7de124b11938793d5ece0bb5a0beaa33848ab14e35b7605b4aef8e9ff6836f554e5d37eed5537cecbb41628ca0b0460bd9c17034d81ceb09f99905ef8ac27cf3d85606f7e9823b137da7a4b11f7a419c7ace1c679247bed3325bbec11d55624136f08d5501589f660b9b3b14dbda45d1389c96df491d9b7b14d691e1232d3c82d34382792d0fd79fdc829d4f58b8d5505e5518b1efbbf2074bc544f4e2830a884162667699cc1ce631c2316809c8ec19d8a5fea1a79a58fbe87778efcf34dec7f72e67d9bf0a5bb7cfeba3bc9d1a15fdf273b348552b3c68376066cebb33c331795e09f499418ce5b08c67b34f52f4f989))))
(br 86
(br 154
(pk 8 25 0x11dcc0ed26758b0c471739ff8c2f6171995fe31de956697bd52432e30aa4866118856ec30bacf4c2677b64b5ac50aff8d548171310e9718cb655b42aa44b1b9e0ccffc4173dac3d310a5eff3b85e01ebfafd1680ac73466e7b0c04f6a169337fd36211fd2a9ef14ef762ed37c639328be01697708615ea17549de0bd9a3d6e75ab75da3493ced3bc6789ef69198e44afecf7f498d37207253bc235baa56617a787dbb38a54da15f9e6108bcc42b1cf1824bb170ad768f33ac5fee336fd2959a9dd2b37e4ef54a85f0f715a9eb11c4b8c4243bdefa10994e9623305def69092745e195de68fc8bfdf9605c981c568708dc73ed3a4699dc7e369651cc5eff1f749ed9bed11bccf1264739a210f71deed0f2f5d)
(br 104
(pk 8 29 0x3d49432735ac1bf20bb48c949a53e031ce98547d937e4d38534cfd9ce871db24e7534434a50bc65c87bbf84bcda6331cadeec2672f569a75821cbb4cb3bb9e782c1f6a2d277723973e2908d3ee67ad252aec656619aed649e873b34dcdc34cb4eb4a66418503baf011352f57e40cd96d3c352f10be49179a78e27d9465b3e78fe4c640092f0d53c4ccfcda76e0aa057868cf85e09d2515b98ae5a482594fcf1c957d4643b6919f4aa03851316f7acc7723933834ec2371d523226d3ad99e73e1a024b9ce2de9d4289aa582690b1375f2a64a74051a4a56f4cd5a765e393225b761dd908044dde349b529b7c69a498c8c4927820e96ae6c1626d34e9cc48edccf136de3339d0e61bbf88642e8be17a1c73f9025ec9822159b9bed25eaa97d)
(br 84
(pk 8 32 0x23c424af13867759a17342e17994648e75bbc7f79b622d11c2d0e0266ff9ed4f1ed3643d99fc8e4c52037269d7c03cc2b6e66c3dd25760b1cbdb64e67295a7a4c315b3122a873db4808662913e221f364c70100d4d3c5a4dff9b2a9c3167ea734afb34d20614037642a6c65f90b6cd0e1992c25946b6bb0498ae47713d77d23913a216df628f93dd79f62a56eedf94aba00aeb4ce4c373263b90b932a4245a7f7fa1419c31de0780f7f0136dd89d3b68aec19863331bc509ead5f397304e683beaa630cd52f155f168082735a5cce56b8d)
(pk 9 24 0x24f2e99eed3fec4cfbb1484f98430eaa8cd7793a97f257c4de2b900fcd2d048cd73eb4945226046690b4d9e29c25d9cd76bb5213fcc7349e4c16cf3d808ed494a33b97e4ecd23b68cc7193e85d459abb0cca35262a3c16f1551fca6391c65745d1948e59e9ebc52322ed1617cb614f26ba2ec6b3d9ae233fd86596d37a97607b56f27a84eda227c6632079a470844fe6b0c0cb5ae9d7d54cd69819d62967e10552382a93f511df44bf4dc44d84527d7b7f2ef1450682585d79da29691927deae50f08e51cdd3145ed9a4a4c5de610dd807ad05caf0bfaf0ba43c7105445692c0dc6e5d4a703b3cc85bcba197fe26e2c28d7ad111ccb4dc84c7779cab71e805fe2958b0d9efe8cb9865caaa4af54728fbdcfc3c4a392647fc8af9c80b0c1605d9cda140f00f5a737b7345275b767d251daa2bb0138934b6893cefff933d0504dde27a8f5f70cc72269f26c7b96b0504bc9ed95d0ff415d2381beee7cc55da51dfea7d9c6dacda462cf3563bc50499b523344ccb058708649a71a7da8929fce5cc76c1))))
(pk 0 0 0x0))))
(br 116
(br 124
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 224
(pk 8 23 0x398c8b7a181e6303a1da697ade9e0b619c8152bbb3f20c771d6832eedfc49a62300cc99c944d0278873d43bde16b84f9549673178ed0b87976fca0b68d31f975bcb69aecfa4734c1e8606b76d6c85bf6cc539d231704d4f3297bde5db3bfd0e29e2e0b992be547dc4c12a94f4823b438cabe2fcc330f02c4365178df27f99061da4f080f6ac0dcc42ad9298edc07aae14e642b4d282df720ab6f69ed765bacf86977e28cb851a474dd11d6acd861466368b)
(br 86
(br 204
(pk 7 26 0x145278d2ab0156cef4389aa7025d907dbbec90e9559ec5a8f56d4b75eaadb9666492e6127d1caed5b438504aab54e4f4855b04b08ecef850e68ed97ca6cfb04f3140baac2f47a8be0be03d11275e58c2bf23b4a473bc4de4f7eb43824ea6ba3d75eaa8ca861de42c68348892758a3157c81e05f2de5d98cad99d6656c550e0719d7677a52cfdacd4685be6cf60ba269d3cfa42fbd3ea9)
(br 252
(pk 8 26 0x30bed66d30108db6c272e9e2e9b29fc647959cb775b9f9a20b23c18da7d98e1567785d205e015d8b8b60b12e90c76d555c606e3a882806e59d688cb5da1976ee3bade3c7da540cda4373e2b7b4eae5846dbd4b47bafd223d9717c17f783ec2fcc1672d357c17d2dab771d1e06a20f9e87d853b8b51e178ff5dc2db8abd221b8d4f3e9ed2f0bcaf058877606a20a15672c485b7199623ed3d1ec303737e5d7d49251ebbc32e7429d247edcb053bce735aa5b6f4382aac9f5b6fe390e67a17c16bb16ff27d27663841a0bd7a3d7eb3ed8a0af67e67fc78ac77d245fa7adc1606d7)
(pk 9 26 0x2ec7193de58237dcaf47aff7199c0f4f29eca19d300b8b1917c2f3199ddc61659da8d4bc2f4a98d9ae2b1a905f4a1addb4170c931db0aa42f698f030f5accb3a79dce61253eb654f5286c203dce7a0b1df48eeab2f907739d3cf665b4a1846c2da9f1f602670600aa416da7d47a2d5f56db3763b8500fb7199de02b14691769f8f4ea1572def3edf973efbc27884f73c2ff01136981573d28dc301b91a7981dc769a1c16f7c280ffaa79b269f1bb4bcbb18a625ed95364151989ab7bfa774bdc7fb8c3427b295793c2f2542fe6dc06258a7a3c5ea53a3d7bc31df725096d352d76043cc464a725582d09fa461e6d2f7b13c16d31da1f8c7144332d221b4ac446637bdf777073a466dc194b47b3b6c3c0bcb39555b335b59ed1e44f7112e14684c97fc05ed059ad8521418fbfc9b5892ded8791c5459b869ec16fca5c209f8b0e0307328c30b1e31c2dfdcffbdc2ded94f30c914fc309ef6a1c16bb3f5f16ae6edce396f32cef3ad1)))
(pk 0 0 0x0)))))
(br 198
(br 70
(br 86
(pk 7 25 0xcf3973149dc336d81a91aeda40a8e254ffd2e334990581a388f1e7d318cb5bb8df767b4edc3d04f16f7166875fcd9e71429dfe43f19338f3b81c3c5bf4816c4677d2066443fca385bde4163c5476ddda09f3d19687b385bd04734703dc59b1a7d8f2fcb560619bad7dd1a8798da5b70aa9)
(br 106
(pk 5 14 0x4f5e5ebc42b3274282452329b256daa58555)
(br 202
(pk 5 12 0x2dd766583d0680b2538cfaa6fc61aeb69672783d7ea95b81938f27c9363077c86f2dee1f)
(br 226
(pk 8 27 0xdb85215851e72fbea95fa1cbb1182d2465264e5540cdf73ef250e633e9051eafd53555ee5577c9d4a7d35387d6e1e5cb49950e19afc879a47b720732652bc0b171e4666987186cbc0bc3dd9380f97c2fd06cf487608837ef0a1382f7c0c83d6ef2fbe98d24e9ed48d3673c9ed7eb4a7a327287529c2aae0d72e7516c20d69a7a2d82c1e7f43bbaa40be834b00b2707982d70bfdb30278f299275fbde9230b8f65bc04c7acb05ff27e5951df7a58f6bdea45fddcbca7e998c2f2fe350c1303387b981a1e5b4a99c33d2e5c93c0beb77fc5f20aec98ebdcce19927905ce91a3982cd7e4476332cbb0b442db5da3d3aa3b4c258d1690e1504f32c261669866f721d4917e919f9b72c506fc2dfef0c687a91a3fdc0b69f1152822718c4d83be0a238c17e6fc8287bdeab)
(pk 8 25 0x14b0d26969933c81aed0f3d33854e487b993d544f61e79bf27c0be43a7d6211b0c65337e4ce8f09f3cca016fd9e161e49f4cde516d0f0f7b8be69dd833b4af7b721e0b17c8bef6655db9a584fc5ffd67e4668e02332074b1ed08d33390a9d4ab27c18e497c73dd28f5f94bc2f16ef202e98e42a4e65ef7de1e4f5c9f7e8c68252d0f7358b0c3b92e7f1f28e154824adb8fd846172ff6c22fd551d62330471ee92fd6539630e1fa5a6cf32673fc173bbcae67525bf159cb438ad9fa4ce2507dd9531e32c837ee43d7e923413c6b5b927b8aa6350c0d272bf62fbde97e1f3d36c630fe59e134937962f86b92793feec7f870cfe5f705c3c334712ba40c93cc15499efc9cfba180fdfaaaf72093f538413da38c8bdc1fdf97)))))
(br 202
(pk 8 23 0x260233236b73054b851881e8f552693e8c4713ddba3d1df89df4db782a858ec9f3c98afd1dae7d6e2de49f7608ff2362162fd4e19658ed42dbafd24f2dc6348cb79b1e6ec6cfaa9db349c9a60b3e99649ebf4cadc1f3d03dcf4eb47732b73d8a62fb2d0f22f82d9ea46879ee14857923e3d318d9a6a57631d2f832b727a0f03e2ee33ea48b785ed2c636aa863528275f7e1c606a53957a41fd315ef61738eec31a5dbaa722fc7a2fd1b4116e8505818d81ef232bfb1c19b98837af436f8c127)
(br 106
(pk 5 12 0x63aa91db6879826590f061773e417924f304cb7e50f222462ed32cc127d53d78d883a48527)
(pk 9 30 0xbd967b879dafd6ebd1ee59cfde43ce243e533479ee2f9cfee67357f93f2ca45fd3304c6bb0f731ffc9b3927dfd037333a3c89efc829849b3fbfcea4de198ed5bfa34b96126c2bcd96030ccc7f912a67192bf9a9ec3328a5a6db433feeedc39c3f4b6d421995ea78e25f95d995a66747983498e0afa698cbe60536ea73196f10d041985465c3899e52432f6c07f93c9f9431976edbd0ee434c3365bde55bee413c99faf0cfe5b7e79a6432de6da16cc54e45f65f5ea790e0d4a4f5f9433db7e80c6669b322f80c86bf63d0cc1eed34c868f191c481edbd94768598948c4a691236de73a1c9f1fd0dc626cb3f216bf78b3426bdc2702fb04fb9f21f931c29fcee98e8be42bf206648eed24f1ca63db8d8bb0342c5f6f80fee97dc6238993edf9e82c4f0f16e0d76e2cd136fa5f35d0a1189c478b8c416794189fee0338937faf3b83317813c6035db8dbf3d0dbdc89c1a1ebb3d97be9b7ccb2c17bf413bb81b9735d0aa9c0aacf081b03b7730f38f882d9e0d98864724ec1037538aa713dbaf19847278f43d9cb885edfee396318d0487efe92defc7c76843d332982db3e9c74b2c71218898bfa5a67d21f5e0ba9))))
(br 154
(pk 0 0 0x0)
(br 70
(pk 8 29 0xff1a66536d385e558b0cc39e0f948d327acb493edb8abfc8abf545a7b89dc87a9f269b1b7e613b9dd8fb8b31b3de1b7494f71977bb3cf5e67697ca2f9e68a3afc17938a5c7194f5cda4d369731482c997efb364f2fbfaa2c0f31afd3e91d4447629ca5f54e8d3b40b556084110825daeb4e5ab0c77dcf66332c1249c185e6d8cc65afc2fd2e3026cb1f43cc9112844417dcc1198d319dbb2a35523aa7459ae7675fbea9)
(br 112
(pk 5 22 0x769c4a7a6ba34ee19b4a2fb9f5fa328798aa27d32df725464330bd0f513f93a963e462b7)
(br 102
(br 106
(pk 7 22 0x712f55146bf29ea7ba1ec298e47793d2f904ebf6cc627dea97dda659de1cdd9813cc866f2ed5dac93d2f9de65bd50f2cefc76b5117ed37941a3d8498225c424e8d8518a7dc82691470939f6d5b92ed7d784f276c62c39dad31b6c57de7b86df943c1be76ceb5dad364e6d9343b4c2a86ced4becb0858d7e16fe21f9c2d5bb44ed7d9)
(br 86
(pk 9 26 0x9ebeef227a65bd4ed58ebe5f93ecfb94748e6ecfa1781a7d0e6275f9a39608f23262f3e3b5ec0c70247a747eecf7bd7606cb439f69eb9f304c5f9669ecc693c7e7af3c80e5e5dca9d6d13198a7b154179dd04ebdde32d0a05b489f65933ea4b9f36d043175f3d0774fbda798be06ebc822a20c390ad2069e863cf9ecebeec823b483eae492c143c4177d23048ce4fa8e033fdec51063ecf7a6b1c2b8509e0b1cb4c16e38adc725ab0ee06d58fbc3e6ce2a1dc846a2f501ac58629059067ba4063b927825ab7e4af018aa85c75172b1318f74fb33af3da5e0376256cdde034aa9d09963c5fd2a1263bc943abe2085a44c1697e16ad24d5d99dc92c217a369e6203285255b4d9ed84ef6ae89da6afaf2edc60b3b58c98eff9b6e0733dd2fcbfa57bd4c571d4f61113e8db804d2a2e54f311360cb7a2d70174499a50420c28cefd)
(pk 7 23 0x75e2393892e4fc9ed4f031f4c52f8669297cc9dc2f71c336927dc784c23eb07d42ded2ed474692736a7052310c5f4d765a1c16936e32d8c637d83d8c70acbebc62fa8b7a638c524334be8d3b76431ecb4df8c1ab732cdae1e38b4a7a87a9f6ec26b9050a617f938477931a1f9e4ae69dd0ebf3ecf902a4a718a1d244ecf4c727d9a72790e64eca151abf6dd1)))
(br 224
(pk 5 13 0xb73dfaa385e327746a8a09e2abb5048897eb20d33a2cc575afc9d9f6fbb9f)
(br 104
(pk 8 20 0x217da7af02f95b38924bbc67e3d24f34fd41de8e9470fafaf20b39d7fbc8f3ec3916f4bf215058665dc3b4faf09bbc71dda6de29d1e9f58b66706e385c4da677ebd7eb145534bd6918cb3bd3d07826f5a1cfa9d7b58416f573e33bef31c9f06617429f5d6bda39fcb8e17f5e75fa40f38bbc77995f2479a41eefae5252465103d3a4bea7326853bc69bb4faa2f524f7df8b041906293fdeba4e3a60aa1da776078a7b2e89b7b4fee36b490aa1f6c827817cdb2d1e92d928e9699b7b4fdc7f6ca7af27bad3b42f3b8ced81e7abf295c986efb7)
(pk 8 20 0x5d85ff7ea5f45a4faade3206bb42bd90e0b8abee179dc61a6dff6e5d9ee4acc1795a27f9930c99f7349b0cd5ddb989148c9ff3a468cc54a29b873d6db3e89f128855133fb0929f73ce597e936f6bb8719696785ddbbdb34129f52347a3de13ebd67a6d8c2e5766ad77cedcfa2ded24e97c866393ddb8f7cce7438b790e73d79ff76d27df5291a7c6159b8e7301d9c3c16737b5d9f7427e939acdf95dab617eaedcfa2de41b1c7265bf2e58cb26ebcea6df1e7d0aa0ab1ebd548c82d39e8a793618a5fd190a81aecb592b3dde8e0cd214977928288eebc6545ea6189b56b3713d6bdd8ad36e02f3699cb04779daf7b9bf27b3b))))))))))))))))))),
(br 157
(br 139
(br 123
(br 166
(pk 7 22 0x3567c22d52cdd70523cd259e4e32ba182365c5b6abfa6ac90d96e79327055f751387d7fe23776c986e491afa2e3190b8afa493ef1af378df29d266a760da4a8d533b82dbfa76c326c2dd1f)
(br 164
(pk 6 17 0x17a0ea276e22d23d33e30b5dc217f208e39256617110af4822716aac4c7538da7ce41dd7f6130ef4cea6f04e94823a3c99c75d37b42a79e664115b74d7619a7fd8f9c6e099)
(br 172
(pk 7 19 0x7c2b491f9b5af6987dc7086ddb71248f9356f3ebfa707988e644e28c969c888bdb1336f699dc4dc53a8844e2d4a92bfa321fdd13e1fdf065dc035ae8bf21715b8d1e555e710b8daf6a0ac6eb9d2b0cdad7a89172416b9c7c6bfd377985a266491e251dfbd)
(br 161
(pk 8 23 0x369b7966bdb78462b8bbd41bda4124ba8c8cbee9fd4cef4db15f176539f5b54aa4ef8767de18dbc7124d4ec6be4486b8e32ece9f85b1712a44d41ce3fd8141b8e83e937a491def9bc3545bd46267e6b4371399dbe9d09ccfc4eba41bc64fb35950bbfb039043a6bc99dc1f239c56ad3a1b028777a916d9fdc44dfdd10d43a5737c9dd3371c2e9f9f4c11acead292c67410969708e1b336d9dc29d66955ed51137149e3)
(br 167
(pk 7 17 0x3993f3bd23695a3c2b673ce2e1588cf5fc857ef3983fe28615997f705860692133b7f659909b7be0ac999d5be74bd349d99cf179ee891436f9cb677371c0c42ae2f53e15bb37c3deb25da4756159fccb52f4d492767f6d926444fbecbd4fc6c6d931f8bf6eadf50b869ae4a3e6f)
(pk 9 30 0xe0874d91d96f7bbe2bad605bbe474fbebfb1161b57db3f3aa028cbb69fcdfacafd87516bd2137cdb6b7e8d49f36b7cfe2b4e8dad789d7bbabd15ef97a761bb748b1d1a82f8d7573f91daa1b0fcdaa372fe7389beda3e036d7ab93ebf563b44b970eb88e35717397a31af9d595584f8d7ce72e5b0ea8cdde6e21f57aa83e27d7aa5aed7e8b67d1af55b536a8ded33bf2aaab28695935e5727446a33971e7167627b74572b7e421f6bc9ab1bce300eec5ad786f71cccd69dda9bbaa71ebcdf2bbe93f7146bcacc86d926bef0428fcc68f07fb67d0ef9a9661751abf8b43ae232ae1b8d7c88ac4e0cf79bc3ef39ddf637c92ae51b6daf47b4997062b9971933b4bf28f2571c5cfdaf544f90823dd1b6ae6d190fbec2dcfe4b15dcc5b95f1718a9b66abd36f7d61b38b7c886ad660bfb0cea9e7211d42e1d71c2305be5616af78c7901ef8d6f3b8f82718c8f854ef44619d5ba473fb53d61f16c99842371731f6ce3e959cfde71aa9bf0a497543))))))
(br 125
(pk 8 27 0x3fb6ac060d37b72221ca92ad0bfa1b9aa9b5d24c2944e2b9c64039b4ef136db4452711c8b4b7a20eeab61d60d42761dc69c615bc686d35ebfa4a9fdf8975e95a9f8ec3bdd376fdb632ad959331a831d8c85da5c4eee38432a123195b497dc73bb48c8392a3701de9235b1f1366d3a825f11b4ec92babd2f6fcbdad92528afba0c45437906e096cb237555b54c4e32715ba5b0bd2b4aa11d6fdc497038c8a8a112c454afea542bcc097b6d5bfa70d1f192392edd048cec4e6f95f936da21194b4a987c3a6a879b424636e4bfbfdf2c1f15bac7954c0e56874eabf699168a10b53b4fb59b5282bd15530da74eb32ed9fdf195a35e563bc20fb964abf71de8ba8b15b6e349536caf893)
(br 115
(pk 8 28 0x38f4847bb2bd1a473b7bcc65d7f673f1854eb6a0dbe29d96cfe035d9c6caf7854bb366935a279ce72385586dbdef0ba4443531360dc74221daca8d55371f1ca98de175148a14e71af1bb9c6e3b0d2e1d72a6b50e954ca43908de071abbbda39ea67143baf86ffec4a2e54e8b8ce39b261bcd7ab44a07339942ee3a1dc69f87476826f8b4f5b6f5d9a9da1a86caf5e87f525d1d9fdb7a04430ddffeaec0896961064154cc15083f6fa18983f95e235e0a86d35e0fbb5f3f8d484e36708c6f3bb0c4cc3706882a17ebc1af6ae31699d4637a8d7dc5aaf39e418171bccee309b5ed5aabd51df3740daadf0a713618b52a568de92cf2a33613618dae3ee885258552a77a999)
(br 113
(br 105
(pk 6 22 0x37cfeeb2bc3a6d6dee332a49b676718d9523f0ec7c5a27197868759599057b60e1acaadd5f1687c97190e2ef95ff4db36e54e7277fa8a159be5e4f54bfb4e9fde1ab5837ff45aad)
(pk 9 30 0xdb025f1eda2bcea98acd7bf7f4072a1d0d9b4b58b79d7f244ec15ed83af44ce4491439b38e348209d6efa5d2df6c77164eab458971897c101a13da56247c07be26e1c9d434fd7abb39da42e070f92ee36154dc150855be56a3476ed274824346bf8c9d794962d81cc84aa4aa53a48bfb08ed42bf71834fc4b37c9c52b544823fb6743c4fc4b8b3fb910d82588cb59d6920960f2187ebd18ada5facbb29ce7af4cbf2b88a6f43cdfa2f3a34c2a94e95c322af186f9137dda6fd890b61d94e03aa5553b4a9dffe9d612c870e8b6c4f38aca739c6af793e41eb29df746afcdaaa9d4ce5707d31b68a2489d141d22e3b7e550eb45d21cfc6df694da188a16f190e2efd673a852ab29dbec4fa98ca757f6a59043e32f680fa4ce154aa435682ee09b69b43137c6750ab6f3685f4ceb6f8eaaa853bc56de759934c2de339c2dfe8cd4d76d3333fb38f7c7f55c9f3a8b4d4aa9919716b7c994fc627fce0e50f8a7581f791389633a185b56544eaf3b6f35f2279cae6fa7cd6ecb71af91453fa2d38ca20e6a4521fa97121547ede29d52275c397a7d03d76f152243927053692df509fd7d8b075f))
(br 164
(pk 6 23 0xdc987542e335d28c9157abadd3ea66ad8361d614a9af1bd46bd159170c7db0af4edc1056bac23ecee6c2719bf128fc2625abe1f)
(br 109
(pk 8 24 0x19d74985c07af81a9636c1b5e22f19b445459af4fda80e8445c8b2c25db1f8d79587c913538b533548bba250969d618ba4c976ecd865a52e96c5d35411220d5f15b74ec2143d7b4ea061b3d67f1da48375f1eb355d3291e7739dd6a171f4c137b6da7583ec357d4474d721a0c4c2b6dd4c82e30566bc0637ca8d285d9e2c8b7d0ae148ba9899f9921f516a1a83cfc6a5bbe15e0c6fa523a4a045ea2d2beced4e29270cd539de7492b4fc2d9b0df44766dbd)
(pk 9 29 0xdf5747a35632c5833390cd2695d338df2a1fb51ab9cd3bf28939dc2ff7d56a25601c5a392e2ea292b259bf531ce2b690399dba270d8ec3a6d413649b05cc9dd45533d6fecd50162e3435951dbfb039586e56db2b759fdb22cfe8eda81cda1d927f6072d7197a3b15a8b54dafede70ea50647786fe81dfd92a14072d1fdf094ac9f1bc65e773e2d3b9fd8ba88ee37f186fa9b6d1637a486e75ab2bc42af91c1a307a171924f16ede1bcb61584b0aaf15ea8f25491d396ea19071d6257fbdb3292aae71495dbd440e2d0e8ae1cdb5e8eefe4491254848e4adb2445c377f5146cb6f12c6cb8e74c137c90237eaf81cda4546a5128280aea096362112bfd9be4da5ac3e8d5ebadfd61b9c07517184f53492d612ceb0c958bf325ac339c8a97217743756ee76ad3f510395e471db51a8b88b3796f7e07438eef41bdce3be3376143b15aa6367f45a64571d8ad446433534290c5bbe4590c618ed288525aa893f2d54f6c2d9a8e835c32ba8d442e65151d756955ed190670ffa9b7182b0e6acb4c3fec1b97eeafe8ee4a2ae93)))))))
(br 135
(br 123
(br 167
(pk 8 25 0x39cecd56ec2ed9eb1bbb6d43dcd95ad7ba2d6e4c4e1359f3ac7e1df043b633e86a1ab9c868a316df7c4e8b0dc923f0c1df6337d24860627ba5a693e89f31bae68b36e49dbf8df269d565ab69aa67f0bdaa1f909e735c0a2721adc94b59f4429d6e8d9ba8e1d9d67f35cc62d2b5e728485bab71f04c6fe5bf5bfb6ac5735d3565c70f8d4caa64917e682bb71d83efea995bc143f519ab32cdbd)
(br 83
(pk 8 26 0xf8ee078b4f24323990a98ce6aedb6ad3aa2a99d45751478b4ee73510f8b4d7990225531595f921b84e4dab3b0d55c326f4fc16cc86ef3b687c334553df37c842baef7d4442157bd25ce54d9afe735683799bd1fa0facb6da7ad5cca1e1b9f546213fa485bf6875ccd49f2191e2a7395a3f55351450de6a54c0c8e1f9db561ded9f43e211ef3b452ecac3b7f2a7cca9b9cbd56e9)
(pk 9 34 0xdf01c97f4c6e09d4ee1d1fa1796b6aee9bf6e8b3e8679d6c19adbece6370c8d9be4e0555b45641190dedab9d4c62bee88ad4ff5b3b1b4ada28afbe0bfc53ecdb32cd34fa874ea3f498dd32cdd31141badd1114456689ee9d4371fad3513ec646e8cb5e61b7ac698d91486e75328817eeb4f49a5ce2d13518fd108d33ba9942f59f59a66991f91c267db4dba451f1d47663514fd6e4351b4ce08fcd6f4e656f4ab5843b997b43bd27901d04566a631faac9d4fb1d419a74c6b4b6683f03fc242207efedadc9f3350c3abdc26426fba904050fd7bb500f2d6b8cd42efec943cc9fb188a06fe6f85e4535dcd0ab7218b43b16196d8d9bfa61ab263f3b42583fad98a1b459ae42a29b66307904ec453fb0a5365be21a20176dcd1d5caa82f731fd4c51322d133f9ce215680e4a21bda9)))
(br 117
(br 87
(pk 6 21 0x6b95c6b3edb6052ae85fc970ab4c860349a9b4eec90473d9261fb8ed4ee5692b53511375436bd)
(pk 9 27 0x12c17833699cc4f5720f5762bda69f85e6d0d80cd55e5699b96339bc2f52d455dc705617abaa6a256aac265785e4d9507c1793714f124ab5698b6d6d08578332786b8aecb8aec656a24fa3c8aca715aa2435a56b59c595426627934fb1bc7c9ab29ca2456b5a50835d95fdcf387c4ec48d9264dabf9837a549a7722a1d9dcc0c7b883d12a3ead8abe6c21aa6bc493ee5a8b9f16de7732635a9d0914efed3da7d8a9b551bcee6e5b8e672b42f51a1411fc37d6eb215b7d841f260309b5571a926a61bacfa084e7e0f87e2599c41178d30fa0d6413f2499fdbac2a268dfcf84b098bc0e546a15c2ad55357a2ed85706a997e25c962bb6a89c535c5b1b55cd5b2ed3761101995d69f9cd562ba2b4ca104b0afed59f3181bac57298fa60c699dda9d1f07fee22ca8b43f2e92b7abf398dd5087c2f57bfb4964ab380fe654e176af5f716ef9af12e06b3e5aceb35a1b508e3abd52df159df753a5d07bde9be835b07745351963e6f9287989b7e8e294c0f26ef49b1b75875b29d94a14d208de453278b5c088b40f775d9f4c70ca97178652d6aefec5ae6d2a1145e64f736730a3f6c999))
(br 115
(pk 9 31 0x1e54ad6dce3781f48844c47a909f89048e350f5fd84ca31bfcaeb04d943ac9caef9cb6710ebe5787432a2d0be506c24ade9e7a980e892e54c0e673ad0e693f4ca8219cda3792e477f64d5f7bde290584af035e875594d105dcf2a7b92e5ac9482073389534fdaf7d16319d67f3bb6544364bab82fdd285ba5754cce775125da8af846d255a9bc6e8fd7aa931b5436fe85e8b46b7cafb7f967f061fdae8a761bfa47fb71bca93f8fc9a03457611f7755f211140dd60a99dfdabe1d3adce775123b53caf49754cc61b6acd89bd28d568eb2ec5589b9606eb57297c113f85df4d946fa218eecadf5154a299c6de0e6f0eb2d8a71dcda1fa96a2f39c13b01ef4571d37e34adae8216533a6cfac98765d43457a115d0da86f23ab673907c4843d9b2bd7c9710ac4b9626a1c215daf21bda3cbceaabc4a961d2891acc4f289e596d33564ce4de13eabc50995d72a30d12ba1429d2a37f1c139520a3476bd3777c26f59af238cb844f70838bc7751a999)
(br 90
(pk 7 29 0x1a85d69953ba88fd1aa7e7dbce645717967f745d924734c74758f9bf76b0d5b7b2b58d43e9ee764c9735c575d191ab3a5f2675a14976e8ecc647705ef3e96b3ecd78b62c360dab421bacbb531b4ad270df4a91c7e85e670f9f754c62d47af730d6eaa725cd76d07ea656df8cf3612c6a0c3f)
(br 109
(pk 7 28 0x16e1ee76a7e1d554e2beeac9fdafa748e1fdabe17ef838ad59692392d0a2cfe1b284a14eef9ff757eb71083251140cb4ad01d6b28c3e3615a3aa7365b9286d5f85115ce5496e8a17a2f6c9ee22cd8b7aa6a27ae484ddd36adc562d25692085ea2a99fce75fb55f609efd9f115452e0f8961f89bddbd1364aa599612ceb52765d)
(br 75
(pk 0 0 0x0)
(br 101
(pk 8 23 0x1e58b098777c2b692af4974ae1d22fce0cd926a256d1d536a0319f495d5323a2856c1ef98d25162667367ad3b22cad3554d04361f0cb03e9386937f48e210f99c9217db8b546a2569ebbd25c3f07c954b270f39d87f7c97239ce5d1f59d7b7e0319cfeb55b80e564154ce7df0fd7a4b91e6c2ddb40d24072481caa8905a8db530ad6f7a2ddaa7e8a2293ef91ea4d3228459bce74fc56d445a27709c6f07fcea27613a9ef9526a941d412395aeb)
(pk 9 33 0x1b95b4a9b237451f66f79cd475b2ad949e9d01eaa6575ad42df8b27b86e4a86e73ae81ea20364837fe95b2d25c1900d33b50bdab03d7497b715322caa384235dfbdc3148ad5cabced21bee8ba5b92a6514fbd52847af6db4df1d0155b2b6d5c9257f43a36114677efcb3e1bd149c3e2548a6ac461d13648d7fa271faa2a98c9ce6a9682468789c7c0bbe1b9f6470dbac12e90cfb633cfc4f2a4223703d74da758ba75a5f54cd79a98a1b91682a2f389f7c1b8f9d87e4a8ac1dca99c7e85ea99b43a4a99df0f9535ac95a3512b43f25ef4285161bd9fdf168aeb3ffd5e843ab037a242b52b8ecbd2d1086c9723b74d525c56bdbf37fcadb2b5d616d4cbd920fdf65aea42de2ce770d0f8edb6b12692751016a64967df0daf4451954ffaad95a5fa4a855f7835c356244e475bab6db0de9877ba5ac3f9b))))))))
(br 151
(br 123
(pk 9 32 0x1bcdaf7bcef122b179a90a753da17a4b47b8e378467399cee753d8c8af748a1f15f37a4ab2e399d554cc231dd3303dbc56e36696f3a0ea7f7dc42b35d21b77dc6739dda433cdc5af57035e6c5479e5596fb4a8ceaf69eb190612c12cace74aa119dcce3f42f151fc06e3a9114dda93b39a387d22d5af46bf89c4ae7592f79efd20e194e64760ced5ded5ee7ac3aa379c3b325bdd0df7adb4887c214c9f41f7c456701d647d8dee71cf44afce8ada5ab0ef88d4f5b567d7f2f7de3b8f27639f7c84df0a81cfed2ac80f564115c92495de2bcedf6acd33a2ba890425b4b39ce774f8fd7589f1c4fb753381db61ada9bc374ed3fa4456e8dad5b76e397bf46ac8730fcf5bdaf5221f37b8b7c37ec96c67632778e364de2f02f7f496f12cd7171ceaa339cc80c2f368a8379db7ce725c48e0539dbb4b5672f35c737cc9ba2f5795)
(br 159
(pk 5 14 0xfcd10bc8d0dc2bacfa1d6979dbbcce217bda968b3ce17975a76cea2b)
(br 117
(pk 8 23 0xed1fc46a178a5ac966c2f79ffa1738f6fe2714128fd5eb20c9b95492e20bc46254d4aa5607fc6c48ae12d5671451c656954b585d7e2ba2ab35b2491644e282f68c80fcc935fda4ab95b1f73633c6032bb50560fee0b81a29ed137c4d4678eb26f9c66d283f0f86d44172570d71c7a49a92789edacc68929b33abbd494d5043217c89680c6aebc2d5555e7196c7dbf3ce1fa35fd7afb9be82641d9115fd495279838c96b22c8dbedd7f54257a5a6cfe9d3eb6e9eb3c1a5aacbc538d893db8e99b969491b3e38fb625b98ab48d6c578b4c9cc0fda8795)
(br 69
(pk 8 36 0xd54b57dbeb749469fc146be2a8b575542e8d7dc5a92c8e9108cc864476bed0cb4d6418d47f16a8de73ec3aa21f4d4a2485c10bd7ccbde770d4b66f4382b2ad20ac935af52283b8e353f8edec8b7dd22475f8edc77aab279f612da5455bdbe9728a08705bf5f353ecee6482f7ab2877ab4a5525348d2bc41063b55715f44572d26ab2d27b5c57aa4a84972c1ef1c8bc62b7d7dcfcceadb4e944ac3e1a9a87e7679756457f6d521a034f59f5ec0a6bd6e214ecba45bf0ed1c45a10f834971ceee339c0a839d0ac9d222d6f92e62785c9b5f3f905282df18bc1e745eeabfcc8e911687dabfa9d3ab6c762b9b)
(pk 9 32 0x3ad283b57f6f6915594d8b5eabdd2a9f72312addaf7f5b782f24184603e971cce651f4d4c8d4bf065f5fc8b5f5e80e4406e282ff738eb27aa4a84423883084ba9b320ad0b50cb9cd68391a738ae3e4b12e356f39cba4725c6f3bb50ca2d7dea93ba5647af88851a0fefc8ddd4a2fc176b5f253b86a5be3495127d22e30a0fa6552911b6febe77e58afbca169948c2915241fc69d855b53cf2a8c9e6bd3d5095d89e6b55913a442fa4a971a0f301c22996bef38ecee41214cf36934de87d59df34bd56e473ba35e525cfa9b7f604b0679e45ac380c6f97e5b7047d9b37e55329f60e16ccbc64aa6a775f26e6657fde71f51aa96bd10a52966b243b87693ba688d383c536476948f324b9db632fe8bc713508c2e9b691391d22ac9fd0e955ed72dc7e6db193a9cf2a692b0b5252a6bd6e411922a66919d0572b1528935a37b999c0e1751269142f06463f13a50969542abdc0715c551a1ee76a55168d676144a9a45c39d8c351d46f53e812cedeadd9b7f6b70e22b1bc7e6da28ed2df9baba4b278e8b7351eefe87efe250d6ee8fb2698a7687196a4711dff98d96a1555237de82a258d4d8f837b)))))
(br 123
(br 125
(pk 8 21 0xdb6eb6f697187d1f84ea6192612385486326bc883f9a2d23d9a4c93c432cd3ab8de9fd0b782d3693b0eca9ee87c945a925e87d5a02adcae8e0dd7a7e53b45f70c87f341f6082ae35709c580ad728ab432570e95a6fd32b23dc4471d754db45288f867cedba489fdeea14761f8f0ecce134f35cc35e765a4587ef42d43063374ccb70d47b74e28c91c4bcc5a9d710de924dc10fb4c7dc156fad9969d0dcde2b6939ce08a9c1e6dd07cb46e8385419aeb3e49473b95374db2642a2a8874c2ad7f437489c7cce32d4a9fd131708e91454cddca9a08d795adc3e54c55c4fd)
(br 167
(br 190
(pk 9 23 0x1c53e565961b8b442476e9a456f119bccf7a23af67e564f585cf6d587d53276b78ac37cd054379105b26e29d7059a2d327fbd65edea93dab7bc49a5d542339acbddd0bafd8c922dd3dbfb03afd58e054fdef7d1ce7be099ad2bf46b79def3da85c40ef12757d9c14705c9a189d5b89a18e71534f3e9fbce138b0b7af2b7de837c4f2b21beb7bad56dab59f374ca2d6edb0a899523709b2c1413a92d8647ca991df382850b5245b01bfee9bb3a1f1f6b4eaa4564c26cb13f3f27644e08e79d7135f7c8e7613248ea4e2d9a3fc88944df584b7b5bcfc93add8bdf22dc14ea7e76133f9b6bd509fc763f0ff10dee24ab7a193b0afde7d5fad20fcfd535ac17338de9f37ccd1d6f64ce32522473f9cbb1221047331eccddde1a2966f6e9d8c506d2afa62ad67d46e58f636e97d8cb344d531ec6b1902f9285ba9a8c5a1b9bcbd7044f880c5a4aadee221319bb2516bd5fb59fdf06f1fb484b169cea985d67c653f3c592e226764710d9a73c8f3)
(br 166
(pk 7 24 0xde7de2ade39f9639f8e1bcc8f33aaa9240fd90b68c9316131b99bbbbe6ebf8ff220ae07df2d3f8306f13efd4ce3cc50ef8e60757dd496d8b61543db793e1baa62f0b64fb6f43cf61bb9e90ca441375df21788f83fef15d1c670aaa6171b5e5c72b9ae35f484ecf98a97c27dd4aefcb8e670a85ead488da13f1730dcdd92694f83791df3b)
(pk 9 26 0x2a62d93ee3946750df4857229f81cce1bc57a61bd5a338defec2bcd4cc0dbae60fcaae68edfcfa3e84f755627c2f1be440637b9bfb210ed9a21191bc7d5ce6cd7f632ddb705b6539ba5b8fd5d53109327c94267586e2156c3e93be0cd09f56e1b99d3dc07a079d692db738f6fe3d7c40beb6db1b07e6684cacb7e2738e2efab86e27a9238ae26156ff3060d5ae7a35b54d71e2e991d3a179ce97d1e5549ab83f3dc5ad26a61bd25a4570dc2ee82a4e6e8f9df3b6d09f83bedea3efdec4f030bb7c9f0a8db4655aaaa9b8e3ed9df9434a97dc2baa99d46a593dc153fbd296d25708def7f6fba667edd7495df72a7cb3c9f64353366bfb28e7e5c1b0f34fbe5502b9f0eaae0c0e2b99116e09d89c648f086e539295b714b6e254d3e47bd643c17ca9dfb13f4b13f173d58e52d5c4f4b64b3f34fdc435f616c9feb4de691d53e32570aab4138f3751e5b1e53ee391f46d219f12f78545e3ab3871674fd0f3edc7dbc6f15c1cafce338467f4fcae7d067e2ff22272451c372f774e2da03fcd577bc0e5ac8efece70aea64dcc57730ba8516d5a1ee26739c372d67d238237f28ea66457df43)))
(br 83
(br 181
(pk 7 17 0x75064a762dbdeda27e2ef79af998ea86039591e077d8568ff380cea2d914de1d5159c17a20b86f2bd311eda820ae6647baab427db5ef6d89f0b64e923ba9904f3ab454fced56bd223abece2c654cad44fd01a7e228bb5)
(pk 9 34 0x968110b5e179cac2ba33f2d6982ca73eb27c52c6f79c18ac4c6b35b1e0bfaaaa212660bc7a5396ce03750fb8e83a6f68949170de6b03c428799d5551a28ead31311667ef0e2a2885e73f9d7e9bb86ace32f3ab6954860e80f3f1b455332504e14ea4a8a08ff233b4d9711406dad78da4519136e9ce11904eaf39dcb633a7c2b4371403c2e22647e6a74efab0ce338e83239a63e73899dfd43fe6915167d30a5737f6e212b8a762566ce80f56f626679c1cea0c855c35e0c64ce79cadef3b9c46bc1b6c863b07622efb8a6407d59fd9f4de238fab865be65def3b87d8c06dd1da4a3c6f1339cee9f2d0cbce212532e4f81f2b37ab44537c18ad242b153f26475d316cd6884aaae379c54474230abde43698339c5775209a95a77acaa63f4119a9971b6a64fbdefb87e1bb74eafea7e92f531429c74d4daca73eb565e77bdcf9ce43589e2daa68f27cde15a50ae66fec3c53c8ebfb25d3564d79b5463cf9c2a3c57356474d7b9f6ad1eae479af0a82ae296c2b4cc4635e0e0e90cb4374570a211c7d4d7a3c76acccd5cdda30f8de27e481c8789e369aba9e7a9858e3a5744182b2b99376a6ee513f403d11bd5afb))
(br 76
(br 181
(pk 8 21 0x1732e9d998fe1b5e8edc77dadb9157add2197ee973356419cc761155c189b8cd7b8a4ebb9ed178ae6d554cefee3ca14103f6d228d7a1d4ca9e98ae75a238d4cd5c6264339c0e2d85fe708eae753ec829fa8857dbd0f51bcedf1786bd33eb47815483a7c6072b2f4762695482a593e7da7e99ab455689b48a48d1a96516d8b9044f819533ab5e1785ca9d1befe728db6ee22cfc216eab4fd)
(br 159
(pk 0 0 0x0)
(br 172
(pk 0 0 0x0)
(br 188
(pk 9 25 0x168fa1182fcd2b7f6f383f65c9f0acd7077f415b6ef82f8b1fd17bb87d6116dbe4d76c856ee6dc23b5b8752590d232a9b69fefb29c7f3b95ee5b9f627a7e2da8735fdb8cc82f0862f6f9b59dc73aa5516dea21a7c2337e3cef330ce369239a6463df7a958b64fbfb6ded4321907450f5bfb51b96e37f423324f915c76de071509a44179d908ee4f81d5a038d477c4f496de2195b38b48edf3aa3cda94219588677df1ae9a849f0ac1cad6de21257f699fdccd610eb7c6d2bda87ddf616d9ff89b2766d8c7be1b5191d85cdb28b1deaa4466b53747623519ddfd6c95f66ef871655fecc93fe327ee335d31143567998ac0f1e50cf6f3a5171c63f2281cd688ecfe9135ed54b6f8141fe119e8bcebdc8e19d572e6df466f8ecb46736a8cac65c58d5f436357332e4acd158b4d79ba9f0bdc42dbcbce917d8d367335af517338d091c4273d905532df1d244078edb691df51814a2e67d193f86c7784b7476ea283b0ec3f21614a32f9a66ee8fe926d66abe057148ed8668c3fb5e5a6db742ad31687ee63b47aa83)
(pk 8 28 0x2891c3f5eb64c6dd1228ad78176e8b6a28a642d3b251b5d48237c5ef27daaa2be99a2894bd2d22b7477b7831552d22d19330bf185b33c78dabf62143e962fd8189a4b6c650a635187ebd3d8bab201856668f7b47545553eda8ce32ee0f2ce0c4cee6d0a9f6e5d46178b7e71eace0c8317d347a962d8b9af032198dba8b0d87ebd3caaa1d5144d16671d3db96f6b8c2df9c827da8da619777146bc2f133ee86a2ad15a0bb8c86a33b9d5e7c22d0bd5b39c9522df1b52689fcd37d132b)))))
(pk 9 28 0x73dbd590b9c685be8f064310dbe3b0f89a2925ba9102af5be7381c4c864138a2b0af185ba273e071316c2fa65e8872a9c522b98862e37b9f51a982b3b0ad2ab41bdf670649148606e67d7f61def89c0884eedef126335d22fec2e4e932777655519bb335e819ba8a5eef9fa364066da13b0fd172112378770227ac114ef77da1f09bdbfb37d290415edead01c4dfcdf63018ae44253be615e986d179379730985f7c6d3d90c2ed78664b36c67346d66bb8d7d235d9a910fa282b19df3ecde10f74b6f50dead1053e0acc81db6dbda4e2914547f23ccbd7fb108674c33446d4a168cb3b076440fd97afb561f01dfc85d33fa2b321d87db66fe6a8a51b48a8b4aaf68cbfb497b12f306ae1fa73a7eb7489eb5190d1673e0503f9c171795b7a39fa99154589e050aef43a071bcd3a6af9b79a5ec193b2254c7eb82073d69134eeaf5ce032d197511ef62281ef88407cd2236a186bc1e68fb369bdc73bb4c6f931d865b432d74892bd4ac7ba20ac1bfbd21283bd565536b5b)))))
(br 115
(br 113
(pk 9 30 0x1c5e8ed17bec29abf15f03c3ede039692a32ce3d41fca5acc2bf7d3de134d5120ab2e39f59eda55294549bf2a379d6a24dfd85e2d6101d3445a2f048203c696b115f41dafcff5f2bc5abd3d991152aa62e43d892be13bf4689619f7d0ed69be69352593da45b3eb268b8b897f339ed42b1212c1d534accc8d12a357e706a6df354d2a77a7ac57179178c612d1dd988dfed6e6ba895ed93fb07afbde950bd530f70969a6d5892bf0890f09e0fd431657f232bed5257e4518ef421a54b95fdf9b09d7e564999942f37aa4652d7c670d32feebe2d00e9baf9bf1b6248ba1692fecc37ea57e1f9fc1c4d9b2ea85a5670889b6f89ebefe956dbcaf9d9fd7aa17697b2a217f21d0d4741fab9cbbc9aed2f385c0f3e90f0a96b33191419764af6e1779cc63b4281e8b16d2aba1dc688d6af1524eb2ac3a454defbfa0fc9c52f6544db7e1563f5b85572ea996fbf7a94183f5e8976caf5286d4b2e8ec7dafdb31a54e4612ead265ecaa45ef8b7a934df9d6a9a296243dc2db4a59517f4b2fd5adf59f7d0ed53410eeccfd)
(br 169
(pk 9 33 0xcd1bad42616dc69b4088b6be17a695f14e16935d69eb43cfb554c50044ceacbeeca705f8cef8416a6e6b8eca578750e348ebf52df74f53f5183b84d7946da42ef8dafabd38d3d9b10cdbd7a689a5a71ccc8bed0caaf9f49540f41cca76a50d64f4cc654cc5cf6bb8aece2d1bdd61378ecc2bc5b572299c624079545a73b8e171bcfa48ccd25ca80712aa689adafbab9379a8789bb7853bce1189a2e7acd7b8ea27722fb457ff45a6b5b17a999f534651d369c6d5c779c2f229dc262ec2379fb09ad4578985f9aa2770bbd815d0dd7cd9957a7b614d1895555936a1e85ee39cefe8b4eb7dd66957d657c99b28424d9afe2aacd2fc7de691d947ed331bcf67d69a7d5644d92c4ddbd667f3d63eccac207599fccee3b378dad0867dab9948e92dc7338545b3ef2c2be55cb56d5557ea616b0abe5547f643dafee8ed3d6fa69fc852d329cebc22fc7f22ae6463ed5d591fd0d87ce3aecc15269f486ca761135d635afcd9361f6a5333cf1a3696d36a2aa856bef28ebcd1d65a707a29c57de7dd71b29cfea11090c25e12bedbd0f08c45ac8d50d4214ea2b891ad4c1566d9b283)
(br 106
(pk 9 26 0x6c35ea9a8d542e758fdbebd1359d4b252ac57d35b407f39a86590a0f0a7b3cd2c08923b2348a1ea5613fa495b7f684216512f185e35af95fdf0627e56a5450d50ac4f1ab5daa8d6f9b55307f258457794afe85ef6989f23cb124afb5646470603171ac928a56acd532d1284d3dc94aeda0078b15f3b537ef4473234a8d3f898fc853dcccbf4913e9591899347b86f2b9767e0aab4268a37eb61bc9a67224aa25b8f2a2b4e3a98d77d04109d6564f4d26197532bd7d442e4aa29532d0d7cabf7051a4d09aeb16bdabe6505b5fe3070e36f55591882f3fbd3f6ce97dcf3b8ef7a7efb3b8e3bed5a57c973b85cda4ae38381953578ab451278e4af14f72a5e9e76d22b092e4d1b50522d91b5f67703a7e35eada584d097811d242bd6c81cad7e52436939552ac22f3497b5322a577c3ac86ccfd)
(pk 8 33 0x6eabfcaf151a7d9ed7ab74cd461fdab85de55191cca9455be0abfa449995e5a7f794e3df0d00bbdaf52ccdbefebace5e68325cdbc98f69a03018a82a1ae2aaf16469aeb3e91038f7704261ec1c58b922073786f03cd26c961e875934d9511c9b444d83af9dccd72ca13d8359d4c3c4ca91dd6038a95e3bd7ca9cce1c30c5832bd59338af7bc8eac95cce4b89b35a594ee450b9fdd9f1872c48c4a2e4dc6a2e7335c6a299f1c3ec6d1b35cba7f48b7d36acaaa8b2bdcba981c77568543edcecefb87ec3b34ca4d41))))
(pk 9 31 0x8d5d3cabf197a9b8c977043645489c374953b646ae8cbef8cbbfb8417aa77a3395b2aadfc4a99592b5b34b88adef2097ee2414ea1cba26ad1763467853743f591b7b6ca81fa5bd3fb164aa297a377b1ec950ff1e2264b96b52ded35e6d3bb8dbad554d97489743632f7a2168e1145ef6c2b55335e277f4ba924ff15491d22bf5eb75fb5b8eb2130d83fe2916faf7ad3ca953dc5952e719703750f72a8a1c45f08fa3e2671753238b6e9ce772a65627d455a13b3e6ad6bb30ad662cce71fe259bd60de1549533deaa085659bad6cb46ca2e851e5d3181ea2e3255143710b74975ea455b382589030a767cb3e941dbe2b6352a5981d4ce324075b2d08af67d87db2b348a75a56b084cb80f436915e9155b610bacdba26956c896761b788fbf28b365a24a771465aad1455a8b36a1d233f3cab3031d1977942753339c5171f74953df13b660cb2788843723b742ddb7959734ef89d533b99d145682e4e557aeb))))))
(br 137
(br 135
(br 117
(pk 8 26 0x1cc3e65449f17f5bb10ebb137ccb8e196a3ba18d4873701ab641bb0cf5df632e6a509921c2256c3f3501bb6a47728d89645685b326f0b2412eb7ea646b748694419785ca2322f1f64c8a07cc865a8fe19df490bdc77335eb63783f0fd107e6e3fb5efeb9b8ea26a731fd6ceaff3fa3e2b61f73df321da3e8202e5b479abfc3f32119bad7b9bac6bea32e57eedc77f977c557942414316325cc86e2febfd2b087da8db20dccce32769050e434fd370bd625be25d5a9019ccfe9205510bd62fe9bb845aaf7f92b89743e8a28952653a3f7f5fe925d4dc3e591abfc561f93146480cc8990c56e6ad570928aa99ed6adfcf99656f32167560ad6c43e392414e3a595)
(br 115
(br 169
(pk 8 28 0x2f43f0dadc85d7030ddfe411da3d5b2f4048a008fd5f741dd6f5435eaf48c6bd37088aeed08aae8e11d5e2cbd4dca95232cac280daacda45dd1088f16d5758ad35dd70f74fc3f56cfa8b8d02ef39760774767d69532b554c5736f312b7193ced468d51cdd4105e0eb1c11e53914a98b0b6ca741e8ae3df488d4dda62cd77fa8cd7a8aa60b81c7ece2ca065791bfe75b515faa79d56b700a289b6dbf5eef8a12e0dd2ca7109dcceb122ca2dfd39c2b86dd68e0dcdee99457e115f7a23ff9fe0f08fab7e0df10a175dfb29cb598c977108dc14799dfd46a2d3677355eb083a8e657f86c7e3515ba1e26ea2b86bfd7a238d8143)
(br 113
(pk 7 25 0x1b15f4a7e8b05e769b916ba979c1450e8bbab08b6e851bc0e4179d3751df00afd1a6d4d86c3f7d6175c9788ba5a8508fcf29b8081ebf549fd6d19fae428d9d6df215749b48d5d73ed05366322d4c03d90d874593575c8b76516cde956aa8467da1db78fcc67f6951adcae2b8ea2d4b20a7e6a450991553df0b37a9b95abb43)
(br 106
(pk 8 31 0x8751164eefcaa4ca0fd0f2b531fc195d1649d20b95646e92522e546c6f21e57a3cee6bc0ea257036a4925bd08e3527530309c3b384ccf09e0ab1b5e81cae6bcb59f7e7382d6960fb27539b8633b5b57a4a6ae084f96998de27e6e1507ef24683564ae47628953545ab2074dcce5726bd2f74cbe3eda4be5089af4385e57411e76abddf17fbf2f26e43849dfae6932c6f353ee7e4923928b2b3e027392e9b9d741bb11bbebf6b994e350fdfd3fb099d7e0d2a8b2179e48297ee8053f45)
(pk 9 30 0x22c195d0ae38544ce7048d9a98b9dc86252ac0950931a6850c8b4701ab81e543a4bbfca98ae8f2f01d16a1788e2636d51af5cd921ab48d3cfba172186daa2ca8b7dd77fdd843dd43b7cd34b19463ac70df3d75cee6d61d3e92e57116ae2e6cb15534be21b5d14434dde946dd7e36487ef79d330bab2072a6d4674aab2150bd8a54ddca9d1827e55b7b57d9539797af21d06d2fa2694fd5a2ea5ffe057fc659cfb3809157720bec8e7fde82b447fd4c5c0ae914e4ab28bb3f13ed43a4b8d78089a9a1ce2995f75643a14eff2b4d5465e0ab56bc4bed7a1d369ab8e6507f68a22a17329a9e4f6cabfd2f5719475a8618ee3ac74f56e2c85f495cad0b3fe0bbca88742f59f4534a7e6f03f673b884975b95a999940e978dfd72a66eb825ac4d256e57472a66f0872a5e85cab3525ea65b05c17a9a2c592a72f37f4b9c4710c5cd68c6e9bcd7a1d5a329f6378382e3aebd2c0bd5d5903a35a4fbbb02354abce1b2bb4b540da7c8ddf5da5f350e95db4f3c292e3686d0a2f1be4bc5de91a1d2b85d04952ba1a5eeb9455b37))))
(br 113
(pk 9 38 0x36a92b5c3412f69af32c67a989f0aea7a465cb6469fa4d5bc2a16c3813fd589d67d6adfe32f2f34ca818fc3b54cc697818de09eb81fbfbae378766cd21d64d974dab79f4364dc38ad3eff8ec65ffad58f83f7fb86ab79f5fd39d36d5a1e98c3e39efc0f6c35ea933a341ab676b6c6f45bd43a855f9f482033f5d7bb25476d413428ecd4fa13091f451a5142f0ff8e2896ecbbf8089634453b71d76d5a1d7eff5d0e71fa3fc203837dbe9bd1e7bf2b4d72841db637a748a1b5e99117ab59f028b585fe41010bc077a0797b6e195eb696ec6350315e378eb46b6689aa6f427d4e93716091f07cfd196d59f65e2a41846e3b480da46fb7017f4a8fb36d4c7f69262bc2bdfedc3e269fa145589d115f2a3f848fd45002c23b4a838fdfef81668c952f32d4c6d31e926e556e8d2f77d3f3492a2ed4a9b4ba857caaba6e32e3a0fc04a36080d42ac49dab76d90417df322b825a5146119066845c2cdd8fcceb122612cfe9bdf955159961d51a5e8d35d3f22a6ead43)
(br 124
(pk 8 32 0xfa4dfcdc56413a9aac47f152fdce5adc17f4ad9091408aff242e07a4eb4a7fb5e2b424ebd4896547f2d0ed06d28d1fa178d6a6454aab6e0ef822e91f71a2cffce88a039bedc7593ba57e647d81d2e6eb7c45a15896283363f9bb7e8e5fa180d52568fd56c974bc2f0491464b5a6cbb5f25486a233d4c3f0dd522d2549792df19ffa0fd6b07e7e95a1d0fbae12ae87c773b451bbaa1f2b52a4528b9dd77588a8d6fff83f9b262532f161a82599dd5b9591651537510fe45a91fab3e07aff7c9b5f87dbe3f649d74d9a914983a5f9166d0c1ba98febf0fbfc4cf595217a4eee92e9e73ec29cfe579e55971cda2c8de3b7bcca770bc77a990c4a82256a22a5dd70e8481d323f40c8a4a5103d2bf0f8be1)
(pk 9 31 0x2b465c4571cce56ab81d0efeff1f69f8f6ecac5151aa98273ff395b6d1dc5e0be6e0def4d43b07a5841d1e8d239f456c943db61d482ad671daa66d3188afe2b6c4d2ca2b5dca9959a48a2f1178e0ef775654d86f42b5fe1c776ac593f8b8752f092340764f657ed59fd566d4fcb145468ad370bc0cd7490fc703645350e98a790df65fd6761a21abfb65374fc8205429ce4b808fd0beeca2451d69b05cadba209fc7c4dcbc0a48b47fc2ae2968a12a30af7fa99f622ea7a41dcbdaa7dc689b45116a55322dd633bfe74fb2df4c22209a6a7370ac5e1fd8515e735209d4569b8febfd4cd27b5168945f603e34b765d364c45695ba5eafb560946bda5ad445a73a6d76925117d6c616d0f9fd2fbf235533f40bd84ead5d14daeccb90cd4c67f07136ed4593665c766a457f2ddd6a99874a151a3f41ef9a4e70d87c76365fd532186c3eb1878d52836ad2d654f56451755e062d22c0f361fca8ff1aed95ba8504419d26f546d0791552072a62ca907be1faf4595f91d2aad99)))))
(br 151
(br 121
(br 167
(pk 7 25 0xbf791b744a29c237f9e5aab704686bf43c7b6b71e4dffb26efb01b388664e598ae325925b8e99a8dcb01abb88ca283be5ce8e5a1c08bcca71ae46e0f5fe874eaddc42f378a248a1fa8c3e87195ea3c079b9643ec8a47565b7837f6feb6ded39c65fe670bc5915064042a9bf323c5d5b0541a1ccf9a0135319eb4282f7f96c94fa8f0b)
(br 188
(pk 8 25 0x5a3dccc8da99a040b2103804163b8aa7e8a3ad9c9b870fd6fcc76cd5f9749bd55187d1adb095eacd32e07156de16c097f1a05d28e281fceea740be46351546b6ffe88b0e732d23487b5b211ba766ec6a6cfae22d09642adcfb3eb6cf2043bd5214843b870edfdea3ea38214a7d8f2468feb6477adfbac19ea65a7c5550adb1f9a814593693e410fcdc073b9aa7a9fb548a4a7357bd53300f2d0e7e66c2b9d4322dba6d2ac8e578b2d52287c5601cd7f4164282c2593ee1a2c968bc0709be2023ef31f83f7f07fe723831b7963ee1c47178967e0b36f340bff07ed49fb6d15af1a88b025ba56d8851a0c8607f9192cdce70e0b1a92e683f178868e0772366947c57e439f8eb25d5a9)
(pk 8 30 0xe3b28f32bdfe8dc8c165d096bd47afc3e6479a4782edc8f92c738f3ade4c96ebf2387f548d4dc84ce2d93e16c3bae4a4595e37804d7afd6ecde62d1e77703afb6a9b57a6f4a15ed6a42e736ec3843d71fa12b9c6cdc63470ea3f79dba0e8abdd6a1f5e8558bf30ecb5a2d7baa3f4a3fd90e2588475b3825a896991fbc6ad7805dc7e47ee5dfd9fc5a6c8eaf43e213ec4e5d9b838337476c8d7e5ff3178e659352bc2ad55e937cd5642e75b964a874327443020b45)))
(br 117
(br 158
(pk 3 3 0x253ee8d37)
(br 167
(pk 8 22 0x2ca8c7d9bc174538af78c678f7305419c62cd89d79c5627ab787bb8b0896adc1e9d78bb8eacbded449e375e023dac0c2bcb33846e3908ce2c95ded0373046045e38a0a8af17357fe162bec4e3e61bc096f2235e39ab17c38d4c86b87f0e21e3db522bd15c7d427dcdc3fbebfd7a428592b9ed6db7519a81774dddb469fe3e56d1bfd1ba0b24ff13792db7f9188a0596ab67dbce3210f358a6e46ab6ff7f47c7d026ede88b23be323f22b96f79c6d42a8747b7d7a4f84671c91685bc417438123d9c19e62f0b5b77e73354a0bbc505c4b07eaf3743)
(pk 8 31 0x3ff1856e357c1854afb390f44b0b9cc5e3fbb4a93ab741f6a170fe482f0b0b7fa0bc08d415439a8fa08e7c7fe169be053705abe41165c617b54ad9fc5a632295bb1350a8463e56c5bcdfe1aa1bceb739b5c56e339a3754591ab923e2343ec65a3fffee85108f7cd5cd16a43aea8b42deb7247c0aff165520bbf1fcbf845c5b60bc095bfe87c03b27315b56afbfae21f5785fd49d5ef33833579c3e0525cc67f46b88b324712d011237f8fd5c16c0c17e67f1096b096a336c54187edf71ded25dc4645afedfd35a6f9585a82158de8771c09c456db01499bab9bafbad99ca201322b0b02ffd23f70088d6d6d8aed4046ddf8fd2232fc4d5c8c5feadb8afa9008d9ba8a0c2371dfebd32a5)))
(br 113
(br 140
(pk 8 29 0x6d01eaa673ebd5a41916eb1b45cd955a7efb8f383b50eb6a3e7d8066a55846e3994fb15928fc76ff1bdbe1f28f480292cd793e8d51bd43a657fecb48d67d8de414fdbf44921d219af182d5c6d2c95902d8fd23591d0f904593685b2bb508c86e39557db4cdc35069b98c6ac0765c7f44861d6b7a4fb165c73299c790b9b1441da4866a2c82dc67aef4ac854758b2eb4dd7dc1213c7c036e54eac75a46b6db07f7e0fd520f070df2ad812b05907578077c7da662b3b39caf9223f0301ba85709e3aabde0d2d16202af3a07e04eb4e9da438d07d1bc61a9566bd33069b1653bfd0b3a49dbd0d41f9807fcc8fc83f6720a45d78eafd90d16c9f328b26d6ac2f7aaf51633f19e5b798dc735e17033f4022177cd5240a0cce8b164fee69b45)
(pk 9 25 0x1d657759974299cb58defe9f5360c5971af41f86d5f0e997369d68571b562ca505867fc5a5495d1adb32e1916a347e04f39fa0b29b6bcae2f01f5c9b734289d142e8ed7e9d5e8312aae8b08dc7164165eb5517f99c5ce5afd7a049b692085cd78bc169a835ef180fae51719fa09ced15370143b2de31813b56e6bc7ebd4d95d0d635fe4e0fd5c9575967cebaf82f1fa4a579d62da90ba3736365e53f1bd37511285e3b7e1380c7eff4d8ce7ef5c063b7a89cf5a6e2c55819b32b7a0da2a7e480d7e37995c74951f5cfef3cdc07361d7371f01e91b6540f0158cad87c17c95722c3e7ffe8d23f457a56d163f5c64d8fa291bfe4df32a57a05e174635a0ef54a80f31865fda6d073148bb74e83197039fa1fa8b7d02e1655bae457f18ab73ca7e1fbf0c224cd128d1a08fa36c2adcf5a4b13c3dc83cc0ef81f8cab82f2aac8d46748ba8a1666e195797e99a74cfc633cd8ae335f43))
(br 159
(pk 2 1 0x4975)
(br 93
(pk 2 1 0x38c59)
(br 103
(pk 8 21 0x256fcdf2202dd23904ea7f02dae91d69b2b6f83e2edfab9222b8109c2c75e958bb837843a655abe612f222e9be687adc3ab10f95e2733a74fe5d193ba2a1f657ee667496326ca18d6438b9d5e735e570e9df8c71f36f8642c82478d0c85b9132ee35eb966a92195d73a23986fe39516c3abf6462e8aa7403228d35e775115a6d28db0187494689dbe4a5e859d64b9d43a2b4ecdc6f95a6fd7)
(pk 9 30 0x589aca9abbd25cd78c891957f1ab8a25195bb54fa1fafe3433fd92abf3b6ff183f1ac9508fc4e378adecc686c2745dd1f91ad8b561b22eeaa72312db8a36d07dadab8fcfbbf1acaa6e8efda0d91a770e13ec8d29624f160947f7f37117ba258769bbf8dbc25bc557bfb6945992b67f6eadc3645470850e475b8748a8b1fda8fffd8450fd5c55b51bf74bf7f63b78a472be48a8b1b7bd2377c6cbacfa8b35e631f5fc6f18da914375e8b5bf2237eb65fdb98a472b7424522cde0fe6e2362e1c8f792c50e358b919b0624ede4a5f8cb7c74970961f6320e6fd710d0454dfaf49b9db969b7f62cadda464822f38e0b3e25c77f664aef7995a44ff2c7ecc50e9ddc1e857f6926550a7179ab6539bc6d082ae2f0daf42cb57f607871dc17f2dc515610cae2f257aa8cd4cb2a0bdc51bd5919452341ee668837c3bc4a553ba89ed0a74917cd83f0cf8965388617c38677c32d692ae2cdc07eb8d9d5a666935fed4603bc9be6b229522d228a6de577d82ad11706a452bab75f869ab5c1a9456ddc2e558fd9be52a9f58112954d8cae242ad458e0d71796156ae454a8de8d48b48bc181)))))))
(br 155
(br 145
(pk 8 30 0x38a380b7dbaa11fa7d9c53d68d0847dc69eb5086bf8ab91a06489345d6239452958e29405c67dd6c650fd2570d4ddbfc55b0a70ca9735333b8aeb2f68308c5483b38eb26f1a410f91dbabd13ff4c2918f07e5917e3b0faf5be51e5df77f64706790daaf591aee8b27525cce5ae385a20a44cae31aabb655b0ff35b7a662d855fd03992be32119d43f0b4568708d332b6d78a3cee671653b3621d1e2da6c966fd719b374db8c8e2bcb20b39ad4042eebbee4ae3a4b968715ff945842de299929ddba5ff1984c93ad5617b5c6a10dd7ffe2b9d99aba54c890e99cd8d78356856f10f9ffbe4721e44df5d1fa8a2895a94d57a6d39c424bb742a5d4380a6c644edf50bae48b7f8ceb4dd1e6538b7d228aade9)
(br 166
(pk 8 28 0xffe2e3b96dbd1e654cc8edd2e90e0b2459c95d79a9b4ba6528964fa6b5594ce6d25fe2cab98c3618c0c89285c9723a4a85b79ffb2dd245be4e6d00ae99553a451572d04fa4af00cccd3363384570b6f69afc28f43b4b64181f28d0e6d2eff8a36338ab409cba16e91f4ca866b64788f92750f91ce2b6f43e90ab742405b0aa4e2995b254b76482457b745a5d35e64910699ab92ab695cd0dd1adb732e948810b9d657a8a665189f36bdea26aab2bcd3cbb8b08edf97b4a3914cc18d64380937bb2f11d363b516bcdd4a8cba40336a2d5a3c5a926bceb3b4afdf37ca94adb86c0f51492b44e6fc886f9a5b894add243c8b352a022c84f3)
(br 169
(pk 8 28 0x26e664bc575185d37511655f02cae395e9d0ca056e9d2bd9bc4cd12ce26a3b5faf4ba216fb75c53763c6e837b5ab71dc4af1092e029d57d9b5b0d4daafba4b99cb5bfa75a14d9eb62784b57ce2b8ac4ab7a75d62b8d7e6a34b422c181169afc24dbfb01f8d416ee691d4666b69220459335afff28c022d32834dcd794504417700cd85a033333674b128baf9918b4cd03223bb38658f974f2dbcda02650fd332cbec1fa2ce74ebfb0fb65b7bfc2a266d6378c4979aff7179cda2d9e42b2a2a404b4ce71ebdb7b8c5b00b8b8deb0ce5aeb6ca352a1556d1e978380ee335eade9)
(br 176
(pk 7 22 0x27d5c3a512037d9dc6b33807851a020e4b9ce118065e92d5cda2b2890bbda4a2c99546e6676149ff057e6ad81c1bff2369a2e387d8e83a3e023ed9cd3cc1de246e6ab4518fd7ef57194495a87afd90d5e8bad655d7)
(br 179
(pk 6 35 0x4b467d7e4572d9e43a696a25c2db4887cd3c4ea97b7dfd059a7da4b84b57c348243a6d3cabe7141ede050e47e68d5849757c6b7b546ca73a662b08c5933bfc7eb8ee3)
(br 158
(pk 5 20 0x256bd3a096121e8c8e0b03b96bd3cf2225e250f1bde6d3a9ab7c6a5665)
(br 178
(pk 8 29 0x12257f33ad3acd6d87d5f610666818b63f469957a17448e6c07982ce74a26da5b68d0fb8a755f6106e28b4c2ea16e552bfed08c2d7702c59ff71c4daacea06bd0eb8ec2c8cac2b95eafb34eb3a9c57b4183a1f9abfb05abe9fa8e3dfd5e87d36118b5fe41165c7921580abec8d9cff496ac9ab48b6a33a99c05a4bfaad02dbc5923ebe24a3df6acbda2de68d2ad66959cd961c57b0ef84ee27a37fd7ae613fa5c733e46696a5f9597ee719f35be03c265e31288f877daf55b6f9fa0180dafc26d79d918468d6915a04c8cacea770a99c3f61cca0e02cd5cc4abbfe17b8fa77fc7ae7e7f7fd3536f025d030d78ff9ab9370e66d64f525e20ce3f25573fe3dc16db7c36bdc8c0f2f)
(pk 8 30 0x1bbe716482b7555c69b6138bcdfe256edfa74560b23f911f70e0b322c23e3fce29dc0e6715aad555fa8cea1f43811c5e20b33f7aaeab57a21d5a215b9e7dd00a1c2aba8d39e46fb99183374b72a79db491f780b95095b419cc08ac569b4effeb707e0fd2a3ce7488adfad3f646db7d8941f832095a8d23befba7f8f89f647846acfd755c158351b8ce289c0bff4791db60b27db0ab774bf4b86de0d29c57f9040e87718adcbb6d3a6d1391d1a36755eb5e3ec4995e5b71203c4f254c9e037151a9d6d8d62c87c826b41643d18240e6eb9f1a44d780f2315b09d4eed424416d53eadc0fff955f92bc51e093a9dd877ca365))))))))
(br 159
(pk 9 33 0x7fdf87bbf074586c561bb6cff3b1ecb59197f6e3eebedd239371f30931520e044dc85ebbef7c26bfbd13e0771d53912fdc74dd7a7571abe916f804b6b245ae8febd8023f39c36437253f1abd0fb8e880eeb28ffb2313e23ac0e88df9459949f646f7c916952c8cada1075dc759591bfd3e8ebc20e93ec8cee0c56ff94200f2553a22d8d6464f995ef7f9dd52f2e34bc63756e85d9c1764d113abebd6f8b5c6b63dace6bca2eb36baef7a96413a83a2495a27c427d9d63ace0edf1692ead9766e4dd2a3c4bb7537164e761a980d95c75d031d9b4275332ab7b8ed50dd3f08c92274445817b479af6d91dba09d11f04f8938f77e75f7ce29b92e756ea58d175baee4e8a9d18d4dffc8b4dc870a8747de46df6ebcf1a4b96b4781c01c8dbff771cd795860f10b7371771816c1e899e5ecb9147bc5c5d0ee48cfc57a1d99c087bff21177552222af77c49670fc9d4dc67b5ef2b2f57e179b85d12b1afcf67891fb6f2fc5d7b530bc460107fed1d8550f1699457b39f62ca3cffe30bc5607e3946ad95)
(br 115
(br 167
(br 154
(pk 9 28 0x3acb61182bea477bdcb3fe1c8f2c91b0f6ad53c994fb25e65a985e4cc1161e9fa96f3cb328466a3562825f18d41d1fed2a67fb69f6073547b380fea63f6c8c2f6ad169f81c17b39a81204f3fe3dc62662ee7852bc7b6a68f03b8c2356fa31f6675684517479950eaa9b40e7d95a1799c590089fb5460795eae08f0ffe92d5b0a85e73bda4a21e2f05ae1e049f21f0e10a892b9b7ab51a4bfed5e59ffc675a3f48ba1339c2582f6e594fc32cb28a633e95a1652a8d1a5555cff6a4f53354d0f0da3748ab8b234d49c7f27e39d15a4da4f7c4cfda6bc649a5806f4a15e95cc66dbfe26ac92233dad0e7f3d9a95ee347e69b78e73ed4645e3335a81c0702673688783854fad1e452bcae2f08da55378a64920143a35a913cf5cd3d55c8d2e81e845bea98fb1bd5427aa0d62f7ec5d1b72f37)
(br 166
(pk 8 19 0x6732a5f35d332bbde6d7040f96575182ba4eb45cebd537aa8c24a5c390ecac8c69a59bc647ed0604af2478c01179d62d719f4df738ef88a915afa05be261b9b5532bdc6f7a444fcf81ee3ba58072351aa6262748a52ddba92a989c2592899be412e3705464bf3f47054e24d42df668c4f3e48f2297cd727d91b51aa455b368b28b0961b11e592ba8c2f7f5166bba9b2e8ece7692399)
(br 172
(pk 8 22 0x8f374bc1222c6f0297b9f0325e8b0d80aa4871f926fda3f9d9ae266a54885cca156d3577516bf6954039aa30ce04246f1b61db24c50b74947f89e09a48fcab10a84d716caaeefe4dd3c94651a1ef26cabc27c4951e3f11e3f636692aaf61c4a855d159f6bf2276d2f4de9b96424aaa03d37596705cf7a006918b8d8d7a148b9ff38b2d937614dd791384f8d2c09849659a06f39954b4384ef3ae90faa0fcda459d9289f746f4ddf60b7e7df05e646e831bc8f71d28b22104f75efe59cb912477caab18940dcb4593d85f10a6e6548b7de7978cb13cd196476c88ec68f0305e461c0a8338f0e379b4c56faeb5)
(pk 8 27 0x33a52abd524f396c43944e913fcb4bc0c01d3be0355bf207087d2cd7b5bfabe36a01179a50eca72ada25c6354fa4bf2a30658dbb91854af2c8e5e9059d316f5518ded571d9181dc6875686fdd2adab08934e5381d2f0498a579e7061ac3beb3758c558b85e3ebe39cb13f0f4aa43ccc0e094bcaf2c86f1649f56bf2356940e17b8e978242fc6764cc2ce53929ed193b038b71e51a1c4f9a930f73ac75c96e385e06fc84b0395e978242ce6b39e70b8c9eb0e7d95a2cb239b802597907e069fadccd32396329bb23438fc4cc50227d2591b57f55c8704c6f5fb194cd4b4380dae90962b634af0489f9f96cf687e328d1b09adc9c26e71b24d0e0684f3b07e574fcce578b237df86b0f89e5bde9a44c5e073c92585ee34cce75b9b40e57afd2f04eff1))))
(br 179
(pk 8 30 0xdd32303add7ac225ea9353f8315e0e4b85997ab95e771bdf701e4725b09ce663c3dd3328b293328b2896870ca64ab4bd33020b60e9aab834684635905282dd0930578c71b2f1c4723e449499db994ba8a11c064b38a6b5b7a66264cd15ed4ddc6ce26625b343b4cc6b8ffc1da2b88c81c5e191b4e71919a5992cfeccc26bf6ff123cbc358d0246f2ce30e192ad0e267f4972cca0e19f69c4645e2b9fe57956a5990bdc35e2b0bd4951e2c9178c8fa323e6e86a983ba3c8e75a8f2ffcd4f39d84e45706afd81c6ea485591a8d1e95aa99830b30e43cdc8f651945e36a093333a4062bc6f15eda2bc6c6b67cf6c89e44a7949129ac78fccd6debf48809e6f47f870d66cde99d2287d53fbbe4337da47f2693c6a635574fc4b2f24b1d05f332665909)
(pk 9 33 0x4a1333502e087ba4b71a8c0100c96ed2cfb4fa50bf49e4d3919a77c8b85117da9541535fea1c6ee933813ed4aadf43a6ea62b8ae917bdb7b5496f681d0e7f59cad75d2a95e17874b66ea2c4292150f743a15e73ed537588beb86bc27cf1e24bfea66673aed7f254cceca19d85ab29caf37dd6d2ac8557e7d85f448d1dd536a6d2ad7ecf7e73cbae5695d1a2b6480f45286bdaccccefca552a6ca0fd1c8a179532a65b4891df90bccea3aa16d44426bfda0bc8bfd00c3851fcb749f573c855438de179ddef36bce845cbbeeaca96e332bda9999c12d3919448a91df3b35602454aafedba75a6d4b3388f16a98d5be45092d05b36f5e925ae94a03a6cae7da2d4b65196556f9c6ce2eccc99fb50e7b4b47f574ca3b2bdc68bc40fc955cbaa31b5f6a9a67372a63f896dbde243aece65a16de9542a0415470578cfec7b88f1e50e687f81150b35abad88f23a4591b8884fb6dffde538d7e12bc0d4fa2467f5157029999594ec2e3fd28daa55a2cfb229aa44669571e1b4bd5335ec3e775c3dc258ce37ab41d46a6c25cdceeeb0420e671d7518f4dc55ab9f647d4cef5b008f766995c3423a8d89f5b10b09f5c5537f699bacb4ac95c2a1ee7735108b6c8f499)))
(br 167
(br 103
(br 154
(pk 7 19 0x33a8f35fe472346b960504b4a01738b62bccde3c38cda327dfdf1819f6f2b72e8dc7a47f79aba12f8a7adec9197937719370bb54ccba6dc3a5e4efb45b5e8fee78f1fd4697a381f9fb48a6d424739cbabd6fb8bda4c158fded7193e2c9cebd2f40a6f7e0fc1feca8caea580f4e700a28bb3f6464fa6ead)
(pk 9 27 0x1d6b38b2359942a1717ecff91cb119582f372ab639f99eb683fd9488e7df19ef54b11c5ad3767f38160ff741f9309d9f6fb57ed3eca36e846d4470470e13c97b1e7350b0d8987e7b4884d7e2a339ebcd19f29c92942cd2c97b35d613fb427371cf7a16c5e3c43c7d3f0fd0e0fafe963ebbd32316d6b0b7c4f6a7cbf7370ac6f4395c59714ddb44a877f32343933a5c78d90db74c69f2b95a15aae3e0fd8e19d8c11bd9763cbd10a94f5853b6ad600ede91713acb598c7e1605a96dbc2e2d8544e439fcade772d6395dae90b26766a6e954cd12cd2d402ad21e3c7d73dd332b8af8e39c37138edede32440b54e8c2e791b55e07817ab2447e323d58128fc523efc37db883d646ad23d0f2c8d51c5f9ff7c45f2ce465b27fc664df1b635854ae5787f7c5918d768dc648896a593a7671bf8910b323f9bc940b7b245be03c4f78fe6f47bda153501507a13808179f0df22097c65705529c6641fc8f3471c7a964c519bcf6a1d5dc7165c648ede5d33bf20a9921c59c8d5a25669cefec4c05ed351745))
(pk 8 23 0x15366b3a7a5acbf9109b4d48e74370d0dc5dfe8374a63a31a52fadef486793187c3f8786c93677b55b4881c3e9b5fef9468ad5991b7c866491017a456babf704fad5a6e1f054cab4912b78e5190f51b8e3388cba0798d0a51a295c1f89a1c937c9289f5680bdbc4d331595a4dabe926da45a97ad67f7560728c56152b45af7d36678936070605b8b3bfa4a067f4d8fc37146d486ba9f83f3224ae90d1421df8de5db70fe17c4f438cbf58185e0505e684afe0b07fc52f1bcbaad10c2336a7e1ba499c0dc41cdd5fa38fe8cf11aeec588a9b71468cb747c9b9b4d48b9181657f5336ee8de872383f8b2b90a8a9f88ad9569ba640e1f3b7b))
(pk 0 0 0x0)))))))
(br 117
(br 167
(br 151
(br 166
(pk 8 24 0xbc17968873db226289b3d5d16463dd2aad41b2704dd5c97936c1e8f2aa2696294159e273c8ca477c26baa19ef6fb8b3f8e8c2d170364979a352c2e3e47ab2e39a86f2b809a991ab39c45c13ee9088bf182e57712662f11bf815755889aae650de5971d67ce39245788f884b7f9ec5ce2ce0f9bcafc562b835ef1fb4aa9d7f84b32a1d5914e879371e6acf6fe855c751994ce2c8bc4d3d7885fed1eb4e8f5a8926825fb78c7f6432d337e2963585e9f846165b5c73296eae379ff9e26ef992510c956e9b5486ef786c08c72201873778ce3a1c945d24379342ee36bcc2bc233af7bcafe26f0daf7bab385e713572c5c0535a59eb59245c70e0b789aa1c2aae3740f31e4e40110aa4b0f9abda1189c4bc522acab687b10466a2d0fb9bd83)
(br 190
(pk 9 26 0x1ac3f382e77a729f88755268aa8fe8c85a583f2728d43226eae95d1a15f3c6b7d0eb372bbecffdb05935aac01bd56d23918d7c7c748cdcddca772d3637a1c0bbfff86b632695552ca6fe94be652ca33598da25552c80cba755eafdbc4b9f43c53555cc595595552dc9cf23396cf2afd467f30357d91f4ae5f2bf5376db8aaaa5a7e275ee047ba6ef305f881a6ce406ba86396df221af09ea9d7ba144272061bc0f9bfadbc8c9a7125bd07eb187422487679c74d0328c5dcb07ee3f18ba06a5bcefb38c0d5671719469ae40655ab9b791fbca5b236deb16eb3ca34224c8dfdfd2b9ca3ccf063e305368c3ebd7dde767bc4a1e359fdba3793e479c9d49a7bf993f370deba27def0672d29561adef1b53ec8dcc4fc3a3495c71736def377232e93453570ea879b8b2175b8eae5c738e2a27d5c2c9cb15558c9420b28e3d164a594def5895cdbd44a69b2ff2f774063e87a7e85c8c2c9e02f7406b187391d73c06aef3af4d95ea45cd53a8f234227af0aefadc48a6873f9b5469f8c9e0b0a8b214c5c9a9bab2ce39a68a278eb17b42332b3cce97b9672c65364d71379bb1e946ab245ed7533c2c530de9b83156ba43818b8c526ab8f7)
(br 186
(pk 9 27 0x1d7da15ff57d55e771c4957ee9b2dd878eb36d59aba31f8f2fa13e75dd1be3c7529bd43da86e38d6bf5ef519ef71f8d1e3f52de71c8cbcee0f42a3c8bc6cd9ebc7529bd5562b61bdd71938ce6d196d9f51ea313af75fbd562c61ac866ca8f6f7890cc299cd92991eeae3bd5c13eb5caa86c1b639f8e3ada441b9ba107b5a7c86ab368b8537b52f853a2f996e3a7e8579cfe435b85342afcfe9bb8eaf0cf306db4bf8f06c08ab0cb6d4291f551fa8f74a47eaae6c8dd9bc79ab6467d13d191f7e4dfd45338cde151ede33afb14d38d1e2e38e3f3924c7a5e7f2ac87298534d1368d5c7ccf490a9355bc5a430b849b11f93523cc949167a8ce788dbdfc9c5547e4352d3fbf3ce4d0b94c29810c6dbeb522fdfbd4b1ade736aaa71f7492438f0d6f5559bb0f0d607a05cc9e53006556ac65d46de75b7769c66cbf1f5fa9f82b2f84fdfb63bd)
(br 176
(pk 7 30 0x56c05146da4346fdd03553eb7b56267129c0be62ac75fb21bd78dbcc7ea59c49deabf4d07d3a9bdf0aee7cee3478ca749478c14d578082d62068799e1cff735095f3cddc8c62bce75e0a9f39bf2bf6f443df6ebdf752c6b7a934237bc2e08e1ced38f8e67509f5468679cce87a3ee8cca5d5eb99f5c752c2ea191)
(pk 9 30 0x52c36b1d0e4d79c65c4ea0df183785d29ecad99679fc1ff30319e48af6d1bffd520ff99fc1fdf9cc09d7fb41f997d9cbdf02a7b6d2ff2343b8e7f8f1f4937e8f59edd37daeaab8df9a59badf27f7efc80adc2c063747ee7247f8f36ea5bfe7571b4eae37ecf39f68691f7b80b6d43a14cee275878ea8f2b6376b6feeacf60b19736e319f0a6580f5c6fa26efc0f7d5c7dae1e3e1245c5472fb0bdef71c072f71bbe41bc8d561f63e37b8e1199d7ecf5aa42e4d21a646dbea21dc41602729785c6f26b555c64a64f43e9ed36e34fcc53fafdcd5df6878d6bf6f57e485558af462b94cd752d1edf48bce79f8e9f1b49be6e21533a84e204256d7343b8c045c4aed47a01cf033aadabadf43092033c9ecc50aaac531bc86ae0b2ab1e47b2b8e72c6f6726a552aab11f2c8d2fbde2b94d1ee5ded4aaf521a468df6a590d0bafd8ebc2a14e2985c6f5733b226fce67bd)))))
(br 140
(br 154
(pk 7 24 0x16443cd67533990dc0c0a4fbde7186ee3f68f662475ead667d8068f74dfa93fdfce67f3254c227fce80d6a2b8d8d46b6ebdd53b7cfe2d35e442b3999350295b3f117546f9679b3528f4e9fc56017d64960946844b42ccbe4df4dc77a8d1fe7f9ed5bdbe49fd96f81ee32bc5a7f4fdaa7bc5945db00c2f15a8f3d36262c9565781e8d6a9bbb6da229ba595edf88a4dd9b9)
(pk 9 26 0x48b56d4912cb4c026effb6801ffd58fab2369b3637e47bdb8cbd0786b2248ab9e46f2466ebfe67f823917251a7ead11e3cab7808f947d7aaadb4897b525906d5df96fa7a07d0d75f3738cde3abd6050d7e60b28c178f633981ab1c566ded37f0cbcc2aadf6247ab9473ae36a736eb7e1432ffdf996eafdea7d5b9ca446534323e369bcfe0617735fb67b8c868adc75e8ff0d9f48687d366e55ea93e33b8e32315a81e036d0173064d799e4322f4bee31bdb6a9c7ddf4906f0632659a86e9e80c289ea51901050174486bccf30fdd1c637f3012636c186e658f96e1f0bd247932fe268f502fdba14373549dd4be59296053a8b24a00beabaaa1b9f86b0f86b3a85e151bcb21659437cfcf54f816b18771c0dc605a698d5a03f7832f5ff248c57537875ff6d6e82f3961762e3365baf52c9eaadbf45))
(br 173
(br 154
(pk 7 22 0x2b4dbcae4d4257fb467119cb2b7ad4bf986d578f7bde771031ab08cae7b4d81920fd2ab915f8e87718ae7b2b19c5a45037b51e4d5fae8ce1b14d1ee3b6f509ef6c0ff9816f371d55b7ba05717bced3e8dd2b89f33e812ea866e191c9597a2c99f9a7ee245cf)
(pk 9 23 0x1c8ae2b87d8d7a37a6e2614e394d8ae2605ba3f26ef63af02ad24df9c70c534d1cf9d9e15e9a2cb7cfe75e0493b2bd79f989a9bf1c2caac0a74d32b6b3d5d6275e86b8e33de4e59c27cb2ad33135e70a7568ac75ef2738f37af4571bcfa2d61b3cf72587b5cbd5b0cfe262d679edcc7d6d5ef5e591e7378a8e4a664671342c569b7897b51e47b9329cc84f9e137b092051ec7cdf902a644d3a39b7c813f21feace450cf79b07e7f62d6acfa04d74d89d76b02bd925363e4284fcdc0956a100858c83fd58ace583ba5e9ca44ab71ded4d8091e367b16576a627c91369ed05b18365926f6c51ef9958e208b0d9ee3b6e847c2c8df27a327dccfbb2f227efdc671cb19b7387134b127429f4164c9341627496da140ded7921f639cea656ee8e463df61ff42ca444c2cb1a3cf7df9c5fc670623e8d5a51d4dc6ba58bda57a145932b8ec372cbf4d4cc0c073d2c40a51d54cf1e59f2991f0e5580629c5373f7ab82c997b45))
(br 74
(br 239
(pk 9 34 0xff1fb74d7356a9abbe35026ddf9ec60aaa512670bbde51934fdc71f86c0f1b4171ffe6f915ee4d5df1ef6d3eb631a8d492af27dbe67ff017aab88f6da584c177e9a26c0c880b4dbd00832b44abd2694c8f14c6a7698c16bd4895a29a6991d692878195a29b8f863ad556a6c3137bcad2baac136f40805c47ebf033eb19393dc967b78c5195e56a681295c762318ffa328dad4d43c931e3fd289774de25722695a4cab24abc02ff079240566f794c4b7e26fb401494d14dea14ef6a3cab2bcd55c6a29afc57c38b8adf253a2656a6d0f1ace5d3fc602ceb467b14d7ee32bc2f25819378615a17428fa6f71a69a8a6640232a1e6cf6b1fb3eb4cccef12ac8cb969db1451bb24f6d32b73c37e4a1e15ab542953749657a6ceb04d9c7e3af0d7a07ffe454dd7a32758466dbdab7a845c2ac8a72a13da6d294c7bf69360c0fdbebd2b55bd3746ff14dc77b50f03020fcff6a29a84ad6faf40f8cbd287fcce50c79fe640f3c3affd375e8c9b6cee303bf43)
(br 261
(br 166
(pk 7 22 0xaf46ba9ae37bc5d378bb638a33ae7a1b99c0774572ea184bfe2e1ee3382e148f2728c1e259102a170f2ccdb2d096c3063ab8e570bf10ae9a87990de35bd5c71768c0c4cd34ca0586ad02cfe810b8c86ec3599eca63fb5d4d98207818a675aa53a917f49407c416ddbf23c29d0a1ee7d6091943d593533a75cbb1)
(pk 9 30 0x672bb8e321372cf6d72c56e313e3f29f4ddaa019eebd2a6df2da36faac4df57134cb8e9171d18fac9f58b8e1e3ea8919c1bf29ab17aa1e0635bce723755f535ea4b8e6741147a9171bde7b67c7b64137f89aae2758b3db52287af46c32bda584d338d6bd3555db475cdd7e2b3dad0f3af3206a5bd5866f2f4a619c0b4cea79c2c6562e35595a338c8534d1ed2b8e2528ceb1f9cb6748936536f9662b8a69a160aa8d3752d237bff8325326de8ce0dc647b8c0cdf2bdf78ce718a66f92bb6dbe9133af44c9534b432e3b1008f71539b2af0c324aa92e9ed25377102d341748d4c4c29deb8f4c1fe7b51fe12ff87ea9497f4d78f7107e4ccb14d7a1ee4d8a60586d401bd569372b534ff269938e9b99d86324d159ca4b2bdc7463deab556a63ce3f33a3d4232878ac1f835fb68a98fd7affd52f4da029b3ea968f14cad518d83aa6b6a3c64db6a2b7192594cad5743))
(pk 9 28 0x9a3905849ffe531fa44ab0974f8c1fcdcdf54dae339d64a12c04b4674dd258550e379edbe256b95c18ae199b99d7ec9ae39f53f1bd5e1303c33fcfa37aa6360171d1e2d7182d09e9b8169a76de86ed4ffc9ab3699d6a12eb7d375e8190cd761a4b6d2aa55864436750b4c2ad4369f9b4ca479bcc79e38ffc0d7bbde7f9bd373e9aea16cdf835957e71bc535686f01ab934af1ad7e03e210efcc837ffafc2c26623572fcde5314b8771d0893ef57046b568cbc6718de2e93fbd149fab29aebc4cf62bb28538f6d6b8ecf0de9f134eace3768d0c8f170dfcb09fa3067bdc7e33df5305d46e5a1e06aa8d6e327d53a945158c692670c8ce9b7ecf0de9467a99560ce454dff5fa4b69955a9859b7c4046faa69a52c2c059ed711a6f27067544cea6bbde0b03c754ae2022e10e8cac57060309c1602a5aa45694c11b6d08a67031be8d088d6f5159f55a0a9db422ae9fb3dcb82ccf0315a4b05a8d8602fa55b8235b695a3f08f4326d1de84a08c9a3cf6ff5fb6bd522e36993e2bd8e27adaa25c767a1e47dfb10c195a679bfeb09b572537c25c41ffbd5928d9c458715d5a5fab33748a6af4ab71865abce2bb1)))
(br 63
(br 228
(pk 8 30 0x17a61a289a3f3dbcea24bf059bc0ba98879e726de05c67ad8baf19da8d43edb4286c3f3ebaf54cc95c39327d4282d42e35f8953524939e496312ff4cf978ae6733cb2d34384b0abda22f18e34a6f1acbc2cd886d718c49f5a6697fb5341ba156267926d98d5b0dd0ff8920bff250faf5ee3c379552ca7e4f88f4d7d9cb71a1d7ed559e89a9fb828638d5d5621f9c4df510e6e4def55bfe12c679284f5988542ade1ee7feacfebf3fa3e1b89ab350849d6719d19e6d1ed300bd97ea84b457727fcfc9139698541664e58ce187dd4d56114de871b06ef395ce2b88c92f18cf7a53)
(br 250
(pk 8 27 0x23c1b3ff8d5e7f463f0fa966b436a967dd1eac11809ed94e97ab2942e38ffcdec34d23ea60fc7da6b3956190cc7b90ca9aa9e99371368d3e54c2c82e3dfc54ffeb1191599cffa9df89b9ea591b63c05345626cf4ab51221a197d93e9211ab48f54e1e156d3670cb8d7ec9f6a86d34a638a479bc4da33f9b432c799376fc37cf4ca7177195908c135305d53718df4b06eff6d87c8fa96bf29a281fb6aa6d3bd0596d1355def4dc337a33e7b8c45170aea61da9b6dab994fbafe9ec4e6ed6f52cdb6d6fafc3f27f7a41122a7aaba343)
(pk 8 26 0x12c0b15a6f8bc50ac8a4db7a5ece4dfda048bb4d86e3589c78b688c4d7ec33f6173dacd4fac27c1eb29c5926c24059ad56f18911a54bc56d65a63df278c05f133a457ed37194cacc7a13d3408ffa642447e4aeb5887cfe02cf71b923cda654cdcb1fb19d5c677154b4aa69c8897b3a4bdac3f7ed2444649ad8ce167133bda8a08d1f9e00a295a0bcdda6979304697aa6954e289b9621812b4a242e56b1029a8935abf118b2f15a67b5a3d09e7d650cd92a5e478b8f2ad4d1348f92e5b3c560bc27f1857726a2671fa64d1e4aefa713fa18ce5626df8fe734b10d5a3cd899ff1378f438b2d51ab38a253418ffdb56ea12e9569f95c2c8a3fd2c5566ead1fefc265605a494ccf75af44d219926fed7b)))
(br 52
(br 228
(pk 9 22 0x15a0d9395db67519e44f7a19373726f7a4dc7e4dc9b8fc6b7f87fce05bcea5cfc436d13e437d8d4cfed1ba8a2be6e596e928fde2898fffdc4ff739b26dc8075605938d6457e6ea6f7a4dff4021666ea582cab50bd8fb55536274f77f47cdd732458d140f9ed376d9b7ff4ea621c0bfa33a6ffe9f915ef00a1b89a786df2b4afc738b6c6f05a6fc60d776853f0daf43e7f8fcaf318549f9fe3f25354890f6c1f0fdc9b69bb8e7b27eaf752ff89ab4dd5a2b5377b4da48b5164ea04a995aebcd425a3d7a161d6058672fe9edbe1bafd7adb29a68094d79c594dc9b955fee26772d3ae3b1134d49b95c6b331be3c6a4233f9c4d14e478a89a379ff7c4592c1b9b69a531374d1bc6c2c89a6f4ddf41523d350f6d06f15a98c6d94da6e1b1bc677229b0f4c2c95c8a397376aa98ae237dc576deaf0a8596739268d66626f1a199)
(br 115
(pk 7 18 0x4d2dd3710b549afeafc4e840f14c092196e43dd0277c03d269b0210caf9bbfe1c10f75aa7e915f81e1fc28427a198aade5689cfae3bfaa9cdd36a5af46c873726adcab3186e871f214e29a96a14fc8abd7b0ae3ea1e5933d9c758dd468647cd8de6ea6c8557a689ac66ff1cf6ff89aca644521caf4db1)
(pk 9 27 0x54c0898ad298c9fc33f13929add533b4d49442cf11b5487dd1f59e644de30fd85cce878f0ea8f4d7b58592690e078e429344d324cb71363c86ef83f1376467633f82e5354d664a5fbc71ed12eb62bf3f4c6d6ed91bd4b2ba6e2cbfadb5f9ab746b63a7a6d1c756ea63f0a75bc4d56a7c7d34dc74cd9e11915624f9cc78a6e5e7ffe2c42efeb86b647d42ab671d8a5162534c8ac9d50b6c3e4dc6c4b15a72d3cf4f715ab1135bafaa983f1736dfc0f456d98d96729ff81c27b3ccee3e9bc1aa3228db56de2ffb92b5c4e3a53ac569314d7e3af7c0ce3b119c095be1d258168f5481e299d64556f2b4ff1fafc7c89b75357af584d0cade326f92571cfe061911e184c7acce26adac523466a896020fef71355a4894d6e013f9286c3e774eb7d0092a74651ee3096a14315a7d5eeb7096912bcd37f2112989bed04ba990d7aed04b0cbaf0ca114caf3f90ca9a561c2783dd62c301073621445272b40b1f87c42b72ace59370d2a607fc67cf00832a7a66da184c5967b4c0c3e9f99cac1f29af40b67997b)))
(pk 9 22 0x164de04c07fcf62bcf2ce06e66f457b53710a3e33e53bf233c78e43eee88c4c7e47c880b03ff19f893860811bc2ccdf980223bd1cde44e8b5324b9a8537c31ecce757fb569d5644e0b716986f9e7f82f8c9b9cdba0cbace9b1ac2ad4070e43bd9f64dc6c8f2bcb26d1863f19c46434bdd359a84aba98d55d3f19e0d14ff356d78d0c2ba7a3394d0e512f5aa8de2b4ae1659ded13a286f1667e26f8e1af47d9b986576a6d09bff3ded9d69f9d54b5e8469b82e3c6d02514dd3eda9371faf411d9bfcaf71f34d07e22c789aad15f8d7a0fcddbe26b579d7f620a8af4d737b4ca0af2cab1af19c76226e18379ab7f8f54c53723c863ff73354d2c87da7e454d010abcea98d89a7f05956df6d0de2b535ec6adc90fdd4cccae36fc962b25961a75fea9b3d3779c2a55bee14f961661e26f1a6611a197e29e999)))))))
(br 153
(br 155
(pk 9 27 0x3a6d4fc2cd1a7a51a1a33b5e912fc2c96815fda0453316d22723f2571bd451ec87e6d38c7d5202d46a1b89c578bdba35df03cdd2c81692417192eac026d5d0b227c207fba7901e9dd4641e8b536168b22fe65b85917b5efb125465971de83f1642d656a9cb39c79c8ebf6a7aa33996c07a73c2167563661010b2375bc0ef2da85b7e39488361a9733384b6de99bfb02fa7a92c0f0ab56f68b63572352c85a29f8cc22b7bbcc16831f018107e8c02373743eebd84ca591a87e340f83db03ce32be3e0246abce6eb00d89d582e4ebfa11b4373e85cca670ab7d7ebd6a80ae99147c60777c3f3090a35c49724816db6f4cd669abd36bcebf0bcefd7248b4aef684673fec2c996f9cbd433ab1c96c94d4ca7302d2887a16026ea51afcc0fabc6e4913ae8f2d784a4f7e0dc1e16edd18ba1f5fc96519559f9644cf9c8a68274a1f319c556dab48b98cfed7a956359ca3c597772c7718a9a178c83450c8b32f0b4611f0fd7a591af574f442ebcba450fb8f72737b58e5c53967d85388dea2da5e61479af7aa8c055b64611833b92a48ad5a1919a8b69172d556caf25cce2fcb2216f969d664dd4a171f78d24ee2b75)
(br 197
(pk 4 12 0x1ab50936af56cf5928303cb5ab7a48b277)
(br 119
(pk 9 32 0x7c19b546159bc4cd4590af0646b5219fcd58dc8aad8b24a5ad364d8a89d082f14e228dea244bc4cadad308f73b91e4135164ae2615118321af77c23b446feab64a2b0626cc8a936fe12f6c158b63ded9201b8d5f2d784594956c95222d0a701b5a3ac994490c2b1522c29ed0322b8f88563f9322816dfc64a5695ee5b233693ef7a551ad46e2d34bc2f28935a771bc5920bd429cb59c5490108ded65082ca0b26ad5e8c3f07fc5590abde2bccc5615e3f17946eeeb9afb4eb8a707fa618cd68e8475cca8907e21d1b4dad28c8a7f47f24a3710a74a51804da4899717a93e6bd5c4a1991249fb4cc7d6aec20fff4a9ad8da4e7735ed493d722831142be12287e65c4e325a62b95bae0fa4b7cf5927089a8dc49486d4d5bbf180546379a9ab1f164da25d337c3ec615825fb45e0ff10eeba93d7249c74c047f534d)
(pk 9 30 0x1a8fedd10c6748a6811ef674506fec2e411ae71d0d2de9b5be5b268987e11ab20ffde2c8fefeddc6dfd626a5cfed140635558b2fc9079f2965a053347d4c7f6354d2bb9f0e9f6065509b2206268a9a6a09be0c09449befb2ac6b16d4699f5c03553e300946879180c04a9a6cbca35689a1fb673b8467b72c5e3d8d4cefeafc590bd2fa1284f24b8a6d575d666e93afc7da16440682c9ddf6a983a0c9145247ae2b8b80e8dfd1b1def4a980e46c1e80b964f7b56cb743a0697bae4564605cb944dfb375d66eccd35c7ed007a2d6462e54dc67b035fc292a8a9c7c34f585eb38b8de5725cd7a343ffe9f6a302bc1c78de5692e17aa74961d16ab2558da9796259dc63671ea91774eb86c374dc888b7efed08bf63c3f35a48ff64c5e8b45c99ff591ac4875ed0bc85a9df0b2fe891672d1ee19c2dfcedeca72292e41165467d8107b2ca84975642a17468bdbe8f496a371cd40c8519f747d6d4fc3f03c5304db3baf646d1afc2d0eefab82e166866651de82f33a666a91496a5ab2bf6068a4ccf241eb806aef6af48ae3a3cd78a6844d406f1a699))))
(br 125
(br 155
(br 165
(pk 5 17 0x67ff3c590bb8ccaea6bc4256bfb43afce32d8ac95cd33)
(br 166
(pk 7 26 0x3cd7a6ac4afc25abc94049106cb8c149e2014ba7435a9b360326f315e491974a6bd7e02216eab3468f4ebfb73512512699772519ad0308dcda85c3aa68b62773ebf4aa173203cf00a6dfedd5f9ba952aa75590b8589f1d688c9af6e82d567f9ca3ccbcb3966b1c95a6527c2a9257a1c2e59)
(pk 9 27 0x1e707c75a3d3f7b61e8b96f79c6875e9c854ead4030fd13ea7ee5bfb719597b3327e1db44188ca2e3a328b683eae016bd6ea23ae3ff10a4405a9b353afc32e15ab5ed1d1f0fa3b3f25c926bc465dc7fd8d9061fe7c2b4755c627f1bfb4fdfadae4d87cae7d2d8370ad5a5e82bf58b6275fccc57b6a6944cf49183fe02bd6e9af0f7368e89a11a3e8def13713cfa998d86eaf535422dbfb5ff1bce359b456d1f30fad7edd3ebdec4f0523dd4234cdcb733ec3faa43b8cb227d45fd8ad3316c1f2b49f36bfb4cc5935438b64b8adbd4d6a8d7371ab962e00d38c1b9a1e634dd7a3595ed57ef395a6bd47d7082e33569abfff108956dd646afd822ff8c184da1752fdb6af83d3356f58906cb2bd0b20426ffb011644fcd1ae2a16dafea451a8ffabee5a665681afd7aba3d6e6afb89d612c3e0579cdc8802ff09656b8d5f25c2bbaa1cf06d5dff142cf514abfeb120271cd8f8631bc881dd5832843dd45c6d4ff270b2e307aa5c99)))
(br 123
(pk 9 32 0x8acb8059affee8ad397f8acae026ad51692e2742ca31be8c7bad359f1bcee15214cbb56363e3fdf6d571b57cc6507991970cff8141fd50aceb8f25c5a0fedb8b983fab1968c4c8a9781ea9a27f6037a9d2443e2b0108dab75dcd37924316c2aaf9d537229a8ad5bd3aa1548b594049f35ea231b97103dab131fecbb673926590c932219bda988636d4c4a8a6ae32a73710c6eb7076491fb6a2d581e32e01a9c89278899536ac8a3e22f5ce72f059474c5c48bce569aed51b9436e0ebac8a1fe6d1da24535d331b6278cb8135e49119283e5a647b61922be99183c93520de64cbf3e19215abfea9dd05bbbcc3cfce6e863743765c1402a49b4cad5a8b2fc40db2f7a1c943fe64567ac9f251081e6bdba43548b5257aea7f9cf8f81ea916b89cef523534e8328c4dc10dd6e978151e54d9457fd)
(br 119
(pk 9 29 0xcf6990ee64e7da71f536acad38d1486299a6e30ac916c5769baecb82b358551269914ad01bda65625949795a5099751dc5695b5bfe15c8a44ceadfe4313923b62b16832b4822c8a615a578341fb1218c941d9f23dc536d97136e8b611cd80ff1b566f9109822d6e831c664327779d919584c3fb71eade2da1425bfa65cf903e3acca155b16928315a1190459ff7f66b5918b67fb2e3543139b87b96b05965c4dd7496eaa5625229793e452d64a04496ad744e322116925ad18dab1f24eebfaaf92898a9d080ba6eb9d75122995a4cc5332994bc94d32b5ad759ab2b4f6d19d4666e0e84dc747e84c2243aa913b74c90bb62d0af73eba270538daaa90dc5aada4817f58919b2eaa713c1f19c8c9b48958374a0c6ac0dc15b95a8d2d7362d7f47b9d712a2aa629829d5a9784c5aea2b2941814d)
(pk 9 29 0x123361effdc2ac49aeb3fba910dd0220f775a6d5b32204436ad99066092e3eadd0a2de36b191b71d5b2adcb0225e05aaa2455e806a437718c73694657adfd04b8d8101c2bae1ee6a5a00a6c6c3ddfd718b6b789764654dea3d6ee31383caf95f4ba6c6b47b8ca601810bc91a84b0f73b5fd89a05c74bdcb71ade8454e140634518f72288b42299569fa3494fb07bb6a15d7bf2841d8d2a7baeb9a8271d0286e6b9bbb255afc5350ab613f5c8a6ea85a9d70e81e6d35139d6d3713b43746992847d08f89971aa6e432e2524677e354c1b9c7c5144a57b4cac6455f5c33aaba39f4a04451a8afa29b08c65745d33e6eea80b2f81b92bde0aade3211c2837e7365ab7e22bc8376fb606f7723060bff38cab73e773aa66a354daa9b13b7423438a651228dbf595b4795837db1d723323326e811f))))
(br 188
(br 97
(br 187
(pk 9 30 0xe3c76e155087ceb3fffa7187c48c268bc2a82bf38cff3ff8d2f0fbfa0c2fb3e0a8fc35065a7f70c47abc0786bf0fc5a64a137d05a6568c9d67f5f9c6df06756ed8910708563e95ec8c45bf5188bbe7d96e5d0a7be0c0724452de2c26fa0986ad69b752857b0dda3dc20a84cadf982bdf6d9cc6c3f0270d7316bfde716b2b2eacf9d64c350f9ae1f830bc82c8c3286d39b829915aaaaa893ef3aa43f069b87fbe836a0235a4b6e4428d8636d91ff7e8508942c6b71c7b3c41b2ecdc5d0cb6ea836b65d0933643604b70d819d6ade4a634e8fcb7196ea291a9271e1011da4c7c2633ed57fa4f46aed5bd420fc6cdadc4ed209fc5338c1a11b3efe98ceb490107eda45db2cf93bb6b72dc7e3580af590524dac70d0fcbb55168cfa7e456a0df9c1b6b967f541fcdcb7ff37c7e45c8fb1f55a6bafca932e998fc9f1368a3c56bb23d4495772f0cb7d1f368ee15197b53736a662b6a2b49a8a5159f36c937f0ec47d05ee324eb137fcbf9bb0bd4d46f158467f718a626d3190b)
(br 177
(pk 7 17 0x7c72e664ab32e434dcd47cb8e978e968fc6f32e5ac7c84b1347c06d441e673434beecbf0f85e1f95ae297cfc4d4bd2590c7cb8e2a193ffda564be320fea9ea055ba1df4f6b57bcf68192b9e10d4cb2e0d9a87e9a4bc7eccba8c1f853bce6bc2a97c96879f97661e62f39a5e06ad074ad02fac735e9fbceaa9a9979272e32c217bdebb7326b55c542f5d89624d6995a150b)
(br 197
(pk 9 30 0x36962f5a44dae7d59549d69a5880ab294ffbf2b31e22c914c47a501c22695ef60c6b5044cdb43ab26a16104c84648994d4641809229a272f16450a6a5e7b3b80a44de3b402966ec4f25e20d1714568d425b145135af2ad84f60d3743b8ef38b22990e6617e772b43763fe4a1f49627b9f3da6e1f997218a65a032b09aac9b525bce5591af58b418f59dc04cba4b208b2c6031646d4db1018fc2309a42fa4b588d64116404c95a5881cbc4d0d5da0f082bdaa69b48a3202358b29544c2332ef6b28cb9589a56a188a039129b918ca9e2a14dc33be061f01e14907ceb0fca661b1055420294d26fc25151943c31567f9f4f58a60dc732806d44b134acad8f88a97094f58a60c7e2b6af72872b6b10290e484fdb412d15865acf69b87e434932abd624a4bd8916264b20d9be8a6adb46975624ed0961f7f9ccbcdf18c7e2987c0897d126a0924ddb10bbb)
(br 190
(pk 6 18 0x559ed48c16411b6ef745bb2c7cbaf52dc08077c33e700b2e9117666b20fc0c1f919b8a643)
(br 192
(pk 8 25 0xbcda4ff553407d78b780c944dcc7e7b02f6d27e7daa46c578feece6b1031ad86ac9b70b7cdf495f8f99705ba27b0bc569fa557bceeab37daa2677397329923ed1b5622326fc7219ccc6b10a943dd1b5fb7c1b9f83bb227bab603ab1f37418b17d87e44432c944cb6b9b6bf30c98cba639cb2c49ec65581a44863f06fbb06dbb62589644c0ecf8e4a60a85990abaa894e8f40be379dc3bea1fa7eb13b416bf4d35d2fb9761b743e2c9dcab30cc9eb47887591bcf6268371d5a1229a7ecaf1308dc7059ed03873b8de3226b6f7472ad1ad178ad95433ccdb7131b64df41a48ea80e13c237f69f9222f37c2c916a8b786ccbb09b534e5db2f2392c8df54c8c90149bba5655a6e8b266c432b135c94c5714ff0c4d4345)
(pk 8 26 0x39797c57d89dc967bafc0c32711fb76d0c8e856379eb0af9c1d72ea96dd16c83f2232d5a3b87456bf039b9ec635496efa046a99e636a7e32d783fc70c64d1f5f874badd1bdb2f393ef7dd83e5307cdba5f6da880bce912b5972453f33e6c8cb9a182a7faaa0cffb119626637aa3dc7515d9eb219569bf32edcdecdb13022bf55e21f2dc0c057e4dec454ec913f887cc63a2194d3f0189956b1252de47ce3f01a88ad034eab676bce1231d0ccfc860b01958cb1cae8bc4b76492ebeb0cc60330d890417ba8d089eed011f10f4c698e90c83370c8cbb72eb6833ecb318b45bc4ce693cb1d51f886911f6b1fb0c53db1b))))))
(br 69
(br 177
(pk 8 31 0x10e0a9347cada27d0aba2e5b75ed1365c72ffe4db1c944d6bdef1353ee6a583f2aeecb1dd6f854bbd507ecb52ccb8320a85ed058062d8fcc9596bc93cdf6e397eb999771cd789a667e2680f74e6644c6c5617036641fa687cb25883fe6df3f8b52a905ed71c2ee22b178bb2ac7dc8fb0c96e6e6c9ca185b05d2589e9faecd7d8bd5c714c86e62b46c055c2f2e6bc7e4aac8b54b3fbd5429b9763edf0b9f5abc7d307a0ff98315957836278b53f4aa2ec1b9fe42ee38c81e714314c7ec2fa967fafc9525eae3cdd420fdfc4dbe2a82d85c5321b8abc5e2695a5f12f85e3ee417b9b8fbc32163a4dc7f96c9a916f8b545ccd7b8833dbef39564862b6a1afffd3)
(br 197
(pk 9 30 0x2ee8c515d57966edba4104ba347b0ffc97274d7b96c375aa44c6bdcb026403be51a51f49a532c49aad24b1142def72ddc1768bff62e21fc3864b59dcd69bc43a2b969d5db9007abb3908d144d0215165918de6b5cb4e899ac900cdc1bdad7b429cd5374aa569dcafe38943f6e89a6ed5b7c6f71d273c7b55e0b0a772d0e2c8de9bb8e8f0ded6b3d9187f4c379584d72ccbd88f115ab9f2747c3fff5486cdbc0806455bc052d14c564a72920fa6432d5c40f3bb540523fea93fdaf0d9623f3ff0caac9015b53447ffe7835e9ae5d0a298fcff1f22a7494ff027fbbbde14e2b7b3892afc427f8a6dedd2ad1aaded53207a3d496021f8a62bf8902294f173c03ccce83fc3ff085ff0fefd4796b15a8cb4f593b240a65a9de27ac05ab4930f3c57590d544d780ede096653710bebf2d6c4f3d69d15bc1acf2512c08bddd83)
(br 192
(pk 9 30 0x1df9feedaa03fe923ccab4c7135b2aaa4552cb0b83f2c85929bcef68bf17a753f48ab22ef9c598f12ee595629b8d1157ea0fc9a4f8b2f39c7af2ec46177b5447de6712df3738931377c1f9960fea46094cbadf7a8e8e63f5680c1c8bd9196f0ab7531cc665b7c6f3e936edea0ff3cad1f38aec97d47969544ceffe548966ea59dc2e8f14c56a1059053f7b04a0c7e912e9455626df368469fb2e510e82f1f0fc2af6a6fc71ba0aa46f3a7b8b2412b4f2ef948aa4c31b7f94d6e8cb54be9b6f20da278fcdd6b83f07ecbd91ab658f8e6cb54cc705776532a7230a64fffccbb9b0de7187b64b874059fab6caa5477cc93f2fdb602cf4fc26b6eea44533b97fcccb65be8608c6f4aaf79beee2ec5bc0cfd81e9147a6a4898fcf17202d8865d884b7f4eb1698a12339db1abdd49e268e41ab4bb9f8f6dd9fe65cdd92e6e5d89c5c854e20c9ee17bb80eb256bfa3789c38642f7bceeb10cc8e7837ffb7c0cc1a1230dbfaa173314ad19c30de92b1164e4ee87248bc361f3c8640dae58ab407222767c73f6b3ce4b3e15bb4345)
(br 171
(pk 8 24 0xff6d372c79974e4ad2535e32cad42e22d0d9b20465c88cb6a9a38a3ecf06d566e8c9edbcd78b6e6e2758e2f2e50d883f0fa68ab022b0d95bcb41bc339f3fb9bfa1b72e2b61b7c5b9e0fcfadfa930c9baa64e653029d34cb942651eb12e2517c4f6aa2abd4043637b966bd1e8eb7cf2cf7e7972842a29a3d9619769f5943371247fcc7b4cbaaead13741f29afd678fd3bb6a9376fc366ef31683f1ee5d0cef90e65dfcb14a0fb7d7e7c8b11fbfcba76b7d37e23979e04cf0dd085af74ba6a318f90237edf710f90243d2d0f933e13442d53c8fce5bea96e80d4e0fd7edf4a07de5e2a75c5da4088b5bfcc79a107e7b0f9ab022727f48537128150ec805cc3e370a159b8965dcb43975be298de0f8d9af9caa9b43a8f5532fdd9760fd89cb9b8acee2f)
(pk 8 23 0x82aab98b2e5956cf3f8085a16b1731743e360b6c47e35b372c78dd8adc1e96225d2ac912fcc92e42d771350962169a2f26e2b7120a1dbedb3b9ca7e15431af0abdad590dc54563860a9f9bbe3816f68aca64787ffe7b07ecb816f30db3db4eea21d4895a58f7e3e810ff9ebf44cfa9f9fe9a5d8549a04eb22faabcc7e5d8d5aec6cd78eb7daa56907646b4aae785544ad3baac2667ff9abbe7ff33ad4386478fa2d0fcfe67eac06ec7cdd376ec73dd1b3b8b79feba9d134555232ed7d8993da369af150ea84e4910fc6c923e1972bcf26fc70def7a62744d72c56558fd1e35bcf83fe3986ee3b8f990a7397b56229b5)))))
(br 83
(br 187
(pk 9 31 0xbb99ba6544dd06b127fe17f4cb9edc34b77f03763220cee929fccbd7c22d8968649946e581cdc32df14cfe7b3ebfad506c1c692f588fc4d3b47b833627f54abe8d128fced3d6172199713e2610ed07ffb6114c891e762b12e2277e13bfe0e49b8938bee9922fe85d2f3fcc9044c7ca130d88b43dcf6fe899970203244cb13cab564f26d47bce29a8ccb90c2a9f9044cac5ac4100b54361fc8ff87dfd32e14c9b09235f0c6eddd09b4d2b902b19e5a47fc04dacc67f02a3f79f88f920867c9a353f0af658f9637e26f35683f15b744c2725bfa7b7379cc258965c85e27f10914f6e66126e28338e0d0bb5e3544a8ae6174ddc521bcfbe2183fdd4fd22dff50cb831fb3da5e1af4c4e887c65cdd1cf1133577c9bc887c328a137b715ccd317f120b9ecef33cf3faff190b)
(br 202
(pk 9 33 0xc365d307419cb2ee658c78462987def28bb8c3d3fed3f6278de2b3683a94e542db129d6edf36f4c0be955fad464f8df441bb1c1ff321daf7f4dd3dbfad59f5857edf3187d960af4c99f92c82c8258b0ffb07faa733568d4b7f4f22c8ed1f132082c236d15a588fe7e9a2aaad4fc751f819ed9ee68f2af9f0746d1fa180c82f3a4467d62e6436a548fa306a645866dee86d61a9844dd63365da2a47f6e058cfeaa34db2de6181df8062c8fde76ab962b6bc19f2696c771ddf3545bc161b3e87e7f1f07c2c87dda021f90a6ee19bb639e3747fce0fb3c98abd53577c1b2187e1f6d10c7f26cf15b50579e2c9db3f2befdac151f9fdbf088ab32b0c4c43df09ff9873f3fdad33c099f6207f0cfe59b120b3877e0b659aa0a8fc9a6ee19cefd62df0f8eed417fd9902cd1a6ea2e6771bc5615bf9f90fb532875f9b723)
(br 192
(pk 8 26 0x1faa9b4fda668f2c4b2f78469ffe41609fa23f01aac234fd866ddb07eeef38732c9fb3b9560527c034d3bb69d7f9ccbd2cdd379b7ea00c143e13911367ef7fe5b64fe5f61a286fc89ae268ac8cda92f39868815fd32ec33e41f14dbedd4137450a699430bf05322ca4586411d7cedf07e3c9f3eb27a4fd130d0d339b883d646031d165cdea29a49eccba66777bc6f3cbfb27c8767c0db2e06433a9f59ddef374da0b4888c9fe7a660ef9c9f9bd3758bd4ac05a6904f2f7805eaa44cf5e1f2ad918b7991cfc33be4f9525930ca69237d350c4fd17a8b84db152c9f4fc3f4dc6f39d113618acf665de72185c82c8e1c3ebb46c86d14f29d478ad3f3bd49562a5f774166a47e07f7e5bc03268addacb4698c3ead)
(pk 8 17 0xeeb122a49edea058792da1f9c5218b46dc327e049f4d05b3243497ae799e6f30e6e3da8a656188a29c914d1e63c534dc3f73ef3830af0f9529dd598c4d1f9ec4c9129a7e4332d4164c9ed4d19656619a94c4d568564d7d4dc460a6d499c7865dcca2b438592d87bcf3979cab7fb0cff9d490cd08a61b4393e0daf0b7df455f8b525b28d619847e9f86d631e6505d88cfbb4f58b226729543ed62479e16408394d1558a7e3e44be7923196be350083a11aa1f0cb63280b559bd1))))
(br 222
(pk 0 0 0x0)
(br 90
(br 171
(pk 8 22 0xda1f5d52aa464d7b9712b51af351f81236bc857df18af3694c0a63fd9793cdb553644a3f32f461b0a6e3351f7fd076dcfe3e2176c75fe71f37c15b2a3012b43f0d90a14cd407ced90d9b4bb792b5f76246a6eefa96d518218c7ed42f35e797d90a1f80b9fd9253cbed9181553b975daa5e4faa8fba379c35fe76b86e3d0d4196bbea3015fba9b23a7912ea804a671b2e1b1e47ce3aa8e36a1b0fa141ee3f0125e315a86c3ffe71d559c1f0fcd7ab4391fb55fd4f735d550db6c677912d187c6d3554bc9edb2e86dbe0fc7eec6bd5a65ec48851f87d6e792146d556abec19bf508b4e5baf27a96a30d80b2354b6cba6eefb563dfc80847fb29bcf5f75dac5af3b7cc52fde46be4f0fb1f9ae7972f639fc3602db2e87c6bdaadb0f9e5bec8ec4d1)
(pk 9 29 0x19d6292c25b6c2e2b2eb886714f7c14fe6f99f1f77602a337c9b230e86aed429af49626a275718a6a3d93646c056caed626bdf8fb214b1d5bb4ce609f53a771cf1898ce535f9fcf63e1cf19af54bfad92effdcc3dd86023f0b4badd51718757e6aed9f43b44dc60344eebf3f8971084b7b5c6db1694c7cf66e8b4febf015893ef32c489b0cf583f24fa7683e534f4d793fb20161425bfabf3da6ebb73015898ce6d7549f47e2f251a989fc66278ef3793d25913ceabb58b0d5f35ced01ff182ffa7e7fbe9287ed05e737f7405db1f5757ed56708213d571675f875b43614ce3850bc73767d6ac2585d259ec047e5e25374142516dc77f4d7ac4c90960aa0e197ed698667ca16f9edfefe9336c25a487d44d6f1b230be983fafdf6e5bce2b7b562157f8de174dc4fc7c2b44ffe3bb354cc6b253ab4c2c0fc4f64fb52c8275169fd420b710119f4fc7f44f03f7f55bd24041629c29ec7cadefa495ff32c4149fae83fbaad))
(br 94
(br 230
(pk 9 25 0xb12dd7c7bbfa927b4cc86bb25f67168c6073cafc28ca4d35ec499e2a010df12c6fc32fce1b1ad7f2242897154a1af7da3f986b47cfcc2dd47a1c0f48d18f6428845546518969f92a48b4dd0261f326255854898c926b7128df987995fbb06dfd3f51f180338f99d449f4697d893ec33ec0afe986bbe37e4799219c43dc984da9c42ae4a21332b1cf3f20bcfe994cdea436af89dc17ab42b48c28424d53927992865cd4e0d3f2a37513545a82f10be7b250603c14080c4f93648cb74596799e4c8697b4e6e04603e8f3d1e5db3bfa03152be216ac0d1f22492649e619a9cfca67c65de1bfec89f3ad066a0aad7854d907bfa357b1ff0c12f74533759721b5409b91649a0213cf3299a6e19b11a83710b29f3cf2237ca1a4f0fecbc2219478f5b2e6bcd45321925629afe9ed33619d6550ff9e13489281b3c54f6b197946dd32eb135e84f354bc0f43934cf1525bbdb)
(br 206
(pk 9 27 0x19e5b898fa07f201358b124d27ac5fde79cb72c30aec5250224dcd62dc239a17c7f10c9f0d0cfa7b8b4fe307a67b0de232c4eed6f3818df79ecb7102bceb16a4ddf924f32ec256ccc33f85f2de1402943ed0cd783c8513bf2c5cf9f546a29f81e590432b4f79e9f99f46e64dc86b7327d6592eb126e94c697d76b617d0a76b0d67d72efca8d371f46e4403dc5f47d03ec4bfa9d2249e9f9c9e77f13e333d625022f145bd862b7f53a6782f9c9e052a74293393184c05fcfe27e57e05fa3196a9d2469ee2de12c975dad28fca4f10a15622b32d37306a13c60f403cc5325304fa36158984ccb3046c937e9ee97dc7221915a6667a445932aed6679585d6e041b4cf8b8cbbc37f02f9b8c83f649bb89c457b0f1b76c4642b3ee7bc531bfa5f968727d7dc83dccf05f71bf97f221c992647aa9c0bf86712170bfa717f48a559990a71d89ecd7aec0d44b13291150fbc5b611)
(pk 8 27 0xadcb15269985ceae32684f8abe920d79ec378a12cfb338849b84fa19e619b13cee7762696897934a3f8319e5f3b2f385c082b71995b87bac404017f169af067181f3017e5e57c9aebba366c7910234dd0abf75ae2166a77d864542e71979a984142cba90f5a667cbd288f7d9379c71417152513db19e9b8adf6214cb9789588152f383de699bce17955b4ad263898a62c8bce27e4ca6ee63b5aed67d35c0d62bb1977ecfa325e658fb24bfad3db1b731ac917d0fad72c9f9e7cdb36d3e854c70533db62b0b92a5ed36d3f2d4fb8f2650a2b73e56f9c172987fdb14c5a4d491fdf57e4b773f)))
(br 114
(pk 7 16 0xdf490539096637302aa9ccf90c67fdf0084045dd44099d936cfe213906199f9559249d31b6ce8ad465db8ee3ed46fec950f79b8805c8efb6d58d95f25c426a008da4d09eb7f6df5bb6f089bbfea8a3e64bb8dc46b3ab7c566ab72673bf)
(pk 9 25 0x86072ad658ed7d1d1b72e429f7657fba0798486d58ad55165b2bf7105db9cd621d3584c36ea0d7aab7844d751061b14a0bbf3770ce59e1b15bcce24cdd7f364f902ccb022c6fccf4921a3d84da85671f2165ae1bb72edbb4b4504d1487b626e06773f2453ef9ec8cfb560b79c0ac2617531b516e6aa32b4e443c2634eaff75aa4a2d4222b5f4fe3e416db7135f8c4aa9c173f0068aea6d61bfa30a282ecb98cdb016d7f525ba43cf2ddbbb26a99fbaed28cd4db3f1dc26b75fd1945a3698585fc74d52e8c6d066ebb42e2b4dca33251cf354d6129fd1e8a228bc534de665fcbc9f21bcf7641007ba90d37cf79c2e6abf2622f300b64740232fb232e5a67a1b08560b6cea9ab7e1d00931164a6e219aed89feaf9c6d83c4a22b1afc1624616b93069b5b64fe6c814936c96cf9b3b7a6e10d1476a73540b45dd2fcd9423b667c33edc62d4edd452084d4ad315a6e65d8464827e73d62d74be2990df59c0edba15769ee97de775abf03d442f4fcc2a3734dc0db467df63dad4e57ec2f3928c16b8b5b69213d31acfc862985ebbe3df))))))))
(br 179
(pk 0 0 0x0)
(br 97
(br 209
(br 155
(pk 9 30 0x2f0582f02ccec323c1a1dea4ffc4d152c178e985ebd72ed23376474633bb88f61a25621db6fb995ea2b9ba8a684d9ba094547e72eccfba323068715bde6bd370e8d6f3b7482cb81515a6b51842bebc5e5902a4d2b35a999af1acab56c8a0b0356a5e164d79042aebab6bb0b22f1cd136a5e6e832699074a3241d6a77158b273979283a0c1deb9255a2b44beecca3bea731c99c235e6ffa9abaedb0a8b29a5e99ca29a327b5a926744aeebbc68726aed4b73e99a3cce77158e4ad9bb7c4b91a3d28aadef1d12a8cadeb945040fe8bde55b55e4a220cddb456ee80c87a2e3f39ba163c9dd45ea65d851e5915a0ed16eb5e2b5465132e872ca6ec315bafe24727b5356a22c9bfcd3aebc2cb50b2ee8f1070cadb7548d3a3f0b2e3569c6720c1fb9b230ab5644cbec56b8c5abb3187eeba492bd50e6738a2b0316c917b5864a191191459158590316e3c2db5116495a4bd3e6732e39871c8aeec9d491ab916e47448f4d75)
(br 135
(pk 7 15 0x39b6cdb1b6db9abc941c787b875c4066da11ffae9212833af42db2ac59351347a7cf681cbc4cded096fb0a81a1e4a8d01b6c563343a6508f765a1789dd0aa88184eb6a592b7ca3e292db5fb45)
(pk 9 24 0x35a19b8ca4d0778cce643216f192a1fc4836bd59f0250fed627c679b9af4aa298545f44718bcd7fbc67ebb8e651589f2eb8d35331437ea55750b62990e8c6e8bc0dcb8d66d6b71f2793187e268f7e627c29c4f838f13706f6a662d6d8ad1e650a95641165970829a50c7991f67535a02677b42a734f9f5b523c2d6778ad59c5354b7f4d5b519fda1538d289a044b3328c9a0c4d65ca30bcc84d6bcd142112940c56e347acfbfae72fbb09684594889a1c8250b532a5efdadd6d3097f6b3ac17959d49be9927da6b405424dc67a98ce029a15519dcfe01479745e75c3e2b920b22fbb9ee5d9f5cbc712662be35342b409e2e8a8460fcdb2f519de7b9560c7b4d525c49a75a983aa32adb6eb830bc1b772874d2aa5fc605967038f16a452aa5e771d6caf0690475930acee1f99d343ddc57602643bb387c363fb577625036337f642a3ba693343ce322f2266ebb64e87d429287938ce4a261b70d3fb56138349dd134db7bc6f54e454b37cc82ad407ba014a037f784591324bfaea2b9)))
(br 202
(br 155
(pk 9 30 0x37c9f3ca4b61737b429c233aa1db68f0dc1bce414fc3f3685e1b15523c2d831d14e32aac1f439f216f54fd6ce16ddd462ad222f0b6f6a8d0f3f05fb656db417bce6d3aa0d11b544ee6db38dad66e6a9ccfa3f6bc19e3e8846160e4750ec8db66be883b766d7a9a964a2999c53c86cd7a55164f6b33bc4b54eae308d372b019af5c54a84ba4a058d812081641569221fb53dfc60154cbe1667e32c960f86c714092ee5d4b7a97441ed1497460fd44ac0be662b3508e6e7187ef593f719c683d15b381f83db124b2e5ccaa59a9d4cb904e65b6d0ee82e3d51a974419bf5d34399989c73222b534976d9d4915d427b5441167742dfcc32a6a46888f914962a489a83133878596589c7506ad8086e5d54db81d2cb235892755602913987a245aef945336bcf6bfcce9981994df055d581b2e28b92d85a2585bf983f6bc65c578c723ba0e199)
(br 135
(pk 8 20 0x6acd375dba33ed90ded874276ac82f3925fe6e0e8b744635aca1e667ebb986c8f1f34e7bab784b1692e7379c97699d425d08acebdf8dad575cd43ebf6712e9d1f8c61f99d7eebed991fee6338f9975d243f0aab4e6165350e92671bd37bb0eb0a9f586c3ea175cee50ad6af3afcb9e4ad8e93ee1a1ee0ceb81a50af4be672b4d486bfa10356cfa2b6123218fdbf527f3653e6ca50c6b58d81f83ebf1)
(br 151
(pk 8 22 0x4dc7f44badd3a81b06ab52c7c8369ba963e5aafdadb4822bc2f2b13f1e32e7bd2abebdb03b467e07e9a178f89a03911f29203435b60edba7e6f7305e06c5edb1f87c096e4deb835a434d78a65def79c4deb6751f9ece32d2c74f8cbc78e4fbd773062c905e25a8d6b89d70201e671153571b6cea4a971f5453715bd5c68f0a8f5935e792756ebfc94d42c2af9809e4d7b7cd53579c3e039186bd6b15a6807fa26b90080446b4866a5a390165c654df8c02ea375971d535cc1937eb99)
(pk 9 28 0x1da9126854d795bfe9feab3282bc6c4f479eb061230f4916a0cd78f24c9109b579cdc35ade99044379c6be45d4adf13affb59abfda11affecdd2c4a69f20b2b6a10d975be71db9e4e3f3ed8d791ae61b0fc7cb551e0dfd9dd2937921220c977dfd81142b5ab60256032ada69ad0f354c5ac7b82db6f127515974c65a4fc053ad675b64a12b319a8e9ddb62b5b7cf8adeb8b59c230544ebf87daa1f87f771687eafc22630b644e32d6ca7159bbfdb2c1f93670565508ccaa6063478b2cbad6ad92898a8a1d31e25c6cb9d4c802214e119dc771ee29a1d9db789eb12698ae481d2b022d9ab38a5488ba04ebb75460d996dec92754d96a1ad568545667491f00f433b2eb8d77475e9b8d1e3f009d6ce0d634d23c14efeb543f07ccf9af07e3591db38fae4f76d0fae85c61f9af1d4d2b6ee2b0f712a4b0203ecb267229ac224d78adc404ab7834c95b118b41b909a38c7c5947ac4a4b2896acca1cd6bda9219024351720f8cb737895156f05a7425808b4fe6645b6bf6eb549f36b4f230579ad32996714d45c43f6fac9f09603d70f9af0dab6e3bf6b6e89a3caf33854790133994c805ec25bfa876d806485ae84b44350f123cad34e677060b0adb607c62f1d70297))))
(br 187
(pk 8 23 0x36d2f7265fd512e98c324da14916a1c2605c5626dccc6d0663c53411bdc49f22ac70c9795a927b5f95825f874504e456ab28dd8184d1a9ae5e3935e0dcc0686f3a7e6d16b2b7820d6856bdf06d046a97b8aac9799735b10041b8ac4af496034da31343ff197a84053715fed607e5ac1b9b8e770a8dea31ad629f146c4563f67b2181aee3cbf1e6c4c6dd454a3526e2b5347256f79dcd47432ea379e49f1ad4527b85bff1debe8f5f83284b49b9c758b6e86eca2759f81da158f391284a128cbc86061f38a68539424cee13324f7db72b1215d30bf4db10b)
(pk 9 25 0x12b7dab8a6e1fa120d344bed60d0e0f9b4ad2a94488a32aa8563a75f0c86e393e6d438a87342f6931347b80d24c6c27588b22d58a7b64889456e576870226bdb3f23c732235bda876d8082b875f135862283257700dab56630a9af4bcdaf395a8f457622288f11e5ba21d4fc86fdac9771e4b113df94552cd52a1c2b56b6c1f229a9ddd77b5cd44993f2b6c36539ed456dabcca736b42beb71e024ba6606b132114ee0cad194dc8787a50f325c331ee385d0744438321d36ec4d26e3747b8e776a8ca1cde194393655134f21d3bac4bb3306c98ad3b84b579d7352b464ac3794287a8a5d1583be706d0c33464b91a302a6576650ac450e8cb237bcca7d68f062ed13ca7e25fce1f90c72ada31accc7797b4d5635e1ae6e82519e43aa216c55c1e9c571357bd4b0ed1b0bc4d885389bfa2b2ac6b79c64ca199b9455ad30b))))
(br 166
(pk 0 0 0x0)
(br 202
(br 90
(br 171
(br 151
(pk 8 30 0x189fc672d52aa2f33a1c9b95b7c3e97c2a63509b5376a508fab2e6155fa17bdea59b3550950f7ddd4ceda8707e2bb135eaf0d4af14cd7b6f1ff5c3a8ae4b0ad5526ef7b53567b8572f9ed625670dfb7abc62f5cb18735e4e0d06d9b938fee203546871f09dabaeed6d8335b7186daa6bd626d555d7b72dc366cb75aae9372eb89fc7f1fb6d0e71d18542f5fb55be6bcda867912b8daa7f5182a9b8af378f83bbe35eb9af3cf9c078e47ef3bae4dffa14e6bcdd6a1bdfd3ca8d371f1ac3d8919cd79341fe326eea51f5d0e6e25f743dfd3fa3ea35fae6d41eea15ac3ebf3bf22a07f3717993c6d75c081d3ffded5cb84f370af750ebf35e35a30746c05bed51a8fa96798222fdd77d109fd42790152de7555ba5d6a86db6df8f40ed88c963e715eea9b97e940429ef86cf25d36d1)
(br 173
(pk 4 9 0x7187dd735ea31bdb6e2b138d1)
(br 239
(pk 6 21 0x249fdc4565f92a6e18b4ce7b355651e1572ef79fcdaa135ea98ee6f43abcf3cdc63b5863e61b9db9cffa02389fc064b9)
(br 240
(pk 7 21 0x75c3573f556daf752c2df5cfee60207a796de6cae86ff394bdd0ad752ac4cb8af4d7f5aa5f1adb80d5fec809af513cbce7f95b5f913f8b9ac5a61ee023f1d1d72278efeb05b80d923aadb56e6437f765fadcf8b5e710e8db602360f7d5)
(br 249
(pk 7 18 0x4ea3c5869a7b59c57f4751199709ccb8db03d32ece11b514b54cd7a8b74cbf1fb44960cdcf63fd844b9fe3323eb285bbc679e6023538c57bfdf751b3994649bb8d0f52d7ea8c2a32f5b6a49a23bf901fff87dc35b79af3299619fc94e36ed08b4056b)
(br 258
(pk 6 17 0x4f37511f0fcd7bde3a2983e647137f3ea9b54fca17ae75dfd074538adef15f3752da83af2db07e0403d43)
(br 267
(pk 8 24 0x3c8cbb4f665c5639ad8de6bd440f4ad9ed258667c3ba68c99773f623fa516e5b09a756e9f5abee3578af1f1d6a252d3afccebb68af0c9ff624e3047cf7db8ac739b8ad535b1687b84fc5fd3fb6cbaeb8d96e6d8fa1d627921ea9d702215c43ed549adb8ce4422d57cffe656dfc3dc047e75c3f5090b5b39fe2e358867c07a272e9b5be1b9b8a103d75f54a16a134747cf3ed895c7fb6241f1dc3fc6494a2bdb4ad10bc67f0fb9f1f9cc0937eb9ccf665c6403ddb15b5c09e36ca632e65b9dcc52eb6f513a942530de6a4aed010ded7963fbcb6fc9e4628de7d614ea5bae56bceaf854d7afd73eb71aa3fdea279011d41e9c651fc8ad1bce5d4eea5bda2699c5ac39bb9937b11d604dc495feb)
(br 250
(pk 6 13 0xaf3dbfa6586b11f6abae6ea515eda75cdafecdc0c9bdd71d0b7370dfcf8fc0fe4b07f712564281)
(br 261
(pk 8 23 0x7fb883aadafd57c2a8f3503d1a8e99cd78ac1b772b76ed50cb88fca5b6b6fff37ffaaf0c867ffd2456e45a7f9aa6e14e7732e26802264ff2de300f47b8ada1486795b81eed9fe1502719ef3fe6e6bd5ed575cff1fabe5196b9f01b117e7f10c9d25be3a6fd89550e90f5aa960ef9cad5bee809e7987b257700f494fe93c6569ad2e24624f26d6a8ed25eb8947e5fff476b8dc87acdd4332edf2706edd522bdb4e3bddaa2d75c3f7f58a3ac0e04f)
(br 51
(pk 6 17 0x186354a0235e63ab3a3cf69b9626414ee2322d3907e3bc6768eb928d50c0f76ce0ff9f553abe4ebf07b8fdbe01eeabaea58dbb66f96ac41b020f09bfffd)
(pk 9 31 0x755e6d3515a4b7f5d70fcf69babe6751a3dc6769c46ccb8e85607d080fe7c2db6b541deb83a2b75d376a19f0ebae2b32256bcdffeff9be1823a711fb8c366d75c718e80fe7c2df5e4b06d42d78add0eeff8affe8918564a19e3bf3da10c758275137fd533ba88ca149f47944b650ad62bc300f47b8e7c3e7b54b54f2b73686c0f76c1f24abcb4ff388fc0849dd5f90a3f1d6a9b5cf9a809e7989ba5517bc05aadb6f85b1f191af1afa2f7a3cdaaf137aee7c14edb6b622b5c60ddf3d6c1f4dc9d5e792b4860799cd7ff83f6e6d891886947588553a5f31848cd57e3f15ffd007a26d6c67d5ea30918a6435135e2bd9c943f7f5c95b2d012fcd54203cc2c49ce23f5ba14d795aafc315eda19f0081e83ace325d5bf5c3242abd6e511f1fdfe38ffe14dd4345a54d6c3ea9a6393bfadb2ebae02374a70949c6a376852585544f26bce26f7f52f95a1bedc7764ba71bf369b2046c809e4c695ba5da300f75492299a974edeb807bb628da9b77c2b15e3a3e5b895fc3f012eafc03d1f3dbfadb3ae3b7652faddaa491f0fd4632e6256bdfd01ff128b4043fbfa706e04f)))))))))))
(br 151
(pk 8 20 0x8f54882a29a7f35e35fc71fda8acad813af350b288a89a6f51415541f4d1347e3cb189a53731bcadabd525481ff0d25c2c6f7f06c3f0f8dfc66c89a3b7e2f1c64d1f43d319a92ee6055fc9d525d7689a027f35ef395e0beb8e332e3bce9219bf1bdcb438acce020b208a6ea289da820b1bcea92dc6726afff141f1b43e7f35edb5b90ceaf3abc056241f0b00b515ec7ba016fa5)
(br 140
(pk 5 18 0x357374fc16079b4d7898ac6f3fb6d44360dee9290d7ed3)
(br 141
(pk 4 6 0x2f714dd3f56a6b9f35)
(br 173
(pk 7 24 0xd575c986c9aa66fa0bda1bee87e1f09609f3feb96137b4e9865a2bc54fe1ee19c984b722d67f59f1fb72ccaf68b4ac26f5972dcf0cf673240fc3adbd334d1587cba04c3db30d27895b28d350e2b319af1da0fd6e887f6239e3)
(pk 9 31 0x284c31b3f9c9907f4d3315a950e192b78c1f7f989e37bda9b996e87d5a9ae58dee3abeb67747942ce5d5f9fcadf12fdc14a56c9b86022147c995b13df07c1f27a613464ca675683e32e5fd0cf3698984f0d6e588fc041fa5d90cac5c67214e19f5193255bb51d06419f723f44fa30ccb5518de024ab12b048c1f33e588db9bde9225d29a8ac1dd30cfe19b702783f12b0db563aa6194b6d79ea671a6ed59dcdfa22b251bdcd24d5da26809b4d789b7db619f619a8a74619f7bcda6bf9f698ba1fcdcc3a9f5c82699ff446a6546379c62b653cdc651378ab44d15b54d78460ef5c9bf320a1ceae3246bc66a61bc37b60ad1d4d54dcb19024dceee36d975be26b56a9b4ffeb89a94563eba362589469a26b53db0e627b289a944d263b995cb516ea1dc69226b9a99ef378dd134d54c57f31bde72b4cae59d5c7370670ccba60a9333204b6137b1d7353fbb494044326a2132983fade3907e4cfe327d0165cf615e9ae3478a66d51627b97cc326bdb6d3b122c4ce18d34965cda7b7fac56ee6a22b4a7fac6a4d416703d))))))
(br 140
(pk 7 31 0x1460d651bda1b846079568f1d3fdddcec4e42a65e77bc6f0fb9720bcea13c8546b3292e21be47d34a19f83f67cfe4a3e9976373670cb5e47c381f32f3bd53752d94494d431974c7f2b18d523fee9350a37a6ee6436a39ecd11cb3d2265d453f3da48b5fe4a43db1cd3a92d4cb9ca7e6bcfef38de4a07a8ef867557e6d)
(br 63
(pk 8 32 0x1d754d3a65c970f76db88eba691f53c33996b3dcb048d464172d331bd84487bac74ebf3ba26d53577c79d907dbe2cd89af21e784cb4f60fffa733187cf69a0db68744f756eb3e6a71562078b43f0fb6d625fd56f715f98d454386eb8fec26ee1a5cc9ba167115b630e153c4fc30e89a6eeb82d227f339ed8494ac65cf637abe4a872692e2b508107e1f28708977c321fee83e370cf5c33fd43b907cfeab4531c8fcc3e207cc8dc65913f859bf2fd28530b37e7f2b4166771927bd3)
(br 52
(br 206
(pk 8 29 0x27c33b43844ca5db82cee7f1f3d6304c3bacba113f3b267a19af14ce08a6846895f034f6a91f9356b14d15a1da61533bfd463e372c799cb134785659853183e9d33c1a1552e64307dfc1629b5152269dc6dc1dd219eb367da6301a97d0a33c7d829fa1135efa079fe1f7fec486027261cf0f80c9465f3c97e20af31ff0a734d61159a87bb4dfd393fb0c3eaf1ec2c7e064ad83a1578cfaa41f07cca7e6bf3c53512ac940fdf06d9e76abe1ee635086e7f2ac16298940f5cb77f83fe6261fbf)
(pk 9 27 0xa586e0b0103723eb3782c5914c4da992e35c3376c47c27fc8a9d2db445f56c29557fb4e110da3fcb9bbb614c4fbe61dfbae75c1e2b4dd0dbae4fb21ade7032b553430181ec26ef33fb88090d7ec30f9cbb91f877c30df9efcbdea582b63e246d0eb47f3709d94ee10bead35e431ade71dcde2cee859558558b264cb8550ee2a24d7b553c30b28703717bde758b1a7e374cf8900d62555945090bf375fa35bceade0bdd14da8659b9af4382b531bc7bc1b507ca6f38d6c406f60b164ab4fcad7510f49f579ed84d6b3c9b895dcab35a72b5a7e568959545cb35e3782a8f2c9869701beb05e98a9a68e66e6af3a1d467f37f97eb96c563973a939af51b88653a935860c162c9463f5f9fcc859633743f3fafea61cb2e05fd07ef60cd57fc1cbda8f4f6437e4ea67217c65066bc9faabdeab4fc08d0d164d7935554fd5a6e815327b6539580f8901ee0dc290be559b3cbee8d61bc549bd0bde56a7fcc72fba789164cfe5cca7e0bb1155cf1ff9bdea5b86bfa4a873d8a6734d356c4052e0a6ea07d7c4f))
(br 41
(pk 9 25 0x1f84e7f83eb83f9e75dc923429f8d7993f378db72c350b98def78d953478de4b8a665d0e7d7e733dcce5d703cd786d9c7726905c55a1b535cb9e4d7d88794d1accfd3588de298655af796454c7e35b9752c1baa9a6da865883f852c5daa901a631f46ecf5b9ca881ff9fcd4e562a17c3dd596143d03c31ffbed69b816fb08b82262d637c939ab1b9ab92876998767c6f91380a5f65c725bc0b1f9fc67b5630ca84167f61492b34c98a63e2b27c29942aff509af14d4487ad4fe261efccc301f37bc5332f7e194dce4d7a1c532689dc1eb8ee6aeb8de2de7f25489d729899566bc864bf45d6aa50a07ef8eb54a2191515aa2bf7f9a89b7cff1e61e9987aa29865d3a9a49ba2c9aaa67f491314f99ec58b2cdcc3eb90cd34ccdbc375c94a1e6568eee7371bf87c4ea36f0e49fea3b12c408970b4d1d5333b9bc7fd8aa70e1bcea2468c91774799475b6736d0de5332e1bd5e87033b7feac9cb9d4c0fc94e6c561a0f5a8d43feb9532a6ee196db557dcc879e3caaa57a1d4744b16bc32652b4d46aeaab065b)
(br 206
(pk 9 25 0x71c3d335a4ea4d889bed34e3c698f9fd9c1612e9a04e3be26b0da9dc261f0580b56b13ba3c23cf2c4ef84f605bd67c6d5a58eacf66ae749177158cbb1865ddda9b20f3f991347f33cc5686ffe921f91183bafe87e6bc4d4ac2268cb08112e1937588eed799ba4ac202ce55836430ac7e630cb5cf30bd68804af07f0cfeff2ad4597162361fa4b759f1e3b427857b23dbe4287ee1bfe588fb0cab3773ca17f07fc463035b0639831370efc911be49b8cf623e61d9f375af1341ead15a866ea53f83e563ea6e3786ea22b1f83f851fda9dce2519b809a90d1eb1cf2c79afc4ddf1372b6d76405842b3e8fc6b0a61e08069bc43df79cc2a1717fac59721513cd78e265dfdfedf0fde758b0a1489ee0939cced6fd13fefc1b922e1a9ae22d25f023eb3b0b0c56e78f8337409c7d97010fff20b7125c5b7316b851bafe216ac7f26022d01a6943cca1720fd6489ed44d39c8a7ea22c8540f35edfb1036e4590b3cd9e878976a164acddc35fb7d3f43266165940c56eb4852d61c79933e0947e15fa022021bcdd344de7518c89d324ddf14d6fd7)
(pk 7 18 0x1ae18593b8d9d542caadef12e5cb1ca72c6c723f4c167f325ff5c8f4309f6507fda9b8599995e7734da933023cd894b7537fae13e5c169a6982a869b4ee6f2a654f0e1c2569b509fae35dd2a7cb87e52db452daa19537907e89372b4f3462b6da6bcca154c77d35583)))))))
(pk 9 28 0x1b3ba5dbf993dbfa924d1ff4c2f2b4ad9772577c6653b8d699bfa6a978c9d5c829c969bb49386492b586fe9ec258b59c7d68f3385b62eb1f1dd624d1bd442ab97168d69fb7d2fe624f1df82f1553a8fd11bda6e64f90f54390d7d6e8cc9dc5b438a31e9f8bc64f4bc5637b685319020d7990d34fee21f1581406a67116848dfd619fc05334bccea9b4ce47e1d6b6db0b78ce6fefe95b413ac7f720dc082fa9b4cada6f87d7399c553396dab7bc53b83fd58dbbadf4d2a7c77f52f19c3f24dfb2e51e18dd5fb2ec32d2fdec2b7f3757fa6c8c9799eed285665c15b3991bc94e5a697924569a5096c92c375b561ab4dc5346456052e87f536d89a49670275cad0fb7d4637aa684f4bc651eea43d7b39f1b23263a83ad7aec568790d09bf5ff2774f9d7f7937a5b6c9bf9dcb9764b465194c8f269bca31bd971c63a37bee6bc9f73091928b1e32c52b8997338fc06893751b650ca2feb99295b38c9774fe2d39d48aceae25d7f404746ce602aa89c86a22d0fea639735d85dcdd2ac4ee65c3f6998d86f6b88c87cbb7592d5f6d062ed9c053375cee653ac946b14dc7369af1bcd4ead32b5530b)))))))))
(br 167
(br 102
(br 166
(br 62
(pk 8 27 0x3bff09276ad0524c05ff3cc606c30557baa643db64cb76a259225213c1a56bd84e42249459b3129d452bb7fac465be47bd58f22b8b236d5b184e35d5bf85973f3a7b4d93423253ad2c0dab596652dfde0dead8f2dda8d5fc57178672323ea62b58f49ef01fa9fae472792bb3f7c1290b7db6b71fb9eaf099ab33b49e5fdab79a4c8ad17aa662aedc80527953291a92ffb6e8c531a55642ab5ef49314fe379d62954dbe2761a8efc01edcce97cbb9e98a0c673c95c6f03bfb0371b0d3d315be53136a6d5806c329b56a9a507dac53fedba6efc438de6a4a0dab727bcfd1351f1)
(br 98
(pk 7 27 0x4ee47b06e343c429d1cab49bbb1c819493aeb168f6646d83ff0cbea847b3f4e70f2ae379b4d452b71fa042cadcda162b55e298027b496ad3c9ce97dfec2f9b472d705b6c524d43baf352bd186ae4f227149d60b7f15a4c734eaccaa6851fc7bbdadb28cb485ff509ce3f4170b2bc993a1332475b9fd1602213ea85b68539f0c73be599ce267bcf)
(br 50
(pk 9 26 0xf61306bb1f8956910dc4e16bd8374112cab52f8f62e1da4404f76630f8a4830182c593536aa6f789cf70ec8c7107be2571a3095b459411357bcfee8d67dc8a1c367a49c44ca4a17b64672fe2ac4d721495f49f5536300ab3dbb8e609f546d2269908d3f39d36dfe29149298eaa30ada3927a833f85e653384d5c9e95d56031726687b2c55b1927de0d68685e6516caee3addef438549541b236fe90d65786b56bd4d3ef598a70e41c28d5fdc3f5a6dd2fa15b40195aae87bdea30da778b237d16e85e256a44a7cb9653d54cda8f35323fb8b4e7059be5ef250dae41655b3dcd6cdb7b0cb31d45956e783bcf570ed9f423ab6cc1353ea847f7d4ea8780e6eddb7acca2553e22b4b33b5784c97eddfc261bd5a9e9380d1fbe30dfd56d628714982fec26c2abacf8a7e533fa2939d767f1da3d24339e7b598fe4c4e2f4b)
(pk 9 27 0x60defa788b58672d5679abeb6e034035e472ed1c90fe27b01ad716f16eafbe01b3f1fca16feacbdc5c9cd5b30b4eb67b236f8b3c105b57646bdcdf98eb36a00d05dff563705b65b2301a769ced875b74f4f21b95c52b321e7e531ab3da9931c6588f7ba4bde5ffa86e87db97e4e25b33ca2c0157478afa5ae6d9677ec339131485b2614f7d4c248aaaead17e2aaa6a5389db6725915a59dfb6c4cb38f0b9d622e14ecbfdf1d6dbe2a9cf727eb76f8234d9f5669ff129986712967a4bfa0d03728dc8ec0fde871bcc5646a59aeb72cfd447b913646b76d2461e80f8946529d4742ad54ca12c99e0a615fe75a6ced569ab2b525c9c55e4fe445bc724203b338d1ab922e22e19f8805fed5a499c3710a8d34a67f1b0ad4d7f53abb39d367f1dbfc792b4527bc6ebddfd4daa6e4298aead3144298e913fdbb2363))))
(br 186
(br 62
(pk 8 21 0x439315e56a679e0fc57d25555a0de3fbb751adef15b552bcfebb878ce198f497907eaaa69a51f531fae443f4aa6cf71c9a73e1834b93b3dab42a57bd49aa9d98f543dc95b46056aa0fc6fb1dbab36a0bf6f273a2f29ea6d59a8b179879c9ea586d6390fb7e23fc87b7056b2d5bfa16b319d28ec65867b496e95a531c8cfeaa171c27530df9e3f4378ce919736bb012edfe9b4dc678953a328d6ed42902d34a6b32b6444d087fc0b3ddd9c4c8f386a300d995ad37e3d91f639a9a49b245bc5694cb7f5263d4d36c3bd)
(br 230
(pk 9 25 0x7f1ca63ee8e58d0fe76983acbdc89b4c7f5326398d91b757a32cb0c75314e0223ca6931df60c18b59d4c73c12718cdd31cc718e3db77e28d31d0f13ac7a9b6d1fd78febfb74890f51cfc12c7b6cc687d4da84e878f74b56833c4f60ff3c03d72695699e2d017f4e70b499cafc4e5694c28769b23decdd87a849b26428240644036648acd5abd09efe482185508d6bd34dfd228f485f795be7c9a6ad129b89b4636934c37f2b649255e428fc6e4dab67f5e947c57e47bd9d776696791ee4ff9b8da64f2910cabb884cc348b8af5593acc7a55a297a4d78d461fc4c8ea105af4cacc246972a998d42bf497b4162f0ca8c079fb8c2f58b237b525fe8705e4ebf55e0167af463e37639d669795dc40ecf5db29d330bc12f606f1e489cc287ed26a9b8f35351a6eac9b2deedfd52cae32711fbcedd0dcddbd1ec853f2ce48ed8653)
(pk 9 29 0x1357661ab1cad14dc553a167ea99a94bb7319c8e4ad7ab2368952f743f15321e6d3b715b9e7324d7eb5d8330f7b5fad7baa63ab1a15ca8c71f510d7f0fd24335351bcd29ca59cab4f558ece2dc7686afca9bd886ddb49390a429c156986d2ccebb54e630fe7e47a8c358e61ef6a9c278531b8a7ed43e4a53b529cf73495a4d5d8d956ad395db4baf2695ec8c6f7aafd8d69b8bb6180bfd91a6ebf6fc6b05596ccb4ab6c702f84e7b0c72d6b17fb3c767242abdb43ddfaa635b18db0f1b51ed42b5e67e1e47956a6ef7aa7639ad4e2b7887514b755a579bb63bde27375fd3733db4c3a138e984f663615bbb465f96fc4c6b15db0dfe530fdf63de7bd46b328de46479569d46c799f8f3538d69bbecd4c340dc625ad2ca5af90fc6329bcf2204d155e73f8c664fac8c6b8bf3f77c826647e42ab48be1b5bbbe48bead0fdf623ccbbe49fab536bf599ecfd8da42956af2927e8fe399e8f39bb1368cd2535710f21aadbd)))
(br 194
(br 119
(pk 8 24 0x57009bdeaf692bc1a6549438ac47d4d2f15b3f2e1c463f525362b719b4434de2b5ed372897bc8ea9e915da9556910f53632bbfa3a9488ed4472721a0c554792bd0e97cfdd7abaa62f07e71633283808d1de274a1e37bde0714b57460da3dea6a9f8f5368348b3caf191af185ee1ac64fcde31a63d1a4dd811e954dfc7f0467f7b464876a3abc88f2fa9817836789bdae323ac748d5b52933d36471314bfded3d867496c7f1897b4aead1ec12dfc1c56c55bd8323b9612c65ed71b3eec5dabc940ab8deba55a476dce80cfddd0547bda80d5f491f5323e6e6aab4d2561bda4d5533232839a553a30b6afb3)
(pk 9 28 0x796187e4c7e80bfc26523db7528f77e0654ca654f8e6333dfe02da94afc6b8654e8c0c0be185b29478851a92daa53125d4cd47107298b6ce54d362fdf1bf86276e15ca6a3bb052130b43e4b2ac8e3f5c62b0fc0dfe272b79e6ebda3f4852186c637efa2c06adcca1b4ebfce7e28f052ad96f3c45d6c12f77a148b66b885332bc12022981add9e6391053692d80afdc40d2247afc0ca547663fc040724477bd251932bc8ba9994eb13f460a2c5794b3857c5b8ac70c671781d770e0de4c2709bd804c6714ebc57acf1592253d238f1cfcf6b75660e43f1c2dfa93f8f0bccead15c6eafe140596c98a5be217f53a9b3ac04c9291f76060bfa86f0bbd562f780acc4c562933a1da9772467c33f94b1bbcb0ec333f378af0ef55655a3d55b7eadaaf2dc6b1d7ec6f21a92dd3f61bcab4fdc5ea63d121759829e38f1cfed0dea24d12512daf78a53c3cacdd6a496fb889c19228e15f8dd9862fd25dd18bf7b0dee3149d7c429b30bc0e3d991ee48fd48aeca63d8f79e015fc9488ec56ded229d5983f291fa092645c38063429e247ef82794f875315))
(br 110
(pk 7 25 0x93a46f714d8fd7f4f6c8cc55d8333934c69faa609a378bb554c2722d31ad998d6206c8deb1ee5c2901c3c8fa9937de5babc09c8b526a4d196e9edf92253166d5815db83d243f7da634dc6072386f3f61956fe9ed240ca647e4634836f8ca3e112685331d18b306daa9b534eed54f559cdcad)
(br 198
(pk 9 27 0xdf0685284bf7d63b2701dd90f13ad654cc8169a13afd5e79176fac87caad26913a890d81b977bca5bde724d6ada56b646bf47d792856e1abfad662cf41837f4b7be14de2ec5adec9a4e32d33733c26724e6f858fe764dc645a2943b236fdf94b138b84e1b1bc2759ee818ce7e85d8a5be992abcc78076603dd3a9e57f62353158cebcdd355ba4d6606477047d6e47bbf3746c47b12731b8d19ab42b4a48663da66afbac4c73f0e48458c72d546265549c7bbf3828539cfa7f6d80d31a1c4f8b23a9c5acde46bc85c7e036af1903a49fdc90b6647058e73c8f263b2dd7ef631dbf3d4f735df73ef63baf7bc851b6cf1bc2f9f9fd2faaadd5fc7819be0541b4a3df68713268c35c8e24a5f5e8502f8ffbab3196f63572ec625bf2cc6ede2f94ba30f6727f2ad9e1799e3cfa3edd7c90f6bb0b013a9fb15e6f5b8ac42becce0cbf37dfcc8fb628d7a3790c62967d4e6a9fa8d1ad55bafcfae23f57)
(br 190
(br 98
(pk 5 11 0x4fbe3fc79668555b4a8deccb3195347131b708bfb91fe7453)
(br 218
(pk 7 23 0x46b72747cb916b8833fb4e6c6fd1b9c3e7fa5bff946c52463cd585c87e92721ef65184e7b4ee9316499190fb795eeca30313be87afb68d34bb1960e140669cd90a767b59f71c2339c0e8f5d8fe4e1397723ab2680e295db8a75b660d1ec90f323a3323f99661a7d31487035c16d91c72c1429220d0fa98b72dd8a4de21b91c76075d816919faa653)
(br 230
(pk 8 22 0x1d5244ce7d2d598a6de5b36f673d99ed5b889a85be15292ee7e320a98dfcae2bc7853a651bda2659a54d245fd3da8cae21491d9c77cc371cfda6531088e78f917f5250f3da7e2614f7c2d278510ac11ec52393db059e268be44486424dbe1e8d1f8fe59af913270a47fd2d34295c9bbe39f687572264d01e980f8a8c7366df844cf39c8c7b4fca7539c4d37213c7a51e782a5651ef95626b321b5334a3c62b91db56a9a8c69e22631e78eae4e3fd81c15bb1f8fe752707e7ba118c07754d02db5a8f72d58c899355c39b7b3135535bb8e982aff05b8ce2e743b9f03ac4b7bb3facc429253248ef2313452298521633e78c9eb37598545633a8d3d1c812bb3ca25a6b34be214df496e4e0fdfe739a788ae531367c2c88e4fe5b94d8626cfdfd9)
(pk 8 19 0xc178f646647a6038534e6e39f122681bd5377501d982965b7da4649a7b7aab8525275b7c15cf398f23d448e7391ae8c2d85cead320f748f7c78c9cb4f9f05589e67695bb7dcf831efa34d23c1ccf39bb23c316ec522a0719156b707ec52d9355c03b1dbe63c8f647df7c1f8162d9566b1378c0fc2e1c0bdf1c55ddfbc50a47039769b39e44ed0a40e020b59aba8ca619e3f3b7109d18ffbeb336546e4b3bf4ae3d94c73919c4e4ae6347abf45385a9c3586b8233f))))
(br 230
(pk 8 30 0x9e82ac08857fa5ab2bc84659ee32add7b4a3d85196f62468f7d5c6b28fd426d1b56ac95ef68fd72d0bb78643f5ee3ca3c8ce307f477609beb244d9ea3d7ec29c7ebdac522f86ebb28fd51eca7aba842a3f79b7a890f69257ab2210dd669ac35bb7576df0bcacf18fd29922e586e277aa3def3a8fd43a15ed6737dea56490743c39f33e92dec55c67814684b3fa96675f9eeec0ed3064cdc66463f533a34e9d5a607f9eae72d3ace13b4c273f70cbff68f692277a83f49bb61a74ce14e3f58a2bb74199195cdc5f93946f602653f143ca33206f68a3dd0343def69b6f9b80b512479da1ef695ea5a6e06dbc661473e65c39ced2ea017b2cf2ad4217a6e3fb1c0fe8c7316627835f95e5753)
(pk 9 33 0x54c2a162aea9853c97a4230184656bc832afcf953178afc7029ec4c5139e4232b5ef2d85b39bb0adc607a67ae46070aead1479195e1526a14645718e0ac7a3d16e965981a3f42bab6a723c0e7f28943c2f790fca5b894c569ac3ca8dbee0a36a701ac8c37b232fd5cf91fc6dc7cb82dc7842379f5ab20747aaf28943cf22722fab5f7b1c14e29947cbb191e0dd0f289d22999fde6971b8e324d47e99c6eb3f2a6074393576e3996fda6e1bd464fdc46f4d135baf6014de489a2f15ace59c38e78d259ce7b05956ac8984f3c760350ae2ad05687484d5692a1d3f62806dc871ac64ca8f912cc7ef1c1bccbf9a76f0de3f0de4dd3162ad0621e8dba2d9493751fbc3794c8519134649d376de1fd4c99a8dba17b6f6dbdae581b234fc7611ac40e67698cbc8e5cf27f3db0be1f846db646f7ace8d8c9b8a591b7ce50e2998eed0d))))))))
(br 112
(br 166
(br 135
(pk 8 21 0x730c9bc37b3a4995530a6038a66f6a9b1a89c382eade72929b734d12b18646f7aaa633f3ef23c8bcddaa94b35d213574d3b78c80ad4cf26ee9b79bce3530ccf71358af6962f267afe5f09af2874624b9d2c18ed43b6b1169a8085ac68b1348b3794dba03b9c714d6e9ba6d3273d19ba37b90defe9d09808bc8b356d8b40a739ccff7e4b6e0151e79360cbf6e8941b3c4aa594d63e957)
(br 123
(pk 7 19 0xbb348de3243d02e712ff93a427397c6717947c62df9ec9448ce8f08c6f00e96d85383399241ab9aaa6d2378c81177b3b66d8ceac06a2417b9ce677c4731df15d943fea357884481cd4cec8cb4af4586e0693cda4e632eb7fb6c5c1bc0799328c9eceb8cf1798cee8db37b8ca303b885f56d90b)
(br 105
(pk 6 22 0x6e866b168f718e7a985d4204a96629bc4371579b202a3bdcda7101bf2ab222d7aa3b10ea7e68502bfdb62d)
(pk 9 26 0x1ae5309a53429433f3192749b7a896726cc1e9465a51fa9fd16aec6f2d6ada1121554da352cf2854ecbe519380253b752cde634ccb5a6cb1a30a8c7fe8b1897b53a7943ab2af0049bd346b7178cefee3144aeda4bf578b89f52dea359fea60b604ae076a12894255c37719aa2d4604ee84a4f3671c882f71d546b531cb0922f8b7c88406fe554d5ea4d0b933690bd6e7ac0e5b835722d740bab9fc649f26bc92581c85531aadcde1eb431af25ee9173604710700cda5f1086e75b7476ff3f98a76b8c3593ec8914969b025184a117194b2bdc66f246a70fccd2d5b740dc6ff039fa55406d24d109b61248cebfcfe02819cedb4ef1572dc57637928d76b739d3aff33b9629b494be70f42b833c99cd412aaac752c2b81379361c039100a6cbe3c99c9ae7b239d167f4d86f0726ae8f6814e9e51e648f19c9a2d0381a768c5e0321e93746978c9d6ad3606e3048940effba0312b57b479a3a9811b9dfac0ee27eb9296734a32bf058ce0b4e80a3e68d0e75a6cdbff1449d9c8f27ef1094f9b70fd2b8f91bcd5badbc194b7f0afcce71ac7e9fc64160e25398f097992496edb61b9fc02f1ff0bc7d06b76e8cabc1df3d56d))))
(br 110
(pk 8 27 0xf39e79e8fe9b1b4a5baff05c973da73703ccf6321f638afbf633bfc527167e1823bb0638f9c2c171302e3b26d3034eb644bbb377f63c2e93ddd6d61b89fc0f5fb379c5528b0594c019b86e169753645810dca9d495bdd3770cffe70062c129b75a769b5c1b3e0197c191dd4db25d5886e019b716b81fcccf3cf4658e18099fba1fa0c4a54e7f31b33702dfb14cc6c530c6b1b4c99c9ac8d4b716791ecf338bcfcf385edc7f0f583f139c22736d191b5ce619489525a61631f14a97d67c64862d39c4275a3d0e061b8adfd149fffc9b22e8c058786eff26038df24d1e3f9ce7af98fe176e6adcc86b147818a44214eb3e73bfc4fda2aa0551a5a99a4173a05f18e7e24acede69a37f9b7eacdbc18c6ea24cebfd069fe3b2de1921958562e690b6989e7b5)
(br 190
(br 54
(pk 8 30 0x4da6838e7a98c85da47395363911e77b5b22de20d918f38b99c37009bda4910648cbd089dab77f71f37f69d6112d31089035fa097151937624d32e27b2339c2a9421cd83937cde7052d2574a8f14c124d317af26d3b6e54cb465fe79da408c1e8a3e32e8edc15b8a67f97c9d0126b9acf94736d33280e0c0712cbcfe03fda1c65fece2766d1ed342bfc3726ea40273bf8fe5a698b4ec7fe722e47380454ca687bfc7a03a87886e5bec897a59b2b853628feba14e74e6078d09a948d0394c668cd24d22ca67612b8cd854563ff306035196e18a9876dd9d8f274c86f022138f49449a78894b7b4c564ea8404ff2de2b1083cf0a69b0b6944ea98c885221ba3476dd646739fc2d8f0b)
(br 198
(pk 0 0 0x0)
(br 78
(pk 8 26 0x12426639d132eb38ba8449d6274d80a10f13f3f7427c60cf309cd839a40faba328c924e4dd540a724224e7abe278b8631aa72ec29227628e45fda5e0961b740e845c65d4ebf806dcae37596f6f9da61db75537f52abc51909f3375fdc74cdab23d9b2461c670bbaf090c89b3c1c04b9d335667825c7c4f19e32443af9931db75c74d58c79a669c893bcb0a4ec91a98940e5b19c246921bda298f477c4d34ef18529bc338809e76702e78a5a6e7d4ac8da6096ad08bdaa989dc6077342ee8338b48cb4cfe51948593659f39c88e44367027ca1443d3b56ee4144bb62b6fe4dcea8765538940f1a3f81ca5a19c45d42d954caf864da74cebf6359c6ffba1c8c75b2591716e9d857021653)
(pk 8 32 0x13518128de2a96ac99eb24bac372dc86fe017d704b7845531fd6f222bcd8ec4ddde609dba37fd6273632b65309959c41815c658913424f6d6dc4ffe364656e112b6e718ea6e40748982a149319ce7f71fec9126ca648d9f00eac29c3c03465bb9f2639069b907ac8e740b977984d1a05e2136084eb6db13774769d3fac4b7570314f0ce3086c6d292a589e8dcc8f570bb4ce742ade24f331f109cec3b05de2810673ddcf18c4cbab126bfa9b1fffdc51add58ed34289c530b))))
(pk 9 28 0x50975ea9b2699cf2728f69837933ec39f3cd8d34304a96fee247dd9e747a5e03e97cc39dfca63cee414392b39839fc33e739c8a742979c0e4c0887029792202b1e6738f09ed9f279c2b43c3570ce29b49355cfb646aaa3d3e2e8cb4d4481243f499cea2b268ca34c30ef99fc94e72a41473939a45b193b4142f4f733b99ff0c8d27a1153cd63fa9ce142dc782f2d264dc4de64a6379cfae3a1e06a9479fc1c0675b98a465fd9cdce8503b90cdd9cce7fc6eb916b273a39d4ce4fd1cc984cace7253a8fdb76d1fc79c23c15fd986a756e8516a55f9ff549dbdc7fe7ca499ae2985b6b6f03a5e2dab21bb8ef142f0b8b5c69237ac4ea431310c4c2f4aa8f396daacb8c079971d53a328cc70f0ec37b6aa6e243578e715e2d62dd49e616aa60c132dbdc195db4b744a17aa211e41b890c37016ba6f9ed9))))
(br 97
(br 166
(br 125
(pk 8 24 0x1fe266a29acff184614d0b8e7b09a69ab3b1cc928dc60e14f169735892234f1ded35afec6f22f8c3d0f74e8988e07db36c0e5909c3c94530204be31b799904dc524e5cf8c56ce9c694bf154d46ac504b326d2bbeeab21cfee9601d20af190fab0f605d4277c4e9b1323239d9230f4755782580ff85221c8f106239fe7531b8e37b881268b2dd1d498e52b9887424f7da43b51d80c9ce7a98870292e2135698c532bd1e724bfd23c047f4a42604a39101aa12b459134844e4a25630a7744d14cb492f8cfef2303df97edb7f95e3b0d8a66342792f10b)
(br 119
(pk 8 20 0x14c763d4d630d572aa5704ed96e2636a9c8843d3e645863b790ed5a15637ccfe011db18768b2700805ae2629b9a8d2f90c0ab7d91cf559158eb16dbfc470513b6586021b646a595a7f731b86adc60f73dd8932a9932556f491da7613ad91e29a8c65d4568edab49318a6073aff355ffb625b10cbfee8379931add3a35d6e048e07b93258444a738cc88375339bf836633b18d227fdb35d267368de0dab98cf27f1db75b2275b96295532c494b479e60c0b78db2c590dd0f5fd036050e4cd9e5c026f5bb7476ad5d)
(pk 9 27 0x56f050180be9c74284f0a9c69a73b0f8bfc127df86f8b1a7494a475270dc8edd30ded352549690150935d9876206e045d1b1574b78927bba356baa66ea848348e4e09f8961a7e56a96061b3fd641be5c6badde45d2de2a6f26b2202499f493dc1174084c121355db8074703d09f1afd35cdd3784e45919910db27592aaa6e93adc8e195d54d237e2523bfda479020abb7d20d2203268d692d6e998555ec4d91ae2ac0afd7465a115b98c4e862bc12f284f1296f61a2f8f310cba261b13b5517fd24421aedfa2c7c86c1b6956f4eaa48e15646aa831765f0a5e5422eb1acfa96dd14cffb65fb89d9427f55dc125285f5b6d91d98d1e7f2fc9c27fe216ab230dc8edd0b06310858cb547d09bf478c8c08de62830c82ffa2ea52dc86d40448dc1d6043dce733a7edb01a4ab72b6fc37479a930cee96edd299fd1636408d49a1c0c3e62c33bbccdb14b02db555cefcbbd945f11d6ff01133b1aafdc1029ad1dbfb4cdc4fefe9e48e7505876c64a064e00aba04d9bf56d6e5f94c37139fdaadd9225732d7b)))
(br 190
(br 110
(pk 7 23 0x920a430203a6d9aec5aad9da42259c9e62584f11c7e1ac05f9427a3d539d2497493529d42782c530fe440b213c06cd622d5d91dd4fe014e97523fe24ce82c5276ab201630fcfe7f61c844a69558ac5ab3497f6febd96642794a74f647d314675293d9302f2318c375d927b9825c12cec45da59d54853738bdd34c9aa310b7525629d13c3)
(br 62
(pk 9 26 0x9b73fa1101a259d177fc7ac06a7498b74b3d059fef6a744ecc4793058ac652f9fd56399080d0c0898f1a02062dee0f11cd1aa63902a4dc9b4694fa4683717b4076eba0a13e8d5bae80e4f6c2b36fcca63fa770c77ba672d6633adc146bfda5767f8314c25ac47205427d005ed1bc427a634f895f0c26025271bf9c12a6dc4201633ac57e27fe638ff858fc71f301c943f31872965e1dd6c871a558e4ad33248771a3dc6b98ecce68d12c3be085de629e21cd1b8ff638f991a3793b738ce315a57f03f46b8dab32a49d64c7605109fdef7131b4c24979351f6214826a541ed185895a44a86e34ddfe8769add6229062a79a3d56f09d09567f58b4f0c9c56cb79d518080f6cfed37214c4b2b603249d09602573b3ea8406d2b14925025837d59f0180b91d8cd98e3374bd7602431dae824bb14ac4bfb6e24fec8d463387e759fc4e29a1a49f425a85629bab31e2c6dcbbfe710fc2c39a32ba85241629263ef391)
(pk 9 30 0x61a348e4eb3252b93e0359180f37f4dd137f5529d43f12e6265701a7569acc7ed240473f3acc19268ca923cbe37a742625dd43721df11bbcc0486e2a35fb3e426c8e7e374cbe76e1db74a66e8288e376d8e402394a0ed37fb4ab784b56dc69d0ad1c97c79c49cf38ca0f77b0501a5193b4b4c984e84a356c2580948b279d1e16710b2532b91d3a27c3116295bff61eead8250f096b15dab78a6eb4c6e081a8416c3dd3e843da14bebb43f8961adc258095cf3a3898dd38a4dc67da901bcc2aaa904a385a951afc80d54dcb236980e4db6763f1c83fe60b4e8ec95fcba1f51a09038f94229516c379c4ad33b1cce9460427b714c5900fc47e3cf1bcca10b20d6950687e50d4cf1359e69d7f5fe0fcec7b0bdd1ca343f6e9febbc6d701966a10159f0e7b3a3292e9d62d01d8aec36dd68cd75bacf98a571abdb5bb2c765d23b91167cbf946c3472295b824764c7254d2acf8848e87493fa84ba2662f9c1bb4d6e5723a8d425322de7bdc73fe06e0356ea9a87ce3f34d6616284ff167680d54cd73ef391)))
(br 198
(br 110
(pk 6 22 0x323215f38ac9b6684f33807498cfe05bd8b43f16b01e231dd9a786377ce0233cc151eda63f2c837df91c3f97ca90fcddf3a745a075db9b0dae02d89a6fc9573f)
(pk 9 28 0x54d352b8a32ad8aff6b3390ca46f3daeca022073fc95d63fd3dd3769b3d597f247b6327b83169feb594606e4238195a6efe21aa656c64e726f023e735d6e63e67f93495cd2f11c17760971c0e33620cf36ee18e0a5135f9f96b82d8629589e4ae76013d53f165cb56293e85747433560a9223d981c721646f19e70f47b0caf2b67390fb1dd399dab3175293163cc0e633a8ac8e739c9380f6c270b275fc21f3058949c2b05d1b4d6e72c33ff111e0926b235d80bfd29a635420b6195d662676361b60bff09ee81d5b3fc18b5ec39d42037ddd35dc15b8251aade473c80de6135acdb1282a84b5a5f1d8a41604dd63235fce62786028af165cc0cfe55a1b971ebe7792ff4f889ac8c072ba1b4d6e276e9fc169d131d8d8db4354c26ea035c1255b91e8e51c3d15e7e51816ac3615a4b43d4cc4e7581e911c77fe0f739c0436593821be67f0955da459e20068fe70d9db8adc472c815b6a36eb197eb4e9b9061a0c562c8d7a4fa51287bd51edb4be9d3c8593b02859635f8970c0ea139ee89c17623f))
(br 180
(pk 7 26 0x27667d93e6ba3406b541b8bedb1977e45f2ca1e2b5cd741fbc80fa624f9ef67e248cf24361f7ec7d8b2b3299e72924938159ffa815b914d427d736e9d5373c8db39e74f6a634c6cad0dcbab35f9ae055e93f8b7a9e5534d15d7e4fa6e026721aa9b64eaa16e89d6f865e9e43fbb)
(br 110
(pk 8 24 0x59c894b8d6259f316206074b23698a3b331a6cdc05c74be7f7f4d721c91027381dc64db334cfc29299cd9d3e79cf3d985852488126f19bd4eccc6751d8a635b8c560b7158bfd3f9ee691d61c1607588ae7a629bae23f22d37030bc56e358a7e0a79dcc0c0e473989d6d1692057b1a7997f66914fc67263cfa53f1494d91a6ee24d569baa989b4d9199042c6ddbb2a60118ccaace74dd3a01c0ff4f135915be6f62d5d8e6654b59a5fbad300aedd44cac92b8e8f5fb39c9afe95a51934fcab1644de3f8c137597948912971b4cba56866e9c40a7524fe9b89859d3c3)
(br 214
(pk 9 26 0xbc1fb8c9f7e57e0bdf55c9a3e83e62c568ade08d90ff20fc6ea46635f8fa5315a0be2191c057e270f1f5c1359645715c6b2c9341b4315a4e0dc3f489adb693449a63f2b9e763135f974b20dbf2e335cad6a82faaa55fa84d7e912e95a0a1591687cb9c62b1648b358598f6906f230ce594f873a4865747a5d3eb237e55a0106d0eece5cad4d0afe7d50e6ae36531e757bf0afeecb22c58aea2d91a44ea433d68f69658ac31c5354923ed0fd5d1e856f234c885853b338c9c7dc300ed8771afb8d8ad03f9cf3dfbec3f8a66ba3495eae6471b10d757e8bf783f13245c54b218f9db619da48a3922dac21f17d1cacffc97dfc194721927b8f31f5ae3e91d8cf3aea7cf6e6431f24aa0ee08573310c2472d707f8679e5f319a6cca46ba15d1e367e5e534aa9ac0dc890da59221b21e465904d349c438d36c911b3d98cfeff3e906acc7c97754724d1c9971c56673e8a41b2cbaf646f521ab4e37e1387e913aacc33c643959c535ed646bf05a3)
(br 125
(pk 4 8 0x2a50354ca9c7a5e1b8649c53)
(br 222
(pk 9 30 0xfb9d4bc59034901ae4fae22bed92825c754d42e08640dc154dc406f309858cf86630dc36d5dc9daec9102287ce8e050c7cc56ff71b9aa60473febb3d84b7f6ad964e68616529fd423c9315efc2634f9c56cf546e5cf2f7bf2e42ca186c8fbf7abab23087b29e95ae5c754f7ce3cdf95d3e2a686f6bf2f78ad62e310dd4a9c3caef5aa9eaa98297e7b4bc0d536d8ed762b3eee4c52b9cd296ebfc331ee8044c013bc35ba48d427d0c65745817e4ddb1e67f102273adb75eefdf61584cb216730b2647652148fb1adc90cf28be2bd098aa982e44571ca5e8b2c48f703ab60416e330cae952232ffb10efcf3d08c753e23f1337d9865904afc2cbdb8c0ce2163ec56e3d502e997e61a5571def7892c81cea0daa6b7320639135691e0bd239d334f8c91b13dfb243270ad16c120771bedfe472bcd30f32dab6eb4d1e7d34f3349339f1df938d4d760b5d)
(pk 8 23 0xaf01dc9c7989bc60d91a6ca5e246bf84b7f80a740e7b0542d1625dd284f60726fb388af5713051ec7d931f627ba29588aca9f11a7642da603e1906df8cb00f4b9a84535f82f664407191cdf9bd5620b3969012e788a6c331d191dcab64ab72181d467f1281dc6b7e239ff15c364c7ba130f74723b290a644163ec97fb798e6afbf611eaee6e2b8254e1eb746ef3ad9ce4416394bf8cdfce2879b89c86e3cf47a401e6866db18f76e5122a7c4a6d30a6e27b3b3f91c3cec9b2db14d624da110f76fc50eac865f94c8343745996f3c888e26bf3f9ca463cb20593ba9b4afca994a852245f1377981654ca5cd52333758938c6d58fb6c98d0f05e904f4b8b38a37dfa8164f291f97da1986f394c57051f64335a6ead)))))))))
(br 87
(br 166
(br 141
(pk 7 25 0x17e7d5bacf89c7eb55fe8f149ce0da9d29ff6d9ce8b2cc08ec98264eade6ba84fab11fabb5bee81e21169e59186e2ba8d1f5bd927704d774dda980d50884b37d3764a2c7f82a3d43b64eb1927893f36ffcae8f3b374763716873dfdd88fd58544e2e27e05ba3f4a6f65fbf876360156ebb017b4eb8c526a1b3fa38d93fb742e16bd9d8156ea364647cf)
(br 155
(pk 7 20 0x73aff6aceb13877c796c3275ba1ef9e61f1c71d3ee2c339c93f749e4e37630cadd2b35da3caf4cc0e036d2d9368c596d815ab168edaab76e9cda89b1efec0e2d8858673849cc7e815fd8b48edd56f3ac5221039cb73bc4b8e579270c12ce39f23)
(br 197
(pk 8 34 0x8e73bcf78ba4ce7f930cf9e4eb70ef8b230188c0add2e7152cf3c73eac29c530309675846e2e4e5df9a6b22d2fc9f5d496de8b6d86c03666a0a9d64f9bcdbb778a2de5ab791ce3dd1092276368ed4221238b49cd770426e43bcf4cc0c2329004edc78e4959bfd34260e719c95e8f16b6f03b8ebf716467e804424d16b74babf47dd92424d209030181099d9fece19cd22bcb00833eab42c9c838024ce64b8e1df114c1bd8a33ab56e9f89c860749bf1fe14e64f72c594cce7038b946dd03dd9c5ba1d93646e3968e08156cdadbc4e3f662aedfe8f0ba68e59b60f7516211698abf53f21a4814fab70dd464701cf7b)
(br 218
(pk 8 35 0x2994d0d7ec42f526b8c37328b237acc7e8e77954ca127e6929d0296ead1ee15c16dee8d972fe09ecff95ef78cfb887d496e855edfed29fa8552549b3c799cdfe01f795e2db30f7bae71fc9c537e39476a86c2d3f916e0938fd0de1701030dcf2bf16b82f6e60ad7b854f8f6794d06d8a26cfc7f71ca253a62a7e064d73c315a3ed79ec327cc54fcf287a0dc5ccf291686d526ef04ae1bcda57353153fe6d715bc46a91f0a06071fbba138d98aa94fdc97e27b64736f233b)
(pk 8 27 0x1b3fdbf2fd353dcfe2fc0d776ded521b39c4c67ff0b70d9e00a189afc5d568d9bf7fdbf328cae4d0db6eecd902939cf8c42933ec5817679109d0a76737205fde72b1c181c6b71d1fb2e36180ee5afd42aa6f79b5864d4606b33e29d8eaac89b65a04c0d3bb2e2ff71b8ea35d54db6fe6d66de48ae863acc2e6ba15ef16f220a438b1fc4c6f6921935cd52358a6ae6c9fe6b5486e8b2bbe8e2fe5193489b5531693843dba9c339bc0cf51af485c43577180cb601bfdedfc7f73c30a66df469a734f8e7422274909db48467a4921c586ba98873ae4ff13a873f74555864ee0935cd7eb6c9f4f4d71acae629d8040a72b767e46d4ff1d9b59f4e73fb9963c8963a193ec8ce7bab747)))))
(br 190
(br 110
(pk 9 25 0x43dfd00cdc5bc563fb74a67dad7673f310fddf380f304b0d5286789acb7487cc43d27f8a8de4228e533756f3d2cc1493226eadc97b8d37431f9a4b78532b1fd033f358d2537182c764702453dd6187ee22be08d3b24c54f31af233742e5d04b82fe99eff7b02edbdcb56df6b148555958bfbcc927b0594cf7d9c7818d217e6914914ce306fa40973b8ee0bd404ce861f58304bce03ca70194df93142e59c79c729151fcc3e23b737685371843fb9b42af51ad245c3f9f91e4c057ad38eff9e8259679e48d222de9f98342dfc173efcbd4534f8cf430d652c8cad567f8da52d27b38f3c6f0541b234df4c1f80825ef3fa5314bfcc50a6169171b0c8345bd59134d06b0a8295254d99ec9d76bfd0cc1a4ee463fd0e7a21a38f6ff02f8b9a48991c7e31acdcc8e173a8de9d910a4ceacb961561b9b8cf69d5d07fcf4345ac46f460544629619ec1556fcf1cee28b4893798cb239ce8b3b28c67912602b82b3e7f14b3cf3eeb4ddb53)
(br 62
(pk 9 26 0x1fc7b177fc52fa42c6923b61b8fa4e699d8fa4ee7bfa11b4c52e3944ac5ffba3ee18fb919347b2982cffb3397f8fcab03825768783f062b54c3781e78cf066282e7a03275b9762993644914302ca4067291038ad624d14ae84e1bd999f8614c170603431582c121de1bf81fbd8115067065590d74723f1c819d87d70f2738dc59eb391388ec04e5235934d222771c166eae8be911e524d0fdc5f704b0da405ab219313d14aea7bb0c31cd730c9c011ff12cd0c4fc88041c29b12473c26f5678ac12e2157230c9e96679c5eeed91805a6b8d07a4353a298a4e34f9c6ec869167b23ff244862eb910dec9f7fa31a40e03d14ca6a114a8c9a0706885feb31bdc66247bbb176d2e32198971dab328dec30f793baa17dc4c6a90f72467ac7af7450be0d76e5ff9a49b0c524d71b8eba18c0c8966358de3d7374f4379361b82b17bdfea921b898e11084eb460d286dccb646844b5bec266bdd32807880e1e8b757a9248de2e913dee3fe758fc7385713856954b899692e08a4e71f974ec033143f478d68b3af75c41f85b2726a90df3d319ba0437a14eca5c8862eea97cfd4c27248fd2206f3)
(br 54
(pk 8 23 0x67047b7d46a7e5193b8ccaa9e60b06e0a028ba0bdd5bab7a754b469cffe7fbfb3c5de26e9d9461dee80d1f96606e04143f91147ba5379dcda5fe6561acd3a7f519f4afbafed523fdef23468acb9dfd33994127b7251f11cc8942289027f46a8d22866ea474cdd1a5edc6ff4ff9b88ff2201a9469220a034a66b035a97ba32fce2c9ba3f328a62de67f4ebfd523d8cfa74e73b1f74dfd9e7912cc3f48a683f79d9ea1169f5a69d549fd23cf9fe54c8828ba1753)
(pk 9 30 0x25eb3010dc5aa93ce76a9a45c60dd665d3ad1a2b03b8ea90f7139edc7467f5762d3db2354b8f6c16d30ecba54c146ed1a349d6e9d6d9cce64499baa98480d09853b3a8567c25cb0281dc6b709a4949ba8621bd6b12a79e73653742c27664681a139d0dc2d9139dd84f6e3c5d31b4d3a7d5bb6c7ca47882973b8c12bb71c373db8b49f4dd437f618f3dda4977225d01a1dbd6c3149233a1de9923919228613b89f6035c691e67bdba015db33741418e5cc7621ee94c783450a69e77b01649470f56e04afc4e714b0c42c8c87ae4aa9ec9852ff8f0fbf395c17268445a759f54673cc27a6390f38d67d2bf8a0496a5ecf7b43d22dd64bffc03d266571f32b63d89b0407a0532acfb6c0e8426cb1cf86294e82c53dd3fd1c6468be6d12f78d647468dbc139c111770ae0b0dc4dd9272739340ec8c8ef78a818362dece4e730d9627dd4f723a36aa6dd4805fe77e90f9f9e7215c1dda1244a61e78532cde0272a939d3a0939e19cf89526b1391d1b539c59fa6763f))))
(br 110
(pk 9 34 0x8f4994ce0716c2a99f7e8fd72ec31ce9bf330f82e233b184366e6303d19c5560b58b8c5605c177ba9b0c055d1ef8254ca5c416b105ff25581c9bd195365388e7371f975620732a6946c50a4acfcb398db40fb5b9c4ea6e27f4089fe3956e082d16b1718afce1b98b6633c7eb33282c5662e99a6ece6b331aee444d0edc589e2b7bc06a61b8a4036662aecdd54d76ebd045ea6b2eb4cce2a7e77f43733f05226f1d79aedca39fb644d0aa3cbf9235926ecd32126fba8789b46753af0fdea2d855cfafd338d637a1e98e55aed267e2ebfa8f75e2d85c52bb2968be43ea7ba35a7e1bbd5c754f9cd24c52c4daad8e3599ced79c563f4f547e91bc8f87db86593712fc079b3c6f912c88b7b7117ededc45c426335d6654c147b59ea98a9107e9a9fb4ca66e854e282dfac4c236cb13d466734cfc2fdf9f49bc9f95bf29b9355a36b4a44173ddd8de56e46156ea7bcac08caf4837cc4a7646157efa5817c6ad2cc6e315f9ca345bf245f9d1e35b8ee37326ab40baa6b754f1434018b8aea77ec1726635e91ed6667e66dedd0b89baf3afe40e732c8ac4fafe8e6e05cade65bad198da6bf6a5bdf3f00b3c36a923a6e1f8b4472ef35641fbdbfa3dbfcad87c143)
(br 198
(br 70
(pk 8 28 0x9269570b43caf1ecce12c2f1e37a8f4bf299a5e4d0fc4ebb509481c12690614958b47eb0c2b7224bd2feb167872d31e512f53150f3ce3f3f90ad27f26976ec35b5c56b10def57e47e83139d836b17e5ea9265339f54684567cdc71cdfe26dd8adece71f94bc9bfc9f294e9cf231ef4c057372e389a39c9c76473e8b5cb71d3b8616dfc14939edceccd2a3f3cdc57856c32686275cb564d2d62fce4b5cdcce693b1d5cefec564c727e84e936659a6e3f40c57fe598a4cf1e28d662716da67f0fd24a42c739ff3c39d249cf726eff0a93542853ce672db13c9bf1c126b90c3fe753)
(pk 9 27 0x6f012ee8c7e8cffed2d33f386b70150f8ac457ab81a3c01a113591a638b509efec42920a54e1e05c78abd317e431dbfa878103a3c99c40a261b8845a7ebd96e69b4a3cef3c05e7949b786f172bf32490cf24968790c16fcbfd3a7bbf10e3db6d32c80b33f13ac5a2114b0c3bcf34f319e3dc705eecbb790237557349590fb72a68649b1f3806ce29478ebe62d27e03d23f42ae676e4bf3ac76091695e67c78fd699763f7fca99adc72fd9ca989f2cbb922b2fcae865f8ec4e6747b3d257607a4cf2928dc937b119ed221038a4cfbb64657cdc6773b82493b35d6e09e64ee1ee924d594b0c048ee1ae3bfd9e2919dbf815e5b56a321934bae393953518a40d9e27b31feecfa2ee8da64d5089976eb5fe267654c1977c758976ffd28d1349cb3135d34dff8c29da7d7f98c2580d78a37ceeab7884c156dab2d60107963b5d66b72dc048621e0a354b0ce06c443273ceb7473759188562e09df31b))
(br 214
(pk 9 35 0x3fb0d97e756e91e5344dfcbd4c4f2c6a73ab56fd60523b237abafa322ca63ce3fbb7bc2e3cf166f1a7cf4b17fb63c95a578a50f349ac135534aac65b6b71cf3dd989e0723b233ab8e6d6bba32158681ea5856aa46e7c9b6532c8a12eded622961b3dcc2c8b8fd91bfcdac0f699c974568291c2c8de763e54be082b5cb59f9c7fa3d237814c340b177e4754d099f21dd2c53d528d6251acce3571742ce629c56ac4a456f1cf3c3ca357bec5a2c68e3c8e7f1cbd2ce19fc5f67fbb125c6aff938c0af9f4ba9c7ea38853a6b6cffb14e95a29479fc1626dd8f20b2b53a879fd1ed3671fcad37946ea590af5195de7479659e6d89b474b6467514bde37b8e2e339cb4ca63679c1bdf7a57e43f232b42a7eb646074ccb2e3958013904d1a3c76d33f8d648e46299641d9ed1ee3724d5689b7ef79e737b55ae1bd25fd1fb4c121eeadef155b7f6f79c73d4b488d8a5ab39d667b646c34686e164b4fe0fe2c4e0fd1c1bd55f8147cbe8488dd18a687a3c4dc161b9a343779cc3473d91eba1c8d95d46ad15baabf43)
(br 180
(pk 0 0 0x0)
(br 222
(pk 8 24 0x2c962ad43f48a63eea62eff44fdb9224e13a38879c505bdefb8a6a3d25702ea62bf380f4c4f9d953052483b2321e8f3145302d9cea7dd5a060758856bed5cb605bf3e903b23699d5f77bc16fcbd44652c56675191c0eb77bda40af395f8e5650f2755bc6036edd9d78125673f6206e226277dca274846076466465883bb7d90d43c2c9a4aceb462fcad0ce334c4cac2b43fc8ce4302ba46b21a8dc4f25716cb28b38ff2ad3de2b08da4fad163b47bd5464f907a35b9f23b74fba985b348ab3d46c8c7938a119d4ca9e8a5c69f2b5761630ea60a33b8c3755afb8a9f7e0f46b7bdb687ae38fb5702e8f485958bee11b8e79bf627ea6712bf38fca33a82ca3d28f0ea872f646118e29581cf3f1c67d57dcae7171c0c23bb17)
(pk 8 22 0x6de735719ea6ce9fd254f4c12714af28cac67792a62a6972c9f2d8afc615dc9ec16532669b99d4623d5f13d34e5b8f9f3495f23065f13df301e90ab9f4328c1df62b8d203e6a3572681df61d8a82eec61b499c123f40cd3cb3969f5fb73ee3328a64336f077d8ad5a698eaae0a0fd26f466504d4d6251b98ea0c5b1f7cb3964d86e0f44fd0e91d4a616eecf254ce5e91526f7ec570559cca4df6d0c8f01e9e328c5df19bb96790b26e292b0acfb146af620702a3c1629ab7ce14c75e2ba48626ab82a4e33b4f315eece5b4c792f28cac9ae6712d82ea673130595a87b8d37e7c38f3bf05aed5e3de99b2d5ac52452dd1ceeb863dfc4535195aaca1ef3a3c0b7558b8c561259))))))))
(br 110
(pk 0 0 0x0)
(br 92
(br 166
(br 136
(pk 6 21 0x6e8cf90ce73ac5af629153cf416fc2316402861ba4d998ad91370cf7dbb55161b1877efe2fe7b533c9a83da382b9)
(pk 9 37 0x28044c8f39dfdcb8e6ea680a02c500a891feedfd1fd1cfa3f83c3f9d4d45b19719f5fd23eaca41639048fd3ebfa73d985d59d19f5c10dc0f1fa0bff2473c3908675690bf56e09f40d1a553c8a343323f41607b3dec473381048b7aa4373ac7c8b40f3e9ce4345346e310a2cf27f08b035554d523f41273c8b236eb54860b61b19ea8bb73fd5e1ab91a3122f795d52c33cd1b1a5f0149a7b90d6e07ac7e211f55913b375ff4b4280a3dfc4e7b77f864162eaddb2a240e094e804fd136ec5bd5351bd96e26af2ddaa5b949765f14495e3deab8b8d0c3faf746e31fa0b096b14795e93ba0a53486218149824267e81cffb13d819a9d91828990d4b03c084303ba3568c591352defd9b313524044f0c0a506d5563acc86739868de215b9d6a9b567d91bf244fec35d944bfa2942b3d6e02471d8d8911db886c0ae40366a5ab7b54928ec8c79dd175236ec31cff57e0fb596d7722d57f6e7c8eb3356fc0a67812ff744748b0ce50ca401d978ab308dba7f10aa73148676a2ce5aa1b8b47547678edec62b3dba2ad0c07bcadcaf7b562e30967f711dff83))
(br 94
(br 123
(pk 8 33 0xa44349f0db90a8af76197971c3ab935627b8ed5d4cfa392a6ee48cb210aefe27cea37c991348d7ea131b9a754a9245ff2304ce7ddeb4739481c12cb687a856ac7ae49d6911faa1422761d9681e8b4cdaa6f9705fd859b70b2151bcae7943d3068b457d2f57bc3635774593b58a4433c34d215752a7247398f82e4921db74aee581d625fda5ee4df28b24f04eb6aadeec91c8e3da65483f997acecc30a4de14cea849884eb09b232d3ebd43b921d4ae8b72dd3eadd919be6ece29de38594dc6f71da6b7108b5eaa993f22af3752576d5bc49d404526c9db4dc1ff06f954c663cce4c738ce07ad3ac73b56fe75a6f1b7552f1eb21356486f2d807fd6ed370576e2f637c8f127972d5dd9ec9e9bc93ea9bb23698c393531cb4ca45dbfee8b5aa3dff83)
(br 135
(pk 6 26 0x194e8d34619b120355b01ea2c1786e059d275ce0978a2c81de72685c374614bce170dc360596d5274ec07d326ade2104e8dfceb5084b5b8ae2c94c03fd1a7fd80ac56f7e1d8349)
(br 121
(pk 8 30 0x2499c1bafcc679646056eda411571f60e8b2fcb25f226997536ac9a11427b236a884c613a15ba3cd50bd16e1afe8147ec903d545f9be6a62b4582b46490571cea574bc0eab1ea17d19ff1e2b2baddc703f9c2c89a2d3a8613739aa5a0236f955a7e0910a3c4ce74e91e434117f525acf956e298d16648b0dc7532d40201b3ed5bfda66370d495bb91fd7056e051e9fa742f459ce2d35298f5807fd24e716a3c0e8b56dd61fa570460418436926f381d1efe0181bb1eb396ac2e759b2fe0697bc5059ce03bb2ddab4290cfa170596927fc027eab684509ed3e25f9d6dd03d3abb35393b)
(pk 9 32 0x71a193a0c2d029abfec2e096af5f86e73931d95242422c6d5292aa5902ec542d30563795e5180765371695e26fb37e3b1bc2cd4020c17090ec9f169a8649533f4d5a742a3ed538709f19d69278963054243493327f6a86de73384dce297f491bb1d6a600abbc4b8c13246a754338a1b4600c886d3d21a3cf380aa62b0ca18a498def21c504bd6a769d328c76019faaaa247510c320e9f99c25931fd8d5bdfd276ece3923f55e038b25301591bb3894825a6fe83720101b4c9a578fd720480a4931bc5309f9c16395d934cb0d9ce6a8f132c97e876e6ac296adc6a4761b8ebe701a2b83c9ab79e761a0673b900edefeaecfeeb62b809647e82c26858ec5c05811cf7ed554a3e49e77f05c6c736e14bfa12d6e73e99258d42da049e4f949ac29e580f6247194b50fe93dce35693d350a1ab12d279d935b818a675bfabb56f5898d27741649ab7b56758a5c3412c4cc6bb71dc6290ba8591d1806dc03ddd00d6de281884febfff))))
(pk 9 28 0x284affea3bf168167609032ed56dd21ea8fd165533535445ee8ad2f06e1279c1add3afe75491db927e040dc9c8826bb64657b4e7edd375cbfc7606496eb52a60fcf09a8d7f860290965553dea607bf6d58adc86dd2d67397e5a92037203cfd532cd40523663ff11a8371bcd5537f7ce3d74aed5392a9c7f53e0a133fc89f4523f3eea113cadc97c11a0bab497f45a2b704f2091fb47fe210371cce0734bd8c82cff4d5d9cedd0fd922d58df8f68e21bf861b0b6edbaa1ab1496b26dabf5b8ec0d3a02e22c9ae18854fdeada43391bc04be4374dd462ca440a0f5d248929d9171469edaa3caf2185f8cff805570b78af570524cb0ddb4e73ac127f61aa45273aa012c8435d2bc0c52a9b0ce56ecf54a4459354733cecd57feeb180dba2e8cb740a575b944ab7809340c7f6eddb900be84ecc5d1b9c7fa16f54d42d2327d5499c376462c98a26f603646ddb1191d1ff8e3fcc68a3ddc30a98392c8c651e3fb90dcf6ff13cf245ab6ec28cf393ad4232d36ad5513422c8cc609916eacc9aff3db4b0dc1469dec8f3aea4a75feb31641629011741b881ecf1c86f30d01277b2bb3eaaafe1cbec1c88bb6e13489fd1c7f48a18d8366a53)))
(br 113
(pk 9 32 0x1933c2cf308dfd3398b25a6f141215e4824667e872682cfbd0c6b1f7cb8c61f637a6924d51adc0ddd9fda257e8d65769a7ea58250e325913e0d5391123f9a9c1f934259fd2f98d66e5cd743add5a01fc2817db3cfe6b9bc518fe2cb7c315b1a9b88de6e082dfd84b61b566326a2c93462446b458d7a5a1765c139db8133c65d2cc633e98550eb33db997cbfac373e8d038316b50a9705a95a84f4223f69adcd70516e0caf16546e5c0ae64d16aa72b53f5d1330303ef4fcaf048def51ac64ad548b259d1b0be7f91016fd9aa2d6eadefeb9b0d4b6ca283ad28648da5f3181619cd347e7f2bc4fc6b4c259154b5bb68f908a0a5db0c5943734dc0b23f4c7096ab244da369142cbe459a9c45569348641a63922bb66966c94b02c30fde60343f1ae531969115341ff8a02fbec876e56cd9293ad86e34895a9fa11219753731bf80ba648815ce00d6cc98d1f37e34c7e0c6366ba1d6e437f9135122d4e38d43bfafecc1d9589345a8b27)
(br 115
(br 125
(pk 7 31 0x22ff6bfe8b50f4ae3f5aaf7ba12c53589e4ad1c1458123ab7ac4647c1096b139ced6b9ab6437456ade28532acfb21b54dab770dff01a2103d52a14fc471b2ea3404811fa854fcc63e5c6b723df9173715a67a1a7e8d5bc90e7dd35270245a8b4ddb26a1b9ce476aadd25c6f15ab91)
(br 121
(pk 9 31 0x379aed93ce79567f4381bfded1b243dd4bebf53716bde792b409b2371fa8d0098c2c9c139d6eff6af68c8d73e6e152bbfa437b5258ae0e558593256ffc0805340227e6e3781a4b5fe46193db5336bc937870cab7746d054f7a1aad08a2d530909f9b9fa018d1b43255b8227f3f7442876464d01e34868be5c7e2a62710e8cc54bc1287268c5172dd5dfed5258b23f57f4b07ecdf5400f4b6539eb0275ee96ed4cfff4383204d553422768480d1094b06018b318d465aa75968566dcc7d6bf84367934f2034ed45d2daa213ad5398eb786e3f514ba3f8b3e8b21e3287497aa8d5335434522c9c16e2d2f1fae5e5f22fda13cdc04b3d168a4fbdad50a60d2f1fa9b8f754eeaa70fcc68e18c0cfc7f459c11b204ab3b5c154cd478a868e063f5146b16f69f6d5dd1ac28fb1b89d7e5d4dcf9)
(pk 9 31 0xd81b096d18c368aa14dc4e7580292433db5978a6b9da14ccb3d42e345248fc0287a558fd78ad5b8c67ced3ac6c453b75467a28c96b1be2c21814593ed55644e8e11c9e6fba1f21b07f7f3f4687dacc8fd4fd168d1697f62ba5b81af0cb747dd7be1e23ab88f1e5b80b5c478b2a5d622cd7dd479693fa31ae1bedc9c6d5d46b52a731a848ed55bc88866316aa5e2a3553b5516b75097537078cf193b4d7358cfb7577199f52a9ab2d4c66193eebde008b2cf1c9fc601ada2daec806a72dc6e56867d919108de5695c436b80b233197cc88131a36bc8dbcb84310cc9e4094fa1dc6193281bad4f5524f8dea343aa6d774039198c67d53a28652bb57bcf26d646326346b97473975d052feeeeaa7e50b9752d6ea9cc6569ae276c96ecf00b3f652f03053025581aa612a9c6b16d58d78c1efaa459b51f74f933c25805fa585e44373551cba8d2b66e04b0111c24429164665374fc6dfc910d8086ee08e7014746afc0d2f438e71921374ad35d221b58b828d5f9740dc62150eacf147e4dff)))
(pk 9 40 0x56d42044587a05b2d5a85f01aade01a169b7c8f581a5f763d63dc5bd3f1e0d195d8ba044c8c251e84442fedd600a05bd6d28710812187b9ba12e36ac2316f0345b303fdd1082e4966dd05f8a632e8f9bf00aecb5bfa0b01a759daf14fb6ac4547318f9e0858dfff825c347c87bea84504b4dc63f51ed5bf12c153ff8240f03d9a84eb159ba3f33a5e3d9fa8f1b64aecbae3bf0cd88f96cb9c114118f7fd2382f75ab4fdfe05c340c7cbc5422fed26fcd76aaec069fe425ac25ac5a73a2746515b27d9483694b509eb6ad76590ad7b577bdfe046d05422ad88a8f3f5c6f147c84b2edfa491d62d514db80256994ebb32471f37ef14e74fd2f0fd377f1fcb43707f1a7fb52a67f270da2d9e047bf8dfb2d5a60dabc37cfdfd83f020da3e793f6af973568a11f3d7ed0b53a1c1242b1883566671ff645b22a1c3f565a60933ea7062995a0ce78a49a568a6d3053df7f222eb65164552c8605268c86c3f01c3)))))))))
(br 112
(br 177
(br 139
(br 110
(pk 7 17 0x490525a98966e710654d16e95fe657c2d76ff588eceb4b46ef31302aa4c86f3ce173146f6a5be98967e1bcd6a33cf372095fa99250c4f3c54fce32e2710b1f33d3354c0537853e65d5484ad4ec3739cd837272f)
(br 102
(pk 8 28 0x1ca8b4c57dc8e477facc156f613eadc978449785803f9e116ad6242277c479da6061d84648c71844a603921933839c5a16e92e8f12e76922b7fa8a85f048845ab11c8ee5e710b05508e782f76624a26ad333e5e65fda6993104379a672a3570313c22bf54b4d1c92b3dfdaec561d3eab7b0b74c216a316bb9ccbc0110a74aa7da6665564f71da4cbbfb1925f62922d51bce38e9afc97fdcf8ac71720c722a192613875dce84be87fb496989b884e67c927f81e858fb2b3cf44eb53)
(br 178
(pk 7 21 0x25d363e40f710ead371731aafa4b6c823ae24d54c73552b8db6b9e383fec51fed6476407469d9a70e0cb52d19c3a0c194749747cdbfc945a9f9aea9f3612a43a8754c76db0a928b53f2630b5f38d5c15586ebf)
(br 108
(pk 0 0 0x0)
(br 222
(pk 7 19 0x121367bcedd259d7325eee8f031db82431e2ce9feafe7b754b19d9e43064b807aff3244249be226707b3af3b386b43495652f05974d36e8194c72924b9d84307cce746698e775252aa8456650b84f9eafd4c04d7d9e6413cdf112938b6ad5)
(br 202
(pk 7 23 0x6993664ce2748b925c4bf32dc99f4e79e0d682913b9b03589971581eb74934c3b079e0ea69749bdb25cd32483e22ddcbcf55077981d4a4cdd16dcfb8898a6e7538b27bb4b4cea43399f8afaa1363ab1ac8538ac4c9734f6c0f35e2bcfc9bd4f086a0e837132ea9b9ac44c6a6765764af3a7ffe2d)
(br 70
(pk 0 0 0x0)
(br 190
(pk 9 23 0x31a4ab654f310db6e20929882e74232bb8e4acd397cd95f7acfa1ceac425d49029973eb8ff8e75f3eee9fe97058ddaf829c6ffa6e77489cf9dce924ffaf887bae2e64b9b7ab15e79fedb6ad259e4d159312a4cd8a68549109ba76e4d39fbfb38d089b7286254b84add720a39b71292eee16f091b985da6e382456773e82d6f221ddca6ccbac49b322b086a669cbc634dd7c979d15f4a654eb8b562b02896492eb7cf12407428f4be6c9d77234a6b3e4a7d5bab792ecfdb013a621c94bc659e4c433cf429f853979355335e851b694ed052f7b70a107b66da5912dd744a4c259b9257d5bf770c58b4093fb169d5371368553af82c0694a19785bb72355fff09a0f0892bfa6039d06241a7414b77f8b4c789e2b05c945aa375a3effaa784af98e44af8ead30a664c6079b1afe66e969a76e4dde75b95c193a50a2d0a214aba216be9b9ddfd81494432f00f369792bd44694f4caf3d66d6b704a145b59235c4059dff00d2f8b02e125e299d8ac8b57dfda8dcdfe4a6316c8b90576775a0dab5546bddc4e4ba7e978c9ba2d1901ea5e7616f30de16031db092e979ddcd0f457539ed7)
(pk 6 22 0x26d86be2b0592e26a524f11bb5fcf0cb180c0229d0a692cb937621bd9eee25263a3f2f51daa86f053735f7051a9b81e267767cbc4310c6faf92b881e5d13e647ed8ed53)))))))))
(br 123
(pk 8 28 0xee5573d2736e9d514e60f28fad2bc84474d9228aa694a92f140ad56acc6b7250ddb66df5c325ae29d3ce913b0b6f6a4bda985bff0628d15dc75cc3b6630dd7a0e69dd4eaa64b80ffffb132aa034e93b7a26feea42aafd3ec3b4422c1a88848663496cb74c113a916a5eae1687d2d02adda8d7fca91b85ac6d300e5b590b754afb4d531d92de97b1669aa52e6cf5c45d0e10ae452deb5bad705427652ba6ed35e9bc1be8819047c4dc18ad335d92e9fb4c8692db6ea5e26c5)
(br 141
(pk 5 21 0x176c2241d157a1f7ab569ba5e2c55d29ab093457ff47b49fd5b04b4c6553)
(br 119
(br 102
(pk 7 21 0x125ba69eac32a29d8d10b1a5bc2de3dc8d31b570f52f276b631ad651b2e056352815ff2b1ab258d2681cb4ff2556d240e765d935a4ce5af88cb8575b7f61038324a6a6e3b1296f43d5d89a645a03adaa665c676149b12c45e26ab7a645894eddc6ad216b0991ab2ea99b28a33e9a1ece80ea9959447f0797cd864d4328f0bd2675a649a983a8a378374d09)
(br 188
(pk 8 22 0x19e354b5b9fc33e731bcd79ac62d8983b258b9a4bfc6f9119c77d34a4fda4acdd30467d34932a85ae5f5b1dc2433b5d3d79c1a6ed4468760ded32e4339d5b159fdaa44b42fc24370d197332ebb2d6211bd0e63488875b39d246a128d196b124eb1a1d76b7731a9b25373af93412d33f92f3b825e74a35e0533839b104ac9fd366bc121512379c2995959bb1ad8b4c4a0d27747714c9fc6b74ee2c2466e755b250c9c1ec88358e19f380e885e5558abb3cf3f6a95f6f92b212ab)
(br 90
(pk 8 24 0xa939d0b5f1cf3a39d29d70eeafe9b993a64d20da80cbbfd8cbd6c2f09ad4f5cbc6aec4438b739bcd869067726b51bcc103dccba120162dba6334c4ecd829eb6a6e8b799f54e16f0267766499e6e740d4b4fd6e216aa9d0aa95dbae079ce4bb63f4a9c54995db5ccb96ab2978ac0cfb6a9265c2f01bd69fbaebb3768ceb968d5dc066f1fad3e737473947363f59c5635e0da4875326d5b5dbfb194dc566896313bd7066cbbb9a5e3f40fff041d979d2f89c29c5b51a8dfd703c6ac6fc8d5d46bcdcecf39534d90d13abf4637904d7a6e756eea807696a6b8c83a0c2f54c072d1fa7dd1)
(pk 9 29 0x1c99ac48a6779b0bc195254ec93653e6739ba23f674cee7d8831617a6ef3876cf84d9b1faa9ad9cc45d2fe9f80737d71e25ba8a9b882ffaa56dcc7fb3e17a74244d9360f64f5a2c956853f75cfed514c7eaef868dd06978a6e6f5515d9173f0bda5d7b13ae14ca12189d3a0e2c07fd953e2b86add0f4baa2b3e73e106aa9b1b75429ee29acfc5aa756de29a5fc43d8ba942baec221ecade48648273ac4129b83c35a93aa6ef39ce9d3ec738ebae5d2d34c54f640da7a53f0ebaef3a6e69d5ff08a0d4407371d4de4121bceaa916654bce286dc222d0752ac9e7379cea998a776a1afba3be64d89f5469834dd6c35998cfbaeab34e7e612a6459b9d0c68a6a26f4faee6b10900e0c071bd9d3758a8984759b4d1d28cb10765c6db52ac762d56c0654ea7ae33e2a717ba75fad3141d5190d5335e12078fd4fdf694194dcc4fa595e19055547f71403e9d645ac125619b11d5594d39d4c9b97b506477554501215e96af527de751f5cacbb4c1a378acd7bce4578aeb66d464a73a8a6e850dc9bb7026a4b761a4583d53af71d115a603ebff88a090379c77aa26e1e8d58cb47f1274c0e774dde773024c9d5626c87418ab6d99f6a01b5bdd53a7ed526ffc5afb91))))
(pk 9 26 0x6ad51d9abba978534ba2d6e2c62c7606175085bc4ebb5c16f14a1d72dafa5f3f3af6ed50539d7074bc6a44e22d57c2e0b9149b9176f1bd449a555ea3a1dcbe0edd2352f7e351ad7ffc489941adc5339c654257e66fe16de81d753716af576d52de480e71075b39cfeec407255ea2c6f56f9783aafd48afecb56fc1906bb58ee96e036a9f92b55f654c89fc066ef9cd49ae3994ceb16aacf81e8454d2a5e6c057ae25a1319d7326bc1915ba9fbda4b99454f8a695f4101b536f6739c0f76b6258cdf49b21d7e25aafaddfd7e8d42bda924b1e3b1726ab228faea9905742ddd12bb9533bcd9534b88219ea6d5ce38a6d891e2f0934baeac9ce9bbc512eeb8385e45438654ba4abead9eb7f9cef1789fcfecfe17b484917364c09cce97d5b2546bff49766e3b1698add5b904d794b1dac4afdef9d3f512285cfd0cea297b50c80e263fb8cbc120a7713f837f85b7ada80f48afbb00e2d5662491c2246b373fc866baeddc9793546070e92fbb9f942fadc1d9127d5549191a863b1f2dd018483aab3bfeb0240d0e2d5fa47da3ecab037f62f0ec910626dd2569218aa5deaabf3)))))
(br 187
(br 139
(br 158
(br 172
(pk 7 23 0x614598c9adbcfa8d16bf5b13d225abd56f54a75a6e22146a2c4c0bd21376854fa0a4e939fee43bf9d22a11316e782703de61dfce3793ef250898ca053a13299295337284ace217fd9e76d9f51aba0585d377f)
(pk 9 40 0x7314f6bd12fea1585f715b89d845356563a3c760c162b01556153f2644d9f8568787a58e15e7c91e5c072f21f4dd78d33b8741bda020b130a83a56aaa3d6292cab27d3f87807eaea0a89d63b9f43a3deba44883479dc56a31901e91ab2e1594d7ed78c505a2d55134fc2d9c89cc956ebdea4d5d0636a55990eab2629d5a66b2445aff46b8a8c4c16cf5f9568769b962e1d42ed202996a51abcba92c0e350b23614564d0eb680656770b8f97923cc2d34a7f3ad5d23cec9effe77128181c5a7757dc8e61e83bb25668d67d7e5f8ea3a9a258d02dea6a4fe3db26f957d67c767f69519326f980657c4134a7569b82053e86ed946bfc76cf16acf8777ee6e2a3173799e5650f1935e0d1e32e56358726d28982d62a539d4332f3d45fce3b8c50647b638ada46b4f74bed53c9ed05b9f1adea3b3aac747ac7ce6bd3f7d802a93f8b4d3db43c379122c7f3b27143228532f7e7738be9a7a443e468c070f5831d509743746f30192a74059ea37d9a61737))
(br 165
(br 190
(pk 8 22 0x1ac9179cb6631bcd33ef89e7fa24d037330d84e5cd89eee627d88f6a665b1ff9b0d5bcf6d0b4ce08a7851a1305058b9e7083d04a5050b62e0be27ff63f9af1d5f5bdae5975f715e3a90be0d6275fa69f9a70457a4d34cdfcf82e6b04b4d7126d7b4ee7d46a74feea6326315935440c7cf38c8397b9dc0cc516c3e09199e0deabdc82151907db4071e359b897734c53058bd8e0145c6b83269823ba1ee8231fd1ecb1dc5c57e701bce320e2be8ab9227ddcb2b9afc4f3ee9a871f5831d379f04ca66435abca9934b6e65139bba1a7891f5b2dfc4d071fcac3ad4dcb2b882a3a71f5505c4ce653058af7ddcba10a67f3204c890467491246f7379baf39582f0eaa83129b4e8de2473f0ae8886f382aee45cfdede7c7d4d1d)
(pk 9 36 0x8ff395c3e713cdb6ab0a3ff21b8a22b5572e4350f7a9f2875ee617f744ef39aafeea6da33e308f83832aefa1f304405b19fccb9f453616ebaf58fb892c7516ef31045bbd288d62b190b9b7fdbf5a445b28ede2779e7ee7c2995d0abddd79463c5b1dfce7d26dd842630dd1adb6e854faf50126d3fff1973b113fbd2b9abbae5c6df3a7c42afc9a3265cfae7d0f7a80aa60607b68293f15d1a2b72ebd6d27d226f0ae7921ad12c2fb97011dbda2720b68ded789d1f4fc662c45bcaa707e44c502b98c8067e45958bb1a057226f35e4d22c5cc5208e59e07b998a850298d7eff4db9f5ee9f996eab853bd7b433625e905b4ebd3ff3984c6a90dc0f02ac72367ee67ae88e83a0f83a4c0adb6eac745f3943ca6f5244de6bc5765c41bdc26f595f1bf3cfa20f30750d1053e35ef553d90742e6d43))
(br 161
(pk 8 24 0xc10b13a9b885c6f72c653f02e8955afb973ecfe23e89442d9602c39c81ae8a5cf0300f5e4771ac1c068670d7133c67df44ce1a7d3219f1f1deaa133ad82358ef7e57cd41c65e3d3f690140e891686ae1f64a57c941d55439feee6ebf82c05bd136a3543c86b3fd781ee3a8afdaa419b937fb74eb72cca92cdd1f35a9980f4251724a21e7824574d89582ff3f830e62c171ebf2befa511be7e4dc0348c5b57b5c4e2feff71c827713510585c12bf4ff08fd65302efd5257e84ee1bb7536729a2b82db4a2329badc6fbd1d)
(br 171
(pk 9 28 0xab4be8f2eb656eac99465f92f96e9dc79b1c850ade72ac4d7d8def207db6ddeaa2ae2b829af1281e8cf3a7c79e8a1a0f938dc4ba9af519dcca337a5ed4c5df9c6f8b219ce6e8632027d8c9e8d6786479e2ea772c1cf3aea5f42824437711f160926c1c14da1859722f8b9f9d9e631972c122bddc560393b5c15fcff9c0eea3fb29cf9af570cf6ba3405b60913846389219f504464fe7d376293acf3f9dcd78649ccb89e08c84f575582df3710dfe956db4696c16f3ccf57d93ce871f36f366c7b76a79c4fac7107be77f8b6d4f25f2e5dce44e20272c578466245b7f5333eb6a35092bf7a2147e883e5623cf59a825d57b0446bed1abf26422ddbb8977329cfae8c1fcaded914d9c92265c4315c9e0fd0db913d5c573fb89e5451e7ac87cc0fb518316ac886ee3532352b3ca8fce0290dfe3254f3a62a452fa890aae4595f9113a7567cfec337635febfd99b942576d1d)
(pk 8 26 0x35690b862905a875369d3ec25e71aabcfe3b8599ee443796071a9cbf5bce2d81c177f69a30764b3c81d57692cfb6f6e9c9e4a63cd195816a8c994d33267cc0e0b02ddcc3729a38b370ae3a055b86e8d1dbfcd769368b45343c86af41e1524ca6b17148b48163f7e67bc485d55208d6272de1a3c369045bf389f48998ba7c51b5051aede1291e53f3994f38bb6f3ceff7a16c6546d2ee0585f13c1702bfb09db424753ba68ac5e82b4d1194ea028bc88f3de97b55e5ce7dfd82456dbc9ab1c9f627bc8da55aabfac051ad8e1f6eaf5cb99f0d6f571c56a24d73f371537a55a1d4c358fbcfc750f3ec7f3565d7e35eee459f7a4f22daa69b96f7a27ebf326d054793e69a26f)))))
(br 135
(br 153
(pk 8 24 0x1f954d6e432981cd79ce9254f9edeb11fb7b4cadd21a870a9531710da48695e0739c2b67c1d99aaa4b51b53e0e99534e6fb04dd52866fc757719442e58de9b58937442db39c9a94dbade47ae9fd9d0a60f1358d7e0bbb8ac29aac6b539786f1cfb5a98ac1a874da2f2f15a1bf843570ce932a7524fe4a07a304d576892ac86a1e4fa7e633ed04270a05139aea337516773ec577f5f89c7cd784ef45e04d0dbae66347956b7570c9e07770cabc26aba535e2dd5d3dcd772e92cee35ac72e9bc762715c57778b54c2f28c6f0395e4a159f84d6e02dd16a6ce72ac766bd53478de7f253bb9bc82f039da152d6b12dd72d25ed16b45b28ecd497f249677518b5625366ad203a5b145)
(br 97
(pk 9 27 0x351a91e73386d0c5a8d44563a4f71fcaf738b7f8acf3ba5ac6a9bb5cab0743e6ba8d6eae0f8c76a896f4bd0f968310e7e69410ac860d7a5c407062b0e855a864de0fbec794a3cd14394c212bc56bd029315e0f95c1df83bc790c9abf5125575eb18ae0673013f935dc76b2a1d3a2babcd294334602930cde8ae3a3ee8947ce156d0e95e2d466d168aed20e7380f6d7e57c0a8b8e6e8a9bac36201ccb8ec603793f807fd0e36cca66bb497e544fe1532935feaf048c8b1ee5781d0ebb5eeade037fe2139d82707357f853b169f683a050b6849a280c5581ab8d53b6e4322cac5721bc80cafe72f5e74fe4b22eaa4124b4d09acab13b818c72c4ca868ee5739c43fdce71d15deba20fdf899a3d5d7e3580956150c95ddd447651b17b5165e2aaea3ab9cbd054dc8b53)
(br 90
(pk 7 20 0x49f8a677327d9af21a390716afa8934325347aaed29b9fe3b067139eb257c84e619e20e5892d0c816a2b9554379d37519b57e18945f326075c4eedd4dda48681c58bd531e74bc65f90a9af27cfb26a8abb640879ab929c8b5fe1bb65475505ea654d0d4df5454db4fd1cacfaa65ac9d2778ff894989d63d92ddce7f4840427244a54c994c738fddd1c528fdbf1f)
(pk 9 41 0xa3453779b54393ecf5fa3c0e8796344ea6bc561788a0bc14f441d326bcafee8398a69430a9946d1720a2c56751c503854561d516a978532bdab96642e9222b9c01172e18a2ffadea51f5e3dae5a2c9665c43119160ba2ab2e3a8e7ebb2c7b10fee596d25a7eaaa765e34b75156faa071dc8a2f1b4ac2b690bd25af3da739975551ea33a904569222b51505ea34bdaa757a9056eb1e8865daa7c433f2823fb524f37aa8cf59f88b44566d1d57a90c9a46476dd35e2d3aa5e208e98a4a43a9bd08a4a7f735fab90c32ee6cb0d27c77f6bd4eaa21f28222d64d9a311774564343a01bd79077d3527e82d75f571db7524bf0257d8c1357e63f2ae850b8ac826dc5994ea257978915da9f7885745a2bd4d0c56a8638edb697cc622bc8c5056e89c2f158d7ba90d7ad3520c6abd086d4869957e9d0619d23f5ab37013cddcb95c19b4d597c2f4395f793148b41366142a05f173f3568cd782fa23f6a5f632a6e6f0037b25fe72e0a14fa55815aa61afb6ce713916a64dde29628aaa9a9d464b729afc0c7de7))))
(br 153
(pk 8 29 0x228cdb8d42d3322dd64622a3de44e14ded1715d0c577f602437b66c074622e91175f47905dcd297b9c714539da4645e518b4ee69170cff4af1152d885a172538a77496073786402d50a912282e5792afc04dabd2eb889fae9b15fed556a7cc99ab787c769b5e904fb22d5f20815b95f886ee39d60be6de295f7d02f9b76894b4b1209a9836244554c4e7d8de066a4bba7f55e56f57cecebac6fc58df8b6441d16d25a7e07904862f7da5333cda6214d1b2ebf10bde2ac4b54e769478d5fc648fdbc989fa66ae7d8d6ac81c828f5e9742f845665)
(br 119
(br 97
(br 87
(pk 7 19 0x2be3ce3125b8f6a0221bc418efc34d39b9c35348251b10a8cb83dd3546564ea8a3c9a076b46a83f16eb934da2b06413a8ec4378a74ee65d5e3b914566b03a6f730a80c564d570a70f79ceed50ee8914bab175e5e75c0a069bd4ca32d)
(pk 9 27 0x1741acea871bd3f13a2893f55c175cebc69632f38ddaebe2b12f6b3a39838f73ae75e3d5e33e2d7c34178070632631e731ac63c6b21d09435bc82a99349fbae2f0a7c3479de55bdc3442a986f75ac65e4bc57073b5f1420dcc079229aa643a082f0a8deadf2f27e7603877ae31ce811a8741d4fdd703496b729996072b10404dde6adffdc581da8fa170d06adea9a5e9fd7c5641438ed6efecee9d1f28cae055b96b0060f5f492bd3f0287b9dd3a2bab7cbc022f24db8edfd8a46c63f16690a62f4101d4c029d2b55a891e178351acfac41bc068679a10743a89ddcde2bfb2088be663105db5235c7545ade6df5c6ada75cae45d500e0de2a2d623789d5bcee871faf9b2ba3b0ef5f58bfd0f5b65aceb7f697d67d6e05169ad519d3fb2b8441781c04afff6518707cf580aed6287091add962b2cfce9527670d7500d0d1ac5a75770b47b8056af5554e287c2f4799754e5e02adcf2d335cc1aaf986a5f1330354e2f647c8ede76a8b4a7220dc9122fc1a1b98d85bab79d7f))
(br 90
(pk 7 17 0x26f534dd45ced90f8c885cc0c7f48b06e6d4aa8fa7ea207d7ca30760dcc0adb57d46d7895f24b97ff8b49782f32a99b4569ba88187c4ae7023883853af9ce57a5ed37f90f40a9d4a2deb83ea99533be939f5c0e978751f9b9fa54f15d9cc7b8a67769bfb10c582f1cf2f03ced65cda251f0c92819b5d79d216893a07fe2d1d)
(br 83
(pk 8 25 0x792b7811ad3339d0a62ee982d4e6765561e01210e7ba075b9973a92b58f1440f13748a05c248ff87e9685add7f8ef544ddaa1a228655cfb9f8e20c072f43cc543aec531faa35154fce57c1011c2738840baa3b4935675c463714a2754cb76aff6d128298c9f7bae098676bee207976321ee04b59ba9fb9b099f375b4425ef6e23ebf24bb910dc072d277fc749d1ba64af838b26b0a7e39d760545aa1a8d6ae028a3541cb47eaa75928465dc5298dfd7f9dd67c422548ce87725531f34c3ab7489b205cdfe2deb93aa99ceaf8fd1bd840f16b0fd133d1432e75d4774be3f5530f9088a5733ee63ab4ccba500aae33e79f74eae5c187eb4e6eebe9)
(br 48
(pk 6 20 0x692b2b8c905fd9e1d1bd0e6d6a9eb1fae0814a369209f6a2378497fa97110abb869b4f5953c102adc087e9687f3c8cf9f6d31ceaea352b7db7f8fec2cfdd)
(pk 9 30 0xcf457a9af71456a2178648aae872c7064f99f91aa63f40145030bd534dcef16062b314764f80505e747a112bced1ccee040d251e33ebdc2f9157698192b28cbd530322b57f04b3a45f1021930d9115ccf99e7c8ebcb28c3cfc6b915c56e0a67916d2cf43b52bdc1dd1fcafa7bc89fdc9645abca9c1e6d643d4a057122e111080dda22b19236e03c973c742b8147c98d55cf014cfb4d089fc57410e95e1dbb5baa9bceda22819688a7e8a1020f70b41f5f33d6b2bf2429a51ce763b908bb1ee05490ec88e316cb8ae17a6e1d48b7464f26ebba1c326ada4899f7f15f45351b7c4e71dd970248d1389d9e47eec9a4650f49bc96eb3f4c1c22874c106fed625ac8b9d78a738845ab3e50a752a883a4535493689dfc258b0eb6b33ccf85b6e6d82e1a928b081486bce7ac371db74cf16b6cfe4a8a22c89e71aea6379569bbff54039136f14de73b9147ea1c45d29154cc551a5f1281732be7102cf25427a5f36b0b4c76a4afb481e923fe4fde50f45a5deb8ae032aaae8708753a8c4dc0ea71d12d550e29c5895345a488bcaaa1a67a767ed528c76f3a7e97cf2d9eb9bada3f4d346a5f657cfea2bb34e4b231f)))))
(br 123
(pk 9 27 0xa318c0daa6e8f34e89cd14631f39f93caaa4bfd3adba13c9e4c572090c1e2879ee86ac6754dd424573490cde9cf7432e5968ac94a1c261509376db2e6df13a9e54418327907a6158b498a2064a8a6a0bf983b17945a89909263cfa38beb04516a8f0bc3a60b18c7ba714e89bfa2b19115abd46acb80f92434dcb55cbd26fd76aa74aaa19f6739f865aa88fdacaa61d984cfaf76a98219a16c9c62cebdd84ecb9f5cc85dd0ed8c3701f257ab71298d5bc56a997b769b9c4cbcc646373a139c998fd2565c6dfe70604215eb887ef327a6a413f32f6dcde218144e50b2f16d375c8af157694afff57a1b8ea5725dd0052bb83e02c66a908c6033a2bb9c198f48a755bdfd5139cec9d2d130c8b49442378986e3b704f590b4487cc632bc91d438a8a018b21b992a4b6da626aea21f27642b0d018ac2ea3aa4e8af467ebd078641f356988522fe8afc79930bea7418dbc3441f2d1339c7ea493f36b641e0c96b7798f3b53689a1bed53309435f011ab0a51fa254500b9d372bfcce69d920eddf4cb726731b57b446435d4d37033e83c65dd7bbd2eb)
(br 103
(pk 6 23 0x13a3ee6f14ee55884a3a788170f71cfb0e8a65dd893ba75e2884087ed7cfebf0fd1378932a63f55e69060fd733f9d78bc52eaec0c2e771369a50ecff223661542eb61)
(br 105
(pk 7 32 0x13410a36841d75bae37839f69b85407b121fb6526f0e10aa7362ab1a1bae9dc7ea6b96f14ffccead321405fd59f4dce778a927f79c5c54c8a178c9aa84ae4bcceba5b78d46f4381d36f142f2292f331e692b34c2ecb946f5843e2d)
(br 115
(pk 9 33 0x8d1a684824d5f8850f52ab29bb8e32855eb96877f5249b45a4b3ed596903882246e3a1d0f5b7b75fd05e9a9172c09365a3b008b83bd2a99fa0f721aa62987b830be6d0ab3efeab789649ce12d0b7c88d065a03f2c7d579eaab0c4e912bac07bd25e824bec45ef2c5c26ac42e9b02bd693acaf8721e81f0892f7680d377e135458cd28abd3f416a53be22a796215d6d9549dc65fd91f1617a441f8a0180d2352870f758916817f0d7747f715f80cec5aae26a089b0e0a66a642de2bd1f5fc453b01c90bc4d7b5a3c95cb3d6738380f49448a3b54c63d29b9fa21ae9377dc8a2597934645c4aa90b80ffbf14eb925b96871fa03076ed4af4b125af14092f1c465341de29fd53e397e07bc5d880f4328b06037ac58b5c9bc4d0112d39c02211078aa7fd91e42eebb487172a64d3ed45ba519f9fb1a2fc931635914d01a56ab49171e017ac025312f8fb15e88bbb375f)
(pk 7 31 0x3a6d2f2e9f6eb8ac6f0baa6e5ab2d2d31915c922f4dc9b9fa2d3687d7ad31934d4cd4a217874bb75eaf7e4fb6ca2b133616daf13474ea3b4526db493d70f9aa34ebcdcebbec9b14cde58b6fd20af7694ac5d28de4fd15d2fa84bb855369858aee58ca5e3f46d2acaf0e98a2d1bceb7ddcb22dd8bf12c63cb17726c5797bf8f3974c7761f0bccadbda67935ed2559b4d5532b83)))))))))
(br 172
(br 139
(br 63
(pk 8 22 0x22c3e458b66278f8b8575502ed4e4c3ab02ed52937cd7fba36feb190b8993e20c284c14df2514b8979d05c9db40f1b45b6eb98979ba145ea856f3956f25130d942ec6e5c6aff613fa4c04278b318d7e679e8956ba4dc910b82a66434ab10bd4fb5642a6bcc4f3eb48a884d7595aae5cf2e7c87b20fbfd85cc4c26976791752510b0281e38aba3eff58d45c9dd521bb8c66b95f02e2559c65f7046bb2a4631a5ca9430289b924c6d079babb7a133c809c82f84c621fcfc5b279cd78c8582e1991628c6d738938c73a2105bf389d2e35efe84ccbfc970345984a655885255bd3aa101489c89c1431c2b9ae8d74892f37d7)
(br 74
(pk 8 22 0x30c4593a3d5803aba24598dc863274af38af0625c06a70962d3775aa93e8b4970580b5c4de7aa9c2713928c982ef7365e7299b65126bdc5aff3ec8b53744f5c52632a2ff31deafc92c6b9daeb4dacdf29d4dafdbb84648d5fa3d15a770c0b395589c0b3b46da958ebf69d2aceebf2691d52fc9702d425a6a2125d298a76ab6fea7523b6bd3e85a4b9d71a259248d6f25f6ad4204aa8db0b27fe011b7858b49b7e05d8e018b28c9817c3788ee0f7bf324580b184c9c16928373d7129364d1abf43)
(pk 9 28 0x1066e6bd7ea2c3e54e4e4def444f0fc8b970a6f20cbc89fae9bb8a1725dfd6e9b450a6ed42e6e85938271f9ee1a93b5c879b614329385d7c886bcb9734f9c774bdcc4d6af3d546579fbe43ba66f3e53afded2acc31f3cfa4712651977d63517323ce3e1732aa5376d92e3fc5b65221247ffa9b4881e5d6abedcc4e7ec4889c7edaabf655a7a41a58d6aabce9f0ee653721de40ef4413579c4e3913a1ed5368f84ffc4b9e39559178631f31adec78ee378c22744f9cf2910bb5e5e953cc6f6d81e7d31464326d1bd1e7d13268f9166bb5e369de140cbb8551fe7714412bcc53c9dded4782d4237b6c9a853ea7d2222fce4ed921c48cbda64ef39cc19b26f117e76bc999e706653a9922d23376a0ea644e4b9fd7d631a6898f8de79c65a9af7327c0f72efbe7c2080ddd63b8efb2fe6ea31bc0b5587cc89af09d3e175efeb0d7f9c6bbfa5b7f817367f614cf3b9900824bd03f3805e799ccfa4e45b922c4d7ac29a33c4cca0b7727b9bce0b5e45b5d5513f5213b68668dc7fd626d7f5f3fb6cf2855ebfccf31409cf85e27f5c0f42a44d266cbae645b197aab5fa140f4ea84fadb03d4351)))
(br 153
(pk 9 31 0x1e6f5352595edb4889a412bdcb5ac02719b0601bf0f872e2ac9ed29adb033d6769d3f9c404985be382e26e20264e700f45c231bd2f439dc64e772c271e4cdfc0ce79815360bf1ffa16b1f3bbae561fe3ce49a1f00f499334ba740a2b014dbac4cc2e8b7f75f6d8c8d69b266e7032ea740a7f1585e3dc770bc842085cd407939d7a587d7e9105e974d0296b39cfe2b1ac420b839234f5ceb9a811ad2f1e78e9b08c43357747b6c738b6266d13a6cfee2760ba08ee0a2b4a05f99d72287c974dc8ac4929cee389814565a0116904230bc6487999aa8dc7478d5460520a510a74e71315d644b843b83d306a258f05a587c8235aaaafba835758d7a605490115916ebcab611b69627171045e36a7c41e5c5eb5bf46d71dd4277d87da081614273f8f805e47f105dd0c776de8b860b)
(br 181
(br 141
(pk 5 10 0x1c4946f3b99e9265c2679583e4ce29a6a937fd1a9b)
(br 135
(pk 8 24 0x60bfdcefac4cfe8b13765fda89c90b1ec255516172724b645e3ee5c6d704fa06776de177f60fa1a17ab6a96db9a8d8e13a5f42b642f6dedb793cf5b0ab6ab27c0a1d7e7104154567dcd9e017c49f6d35165391e82e70b6ab0fadb49c17fec1b4b682630b956c2b583596d3e47a0f48ddbc0bb693e9b8bd17aa08fa94a7f491357c3e8b27d0463014dbfb18c14ca57f6f0ff9c4b67c4179c5bc231814569ba662fbd12916c62d81ebf3fbfb730ba85b789ce7430762e8a3187695c44d24fa73b65b68b75a13a29f60359f8d5d)
(pk 9 29 0xeb87ff13ae7655b74fd4d9343218e2fce3b07cdb21fad723c2341159d705018fb086af9db44e413af3a4355f0a8644e0d1e6de75012b0ec56dbcc6dd1920aadb279c7d67e8acf38bc3f56b3a8fb90180187157cb25fa9f380f151231d7dc73f45d87b68ca3c2a771bc3f595334d8534d03e632bf87c56054eb0de8bd459079a18273f46d06177aa28af9c702774e9f542ff72cffd7030283f7ae4aff1bd3a7772d44ab3fb9db641399915b54758f8eecbb4d367561910e27e86d3f4b6fec0f3aeba7f78a16f96a1e6ff1cfae9a75eaa48aa465fee5ec8e77539aac0a73454db6d7a1f6115932044954daa251273a9449fa6ef3e0139b6ff603b3f79d6cdba20f93fb42a4a36b29dc3f6744f85ceb1e733bbaf332895bc761df5db68f1935e5ed1f39cfce9c9dc2a014a329cdbe7654cd0b520ba8cca1f28e75aaa322489d6f3bad25378a5eeb6f16c2e753af2233e0cbd32a19466d5490c2e8a20f42f2bcf)))
(pk 9 32 0x75d3473eb833ae255780a1d7bb644d7f71627d045d2bf8cd832af9d3fb0ae6d97135fdc88a5bc9051e75fce9d51135c715a8ea9fa15a2d564963c8e55e9b90d6390d79cee75069d72d5532e97a4482558fde7c79e6c9a3bb5511f2fc3efe1fa75f893135d73fbafe105b3cc3018c68b3fb6f0c0f44c4133edd15b982c30e78cbffce2b268c1699da7d03d45a6e213a8fe19e77207e8476a27f5fb898c9c97cfad533ee6eb03dd684ea37acc26db90ae6c7eaa772f2225c0613e1cd8ac75f11305923cc4d3f42de7ec8970c1dd27bb55374172eeb54eda3fbaabcee5d373cc28766eff652c8250bfbf3986ea49dd25c7c7933e7130c9caa98d4b6a2b1c9ae278b59fa6093e4bb5764928520bce65e654f160b8d364eb52d3ddcb9e4d99179ea48734d0a26c6b921c0cbadbf982ce79e13cdc632beb90df63cfd7733fdcdc5e7698c9de359e0b4d87772d4413c9562779f0c438ea56eb3b8f9ce5ee715f15c680a4b04fbcfd7e62b0f9fa7f4887e93058d9938671b1cdbdcba2efd8271aeba1a55b0b3c5e2669aeb9ddc72e956579ce178991784cb82d14037a17))))
(br 192
(br 169
(br 97
(pk 9 27 0x285c48b454529b8af41d31cd48b2756f0eb73072acdabd7156d0ebe39d7d74d686a5714dd758838144d291bd5bc246a7593329a0829aed5b25c2f3b839ad56f3516a4b3eb578133a2b71a8b14d3a562680e57ab78ac08904b91f194562d3965ce6285d6e4e78448eb01c9a17a555fa667765dceec735bc7212159d6154d4a4723dce2ba1af145a09c5b455ce8127e5f934745aad9ad3a95e65c06564bc88e34257a7483fe0ad5c427b5357a8f7f8cbae8b4eaa169261ba075f14db60978a21028b4b595ee5fd92e285c8a64bbacbabf131580e104f421383a96a2754dcfb70402a2cfd1af39373a80a536a22dd9b2266a57a7ef398c7426afce8e35bade0ea08c77a1332aed624b1a146bce0479dc9f59b5c75d914d53f0a6630dce72d6d75f97f2f89d1e02c2ff0b4984e747f0c039d716107c25fcd5852530b)
(br 77
(pk 8 27 0x1f98b5849f49add5ea451a59fbf399fc3ffd0276c4da11f96a5a56ce51a1f6d9d5d673299222bbb81c9a6a75811a4d41d2e036d01ff916e705812058b4232bcee7525d42077b535cbbaeff6972c864c299c81c122d9cf625896b2841af7059f674e5ac59735445bf1524ebe8d0a76cafee8b40dfe0395641bb0a6271f352357a07b825799702b6d7e1f1680ccd3a3aced7239608edb1c30088a4c4565cda5483209aaf5d73f87c9748a2dfe75e1)
(br 67
(br 227
(pk 7 22 0xedd14d23cccb976e6692683810f99e4c770ec688d715ed489e1853adeff36dc93775c3eff013961fb461a1ef12170725d62d2ff39c20ee2fcdcb32ee2ff61037f04d239efebfd86026bce87d83a1e0790c8a3ee8bc84b80c6bfd84e574432ac57f5c24d598c2c57ef477023526ebb3c37e187529b3d08d13903c370d534e2cdc9e9ce90c9e9f9abae727d65b29)
(br 207
(pk 7 26 0xfe4b80f85fdb49ceed42db589cc19cfcdfdb9606d5b486e73a84862d61b6c0aeb32e57c526325dcc5ab12db03dfda6e270290f898605fe722b008d748a4eadb32e2b399134ce83af0831e4a42f690aeaa69e64353f03cdad534a29fdf5ca9bd7fe78aff301398d02ed4c55548617a967dbce9fb5504630b)
(br 237
(pk 8 30 0x116c0729dd8199738af140342e2046d681bda8f55f14c554088affd2bcd389e1ae7c79c4acafa6916ada75d671005ddab9ee481101ed5baccbb74cf2b14ce71cd8974970b93709cc06f475ab6572d1d6cf2e95eadb8b0ff8c6023ac19353a3e679ce84baad8a665c5a577f9346f262089808480edd030115a75fe65c3e058d15e0868bb6aedd704266f5ee57ff249ea2a5a6e133674b525fd53ec092720895f1af39ae0ba08d722994ee5d269af5d89daa413cbce0e1f59f6d474d2af80de87594ce412d220ceb08fe18aec2a2d58585a65da55f7332963863b85cb6368530b4d06bc0f5eeccfdd1342df11f3929)
(pk 9 23 0x6ee7ab609489ce028f1340f267f007539f849fa859c1bcc2eb2f5c2849b756370680b08b8ce0de65c1a03c6ec910f95205c9b7fe377981809cc68aa816eabe4152de71dc9af735d1a6a170e8c3423e2edee19867f9a8baecc2a243cf1e765d232fed07d9f6267b482408044e44696a37bda0e3285845cf3913773589a36e185d26127302bd5dbfcfe46b915f076b80e44c3c27f40586d55ea36a4162f586a73e0442b91474417713a44d75e84f45aa35cfebb05a34531f23d62d491ebec8c32eea4b7c405fe6bc1ab62be5b964f32e25c06c1e9c613ccf1528932b6265301b0e3cc3478b81fc32d0d70d3465d58c3c2026a772e8a69d5d9af64684f15c54cb9345b6239c046f16a3c9a2bec58629b909c682e5764643208556206122ecca3ea28d33daf489c40b5628e1930fd9940d229a1550be77392975))))
(br 57
(pk 9 30 0x636ac2ab9e4d589072b9ae3afae040175be933292747d5b5e8e4b57e269300e022b7229298e5862b39c5a031a2c5dd370b90c4307a87980e73849ab56f2edceb3eb164657ca4d778ae658b5efec122bd20132aec860932eade63158b4639d4b8d4c3d2ba0380ee49772c3ebf158247205fc0201ca59e4cd52298f0c277a22dd99e3e679cebe29ee807e66ad59c5496e5abc6eafd2252c0f3998f170c52baade67b2e5dbf857c309077d5a89342f35af9865332ee44224c3e6e70e2e7933e76221809fdb67265caeeb814196caf99fba4ce84c37515934a92c59e751bdc349a2b78b16eb40ae522bf2cf932663e5d3f92e2dc24cc52c216dda93522a66b12b138afe8b45639d7ce298c5acfc33a877a97f62d15a5c450785bf68d574cf65c0c436adc826e6bb072bf1b591cd6f1c8499e29ce812262b01d22bffd25c04fa65d5975a7d9745a9d69c2348241dcb0356f4e8ac4d845afe3ec29a35860eaded22b03049feb6610b0981e2d97752cf32e752ea74fe2eb92ef4824a38604d894a89)
(pk 9 27 0x75ab6f12e385516042a86edd00fc4e761b773daa578534b80e44e37a61df8d7852cba44e4d591a74865a03328b5863785f09863c2d4e905628f4592f1a6d8b4053a4c02c34899725c4d34dd33d85c53a20bec09859e3e00b087c1f2cc30899eed13b9e32fa4eed5b54ba630de2c1fac8eb579841d73227f52e2bc077592ec25a30f7799163eaf73ced26b55bae6072bd6272910f949cd848f72fe30f8b75aa6d159fd86fc01e2039681ebf30f9c6cccdd1325cfee6fecebdf84822457c4b93e629b6c3e30df5f139d892229720113ff0a5fc732614c24d7589c9fd2389e01285d726633fa45feeb5d87f43010fa4418ff8422c1824555db0c91c2ebb557a8d36d49e2837456aa2c8b4b9765232de87c4f3c30c0a344ca613d59abff275dc2983fab0dc18534b9521d03d7c9d57eecbb3957d86d5137f95f4b8246063747b2ce272d584804e5ce488ebcfc2209d6ad85c9aa903b0d1a0914b1ba8eb3ec5201f4abe67e1816a9da9133cea3e3affcba01697f30ce4d587f3f08636af3da4bb3a0f9a9e4242d45825871a0123a2ec449d4f217bf5b9752cfb21b55e74199c08984c25b5f9fc5347934124ceed5b0b)))))
(br 171
(br 123
(pk 8 25 0x565e715b76ed9181c17e1d2d5a6e78b44db2d9f61f0e83ad49b977e765c47f9c3eae6cb566bd457a1f629a4024b766decbb986e630b823c22d3c51f6a95d4644628c5ebbfa18e14d12f7ceaf87cfbe275de75132ef2508a4c6ff16aa4299d6ab65c5a49c02b970aa2c3e2d573ac234eb9bfc7ea3c4eeb9ab74f22be9451fd7132f3778979c0f7a9d4ca15159e7118118ed64dad24543)
(br 135
(pk 6 23 0x2725a2bb268f93782258d4ead936ab4e8abdb075a894157b8ad1e8ffb2e24def451f38acd78749af23579cd2dad72be9ba4b43137bb1b5e4fd3481c43f1573545)
(pk 9 34 0x1ed0779c3a6d3829408439b9b9a88a148ad94afcae56514296d9e8241544ffe656faf87c95e57a097abdaa27dafc0e75a4a7adb35692ac1d776a20a5202ba80bfe1f4bfa0222ac55bfc950fa43be705594829cffc4be749014240ff9ebeb3e4dc5c279e722a7a5d497aaec020a6bfd05c1d9ba1f122d423e4af98d4204945ad5911e7d25ea1a8b54da4539b54d9e7bf158eb4a351f6d9c7fdfc1dd1799973a956d2a27f00f376abf5d9b5aaff0fbce4e3546a1f10abe65d36653cd083fe721abd369dc65dc45c2517fec35ed4daeb96c051d2bfba1182e1251571e5b6ba5279ec44f8465cab2ba3c5ab15d9b5d756d443ebd22ce8bb1afe25ed1229d791e6db3aa74fd0ab1b5d5ab617892528ae88683f760ec8fce574bed93ce6d75de4c2317ae0a017aed793af51d3ae5300e4e9a04abe45b5c4d02259d09e553143723f6ce3a40569eb9a44fed09c7cdb3ccbe3f5144a1d4dceba6ea2a59ae0ec8da80ed26a9b9ae8f5e74329645a6c74e6f3a96a9d5cdb97c50cda495d44fe3e1acd9163edbd936d361bf5cd5eac8b9)))
(br 173
(pk 9 25 0x22c043f1acf14de71e7e226b8b2e3929899e7c30752798bb1f8f134fb4f9ae55804fb4954b9b6ab9af1cb8b9d1076f46bc9bac637ae5128a69b5d7c20b58762724ff3cca54f32c4eee59fc3e2658e18c4b99941c72c3228a02d5f1367a2953453d6a904fb0f84f1a10aace22c55d14e4ab510507e4457e651bd2448bd7d92ed6256c2e47d88e4fd0d6570bb683f862892b27cabf3a6667c886d9ba2dc45b589382748d8a3cca8a16b2b0bb96b11157b9e2654af43f8661e105b71dcb4eb6ce6c44d861f36934fd24b679f6273fafc3e911fb339f8734584659b809af2693eaa9377d8af1699a08a95ac42079f6bd39c8add19688da9a771fa29807562617a46198763844e262acace24d49e649210750416124575c5379d593c9dd3371c1cd3c4afabc0171ec64472cb9cd9465fe8afbb0ca3a038f974535ea8a0871a110814d6b92ee10dacbafcac589f64b8750e790201d59942a2981de7138ac2ce65a116417362a2ca73285491bb71ca257f3a7f139b)
(br 179
(pk 4 10 0x28bce9147b8e571490c3a6b37)
(br 183
(pk 5 23 0x18482f39d57a87baf1cd171cff3767b0c520921a669b2ad3f0e95cd46f)
(br 176
(pk 6 26 0x6d753eccb9dcb127488fb99c52e3ed3e02f5cd3b247fe41fa22c5cd22fb25c0e9a75e2c193f481eac9976ca7a62baf7a5ebaeba7e8a5365771c861d35)
(pk 9 37 0x84bfa5787ce2945aff3acdbc34cccb62bb6cb74da629973c8de43572eddc2a07351c80e12797f8015f87d5fe235de472e17855da24eebf5baff13a44ea65439d76203b2e01d5c5fab817db864fc373b93354d01ceac300947a714ab5732ee595e0a277f9d69d57ccac303d88170eac8ae7508f577acea7d67131243ce8639dc4f63a40b497fb75cb35a8f613bab27539790a33762759fdfe659121cee0b139fd5947dd8d49d544aba44fc0e4354b5479dd5d81e716d4d2acc55148ab90ee723eb201771bc4d6bcc2b80e3acfc144fec70cb1271cc8b74758f21a431315f982dd884fda8b396e8c9e7548b2e94cc6f5d854d60fce1f13dae4f20b01216027d0fabe1baa4cbd890f222bf34be048992a6c0e86039624e93cb16a0de0eea9aac8e8d30ee5b0a3c09657b4d4eb4886f75038742a05bb8998a79eb8651d67e38ae6ee61994ee49916c89c3eff6e96f486b4aa86fd6c4f314f21d0aa3ca35bcf05b08daa6d0ddd713a757e3a9332b13c16c3d2e6fc854d236935d78a1d441cbab8bfc3ebf78961b8fa50ea23af2ed95fa5d6e89c2b62629e4fd4520bce8d)))))))
(br 123
(br 139
(pk 8 26 0x284c9a5957a3785d335da2dba2d15bae6f90381496c32a6f4e4373d6318f8af8fe9b744203eadfe6ac64b4d316a50b5b50225aa6d40892885ab56c5abdf14184ab84f146684c13e8303c0e15219478e38bab0c8b99715cbc6bdd76d90cae6a177f994c62d69194cd2e16b560661d232ff32eee619334c8b2579dfe1b8b40f06d263109dc4ccb9d937329ab56eb85c562d694cc2ca278ae2716321b4b560dc70a9fe2e2b9212e01e072fafa575ce5feac9971d8b5253369138f)
(pk 9 36 0x1f0ab6516d7f8ae4554815ba9f92e8b5708c6616ec2bb6c1e4add25c5a41b11841b28dadd7d10474bdf3a48c352f69eb7fb521944acc22e10f4b66b4e779c23bb3ee64566f00fa3c708aaecb8cb8bba2aec605bad81e32ae65588acd7b8e9265c86eb43a379eb01b57d8ff54a4846b15732ebd619943a2b0b8de43d91af5c6d1971936d48947c86ebb8f371dc3fc1b5571590c1565f4c1a838acc67dbaee390c6a66a6b21300b0b93e85c072d6de9990c95c73d63bb2e9237bff561bd869987c5656c1a7f1e085a14bcd46b1332ca153e866664ccde6308c6b86397739c2e408969eb158055bc975eb743f7657d426a651bd3f0b8ac23318b7ee3d4d47bd64bb57c97352b9853a8ad31685d280e4dcca180f2525f371dd8d971d7c21f5e99713168b59d946ecf59ce57f8219714ca7acc78077725d63f4c33b8436a015aab9f71f64602de86a64ff4a928b15fad8f95387ce0c2bd1aa864d45cc39f8d5838f0f6bff79c64971347f5c36cfc860f3090d24653f2b7fe7272d3357510ff77172195cd665478d6a3cde8a356db3719456d5bee9bb9f4cc0eebe989b81a4b0ccb8ec2373e955a6aaa1eda415d9f69f9af79cc67ee9))
(br 119
(br 166
(pk 8 21 0x5da8805342989a657601a20137838cb8f5a20e92cbb378afa6bae1c42d1e59467401b1d20934db9be2dab3619fc2168283af24d8495f5bc91dbfcad8f86b3d57e746a496958a2ac870449b252df490cf264f2140545dba486e192d6e8edff1e81d9b6957ccb5d9a81c9c4dbee3a0923d5da6442bec629b5675cdbfd3a02a5f0ec880e3dc9b4a4daed249aff43f10b42408303f66b033c995b5c4fd)
(br 159
(pk 2 1 0x9a0fbb)
(br 171
(pk 8 25 0x28b64fb04eb78b13d09bcd9a2873b8a2fb4dce88da2f6a1cee11f9c2ddd8940ec646aeaa4d907824749ba7cd728ea8a6d250b49f58b465dd8ed3a1534aac7d64de915ffee1a57ca4adb7ca8464e1b848d60eab684d2779d2247996bc8625086943a077dda4eb15e770934aac79c87a542045734a3d0f4b2579c3a2d919b28b4a47fcad85bbee2dc7a8a440ecb7b562ad85bc766cd9ff0de1256f48b6be138afb2dab25218b6f6a1e9b8941e6cda2d2913604647611a8a75a45a4dec94bffc8cdd0af9d2ad5f52cb785324423e57c0e11b56d2922d0f886ab4dc05fe0f79d0c4a536f122c3edb15f1e03a96ab697f8b4270feeaa70b5)
(pk 8 24 0xbb979dc3a92c23e9a9a0e4a4be8945b4c303dee2765e33e3e3db479626c39a774e5d2d91863a28714c744d776a0a744c36236a8b0a756228b1c224d3b522999928c39f66bf54120a69da2560e9366e2683acbb09ce654e9dc6a157b537324fbce873ecbb4e87559159f745a412931e0f83129a77369ae917f9ce255ada8ee9bea8af94c7a74d2d6826c7b53280e56d57f9ce9d3bcbd0e350f994561da214cda915ee0ecdcc6a32413a60e89a65d1ea214d5d1b2f4966520895aec29d21499438244a04573507122537707e48ef3737852fbb4cca7da35240e4d2a53a3155b69039352272ffca63b2b605a82456554d4821d0dc65df63ed5d915d3f7f8de6bcab5158a48b5cb809868151e430a475b20f0771bc9aa22d304c83a1c13ab))))
(br 159
(pk 5 14 0x1247dff80b7f873731a5eac89ad227e20661f9c9bc7b8e299af)
(br 166
(pk 5 18 0x9b510debfe2aed5a68a6ff352a45c0d1e0224c89aeeac995a50e0913)
(br 135
(br 161
(pk 8 21 0x9a6d106f53f16b16d429d46a4d11b4143e9a153adc772cca99a84d6a4a7528655b9b28944a6e70763ec6511bd7a436dcbc29b44944a1e2b1bc1c35bd0fac9bda92da270fcdc149ceff219ae92db7e16d5f32c0a0c134d4bd1e9b97b44957e131f6e89cc6063a25ef6b51350cae039367e26e5e3e354fc56d2a2f5852050e9d6da274a64b7a0ac1cdc8b2bf7a0f0da3ec60de9b8fdff1)
(pk 9 32 0x17ab75890298c422d7b6dd29a7426286bf5b0dd1add0fbacd237a4b35efc9366c4d7d671609f4712990cb41f28931bd6ed2409eae2f688de0f0535ac9a2d2c494bb829930df361f6e9f45a77318e8da5163ff0d69bcae99c78dabd9b8d20516932b95ea9d3f3ea842eada3cd7710fdf8771bd3751269f57e214960e73a751effc2517f9ad888d6a92d7e251f6db0a4865b50fb74ebaf82b57d095f071ac586b9da2ef42910bfd7e636caa4eb56c0e3a614e968758f95c76b64d7296135e12303c0aad946f537458faa23a5baf43e9d549f51adb2f62da8d4ab5eb4a1f1067101d453371d5f1af16e2c2a945e49a92ca64583c7757d166f4dcfa4ddf816eb8c59dd25904dd1d51369ae61bd2e8ece23e1b9f484f9d39c424dec9626b62b8a85c2bcdbac290a47d5b0a43e767d36ebe148e875cdde852bbfe2b95f1d0dc860f07c036d574585d8c5714b0df829b8ab8a4296a171af423ad6b45c6852210a419c4c20e6eb20ad5651410dc2e9b810de132f))
(pk 9 31 0x19705c15bf5baf53f2082d348632fe735e07bfc5338abb5663479dc57a24bdaa1c0c12d3130941a6e11a7e6b4e2826c79c5afcd8b4a234c1b51ace290f563d7fe488d66290c07372beeb38aff6526da73358b499725dc701bb80c5c822bce2bff960f7032b12abe929b0a74aa9b8465acd6bda2683a3d333d6777f808b5622b690b8594207d37435f008f73e9220bbf0b805dc4d2b07c6f3b8ad374fc72d2f45fe052866cb75d285f41fbf6d9420528d70147afded65c354d43978942a954b593e414969b9ad011249fe9a683a3dfe171dc49f4446a556d340e3ba8cdc306a53b8b8cbdfcbc54e9bac173bfb4171afff2cd332e022d82ed5d703a48ebbf8700a89ad4dd94120942e5e565fa5e8614c07d3d239607811322be0b4d2d26269a6eb8380e5a8b0829a327595bcb4a6b126b451a15f8b5a42ca3cb04e8ff8666619038b9372b049da2cbaa90bb0ab78ada6d095fe1a92508b480883dc2d75a4b48c4b97e0d2b2788caff8a3eb7c8a12d0449abdbc4d6de62b285a03d0ad63ae660f9580f6242d15aac6a378491a75a4a2e044198111b68533315e7014b486042df69e2ff83e216e0ceb0de0542ac8f806f407d728cdc5781cac378a6eba6f160bbb29))))))))))
(br 172
(br 97
(br 139
(br 96
(pk 8 25 0x364d5e8150e92d5132496b6d6acf3de933f9e7e62c9464a8a79de4264df9808ad248a157fa1a5f36da836fa8d3cfd70149d747f9f5774c3e218fc05afecf9ab37285372b3ae45db17448dcdfe9d43c88fef38ac457521aaa6d255f9d6bd7f55b5ee8b618992f5226a1d8c6d69a088ad46793b8c9ce97cc2d461d3eba3429a87fc45e9a8931d454a1450adfcdb6a9b4d5fed44d47fff38c8a368d135d0957799fe6a45631467b8fed0f9c6aa263136a864ea27e736d547dc85fa280a7b8acbf75f5544145935357088aba797303e7fb6ab5676a0de8a37a6502a3cfec2c6456db5088ae5ab22354157ac64bd7a32e3f38957e0b4b88abd21f557babe0b9209b6b43b6ce70136a6e4b8851a365540beb5c125d1a9ee4e39c4e03f3a1c4c16911fb3)
(br 217
(br 119
(pk 8 28 0x330fc61ee8b3ba5e999ae3795386034aff04e707e366ebcab6508c99437cc65b184ffc635d1ff4214c9814c61fc685331a374c3eb97915d77bcea7769a8ccae304b0c4c9cc30496b22b8f8a48d465c40687ee098d0e7723c6c7c773299c59257f26e757bd4b14d52eb9153d490fd859c1a7f7f87bb89ba1f33e4dd0ce2f219f32db23574181b0ff4cd3379b6ea79d279a6d70dfc604818f91f337f66aecc4c7504c38cb5d91)
(pk 9 31 0x6a4a1b2cb8dc72bc2a6bc12792ac64d47e6ec3bae9110ef5b650ba8ea4ce64d3da79df5bfe5e0109439022f6930f738d94e69106509fe210d9346ed8cae84bf30d7d0ee90c87aea8713a90efba8d0287e4bafc65b6752984cbf269aae98c2c4aaf82cda095fe9842298f8361aeec6824d7a1dd7130fcea3e43dd22bf059143ed3273fb616980cba945310b749731c90bb7ffd0cb8c97f35e943221b1336e1c97b8ce312d330f748ae937369d5334a2bffe4aa10f73adfd73989e6525f33022ff6c4d0eaf18e489a97915c65f931926ed37180a5f2217662182d250ed37fbf89a413519610fb6d24ea26d3c30a9bd652186c3f4699c04e2bc1a69a4b2e157304b0b78a73ab65e8166da30bb46caeb91a0c3f38c17a60357854fef982cff63656caddf923c61f808db25ab73a14d135226bcaf7b50e268aa48d6f39d4e7090181f9674c9a21c5b6cfe8d0179c838669ff9420fc83a67f1f194cf1))
(br 85
(pk 8 25 0x79efd67e44faa30f97abf299423f07e4e3798e3d86479740f79bf18258637b973cf301266097f0a6fef8883d73f5fbce3324689b4c4a29b9026b7afd527f51a553e8c80bb9333a9dc259d730ff1baef79fe75d312b4d330938e8491c4f1cbf813c4e7862a037bbfe75aa4c648d09d4264de7542940902feb13c7d65a7f0b788da4a87459ad4cceadd0fdcc6546637112bfb9398ce1b391e0da0443e8f2aded16a749d4512b5e37f46b427fb92be6442036603f0e59f271e16395ea446edebaea90fa2c3629930fc91a121c2c268645bf9f58604f12b)
(br 228
(pk 9 24 0x9ae2db555ba09ee89c061f8f8a67f1e71f6db183fe2b311645c9228627ff2356d9ba36368f916960145a444dba6dbd07e913b898d62c36e243369c6f473ed0107c2f09a6e2bd39eb8037a1fafe6e45bf251b723a6a1034586c422725cbfe22998d2486dd0fc50ba89a445359b4c27ba0ff0b9249dabf4892352ddbd0506d6619dd218a61eee27f13e6790973fe3ecc532cef4c6067f18f98ea3f03f9b937bf4318e4817ba5f93804c97a43c32454206e0bc492edd31c58a191db2852248df853921fb98082cffc4dd130dacd42ff3fe6e913c9ba27b6e6e20fe1b903d0a614e448648f9d528d13871f15ee9df8dabd459ccdc7129bc98774dd1f8e3bf2514d22455e942366ec589f3375e721bfd7a914dce7661fafcf2ee2ff648ddd0ff6c26c39660c12048f10a489935371387e16710fb4dba71bd13a5ffb)
(br 239
(pk 9 23 0x6ca11f809dd48f33c9ccc856e08fbfce77a5e86c3f56dfe8d0f8134d67c4274b8e090d29cb8b74cad35d22e483f0b6db8d35ba25f4c1fcdce3a338e5534cd6f68f3ef0a8ac45771dc08c84f2f25e5de673c3277fefc7d606e3194bceef78d7b325cbfdd6db825315b699a7d7bf219da8b5e89b225fb09dc3f5eaa528567fbb3020192212f5221f94c35b3dd38afffc6338dc47e4ae42ea6a2c42dd21922e66e2ff8a35253a9bbfc05259289f0c14fe07f08acd09e4592b92e87c04425ee5f9db4212c0495fee6d59100c7ced737fb970fcb31b75c957e6d012ebec72136c73ec7ec24615510587e4a26812ccacd309739170497fecc2bfdd07e6d1641fa59b86542bf287986cbfe2427c8966ba6eff89a16489093856917042cbabdee33edba22ed9b4ed00a50d71652dce6e86cb)
(pk 9 29 0x14436bd2b2442bbde24bfb6214bc229f699a6813af1e4895616489a752aab759c1315c8bb8914f86e6e4dcd7b5456a37bcab3ea35ba8612e56329904b4db46d2963ed58a62de97cba2aa36dd2ede946a13ea34e5c52352db4107d41ed989a2a842a7748bde9b9fac9bd7513afe72aefc75d23fac429d2fde32d7a66ae2cebb4cab1b1da9bc91150ca92512c916abe59b88da3c93177a5ea49158cbf21e19c4164a8b4b9b6ebb936c1663255fee9ab7f4a3bf1281213c6cdda11b4950cd93df4c621f10fba61521b88ad565facef451db723ce369d3e9164574c25493353eab784b56c970131afd7a0b4e8fcade20f74cba3ce630bdd10a49c86d864e0fcba6ba2daa29b0c9566352659df817d71abb427bb1a3f6b25dc6134aba72c33fbe250ee806f487392591ff05))))))
(br 141
(pk 0 0 0x0)
(br 135
(pk 8 26 0xedce1975516749b4ce3683f39e78d00b881a355fdb4be0fd8a4175076e7037901ebfb7225478547282ada48981e982a4d4b9a77e6922db27f0d855b7c53dd1e4ba4a1816ba172ea436ad7e216984b3ac5a739fc977f9164c0698c9c45e9b54041fa2c82ad98dc828e40c2a92bf6434ab3ad162ac6dfe027f07e1f1099d0e5ac1f8126b974921815fe1b63470b5b2ce74926a1e8652e4bef23e5f952c434700a0943d71f64e9b9af3134ca0ae987d3ad51091c4d251e318840de895143ce2be279ef50dd73a87c76771374ce6047f271e5a6751d8cfc96a88447263181f6347731e73a9869aa392bae3f07fb2db0549b4273e22699f28ffb028e62a4dab1df4cfee433a1815d7478089792d510898b4e46b693be109)
(br 119
(br 171
(pk 9 24 0x4e03d2e8a378351f163fbaeeea2b6102975fee3a5f90074beb23d17e288f474d05b21d6c047b9a5bbfd8043e43736eb8a288f534f6d21b47cd51e8148eea4dddd849bf3349aae9ef451afd34a4f71f6d38b23b890279d47365b6cce32e1ae2057f8a71d5140fdf6ff0170d22a683ee26723a5af8fb2acba16da8148feb9ed45739107ed2eb9ab0a3dfdbce9bb98c99d3bc69783e5a1b4dd1f4a32ceec687095b65e0ff970958d1ca1d33c4b9b895f5f08f92c3e51db68f40b55349d8b4aaf1751e78b02479e78b1e78b4bc7c8605ad8ab9107c4faacee43e30cef2db19159dc5bd72445b238773702bfb15742750b76c057436bd5d4c6f68b5cc5debb74ce3ca44d7b13ddd16b21aa6e3e57cc8663486052e9bbcdfe0201d910d35911e76a9f26e3203d738c6c1bdb11d8423816dc887c4edd4523c27473bb31ef750157c6b22a17351aaa5591c8f630948a8f119e7e69126e9135ed791aff63ced78c5d31968f3b5979168f3c9584795aef5c71b5d309a3e56d74af718b5ba9115b4cfec23b7709)
(br 166
(pk 5 12 0x329ce350213b1943663b9d9cd0d469a9145b746f39db6277907f8812e3751ceb32f)
(br 222
(pk 7 24 0x1282b3ed6b73357ae8f5d3b5164f2b5d4a092890a9eb16856ee76a6604eea9615f5d7e93be773f1278969af8561fa2dcc9812a26d71bcfcb95997811958a64cc1263f78b2bf55f7300a3d16afbb84d94af511de5ef3bc9334bcefa647a666db32b29f)
(pk 9 31 0x4edaeb8eb7bceeebc786d75d12cd379207cb3161b4275548cf72e811162a3ae3ceed46d432b5faafb993e57c711f8adef31a67a57e95f769a45426536acfe77098bd6255b2cc9eec6d59dd5f02369dc248f2eb5609eb9d7e70e098c8465785e998b53afac2b8b7357d94870fc6f732d6a4d7e8b66b5a4813d8465ed4cdef617c3e35dd1bc6aaa9ff98ceeee5eb2564543569b9f7a8add70a85e4351164cba4b38de77f121bd25cd0e77655893a82567c61d6946f56c4ded20f51a35bfac2f4ddc6024336a45f604607e4711a2c121b1e47c1f76d55371b47943f782a7dbb8e737813044776a04f5cac34a08b2da1b4880af7513bb65c615825e713eba13dab5d69afd59b9ad6158ea15bb9949f38a2a9bbce435164f5faafb9cbcdd07e7d6752bc8e75906aa0511e960fc6c7b4591604429b96b11cada90ca36d0242b04d1fe4999467707e1241aa8eea36a4cd2a7c4c7150ffae1d64d229bab2ad843154aafc782a8f979464135415224375e484ab5a5e1f6af8c2b3543b3852f75a9c6baff69599160463793afc4d54348f34d))))
(pk 9 30 0x6d91dc68aebb5465e73da3576b2d64b669bb887dba3b115e4fb2343efed7e4e3cde87e910c8da8613a45941f8122bda3cfbad492dd6bce32112a362c71997b58c4df75e7319597923ecc124300e9a11961c022171ff886f3b8c3f07e8b6543f112f9bb44d99f651aeafc3f021522c19672243dff24aa43f7f86cba47318ff0604974a4bcb834fb65a12b24decc825665eff0aabc4beb27f70f3301af4ba273196f3ca855b1651a8b704091d55139043f6ea5e4bc25a3c247596bcac8872d91da9306facf1802ba916e882f22f0da86911648aeb854ee0fc185ee3d2789105a25e24cb5f8b7fbcee1513a443f42284f06c99af3ac564f921fa3494cb4279ddd74bb55ba12350e3658da1a3546629f47f68b8d1f2aa9e45922bae4e21df966d7a5f1e47fc53798affe9fd896cc8ee365c5acac7195b25177889709560cb5b6c97feccbacce3ed0264967227587c569d09626052d12486276a8d6f3a66ac984fabf46a2d7a1ff13cfba8f0190e6e04c895932ffe604e9523ccb402ac933ab4b4ccb8ad9ce7)))))
(br 102
(br 139
(br 124
(pk 7 24 0x15f34cedafa39277467dfda14fad585c97d9b50d8e4ac5a288b5c99059245ae73743f19514386c9a176c9d62b05acd96458b5dc1d6848ae349062151b74ee150fd0e4a0b39ffc9722c9746b3c3f492607ed5b93042e9203d39d9e268725c16fe598e72dbf)
(br 108
(pk 5 15 0xca88596743c8a6d79d2f35cc3ba0fe74e204d3ff3cf7a7f49)
(br 114
(pk 7 18 0xa5bcd109f9c642e750100dbd288c9d74c091bd333abce2602a59647951395e91c599ee1d767f22747572648474c05a924ca027f16dfe72a5b9f10d270e4d1dc2e790d9d5539b67cb09f5aa4d23bce23deb380b6da1ae27516563bf23caacd53defd00d3ed4b497e4fadb0d91cd9bd5fbf79ef45)
(pk 9 30 0x9a1fc4db7f4069dd44fe8daf4948ed5108feffa9a928212a0ee84ad5a150416a10d99cc67f0371cf33c9ad72cc64f2a2877f9158a59b8887dd1fd7a4dce7f5f616f08ff1a43f3e7167f386d7141164477f47819f66155689967f4dac5d334c790b3a6f3a1e73989f45590b207891c42d528c91f85b12a0bcea35231158c9dd53153dc06a23247314cb19dc4fb38a6356f1959a35abe7a1287563ce0c60b8c59322b7151955a27f789e79d1ffc6dffd69a89e7477f031f4dc457f13dead226e3b2e7c60dfa69bca8c2a2b0b2d2ee6cba85bf785941a33b0d1aa6304afd9e5fda17f6f6a8f9c508acb2e358e79c24ee2d13323cfb7a88b26098dfca12a7284c16b5530d01a75a38fcdd0fc1feca9678959a964146f9cf3ba83dcb67f8d8b5ff432fe456b9e70fdcfb56a27f92e47f6e5ea4d3532def238fede5c8c758e4b885aa9ea1cea261373bfd24879e614847de35e7f64a29ee924f7aaa08e0e99d48e659dada16c5c85dd1ab140a9fc53aab6c41a26292785c068d69eafd7bcab215a996473e40b30a9e997550b98ad12bf51af79b46ca2aa882f22c996bf5efb352ce28a20b8a7b7bf9))))
(br 125
(pk 9 35 0x4715bfb18615b7cfa84c110bf2454be32e30ec9c9a13c2bfb6a84fab11467f5b48af2512b6dfe8ed384119d6a2d556c3b479d1fe4f5f1ef08c77e792e45179bf5e9a7c419cf95547410adecb135a54b22853b6d2bfdc96b3e8542792e2bd14d7e41c4f07287ad9341810ec4e5b05b7b40f09850e0603270191d67dab13b912932fcac270b5e9a7c7fc612681fd6438a69bafc82e347b6f26f3e5fbe8f3df9c8191d3aafb8b097e7204a24cecfd1971907ca2a6c88fa1efda4772923b5fb88e498096887a202dd00f9da61913b6a4a448e6a2e1c81e9aba26ad1d46498f11c5cfef869fdea9c4fd3fb7d2155bc04b585d2203d716334dc67651328de954051e5b05ae84764bff80648a83b79c185c07a4b5b8f67cbd42b0ee8ac6191659ab1f66f279e10a4465f4c04b582da3dd3da1ee390e567fb3dc73dc78c82b24eee7)
(br 166
(pk 6 16 0x7ea49fd850ea35f81b0c7b08ee5346b39c2f5f99c161236404f612ff97f4b9a59fd2abfaf69a70b6ce73516afccb82eb21678835e991)
(br 153
(pk 8 28 0x3ce75019935719dc2f165c96b0ab6459496a5b75eceb61b49a9ddc71ce12b1b8906f689908f70e1dc19d74c1f9a559d331b7472ee2ca9639790bc72b58e4f64a4c9700c7fc5344d17056fcd5c884d61e985ea31cba89bba61bdbe71c958a67f4892e26175fc92742a9226d098c277f673543f25d2442c2e71fdef79d8692e2e3934eebf25ce7617f42e6702193d85e6739cb57a0b)
(br 181
(pk 9 26 0x15506f6193e9818a6a301d085397cfe3903dd308b98c3927ff1c8125c847887e139fe3f5869265dcbfb39c392787cebf1fe86c89c5ba1619c3f5ac9a47bace7ecf8ce2f1f5939ce79cebe2171cc93fefcbf6ea4e539c418cba48e41f1887f390594e738842e92dd02510b3fd2f1a34d273d442a8726bfccbde82ace47e6510bed3439353d3a905bafb2f916417854c9ec16ff08c7e89d9efb25c73250edd33f4c0ff4d86cfa23b9c99c16dd439d432592d944c3156789cdb414399eed26339c73dce375f60eaa139fc9771df98625017b05b3e6e699d42e7bdc935371664465158fbc32699e976e9ec86afcea0617a589748deec892cf38a8339cb58b6410fc4c2e39033f48b870a7a61ddca680efc8f45c891673c4922d7c49abf1da5c7f9fa4d3e9ce175f83dc7e37af40d2227197d6491fc1f189a175b)
(pk 8 26 0xfac7b497f4ea4b44df232f9cd4824d1923d8f23f9f7249e32cf93058177e2b6eb4c65fd56d3a7fff61281269ab4c65f5876320c3f6be7516b217216df92586fe3054b47a1b37c8c14a41e21fa9707eb91c832689d7fc60b1b62b152626fba379dc952f8764271261973b7f70c5a028707ffe612b5f87e83dcb593b13db297de24f38fc567f6c63fc3f65bceea6e819d4c7fac42e43694d7e061d89cda2149611fa68e27eb4c2dd66790d7f8ac97610fd0b917d820e19fd9ec2774bdd67b33b9c8e17))))))
(br 92
(br 139
(br 114
(pk 8 26 0xeb84cf73a1dc42e0d9d49a494271909cf5bcebb93086ecc32fadd339f34dce75daa491e7b8cb56f5f9d773ec8bf7d73af848a93520d8947e863ad457179c3f142d6a4b1f647fcf7f2ea74c6a10291c5a02cf7f63f974c6a102a74059e07c37ae8443fe79082e65168ad422749a85ae11cd6f30a68064f9af9ee75c0e2c6f1c9fef1abbafc8e052f975e5586dcbe99843f13129d164702aa40be54f6386c8bf3cdc2daa563bc889e45a2a1b389f7d82d267275549d7844c827dce056a1b54efd6474de88864d61699f6b3497d)
(br 116
(pk 8 30 0x1d713716eb9c13eb96d7e65cf72aca3453fb3d008fece4597ceb899161422ff51c263aeaa18f7d57f580a13431b1aad3417d8a34bfd702b8c36644941616a81e7d9967d3181914371626e759eb82079f48e7db8a8d1690c0c82735504b4c2ed12978de35bdee091f2aafd692081f8754a0224b8bfd5fe882fea46518184b97ca5a28c9abaeda08dd5aa81ee2eb405089abf591deabf0506d56436884345519fd379f6a2f20dae73b85b67d5235b59d7ade6313e5ad660a197aa6375a8e6ae88046c5affa75d404497718cf16339c9973dc04ea9905b8b196be7)
(br 119
(pk 8 28 0x4e84b12f75ab70d0a9ce7f51349aec86c6dd3159331aa71f915245aafa8516a96a8fd25ab42904fe7928689aa094a2d0a69d255faa24c13dd3be984e13ced1cf5f1af452aa36b3c27184b6eff8ce4b5bcff8d0da9eea33bab790d3cb8c8a2dc22673837e74599645b51e5fc434131a5f470d22bc23f34c99fc82f3ab7f5c2d68b3ab4dc612cc6a9c7ee0a8436ebbfc73c6abe2d23993fc8ffd)
(pk 9 29 0x28c9a664d16c4b92ae989e1289977e28930528b8dfa678fe65a26321b545428a749a2f886d53bfb02619f6b2134d28ca6ad169a3e84fa3f1c7c47c86c0aa5bde6aeba7b90e1406a12858a028c71afd533dce2d744e32f97e8667f1a3ce262a5f42a13c873dcbf67be83fff1c47ef2ce33b3d3ddaa21255098d7e699204ce7e28f1fd1f3955369fc25abe8d4be7942a13de72ffae43517f96b350da2eb79e721d99aaf79d74d49450da8b39f080fcf5e7898a692bfc2037f3c9f71e2b56f2690dfe450292b677482555b70bad25d526d69d3181e8d56c043673b3cfe7933904fa65a5f3545bae43477157c145aff4bea267429e5429d6990cab2747eebb0c826a5ad16a96785724fe1b10ff41328d95b7a550a82c36e309675aa73ea66a13f8adba3f7f5662d7f9048ed51099))))
(br 125
(pk 9 36 0x122a36bd3dc593f4e5250a3b0ab7226229c81177fc3f48abe42ae478c720a363cee44ce70bb4d5692fe9e71da49367aa91b3c80ac53ce535131afd1a9f0ff391b55a7ba3417c05f12d17bc53bf61fe0dc74dd464d1b5fa8afd929ca5bde7da8a6ebf114595179d90fd22818cd8e39411146149011b085dc1b05f79c1bb1c491b4a84f01b9195fb9131e789eecc2267922036bd63bcb6552fea7b5380bba2280f087e8191c0f46a89f7fe97d9e5d20a6faa2e8bf24d1a7a51b94558ef780fce0a35fba97cfb3c803558da1e159e2c906aa7bdfd30915cbbce3285393d9cefe975561724a687eb3c988aa3fe9ee97d7e0deab75554345f86c1a190a02f19582e354a64fb89ecfd26a8cc6024a0ac4f9fb0aba0ed1d850a0cd780f25051752e27a0a8a0fd31a340f1da39e7cf9ee7f50cd56123419ed3aaf98d9e6aa501dd0df3fe7bd16fdb414d04d952e44e718cacd9061ecd9ff02feb0b88b44c1433e8ef3b5)
(br 153
(pk 8 27 0x5437e9052b1911b8b6f07ed4761f836e85e9a26ad6616b4064720a2d4632dd158a987da497ace31a9108fe77bdfc21b85dc15c323ebee41df11709b85c486ce19d462bc33a9ad7b5521512c9228c9fdba299a87e16b51e19749726f1489ec980a9d86d86e5ed0f69a4a063f4eabefe9f49700decfbc473242e73b8e6712c034a7915a84366345b742ed557cfafea492ec27399cc21733bfb197f49739d247eeb1c80d74a3264d489687ac0d863f7f69248d6f2291c06ba771770924eece3bee8a614c5c973ebfa04629f6d34979c42eaf5c877e0b)
(br 181
(br 135
(pk 7 23 0x393b07f9e21469dd46af87dec8a6770bb4d249819fb5bf84ffc26285a67617cf711b07e3ef665f10ada8239053551c46829fcee2c9fe7f3b8efceba01e76e08dbc442afa350a41239767b95b0fefc51b4ceeb598c2a17030dbfd24fe9eebf37ca18a11fe10eb862c4345)
(pk 9 26 0x75c56efc7eaf8165f81765a4a3cb59346bda1c1a9232fc711f93268855f469d68569cf707ebf7fee82a45ceae1a047f855bc8e496e8855217a748e8d57d84ed2209d192789a6531ee3c920fae413f449c23675c36ba08c67068ad50da94aa9287ec939cf598cab1f8abd91d5b7956a25ac530d8107fc6138b0a627d722886ba09baa7f43a7436da368175dc75b17406be7183f8751913b8d55d07e7649911d7fd855f0619229a7d7489233301504868b0da380ca5959d705718c9228a6f1e7d512ee86db28b21a14c6e23b8d72171d80853bfcca2b6f942944bde1442f25af32caa998e546442a0b85729c6d7bc2f3f99c6d731e7711617d1995c6853acee4bb64fe722b3ae6d0bc7931b5d7d319c659179c56266f12e1339fc279cb6b1c94ee5ac645adc8f5c932e2b73ae71bc27fe3fdd3085de73adab07f3aadabe6ebf9d7852ac2d9d86645441fb699771063af224faaadd516aa39460dd155504754945cf))
(pk 8 35 0xd975c260a061b5cf9d0a7905947890d7e34ce5ba6ee278fcff6ea4a11d93e9dae0842dd02fd673abe33e6c92f7e79e5f131292ee0bf59352fabeff13d5468ebb3cf69d7f6eb01410c23f61bfdc44b3a73a35d655a88f91cf9c821deeabe023ac983f5098dbb7ea9c0233ebf01e85e79d98503f69f5dbaa9db275d9e434c6423baa9db2fec29ba8221ae76a6cae8ff1f894dac3719fd5b497217aa72ea18726e9ce7a4b82eb257eb0bce757db2262d618eb063f5cf3e04f0bdaa767f54f52fb0e5a68710bc50467e84b6abfa3f52331934f29297d1afb75abead90c8226fd617814fe2d2397587161a9991075a3f610ef4dd6434f255bce0fe848246c298645f68b6dee32385cba3645)))))
(br 139
(br 141
(pk 7 31 0xd36d75cd5ddbf1597ffea2796c99c051a4179c3f08af5599d62b26b053aa26bf49b58b586fc06baebf51aaf9da07aa4998d166a1b108ffd56989dc101aa9cd76ca2c3621319a91c715f47d69b325c0bd1ff4d5479e4fa8b4d5084cb40426d345745d7f5fefe51cf49)
(br 176
(pk 8 25 0x6ef371e27bcee7d9e73b4c0ad4e436f551238aca9491586c04982b1f814fa8b2eacd3ad5c2617f28df81b055fb8e2cb09847e69618186f984e728e9d214e7b313e26a3516a9cf9c7d0d9ab85045d7f1340c56a34eb0811cb0b5ce6d472d31585cfeb3cf34a889cea8d2345cfe475fa8ce60c26e715ffb685dff616709f7d1c8fe4408e3dd0c0282e2873a1f33cfba6ac59a9cc7eff0299d44a9697391bd0bacf06b34ccfb47904acf30283f7203d533dd44e6193285b4ff92618168cc37384f480bc7248981354ce2657d7)
(br 183
(pk 7 27 0x21a49a8d78e74332c9a0105bd136fd1a0ab0ae9fd85196477f9ddba3f05c6bdd5ef1ac0beb1cd5d791134f7e7b38d555a22710c125d33d0b8cd4826ba14eb3fa2f086ceed943d59854c68d13a45fd6eb92457e1b6f5ce5ea2d96559a9facd774d2361f93)
(br 190
(pk 7 24 0x4ba489175d7b874cc60ad999ffd19c3f5e98c977f5351a50ae8d7bfb8603ff234cb0fc98ce678fe14098ff0acc43cc3f0968b427afd42abe76898b4fe41c287a92e6b37f4c65d724288bfe9f574d78bbcce7425ea3ee81fc96193e1759b98b42a8d2e89f0344dd2e9388e17454993371eebfa618b88472915e9fdfe5ed9ab7bfac3d30984877dde67bc2e1592e7)
(pk 9 28 0x9935a44c05d73ebfc364d6e93301cf09e1b399edd6bd04414fa5ebf64b8b6174cdc68f57cab6beccf3a4596726de23a18a6a94686ce4976356d0497a68417d6d38600a189f2c2e07cc01e1eb89bcdbb42087220baa94302926bd06f493d72f774c3a64917127af420dbece713c674cce2a853a2981b56a97f5857e4d4939d1b0a219af1bc5942a2872daf03b305006dea2d1a7dd53de20bce2c8138aa3698e7670bb68559f5ba97a086bd05b4597186c9a4502b8ff9009b4d7699ca35ab44eb9387e013ae408dea662eb3b9c268a2d25cfa57c87b248e2e811683f81125f098491999357e5dade2e9f4c6dd23ab787eeb9bb9e8d0351ff05d7a612ec587f8600b0f3cba156ed0872c088bc6d7935450aa12bd2f03b31f673b919cd5a2c2170fc1251cf394ccaf2681b68e71157566061b392775)))))
(br 125
(br 159
(pk 7 27 0x14085b6d0d957cb34eadc69d32e7b5f9d4d7eea8416e22b309c7fc98d7ec8ab5eb8a6e6bb54174fa451a6323d10186cb40206e47b15082da27159af164f2d948a689175168d7898bb9a14ca2c9ca29a49a262d84b39d1ed57f42ae60118b7e560af19372709de76de1195e062b518bf5c9b9af03d3)
(pk 9 31 0x1af056eaf57ea48cf2f389ced00bfad1bc51e1ed60a8f513ae923ab79c5e742b50adc87babe13abf42d51fac860d22bd15cdc5b24403fe173eb8aa4b5af5c7157f403c406b8286f389daa9b9c192913180e34e4455eee805a95e3896f8c9bd7c062748a389a821edc74954812395eacb5423393b9c720a8cd7922d4ade9746b091caf4d165c6afa66120c56a4369164af32b8d3403c409414dde772e84012b3c5345b97942ff6126e8f1fcc4d3cf3720944854046ab771bd22bf32e2da5ed2fc8b2e380e6e650250c79d4bfe23cf7ebd7101cdd1ffe2893bff4e24fcf8176a4705cbd0324cbb4abee3028a22f22eb82f857ee2ff21914ea2169b9c4c160089a8e3bee99552d592ee3a3d37e601bf209d44de223b88b88edde31cea814e7058ac4cb40332e7720bfa6943730a92e2db8e3ff9654a19dc5d2f024921b9c1be4c784703426ee982c025e9533de4f11ae912b28bfaff738539cf))
(br 153
(br 141
(pk 0 0 0x0)
(br 197
(pk 5 16 0x23b2bcee7144dcbae913515b86b5436052d6af97522c3731e1738b3af5c7)
(br 135
(pk 8 24 0x5d23497e64ce4d791d04dbdc4ee3f082e5ae050ec9c1773b8e97816d0441f79335e6b9c47e3fb14ee132731b382faa690bf339cd7b5423413bafd98d7e1fb96474bdc74cd1fe71a908828b2387e86098b9d67fd3284c64535e6d1755e5e9657edf972dc709f417315627a3c6f23f48d5cb4e48e2d22ae58d62ca3de7135dcd42dede73a5e39d31cd84b6e59fdfd8da860539da62f4b)
(pk 9 35 0x11cf7b0b91ab49d81deded275afd7af7f5e3c2db385d3951f5c3f5e9564f9f62cbc9c43f608d6392ef9c7bd1cac912e828d4762b79c8ec63532de735e417bc354d5fa451e411d81e83debee587eff5a6635dbcda4717e27936b1f2feab64535d3a0552db2630d90456bd6ad167b2ea451a3d81f8b3ccbbc5e74bc5607fb0361f9dabe154698d7a4903d4e8c2e55f2ea3bfb02bdfaa714b845023ed2d7ed7a916a9f69d297e707f1657abe79efc6d2b47a1886eb9aa348e1f882079b5cb14dfd1bc55c5331b76f35ee70ec05e7210eb45372c5ce71bcab71a5ed2d527b7a1b09d2e4d164861dbc9f7cd554e8d43b45f9c0a21061fab2bf228af748f697f02da48de33a7c813d2590cda2e3eb24b9f8c590da2eebe90e28babc97e6ac84697b9f07bdaa8c022e5b35e4b82bcff31a85d2405fad7e6bcec593ae8fd29a0515933495f068f318762e85458eba69140c084d9c3f01b54e9fc56ee0b9c882860ff8b868844711a74fe35392e8eeb7b8e239fd84af72d1e378b2bd71c76177b38e81173898ac0a5a0335d3))))
(br 181
(br 62
(pk 8 25 0x1faca4fa44cf7575e4deb8ac32fd7c4f04c4e7eb3d1b4b09b226f04eeacf73488323c03cccbaaa7d9ed1a139dc580ec716491bd3887e86831cff060a0ad9e065d69d5523446783734889a185139f2cd55d54b22d0f0c4315b75c12e94b2739df886f64f87e828f63f73ec316545561ec92abdbce7730289ce64cbaaf9fda66307fba388ff0c91435c9c6cf1fac37a8b2e652d0d144ccabcf10f0c5332afd9342e3f49bd11af7d94414f6728d4109f1fb3caaeeb55161b2689a8a379051a5d0b)
(br 83
(pk 7 19 0xe64289f0ccf4b87edf9cfb2e71052382f89e7b3902e4d21816961db96279da27dd0fc1fa4ca13dee9972182f9e35ba64cda6e5b8b909ce59f87371af7375daa2126a1e9c9cf9d83374cb95986e6450adedd76372f68a4d713e867c7ec692e39c2af91c2e915e8e7c18ac1fa3e7afc21eb829c5b3b937fcbd05c7ecf3947abf86ea130b)
(br 141
(pk 4 7 0x7b35e4f8ed9e265d03f46c97ff1)
(br 166
(pk 4 7 0xd5722306c3272b79e0391338d543e68b)
(br 69
(pk 8 28 0x2fc4267f169b990d4892e3f0bb9602b88ae9673411bc2372d2464f2ad87ccd790d25b4c624c3170a90492ea7165cfe730616d879e25d25b3dec065669beb0fd15c7b69cdba9d32ed326b13c820f77b13788ffc3751bc7b732e831e7061701a65a6e73a3c97cf33cac26f10501c8806e34b26a8c591f2416a8ad63a3ce743bd249ce770157ccb9ecd5e6e291721d418dfc638d474b3972c6f0a9c6562e833fd8c4d171edd43f74c2d9ce739fd7)
(pk 9 31 0x399b8fc976781e4336b3e9ce633f8f94888612f370247dfb3883bd07f0a31b4efc1fe18aa8fce4fe024756f2ec69c49c50c68a91f9085cd3bd3f974c692c325c4e75f22766781e8d2f4150ac32189e966990d86e5b8c0c0a7d3180faebf13974564d009fa07f520340a2757cfe912e98dcb5dba03618effc369e73b72bf030adfd5f0ef09a7d711f3c97215eb5ea45ffaa1d807f43d7dbceae4424b83fcf3d63e4fea5a44264ba677a492c98c7b5d02b0c4e436ec59c44e6081773efec579e75fce0605019fa16644dac9a636187fbda59d77d007fb028b7251b52477f8d867a91f25d6e9340d0a725ed5516c4f5fb75c02d7a45aa8691a05fceeb8850451e91d2599d24e42df2dc6cf61cdc216b8da4e26de80e44ba6326fba43e64287eb0d3733ef7b089d638accbb3c2c90d1f7a7b0877bc516388da4b814ea36a4bd6b97b868446d034faeb50a72dd2eb550d2f5228d6eb9c01bd7199757c9a298fd7f89b89ed44e435ef798ec4f7ed04ab))))))
(pk 9 27 0xe419aba9edcde243b96d1e413a994162667b2fba6339a5c863d823e23cf3208f24cd78fd05a686bc7e6a8f3d82c4c2a7f7fafc6b5074c1fbae2725c362d3f83fdd38dfbfcf2561ba4eda7909fae3549efc6d413afa7faccf73913afc4dbf92398c1fcdc5a3d9f9329dc1a68da5d0289e9626959d44fb29c048e758845acb9c50daadd35698f6273ce73f33adba6a7569933f802ea61a411ce760ab51d7a66aae8ca0279fec6b4b7eb2abcf98c491f9b4c6a905169aa8e09dabf876351dec8d75d23f5c6a0216cda4f75c84349d7e20ee9b4c51ec19d73f55383f79b0d0baa42bc80c7ef9c71dbdc779cd47649d33a9c1ff1ab93977199f0fd7383f78958fc73aab551686fb0fb54a1e89798ee098ced5fb5544e434ebae96c5613ff6dd238146c2b79cea8f2892e994eb338585e348abd))))))))
(br 177
(br 97
(br 139
(br 166
(pk 9 23 0x7b5bd4f5a37b4866bdab1686b7b5248f1e47b51c84837b959b8944a664f9a83aec9a01a37bda0c8f5dc3d7c8e272ea8d1e14c0dca5e0939ce2937e710b3fd7e94f501d1e13f27e6c713d124931d1285343390fb182a9ea3c537b53343ca165c912c89fe25fcbcf51f5d18390c4a6bc9aa36b553ad3ade27275b6e6da4d54c633aac67358db920b390ad19b64c822aab50f9224a76519384ebf13d9f798402935baeb64645d13b325c3add218b3f22d43b2730c58a1912982589b57fe196310fed1d9a944de29a6657c1a962684b9025a18ba9ab70d9221209653138ec43630f95f72b3e2ca6ea44645bdff10af33daa30ab13d2aacc7d066a6d94c29c592e51ee9223e7fb180e963adf84f992273a522c8e1b2eafdef7f938ed31a96dd0a9dbb84cd93935e3b324b98dc13ea846b1384ecd165fd7c1b8a6f54599c724e9ea8ab2738f876943bc20b0b4f55d1d89a3e72ffe271e6ad)
(br 164
(pk 9 28 0x6a0d04a8a74eab772e2715147e98e4985b2c8f8723283f9c7e3c4b91c4b629854ca4b4c9f269f79f066cda64d493e92e25f8ff6156e0a7e9bbc486e6af4c12e43f38a4ff67d25c6c1f076e67e7d8d0e7892b9c0a57c94ea8d1325cfa4e197a99ccb92899f56605ff02a7ca7e4f9ae922cbcf7e0d864868f8e7ff4969b8e4d27d371dee82d8de25ecb9935e924d23c5303d146b90ed3e7381455939f764dd163454b0433afb07cc86f269b89aea47ff60fdce26a7cb38d28e983f1b0fb359d775cafc0baa0db08fa9f8fd1e29a6fcc555c8f3d578a964149598e7750c04b39346f43d2f5119df53721b886eb76cae9fd825d99a60b4a4d1bc5a921af09464de2599347c4d4dc186499c46426f450f30583fe271219f4e7b37e5eb74a6731b884065ff1920fffc8bb716e3f6eb88ac6c324c56f75fe41ea48de2b13725f9cb8bc9eb31345c697ee6ff136accb9380c4d331bd1abf5d00689cc6afbfd42b709aeac43ddc9f566bf9d099b2ee5a68f5e93455f15107f590249b8e49612b5f8e4ed271f1d)
(br 161
(pk 8 28 0x1c425abf42db0f92143c8ac481ffed6f1a14dc649463de2a752f39ca21f933b9c6fc1392ba71269743f39ef421e9ae15d21a2c0d42943fbc2e2b29dc48fafcdce23b1346abeb581610c897fc4e2ca1599944e29a4e21a1c76b6d09eafb53ea3533030e87ebd36efd43fe4794367d33250862db6dd2cf93942ca2625bd2f58c6bfe497c44d7703f1e4746a74ee7d1ac4d6e572989da13fb12c94ee2ce12f6fc5d5e9ce8d7fb8afd0cbf2852af66f6639d161b3a9f6413b51a2dda8d46bb20da0b9d37911cfc109ee8ed5d2843fc21356c94127657f884c767d87ee29a2462ced513713b2af86f6c1bd371fea83b8b0147e1b209c1a27d8749d56c9aa28704ab917aa37cfc43d3b375421fadd3f04b501f8b56921b8fb9)
(br 169
(pk 8 26 0x8d4cc7d2226e0a66f124713a775613b3e56c18a1e6269ddd398a72b6ea4b836ba5b953cc04d493704271a4fdbbb648ffab782c01a3f4725c5db975086b926b753a3e135d6aafb96ca2c7362d52badc368be1b9ba099d3ce8ea96d89a4e752eb184c13576add31abe754dcece691bd0e5cc36d55ea5f7b8112f684b13b303e5b5edf8676a04b9511bc67044ab69eab29baf44d12d7eade14e5d0df13882bb54de62b96a1e0e9bc12dd46b4ddfefa2b899ff7ee2e632e6f5e8538a9764e89b89951a065709a3a8db6e098c76e43bb30cbcc361d5989eeafc3e10de8f3f32749b889653)
(pk 9 29 0x9499fe431652a98d42ba37a3410bef551704972550b9c6f2890a95f98911fa69423784d2ba8e6ba4e7fb74ea0fab8844e9d488aec4a158bce216eaf4dd12cbd635f8d50cf3ac4c497bfe1d68fb4b1e61dbbd997650b59b95b11f5f9541b998983aa22666b0567ee555d87d5ca246a868ce2bb11ed62bacab635f1f3a4e8aef395a13d5f4a14c8d39c7e39e66b12e9852b83fd8ffbb707989d67085f4ab443e4971e2d93a864d15054ea572c83a5752c92dd4de2ad765dbb4ce3787e1f0ab9bb86b7b9979bb930916a1b35d9c565a6e9259d9f14c1b4a6b916761a8e8fd0e35e7222aeb6dd31a34db26b9b082476ba73169383fd507f7e2ce447c35fcffcc21f0ed343b5590c81123a74ce45c8922ba21024d7bde762adcffca143d4595d6ed5a49347c12321bc557dcc5a1dc58f711d0f66ed43b287ce1d5186eac9953b4448b546b74c60f9518dea322ddd91d87fb6e4e635a37bdcb83de6ebf0fbfef41f474723b21dd49f2ec3da86c879bc37d2c36d359d5c0976e73595e8bfbd92245acdc6756c29c25a1dfdaffce1520943c8a8c9337096bd79da86d0f883)))))
(br 119
(br 171
(br 153
(pk 7 19 0x365a6d48a3575468ffcdba195d0c9d8dd325d3a8ec6b624e1abdac9af6a2f855ef2be90ecd58c751db9968d5b657693a8ec43244370d15cbb67eb609a863f48a48ef88ea358f1db89dcb1322d2695d84423e710d4fcc78e855c34cb6cba2ebdfa4b119355715a865881ded49197508709e47d1969dcdb489623a457375cbae29a21e9c089462f)
(br 93
(pk 8 24 0x10222bed9b6ba3e4a136eb72226f22474ec936f08d47e479387b5eea89287e9133a3d022ff82789a9551a636dbfcee270fc65baea19616ac4220229b9d5e280e8b4ea4bfcae32b3b12673b8f96610ff2d44ea23532dd6133916c3cc498b2ec13c7dcdcefe0d15da5235b5dfabc1a63256ac6a532b686b752487ca756584057b59e7325687e217ec49b84e65d72298c2467533b6cd47b95b2eaa44e8b73ee086e6346814c24ddd0f6b9161d20da1e89cc655d9989e2a0c63fa12e8cfa7fcc3592ccea574224aac676b74ce771f1ea87373776cd59eb2186c43811493bb991723e1a1dbc35c15d9c37998c4e920fe34ac8f99db7c4db01f8946c51e2f)
(pk 8 25 0xb63d760aff6d585e0fc68feba5dab8b195477a4437091e2971ec2578af7db52ba88d74986c4b1153563dcca72bab3c34d221a6f11fcba5a142f6bac9da6e944a8f70d5894aaf6a6ebb197f68b16b9b887b9a47c2fe0826891f147a5f3d68d7b576322124caa17db8c55db75276c47ce93576927f690f897fb6123c5e7f7cc0e8e811693a8ecaf4ddc3525420b279f66947b869f58a85ebb69c889cdb8d15c6ba5377f048c17f3dd2ec434d10e3789c51e179342a69a1aedba0e5d85ee27f252686ed5ab2929b8fd6c0afc40eaca6a7509e946bfd9eb69377984ad4b51e9bbda776d8ed178cb391a1f15e75593c9d3b06f6247b63788919d7daccee63edaf2c5626dc954cb6cad9a914867733a3dcc868ca6e8eb3ff)))
(br 155
(pk 9 30 0x274af3a164c94c5642245b7a8e28a6d4673f651235a3275fec618aacab8b26a750ea4b15d113b445632ffdcaa1af65e1c6732eee7b79857244cda8a6008944a4b24491298bc5b497add848cedd9af0a8ac5b3dbceb6b31845e9541c65dccc265c7e2da1cbaadacc56f59b966e24ec8f5c497edd26ada50f1f5b5075c51f5b1499855ed2d9332ef5c7ec99a897aa49dc24998ae129a33a506b42502279ffb07e1c81179c1c15eb9fdffb0e92745a07671c3748b2776ad3735a7b5a50120ab0228d5135e1fa7e9bb09ed6ffd2674aa5b25510d091af8d348a8b62d321935e9e87c5b174cf8666175f6e0b74aed28743d28ff81c651a3b35ec238bab65c04e92b1d799a6ab42bec8653d65c527da95a199bb821aab907a56a891daf1641535e2a8af2a977ea712b45b6ea88ecbaad85392c1c9dc214deac3672f)
(br 187
(br 115
(pk 6 13 0x133714dcebb565690d9fd428f321922ff86f33e714d1691a738bc06b57a13fb557c8d3246f17065e4987)
(br 189
(pk 6 15 0x79de24534fc3e1f9a9b6351f9da1f2b477a62b7c1a1d458ad9b81b264d09eef0d1143eff26a2c0ec649e27f)
(br 93
(pk 7 25 0x47c89ddaccc35ee9428a2731b6c9b8fbfd04f01cc9b71a78a4d249a2b49a97bf2a2454925154c22991d243e57179766a451969611292264df6d9f134b201ca65682a652f2ea2c9aa27737524ae5d5ba2dc13b9352f0da56d9bc4946838b2738a6b76d86d524de21bc01ed086c42f166622b9cfb5bfb36ddd1659f9b9593250931fdb9d25e954f0d)
(pk 9 26 0x2361ea742f1688a5350837327f62a8b4c37ab46b331db1a6378a771a64d28b43ed695344fe346f0bc1c328a1db3a7fc8a359186e451646a6f3712ff717f7b32f15d3f0fb5c1f626298bd458a8b235ce6a6b8b49a07251bdd722b8d1985c43dc93d91f056b0984dfd9dd1f1aff0bc60f493ca96b9252f070afc1ae084c3ea2c8c9f7a9ea6f2b5ef3ec59479eb51946ee0089ce2d9d0ca4c3e92d84faf86c27897a35c49f7bcee35c6b5687d256b0d7464be890d2363c56f5c9d17b822c8de4515389ce911d9972ebc4995e731a895c590aa45190a9fd930045fe13e1af68af48ed7043e7f65693f2b4ad0f48de239c5456997d2705b235d26287dae30ab8ee864cd5af3a890d15e7e8f70459979371acad378d5152bda50990ae8d97915b8919f0bc590aa62b4a391bb60ad5a07e1b33f2f7b53719152ae2f0ef74f583f7051c97e1156dd612521a35bb92f1f0c9691674468bcba2ba69ab48c9140f460af3a1f628de1bef71ffb2d5a41f321d94c4d69f5c37baed3aa4526edb2b91d526daa46f5bceb486fdd1f8e280111acfad6f1a2d072767cdd1ab0897bc9f35a7714e74d770d15cde7b41c4ff5c329a5d250de38ad5141d9990f4958c8de084fecf95b481d37164fecdfa759))))
(pk 8 26 0x9782762567c1343e6653898c9cd0dfedbaf9cc7bab6132b114a11ba5129cb8a90dad0d684abef58cb9c1e72f048c8a2b19aca68e325598704f29c732b68f7b4fb5af56e29541b959c4d51a75af8ca8f3210ab24356e4a6967db66aad92f043527fd843d21ae53bdad2751bcc914ee122682b47d74dc47e53cbc1c094684ad5ea2b2b95a9a3a8f3fa1e359af694dc1c43653b8a6a204bdad0effd30ca8acd5975c12f7a6ec26ad3699d15c99b5e2f25e57ca10dee86e5d229fdfe91e65ac761765eff4712a83bdad715f978f8ea9bc907e1c5deb9379dbb))))
(br 161
(pk 1 0 0x35)
(br 105
(pk 4 9 0x1fb7442509bd7e193e43dc8e8749)
(br 115
(br 155
(pk 8 24 0x1c4e376bd2f5c7fd242f6e9ba1901abafd0eca15c53885ba3f13e14fa4e2912de43d982fad8ca33a24872ac8ffe4cda4594d1a952e23f2fecf97f5b59a4bfc370bc8ebd6bc5dc35f0fad368414e299564cdab091ccea25bff9fdf065e3ecb42442463add195ed6cca6a5de5380c9ac217d7c1913ff73305e5a67ac8aea2bb4cd3f5eacc5915da945dc4d1571c6a4dd226f5c06bb922ba66ce2feb61f92f1a0fcd577ba46b74a633b766e5dcbd28b2af86f2327d0e770abdea32b82d95ccb5e43ccfb897aab7a4bae4a2bc967144dd25094c29c2f09)
(br 151
(pk 8 24 0x1aa5e03dfa1d2abda7779c25a2cf3bae6482bd1a897886c7e7f68e7bf8eff18c8e26aeb75ed25f7ea3438b55ce22f0cab6eba1deae3a5f3721c6f35d7f22d25fbae9138aff35ef69ce9b8862f208538b5c5f610be7fa0450e7709617ae843354dc74ba4735e849548e32c6d271254dcd55c19fb59146b67dd743b234923a6e73b54360ffc545af5fe3514d5b4dd52920617a2f742e99210450fedce75481a2d91a4f15ec08837235f)
(pk 9 20 0x6575cfb5817dfe8d6e95c32ab45935146cad79f946ab825d73277a32b42aaaa195775def37505cba667150e19097aa4fb5a435e56685d7321b15a6bd07aaded292097d8035ed34fbd1a432b92f6a1bfaebaa910dd749bf1b37f0886f8b3d5a5af24de96f9182d92d0b0a2d2faf4c6844fec6c6b9190da55bc971ff1134f39a8a17f8d8f61142923b224088f718efc4daf902294afa046cc3ce9f6e95d022c8cd6866e598a692630d9266e7f2e8c6c34217b28ab35ff18a4d0bc8e32d7d5b157fe715249797012648d0492bfd7be4f167170224dc8d32877f98e8cffe7c4abdc8cf27df85e5a036ca97d8474add08cef7d64fcb3a68c806c3a6e3579d0c8df69e7bf5d2b2784b1352a6ef6d99262ca113e869b9aa8b48fc7e47e0dbea8cab79d24ba154be35ed50e9bab8a11f896a72318ef7889b8f991195a9751a20227f65aff0cdf82fc2420ce7)))
(pk 8 24 0xe1975f5fa6e1f5ed989b2f2fe4b74764b88b5b08b761799cba5770d4bc2b224bcac129d16ee2c8dba4d45ab61faf524189627610b734aba5077fecc1249a14eab62f64adc94cbde87cd5921974b3a255ec5d983f421b568b356af44b0a63f01934cbabedd1742d91e13ce1532fd7099a6b0af41b50adff3733859ffd19785ea685968d7dd893c51aaf8253a065d0aa1dba99a84531785ed7d34d7a5ea16e87e29b56b121eead8253a99b235db099b11292325a5aa2125cba4343b742a277f))))))
(br 115
(pk 0 0 0x0)
(br 92
(br 123
(pk 9 27 0x3352754783b616ed55a6476a9971a8d7ce2d8574873a7aef7bfc180fc327b2e0c36ebd4b4e6e699646a326f00e88f80fe92a5c80c2f85d7699aa3bdd168fdfe71b702f04068f1975d563f95ea33f1a8fec7d8379c1c2ad54fc7ed485ed32bc593bccc30b541d4b237f89a14971af9987dba37add14dd0199c065b1303f0631c322a1ba912a83ac82f0b60e6e155a906265586ceebb0be2c17cfc03a3a61f1bd2f5700d970ba7e178642f6727fc75da5ed36ab144f4de1f2123ab2a911f555f1686e32ffcf1455919278b74180f3b16c07b9c4b3f4dcd3a625e388b2f0e5841990cb8369b189d9833e7513a8543e65bfb0bbde57183464a367cde03765a26728b18c77e85c0ea5bdfa6190786f698998d4647d58d36a1f51a512fe087e670a95d467d2516a444c6b3aee398f09d1f8b55e77998e5d3e6bce52a8773ab3edd4538232d39b8e433a7c4fd641ff2e4345b78a35b30be13743b730a39611f6b39284f091bfb0bade443be22b90d6e8f8cea3a60fc5a477f8d6466e255e5d467d90d0aed7aac3ea239bbf38329)
(br 119
(br 139
(pk 9 31 0x1ed3ce11deb269aab835fb21a72e21a0cd49fa20fdf581fd13565383d9f84f96afd8ad629f90d3da332a99792d76329d573eb15d940f0d8fbd52521a51229a7e4118e0f9a9ac19f1227418b55cba9fa35628767018dc3f6a73ac70dd2585ea1557ec3692c32bb16d568701a68d7cfc6a068684b4754574fd64a26eb2e2a8f19d66ee5d83e64d69607ed58436491f20a7e8f46c59521fa18ee0fc2be74783e0a8fe883eea354307e914fc4daf10754e08d83e3b8d978d4761fa8c86a3c9f0dc0af3fbce581a966bd7ec6be71ac2a657bcee51434de58e177fd24d93b07c7763b092a8fd5f19e2ca27c9474b5386e17c77a5826131fabee2914923b0a968b0f9af449479728dfa14da257e98c2ab97055a2439f9446e0fea8af018df4486770dd1e361a87e76076aa2ca2d79dc3768972ebf486064d0ddfb2443720a7e4333a89dd0d10d27ed48fefd318675464aff1d8779d6a7b418942406434fe96e2049af58ea2ea6ace716da42a39d97479dcd43f0e364d6b3e6bd3f03329bc59d5491eb5b29ffbcdd3a947094d141fbce1b5183f0737)
(br 187
(pk 7 21 0xa31f6a365390e34358d636ea747396b27eebb75464514c430e31b2ebbd273a3e343b9995e1b9ddea2987c3f115a7a49b5901fcdd462ce9228aa75c3ec512b8a7418fee66e2afb4e1314864d6eb5436bb354cc8e8d57ce7a90f95fff692ad5ca905f844762c9214ab2290deaf398afca7ec2ba1922a6e6f)
(pk 9 34 0x120ff560c84b4d3343a8a3cee0e13e1a1bc135b16bb325f8d137fc1c545705333f8392a35970cb8964ae70de57229dc94571f9562a269af5d3711a0e2b5653a776101e3e5e08a0e5701fae9a7f70d39dfe9d4dd2f0fad348ad273a1d4b3a9fc94129d71156b457bfd5203f5dc52fbb34c2284a69a5761579e8bfcfe69abc5328aba6f248f5d956eb9148792091789a7fd9b4a66bb4dceeeb87ec27e985ba3b34b74c67ac7e04ea90c93229b85a7f4e9935637349fa6a8371faf9ab12c51935b03f5b1670a776a9ebaf88625b56c27d8b6ebb887ffe3fc7e34d5b49c7fc8e7fc27a487b8773b7656d66955242d992b7a4c3ef1bcee0fd3e0fa683f2994b02bce6bd5b6c9eb6aae0cbb1f664558b6e58541a34e35b4eaba1f49453ea90dc33f9054374d03fa2dd26b5e518550d07d9707d04a21ffa9a6fd8af3f349ac4729985fedd54e031f564532b3b29f991d1b51566a1bbcfef03fa946cdc1f61770c90b1a14dacbc5704964514d4dcfd234121ddd8bc21a1f93e979ddab89c7640747d7b1)))
(br 101
(pk 2 1 0x2bf1)
(br 158
(pk 1 0 0x71)
(br 105
(pk 8 25 0x1fda2ff9ad15996b3dea5a5183d0d9150ef3d17bcd3498f2be743174ca3feee17525471e122294c04f11fa34a5a451a1514c3f0deea5ac0ef6cbc7e9a5463f4af9b9ab32ba9d493382486f38b29b9f60a996de076eb4cae8d59df86a1f96b32eff23b159181da52ab4c6412bf2b10a8a874591653390cfb79ca4ae1f28b53894c3f0a52a6e1be5e4e990c84829912b12c72f7e97997038a61f88bc546574dc59219a8d74c29a90a634354309170454a0de8dba433ec537f6b33fba2772b87e32990df2f2946bfd354212252efd1546054be1df1116cca44fafc37646ab469ab1f3ec86f38b222b51c61d1a4dff255095c3f4dcb42f)
(pk 9 33 0xb40f12efcba6352dab91928d57cae7d905a6b7248f86e0f909857e86f388b2f4dc64a4b74903646217f6d956cc2127709629a343ea35d8db745b97442dd295dafffc0b48a6abf115756e92fece718347c9729116a70b75fe1bab68d6caed290a430de8baa4e97467069bb75aa6acb825268fb6bde7297154997219a724912d6a8ce16ea34c62986ebb8b1fa1741b55c4c697b757e0334f08f8ac0fffa6e7e836d7aa4fa7f84273f7e0c2e097ef1ad9196b6e90c3e289fb853a4bb8aa51408515c4ee2d693f537197388a1b1b8a2b14bc64d78a73f25db241036461b716eb0a49d8351f06057b4ee12d1e2db23439f5524732dc7219ce9bb4d2f35e3207afc76459106c1bc21930d10cc88de6ae271199fa48f90c576bc61ff1ceff61bf24f1196e97e8635ed4927fc3d13de3e5185451146e2be422d7118dc648a6d53cf7ec2dd3b4dca46eb548a1be7e2d191fb8493c62ecc2d0d3a12579cc65230ce8301cb43e4bc885b5b10eece264cb84b6ebfc2f1fa3f))))))
(br 125
(pk 9 32 0x3459aa6e9f85dc732e7d495f95f23993fc9c3716c21493b054ad5903a440306ea29a2b925effa7e4b8b6287fcfd249389a7626b52b7f13fe6e26f1c47323fd9712c4affdd13f4a253f708665f62c8cff262b4944c5aaf854151a848ecb589ab63297c332f57d353a3f4af89d370919963f559137f6715874937252b16295ed131fa2b7f6ad84b4e996370ac57ab59730bb8cbb1857c1e916cafc7b0ab665c41ea695f923dad5304762d9966387aad11a7e95967c99dffdc9fe2d229fe1735a715330a81ceed347c3b9c2bee456ad1c8306ef4ee92354a15f1c068a32f10ce10de2b6673f0b2569d96e259214eac80f09ae2d8ace73bd13fc98d3474f3c4b5f67a4b3e80f4947322c292f689a3dc186f978ac07330de5b3fb704c76e4cc54a18d39c6321e838714c45bf09c37dd0ac8a97136f49ff11168a4771261bc0d330a73516b89f4729a704b626df97e762629990946f7f8187bb0b94aa70556ade99853ab22d14c970b45b2692ec24ad55b9822b14c9b74a37a0b05a9bc450e1bf39d5a23f48d4a61be8895346a0d1a3edf8e7e23fcec99fe2b70b9d31235f131da844ae562e395a69f13fb39c22b9d29)
(br 139
(br 119
(pk 8 33 0x6185b71fa2c03de1a9fb64b5a35ab4901dd89c8ad4d91b8d7748204b1f86e646a92d55b982470dd1606892873051a97baa0d1aa9461a3f01a762490842765bc09087561bb1809c232367726657c241f99b109eb623a1e82472f1d9dffc5a115d4652f3183b3346b750ecb8ad28baa5e8d5b996fec323a87698420683f4712b05ab6e9324b04a34ac0febe262d6af880890fd8e84b42afbdac437970ed09e26e3a6bb6eb563587365bba46a1d0ddab1bcc80ab74c8e87b90f6243f5643da11aa50ca28ac76cb9bab132f24ddc251008997a15ab7456b10a886f9c7ec65ab32e9215b898d851ed3569a7a46b0ebb1dc18cfef1a81d1d54d2aca852a8b4cbac41d3219dd2c42664550e5106bb15bec84f101123a4ab6871fb6ad6ec2dd6a8acd3d232bb579d)
(pk 8 29 0x1429a2625d6f851e3b43812c089237fdabe2496e7516112ce24c0e7738a2b5cffd97a7f6ff673b9ced3331ac78a1c3591ceb5825bfd2fa64e9581bc29433f128e13ea7e3b25451a6953a12cab34c984ffd334398c84061b4e916493a9980d1589af65e1bced22adc2e0355f6c98f54978656a075e86f677f6d592ee2d3a6453fc3f261dc792a958ce0f3c998de39c1b3b1595a4c9771ccf455098d0e4d46818dd7606c425ad224d332684b1cf42646992e7bceb3e1d0b80d1592ebb7f68d0343a749c098fc8ed56ad244225ac89d7a9a5a508562a614d16bce97b5495257affbf1ab857e19060946a75258b49a87dd))
(pk 9 30 0x5106f6479e923f644cf3b13b4dba2612c67834ccee2b0baec7e89dc1496d3ff4e9350e5d925fc954070cf63b22aeecff472b29b5f1d6663575f322acec5681807ff626cc9564075f4dda603324dd91ddce9b26ae480eed9ed37f0549a925601bad69a6f33a1c9e92c48aad8b5934dc9a97ab212c0eaf9fc95abe2e47f8cbc921e6e6a0adf66a2132af8cba686732070d9fc9433d088436e1a3b3ab2e4c3f421261781eacdbdba636893f96c56a1d331630f41934fed300f44fe763ee6e0395e926ed13762b724d5ba354d4bc4beee6e57cc924de494a27591343f4d33ad589fff11ff0a4e9357d5910928ff85d59fc25fd3fe35bb9e95f92aee63465c98fab2d64b85d42aded5496e9c7fc9a32e4d919f4ad934ad338cabeae4567968438b6c55a97914e719138eda6921605bd5444da6920687268fd32e9fbcf7a25bf6102a4c6e92d597a8845b7835c55f1341ac49403a11fded164564d518ecd5473245d7dba123c20dd2fe985e6cb5476476ea74c6750aa28feaf89b88ada607a3a83715cec1837d3349585f24935b72392d5fb8ebd56f39c2e6709))))))
(br 139
(br 108
(pk 6 18 0xc70882dfd9a656d151b48553f1fd4d511bc565baf5369ee64b2b1438fa1545e2f3b75aa4aff)
(br 119
(br 145
(pk 6 25 0xc30fd3aac855e778932714e7fd4c5469b495ef10f329f9a995ef253787155ba61369a2653bf346197715e12cc69a1dc786f06fd36a4134d341f993f8d7cf2f09c3ac475192b)
(pk 9 23 0x678984e7433ba752774ce2ae7fc792866c457abc9536793bbde0d2f479154619697e49454693bb55734854ac79f89dcb58b25747fa807a6886b4bcc136a7e2c8d63f4c15faa895c82ad044842ffaf942d269b53b5160cf8b4c16a9d1d9ffa419a499a45457da9bc979583a0e83321bc27a5dc1b1063c4258ffbfa692b56dee235a6dd9b70d09650d7cc13b8b465263b4d3fa57ffda65ac3dcad25109a73a10b4dc748652f6181a2c3dc0ecf1092b042bb49e4ad9d6999f34c9da10a81c7857964c1254796c4ac3773fcb4a9c5690f2fd9229a495d49d87af06abe4d699dadd270a0320ac4ee6d3f2b16de750323d17bcfca69445637bd4747df4e5e3ceacd0b4da90f4c797c35369e46b7bda5b6e5feef38fbd0c3c6df539737c9195f2b7747d9645bc15b422af4d11e4de50b504bf06bdef3a7ba1eb76142b694bc97b5564ca753ba5f2bedc4b495a0d3320bde3569588adb5ba71699649786d36aa01f4c8f9b134fda4c1183c5627701959cb9bc1f91d340ed135ab87f8b5891db7462b43a5187a2e1))
(pk 9 34 0xc252f7f82cdb2b0de4c1f9ffa62a3713a673e73933e9b336ff5ea1ea502d762b7f34c360b20e98df1ee1a7d5d9a7fe1f884ff5f13a97d17bc12299d46a6f9f8264d39f7122b5e9fc2744298adb9a66c9bd332c8ee13979562c8bd6a0cb6a379c1d3a87f0ed25084d5c2a16e1ea1d143f9304e5e12877f8b9fd8adfe641d2d91618098cad6e909e2b7740c1ae94de6f97f6bd705a460837f4ca1dab47d99e994257d5a642be94ec7b8b4c2fe9fd429d93037a202378ad6edb6c818c874eb168fc3b6e9bb31c5a573ea158c3780dfe034a61fef4cd3998b4064456986768b9e2dc259d4a60b8fc567696e97d5a3485c9bf8c326612aabd45920a88a8af642dc3d144853feb8ec32d673b19fd04bfbafaec5a01afa0fd17466c9e3342061591fc5bfaa2049f4b2568323f03c32870b6c3615a36ed01359024ac8b2241284375f00c0dd81f96abc1b9b21e858ec512b6149a69a43ea2a6a8c6f3a9043f15bce69a30e02c361f8a673ccc596d85d443206ca0b24119f03cccad43d4d3fa4c26166be1fb6e1499b0443d6dabe9a13fece73fa759ea260f89197490e061f5d112c6f190bb4ffe9f10d4da640d46a2074390562d31bcfa0b8d)))
(br 153
(pk 7 37 0xbc30d094db70adc498cdaf38b637db89a36e58ca769d3da2a31be89b1a26cd9f90fe8c2dc3cb7bf3f89b0e22b9c29ab70cc2e7c5b039d4e7f50b687d3c4eb6a88591b75240ad5a4a0b109ab6f0b9ff0a451ad93a8550e75938b5a6067b)
(br 97
(br 105
(pk 7 29 0x348ad5a979342f2292f3495990b25ad2781bab68c97bb9a9431a15b6b0c8b1faf700d4700695abdc2f2295e8437444a15d9fe1a59f0fc564af615a8b5ac94c3769d9170ee4035865a39ff5ea48a60b)
(pk 9 29 0x2feed8618744cbd885e6a2a3256f4d613e89a0e017b30e1e81f119758b0efc16bebfd3a4779c368f58ab9e274dbb74269fc970da5c14eacf9d6bf23855b2ff3d9397e423d9db5461df9ee4af522031bc8a6a5dbe95dea8716b0bfd3a921be4671d302f6995a6eb146a8914ee37754659f2a206faa0e7ab18b28d48cbc31cbc4d46ac4ae4779c6a98e5f46853718d84198613cc28ab71dc55288e6a32e94ae07a315a7068e4897ab9b4591fcad370bc6b76f531985344acba48b5d64f0aa8d593ec06af091a1dda23da73a43848d0f51a661795acbb89f595c4b62964f3bbc503e911c6b196b3ef0690685c3422bae2c8f18e85a847c2949bd12683367c5e59fbb34908b2f8831a1a79288bc1d1a9991ec49792a2c372112632c86306b3f5bc45cbe748f2f7d2e1a4d71871f7978c60eade79d1c9abb438de03eca347e134192a1d1726be5ee318cb9bd375116c564d22ad62d27ea38f57c2a2d7a4fec7f7a55bef72bf4225c2044b8984ac5a3edaa6f620f757dfdab7a1c766332fc34f06915fc87a26eadaf99793862506e048f49a9156b06f1643f82c61342f637912f4be2916ae31c6a45240b9))
(br 83
(br 136
(pk 3 3 0xe3762a0657)
(br 155
(pk 4 14 0x7eb0b49970bf17f6d51086ebf13b74ad49)
(br 123
(pk 8 32 0x7e32dbe47fc5a022044b4a45c12380e658eea3a676060fffb34939a754feccfbc51c908c6c1011684a568b47f9197b8588f1e0fdfc7f1b9c5a6fadd3fb7a32eaf846774bc305c56e45a13ba883803d7fc8c7664605b6139baf14cbb4c25a5eb71826f01569fd918ff02239f516f108d865839f66ad16d9dcea699d89c042e454bd28e477d2feb54f20dd121a97d1e252dd974202db3a8ffba4cccb2c8dd33918e4ec5beaa1dfd438acb32a2ae79daa7f1f9ba45510bc232cdd56a442e2bcbd763f4c8d14421b8ed444ee73487e738b42e6d1faa460fc1a3d76453fc91cb083b723ae16f9168ad2b01ffa174bcae32f2fbce3f482a466d5b93)
(pk 9 34 0x4d97a6eacab7b491402318fc8ad27ea750e3226e11f7fe1725eafc43f4ece757daa2169b75245a1b93aade7e8c84b4bda6a316f4386406741d2170d0d9b5b559703228cbd0a8982770d838a34a3f5fdb2c5bc69d19d274c9141fcbeb3e2dd2c3d3823f65e28c1d649dddc25ee65ff91c067107bb07e9d56faf8a171699dc9a2d6132e3b0d83ff4af93765c561fb848b24118de073572c56f13b9b4e277067fc38cb45192740896be03bb376488748c62df1a2eff2af86df3a6784422ee77d465ff88ffd3d64829cefa4ade055c2b3fc044acb95e062d84b22ab23208926bfa07494bc6ee423d162ca66fba1e6e379a9149dd20737c9049a12c9d69b0d7c1b8ed282332e560315997273a449c613ef1bf0c232ec276ad36876950e616e8d987fc30b2ea257ab4da97914af9926bfd1aa464226857b832ead1b1dff43b6ae4fea39ff220b39c2e924c06fe71bd))))
(br 109
(pk 0 0 0x0)
(br 188
(pk 7 26 0x7e313d44560b75ec8d37d2037dd96bf0bac586bb5ee51036a1dd91c42abb8d34c9463772d6ebcda6a84f269d513d9a52c68c7761384425a2dc8e3a6fcbb0b1a717dc73c16d5bea45f91851ec851b78b50d8e6be2102d9edcc29310b761607ee64a690a8a38c298cfe8befa30f482d7653)
(br 90
(pk 8 30 0x4b3b255aa154e8f70d0dbfa769be4c64d368de25d30bd2f65c5a34cfd4bcee2da3ffcff327f8518513a8ceda10f754e4a2d6e8fbfead61b93720dc65da6945ab709185d5bd761f89bf9445bf6c7f02428b687618e64bf2ade299973698744265a214bc269a171fc193b623f576024effabe76739badb319fcff2d0ec2f4bc5b7fdd808630292379be4fe8f69029cd365da4ac3f454a32f4a3f8df23aa9cd34a978fd5ee4dcbd9a635a6e4179c2a578fea74fa6309606b58ecc8e7fc7faf8e4b42e7380aed623dcbd625a8ffbf0b1be47b142cba50fdc9636ed269b120e8f2508e9cf3ddb275519f4fd28bfc2ca137c931770fc8c2ed31374d21498545bd91b4cd2e4d94ea6e61aa9d0f42e6d1fa274e7427b4dfeb3e2d8579de2f7c8d656afcc69f80d588dea3704fad23f60f1)
(pk 8 26 0x396b1cf6de9d165cb4cc17e1b915b24c3266deb1871c9fa33cadedd32c4f6a2c82e49cdbfaf10e59c8cc333f4e6e39cb72cee887b29deae7d7629b8a447eaaa7daadf775ec8dd421a5969d8e26f445c1f5b9653ac758a3d7ec8cb22714c2ed30aa6e642ca8c5313bd4ead3f7864de16c6f064cc0cca17588de9ba4a1c56f57bd449be9b51ec03bd8c85eafbfc3aab4b23dd1723ddf97e167ff145)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.result
